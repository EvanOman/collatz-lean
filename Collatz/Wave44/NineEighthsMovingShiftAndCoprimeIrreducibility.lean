import Collatz.Statement
import Collatz.Wave37.GramHankelPositivityAndMahlerBergman
import Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
import Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
import Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Wave 44B — Exact `9/8` Moving-Shift `{∞, 2, 3}` Valuations, `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` Tail Reduction, & Coprime Binomial Irreducibility

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and
strictly targeted imports.

## Pillar 1 — Exact `9/8` Uniform Moving-Shift Mismatch-Block `{∞, 2, 3}` Valuations & Conditional Subspace-Theorem `R(T) / log T → ∞` Reduction
- `nine_eighths_moving_shift_recurrence`: Exact subtracted recurrence in both `ℚ` and cleared `ℤ`
  for any positive integral `9/8` orbit `8 * u (n + 1) = 9 * u n + b n` and `0 ≤ i < j < T` (`L = T - j`).
- `mismatchBlock_archimedean_bound` & `mismatchBlock_alternating_two_sided_bound`: Unconditional
  Archimedean bound `|x_k| ≤ 9 * (8 / 9)^{s_k}` and sharp alternating-sign two-sided bound
  `(1 / 9) * (8 / 9)^{s_k} ≤ |x_k| ≤ (8 / 9)^{s_k}`.
- `mismatchBlock_exact_two_adic_valuation` & `mismatchBlock_exact_three_adic_valuation`: Exact
  `2`-adic valuation `multiplicity 2 (9^L * x_k).num.natAbs = 3 * s_k` (`|x_k|_2 = 8^{-s_k}`) and
  exact `3`-adic valuation `multiplicity 3 (9^L * x_k).num.natAbs = 2 * (L - t_k)` (`|x_k|_3 = 9^{t_k}`).
- `moving_shift_adelic_product_and_height_bound`: Exact `{∞, 2, 3}` product bound across `d`
  disjoint mismatch blocks covering all mismatches outside total matching length `G`:
  `movingShiftAdelicProduct ≤ (u_0 + 1) * (9 / 8)^T * 9^{-G}` with cleared integer vector height
  `≤ 18 * (u_0 + 1) * 9^T`.
- `padicSubspaceProduct_implies_gap_consequence` & `padic_subspace_implies_runCount_div_log_tendsto_top`:
  Zero-axiom reduction from `PadicSubspaceProductLowerBound` / `PadicSubspaceConsequence` to
  `runCount b T / Real.log T → +∞`, unconditionally excluding all `O(log T)`-run words.

## Pillar 2 — Complete `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` Tail-Reduction Equivalence
- `mem_cantorEightNinths_iff_hasSum` & `cantor_eight_ninths_trivial_integer_witnesses`: Exact
  `HasSum` characterization of Wave 37A's `cantorEightNinths` and explicit witnesses for `{0, 1, 8, 9}`.
- `cantor_eight_ninths_complementation` & `cantor_eight_ninths_int_tail_shift`: Public `z ↦ 9 - z`
  complementation and `z ↦ 9 * (z - b_0) / 8` tail-shift reduction.
- `cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz`: Full equivalence between
  `∃ z ∈ K_{8/9} ∩ ℤ \ {0, 1, 8, 9}`, `∃ b, RealizesNineEighths b`, and `∃ b, RealizesPairedCollatz b`
  directly on frozen `Collatz.iter` (via Wave 42A).

## Pillar 3 — Unconditional Coprime Binomial Irreducibility `c_K Y^m - 1 ∈ ℚ[Y]` & Sparse-Box Support Non-Annihilation
- `coprime_binomial_irreducible` & `coprime_signature_binomial_irreducible`: Elementary proof via
  complex root moduli and `2`-adic / `3`-adic valuations that `C (2^A * 3^B) * X^m - 1 ∈ ℚ[X]` is
  irreducible whenever `m ≥ 1` and `Nat.Coprime m (Nat.gcd A.natAbs B.natAbs)`.
- `b_span_no_lattice_collision`, `b_span_support_non_annihilation_domain`,
  `coprime_binomial_isCoprime_of_span_lt`, & `coprime_binomial_isCoprime_mv_specialization`:
  Exact `B`-span `< K` lattice non-collision, domain non-divisibility, univariate `IsCoprime F_K G`,
  and multivariate specialization `IsCoprime F_K G_y`.
- `coprime_sparse_lag_redDenom_reduction` & `coprime_unequal_power_redDenom_reduction`: Clean
  zero-axiom reductions uniting Wave 43B's sparse-lag and unequal-power identities with
  `coprime_binomial_irreducible` to yield `redDenom 3 a ≥ (cycD 3 a)^(1 - ε)`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option Elab.async false

namespace Collatz.Wave44.NineEighthsMovingShiftAndCoprimeIrreducibility

open Collatz
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave37.GramHankelPositivityAndMahlerBergman
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
open Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra
open Filter Polynomial Topology
open scoped BigOperators

/-! ## Section 1: Pillar 1 — Exact `9/8` Uniform Moving-Shift Mismatch-Block `{∞, 2, 3}` Valuations & Subspace Reduction -/

section Pillar1MovingShiftValuations

/-- Digit mismatch `ε(r) = b(j + r) - b(i + r)` between shifts `j` and `i`. -/
def movingShiftMismatch (b : ℕ → ℤ) (i j r : ℕ) : ℤ :=
  b (j + r) - b (i + r)

/-- Rational mismatch block `x_k = ∑_{r ∈ [s, t]} ε(r) * (8 / 9)^r`. -/
def mismatchBlockQ (ε : ℕ → ℤ) (s t : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc s t, (ε r : ℚ) * (8 / 9 : ℚ) ^ r

/-- Cleared integer mismatch block `9^L * x_k = ∑_{r ∈ [s, t]} ε(r) * 8^r * 9^{L - r}`. -/
def clearedBlockZ (ε : ℕ → ℤ) (L s t : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc s t, ε r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r)

/-- Single-orbit telescoping identity for `8 * u (n + 1) = 9 * u n + b n` in `ℚ`. -/
private lemma nine_eighths_single_orbit_telescoping (u b : ℕ → ℤ)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) (k L : ℕ) :
    (9 : ℚ) * (u k : ℚ) + ∑ r ∈ Finset.range L, (b (k + r) : ℚ) * (8 / 9 : ℚ) ^ r =
      (9 : ℚ) * (8 / 9 : ℚ) ^ L * (u (k + L) : ℚ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hr : (8 : ℚ) * (u (k + L + 1) : ℚ) = (9 : ℚ) * (u (k + L) : ℚ) + (b (k + L) : ℚ) := by
      exact_mod_cast hrec (k + L)
    rw [show k + (L + 1) = k + L + 1 by omega, pow_succ]
    linear_combination -(8 / 9 : ℚ) ^ L * hr

/-- **Pillar 1.1 (`nine_eighths_moving_shift_recurrence`):**
Exact subtracted moving-shift recurrence in both `ℚ` and cleared `ℤ` for ANY `9/8` orbit
`8 * u (n + 1) = 9 * u n + b n` and ANY `i, j, T` with `j ≤ T` (`L = T - j`). -/
theorem nine_eighths_moving_shift_recurrence (u b : ℕ → ℤ)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) {i j T : ℕ} (hjT : j ≤ T) :
    let L := T - j
    ((9 : ℚ) * ((u j : ℚ) - (u i : ℚ)) +
        ∑ r ∈ Finset.range L, (movingShiftMismatch b i j r : ℚ) * (8 / 9 : ℚ) ^ r =
      (9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ))) ∧
    ((9 : ℤ) ^ (L + 1) * (u j - u i) +
        ∑ r ∈ Finset.range L, movingShiftMismatch b i j r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) =
      (9 : ℤ) * (8 : ℤ) ^ L * (u T - u (i + L))) := by
  dsimp only
  set L := T - j
  have hjL : j + L = T := by omega
  have hj_tel := nine_eighths_single_orbit_telescoping u b hrec j L
  have hi_tel := nine_eighths_single_orbit_telescoping u b hrec i L
  rw [hjL] at hj_tel
  have hQ : (9 : ℚ) * ((u j : ℚ) - (u i : ℚ)) +
      ∑ r ∈ Finset.range L, (movingShiftMismatch b i j r : ℚ) * (8 / 9 : ℚ) ^ r =
      (9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ)) := by
    have hsum : ∑ r ∈ Finset.range L, (movingShiftMismatch b i j r : ℚ) * (8 / 9 : ℚ) ^ r =
        (∑ r ∈ Finset.range L, (b (j + r) : ℚ) * (8 / 9 : ℚ) ^ r) -
        (∑ r ∈ Finset.range L, (b (i + r) : ℚ) * (8 / 9 : ℚ) ^ r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold movingShiftMismatch
      push_cast
      ring
    rw [hsum]
    linear_combination hj_tel - hi_tel
  have hZ : (9 : ℤ) ^ (L + 1) * (u j - u i) +
      ∑ r ∈ Finset.range L, movingShiftMismatch b i j r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) =
      (9 : ℤ) * (8 : ℤ) ^ L * (u T - u (i + L)) := by
    have hmul := congrArg ((9 : ℚ) ^ L * ·) hQ
    have h1 : (9 : ℚ) ^ L *
        ((9 : ℚ) * ((u j : ℚ) - (u i : ℚ)) +
          ∑ r ∈ Finset.range L, (movingShiftMismatch b i j r : ℚ) * (8 / 9 : ℚ) ^ r) =
        (((9 : ℤ) ^ (L + 1) * (u j - u i) +
          ∑ r ∈ Finset.range L, movingShiftMismatch b i j r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) : ℤ) : ℚ) := by
      rw [mul_add, Finset.mul_sum]
      push_cast
      congr 1
      · rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hrL : r < L := Finset.mem_range.mp hr
        rw [div_pow]
        have h9split : (9 : ℚ) ^ L = (9 : ℚ) ^ (L - r) * (9 : ℚ) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hrL.le]
        rw [h9split]
        field_simp
    have h2 : (9 : ℚ) ^ L * ((9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ))) =
        (((9 : ℤ) * (8 : ℤ) ^ L * (u T - u (i + L)) : ℤ) : ℚ) := by
      rw [div_pow]
      push_cast
      field_simp
    rw [h1, h2] at hmul
    exact_mod_cast hmul
  exact ⟨hQ, hZ⟩

/-- **Pillar 1.1b (`nine_eighths_orbit_growth_and_strictMono`):**
Every positive integral `9/8` trajectory (`1 ≤ u 0`, `b n ∈ {0, 1}`) is strictly increasing and
obeys `(u n : ℝ) + 1 ≤ (9 / 8 : ℝ) ^ n * ((u 0 : ℝ) + 1)` for all `n`. -/
theorem nine_eighths_orbit_growth_and_strictMono (u b : ℕ → ℤ)
    (hu0 : 1 ≤ u 0) (hbin : ∀ n, b n = 0 ∨ b n = 1)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) :
    (∀ n, 1 ≤ u n) ∧
    (∀ n, u n < u (n + 1)) ∧
    StrictMono u ∧
    (∀ n, (u n : ℝ) + 1 ≤ (9 / 8 : ℝ) ^ n * ((u 0 : ℝ) + 1)) := by
  have hpos : ∀ n, 1 ≤ u n := by
    intro n
    induction n with
    | zero => exact hu0
    | succ n ih =>
      have hr := hrec n
      have hb := hbin n
      rcases hb with hb | hb <;> omega
  have hlt : ∀ n, u n < u (n + 1) := by
    intro n
    have hp := hpos n
    have hr := hrec n
    have hb := hbin n
    rcases hb with hb | hb <;> omega
  have hmono : StrictMono u := strictMono_nat_of_lt_succ hlt
  have hgrow : ∀ n, (u n : ℝ) + 1 ≤ (9 / 8 : ℝ) ^ n * ((u 0 : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hr : (8 : ℝ) * (u (n + 1) : ℝ) = (9 : ℝ) * (u n : ℝ) + (b n : ℝ) := by
        exact_mod_cast hrec n
      have hb1 : (b n : ℝ) ≤ 1 := by
        rcases hbin n with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      have hstep : (u (n + 1) : ℝ) + 1 ≤ (9 / 8 : ℝ) * ((u n : ℝ) + 1) := by linarith
      calc (u (n + 1) : ℝ) + 1
          ≤ (9 / 8 : ℝ) * ((u n : ℝ) + 1) := hstep
        _ ≤ (9 / 8 : ℝ) * ((9 / 8 : ℝ) ^ n * ((u 0 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (9 / 8 : ℝ) ^ (n + 1) * ((u 0 : ℝ) + 1) := by rw [pow_succ']; ring
  exact ⟨hpos, hlt, hmono, hgrow⟩

/-- Exact relation `9^L * mismatchBlockQ ε s t = clearedBlockZ ε L s t` whenever `t < L`. -/
lemma nine_pow_mul_mismatchBlockQ (ε : ℕ → ℤ) {L s t : ℕ} (htL : t < L) :
    (9 : ℚ) ^ L * mismatchBlockQ ε s t = (clearedBlockZ ε L s t : ℚ) := by
  unfold mismatchBlockQ clearedBlockZ
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_le : r ≤ L := le_trans (Finset.mem_Icc.mp hr).2 htL.le
  rw [div_pow]
  have h9split : (9 : ℚ) ^ L = (9 : ℚ) ^ (L - r) * (9 : ℚ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  rw [h9split]
  field_simp

/-- **Pillar 1.2a (`mismatchBlock_archimedean_bound`):**
Unconditional Archimedean bound `|x_k| ≤ 9 * (8 / 9)^s` for any mismatch block with `ε r ∈ {-1, 0, 1}`. -/
theorem mismatchBlock_archimedean_bound (ε : ℕ → ℤ)
    (hε : ∀ r, ε r = -1 ∨ ε r = 0 ∨ ε r = 1) (s t : ℕ) :
    |(mismatchBlockQ ε s t : ℝ)| ≤ 9 * (8 / 9 : ℝ) ^ s := by
  unfold mismatchBlockQ
  push_cast
  calc |∑ r ∈ Finset.Icc s t, (ε r : ℝ) * (8 / 9 : ℝ) ^ r|
      ≤ ∑ r ∈ Finset.Icc s t, |(ε r : ℝ) * (8 / 9 : ℝ) ^ r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc s t, (8 / 9 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ r)]
        have h1 : |(ε r : ℝ)| ≤ 1 := by
          rcases hε r with h | h | h <;> rw [h] <;> norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) r]
    _ ≤ 9 * (8 / 9 : ℝ) ^ s := by
        by_cases hst : s ≤ t
        · have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (8 / 9 : ℝ) ^ (s + k) =
              9 * (8 / 9 : ℝ) ^ s * (1 - (8 / 9 : ℝ) ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_add, pow_succ]
              ring
          have hbij : ∑ r ∈ Finset.Icc s t, (8 / 9 : ℝ) ^ r =
              ∑ k ∈ Finset.range (t - s + 1), (8 / 9 : ℝ) ^ (s + k) := by
            refine Finset.sum_bij (fun r _ => r - s) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
            · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨s + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; rw [Finset.mem_Icc] at hr; rw [Nat.add_sub_cancel' hr.1]
          rw [hbij, hgeom]
          have hp : 0 ≤ (8 / 9 : ℝ) ^ (t - s + 1) := by positivity
          have hs : 0 ≤ (8 / 9 : ℝ) ^ s := by positivity
          nlinarith
        · have hempty : Finset.Icc s t = ∅ := Finset.Icc_eq_empty hst
          rw [hempty, Finset.sum_empty]
          positivity

/-- Predicate: `ε` restricted to `[s, t]` is an alternating-sign cluster supported on a strictly
increasing sequence `r_0 < r_1 < ⋯ < r_p` in `[s, t]` with `r_0 = s` and alternating signs
`ε(r_j) = (-1)^j * ε(s)` (`ε(s) ∈ {-1, 1}`). -/
def IsAlternatingSignCluster (ε : ℕ → ℤ) (s t : ℕ) : Prop :=
  ∃ (p : ℕ) (r : Fin (p + 1) → ℕ) (σ : ℤ),
    (σ = 1 ∨ σ = -1) ∧
    StrictMono r ∧
    r 0 = s ∧
    (∀ j, r j ≤ t) ∧
    (∀ x ∈ Finset.Icc s t, ε x ≠ 0 ↔ ∃ j, r j = x) ∧
    (∀ j : Fin (p + 1), ε (r j) = (-1 : ℤ) ^ j.1 * σ)

private lemma alternating_decreasing_bounds :
    ∀ (p : ℕ) (a : Fin (p + 1) → ℝ),
      (∀ j : Fin (p + 1), 0 ≤ a j) →
      (∀ (j : ℕ) (hj : j + 1 < p + 1), a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩) →
      (∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a j ≤ a 0) ∧
      (∀ hp : 1 ≤ p, a 0 - a ⟨1, by omega⟩ ≤ ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a j) ∧
      (0 ≤ ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a j) := by
  intro p
  induction p with
  | zero =>
    intro a ha _
    refine ⟨by simp, fun hp => by omega, by simpa using ha 0⟩
  | succ p ih =>
    intro a ha hdec
    let a' : Fin (p + 1) → ℝ := fun j => a j.succ
    have ha' : ∀ j, 0 ≤ a' j := fun j => ha j.succ
    have hdec' : ∀ (j : ℕ) (hj : j + 1 < p + 1), a' ⟨j + 1, hj⟩ ≤ a' ⟨j, by omega⟩ := by
      intro j hj
      exact hdec (j + 1) (by omega)
    have hih := ih a' ha' hdec'
    have hsplit : ∑ j : Fin (p + 2), (-1 : ℝ) ^ j.1 * a j =
        a 0 - ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a' j := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a']
      ring
    rw [hsplit]
    have hle0 : a 0 - ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a' j ≤ a 0 := by linarith [hih.2.2]
    have hge : a 0 - a ⟨1, by omega⟩ ≤ a 0 - ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a' j := by
      have h1 : a' 0 = a ⟨1, by omega⟩ := rfl
      linarith [hih.1]
    have h01 : a ⟨1, by omega⟩ ≤ a 0 := hdec 0 (by omega)
    exact ⟨hle0, fun _ => hge, by linarith⟩

/-- **Pillar 1.2b (`mismatchBlock_alternating_two_sided_bound`):**
Exact two-sided Archimedean bound for every alternating-sign cluster:
`(1 / 9) * (8 / 9)^s ≤ |mismatchBlockQ ε s t| ≤ (8 / 9)^s`. -/
theorem mismatchBlock_alternating_two_sided_bound (ε : ℕ → ℤ) {s t : ℕ}
    (halt : IsAlternatingSignCluster ε s t) :
    (1 / 9 : ℝ) * (8 / 9 : ℝ) ^ s ≤ |(mismatchBlockQ ε s t : ℝ)| ∧
    |(mismatchBlockQ ε s t : ℝ)| ≤ (8 / 9 : ℝ) ^ s := by
  obtain ⟨p, r, σ, hσ, hmono, hr0, hrt, hsupp, hsign⟩ := halt
  have hsum_eq : (mismatchBlockQ ε s t : ℝ) =
      (σ : ℝ) * ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * (8 / 9 : ℝ) ^ (r j) := by
    unfold mismatchBlockQ
    push_cast
    rw [Finset.mul_sum]
    have hfilt : ∑ x ∈ Finset.Icc s t, (ε x : ℝ) * (8 / 9 : ℝ) ^ x =
        ∑ x ∈ (Finset.Icc s t).filter (fun x => ε x ≠ 0), (ε x : ℝ) * (8 / 9 : ℝ) ^ x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [Finset.mem_filter, hx, true_and, not_not] at hnot
      simp [hnot]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (j : Fin (p + 1)) _ => r j) ?_ ?_ ?_ ?_
    · intro j _
      have hj_ge : s ≤ r j := by
        rw [← hr0]; exact hmono.monotone (Fin.zero_le j)
      have hmem : r j ∈ Finset.Icc s t := Finset.mem_Icc.mpr ⟨hj_ge, hrt j⟩
      exact Finset.mem_filter.mpr ⟨hmem, (hsupp (r j) hmem).mpr ⟨j, rfl⟩⟩
    · intro j₁ _ j₂ _ h; exact hmono.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨j, hj⟩ := (hsupp x hx.1).mp hx.2
      exact ⟨j, Finset.mem_univ j, hj⟩
    · intro j _
      rw [hsign j]
      push_cast
      ring
  let a : Fin (p + 1) → ℝ := fun j => (8 / 9 : ℝ) ^ (r j)
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by dsimp only [a]; positivity
  have ha_dec : ∀ (j : ℕ) (hj : j + 1 < p + 1), a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩ := by
    intro j hj
    dsimp only [a]
    have hlt : r ⟨j, by omega⟩ < r ⟨j + 1, hj⟩ := hmono (show (⟨j, by omega⟩ : Fin (p + 1)) < ⟨j + 1, hj⟩ by
      simp [Fin.lt_def])
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
  have hbnd := alternating_decreasing_bounds p a ha_nn ha_dec
  have habs_eq : |(mismatchBlockQ ε s t : ℝ)| = ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * a j := by
    rw [hsum_eq, abs_mul, abs_of_nonneg hbnd.2.2]
    rcases hσ with rfl | rfl <;> norm_num
  rw [habs_eq]
  have ha0 : a 0 = (8 / 9 : ℝ) ^ s := by dsimp only [a]; rw [hr0]
  refine ⟨?_, ha0 ▸ hbnd.1⟩
  by_cases hp : p = 0
  · subst hp
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, ha0]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) s]
  · have hp1 : 1 ≤ p := by omega
    have hr1 : s + 1 ≤ r ⟨1, by omega⟩ := by
      have hlt : r 0 < r ⟨1, by omega⟩ := hmono (show (0 : Fin (p + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
      omega
    have ha1_le : a ⟨1, by omega⟩ ≤ (8 / 9 : ℝ) * (8 / 9 : ℝ) ^ s := by
      dsimp only [a]
      calc (8 / 9 : ℝ) ^ (r ⟨1, by omega⟩)
          ≤ (8 / 9 : ℝ) ^ (s + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr1
        _ = (8 / 9 : ℝ) * (8 / 9 : ℝ) ^ s := by rw [pow_succ']
    have hge := hbnd.2.1 hp1
    rw [ha0] at hge
    linarith

/-- **Pillar 1.2c (`mismatchBlock_exact_two_adic_valuation`):**
Exact `2`-adic valuation of any nonzero mismatch block `s ≤ t < L` (`ε r ∈ {-1, 0, 1}`, `ε s ≠ 0`):
- `2^{3 s} ∣ clearedBlockZ ε L s t` and `¬ 2^{3 s + 1} ∣ clearedBlockZ ε L s t`,
- `multiplicity 2 ((9 : ℚ)^L * mismatchBlockQ ε s t).num.natAbs = 3 * s`,
- `padicValRat 2 (mismatchBlockQ ε s t) = 3 * s` and `(padicNorm 2 (mismatchBlockQ ε s t) : ℝ) = 8^(-s)`. -/
theorem mismatchBlock_exact_two_adic_valuation (ε : ℕ → ℤ)
    (hε : ∀ r, ε r = -1 ∨ ε r = 0 ∨ ε r = 1) {L s t : ℕ}
    (hst : s ≤ t) (htL : t < L) (hεs : ε s ≠ 0) :
    clearedBlockZ ε L s t ≠ 0 ∧
    (2 : ℤ) ^ (3 * s) ∣ clearedBlockZ ε L s t ∧
    ¬ (2 : ℤ) ^ (3 * s + 1) ∣ clearedBlockZ ε L s t ∧
    multiplicity 2 ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num.natAbs = 3 * s ∧
    padicValRat 2 (mismatchBlockQ ε s t) = 3 * (s : ℤ) ∧
    (padicNorm 2 (mismatchBlockQ ε s t) : ℝ) = (8 : ℝ) ^ (-(s : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h8 : ∀ r : ℕ, (8 : ℤ) ^ r = (2 : ℤ) ^ (3 * r) := fun r => by
    rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_mul]
  have hdvd : (2 : ℤ) ^ (3 * s) ∣ clearedBlockZ ε L s t := by
    unfold clearedBlockZ
    refine Finset.dvd_sum fun r hr => ?_
    have hrs : s ≤ r := (Finset.mem_Icc.mp hr).1
    rw [h8 r]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
  have hndvd : ¬ (2 : ℤ) ^ (3 * s + 1) ∣ clearedBlockZ ε L s t := by
    unfold clearedBlockZ
    have hs_mem : s ∈ Finset.Icc s t := Finset.mem_Icc.mpr ⟨le_rfl, hst⟩
    rw [← Finset.add_sum_erase _ _ hs_mem]
    have herase : (2 : ℤ) ^ (3 * s + 1) ∣
        ∑ r ∈ (Finset.Icc s t).erase s, ε r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) := by
      refine Finset.dvd_sum fun r hr => ?_
      have hr_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)
      have hr_ne := Finset.ne_of_mem_erase hr
      rw [h8 r]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
    intro hsum_dvd
    have hs_dvd : (2 : ℤ) ^ (3 * s + 1) ∣ ε s * (8 : ℤ) ^ s * (9 : ℤ) ^ (L - s) :=
      (dvd_add_left herase).mp hsum_dvd
    rw [h8 s, pow_succ] at hs_dvd
    have heq : ε s * (2 : ℤ) ^ (3 * s) * (9 : ℤ) ^ (L - s) =
        (2 : ℤ) ^ (3 * s) * (ε s * (9 : ℤ) ^ (L - s)) := by ring
    rw [heq] at hs_dvd
    have h2_dvd : (2 : ℤ) ∣ ε s * (9 : ℤ) ^ (L - s) :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (3 * s) ≠ 0)).mp hs_dvd
    have hodd_ε : Odd (ε s) := by
      rcases hε s with h | h | h
      · rw [h]; exact ⟨-1, by norm_num⟩
      · exact absurd h hεs
      · rw [h]; exact odd_one
    have hodd_prod : Odd (ε s * (9 : ℤ) ^ (L - s)) := hodd_ε.mul ((by decide : Odd (9 : ℤ)).pow)
    exact (Int.not_even_iff_odd.mpr hodd_prod) (even_iff_two_dvd.mpr h2_dvd)
  have hne : clearedBlockZ ε L s t ≠ 0 := by
    intro h0; rw [h0] at hndvd; exact hndvd (dvd_zero _)
  have hnum_eq : ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num = clearedBlockZ ε L s t := by
    rw [nine_pow_mul_mismatchBlockQ ε htL, Rat.num_intCast]
  have hmult : multiplicity 2 (clearedBlockZ ε L s t).natAbs = 3 * s := by
    have hnat_ne : (clearedBlockZ ε L s t).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    have hle : 3 * s ≤ multiplicity 2 (clearedBlockZ ε L s t).natAbs := by
      rw [← multiplicity_dvd_iff_le hnat_ne]
      have : ((2 ^ (3 * s) : ℕ) : ℤ) ∣ clearedBlockZ ε L s t := by simpa using hdvd
      exact Int.natCast_dvd.mp this
    have hlt : multiplicity 2 (clearedBlockZ ε L s t).natAbs < 3 * s + 1 := by
      by_contra hge
      push Not at hge
      have hnat_dvd : 2 ^ (3 * s + 1) ∣ (clearedBlockZ ε L s t).natAbs :=
        (multiplicity_dvd_iff_le hnat_ne).mpr hge
      have hz_dvd : (2 : ℤ) ^ (3 * s + 1) ∣ clearedBlockZ ε L s t := by
        simpa using Int.natCast_dvd.mpr hnat_dvd
      exact hndvd hz_dvd
    omega
  have hmult_num : multiplicity 2 ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num.natAbs = 3 * s := by
    rw [hnum_eq]; exact hmult
  have hx_ne : mismatchBlockQ ε s t ≠ 0 := by
    intro h0
    have h1 := nine_pow_mul_mismatchBlockQ ε (s := s) htL
    rw [h0, mul_zero] at h1
    exact hne (by exact_mod_cast h1.symm)
  have hv2_9 : padicValRat 2 (9 : ℚ) = 0 := by
    have h9 : (9 : ℚ) = ((9 : ℕ) : ℚ) := by norm_num
    rw [h9, padicValRat.of_nat]
    have : multiplicity 2 9 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    simp [this]
  have hv2_cleared : padicValRat 2 (clearedBlockZ ε L s t : ℚ) = (3 * s : ℤ) := by
    rw [padicValRat.of_int]
    unfold padicValInt
    rw [hmult]
    push_cast; rfl
  have hv2 : padicValRat 2 (mismatchBlockQ ε s t) = 3 * (s : ℤ) := by
    have h1 := congrArg (padicValRat 2) (nine_pow_mul_mismatchBlockQ ε (s := s) htL)
    rw [padicValRat.mul (by positivity) hx_ne, padicValRat.pow, hv2_9, mul_zero, zero_add,
      hv2_cleared] at h1
    simpa [mul_comm] using h1
  have hnorm2 : (padicNorm 2 (mismatchBlockQ ε s t) : ℝ) = (8 : ℝ) ^ (-(s : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero hx_ne, hv2]
    push_cast
    have h8r : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
    rw [h8r, ← zpow_mul]
    congr 1; ring
  exact ⟨hne, hdvd, hndvd, hmult_num, hv2, hnorm2⟩

/-- **Pillar 1.2d (`mismatchBlock_exact_three_adic_valuation`):**
Exact `3`-adic valuation of any nonzero mismatch block `s ≤ t < L` (`ε r ∈ {-1, 0, 1}`, `ε t ≠ 0`):
- `3^{2(L - t)} ∣ clearedBlockZ ε L s t` and `¬ 3^{2(L - t) + 1} ∣ clearedBlockZ ε L s t`,
- `multiplicity 3 ((9 : ℚ)^L * mismatchBlockQ ε s t).num.natAbs = 2 * (L - t)`,
- `padicValRat 3 (mismatchBlockQ ε s t) = -(2 * t)` and `(padicNorm 3 (mismatchBlockQ ε s t) : ℝ) = 9^t`. -/
theorem mismatchBlock_exact_three_adic_valuation (ε : ℕ → ℤ)
    (hε : ∀ r, ε r = -1 ∨ ε r = 0 ∨ ε r = 1) {L s t : ℕ}
    (hst : s ≤ t) (htL : t < L) (hεt : ε t ≠ 0) :
    clearedBlockZ ε L s t ≠ 0 ∧
    (3 : ℤ) ^ (2 * (L - t)) ∣ clearedBlockZ ε L s t ∧
    ¬ (3 : ℤ) ^ (2 * (L - t) + 1) ∣ clearedBlockZ ε L s t ∧
    multiplicity 3 ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num.natAbs = 2 * (L - t) ∧
    padicValRat 3 (mismatchBlockQ ε s t) = -(2 * (t : ℤ)) ∧
    (padicNorm 3 (mismatchBlockQ ε s t) : ℝ) = (9 : ℝ) ^ t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h9 : ∀ k : ℕ, (9 : ℤ) ^ k = (3 : ℤ) ^ (2 * k) := fun k => by
    rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num, ← pow_mul]
  have hdvd : (3 : ℤ) ^ (2 * (L - t)) ∣ clearedBlockZ ε L s t := by
    unfold clearedBlockZ
    refine Finset.dvd_sum fun r hr => ?_
    have hrt : r ≤ t := (Finset.mem_Icc.mp hr).2
    rw [h9 (L - r)]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
  have hndvd : ¬ (3 : ℤ) ^ (2 * (L - t) + 1) ∣ clearedBlockZ ε L s t := by
    unfold clearedBlockZ
    have ht_mem : t ∈ Finset.Icc s t := Finset.mem_Icc.mpr ⟨hst, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ ht_mem]
    have herase : (3 : ℤ) ^ (2 * (L - t) + 1) ∣
        ∑ r ∈ (Finset.Icc s t).erase t, ε r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) := by
      refine Finset.dvd_sum fun r hr => ?_
      have hr_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)
      have hr_ne := Finset.ne_of_mem_erase hr
      rw [h9 (L - r)]
      exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _
    intro hsum_dvd
    have ht_dvd : (3 : ℤ) ^ (2 * (L - t) + 1) ∣ ε t * (8 : ℤ) ^ t * (9 : ℤ) ^ (L - t) :=
      (dvd_add_left herase).mp hsum_dvd
    rw [h9 (L - t), pow_succ] at ht_dvd
    have heq : ε t * (8 : ℤ) ^ t * (3 : ℤ) ^ (2 * (L - t)) =
        (3 : ℤ) ^ (2 * (L - t)) * (ε t * (8 : ℤ) ^ t) := by ring
    rw [heq] at ht_dvd
    have h3_dvd : (3 : ℤ) ∣ ε t * (8 : ℤ) ^ t :=
      (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (2 * (L - t)) ≠ 0)).mp ht_dvd
    have h3_dvd_nat : 3 ∣ (ε t * (8 : ℤ) ^ t).natAbs := Int.natCast_dvd.mp (by simpa using h3_dvd)
    have hcop : Nat.Coprime 3 (ε t * (8 : ℤ) ^ t).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have hε_abs : (ε t).natAbs = 1 := by
        rcases hε t with h | h | h
        · rw [h]; rfl
        · exact absurd h hεt
        · rw [h]; rfl
      rw [hε_abs, one_mul]
      exact (by decide : Nat.Coprime 3 8).pow_right t
    have h31 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 3) h3_dvd_nat
      rwa [hcop.gcd_eq_one] at this
    omega
  have hne : clearedBlockZ ε L s t ≠ 0 := by
    intro h0; rw [h0] at hndvd; exact hndvd (dvd_zero _)
  have hnum_eq : ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num = clearedBlockZ ε L s t := by
    rw [nine_pow_mul_mismatchBlockQ ε htL, Rat.num_intCast]
  have hmult : multiplicity 3 (clearedBlockZ ε L s t).natAbs = 2 * (L - t) := by
    have hnat_ne : (clearedBlockZ ε L s t).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    have hle : 2 * (L - t) ≤ multiplicity 3 (clearedBlockZ ε L s t).natAbs := by
      rw [← multiplicity_dvd_iff_le hnat_ne]
      have : ((3 ^ (2 * (L - t)) : ℕ) : ℤ) ∣ clearedBlockZ ε L s t := by simpa using hdvd
      exact Int.natCast_dvd.mp this
    have hlt : multiplicity 3 (clearedBlockZ ε L s t).natAbs < 2 * (L - t) + 1 := by
      by_contra hge
      push Not at hge
      have hnat_dvd : 3 ^ (2 * (L - t) + 1) ∣ (clearedBlockZ ε L s t).natAbs :=
        (multiplicity_dvd_iff_le hnat_ne).mpr hge
      have hz_dvd : (3 : ℤ) ^ (2 * (L - t) + 1) ∣ clearedBlockZ ε L s t := by
        simpa using Int.natCast_dvd.mpr hnat_dvd
      exact hndvd hz_dvd
    omega
  have hmult_num : multiplicity 3 ((9 : ℚ) ^ L * mismatchBlockQ ε s t).num.natAbs = 2 * (L - t) := by
    rw [hnum_eq]; exact hmult
  have hx_ne : mismatchBlockQ ε s t ≠ 0 := by
    intro h0
    have h1 := nine_pow_mul_mismatchBlockQ ε (s := s) htL
    rw [h0, mul_zero] at h1
    exact hne (by exact_mod_cast h1.symm)
  have hv3_9 : padicValRat 3 (9 : ℚ) = 2 := by
    have h9q : (9 : ℚ) = ((3 : ℕ) : ℚ) ^ 2 := by norm_num
    rw [h9q, padicValRat.pow, padicValRat.of_nat, Nat.Prime.multiplicity_self]
    norm_num
  have hv3_cleared : padicValRat 3 (clearedBlockZ ε L s t : ℚ) = (2 * (L - t) : ℤ) := by
    rw [padicValRat.of_int]
    unfold padicValInt
    rw [hmult, Nat.cast_mul, Nat.cast_sub htL.le]
    norm_num
  have hv3 : padicValRat 3 (mismatchBlockQ ε s t) = -(2 * (t : ℤ)) := by
    have h1 := congrArg (padicValRat 3) (nine_pow_mul_mismatchBlockQ ε (s := s) htL)
    rw [padicValRat.mul (by positivity) hx_ne, padicValRat.pow, hv3_9, hv3_cleared] at h1
    have hsub : ((L - t : ℕ) : ℤ) = (L : ℤ) - (t : ℤ) := Nat.cast_sub htL.le
    omega
  have hnorm3 : (padicNorm 3 (mismatchBlockQ ε s t) : ℝ) = (9 : ℝ) ^ t := by
    rw [padicNorm.eq_zpow_of_ne_zero hx_ne, hv3]
    push_cast
    have h9r : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [neg_neg, h9r, ← pow_mul]
    exact zpow_natCast (3 : ℝ) (2 * t)
  exact ⟨hne, hdvd, hndvd, hmult_num, hv3, hnorm3⟩

/-- `d` pairwise disjoint nonzero-endpoint blocks `[s_k, t_k] ⊆ [0, L)` covering every mismatch
position `r < L` with `ε r ≠ 0`. -/
def DisjointBlockCover (ε : ℕ → ℤ) (L d : ℕ) (s t : Fin d → ℕ) : Prop :=
  (∀ k : Fin d, s k ≤ t k ∧ t k < L ∧ ε (s k) ≠ 0 ∧ ε (t k) ≠ 0) ∧
  (∀ k₁ k₂ : Fin d, k₁ ≠ k₂ → Disjoint (Finset.Icc (s k₁) (t k₁)) (Finset.Icc (s k₂) (t k₂))) ∧
  (∀ r < L, ε r ≠ 0 → ∃ k : Fin d, r ∈ Finset.Icc (s k) (t k))

/-- Total matching length `G = L - ∑_{k < d} (t_k - s_k + 1)` outside the `d` mismatch blocks. -/
def movingShiftMatchLen (L d : ℕ) (s t : Fin d → ℕ) : ℕ :=
  L - ∑ k : Fin d, (t k - s k + 1)

/-- Full `{∞, 2, 3}` product of the `d + 1` coordinate linear forms for the moving-shift vector
`(X, x_0, ..., x_{d-1})`, where at place `2` the `0`-th form is the sum `X + ∑_k x_k`. -/
noncomputable def movingShiftAdelicProduct (u b : ℕ → ℤ) (i j d : ℕ) (s t : Fin d → ℕ) : ℝ :=
  let ε := movingShiftMismatch b i j
  let X : ℚ := (9 : ℚ) * ((u j : ℚ) - (u i : ℚ))
  let x : Fin d → ℚ := fun k => mismatchBlockQ ε (s k) (t k)
  (|(X : ℝ)| * ∏ k : Fin d, |(x k : ℝ)|) *
  ((padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * ∏ k : Fin d, (padicNorm 2 (x k) : ℝ)) *
  ((padicNorm 3 X : ℝ) * ∏ k : Fin d, (padicNorm 3 (x k) : ℝ))

private lemma padicNorm_int_le_one (p : ℕ) [Fact (Nat.Prime p)] (z : ℤ) :
    (padicNorm p (z : ℚ) : ℝ) ≤ 1 := by
  exact_mod_cast padicNorm.of_int z

private lemma padicNorm_pow_44b (p : ℕ) [Fact (Nat.Prime p)] (q : ℚ) (n : ℕ) :
    padicNorm p (q ^ n) = (padicNorm p q) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, padicNorm.mul, ih]

private lemma finset_prod_le_prod_nonneg_44b {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := le_trans (h0 a (Finset.mem_insert_self a s)) (h a (Finset.mem_insert_self a s))
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-- **Pillar 1.3 (`moving_shift_adelic_product_and_height_bound`):**
Unconditional exact `{∞, 2, 3}` product bound across `d` disjoint mismatch blocks covering all
mismatches outside total matching length `G`:
1. Exact `ℚ` sum identity `X + ∑_k x_k = 9 * (8/9)^L * (u T - u (i + L))` and cleared `ℤ` sum identity.
2. Exact `{∞, 2, 3}` product bound:
   `movingShiftAdelicProduct u b i j T d s t ≤ ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ))`.
3. Cleared integer vector height bound: every coordinate of `(9^{L+1} (u j - u i), clearedBlockZ_k)`
   has absolute value `≤ 18 * (u 0 + 1) * 9 ^ T`. -/
theorem moving_shift_adelic_product_and_height_bound (u b : ℕ → ℤ)
    (hu0 : 1 ≤ u 0) (hbin : ∀ n, b n = 0 ∨ b n = 1)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n)
    {i j T d : ℕ} (hij : i < j) (hjT : j < T)
    (s t : Fin d → ℕ)
    (hcov : DisjointBlockCover (movingShiftMismatch b i j) (T - j) d s t) :
    let L := T - j
    let ε := movingShiftMismatch b i j
    let G := movingShiftMatchLen L d s t
    ((9 : ℚ) * ((u j : ℚ) - (u i : ℚ)) + ∑ k : Fin d, mismatchBlockQ ε (s k) (t k) =
      (9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ))) ∧
    ((9 : ℤ) ^ (L + 1) * (u j - u i) + ∑ k : Fin d, clearedBlockZ ε L (s k) (t k) =
      (9 : ℤ) * (8 : ℤ) ^ L * (u T - u (i + L))) ∧
    (∑ k : Fin d, (t k - s k + 1) ≤ L) ∧
    (movingShiftAdelicProduct u b i j d s t ≤
      ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ))) ∧
    (|(9 : ℤ) ^ (L + 1) * (u j - u i)| ≤ 18 * (u 0 + 1) * (9 : ℤ) ^ T) ∧
    (∀ k : Fin d, |clearedBlockZ ε L (s k) (t k)| ≤ 18 * (u 0 + 1) * (9 : ℤ) ^ T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  set L := T - j
  set ε := movingShiftMismatch b i j
  set G := movingShiftMatchLen L d s t
  have hε_vals : ∀ r, ε r = -1 ∨ ε r = 0 ∨ ε r = 1 := by
    intro r; dsimp only [ε, movingShiftMismatch]
    rcases hbin (j + r) with h1 | h1 <;> rcases hbin (i + r) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have horb := nine_eighths_orbit_growth_and_strictMono u b hu0 hbin hrec
  have hrec_sub := nine_eighths_moving_shift_recurrence u b hrec (i := i) hjT.le
  -- Sum of mismatch blocks equals the full range sum
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d)) (fun k => Finset.Icc (s k) (t k)) := by
    intro k₁ _ k₂ _ hne
    exact hcov.2.1 k₁ k₂ hne
  have hsub_range : Finset.univ.biUnion (fun k : Fin d => Finset.Icc (s k) (t k)) ⊆ Finset.range L := by
    intro r hr
    rw [Finset.mem_biUnion] at hr
    obtain ⟨k, _, hrk⟩ := hr
    have htk := (hcov.1 k).2.1
    have := (Finset.mem_Icc.mp hrk).2
    exact Finset.mem_range.mpr (by omega)
  have hsum_blocks_Q : ∑ k : Fin d, mismatchBlockQ ε (s k) (t k) =
      ∑ r ∈ Finset.range L, (ε r : ℚ) * (8 / 9 : ℚ) ^ r := by
    unfold mismatchBlockQ
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_subset hsub_range fun r hr hnot => ?_
    have hrL := Finset.mem_range.mp hr
    by_cases hε0 : ε r = 0
    · simp [hε0]
    · exfalso
      obtain ⟨k, hk⟩ := hcov.2.2 r hrL hε0
      exact hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hsum_blocks_Z : ∑ k : Fin d, clearedBlockZ ε L (s k) (t k) =
      ∑ r ∈ Finset.range L, ε r * (8 : ℤ) ^ r * (9 : ℤ) ^ (L - r) := by
    unfold clearedBlockZ
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_subset hsub_range fun r hr hnot => ?_
    have hrL := Finset.mem_range.mp hr
    by_cases hε0 : ε r = 0
    · simp [hε0]
    · exfalso
      obtain ⟨k, hk⟩ := hcov.2.2 r hrL hε0
      exact hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hQ_id : (9 : ℚ) * ((u j : ℚ) - (u i : ℚ)) + ∑ k : Fin d, mismatchBlockQ ε (s k) (t k) =
      (9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ)) := by
    rw [hsum_blocks_Q]; exact hrec_sub.1
  have hZ_id : (9 : ℤ) ^ (L + 1) * (u j - u i) + ∑ k : Fin d, clearedBlockZ ε L (s k) (t k) =
      (9 : ℤ) * (8 : ℤ) ^ L * (u T - u (i + L)) := by
    rw [hsum_blocks_Z]; exact hrec_sub.2
  -- Total block length B ≤ L
  have hB_le : ∑ k : Fin d, (t k - s k + 1) ≤ L := by
    have hcard : (Finset.univ.biUnion (fun k : Fin d => Finset.Icc (s k) (t k))).card =
        ∑ k : Fin d, (t k - s k + 1) := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.card_Icc]
      have := (hcov.1 k).1
      omega
    rw [← hcard]
    calc (Finset.univ.biUnion (fun k : Fin d => Finset.Icc (s k) (t k))).card
        ≤ (Finset.range L).card := Finset.card_le_card hsub_range
      _ = L := Finset.card_range L
  -- Adelic bounds for coordinate 0: X = 9 * (u j - u i)
  set X : ℚ := (9 : ℚ) * ((u j : ℚ) - (u i : ℚ))
  have huj_gt : u i < u j := horb.2.2.1 hij
  have hui_pos : 1 ≤ u i := horb.1 i
  have hX_inf : |(X : ℝ)| ≤ 9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j := by
    have hX_pos : (0 : ℝ) ≤ (X : ℝ) := by
      dsimp only [X]; push_cast
      have : (u i : ℝ) < (u j : ℝ) := by exact_mod_cast huj_gt
      linarith
    rw [abs_of_nonneg hX_pos]
    dsimp only [X]; push_cast
    have hgj := horb.2.2.2 j
    have hui_r : (1 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast hui_pos
    linarith
  have hX_sum_2 : (padicNorm 2 (X + ∑ k : Fin d, mismatchBlockQ ε (s k) (t k)) : ℝ) ≤
      (8 : ℝ) ^ (-(L : ℤ)) := by
    rw [hQ_id]
    have hmul : padicNorm 2 ((9 : ℚ) * (8 / 9 : ℚ) ^ L * ((u T : ℚ) - (u (i + L) : ℚ))) =
        padicNorm 2 9 * (padicNorm 2 (8 / 9 : ℚ)) ^ L * padicNorm 2 ((u T - u (i + L) : ℤ) : ℚ) := by
      rw [padicNorm.mul, padicNorm.mul, padicNorm_pow_44b]
      push_cast; rfl
    rw [hmul]
    push_cast
    have h9_2 : (padicNorm 2 (9 : ℚ) : ℝ) = 1 := by
      rw [padicNorm.eq_zpow_of_ne_zero (by norm_num)]
      have : padicValRat 2 (9 : ℚ) = 0 := by
        rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
        have : multiplicity 2 9 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
        simp [this]
      rw [this]; norm_num
    have h89_2 : (padicNorm 2 (8 / 9 : ℚ) : ℝ) = (8 : ℝ) ^ (-(1 : ℤ)) := by
      rw [padicNorm.eq_zpow_of_ne_zero (by norm_num)]
      have hv : padicValRat 2 (8 / 9 : ℚ) = 3 := by
        rw [div_eq_mul_inv, padicValRat.mul (by norm_num) (by norm_num),
          padicValRat.inv, show (8 : ℚ) = ((2 : ℕ) : ℚ) ^ 3 by norm_num,
          padicValRat.pow, padicValRat.of_nat, Nat.Prime.multiplicity_self]
        have h9v : padicValRat 2 (9 : ℚ) = 0 := by
          rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
          have : multiplicity 2 9 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
          simp [this]
        rw [h9v]; norm_num
      rw [hv]; norm_num
    rw [h9_2, h89_2, one_mul]
    have hpow : ((8 : ℝ) ^ (-(1 : ℤ))) ^ L = (8 : ℝ) ^ (-(L : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) (by simpa using padicNorm_int_le_one 2 (u T - u (i + L)))
  have hX_3 : (padicNorm 3 X : ℝ) ≤ (9 : ℝ) ^ (-(1 : ℤ)) := by
    have hX_eq : X = (9 : ℚ) * ((u j - u i : ℤ) : ℚ) := by dsimp only [X]; push_cast; ring
    rw [hX_eq, padicNorm.mul]
    push_cast
    have h9_3 : (padicNorm 3 (9 : ℚ) : ℝ) = (9 : ℝ) ^ (-(1 : ℤ)) := by
      rw [padicNorm.eq_zpow_of_ne_zero (by norm_num)]
      have hv : padicValRat 3 (9 : ℚ) = 2 := by
        rw [show (9 : ℚ) = ((3 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow,
          padicValRat.of_nat, Nat.Prime.multiplicity_self]
        norm_num
      rw [hv]; norm_num
    rw [h9_3]
    exact mul_le_of_le_one_right (by positivity) (by simpa using padicNorm_int_le_one 3 (u j - u i))
  -- Product bound across all d + 1 coordinates
  have hprod_le : movingShiftAdelicProduct u b i j d s t ≤
      ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ)) := by
    unfold movingShiftAdelicProduct
    dsimp only
    set x : Fin d → ℚ := fun k => mismatchBlockQ ε (s k) (t k)
    have hrearr :
        (|(X : ℝ)| * ∏ k : Fin d, |(x k : ℝ)|) *
        ((padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * ∏ k : Fin d, (padicNorm 2 (x k) : ℝ)) *
        ((padicNorm 3 X : ℝ) * ∏ k : Fin d, (padicNorm 3 (x k) : ℝ)) =
        (|(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * (padicNorm 3 X : ℝ)) *
        ∏ k : Fin d, (|(x k : ℝ)| * (padicNorm 2 (x k) : ℝ) * (padicNorm 3 (x k) : ℝ)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    rw [hrearr]
    have h0_nn : 0 ≤ |(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * (padicNorm 3 X : ℝ) := by
      have h2nn : 0 ≤ (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
      have h3nn : 0 ≤ (padicNorm 3 X : ℝ) := by exact_mod_cast padicNorm.nonneg _
      positivity
    have h0_le : |(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * (padicNorm 3 X : ℝ) ≤
        ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(L : ℤ)) := by
      have h1 : |(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * (padicNorm 3 X : ℝ) ≤
          (9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j) * (8 : ℝ) ^ (-(L : ℤ)) * (9 : ℝ) ^ (-(1 : ℤ)) := by
        have h2nn : 0 ≤ (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
        have h3nn : 0 ≤ (padicNorm 3 X : ℝ) := by exact_mod_cast padicNorm.nonneg _
        have hmul1 : |(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) ≤
            (9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j) * (8 : ℝ) ^ (-(L : ℤ)) :=
          mul_le_mul hX_inf hX_sum_2 h2nn (by
            have : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ u 0 + 1)
            positivity)
        exact mul_le_mul hmul1 hX_3 h3nn (by
          have : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ u 0 + 1)
          positivity)
      have heq0 : (9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j) * (8 : ℝ) ^ (-(L : ℤ)) * (9 : ℝ) ^ (-(1 : ℤ)) =
          ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(L : ℤ)) := by
        have hjL : j + L = T := by omega
        rw [← hjL, pow_add, div_pow, div_pow, zpow_neg, zpow_neg, zpow_neg,
          zpow_natCast, zpow_natCast, zpow_one]
        field_simp
      linarith
    have hk_le : ∏ k : Fin d, (|(x k : ℝ)| * (padicNorm 2 (x k) : ℝ) * (padicNorm 3 (x k) : ℝ)) ≤
        (9 : ℝ) ^ (∑ k : Fin d, (t k - s k + 1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine finset_prod_le_prod_nonneg_44b Finset.univ _ _ (fun k _ => ?_) (fun k _ => ?_)
      · have h2nn : 0 ≤ (padicNorm 2 (x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
        have h3nn : 0 ≤ (padicNorm 3 (x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
        positivity
      · have hk_spec := hcov.1 k
        have hinf := mismatchBlock_archimedean_bound ε hε_vals (s k) (t k)
        have hv2 := (mismatchBlock_exact_two_adic_valuation ε hε_vals hk_spec.1 hk_spec.2.1 hk_spec.2.2.1).2.2.2.2.2
        have hv3 := (mismatchBlock_exact_three_adic_valuation ε hε_vals hk_spec.1 hk_spec.2.1 hk_spec.2.2.2).2.2.2.2.2
        rw [hv2, hv3]
        have hmul_k : |(x k : ℝ)| * (8 : ℝ) ^ (-(s k : ℤ)) * (9 : ℝ) ^ (t k) ≤
            (9 * (8 / 9 : ℝ) ^ (s k)) * (8 : ℝ) ^ (-(s k : ℤ)) * (9 : ℝ) ^ (t k) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinf (by positivity)) (by positivity)
        have hsimp : (9 * (8 / 9 : ℝ) ^ (s k)) * (8 : ℝ) ^ (-(s k : ℤ)) * (9 : ℝ) ^ (t k) =
            (9 : ℝ) ^ (t k - s k + 1) := by
          rw [div_pow, zpow_neg, zpow_natCast]
          have htk : (9 : ℝ) ^ (t k) = (9 : ℝ) ^ (t k - s k) * (9 : ℝ) ^ (s k) := by
            rw [← pow_add, Nat.sub_add_cancel hk_spec.1]
          rw [htk, pow_succ]
          field_simp
        linarith
    have hprod_nn : 0 ≤ ∏ k : Fin d, (|(x k : ℝ)| * (padicNorm 2 (x k) : ℝ) * (padicNorm 3 (x k) : ℝ)) := by
      refine Finset.prod_nonneg fun k _ => ?_
      have h2nn : 0 ≤ (padicNorm 2 (x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
      have h3nn : 0 ≤ (padicNorm 3 (x k) : ℝ) := by exact_mod_cast padicNorm.nonneg _
      positivity
    have hcombine :
        (|(X : ℝ)| * (padicNorm 2 (X + ∑ k : Fin d, x k) : ℝ) * (padicNorm 3 X : ℝ)) *
        ∏ k : Fin d, (|(x k : ℝ)| * (padicNorm 2 (x k) : ℝ) * (padicNorm 3 (x k) : ℝ)) ≤
        (((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(L : ℤ))) *
        (9 : ℝ) ^ (∑ k : Fin d, (t k - s k + 1)) :=
      mul_le_mul h0_le hk_le hprod_nn (by
        have : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ u 0 + 1)
        positivity)
    have hG_eq : (9 : ℝ) ^ (-(L : ℤ)) * (9 : ℝ) ^ (∑ k : Fin d, (t k - s k + 1)) = (9 : ℝ) ^ (-(G : ℤ)) := by
      rw [← zpow_natCast (9 : ℝ), ← zpow_add₀ (by norm_num : (9 : ℝ) ≠ 0)]
      congr 1
      have hsub : (G : ℤ) = (L : ℤ) - ((∑ k : Fin d, (t k - s k + 1) : ℕ) : ℤ) :=
        Nat.cast_sub hB_le
      omega
    linarith [show (((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(L : ℤ))) *
        (9 : ℝ) ^ (∑ k : Fin d, (t k - s k + 1)) =
        ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ)) by
      rw [mul_assoc, hG_eq]]
  -- Cleared integer vector height bounds
  have hv0_height : |(9 : ℤ) ^ (L + 1) * (u j - u i)| ≤ 18 * (u 0 + 1) * (9 : ℤ) ^ T := by
    have hreal : (|(9 : ℤ) ^ (L + 1) * (u j - u i)| : ℝ) ≤ (18 * (u 0 + 1) * (9 : ℤ) ^ T : ℝ) := by
      have heq : ((9 : ℤ) ^ (L + 1) * (u j - u i) : ℝ) = (9 : ℝ) ^ L * (X : ℝ) := by
        dsimp only [X]; push_cast; rw [pow_succ]; ring
      rw [show (|(9 : ℤ) ^ (L + 1) * (u j - u i)| : ℝ) = |((9 : ℤ) ^ (L + 1) * (u j - u i) : ℝ)| by
        push_cast; rfl, heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ L)]
      have h8j : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hjL : j + L = T := by omega
      have h1 : (9 : ℝ) ^ L * |(X : ℝ)| ≤ (9 : ℝ) ^ L * (9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hX_inf (by positivity)
      have h2 : (9 : ℝ) ^ L * (9 * ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ j) ≤
          9 * ((u 0 : ℝ) + 1) * (9 : ℝ) ^ T := by
        rw [div_pow, ← hjL, pow_add]
        have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ u 0 + 1)
        have hdiv : (9 : ℝ) ^ j / (8 : ℝ) ^ j ≤ (9 : ℝ) ^ j :=
          div_le_self (by positivity) h8j
        have h9L : (0 : ℝ) ≤ (9 : ℝ) ^ L := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 9 * ((u 0 : ℝ) + 1) * (9 : ℝ) ^ L)]
      have h3 : 9 * ((u 0 : ℝ) + 1) * (9 : ℝ) ^ T ≤ (18 * (u 0 + 1) * (9 : ℤ) ^ T : ℝ) := by
        push_cast
        have hu0_nn : (0 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ u 0 + 1)
        have h9T : (0 : ℝ) ≤ (9 : ℝ) ^ T := by positivity
        nlinarith
      linarith
    exact_mod_cast hreal
  have hvk_height : ∀ k : Fin d, |clearedBlockZ ε L (s k) (t k)| ≤ 18 * (u 0 + 1) * (9 : ℤ) ^ T := by
    intro k
    have hreal : (|clearedBlockZ ε L (s k) (t k)| : ℝ) ≤ (18 * (u 0 + 1) * (9 : ℤ) ^ T : ℝ) := by
      have hmul := nine_pow_mul_mismatchBlockQ ε (s := s k) (hcov.1 k).2.1
      have hcast : (clearedBlockZ ε L (s k) (t k) : ℝ) = (9 : ℝ) ^ L * (mismatchBlockQ ε (s k) (t k) : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hmul
        push_cast at this
        exact this.symm
      rw [hcast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (9 : ℝ) ^ L)]
      have hinf := mismatchBlock_archimedean_bound ε hε_vals (s k) (t k)
      have h89_le1 : (8 / 9 : ℝ) ^ (s k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h9LT : (9 : ℝ) ^ L ≤ (9 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
      have hu0_ge : (1 : ℝ) ≤ (u 0 : ℝ) + 1 := by exact_mod_cast (by omega : (1 : ℤ) ≤ u 0 + 1)
      have h1 : (9 : ℝ) ^ L * |(mismatchBlockQ ε (s k) (t k) : ℝ)| ≤ (9 : ℝ) ^ L * (9 * (8 / 9 : ℝ) ^ (s k)) :=
        mul_le_mul_of_nonneg_left hinf (by positivity)
      have h2 : (9 : ℝ) ^ L * (9 * (8 / 9 : ℝ) ^ (s k)) ≤ 9 * (9 : ℝ) ^ T := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) L]
      have h3 : 9 * (9 : ℝ) ^ T ≤ (18 * (u 0 + 1) * (9 : ℤ) ^ T : ℝ) := by
        push_cast
        have h9T : (0 : ℝ) ≤ (9 : ℝ) ^ T := by positivity
        nlinarith
      linarith
    exact_mod_cast hreal
  exact ⟨hQ_id, hZ_id, hB_le, hprod_le, hv0_height, hvk_height⟩

/-- **Explicit Zero-Axiom Moving-Shift Gap Consequence (`PadicSubspaceConsequence`):**
Fixed-`d_max` moving-shift matching-length bound `G ≤ (log(9/8)/log 9 + ε) * T` for all sufficiently
large `T` and all `0 ≤ i < j < T` whose mismatches are covered by `≤ d_max` disjoint blocks. -/
def PadicSubspaceConsequence (b : ℕ → Bool) : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε → ∃ T₀ : ℕ, ∀ (T i j d : ℕ) (s t : Fin d → ℕ),
    T₀ ≤ T → i < j → j < T → d ≤ d_max →
    DisjointBlockCover (movingShiftMismatch (fun n => (bitNat b n : ℤ)) i j) (T - j) d s t →
    (movingShiftMatchLen (T - j) d s t : ℝ) ≤
      (Real.log (9 / 8 : ℝ) / Real.log 9 + ε) * (T : ℝ)

/-- **Explicit Zero-Axiom `p`-adic Subspace-Theorem Product Lower Bound (`PadicSubspaceProductLowerBound`):**
Direct Schlickewei-type lower bound `C * 9^{-ε T} ≤ movingShiftAdelicProduct` for fixed `d ≤ d_max`. -/
def PadicSubspaceProductLowerBound (u : ℕ → ℕ) (b : ℕ → Bool) : Prop :=
  ∀ (d_max : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ,
    ∀ (T i j d : ℕ) (s t : Fin d → ℕ),
      T₀ ≤ T → i < j → j < T → d ≤ d_max →
      DisjointBlockCover (movingShiftMismatch (fun n => (bitNat b n : ℤ)) i j) (T - j) d s t →
      C * (9 : ℝ) ^ (-(ε * (T : ℝ))) ≤
        movingShiftAdelicProduct (fun n => (u n : ℤ)) (fun n => (bitNat b n : ℤ)) i j d s t

/-- **Pillar 1.4a (`padicSubspaceProduct_implies_gap_consequence`):**
Unconditionally derives `PadicSubspaceConsequence b` from `PadicSubspaceProductLowerBound u b` via
our exact `{∞, 2, 3}` product upper bound `moving_shift_adelic_product_and_height_bound`. -/
theorem padicSubspaceProduct_implies_gap_consequence {u : ℕ → ℕ} {b : ℕ → Bool}
    (hu0 : 1 ≤ u 0) (hrec : ∀ t, 8 * u (t + 1) = 9 * u t + bitNat b t)
    (hsub : PadicSubspaceProductLowerBound u b) :
    PadicSubspaceConsequence b := by
  intro d_max ε hε
  obtain ⟨C, hC, T₁, hT₁⟩ := hsub d_max (ε / 2) (by linarith)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) + 1 := by positivity
  -- Choose T₂ large enough that log((u_0 + 1) / C) / log 9 ≤ (ε / 2) * T
  let B : ℝ := |Real.log (((u 0 : ℝ) + 1) / C)| / Real.log 9
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt (B / (ε / 2))
  refine ⟨max T₁ (max T₂ 1), fun T i j d s t hT hij hjT hd hcov => ?_⟩
  have hT_ge1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : T₂ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
    exact_mod_cast this
  have hlow := hT₁ T i j d s t hT_ge1 hij hjT hd hcov
  have hbinZ : ∀ n, (bitNat b n : ℤ) = 0 ∨ (bitNat b n : ℤ) = 1 := fun n => by
    unfold bitNat; cases b n <;> simp
  have hrecZ : ∀ n, 8 * (u (n + 1) : ℤ) = 9 * (u n : ℤ) + (bitNat b n : ℤ) := fun n => by
    exact_mod_cast hrec n
  have hupp := (moving_shift_adelic_product_and_height_bound
    (fun n => (u n : ℤ)) (fun n => (bitNat b n : ℤ)) (by exact_mod_cast hu0) hbinZ hrecZ
    hij hjT s t hcov).2.2.2.1
  set G := movingShiftMatchLen (T - j) d s t
  have hcomb : C * (9 : ℝ) ^ (-(ε / 2 * (T : ℝ))) ≤
      ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ)) := le_trans hlow hupp
  have hlhs_pos : 0 < C * (9 : ℝ) ^ (-(ε / 2 * (T : ℝ))) :=
    mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  have hrhs_pos : 0 < ((u 0 : ℝ) + 1) * (9 / 8 : ℝ) ^ T * (9 : ℝ) ^ (-(G : ℤ)) := by
    have h9z : (0 : ℝ) < (9 : ℝ) ^ (-(G : ℤ)) := by positivity
    positivity
  have hlog_le := Real.log_le_log hlhs_pos hcomb
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 9),
    Real.log_mul (mul_pos hu0_pos (by positivity)).ne' (by positivity),
    Real.log_mul hu0_pos.ne' (by positivity),
    Real.log_pow, Real.log_zpow] at hlog_le
  have hG_bound : (G : ℝ) * Real.log 9 ≤
      Real.log (((u 0 : ℝ) + 1) / C) + (T : ℝ) * Real.log (9 / 8 : ℝ) +
      (ε / 2 * (T : ℝ)) * Real.log 9 := by
    rw [Real.log_div hu0_pos.ne' hC.ne']
    push_cast at hlog_le
    linarith
  have hG_div : (G : ℝ) ≤
      Real.log (((u 0 : ℝ) + 1) / C) / Real.log 9 +
      (Real.log (9 / 8 : ℝ) / Real.log 9 + ε / 2) * (T : ℝ) := by
    have h1 := (le_div_iff₀ hlog9).mpr hG_bound
    have h2 : (Real.log (((u 0 : ℝ) + 1) / C) + (T : ℝ) * Real.log (9 / 8 : ℝ) +
        ε / 2 * (T : ℝ) * Real.log 9) / Real.log 9 =
        Real.log (((u 0 : ℝ) + 1) / C) / Real.log 9 +
        (Real.log (9 / 8 : ℝ) / Real.log 9 + ε / 2) * (T : ℝ) := by
      field_simp [hlog9.ne']; ring
    linarith
  have hconst_le : Real.log (((u 0 : ℝ) + 1) / C) / Real.log 9 ≤ (ε / 2) * (T : ℝ) := by
    have hB1 : Real.log (((u 0 : ℝ) + 1) / C) / Real.log 9 ≤ B :=
      div_le_div_of_nonneg_right (le_abs_self _) hlog9.le
    have hB2 : B < (ε / 2) * (T₂ : ℝ) := by
      have := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by linarith)).mp hT₂
      linarith
    have hT2_le : (T₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
    nlinarith
  linarith

/-- Any subset `M ⊆ Finset.range L` of mismatch indices admits a singleton `DisjointBlockCover`
with `d = M.card` and matching length `G = L - M.card`. -/
private lemma exists_singleton_block_cover (ε : ℕ → ℤ) (L : ℕ) :
    let M := (Finset.range L).filter (fun r => ε r ≠ 0)
    ∃ (s t : Fin M.card → ℕ),
      DisjointBlockCover ε L M.card s t ∧
      movingShiftMatchLen L M.card s t = L - M.card := by
  intro M
  let e : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let s : Fin M.card → ℕ := fun k => (e k).1
  refine ⟨s, s, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    have hmem := Finset.mem_filter.mp (e k).2
    exact ⟨le_rfl, Finset.mem_range.mp hmem.1, hmem.2, hmem.2⟩
  · intro k₁ k₂ hne
    rw [Finset.Icc_self, Finset.Icc_self, Finset.disjoint_singleton]
    intro heq
    exact hne (e.injective (Subtype.ext heq))
  · intro r hr hε
    have hmem : r ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hε⟩
    refine ⟨e.symm ⟨r, hmem⟩, ?_⟩
    rw [Finset.Icc_self, Finset.mem_singleton]
    dsimp only [s]
    have := e.apply_symm_apply ⟨r, hmem⟩
    exact (congrArg Subtype.val this).symm
  · unfold movingShiftMatchLen
    simp

/-- **Pillar 1.4b (`padic_subspace_implies_runCount_div_log_tendsto_top`):**
Unconditionally proves that `PadicSubspaceConsequence b` implies
`Tendsto (fun T : ℕ => (runCount b T : ℝ) / Real.log (T : ℝ)) atTop atTop`,
and hence excludes every `O(log T)`-run binary word (using dyadic intervals `[2^k, 2^{k+1})`)
from both `RealizesNineEighths` and `RealizesPairedCollatz`! -/
theorem padic_subspace_implies_runCount_div_log_tendsto_top (b : ℕ → Bool)
    (hsub : PadicSubspaceConsequence b) :
    Tendsto (fun T : ℕ => (runCount b T : ℝ) / Real.log (T : ℝ)) atTop atTop ∧
    (¬ ∃ C : ℝ, ∀ T ≥ 2, (runCount b T : ℝ) ≤ C * Real.log (T : ℝ)) := by
  have hlog_ratio : Real.log (9 / 8 : ℝ) / Real.log 9 < 1 / 4 := by
    have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog9]
    have hpow : (9 / 8 : ℝ) ^ 4 < 9 := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have htend : Tendsto (fun T : ℕ => (runCount b T : ℝ) / Real.log (T : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    set Mpos : ℝ := max M 1
    have hMpos : 1 ≤ Mpos := le_max_right _ _
    set d_max : ℕ := Nat.floor (4 * Mpos * Real.log 2)
    obtain ⟨T₀, hT₀⟩ := hsub d_max (1 / 8) (by norm_num)
    -- Pick K₀ large enough that 2^{K₀ + 1} ≥ T₀ and 2^{K₀} > 8 * (d_max + 2)
    let K₀ : ℕ := max T₀ (8 * (d_max + 2))
    let T_bound : ℕ := 2 ^ (2 * K₀ + 2)
    refine ⟨T_bound, fun T hT => ?_⟩
    by_contra hlt
    push Not at hlt
    have hT_ge2 : 2 ≤ T := le_trans (by
      have : 2 ^ 1 ≤ 2 ^ (2 * K₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this) hT
    have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hrun_le : (runCount b T : ℝ) ≤ Mpos * Real.log (T : ℝ) := by
      have h1 : (runCount b T : ℝ) < M * Real.log (T : ℝ) := (div_lt_iff₀ hlogT_pos).mp hlt
      have hMle : M ≤ Mpos := le_max_left _ _
      nlinarith
    -- Dyadic scales k ∈ [K / 2, K) where K = Nat.log 2 T
    set K := Nat.log 2 T
    have hK_ge : 2 * K₀ + 2 ≤ K := by
      have h1 : Nat.log 2 (2 ^ (2 * K₀ + 2)) ≤ Nat.log 2 T := Nat.log_mono_right hT
      simpa [Nat.log_pow (by decide : 1 < 2)] using h1
    have h2K_le : 2 ^ K ≤ T := Nat.pow_log_le_self 2 (by omega)
    have hT_lt_2K1 : T < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    let c : ℕ → ℕ := fun k =>
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).filter (fun t => b t ≠ b (t + 1))).card
    -- Pairwise disjoint dyadic intervals inside range (T - 1)
    let Iset : Finset ℕ := Finset.Ico (K / 2) K
    have hI_nonempty : Iset.Nonempty := Finset.nonempty_Ico.mpr (by omega)
    have hdisj : Set.PairwiseDisjoint (Iset : Set ℕ)
        (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).filter (fun t => b t ≠ b (t + 1))) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht₂).1
      rcases lt_or_gt_of_ne hne with hlt12 | hgt12
      · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt12
        omega
      · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hgt12
        omega
    have hsub_all : Iset.biUnion
        (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).filter (fun t => b t ≠ b (t + 1))) ⊆
        (Finset.range (T - 1)).filter (fun t => b t ≠ b (t + 1)) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      obtain ⟨k, hkI, htk⟩ := ht
      have hk_lt : k < K := (Finset.mem_Ico.mp hkI).2
      have hfilt := Finset.mem_filter.mp htk
      have ht_lt : t < 2 ^ (k + 1) - 1 := (Finset.mem_Ico.mp hfilt.1).2
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfilt.2⟩
    have hsum_c : ∑ k ∈ Iset, c k ≤ runCount b T := by
      have hcard_u : (Iset.biUnion
          (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1) - 1)).filter (fun t => b t ≠ b (t + 1)))).card =
          ∑ k ∈ Iset, c k := Finset.card_biUnion hdisj
      rw [← hcard_u]
      calc _ ≤ ((Finset.range (T - 1)).filter (fun t => b t ≠ b (t + 1))).card :=
            Finset.card_le_card hsub_all
        _ ≤ runCount b T := by unfold runCount; rw [ite_eq_right (by omega)]; omega
    -- Pigeonhole: some k ∈ Iset has c k ≤ d_max
    have hex_k : ∃ k ∈ Iset, c k ≤ d_max := by
      by_contra hall
      push Not at hall
      have hsum_ge : Iset.card * (d_max + 1) ≤ ∑ k ∈ Iset, c k := by
        calc Iset.card * (d_max + 1)
            = ∑ _k ∈ Iset, (d_max + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ k ∈ Iset, c k := Finset.sum_le_sum fun k hk => hall k hk
      have hIcard : Iset.card = K - K / 2 := Nat.card_Ico (K / 2) K
      have hlogT_le : Real.log (T : ℝ) ≤ (K + 1 : ℝ) * Real.log 2 := by
        have h1 : (T : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast hT_lt_2K1.le
        have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < T)) h1
        rw [Real.log_pow] at h2
        push_cast at h2 ⊢
        exact h2
      have hK_ineq : (K + 1 : ℝ) ≤ 4 * (Iset.card : ℝ) := by
        rw [hIcard]
        have : K + 1 ≤ 4 * (K - K / 2) := by omega
        exact_mod_cast this
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hfl : 4 * Mpos * Real.log 2 < (d_max + 1 : ℝ) := Nat.lt_floor_add_one _
      have hIcard_pos : (0 : ℝ) < (Iset.card : ℝ) := by
        rw [hIcard]; exact_mod_cast (show 0 < K - K / 2 by omega)
      have hsum_gt : Mpos * Real.log (T : ℝ) < (∑ k ∈ Iset, c k : ℝ) := by
        have h1 : Mpos * Real.log (T : ℝ) ≤ Mpos * ((K + 1 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogT_le (by linarith)
        have h2 : Mpos * ((K + 1 : ℝ) * Real.log 2) ≤ (Iset.card : ℝ) * (4 * Mpos * Real.log 2) := by
          nlinarith [mul_pos (show 0 < Mpos by linarith) hlog2_pos]
        have h3 : (Iset.card : ℝ) * (4 * Mpos * Real.log 2) < (Iset.card : ℝ) * (d_max + 1 : ℝ) :=
          mul_lt_mul_of_pos_left hfl hIcard_pos
        have h4 : (Iset.card : ℝ) * (d_max + 1 : ℝ) ≤ (∑ k ∈ Iset, c k : ℝ) := by
          exact_mod_cast hsum_ge
        linarith
      have hsum_le_r : (∑ k ∈ Iset, c k : ℝ) ≤ (runCount b T : ℝ) := by exact_mod_cast hsum_c
      linarith
    obtain ⟨k, hkI, hck_le⟩ := hex_k
    have hk_ge : K₀ ≤ k := by have := (Finset.mem_Ico.mp hkI).1; omega
    -- Apply PadicSubspaceConsequence at T' = 2^{k+1}, i = 2^k, j = 2^k + 1, L' = 2^k - 1
    set T' : ℕ := 2 ^ (k + 1)
    set i' : ℕ := 2 ^ k
    set j' : ℕ := 2 ^ k + 1
    have h2k_gt : 8 * (d_max + 2) < 2 ^ k := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 8 * (d_max + 2) ≤ K₀ := le_max_right _ _
      omega
    have hT'_ge : T₀ ≤ T' := by
      have h1 : T₀ ≤ K₀ := le_max_left _ _
      have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    have hij' : i' < j' := by omega
    have hjT' : j' < T' := by
      have : T' = 2 * 2 ^ k := by dsimp only [T']; rw [pow_succ']
      omega
    set L' : ℕ := T' - j'
    have hL'_eq : L' = 2 ^ k - 1 := by
      have : T' = 2 * 2 ^ k := by dsimp only [T']; rw [pow_succ']
      omega
    let ε' := movingShiftMismatch (fun n => (bitNat b n : ℤ)) i' j'
    obtain ⟨s, t, hcov, hmatch⟩ := exists_singleton_block_cover ε' L'
    -- The mismatch set has cardinality c k ≤ d_max
    have hcard_eq : ((Finset.range L').filter (fun r => ε' r ≠ 0)).card = c k := by
      dsimp only [c]
      refine Finset.card_bij (fun r _ => 2 ^ k + r) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          omega⟩, ?_⟩
        intro heq
        apply hr.2
        dsimp only [ε', movingShiftMismatch, i', j']
        rw [show 2 ^ k + 1 + r = 2 ^ k + r + 1 by omega]
        have hbit : bitNat b (2 ^ k + r + 1) = bitNat b (2 ^ k + r) := by
          unfold bitNat; rw [heq]
        rw [hbit, sub_self]
      · intro r₁ _ r₂ _ h; omega
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        refine ⟨t - 2 ^ k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
          omega), ?_⟩, by omega⟩
        intro h0
        apply ht.2
        dsimp only [ε', movingShiftMismatch, i', j'] at h0
        have hsub : (bitNat b (t + 1) : ℤ) = (bitNat b t : ℤ) := by
          rw [show 2 ^ k + 1 + (t - 2 ^ k) = t + 1 by omega,
            show 2 ^ k + (t - 2 ^ k) = t by omega] at h0
          linarith
        unfold bitNat at hsub
        cases hbt : b t <;> cases hbt1 : b (t + 1) <;> simp [hbt, hbt1] at hsub ⊢
    have hsub_bnd := hT₀ T' i' j' _ s t hT'_ge hij' hjT' (hcard_eq.symm ▸ hck_le) hcov
    rw [hmatch, hcard_eq, hL'_eq] at hsub_bnd
    -- Compare LHS ≥ 2^k - 1 - d_max with RHS < (1/4 + 1/8) * 2 * 2^k = (3/4) * 2^k
    have hT'_r : (T' : ℝ) = 2 * (2 ^ k : ℝ) := by
      have : T' = 2 * 2 ^ k := by dsimp only [T']; rw [pow_succ']
      exact_mod_cast this
    have hlhs_ge : ((2 ^ k : ℝ) - 1 - (d_max : ℝ)) ≤ ((2 ^ k - 1 - c k : ℕ) : ℝ) := by
      have hle : c k ≤ d_max := hck_le
      have hcast : ((2 ^ k - 1 - c k : ℕ) : ℝ) = (2 ^ k : ℝ) - 1 - (c k : ℝ) := by
        have h1 : 1 + c k ≤ 2 ^ k := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hcast]
      have : (c k : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hle
      linarith
    have hrhs_lt : (Real.log (9 / 8 : ℝ) / Real.log 9 + 1 / 8) * (T' : ℝ) < (3 / 4 : ℝ) * (2 ^ k : ℝ) := by
      rw [hT'_r]
      have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      nlinarith
    have hgap : (3 / 4 : ℝ) * (2 ^ k : ℝ) < (2 ^ k : ℝ) - 1 - (d_max : ℝ) := by
      have h2k_r : (8 * (d_max + 2) : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast h2k_gt
      linarith
    linarith
  refine ⟨htend, ?_⟩
  rintro ⟨C, hC⟩
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend (C + 1)
  set T := max N 2
  have h1 := hN T (le_max_left _ _)
  have h2 := hC T (le_max_right _ _)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by
    have : 2 ≤ T := le_max_right _ _
    exact_mod_cast (by omega : 1 < T))
  have h3 : (runCount b T : ℝ) / Real.log (T : ℝ) ≤ C := (div_le_iff₀ hlog_pos).mpr h2
  linarith

end Pillar1MovingShiftValuations

/-! ## Section 2: Pillar 2 — Complete `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` Tail-Reduction Equivalence -/

section Pillar2CantorTailReduction

private lemma padic_nine_mul_eightNinths_44b : (9 : ℤ_[2]) * padicEightNinths = 8 := by
  unfold padicEightNinths
  have h9 : (9 : ℤ_[2]) = (padicNineUnit : ℤ_[2]) := by
    unfold padicNineUnit
    exact (IsUnit.unit_spec _).symm
  conv_lhs => rw [h9]
  rw [mul_left_comm, Units.mul_inv, mul_one]

private lemma norm_padicEightNinths_44b : ‖padicEightNinths‖ = (1 / 8 : ℝ) := by
  unfold padicEightNinths
  rw [norm_mul, PadicInt.norm_units, mul_one]
  have h8 : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
  rw [h8, PadicInt.norm_p_pow]
  norm_num

private lemma cantor_ite_summable_44b (b : ℕ → Bool) :
    Summable (fun n : ℕ => if b n then padicEightNinths ^ n else 0) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1))
    (fun n => ?_)
  cases b n <;> simp [norm_padicEightNinths_44b]

private lemma cantor_term_eq_ite (b : ℕ → Bool) (n : ℕ) :
    (if b n then (1 : ℤ_[2]) else 0) * padicEightNinths ^ n =
      if b n then padicEightNinths ^ n else 0 := by
  cases b n <;> simp

/-- **Pillar 2.1 (`mem_cantorEightNinths_iff_hasSum`):**
Exact equivalence between Wave 37A's `cantorEightNinths` and the `HasSum` representation
`∃ b : ℕ → Bool, HasSum (fun n => if b n then padicEightNinths ^ n else 0) z`. -/
theorem mem_cantorEightNinths_iff_hasSum (z : ℤ_[2]) :
    z ∈ cantorEightNinths ↔
      ∃ b : ℕ → Bool, HasSum (fun n : ℕ => if b n then padicEightNinths ^ n else 0) z := by
  unfold cantorEightNinths
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    have hcongr : (fun n : ℕ => (if b n then (1 : ℤ_[2]) else 0) * padicEightNinths ^ n) =
        fun n : ℕ => if b n then padicEightNinths ^ n else 0 := funext (cantor_term_eq_ite b)
    rw [hcongr]
    exact (cantor_ite_summable_44b b).hasSum
  · rintro ⟨b, hsum⟩
    refine ⟨b, ?_⟩
    have hcongr : (fun n : ℕ => (if b n then (1 : ℤ_[2]) else 0) * padicEightNinths ^ n) =
        fun n : ℕ => if b n then padicEightNinths ^ n else 0 := funext (cantor_term_eq_ite b)
    rw [hcongr]
    exact hsum.tsum_eq.symm

private lemma padic_all_true_hasSum_nine :
    HasSum (fun n : ℕ => padicEightNinths ^ n) (9 : ℤ_[2]) := by
  have hs : Summable (fun n : ℕ => padicEightNinths ^ n) := by
    simpa using cantor_ite_summable_44b (fun _ => true)
  set S : ℤ_[2] := ∑' n : ℕ, padicEightNinths ^ n
  have hshift : S = 1 + padicEightNinths * S := by
    conv_lhs => dsimp only [S]; rw [hs.tsum_eq_zero_add, pow_zero]
    congr 1
    dsimp only [S]
    rw [← (hs.hasSum.mul_left padicEightNinths).tsum_eq]
    congr 1; funext n; rw [pow_succ']
  have h9 : (9 : ℤ_[2]) * S = 9 + 8 * S := by
    have h1 := congrArg ((9 : ℤ_[2]) * ·) hshift
    rw [mul_add, mul_one, ← mul_assoc, padic_nine_mul_eightNinths_44b] at h1
    exact h1
  have hS9 : S = 9 := by
    calc S = 9 * S - 8 * S := by ring
      _ = (9 + 8 * S) - 8 * S := by rw [h9]
      _ = 9 := by ring
  rw [← hS9]
  exact hs.hasSum

/-- **Pillar 2.2 (`cantor_eight_ninths_trivial_integer_witnesses`):**
Explicit `HasSum` certification of the four trivial integer points `{0, 1, 8, 9} ⊆ K_{8/9} ∩ ℤ`:
- `0` via `b = all false`,
- `1` via `b = (n == 0)`,
- `8` via `b = !(n == 0)` (`∑_{n ≥ 1} (8/9)^n = 8` in `ℤ_[2]`),
- `9` via `b = all true` (`∑_{n ≥ 0} (8/9)^n = 9` in `ℤ_[2]`). -/
theorem cantor_eight_ninths_trivial_integer_witnesses :
    HasSum (fun n : ℕ => if (fun _ => false) n then padicEightNinths ^ n else 0) (0 : ℤ_[2]) ∧
    HasSum (fun n : ℕ => if (n == 0) then padicEightNinths ^ n else 0) (1 : ℤ_[2]) ∧
    HasSum (fun n : ℕ => if !(n == 0) then padicEightNinths ^ n else 0) (8 : ℤ_[2]) ∧
    HasSum (fun n : ℕ => if (fun _ => true) n then padicEightNinths ^ n else 0) (9 : ℤ_[2]) ∧
    (({0, 1, 8, 9} : Set ℤ) ⊆ {z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths}) := by
  have h0 : HasSum (fun n : ℕ => if (fun _ => false) n then padicEightNinths ^ n else 0) (0 : ℤ_[2]) := by
    simp
  have h1 : HasSum (fun n : ℕ => if (n == 0) then padicEightNinths ^ n else 0) (1 : ℤ_[2]) := by
    have heq : (fun n : ℕ => if (n == 0) then padicEightNinths ^ n else 0) =
        fun n : ℕ => if n = 0 then (1 : ℤ_[2]) else 0 := by
      funext n; cases n <;> simp
    rw [heq]
    exact hasSum_ite_eq 0 (1 : ℤ_[2])
  have h9 : HasSum (fun n : ℕ => if (fun _ => true) n then padicEightNinths ^ n else 0) (9 : ℤ_[2]) := by
    simpa using padic_all_true_hasSum_nine
  have h8 : HasSum (fun n : ℕ => if !(n == 0) then padicEightNinths ^ n else 0) (8 : ℤ_[2]) := by
    have hsub := h9.sub h1
    have hcongr : (fun n : ℕ =>
        (if (fun _ => true) n then padicEightNinths ^ n else 0) -
        (if (n == 0) then padicEightNinths ^ n else 0)) =
        fun n : ℕ => if !(n == 0) then padicEightNinths ^ n else 0 := by
      funext n; cases n <;> simp
    rw [hcongr] at hsub
    simpa [show (9 : ℤ_[2]) - 1 = 8 by norm_num] using hsub
  refine ⟨h0, h1, h8, h9, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [Set.mem_ofPred_eq, mem_cantorEightNinths_iff_hasSum]
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => false, by simp⟩
  · exact ⟨fun n => n == 0, by simpa using h1⟩
  · exact ⟨fun n => !(n == 0), by simpa using h8⟩
  · exact ⟨fun _ => true, by simpa using h9⟩

/-- **Pillar 2.3a (`cantor_eight_ninths_complementation`):**
Complementation involution `b ↦ !b` sends `z ∈ K_{8/9}` to `9 - z ∈ K_{8/9}`, both in `ℤ_[2]` and
on `K_{8/9} ∩ ℤ`. -/
theorem cantor_eight_ninths_complementation :
    (∀ (b : ℕ → Bool) (z : ℤ_[2]),
      HasSum (fun n : ℕ => if b n then padicEightNinths ^ n else 0) z →
      HasSum (fun n : ℕ => if !b n then padicEightNinths ^ n else 0) ((9 : ℤ_[2]) - z)) ∧
    (∀ z : ℤ_[2], z ∈ cantorEightNinths ↔ (9 : ℤ_[2]) - z ∈ cantorEightNinths) ∧
    (∀ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ↔ ((9 - z : ℤ) : ℤ_[2]) ∈ cantorEightNinths) := by
  have hhas : ∀ (b : ℕ → Bool) (z : ℤ_[2]),
      HasSum (fun n : ℕ => if b n then padicEightNinths ^ n else 0) z →
      HasSum (fun n : ℕ => if !b n then padicEightNinths ^ n else 0) ((9 : ℤ_[2]) - z) := by
    intro b z hz
    have hsub := padic_all_true_hasSum_nine.sub hz
    have hcongr : (fun n : ℕ => padicEightNinths ^ n - if b n then padicEightNinths ^ n else 0) =
        fun n : ℕ => if !b n then padicEightNinths ^ n else 0 := by
      funext n; cases b n <;> simp
    rwa [hcongr] at hsub
  have hiff : ∀ z : ℤ_[2], z ∈ cantorEightNinths ↔ (9 : ℤ_[2]) - z ∈ cantorEightNinths := by
    intro z
    rw [mem_cantorEightNinths_iff_hasSum, mem_cantorEightNinths_iff_hasSum]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨fun n => !b n, hhas b z hb⟩
    · rintro ⟨b, hb⟩
      refine ⟨fun n => !b n, ?_⟩
      simpa [sub_sub_cancel] using hhas b ((9 : ℤ_[2]) - z) hb
  refine ⟨hhas, hiff, fun z => ?_⟩
  simpa using hiff (z : ℤ_[2])

/-- **Pillar 2.3b (`cantor_eight_ninths_int_tail_shift`):**
Exact tail-shift reduction on `K_{8/9} ∩ ℤ`: if `z ∈ ℤ` is witnessed in `K_{8/9}` by `b : ℕ → Bool`,
then `8 ∣ z - b_0` and `z' = 9 * (z - b_0) / 8` satisfies `8 * z' = 9 * (z - b_0)` AND is witnessed
in `K_{8/9}` by the shifted sequence `n ↦ b (n + 1)`. -/
theorem cantor_eight_ninths_int_tail_shift {z : ℤ} {b : ℕ → Bool}
    (hb : HasSum (fun n : ℕ => if b n then padicEightNinths ^ n else 0) (z : ℤ_[2])) :
    (8 : ℤ) ∣ z - (bitNat b 0 : ℤ) ∧
    let z' : ℤ := 9 * (z - (bitNat b 0 : ℤ)) / 8
    8 * z' = 9 * (z - (bitNat b 0 : ℤ)) ∧
    HasSum (fun n : ℕ => if b (n + 1) then padicEightNinths ^ n else 0) (z' : ℤ_[2]) := by
  set y : ℤ_[2] := ∑' n : ℕ, if b (n + 1) then padicEightNinths ^ n else 0
  have hy_sum : HasSum (fun n : ℕ => if b (n + 1) then padicEightNinths ^ n else 0) y :=
    (cantor_ite_summable_44b (fun n => b (n + 1))).hasSum
  have hz_eq : (z : ℤ_[2]) = ((bitNat b 0 : ℤ) : ℤ_[2]) + padicEightNinths * y := by
    rw [← hb.tsum_eq, (cantor_ite_summable_44b b).tsum_eq_zero_add]
    congr 1
    · unfold bitNat; cases b 0 <;> simp
    · rw [← (hy_sum.mul_left padicEightNinths).tsum_eq]
      congr 1; funext n
      cases b (n + 1) <;> simp [pow_succ']
  have hmul9 : ((9 * (z - (bitNat b 0 : ℤ)) : ℤ) : ℤ_[2]) = (8 : ℤ_[2]) * y := by
    have h1 := congrArg ((9 : ℤ_[2]) * ·) hz_eq
    rw [mul_add, ← mul_assoc, padic_nine_mul_eightNinths_44b] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hnorm_le : ‖((9 * (z - (bitNat b 0 : ℤ)) : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
    rw [hmul9, norm_mul]
    have h8 : ‖(8 : ℤ_[2])‖ = (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      have : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
      rw [this, PadicInt.norm_p_pow]; norm_num
    rw [h8]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hdvd9 : (8 : ℤ) ∣ 9 * (z - (bitNat b 0 : ℤ)) := by
    have h23 := (PadicInt.norm_int_le_pow_iff_dvd (p := 2)
      (k := 9 * (z - (bitNat b 0 : ℤ))) (n := 3)).mp hnorm_le
    simpa using h23
  have hdvd : (8 : ℤ) ∣ z - (bitNat b 0 : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd9
    exact ⟨q - (z - (bitNat b 0 : ℤ)), by omega⟩
  refine ⟨hdvd, ?_⟩
  dsimp only
  have hrec_z' : 8 * (9 * (z - (bitNat b 0 : ℤ)) / 8) = 9 * (z - (bitNat b 0 : ℤ)) :=
    Int.mul_ediv_cancel' hdvd9
  refine ⟨hrec_z', ?_⟩
  have h8eq : (8 : ℤ_[2]) * ((9 * (z - (bitNat b 0 : ℤ)) / 8 : ℤ) : ℤ_[2]) = (8 : ℤ_[2]) * y := by
    rw [← hmul9]
    exact_mod_cast hrec_z'
  have h8ne : (8 : ℤ_[2]) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    have h8 : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by norm_num
    rw [h8, PadicInt.norm_p_pow, norm_zero] at this
    norm_num at this
  have hy_eq : ((9 * (z - (bitNat b 0 : ℤ)) / 8 : ℤ) : ℤ_[2]) = y :=
    mul_left_cancel₀ h8ne h8eq
  rwa [hy_eq]

/-- **Pillar 2.4 (`cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz`):**
Complete tail-reduction equivalence uniting `K_{8/9} ∩ ℤ \ {0, 1, 8, 9}`, positive integral `9/8`
trajectories (`RealizesNineEighths`), and `{12, 21}^ℕ` Collatz trajectories directly on frozen
`Collatz.iter` (`RealizesPairedCollatz` via Wave 42A)! -/
theorem cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz :
    ((∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      (∃ b : ℕ → Bool, RealizesNineEighths b)) ∧
    ((∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      (∃ b : ℕ → Bool, RealizesPairedCollatz b)) ∧
    (({z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths} = ({0, 1, 8, 9} : Set ℤ)) ↔
      (∀ b : ℕ → Bool, ¬ RealizesNineEighths b)) ∧
    (({z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths} = ({0, 1, 8, 9} : Set ℤ)) ↔
      (∀ b : ℕ → Bool, ¬ RealizesPairedCollatz b)) := by
  have h37 := cantor_eight_ninths_int_intersection_iff_no_nine_eighths_orbit.1
  have h98_iff : (∃ b : ℕ → Bool, RealizesNineEighths b) ↔
      (∃ u : ℕ → ℕ, ∃ b : ℕ → ℕ,
        (∀ n, b n ≤ 1) ∧ (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + b n)) := by
    constructor
    · rintro ⟨b, u, hu0, hrec⟩
      have hu7 := realizesNineEighths_ge_seven hu0 hrec
      exact ⟨u, fun n => bitNat b n, fun n => bitNat_le_one b n,
        fun n => by have := hu7 n; omega, hrec⟩
    · rintro ⟨u, b, hb, hu3, hrec⟩
      refine ⟨fun n => decide (b n = 1), u, by have := hu3 0; omega, fun n => ?_⟩
      have hbit : bitNat (fun k => decide (b k = 1)) n = b n := by
        unfold bitNat
        have := hb n
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hbit]
      exact hrec n
  have hneg_98 : ({z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths} = ({0, 1, 8, 9} : Set ℤ)) ↔
      (∀ b : ℕ → Bool, ¬ RealizesNineEighths b) := by
    rw [h37, ← h98_iff, not_exists]
  have hneg_col : ({z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths} = ({0, 1, 8, 9} : Set ℤ)) ↔
      (∀ b : ℕ → Bool, ¬ RealizesPairedCollatz b) := by
    rw [hneg_98]
    exact forall_congr' fun b => not_congr (realizesPairedCollatz_iff_realizesNineEighths b).1.symm
  have h0189 := cantor_eight_ninths_trivial_integer_witnesses.2.2.2.2
  have hex_iff_ne : (∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      ({z : ℤ | (z : ℤ_[2]) ∈ cantorEightNinths} ≠ ({0, 1, 8, 9} : Set ℤ)) := by
    constructor
    · rintro ⟨z, hz, hnot⟩ heq
      exact hnot (by rw [← heq]; exact hz)
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      exact Set.Subset.antisymm (fun z hz => hall z hz) h0189
  have hpos_98 : (∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      (∃ b : ℕ → Bool, RealizesNineEighths b) := by
    rw [hex_iff_ne]
    constructor
    · intro hne
      by_contra hno
      push Not at hno
      exact hne (hneg_98.mpr hno)
    · rintro ⟨b, hb⟩ heq
      exact hneg_98.mp heq b hb
  have hpos_col : (∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      (∃ b : ℕ → Bool, RealizesPairedCollatz b) := by
    rw [hpos_98]
    exact exists_congr fun b => (realizesPairedCollatz_iff_realizesNineEighths b).1.symm
  exact ⟨hpos_98, hpos_col, hneg_98, hneg_col⟩

end Pillar2CantorTailReduction

/-! ## Section 3: Pillar 3 — Unconditional Coprime Binomial Irreducibility & Sparse-Box Support Non-Annihilation -/

section Pillar3CoprimeIrreducibility

private lemma padicValRat_two_zpow_three_zpow (A B : ℤ) :
    padicValRat 2 ((2 : ℚ) ^ A * (3 : ℚ) ^ B) = A ∧
    padicValRat 3 ((2 : ℚ) ^ A * (3 : ℚ) ^ B) = B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2ne : (2 : ℚ) ^ A ≠ 0 := by positivity
  have h3ne : (3 : ℚ) ^ B ≠ 0 := by positivity
  have hv22 : padicValRat 2 (2 : ℚ) = 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, Nat.Prime.multiplicity_self]
    rfl
  have hv23 : padicValRat 2 (3 : ℚ) = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    have : multiplicity 2 3 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    simp [this]
  have hv32 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    have : multiplicity 3 2 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    simp [this]
  have hv33 : padicValRat 3 (3 : ℚ) = 1 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, Nat.Prime.multiplicity_self]
    rfl
  constructor
  · rw [padicValRat.mul h2ne h3ne, padicValRat.zpow, padicValRat.zpow, hv22, hv23]; ring
  · rw [padicValRat.mul h2ne h3ne, padicValRat.zpow, padicValRat.zpow, hv32, hv33]; ring

/-- **Pillar 3.1a (`coprime_binomial_irreducible`):**
Unconditional irreducibility over `ℚ`: for ANY `m ≥ 1` and ANY integers `A, B : ℤ` with
`Nat.Coprime m (Nat.gcd A.natAbs B.natAbs)`, the binomial
`Polynomial.C ((2 : ℚ) ^ A * (3 : ℚ) ^ B) * Polynomial.X ^ m - 1 : Polynomial ℚ` is **IRREDUCIBLE**
over `ℚ`! (Elementary proof via complex root moduli and `2`-adic / `3`-adic valuations.) -/
theorem coprime_binomial_irreducible {m : ℕ} (hm : 1 ≤ m) (A B : ℤ)
    (hcop : Nat.Coprime m (Nat.gcd A.natAbs B.natAbs)) :
    Irreducible (Polynomial.C ((2 : ℚ) ^ A * (3 : ℚ) ^ B) * Polynomial.X ^ m - 1 : Polynomial ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set c : ℚ := (2 : ℚ) ^ A * (3 : ℚ) ^ B
  have hc_pos : (0 : ℚ) < c := by dsimp only [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  -- Reduce to monic polynomial P = X^m - C c⁻¹ by multiplying by the unit C c
  set P : Polynomial ℚ := Polynomial.X ^ m - Polynomial.C c⁻¹
  have hrel : Polynomial.C c * Polynomial.X ^ m - 1 = Polynomial.C c * P := by
    dsimp only [P]
    rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, map_one]
  rw [hrel]
  have hunit_c : IsUnit (Polynomial.C c : Polynomial ℚ) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)
  have hassoc : Associated P (Polynomial.C c * P) := ⟨hunit_c.unit, mul_comm _ _⟩
  rw [← hassoc.irreducible_iff]
  have hP_monic : P.Monic := by
    dsimp only [P]
    exact Polynomial.monic_X_pow_sub_C c⁻¹ (by omega)
  have hP_deg : P.natDegree = m := by
    dsimp only [P]
    exact Polynomial.natDegree_X_pow_sub_C c⁻¹
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_not_unit, fun f g hfg => ?_⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hf_nu, hg_nu⟩ := hneither
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hf_ne : f ≠ 0 := fun h0 => hP_ne (by rw [hfg, h0, zero_mul])
  have hg_ne : g ≠ 0 := fun h0 => hP_ne (by rw [hfg, h0, mul_zero])
  have hf_pos : 1 ≤ f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    apply hf_nu
    rw [hconst]
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 => hf_ne ?_)
    rw [hconst, hc0, map_zero]
  have hg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    apply hg_nu
    rw [hconst]
    refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 => hg_ne ?_)
    rw [hconst, hc0, map_zero]
  have hdeg_add : f.natDegree + g.natDegree = m := by
    rw [← hP_deg, hfg, Polynomial.natDegree_mul hf_ne hg_ne]
  set h : ℕ := f.natDegree
  have hh_lt : h < m := by omega
  -- Normalize f to monic f₁
  set lc : ℚ := f.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  set f₁ : Polynomial ℚ := Polynomial.C lc⁻¹ * f
  set g₁ : Polynomial ℚ := Polynomial.C lc * g
  have hf₁_monic : f₁.Monic := by
    dsimp only [f₁, lc]
    exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one f.natDegree
      (by rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)])
      (by rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, inv_mul_cancel₀ hlc_ne])
  have hf₁_deg : f₁.natDegree = h := by
    dsimp only [f₁, h]
    exact Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  have hf₁g₁ : f₁ * g₁ = P := by
    dsimp only [f₁, g₁]
    calc Polynomial.C lc⁻¹ * f * (Polynomial.C lc * g)
        = (Polynomial.C lc⁻¹ * Polynomial.C lc) * (f * g) := by ring
      _ = Polynomial.C (lc⁻¹ * lc) * P := by rw [← Polynomial.C_mul, hfg]
      _ = P := by rw [inv_mul_cancel₀ hlc_ne, map_one, one_mul]
  -- Map to ℂ where f₁ splits completely
  let F : Polynomial ℂ := f₁.map (algebraMap ℚ ℂ)
  let G : Polynomial ℂ := g₁.map (algebraMap ℚ ℂ)
  have hF_monic : F.Monic := hf₁_monic.map (algebraMap ℚ ℂ)
  have hF_splits : F.Splits := IsAlgClosed.splits F
  have hF_deg : F.natDegree = h := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hf₁_deg]
  have hFG : F * G = Polynomial.X ^ m - Polynomial.C (c⁻¹ : ℂ) := by
    dsimp only [F, G]
    rw [← Polynomial.map_mul, hf₁g₁]
    simp [P]
  -- Every complex root ζ of F has ‖ζ‖^m = c⁻¹
  have hroot_norm : ∀ ζ ∈ F.roots, ‖ζ‖ ^ m = (c⁻¹ : ℝ) := by
    intro ζ hζ
    have hF0 : F.eval ζ = 0 := (Polynomial.mem_roots hF_monic.ne_zero).mp hζ
    have hP0 : (F * G).eval ζ = 0 := by rw [Polynomial.eval_mul, hF0, zero_mul]
    rw [hFG, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hP0
    have hζm : ζ ^ m = (c⁻¹ : ℂ) := sub_eq_zero.mp hP0
    have hn := congrArg norm hζm
    rw [norm_pow] at hn
    have hc_inv_pos : (0 : ℝ) < (c⁻¹ : ℝ) := by exact_mod_cast inv_pos.mpr hc_pos
    rw [show (c⁻¹ : ℂ) = ((c⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc_inv_pos] at hn
    exact hn
  -- Compute ‖F.coeff 0‖^m = (c⁻¹)^h
  have hcoeff0 : F.coeff 0 = (-1 : ℂ) ^ F.natDegree * F.roots.prod :=
    hF_splits.coeff_zero_eq_prod_roots_of_monic hF_monic
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  have hnorm0 : ‖F.coeff 0‖ = (F.roots.map norm).prod := by
    rw [hcoeff0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_mprod]
  have hnorm0_pow : ‖F.coeff 0‖ ^ m = (c⁻¹ : ℝ) ^ h := by
    rw [hnorm0, ← Multiset.prod_map_pow]
    have hmap : Multiset.map (fun i => ‖i‖ ^ m) F.roots = F.roots.map (fun _ => (c⁻¹ : ℝ)) :=
      Multiset.map_congr rfl fun ζ hζ => hroot_norm ζ hζ
    rw [hmap, Multiset.map_const', Multiset.prod_replicate, ← hF_splits.natDegree_eq_card_roots, hF_deg]
  -- Pull back to ℚ: |f₁.coeff 0|^m = (c⁻¹)^h
  set r : ℚ := |f₁.coeff 0|
  have hF_coeff0_eq : ‖F.coeff 0‖ = (r : ℝ) := by
    dsimp only [F, r]
    rw [Polynomial.coeff_map]
    change ‖((f₁.coeff 0 : ℚ) : ℂ)‖ = ((|f₁.coeff 0| : ℚ) : ℝ)
    rw [show ((f₁.coeff 0 : ℚ) : ℂ) = (((f₁.coeff 0 : ℚ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    push_cast; rfl
  have hr_pow_real : ((r ^ m : ℚ) : ℝ) = ((c⁻¹ ^ h : ℚ) : ℝ) := by
    push_cast
    rw [← hF_coeff0_eq]
    exact hnorm0_pow
  have hr_pow_rat : r ^ m = c⁻¹ ^ h := Rat.cast_injective hr_pow_real
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hr_pow_rat
    have : (0 : ℚ) < c⁻¹ ^ h := pow_pos (inv_pos.mpr hc_pos) h
    linarith
  -- Express c⁻¹ ^ h = 2^(-A * h) * 3^(-B * h) and read off 2-adic and 3-adic valuations
  have hc_inv_pow : c⁻¹ ^ h = (2 : ℚ) ^ (-(A * (h : ℤ))) * (3 : ℚ) ^ (-(B * (h : ℤ))) := by
    dsimp only [c]
    rw [mul_inv, mul_pow, ← zpow_neg, ← zpow_neg, ← zpow_natCast ((2 : ℚ) ^ (-A)),
      ← zpow_natCast ((3 : ℚ) ^ (-B)), ← zpow_mul, ← zpow_mul]
    congr 2 <;> ring
  rw [hc_inv_pow] at hr_pow_rat
  have hval := padicValRat_two_zpow_three_zpow (-(A * (h : ℤ))) (-(B * (h : ℤ)))
  have hv2 : (m : ℤ) * padicValRat 2 r = -(A * (h : ℤ)) := by
    have h1 := congrArg (padicValRat 2) hr_pow_rat
    rw [padicValRat.pow, hval.1] at h1
    exact h1
  have hv3 : (m : ℤ) * padicValRat 3 r = -(B * (h : ℤ)) := by
    have h1 := congrArg (padicValRat 3) hr_pow_rat
    rw [padicValRat.pow, hval.2] at h1
    exact h1
  have hm_dvd_Ah : m ∣ A.natAbs * h := by
    have hz : (m : ℤ) ∣ A * (h : ℤ) := ⟨-(padicValRat 2 r), by linarith⟩
    have hn : m ∣ (A * (h : ℤ)).natAbs := Int.natCast_dvd.mp (by simpa using hz)
    simpa [Int.natAbs_mul] using hn
  have hm_dvd_Bh : m ∣ B.natAbs * h := by
    have hz : (m : ℤ) ∣ B * (h : ℤ) := ⟨-(padicValRat 3 r), by linarith⟩
    have hn : m ∣ (B * (h : ℤ)).natAbs := Int.natCast_dvd.mp (by simpa using hz)
    simpa [Int.natAbs_mul] using hn
  have hm_dvd_gcd : m ∣ Nat.gcd A.natAbs B.natAbs * h := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd hm_dvd_Ah hm_dvd_Bh
  have hm_dvd_h : m ∣ h := hcop.dvd_of_dvd_mul_left hm_dvd_gcd
  have hm_le_h : m ≤ h := Nat.le_of_dvd (by omega) hm_dvd_h
  omega

/-- **Pillar 3.1b (`coprime_signature_binomial_irreducible`):**
For ANY coprime signature `Nat.Coprime K S` and EVERY `m ≥ 1`, the Collatz signature binomial
`Polynomial.C ((2 : ℚ) ^ (S : ℤ) * (3 : ℚ) ^ (-(K : ℤ))) * Polynomial.X ^ m - 1 : Polynomial ℚ`
is unconditionally irreducible over `ℚ`! -/
theorem coprime_signature_binomial_irreducible {K S m : ℕ} (hcop : Nat.Coprime K S) (hm : 1 ≤ m) :
    Irreducible
      (Polynomial.C ((2 : ℚ) ^ (S : ℤ) * (3 : ℚ) ^ (-(K : ℤ))) * Polynomial.X ^ m - 1 : Polynomial ℚ) := by
  apply coprime_binomial_irreducible hm (S : ℤ) (-(K : ℤ))
  have hgcd : Nat.gcd (S : ℤ).natAbs (-(K : ℤ)).natAbs = 1 := by
    simpa [Int.natAbs_neg, Nat.gcd_comm] using hcop.gcd_eq_one
  rw [hgcd]
  exact Nat.coprime_one_right m

/-- **Pillar 3.2a (`b_span_no_lattice_collision`):**
For ANY support `S : Finset α` with `B`-coordinate `coordB : α → ℤ` whose span is strictly less
than `K` (`∀ u ∈ S, ∀ v ∈ S, |coordB u - coordB v| < K`), NO two elements of `S` can differ by a
nonzero integer multiple of any lattice vector `w` with `|w_B| ≥ K` (in particular `(S_sig, -K)`). -/
theorem b_span_no_lattice_collision {α : Type*} (S : Finset α) (coordB : α → ℤ) {K : ℕ}
    (hspan : ∀ u ∈ S, ∀ v ∈ S, |coordB u - coordB v| < (K : ℤ))
    {u v : α} (hu : u ∈ S) (hv : v ∈ S) {q wB : ℤ} (hwB : (K : ℤ) ≤ |wB|)
    (hdiff : coordB u - coordB v = q * wB) :
    q = 0 ∧ coordB u = coordB v := by
  have hlt := hspan u hu v hv
  rw [hdiff, abs_mul] at hlt
  have hq0 : q = 0 := by
    by_contra hne
    have hq1 : 1 ≤ |q| := Int.one_le_abs hne
    have hK_nn : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
    have : (K : ℤ) ≤ |q| * |wB| := by nlinarith
    omega
  subst hq0
  exact ⟨rfl, by omega⟩

/-- **Pillar 3.2b (`b_span_support_non_annihilation_domain`):**
Over ANY integral domain `R` with `[Algebra ℚ R]`, for `c ≠ 0` and `m ≥ 1`, the binomial
`F = C (algebraMap ℚ R c) * X ^ m - 1` CANNOT divide ANY nonzero polynomial `G : Polynomial R`
whose support span is strictly less than `m` (`∀ i ∈ G.support, ∀ j ∈ G.support, (i : ℤ) - (j : ℤ) < m`). -/
theorem b_span_support_non_annihilation_domain {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {c : ℚ} (hc : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) {G : Polynomial R} (hG : G ≠ 0)
    (hspan : ∀ i ∈ G.support, ∀ j ∈ G.support, (i : ℤ) - (j : ℤ) < (m : ℤ)) :
    ¬ ((Polynomial.C (algebraMap ℚ R c) * Polynomial.X ^ m - 1 : Polynomial R) ∣ G) := by
  set cR : R := algebraMap ℚ R c
  have hcR : cR ≠ 0 := by
    intro h0
    have h1 := congrArg (· * algebraMap ℚ R c⁻¹) h0
    rw [zero_mul, ← map_mul, mul_inv_cancel₀ hc, map_one] at h1
    exact one_ne_zero h1
  set F : Polynomial R := Polynomial.C cR * Polynomial.X ^ m - 1
  have hF_deg : F.natDegree = m := by
    have h1 : (Polynomial.C cR * Polynomial.X ^ m : Polynomial R).natDegree = m := by
      rw [Polynomial.natDegree_C_mul_X_pow m cR hcR]
    have h2 : (1 : Polynomial R).natDegree < (Polynomial.C cR * Polynomial.X ^ m : Polynomial R).natDegree := by
      rw [Polynomial.natDegree_one, h1]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  have hF_c0 : F.coeff 0 = -1 := by
    dsimp only [F]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega),
      mul_zero, Polynomial.coeff_one, ite_eq_left rfl, zero_sub]
  -- Factor out X^r where r = G.natTrailingDegree
  set r : ℕ := G.support.min' (Polynomial.support_nonempty.mpr hG)
  have hr_mem : r ∈ G.support := Finset.min'_mem _ _
  have hr_le : ∀ i ∈ G.support, r ≤ i := fun i hi => Finset.min'_le _ i hi
  -- Write G = X^r * H with H ≠ 0 and H.natDegree < m
  let H : Polynomial R := ∑ i ∈ G.support, Polynomial.C (G.coeff i) * Polynomial.X ^ (i - r)
  have hG_eq : G = Polynomial.X ^ r * H := by
    dsimp only [H]
    rw [Finset.mul_sum]
    conv_lhs => rw [G.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (hr_le i hi)]
  have hH_ne : H ≠ 0 := fun h0 => hG (by rw [hG_eq, h0, mul_zero])
  have hH_deg : H.natDegree < m := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le G.support _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i hi => ?_⟩
    have hi_le : i - r < m := by
      have := hspan i hi r hr_mem
      have := hr_le i hi
      omega
    have hdeg_term : (Polynomial.C (G.coeff i) * Polynomial.X ^ (i - r) : Polynomial R).natDegree ≤ i - r := by
      by_cases hci : G.coeff i = 0
      · simp [hci]
      · rw [Polynomial.natDegree_C_mul_X_pow (i - r) _ hci]
    change (Polynomial.C (G.coeff i) * Polynomial.X ^ (i - r) : Polynomial R).natDegree < m
    omega
  -- If F ∣ X^k * H then F ∣ H by induction on k (since F.coeff 0 = -1 is a unit)
  have hcancel_X : ∀ k : ℕ, F ∣ Polynomial.X ^ k * H → F ∣ H := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rintro ⟨Q, hQ⟩
      have hQ0 : Q.coeff 0 = 0 := by
        have h0 := congrArg (fun p : Polynomial R => p.coeff 0) hQ
        rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero, Polynomial.mul_coeff_zero, hF_c0] at h0
        simpa using h0.symm
      obtain ⟨Q', hQ'⟩ : Polynomial.X ∣ Q := by
        rw [Polynomial.X_dvd_iff]; exact hQ0
      have hXeq : Polynomial.X * (Polynomial.X ^ k * H) = Polynomial.X * (F * Q') := by
        calc Polynomial.X * (Polynomial.X ^ k * H)
            = Polynomial.X ^ (k + 1) * H := by rw [pow_succ']; ring
          _ = F * Q := hQ
          _ = F * (Polynomial.X * Q') := by rw [hQ']
          _ = Polynomial.X * (F * Q') := by ring
      have hX_ne : (Polynomial.X : Polynomial R) ≠ 0 := Polynomial.X_ne_zero
      exact ih ⟨Q', mul_left_cancel₀ hX_ne hXeq⟩
  intro hdvd
  rw [hG_eq] at hdvd
  have hFH : F ∣ H := hcancel_X r hdvd
  have hdeg_le : F.natDegree ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hFH hH_ne
  omega

/-- **Pillar 3.2c (`coprime_binomial_isCoprime_of_span_lt`):**
Over `ℚ`, for `F_K = C (2^A * 3^B) * X^m - 1` (`m ≥ 1`, `Nat.Coprime m (Nat.gcd A.natAbs B.natAbs)`)
and ANY nonzero `G : Polynomial ℚ` with support span `< m`:
`¬ (F_K ∣ G)` AND **`IsCoprime F_K G`** in `Polynomial ℚ`! -/
theorem coprime_binomial_isCoprime_of_span_lt {m : ℕ} (hm : 1 ≤ m) (A B : ℤ)
    (hcop : Nat.Coprime m (Nat.gcd A.natAbs B.natAbs))
    {G : Polynomial ℚ} (hG : G ≠ 0)
    (hspan : ∀ i ∈ G.support, ∀ j ∈ G.support, (i : ℤ) - (j : ℤ) < (m : ℤ)) :
    ¬ ((Polynomial.C ((2 : ℚ) ^ A * (3 : ℚ) ^ B) * Polynomial.X ^ m - 1 : Polynomial ℚ) ∣ G) ∧
    IsCoprime (Polynomial.C ((2 : ℚ) ^ A * (3 : ℚ) ^ B) * Polynomial.X ^ m - 1 : Polynomial ℚ) G := by
  set F : Polynomial ℚ := Polynomial.C ((2 : ℚ) ^ A * (3 : ℚ) ^ B) * Polynomial.X ^ m - 1
  have hirr : Irreducible F := coprime_binomial_irreducible hm A B hcop
  have hc_ne : (2 : ℚ) ^ A * (3 : ℚ) ^ B ≠ 0 := by positivity
  have hndvd : ¬ (F ∣ G) :=
    b_span_support_non_annihilation_domain (R := ℚ) hc_ne hm hG hspan
  exact ⟨hndvd, hirr.coprime_iff_not_dvd.mpr hndvd⟩

/-- **Pillar 3.2d (`coprime_binomial_isCoprime_mv_specialization`):**
Multivariate `B`-span `< m` non-annihilation: for ANY multivariate polynomial
`G : MvPolynomial (Fin (n + 1)) ℚ` whose `Y_1`-coordinate (`0`-th variable) support span is `< m`:
1. If `G ≠ 0`, `F_K = C c_K * Y_1^m - 1` CANNOT divide `MvPolynomial.finSuccEquiv ℚ n G` in
   `Polynomial (MvPolynomial (Fin n) ℚ)`;
2. For EVERY specialization `y : Fin n → ℚ` of the remaining variables at which the specialized
   univariate polynomial `G_y ∈ ℚ[Y_1]` is nonzero, **`IsCoprime F_K G_y`** in `Polynomial ℚ`! -/
theorem coprime_binomial_isCoprime_mv_specialization {n m : ℕ} (hm : 1 ≤ m) (A B : ℤ)
    (hcop : Nat.Coprime m (Nat.gcd A.natAbs B.natAbs))
    (G : MvPolynomial (Fin (n + 1)) ℚ)
    (hspan : ∀ u ∈ G.support, ∀ v ∈ G.support, (u 0 : ℤ) - (v 0 : ℤ) < (m : ℤ)) :
    let c : ℚ := (2 : ℚ) ^ A * (3 : ℚ) ^ B
    let Gpoly : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n G
    (G ≠ 0 →
      ¬ ((Polynomial.C (algebraMap ℚ (MvPolynomial (Fin n) ℚ) c) * Polynomial.X ^ m - 1 :
          Polynomial (MvPolynomial (Fin n) ℚ)) ∣ Gpoly)) ∧
    (∀ y : Fin n → ℚ,
      let Gy : Polynomial ℚ := Gpoly.map (MvPolynomial.eval y)
      Gy ≠ 0 →
      IsCoprime (Polynomial.C c * Polynomial.X ^ m - 1 : Polynomial ℚ) Gy) := by
  dsimp only
  set c : ℚ := (2 : ℚ) ^ A * (3 : ℚ) ^ B
  set Gpoly : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n G
  -- Helper: any i ∈ Gpoly.support comes from some u ∈ G.support with u 0 = i
  have hsupp_poly : ∀ i ∈ Gpoly.support, ∃ u ∈ G.support, u 0 = i := by
    intro i hi
    rw [Polynomial.mem_support_iff] at hi
    by_contra hno
    push Not at hno
    apply hi
    ext d
    change (Gpoly.coeff i).coeff d = 0
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    by_contra hnz
    have hmem : d.cons i ∈ G.support := MvPolynomial.mem_support_iff.mpr hnz
    exact hno (d.cons i) hmem (Finsupp.cons_zero i d)
  have hspan_poly : ∀ i ∈ Gpoly.support, ∀ j ∈ Gpoly.support, (i : ℤ) - (j : ℤ) < (m : ℤ) := by
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := hsupp_poly i hi
    obtain ⟨v, hv, rfl⟩ := hsupp_poly j hj
    exact hspan u hu v hv
  constructor
  · intro hG
    have hGpoly_ne : Gpoly ≠ 0 := by
      intro h0
      exact hG ((MvPolynomial.finSuccEquiv ℚ n).injective (by rw [map_zero]; exact h0))
    exact b_span_support_non_annihilation_domain (R := MvPolynomial (Fin n) ℚ)
      (by dsimp only [c]; positivity) hm hGpoly_ne hspan_poly
  · intro y hGy_ne
    set Gy : Polynomial ℚ := Gpoly.map (MvPolynomial.eval y)
    have hspan_y : ∀ i ∈ Gy.support, ∀ j ∈ Gy.support, (i : ℤ) - (j : ℤ) < (m : ℤ) := by
      intro i hi j hj
      have hi' : i ∈ Gpoly.support := Polynomial.support_map_subset _ _ hi
      have hj' : j ∈ Gpoly.support := Polynomial.support_map_subset _ _ hj
      exact hspan_poly i hi' j hj'
    exact (coprime_binomial_isCoprime_of_span_lt hm A B hcop hGy_ne hspan_y).2

/-- **Explicit Zero-Axiom Grieve–Wang Sparse-Lag GCD Hypothesis (`GrieveWangSparseLagBound`):**
For words with `≤ M` exceptional positions at lag `r` (`1 ≤ r < K`), when the signature binomial
`C (2^S * 3^{-K}) * X^m - 1` is irreducible over `ℚ` and `sparseLagSum a r u ≠ 0`,
`gcd(|cycD 3 a|, |sparseLagSum a r u|) ≤ |cycD 3 a|^ε`. -/
def GrieveWangSparseLagBound (M : ℕ) (ε : ℝ) : Prop :=
  ∀ (a : List ℕ) (r u : ℕ),
    1 ≤ r → r < a.length → 0 < cycD 3 a →
    ((Finset.range a.length).filter (fun i => cyclicLagSum a r i ≠ u)).card ≤ M →
    (∀ m : ℕ, 1 ≤ m →
      Irreducible (Polynomial.C ((2 : ℚ) ^ (a.sum : ℤ) * (3 : ℚ) ^ (-(a.length : ℤ))) *
        Polynomial.X ^ m - 1 : Polynomial ℚ)) →
    sparseLagSum a r u ≠ 0 →
    (Nat.gcd (cycD 3 a).natAbs (sparseLagSum a r u).natAbs : ℝ) ≤ ((cycD 3 a : ℝ)) ^ ε

/-- **Explicit Zero-Axiom Grieve–Wang Unequal-Power GCD Hypothesis (`GrieveWangUnequalPowerBound`):**
For unequal-power words `a = powerWord B n J` (`J` pieces), when the signature binomial is
irreducible over `ℚ` and `internalBdrySum B n J ≠ 0`,
`gcd(|cycD 3 a|, |internalBdrySum B n J|) ≤ |cycD 3 a|^ε`. -/
def GrieveWangUnequalPowerBound (J : ℕ) (ε : ℝ) : Prop :=
  ∀ (B : ℕ → List ℕ) (n : ℕ → ℕ),
    let a := powerWord B n J
    0 < cycD 3 a →
    (∀ m : ℕ, 1 ≤ m →
      Irreducible (Polynomial.C ((2 : ℚ) ^ (a.sum : ℤ) * (3 : ℚ) ^ (-(a.length : ℤ))) *
        Polynomial.X ^ m - 1 : Polynomial ℚ)) →
    internalBdrySum B n J ≠ 0 →
    (Nat.gcd (cycD 3 a).natAbs (internalBdrySum B n J).natAbs : ℝ) ≤ ((cycD 3 a : ℝ)) ^ ε

/-- Ceiling-corridor words with `1 ≤ a.length` automatically have `0 < cycD 3 a`. -/
lemma cycD_pos_of_ceilS {a : List ℕ} (hK : 1 ≤ a.length) (hS : a.sum = ceilS a.length) :
    0 < cycD 3 a := by
  unfold cycD
  unfold ceilS at hS
  rw [hS]
  have hle : 3 ^ a.length ≤ 2 ^ Nat.clog 2 (3 ^ a.length) :=
    Nat.le_pow_clog (by decide : 1 < 2) (3 ^ a.length)
  have hodd : Odd (3 ^ a.length) := (by decide : Odd 3).pow
  have hclog_pos : 1 ≤ Nat.clog 2 (3 ^ a.length) := by
    have h3 : 3 ≤ 3 ^ a.length := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a.length := Nat.pow_le_pow_right (by decide) hK
    by_contra h0
    have hz : Nat.clog 2 (3 ^ a.length) = 0 := by omega
    rw [hz] at hle
    omega
  have heven : Even (2 ^ Nat.clog 2 (3 ^ a.length)) := even_two.pow_of_ne_zero (by omega)
  have hne : 3 ^ a.length ≠ 2 ^ Nat.clog 2 (3 ^ a.length) := fun h =>
    (Nat.not_even_iff_odd.mpr hodd) (h ▸ heven)
  have hlt : 3 ^ a.length < 2 ^ Nat.clog 2 (3 ^ a.length) := lt_of_le_of_ne hle hne
  have hltZ : (3 : ℤ) ^ a.length < (2 : ℤ) ^ Nat.clog 2 (3 ^ a.length) := by exact_mod_cast hlt
  linarith

private lemma redDenom_ge_of_gcd_bound {a : List ℕ} {T : ℤ} {ε : ℝ}
    (hDpos : 0 < cycD 3 a)
    (hdvd_T : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℕ) : ℤ) ∣ T)
    (hT_ne : T ≠ 0)
    (hgcd_le : (Nat.gcd (cycD 3 a).natAbs T.natAbs : ℝ) ≤ ((cycD 3 a : ℝ)) ^ ε) :
    ((cycD 3 a : ℝ)) ^ (1 - ε) ≤ (redDenom 3 a : ℝ) := by
  set D : ℕ := (cycD 3 a).natAbs
  set g : ℕ := Nat.gcd D (cycQ 3 a).natAbs
  have hD_eq : (D : ℝ) = (cycD 3 a : ℝ) := by
    dsimp only [D]
    have hnat : ((cycD 3 a).natAbs : ℤ) = cycD 3 a := Int.natAbs_of_nonneg hDpos.le
    have hcast : (((cycD 3 a).natAbs : ℤ) : ℝ) = (cycD 3 a : ℝ) := congrArg Int.cast hnat
    simpa using hcast
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by rw [hD_eq]; exact_mod_cast hDpos
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_left D _
  have hg_dvd_T : g ∣ T.natAbs := Int.natCast_dvd.mp (by simpa using hdvd_T)
  have hg_dvd_gcd : g ∣ Nat.gcd D T.natAbs := Nat.dvd_gcd hg_dvd_D hg_dvd_T
  have hgcd_pos : 0 < Nat.gcd D T.natAbs :=
    Nat.gcd_pos_of_pos_right D (Int.natAbs_pos.mpr hT_ne)
  have hg_le : (g : ℝ) ≤ ((cycD 3 a : ℝ)) ^ ε := by
    have h1 : g ≤ Nat.gcd D T.natAbs := Nat.le_of_dvd hgcd_pos hg_dvd_gcd
    have h2 : (g : ℝ) ≤ (Nat.gcd D T.natAbs : ℝ) := by exact_mod_cast h1
    exact le_trans h2 hgcd_le
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    have : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hDpos.ne')
    exact_mod_cast this
  have hred_eq : (redDenom 3 a : ℝ) = (D : ℝ) / (g : ℝ) := by
    unfold redDenom
    change ((D / g : ℕ) : ℝ) = (D : ℝ) / (g : ℝ)
    rw [Nat.cast_div hg_dvd_D hg_pos.ne']
  rw [hred_eq, ← hD_eq]
  rw [Real.rpow_sub hD_pos_r, Real.rpow_one]
  exact div_le_div_of_nonneg_left hD_pos_r.le hg_pos (hD_eq ▸ hg_le)

/-- **Pillar 3.3a (`coprime_sparse_lag_redDenom_reduction`):**
Clean zero-axiom reduction uniting Wave 43B's `sparse_lag_exact_identity` and
`sparse_lag_unconditional_nonvanishing` with Pillar 3's `coprime_signature_binomial_irreducible`:
under `GrieveWangSparseLagBound M ε`, every coprime positive-`cycD` word (in particular every
coprime ceiling-corridor word) with `1 ≤ m_exc ≤ M` exceptional positions at lag `1 ≤ r < K`
satisfies **`(cycD 3 a : ℝ) ^ (1 - ε) ≤ (redDenom 3 a : ℝ)`**! -/
theorem coprime_sparse_lag_redDenom_reduction {a : List ℕ} {r u M : ℕ} {ε : ℝ}
    (hpos : ∀ v ∈ a, 1 ≤ v) (hr1 : 1 ≤ r) (hrK : r < a.length)
    (hDpos : 0 < cycD 3 a)
    (hcop : Nat.Coprime a.length a.sum)
    (hmis : ∃ i < a.length, cyclicLagSum a r i ≠ u)
    (hM : ((Finset.range a.length).filter (fun i => cyclicLagSum a r i ≠ u)).card ≤ M)
    (hGW : GrieveWangSparseLagBound M ε) :
    ((cycD 3 a : ℝ)) ^ (1 - ε) ≤ (redDenom 3 a : ℝ) := by
  have hirr : ∀ m : ℕ, 1 ≤ m →
      Irreducible (Polynomial.C ((2 : ℚ) ^ (a.sum : ℤ) * (3 : ℚ) ^ (-(a.length : ℤ))) *
        Polynomial.X ^ m - 1 : Polynomial ℚ) :=
    fun m hm => coprime_signature_binomial_irreducible hcop hm
  have hT_ne : sparseLagSum a r u ≠ 0 :=
    sparse_lag_unconditional_nonvanishing hpos hr1 hrK u hmis
  have hgcd_le := hGW a r u hr1 hrK hDpos hM hirr hT_ne
  have hid := (sparse_lag_exact_identity a hr1 hrK u).1
  set g : ℕ := Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs
  have hg_dvd_D : (g : ℤ) ∣ cycD 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_Q : (g : ℤ) ∣ cycQ 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_dvd_T : (g : ℤ) ∣ sparseLagSum a r u := by
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hg_dvd_Q _) (dvd_mul_of_dvd_left hg_dvd_D _)
  exact redDenom_ge_of_gcd_bound hDpos hg_dvd_T hT_ne hgcd_le

/-- **Pillar 3.3b (`coprime_unequal_power_redDenom_reduction`):**
Clean zero-axiom reduction uniting Wave 43B's `unequal_power_telescoping_identity` and
`unequal_power_internal_boundary_nonzero` with Pillar 3's `coprime_signature_binomial_irreducible`:
under `GrieveWangUnequalPowerBound J ε`, every coprime positive-`cycD` unequal-power word
`a = B_0^{n_0} ⋯ B_{J-1}^{n_{J-1}}` satisfies
**`(cycD 3 a : ℝ) ^ (1 - ε) ≤ (redDenom 3 a : ℝ)`**! -/
theorem coprime_unequal_power_redDenom_reduction (B : ℕ → List ℕ) (n : ℕ → ℕ) {J : ℕ} {ε : ℝ}
    (hJ : 1 ≤ J)
    (hB : ∀ k < J, B k ≠ [] ∧ (∀ v ∈ B k, 1 ≤ v) ∧ 1 ≤ n k)
    (hproper : (B 0).length < (powerWord B n J).length)
    (hDpos : 0 < cycD 3 (powerWord B n J))
    (hcop : Nat.Coprime (powerWord B n J).length (powerWord B n J).sum)
    (hGW : GrieveWangUnequalPowerBound J ε) :
    ((cycD 3 (powerWord B n J) : ℝ)) ^ (1 - ε) ≤ (redDenom 3 (powerWord B n J) : ℝ) := by
  set a := powerWord B n J
  have hirr : ∀ m : ℕ, 1 ≤ m →
      Irreducible (Polynomial.C ((2 : ℚ) ^ (a.sum : ℤ) * (3 : ℚ) ^ (-(a.length : ℤ))) *
        Polynomial.X ^ m - 1 : Polynomial ℚ) :=
    fun m hm => coprime_signature_binomial_irreducible hcop hm
  have hT_ne : internalBdrySum B n J ≠ 0 :=
    unequal_power_internal_boundary_nonzero B n hJ hB hproper hcop
  have hgcd_le := hGW B n hDpos hirr hT_ne
  have hid := unequal_power_telescoping_identity B n hJ
  set g : ℕ := Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs
  have hg_dvd_D : (g : ℤ) ∣ cycD 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_Q : (g : ℤ) ∣ cycQ 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_dvd_T : (g : ℤ) ∣ internalBdrySum B n J := by
    have heq : internalBdrySum B n J =
        blockDenomProd B J * cycQ 3 a - cycD 3 a * clearedBlockFP B J 0 := by linarith
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hg_dvd_Q _) (dvd_mul_of_dvd_left hg_dvd_D _)
  exact redDenom_ge_of_gcd_bound hDpos hg_dvd_T hT_ne hgcd_le

end Pillar3CoprimeIrreducibility

/-! ## Section 4: Master Wave 44B Package -/

/-- **Wave 44B Master Package:** Unites all three unconditional pillars (moving-shift `{∞, 2, 3}`
valuations & Subspace `R(T)/log T → ∞` reduction, complete `K_{8/9} ∩ ℤ = {0, 1, 8, 9}` tail-shift
equivalence to frozen `Collatz.iter`, and coprime binomial irreducibility + `B`-span non-annihilation). -/
theorem wave44b_master_package :
    (∀ (b : ℕ → Bool), PadicSubspaceConsequence b →
      Tendsto (fun T : ℕ => (runCount b T : ℝ) / Real.log (T : ℝ)) atTop atTop) ∧
    ((∃ z : ℤ, (z : ℤ_[2]) ∈ cantorEightNinths ∧ z ∉ ({0, 1, 8, 9} : Set ℤ)) ↔
      (∃ b : ℕ → Bool, RealizesPairedCollatz b)) ∧
    (∀ (K S m : ℕ), Nat.Coprime K S → 1 ≤ m →
      Irreducible
        (Polynomial.C ((2 : ℚ) ^ (S : ℤ) * (3 : ℚ) ^ (-(K : ℤ))) * Polynomial.X ^ m - 1 :
          Polynomial ℚ)) := by
  exact ⟨fun b hb => (padic_subspace_implies_runCount_div_log_tendsto_top b hb).1,
    cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz.2.1,
    fun _ _ _ hcop hm => coprime_signature_binomial_irreducible hcop hm⟩

/-! ## Section 5: Axiom Audit (`#print axioms` for EVERY Public Theorem and Lemma) -/

#print axioms nine_eighths_moving_shift_recurrence
#print axioms nine_eighths_orbit_growth_and_strictMono
#print axioms nine_pow_mul_mismatchBlockQ
#print axioms mismatchBlock_archimedean_bound
#print axioms mismatchBlock_alternating_two_sided_bound
#print axioms mismatchBlock_exact_two_adic_valuation
#print axioms mismatchBlock_exact_three_adic_valuation
#print axioms moving_shift_adelic_product_and_height_bound
#print axioms padicSubspaceProduct_implies_gap_consequence
#print axioms padic_subspace_implies_runCount_div_log_tendsto_top
#print axioms mem_cantorEightNinths_iff_hasSum
#print axioms cantor_eight_ninths_trivial_integer_witnesses
#print axioms cantor_eight_ninths_complementation
#print axioms cantor_eight_ninths_int_tail_shift
#print axioms cantor_eight_ninths_nontrivial_int_iff_nine_eighths_and_paired_collatz
#print axioms coprime_binomial_irreducible
#print axioms coprime_signature_binomial_irreducible
#print axioms b_span_no_lattice_collision
#print axioms b_span_support_non_annihilation_domain
#print axioms coprime_binomial_isCoprime_of_span_lt
#print axioms coprime_binomial_isCoprime_mv_specialization
#print axioms cycD_pos_of_ceilS
#print axioms coprime_sparse_lag_redDenom_reduction
#print axioms coprime_unequal_power_redDenom_reduction
#print axioms wave44b_master_package

end Collatz.Wave44.NineEighthsMovingShiftAndCoprimeIrreducibility
