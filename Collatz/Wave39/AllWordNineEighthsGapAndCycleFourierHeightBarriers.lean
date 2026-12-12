import Collatz.Statement
import Collatz.Wave33.GlobalPotentialAndModNineEquivalences
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-!
# Wave 39B — All-Word `9/8` Arithmetic Gap, Cycle-Finiteness Fourier Barriers, & Infinite Strict Raney `D^{1 - o(1)}` Cancellation

This module kernel-verifies three pillars:

1. **Pillar 1 — All-Word 18-Row `9/8` Arithmetic Dichotomy & Full-Dimension (`dim → 1`) Bounded-Run Exclusion:**
   - `nine_eighths_zero_innovation_witness_121`: Exact paired Collatz orbit `121 → 137 → 155 → 175`
     (`u = 63, 71, 80, 90`, `v = 8, 9, 10`, `8 v_{n+1} - 9 v_n = b_{n+1} - b_n = 0`), proving zero
     nearest-integer innovations occur genuinely on Collatz orbits.
   - `all_word_18_row_arithmetic_dichotomy` & `realizable_nine_eighths_iff_column_residue_little_o`:
     For every nonzero binary word `b : ℕ → Bool`, the column-count residue `R_L(b) ∈ [0, 8^L)`
     (invariant under arbitrary independent permutations within each column) obeys the exact
     dichotomy: either `b` realizes a positive integer `9/8` orbit with `R_L(b) = O((9/8)^{17 L})`,
     or `limsup_{L → ∞} R_L(b) / 8^L ≥ 1 / (9 * ∏_{i ∈ Icc 1 17} (8^{i+1} + 9^i))`. Hence a
     nonzero word is realizable iff `R_L(b) / 8^L → 0`.
   - `full_dimension_bounded_run_nine_eighths_exclusion`: For every `m ≥ 3`, an explicit family of
     binary sequences with runs `≤ 2 m - 2`, all excluded from positive integer `9/8` and
     `{12, 21}^ℕ` Collatz orbits, whose binary prefix-count dimension is `log₂(2^m - 2) / m → 1`
     (explicitly `> 9999 / 10000` at `m = 12`).

2. **Pillar 2 — Signed-Block Averaging, BGK Trivial-Mode, & All-Proper-Conductors Reflection Barriers:**
   - `signed_block_averaging_exponential_barrier`: Block-averaging `F(t)` over any nonempty set of
     `h` unit multipliers satisfies `‖G‖₂² ≥ M / h`, `‖G‖₄⁴ ≤ E_D(A)`, `‖G‖₁ ≥ (M/h)^{3/2} / √E_D`,
     and lifts the exponential `2^{S/50}` barrier to `‖G‖₁ ≥ 2^{S/50} * h^{-3/2}`.
   - `bgk_trivial_mode_invariance_barrier`: For any prime `p`, `∑_{t ≠ 0} F(t) = p Z_p - M` is
     invariant under any multiplicative-subgroup average, and maximal BGK averaging (`H = (ℤ/p)ˣ`)
     yields `G(t) = (p Z_p - M) / (p - 1)` for all `t ≠ 0`.
   - `all_proper_conductors_and_magnitudes_reflection_barrier` &
     `cycle187_conductor_reflection_witness`: For every `D > 1` coprime to `6`, equicardinal
     `A, B ⊆ ℤ/D` with `0 ∈ A`, `0 ∉ B`, identical signed Fourier coefficients at every
     nonprimitive frequency, and identical Fourier magnitudes at every frequency; plus the exact
     4-element witness mod `1015513 = 71 * 14303` (`D/5` of the `3n+5` `187`-cycle).

3. **Pillar 3 — Infinite Strict Raney Family with `D^{1 - o(1)}` Cancellation:**
   - `infinite_strict_raney_subexponential_denom_family`: For every `ε > 0`, infinitely many `K`
     admit a primitive strict Raney ceiling-corridor word `a` (`S = ceilS K`) with
     `redDenom 3 a ≤ (cycD 3 a)^ε` (equivalently `gcd(D, Q) ≥ D^{1 - ε}`), refuting every uniform
     positive-proportion height lower bound `log b ≥ c K`.
-/

namespace Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers

open Collatz
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Filter
open scoped BigOperators

/-! ## Pillar 1 — All-Word 18-Row `9/8` Arithmetic Dichotomy & Full-Dimension Bounded-Run Exclusion -/

section Pillar1NineEighths

/-- Convert a Boolean digit to `{0, 1} ⊆ ℕ`. -/
def bitNat (b : ℕ → Bool) (t : ℕ) : ℕ := if b t then 1 else 0

lemma bitNat_le_one (b : ℕ → Bool) (t : ℕ) : bitNat b t ≤ 1 := by
  unfold bitNat; split <;> omega

/-- General coordinate identity for `9/8` orbits: if `8 u_{n+1} = 9 u_n + b_n` and
`v_n = u_{n+1} - u_n`, then `8 v_n = u_n + b_n` and `8 v_{n+1} - 9 v_n = b_{n+1} - b_n`. -/
theorem nine_eighths_innovation_identity (u b : ℕ → ℤ)
    (hrec : ∀ n, 8 * u (n + 1) = 9 * u n + b n) (n : ℕ) :
    let v : ℕ → ℤ := fun k => u (k + 1) - u k
    8 * v n = u n + b n ∧ 8 * v (n + 1) - 9 * v n = b (n + 1) - b n := by
  dsimp only
  have h1 := hrec n
  have h2 := hrec (n + 1)
  constructor <;> linarith

/-- **Zero-innovation Collatz witness `121 → 137 → 155 → 175`.**
Certifies the exact paired 5-step transitions under frozen `Collatz.iter` with
`u = (63, 71, 80, 90)`, `b = (1, 1, 0)`, `v = (8, 9, 10)`, and `8 * 9 - 9 * 8 = 0 = b₁ - b₀`,
proving that zero nearest-integer innovations genuinely occur on Collatz orbits. -/
theorem nine_eighths_zero_innovation_witness_121 :
    Collatz.iter 5 121 = 137 ∧
    Collatz.iter 5 137 = 155 ∧
    Collatz.iter 5 155 = 175 ∧
    Collatz.iter 15 121 = 175 ∧
    (2 * 63 - 5 = 121 ∧ 2 * 71 - 5 = 137 ∧ 2 * 80 - 5 = 155 ∧ 2 * 90 - 5 = 175) ∧
    (8 * 71 = 9 * 63 + 1 ∧ 8 * 80 = 9 * 71 + 1 ∧ 8 * 90 = 9 * 80 + 0) ∧
    ((71 : ℤ) - 63 = 8 ∧ (80 : ℤ) - 71 = 9 ∧ (90 : ℤ) - 80 = 10) ∧
    ((8 : ℤ) * 9 - 9 * 8 = (1 : ℤ) - 1 ∧ (8 : ℤ) * 10 - 9 * 9 = (0 : ℤ) - 1) := by
  have h1 : Collatz.iter 5 121 = 137 := by
    simpa using paired_five_steps (u := 63) (v := 71) (b := 1) (by omega) (by omega) (by omega)
  have h2 : Collatz.iter 5 137 = 155 := by
    simpa using paired_five_steps (u := 71) (v := 80) (b := 1) (by omega) (by omega) (by omega)
  have h3 : Collatz.iter 5 155 = 175 := by
    simpa using paired_five_steps (u := 80) (v := 90) (b := 0) (by omega) (by omega) (by omega)
  have h15 : Collatz.iter 15 121 = 175 := by
    have hadd : ∀ a b n, Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
      intro a b n
      induction a generalizing n with
      | zero => simp [Collatz.iter]
      | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)
    rw [show (15 : ℕ) = 5 + (5 + 5) by decide, hadd, h1, hadd, h2, h3]
  refine ⟨h1, h2, h3, h15, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 1.2 All-word 18-row column counts, modular residue `R_L(b)`, and difference operator `P(E)` -/

/-- 18-row column sum `C_{L, j} = ∑_{i < 18} b_{i L + j}`. -/
def colCount (b : ℕ → Bool) (L j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 18, bitNat b (i * L + j)

/-- Weighted column polynomial `∑_{j < L} 8^j 9^{L - 1 - j} C_{L, j}`. -/
def colPoly (b : ℕ → Bool) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, 8 ^ j * 9 ^ (L - 1 - j) * colCount b L j

private instance neZero_eight_pow (L : ℕ) : NeZero (8 ^ L) := ⟨by positivity⟩

/-- Least nonnegative residue `R_L(b) ∈ [0, 8^L)` solving
`9^L * R_L(b) ≡ -∑_{j < L} 8^j 9^{L - 1 - j} C_{L, j} (mod 8^L)`. -/
def colResidue (b : ℕ → Bool) (L : ℕ) : ℕ :=
  ((-(9 ^ L : ZMod (8 ^ L))⁻¹) * (colPoly b L : ZMod (8 ^ L))).val

/-- Positive integer `9/8` orbit realizability of a binary word `b : ℕ → Bool`. -/
def RealizesNineEighths (b : ℕ → Bool) : Prop :=
  ∃ u : ℕ → ℕ, 1 ≤ u 0 ∧ ∀ t, 8 * u (t + 1) = 9 * u t + bitNat b t

/-- The uniform all-word arithmetic gap constant `1 / (9 * ∏_{i ∈ Icc 1 17} (8^{i+1} + 9^i))`. -/
noncomputable def nineEighthsGapConst : ℝ :=
  1 / ((9 : ℝ) * ∏ i ∈ Finset.Icc 1 17, ((8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i))

lemma nineEighthsGapConst_pos : 0 < nineEighthsGapConst := by
  unfold nineEighthsGapConst
  apply div_pos one_pos
  apply mul_pos (by norm_num)
  exact Finset.prod_pos fun i _ => by positivity

lemma coprime_nine_eight_pow (L : ℕ) : Nat.Coprime (9 ^ L) (8 ^ L) :=
  (by decide : Nat.Coprime 9 8).pow L L

lemma nine_pow_mul_inv_zmod (L : ℕ) :
    (9 ^ L : ZMod (8 ^ L)) * (9 ^ L : ZMod (8 ^ L))⁻¹ = 1 := by
  have h : IsUnit ((9 ^ L : ℕ) : ZMod (8 ^ L)) :=
    (ZMod.isUnit_iff_coprime (9 ^ L) (8 ^ L)).mpr (coprime_nine_eight_pow L)
  have heq : ((9 ^ L : ℕ) : ZMod (8 ^ L)) = (9 ^ L : ZMod (8 ^ L)) := by push_cast; rfl
  rw [← heq]
  exact ZMod.mul_inv_of_unit _ h

theorem colResidue_lt (b : ℕ → Bool) (L : ℕ) : colResidue b L < 8 ^ L :=
  ZMod.val_lt _

theorem colResidue_spec (b : ℕ → Bool) (L : ℕ) :
    (9 ^ L : ZMod (8 ^ L)) * (colResidue b L : ZMod (8 ^ L)) + (colPoly b L : ZMod (8 ^ L)) = 0 := by
  unfold colResidue
  rw [ZMod.natCast_zmod_val]
  calc (9 ^ L : ZMod (8 ^ L)) * (-(9 ^ L : ZMod (8 ^ L))⁻¹ * (colPoly b L : ZMod (8 ^ L)))
        + (colPoly b L : ZMod (8 ^ L))
      = -(((9 ^ L : ZMod (8 ^ L)) * (9 ^ L : ZMod (8 ^ L))⁻¹) * (colPoly b L : ZMod (8 ^ L)))
        + (colPoly b L : ZMod (8 ^ L)) := by ring
    _ = -(1 * (colPoly b L : ZMod (8 ^ L))) + (colPoly b L : ZMod (8 ^ L)) := by
        rw [nine_pow_mul_inv_zmod]
    _ = 0 := by ring

/-- `R_L(b)` depends solely on the 18-row column counts `(C_{L, j})_{j < L}`. -/
theorem colResidue_congr_colCount {b₁ b₂ : ℕ → Bool} {L : ℕ}
    (h : ∀ j < L, colCount b₁ L j = colCount b₂ L j) :
    colResidue b₁ L = colResidue b₂ L := by
  have hpoly : colPoly b₁ L = colPoly b₂ L := by
    unfold colPoly
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]
  unfold colResidue
  rw [hpoly]

/-- `R_L(b)` is invariant under arbitrary independent row permutations within every column `j < L`. -/
theorem colResidue_perm_invariant {b₁ b₂ : ℕ → Bool} {L : ℕ}
    (σ : ℕ → Equiv.Perm (Fin 18))
    (h : ∀ (i : Fin 18) (j : ℕ), j < L → b₂ (i.val * L + j) = b₁ ((σ j i).val * L + j)) :
    colResidue b₁ L = colResidue b₂ L := by
  apply colResidue_congr_colCount
  intro j hj
  unfold colCount
  rw [← Fin.sum_univ_eq_sum_range (fun i => bitNat b₁ (i * L + j)) 18,
    ← Fin.sum_univ_eq_sum_range (fun i => bitNat b₂ (i * L + j)) 18]
  rw [← Equiv.sum_comp (σ j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bitNat
  rw [h i j hj]

/-- Every positive integer `9/8` orbit automatically satisfies `7 ≤ u t` for all `t` (hence `3 ≤ u t`,
linking directly to Wave 33A's `paired_five_steps`). -/
theorem realizesNineEighths_ge_seven {b : ℕ → Bool} {u : ℕ → ℕ}
    (hu0 : 1 ≤ u 0) (hrec : ∀ t, 8 * u (t + 1) = 9 * u t + bitNat b t) :
    ∀ t, 7 ≤ u t := by
  have hpos : ∀ t, 1 ≤ u t := by
    intro t
    induction t with
    | zero => exact hu0
    | succ t ih =>
      have := hrec t
      have := bitNat_le_one b t
      omega
  intro t
  have h1 := hpos t
  have h2 := hrec t
  have h3 := bitNat_le_one b t
  by_contra hlt
  have hle6 : u t ≤ 6 := by omega
  generalize hu_val : u t = m at h1 h2 hle6
  interval_cases m <;> omega

/-- Finite `M`-digit 2-adic tail numerator `∑_{j < M} 8^j 9^{M - 1 - j} b_{t + j}`. -/
private def tailSum (b : ℕ → Bool) (t M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range M, 8 ^ j * 9 ^ (M - 1 - j) * bitNat b (t + j)

private lemma tailSum_succ_right (b : ℕ → Bool) (t M : ℕ) :
    tailSum b t (M + 1) = 9 * tailSum b t M + 8 ^ M * bitNat b (t + M) := by
  unfold tailSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show M - j = (M - 1 - j) + 1 by omega, pow_succ]
  ring

private lemma tailSum_succ_left (b : ℕ → Bool) (t M : ℕ) :
    tailSum b t (M + 1) = 9 ^ M * bitNat b t + 8 * tailSum b (t + 1) M := by
  unfold tailSum
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show M - (j + 1) = M - 1 - j by omega, show t + (j + 1) = t + 1 + j by omega, pow_succ']
  ring

private lemma tailSum_add_eight_pow_le_nine_pow (b : ℕ → Bool) (t M : ℕ) :
    tailSum b t M + 8 ^ M ≤ 9 ^ M := by
  induction M with
  | zero => simp [tailSum]
  | succ M ih =>
    rw [tailSum_succ_right]
    have hmul : 8 ^ M * bitNat b (t + M) ≤ 8 ^ M := by
      simpa using Nat.mul_le_mul_left (8 ^ M) (bitNat_le_one b (t + M))
    have h9 : 9 ^ (M + 1) = 9 * 9 ^ M := by rw [pow_succ']
    have h8 : 8 ^ (M + 1) = 8 * 8 ^ M := by rw [pow_succ']
    omega

private lemma tailSum_le_nine_pow (b : ℕ → Bool) (t M : ℕ) :
    tailSum b t M ≤ 9 ^ M :=
  le_trans (Nat.le_add_right _ _) (tailSum_add_eight_pow_le_nine_pow b t M)

/-- Modular 2-adic tail `X_M(t) = -(9^M)^{-1} * tailSum b t M ∈ ZMod (8^M)`. -/
private def tailMod (b : ℕ → Bool) (M t : ℕ) : ZMod (8 ^ M) :=
  -((9 ^ M : ZMod (8 ^ M))⁻¹) * (tailSum b t M : ZMod (8 ^ M))

private lemma nine_pow_mul_tailMod (b : ℕ → Bool) (M t : ℕ) :
    (9 ^ M : ZMod (8 ^ M)) * tailMod b M t = -(tailSum b t M : ZMod (8 ^ M)) := by
  unfold tailMod
  calc (9 ^ M : ZMod (8 ^ M)) * (-(9 ^ M : ZMod (8 ^ M))⁻¹ * (tailSum b t M : ZMod (8 ^ M)))
      = -(((9 ^ M : ZMod (8 ^ M)) * (9 ^ M : ZMod (8 ^ M))⁻¹) * (tailSum b t M : ZMod (8 ^ M))) := by ring
    _ = -(tailSum b t M : ZMod (8 ^ M)) := by rw [nine_pow_mul_inv_zmod, one_mul]

private lemma zmod_mul_nine_pow_cancel {M : ℕ} {x y : ZMod (8 ^ M)}
    (h : (9 ^ M : ZMod (8 ^ M)) * x = (9 ^ M : ZMod (8 ^ M)) * y) : x = y := by
  have h1 := congrArg (fun z => (9 ^ M : ZMod (8 ^ M))⁻¹ * z) h
  change (9 ^ M : ZMod (8 ^ M))⁻¹ * ((9 ^ M : ZMod (8 ^ M)) * x) =
    (9 ^ M : ZMod (8 ^ M))⁻¹ * ((9 ^ M : ZMod (8 ^ M)) * y) at h1
  rw [← mul_assoc, ← mul_assoc, mul_comm ((9 ^ M : ZMod (8 ^ M))⁻¹), nine_pow_mul_inv_zmod,
    one_mul, one_mul] at h1
  exact h1

private lemma eight_pow_eq_zero_zmod (M : ℕ) : (8 ^ M : ZMod (8 ^ M)) = 0 := by
  have h : ((8 ^ M : ℕ) : ZMod (8 ^ M)) = 0 := ZMod.natCast_self (8 ^ M)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

private lemma tailMod_step (b : ℕ → Bool) (M t : ℕ) :
    (8 : ZMod (8 ^ M)) * tailMod b M (t + 1) =
      (9 : ZMod (8 ^ M)) * tailMod b M t + (bitNat b t : ZMod (8 ^ M)) := by
  apply zmod_mul_nine_pow_cancel
  have heq : 9 * tailSum b t M + 8 ^ M * bitNat b (t + M) =
      9 ^ M * bitNat b t + 8 * tailSum b (t + 1) M := by
    rw [← tailSum_succ_right, tailSum_succ_left]
  have hcast : ((9 * tailSum b t M + 8 ^ M * bitNat b (t + M) : ℕ) : ZMod (8 ^ M)) =
      ((9 ^ M * bitNat b t + 8 * tailSum b (t + 1) M : ℕ) : ZMod (8 ^ M)) :=
    congrArg Nat.cast heq
  push_cast at hcast
  rw [eight_pow_eq_zero_zmod, zero_mul, add_zero] at hcast
  calc (9 ^ M : ZMod (8 ^ M)) * ((8 : ZMod (8 ^ M)) * tailMod b M (t + 1))
      = 8 * ((9 ^ M : ZMod (8 ^ M)) * tailMod b M (t + 1)) := by ring
    _ = -(8 * (tailSum b (t + 1) M : ZMod (8 ^ M))) := by rw [nine_pow_mul_tailMod]; ring
    _ = -(9 * (tailSum b t M : ZMod (8 ^ M))) + 9 ^ M * (bitNat b t : ZMod (8 ^ M)) := by
        have hsub : (8 : ZMod (8 ^ M)) * (tailSum b (t + 1) M : ZMod (8 ^ M)) =
            9 * (tailSum b t M : ZMod (8 ^ M)) - 9 ^ M * (bitNat b t : ZMod (8 ^ M)) :=
          eq_sub_of_add_eq' hcast.symm
        rw [hsub]; ring
    _ = 9 * ((9 ^ M : ZMod (8 ^ M)) * tailMod b M t) + 9 ^ M * (bitNat b t : ZMod (8 ^ M)) := by
        rw [nine_pow_mul_tailMod]; ring
    _ = (9 ^ M : ZMod (8 ^ M)) * ((9 : ZMod (8 ^ M)) * tailMod b M t + (bitNat b t : ZMod (8 ^ M))) := by
        ring

private lemma tailMod_iter_step (b : ℕ → Bool) (M t i : ℕ) :
    (8 : ZMod (8 ^ M)) ^ i * tailMod b M (t + i) - (9 : ZMod (8 ^ M)) ^ i * tailMod b M t =
      (tailSum b t i : ZMod (8 ^ M)) := by
  induction i with
  | zero => simp [tailSum]
  | succ i ih =>
    rw [tailSum_succ_right]
    push_cast
    rw [← ih, show t + (i + 1) = (t + i) + 1 by omega]
    have hstep := tailMod_step b M (t + i)
    calc (8 : ZMod (8 ^ M)) ^ (i + 1) * tailMod b M (t + i + 1) -
          (9 : ZMod (8 ^ M)) ^ (i + 1) * tailMod b M t
        = 8 ^ i * (8 * tailMod b M (t + i + 1)) - 9 * (9 ^ i * tailMod b M t) := by
            rw [pow_succ, pow_succ']; ring
      _ = 8 ^ i * (9 * tailMod b M (t + i) + (bitNat b (t + i) : ZMod (8 ^ M))) -
          9 * (9 ^ i * tailMod b M t) := by rw [hstep]
      _ = 9 * (8 ^ i * tailMod b M (t + i) - 9 ^ i * tailMod b M t) +
          8 ^ i * (bitNat b (t + i) : ZMod (8 ^ M)) := by ring

private lemma tailMod_castHom_succ (b : ℕ → Bool) (N t : ℕ) :
    ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ N)) (ZMod (8 ^ N)) (tailMod b (N + 1) t) =
      tailMod b N t := by
  apply zmod_mul_nine_pow_cancel
  set y : ZMod (8 ^ N) :=
    ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ N)) (ZMod (8 ^ N)) (tailMod b (N + 1) t) with hy
  have h9 := congrArg (ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ N)) (ZMod (8 ^ N)))
    (nine_pow_mul_tailMod b (N + 1) t)
  simp only [map_mul, map_pow, map_ofNat, map_neg, map_natCast, ← hy] at h9
  rw [tailSum_succ_right] at h9
  push_cast at h9
  rw [eight_pow_eq_zero_zmod, zero_mul, add_zero] at h9
  have h9c : (9 : ZMod (8 ^ N)) * ((9 ^ N : ZMod (8 ^ N)) * y) =
      (9 : ZMod (8 ^ N)) * (-(tailSum b t N : ZMod (8 ^ N))) := by
    calc (9 : ZMod (8 ^ N)) * ((9 ^ N : ZMod (8 ^ N)) * y)
        = (9 : ZMod (8 ^ N)) ^ (N + 1) * y := by rw [pow_succ']; ring
      _ = -(9 * (tailSum b t N : ZMod (8 ^ N))) := h9
      _ = (9 : ZMod (8 ^ N)) * (-(tailSum b t N : ZMod (8 ^ N))) := by ring
  have h9unit : IsUnit ((9 : ℕ) : ZMod (8 ^ N)) :=
    (ZMod.isUnit_iff_coprime 9 (8 ^ N)).mpr ((by decide : Nat.Coprime 9 8).pow_right N)
  have h9u : IsUnit (9 : ZMod (8 ^ N)) := by simpa using h9unit
  rw [h9u.mul_left_cancel h9c, nine_pow_mul_tailMod]

private lemma tailMod_castHom (b : ℕ → Bool) {M N : ℕ} (hMN : M ≤ N) (t : ℕ) :
    ZMod.castHom (pow_dvd_pow 8 hMN) (ZMod (8 ^ M)) (tailMod b N t) = tailMod b M t := by
  induction hMN with
  | refl => simp
  | @step N hMN ih =>
    have hcomp : ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ_of_le hMN)) (ZMod (8 ^ M)) =
        (ZMod.castHom (pow_dvd_pow 8 hMN) (ZMod (8 ^ M))).comp
          (ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ N)) (ZMod (8 ^ N))) := by
      rw [ZMod.castHom_comp]
    rw [hcomp, RingHom.comp_apply, tailMod_castHom_succ, ih]

private lemma sum_tailMod_eq_colResidue (b : ℕ → Bool) (L : ℕ) :
    ∑ i ∈ Finset.range 18, tailMod b L (i * L) = (colResidue b L : ZMod (8 ^ L)) := by
  apply zmod_mul_nine_pow_cancel
  rw [Finset.mul_sum]
  simp only [nine_pow_mul_tailMod, Finset.sum_neg_distrib]
  have hspec := colResidue_spec b L
  have hpoly : ∑ i ∈ Finset.range 18, tailSum b (i * L) L = colPoly b L := by
    unfold tailSum colPoly colCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hcast : (∑ i ∈ Finset.range 18, (tailSum b (i * L) L : ZMod (8 ^ L))) =
      (colPoly b L : ZMod (8 ^ L)) := by
    rw [← Nat.cast_sum, hpoly]
  rw [hcast]
  exact (eq_neg_of_add_eq_zero_left hspec).symm

/-! ### 1.2b Linear difference operator `P(E) = ∏_{i=1}^{17} (8^i E - 9^i)` -/

/-- Single shift-difference factor `(8^i E - 9^i) f(L) = 8^i f(L + 1) - 9^i f(L)`. -/
private def diffOp {α : Type*} [CommRing α] (i : ℕ) (f : ℕ → α) (L : ℕ) : α :=
  (8 : α) ^ i * f (L + 1) - (9 : α) ^ i * f L

/-- Composition of shift-difference factors `∏_{i ∈ l} (8^i E - 9^i)`. -/
private def prodDiffOp {α : Type*} [CommRing α] : List ℕ → (ℕ → α) → (ℕ → α)
  | [], f => f
  | i :: is, f => diffOp i (prodDiffOp is f)

private def idx17 : List ℕ := (List.range 17).map (· + 1)

private lemma mem_idx17 {i : ℕ} : i ∈ idx17 ↔ 1 ≤ i ∧ i ≤ 17 := by
  unfold idx17
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩

private lemma diffOp_comm {α : Type*} [CommRing α] (i j : ℕ) (f : ℕ → α) :
    diffOp i (diffOp j f) = diffOp j (diffOp i f) := by
  funext L
  unfold diffOp
  ring

private lemma prodDiffOp_cons_comm {α : Type*} [CommRing α] (i : ℕ) (l : List ℕ) (f : ℕ → α) :
    prodDiffOp (i :: l) f = prodDiffOp l (diffOp i f) := by
  induction l generalizing f with
  | nil => rfl
  | cons j js ih =>
    simp only [prodDiffOp]
    rw [diffOp_comm, ← ih]
    rfl

private lemma prodDiffOp_erase {α : Type*} [CommRing α] {i : ℕ} {l : List ℕ} (hi : i ∈ l)
    (f : ℕ → α) :
    prodDiffOp l f = prodDiffOp (l.erase i) (diffOp i f) := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j js ih =>
    by_cases hij : j = i
    · subst hij
      rw [List.erase_cons_head, prodDiffOp_cons_comm]
    · have hi' : i ∈ js := by
        rcases List.mem_cons.mp hi with rfl | h
        · exact absurd rfl hij
        · exact h
      have hbeq : ¬ (j == i) = true := by simp [hij]
      rw [List.erase_cons_tail hbeq]
      simp only [prodDiffOp]
      rw [ih hi']

private lemma prodDiffOp_zero {α : Type*} [CommRing α] (l : List ℕ) (L : ℕ) :
    prodDiffOp l (fun _ => (0 : α)) L = 0 := by
  induction l generalizing L with
  | nil => rfl
  | cons i is ih => simp [prodDiffOp, diffOp, ih]

private lemma prodDiffOp_add {α : Type*} [CommRing α] (l : List ℕ) (f g : ℕ → α) (L : ℕ) :
    prodDiffOp l (fun k => f k + g k) L = prodDiffOp l f L + prodDiffOp l g L := by
  induction l generalizing L with
  | nil => rfl
  | cons i is ih =>
    simp only [prodDiffOp, diffOp, ih]
    ring

private lemma prodDiffOp_sum {α : Type*} [CommRing α] {ι : Type*} (s : Finset ι)
    (l : List ℕ) (F : ι → ℕ → α) (L : ℕ) :
    prodDiffOp l (fun k => ∑ x ∈ s, F x k) L = ∑ x ∈ s, prodDiffOp l (F x) L := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using prodDiffOp_zero (α := α) l L
  | @insert a s ha ih =>
    have hfun : (fun k => ∑ x ∈ insert a s, F x k) = fun k => F a k + ∑ x ∈ s, F x k := by
      funext k; exact Finset.sum_insert ha
    rw [hfun, prodDiffOp_add, ih, Finset.sum_insert ha]

private lemma prodDiffOp_const {α : Type*} [CommRing α] (l : List ℕ) (c : α) (L : ℕ) :
    prodDiffOp l (fun _ => c) L = (l.map (fun i => (8 : α) ^ i - (9 : α) ^ i)).prod * c := by
  induction l generalizing L with
  | nil => simp [prodDiffOp]
  | cons i is ih =>
    simp only [prodDiffOp, diffOp, ih, List.map_cons, List.prod_cons]
    ring

private lemma prodDiffOp_map_ringHom {α β : Type*} [CommRing α] [CommRing β] (φ : α →+* β)
    (l : List ℕ) (f : ℕ → α) (L : ℕ) :
    φ (prodDiffOp l f L) = prodDiffOp l (fun k => φ (f k)) L := by
  induction l generalizing L with
  | nil => rfl
  | cons i is ih =>
    simp only [prodDiffOp, diffOp, map_sub, map_mul, map_pow, map_ofNat, ih]

private lemma prodDiffOp_congr_ge {α : Type*} [CommRing α] (l : List ℕ) {f g : ℕ → α} {L : ℕ}
    (h : ∀ k, L ≤ k → f k = g k) :
    prodDiffOp l f L = prodDiffOp l g L := by
  induction l generalizing L with
  | nil => exact h L le_rfl
  | cons i is ih =>
    simp only [prodDiffOp, diffOp]
    rw [ih (fun k hk => h k (by omega)), ih h]

private lemma abs_prodDiffOp_le_of_bdd (l : List ℕ) (f : ℕ → ℤ) (C : ℤ)
    (hf : ∀ k, |f k| ≤ C) (L : ℕ) :
    |prodDiffOp l f L| ≤ (l.map (fun i => (8 : ℤ) ^ i + (9 : ℤ) ^ i)).prod * C := by
  induction l generalizing L with
  | nil => simpa [prodDiffOp] using hf L
  | cons i is ih =>
    simp only [prodDiffOp, diffOp, List.map_cons, List.prod_cons]
    have h1 := ih (L + 1)
    have h2 := ih L
    have h8 : |(8 : ℤ) ^ i| = (8 : ℤ) ^ i := abs_of_nonneg (by positivity)
    have h9 : |(9 : ℤ) ^ i| = (9 : ℤ) ^ i := abs_of_nonneg (by positivity)
    calc |(8 : ℤ) ^ i * prodDiffOp is f (L + 1) - (9 : ℤ) ^ i * prodDiffOp is f L|
        ≤ |(8 : ℤ) ^ i * prodDiffOp is f (L + 1)| + |(9 : ℤ) ^ i * prodDiffOp is f L| :=
          abs_sub _ _
      _ = (8 : ℤ) ^ i * |prodDiffOp is f (L + 1)| + (9 : ℤ) ^ i * |prodDiffOp is f L| := by
          rw [abs_mul, abs_mul, h8, h9]
      _ ≤ (8 : ℤ) ^ i * ((is.map (fun j => (8 : ℤ) ^ j + (9 : ℤ) ^ j)).prod * C) +
          (9 : ℤ) ^ i * ((is.map (fun j => (8 : ℤ) ^ j + (9 : ℤ) ^ j)).prod * C) := by
          gcongr
      _ = ((8 : ℤ) ^ i + (9 : ℤ) ^ i) * (is.map (fun j => (8 : ℤ) ^ j + (9 : ℤ) ^ j)).prod * C := by
          ring

private lemma abs_prodDiffOp_le_of_weighted (l : List ℕ) (f : ℕ → ℝ) (δ : ℝ)
    {L₀ : ℕ} (hf : ∀ k, L₀ ≤ k → |f k| ≤ δ * (8 : ℝ) ^ k) :
    ∀ L, L₀ ≤ L →
      |prodDiffOp l f L| ≤ δ * (8 : ℝ) ^ L * (l.map (fun i => (8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i)).prod := by
  induction l with
  | nil =>
    intro L hL
    simpa [prodDiffOp] using hf L hL
  | cons i is ih =>
    intro L hL
    simp only [prodDiffOp, diffOp, List.map_cons, List.prod_cons]
    have h1 := ih (L + 1) (by omega)
    have h2 := ih L hL
    have h8 : |(8 : ℝ) ^ i| = (8 : ℝ) ^ i := abs_of_nonneg (by positivity)
    have h9 : |(9 : ℝ) ^ i| = (9 : ℝ) ^ i := abs_of_nonneg (by positivity)
    calc |(8 : ℝ) ^ i * prodDiffOp is f (L + 1) - (9 : ℝ) ^ i * prodDiffOp is f L|
        ≤ |(8 : ℝ) ^ i * prodDiffOp is f (L + 1)| + |(9 : ℝ) ^ i * prodDiffOp is f L| :=
          abs_sub _ _
      _ = (8 : ℝ) ^ i * |prodDiffOp is f (L + 1)| + (9 : ℝ) ^ i * |prodDiffOp is f L| := by
          rw [abs_mul, abs_mul, h8, h9]
      _ ≤ (8 : ℝ) ^ i * (δ * (8 : ℝ) ^ (L + 1) *
            (is.map (fun j => (8 : ℝ) ^ (j + 1) + (9 : ℝ) ^ j)).prod) +
          (9 : ℝ) ^ i * (δ * (8 : ℝ) ^ L *
            (is.map (fun j => (8 : ℝ) ^ (j + 1) + (9 : ℝ) ^ j)).prod) := by
          gcongr
      _ = δ * (8 : ℝ) ^ L * (((8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i) *
            (is.map (fun j => (8 : ℝ) ^ (j + 1) + (9 : ℝ) ^ j)).prod) := by
          rw [pow_succ (8 : ℝ) L, pow_succ (8 : ℝ) i]; ring

private def P1Int : ℤ := (idx17.map (fun i => (8 : ℤ) ^ i - (9 : ℤ) ^ i)).prod

private lemma P1Int_abs_eq :
    P1Int.natAbs = ∏ i ∈ Finset.Icc 1 17, (9 ^ i - 8 ^ i) := by
  unfold P1Int idx17
  have h : ((((List.range 17).map (· + 1)).map (fun i => (8 : ℤ) ^ i - (9 : ℤ) ^ i)).prod).natAbs =
      (((List.range 17).map (· + 1)).map (fun i => ((8 : ℤ) ^ i - (9 : ℤ) ^ i).natAbs)).prod := by
    generalize (List.range 17).map (· + 1) = l
    induction l with
    | nil => simp
    | cons a as ih => simp [Int.natAbs_mul, ih]
  rw [h]
  have hIcc : (Finset.Icc 1 17).val = ((List.range 17).map (· + 1) : Multiset ℕ) := by decide
  rw [Finset.prod, hIcc, Multiset.map_coe, Multiset.prod_coe]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  have hle : 8 ^ i ≤ 9 ^ i := Nat.pow_le_pow_left (by decide) i
  have hsub : (8 : ℤ) ^ i - (9 : ℤ) ^ i = -(((9 ^ i - 8 ^ i : ℕ) : ℤ)) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]

private lemma P1Int_ne_zero : P1Int ≠ 0 := by
  intro h
  have h1 : P1Int.natAbs = 0 := Int.natAbs_eq_zero.mpr h
  rw [P1Int_abs_eq] at h1
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 17, (9 ^ i - 8 ^ i) := by
    apply Finset.prod_pos
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have : 8 ^ i < 9 ^ i := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  omega

private lemma P1Int_coprime_six : Nat.Coprime P1Int.natAbs 6 := by
  rw [P1Int_abs_eq]
  apply Nat.Coprime.prod_left
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have h8 : 8 ^ i % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ', show (8 : ℕ) = 2 * 4 by decide, mul_assoc]
    exact Nat.mul_mod_right 2 _
  have h9 : 9 ^ i % 2 = 1 := by
    have : Odd (9 ^ i) := (by decide : Odd 9).pow
    rw [Nat.odd_iff] at this; exact this
  have h93 : 9 ^ i % 3 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [pow_succ', show (9 : ℕ) = 3 * 3 by decide, mul_assoc]
    exact Nat.mul_mod_right 3 _
  have h83 : 8 ^ i % 3 = 1 ∨ 8 ^ i % 3 = 2 := by
    have hcop : Nat.Coprime (8 ^ i) 3 := (by decide : Nat.Coprime 8 3).pow_left i
    have hnd : ¬ 3 ∣ 8 ^ i := fun hd => by
      have := Nat.dvd_gcd hd dvd_rfl
      rw [hcop.gcd_eq_one] at this; omega
    omega
  have hle : 8 ^ i ≤ 9 ^ i := Nat.pow_le_pow_left (by decide) i
  have hmod2 : (9 ^ i - 8 ^ i) % 2 = 1 := by omega
  have hmod3 : (9 ^ i - 8 ^ i) % 3 ≠ 0 := by omega
  have hc2 : Nat.Coprime (9 ^ i - 8 ^ i) 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hc3 : Nat.Coprime (9 ^ i - 8 ^ i) 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  simpa using hc2.mul_right hc3

private lemma prod_idx17_real_eq :
    (idx17.map (fun i => (8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i)).prod =
      ∏ i ∈ Finset.Icc 1 17, ((8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i) := by
  unfold idx17
  have hIcc : (Finset.Icc 1 17).val = ((List.range 17).map (· + 1) : Multiset ℕ) := by decide
  rw [Finset.prod, hIcc, Multiset.map_coe, Multiset.prod_coe]

private lemma P1Int_abs_lt_gapProd :
    (P1Int.natAbs : ℝ) < ∏ i ∈ Finset.Icc 1 17, ((8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i) := by
  rw [P1Int_abs_eq, Nat.cast_prod]
  have hle : ∀ i ∈ Finset.Icc 1 17,
      ((9 ^ i - 8 ^ i : ℕ) : ℝ) < (8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i := by
    intro i _
    have hle' : 8 ^ i ≤ 9 ^ i := Nat.pow_le_pow_left (by decide) i
    rw [Nat.cast_sub hle']
    push_cast
    have hpos8 : (0 : ℝ) < (8 : ℝ) ^ i := by positivity
    have hpos81 : (0 : ℝ) < (8 : ℝ) ^ (i + 1) := by positivity
    linarith
  have hpos : ∀ i ∈ Finset.Icc 1 17, (0 : ℝ) < ((9 ^ i - 8 ^ i : ℕ) : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hlt : 8 ^ i < 9 ^ i := Nat.pow_lt_pow_left (by decide) (by omega)
    exact_mod_cast (show 0 < 9 ^ i - 8 ^ i by omega)
  have hgen : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), s.Nonempty →
      (∀ i ∈ s, 0 < f i) → (∀ i ∈ s, f i < g i) → ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
    classical
    intro s f g hne hf hfg
    induction s using Finset.induction_on with
    | empty => simp at hne
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using hfg a (Finset.mem_insert_self a ∅)
      · have h1 := hfg a (Finset.mem_insert_self a s)
        have h2 := ih hsne (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
        have ha0 : 0 < f a := hf a (Finset.mem_insert_self a s)
        have hs0 : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => hf i (Finset.mem_insert_of_mem hi)
        exact mul_lt_mul'' h1 h2 ha0.le hs0.le
  exact hgen _ _ _ ⟨1, by decide⟩ hpos hle

/-- Easy direction of the dichotomy: any positive integer `9/8` orbit has
`R_L(b) ≤ 18 * (u 0 + 1) * (9 / 8)^{17 L}` for all `L`, hence `R_L(b) / 8^L → 0`. -/
theorem realizesNineEighths_colResidue_bound {b : ℕ → Bool} (hreal : RealizesNineEighths b) :
    (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (colResidue b L : ℝ) ≤ C * ((9 : ℝ) / 8) ^ (17 * L)) ∧
    Tendsto (fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L) atTop (nhds 0) := by
  obtain ⟨u, hu0, hrec⟩ := hreal
  have hgrow : ∀ t : ℕ, 8 ^ t * (u t + 1) ≤ 9 ^ t * (u 0 + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hr := hrec t
      have hb := bitNat_le_one b t
      have hstep : 8 * (u (t + 1) + 1) ≤ 9 * (u t + 1) := by omega
      calc 8 ^ (t + 1) * (u (t + 1) + 1)
          = 8 ^ t * (8 * (u (t + 1) + 1)) := by rw [pow_succ]; ring
        _ ≤ 8 ^ t * (9 * (u t + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 9 * (8 ^ t * (u t + 1)) := by ring
        _ ≤ 9 * (9 ^ t * (u 0 + 1)) := Nat.mul_le_mul_left _ ih
        _ = 9 ^ (t + 1) * (u 0 + 1) := by rw [pow_succ']; ring
  have hR_le_V : ∀ L : ℕ, colResidue b L ≤ ∑ i ∈ Finset.range 18, u (i * L) := by
    intro L
    let V : ℕ → ℕ := fun j => ∑ i ∈ Finset.range 18, u (i * L + j)
    have hV_step : ∀ j, 8 * V (j + 1) = 9 * V j + colCount b L j := by
      intro j
      unfold V colCount
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [add_assoc] using hrec (i * L + j)
    have hV_iter : ∀ k, 8 ^ k * V k = 9 ^ k * V 0 +
        ∑ j ∈ Finset.range k, 8 ^ j * 9 ^ (k - 1 - j) * colCount b L j := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        have hsum : ∑ j ∈ Finset.range k, 8 ^ j * 9 ^ (k - j) * colCount b L j =
            9 * ∑ j ∈ Finset.range k, 8 ^ j * 9 ^ (k - 1 - j) * colCount b L j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
          ring
        rw [hsum]
        calc 8 ^ (k + 1) * V (k + 1)
            = 8 ^ k * (8 * V (k + 1)) := by rw [pow_succ]; ring
          _ = 8 ^ k * (9 * V k + colCount b L k) := by rw [hV_step k]
          _ = 9 * (8 ^ k * V k) + 8 ^ k * colCount b L k := by ring
          _ = 9 * (9 ^ k * V 0 + ∑ j ∈ Finset.range k, 8 ^ j * 9 ^ (k - 1 - j) * colCount b L j)
                + 8 ^ k * colCount b L k := by rw [ih]
          _ = 9 ^ (k + 1) * V 0 +
                (9 * ∑ j ∈ Finset.range k, 8 ^ j * 9 ^ (k - 1 - j) * colCount b L j +
                8 ^ k * colCount b L k) := by rw [pow_succ']; ring
    have hVL := hV_iter L
    change 8 ^ L * V L = 9 ^ L * V 0 + colPoly b L at hVL
    have hmod : (9 ^ L : ZMod (8 ^ L)) * (V 0 : ZMod (8 ^ L)) + (colPoly b L : ZMod (8 ^ L)) = 0 := by
      have hc := congrArg (fun n : ℕ => (n : ZMod (8 ^ L))) hVL
      push_cast at hc
      rw [eight_pow_eq_zero_zmod, zero_mul] at hc
      exact hc.symm
    have hEq : (colResidue b L : ZMod (8 ^ L)) = (V 0 : ZMod (8 ^ L)) := by
      apply zmod_mul_nine_pow_cancel
      rw [eq_neg_of_add_eq_zero_left (colResidue_spec b L), eq_neg_of_add_eq_zero_left hmod]
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (colResidue_lt b L)] at hval
    rw [hval]
    have hV0 : V 0 = ∑ i ∈ Finset.range 18, u (i * L) := by simp [V]
    rw [← hV0]
    exact Nat.mod_le _ _
  have hbound : ∀ L : ℕ, (colResidue b L : ℝ) ≤ (18 * ((u 0 : ℝ) + 1)) * ((9 : ℝ) / 8) ^ (17 * L) := by
    intro L
    have h1 : (colResidue b L : ℝ) ≤ ∑ i ∈ Finset.range 18, (u (i * L) : ℝ) := by
      exact_mod_cast hR_le_V L
    refine h1.trans ?_
    calc ∑ i ∈ Finset.range 18, (u (i * L) : ℝ)
        ≤ ∑ _i ∈ Finset.range 18, ((u 0 : ℝ) + 1) * ((9 : ℝ) / 8) ^ (17 * L) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi17 : i ≤ 17 := by have := Finset.mem_range.mp hi; omega
          have hgR : (8 : ℝ) ^ (i * L) * ((u (i * L) : ℝ) + 1) ≤
              (9 : ℝ) ^ (i * L) * ((u 0 : ℝ) + 1) := by exact_mod_cast hgrow (i * L)
          have hu_le : (u (i * L) : ℝ) ≤ ((u 0 : ℝ) + 1) * ((9 : ℝ) / 8) ^ (i * L) := by
            rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (i * L)]
          have hpow : ((9 : ℝ) / 8) ^ (i * L) ≤ ((9 : ℝ) / 8) ^ (17 * L) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right L hi17)
          exact hu_le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = (18 * ((u 0 : ℝ) + 1)) * ((9 : ℝ) / 8) ^ (17 * L) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine ⟨⟨18 * ((u 0 : ℝ) + 1), by positivity, hbound⟩, ?_⟩
  have hr : ((9 : ℝ) ^ 17 / (8 : ℝ) ^ 18) < 1 := by norm_num
  have hgeom : Tendsto (fun L : ℕ => (18 * ((u 0 : ℝ) + 1)) * ((9 : ℝ) ^ 17 / (8 : ℝ) ^ 18) ^ L)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
      (18 * ((u 0 : ℝ) + 1))
  refine squeeze_zero (fun L => by positivity) (fun L => ?_) hgeom
  have hb := hbound L
  have hdiv := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ L)
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, div_pow, div_div, ← pow_add, show 17 * L + L = 18 * L by omega,
    pow_mul, pow_mul, ← div_pow]

/-- **All-word 18-row `9/8` arithmetic dichotomy.**
For every nonzero binary word `b : ℕ → Bool`, precisely one of the following holds:
1. `b` realizes a positive integer `9/8` orbit (with `R_L(b) = O((9/8)^{17 L})`), OR
2. `limsup_{L → ∞} (R_L(b) : ℝ) / 8^L ≥ 1 / (9 * ∏_{i=1}^{17} (8^{i+1} + 9^i))`. -/
theorem all_word_18_row_arithmetic_dichotomy {b : ℕ → Bool} (hb_nz : ∃ t, b t = true) :
    (RealizesNineEighths b ∧
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (colResidue b L : ℝ) ≤ C * ((9 : ℝ) / 8) ^ (17 * L)) ∨
    (¬ RealizesNineEighths b ∧
      nineEighthsGapConst ≤
        Filter.limsup (fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L) atTop) := by
  set f : ℕ → ℝ := fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L with hf_def
  have hf_nonneg : ∀ L, 0 ≤ f L := fun L => by positivity
  have hf_le_one : ∀ L, f L ≤ 1 := fun L => by
    rw [hf_def, div_le_one (by positivity)]
    exact_mod_cast (colResidue_lt b L).le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_le_one)⟩
  have hbdd_ge : IsBoundedUnder (fun x₁ x₂ => x₂ ≥ x₁) atTop f := hbdd
  by_cases hreal : RealizesNineEighths b
  · left
    exact ⟨hreal, (realizesNineEighths_colResidue_bound hreal).1⟩
  · right
    refine ⟨hreal, ?_⟩
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (Filter.limsup f atTop + nineEighthsGapConst) / 2 with hδ_def
    have hδ_gt : Filter.limsup f atTop < δ := by linarith
    have hδ_lt : δ < nineEighthsGapConst := by linarith
    have hδ_pos : 0 < δ := by
      have h0 : 0 ≤ Filter.limsup f atTop :=
        le_limsup_of_frequently_le (Frequently.of_forall hf_nonneg) hbdd
      linarith [nineEighthsGapConst_pos]
    have hev : ∀ᶠ L in atTop, f L < δ := eventually_lt_of_limsup_lt hδ_gt hbdd_ge
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
    let B : ℕ → ℤ := fun L =>
      ∑ i ∈ Finset.Icc 1 17, prodDiffOp (idx17.erase i) (fun k => (tailSum b (i * k) i : ℤ)) L
    let A : ℕ → ℤ := fun L => prodDiffOp idx17 (fun k => (colResidue b k : ℤ)) L - B L
    -- Step 1: Uniform bound on |B L|
    have hB_bdd : ∃ M : ℤ, 0 ≤ M ∧ ∀ L, |B L| ≤ M := by
      let M_i : ℕ → ℤ := fun i =>
        ((idx17.erase i).map (fun j => (8 : ℤ) ^ j + (9 : ℤ) ^ j)).prod * (9 : ℤ) ^ i
      refine ⟨∑ i ∈ Finset.Icc 1 17, M_i i, ?_, ?_⟩
      · refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (by positivity)
        exact List.prod_nonneg fun x hx => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; positivity
      · intro L
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine abs_prodDiffOp_le_of_bdd (idx17.erase i) _ ((9 : ℤ) ^ i) ?_ L
        intro k
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast tailSum_le_nine_pow b (i * k) i
    obtain ⟨M_B, hMB_nonneg, hMB⟩ := hB_bdd
    -- Step 2: Congruence (A L : ZMod (8^L)) = (P1Int : ZMod (8^L)) * tailMod b L 0
    have hA_mod : ∀ L : ℕ, (A L : ZMod (8 ^ L)) = (P1Int : ZMod (8 ^ L)) * tailMod b L 0 := by
      intro L
      have hPR : ((prodDiffOp idx17 (fun k => (colResidue b k : ℤ)) L : ℤ) : ZMod (8 ^ L)) =
          prodDiffOp idx17 (fun k => ∑ i ∈ Finset.range 18, tailMod b L (i * k)) L := by
        have hmap := prodDiffOp_map_ringHom (Int.castRingHom (ZMod (8 ^ L))) idx17
          (fun k => (colResidue b k : ℤ)) L
        simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
        rw [hmap]
        apply prodDiffOp_congr_ge
        intro k hk
        have hcast := congrArg (ZMod.castHom (pow_dvd_pow 8 hk) (ZMod (8 ^ L)))
          (sum_tailMod_eq_colResidue b k)
        simp only [map_sum, map_natCast] at hcast
        rw [← hcast]
        refine Finset.sum_congr rfl fun i _ => tailMod_castHom b hk (i * k)
      have hsplit : prodDiffOp idx17 (fun k => ∑ i ∈ Finset.range 18, tailMod b L (i * k)) L =
          (P1Int : ZMod (8 ^ L)) * tailMod b L 0 + (B L : ZMod (8 ^ L)) := by
        rw [prodDiffOp_sum]
        have h18 : Finset.range 18 = insert 0 (Finset.Icc 1 17) := by decide
        rw [h18, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 17)]
        congr 1
        · have h0 : (fun k => tailMod b L (0 * k)) = fun _ => tailMod b L 0 := by
            funext k; simp
          rw [h0, prodDiffOp_const]
          congr 1
          unfold P1Int
          rw [Int.cast_list_prod, List.map_map]
          congr 1; ext i; simp
        · dsimp only [B]
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_mem : i ∈ idx17 := mem_idx17.mpr (Finset.mem_Icc.mp hi)
          rw [prodDiffOp_erase hi_mem]
          have hmap := prodDiffOp_map_ringHom (Int.castRingHom (ZMod (8 ^ L))) (idx17.erase i)
            (fun k => (tailSum b (i * k) i : ℤ)) L
          simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
          rw [hmap]
          apply prodDiffOp_congr_ge
          intro k _
          dsimp only [diffOp]
          rw [show i * (k + 1) = i * k + i by ring]
          exact tailMod_iter_step b L (i * k) i
      dsimp only [A]
      rw [Int.cast_sub, hPR, hsplit]
      ring
    -- Step 3: 8^L ∣ A (L + 1) - A L for every L
    have hA_dvd : ∀ L : ℕ, (8 : ℤ) ^ L ∣ A (L + 1) - A L := by
      intro L
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ L)) (ZMod (8 ^ L)))
        (hA_mod (L + 1))
      simp only [map_intCast, map_mul] at hcast
      rw [tailMod_castHom b (Nat.le_succ L) 0, ← hA_mod L] at hcast
      have hzero : ((A (L + 1) - A L : ℤ) : ZMod (8 ^ L)) = 0 := by
        rw [Int.cast_sub, hcast, sub_self]
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (A (L + 1) - A L) (8 ^ L)).mp hzero
      exact_mod_cast hd
    -- Step 4: For sufficiently large L, |A (L + 1) - A L| < 8^L, forcing A (L + 1) = A L
    set Gprod : ℝ := ∏ i ∈ Finset.Icc 1 17, ((8 : ℝ) ^ (i + 1) + (9 : ℝ) ^ i) with hGprod
    have hGprod_pos : 0 < Gprod := Finset.prod_pos fun i _ => by positivity
    have h9δG : 9 * δ * Gprod < 1 := by
      have h1 : δ < 1 / (9 * Gprod) := hδ_lt
      rw [lt_div_iff₀ (by positivity)] at h1
      linarith
    have hmargin_pos : 0 < 1 - 9 * δ * Gprod := by linarith
    have hpow_gt : ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L, L₁ ≤ L → (2 * (M_B : ℝ)) < (1 - 9 * δ * Gprod) * (8 : ℝ) ^ L := by
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (M_B : ℝ)) / (1 - 9 * δ * Gprod))
      refine ⟨max L₀ N, le_max_left _ _, fun L hL => ?_⟩
      have hNL : (N : ℝ) ≤ (8 : ℝ) ^ L := by
        have h1 : N ≤ L := le_trans (le_max_right _ _) hL
        have h2 : L + 1 ≤ 8 ^ L := by
          clear h1 hN hL
          induction L with
          | zero => simp
          | succ L ih => rw [pow_succ']; nlinarith
        have h3 : (N : ℝ) ≤ (L + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ L + 1)
        exact h3.trans (by exact_mod_cast h2)
      have hgt : (2 * (M_B : ℝ)) / (1 - 9 * δ * Gprod) < (8 : ℝ) ^ L := lt_of_lt_of_le hN hNL
      rw [div_lt_iff₀ hmargin_pos] at hgt
      linarith
    obtain ⟨L₁, hL₁_ge, hL₁_gap⟩ := hpow_gt
    have hR_bdd : ∀ k, L₀ ≤ k → |(colResidue b k : ℝ)| ≤ δ * (8 : ℝ) ^ k := by
      intro k hk
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have := hL₀ k hk
      rw [hf_def, div_lt_iff₀ (by positivity)] at this
      exact this.le
    have hA_const : ∀ L, L₁ ≤ L → A L = A L₁ := by
      intro L hL
      obtain ⟨d, rfl⟩ : ∃ d, L = L₁ + d := ⟨L - L₁, by omega⟩
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show L₁ + (d + 1) = (L₁ + d) + 1 by omega]
        set k := L₁ + d with hk_def
        have hk_ge0 : L₀ ≤ k := by omega
        have hk_ge1 : L₁ ≤ k := by omega
        have hPR_bound : ∀ m, L₀ ≤ m →
            |((prodDiffOp idx17 (fun j => (colResidue b j : ℤ)) m : ℤ) : ℝ)| ≤
              δ * (8 : ℝ) ^ m * Gprod := by
          intro m hm
          have h1 := abs_prodDiffOp_le_of_weighted idx17 (fun j => (colResidue b j : ℝ)) δ
            hR_bdd m hm
          rw [prod_idx17_real_eq, ← hGprod] at h1
          have hmap := prodDiffOp_map_ringHom (Int.castRingHom ℝ) idx17
            (fun j => (colResidue b j : ℤ)) m
          simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
          rwa [hmap]
        have hPR_k := hPR_bound k hk_ge0
        have hPR_k1 := hPR_bound (k + 1) (by omega)
        have hBk : |(B k : ℝ)| ≤ (M_B : ℝ) := by exact_mod_cast hMB k
        have hBk1 : |(B (k + 1) : ℝ)| ≤ (M_B : ℝ) := by exact_mod_cast hMB (k + 1)
        have hdiff_lt : |(A (k + 1) - A k : ℝ)| < (8 : ℝ) ^ k := by
          set x1 : ℝ := ((prodDiffOp idx17 (fun j => (colResidue b j : ℤ)) (k + 1) : ℤ) : ℝ)
          set x0 : ℝ := ((prodDiffOp idx17 (fun j => (colResidue b j : ℤ)) k : ℤ) : ℝ)
          set y1 : ℝ := (B (k + 1) : ℝ)
          set y0 : ℝ := (B k : ℝ)
          have hAdiff : (A (k + 1) - A k : ℝ) = (x1 - x0) - (y1 - y0) := by
            dsimp only [A, x1, x0, y1, y0]; push_cast; ring
          have htri : |((x1 - x0) - (y1 - y0))| ≤ |x1| + |x0| + |y1| + |y0| := by
            linarith [abs_sub (x1 - x0) (y1 - y0), abs_sub x1 x0, abs_sub y1 y0]
          rw [hAdiff]
          have hpow1 : (8 : ℝ) ^ (k + 1) = 8 * (8 : ℝ) ^ k := by rw [pow_succ']
          have hgap := hL₁_gap k hk_ge1
          have h1' : |x1| ≤ 8 * (δ * Gprod * (8 : ℝ) ^ k) := by
            have : δ * (8 : ℝ) ^ (k + 1) * Gprod = 8 * (δ * Gprod * (8 : ℝ) ^ k) := by
              rw [hpow1]; ring
            linarith
          have h0' : |x0| ≤ δ * Gprod * (8 : ℝ) ^ k := by
            have : δ * (8 : ℝ) ^ k * Gprod = δ * Gprod * (8 : ℝ) ^ k := by ring
            linarith
          have hgap' : 2 * (M_B : ℝ) < (8 : ℝ) ^ k - 9 * (δ * Gprod * (8 : ℝ) ^ k) := by
            have : (1 - 9 * δ * Gprod) * (8 : ℝ) ^ k =
                (8 : ℝ) ^ k - 9 * (δ * Gprod * (8 : ℝ) ^ k) := by ring
            linarith
          linarith
        have hdiff_ltZ : |A (k + 1) - A k| < (8 : ℤ) ^ k := by exact_mod_cast hdiff_lt
        obtain ⟨c, hc⟩ := hA_dvd k
        have hc0 : c = 0 := by
          by_contra hne
          have hge1 : 1 ≤ |c| := Int.one_le_abs hne
          have h1 : (8 : ℤ) ^ k ≤ |A (k + 1) - A k| := by
            rw [hc, abs_mul, abs_of_pos (by positivity)]
            calc (8 : ℤ) ^ k = (8 : ℤ) ^ k * 1 := (mul_one _).symm
              _ ≤ (8 : ℤ) ^ k * |c| := mul_le_mul_of_nonneg_left hge1 (by positivity)
          omega
        have hsub0 : A (k + 1) - A k = 0 := by rw [hc, hc0, mul_zero]
        have hstep_eq : A (k + 1) = A k := sub_eq_zero.mp hsub0
        rw [hstep_eq, ih (by omega)]
    -- Step 5: Rational representation x_0 = a / q with q ∣ |P1Int|, coprime to 6
    let r0 : ℚ := (A L₁ : ℚ) / (P1Int : ℚ)
    let a : ℤ := r0.num
    let q : ℕ := r0.den
    have hq_pos : 0 < q := r0.pos
    have haq_cop : Nat.Coprime a.natAbs q := r0.reduced
    have hq_rel : (q : ℤ) * A L₁ = a * P1Int := by
      have h1 : (a : ℚ) / (q : ℚ) = (A L₁ : ℚ) / (P1Int : ℚ) := Rat.num_div_den r0
      have hP1Q : (P1Int : ℚ) ≠ 0 := Int.cast_ne_zero.mpr P1Int_ne_zero
      have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have h2 : (a : ℚ) * (P1Int : ℚ) = (A L₁ : ℚ) * (q : ℚ) := by
        field_simp [hP1Q, hqQ] at h1; linarith
      have h3 : ((q : ℤ) * A L₁ : ℚ) = ((a * P1Int : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast h3
    have hq_dvd_P1 : q ∣ P1Int.natAbs := by
      have hd : q ∣ a.natAbs * P1Int.natAbs := by
        refine ⟨(A L₁).natAbs, ?_⟩
        have h1 := congrArg Int.natAbs hq_rel
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
        linarith
      exact haq_cop.symm.dvd_of_dvd_mul_left hd
    have hq_cop6 : Nat.Coprime q 6 := P1Int_coprime_six.coprime_dvd_left hq_dvd_P1
    -- Step 6: q * tailMod b M 0 = a in ZMod (8^M) for ALL M
    have hq_tail0 : ∀ M : ℕ, (q : ZMod (8 ^ M)) * tailMod b M 0 = (a : ZMod (8 ^ M)) := by
      intro M
      have hlarge : ∀ L, L₁ ≤ L → (q : ZMod (8 ^ L)) * tailMod b L 0 = (a : ZMod (8 ^ L)) := by
        intro L hL
        have hP1_cop8 : Nat.Coprime P1Int.natAbs (8 ^ L) := by
          have h2 := (P1Int_coprime_six.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right (3 * L)
          rwa [show 2 ^ (3 * L) = 8 ^ L by rw [pow_mul]; norm_num] at h2
        have hP1_unit : IsUnit (P1Int : ZMod (8 ^ L)) := by
          have hu : IsUnit ((P1Int.natAbs : ℕ) : ZMod (8 ^ L)) :=
            (ZMod.isUnit_iff_coprime _ _).mpr hP1_cop8
          rcases Int.natAbs_eq P1Int with h | h
          · rw [h, Int.cast_natCast]; exact hu
          · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu.neg
        apply hP1_unit.mul_left_cancel
        have h1 := congrArg (fun x : ℤ => (x : ZMod (8 ^ L))) hq_rel
        push_cast at h1
        rw [← hA_const L hL] at h1
        calc (P1Int : ZMod (8 ^ L)) * ((q : ZMod (8 ^ L)) * tailMod b L 0)
            = (q : ZMod (8 ^ L)) * ((P1Int : ZMod (8 ^ L)) * tailMod b L 0) := by ring
          _ = (q : ZMod (8 ^ L)) * (A L : ZMod (8 ^ L)) := by rw [← hA_mod L]
          _ = (a : ZMod (8 ^ L)) * (P1Int : ZMod (8 ^ L)) := h1
          _ = (P1Int : ZMod (8 ^ L)) * (a : ZMod (8 ^ L)) := by ring
      have hL := hlarge (max L₁ M) (le_max_left _ _)
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow 8 (le_max_right L₁ M)) (ZMod (8 ^ M))) hL
      simp only [map_mul, map_natCast, map_intCast] at hcast
      rwa [tailMod_castHom b (le_max_right L₁ M) 0] at hcast
    -- Step 7: Construct the exact integer sequence z_t with 8 z_{t+1} = 9 z_t + q b_t
    have hz_ex : ∀ t : ℕ, ∃ z : ℤ, ∀ M : ℕ, (q : ZMod (8 ^ M)) * tailMod b M t = (z : ZMod (8 ^ M)) := by
      intro t
      induction t with
      | zero => exact ⟨a, hq_tail0⟩
      | succ t ih =>
        obtain ⟨zt, hzt⟩ := ih
        have hstep1 := congrArg (fun x => (q : ZMod (8 ^ 1)) * x) (tailMod_step b 1 t)
        simp only [mul_add, mul_left_comm (q : ZMod (8 ^ 1))] at hstep1
        rw [hzt 1] at hstep1
        have h8zero : (8 : ZMod (8 ^ 1)) = 0 := by simpa using eight_pow_eq_zero_zmod 1
        rw [h8zero, zero_mul] at hstep1
        have hdvd8 : (8 : ℤ) ∣ 9 * zt + (q : ℤ) * (bitNat b t : ℤ) := by
          have hz0 : ((9 * zt + (q : ℤ) * (bitNat b t : ℤ) : ℤ) : ZMod (8 ^ 1)) = 0 := by
            push_cast; exact hstep1.symm
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ 1)).mp hz0
          simpa using this
        obtain ⟨znext, hznext⟩ := hdvd8
        refine ⟨znext, fun M => ?_⟩
        have hstepM := congrArg (fun x => (q : ZMod (8 ^ (M + 1))) * x) (tailMod_step b (M + 1) t)
        simp only [mul_add, mul_left_comm (q : ZMod (8 ^ (M + 1)))] at hstepM
        rw [hzt (M + 1)] at hstepM
        have heq_cast : (9 : ZMod (8 ^ (M + 1))) * (zt : ZMod (8 ^ (M + 1))) +
            (q : ZMod (8 ^ (M + 1))) * (bitNat b t : ZMod (8 ^ (M + 1))) =
            (8 : ZMod (8 ^ (M + 1))) * (znext : ZMod (8 ^ (M + 1))) := by
          have := congrArg (fun x : ℤ => (x : ZMod (8 ^ (M + 1)))) hznext
          push_cast at this; exact this
        rw [heq_cast] at hstepM
        set xZ : ℤ := ((q : ZMod (8 ^ (M + 1))) * tailMod b (M + 1) (t + 1)).val - znext
        have h8x : (8 : ℤ) ^ (M + 1) ∣ 8 * xZ := by
          have hz0 : ((8 * xZ : ℤ) : ZMod (8 ^ (M + 1))) = 0 := by
            dsimp only [xZ]
            push_cast
            rw [ZMod.natCast_zmod_val, mul_sub, sub_eq_zero]
            exact hstepM
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ (M + 1))).mp hz0
        have h8M_x : (8 : ℤ) ^ M ∣ xZ := by
          rw [pow_succ'] at h8x
          exact (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).mp h8x
        have hcast0 : (xZ : ZMod (8 ^ M)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ M)).mpr (by exact_mod_cast h8M_x)
        have hcast_val : ((((q : ZMod (8 ^ (M + 1))) * tailMod b (M + 1) (t + 1)).val : ℕ) : ZMod (8 ^ M)) =
            (q : ZMod (8 ^ M)) * tailMod b M (t + 1) := by
          have h1 := congrArg (ZMod.castHom (pow_dvd_pow 8 (Nat.le_succ M)) (ZMod (8 ^ M)))
            (ZMod.natCast_zmod_val ((q : ZMod (8 ^ (M + 1))) * tailMod b (M + 1) (t + 1)))
          simp only [map_natCast, map_mul] at h1
          rw [tailMod_castHom b (Nat.le_succ M) (t + 1)] at h1
          exact h1
        dsimp only [xZ] at hcast0
        push_cast at hcast0
        rw [hcast_val] at hcast0
        exact sub_eq_zero.mp hcast0
    choose z hz_mod using hz_ex
    have hz0 : z 0 = a := by
      by_contra hne
      obtain ⟨M, hM⟩ : ∃ M : ℕ, |z 0 - a| < (8 : ℤ) ^ M := by
        refine ⟨(z 0 - a).natAbs + 1, ?_⟩
        have h1 : ∀ n : ℕ, n < 8 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ']; omega
        have h2 : |z 0 - a| = ((z 0 - a).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        rw [h2]; exact_mod_cast (by have := h1 ((z 0 - a).natAbs + 1); omega)
      have hdvd : (8 : ℤ) ^ M ∣ z 0 - a := by
        have h1 : ((z 0 - a : ℤ) : ZMod (8 ^ M)) = 0 := by
          rw [Int.cast_sub, ← hz_mod 0 M, hq_tail0 M, sub_self]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ M)).mp h1
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c = 0 := by
        by_contra hcne
        have hge1 : 1 ≤ |c| := Int.one_le_abs hcne
        have h1 : (8 : ℤ) ^ M ≤ |z 0 - a| := by
          rw [hc, abs_mul, abs_of_pos (by positivity)]
          calc (8 : ℤ) ^ M = (8 : ℤ) ^ M * 1 := (mul_one _).symm
            _ ≤ (8 : ℤ) ^ M * |c| := mul_le_mul_of_nonneg_left hge1 (by positivity)
        omega
      exact hne (sub_eq_zero.mp (by rw [hc, hc0, mul_zero]))
    have hz_rec : ∀ t : ℕ, 8 * z (t + 1) = 9 * z t + (q : ℤ) * (bitNat b t : ℤ) := by
      intro t
      by_contra hne
      set diff : ℤ := 8 * z (t + 1) - (9 * z t + (q : ℤ) * (bitNat b t : ℤ))
      obtain ⟨M, hM⟩ : ∃ M : ℕ, |diff| < (8 : ℤ) ^ M := by
        refine ⟨diff.natAbs + 1, ?_⟩
        have h1 : ∀ n : ℕ, n < 8 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ']; omega
        have h2 : |diff| = (diff.natAbs : ℤ) := (Int.natCast_natAbs _).symm
        rw [h2]; exact_mod_cast (by have := h1 (diff.natAbs + 1); omega)
      have hdvd : (8 : ℤ) ^ M ∣ diff := by
        have h1 : (diff : ZMod (8 ^ M)) = 0 := by
          dsimp only [diff]
          push_cast
          rw [← hz_mod (t + 1) M, ← hz_mod t M]
          have hstep := congrArg (fun x => (q : ZMod (8 ^ M)) * x) (tailMod_step b M t)
          simp only [mul_add, mul_left_comm (q : ZMod (8 ^ M))] at hstep
          rw [hstep, sub_self]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ M)).mp h1
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c = 0 := by
        by_contra hcne
        have hge1 : 1 ≤ |c| := Int.one_le_abs hcne
        have h1 : (8 : ℤ) ^ M ≤ |diff| := by
          rw [hc, abs_mul, abs_of_pos (by positivity)]
          calc (8 : ℤ) ^ M = (8 : ℤ) ^ M * 1 := (mul_one _).symm
            _ ≤ (8 : ℤ) ^ M * |c| := mul_le_mul_of_nonneg_left hge1 (by positivity)
        omega
      exact hne (sub_eq_zero.mp (show diff = 0 by rw [hc, hc0, mul_zero]))
    -- Step 8: Growth bound on |z t| and W_L = q * R_L eventually
    have hz_grow : ∀ t : ℕ, (8 : ℤ) ^ t * (|z t| + q) ≤ (9 : ℤ) ^ t * (|a| + q) := by
      intro t
      induction t with
      | zero => simp [hz0]
      | succ t ih =>
        have hr := hz_rec t
        have hb := bitNat_le_one b t
        have hstep : 8 * (|z (t + 1)| + q) ≤ 9 * (|z t| + q) := by
          have h1 : 8 * |z (t + 1)| = |8 * z (t + 1)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 8)]
          have h9abs : |(9 : ℤ)| = 9 := by decide
          have hqb_le : (q : ℤ) * (bitNat b t : ℤ) ≤ q := by
            have hb1 : (bitNat b t : ℤ) ≤ 1 := by exact_mod_cast hb
            simpa using mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg q)
          have hqb_abs : |(q : ℤ) * (bitNat b t : ℤ)| = (q : ℤ) * (bitNat b t : ℤ) :=
            abs_of_nonneg (by positivity)
          have h2 : |9 * z t + (q : ℤ) * (bitNat b t : ℤ)| ≤ 9 * |z t| + q := by
            calc |9 * z t + (q : ℤ) * (bitNat b t : ℤ)|
                ≤ |9 * z t| + |(q : ℤ) * (bitNat b t : ℤ)| := abs_add_le _ _
              _ = 9 * |z t| + (q : ℤ) * (bitNat b t : ℤ) := by
                  rw [abs_mul, h9abs, hqb_abs]
              _ ≤ 9 * |z t| + q := by linarith
          rw [hr] at h1
          linarith
        calc (8 : ℤ) ^ (t + 1) * (|z (t + 1)| + q)
            = (8 : ℤ) ^ t * (8 * (|z (t + 1)| + q)) := by rw [pow_succ]; ring
          _ ≤ (8 : ℤ) ^ t * (9 * (|z t| + q)) := mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = 9 * ((8 : ℤ) ^ t * (|z t| + q)) := by ring
          _ ≤ 9 * ((9 : ℤ) ^ t * (|a| + q)) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (9 : ℤ) ^ (t + 1) * (|a| + q) := by rw [pow_succ']; ring
    let W : ℕ → ℤ := fun L => ∑ i ∈ Finset.range 18, z (i * L)
    have hW_mod : ∀ L : ℕ, (8 : ℤ) ^ L ∣ W L - (q : ℤ) * (colResidue b L : ℤ) := by
      intro L
      have hz0' : ((W L - (q : ℤ) * (colResidue b L : ℤ) : ℤ) : ZMod (8 ^ L)) = 0 := by
        dsimp only [W]
        push_cast
        rw [← sum_tailMod_eq_colResidue b L, Finset.mul_sum]
        have hsum : ∑ i ∈ Finset.range 18, (z (i * L) : ZMod (8 ^ L)) =
            ∑ i ∈ Finset.range 18, (q : ZMod (8 ^ L)) * tailMod b L (i * L) :=
          Finset.sum_congr rfl fun i _ => (hz_mod (i * L) L).symm
        rw [hsum, sub_self]
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 ^ L)).mp hz0'
    have hW_size : ∀ L : ℕ, |(W L : ℝ)| ≤ 18 * ((|a| : ℝ) + q) * ((9 : ℝ) / 8) ^ (17 * L) := by
      intro L
      have h1 : |(W L : ℝ)| ≤ ∑ i ∈ Finset.range 18, |(z (i * L) : ℝ)| := by
        dsimp only [W]; rw [Int.cast_sum]; exact Finset.abs_sum_le_sum_abs _ _
      refine h1.trans ?_
      calc ∑ i ∈ Finset.range 18, |(z (i * L) : ℝ)|
          ≤ ∑ _i ∈ Finset.range 18, ((|a| : ℝ) + q) * ((9 : ℝ) / 8) ^ (17 * L) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi17 : i ≤ 17 := by have := Finset.mem_range.mp hi; omega
            have hgR : (8 : ℝ) ^ (i * L) * (|(z (i * L) : ℝ)| + q) ≤
                (9 : ℝ) ^ (i * L) * ((|a| : ℝ) + q) := by exact_mod_cast hz_grow (i * L)
            have hz_le : |(z (i * L) : ℝ)| ≤ ((|a| : ℝ) + q) * ((9 : ℝ) / 8) ^ (i * L) := by
              rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
              have hq8 : (0 : ℝ) ≤ (8 : ℝ) ^ (i * L) * (q : ℝ) := by positivity
              have hmul : |(z (i * L) : ℝ)| * (8 : ℝ) ^ (i * L) ≤
                  (8 : ℝ) ^ (i * L) * (|(z (i * L) : ℝ)| + q) := by linarith
              linarith
            have hpow : ((9 : ℝ) / 8) ^ (i * L) ≤ ((9 : ℝ) / 8) ^ (17 * L) :=
              pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right L hi17)
            exact hz_le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = 18 * ((|a| : ℝ) + q) * ((9 : ℝ) / 8) ^ (17 * L) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hq_le_Gprod : (q : ℝ) < Gprod := by
      have h1 : (q : ℝ) ≤ (P1Int.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr P1Int_ne_zero) hq_dvd_P1
      exact lt_of_le_of_lt h1 P1Int_abs_lt_gapProd
    have hqδ : (q : ℝ) * δ < 1 / 9 := by
      have h1 : δ < 1 / (9 * Gprod) := hδ_lt
      calc (q : ℝ) * δ < Gprod * (1 / (9 * Gprod)) :=
            mul_lt_mul_of_pos' hq_le_Gprod h1 hδ_pos (by positivity)
        _ = 1 / 9 := by field_simp
    have hW_small : ∃ L₂ : ℕ, L₀ ≤ L₂ ∧ ∀ L, L₂ ≤ L →
        |(W L : ℝ)| < (1 / 2 : ℝ) * (8 : ℝ) ^ L := by
      have hr : ((9 : ℝ) ^ 17 / (8 : ℝ) ^ 18) < 1 := by norm_num
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
        (18 * ((|a| : ℝ) + q))
      rw [mul_zero] at ht
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 (1 / 2) (by norm_num))
      refine ⟨max L₀ N, le_max_left _ _, fun L hL => ?_⟩
      have h1 := hW_size L
      have h2 := hN L (le_trans (le_max_right _ _) hL)
      have hrew : 18 * ((|a| : ℝ) + q) * ((9 : ℝ) / 8) ^ (17 * L) =
          (18 * ((|a| : ℝ) + q) * ((9 : ℝ) ^ 17 / (8 : ℝ) ^ 18) ^ L) * (8 : ℝ) ^ L := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul,
          show 18 * L = 17 * L + L by omega, pow_add (8 : ℝ) (17 * L) L]
        field_simp
      rw [hrew] at h1
      calc |(W L : ℝ)| ≤ (18 * ((|a| : ℝ) + q) * ((9 : ℝ) ^ 17 / (8 : ℝ) ^ 18) ^ L) * (8 : ℝ) ^ L := h1
        _ < (1 / 2 : ℝ) * (8 : ℝ) ^ L := mul_lt_mul_of_pos_right h2 (by positivity)
    obtain ⟨L₂, hL₂_ge, hL₂_W⟩ := hW_small
    have hW_eq_qR : ∀ L, L₂ ≤ L → W L = (q : ℤ) * (colResidue b L : ℤ) := by
      intro L hL
      have h1 := hL₂_W L hL
      have h2 : ((q : ℝ) * (colResidue b L : ℝ)) < (1 / 9 : ℝ) * (8 : ℝ) ^ L := by
        have hR := hL₀ L (le_trans hL₂_ge hL)
        rw [hf_def, div_lt_iff₀ (by positivity)] at hR
        calc (q : ℝ) * (colResidue b L : ℝ)
            ≤ (q : ℝ) * (δ * (8 : ℝ) ^ L) := mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg q)
          _ = ((q : ℝ) * δ) * (8 : ℝ) ^ L := by ring
          _ < (1 / 9 : ℝ) * (8 : ℝ) ^ L := mul_lt_mul_of_pos_right hqδ (by positivity)
      have hqR_abs : |(q : ℝ) * (colResidue b L : ℝ)| = (q : ℝ) * (colResidue b L : ℝ) :=
        abs_of_nonneg (by positivity)
      have hltR : |(W L - (q : ℤ) * (colResidue b L : ℤ) : ℝ)| < (8 : ℝ) ^ L := by
        calc |(W L - (q : ℤ) * (colResidue b L : ℤ) : ℝ)|
            ≤ |(W L : ℝ)| + |(q : ℝ) * (colResidue b L : ℝ)| := by
              simpa using abs_sub (W L : ℝ) ((q : ℝ) * (colResidue b L : ℝ))
          _ = |(W L : ℝ)| + (q : ℝ) * (colResidue b L : ℝ) := by rw [hqR_abs]
          _ < (1 / 2 : ℝ) * (8 : ℝ) ^ L + (1 / 9 : ℝ) * (8 : ℝ) ^ L := add_lt_add h1 h2
          _ < (8 : ℝ) ^ L := by
              have h8p : (0 : ℝ) < (8 : ℝ) ^ L := by positivity
              linarith
      have hltZ : |W L - (q : ℤ) * (colResidue b L : ℤ)| < (8 : ℤ) ^ L := by exact_mod_cast hltR
      obtain ⟨c, hc⟩ := hW_mod L
      have hc0 : c = 0 := by
        by_contra hcne
        have hge1 : 1 ≤ |c| := Int.one_le_abs hcne
        have h1 : (8 : ℤ) ^ L ≤ |W L - (q : ℤ) * (colResidue b L : ℤ)| := by
          rw [hc, abs_mul, abs_of_pos (by positivity)]
          calc (8 : ℤ) ^ L = (8 : ℤ) ^ L * 1 := (mul_one _).symm
            _ ≤ (8 : ℤ) ^ L * |c| := mul_le_mul_of_nonneg_left hge1 (by positivity)
        omega
      exact sub_eq_zero.mp (by rw [hc, hc0, mul_zero])
    -- Step 9: Deduce q = 1 using L = k * φ(q)
    have hq_eq_one : q = 1 := by
      have : NeZero q := ⟨hq_pos.ne'⟩
      have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq_pos
      let L := (L₂ + 1) * Nat.totient q
      have hL_ge : L₂ ≤ L := by
        calc L₂ ≤ L₂ + 1 := Nat.le_succ _
          _ = (L₂ + 1) * 1 := (mul_one _).symm
          _ ≤ (L₂ + 1) * Nat.totient q := Nat.mul_le_mul_left _ hphi_pos
      have hz_modq : ∀ t : ℕ, (8 : ZMod q) ^ t * (z t : ZMod q) = (9 : ZMod q) ^ t * (a : ZMod q) := by
        intro t
        induction t with
        | zero => simp [hz0]
        | succ t ih =>
          have h1 := congrArg (fun x : ℤ => (x : ZMod q)) (hz_rec t)
          push_cast at h1
          rw [ZMod.natCast_self, zero_mul, add_zero] at h1
          calc (8 : ZMod q) ^ (t + 1) * (z (t + 1) : ZMod q)
              = (8 : ZMod q) ^ t * (8 * (z (t + 1) : ZMod q)) := by rw [pow_succ]; ring
            _ = (8 : ZMod q) ^ t * (9 * (z t : ZMod q)) := by rw [h1]
            _ = 9 * ((8 : ZMod q) ^ t * (z t : ZMod q)) := by ring
            _ = 9 * ((9 : ZMod q) ^ t * (a : ZMod q)) := by rw [ih]
            _ = (9 : ZMod q) ^ (t + 1) * (a : ZMod q) := by rw [pow_succ']; ring
      have h8phi : (8 : ZMod q) ^ Nat.totient q = 1 := by
        have hcop8 : Nat.Coprime 8 q :=
          ((hq_cop6.coprime_dvd_right (by decide : 2 ∣ 6)).pow_right 3).symm
        have hu := ZMod.pow_totient (ZMod.unitOfCoprime 8 hcop8)
        have hv : ((ZMod.unitOfCoprime 8 hcop8 : (ZMod q)ˣ) : ZMod q) = (8 : ZMod q) := by
          simp [ZMod.coe_unitOfCoprime]
        rw [← hv, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
      have h9phi : (9 : ZMod q) ^ Nat.totient q = 1 := by
        have hcop9 : Nat.Coprime 9 q :=
          ((hq_cop6.coprime_dvd_right (by decide : 3 ∣ 6)).pow_right 2).symm
        have hu := ZMod.pow_totient (ZMod.unitOfCoprime 9 hcop9)
        have hv : ((ZMod.unitOfCoprime 9 hcop9 : (ZMod q)ˣ) : ZMod q) = (9 : ZMod q) := by
          simp [ZMod.coe_unitOfCoprime]
        rw [← hv, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
      have hziL : ∀ i : ℕ, (z (i * L) : ZMod q) = (a : ZMod q) := by
        intro i
        have h1 := hz_modq (i * L)
        have h8iL : (8 : ZMod q) ^ (i * L) = 1 := by
          dsimp only [L]
          rw [show i * ((L₂ + 1) * Nat.totient q) = Nat.totient q * (i * (L₂ + 1)) by ring,
            pow_mul, h8phi, one_pow]
        have h9iL : (9 : ZMod q) ^ (i * L) = 1 := by
          dsimp only [L]
          rw [show i * ((L₂ + 1) * Nat.totient q) = Nat.totient q * (i * (L₂ + 1)) by ring,
            pow_mul, h9phi, one_pow]
        rwa [h8iL, h9iL, one_mul, one_mul] at h1
      have hWL_zero : (W L : ZMod q) = 0 := by
        rw [hW_eq_qR L hL_ge]
        push_cast
        rw [ZMod.natCast_self, zero_mul]
      have h18a : ((18 * a : ℤ) : ZMod q) = 0 := by
        have hsum : (W L : ZMod q) = ∑ i ∈ Finset.range 18, (a : ZMod q) := by
          dsimp only [W]
          rw [Int.cast_sum]
          exact Finset.sum_congr rfl fun i _ => hziL i
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        simp only [Nat.cast_ofNat] at hsum
        push_cast
        rw [← hsum, hWL_zero]
      have hq_dvd_18a : q ∣ 18 * a.natAbs := by
        have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (18 * a) q).mp h18a
        have hna := Int.natAbs_dvd_natAbs.mpr hd
        simpa [Int.natAbs_mul] using hna
      have hq_dvd_18 : q ∣ 18 := haq_cop.symm.dvd_of_dvd_mul_right hq_dvd_18a
      have hq_cop18 : Nat.Coprime q 18 := by
        have hc2 := hq_cop6.coprime_dvd_right (by decide : 2 ∣ 6)
        have hc3 := hq_cop6.coprime_dvd_right (by decide : 3 ∣ 6)
        simpa using hc2.mul_right (hc3.pow_right 2)
      exact Nat.eq_one_of_dvd_one (by rw [← hq_cop18.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hq_dvd_18)
    -- Step 10: Deduce a ≥ 1 and obtain a positive integer 9/8 orbit, contradicting ¬ RealizesNineEighths b
    have hz_rec1 : ∀ t, 8 * z (t + 1) = 9 * z t + (bitNat b t : ℤ) := by
      intro t; simpa [hq_eq_one] using hz_rec t
    have ha_pos : 1 ≤ a := by
      rcases lt_trichotomy a 0 with hneg | hzero | hpos
      · exfalso
        have hall_neg : ∀ t, z t ≤ -1 := by
          intro t
          induction t with
          | zero => rw [hz0]; omega
          | succ t ih =>
            have hr := hz_rec1 t
            have hb := bitNat_le_one b t
            omega
        have hW_neg : W L₂ ≤ -18 := by
          dsimp only [W]
          have : ∑ i ∈ Finset.range 18, z (i * L₂) ≤ ∑ _i ∈ Finset.range 18, (-1 : ℤ) :=
            Finset.sum_le_sum fun i _ => hall_neg (i * L₂)
          simpa using this
        have hW_nn : 0 ≤ W L₂ := by
          rw [hW_eq_qR L₂ le_rfl, hq_eq_one]
          positivity
        omega
      · exfalso
        have hall_zero : ∀ t, z t = 0 ∧ b t = false := by
          intro t
          induction t with
          | zero =>
            have hz00 : z 0 = 0 := by rw [hz0, hzero]
            have hr := hz_rec1 0
            rw [hz00] at hr
            have hb0 : bitNat b 0 = 0 := by
              have := bitNat_le_one b 0; omega
            have hbf : b 0 = false := by
              unfold bitNat at hb0; cases h : b 0 <;> simp_all
            exact ⟨hz00, hbf⟩
          | succ t ih =>
            have hr := hz_rec1 t
            have hbt : bitNat b t = 0 := by unfold bitNat; simp [ih.2]
            have hzsucc : z (t + 1) = 0 := by rw [ih.1, hbt] at hr; omega
            have hr2 := hz_rec1 (t + 1)
            rw [hzsucc] at hr2
            have hb1 : bitNat b (t + 1) = 0 := by
              have := bitNat_le_one b (t + 1); omega
            have hbf : b (t + 1) = false := by
              unfold bitNat at hb1; cases h : b (t + 1) <;> simp_all
            exact ⟨hzsucc, hbf⟩
        obtain ⟨t, ht⟩ := hb_nz
        have := (hall_zero t).2
        rw [ht] at this; exact Bool.noConfusion this
      · omega
    have hz_pos : ∀ t, 1 ≤ z t := by
      intro t
      induction t with
      | zero => rw [hz0]; exact ha_pos
      | succ t ih =>
        have hr := hz_rec1 t
        have hb : (0 : ℤ) ≤ bitNat b t := Nat.cast_nonneg _
        omega
    apply hreal
    refine ⟨fun t => (z t).toNat, ?_, ?_⟩
    · dsimp only; have := hz_pos 0; omega
    · intro t
      dsimp only
      have h1 := hz_pos t
      have h2 := hz_pos (t + 1)
      have hc1 : ((z t).toNat : ℤ) = z t := Int.toNat_of_nonneg (by omega)
      have hc2 : ((z (t + 1)).toNat : ℤ) = z (t + 1) := Int.toNat_of_nonneg (by omega)
      have hr := hz_rec1 t
      omega

/-- **Exact characterization:** a nonzero binary word realizes a positive integer `9/8` orbit
if and only if `R_L(b) / 8^L → 0` as `L → ∞`. -/
theorem realizable_nine_eighths_iff_column_residue_little_o {b : ℕ → Bool}
    (hb_nz : ∃ t, b t = true) :
    RealizesNineEighths b ↔
      Tendsto (fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L) atTop (nhds 0) := by
  constructor
  · exact fun h => (realizesNineEighths_colResidue_bound h).2
  · intro ht
    rcases all_word_18_row_arithmetic_dichotomy hb_nz with ⟨hreal, _⟩ | ⟨_, hgap⟩
    · exact hreal
    · exfalso
      rw [ht.limsup_eq] at hgap
      linarith [nineEighthsGapConst_pos]

/-! ### 1.3 Full-dimension (`dim → 1`) bounded-run `9/8` exclusion -/

/-- A block index `k` is reserved if `k + 1 = 18 * 2^j` for some `j`, so its last bit lies at
position `18 * (m * 2^j) - 1`. -/
def IsReservedBlock (k : ℕ) : Prop := ∃ j : ℕ, k + 1 = 18 * 2 ^ j

instance : DecidablePred IsReservedBlock := fun k =>
  decidable_of_iff (∃ j < k + 1, k + 1 = 18 * 2 ^ j) <| by
    constructor
    · rintro ⟨j, _, h⟩; exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      refine ⟨j, ?_, h⟩
      have h2 : j < 2 ^ j := Nat.lt_two_pow_self
      omega

/-- Changing the final bit at `18 * L - 1` from `false` to `true` shifts `R_L` by `7 * 8^{L - 1} mod 8^L`. -/
private lemma colResidue_flip_last {b₀ b₁ : ℕ → Bool} {L : ℕ} (hL : 1 ≤ L)
    (hagree : ∀ t < 18 * L - 1, b₁ t = b₀ t)
    (hb0 : b₀ (18 * L - 1) = false) (hb1 : b₁ (18 * L - 1) = true) :
    (colResidue b₁ L : ZMod (8 ^ L)) =
      (colResidue b₀ L : ZMod (8 ^ L)) + ((7 * 8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) := by
  have hpoly : colPoly b₁ L = colPoly b₀ L + 8 ^ (L - 1) := by
    unfold colPoly
    have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range L, f j =
        (∑ j ∈ Finset.range (L - 1), f j) + f (L - 1) := by
      intro f
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      exact Finset.sum_range_succ f (L - 1)
    rw [hsplit, hsplit]
    have hlt : ∑ j ∈ Finset.range (L - 1), 8 ^ j * 9 ^ (L - 1 - j) * colCount b₁ L j =
        ∑ j ∈ Finset.range (L - 1), 8 ^ j * 9 ^ (L - 1 - j) * colCount b₀ L j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      apply congrArg (8 ^ j * 9 ^ (L - 1 - j) * ·)
      unfold colCount bitNat
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hidx_lt : i * L + j < 18 * L - 1 := by
        have h1 : i * L ≤ 17 * L := Nat.mul_le_mul_right L (by omega)
        omega
      rw [hagree (i * L + j) hidx_lt]
    rw [hlt]
    have hlast : colCount b₁ L (L - 1) = colCount b₀ L (L - 1) + 1 := by
      unfold colCount
      rw [show (18 : ℕ) = 17 + 1 by decide]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have h17 : ∑ i ∈ Finset.range 17, bitNat b₁ (i * L + (L - 1)) =
          ∑ i ∈ Finset.range 17, bitNat b₀ (i * L + (L - 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        unfold bitNat
        have hidx_lt : i * L + (L - 1) < 18 * L - 1 := by
          have h1 : i * L ≤ 16 * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hagree (i * L + (L - 1)) hidx_lt]
      rw [h17]
      have hidx : 17 * L + (L - 1) = 18 * L - 1 := by omega
      rw [hidx]
      unfold bitNat
      rw [hb0, hb1]
      simp
    rw [hlast]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring
  apply zmod_mul_nine_pow_cancel
  have hs0 : (9 ^ L : ZMod (8 ^ L)) * (colResidue b₀ L : ZMod (8 ^ L)) = -(colPoly b₀ L : ZMod (8 ^ L)) :=
    eq_neg_of_add_eq_zero_left (colResidue_spec b₀ L)
  have hs1 : (9 ^ L : ZMod (8 ^ L)) * (colResidue b₁ L : ZMod (8 ^ L)) = -(colPoly b₁ L : ZMod (8 ^ L)) :=
    eq_neg_of_add_eq_zero_left (colResidue_spec b₁ L)
  have h98 : (9 ^ L : ZMod (8 ^ L)) * ((7 * 8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) =
      -((8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) := by
    have h9mod8 : ∀ n : ℕ, (9 ^ n) % 8 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h9L := h9mod8 L
    obtain ⟨q, hq⟩ : ∃ q, 9 ^ L = 8 * q + 1 := ⟨9 ^ L / 8, by omega⟩
    have hid : 9 ^ L * (7 * 8 ^ (L - 1)) + 8 ^ (L - 1) = (7 * q + 1) * 8 ^ L := by
      have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hq, h8L]; ring
    have hcast := congrArg (fun n : ℕ => (n : ZMod (8 ^ L))) hid
    push_cast at hcast
    rw [eight_pow_eq_zero_zmod, mul_zero] at hcast
    exact eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_mul, Nat.cast_pow] using hcast)
  rw [mul_add, hs1, hs0, h98, hpoly]
  push_cast
  ring

/-- Nonconstant length-`m` Boolean blocks (`2^m - 2` blocks when `m ≥ 1`). -/
def nonConstBlocks (m : ℕ) : Finset (Fin m → Bool) :=
  (Finset.univ.erase (fun _ => false)).erase (fun _ => true)

lemma card_nonConstBlocks {m : ℕ} (hm : 1 ≤ m) :
    (nonConstBlocks m).card = 2 ^ m - 2 := by
  unfold nonConstBlocks
  have hne : (fun _ : Fin m => true) ≠ (fun _ : Fin m => false) := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    exact Bool.noConfusion this
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Allowed choice set for block `k`: all `2^m - 2` nonconstant blocks for non-reserved `k`, and
all `2^{m-1} - 2` blocks whose first `m - 1` bits are nonconstant and whose last bit is `false`
for reserved `k`. -/
def blockChoices (m k : ℕ) : Finset (Fin m → Bool) :=
  if IsReservedBlock k then
    Finset.univ.filter fun f =>
      (∃ i : Fin m, i.val < m - 1 ∧ f i = true) ∧
      (∃ i : Fin m, i.val < m - 1 ∧ f i = false) ∧
      (∀ h : m - 1 < m, f ⟨m - 1, h⟩ = false)
  else
    nonConstBlocks m

lemma card_blockChoices_nonReserved {m k : ℕ} (hm : 1 ≤ m) (hk : ¬ IsReservedBlock k) :
    (blockChoices m k).card = 2 ^ m - 2 := by
  simp [blockChoices, hk, card_nonConstBlocks hm]

lemma card_blockChoices_reserved {m k : ℕ} (hm : 3 ≤ m) (hk : IsReservedBlock k) :
    (blockChoices m k).card = 2 ^ (m - 1) - 2 := by
  simp only [blockChoices, hk, ↓reduceIte]
  let φ : (Fin (m - 1) → Bool) → (Fin m → Bool) :=
    fun g i => if h : i.val < m - 1 then g ⟨i.val, h⟩ else false
  have hinj : Set.InjOn φ (nonConstBlocks (m - 1) : Set (Fin (m - 1) → Bool)) := by
    intro g₁ _ g₂ _ heq
    funext ⟨i, hi⟩
    have h1 := congrFun heq ⟨i, by omega⟩
    simp only [φ, hi, ↓reduceDIte] at h1
    exact h1
  have himg : (nonConstBlocks (m - 1)).image φ =
      Finset.univ.filter fun f : Fin m → Bool =>
        (∃ i : Fin m, i.val < m - 1 ∧ f i = true) ∧
        (∃ i : Fin m, i.val < m - 1 ∧ f i = false) ∧
        (∀ h : m - 1 < m, f ⟨m - 1, h⟩ = false) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, rfl⟩
      unfold nonConstBlocks at hg
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hg
      have hnt : ∃ j : Fin (m - 1), g j = false := by
        by_contra hall; push Not at hall
        apply hg.1; funext j; exact Bool.eq_true_of_not_eq_false (hall j)
      have hnf : ∃ j : Fin (m - 1), g j = true := by
        by_contra hall; push Not at hall
        apply hg.2; funext j; exact Bool.eq_false_of_not_eq_true (hall j)
      obtain ⟨jt, hjt⟩ := hnf
      obtain ⟨jf, hjf⟩ := hnt
      refine ⟨⟨⟨jt.val, by omega⟩, jt.isLt, by simp [φ, jt.isLt, hjt]⟩,
        ⟨⟨jf.val, by omega⟩, jf.isLt, by simp [φ, jf.isLt, hjf]⟩,
        fun h => by simp [φ]⟩
    · rintro ⟨⟨it, hit1, hit2⟩, ⟨if_, hif1, hif2⟩, hlast⟩
      refine ⟨fun j => f ⟨j.val, by omega⟩, ?_, ?_⟩
      · unfold nonConstBlocks
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrFun h ⟨if_.val, hif1⟩; simp [hif2] at this
        · have := congrFun h ⟨it.val, hit1⟩; simp [hit2] at this
      · funext ⟨i, hi⟩
        dsimp only [φ]
        split_ifs with hlt
        · rfl
        · have hi_eq : i = m - 1 := by omega
          subst hi_eq
          exact (hlast hi).symm
  rw [← himg, Finset.card_image_of_injOn hinj, card_nonConstBlocks (by omega)]

/-- Recursively constructed excluded word from a choice sequence `c : ℕ → (Fin m → Bool)`. -/
def buildExcludedWord (m : ℕ) (hm : 3 ≤ m) (c : ℕ → (Fin m → Bool)) (n : ℕ) : Bool :=
  let k := n / m
  let r := n % m
  if r = m - 1 ∧ IsReservedBlock k then
    let L := (k + 1) * m / 18
    let b0 : ℕ → Bool := fun t => if t < n then buildExcludedWord m hm c t else false
    if colResidue b0 L < 8 ^ (L - 1) then true else false
  else
    c k ⟨r, Nat.mod_lt n (by omega)⟩

private lemma buildExcludedWord_eq_nonForced {m : ℕ} (hm : 3 ≤ m) (c : ℕ → (Fin m → Bool))
    {n : ℕ} (h : ¬ (n % m = m - 1 ∧ IsReservedBlock (n / m))) :
    buildExcludedWord m hm c n = c (n / m) ⟨n % m, Nat.mod_lt n (by omega)⟩ := by
  rw [buildExcludedWord]
  simp [h]

private lemma buildExcludedWord_colResidue_ge {m : ℕ} (hm : 3 ≤ m) (c : ℕ → (Fin m → Bool))
    (j : ℕ) :
    8 ^ (m * 2 ^ j - 1) ≤ colResidue (buildExcludedWord m hm c) (m * 2 ^ j) := by
  set L := m * 2 ^ j with hL_def
  have hL_pos : 1 ≤ L := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    nlinarith
  set n := 18 * L - 1 with hn_def
  set k := n / m with hk_def
  have h18L : 18 * L = (18 * 2 ^ j) * m := by rw [hL_def]; ring
  have hk_eq : k = 18 * 2 ^ j - 1 := by
    rw [hk_def, hn_def, h18L]
    have hpos : 1 ≤ 18 * 2 ^ j := by have := Nat.one_le_pow j 2 (by decide); omega
    have e : 18 * 2 ^ j * m - 1 = m * (18 * 2 ^ j - 1) + (m - 1) := by
      have : 18 * 2 ^ j * m = m * (18 * 2 ^ j - 1) + m := by
        rw [mul_comm m, Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      omega
    rw [e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
  have hr_eq : n % m = m - 1 := by
    rw [hn_def, h18L]
    have hpos : 1 ≤ 18 * 2 ^ j := by have := Nat.one_le_pow j 2 (by decide); omega
    have e : 18 * 2 ^ j * m - 1 = (18 * 2 ^ j - 1) * m + (m - 1) := by
      have : 18 * 2 ^ j * m = (18 * 2 ^ j - 1) * m + m := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
      omega
    rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  have hres : IsReservedBlock k := ⟨j, by rw [hk_eq]; have := Nat.one_le_pow j 2 (by decide); omega⟩
  have hL_calc : (k + 1) * m / 18 = L := by
    rw [hk_eq, Nat.sub_add_cancel (by have := Nat.one_le_pow j 2 (by decide); omega), ← h18L,
      Nat.mul_div_right _ (by decide)]
  let b0 : ℕ → Bool := fun t => if t < n then buildExcludedWord m hm c t else false
  have hval_n : buildExcludedWord m hm c n =
      if colResidue b0 L < 8 ^ (L - 1) then true else false := by
    conv_lhs => rw [buildExcludedWord]
    simp only [← hk_def, hr_eq, hres, and_self, ↓reduceIte, hL_calc]
    rfl
  by_cases hlt : colResidue b0 L < 8 ^ (L - 1)
  · have hbn : buildExcludedWord m hm c n = true := by rw [hval_n, ite_eq_left hlt]
    have hagree : ∀ t < 18 * L - 1, buildExcludedWord m hm c t = b0 t := by
      intro t ht
      dsimp only [b0]
      rw [← hn_def] at ht
      rw [ite_eq_left ht]
    have hb0_last : b0 (18 * L - 1) = false := by
      dsimp only [b0]; rw [← hn_def]; simp
    have hflip := colResidue_flip_last (b₀ := b0) (b₁ := buildExcludedWord m hm c) hL_pos
      hagree hb0_last (by rwa [← hn_def])
    have hsum_lt : colResidue b0 L + 7 * 8 ^ (L - 1) < 8 ^ L := by
      have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have hEq : colResidue (buildExcludedWord m hm c) L = colResidue b0 L + 7 * 8 ^ (L - 1) := by
      have hv := congrArg ZMod.val hflip
      rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (colResidue_lt _ L), Nat.mod_eq_of_lt hsum_lt] at hv
      exact hv
    rw [hEq]
    omega
  · have hbn : buildExcludedWord m hm c n = false := by rw [hval_n, ite_eq_right hlt]
    have hcongr : colResidue (buildExcludedWord m hm c) L = colResidue b0 L := by
      apply colResidue_congr_colCount
      intro r hr
      unfold colCount bitNat
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hle : i * L + r ≤ n := by
        rw [hn_def]
        have h1 : i * L ≤ 17 * L := Nat.mul_le_mul_right L (by omega)
        omega
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · simp only [b0, hlt', ↓reduceIte]
      · rw [heq', hbn]; simp only [b0, lt_irrefl, ↓reduceIte]
    rw [hcongr]
    omega

/-- The explicit excluded binary family `ℱ_m` for block size `m ≥ 3`. -/
def ExcludedBoundedRunFamily (m : ℕ) (hm : 3 ≤ m) : Set (ℕ → Bool) :=
  {b | ∃ c : ℕ → (Fin m → Bool), (∀ k, c k ∈ blockChoices m k) ∧ b = buildExcludedWord m hm c}

/-- Number of reserved blocks below `K` is at most `Nat.log 2 K + 1`. -/
private lemma card_reserved_le_log (K : ℕ) :
    ((Finset.range K).filter IsReservedBlock).card ≤ Nat.log 2 K + 1 := by
  have hsub : (Finset.range K).filter IsReservedBlock ⊆
      (Finset.range (Nat.log 2 K + 1)).image (fun j => 18 * 2 ^ j - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkK, j, hj⟩ := hk
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, by omega⟩
    have h2j : 2 ^ j ≤ K := by omega
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2j
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Bernoulli's inequality in `ℝ`: `1 - n * x ≤ (1 - x) ^ n` for `x ≤ 1`. -/
private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- **Full-dimension (`dim → 1`) bounded-run `9/8` exclusion.**
For every block length `m ≥ 3`:
1. Every word `b ∈ ExcludedBoundedRunFamily m hm` satisfies `R_{m 2^j}(b) ≥ 8^{m 2^j - 1}` for all `j`,
   is nonzero, has bounded runs of length `≤ 2 m - 2` (no `2 m - 1` consecutive equal bits), and
   is excluded from every positive integer `9/8` orbit (hence every `{12, 21}^ℕ` Collatz orbit).
2. For every `K ≥ 1`, the `K * m`-bit prefix count of `ExcludedBoundedRunFamily m hm` is at least
   `(2^m - 2)^{K - r(K)} * (2^{m - 1} - 2)^{r(K)}` with `r(K) ≤ Nat.log 2 K + 1`, so its
   normalized binary log-prefix-count tends to `log₂(2^m - 2) / m`.
3. `log₂(2^m - 2) / m → 1` as `m → ∞`, and explicitly `log₂(2^12 - 2) / 12 > 9999 / 10000`
   (along with `> 981 / 1000` at `m = 5` and `> 998 / 1000` at `m = 8`). -/
theorem full_dimension_bounded_run_nine_eighths_exclusion :
    (∀ (m : ℕ) (hm : 3 ≤ m) (b : ℕ → Bool), b ∈ ExcludedBoundedRunFamily m hm →
      (∀ j : ℕ, 8 ^ (m * 2 ^ j - 1) ≤ colResidue b (m * 2 ^ j)) ∧
      (∃ t, b t = true) ∧
      (∀ n : ℕ, ∃ t < 2 * m - 1, b (n + t) ≠ b n) ∧
      ¬ RealizesNineEighths b) ∧
    (∀ (m : ℕ) (hm : 3 ≤ m) (K : ℕ),
      ∃ S : Finset (Fin (K * m) → Bool),
        (∀ w ∈ S, ∃ b ∈ ExcludedBoundedRunFamily m hm, ∀ i : Fin (K * m), b i.val = w i) ∧
        S.card = ∏ k ∈ Finset.range K, (if IsReservedBlock k then 2 ^ (m - 1) - 2 else 2 ^ m - 2) ∧
        (2 ^ m - 2) ^ (K - (Nat.log 2 K + 1)) * (2 ^ (m - 1) - 2) ^ (Nat.log 2 K + 1) ≤
          S.card * (2 ^ (m - 1) - 2) ^ ((Nat.log 2 K + 1) - ((Finset.range K).filter IsReservedBlock).card)) ∧
    Tendsto (fun m : ℕ => Real.logb 2 ((2 : ℝ) ^ m - 2) / (m : ℝ)) atTop (nhds 1) ∧
    ((981 : ℝ) / 1000 < Real.logb 2 ((2 : ℝ) ^ 5 - 2) / 5 ∧
     (998 : ℝ) / 1000 < Real.logb 2 ((2 : ℝ) ^ 8 - 2) / 8 ∧
     (9999 : ℝ) / 10000 < Real.logb 2 ((2 : ℝ) ^ 12 - 2) / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Every word in ExcludedBoundedRunFamily has R_{m 2^j} ≥ 8^{m 2^j - 1}, bounded runs ≤ 2m - 2, excluded
    intro m hm b hb_mem
    obtain ⟨c, hc, rfl⟩ := hb_mem
    have hR := buildExcludedWord_colResidue_ge hm c
    have hblock_both : ∀ k : ℕ,
        (∃ r < m, buildExcludedWord m hm c (k * m + r) = true) ∧
        (∃ r < m, buildExcludedWord m hm c (k * m + r) = false) := by
      intro k
      have hck := hc k
      by_cases hres : IsReservedBlock k
      · simp only [blockChoices, hres, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hck
        obtain ⟨⟨it, hit1, hit2⟩, ⟨if_, hif1, hif2⟩, _⟩ := hck
        constructor
        · refine ⟨it.val, it.isLt, ?_⟩
          have hdiv : (k * m + it.val) / m = k := by
            rw [mul_comm k m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt it.isLt, add_zero]
          have hmod : (k * m + it.val) % m = it.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt it.isLt]
          rw [buildExcludedWord_eq_nonForced hm c (by omega)]
          simp only [hdiv, hmod]; exact hit2
        · refine ⟨if_.val, if_.isLt, ?_⟩
          have hdiv : (k * m + if_.val) / m = k := by
            rw [mul_comm k m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt if_.isLt, add_zero]
          have hmod : (k * m + if_.val) % m = if_.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt if_.isLt]
          rw [buildExcludedWord_eq_nonForced hm c (by omega)]
          simp only [hdiv, hmod]; exact hif2
      · simp only [blockChoices, hres, ↓reduceIte, nonConstBlocks, Finset.mem_erase,
          Finset.mem_univ, and_true] at hck
        have hnt : ∃ j : Fin m, c k j = false := by
          by_contra hall; push Not at hall
          apply hck.1; funext j; exact Bool.eq_true_of_not_eq_false (hall j)
        have hnf : ∃ j : Fin m, c k j = true := by
          by_contra hall; push Not at hall
          apply hck.2; funext j; exact Bool.eq_false_of_not_eq_true (hall j)
        obtain ⟨jt, hjt⟩ := hnf
        obtain ⟨jf, hjf⟩ := hnt
        constructor
        · refine ⟨jt.val, jt.isLt, ?_⟩
          have hdiv : (k * m + jt.val) / m = k := by
            rw [mul_comm k m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt jt.isLt, add_zero]
          have hmod : (k * m + jt.val) % m = jt.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt jt.isLt]
          rw [buildExcludedWord_eq_nonForced hm c (by simp [hdiv, hres])]
          simp only [hdiv, hmod]; exact hjt
        · refine ⟨jf.val, jf.isLt, ?_⟩
          have hdiv : (k * m + jf.val) / m = k := by
            rw [mul_comm k m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt jf.isLt, add_zero]
          have hmod : (k * m + jf.val) % m = jf.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt jf.isLt]
          rw [buildExcludedWord_eq_nonForced hm c (by simp [hdiv, hres])]
          simp only [hdiv, hmod]; exact hjf
    have hnz : ∃ t, buildExcludedWord m hm c t = true := by
      obtain ⟨r, _, hr⟩ := (hblock_both 0).1
      exact ⟨0 * m + r, hr⟩
    have hruns : ∀ n : ℕ, ∃ t < 2 * m - 1,
        buildExcludedWord m hm c (n + t) ≠ buildExcludedWord m hm c n := by
      intro n
      set q := n / m
      set rem := n % m
      have hn_eq : n = q * m + rem := (Nat.div_add_mod' n m).symm
      have hrem : rem < m := Nat.mod_lt n (by omega)
      let blk := if rem = 0 then q else q + 1
      obtain ⟨⟨rt, hrt1, hrt2⟩, ⟨rf, hrf1, hrf2⟩⟩ := hblock_both blk
      have hlo : n ≤ blk * m := by
        dsimp only [blk]; split_ifs with h0
        · rw [hn_eq, h0, add_zero]
        · rw [hn_eq, Nat.add_mul, one_mul]; omega
      have hhi : blk * m + m - 1 < n + (2 * m - 1) := by
        dsimp only [blk]; split_ifs with h0
        · rw [hn_eq, h0, add_zero]; omega
        · rw [hn_eq, Nat.add_mul, one_mul]; omega
      by_cases hbn : buildExcludedWord m hm c n = true
      · refine ⟨blk * m + rf - n, by omega, ?_⟩
        rw [Nat.add_sub_cancel' (by omega), hrf2, hbn]; decide
      · have hbf : buildExcludedWord m hm c n = false := Bool.eq_false_of_not_eq_true hbn
        refine ⟨blk * m + rt - n, by omega, ?_⟩
        rw [Nat.add_sub_cancel' (by omega), hrt2, hbf]; decide
    have hexcl : ¬ RealizesNineEighths (buildExcludedWord m hm c) := by
      intro hreal
      have ht := (realizesNineEighths_colResidue_bound hreal).2
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 (1 / 8 : ℝ) (by norm_num))
      have hge : L₀ ≤ m * 2 ^ L₀ := by
        have : L₀ < 2 ^ L₀ := Nat.lt_two_pow_self
        nlinarith
      have hlt := hL₀ (m * 2 ^ L₀) hge
      have hRge := hR L₀
      have hpos : 1 ≤ m * 2 ^ L₀ := by
        have := Nat.one_le_pow L₀ 2 (by decide); nlinarith
      have hdiv : (1 / 8 : ℝ) ≤ (colResidue (buildExcludedWord m hm c) (m * 2 ^ L₀) : ℝ) /
          (8 : ℝ) ^ (m * 2 ^ L₀) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : (8 : ℝ) ^ (m * 2 ^ L₀ - 1) ≤
            (colResidue (buildExcludedWord m hm c) (m * 2 ^ L₀) : ℝ) := by exact_mod_cast hRge
        have h2 : (8 : ℝ) ^ (m * 2 ^ L₀) = 8 * (8 : ℝ) ^ (m * 2 ^ L₀ - 1) := by
          rw [← pow_succ']; congr 1; omega
        linarith
      linarith
    exact ⟨hR, hnz, hruns, hexcl⟩
  · -- Part 2: Exact prefix count of ExcludedBoundedRunFamily m hm
    intro m hm K
    have hex_default : ∀ k, (blockChoices m k).Nonempty := fun k => by
      by_cases hres : IsReservedBlock k
      · rw [← Finset.card_pos, card_blockChoices_reserved hm hres]
        have : 4 ≤ 2 ^ (m - 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · rw [← Finset.card_pos, card_blockChoices_nonReserved (by omega) hres]
        have : 8 ≤ 2 ^ m := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega
    choose cdef hcdef using hex_default
    let dom : Finset (∀ k : Fin K, Fin m → Bool) :=
      Fintype.piFinset fun k : Fin K => blockChoices m k.val
    let extChoice : (∀ k : Fin K, Fin m → Bool) → (ℕ → (Fin m → Bool)) :=
      fun f k => if hk : k < K then f ⟨k, hk⟩ else cdef k
    let prefMap : (∀ k : Fin K, Fin m → Bool) → (Fin (K * m) → Bool) :=
      fun f i => buildExcludedWord m hm (extChoice f) i.val
    have hinj : Set.InjOn prefMap (dom : Set (∀ k : Fin K, Fin m → Bool)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      have hf₁' : ∀ k : Fin K, f₁ k ∈ blockChoices m k.val := Fintype.mem_piFinset.mp hf₁
      have hf₂' : ∀ k : Fin K, f₂ k ∈ blockChoices m k.val := Fintype.mem_piFinset.mp hf₂
      funext k r
      have hidx : k.val * m + r.val < K * m := by
        have hk := k.isLt; have hr := r.isLt
        calc k.val * m + r.val < k.val * m + m := by omega
          _ = (k.val + 1) * m := by ring
          _ ≤ K * m := Nat.mul_le_mul_right m hk
      by_cases hforced : r.val = m - 1 ∧ IsReservedBlock k.val
      · have h1 := hf₁' k
        have h2 := hf₂' k
        simp only [blockChoices, hforced.2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        have hr_eq : r = ⟨m - 1, by omega⟩ := Fin.ext hforced.1
        rw [hr_eq, h1.2.2 (by omega), h2.2.2 (by omega)]
      · have hdiv : (k.val * m + r.val) / m = k.val := by
          rw [mul_comm k.val m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, add_zero]
        have hmod : (k.val * m + r.val) % m = r.val := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have heq_at := congrFun heq ⟨k.val * m + r.val, hidx⟩
        dsimp only [prefMap] at heq_at
        rw [buildExcludedWord_eq_nonForced hm (extChoice f₁) (by rw [hdiv, hmod]; exact hforced),
          buildExcludedWord_eq_nonForced hm (extChoice f₂) (by rw [hdiv, hmod]; exact hforced)] at heq_at
        simp only [hdiv, hmod, extChoice, k.isLt, ↓reduceDIte] at heq_at
        exact heq_at
    refine ⟨dom.image prefMap, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨buildExcludedWord m hm (extChoice f), ⟨extChoice f, ?_, rfl⟩, fun _ => rfl⟩
      intro k
      dsimp only [extChoice]
      split_ifs with hk
      · exact Fintype.mem_piFinset.mp hf ⟨k, hk⟩
      · exact hcdef k
    · rw [Finset.card_image_of_injOn hinj]
      dsimp only [dom]
      rw [Fintype.card_piFinset, Fin.prod_univ_eq_prod_range (fun k => (blockChoices m k).card) K]
      refine Finset.prod_congr rfl fun k _ => ?_
      split_ifs with hres
      · exact card_blockChoices_reserved hm hres
      · exact card_blockChoices_nonReserved (by omega) hres
    · set rK := ((Finset.range K).filter IsReservedBlock).card
      set Llog := Nat.log 2 K + 1
      have hrK_le : rK ≤ Llog := card_reserved_le_log K
      have hrK_le_K : rK ≤ K := by
        calc rK ≤ (Finset.range K).card := Finset.card_filter_le _ _
          _ = K := Finset.card_range K
      have hcard_eq : (dom.image prefMap).card =
          (2 ^ (m - 1) - 2) ^ rK * (2 ^ m - 2) ^ (K - rK) := by
        rw [Finset.card_image_of_injOn hinj]
        dsimp only [dom]
        rw [Fintype.card_piFinset, Fin.prod_univ_eq_prod_range (fun k => (blockChoices m k).card) K]
        have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.range K) IsReservedBlock
          (fun k => (blockChoices m k).card)).symm
        rw [hsplit]
        have hp1 : ∏ k ∈ (Finset.range K).filter IsReservedBlock, (blockChoices m k).card =
            (2 ^ (m - 1) - 2) ^ rK := by
          calc ∏ k ∈ (Finset.range K).filter IsReservedBlock, (blockChoices m k).card
              = ∏ _k ∈ (Finset.range K).filter IsReservedBlock, (2 ^ (m - 1) - 2) :=
                Finset.prod_congr rfl fun k hk =>
                  card_blockChoices_reserved hm (Finset.mem_filter.mp hk).2
            _ = (2 ^ (m - 1) - 2) ^ rK := by rw [Finset.prod_const]
        have hnot_card : ((Finset.range K).filter (fun k => ¬ IsReservedBlock k)).card = K - rK := by
          have hdisj : Disjoint ((Finset.range K).filter IsReservedBlock)
              ((Finset.range K).filter (fun k => ¬ IsReservedBlock k)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion : (Finset.range K).filter IsReservedBlock ∪
              (Finset.range K).filter (fun k => ¬ IsReservedBlock k) = Finset.range K :=
            Finset.filter_union_filter_not_eq IsReservedBlock (Finset.range K)
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_range] at hsum
          omega
        have hp2 : ∏ k ∈ (Finset.range K).filter (fun k => ¬ IsReservedBlock k),
            (blockChoices m k).card = (2 ^ m - 2) ^ (K - rK) := by
          calc ∏ k ∈ (Finset.range K).filter (fun k => ¬ IsReservedBlock k),
                (blockChoices m k).card
              = ∏ _k ∈ (Finset.range K).filter (fun k => ¬ IsReservedBlock k), (2 ^ m - 2) :=
                Finset.prod_congr rfl fun k hk =>
                  card_blockChoices_nonReserved (by omega) (Finset.mem_filter.mp hk).2
            _ = (2 ^ m - 2) ^ (K - rK) := by rw [Finset.prod_const, hnot_card]
        rw [hp1, hp2]
      rw [hcard_eq]
      have hpow_le : (2 ^ m - 2) ^ (K - Llog) ≤ (2 ^ m - 2) ^ (K - rK) :=
        Nat.pow_le_pow_right (by
          have : 8 ≤ 2 ^ m := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hm); omega)
          (by omega)
      calc (2 ^ m - 2) ^ (K - Llog) * (2 ^ (m - 1) - 2) ^ Llog
          = (2 ^ (m - 1) - 2) ^ rK * (2 ^ m - 2) ^ (K - Llog) *
              (2 ^ (m - 1) - 2) ^ (Llog - rK) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hrK_le, mul_comm]
        _ ≤ (2 ^ (m - 1) - 2) ^ rK * (2 ^ m - 2) ^ (K - rK) *
              (2 ^ (m - 1) - 2) ^ (Llog - rK) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
  · -- Part 3: log₂(2^m - 2) / m → 1 as m → ∞
    have hlo : ∀ᶠ m : ℕ in atTop, ((m : ℝ) - 1) / (m : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ m - 2) / (m : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      apply div_le_div_of_nonneg_right _ hmR.le
      have h1 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m - 2 := by
        have h2 : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hlog : Real.logb 2 ((2 : ℝ) ^ (m - 1)) ≤ Real.logb 2 ((2 : ℝ) ^ m - 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hlog
      exact hlog
    have hhi : ∀ᶠ m : ℕ in atTop, Real.logb 2 ((2 : ℝ) ^ m - 2) / (m : ℝ) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 2] with m hm
      have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_one hmR]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m - 2 := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        linarith
      have hlog : Real.logb 2 ((2 : ℝ) ^ m - 2) ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
        Real.logb_le_logb_of_le (by norm_num) hpos (by linarith)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      exact hlog
    have ht_lo : Tendsto (fun m : ℕ => ((m : ℝ) - 1) / (m : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / (m : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo tendsto_const_nhds hlo hhi
  · -- Part 4: Explicit dimension bounds at m = 5, 8, 12 (zero huge powers)
    have hlogb_gt : ∀ (m a b : ℕ), 0 < m → 0 < b →
        (2 : ℝ) ^ a < ((2 : ℝ) ^ m - 2) ^ b →
        (a : ℝ) / ((m : ℝ) * (b : ℝ)) < Real.logb 2 ((2 : ℝ) ^ m - 2) / (m : ℝ) := by
      intro m a b hm hb hpow
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      rw [div_lt_div_iff₀ (by positivity) hmR]
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · -- m = 5: 2^981 < 30^200
      have hstep1 : (13 / 25 : ℝ) < (15 / 16 : ℝ) ^ 10 := by norm_num
      have hstep2 : (1 : ℝ) < (13 / 25 : ℝ) ^ 20 * (2 : ℝ) ^ 19 := by norm_num
      have hpow5 : (2 : ℝ) ^ 981 < ((2 : ℝ) ^ 5 - 2) ^ 200 := by
        have h30 : (2 : ℝ) ^ 5 - 2 = (2 : ℝ) ^ 5 * (15 / 16 : ℝ) := by norm_num
        rw [h30, mul_pow, ← pow_mul]
        have h1 : (13 / 25 : ℝ) ^ 20 < (15 / 16 : ℝ) ^ 200 := by
          have := pow_lt_pow_left₀ hstep1 (by norm_num) (by decide : 20 ≠ 0)
          rwa [← pow_mul] at this
        have h2 : (1 : ℝ) < (2 : ℝ) ^ 19 * (15 / 16 : ℝ) ^ 200 := by nlinarith
        calc (2 : ℝ) ^ 981 = (2 : ℝ) ^ 981 * 1 := (mul_one _).symm
          _ < (2 : ℝ) ^ 981 * ((2 : ℝ) ^ 19 * (15 / 16 : ℝ) ^ 200) :=
              mul_lt_mul_of_pos_left h2 (by positivity)
          _ = (2 : ℝ) ^ (981 + 19) * (15 / 16 : ℝ) ^ 200 := by rw [← mul_assoc, ← pow_add]
          _ = (2 : ℝ) ^ (5 * 200) * (15 / 16 : ℝ) ^ 200 := by rw [show 981 + 19 = 5 * 200 by omega]
      have h5 := hlogb_gt 5 981 200 (by norm_num) (by norm_num) hpow5
      linarith
    · -- m = 8: 2^998 < 254^125
      have hb63 : (1 : ℝ) / 2 < (127 / 128 : ℝ) ^ 63 := by
        have h := one_sub_mul_le_pow (x := (1 : ℝ) / 128) (by norm_num) 63
        have heq : (1 : ℝ) - 1 / 128 = 127 / 128 := by norm_num
        rw [heq] at h
        have hlt : (1 : ℝ) / 2 < 1 - (63 : ℕ) * (1 / 128 : ℝ) := by norm_num
        exact lt_of_lt_of_le hlt h
      have hpow8 : (2 : ℝ) ^ 998 < ((2 : ℝ) ^ 8 - 2) ^ 125 := by
        have h254 : (2 : ℝ) ^ 8 - 2 = (2 : ℝ) ^ 8 * (127 / 128 : ℝ) := by norm_num
        rw [h254, mul_pow, ← pow_mul]
        have h1 : (1 / 4 : ℝ) < (127 / 128 : ℝ) ^ 126 := by
          have := pow_lt_pow_left₀ hb63 (by norm_num) (by omega : 2 ≠ 0)
          rw [← pow_mul] at this
          have hq : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
          rwa [hq] at this
        have h2 : (127 / 128 : ℝ) ^ 126 ≤ (127 / 128 : ℝ) ^ 125 := by
          rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 127 / 128) 125]
        have h3 : (1 : ℝ) < (2 : ℝ) ^ 2 * (127 / 128 : ℝ) ^ 125 := by
          have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
          rw [h4]; linarith
        calc (2 : ℝ) ^ 998 = (2 : ℝ) ^ 998 * 1 := (mul_one _).symm
          _ < (2 : ℝ) ^ 998 * ((2 : ℝ) ^ 2 * (127 / 128 : ℝ) ^ 125) :=
              mul_lt_mul_of_pos_left h3 (by positivity)
          _ = (2 : ℝ) ^ (998 + 2) * (127 / 128 : ℝ) ^ 125 := by rw [← mul_assoc, ← pow_add]
          _ = (2 : ℝ) ^ (8 * 125) * (127 / 128 : ℝ) ^ 125 := by rw [show 998 + 2 = 8 * 125 by omega]
      have h8 := hlogb_gt 8 998 125 (by norm_num) (by norm_num) hpow8
      linarith
    · -- m = 12: dim > 9999/10000 via log₂(2^12 - 2) = 12 + log₂(2047/2048) and (2047/2048)^2500 > 1/8
      have hb500 : (3 : ℝ) / 4 < (2047 / 2048 : ℝ) ^ 500 := by
        have h := one_sub_mul_le_pow (x := (1 : ℝ) / 2048) (by norm_num) 500
        have heq : (1 : ℝ) - 1 / 2048 = 2047 / 2048 := by norm_num
        rw [heq] at h
        have hlt : (3 : ℝ) / 4 < 1 - (500 : ℕ) * (1 / 2048 : ℝ) := by norm_num
        exact lt_of_lt_of_le hlt h
      have h1 : (1 / 8 : ℝ) < (2047 / 2048 : ℝ) ^ 2500 := by
        have h5 := pow_lt_pow_left₀ hb500 (by norm_num) (by omega : 5 ≠ 0)
        rw [← pow_mul, show 500 * 5 = 2500 by norm_num] at h5
        have h34 : (1 / 8 : ℝ) < (3 / 4 : ℝ) ^ 5 := by norm_num
        exact lt_trans h34 h5
      have hlog1 : (-3 : ℝ) < 2500 * Real.logb 2 (2047 / 2048 : ℝ) := by
        have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1
        rw [Real.logb_pow] at hlt
        have h8eq : Real.logb 2 (1 / 8 : ℝ) = -3 := by
          rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.logb_inv,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          ring
        rw [h8eq] at hlt
        simpa using hlt
      have h4094 : Real.logb 2 ((2 : ℝ) ^ 12 - 2) = 12 + Real.logb 2 (2047 / 2048 : ℝ) := by
        have heq : (2 : ℝ) ^ 12 - 2 = (2 : ℝ) ^ 12 * (2047 / 2048 : ℝ) := by norm_num
        rw [heq, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h4094]
      linarith

end Pillar1NineEighths

/-! ## Pillar 2 — Signed-Block Averaging, BGK Trivial-Mode, & All-Proper-Conductors Reflection Barriers -/

section Pillar2CycleFourierBarriers

/-- Block-averaged Fourier sum `G(t) = (1 / |U|) ∑_{u ∈ U} F(u * t)` over a finite set `U` of
unit multipliers in `(ZMod D)ˣ`. -/
noncomputable def blockAvgExpSum {ι : Type*} (D : ℕ) [NeZero D] (A : Finset ι)
    (g : ι → ZMod D) (U : Finset (ZMod D)ˣ) (t : ZMod D) : ℂ :=
  ((U.card : ℂ)⁻¹) * ∑ u ∈ U, expSum D A g ((u : ZMod D) * t)

/-- Product-set identity: `blockAvgExpSum D A g U t = (1 / |U|) * expSum D (U ×ˢ A) (u · g a) t`. -/
private lemma blockAvgExpSum_eq_prod {ι : Type*} (D : ℕ) [NeZero D] (A : Finset ι)
    (g : ι → ZMod D) (U : Finset (ZMod D)ˣ) (t : ZMod D) :
    blockAvgExpSum D A g U t =
      ((U.card : ℂ)⁻¹) * expSum D (U ×ˢ A) (fun p => (p.1 : ZMod D) * g p.2) t := by
  unfold blockAvgExpSum expSum
  congr 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

/-- **Second-moment lower bound for signed-block averaging:**
`(1 / D) ∑_t ‖G(t)‖² ≥ |A| / |U|`. -/
theorem blockAvgExpSum_second_moment_ge {ι : Type*} [DecidableEq ι] (D : ℕ) [NeZero D]
    (A : Finset ι) (g : ι → ZMod D) (U : Finset (ZMod D)ˣ) (hU : U.Nonempty) :
    (A.card : ℝ) / (U.card : ℝ) ≤
      (1 / (D : ℝ)) * ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 2 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hsum_eq : ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 2 =
      ((U.card : ℝ) ^ 2)⁻¹ *
        ∑ t : ZMod D, ‖expSum D (U ×ˢ A) (fun p => (p.1 : ZMod D) * g p.2) t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [blockAvgExpSum_eq_prod, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hsum_eq, expSum_second_moment]
  have hdiag : (U.card : ℝ) * (A.card : ℝ) ≤
      ((((U ×ˢ A) ×ˢ (U ×ˢ A)).filter (fun x =>
        (x.1.1 : ZMod D) * g x.1.2 = (x.2.1 : ZMod D) * g x.2.2)).card : ℝ) := by
    have hnat : (U ×ˢ A).card ≤
        (((U ×ˢ A) ×ˢ (U ×ˢ A)).filter (fun x =>
          (x.1.1 : ZMod D) * g x.1.2 = (x.2.1 : ZMod D) * g x.2.2)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p, p))
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩
      · intro p _ q _ h; exact (Prod.mk.inj h).1
    rw [Finset.card_product] at hnat
    exact_mod_cast hnat
  have hstep : (A.card : ℝ) / (U.card : ℝ) =
      (1 / (D : ℝ)) * (((U.card : ℝ) ^ 2)⁻¹ * ((D : ℝ) * ((U.card : ℝ) * (A.card : ℝ)))) := by
    field_simp [hDpos.ne', hUpos.ne']
  rw [hstep]
  gcongr

/-- Elementary fourth-power convexity (Cauchy–Schwarz twice):
`(∑_{u ∈ U} f u)⁴ ≤ |U|³ * ∑_{u ∈ U} (f u)⁴` for `f ≥ 0`. -/
private lemma sum_pow_four_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h1 : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
    simpa [Finset.sum_const, nsmul_eq_mul] using hc
  have h2 : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => f i ^ 2)
    have hpow : ∑ i ∈ s, (f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hpow] at hc
    simpa [Finset.sum_const, nsmul_eq_mul] using hc
  have hS1 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  calc (∑ i ∈ s, f i) ^ 4 = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by ring

/-- **Fourth-moment upper bound for signed-block averaging:**
`(1 / D) ∑_t ‖G(t)‖⁴ ≤ E_D(A)`. -/
theorem blockAvgExpSum_fourth_moment_le {ι : Type*} [DecidableEq ι] (D : ℕ) [NeZero D]
    (A : Finset ι) (g : ι → ZMod D) (U : Finset (ZMod D)ˣ) (hU : U.Nonempty) :
    (1 / (D : ℝ)) * ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4 ≤
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ) := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hpt : ∀ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4 ≤
      (U.card : ℝ)⁻¹ * ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 := by
    intro t
    unfold blockAvgExpSum
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    have htri : ‖∑ u ∈ U, expSum D A g ((u : ZMod D) * t)‖ ≤
        ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ := norm_sum_le _ _
    have h4 : ‖∑ u ∈ U, expSum D A g ((u : ZMod D) * t)‖ ^ 4 ≤
        (U.card : ℝ) ^ 3 * ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans
        (sum_pow_four_le U (fun u => ‖expSum D A g ((u : ZMod D) * t)‖) fun _ _ => norm_nonneg _)
    calc ((U.card : ℝ) ^ 4)⁻¹ * ‖∑ u ∈ U, expSum D A g ((u : ZMod D) * t)‖ ^ 4
        ≤ ((U.card : ℝ) ^ 4)⁻¹ * ((U.card : ℝ) ^ 3 * ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (U.card : ℝ)⁻¹ * ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 := by
          field_simp [hUpos.ne']
  have h4F : ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 =
      (D : ℝ) * ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ) := by
    rw [← expSum_second_moment D (A ×ˢ A) (fun x => g x.1 + g x.2)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsq : expSum D (A ×ˢ A) (fun x => g x.1 + g x.2) t = expSum D A g t ^ 2 := by
      unfold expSum
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, AddChar.map_add_eq_mul]
    rw [hsq, norm_pow]; ring
  have hinv_u : ∀ u : (ZMod D)ˣ, ∑ t : ZMod D, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 =
      ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 := by
    intro u
    exact Equiv.sum_comp (Units.mulLeft u) (fun t => ‖expSum D A g t‖ ^ 4)
  have hsum : ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4 ≤
      ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 := by
    calc ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4
        ≤ ∑ t : ZMod D, (U.card : ℝ)⁻¹ * ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 :=
          Finset.sum_le_sum fun t _ => hpt t
      _ = (U.card : ℝ)⁻¹ * ∑ t : ZMod D, ∑ u ∈ U, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 := by
          rw [Finset.mul_sum]
      _ = (U.card : ℝ)⁻¹ * ∑ u ∈ U, ∑ t : ZMod D, ‖expSum D A g ((u : ZMod D) * t)‖ ^ 4 := by
          rw [Finset.sum_comm]
      _ = (U.card : ℝ)⁻¹ * ∑ _u ∈ U, ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 := by
          apply congrArg ((U.card : ℝ)⁻¹ * ·)
          exact Finset.sum_congr rfl fun u _ => hinv_u u
      _ = ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hUpos.ne', one_mul]
  calc (1 / (D : ℝ)) * ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4
      ≤ (1 / (D : ℝ)) * ∑ t : ZMod D, ‖expSum D A g t‖ ^ 4 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ) := by
        rw [h4F]; field_simp [hDpos.ne']

/-- **Block-averaged `L¹–L²–L⁴` interpolation lower bound:**
`(|A| / |U|)³ ≤ ‖G‖₁² · E_D(A)`, and when `E_D(A) > 0`, `‖G‖₁ ≥ (|A| / |U|)^{3/2} / √E_D(A)`. -/
theorem blockAvgExpSum_l1_lower {ι : Type*} [DecidableEq ι] (D : ℕ) [NeZero D]
    (A : Finset ι) (g : ι → ZMod D) (U : Finset (ZMod D)ˣ) (hU : U.Nonempty) :
    let G1 : ℝ := (1 / (D : ℝ)) * ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖
    let ED : ℝ := ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ)
    ((A.card : ℝ) / (U.card : ℝ)) ^ 3 ≤ G1 ^ 2 * ED ∧
    (0 < ED → ((A.card : ℝ) / (U.card : ℝ)) ^ ((3 : ℝ) / 2) / Real.sqrt ED ≤ G1) := by
  dsimp only
  set G1 : ℝ := (1 / (D : ℝ)) * ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ with hG1
  set ED : ℝ := ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun x => g x.1.1 + g x.1.2 = g x.2.1 + g x.2.2)).card : ℝ) with hED
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hG1_nn : 0 ≤ G1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h2 := blockAvgExpSum_second_moment_ge D A g U hU
  have h4 := blockAvgExpSum_fourth_moment_le D A g U hU
  have hint := l1_l2_l4_interpolation Finset.univ (fun t : ZMod D => ‖blockAvgExpSum D A g U t‖)
    (fun _ _ => norm_nonneg _)
  have hmain : ((A.card : ℝ) / (U.card : ℝ)) ^ 3 ≤ G1 ^ 2 * ED := by
    have hD3 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
    have hpow2 : (D : ℝ) * ((A.card : ℝ) / (U.card : ℝ)) ≤
        ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 hDpos.le
      rwa [← mul_assoc, mul_one_div_cancel hDpos.ne', one_mul] at this
    have hpow4 : ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4 ≤ (D : ℝ) * ED := by
      have := mul_le_mul_of_nonneg_left h4 hDpos.le
      rwa [← mul_assoc, mul_one_div_cancel hDpos.ne', one_mul] at this
    have hD3_le : (D : ℝ) ^ 3 * ((A.card : ℝ) / (U.card : ℝ)) ^ 3 ≤
        (D : ℝ) ^ 3 * (G1 ^ 2 * ED) := by
      calc (D : ℝ) ^ 3 * ((A.card : ℝ) / (U.card : ℝ)) ^ 3
          = ((D : ℝ) * ((A.card : ℝ) / (U.card : ℝ))) ^ 3 := by ring
        _ ≤ (∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hpow2 3
        _ ≤ (∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖) ^ 2 *
              ∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖ ^ 4 := hint
        _ ≤ (∑ t : ZMod D, ‖blockAvgExpSum D A g U t‖) ^ 2 * ((D : ℝ) * ED) :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = (D : ℝ) ^ 3 * (G1 ^ 2 * ED) := by rw [hG1]; field_simp [hDpos.ne']
    exact le_of_mul_le_mul_left hD3_le hD3
  refine ⟨hmain, fun hEDpos => ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hEDpos)]
  have hsq : (((A.card : ℝ) / (U.card : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (G1 * Real.sqrt ED) ^ 2 := by
    have h32 : (((A.card : ℝ) / (U.card : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 =
        ((A.card : ℝ) / (U.card : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast (((A.card : ℝ) / (U.card : ℝ)) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h32, mul_pow, Real.sq_sqrt hEDpos.le]
    exact hmain
  have hnn_l : 0 ≤ ((A.card : ℝ) / (U.card : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  have hnn_r : 0 ≤ G1 * Real.sqrt ED := mul_nonneg hG1_nn (Real.sqrt_nonneg _)
  nlinarith

/-! ### 2.1b Lifting Wave 36B's exponential `2^{S/50}` barrier to signed-block averaging -/

private lemma binom_single_le_one_39b {S K : ℕ} (hKS : K ≤ S) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (S.choose K : ℝ) * (a ^ K * (1 - a) ^ (S - K)) ≤ 1 := by
  have h := add_pow a (1 - a) S
  rw [show a + (1 - a) = 1 by ring, one_pow] at h
  have hnn : ∀ k ∈ Finset.range (S + 1), 0 ≤ a ^ k * (1 - a) ^ (S - k) * (S.choose k : ℝ) := by
    intro k _
    have : 0 ≤ 1 - a := by linarith
    positivity
  have := Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : K < S + 1))
  calc (S.choose K : ℝ) * (a ^ K * (1 - a) ^ (S - K))
      = a ^ K * (1 - a) ^ (S - K) * (S.choose K : ℝ) := by ring
    _ ≤ _ := this
    _ = 1 := h.symm

set_option exponentiation.threshold 700 in
private lemma corridor_ratio_upper_39b {K S : ℕ} (h : 3 ^ K < 2 ^ S) : 1000 * K ≤ 631 * S := by
  by_contra hcon
  push Not at hcon
  have h1a := Nat.pow_lt_pow_left h (n := 100) (by omega)
  have h1 := Nat.pow_lt_pow_left h1a (n := 10) (by omega)
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
  have h2 : (2 : ℕ) ^ (100 * 10) < 3 ^ 631 := by
    have ha : 2 ^ 100 * 1000 < 3 ^ 63 * 1108 := by norm_num
    have hb : 1108 ^ 10 < 3 * 1000 ^ 10 := by norm_num
    have hc : (2 ^ 100 * 1000) ^ 10 < (3 ^ 63 * 1108) ^ 10 := Nat.pow_lt_pow_left ha (by omega)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hc
    have hd : 3 ^ (63 * 10) * 1108 ^ 10 < 3 ^ 631 * 1000 ^ 10 := by
      rw [show (631 : ℕ) = 63 * 10 + 1 by omega, pow_add, pow_one, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hb (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (lt_trans hc hd)
  have h3 : (2 ^ (100 * 10)) ^ S ≤ (3 ^ 631) ^ S := Nat.pow_le_pow_left h2.le S
  rw [← pow_mul, ← pow_mul] at h3
  have h4 : 3 ^ (631 * S) ≤ 3 ^ (K * (100 * 10)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (100 * 10 * S) = 2 ^ (S * (100 * 10)) := by congr 1; ring
  rw [h5] at h3
  exact lt_irrefl _ (lt_of_le_of_lt h4 (lt_of_lt_of_le h1 h3))

private lemma corridor_ratio_lower_39b {K S : ℕ} (h : 2 ^ S < 2 * 3 ^ K) : 63 * S ≤ 100 * K + 63 := by
  by_contra hcon
  push Not at hcon
  have h1 : (2 ^ S) ^ 100 < (2 * 3 ^ K) ^ 100 := Nat.pow_lt_pow_left h (by norm_num)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h1
  have h2 : (3 : ℕ) ^ 63 < 2 ^ 100 := by norm_num
  have h3 : (3 ^ 63) ^ S ≤ (2 ^ 100) ^ S := Nat.pow_le_pow_left h2.le S
  rw [← pow_mul, ← pow_mul] at h3
  have h4 : 3 ^ (K * 100 + 64) ≤ 3 ^ (63 * S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : (2 : ℕ) ^ 100 < 3 ^ 64 := by norm_num
  have h6 : 3 ^ (K * 100 + 64) = 3 ^ (K * 100) * 3 ^ 64 := pow_add _ _ _
  have h7 : 2 ^ (100 * S) = 2 ^ (S * 100) := by rw [mul_comm]
  have h8 : 2 ^ 100 * 3 ^ (K * 100) < 3 ^ (K * 100) * 3 ^ 64 := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_left h5 (by positivity)
  omega

private lemma poly_le_exp_eventually_39b (c : ℕ) :
    ∃ S0 : ℕ, ∀ S : ℕ, S0 ≤ S →
      (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
        ≤ (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt (100 * (14 + 3 * c))
    (r := (17 / 16 : ℝ)) (by norm_num)
  have hε : (0 : ℝ) < (37 / 63) ^ 63 / 64 ^ 100 := by positivity
  obtain ⟨S1, hS1⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 htend).2 _ hε)
  refine ⟨max S1 1, fun S hS => ?_⟩
  have h1 := hS1 S (le_of_max_le_left hS)
  have hSpos : (1 : ℝ) ≤ S := by exact_mod_cast le_of_max_le_right hS
  have hpoly : (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
      ≤ 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := by
    have h2 : ((S : ℝ) + 1) ^ 4 ≤ (2 * S) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h3 : 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4
        ≤ 64 * (S : ℝ) ^ (14 + 3 * c) := by
      calc 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4
          ≤ 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * (2 * S) ^ 4 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 64 * (S : ℝ) ^ (14 + 3 * c) := by rw [pow_add]; ring
    calc (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
        ≤ (64 * (S : ℝ) ^ (14 + 3 * c)) ^ 100 := pow_le_pow_left₀ (by positivity) h3 100
      _ = 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := by
          rw [mul_pow, ← pow_mul, mul_comm (14 + 3 * c) 100]
  have h4 : (S : ℝ) ^ (100 * (14 + 3 * c)) < (37 / 63) ^ 63 / 64 ^ 100 * (17 / 16) ^ S := by
    rwa [div_lt_iff₀ (by positivity)] at h1
  calc (4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4) ^ 100
      ≤ 64 ^ 100 * (S : ℝ) ^ (100 * (14 + 3 * c)) := hpoly
    _ ≤ 64 ^ 100 * ((37 / 63) ^ 63 / 64 ^ 100 * (17 / 16) ^ S) :=
        mul_le_mul_of_nonneg_left h4.le (by positivity)
    _ = (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by field_simp

private lemma corridor_entropy_numeric_39b :
    (17 : ℝ) * ((1 + (131 / 500 : ℝ) ^ 4) / 2) ^ 100 ≤ (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37 := by
  have h1 : (1 + (131 / 500 : ℝ) ^ 4) / 2 ≤ 201 / 400 := by norm_num
  have h2 : (201 / 400 : ℝ) ^ 10 ≤ 103 / 100000 := by norm_num
  have h3 : (117 / 100000 : ℝ) ≤ (63 / 100 : ℝ) ^ 6 * (37 / 100 : ℝ) ^ 4 := by norm_num
  have h4 : (57 / 10000 : ℝ) ≤ (63 / 100 : ℝ) ^ 9 * (37 / 100 : ℝ) := by norm_num
  have h5 : (17 : ℝ) * (103 / 100000 : ℝ) ^ 10 ≤ (117 / 100000 : ℝ) ^ 9 * (57 / 10000 : ℝ) := by
    norm_num
  have hlhs : ((1 + (131 / 500 : ℝ) ^ 4) / 2) ^ 100 ≤ (103 / 100000 : ℝ) ^ 10 := by
    rw [show (100 : ℕ) = 10 * 10 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) h1 10).trans h2) 10
  have hrhs : (117 / 100000 : ℝ) ^ 9 * (57 / 10000 : ℝ) ≤ (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37 := by
    calc (117 / 100000 : ℝ) ^ 9 * (57 / 10000 : ℝ)
        ≤ ((63 / 100 : ℝ) ^ 6 * (37 / 100 : ℝ) ^ 4) ^ 9 * ((63 / 100 : ℝ) ^ 9 * (37 / 100 : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h3 9) h4 (by positivity) (by positivity)
      _ = (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37 := by ring
  exact (mul_le_mul_of_nonneg_left hlhs (by norm_num)).trans (h5.trans hrhs)

/-- **Signed-block averaging exponential barrier.**
Lifts Wave 36B's `2^{S/50}` absolute-Fourier barrier to arbitrary signed block averages over
`h = |U|` unit multipliers:
`‖G‖₁ ≥ 2^{S/50} · h^{-3/2}` (equivalently `2^S ≤ ‖G‖₁^{50} · h^{75}`), permanently ruling out
subexponential-size signed-block averaging followed by triangle-inequality inversion. -/
theorem signed_block_averaging_exponential_barrier (c : ℕ) :
    ∃ S0 : ℕ, ∀ K S : ℕ, 2 ≤ K → 3 ^ K < 2 ^ S → 2 ^ S < 2 * 3 ^ K → S0 ≤ S →
      ∀ (D : ℕ) [NeZero D], D = 2 ^ S - 3 ^ K →
      ∀ A : Finset (List ℕ),
        (∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S ∧ IsRaney a) →
        S.choose K ≤ S ^ c * A.card →
      ∀ U : Finset (ZMod D)ˣ, U.Nonempty →
        let G1 : ℝ := (1 / (D : ℝ)) *
          ∑ t : ZMod D, ‖blockAvgExpSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) U t‖
        (2 : ℝ) ^ S ≤ G1 ^ 50 * (U.card : ℝ) ^ 75 ∧
        (2 : ℝ) ^ ((S : ℝ) / 50) * (U.card : ℝ) ^ (-(3 : ℝ) / 2) ≤ G1 := by
  obtain ⟨S0, hS0⟩ := poly_le_exp_eventually_39b c
  refine ⟨S0, ?_⟩
  intro K S hK h1 h2 hS D _ hD A hA hN U hU
  dsimp only
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hKS : K < S := by
    have h : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (h.trans h1)
  have hS4 : 4 ≤ S := by
    have h9 : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have h8 : 2 ^ 3 < 2 ^ S := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h8
    omega
  have hSR : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hKR : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKSR : (K : ℝ) < S := by exact_mod_cast hKS
  set p : ℝ := (K : ℝ) / S with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hSR]; exact hKSR.le
  set G1 : ℝ := (1 / (D : ℝ)) *
    ∑ t : ZMod D, ‖blockAvgExpSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) U t‖ with hG1
  have hG10 : 0 ≤ G1 := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set M : ℝ := G1 * Real.sqrt ((U.card : ℝ) ^ 3) with hM
  have hM0 : 0 ≤ M := mul_nonneg hG10 (Real.sqrt_nonneg _)
  have hMsq : M ^ 2 = G1 ^ 2 * (U.card : ℝ) ^ 3 := by
    rw [hM, mul_pow, Real.sq_sqrt (by positivity)]
  -- Explicit barrier for M = G1 * |U|^{3/2}
  have hbar : (A.card : ℝ) ^ 3 * (p ^ K * (1 - p) ^ (S - K)) ^ 4 ≤
      M ^ 2 * (4 * (K : ℝ) ^ 10 * carryTau p ^ S) := by
    have hS1 : 1 ≤ S := by omega
    have hfilt : ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
          ((cycQ 3 x.1.1 : ℤ) : ZMod D) + ((cycQ 3 x.1.2 : ℤ) : ZMod D)
            = ((cycQ 3 x.2.1 : ℤ) : ZMod D) + ((cycQ 3 x.2.2 : ℤ) : ZMod D))
        = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
          (D : ℤ) ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2) := by
      apply Finset.filter_congr
      intro x _
      rw [← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      constructor <;> intro h <;> linear_combination h
    have hQ : ∀ a ∈ A, 0 < cycQ 3 a ∧ cycQ 3 a < 2 * (K : ℤ) * 3 ^ (K - 1) := by
      intro a ha
      obtain ⟨hpos, hlen, hsum, hR⟩ := hA a ha
      have hne : a ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      refine ⟨cycQ_pos (by norm_num) hne, ?_⟩
      have := valid_raney_upper_bound a hne hR (by rw [hsum, hlen]; exact h2)
      rwa [hlen] at this
    have hΛ : 2 * (2 * (K : ℤ) * 3 ^ (K - 1)) ≤ ((2 * K ^ 10 : ℕ) : ℤ) * (D : ℤ) := by
      have hlow := corridor_denominator_lower hK h1
      rw [← hD] at hlow
      have e : 3 ^ K = 3 * 3 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have hnat : 2 * (2 * K * 3 ^ (K - 1)) ≤ 2 * K ^ 10 * D := by
        calc 2 * (2 * K * 3 ^ (K - 1)) ≤ 2 * K * (3 * 3 ^ (K - 1)) := by
              nlinarith [Nat.zero_le (K * 3 ^ (K - 1))]
          _ = 2 * K * 3 ^ K := by rw [e]
          _ ≤ 2 * K * (K ^ 9 * D) := Nat.mul_le_mul_left _ hlow
          _ = 2 * K ^ 10 * D := by ring
      exact_mod_cast hnat
    have henergy := additive_energy_bound p hp0 hp1 K S hS1 A
      (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1, (hA a ha).2.2.1⟩) (D : ℤ) _
      (by exact_mod_cast hDpos) (2 * K ^ 10) hQ hΛ
    have hl1 := (blockAvgExpSum_l1_lower D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) U hU).1
    rw [hfilt] at hl1
    set ED : ℝ := ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun x =>
      (D : ℤ) ∣ cycQ 3 x.1.1 + cycQ 3 x.1.2 - cycQ 3 x.2.1 - cycQ 3 x.2.2)).card : ℝ)
    have hA3 : (A.card : ℝ) ^ 3 ≤ M ^ 2 * ED := by
      rw [hMsq]
      rw [div_pow, div_le_iff₀ (by positivity)] at hl1
      linarith
    calc (A.card : ℝ) ^ 3 * (p ^ K * (1 - p) ^ (S - K)) ^ 4
        ≤ (M ^ 2 * ED) * (p ^ K * (1 - p) ^ (S - K)) ^ 4 :=
          mul_le_mul_of_nonneg_right hA3 (by positivity)
      _ = M ^ 2 * (ED * (p ^ K * (1 - p) ^ (S - K)) ^ 4) := by ring
      _ ≤ M ^ 2 * (4 * (K : ℝ) ^ 10 * carryTau p ^ S) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans henergy (le_of_eq ?_)
          push_cast; ring
  -- Now replicate Wave 36B's exact entropy derivation for M
  set Wp : ℝ := p ^ K * (1 - p) ^ (S - K) with hWp
  have hWp0 : 0 ≤ Wp := by
    rw [hWp]
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hWpeq : Wp * (S : ℝ) ^ S = (K : ℝ) ^ K * ((S - K : ℕ) : ℝ) ^ (S - K) := by
    have e1 : 1 - p = ((S - K : ℕ) : ℝ) / S := by rw [hp, Nat.cast_sub hKS.le]; field_simp
    rw [hWp, e1, hp, div_pow, div_pow]
    have e2 : (S : ℝ) ^ S = (S : ℝ) ^ K * (S : ℝ) ^ (S - K) := by rw [← pow_add]; congr 1; omega
    rw [e2]; field_simp
  have hC0 : (0 : ℝ) < (S.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hKS.le
  have hmode : 1 ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := by
    have hm := binomial_mode_bound hKS.le
    have hmR : (S : ℝ) ^ S ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * (K : ℝ) ^ K
        * ((S - K : ℕ) : ℝ) ^ (S - K)) := by exact_mod_cast hm
    have hSS : (0 : ℝ) < (S : ℝ) ^ S := by positivity
    have : (1 : ℝ) * (S : ℝ) ^ S ≤ (((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp)) * (S : ℝ) ^ S := by
      calc (1 : ℝ) * (S : ℝ) ^ S = (S : ℝ) ^ S := one_mul _
        _ ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * (K : ℝ) ^ K
            * ((S - K : ℕ) : ℝ) ^ (S - K)) := hmR
        _ = (((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp)) * (S : ℝ) ^ S := by
            rw [mul_assoc (S.choose K : ℝ), ← hWpeq]; ring
    exact le_of_mul_le_mul_right this hSS
  set Wa : ℝ := (63 / 100 : ℝ) ^ K * (1 - 63 / 100 : ℝ) ^ (S - K) with hWa
  have hWa0 : 0 ≤ Wa := by rw [hWa]; positivity
  have hWaWp : Wa ≤ ((S : ℝ) + 1) * Wp := by
    have hsingle := binom_single_le_one_39b hKS.le (a := (63 / 100 : ℝ)) (by norm_num) (by norm_num)
    have : (S.choose K : ℝ) * Wa ≤ (S.choose K : ℝ) * (((S : ℝ) + 1) * Wp) := by
      calc (S.choose K : ℝ) * Wa ≤ 1 := hsingle
        _ ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := hmode
        _ = (S.choose K : ℝ) * (((S : ℝ) + 1) * Wp) := by ring
    exact le_of_mul_le_mul_left this hC0
  have hNR : (S.choose K : ℝ) ≤ (S : ℝ) ^ c * (A.card : ℝ) := by exact_mod_cast hN
  set Y : ℝ := ((S : ℝ) + 1) * (S : ℝ) ^ c with hY
  have hYX3 : 1 ≤ (Y * ((A.card : ℝ) * Wp)) ^ 3 := one_le_pow₀ <| by
    calc (1 : ℝ) ≤ ((S : ℝ) + 1) * ((S.choose K : ℝ) * Wp) := hmode
      _ ≤ ((S : ℝ) + 1) * (((S : ℝ) ^ c * (A.card : ℝ)) * Wp) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNR hWp0) (by positivity)
      _ = Y * ((A.card : ℝ) * Wp) := by rw [hY]; ring
  have hupper := corridor_ratio_upper_39b h1
  have hlower := corridor_ratio_lower_39b h2
  have hp_hi : p ≤ 631 / 1000 := by
    rw [hp, div_le_iff₀ hSR]
    have : (1000 : ℝ) * K ≤ 631 * S := by exact_mod_cast hupper
    linarith
  have hp_lo : 369 / 1000 ≤ p := by
    rw [hp, le_div_iff₀ hSR]
    have h63 : (63 : ℝ) * S ≤ 100 * K + 63 := by exact_mod_cast hlower
    have hS4R : (4 : ℝ) ≤ S := by exact_mod_cast hS4
    linarith
  set τ2 : ℝ := (1 + (131 / 500 : ℝ) ^ 4) / 2 with hτ2
  have hτ : carryTau p ≤ τ2 := by
    unfold carryTau
    have habs : |1 - 2 * p| ≤ 131 / 500 := by rw [abs_le]; constructor <;> linarith
    have h4 : (1 - 2 * p) ^ 4 ≤ (131 / 500 : ℝ) ^ 4 := by
      have : (1 - 2 * p) ^ 4 = |1 - 2 * p| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    rw [hτ2]; linarith
  have hτp0 : 0 ≤ carryTau p := by unfold carryTau; positivity
  have hτS : carryTau p ^ S ≤ τ2 ^ S := pow_le_pow_left₀ hτp0 hτ S
  set P1 : ℝ := 4 * (S : ℝ) ^ 10 * (S : ℝ) ^ (3 * c) * ((S : ℝ) + 1) ^ 4 with hP1
  have hKle : (K : ℝ) ^ 10 ≤ (S : ℝ) ^ 10 := pow_le_pow_left₀ hKR.le hKSR.le 10
  have hmain : Wa ≤ P1 * τ2 ^ S * M ^ 2 := by
    calc Wa ≤ ((S : ℝ) + 1) * Wp := hWaWp
      _ ≤ ((S : ℝ) + 1) * (Wp * (Y * ((A.card : ℝ) * Wp)) ^ 3) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hWp0 hYX3) (by positivity)
      _ = ((S : ℝ) + 1) * Y ^ 3 * ((A.card : ℝ) ^ 3 * Wp ^ 4) := by ring
      _ ≤ ((S : ℝ) + 1) * Y ^ 3 * (M ^ 2 * (4 * (K : ℝ) ^ 10 * carryTau p ^ S)) :=
          mul_le_mul_of_nonneg_left hbar (by positivity)
      _ ≤ ((S : ℝ) + 1) * Y ^ 3 * (M ^ 2 * (4 * (S : ℝ) ^ 10 * τ2 ^ S)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKle (by norm_num)) hτS
            (pow_nonneg hτp0 S) (by positivity)
      _ = P1 * τ2 ^ S * M ^ 2 := by rw [hP1, hY, mul_pow, ← pow_mul, mul_comm c 3]; ring
  have hWa100 : (17 * τ2 ^ 100) ^ S * (37 / 63 : ℝ) ^ 63 ≤ Wa ^ 100 := by
    have hnum : (17 * τ2 ^ 100) ^ S ≤ ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S :=
      pow_le_pow_left₀ (by positivity) corridor_entropy_numeric_39b S
    have hWaeq : Wa ^ 100 = (63 / 37 : ℝ) ^ (K * 100) * (37 / 100 : ℝ) ^ (S * 100) := by
      rw [hWa, show (1 - 63 / 100 : ℝ) = 37 / 100 by norm_num,
        show (63 / 100 : ℝ) = 63 / 37 * (37 / 100) by norm_num, mul_pow, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
        show K * 100 + (S - K) * 100 = S * 100 by omega]
    have hrhs : ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S
        = (63 / 37 : ℝ) ^ (63 * S) * (37 / 100 : ℝ) ^ (S * 100) := by
      have e : (63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37
          = (63 / 37 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 100 := by
        rw [show (63 / 100 : ℝ) = 63 / 37 * (37 / 100) by norm_num, mul_pow, mul_assoc, ← pow_add]
      rw [e, mul_pow, ← pow_mul, ← pow_mul, mul_comm 100 S]
    have hρ : (63 / 37 : ℝ) ^ (63 * S) ≤ (63 / 37 : ℝ) ^ (K * 100 + 63) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hc0 : (37 / 63 : ℝ) ^ 63 * (63 / 37 : ℝ) ^ 63 = 1 := by rw [← mul_pow]; norm_num
    calc (17 * τ2 ^ 100) ^ S * (37 / 63 : ℝ) ^ 63
        ≤ ((63 / 100 : ℝ) ^ 63 * (37 / 100 : ℝ) ^ 37) ^ S * (37 / 63 : ℝ) ^ 63 :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (63 / 37 : ℝ) ^ (63 * S) * (37 / 100 : ℝ) ^ (S * 100) * (37 / 63 : ℝ) ^ 63 := by
          rw [hrhs]
      _ ≤ (63 / 37 : ℝ) ^ (K * 100 + 63) * (37 / 100 : ℝ) ^ (S * 100) * (37 / 63 : ℝ) ^ 63 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = Wa ^ 100 * ((37 / 63 : ℝ) ^ 63 * (63 / 37 : ℝ) ^ 63) := by rw [hWaeq, pow_add]; ring
      _ = Wa ^ 100 := by rw [hc0, mul_one]
  have hpow : Wa ^ 100 ≤ (P1 * τ2 ^ S * M ^ 2) ^ 100 := pow_le_pow_left₀ hWa0 hmain 100
  have hP1le := hS0 S hS
  have hτ100 : (0 : ℝ) < τ2 ^ (S * 100) := by positivity
  have hcancel : (17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63 ≤ P1 ^ 100 * M ^ 200 := by
    apply le_of_mul_le_mul_right _ hτ100
    have gen1 : ∀ a t m : ℝ, (a * t ^ S * m ^ 2) ^ 100 = (a ^ 100 * m ^ 200) * t ^ (S * 100) := by
      intro a t m
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    have gen2 : ∀ t c0 : ℝ, ((17 : ℝ) ^ S * c0) * t ^ (S * 100) = (17 * t ^ 100) ^ S * c0 := by
      intro t c0
      rw [mul_pow, ← pow_mul, mul_comm 100 S]; ring
    rw [gen2 τ2 ((37 / 63 : ℝ) ^ 63), ← gen1 P1 τ2 M]
    exact hWa100.trans hpow
  have hM200 : (16 : ℝ) ^ S ≤ M ^ 200 := by
    have hcoeff : (0 : ℝ) < (37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S := by positivity
    apply le_of_mul_le_mul_left _ hcoeff
    calc ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * (16 : ℝ) ^ S
        = (17 : ℝ) ^ S * (37 / 63 : ℝ) ^ 63 := by
          rw [mul_assoc, ← mul_pow, show (17 / 16 : ℝ) * 16 = 17 by norm_num]; ring
      _ ≤ P1 ^ 100 * M ^ 200 := hcancel
      _ ≤ ((37 / 63 : ℝ) ^ 63 * (17 / 16 : ℝ) ^ S) * M ^ 200 :=
          mul_le_mul_of_nonneg_right hP1le (by positivity)
  have hM50 : (2 : ℝ) ^ S ≤ M ^ 50 := by
    have h16 : (16 : ℝ) ^ S = ((2 : ℝ) ^ S) ^ 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    have h200 : M ^ 200 = (M ^ 50) ^ 4 := by rw [← pow_mul]
    rw [h16, h200] at hM200
    by_contra hlt
    push Not at hlt
    have : (M ^ 50) ^ 4 < ((2 : ℝ) ^ S) ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  have hM50_eq : M ^ 50 = G1 ^ 50 * (U.card : ℝ) ^ 75 := by
    have h50 : M ^ 50 = (M ^ 2) ^ 25 := by rw [← pow_mul]
    rw [h50, hMsq, mul_pow, ← pow_mul, ← pow_mul]
  have hpart1 : (2 : ℝ) ^ S ≤ G1 ^ 50 * (U.card : ℝ) ^ 75 := hM50_eq ▸ hM50
  refine ⟨hpart1, ?_⟩
  have h50pos : (0 : ℝ) < (50 : ℝ)⁻¹ := by norm_num
  have hrpow := Real.rpow_le_rpow (by positivity) hpart1 h50pos.le
  rw [← Real.rpow_natCast (2 : ℝ) S, ← Real.rpow_mul (by norm_num),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast G1 50, ← Real.rpow_mul hG10,
    ← Real.rpow_natCast (U.card : ℝ) 75, ← Real.rpow_mul hUpos.le] at hrpow
  norm_num at hrpow
  rw [show (S : ℝ) * (1 / 50) = (S : ℝ) / 50 by ring] at hrpow
  calc (2 : ℝ) ^ ((S : ℝ) / 50) * (U.card : ℝ) ^ (-(3 : ℝ) / 2)
      ≤ (G1 * (U.card : ℝ) ^ ((3 : ℝ) / 2)) * (U.card : ℝ) ^ (-(3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = G1 * ((U.card : ℝ) ^ ((3 : ℝ) / 2) * (U.card : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
    _ = G1 * (U.card : ℝ) ^ ((3 : ℝ) / 2 + (-(3 : ℝ) / 2)) := by
        rw [← Real.rpow_add hUpos]
    _ = G1 := by norm_num

/-! ### 2.2 BGK trivial-mode invariance barrier -/

/-- **BGK trivial-mode invariance barrier.**
For any prime `p`, finite family `A`, values `g : ι → ZMod p`, and zero-residue count
`Z_p = #{a ∈ A : g a = 0}`:
1. `∑_{t ≠ 0} F(t) = p · Z_p - |A|`.
2. For ANY nonempty subset (or subgroup) `U ⊆ (ZMod p)ˣ`, `∑_{t ≠ 0} G_U(t) = p · Z_p - |A|` is
   strictly invariant under `U`-averaging.
3. Even under maximal BGK expansion `U = (ZMod p)ˣ`, `G_U(t) = (p · Z_p - |A|) / (p - 1)` for
   every `t ≠ 0`, leaving the critical zero-residue statistic `Z_p` untouched. -/
theorem bgk_trivial_mode_invariance_barrier {ι : Type*} [DecidableEq ι] (p : ℕ)
    (hp : Nat.Prime p) (A : Finset ι) (g : ι → ZMod p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    let Zp : ℕ := (A.filter (fun a => g a = 0)).card
    (∑ t ∈ Finset.univ.erase (0 : ZMod p), expSum p A g t = (p : ℂ) * Zp - A.card) ∧
    (∀ U : Finset (ZMod p)ˣ, U.Nonempty →
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), blockAvgExpSum p A g U t = (p : ℂ) * Zp - A.card) ∧
    (∀ t : ZMod p, t ≠ 0 →
      blockAvgExpSum p A g Finset.univ t = ((p : ℂ) * Zp - A.card) / ((p : ℂ) - 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  set Zp : ℕ := (A.filter (fun a => g a = 0)).card with hZp
  have hsum_all : ∑ t : ZMod p, expSum p A g t = (p : ℂ) * Zp := by
    unfold expSum
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ A, ∑ t : ZMod p, ZMod.stdAddChar (t * g a) =
        if g a = 0 then (p : ℂ) else 0 := by
      intro a _
      have := AddChar.sum_mulShift (g a) (ZMod.isPrimitive_stdAddChar p)
      simpa [ZMod.card] using this
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hZp]
    ring
  have hF0 : expSum p A g 0 = (A.card : ℂ) := by
    unfold expSum
    simp
  have hpart1 : ∑ t ∈ Finset.univ.erase (0 : ZMod p), expSum p A g t = (p : ℂ) * Zp - A.card := by
    have hadd := Finset.add_sum_erase Finset.univ (fun t : ZMod p => expSum p A g t) (Finset.mem_univ 0)
    rw [hF0, hsum_all] at hadd
    linear_combination hadd
  have hpart2 : ∀ U : Finset (ZMod p)ˣ, U.Nonempty →
      ∑ t ∈ Finset.univ.erase (0 : ZMod p), blockAvgExpSum p A g U t = (p : ℂ) * Zp - A.card := by
    intro U hU
    have hU0 : (U.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
    unfold blockAvgExpSum
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinv : ∀ u ∈ U, ∑ t ∈ Finset.univ.erase (0 : ZMod p), expSum p A g ((u : ZMod p) * t) =
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), expSum p A g t := by
      intro u _
      refine Finset.sum_bij (fun t _ => (u : ZMod p) * t) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_erase] at ht ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        intro hzero
        apply ht.1
        have h1 := congrArg (fun x => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) hzero
        simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
          mul_zero] at h1
        exact h1
      · intro t₁ _ t₂ _ heq
        have h1 := congrArg (fun x => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) heq
        simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h1
        exact h1
      · intro s hs
        rw [Finset.mem_erase] at hs
        refine ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p) * s, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro hzero
          apply hs.1
          have h1 := congrArg (fun x => (u : ZMod p) * x) hzero
          simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
            mul_zero] at h1
          exact h1
        · rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hU0, one_mul, hpart1]
  refine ⟨hpart1, hpart2, ?_⟩
  intro t ht
  unfold blockAvgExpSum
  have hcardU : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hcardC : (((Finset.univ : Finset (ZMod p)ˣ).card : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [hcardU, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hsum_eq : ∑ u : (ZMod p)ˣ, expSum p A g ((u : ZMod p) * t) =
      ∑ s ∈ Finset.univ.erase (0 : ZMod p), expSum p A g s := by
    have ht_unit : IsUnit t := isUnit_iff_ne_zero.mpr ht
    obtain ⟨ut, hut⟩ := ht_unit
    refine Finset.sum_bij (fun u _ => (u : ZMod p) * t) ?_ ?_ ?_ ?_
    · intro u _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [← hut, ← Units.val_mul]
      exact (u * ut).ne_zero
    · intro u₁ _ u₂ _ heq
      rw [← hut] at heq
      have h1 : ((u₁ * ut : (ZMod p)ˣ) : ZMod p) = ((u₂ * ut : (ZMod p)ˣ) : ZMod p) := by
        simpa using heq
      have h2 := Units.ext h1
      exact mul_right_cancel h2
    · intro s hs
      rw [Finset.mem_erase] at hs
      obtain ⟨us, hus⟩ := isUnit_iff_ne_zero.mpr hs.1
      refine ⟨us * ut⁻¹, Finset.mem_univ _, ?_⟩
      rw [← hut, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one, hus]
    · intro _ _; rfl
  rw [hcardC, hsum_eq, hpart1, div_eq_inv_mul]

/-! ### 2.3 All-proper-conductors and all-magnitudes reflection barrier + `187`-cycle witness -/

/-- Reflection norm identity: if `B = A.image (c - ·)` in `ZMod D`, then `|A| = |B|` and
`‖F_A(t)‖ = ‖F_B(t)‖` at EVERY frequency `t : ZMod D`. -/
private lemma reflection_preserves_card_and_norms {D : ℕ} [NeZero D]
    (A B : Finset (ZMod D)) (c : ZMod D) (hB : B = A.image (fun a => c - a)) :
    A.card = B.card ∧ ∀ t : ZMod D, ‖expSum D A id t‖ = ‖expSum D B id t‖ := by
  have hinj : Set.InjOn (fun a : ZMod D => c - a) (A : Set (ZMod D)) := by
    intro a₁ _ a₂ _ h; dsimp only at h; exact sub_right_inj.mp h
  refine ⟨by rw [hB, Finset.card_image_of_injOn hinj], fun t => ?_⟩
  have hFB : expSum D B id t =
      ZMod.stdAddChar (t * c) * starRingEnd ℂ (expSum D A id t) := by
    unfold expSum
    rw [hB, Finset.sum_image (fun a₁ h₁ a₂ h₂ h => hinj h₁ h₂ h), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [id_eq]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1; ring
  rw [hFB, norm_mul, Complex.norm_conj]
  have hunit : ‖(ZMod.stdAddChar (t * c) : ℂ)‖ = 1 := by
    have hmul : ZMod.stdAddChar (t * c) * starRingEnd ℂ (ZMod.stdAddChar (t * c)) = 1 := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hsq : ‖(ZMod.stdAddChar (t * c) : ℂ)‖ ^ 2 = 1 := by
      have h1 := Complex.mul_conj' (ZMod.stdAddChar (t * c))
      rw [hmul] at h1
      exact_mod_cast h1.symm
    nlinarith [norm_nonneg (ZMod.stdAddChar (t * c) : ℂ)]
  rw [hunit, one_mul]

/-- CRT digit injectivity for `∑_{p ∈ P} c_p * (D / p) ∈ ZMod D` when every prime `p ∣ D`
satisfies `p ≥ 5` and all digits satisfy `c_p < 4`. -/
private lemma crt_digit_sum_injective {D : ℕ} (hD1 : 1 < D) (hcop6 : Nat.Coprime D 6)
    (c₁ c₂ : ℕ → ℕ)
    (hc₁ : ∀ p ∈ D.primeFactors, c₁ p < 4) (hc₂ : ∀ p ∈ D.primeFactors, c₂ p < 4)
    (heq : (∑ p ∈ D.primeFactors, ((c₁ p * (D / p) : ℕ) : ZMod D)) =
           (∑ p ∈ D.primeFactors, ((c₂ p * (D / p) : ℕ) : ZMod D))) :
    ∀ p ∈ D.primeFactors, c₁ p = c₂ p := by
  have hD0 : D ≠ 0 := by omega
  intro q hq
  have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ D := Nat.dvd_of_mem_primeFactors hq
  have hq_ge5 : 5 ≤ q := by
    have hq2 : q ≠ 2 := by
      intro h; subst h
      have := Nat.dvd_gcd hq_dvd (by decide : 2 ∣ 6)
      rw [hcop6.gcd_eq_one] at this; omega
    have hq3 : q ≠ 3 := by
      intro h; subst h
      have := Nat.dvd_gcd hq_dvd (by decide : 3 ∣ 6)
      rw [hcop6.gcd_eq_one] at this; omega
    have hq_ge2 : 2 ≤ q := hq_prime.two_le
    by_contra hlt
    have hcases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hq2 rfl
    · exact hq3 rfl
    · exact absurd hq_prime (by decide)
  -- Write D = q^k * m with k ≥ 1 and q ∤ m
  set k := D.factorization q with hk_def
  have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hq_prime hD0 hq_dvd
  have hqk_dvd : q ^ k ∣ D := Nat.ordProj_dvd D q
  set m := D / q ^ k with hm_def
  have hD_eq : D = q ^ k * m := (Nat.mul_div_cancel' hqk_dvd).symm
  have hq_ndvd_m : ¬ q ∣ m := by
    intro hqm
    have hqk1 : q ^ (k + 1) ∣ D := by
      rw [hD_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ k) hqm
    have hle := (hq_prime.pow_dvd_iff_le_factorization hD0).mp hqk1
    omega
  -- Cast the equality in ZMod D to ZMod (q ^ k)
  have hcast := congrArg (ZMod.castHom hqk_dvd (ZMod (q ^ k))) heq
  simp only [map_sum, map_natCast] at hcast
  -- For every p ∈ D.primeFactors with p ≠ q, q^k ∣ D / p
  have hzero_other : ∀ (c : ℕ → ℕ) (p : ℕ), p ∈ D.primeFactors → p ≠ q →
      ((c p * (D / p) : ℕ) : ZMod (q ^ k)) = 0 := by
    intro c p hp hpq
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hcop_pq : Nat.Coprime p (q ^ k) :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow_right k
    have hp_dvd_m : p ∣ m := hcop_pq.dvd_of_dvd_mul_left (hD_eq ▸ hp_dvd)
    have hqk_dvd_Dp : q ^ k ∣ D / p := by
      obtain ⟨r, hr⟩ := hp_dvd_m
      refine ⟨r, ?_⟩
      have hp0 : 0 < p := hp_prime.pos
      apply Nat.eq_of_mul_eq_mul_left hp0
      rw [Nat.mul_div_cancel' hp_dvd, hD_eq, hr]; ring
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right hqk_dvd_Dp (c p)
  have hsum_single : ∀ c : ℕ → ℕ,
      ∑ p ∈ D.primeFactors, ((c p * (D / p) : ℕ) : ZMod (q ^ k)) =
        ((c q * (D / q) : ℕ) : ZMod (q ^ k)) := by
    intro c
    rw [Finset.sum_eq_single q]
    · intro p hp hpq; exact hzero_other c p hp hpq
    · intro hnq; exact absurd hq hnq
  rw [hsum_single c₁, hsum_single c₂] at hcast
  -- Now q^k ∣ (c₁ q - c₂ q) * (D / q) in ℤ, with D / q = q^(k-1) * m
  set Dq : ℕ := D / q with hDq_def
  have hDq : Dq = q ^ (k - 1) * m := by
    apply Nat.eq_of_mul_eq_mul_left hq_prime.pos
    rw [hDq_def, Nat.mul_div_cancel' hq_dvd, hD_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk_pos]
  have hdiff0 : ((((c₁ q : ℤ) - (c₂ q : ℤ)) * (Dq : ℤ) : ℤ) : ZMod (q ^ k)) = 0 := by
    push_cast
    have hcast' : ((c₁ q : ZMod (q ^ k)) * (Dq : ZMod (q ^ k))) =
        ((c₂ q : ZMod (q ^ k)) * (Dq : ZMod (q ^ k))) := by
      simpa [hDq_def, Nat.cast_mul] using hcast
    linear_combination hcast'
  have hdvdZ : ((q ^ k : ℕ) : ℤ) ∣ ((c₁ q : ℤ) - (c₂ q : ℤ)) * (Dq : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ k)).mp hdiff0
  rw [hDq] at hdvdZ
  have hqk_split : ((q ^ k : ℕ) : ℤ) = (q : ℤ) ^ (k - 1) * (q : ℤ) := by
    push_cast; rw [← pow_succ, Nat.sub_add_cancel hk_pos]
  rw [hqk_split] at hdvdZ
  have hmul_rew : ((c₁ q : ℤ) - (c₂ q : ℤ)) * ((q ^ (k - 1) * m : ℕ) : ℤ) =
      (q : ℤ) ^ (k - 1) * (((c₁ q : ℤ) - (c₂ q : ℤ)) * (m : ℤ)) := by push_cast; ring
  rw [hmul_rew] at hdvdZ
  have hq_dvd_prod : (q : ℤ) ∣ ((c₁ q : ℤ) - (c₂ q : ℤ)) * (m : ℤ) :=
    (mul_dvd_mul_iff_left (by positivity : (q : ℤ) ^ (k - 1) ≠ 0)).mp hdvdZ
  have hq_dvd_diff : q ∣ ((c₁ q : ℤ) - (c₂ q : ℤ)).natAbs := by
    have hnat : q ∣ ((c₁ q : ℤ) - (c₂ q : ℤ)).natAbs * m := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hq_dvd_prod
      simpa [Int.natAbs_mul] using h1
    exact ((hq_prime.coprime_iff_not_dvd).mpr hq_ndvd_m).dvd_of_dvd_mul_right hnat
  have hltq : ((c₁ q : ℤ) - (c₂ q : ℤ)).natAbs < q := by
    have h1 := hc₁ q hq
    have h2 := hc₂ q hq
    omega
  have hzero : ((c₁ q : ℤ) - (c₂ q : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hq_dvd_diff hltq
  omega

/-- **All-proper-conductors and all-magnitudes reflection barrier.**
For EVERY `D > 1` coprime to `6`, there exist equicardinal finite subsets `A, B ⊆ ZMod D` with:
1. `0 ∈ A` and `0 ∉ B`,
2. identical signed Fourier coefficients `F_A(t) = F_B(t)` at EVERY nonprimitive frequency
   (`1 < Nat.gcd t.val D`), and
3. identical Fourier magnitudes `‖F_A(t)‖ = ‖F_B(t)‖` at EVERY frequency `t : ZMod D`. -/
theorem all_proper_conductors_and_magnitudes_reflection_barrier (D : ℕ) (hD1 : 1 < D)
    (hcop6 : Nat.Coprime D 6) :
    have : NeZero D := ⟨by omega⟩
    ∃ A B : Finset (ZMod D),
      A.card = B.card ∧
      (0 : ZMod D) ∈ A ∧
      (0 : ZMod D) ∉ B ∧
      (∀ t : ZMod D, 1 < Nat.gcd t.val D → expSum D A id t = expSum D B id t) ∧
      (∀ t : ZMod D, ‖expSum D A id t‖ = ‖expSum D B id t‖) := by
  have : NeZero D := ⟨by omega⟩
  set P := D.primeFactors with hP_def
  have hP_ne : P.Nonempty := Nat.nonempty_primeFactors.mpr hD1
  have hchar_mul_zero : ∀ (t : ZMod D) (p : ℕ), p ∈ P → p ∣ t.val →
      t * ((D / p : ℕ) : ZMod D) = 0 := by
    intro t p hp hpt
    have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
    have hdvd : D ∣ t.val * (D / p) := by
      obtain ⟨r, hr⟩ := hpt
      refine ⟨r, ?_⟩
      calc t.val * (D / p) = r * (p * (D / p)) := by rw [hr]; ring
        _ = r * D := by rw [Nat.mul_div_cancel' hp_dvd]
        _ = D * r := by ring
    rw [← ZMod.natCast_zmod_val t, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hnonprim_prime : ∀ t : ZMod D, 1 < Nat.gcd t.val D → ∃ p ∈ P, p ∣ t.val := by
    intro t hg
    obtain ⟨p, hp_prime, hp_dvd_g⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd t.val D ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd_g (Nat.gcd_dvd_right _ _), by omega⟩,
      dvd_trans hp_dvd_g (Nat.gcd_dvd_left _ _)⟩
  by_cases hodd : Odd P.card
  · -- Case 1: Odd number of distinct prime factors -> ∏_{p ∈ P} (δ_0 - δ_{D/p})
    let elem : Finset ℕ → ZMod D := fun S => ∑ p ∈ S, ((D / p : ℕ) : ZMod D)
    have hinj : Set.InjOn elem (P.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hS₁' : S₁ ⊆ P := Finset.mem_powerset.mp hS₁
      have hS₂' : S₂ ⊆ P := Finset.mem_powerset.mp hS₂
      let c₁ : ℕ → ℕ := fun p => if p ∈ S₁ then 1 else 0
      let c₂ : ℕ → ℕ := fun p => if p ∈ S₂ then 1 else 0
      have heq' : ∑ p ∈ P, ((c₁ p * (D / p) : ℕ) : ZMod D) =
          ∑ p ∈ P, ((c₂ p * (D / p) : ℕ) : ZMod D) := by
        have hrew : ∀ (S : Finset ℕ), S ⊆ P →
            ∑ p ∈ P, (((if p ∈ S then 1 else 0) * (D / p) : ℕ) : ZMod D) = elem S := by
          intro S hSP
          dsimp only [elem]
          rw [← Finset.sum_subset hSP (fun p _ hpS => by simp [hpS])]
          refine Finset.sum_congr rfl fun p hpS => by simp [hpS]
        rw [hrew S₁ hS₁', hrew S₂ hS₂']; exact heq
      have hce := crt_digit_sum_injective hD1 hcop6 c₁ c₂
        (fun p _ => by dsimp only [c₁]; split <;> omega)
        (fun p _ => by dsimp only [c₂]; split <;> omega) heq'
      ext p
      constructor
      · intro hp; have := hce p (hS₁' hp); dsimp only [c₁, c₂] at this; simp [hp] at this
        by_contra hnp; simp [hnp] at this
      · intro hp; have := hce p (hS₂' hp); dsimp only [c₁, c₂] at this; simp [hp] at this
        by_contra hnp; simp [hnp] at this
    let A : Finset (ZMod D) := (P.powerset.filter (fun S => Even S.card)).image elem
    let B : Finset (ZMod D) := (P.powerset.filter (fun S => Odd S.card)).image elem
    let cRefl : ZMod D := elem P
    have hB_refl : B = A.image (fun a => cRefl - a) := by
      ext z
      simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨S, ⟨hSP, hSodd⟩, rfl⟩
        refine ⟨elem (P \ S), ⟨P \ S, ⟨Finset.sdiff_subset, ?_⟩, rfl⟩, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSP]
          obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := hSodd
          have hle : S.card ≤ P.card := Finset.card_le_card hSP
          exact ⟨k - j, by omega⟩
        · dsimp only [cRefl, elem]
          have hsum := Finset.sum_sdiff hSP (f := fun p => ((D / p : ℕ) : ZMod D))
          linear_combination -hsum
      · rintro ⟨_, ⟨S, ⟨hSP, hSeven⟩, rfl⟩, rfl⟩
        refine ⟨P \ S, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSP]
          obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := hSeven
          have hle : S.card ≤ P.card := Finset.card_le_card hSP
          exact ⟨k - j, by omega⟩
        · dsimp only [cRefl, elem]
          have hsum := Finset.sum_sdiff hSP (f := fun p => ((D / p : ℕ) : ZMod D))
          linear_combination hsum
    have hrefl := reflection_preserves_card_and_norms A B cRefl hB_refl
    refine ⟨A, B, hrefl.1, ?_, ?_, ?_, hrefl.2⟩
    · exact Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Even.zero⟩, by simp [elem]⟩
    · intro h0
      obtain ⟨S, hS, hS0⟩ := Finset.mem_image.mp h0
      rw [Finset.mem_filter] at hS
      have hSeq : S = ∅ := hinj hS.1 (Finset.mem_powerset.mpr (Finset.empty_subset _))
        (by simpa [elem] using hS0)
      subst hSeq
      exact (Nat.not_odd_iff_even.mpr Even.zero) hS.2
    · intro t ht
      obtain ⟨p₀, hp₀P, hp₀t⟩ := hnonprim_prime t ht
      have hdiff : expSum D A id t - expSum D B id t =
          ∏ p ∈ P, (1 - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := by
        have hFA : expSum D A id t = ∑ S ∈ P.powerset.filter (fun S => Even S.card),
            ZMod.stdAddChar (t * elem S) := by
          unfold expSum
          rw [Finset.sum_image (fun x hx y hy h =>
            hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)]
          rfl
        have hFB : expSum D B id t = ∑ S ∈ P.powerset.filter (fun S => Odd S.card),
            ZMod.stdAddChar (t * elem S) := by
          unfold expSum
          rw [Finset.sum_image (fun x hx y hy h =>
            hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)]
          rfl
        rw [hFA, hFB]
        have hpart : ∑ S ∈ P.powerset, ((-1 : ℂ) ^ S.card * ZMod.stdAddChar (t * elem S)) =
            (∑ S ∈ P.powerset.filter (fun S => Even S.card), ZMod.stdAddChar (t * elem S)) -
            (∑ S ∈ P.powerset.filter (fun S => Odd S.card), ZMod.stdAddChar (t * elem S)) := by
          rw [← Finset.sum_filter_add_sum_filter_not P.powerset (fun S => Even S.card)]
          have h1 : ∑ S ∈ P.powerset.filter (fun S => Even S.card),
              ((-1 : ℂ) ^ S.card * ZMod.stdAddChar (t * elem S)) =
              ∑ S ∈ P.powerset.filter (fun S => Even S.card), ZMod.stdAddChar (t * elem S) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.mp hS).2.neg_one_pow, one_mul]
          have hfilt_odd : P.powerset.filter (fun S => ¬ Even S.card) =
              P.powerset.filter (fun S => Odd S.card) := by
            ext S; simp [Nat.not_even_iff_odd]
          have h2 : ∑ S ∈ P.powerset.filter (fun S => ¬ Even S.card),
              ((-1 : ℂ) ^ S.card * ZMod.stdAddChar (t * elem S)) =
              -(∑ S ∈ P.powerset.filter (fun S => Odd S.card), ZMod.stdAddChar (t * elem S)) := by
            rw [hfilt_odd, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.mp hS).2.neg_one_pow]; ring
          rw [h1, h2, sub_eq_add_neg]
        rw [← hpart]
        have hprod : ∏ p ∈ P, ((1 : ℂ) + (-ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D)))) =
            ∑ S ∈ P.powerset, ∏ p ∈ S, (-ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := by
          simpa using Finset.prod_one_add (s := P)
            (f := fun p => -ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D)))
        have hsub_eq : ∀ p ∈ P, (1 : ℂ) - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D)) =
            (1 : ℂ) + (-ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := fun _ _ => sub_eq_add_neg _ _
        rw [Finset.prod_congr rfl hsub_eq, hprod]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_neg]
        congr 1
        dsimp only [elem]
        rw [Finset.mul_sum]
        have hsum_prod : ∀ T : Finset ℕ,
            ZMod.stdAddChar (∑ i ∈ T, t * ((D / i : ℕ) : ZMod D)) =
              ∏ i ∈ T, ZMod.stdAddChar (t * ((D / i : ℕ) : ZMod D)) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp [AddChar.map_zero_eq_one]
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.prod_insert hx, AddChar.map_add_eq_mul, ih]
        rw [hsum_prod S]
      apply sub_eq_zero.mp
      rw [hdiff]
      refine Finset.prod_eq_zero hp₀P ?_
      rw [hchar_mul_zero t p₀ hp₀P hp₀t, AddChar.map_zero_eq_one, sub_self]
  · -- Case 2: Even number of distinct prime factors -> 4-point factor at p₀ × ∏_{p ∈ P'} (δ_0 - δ_{D/p})
    obtain ⟨p₀, hp₀P⟩ := hP_ne
    set P' := P.erase p₀ with hP'_def
    have hP'_odd : Odd P'.card := by
      rw [hP'_def, Finset.card_erase_of_mem hp₀P]
      have hPeven : Even P.card := Nat.not_odd_iff_even.mp hodd
      have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨p₀, hp₀P⟩
      obtain ⟨k, hk⟩ := hPeven
      exact ⟨k - 1, by omega⟩
    let s0 : ZMod D := ((D / p₀ : ℕ) : ZMod D)
    let elem : Fin 4 × Finset ℕ → ZMod D :=
      fun x => (x.1.val : ZMod D) * s0 + ∑ p ∈ x.2, ((D / p : ℕ) : ZMod D)
    let dom : Finset (Fin 4 × Finset ℕ) := Finset.univ ×ˢ P'.powerset
    have hinj : Set.InjOn elem (dom : Set (Fin 4 × Finset ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hS₁ : x₁.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_product.mp hx₁).2
      have hS₂ : x₂.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_product.mp hx₂).2
      let c₁ : ℕ → ℕ := fun p => if p = p₀ then x₁.1.val else if p ∈ x₁.2 then 1 else 0
      let c₂ : ℕ → ℕ := fun p => if p = p₀ then x₂.1.val else if p ∈ x₂.2 then 1 else 0
      have hrew : ∀ (d : Fin 4) (S : Finset ℕ), S ⊆ P' →
          ∑ p ∈ P, (((if p = p₀ then d.val else if p ∈ S then 1 else 0) * (D / p) : ℕ) : ZMod D) =
            elem (d, S) := by
        intro d S hSP'
        rw [← Finset.add_sum_erase P _ hp₀P]
        simp only [↓reduceIte, Nat.cast_mul]
        congr 1
        dsimp only [P'] at hSP'
        rw [← Finset.sum_subset hSP' (fun p hp hpS => by
          have hpne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
          simp [hpne, hpS])]
        refine Finset.sum_congr rfl fun p hpS => ?_
        have hpne : p ≠ p₀ := (Finset.mem_erase.mp (hSP' hpS)).1
        simp [hpne, hpS]
      have heq' : ∑ p ∈ P, ((c₁ p * (D / p) : ℕ) : ZMod D) =
          ∑ p ∈ P, ((c₂ p * (D / p) : ℕ) : ZMod D) := by
        rw [hrew x₁.1 x₁.2 hS₁, hrew x₂.1 x₂.2 hS₂]; exact heq
      have hce := crt_digit_sum_injective hD1 hcop6 c₁ c₂
        (fun p _ => by dsimp only [c₁]; split_ifs <;> [exact x₁.1.isLt; omega; omega])
        (fun p _ => by dsimp only [c₂]; split_ifs <;> [exact x₂.1.isLt; omega; omega]) heq'
      apply Prod.ext
      · apply Fin.ext
        have := hce p₀ hp₀P; simpa [c₁, c₂] using this
      · ext p
        constructor
        · intro hp
          have hpP' := hS₁ hp
          have hpne : p ≠ p₀ := (Finset.mem_erase.mp hpP').1
          have hpP : p ∈ P := (Finset.mem_erase.mp hpP').2
          have := hce p hpP
          simp only [c₁, c₂, hpne, ↓reduceIte, hp] at this
          by_contra hnp; simp [hnp] at this
        · intro hp
          have hpP' := hS₂ hp
          have hpne : p ≠ p₀ := (Finset.mem_erase.mp hpP').1
          have hpP : p ∈ P := (Finset.mem_erase.mp hpP').2
          have := hce p hpP
          simp only [c₁, c₂, hpne, ↓reduceIte, hp] at this
          by_contra hnp; simp [hnp] at this
    -- Sign parity: pos when (d ∈ {0, 3}) ↔ Even |S|
    let isPos : Fin 4 × Finset ℕ → Prop := fun x => (x.1.val = 0 ∨ x.1.val = 3) ↔ Even x.2.card
    let A : Finset (ZMod D) := (dom.filter isPos).image elem
    let B : Finset (ZMod D) := (dom.filter (fun x => ¬ isPos x)).image elem
    let cRefl : ZMod D := (3 : ZMod D) * s0 + ∑ p ∈ P', ((D / p : ℕ) : ZMod D)
    let reflPair : Fin 4 × Finset ℕ → Fin 4 × Finset ℕ :=
      fun x => (⟨3 - x.1.val, by omega⟩, P' \ x.2)
    have hrefl_elem : ∀ x ∈ dom, cRefl - elem x = elem (reflPair x) := by
      intro x hx
      have hSP' : x.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
      dsimp only [cRefl, elem, reflPair]
      have hsum := Finset.sum_sdiff hSP' (f := fun p => ((D / p : ℕ) : ZMod D))
      have hd3 : ((3 - x.1.val : ℕ) : ZMod D) = (3 : ZMod D) - (x.1.val : ZMod D) := by
        rw [Nat.cast_sub (by have := x.1.isLt; omega)]; norm_num
      rw [hd3]
      linear_combination -hsum
    have hrefl_dom : ∀ x ∈ dom, reflPair x ∈ dom := by
      intro x _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
    have hrefl_inv : ∀ x ∈ dom, reflPair (reflPair x) = x := by
      intro x hx
      have hSP' : x.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
      apply Prod.ext
      · apply Fin.ext; dsimp only [reflPair]; have := x.1.isLt; omega
      · dsimp only [reflPair]; exact Finset.sdiff_sdiff_eq_self hSP'
    have hrefl_flip : ∀ x ∈ dom, isPos (reflPair x) ↔ ¬ isPos x := by
      intro x hx
      have hSP' : x.2 ⊆ P' := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
      have h03 : ((3 - x.1.val = 0 ∨ 3 - x.1.val = 3) ↔ (x.1.val = 0 ∨ x.1.val = 3)) := by
        have := x.1.isLt; omega
      have hpar : Even (P' \ x.2).card ↔ ¬ Even x.2.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSP', Nat.not_even_iff_odd]
        have hle : x.2.card ≤ P'.card := Finset.card_le_card hSP'
        obtain ⟨k, hk⟩ := hP'_odd
        constructor
        · rintro ⟨j, hj⟩; exact ⟨k - j, by omega⟩
        · rintro ⟨j, hj⟩; exact ⟨k - j, by omega⟩
      dsimp only [isPos, reflPair]
      rw [h03, hpar]
      tauto
    have hB_refl : B = A.image (fun a => cRefl - a) := by
      ext z
      simp only [A, B, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hnpos⟩, rfl⟩
        refine ⟨elem (reflPair x), ⟨reflPair x, ⟨hrefl_dom x hx, (hrefl_flip x hx).mpr hnpos⟩, rfl⟩, ?_⟩
        rw [hrefl_elem _ (hrefl_dom x hx), hrefl_inv x hx]
      · rintro ⟨_, ⟨x, ⟨hx, hpos⟩, rfl⟩, rfl⟩
        exact ⟨reflPair x, ⟨hrefl_dom x hx, fun h => ((hrefl_flip x hx).mp h) hpos⟩,
          (hrefl_elem x hx).symm⟩
    have hrefl := reflection_preserves_card_and_norms A B cRefl hB_refl
    refine ⟨A, B, hrefl.1, ?_, ?_, ?_, hrefl.2⟩
    · refine Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ∅), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,
          by simp [isPos]⟩, by simp [elem]⟩
    · intro h0
      obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
      rw [Finset.mem_filter] at hx
      have hzero_mem : ((⟨0, by omega⟩ : Fin 4), (∅ : Finset ℕ)) ∈ dom :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
      have hxeq : x = (⟨0, by omega⟩, ∅) := hinj hx.1 hzero_mem (by simpa [elem] using hx0)
      subst hxeq
      exact hx.2 (by simp [isPos])
    · intro t ht
      obtain ⟨p₁, hp₁P, hp₁t⟩ := hnonprim_prime t ht
      have hdiff : expSum D A id t - expSum D B id t =
          (1 - ZMod.stdAddChar (t * s0)) * (1 - ZMod.stdAddChar (2 * (t * s0))) *
            ∏ p ∈ P', (1 - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := by
        have hFA : expSum D A id t = ∑ x ∈ dom.filter isPos, ZMod.stdAddChar (t * elem x) := by
          unfold expSum
          rw [Finset.sum_image (fun x hx y hy h =>
            hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)]
          rfl
        have hFB : expSum D B id t =
            ∑ x ∈ dom.filter (fun x => ¬ isPos x), ZMod.stdAddChar (t * elem x) := by
          unfold expSum
          rw [Finset.sum_image (fun x hx y hy h =>
            hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)]
          rfl
        rw [hFA, hFB]
        let dSign : Fin 4 → ℂ := fun d => if d.val = 0 ∨ d.val = 3 then 1 else -1
        have hpart : ∑ x ∈ dom, dSign x.1 * (-1 : ℂ) ^ x.2.card * ZMod.stdAddChar (t * elem x) =
            (∑ x ∈ dom.filter isPos, ZMod.stdAddChar (t * elem x)) -
            (∑ x ∈ dom.filter (fun x => ¬ isPos x), ZMod.stdAddChar (t * elem x)) := by
          rw [← Finset.sum_filter_add_sum_filter_not dom isPos]
          have h1 : ∑ x ∈ dom.filter isPos,
              dSign x.1 * (-1 : ℂ) ^ x.2.card * ZMod.stdAddChar (t * elem x) =
              ∑ x ∈ dom.filter isPos, ZMod.stdAddChar (t * elem x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hp := (Finset.mem_filter.mp hx).2
            dsimp only [isPos, dSign] at hp ⊢
            by_cases hd : x.1.val = 0 ∨ x.1.val = 3
            · rw [ite_eq_left hd, (hp.mp hd).neg_one_pow]; ring
            · have hodd' : Odd x.2.card := Nat.not_even_iff_odd.mp fun he => hd (hp.mpr he)
              rw [ite_eq_right hd, hodd'.neg_one_pow]; ring
          have h2 : ∑ x ∈ dom.filter (fun x => ¬ isPos x),
              dSign x.1 * (-1 : ℂ) ^ x.2.card * ZMod.stdAddChar (t * elem x) =
              -(∑ x ∈ dom.filter (fun x => ¬ isPos x), ZMod.stdAddChar (t * elem x)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hnp := (Finset.mem_filter.mp hx).2
            dsimp only [isPos, dSign] at hnp ⊢
            by_cases hd : x.1.val = 0 ∨ x.1.val = 3
            · have hodd' : Odd x.2.card := Nat.not_even_iff_odd.mp fun he =>
                hnp ⟨fun _ => he, fun _ => hd⟩
              rw [ite_eq_left hd, hodd'.neg_one_pow]; ring
            · have hev' : Even x.2.card := by
                by_contra hne; exact hnp ⟨fun h => absurd h hd, fun h => absurd h hne⟩
              rw [ite_eq_right hd, hev'.neg_one_pow]; ring
          rw [h1, h2, sub_eq_add_neg]
        rw [← hpart]
        dsimp only [dom]
        rw [Finset.sum_product]
        have hfactor : ∀ d : Fin 4,
            ∑ S ∈ P'.powerset, dSign d * (-1 : ℂ) ^ S.card * ZMod.stdAddChar (t * elem (d, S)) =
              (dSign d * ZMod.stdAddChar (t * ((d.val : ZMod D) * s0))) *
                ∏ p ∈ P', (1 - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := by
          intro d
          have hprod : ∏ p ∈ P', (1 - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) =
              ∑ S ∈ P'.powerset, (-1 : ℂ) ^ S.card *
                ZMod.stdAddChar (t * ∑ p ∈ S, ((D / p : ℕ) : ZMod D)) := by
            have h1 := Finset.prod_one_add (s := P')
              (f := fun p => -ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D)))
            have hsub_eq : ∀ p ∈ P', (1 : ℂ) - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D)) =
                (1 : ℂ) + (-ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) := fun _ _ => sub_eq_add_neg _ _
            rw [Finset.prod_congr rfl hsub_eq, h1]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.prod_neg, Finset.mul_sum]
            congr 1
            have hsum_prod : ∀ T : Finset ℕ,
                ∏ i ∈ T, ZMod.stdAddChar (t * ((D / i : ℕ) : ZMod D)) =
                  ZMod.stdAddChar (∑ i ∈ T, t * ((D / i : ℕ) : ZMod D)) := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp [AddChar.map_zero_eq_one]
              | insert x s hx ih =>
                rw [Finset.sum_insert hx, Finset.prod_insert hx, AddChar.map_add_eq_mul, ih]
            exact hsum_prod S
          rw [hprod, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only [elem]
          rw [mul_add, AddChar.map_add_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun d _ => hfactor d), ← Finset.sum_mul]
        congr 1
        rw [Fin.sum_univ_four]
        dsimp only [dSign]
        have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, Nat.cast_zero, zero_mul, mul_zero,
          AddChar.map_zero_eq_one, Nat.cast_one, one_mul, Nat.cast_ofNat, true_or, or_true,
          ↓reduceIte, show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 3) by decide,
          show ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = 3) by decide]
        have h3 : (t * (3 * s0) : ZMod D) = t * s0 + 2 * (t * s0) := by ring
        have h2 : (t * (2 * s0) : ZMod D) = 2 * (t * s0) := by ring
        rw [h3, h2, AddChar.map_add_eq_mul]
        ring
      apply sub_eq_zero.mp
      rw [hdiff]
      by_cases hp10 : p₁ = p₀
      · subst hp10
        have hz : t * s0 = 0 := hchar_mul_zero t p₁ hp₁P hp₁t
        rw [hz, AddChar.map_zero_eq_one, sub_self, zero_mul, zero_mul]
      · have hp1P' : p₁ ∈ P' := Finset.mem_erase.mpr ⟨hp10, hp₁P⟩
        have hzero_prod : ∏ p ∈ P', (1 - ZMod.stdAddChar (t * ((D / p : ℕ) : ZMod D))) = 0 := by
          refine Finset.prod_eq_zero hp1P' ?_
          rw [hchar_mul_zero t p₁ hp₁P hp₁t, AddChar.map_zero_eq_one, sub_self]
        rw [hzero_prod, mul_zero]

/-- **Exact 4-element reflection witness for `D/5 = 1,015,513 = 71 * 14303` (`187`-cycle of `3n+5`).**
Certifies `A = {0, 14374, 28677, 42909}` and `B = {71, 14303, 28606, 42980}` in `ZMod 1015513`:
equicardinal (`|A| = |B| = 4`), `0 ∈ A`, `0 ∉ B`, identical signed Fourier coefficients at EVERY
nonprimitive frequency (`71 ∣ t.val` or `14303 ∣ t.val`), and identical Fourier magnitudes at EVERY
frequency via the exact reflection `a ↦ 42980 - a`. -/
theorem cycle187_conductor_reflection_witness :
    let D : ℕ := 1015513
    let A : Finset (ZMod D) := {0, 14374, 28677, 42909}
    let B : Finset (ZMod D) := {71, 14303, 28606, 42980}
    2 ^ 27 - 3 ^ 17 = 5 * D ∧
    D = 71 * 14303 ∧
    Nat.Prime 71 ∧ Nat.Prime 14303 ∧
    A.card = 4 ∧ B.card = 4 ∧
    (0 : ZMod D) ∈ A ∧ (0 : ZMod D) ∉ B ∧
    B = A.image (fun a => (42980 : ZMod D) - a) ∧
    (∀ t : ZMod D, 1 < Nat.gcd t.val D → expSum D A id t = expSum D B id t) ∧
    (∀ t : ZMod D, ‖expSum D A id t‖ = ‖expSum D B id t‖) := by
  dsimp only
  set D : ℕ := 1015513
  set A : Finset (ZMod D) := {0, 14374, 28677, 42909}
  set B : Finset (ZMod D) := {71, 14303, 28606, 42980}
  have hz_ne : ∀ a b : ℕ, a < D → b < D → a ≠ b → (a : ZMod D) ≠ (b : ZMod D) := by
    intro a b ha hb hne heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
    exact hne hval
  have h42980_sub : ∀ a b : ℕ, a + b = 42980 → (42980 : ZMod D) - (a : ZMod D) = (b : ZMod D) := by
    intro a b hab
    have h1 : ((a : ZMod D) + (b : ZMod D)) = (42980 : ZMod D) := by
      rw [← Nat.cast_add, hab]; norm_num
    linear_combination -h1
  have hB_refl : B = A.image (fun a => (42980 : ZMod D) - a) := by
    ext x
    simp only [A, B, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have r0 : (42980 : ZMod D) - 0 = 42980 := by ring
    have r1 : (42980 : ZMod D) - 14374 = 28606 := by
      simpa using h42980_sub 14374 28606 (by norm_num)
    have r2 : (42980 : ZMod D) - 28677 = 14303 := by
      simpa using h42980_sub 28677 14303 (by norm_num)
    have r3 : (42980 : ZMod D) - 42909 = 71 := by
      simpa using h42980_sub 42909 71 (by norm_num)
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨42909, Or.inr (Or.inr (Or.inr rfl)), r3⟩
      · exact ⟨28677, Or.inr (Or.inr (Or.inl rfl)), r2⟩
      · exact ⟨14374, Or.inr (Or.inl rfl), r1⟩
      · exact ⟨0, Or.inl rfl, r0⟩
    · rintro ⟨a, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr r0))
      · exact Or.inr (Or.inr (Or.inl r1))
      · exact Or.inr (Or.inl r2)
      · exact Or.inl r3
  have hA_disj0 : (0 : ZMod D) ∉ ({14374, 28677, 42909} : Finset (ZMod D)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hz_ne 0 14374 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 0 28677 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 0 42909 (by norm_num) (by norm_num) (by norm_num)⟩
  have hA_disj1 : (14374 : ZMod D) ∉ ({28677, 42909} : Finset (ZMod D)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hz_ne 14374 28677 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 14374 42909 (by norm_num) (by norm_num) (by norm_num)⟩
  have hA_disj2 : (28677 : ZMod D) ∉ ({42909} : Finset (ZMod D)) := by
    simp only [Finset.mem_singleton]
    simpa using hz_ne 28677 42909 (by norm_num) (by norm_num) (by norm_num)
  have hB_disj0 : (71 : ZMod D) ∉ ({14303, 28606, 42980} : Finset (ZMod D)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hz_ne 71 14303 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 71 28606 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 71 42980 (by norm_num) (by norm_num) (by norm_num)⟩
  have hB_disj1 : (14303 : ZMod D) ∉ ({28606, 42980} : Finset (ZMod D)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hz_ne 14303 28606 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 14303 42980 (by norm_num) (by norm_num) (by norm_num)⟩
  have hB_disj2 : (28606 : ZMod D) ∉ ({42980} : Finset (ZMod D)) := by
    simp only [Finset.mem_singleton]
    simpa using hz_ne 28606 42980 (by norm_num) (by norm_num) (by norm_num)
  have hA_card : A.card = 4 := by
    simp only [A, Finset.card_insert_of_notMem hA_disj0, Finset.card_insert_of_notMem hA_disj1,
      Finset.card_insert_of_notMem hA_disj2, Finset.card_singleton]
  have hrefl := reflection_preserves_card_and_norms A B (42980 : ZMod D) hB_refl
  have hB_card : B.card = 4 := by rw [← hrefl.1, hA_card]
  have h0A : (0 : ZMod D) ∈ A := Finset.mem_insert_self _ _
  have h0B : (0 : ZMod D) ∉ B := by
    simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simpa using hz_ne 0 71 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 0 14303 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 0 28606 (by norm_num) (by norm_num) (by norm_num),
      by simpa using hz_ne 0 42980 (by norm_num) (by norm_num) (by norm_num)⟩
  have hp71 : Nat.Prime 71 := by norm_num
  have hp14303 : Nat.Prime 14303 := by norm_num
  refine ⟨by norm_num, by norm_num, hp71, hp14303, hA_card, hB_card, h0A, h0B,
    hB_refl, ?_, hrefl.2⟩
  intro t ht
  have hfac : expSum D A id t - expSum D B id t =
      (1 - ZMod.stdAddChar (t * (71 : ZMod D))) *
      (1 - ZMod.stdAddChar (t * (14303 : ZMod D))) *
      (1 - ZMod.stdAddChar (t * (28606 : ZMod D))) := by
    have hA_sum : expSum D A id t =
        ZMod.stdAddChar (t * (0 : ZMod D)) + ZMod.stdAddChar (t * (14374 : ZMod D)) +
        ZMod.stdAddChar (t * (28677 : ZMod D)) + ZMod.stdAddChar (t * (42909 : ZMod D)) := by
      unfold expSum
      simp only [A, Finset.sum_insert hA_disj0, Finset.sum_insert hA_disj1,
        Finset.sum_insert hA_disj2, Finset.sum_singleton, id_eq]
      ring
    have hB_sum : expSum D B id t =
        ZMod.stdAddChar (t * (71 : ZMod D)) + ZMod.stdAddChar (t * (14303 : ZMod D)) +
        ZMod.stdAddChar (t * (28606 : ZMod D)) + ZMod.stdAddChar (t * (42980 : ZMod D)) := by
      unfold expSum
      simp only [B, Finset.sum_insert hB_disj0, Finset.sum_insert hB_disj1,
        Finset.sum_insert hB_disj2, Finset.sum_singleton, id_eq]
      ring
    rw [hA_sum, hB_sum]
    have e0 : ZMod.stdAddChar (t * (0 : ZMod D)) = 1 := by simp
    have e14374 : ZMod.stdAddChar (t * (14374 : ZMod D)) =
        ZMod.stdAddChar (t * (71 : ZMod D)) * ZMod.stdAddChar (t * (14303 : ZMod D)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have e28677 : ZMod.stdAddChar (t * (28677 : ZMod D)) =
        ZMod.stdAddChar (t * (71 : ZMod D)) * ZMod.stdAddChar (t * (28606 : ZMod D)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have e42909 : ZMod.stdAddChar (t * (42909 : ZMod D)) =
        ZMod.stdAddChar (t * (14303 : ZMod D)) * ZMod.stdAddChar (t * (28606 : ZMod D)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have e42980 : ZMod.stdAddChar (t * (42980 : ZMod D)) =
        ZMod.stdAddChar (t * (71 : ZMod D)) * ZMod.stdAddChar (t * (14303 : ZMod D)) *
        ZMod.stdAddChar (t * (28606 : ZMod D)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [e0, e14374, e28677, e42909, e42980]
    ring
  apply sub_eq_zero.mp
  rw [hfac]
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt ht)
  have hq_t : q ∣ t.val := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
  have hq_D : q ∣ 71 * 14303 := dvd_trans hq_dvd (Nat.gcd_dvd_right _ _)
  have hD_cast : (D : ZMod D) = 71 * 14303 := by
    have hD_eq : D = 71 * 14303 := by norm_num
    rw [hD_eq]; push_cast; rfl
  rcases hq_prime.dvd_mul.mp hq_D with hq71 | hq14303
  · have hq_eq : q = 71 := (hp71.dvd_iff_eq hq_prime.ne_one).mp hq71 |>.symm
    subst hq_eq
    have hz : t * (14303 : ZMod D) = 0 := by
      obtain ⟨r, hr⟩ := hq_t
      rw [← ZMod.natCast_zmod_val t, hr]
      have hid : ((71 * r : ℕ) : ZMod D) * (14303 : ZMod D) = ((D * r : ℕ) : ZMod D) := by
        push_cast; rw [hD_cast]; ring
      rw [hid, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hz, AddChar.map_zero_eq_one, sub_self, mul_zero, zero_mul]
  · have hq_eq : q = 14303 := (hp14303.dvd_iff_eq hq_prime.ne_one).mp hq14303 |>.symm
    subst hq_eq
    have hz : t * (71 : ZMod D) = 0 := by
      obtain ⟨r, hr⟩ := hq_t
      rw [← ZMod.natCast_zmod_val t, hr]
      have hid : ((14303 * r : ℕ) : ZMod D) * (71 : ZMod D) = ((D * r : ℕ) : ZMod D) := by
        push_cast; rw [hD_cast]; ring
      rw [hid, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hz, AddChar.map_zero_eq_one, sub_self, zero_mul, zero_mul]

end Pillar2CycleFourierBarriers

/-! ## Pillar 3 — Infinite Strict Raney Family with `D^{1 - o(1)}` Cancellation -/

section Pillar3StrictRaneyCancellation

/-! ### 3.1 Infinitely many arbitrarily sharp upper approximations `0 < s - ℓ log₂ 3 < 1 / r` -/

private lemma log2_three_irrational (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (q : ℝ) * (Real.log 3 / Real.log 2) ≠ (p : ℝ) := by
  intro heq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2 := by
    have hmul := congrArg (· * Real.log 2) heq
    rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
    exact hmul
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

/-- For every `r ≥ 1` and threshold `L₀`, there exist `ℓ ≥ L₀` and `s` with
`3^ℓ < 2^s` and `2^{r s} < 2 · 3^{r ℓ}` (so `ceilS (r * ℓ) = r * s`). -/
private lemma exists_large_upper_convergent (r : ℕ) (hr : 1 ≤ r) (L₀ : ℕ) :
    ∃ ℓ s : ℕ, L₀ ≤ ℓ ∧ 3 ^ ℓ < 2 ^ s ∧ 2 ^ (r * s) < 2 * 3 ^ (r * ℓ) := by
  set α : ℝ := Real.log 3 / Real.log 2 with hα_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := div_pos hlog3 hlog2
  -- Pigeonhole on {0, ..., M} into M buckets of width 1/M with M = max r 2
  set M : ℕ := max r 2 with hM_def
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_ge_r : r ≤ M := le_max_left _ _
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
    dsimp only [bucket]
    omega
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨a₁, ha₁, a₂, ha₂, hne, hbeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- Order so k₁ < k₂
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
      dsimp only [bucket] at hb_eq
      omega
    have h1a := Int.floor_le ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h1b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h2a := Int.floor_le ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    have h2b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    rw [hfl_eq] at h1a h1b
    have hMδ : |(M : ℝ) * δ| < 1 := by
      rw [abs_lt]
      constructor <;> [nlinarith; nlinarith]
    rw [abs_mul, abs_of_pos hMR] at hMδ
    rw [lt_div_iff₀ hMR]; linarith
  set n : ℤ := ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ with hn_def
  have hdα : (d : ℝ) * α = (n : ℝ) + δ := by
    have hdR : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast Nat.cast_sub hlt_k.le
    rw [hdR, hn_def, hδ_def, Int.cast_sub]
    have h1 := Int.floor_add_fract ((k₁ : ℝ) * α)
    have h2 := Int.floor_add_fract ((k₂ : ℝ) * α)
    linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hdα
    exact log2_three_irrational n d hd_pos hdα
  -- Start at L₁ = max L₀ 1
  set L₁ : ℕ := max L₀ 1 with hL₁_def
  have hL₁_pos : 0 < L₁ := by omega
  set u₀ : ℝ := Int.fract ((L₁ : ℝ) * α) with hu₀_def
  have hu₀_pos : 0 < u₀ := by
    have hnn := Int.fract_nonneg ((L₁ : ℝ) * α)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hfl := Int.floor_add_fract ((L₁ : ℝ) * α)
    rw [← hu₀_def, ← h0, add_zero] at hfl
    exact log2_three_irrational ⌊(L₁ : ℝ) * α⌋ L₁ hL₁_pos hfl.symm
  have hu₀_lt1 : u₀ < 1 := Int.fract_lt_one _
  -- Construct ℓ ≥ L₁ and s : ℕ with 0 < s - ℓ α < 1 / M
  obtain ⟨ℓ, s, hℓ_ge, hlow, hhigh⟩ :
      ∃ ℓ s : ℕ, L₁ ≤ ℓ ∧ 0 < (s : ℝ) - (ℓ : ℝ) * α ∧ (s : ℝ) - (ℓ : ℝ) * α < 1 / (M : ℝ) := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · -- δ < 0: step down by δ' = -δ ∈ (0, 1/M)
      set δ' : ℝ := -δ with hδ'_def
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < 1 / (M : ℝ) := by
        rw [abs_of_neg hδ_neg] at hδ_abs; linarith
      set m : ℕ := ⌊u₀ / δ'⌋.toNat + 1 with hm_def
      have hm_fl_nn : 0 ≤ ⌊u₀ / δ'⌋ := Int.floor_nonneg.mpr (div_nonneg hu₀_pos.le hδ'_pos.le)
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (⌊u₀ / δ'⌋ : ℝ) := by
        have : m - 1 = ⌊u₀ / δ'⌋.toNat := by omega
        rw [this, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m - 1 : ℝ) * δ' ≤ u₀ := by
        have h1 : (⌊u₀ / δ'⌋ : ℝ) ≤ u₀ / δ' := Int.floor_le _
        have h2 : (m - 1 : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [h2, hm_cast]
        exact (le_div_iff₀ hδ'_pos).mp h1
      have hm_gt : u₀ < (m : ℝ) * δ' := by
        have h1 : u₀ / δ' < (⌊u₀ / δ'⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h2 : (m : ℝ) = (⌊u₀ / δ'⌋ : ℝ) + 1 := by
          have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          rw [this, hm_cast]
        rw [← h2] at h1
        exact (div_lt_iff₀ hδ'_pos).mp h1
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n
      have hdiff : (sZ : ℝ) - (ℓ : ℝ) * α = (m : ℝ) * δ' - u₀ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]
        push_cast
        rw [add_mul, mul_assoc, hdα]
        linarith
      have hsZ_pos : (0 : ℝ) < (sZ : ℝ) := by
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) hα_pos
        linarith
      have hsZ_nat : 0 < sZ := by exact_mod_cast hsZ_pos
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
    · -- δ > 0: step up by δ ∈ (0, 1/M)
      have hδ_lt : δ < 1 / (M : ℝ) := by
        rw [abs_of_pos hδ_pos] at hδ_abs; exact hδ_abs
      set m : ℕ := ⌊(1 - u₀) / δ⌋.toNat with hm_def
      have hm_fl_nn : 0 ≤ ⌊(1 - u₀) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hδ_pos.le)
      have hm_cast : (m : ℝ) = (⌊(1 - u₀) / δ⌋ : ℝ) := by
        rw [hm_def, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m : ℝ) * δ ≤ 1 - u₀ := by
        rw [hm_cast]; exact (le_div_iff₀ hδ_pos).mp (Int.floor_le _)
      have hm_gt : 1 - u₀ < ((m : ℝ) + 1) * δ := by
        rw [hm_cast]; exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one _)
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n + 1
      have hdiff : (sZ : ℝ) - (ℓ : ℝ) * α = 1 - u₀ - (m : ℝ) * δ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]
        push_cast
        rw [add_mul, mul_assoc, hdα]
        linarith
      have hdiff_pos : 0 < (sZ : ℝ) - (ℓ : ℝ) * α := by
        refine lt_of_le_of_ne (by linarith) fun h0 => ?_
        exact log2_three_irrational sZ ℓ (by omega) (by linarith)
      have hsZ_pos : (0 : ℝ) < (sZ : ℝ) := by
        have hℓpos : (0 : ℝ) < (ℓ : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) hα_pos
        linarith
      have hsZ_nat : 0 < sZ := by exact_mod_cast hsZ_pos
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc]; exact hdiff_pos
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
  have h1r : (s : ℝ) - (ℓ : ℝ) * α < 1 / (r : ℝ) := by
    have hMr : 1 / (M : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hr) (by exact_mod_cast hM_ge_r)
    linarith
  have h3lt2 : 3 ^ ℓ < 2 ^ s := by
    have hmul : (ℓ : ℝ) * Real.log 3 < (s : ℝ) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right hlow hlog2
      rw [zero_mul, sub_mul, hα_def, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at this
      linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  have h2lt3 : 2 ^ (r * s) < 2 * 3 ^ (r * ℓ) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hr_lt : (r : ℝ) * ((s : ℝ) - (ℓ : ℝ) * α) < 1 := by
      rwa [lt_div_iff₀ hrR, mul_comm] at h1r
    have hmul : ((r * s : ℕ) : ℝ) * Real.log 2 < Real.log 2 + ((r * ℓ : ℕ) : ℝ) * Real.log 3 := by
      have := mul_lt_mul_of_pos_right hr_lt hlog2
      rw [one_mul, mul_sub, sub_mul, hα_def] at this
      have hrew : (r : ℝ) * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
          ((r * ℓ : ℕ) : ℝ) * Real.log 3 := by
        push_cast; field_simp [hlog2.ne']
      rw [hrew] at this
      push_cast at this ⊢; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  exact ⟨ℓ, s, le_trans (le_max_left _ _) hℓ_ge, h3lt2, h2lt3⟩

/-! ### 3.2 Strong divisibility of `F_j = (U^j - V^j) / (U - V)` and rotation invariance of `redDenom` -/

/-- Lucas quotient `F_j(U, V) = ∑_{t < j} U^t V^{j - 1 - t} = (U^j - V^j) / (U - V)`. -/
def lucasQuot (U V j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range j, U ^ t * V ^ (j - 1 - t)

private lemma lucasQuot_mul_sub_int (U V j : ℕ) :
    ((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ) = (U : ℤ) ^ j - (V : ℤ) ^ j := by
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
      rw [show j - t = (j - 1 - t) + 1 by omega, pow_succ]
      ring
    rw [hsum]
    calc ((U : ℤ) - (V : ℤ)) * ((V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j)
        = (V : ℤ) * (((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ)) + ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by ring
      _ = (V : ℤ) * ((U : ℤ) ^ j - (V : ℤ) ^ j) + ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by rw [ih]
      _ = (U : ℤ) ^ (j + 1) - (V : ℤ) ^ (j + 1) := by rw [pow_succ, pow_succ]; ring

private lemma lucasQuot_mul_sub {U V : ℕ} (hVU : V ≤ U) (j : ℕ) :
    (U - V) * lucasQuot U V j = U ^ j - V ^ j := by
  have h1 := lucasQuot_mul_sub_int U V j
  have hle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU j
  have hcast : (((U - V) * lucasQuot U V j : ℕ) : ℤ) = ((U ^ j - V ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hVU, Nat.cast_sub hle]
    push_cast
    exact h1
  exact_mod_cast hcast

private lemma lucasQuot_mul_eq {U V : ℕ} (hVU : V < U) (p h : ℕ) :
    lucasQuot U V (p * h) = lucasQuot U V p * lucasQuot (U ^ p) (V ^ p) h := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < U - V by omega)
  rw [lucasQuot_mul_sub hVU.le (p * h), ← mul_assoc, lucasQuot_mul_sub hVU.le p,
    lucasQuot_mul_sub (Nat.pow_le_pow_left hVU.le p) h, ← pow_mul, ← pow_mul]

private lemma lucasQuot_coprime {U V p h : ℕ} (hVU : V < U)
    (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hUV : Nat.Coprime U V) (hph : Nat.Coprime p h) :
    Nat.Coprime (lucasQuot U V p) (lucasQuot U V h) := by
  refine Nat.coprime_of_dvd fun q hq hqp hqh => ?_
  have : Fact q.Prime := ⟨hq⟩
  have hqp_pow : q ∣ U ^ p - V ^ p := by
    rw [← lucasQuot_mul_sub hVU.le p]; exact dvd_mul_of_dvd_right hqp _
  have hqh_pow : q ∣ U ^ h - V ^ h := by
    rw [← lucasQuot_mul_sub hVU.le h]; exact dvd_mul_of_dvd_right hqh _
  have hqV : ¬ q ∣ V := by
    intro hdV
    have hV_le : V ^ p ≤ U ^ p := Nat.pow_le_pow_left hVU.le p
    have hdVp : q ∣ V ^ p := dvd_pow hdV (by omega)
    have hdUp : q ∣ U ^ p := by
      have := Nat.dvd_add hqp_pow hdVp
      rwa [Nat.sub_add_cancel hV_le] at this
    have hdU : q ∣ U := hq.dvd_of_dvd_pow hdUp
    have := Nat.dvd_gcd hdU hdV
    rw [hUV.gcd_eq_one] at this
    exact hq.not_dvd_one this
  have hqU : ¬ q ∣ U := by
    intro hdU
    have hV_le : V ^ p ≤ U ^ p := Nat.pow_le_pow_left hVU.le p
    have hdUp : q ∣ U ^ p := dvd_pow hdU (by omega)
    have hdVp : q ∣ V ^ p := by
      have hsub := Nat.dvd_sub hdUp hqp_pow
      rwa [Nat.sub_sub_self hV_le] at hsub
    have hdV : q ∣ V := hq.dvd_of_dvd_pow hdVp
    exact hqV hdV
  have hV0 : (V : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hU0 : (U : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  by_cases hUV_eq : (U : ZMod q) = (V : ZMod q)
  · have hFp_mod : ∀ j : ℕ, 1 ≤ j →
        (lucasQuot U V j : ZMod q) = (j : ZMod q) * (V : ZMod q) ^ (j - 1) := by
      intro j hj
      unfold lucasQuot
      push_cast
      have hterm : ∀ t ∈ Finset.range j, (U : ZMod q) ^ t * (V : ZMod q) ^ (j - 1 - t) =
          (V : ZMod q) ^ (j - 1) := by
        intro t ht
        have ht' := Finset.mem_range.mp ht
        rw [hUV_eq, ← pow_add, show t + (j - 1 - t) = j - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0p : (p : ZMod q) * (V : ZMod q) ^ (p - 1) = 0 := by
      rw [← hFp_mod p hp, ZMod.natCast_eq_zero_iff]; exact hqp
    have h0h : (h : ZMod q) * (V : ZMod q) ^ (h - 1) = 0 := by
      rw [← hFp_mod h hh, ZMod.natCast_eq_zero_iff]; exact hqh
    have hqp' : q ∣ p := by
      have := (mul_eq_zero.mp h0p).resolve_right (pow_ne_zero _ hV0)
      exact (ZMod.natCast_eq_zero_iff p q).mp this
    have hqh' : q ∣ h := by
      have := (mul_eq_zero.mp h0h).resolve_right (pow_ne_zero _ hV0)
      exact (ZMod.natCast_eq_zero_iff h q).mp this
    have := Nat.dvd_gcd hqp' hqh'
    rw [hph.gcd_eq_one] at this
    exact hq.not_dvd_one this
  · -- (U : ZMod q) ≠ (V : ZMod q), so w = U * V⁻¹ ≠ 1 has w^p = 1 and w^h = 1, contradiction
    let w : (ZMod q)ˣ := Units.mk0 ((U : ZMod q) * (V : ZMod q)⁻¹) (mul_ne_zero hU0 (inv_ne_zero hV0))
    have hUp_eq : (U : ZMod q) ^ p = (V : ZMod q) ^ p := by
      have hz : ((U ^ p - V ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqp_pow
      rw [Nat.cast_sub (Nat.pow_le_pow_left hVU.le p), Nat.cast_pow, Nat.cast_pow] at hz
      exact sub_eq_zero.mp hz
    have hUh_eq : (U : ZMod q) ^ h = (V : ZMod q) ^ h := by
      have hz : ((U ^ h - V ^ h : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqh_pow
      rw [Nat.cast_sub (Nat.pow_le_pow_left hVU.le h), Nat.cast_pow, Nat.cast_pow] at hz
      exact sub_eq_zero.mp hz
    have hwp : w ^ p = 1 := by
      apply Units.ext
      simp only [w, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow,
        hUp_eq, mul_inv_cancel₀ (pow_ne_zero p hV0)]
    have hwh : w ^ h = 1 := by
      apply Units.ext
      simp only [w, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow,
        hUh_eq, mul_inv_cancel₀ (pow_ne_zero h hV0)]
    have hord1 : orderOf w = 1 := by
      have hd1 : orderOf w ∣ p := orderOf_dvd_of_pow_eq_one hwp
      have hd2 : orderOf w ∣ h := orderOf_dvd_of_pow_eq_one hwh
      have hdg := Nat.dvd_gcd hd1 hd2
      rw [hph.gcd_eq_one] at hdg
      exact Nat.eq_one_of_dvd_one hdg
    have hw1 : w = 1 := orderOf_eq_one_iff.mp hord1
    have hval1 := congrArg Units.val hw1
    simp only [w, Units.val_mk0, Units.val_one] at hval1
    apply hUV_eq
    calc (U : ZMod q) = (U : ZMod q) * (V : ZMod q)⁻¹ * (V : ZMod q) := by
          rw [mul_assoc, inv_mul_cancel₀ hV0, mul_one]
      _ = 1 * (V : ZMod q) := by rw [hval1]
      _ = (V : ZMod q) := one_mul _

/-- Append formula for `cycQ`: `cycQ q (u ++ v) = q^{|v|} cycQ q u + 2^{sum u} cycQ q v`. -/
private lemma cycQ_append (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

/-- Rotation invariance of `redDenom 3 a` for any nonempty positive word `a`. -/
theorem redDenom_rotate (a : List ℕ) (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) (k : ℕ) :
    redDenom 3 (a.rotate k) = redDenom 3 a := by
  have hD_odd : Odd (cycD 3 a) := cycD_odd (by decide) ha hpos
  have hD_cop2 : Nat.Coprime (cycD 3 a).natAbs 2 := by
    have ho : Odd (cycD 3 a).natAbs := Int.natAbs_odd.mpr hD_odd
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
  have hD_cop3 : Nat.Coprime (cycD 3 a).natAbs 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    have h3Z : (3 : ℤ) ∣ cycD 3 a := Int.natCast_dvd.mpr h3
    have hKpos : 0 < a.length := List.length_pos_iff.mpr ha
    have h3K : (3 : ℤ) ∣ (3 : ℤ) ^ a.length := dvd_pow_self 3 hKpos.ne'
    have h2S : (3 : ℤ) ∣ (2 : ℤ) ^ a.sum := by
      have h := dvd_add h3Z h3K
      unfold cycD at h
      simpa using h
    have h2S_nat : 3 ∣ 2 ^ a.sum := by exact_mod_cast h2S
    have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2S_nat
    omega
  have hgcd_step : ∀ i : ℕ,
      Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs =
      Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs := by
    intro i
    obtain ⟨h, -, -, hrot⟩ := cycQ_rotation_step 3 a ha i
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs ∣
          (3 * cycQ 3 (a.rotate i)).natAbs := by
        have hd1 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            cycD 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            cycQ 3 (a.rotate (i + 1)) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            3 * cycQ 3 (a.rotate i) := by
          have e : 3 * cycQ 3 (a.rotate i) = 2 ^ h * cycQ 3 (a.rotate (i + 1)) - cycD 3 a := by
            linarith
          rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hd2 _) hd1
        exact Int.natCast_dvd.mp hd3
      rw [Int.natAbs_mul] at h1
      have hcop : Nat.Coprime (Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate (i + 1))).natAbs) 3 :=
        hD_cop3.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      exact hcop.dvd_of_dvd_mul_left h1
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs ∣
          (2 ^ h * cycQ 3 (a.rotate (i + 1))).natAbs := by
        have hd1 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            cycD 3 a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            cycQ 3 (a.rotate i) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            2 ^ h * cycQ 3 (a.rotate (i + 1)) := by
          rw [hrot]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) hd1
        exact Int.natCast_dvd.mp hd3
      rw [Int.natAbs_mul] at h1
      have hcop : Nat.Coprime (Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs) ((2 : ℤ) ^ h).natAbs := by
        have hc := (hD_cop2.coprime_dvd_left
          (Nat.gcd_dvd_left (cycD 3 a).natAbs (cycQ 3 (a.rotate i)).natAbs)).pow_right h
        simpa using hc
      exact hcop.dvd_of_dvd_mul_left h1
  have hgcd_all : Nat.gcd (cycD 3 a).natAbs (cycQ 3 (a.rotate k)).natAbs =
      Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs := by
    induction k with
    | zero => simp
    | succ k ih => rw [hgcd_step k, ih]
  unfold redDenom
  rw [cycD_rotate, hgcd_all]

/-! ### 3.3 The additive-rectangle interlaced strict Raney family -/

/-- The four 6-letter additive-rectangle prefixes with `Q_3 = 977, 1375, 1151, 1549`
(`977 + 1549 = 1375 + 1151 = 2526`). -/
def rectPrefix (dp dh : Bool) : List ℕ :=
  match dp, dh with
  | false, false => [1, 1, 2, 2, 1, 2]
  | true, false  => [2, 1, 1, 2, 2, 1]
  | false, true  => [2, 1, 1, 1, 2, 2]
  | true, true   => [1, 2, 2, 2, 1, 1]

/-- Certified additive rectangle identity `977 + 1549 = 1375 + 1151`. -/
theorem rectPrefix_additive_rectangle :
    cycQ 3 (rectPrefix false false) = 977 ∧
    cycQ 3 (rectPrefix true false) = 1375 ∧
    cycQ 3 (rectPrefix false true) = 1151 ∧
    cycQ 3 (rectPrefix true true) = 1549 ∧
    cycQ 3 (rectPrefix false false) + cycQ 3 (rectPrefix true true) =
      cycQ 3 (rectPrefix true false) + cycQ 3 (rectPrefix false true) := by
  decide

/-- Floor-increment suffix of length `ℓ - 6` and sum `s - 9`. -/
def floorSuffix (ell s : ℕ) : List ℕ :=
  (List.range (ell - 6)).map fun k =>
    (k + 1) * (s - 9) / (ell - 6) - k * (s - 9) / (ell - 6)

/-- Block `i` of length `ℓ` and sum `s` selected by `(p ∣ i, h ∣ i)`. -/
def interlacedBlock (ell s p h i : ℕ) : List ℕ :=
  rectPrefix (decide (i % p = 0)) (decide (i % h = 0)) ++ floorSuffix ell s

/-- Unrotated interlaced word of length `p * h * ℓ` and sum `p * h * s`. -/
def interlacedWord (ell s p h : ℕ) : List ℕ :=
  ((List.range (p * h)).map (interlacedBlock ell s p h)).flatten

/-- Strict Raney primitive word obtained by rotating `interlacedWord` to its unique discrepancy
maximum at position `4`. -/
def strictRaneyInterlaced (ell s p h : ℕ) : List ℕ :=
  (interlacedWord ell s p h).rotate 4

private lemma floorSuffix_take_sum {ell s : ℕ} :
    ∀ k ≤ ell - 6, ((floorSuffix ell s).take k).sum = k * (s - 9) / (ell - 6) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < (floorSuffix ell s).length := by simp [floorSuffix]; omega
    rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
    simp only [floorSuffix, List.getElem_map, List.getElem_range]
    have hmono : k * (s - 9) / (ell - 6) ≤ (k + 1) * (s - 9) / (ell - 6) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (s - 9) (Nat.le_succ k))
    omega

private lemma floorSuffix_specs {ell s : ℕ} (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) :
    (floorSuffix ell s).length = ell - 6 ∧
    (floorSuffix ell s).sum = s - 9 ∧
    (∀ v ∈ floorSuffix ell s, 1 ≤ v) := by
  refine ⟨by simp [floorSuffix], ?_, ?_⟩
  · have h := floorSuffix_take_sum (ell := ell) (s := s) (ell - 6) le_rfl
    rw [show (floorSuffix ell s).take (ell - 6) = floorSuffix ell s by
      exact List.take_of_length_le (by simp [floorSuffix])] at h
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · intro v hv
    simp only [floorSuffix, List.mem_map, List.mem_range] at hv
    obtain ⟨k, _, rfl⟩ := hv
    have h1 : k * (s - 9) + (ell - 6) ≤ (k + 1) * (s - 9) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (by omega) _
    have h2 : k * (s - 9) / (ell - 6) + 1 ≤ (k + 1) * (s - 9) / (ell - 6) := by
      have := Nat.div_le_div_right (c := ell - 6) h1
      rwa [Nat.add_div_right _ (by omega)] at this
    omega

private lemma interlacedBlock_specs {ell s p h : ℕ} (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) (i : ℕ) :
    (interlacedBlock ell s p h i).length = ell ∧
    (interlacedBlock ell s p h i).sum = s ∧
    (∀ v ∈ interlacedBlock ell s p h i, 1 ≤ v) := by
  obtain ⟨hfl, hfs, hfp⟩ := floorSuffix_specs hell hs
  have hpref : ∀ dp dh, (rectPrefix dp dh).length = 6 ∧ (rectPrefix dp dh).sum = 9 ∧
      (∀ v ∈ rectPrefix dp dh, 1 ≤ v) := by decide
  obtain ⟨hpl, hps, hpp⟩ := hpref (decide (i % p = 0)) (decide (i % h = 0))
  unfold interlacedBlock
  refine ⟨by rw [List.length_append, hpl, hfl]; omega,
    by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
  rcases List.mem_append.mp hv with h1 | h2
  · exact hpp v h1
  · exact hfp v h2

private lemma flatten_range_length (B : ℕ → List ℕ) (ell : ℕ)
    (hB : ∀ i, (B i).length = ell) (n : ℕ) :
    (((List.range n).map B).flatten).length = n * ell := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [hB k]; ring

private lemma flatten_range_sum (B : ℕ → List ℕ) (s : ℕ)
    (hB : ∀ i, (B i).sum = s) (n : ℕ) :
    (((List.range n).map B).flatten).sum = n * s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ih]
    simp [hB k]; ring

private lemma cycQ_flatten_uniform (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r : ℕ) :
    cycQ 3 (((List.range r).map B).flatten) =
      ∑ i ∈ Finset.range r, (3 ^ ell : ℤ) ^ (r - 1 - i) * (2 ^ s : ℤ) ^ i * cycQ 3 (B i) := by
  induction r with
  | zero => simp [cycQ]
  | succ r ih =>
    have hsum : (((List.range r).map B).flatten).sum = r * s :=
      flatten_range_sum B s (fun i => (hB i).2) r
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, cycQ_append, ih, (hB r).1, hsum, Finset.sum_range_succ,
      Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_comm r s, pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show r - i = (r - 1 - i) + 1 by omega, pow_succ]
    ring

private lemma flatten_take_sum (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r i j : ℕ) (hi : i < r) (hj : j ≤ ell) :
    ((((List.range r).map B).flatten).take (i * ell + j)).sum = i * s + ((B i).take j).sum := by
  have hsplit_range : List.range r = List.range i ++ (i :: (List.range (r - i - 1)).map (fun x => i + (x + 1))) := by
    have h1 : List.range r = List.range i ++ (List.range (r - i)).map (fun x => i + x) := by
      have : r = i + (r - i) := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [h1, show r - i = (r - i - 1) + 1 by omega, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, add_comm]
  have hlen_pre : (((List.range i).map B).flatten).length = i * ell :=
    flatten_range_length B ell (fun k => (hB k).1) i
  have hsum_pre : (((List.range i).map B).flatten).sum = i * s :=
    flatten_range_sum B s (fun k => (hB k).2) i
  rw [hsplit_range, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
    List.take_append, hlen_pre,
    List.take_of_length_le (by rw [hlen_pre]; omega),
    show i * ell + j - i * ell = j by omega,
    List.take_append_of_le_length (by rw [(hB i).1]; exact hj),
    List.sum_append, hsum_pre]

/-- Unique discrepancy maximum at position `4` of `interlacedWord ell s p h`, proving
`IsStrictRaney` and `IsPrimitiveWord` for `strictRaneyInterlaced ell s p h`. -/
private lemma strictRaneyInterlaced_raney_and_prim {ell s p h : ℕ}
    (hell : 7 ≤ ell) (hp : 2 ≤ p) (hh : 2 ≤ h) (hph : Nat.Coprime p h)
    (hlo : 3 * ell < 2 * s) (hhi : 3 * s < 5 * ell) :
    let a := strictRaneyInterlaced ell s p h
    a.length = p * h * ell ∧ a.sum = p * h * s ∧ (∀ v ∈ a, 1 ≤ v) ∧
    IsStrictRaney a ∧ IsPrimitiveWord a := by
  dsimp only
  have hs_ge : ell + 3 ≤ s := by omega
  have hB : ∀ i, (interlacedBlock ell s p h i).length = ell ∧
      (interlacedBlock ell s p h i).sum = s := fun i =>
    ⟨(interlacedBlock_specs hell hs_ge i).1, (interlacedBlock_specs hell hs_ge i).2.1⟩
  set r := p * h with hr_def
  have hr_pos : 1 ≤ r := by nlinarith
  set w := interlacedWord ell s p h with hw_def
  have hw_len : w.length = r * ell :=
    flatten_range_length (interlacedBlock ell s p h) ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s :=
    flatten_range_sum (interlacedBlock ell s p h) s (fun i => (hB i).2) r
  have hw_pos : ∀ v ∈ w, 1 ≤ v := by
    intro v hv
    simp only [w, interlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨l, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (interlacedBlock_specs hell hs_ge i).2.2 v hvl
  have hK_ge7 : 7 ≤ r * ell := by nlinarith
  -- Compute (w.take 4).sum = 7 (since block 0 has prefix [1, 2, 2, 2, 1, 1])
  have hw4 : (w.take 4).sum = 7 := by
    have h1 := flatten_take_sum (interlacedBlock ell s p h) ell s hB r 0 4 (by omega) (by omega)
    simp only [zero_mul, zero_add] at h1
    rw [hw_def, interlacedWord, h1]
    have h0 : interlacedBlock ell s p h 0 = [1, 2, 2, 2, 1, 1] ++ floorSuffix ell s := by
      simp [interlacedBlock, rectPrefix]
    rw [h0, List.take_append_of_le_length (by decide)]
    decide
  -- Main discrepancy inequality: for every m < r * ell with m ≠ 4,
  -- (r * ell) * (w.take m).sum - m * (r * s) < (r * ell) * 7 - 4 * (r * s)
  have hdisc : ∀ m < r * ell, m ≠ 4 →
      ((r * ell : ℤ) * ((w.take m).sum : ℤ) - (m : ℤ) * (r * s : ℤ)) <
        ((r * ell : ℤ) * 7 - 4 * (r * s : ℤ)) := by
    intro m hm hm4
    set i := m / ell with hi_def
    set j := m % ell with hj_def
    have hi_lt : i < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_lt : j < ell := Nat.mod_lt m (by omega)
    have hm_eq : m = i * ell + j := by rw [mul_comm, Nat.div_add_mod]
    have htake : (w.take m).sum = i * s + ((interlacedBlock ell s p h i).take j).sum := by
      rw [hm_eq]; exact flatten_take_sum (interlacedBlock ell s p h) ell s hB r i j hi_lt hj_lt.le
    -- Reduce to single-block discrepancy: ell * ((B i).take j).sum - j * s < ell * 7 - 4 * s
    have hblock : (ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ) <
        (ell : ℤ) * 7 - 4 * (s : ℤ) := by
      by_cases hj6 : j < 6
      · -- Prefix case j ∈ {0, 1, 2, 3, 4, 5}
        have htake_pref : (interlacedBlock ell s p h i).take j =
            (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).take j := by
          unfold interlacedBlock
          have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
            cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
          exact List.take_append_of_le_length (by omega)
        rw [htake_pref]
        by_cases hi0 : i = 0
        · rw [hi0] at hm_eq ⊢
          have hj4 : j ≠ 4 := by omega
          simp only [Nat.zero_mod, decide_true, rectPrefix]
          interval_cases j <;> first | exact absurd rfl hj4 | (simp; omega)
        · -- i > 0 and i < p * h with Coprime p h ⇒ ¬ (p ∣ i ∧ h ∣ i)
          have hnot_both : ¬ (i % p = 0 ∧ i % h = 0) := by
            rintro ⟨h1, h2⟩
            have hd1 : p ∣ i := Nat.dvd_of_mod_eq_zero h1
            have hd2 : h ∣ i := Nat.dvd_of_mod_eq_zero h2
            have hdph : p * h ∣ i := hph.mul_dvd_of_dvd_of_dvd hd1 hd2
            have hle : p * h ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdph
            rw [hr_def] at hi_lt
            omega
          cases hdp : decide (i % p = 0) <;> cases hdh : decide (i % h = 0)
          · -- (false, false): [1, 1, 2, 2, 1, 2]
            simp only [rectPrefix]
            interval_cases j <;> simp <;> omega
          · -- (false, true): [2, 1, 1, 1, 2, 2]
            simp only [rectPrefix]
            interval_cases j <;> simp <;> omega
          · -- (true, false): [2, 1, 1, 2, 2, 1]
            simp only [rectPrefix]
            interval_cases j <;> simp <;> omega
          · -- (true, true): impossible since i > 0
            exfalso; exact hnot_both ⟨of_decide_eq_true hdp, of_decide_eq_true hdh⟩
      · -- Suffix case 6 ≤ j < ell: discrepancy ≤ 0 < 7 * ell - 4 * s
        have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have hpsum : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 9 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have htake_suf : ((interlacedBlock ell s p h i).take j).sum =
            9 + (j - 6) * (s - 9) / (ell - 6) := by
          unfold interlacedBlock
          rw [List.take_append, List.take_of_length_le (by omega), hplen, List.sum_append, hpsum,
            floorSuffix_take_sum (j - 6) (by omega)]
        rw [htake_suf]
        -- Show ell * (9 + (j - 6) * (s - 9) / (ell - 6)) ≤ j * s
        have hle0 : ell * (9 + (j - 6) * (s - 9) / (ell - 6)) ≤ j * s := by
          have hdiv_le : (ell - 6) * ((j - 6) * (s - 9) / (ell - 6)) ≤ (j - 6) * (s - 9) :=
            Nat.mul_div_le _ _
          -- Multiply goal by (ell - 6) > 0:
          refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ell - 6 by omega)
          have h1 : (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6))) ≤
              (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) := by
            calc (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6)))
                = (ell - 6) * (ell * 9) + ell * ((ell - 6) * ((j - 6) * (s - 9) / (ell - 6))) := by ring
              _ ≤ (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left ell hdiv_le) _
          have h2 : (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) ≤ (ell - 6) * (j * s) := by
            -- Difference in ℤ is (ell - j) * (6 * s - 9 * ell) ≥ 0 since j < ell and 2*s > 3*ell!
            have hz : (((ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) : ℕ) : ℤ) ≤
                (((ell - 6) * (j * s) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ ell),
                Nat.cast_sub (by omega : 6 ≤ j), Nat.cast_sub (by omega : 9 ≤ s)]
              push_cast
              have hid : ((ell : ℤ) - 6) * ((j : ℤ) * s) -
                  (((ell : ℤ) - 6) * ((ell : ℤ) * 9) + (ell : ℤ) * (((j : ℤ) - 6) * ((s : ℤ) - 9))) =
                  ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) := by ring
              have hnn : 0 ≤ ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) :=
                mul_nonneg (by omega) (by omega)
              linarith
            exact_mod_cast hz
          exact le_trans h1 h2
        have hle0Z : (ell : ℤ) * (9 + (j - 6) * (s - 9) / (ell - 6) : ℕ) ≤ (j : ℤ) * (s : ℤ) := by
          exact_mod_cast hle0
        omega
    -- Multiply single-block inequality by r ≥ 1
    rw [htake, hm_eq]
    have hid1 : (r * ell : ℤ) * ((i * s + ((interlacedBlock ell s p h i).take j).sum : ℕ) : ℤ) -
        ((i * ell + j : ℕ) : ℤ) * (r * s : ℤ) =
        (r : ℤ) * ((ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ)) := by
      push_cast; ring
    have hid2 : (r * ell : ℤ) * 7 - 4 * (r * s : ℤ) = (r : ℤ) * ((ell : ℤ) * 7 - 4 * (s : ℤ)) := by ring
    rw [hid1, hid2]
    exact mul_lt_mul_of_pos_left hblock (by exact_mod_cast hr_pos)
  set a := w.rotate 4 with ha_def
  have ha_len : a.length = r * ell := by rw [ha_def, List.length_rotate, hw_len]
  have ha_sum : a.sum = r * s := by rw [ha_def, (List.rotate_perm w 4).sum_eq, hw_sum]
  have ha_pos : ∀ v ∈ a, 1 ≤ v := fun v hv => hw_pos v (List.mem_rotate.mp hv)
  have ha_strict : IsStrictRaney a := by
    intro t ht0 htK
    rw [ha_len] at htK ⊢
    rw [ha_sum]
    have hrot : a = w.drop 4 ++ w.take 4 := by
      rw [ha_def]; exact List.rotate_eq_drop_append_take (by rw [hw_len]; omega)
    have htake_a : ∀ u, u ≤ r * ell → (a.take u).sum =
        if u ≤ r * ell - 4 then (w.take (4 + u)).sum - 7
        else r * s - 7 + (w.take (u - (r * ell - 4))).sum := by
      intro u hu
      rw [hrot]
      have hdrop_len : (w.drop 4).length = r * ell - 4 := by rw [List.length_drop, hw_len]
      have hdrop_sum : (w.drop 4).sum = r * s - 7 := by
        have := List.sum_take_add_sum_drop w 4
        rw [hw4, hw_sum] at this; omega
      split_ifs with hle
      · rw [List.take_append_of_le_length (by rw [hdrop_len]; exact hle)]
        have hcat : w.take (4 + u) = w.take 4 ++ (w.drop 4).take u := by
          rw [List.take_add]
        have hs := congrArg List.sum hcat
        rw [List.sum_append, hw4] at hs
        omega
      · rw [List.take_append, List.take_of_length_le (by rw [hdrop_len]; omega), hdrop_len,
          List.take_take, Nat.min_eq_left (by omega), List.sum_append, hdrop_sum]
    rw [htake_a t htK.le]
    have h7le : 7 ≤ r * s := by nlinarith
    split_ifs with hle
    · have hw4_le : 7 ≤ (w.take (4 + t)).sum := by
        rw [List.take_add, List.sum_append, hw4]; omega
      by_cases h4t : 4 + t = r * ell
      · have hwt : (w.take (4 + t)).sum = r * s := by
          rw [h4t, ← hw_len, List.take_length, hw_sum]
        rw [hwt]
        have h0 := hdisc 0 (by omega) (by decide)
        simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero] at h0
        have hz : ((r * ell * (r * s - 7) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub h7le]
          push_cast
          have h4tZ : (4 : ℤ) + (t : ℤ) = (r : ℤ) * (ell : ℤ) := by exact_mod_cast h4t
          nlinarith
        exact_mod_cast hz
      · have hd := hdisc (4 + t) (by omega) (by omega)
        have hz : ((r * ell * ((w.take (4 + t)).sum - 7) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hw4_le]
          push_cast at hd ⊢
          linarith
        exact_mod_cast hz
    · set u := t - (r * ell - 4) with hu_def
      have hu_lt : u < 4 := by omega
      have hu_pos : 0 < u := by omega
      have hd := hdisc u (by omega) (by omega)
      have hz : ((r * ell * (r * s - 7 + (w.take u).sum) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h7le]
        have htZ : (t : ℤ) = (r : ℤ) * (ell : ℤ) - 4 + (u : ℤ) := by
          have : t + 4 = r * ell + u := by omega
          exact_mod_cast (by omega : (t : ℤ) = (r * ell : ℕ) - 4 + u)
        push_cast at hd ⊢
        rw [htZ]
        linarith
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
      rw [hrot] at e2
      rw [e2]
      have := List.sum_take_add_sum_drop a i
      rw [ha_sum] at this; omega
    have hmul : (r * ell) * ((a.take (r * ell - i)).sum + (a.take i).sum) <
        ((r * ell - i) + i) * (r * s) := by
      rw [mul_add, add_mul]; omega
    rw [h3, Nat.sub_add_cancel hiK.le] at hmul
    omega
  exact ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_prim⟩

/-- Exact denominator collapse: for `U = 2^s`, `V = 3^ℓ`, `V < U`, `gcd(p, h) = 1`,
`redDenom 3 (strictRaneyInterlaced ell s p h) ∣ (U - V) * lucasQuot U V p * lucasQuot U V h`. -/
private lemma strictRaneyInterlaced_denom_dvd {ell s p h : ℕ}
    (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) (hp : 2 ≤ p) (hh : 2 ≤ h) (hph : Nat.Coprime p h)
    (hVU : 3 ^ ell < 2 ^ s) :
    redDenom 3 (strictRaneyInterlaced ell s p h) ∣
      (2 ^ s - 3 ^ ell) * lucasQuot (2 ^ s) (3 ^ ell) p * lucasQuot (2 ^ s) (3 ^ ell) h := by
  set U := 2 ^ s with hU_def
  set V := 3 ^ ell with hV_def
  set r := p * h with hr_def
  set w := interlacedWord ell s p h with hw_def
  have hB : ∀ i, (interlacedBlock ell s p h i).length = ell ∧
      (interlacedBlock ell s p h i).sum = s := fun i =>
    ⟨(interlacedBlock_specs hell hs i).1, (interlacedBlock_specs hell hs i).2.1⟩
  have hw_len : w.length = r * ell :=
    flatten_range_length (interlacedBlock ell s p h) ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s :=
    flatten_range_sum (interlacedBlock ell s p h) s (fun i => (hB i).2) r
  have hw_pos : ∀ v ∈ w, 1 ≤ v := by
    intro v hv
    simp only [w, interlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨l, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (interlacedBlock_specs hell hs i).2.2 v hvl
  have hw_ne : w ≠ [] := by
    have hpos : 0 < w.length := by rw [hw_len, hr_def]; nlinarith
    exact List.ne_nil_of_length_pos hpos
  rw [strictRaneyInterlaced, redDenom_rotate w hw_ne hw_pos 4]
  -- Coprimality of F_p and F_h
  have hUV_cop : Nat.Coprime U V := (by decide : Nat.Coprime 2 3).pow s ell
  have hFpFh_cop : Nat.Coprime (lucasQuot U V p) (lucasQuot U V h) :=
    lucasQuot_coprime hVU (by omega) (by omega) hUV_cop hph
  have hFp_dvd : lucasQuot U V p ∣ lucasQuot U V r :=
    ⟨lucasQuot (U ^ p) (V ^ p) h, lucasQuot_mul_eq hVU p h⟩
  have hFh_dvd : lucasQuot U V h ∣ lucasQuot U V r := by
    rw [hr_def, mul_comm]
    exact ⟨lucasQuot (U ^ h) (V ^ h) p, lucasQuot_mul_eq hVU h p⟩
  have hprod_dvd : lucasQuot U V p * lucasQuot U V h ∣ lucasQuot U V r :=
    hFpFh_cop.mul_dvd_of_dvd_of_dvd hFp_dvd hFh_dvd
  set G := lucasQuot U V r / (lucasQuot U V p * lucasQuot U V h) with hG_def
  have hFr_eq : lucasQuot U V r = lucasQuot U V p * lucasQuot U V h * G :=
    (Nat.mul_div_cancel' hprod_dvd).symm
  -- Express cycD 3 w = (U - V) * F_p * F_h * G
  have hD_nat : (cycD 3 w).natAbs = (U - V) * lucasQuot U V p * lucasQuot U V h * G := by
    have hD_eq : cycD 3 w = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [hw_sum, hw_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    rw [hD_eq, Int.natAbs_natCast, ← lucasQuot_mul_sub hVU.le r, hFr_eq]
    ring
  -- Show G ∣ (cycQ 3 w).natAbs via the additive rectangle decomposition of cycQ 3 (interlacedBlock i)
  obtain ⟨hfl, hfs, _⟩ := floorSuffix_specs hell hs
  set Q0 : ℤ := 3 ^ (ell - 6) * 977 + 2 ^ 9 * cycQ 3 (floorSuffix ell s) with hQ0_def
  set cp : ℤ := 398 * 3 ^ (ell - 6) with hcp_def
  set ch : ℤ := 174 * 3 ^ (ell - 6) with hch_def
  have hQ_block : ∀ i : ℕ, cycQ 3 (interlacedBlock ell s p h i) =
      Q0 + (if i % p = 0 then cp else 0) + (if i % h = 0 then ch else 0) := by
    intro i
    unfold interlacedBlock
    rw [cycQ_append, hfl]
    have hpsum : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 9 := by
      cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
    rw [hpsum]
    obtain ⟨h00, h10, h01, h11, _⟩ := rectPrefix_additive_rectangle
    by_cases h1 : i % p = 0 <;> by_cases h2 : i % h = 0
    · simp only [h1, h2, decide_true, ↓reduceIte, h11, hQ0_def, hcp_def, hch_def]; ring
    · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h10, hQ0_def, hcp_def]; ring
    · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h01, hQ0_def, hch_def]; ring
    · simp only [h1, h2, decide_false, ↓reduceIte, h00, hQ0_def]; ring
  -- Evaluate the three geometric sums
  have hsum_all : ∑ i ∈ Finset.range r, (V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i = (lucasQuot U V r : ℤ) := by
    unfold lucasQuot
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_div : ∀ (a b : ℕ), 1 ≤ a → r = a * b →
      ∑ i ∈ Finset.range r, (V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i * (if i % a = 0 then (1 : ℤ) else 0) =
        (V : ℤ) ^ (a - 1) * (lucasQuot (U ^ a) (V ^ a) b : ℤ) := by
    intro a b ha hrb
    have h1 : ∀ i ∈ Finset.range r,
        (V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i * (if i % a = 0 then (1 : ℤ) else 0) =
          if i % a = 0 then (V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i else 0 := by
      intro i _; split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (Finset.range r).filter (fun i => i % a = 0) = (Finset.range b).image (fun m => a * m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hir, hmod⟩
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
        refine ⟨m, ?_, rfl⟩
        rw [hrb] at hir
        exact Nat.lt_of_mul_lt_mul_left hir
      · rintro ⟨m, hmb, rfl⟩
        exact ⟨by rw [hrb]; exact Nat.mul_lt_mul_of_pos_left hmb ha, Nat.mul_mod_right a m⟩
    rw [hfilt, Finset.sum_image (fun m₁ _ m₂ _ heq => Nat.eq_of_mul_eq_mul_left ha heq)]
    unfold lucasQuot
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have hexp : r - 1 - a * m = (a - 1) + a * (b - 1 - m) := by
      have : a * m + a ≤ a * b := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left a hm'
      rw [hrb, Nat.mul_sub, Nat.mul_sub, mul_one]
      omega
    rw [hexp, pow_add, pow_mul, pow_mul]
    ring
  have hQw_eq : cycQ 3 w =
      Q0 * (lucasQuot U V r : ℤ) +
      cp * ((V : ℤ) ^ (p - 1) * (lucasQuot (U ^ p) (V ^ p) h : ℤ)) +
      ch * ((V : ℤ) ^ (h - 1) * (lucasQuot (U ^ h) (V ^ h) p : ℤ)) := by
    dsimp only [w, interlacedWord]
    rw [cycQ_flatten_uniform (interlacedBlock ell s p h) ell s hB r]
    have hrew : ∀ i ∈ Finset.range r,
        ((3 : ℤ) ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ 3 (interlacedBlock ell s p h i) =
          Q0 * ((V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i) +
          cp * ((V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i * (if i % p = 0 then (1 : ℤ) else 0)) +
          ch * ((V : ℤ) ^ (r - 1 - i) * (U : ℤ) ^ i * (if i % h = 0 then (1 : ℤ) else 0)) := by
      intro i _
      rw [hQ_block i, hU_def, hV_def]
      push_cast
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_all, hsum_div p h (by omega) rfl, hsum_div h p (by omega) (mul_comm p h)]
  -- Each of the three Lucas quotients is divisible by G!
  have hG_dvd_Fr : G ∣ lucasQuot U V r := ⟨lucasQuot U V p * lucasQuot U V h, by rw [hFr_eq]; ring⟩
  have hG_dvd_Fh : G ∣ lucasQuot (U ^ p) (V ^ p) h := by
    have hFp_pos : 0 < lucasQuot U V p := by
      have : 0 < U ^ p - V ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
      rw [← lucasQuot_mul_sub hVU.le p] at this
      exact Nat.pos_of_mul_pos_left this
    refine ⟨lucasQuot U V h, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hFp_pos
    rw [← lucasQuot_mul_eq hVU p h, hFr_eq]; ring
  have hG_dvd_Fp : G ∣ lucasQuot (U ^ h) (V ^ h) p := by
    have hFh_pos : 0 < lucasQuot U V h := by
      have : 0 < U ^ h - V ^ h := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
      rw [← lucasQuot_mul_sub hVU.le h] at this
      exact Nat.pos_of_mul_pos_left this
    refine ⟨lucasQuot U V p, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hFh_pos
    rw [← lucasQuot_mul_eq hVU h p, mul_comm h p, ← hr_def, hFr_eq]; ring
  have hG_dvd_Q : G ∣ (cycQ 3 w).natAbs := by
    have hGZ : (G : ℤ) ∣ cycQ 3 w := by
      rw [hQw_eq]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hG_dvd_Fr) Q0
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hG_dvd_Fh) _) cp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hG_dvd_Fp) _) ch
    exact Int.natCast_dvd.mp hGZ
  have hG_dvd_D : G ∣ (cycD 3 w).natAbs :=
    ⟨(U - V) * lucasQuot U V p * lucasQuot U V h, by rw [hD_nat]; ring⟩
  have hG_dvd_g : G ∣ Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs := Nat.dvd_gcd hG_dvd_D hG_dvd_Q
  -- Since D = M * G and G ∣ gcd(D, Q) ∣ D, redDenom = D / gcd(D, Q) ∣ M!
  obtain ⟨c, hc⟩ := hG_dvd_g
  set M := (U - V) * lucasQuot U V p * lucasQuot U V h
  have hD_pos : 0 < (cycD 3 w).natAbs := by
    have h1 : 0 < U ^ r - V ^ r :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by rw [hr_def]; nlinarith))
    rw [← lucasQuot_mul_sub hVU.le r, hFr_eq] at h1
    rw [hD_nat]
    exact lt_of_lt_of_le h1 (le_of_eq (by dsimp only [M]; ring))
  have hG_pos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h0 | hpos
    · rw [h0, mul_zero] at hD_nat; omega
    · exact hpos
  have hc_pos : 0 < c := by
    have hg_pos : 0 < Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs :=
      Nat.gcd_pos_of_pos_left _ hD_pos
    rw [hc] at hg_pos
    exact Nat.pos_of_mul_pos_left hg_pos
  have hred_mul : redDenom 3 w * c = M := by
    apply Nat.eq_of_mul_eq_mul_right hG_pos
    calc redDenom 3 w * c * G = redDenom 3 w * (G * c) := by ring
      _ = redDenom 3 w * Nat.gcd (cycD 3 w).natAbs (cycQ 3 w).natAbs := by rw [← hc]
      _ = (cycD 3 w).natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      _ = M * G := hD_nat
  exact ⟨c, hred_mul.symm⟩

/-- **Infinite strict Raney `D^{1 - o(1)}`-cancellation family (`Moonshot #19` §3.3).**
For EVERY `ε > 0` and EVERY threshold `K₀ : ℕ`, there exist `K ≥ K₀` and a primitive, strict Raney
ceiling-corridor word `a` (`IsStrictRaney a`, `IsCorridorWord K a`, `IsPrimitiveWord a`,
`S = ceilS K`) such that:
1. `(redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε`, AND
2. `(cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)`. -/
theorem infinite_strict_raney_subexponential_denom_family :
    ∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
      IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧
      (0 < cycD 3 a) ∧
      (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧
      (cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
  intro ε hε K₀
  -- Pick coprime p = N, h = N + 1 with p + h ≤ ε * (p * h - 1)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / ε)
  set p : ℕ := max 2 N0 with hp_def
  set h : ℕ := p + 1 with hh_def
  set r : ℕ := p * h with hr_def
  have hp2 : 2 ≤ p := le_max_left _ _
  have hh2 : 2 ≤ h := by omega
  have hph : Nat.Coprime p h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  have hr_ge6 : 6 ≤ r := by nlinarith
  have hph_eps : ((p + h : ℕ) : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
    have hpR : (3 / ε) < (p : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    have h3 : (3 : ℝ) < ε * (p : ℝ) := by
      rw [mul_comm]; exact (div_lt_iff₀ hε).mp hpR
    have hph_le : (p + h : ℝ) ≤ 3 * (p : ℝ) := by
      have : p + h ≤ 3 * p := by omega
      exact_mod_cast this
    have hp2_le : (p : ℝ) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have : p * p ≤ r - 1 := by
        rw [hr_def, hh_def, mul_add, mul_one]; omega
      have hcast : ((p * p : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    calc ((p + h : ℕ) : ℝ) = (p : ℝ) + (h : ℝ) := by push_cast; rfl
      _ ≤ 3 * (p : ℝ) := hph_le
      _ ≤ (ε * (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right h3.le (by positivity)
      _ = ε * (p : ℝ) ^ 2 := by ring
      _ ≤ ε * ((r - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hp2_le hε.le
  -- Find sharp upper convergent (ℓ, s) with ℓ ≥ max 15 (max K₀ h)
  obtain ⟨ell, s, hell_ge, h3lt2, h2lt3⟩ :=
    exists_large_upper_convergent r (by omega) (max 15 (max K₀ h))
  have hell15 : 15 ≤ ell := le_trans (le_max_left _ _) hell_ge
  have hell_K0 : K₀ ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell_ge
  have hell_h : h ≤ ell := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hell_ge
  -- Deduce 2^s < 2 * 3^ℓ, 3 * ell < 2 * s, 3 * s < 5 * ell
  have h2s_lt : 2 ^ s < 2 * 3 ^ ell := by
    by_contra hge
    push Not at hge
    have h1 : (2 * 3 ^ ell) ^ r ≤ (2 ^ s) ^ r := Nat.pow_le_pow_left hge r
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at h1
    have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 * 3 ^ (r * ell) ≤ 2 ^ r * 3 ^ (r * ell) := Nat.mul_le_mul_right _ h2r
    omega
  have hlo : 3 * ell < 2 * s := by
    have h1 : 8 ^ ell < 9 ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 9 ^ ell < 4 ^ s := by
      have := Nat.pow_lt_pow_left h3lt2 (n := 2) (by decide)
      rwa [← pow_mul, ← pow_mul, mul_comm ell 2, mul_comm s 2, pow_mul, pow_mul] at this
    have h3 : 2 ^ (3 * ell) < 2 ^ (2 * s) := by
      rw [pow_mul, pow_mul]; exact lt_trans h1 h2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
  have hhi : 3 * s < 5 * ell := by
    have h1 : (2 ^ s) ^ 5 < (2 * 3 ^ ell) ^ 5 := Nat.pow_lt_pow_left h2s_lt (by decide)
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    have h243 : (3 ^ 5) ^ ell ≤ (2 ^ 8) ^ ell := Nat.pow_le_pow_left (by decide) ell
    rw [← pow_mul, ← pow_mul] at h243
    have h2 : 2 ^ (s * 5) < 2 ^ (5 + 8 * ell) := by
      rw [pow_add]
      calc 2 ^ (s * 5) < 2 ^ 5 * 3 ^ (ell * 5) := h1
        _ = 2 ^ 5 * 3 ^ (5 * ell) := by rw [mul_comm ell 5]
        _ ≤ 2 ^ 5 * 2 ^ (8 * ell) := Nat.mul_le_mul_left _ h243
    have h5s : s * 5 < 5 + 8 * ell := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  set K := r * ell with hK_def
  set S := r * s with hS_def
  have hK_ge : K₀ ≤ K := le_trans hell_K0 (Nat.le_mul_of_pos_left ell (by omega))
  have hceilS : ceilS K = S := by
    refine ceilS_unique (by rw [hK_def]; nlinarith) ?_ ?_
    · rw [hK_def, hS_def, mul_comm r ell, mul_comm r s, pow_mul 3 ell r, pow_mul 2 s r]
      exact Nat.pow_lt_pow_left h3lt2 (show r ≠ 0 by omega)
    · exact h2lt3
  set a := strictRaneyInterlaced ell s p h with ha_def
  obtain ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_prim⟩ :=
    strictRaneyInterlaced_raney_and_prim (by omega) hp2 hh2 hph hlo hhi
  have ha_corr : IsCorridorWord K a := ⟨ha_len, ha_pos, by rw [ha_sum, hceilS]⟩
  have hD_pos : 0 < cycD 3 a := by
    unfold cycD
    rw [ha_sum, ha_len, ← hr_def]
    have h1 : (3 : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (3 : ℤ) ell r, pow_mul (2 : ℤ) s r]
      exact_mod_cast Nat.pow_lt_pow_left h3lt2 (show r ≠ 0 by omega)
    linarith
  -- Upper bound on redDenom 3 a: ≤ U^(p + h)
  set U := 2 ^ s with hU_def
  set V := 3 ^ ell with hV_def
  have hred_dvd := strictRaneyInterlaced_denom_dvd (by omega) (by omega) hp2 hh2 hph h3lt2
  have hU_ge_h : h ≤ U := by
    have hs_gt_ell : ell < s := by omega
    have hlt2 : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  have hFh_le : lucasQuot U V h ≤ U ^ h := by
    unfold lucasQuot
    calc ∑ t ∈ Finset.range h, U ^ t * V ^ (h - 1 - t)
        ≤ ∑ _t ∈ Finset.range h, U ^ (h - 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          calc U ^ t * V ^ (h - 1 - t) ≤ U ^ t * U ^ (h - 1 - t) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3lt2.le _)
            _ = U ^ (t + (h - 1 - t)) := (pow_add U _ _).symm
            _ = U ^ (h - 1) := by congr 1; omega
      _ = h * U ^ (h - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ U * U ^ (h - 1) := Nat.mul_le_mul_right _ hU_ge_h
      _ = U ^ h := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hFp_sub : (U - V) * lucasQuot U V p ≤ U ^ p := by
    rw [lucasQuot_mul_sub h3lt2.le p]; exact Nat.sub_le _ _
  have hM_pos : 0 < (U - V) * lucasQuot U V p * lucasQuot U V h := by
    have h1 : 0 < U ^ p - V ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h3lt2 (by omega))
    have h2 : 0 < U ^ h - V ^ h := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h3lt2 (by omega))
    rw [← lucasQuot_mul_sub h3lt2.le p] at h1
    rw [← lucasQuot_mul_sub h3lt2.le h] at h2
    exact Nat.mul_pos h1 (Nat.pos_of_mul_pos_left h2)
  have hred_le : redDenom 3 a ≤ U ^ (p + h) := by
    calc redDenom 3 a ≤ (U - V) * lucasQuot U V p * lucasQuot U V h := Nat.le_of_dvd hM_pos hred_dvd
      _ ≤ U ^ p * U ^ h := Nat.mul_le_mul hFp_sub hFh_le
      _ = U ^ (p + h) := (pow_add U p h).symm
  -- Lower bound on cycD 3 a: ≥ U^(r - 1)
  have hD_ge : U ^ (r - 1) ≤ (cycD 3 a).natAbs := by
    have hD_nat : (cycD 3 a).natAbs = U ^ r - V ^ r := by
      have h1 : cycD 3 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
        unfold cycD
        rw [ha_sum, ha_len, ← hr_def, Nat.cast_sub (Nat.pow_le_pow_left h3lt2.le r), hU_def, hV_def]
        push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
      rw [h1, Int.natAbs_natCast]
    rw [hD_nat, ← lucasQuot_mul_sub h3lt2.le r]
    have h1 : 1 ≤ U - V := by omega
    have h2 : U ^ (r - 1) ≤ lucasQuot U V r := by
      unfold lucasQuot
      have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      simpa using Finset.single_le_sum (f := fun t => U ^ t * V ^ (r - 1 - t))
        (fun _ _ => Nat.zero_le _) hmem
    calc U ^ (r - 1) = 1 * U ^ (r - 1) := (one_mul _).symm
      _ ≤ (U - V) * lucasQuot U V r := Nat.mul_le_mul h1 h2
  -- Combine into (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε
  have hDR_eq : (cycD 3 a : ℝ) = ((cycD 3 a).natAbs : ℝ) := by
    have hZ : cycD 3 a = ((cycD 3 a).natAbs : ℤ) := (Int.natAbs_of_nonneg hD_pos.le).symm
    rw [hZ]
    simp
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by
    have : 1 ≤ U := Nat.one_le_pow s 2 (by decide)
    exact_mod_cast this
  have hU_pos : (0 : ℝ) < (U : ℝ) := by linarith
  have hred_rpow : (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε := by
    calc (redDenom 3 a : ℝ) ≤ ((U ^ (p + h) : ℕ) : ℝ) := by exact_mod_cast hred_le
      _ = (U : ℝ) ^ ((p + h : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (U : ℝ) ^ (ε * ((r - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hph_eps
      _ = ((U : ℝ) ^ ((r - 1 : ℕ) : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul hU_pos.le]
      _ = (((U ^ (r - 1) : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast, ← Nat.cast_pow]
      _ ≤ (cycD 3 a : ℝ) ^ ε := by
          rw [hDR_eq]
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD_ge) hε.le
  -- Deduce gcd(D, Q) ≥ D^(1 - ε)
  have hgcd_rpow : (cycD 3 a : ℝ) ^ (1 - ε) ≤
      (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
    have hD_posR : (0 : ℝ) < (cycD 3 a : ℝ) := by exact_mod_cast hD_pos
    have hprod_eq : (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) =
        (cycD 3 a : ℝ) := by
      rw [hDR_eq]
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (cycD 3 a).natAbs (cycQ 3 a).natAbs)
    have hred_pos : (0 : ℝ) < (redDenom 3 a : ℝ) := by
      have hg_le : Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs ≤ (cycD 3 a).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hD_pos.ne') (Nat.gcd_dvd_left _ _)
      have hg_pos : 0 < Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
        Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD_pos.ne')
      exact_mod_cast Nat.div_pos hg_le hg_pos
    have hsplit : (cycD 3 a : ℝ) = (cycD 3 a : ℝ) ^ ε * (cycD 3 a : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hD_posR, add_sub_cancel, Real.rpow_one]
    have hmul : (redDenom 3 a : ℝ) * (cycD 3 a : ℝ) ^ (1 - ε) ≤
        (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
      conv_rhs => rw [hprod_eq, hsplit]
      exact mul_le_mul_of_nonneg_right hred_rpow (by positivity)
    exact le_of_mul_le_mul_left hmul hred_pos
  exact ⟨K, hK_ge, a, ha_strict, ha_corr, ha_prim, hD_pos, hred_rpow, hgcd_rpow⟩

/-- **Permanent refutation of every uniform positive-proportion height lower bound `log b ≥ c · K`.** -/
theorem refutes_uniform_positive_proportion_height_bound (c : ℝ) (hc : 0 < c) :
    ¬ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ a : List ℕ,
      IsStrictRaney a → IsCorridorWord K a → IsPrimitiveWord a →
        c * (K : ℝ) ≤ Real.log (redDenom 3 a : ℝ) := by
  rintro ⟨K₀, hbound⟩
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set ε : ℝ := c / (2 * Real.log 4) with hε_def
  have hε_pos : 0 < ε := div_pos hc (by positivity)
  obtain ⟨K, hK_ge, a, ha_strict, ha_corr, ha_prim, hD_pos, hred_le, _⟩ :=
    infinite_strict_raney_subexponential_denom_family ε hε_pos (max K₀ 3)
  have hK3 : 3 ≤ K := le_trans (le_max_right _ _) hK_ge
  have hK0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
  have hlow := hbound K hK0 a ha_strict ha_corr ha_prim
  have hD_lt_4K : (cycD 3 a : ℝ) < (4 : ℝ) ^ K := by
    have h1 : cycD 3 a < (2 : ℤ) ^ ceilS K := by
      unfold cycD
      rw [ha_corr.2.2, ha_corr.1]
      have h3p : (0 : ℤ) < 3 ^ K := by positivity
      linarith
    have h2 : 2 ^ ceilS K < 2 * 3 ^ K := (ceilS_spec (by omega : 1 ≤ K)).2
    have h3_all : ∀ k : ℕ, 3 ≤ k → 2 * 3 ^ k ≤ 4 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
          _ ≤ 4 * 4 ^ k := Nat.mul_le_mul (by decide) ih
          _ = 4 ^ (k + 1) := by ring
    have h3 : 2 * 3 ^ K ≤ 4 ^ K := h3_all K hK3
    have hnat : cycD 3 a < (4 : ℤ) ^ K := by
      have h2Z : (2 : ℤ) ^ ceilS K < 2 * 3 ^ K := by exact_mod_cast h2
      have h3Z : (2 : ℤ) * 3 ^ K ≤ 4 ^ K := by exact_mod_cast h3
      linarith
    exact_mod_cast hnat
  have hred_pos : (0 : ℝ) < (redDenom 3 a : ℝ) := by
    have hg_le : Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs ≤ (cycD 3 a).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD_pos.ne') (Nat.gcd_dvd_left _ _)
    have hg_pos : 0 < Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs :=
      Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD_pos.ne')
    exact_mod_cast Nat.div_pos hg_le hg_pos
  have hD_posR : (0 : ℝ) < (cycD 3 a : ℝ) := by exact_mod_cast hD_pos
  have hlog_red : Real.log (redDenom 3 a : ℝ) < c * (K : ℝ) := by
    calc Real.log (redDenom 3 a : ℝ)
        ≤ Real.log ((cycD 3 a : ℝ) ^ ε) := Real.log_le_log hred_pos hred_le
      _ = ε * Real.log (cycD 3 a : ℝ) := Real.log_rpow hD_posR ε
      _ < ε * Real.log ((4 : ℝ) ^ K) :=
          mul_lt_mul_of_pos_left (Real.log_lt_log hD_posR hD_lt_4K) hε_pos
      _ = ε * ((K : ℝ) * Real.log 4) := by rw [Real.log_pow]
      _ = (c / 2) * (K : ℝ) := by rw [hε_def]; field_simp [hlog4.ne']
      _ < c * (K : ℝ) := by
          have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          nlinarith
  linarith

end Pillar3StrictRaneyCancellation

/-! ## Wave 39B Master Capstone -/

/-- Master capstone packaging all three Wave 39B pillars. -/
theorem wave39b_master :
    (Collatz.iter 5 121 = 137 ∧ Collatz.iter 5 137 = 155 ∧ Collatz.iter 5 155 = 175) ∧
    (∀ b : ℕ → Bool, (∃ t, b t = true) →
      (RealizesNineEighths b ↔
        Tendsto (fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L) atTop (nhds 0))) ∧
    ((9999 : ℝ) / 10000 < Real.logb 2 ((2 : ℝ) ^ 12 - 2) / 12) ∧
    (∀ (D : ℕ) (hD1 : 1 < D), Nat.Coprime D 6 →
      have : NeZero D := ⟨by omega⟩
      ∃ A B : Finset (ZMod D), A.card = B.card ∧ (0 : ZMod D) ∈ A ∧ (0 : ZMod D) ∉ B ∧
        (∀ t : ZMod D, 1 < Nat.gcd t.val D → expSum D A id t = expSum D B id t) ∧
        (∀ t : ZMod D, ‖expSum D A id t‖ = ‖expSum D B id t‖)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
      IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧
      0 < cycD 3 a ∧ (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧
      (cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)) :=
  ⟨⟨nine_eighths_zero_innovation_witness_121.1,
    nine_eighths_zero_innovation_witness_121.2.1,
    nine_eighths_zero_innovation_witness_121.2.2.1⟩,
   fun _ hb => realizable_nine_eighths_iff_column_residue_little_o hb,
   full_dimension_bounded_run_nine_eighths_exclusion.2.2.2.2.2,
   all_proper_conductors_and_magnitudes_reflection_barrier,
   infinite_strict_raney_subexponential_denom_family⟩

end Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers

/-! ### EOF Axiom Audit (every public theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.nine_eighths_innovation_identity
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.nine_eighths_zero_innovation_witness_121
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.colResidue_lt
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.colResidue_spec
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.colResidue_congr_colCount
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.colResidue_perm_invariant
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.realizesNineEighths_ge_seven
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.realizesNineEighths_colResidue_bound
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.all_word_18_row_arithmetic_dichotomy
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.realizable_nine_eighths_iff_column_residue_little_o
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.full_dimension_bounded_run_nine_eighths_exclusion
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.blockAvgExpSum_second_moment_ge
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.blockAvgExpSum_fourth_moment_le
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.blockAvgExpSum_l1_lower
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.signed_block_averaging_exponential_barrier
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.bgk_trivial_mode_invariance_barrier
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.all_proper_conductors_and_magnitudes_reflection_barrier
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.cycle187_conductor_reflection_witness
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.redDenom_rotate
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.rectPrefix_additive_rectangle
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.infinite_strict_raney_subexponential_denom_family
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.refutes_uniform_positive_proportion_height_bound
#print axioms Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers.wave39b_master
