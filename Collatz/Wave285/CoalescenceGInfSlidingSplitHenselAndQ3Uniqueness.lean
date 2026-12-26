import Collatz.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Wave 285: Unconditional Natural-Density-1 Synchronous Coalescence, `G_∞` Classification,
# Universal Sliding-Split Character-Sum Bounds, Exact Bitwise Hensel Polynomial Uniformity,
# and Complete `q = 3` Uniqueness Theorems

This module formally verifies ten public theorems across three pillars in Lean 4.36.0 with
complete kernel-checked proofs depending solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 — Coalescence, `G_∞` Classification, & `q = 3` Coalescence Uniqueness:**
   - `theorem_previsible_lazy_ssrw_and_exact_sign_involution`
   - `theorem_foster_lyapunov_uniform_coalescence_rate`
   - `theorem_natural_density_one_synchronous_mtuple_and_growing_block_coalescence_on_frozen_iter`
   - `theorem_ginf_affine_coalescence_classification_and_mod_m_equidistribution`
   - `theorem_q_equals_3_uniqueness_for_algebraic_coalescence`

2. **Pillar 2 — Universal Sliding-Split Character-Sum Bounds & Exact Bitwise Hensel Uniformity:**
   - `theorem_universal_sliding_split_character_sum_bound`
   - `theorem_factorized_sliding_split_character_sum_bound`
   - `theorem_bitwise_hensel_exact_bernoulli_polynomial_tails`

3. **Pillar 3 — Complete `q = 3` Uniqueness for `L^p(ℤ_q)` Integrability & `L^∞` Sandwich:**
   - `theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup`
   - `theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp`
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave285

open scoped BigOperators Classical

/-! ============================================================================================
## CORE COMPRESSED `qx + b` DEFINITIONS
============================================================================================ -/

/-- Parity indicator `0` (even) or `1` (odd) on `ℤ`. -/
def isOddBit (x : ℤ) : ℕ :=
  if x % 2 = 0 then 0 else 1

/-- Compressed `q * x + b` map on `ℤ`. -/
def T_qb (q : ℕ) (b : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (q * x + b) / 2

/-- Compressed `3x + 1` map on `ℤ`. -/
def T_plus (x : ℤ) : ℤ := T_qb 3 1 x

/-- Compressed `3x - 1` map on `ℤ`. -/
def T_minus (x : ℤ) : ℤ := T_qb 3 (-1) x

/-- Odd-step count over the first `L` compressed steps of `T_qb q b`. -/
def K_qb (q : ℕ) (b : ℤ) (L : ℕ) (x : ℤ) : ℕ :=
  ∑ j ∈ Finset.range L, isOddBit ((T_qb q b)^[j] x)

/-- Odd-step count for `T_plus`. -/
def K_plus (L : ℕ) (x : ℤ) : ℕ := K_qb 3 1 L x

/-- Odd-step count for `T_minus`. -/
def K_minus (L : ℕ) (x : ℤ) : ℕ := K_qb 3 (-1) L x

/-- The `j`-th compressed parity bit of `T_plus`. -/
def w_plus (j : ℕ) (x : ℤ) : ℕ := isOddBit (T_plus^[j] x)

/-- Horizon-`L` algebraic coalescence predicate for `(r, r + δ)` under `T_qb q b`. -/
def coalPred_qb (q : ℕ) (b : ℤ) (δ : ℤ) (L : ℕ) (r : ℤ) : Prop :=
  K_qb q b L r = K_qb q b L (r + δ) ∧ (T_qb q b)^[L] r = (T_qb q b)^[L] (r + δ)

/-- Horizon-`L` algebraic coalescence density `c_{q,b}^{(δ)}(L)` on `Fin (2 ^ L)`. -/
noncomputable def c_qb (q : ℕ) (b : ℤ) (δ : ℤ) (L : ℕ) : ℝ :=
  (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb q b δ L (r : ℤ))).card : ℝ) /
    (2 ^ L : ℝ)

/-- Algebraic coalescence density `c_+^{(δ)}(L)` for `3x + 1`. -/
noncomputable def c_plus (δ : ℤ) (L : ℕ) : ℝ := c_qb 3 1 δ L

/-- Algebraic coalescence density `c_-^{(δ)}(L)` for `3x - 1`. -/
noncomputable def c_minus (δ : ℤ) (L : ℕ) : ℝ := c_qb 3 (-1) δ L

/-! ============================================================================================
## CORE ALGEBRAIC RIGIDITY & MEASURE-PRESERVATION LEMMAS FOR `T_qb` / `T_plus`
============================================================================================ -/

private lemma isOddBit_add_two_mul (k r : ℤ) : isOddBit (2 * k + r) = isOddBit r := by
  unfold isOddBit
  have : (2 * k + r) % 2 = r % 2 := by omega
  rw [this]

private lemma isOddBit_lt_two (x : ℤ) : isOddBit x < 2 := by
  unfold isOddBit; split_ifs <;> omega

private lemma T_qb_add_two_mul {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (k r : ℤ) :
    T_qb q b (2 * k + r) = (q : ℤ) ^ (isOddBit r) * k + T_qb q b r := by
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨b', rfl⟩ := hb
  unfold T_qb isOddBit
  have hmod : (2 * k + r) % 2 = r % 2 := by omega
  rw [hmod]
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte, pow_zero, one_mul]
    omega
  · simp only [hr, ↓reduceIte, pow_one]
    push_cast
    have hr1 : r % 2 = 1 := by omega
    have hmul : ((2 * (q' : ℤ) + 1) * (2 * k + r) + (2 * b' + 1)) =
        2 * ((2 * (q' : ℤ) + 1) * k) + ((2 * (q' : ℤ) + 1) * r + (2 * b' + 1)) := by ring
    rw [hmul]
    omega

private lemma K_qb_succ (q : ℕ) (b : ℤ) (L : ℕ) (x : ℤ) :
    K_qb q b (L + 1) x = K_qb q b L x + isOddBit ((T_qb q b)^[L] x) := by
  unfold K_qb
  rw [Finset.sum_range_succ]

private lemma K_qb_add (q : ℕ) (b : ℤ) (a c : ℕ) (x : ℤ) :
    K_qb q b (a + c) x = K_qb q b a x + K_qb q b c ((T_qb q b)^[a] x) := by
  induction c with
  | zero => simp [K_qb]
  | succ c ih =>
    rw [← Nat.add_assoc, K_qb_succ, K_qb_succ, ih, add_comm a c, Function.iterate_add_apply, add_assoc]

private lemma T_qb_iterate_linear {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (L : ℕ) (k r : ℤ) :
    K_qb q b L (2 ^ L * k + r) = K_qb q b L r ∧
    (T_qb q b)^[L] (2 ^ L * k + r) = (q : ℤ) ^ (K_qb q b L r) * k + (T_qb q b)^[L] r := by
  induction L generalizing k with
  | zero => simp [K_qb]
  | succ L ih =>
    have hsplit : (2 : ℤ) ^ (L + 1) * k + r = 2 ^ L * (2 * k) + r := by rw [pow_succ]; ring
    obtain ⟨hK, hT⟩ := ih (2 * k)
    rw [K_qb_succ, K_qb_succ, hsplit, hK, Function.iterate_succ_apply', Function.iterate_succ_apply', hT]
    have hmul : (q : ℤ) ^ K_qb q b L r * (2 * k) = 2 * ((q : ℤ) ^ K_qb q b L r * k) := by ring
    rw [hmul, isOddBit_add_two_mul, T_qb_add_two_mul hq hb]
    refine ⟨rfl, ?_⟩
    rw [pow_add]; ring

private lemma T_plus_iterate_linear (L : ℕ) (k r : ℤ) :
    K_plus L (2 ^ L * k + r) = K_plus L r ∧
    T_plus^[L] (2 ^ L * k + r) = 3 ^ (K_plus L r) * k + T_plus^[L] r :=
  T_qb_iterate_linear ⟨1, rfl⟩ ⟨0, rfl⟩ L k r

private lemma w_plus_periodic {j L : ℕ} (hj : j < L) (k r : ℤ) :
    w_plus j (2 ^ L * k + r) = w_plus j r := by
  have hpow : (2 : ℤ) ^ L * k + r = 2 ^ j * (2 ^ (L - j) * k) + r := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hj.le]
  unfold w_plus
  rw [hpow, (T_plus_iterate_linear j (2 ^ (L - j) * k) r).2]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L - j ≠ 0)
  rw [hm, pow_succ']
  have h2 : (3 : ℤ) ^ K_plus j r * (2 * 2 ^ m * k) = 2 * (3 ^ K_plus j r * 2 ^ m * k) := by ring
  rw [h2, isOddBit_add_two_mul]

private lemma w_plus_modEq {j L : ℕ} (hj : j < L) {x y : ℤ}
    (hxy : x % (2 ^ L : ℤ) = y % (2 ^ L : ℤ)) :
    w_plus j x = w_plus j y := by
  have hx : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L := by
    linarith [Int.mul_ediv_add_emod x (2 ^ L : ℤ)]
  have hy : y = 2 ^ L * (y / 2 ^ L) + y % 2 ^ L := by
    linarith [Int.mul_ediv_add_emod y (2 ^ L : ℤ)]
  rw [hx, hy, w_plus_periodic hj, w_plus_periodic hj, hxy]

private lemma T_plus_mod_shift (m k : ℕ) (x y : ℤ)
    (hxy : x % (2 ^ (m + k) : ℤ) = y % (2 ^ (m + k) : ℤ)) :
    T_plus^[m] x % (2 ^ k : ℤ) = T_plus^[m] y % (2 ^ k : ℤ) := by
  have hmod : ∀ z : ℤ, T_plus^[m] z % (2 ^ k : ℤ) = T_plus^[m] (z % (2 ^ (m + k) : ℤ)) % (2 ^ k : ℤ) := by
    intro z
    have hz : z = 2 ^ m * (2 ^ k * (z / 2 ^ (m + k))) + z % 2 ^ (m + k) := by
      have := Int.mul_ediv_add_emod z (2 ^ (m + k) : ℤ)
      rw [pow_add] at this ⊢; linarith
    conv_lhs => rw [hz, (T_plus_iterate_linear m _ _).2]
    have hmul : 3 ^ K_plus m (z % 2 ^ (m + k)) * (2 ^ k * (z / 2 ^ (m + k))) =
        2 ^ k * (3 ^ K_plus m (z % 2 ^ (m + k)) * (z / 2 ^ (m + k))) := by ring
    rw [hmul, Int.mul_add_emod_self_left]
  rw [hmod x, hmod y, hxy]

private lemma isUnit_three_zmod_two_pow (t : ℕ) : IsUnit (3 : ZMod (2 ^ t)) := by
  have hcop : Nat.Coprime 3 (2 ^ t) := (by decide : Nat.Coprime 3 2).pow_right t
  simpa using (ZMod.isUnit_iff_coprime 3 (2 ^ t)).mpr hcop

private lemma isUnit_of_odd_zmod_two_pow {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : n % 2 = 1) :
    IsUnit (n : ZMod (2 ^ m)) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_two_right, Nat.odd_iff]
  exact hn

private lemma unit_two_pow_val_odd {m : ℕ} (hm : 1 ≤ m) (x : (ZMod (2 ^ m))ˣ) :
    x.val.val % 2 = 1 := by
  have hu : Nat.Coprime x.val.val (2 ^ m) :=
    (ZMod.isUnit_iff_coprime x.val.val (2 ^ m)).mp (by simp)
  have h2 : Nat.Coprime x.val.val 2 := (Nat.coprime_pow_right_iff (by omega : 0 < m) x.val.val 2).mp hu
  exact Nat.odd_iff.mp (Nat.coprime_two_right.mp h2)

private lemma zmod_intCast_mod_eq {m : ℕ} [NeZero m] (x : ℤ) :
    x % (m : ℤ) = ((x : ZMod m).val : ℤ) % (m : ℤ) := by
  have hv : ((x : ZMod m).val : ZMod m) = (x : ZMod m) := ZMod.natCast_zmod_val _
  have h0 : (((x - ((x : ZMod m).val : ℤ)) : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, hv, sub_self]
  have hdvd : (m : ℤ) ∣ (x - ((x : ZMod m).val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  obtain ⟨k, hk⟩ := hdvd
  have hx : x = (m : ℤ) * k + ((x : ZMod m).val : ℤ) := by linarith
  conv_lhs => rw [hx, Int.mul_add_emod_self_left]

private lemma zmod_eq_of_mod_eq {m : ℕ} (a b : ℤ) (h : a % (m : ℤ) = b % (m : ℤ)) :
    (a : ZMod m) = (b : ZMod m) := by
  have hdvd : (m : ℤ) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, h, sub_self]; simp)
  exact sub_eq_zero.mp (by rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd)

private lemma two_pow_ne_zero_complex (k : ℕ) : (2 ^ k : ℂ) ≠ 0 :=
  pow_ne_zero k (by norm_num)

private lemma T_plus_step_zmod_bij_odd (t : ℕ) :
    ∀ y : ZMod (2 ^ t),
      ((Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
        (fun x => x.val % 2 = 1 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y)).card = 1 := by
  intro y
  have h2t : 0 < 2 ^ t := pow_pos (by omega) t
  have h2t1 : 0 < 2 ^ (t + 1) := pow_pos (by omega) (t + 1)
  have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt h2t⟩
  have : NeZero (2 ^ (t + 1)) := ⟨Nat.ne_of_gt h2t1⟩
  -- For odd x = 2 * a + 1 (a < 2^t), T_plus (2 * a + 1) = 3 * a + 2.
  -- Since 3 is a unit in ZMod (2^t), 3 * a + 2 = y has a unique solution a ∈ ZMod (2^t)!
  have h3u : IsUnit (3 : ZMod (2 ^ t)) := isUnit_three_zmod_two_pow t
  let a0 : ZMod (2 ^ t) := (3 : ZMod (2 ^ t))⁻¹ * (y - 2)
  let x0 : ZMod (2 ^ (t + 1)) := ((2 * a0.val + 1 : ℕ) : ZMod (2 ^ (t + 1)))
  have hx0_lt : 2 * a0.val + 1 < 2 ^ (t + 1) := by
    have ha : a0.val < 2 ^ t := ZMod.val_lt a0
    rw [pow_succ']; omega
  have hx0_val : x0.val = 2 * a0.val + 1 := ZMod.val_natCast_of_lt hx0_lt
  have h3inv : (3 : ZMod (2 ^ t)) * (3 : ZMod (2 ^ t))⁻¹ = 1 := ZMod.mul_inv_of_unit 3 h3u
  have hfilter : (Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
      (fun x => x.val % 2 = 1 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y) = {x0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hodd, hT⟩
      have hT_eq : T_plus (x.val : ℤ) = (3 * (x.val / 2 : ℕ) + 2 : ℕ) := by
        unfold T_plus T_qb
        have hmod : (x.val : ℤ) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        omega
      rw [hT_eq, Int.cast_natCast] at hT
      have ha_eq : ((x.val / 2 : ℕ) : ZMod (2 ^ t)) = a0 := by
        have h1 : (3 : ZMod (2 ^ t)) * ((x.val / 2 : ℕ) : ZMod (2 ^ t)) = y - 2 := by
          push_cast at hT; linear_combination hT
        calc ((x.val / 2 : ℕ) : ZMod (2 ^ t))
            = (3 : ZMod (2 ^ t))⁻¹ * ((3 : ZMod (2 ^ t)) * ((x.val / 2 : ℕ) : ZMod (2 ^ t))) := by
              rw [← mul_assoc, mul_comm (3 : ZMod (2 ^ t))⁻¹, h3inv, one_mul]
          _ = a0 := by rw [h1]
      have hdiv_lt : x.val / 2 < 2 ^ t := by
        have hxlt : x.val < 2 * 2 ^ t := by rw [← pow_succ']; exact ZMod.val_lt x
        omega
      have hval_eq : x.val / 2 = a0.val := by
        have := congr_arg ZMod.val ha_eq
        rwa [ZMod.val_natCast_of_lt hdiv_lt] at this
      have hx_eq : x.val = 2 * a0.val + 1 := by omega
      rw [← ZMod.natCast_zmod_val x, hx_eq]
    · rintro rfl
      refine ⟨by rw [hx0_val]; omega, ?_⟩
      have hT_eq : T_plus (x0.val : ℤ) = (3 * a0.val + 2 : ℕ) := by
        rw [hx0_val]; unfold T_plus T_qb
        have hmod : ((2 * a0.val + 1 : ℕ) : ℤ) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        omega
      rw [hT_eq, Int.cast_natCast]
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp only [a0]
      rw [← mul_assoc, h3inv, one_mul]
      ring
  rw [hfilter, Finset.card_singleton]

private lemma T_plus_step_zmod_bij_even (t : ℕ) :
    ∀ y : ZMod (2 ^ t),
      ((Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
        (fun x => x.val % 2 = 0 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y)).card = 1 := by
  intro y
  have h2t : 0 < 2 ^ t := pow_pos (by omega) t
  have h2t1 : 0 < 2 ^ (t + 1) := pow_pos (by omega) (t + 1)
  have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt h2t⟩
  have : NeZero (2 ^ (t + 1)) := ⟨Nat.ne_of_gt h2t1⟩
  let x0 : ZMod (2 ^ (t + 1)) := ((2 * y.val : ℕ) : ZMod (2 ^ (t + 1)))
  have hx0_lt : 2 * y.val < 2 ^ (t + 1) := by
    have hy : y.val < 2 ^ t := ZMod.val_lt y
    rw [pow_succ']; omega
  have hx0_val : x0.val = 2 * y.val := ZMod.val_natCast_of_lt hx0_lt
  have hfilter : (Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
      (fun x => x.val % 2 = 0 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y) = {x0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨heven, hT⟩
      have hT_eq : T_plus (x.val : ℤ) = (x.val / 2 : ℕ) := by
        unfold T_plus T_qb
        have hmod : (x.val : ℤ) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]; omega
      rw [hT_eq, Int.cast_natCast] at hT
      have hdiv_lt : x.val / 2 < 2 ^ t := by
        have hxlt : x.val < 2 * 2 ^ t := by rw [← pow_succ']; exact ZMod.val_lt x
        omega
      have hval_eq : x.val / 2 = y.val := by
        have := congr_arg ZMod.val hT
        rwa [ZMod.val_natCast_of_lt hdiv_lt] at this
      have hx_eq : x.val = 2 * y.val := by omega
      rw [← ZMod.natCast_zmod_val x, hx_eq]
    · rintro rfl
      refine ⟨by rw [hx0_val]; omega, ?_⟩
      have hT_eq : T_plus (x0.val : ℤ) = (y.val : ℕ) := by
        rw [hx0_val]; unfold T_plus T_qb
        have hmod : ((2 * y.val : ℕ) : ℤ) % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]; omega
      rw [hT_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hfilter, Finset.card_singleton]

private lemma T_plus_step_zmod_two_to_one (t : ℕ) (y : ZMod (2 ^ t)) :
    ((Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
      (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y)).card = 2 := by
  have : NeZero (2 ^ (t + 1)) := ⟨Nat.ne_of_gt (pow_pos (by omega) (t + 1))⟩
  let S := (Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
    (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y)
  have hpart : S = S.filter (fun x => x.val % 2 = 0) ∪ S.filter (fun x => x.val % 2 = 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    have : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
    tauto
  have hdisj : Disjoint (S.filter (fun x => x.val % 2 = 0)) (S.filter (fun x => x.val % 2 = 1)) := by
    rw [Finset.disjoint_left]; intro x h0 h1
    simp only [Finset.mem_filter] at h0 h1; omega
  have h0 : S.filter (fun x => x.val % 2 = 0) =
      (Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
        (fun x => x.val % 2 = 0 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y) := by
    ext x; simp [S, and_comm]
  have h1 : S.filter (fun x => x.val % 2 = 1) =
      (Finset.univ : Finset (ZMod (2 ^ (t + 1)))).filter
        (fun x => x.val % 2 = 1 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ t)) = y) := by
    ext x; simp [S, and_comm]
  calc S.card = (S.filter (fun x => x.val % 2 = 0) ∪ S.filter (fun x => x.val % 2 = 1)).card := by
        rw [← hpart]
    _ = (S.filter (fun x => x.val % 2 = 0)).card + (S.filter (fun x => x.val % 2 = 1)).card :=
        Finset.card_union_of_disjoint hdisj
    _ = 1 + 1 := by rw [h0, h1, T_plus_step_zmod_bij_even t y, T_plus_step_zmod_bij_odd t y]
    _ = 2 := rfl

private lemma T_plus_iter_sum_zmod {s t : ℕ} (h : ZMod (2 ^ t) → ℂ) :
    ∑ x : ZMod (2 ^ (s + t)), h ((T_plus^[s] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      (2 ^ s : ℂ) * ∑ y : ZMod (2 ^ t), h y := by
  induction s with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (pow_pos (by omega) t)⟩
    have : NeZero (2 ^ (0 + t)) := ⟨Nat.ne_of_gt (pow_pos (by omega) (0 + t))⟩
    refine Finset.sum_bij (fun x _ => (x.val : ZMod (2 ^ t)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun x _ => by simp)
    · intro x₁ _ x₂ _ h
      have hv := congr_arg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by simpa using ZMod.val_lt x₁),
        ZMod.val_natCast_of_lt (by simpa using ZMod.val_lt x₂)] at hv
      exact ZMod.val_injective _ hv
    · intro y _
      refine ⟨(y.val : ZMod (2 ^ (0 + t))), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt (by simpa using ZMod.val_lt y), ZMod.natCast_zmod_val]
  | succ s ih =>
    have h2st : 0 < 2 ^ (s + 1 + t) := pow_pos (by omega) _
    have h2st' : 0 < 2 ^ (s + t) := pow_pos (by omega) _
    have : NeZero (2 ^ (s + 1 + t)) := ⟨Nat.ne_of_gt h2st⟩
    have : NeZero (2 ^ (s + t)) := ⟨Nat.ne_of_gt h2st'⟩
    have hstep_mod : ∀ x : ZMod (2 ^ (s + 1 + t)),
        ((T_plus^[s + 1] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
        ((T_plus^[s] (((T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))).val : ℤ)) : ℤ) : ZMod (2 ^ t)) := by
      intro x
      rw [Function.iterate_succ_apply]
      have hmod : T_plus (x.val : ℤ) % (2 ^ (s + t) : ℤ) =
          (((T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))).val : ℤ)) % (2 ^ (s + t) : ℤ) := by
        simpa using zmod_intCast_mod_eq (m := 2 ^ (s + t)) (T_plus (x.val : ℤ))
      have hshift := T_plus_mod_shift s t _ _ hmod
      exact zmod_eq_of_mod_eq (m := 2 ^ t) _ _ (by simpa using hshift)
    have hreidx : ∑ x : ZMod (2 ^ (s + 1 + t)), h ((T_plus^[s + 1] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
        ∑ u : ZMod (2 ^ (s + t)),
          ∑ x ∈ (Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter
              (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u),
            h ((T_plus^[s] (u.val : ℤ) : ℤ) : ZMod (2 ^ t)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod (2 ^ (s + 1 + t)) =>
          (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x hx => ?_
      rw [hstep_mod x, (Finset.mem_filter.mp hx).2]
    rw [hreidx]
    have hcard : ∀ u : ZMod (2 ^ (s + t)),
        ((Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter
          (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u)).card = 2 := by
      intro u
      have hexp : s + 1 + t = (s + t) + 1 := by omega
      have haux : ∀ (M : ℕ) (hM : M = (s + t) + 1),
          ((Finset.univ : Finset (ZMod (2 ^ M))).filter
            (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u)).card = 2 := by
        rintro _ rfl; exact T_plus_step_zmod_two_to_one (s + t) u
      exact haux (s + 1 + t) hexp
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]
    rw [← Finset.mul_sum, ih, ← mul_assoc, pow_succ']

private lemma T_plus_iter_sum_units {m t : ℕ} (hm : 1 ≤ m) (h : ZMod (2 ^ t) → ℂ) :
    ∑ x : (ZMod (2 ^ (m + t)))ˣ, h ((T_plus^[m] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      (2 ^ (m - 1) : ℂ) * ∑ y : ZMod (2 ^ t), h y := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  have h2st : 0 < 2 ^ (s + 1 + t) := pow_pos (by omega) _
  have h2st' : 0 < 2 ^ (s + t) := pow_pos (by omega) _
  have : NeZero (2 ^ (s + 1 + t)) := ⟨Nat.ne_of_gt h2st⟩
  have : NeZero (2 ^ (s + t)) := ⟨Nat.ne_of_gt h2st'⟩
  have hunit_iff : ∀ x : ZMod (2 ^ (s + 1 + t)), IsUnit x ↔ x.val % 2 = 1 := by
    intro x
    constructor
    · intro hu; exact unit_two_pow_val_odd (by omega) hu.unit
    · intro hodd
      simpa [ZMod.natCast_zmod_val] using isUnit_of_odd_zmod_two_pow (m := s + 1 + t) (by omega) hodd
  have hsum_odd : ∑ x : (ZMod (2 ^ (s + 1 + t)))ˣ,
        h ((T_plus^[s + 1] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      ∑ x ∈ (Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter (fun x => x.val % 2 = 1),
        h ((T_plus^[s + 1] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) := by
    refine Finset.sum_bij (fun (u : (ZMod (2 ^ (s + 1 + t)))ˣ) _ => u.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hunit_iff u.val).mp u.isUnit⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro x hx
      have hu : IsUnit x := (hunit_iff x).mpr (Finset.mem_filter.mp hx).2
      exact ⟨hu.unit, Finset.mem_univ _, rfl⟩
  rw [hsum_odd]
  have hstep_mod : ∀ x : ZMod (2 ^ (s + 1 + t)),
      ((T_plus^[s + 1] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      ((T_plus^[s] (((T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))).val : ℤ)) : ℤ) : ZMod (2 ^ t)) := by
    intro x
    rw [Function.iterate_succ_apply]
    have hmod : T_plus (x.val : ℤ) % (2 ^ (s + t) : ℤ) =
        (((T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))).val : ℤ)) % (2 ^ (s + t) : ℤ) := by
      simpa using zmod_intCast_mod_eq (m := 2 ^ (s + t)) (T_plus (x.val : ℤ))
    have hshift := T_plus_mod_shift s t _ _ hmod
    exact zmod_eq_of_mod_eq (m := 2 ^ t) _ _ (by simpa using hshift)
  have hreidx : ∑ x ∈ (Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter (fun x => x.val % 2 = 1),
        h ((T_plus^[s + 1] (x.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      ∑ u : ZMod (2 ^ (s + t)),
        ∑ x ∈ ((Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter (fun x => x.val % 2 = 1)).filter
            (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u),
          h ((T_plus^[s] (u.val : ℤ) : ℤ) : ZMod (2 ^ t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod (2 ^ (s + 1 + t)) =>
        (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x hx => ?_
    rw [hstep_mod x, (Finset.mem_filter.mp hx).2]
  rw [hreidx]
  have hcard : ∀ u : ZMod (2 ^ (s + t)),
      (((Finset.univ : Finset (ZMod (2 ^ (s + 1 + t)))).filter (fun x => x.val % 2 = 1)).filter
        (fun x => (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u)).card = 1 := by
    intro u
    rw [Finset.filter_filter]
    have hexp : s + 1 + t = (s + t) + 1 := by omega
    have haux : ∀ (M : ℕ) (hM : M = (s + t) + 1),
        ((Finset.univ : Finset (ZMod (2 ^ M))).filter
          (fun x => x.val % 2 = 1 ∧ (T_plus (x.val : ℤ) : ZMod (2 ^ (s + t))) = u)).card = 1 := by
      rintro _ rfl; exact T_plus_step_zmod_bij_odd (s + t) u
    exact haux (s + 1 + t) hexp
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_one, one_mul]
  exact T_plus_iter_sum_zmod h

private lemma T_plus_iter_sum_units_eq {m t L : ℕ} (hm : 1 ≤ m) (hL : m + t = L)
    (h : ZMod (2 ^ t) → ℂ) :
    ∑ x : (ZMod (2 ^ L))ˣ, h ((T_plus^[m] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ t)) =
      (2 ^ (m - 1) : ℂ) * ∑ y : ZMod (2 ^ t), h y := by
  subst hL
  exact T_plus_iter_sum_units hm h

/-! ============================================================================================
## PILLAR 1 — COALESCENCE, `G_∞` CLASSIFICATION, & `q = 3` COALESCENCE UNIQUENESS
============================================================================================ -/

section Pillar1CoalescenceAndQ3

/-- Exact finite-horizon expectation on `Finset.range (2 ^ H)`. -/
noncomputable def finExp (H : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((2 ^ H : ℝ))⁻¹ * ∑ r ∈ Finset.range (2 ^ H), f r

/-- Exact finite-horizon probability on `Finset.range (2 ^ H)`. -/
noncomputable def finProb (H : ℕ) (P : ℕ → Prop) : ℝ :=
  finExp H (fun r => if P r then 1 else 0)

/-- Signed odd-step discrepancy `D_t(r) = K_{q,b}(t, r + δ) - K_{q,b}(t, r)`. -/
def D_qb (q : ℕ) (b : ℤ) (δ : ℤ) (t : ℕ) (r : ℤ) : ℤ :=
  (K_qb q b t (r + δ) : ℤ) - (K_qb q b t r : ℤ)

/-- `t`-adapted function on `ℕ` (depends only on `r mod 2^t`). -/
def IsAdapted (t : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ r₁ r₂ : ℕ, r₁ % 2 ^ t = r₂ % 2 ^ t → f r₁ = f r₂

/-- Bounded stopping time on `[0, H]` adapted to the dyadic filtration `(r mod 2^t)`. -/
def IsStoppingTime (H : ℕ) (τ : ℕ → ℕ) : Prop :=
  (∀ r : ℕ, τ r ≤ H) ∧
  (∀ t ≤ H, ∀ r₁ r₂ : ℕ, r₁ % 2 ^ t = r₂ % 2 ^ t → (τ r₁ = t ↔ τ r₂ = t))

private lemma T_qb_neg {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (x : ℤ) :
    T_qb q (-b) (-x) = -T_qb q b x := by
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨b', rfl⟩ := hb
  unfold T_qb
  have hmod : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
  by_cases hx : x % 2 = 0
  · have hnx : (-x) % 2 = 0 := hmod.mpr hx
    simp only [hx, hnx, ↓reduceIte]
    omega
  · have hnx : ¬ ((-x) % 2 = 0) := fun h => hx (hmod.mp h)
    simp only [hx, hnx, ↓reduceIte]
    have hx1 : x % 2 = 1 := by omega
    have hsum : ((2 * q' + 1 : ℕ) : ℤ) * (-x) + -(2 * b' + 1) =
        -(((2 * q' + 1 : ℕ) : ℤ) * x + (2 * b' + 1)) := by ring
    have heven : (((2 * q' + 1 : ℕ) : ℤ) * x + (2 * b' + 1)) % 2 = 0 := by
      have h1 : ((2 * q' + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
      rw [Int.add_emod, Int.mul_emod, h1, hx1]; norm_num
    rw [hsum]
    omega

private lemma T_qb_iterate_neg {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (L : ℕ) (x : ℤ) :
    (T_qb q (-b))^[L] (-x) = -((T_qb q b)^[L] x) ∧ K_qb q (-b) L (-x) = K_qb q b L x := by
  induction L with
  | zero => simp [K_qb]
  | succ L ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, T_qb_neg hq hb,
      K_qb_succ, K_qb_succ, ih.2, ih.1]
    refine ⟨rfl, ?_⟩
    congr 1
    unfold isOddBit
    have hmod : (-((T_qb q b)^[L] x)) % 2 = 0 ↔ ((T_qb q b)^[L] x) % 2 = 0 := by omega
    by_cases h : ((T_qb q b)^[L] x) % 2 = 0
    · simp only [h, hmod.mpr h, ↓reduceIte]
    · have h' : ¬ ((-((T_qb q b)^[L] x)) % 2 = 0) := fun h0 => h (hmod.mp h0)
      simp only [h, h', ↓reduceIte]

private lemma coalPred_qb_periodic {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) (L : ℕ) (k r : ℤ) :
    coalPred_qb q b δ L (2 ^ L * k + r) ↔ coalPred_qb q b δ L r := by
  unfold coalPred_qb
  have h1 := T_qb_iterate_linear hq hb L k r
  have h2 := T_qb_iterate_linear hq hb L k (r + δ)
  have hadd : 2 ^ L * k + r + δ = 2 ^ L * k + (r + δ) := by ring
  rw [hadd, h1.1, h2.1, h1.2, h2.2]
  constructor
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK] at hT
    linarith
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK, hT]

private lemma coalPred_qb_modEq {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) (L : ℕ) {x y : ℤ} (hxy : x % (2 ^ L : ℤ) = y % (2 ^ L : ℤ)) :
    coalPred_qb q b δ L x ↔ coalPred_qb q b δ L y := by
  have hx : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L := by
    linarith [Int.mul_ediv_add_emod x (2 ^ L : ℤ)]
  have hy : y = 2 ^ L * (y / 2 ^ L) + y % 2 ^ L := by
    linarith [Int.mul_ediv_add_emod y (2 ^ L : ℤ)]
  conv_lhs => rw [hx]
  conv_rhs => rw [hy]
  rw [coalPred_qb_periodic hq hb, coalPred_qb_periodic hq hb, hxy]

private lemma c_qb_neg_b {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (δ : ℤ) (L : ℕ) :
    c_qb q b δ L = c_qb q (-b) δ L := by
  unfold c_qb
  congr 1
  congr 1
  have h2L : (0 : ℤ) < (2 ^ L : ℤ) := by positivity
  -- Bijection r ↦ (-(r + δ)) mod 2^L on Finset.range (2^L)
  refine Finset.card_bij (fun r _ => ((-(r : ℤ) - δ) % (2 ^ L : ℤ)).toNat) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hcoal⟩
    have hnn : 0 ≤ (-(r : ℤ) - δ) % (2 ^ L : ℤ) := Int.emod_nonneg _ (ne_of_gt h2L)
    have hlt : (-(r : ℤ) - δ) % (2 ^ L : ℤ) < (2 ^ L : ℤ) := Int.emod_lt_of_pos _ h2L
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have hz : ((((-(r : ℤ) - δ) % (2 ^ L : ℤ)).toNat : ℕ) : ℤ) = (-(r : ℤ) - δ) % (2 ^ L : ℤ) :=
        Int.toNat_of_nonneg hnn
      have : ((((-(r : ℤ) - δ) % (2 ^ L : ℤ)).toNat : ℕ) : ℤ) < ((2 ^ L : ℕ) : ℤ) := by
        rw [hz]; exact_mod_cast hlt
      exact_mod_cast this), ?_⟩
    have hmod : ((((-(r : ℤ) - δ) % (2 ^ L : ℤ)).toNat : ℕ) : ℤ) % (2 ^ L : ℤ) =
        (-(r : ℤ) - δ) % (2 ^ L : ℤ) := by
      rw [Int.toNat_of_nonneg hnn, Int.emod_emod]
    rw [coalPred_qb_modEq hq hb.neg δ L hmod]
    unfold coalPred_qb at hcoal ⊢
    have hneg1 := T_qb_iterate_neg hq hb L ((r : ℤ) + δ)
    have hneg2 := T_qb_iterate_neg hq hb L (r : ℤ)
    have ha1 : -(r : ℤ) - δ = -((r : ℤ) + δ) := by ring
    have ha2 : -(r : ℤ) - δ + δ = -(r : ℤ) := by ring
    rw [ha2, ha1, hneg1.1, hneg1.2, hneg2.1, hneg2.2]
    exact ⟨hcoal.1.symm, by rw [hcoal.2]⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have hr₁_lt : r₁ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < 2 ^ L := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hnn₁ : 0 ≤ (-(r₁ : ℤ) - δ) % (2 ^ L : ℤ) := Int.emod_nonneg _ (ne_of_gt h2L)
    have hnn₂ : 0 ≤ (-(r₂ : ℤ) - δ) % (2 ^ L : ℤ) := Int.emod_nonneg _ (ne_of_gt h2L)
    have hz : (-(r₁ : ℤ) - δ) % (2 ^ L : ℤ) = (-(r₂ : ℤ) - δ) % (2 ^ L : ℤ) := by
      rw [← Int.toNat_of_nonneg hnn₁, ← Int.toNat_of_nonneg hnn₂, heq]
    have hdvd : (2 ^ L : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) := by
      have hsub : ((-(r₁ : ℤ) - δ) - (-(r₂ : ℤ) - δ)) = (r₂ : ℤ) - (r₁ : ℤ) := by ring
      rw [← hsub]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hz, sub_self]; simp)
    obtain ⟨c, hc⟩ := hdvd
    have hlt1 : (r₁ : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hr₁_lt
    have hlt2 : (r₂ : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hr₂_lt
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    have hreq : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
    exact_mod_cast hreq
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs_lt, hcoal⟩
    rw [Finset.mem_range] at hs_lt
    let r := ((-(s : ℤ) - δ) % (2 ^ L : ℤ)).toNat
    have hnn : 0 ≤ (-(s : ℤ) - δ) % (2 ^ L : ℤ) := Int.emod_nonneg _ (ne_of_gt h2L)
    have hlt : (-(s : ℤ) - δ) % (2 ^ L : ℤ) < (2 ^ L : ℤ) := Int.emod_lt_of_pos _ h2L
    have hr_z : (r : ℤ) = (-(s : ℤ) - δ) % (2 ^ L : ℤ) := Int.toNat_of_nonneg hnn
    have hr_lt : r < 2 ^ L := by
      have : (r : ℤ) < ((2 ^ L : ℕ) : ℤ) := by rw [hr_z]; exact_mod_cast hlt
      exact_mod_cast this
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, ?_⟩
    · have hmod : (r : ℤ) % (2 ^ L : ℤ) = (-(s : ℤ) - δ) % (2 ^ L : ℤ) := by
        rw [hr_z, Int.emod_emod]
      rw [coalPred_qb_modEq hq hb δ L hmod]
      unfold coalPred_qb at hcoal ⊢
      have hb' : -(-b) = b := neg_neg b
      have hneg1 := T_qb_iterate_neg hq hb.neg L ((s : ℤ) + δ)
      have hneg2 := T_qb_iterate_neg hq hb.neg L (s : ℤ)
      rw [hb'] at hneg1 hneg2
      have ha1 : -(s : ℤ) - δ = -((s : ℤ) + δ) := by ring
      have ha2 : -(s : ℤ) - δ + δ = -(s : ℤ) := by ring
      rw [ha2, ha1, hneg1.1, hneg1.2, hneg2.1, hneg2.2]
      exact ⟨hcoal.1.symm, by rw [hcoal.2]⟩
    · have hmod_back : (-(r : ℤ) - δ) % (2 ^ L : ℤ) = (s : ℤ) := by
        have h1 : (-(r : ℤ) - δ) % (2 ^ L : ℤ) = (-((-(s : ℤ) - δ) % (2 ^ L : ℤ)) - δ) % (2 ^ L : ℤ) := by
          rw [hr_z]
        rw [h1]
        have h2 : (-((-(s : ℤ) - δ) % (2 ^ L : ℤ)) - δ) % (2 ^ L : ℤ) = (s : ℤ) % (2 ^ L : ℤ) := by
          have hd : (2 ^ L : ℤ) ∣ (((-((-(s : ℤ) - δ) % (2 ^ L : ℤ)) - δ)) - (s : ℤ)) := by
            have := Int.mul_ediv_add_emod (-(s : ℤ) - δ) (2 ^ L : ℤ)
            exact ⟨(-(s : ℤ) - δ) / (2 ^ L : ℤ), by linarith⟩
          obtain ⟨c, hc⟩ := hd
          have heq : (-((-(s : ℤ) - δ) % (2 ^ L : ℤ)) - δ) = (2 ^ L : ℤ) * c + (s : ℤ) := by linarith
          rw [heq, Int.mul_add_emod_self_left]
        rw [h2]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs_lt)
      rw [hmod_back, Int.toNat_natCast]

private lemma previsible_lazy_ssrw_step {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) (t : ℕ) (r₀ : ℤ) :
    let a := (T_qb q b)^[t] r₀
    let c := (T_qb q b)^[t] (r₀ + δ)
    let Δ0 := D_qb q b δ (t + 1) r₀ - D_qb q b δ t r₀
    let Δ1 := D_qb q b δ (t + 1) (2 ^ t + r₀) - D_qb q b δ t (2 ^ t + r₀)
    (a % 2 = c % 2 → Δ0 = 0 ∧ Δ1 = 0) ∧
    (a % 2 ≠ c % 2 → (Δ0 = 1 ∧ Δ1 = -1) ∨ (Δ0 = -1 ∧ Δ1 = 1)) := by
  intro a c Δ0 Δ1
  have hstep : ∀ x : ℤ, D_qb q b δ (t + 1) x - D_qb q b δ t x =
      (isOddBit ((T_qb q b)^[t] (x + δ)) : ℤ) - (isOddBit ((T_qb q b)^[t] x) : ℤ) := by
    intro x
    unfold D_qb
    rw [K_qb_succ, K_qb_succ]
    push_cast; ring
  have hΔ0 : Δ0 = (isOddBit c : ℤ) - (isOddBit a : ℤ) := hstep r₀
  have hlin1 := (T_qb_iterate_linear hq hb t 1 r₀).2
  have hlin2 := (T_qb_iterate_linear hq hb t 1 (r₀ + δ)).2
  rw [mul_one, mul_one] at hlin1 hlin2
  have hΔ1 : Δ1 = (isOddBit ((q : ℤ) ^ K_qb q b t (r₀ + δ) + c) : ℤ) -
      (isOddBit ((q : ℤ) ^ K_qb q b t r₀ + a) : ℤ) := by
    have h := hstep (2 ^ t + r₀)
    have hadd : (2 : ℤ) ^ t + r₀ + δ = 2 ^ t + (r₀ + δ) := by ring
    rw [hadd, hlin1, hlin2] at h
    exact h
  have hq_odd1 : ((q : ℤ) ^ K_qb q b t r₀) % 2 = 1 := by
    obtain ⟨m, rfl⟩ := hq
    have : Odd ((2 * m + 1 : ℤ) ^ K_qb (2 * m + 1) b t r₀) := Odd.pow ⟨m, by ring⟩
    exact_mod_cast Int.odd_iff.mp this
  have hq_odd2 : ((q : ℤ) ^ K_qb q b t (r₀ + δ)) % 2 = 1 := by
    obtain ⟨m, rfl⟩ := hq
    have : Odd ((2 * m + 1 : ℤ) ^ K_qb (2 * m + 1) b t (r₀ + δ)) := Odd.pow ⟨m, by ring⟩
    exact_mod_cast Int.odd_iff.mp this
  have ha2 := Int.emod_two_eq_zero_or_one a
  have hc2 := Int.emod_two_eq_zero_or_one c
  have hflip : ∀ (z u : ℤ), u % 2 = 1 →
      (z % 2 = 0 → isOddBit z = 0 ∧ isOddBit (u + z) = 1) ∧
      (z % 2 = 1 → isOddBit z = 1 ∧ isOddBit (u + z) = 0) := by
    intro z u hu
    constructor
    · intro hz
      unfold isOddBit
      have h1 : ¬ ((u + z) % 2 = 0) := by omega
      simp only [hz, h1, ↓reduceIte, and_self]
    · intro hz
      unfold isOddBit
      have h0 : ¬ (z % 2 = 0) := by omega
      have h1 : (u + z) % 2 = 0 := by omega
      simp only [h0, h1, ↓reduceIte, and_self]
  have hfa := hflip a _ hq_odd1
  have hfc := hflip c _ hq_odd2
  constructor
  · intro heq
    rcases ha2 with ha0 | ha1 <;> rcases hc2 with hc0 | hc1
    · rw [hΔ0, hΔ1, (hfa.1 ha0).1, (hfa.1 ha0).2, (hfc.1 hc0).1, (hfc.1 hc0).2]; omega
    · omega
    · omega
    · rw [hΔ0, hΔ1, (hfa.2 ha1).1, (hfa.2 ha1).2, (hfc.2 hc1).1, (hfc.2 hc1).2]; omega
  · intro hne
    rcases ha2 with ha0 | ha1 <;> rcases hc2 with hc0 | hc1
    · omega
    · left; rw [hΔ0, hΔ1, (hfa.1 ha0).1, (hfa.1 ha0).2, (hfc.2 hc1).1, (hfc.2 hc1).2]; omega
    · right; rw [hΔ0, hΔ1, (hfa.2 ha1).1, (hfa.2 ha1).2, (hfc.1 hc0).1, (hfc.1 hc0).2]; omega
    · omega

/-- **Pillar 1, Theorem 1 (`theorem_previsible_lazy_ssrw_and_exact_sign_involution`):**
Complete linear-coefficient rigidity for `T_+` (`3x + 1`) and `T_-` (`3x - 1`), exact sign
involution `T_-(-x) = -T_+(x)`, `K_-(L, -x) = K_+(L, x)`, `c_+^{(δ)}(L) = c_-^{(δ)}(L)`,
and the exact previsible lazy SSRW split (`a_t ≡ b_t mod 2 → ΔD = 0`; `a_t ≢ b_t mod 2 → ΔD = ±1`
equally on the two halves of `q mod 2`). -/
theorem theorem_previsible_lazy_ssrw_and_exact_sign_involution :
    (∀ L k r : ℤ, ∀ n : ℕ,
      K_plus n (2 ^ n * k + r) = K_plus n r ∧
      T_plus^[n] (2 ^ n * k + r) = 3 ^ (K_plus n r) * k + T_plus^[n] r ∧
      K_minus n (2 ^ n * k + r) = K_minus n r ∧
      T_minus^[n] (2 ^ n * k + r) = 3 ^ (K_minus n r) * k + T_minus^[n] r ∧
      L = L) ∧
    (∀ x : ℤ, T_minus (-x) = -T_plus x) ∧
    (∀ (L : ℕ) (x : ℤ), K_minus L (-x) = K_plus L x) ∧
    (∀ (δ : ℤ) (L : ℕ), c_plus δ L = c_minus δ L) ∧
    (∀ (q : ℕ) (b : ℤ), Odd q → Odd b → ∀ (δ : ℤ) (t : ℕ) (r₀ : ℤ),
      let a := (T_qb q b)^[t] r₀
      let c := (T_qb q b)^[t] (r₀ + δ)
      let Δ0 := D_qb q b δ (t + 1) r₀ - D_qb q b δ t r₀
      let Δ1 := D_qb q b δ (t + 1) (2 ^ t + r₀) - D_qb q b δ t (2 ^ t + r₀)
      (a % 2 = c % 2 → Δ0 = 0 ∧ Δ1 = 0) ∧
      (a % 2 ≠ c % 2 → (Δ0 = 1 ∧ Δ1 = -1) ∨ (Δ0 = -1 ∧ Δ1 = 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L k r n
    have hp := T_plus_iterate_linear n k r
    have hm := T_qb_iterate_linear (q := 3) (b := -1) ⟨1, rfl⟩ ⟨-1, by ring⟩ n k r
    exact ⟨hp.1, hp.2, hm.1, hm.2, rfl⟩
  · intro x; exact T_qb_neg (q := 3) (b := 1) ⟨1, rfl⟩ ⟨0, rfl⟩ x
  · intro L x; exact (T_qb_iterate_neg (q := 3) (b := 1) ⟨1, rfl⟩ ⟨0, rfl⟩ L x).2
  · intro δ L; exact c_qb_neg_b (q := 3) (b := 1) ⟨1, rfl⟩ ⟨0, rfl⟩ δ L
  · intro q b hq hb δ t r₀; exact previsible_lazy_ssrw_step hq hb δ t r₀

/-! ### Shared Finite-Horizon Optional Stopping, Exact Trajectory Formula, & Strong Markov -/

private lemma finExp_mono {H : ℕ} {f g : ℕ → ℝ} (h : ∀ r < 2 ^ H, f r ≤ g r) :
    finExp H f ≤ finExp H g := by
  unfold finExp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun r hr => h r (Finset.mem_range.mp hr)

private lemma finExp_nonneg {H : ℕ} {f : ℕ → ℝ} (h : ∀ r < 2 ^ H, 0 ≤ f r) :
    0 ≤ finExp H f := by
  unfold finExp
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => h r (Finset.mem_range.mp hr))

private lemma finExp_add (H : ℕ) (f g : ℕ → ℝ) :
    finExp H (fun r => f r + g r) = finExp H f + finExp H g := by
  unfold finExp; rw [Finset.sum_add_distrib, mul_add]

private lemma finExp_const_mul (H : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    finExp H (fun r => c * f r) = c * finExp H f := by
  unfold finExp; rw [← Finset.mul_sum]; ring

private lemma finExp_sum {ι : Type*} (s : Finset ι) (H : ℕ) (f : ι → ℕ → ℝ) :
    finExp H (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, finExp H (f i) := by
  unfold finExp; rw [Finset.sum_comm, Finset.mul_sum]

private lemma finExp_const (H : ℕ) (c : ℝ) : finExp H (fun _ => c) = c := by
  unfold finExp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private lemma finExp_shift_mod (H : ℕ) (δ : ℤ) (f : ℕ → ℝ) :
    finExp H (fun r => f (((r : ℤ) + δ) % (2 ^ H : ℤ)).toNat) = finExp H f := by
  unfold finExp
  congr 1
  have h2H : (0 : ℤ) < (2 ^ H : ℤ) := by positivity
  refine Finset.sum_bij (fun r _ => (((r : ℤ) + δ) % (2 ^ H : ℤ)).toNat) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r _
    have hnn := Int.emod_nonneg ((r : ℤ) + δ) (ne_of_gt h2H)
    have hlt := Int.emod_lt_of_pos ((r : ℤ) + δ) h2H
    rw [Finset.mem_range]
    have hz : (((((r : ℤ) + δ) % (2 ^ H : ℤ)).toNat : ℕ) : ℤ) = ((r : ℤ) + δ) % (2 ^ H : ℤ) :=
      Int.toNat_of_nonneg hnn
    have : (((((r : ℤ) + δ) % (2 ^ H : ℤ)).toNat : ℕ) : ℤ) < ((2 ^ H : ℕ) : ℤ) := by
      rw [hz]; exact_mod_cast hlt
    exact_mod_cast this
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have hnn₁ := Int.emod_nonneg ((r₁ : ℤ) + δ) (ne_of_gt h2H)
    have hnn₂ := Int.emod_nonneg ((r₂ : ℤ) + δ) (ne_of_gt h2H)
    have hmeq : ((r₁ : ℤ) + δ) % (2 ^ H : ℤ) = ((r₂ : ℤ) + δ) % (2 ^ H : ℤ) := by
      rw [← Int.toNat_of_nonneg hnn₁, ← Int.toNat_of_nonneg hnn₂, heq]
    have hdvd : (2 ^ H : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub : ((r₁ : ℤ) + δ) - ((r₂ : ℤ) + δ) = (r₁ : ℤ) - (r₂ : ℤ) := by ring
      rw [← hsub]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmeq, sub_self]; simp)
    obtain ⟨c, hc⟩ := hdvd
    have hl1 : (r₁ : ℤ) < (2 ^ H : ℤ) := by exact_mod_cast h1
    have hl2 : (r₂ : ℤ) < (2 ^ H : ℤ) := by exact_mod_cast h2
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    have : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
    exact_mod_cast this
  · intro s hs
    have hs_lt := Finset.mem_range.mp hs
    let r := (((s : ℤ) - δ) % (2 ^ H : ℤ)).toNat
    have hnn := Int.emod_nonneg ((s : ℤ) - δ) (ne_of_gt h2H)
    have hlt := Int.emod_lt_of_pos ((s : ℤ) - δ) h2H
    have hr_z : (r : ℤ) = ((s : ℤ) - δ) % (2 ^ H : ℤ) := Int.toNat_of_nonneg hnn
    have hr_lt : r < 2 ^ H := by
      have : (r : ℤ) < ((2 ^ H : ℕ) : ℤ) := by rw [hr_z]; exact_mod_cast hlt
      exact_mod_cast this
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    have hback : ((r : ℤ) + δ) % (2 ^ H : ℤ) = (s : ℤ) := by
      have hd : (2 ^ H : ℤ) ∣ (((r : ℤ) + δ) - (s : ℤ)) := by
        have := Int.mul_ediv_add_emod ((s : ℤ) - δ) (2 ^ H : ℤ)
        exact ⟨-(((s : ℤ) - δ) / (2 ^ H : ℤ)), by linarith⟩
      obtain ⟨c, hc⟩ := hd
      have heq : (r : ℤ) + δ = (2 ^ H : ℤ) * c + (s : ℤ) := by linarith
      rw [heq, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg s) (by exact_mod_cast hs_lt)
    rw [hback, Int.toNat_natCast]

private lemma finExp_split {t H : ℕ} (ht : t ≤ H) (f : ℕ → ℝ) :
    finExp H f = ((2 ^ t : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ t),
      finExp (H - t) (fun u => f (r₀ + 2 ^ t * u)) := by
  unfold finExp
  have hpow : (2 : ℝ) ^ H = (2 : ℝ) ^ t * (2 : ℝ) ^ (H - t) := by
    rw [← pow_add, Nat.add_sub_cancel' ht]
  have hrhs : ∑ r₀ ∈ Finset.range (2 ^ t), ((2 ^ (H - t) : ℝ))⁻¹ *
      ∑ u ∈ Finset.range (2 ^ (H - t)), f (r₀ + 2 ^ t * u) =
      ((2 ^ (H - t) : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ t),
      ∑ u ∈ Finset.range (2 ^ (H - t)), f (r₀ + 2 ^ t * u) :=
    (Finset.mul_sum _ _ _).symm
  rw [hrhs, hpow, mul_inv, ← mul_assoc]
  congr 1
  have hprod : ∑ p ∈ Finset.range (2 ^ t) ×ˢ Finset.range (2 ^ (H - t)), f (p.1 + 2 ^ t * p.2) =
      ∑ r₀ ∈ Finset.range (2 ^ t), ∑ u ∈ Finset.range (2 ^ (H - t)), f (r₀ + 2 ^ t * u) :=
    Finset.sum_product' (Finset.range (2 ^ t)) (Finset.range (2 ^ (H - t))) (fun r₀ u => f (r₀ + 2 ^ t * u))
  rw [← hprod]
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 + 2 ^ t * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨r₀, u⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hr₀, hu⟩
    rw [Finset.mem_range] at hr₀ hu ⊢
    have hpow_n : 2 ^ H = 2 ^ t * 2 ^ (H - t) := by rw [← pow_add, Nat.add_sub_cancel' ht]
    calc r₀ + 2 ^ t * u < 2 ^ t + 2 ^ t * u := by omega
      _ = 2 ^ t * (u + 1) := by ring
      _ ≤ 2 ^ t * 2 ^ (H - t) := Nat.mul_le_mul_left _ hu
      _ = 2 ^ H := hpow_n.symm
  · intro ⟨r₁, u₁⟩ hp₁ ⟨r₂, u₂⟩ hp₂ heq
    have hr₁ := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
    have hr₂ := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
    have hmod : r₁ = r₂ := by
      have h1 : (r₁ + 2 ^ t * u₁) % 2 ^ t = r₁ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁]
      have h2 : (r₂ + 2 ^ t * u₂) % 2 ^ t = r₂ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]
      rw [← h1, ← h2, heq]
    have hu : u₁ = u₂ := by
      dsimp only at heq
      have : 2 ^ t * u₁ = 2 ^ t * u₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) t) this
    exact Prod.ext hmod hu
  · intro r hr
    have hr_lt := Finset.mem_range.mp hr
    have hpow_n : 2 ^ H = 2 ^ t * 2 ^ (H - t) := by rw [← pow_add, Nat.add_sub_cancel' ht]
    refine ⟨(r % 2 ^ t, r / 2 ^ t),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) t)),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [← hpow_n]))⟩, ?_⟩
    dsimp only; have := Nat.div_add_mod r (2 ^ t); omega

/-- Exact bijection of affine odd-slope map `u ↦ (c + a * u) mod 2^m` on `Finset.range (2^m)`. -/
private lemma finExp_affine_odd_bij (m : ℕ) (c a : ℤ) (ha : Odd a) (f : ℤ → ℝ)
    (hper : ∀ x y : ℤ, x % (2 ^ m : ℤ) = y % (2 ^ m : ℤ) → f x = f y) :
    finExp m (fun u => f (c + a * (u : ℤ))) = finExp m (fun r => f (r : ℤ)) := by
  unfold finExp
  congr 1
  have h2m_pos : 0 < 2 ^ m := pow_pos (by omega) m
  have h2m_z : (0 : ℤ) < (2 ^ m : ℤ) := by exact_mod_cast h2m_pos
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt h2m_pos⟩
  have ha_u : IsUnit (a : ZMod (2 ^ m)) := by
    by_cases hm0 : m = 0
    · subst hm0
      exact isUnit_iff_exists_inv.mpr ⟨1, by show (a : ZMod 1) * 1 = 1; exact Subsingleton.elim _ _⟩
    · have hmod : (a % (2 ^ m : ℤ)).toNat % 2 = 1 := by
        have hnn := Int.emod_nonneg a (ne_of_gt h2m_z)
        have hodd : a % 2 = 1 := Int.odd_iff.mp ha
        have h2dvd : (2 : ℤ) ∣ (2 ^ m : ℤ) := dvd_pow_self (2 : ℤ) hm0
        have hm2 : (a % (2 ^ m : ℤ)) % 2 = 1 := by rw [Int.emod_emod_of_dvd a h2dvd]; exact hodd
        have hcast : (((a % (2 ^ m : ℤ)).toNat : ℕ) : ℤ) = a % (2 ^ m : ℤ) := Int.toNat_of_nonneg hnn
        omega
      have hu := isUnit_of_odd_zmod_two_pow (m := m) (by omega) hmod
      have heq : (((a % (2 ^ m : ℤ)).toNat : ℕ) : ZMod (2 ^ m)) = (a : ZMod (2 ^ m)) := by
        have hnn := Int.emod_nonneg a (ne_of_gt h2m_z)
        have hcast : (((a % (2 ^ m : ℤ)).toNat : ℕ) : ℤ) = a % (2 ^ m : ℤ) := Int.toNat_of_nonneg hnn
        have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ ((((a % (2 ^ m : ℤ)).toNat : ℕ) : ℤ) - a) := by
          rw [hcast]
          have := Int.mul_ediv_add_emod a (2 ^ m : ℤ)
          exact ⟨-(a / (2 ^ m : ℤ)), by push_cast; linarith⟩
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ m)).mpr hdvd
        exact sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h0)
      rwa [heq] at hu
  refine Finset.sum_bij (fun u _ => ((c + a * (u : ℤ) : ZMod (2 ^ m)).val)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 := ZMod.val_injective _ heq
    have h2 : (a : ZMod (2 ^ m)) * (u₁ : ZMod (2 ^ m)) = (a : ZMod (2 ^ m)) * (u₂ : ZMod (2 ^ m)) := by
      have : (c : ZMod (2 ^ m)) + (a : ZMod (2 ^ m)) * (u₁ : ZMod (2 ^ m)) =
          (c : ZMod (2 ^ m)) + (a : ZMod (2 ^ m)) * (u₂ : ZMod (2 ^ m)) := by
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h1
      exact add_left_cancel this
    have h3 : (u₁ : ZMod (2 ^ m)) = (u₂ : ZMod (2 ^ m)) := ha_u.mul_left_cancel h2
    have hv := congr_arg ZMod.val h3
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂)] at hv
  · intro r hr
    let uz : ZMod (2 ^ m) := (a : ZMod (2 ^ m))⁻¹ * ((r : ZMod (2 ^ m)) - (c : ZMod (2 ^ m)))
    refine ⟨uz.val, Finset.mem_range.mpr (ZMod.val_lt uz), ?_⟩
    have hval : ((c : ZMod (2 ^ m)) + (a : ZMod (2 ^ m)) * ((uz.val : ℕ) : ZMod (2 ^ m))) = (r : ZMod (2 ^ m)) := by
      rw [ZMod.natCast_zmod_val]
      dsimp only [uz]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ ha_u, one_mul, add_sub_cancel]
    rw [Int.cast_natCast, hval, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]
  · intro u _
    apply hper
    simpa using zmod_intCast_mod_eq (m := 2 ^ m) (c + a * (u : ℤ))

/-- Universal finite-horizon Optional Stopping Theorem for `T_{q,b}` multiplicative martingales!
For ANY odd `q`, odd `b`, `c₀ c₁ > 0`, and ANY stopping time `τ` on `[0, H]`,
`𝔼_H[c₀^{τ - K(τ)} * c₁^{K(τ)} / ((c₀ + c₁)/2)^τ] = 1`. -/
private noncomputable def qbMart (q : ℕ) (b : ℤ) (c₀ c₁ : ℝ) (t : ℕ) (r : ℤ) : ℝ :=
  c₀ ^ (t - K_qb q b t r) * c₁ ^ (K_qb q b t r) / ((c₀ + c₁) / 2) ^ t

private lemma K_qb_le (q : ℕ) (b : ℤ) (t : ℕ) (r : ℤ) : K_qb q b t r ≤ t := by
  unfold K_qb
  calc ∑ j ∈ Finset.range t, isOddBit ((T_qb q b)^[j] r)
      ≤ ∑ _ ∈ Finset.range t, 1 := Finset.sum_le_sum fun j _ => by have := isOddBit_lt_two ((T_qb q b)^[j] r); omega
    _ = t := by simp

private lemma qbMart_step_avg {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    {c₀ c₁ : ℝ} (hpos : 0 < c₀ + c₁) (t : ℕ) (r₀ : ℤ) :
    (qbMart q b c₀ c₁ (t + 1) r₀ + qbMart q b c₀ c₁ (t + 1) (2 ^ t + r₀)) / 2 =
      qbMart q b c₀ c₁ t r₀ := by
  have hμ_ne : (c₀ + c₁) / 2 ≠ 0 := by linarith
  have hK1 : K_qb q b t (2 ^ t + r₀) = K_qb q b t r₀ := by
    have := (T_qb_iterate_linear hq hb t 1 r₀).1; rwa [mul_one] at this
  have hT1 : (T_qb q b)^[t] (2 ^ t + r₀) = (q : ℤ) ^ K_qb q b t r₀ + (T_qb q b)^[t] r₀ := by
    have := (T_qb_iterate_linear hq hb t 1 r₀).2; rwa [mul_one, mul_one] at this
  have hq_odd : ((q : ℤ) ^ K_qb q b t r₀) % 2 = 1 := by
    obtain ⟨m, rfl⟩ := hq
    exact_mod_cast Int.odd_iff.mp (Odd.pow (a := (2 * m + 1 : ℤ)) ⟨m, by ring⟩)
  have hK_le := K_qb_le q b t r₀
  have hstep_val : ∀ (z : ℤ), K_qb q b t z = K_qb q b t r₀ →
      qbMart q b c₀ c₁ (t + 1) z =
        qbMart q b c₀ c₁ t r₀ *
          ((if ((T_qb q b)^[t] z) % 2 = 0 then c₀ else c₁) / ((c₀ + c₁) / 2)) := by
    intro z hz
    unfold qbMart
    rw [K_qb_succ, hz]
    unfold isOddBit
    by_cases hp : ((T_qb q b)^[t] z) % 2 = 0
    · simp only [hp, ↓reduceIte, add_zero]
      have hsub : t + 1 - K_qb q b t r₀ = (t - K_qb q b t r₀) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      field_simp [hμ_ne]
    · simp only [hp, ↓reduceIte]
      have hsub : t + 1 - (K_qb q b t r₀ + 1) = t - K_qb q b t r₀ := by omega
      rw [hsub, pow_succ, pow_succ]
      field_simp [hμ_ne]
  rw [hstep_val r₀ rfl, hstep_val (2 ^ t + r₀) hK1, hT1]
  by_cases hp : ((T_qb q b)^[t] r₀) % 2 = 0
  · have hp' : ¬ (((q : ℤ) ^ K_qb q b t r₀ + (T_qb q b)^[t] r₀) % 2 = 0) := by omega
    simp only [hp, hp', ↓reduceIte]
    field_simp [hμ_ne]
  · have hp' : ((q : ℤ) ^ K_qb q b t r₀ + (T_qb q b)^[t] r₀) % 2 = 0 := by omega
    simp only [hp, hp', ↓reduceIte]
    field_simp [hμ_ne]; ring

private lemma qbMart_optional_stopping {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    {c₀ c₁ : ℝ} (hpos : 0 < c₀ + c₁) (H : ℕ) (τ : ℕ → ℕ) (hτ : IsStoppingTime H τ) :
    finExp H (fun r => qbMart q b c₀ c₁ (τ r) (r : ℤ)) = 1 := by
  -- Prove by downward induction on k ∈ [0, H] that replacing τ by min(τ, k) preserves finExp!
  have hstep : ∀ k : ℕ, k < H →
      finExp H (fun r => qbMart q b c₀ c₁ (min (τ r) (k + 1)) (r : ℤ)) =
      finExp H (fun r => qbMart q b c₀ c₁ (min (τ r) k) (r : ℤ)) := by
    intro k hk
    rw [finExp_split (t := k) (by omega), finExp_split (t := k) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
    have hr₀_lt : r₀ < 2 ^ k := Finset.mem_range.mp hr₀
    -- Either τ(r₀) ≤ k (in which case τ(r₀ + 2^k u) = τ(r₀) ≤ k for all u), or τ(r₀) ≥ k + 1 (for all u)!
    by_cases hle : τ r₀ ≤ k
    · have hsame : ∀ u : ℕ, τ (r₀ + 2 ^ k * u) = τ r₀ := by
        intro u
        have hmod : (r₀ + 2 ^ k * u) % 2 ^ (τ r₀) = r₀ % 2 ^ (τ r₀) := by
          obtain ⟨d, hd⟩ := Nat.pow_dvd_pow 2 hle
          rw [hd, mul_assoc, Nat.add_mul_mod_self_left]
        exact (hτ.2 (τ r₀) (by omega) _ _ hmod).mpr rfl
      refine congrArg (finExp (H - k)) (funext fun u => ?_)
      rw [hsame u]
      have hm1 : min (τ r₀) (k + 1) = τ r₀ := min_eq_left (by omega)
      have hm2 : min (τ r₀) k = τ r₀ := min_eq_left hle
      rw [hm1, hm2]
    · have hge : ∀ u : ℕ, k + 1 ≤ τ (r₀ + 2 ^ k * u) := by
        intro u
        by_contra hlt
        let tu := τ (r₀ + 2 ^ k * u)
        have hle_u : tu ≤ k := by dsimp only [tu]; omega
        have hmod : (r₀ + 2 ^ k * u) % 2 ^ tu = r₀ % 2 ^ tu := by
          have hdvd : 2 ^ tu ∣ 2 ^ k := Nat.pow_dvd_pow 2 hle_u
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_mul, Nat.zero_mod,
            add_zero, Nat.mod_mod]
        have heq := (hτ.2 tu (by omega) _ _ hmod).mp rfl
        dsimp only [tu] at heq
        omega
      -- Both sides only depend on u mod 2 (LHS) and u mod 1 (RHS)!
      have hlhs : finExp (H - k) (fun u => qbMart q b c₀ c₁ (min (τ (r₀ + 2 ^ k * u)) (k + 1)) ((r₀ + 2 ^ k * u : ℕ) : ℤ)) =
          (qbMart q b c₀ c₁ (k + 1) (r₀ : ℤ) + qbMart q b c₀ c₁ (k + 1) (2 ^ k + (r₀ : ℤ))) / 2 := by
        have hfn : (fun u => qbMart q b c₀ c₁ (min (τ (r₀ + 2 ^ k * u)) (k + 1)) ((r₀ + 2 ^ k * u : ℕ) : ℤ)) =
            (fun u => qbMart q b c₀ c₁ (k + 1) ((r₀ + 2 ^ k * (u % 2) : ℕ) : ℤ)) := by
          funext u
          rw [min_eq_right (hge u)]
          unfold qbMart
          have hlin_eq : K_qb q b (k + 1) ((r₀ + 2 ^ k * u : ℕ) : ℤ) =
              K_qb q b (k + 1) ((r₀ + 2 ^ k * (u % 2) : ℕ) : ℤ) := by
            have hdecomp : ((r₀ + 2 ^ k * u : ℕ) : ℤ) =
                2 ^ (k + 1) * ((u / 2 : ℕ) : ℤ) + ((r₀ + 2 ^ k * (u % 2) : ℕ) : ℤ) := by
              have hu := Nat.div_add_mod u 2
              have hnat : r₀ + 2 ^ k * u = 2 ^ (k + 1) * (u / 2) + (r₀ + 2 ^ k * (u % 2)) := by
                rw [pow_succ]; nlinarith
              exact_mod_cast hnat
            rw [hdecomp, (T_qb_iterate_linear hq hb (k + 1) _ _).1]
          rw [hlin_eq]
        rw [hfn, finExp_split (t := 1) (by omega)]
        simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hc0 : finExp (H - k - 1) (fun u => qbMart q b c₀ c₁ (k + 1) ((r₀ + 2 ^ k * (2 * u % 2) : ℕ) : ℤ)) =
            qbMart q b c₀ c₁ (k + 1) (r₀ : ℤ) := by
          have : (fun u => qbMart q b c₀ c₁ (k + 1) ((r₀ + 2 ^ k * (2 * u % 2) : ℕ) : ℤ)) =
              (fun _ => qbMart q b c₀ c₁ (k + 1) (r₀ : ℤ)) := by
            funext u; simp
          rw [this, finExp_const]
        have hc1 : finExp (H - k - 1) (fun u => qbMart q b c₀ c₁ (k + 1) ((r₀ + 2 ^ k * ((1 + 2 * u) % 2) : ℕ) : ℤ)) =
            qbMart q b c₀ c₁ (k + 1) (2 ^ k + (r₀ : ℤ)) := by
          have : (fun u => qbMart q b c₀ c₁ (k + 1) ((r₀ + 2 ^ k * ((1 + 2 * u) % 2) : ℕ) : ℤ)) =
              (fun _ => qbMart q b c₀ c₁ (k + 1) (2 ^ k + (r₀ : ℤ))) := by
            funext u
            have hm : (1 + 2 * u) % 2 = 1 := by omega
            rw [hm, mul_one]
            congr 1; push_cast; ring
          rw [this, finExp_const]
        rw [hc0, hc1]; ring
      have hrhs : finExp (H - k) (fun u => qbMart q b c₀ c₁ (min (τ (r₀ + 2 ^ k * u)) k) ((r₀ + 2 ^ k * u : ℕ) : ℤ)) =
          qbMart q b c₀ c₁ k (r₀ : ℤ) := by
        have hfn : (fun u => qbMart q b c₀ c₁ (min (τ (r₀ + 2 ^ k * u)) k) ((r₀ + 2 ^ k * u : ℕ) : ℤ)) =
            (fun _ => qbMart q b c₀ c₁ k (r₀ : ℤ)) := by
          funext u
          rw [min_eq_right (by have := hge u; omega)]
          unfold qbMart
          have h1 : ((r₀ + 2 ^ k * u : ℕ) : ℤ) = 2 ^ k * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
          rw [h1, (T_qb_iterate_linear hq hb k _ _).1]
        rw [hfn, finExp_const]
      rw [hlhs, hrhs, qbMart_step_avg hq hb hpos k (r₀ : ℤ)]
  have hall : ∀ k ≤ H, finExp H (fun r => qbMart q b c₀ c₁ (min (τ r) k) (r : ℤ)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (fun r => qbMart q b c₀ c₁ (min (τ r) 0) (r : ℤ)) = (fun _ => 1) := by
        funext r; simp [qbMart, K_qb]
      rw [this, finExp_const]
    | succ k ih =>
      intro hk
      rw [hstep k (by omega), ih (by omega)]
  have hH := hall H le_rfl
  have hmin : (fun r => qbMart q b c₀ c₁ (min (τ r) H) (r : ℤ)) =
      (fun r => qbMart q b c₀ c₁ (τ r) (r : ℤ)) := by
    funext r; rw [min_eq_left (hτ.1 r)]
  rwa [hmin] at hH

/-- Exact trajectory expansion for `T_{q,b}^[t]` over `ℝ`. -/
private lemma T_qb_iterate_exact_real {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (t : ℕ) (z : ℤ) :
    ((T_qb q b)^[t] z : ℝ) =
      ((q : ℝ) ^ (K_qb q b t z) / (2 : ℝ) ^ t) * (z : ℝ) +
      (b : ℝ) * ∑ j ∈ Finset.range t,
        (isOddBit ((T_qb q b)^[j] z) : ℝ) *
          ((q : ℝ) ^ (K_qb q b t z - K_qb q b (j + 1) z) / (2 : ℝ) ^ (t - j)) := by
  induction t with
  | zero => simp [K_qb]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1step : ∀ w : ℤ, (T_qb q b w : ℝ) =
        ((q : ℝ) ^ (isOddBit w) / 2) * (w : ℝ) + ((b : ℝ) / 2) * (isOddBit w : ℝ) := by
      intro w
      obtain ⟨q', hq'⟩ := hq
      obtain ⟨b', hb'⟩ := hb
      unfold T_qb isOddBit
      by_cases hw : w % 2 = 0
      · simp only [hw, ↓reduceIte, pow_zero, Nat.cast_zero, mul_zero, add_zero]
        have : w = 2 * (w / 2) := by omega
        have hz : (w : ℝ) = 2 * ((w / 2 : ℤ) : ℝ) := by exact_mod_cast this
        linarith
      · simp only [hw, ↓reduceIte, pow_one, Nat.cast_one, mul_one]
        have hq_mod : (q : ℤ) % 2 = 1 := by rw [hq']; push_cast; omega
        have hb_mod : b % 2 = 1 := by rw [hb']; omega
        have hw_mod : w % 2 = 1 := by omega
        have hev : ((q : ℤ) * w + b) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hq_mod, hw_mod, hb_mod]; norm_num
        have : (q : ℤ) * w + b = 2 * (((q : ℤ) * w + b) / 2) := by omega
        have hz : (q : ℝ) * (w : ℝ) + (b : ℝ) = 2 * ((((q : ℤ) * w + b) / 2 : ℤ) : ℝ) := by
          exact_mod_cast this
        linarith
    rw [h1step ((T_qb q b)^[t] z), ih, K_qb_succ, Finset.sum_range_succ, mul_add]
    have hterm_last : ((b : ℝ) / 2) * (isOddBit ((T_qb q b)^[t] z) : ℝ) =
        (b : ℝ) * ((isOddBit ((T_qb q b)^[t] z) : ℝ) *
          ((q : ℝ) ^ (K_qb q b t z + isOddBit ((T_qb q b)^[t] z) - K_qb q b (t + 1) z) /
            (2 : ℝ) ^ (t + 1 - t))) := by
      rw [K_qb_succ, Nat.sub_self, pow_zero, show t + 1 - t = 1 by omega, pow_one]
      ring
    have hterm_sum : ((q : ℝ) ^ isOddBit ((T_qb q b)^[t] z) / 2) *
          ((b : ℝ) * ∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] z) : ℝ) *
            ((q : ℝ) ^ (K_qb q b t z - K_qb q b (j + 1) z) / (2 : ℝ) ^ (t - j))) =
        (b : ℝ) * ∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] z) : ℝ) *
          ((q : ℝ) ^ (K_qb q b t z + isOddBit ((T_qb q b)^[t] z) - K_qb q b (j + 1) z) /
            (2 : ℝ) ^ (t + 1 - j)) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < t := Finset.mem_range.mp hj
      have hK_le : K_qb q b (j + 1) z ≤ K_qb q b t z := by
        unfold K_qb
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
      have hsub1 : K_qb q b t z + isOddBit ((T_qb q b)^[t] z) - K_qb q b (j + 1) z =
          (K_qb q b t z - K_qb q b (j + 1) z) + isOddBit ((T_qb q b)^[t] z) := by omega
      have hsub2 : t + 1 - j = (t - j) + 1 := by omega
      rw [hsub1, hsub2, pow_add, pow_succ]
      ring
    have hmain : ((q : ℝ) ^ isOddBit ((T_qb q b)^[t] z) / 2) *
          (((q : ℝ) ^ K_qb q b t z / (2 : ℝ) ^ t) * (z : ℝ)) =
        ((q : ℝ) ^ (K_qb q b t z + isOddBit ((T_qb q b)^[t] z)) / (2 : ℝ) ^ (t + 1)) * (z : ℝ) := by
      rw [pow_add, pow_succ]; ring
    rw [mul_add, hmain, hterm_sum, hterm_last]
    ring

/-- Exact excursion ratio formula when `K_{q,b}(t, r + δ) = K_{q,b}(t, r)`. -/
private lemma T_qb_diff_div_M {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (hq1 : 1 ≤ q)
    (δ : ℤ) (t : ℕ) (r : ℤ) (hK : K_qb q b t (r + δ) = K_qb q b t r) :
    let M : ℝ := (q : ℝ) ^ (K_qb q b t r) / (2 : ℝ) ^ t
    (((T_qb q b)^[t] (r + δ) - (T_qb q b)^[t] r : ℤ) : ℝ) / M =
      (δ : ℝ) + (b : ℝ) * ∑ j ∈ Finset.range t,
        ((isOddBit ((T_qb q b)^[j] (r + δ)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q b (j + 1) (r + δ))) -
         (isOddBit ((T_qb q b)^[j] r) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q b (j + 1) r))) := by
  intro M
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  rw [Int.cast_sub, T_qb_iterate_exact_real hq hb t (r + δ), T_qb_iterate_exact_real hq hb t r, hK]
  have hterm : ∀ (z : ℤ), K_qb q b t z = K_qb q b t r →
      (∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] z) : ℝ) *
        ((q : ℝ) ^ (K_qb q b t r - K_qb q b (j + 1) z) / (2 : ℝ) ^ (t - j))) / M =
      ∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] z) : ℝ) *
        ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q b (j + 1) z)) := by
    intro z hz
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hK_le : K_qb q b (j + 1) z ≤ K_qb q b t r := by
      rw [← hz]; unfold K_qb
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    have hqp : (q : ℝ) ^ K_qb q b t r =
        (q : ℝ) ^ (K_qb q b t r - K_qb q b (j + 1) z) * (q : ℝ) ^ (K_qb q b (j + 1) z) := by
      rw [← pow_add, Nat.sub_add_cancel hK_le]
    have h2p : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_lt.le]
    dsimp only [M]
    rw [hqp, h2p]
    field_simp
  have h1 := hterm (r + δ) hK
  have h2 := hterm r rfl
  let S1 : ℝ := ∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] (r + δ)) : ℝ) *
      ((q : ℝ) ^ (K_qb q b t r - K_qb q b (j + 1) (r + δ)) / (2 : ℝ) ^ (t - j))
  let S2 : ℝ := ∑ j ∈ Finset.range t, (isOddBit ((T_qb q b)^[j] r) : ℝ) *
      ((q : ℝ) ^ (K_qb q b t r - K_qb q b (j + 1) r) / (2 : ℝ) ^ (t - j))
  have hsub_sum : ((b : ℝ) * S1 - (b : ℝ) * S2) / M =
      (b : ℝ) * ∑ j ∈ Finset.range t,
        ((isOddBit ((T_qb q b)^[j] (r + δ)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q b (j + 1) (r + δ))) -
         (isOddBit ((T_qb q b)^[j] r) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q b (j + 1) r))) := by
    dsimp only [S1, S2]
    rw [sub_div, mul_div_assoc, mul_div_assoc, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  have hmain : (M * ((r + δ : ℤ) : ℝ) - M * (r : ℝ)) / M = (δ : ℝ) := by
    push_cast; field_simp [ne_of_gt hM_pos]; ring
  change (M * ((r + δ : ℤ) : ℝ) + (b : ℝ) * S1 - (M * (r : ℝ) + (b : ℝ) * S2)) / M = _
  calc (M * ((r + δ : ℤ) : ℝ) + (b : ℝ) * S1 - (M * (r : ℝ) + (b : ℝ) * S2)) / M
      = (M * ((r + δ : ℤ) : ℝ) - M * (r : ℝ)) / M + ((b : ℝ) * S1 - (b : ℝ) * S2) / M := by ring
    _ = (δ : ℝ) + (b : ℝ) * ∑ j ∈ Finset.range t, _ := by rw [hmain, hsub_sum]

/-- First return time `τ₁ ∈ {1, ..., H}` where `D_{q,b}(t, r) = 0`, or `H` if none exists. -/
private noncomputable def firstReturn (q : ℕ) (b : ℤ) (δ : ℤ) (H : ℕ) (r : ℕ) : ℕ :=
  if h : ∃ t ∈ Finset.Icc 1 H, K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) then
    ((Finset.Icc 1 H).filter (fun t => K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ))).min'
      (let ⟨t, ht, hK⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨ht, hK⟩⟩)
  else H

/-- Event that a first return occurs in `{1, ..., H}`. -/
private def hasFirstReturn (q : ℕ) (b : ℤ) (δ : ℤ) (H : ℕ) (r : ℕ) : Prop :=
  ∃ t ∈ Finset.Icc 1 H, K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ)

private lemma K_qb_modEq_nat {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (t : ℕ) (δ : ℤ)
    {r₁ r₂ : ℕ} (h : r₁ % 2 ^ t = r₂ % 2 ^ t) :
    K_qb q b t ((r₁ : ℤ) + δ) = K_qb q b t ((r₂ : ℤ) + δ) := by
  have h1 : (r₁ : ℤ) + δ = 2 ^ t * ((r₁ / 2 ^ t : ℕ) : ℤ) + ((r₁ % 2 ^ t : ℕ) : ℤ) + δ := by
    have := Nat.div_add_mod r₁ (2 ^ t)
    have hz : (r₁ : ℤ) = 2 ^ t * ((r₁ / 2 ^ t : ℕ) : ℤ) + ((r₁ % 2 ^ t : ℕ) : ℤ) := by
      exact_mod_cast this.symm
    linarith
  have h2 : (r₂ : ℤ) + δ = 2 ^ t * ((r₂ / 2 ^ t : ℕ) : ℤ) + ((r₂ % 2 ^ t : ℕ) : ℤ) + δ := by
    have := Nat.div_add_mod r₂ (2 ^ t)
    have hz : (r₂ : ℤ) = 2 ^ t * ((r₂ / 2 ^ t : ℕ) : ℤ) + ((r₂ % 2 ^ t : ℕ) : ℤ) := by
      exact_mod_cast this.symm
    linarith
  rw [h1, h2, add_assoc, add_assoc, (T_qb_iterate_linear hq hb t _ _).1,
    (T_qb_iterate_linear hq hb t _ _).1, h]

private lemma firstReturn_isStoppingTime {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) (H : ℕ) :
    IsStoppingTime H (firstReturn q b δ H) := by
  constructor
  · intro r
    unfold firstReturn
    split_ifs with h
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2
    · exact le_rfl
  · intro t ht r₁ r₂ hmod
    have hK_le : ∀ s ≤ t, K_qb q b s ((r₁ : ℤ) + δ) = K_qb q b s ((r₂ : ℤ) + δ) ∧
        K_qb q b s (r₁ : ℤ) = K_qb q b s (r₂ : ℤ) := by
      intro s hs
      have hms : r₁ % 2 ^ s = r₂ % 2 ^ s := by
        rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 hs),
          ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 hs), hmod]
      exact ⟨K_qb_modEq_nat hq hb s δ hms, by simpa using K_qb_modEq_nat hq hb s 0 hms⟩
    have hiff_lt : ∀ r : ℕ, (firstReturn q b δ H r = t) ↔
        if t = H then (∀ s ∈ Finset.Ico 1 H, K_qb q b s ((r : ℤ) + δ) ≠ K_qb q b s (r : ℤ))
        else (1 ≤ t ∧ K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) ∧
              ∀ s ∈ Finset.Ico 1 t, K_qb q b s ((r : ℤ) + δ) ≠ K_qb q b s (r : ℤ)) := by
      intro r
      by_cases htH : t = H
      · subst htH
        simp only [↓reduceIte]
        unfold firstReturn
        split_ifs with h
        · constructor
          · intro hmin s hs
            have hle := Finset.min'_le ((Finset.Icc 1 t).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ)))
            intro hK
            have hmem : s ∈ (Finset.Icc 1 t).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.le⟩, hK⟩
            have := hle s hmem
            have := (Finset.mem_Ico.mp hs).2
            omega
          · intro hno
            have hne : ((Finset.Icc 1 t).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))).Nonempty :=
              let ⟨s, hs, hK⟩ := h; ⟨s, Finset.mem_filter.mpr ⟨hs, hK⟩⟩
            have hmem := Finset.min'_mem ((Finset.Icc 1 t).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))) hne
            rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
            rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
            by_contra hne'
            exact hno _ (Finset.mem_Ico.mpr ⟨h1, by omega⟩) hK
        · constructor
          · intro _ s hs hK
            exact h ⟨s, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.le⟩, hK⟩
          · intro _; rfl
      · simp only [htH, ↓reduceIte]
        unfold firstReturn
        split_ifs with h
        · constructor
          · intro hmin
            have hne : ((Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))).Nonempty := by
              obtain ⟨s, hs, hK⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hK⟩⟩
            have hmem := Finset.min'_mem ((Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))) hne
            rw [hmin] at hmem
            rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
            refine ⟨(Finset.mem_Icc.mp hIcc).1, hK, fun s hs hKs => ?_⟩
            have hle := Finset.min'_le ((Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))) s
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs).1, by have := (Finset.mem_Ico.mp hs).2; omega⟩, hKs⟩)
            have := (Finset.mem_Ico.mp hs).2
            omega
          · rintro ⟨ht1, hKt, hno⟩
            have hne : ((Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))).Nonempty := by
              obtain ⟨s, hs, hK⟩ := h; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hK⟩⟩
            apply le_antisymm
            · exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht⟩, hKt⟩)
            · by_contra hlt
              have hmem := Finset.min'_mem ((Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ))) hne
              rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
              exact hno _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hIcc).1, by omega⟩) hK
        · constructor
          · intro hEq; exact False.elim (htH hEq.symm)
          · rintro ⟨ht1, hKt, _⟩; exact False.elim (h ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht⟩, hKt⟩)
    rw [hiff_lt r₁, hiff_lt r₂]
    by_cases htH : t = H
    · simp only [htH, ↓reduceIte]
      constructor <;> intro h s hs <;>
        have hle : s ≤ t := by have := (Finset.mem_Ico.mp hs).2; omega
      · rw [← (hK_le s hle).1, ← (hK_le s hle).2]; exact h s hs
      · rw [(hK_le s hle).1, (hK_le s hle).2]; exact h s hs
    · simp only [htH, ↓reduceIte]
      have hKt := hK_le t le_rfl
      constructor <;> rintro ⟨ht1, hK, hno⟩
      · refine ⟨ht1, by rw [← hKt.1, ← hKt.2]; exact hK, fun s hs => ?_⟩
        have hle : s ≤ t := (Finset.mem_Ico.mp hs).2.le
        rw [← (hK_le s hle).1, ← (hK_le s hle).2]; exact hno s hs
      · refine ⟨ht1, by rw [hKt.1, hKt.2]; exact hK, fun s hs => ?_⟩
        have hle : s ≤ t := (Finset.mem_Ico.mp hs).2.le
        rw [(hK_le s hle).1, (hK_le s hle).2]; exact hno s hs

private lemma c_qb_eq_finExp (q : ℕ) (b : ℤ) (δ : ℤ) (H : ℕ) :
    c_qb q b δ H = finExp H (fun r => if coalPred_qb q b δ H (r : ℤ) then 1 else 0) := by
  unfold c_qb finExp
  rw [Finset.sum_boole]
  ring

private lemma firstReturn_mem_of_hasFirstReturn {q : ℕ} {b : ℤ} {δ : ℤ} {H r : ℕ}
    (hr : hasFirstReturn q b δ H r) :
    firstReturn q b δ H r ∈
      (Finset.Icc 1 H).filter (fun s => K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ)) := by
  unfold firstReturn
  have hr' : ∃ t ∈ Finset.Icc 1 H, K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) := hr
  simp only [hr', ↓reduceDIte]
  exact Finset.min'_mem _ _

private lemma firstReturn_le_of_mem {q : ℕ} {b : ℤ} {δ : ℤ} {H r s : ℕ}
    (hs : s ∈ Finset.Icc 1 H) (hK : K_qb q b s ((r : ℤ) + δ) = K_qb q b s (r : ℤ)) :
    firstReturn q b δ H r ≤ s := by
  unfold firstReturn
  have hr' : ∃ t ∈ Finset.Icc 1 H, K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) := ⟨s, hs, hK⟩
  simp only [hr', ↓reduceDIte]
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hs, hK⟩)

/-- Exact 1-step return decomposition of `c_qb q b δ H` (finite-horizon Strong Markov!). -/
private lemma c_qb_firstReturn_decomp {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) {H : ℕ} (hH : 1 ≤ H) :
    c_qb q b δ H =
      finExp H (fun r =>
        if hasFirstReturn q b δ H r then
          let t := firstReturn q b δ H r
          let X1 := (T_qb q b)^[t] ((r : ℤ) + δ) - (T_qb q b)^[t] (r : ℤ)
          c_qb q b X1 (H - t)
        else 0) := by
  have hret_K : ∀ r : ℕ, hasFirstReturn q b δ H r →
      let t := firstReturn q b δ H r
      1 ≤ t ∧ t ≤ H ∧ K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) ∧
      ∀ s ∈ Finset.Ico 1 t, K_qb q b s ((r : ℤ) + δ) ≠ K_qb q b s (r : ℤ) := by
    intro r hr
    have hmem := firstReturn_mem_of_hasFirstReturn hr
    rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h1, h2⟩
    refine ⟨h1, h2, hK, fun s hs hKs => ?_⟩
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hlt : s < firstReturn q b δ H r := (Finset.mem_Ico.mp hs).2
    have hle := firstReturn_le_of_mem (q := q) (b := b) (δ := δ) (H := H) (r := r)
      (Finset.mem_Icc.mpr ⟨hs1, by omega⟩) hKs
    omega
  -- Express both sides as a sum over t ∈ Icc 1 H of the slice {hasFirstReturn ∧ firstReturn = t}
  rw [c_qb_eq_finExp]
  have hpart : ∀ (f : ℕ → ℝ), (∀ r < 2 ^ H, ¬ hasFirstReturn q b δ H r → f r = 0) →
      finExp H f = ∑ t ∈ Finset.Icc 1 H,
        finExp H (fun r => if hasFirstReturn q b δ H r ∧ firstReturn q b δ H r = t then f r else 0) := by
    intro f hf0
    rw [← finExp_sum]
    unfold finExp
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only
    by_cases hret : hasFirstReturn q b δ H r
    · have hrt := hret_K r hret
      symm
      rw [Finset.sum_eq_single (firstReturn q b δ H r)]
      · simp only [hret, and_self, ↓reduceIte]
      · intro t _ hne
        have : ¬ (hasFirstReturn q b δ H r ∧ firstReturn q b δ H r = t) := fun h => hne h.2.symm
        simp only [this, ↓reduceIte]
      · intro hnot
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hrt.1, hrt.2.1⟩))
    · rw [hf0 r (Finset.mem_range.mp hr) hret]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [hret, false_and, ↓reduceIte]
  rw [hpart (fun r => if coalPred_qb q b δ H (r : ℤ) then 1 else 0) (fun r _ hno => by
      have hnc : ¬ coalPred_qb q b δ H (r : ℤ) := fun hc =>
        hno ⟨H, Finset.mem_Icc.mpr ⟨hH, le_rfl⟩, hc.1.symm⟩
      simp only [hnc, ↓reduceIte]),
    hpart _ (fun r _ hno => by simp only [hno, ↓reduceIte])]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
  rw [finExp_split htH, finExp_split htH]
  congr 1
  refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  -- Predicate (hasFirstReturn ∧ firstReturn = t) depends ONLY on r mod 2^t!
  have hpred_eq : ∀ u : ℕ,
      (hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧ firstReturn q b δ H (r₀ + 2 ^ t * u) = t) ↔
      (hasFirstReturn q b δ H r₀ ∧ firstReturn q b δ H r₀ = t) := by
    intro u
    have hmod_t : (r₀ + 2 ^ t * u) % 2 ^ t = r₀ % 2 ^ t := Nat.add_mul_mod_self_left _ _ _
    have hK_le : ∀ s ≤ t, K_qb q b s (((r₀ + 2 ^ t * u : ℕ) : ℤ) + δ) = K_qb q b s ((r₀ : ℤ) + δ) ∧
        K_qb q b s ((r₀ + 2 ^ t * u : ℕ) : ℤ) = K_qb q b s (r₀ : ℤ) := by
      intro s hs
      have hms : (r₀ + 2 ^ t * u) % 2 ^ s = r₀ % 2 ^ s := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hs),
          ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 hs), hmod_t]
      exact ⟨K_qb_modEq_nat hq hb s δ hms, by simpa using K_qb_modEq_nat hq hb s 0 hms⟩
    have hchar : ∀ r : ℕ, (hasFirstReturn q b δ H r ∧ firstReturn q b δ H r = t) ↔
        (K_qb q b t ((r : ℤ) + δ) = K_qb q b t (r : ℤ) ∧
         ∀ s ∈ Finset.Ico 1 t, K_qb q b s ((r : ℤ) + δ) ≠ K_qb q b s (r : ℤ)) := by
      intro r
      constructor
      · rintro ⟨hr, hft⟩
        have h := hret_K r hr
        rw [hft] at h
        exact ⟨h.2.2.1, h.2.2.2⟩
      · rintro ⟨hKt, hno⟩
        have hret : hasFirstReturn q b δ H r := ⟨t, ht, hKt⟩
        refine ⟨hret, ?_⟩
        apply le_antisymm
        · exact firstReturn_le_of_mem ht hKt
        · by_contra hlt
          have hmem := firstReturn_mem_of_hasFirstReturn hret
          rcases Finset.mem_filter.mp hmem with ⟨hIcc, hKs⟩
          exact hno _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hIcc).1, by omega⟩) hKs
    rw [hchar, hchar]
    have hKt := hK_le t le_rfl
    constructor <;> rintro ⟨hK, hno⟩
    · refine ⟨by rw [← hKt.1, ← hKt.2]; exact hK, fun s hs => ?_⟩
      have hle : s ≤ t := (Finset.mem_Ico.mp hs).2.le
      rw [← (hK_le s hle).1, ← (hK_le s hle).2]; exact hno s hs
    · refine ⟨by rw [hKt.1, hKt.2]; exact hK, fun s hs => ?_⟩
      have hle : s ≤ t := (Finset.mem_Ico.mp hs).2.le
      rw [(hK_le s hle).1, (hK_le s hle).2]; exact hno s hs
  by_cases hp0 : hasFirstReturn q b δ H r₀ ∧ firstReturn q b δ H r₀ = t
  · have hKt : K_qb q b t ((r₀ : ℤ) + δ) = K_qb q b t (r₀ : ℤ) := by
      have h := hret_K r₀ hp0.1; rw [hp0.2] at h; exact h.2.2.1
    let X1 : ℤ := (T_qb q b)^[t] ((r₀ : ℤ) + δ) - (T_qb q b)^[t] (r₀ : ℤ)
    -- On this fiber, every u gives the EXACT same X1 and coalPred_qb at H reduces to coalPred_qb X1 (H - t) at x_t(r₀ + 2^t u)!
    have hrhs_eq : finExp (H - t) (fun u =>
        if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧ firstReturn q b δ H (r₀ + 2 ^ t * u) = t then
          if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) then
            c_qb q b ((T_qb q b)^[firstReturn q b δ H (r₀ + 2 ^ t * u)] (((r₀ + 2 ^ t * u : ℕ) : ℤ) + δ) -
              (T_qb q b)^[firstReturn q b δ H (r₀ + 2 ^ t * u)] ((r₀ + 2 ^ t * u : ℕ) : ℤ))
              (H - firstReturn q b δ H (r₀ + 2 ^ t * u))
          else 0
        else 0) = c_qb q b X1 (H - t) := by
      have hconst : ∀ u : ℕ,
          (if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧ firstReturn q b δ H (r₀ + 2 ^ t * u) = t then
            if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) then
              c_qb q b ((T_qb q b)^[firstReturn q b δ H (r₀ + 2 ^ t * u)] (((r₀ + 2 ^ t * u : ℕ) : ℤ) + δ) -
                (T_qb q b)^[firstReturn q b δ H (r₀ + 2 ^ t * u)] ((r₀ + 2 ^ t * u : ℕ) : ℤ))
                (H - firstReturn q b δ H (r₀ + 2 ^ t * u))
            else 0
          else 0) = c_qb q b X1 (H - t) := by
        intro u
        have hpu := (hpred_eq u).mpr hp0
        simp only [hpu, and_self, ↓reduceIte]
        have h1 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) = 2 ^ t * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
        have h2 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) + δ = 2 ^ t * (u : ℤ) + ((r₀ : ℤ) + δ) := by push_cast; ring
        rw [h2, h1, (T_qb_iterate_linear hq hb t _ _).2, (T_qb_iterate_linear hq hb t _ _).2, hKt]
        have hdiff : (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ) + (T_qb q b)^[t] ((r₀ : ℤ) + δ) -
            ((q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ) + (T_qb q b)^[t] (r₀ : ℤ)) = X1 := by
          dsimp only [X1]; ring
        rw [hdiff]
      simp_rw [hconst]
      exact finExp_const (H - t) _
    have hlhs_eq : finExp (H - t) (fun u =>
        if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧ firstReturn q b δ H (r₀ + 2 ^ t * u) = t then
          if coalPred_qb q b δ H ((r₀ + 2 ^ t * u : ℕ) : ℤ) then 1 else 0
        else 0) = c_qb q b X1 (H - t) := by
      have hterm_u : ∀ u : ℕ,
          (if hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧ firstReturn q b δ H (r₀ + 2 ^ t * u) = t then
            if coalPred_qb q b δ H ((r₀ + 2 ^ t * u : ℕ) : ℤ) then (1 : ℝ) else 0
          else 0) =
          if coalPred_qb q b X1 (H - t) ((T_qb q b)^[t] (r₀ : ℤ) + (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ))
          then 1 else 0 := by
        intro u
        have hpu := (hpred_eq u).mpr hp0
        simp only [hpu, and_self, ↓reduceIte]
        have hiff : coalPred_qb q b δ H ((r₀ + 2 ^ t * u : ℕ) : ℤ) ↔
            coalPred_qb q b X1 (H - t) ((T_qb q b)^[t] (r₀ : ℤ) + (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ)) := by
          unfold coalPred_qb
          have hH_split : H = t + (H - t) := (Nat.add_sub_cancel' htH).symm
          conv_lhs => rw [hH_split, K_qb_add, K_qb_add, add_comm t (H - t),
            Function.iterate_add_apply, Function.iterate_add_apply]
          have h1 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) = 2 ^ t * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
          have h2 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) + δ = 2 ^ t * (u : ℤ) + ((r₀ : ℤ) + δ) := by push_cast; ring
          rw [h2, h1, (T_qb_iterate_linear hq hb t _ _).1, (T_qb_iterate_linear hq hb t _ _).1,
            (T_qb_iterate_linear hq hb t _ _).2, (T_qb_iterate_linear hq hb t _ _).2, hKt]
          have hadd_x : (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ) + (T_qb q b)^[t] (r₀ : ℤ) =
              (T_qb q b)^[t] (r₀ : ℤ) + (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ) := by ring
          have hadd_y : (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ) + (T_qb q b)^[t] ((r₀ : ℤ) + δ) =
              ((T_qb q b)^[t] (r₀ : ℤ) + (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ)) + X1 := by
            dsimp only [X1]; ring
          rw [hadd_x, hadd_y]
          constructor
          · rintro ⟨hK, hT⟩; exact ⟨by omega, hT⟩
          · rintro ⟨hK, hT⟩; exact ⟨by omega, hT⟩
        by_cases hc : coalPred_qb q b X1 (H - t) ((T_qb q b)^[t] (r₀ : ℤ) + (q : ℤ) ^ K_qb q b t (r₀ : ℤ) * (u : ℤ))
        · simp only [hc, hiff.mpr hc, ↓reduceIte]
        · have hc' : ¬ coalPred_qb q b δ H ((r₀ + 2 ^ t * u : ℕ) : ℤ) := fun h => hc (hiff.mp h)
          simp only [hc, hc', ↓reduceIte]
      simp_rw [hterm_u]
      have hqK_odd : Odd ((q : ℤ) ^ K_qb q b t (r₀ : ℤ)) := by
        obtain ⟨m, rfl⟩ := hq
        exact Odd.pow ⟨m, by push_cast; ring⟩
      rw [finExp_affine_odd_bij (H - t) ((T_qb q b)^[t] (r₀ : ℤ)) _ hqK_odd
        (fun x => if coalPred_qb q b X1 (H - t) x then 1 else 0)
        (fun x y hxy => by
          have hiff := coalPred_qb_modEq hq hb X1 (H - t) hxy
          by_cases hx : coalPred_qb q b X1 (H - t) x
          · simp only [hx, hiff.mp hx, ↓reduceIte]
          · have hy : ¬ coalPred_qb q b X1 (H - t) y := fun h => hx (hiff.mpr h)
            simp only [hx, hy, ↓reduceIte])]
      rw [← c_qb_eq_finExp]
    rw [hlhs_eq, hrhs_eq]
  · have hzero : ∀ u : ℕ, ¬ (hasFirstReturn q b δ H (r₀ + 2 ^ t * u) ∧
        firstReturn q b δ H (r₀ + 2 ^ t * u) = t) := fun u h => hp0 ((hpred_eq u).mp h)
    simp only [hzero, ↓reduceIte]

/-- Monotonicity of `c_qb q b δ L` in the horizon `L` for odd `q, b`. -/
private lemma c_qb_mono {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (δ : ℤ)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    c_qb q b δ L₁ ≤ c_qb q b δ L₂ := by
  have hstep : ∀ L : ℕ, c_qb q b δ L ≤ c_qb q b δ (L + 1) := by
    intro L
    rw [c_qb_eq_finExp, c_qb_eq_finExp, finExp_split (t := L) (H := L + 1) (by omega)]
    unfold finExp
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun r₀ _ => ?_
    by_cases hc : coalPred_qb q b δ L (r₀ : ℤ)
    · simp only [hc, ↓reduceIte]
      have hall : ∀ u : ℕ, coalPred_qb q b δ (L + 1) ((r₀ + 2 ^ L * u : ℕ) : ℤ) := by
        intro u
        have hper : coalPred_qb q b δ L ((r₀ + 2 ^ L * u : ℕ) : ℤ) := by
          have h1' : ((r₀ + 2 ^ L * u : ℕ) : ℤ) = 2 ^ L * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
          rw [h1', coalPred_qb_periodic hq hb]
          exact hc
        unfold coalPred_qb at hper ⊢
        rw [K_qb_succ, K_qb_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', hper.1, hper.2]
        exact ⟨rfl, rfl⟩
      have hfn : (fun u => if coalPred_qb q b δ (L + 1) ((r₀ + 2 ^ L * u : ℕ) : ℤ) then (1 : ℝ) else 0) =
          (fun _ => 1) := funext fun u => by simp only [hall u, ↓reduceIte]
      rw [hfn]
      have : ((2 ^ (L + 1 - L) : ℝ))⁻¹ * ∑ _ ∈ Finset.range (2 ^ (L + 1 - L)), (1 : ℝ) = 1 :=
        finExp_const (L + 1 - L) 1
      exact this.ge
    · simp only [hc, ↓reduceIte]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  induction hL with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hstep m)

/-- Exact cylinder upper bound: if `K_{q,b}(s, r₀ + δ) = K_{q,b}(s, r₀)` with offset
`Y = T_{q,b}^s(r₀ + δ) - T_{q,b}^s(r₀)`, then for all `L ≥ s`,
`c_{q,b}^{(δ)}(L) ≤ 1 - 2^{-s} (1 - c_{q,b}^{(Y)}(L - s))`. -/
private lemma c_qb_le_one_sub_cylinder {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (δ : ℤ) (s : ℕ) (r₀ : ℤ) (hK : K_qb q b s (r₀ + δ) = K_qb q b s r₀) :
    let Y := (T_qb q b)^[s] (r₀ + δ) - (T_qb q b)^[s] r₀
    ∀ L : ℕ, s ≤ L →
      c_qb q b δ L ≤ 1 - ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q b Y (L - s)) := by
  intro Y L hsL
  -- Reduce r₀ to r₀' = (r₀ % 2^s).toNat ∈ Finset.range (2^s)
  have h2s_pos : (0 : ℤ) < (2 ^ s : ℤ) := by positivity
  let r₀' : ℕ := (r₀ % (2 ^ s : ℤ)).toNat
  have hnn : 0 ≤ r₀ % (2 ^ s : ℤ) := Int.emod_nonneg r₀ (ne_of_gt h2s_pos)
  have hlt : r₀ % (2 ^ s : ℤ) < (2 ^ s : ℤ) := Int.emod_lt_of_pos r₀ h2s_pos
  have hr₀'_z : (r₀' : ℤ) = r₀ % (2 ^ s : ℤ) := Int.toNat_of_nonneg hnn
  have hr₀'_lt : r₀' < 2 ^ s := by
    have : (r₀' : ℤ) < ((2 ^ s : ℕ) : ℤ) := by rw [hr₀'_z]; exact_mod_cast hlt
    exact_mod_cast this
  have hr₀_eq : r₀ = 2 ^ s * (r₀ / 2 ^ s) + (r₀' : ℤ) := by
    rw [hr₀'_z]; linarith [Int.mul_ediv_add_emod r₀ (2 ^ s : ℤ)]
  have hK' : K_qb q b s ((r₀' : ℤ) + δ) = K_qb q b s (r₀' : ℤ) := by
    have h1 := (T_qb_iterate_linear hq hb s (r₀ / 2 ^ s) (r₀' : ℤ)).1
    have h2 := (T_qb_iterate_linear hq hb s (r₀ / 2 ^ s) ((r₀' : ℤ) + δ)).1
    have hadd : 2 ^ s * (r₀ / 2 ^ s) + (r₀' : ℤ) + δ = 2 ^ s * (r₀ / 2 ^ s) + ((r₀' : ℤ) + δ) := by ring
    rw [hr₀_eq, hadd, h1, h2] at hK
    exact hK
  have hY' : (T_qb q b)^[s] ((r₀' : ℤ) + δ) - (T_qb q b)^[s] (r₀' : ℤ) = Y := by
    dsimp only [Y]
    have h1 := (T_qb_iterate_linear hq hb s (r₀ / 2 ^ s) (r₀' : ℤ)).2
    have h2 := (T_qb_iterate_linear hq hb s (r₀ / 2 ^ s) ((r₀' : ℤ) + δ)).2
    have hadd : 2 ^ s * (r₀ / 2 ^ s) + (r₀' : ℤ) + δ = 2 ^ s * (r₀ / 2 ^ s) + ((r₀' : ℤ) + δ) := by ring
    rw [hr₀_eq, hadd, h1, h2, hK']; ring
  -- Split c_qb q b δ L over r ∈ range (2^s)
  rw [c_qb_eq_finExp, finExp_split hsL]
  have hfiber_le : ∀ r ∈ Finset.range (2 ^ s),
      finExp (L - s) (fun u => if coalPred_qb q b δ L ((r + 2 ^ s * u : ℕ) : ℤ) then 1 else 0) ≤
      if r = r₀' then c_qb q b Y (L - s) else 1 := by
    intro r _
    by_cases hr : r = r₀'
    · subst hr
      simp only [↓reduceIte]
      have hterm_u : ∀ u : ℕ,
          (if coalPred_qb q b δ L ((r₀' + 2 ^ s * u : ℕ) : ℤ) then (1 : ℝ) else 0) =
          if coalPred_qb q b Y (L - s) ((T_qb q b)^[s] (r₀' : ℤ) + (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ))
          then 1 else 0 := by
        intro u
        have hiff : coalPred_qb q b δ L ((r₀' + 2 ^ s * u : ℕ) : ℤ) ↔
            coalPred_qb q b Y (L - s) ((T_qb q b)^[s] (r₀' : ℤ) + (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ)) := by
          unfold coalPred_qb
          have hL_split : L = s + (L - s) := (Nat.add_sub_cancel' hsL).symm
          conv_lhs => rw [hL_split, K_qb_add, K_qb_add, add_comm s (L - s),
            Function.iterate_add_apply, Function.iterate_add_apply]
          have ha1 : ((r₀' + 2 ^ s * u : ℕ) : ℤ) = 2 ^ s * (u : ℤ) + (r₀' : ℤ) := by push_cast; ring
          have ha2 : ((r₀' + 2 ^ s * u : ℕ) : ℤ) + δ = 2 ^ s * (u : ℤ) + ((r₀' : ℤ) + δ) := by push_cast; ring
          rw [ha2, ha1, (T_qb_iterate_linear hq hb s _ _).1, (T_qb_iterate_linear hq hb s _ _).1,
            (T_qb_iterate_linear hq hb s _ _).2, (T_qb_iterate_linear hq hb s _ _).2, hK']
          have hx : (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ) + (T_qb q b)^[s] (r₀' : ℤ) =
              (T_qb q b)^[s] (r₀' : ℤ) + (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ) := by ring
          have hy : (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ) + (T_qb q b)^[s] ((r₀' : ℤ) + δ) =
              ((T_qb q b)^[s] (r₀' : ℤ) + (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ)) + Y := by
            rw [← hY']; ring
          rw [hx, hy]
          constructor
          · rintro ⟨hK0, hT0⟩; exact ⟨by omega, hT0⟩
          · rintro ⟨hK0, hT0⟩; exact ⟨by omega, hT0⟩
        by_cases hc : coalPred_qb q b Y (L - s) ((T_qb q b)^[s] (r₀' : ℤ) + (q : ℤ) ^ K_qb q b s (r₀' : ℤ) * (u : ℤ))
        · simp only [hc, hiff.mpr hc, ↓reduceIte]
        · have hc' : ¬ coalPred_qb q b δ L ((r₀' + 2 ^ s * u : ℕ) : ℤ) := fun h => hc (hiff.mp h)
          simp only [hc, hc', ↓reduceIte]
      simp_rw [hterm_u]
      have hqK_odd : Odd ((q : ℤ) ^ K_qb q b s (r₀' : ℤ)) := by
        obtain ⟨m, rfl⟩ := hq; exact Odd.pow ⟨m, by push_cast; ring⟩
      rw [finExp_affine_odd_bij (L - s) ((T_qb q b)^[s] (r₀' : ℤ)) _ hqK_odd
        (fun x => if coalPred_qb q b Y (L - s) x then 1 else 0)
        (fun x y hxy => by
          have hiff := coalPred_qb_modEq hq hb Y (L - s) hxy
          by_cases hx : coalPred_qb q b Y (L - s) x
          · simp only [hx, hiff.mp hx, ↓reduceIte]
          · have hy : ¬ coalPred_qb q b Y (L - s) y := fun h => hx (hiff.mpr h)
            simp only [hx, hy, ↓reduceIte]),
        ← c_qb_eq_finExp]
    · simp only [hr, ↓reduceIte]
      exact (finExp_mono (fun _ _ => by split_ifs <;> norm_num)).trans_eq (finExp_const (L - s) 1)
  have hsum_le := Finset.sum_le_sum hfiber_le
  have hrhs_sum : ∑ r ∈ Finset.range (2 ^ s), (if r = r₀' then c_qb q b Y (L - s) else 1) =
      (2 ^ s : ℝ) - (1 - c_qb q b Y (L - s)) := by
    have hrewrite : ∀ r ∈ Finset.range (2 ^ s),
        (if r = r₀' then c_qb q b Y (L - s) else (1 : ℝ)) =
        1 - if r = r₀' then (1 - c_qb q b Y (L - s)) else 0 := by
      intro r _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hr₀'_lt, ↓reduceIte]
  calc ((2 ^ s : ℝ))⁻¹ * ∑ r ∈ Finset.range (2 ^ s), _
      ≤ ((2 ^ s : ℝ))⁻¹ * ((2 ^ s : ℝ) - (1 - c_qb q b Y (L - s))) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans_eq hrhs_sum) (by positivity)
    _ = 1 - ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q b Y (L - s)) := by
        rw [mul_sub, inv_mul_cancel₀ (by positivity)]

/-! ### Pillar 1, Theorem 5: Unconditional `q = 3` Uniqueness for Algebraic Coalescence (`Wave 283B Thm 3A`) -/

/-- Exact `c_qb` scaling conjugacy: `c_{q, b}^{(b * δ')}(L) = c_{q, 1}^{(δ')}(L)` for odd `q, b`. -/
private lemma c_qb_scaling_conjugacy {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (δ' : ℤ) (L : ℕ) :
    c_qb q b (b * δ') L = c_qb q 1 δ' L := by
  have hstep : ∀ x : ℤ, T_qb q b (b * x) = b * T_qb q 1 x := by
    intro x
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨q', rfl⟩ := hq
    unfold T_qb
    have hb_mod : (2 * b' + 1) % 2 = 1 := by omega
    have hmod : ((2 * b' + 1) * x) % 2 = 0 ↔ x % 2 = 0 := by
      rw [Int.mul_emod, hb_mod, one_mul, Int.emod_emod]
    by_cases hx : x % 2 = 0
    · simp only [hx, hmod.mpr hx, ↓reduceIte]
      have hx2 : x = 2 * (x / 2) := by omega
      have hmul : (2 * b' + 1) * x = 2 * ((2 * b' + 1) * (x / 2)) := by
        conv_lhs => rw [hx2]
        ring
      rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have hnx : ¬ (((2 * b' + 1) * x) % 2 = 0) := fun h => hx (hmod.mp h)
      simp only [hx, hnx, ↓reduceIte]
      have hx1 : x % 2 = 1 := by omega
      have hq1 : ((2 * q' + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
      have hev : (((2 * q' + 1 : ℕ) : ℤ) * x + 1) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, hq1, hx1]; norm_num
      have h1 : ((2 * q' + 1 : ℕ) : ℤ) * x + 1 = 2 * ((((2 * q' + 1 : ℕ) : ℤ) * x + 1) / 2) := by omega
      have h2 : ((2 * q' + 1 : ℕ) : ℤ) * ((2 * b' + 1) * x) + (2 * b' + 1) =
          2 * ((2 * b' + 1) * ((((2 * q' + 1 : ℕ) : ℤ) * x + 1) / 2)) := by
        calc ((2 * q' + 1 : ℕ) : ℤ) * ((2 * b' + 1) * x) + (2 * b' + 1)
            = (2 * b' + 1) * (((2 * q' + 1 : ℕ) : ℤ) * x + 1) := by ring
          _ = (2 * b' + 1) * (2 * ((((2 * q' + 1 : ℕ) : ℤ) * x + 1) / 2)) := by conv_lhs => rw [h1]
          _ = 2 * ((2 * b' + 1) * ((((2 * q' + 1 : ℕ) : ℤ) * x + 1) / 2)) := by ring
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hiter : ∀ (t : ℕ) (x : ℤ),
      (T_qb q b)^[t] (b * x) = b * (T_qb q 1)^[t] x ∧ K_qb q b t (b * x) = K_qb q 1 t x := by
    intro t x
    induction t with
    | zero => simp [K_qb]
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hstep,
        K_qb_succ, K_qb_succ, ih.2, ih.1]
      refine ⟨rfl, ?_⟩
      congr 1
      unfold isOddBit
      obtain ⟨b', rfl⟩ := hb
      have hb_mod : (2 * b' + 1) % 2 = 1 := by omega
      have hmod : ((2 * b' + 1) * (T_qb q 1)^[t] x) % 2 = 0 ↔ ((T_qb q 1)^[t] x) % 2 = 0 := by
        rw [Int.mul_emod, hb_mod, one_mul, Int.emod_emod]
      by_cases h : ((T_qb q 1)^[t] x) % 2 = 0
      · simp only [h, hmod.mpr h, ↓reduceIte]
      · have h' : ¬ (((2 * b' + 1) * (T_qb q 1)^[t] x) % 2 = 0) := fun h0 => h (hmod.mp h0)
        simp only [h, h', ↓reduceIte]
  have hb_ne : b ≠ 0 := by obtain ⟨b', rfl⟩ := hb; omega
  have hcoal_iff : ∀ u : ℤ, coalPred_qb q b (b * δ') L (b * u) ↔ coalPred_qb q 1 δ' L u := by
    intro u
    unfold coalPred_qb
    have hadd : b * u + b * δ' = b * (u + δ') := by ring
    rw [hadd, (hiter L u).1, (hiter L u).2, (hiter L (u + δ')).1, (hiter L (u + δ')).2]
    exact ⟨fun ⟨hK, hT⟩ => ⟨hK, mul_left_cancel₀ hb_ne hT⟩, fun ⟨hK, hT⟩ => ⟨hK, by rw [hT]⟩⟩
  rw [c_qb_eq_finExp, c_qb_eq_finExp]
  have hbij := finExp_affine_odd_bij L 0 b hb
    (fun x => if coalPred_qb q b (b * δ') L x then 1 else 0)
    (fun x y hxy => by
      have hiff := coalPred_qb_modEq hq hb (b * δ') L hxy
      by_cases hx : coalPred_qb q b (b * δ') L x
      · simp only [hx, hiff.mp hx, ↓reduceIte]
      · have hy : ¬ coalPred_qb q b (b * δ') L y := fun h => hx (hiff.mpr h)
        simp only [hx, hy, ↓reduceIte])
  rw [← hbij]
  refine congrArg (finExp L) (funext fun u => ?_)
  rw [zero_add]
  by_cases hu : coalPred_qb q 1 δ' L (u : ℤ)
  · simp only [hu, (hcoal_iff (u : ℤ)).mpr hu, ↓reduceIte]
  · have hu' : ¬ coalPred_qb q b (b * δ') L (b * (u : ℤ)) := fun h => hu ((hcoal_iff (u : ℤ)).mp h)
    simp only [hu, hu', ↓reduceIte]

/-- Supermartingale contraction constant `φ_q(s) = (2^s + (2/q)^s) / 2` for `q ≥ 5`. -/
private noncomputable def phi_q (q : ℕ) (s : ℝ) : ℝ :=
  ((2 : ℝ) ^ s + (2 / (q : ℝ)) ^ s) / 2

private lemma phi_q_quarter_le {q : ℕ} (hq5 : 5 ≤ q) : phi_q q (1 / 4 : ℝ) ≤ 199 / 200 := by
  unfold phi_q
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h2q : (2 / (q : ℝ)) ^ (1 / 4 : ℝ) ≤ (2 / 5 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_real) (by norm_num)
  -- Check (2^(1/4)) ≤ 119/100 (since (119/100)^4 = 2.0053 > 2) and (2/5)^(1/4) ≤ 796/1000 (since 0.796^4 = 0.4014 > 0.4)!
  -- Sum: (1.19 + 0.796) / 2 = 0.993 ≤ 0.995 = 199/200!
  have h1 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 119 / 100 := by
    have hpow : (2 : ℝ) ≤ (119 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have h2 : (2 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤ 796 / 1000 := by
    have hpow : (2 / 5 : ℝ) ≤ (796 / 1000 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  linarith

private lemma phi_q_eighth_le {q : ℕ} (hq5 : 5 ≤ q) : phi_q q (1 / 8 : ℝ) ≤ 199 / 200 := by
  unfold phi_q
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have h2q : (2 / (q : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 / 5 : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_real) (by norm_num)
  -- Check 2^(1/8) ≤ 1091/1000 (1.091^8 = 2.007 > 2) and (2/5)^(1/8) ≤ 892/1000 (0.892^8 = 0.4005 > 0.4)!
  -- Sum: (1.091 + 0.892) / 2 = 0.9915 ≤ 0.995 = 199/200!
  have h1 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 1091 / 1000 := by
    have hpow : (2 : ℝ) ≤ (1091 / 1000 : ℝ) ^ (8 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have h2 : (2 / 5 : ℝ) ^ (1 / 8 : ℝ) ≤ 892 / 1000 := by
    have hpow : (2 / 5 : ℝ) ≤ (892 / 1000 : ℝ) ^ (8 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  linarith

/-- Supermartingale potential `W_R(X) = if |X| ≤ R then 1 else (R / |X|)^(1/8)`. -/
private noncomputable def supermartW (R : ℝ) (X : ℤ) : ℝ :=
  if |(X : ℝ)| ≤ R then 1 else (R / |(X : ℝ)|) ^ (1 / 8 : ℝ)

private lemma supermartW_le_one {R : ℝ} (hR : 0 < R) (X : ℤ) : supermartW R X ≤ 1 := by
  unfold supermartW
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).mpr h.le) (by norm_num)

private lemma supermartW_nonneg {R : ℝ} (hR : 0 < R) (X : ℤ) : 0 ≤ supermartW R X := by
  unfold supermartW
  split_ifs
  · norm_num
  · positivity

private lemma supermartW_le_rpow {R : ℝ} (hR : 0 < R) {X : ℤ} {a : ℝ} (ha : 0 < a) (hXa : a ≤ |(X : ℝ)|) :
    supermartW R X ≤ (R / a) ^ (1 / 8 : ℝ) := by
  unfold supermartW
  split_ifs with h
  · have hge : 1 ≤ R / a := (one_le_div ha).mpr (hXa.trans h)
    exact Real.one_le_rpow hge (by norm_num)
  · exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hR.le ha hXa) (by norm_num)

/-- Subadditivity of `x ↦ x^(1/4)` on finite sums of nonnegatives. -/
private lemma rpow_quarter_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ (1 / 4 : ℝ) ≤ ∑ i ∈ s, (f i) ^ (1 / 4 : ℝ) := by
  have h2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
    intro a b ha hb
    have hnn : 0 ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by positivity
    have h4 : a + b ≤ (a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      have ha4 : (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hb4 : (b ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = b := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hexp : (a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
          (a ^ (1 / 4 : ℝ)) ^ (4 : ℕ) + (b ^ (1 / 4 : ℝ)) ^ (4 : ℕ) +
          4 * (a ^ (1 / 4 : ℝ)) ^ 3 * b ^ (1 / 4 : ℝ) +
          6 * (a ^ (1 / 4 : ℝ)) ^ 2 * (b ^ (1 / 4 : ℝ)) ^ 2 +
          4 * a ^ (1 / 4 : ℝ) * (b ^ (1 / 4 : ℝ)) ^ 3 := by ring
      rw [hexp, ha4, hb4]
      have hx1 : 0 ≤ 4 * (a ^ (1 / 4 : ℝ)) ^ 3 * b ^ (1 / 4 : ℝ) := by positivity
      have hx2 : 0 ≤ 6 * (a ^ (1 / 4 : ℝ)) ^ 2 * (b ^ (1 / 4 : ℝ)) ^ 2 := by positivity
      have hx3 : 0 ≤ 4 * a ^ (1 / 4 : ℝ) * (b ^ (1 / 4 : ℝ)) ^ 3 := by positivity
      linarith
    have hr := Real.rpow_le_rpow (add_nonneg ha hb) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hnn, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h2 _ _ hfa hfs).trans (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Uniform finite-horizon supermartingale bound for `c_{q, 1}^{(X)}(L) ≤ W_R(X)` at all odd `q ≥ 5`! -/
private lemma c_qb_one_le_supermartW {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) :
    let R : ℝ := (10 : ℝ) ^ (25 : ℕ)
    ∀ (L : ℕ) (X : ℤ), c_qb q 1 X L ≤ supermartW R X := by
  intro R L
  have hR_pos : (0 : ℝ) < R := by dsimp only [R]; norm_num
  have hq1 : 1 ≤ q := by omega
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hb1 : Odd (1 : ℤ) := ⟨0, rfl⟩
  -- Key step: 1-excursion supermartingale inequality for all H ≥ 1 and all X : ℤ!
  have hsuper : ∀ (H : ℕ), 1 ≤ H → ∀ (X : ℤ),
      finExp H (fun r =>
        if hasFirstReturn q 1 X H r then
          let t := firstReturn q 1 X H r
          let X1 := (T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ)
          supermartW R X1
        else 0) ≤ supermartW R X := by
    intro H hH X
    by_cases hXle : |(X : ℝ)| ≤ R
    · have hWR : supermartW R X = 1 := by unfold supermartW; simp only [hXle, ↓reduceIte]
      rw [hWR]
      exact (finExp_mono (fun _ _ => by
        split_ifs
        · exact supermartW_le_one hR_pos _
        · norm_num)).trans_eq (finExp_const H 1)
    · push Not at hXle
      have hX_pos : 0 < |(X : ℝ)| := hR_pos.trans hXle
      have hWR : supermartW R X = (R / |(X : ℝ)|) ^ (1 / 8 : ℝ) := by
        unfold supermartW; have hnot : ¬ (|(X : ℝ)| ≤ R) := not_le.mpr hXle; simp only [hnot, ↓reduceIte]
      -- Unstopped series W(z) = ∑_{j < H} 2^j / q^{K_qb q 1 j z}
      let W (z : ℤ) : ℝ := ∑ j ∈ Finset.range H, (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j z)
      let E (r : ℕ) : ℝ := W ((r : ℤ) + X) + W (r : ℤ)
      -- Bound finExp H (fun r => (W (r : ℤ))^(1/4)) ≤ 200!
      have hW_exp : finExp H (fun r => (W (r : ℤ)) ^ (1 / 4 : ℝ)) ≤ 200 := by
        have hpt : ∀ r : ℕ, r < 2 ^ H → (W (r : ℤ)) ^ (1 / 4 : ℝ) ≤
            ∑ j ∈ Finset.range H, ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ))) ^ (1 / 4 : ℝ) := fun r _ =>
          rpow_quarter_sum_le (Finset.range H) _ (fun _ _ => by positivity)
        have hstep1 := (finExp_mono (H := H) hpt).trans_eq (finExp_sum (Finset.range H) H _)
        -- For each j < H, finExp H ((2^j / q^{K(j)})^(1/4)) = (phi_q q (1/4))^j!
        have hterm_j : ∀ j ∈ Finset.range H,
            finExp H (fun r => ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ))) ^ (1 / 4 : ℝ)) =
            (phi_q q (1 / 4 : ℝ)) ^ j := by
          intro j hj
          have hjH : j ≤ H := (Finset.mem_range.mp hj).le
          let c0 : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
          let c1 : ℝ := (2 / (q : ℝ)) ^ (1 / 4 : ℝ)
          have hpos : 0 < c0 + c1 := by dsimp only [c0, c1]; positivity
          have hμ : (c0 + c1) / 2 = phi_q q (1 / 4 : ℝ) := rfl
          have hτ_const : IsStoppingTime H (fun _ => j) := ⟨fun _ => hjH, fun _ _ _ _ _ => Iff.rfl⟩
          have host := qbMart_optional_stopping hq hb1 hpos H (fun _ => j) hτ_const
          have hrel : ∀ r : ℕ, ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ))) ^ (1 / 4 : ℝ) =
              (phi_q q (1 / 4 : ℝ)) ^ j * qbMart q 1 c0 c1 j (r : ℤ) := by
            intro r
            unfold qbMart
            rw [hμ]
            have hphi_pos : 0 < phi_q q (1 / 4 : ℝ) := by unfold phi_q; positivity
            rw [mul_div_cancel₀ _ (pow_ne_zero j (ne_of_gt hphi_pos))]
            dsimp only [c0, c1]
            have hK_le := K_qb_le q 1 j (r : ℤ)
            rw [Real.div_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 / (q : ℝ)) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity),
              Real.div_rpow (by norm_num) hq_pos.le,
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_pos.le]
            have hsum_exp : (1 / 4 : ℝ) * ((j - K_qb q 1 j (r : ℤ) : ℕ) : ℝ) +
                (1 / 4 : ℝ) * (K_qb q 1 j (r : ℤ) : ℝ) = (j : ℝ) * (1 / 4 : ℝ) := by
              rw [Nat.cast_sub hK_le]; ring
            symm
            rw [← mul_div_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsum_exp,
              mul_comm (1 / 4 : ℝ) (K_qb q 1 j (r : ℤ) : ℝ)]
          simp_rw [hrel]
          rw [finExp_const_mul, host, mul_one]
        rw [Finset.sum_congr rfl hterm_j] at hstep1
        have hphi_le := phi_q_quarter_le hq5
        have hphi_nn : 0 ≤ phi_q q (1 / 4 : ℝ) := by unfold phi_q; positivity
        calc finExp H (fun r => (W (r : ℤ)) ^ (1 / 4 : ℝ))
            ≤ ∑ j ∈ Finset.range H, (phi_q q (1 / 4 : ℝ)) ^ j := hstep1
          _ ≤ ∑ j ∈ Finset.range H, (199 / 200 : ℝ) ^ j :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hphi_nn hphi_le j
          _ = (1 - (199 / 200 : ℝ) ^ H) / (1 - 199 / 200) := by
              rw [geom_sum_eq (by norm_num)]; ring
          _ ≤ 1 / (1 - 199 / 200) := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              have : 0 ≤ (199 / 200 : ℝ) ^ H := by positivity
              linarith
          _ = 200 := by norm_num
      -- Translation invariance: finExp H (W (r + X)^(1/4)) = finExp H (W r^(1/4)) ≤ 200!
      have hWy_exp : finExp H (fun r => (W ((r : ℤ) + X)) ^ (1 / 4 : ℝ)) ≤ 200 := by
        have hshift := finExp_shift_mod H X (fun r => (W (r : ℤ)) ^ (1 / 4 : ℝ))
        have hsame : (fun r : ℕ => (W ((r : ℤ) + X)) ^ (1 / 4 : ℝ)) =
            (fun r : ℕ => (W ((((r : ℤ) + X) % (2 ^ H : ℤ)).toNat : ℤ)) ^ (1 / 4 : ℝ)) := by
          funext r
          congr 1; dsimp only [W]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjH : j ≤ H := (Finset.mem_range.mp hj).le
          have h2H : (0 : ℤ) < (2 ^ H : ℤ) := by positivity
          have hnn := Int.emod_nonneg ((r : ℤ) + X) (ne_of_gt h2H)
          have hdecomp : (r : ℤ) + X = 2 ^ j * (2 ^ (H - j) * (((r : ℤ) + X) / (2 ^ H : ℤ))) +
              ((((r : ℤ) + X) % (2 ^ H : ℤ)).toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hnn, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjH]
            linarith [Int.mul_ediv_add_emod ((r : ℤ) + X) (2 ^ H : ℤ)]
          have hKeq : K_qb q 1 j ((r : ℤ) + X) = K_qb q 1 j ((((r : ℤ) + X) % (2 ^ H : ℤ)).toNat : ℤ) := by
            conv_lhs => rw [hdecomp]
            exact (T_qb_iterate_linear hq hb1 j _ _).1
          rw [hKeq]
        rw [hsame, hshift]
        exact hW_exp
      -- Hence finExp H (E r ^ (1/4)) ≤ 400!
      have hE_exp : finExp H (fun r => (E r) ^ (1 / 4 : ℝ)) ≤ 400 := by
        have hpt : ∀ r < 2 ^ H, (E r) ^ (1 / 4 : ℝ) ≤
            (W ((r : ℤ) + X)) ^ (1 / 4 : ℝ) + (W (r : ℤ)) ^ (1 / 4 : ℝ) := fun r _ => by
          have h2 := rpow_quarter_sum_le ({0, 1} : Finset ℕ) (fun i => if i = 0 then W ((r : ℤ) + X) else W (r : ℤ))
            (fun i _ => by split_ifs <;> exact Finset.sum_nonneg fun _ _ => by positivity)
          simpa [E] using h2
        calc finExp H (fun r => (E r) ^ (1 / 4 : ℝ))
            ≤ finExp H (fun r => (W ((r : ℤ) + X)) ^ (1 / 4 : ℝ) + (W (r : ℤ)) ^ (1 / 4 : ℝ)) := finExp_mono hpt
          _ = finExp H (fun r => (W ((r : ℤ) + X)) ^ (1 / 4 : ℝ)) + finExp H (fun r => (W (r : ℤ)) ^ (1 / 4 : ℝ)) :=
              finExp_add H _ _
          _ ≤ 200 + 200 := add_le_add hWy_exp hW_exp
          _ = 400 := by norm_num
      -- Now split each r < 2^H on E r ≤ ε * |X| vs E r > ε * |X| with ε = 1/100!
      let ε : ℝ := 1 / 100
      have hε_pos : (0 : ℝ) < ε := by dsimp only [ε]; norm_num
      have hpt_split : ∀ r < 2 ^ H,
          (if hasFirstReturn q 1 X H r then
            supermartW R ((T_qb q 1)^[firstReturn q 1 X H r] ((r : ℤ) + X) -
              (T_qb q 1)^[firstReturn q 1 X H r] (r : ℤ))
          else 0) ≤
          (1 - ε) ^ (-(1 / 8 : ℝ)) *
            ((2 : ℝ) ^ (firstReturn q 1 X H r) / (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ) *
            supermartW R X +
          (E r) ^ (1 / 4 : ℝ) / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) := by
        intro r _
        by_cases hret : hasFirstReturn q 1 X H r
        · simp only [hret, ↓reduceIte]
          let t := firstReturn q 1 X H r
          have ht_mem : t ∈ (Finset.Icc 1 H).filter (fun s => K_qb q 1 s ((r : ℤ) + X) = K_qb q 1 s (r : ℤ)) :=
            firstReturn_mem_of_hasFirstReturn hret
          have htH : t ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).2
          have hKt : K_qb q 1 t ((r : ℤ) + X) = K_qb q 1 t (r : ℤ) := (Finset.mem_filter.mp ht_mem).2
          by_cases hE_le : E r ≤ ε * |(X : ℝ)|
          · -- Event A: |X1| ≥ M * (1 - ε) * |X|!
            let M : ℝ := (q : ℝ) ^ (K_qb q 1 t (r : ℤ)) / (2 : ℝ) ^ t
            have hM_pos : 0 < M := by dsimp only [M]; positivity
            have hdiff := T_qb_diff_div_M hq hb1 hq1 X t (r : ℤ) hKt
            dsimp only at hdiff
            have herr_le : |(((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ) : ℤ) : ℝ) / M - (X : ℝ)| ≤ E r := by
              rw [hdiff, Int.cast_one, one_mul, add_sub_cancel_left]
              calc |∑ j ∈ Finset.range t,
                      ((isOddBit ((T_qb q 1)^[j] ((r : ℤ) + X)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X))) -
                       (isOddBit ((T_qb q 1)^[j] (r : ℤ)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ))))|
                  ≤ ∑ j ∈ Finset.range t,
                      |(isOddBit ((T_qb q 1)^[j] ((r : ℤ) + X)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X))) -
                       (isOddBit ((T_qb q 1)^[j] (r : ℤ)) : ℝ) * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ)))| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j ∈ Finset.range t,
                      ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j ((r : ℤ) + X)) +
                       (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ))) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have hbit1 : (isOddBit ((T_qb q 1)^[j] ((r : ℤ) + X)) : ℝ) ≤ 1 := by
                      have := isOddBit_lt_two ((T_qb q 1)^[j] ((r : ℤ) + X)); exact_mod_cast (show _ ≤ 1 by omega)
                    have hbit2 : (isOddBit ((T_qb q 1)^[j] (r : ℤ)) : ℝ) ≤ 1 := by
                      have := isOddBit_lt_two ((T_qb q 1)^[j] (r : ℤ)); exact_mod_cast (show _ ≤ 1 by omega)
                    have hK1 : (q : ℝ) ^ (K_qb q 1 j ((r : ℤ) + X)) ≤ (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X)) := by
                      rw [K_qb_succ, pow_add]
                      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
                    have hK2 : (q : ℝ) ^ (K_qb q 1 j (r : ℤ)) ≤ (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ)) := by
                      rw [K_qb_succ, pow_add]
                      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
                    have ha1 : |(isOddBit ((T_qb q 1)^[j] ((r : ℤ) + X)) : ℝ) *
                        ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X)))| ≤
                        (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j ((r : ℤ) + X)) := by
                      rw [abs_of_nonneg (by positivity)]
                      calc _ ≤ 1 * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X))) :=
                            mul_le_mul_of_nonneg_right hbit1 (by positivity)
                        _ = (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) ((r : ℤ) + X)) := one_mul _
                        _ ≤ (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j ((r : ℤ) + X)) :=
                            div_le_div_of_nonneg_left (by positivity) (by positivity) hK1
                    have ha2 : |(isOddBit ((T_qb q 1)^[j] (r : ℤ)) : ℝ) *
                        ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ)))| ≤
                        (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ)) := by
                      rw [abs_of_nonneg (by positivity)]
                      calc _ ≤ 1 * ((2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ))) :=
                            mul_le_mul_of_nonneg_right hbit2 (by positivity)
                        _ = (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 (j + 1) (r : ℤ)) := one_mul _
                        _ ≤ (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ)) :=
                            div_le_div_of_nonneg_left (by positivity) (by positivity) hK2
                    exact (abs_sub _ _).trans (add_le_add ha1 ha2)
                _ = (∑ j ∈ Finset.range t, (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j ((r : ℤ) + X))) +
                    (∑ j ∈ Finset.range t, (2 : ℝ) ^ j / (q : ℝ) ^ (K_qb q 1 j (r : ℤ))) := Finset.sum_add_distrib
                _ ≤ W ((r : ℤ) + X) + W (r : ℤ) :=
                    add_le_add
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htH) (fun _ _ _ => by positivity))
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htH) (fun _ _ _ => by positivity))
            have hX1_lb : M * ((1 - ε) * |(X : ℝ)|) ≤
                |(((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ) : ℤ) : ℝ)| := by
              have h1 : (1 - ε) * |(X : ℝ)| ≤
                  |(((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ) : ℤ) : ℝ) / M| := by
                have htri := abs_sub_abs_le_abs_sub (X : ℝ)
                  ((((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ) : ℤ) : ℝ) / M)
                rw [abs_sub_comm] at htri
                have hle_e : |(X : ℝ)| -
                    |(((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ) : ℤ) : ℝ) / M| ≤
                    ε * |(X : ℝ)| := htri.trans (herr_le.trans hE_le)
                rw [sub_mul, one_mul]
                exact sub_le_comm.mp hle_e
              rw [abs_div, abs_of_pos hM_pos] at h1
              exact (le_div_iff₀ hM_pos).mp h1 |> fun h => by linarith
            have ha_pos : 0 < M * ((1 - ε) * |(X : ℝ)|) := by dsimp only [ε]; positivity
            have hW1 := supermartW_le_rpow hR_pos ha_pos hX1_lb
            have hrpow_eq : (R / (M * ((1 - ε) * |(X : ℝ)|))) ^ (1 / 8 : ℝ) =
                (1 - ε) ^ (-(1 / 8 : ℝ)) * ((2 : ℝ) ^ t / (q : ℝ) ^ (K_qb q 1 t (r : ℤ))) ^ (1 / 8 : ℝ) *
                  supermartW R X := by
              rw [hWR]
              have hfrac : R / (M * ((1 - ε) * |(X : ℝ)|)) =
                  (1 - ε)⁻¹ * ((2 : ℝ) ^ t / (q : ℝ) ^ (K_qb q 1 t (r : ℤ))) * (R / |(X : ℝ)|) := by
                dsimp only [M]; field_simp [ne_of_gt hX_pos]
              rw [hfrac, Real.mul_rpow (by dsimp only [ε]; positivity) (by positivity),
                Real.mul_rpow (by dsimp only [ε]; positivity) (by positivity),
                Real.inv_rpow (by dsimp only [ε]; positivity), ← Real.rpow_neg (by dsimp only [ε]; positivity)]
            rw [hrpow_eq] at hW1
            exact hW1.trans (le_add_of_nonneg_right (by positivity))
          · -- Event B: E r > ε * |X| ⟹ 1 ≤ (E r / (ε * |X|))^(1/4)!
            push Not at hE_le
            have hW1 : supermartW R ((T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ)) ≤ 1 :=
              supermartW_le_one hR_pos _
            have hge1 : 1 ≤ (E r) ^ (1 / 4 : ℝ) / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) := by
              rw [one_le_div (by positivity)]
              exact Real.rpow_le_rpow (by positivity) hE_le.le (by norm_num)
            have hnn1 : 0 ≤ (1 - ε) ^ (-(1 / 8 : ℝ)) *
                ((2 : ℝ) ^ t / (q : ℝ) ^ (K_qb q 1 t (r : ℤ))) ^ (1 / 8 : ℝ) * supermartW R X := by
              have := supermartW_nonneg hR_pos X; dsimp only [ε]; positivity
            dsimp only [t] at hW1 hnn1
            exact hW1.trans (hge1.trans (le_add_of_nonneg_left hnn1))
        · simp only [hret, ↓reduceIte]
          have := supermartW_nonneg hR_pos X
          have hnn1 : 0 ≤ (1 - ε) ^ (-(1 / 8 : ℝ)) *
              ((2 : ℝ) ^ (firstReturn q 1 X H r) / (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ) *
              supermartW R X := by dsimp only [ε]; positivity
          have hnn2 : 0 ≤ (E r) ^ (1 / 4 : ℝ) / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) := by positivity
          linarith
      -- Take finExp H of hpt_split!
      have hterm1 : finExp H (fun r => ((2 : ℝ) ^ (firstReturn q 1 X H r) /
            (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ)) ≤ 199 / 200 := by
        let c0 : ℝ := (2 : ℝ) ^ (1 / 8 : ℝ)
        let c1 : ℝ := (2 / (q : ℝ)) ^ (1 / 8 : ℝ)
        have hpos : 0 < c0 + c1 := by dsimp only [c0, c1]; positivity
        have hμ : (c0 + c1) / 2 = phi_q q (1 / 8 : ℝ) := rfl
        have hphi_le := phi_q_eighth_le hq5
        have hphi_pos : 0 < phi_q q (1 / 8 : ℝ) := by unfold phi_q; positivity
        have host := qbMart_optional_stopping hq hb1 hpos H (firstReturn q 1 X H)
          (firstReturn_isStoppingTime hq hb1 X H)
        have hle_mart : ∀ r < 2 ^ H,
            ((2 : ℝ) ^ (firstReturn q 1 X H r) / (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ) ≤
            (199 / 200 : ℝ) * qbMart q 1 c0 c1 (firstReturn q 1 X H r) (r : ℤ) := by
          intro r _
          let t := firstReturn q 1 X H r
          have ht1 : 1 ≤ t := by
            dsimp only [t]; unfold firstReturn
            split_ifs with h
            · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
            · exact hH
          have hrel : ((2 : ℝ) ^ t / (q : ℝ) ^ (K_qb q 1 t (r : ℤ))) ^ (1 / 8 : ℝ) =
              (phi_q q (1 / 8 : ℝ)) ^ t * qbMart q 1 c0 c1 t (r : ℤ) := by
            unfold qbMart; rw [hμ, mul_div_cancel₀ _ (pow_ne_zero t (ne_of_gt hphi_pos))]
            dsimp only [c0, c1]
            have hK_le := K_qb_le q 1 t (r : ℤ)
            rw [Real.div_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 / (q : ℝ)) ^ (1 / 8 : ℝ)), ← Real.rpow_mul (by positivity),
              Real.div_rpow (by norm_num) hq_pos.le,
              ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_pos.le]
            have hsum_exp : (1 / 8 : ℝ) * ((t - K_qb q 1 t (r : ℤ) : ℕ) : ℝ) +
                (1 / 8 : ℝ) * (K_qb q 1 t (r : ℤ) : ℝ) = (t : ℝ) * (1 / 8 : ℝ) := by
              rw [Nat.cast_sub hK_le]; ring
            symm
            rw [← mul_div_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsum_exp,
              mul_comm (1 / 8 : ℝ) (K_qb q 1 t (r : ℤ) : ℝ)]
          rw [hrel]
          have hpow_le : (phi_q q (1 / 8 : ℝ)) ^ t ≤ 199 / 200 := by
            calc (phi_q q (1 / 8 : ℝ)) ^ t ≤ (199 / 200 : ℝ) ^ t :=
                  pow_le_pow_left₀ hphi_pos.le hphi_le t
              _ ≤ (199 / 200 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
              _ = 199 / 200 := pow_one _
          have hmart_nn : 0 ≤ qbMart q 1 c0 c1 t (r : ℤ) := by
            unfold qbMart; dsimp only [c0, c1]; positivity
          exact mul_le_mul_of_nonneg_right hpow_le hmart_nn
        calc finExp H (fun r => ((2 : ℝ) ^ (firstReturn q 1 X H r) /
                (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ))
            ≤ finExp H (fun r => (199 / 200 : ℝ) * qbMart q 1 c0 c1 (firstReturn q 1 X H r) (r : ℤ)) :=
              finExp_mono hle_mart
          _ = (199 / 200 : ℝ) * finExp H (fun r => qbMart q 1 c0 c1 (firstReturn q 1 X H r) (r : ℤ)) :=
              finExp_const_mul H _ _
          _ = 199 / 200 := by rw [host, mul_one]
      -- Numerical check: (1 - 1/100)^(-1/8) * (199/200) + 400 / (ε^(1/4) * R^(1/4)) ≤ 1!
      have h1eps : (1 - ε) ^ (-(1 / 8 : ℝ)) ≤ 1002 / 1000 := by
        dsimp only [ε]
        rw [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num, Real.rpow_neg (by norm_num),
          inv_le_iff_one_le_mul₀' (by positivity)]
        have hpow : (1 : ℝ) ≤ (1002 / 1000 : ℝ) ^ (8 : ℕ) * (99 / 100 : ℝ) := by norm_num
        have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.one_rpow, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one, mul_comm] at hr
        exact hr
      have hterm2_coeff : 400 / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * supermartW R X := by
        rw [hWR]
        have hXR : (R / |(X : ℝ)|) ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 4 : ℝ) =
            R ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 8 : ℝ) := by
          rw [Real.div_rpow hR_pos.le hX_pos.le, div_mul_eq_mul_div]
          have hq4 : (|(X : ℝ)|) ^ (1 / 4 : ℝ) = (|(X : ℝ)|) ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
          rw [hq4]
          field_simp
        have h1 : 400 / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) =
            (400 / (ε ^ (1 / 4 : ℝ) * (R ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 8 : ℝ)))) * (R / |(X : ℝ)|) ^ (1 / 8 : ℝ) := by
          rw [Real.mul_rpow hε_pos.le hX_pos.le, ← hXR]
          field_simp
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hR_le_X : R ^ (1 / 8 : ℝ) ≤ (|(X : ℝ)|) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hR_pos.le hXle.le (by norm_num)
        have hRR : R ^ (1 / 4 : ℝ) ≤ R ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 8 : ℝ) := by
          have : R ^ (1 / 4 : ℝ) = R ^ (1 / 8 : ℝ) * R ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add hR_pos]; norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left hR_le_X (by positivity)
        have hεR : (400000 : ℝ) ≤ ε ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow hε_pos.le hR_pos.le]
          have hpow : (400000 : ℝ) ^ (4 : ℕ) ≤ ε * R := by dsimp only [ε, R]; norm_num
          have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
            Real.rpow_one] at hr
        have hden : (400000 : ℝ) ≤ ε ^ (1 / 4 : ℝ) * (R ^ (1 / 8 : ℝ) * (|(X : ℝ)|) ^ (1 / 8 : ℝ)) :=
          hεR.trans (mul_le_mul_of_nonneg_left hRR (by positivity))
        rw [div_le_iff₀ (by positivity)]
        linarith
      -- Assemble the two terms!
      calc finExp H (fun r =>
              if hasFirstReturn q 1 X H r then
                supermartW R ((T_qb q 1)^[firstReturn q 1 X H r] ((r : ℤ) + X) -
                  (T_qb q 1)^[firstReturn q 1 X H r] (r : ℤ))
              else 0)
          ≤ finExp H (fun r =>
              (1 - ε) ^ (-(1 / 8 : ℝ)) *
                ((2 : ℝ) ^ (firstReturn q 1 X H r) /
                  (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ) *
                supermartW R X +
              (E r) ^ (1 / 4 : ℝ) / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ)) := finExp_mono hpt_split
        _ = finExp H (fun r => ((1 - ε) ^ (-(1 / 8 : ℝ)) * supermartW R X) *
              ((2 : ℝ) ^ (firstReturn q 1 X H r) /
                (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ)) +
            finExp H (fun r => ((ε * |(X : ℝ)|) ^ (1 / 4 : ℝ))⁻¹ * (E r) ^ (1 / 4 : ℝ)) := by
              rw [finExp_add]
              congr 1 <;> refine congrArg (finExp H) (funext fun r => by ring)
        _ = ((1 - ε) ^ (-(1 / 8 : ℝ)) * supermartW R X) *
              finExp H (fun r => ((2 : ℝ) ^ (firstReturn q 1 X H r) /
                (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ)) +
            ((ε * |(X : ℝ)|) ^ (1 / 4 : ℝ))⁻¹ * finExp H (fun r => (E r) ^ (1 / 4 : ℝ)) := by
              rw [finExp_const_mul, finExp_const_mul]
        _ ≤ ((1002 / 1000 : ℝ) * supermartW R X) * (199 / 200 : ℝ) +
            ((ε * |(X : ℝ)|) ^ (1 / 4 : ℝ))⁻¹ * 400 := by
              have hWnn := supermartW_nonneg hR_pos X
              have h1' : (1 - ε) ^ (-(1 / 8 : ℝ)) * supermartW R X ≤ (1002 / 1000 : ℝ) * supermartW R X :=
                mul_le_mul_of_nonneg_right h1eps hWnn
              have hterm1_nn : 0 ≤ finExp H (fun r => ((2 : ℝ) ^ (firstReturn q 1 X H r) /
                  (q : ℝ) ^ (K_qb q 1 (firstReturn q 1 X H r) (r : ℤ))) ^ (1 / 8 : ℝ)) :=
                finExp_nonneg (fun _ _ => by positivity)
              exact add_le_add
                ((mul_le_mul_of_nonneg_right h1' hterm1_nn).trans
                  (mul_le_mul_of_nonneg_left hterm1 (by positivity)))
                (mul_le_mul_of_nonneg_left hE_exp (by positivity))
        _ = ((1002 / 1000 : ℝ) * (199 / 200 : ℝ)) * supermartW R X + 400 / (ε * |(X : ℝ)|) ^ (1 / 4 : ℝ) := by
              ring
        _ ≤ ((1002 / 1000 : ℝ) * (199 / 200 : ℝ)) * supermartW R X + (1 / 1000 : ℝ) * supermartW R X :=
              add_le_add le_rfl hterm2_coeff
        _ = ((1002 / 1000 : ℝ) * (199 / 200 : ℝ) + 1 / 1000) * supermartW R X := by ring
        _ ≤ 1 * supermartW R X := mul_le_mul_of_nonneg_right (by norm_num) (supermartW_nonneg hR_pos X)
        _ = supermartW R X := one_mul _
  -- Strong induction on L!
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro X
    by_cases hL0 : L = 0
    · subst hL0
      by_cases hX0 : X = 0
      · subst hX0
        have hc0 : c_qb q 1 0 0 = 1 := by
          unfold c_qb coalPred_qb; simp [K_qb]
        have hw0 : supermartW R 0 = 1 := by
          unfold supermartW; simp only [Int.cast_zero, abs_zero, hR_pos.le, ↓reduceIte]
        rw [hc0, hw0]
      · have hc0 : c_qb q 1 X 0 = 0 := by
          unfold c_qb
          have hfilt : (Finset.range (2 ^ 0)).filter (fun r : ℕ => coalPred_qb q 1 X 0 (r : ℤ)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _ h; unfold coalPred_qb at h; simp only [Function.iterate_zero, id_eq] at h; omega
          rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [hc0]
        exact supermartW_nonneg hR_pos X
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      rw [c_qb_firstReturn_decomp hq hb1 X hL1]
      have hle : finExp L (fun r =>
            if hasFirstReturn q 1 X L r then
              let t := firstReturn q 1 X L r
              let X1 := (T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ)
              c_qb q 1 X1 (L - t)
            else 0) ≤
          finExp L (fun r =>
            if hasFirstReturn q 1 X L r then
              let t := firstReturn q 1 X L r
              let X1 := (T_qb q 1)^[t] ((r : ℤ) + X) - (T_qb q 1)^[t] (r : ℤ)
              supermartW R X1
            else 0) := by
        refine finExp_mono fun r _ => ?_
        split_ifs with hret
        · have ht1 : 1 ≤ firstReturn q 1 X L r :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn hret)).1).1
          exact ih (L - firstReturn q 1 X L r) (by omega) _
        · exact le_rfl
      exact hle.trans (hsuper L hL1 X)

/-- Helper: compose two equal-`K` excursions `(s₁, r₁)` from `X` to `Y` and `(s₂, r₂)` from `Y` to `Z`! -/
private lemma equal_K_excursion_compose {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    {X Y Z : ℤ} {s₁ s₂ : ℕ} {r₁ r₂ : ℤ}
    (hK₁ : K_qb q b s₁ (r₁ + X) = K_qb q b s₁ r₁)
    (hY : (T_qb q b)^[s₁] (r₁ + X) - (T_qb q b)^[s₁] r₁ = Y)
    (hK₂ : K_qb q b s₂ (r₂ + Y) = K_qb q b s₂ r₂)
    (hZ : (T_qb q b)^[s₂] (r₂ + Y) - (T_qb q b)^[s₂] r₂ = Z) :
    ∃ r : ℤ, K_qb q b (s₁ + s₂) (r + X) = K_qb q b (s₁ + s₂) r ∧
      K_qb q b (s₁ + s₂) r = K_qb q b s₁ r₁ + K_qb q b s₂ r₂ ∧
      (T_qb q b)^[s₁ + s₂] (r + X) - (T_qb q b)^[s₁ + s₂] r = Z := by
  -- Find k : ℤ such that (T_qb q b)^[s₁] r₁ + q^{K₁} * k ≡ r₂ (mod 2^{s₂})!
  have h2s₂ : 0 < 2 ^ s₂ := pow_pos (by omega) s₂
  have : NeZero (2 ^ s₂) := ⟨Nat.ne_of_gt h2s₂⟩
  have hqK_u : IsUnit (((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod (2 ^ s₂)) := by
    by_cases hs2 : s₂ = 0
    · subst hs2
      exact isUnit_iff_exists_inv.mpr ⟨1, by show (((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod 1) * 1 = 1; exact Subsingleton.elim _ _⟩
    · obtain ⟨m, rfl⟩ := hq
      have hodd_nat : ((2 * m + 1) ^ K_qb (2 * m + 1) b s₁ r₁) % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow ⟨m, rfl⟩)
      have hu := isUnit_of_odd_zmod_two_pow (m := s₂) (by omega) hodd_nat
      exact_mod_cast hu
  let kz : ZMod (2 ^ s₂) :=
    ((((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod (2 ^ s₂)))⁻¹ *
      ((r₂ : ZMod (2 ^ s₂)) - (((T_qb q b)^[s₁] r₁ : ℤ) : ZMod (2 ^ s₂)))
  let k : ℤ := (kz.val : ℤ)
  have hmod_s2 : ((2 ^ s₂ : ℕ) : ℤ) ∣ (((q : ℤ) ^ K_qb q b s₁ r₁ * k + (T_qb q b)^[s₁] r₁) - r₂) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ s₂)).mp
    push_cast
    dsimp only [k]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [kz]
    rw [← mul_assoc]
    have hqK_inv : (((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod (2 ^ s₂)) *
        ((((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod (2 ^ s₂)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hqK_u
    have hqK_cast : ((q : ZMod (2 ^ s₂)) ^ K_qb q b s₁ r₁) =
        (((q : ℤ) ^ K_qb q b s₁ r₁ : ℤ) : ZMod (2 ^ s₂)) := by push_cast; rfl
    rw [hqK_cast, hqK_inv, one_mul]
    ring
  obtain ⟨c, hc⟩ := hmod_s2
  have hxs1 : (q : ℤ) ^ K_qb q b s₁ r₁ * k + (T_qb q b)^[s₁] r₁ = 2 ^ s₂ * c + r₂ := by
    push_cast at hc; linarith
  refine ⟨2 ^ s₁ * k + r₁, ?_, ?_, ?_⟩
  · have hadd : 2 ^ s₁ * k + r₁ + X = 2 ^ s₁ * k + (r₁ + X) := by ring
    rw [K_qb_add, K_qb_add, hadd, (T_qb_iterate_linear hq hb s₁ k (r₁ + X)).1,
      (T_qb_iterate_linear hq hb s₁ k r₁).1, hK₁,
      (T_qb_iterate_linear hq hb s₁ k (r₁ + X)).2, (T_qb_iterate_linear hq hb s₁ k r₁).2, hK₁]
    have hys1 : (q : ℤ) ^ K_qb q b s₁ r₁ * k + (T_qb q b)^[s₁] (r₁ + X) = 2 ^ s₂ * c + (r₂ + Y) := by
      rw [← hY]; linarith
    rw [hxs1, hys1, (T_qb_iterate_linear hq hb s₂ c (r₂ + Y)).1,
      (T_qb_iterate_linear hq hb s₂ c r₂).1, hK₂]
  · rw [K_qb_add, (T_qb_iterate_linear hq hb s₁ k r₁).1, (T_qb_iterate_linear hq hb s₁ k r₁).2,
      hxs1, (T_qb_iterate_linear hq hb s₂ c r₂).1]
  · have hadd : 2 ^ s₁ * k + r₁ + X = 2 ^ s₁ * k + (r₁ + X) := by ring
    rw [add_comm s₁ s₂, Function.iterate_add_apply, Function.iterate_add_apply, hadd,
      (T_qb_iterate_linear hq hb s₁ k (r₁ + X)).2, (T_qb_iterate_linear hq hb s₁ k r₁).2, hK₁]
    have hys1 : (q : ℤ) ^ K_qb q b s₁ r₁ * k + (T_qb q b)^[s₁] (r₁ + X) = 2 ^ s₂ * c + (r₂ + Y) := by
      rw [← hY]; linarith
    rw [hxs1, hys1, (T_qb_iterate_linear hq hb s₂ c (r₂ + Y)).2,
      (T_qb_iterate_linear hq hb s₂ c r₂).2, hK₂]
    linarith

/-- Step 2.3 (`b = 1`, `q ≥ 5` odd): from any `Y ≠ 0`, one short equal-`K` excursion strictly increases `|Y|`! -/
private lemma q5_one_step_strict_growth {q : ℕ} (hq : Odd q) (hq5 : 5 ≤ q) {Y : ℤ} (hY0 : Y ≠ 0) :
    ∃ (s : ℕ) (r : ℤ), K_qb q 1 s (r + Y) = K_qb q 1 s r ∧
      |Y| < |(T_qb q 1)^[s] (r + Y) - (T_qb q 1)^[s] r| := by
  obtain ⟨m, rfl⟩ := hq
  by_cases hYev : Y % 2 = 0
  · -- Even Y ≠ 0: s = 1, r = 1 gives K = 1 and Y' = q * (Y / 2)
    refine ⟨1, 1, ?_, ?_⟩
    · simp only [K_qb, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
      have h1 : ¬ ((1 : ℤ) % 2 = 0) := by omega
      have h2 : ¬ ((1 + Y) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
    · simp only [Function.iterate_one, T_qb]
      have h1 : ¬ ((1 : ℤ) % 2 = 0) := by omega
      have h2 : ¬ ((1 + Y) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hY2 : Y = 2 * (Y / 2) := by omega
      have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (1 + Y) + 1) / 2 - (((2 * m + 1 : ℕ) : ℤ) * 1 + 1) / 2 =
          ((2 * m + 1 : ℕ) : ℤ) * (Y / 2) := by
        have h1' : ((2 * m + 1 : ℕ) : ℤ) * (1 + Y) + 1 =
            2 * (((2 * m + 1 : ℕ) : ℤ) * (Y / 2) + (m : ℤ) + 1) := by
          conv_lhs => rw [hY2]
          push_cast; ring
        have h2' : ((2 * m + 1 : ℕ) : ℤ) * 1 + 1 = 2 * ((m : ℤ) + 1) := by push_cast; ring
        rw [h1', h2', Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
        ring
      rw [hdiff, abs_mul]
      have hm2 : 2 ≤ m := by omega
      have habs : |((2 * m + 1 : ℕ) : ℤ)| = (2 * m + 1 : ℤ) := abs_of_nonneg (by positivity)
      rw [habs]
      have hY2ne : Y / 2 ≠ 0 := by omega
      have hY2pos : 1 ≤ |Y / 2| := Int.one_le_abs hY2ne
      have : |Y| = 2 * |Y / 2| := by
        calc |Y| = |2 * (Y / 2)| := by rw [← hY2]
          _ = 2 * |Y / 2| := by rw [abs_mul]; norm_num
      nlinarith
  · -- Odd Y!
    have hYodd : Y % 2 = 1 := by omega
    by_cases hY1 : |Y| = 1 ∧ 2 * m + 1 = 5
    · -- Special case q = 5, |Y| = 1: s = 3!
      have hm2 : m = 2 := by omega
      subst hm2
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hY1.1 with rfl | rfl
      · refine ⟨3, 1, by decide, by decide⟩
      · refine ⟨3, 2, by decide, by decide⟩
    · -- General odd Y: either (|Y| ≥ 3) or (|Y| = 1 and q ≥ 7). Use s = 2!
      have hqY_odd : (((2 * m + 1 : ℕ) : ℤ) * Y) % 2 = 1 := by
        have hq_odd : ((2 * m + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
        rw [Int.mul_emod, hq_odd, hYodd]; norm_num
      by_cases hmod4 : (((2 * m + 1 : ℕ) : ℤ) * Y + 1) % 4 = 0
      · -- Choose r = 1 if (2m+1) ≡ 3 mod 4 else r = 3, so r odd and 4 ∣ (q * r + 1)!
        let r0 : ℤ := if ((2 * m + 1 : ℕ) : ℤ) % 4 = 3 then 1 else 3
        have hr0_odd : r0 % 2 = 1 := by dsimp only [r0]; split_ifs <;> omega
        have hqr0 : (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) % 4 = 0 := by
          dsimp only [r0]; push_cast; split_ifs <;> omega
        have hr0Y_mod4 : (r0 + Y) % 4 = 2 := by
          have h1 : (((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2) % 4 = 0 := by
            have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2 =
                (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) + (((2 * m + 1 : ℕ) : ℤ) * Y + 1) := by ring
            omega
          have hq4 : ((2 * m + 1 : ℕ) : ℤ) % 4 = 1 ∨ ((2 * m + 1 : ℕ) : ℤ) % 4 = 3 := by push_cast; omega
          have hr4 : (r0 + Y) % 4 = 0 ∨ (r0 + Y) % 4 = 1 ∨ (r0 + Y) % 4 = 2 ∨ (r0 + Y) % 4 = 3 := by omega
          rw [Int.add_emod, Int.mul_emod] at h1
          rcases hq4 with hq4 | hq4 <;> rcases hr4 with hr4 | hr4 | hr4 | hr4 <;>
            (rw [hq4, hr4] at h1; omega)
        have hstep_x : (T_qb (2 * m + 1) 1)^[2] r0 = (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) / 4 ∧
            K_qb (2 * m + 1) 1 2 r0 = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hx0 : ¬ (r0 % 2 = 0) := by omega
          have hT1 : T_qb (2 * m + 1) 1 r0 = (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) / 2 := by
            unfold T_qb; simp only [hx0, ↓reduceIte]
          have hx1' : ((((2 * m + 1 : ℕ) : ℤ) * r0 + 1) / 2) % 2 = 0 := by omega
          have hT2 : T_qb (2 * m + 1) 1 (T_qb (2 * m + 1) 1 r0) = (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hx1', ↓reduceIte]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit r0 + isOddBit (T_qb (2 * m + 1) 1 r0) = 1
          rw [hT1]; unfold isOddBit
          simp only [hx0, hx1', ↓reduceIte]
        have hstep_y : (T_qb (2 * m + 1) 1)^[2] (r0 + Y) =
            (((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2) / 4 ∧
            K_qb (2 * m + 1) 1 2 (r0 + Y) = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hy0 : (r0 + Y) % 2 = 0 := by omega
          have hT1 : T_qb (2 * m + 1) 1 (r0 + Y) = (r0 + Y) / 2 := by
            unfold T_qb; simp only [hy0, ↓reduceIte]
          have hy1' : ¬ (((r0 + Y) / 2) % 2 = 0) := by omega
          have hT2 : T_qb (2 * m + 1) 1 (T_qb (2 * m + 1) 1 (r0 + Y)) =
              (((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hy1', ↓reduceIte]
            have h2 : r0 + Y = 2 * ((r0 + Y) / 2) := by omega
            have h4 : ((2 * m + 1 : ℕ) : ℤ) * ((r0 + Y) / 2) + 1 =
                (((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2) / 2 := by
              have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2 =
                  2 * (((2 * m + 1 : ℕ) : ℤ) * ((r0 + Y) / 2) + 1) := by
                conv_lhs => rw [h2]
                ring
              rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
            rw [h4]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit (r0 + Y) + isOddBit (T_qb (2 * m + 1) 1 (r0 + Y)) = 1
          rw [hT1]; unfold isOddBit
          simp only [hy0, hy1', ↓reduceIte]
        refine ⟨2, r0, by rw [hstep_x.2, hstep_y.2], ?_⟩
        rw [hstep_x.1, hstep_y.1]
        have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2) / 4 -
            (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) / 4 =
            (((2 * m + 1 : ℕ) : ℤ) * Y + 1) / 4 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + Y) + 2 =
              (((2 * m + 1 : ℕ) : ℤ) * r0 + 1) + (((2 * m + 1 : ℕ) : ℤ) * Y + 1) := by ring
          omega
        rw [hdiff]
        have h4mul : 4 * |((((2 * m + 1 : ℕ) : ℤ) * Y + 1) / 4)| = |((2 * m + 1 : ℕ) : ℤ) * Y + 1| := by
          have heq : ((2 * m + 1 : ℕ) : ℤ) * Y + 1 = 4 * ((((2 * m + 1 : ℕ) : ℤ) * Y + 1) / 4) := by omega
          conv_rhs => rw [heq, abs_mul]
          norm_num
        have htri : (2 * (m : ℤ) + 1) * |Y| - 1 ≤ |((2 * m + 1 : ℕ) : ℤ) * Y + 1| := by
          have h1 := abs_sub_abs_le_abs_sub (((2 * m + 1 : ℕ) : ℤ) * Y) (-1)
          have h2 : |((2 * m + 1 : ℕ) : ℤ) * Y| = (2 * (m : ℤ) + 1) * |Y| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]; push_cast; ring
          rw [sub_neg_eq_add, h2, abs_neg, abs_one] at h1
          exact h1
        have hstrict : 4 * |Y| < |((2 * m + 1 : ℕ) : ℤ) * Y + 1| := by
          by_cases hYge3 : 3 ≤ |Y|
          · nlinarith
          · have hYeq1 : |Y| = 1 := by
              have hpos : 1 ≤ |Y| := Int.one_le_abs hY0
              have hne2 : |Y| ≠ 2 := by
                intro h2; rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h2 with rfl | rfl <;> omega
              omega
            have hm3 : 3 ≤ m := by omega
            nlinarith
        linarith
      · -- Otherwise (q * Y - 1) % 4 = 0! Choose r = 2!
        have hmod4' : (((2 * m + 1 : ℕ) : ℤ) * Y - 1) % 4 = 0 := by omega
        have hqrY : (((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) % 4 = 0 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1 =
              (((2 * m + 1 : ℕ) : ℤ) * Y - 1) + 4 * (m : ℤ) + 4 := by push_cast; ring
          omega
        have hstep_x : (T_qb (2 * m + 1) 1)^[2] 2 = (((2 * m + 1 : ℕ) : ℤ) * 2 + 2) / 4 ∧
            K_qb (2 * m + 1) 1 2 2 = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hT1 : T_qb (2 * m + 1) 1 2 = 1 := by unfold T_qb; norm_num
          have hx0 : (2 : ℤ) % 2 = 0 := by norm_num
          have hx1 : ¬ ((1 : ℤ) % 2 = 0) := by norm_num
          rw [hT1]
          refine ⟨?_, ?_⟩
          · unfold T_qb; simp only [hx1, ↓reduceIte]; push_cast; omega
          · unfold isOddBit; simp only [hx0, hx1, ↓reduceIte]
        have hstep_y : (T_qb (2 * m + 1) 1)^[2] (2 + Y) =
            (((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) / 4 ∧
            K_qb (2 * m + 1) 1 2 (2 + Y) = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hy0 : ¬ ((2 + Y) % 2 = 0) := by omega
          have hT1 : T_qb (2 * m + 1) 1 (2 + Y) = (((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) / 2 := by
            unfold T_qb; simp only [hy0, ↓reduceIte]
          have hy1' : ((((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) / 2) % 2 = 0 := by omega
          have hT2 : T_qb (2 * m + 1) 1 (T_qb (2 * m + 1) 1 (2 + Y)) =
              (((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hy1', ↓reduceIte]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit (2 + Y) + isOddBit (T_qb (2 * m + 1) 1 (2 + Y)) = 1
          rw [hT1]; unfold isOddBit
          simp only [hy0, hy1', ↓reduceIte]
        refine ⟨2, 2, by rw [hstep_x.2, hstep_y.2], ?_⟩
        rw [hstep_x.1, hstep_y.1]
        have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1) / 4 -
            (((2 * m + 1 : ℕ) : ℤ) * 2 + 2) / 4 =
            (((2 * m + 1 : ℕ) : ℤ) * Y - 1) / 4 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (2 + Y) + 1 =
              (((2 * m + 1 : ℕ) : ℤ) * 2 + 2) + (((2 * m + 1 : ℕ) : ℤ) * Y - 1) := by ring
          have h2 : (((2 * m + 1 : ℕ) : ℤ) * 2 + 2) % 4 = 0 := by push_cast; omega
          omega
        rw [hdiff]
        have h4mul : 4 * |((((2 * m + 1 : ℕ) : ℤ) * Y - 1) / 4)| = |((2 * m + 1 : ℕ) : ℤ) * Y - 1| := by
          have heq : ((2 * m + 1 : ℕ) : ℤ) * Y - 1 = 4 * ((((2 * m + 1 : ℕ) : ℤ) * Y - 1) / 4) := by omega
          conv_rhs => rw [heq, abs_mul]
          norm_num
        have htri : (2 * (m : ℤ) + 1) * |Y| - 1 ≤ |((2 * m + 1 : ℕ) : ℤ) * Y - 1| := by
          have h1 := abs_sub_abs_le_abs_sub (((2 * m + 1 : ℕ) : ℤ) * Y) 1
          have h2 : |((2 * m + 1 : ℕ) : ℤ) * Y| = (2 * (m : ℤ) + 1) * |Y| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]; push_cast; ring
          rw [h2, abs_one] at h1
          exact h1
        have hstrict : 4 * |Y| < |((2 * m + 1 : ℕ) : ℤ) * Y - 1| := by
          by_cases hYge3 : 3 ≤ |Y|
          · nlinarith
          · have hYeq1 : |Y| = 1 := by
              have hpos : 1 ≤ |Y| := Int.one_le_abs hY0
              have hne2 : |Y| ≠ 2 := by
                intro h2; rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp h2 with rfl | rfl <;> omega
              omega
            have hm3 : 3 ≤ m := by omega
            nlinarith
        linarith

/-- Step 2.4 (general odd `b`, odd `q ≥ 5`): from any `X ≠ 0`, there is an equal-`K` excursion
with `K ≥ 1` and nonzero exit offset `Y ≠ 0`! -/
private lemma q5_nonzero_exit_pos_K {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (hq5 : 5 ≤ q)
    {X : ℤ} (hX0 : X ≠ 0) :
    ∃ (s : ℕ) (r : ℤ), K_qb q b s (r + X) = K_qb q b s r ∧ 1 ≤ K_qb q b s r ∧
      (T_qb q b)^[s] (r + X) - (T_qb q b)^[s] r ≠ 0 := by
  obtain ⟨m, rfl⟩ := hq
  by_cases hXev : X % 2 = 0
  · refine ⟨1, 1, ?_, ?_, ?_⟩
    · simp only [K_qb, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
      have h1 : ¬ ((1 : ℤ) % 2 = 0) := by omega
      have h2 : ¬ ((1 + X) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
    · simp only [K_qb, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
      have h1 : ¬ ((1 : ℤ) % 2 = 0) := by omega
      simp only [h1, ↓reduceIte, le_rfl]
    · simp only [Function.iterate_one, T_qb]
      have h1 : ¬ ((1 : ℤ) % 2 = 0) := by omega
      have h2 : ¬ ((1 + X) % 2 = 0) := by omega
      simp only [h1, h2, ↓reduceIte]
      obtain ⟨b', rfl⟩ := hb
      have hX2 : X = 2 * (X / 2) := by omega
      have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (1 + X) + (2 * b' + 1)) / 2 -
          (((2 * m + 1 : ℕ) : ℤ) * 1 + (2 * b' + 1)) / 2 =
          ((2 * m + 1 : ℕ) : ℤ) * (X / 2) := by
        have h1' : ((2 * m + 1 : ℕ) : ℤ) * (1 + X) + (2 * b' + 1) =
            2 * (((2 * m + 1 : ℕ) : ℤ) * (X / 2) + (m : ℤ) + b' + 1) := by
          conv_lhs => rw [hX2]
          push_cast; ring
        have h2' : ((2 * m + 1 : ℕ) : ℤ) * 1 + (2 * b' + 1) = 2 * ((m : ℤ) + b' + 1) := by push_cast; ring
        rw [h1', h2', Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
        ring
      rw [hdiff]
      exact mul_ne_zero (by positivity) (by omega)
  · have hXodd : X % 2 = 1 := by omega
    obtain ⟨b', hb'⟩ := hb
    -- Helper for the special case b = q * X (with X odd): exact Step 2.4 descent!
    have hspecial : ∀ (q' : ℕ), Odd q' → 5 ≤ q' →
        ∃ (s : ℕ) (r : ℤ), K_qb q' (q' : ℤ) s (r + 1) = K_qb q' (q' : ℤ) s r ∧
          1 ≤ K_qb q' (q' : ℤ) s r ∧
          (T_qb q' (q' : ℤ))^[s] (r + 1) - (T_qb q' (q' : ℤ))^[s] r ≠ 0 := by
      intro q' hq' hq'5
      have hq'z_odd : Odd (q' : ℤ) := by obtain ⟨k, rfl⟩ := hq'; exact ⟨k, by push_cast; ring⟩
      -- Write q' - 1 = 2^e * u with e ≥ 1 and u odd!
      obtain ⟨e, u, he1, hu_odd, hq'1⟩ : ∃ (e u : ℕ), 1 ≤ e ∧ u % 2 = 1 ∧ q' - 1 = 2 ^ e * u := by
        have hpos : 0 < q' - 1 := by omega
        have heven : 2 ∣ q' - 1 := by obtain ⟨k, rfl⟩ := hq'; omega
        let e := (q' - 1).factorization 2
        have he1 : 1 ≤ e := by
          have : 0 < e := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (ne_of_gt hpos) heven
          omega
        have hdvd : 2 ^ e ∣ q' - 1 := Nat.ordProj_dvd (q' - 1) 2
        obtain ⟨u, hu⟩ := hdvd
        have hu_odd : u % 2 = 1 := by
          by_contra hnot
          have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
          have h2e1 : 2 ^ (e + 1) ∣ q' - 1 := by
            obtain ⟨u', rfl⟩ := h2u; exact ⟨u', by rw [hu, pow_succ]; ring⟩
          have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (ne_of_gt hpos)).mp h2e1
          omega
        exact ⟨e, u, he1, hu_odd, hu⟩
      -- Take r0 = 1 (so x0 = 1 odd, y0 = 2 even, x1 = q' odd, y1 = 1 odd)
      -- Track (x_t, y_t) for t = 1..e+1:
      --   (a) x_t - y_t = (q')^{K_y(t) - 1} * 2^{e - (t - 1)} * u_odd? Even simpler:
      --   Prove by induction on j ≤ e that for t = j + 1:
      --     1) K_x(j + 1) = K_y(j + 1) + 1 ∧ 1 ≤ K_y(j + 1) (for j ≥ 1),
      --     2) 2^(e - j) ∣ (x_{j+1} - y_{j+1}) ∧ ¬ (2^(e - j + 1) ∣ (x_{j+1} - y_{j+1})),
      --     3) for j ≥ 1: 0 < (q' : ℤ) * y_{j+1} - x_{j+1}!
      have hdesc : ∀ j : ℕ, j ≤ e →
          let x := (T_qb q' (q' : ℤ))^[j + 1] 1
          let y := (T_qb q' (q' : ℤ))^[j + 1] 2
          K_qb q' (q' : ℤ) (j + 1) 1 = K_qb q' (q' : ℤ) (j + 1) 2 + 1 ∧
          ((2 : ℤ) ^ (e - j) ∣ (x - y)) ∧ ¬ ((2 : ℤ) ^ (e - j + 1) ∣ (x - y)) ∧
          (j = 0 → (q' : ℤ) * y - x = 0) ∧
          (1 ≤ j → 0 < (q' : ℤ) * y - x) := by
        intro j
        induction j with
        | zero =>
          intro _
          have hx1 : (T_qb q' (q' : ℤ))^[1] 1 = (q' : ℤ) := by
            simp only [Function.iterate_one, T_qb]
            have : ¬ ((1 : ℤ) % 2 = 0) := by norm_num
            simp only [this, ↓reduceIte]; omega
          have hy1 : (T_qb q' (q' : ℤ))^[1] 2 = 1 := by
            simp only [Function.iterate_one, T_qb]; norm_num
          have hKx : K_qb q' (q' : ℤ) 1 1 = 1 := by
            simp only [K_qb, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
            norm_num
          have hKy : K_qb q' (q' : ℤ) 1 2 = 0 := by
            simp only [K_qb, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
            norm_num
          have hdiff : (q' : ℤ) - 1 = (2 : ℤ) ^ e * (u : ℤ) := by
            have : ((q' - 1 : ℕ) : ℤ) = (2 : ℤ) ^ e * (u : ℤ) := by exact_mod_cast hq'1
            omega
          dsimp only
          rw [hx1, hy1, hKx, hKy, Nat.sub_zero, hdiff]
          refine ⟨rfl, ⟨(u : ℤ), rfl⟩, ?_, fun _ => by ring, fun h => by omega⟩
          intro ⟨c, hc⟩
          rw [pow_succ, mul_assoc] at hc
          have hcancel : (u : ℤ) = 2 * c := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ e ≠ 0) hc
          omega
        | succ j ih =>
          intro hj_le
          obtain ⟨hK, hdvd, hndvd, hpos0, hpos1⟩ := ih (by omega)
          let x := (T_qb q' (q' : ℤ))^[j + 1] 1
          let y := (T_qb q' (q' : ℤ))^[j + 1] 2
          have hej_pos : 1 ≤ e - j := by omega
          have h2dvd : (2 : ℤ) ∣ (x - y) := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
          have hpar_eq : x % 2 = y % 2 := by omega
          have hbit_eq : isOddBit x = isOddBit y := by unfold isOddBit; rw [hpar_eq]
          have hK_next : K_qb q' (q' : ℤ) (j + 2) 1 = K_qb q' (q' : ℤ) (j + 2) 2 + 1 := by
            rw [K_qb_succ (L := j + 1), K_qb_succ (L := j + 1), hK]
            dsimp only [x, y] at hbit_eq; rw [hbit_eq]; omega
          have hnext_step : ∀ (a c : ℤ), a % 2 = c % 2 →
              (a % 2 = 0 → T_qb q' (q' : ℤ) a - T_qb q' (q' : ℤ) c = (a - c) / 2 ∧
                (q' : ℤ) * T_qb q' (q' : ℤ) c - T_qb q' (q' : ℤ) a = ((q' : ℤ) * c - a) / 2) ∧
              (a % 2 = 1 → T_qb q' (q' : ℤ) a - T_qb q' (q' : ℤ) c = (q' : ℤ) * ((a - c) / 2) ∧
                (q' : ℤ) * T_qb q' (q' : ℤ) c - T_qb q' (q' : ℤ) a =
                  ((q' : ℤ) * ((q' : ℤ) * c - a) + (q' : ℤ) * ((q' : ℤ) - 1)) / 2) := by
            intro a c hac
            obtain ⟨k, hk⟩ := hq'
            constructor
            · intro ha0
              have hc0 : c % 2 = 0 := by omega
              unfold T_qb; simp only [ha0, hc0, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              have ha2 : a = 2 * (a / 2) := by omega
              have hc2 : c = 2 * (c / 2) := by omega
              have hmul : (q' : ℤ) * c - a = 2 * ((q' : ℤ) * (c / 2) - a / 2) := by
                conv_lhs => rw [ha2, hc2]
                ring
              rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
            · intro ha1
              have hc1 : c % 2 = 1 := by omega
              have ha0' : ¬ (a % 2 = 0) := by omega
              have hc0' : ¬ (c % 2 = 0) := by omega
              unfold T_qb; simp only [ha0', hc0', ↓reduceIte]
              have hq_odd : (q' : ℤ) % 2 = 1 := by rw [hk]; push_cast; omega
              have heva : ((q' : ℤ) * a + (q' : ℤ)) % 2 = 0 := by
                rw [Int.add_emod, Int.mul_emod, hq_odd, ha1]; norm_num
              have hevc : ((q' : ℤ) * c + (q' : ℤ)) % 2 = 0 := by
                rw [Int.add_emod, Int.mul_emod, hq_odd, hc1]; norm_num
              have h2a : (q' : ℤ) * a + (q' : ℤ) = 2 * (((q' : ℤ) * a + (q' : ℤ)) / 2) := by omega
              have h2c : (q' : ℤ) * c + (q' : ℤ) = 2 * (((q' : ℤ) * c + (q' : ℤ)) / 2) := by omega
              have h2ac : a - c = 2 * ((a - c) / 2) := by omega
              refine ⟨?_, ?_⟩
              · have h1 : 2 * (((q' : ℤ) * a + (q' : ℤ)) / 2 - ((q' : ℤ) * c + (q' : ℤ)) / 2) =
                    2 * ((q' : ℤ) * ((a - c) / 2)) := by
                  calc 2 * (((q' : ℤ) * a + (q' : ℤ)) / 2 - ((q' : ℤ) * c + (q' : ℤ)) / 2)
                      = 2 * (((q' : ℤ) * a + (q' : ℤ)) / 2) - 2 * (((q' : ℤ) * c + (q' : ℤ)) / 2) := by ring
                    _ = ((q' : ℤ) * a + (q' : ℤ)) - ((q' : ℤ) * c + (q' : ℤ)) := by rw [← h2a, ← h2c]
                    _ = (q' : ℤ) * (a - c) := by ring
                    _ = (q' : ℤ) * (2 * ((a - c) / 2)) := by conv_lhs => rw [h2ac]
                    _ = 2 * ((q' : ℤ) * ((a - c) / 2)) := by ring
                omega
              · have h1 : 2 * ((q' : ℤ) * (((q' : ℤ) * c + (q' : ℤ)) / 2) - (((q' : ℤ) * a + (q' : ℤ)) / 2)) =
                    (q' : ℤ) * ((q' : ℤ) * c - a) + (q' : ℤ) * ((q' : ℤ) - 1) := by
                  calc 2 * ((q' : ℤ) * (((q' : ℤ) * c + (q' : ℤ)) / 2) - (((q' : ℤ) * a + (q' : ℤ)) / 2))
                      = (q' : ℤ) * (2 * (((q' : ℤ) * c + (q' : ℤ)) / 2)) - (2 * (((q' : ℤ) * a + (q' : ℤ)) / 2)) := by ring
                    _ = (q' : ℤ) * ((q' : ℤ) * c + (q' : ℤ)) - ((q' : ℤ) * a + (q' : ℤ)) := by rw [← h2c, ← h2a]
                    _ = (q' : ℤ) * ((q' : ℤ) * c - a) + (q' : ℤ) * ((q' : ℤ) - 1) := by ring
                omega
          obtain ⟨d, hd⟩ := hdvd
          have hd_odd : d % 2 = 1 := by
            by_contra hnot
            have h2d : (2 : ℤ) ∣ d := Int.dvd_of_emod_eq_zero (by omega)
            obtain ⟨d', rfl⟩ := h2d
            apply hndvd
            exact ⟨d', by rw [hd, pow_succ]; ring⟩
          have hhalf : (x - y) / 2 = (2 : ℤ) ^ (e - (j + 1)) * d := by
            have heq : e - j = (e - (j + 1)) + 1 := by omega
            rw [heq, pow_succ] at hd
            have : x - y = 2 * ((2 : ℤ) ^ (e - (j + 1)) * d) := by linarith
            omega
          have hns := hnext_step x y hpar_eq
          have hsub_eq : (T_qb q' (q' : ℤ))^[j + 2] 1 - (T_qb q' (q' : ℤ))^[j + 2] 2 =
              T_qb q' (q' : ℤ) x - T_qb q' (q' : ℤ) y := by
            rw [Function.iterate_succ_apply' (n := j + 1), Function.iterate_succ_apply' (n := j + 1)]
          have hqy_eq : (q' : ℤ) * (T_qb q' (q' : ℤ))^[j + 2] 2 - (T_qb q' (q' : ℤ))^[j + 2] 1 =
              (q' : ℤ) * T_qb q' (q' : ℤ) y - T_qb q' (q' : ℤ) x := by
            rw [Function.iterate_succ_apply' (n := j + 1), Function.iterate_succ_apply' (n := j + 1)]
          refine ⟨hK_next, ?_, ?_, fun h => by omega, ?_⟩
          · rw [hsub_eq]
            rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
            · rw [(hns.1 hx0).1, hhalf]; exact ⟨d, rfl⟩
            · rw [(hns.2 hx1).1, hhalf]; exact ⟨(q' : ℤ) * d, by ring⟩
          · rw [hsub_eq]
            rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
            · rw [(hns.1 hx0).1, hhalf]
              intro ⟨c, hc⟩
              rw [pow_succ, mul_assoc] at hc
              have := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (e - (j + 1)) ≠ 0) hc
              omega
            · rw [(hns.2 hx1).1, hhalf]
              intro ⟨c, hc⟩
              rw [pow_succ, mul_assoc] at hc
              have h1 : (2 : ℤ) ^ (e - (j + 1)) * ((q' : ℤ) * d) = (2 : ℤ) ^ (e - (j + 1)) * (2 * c) := by linarith
              have h2 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (e - (j + 1)) ≠ 0) h1
              have hq_odd : (q' : ℤ) % 2 = 1 := Int.odd_iff.mp hq'z_odd
              have : ((q' : ℤ) * d) % 2 = 1 := by rw [Int.mul_emod, hq_odd, hd_odd]; norm_num
              omega
          · intro _
            rw [hqy_eq]
            by_cases hj0 : j = 0
            · subst hj0
              have hx1 : x = (q' : ℤ) := by
                change (T_qb q' (q' : ℤ))^[1] 1 = (q' : ℤ)
                rw [Function.iterate_one]; unfold T_qb
                have h10 : ¬ ((1 : ℤ) % 2 = 0) := by norm_num
                simp only [h10, ↓reduceIte]
                have : (q' : ℤ) * 1 + (q' : ℤ) = 2 * (q' : ℤ) := by ring
                rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
              have hx_odd : x % 2 = 1 := by rw [hx1]; exact Int.odd_iff.mp hq'z_odd
              rw [(hns.2 hx_odd).2, hpos0 rfl, mul_zero, zero_add]
              have : (q' : ℤ) * ((q' : ℤ) - 1) ≥ 20 := by nlinarith
              omega
            · have hgt : 0 < (q' : ℤ) * y - x := hpos1 (by omega)
              rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
              · rw [(hns.1 hx0).2]
                have hev : ((q' : ℤ) * y - x) % 2 = 0 := by
                  have hy0 : y % 2 = 0 := by omega
                  rw [Int.sub_emod, Int.mul_emod, hy0, hx0]; norm_num
                omega
              · rw [(hns.2 hx1).2]
                have : (q' : ℤ) * ((q' : ℤ) * y - x) + (q' : ℤ) * ((q' : ℤ) - 1) ≥ 25 := by nlinarith
                omega
      obtain ⟨hK_e, _, hndvd_e, _, hpos_e⟩ := hdesc e le_rfl
      rw [Nat.sub_self, zero_add, pow_one] at hndvd_e
      have hpos_qy : 0 < (q' : ℤ) * (T_qb q' (q' : ℤ))^[e + 1] 2 - (T_qb q' (q' : ℤ))^[e + 1] 1 :=
        hpos_e he1
      have hpar_opp : ((T_qb q' (q' : ℤ))^[e + 1] 1) % 2 ≠ ((T_qb q' (q' : ℤ))^[e + 1] 2) % 2 := by
        intro heq; apply hndvd_e; exact Int.dvd_of_emod_eq_zero (by omega)
      -- Pick r_good ∈ {1, 1 + 2^(e+1)} so x_{e+1} is EVEN and y_{e+1} is ODD!
      have hfin : ∀ r_g : ℤ,
          K_qb q' (q' : ℤ) (e + 1) r_g = K_qb q' (q' : ℤ) (e + 1) (r_g + 1) + 1 →
          ((T_qb q' (q' : ℤ))^[e + 1] r_g) % 2 = 0 →
          ((T_qb q' (q' : ℤ))^[e + 1] (r_g + 1)) % 2 = 1 →
          0 < (q' : ℤ) * (T_qb q' (q' : ℤ))^[e + 1] (r_g + 1) - (T_qb q' (q' : ℤ))^[e + 1] r_g →
          K_qb q' (q' : ℤ) (e + 2) (r_g + 1) = K_qb q' (q' : ℤ) (e + 2) r_g ∧
          1 ≤ K_qb q' (q' : ℤ) (e + 2) r_g ∧
          (T_qb q' (q' : ℤ))^[e + 2] (r_g + 1) - (T_qb q' (q' : ℤ))^[e + 2] r_g ≠ 0 := by
        intro r_g hKg hxe hye hpg
        have hbx : isOddBit ((T_qb q' (q' : ℤ))^[e + 1] r_g) = 0 := by unfold isOddBit; simp only [hxe, ↓reduceIte]
        have hby : isOddBit ((T_qb q' (q' : ℤ))^[e + 1] (r_g + 1)) = 1 := by
          unfold isOddBit; have h1 : ¬ (((T_qb q' (q' : ℤ))^[e + 1] (r_g + 1)) % 2 = 0) := by omega
          simp only [h1, ↓reduceIte]
        refine ⟨by rw [K_qb_succ (L := e + 1), K_qb_succ (L := e + 1), hKg, hbx, hby],
          by rw [K_qb_succ (L := e + 1), hKg]; omega, ?_⟩
        rw [Function.iterate_succ_apply' (n := e + 1), Function.iterate_succ_apply' (n := e + 1)]
        let x_e := (T_qb q' (q' : ℤ))^[e + 1] r_g
        let y_e := (T_qb q' (q' : ℤ))^[e + 1] (r_g + 1)
        change T_qb q' (q' : ℤ) y_e - T_qb q' (q' : ℤ) x_e ≠ 0
        unfold T_qb
        have hxe' : x_e % 2 = 0 := hxe
        have hye' : y_e % 2 = 1 := hye
        have h1 : ¬ (y_e % 2 = 0) := by omega
        simp only [hxe', h1, ↓reduceIte]
        have hq_odd : (q' : ℤ) % 2 = 1 := Int.odd_iff.mp hq'z_odd
        have h2y : ((q' : ℤ) * y_e + (q' : ℤ)) % 2 = 0 := by
          rw [Int.add_emod, Int.mul_emod, hq_odd, hye']; norm_num
        have hpg' : 0 < (q' : ℤ) * y_e - x_e := hpg
        omega
      by_cases hxe : ((T_qb q' (q' : ℤ))^[e + 1] 1) % 2 = 0
      · have hye : ((T_qb q' (q' : ℤ))^[e + 1] (1 + 1)) % 2 = 1 := by
          have h2 : ((T_qb q' (q' : ℤ))^[e + 1] 2) % 2 = 1 := by
            have := Int.emod_two_eq_zero_or_one ((T_qb q' (q' : ℤ))^[e + 1] 2); omega
          simpa using h2
        exact ⟨e + 2, 1, hfin 1 hK_e hxe hye hpos_qy⟩
      · -- Shift r_g = 2^(e+1) + 1!
        have hxe1 : ((T_qb q' (q' : ℤ))^[e + 1] 1) % 2 = 1 := by omega
        have hye0 : ((T_qb q' (q' : ℤ))^[e + 1] 2) % 2 = 0 := by
          have := Int.emod_two_eq_zero_or_one ((T_qb q' (q' : ℤ))^[e + 1] 2); omega
        have hlinx := T_qb_iterate_linear hq' hq'z_odd (e + 1) 1 1
        have hliny := T_qb_iterate_linear hq' hq'z_odd (e + 1) 1 2
        rw [mul_one] at hlinx hliny
        rw [mul_one] at hlinx hliny
        have hadd : (2 : ℤ) ^ (e + 1) + 1 + 1 = (2 : ℤ) ^ (e + 1) + 2 := by ring
        have hK_shift : K_qb q' (q' : ℤ) (e + 1) ((2 : ℤ) ^ (e + 1) + 1) =
            K_qb q' (q' : ℤ) (e + 1) ((2 : ℤ) ^ (e + 1) + 1 + 1) + 1 := by
          rw [hadd, hlinx.1, hliny.1, hK_e]
        have hqpow_odd : ∀ k : ℕ, ((q' : ℤ) ^ k) % 2 = 1 := fun k => Int.odd_iff.mp (Odd.pow hq'z_odd)
        have hxe_s : ((T_qb q' (q' : ℤ))^[e + 1] ((2 : ℤ) ^ (e + 1) + 1)) % 2 = 0 := by
          rw [hlinx.2, Int.add_emod, hqpow_odd, hxe1]; norm_num
        have hye_s : ((T_qb q' (q' : ℤ))^[e + 1] ((2 : ℤ) ^ (e + 1) + 1 + 1)) % 2 = 1 := by
          rw [hadd, hliny.2, Int.add_emod, hqpow_odd, hye0]; norm_num
        have hpos_s : 0 < (q' : ℤ) * (T_qb q' (q' : ℤ))^[e + 1] ((2 : ℤ) ^ (e + 1) + 1 + 1) -
            (T_qb q' (q' : ℤ))^[e + 1] ((2 : ℤ) ^ (e + 1) + 1) := by
          rw [hadd, hlinx.2, hliny.2, hK_e, pow_succ']
          linarith
        exact ⟨e + 2, (2 : ℤ) ^ (e + 1) + 1, hfin _ hK_shift hxe_s hye_s hpos_s⟩
    -- Now handle general odd X, odd b!
    by_cases hmod4 : (((2 * m + 1 : ℕ) : ℤ) * X + b) % 4 = 0
    · by_cases hnz : ((2 * m + 1 : ℕ) : ℤ) * X + b ≠ 0
      · -- 2-step excursion with Y = (q * X + b) / 4 ≠ 0!
        let r0 : ℤ := if (((2 * m + 1 : ℕ) : ℤ) * 1 + b) % 4 = 0 then 1 else 3
        have hr0_odd : r0 % 2 = 1 := by dsimp only [r0]; split_ifs <;> omega
        have hqr0 : (((2 * m + 1 : ℕ) : ℤ) * r0 + b) % 4 = 0 := by
          dsimp only [r0]; rw [hb']; push_cast; split_ifs <;> omega
        have hr0X_mod4 : (r0 + X) % 4 = 2 := by
          have h1 : (((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b) % 4 = 0 := by
            have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b =
                (((2 * m + 1 : ℕ) : ℤ) * r0 + b) + (((2 * m + 1 : ℕ) : ℤ) * X + b) := by ring
            omega
          have h2b : (2 * b) % 4 = 2 := by rw [hb']; omega
          have hq4 : ((2 * m + 1 : ℕ) : ℤ) % 4 = 1 ∨ ((2 * m + 1 : ℕ) : ℤ) % 4 = 3 := by push_cast; omega
          have hr4 : (r0 + X) % 4 = 0 ∨ (r0 + X) % 4 = 1 ∨ (r0 + X) % 4 = 2 ∨ (r0 + X) % 4 = 3 := by omega
          rw [Int.add_emod, Int.mul_emod, h2b] at h1
          rcases hq4 with hq4 | hq4 <;> rcases hr4 with hr4 | hr4 | hr4 | hr4 <;>
            (rw [hq4, hr4] at h1; omega)
        have hstep_x : (T_qb (2 * m + 1) b)^[2] r0 = (((2 * m + 1 : ℕ) : ℤ) * r0 + b) / 4 ∧
            K_qb (2 * m + 1) b 2 r0 = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hx0 : ¬ (r0 % 2 = 0) := by omega
          have hT1 : T_qb (2 * m + 1) b r0 = (((2 * m + 1 : ℕ) : ℤ) * r0 + b) / 2 := by
            unfold T_qb; simp only [hx0, ↓reduceIte]
          have hx1' : ((((2 * m + 1 : ℕ) : ℤ) * r0 + b) / 2) % 2 = 0 := by omega
          have hT2 : T_qb (2 * m + 1) b (T_qb (2 * m + 1) b r0) = (((2 * m + 1 : ℕ) : ℤ) * r0 + b) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hx1', ↓reduceIte]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit r0 + isOddBit (T_qb (2 * m + 1) b r0) = 1
          rw [hT1]; unfold isOddBit
          simp only [hx0, hx1', ↓reduceIte]
        have hstep_y : (T_qb (2 * m + 1) b)^[2] (r0 + X) =
            (((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b) / 4 ∧
            K_qb (2 * m + 1) b 2 (r0 + X) = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hy0 : (r0 + X) % 2 = 0 := by omega
          have hT1 : T_qb (2 * m + 1) b (r0 + X) = (r0 + X) / 2 := by
            unfold T_qb; simp only [hy0, ↓reduceIte]
          have hy1' : ¬ (((r0 + X) / 2) % 2 = 0) := by omega
          have hT2 : T_qb (2 * m + 1) b (T_qb (2 * m + 1) b (r0 + X)) =
              (((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hy1', ↓reduceIte]
            have h2 : r0 + X = 2 * ((r0 + X) / 2) := by omega
            have h4 : ((2 * m + 1 : ℕ) : ℤ) * ((r0 + X) / 2) + b =
                (((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b) / 2 := by
              have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b =
                  2 * (((2 * m + 1 : ℕ) : ℤ) * ((r0 + X) / 2) + b) := by
                conv_lhs => rw [h2]
                ring
              rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
            rw [h4]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit (r0 + X) + isOddBit (T_qb (2 * m + 1) b (r0 + X)) = 1
          rw [hT1]; unfold isOddBit
          simp only [hy0, hy1', ↓reduceIte]
        refine ⟨2, r0, by rw [hstep_x.2, hstep_y.2], by rw [hstep_x.2], ?_⟩
        rw [hstep_x.1, hstep_y.1]
        have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b) / 4 -
            (((2 * m + 1 : ℕ) : ℤ) * r0 + b) / 4 =
            (((2 * m + 1 : ℕ) : ℤ) * X + b) / 4 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (r0 + X) + 2 * b =
              (((2 * m + 1 : ℕ) : ℤ) * r0 + b) + (((2 * m + 1 : ℕ) : ℤ) * X + b) := by ring
          omega
        rw [hdiff]; omega
      · -- b = -q * X! Scale hspecial by (-X)!
        push Not at hnz
        have hb_eq : b = ((2 * m + 1 : ℕ) : ℤ) * (-X) := by linarith
        obtain ⟨s, r', hKs, hK1, hYne⟩ := hspecial (2 * m + 1) ⟨m, rfl⟩ hq5
        -- Scaling: T_qb q (q * (-X)) ((-X) * z) = (-X) * T_qb q q z!
        have hscale : ∀ (t : ℕ) (z : ℤ),
            (T_qb (2 * m + 1) b)^[t] ((-X) * z) = (-X) * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z ∧
            K_qb (2 * m + 1) b t ((-X) * z) = K_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ) t z := by
          intro t z
          induction t with
          | zero => simp [K_qb]
          | succ t ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
              K_qb_succ, K_qb_succ, ih.2, ih.1]
            have hstep1 : ∀ w : ℤ, T_qb (2 * m + 1) b ((-X) * w) =
                (-X) * T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ) w := by
              intro w
              unfold T_qb
              have hnX_odd : (-X) % 2 = 1 := by omega
              have hmod : ((-X) * w) % 2 = 0 ↔ w % 2 = 0 := by
                rw [Int.mul_emod, hnX_odd, one_mul, Int.emod_emod]
              by_cases hw : w % 2 = 0
              · simp only [hw, hmod.mpr hw, ↓reduceIte]
                have hw2 : w = 2 * (w / 2) := by omega
                have h2 : (-X) * w = 2 * ((-X) * (w / 2)) := by (conv_lhs => rw [hw2]); ring
                rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
              · have hnw : ¬ (((-X) * w) % 2 = 0) := fun h => hw (hmod.mp h)
                simp only [hw, hnw, ↓reduceIte]
                have hw1 : w % 2 = 1 := by omega
                have hq1 : ((2 * m + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
                have hev : (((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) % 2 = 0 := by
                  rw [Int.add_emod, Int.mul_emod, hq1, hw1]; norm_num
                have h1 : ((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ) =
                    2 * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2) := by omega
                have h2 : ((2 * m + 1 : ℕ) : ℤ) * ((-X) * w) + b =
                    2 * ((-X) * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by
                  calc ((2 * m + 1 : ℕ) : ℤ) * ((-X) * w) + b
                      = (-X) * (((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) := by rw [hb_eq]; ring
                    _ = (-X) * (2 * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by conv_lhs => rw [h1]
                    _ = 2 * ((-X) * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by ring
                rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
            refine ⟨hstep1 _, ?_⟩
            congr 1; unfold isOddBit
            have hnX_odd : (-X) % 2 = 1 := by omega
            have hmod : ((-X) * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0 ↔
                ((T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0 := by
              rw [Int.mul_emod, hnX_odd, one_mul, Int.emod_emod]
            by_cases hw : ((T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0
            · simp only [hw, hmod.mpr hw, ↓reduceIte]
            · have hnw : ¬ (((-X) * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0) := fun h => hw (hmod.mp h)
              simp only [hw, hnw, ↓reduceIte]
        refine ⟨s, (-X) * (r' + 1), ?_, ?_, ?_⟩
        · have ha : (-X) * (r' + 1) + X = (-X) * r' := by ring
          rw [ha, (hscale s r').2, (hscale s (r' + 1)).2, hKs]
        · rw [(hscale s (r' + 1)).2, hKs]; exact hK1
        · have ha : (-X) * (r' + 1) + X = (-X) * r' := by ring
          rw [ha, (hscale s r').1, (hscale s (r' + 1)).1, ← mul_sub]
          intro h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · omega
          · exact hYne (by linarith)
    · -- Otherwise (q * X - b) % 4 = 0!
      have hqX_odd : (((2 * m + 1 : ℕ) : ℤ) * X) % 2 = 1 := by
        have hq1 : ((2 * m + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
        rw [Int.mul_emod, hq1, hXodd]; norm_num
      have hmod4' : (((2 * m + 1 : ℕ) : ℤ) * X - b) % 4 = 0 := by rw [hb'] at hmod4 ⊢; omega
      by_cases hnz : ((2 * m + 1 : ℕ) : ℤ) * X - b ≠ 0
      · -- 2-step excursion at r = 2 giving Y = (q * X - b) / 4 ≠ 0!
        have hqrX : (((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) % 4 = 0 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b =
              (((2 * m + 1 : ℕ) : ℤ) * X - b) + 4 * (m : ℤ) + 2 + 2 * b := by push_cast; ring
          rw [hb'] at this; omega
        have hstep_x : (T_qb (2 * m + 1) b)^[2] 2 = (((2 * m + 1 : ℕ) : ℤ) * 2 + 2 * b) / 4 ∧
            K_qb (2 * m + 1) b 2 2 = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hT1 : T_qb (2 * m + 1) b 2 = 1 := by unfold T_qb; norm_num
          have hx0 : (2 : ℤ) % 2 = 0 := by norm_num
          have hx1 : ¬ ((1 : ℤ) % 2 = 0) := by norm_num
          rw [hT1]
          refine ⟨?_, ?_⟩
          · unfold T_qb; simp only [hx1, ↓reduceIte]; rw [hb']; push_cast; omega
          · unfold isOddBit; simp only [hx0, hx1, ↓reduceIte]
        have hstep_y : (T_qb (2 * m + 1) b)^[2] (2 + X) =
            (((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) / 4 ∧
            K_qb (2 * m + 1) b 2 (2 + X) = 1 := by
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
            K_qb, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have hy0 : ¬ ((2 + X) % 2 = 0) := by omega
          have hT1 : T_qb (2 * m + 1) b (2 + X) = (((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) / 2 := by
            unfold T_qb; simp only [hy0, ↓reduceIte]
          have hy1' : ((((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) / 2) % 2 = 0 := by omega
          have hT2 : T_qb (2 * m + 1) b (T_qb (2 * m + 1) b (2 + X)) =
              (((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) / 4 := by
            rw [hT1]; unfold T_qb; simp only [hy1', ↓reduceIte]; omega
          refine ⟨hT2, ?_⟩
          change isOddBit (2 + X) + isOddBit (T_qb (2 * m + 1) b (2 + X)) = 1
          rw [hT1]; unfold isOddBit
          simp only [hy0, hy1', ↓reduceIte]
        refine ⟨2, 2, by rw [hstep_x.2, hstep_y.2], by rw [hstep_x.2], ?_⟩
        rw [hstep_x.1, hstep_y.1]
        have hdiff : (((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b) / 4 -
            (((2 * m + 1 : ℕ) : ℤ) * 2 + 2 * b) / 4 =
            (((2 * m + 1 : ℕ) : ℤ) * X - b) / 4 := by
          have : ((2 * m + 1 : ℕ) : ℤ) * (2 + X) + b =
              (((2 * m + 1 : ℕ) : ℤ) * 2 + 2 * b) + (((2 * m + 1 : ℕ) : ℤ) * X - b) := by ring
          have h2 : (((2 * m + 1 : ℕ) : ℤ) * 2 + 2 * b) % 4 = 0 := by rw [hb']; push_cast; omega
          omega
        rw [hdiff]; omega
      · -- b = q * X! Scale hspecial by X!
        push Not at hnz
        have hb_eq : b = ((2 * m + 1 : ℕ) : ℤ) * X := by linarith
        obtain ⟨s, r', hKs, hK1, hYne⟩ := hspecial (2 * m + 1) ⟨m, rfl⟩ hq5
        have hscale : ∀ (t : ℕ) (z : ℤ),
            (T_qb (2 * m + 1) b)^[t] (X * z) = X * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z ∧
            K_qb (2 * m + 1) b t (X * z) = K_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ) t z := by
          intro t z
          induction t with
          | zero => simp [K_qb]
          | succ t ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
              K_qb_succ, K_qb_succ, ih.2, ih.1]
            have hstep1 : ∀ w : ℤ, T_qb (2 * m + 1) b (X * w) =
                X * T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ) w := by
              intro w
              unfold T_qb
              have hmod : (X * w) % 2 = 0 ↔ w % 2 = 0 := by
                rw [Int.mul_emod, hXodd, one_mul, Int.emod_emod]
              by_cases hw : w % 2 = 0
              · simp only [hw, hmod.mpr hw, ↓reduceIte]
                have hw2 : w = 2 * (w / 2) := by omega
                have h2 : X * w = 2 * (X * (w / 2)) := by (conv_lhs => rw [hw2]); ring
                rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
              · have hnw : ¬ ((X * w) % 2 = 0) := fun h => hw (hmod.mp h)
                simp only [hw, hnw, ↓reduceIte]
                have hw1 : w % 2 = 1 := by omega
                have hq1 : ((2 * m + 1 : ℕ) : ℤ) % 2 = 1 := by push_cast; omega
                have hev : (((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) % 2 = 0 := by
                  rw [Int.add_emod, Int.mul_emod, hq1, hw1]; norm_num
                have h1 : ((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ) =
                    2 * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2) := by omega
                have h2 : ((2 * m + 1 : ℕ) : ℤ) * (X * w) + b =
                    2 * (X * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by
                  calc ((2 * m + 1 : ℕ) : ℤ) * (X * w) + b
                      = X * (((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) := by rw [hb_eq]; ring
                    _ = X * (2 * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by conv_lhs => rw [h1]
                    _ = 2 * (X * ((((2 * m + 1 : ℕ) : ℤ) * w + ((2 * m + 1 : ℕ) : ℤ)) / 2)) := by ring
                rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
            refine ⟨hstep1 _, ?_⟩
            congr 1; unfold isOddBit
            have hmod : (X * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0 ↔
                ((T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0 := by
              rw [Int.mul_emod, hXodd, one_mul, Int.emod_emod]
            by_cases hw : ((T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0
            · simp only [hw, hmod.mpr hw, ↓reduceIte]
            · have hnw : ¬ ((X * (T_qb (2 * m + 1) ((2 * m + 1 : ℕ) : ℤ))^[t] z) % 2 = 0) := fun h => hw (hmod.mp h)
              simp only [hw, hnw, ↓reduceIte]
        refine ⟨s, X * r', ?_, ?_, ?_⟩
        · have ha : X * r' + X = X * (r' + 1) := by ring
          rw [ha, (hscale s r').2, (hscale s (r' + 1)).2, hKs]
        · rw [(hscale s r').2]; exact hK1
        · have ha : X * r' + X = X * (r' + 1) := by ring
          rw [ha, (hscale s r').1, (hscale s (r' + 1)).1, ← mul_sub]
          exact mul_ne_zero hX0 hYne

/-- Exact integer trajectory identity `2^t * T_{q,b}^[t](z) = q^{K(t, z)} * z + b * Q`! -/
private lemma two_pow_mul_T_qb_iterate_mod_b {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b)
    (t : ℕ) (z : ℤ) :
    ∃ Q : ℤ, (2 : ℤ) ^ t * (T_qb q b)^[t] z = (q : ℤ) ^ (K_qb q b t z) * z + b * Q := by
  induction t with
  | zero => exact ⟨0, by simp [K_qb]⟩
  | succ t ih =>
    obtain ⟨Q, hQ⟩ := ih
    rw [Function.iterate_succ_apply', K_qb_succ]
    let zt := (T_qb q b)^[t] z
    change ∃ Q', (2 : ℤ) ^ (t + 1) * T_qb q b zt = (q : ℤ) ^ (K_qb q b t z + isOddBit zt) * z + b * Q'
    unfold T_qb isOddBit
    by_cases h : zt % 2 = 0
    · simp only [h, ↓reduceIte, add_zero]
      have h2 : zt = 2 * (zt / 2) := by omega
      refine ⟨Q, ?_⟩
      rw [pow_succ, mul_assoc, ← h2]
      exact hQ
    · simp only [h, ↓reduceIte]
      have hzt1 : zt % 2 = 1 := by omega
      have hq1 : (q : ℤ) % 2 = 1 := by obtain ⟨q', rfl⟩ := hq; push_cast; omega
      have hb1 : b % 2 = 1 := by obtain ⟨b', rfl⟩ := hb; omega
      have hev : ((q : ℤ) * zt + b) % 2 = 0 := by
        rw [Int.add_emod, Int.mul_emod, hq1, hzt1, hb1]; norm_num
      have h2 : (q : ℤ) * zt + b = 2 * (((q : ℤ) * zt + b) / 2) := by omega
      refine ⟨(q : ℤ) * Q + (2 : ℤ) ^ t, ?_⟩
      rw [pow_succ, mul_assoc, ← h2, mul_add, ← mul_assoc, mul_comm ((2 : ℤ) ^ t) (q : ℤ),
        mul_assoc]
      have hQ' : (2 : ℤ) ^ t * zt = (q : ℤ) ^ (K_qb q b t z) * z + b * Q := hQ
      rw [hQ', pow_succ]
      ring

/-- **Pillar 1, Theorem 5 (`theorem_q_equals_3_uniqueness_for_algebraic_coalescence`):**
For EVERY odd `q ≥ 5`, EVERY odd `b : ℤ`, and EVERY `δ ≠ 0`, there exists a strict upper bound
`θ < 1` such that `c_{q, b}^{(δ)}(L) ≤ θ` for ALL `L : ℕ` (so `sup_L c_{q, b}^{(δ)}(L) < 1`
strictly!). Combined with Theorem 2 (`c_{3, 1}^{(δ)}(L) → 1`), this makes `q = 3` the UNIQUE
odd multiplier `q ≥ 3` with asymptotic density-`1` algebraic coalescence! -/
theorem theorem_q_equals_3_uniqueness_for_algebraic_coalescence
    (q : ℕ) (b : ℤ) (δ : ℤ) (hq : Odd q) (hq5 : 5 ≤ q) (hb : Odd b) (hδ : δ ≠ 0) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ L : ℕ, c_qb q b δ L ≤ θ := by
  -- First prove the b = 1 case for EVERY nonzero δ' ≠ 0!
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hcase_one : ∀ (δ' : ℤ), δ' ≠ 0 → ∃ θ : ℝ, θ < 1 ∧ ∀ L : ℕ, c_qb q 1 δ' L ≤ θ := by
    intro δ' hδ'
    let R : ℝ := (10 : ℝ) ^ (25 : ℕ)
    have hR_pos : (0 : ℝ) < R := by dsimp only [R]; norm_num
    -- By induction on N, reach an equal-K excursion with |Y| ≥ N!
    have hreach : ∀ N : ℕ, ∃ (s : ℕ) (r : ℤ),
        K_qb q 1 s (r + δ') = K_qb q 1 s r ∧
        (N : ℤ) < |(T_qb q 1)^[s] (r + δ') - (T_qb q 1)^[s] r| := by
      intro N
      induction N with
      | zero =>
        refine ⟨0, 0, rfl, ?_⟩
        simp only [Function.iterate_zero, id_eq, zero_add, sub_zero, Nat.cast_zero]
        exact abs_pos.mpr hδ'
      | succ N ih =>
        obtain ⟨s₁, r₁, hK₁, hgt₁⟩ := ih
        let Y := (T_qb q 1)^[s₁] (r₁ + δ') - (T_qb q 1)^[s₁] r₁
        have hY0 : Y ≠ 0 := by intro h0; dsimp only [Y] at h0; rw [h0, abs_zero] at hgt₁; omega
        obtain ⟨s₂, r₂, hK₂, hgt₂⟩ := q5_one_step_strict_growth hq hq5 hY0
        obtain ⟨r, hKr, _, hZr⟩ := equal_K_excursion_compose hq hb1 hK₁ rfl hK₂ rfl
        refine ⟨s₁ + s₂, r, hKr, ?_⟩
        rw [hZr]
        have : (N : ℤ) + 1 ≤ |Y| := by dsimp only [Y]; omega
        push_cast; linarith
    obtain ⟨s, r₀, hKs, hYgt⟩ := hreach (10 ^ 25 + 1)
    let Y := (T_qb q 1)^[s] (r₀ + δ') - (T_qb q 1)^[s] r₀
    have hYR : R < |(Y : ℝ)| := by
      dsimp only [R, Y]
      have h1 : ((10 ^ 25 + 1 : ℕ) : ℝ) < (|Y| : ℝ) := by exact_mod_cast hYgt
      have h2 : (|Y| : ℝ) = |(Y : ℝ)| := by exact_mod_cast (Int.cast_abs (a := Y)).symm
      rw [h2] at h1
      push_cast at h1; linarith
    have hWY_lt : supermartW R Y < 1 := by
      unfold supermartW
      have hnot : ¬ (|(Y : ℝ)| ≤ R) := not_le.mpr hYR
      simp only [hnot, ↓reduceIte]
      have hdiv_lt : R / |(Y : ℝ)| < 1 := (div_lt_one (hR_pos.trans hYR)).mpr hYR
      exact Real.rpow_lt_one (by positivity) hdiv_lt (by norm_num)
    refine ⟨1 - ((2 ^ s : ℝ))⁻¹ * (1 - supermartW R Y), ?_, fun L => ?_⟩
    · have : 0 < ((2 ^ s : ℝ))⁻¹ * (1 - supermartW R Y) := by
        refine mul_pos (by positivity) (by linarith)
      linarith
    · by_cases hsL : s ≤ L
      · have hcyl := c_qb_le_one_sub_cylinder hq hb1 δ' s r₀ hKs L hsL
        have hW := c_qb_one_le_supermartW hq hq5 (L - s) Y
        have hmul : ((2 ^ s : ℝ))⁻¹ * (1 - supermartW R Y) ≤ ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q 1 Y (L - s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have hmono := c_qb_mono hq hb1 δ' (by omega : L ≤ s)
        have hcyl := c_qb_le_one_sub_cylinder hq hb1 δ' s r₀ hKs s le_rfl
        have hW := c_qb_one_le_supermartW hq hq5 (s - s) Y
        have hmul : ((2 ^ s : ℝ))⁻¹ * (1 - supermartW R Y) ≤ ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q 1 Y (s - s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
  -- Now handle arbitrary odd b!
  -- Split |b| = d * b' where every prime dividing d divides q (so d ∣ q^a) and gcd(b', q) = 1!
  have hb_ne : b ≠ 0 := by obtain ⟨b', rfl⟩ := hb; omega
  have hb_nat_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb_ne
  -- Factor b.natAbs by repeatedly dividing out gcd(m, q) at most b.natAbs times!
  have hfactor_b : ∃ (a : ℕ) (d b' : ℕ), b.natAbs = d * b' ∧ d ∣ q ^ a ∧ Nat.Coprime b' q := by
    have haux : ∀ (n m : ℕ), 0 < m → m ≤ n →
        ∃ (a d b' : ℕ), m = d * b' ∧ d ∣ q ^ a ∧ Nat.Coprime b' q := by
      intro n
      induction n with
      | zero => intro m hm hle; omega
      | succ n ih =>
        intro m hm hle
        by_cases hcop : Nat.Coprime m q
        · exact ⟨0, 1, m, (one_mul m).symm, by simp, hcop⟩
        · let g := Nat.gcd m q
          have hg_gt1 : 1 < g := by
            have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hm
            have hg_ne1 : g ≠ 1 := hcop
            omega
          have hgm : g ∣ m := Nat.gcd_dvd_left m q
          have hgq : g ∣ q := Nat.gcd_dvd_right m q
          obtain ⟨m', hm'⟩ := hgm
          have hm'_pos : 0 < m' := by
            by_contra h0
            have hm'0 : m' = 0 := by omega
            rw [hm'0, mul_zero] at hm'; omega
          have hm'_lt : m' < m := by nlinarith
          obtain ⟨a, d, b', hmb', hdq, hcop'⟩ := ih m' hm'_pos (by omega)
          refine ⟨a + 1, g * d, b', ?_, ?_, hcop'⟩
          · rw [hm', hmb']; ring
          · rw [pow_succ']
            exact mul_dvd_mul hgq hdq
    exact haux b.natAbs b.natAbs hb_nat_pos le_rfl
  obtain ⟨a, d, b', hba, hdq, hcop_b'q⟩ := hfactor_b
  by_cases hb'dvd : (b' : ℤ) ∣ δ
  · -- Case 1: b' ∣ δ! Chain a nonzero-exit excursions (each adding ≥ 1 to K) so K ≥ a and Y ≠ 0!
    have hchain : ∀ k : ℕ, ∃ (s : ℕ) (r : ℤ),
        K_qb q b s (r + δ) = K_qb q b s r ∧ k ≤ K_qb q b s r ∧
        (T_qb q b)^[s] (r + δ) - (T_qb q b)^[s] r ≠ 0 := by
      intro k
      induction k with
      | zero => exact ⟨0, 0, rfl, Nat.zero_le _, by simpa using hδ⟩
      | succ k ih =>
        obtain ⟨s₁, r₁, hK₁, hge₁, hYne⟩ := ih
        obtain ⟨s₂, r₂, hK₂, hge₂, hZne⟩ := q5_nonzero_exit_pos_K hq hb hq5 hYne
        obtain ⟨r, hKr, hKsum, hZr⟩ := equal_K_excursion_compose hq hb hK₁ rfl hK₂ rfl
        refine ⟨s₁ + s₂, r, hKr, by omega, by rwa [hZr]⟩
    obtain ⟨s, r₀, hKs, hKa, hYne⟩ := hchain a
    let Y := (T_qb q b)^[s] (r₀ + δ) - (T_qb q b)^[s] r₀
    -- Show b ∣ Y!
    have hb_dvd_Y : b ∣ Y := by
      obtain ⟨Q₁, hQ₁⟩ := two_pow_mul_T_qb_iterate_mod_b hq hb s r₀
      obtain ⟨Q₂, hQ₂⟩ := two_pow_mul_T_qb_iterate_mod_b hq hb s (r₀ + δ)
      have h2Y : (2 : ℤ) ^ s * Y = (q : ℤ) ^ (K_qb q b s r₀) * δ + b * (Q₂ - Q₁) := by
        dsimp only [Y]; rw [hKs] at hQ₂; linarith
      have hd_dvd : (d : ℤ) ∣ (q : ℤ) ^ (K_qb q b s r₀) := by
        have h1 : d ∣ q ^ (K_qb q b s r₀) := dvd_trans hdq (Nat.pow_dvd_pow q hKa)
        exact_mod_cast h1
      have hba_dvd : (b.natAbs : ℤ) ∣ (q : ℤ) ^ (K_qb q b s r₀) * δ := by
        have h1 : (b.natAbs : ℤ) = (d : ℤ) * (b' : ℤ) := by exact_mod_cast hba
        rw [h1]
        exact mul_dvd_mul hd_dvd hb'dvd
      have hb_dvd_rhs : b ∣ ((2 : ℤ) ^ s * Y) := by
        rw [h2Y]
        refine dvd_add ?_ (dvd_mul_right b _)
        exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hba_dvd
      have hcop_2b : Nat.Coprime (2 ^ s) b.natAbs := by
        have hb_odd_nat : b.natAbs % 2 = 1 := by
          obtain ⟨b₀, rfl⟩ := hb; omega
        exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hb_odd_nat)).pow_left s
      have hdvd_nat : b.natAbs ∣ (2 ^ s * Y.natAbs) := by
        have h1 : (b.natAbs : ℤ) ∣ ((2 : ℤ) ^ s * Y) := dvd_trans (Int.natAbs_dvd.mpr dvd_rfl) hb_dvd_rhs
        have h2 := Int.natCast_dvd.mp h1
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
      have hYnat := hcop_2b.symm.dvd_of_dvd_mul_left hdvd_nat
      exact Int.natAbs_dvd.mp (Int.dvd_natAbs.mp (by exact_mod_cast hYnat))
    obtain ⟨δ', hY_eq⟩ := hb_dvd_Y
    have hδ'ne : δ' ≠ 0 := by
      intro h0; apply hYne; dsimp only [Y] at hY_eq; rw [hY_eq, h0, mul_zero]
    obtain ⟨θ', hθ'_lt, hθ'_le⟩ := hcase_one δ' hδ'ne
    refine ⟨1 - ((2 ^ s : ℝ))⁻¹ * (1 - θ'), ?_, fun L => ?_⟩
    · have : 0 < ((2 ^ s : ℝ))⁻¹ * (1 - θ') := mul_pos (by positivity) (by linarith)
      linarith
    · have hconj : ∀ m : ℕ, c_qb q b Y m ≤ θ' := fun m => by
        rw [hY_eq, c_qb_scaling_conjugacy hq hb δ' m]; exact hθ'_le m
      by_cases hsL : s ≤ L
      · have hcyl := c_qb_le_one_sub_cylinder hq hb δ s r₀ hKs L hsL
        have hW := hconj (L - s)
        have hmul : ((2 ^ s : ℝ))⁻¹ * (1 - θ') ≤ ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q b Y (L - s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have hmono := c_qb_mono hq hb δ (by omega : L ≤ s)
        have hcyl := c_qb_le_one_sub_cylinder hq hb δ s r₀ hKs s le_rfl
        have hW := hconj (s - s)
        have hmul : ((2 ^ s : ℝ))⁻¹ * (1 - θ') ≤ ((2 ^ s : ℝ))⁻¹ * (1 - c_qb q b Y (s - s)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
  · -- Case 2: b' ∤ δ ⟹ c_qb q b δ L = 0 for ALL L!
    refine ⟨0, by norm_num, fun L => ?_⟩
    have hempty : (Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb q b δ L (r : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hcoal
      obtain ⟨hK, hT⟩ := hcoal
      obtain ⟨Q₁, hQ₁⟩ := two_pow_mul_T_qb_iterate_mod_b hq hb L (r : ℤ)
      obtain ⟨Q₂, hQ₂⟩ := two_pow_mul_T_qb_iterate_mod_b hq hb L ((r : ℤ) + δ)
      rw [hT, hK] at hQ₁
      have h0 : (q : ℤ) ^ (K_qb q b L ((r : ℤ) + δ)) * δ = b * (Q₁ - Q₂) := by linarith
      have hb'_dvd_b : (b' : ℤ) ∣ b := by
        have h1 : (b' : ℤ) ∣ (b.natAbs : ℤ) := by
          have : b' ∣ b.natAbs := ⟨d, by rw [hba, mul_comm]⟩
          exact_mod_cast this
        exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
      have hb'_dvd_prod : (b' : ℤ) ∣ ((q : ℤ) ^ (K_qb q b L ((r : ℤ) + δ)) * δ) := by
        rw [h0]; exact dvd_mul_of_dvd_left hb'_dvd_b _
      have hb'_dvd_nat : b' ∣ (q ^ (K_qb q b L ((r : ℤ) + δ)) * δ.natAbs) := by
        have h1 := Int.natCast_dvd.mp hb'_dvd_prod
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
      have hcop_pow : Nat.Coprime b' (q ^ (K_qb q b L ((r : ℤ) + δ))) := hcop_b'q.pow_right _
      have hδ_nat : b' ∣ δ.natAbs := hcop_pow.dvd_of_dvd_mul_left hb'_dvd_nat
      exact hb'dvd (Int.natCast_dvd.mpr hδ_nat)
    unfold c_qb
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-! ### Pillar 1, Theorem 2: Uniform Foster–Lyapunov Coalescence Rate (`Wave 282B Thms 2A–2C & 3A`) -/

/-- Exact 1D simple symmetric random walk distribution `p_ssrw n m = ℙ(Z_n = m)`. -/
private noncomputable def p_ssrw : ℕ → ℤ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => (p_ssrw n (m - 1) + p_ssrw n (m + 1)) / 2

private lemma p_ssrw_nonneg (n : ℕ) : ∀ m : ℤ, 0 ≤ p_ssrw n m := by
  induction n with
  | zero => intro m; unfold p_ssrw; split_ifs <;> norm_num
  | succ n ih => intro m; unfold p_ssrw; linarith [ih (m - 1), ih (m + 1)]

private lemma p_ssrw_symm (n : ℕ) : ∀ m : ℤ, p_ssrw n (-m) = p_ssrw n m := by
  induction n with
  | zero =>
    intro m; unfold p_ssrw
    by_cases hm : m = 0
    · subst hm; simp
    · have hnm : -m ≠ 0 := by omega
      simp only [hm, hnm, ↓reduceIte]
  | succ n ih =>
    intro m; unfold p_ssrw
    have h1 : -m - 1 = -(m + 1) := by ring
    have h2 : -m + 1 = -(m - 1) := by ring
    rw [h1, h2, ih (m + 1), ih (m - 1)]; ring

private lemma p_ssrw_support (n : ℕ) : ∀ m : ℤ, (n : ℤ) < |m| → p_ssrw n m = 0 := by
  induction n with
  | zero =>
    intro m hm; unfold p_ssrw
    have hne : m ≠ 0 := by intro h0; rw [h0, abs_zero] at hm; norm_num at hm
    simp only [hne, ↓reduceIte]
  | succ n ih =>
    intro m hm; unfold p_ssrw
    have h1 : (n : ℤ) < |m - 1| := by
      have := abs_sub_abs_le_abs_sub m 1; rw [abs_one] at this; push_cast at hm; linarith
    have h2 : (n : ℤ) < |m + 1| := by
      have := abs_sub_abs_le_abs_sub m (-1); rw [sub_neg_eq_add, abs_neg, abs_one] at this
      push_cast at hm; linarith
    rw [ih (m - 1) h1, ih (m + 1) h2]; ring

private lemma p_ssrw_parity (n : ℕ) : ∀ m : ℤ, (n : ℤ) % 2 ≠ m % 2 → p_ssrw n m = 0 := by
  induction n with
  | zero =>
    intro m hm; unfold p_ssrw
    have hne : m ≠ 0 := by intro h0; subst h0; simp at hm
    simp only [hne, ↓reduceIte]
  | succ n ih =>
    intro m hm; unfold p_ssrw
    have h1 : (n : ℤ) % 2 ≠ (m - 1) % 2 := by omega
    have h2 : (n : ℤ) % 2 ≠ (m + 1) % 2 := by omega
    rw [ih (m - 1) h1, ih (m + 1) h2]; ring

private lemma p_ssrw_eq_choose (n : ℕ) : ∀ m : ℤ,
    p_ssrw n m =
      if -(n : ℤ) ≤ m ∧ m ≤ (n : ℤ) ∧ ((n : ℤ) + m) % 2 = 0 then
        ((Nat.choose n (((n : ℤ) + m) / 2).toNat : ℝ)) / (2 : ℝ) ^ n
      else 0 := by
  induction n with
  | zero =>
    intro m; unfold p_ssrw
    by_cases hm : m = 0
    · subst hm; simp
    · have hnot : ¬ (-((0 : ℕ) : ℤ) ≤ m ∧ m ≤ ((0 : ℕ) : ℤ) ∧ (((0 : ℕ) : ℤ) + m) % 2 = 0) := by
        simp; omega
      simp only [hm, hnot, ↓reduceIte]
  | succ n ih =>
    intro m
    unfold p_ssrw
    rw [ih (m - 1), ih (m + 1)]
    by_cases hcond : -((n + 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((n + 1 : ℕ) : ℤ) ∧ (((n + 1 : ℕ) : ℤ) + m) % 2 = 0
    · simp only [hcond, and_self, ↓reduceIte]
      have hpar1 : ((n : ℤ) + (m - 1)) % 2 = 0 := by push_cast at hcond; omega
      have hpar2 : ((n : ℤ) + (m + 1)) % 2 = 0 := by push_cast at hcond; omega
      let k : ℕ := ((((n + 1 : ℕ) : ℤ) + m) / 2).toNat
      have hk_z : (k : ℤ) = (((n + 1 : ℕ) : ℤ) + m) / 2 :=
        Int.toNat_of_nonneg (by push_cast at hcond; omega)
      have hk_le : k ≤ n + 1 := by
        have : (k : ℤ) ≤ (n + 1 : ℤ) := by rw [hk_z]; push_cast at hcond; omega
        exact_mod_cast this
      by_cases hk0 : k = 0
      · have hm_eq : m = -((n + 1 : ℕ) : ℤ) := by
          have : (k : ℤ) = 0 := by exact_mod_cast hk0
          rw [hk_z] at this; push_cast at hcond this ⊢; omega
        have hc1 : ¬ (-(n : ℤ) ≤ m - 1 ∧ m - 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m - 1)) % 2 = 0) := by
          rw [hm_eq]; push_cast; omega
        have hc2 : -(n : ℤ) ≤ m + 1 ∧ m + 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m + 1)) % 2 = 0 := by
          rw [hm_eq]; push_cast; omega
        simp only [hc1, hc2, and_self, ↓reduceIte, zero_add]
        have hidx2 : (((n : ℤ) + (m + 1)) / 2).toNat = 0 := by rw [hm_eq]; push_cast; omega
        have hidx0 : ((((n + 1 : ℕ) : ℤ) + m) / 2).toNat = 0 := hk0
        rw [hidx2, hidx0, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]
        ring
      · by_cases hkn : k = n + 1
        · have hm_eq : m = ((n + 1 : ℕ) : ℤ) := by
            have : (k : ℤ) = (n + 1 : ℤ) := by exact_mod_cast hkn
            rw [hk_z] at this; push_cast at hcond this ⊢; omega
          have hc1 : -(n : ℤ) ≤ m - 1 ∧ m - 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m - 1)) % 2 = 0 := by
            rw [hm_eq]; push_cast; omega
          have hc2 : ¬ (-(n : ℤ) ≤ m + 1 ∧ m + 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m + 1)) % 2 = 0) := by
            rw [hm_eq]; push_cast; omega
          simp only [hc1, hc2, and_self, ↓reduceIte, add_zero]
          have hidx1 : (((n : ℤ) + (m - 1)) / 2).toNat = n := by rw [hm_eq]; push_cast; omega
          have hidx0 : ((((n + 1 : ℕ) : ℤ) + m) / 2).toNat = n + 1 := hkn
          rw [hidx1, hidx0, Nat.choose_self, Nat.choose_self, pow_succ]
          ring
        · have hc1 : -(n : ℤ) ≤ m - 1 ∧ m - 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m - 1)) % 2 = 0 := by
            have : 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ (n : ℤ) := by omega
            rw [hk_z] at this; push_cast at hcond this; omega
          have hc2 : -(n : ℤ) ≤ m + 1 ∧ m + 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m + 1)) % 2 = 0 := by
            have : 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ (n : ℤ) := by omega
            rw [hk_z] at this; push_cast at hcond this; omega
          simp only [hc1, hc2, and_self, ↓reduceIte]
          have hidx1 : (((n : ℤ) + (m - 1)) / 2).toNat = k - 1 := by
            have h1 : ((n : ℤ) + (m - 1)) / 2 = (k : ℤ) - 1 := by rw [hk_z]; push_cast; omega
            have : 1 ≤ k := by omega
            rw [h1]; omega
          have hidx2 : (((n : ℤ) + (m + 1)) / 2).toNat = k := by
            have h1 : ((n : ℤ) + (m + 1)) / 2 = (k : ℤ) := by rw [hk_z]; push_cast; omega
            rw [h1, Int.toNat_natCast]
          have hidx0 : ((((n + 1 : ℕ) : ℤ) + m) / 2).toNat = k := rfl
          rw [hidx1, hidx2, hidx0]
          obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [hj]
          change (((Nat.choose n j : ℝ) / (2 : ℝ) ^ n) + ((Nat.choose n (j + 1) : ℝ) / (2 : ℝ) ^ n)) / 2 =
            ((Nat.choose (n + 1) (j + 1) : ℝ) / (2 : ℝ) ^ (n + 1))
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
    · simp only [hcond, ↓reduceIte]
      have hc1 : ¬ (-(n : ℤ) ≤ m - 1 ∧ m - 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m - 1)) % 2 = 0) := by
        push_cast at hcond; omega
      have hc2 : ¬ (-(n : ℤ) ≤ m + 1 ∧ m + 1 ≤ (n : ℤ) ∧ ((n : ℤ) + (m + 1)) % 2 = 0) := by
        push_cast at hcond; omega
      simp only [hc1, hc2, ↓reduceIte]; ring

private lemma p_ssrw_central_step (m : ℕ) :
    p_ssrw (2 * (m + 1)) 0 = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * p_ssrw (2 * m) 0 := by
  rw [p_ssrw_eq_choose, p_ssrw_eq_choose]
  have h1 : -((2 * (m + 1) : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ∧
      (((2 * (m + 1) : ℕ) : ℤ) + 0) % 2 = 0 := by push_cast; omega
  have h2 : -((2 * m : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * m : ℕ) : ℤ) ∧
      (((2 * m : ℕ) : ℤ) + 0) % 2 = 0 := by push_cast; omega
  simp only [h1, h2, and_self, ↓reduceIte]
  have hi1 : ((((2 * (m + 1) : ℕ) : ℤ) + 0) / 2).toNat = m + 1 := by push_cast; omega
  have hi2 : ((((2 * m : ℕ) : ℤ) + 0) / 2).toNat = m := by push_cast; omega
  rw [hi1, hi2]
  have hch_nat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have h1' : (m + 1) * Nat.choose (2 * m + 2) (m + 1) = (2 * m + 2) * Nat.choose (2 * m + 1) m := by
      have := Nat.add_one_mul_choose_eq (2 * m + 1) m
      linarith
    have h2' : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      have := Nat.add_one_mul_choose_eq (2 * m) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      rw [hsym] at this; linarith
    have h3' : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h3']
    have hmul := congrArg (fun x => 2 * x) h2'
    nlinarith
  have hch : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hch_nat
  have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; ring
  rw [hpow]
  have hm_ne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  field_simp [hm_ne, h2m_ne]
  linarith

private lemma p_ssrw_central_sandwich (m : ℕ) :
    1 / (4 * (m : ℝ) + 1) ≤ (p_ssrw (2 * m) 0) ^ 2 ∧
    (p_ssrw (2 * m) 0) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp [p_ssrw]
  | succ m ih =>
    rw [p_ssrw_central_step, mul_pow]
    have hsq_nn : 0 ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 := by positivity
    constructor
    · calc 1 / (4 * ((m + 1 : ℕ) : ℝ) + 1)
          ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (4 * (m : ℝ) + 1)) := by
            push_cast
            rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (p_ssrw (2 * m) 0) ^ 2 :=
            mul_le_mul_of_nonneg_left ih.1 hsq_nn
    · calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (p_ssrw (2 * m) 0) ^ 2
          ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih.2 hsq_nn
        _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith

private lemma p_ssrw_central_sqrt_bounds (m : ℕ) :
    1 / Real.sqrt (4 * (m : ℝ) + 1) ≤ p_ssrw (2 * m) 0 ∧
    p_ssrw (2 * m) 0 ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hnn := p_ssrw_nonneg (2 * m) 0
  obtain ⟨hlo, hhi⟩ := p_ssrw_central_sandwich m
  constructor
  · have h := Real.sqrt_le_sqrt hlo
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hnn] at h
  · have h := Real.sqrt_le_sqrt hhi
    rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hnn] at h

private lemma p_ssrw_le_central (m : ℕ) (x : ℤ) :
    p_ssrw (2 * m) x ≤ p_ssrw (2 * m) 0 := by
  rw [p_ssrw_eq_choose, p_ssrw_eq_choose]
  have h0 : -((2 * m : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * m : ℕ) : ℤ) ∧ (((2 * m : ℕ) : ℤ) + 0) % 2 = 0 := by
    push_cast; omega
  simp only [h0, and_self, ↓reduceIte]
  have hi0 : ((((2 * m : ℕ) : ℤ) + 0) / 2).toNat = m := by push_cast; omega
  rw [hi0]
  split_ifs with hx
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by simpa [Nat.mul_div_right m (by omega : 0 < 2)] using
      Nat.choose_le_middle ((((2 * m : ℕ) : ℤ) + x) / 2).toNat (2 * m))
  · positivity

/-- Killed 1D SSRW starting at `d = 1` at step `k = 1`, absorbed at `0`. -/
private noncomputable def q_kill : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, d => if d = 1 then 1 else 0
  | _ + 2, 0 => 0
  | k + 2, d + 1 => (q_kill (k + 1) d + q_kill (k + 1) (d + 2)) / 2

private lemma q_kill_nonneg (k : ℕ) : ∀ d : ℕ, 0 ≤ q_kill k d := by
  induction k with
  | zero => intro d; simp [q_kill]
  | succ k ih =>
    cases k with
    | zero => intro d; unfold q_kill; split_ifs <;> norm_num
    | succ k =>
      intro d; cases d with
      | zero => simp [q_kill]
      | succ d => unfold q_kill; linarith [ih d, ih (d + 2)]

private lemma q_kill_zero (k : ℕ) : q_kill k 0 = 0 := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> simp [q_kill]

private lemma q_kill_support (k : ℕ) : ∀ d : ℕ, k < d → q_kill k d = 0 := by
  induction k with
  | zero => intro d _; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro d hd; unfold q_kill
      have hne : d ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
    | succ k =>
      intro d hd; cases d with
      | zero => omega
      | succ d =>
        unfold q_kill
        rw [ih d (by omega), ih (d + 2) (by omega)]; ring

private lemma q_kill_parity (k : ℕ) : ∀ d : ℕ, k % 2 ≠ d % 2 → q_kill k d = 0 := by
  induction k with
  | zero => intro d _; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro d hd; unfold q_kill
      have hne : d ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
    | succ k =>
      intro d hd; cases d with
      | zero => simp [q_kill]
      | succ d =>
        unfold q_kill
        rw [ih d (by omega), ih (d + 2) (by omega)]; ring

/-- Exact Reflection Principle: `q_kill (k + 1) d = p_ssrw k (d - 1) - p_ssrw k (d + 1)` for `d ≥ 1`. -/
private lemma q_kill_reflection (k : ℕ) : ∀ d : ℕ, 1 ≤ d →
    q_kill (k + 1) d = p_ssrw k ((d : ℤ) - 1) - p_ssrw k ((d : ℤ) + 1) := by
  induction k with
  | zero =>
    intro d hd; unfold q_kill p_ssrw
    have hne : (d : ℤ) + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, sub_zero]
    by_cases h1 : d = 1
    · subst h1; simp
    · have h1' : (d : ℤ) - 1 ≠ 0 := by omega
      simp only [h1, h1', ↓reduceIte]
  | succ k ih =>
    intro d hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    unfold q_kill
    have hright := ih (d' + 2) (by omega)
    have hleft : q_kill (k + 1) d' = p_ssrw k ((d' : ℤ) - 1) - p_ssrw k ((d' : ℤ) + 1) := by
      cases d' with
      | zero =>
        rw [q_kill_zero, Nat.cast_zero, zero_sub, zero_add, p_ssrw_symm, sub_self]
      | succ d'' => exact ih (d'' + 1) (by omega)
    rw [hleft, hright]
    have hp1 : p_ssrw (k + 1) (((d' + 1 : ℕ) : ℤ) - 1) =
        (p_ssrw k ((d' : ℤ) - 1) + p_ssrw k ((d' : ℤ) + 1)) / 2 := by
      change (p_ssrw k (((d' + 1 : ℕ) : ℤ) - 1 - 1) + p_ssrw k (((d' + 1 : ℕ) : ℤ) - 1 + 1)) / 2 = _
      push_cast
      have h1 : (d' : ℤ) + 1 - 1 - 1 = (d' : ℤ) - 1 := by ring
      have h2 : (d' : ℤ) + 1 - 1 + 1 = (d' : ℤ) + 1 := by ring
      rw [h1, h2]
    have hp2 : p_ssrw (k + 1) (((d' + 1 : ℕ) : ℤ) + 1) =
        (p_ssrw k ((d' : ℤ) + 1) + p_ssrw k ((d' : ℤ) + 3)) / 2 := by
      change (p_ssrw k (((d' + 1 : ℕ) : ℤ) + 1 - 1) + p_ssrw k (((d' + 1 : ℕ) : ℤ) + 1 + 1)) / 2 = _
      push_cast
      have h1 : (d' : ℤ) + 1 + 1 - 1 = (d' : ℤ) + 1 := by ring
      have h2 : (d' : ℤ) + 1 + 1 + 1 = (d' : ℤ) + 3 := by ring
      rw [h1, h2]
    have ha5 : (((d' + 2 : ℕ) : ℤ) - 1) = (d' : ℤ) + 1 := by push_cast; ring
    have ha6 : (((d' + 2 : ℕ) : ℤ) + 1) = (d' : ℤ) + 3 := by push_cast; ring
    rw [hp1, hp2, ha5, ha6]
    ring

/-- 6-line Telescoping Killed 1D SSRW Green's Function: `∑_{k=1}^H q_kill k d ≤ 2`! -/
private lemma q_kill_green_le_two (H d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Icc 1 H, q_kill k d ≤ 2 := by
  let h : ℕ → ℝ := fun x => (2 * min x d : ℝ)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (∑ x ∈ Finset.Icc 1 (k + 1), q_kill (k + 1) x * h x) + q_kill k d =
      ∑ x ∈ Finset.Icc 1 k, q_kill k x * h x := by
    intro k hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    -- Rewrite LHS sum using q_kill (k'+2) (x'+1) = (q_kill (k'+1) x' + q_kill (k'+1) (x'+2)) / 2
    have hsplit : ∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 2) x * h x =
        ∑ x ∈ Finset.Icc 1 (k' + 1), q_kill (k' + 1) x * ((h (x - 1) + h (x + 1)) / 2) := by
      have h1 : ∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 2) x * h x =
          (∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 1) (x - 1) * (h x / 2)) +
          (∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 1) (x + 1) * (h x / 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
        change ((q_kill (k' + 1) x' + q_kill (k' + 1) (x' + 2)) / 2) * h (x' + 1) =
          q_kill (k' + 1) (x'.succ - 1) * (h (x' + 1) / 2) + q_kill (k' + 1) (x'.succ + 1) * (h (x' + 1) / 2)
        simp only [Nat.succ_sub_one]; ring
      have hs1 : ∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 1) (x - 1) * (h x / 2) =
          ∑ y ∈ Finset.Icc 1 (k' + 1), q_kill (k' + 1) y * (h (y + 1) / 2) := by
        have hbot : Finset.Icc 1 (k' + 2) = insert 1 (Finset.Icc 2 (k' + 2)) := by
          ext z; simp; omega
        rw [hbot, Finset.sum_insert (by simp), Nat.sub_self, q_kill_zero, zero_mul, zero_add]
        refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨y + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; rw [Finset.mem_Icc] at hx; rw [Nat.sub_add_cancel (by omega)]
      have hs2 : ∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 1) (x + 1) * (h x / 2) =
          ∑ y ∈ Finset.Icc 1 (k' + 1), q_kill (k' + 1) y * (h (y - 1) / 2) := by
        have hzero_top : ∀ x ∈ Finset.Icc 1 (k' + 2), k' < x → q_kill (k' + 1) (x + 1) * (h x / 2) = 0 := by
          intro x _ hx; rw [q_kill_support (k' + 1) (x + 1) (by omega), zero_mul]
        have hcut : ∑ x ∈ Finset.Icc 1 (k' + 2), q_kill (k' + 1) (x + 1) * (h x / 2) =
            ∑ x ∈ Finset.Icc 1 k', q_kill (k' + 1) (x + 1) * (h x / 2) := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun x hx hxnot => ?_
          rw [Finset.mem_Icc] at hx hxnot
          exact hzero_top x (Finset.mem_Icc.mpr hx) (by omega)
        have hbot : Finset.Icc 1 (k' + 1) = insert 1 (Finset.Icc 2 (k' + 1)) := by
          ext z; simp; omega
        rw [hcut, hbot, Finset.sum_insert (by simp)]
        have hh0 : h (1 - 1) = 0 := by dsimp only [h]; simp
        rw [hh0, zero_div, mul_zero, zero_add]
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ heq; omega
        · intro y hy; rw [Finset.mem_Icc] at hy
          exact ⟨y - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x _; simp only [Nat.add_sub_cancel]
      rw [h1, hs1, hs2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit]
    have hlap : ∀ x : ℕ, 1 ≤ x → (h (x - 1) + h (x + 1)) / 2 = h x - if x = d then 1 else 0 := by
      intro x hx
      dsimp only [h]
      by_cases hlt : x < d
      · have hne : x ≠ d := by omega
        simp only [hne, ↓reduceIte, sub_zero]
        have h1 : min (x - 1) d = x - 1 := Nat.min_eq_left (by omega)
        have h2 : min (x + 1) d = x + 1 := Nat.min_eq_left (by omega)
        have h3 : min x d = x := Nat.min_eq_left (by omega)
        rw [h1, h2, h3, Nat.cast_sub hx, Nat.cast_add, Nat.cast_one]; ring
      · by_cases heq : x = d
        · subst heq; simp only [↓reduceIte]
          have h1 : min (x - 1) x = x - 1 := Nat.min_eq_left (by omega)
          have h2 : min (x + 1) x = x := Nat.min_eq_right (by omega)
          rw [h1, h2, min_self, Nat.cast_sub hx, Nat.cast_one]; ring
        · have hgt : d < x := by omega
          simp only [heq, ↓reduceIte, sub_zero]
          have h1 : min (x - 1) d = d := Nat.min_eq_right (by omega)
          have h2 : min (x + 1) d = d := Nat.min_eq_right (by omega)
          have h3 : min x d = d := Nat.min_eq_right (by omega)
          rw [h1, h2, h3]; ring
    have hrew : ∑ x ∈ Finset.Icc 1 (k' + 1), q_kill (k' + 1) x * ((h (x - 1) + h (x + 1)) / 2) =
        (∑ x ∈ Finset.Icc 1 (k' + 1), q_kill (k' + 1) x * h x) -
        ∑ x ∈ Finset.Icc 1 (k' + 1), if x = d then q_kill (k' + 1) x else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hlap x (Finset.mem_Icc.mp hx).1]; split_ifs <;> ring
    rw [hrew]
    have hsing : ∑ x ∈ Finset.Icc 1 (k' + 1), (if x = d then q_kill (k' + 1) x else 0) = q_kill (k' + 1) d := by
      rw [Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [Finset.mem_Icc] at hm
        exact (q_kill_support (k' + 1) d (by omega)).symm
    rw [hsing]; ring
  have htele : ∀ H : ℕ, (∑ k ∈ Finset.Icc 1 H, q_kill k d) +
      ∑ x ∈ Finset.Icc 1 (H + 1), q_kill (H + 1) x * h x = h 1 := by
    intro H
    induction H with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, zero_add,
        Finset.Icc_self, Finset.sum_singleton, q_kill, ↓reduceIte, one_mul]
    | succ H ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ H + 1)]
      have hs := hstep (H + 1) (by omega)
      linarith
  have hnn : 0 ≤ ∑ x ∈ Finset.Icc 1 (H + 1), q_kill (H + 1) x * h x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (q_kill_nonneg _ _) (by dsimp only [h]; positivity)
  have hh1 : h 1 = 2 := by dsimp only [h]; rw [Nat.min_eq_left hd]; norm_num
  linarith [htele H]

/-- Exact survival sum of `q_kill k d` over `1 ≤ d ≤ k`. -/
private lemma q_kill_sum_eq (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Icc 1 k, q_kill k d = p_ssrw (k - 1) 0 + p_ssrw (k - 1) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hrew : ∑ d ∈ Finset.Icc 1 (m + 1), q_kill (m + 1) d =
      (∑ d ∈ Finset.Icc 1 (m + 1), p_ssrw m ((d : ℤ) - 1)) -
      (∑ d ∈ Finset.Icc 1 (m + 1), p_ssrw m ((d : ℤ) + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d hd => q_kill_reflection m d (Finset.mem_Icc.mp hd).1
  rw [hrew]
  have hshift1 : ∑ d ∈ Finset.Icc 1 (m + 1), p_ssrw m ((d : ℤ) - 1) =
      ∑ j ∈ Finset.range (m + 1), p_ssrw m (j : ℤ) := by
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
    · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_Icc] at hd₁ hd₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d hd; rw [Finset.mem_Icc] at hd; rw [Nat.cast_sub hd.1, Nat.cast_one]
  have hshift2 : ∑ d ∈ Finset.Icc 1 (m + 1), p_ssrw m ((d : ℤ) + 1) =
      ∑ j ∈ Finset.Icc 2 (m + 2), p_ssrw m (j : ℤ) := by
    refine Finset.sum_bij (fun d _ => d + 1) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Icc] at hd ⊢; omega
    · intro d₁ _ d₂ _ heq; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro d _; push_cast; rfl
  rw [hshift1, hshift2]
  have htop1 : p_ssrw m ((m + 1 : ℕ) : ℤ) = 0 :=
    p_ssrw_support m _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)
  have htop2 : p_ssrw m ((m + 2 : ℕ) : ℤ) = 0 :=
    p_ssrw_support m _ (by rw [abs_of_nonneg (by positivity)]; push_cast; omega)
  cases m with
  | zero =>
    simp [p_ssrw]
  | succ m =>
    have hsplit_a : ∑ j ∈ Finset.range (m + 2), p_ssrw (m + 1) (j : ℤ) =
        p_ssrw (m + 1) 0 + p_ssrw (m + 1) 1 + ∑ j ∈ Finset.Icc 2 (m + 1), p_ssrw (m + 1) (j : ℤ) := by
      have h1 : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
        ext x; simp; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      push_cast; ring
    have hsplit_b : ∑ j ∈ Finset.Icc 2 (m + 3), p_ssrw (m + 1) (j : ℤ) =
        (∑ j ∈ Finset.Icc 2 (m + 1), p_ssrw (m + 1) (j : ℤ)) +
        p_ssrw (m + 1) ((m + 2 : ℕ) : ℤ) + p_ssrw (m + 1) ((m + 3 : ℕ) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 3),
        Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2)]
    rw [hsplit_a, hsplit_b, htop1, htop2]; ring

private lemma q_kill_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Icc 1 k, q_kill k d ≤ 2 / Real.sqrt (k : ℝ) := by
  rw [q_kill_sum_eq k hk]
  rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk_eq : k = 2 * m + 1 := by omega
    rw [hm, show m + m = 2 * m by ring]
    have hp1 : p_ssrw (2 * m) 1 = 0 := p_ssrw_parity (2 * m) 1 (by push_cast; omega)
    rw [hp1, add_zero]
    calc p_ssrw (2 * m) 0 ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := (p_ssrw_central_sqrt_bounds m).2
      _ = 1 / Real.sqrt (k : ℝ) := by rw [hk_eq]; push_cast; ring_nf
      _ ≤ 2 / Real.sqrt (k : ℝ) := by refine div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · have hk_eq : k = 2 * m + 2 := by omega
    rw [hm]
    have hp0 : p_ssrw (2 * m + 1) 0 = 0 := p_ssrw_parity (2 * m + 1) 0 (by push_cast; omega)
    rw [hp0, zero_add]
    unfold p_ssrw
    have hle : (p_ssrw (2 * m) (1 - 1) + p_ssrw (2 * m) (1 + 1)) / 2 ≤ p_ssrw (2 * m) 0 := by
      have h1 : (1 - 1 : ℤ) = 0 := by norm_num
      rw [h1]; linarith [p_ssrw_le_central m 2]
    calc (p_ssrw (2 * m) (1 - 1) + p_ssrw (2 * m) (1 + 1)) / 2
        ≤ p_ssrw (2 * m) 0 := hle
      _ ≤ 1 / Real.sqrt (2 * (m : ℝ) + 1) := (p_ssrw_central_sqrt_bounds m).2
      _ ≤ 2 / Real.sqrt (k : ℝ) := by
          rw [hk_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hsq : ((2 * m + 2 : ℕ) : ℝ) ≤ 4 * (2 * (m : ℝ) + 1) := by push_cast; linarith
          calc Real.sqrt ((2 * m + 2 : ℕ) : ℝ)
              ≤ Real.sqrt (4 * (2 * (m : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
            _ = 2 * Real.sqrt (2 * (m : ℝ) + 1) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Non-lazy 1D SSRW survival probability `survFrom m d = ℙ_d(stay > 0 for m steps)`. -/
private noncomputable def survFrom : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 0 else 1
  | _ + 1, 0 => 0
  | m + 1, d + 1 => (survFrom m d + survFrom m (d + 2)) / 2

private lemma survFrom_mono_m (m : ℕ) : ∀ d : ℕ, survFrom (m + 1) d ≤ survFrom m d := by
  induction m with
  | zero =>
    intro d; cases d with
    | zero => simp [survFrom]
    | succ d =>
      have hne : d + 1 ≠ 0 := by omega
      change (survFrom 0 d + survFrom 0 (d + 2)) / 2 ≤ if d + 1 = 0 then 0 else 1
      simp only [hne, ↓reduceIte]
      have h1 : survFrom 0 d ≤ 1 := by unfold survFrom; split_ifs <;> norm_num
      have h2 : survFrom 0 (d + 2) ≤ 1 := by unfold survFrom; split_ifs <;> norm_num
      linarith
  | succ m ih =>
    intro d; cases d with
    | zero => simp [survFrom]
    | succ d => unfold survFrom; linarith [ih d, ih (d + 2)]

private lemma survFrom_eq_p_ssrw (m : ℕ) : ∀ d : ℕ,
    survFrom m d = ∑ j ∈ Finset.Ico (1 - (d : ℤ)) ((d : ℤ) + 1), p_ssrw m j := by
  induction m with
  | zero =>
    intro d; cases d with
    | zero => simp [survFrom]
    | succ d =>
      unfold survFrom
      have hne : d + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hmem : (0 : ℤ) ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1) := by
        rw [Finset.mem_Ico]; push_cast; omega
      rw [Finset.sum_eq_single 0]
      · simp [p_ssrw]
      · intro j _ hj; unfold p_ssrw; simp only [hj, ↓reduceIte]
      · intro hnot; exact False.elim (hnot hmem)
  | succ m ih =>
    intro d; cases d with
    | zero => simp [survFrom]
    | succ d =>
      unfold survFrom
      rw [ih d, ih (d + 2)]
      have hexp : ∑ j ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1), p_ssrw (m + 1) j =
          ((∑ j ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1), p_ssrw m (j - 1)) +
           (∑ j ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1), p_ssrw m (j + 1))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        rfl
      rw [hexp]
      have hs1 : ∑ j ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1), p_ssrw m (j - 1) =
          ∑ i ∈ Finset.Ico (-(d : ℤ) - 1) ((d : ℤ) + 1), p_ssrw m i := by
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; push_cast at hj; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi; rw [Finset.mem_Ico] at hi
          exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by push_cast; omega, by push_cast; omega⟩, by omega⟩
      have hs2 : ∑ j ∈ Finset.Ico (1 - ((d + 1 : ℕ) : ℤ)) (((d + 1 : ℕ) : ℤ) + 1), p_ssrw m (j + 1) =
          ∑ i ∈ Finset.Ico (1 - (d : ℤ)) ((d : ℤ) + 3), p_ssrw m i := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; push_cast at hj; omega
        · intro j₁ _ j₂ _ heq; omega
        · intro i hi; rw [Finset.mem_Ico] at hi
          exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by push_cast; omega, by push_cast; omega⟩, by omega⟩
      rw [hs1, hs2]
      have hIco_split : ∀ (a b c : ℤ), a ≤ b → b ≤ c →
          ∑ i ∈ Finset.Ico a c, p_ssrw m i =
          (∑ i ∈ Finset.Ico a b, p_ssrw m i) + (∑ i ∈ Finset.Ico b c, p_ssrw m i) := by
        intro a b c hab hbc
        have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        rw [hunion, Finset.sum_union (by
          rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Ico] at hi1 hi2; omega)]
      have hcut1 := hIco_split (-(d : ℤ) - 1) (1 - (d : ℤ)) ((d : ℤ) + 1) (by omega) (by omega)
      have hcut2 := hIco_split (1 - (d : ℤ)) ((d : ℤ) + 1) ((d : ℤ) + 3) (by omega) (by omega)
      have hcut3 : ∑ i ∈ Finset.Ico (1 - ((d + 2 : ℕ) : ℤ)) (((d + 2 : ℕ) : ℤ) + 1), p_ssrw m i =
          (∑ i ∈ Finset.Ico (-(d : ℤ) - 1) (1 - (d : ℤ)), p_ssrw m i) +
          (∑ i ∈ Finset.Ico (1 - (d : ℤ)) ((d : ℤ) + 1), p_ssrw m i) +
          (∑ i ∈ Finset.Ico ((d : ℤ) + 1) ((d : ℤ) + 3), p_ssrw m i) := by
        have ha : (1 - ((d + 2 : ℕ) : ℤ)) = -(d : ℤ) - 1 := by push_cast; ring
        have hb : (((d + 2 : ℕ) : ℤ) + 1) = (d : ℤ) + 3 := by push_cast; ring
        rw [ha, hb, hIco_split (-(d : ℤ) - 1) ((d : ℤ) + 1) ((d : ℤ) + 3) (by omega) (by omega), hcut1]
      rw [hcut1, hcut2, hcut3]; ring

private lemma survFrom_one_ge (m : ℕ) :
    1 / Real.sqrt (2 * ((m + 1 : ℕ) + 1 : ℝ)) ≤ survFrom m 1 := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : m = 2 * r := by omega
    rw [hm, survFrom_eq_p_ssrw]
    have hIco : Finset.Ico (1 - ((1 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) + 1) = {0, 1} := by decide
    rw [hIco, Finset.sum_pair (by norm_num)]
    have hp1 : 0 ≤ p_ssrw (2 * r) 1 := p_ssrw_nonneg _ _
    calc 1 / Real.sqrt (2 * ((2 * r + 1 : ℕ) + 1 : ℝ))
        ≤ 1 / Real.sqrt (4 * (r : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          apply Real.sqrt_le_sqrt; push_cast; linarith
      _ ≤ p_ssrw (2 * r) 0 := (p_ssrw_central_sqrt_bounds r).1
      _ ≤ p_ssrw (2 * r) 0 + p_ssrw (2 * r) 1 := by linarith
  · have hm : m = 2 * r + 1 := by omega
    have hmono := survFrom_mono_m (2 * r + 1) 1
    have hnext : survFrom (2 * r + 2) 1 = p_ssrw (2 * (r + 1)) 0 + p_ssrw (2 * (r + 1)) 1 := by
      rw [survFrom_eq_p_ssrw]
      have hIco : Finset.Ico (1 - ((1 : ℕ) : ℤ)) (((1 : ℕ) : ℤ) + 1) = {0, 1} := by decide
      rw [hIco, Finset.sum_pair (by norm_num), show 2 * (r + 1) = 2 * r + 2 by ring]
    have hp1 : 0 ≤ p_ssrw (2 * (r + 1)) 1 := p_ssrw_nonneg _ _
    calc 1 / Real.sqrt (2 * ((m + 1 : ℕ) + 1 : ℝ))
        ≤ 1 / Real.sqrt (4 * ((r + 1 : ℕ) : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          apply Real.sqrt_le_sqrt; rw [hm]; push_cast; linarith
      _ ≤ p_ssrw (2 * (r + 1)) 0 := (p_ssrw_central_sqrt_bounds (r + 1)).1
      _ ≤ survFrom (2 * r + 2) 1 := by rw [hnext]; linarith
      _ ≤ survFrom m 1 := by rw [hm]; exact hmono

/-- Exact LTE `2`-adic valuation `e_lte d = v₂(3^d - 1)`. -/
private def e_lte (d : ℕ) : ℕ := (3 ^ d - 1).factorization 2

private lemma e_lte_odd {d : ℕ} (hd : d % 2 = 1) : e_lte d = 1 := by
  unfold e_lte
  have hpos : 3 ^ d - 1 ≠ 0 := by
    have : 1 ≤ d := by omega
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) this
    omega
  have hmod4 : (3 ^ d) % 4 = 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    rw [pow_succ, pow_mul, show 3 ^ 2 = 9 by norm_num]
    have h9 : ∀ n : ℕ, (9 ^ n) % 4 = 1 := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [Nat.mul_mod, h9 k]
  have h2dvd : 2 ^ 1 ∣ 3 ^ d - 1 := by omega
  have h4ndvd : ¬ (2 ^ 2 ∣ 3 ^ d - 1) := by omega
  have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h2dvd
  have hlt : ¬ (2 ≤ (3 ^ d - 1).factorization 2) := fun h =>
    h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mpr h)
  omega

private lemma e_lte_even {j : ℕ} (hj : 1 ≤ j) : e_lte (2 * j) = 3 + j.factorization 2 := by
  unfold e_lte
  -- Write j = 2^r * u with u odd, and induct on r!
  have haux : ∀ (r u : ℕ), u % 2 = 1 → (3 ^ (2 ^ (r + 1) * u) - 1).factorization 2 = 3 + r := by
    intro r
    induction r with
    | zero =>
      intro u hu
      have hpos : 3 ^ (2 * u) - 1 ≠ 0 := by
        have : 1 ≤ 2 * u := by omega
        have : 3 ^ 1 ≤ 3 ^ (2 * u) := Nat.pow_le_pow_right (by omega) this
        omega
      have hmod16 : (3 ^ (2 * u)) % 16 = 9 := by
        obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
        rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, pow_add, pow_mul, show 3 ^ 4 = 81 by norm_num]
        have h81 : ∀ n : ℕ, (81 ^ n) % 16 = 1 := fun n => by
          induction n with
          | zero => norm_num
          | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
        rw [Nat.mul_mod, h81 k]; norm_num
      have h8dvd : 2 ^ 3 ∣ 3 ^ (2 * u) - 1 := by omega
      have h16ndvd : ¬ (2 ^ 4 ∣ 3 ^ (2 * u) - 1) := by omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h8dvd
      have hlt : ¬ (4 ≤ (3 ^ (2 * u) - 1).factorization 2) := fun h =>
        h16ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mpr h)
      simpa using (show (3 ^ (2 * u) - 1).factorization 2 = 3 by omega)
    | succ r ih =>
      intro u hu
      let A := 3 ^ (2 ^ (r + 1) * u)
      have hA_ge : 2 ≤ A := by
        dsimp only [A]
        have : 1 ≤ 2 ^ (r + 1) * u := Nat.mul_pos (pow_pos (by omega) _) (by omega)
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (2 ^ (r + 1) * u) := Nat.pow_le_pow_right (by omega) this
      have hprod : 3 ^ (2 ^ (r + 2) * u) - 1 = (A - 1) * (A + 1) := by
        have hsqA : 3 ^ (2 ^ (r + 2) * u) = A ^ 2 := by
          dsimp only [A]
          rw [← pow_mul]
          congr 1; rw [pow_succ]; ring
        rw [hsqA]
        zify [show 1 ≤ A ^ 2 by nlinarith, show 1 ≤ A by omega]
        ring
      have hAp1_v2 : (A + 1).factorization 2 = 1 := by
        have hA_mod4 : A % 4 = 1 := by
          dsimp only [A]
          have hev : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by rw [pow_succ]; ring
          rw [hev, pow_mul, show 3 ^ 2 = 9 by norm_num]
          have h9 : ∀ n : ℕ, (9 ^ n) % 4 = 1 := fun n => by
            induction n with
            | zero => norm_num
            | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
          exact h9 (2 ^ r * u)
        have hpos : A + 1 ≠ 0 := by omega
        have h2 : 2 ^ 1 ∣ A + 1 := by omega
        have h4 : ¬ (2 ^ 2 ∣ A + 1) := by omega
        have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h2
        have hlt : ¬ (2 ≤ (A + 1).factorization 2) := fun h =>
          h4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mpr h)
        omega
      rw [hprod, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, ih u hu, hAp1_v2]
      omega
  have hj_ne : j ≠ 0 := by omega
  let r := j.factorization 2
  have hdvd : 2 ^ r ∣ j := Nat.ordProj_dvd j 2
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : u % 2 = 1 := by
    by_contra hnot
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨u', rfl⟩ := h2u
    have h2r1 : 2 ^ (r + 1) ∣ j := ⟨u', by rw [hu, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj_ne).mp h2r1
    omega
  have h2j : 2 * j = 2 ^ (r + 1) * u := by rw [hu, pow_succ']; ring
  rw [h2j]
  exact haux r u hu_odd

private lemma e_lte_le {d : ℕ} (hd : 1 ≤ d) : e_lte d ≤ d + 2 := by
  rcases Nat.even_or_odd d with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hd2 : d = 2 * j := by omega
    rw [hd2, e_lte_even (by omega)]
    have hle : j.factorization 2 < j := by
      have hjne : j ≠ 0 := by omega
      have hpow : 2 ^ (j.factorization 2) ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
      have hlt := Nat.lt_two_pow_self (n := j.factorization 2)
      omega
    omega
  · rw [e_lte_odd (by omega)]; omega

private lemma e_lte_even_le_div_sum {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    (e_lte (2 * j) : ℝ) ≤ 3 + ∑ r ∈ Finset.Icc 1 (Nat.log 2 m + 1), if 2 ^ r ∣ j then (1 : ℝ) else 0 := by
  rw [e_lte_even hj, Nat.cast_add, Nat.cast_ofNat]
  refine add_le_add le_rfl ?_
  have hj_ne : j ≠ 0 := by omega
  have hlog : j.factorization 2 ≤ Nat.log 2 m + 1 := by
    have hpow : 2 ^ (j.factorization 2) ≤ m :=
      (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)).trans hjm
    have := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    omega
  have hsub : Finset.Icc 1 (j.factorization 2) ⊆ Finset.Icc 1 (Nat.log 2 m + 1) :=
    Finset.Icc_subset_Icc_right hlog
  calc (j.factorization 2 : ℝ)
      = ∑ _ ∈ Finset.Icc 1 (j.factorization 2), (1 : ℝ) := by simp
    _ = ∑ r ∈ Finset.Icc 1 (j.factorization 2), if 2 ^ r ∣ j then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_le := (Finset.mem_Icc.mp hr).2
        have hd : 2 ^ r ∣ j := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hj_ne).mpr hr_le
        simp only [hd, ↓reduceIte]
    _ ≤ ∑ r ∈ Finset.Icc 1 (Nat.log 2 m + 1), if 2 ^ r ∣ j then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num

/-- Elementary unimodal divisibility lemma: if `a ≥ 0` on `1..n` is bounded by `M ≥ 0`,
increasing on `1..peak`, and decreasing on `peak..n` (`peak ≤ n`), then for every `q ≥ 1`,
`∑_{j ≤ n, q ∣ j} a j ≤ (∑_{j=1}^n a j) / q + 2 * M`. -/
private lemma unimodal_div_sum_le {n peak q : ℕ} (hq : 1 ≤ q) (hpeak : peak ≤ n)
    {a : ℕ → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hnn : ∀ j, 0 ≤ a j) (hM : ∀ j ∈ Finset.Icc 1 n, a j ≤ M)
    (hinc : ∀ i j, 1 ≤ i → i ≤ j → j ≤ peak → a i ≤ a j)
    (hdec : ∀ i j, peak ≤ i → i ≤ j → j ≤ n → a j ≤ a i) :
    ∑ j ∈ (Finset.Icc 1 n).filter (fun j => q ∣ j), a j ≤
      (∑ j ∈ Finset.Icc 1 n, a j) / (q : ℝ) + 2 * M := by
  let S := (Finset.Icc 1 n).filter (fun j => q ∣ j)
  let Slo := S.filter (fun j => j + q ≤ peak)
  let Shi := S.filter (fun j => peak + q ≤ j)
  let Smid := S.filter (fun j => ¬ (j + q ≤ peak) ∧ ¬ (peak + q ≤ j))
  have hsum_union : ∀ A B : Finset ℕ, ∑ x ∈ A ∪ B, a x ≤ (∑ x ∈ A, a x) + (∑ x ∈ B, a x) := by
    intro A B
    have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := a)
    have hinter : 0 ≤ ∑ x ∈ A ∩ B, a x := Finset.sum_nonneg fun _ _ => hnn _
    linarith
  have hS_split : ∑ j ∈ S, a j ≤ (∑ j ∈ Slo, a j) + (∑ j ∈ Shi, a j) + (∑ j ∈ Smid, a j) := by
    have hsub : S ⊆ (Slo ∪ Shi) ∪ Smid := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h1 : j + q ≤ peak
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hj, h1⟩))
      · by_cases h2 : peak + q ≤ j
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hj, h2⟩))
        · exact Or.inr (Finset.mem_filter.mpr ⟨hj, h1, h2⟩)
    calc ∑ j ∈ S, a j ≤ ∑ j ∈ (Slo ∪ Shi) ∪ Smid, a j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _
      _ ≤ (∑ j ∈ Slo ∪ Shi, a j) + (∑ j ∈ Smid, a j) := hsum_union _ _
      _ ≤ (∑ j ∈ Slo, a j) + (∑ j ∈ Shi, a j) + (∑ j ∈ Smid, a j) :=
          add_le_add (hsum_union _ _) le_rfl
  have hlo : (q : ℝ) * ∑ j ∈ Slo, a j ≤ ∑ u ∈ Finset.Icc 1 peak, a u := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Slo, (q : ℝ) * a j
        ≤ ∑ j ∈ Slo, ∑ u ∈ Finset.Ico j (j + q), a u := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjS := (Finset.mem_filter.mp hj).1
          have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hjS).1
          have hjlt := (Finset.mem_filter.mp hj).2
          calc (q : ℝ) * a j = ∑ _ ∈ Finset.Ico j (j + q), a j := by
                rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
            _ ≤ ∑ u ∈ Finset.Ico j (j + q), a u :=
                Finset.sum_le_sum fun u hu => hinc j u hjIcc.1 (Finset.mem_Ico.mp hu).1 (by have := (Finset.mem_Ico.mp hu).2; omega)
      _ = ∑ u ∈ Slo.biUnion (fun j => Finset.Ico j (j + q)), a u := by
          symm
          refine Finset.sum_biUnion fun j₁ hj₁ j₂ hj₂ hne => ?_
          change Disjoint (Finset.Ico j₁ (j₁ + q)) (Finset.Ico j₂ (j₂ + q))
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rw [Finset.mem_Ico] at hu₁ hu₂
          obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
          obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
          have : t₁ ≠ t₂ := fun h => hne (by rw [ht₁, ht₂, h])
          rcases lt_or_gt_of_ne this with hlt | hgt <;> nlinarith
      _ ≤ ∑ u ∈ Finset.Icc 1 peak, a u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hnn _
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨j, hj, huj⟩
          have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
          have hjlt := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Ico] at huj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hhi : (q : ℝ) * ∑ j ∈ Shi, a j ≤ ∑ u ∈ Finset.Icc (peak + 1) n, a u := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Shi, (q : ℝ) * a j
        ≤ ∑ j ∈ Shi, ∑ u ∈ Finset.Icc (j - q + 1) j, a u := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjS := (Finset.mem_filter.mp hj).1
          have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hjS).1
          have hjge := (Finset.mem_filter.mp hj).2
          calc (q : ℝ) * a j = ∑ _ ∈ Finset.Icc (j - q + 1) j, a j := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                congr 1; exact_mod_cast (show q = j + 1 - (j - q + 1) by omega)
            _ ≤ ∑ u ∈ Finset.Icc (j - q + 1) j, a u :=
                Finset.sum_le_sum fun u hu => hdec u j (by have := (Finset.mem_Icc.mp hu).1; omega)
                  (Finset.mem_Icc.mp hu).2 hjIcc.2
      _ = ∑ u ∈ Shi.biUnion (fun j => Finset.Icc (j - q + 1) j), a u := by
          symm
          refine Finset.sum_biUnion fun j₁ hj₁ j₂ hj₂ hne => ?_
          change Disjoint (Finset.Icc (j₁ - q + 1) j₁) (Finset.Icc (j₂ - q + 1) j₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rw [Finset.mem_Icc] at hu₁ hu₂
          obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
          obtain ⟨t₂, ht₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).2
          have : t₁ ≠ t₂ := fun h => hne (by rw [ht₁, ht₂, h])
          have hj1 := (Finset.mem_filter.mp hj₁).2
          have hj2 := (Finset.mem_filter.mp hj₂).2
          rcases lt_or_gt_of_ne this with hlt | hgt
          · have hsep : j₁ + q ≤ j₂ := by
              have : q * (t₁ + 1) ≤ q * t₂ := Nat.mul_le_mul_left q (by omega)
              rw [ht₁, ht₂]; linarith
            omega
          · have hsep : j₂ + q ≤ j₁ := by
              have : q * (t₂ + 1) ≤ q * t₁ := Nat.mul_le_mul_left q (by omega)
              rw [ht₁, ht₂]; linarith
            omega
      _ ≤ ∑ u ∈ Finset.Icc (peak + 1) n, a u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hnn _
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨j, hj, huj⟩
          have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
          have hjge := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_Icc] at huj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmid : ∑ j ∈ Smid, a j ≤ 2 * M := by
    have hsub : Smid ⊆ ({q * (peak / q), q * (peak / q + 1)} : Finset ℕ) := by
      intro j hj
      have hdvd := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have h1 := (Finset.mem_filter.mp hj).2.1
      have h2 := (Finset.mem_filter.mp hj).2.2
      obtain ⟨t, rfl⟩ := hdvd
      have hdiv := Nat.div_add_mod peak q
      have hmod := Nat.mod_lt peak (by omega : 0 < q)
      have ht_lo : peak / q ≤ t := by
        by_contra hlt
        have h1' : t + 1 ≤ peak / q := by omega
        have h2' : q * (t + 1) ≤ q * (peak / q) := Nat.mul_le_mul_left q h1'
        rw [mul_add, mul_one] at h2'
        have : q * t + q ≤ peak := by omega
        exact h1 this
      have ht_hi : t ≤ peak / q + 1 := by
        by_contra hgt
        have h1' : peak / q + 2 ≤ t := by omega
        have h2' : q * (peak / q + 2) ≤ q * t := Nat.mul_le_mul_left q h1'
        rw [mul_add] at h2'
        have : peak + q ≤ q * t := by omega
        exact h2 this
      rw [Finset.mem_insert, Finset.mem_singleton]
      have : t = peak / q ∨ t = peak / q + 1 := by omega
      rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hcard : Smid.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ j ∈ Smid, a j ≤ ∑ _ ∈ Smid, M :=
          Finset.sum_le_sum fun j hj => hM j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      _ = (Smid.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM_nn
  have hdisj : (∑ u ∈ Finset.Icc 1 peak, a u) + (∑ u ∈ Finset.Icc (peak + 1) n, a u) ≤
      ∑ u ∈ Finset.Icc 1 n, a u := by
    rw [← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro u hu₁ hu₂; rw [Finset.mem_Icc] at hu₁ hu₂; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hnn _
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rw [Finset.mem_Icc] at h1 ⊢; omega
    · rw [Finset.mem_Icc] at h2 ⊢; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlo_hi : (∑ j ∈ Slo, a j) + (∑ j ∈ Shi, a j) ≤ (∑ u ∈ Finset.Icc 1 n, a u) / (q : ℝ) := by
    rw [le_div_iff₀ hq_pos]
    nlinarith
  linarith

/-- Exact Ballot Formula for even steps: `q_kill (2*m + 2) (2*j) = (2*j / (m + 1)) * p_ssrw (2*m + 2) (2*j)`. -/
private lemma q_kill_even_ballot (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 1) :
    q_kill (2 * m + 2) (2 * j) = ((2 * (j : ℝ)) / ((m : ℝ) + 1)) * p_ssrw (2 * (m + 1)) (2 * (j : ℤ)) := by
  rw [q_kill_reflection (2 * m + 1) (2 * j) (by omega),
    p_ssrw_eq_choose, p_ssrw_eq_choose, p_ssrw_eq_choose]
  have hc1 : -((2 * m + 1 : ℕ) : ℤ) ≤ ((2 * j : ℕ) : ℤ) - 1 ∧
      ((2 * j : ℕ) : ℤ) - 1 ≤ ((2 * m + 1 : ℕ) : ℤ) ∧
      (((2 * m + 1 : ℕ) : ℤ) + (((2 * j : ℕ) : ℤ) - 1)) % 2 = 0 := by push_cast; omega
  have hc3 : -((2 * (m + 1) : ℕ) : ℤ) ≤ 2 * (j : ℤ) ∧
      2 * (j : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ∧
      (((2 * (m + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) % 2 = 0 := by push_cast; omega
  simp only [hc1, hc3, and_self, ↓reduceIte]
  have hi1 : ((((2 * m + 1 : ℕ) : ℤ) + (((2 * j : ℕ) : ℤ) - 1)) / 2).toNat = m + j := by push_cast; omega
  have hi3 : ((((2 * (m + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) / 2).toNat = m + 1 + j := by push_cast; omega
  rw [hi1, hi3]
  by_cases hjtop : j = m + 1
  · subst hjtop
    have hc2 : ¬ (-((2 * m + 1 : ℕ) : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) + 1 ∧
        ((2 * (m + 1) : ℕ) : ℤ) + 1 ≤ ((2 * m + 1 : ℕ) : ℤ) ∧
        (((2 * m + 1 : ℕ) : ℤ) + (((2 * (m + 1) : ℕ) : ℤ) + 1)) % 2 = 0) := by push_cast; omega
    simp only [hc2, ↓reduceIte, sub_zero]
    rw [show m + (m + 1) = 2 * m + 1 by ring, show m + 1 + (m + 1) = 2 * (m + 1) by ring,
      Nat.choose_self, Nat.choose_self, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]
    push_cast; field_simp; ring
  · have hc2 : -((2 * m + 1 : ℕ) : ℤ) ≤ ((2 * j : ℕ) : ℤ) + 1 ∧
        ((2 * j : ℕ) : ℤ) + 1 ≤ ((2 * m + 1 : ℕ) : ℤ) ∧
        (((2 * m + 1 : ℕ) : ℤ) + (((2 * j : ℕ) : ℤ) + 1)) % 2 = 0 := by push_cast; omega
    simp only [hc2, and_self, ↓reduceIte]
    have hi2 : ((((2 * m + 1 : ℕ) : ℤ) + (((2 * j : ℕ) : ℤ) + 1)) / 2).toNat = m + j + 1 := by push_cast; omega
    rw [hi2]
    have hch_nat : (m + 1) * (Nat.choose (2 * m + 1) (m + j) - Nat.choose (2 * m + 1) (m + j + 1)) =
        j * Nat.choose (2 * (m + 1)) (m + 1 + j) := by
      have h1 : (m + j + 1) * Nat.choose (2 * m + 2) (m + j + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) (m + j) := by
        have := Nat.add_one_mul_choose_eq (2 * m + 1) (m + j); linarith
      have h2 : (m + 1 - j) * Nat.choose (2 * m + 2) (m + j + 1) =
          (2 * m + 2) * Nat.choose (2 * m + 1) (m + j + 1) := by
        have hsym1 : Nat.choose (2 * m + 2) (m + j + 1) = Nat.choose (2 * m + 2) (m + 1 - j) := by
          rw [← Nat.choose_symm (by omega : m + j + 1 ≤ 2 * m + 2)]; congr 1; omega
        have hsym2 : Nat.choose (2 * m + 1) (m + j + 1) = Nat.choose (2 * m + 1) (m - j) := by
          rw [← Nat.choose_symm (by omega : m + j + 1 ≤ 2 * m + 1)]; congr 1; omega
        have h3 := Nat.add_one_mul_choose_eq (2 * m + 1) (m - j)
        rw [show m - j + 1 = m + 1 - j by omega, ← hsym1, ← hsym2] at h3
        linarith
      have hle_ch : Nat.choose (2 * m + 1) (m + j + 1) ≤ Nat.choose (2 * m + 1) (m + j) := by
        have : (2 * m + 2) * Nat.choose (2 * m + 1) (m + j + 1) ≤ (2 * m + 2) * Nat.choose (2 * m + 1) (m + j) := by
          rw [← h1, ← h2]
          exact Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hsub_eq : (2 * m + 2) * (Nat.choose (2 * m + 1) (m + j) - Nat.choose (2 * m + 1) (m + j + 1)) =
          (2 * j) * Nat.choose (2 * m + 2) (m + j + 1) := by
        zify [hle_ch, show j ≤ m + 1 by omega] at h1 h2 ⊢
        linarith
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, show m + 1 + j = m + j + 1 by ring]
      have h2eq : 2 * ((m + 1) * (Nat.choose (2 * m + 1) (m + j) - Nat.choose (2 * m + 1) (m + j + 1))) =
          2 * (j * Nat.choose (2 * m + 2) (m + j + 1)) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2eq
    have hle_ch : Nat.choose (2 * m + 1) (m + j + 1) ≤ Nat.choose (2 * m + 1) (m + j) := by
      by_contra hlt
      have : Nat.choose (2 * m + 1) (m + j) - Nat.choose (2 * m + 1) (m + j + 1) = 0 := by omega
      rw [this, mul_zero] at hch_nat
      have hpos : 0 < Nat.choose (2 * (m + 1)) (m + 1 + j) := Nat.choose_pos (by omega)
      nlinarith
    have hch_r : ((m : ℝ) + 1) * ((Nat.choose (2 * m + 1) (m + j) : ℝ) - (Nat.choose (2 * m + 1) (m + j + 1) : ℝ)) =
        (j : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1 + j) : ℝ) := by
      have : ((m + 1 : ℕ) : ℝ) * (((Nat.choose (2 * m + 1) (m + j) - Nat.choose (2 * m + 1) (m + j + 1) : ℕ) : ℝ)) =
          (j : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1 + j) : ℝ) := by exact_mod_cast hch_nat
      rwa [Nat.cast_sub hle_ch, Nat.cast_add, Nat.cast_one] at this
    have h2pow : (2 : ℝ) ^ (2 * (m + 1)) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ']
    rw [h2pow]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    field_simp [hm_ne, h2_ne]
    linarith

private lemma q_kill_even_step_ratio (m j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m + 1) :
    ((j : ℝ) * ((m : ℝ) + 2 + (j : ℝ))) * q_kill (2 * m + 2) (2 * (j + 1)) =
    (((j : ℝ) + 1) * ((m : ℝ) + 1 - (j : ℝ))) * q_kill (2 * m + 2) (2 * j) := by
  rw [q_kill_even_ballot m (j + 1) (by omega) hjm, q_kill_even_ballot m j hj (by omega),
    p_ssrw_eq_choose, p_ssrw_eq_choose]
  have hc1 : -((2 * (m + 1) : ℕ) : ℤ) ≤ 2 * ((j + 1 : ℕ) : ℤ) ∧
      2 * ((j + 1 : ℕ) : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ∧
      (((2 * (m + 1) : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) % 2 = 0 := by push_cast; omega
  have hc2 : -((2 * (m + 1) : ℕ) : ℤ) ≤ 2 * (j : ℤ) ∧
      2 * (j : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ∧
      (((2 * (m + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) % 2 = 0 := by push_cast; omega
  simp only [hc1, hc2, and_self, ↓reduceIte]
  have hi1 : ((((2 * (m + 1) : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) / 2).toNat = m + 1 + j + 1 := by push_cast; omega
  have hi2 : ((((2 * (m + 1) : ℕ) : ℤ) + 2 * (j : ℤ)) / 2).toNat = m + 1 + j := by push_cast; omega
  rw [hi1, hi2]
  have hch_nat : (m + 1 + j + 1) * Nat.choose (2 * (m + 1)) (m + 1 + j + 1) =
      (m + 1 - j) * Nat.choose (2 * (m + 1)) (m + 1 + j) := by
    have := Nat.choose_succ_right_eq (2 * (m + 1)) (m + 1 + j)
    have hsub : 2 * (m + 1) - (m + 1 + j) = m + 1 - j := by omega
    rw [hsub] at this; linarith
  have hch_r : ((m : ℝ) + 2 + (j : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1 + j + 1) : ℝ) =
      ((m : ℝ) + 1 - (j : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1 + j) : ℝ) := by
    have : ((m + 1 + j + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1 + j + 1) : ℝ) =
        ((m + 1 - j : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1 + j) : ℝ) := by exact_mod_cast hch_nat
    rw [Nat.cast_sub (by omega : j ≤ m + 1)] at this
    push_cast at this ⊢; linarith
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ (2 * (m + 1)) ≠ 0 := by positivity
  push_cast
  field_simp [hm_ne, h2_ne]
  nlinarith

/-- Peak of the ballot distribution: `q_kill (2*m + 2) (2*j) ≤ 2 / (m + 1)`! -/
private lemma q_kill_even_peak_le (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m + 1) :
    q_kill (2 * m + 2) (2 * j) ≤ 2 / ((m : ℝ) + 1) := by
  -- Find a maximizer j_* ∈ Icc 1 (m + 1) of j ↦ q_kill (2*m + 2) (2*j)
  have hne : (Finset.Icc 1 (m + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨js, hjs_mem, hjs_max⟩ := Finset.exists_max_image (Finset.Icc 1 (m + 1))
    (fun i => q_kill (2 * m + 2) (2 * i)) hne
  have hle_js : q_kill (2 * m + 2) (2 * j) ≤ q_kill (2 * m + 2) (2 * js) :=
    hjs_max j (Finset.mem_Icc.mpr ⟨hj, hjm⟩)
  rcases Finset.mem_Icc.mp hjs_mem with ⟨hjs1, hjsm⟩
  refine hle_js.trans ?_
  rw [q_kill_even_ballot m js hjs1 hjsm]
  have hp_le : p_ssrw (2 * (m + 1)) (2 * (js : ℤ)) ≤ 1 / Real.sqrt (2 * ((m : ℝ) + 1)) := by
    calc p_ssrw (2 * (m + 1)) (2 * (js : ℤ))
        ≤ p_ssrw (2 * (m + 1)) 0 := p_ssrw_le_central (m + 1) _
      _ ≤ 1 / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := (p_ssrw_central_sqrt_bounds (m + 1)).2
      _ ≤ 1 / Real.sqrt (2 * ((m : ℝ) + 1)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          apply Real.sqrt_le_sqrt; push_cast; linarith
  by_cases hjs_eq1 : js = 1
  · subst hjs_eq1
    have hp1 : p_ssrw (2 * (m + 1)) (2 * (1 : ℤ)) ≤ 1 := by
      calc p_ssrw (2 * (m + 1)) (2 * (1 : ℤ)) ≤ 1 / Real.sqrt (2 * ((m : ℝ) + 1)) := hp_le
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by linarith)
    calc (2 * ((1 : ℕ) : ℝ)) / ((m : ℝ) + 1) * p_ssrw (2 * (m + 1)) (2 * (1 : ℤ))
        ≤ (2 * ((1 : ℕ) : ℝ)) / ((m : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = 2 / ((m : ℝ) + 1) := by ring
  · have hjs2 : 2 ≤ js := by omega
    have hprev_le : q_kill (2 * m + 2) (2 * (js - 1)) ≤ q_kill (2 * m + 2) (2 * js) :=
      hjs_max (js - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hrat := q_kill_even_step_ratio m (js - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ js)] at hrat
    have hq_pos : 0 < q_kill (2 * m + 2) (2 * (js - 1)) := by
      rw [q_kill_even_ballot m (js - 1) (by omega) (by omega), p_ssrw_eq_choose]
      have hc : -((2 * (m + 1) : ℕ) : ℤ) ≤ 2 * ((js - 1 : ℕ) : ℤ) ∧
          2 * ((js - 1 : ℕ) : ℤ) ≤ ((2 * (m + 1) : ℕ) : ℤ) ∧
          (((2 * (m + 1) : ℕ) : ℤ) + 2 * ((js - 1 : ℕ) : ℤ)) % 2 = 0 := by push_cast; omega
      simp only [hc, and_self, ↓reduceIte]
      have hch_pos : (0 : ℝ) < (Nat.choose (2 * (m + 1)) ((((2 * (m + 1) : ℕ) : ℤ) + 2 * ((js - 1 : ℕ) : ℤ)) / 2).toNat : ℝ) := by
        exact_mod_cast Nat.choose_pos (by push_cast; omega)
      have hjpos : (0 : ℝ) < ((js - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < js - 1 by omega)
      positivity
    have hcoeff : ((js - 1 : ℕ) : ℝ) * ((m : ℝ) + 2 + ((js - 1 : ℕ) : ℝ)) ≤
        (((js - 1 : ℕ) : ℝ) + 1) * ((m : ℝ) + 1 - ((js - 1 : ℕ) : ℝ)) := by
      have hden_nn : 0 ≤ ((js - 1 : ℕ) : ℝ) * ((m : ℝ) + 2 + ((js - 1 : ℕ) : ℝ)) := by positivity
      have hmul_le : ((js - 1 : ℕ) : ℝ) * ((m : ℝ) + 2 + ((js - 1 : ℕ) : ℝ)) * q_kill (2 * m + 2) (2 * (js - 1)) ≤
          (((js - 1 : ℕ) : ℝ) + 1) * ((m : ℝ) + 1 - ((js - 1 : ℕ) : ℝ)) * q_kill (2 * m + 2) (2 * (js - 1)) := by
        rw [← hrat]; exact mul_le_mul_of_nonneg_left hprev_le hden_nn
      exact le_of_mul_le_mul_right hmul_le hq_pos
    have hjs_sq : (js : ℝ) ^ 2 ≤ 2 * ((m : ℝ) + 1) := by
      have hcast : ((js - 1 : ℕ) : ℝ) = (js : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hcoeff
      have hjs2r : (2 : ℝ) ≤ (js : ℝ) := by exact_mod_cast hjs2
      nlinarith
    have hjs_le_sqrt : (js : ℝ) ≤ Real.sqrt (2 * ((m : ℝ) + 1)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (js : ℝ))]
      exact Real.sqrt_le_sqrt hjs_sq
    calc (2 * (js : ℝ)) / ((m : ℝ) + 1) * p_ssrw (2 * (m + 1)) (2 * (js : ℤ))
        ≤ (2 * (js : ℝ)) / ((m : ℝ) + 1) * (1 / Real.sqrt (2 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hp_le (by positivity)
      _ ≤ (2 * Real.sqrt (2 * ((m : ℝ) + 1))) / ((m : ℝ) + 1) * (1 / Real.sqrt (2 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = 2 / ((m : ℝ) + 1) := by
          have hne : Real.sqrt (2 * ((m : ℝ) + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp [hne]

/-- Exact unimodality + LTE row sum bound for `q_kill k d`. -/
private lemma q_kill_lte_row_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Icc 1 k, (e_lte d + 2 : ℝ) * q_kill k d ≤ 60 / Real.sqrt (k : ℝ) := by
  rcases Nat.even_or_odd k with ⟨m1, hm1⟩ | ⟨m, hm⟩
  · -- Even k = 2 * (m + 1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m1 ≠ 0)
    have hk_eq : k = 2 * m + 2 := by omega
    rw [hk_eq]
    -- Restrict sum to even d = 2 * j (1 ≤ j ≤ m + 1) since odd d have q_kill (2*m + 2) d = 0
    have heven_sum : ∑ d ∈ Finset.Icc 1 (2 * m + 2), (e_lte d + 2 : ℝ) * q_kill (2 * m + 2) d =
        ∑ j ∈ Finset.Icc 1 (m + 1), (e_lte (2 * j) + 2 : ℝ) * q_kill (2 * m + 2) (2 * j) := by
      have hsub : ∑ d ∈ Finset.Icc 1 (2 * m + 2), (e_lte d + 2 : ℝ) * q_kill (2 * m + 2) d =
          ∑ d ∈ (Finset.Icc 1 (2 * m + 2)).filter (fun d => 2 ∣ d), (e_lte d + 2 : ℝ) * q_kill (2 * m + 2) d := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
        have hodd : d % 2 = 1 := by
          have : ¬ (2 ∣ d) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
          omega
        rw [q_kill_parity (2 * m + 2) d (by omega), mul_zero]
      rw [hsub]
      symm
      refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, ⟨j, rfl⟩⟩
        rw [Finset.mem_Icc] at hdIcc
        exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    rw [heven_sum]
    let a : ℕ → ℝ := fun j => q_kill (2 * m + 2) (2 * j)
    let S : ℝ := ∑ j ∈ Finset.Icc 1 (m + 1), a j
    have hS_eq : S = ∑ d ∈ Finset.Icc 1 (2 * m + 2), q_kill (2 * m + 2) d := by
      dsimp only [S, a]
      have hsub : ∑ d ∈ Finset.Icc 1 (2 * m + 2), q_kill (2 * m + 2) d =
          ∑ d ∈ (Finset.Icc 1 (2 * m + 2)).filter (fun d => 2 ∣ d), q_kill (2 * m + 2) d := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
        have hodd : d % 2 = 1 := by
          have : ¬ (2 ∣ d) := fun h => hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
          omega
        exact q_kill_parity (2 * m + 2) d (by omega)
      rw [hsub]
      refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, ⟨j, rfl⟩⟩
        rw [Finset.mem_Icc] at hdIcc
        exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hS_le : S ≤ 2 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) := by
      rw [hS_eq]; exact q_kill_sum_le (2 * m + 2) (by omega)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => q_kill_nonneg _ _
    -- Find unimodality peak of a on Icc 1 (m + 1): max j with 2*(j-1)*j ≤ m + 1
    let peak : ℕ := ((Finset.Icc 1 (m + 1)).filter (fun j => 2 * (j - 1) * j ≤ m + 1)).max'
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩⟩
    have hpeak_mem := Finset.max'_mem ((Finset.Icc 1 (m + 1)).filter (fun j => 2 * (j - 1) * j ≤ m + 1))
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩⟩
    have hpeak1 : 1 ≤ peak := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpeak_mem).1).1
    have hpeak_le : peak ≤ m + 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpeak_mem).1).2
    have hpeak_cond : 2 * (peak - 1) * peak ≤ m + 1 := (Finset.mem_filter.mp hpeak_mem).2
    have hinc_step : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ peak → a j ≤ a (j + 1) := by
      intro j hj1 hjlt
      have hrat := q_kill_even_step_ratio m j hj1 (by omega)
      have hquad : 2 * j * (j + 1) ≤ m + 1 := by
        have : j ≤ peak - 1 := by omega
        calc 2 * j * (j + 1) ≤ 2 * (peak - 1) * peak := by nlinarith
          _ ≤ m + 1 := hpeak_cond
      have hcoeff : (j : ℝ) * ((m : ℝ) + 2 + (j : ℝ)) ≤ ((j : ℝ) + 1) * ((m : ℝ) + 1 - (j : ℝ)) := by
        have hq_r : (2 * (j : ℝ) * ((j : ℝ) + 1)) ≤ (m : ℝ) + 1 := by exact_mod_cast hquad
        nlinarith
      have hden_pos : (0 : ℝ) < (j : ℝ) * ((m : ℝ) + 2 + (j : ℝ)) := by positivity
      have ha_nn : 0 ≤ a j := q_kill_nonneg _ _
      dsimp only [a] at ha_nn ⊢
      nlinarith
    have hdec_step : ∀ j : ℕ, peak ≤ j → j + 1 ≤ m + 1 → a (j + 1) ≤ a j := by
      intro j hjge hjlt
      have hrat := q_kill_even_step_ratio m j (by omega) hjlt
      have hquad_gt : m + 1 < 2 * j * (j + 1) := by
        by_contra hle
        have hmem : j + 1 ∈ (Finset.Icc 1 (m + 1)).filter (fun i => 2 * (i - 1) * i ≤ m + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjlt⟩, by simp only [Nat.add_sub_cancel]; omega⟩
        have := Finset.le_max' _ (j + 1) hmem
        omega
      have hcoeff : ((j : ℝ) + 1) * ((m : ℝ) + 1 - (j : ℝ)) ≤ (j : ℝ) * ((m : ℝ) + 2 + (j : ℝ)) := by
        have hq_r : (m : ℝ) + 1 < 2 * (j : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast hquad_gt
        nlinarith
      have hden_pos : (0 : ℝ) < (j : ℝ) * ((m : ℝ) + 2 + (j : ℝ)) := by
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        positivity
      have ha_nn : 0 ≤ a j := q_kill_nonneg _ _
      dsimp only [a] at ha_nn ⊢
      nlinarith
    have hinc : ∀ i j, 1 ≤ i → i ≤ j → j ≤ peak → a i ≤ a j := by
      intro i j hi hij hj
      induction hij with
      | refl => exact le_rfl
      | @step k hik ih =>
        have hk1 : 1 ≤ k := le_trans hi hik
        exact (ih (by omega)).trans (hinc_step k hk1 hj)
    have hdec : ∀ i j, peak ≤ i → i ≤ j → j ≤ m + 1 → a j ≤ a i := by
      intro i j hi hij hj
      induction hij with
      | refl => exact le_rfl
      | @step k hik ih =>
        have hk_ge : peak ≤ k := le_trans hi hik
        exact (hdec_step k hk_ge hj).trans (ih (by omega))
    -- Apply e_lte_even_le_div_sum + unimodal_div_sum_le!
    let R : ℕ := Nat.log 2 (m + 1) + 1
    have hrow1 : ∑ j ∈ Finset.Icc 1 (m + 1), (e_lte (2 * j) + 2 : ℝ) * a j ≤
        5 * S + ∑ r ∈ Finset.Icc 1 R, ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 2 ^ r ∣ j), a j := by
      calc ∑ j ∈ Finset.Icc 1 (m + 1), (e_lte (2 * j) + 2 : ℝ) * a j
          ≤ ∑ j ∈ Finset.Icc 1 (m + 1),
              (5 + ∑ r ∈ Finset.Icc 1 R, if 2 ^ r ∣ j then (1 : ℝ) else 0) * a j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h1 := e_lte_even_le_div_sum (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
            refine mul_le_mul_of_nonneg_right (by linarith) (q_kill_nonneg _ _)
        _ = 5 * S + ∑ j ∈ Finset.Icc 1 (m + 1),
              ∑ r ∈ Finset.Icc 1 R, if 2 ^ r ∣ j then a j else 0 := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
        _ = 5 * S + ∑ r ∈ Finset.Icc 1 R,
              ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 2 ^ r ∣ j), a j := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_filter]
    have hdiv_sum : ∑ r ∈ Finset.Icc 1 R, ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 2 ^ r ∣ j), a j ≤
        S + 4 * (R : ℝ) / ((m : ℝ) + 1) := by
      have hterm : ∀ r ∈ Finset.Icc 1 R,
          ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 2 ^ r ∣ j), a j ≤
          S / (2 ^ r : ℝ) + 4 / ((m : ℝ) + 1) := by
        intro r _
        have hu := unimodal_div_sum_le (n := m + 1) (peak := peak) (q := 2 ^ r)
          (Nat.one_le_pow r 2 (by omega)) hpeak_le (M := 2 / ((m : ℝ) + 1)) (by positivity)
          (fun _ => q_kill_nonneg _ _)
          (fun j hj => q_kill_even_peak_le m j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          hinc hdec
        have h2m : 2 * (2 / ((m : ℝ) + 1)) = 4 / ((m : ℝ) + 1) := by ring
        rw [h2m, Nat.cast_pow, Nat.cast_ofNat] at hu
        exact hu
      calc ∑ r ∈ Finset.Icc 1 R, ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 2 ^ r ∣ j), a j
          ≤ ∑ r ∈ Finset.Icc 1 R, (S / (2 ^ r : ℝ) + 4 / ((m : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ = S * (∑ r ∈ Finset.Icc 1 R, ((1 / 2 : ℝ) ^ r)) + (R : ℝ) * (4 / ((m : ℝ) + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun r _ => by rw [one_div, inv_pow]; ring
        _ ≤ S * 1 + 4 * (R : ℝ) / ((m : ℝ) + 1) := by
            have hgeom : ∑ r ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ r ≤ 1 := by
              have hshift : ∑ r ∈ Finset.Icc 1 R, (1 / 2 : ℝ) ^ r =
                  (1 / 2 : ℝ) * ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
                · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
                · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
                · intro j hj; rw [Finset.mem_range] at hj
                  exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro r hr; rw [Finset.mem_Icc] at hr
                  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
                  simp only [pow_succ']
                  rfl
              rw [hshift, geom_sum_eq (by norm_num)]
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ R := by positivity
              have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ R := by ring
              rw [hrew]; linarith
            have hmul := mul_le_mul_of_nonneg_left hgeom hS_nn
            have h4eq : (R : ℝ) * (4 / ((m : ℝ) + 1)) = 4 * (R : ℝ) / ((m : ℝ) + 1) := by ring
            linarith
        _ = S + 4 * (R : ℝ) / ((m : ℝ) + 1) := by ring
    -- Elementary bound: (R : ℝ) ≤ 4 * Real.sqrt (m + 1) (since 2^(R - 1) ≤ m + 1 ⟹ R ≤ 4 * √(m + 1))!
    have hR_le : (R : ℝ) ≤ 4 * Real.sqrt ((m : ℝ) + 1) := by
      have hpow : 2 ^ (Nat.log 2 (m + 1)) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hsq : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ t := by
        intro t
        induction t with
        | zero => norm_num
        | succ t ih =>
          have h2 : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by rw [pow_succ']
          rw [h2]
          rcases t with _ | _ | _ | t
          · norm_num
          · norm_num
          · norm_num
          · push_cast at ih ⊢
            have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
            nlinarith
      have h1 : (R : ℝ) ^ 2 ≤ 16 * ((m : ℝ) + 1) := by
        have hpow_r : (2 : ℝ) ^ (Nat.log 2 (m + 1)) ≤ (m : ℝ) + 1 := by exact_mod_cast hpow
        calc (R : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ (Nat.log 2 (m + 1)) := hsq (Nat.log 2 (m + 1))
          _ ≤ 16 * ((m : ℝ) + 1) := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hR_div : 4 * (R : ℝ) / ((m : ℝ) + 1) ≤ 32 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) := by
      have hsqrt_rel : Real.sqrt ((2 * m + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) + 1) := by
        have h1 : ((2 * m + 2 : ℕ) : ℝ) ≤ 4 * ((m : ℝ) + 1) := by push_cast; linarith
        calc Real.sqrt ((2 * m + 2 : ℕ) : ℝ) ≤ Real.sqrt (4 * ((m : ℝ) + 1)) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt ((m : ℝ) + 1) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h1 : 4 * (R : ℝ) / ((m : ℝ) + 1) ≤ 16 / Real.sqrt ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
          Real.mul_self_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1)]
      calc 4 * (R : ℝ) / ((m : ℝ) + 1) ≤ 16 / Real.sqrt ((m : ℝ) + 1) := h1
        _ ≤ 32 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    calc ∑ j ∈ Finset.Icc 1 (m + 1), (e_lte (2 * j) + 2 : ℝ) * a j
        ≤ 6 * S + 4 * (R : ℝ) / ((m : ℝ) + 1) := by linarith
      _ ≤ 6 * (2 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ)) + 32 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) := by linarith
      _ = 44 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) := by ring
      _ ≤ 60 / Real.sqrt ((2 * m + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · -- Odd k = 2 * m + 1: only odd d contribute, and e_lte d = 1!
    have hk_eq : k = 2 * m + 1 := by omega
    rw [hk_eq]
    have hodd_sum : ∑ d ∈ Finset.Icc 1 (2 * m + 1), (e_lte d + 2 : ℝ) * q_kill (2 * m + 1) d =
        3 * ∑ d ∈ Finset.Icc 1 (2 * m + 1), q_kill (2 * m + 1) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d % 2 = 1
      · rw [e_lte_odd hd]; norm_num
      · rw [q_kill_parity (2 * m + 1) d (by omega), mul_zero, mul_zero]
    rw [hodd_sum]
    calc 3 * ∑ d ∈ Finset.Icc 1 (2 * m + 1), q_kill (2 * m + 1) d
        ≤ 3 * (2 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (q_kill_sum_le (2 * m + 1) (by omega)) (by norm_num)
      _ = 6 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by ring
      _ ≤ 60 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma sum_inv_sqrt_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, (1 / Real.sqrt (k : ℝ)) ≤ 2 * Real.sqrt (L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
    have hstep : 2 * Real.sqrt (L : ℝ) + 1 / Real.sqrt ((L + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      have hpos : 0 < Real.sqrt ((L + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
      have hdiff : (Real.sqrt ((L + 1 : ℕ) : ℝ) - Real.sqrt (L : ℝ)) *
          (Real.sqrt ((L + 1 : ℕ) : ℝ) + Real.sqrt (L : ℝ)) = 1 := by
        have h1 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ))
        have h2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (L : ℝ))
        push_cast at h1 ⊢; nlinarith
      have hle : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith
    linarith

private lemma q_kill_lte_prefix_sum_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, ∑ d ∈ Finset.Icc 1 k, (e_lte d + 2 : ℝ) * q_kill k d ≤
      120 * Real.sqrt (L : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 L, ∑ d ∈ Finset.Icc 1 k, (e_lte d + 2 : ℝ) * q_kill k d
      ≤ ∑ k ∈ Finset.Icc 1 L, 60 / Real.sqrt (k : ℝ) :=
        Finset.sum_le_sum fun k hk => q_kill_lte_row_sum_le k (Finset.mem_Icc.mp hk).1
    _ = 60 * ∑ k ∈ Finset.Icc 1 L, (1 / Real.sqrt (k : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 60 * (2 * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le L) (by norm_num)
    _ = 120 * Real.sqrt (L : ℝ) := by ring

/-! #### Block 2.2: Exact Linking of `T_plus` on `Finset.range (2 ^ H)` to `survFrom`, `q_kill`, & LTE Wait-Time -/

private lemma finExp_congr {H : ℕ} {f g : ℕ → ℝ} (h : ∀ r < 2 ^ H, f r = g r) :
    finExp H f = finExp H g := by
  unfold finExp
  congr 1
  exact Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.mp hr)

private lemma finProb_eq_zero {H : ℕ} {P : ℕ → Prop} (h : ∀ r < 2 ^ H, ¬ P r) :
    finProb H P = 0 := by
  unfold finProb
  exact (finExp_congr fun r hr => by simp only [h r hr, ↓reduceIte]).trans (finExp_const H 0)

private lemma finProb_le_one (H : ℕ) (P : ℕ → Prop) : finProb H P ≤ 1 := by
  unfold finProb
  exact (finExp_mono fun _ _ => by split_ifs <;> norm_num).trans_eq (finExp_const H 1)

private lemma finProb_congr {H : ℕ} {P Q : ℕ → Prop} (h : ∀ r < 2 ^ H, P r ↔ Q r) :
    finProb H P = finProb H Q := by
  unfold finProb
  refine finExp_congr fun r hr => ?_
  by_cases hp : P r
  · simp only [hp, (h r hr).mp hp, ↓reduceIte]
  · have hq : ¬ Q r := fun hq => hp ((h r hr).mpr hq)
    simp only [hp, hq, ↓reduceIte]

private lemma finExp_lift {h H : ℕ} (hle : h ≤ H) (f : ℕ → ℝ)
    (hper : ∀ r₁ r₂ : ℕ, r₁ % 2 ^ h = r₂ % 2 ^ h → f r₁ = f r₂) :
    finExp h f = finExp H f := by
  rw [finExp_split hle]
  unfold finExp
  congr 1
  refine Finset.sum_congr rfl fun r₀ hr₀ => ?_
  have hr₀_lt := Finset.mem_range.mp hr₀
  have hconst : (fun u : ℕ => f (r₀ + 2 ^ h * u)) = (fun _ => f r₀) := by
    funext u
    exact hper _ _ (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₀_lt])
  rw [hconst]
  exact (finExp_const (H - h) (f r₀)).symm

private lemma D_qb_modEq_nat {q : ℕ} {b : ℤ} (hq : Odd q) (hb : Odd b) (X : ℤ) (s : ℕ)
    {r₁ r₂ : ℕ} (hmod : r₁ % 2 ^ s = r₂ % 2 ^ s) :
    D_qb q b X s (r₁ : ℤ) = D_qb q b X s (r₂ : ℤ) := by
  unfold D_qb
  have h1 := K_qb_modEq_nat hq hb s X hmod
  have h2 := K_qb_modEq_nat hq hb s 0 hmod
  simp only [add_zero] at h2
  rw [h1, h2]

private lemma D_qb_step_abs_le {q : ℕ} {b : ℤ} (X : ℤ) (s : ℕ) (r : ℤ) :
    |D_qb q b X (s + 1) r - D_qb q b X s r| ≤ 1 := by
  unfold D_qb
  rw [K_qb_succ, K_qb_succ]
  have h1 := isOddBit_lt_two ((T_qb q b)^[s] (r + X))
  have h2 := isOddBit_lt_two ((T_qb q b)^[s] r)
  push_cast
  have hdiff : (K_qb q b s (r + X) : ℤ) + (isOddBit ((T_qb q b)^[s] (r + X)) : ℤ) -
      ((K_qb q b s r : ℤ) + (isOddBit ((T_qb q b)^[s] r) : ℤ)) -
      ((K_qb q b s (r + X) : ℤ) - (K_qb q b s r : ℤ)) =
      (isOddBit ((T_qb q b)^[s] (r + X)) : ℤ) - (isOddBit ((T_qb q b)^[s] r) : ℤ) := by ring
  rw [hdiff]
  rw [abs_le]; omega

private lemma finProb_split {t H : ℕ} (htH : t ≤ H) (P : ℕ → Prop) :
    finProb H P = ((2 ^ t : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ t),
      finProb (H - t) (fun u => P (r₀ + 2 ^ t * u)) := finExp_split htH _

private lemma finProb_mono {H : ℕ} {P Q : ℕ → Prop} (h : ∀ r < 2 ^ H, P r → Q r) :
    finProb H P ≤ finProb H Q := by
  unfold finProb; refine finExp_mono fun r hr => ?_
  by_cases hp : P r
  · simp only [hp, h r hr hp, ↓reduceIte, le_rfl]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

private lemma finProb_const (H : ℕ) (P : Prop) [Decidable P] :
    finProb H (fun _ => P) = if P then 1 else 0 := by
  unfold finProb
  exact (finExp_congr fun _ _ => by split_ifs <;> rfl).trans (finExp_const H _)

private lemma surv_lb_from (X : ℤ) :
    ∀ (m H t₀ r₀ : ℕ), t₀ + m ≤ H → D_qb 3 1 X t₀ (r₀ : ℤ) ≠ 0 →
      survFrom m (D_qb 3 1 X t₀ (r₀ : ℤ)).natAbs ≤
      finProb (H - t₀) (fun u =>
        ∀ s ∈ Finset.Icc t₀ (t₀ + m), D_qb 3 1 X s ((r₀ + 2 ^ t₀ * u : ℕ) : ℤ) ≠ 0) := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  intro m
  induction m with
  | zero =>
    intro H t₀ r₀ _ hD0
    have hd_ne : (D_qb 3 1 X t₀ (r₀ : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD0
    unfold survFrom; simp only [hd_ne, ↓reduceIte]
    have hall : ∀ u < 2 ^ (H - t₀), ∀ s ∈ Finset.Icc t₀ (t₀ + 0),
        D_qb 3 1 X s ((r₀ + 2 ^ t₀ * u : ℕ) : ℤ) ≠ 0 := by
      intro u _ s hs
      have hst : s = t₀ := by rw [Finset.mem_Icc] at hs; omega
      rw [hst]
      have hmod : (r₀ + 2 ^ t₀ * u) % 2 ^ t₀ = r₀ % 2 ^ t₀ := Nat.add_mul_mod_self_left _ _ _
      rw [D_qb_modEq_nat hq3 hb1 X t₀ hmod]
      exact hD0
    rw [finProb_congr (fun u hu => show _ ↔ True from ⟨fun _ => trivial, fun _ => hall u hu⟩),
      finProb_const]
    simp only [↓reduceIte, le_rfl]
  | succ m ih =>
    intro H t₀ r₀ htm hD0
    have h1le : 1 ≤ H - t₀ := by omega
    rw [finProb_split (t := 1) (H := H - t₀) h1le]
    simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hsub : H - t₀ - 1 = H - (t₀ + 1) := by omega
    rw [hsub]
    have hrew0 : ∀ u : ℕ, r₀ + 2 ^ t₀ * (0 + 2 * u) = r₀ + 2 ^ (t₀ + 1) * u := by
      intro u; rw [pow_succ]; ring
    have hrew1 : ∀ u : ℕ, r₀ + 2 ^ t₀ * (1 + 2 * u) = (r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u := by
      intro u; rw [pow_succ]; ring
    simp only [zero_add] at hrew0
    simp_rw [hrew0, hrew1]
    have hIcc_split : ∀ (r' : ℕ),
        (∀ s ∈ Finset.Icc t₀ (t₀ + (m + 1)), D_qb 3 1 X s (r' : ℤ) ≠ 0) ↔
        (D_qb 3 1 X t₀ (r' : ℤ) ≠ 0 ∧ ∀ s ∈ Finset.Icc (t₀ + 1) ((t₀ + 1) + m), D_qb 3 1 X s (r' : ℤ) ≠ 0) := by
      intro r'
      constructor
      · intro h; refine ⟨h t₀ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩), fun s hs => h s ?_⟩
        rw [Finset.mem_Icc] at hs ⊢; omega
      · rintro ⟨h0, h1⟩ s hs
        rw [Finset.mem_Icc] at hs
        by_cases hst : s = t₀
        · subst hst; exact h0
        · exact h1 s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hD0_u0 : ∀ u : ℕ, D_qb 3 1 X t₀ ((r₀ + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0 := by
      intro u
      have hmod : (r₀ + 2 ^ (t₀ + 1) * u) % 2 ^ t₀ = r₀ % 2 ^ t₀ := by
        rw [pow_succ, mul_assoc, Nat.add_mul_mod_self_left]
      rw [D_qb_modEq_nat hq3 hb1 X t₀ hmod]; exact hD0
    have hD0_u1 : ∀ u : ℕ, D_qb 3 1 X t₀ (((r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0 := by
      intro u
      have hmod : ((r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u) % 2 ^ t₀ = r₀ % 2 ^ t₀ := by
        have : (r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u = r₀ + 2 ^ t₀ * (1 + 2 * u) := by rw [pow_succ]; ring
        rw [this, Nat.add_mul_mod_self_left]
      rw [D_qb_modEq_nat hq3 hb1 X t₀ hmod]; exact hD0
    have hmono0 : finProb (H - (t₀ + 1)) (fun u =>
          ∀ s ∈ Finset.Icc (t₀ + 1) ((t₀ + 1) + m), D_qb 3 1 X s ((r₀ + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0) ≤
        finProb (H - (t₀ + 1)) (fun u =>
          ∀ s ∈ Finset.Icc t₀ (t₀ + (m + 1)), D_qb 3 1 X s ((r₀ + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0) :=
      finProb_mono fun u _ h => (hIcc_split _).mpr ⟨hD0_u0 u, h⟩
    have hmono1 : finProb (H - (t₀ + 1)) (fun u =>
          ∀ s ∈ Finset.Icc (t₀ + 1) ((t₀ + 1) + m), D_qb 3 1 X s (((r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0) ≤
        finProb (H - (t₀ + 1)) (fun u =>
          ∀ s ∈ Finset.Icc t₀ (t₀ + (m + 1)), D_qb 3 1 X s (((r₀ + 2 ^ t₀) + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0) :=
      finProb_mono fun u _ h => (hIcc_split _).mpr ⟨hD0_u1 u, h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hmono0 hmono1) (by positivity))
    have hstep := previsible_lazy_ssrw_step hq3 hb1 X t₀ (r₀ : ℤ)
    dsimp only at hstep
    have hD1_eq : D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ) = D_qb 3 1 X (t₀ + 1) (2 ^ t₀ + (r₀ : ℤ)) := by
      congr 1; push_cast; ring
    have hDt_shift : D_qb 3 1 X t₀ (2 ^ t₀ + (r₀ : ℤ)) = D_qb 3 1 X t₀ (r₀ : ℤ) := by
      unfold D_qb
      have h1 := (T_qb_iterate_linear hq3 hb1 t₀ 1 (r₀ : ℤ)).1
      have h2 := (T_qb_iterate_linear hq3 hb1 t₀ 1 ((r₀ : ℤ) + X)).1
      rw [mul_one] at h1 h2
      have ha : (2 : ℤ) ^ t₀ + (r₀ : ℤ) + X = 2 ^ t₀ + ((r₀ : ℤ) + X) := by ring
      rw [ha, h1, h2]
    by_cases hpar : ((T_qb 3 1)^[t₀] (r₀ : ℤ)) % 2 = ((T_qb 3 1)^[t₀] ((r₀ : ℤ) + X)) % 2
    · -- Lazy step: both lifts keep the same nonzero D!
      obtain ⟨hΔ0, hΔ1⟩ := hstep.1 hpar
      have hD_lift0 : D_qb 3 1 X (t₀ + 1) (r₀ : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) := by linarith
      have hD_lift1 : D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) := by
        rw [hD1_eq]; linarith
      have hih0 := ih H (t₀ + 1) r₀ (by omega) (by rw [hD_lift0]; exact hD0)
      have hih1 := ih H (t₀ + 1) (r₀ + 2 ^ t₀) (by omega) (by rw [hD_lift1]; exact hD0)
      rw [hD_lift0] at hih0
      rw [hD_lift1] at hih1
      have hmono := survFrom_mono_m m (D_qb 3 1 X t₀ (r₀ : ℤ)).natAbs
      linarith
    · -- Jump step: lifts move D to D ± 1!
      have hih_any : ∀ r' : ℕ,
          survFrom m (D_qb 3 1 X (t₀ + 1) (r' : ℤ)).natAbs ≤
          finProb (H - (t₀ + 1)) (fun u =>
            ∀ s ∈ Finset.Icc (t₀ + 1) ((t₀ + 1) + m), D_qb 3 1 X s ((r' + 2 ^ (t₀ + 1) * u : ℕ) : ℤ) ≠ 0) := by
        intro r'
        by_cases h0 : D_qb 3 1 X (t₀ + 1) (r' : ℤ) = 0
        · rw [h0, Int.natAbs_zero]
          have hsurv0 : survFrom m 0 = 0 := by cases m <;> simp [survFrom]
          rw [hsurv0]
          exact finExp_nonneg (fun _ _ => by split_ifs <;> norm_num)
        · exact ih H (t₀ + 1) r' (by omega) h0
      have hih0 := hih_any r₀
      have hih1 := hih_any (r₀ + 2 ^ t₀)
      let d := (D_qb 3 1 X t₀ (r₀ : ℤ)).natAbs
      have hd1 : 1 ≤ d := Int.natAbs_pos.mpr hD0
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hsurv_step : survFrom (m + 1) d = (survFrom m d' + survFrom m (d' + 2)) / 2 := by
        rw [hd']; rfl
      have hpm : ((D_qb 3 1 X (t₀ + 1) (r₀ : ℤ)).natAbs = d' ∧
                  (D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ)).natAbs = d' + 2) ∨
                 ((D_qb 3 1 X (t₀ + 1) (r₀ : ℤ)).natAbs = d' + 2 ∧
                  (D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ)).natAbs = d') := by
        have hD := D_qb 3 1 X t₀ (r₀ : ℤ)
        rcases hstep.2 hpar with ⟨hΔ0, hΔ1⟩ | ⟨hΔ0, hΔ1⟩
        · have heq0 : D_qb 3 1 X (t₀ + 1) (r₀ : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) + 1 := by linarith
          have heq1 : D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) - 1 := by
            rw [hD1_eq]; linarith
          rw [heq0, heq1]
          rcases lt_or_gt_of_ne hD0 with hneg | hpos
          · left; dsimp only [d] at hd'; omega
          · right; dsimp only [d] at hd'; omega
        · have heq0 : D_qb 3 1 X (t₀ + 1) (r₀ : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) - 1 := by linarith
          have heq1 : D_qb 3 1 X (t₀ + 1) ((r₀ + 2 ^ t₀ : ℕ) : ℤ) = D_qb 3 1 X t₀ (r₀ : ℤ) + 1 := by
            rw [hD1_eq]; linarith
          rw [heq0, heq1]
          rcases lt_or_gt_of_ne hD0 with hneg | hpos
          · right; dsimp only [d] at hd'; omega
          · left; dsimp only [d] at hd'; omega
      change survFrom (m + 1) d ≤ _
      rw [hsurv_step]
      rcases hpm with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0] at hih0; rw [h1] at hih1; linarith
      · rw [h0] at hih0; rw [h1] at hih1; linarith

/-- Unconditional lower bound of Theorem 2: `1 / √(2*(L+1)) ≤ 1 - c_plus δ L` for ALL `L ≥ 1, δ ≠ 0`! -/
private lemma one_sub_c_plus_lb (L : ℕ) (hL : 1 ≤ L) : ∀ (δ : ℤ), δ ≠ 0 →
    1 / Real.sqrt (2 * (L + 1 : ℝ)) ≤ 1 - c_plus δ L := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  -- Induct on v₂(δ) = δ.natAbs.factorization 2!
  have hmain : ∀ (v : ℕ) (L : ℕ), 1 ≤ L → ∀ (δ : ℤ), δ ≠ 0 → δ.natAbs.factorization 2 = v →
      1 / Real.sqrt (2 * (L + 1 : ℝ)) ≤ 1 - c_plus δ L := by
    intro v
    induction v with
    | zero =>
      intro L hL δ hδ hv0
      have hδ_odd : δ % 2 = 1 := by
        by_contra hnot
        have h2 : 2 ∣ δ.natAbs := by omega
        have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (Int.natAbs_ne_zero.mpr hδ) h2
        omega
      -- Every r has D(1) = ±1, so finProb L (surv) ≥ survFrom (L - 1) 1 ≥ 1 / √(2*(L+1))!
      have hsurv_le : finProb L (fun r =>
          ∀ s ∈ Finset.Icc 1 L, D_qb 3 1 δ s (r : ℤ) ≠ 0) ≤ 1 - c_plus δ L := by
        unfold c_plus
        rw [c_qb_eq_finExp]
        have h1 : (1 : ℝ) - finExp L (fun r => if coalPred_qb 3 1 δ L (r : ℤ) then 1 else 0) =
            finProb L (fun r => ¬ coalPred_qb 3 1 δ L (r : ℤ)) := by
          unfold finProb
          rw [← finExp_const L 1]
          unfold finExp; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hc : coalPred_qb 3 1 δ L (r : ℤ) <;> simp only [hc, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> norm_num
        rw [h1]
        exact finProb_mono fun r _ hsurv hcoal =>
          hsurv L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩) (by unfold D_qb; rw [hcoal.1]; omega)
      have hsurv_ge : survFrom (L - 1) 1 ≤ finProb L (fun r =>
          ∀ s ∈ Finset.Icc 1 L, D_qb 3 1 δ s (r : ℤ) ≠ 0) := by
        rw [finProb_split (t := 1) hL]
        simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hD1 : ∀ r₀ : ℕ, (D_qb 3 1 δ 1 (r₀ : ℤ)).natAbs = 1 := by
          intro r₀
          unfold D_qb K_qb
          simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
          by_cases hr0 : (r₀ : ℤ) % 2 = 0
          · have h1 : ¬ (((r₀ : ℤ) + δ) % 2 = 0) := by omega
            simp only [hr0, h1, ↓reduceIte]; rfl
          · have h1 : ((r₀ : ℤ) + δ) % 2 = 0 := by omega
            simp only [hr0, h1, ↓reduceIte]; rfl
        have h0 := surv_lb_from δ (L - 1) L 1 0 (by omega) (Int.natAbs_ne_zero.mp (by rw [hD1 0]; omega))
        have h1 := surv_lb_from δ (L - 1) L 1 1 (by omega) (Int.natAbs_ne_zero.mp (by rw [hD1 1]; omega))
        rw [hD1 0, Nat.add_sub_cancel' hL] at h0
        rw [hD1 1, Nat.add_sub_cancel' hL] at h1
        simp only [pow_one, zero_add] at h0 h1
        linarith
      have hge := survFrom_one_ge (L - 1)
      rw [Nat.sub_add_cancel hL] at hge
      exact hge.trans (hsurv_ge.trans hsurv_le)
    | succ v ih =>
      intro L hL δ hδ hv
      have h2dvd : 2 ∣ δ.natAbs := by
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hδ)).mpr (by omega : 1 ≤ δ.natAbs.factorization 2)
        simpa using this
      have hδ_ev : δ % 2 = 0 := by omega
      have hδ2_ne : δ / 2 ≠ 0 := by omega
      have hδ2_v : (δ / 2).natAbs.factorization 2 = v := by
        have habs : δ.natAbs = 2 * (δ / 2).natAbs := by omega
        rw [habs, Nat.factorization_mul (by omega) (Int.natAbs_ne_zero.mpr hδ2_ne),
          Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hv
        omega
      by_cases hL1 : L = 1
      · subst hL1
        have hc0 : c_plus δ 1 = 0 := by
          unfold c_plus c_qb
          have hempty : (Finset.range (2 ^ 1)).filter (fun r : ℕ => coalPred_qb 3 1 δ 1 (r : ℤ)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _ hcoal
            have hT := hcoal.2
            simp only [Function.iterate_one, T_qb] at hT
            by_cases hr : (r : ℤ) % 2 = 0
            · have hr' : ((r : ℤ) + δ) % 2 = 0 := by omega
              simp only [hr, hr', ↓reduceIte] at hT; omega
            · have hr' : ¬ (((r : ℤ) + δ) % 2 = 0) := by omega
              simp only [hr, hr', ↓reduceIte] at hT; omega
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [hc0, sub_zero]
        rw [div_le_one (by positivity)]
        exact Real.one_le_sqrt.mpr (by norm_num)
      · have hL2 : 2 ≤ L := by omega
        unfold c_plus
        rw [c_qb_firstReturn_decomp hq3 hb1 δ hL]
        have hret1 : ∀ r : ℕ, hasFirstReturn 3 1 δ L r ∧ firstReturn 3 1 δ L r = 1 := by
          intro r
          have hK1 : K_qb 3 1 1 ((r : ℤ) + δ) = K_qb 3 1 1 (r : ℤ) := by
            unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
            have hmod : ((r : ℤ) + δ) % 2 = 0 ↔ (r : ℤ) % 2 = 0 := by omega
            by_cases hr : (r : ℤ) % 2 = 0
            · simp only [hr, hmod.mpr hr, ↓reduceIte]
            · have hnr : ¬ (((r : ℤ) + δ) % 2 = 0) := fun h => hr (hmod.mp h)
              simp only [hr, hnr, ↓reduceIte]
          have hmem : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
          refine ⟨⟨1, hmem, hK1⟩, le_antisymm (firstReturn_le_of_mem hmem hK1) ?_⟩
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn ⟨1, hmem, hK1⟩)).1).1
        have hX1_bound : ∀ r : ℕ, r < 2 ^ L →
            c_qb 3 1 ((T_qb 3 1)^[1] ((r : ℤ) + δ) - (T_qb 3 1)^[1] (r : ℤ)) (L - 1) ≤
            1 - 1 / Real.sqrt (2 * (L + 1 : ℝ)) := by
          intro r _
          let X1 := (T_qb 3 1)^[1] ((r : ℤ) + δ) - (T_qb 3 1)^[1] (r : ℤ)
          have hX1_cases : X1 = δ / 2 ∨ X1 = 3 * (δ / 2) := by
            dsimp only [X1]; simp only [Function.iterate_one, T_qb]
            by_cases hr : (r : ℤ) % 2 = 0
            · have hr' : ((r : ℤ) + δ) % 2 = 0 := by omega
              simp only [hr, hr', ↓reduceIte]; left; omega
            · have hr' : ¬ (((r : ℤ) + δ) % 2 = 0) := by omega
              simp only [hr, hr', ↓reduceIte]; right; omega
          have hX1_ne : X1 ≠ 0 := by rcases hX1_cases with h | h <;> omega
          have hX1_v : X1.natAbs.factorization 2 = v := by
            rcases hX1_cases with h | h
            · rw [h]; exact hδ2_v
            · rw [h, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by rfl,
                Nat.factorization_mul (by omega) (Int.natAbs_ne_zero.mpr hδ2_ne),
                Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (2 ∣ 3)),
                zero_add]
              exact hδ2_v
          have hih := ih (L - 1) (by omega) X1 hX1_ne hX1_v
          have hsqrt : 1 / Real.sqrt (2 * (L + 1 : ℝ)) ≤ 1 / Real.sqrt (2 * ((L - 1 : ℕ) + 1 : ℝ)) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            apply Real.sqrt_le_sqrt
            rw [Nat.cast_sub hL, Nat.cast_one]; linarith
          unfold c_plus at hih
          linarith
        have hle : finExp L (fun r =>
              if hasFirstReturn 3 1 δ L r then
                let t := firstReturn 3 1 δ L r
                let X1 := (T_qb 3 1)^[t] ((r : ℤ) + δ) - (T_qb 3 1)^[t] (r : ℤ)
                c_qb 3 1 X1 (L - t)
              else 0) ≤ 1 - 1 / Real.sqrt (2 * (L + 1 : ℝ)) := by
          calc _ ≤ finExp L (fun _ => 1 - 1 / Real.sqrt (2 * (L + 1 : ℝ))) := by
                refine finExp_mono fun r hr => ?_
                have hr1 := hret1 r
                simp only [hr1.1, hr1.2, ↓reduceIte]
                exact hX1_bound r hr
            _ = 1 - 1 / Real.sqrt (2 * (L + 1 : ℝ)) := finExp_const L _
        linarith
  intro δ hδ
  exact hmain (δ.natAbs.factorization 2) L hL δ hδ rfl

/-- Exact valuation descent for `T_plus`: `m` matching parity bits iff `2^m ∣ (y - x)`! -/
private lemma valuation_descent_T_plus (m : ℕ) : ∀ x y : ℤ,
    (∀ j < m, (T_plus^[j] y) % 2 = (T_plus^[j] x) % 2) ↔ (2 : ℤ) ^ m ∣ (y - x) := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    constructor
    · intro h
      have h0 : y % 2 = x % 2 := by simpa using h 0 (by omega)
      have hshift : ∀ j < m, (T_plus^[j] (T_plus y)) % 2 = (T_plus^[j] (T_plus x)) % 2 := by
        intro j hj
        have := h (j + 1) (by omega)
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this
      have hdvd_next : (2 : ℤ) ^ m ∣ (T_plus y - T_plus x) := (ih (T_plus x) (T_plus y)).mp hshift
      have hdiff_step : (y % 2 = 0 → T_plus y - T_plus x = (y - x) / 2) ∧
          (y % 2 = 1 → T_plus y - T_plus x = 3 * ((y - x) / 2)) := by
        constructor
        · intro hy0
          have hx0 : x % 2 = 0 := by omega
          unfold T_plus T_qb; simp only [hy0, hx0, ↓reduceIte]; omega
        · intro hy1
          have hy0 : ¬ (y % 2 = 0) := by omega
          have hx0 : ¬ (x % 2 = 0) := by omega
          unfold T_plus T_qb; simp only [hy0, hx0, ↓reduceIte]; omega
      have h2yx : y - x = 2 * ((y - x) / 2) := by omega
      rcases Int.emod_two_eq_zero_or_one y with hy0 | hy1
      · rw [hdiff_step.1 hy0] at hdvd_next
        obtain ⟨c, hc⟩ := hdvd_next
        refine ⟨c, ?_⟩; rw [h2yx, hc, pow_succ']; ring
      · rw [hdiff_step.2 hy1] at hdvd_next
        have hcop : Nat.Coprime (2 ^ m) 3 := (Nat.coprime_two_left.mpr (by decide)).pow_left m
        have hdvd_nat : 2 ^ m ∣ (3 * ((y - x) / 2).natAbs) := by
          have h1 := Int.natCast_dvd.mp (by exact_mod_cast hdvd_next : ((2 ^ m : ℕ) : ℤ) ∣ 3 * ((y - x) / 2))
          simpa [Int.natAbs_mul] using h1
        have hnat := hcop.dvd_of_dvd_mul_left hdvd_nat
        have hdvd_half : (2 : ℤ) ^ m ∣ ((y - x) / 2) :=
          by exact_mod_cast (Int.natCast_dvd.mpr hnat)
        obtain ⟨c, hc⟩ := hdvd_half
        refine ⟨c, ?_⟩; rw [h2yx, hc, pow_succ']; ring
    · intro hdvd j hj
      have h2 : (2 : ℤ) ∣ (y - x) := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
      have h0 : y % 2 = x % 2 := by omega
      cases j with
      | zero => simpa using h0
      | succ j =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hdvd_half : (2 : ℤ) ^ m ∣ ((y - x) / 2) := by
          obtain ⟨c, hc⟩ := hdvd
          have h2yx : y - x = 2 * ((y - x) / 2) := by omega
          rw [pow_succ', mul_assoc, h2yx] at hc
          exact ⟨c, mul_left_cancel₀ (by norm_num) hc⟩
        have hdvd_next : (2 : ℤ) ^ m ∣ (T_plus y - T_plus x) := by
          rcases Int.emod_two_eq_zero_or_one y with hy0 | hy1
          · have hx0 : x % 2 = 0 := by omega
            have hT : T_plus y - T_plus x = (y - x) / 2 := by
              unfold T_plus T_qb; simp only [hy0, hx0, ↓reduceIte]; omega
            rwa [hT]
          · have hy0 : ¬ (y % 2 = 0) := by omega
            have hx0 : ¬ (x % 2 = 0) := by omega
            have hT : T_plus y - T_plus x = 3 * ((y - x) / 2) := by
              unfold T_plus T_qb; simp only [hy0, hx0, ↓reduceIte]; omega
            rw [hT]; exact dvd_mul_of_dvd_right hdvd_half 3
        exact (ih (T_plus x) (T_plus y)).mpr hdvd_next j (by omega)

/-- Jump indicator at step `s` for `T_plus`. -/
private def isJump3 (X : ℤ) (s : ℕ) (r : ℕ) : Prop :=
  (T_plus^[s] ((r : ℤ) + X)) % 2 ≠ (T_plus^[s] (r : ℤ)) % 2

private instance (X : ℤ) (s r : ℕ) : Decidable (isJump3 X s r) := by
  unfold isJump3; infer_instance

/-- Number of jump steps strictly before time `t`. -/
private def jumpCount3 (X : ℤ) (t : ℕ) (r : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => isJump3 X s r)).card

private lemma isJump3_modEq (X : ℤ) (s : ℕ) {r₁ r₂ : ℕ} (hmod : r₁ % 2 ^ s = r₂ % 2 ^ s) :
    isJump3 X s r₁ ↔ isJump3 X s r₂ := by
  have hshift : ∀ (k a : ℤ), ((T_plus^[s] (2 ^ s * k + a + X)) % 2 ≠ (T_plus^[s] (2 ^ s * k + a)) % 2) ↔
      ((T_plus^[s] (a + X)) % 2 ≠ (T_plus^[s] a) % 2) := by
    intro k a
    have hadd : (2 : ℤ) ^ s * k + a + X = 2 ^ s * k + (a + X) := by ring
    rw [hadd, (T_plus_iterate_linear s k (a + X)).2, (T_plus_iterate_linear s k a).2]
    have h3odd : ∀ n : ℕ, ((3 : ℤ) ^ n) % 2 = 1 := fun n =>
      Int.odd_iff.mp (Odd.pow (a := (3 : ℤ)) ⟨1, by ring⟩)
    have h1 : ((3 : ℤ) ^ K_plus s (a + X) * k) % 2 = k % 2 := by
      rw [Int.mul_emod, h3odd, one_mul, Int.emod_emod]
    have h2 : ((3 : ℤ) ^ K_plus s a * k) % 2 = k % 2 := by
      rw [Int.mul_emod, h3odd, one_mul, Int.emod_emod]
    have hL : ((3 : ℤ) ^ K_plus s (a + X) * k + T_plus^[s] (a + X)) % 2 =
        (k % 2 + (T_plus^[s] (a + X)) % 2) % 2 := by rw [Int.add_emod, h1]
    have hR : ((3 : ℤ) ^ K_plus s a * k + T_plus^[s] a) % 2 =
        (k % 2 + (T_plus^[s] a) % 2) % 2 := by rw [Int.add_emod, h2]
    rw [hL, hR]
    omega
  unfold isJump3
  have h1 : (r₁ : ℤ) = 2 ^ s * ((r₁ / 2 ^ s : ℕ) : ℤ) + ((r₁ % 2 ^ s : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod r₁ (2 ^ s)).symm
  have h2 : (r₂ : ℤ) = 2 ^ s * ((r₂ / 2 ^ s : ℕ) : ℤ) + ((r₁ % 2 ^ s : ℕ) : ℤ) := by
    rw [hmod]; exact_mod_cast (Nat.div_add_mod r₂ (2 ^ s)).symm
  rw [h1, h2, hshift, hshift]

private lemma jumpCount3_succ (X : ℤ) (t r : ℕ) :
    jumpCount3 X (t + 1) r = jumpCount3 X t r + if isJump3 X t r then 1 else 0 := by
  unfold jumpCount3
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma jumpCount3_mono (X : ℤ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (r : ℕ) :
    jumpCount3 X t₁ r ≤ jumpCount3 X t₂ r := by
  unfold jumpCount3
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ht))

private lemma jumpCount3_le (X : ℤ) (t r : ℕ) : jumpCount3 X t r ≤ t := by
  unfold jumpCount3
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range t)

private lemma jumpCount3_modEq (X : ℤ) (t : ℕ) {r₁ r₂ : ℕ} (hmod : r₁ % 2 ^ t = r₂ % 2 ^ t) :
    jumpCount3 X t r₁ = jumpCount3 X t r₂ := by
  unfold jumpCount3
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hs, hj⟩ <;> refine ⟨hs, ?_⟩
  · have hms : r₁ % 2 ^ s = r₂ % 2 ^ s := by
      rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 hs.le),
        ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 hs.le), hmod]
    exact (isJump3_modEq X s hms).mp hj
  · have hms : r₁ % 2 ^ s = r₂ % 2 ^ s := by
      rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 hs.le),
        ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 hs.le), hmod]
    exact (isJump3_modEq X s hms).mpr hj

/-- Arrival at height `d` on the `k`-th jump before any return to `0`, within horizon `H`. -/
private def arrivedAt3 (X : ℤ) (H k d : ℕ) (r : ℕ) : Prop :=
  ∃ t ∈ Finset.Icc 1 H, jumpCount3 X t r = k ∧ isJump3 X (t - 1) r ∧
    (D_qb 3 1 X t (r : ℤ)).natAbs = d ∧ ∀ s ∈ Finset.Ico 1 t, D_qb 3 1 X s (r : ℤ) ≠ 0

private noncomputable def waitSet3 (X : ℤ) (H k : ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.Ico 1 H).filter (fun s => jumpCount3 X s r = k ∧ ∀ j ∈ Finset.Icc 1 s, D_qb 3 1 X j (r : ℤ) ≠ 0)

private lemma mem_waitSet3 {X : ℤ} {H k r s : ℕ} :
    s ∈ waitSet3 X H k r ↔
      s ∈ Finset.Ico 1 H ∧ jumpCount3 X s r = k ∧ ∀ j ∈ Finset.Icc 1 s, D_qb 3 1 X j (r : ℤ) ≠ 0 := by
  unfold waitSet3; simp only [Finset.mem_filter]

private noncomputable def waitLen3 (X : ℤ) (H k : ℕ) (r : ℕ) : ℕ :=
  (waitSet3 X H k r).card

private lemma arrivedAt3_unique_t {X : ℤ} {k r t₁ t₂ : ℕ}
    (ht1 : 1 ≤ t₁) (hk1 : jumpCount3 X t₁ r = k) (hj1 : isJump3 X (t₁ - 1) r)
    (ht2 : 1 ≤ t₂) (hk2 : jumpCount3 X t₂ r = k) (hj2 : isJump3 X (t₂ - 1) r) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : t₁ ≤ t₂ - 1 := by omega
    have h1 := jumpCount3_mono X hle r
    have h2 : jumpCount3 X t₂ r = jumpCount3 X (t₂ - 1) r + 1 := by
      have := jumpCount3_succ X (t₂ - 1) r
      rw [Nat.sub_add_cancel ht2] at this
      simp only [hj2, ↓reduceIte] at this; exact this
    omega
  · have hle : t₂ ≤ t₁ - 1 := by omega
    have h1 := jumpCount3_mono X hle r
    have h2 : jumpCount3 X t₁ r = jumpCount3 X (t₁ - 1) r + 1 := by
      have := jumpCount3_succ X (t₁ - 1) r
      rw [Nat.sub_add_cancel ht1] at this
      simp only [hj1, ↓reduceIte] at this; exact this
    omega

private lemma D_qb_const_on_no_jump (X : ℤ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (r : ℕ)
    (hno : ∀ s ∈ Finset.Ico t₁ t₂, ¬ isJump3 X s r) :
    D_qb 3 1 X t₂ (r : ℤ) = D_qb 3 1 X t₁ (r : ℤ) := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hprev := ih (fun s hs => hno s (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, by have := (Finset.mem_Ico.mp hs).2; omega⟩))
    have hnj : ¬ isJump3 X m r := hno m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
    unfold isJump3 at hnj
    push Not at hnj
    have hbit : isOddBit (T_plus^[m] ((r : ℤ) + X)) = isOddBit (T_plus^[m] (r : ℤ)) := by
      unfold isOddBit; rw [hnj]
    unfold D_qb at hprev ⊢
    rw [K_qb_succ, K_qb_succ]
    change (K_qb 3 1 m ((r : ℤ) + X) + isOddBit (T_plus^[m] ((r : ℤ) + X)) : ℤ) -
        (K_qb 3 1 m (r : ℤ) + isOddBit (T_plus^[m] (r : ℤ)) : ℤ) = _
    rw [hbit]; linarith

private lemma arrivedAt3_prob_le_q_kill {X : ℤ} (hX : X % 2 = 1) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (H d : ℕ), 1 ≤ d → finProb H (arrivedAt3 X H k d) ≤ q_kill k d := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro H d _
      have hj0 : ∀ r : ℕ, isJump3 X 0 r := by
        intro r; unfold isJump3; simp only [Function.iterate_zero, id_eq]; omega
      have hD1 : ∀ r : ℕ, (D_qb 3 1 X 1 (r : ℤ)).natAbs = 1 := by
        intro r; unfold D_qb K_qb
        simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
        by_cases hr : (r : ℤ) % 2 = 0
        · have h1 : ¬ (((r : ℤ) + X) % 2 = 0) := by omega
          simp only [hr, h1, ↓reduceIte]; rfl
        · have h1 : ((r : ℤ) + X) % 2 = 0 := by omega
          simp only [hr, h1, ↓reduceIte]; rfl
      by_cases hd1 : d = 1
      · subst hd1
        unfold q_kill; simp only [↓reduceIte]
        unfold finProb
        exact (finExp_mono (fun _ _ => by split_ifs <;> norm_num)).trans_eq (finExp_const H 1)
      · unfold q_kill; simp only [hd1, ↓reduceIte]
        unfold finProb
        have hzero : ∀ r : ℕ, ¬ arrivedAt3 X H 1 d r := by
          rintro r ⟨t, ht, hct, hjt, hdt, _⟩
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hjc1 : jumpCount3 X 1 r = 1 := by
            rw [jumpCount3_succ]; simp only [hj0 r, ↓reduceIte]; rfl
          have hteq : t = 1 := arrivedAt3_unique_t ht1 hct hjt le_rfl hjc1 (hj0 r)
          subst hteq
          rw [hD1 r] at hdt; exact hd1 hdt.symm
        have hfn : (fun r : ℕ => if arrivedAt3 X H 1 d r then (1 : ℝ) else 0) = (fun _ => 0) :=
          funext fun r => by simp only [hzero r, ↓reduceIte]
        rw [hfn, finExp_const]
    | succ k =>
      intro H d hd1
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      -- Partition arrivedAt3 X H (k + 2) (d' + 1) by s = t - 1 ∈ Icc 1 (H - 1)!
      let sl : ℕ → ℕ → Prop := fun s r =>
        jumpCount3 X s r = k + 1 ∧ isJump3 X s r ∧
        (∀ j ∈ Finset.Icc 1 s, D_qb 3 1 X j (r : ℤ) ≠ 0) ∧
        (D_qb 3 1 X (s + 1) (r : ℤ)).natAbs = d' + 1
      have hdecomp : finProb H (arrivedAt3 X H (k + 2) (d' + 1)) =
          ∑ s ∈ Finset.Ico 1 H, finProb H (sl s) := by
        unfold finProb
        rw [← finExp_sum]
        refine congrArg (finExp H) (funext fun r => ?_)
        by_cases ha : arrivedAt3 X H (k + 2) (d' + 1) r
        · simp only [ha, ↓reduceIte]
          rcases ha with ⟨t, ht, hct, hjt, hdt, hno0⟩
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
          have ht2 : 2 ≤ t := by
            have := jumpCount3_le X t r; omega
          have hs_mem : t - 1 ∈ Finset.Ico 1 H := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hsl_t : sl (t - 1) r := by
            have hcs : jumpCount3 X (t - 1) r = k + 1 := by
              have := jumpCount3_succ X (t - 1) r
              rw [Nat.sub_add_cancel ht1] at this
              simp only [hjt, ↓reduceIte] at this; omega
            refine ⟨hcs, hjt, fun j hj => hno0 j (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩), ?_⟩
            rw [Nat.sub_add_cancel ht1]; exact hdt
          symm
          rw [Finset.sum_eq_single (t - 1)]
          · simp only [hsl_t, ↓reduceIte]
          · intro s hs hne
            have hnot : ¬ sl s r := by
              intro hsl
              have hcs1 : jumpCount3 X (s + 1) r = k + 2 := by
                rw [jumpCount3_succ]; simp only [hsl.2.1, ↓reduceIte]; omega
              have heq := arrivedAt3_unique_t (by omega : 1 ≤ s + 1) hcs1 (by simpa using hsl.2.1) ht1 hct hjt
              omega
            simp only [hnot, ↓reduceIte]
          · intro hnot; exact False.elim (hnot hs_mem)
        · simp only [ha, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun s hs => ?_
          have hnot : ¬ sl s r := by
            intro hsl
            apply ha
            have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
            have hsH : s < H := (Finset.mem_Ico.mp hs).2
            refine ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by simpa using hsl.2.1, hsl.2.2.2, ?_⟩
            · rw [jumpCount3_succ]; simp only [hsl.2.1, ↓reduceIte]; omega
            · intro j hj; exact hsl.2.2.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)
          simp only [hnot, ↓reduceIte]
      -- For each s ∈ Ico 1 H, condition on r₀ mod 2^s: on the jump cylinder, D(s+1) lands at |D(s)| ± 1 equally!
      let pre : ℕ → ℕ → ℕ → Prop := fun s d0 r =>
        jumpCount3 X s r = k + 1 ∧ isJump3 X s r ∧
        (∀ j ∈ Finset.Icc 1 s, D_qb 3 1 X j (r : ℤ) ≠ 0) ∧
        (D_qb 3 1 X s (r : ℤ)).natAbs = d0
      have hsl_step : ∀ s ∈ Finset.Ico 1 H,
          finProb H (sl s) ≤
            (if d' = 0 then 0 else finProb H (pre s d') / 2) + finProb H (pre s (d' + 2)) / 2 := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have hsH : s < H := (Finset.mem_Ico.mp hs).2
        rw [finProb_split (t := s) (by omega), finProb_split (t := s) (by omega), finProb_split (t := s) (by omega)]
        have hrew : ((if d' = 0 then (0 : ℝ) else
              (((2 ^ s : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ s),
                finProb (H - s) (fun u => pre s d' (r₀ + 2 ^ s * u))) / 2) +
            (((2 ^ s : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ s),
              finProb (H - s) (fun u => pre s (d' + 2) (r₀ + 2 ^ s * u))) / 2) =
            ((2 ^ s : ℝ))⁻¹ * ∑ r₀ ∈ Finset.range (2 ^ s),
              ((if d' = 0 then 0 else finProb (H - s) (fun u => pre s d' (r₀ + 2 ^ s * u)) / 2) +
               finProb (H - s) (fun u => pre s (d' + 2) (r₀ + 2 ^ s * u)) / 2) := by
          split_ifs <;> simp only [Finset.sum_add_distrib, ← Finset.sum_div, zero_add] <;> ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ => ?_) (by positivity)
        have hpre_inv : ∀ (d0 u : ℕ), pre s d0 (r₀ + 2 ^ s * u) ↔ pre s d0 r₀ := by
          intro d0 u
          have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
          have hjc := jumpCount3_modEq X s hms
          have hisj := isJump3_modEq X s hms
          have hDs := D_qb_modEq_nat hq3 hb1 X s hms
          have hall_D : ∀ j ≤ s, D_qb 3 1 X j ((r₀ + 2 ^ s * u : ℕ) : ℤ) = D_qb 3 1 X j (r₀ : ℤ) := by
            intro j hj
            have hmj : (r₀ + 2 ^ s * u) % 2 ^ j = r₀ % 2 ^ j := by
              rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj),
                ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 hj), hms]
            exact D_qb_modEq_nat hq3 hb1 X j hmj
          dsimp only [pre]
          rw [hjc, hisj, hDs]
          constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, fun j hj => ?_, h4⟩
          · rw [← hall_D j (Finset.mem_Icc.mp hj).2]; exact h3 j hj
          · rw [hall_D j (Finset.mem_Icc.mp hj).2]; exact h3 j hj
        by_cases hbase : jumpCount3 X s r₀ = k + 1 ∧ isJump3 X s r₀ ∧
            ∀ j ∈ Finset.Icc 1 s, D_qb 3 1 X j (r₀ : ℤ) ≠ 0
        · have hDne : D_qb 3 1 X s (r₀ : ℤ) ≠ 0 := hbase.2.2 s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩)
          have hstep := previsible_lazy_ssrw_step hq3 hb1 X s (r₀ : ℤ)
          dsimp only at hstep
          have hpar_ne : ((T_qb 3 1)^[s] (r₀ : ℤ)) % 2 ≠ ((T_qb 3 1)^[s] ((r₀ : ℤ) + X)) % 2 :=
            Ne.symm hbase.2.1
          have hDs1_const : ∀ (b : ℕ) (v : ℕ),
              D_qb 3 1 X (s + 1) ((r₀ + 2 ^ s * (b + 2 * v) : ℕ) : ℤ) =
              D_qb 3 1 X (s + 1) ((r₀ + 2 ^ s * b : ℕ) : ℤ) := by
            intro b v
            have hmod : (r₀ + 2 ^ s * (b + 2 * v)) % 2 ^ (s + 1) = (r₀ + 2 ^ s * b) % 2 ^ (s + 1) := by
              have : r₀ + 2 ^ s * (b + 2 * v) = (r₀ + 2 ^ s * b) + 2 ^ (s + 1) * v := by rw [pow_succ]; ring
              rw [this, Nat.add_mul_mod_self_left]
            exact D_qb_modEq_nat hq3 hb1 X (s + 1) hmod
          have hDt_shift : D_qb 3 1 X s (2 ^ s + (r₀ : ℤ)) = D_qb 3 1 X s (r₀ : ℤ) := by
            unfold D_qb
            have h1 := (T_qb_iterate_linear hq3 hb1 s 1 (r₀ : ℤ)).1
            have h2 := (T_qb_iterate_linear hq3 hb1 s 1 ((r₀ : ℤ) + X)).1
            rw [mul_one] at h1 h2
            have ha : (2 : ℤ) ^ s + (r₀ : ℤ) + X = 2 ^ s + ((r₀ : ℤ) + X) := by ring
            rw [ha, h1, h2]
          have hlhs_val : finProb (H - s) (fun u => sl s (r₀ + 2 ^ s * u)) =
              ((if (D_qb 3 1 X (s + 1) (r₀ : ℤ)).natAbs = d' + 1 then (1 : ℝ) else 0) +
               (if (D_qb 3 1 X (s + 1) (2 ^ s + (r₀ : ℤ))).natAbs = d' + 1 then (1 : ℝ) else 0)) / 2 := by
            rw [finProb_split (t := 1) (H := H - s) (by omega)]
            simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            have hbase_u : ∀ u : ℕ, sl s (r₀ + 2 ^ s * u) ↔
                (D_qb 3 1 X (s + 1) ((r₀ + 2 ^ s * u : ℕ) : ℤ)).natAbs = d' + 1 := by
              intro u
              have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
              have hall_D : ∀ j ≤ s, D_qb 3 1 X j ((r₀ + 2 ^ s * u : ℕ) : ℤ) = D_qb 3 1 X j (r₀ : ℤ) := by
                intro j hj
                have hmj : (r₀ + 2 ^ s * u) % 2 ^ j = r₀ % 2 ^ j := by
                  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj),
                    ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 hj), hms]
                exact D_qb_modEq_nat hq3 hb1 X j hmj
              dsimp only [sl]
              rw [jumpCount3_modEq X s hms, isJump3_modEq X s hms]
              constructor
              · intro h; exact h.2.2.2
              · intro h; refine ⟨hbase.1, hbase.2.1, fun j hj => ?_, h⟩
                rw [hall_D j (Finset.mem_Icc.mp hj).2]; exact hbase.2.2 j hj
            have h0 : finProb (H - s - 1) (fun u => sl s (r₀ + 2 ^ s * (2 * u))) =
                if (D_qb 3 1 X (s + 1) (r₀ : ℤ)).natAbs = d' + 1 then 1 else 0 := by
              refine (finProb_congr (Q := fun _ => (D_qb 3 1 X (s + 1) (r₀ : ℤ)).natAbs = d' + 1) fun u _ => ?_).trans (finProb_const _ _)
              have := hbase_u (0 + 2 * u); simp only [zero_add] at this
              rw [this]; have hc := hDs1_const 0 u; simp only [zero_add, mul_zero, add_zero] at hc; rw [hc]
            have h1 : finProb (H - s - 1) (fun u => sl s (r₀ + 2 ^ s * (1 + 2 * u))) =
                if (D_qb 3 1 X (s + 1) (2 ^ s + (r₀ : ℤ))).natAbs = d' + 1 then 1 else 0 := by
              refine (finProb_congr (Q := fun _ => (D_qb 3 1 X (s + 1) (2 ^ s + (r₀ : ℤ))).natAbs = d' + 1) fun u _ => ?_).trans (finProb_const _ _)
              rw [hbase_u, hDs1_const 1 u, mul_one]
              have hcast : ((r₀ + 2 ^ s : ℕ) : ℤ) = 2 ^ s + (r₀ : ℤ) := by push_cast; ring
              rw [hcast]
            rw [h0, h1]; ring
          rw [hlhs_val]
          have hrhs_val : ∀ d0 : ℕ,
              finProb (H - s) (fun u => pre s d0 (r₀ + 2 ^ s * u)) =
              if (D_qb 3 1 X s (r₀ : ℤ)).natAbs = d0 then 1 else 0 := by
            intro d0
            refine (finProb_congr (Q := fun _ => (D_qb 3 1 X s (r₀ : ℤ)).natAbs = d0) fun u _ => ?_).trans (finProb_const _ _)
            rw [hpre_inv]; dsimp only [pre]; exact ⟨fun h => h.2.2.2, fun h => ⟨hbase.1, hbase.2.1, hbase.2.2, h⟩⟩
          rw [hrhs_val d', hrhs_val (d' + 2)]
          have hD_pm : ∀ z : ℤ, z ≠ 0 →
              ((z + 1).natAbs = d' + 1 → (z.natAbs = d' ∧ d' ≠ 0) ∨ z.natAbs = d' + 2) ∧
              ((z - 1).natAbs = d' + 1 → (z.natAbs = d' ∧ d' ≠ 0) ∨ z.natAbs = d' + 2) ∧
              ¬ ((z + 1).natAbs = d' + 1 ∧ (z - 1).natAbs = d' + 1) := by
            intro z hz
            rcases lt_or_gt_of_ne hz with hneg | hpos
            · refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
              · right; omega
              · left; omega
              · omega
            · refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
              · left; omega
              · right; omega
              · omega
          obtain ⟨hp1, hm1, hnotboth⟩ := hD_pm (D_qb 3 1 X s (r₀ : ℤ)) hDne
          rcases hstep.2 hpar_ne with ⟨hΔ0, hΔ1⟩ | ⟨hΔ0, hΔ1⟩
          · have hD0 : D_qb 3 1 X (s + 1) (r₀ : ℤ) = D_qb 3 1 X s (r₀ : ℤ) + 1 := by linarith
            have hD1 : D_qb 3 1 X (s + 1) (2 ^ s + (r₀ : ℤ)) = D_qb 3 1 X s (r₀ : ℤ) - 1 := by linarith
            rw [hD0, hD1]
            by_cases ha : (D_qb 3 1 X s (r₀ : ℤ) + 1).natAbs = d' + 1
            · have hb : ¬ ((D_qb 3 1 X s (r₀ : ℤ) - 1).natAbs = d' + 1) := fun hb => hnotboth ⟨ha, hb⟩
              simp only [ha, hb, ↓reduceIte, add_zero]
              rcases hp1 ha with ⟨heq, hne0⟩ | heq
              · simp only [hne0, heq, ↓reduceIte]; split_ifs <;> linarith
              · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
            · by_cases hb : (D_qb 3 1 X s (r₀ : ℤ) - 1).natAbs = d' + 1
              · simp only [ha, hb, ↓reduceIte, zero_add]
                rcases hm1 hb with ⟨heq, hne0⟩ | heq
                · simp only [hne0, heq, ↓reduceIte]; split_ifs <;> linarith
                · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
              · simp only [ha, hb, ↓reduceIte, add_zero, zero_div]
                split_ifs <;> norm_num
          · have hD0 : D_qb 3 1 X (s + 1) (r₀ : ℤ) = D_qb 3 1 X s (r₀ : ℤ) - 1 := by linarith
            have hD1 : D_qb 3 1 X (s + 1) (2 ^ s + (r₀ : ℤ)) = D_qb 3 1 X s (r₀ : ℤ) + 1 := by linarith
            rw [hD0, hD1]
            by_cases ha : (D_qb 3 1 X s (r₀ : ℤ) - 1).natAbs = d' + 1
            · have hb : ¬ ((D_qb 3 1 X s (r₀ : ℤ) + 1).natAbs = d' + 1) := fun hb => hnotboth ⟨hb, ha⟩
              simp only [ha, hb, ↓reduceIte, add_zero]
              rcases hm1 ha with ⟨heq, hne0⟩ | heq
              · simp only [hne0, heq, ↓reduceIte]; split_ifs <;> linarith
              · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
            · by_cases hb : (D_qb 3 1 X s (r₀ : ℤ) + 1).natAbs = d' + 1
              · simp only [ha, hb, ↓reduceIte, zero_add]
                rcases hp1 hb with ⟨heq, hne0⟩ | heq
                · simp only [hne0, heq, ↓reduceIte]; split_ifs <;> linarith
                · simp only [heq, ↓reduceIte]; split_ifs <;> linarith
              · simp only [ha, hb, ↓reduceIte, add_zero, zero_div]
                split_ifs <;> norm_num
        · have h0 : ∀ u : ℕ, ¬ sl s (r₀ + 2 ^ s * u) := by
            intro u hsl
            apply hbase
            have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
            refine ⟨by rw [← jumpCount3_modEq X s hms]; exact hsl.1,
              (isJump3_modEq X s hms).mp hsl.2.1, fun j hj => ?_⟩
            have hmj : (r₀ + 2 ^ s * u) % 2 ^ j = r₀ % 2 ^ j := by
              rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hj).2),
                ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hj).2), hms]
            rw [← D_qb_modEq_nat hq3 hb1 X j hmj]
            exact hsl.2.2.1 j hj
          rw [finProb_eq_zero (fun u _ => h0 u)]
          have hnn1 : 0 ≤ finProb (H - s) (fun u => pre s d' (r₀ + 2 ^ s * u)) :=
            finExp_nonneg (fun _ _ => by split_ifs <;> norm_num)
          have hnn2 : 0 ≤ finProb (H - s) (fun u => pre s (d' + 2) (r₀ + 2 ^ s * u)) :=
            finExp_nonneg (fun _ _ => by split_ifs <;> norm_num)
          split_ifs <;> linarith
      -- Sum pre s d0 over s ∈ Ico 1 H: pairwise disjoint AND each implies arrivedAt3 X H (k + 1) d0!
      have hpre_sum_le : ∀ d0 : ℕ, 1 ≤ d0 →
          ∑ s ∈ Finset.Ico 1 H, finProb H (pre s d0) ≤ finProb H (arrivedAt3 X H (k + 1) d0) := by
        intro d0 _
        unfold finProb
        rw [← finExp_sum]
        refine finExp_mono fun r _ => ?_
        by_cases hex : ∃ s ∈ Finset.Ico 1 H, pre s d0 r
        · rcases hex with ⟨s0, hs0, hpre0⟩
          have harr : arrivedAt3 X H (k + 1) d0 r := by
            -- Let t0 be the smallest t ≤ s0 with jumpCount3 X t r = k + 1!
            let Tset := (Finset.Icc 1 s0).filter (fun t => jumpCount3 X t r = k + 1)
            have hTne : Tset.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs0).1, le_rfl⟩, hpre0.1⟩⟩
            let t0 := Tset.min' hTne
            have ht0_mem : t0 ∈ Tset := Finset.min'_mem Tset hTne
            rcases Finset.mem_filter.mp ht0_mem with ⟨ht0_Icc, ht0_jc⟩
            have ht0_1 : 1 ≤ t0 := (Finset.mem_Icc.mp ht0_Icc).1
            have ht0_le : t0 ≤ s0 := (Finset.mem_Icc.mp ht0_Icc).2
            have ht0_jump : isJump3 X (t0 - 1) r := by
              by_contra hnj
              have hprev : jumpCount3 X (t0 - 1) r = k + 1 := by
                have := jumpCount3_succ X (t0 - 1) r
                rw [Nat.sub_add_cancel ht0_1] at this
                simp only [hnj, ↓reduceIte, add_zero] at this; omega
              by_cases ht01 : t0 = 1
              · rw [ht01] at hprev; simp [jumpCount3] at hprev
              · have hle := Finset.min'_le Tset (t0 - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩)
                have : t0 ≤ t0 - 1 := hle; omega
            have hno_jump : ∀ u ∈ Finset.Ico t0 s0, ¬ isJump3 X u r := by
              intro u hu hju
              have h1 := jumpCount3_mono X (Finset.mem_Ico.mp hu).1 r
              have h2 := jumpCount3_mono X (show u + 1 ≤ s0 by have := (Finset.mem_Ico.mp hu).2; omega) r
              have h3 := jumpCount3_succ X u r
              simp only [hju, ↓reduceIte] at h3
              have hps := hpre0.1
              omega
            have hDeq := D_qb_const_on_no_jump X ht0_le r hno_jump
            refine ⟨t0, Finset.mem_Icc.mpr ⟨ht0_1, by have := (Finset.mem_Ico.mp hs0).2; omega⟩,
              ht0_jc, ht0_jump, by rw [← hDeq]; exact hpre0.2.2.2, fun j hj => ?_⟩
            exact hpre0.2.2.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)
          simp only [harr, ↓reduceIte]
          rw [Finset.sum_eq_single s0]
          · simp only [hpre0, ↓reduceIte]; exact le_rfl
          · intro s hs hne
            have hnot : ¬ pre s d0 r := by
              intro hpres
              have hcs1 : jumpCount3 X (s + 1) r = k + 2 := by
                rw [jumpCount3_succ]; simp only [hpres.2.1, ↓reduceIte]; omega
              have hcs0 : jumpCount3 X (s0 + 1) r = k + 2 := by
                rw [jumpCount3_succ]; simp only [hpre0.2.1, ↓reduceIte]; omega
              have heq := arrivedAt3_unique_t (by omega : 1 ≤ s + 1) hcs1 (by simpa using hpres.2.1)
                (by omega : 1 ≤ s0 + 1) hcs0 (by simpa using hpre0.2.1)
              omega
            simp only [hnot, ↓reduceIte]
          · intro hnot; exact False.elim (hnot hs0)
        · push Not at hex
          have hsum0 : (∑ i ∈ Finset.Ico 1 H, if pre i d0 r then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun s hs => by simp only [hex s hs, ↓reduceIte]
          have hsum0' : (∑ i ∈ Finset.Ico 1 H, @ite ℝ (pre i d0 r) (Classical.propDecidable _) 1 0) = 0 :=
            Finset.sum_eq_zero fun s hs => by simp only [hex s hs, ↓reduceIte]
          rw [hsum0']
          split_ifs <;> norm_num
      -- Combine!
      rw [hdecomp]
      calc ∑ s ∈ Finset.Ico 1 H, finProb H (sl s)
          ≤ ∑ s ∈ Finset.Ico 1 H,
              ((if d' = 0 then (0 : ℝ) else finProb H (pre s d') / 2) + finProb H (pre s (d' + 2)) / 2) :=
            Finset.sum_le_sum hsl_step
        _ = (if d' = 0 then (0 : ℝ) else (∑ s ∈ Finset.Ico 1 H, finProb H (pre s d')) / 2) +
            (∑ s ∈ Finset.Ico 1 H, finProb H (pre s (d' + 2))) / 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]
            congr 1; split_ifs <;> [simp; rw [Finset.sum_div]]
        _ ≤ (q_kill (k + 1) d' / 2) + (q_kill (k + 1) (d' + 2) / 2) := by
            refine add_le_add ?_ (div_le_div_of_nonneg_right
              ((hpre_sum_le (d' + 2) (by omega)).trans (ih (by omega) H (d' + 2) (by omega))) (by norm_num))
            by_cases hd'0 : d' = 0
            · subst hd'0; simp only [↓reduceIte, q_kill_zero, zero_div, le_rfl]
            · simp only [hd'0, ↓reduceIte]
              exact div_le_div_of_nonneg_right
                ((hpre_sum_le d' (by omega)).trans (ih (by omega) H d' (by omega))) (by norm_num)
        _ = q_kill (k + 2) (d' + 1) := by
            change _ = (q_kill (k + 1) d' + q_kill (k + 1) (d' + 2)) / 2; ring

/-- Exact LTE wait-time bound on a single affine cylinder `u ↦ C * u + Δ₀` (`v₂(C) = e`). -/
private lemma lte_cylinder_wait_avg (M e : ℕ) (C Δ₀ : ℤ) (hC : C ≠ 0)
    (hv2 : C.natAbs.factorization 2 = e) :
    finExp M (fun u => (((Finset.range M).filter (fun m => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))).card : ℝ)) ≤
      (e : ℝ) + 2 := by
  -- Swap sum over m ∈ range M!
  have hswap : finExp M (fun u => (((Finset.range M).filter (fun m => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))).card : ℝ)) =
      ∑ m ∈ Finset.range M, finProb M (fun u => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀)) := by
    unfold finProb
    rw [← finExp_sum]
    refine congrArg (finExp M) (funext fun u => ?_)
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  rw [hswap]
  -- Bound each m ∈ range M by 1 if m ≤ e, and by (1/2)^(m - e) if e < m!
  have hterm : ∀ m ∈ Finset.range M,
      finProb M (fun u => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀)) ≤
      if m ≤ e then (1 : ℝ) else (1 / 2 : ℝ) ^ (m - e) := by
    intro m hm
    have hmM : m < M := Finset.mem_range.mp hm
    by_cases hle : m ≤ e
    · simp only [hle, ↓reduceIte]
      unfold finProb
      exact (finExp_mono (fun _ _ => by split_ifs <;> norm_num)).trans_eq (finExp_const M 1)
    · simp only [hle, ↓reduceIte]
      -- If two u₁, u₂ < 2^M both satisfy 2^m ∣ (C*u + Δ₀), then 2^(m - e) ∣ (u₁ - u₂)!
      let S : Finset ℕ := (Finset.range (2 ^ M)).filter (fun u : ℕ => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))
      have hcard_le : S.card ≤ 2 ^ (M - (m - e)) := by
        by_cases hSne : S.Nonempty
        · obtain ⟨u₀, hu₀⟩ := hSne
          have hu₀_dvd : (2 : ℤ) ^ m ∣ (C * (u₀ : ℤ) + Δ₀) := (Finset.mem_filter.mp hu₀).2
          have hC_factor : ∃ U : ℤ, Odd U ∧ C = (2 : ℤ) ^ e * U := by
            have hdvd : 2 ^ e ∣ C.natAbs := by rw [← hv2]; exact Nat.ordProj_dvd C.natAbs 2
            obtain ⟨u_nat, hu_nat⟩ := hdvd
            have hu_odd : u_nat % 2 = 1 := by
              by_contra hnot
              have h2u : 2 ∣ u_nat := Nat.dvd_of_mod_eq_zero (by omega)
              obtain ⟨u', rfl⟩ := h2u
              have h2e1 : 2 ^ (e + 1) ∣ C.natAbs := ⟨u', by rw [hu_nat, pow_succ]; ring⟩
              have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Int.natAbs_ne_zero.mpr hC)).mp h2e1
              omega
            rcases Int.natAbs_eq C with hpos | hneg
            · refine ⟨(u_nat : ℤ), ⟨(u_nat / 2 : ℕ), by omega⟩, ?_⟩
              rw [hpos, hu_nat]; push_cast; ring
            · refine ⟨-(u_nat : ℤ), ⟨-(u_nat / 2 : ℕ) - 1, by omega⟩, ?_⟩
              rw [hneg, hu_nat]; push_cast; ring
          obtain ⟨U, hU_odd, hCU⟩ := hC_factor
          have hsame_mod : ∀ u ∈ S, u % 2 ^ (m - e) = u₀ % 2 ^ (m - e) := by
            intro u hu
            have hu_dvd := (Finset.mem_filter.mp hu).2
            have hsub : (2 : ℤ) ^ m ∣ (C * ((u : ℤ) - (u₀ : ℤ))) := by
              have : C * ((u : ℤ) - (u₀ : ℤ)) = (C * (u : ℤ) + Δ₀) - (C * (u₀ : ℤ) + Δ₀) := by ring
              rw [this]; exact dvd_sub hu_dvd hu₀_dvd
            have hsplit : (2 : ℤ) ^ m = (2 : ℤ) ^ e * (2 : ℤ) ^ (m - e) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hsplit, hCU, mul_assoc] at hsub
            have h2me : (2 : ℤ) ^ (m - e) ∣ (U * ((u : ℤ) - (u₀ : ℤ))) :=
              (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ e ≠ 0)).mp hsub
            have hcop : Nat.Coprime (2 ^ (m - e)) U.natAbs := by
              have hU_nat_odd : U.natAbs % 2 = 1 := by obtain ⟨k, rfl⟩ := hU_odd; omega
              exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hU_nat_odd)).pow_left _
            have hdvd_nat : 2 ^ (m - e) ∣ (U.natAbs * ((u : ℤ) - (u₀ : ℤ)).natAbs) := by
              have h1 := Int.natCast_dvd.mp (by exact_mod_cast h2me : ((2 ^ (m - e) : ℕ) : ℤ) ∣ U * ((u : ℤ) - (u₀ : ℤ)))
              simpa [Int.natAbs_mul] using h1
            have hdvd_diff : (2 : ℤ) ^ (m - e) ∣ ((u : ℤ) - (u₀ : ℤ)) :=
              Int.natAbs_dvd.mp (Int.dvd_natAbs.mp (by exact_mod_cast hcop.dvd_of_dvd_mul_left hdvd_nat))
            have hmeq : ((u : ℤ) % (2 ^ (m - e) : ℤ)) = ((u₀ : ℤ) % (2 ^ (m - e) : ℤ)) := by
              obtain ⟨c, hc⟩ := hdvd_diff
              have : (u : ℤ) = (2 ^ (m - e) : ℤ) * c + (u₀ : ℤ) := by linarith
              rw [this, Int.mul_add_emod_self_left]
            exact_mod_cast hmeq
          -- Map u ∈ S injectively into range (2^(M - (m - e))) via u ↦ u / 2^(m - e)!
          have hinj : S.card ≤ (Finset.range (2 ^ (M - (m - e)))).card := by
            refine Finset.card_le_card_of_injOn (fun u => u / 2 ^ (m - e)) ?_ ?_
            · intro u hu
              have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
              rw [Finset.mem_coe, Finset.mem_range]
              have hpow : 2 ^ M = 2 ^ (m - e) * 2 ^ (M - (m - e)) := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              exact Nat.div_lt_of_lt_mul (by rwa [← hpow])
            · intro u₁ hu₁ u₂ hu₂ heq
              have h1 := Nat.div_add_mod u₁ (2 ^ (m - e))
              have h2 := Nat.div_add_mod u₂ (2 ^ (m - e))
              have hm1 := hsame_mod u₁ hu₁
              have hm2 := hsame_mod u₂ hu₂
              dsimp only at heq
              rw [← h1, ← h2, heq, hm1, hm2]
          simpa using hinj
        · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; exact Nat.zero_le _
      unfold finProb finExp
      have hcard_eq : (∑ r ∈ Finset.range (2 ^ M), if (2 : ℤ) ^ m ∣ (C * (r : ℤ) + Δ₀) then (1 : ℝ) else 0) =
          (S.card : ℝ) := by
        dsimp only [S]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      have hcard_r : (S.card : ℝ) ≤ (2 : ℝ) ^ (M - (m - e)) := by exact_mod_cast hcard_le
      have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (m - e) * (2 : ℝ) ^ (M - (m - e)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hcalc : ((2 : ℝ) ^ M)⁻¹ * (∑ r ∈ Finset.range (2 ^ M), if (2 : ℤ) ^ m ∣ (C * (r : ℤ) + Δ₀) then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ (m - e) := by
        rw [hcard_eq]
        calc ((2 : ℝ) ^ M)⁻¹ * (S.card : ℝ)
            ≤ ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ (M - (m - e)) := mul_le_mul_of_nonneg_left hcard_r (by positivity)
          _ = (1 / 2 : ℝ) ^ (m - e) := by
              rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_div, inv_pow]
      have hcongr : (∑ r ∈ Finset.range (2 ^ M),
          @ite ℝ ((2 : ℤ) ^ m ∣ (C * (r : ℤ) + Δ₀)) (Classical.propDecidable _) (1 : ℝ) 0) =
          (∑ r ∈ Finset.range (2 ^ M), if (2 : ℤ) ^ m ∣ (C * (r : ℤ) + Δ₀) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
      exact (congrArg (((2 : ℝ) ^ M)⁻¹ * ·) hcongr).trans_le hcalc
  calc ∑ m ∈ Finset.range M, finProb M (fun u => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))
      ≤ ∑ m ∈ Finset.range M, (if m ≤ e then (1 : ℝ) else (1 / 2 : ℝ) ^ (m - e)) :=
        Finset.sum_le_sum hterm
    _ ≤ (∑ _ ∈ Finset.range (e + 1), (1 : ℝ)) +
        (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1)) := by
        have hsplit : ∑ m ∈ Finset.range M, (if m ≤ e then (1 : ℝ) else (1 / 2 : ℝ) ^ (m - e)) =
            (∑ m ∈ (Finset.range M).filter (fun m => m ≤ e), (1 : ℝ)) +
            (∑ m ∈ (Finset.range M).filter (fun m => ¬ (m ≤ e)), (1 / 2 : ℝ) ^ (m - e)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m => m ≤ e)]
          congr 1
          · refine Finset.sum_congr rfl fun m hm => by simp only [(Finset.mem_filter.mp hm).2, ↓reduceIte]
          · refine Finset.sum_congr rfl fun m hm => by simp only [(Finset.mem_filter.mp hm).2, ↓reduceIte]
        rw [hsplit]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by norm_num)
          intro m hm; rw [Finset.mem_range]; have := (Finset.mem_filter.mp hm).2; omega
        · have hinj : ∑ m ∈ (Finset.range M).filter (fun m => ¬ (m ≤ e)), (1 / 2 : ℝ) ^ (m - e) =
              ∑ j ∈ ((Finset.range M).filter (fun m => ¬ (m ≤ e))).image (fun m => m - e - 1),
                (1 / 2 : ℝ) ^ (j + 1) := by
            refine Finset.sum_bij (fun m _ => m - e - 1) ?_ ?_ ?_ ?_
            · intro m hm; exact Finset.mem_image_of_mem _ hm
            · intro m₁ hm₁ m₂ hm₂ heq
              have h1 := (Finset.mem_filter.mp hm₁).2
              have h2 := (Finset.mem_filter.mp hm₂).2
              omega
            · intro j hj
              rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
              exact ⟨m, hm, rfl⟩
            · intro m hm
              have h1 := (Finset.mem_filter.mp hm).2
              congr 1; omega
          rw [hinj]
          refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
          have hmM := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          rw [Finset.mem_range]; omega
    _ ≤ ((e : ℝ) + 1) + 1 := by
        refine add_le_add (by simp) ?_
        have hgeom : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) =
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hgeom, geom_sum_eq (by norm_num)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
        have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ M := by ring
        rw [hrew]; linarith
    _ = (e : ℝ) + 2 := by ring

/-- Exact finite-horizon LTE wait-time expectation bound:
`𝔼_H[1_{arrivedAt3(k, d)} * waitLen3(k)] ≤ (e_lte d + 2) * q_kill k d`! -/
private lemma waitLen3_exp_le {X : ℤ} (hX : X % 2 = 1) {H k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    finExp H (fun r => if arrivedAt3 X H k d r then (waitLen3 X H k r : ℝ) else 0) ≤
      (e_lte d + 2 : ℝ) * q_kill k d := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  -- Partition arrivedAt3 X H k d over the unique arrival time t ∈ Icc 1 H!
  let atT : ℕ → ℕ → Prop := fun t r =>
    jumpCount3 X t r = k ∧ isJump3 X (t - 1) r ∧
    (D_qb 3 1 X t (r : ℤ)).natAbs = d ∧ ∀ s ∈ Finset.Ico 1 t, D_qb 3 1 X s (r : ℤ) ≠ 0
  have hpart : ∀ (f : ℕ → ℝ),
      finExp H (fun r => if arrivedAt3 X H k d r then f r else 0) =
      ∑ t ∈ Finset.Icc 1 H, finExp H (fun r => if atT t r then f r else 0) := by
    intro f
    rw [← finExp_sum]
    refine congrArg (finExp H) (funext fun r => ?_)
    by_cases ha : arrivedAt3 X H k d r
    · simp only [ha, ↓reduceIte]
      rcases ha with ⟨t0, ht0, h1, h2, h3, h4⟩
      symm
      rw [Finset.sum_eq_single t0]
      · have hat : atT t0 r := ⟨h1, h2, h3, h4⟩
        simp only [hat, ↓reduceIte]
      · intro t ht hne
        have hnot : ¬ atT t r := fun hat =>
          hne (arrivedAt3_unique_t (Finset.mem_Icc.mp ht).1 hat.1 hat.2.1 (Finset.mem_Icc.mp ht0).1 h1 h2)
        simp only [hnot, ↓reduceIte]
      · intro hnot; exact False.elim (hnot ht0)
    · simp only [ha, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      have hnot : ¬ atT t r := fun hat => ha ⟨t, ht, hat.1, hat.2.1, hat.2.2.1, hat.2.2.2⟩
      simp only [hnot, ↓reduceIte]
  have hslice_le : ∀ t ∈ Finset.Icc 1 H,
      finExp H (fun r => if atT t r then (waitLen3 X H k r : ℝ) else (0 : ℝ)) ≤
      ((e_lte d : ℝ) + 2) * finExp H (fun r => if atT t r then (1 : ℝ) else (0 : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htH : t ≤ H := (Finset.mem_Icc.mp ht).2
    rw [finExp_split htH, finExp_split htH]
    conv_rhs => rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ => ?_) (by positivity)
    -- atT t depends ONLY on r₀ mod 2^t!
    have hat_inv : ∀ u : ℕ, atT t (r₀ + 2 ^ t * u) ↔ atT t r₀ := by
      intro u
      have hmt : (r₀ + 2 ^ t * u) % 2 ^ t = r₀ % 2 ^ t := Nat.add_mul_mod_self_left _ _ _
      have hmt1 : (r₀ + 2 ^ t * u) % 2 ^ (t - 1) = r₀ % 2 ^ (t - 1) := by
        rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : t - 1 ≤ t)),
          ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 (by omega : t - 1 ≤ t)), hmt]
      have hall_D : ∀ s ≤ t, D_qb 3 1 X s ((r₀ + 2 ^ t * u : ℕ) : ℤ) = D_qb 3 1 X s (r₀ : ℤ) := by
        intro s hs
        have hms : (r₀ + 2 ^ t * u) % 2 ^ s = r₀ % 2 ^ s := by
          rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hs),
            ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 hs), hmt]
        exact D_qb_modEq_nat hq3 hb1 X s hms
      dsimp only [atT]
      rw [jumpCount3_modEq X t hmt, isJump3_modEq X (t - 1) hmt1, hall_D t le_rfl]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun s hs => ?_⟩
      · rw [← hall_D s (Finset.mem_Ico.mp hs).2.le]; exact h4 s hs
      · rw [hall_D s (Finset.mem_Ico.mp hs).2.le]; exact h4 s hs
    by_cases hat0 : atT t r₀
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_of_eq
        ((finExp_congr (g := fun _ => (1 : ℝ)) fun u _ => by
          split_ifs with h
          · rfl
          · exact False.elim (h ((hat_inv u).mpr hat0))).trans (finExp_const _ _)).symm) (by positivity))
      rw [mul_one]
      let C : ℤ := (3 : ℤ) ^ K_plus t ((r₀ : ℤ) + X) - (3 : ℤ) ^ K_plus t (r₀ : ℤ)
      let Δ₀ : ℤ := T_plus^[t] ((r₀ : ℤ) + X) - T_plus^[t] (r₀ : ℤ)
      have hC_ne : C ≠ 0 := by
        dsimp only [C]
        have hDne : D_qb 3 1 X t (r₀ : ℤ) ≠ 0 := Int.natAbs_ne_zero.mp (by rw [hat0.2.2.1]; omega)
        unfold D_qb at hDne
        have hKne : K_plus t ((r₀ : ℤ) + X) ≠ K_plus t (r₀ : ℤ) := by unfold K_plus; omega
        intro h0
        have heq : (3 : ℤ) ^ K_plus t ((r₀ : ℤ) + X) = (3 : ℤ) ^ K_plus t (r₀ : ℤ) := by linarith
        have heq_n : 3 ^ K_plus t ((r₀ : ℤ) + X) = 3 ^ K_plus t (r₀ : ℤ) := by exact_mod_cast heq
        exact hKne (Nat.pow_right_injective (by omega : 2 ≤ 3) heq_n)
      have hC_v2 : C.natAbs.factorization 2 = e_lte d := by
        dsimp only [C]; unfold e_lte
        have hDabs : (D_qb 3 1 X t (r₀ : ℤ)).natAbs = d := hat0.2.2.1
        unfold D_qb at hDabs
        let Ka := K_plus t ((r₀ : ℤ) + X)
        let Kb := K_plus t (r₀ : ℤ)
        have h3_not2 : ¬ (2 ∣ 3 ^ min Ka Kb) := by
          have : (3 ^ min Ka Kb) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
          omega
        have hnat_eq : ((3 : ℤ) ^ Ka - (3 : ℤ) ^ Kb).natAbs = 3 ^ min Ka Kb * (3 ^ d - 1) := by
          by_cases hle : Kb ≤ Ka
          · have hmin : min Ka Kb = Kb := Nat.min_eq_right hle
            have hdiff : Ka - Kb = d := by
              have : ((Ka : ℤ) - (Kb : ℤ)).natAbs = d := hDabs
              omega
            rw [hmin]
            have h1 : (3 : ℤ) ^ Ka - (3 : ℤ) ^ Kb = ((3 ^ Kb * (3 ^ d - 1) : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 3 (by omega)), Nat.cast_pow, Nat.cast_pow,
                Nat.cast_ofNat, Nat.cast_one, mul_sub, mul_one, ← pow_add, show Kb + d = Ka by omega]
            rw [h1, Int.natAbs_natCast]
          · have hmin : min Ka Kb = Ka := Nat.min_eq_left (by omega)
            have hdiff : Kb - Ka = d := by
              have : ((Ka : ℤ) - (Kb : ℤ)).natAbs = d := hDabs
              omega
            rw [hmin]
            have h1 : (3 : ℤ) ^ Ka - (3 : ℤ) ^ Kb = -(((3 ^ Ka * (3 ^ d - 1) : ℕ) : ℤ)) := by
              rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow d 3 (by omega)), Nat.cast_pow, Nat.cast_pow,
                Nat.cast_ofNat, Nat.cast_one, mul_sub, mul_one, ← pow_add, show Ka + d = Kb by omega]
              ring
            rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
        have hpos_d : 3 ^ d - 1 ≠ 0 := by
          have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) hd; omega
        rw [hnat_eq, Nat.factorization_mul (by positivity) hpos_d, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd h3_not2, zero_add]
      -- Bound waitLen3 X H k (r₀ + 2^t * u) ≤ #{m < H - t : 2^m ∣ (C * u + Δ₀)}!
      have hwait_le : ∀ u : ℕ, (if atT t (r₀ + 2 ^ t * u) then (waitLen3 X H k (r₀ + 2 ^ t * u) : ℝ) else 0) ≤
          (((Finset.range (H - t)).filter (fun m => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))).card : ℝ) := by
        intro u
        simp only [(hat_inv u).mpr hat0, ↓reduceIte]
        have hatu := (hat_inv u).mpr hat0
        exact_mod_cast (show waitLen3 X H k (r₀ + 2 ^ t * u) ≤
            ((Finset.range (H - t)).filter (fun m => (2 : ℤ) ^ m ∣ (C * (u : ℤ) + Δ₀))).card by
          unfold waitLen3
          refine Finset.card_le_card_of_injOn (fun s => s - t) ?_ ?_
          · intro s hs
            rcases mem_waitSet3.mp hs with ⟨hsIco, hcs, _⟩
            have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hsIco).1
            have hsH : s < H := (Finset.mem_Ico.mp hsIco).2
            have ht_le_s : t ≤ s := by
              by_contra hlt
              have hle : s ≤ t - 1 := by omega
              have h1 := jumpCount3_mono X hle (r₀ + 2 ^ t * u)
              have h2 := jumpCount3_succ X (t - 1) (r₀ + 2 ^ t * u)
              rw [Nat.sub_add_cancel ht1] at h2
              simp only [hatu.2.1, ↓reduceIte] at h2
              omega
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            refine ⟨by dsimp only; omega, ?_⟩
            -- No jumps in [t, s), so valuation_descent_T_plus gives 2^(s - t) ∣ (y_t - x_t) = C*u + Δ₀!
            have hno_j : ∀ j < s - t, (T_plus^[j] (T_plus^[t] (((r₀ + 2 ^ t * u : ℕ) : ℤ) + X))) % 2 =
                (T_plus^[j] (T_plus^[t] ((r₀ + 2 ^ t * u : ℕ) : ℤ))) % 2 := by
              intro j hj
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j t]
              by_contra hne
              have hj_jump : isJump3 X (t + j) (r₀ + 2 ^ t * u) := hne
              have h1 := jumpCount3_mono X (show t ≤ t + j by omega) (r₀ + 2 ^ t * u)
              have h2 := jumpCount3_mono X (show t + j + 1 ≤ s by omega) (r₀ + 2 ^ t * u)
              have h3 := jumpCount3_succ X (t + j) (r₀ + 2 ^ t * u)
              simp only [hj_jump, ↓reduceIte] at h3
              omega
            have hdvd := (valuation_descent_T_plus (s - t) _ _).mp hno_j
            have hdiff_eq : T_plus^[t] (((r₀ + 2 ^ t * u : ℕ) : ℤ) + X) -
                T_plus^[t] ((r₀ + 2 ^ t * u : ℕ) : ℤ) = C * (u : ℤ) + Δ₀ := by
              have h1 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) = 2 ^ t * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
              have h2 : ((r₀ + 2 ^ t * u : ℕ) : ℤ) + X = 2 ^ t * (u : ℤ) + ((r₀ : ℤ) + X) := by push_cast; ring
              rw [h2, h1, (T_plus_iterate_linear t (u : ℤ) ((r₀ : ℤ) + X)).2,
                (T_plus_iterate_linear t (u : ℤ) (r₀ : ℤ)).2]
              dsimp only [C, Δ₀]; ring
            rwa [hdiff_eq] at hdvd
          · intro s₁ hs₁ s₂ hs₂ heq
            have hs1_ge : t ≤ s₁ := by
              by_contra hlt
              have h1 := jumpCount3_mono X (show s₁ ≤ t - 1 by omega) (r₀ + 2 ^ t * u)
              have h2 := jumpCount3_succ X (t - 1) (r₀ + 2 ^ t * u)
              rw [Nat.sub_add_cancel ht1] at h2; simp only [hatu.2.1, ↓reduceIte] at h2
              have := (mem_waitSet3.mp hs₁).2.1; omega
            have hs2_ge : t ≤ s₂ := by
              by_contra hlt
              have h1 := jumpCount3_mono X (show s₂ ≤ t - 1 by omega) (r₀ + 2 ^ t * u)
              have h2 := jumpCount3_succ X (t - 1) (r₀ + 2 ^ t * u)
              rw [Nat.sub_add_cancel ht1] at h2; simp only [hatu.2.1, ↓reduceIte] at h2
              have := (mem_waitSet3.mp hs₂).2.1; omega
            dsimp only at heq; omega)
      exact (finExp_mono (fun u _ => by convert hwait_le u using 1)).trans
        (lte_cylinder_wait_avg (H - t) (e_lte d) C Δ₀ hC_ne hC_v2)
    · have hfn0 : finExp (H - t) (fun u => if atT t (r₀ + 2 ^ t * u) then (waitLen3 X H k (r₀ + 2 ^ t * u) : ℝ) else (0 : ℝ)) = 0 :=
        (finExp_congr (g := fun _ => (0 : ℝ)) fun u _ => by
          split_ifs with h
          · exact False.elim (hat0 ((hat_inv u).mp h))
          · rfl).trans (finExp_const _ _)
      refine ((finExp_congr fun u _ => by split_ifs <;> rfl).trans hfn0).trans_le ?_
      exact mul_nonneg (by positivity) (finExp_nonneg fun _ _ => by split_ifs <;> norm_num)
  rw [hpart (fun r => (waitLen3 X H k r : ℝ))]
  calc ∑ t ∈ Finset.Icc 1 H, finExp H (fun r => if atT t r then (waitLen3 X H k r : ℝ) else 0)
      ≤ ∑ t ∈ Finset.Icc 1 H, ((e_lte d : ℝ) + 2) * finExp H (fun r => if atT t r then 1 else 0) :=
        Finset.sum_le_sum hslice_le
    _ = ((e_lte d : ℝ) + 2) * ∑ t ∈ Finset.Icc 1 H, finExp H (fun r => if atT t r then 1 else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ = ((e_lte d : ℝ) + 2) * finProb H (arrivedAt3 X H k d) := by
        rw [← hpart (fun _ => (1 : ℝ))]; rfl
    _ ≤ ((e_lte d : ℝ) + 2) * q_kill k d :=
        mul_le_mul_of_nonneg_left (arrivedAt3_prob_le_q_kill hX k hk H d hd) (by positivity)

/-- Uniform `O(1/√L)` first-return tail bound for ALL `X ≠ 0` and `L ≥ 1` (`Wave 282B Lemma 3.1`)! -/
private lemma firstReturn_tail_le {X : ℤ} (_hX : X ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    finProb L (fun r => ¬ hasFirstReturn 3 1 X L r) ≤ 240 / Real.sqrt (L : ℝ) := by
  by_cases hXev : X % 2 = 0
  · -- Even X returns at t = 1 deterministically!
    have hall : ∀ r : ℕ, hasFirstReturn 3 1 X L r := by
      intro r
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩
      unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
      have hmod : ((r : ℤ) + X) % 2 = 0 ↔ (r : ℤ) % 2 = 0 := by omega
      by_cases hr : (r : ℤ) % 2 = 0
      · simp only [hr, hmod.mpr hr, ↓reduceIte]
      · have hnr : ¬ (((r : ℤ) + X) % 2 = 0) := fun h => hr (hmod.mp h)
        simp only [hr, hnr, ↓reduceIte]
    rw [finProb_eq_zero (fun r _ => not_not.mpr (hall r))]; positivity
  · have hXodd : X % 2 = 1 := by omega
    by_cases hL1 : L = 1
    · subst hL1
      exact (finProb_le_one 1 _).trans (by norm_num)
    · have hL2 : 2 ≤ L := by omega
      have hpt : ∀ r < 2 ^ L,
          ((L - 1 : ℕ) : ℝ) * (if ¬ hasFirstReturn 3 1 X L r then 1 else 0) ≤
          ∑ k ∈ Finset.Icc 1 (L - 1), ∑ d ∈ Finset.Icc 1 k,
            if arrivedAt3 X L k d r then (waitLen3 X L k r : ℝ) else 0 := by
        intro r _
        by_cases hret : hasFirstReturn 3 1 X L r
        · simp only [hret, not_true_eq_false, ↓reduceIte, mul_zero]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · simp only [hret, not_false_eq_true, ↓reduceIte, mul_one]
          have hno0 : ∀ s ∈ Finset.Icc 1 L, D_qb 3 1 X s (r : ℤ) ≠ 0 := by
            intro s hs h0
            apply hret
            refine ⟨s, hs, ?_⟩; unfold D_qb at h0; omega
          have hj0 : isJump3 X 0 r := by unfold isJump3; simp only [Function.iterate_zero, id_eq]; omega
          have hsum_wait : ((L - 1 : ℕ) : ℝ) = ∑ k ∈ Finset.Icc 1 (L - 1), (waitLen3 X L k r : ℝ) := by
            have hnat : L - 1 = ∑ k ∈ Finset.Icc 1 (L - 1), waitLen3 X L k r := by
              have hcard_Ico : (Finset.Ico 1 L).card = L - 1 := Nat.card_Ico 1 L
              rw [← hcard_Ico]
              have hbi : Finset.Ico 1 L = (Finset.Icc 1 (L - 1)).biUnion (fun k => waitSet3 X L k r) := by
                ext s
                simp only [waitSet3, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico]
                constructor
                · intro hs
                  have hjc1 : 1 ≤ jumpCount3 X s r := by
                    have h1 := jumpCount3_mono X hs.1 r
                    have h2 := jumpCount3_succ X 0 r; simp only [hj0, ↓reduceIte, zero_add] at h2
                    have h0 : jumpCount3 X 0 r = 0 := by simp [jumpCount3]
                    omega
                  have hjc_le : jumpCount3 X s r ≤ L - 1 := by
                    have := jumpCount3_le X s r; omega
                  exact ⟨jumpCount3 X s r, ⟨hjc1, hjc_le⟩, hs, rfl, fun j hj => hno0 j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)⟩
                · rintro ⟨_, _, hs, _, _⟩; exact hs
              conv_lhs => rw [hbi]
              rw [Finset.card_biUnion]
              · rw [hcard_Ico]; rfl
              · intro k₁ _ k₂ _ hne
                change Disjoint (waitSet3 X L k₁ r) (waitSet3 X L k₂ r)
                rw [Finset.disjoint_left]
                intro s hs₁ hs₂
                have h1 : jumpCount3 X s r = k₁ := (mem_waitSet3.mp hs₁).2.1
                have h2 : jumpCount3 X s r = k₂ := (mem_waitSet3.mp hs₂).2.1
                omega
            exact_mod_cast hnat
          rw [hsum_wait]
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hw0 : waitLen3 X L k r = 0
          · rw [hw0, Nat.cast_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · have hne : (waitSet3 X L k r).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hw0)
            obtain ⟨s0, hs0⟩ := hne
            rcases mem_waitSet3.mp hs0 with ⟨hs0_Ico, hs0_jc, hs0_no0⟩
            let Tset := (Finset.Icc 1 s0).filter (fun t => jumpCount3 X t r = k)
            have hTne : Tset.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs0_Ico).1, le_rfl⟩, hs0_jc⟩⟩
            let t0 := Tset.min' hTne
            have ht0_mem : t0 ∈ Tset := Finset.min'_mem Tset hTne
            rcases Finset.mem_filter.mp ht0_mem with ⟨ht0_Icc, ht0_jc⟩
            have ht0_1 : 1 ≤ t0 := (Finset.mem_Icc.mp ht0_Icc).1
            have ht0_le : t0 ≤ s0 := (Finset.mem_Icc.mp ht0_Icc).2
            have ht0_jump : isJump3 X (t0 - 1) r := by
              by_contra hnj
              have hprev : jumpCount3 X (t0 - 1) r = k := by
                have := jumpCount3_succ X (t0 - 1) r
                rw [Nat.sub_add_cancel ht0_1] at this; simp only [hnj, ↓reduceIte, add_zero] at this; omega
              by_cases ht01 : t0 = 1
              · rw [ht01] at hprev; simp [jumpCount3] at hprev; have := (Finset.mem_Icc.mp hk).1; omega
              · have hle := Finset.min'_le Tset (t0 - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩)
                have : t0 ≤ t0 - 1 := hle; omega
            let d0 := (D_qb 3 1 X t0 (r : ℤ)).natAbs
            have hd0_1 : 1 ≤ d0 := Int.natAbs_pos.mpr (hs0_no0 t0 ht0_Icc)
            have hd0_le : d0 ≤ k := by
              have hD_le_jc : ∀ t : ℕ, (D_qb 3 1 X t (r : ℤ)).natAbs ≤ jumpCount3 X t r := by
                intro t
                induction t with
                | zero => simp [D_qb, K_qb, jumpCount3]
                | succ t iht =>
                  rw [jumpCount3_succ]
                  by_cases hj : isJump3 X t r
                  · simp only [hj, ↓reduceIte]
                    have hstep := D_qb_step_abs_le (q := 3) (b := 1) X t (r : ℤ)
                    have habs : (D_qb 3 1 X (t + 1) (r : ℤ)).natAbs ≤ (D_qb 3 1 X t (r : ℤ)).natAbs + 1 := by
                      rw [abs_le] at hstep; omega
                    omega
                  · simp only [hj, ↓reduceIte, add_zero]
                    have hconst := D_qb_const_on_no_jump X (show t ≤ t + 1 by omega) r (fun u hu => by
                      have : u = t := by rw [Finset.mem_Ico] at hu; omega
                      rwa [this])
                    rw [hconst]; exact iht
              have hle_t0 := hD_le_jc t0
              dsimp only [d0]; omega
            have harr : arrivedAt3 X L k d0 r :=
              ⟨t0, Finset.mem_Icc.mpr ⟨ht0_1, by have := (Finset.mem_Ico.mp hs0_Ico).2; omega⟩,
                ht0_jc, ht0_jump, rfl, fun j hj => hs0_no0 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)⟩
            have hsing : (waitLen3 X L k r : ℝ) = if arrivedAt3 X L k d0 r then (waitLen3 X L k r : ℝ) else 0 := by
              simp only [harr, ↓reduceIte]
            conv_lhs => rw [hsing]
            exact Finset.single_le_sum (f := fun d => if arrivedAt3 X L k d r then (waitLen3 X L k r : ℝ) else 0)
              (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_Icc.mpr ⟨hd0_1, hd0_le⟩)
      have hexp := finExp_mono hpt
      rw [finExp_const_mul, finExp_sum] at hexp
      have hsum_le : ∑ k ∈ Finset.Icc 1 (L - 1),
          finExp L (fun r => ∑ d ∈ Finset.Icc 1 k, if arrivedAt3 X L k d r then (waitLen3 X L k r : ℝ) else 0) ≤
          120 * Real.sqrt (L : ℝ) := by
        calc ∑ k ∈ Finset.Icc 1 (L - 1),
              finExp L (fun r => ∑ d ∈ Finset.Icc 1 k, if arrivedAt3 X L k d r then (waitLen3 X L k r : ℝ) else 0)
            = ∑ k ∈ Finset.Icc 1 (L - 1), ∑ d ∈ Finset.Icc 1 k,
                finExp L (fun r => if arrivedAt3 X L k d r then (waitLen3 X L k r : ℝ) else 0) :=
              Finset.sum_congr rfl fun k _ => finExp_sum (Finset.Icc 1 k) L _
          _ ≤ ∑ k ∈ Finset.Icc 1 (L - 1), ∑ d ∈ Finset.Icc 1 k, (e_lte d + 2 : ℝ) * q_kill k d :=
              Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun d hd =>
                waitLen3_exp_le hXodd (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hd).1
          _ ≤ 120 * Real.sqrt ((L - 1 : ℕ) : ℝ) := q_kill_lte_prefix_sum_le (L - 1)
          _ ≤ 120 * Real.sqrt (L : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le L 1)) (by norm_num)
      have hcomb : ((L - 1 : ℕ) : ℝ) * finProb L (fun r => ¬ hasFirstReturn 3 1 X L r) ≤ 120 * Real.sqrt (L : ℝ) := by
        unfold finProb
        convert hexp.trans hsum_le using 2
        exact finExp_congr fun r _ => by by_cases h : ¬ hasFirstReturn 3 1 X L r <;> simp only [h, ↓reduceIte]
      have hLm1 : (L : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
        have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
        linarith
      have hp_nn : 0 ≤ finProb L (fun r => ¬ hasFirstReturn 3 1 X L r) :=
        finExp_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
      rw [le_div_iff₀ hsqrt_pos]
      have hmul_sqrt : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
      have h1 : ((L : ℝ) / 2) * finProb L (fun r => ¬ hasFirstReturn 3 1 X L r) ≤ 120 * Real.sqrt (L : ℝ) :=
        (mul_le_mul_of_nonneg_right hLm1 hp_nn).trans hcomb
      nlinarith

/-- Uniform `O(√L)` expected truncated first-return time `𝔼_L[firstReturn 3 1 X L] ≤ 481 * √L`! -/
private lemma firstReturn_exp_le {X : ℤ} (hX : X ≠ 0) {L : ℕ} (hL : 1 ≤ L) :
    finExp L (fun r => (firstReturn 3 1 X L r : ℝ)) ≤ 481 * Real.sqrt (L : ℝ) := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have htail_sum : finExp L (fun r => (firstReturn 3 1 X L r : ℝ)) =
      ∑ u ∈ Finset.range L, finProb L (fun r => u < firstReturn 3 1 X L r) := by
    unfold finProb
    rw [← finExp_sum]
    refine congrArg (finExp L) (funext fun r => ?_)
    have hle : firstReturn 3 1 X L r ≤ L := (firstReturn_isStoppingTime hq3 hb1 X L).1 r
    have hnat : firstReturn 3 1 X L r = ((Finset.range L).filter (fun u => u < firstReturn 3 1 X L r)).card := by
      have : (Finset.range L).filter (fun u => u < firstReturn 3 1 X L r) = Finset.range (firstReturn 3 1 X L r) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    rw [hnat, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [htail_sum]
  have hsplit : Finset.range L = insert 0 (Finset.Icc 1 (L - 1)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0_le : finProb L (fun r => 0 < firstReturn 3 1 X L r) ≤ 1 :=
    (finExp_mono (fun _ _ => by split_ifs <;> norm_num)).trans_eq (finExp_const L 1)
  have hu_le : ∀ u ∈ Finset.Icc 1 (L - 1),
      finProb L (fun r => u < firstReturn 3 1 X L r) ≤ 240 / Real.sqrt (u : ℝ) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have huL : u ≤ L := by have := (Finset.mem_Icc.mp hu).2; omega
    have hiff : ∀ r : ℕ, (u < firstReturn 3 1 X L r) ↔ ¬ hasFirstReturn 3 1 X u r := by
      intro r
      constructor
      · intro hlt ⟨t, ht, hKt⟩
        have hle := firstReturn_le_of_mem (q := 3) (b := 1) (δ := X) (H := L) (r := r)
          (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩) hKt
        have := (Finset.mem_Icc.mp ht).2; omega
      · intro hno
        by_contra hle
        have hle' : firstReturn 3 1 X L r ≤ u := by omega
        by_cases hretL : hasFirstReturn 3 1 X L r
        · have hmem := firstReturn_mem_of_hasFirstReturn hretL
          rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
          exact hno ⟨firstReturn 3 1 X L r, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hle'⟩, hK⟩
        · have heq : firstReturn 3 1 X L r = L := by
            unfold firstReturn
            have : ¬ ∃ t ∈ Finset.Icc 1 L, K_qb 3 1 t ((r : ℤ) + X) = K_qb 3 1 t (r : ℤ) := hretL
            simp only [this, ↓reduceDIte]
          have := (Finset.mem_Icc.mp hu).2; omega
    have hfn_eq : finProb L (fun r => u < firstReturn 3 1 X L r) =
        finProb u (fun r => ¬ hasFirstReturn 3 1 X u r) := by
      rw [finProb_congr (fun r _ => hiff r)]
      unfold finProb
      symm
      refine finExp_lift huL _ fun r₁ r₂ hmod => ?_
      have hiff_m : hasFirstReturn 3 1 X u r₁ ↔ hasFirstReturn 3 1 X u r₂ := by
        unfold hasFirstReturn
        constructor <;> rintro ⟨t, ht, hK⟩ <;> refine ⟨t, ht, ?_⟩
        · have hmt : r₁ % 2 ^ t = r₂ % 2 ^ t := by
            rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp ht).2),
              ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp ht).2), hmod]
          have h1 := K_qb_modEq_nat hq3 hb1 t X hmt
          have h2 := K_qb_modEq_nat hq3 hb1 t 0 hmt; simp only [add_zero] at h2
          rw [← h1, ← h2]; exact hK
        · have hmt : r₁ % 2 ^ t = r₂ % 2 ^ t := by
            rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp ht).2),
              ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp ht).2), hmod]
          have h1 := K_qb_modEq_nat hq3 hb1 t X hmt
          have h2 := K_qb_modEq_nat hq3 hb1 t 0 hmt; simp only [add_zero] at h2
          rw [h1, h2]; exact hK
      by_cases h : hasFirstReturn 3 1 X u r₁
      · simp only [h, hiff_m.mp h, not_true_eq_false, ↓reduceIte]
      · have h' : ¬ hasFirstReturn 3 1 X u r₂ := fun hp => h (hiff_m.mpr hp)
        simp only [h, h', not_false_eq_true, ↓reduceIte]
    rw [hfn_eq]
    exact firstReturn_tail_le hX hu1
  have hsum_le : ∑ u ∈ Finset.Icc 1 (L - 1), finProb L (fun r => u < firstReturn 3 1 X L r) ≤
      480 * Real.sqrt (L : ℝ) := by
    calc ∑ u ∈ Finset.Icc 1 (L - 1), finProb L (fun r => u < firstReturn 3 1 X L r)
        ≤ ∑ u ∈ Finset.Icc 1 (L - 1), 240 / Real.sqrt (u : ℝ) := Finset.sum_le_sum hu_le
      _ = 240 * ∑ u ∈ Finset.Icc 1 (L - 1), (1 / Real.sqrt (u : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 240 * (2 * Real.sqrt ((L - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (L - 1)) (by norm_num)
      _ ≤ 480 * Real.sqrt (L : ℝ) := by
          have hle := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le L 1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ))
          linarith
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hL)
  linarith

/-! ### Block 2.3: Finite-Horizon Return Kernel `P_ret H` and Foster–Lyapunov Drift at `α = 1/4` -/

/-- Finite-horizon return operator `P_ret H g X = 𝔼_H[1_{τ₁ ≤ H} g(X₁)]` for `T_plus`,
killed at `X = 0`. -/
private noncomputable def P_ret (H : ℕ) (g : ℤ → ℝ) (X : ℤ) : ℝ :=
  if X = 0 then 0 else
  finExp H (fun r =>
    if hasFirstReturn 3 1 X H r then
      let t := firstReturn 3 1 X H r
      g ((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ))
    else 0)

private lemma P_ret_zero (H : ℕ) (g : ℤ → ℝ) : P_ret H g 0 = 0 := by
  unfold P_ret; simp

private lemma P_ret_nonneg {H : ℕ} {g : ℤ → ℝ} (hg : ∀ Y, 0 ≤ g Y) (X : ℤ) :
    0 ≤ P_ret H g X := by
  unfold P_ret
  split_ifs
  · exact le_rfl
  · refine finExp_nonneg fun _ _ => ?_
    split_ifs
    · exact hg _
    · exact le_rfl

private lemma P_ret_mono {H : ℕ} {g₁ g₂ : ℤ → ℝ} (hg : ∀ Y, g₁ Y ≤ g₂ Y) (X : ℤ) :
    P_ret H g₁ X ≤ P_ret H g₂ X := by
  unfold P_ret
  split_ifs
  · exact le_rfl
  · refine finExp_mono fun _ _ => ?_
    split_ifs
    · exact hg _
    · exact le_rfl

private lemma P_ret_add (H : ℕ) (g₁ g₂ : ℤ → ℝ) (X : ℤ) :
    P_ret H (fun Y => g₁ Y + g₂ Y) X = P_ret H g₁ X + P_ret H g₂ X := by
  unfold P_ret
  split_ifs
  · ring
  · rw [← finExp_add]
    exact finExp_congr fun _ _ => by split_ifs <;> ring

private lemma P_ret_sub (H : ℕ) (g₁ g₂ : ℤ → ℝ) (X : ℤ) :
    P_ret H (fun Y => g₁ Y - g₂ Y) X = P_ret H g₁ X - P_ret H g₂ X := by
  have h := P_ret_add H g₁ (fun Y => -g₂ Y) X
  have hneg : P_ret H (fun Y => -g₂ Y) X = -P_ret H g₂ X := by
    unfold P_ret
    split_ifs
    · ring
    · have h1 : (fun r => if hasFirstReturn 3 1 X H r then
            -g₂ ((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ))
          else (0 : ℝ)) =
          (fun r => (-1 : ℝ) * (if hasFirstReturn 3 1 X H r then
            g₂ ((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ))
          else (0 : ℝ))) := funext fun r => by split_ifs <;> ring
      rw [h1, finExp_const_mul]; ring
  have hsub : (fun Y => g₁ Y - g₂ Y) = (fun Y => g₁ Y + -g₂ Y) := funext fun _ => sub_eq_add_neg _ _
  rw [hsub, h, hneg, sub_eq_add_neg]

private lemma P_ret_const_mul (H : ℕ) (c : ℝ) (g : ℤ → ℝ) (X : ℤ) :
    P_ret H (fun Y => c * g Y) X = c * P_ret H g X := by
  unfold P_ret
  split_ifs
  · ring
  · rw [← finExp_const_mul]
    exact finExp_congr fun _ _ => by split_ifs <;> ring

private lemma P_ret_sum {ι : Type*} (s : Finset ι) (H : ℕ) (g : ι → ℤ → ℝ) (X : ℤ) :
    P_ret H (fun Y => ∑ i ∈ s, g i Y) X = ∑ i ∈ s, P_ret H (g i) X := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold P_ret; split_ifs
    · rfl
    · exact (finExp_congr fun _ _ => by split_ifs <;> rfl).trans (finExp_const H 0)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [P_ret_add, ih]

private lemma P_ret_le_one (H : ℕ) (X : ℤ) : P_ret H (fun _ => 1) X ≤ 1 := by
  unfold P_ret
  split_ifs
  · norm_num
  · exact (finExp_mono fun _ _ => by split_ifs <;> norm_num).trans_eq (finExp_const H 1)

private lemma P_ret_iter_nonneg (H m : ℕ) {g : ℤ → ℝ} (hg : ∀ Y, 0 ≤ g Y) (X : ℤ) :
    0 ≤ (P_ret H)^[m] g X := by
  induction m generalizing X with
  | zero => exact hg X
  | succ m ih => rw [Function.iterate_succ_apply']; exact P_ret_nonneg ih X

private lemma P_ret_iter_mono (H m : ℕ) {g₁ g₂ : ℤ → ℝ} (hg : ∀ Y, g₁ Y ≤ g₂ Y) (X : ℤ) :
    (P_ret H)^[m] g₁ X ≤ (P_ret H)^[m] g₂ X := by
  induction m generalizing X with
  | zero => exact hg X
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact P_ret_mono ih X

private lemma P_ret_iter_le_one (H m : ℕ) {g : ℤ → ℝ} (hg : ∀ Y, g Y ≤ 1) (X : ℤ) :
    (P_ret H)^[m] g X ≤ 1 := by
  induction m generalizing X with
  | zero => exact hg X
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (P_ret_mono ih X).trans (P_ret_le_one H X)

private lemma P_ret_iter_sub (H m : ℕ) (g₁ g₂ : ℤ → ℝ) (X : ℤ) :
    (P_ret H)^[m] (fun Y => g₁ Y - g₂ Y) X = (P_ret H)^[m] g₁ X - (P_ret H)^[m] g₂ X := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfn : (P_ret H)^[m] (fun Y => g₁ Y - g₂ Y) = fun Y => (P_ret H)^[m] g₁ Y - (P_ret H)^[m] g₂ Y :=
      funext ih
    rw [hfn, P_ret_sub]

private lemma P_ret_mono_H {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) {g : ℤ → ℝ} (hg : ∀ Y, 0 ≤ g Y) (X : ℤ) :
    P_ret H₁ g X ≤ P_ret H₂ g X := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  unfold P_ret
  split_ifs
  · exact le_rfl
  · have hper : ∀ r₁ r₂ : ℕ, r₁ % 2 ^ H₁ = r₂ % 2 ^ H₁ →
        (if hasFirstReturn 3 1 X H₁ r₁ then
          g ((T_qb 3 1)^[firstReturn 3 1 X H₁ r₁] ((r₁ : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X H₁ r₁] (r₁ : ℤ))
        else 0) =
        (if hasFirstReturn 3 1 X H₁ r₂ then
          g ((T_qb 3 1)^[firstReturn 3 1 X H₁ r₂] ((r₂ : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X H₁ r₂] (r₂ : ℤ))
        else 0) := by
      intro r₁ r₂ hmod
      have hK_le : ∀ s ≤ H₁, K_qb 3 1 s ((r₁ : ℤ) + X) = K_qb 3 1 s ((r₂ : ℤ) + X) ∧
          K_qb 3 1 s (r₁ : ℤ) = K_qb 3 1 s (r₂ : ℤ) := by
        intro s hs
        have hms : r₁ % 2 ^ s = r₂ % 2 ^ s := by
          rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 hs),
            ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 hs), hmod]
        exact ⟨K_qb_modEq_nat hq3 hb1 s X hms, by simpa using K_qb_modEq_nat hq3 hb1 s 0 hms⟩
      have hiff : hasFirstReturn 3 1 X H₁ r₁ ↔ hasFirstReturn 3 1 X H₁ r₂ := by
        unfold hasFirstReturn
        constructor <;> rintro ⟨t, ht, hK⟩ <;> refine ⟨t, ht, ?_⟩
        · have := hK_le t (Finset.mem_Icc.mp ht).2; omega
        · have := hK_le t (Finset.mem_Icc.mp ht).2; omega
      by_cases h1 : hasFirstReturn 3 1 X H₁ r₁
      · have h2 := hiff.mp h1
        simp only [h1, h2, ↓reduceIte]
        have hst := firstReturn_isStoppingTime hq3 hb1 X H₁
        have ht1_le := hst.1 r₁
        have hmt1 : r₁ % 2 ^ (firstReturn 3 1 X H₁ r₁) = r₂ % 2 ^ (firstReturn 3 1 X H₁ r₁) := by
          rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 ht1_le),
            ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 ht1_le), hmod]
        have hfeq : firstReturn 3 1 X H₁ r₂ = firstReturn 3 1 X H₁ r₁ :=
          ((hst.2 (firstReturn 3 1 X H₁ r₁) ht1_le r₁ r₂ hmt1).mp rfl)
        rw [hfeq]
        let t := firstReturn 3 1 X H₁ r₁
        have hKt : K_qb 3 1 t ((r₁ : ℤ) + X) = K_qb 3 1 t (r₁ : ℤ) :=
          (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn h1)).2
        have hdiff_mod : ∀ (r : ℕ), r % 2 ^ t = r₁ % 2 ^ t →
            (T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ) =
            (T_qb 3 1)^[t] (((r₁ % 2 ^ t : ℕ) : ℤ) + X) - (T_qb 3 1)^[t] ((r₁ % 2 ^ t : ℕ) : ℤ) := by
          intro r hm
          have hdecomp : (r : ℤ) = 2 ^ t * ((r / 2 ^ t : ℕ) : ℤ) + ((r₁ % 2 ^ t : ℕ) : ℤ) := by
            rw [← hm]; exact_mod_cast (Nat.div_add_mod r (2 ^ t)).symm
          have hadd : (r : ℤ) + X = 2 ^ t * ((r / 2 ^ t : ℕ) : ℤ) + (((r₁ % 2 ^ t : ℕ) : ℤ) + X) := by
            linarith
          have hKm : K_qb 3 1 t (((r₁ % 2 ^ t : ℕ) : ℤ) + X) = K_qb 3 1 t ((r₁ % 2 ^ t : ℕ) : ℤ) := by
            have hm1 : (r₁ % 2 ^ t) % 2 ^ t = r₁ % 2 ^ t := Nat.mod_mod _ _
            have hK0 : K_qb 3 1 t ((r₁ % 2 ^ t : ℕ) : ℤ) = K_qb 3 1 t (r₁ : ℤ) := by
              simpa using K_qb_modEq_nat hq3 hb1 t 0 hm1
            rw [K_qb_modEq_nat hq3 hb1 t X hm1, hK0]
            exact hKt
          rw [hadd, hdecomp, (T_qb_iterate_linear hq3 hb1 t _ _).2, (T_qb_iterate_linear hq3 hb1 t _ _).2, hKm]
          ring
        rw [hdiff_mod r₁ rfl, hdiff_mod r₂ hmt1.symm]
      · have h2 : ¬ hasFirstReturn 3 1 X H₁ r₂ := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceIte]
    rw [finExp_lift hH _ hper]
    refine finExp_mono fun r _ => ?_
    by_cases h1 : hasFirstReturn 3 1 X H₁ r
    · have h1' := h1
      obtain ⟨t0, ht0, hK0⟩ := h1'
      have h2 : hasFirstReturn 3 1 X H₂ r :=
        ⟨t0, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht0).1, (Finset.mem_Icc.mp ht0).2.trans hH⟩, hK0⟩
      have hfeq : firstReturn 3 1 X H₂ r = firstReturn 3 1 X H₁ r := by
        have hmem1 := firstReturn_mem_of_hasFirstReturn h1
        rcases Finset.mem_filter.mp hmem1 with ⟨hIcc1, hK1⟩
        have hle1 : firstReturn 3 1 X H₂ r ≤ firstReturn 3 1 X H₁ r :=
          firstReturn_le_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc1).1, (Finset.mem_Icc.mp hIcc1).2.trans hH⟩) hK1
        have hmem2 := firstReturn_mem_of_hasFirstReturn h2
        rcases Finset.mem_filter.mp hmem2 with ⟨hIcc2, hK2⟩
        have hle2 : firstReturn 3 1 X H₁ r ≤ firstReturn 3 1 X H₂ r :=
          firstReturn_le_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc2).1, hle1.trans (Finset.mem_Icc.mp hIcc1).2⟩) hK2
        exact le_antisymm hle1 hle2
      simp only [h1, h2, hfeq, ↓reduceIte]
      exact le_rfl
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact hg _
      · exact le_rfl

/-- Exact sign symmetry of `P_ret`: `P_ret H g (-X) = P_ret H (fun Y => g (-Y)) X`. -/
private lemma P_ret_neg_symm (H : ℕ) (g : ℤ → ℝ) (X : ℤ) :
    P_ret H g (-X) = P_ret H (fun Y => g (-Y)) X := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  unfold P_ret
  by_cases hX0 : X = 0
  · subst hX0; simp
  · have hneg0 : -X ≠ 0 := neg_ne_zero.mpr hX0
    simp only [hX0, hneg0, ↓reduceIte]
    conv_rhs => rw [← finExp_shift_mod H (-X)]
    refine finExp_congr fun r _ => ?_
    let r' : ℕ := (((r : ℤ) + (-X)) % (2 ^ H : ℤ)).toNat
    have h2H : (0 : ℤ) < (2 ^ H : ℤ) := by positivity
    have hr'_z : (r' : ℤ) = ((r : ℤ) + (-X)) % (2 ^ H : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2H))
    let qk : ℤ := ((r : ℤ) + (-X)) / (2 ^ H : ℤ)
    have hrel_a : (r : ℤ) + (-X) = 2 ^ H * qk + (r' : ℤ) := by
      dsimp only [qk]; rw [hr'_z]; linarith [Int.mul_ediv_add_emod ((r : ℤ) + (-X)) (2 ^ H : ℤ)]
    have hrel_b : (r : ℤ) = 2 ^ H * qk + ((r' : ℤ) + X) := by linarith
    have hK_eq : ∀ s ≤ H,
        K_qb 3 1 s ((r : ℤ) + (-X)) = K_qb 3 1 s (r' : ℤ) ∧
        K_qb 3 1 s (r : ℤ) = K_qb 3 1 s ((r' : ℤ) + X) := by
      intro s hs
      have hpow : (2 : ℤ) ^ H = 2 ^ s * 2 ^ (H - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
      have ha : (r : ℤ) + (-X) = 2 ^ s * (2 ^ (H - s) * qk) + (r' : ℤ) := by rw [hrel_a, hpow]; ring
      have hb : (r : ℤ) = 2 ^ s * (2 ^ (H - s) * qk) + ((r' : ℤ) + X) := by rw [hrel_b, hpow]; ring
      exact ⟨by conv_lhs => rw [ha]; exact (T_qb_iterate_linear hq3 hb1 s _ _).1,
             by conv_lhs => rw [hb]; exact (T_qb_iterate_linear hq3 hb1 s _ _).1⟩
    have hiff : hasFirstReturn 3 1 (-X) H r ↔ hasFirstReturn 3 1 X H r' := by
      unfold hasFirstReturn
      constructor <;> rintro ⟨t, ht, hK⟩ <;> refine ⟨t, ht, ?_⟩
      · have h := hK_eq t (Finset.mem_Icc.mp ht).2; omega
      · have h := hK_eq t (Finset.mem_Icc.mp ht).2; omega
    by_cases h1 : hasFirstReturn 3 1 (-X) H r
    · have h2 := hiff.mp h1
      change (if hasFirstReturn 3 1 (-X) H r then
          g ((T_qb 3 1)^[firstReturn 3 1 (-X) H r] ((r : ℤ) + -X) - (T_qb 3 1)^[firstReturn 3 1 (-X) H r] (r : ℤ))
        else 0) =
        if hasFirstReturn 3 1 X H r' then
          g (-((T_qb 3 1)^[firstReturn 3 1 X H r'] ((r' : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X H r'] (r' : ℤ)))
        else 0
      simp only [h1, h2, ↓reduceIte]
      have hfeq : firstReturn 3 1 (-X) H r = firstReturn 3 1 X H r' := by
        have hmem1 := firstReturn_mem_of_hasFirstReturn h1
        rcases Finset.mem_filter.mp hmem1 with ⟨hIcc1, hK1⟩
        have hmem2 := firstReturn_mem_of_hasFirstReturn h2
        rcases Finset.mem_filter.mp hmem2 with ⟨hIcc2, hK2⟩
        have hle1 : firstReturn 3 1 X H r' ≤ firstReturn 3 1 (-X) H r := by
          have hk := hK_eq (firstReturn 3 1 (-X) H r) (Finset.mem_Icc.mp hIcc1).2
          exact firstReturn_le_of_mem hIcc1 (by omega)
        have hle2 : firstReturn 3 1 (-X) H r ≤ firstReturn 3 1 X H r' := by
          have hk := hK_eq (firstReturn 3 1 X H r') (Finset.mem_Icc.mp hIcc2).2
          exact firstReturn_le_of_mem hIcc2 (by omega)
        exact le_antisymm hle2 hle1
      rw [hfeq]
      let t := firstReturn 3 1 X H r'
      have htH : t ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn h2)).1).2
      have hKt : K_qb 3 1 t ((r' : ℤ) + X) = K_qb 3 1 t (r' : ℤ) :=
        (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn h2)).2
      have hpow : (2 : ℤ) ^ H = 2 ^ t * 2 ^ (H - t) := by rw [← pow_add, Nat.add_sub_cancel' htH]
      have ha : (r : ℤ) + (-X) = 2 ^ t * (2 ^ (H - t) * qk) + (r' : ℤ) := by rw [hrel_a, hpow]; ring
      have hb : (r : ℤ) = 2 ^ t * (2 ^ (H - t) * qk) + ((r' : ℤ) + X) := by rw [hrel_b, hpow]; ring
      have hdiff : (T_qb 3 1)^[t] ((r : ℤ) + (-X)) - (T_qb 3 1)^[t] (r : ℤ) =
          -((T_qb 3 1)^[t] ((r' : ℤ) + X) - (T_qb 3 1)^[t] (r' : ℤ)) := by
        rw [ha, hb, (T_qb_iterate_linear hq3 hb1 t _ _).2, (T_qb_iterate_linear hq3 hb1 t _ _).2, hKt]
        ring
      rw [hdiff]
    · have h2 : ¬ hasFirstReturn 3 1 X H r' := fun h => h1 (hiff.mpr h)
      change (if hasFirstReturn 3 1 (-X) H r then _ else (0 : ℝ)) = if hasFirstReturn 3 1 X H r' then _ else 0
      simp only [h1, h2, ↓reduceIte]

/-- Numerical contraction constants for `q = 3` at `α = 1/4` and `β = 1/2`. -/
private noncomputable def rho_quarter : ℝ :=
  ((3 : ℝ) ^ (1 / 4 : ℝ) + 1) / (2 * (2 : ℝ) ^ (1 / 4 : ℝ))

private noncomputable def rho_half : ℝ :=
  (Real.sqrt 3 + 1) / (2 * Real.sqrt 2)

private lemma rho_quarter_le : rho_quarter ≤ 99 / 100 := by
  unfold rho_quarter
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 132 / 100 := by
    have hpow : (3 : ℝ) ≤ (132 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
    have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have h2 : (118 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (118 / 100 : ℝ) ^ (4 : ℕ) ≤ 2 := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma rho_half_le : rho_half ≤ 98 / 100 := by
  unfold rho_half
  have h3 : Real.sqrt 3 ≤ 174 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma sqrt_rho_half_le : Real.sqrt rho_half ≤ 99 / 100 := by
  rw [Real.sqrt_le_left (by norm_num)]
  exact rho_half_le.trans (by norm_num)

/-- Optional stopping for `qbMart 3 1` composed with an odd-slope affine bijection `u ↦ a + b * u`. -/
private lemma finExp_affine_stopping_qbMart (H' : ℕ) (a b : ℤ) (hb : Odd b)
    {c₀ c₁ : ℝ} (hpos : 0 < c₀ + c₁) (τ : ℕ → ℕ) (hτ : IsStoppingTime H' τ) :
    finExp H' (fun u => qbMart 3 1 c₀ c₁ (τ u) (a + b * (u : ℤ))) = 1 := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  by_cases hH'0 : H' = 0
  · subst hH'0
    have hτ0 : τ 0 = 0 := Nat.eq_zero_of_le_zero (hτ.1 0)
    unfold finExp
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero,
      hτ0, qbMart, Nat.sub_zero, K_qb, Finset.range_zero, Finset.sum_empty, pow_zero, mul_one,
      div_one, inv_one]
  · have hH'1 : 1 ≤ H' := Nat.pos_of_ne_zero hH'0
    have h2pos : 0 < 2 ^ H' := pow_pos (by omega) H'
    have : NeZero (2 ^ H') := ⟨Nat.ne_of_gt h2pos⟩
    have hbu : IsUnit (b : ZMod (2 ^ H')) := by
      have hbmod : ((b % (2 ^ H' : ℤ)).toNat) % 2 = 1 := by
        obtain ⟨k, rfl⟩ := hb
        have h2H_pos : (0 : ℤ) < (2 ^ H' : ℤ) := by positivity
        have hnn := Int.emod_nonneg (2 * k + 1) (ne_of_gt h2H_pos)
        have h2dvd : (2 : ℤ) ∣ (2 ^ H' : ℤ) := dvd_pow_self 2 (by omega)
        have h1 : ((2 * k + 1) % (2 ^ H' : ℤ)) % 2 = 1 := by
          rw [Int.emod_emod_of_dvd _ h2dvd]; omega
        have h2 : (((((2 * k + 1) % (2 ^ H' : ℤ)).toNat : ℤ)) % 2) = 1 := by
          rw [Int.toNat_of_nonneg hnn]; exact h1
        omega
      have hu := isUnit_of_odd_zmod_two_pow hH'1 hbmod
      have heq : ((((b % (2 ^ H' : ℤ)).toNat : ℕ) : ZMod (2 ^ H'))) = (b : ZMod (2 ^ H')) := by
        have hnn := Int.emod_nonneg b (by positivity : (2 ^ H' : ℤ) ≠ 0)
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        have hdiv := Int.mul_ediv_add_emod b (2 ^ H' : ℤ)
        have : (b : ZMod (2 ^ H')) = (((2 ^ H' : ℤ) * (b / (2 ^ H' : ℤ)) + b % (2 ^ H' : ℤ) : ℤ) : ZMod (2 ^ H')) := by
          rw [hdiv]
        rw [this, Int.cast_add, Int.cast_mul]
        have h0 : ((2 ^ H' : ℤ) : ZMod (2 ^ H')) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ H')
        rw [h0, zero_mul, zero_add]
      rwa [heq] at hu
    let binv : ℤ := ((((b : ZMod (2 ^ H'))⁻¹).val : ℕ) : ℤ)
    have hbinv_mul : (2 ^ H' : ℤ) ∣ (b * binv - 1) := by
      have hz : ((b * binv - 1 : ℤ) : ZMod (2 ^ H')) = 0 := by
        push_cast
        dsimp only [binv]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hbu, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    let u_of_w : ℕ → ℕ := fun w => ((binv * ((w : ℤ) - a)) % (2 ^ H' : ℤ)).toNat
    have hu_mod : ∀ t ≤ H', ∀ w₁ w₂ : ℕ, w₁ % 2 ^ t = w₂ % 2 ^ t →
        u_of_w w₁ % 2 ^ t = u_of_w w₂ % 2 ^ t := by
      intro t ht w₁ w₂ hw
      have h2t_dvd : (2 : ℤ) ^ t ∣ (2 ^ H' : ℤ) := pow_dvd_pow 2 ht
      have hnn1 := Int.emod_nonneg (binv * ((w₁ : ℤ) - a)) (by positivity : (2 ^ H' : ℤ) ≠ 0)
      have hnn2 := Int.emod_nonneg (binv * ((w₂ : ℤ) - a)) (by positivity : (2 ^ H' : ℤ) ≠ 0)
      have hz : ((u_of_w w₁ : ℤ) % (2 : ℤ) ^ t) = ((u_of_w w₂ : ℤ) % (2 : ℤ) ^ t) := by
        dsimp only [u_of_w]
        rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2,
          Int.emod_emod_of_dvd _ h2t_dvd, Int.emod_emod_of_dvd _ h2t_dvd]
        have hwz : (w₁ : ℤ) % (2 : ℤ) ^ t = (w₂ : ℤ) % (2 : ℤ) ^ t := by exact_mod_cast hw
        rw [Int.mul_emod, Int.sub_emod, hwz, ← Int.sub_emod, ← Int.mul_emod]
      exact_mod_cast hz
    let τ_w : ℕ → ℕ := fun w => τ (u_of_w w)
    have hτw : IsStoppingTime H' τ_w :=
      ⟨fun w => hτ.1 (u_of_w w), fun t ht w₁ w₂ hw => hτ.2 t ht (u_of_w w₁) (u_of_w w₂) (hu_mod t ht w₁ w₂ hw)⟩
    have host := qbMart_optional_stopping hq3 hb1 hpos H' τ_w hτw
    -- Now apply finExp_affine_odd_bij H' a b hb to f(x) = qbMart 3 1 c₀ c₁ (τ_w ((x % 2^H').toNat)) x!
    let f : ℤ → ℝ := fun x => qbMart 3 1 c₀ c₁ (τ_w ((x % (2 ^ H' : ℤ)).toNat)) x
    have hf_per : ∀ x y : ℤ, x % (2 ^ H' : ℤ) = y % (2 ^ H' : ℤ) → f x = f y := by
      intro x y hxy
      dsimp only [f]
      rw [hxy]
      let t := τ_w ((y % (2 ^ H' : ℤ)).toNat)
      have htH : t ≤ H' := hτw.1 _
      have h2t_dvd : (2 : ℤ) ^ t ∣ (2 ^ H' : ℤ) := pow_dvd_pow 2 htH
      have hxy_t : x % (2 : ℤ) ^ t = y % (2 : ℤ) ^ t := by
        rw [← Int.emod_emod_of_dvd x h2t_dvd, ← Int.emod_emod_of_dvd y h2t_dvd, hxy]
      have hx_dec : x = 2 ^ t * (x / 2 ^ t) + x % (2 : ℤ) ^ t := by linarith [Int.mul_ediv_add_emod x (2 ^ t)]
      have hy_dec : y = 2 ^ t * (y / 2 ^ t) + x % (2 : ℤ) ^ t := by rw [hxy_t]; linarith [Int.mul_ediv_add_emod y (2 ^ t)]
      unfold qbMart
      have hKeq : K_qb 3 1 t x = K_qb 3 1 t y := by
        conv_lhs => rw [hx_dec]
        conv_rhs => rw [hy_dec]
        rw [(T_qb_iterate_linear hq3 hb1 t _ _).1, (T_qb_iterate_linear hq3 hb1 t _ _).1]
      rw [hKeq]
    have hbij := finExp_affine_odd_bij H' a b hb f hf_per
    have hrhs_eq : finExp H' (fun r => f (r : ℤ)) = finExp H' (fun w => qbMart 3 1 c₀ c₁ (τ_w w) (w : ℤ)) := by
      refine finExp_congr fun w hw => ?_
      dsimp only [f]
      have hmod_w : ((w : ℤ) % (2 ^ H' : ℤ)).toNat = w := by
        have hlt : (w : ℤ) < (2 ^ H' : ℤ) := by exact_mod_cast hw
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg w) hlt, Int.toNat_natCast]
      rw [hmod_w]
    have hlhs_eq : finExp H' (fun u => f (a + b * (u : ℤ))) =
        finExp H' (fun u => qbMart 3 1 c₀ c₁ (τ u) (a + b * (u : ℤ))) := by
      refine finExp_congr fun u hu => ?_
      dsimp only [f, τ_w]
      have hu_inv : u_of_w (((a + b * (u : ℤ)) % (2 ^ H' : ℤ)).toNat) = u := by
        dsimp only [u_of_w]
        have hnn := Int.emod_nonneg (a + b * (u : ℤ)) (by positivity : (2 ^ H' : ℤ) ≠ 0)
        rw [Int.toNat_of_nonneg hnn]
        have hcong : (binv * ((a + b * (u : ℤ)) % (2 ^ H' : ℤ) - a)) % (2 ^ H' : ℤ) = (u : ℤ) := by
          have h1 : (binv * ((a + b * (u : ℤ)) % (2 ^ H' : ℤ) - a)) % (2 ^ H' : ℤ) =
              (binv * (b * (u : ℤ))) % (2 ^ H' : ℤ) := by
            rw [Int.mul_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left, ← Int.mul_emod]
          rw [h1]
          obtain ⟨c, hc⟩ := hbinv_mul
          have hmul : binv * (b * (u : ℤ)) = (2 ^ H' : ℤ) * (c * (u : ℤ)) + (u : ℤ) := by
            have : b * binv = 1 + (2 ^ H' : ℤ) * c := by linarith
            calc binv * (b * (u : ℤ)) = (b * binv) * (u : ℤ) := by ring
              _ = (1 + (2 ^ H' : ℤ) * c) * (u : ℤ) := by rw [this]
              _ = (2 ^ H' : ℤ) * (c * (u : ℤ)) + (u : ℤ) := by ring
          rw [hmul, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg u) (by exact_mod_cast hu)]
        rw [hcong, Int.toNat_natCast]
      rw [hu_inv]
    rw [← hlhs_eq, hbij, hrhs_eq, host]

/-- Elementary geometric weighted tail bound: `∑_{d=1}^N (d + 4) * (99/100)^d ≤ 10400`. -/
private lemma geom_weighted_99_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) + 4) * (99 / 100 : ℝ) ^ d ≤ 10400 := by
  have hr_sum : ∀ M : ℕ, ∑ d ∈ Finset.Icc 1 M, (99 / 100 : ℝ) ^ d ≤ 100 := by
    intro M
    have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := fun d hd =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hd).2; omega)
    calc ∑ d ∈ Finset.Icc 1 M, (99 / 100 : ℝ) ^ d
        ≤ ∑ d ∈ Finset.range (M + 1), (99 / 100 : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (1 - (99 / 100 : ℝ) ^ (M + 1)) / (1 - 99 / 100) := by rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ 1 / (1 - 99 / 100) := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          have : 0 ≤ (99 / 100 : ℝ) ^ (M + 1) := by positivity
          linarith
      _ = 100 := by norm_num
  have hd_sum : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) * (99 / 100 : ℝ) ^ d ≤ 10000 := by
    -- Telescope: (1 - r) * ∑_{d=1}^N d * r^d = ∑_{d=1}^N r^d - N * r^{N+1} ≤ 100!
    have htele : (1 - 99 / 100 : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) * (99 / 100 : ℝ) ^ d =
        (∑ d ∈ Finset.Icc 1 N, (99 / 100 : ℝ) ^ d) - (N : ℝ) * (99 / 100 : ℝ) ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ n ih =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, ih]
        push_cast; rw [pow_succ]; ring
    have hle100 : (1 - 99 / 100 : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) * (99 / 100 : ℝ) ^ d ≤ 100 := by
      rw [htele]
      have h1 := hr_sum N
      have h2 : 0 ≤ (N : ℝ) * (99 / 100 : ℝ) ^ (N + 1) := by positivity
      linarith
    linarith
  calc ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) + 4) * (99 / 100 : ℝ) ^ d
      = (∑ d ∈ Finset.Icc 1 N, (d : ℝ) * (99 / 100 : ℝ) ^ d) +
        4 * ∑ d ∈ Finset.Icc 1 N, (99 / 100 : ℝ) ^ d := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 10000 + 4 * 100 := add_le_add hd_sum (mul_le_mul_of_nonneg_left (hr_sum N) (by norm_num))
    _ = 10400 := by norm_num

/-- Uniform `α = 1/4` additive-drift moment bound `𝔼_H[1_{τ₁ ≤ H} U_{τ₁}^{1/4}] ≤ 20801` for odd `X`! -/
private lemma U_quarter_exp_le {X : ℤ} (hX : X % 2 = 1) (H : ℕ) :
    finExp H (fun r =>
      if hasFirstReturn 3 1 X H r then
        let t := firstReturn 3 1 X H r
        (∑ j ∈ Finset.range t,
          (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
            ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
      else 0) ≤ 20801 := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  by_cases hH0 : H = 0
  · subst hH0
    have h0 : ∀ r < 2 ^ 0, ¬ hasFirstReturn 3 1 X 0 r := by
      intro r _ ⟨t, ht, _⟩; rw [Finset.mem_Icc] at ht; omega
    have hzero : finExp 0 (fun r =>
        if hasFirstReturn 3 1 X 0 r then
          let t := firstReturn 3 1 X 0 r
          (∑ j ∈ Finset.range t,
            (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
              ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
        else 0) = 0 := (finExp_congr (g := fun _ => (0 : ℝ)) fun r hr => by simp only [h0 r hr, ↓reduceIte]).trans (finExp_const 0 0)
    rw [hzero]; norm_num
  · have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
    -- Step 1: Bound the integrand pointwise by 1 + ∑_{s ∈ Ico 1 H} 1_{hasFirstReturn ∧ s < t} * (3^{K(t)-K(s)} / 2^{t-s})^{1/4}!
    let termS (s : ℕ) (r : ℕ) : ℝ :=
      if hasFirstReturn 3 1 X H r ∧ s < firstReturn 3 1 X H r then
        ((3 : ℝ) ^ (K_qb 3 1 (firstReturn 3 1 X H r) (r : ℤ) - K_qb 3 1 s (r : ℤ)) /
          (2 : ℝ) ^ (firstReturn 3 1 X H r - s)) ^ (1 / 4 : ℝ)
      else 0
    have hpt : ∀ r < 2 ^ H,
        (if hasFirstReturn 3 1 X H r then
          let t := firstReturn 3 1 X H r
          (∑ j ∈ Finset.range t,
            (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
              ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
        else 0) ≤ 1 + ∑ s ∈ Finset.Ico 1 H, termS s r := by
      intro r _
      by_cases hret : hasFirstReturn 3 1 X H r
      · simp only [hret, ↓reduceIte]
        let t := firstReturn 3 1 X H r
        have hmem := firstReturn_mem_of_hasFirstReturn hret
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
        have htH : t ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
        calc (∑ j ∈ Finset.range t,
                (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                  ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
            ≤ ∑ j ∈ Finset.range t,
                ((isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                  ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ) :=
              rpow_quarter_sum_le (Finset.range t) _ (fun _ _ => by positivity)
          _ ≤ ∑ j ∈ Finset.range t,
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - (j + 1))) ^ (1 / 4 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              have hj_lt : j < t := Finset.mem_range.mp hj
              have hbit : (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) ≤ 1 := by
                have := isOddBit_lt_two ((T_qb 3 1)^[j] (r : ℤ)); exact_mod_cast (show _ ≤ 1 by omega)
              have h2le : (2 : ℝ) ^ (t - (j + 1)) ≤ (2 : ℝ) ^ (t - j) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc _ ≤ 1 * ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j)) :=
                    mul_le_mul_of_nonneg_right hbit (by positivity)
                _ = (3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j) := one_mul _
                _ ≤ (3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - (j + 1)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) h2le
          _ = 1 + ∑ j ∈ Finset.range (t - 1),
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - (j + 1))) ^ (1 / 4 : ℝ) := by
              conv_lhs => rw [← Nat.sub_add_cancel ht1, Finset.sum_range_succ]
              rw [Nat.sub_add_cancel ht1, Nat.sub_self, Nat.sub_self, pow_zero, pow_zero, div_one, Real.one_rpow, add_comm]
          _ = 1 + ∑ s ∈ Finset.Ico 1 t, termS s r := by
              congr 1
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hj; omega
              · intro j₁ _ j₂ _ h; omega
              · intro s hs; refine ⟨s - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hs; omega), by rw [Finset.mem_Ico] at hs; omega⟩
              · intro j hj
                have hs_lt : j + 1 < t := by have := Finset.mem_range.mp hj; omega
                dsimp only [termS]
                have hcond : hasFirstReturn 3 1 X H r ∧ j + 1 < firstReturn 3 1 X H r := ⟨hret, hs_lt⟩
                simp only [hcond.1, hcond.2, and_self, ↓reduceIte]; rfl
          _ ≤ 1 + ∑ s ∈ Finset.Ico 1 H, termS s r := by
              refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp only [termS]; split_ifs <;> positivity))
              intro s hs; rw [Finset.mem_Ico] at hs ⊢; omega
      · simp only [hret, ↓reduceIte]
        have hsum_nn : 0 ≤ ∑ s ∈ Finset.Ico 1 H, termS s r :=
          Finset.sum_nonneg fun _ _ => by dsimp only [termS]; split_ifs <;> positivity
        linarith
    -- Step 2: For each s ∈ Ico 1 H, bound finExp H (termS s) ≤ finExp H (if ∀ i ∈ Icc 1 s, D(i) ≠ 0 then (99/100)^|D(s)| else 0)!
    have hslice : ∀ s ∈ Finset.Ico 1 H,
        finExp H (termS s) ≤
        finExp H (fun r => if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
          (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsH : s < H := (Finset.mem_Ico.mp hs).2
      rw [finExp_split (t := s) (by omega), finExp_split (t := s) (by omega)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₀ _ => ?_) (by positivity)
      have hall_D_inv : ∀ (u : ℕ), (∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i ((r₀ + 2 ^ s * u : ℕ) : ℤ) ≠ 0) ↔
          (∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r₀ : ℤ) ≠ 0) := by
        intro u
        have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
        have hDi : ∀ i ≤ s, D_qb 3 1 X i ((r₀ + 2 ^ s * u : ℕ) : ℤ) = D_qb 3 1 X i (r₀ : ℤ) := by
          intro i hi
          have hmi : (r₀ + 2 ^ s * u) % 2 ^ i = r₀ % 2 ^ i := by
            rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi), ← Nat.mod_mod_of_dvd r₀ (Nat.pow_dvd_pow 2 hi), hms]
          exact D_qb_modEq_nat hq3 hb1 X i hmi
        constructor <;> intro h i hi
        · rw [← hDi i (Finset.mem_Icc.mp hi).2]; exact h i hi
        · rw [hDi i (Finset.mem_Icc.mp hi).2]; exact h i hi
      by_cases hno0 : ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r₀ : ℤ) ≠ 0
      · -- RHS fiber is constant (99/100)^d!
        let d := (D_qb 3 1 X s (r₀ : ℤ)).natAbs
        have hrhs_const : finExp (H - s) (fun u =>
            if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i ((r₀ + 2 ^ s * u : ℕ) : ℤ) ≠ 0 then
              (99 / 100 : ℝ) ^ (D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ)).natAbs else 0) =
            (99 / 100 : ℝ) ^ d := by
          refine (finExp_congr fun u _ => ?_).trans (finExp_const _ _)
          have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
          have hDs := D_qb_modEq_nat hq3 hb1 X s hms
          have hno0_u := (hall_D_inv u).mpr hno0
          split_ifs
          rw [hDs]
        rw [hrhs_const]
        -- Define stopping time τ(u) = firstReturn 3 1 X H (r₀ + 2^s * u) - s on H - s!
        let τ : ℕ → ℕ := fun u => firstReturn 3 1 X H (r₀ + 2 ^ s * u) - s
        have hs_le_fr : ∀ u : ℕ, s ≤ firstReturn 3 1 X H (r₀ + 2 ^ s * u) := by
          intro u
          by_contra hlt
          have hlt' : firstReturn 3 1 X H (r₀ + 2 ^ s * u) < s := by omega
          have hret : hasFirstReturn 3 1 X H (r₀ + 2 ^ s * u) := by
            by_contra hnr
            have : firstReturn 3 1 X H (r₀ + 2 ^ s * u) = H := by
              unfold firstReturn
              have h' : ¬ ∃ t ∈ Finset.Icc 1 H, K_qb 3 1 t (((r₀ + 2 ^ s * u : ℕ) : ℤ) + X) = K_qb 3 1 t ((r₀ + 2 ^ s * u : ℕ) : ℤ) := hnr
              simp only [h', ↓reduceDIte]
            omega
          have hmem := firstReturn_mem_of_hasFirstReturn hret
          rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
          have h0 : D_qb 3 1 X (firstReturn 3 1 X H (r₀ + 2 ^ s * u)) ((r₀ + 2 ^ s * u : ℕ) : ℤ) = 0 := by
            unfold D_qb; rw [hK]; omega
          exact (hall_D_inv u).mpr hno0 _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hlt'.le⟩) h0
        have hτ : IsStoppingTime (H - s) τ := by
          have hst := firstReturn_isStoppingTime hq3 hb1 X H
          refine ⟨fun u => by have := hst.1 (r₀ + 2 ^ s * u); dsimp only [τ]; omega, fun n hn u₁ u₂ hu => ?_⟩
          have hmod_sn : (r₀ + 2 ^ s * u₁) % 2 ^ (s + n) = (r₀ + 2 ^ s * u₂) % 2 ^ (s + n) := by
            rw [pow_add]
            have h1 : (r₀ + 2 ^ s * u₁) % (2 ^ s * 2 ^ n) = (r₀ + 2 ^ s * (u₁ % 2 ^ n)) % (2 ^ s * 2 ^ n) := by
              have hdiv := Nat.div_add_mod u₁ (2 ^ n)
              conv_lhs => rw [← hdiv, mul_add, ← add_assoc, ← mul_assoc, add_comm r₀, add_assoc]
              rw [Nat.mul_add_mod]
            have h2 : (r₀ + 2 ^ s * u₂) % (2 ^ s * 2 ^ n) = (r₀ + 2 ^ s * (u₂ % 2 ^ n)) % (2 ^ s * 2 ^ n) := by
              have hdiv := Nat.div_add_mod u₂ (2 ^ n)
              conv_lhs => rw [← hdiv, mul_add, ← add_assoc, ← mul_assoc, add_comm r₀, add_assoc]
              rw [Nat.mul_add_mod]
            rw [h1, h2, hu]
          have hiff_fr := hst.2 (s + n) (by omega) (r₀ + 2 ^ s * u₁) (r₀ + 2 ^ s * u₂) hmod_sn
          have hle1 := hs_le_fr u₁
          have hle2 := hs_le_fr u₂
          dsimp only [τ]
          constructor <;> intro h <;> have h' : firstReturn 3 1 X H (r₀ + 2 ^ s * u₁) = s + n ↔ firstReturn 3 1 X H (r₀ + 2 ^ s * u₂) = s + n := hiff_fr <;> omega
        -- Pointwise 1-line AM-GM: termS s (r₀ + 2^s * u) ≤ (99/100)^d * ((qbMart + 1) / 2)!
        let c0 : ℝ := 1 / Real.sqrt 2
        let c1 : ℝ := Real.sqrt (3 / 2)
        have hpos : 0 < c0 + c1 := by dsimp only [c0, c1]; positivity
        have hμ : (c0 + c1) / 2 = rho_half := by
          dsimp only [c0, c1]; unfold rho_half
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]; ring
        have hrho_pos : 0 < rho_half := by unfold rho_half; positivity
        let a_s : ℤ := (T_qb 3 1)^[s] (r₀ : ℤ)
        let b_s : ℤ := (3 : ℤ) ^ (K_qb 3 1 s (r₀ : ℤ))
        have hb_odd : Odd b_s := Odd.pow ⟨1, by ring⟩
        have hpt_u : ∀ u < 2 ^ (H - s),
            termS s (r₀ + 2 ^ s * u) ≤
            (99 / 100 : ℝ) ^ d * ((qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ)) + 1) / 2) := by
          intro u _
          dsimp only [termS]
          by_cases hcond : hasFirstReturn 3 1 X H (r₀ + 2 ^ s * u) ∧ s < firstReturn 3 1 X H (r₀ + 2 ^ s * u)
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            let t := firstReturn 3 1 X H (r₀ + 2 ^ s * u)
            let n := τ u
            have htn : t = s + n := by dsimp only [t, n, τ]; omega
            -- Show d ≤ n via D_qb_step_abs_le!
            have hd_le_n : d ≤ n := by
              have hDt0 : D_qb 3 1 X t ((r₀ + 2 ^ s * u : ℕ) : ℤ) = 0 := by
                have hK := (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn hcond.1)).2
                dsimp only [t]; unfold D_qb; rw [hK]; omega
              have hstep_m : ∀ m : ℕ, |D_qb 3 1 X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                  D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ)| ≤ (m : ℤ) := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm =>
                  have htri : |D_qb 3 1 X (s + (m + 1)) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                      D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ)| ≤
                      |D_qb 3 1 X (s + m + 1) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                       D_qb 3 1 X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ)| +
                      |D_qb 3 1 X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                       D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ)| := by
                    have hrew : D_qb 3 1 X (s + (m + 1)) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                        D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ) =
                        (D_qb 3 1 X (s + m + 1) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                         D_qb 3 1 X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ)) +
                        (D_qb 3 1 X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ) -
                         D_qb 3 1 X s ((r₀ + 2 ^ s * u : ℕ) : ℤ)) := by
                      rw [show s + (m + 1) = s + m + 1 by omega]; ring
                    rw [hrew]; exact abs_add_le _ _
                  have h1 := D_qb_step_abs_le (q := 3) (b := 1) X (s + m) ((r₀ + 2 ^ s * u : ℕ) : ℤ)
                  rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by omega]; linarith
              have hmn := hstep_m n
              rw [← htn, hDt0, zero_sub, abs_neg] at hmn
              have hms : (r₀ + 2 ^ s * u) % 2 ^ s = r₀ % 2 ^ s := Nat.add_mul_mod_self_left _ _ _
              rw [D_qb_modEq_nat hq3 hb1 X s hms] at hmn
              have hnat : (D_qb 3 1 X s (r₀ : ℤ)).natAbs ≤ n := by
                have : ((D_qb 3 1 X s (r₀ : ℤ)).natAbs : ℤ) ≤ (n : ℤ) := by
                  rwa [Int.natCast_natAbs]
                exact_mod_cast this
              exact hnat
            -- Rewrite K(t) - K(s) = K(n, a_s + b_s * u)!
            have hKdiff : K_qb 3 1 t ((r₀ + 2 ^ s * u : ℕ) : ℤ) - K_qb 3 1 s ((r₀ + 2 ^ s * u : ℕ) : ℤ) =
                K_qb 3 1 n (a_s + b_s * (u : ℤ)) := by
              rw [htn, K_qb_add, Nat.add_sub_cancel_left]
              have hcast : ((r₀ + 2 ^ s * u : ℕ) : ℤ) = 2 ^ s * (u : ℤ) + (r₀ : ℤ) := by push_cast; ring
              rw [hcast, (T_qb_iterate_linear hq3 hb1 s (u : ℤ) (r₀ : ℤ)).2]
              congr 1; dsimp only [a_s, b_s]; ring
            let Y := qbMart 3 1 c0 c1 n (a_s + b_s * (u : ℤ))
            have hY_nn : 0 ≤ Y := by dsimp only [Y]; unfold qbMart; dsimp only [c0, c1]; positivity
            have hsq_pow : ∀ (a : ℝ) (k : ℕ), 0 ≤ a → Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
              intro a k ha
              induction k with
              | zero => simp
              | succ k ihk => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ihk]
            have hsq_eq : ((3 : ℝ) ^ (K_qb 3 1 n (a_s + b_s * (u : ℤ))) / (2 : ℝ) ^ n) ^ (1 / 4 : ℝ) =
                (Real.sqrt rho_half) ^ n * Real.sqrt Y := by
              have hKn_le := K_qb_le 3 1 n (a_s + b_s * (u : ℤ))
              have hY_val : rho_half ^ n * Y =
                  Real.sqrt ((3 : ℝ) ^ (K_qb 3 1 n (a_s + b_s * (u : ℤ))) / (2 : ℝ) ^ n) := by
                dsimp only [Y]; unfold qbMart
                rw [hμ, mul_div_cancel₀ _ (pow_ne_zero n (ne_of_gt hrho_pos))]
                dsimp only [c0, c1]
                conv_rhs => rw [Real.sqrt_div (by positivity), hsq_pow 3 _ (by norm_num), hsq_pow 2 _ (by norm_num)]
                rw [one_div, inv_pow, Real.sqrt_div (by norm_num), div_pow]
                have hpow2 : (Real.sqrt 2) ^ n = (Real.sqrt 2) ^ (n - K_qb 3 1 n (a_s + b_s * (u : ℤ))) *
                    (Real.sqrt 2) ^ (K_qb 3 1 n (a_s + b_s * (u : ℤ))) := by
                  rw [← pow_add, Nat.sub_add_cancel hKn_le]
                rw [hpow2]; field_simp
              have hrpow4 : ∀ z : ℝ, 0 ≤ z → z ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt z) := by
                intro z hz
                rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hz]; norm_num
              rw [hrpow4 _ (by positivity), ← hY_val, Real.sqrt_mul (by positivity), hsq_pow rho_half n hrho_pos.le]
            have hsqrt_le : Real.sqrt Y ≤ (Y + 1) / 2 := by
              have hsq : 0 ≤ (Real.sqrt Y - 1) ^ 2 := sq_nonneg _
              have hms : (Real.sqrt Y) ^ 2 = Y := Real.sq_sqrt hY_nn
              nlinarith
            have hpow_le : (Real.sqrt rho_half) ^ n ≤ (99 / 100 : ℝ) ^ d := by
              calc (Real.sqrt rho_half) ^ n ≤ (99 / 100 : ℝ) ^ n :=
                    pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrt_rho_half_le n
                _ ≤ (99 / 100 : ℝ) ^ d := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_le_n
            change ((3 : ℝ) ^ (K_qb 3 1 t ((r₀ + 2 ^ s * u : ℕ) : ℤ) - K_qb 3 1 s ((r₀ + 2 ^ s * u : ℕ) : ℤ)) /
                (2 : ℝ) ^ (t - s)) ^ (1 / 4 : ℝ) ≤ _
            rw [hKdiff, show t - s = n by omega, hsq_eq]
            exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans
              (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          · simp only [hcond, ↓reduceIte]
            have hmart_nn : 0 ≤ qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ)) := by
              unfold qbMart; dsimp only [c0, c1]; positivity
            positivity
        calc finExp (H - s) (fun u => termS s (r₀ + 2 ^ s * u))
            ≤ finExp (H - s) (fun u => (99 / 100 : ℝ) ^ d * ((qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ)) + 1) / 2)) :=
              finExp_mono hpt_u
          _ = (99 / 100 : ℝ) ^ d * ((finExp (H - s) (fun u => qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ))) + 1) / 2) := by
              rw [finExp_const_mul]
              congr 1
              have hhalf : (fun u => (qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ)) + 1) / 2) =
                  (fun u => (1 / 2 : ℝ) * (qbMart 3 1 c0 c1 (τ u) (a_s + b_s * (u : ℤ)) + 1)) :=
                funext fun _ => by ring
              rw [hhalf, finExp_const_mul, finExp_add, finExp_const]; ring
          _ = (99 / 100 : ℝ) ^ d := by
              rw [finExp_affine_stopping_qbMart (H - s) a_s b_s hb_odd hpos τ hτ]; ring
      · -- Some i ∈ Icc 1 s has D(i) = 0, so firstReturn ≤ s, hence termS s = 0 on this fiber!
        have h0 : ∀ u : ℕ, termS s (r₀ + 2 ^ s * u) = 0 := by
          intro u
          dsimp only [termS]
          have hnot : ¬ (hasFirstReturn 3 1 X H (r₀ + 2 ^ s * u) ∧ s < firstReturn 3 1 X H (r₀ + 2 ^ s * u)) := by
            rintro ⟨_, hlt⟩
            have hno_u : ¬ ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i ((r₀ + 2 ^ s * u : ℕ) : ℤ) ≠ 0 :=
              fun h => hno0 ((hall_D_inv u).mp h)
            push Not at hno_u
            obtain ⟨i, hi, hDi0⟩ := hno_u
            have hKi : K_qb 3 1 i (((r₀ + 2 ^ s * u : ℕ) : ℤ) + X) = K_qb 3 1 i ((r₀ + 2 ^ s * u : ℕ) : ℤ) := by
              unfold D_qb at hDi0; omega
            have hle := firstReturn_le_of_mem (H := H) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩) hKi
            have := (Finset.mem_Icc.mp hi).2; omega
          simp only [hnot, ↓reduceIte]
        rw [finExp_congr (fun u _ => h0 u), finExp_const]
        exact finExp_nonneg fun _ _ => by split_ifs <;> positivity
    -- Step 3: Decompose ∑_{s ∈ Ico 1 H} (if ∀ i ∈ Icc 1 s, D(i) ≠ 0 then (99/100)^|D(s)| else 0) into (k, d) visits!
    have hvisit_sum : finExp H (fun r => ∑ s ∈ Finset.Ico 1 H,
          if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
            (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) ≤ 20800 := by
      have hpt_kd : ∀ r : ℕ, r < 2 ^ H →
          (∑ s ∈ Finset.Ico 1 H,
            if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
              (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) ≤
          ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k,
            if arrivedAt3 X H k d r then (99 / 100 : ℝ) ^ d * (waitLen3 X H k r : ℝ) else 0 := by
        intro r _
        have hj0 : isJump3 X 0 r := by unfold isJump3; simp only [Function.iterate_zero, id_eq]; omega
        -- Partition active s ∈ Ico 1 H by k = jumpCount3 X s r ∈ Icc 1 (H - 1)!
        let S_act := (Finset.Ico 1 H).filter (fun s => ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0)
        have hpart_act : S_act = (Finset.Icc 1 (H - 1)).biUnion (fun k => waitSet3 X H k r) := by
          ext s
          simp only [S_act, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, mem_waitSet3]
          constructor
          · rintro ⟨hsIco, hno⟩
            have hs1 := (Finset.mem_Ico.mp hsIco).1
            have hsH := (Finset.mem_Ico.mp hsIco).2
            have hjc1 : 1 ≤ jumpCount3 X s r := by
              have h1 := jumpCount3_mono X hs1 r
              have h2 := jumpCount3_succ X 0 r; simp only [hj0, ↓reduceIte, zero_add] at h2
              have h0 : jumpCount3 X 0 r = 0 := by simp [jumpCount3]
              omega
            have hjc_le : jumpCount3 X s r ≤ H - 1 := by have := jumpCount3_le X s r; omega
            exact ⟨jumpCount3 X s r, ⟨hjc1, hjc_le⟩, hsIco, rfl, hno⟩
          · rintro ⟨_, _, hsIco, _, hno⟩; exact ⟨hsIco, hno⟩
        have hsum_act : (∑ s ∈ Finset.Ico 1 H,
            if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
              (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) =
            ∑ s ∈ S_act, (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs := by
          dsimp only [S_act]; rw [Finset.sum_filter]
        rw [hsum_act, hpart_act, Finset.sum_biUnion]
        · refine Finset.sum_le_sum fun k hk => ?_
          by_cases hne : (waitSet3 X H k r).Nonempty
          · obtain ⟨s0, hs0⟩ := hne
            rcases mem_waitSet3.mp hs0 with ⟨hs0_Ico, hs0_jc, hs0_no0⟩
            let Tset := (Finset.Icc 1 s0).filter (fun t => jumpCount3 X t r = k)
            have hTne : Tset.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hs0_Ico).1, le_rfl⟩, hs0_jc⟩⟩
            let t0 := Tset.min' hTne
            have ht0_mem := Finset.min'_mem Tset hTne
            rcases Finset.mem_filter.mp ht0_mem with ⟨ht0_Icc, ht0_jc⟩
            change jumpCount3 X t0 r = k at ht0_jc
            have ht0_1 : 1 ≤ t0 := (Finset.mem_Icc.mp ht0_Icc).1
            have ht0_le : t0 ≤ s0 := (Finset.mem_Icc.mp ht0_Icc).2
            have ht0_jump : isJump3 X (t0 - 1) r := by
              by_contra hnj
              have hprev : jumpCount3 X (t0 - 1) r = k := by
                have := jumpCount3_succ X (t0 - 1) r
                rw [Nat.sub_add_cancel ht0_1] at this; simp only [hnj, ↓reduceIte, add_zero] at this; omega
              by_cases ht01 : t0 = 1
              · rw [ht01] at hprev; simp [jumpCount3] at hprev; have := (Finset.mem_Icc.mp hk).1; omega
              · have hle := Finset.min'_le Tset (t0 - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩)
                have : t0 ≤ t0 - 1 := hle; omega
            let d0 := (D_qb 3 1 X t0 (r : ℤ)).natAbs
            have hd0_1 : 1 ≤ d0 := Int.natAbs_pos.mpr (hs0_no0 t0 ht0_Icc)
            have hd0_le : d0 ≤ k := by
              have hD_le_jc : ∀ t : ℕ, (D_qb 3 1 X t (r : ℤ)).natAbs ≤ jumpCount3 X t r := by
                intro t
                induction t with
                | zero => simp [D_qb, K_qb, jumpCount3]
                | succ t iht =>
                  rw [jumpCount3_succ]
                  by_cases hj : isJump3 X t r
                  · simp only [hj, ↓reduceIte]
                    have hstep := D_qb_step_abs_le (q := 3) (b := 1) X t (r : ℤ)
                    rw [abs_le] at hstep; omega
                  · simp only [hj, ↓reduceIte, add_zero]
                    rw [D_qb_const_on_no_jump X (show t ≤ t + 1 by omega) r (fun u hu => by
                      have : u = t := by rw [Finset.mem_Ico] at hu; omega
                      rwa [this])]
                    exact iht
              have := hD_le_jc t0; dsimp only [d0]; omega
            have harr : arrivedAt3 X H k d0 r :=
              ⟨t0, Finset.mem_Icc.mpr ⟨ht0_1, by have := (Finset.mem_Ico.mp hs0_Ico).2; omega⟩,
                ht0_jc, ht0_jump, rfl, fun j hj => hs0_no0 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)⟩
            -- Every s ∈ waitSet3 X H k r has D(s) = D(t0), hence |D(s)| = d0!
            have hconst_d : ∀ s ∈ waitSet3 X H k r, (D_qb 3 1 X s (r : ℤ)).natAbs = d0 := by
              intro s hs
              rcases mem_waitSet3.mp hs with ⟨hs_Ico, hs_jc, _⟩
              have ht0_le_s : t0 ≤ s := by
                by_contra hlt
                have h1 := jumpCount3_mono X (show s ≤ t0 - 1 by omega) r
                have h2 := jumpCount3_succ X (t0 - 1) r
                rw [Nat.sub_add_cancel ht0_1] at h2; simp only [ht0_jump, ↓reduceIte] at h2; omega
              have hno_j : ∀ u ∈ Finset.Ico t0 s, ¬ isJump3 X u r := by
                intro u hu hju
                have h1 := jumpCount3_mono X (Finset.mem_Ico.mp hu).1 r
                have h2 := jumpCount3_mono X (show u + 1 ≤ s by have := (Finset.mem_Ico.mp hu).2; omega) r
                have h3 := jumpCount3_succ X u r; simp only [hju, ↓reduceIte] at h3; omega
              rw [D_qb_const_on_no_jump X ht0_le_s r hno_j]
            have hsum_k : ∑ s ∈ waitSet3 X H k r, (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs =
                (99 / 100 : ℝ) ^ d0 * (waitLen3 X H k r : ℝ) := by
              rw [Finset.sum_congr rfl fun s hs => by rw [hconst_d s hs], Finset.sum_const, nsmul_eq_mul, mul_comm]
              rfl
            rw [hsum_k]
            have hsing : (99 / 100 : ℝ) ^ d0 * (waitLen3 X H k r : ℝ) =
                if arrivedAt3 X H k d0 r then (99 / 100 : ℝ) ^ d0 * (waitLen3 X H k r : ℝ) else 0 := by
              simp only [harr, ↓reduceIte]
            conv_lhs => rw [hsing]
            exact Finset.single_le_sum
              (f := fun d => if arrivedAt3 X H k d r then (99 / 100 : ℝ) ^ d * (waitLen3 X H k r : ℝ) else 0)
              (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_Icc.mpr ⟨hd0_1, hd0_le⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · intro k₁ _ k₂ _ hne
          change Disjoint (waitSet3 X H k₁ r) (waitSet3 X H k₂ r)
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          have h1 := (mem_waitSet3.mp hs₁).2.1
          have h2 := (mem_waitSet3.mp hs₂).2.1
          omega
      calc finExp H (fun r => ∑ s ∈ Finset.Ico 1 H,
              if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
                (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0)
          ≤ finExp H (fun r => ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k,
              if arrivedAt3 X H k d r then (99 / 100 : ℝ) ^ d * (waitLen3 X H k r : ℝ) else 0) :=
            finExp_mono hpt_kd
        _ = ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k,
              (99 / 100 : ℝ) ^ d * finExp H (fun r => if arrivedAt3 X H k d r then (waitLen3 X H k r : ℝ) else 0) := by
            rw [finExp_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [finExp_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← finExp_const_mul]
            exact finExp_congr fun _ _ => by split_ifs <;> ring
        _ ≤ ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 k,
              (99 / 100 : ℝ) ^ d * (((e_lte d : ℝ) + 2) * q_kill k d) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_left (waitLen3_exp_le hX (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hd).1) (by positivity)
        _ ≤ ∑ k ∈ Finset.Icc 1 (H - 1), ∑ d ∈ Finset.Icc 1 (H - 1),
              (99 / 100 : ℝ) ^ d * (((e_lte d : ℝ) + 2) * q_kill k d) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2.trans (Finset.mem_Icc.mp hk).2⟩)
              (fun _ _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (q_kill_nonneg _ _)))
        _ = ∑ d ∈ Finset.Icc 1 (H - 1), (99 / 100 : ℝ) ^ d * ((e_lte d : ℝ) + 2) *
              ∑ k ∈ Finset.Icc 1 (H - 1), q_kill k d := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), (99 / 100 : ℝ) ^ d * ((d : ℝ) + 4) * 2 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hgreen : ∑ k ∈ Finset.Icc 1 (H - 1), q_kill k d ≤ 2 := by
              calc ∑ k ∈ Finset.Icc 1 (H - 1), q_kill k d
                  ≤ ∑ k ∈ Finset.Icc 1 H, q_kill k d :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
                      (fun _ _ _ => q_kill_nonneg _ _)
                _ ≤ 2 := q_kill_green_le_two H d hd1
            have helte : (e_lte d : ℝ) + 2 ≤ (d : ℝ) + 4 := by
              have h1 := e_lte_le hd1; have h1r : (e_lte d : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast h1
              linarith
            have h1 : (99 / 100 : ℝ) ^ d * ((e_lte d : ℝ) + 2) ≤ (99 / 100 : ℝ) ^ d * ((d : ℝ) + 4) :=
              mul_le_mul_of_nonneg_left helte (by positivity)
            exact (mul_le_mul_of_nonneg_left hgreen (by positivity)).trans
              (mul_le_mul_of_nonneg_right h1 (by norm_num))
        _ = 2 * ∑ d ∈ Finset.Icc 1 (H - 1), ((d : ℝ) + 4) * (99 / 100 : ℝ) ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * 10400 := mul_le_mul_of_nonneg_left (geom_weighted_99_le (H - 1)) (by norm_num)
        _ = 20800 := by norm_num
    -- Combine Steps 1, 2, 3!
    calc finExp H (fun r =>
            if hasFirstReturn 3 1 X H r then
              let t := firstReturn 3 1 X H r
              (∑ j ∈ Finset.range t,
                (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                  ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
            else 0)
        ≤ finExp H (fun r => 1 + ∑ s ∈ Finset.Ico 1 H, termS s r) := finExp_mono hpt
      _ = 1 + ∑ s ∈ Finset.Ico 1 H, finExp H (termS s) := by
          rw [finExp_add, finExp_const, finExp_sum]
      _ ≤ 1 + ∑ s ∈ Finset.Ico 1 H, finExp H (fun r =>
            if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
              (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) :=
          add_le_add le_rfl (Finset.sum_le_sum hslice)
      _ = 1 + finExp H (fun r => ∑ s ∈ Finset.Ico 1 H,
            if ∀ i ∈ Finset.Icc 1 s, D_qb 3 1 X i (r : ℤ) ≠ 0 then
              (99 / 100 : ℝ) ^ (D_qb 3 1 X s (r : ℤ)).natAbs else 0) := by
          rw [finExp_sum]
      _ ≤ 1 + 20800 := add_le_add le_rfl hvisit_sum
      _ = 20801 := by norm_num

/-- **Foster–Lyapunov `α = 1/4` contraction drift** for `P_ret H` uniformly in `H : ℕ` and `X : ℤ`! -/
private lemma P_ret_quarter_drift (H : ℕ) (X : ℤ) :
    P_ret H (fun Y => |(Y : ℝ)| ^ (1 / 4 : ℝ)) X ≤
      (99 / 100 : ℝ) * |(X : ℝ)| ^ (1 / 4 : ℝ) + 41602 := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  by_cases hX0 : X = 0
  · subst hX0; rw [P_ret_zero]; norm_num
  · by_cases hH0 : H = 0
    · subst hH0
      unfold P_ret; simp only [hX0, ↓reduceIte]
      have h0 : ∀ r < 2 ^ 0, ¬ hasFirstReturn 3 1 X 0 r := by
        intro r _ ⟨t, ht, _⟩; rw [Finset.mem_Icc] at ht; omega
      have hzero : finExp 0 (fun r =>
          if hasFirstReturn 3 1 X 0 r then
            |(((T_qb 3 1)^[firstReturn 3 1 X 0 r] ((r : ℤ) + X) -
              (T_qb 3 1)^[firstReturn 3 1 X 0 r] (r : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ)
          else 0) = 0 := (finExp_congr (g := fun _ => (0 : ℝ)) fun r hr => by simp only [h0 r hr, ↓reduceIte]).trans (finExp_const 0 0)
      rw [hzero]; positivity
    · have hH1 : 1 ≤ H := Nat.pos_of_ne_zero hH0
      by_cases hXev : X % 2 = 0
      · -- Even X ≠ 0: firstReturn = 1, X1 = X/2 (r even) or 3*(X/2) (r odd), exact expectation = rho_quarter * |X|^(1/4)!
        unfold P_ret; simp only [hX0, ↓reduceIte]
        have hret1 : ∀ r : ℕ, hasFirstReturn 3 1 X H r ∧ firstReturn 3 1 X H r = 1 := by
          intro r
          have hK1 : K_qb 3 1 1 ((r : ℤ) + X) = K_qb 3 1 1 (r : ℤ) := by
            unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
            have hmod : ((r : ℤ) + X) % 2 = 0 ↔ (r : ℤ) % 2 = 0 := by omega
            by_cases hr : (r : ℤ) % 2 = 0
            · simp only [hr, hmod.mpr hr, ↓reduceIte]
            · have hnr : ¬ (((r : ℤ) + X) % 2 = 0) := fun h => hr (hmod.mp h)
              simp only [hr, hnr, ↓reduceIte]
          have hmem : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hH1⟩
          refine ⟨⟨1, hmem, hK1⟩, le_antisymm (firstReturn_le_of_mem hmem hK1)
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn ⟨1, hmem, hK1⟩)).1).1⟩
        rw [finExp_split (t := 1) hH1]
        simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have h2X : ((X / 2 : ℤ) : ℝ) = (X : ℝ) / 2 := by
          have : X = 2 * (X / 2) := by omega
          have hz : (X : ℝ) = 2 * ((X / 2 : ℤ) : ℝ) := by exact_mod_cast this
          linarith
        have h0 : finExp (H - 1) (fun u =>
            if hasFirstReturn 3 1 X H (0 + 2 * u) then
              |(((T_qb 3 1)^[firstReturn 3 1 X H (0 + 2 * u)] (((0 + 2 * u : ℕ) : ℤ) + X) -
                (T_qb 3 1)^[firstReturn 3 1 X H (0 + 2 * u)] ((0 + 2 * u : ℕ) : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ)
            else 0) = |(X : ℝ)| ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) := by
          refine (finExp_congr fun u _ => ?_).trans (finExp_const _ _)
          have hr := hret1 (0 + 2 * u)
          simp only [hr.1, hr.2, ↓reduceIte, Function.iterate_one, T_qb]
          have hev1 : ((0 + 2 * u : ℕ) : ℤ) % 2 = 0 := by omega
          have hev2 : (((0 + 2 * u : ℕ) : ℤ) + X) % 2 = 0 := by omega
          simp only [hev1, hev2, ↓reduceIte]
          have hsub : (((0 + 2 * u : ℕ) : ℤ) + X) / 2 - ((0 + 2 * u : ℕ) : ℤ) / 2 = X / 2 := by omega
          rw [hsub, h2X, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.div_rpow (abs_nonneg _) (by norm_num)]
        have h1 : finExp (H - 1) (fun u =>
            if hasFirstReturn 3 1 X H (1 + 2 * u) then
              |(((T_qb 3 1)^[firstReturn 3 1 X H (1 + 2 * u)] (((1 + 2 * u : ℕ) : ℤ) + X) -
                (T_qb 3 1)^[firstReturn 3 1 X H (1 + 2 * u)] ((1 + 2 * u : ℕ) : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ)
            else 0) = (3 : ℝ) ^ (1 / 4 : ℝ) * |(X : ℝ)| ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) := by
          refine (finExp_congr fun u _ => ?_).trans (finExp_const _ _)
          have hr := hret1 (1 + 2 * u)
          simp only [hr.1, hr.2, ↓reduceIte, Function.iterate_one, T_qb]
          have hodd1 : ¬ (((1 + 2 * u : ℕ) : ℤ) % 2 = 0) := by omega
          have hodd2 : ¬ ((((1 + 2 * u : ℕ) : ℤ) + X) % 2 = 0) := by omega
          simp only [hodd1, hodd2, ↓reduceIte]
          have hsub : ((3 : ℕ) * (((1 + 2 * u : ℕ) : ℤ) + X) + 1) / 2 - ((3 : ℕ) * ((1 + 2 * u : ℕ) : ℤ) + 1) / 2 = 3 * (X / 2) := by
            push_cast; omega
          rw [hsub, Int.cast_mul, Int.cast_ofNat, h2X, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc,
            Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (by norm_num) (abs_nonneg _)]
        simp only [zero_add] at h0
        rw [h0, h1]
        have hval : (2 : ℝ)⁻¹ * (|(X : ℝ)| ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) +
            (3 : ℝ) ^ (1 / 4 : ℝ) * |(X : ℝ)| ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ)) =
            rho_quarter * |(X : ℝ)| ^ (1 / 4 : ℝ) := by
          unfold rho_quarter; ring
        rw [hval]
        have hle := mul_le_mul_of_nonneg_right rho_quarter_le (by positivity : 0 ≤ |(X : ℝ)| ^ (1 / 4 : ℝ))
        linarith
      · -- Odd X: X1 = M * X + V_t - U_t, so |X1|^(1/4) ≤ M^(1/4) * |X|^(1/4) + U_t^(1/4) + V_t^(1/4)!
        have hXodd : X % 2 = 1 := by omega
        unfold P_ret; simp only [hX0, ↓reduceIte]
        let Ufn (r : ℕ) : ℝ :=
          if hasFirstReturn 3 1 X H r then
            let t := firstReturn 3 1 X H r
            (∑ j ∈ Finset.range t,
              (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
          else 0
        let Vfn (r : ℕ) : ℝ :=
          if hasFirstReturn 3 1 X H r then
            let t := firstReturn 3 1 X H r
            (∑ j ∈ Finset.range t,
              (isOddBit ((T_qb 3 1)^[j] ((r : ℤ) + X)) : ℝ) *
                ((3 : ℝ) ^ (K_qb 3 1 t ((r : ℤ) + X) - K_qb 3 1 (j + 1) ((r : ℤ) + X)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
          else 0
        let Mfn (r : ℕ) : ℝ :=
          ((3 : ℝ) ^ (K_qb 3 1 (firstReturn 3 1 X H r) (r : ℤ)) / (2 : ℝ) ^ (firstReturn 3 1 X H r)) ^ (1 / 4 : ℝ)
        have hpt : ∀ r < 2 ^ H,
            (if hasFirstReturn 3 1 X H r then
              |(((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
                (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ)
            else 0) ≤ |(X : ℝ)| ^ (1 / 4 : ℝ) * Mfn r + Ufn r + Vfn r := by
          intro r _
          by_cases hret : hasFirstReturn 3 1 X H r
          · simp only [hret, ↓reduceIte]
            let t := firstReturn 3 1 X H r
            have hKt : K_qb 3 1 t ((r : ℤ) + X) = K_qb 3 1 t (r : ℤ) :=
              (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn hret)).2
            let S_y := ∑ j ∈ Finset.range t, (isOddBit ((T_qb 3 1)^[j] ((r : ℤ) + X)) : ℝ) *
                ((3 : ℝ) ^ (K_qb 3 1 t ((r : ℤ) + X) - K_qb 3 1 (j + 1) ((r : ℤ) + X)) / (2 : ℝ) ^ (t - j))
            let S_x := ∑ j ∈ Finset.range t, (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))
            have hSy_nn : 0 ≤ S_y := Finset.sum_nonneg fun _ _ => by positivity
            have hSx_nn : 0 ≤ S_x := Finset.sum_nonneg fun _ _ => by positivity
            have hdiff_real : (((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ) : ℤ) : ℝ) =
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * (X : ℝ) + S_y - S_x := by
              rw [Int.cast_sub, T_qb_iterate_exact_real hq3 hb1 t ((r : ℤ) + X),
                T_qb_iterate_exact_real hq3 hb1 t (r : ℤ), hKt, Int.cast_one, one_mul, one_mul]
              push_cast; dsimp only [S_y, S_x]; rw [hKt]; ring
            have habs_le : |(((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ) : ℤ) : ℝ)| ≤
                ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * |(X : ℝ)| + S_x + S_y := by
              rw [hdiff_real]
              calc |((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * (X : ℝ) + S_y - S_x|
                  ≤ |((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * (X : ℝ) + S_y| + |S_x| := abs_sub _ _
                _ ≤ |((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * (X : ℝ)| + |S_y| + |S_x| :=
                    add_le_add (abs_add_le _ _) le_rfl
                _ = ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * |(X : ℝ)| + S_x + S_y := by
                    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t),
                      abs_of_nonneg hSy_nn, abs_of_nonneg hSx_nn]; ring
            have h3sum := rpow_quarter_sum_le ({0, 1, 2} : Finset ℕ)
              (fun i => if i = 0 then ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ)) / (2 : ℝ) ^ t) * |(X : ℝ)|
                        else if i = 1 then S_x else S_y)
              (fun i _ => by split_ifs <;> positivity)
            simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
              Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
              Finset.sum_singleton, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
              show (2 : ℕ) ≠ 1 by decide] at h3sum
            have hrpow := (Real.rpow_le_rpow (abs_nonneg _) habs_le (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
              (by simpa [add_assoc] using h3sum)
            rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hrpow
            dsimp only [Mfn, Ufn, Vfn]
            simp only [hret, ↓reduceIte]
            dsimp only [t, S_x, S_y] at hrpow
            linarith
          · simp only [hret, ↓reduceIte]
            dsimp only [Mfn, Ufn, Vfn]; simp only [hret, ↓reduceIte]; positivity
        -- Bound 1: finExp H Mfn ≤ 99 / 100 via qbMart_optional_stopping!
        have hM_le : finExp H Mfn ≤ 99 / 100 := by
          let c0 : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
          let c1 : ℝ := (3 / 2 : ℝ) ^ (1 / 4 : ℝ)
          have hpos : 0 < c0 + c1 := by dsimp only [c0, c1]; positivity
          have hμ : (c0 + c1) / 2 = rho_quarter := by
            dsimp only [c0, c1]; unfold rho_quarter
            rw [Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
            ring
          have hrho_pos : 0 < rho_quarter := by unfold rho_quarter; positivity
          have host := qbMart_optional_stopping hq3 hb1 hpos H (firstReturn 3 1 X H)
            (firstReturn_isStoppingTime hq3 hb1 X H)
          have hle_m : ∀ r < 2 ^ H, Mfn r ≤ (99 / 100 : ℝ) * qbMart 3 1 c0 c1 (firstReturn 3 1 X H r) (r : ℤ) := by
            intro r _
            let t := firstReturn 3 1 X H r
            have ht1 : 1 ≤ t := by
              dsimp only [t]; unfold firstReturn
              split_ifs with h
              · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1
              · exact hH1
            have hrel : Mfn r = rho_quarter ^ t * qbMart 3 1 c0 c1 t (r : ℤ) := by
              dsimp only [Mfn]; unfold qbMart
              rw [hμ, mul_div_cancel₀ _ (pow_ne_zero t (ne_of_gt hrho_pos))]
              dsimp only [c0, c1]
              have hK_le := K_qb_le 3 1 t (r : ℤ)
              rw [Real.div_rpow (by positivity) (by positivity),
                Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
                Real.div_rpow (by norm_num) (by norm_num),
                div_pow, div_pow, one_pow,
                ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
              have hsum2 : (1 / 4 : ℝ) * ((t - K_qb 3 1 t (r : ℤ) : ℕ) : ℝ) +
                  (1 / 4 : ℝ) * (K_qb 3 1 t (r : ℤ) : ℝ) = (t : ℝ) * (1 / 4 : ℝ) := by
                rw [Nat.cast_sub hK_le]; ring
              rw [div_mul_div_comm, one_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsum2,
                mul_comm (1 / 4 : ℝ) (K_qb 3 1 t (r : ℤ) : ℝ)]
            rw [hrel]
            have hpow : rho_quarter ^ t ≤ 99 / 100 := by
              calc rho_quarter ^ t ≤ (99 / 100 : ℝ) ^ t := pow_le_pow_left₀ hrho_pos.le rho_quarter_le t
                _ ≤ (99 / 100 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
                _ = 99 / 100 := pow_one _
            exact mul_le_mul_of_nonneg_right hpow (by unfold qbMart; dsimp only [c0, c1]; positivity)
          calc finExp H Mfn
              ≤ finExp H (fun r => (99 / 100 : ℝ) * qbMart 3 1 c0 c1 (firstReturn 3 1 X H r) (r : ℤ)) := finExp_mono hle_m
            _ = (99 / 100 : ℝ) * finExp H (fun r => qbMart 3 1 c0 c1 (firstReturn 3 1 X H r) (r : ℤ)) := finExp_const_mul H _ _
            _ = 99 / 100 := by rw [host, mul_one]
        -- Bound 2: finExp H Ufn ≤ 20801!
        have hU_le : finExp H Ufn ≤ 20801 := U_quarter_exp_le hXodd H
        -- Bound 3: finExp H Vfn ≤ 20801 via finExp_shift_mod H X + U_quarter_exp_le (-X)!
        have hV_le : finExp H Vfn ≤ 20801 := by
          have hnegX_odd : (-X) % 2 = 1 := by omega
          have hUneg := U_quarter_exp_le hnegX_odd H
          have hshift : finExp H Vfn =
              finExp H (fun r =>
                if hasFirstReturn 3 1 (-X) H r then
                  let t := firstReturn 3 1 (-X) H r
                  (∑ j ∈ Finset.range t,
                    (isOddBit ((T_qb 3 1)^[j] (r : ℤ)) : ℝ) *
                      ((3 : ℝ) ^ (K_qb 3 1 t (r : ℤ) - K_qb 3 1 (j + 1) (r : ℤ)) / (2 : ℝ) ^ (t - j))) ^ (1 / 4 : ℝ)
                else 0) := by
            conv_rhs => rw [← finExp_shift_mod H X]
            refine finExp_congr fun r _ => ?_
            let r' : ℕ := (((r : ℤ) + X) % (2 ^ H : ℤ)).toNat
            have h2H : (0 : ℤ) < (2 ^ H : ℤ) := by positivity
            have hr'_z : (r' : ℤ) = ((r : ℤ) + X) % (2 ^ H : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt h2H))
            let qk : ℤ := ((r : ℤ) + X) / (2 ^ H : ℤ)
            have hrel_a : (r : ℤ) + X = 2 ^ H * qk + (r' : ℤ) := by
              dsimp only [qk]; rw [hr'_z]; linarith [Int.mul_ediv_add_emod ((r : ℤ) + X) (2 ^ H : ℤ)]
            have hrel_b : (r : ℤ) = 2 ^ H * qk + ((r' : ℤ) + (-X)) := by linarith
            have hK_eq : ∀ s ≤ H,
                K_qb 3 1 s ((r : ℤ) + X) = K_qb 3 1 s (r' : ℤ) ∧
                K_qb 3 1 s (r : ℤ) = K_qb 3 1 s ((r' : ℤ) + (-X)) := by
              intro s hs
              have hpow : (2 : ℤ) ^ H = 2 ^ s * 2 ^ (H - s) := by rw [← pow_add, Nat.add_sub_cancel' hs]
              have ha : (r : ℤ) + X = 2 ^ s * (2 ^ (H - s) * qk) + (r' : ℤ) := by rw [hrel_a, hpow]; ring
              have hb : (r : ℤ) = 2 ^ s * (2 ^ (H - s) * qk) + ((r' : ℤ) + (-X)) := by rw [hrel_b, hpow]; ring
              exact ⟨by conv_lhs => rw [ha]; exact (T_qb_iterate_linear hq3 hb1 s _ _).1,
                     by conv_lhs => rw [hb]; exact (T_qb_iterate_linear hq3 hb1 s _ _).1⟩
            have hiff : hasFirstReturn 3 1 X H r ↔ hasFirstReturn 3 1 (-X) H r' := by
              unfold hasFirstReturn
              constructor <;> rintro ⟨t, ht, hK⟩ <;> refine ⟨t, ht, ?_⟩
              · have h := hK_eq t (Finset.mem_Icc.mp ht).2; omega
              · have h := hK_eq t (Finset.mem_Icc.mp ht).2; omega
            dsimp only [Vfn]
            by_cases h1 : hasFirstReturn 3 1 X H r
            · have h2 := hiff.mp h1
              change (if hasFirstReturn 3 1 X H r then
                  (∑ j ∈ Finset.range (firstReturn 3 1 X H r),
                    (isOddBit ((T_qb 3 1)^[j] ((r : ℤ) + X)) : ℝ) *
                      ((3 : ℝ) ^ (K_qb 3 1 (firstReturn 3 1 X H r) ((r : ℤ) + X) - K_qb 3 1 (j + 1) ((r : ℤ) + X)) /
                        (2 : ℝ) ^ (firstReturn 3 1 X H r - j))) ^ (1 / 4 : ℝ)
                else 0) =
                if hasFirstReturn 3 1 (-X) H r' then
                  (∑ j ∈ Finset.range (firstReturn 3 1 (-X) H r'),
                    (isOddBit ((T_qb 3 1)^[j] (r' : ℤ)) : ℝ) *
                      ((3 : ℝ) ^ (K_qb 3 1 (firstReturn 3 1 (-X) H r') (r' : ℤ) - K_qb 3 1 (j + 1) (r' : ℤ)) /
                        (2 : ℝ) ^ (firstReturn 3 1 (-X) H r' - j))) ^ (1 / 4 : ℝ)
                else 0
              simp only [h1, h2, ↓reduceIte]
              have hfeq : firstReturn 3 1 X H r = firstReturn 3 1 (-X) H r' := by
                have hmem1 := firstReturn_mem_of_hasFirstReturn h1
                rcases Finset.mem_filter.mp hmem1 with ⟨hIcc1, hK1⟩
                have hmem2 := firstReturn_mem_of_hasFirstReturn h2
                rcases Finset.mem_filter.mp hmem2 with ⟨hIcc2, hK2⟩
                have hle1 : firstReturn 3 1 (-X) H r' ≤ firstReturn 3 1 X H r := by
                  have hk := hK_eq (firstReturn 3 1 X H r) (Finset.mem_Icc.mp hIcc1).2
                  exact firstReturn_le_of_mem hIcc1 (by omega)
                have hle2 : firstReturn 3 1 X H r ≤ firstReturn 3 1 (-X) H r' := by
                  have hk := hK_eq (firstReturn 3 1 (-X) H r') (Finset.mem_Icc.mp hIcc2).2
                  exact firstReturn_le_of_mem hIcc2 (by omega)
                exact le_antisymm hle2 hle1
              rw [hfeq]
              let t := firstReturn 3 1 (-X) H r'
              have htH : t ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn h2)).1).2
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt : j < t := Finset.mem_range.mp hj
              have hbit_eq : isOddBit ((T_qb 3 1)^[j] ((r : ℤ) + X)) = isOddBit ((T_qb 3 1)^[j] (r' : ℤ)) := by
                have h1' := K_qb_succ 3 1 j ((r : ℤ) + X)
                have h2' := K_qb_succ 3 1 j (r' : ℤ)
                have hk1 := (hK_eq j (by omega)).1
                have hk2 := (hK_eq (j + 1) (by omega)).1
                omega
              rw [hbit_eq, (hK_eq t htH).1, (hK_eq (j + 1) (by omega)).1]
            · have h2 : ¬ hasFirstReturn 3 1 (-X) H r' := fun h => h1 (hiff.mpr h)
              change (if hasFirstReturn 3 1 X H r then _ else (0 : ℝ)) = if hasFirstReturn 3 1 (-X) H r' then _ else 0
              simp only [h1, h2, ↓reduceIte]
          rw [hshift]; exact hUneg
        calc finExp H (fun r =>
                if hasFirstReturn 3 1 X H r then
                  |(((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
                    (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ)
                else 0)
            ≤ finExp H (fun r => |(X : ℝ)| ^ (1 / 4 : ℝ) * Mfn r + Ufn r + Vfn r) := finExp_mono hpt
          _ = |(X : ℝ)| ^ (1 / 4 : ℝ) * finExp H Mfn + finExp H Ufn + finExp H Vfn := by
              rw [finExp_add, finExp_add, finExp_const_mul]
          _ ≤ |(X : ℝ)| ^ (1 / 4 : ℝ) * (99 / 100) + 20801 + 20801 :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hM_le (by positivity)) hU_le) hV_le
          _ = (99 / 100 : ℝ) * |(X : ℝ)| ^ (1 / 4 : ℝ) + 41602 := by ring

/-! ### Block 2.4: Log Drift, 1/2/3-Step Irreducibility, and Telescoping Potential -/

/-- Finite Jensen's inequality for `Real.log` on `finExp H`. -/
private lemma finExp_log_le {H : ℕ} {f : ℕ → ℝ} (hf : ∀ r < 2 ^ H, 0 < f r) :
    finExp H (fun r => Real.log (f r)) ≤ Real.log (finExp H f) := by
  have hμ_pos : 0 < finExp H f := by
    unfold finExp
    refine mul_pos (by positivity) (Finset.sum_pos (fun r hr => hf r (Finset.mem_range.mp hr)) ?_)
    exact ⟨0, Finset.mem_range.mpr (pow_pos (by omega) H)⟩
  have hpt : ∀ r < 2 ^ H, Real.log (f r) ≤ Real.log (finExp H f) + (f r / finExp H f - 1) := by
    intro r hr
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf r hr) hμ_pos)
    rw [Real.log_div (ne_of_gt (hf r hr)) (ne_of_gt hμ_pos)] at hlog
    linarith
  calc finExp H (fun r => Real.log (f r))
      ≤ finExp H (fun r => Real.log (finExp H f) + (f r / finExp H f - 1)) := finExp_mono hpt
    _ = Real.log (finExp H f) + (finExp H f / finExp H f - 1) := by
        have hrew : (fun r => Real.log (finExp H f) + (f r / finExp H f - 1)) =
            (fun r => (Real.log (finExp H f) - 1) + (finExp H f)⁻¹ * f r) := funext fun _ => by ring
        rw [hrew, finExp_add, finExp_const, finExp_const_mul]; field_simp [ne_of_gt hμ_pos]; ring
    _ = Real.log (finExp H f) := by rw [div_self (ne_of_gt hμ_pos)]; ring

private noncomputable def psiLog (X : ℤ) : ℝ := Real.log (1 + |(X : ℝ)|)

private lemma psiLog_nonneg (X : ℤ) : 0 ≤ psiLog X :=
  Real.log_nonneg (by linarith [abs_nonneg (X : ℝ)])

private lemma P_ret_psiLog_bounds (H : ℕ) {X : ℤ} (hX : X ≠ 0) :
    P_ret H psiLog X ≤ psiLog X + 4 * Real.log 41604 ∧
    (((200 * 41603 : ℕ) ^ 4 : ℕ) < X.natAbs →
      P_ret H psiLog X ≤ psiLog X - 4 * Real.log (200 / 199)) := by
  let f : ℕ → ℝ := fun r =>
    if hasFirstReturn 3 1 X H r then
      (1 + |(((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
        (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)|) ^ (1 / 4 : ℝ)
    else 1
  have hf_pos : ∀ r < 2 ^ H, 0 < f r := fun r _ => by dsimp only [f]; split_ifs <;> positivity
  have hP_eq : P_ret H psiLog X = 4 * finExp H (fun r => Real.log (f r)) := by
    unfold P_ret; simp only [hX, ↓reduceIte]
    rw [← finExp_const_mul]
    refine finExp_congr fun r _ => ?_
    dsimp only [f, psiLog]
    split_ifs
    · rw [Real.log_rpow (by linarith [abs_nonneg (((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
        (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)])]; ring
    · rw [Real.log_one, mul_zero]
  have hf_le : finExp H f ≤ (99 / 100 : ℝ) * |(X : ℝ)| ^ (1 / 4 : ℝ) + 41603 := by
    have hpt : ∀ r < 2 ^ H, f r ≤ 1 + if hasFirstReturn 3 1 X H r then
        |(((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
          (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)| ^ (1 / 4 : ℝ) else 0 := by
      intro r _
      dsimp only [f]
      split_ifs
      · have h2 := rpow_quarter_sum_le ({0, 1} : Finset ℕ)
          (fun i => if i = 0 then (1 : ℝ) else |(((T_qb 3 1)^[firstReturn 3 1 X H r] ((r : ℤ) + X) -
            (T_qb 3 1)^[firstReturn 3 1 X H r] (r : ℤ) : ℤ) : ℝ)|)
          (fun i _ => by split_ifs <;> positivity)
        simpa using h2
      · linarith
    have hstep := (finExp_mono hpt).trans_eq (by rw [finExp_add, finExp_const])
    have hP_q := P_ret_quarter_drift H X
    unfold P_ret at hP_q; simp only [hX, ↓reduceIte] at hP_q
    linarith
  have hμ_pos : 0 < finExp H f := by
    unfold finExp
    exact mul_pos (by positivity) (Finset.sum_pos (fun r hr => hf_pos r (Finset.mem_range.mp hr))
      ⟨0, Finset.mem_range.mpr (pow_pos (by omega) H)⟩)
  have hjensen : P_ret H psiLog X ≤ 4 * Real.log (finExp H f) := by
    rw [hP_eq]; exact mul_le_mul_of_nonneg_left (finExp_log_le hf_pos) (by norm_num)
  have h1X_pos : (0 : ℝ) < 1 + |(X : ℝ)| := by linarith [abs_nonneg (X : ℝ)]
  have h4log_eq : 4 * Real.log ((1 + |(X : ℝ)|) ^ (1 / 4 : ℝ)) = psiLog X := by
    unfold psiLog; rw [Real.log_rpow h1X_pos]; ring
  have hX_le_1X : |(X : ℝ)| ^ (1 / 4 : ℝ) ≤ (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)
  have h1_le_1X : (1 : ℝ) ≤ (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg (X : ℝ)]) (by norm_num)
  constructor
  · have hbound : finExp H f ≤ 41604 * (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ) := by nlinarith
    calc P_ret H psiLog X
        ≤ 4 * Real.log (finExp H f) := hjensen
      _ ≤ 4 * Real.log (41604 * (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hμ_pos hbound) (by norm_num)
      _ = 4 * Real.log 41604 + 4 * Real.log ((1 + |(X : ℝ)|) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity)]; ring
      _ = psiLog X + 4 * Real.log 41604 := by rw [h4log_eq]; ring
  · intro hbig
    have hX_gt : ((200 * 41603 : ℝ)) ^ (4 : ℕ) < |(X : ℝ)| := by
      have h1 : (((200 * 41603 : ℕ) ^ 4 : ℕ) : ℝ) < (X.natAbs : ℝ) := by exact_mod_cast hbig
      have h2 : (X.natAbs : ℝ) = |(X : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hpow_eq : (((200 * 41603 : ℕ) ^ 4 : ℕ) : ℝ) = ((200 * 41603 : ℝ)) ^ (4 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_mul]; norm_num
      rwa [h2, hpow_eq] at h1
    have hX14 : (200 * 41603 : ℝ) ≤ |(X : ℝ)| ^ (1 / 4 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hX_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at hr
    have hbound : finExp H f ≤ (199 / 200 : ℝ) * (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ) := by nlinarith
    calc P_ret H psiLog X
        ≤ 4 * Real.log (finExp H f) := hjensen
      _ ≤ 4 * Real.log ((199 / 200 : ℝ) * (1 + |(X : ℝ)|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hμ_pos hbound) (by norm_num)
      _ = 4 * Real.log (199 / 200) + 4 * Real.log ((1 + |(X : ℝ)|) ^ (1 / 4 : ℝ)) := by
          rw [Real.log_mul (by norm_num) (by positivity)]; ring
      _ = psiLog X - 4 * Real.log (200 / 199) := by
          rw [h4log_eq, show (199 / 200 : ℝ) = (200 / 199 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring

/-- Nonzero indicator `1_{X ≠ 0}`. -/
private def indNZ (X : ℤ) : ℝ := if X = 0 then 0 else 1

/-- `m`-step hitting probability of `0` under `P_ret H`. -/
private noncomputable def hitProb (H : ℕ) : ℕ → ℤ → ℝ
  | 0, X => if X = 0 then 1 else 0
  | m + 1, X => if X = 0 then 1 else P_ret H (hitProb H m) X

private lemma hitProb_nonneg (H m : ℕ) (X : ℤ) : 0 ≤ hitProb H m X := by
  induction m generalizing X with
  | zero => unfold hitProb; split_ifs <;> norm_num
  | succ m ih =>
    unfold hitProb
    split_ifs
    · norm_num
    · exact P_ret_nonneg ih X

private lemma hitProb_mono_H {H₁ H₂ : ℕ} (hH : H₁ ≤ H₂) (m : ℕ) (X : ℤ) :
    hitProb H₁ m X ≤ hitProb H₂ m X := by
  induction m generalizing X with
  | zero => exact le_rfl
  | succ m ih =>
    unfold hitProb
    split_ifs
    · exact le_rfl
    · exact (P_ret_mono ih X).trans (P_ret_mono_H hH (hitProb_nonneg H₂ m) X)

private lemma hitProb_neg_symm (H m : ℕ) (X : ℤ) : hitProb H m (-X) = hitProb H m X := by
  induction m generalizing X with
  | zero => unfold hitProb; by_cases h : X = 0 <;> simp [h]
  | succ m ih =>
    unfold hitProb
    by_cases h : X = 0
    · simp [h]
    · have hn : -X ≠ 0 := neg_ne_zero.mpr h
      simp only [h, hn, ↓reduceIte]
      rw [P_ret_neg_symm]
      have hfn : (fun Y => hitProb H m (-Y)) = hitProb H m := funext ih
      rw [hfn]

private lemma P_ret_iter_indNZ_le (H m : ℕ) (X : ℤ) :
    (P_ret H)^[m] indNZ X ≤ 1 - hitProb H m X := by
  induction m generalizing X with
  | zero => unfold indNZ hitProb; by_cases h : X = 0 <;> simp [h]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases hX0 : X = 0
    · subst hX0; rw [P_ret_zero]; unfold hitProb; simp
    · unfold hitProb; simp only [hX0, ↓reduceIte]
      calc P_ret H ((P_ret H)^[m] indNZ) X
          ≤ P_ret H (fun Y => 1 - hitProb H m Y) X := P_ret_mono ih X
        _ = P_ret H (fun _ => 1) X - P_ret H (hitProb H m) X := P_ret_sub H _ _ X
        _ ≤ 1 - P_ret H (hitProb H m) X := sub_le_sub_right (P_ret_le_one H X) _

/-- Explicit 1/2/3-step downward irreducibility at horizon `H = 3`:
for every `X : ℤ`, `|X| ≤ N ⟹ (1/8)^N ≤ hitProb 3 N X`! -/
private lemma hitProb_three_lb (N : ℕ) : ∀ X : ℤ, X.natAbs ≤ N → (1 / 8 : ℝ) ^ N ≤ hitProb 3 N X := by
  -- Single-witness lower bound on P_ret 3: if r₀ < 8 returns to X1, then (1/8) * g X1 ≤ P_ret 3 g X!
  have hwit : ∀ (X : ℤ) (g : ℤ → ℝ), (∀ Y, 0 ≤ g Y) → X ≠ 0 →
      ∀ (r₀ : ℕ), r₀ < 8 → hasFirstReturn 3 1 X 3 r₀ →
      (1 / 8 : ℝ) * g ((T_qb 3 1)^[firstReturn 3 1 X 3 r₀] ((r₀ : ℤ) + X) -
        (T_qb 3 1)^[firstReturn 3 1 X 3 r₀] (r₀ : ℤ)) ≤ P_ret 3 g X := by
    intro X g hg hX r₀ hr₀ hret
    unfold P_ret; simp only [hX, ↓reduceIte]; unfold finExp
    rw [show ((2 ^ 3 : ℝ))⁻¹ = (1 / 8 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsing := Finset.single_le_sum
      (f := fun r : ℕ => if hasFirstReturn 3 1 X 3 r then
        g ((T_qb 3 1)^[firstReturn 3 1 X 3 r] ((r : ℤ) + X) - (T_qb 3 1)^[firstReturn 3 1 X 3 r] (r : ℤ)) else 0)
      (fun _ _ => by
        split_ifs
        · exact hg _
        · exact le_rfl)
      (Finset.mem_range.mpr (by omega : r₀ < 2 ^ 3))
    simpa only [hret, ↓reduceIte] using hsing
  induction N with
  | zero =>
    intro X hX
    have hX0 : X = 0 := by omega
    subst hX0; unfold hitProb; simp
  | succ N ih =>
    intro X hX
    by_cases hX0 : X = 0
    · subst hX0; unfold hitProb; simp only [↓reduceIte]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · -- Reduce to X > 0 via hitProb_neg_symm!
      suffices hpos : ∀ Y : ℤ, 0 < Y → Y.natAbs ≤ N + 1 → (1 / 8 : ℝ) ^ (N + 1) ≤ hitProb 3 (N + 1) Y by
        rcases lt_or_gt_of_ne hX0 with hneg | hgt
        · rw [← hitProb_neg_symm]; exact hpos (-X) (by omega) (by rw [Int.natAbs_neg]; exact hX)
        · exact hpos X hgt hX
      intro Y hYpos hYle
      have hYne : Y ≠ 0 := by omega
      unfold hitProb; simp only [hYne, ↓reduceIte]
      rw [pow_succ']
      -- Split into the 4 explicit rules for Y > 0!
      by_cases hYev : Y % 2 = 0
      · -- Rule 1: Y even → r₀ = 0, firstReturn = 1, Y1 = Y / 2!
        have hK1 : K_qb 3 1 1 ((0 : ℤ) + Y) = K_qb 3 1 1 0 := by
          unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit, zero_add]
          simp [hYev]
        have hret : hasFirstReturn 3 1 Y 3 0 := ⟨1, by decide, hK1⟩
        have hfr1 : firstReturn 3 1 Y 3 0 = 1 := le_antisymm (firstReturn_le_of_mem (by decide) hK1)
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn hret)).1).1
        have hY1 : (T_qb 3 1)^[1] ((0 : ℤ) + Y) - (T_qb 3 1)^[1] 0 = Y / 2 := by
          simp only [Function.iterate_one, T_qb, zero_add, hYev, ↓reduceIte]; omega
        have hleN : (Y / 2).natAbs ≤ N := by omega
        calc (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ N
            ≤ (1 / 8 : ℝ) * hitProb 3 N (Y / 2) := mul_le_mul_of_nonneg_left (ih (Y / 2) hleN) (by norm_num)
          _ = (1 / 8 : ℝ) * hitProb 3 N ((T_qb 3 1)^[firstReturn 3 1 Y 3 0] ((0 : ℤ) + Y) -
                (T_qb 3 1)^[firstReturn 3 1 Y 3 0] 0) := by rw [hfr1, hY1]
          _ ≤ P_ret 3 (hitProb 3 N) Y := hwit Y (hitProb 3 N) (hitProb_nonneg 3 N) hYne 0 (by omega) hret
      · by_cases hY1 : Y = 1
        · -- Rule 2: Y = 1 → r₀ = 4, firstReturn = 3, Y1 = 0!
          subst hY1
          have hK3 : K_qb 3 1 3 ((4 : ℤ) + 1) = K_qb 3 1 3 4 := by decide
          have hK1 : K_qb 3 1 1 ((4 : ℤ) + 1) ≠ K_qb 3 1 1 4 := by decide
          have hK2 : K_qb 3 1 2 ((4 : ℤ) + 1) ≠ K_qb 3 1 2 4 := by decide
          have hret : hasFirstReturn 3 1 1 3 4 := ⟨3, by decide, hK3⟩
          have hfr3 : firstReturn 3 1 1 3 4 = 3 := by
            have hmem := firstReturn_mem_of_hasFirstReturn hret
            rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
            have h1 := (Finset.mem_Icc.mp hIcc).1
            have h2 := (Finset.mem_Icc.mp hIcc).2
            rcases (show firstReturn 3 1 1 3 4 = 1 ∨ firstReturn 3 1 1 3 4 = 2 ∨ firstReturn 3 1 1 3 4 = 3 by omega) with h | h | h
            · rw [h] at hK; exact False.elim (hK1 hK)
            · rw [h] at hK; exact False.elim (hK2 hK)
            · exact h
          have hT3 : (T_qb 3 1)^[3] ((4 : ℤ) + 1) - (T_qb 3 1)^[3] 4 = 0 := by decide
          calc (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ N
              ≤ (1 / 8 : ℝ) * hitProb 3 N 0 := mul_le_mul_of_nonneg_left (ih 0 (by omega)) (by norm_num)
            _ = (1 / 8 : ℝ) * hitProb 3 N ((T_qb 3 1)^[firstReturn 3 1 1 3 4] ((4 : ℤ) + 1) -
                  (T_qb 3 1)^[firstReturn 3 1 1 3 4] 4) := by rw [hfr3, hT3]
            _ ≤ P_ret 3 (hitProb 3 N) 1 := hwit 1 (hitProb 3 N) (hitProb_nonneg 3 N) hYne 4 (by omega) hret
        · by_cases hY4 : Y % 4 = 3
          · -- Rule 3: Y ≥ 3, Y % 4 = 3 → r₀ = 2, firstReturn = 2, Y1 = (3*Y - 1)/4!
            have h2_step : (T_qb 3 1)^[1] (2 : ℤ) = 1 ∧ (T_qb 3 1)^[2] (2 : ℤ) = 2 ∧
                K_qb 3 1 1 (2 : ℤ) = 0 ∧ K_qb 3 1 2 (2 : ℤ) = 1 := by decide
            have h2Y1 : (T_qb 3 1)^[1] ((2 : ℤ) + Y) = (3 * Y + 7) / 2 := by
              simp only [Function.iterate_one, T_qb]
              have hne : ¬ (((2 : ℤ) + Y) % 2 = 0) := by omega
              simp only [hne, ↓reduceIte]; ring_nf
            have h2Y2 : (T_qb 3 1)^[2] ((2 : ℤ) + Y) = (3 * Y + 7) / 4 := by
              rw [Function.iterate_succ_apply', h2Y1]
              unfold T_qb
              have hev : ((3 * Y + 7) / 2) % 2 = 0 := by omega
              simp only [hev, ↓reduceIte]; omega
            have hK2Y1 : K_qb 3 1 1 ((2 : ℤ) + Y) = 1 := by
              unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
              have hne : ¬ (((2 : ℤ) + Y) % 2 = 0) := by omega
              simp only [hne, ↓reduceIte]
            have hK2Y2 : K_qb 3 1 2 ((2 : ℤ) + Y) = 1 := by
              rw [K_qb_succ, hK2Y1, h2Y1]; unfold isOddBit
              have hev : ((3 * Y + 7) / 2) % 2 = 0 := by omega
              simp only [hev, ↓reduceIte, add_zero]
            have hret : hasFirstReturn 3 1 Y 3 2 := ⟨2, by decide, by simp only [Nat.cast_ofNat]; rw [hK2Y2, h2_step.2.2.2]⟩
            have hfr2 : firstReturn 3 1 Y 3 2 = 2 := by
              have hle := firstReturn_le_of_mem (q := 3) (b := 1) (δ := Y) (H := 3) (r := 2)
                (by decide : 2 ∈ Finset.Icc 1 3) (by simp only [Nat.cast_ofNat]; rw [hK2Y2, h2_step.2.2.2])
              have hmem := firstReturn_mem_of_hasFirstReturn hret
              rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
              have h1 := (Finset.mem_Icc.mp hIcc).1
              by_cases hEq1 : firstReturn 3 1 Y 3 2 = 1
              · rw [hEq1] at hK; simp only [Nat.cast_ofNat] at hK; rw [hK2Y1, h2_step.2.2.1] at hK; omega
              · omega
            have hY1_eq : (T_qb 3 1)^[2] ((2 : ℤ) + Y) - (T_qb 3 1)^[2] 2 = (3 * Y - 1) / 4 := by
              rw [h2Y2, h2_step.2.1]; omega
            have hleN : ((3 * Y - 1) / 4).natAbs ≤ N := by omega
            calc (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ N
                ≤ (1 / 8 : ℝ) * hitProb 3 N ((3 * Y - 1) / 4) := mul_le_mul_of_nonneg_left (ih _ hleN) (by norm_num)
              _ = (1 / 8 : ℝ) * hitProb 3 N ((T_qb 3 1)^[firstReturn 3 1 Y 3 2] (((2 : ℕ) : ℤ) + Y) -
                    (T_qb 3 1)^[firstReturn 3 1 Y 3 2] ((2 : ℕ) : ℤ)) := by simp only [Nat.cast_ofNat]; rw [hfr2, hY1_eq]
              _ ≤ P_ret 3 (hitProb 3 N) Y := hwit Y (hitProb 3 N) (hitProb_nonneg 3 N) hYne 2 (by omega) hret
          · -- Rule 4: Y ≥ 5, Y % 4 = 1 → r₀ = 1, firstReturn = 2, Y1 = (3*Y + 1)/4!
            have hY4' : Y % 4 = 1 := by omega
            have hY5 : 5 ≤ Y := by omega
            have h1_step : (T_qb 3 1)^[1] (1 : ℤ) = 2 ∧ (T_qb 3 1)^[2] (1 : ℤ) = 1 ∧
                K_qb 3 1 1 (1 : ℤ) = 1 ∧ K_qb 3 1 2 (1 : ℤ) = 1 := by decide
            have h1Y1 : (T_qb 3 1)^[1] ((1 : ℤ) + Y) = (Y + 1) / 2 := by
              simp only [Function.iterate_one, T_qb]
              have hev : ((1 : ℤ) + Y) % 2 = 0 := by omega
              simp only [hev, ↓reduceIte]; ring_nf
            have h1Y2 : (T_qb 3 1)^[2] ((1 : ℤ) + Y) = (3 * Y + 5) / 4 := by
              rw [Function.iterate_succ_apply', h1Y1]
              unfold T_qb
              have hodd : ¬ (((Y + 1) / 2) % 2 = 0) := by omega
              simp only [hodd, ↓reduceIte]; omega
            have hK1Y1 : K_qb 3 1 1 ((1 : ℤ) + Y) = 0 := by
              unfold K_qb; simp only [Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq, isOddBit]
              have hev : ((1 : ℤ) + Y) % 2 = 0 := by omega
              simp only [hev, ↓reduceIte]
            have hK1Y2 : K_qb 3 1 2 ((1 : ℤ) + Y) = 1 := by
              rw [K_qb_succ, hK1Y1, h1Y1]; unfold isOddBit
              have hodd : ¬ (((Y + 1) / 2) % 2 = 0) := by omega
              simp only [hodd, ↓reduceIte, zero_add]
            have hret : hasFirstReturn 3 1 Y 3 1 := ⟨2, by decide, by simp only [Nat.cast_one]; rw [hK1Y2, h1_step.2.2.2]⟩
            have hfr2 : firstReturn 3 1 Y 3 1 = 2 := by
              have hle := firstReturn_le_of_mem (q := 3) (b := 1) (δ := Y) (H := 3) (r := 1)
                (by decide : 2 ∈ Finset.Icc 1 3) (by simp only [Nat.cast_one]; rw [hK1Y2, h1_step.2.2.2])
              have hmem := firstReturn_mem_of_hasFirstReturn hret
              rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
              have h1 := (Finset.mem_Icc.mp hIcc).1
              by_cases hEq1 : firstReturn 3 1 Y 3 1 = 1
              · rw [hEq1] at hK; simp only [Nat.cast_one] at hK; rw [hK1Y1, h1_step.2.2.1] at hK; omega
              · omega
            have hY1_eq : (T_qb 3 1)^[2] ((1 : ℤ) + Y) - (T_qb 3 1)^[2] 1 = (3 * Y + 1) / 4 := by
              rw [h1Y2, h1_step.2.1]; omega
            have hleN : ((3 * Y + 1) / 4).natAbs ≤ N := by omega
            calc (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ N
                ≤ (1 / 8 : ℝ) * hitProb 3 N ((3 * Y + 1) / 4) := mul_le_mul_of_nonneg_left (ih _ hleN) (by norm_num)
              _ = (1 / 8 : ℝ) * hitProb 3 N ((T_qb 3 1)^[firstReturn 3 1 Y 3 1] (((1 : ℕ) : ℤ) + Y) -
                    (T_qb 3 1)^[firstReturn 3 1 Y 3 1] ((1 : ℕ) : ℤ)) := by simp only [Nat.cast_one]; rw [hfr2, hY1_eq]
              _ ≤ P_ret 3 (hitProb 3 N) Y := hwit Y (hitProb 3 N) (hitProb_nonneg 3 N) hYne 1 (by omega) hret

/-- Uniform expected number of excursions before absorption:
`∑_{m < M} (P_ret H)^[m] indNZ X ≤ A * log(1 + |X|) + B` uniformly in `H ≥ 3, M, X`! -/
private lemma P_ret_expected_excursions_le :
    ∃ (A B : ℝ), 0 < A ∧ 0 < B ∧ ∀ (H : ℕ), 3 ≤ H → ∀ (M : ℕ) (X : ℤ),
      ∑ m ∈ Finset.range M, (P_ret H)^[m] indNZ X ≤ A * Real.log (1 + |(X : ℝ)|) + B := by
  let κ : ℝ := 4 * Real.log (200 / 199)
  let D₀ : ℝ := 4 * Real.log 41604
  obtain ⟨m_star, hm_nat_pos, hm_ge⟩ : ∃ m_star : ℕ, 0 < m_star ∧ (200 * 41603) ^ 4 ≤ m_star :=
    ⟨(200 * 41603) ^ 4, by positivity, le_rfl⟩
  let p_star : ℝ := (1 / 8 : ℝ) ^ m_star
  have hκ_pos : 0 < κ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hD0_pos : 0 < D₀ := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hp_pos : 0 < p_star := by dsimp only [p_star]; positivity
  let A : ℝ := 1 / κ
  let B : ℝ := ((1 + D₀ / κ) / p_star) * (m_star : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hm_pos : (0 : ℝ) < (m_star : ℝ) := by exact_mod_cast hm_nat_pos
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  refine ⟨A, B, hA_pos, hB_pos, fun H hH M X => ?_⟩
  let V : ℤ → ℝ := fun Y =>
    A * psiLog Y + ((1 + D₀ / κ) / p_star) * ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Y
  have hV_nn : ∀ Y : ℤ, 0 ≤ V Y := fun Y =>
    add_nonneg (mul_nonneg hA_pos.le (psiLog_nonneg Y))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
        P_ret_iter_nonneg H j (fun Z => by unfold indNZ; split_ifs <;> norm_num) Y))
  have hV_le : ∀ Y : ℤ, V Y ≤ A * Real.log (1 + |(Y : ℝ)|) + B := by
    intro Y
    dsimp only [V, psiLog, B]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Y
        ≤ ∑ _ ∈ Finset.range m_star, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          P_ret_iter_le_one H j (fun Z => by unfold indNZ; split_ifs <;> norm_num) Y
      _ = (m_star : ℝ) := by simp
  -- Core Lyapunov drift inequality: indNZ Y ≤ V Y - P_ret H V Y for ALL Y : ℤ!
  have hdrift : ∀ Y : ℤ, indNZ Y ≤ V Y - P_ret H V Y := by
    intro Y
    by_cases hY0 : Y = 0
    · subst hY0
      have hV0 : V 0 = 0 := by
        dsimp only [V, psiLog]; rw [Int.cast_zero, abs_zero, add_zero, Real.log_one, mul_zero, zero_add]
        have hsum0 : ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by
            cases j with
            | zero => unfold indNZ; simp
            | succ j => rw [Function.iterate_succ_apply', P_ret_zero]
        rw [hsum0, mul_zero]
      rw [hV0, P_ret_zero]; unfold indNZ; simp
    · have hsum_diff : (∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Y) -
          P_ret H (fun Z => ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Z) Y =
          indNZ Y - (P_ret H)^[m_star] indNZ Y := by
        rw [P_ret_sum]
        have hshift : ∑ j ∈ Finset.range m_star, P_ret H ((P_ret H)^[j] indNZ) Y =
            ∑ j ∈ Finset.range m_star, (P_ret H)^[j + 1] indNZ Y :=
          Finset.sum_congr rfl fun j _ => by rw [← Function.iterate_succ_apply' (P_ret H) j indNZ]
        rw [hshift]
        have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n, (P_ret H)^[j] indNZ Y) -
            (∑ j ∈ Finset.range n, (P_ret H)^[j + 1] indNZ Y) = indNZ Y - (P_ret H)^[n] indNZ Y := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
        exact htele m_star
      have hV_diff : V Y - P_ret H V Y =
          A * (psiLog Y - P_ret H psiLog Y) +
          ((1 + D₀ / κ) / p_star) * (indNZ Y - (P_ret H)^[m_star] indNZ Y) := by
        dsimp only [V]
        rw [P_ret_add, P_ret_const_mul, P_ret_const_mul]
        have h1 : ((1 + D₀ / κ) / p_star) * ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Y -
            ((1 + D₀ / κ) / p_star) * P_ret H (fun Z => ∑ j ∈ Finset.range m_star, (P_ret H)^[j] indNZ Z) Y =
            ((1 + D₀ / κ) / p_star) * (indNZ Y - (P_ret H)^[m_star] indNZ Y) := by
          rw [← mul_sub, hsum_diff]
        linarith
      rw [hV_diff]
      have hind1 : indNZ Y = 1 := by unfold indNZ; simp [hY0]
      rw [hind1]
      obtain ⟨hglob, hfar⟩ := P_ret_psiLog_bounds H hY0
      by_cases hsmall : Y.natAbs ≤ m_star
      · have hhit : p_star ≤ hitProb H m_star Y :=
          (hitProb_three_lb m_star Y hsmall).trans (hitProb_mono_H hH m_star Y)
        have hdiff_ge : p_star ≤ 1 - (P_ret H)^[m_star] indNZ Y := by
          have := P_ret_iter_indNZ_le H m_star Y; linarith
        have hterm1 : -(D₀ / κ) ≤ A * (psiLog Y - P_ret H psiLog Y) := by
          dsimp only [A, D₀, κ] at hglob ⊢
          have : -D₀ ≤ psiLog Y - P_ret H psiLog Y := by linarith
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / κ)
          linarith [show (1 / κ) * (-D₀) = -(D₀ / κ) by ring]
        have hterm2 : 1 + D₀ / κ ≤ ((1 + D₀ / κ) / p_star) * (1 - (P_ret H)^[m_star] indNZ Y) := by
          have hmul := mul_le_mul_of_nonneg_left hdiff_ge (by positivity : (0 : ℝ) ≤ (1 + D₀ / κ) / p_star)
          rwa [div_mul_cancel₀ _ (ne_of_gt hp_pos)] at hmul
        linarith
      · push Not at hsmall
        have hfar' := hfar (lt_of_le_of_lt hm_ge hsmall)
        have hterm1 : 1 ≤ A * (psiLog Y - P_ret H psiLog Y) := by
          dsimp only [A, κ] at hfar' ⊢
          have : κ ≤ psiLog Y - P_ret H psiLog Y := by linarith
          have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / κ)
          rwa [one_div_mul_cancel (ne_of_gt hκ_pos)] at hmul
        have hterm2 : 0 ≤ ((1 + D₀ / κ) / p_star) * (1 - (P_ret H)^[m_star] indNZ Y) := by
          have hle1 := P_ret_iter_le_one H m_star (g := indNZ) (fun Z => by unfold indNZ; split_ifs <;> norm_num) Y
          exact mul_nonneg (by positivity) (by linarith)
        linarith
  -- Apply (P_ret H)^[m] to hdrift and telescope over m ∈ range M!
  have hstep_m : ∀ m : ℕ, (P_ret H)^[m] indNZ X ≤ (P_ret H)^[m] V X - (P_ret H)^[m + 1] V X := by
    intro m
    calc (P_ret H)^[m] indNZ X
        ≤ (P_ret H)^[m] (fun Y => V Y - P_ret H V Y) X := P_ret_iter_mono H m hdrift X
      _ = (P_ret H)^[m] V X - (P_ret H)^[m] (P_ret H V) X := P_ret_iter_sub H m V (P_ret H V) X
      _ = (P_ret H)^[m] V X - (P_ret H)^[m + 1] V X := by rw [Function.iterate_succ_apply]
  have htele_M : ∑ m ∈ Finset.range M, ((P_ret H)^[m] V X - (P_ret H)^[m + 1] V X) =
      V X - (P_ret H)^[M] V X := by
    induction M with
    | zero => simp
    | succ M ihM => rw [Finset.sum_range_succ, ihM]; ring
  calc ∑ m ∈ Finset.range M, (P_ret H)^[m] indNZ X
      ≤ ∑ m ∈ Finset.range M, ((P_ret H)^[m] V X - (P_ret H)^[m + 1] V X) :=
        Finset.sum_le_sum fun m _ => hstep_m m
    _ = V X - (P_ret H)^[M] V X := htele_M
    _ ≤ V X := sub_le_self _ (P_ret_iter_nonneg H M hV_nn X)
    _ ≤ A * Real.log (1 + |(X : ℝ)|) + B := hV_le X

/-! ### Block 2.5: Finite-Horizon Induction and Pillar 1, Theorem 2 -/

/-- Finite-horizon Strong Markov induction linking `1 - c_plus X h` to `∑_{m < h} (P_ret L)^[m] indNZ X`! -/
private lemma one_sub_c_plus_le_excursion_sum {L : ℕ} (hL : 1 ≤ L) :
    ∀ h : ℕ, h ≤ L → ∀ X : ℤ,
      1 - c_plus X h ≤
        if X = 0 then 0 else
          (((L - h : ℕ) : ℝ) / (L : ℝ)) +
            (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range h, (P_ret L)^[m] indNZ X := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hhL X
    by_cases hX0 : X = 0
    · subst hX0
      simp only [↓reduceIte]
      have hc1 : c_plus 0 h = 1 := by
        unfold c_plus; rw [c_qb_eq_finExp]
        refine (finExp_congr fun r _ => ?_).trans (finExp_const h 1)
        have hc : coalPred_qb 3 1 0 h (r : ℤ) := by unfold coalPred_qb; simp
        simp only [hc, ↓reduceIte]
      linarith
    · simp only [hX0, ↓reduceIte]
      by_cases hh0 : h = 0
      · subst hh0
        have hc0 : c_plus X 0 = 0 := by
          unfold c_plus; rw [c_qb_eq_finExp]
          refine (finExp_congr fun r _ => ?_).trans (finExp_const 0 0)
          have hnc : ¬ coalPred_qb 3 1 X 0 (r : ℤ) := by
            unfold coalPred_qb; simp only [Function.iterate_zero, id_eq]; omega
          simp only [hnc, ↓reduceIte]
        rw [hc0, sub_zero, Nat.sub_zero, div_self (ne_of_gt hL_pos), Finset.range_zero,
          Finset.sum_empty, mul_zero, add_zero]
      · have hh1 : 1 ≤ h := Nat.pos_of_ne_zero hh0
        -- Use c_qb_firstReturn_decomp at horizon h, lift to horizon L!
        have hdecomp : 1 - c_plus X h =
            finExp h (fun r =>
              if hasFirstReturn 3 1 X h r then
                let t := firstReturn 3 1 X h r
                1 - c_plus ((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ)) (h - t)
              else 1) := by
          unfold c_plus
          rw [c_qb_firstReturn_decomp hq3 hb1 X hh1]
          conv_lhs => rw [← finExp_const h 1]
          unfold finExp; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun r _ => by
            by_cases hr : hasFirstReturn 3 1 X h r
            · simp only [hr, ↓reduceIte]
            · simp only [hr, ↓reduceIte, sub_zero]
        have hper_h : ∀ r₁ r₂ : ℕ, r₁ % 2 ^ h = r₂ % 2 ^ h →
            (if hasFirstReturn 3 1 X h r₁ then
              1 - c_plus ((T_qb 3 1)^[firstReturn 3 1 X h r₁] ((r₁ : ℤ) + X) -
                (T_qb 3 1)^[firstReturn 3 1 X h r₁] (r₁ : ℤ)) (h - firstReturn 3 1 X h r₁)
            else 1) =
            (if hasFirstReturn 3 1 X h r₂ then
              1 - c_plus ((T_qb 3 1)^[firstReturn 3 1 X h r₂] ((r₂ : ℤ) + X) -
                (T_qb 3 1)^[firstReturn 3 1 X h r₂] (r₂ : ℤ)) (h - firstReturn 3 1 X h r₂)
            else 1) := by
          intro r₁ r₂ hmod
          have hK_le : ∀ s ≤ h, K_qb 3 1 s ((r₁ : ℤ) + X) = K_qb 3 1 s ((r₂ : ℤ) + X) ∧
              K_qb 3 1 s (r₁ : ℤ) = K_qb 3 1 s (r₂ : ℤ) := by
            intro s hs
            have hms : r₁ % 2 ^ s = r₂ % 2 ^ s := by
              rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 hs),
                ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 hs), hmod]
            exact ⟨K_qb_modEq_nat hq3 hb1 s X hms, by simpa using K_qb_modEq_nat hq3 hb1 s 0 hms⟩
          have hiff : hasFirstReturn 3 1 X h r₁ ↔ hasFirstReturn 3 1 X h r₂ := by
            unfold hasFirstReturn
            constructor <;> rintro ⟨t, ht, hK⟩ <;> refine ⟨t, ht, ?_⟩
            · have := hK_le t (Finset.mem_Icc.mp ht).2; omega
            · have := hK_le t (Finset.mem_Icc.mp ht).2; omega
          by_cases h1 : hasFirstReturn 3 1 X h r₁
          · have h2 := hiff.mp h1
            simp only [h1, h2, ↓reduceIte]
            have hst := firstReturn_isStoppingTime hq3 hb1 X h
            have ht1_le := hst.1 r₁
            have hmt1 : r₁ % 2 ^ (firstReturn 3 1 X h r₁) = r₂ % 2 ^ (firstReturn 3 1 X h r₁) := by
              rw [← Nat.mod_mod_of_dvd r₁ (Nat.pow_dvd_pow 2 ht1_le),
                ← Nat.mod_mod_of_dvd r₂ (Nat.pow_dvd_pow 2 ht1_le), hmod]
            have hfeq : firstReturn 3 1 X h r₂ = firstReturn 3 1 X h r₁ :=
              (hst.2 (firstReturn 3 1 X h r₁) ht1_le r₁ r₂ hmt1).mp rfl
            rw [hfeq]
            let t := firstReturn 3 1 X h r₁
            have hKt : K_qb 3 1 t ((r₁ : ℤ) + X) = K_qb 3 1 t (r₁ : ℤ) :=
              (Finset.mem_filter.mp (firstReturn_mem_of_hasFirstReturn h1)).2
            have hdiff_mod : ∀ (r : ℕ), r % 2 ^ t = r₁ % 2 ^ t →
                (T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ) =
                (T_qb 3 1)^[t] (((r₁ % 2 ^ t : ℕ) : ℤ) + X) - (T_qb 3 1)^[t] ((r₁ % 2 ^ t : ℕ) : ℤ) := by
              intro r hm
              have hdecomp' : (r : ℤ) = 2 ^ t * ((r / 2 ^ t : ℕ) : ℤ) + ((r₁ % 2 ^ t : ℕ) : ℤ) := by
                rw [← hm]; exact_mod_cast (Nat.div_add_mod r (2 ^ t)).symm
              have hadd' : (r : ℤ) + X = 2 ^ t * ((r / 2 ^ t : ℕ) : ℤ) + (((r₁ % 2 ^ t : ℕ) : ℤ) + X) := by
                linarith
              have hKm : K_qb 3 1 t (((r₁ % 2 ^ t : ℕ) : ℤ) + X) = K_qb 3 1 t ((r₁ % 2 ^ t : ℕ) : ℤ) := by
                have hm1 : (r₁ % 2 ^ t) % 2 ^ t = r₁ % 2 ^ t := Nat.mod_mod _ _
                have hK0 : K_qb 3 1 t ((r₁ % 2 ^ t : ℕ) : ℤ) = K_qb 3 1 t (r₁ : ℤ) := by
                  simpa using K_qb_modEq_nat hq3 hb1 t 0 hm1
                rw [K_qb_modEq_nat hq3 hb1 t X hm1, hK0]; exact hKt
              rw [hadd', hdecomp', (T_qb_iterate_linear hq3 hb1 t _ _).2, (T_qb_iterate_linear hq3 hb1 t _ _).2, hKm]; ring
            rw [hdiff_mod r₁ rfl, hdiff_mod r₂ hmt1.symm]
          · have h2 : ¬ hasFirstReturn 3 1 X h r₂ := fun hp => h1 (hiff.mpr hp)
            simp only [h1, h2, ↓reduceIte]
        rw [hdecomp, finExp_lift hhL _ hper_h]
        -- Pointwise comparison on r < 2^L!
        have hpt : ∀ r < 2 ^ L,
            (if hasFirstReturn 3 1 X h r then
              let t := firstReturn 3 1 X h r
              1 - c_plus ((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ)) (h - t)
            else 1) ≤
            (((L - h : ℕ) : ℝ) / (L : ℝ)) +
            ((firstReturn 3 1 X L r : ℝ) / (L : ℝ)) +
            (481 / Real.sqrt (L : ℝ)) *
              (if hasFirstReturn 3 1 X L r then
                let t := firstReturn 3 1 X L r
                ∑ m ∈ Finset.range (h - 1),
                  (P_ret L)^[m] indNZ ((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ))
              else 0) := by
          intro r _
          by_cases hreth : hasFirstReturn 3 1 X h r
          · have hreth' := hreth
            obtain ⟨t0, ht0, hK0⟩ := hreth'
            have hretL : hasFirstReturn 3 1 X L r :=
              ⟨t0, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht0).1, (Finset.mem_Icc.mp ht0).2.trans hhL⟩, hK0⟩
            have hfeq : firstReturn 3 1 X L r = firstReturn 3 1 X h r := by
              have hmem1 := firstReturn_mem_of_hasFirstReturn hreth
              rcases Finset.mem_filter.mp hmem1 with ⟨hIcc1, hK1⟩
              have hle1 := firstReturn_le_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc1).1, (Finset.mem_Icc.mp hIcc1).2.trans hhL⟩) hK1
              have hmem2 := firstReturn_mem_of_hasFirstReturn hretL
              rcases Finset.mem_filter.mp hmem2 with ⟨hIcc2, hK2⟩
              have hle2 := firstReturn_le_of_mem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc2).1, hle1.trans (Finset.mem_Icc.mp hIcc1).2⟩) hK2
              exact le_antisymm hle1 hle2
            simp only [hreth, hretL, hfeq, ↓reduceIte]
            let t := firstReturn 3 1 X h r
            have hmem1 := firstReturn_mem_of_hasFirstReturn hreth
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem1).1).1
            have hth : t ≤ h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem1).1).2
            let X1 := (T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ)
            have hih := ih (h - t) (by omega) (by omega) X1
            by_cases hX10 : X1 = 0
            · have hih0 : 1 - c_plus X1 (h - t) ≤ 0 := by
                have htmp := hih; simp only [hX10, ↓reduceIte] at htmp; rwa [hX10]
              have hnn : 0 ≤ (((L - h : ℕ) : ℝ) / (L : ℝ)) + ((t : ℝ) / (L : ℝ)) +
                  (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m] indNZ X1 := by
                have hsn : 0 ≤ ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m] indNZ X1 :=
                  Finset.sum_nonneg fun m _ => P_ret_iter_nonneg L m (fun Z => by unfold indNZ; split_ifs <;> norm_num) X1
                positivity
              exact hih0.trans hnn
            · simp only [hX10, ↓reduceIte] at hih
              have hfrac : (((L - (h - t) : ℕ) : ℝ) / (L : ℝ)) =
                  (((L - h : ℕ) : ℝ) / (L : ℝ)) + ((t : ℝ) / (L : ℝ)) := by
                have hnat : L - (h - t) = (L - h) + t := by omega
                rw [hnat, Nat.cast_add, add_div]
              have hsum_mono : ∑ m ∈ Finset.range (h - t), (P_ret L)^[m] indNZ X1 ≤
                  ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m] indNZ X1 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun m _ _ => P_ret_iter_nonneg L m (fun Z => by unfold indNZ; split_ifs <;> norm_num) X1)
              rw [hfrac] at hih
              exact hih.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_mono (by positivity)))
          · simp only [hreth, ↓reduceIte]
            have hh_le_fr : h ≤ firstReturn 3 1 X L r := by
              by_contra hlt
              have hlt' : firstReturn 3 1 X L r < h := by omega
              have hretL : hasFirstReturn 3 1 X L r := by
                by_contra hnr
                have : firstReturn 3 1 X L r = L := by
                  unfold firstReturn
                  have h' : ¬ ∃ t ∈ Finset.Icc 1 L, K_qb 3 1 t ((r : ℤ) + X) = K_qb 3 1 t (r : ℤ) := hnr
                  simp only [h', ↓reduceDIte]
                omega
              have hmem := firstReturn_mem_of_hasFirstReturn hretL
              rcases Finset.mem_filter.mp hmem with ⟨hIcc, hK⟩
              exact hreth ⟨firstReturn 3 1 X L r, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hlt'.le⟩, hK⟩
            have h1_le : (1 : ℝ) ≤ (((L - h : ℕ) : ℝ) / (L : ℝ)) + ((firstReturn 3 1 X L r : ℝ) / (L : ℝ)) := by
              have hnat : L ≤ (L - h) + firstReturn 3 1 X L r := by omega
              have hreal : (L : ℝ) ≤ ((L - h : ℕ) : ℝ) + (firstReturn 3 1 X L r : ℝ) := by exact_mod_cast hnat
              rw [← add_div, one_le_div hL_pos]; exact hreal
            have hnn_sum : 0 ≤ (481 / Real.sqrt (L : ℝ)) *
                (if hasFirstReturn 3 1 X L r then
                  ∑ m ∈ Finset.range (h - 1),
                    (P_ret L)^[m] indNZ ((T_qb 3 1)^[firstReturn 3 1 X L r] ((r : ℤ) + X) -
                      (T_qb 3 1)^[firstReturn 3 1 X L r] (r : ℤ))
                else 0) := by
              refine mul_nonneg (by positivity) ?_
              split_ifs
              · exact Finset.sum_nonneg fun m _ => P_ret_iter_nonneg L m (fun Z => by unfold indNZ; split_ifs <;> norm_num) _
              · exact le_rfl
            linarith
        -- Take finExp L of hpt!
        have hfr_exp : finExp L (fun r => (firstReturn 3 1 X L r : ℝ) / (L : ℝ)) ≤ 481 / Real.sqrt (L : ℝ) := by
          have hdiv : (fun r => (firstReturn 3 1 X L r : ℝ) / (L : ℝ)) =
              (fun r => ((L : ℝ))⁻¹ * (firstReturn 3 1 X L r : ℝ)) := funext fun _ => by ring
          rw [hdiv, finExp_const_mul]
          calc ((L : ℝ))⁻¹ * finExp L (fun r => (firstReturn 3 1 X L r : ℝ))
              ≤ ((L : ℝ))⁻¹ * (481 * Real.sqrt (L : ℝ)) :=
                mul_le_mul_of_nonneg_left (firstReturn_exp_le hX0 hL) (by positivity)
            _ = 481 / Real.sqrt (L : ℝ) := by
                have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
                field_simp [ne_of_gt hL_pos, ne_of_gt hsqrt_pos]; linarith
        have hPret_term : finExp L (fun r =>
              if hasFirstReturn 3 1 X L r then
                ∑ m ∈ Finset.range (h - 1),
                  (P_ret L)^[m] indNZ ((T_qb 3 1)^[firstReturn 3 1 X L r] ((r : ℤ) + X) -
                    (T_qb 3 1)^[firstReturn 3 1 X L r] (r : ℤ))
              else 0) = ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m + 1] indNZ X := by
          have hP : P_ret L (fun Y => ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m] indNZ Y) X =
              ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m + 1] indNZ X := by
            rw [P_ret_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [← Function.iterate_succ_apply' (P_ret L) m indNZ]
          rw [← hP]; unfold P_ret; simp only [hX0, ↓reduceIte]
        have hsum_shift : (1 : ℝ) + ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m + 1] indNZ X =
            ∑ m ∈ Finset.range h, (P_ret L)^[m] indNZ X := by
          conv_rhs => rw [← Nat.sub_add_cancel hh1, Finset.sum_range_succ']
          have hind1 : (P_ret L)^[0] indNZ X = 1 := by simp [indNZ, hX0]
          rw [hind1, add_comm]
        calc finExp L (fun r =>
                if hasFirstReturn 3 1 X h r then
                  let t := firstReturn 3 1 X h r
                  1 - c_plus ((T_qb 3 1)^[t] ((r : ℤ) + X) - (T_qb 3 1)^[t] (r : ℤ)) (h - t)
                else 1)
            ≤ finExp L (fun r => (((L - h : ℕ) : ℝ) / (L : ℝ)) +
                ((firstReturn 3 1 X L r : ℝ) / (L : ℝ)) +
                (481 / Real.sqrt (L : ℝ)) *
                  (if hasFirstReturn 3 1 X L r then
                    ∑ m ∈ Finset.range (h - 1),
                      (P_ret L)^[m] indNZ ((T_qb 3 1)^[firstReturn 3 1 X L r] ((r : ℤ) + X) -
                        (T_qb 3 1)^[firstReturn 3 1 X L r] (r : ℤ))
                  else 0)) := finExp_mono hpt
          _ = (((L - h : ℕ) : ℝ) / (L : ℝ)) +
              finExp L (fun r => (firstReturn 3 1 X L r : ℝ) / (L : ℝ)) +
              (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m + 1] indNZ X := by
              rw [finExp_add, finExp_add, finExp_const, finExp_const_mul, hPret_term]
          _ ≤ (((L - h : ℕ) : ℝ) / (L : ℝ)) + (481 / Real.sqrt (L : ℝ)) +
              (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range (h - 1), (P_ret L)^[m + 1] indNZ X :=
              add_le_add (add_le_add le_rfl hfr_exp) le_rfl
          _ = (((L - h : ℕ) : ℝ) / (L : ℝ)) +
              (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range h, (P_ret L)^[m] indNZ X := by
              rw [← hsum_shift]; ring

/-- **Pillar 1, Theorem 2 (`Wave 282B Thms 2A–2C & 3A`):**
Complete self-contained Foster–Lyapunov uniform coalescence rate for `3x ± 1`:
there exists an absolute constant `C₁ > 0` such that for ALL `L ≥ 1` and ALL `δ ∈ ℤ \ {0}`,
$$
  \frac{1}{\sqrt{2(L+1)}} \;\le\; 1 - c_+^{(\delta)}(L) \;=\; 1 - c_-^{(\delta)}(L)
  \;\le\; \frac{C_1 \log(|\delta| + 2)}{\sqrt{L}}.
$$
Zero Tao black boxes, zero MeasureTheory — 100% exact finite probability on `Fin (2^L)`! -/
theorem theorem_foster_lyapunov_uniform_coalescence_rate :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (L : ℕ), 1 ≤ L → ∀ (δ : ℤ), δ ≠ 0 →
        1 / Real.sqrt (2 * ((L : ℝ) + 1)) ≤ 1 - c_plus δ L ∧
        1 - c_plus δ L = 1 - c_minus δ L ∧
        1 - c_plus δ L ≤ C₁ * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) := by
  obtain ⟨A, B, hA_pos, hB_pos, hex⟩ := P_ret_expected_excursions_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ : ℝ := max (481 * (A + B / Real.log 2)) (Real.sqrt 2 / Real.log 2)
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₁, hC1_pos, fun L hL δ hδ => ?_⟩
  have hlb := one_sub_c_plus_lb L hL δ hδ
  have hsymm : 1 - c_plus δ L = 1 - c_minus δ L := by
    unfold c_plus c_minus
    rw [c_qb_neg_b (q := 3) (b := 1) ⟨1, rfl⟩ ⟨0, by ring⟩ δ L]
  refine ⟨hlb, hsymm, ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (|(δ : ℝ)| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg (δ : ℝ)])
  have hlog_pos : 0 < Real.log (|(δ : ℝ)| + 2) := hlog2_pos.trans_le hlog_ge
  have hlog1_le : Real.log (1 + |(δ : ℝ)|) ≤ Real.log (|(δ : ℝ)| + 2) :=
    Real.log_le_log (by linarith [abs_nonneg (δ : ℝ)]) (by linarith)
  by_cases hL3 : 3 ≤ L
  · have hbound := one_sub_c_plus_le_excursion_sum hL L le_rfl δ
    simp only [hδ, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_div, zero_add] at hbound
    have hsum := hex L hL3 L δ
    have hAB : A * Real.log (1 + |(δ : ℝ)|) + B ≤ (A + B / Real.log 2) * Real.log (|(δ : ℝ)| + 2) := by
      have hB_le : B ≤ (B / Real.log 2) * Real.log (|(δ : ℝ)| + 2) := by
        have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ B / Real.log 2)
        rwa [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
      have hA_le : A * Real.log (1 + |(δ : ℝ)|) ≤ A * Real.log (|(δ : ℝ)| + 2) :=
        mul_le_mul_of_nonneg_left hlog1_le hA_pos.le
      linarith
    have hC1_ge : 481 * (A + B / Real.log 2) ≤ C₁ := le_max_left _ _
    calc 1 - c_plus δ L
        ≤ (481 / Real.sqrt (L : ℝ)) * ∑ m ∈ Finset.range L, (P_ret L)^[m] indNZ δ := hbound
      _ ≤ (481 / Real.sqrt (L : ℝ)) * (A * Real.log (1 + |(δ : ℝ)|) + B) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (481 / Real.sqrt (L : ℝ)) * ((A + B / Real.log 2) * Real.log (|(δ : ℝ)| + 2)) :=
          mul_le_mul_of_nonneg_left hAB (by positivity)
      _ = (481 * (A + B / Real.log 2)) * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) := by ring
      _ ≤ C₁ * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_ge hlog_pos.le) (Real.sqrt_nonneg _)
  · -- L ∈ {1, 2}: 1 - c_plus δ L ≤ 1 ≤ (√2 / log 2) * log(|δ| + 2) / √L ≤ C₁ * log(|δ| + 2) / √L!
    have hc_nn : 0 ≤ c_plus δ L := by
      unfold c_plus c_qb; positivity
    have hsqrtL_le : Real.sqrt (L : ℝ) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show L ≤ 2 by omega))
    have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
    have hC1_ge : Real.sqrt 2 / Real.log 2 ≤ C₁ := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ (Real.sqrt 2 / Real.log 2) * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) := by
      rw [one_le_div hsqrtL_pos]
      have hmul : Real.sqrt 2 ≤ (Real.sqrt 2 / Real.log 2) * Real.log (|(δ : ℝ)| + 2) := by
        have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / Real.log 2)
        rwa [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
      exact hsqrtL_le.trans hmul
    calc 1 - c_plus δ L ≤ 1 := by linarith
      _ ≤ (Real.sqrt 2 / Real.log 2) * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) := h1_le
      _ ≤ C₁ * Real.log (|(δ : ℝ)| + 2) / Real.sqrt (L : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_ge hlog_pos.le) hsqrtL_pos.le

/-! ### Pillar 1, Theorem 3: Natural-Density-`1` Synchronous `m`-Tuple & Growing-Block Coalescence on Frozen `Collatz.iter` -/

private lemma collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

private lemma collatz_step_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Collatz.step n := by
  unfold Collatz.step
  split_ifs with h <;> omega

private lemma collatz_iter_pos {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : 1 ≤ Collatz.iter s n := by
  induction s generalizing n with
  | zero => exact hn
  | succ s ih => exact ih (collatz_step_pos hn)

private lemma collatz_step_ne_self {n : ℕ} (hn : 1 ≤ n) : Collatz.step n ≠ n := by
  unfold Collatz.step
  split_ifs with h <;> omega

private lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Exact bridge between frozen uncompressed `Collatz.iter` and compressed `T_plus` / `K_plus`! -/
private lemma collatz_iter_compressed_eq (L n : ℕ) :
    ((Collatz.iter (L + K_plus L (n : ℤ)) n : ℕ) : ℤ) = (T_plus)^[L] (n : ℤ) := by
  induction L with
  | zero => simp [Collatz.iter, K_plus, K_qb]
  | succ L ih =>
    let m : ℕ := Collatz.iter (L + K_plus L (n : ℤ)) n
    have hm : (m : ℤ) = (T_plus)^[L] (n : ℤ) := ih
    rw [Function.iterate_succ_apply', ← hm]
    have hKsucc : K_plus (L + 1) (n : ℤ) = K_plus L (n : ℤ) + isOddBit (m : ℤ) := by
      unfold K_plus; rw [K_qb_succ]; unfold T_plus at hm; rw [← hm]
    rw [hKsucc]
    unfold isOddBit T_plus T_qb
    by_cases hmev : m % 2 = 0
    · have hmz : (m : ℤ) % 2 = 0 := by omega
      simp only [hmz, ↓reduceIte, add_zero]
      have hidx : L + 1 + K_plus L (n : ℤ) = (L + K_plus L (n : ℤ)) + 1 := by omega
      rw [hidx, collatz_iter_add]
      change ((Collatz.step m : ℕ) : ℤ) = (m : ℤ) / 2
      unfold Collatz.step; simp only [hmev, ↓reduceIte]; omega
    · have hmz : ¬ ((m : ℤ) % 2 = 0) := by omega
      simp only [hmz, ↓reduceIte]
      have hidx : L + 1 + (K_plus L (n : ℤ) + 1) = (L + K_plus L (n : ℤ)) + 2 := by omega
      rw [hidx, collatz_iter_add]
      change ((Collatz.step (Collatz.step m) : ℕ) : ℤ) = ((3 : ℕ) * (m : ℤ) + 1) / 2
      have h1 : Collatz.step m = 3 * m + 1 := by unfold Collatz.step; simp only [hmev, ↓reduceIte]
      have h2 : (3 * m + 1) % 2 = 0 := by omega
      rw [h1]; unfold Collatz.step; simp only [h2, ↓reduceIte]; push_cast; omega

private lemma collatz_sync_of_coalPred {L n h : ℕ}
    (hc : coalPred_qb 3 1 (h : ℤ) L (n : ℤ)) :
    Collatz.iter (L + K_plus L (n : ℤ)) (n + h) = Collatz.iter (L + K_plus L (n : ℤ)) n := by
  have hK : K_plus L ((n + h : ℕ) : ℤ) = K_plus L (n : ℤ) := by
    unfold K_plus; rw [Nat.cast_add]; exact hc.1.symm
  have hT : (T_plus)^[L] ((n + h : ℕ) : ℤ) = (T_plus)^[L] (n : ℤ) := by
    unfold T_plus; rw [Nat.cast_add]; exact hc.2.symm
  have hz : ((Collatz.iter (L + K_plus L (n : ℤ)) (n + h) : ℕ) : ℤ) =
      ((Collatz.iter (L + K_plus L (n : ℤ)) n : ℕ) : ℤ) := by
    conv_lhs => rw [← hK]
    rw [collatz_iter_compressed_eq, hT, ← collatz_iter_compressed_eq]
  exact_mod_cast hz

/-- Universal arithmetic-progression non-coalescence count bound on `Finset.Icc 1 X`! -/
private lemma ap_non_coal_count_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (δ : ℤ) (L X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 δ L ((a * n + b : ℕ) : ℤ))).card : ℝ) ≤
      (a : ℝ) * (1 - c_plus δ L) * (X : ℝ) + (2 ^ L : ℝ) := by
  have hq3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hb1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  let B : Finset ℕ := (Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 δ L (r : ℤ))
  have hB_card : (B.card : ℝ) / (2 ^ L : ℝ) = 1 - c_plus δ L := by
    unfold c_plus c_qb
    have hcomp : B.card + ((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 δ L (r : ℤ))).card = 2 ^ L := by
      dsimp only [B]; rw [add_comm, card_filter_add_not, Finset.card_range]
    have hcomp_r : (B.card : ℝ) + (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 δ L (r : ℤ))).card : ℝ) =
        (2 ^ L : ℝ) := by exact_mod_cast hcomp
    have h2pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    rw [div_eq_iff (ne_of_gt h2pos), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt h2pos)]
    linarith
  have hB_le : (B.card : ℝ) ≤ (2 ^ L : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ L)))
  let bad := (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 δ L ((a * n + b : ℕ) : ℤ))
  have hpart : bad.card ≤ ∑ r ∈ B, ((Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L = r)).card := by
    have hinj_img : bad.card ≤ ((Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L ∈ B)).card := by
      refine Finset.card_le_card_of_injOn (fun n => a * n + b) ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnc⟩
        rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, by nlinarith⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) L)), ?_⟩⟩
        intro hc_mod
        apply hnc
        have hmod : ((a * n + b : ℕ) : ℤ) % (2 ^ L : ℤ) = (((a * n + b) % 2 ^ L : ℕ) : ℤ) % (2 ^ L : ℤ) := by
          have h1 : (((a * n + b) % 2 ^ L : ℕ) : ℤ) = ((a * n + b : ℕ) : ℤ) % (2 ^ L : ℤ) := by
            exact_mod_cast rfl
          rw [h1, Int.emod_emod]
        exact (coalPred_qb_modEq hq3 hb1 δ L hmod).mpr hc_mod
      · intro n₁ _ n₂ _ heq; dsimp only at heq
        have : a * n₁ = a * n₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) this
    have hbi : (Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L ∈ B) =
        B.biUnion (fun r => (Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L = r)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion]; aesop
    rw [hbi] at hinj_img
    exact hinj_img.trans Finset.card_biUnion_le
  have hfiber : ∀ r ∈ B, ((Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L = r)).card ≤
      (a * X) / 2 ^ L + 1 := by
    intro r _
    have h2pos : 0 < 2 ^ L := pow_pos (by omega) L
    have hinj : ((Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L = r)).card ≤
        (Finset.range ((a * X) / 2 ^ L + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => (m - (a + b)) / 2 ^ L) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, _⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm2⟩
        rw [Finset.mem_coe, Finset.mem_range]
        have hle : m - (a + b) ≤ a * X := by omega
        have := Nat.div_le_div_right (c := 2 ^ L) hle; dsimp only; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases Finset.mem_filter.mp hm₁ with ⟨h1Icc, h1r⟩
        rcases Finset.mem_filter.mp hm₂ with ⟨h2Icc, h2r⟩
        have h1ge : a + b ≤ m₁ := (Finset.mem_Icc.mp h1Icc).1
        have h2ge : a + b ≤ m₂ := (Finset.mem_Icc.mp h2Icc).1
        have hmod_sub : (m₁ - (a + b)) % 2 ^ L = (m₂ - (a + b)) % 2 ^ L := by
          have hz1 : ((m₁ - (a + b) : ℕ) : ℤ) = (m₁ : ℤ) - ((a + b : ℕ) : ℤ) := Int.ofNat_sub h1ge
          have hz2 : ((m₂ - (a + b) : ℕ) : ℤ) = (m₂ : ℤ) - ((a + b : ℕ) : ℤ) := Int.ofNat_sub h2ge
          have hmz : ((m₁ - (a + b) : ℕ) : ℤ) % (2 ^ L : ℤ) = ((m₂ - (a + b) : ℕ) : ℤ) % (2 ^ L : ℤ) := by
            have h1z : (m₁ : ℤ) % (2 ^ L : ℤ) = (r : ℤ) := by exact_mod_cast h1r
            have h2z : (m₂ : ℤ) % (2 ^ L : ℤ) = (r : ℤ) := by exact_mod_cast h2r
            rw [hz1, hz2]
            conv_lhs => rw [Int.sub_emod, h1z]
            conv_rhs => rw [Int.sub_emod, h2z]
          exact_mod_cast hmz
        dsimp only at heq
        have h1 := Nat.div_add_mod (m₁ - (a + b)) (2 ^ L)
        have h2 := Nat.div_add_mod (m₂ - (a + b)) (2 ^ L)
        have : m₁ - (a + b) = m₂ - (a + b) := by rw [← h1, ← h2, heq, hmod_sub]
        omega
    simpa using hinj
  have hcard_nat : bad.card ≤ B.card * ((a * X) / 2 ^ L + 1) := by
    calc bad.card ≤ ∑ r ∈ B, ((Finset.Icc (a + b) (a * X + b)).filter (fun m => m % 2 ^ L = r)).card := hpart
      _ ≤ ∑ _ ∈ B, ((a * X) / 2 ^ L + 1) := Finset.sum_le_sum hfiber
      _ = B.card * ((a * X) / 2 ^ L + 1) := by simp
  have hdiv_r : (((a * X) / 2 ^ L : ℕ) : ℝ) ≤ ((a : ℝ) * (X : ℝ)) / (2 ^ L : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ L : ℝ))]
    have hnat : ((a * X) / 2 ^ L) * 2 ^ L ≤ a * X := Nat.div_mul_le_self (a * X) (2 ^ L)
    exact_mod_cast hnat
  calc (bad.card : ℝ)
      ≤ (B.card : ℝ) * ((((a * X) / 2 ^ L : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
    _ ≤ (B.card : ℝ) * (((a : ℝ) * (X : ℝ)) / (2 ^ L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = (a : ℝ) * ((B.card : ℝ) / (2 ^ L : ℝ)) * (X : ℝ) + (B.card : ℝ) := by ring
    _ = (a : ℝ) * (1 - c_plus δ L) * (X : ℝ) + (B.card : ℝ) := by rw [hB_card]
    _ ≤ (a : ℝ) * (1 - c_plus δ L) * (X : ℝ) + (2 ^ L : ℝ) := add_le_add le_rfl hB_le

/-- Helper: optimal scale `L = Nat.log 2 X / 2` inequalities for `X ≥ 16`. -/
private lemma log_scale_bounds {X : ℕ} (hX : 16 ≤ X) :
    let L := Nat.log 2 X / 2
    1 ≤ L ∧ (2 ^ L : ℝ) ≤ Real.sqrt (X : ℝ) ∧
    0 < Real.log (X : ℝ) ∧
    1 / Real.sqrt (L : ℝ) ≤ 2 / Real.sqrt (Real.log (X : ℝ)) ∧
    Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
  intro L
  have hlog4 : 4 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ X)
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h2L_sq : (2 ^ L : ℝ) ^ 2 ≤ (X : ℝ) := by
    have hnat : (2 ^ L) ^ 2 ≤ X := by
      calc (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (Nat.log 2 X) := Nat.pow_le_pow_right (by omega) (by dsimp only [L]; omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have h2L_le : (2 ^ L : ℝ) ≤ Real.sqrt (X : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr h2L_sq
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hlog_le_4L : Real.log (X : ℝ) ≤ 4 * (L : ℝ) := by
    have hlt : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) X
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hnat : Nat.log 2 X + 1 ≤ 4 * L := by dsimp only [L]; omega
    have hnat_r : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hnat
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 X + 1)) := Real.log_le_log (by positivity) hlt.le
      _ = ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
      _ ≤ 4 * (L : ℝ) := by linarith
  have hinv_sqrt : 1 / Real.sqrt (L : ℝ) ≤ 2 / Real.sqrt (Real.log (X : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hlog_pos), one_mul]
    have h1 := Real.sqrt_le_sqrt hlog_le_4L
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hsqrt_log_le : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
    apply Real.sqrt_le_sqrt
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (X : ℝ)); linarith
  exact ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩

/-- **Pillar 1, Theorem 3 (`Wave 282B Thm 3B` + `Wave 283B Thm 1A`):**
Unconditional natural-density-`1` synchronous `m`-tuple coalescence AND growing-block coalescence
for EVERY `M(X) = o(√(ln X))`, directly on **frozen `Collatz.iter`**! -/
theorem theorem_natural_density_one_synchronous_mtuple_and_growing_block_coalescence_on_frozen_iter :
    (∀ (F : Finset ℕ) (ε : ℝ), 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
        ∃ s : ℕ, ∀ h ∈ F, Collatz.iter s (n + h) = Collatz.iter s n)).card : ℝ) / (X : ℝ)) ∧
    (∀ (M : ℕ → ℕ),
      Filter.Tendsto (fun X : ℕ => (M X : ℝ) / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0) →
      ∀ (ε : ℝ), 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
          ∃ s : ℕ, ∀ j < M X, Collatz.iter s (n + j) = Collatz.iter s n)).card : ℝ) / (X : ℝ)) := by
  obtain ⟨C₁, hC1_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  constructor
  · -- Part A: Finite shift pattern F : Finset ℕ!
    intro F ε hε
    by_cases hFe : F = ∅
    · subst hFe
      refine ⟨1, fun X hX => ?_⟩
      have hfilt : (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, ∀ h ∈ (∅ : Finset ℕ), Collatz.iter s (n + h) = Collatz.iter s n) =
          Finset.Icc 1 X := by
        ext n; simp only [Finset.mem_filter, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, exists_const, and_true]
      rw [hfilt, Nat.card_Icc, show X + 1 - 1 = X by omega, div_self (by positivity)]
      linarith
    · let Fpos := F.filter (fun h => h ≠ 0)
      let Mmax : ℕ := F.sup id
      have hlog_pos : 0 < Real.log ((Mmax : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) Mmax])
      let K_val : ℝ := (F.card : ℝ) * C₁ * Real.log ((Mmax : ℝ) + 2)
      let L : ℕ := Nat.ceil ((2 * K_val / ε) ^ 2) + 1
      have hL1 : 1 ≤ L := by omega
      have hL_ge : (2 * K_val / ε) ^ 2 ≤ (L : ℝ) := by
        calc (2 * K_val / ε) ^ 2 ≤ (Nat.ceil ((2 * K_val / ε) ^ 2) : ℝ) := Nat.le_ceil _
          _ ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
      have hK_div_L : K_val / Real.sqrt (L : ℝ) ≤ ε / 2 := by
        have hsqrt_ge : 2 * K_val / ε ≤ Real.sqrt (L : ℝ) :=
          (Real.le_sqrt (by positivity) (by positivity)).mpr hL_ge
        have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
        rw [div_le_iff₀ hsqrt_pos]
        have h1 : 2 * K_val ≤ ε * Real.sqrt (L : ℝ) := (div_le_iff₀ hε).mp hsqrt_ge |> fun h => by linarith
        linarith
      let X₀ : ℕ := Nat.ceil (2 * (F.card : ℝ) * (2 ^ L : ℝ) / ε) + 1
      refine ⟨X₀, fun X hX => ?_⟩
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      -- Complement bound: n fails iff ∃ h ∈ F with ¬ coalPred_qb 3 1 h L n!
      let good := (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, ∀ h ∈ F, Collatz.iter s (n + h) = Collatz.iter s n)
      let bad := (Finset.Icc 1 X).filter (fun n => ¬ ∃ s : ℕ, ∀ h ∈ F, Collatz.iter s (n + h) = Collatz.iter s n)
      have hcomp : good.card + bad.card = X := by
        dsimp only [good, bad]
        rw [card_filter_add_not, Nat.card_Icc]; omega
      have hbad_sub : bad ⊆ Fpos.biUnion (fun h => (Finset.Icc 1 X).filter (fun n : ℕ => ¬ coalPred_qb 3 1 (h : ℤ) L (n : ℤ))) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hngood⟩
        by_contra hnot
        apply hngood
        refine ⟨L + K_plus L (n : ℤ), fun h hh => ?_⟩
        by_cases hh0 : h = 0
        · subst hh0; simp
        · have hcoal : coalPred_qb 3 1 (h : ℤ) L (n : ℤ) := by
            by_contra hnc
            apply hnot
            exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, hh0⟩, Finset.mem_filter.mpr ⟨hnIcc, hnc⟩⟩
          exact collatz_sync_of_coalPred hcoal
      have hbad_le : (bad.card : ℝ) ≤ (K_val / Real.sqrt (L : ℝ)) * (X : ℝ) + (F.card : ℝ) * (2 ^ L : ℝ) := by
        have hcard_le : bad.card ≤ ∑ h ∈ Fpos, ((Finset.Icc 1 X).filter (fun n : ℕ => ¬ coalPred_qb 3 1 (h : ℤ) L (n : ℤ))).card :=
          (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
        calc (bad.card : ℝ)
            ≤ ∑ h ∈ Fpos, (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ coalPred_qb 3 1 (h : ℤ) L (n : ℤ))).card : ℝ) := by
              exact_mod_cast hcard_le
          _ ≤ ∑ h ∈ Fpos, ((1 - c_plus (h : ℤ) L) * (X : ℝ) + (2 ^ L : ℝ)) := by
              refine Finset.sum_le_sum fun h _ => ?_
              have hap := ap_non_coal_count_le (a := 1) le_rfl 0 (h : ℤ) L X
              simpa only [one_mul, add_zero, Nat.cast_one] using hap
          _ ≤ ∑ _ ∈ Fpos, ((C₁ * Real.log ((Mmax : ℝ) + 2) / Real.sqrt (L : ℝ)) * (X : ℝ) + (2 ^ L : ℝ)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hhF : h ∈ F := (Finset.mem_filter.mp hh).1
              have hh0 : (h : ℤ) ≠ 0 := by have := (Finset.mem_filter.mp hh).2; omega
              have hhr := (hrate L hL1 (h : ℤ) hh0).2.2
              have hhle : |(h : ℝ)| ≤ (Mmax : ℝ) := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast Finset.le_sup (f := id) hhF
              have hlog_le : Real.log (|((h : ℤ) : ℝ)| + 2) ≤ Real.log ((Mmax : ℝ) + 2) := by
                apply Real.log_le_log (by linarith [abs_nonneg ((h : ℤ) : ℝ)])
                simpa using hhle
              have hr1 : 1 - c_plus (h : ℤ) L ≤ C₁ * Real.log ((Mmax : ℝ) + 2) / Real.sqrt (L : ℝ) :=
                hhr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC1_pos.le) (Real.sqrt_nonneg _))
              exact add_le_add (mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg _)) le_rfl
          _ = (Fpos.card : ℝ) * ((C₁ * Real.log ((Mmax : ℝ) + 2) / Real.sqrt (L : ℝ)) * (X : ℝ) + (2 ^ L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (F.card : ℝ) * ((C₁ * Real.log ((Mmax : ℝ) + 2) / Real.sqrt (L : ℝ)) * (X : ℝ) + (2 ^ L : ℝ)) := by
              have hsub_c : (Fpos.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_filter_le F _
              exact mul_le_mul_of_nonneg_right hsub_c (by positivity)
          _ = (K_val / Real.sqrt (L : ℝ)) * (X : ℝ) + (F.card : ℝ) * (2 ^ L : ℝ) := by
              dsimp only [K_val]; ring
      have htail2 : (F.card : ℝ) * (2 ^ L : ℝ) / (X : ℝ) ≤ ε / 2 := by
        have hX_ge : 2 * (F.card : ℝ) * (2 ^ L : ℝ) / ε ≤ (X : ℝ) := by
          calc 2 * (F.card : ℝ) * (2 ^ L : ℝ) / ε
              ≤ (Nat.ceil (2 * (F.card : ℝ) * (2 ^ L : ℝ) / ε) : ℝ) := Nat.le_ceil _
            _ ≤ (X : ℝ) := by exact_mod_cast (show Nat.ceil (2 * (F.card : ℝ) * (2 ^ L : ℝ) / ε) ≤ X by dsimp only [X₀] at hX; omega)
        rw [div_le_iff₀ hX_pos]
        have := (div_le_iff₀ hε).mp hX_ge
        linarith
      have hgood_r : (good.card : ℝ) + (bad.card : ℝ) = (X : ℝ) := by exact_mod_cast hcomp
      have hbad_div : (bad.card : ℝ) / (X : ℝ) ≤ ε := by
        calc (bad.card : ℝ) / (X : ℝ)
            ≤ ((K_val / Real.sqrt (L : ℝ)) * (X : ℝ) + (F.card : ℝ) * (2 ^ L : ℝ)) / (X : ℝ) :=
              div_le_div_of_nonneg_right hbad_le hX_pos.le
          _ = K_val / Real.sqrt (L : ℝ) + (F.card : ℝ) * (2 ^ L : ℝ) / (X : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
          _ ≤ ε / 2 + ε / 2 := add_le_add hK_div_L htail2
          _ = ε := by ring
      have hdiv_eq : (good.card : ℝ) / (X : ℝ) = 1 - (bad.card : ℝ) / (X : ℝ) := by
        rw [show (good.card : ℝ) = (X : ℝ) - (bad.card : ℝ) by linarith, sub_div, div_self (ne_of_gt hX_pos)]
      rw [hdiv_eq]; linarith
  · -- Part B: Growing block M(X) = o(√(ln X))!
    intro M hM ε hε
    let C_blk : ℝ := 2 * C₁ * Real.log 3 + 1
    have hCblk_pos : 0 < C_blk := by
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      dsimp only [C_blk]; positivity
    have hev := (Metric.tendsto_atTop.mp hM) (ε / C_blk) (div_pos hε hCblk_pos)
    obtain ⟨N₁, hN₁⟩ := hev
    refine ⟨max N₁ 16, fun X hX => ?_⟩
    have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
    have hXN1 : N₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    let L := Nat.log 2 X / 2
    obtain ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩ := log_scale_bounds hX16
    let good := (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, ∀ j < M X, Collatz.iter s (n + j) = Collatz.iter s n)
    let bad := (Finset.Icc 1 X).filter (fun n => ¬ ∃ s : ℕ, ∀ j < M X, Collatz.iter s (n + j) = Collatz.iter s n)
    have hcomp : good.card + bad.card = X := by
      dsimp only [good, bad]
      rw [card_filter_add_not, Nat.card_Icc]; omega
    -- Chain adjacent δ = 1 coalPred across j < M X!
    have hbad_sub : bad ⊆ (Finset.range (M X)).biUnion
        (fun j => (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 1 L ((1 * n + j : ℕ) : ℤ))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hngood⟩
      by_contra hnot
      apply hngood
      refine ⟨L + K_plus L (n : ℤ), fun j hj => ?_⟩
      -- By induction on j < M X, coalPred_qb 3 1 j L n holds!
      have hchain : ∀ k ≤ j, coalPred_qb 3 1 (k : ℤ) L (n : ℤ) := by
        intro k hk
        induction k with
        | zero => unfold coalPred_qb; simp
        | succ k ihk =>
          have hprev := ihk (by omega)
          have hstep : coalPred_qb 3 1 1 L ((n + k : ℕ) : ℤ) := by
            by_contra hnc
            apply hnot
            refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
              Finset.mem_filter.mpr ⟨hnIcc, by simpa only [one_mul] using hnc⟩⟩
          unfold coalPred_qb at hprev hstep ⊢
          have hcast : (n : ℤ) + ((k + 1 : ℕ) : ℤ) = ((n + k : ℕ) : ℤ) + 1 := by push_cast; ring
          have hcast2 : (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) := by push_cast; ring
          rw [hcast, ← hstep.1, ← hstep.2, ← hcast2, ← hprev.1, ← hprev.2]
          exact ⟨rfl, rfl⟩
      exact collatz_sync_of_coalPred (hchain j le_rfl)
    have hbad_le : (bad.card : ℝ) ≤ (M X : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) := by
      have hcard_le : bad.card ≤ ∑ j ∈ Finset.range (M X),
          ((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 1 L ((1 * n + j : ℕ) : ℤ))).card :=
        (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      calc (bad.card : ℝ)
          ≤ ∑ j ∈ Finset.range (M X), (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 1 L ((1 * n + j : ℕ) : ℤ))).card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ ∑ _ ∈ Finset.range (M X), ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hap := ap_non_coal_count_le (a := 1) le_rfl j 1 L X
            simpa only [Nat.cast_one, one_mul] using hap
        _ = (M X : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr1 : 1 - c_plus 1 L ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by
      have h1 := (hrate L hL1 1 (by decide)).2.2
      rw [Int.cast_one, abs_one, show (1 + 2 : ℝ) = 3 by norm_num] at h1
      calc 1 - c_plus 1 L ≤ C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) := by linarith [show C₁ * Real.log 3 / Real.sqrt (L : ℝ) = C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) by ring]
        _ ≤ C₁ * Real.log 3 * (2 / Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_sqrt (mul_nonneg hC1_pos.le (Real.log_nonneg (by norm_num)))
        _ = 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by ring
    have h2L_div : (2 ^ L : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (Real.log (X : ℝ)) := by
      have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
      calc (2 ^ L : ℝ) / (X : ℝ)
          ≤ Real.sqrt (X : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h2L_le hX_pos.le
        _ = 1 / Real.sqrt (X : ℝ) := by
            have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
            field_simp [ne_of_gt hX_pos, ne_of_gt hsqrtX_pos]; linarith
        _ ≤ 1 / Real.sqrt (Real.log (X : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog_pos) hsqrt_log_le
    have hMX_small : (M X : ℝ) / Real.sqrt (Real.log (X : ℝ)) ≤ ε / C_blk := by
      have hdist := hN₁ X hXN1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    have hbad_div : (bad.card : ℝ) / (X : ℝ) ≤ ε := by
      calc (bad.card : ℝ) / (X : ℝ)
          ≤ ((M X : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ))) / (X : ℝ) :=
            div_le_div_of_nonneg_right hbad_le hX_pos.le
        _ = (M X : ℝ) * ((1 - c_plus 1 L) + (2 ^ L : ℝ) / (X : ℝ)) := by
            rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
        _ ≤ (M X : ℝ) * (C_blk / Real.sqrt (Real.log (X : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            dsimp only [C_blk]; rw [add_div]; exact add_le_add hr1 h2L_div
        _ = C_blk * ((M X : ℝ) / Real.sqrt (Real.log (X : ℝ))) := by ring
        _ ≤ C_blk * (ε / C_blk) := mul_le_mul_of_nonneg_left hMX_small hCblk_pos.le
        _ = ε := mul_div_cancel₀ _ (ne_of_gt hCblk_pos)
    have hgood_r : (good.card : ℝ) + (bad.card : ℝ) = (X : ℝ) := by exact_mod_cast hcomp
    have hdiv_eq : (good.card : ℝ) / (X : ℝ) = 1 - (bad.card : ℝ) / (X : ℝ) := by
      rw [show (good.card : ℝ) = (X : ℝ) - (bad.card : ℝ) by linarith, sub_div, div_self (ne_of_gt hX_pos)]
    rw [hdiv_eq]; linarith

/-! ### Pillar 1, Theorem 4: `G_\infty` Affine Coalescence Classification & Universal Mod-`m` Equidistribution -/

/-- Algebraic affine coalescence predicate at modulus `2 ^ L`:
there exist `L₁, L₂ ≤ L` such that `T_plus^[L₁](a(2^L k + r) + b) = T_plus^[L₂](c(2^L k + r) + d)` for ALL `k : ℤ`. -/
def coalPred_affine (a : ℕ) (b : ℤ) (c : ℕ) (d : ℤ) (L : ℕ) (r : ℤ) : Prop :=
  ∃ L₁ ≤ L, ∃ L₂ ≤ L, ∀ k : ℤ,
    (T_plus)^[L₁] ((a : ℤ) * (2 ^ L * k + r) + b) = (T_plus)^[L₂] ((c : ℤ) * (2 ^ L * k + r) + d)

/-- Algebraic affine coalescence density `c_alg(a, b; c, d; L)` on `Fin (2 ^ L)`. -/
noncomputable def c_alg_affine (a : ℕ) (b : ℤ) (c : ℕ) (d : ℤ) (L : ℕ) : ℝ :=
  (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_affine a b c d L (r : ℤ))).card : ℝ) / (2 ^ L : ℝ)

/-- Natural density `1` predicate on positive naturals (uniform `Classical.propDecidable` filter). -/
private def HasDensityOne (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    1 - ε ≤ (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ)

/-- Helper: natural-density-`1` synchronous coalescence along any AP `(a * n + b, a * n + b + h)`. -/
private lemma ap_shift_sync_density_one {a : ℕ} (ha : 1 ≤ a) (b h : ℕ) :
    HasDensityOne (fun n => ∃ s : ℕ, Collatz.iter s (a * n + b + h) = Collatz.iter s (a * n + b)) := by
  unfold HasDensityOne
  obtain ⟨C₁, hC1_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  intro ε hε
  by_cases hh0 : h = 0
  · subst hh0
    refine ⟨1, fun X hX => ?_⟩
    have hfilt : (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, Collatz.iter s (a * n + b + 0) = Collatz.iter s (a * n + b)) =
        Finset.Icc 1 X := by
      ext n; simp only [Finset.mem_filter, add_zero, exists_const, and_true]
    rw [hfilt, Nat.card_Icc, show X + 1 - 1 = X by omega, div_self (by positivity)]; linarith
  · have hlog_pos : 0 < Real.log (|((h : ℤ) : ℝ)| + 2) := Real.log_pos (by linarith [abs_nonneg ((h : ℤ) : ℝ)])
    let K_val : ℝ := (a : ℝ) * C₁ * Real.log (|((h : ℤ) : ℝ)| + 2)
    let L : ℕ := Nat.ceil ((2 * K_val / ε) ^ 2) + 1
    have hL1 : 1 ≤ L := by omega
    have hL_ge : (2 * K_val / ε) ^ 2 ≤ (L : ℝ) := by
      calc (2 * K_val / ε) ^ 2 ≤ (Nat.ceil ((2 * K_val / ε) ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
    have hK_div_L : K_val / Real.sqrt (L : ℝ) ≤ ε / 2 := by
      have hsqrt_ge : 2 * K_val / ε ≤ Real.sqrt (L : ℝ) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr hL_ge
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
      rw [div_le_iff₀ hsqrt_pos]
      have h1 : 2 * K_val ≤ ε * Real.sqrt (L : ℝ) := (div_le_iff₀ hε).mp hsqrt_ge |> fun h => by linarith
      linarith
    let X₀ : ℕ := Nat.ceil (2 * (2 ^ L : ℝ) / ε) + 1
    refine ⟨X₀, fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    let good := (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, Collatz.iter s (a * n + b + h) = Collatz.iter s (a * n + b))
    let bad := (Finset.Icc 1 X).filter (fun n => ¬ ∃ s : ℕ, Collatz.iter s (a * n + b + h) = Collatz.iter s (a * n + b))
    have hcomp : good.card + bad.card = X := by
      dsimp only [good, bad]; rw [card_filter_add_not, Nat.card_Icc]; omega
    have hbad_sub : bad ⊆ (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L ((a * n + b : ℕ) : ℤ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hng⟩
      exact Finset.mem_filter.mpr ⟨hnIcc, fun hc => hng ⟨L + K_plus L ((a * n + b : ℕ) : ℤ), collatz_sync_of_coalPred hc⟩⟩
    have hbad_le : (bad.card : ℝ) ≤ (K_val / Real.sqrt (L : ℝ)) * (X : ℝ) + (2 ^ L : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L ((a * n + b : ℕ) : ℤ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbad_sub
      have hap := ap_non_coal_count_le ha b (h : ℤ) L X
      have hr := (hrate L hL1 (h : ℤ) (by omega)).2.2
      have hmul : (a : ℝ) * (1 - c_plus (h : ℤ) L) * (X : ℝ) ≤ (K_val / Real.sqrt (L : ℝ)) * (X : ℝ) := by
        have : (a : ℝ) * (1 - c_plus (h : ℤ) L) ≤ K_val / Real.sqrt (L : ℝ) := by
          dsimp only [K_val]
          calc (a : ℝ) * (1 - c_plus (h : ℤ) L)
              ≤ (a : ℝ) * (C₁ * Real.log (|((h : ℤ) : ℝ)| + 2) / Real.sqrt (L : ℝ)) :=
                mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
            _ = (a : ℝ) * C₁ * Real.log (|((h : ℤ) : ℝ)| + 2) / Real.sqrt (L : ℝ) := by ring
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      linarith
    have htail2 : (2 ^ L : ℝ) / (X : ℝ) ≤ ε / 2 := by
      have hX_ge : 2 * (2 ^ L : ℝ) / ε ≤ (X : ℝ) := by
        calc 2 * (2 ^ L : ℝ) / ε ≤ (Nat.ceil (2 * (2 ^ L : ℝ) / ε) : ℝ) := Nat.le_ceil _
          _ ≤ (X : ℝ) := by exact_mod_cast (show Nat.ceil (2 * (2 ^ L : ℝ) / ε) ≤ X by dsimp only [X₀] at hX; omega)
      rw [div_le_iff₀ hX_pos]
      have := (div_le_iff₀ hε).mp hX_ge; linarith
    have hgood_r : (good.card : ℝ) + (bad.card : ℝ) = (X : ℝ) := by exact_mod_cast hcomp
    have hbad_div : (bad.card : ℝ) / (X : ℝ) ≤ ε := by
      calc (bad.card : ℝ) / (X : ℝ)
          ≤ ((K_val / Real.sqrt (L : ℝ)) * (X : ℝ) + (2 ^ L : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hbad_le hX_pos.le
        _ = K_val / Real.sqrt (L : ℝ) + (2 ^ L : ℝ) / (X : ℝ) := by
            rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
        _ ≤ ε / 2 + ε / 2 := add_le_add hK_div_L htail2
        _ = ε := by ring
    have hdiv_eq : (good.card : ℝ) / (X : ℝ) = 1 - (bad.card : ℝ) / (X : ℝ) := by
      rw [show (good.card : ℝ) = (X : ℝ) - (bad.card : ℝ) by linarith, sub_div, div_self (ne_of_gt hX_pos)]
    rw [hdiv_eq]; linarith

/-- Helper: intersection of two natural-density-`1` predicates has natural density `1`. -/
private lemma density_one_and {P Q : ℕ → Prop}
    (hP : HasDensityOne P) (hQ : HasDensityOne Q) :
    HasDensityOne (fun n => P n ∧ Q n) := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := hP (ε / 2) (by linarith)
  obtain ⟨X₂, hX₂⟩ := hQ (ε / 2) (by linarith)
  refine ⟨max (max X₁ X₂) 1, fun X hX => ?_⟩
  have h1 := hX₁ X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
  have h2 := hX₂ X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  let badP := (Finset.Icc 1 X).filter (fun n => ¬ P n)
  let badQ := (Finset.Icc 1 X).filter (fun n => ¬ Q n)
  let badPQ := (Finset.Icc 1 X).filter (fun n => ¬ (P n ∧ Q n))
  have hbad_sub : badPQ ⊆ badP ∪ badQ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hnot⟩
    rw [Finset.mem_union]; dsimp only [badP, badQ]; rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hp : P n
    · right; exact ⟨hIcc, fun hq => hnot ⟨hp, hq⟩⟩
    · left; exact ⟨hIcc, hp⟩
  have hbad_card : (badPQ.card : ℝ) ≤ (badP.card : ℝ) + (badQ.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
  have hP_c : (((Finset.Icc 1 X).filter P).card : ℝ) + (badP.card : ℝ) = (X : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter P).card + badP.card = X := by
      dsimp only [badP]; rw [card_filter_add_not, Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hQ_c : (((Finset.Icc 1 X).filter Q).card : ℝ) + (badQ.card : ℝ) = (X : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter Q).card + badQ.card = X := by
      dsimp only [badQ]; rw [card_filter_add_not, Nat.card_Icc]; omega
    exact_mod_cast hnat
  rw [le_div_iff₀ hX_pos] at h1 h2 ⊢
  have hPQ_c : (((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card : ℝ) + (badPQ.card : ℝ) = (X : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card + badPQ.card = X := by
      dsimp only [badPQ]; rw [card_filter_add_not, Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hgoal_eq : (((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card : ℝ) =
      (@Finset.filter _ (fun n => P n ∧ Q n) (fun n => Classical.propDecidable (P n ∧ Q n)) (Finset.Icc 1 X)).card := by
    congr 2; ext n; simp only [Finset.mem_filter]
  rw [← hgoal_eq]
  linarith [show (1 - ε / 2) * (X : ℝ) + (1 - ε / 2) * (X : ℝ) - (X : ℝ) = (1 - ε) * (X : ℝ) by ring]

/-- Helper: monotonic implication preserves natural density `1`. -/
private lemma density_one_mono {P Q : ℕ → Prop} (himp : ∀ n, 1 ≤ n → P n → Q n)
    (hP : HasDensityOne P) : HasDensityOne Q := by
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := hP ε hε
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have h1 := hX₀ X (le_trans (le_max_left _ _) hX)
  have hsub : (Finset.Icc 1 X).filter P ⊆ (Finset.Icc 1 X).filter Q := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hIcc, hp⟩
    exact Finset.mem_filter.mpr ⟨hIcc, himp n (Finset.mem_Icc.mp hIcc).1 hp⟩
  have hle : (((Finset.Icc 1 X).filter P).card : ℝ) ≤ (((Finset.Icc 1 X).filter Q).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact h1.trans (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Helper: exact lag coalescence of `(a * n)` with `(2^u * 3^v * (a * n))` on natural density `1`! -/
private lemma ap_mul_two_three_lag_density_one {a : ℕ} (ha : 1 ≤ a) (u v : ℕ) :
    HasDensityOne (fun n =>
      ∃ s : ℕ, Collatz.iter (s + v) (a * n) = Collatz.iter (s + u) (2 ^ u * 3 ^ v * a * n)) := by
  -- First prove multiplying by 3 adds lag (-1) on density 1: ∃ s, iter (s + 1) (m * n) = iter s (3 * m * n)!
  have hmul3 : ∀ m : ℕ, 1 ≤ m →
      HasDensityOne (fun n => ∃ s : ℕ, Collatz.iter (s + 1) (m * n) = Collatz.iter s (3 * m * n)) := by
    intro m hm
    have h1 := ap_shift_sync_density_one (a := 2 * m) (by omega) 0 1
    have h2 := ap_shift_sync_density_one (a := 3 * m) (by omega) 0 2
    refine density_one_mono (fun n _ ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ => ?_) (density_one_and h1 h2)
    simp only [add_zero] at hs₁ hs₂
    -- Lift s₁ to s₁ + 2 so we can peel off iter 1 (2mn) = mn and iter 2 (2mn + 1) = 3mn + 2!
    have hs1' : Collatz.iter (s₁ + 2) (2 * m * n + 1) = Collatz.iter (s₁ + 2) (2 * m * n) := by
      rw [collatz_iter_add, collatz_iter_add, hs₁]
    have h2mn : Collatz.iter 1 (2 * m * n) = m * n := by
      change Collatz.step (2 * m * n) = m * n
      unfold Collatz.step
      have hev : (2 * m * n) % 2 = 0 := by rw [mul_assoc, Nat.mul_mod_right]
      simp only [hev, ↓reduceIte]
      rw [mul_assoc, Nat.mul_div_right _ (by omega : 0 < 2)]
    have h2mn1 : Collatz.iter 2 (2 * m * n + 1) = 3 * m * n + 2 := by
      change Collatz.step (Collatz.step (2 * m * n + 1)) = 3 * m * n + 2
      have hodd : ¬ ((2 * m * n + 1) % 2 = 0) := by
        rw [mul_assoc, Nat.mul_add_mod]; decide
      have h1' : Collatz.step (2 * m * n + 1) = 6 * m * n + 4 := by
        unfold Collatz.step; simp only [hodd, ↓reduceIte]; ring
      rw [h1']; unfold Collatz.step
      have h6 : 6 * m * n + 4 = 2 * (3 * m * n + 2) := by ring
      rw [h6]; simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
    have hstep1 : Collatz.iter s₁ (3 * m * n + 2) = Collatz.iter (s₁ + 1) (m * n) := by
      have ha1 : Collatz.iter (2 + s₁) (2 * m * n + 1) = Collatz.iter s₁ (3 * m * n + 2) := by
        rw [collatz_iter_add, h2mn1]
      have ha2 : Collatz.iter (1 + (s₁ + 1)) (2 * m * n) = Collatz.iter (s₁ + 1) (m * n) := by
        rw [collatz_iter_add, h2mn]
      rw [← ha1, ← ha2, show 2 + s₁ = s₁ + 2 by omega, show 1 + (s₁ + 1) = s₁ + 2 by omega]
      exact hs1'
    let S := max s₁ s₂
    refine ⟨S, ?_⟩
    have hA : Collatz.iter (S + 1) (m * n) = Collatz.iter S (3 * m * n + 2) := by
      have h1' : S + 1 = (s₁ + 1) + (S - s₁) := by omega
      have h2' : S = s₁ + (S - s₁) := by omega
      conv_lhs => rw [h1', collatz_iter_add]
      conv_rhs => rw [h2', collatz_iter_add]
      rw [← hstep1]
    have hB : Collatz.iter S (3 * m * n + 2) = Collatz.iter S (3 * m * n) := by
      have h1' : S = s₂ + (S - s₂) := by omega
      rw [h1', collatz_iter_add, collatz_iter_add, hs₂]
    exact hA.trans hB
  -- Now prove by induction on v that (m * n) merges with (3^v * m * n) at lag -v!
  have hpow3 : ∀ (v m : ℕ), 1 ≤ m →
      HasDensityOne (fun n => ∃ s : ℕ, Collatz.iter (s + v) (m * n) = Collatz.iter s (3 ^ v * m * n)) := by
    intro v
    induction v with
    | zero =>
      intro m _ ε hε
      refine ⟨1, fun X hX => ?_⟩
      have hfilt : (Finset.Icc 1 X).filter (fun n => ∃ s : ℕ, Collatz.iter (s + 0) (m * n) = Collatz.iter s (3 ^ 0 * m * n)) =
          Finset.Icc 1 X := by
        ext n; simp only [Finset.mem_filter, add_zero, pow_zero, one_mul, exists_const, and_true]
      rw [hfilt, Nat.card_Icc, show X + 1 - 1 = X by omega, div_self (by positivity)]; linarith
    | succ v ihv =>
      intro m hm
      have h1 := ihv m hm
      have h2 := hmul3 (3 ^ v * m) (Nat.mul_pos (pow_pos (by omega) v) (by omega))
      refine density_one_mono (fun n _ ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ => ?_) (density_one_and h1 h2)
      let S := max s₁ (s₂ + 1)
      refine ⟨S - 1, ?_⟩
      have hA : Collatz.iter (S - 1 + (v + 1)) (m * n) = Collatz.iter S (3 ^ v * m * n) := by
        have h1' : S - 1 + (v + 1) = (s₁ + v) + (S - s₁) := by omega
        have h2' : S = s₁ + (S - s₁) := by omega
        conv_lhs => rw [h1', collatz_iter_add]
        conv_rhs => rw [h2', collatz_iter_add]
        rw [hs₁]
      have hB : Collatz.iter S (3 ^ v * m * n) = Collatz.iter (S - 1) (3 ^ (v + 1) * m * n) := by
        have h1' : S = (s₂ + 1) + (S - (s₂ + 1)) := by omega
        have h2' : S - 1 = s₂ + (S - (s₂ + 1)) := by omega
        conv_lhs => rw [h1', collatz_iter_add]
        conv_rhs => rw [h2', collatz_iter_add]
        rw [hs₂]; congr 1; ring
      exact hA.trans hB
  -- Combine with deterministic iter u (2^u * x) = x!
  have hpow2 : ∀ (u x : ℕ), Collatz.iter u (2 ^ u * x) = x := by
    intro u
    induction u with
    | zero => intro x; simp [Collatz.iter]
    | succ u ihu =>
      intro x
      have h1 : Collatz.step (2 ^ (u + 1) * x) = 2 ^ u * x := by
        unfold Collatz.step
        have heq : 2 ^ (u + 1) * x = 2 * (2 ^ u * x) := by rw [pow_succ']; ring
        rw [heq]; simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      unfold Collatz.iter; rw [h1]; exact ihu x
  refine density_one_mono (fun n _ ⟨s, hs⟩ => ?_) (hpow3 v a ha)
  refine ⟨s, ?_⟩
  rw [hs, show s + u = u + s by omega, collatz_iter_add,
    show 2 ^ u * 3 ^ v * a * n = 2 ^ u * (3 ^ v * a * n) by ring, hpow2 u (3 ^ v * a * n)]

/-- **Pillar 1, Theorem 4 (`Wave 284C Thms 1A, 1B, 3A, 3B`):**
Complete `G_\infty` affine coalescence classification and universal mod-`m` equidistribution:
1. **Non-`3`-smooth impossibility:** Whenever `1 ≤ a`, `1 ≤ c`, and `c / a ∉ 2^ℤ 3^ℤ`
   (`¬ ∃ u₁ u₂ v₁ v₂, c * 2^u₁ * 3^v₁ = a * 2^u₂ * 3^v₂`), `c_alg_affine a b c d L = 0` for all `L ≥ 1`.
2. **`3`-smooth exact lag law:** Whenever `1 ≤ a`, `1 ≤ c`, and `a * 2^u * 3^v = c * 2^u' * 3^v'`,
   for EVERY `b, d : ℕ`, natural-density-`1` of `n : ℕ` satisfy
   `∃ s, Collatz.iter (s + v + u') (a * n + b) = Collatz.iter (s + u + v') (c * n + d)`.
   In particular:
   - `(n, 6*n + 1)` coalesces **synchronously** on natural density `1`;
   - `(n, 2*n + 1)` coalesces at **exact Lag-1** (`Collatz.iter s n = Collatz.iter (s + 1) (2 * n + 1)`)
     on natural density `1`, which **deterministically forbids synchronous coalescence** for every such `n ≥ 1`!
3. **Universal mod-`m` equidistribution of EVERY Collatz grand orbit:**
   There exists an absolute constant `C_eq > 0` such that for EVERY `Collatz.step`-invariant set
   `G : ℕ → Prop` (`∀ n ≥ 1, G n ↔ G (Collatz.step n)`), EVERY `m ≥ 1`, EVERY `r < m`, and EVERY `X ≥ 16`,
   $$
     \left| \frac{\#\{n \in [1, X] : n \equiv r \pmod m,\; G(n)\}}{X / m} -
            \frac{\#\{n \in [1, X] : G(n)\}}{X} \right|
     \;\le\; \frac{C_{\mathrm{eq}}\, m^2}{\sqrt{\ln X}}.
   $$ -/
theorem theorem_ginf_affine_coalescence_classification_and_mod_m_equidistribution :
    -- Part A: Non-3-smooth impossibility
    (∀ (a c : ℕ) (b d : ℤ), 1 ≤ a → 1 ≤ c →
      (¬ ∃ u₁ u₂ v₁ v₂ : ℕ, c * 2 ^ u₁ * 3 ^ v₁ = a * 2 ^ u₂ * 3 ^ v₂) →
      ∀ L : ℕ, 1 ≤ L → c_alg_affine a b c d L = 0) ∧
    -- Part B: General 3-smooth exact lag law + (n, 6n+1) sync + (n, 2n+1) Lag-1 forbidding sync
    (∀ (a b c d u v u' v' : ℕ), 1 ≤ a → 1 ≤ c →
      a * 2 ^ u * 3 ^ v = c * 2 ^ u' * 3 ^ v' →
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
          ∃ s : ℕ, Collatz.iter (s + v + u') (a * n + b) = Collatz.iter (s + u + v') (c * n + d))).card : ℝ) / (X : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
        ∃ s : ℕ, Collatz.iter s n = Collatz.iter s (6 * n + 1))).card : ℝ) / (X : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ (((Finset.Icc 1 X).filter (fun n =>
        (∃ s : ℕ, Collatz.iter s n = Collatz.iter (s + 1) (2 * n + 1)) ∧
        ¬ ∃ t : ℕ, Collatz.iter t n = Collatz.iter t (2 * n + 1))).card : ℝ) / (X : ℝ)) ∧
    -- Part C: Universal mod-m equidistribution of EVERY Collatz grand orbit
    (∃ C_eq : ℝ, 0 < C_eq ∧
      ∀ (G : ℕ → Prop), (∀ n : ℕ, 1 ≤ n → (G n ↔ G (Collatz.step n))) →
        ∀ (m r X : ℕ), 1 ≤ m → r < m → 16 ≤ X →
          |(((Finset.Icc 1 X).filter (fun n => n % m = r ∧ G n)).card : ℝ) / ((X : ℝ) / (m : ℝ)) -
           (((Finset.Icc 1 X).filter G).card : ℝ) / (X : ℝ)| ≤
            C_eq * (m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ))) := by
  have hpartA : ∀ (a c : ℕ) (b d : ℤ), 1 ≤ a → 1 ≤ c →
      (¬ ∃ u₁ u₂ v₁ v₂ : ℕ, c * 2 ^ u₁ * 3 ^ v₁ = a * 2 ^ u₂ * 3 ^ v₂) →
      ∀ L : ℕ, 1 ≤ L → c_alg_affine a b c d L = 0 := by
    intro a c b d _ _ hno L _
    unfold c_alg_affine
    have hempty : (Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_affine a b c d L (r : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ ⟨L₁, hL1, L₂, hL2, hfun⟩
      have h0 := hfun 0
      have h1 := hfun 1
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      have hlhs1 : (a : ℤ) * (2 ^ L + (r : ℤ)) + b = 2 ^ L₁ * ((a : ℤ) * 2 ^ (L - L₁)) + ((a : ℤ) * (r : ℤ) + b) := by
        rw [← mul_assoc, mul_comm ((2 : ℤ) ^ L₁) (a : ℤ), mul_assoc, ← pow_add, Nat.add_sub_cancel' hL1]; ring
      have hrhs1 : (c : ℤ) * (2 ^ L + (r : ℤ)) + d = 2 ^ L₂ * ((c : ℤ) * 2 ^ (L - L₂)) + ((c : ℤ) * (r : ℤ) + d) := by
        rw [← mul_assoc, mul_comm ((2 : ℤ) ^ L₂) (c : ℤ), mul_assoc, ← pow_add, Nat.add_sub_cancel' hL2]; ring
      rw [hlhs1, hrhs1, (T_plus_iterate_linear L₁ _ _).2, (T_plus_iterate_linear L₂ _ _).2, h0] at h1
      have hslope_z : (3 : ℤ) ^ K_plus L₁ ((a : ℤ) * (r : ℤ) + b) * ((a : ℤ) * 2 ^ (L - L₁)) =
          (3 : ℤ) ^ K_plus L₂ ((c : ℤ) * (r : ℤ) + d) * ((c : ℤ) * 2 ^ (L - L₂)) := by linarith
      have hslope_n : c * 2 ^ (L - L₂) * 3 ^ K_plus L₂ ((c : ℤ) * (r : ℤ) + d) =
          a * 2 ^ (L - L₁) * 3 ^ K_plus L₁ ((a : ℤ) * (r : ℤ) + b) := by
        have hz : ((c * 2 ^ (L - L₂) * 3 ^ K_plus L₂ ((c : ℤ) * (r : ℤ) + d) : ℕ) : ℤ) =
            ((a * 2 ^ (L - L₁) * 3 ^ K_plus L₁ ((a : ℤ) * (r : ℤ) + b) : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast hz
      exact hno ⟨L - L₂, L - L₁, K_plus L₂ ((c : ℤ) * (r : ℤ) + d), K_plus L₁ ((a : ℤ) * (r : ℤ) + b), hslope_n⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hpartB_gen : ∀ (a b c d u v u' v' : ℕ), 1 ≤ a → 1 ≤ c →
      a * 2 ^ u * 3 ^ v = c * 2 ^ u' * 3 ^ v' →
      HasDensityOne (fun n =>
        ∃ s : ℕ, Collatz.iter (s + v + u') (a * n + b) = Collatz.iter (s + u + v') (c * n + d)) := by
    intro a b c d u v u' v' ha hc heq
    have h1 := ap_shift_sync_density_one ha 0 b
    have h2 := ap_shift_sync_density_one hc 0 d
    have h3 := ap_mul_two_three_lag_density_one ha u v
    have h4 := ap_mul_two_three_lag_density_one hc u' v'
    refine density_one_mono (fun n _ ⟨⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩, ⟨⟨s₃, hs₃⟩, ⟨s₄, hs₄⟩⟩⟩ => ?_)
      (density_one_and (density_one_and h1 h2) (density_one_and h3 h4))
    simp only [add_zero] at hs₁ hs₂
    have hM_eq : 2 ^ u * 3 ^ v * a * n = 2 ^ u' * 3 ^ v' * c * n := by
      have : 2 ^ u * 3 ^ v * a = 2 ^ u' * 3 ^ v' * c := by linarith
      rw [this]
    -- Align all four trajectories!
    let S := max (max s₁ s₂) (max (s₃ + u) (s₄ + u'))
    refine ⟨S, ?_⟩
    have hA1 : Collatz.iter (S + v + u') (a * n + b) = Collatz.iter (S + v + u') (a * n) := by
      have hidx : S + v + u' = s₁ + (S + v + u' - s₁) := by omega
      rw [hidx, collatz_iter_add, collatz_iter_add, hs₁]
    have hA2 : Collatz.iter (S + v + u') (a * n) = Collatz.iter (S + u + u') (2 ^ u * 3 ^ v * a * n) := by
      have hidx1 : S + v + u' = (s₃ + v) + (S + u' - s₃) := by omega
      have hidx2 : S + u + u' = (s₃ + u) + (S + u' - s₃) := by omega
      conv_lhs => rw [hidx1, collatz_iter_add]
      conv_rhs => rw [hidx2, collatz_iter_add]
      rw [hs₃]
    have hB1 : Collatz.iter (S + u + v') (c * n + d) = Collatz.iter (S + u + v') (c * n) := by
      have hidx : S + u + v' = s₂ + (S + u + v' - s₂) := by omega
      rw [hidx, collatz_iter_add, collatz_iter_add, hs₂]
    have hB2 : Collatz.iter (S + u + v') (c * n) = Collatz.iter (S + u + u') (2 ^ u' * 3 ^ v' * c * n) := by
      have hidx1 : S + u + v' = (s₄ + v') + (S + u - s₄) := by omega
      have hidx2 : S + u + u' = (s₄ + u') + (S + u - s₄) := by omega
      conv_lhs => rw [hidx1, collatz_iter_add]
      conv_rhs => rw [hidx2, collatz_iter_add]
      rw [hs₄]
    rw [hA1, hA2, hB1, hB2, hM_eq]
  have hpartB_6 : HasDensityOne (fun n => ∃ s : ℕ, Collatz.iter s n = Collatz.iter s (6 * n + 1)) := by
    have h6 := hpartB_gen 1 0 6 1 1 1 0 0 le_rfl (by omega) (by norm_num)
    refine density_one_mono (fun n _ ⟨s, hs⟩ => ⟨s + 1, ?_⟩) h6
    simpa only [one_mul, add_zero] using hs
  have hpartB_2 : HasDensityOne (fun n =>
      (∃ s : ℕ, Collatz.iter s n = Collatz.iter (s + 1) (2 * n + 1)) ∧
      ¬ ∃ t : ℕ, Collatz.iter t n = Collatz.iter t (2 * n + 1)) := by
    have h2 := hpartB_gen 1 0 2 1 1 0 0 0 le_rfl (by omega) (by norm_num)
    refine density_one_mono (fun n hn ⟨s, hs⟩ => ?_) h2
    simp only [one_mul, add_zero] at hs
    refine ⟨⟨s, hs⟩, ?_⟩
    rintro ⟨t, ht⟩
    let k := max s t
    have hk_eq1 : Collatz.iter k n = Collatz.iter (k + 1) (2 * n + 1) := by
      have h1 : k = s + (k - s) := by omega
      have h2 : k + 1 = (s + 1) + (k - s) := by omega
      conv_lhs => rw [h1, collatz_iter_add]
      conv_rhs => rw [h2, collatz_iter_add]
      rw [hs]
    have hk_eq2 : Collatz.iter k n = Collatz.iter k (2 * n + 1) := by
      have h1 : k = t + (k - t) := by omega
      rw [h1, collatz_iter_add, collatz_iter_add, ht]
    have hfix : Collatz.step (Collatz.iter k (2 * n + 1)) = Collatz.iter k (2 * n + 1) := by
      have : Collatz.iter (k + 1) (2 * n + 1) = Collatz.step (Collatz.iter k (2 * n + 1)) := by
        rw [collatz_iter_add]; rfl
      rw [← this, ← hk_eq1, hk_eq2]
    exact collatz_step_ne_self (collatz_iter_pos (by omega : 1 ≤ 2 * n + 1) k) hfix
  refine ⟨hpartA, hpartB_gen, hpartB_6, fun ε hε => ?_, ?_⟩
  · obtain ⟨X₀, hX₀⟩ := hpartB_2 ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    have h := hX₀ X hX
    convert h using 3
    congr 1; ext n; simp only [Finset.mem_filter]
  -- Part C: Universal mod-m equidistribution of EVERY Collatz grand orbit!
  obtain ⟨C₁, hC1_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  let C_eq : ℝ := 2 * C₁ * Real.log 3 + 3
  have hCeq_pos : 0 < C_eq := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp only [C_eq]; positivity
  refine ⟨C_eq, hCeq_pos, fun G hG m r X hm hr hX16 => ?_⟩
  have hG_iter : ∀ n s : ℕ, 1 ≤ n → (G n ↔ G (Collatz.iter s n)) := by
    intro n s hn
    induction s generalizing n with
    | zero => exact Iff.rfl
    | succ s ih => exact (hG n hn).trans (ih (Collatz.step n) (collatz_step_pos hn))
  let L := Nat.log 2 X / 2
  obtain ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩ := log_scale_bounds hX16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let A_r := ((Finset.Icc 1 X).filter (fun n => n % m = r ∧ G n)).card
  let A_all := ((Finset.Icc 1 X).filter G).card
  -- Express (m : ℝ) * A_r - A_all as ∑ n ∈ Icc 1 X, w(n) where w(n) = (if n%m=r then m else 0) - 1 if G n else 0!
  let w : ℕ → ℝ := fun n => if G n then (if n % m = r then (m : ℝ) else 0) - 1 else 0
  have hsum_w : ∑ n ∈ Finset.Icc 1 X, w n = (m : ℝ) * (A_r : ℝ) - (A_all : ℝ) := by
    have hsplit : ∀ n : ℕ, w n = (if n % m = r ∧ G n then (m : ℝ) else 0) - (if G n then (1 : ℝ) else 0) := by
      intro n; dsimp only [w]
      by_cases hg : G n
      · by_cases hmr : n % m = r <;> simp only [hg, hmr, and_self, false_and, ↓reduceIte]
      · simp only [hg, and_false, ↓reduceIte]; ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [show (A_r : ℝ) = ∑ n ∈ Finset.Icc 1 X, if n % m = r ∧ G n then (1 : ℝ) else 0 by
        dsimp only [A_r]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · dsimp only [A_all]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  -- Split Icc 1 X into Q = X / m blocks B_k = Icc (m*k + 1) (m*k + m) plus remainder Icc (m*Q + 1) X!
  let Q := X / m
  have hblock_split : ∑ n ∈ Finset.Icc 1 X, w n =
      (∑ k ∈ Finset.range Q, ∑ j ∈ Finset.range m, w (m * k + 1 + j)) +
      ∑ n ∈ Finset.Icc (m * Q + 1) X, w n := by
    have hIcc_union : Finset.Icc 1 X = Finset.Icc 1 (m * Q) ∪ Finset.Icc (m * Q + 1) X := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]
      have : m * Q ≤ X := Nat.mul_div_le X m; omega
    have hdisj : Disjoint (Finset.Icc 1 (m * Q)) (Finset.Icc (m * Q + 1) X) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hIcc_union, Finset.sum_union hdisj]
    congr 1
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => m * p.1 + 1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨k, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hk, hj⟩
      rw [Finset.mem_range] at hk hj
      rw [Finset.mem_Icc]
      dsimp only
      refine ⟨by omega, ?_⟩
      have : m * k + m ≤ m * Q := by
        have h1 : k + 1 ≤ Q := hk
        calc m * k + m = m * (k + 1) := by ring
          _ ≤ m * Q := Nat.mul_le_mul_left m h1
      omega
    · intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
      have hj1 : j₁ < m := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
      have hj2 : j₂ < m := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
      dsimp only at heq
      have h1 : m * k₁ + j₁ = m * k₂ + j₂ := by omega
      have hq : k₁ = k₂ := by
        have hdiv1 : (m * k₁ + j₁) / m = k₁ := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj1, add_zero]
        have hdiv2 : (m * k₂ + j₂) / m = k₂ := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj2, add_zero]
        rw [← hdiv1, ← hdiv2, h1]
      subst hq
      exact Prod.ext rfl (by omega)
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      let k := (n - 1) / m
      let j := (n - 1) % m
      have hj : j < m := Nat.mod_lt _ (by omega)
      have hk : k < Q := Nat.div_lt_of_lt_mul (by omega)
      refine ⟨(k, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hj⟩, ?_⟩
      dsimp only; have := Nat.div_add_mod (n - 1) m; dsimp only [k, j] at *; omega
  -- On every block k where G is constant across all j < m, the block sum is EXACTLY 0!
  have hgood_block : ∀ k < Q, (∀ j < m, G (m * k + 1 + j) ↔ G (m * k + 1)) →
      ∑ j ∈ Finset.range m, w (m * k + 1 + j) = 0 := by
    intro k _ hconst
    by_cases hg : G (m * k + 1)
    · have hrew : ∀ j ∈ Finset.range m,
          w (m * k + 1 + j) = (if (m * k + 1 + j) % m = r then (m : ℝ) else 0) - 1 := fun j hj => by
        dsimp only [w]; have hgj := (hconst j (Finset.mem_range.mp hj)).mpr hg; simp only [hgj, ↓reduceIte]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      -- Exactly one j ∈ range m has (m * k + 1 + j) % m = r!
      let j₀ : ℕ := if r = 0 then m - 1 else r - 1
      have hj₀_lt : j₀ < m := by dsimp only [j₀]; split_ifs <;> omega
      have hj₀_mod : (m * k + 1 + j₀) % m = r := by
        dsimp only [j₀]; split_ifs with hr0
        · rw [hr0, show m * k + 1 + (m - 1) = m * k + m by omega, ← mul_add_one]; exact Nat.mul_mod_right m (k + 1)
        · rw [show m * k + 1 + (r - 1) = m * k + r by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have huniq : ∀ j ∈ Finset.range m, (m * k + 1 + j) % m = r → j = j₀ := by
        intro j hj hmod
        have hj_lt := Finset.mem_range.mp hj
        have h1 : (1 + j) % m = r := by rwa [add_assoc, Nat.mul_add_mod] at hmod
        dsimp only [j₀]; split_ifs with hr0
        · subst hr0
          by_cases hj1 : 1 + j < m
          · rw [Nat.mod_eq_of_lt hj1] at h1; omega
          · omega
        · by_cases hj1 : 1 + j < m
          · rw [Nat.mod_eq_of_lt hj1] at h1; omega
          · have : 1 + j = m := by omega
            rw [this, Nat.mod_self] at h1; omega
      rw [Finset.sum_eq_single j₀]
      · simp only [hj₀_mod, ↓reduceIte, sub_self]
      · intro j hj hne
        have hnm : (m * k + 1 + j) % m ≠ r := fun hm' => hne (huniq j hj hm')
        simp only [hnm, ↓reduceIte]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj₀_lt))
    · refine Finset.sum_eq_zero fun j hj => ?_
      dsimp only [w]
      have hng : ¬ G (m * k + 1 + j) := fun h => hg ((hconst j (Finset.mem_range.mp hj)).mp h)
      simp only [hng, ↓reduceIte]
  -- Each bad block has |block sum| ≤ m AND contains at least one x ∈ Icc 1 X with ¬ coalPred_qb 3 1 1 L x!
  have hblock_abs_le : ∀ k < Q,
      |∑ j ∈ Finset.range m, w (m * k + 1 + j)| ≤
      (m : ℝ) * (((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card : ℝ) := by
    intro k hk
    by_cases hconst : ∀ j < m, G (m * k + 1 + j) ↔ G (m * k + 1)
    · rw [hgood_block k hk hconst, abs_zero]; positivity
    · have hex_bad : ∃ j ∈ Finset.range m, ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ) := by
        by_contra hall
        push Not at hall
        apply hconst
        intro j hj
        induction j with
        | zero => simp
        | succ j ihj =>
          have hprev := ihj (by omega)
          have hcoal := hall j (Finset.mem_range.mpr (by omega))
          have hsync := collatz_sync_of_coalPred (L := L) (n := m * k + 1 + j) (h := 1) hcoal
          have hstep_G : G (m * k + 1 + j + 1) ↔ G (m * k + 1 + j) := by
            rw [hG_iter (m * k + 1 + j + 1) (L + K_plus L ((m * k + 1 + j : ℕ) : ℤ)) (by omega),
              hG_iter (m * k + 1 + j) (L + K_plus L ((m * k + 1 + j : ℕ) : ℤ)) (by omega), hsync]
          exact hstep_G.trans hprev
      have hcard1 : 1 ≤ ((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card := by
        obtain ⟨j, hj, hnc⟩ := hex_bad
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hnc⟩⟩
      -- Also |∑ j < m, w(m*k + 1 + j)| ≤ m (since at most one j has n%m = r contributing +(m-1), others contribute -1 or 0)!
      have hsum_le_m : |∑ j ∈ Finset.range m, w (m * k + 1 + j)| ≤ (m : ℝ) := by
        have hupper : ∑ j ∈ Finset.range m, w (m * k + 1 + j) ≤ (m : ℝ) := by
          let j₀ : ℕ := if r = 0 then m - 1 else r - 1
          have hj₀_lt : j₀ < m := by dsimp only [j₀]; split_ifs <;> omega
          have hpt : ∀ j ∈ Finset.range m, w (m * k + 1 + j) ≤ if j = j₀ then (m : ℝ) else 0 := by
            intro j hj
            have hj_lt := Finset.mem_range.mp hj
            dsimp only [w]
            by_cases hjj : j = j₀
            · subst hjj; simp only [↓reduceIte]; split_ifs <;> linarith
            · simp only [hjj, ↓reduceIte]
              have hnm : (m * k + 1 + j) % m ≠ r := by
                intro hmod
                have h1 : (1 + j) % m = r := by rwa [add_assoc, Nat.mul_add_mod] at hmod
                apply hjj; dsimp only [j₀]; split_ifs with hr0
                · subst hr0
                  by_cases hj1 : 1 + j < m
                  · rw [Nat.mod_eq_of_lt hj1] at h1; omega
                  · omega
                · by_cases hj1 : 1 + j < m
                  · rw [Nat.mod_eq_of_lt hj1] at h1; omega
                  · have : 1 + j = m := by omega
                    rw [this, Nat.mod_self] at h1; omega
              simp only [hnm, ↓reduceIte]; split_ifs <;> linarith
          calc ∑ j ∈ Finset.range m, w (m * k + 1 + j)
              ≤ ∑ j ∈ Finset.range m, (if j = j₀ then (m : ℝ) else 0) := Finset.sum_le_sum hpt
            _ = (m : ℝ) := by rw [Finset.sum_ite_eq']; simp [Finset.mem_range.mpr hj₀_lt]
        have hlower : -(m : ℝ) ≤ ∑ j ∈ Finset.range m, w (m * k + 1 + j) := by
          calc -(m : ℝ) = ∑ _ ∈ Finset.range m, (-1 : ℝ) := by simp
            _ ≤ ∑ j ∈ Finset.range m, w (m * k + 1 + j) := Finset.sum_le_sum fun j _ => by
                dsimp only [w]; split_ifs <;> linarith
        exact abs_le.mpr ⟨hlower, hupper⟩
      have hcard1_r : (1 : ℝ) ≤ (((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card : ℝ) := by
        exact_mod_cast hcard1
      nlinarith
  -- Bound remainder |∑ n ∈ Icc (m*Q + 1) X, w n| ≤ m * m!
  have hrem_abs : |∑ n ∈ Finset.Icc (m * Q + 1) X, w n| ≤ (m : ℝ) ^ 2 := by
    have hcard_rem : (Finset.Icc (m * Q + 1) X).card ≤ m := by
      rw [Nat.card_Icc]
      have h1 : X - m * Q < m := by
        have := Nat.div_add_mod X m; have := Nat.mod_lt X (by omega : 0 < m); dsimp only [Q]; omega
      omega
    have hpt_w : ∀ n : ℕ, |w n| ≤ (m : ℝ) := fun n => by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp only [w]; split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_zero]; exact hm_pos.le
    calc |∑ n ∈ Finset.Icc (m * Q + 1) X, w n|
        ≤ ∑ n ∈ Finset.Icc (m * Q + 1) X, |w n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Icc (m * Q + 1) X, (m : ℝ) := Finset.sum_le_sum fun n _ => hpt_w n
      _ = ((Finset.Icc (m * Q + 1) X).card : ℝ) * (m : ℝ) := by simp
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_rem) hm_pos.le
      _ = (m : ℝ) ^ 2 := by ring
  -- Sum the bad-element counts over all k < Q: bounded by #{x ∈ Icc 1 X : ¬ coalPred_qb 3 1 1 L x}!
  have hbad_sum_le : ∑ k ∈ Finset.range Q,
      ((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card ≤
      ((Finset.Icc 1 X).filter (fun x : ℕ => ¬ coalPred_qb 3 1 1 L (x : ℤ))).card := by
    have hbi : ∑ k ∈ Finset.range Q,
        ((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card =
        (((Finset.range Q) ×ˢ (Finset.range m)).filter (fun p => ¬ coalPred_qb 3 1 1 L ((m * p.1 + 1 + p.2 : ℕ) : ℤ))).card := by
      simp_rw [Finset.card_filter]; rw [← Finset.sum_product']
    rw [hbi]
    refine Finset.card_le_card_of_injOn (fun p => m * p.1 + 1 + p.2) ?_ ?_
    · intro ⟨k, j⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hnc⟩
      rcases Finset.mem_product.mp hprod with ⟨hk, hj⟩
      rw [Finset.mem_range] at hk hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hmQ : m * Q ≤ X := Nat.mul_div_le X m
      have hle : m * k + m ≤ m * Q := by
        calc m * k + m = m * (k + 1) := by ring
          _ ≤ m * Q := Nat.mul_le_mul_left m hk
      dsimp only
      exact ⟨⟨by omega, by omega⟩, hnc⟩
    · intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
      have hj1 : j₁ < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
      have hj2 : j₂ < m := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
      dsimp only at heq
      have h1 : m * k₁ + j₁ = m * k₂ + j₂ := by omega
      have hq : k₁ = k₂ := by
        have hdiv1 : (m * k₁ + j₁) / m = k₁ := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj1, add_zero]
        have hdiv2 : (m * k₂ + j₂) / m = k₂ := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj2, add_zero]
        rw [← hdiv1, ← hdiv2, h1]
      subst hq; exact Prod.ext rfl (by omega)
  -- Put everything together!
  have hap1 : (((Finset.Icc 1 X).filter (fun x : ℕ => ¬ coalPred_qb 3 1 1 L (x : ℤ))).card : ℝ) ≤
      (1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ) := by
    have := ap_non_coal_count_le (a := 1) le_rfl 0 1 L X
    simpa only [Nat.cast_one, one_mul, add_zero] using this
  have htot_abs : |(m : ℝ) * (A_r : ℝ) - (A_all : ℝ)| ≤
      (m : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) + (m : ℝ) ^ 2 := by
    rw [← hsum_w, hblock_split]
    calc |(∑ k ∈ Finset.range Q, ∑ j ∈ Finset.range m, w (m * k + 1 + j)) + ∑ n ∈ Finset.Icc (m * Q + 1) X, w n|
        ≤ |∑ k ∈ Finset.range Q, ∑ j ∈ Finset.range m, w (m * k + 1 + j)| + |∑ n ∈ Finset.Icc (m * Q + 1) X, w n| :=
          abs_add_le _ _
      _ ≤ (∑ k ∈ Finset.range Q, |∑ j ∈ Finset.range m, w (m * k + 1 + j)|) + (m : ℝ) ^ 2 :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hrem_abs
      _ ≤ (∑ k ∈ Finset.range Q, (m : ℝ) * (((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card : ℝ)) + (m : ℝ) ^ 2 :=
          add_le_add (Finset.sum_le_sum fun k hk => hblock_abs_le k (Finset.mem_range.mp hk)) le_rfl
      _ = (m : ℝ) * (∑ k ∈ Finset.range Q, (((Finset.range m).filter (fun j => ¬ coalPred_qb 3 1 1 L ((m * k + 1 + j : ℕ) : ℤ))).card : ℝ)) + (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (m : ℝ) * (((Finset.Icc 1 X).filter (fun x : ℕ => ¬ coalPred_qb 3 1 1 L (x : ℤ))).card : ℝ) + (m : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hbad_sum_le) hm_pos.le) le_rfl
      _ ≤ (m : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) + (m : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hap1 hm_pos.le) le_rfl
  have hr1 : 1 - c_plus 1 L ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by
    have h1 := (hrate L hL1 1 (by decide)).2.2
    rw [Int.cast_one, abs_one, show (1 + 2 : ℝ) = 3 by norm_num] at h1
    calc 1 - c_plus 1 L ≤ C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) := by
          linarith [show C₁ * Real.log 3 / Real.sqrt (L : ℝ) = C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) by ring]
      _ ≤ C₁ * Real.log 3 * (2 / Real.sqrt (Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_sqrt (mul_nonneg hC1_pos.le (Real.log_nonneg (by norm_num)))
      _ = 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by ring
  have h2L_div : (2 ^ L : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (Real.log (X : ℝ)) := by
    have hsqrtX_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    calc (2 ^ L : ℝ) / (X : ℝ)
        ≤ Real.sqrt (X : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h2L_le hX_pos.le
      _ = 1 / Real.sqrt (X : ℝ) := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
          field_simp [ne_of_gt hX_pos, ne_of_gt hsqrtX_pos]; linarith
      _ ≤ 1 / Real.sqrt (Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog_pos) hsqrt_log_le
  have h1X_div : (1 : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (Real.log (X : ℝ)) := by
    have hsqrt_le_X : Real.sqrt (Real.log (X : ℝ)) ≤ (X : ℝ) := by
      have h1 : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_left hX_pos.le]; nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (show 1 ≤ X by omega)]
      exact hsqrt_log_le.trans h1
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog_pos) hsqrt_le_X
  have hdiff_eq : (A_r : ℝ) / ((X : ℝ) / (m : ℝ)) - (A_all : ℝ) / (X : ℝ) =
      ((m : ℝ) * (A_r : ℝ) - (A_all : ℝ)) / (X : ℝ) := by
    field_simp [ne_of_gt hX_pos, ne_of_gt hm_pos]
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  change |(A_r : ℝ) / ((X : ℝ) / (m : ℝ)) - (A_all : ℝ) / (X : ℝ)| ≤ _
  rw [hdiff_eq, abs_div, abs_of_pos hX_pos]
  calc |(m : ℝ) * (A_r : ℝ) - (A_all : ℝ)| / (X : ℝ)
      ≤ ((m : ℝ) * ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) + (m : ℝ) ^ 2) / (X : ℝ) :=
        div_le_div_of_nonneg_right htot_abs hX_pos.le
    _ = (m : ℝ) * ((1 - c_plus 1 L) + (2 ^ L : ℝ) / (X : ℝ)) + (m : ℝ) ^ 2 * ((1 : ℝ) / (X : ℝ)) := by
        field_simp [ne_of_gt hX_pos]
    _ ≤ (m : ℝ) ^ 2 * ((2 * C₁ * Real.log 3 + 1) / Real.sqrt (Real.log (X : ℝ))) +
        (m : ℝ) ^ 2 * (1 / Real.sqrt (Real.log (X : ℝ))) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left h1X_div (by positivity))
        have h1 : (1 - c_plus 1 L) + (2 ^ L : ℝ) / (X : ℝ) ≤ (2 * C₁ * Real.log 3 + 1) / Real.sqrt (Real.log (X : ℝ)) := by
          rw [add_div]; exact add_le_add hr1 h2L_div
        have hnn : 0 ≤ (2 * C₁ * Real.log 3 + 1) / Real.sqrt (Real.log (X : ℝ)) := by
          have : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity
        exact (mul_le_mul_of_nonneg_left h1 hm_pos.le).trans (mul_le_mul_of_nonneg_right hm_le_sq hnn)
    _ ≤ C_eq * (m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ)) := by
        dsimp only [C_eq]
        have hnn : 0 ≤ (m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ)) := by positivity
        linarith [show (m : ℝ) ^ 2 * ((2 * C₁ * Real.log 3 + 1) / Real.sqrt (Real.log (X : ℝ))) +
            (m : ℝ) ^ 2 * (1 / Real.sqrt (Real.log (X : ℝ))) =
            (2 * C₁ * Real.log 3 + 2) * ((m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ))) by ring,
          show (2 * C₁ * Real.log 3 + 3) * (m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ)) =
            (2 * C₁ * Real.log 3 + 3) * ((m : ℝ) ^ 2 / Real.sqrt (Real.log (X : ℝ))) by ring]

end Pillar1CoalescenceAndQ3

/-! ============================================================================================
## PILLAR 2 — UNIVERSAL SLIDING-SPLIT CHARACTER-SUM BOUNDS & EXACT BITWISE HENSEL POLYNOMIALS
============================================================================================ -/

section Pillar2SlidingSplitAndHensel

/-- Multiplicative Fourier coefficient `F̂(χ) = |G_L|⁻¹ ∑_{x ∈ G_L} F(x) * star(χ(x))`
on `G_L = (ZMod (2 ^ L))ˣ`. -/
noncomputable def charHat {L : ℕ} (F : (ZMod (2 ^ L))ˣ → ℂ) (χ : (ZMod (2 ^ L))ˣ →* ℂ) : ℂ :=
  ((Fintype.card (ZMod (2 ^ L))ˣ : ℂ))⁻¹ * ∑ x : (ZMod (2 ^ L))ˣ, F x * star (χ x)

/-- Normalized `L^2` squared norm on `G_L = (ZMod (2 ^ L))ˣ`. -/
noncomputable def l2NormSq {L : ℕ} (F : (ZMod (2 ^ L))ˣ → ℂ) : ℝ :=
  ((Fintype.card (ZMod (2 ^ L))ˣ : ℝ))⁻¹ * ∑ x : (ZMod (2 ^ L))ˣ, ‖F x‖ ^ 2

/-- Normalized `L^2` norm on `G_L = (ZMod (2 ^ L))ˣ`. -/
noncomputable def l2Norm {L : ℕ} (F : (ZMod (2 ^ L))ˣ → ℂ) : ℝ :=
  Real.sqrt (l2NormSq F)

/-- Conductor `2 ^ r` predicate for a character `χ : (ZMod (2 ^ L))ˣ →* ℂ`. -/
def HasConductor {L : ℕ} (χ : (ZMod (2 ^ L))ˣ →* ℂ) (r : ℕ) : Prop :=
  r ≤ L ∧
  ((r = 0 ∧ ∀ x, χ x = 1) ∨
   (2 ≤ r ∧
    (∀ x y : (ZMod (2 ^ L))ˣ, x.val.val % 2 ^ r = y.val.val % 2 ^ r → χ x = χ y) ∧
    ¬ (∀ x y : (ZMod (2 ^ L))ˣ, x.val.val % 2 ^ (r - 1) = y.val.val % 2 ^ (r - 1) → χ x = χ y)))

/-- Helper: lift `x ∈ (ZMod (2 ^ r))ˣ` and `q ∈ Fin (2 ^ (L - r))` to `x + 2^r * q ∈ (ZMod (2 ^ L))ˣ`. -/
noncomputable def liftUnit {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    (x : (ZMod (2 ^ r))ˣ) (q : ℕ) : (ZMod (2 ^ L))ˣ :=
  let v : ZMod (2 ^ L) := ((x.val.val + 2 ^ r * q : ℕ) : ZMod (2 ^ L))
  have hodd : (x.val.val + 2 ^ r * q) % 2 = 1 := by
    have hxodd : x.val.val % 2 = 1 := unit_two_pow_val_odd hr x
    have h2r : 2 ^ r % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.add_mod, Nat.mul_mod, h2r, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, hxodd]
  (isUnit_of_odd_zmod_two_pow (by omega : 1 ≤ L) hodd).unit

/-- Conditional expectation `F_r(x) = 𝔼[F(n) | n ≡ x (mod 2^r)]` on `(ZMod (2 ^ r))ˣ`. -/
noncomputable def projTail {L : ℕ} (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ L)
    (F : (ZMod (2 ^ L))ˣ → ℂ) (x : (ZMod (2 ^ r))ˣ) : ℂ :=
  ((2 ^ (L - r) : ℂ))⁻¹ * ∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr hrL x q)

/-- Factorized phase `F_c(x) = exp(i ∑_{j=L₀}^{L-1} c_j * w_j(x))` on `G_L`. -/
noncomputable def factorizedPhase (L₀ L : ℕ) (c : ℕ → ℝ) (x : (ZMod (2 ^ L))ˣ) : ℂ :=
  Complex.exp (Complex.I * ∑ j ∈ Finset.Ico L₀ L, (c j : ℂ) * (w_plus j (x.val.val : ℤ) : ℂ))

private lemma card_units_two_pow {L : ℕ} (hL : 1 ≤ L) :
    Fintype.card (ZMod (2 ^ L))ˣ = 2 ^ (L - 1) := by
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  rw [ZMod.card_units_eq_totient]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos m)]
  simp

private lemma liftUnit_val {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    (x : (ZMod (2 ^ r))ˣ) {q : ℕ} (hq : q < 2 ^ (L - r)) :
    (liftUnit hr hrL x q).val.val = x.val.val + 2 ^ r * q := by
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  have hx : x.val.val < 2 ^ r := ZMod.val_lt x.val
  have hlt : x.val.val + 2 ^ r * q < 2 ^ L := by
    have hq1 : q + 1 ≤ 2 ^ (L - r) := hq
    calc x.val.val + 2 ^ r * q
        < 2 ^ r + 2 ^ r * q := by omega
      _ = 2 ^ r * (q + 1) := by ring
      _ ≤ 2 ^ r * 2 ^ (L - r) := Nat.mul_le_mul_left _ hq1
      _ = 2 ^ L := by rw [← pow_add, Nat.add_sub_cancel' hrL]
  unfold liftUnit
  exact ZMod.val_natCast_of_lt hlt

private lemma sum_units_split {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (f : (ZMod (2 ^ L))ˣ → ℂ) :
    ∑ x : (ZMod (2 ^ L))ˣ, f x =
      ∑ x₀ : (ZMod (2 ^ r))ˣ, ∑ q ∈ Finset.range (2 ^ (L - r)), f (liftUnit hr hrL x₀ q) := by
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : (ZMod (2 ^ r))ˣ × ℕ) _ => liftUnit hr hrL p.1 p.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro ⟨x₁, q₁⟩ h₁ ⟨x₂, q₂⟩ h₂ heq
    have hq1 : q₁ < 2 ^ (L - r) := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
    have hq2 : q₂ < 2 ^ (L - r) := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
    have hv := congr_arg (fun u : (ZMod (2 ^ L))ˣ => u.val.val) heq
    rw [liftUnit_val hr hrL x₁ hq1, liftUnit_val hr hrL x₂ hq2] at hv
    have hx1 : x₁.val.val < 2 ^ r := ZMod.val_lt x₁.val
    have hx2 : x₂.val.val < 2 ^ r := ZMod.val_lt x₂.val
    have hmod : x₁.val.val = x₂.val.val := by
      have h1 : (x₁.val.val + 2 ^ r * q₁) % 2 ^ r = x₁.val.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
      have h2 : (x₂.val.val + 2 ^ r * q₂) % 2 ^ r = x₂.val.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2]
      rw [← h1, ← h2, hv]
    have hq_eq : q₁ = q₂ := by
      have h2r : 0 < 2 ^ r := pow_pos (by omega) r
      have : 2 ^ r * q₁ = 2 ^ r * q₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left h2r this
    have hx_eq : x₁ = x₂ := by
      apply Units.ext
      rw [← ZMod.natCast_zmod_val x₁.val, ← ZMod.natCast_zmod_val x₂.val, hmod]
    exact Prod.ext hx_eq hq_eq
  · intro x _
    let r0 : ℕ := x.val.val % 2 ^ r
    let q0 : ℕ := x.val.val / 2 ^ r
    have hodd : r0 % 2 = 1 := by
      have hxodd : x.val.val % 2 = 1 := unit_two_pow_val_odd (by omega : 1 ≤ L) x
      have h2dvd : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      have := Nat.mod_mod_of_dvd x.val.val h2dvd
      omega
    have hu0 : IsUnit (r0 : ZMod (2 ^ r)) := isUnit_of_odd_zmod_two_pow hr hodd
    have hq0_lt : q0 < 2 ^ (L - r) := by
      have hxlt : x.val.val < 2 ^ r * 2 ^ (L - r) := by
        rw [← pow_add, Nat.add_sub_cancel' hrL]; exact ZMod.val_lt x.val
      exact Nat.div_lt_of_lt_mul hxlt
    refine ⟨(hu0.unit, q0), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hq0_lt⟩, ?_⟩
    apply Units.ext
    have hr0_lt : r0 < 2 ^ r := Nat.mod_lt _ (pow_pos (by omega) r)
    have hu0_val : hu0.unit.val.val = r0 := ZMod.val_natCast_of_lt hr0_lt
    have hv := liftUnit_val hr hrL hu0.unit hq0_lt
    rw [hu0_val] at hv
    have hnat : r0 + 2 ^ r * q0 = x.val.val := by
      dsimp only [r0, q0]; rw [add_comm]; exact Nat.div_add_mod x.val.val (2 ^ r)
    rw [← ZMod.natCast_zmod_val (liftUnit hr hrL hu0.unit q0).val, hv, hnat, ZMod.natCast_zmod_val]

private lemma sum_units_split_real {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (f : (ZMod (2 ^ L))ˣ → ℝ) :
    ∑ x : (ZMod (2 ^ L))ˣ, f x =
      ∑ x₀ : (ZMod (2 ^ r))ˣ, ∑ q ∈ Finset.range (2 ^ (L - r)), f (liftUnit hr hrL x₀ q) := by
  have hc := sum_units_split hr hrL (fun x => (f x : ℂ))
  have h1 : (∑ x : (ZMod (2 ^ L))ˣ, (f x : ℂ)).re = ∑ x : (ZMod (2 ^ L))ˣ, f x := by simp
  have h2 : (∑ x₀ : (ZMod (2 ^ r))ˣ, ∑ q ∈ Finset.range (2 ^ (L - r)), (f (liftUnit hr hrL x₀ q) : ℂ)).re =
      ∑ x₀ : (ZMod (2 ^ r))ˣ, ∑ q ∈ Finset.range (2 ^ (L - r)), f (liftUnit hr hrL x₀ q) := by simp
  rw [← h1, hc, h2]

private lemma l2Norm_projTail_le {r L : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    (F : (ZMod (2 ^ L))ˣ → ℂ) :
    l2Norm (projTail r hr hrL F) ≤ l2Norm F := by
  unfold l2Norm
  refine Real.sqrt_le_sqrt ?_
  unfold l2NormSq
  rw [card_units_two_pow hr, card_units_two_pow (by omega : 1 ≤ L)]
  have hcs : ∀ x : (ZMod (2 ^ r))ˣ,
      ‖projTail r hr hrL F x‖ ^ 2 ≤
        ((2 ^ (L - r) : ℝ))⁻¹ * ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ ^ 2 := by
    intro x
    unfold projTail
    rw [norm_mul, norm_inv, Complex.norm_pow, Complex.norm_ofNat, mul_pow, inv_pow]
    have hnorm_sum : ‖∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr hrL x q)‖ ^ 2 ≤
        (2 ^ (L - r) : ℝ) * ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ ^ 2 := by
      have h1 : ‖∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr hrL x q)‖ ≤
          ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ := norm_sum_le _ _
      have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr hrL x q))]) h1
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ (L - r)))
        (fun _ => (1 : ℝ)) (fun q => ‖F (liftUnit hr hrL x q)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat] at h3
      exact h2.trans h3
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (L - r) := by positivity
    calc (((2 : ℝ) ^ (L - r)) ^ 2)⁻¹ * ‖∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr hrL x q)‖ ^ 2
        ≤ (((2 : ℝ) ^ (L - r)) ^ 2)⁻¹ *
            ((2 : ℝ) ^ (L - r) * ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = ((2 : ℝ) ^ (L - r))⁻¹ * ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ ^ 2 := by
          field_simp
  calc (((2 ^ (r - 1) : ℕ) : ℝ))⁻¹ * ∑ x : (ZMod (2 ^ r))ˣ, ‖projTail r hr hrL F x‖ ^ 2
      ≤ (((2 ^ (r - 1) : ℕ) : ℝ))⁻¹ *
          ∑ x : (ZMod (2 ^ r))ˣ,
            (((2 ^ (L - r) : ℝ))⁻¹ * ∑ q ∈ Finset.range (2 ^ (L - r)), ‖F (liftUnit hr hrL x q)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hcs x) (by positivity)
    _ = (((2 ^ (L - 1) : ℕ) : ℝ))⁻¹ * ∑ x : (ZMod (2 ^ L))ˣ, ‖F x‖ ^ 2 := by
        rw [← Finset.mul_sum, sum_units_split_real hr hrL (fun x => ‖F x‖ ^ 2), ← mul_assoc]
        congr 1
        rw [← mul_inv]
        congr 1
        push_cast
        rw [← pow_add]
        congr 1
        omega

/-- Additive Fourier coefficient on `ZMod (2 ^ k)`. -/
noncomputable def addHat {k : ℕ} (h : ZMod (2 ^ k) → ℂ) (ξ : ZMod (2 ^ k)) : ℂ :=
  ((2 ^ k : ℂ))⁻¹ * ∑ y : ZMod (2 ^ k),
    h y * Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y.val : ℕ) : ℂ) / (2 ^ k : ℂ))

/-- Exact additive Parseval identity on `ZMod (2 ^ k)`. -/
private lemma additive_parseval {k : ℕ} (h : ZMod (2 ^ k) → ℂ) :
    ∑ ξ : ZMod (2 ^ k), ‖addHat h ξ‖ ^ 2 = ((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2 := by
  have h2k_pos : 0 < 2 ^ k := pow_pos (by omega) k
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt h2k_pos⟩
  have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
  let e : ℕ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (2 ^ k : ℂ))
  have horth : ∀ y₁ y₂ : ZMod (2 ^ k),
      ∑ ξ : ZMod (2 ^ k),
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₁.val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
        star (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₂.val : ℕ) : ℂ) / (2 ^ k : ℂ))) =
      if y₁ = y₂ then (2 ^ k : ℂ) else 0 := by
    intro y₁ y₂
    have hterm : ∀ ξ : ZMod (2 ^ k),
        Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₁.val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
        star (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₂.val : ℕ) : ℂ) / (2 ^ k : ℂ))) =
        (e ((y₂ - y₁).val)) ^ ξ.val := by
      intro ξ
      rw [RCLike.star_def, ← Complex.exp_conj]
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_pow, neg_mul, mul_neg, neg_neg]
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      have hmod : (ξ.val * (y₂ - y₁).val : ℤ) ≡ (ξ.val : ℤ) * ((y₂.val : ℤ) - (y₁.val : ℤ)) [ZMOD (2 ^ k : ℤ)] := by
        have h1 : ((((y₂ - y₁).val : ℤ) - ((y₂.val : ℤ) - (y₁.val : ℤ)) : ℤ) : ZMod (2 ^ k)) = 0 := by
          simp
        have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ (((y₂ - y₁).val : ℤ) - ((y₂.val : ℤ) - (y₁.val : ℤ))) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
        have hdvd' : (2 ^ k : ℤ) ∣ (((y₂ - y₁).val : ℤ) - ((y₂.val : ℤ) - (y₁.val : ℤ))) := by
          exact_mod_cast hdvd
        obtain ⟨t, ht⟩ := hdvd'
        refine Int.modEq_iff_dvd.mpr ⟨-(ξ.val : ℤ) * t, ?_⟩
        linear_combination -(ξ.val : ℤ) * ht
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
      have hexp : -(2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₁.val)) / 2 ^ k +
          2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₂.val) / 2 ^ k =
          ↑ξ.val * (2 * ↑Real.pi * Complex.I * ↑(y₂ - y₁).val / 2 ^ k) +
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        have htc : (ξ.val : ℂ) * ((y₂.val : ℂ) - (y₁.val : ℂ)) =
            (ξ.val : ℂ) * ((y₂ - y₁).val : ℂ) + (2 ^ k : ℂ) * (t : ℂ) := by
          have : (ξ.val : ℤ) * ((y₂.val : ℤ) - (y₁.val : ℤ)) =
              (ξ.val : ℤ) * ((y₂ - y₁).val : ℤ) + (2 ^ k : ℤ) * t := by
            linarith
          exact_mod_cast this
        have h2k_c : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
        apply mul_right_cancel₀ h2k_c
        calc (-(2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₁.val)) / 2 ^ k +
                2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₂.val) / 2 ^ k) * 2 ^ k
            = (2 * ↑Real.pi * Complex.I) * ((ξ.val : ℂ) * ((y₂.val : ℂ) - (y₁.val : ℂ))) := by
                push_cast; field_simp [h2k_c]; ring
          _ = (2 * ↑Real.pi * Complex.I) * ((ξ.val : ℂ) * ((y₂ - y₁).val : ℂ) + (2 ^ k : ℂ) * (t : ℂ)) := by
                rw [htc]
          _ = (↑ξ.val * (2 * ↑Real.pi * Complex.I * ↑(y₂ - y₁).val / 2 ^ k) +
                ↑t * (2 * ↑Real.pi * Complex.I)) * 2 ^ k := by
                field_simp [h2k_c]
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hterm]
    have hreidx : ∑ ξ : ZMod (2 ^ k), (e (y₂ - y₁).val) ^ ξ.val =
        ∑ j ∈ Finset.range (2 ^ k), (e (y₂ - y₁).val) ^ j := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) (fun ξ _ => Finset.mem_range.mpr (ZMod.val_lt ξ))
        (fun ξ₁ _ ξ₂ _ h => ZMod.val_injective _ h)
        (fun j hj => ⟨(j : ZMod (2 ^ k)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun _ _ => rfl)
    rw [hreidx]
    by_cases hy : y₁ = y₂
    · subst hy
      simp [e]
    · simp only [hy, ↓reduceIte]
      have hne1 : e (y₂ - y₁).val ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hnat : ((y₂ - y₁).val : ℂ) / (2 ^ k : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc 2 * Real.pi * Complex.I * (((y₂ - y₁).val : ℂ) / (2 ^ k : ℂ))
              = 2 * Real.pi * Complex.I * ((y₂ - y₁).val : ℂ) / (2 ^ k : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
        have hmul : ((y₂ - y₁).val : ℂ) = (n : ℂ) * (2 ^ k : ℂ) := by
          rw [← hnat]; field_simp
        have hint : ((y₂ - y₁).val : ℤ) = n * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hmul
        have hlt : (y₂ - y₁).val < 2 ^ k := ZMod.val_lt _
        have hval0 : (y₂ - y₁).val = 0 := by
          by_contra hne0
          have hpos : (0 : ℤ) < ((y₂ - y₁).val : ℤ) := by omega
          have h2k_z : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h2k_pos
          have hn_pos : 1 ≤ n := by nlinarith
          have hge : ((2 ^ k : ℕ) : ℤ) ≤ n * ((2 ^ k : ℕ) : ℤ) := by nlinarith
          have hlt_z : ((y₂ - y₁).val : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hlt
          linarith
        have hsub0 : y₂ - y₁ = 0 := by
          rw [← ZMod.natCast_zmod_val (y₂ - y₁), hval0, Nat.cast_zero]
        exact hy (sub_eq_zero.mp hsub0).symm
      have hpow1 : (e (y₂ - y₁).val) ^ (2 ^ k) = 1 := by
        dsimp only [e]
        rw [← Complex.exp_nat_mul]
        have : (2 ^ k : ℕ) * (2 * Real.pi * Complex.I * ((y₂ - y₁).val : ℂ) / (2 ^ k : ℂ)) =
            (((y₂ - y₁).val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom := geom_sum_mul (e (y₂ - y₁).val) (2 ^ k)
      rw [hpow1, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
  have hc : (∑ ξ : ZMod (2 ^ k), ((‖addHat h ξ‖ ^ 2 : ℝ) : ℂ)) =
      ((((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm_sq, addHat]
    have hfactor : ∀ ξ : ZMod (2 ^ k),
        ((2 ^ k : ℂ))⁻¹ * (∑ y : ZMod (2 ^ k),
          h y * Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y.val : ℕ) : ℂ) / (2 ^ k : ℂ))) *
        star (((2 ^ k : ℂ))⁻¹ * ∑ y : ZMod (2 ^ k),
          h y * Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y.val : ℕ) : ℂ) / (2 ^ k : ℂ))) =
        (((2 ^ k : ℂ) ^ 2))⁻¹ *
          ∑ y₁ : ZMod (2 ^ k), ∑ y₂ : ZMod (2 ^ k),
            h y₁ * star (h y₂) *
              (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₁.val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
               star (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y₂.val : ℕ) : ℂ) / (2 ^ k : ℂ)))) := by
      intro ξ
      rw [star_mul, star_inv₀, star_pow, star_ofNat, star_sum]
      simp_rw [star_mul]
      have hreord : ((2 ^ k : ℂ))⁻¹ * (∑ y : ZMod (2 ^ k),
            h y * Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y.val : ℕ) : ℂ) / (2 ^ k : ℂ))) *
          ((∑ x : ZMod (2 ^ k),
            star (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (2 ^ k : ℂ))) * star (h x)) *
           ((2 ^ k : ℂ))⁻¹) =
          (((2 ^ k : ℂ) ^ 2))⁻¹ *
            ((∑ y : ZMod (2 ^ k),
              h y * Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * y.val : ℕ) : ℂ) / (2 ^ k : ℂ))) *
             (∑ x : ZMod (2 ^ k),
              star (Complex.exp (-2 * Real.pi * Complex.I * ((ξ.val * x.val : ℕ) : ℂ) / (2 ^ k : ℂ))) * star (h x))) := by
        rw [sq, mul_inv]; ring
      rw [hreord]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ y₁ : ZMod (2 ^ k), ∑ ξ : ZMod (2 ^ k), ∑ y₂ : ZMod (2 ^ k),
        h y₁ * star (h y₂) *
          (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₁.val) / 2 ^ k) *
           star (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₂.val) / 2 ^ k))) =
        ∑ y₁ : ZMod (2 ^ k), ∑ y₂ : ZMod (2 ^ k),
          h y₁ * star (h y₂) *
            ∑ ξ : ZMod (2 ^ k),
              (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₁.val) / 2 ^ k) *
               star (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(ξ.val * y₂.val) / 2 ^ k))) := by
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul]
    simp_rw [← hnorm_sq]
    push_cast
    field_simp
  have hc' : ((∑ ξ : ZMod (2 ^ k), ‖addHat h ξ‖ ^ 2 : ℝ) : ℂ) =
      ((((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum] using hc
  exact Complex.ofReal_injective hc'

/-- Exact additive linearization of a primitive character `χ* : (ZMod (2 ^ r))ˣ →* ℂ`
on the subgroup `1 + 2^m * q` where `m = ⌈r/2⌉` and `k = r - m = ⌊r/2⌋`. -/
private lemma primChar_linearize_half {r : ℕ} (hr : 2 ≤ r)
    (χ : (ZMod (2 ^ r))ˣ →* ℂ)
    (hprim : ¬ ∀ x y : (ZMod (2 ^ r))ˣ, x.val.val % 2 ^ (r - 1) = y.val.val % 2 ^ (r - 1) → χ x = χ y) :
    let m := (r + 1) / 2
    let k := r - m
    ∃ a : (ZMod (2 ^ k))ˣ, ∀ (n₀ : (ZMod (2 ^ m))ˣ) (q : ℕ), q < 2 ^ k →
      χ (liftUnit (by omega : 1 ≤ m) (by omega : m ≤ r) n₀ q) =
        χ (liftUnit (by omega : 1 ≤ m) (by omega : m ≤ r) n₀ 0) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) /
          (2 ^ k : ℂ)) := by
  intro m k
  have hm1 : 1 ≤ m := by omega
  have hm_le_r : m ≤ r := by omega
  have hk1 : 1 ≤ k := by omega
  have h2m_ge : r ≤ 2 * m := by omega
  have hmk : m + k = r := by omega
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (pow_pos (by omega) m)⟩
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (pow_pos (by omega) k)⟩
  -- Define unit u_step = 1 + 2^m ∈ (ZMod (2^r))ˣ
  have hunit_step : ∀ t : ℕ, IsUnit ((1 + 2 ^ m * t : ℕ) : ZMod (2 ^ r)) := by
    intro t
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    obtain ⟨c, hc⟩ := h2m
    have hodd : (1 + 2 ^ m * t) % 2 = 1 := by
      have : 1 + 2 ^ m * t = 1 + 2 * (c * t) := by rw [hc]; ring
      omega
    exact isUnit_of_odd_zmod_two_pow (by omega : 1 ≤ r) hodd
  let stepUnit (t : ℕ) : (ZMod (2 ^ r))ˣ := (hunit_step t).unit
  -- Because 2*m ≥ r, stepUnit (t₁ + t₂) = stepUnit t₁ * stepUnit t₂!
  have hstep_mul : ∀ t₁ t₂ : ℕ, stepUnit (t₁ + t₂) = stepUnit t₁ * stepUnit t₂ := by
    intro t₁ t₂
    apply Units.ext
    simp only [stepUnit, IsUnit.unit_spec, Units.val_mul]
    push_cast
    have h2m0 : (2 : ZMod (2 ^ r)) ^ (2 * m) = 0 := by
      have hdvd : 2 ^ r ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 h2m_ge
      obtain ⟨c, hc⟩ := hdvd
      have : ((2 ^ (2 * m) : ℕ) : ZMod (2 ^ r)) = 0 := by
        rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      exact_mod_cast this
    have hexp : ((1 : ZMod (2 ^ r)) + 2 ^ m * ↑t₁) * (1 + 2 ^ m * ↑t₂) =
        1 + 2 ^ m * (↑t₁ + ↑t₂) + (2 : ZMod (2 ^ r)) ^ (2 * m) * (↑t₁ * ↑t₂) := by
      rw [two_mul, pow_add]; ring
    rw [hexp, h2m0, zero_mul, add_zero]
  have hstep_pow : ∀ t : ℕ, stepUnit t = (stepUnit 1) ^ t := by
    intro t
    induction t with
    | zero => apply Units.ext; simp [stepUnit]
    | succ t ih => rw [hstep_mul t 1, ih, pow_succ]
  -- (stepUnit 1)^(2^k) = 1
  have horder : (stepUnit 1) ^ (2 ^ k) = 1 := by
    rw [← hstep_pow]
    apply Units.ext
    simp only [stepUnit, IsUnit.unit_spec, Units.val_one]
    have hmk' : 2 ^ m * 2 ^ k = 2 ^ r := by rw [← pow_add, hmk]
    rw [hmk', Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
  -- Hence (χ (stepUnit 1)) ^ (2^k) = 1, so χ (stepUnit 1) = exp(2πi a₀ / 2^k) for some a₀ < 2^k
  have hχ_pow : (χ (stepUnit 1)) ^ (2 ^ k) = 1 := by
    rw [← map_pow, horder, map_one]
  -- Extract a₀ : ℕ < 2^k with χ (stepUnit 1) = exp(2πi a₀ / 2^k)
  obtain ⟨a₀, ha₀_lt, ha₀_eq⟩ : ∃ a₀ : ℕ, a₀ < 2 ^ k ∧
      χ (stepUnit 1) = Complex.exp (2 * Real.pi * Complex.I * (a₀ : ℂ) / (2 ^ k : ℂ)) := by
    have hnorm : ‖χ (stepUnit 1)‖ = 1 := by
      have h1 : ‖χ (stepUnit 1)‖ ^ (2 ^ k) = 1 := by rw [← norm_pow, hχ_pow, norm_one]
      have hnn : 0 ≤ ‖χ (stepUnit 1)‖ := norm_nonneg _
      have hne : 2 ^ k ≠ 0 := Nat.ne_of_gt (pow_pos (by omega) k)
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have := pow_lt_one₀ hnn hlt hne; linarith
      · have := one_lt_pow₀ hgt hne; linarith
    have hne0 : χ (stepUnit 1) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
    let θ := Complex.arg (χ (stepUnit 1))
    have hpolar : χ (stepUnit 1) = Complex.exp (θ * Complex.I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (χ (stepUnit 1))
      rw [hnorm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hexp1 : Complex.exp ((2 ^ k : ℕ) * (θ * Complex.I)) = 1 := by
      rw [Complex.exp_nat_mul, ← hpolar, hχ_pow]
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨n, hn⟩ := hexp1
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hreal : (2 ^ k : ℝ) * θ = (n : ℝ) * (2 * Real.pi) := by
      have h1 : (((2 ^ k : ℝ) * θ : ℝ) : ℂ) * Complex.I = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast
        have hn' : (2 : ℂ) ^ k * ((θ : ℂ) * Complex.I) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          simpa using hn
        linear_combination hn'
      exact_mod_cast mul_right_cancel₀ hI h1
    let a₀ : ℕ := (n % (2 ^ k : ℤ)).toNat
    have hmod_nn : 0 ≤ n % (2 ^ k : ℤ) := Int.emod_nonneg n (by positivity)
    have hmod_lt : n % (2 ^ k : ℤ) < (2 ^ k : ℤ) := Int.emod_lt_of_pos n (by positivity)
    have ha₀_lt : a₀ < 2 ^ k := by
      have ha_z : (a₀ : ℤ) = n % (2 ^ k : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hlt_z : (a₀ : ℤ) < ((2 ^ k : ℕ) : ℤ) := by rw [ha_z]; exact_mod_cast hmod_lt
      exact_mod_cast hlt_z
    refine ⟨a₀, ha₀_lt, ?_⟩
    rw [hpolar]
    have hdiff_int : ∃ t : ℤ, n = (a₀ : ℤ) + (2 ^ k : ℤ) * t := by
      refine ⟨n / (2 ^ k : ℤ), ?_⟩
      have h := Int.mul_ediv_add_emod n (2 ^ k : ℤ)
      have ha_z : (a₀ : ℤ) = n % (2 ^ k : ℤ) := Int.toNat_of_nonneg hmod_nn
      linarith
    obtain ⟨t, ht⟩ := hdiff_int
    have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
    have hθ_eq : (θ : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (a₀ : ℂ) / (2 ^ k : ℂ) + (t : ℂ) * (2 * Real.pi * Complex.I) := by
      have hrc : (2 ^ k : ℂ) * (θ : ℂ) = (n : ℂ) * (2 * Real.pi) := by exact_mod_cast hreal
      have hnc : (n : ℂ) = (a₀ : ℂ) + (2 ^ k : ℂ) * (t : ℂ) := by exact_mod_cast ht
      apply mul_left_cancel₀ h2k_ne
      calc (2 ^ k : ℂ) * ((θ : ℂ) * Complex.I)
          = ((2 ^ k : ℂ) * (θ : ℂ)) * Complex.I := by ring
        _ = ((a₀ : ℂ) + (2 ^ k : ℂ) * (t : ℂ)) * (2 * Real.pi) * Complex.I := by rw [hrc, hnc]
        _ = (2 ^ k : ℂ) * (2 * Real.pi * Complex.I * (a₀ : ℂ) / (2 ^ k : ℂ) +
              (t : ℂ) * (2 * Real.pi * Complex.I)) := by
            field_simp [h2k_ne]
    rw [hθ_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Primitivity forces a₀ to be ODD!
  have ha₀_odd : a₀ % 2 = 1 := by
    by_contra hnotodd
    have ha₀_even : 2 ∣ a₀ := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨b₀, rfl⟩ := ha₀_even
    have hhalf : χ (stepUnit (2 ^ (k - 1))) = 1 := by
      rw [hstep_pow, map_pow, ha₀_eq, ← Complex.exp_nat_mul]
      have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
      have hexp : (2 ^ (k - 1) : ℕ) * (2 * Real.pi * Complex.I * ((2 * b₀ : ℕ) : ℂ) / (2 ^ k : ℂ)) =
          ((b₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hpow : (2 : ℂ) ^ (k - 1) * 2 = (2 : ℂ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        push_cast
        apply mul_right_cancel₀ h2k_ne
        calc (2 : ℂ) ^ (k - 1) * (2 * ↑Real.pi * Complex.I * (2 * ↑b₀) / 2 ^ k) * 2 ^ k
            = ((2 : ℂ) ^ (k - 1) * 2) * (↑b₀ * (2 * ↑Real.pi * Complex.I)) := by
                field_simp [h2k_ne]
          _ = ↑b₀ * (2 * ↑Real.pi * Complex.I) * (2 : ℂ) ^ k := by rw [hpow]; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    -- Show χ factors through 2^(r-1), contradicting hprim!
    apply hprim
    intro x y hxy
    have hne_r1 : NeZero (2 ^ (r - 1)) := ⟨Nat.ne_of_gt (pow_pos (by omega) (r - 1))⟩
    have hdiv : (x * y⁻¹).val.val % 2 ^ (r - 1) = 1 % 2 ^ (r - 1) := by
      have h1 : (x.val.val : ZMod (2 ^ (r - 1))) = (y.val.val : ZMod (2 ^ (r - 1))) := by
        rw [← ZMod.natCast_mod x.val.val, ← ZMod.natCast_mod y.val.val, hxy]
      have hdiv' : 2 ^ (r - 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
      have hmap : ZMod.castHom hdiv' (ZMod (2 ^ (r - 1))) (x : ZMod (2 ^ r)) =
          ZMod.castHom hdiv' (ZMod (2 ^ (r - 1))) (y : ZMod (2 ^ r)) := by
        rw [← ZMod.natCast_zmod_val x.val, ← ZMod.natCast_zmod_val y.val]
        simpa [map_natCast] using h1
      have hmul1 : ZMod.castHom hdiv' (ZMod (2 ^ (r - 1))) ((x * y⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r)) = 1 := by
        rw [Units.val_mul, map_mul, hmap, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      have hcast1 : ((x * y⁻¹).val.val : ZMod (2 ^ (r - 1))) = (1 : ZMod (2 ^ (r - 1))) := by
        rw [← ZMod.natCast_zmod_val (x * y⁻¹).val] at hmul1
        simpa [map_natCast] using hmul1
      have hv := congr_arg ZMod.val hcast1
      rw [ZMod.val_natCast, ZMod.val_one'' (by have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)] at hv
      have h1lt' : 1 < 2 ^ (r - 1) := by have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
      rw [Nat.mod_eq_of_lt h1lt']
      exact hv
    have hlt_xy : (x * y⁻¹).val.val < 2 ^ r := ZMod.val_lt _
    have hpow_r : 2 ^ r = 2 ^ (r - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h1lt : 1 < 2 ^ (r - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmod1 : 1 % 2 ^ (r - 1) = 1 := Nat.mod_eq_of_lt h1lt
    rw [hmod1] at hdiv
    have hcases : (x * y⁻¹).val.val = 1 ∨ (x * y⁻¹).val.val = 1 + 2 ^ (r - 1) := by
      have hdm := Nat.div_add_mod (x * y⁻¹).val.val (2 ^ (r - 1))
      have hqlt : (x * y⁻¹).val.val / 2 ^ (r - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow_r]; exact hlt_xy)
      have hqcases : (x * y⁻¹).val.val / 2 ^ (r - 1) = 0 ∨ (x * y⁻¹).val.val / 2 ^ (r - 1) = 1 :=
        Nat.lt_succ_iff.mp hqlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp
      rcases hqcases with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add, hdiv] at hdm; exact hdm.symm
      · right; rw [hq1, mul_one, hdiv, add_comm] at hdm; exact hdm.symm
    have hχ_xy : χ (x * y⁻¹) = 1 := by
      rcases hcases with hc1 | hc2
      · have h1 : x * y⁻¹ = 1 := by
          apply Units.ext; rw [← ZMod.natCast_zmod_val (x * y⁻¹).val, hc1]; simp
        rw [h1, map_one]
      · have h2 : x * y⁻¹ = stepUnit (2 ^ (k - 1)) := by
          apply Units.ext
          simp only [stepUnit, IsUnit.unit_spec]
          have hexp : m + (k - 1) = r - 1 := by omega
          rw [← pow_add, hexp, ← hc2, ZMod.natCast_zmod_val]
        rw [h2, hhalf]
    have := map_mul χ (x * y⁻¹) y
    rw [inv_mul_cancel_right, hχ_xy, one_mul] at this
    exact this
  have ha_unit : IsUnit (a₀ : ZMod (2 ^ k)) := isUnit_of_odd_zmod_two_pow hk1 ha₀_odd
  refine ⟨ha_unit.unit, fun n₀ q hq => ?_⟩
  -- Factor liftUnit n₀ q = liftUnit n₀ 0 * stepUnit ((n₀⁻¹ * q).val) in (ZMod (2^r))ˣ!
  let t : ℕ := (((n₀.val.val : ZMod (2 ^ k))⁻¹ * (q : ZMod (2 ^ k))).val)
  have hn0_odd : n₀.val.val % 2 = 1 := unit_two_pow_val_odd hm1 n₀
  have hn0_unit_k : IsUnit (n₀.val.val : ZMod (2 ^ k)) := isUnit_of_odd_zmod_two_pow hk1 hn0_odd
  have hn0_mul_t : ((n₀.val.val * t : ℕ) : ZMod (2 ^ k)) = (q : ZMod (2 ^ k)) := by
    dsimp only [t]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hn0_unit_k, one_mul]
  have hfac_unit : liftUnit hm1 hm_le_r n₀ q = liftUnit hm1 hm_le_r n₀ 0 * stepUnit t := by
    apply Units.ext
    simp only [Units.val_mul, stepUnit, IsUnit.unit_spec]
    have hv1 : (liftUnit hm1 hm_le_r n₀ q).val = ((n₀.val.val + 2 ^ m * q : ℕ) : ZMod (2 ^ r)) := by
      rw [← ZMod.natCast_zmod_val (liftUnit hm1 hm_le_r n₀ q).val, liftUnit_val hm1 hm_le_r n₀ hq]
    have hv0 : (liftUnit hm1 hm_le_r n₀ 0).val = ((n₀.val.val : ℕ) : ZMod (2 ^ r)) := by
      rw [← ZMod.natCast_zmod_val (liftUnit hm1 hm_le_r n₀ 0).val,
        liftUnit_val hm1 hm_le_r n₀ (pow_pos (by omega) k)]
      simp
    rw [hv1, hv0]
    push_cast
    -- Need 2^m * q = 2^m * (n₀.val.val * t) in ZMod (2^r), which follows from q ≡ n₀ * t (mod 2^k)!
    have hmod_r : (2 : ZMod (2 ^ r)) ^ m * ((n₀.val.val : ZMod (2 ^ r)) * (t : ZMod (2 ^ r)) - (q : ZMod (2 ^ r))) = 0 := by
      have h1 : ((2 ^ k : ℕ) : ℤ) ∣ ((n₀.val.val : ℤ) * (t : ℤ) - (q : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp
        push_cast
        exact sub_eq_zero.mpr (by exact_mod_cast hn0_mul_t)
      have hsub : ((2 ^ r : ℕ) : ℤ) ∣ ((2 ^ m : ℤ) * ((n₀.val.val : ℤ) * (t : ℤ) - (q : ℤ))) := by
        obtain ⟨c, hc⟩ := h1
        refine ⟨c, ?_⟩
        rw [hc]; push_cast; rw [← hmk, pow_add]; ring
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ r)).mpr hsub
      simpa using h0
    linear_combination -hmod_r
  rw [hfac_unit, map_mul, hstep_pow, map_pow, ha₀_eq, ← Complex.exp_nat_mul]
  congr 1
  -- Show t * (2πi a₀ / 2^k) ≡ 2πi ((a * n₀⁻¹ * q).val) / 2^k (mod 2πi)
  have hmod_a : ((a₀ * t : ℕ) : ZMod (2 ^ k)) =
      ha_unit.unit.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k)) := by
    dsimp only [t]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]
    rfl
  have hdvd_a : ((2 ^ k : ℕ) : ℤ) ∣
      (((a₀ * t : ℕ) : ℤ) - ((ha_unit.unit.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hmod_a, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨c, hc⟩ := hdvd_a
  have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
  have hexp_eq : (t : ℂ) * (2 * Real.pi * Complex.I * (a₀ : ℂ) / (2 ^ k : ℂ)) =
      2 * Real.pi * Complex.I *
        (((ha_unit.unit.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) /
        (2 ^ k : ℂ) + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    have hcc : (a₀ : ℂ) * (t : ℂ) =
        (((ha_unit.unit.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) +
        (2 ^ k : ℂ) * (c : ℂ) := by
      have : (a₀ : ℤ) * (t : ℤ) =
          ((ha_unit.unit.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℤ) +
          (2 ^ k : ℤ) * c := by push_cast at hc; omega
      exact_mod_cast this
    apply mul_right_cancel₀ h2k_ne
    calc (t : ℂ) * (2 * ↑Real.pi * Complex.I * ↑a₀ / 2 ^ k) * 2 ^ k
        = (2 * ↑Real.pi * Complex.I) * (↑a₀ * ↑t) := by field_simp [h2k_ne]
      _ = (2 * ↑Real.pi * Complex.I) *
            (↑(ha_unit.unit.val * (↑n₀.val.val)⁻¹ * ↑q).val + 2 ^ k * ↑c) := by rw [hcc]
      _ = (2 * ↑Real.pi * Complex.I * ↑(ha_unit.unit.val * (↑n₀.val.val)⁻¹ * ↑q).val / 2 ^ k +
            ↑c * (2 * ↑Real.pi * Complex.I)) * 2 ^ k := by field_simp [h2k_ne]
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Master sliding-split core bound powering BOTH Theorem 6 and Theorem 7. -/
private lemma sliding_split_core_bound {r : ℕ} (hr : 2 ≤ r)
    (χ : (ZMod (2 ^ r))ˣ →* ℂ)
    (hprim : ¬ ∀ x y : (ZMod (2 ^ r))ˣ, x.val.val % 2 ^ (r - 1) = y.val.val % 2 ^ (r - 1) → χ x = χ y)
    (φ : (ZMod (2 ^ ((r + 1) / 2)))ˣ → ℂ) (hφ : ∀ n₀, ‖φ n₀‖ ≤ 1)
    (h : ZMod (2 ^ (r - (r + 1) / 2)) → ℂ) :
    let m := (r + 1) / 2
    let k := r - m
    ‖((Fintype.card (ZMod (2 ^ r))ˣ : ℂ))⁻¹ *
      ∑ n₀ : (ZMod (2 ^ m))ˣ, ∑ q ∈ Finset.range (2 ^ k),
        φ n₀ * h ((T_plus^[m] ((liftUnit (by omega : 1 ≤ m) (by omega : m ≤ r) n₀ q).val.val : ℤ) : ℤ) :
          ZMod (2 ^ k)) *
        star (χ (liftUnit (by omega : 1 ≤ m) (by omega : m ≤ r) n₀ q))‖ ≤
      Real.sqrt (2 * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
        Real.sqrt (((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2) := by
  intro m k
  have hm1 : 1 ≤ m := by omega
  have hm_le_r : m ≤ r := by omega
  have hk1 : 1 ≤ k := by omega
  have hmk : m + k = r := by omega
  have hkm : k ≤ m := by omega
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (pow_pos (by omega) m)⟩
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (pow_pos (by omega) k)⟩
  obtain ⟨a, ha⟩ := primChar_linearize_half hr χ hprim
  -- Norm of χ x is 1 (since χ is a homomorphism from a finite group to ℂ)
  have hχ_norm : ∀ x : (ZMod (2 ^ r))ˣ, ‖χ x‖ = 1 := by
    intro x
    have hpow : (χ x) ^ (Fintype.card (ZMod (2 ^ r))ˣ) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have h1 : ‖χ x‖ ^ (Fintype.card (ZMod (2 ^ r))ˣ) = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : Fintype.card (ZMod (2 ^ r))ˣ ≠ 0 := Fintype.card_ne_zero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ (norm_nonneg _) hlt hpos]
    · linarith [one_lt_pow₀ hgt hpos]
  -- Define frequency ξ(n₀) = a * n₀⁻¹ * 3^{-K(m, n₀)} ∈ (ZMod (2^k))ˣ
  have h3u_k : IsUnit (3 : ZMod (2 ^ k)) := isUnit_three_zmod_two_pow k
  let ξ : (ZMod (2 ^ m))ˣ → ZMod (2 ^ k) := fun n₀ =>
    a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (((3 : ZMod (2 ^ k))⁻¹) ^ K_plus m (n₀.val.val : ℤ))
  -- For each n₀, the inner sum over q < 2^k equals 2^k * phase * addHat h (ξ n₀)
  have hinner : ∀ n₀ : (ZMod (2 ^ m))ˣ,
      ‖∑ q ∈ Finset.range (2 ^ k),
        φ n₀ * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
        star (χ (liftUnit hm1 hm_le_r n₀ q))‖ ≤
      (2 ^ k : ℝ) * ‖addHat h (ξ n₀)‖ := by
    intro n₀
    have hn0_odd : n₀.val.val % 2 = 1 := unit_two_pow_val_odd hm1 n₀
    have hn0_u : IsUnit (n₀.val.val : ZMod (2 ^ k)) := isUnit_of_odd_zmod_two_pow hk1 hn0_odd
    have h3K_u : IsUnit ((3 : ZMod (2 ^ k)) ^ K_plus m (n₀.val.val : ℤ)) := h3u_k.pow _
    let C0 : ZMod (2 ^ k) := (T_plus^[m] (n₀.val.val : ℤ) : ZMod (2 ^ k))
    let S0 : ZMod (2 ^ k) := (3 : ZMod (2 ^ k)) ^ K_plus m (n₀.val.val : ℤ)
    -- Rewrite each term using ha and T_plus_iterate_linear
    have hsum_eq : ∑ q ∈ Finset.range (2 ^ k),
        φ n₀ * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
        star (χ (liftUnit hm1 hm_le_r n₀ q)) =
        φ n₀ * star (χ (liftUnit hm1 hm_le_r n₀ 0)) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
          ((2 ^ k : ℂ) * addHat h (ξ n₀)) := by
      -- Substitute y = C0 + S0 * q (bijection ZMod (2^k) → ZMod (2^k))
      have hterm_q : ∀ q ∈ Finset.range (2 ^ k),
          φ n₀ * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
          star (χ (liftUnit hm1 hm_le_r n₀ q)) =
          φ n₀ * star (χ (liftUnit hm1 hm_le_r n₀ 0)) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
            (h (C0 + S0 * (q : ZMod (2 ^ k))) *
             Complex.exp (-2 * Real.pi * Complex.I * (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ))) := by
        intro q hq
        have hq_lt : q < 2 ^ k := Finset.mem_range.mp hq
        rw [liftUnit_val hm1 hm_le_r n₀ hq_lt]
        have hlin : (T_plus^[m] (((n₀.val.val + 2 ^ m * q : ℕ) : ℤ)) : ZMod (2 ^ k)) =
            C0 + S0 * (q : ZMod (2 ^ k)) := by
          have h1 : ((n₀.val.val + 2 ^ m * q : ℕ) : ℤ) = 2 ^ m * (q : ℤ) + (n₀.val.val : ℤ) := by
            push_cast; ring
          rw [h1, (T_plus_iterate_linear m (q : ℤ) (n₀.val.val : ℤ)).2]
          dsimp only [C0, S0]
          push_cast; ring
        rw [hlin, ha n₀ q hq_lt, star_mul']
        -- star(exp(2πi * z / 2^k)) = exp(-2πi * z / 2^k)
        have hstar_exp : star (Complex.exp (2 * Real.pi * Complex.I *
            (((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I *
              (((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ)) := by
          rw [RCLike.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_div₀, map_mul, map_pow, map_ofNat, map_natCast,
            Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hstar_exp]
        -- Check that ξ n₀ * (C0 + S0 * q) - ξ n₀ * C0 = a * n₀⁻¹ * q in ZMod (2^k)!
        have hphase_mod : ξ n₀ * (C0 + S0 * (q : ZMod (2 ^ k))) - ξ n₀ * C0 =
            a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k)) := by
          dsimp only [ξ, S0]
          have h3inv : ((3 : ZMod (2 ^ k))⁻¹) ^ K_plus m (n₀.val.val : ℤ) *
              (3 : ZMod (2 ^ k)) ^ K_plus m (n₀.val.val : ℤ) = 1 := by
            rw [← mul_pow, mul_comm (3 : ZMod (2 ^ k))⁻¹, ZMod.mul_inv_of_unit 3 h3u_k, one_pow]
          calc a.val * (n₀.val.val : ZMod (2 ^ k))⁻¹ * (3 : ZMod (2 ^ k))⁻¹ ^ K_plus m n₀.val.val *
                  (C0 + (3 : ZMod (2 ^ k)) ^ K_plus m n₀.val.val * q) -
                a.val * (n₀.val.val : ZMod (2 ^ k))⁻¹ * (3 : ZMod (2 ^ k))⁻¹ ^ K_plus m n₀.val.val * C0
              = a.val * (n₀.val.val : ZMod (2 ^ k))⁻¹ *
                  ((3 : ZMod (2 ^ k))⁻¹ ^ K_plus m n₀.val.val * (3 : ZMod (2 ^ k)) ^ K_plus m n₀.val.val) * q := by ring
            _ = a.val * (n₀.val.val : ZMod (2 ^ k))⁻¹ * q := by rw [h3inv, mul_one]
        have hexp_comb :
            Complex.exp (2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I *
              (((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ)) := by
          rw [← Complex.exp_add]
          have hdvd : ((2 ^ k : ℕ) : ℤ) ∣
              (((ξ n₀ * C0).val : ℤ) - (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℤ) +
               ((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ k)).mp
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [← hphase_mod]; ring
          obtain ⟨c, hc⟩ := hdvd
          have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
          have heq_arg : 2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ) +
              -2 * Real.pi * Complex.I * (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ) =
              -2 * Real.pi * Complex.I *
                (((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) / (2 ^ k : ℂ) +
              (c : ℂ) * (2 * Real.pi * Complex.I) := by
            have hcc : (((ξ n₀ * C0).val : ℕ) : ℂ) - (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) =
                -(((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℕ) : ℂ) +
                (2 ^ k : ℂ) * (c : ℂ) := by
              have : ((ξ n₀ * C0).val : ℤ) - (((ξ n₀).val * (C0 + S0 * (q : ZMod (2 ^ k))).val : ℕ) : ℤ) =
                  -((a.val * ((n₀.val.val : ZMod (2 ^ k))⁻¹) * (q : ZMod (2 ^ k))).val : ℤ) +
                  (2 ^ k : ℤ) * c := by push_cast at hc; omega
              exact_mod_cast this
            apply mul_right_cancel₀ h2k_ne
            calc (2 * ↑Real.pi * Complex.I * ↑(ξ n₀ * C0).val / 2 ^ k +
                    -2 * ↑Real.pi * Complex.I * ↑((ξ n₀).val * (C0 + S0 * ↑q).val) / 2 ^ k) * 2 ^ k
                = (2 * ↑Real.pi * Complex.I) *
                    (↑(ξ n₀ * C0).val - ↑((ξ n₀).val * (C0 + S0 * ↑q).val)) := by
                    field_simp [h2k_ne]; ring
              _ = (2 * ↑Real.pi * Complex.I) *
                    (-↑(a.val * (↑n₀.val.val)⁻¹ * ↑q).val + 2 ^ k * ↑c) := by rw [hcc]
              _ = (-2 * ↑Real.pi * Complex.I * ↑(a.val * (↑n₀.val.val)⁻¹ * ↑q).val / 2 ^ k +
                    ↑c * (2 * ↑Real.pi * Complex.I)) * 2 ^ k := by field_simp [h2k_ne]
          rw [heq_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        calc φ n₀ * h (C0 + S0 * q) *
              (star (χ (liftUnit hm1 hm_le_r n₀ 0)) *
               Complex.exp (-2 * ↑Real.pi * Complex.I *
                ↑(a.val * (↑n₀.val.val)⁻¹ * ↑q).val / 2 ^ k))
            = φ n₀ * star (χ (liftUnit hm1 hm_le_r n₀ 0)) * h (C0 + S0 * q) *
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                ↑(a.val * (↑n₀.val.val)⁻¹ * ↑q).val / 2 ^ k) := by ring
          _ = φ n₀ * star (χ (liftUnit hm1 hm_le_r n₀ 0)) * h (C0 + S0 * q) *
              (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(ξ n₀ * C0).val / 2 ^ k) *
               Complex.exp (-2 * ↑Real.pi * Complex.I *
                ↑((ξ n₀).val * (C0 + S0 * q).val) / 2 ^ k)) := by rw [← hexp_comb]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm_q, ← Finset.mul_sum]
      congr 1
      unfold addHat
      have h2k_ne : (2 ^ k : ℂ) ≠ 0 := two_pow_ne_zero_complex k
      rw [← mul_assoc, mul_inv_cancel₀ h2k_ne, one_mul]
      refine Finset.sum_bij (fun q _ => C0 + S0 * (q : ZMod (2 ^ k))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 : S0 * (q₁ : ZMod (2 ^ k)) = S0 * (q₂ : ZMod (2 ^ k)) := add_left_cancel heq
        have h2 : (q₁ : ZMod (2 ^ k)) = (q₂ : ZMod (2 ^ k)) := h3K_u.mul_left_cancel h1
        have hv := congr_arg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₂)] at hv
      · intro y _
        let qz : ZMod (2 ^ k) := S0⁻¹ * (y - C0)
        refine ⟨qz.val, Finset.mem_range.mpr (ZMod.val_lt qz), ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp only [qz]
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ h3K_u, one_mul]
        ring
    rw [hsum_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, hχ_norm, mul_one]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((ξ n₀ * C0).val : ℕ) : ℂ) / (2 ^ k : ℂ) =
          (((2 * Real.pi * ((ξ n₀ * C0).val : ℝ) / (2 ^ k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, Complex.norm_pow, Complex.norm_ofNat]
    calc ‖φ n₀‖ * ((2 : ℝ) ^ k * ‖addHat h (ξ n₀)‖)
        ≤ 1 * ((2 : ℝ) ^ k * ‖addHat h (ξ n₀)‖) :=
          mul_le_mul_of_nonneg_right (hφ n₀) (by positivity)
      _ = (2 : ℝ) ^ k * ‖addHat h (ξ n₀)‖ := one_mul _
  -- Multiplicity bound: N(u) = #{n₀ ∈ G_m : ξ(n₀) = u} ≤ m * 2^(m - k)
  let N (u : ZMod (2 ^ k)) : ℕ :=
    ((Finset.univ : Finset (ZMod (2 ^ m))ˣ).filter (fun n₀ => ξ n₀ = u)).card
  have hN_bound : ∀ u : ZMod (2 ^ k), N u ≤ m * 2 ^ (m - k) := by
    intro u
    -- Map n₀ ↦ (K_plus m n₀ - 1, n₀.val.val / 2^k) ∈ range m × range (2^(m-k))
    let S := (Finset.univ : Finset (ZMod (2 ^ m))ˣ).filter (fun n₀ => ξ n₀ = u)
    have hK_pos : ∀ n₀ : (ZMod (2 ^ m))ˣ, 1 ≤ K_plus m (n₀.val.val : ℤ) ∧ K_plus m (n₀.val.val : ℤ) ≤ m := by
      intro n₀
      have hn0_odd : n₀.val.val % 2 = 1 := unit_two_pow_val_odd hm1 n₀
      constructor
      · have h0 : isOddBit ((T_plus)^[0] (n₀.val.val : ℤ)) = 1 := by
          simp only [Function.iterate_zero, id_eq, isOddBit]
          have hne0 : ¬ ((n₀.val.val : ℤ) % 2 = 0) := by omega
          simp only [hne0, ↓reduceIte]
        have hle := Finset.single_le_sum (f := fun j => isOddBit (T_plus^[j] (n₀.val.val : ℤ)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < m))
        rw [h0] at hle
        exact hle
      · unfold K_plus K_qb
        calc ∑ j ∈ Finset.range m, isOddBit (T_plus^[j] (n₀.val.val : ℤ))
            ≤ ∑ _ ∈ Finset.range m, 1 := Finset.sum_le_sum fun j _ => by have := isOddBit_lt_two (T_plus^[j] (n₀.val.val : ℤ)); omega
          _ = m := by simp
    have hmaps : Set.MapsTo (fun n₀ : (ZMod (2 ^ m))ˣ => (K_plus m (n₀.val.val : ℤ) - 1, n₀.val.val / 2 ^ k))
        (S : Set (ZMod (2 ^ m))ˣ)
        ((Finset.range m ×ˢ Finset.range (2 ^ (m - k)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro n₀ _
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only
      have hK := hK_pos n₀
      refine ⟨by omega, ?_⟩
      have hlt : n₀.val.val < 2 ^ k * 2 ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkm]; exact ZMod.val_lt n₀.val
      exact Nat.div_lt_of_lt_mul hlt
    have hinj : Set.InjOn (fun n₀ : (ZMod (2 ^ m))ˣ => (K_plus m (n₀.val.val : ℤ) - 1, n₀.val.val / 2 ^ k))
        (S : Set (ZMod (2 ^ m))ˣ) := by
      intro x hx y hy heq
      have hK_eq : K_plus m (x.val.val : ℤ) = K_plus m (y.val.val : ℤ) := by
        have h1 := (Prod.mk.inj heq).1
        have hxK := (hK_pos x).1
        have hyK := (hK_pos y).1
        omega
      have hdiv_eq : x.val.val / 2 ^ k = y.val.val / 2 ^ k := (Prod.mk.inj heq).2
      have hξ_eq : ξ x = ξ y := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      dsimp only [ξ] at hξ_eq
      rw [hK_eq] at hξ_eq
      have h3inv_u : IsUnit (((3 : ZMod (2 ^ k))⁻¹) ^ K_plus m (y.val.val : ℤ)) := by
        refine isUnit_iff_exists_inv.mpr ⟨(3 : ZMod (2 ^ k)) ^ K_plus m (y.val.val : ℤ), ?_⟩
        rw [← mul_pow, mul_comm (3 : ZMod (2 ^ k))⁻¹, ZMod.mul_inv_of_unit 3 h3u_k, one_pow]
      have h1 : a.val * (x.val.val : ZMod (2 ^ k))⁻¹ = a.val * (y.val.val : ZMod (2 ^ k))⁻¹ :=
        h3inv_u.mul_right_cancel hξ_eq
      have h2 : (x.val.val : ZMod (2 ^ k))⁻¹ = (y.val.val : ZMod (2 ^ k))⁻¹ :=
        a.isUnit.mul_left_cancel h1
      have hxu : IsUnit (x.val.val : ZMod (2 ^ k)) :=
        isUnit_of_odd_zmod_two_pow hk1 (unit_two_pow_val_odd hm1 x)
      have hyu : IsUnit (y.val.val : ZMod (2 ^ k)) :=
        isUnit_of_odd_zmod_two_pow hk1 (unit_two_pow_val_odd hm1 y)
      have hmod_eq : (x.val.val : ZMod (2 ^ k)) = (y.val.val : ZMod (2 ^ k)) := by
        calc (x.val.val : ZMod (2 ^ k))
            = (x.val.val : ZMod (2 ^ k)) * ((y.val.val : ZMod (2 ^ k))⁻¹ * (y.val.val : ZMod (2 ^ k))) := by
              rw [mul_comm _ (y.val.val : ZMod (2 ^ k)), ZMod.mul_inv_of_unit _ hyu, mul_one]
          _ = ((x.val.val : ZMod (2 ^ k)) * (x.val.val : ZMod (2 ^ k))⁻¹) * (y.val.val : ZMod (2 ^ k)) := by
              rw [← mul_assoc, ← h2]
          _ = (y.val.val : ZMod (2 ^ k)) := by rw [ZMod.mul_inv_of_unit _ hxu, one_mul]
      have hrem_eq : x.val.val % 2 ^ k = y.val.val % 2 ^ k := by
        have hv := congr_arg ZMod.val hmod_eq
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      have hval_eq : x.val.val = y.val.val := by
        have e1 := Nat.div_add_mod x.val.val (2 ^ k)
        have e2 := Nat.div_add_mod y.val.val (2 ^ k)
        rw [← e1, ← e2, hdiv_eq, hrem_eq]
      apply Units.ext
      rw [← ZMod.natCast_zmod_val x.val, ← ZMod.natCast_zmod_val y.val, hval_eq]
    calc N u ≤ (Finset.range m ×ˢ Finset.range (2 ^ (m - k))).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = m * 2 ^ (m - k) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hN_sum : ∑ u : ZMod (2 ^ k), (N u : ℝ) = (2 ^ (m - 1) : ℝ) := by
    have hnat : ∑ u : ZMod (2 ^ k), N u = Fintype.card (ZMod (2 ^ m))ˣ := by
      simp only [N]
      rw [← Finset.card_biUnion]
      · congr 1; ext n₀; simp
      · intro u₁ _ u₂ _ hne; change Disjoint _ _
        rw [Finset.disjoint_left]; intro n₀ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard := card_units_two_pow hm1
    exact_mod_cast hnat.trans hcard
  have hN_sq_sum : ∑ u : ZMod (2 ^ k), (N u : ℝ) ^ 2 ≤ (m : ℝ) * (2 : ℝ) ^ (2 * m - k - 1) := by
    calc ∑ u : ZMod (2 ^ k), (N u : ℝ) ^ 2
        = ∑ u : ZMod (2 ^ k), (N u : ℝ) * (N u : ℝ) := by simp_rw [sq]
      _ ≤ ∑ u : ZMod (2 ^ k), ((m : ℝ) * (2 : ℝ) ^ (m - k)) * (N u : ℝ) :=
          Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hN_bound u) (Nat.cast_nonneg _)
      _ = (m : ℝ) * (2 : ℝ) ^ (m - k) * ∑ u : ZMod (2 ^ k), (N u : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (m : ℝ) * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ (m - 1) := by rw [hN_sum]
      _ = (m : ℝ) * (2 : ℝ) ^ (2 * m - k - 1) := by
          rw [mul_assoc, ← pow_add]
          congr 2; omega
  -- Triangle inequality + Cauchy-Schwarz + Additive Parseval!
  have htri : ‖∑ n₀ : (ZMod (2 ^ m))ˣ, ∑ q ∈ Finset.range (2 ^ k),
        φ n₀ * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
        star (χ (liftUnit hm1 hm_le_r n₀ q))‖ ≤
      (2 ^ k : ℝ) * ∑ u : ZMod (2 ^ k), (N u : ℝ) * ‖addHat h u‖ := by
    calc ‖∑ n₀ : (ZMod (2 ^ m))ˣ, _‖
        ≤ ∑ n₀ : (ZMod (2 ^ m))ˣ, ‖∑ q ∈ Finset.range (2 ^ k), _‖ := norm_sum_le _ _
      _ ≤ ∑ n₀ : (ZMod (2 ^ m))ˣ, ((2 ^ k : ℝ) * ‖addHat h (ξ n₀)‖) :=
          Finset.sum_le_sum fun n₀ _ => hinner n₀
      _ = (2 ^ k : ℝ) * ∑ n₀ : (ZMod (2 ^ m))ˣ, ‖addHat h (ξ n₀)‖ := (Finset.mul_sum _ _ _).symm
      _ = (2 ^ k : ℝ) * ∑ u : ZMod (2 ^ k), (N u : ℝ) * ‖addHat h u‖ := by
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := ξ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hconst : ∑ n₀ ∈ (Finset.univ : Finset (ZMod (2 ^ m))ˣ).filter (fun n₀ => ξ n₀ = u),
              ‖addHat h (ξ n₀)‖ =
              ∑ _ ∈ (Finset.univ : Finset (ZMod (2 ^ m))ˣ).filter (fun n₀ => ξ n₀ = u),
              ‖addHat h u‖ :=
            Finset.sum_congr rfl fun n₀ hn₀ => by rw [(Finset.mem_filter.mp hn₀).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcs : ∑ u : ZMod (2 ^ k), (N u : ℝ) * ‖addHat h u‖ ≤
      Real.sqrt (∑ u : ZMod (2 ^ k), (N u : ℝ) ^ 2) *
      Real.sqrt (∑ u : ZMod (2 ^ k), ‖addHat h u‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (2 ^ k)))
      (fun u => (N u : ℝ)) (fun u => ‖addHat h u‖)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  -- Final assembly
  rw [norm_mul, norm_inv, Complex.norm_natCast, card_units_two_pow (by omega : 1 ≤ r)]
  have hcard_eq : ((2 ^ (r - 1) : ℕ) : ℝ)⁻¹ * (2 ^ k : ℝ) = ((2 : ℝ) ^ (m - 1))⁻¹ := by
    push_cast
    have hexp : r - 1 = (m - 1) + k := by omega
    rw [hexp, pow_add]; field_simp
  calc (((2 ^ (r - 1) : ℕ) : ℝ))⁻¹ * ‖∑ n₀ : (ZMod (2 ^ m))ˣ, _‖
      ≤ (((2 ^ (r - 1) : ℕ) : ℝ))⁻¹ * ((2 ^ k : ℝ) * ∑ u : ZMod (2 ^ k), (N u : ℝ) * ‖addHat h u‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((2 : ℝ) ^ (m - 1))⁻¹ * ∑ u : ZMod (2 ^ k), (N u : ℝ) * ‖addHat h u‖ := by
        rw [← mul_assoc, hcard_eq]
    _ ≤ ((2 : ℝ) ^ (m - 1))⁻¹ *
        (Real.sqrt ((m : ℝ) * (2 : ℝ) ^ (2 * m - k - 1)) *
         Real.sqrt (((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← additive_parseval h]
        exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hN_sq_sum) (Real.sqrt_nonneg _))
    _ = Real.sqrt (2 * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
        Real.sqrt (((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2) := by
        rw [← mul_assoc]
        congr 1
        have hsqrt_eq : ((2 : ℝ) ^ (m - 1))⁻¹ * Real.sqrt ((m : ℝ) * (2 : ℝ) ^ (2 * m - k - 1)) =
            Real.sqrt (2 * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          have hlhs_nn : 0 ≤ ((2 : ℝ) ^ (m - 1))⁻¹ * Real.sqrt ((m : ℝ) * (2 : ℝ) ^ (2 * m - k - 1)) := by
            positivity
          have hrhs_nn : 0 ≤ Real.sqrt (2 * (m : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
          rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
          congr 1
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
          have hpow2 : ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have : -(k : ℝ) / 2 * (2 : ℕ) = -(k : ℝ) := by push_cast; ring
            rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
          rw [hpow2]
          have h2e : (2 : ℝ) ^ (2 * m - k - 1) * (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ ((m - 1) * 2) := by
            rw [← pow_add, ← pow_succ']
            congr 1; omega
          rw [← pow_mul]
          field_simp
          have hm2e : (m : ℝ) * ((2 : ℝ) ^ (2 * m - k - 1) * (2 : ℝ) ^ k) =
              (m : ℝ) * (2 * (2 : ℝ) ^ ((m - 1) * 2)) := by rw [h2e]
          linarith
        exact hsqrt_eq

/-- Shared helper: induce a primitive character `χ* : (ZMod (2 ^ r))ˣ →* ℂ` from `χ` of conductor `2 ^ r`. -/
private lemma inducePrimChar {L r : ℕ} (hr2 : 2 ≤ r) (hrL : r ≤ L)
    (χ : (ZMod (2 ^ L))ˣ →* ℂ)
    (hfac : ∀ x y : (ZMod (2 ^ L))ˣ, x.val.val % 2 ^ r = y.val.val % 2 ^ r → χ x = χ y)
    (hprimL : ¬ ∀ x y : (ZMod (2 ^ L))ˣ, x.val.val % 2 ^ (r - 1) = y.val.val % 2 ^ (r - 1) → χ x = χ y) :
    ∃ χs : (ZMod (2 ^ r))ˣ →* ℂ,
      (∀ x : (ZMod (2 ^ r))ˣ, χs x = χ (liftUnit (by omega : 1 ≤ r) hrL x 0)) ∧
      ¬ (∀ x y : (ZMod (2 ^ r))ˣ, x.val.val % 2 ^ (r - 1) = y.val.val % 2 ^ (r - 1) → χs x = χs y) := by
  have hr1 : 1 ≤ r := by omega
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  let χs : (ZMod (2 ^ r))ˣ →* ℂ :=
    { toFun := fun x => χ (liftUnit hr1 hrL x 0)
      map_one' := by
        have h1 : liftUnit hr1 hrL 1 0 = 1 := by
          apply Units.ext
          rw [← ZMod.natCast_zmod_val (liftUnit hr1 hrL 1 0).val,
            liftUnit_val hr1 hrL 1 (pow_pos (by omega) _)]
          have h1v : (1 : (ZMod (2 ^ r))ˣ).val.val = 1 := by
            have hlt : 1 < 2 ^ r := by
              have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr2; omega
            simpa using ZMod.val_natCast_of_lt hlt
          rw [h1v, mul_zero, add_zero, Nat.cast_one, Units.val_one]
        rw [h1, map_one]
      map_mul' := fun x y => by
        rw [← map_mul]
        apply hfac
        rw [liftUnit_val hr1 hrL (x * y) (pow_pos (by omega) _), mul_zero, add_zero]
        have hdiv : 2 ^ r ∣ 2 ^ L := Nat.pow_dvd_pow 2 hrL
        have hm1 : ZMod.castHom hdiv (ZMod (2 ^ r)) (liftUnit hr1 hrL x 0).val = x.val := by
          rw [← ZMod.natCast_zmod_val (liftUnit hr1 hrL x 0).val,
            liftUnit_val hr1 hrL x (pow_pos (by omega) _)]
          simp
        have hm2 : ZMod.castHom hdiv (ZMod (2 ^ r)) (liftUnit hr1 hrL y 0).val = y.val := by
          rw [← ZMod.natCast_zmod_val (liftUnit hr1 hrL y 0).val,
            liftUnit_val hr1 hrL y (pow_pos (by omega) _)]
          simp
        have hm12 := map_mul (ZMod.castHom hdiv (ZMod (2 ^ r))) (liftUnit hr1 hrL x 0).val (liftUnit hr1 hrL y 0).val
        rw [hm1, hm2, ← Units.val_mul, ← Units.val_mul] at hm12
        have hcast : ((liftUnit hr1 hrL x 0 * liftUnit hr1 hrL y 0).val.val : ZMod (2 ^ r)) = (x * y).val := by
          rw [← ZMod.natCast_zmod_val (liftUnit hr1 hrL x 0 * liftUnit hr1 hrL y 0).val] at hm12
          simpa using hm12
        have hv := congr_arg ZMod.val hcast
        rw [ZMod.val_natCast] at hv
        rw [hv, Nat.mod_eq_of_lt (ZMod.val_lt (x * y).val)] }
  refine ⟨χs, fun _ => rfl, ?_⟩
  intro hall
  apply hprimL
  intro x y hxy
  have hproj : ∀ z : (ZMod (2 ^ L))ˣ, ∃ z' : (ZMod (2 ^ r))ˣ,
      z'.val.val = z.val.val % 2 ^ r ∧ χ z = χs z' := by
    intro z
    have hz_odd : (z.val.val % 2 ^ r) % 2 = 1 := by
      have ho := unit_two_pow_val_odd (by omega : 1 ≤ L) z
      have := Nat.mod_mod_of_dvd z.val.val (dvd_pow_self 2 (by omega : r ≠ 0)); omega
    have huz : IsUnit ((z.val.val % 2 ^ r : ℕ) : ZMod (2 ^ r)) := isUnit_of_odd_zmod_two_pow hr1 hz_odd
    have huz_val : huz.unit.val.val = z.val.val % 2 ^ r :=
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos (by omega) r))
    refine ⟨huz.unit, huz_val, ?_⟩
    dsimp only [χs, MonoidHom.coe_mk, OneHom.coe_mk]
    apply hfac
    rw [liftUnit_val hr1 hrL huz.unit (pow_pos (by omega) _), mul_zero, add_zero, huz_val, Nat.mod_mod]
  obtain ⟨x', hx'v, hx'χ⟩ := hproj x
  obtain ⟨y', hy'v, hy'χ⟩ := hproj y
  rw [hx'χ, hy'χ]
  apply hall
  rw [hx'v, hy'v]
  have hdvd : 2 ^ (r - 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd x.val.val hdvd, Nat.mod_mod_of_dvd y.val.val hdvd, hxy]

/-- **Pillar 2, Theorem 6 (`theorem_universal_sliding_split_character_sum_bound`):**
For ANY `1 ≤ L₀ < L`, ANY zero-mean function `F : (ZMod (2 ^ L))ˣ → ℂ` depending only on the
tail bits `(w_{L₀}, ..., w_{L-1})` (equivalently `T_+^{L₀}(x) mod 2^{L - L₀}`), and ANY character
`χ : (ZMod (2 ^ L))ˣ →* ℂ` of conductor `2 ^ r`:
1. If `r ≤ L₀`, then `F̂(χ) = 0` identically;
2. If `L₀ < r ≤ 2 * L₀`, then
   `‖F̂(χ)‖ ≤ √(2 * ⌈r/2⌉) * 2^(-⌊r/2⌋ / 2) * ‖F_r‖₂ ≤ √(L + 1) * 2^(-⌈L₀/2⌉ / 2) * ‖F‖₂`. -/
theorem theorem_universal_sliding_split_character_sum_bound
    {L₀ L r : ℕ} (hL₀ : 1 ≤ L₀) (hL₀L : L₀ < L)
    (F : (ZMod (2 ^ L))ˣ → ℂ)
    (hmean : ∑ x : (ZMod (2 ^ L))ˣ, F x = 0)
    (htail : ∃ g : ZMod (2 ^ (L - L₀)) → ℂ,
      ∀ x : (ZMod (2 ^ L))ˣ, F x = g ((T_plus^[L₀] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ (L - L₀))))
    (χ : (ZMod (2 ^ L))ˣ →* ℂ) (hcond : HasConductor χ r) :
    (r ≤ L₀ → charHat F χ = 0) ∧
    (∀ (hr_gt : L₀ < r), r ≤ 2 * L₀ →
      ‖charHat F χ‖ ≤
        Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) *
          l2Norm (projTail r (by omega) hcond.1 F) ∧
      Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) *
          l2Norm (projTail r (by omega) hcond.1 F) ≤
        Real.sqrt ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2) *
          l2Norm F) := by
  obtain ⟨g, hg⟩ := htail
  have hrL : r ≤ L := hcond.1
  have h2L0 : 0 < 2 ^ L₀ := pow_pos (by omega) L₀
  have h2LL0 : 0 < 2 ^ (L - L₀) := pow_pos (by omega) (L - L₀)
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  have : NeZero (2 ^ L₀) := ⟨Nat.ne_of_gt h2L0⟩
  have : NeZero (2 ^ (L - L₀)) := ⟨Nat.ne_of_gt h2LL0⟩
  -- Mean of g on ZMod (2^(L - L₀)) is 0
  have hg_mean : ∑ y : ZMod (2 ^ (L - L₀)), g y = 0 := by
    have h1 := T_plus_iter_sum_units_eq (m := L₀) (t := L - L₀) (L := L) hL₀ (by omega) g
    have hsumF : ∑ x : (ZMod (2 ^ L))ˣ,
        g ((T_plus^[L₀] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ (L - L₀))) = 0 := by
      simpa [hg] using hmean
    rw [hsumF] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (two_pow_ne_zero_complex (L₀ - 1))
  constructor
  · -- Part 1: r ≤ L₀ ⟹ charHat F χ = 0
    intro hrL₀
    unfold charHat
    rw [sum_units_split hL₀ hL₀L.le]
    have hinner0 : ∀ x₀ : (ZMod (2 ^ L₀))ˣ,
        ∑ q ∈ Finset.range (2 ^ (L - L₀)),
          F (liftUnit hL₀ hL₀L.le x₀ q) * star (χ (liftUnit hL₀ hL₀L.le x₀ q)) = 0 := by
      intro x₀
      -- χ is constant on q < 2^(L - L₀) because r ≤ L₀
      have hχ_const : ∀ q < 2 ^ (L - L₀),
          χ (liftUnit hL₀ hL₀L.le x₀ q) = χ (liftUnit hL₀ hL₀L.le x₀ 0) := by
        intro q hq
        rcases hcond.2 with ⟨rfl, htriv⟩ | ⟨_, hfac, _⟩
        · rw [htriv, htriv]
        · apply hfac
          rw [liftUnit_val hL₀ hL₀L.le x₀ hq, liftUnit_val hL₀ hL₀L.le x₀ (pow_pos (by omega) _)]
          have hdvd : 2 ^ r ∣ 2 ^ L₀ := Nat.pow_dvd_pow 2 hrL₀
          rw [mul_zero, add_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd,
            zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
      have hsum_q : ∑ q ∈ Finset.range (2 ^ (L - L₀)),
          F (liftUnit hL₀ hL₀L.le x₀ q) * star (χ (liftUnit hL₀ hL₀L.le x₀ q)) =
          (∑ q ∈ Finset.range (2 ^ (L - L₀)),
            g ((T_plus^[L₀] (x₀.val.val : ℤ) : ZMod (2 ^ (L - L₀))) +
               (3 : ZMod (2 ^ (L - L₀))) ^ K_plus L₀ (x₀.val.val : ℤ) * (q : ZMod (2 ^ (L - L₀))))) *
            star (χ (liftUnit hL₀ hL₀L.le x₀ 0)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_lt : q < 2 ^ (L - L₀) := Finset.mem_range.mp hq
        rw [hχ_const q hq_lt, hg, liftUnit_val hL₀ hL₀L.le x₀ hq_lt]
        have hlin : (T_plus^[L₀] (((x₀.val.val + 2 ^ L₀ * q : ℕ) : ℤ)) : ZMod (2 ^ (L - L₀))) =
            (T_plus^[L₀] (x₀.val.val : ℤ) : ZMod (2 ^ (L - L₀))) +
              (3 : ZMod (2 ^ (L - L₀))) ^ K_plus L₀ (x₀.val.val : ℤ) * (q : ZMod (2 ^ (L - L₀))) := by
          have h1 : ((x₀.val.val + 2 ^ L₀ * q : ℕ) : ℤ) = 2 ^ L₀ * (q : ℤ) + (x₀.val.val : ℤ) := by
            push_cast; ring
          rw [h1, (T_plus_iterate_linear L₀ (q : ℤ) (x₀.val.val : ℤ)).2]
          push_cast; ring
        rw [hlin]
      rw [hsum_q]
      have h3u : IsUnit ((3 : ZMod (2 ^ (L - L₀))) ^ K_plus L₀ (x₀.val.val : ℤ)) :=
        (isUnit_three_zmod_two_pow (L - L₀)).pow _
      have hbij : ∑ q ∈ Finset.range (2 ^ (L - L₀)),
          g ((T_plus^[L₀] (x₀.val.val : ℤ) : ZMod (2 ^ (L - L₀))) +
             (3 : ZMod (2 ^ (L - L₀))) ^ K_plus L₀ (x₀.val.val : ℤ) * (q : ZMod (2 ^ (L - L₀)))) =
          ∑ y : ZMod (2 ^ (L - L₀)), g y := by
        let C0 : ZMod (2 ^ (L - L₀)) := (T_plus^[L₀] (x₀.val.val : ℤ) : ZMod (2 ^ (L - L₀)))
        let S0 : ZMod (2 ^ (L - L₀)) := (3 : ZMod (2 ^ (L - L₀))) ^ K_plus L₀ (x₀.val.val : ℤ)
        refine Finset.sum_bij (fun q _ => C0 + S0 * (q : ZMod (2 ^ (L - L₀))))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro q₁ hq₁ q₂ hq₂ heq
          have h1 : (q₁ : ZMod (2 ^ (L - L₀))) = (q₂ : ZMod (2 ^ (L - L₀))) :=
            h3u.mul_left_cancel (add_left_cancel heq)
          have hv := congr_arg ZMod.val h1
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₂)] at hv
        · intro y _
          let qz : ZMod (2 ^ (L - L₀)) := S0⁻¹ * (y - C0)
          refine ⟨qz.val, Finset.mem_range.mpr (ZMod.val_lt qz), ?_⟩
          rw [ZMod.natCast_zmod_val]
          dsimp only [qz]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ h3u, one_mul]; ring
      rw [hbij, hg_mean, zero_mul]
    simp_rw [hinner0]
    simp
  · -- Part 2: L₀ < r ≤ 2 * L₀
    intro hr_gt hr_le
    have hr2 : 2 ≤ r := by omega
    have hr1 : 1 ≤ r := by omega
    have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
    rcases hcond.2 with ⟨rfl, _⟩ | ⟨_, hfac, hprimL⟩
    · omega
    -- Induce primitive character χ* : (ZMod (2 ^ r))ˣ →* ℂ
    obtain ⟨χs, hχs_val, hχs_prim⟩ := inducePrimChar hr2 hrL χ hfac hprimL
    -- Show charHat F χ = charHat (projTail r hr1 hrL F) χs
    have hhat_eq : charHat F χ = charHat (projTail r hr1 hrL F) χs := by
      unfold charHat projTail
      rw [sum_units_split hr1 hrL, card_units_two_pow (by omega : 1 ≤ L), card_units_two_pow hr1]
      have hterm : ∀ x₀ : (ZMod (2 ^ r))ˣ,
          ∑ q ∈ Finset.range (2 ^ (L - r)),
            F (liftUnit hr1 hrL x₀ q) * star (χ (liftUnit hr1 hrL x₀ q)) =
          (∑ q ∈ Finset.range (2 ^ (L - r)), F (liftUnit hr1 hrL x₀ q)) * star (χs x₀) := by
        intro x₀
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq => ?_
        congr 2
        rw [hχs_val]
        apply hfac
        rw [liftUnit_val hr1 hrL x₀ (Finset.mem_range.mp hq),
          liftUnit_val hr1 hrL x₀ (pow_pos (by omega) _), mul_zero, add_zero,
          Nat.add_mul_mod_self_left]
      simp_rw [hterm]
      have hpow_eq : ((2 ^ (L - 1) : ℕ) : ℂ)⁻¹ = ((2 ^ (r - 1) : ℕ) : ℂ)⁻¹ * ((2 ^ (L - r) : ℂ))⁻¹ := by
        push_cast; rw [← mul_inv, ← pow_add]; congr 2; omega
      rw [hpow_eq, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₀ _ => by ring
    -- Express projTail r hr1 hrL F x = h (T_plus^[m] x mod 2^k) where m = (r+1)/2, k = r - m!
    let m := (r + 1) / 2
    let k := r - m
    have hm1 : 1 ≤ m := by omega
    have hm_le_L₀ : m ≤ L₀ := by omega
    have hm_le_r : m ≤ r := by omega
    have hkm_eq : r - L₀ + (L₀ - m) = k := by omega
    have h2rl : 0 < 2 ^ (r - L₀) := pow_pos (by omega) _
    have h2k : 0 < 2 ^ k := pow_pos (by omega) _
    have : NeZero (2 ^ (r - L₀)) := ⟨Nat.ne_of_gt h2rl⟩
    have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt h2k⟩
    let gr : ZMod (2 ^ (r - L₀)) → ℂ := fun z =>
      ((2 ^ (L - r) : ℂ))⁻¹ * ∑ t ∈ Finset.range (2 ^ (L - r)),
        g ((z.val + 2 ^ (r - L₀) * t : ℕ) : ZMod (2 ^ (L - L₀)))
    let h : ZMod (2 ^ k) → ℂ := fun u =>
      gr ((T_plus^[L₀ - m] (u.val : ℤ) : ℤ) : ZMod (2 ^ (r - L₀)))
    have hproj_eq : ∀ x : (ZMod (2 ^ r))ˣ,
        projTail r hr1 hrL F x = h ((T_plus^[m] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ k)) := by
      intro x
      unfold projTail
      dsimp only [h, gr]
      -- First: T_plus^[L₀ - m] ((T_plus^[m] x mod 2^k)) ≡ T_plus^[L₀] x (mod 2^(r - L₀))
      have hmod_comp : ((T_plus^[L₀ - m] (((T_plus^[m] (x.val.val : ℤ) : ZMod (2 ^ k)).val : ℤ)) : ℤ) :
          ZMod (2 ^ (r - L₀))) = ((T_plus^[L₀] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ (r - L₀))) := by
        have h1 : (T_plus^[m] (x.val.val : ℤ)) % (2 ^ ((L₀ - m) + (r - L₀)) : ℤ) =
            (((T_plus^[m] (x.val.val : ℤ) : ZMod (2 ^ k)).val : ℤ)) % (2 ^ ((L₀ - m) + (r - L₀)) : ℤ) := by
          have hexp : (L₀ - m) + (r - L₀) = k := by omega
          rw [hexp]
          simpa using zmod_intCast_mod_eq (m := 2 ^ k) (T_plus^[m] (x.val.val : ℤ))
        have h2 := T_plus_mod_shift (L₀ - m) (r - L₀) _ _ h1
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_le_L₀] at h2
        exact zmod_eq_of_mod_eq (m := 2 ^ (r - L₀)) _ _ (by simpa using h2.symm)
      rw [hmod_comp]
      congr 1
      -- Biject q ∈ range (2^(L-r)) with t ∈ range (2^(L-r)) via T_plus^[L₀] (x + 2^r q) = T_plus^[L₀] x + 3^K * 2^(r - L₀) * q
      let z0 : ZMod (2 ^ (r - L₀)) := (T_plus^[L₀] (x.val.val : ℤ) : ZMod (2 ^ (r - L₀)))
      have hz0_diff : ∃ d0 : ℤ, T_plus^[L₀] (x.val.val : ℤ) = (z0.val : ℤ) + 2 ^ (r - L₀) * d0 := by
        have hdvd : ((2 ^ (r - L₀) : ℕ) : ℤ) ∣ (T_plus^[L₀] (x.val.val : ℤ) - (z0.val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (r - L₀))).mp
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [z0]; exact sub_self _
        obtain ⟨d0, hd0⟩ := hdvd
        exact ⟨d0, by push_cast at hd0; omega⟩
      obtain ⟨d0, hd0⟩ := hz0_diff
      have h3u_lr : IsUnit ((3 : ZMod (2 ^ (L - r))) ^ K_plus L₀ (x.val.val : ℤ)) :=
        (isUnit_three_zmod_two_pow (L - r)).pow _
      have : NeZero (2 ^ (L - r)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
      refine Finset.sum_bij
        (fun q _ => ((d0 : ZMod (2 ^ (L - r))) + (3 : ZMod (2 ^ (L - r))) ^ K_plus L₀ (x.val.val : ℤ) * (q : ZMod (2 ^ (L - r)))).val)
        (fun _ _ => Finset.mem_range.mpr (ZMod.val_lt _)) ?_ ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := ZMod.val_injective _ heq
        have h2 := h3u_lr.mul_left_cancel (add_left_cancel h1)
        have hv := congr_arg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₂)] at hv
      · intro t ht
        let S0 : ZMod (2 ^ (L - r)) := (3 : ZMod (2 ^ (L - r))) ^ K_plus L₀ (x.val.val : ℤ)
        let qz : ZMod (2 ^ (L - r)) := S0⁻¹ * ((t : ZMod (2 ^ (L - r))) - (d0 : ZMod (2 ^ (L - r))))
        refine ⟨qz.val, Finset.mem_range.mpr (ZMod.val_lt qz), ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp only [qz, S0]
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ h3u_lr, one_mul, add_sub_cancel,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)]
      · intro q hq
        rw [hg, liftUnit_val hr1 hrL x (Finset.mem_range.mp hq)]
        congr 1
        have hlin : T_plus^[L₀] ((x.val.val + 2 ^ r * q : ℕ) : ℤ) =
            (z0.val : ℤ) + 2 ^ (r - L₀) * (d0 + 3 ^ K_plus L₀ (x.val.val : ℤ) * (q : ℤ)) := by
          have h1 : ((x.val.val + 2 ^ r * q : ℕ) : ℤ) =
              2 ^ L₀ * (2 ^ (r - L₀) * (q : ℤ)) + (x.val.val : ℤ) := by
            push_cast; rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr_gt.le]; ring
          rw [h1, (T_plus_iterate_linear L₀ _ _).2, hd0]; ring
        rw [hlin]
        let tv : ZMod (2 ^ (L - r)) := (d0 : ZMod (2 ^ (L - r))) +
          (3 : ZMod (2 ^ (L - r))) ^ K_plus L₀ (x.val.val : ℤ) * (q : ZMod (2 ^ (L - r)))
        have hdvd_lr : ((2 ^ (L - r) : ℕ) : ℤ) ∣
            ((d0 + 3 ^ K_plus L₀ (x.val.val : ℤ) * (q : ℤ)) - (tv.val : ℤ)) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - r))).mp
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [tv]; ring
        obtain ⟨c, hc⟩ := hdvd_lr
        have hsub : ((2 ^ (L - L₀) : ℕ) : ℤ) ∣
            (((z0.val : ℤ) + 2 ^ (r - L₀) * (d0 + 3 ^ K_plus L₀ (x.val.val : ℤ) * (q : ℤ))) -
              ((z0.val + 2 ^ (r - L₀) * tv.val : ℕ) : ℤ)) := by
          refine ⟨c, ?_⟩
          have hexp : (r - L₀) + (L - r) = L - L₀ := by omega
          push_cast at hc ⊢
          rw [← hexp, pow_add]
          linear_combination (2 : ℤ) ^ (r - L₀) * hc
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - L₀))).mpr hsub
        have h0' : (((z0.val : ℤ) + 2 ^ (r - L₀) * (d0 + 3 ^ K_plus L₀ (x.val.val : ℤ) * (q : ℤ))) : ZMod (2 ^ (L - L₀))) =
            (((z0.val + 2 ^ (r - L₀) * tv.val : ℕ) : ℤ) : ZMod (2 ^ (L - L₀))) :=
          sub_eq_zero.mp (by simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
            Int.cast_natCast, Int.cast_ofNat] using h0)
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] using h0'
    -- Apply sliding_split_core_bound with φ ≡ 1!
    have hcore := sliding_split_core_bound hr2 χs hχs_prim (fun _ => 1) (fun _ => by simp) h
    dsimp only at hcore
    have hlhs_eq : charHat (projTail r hr1 hrL F) χs =
        ((Fintype.card (ZMod (2 ^ r))ˣ : ℂ))⁻¹ *
          ∑ n₀ : (ZMod (2 ^ m))ˣ, ∑ q ∈ Finset.range (2 ^ k),
            (1 : ℂ) * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
            star (χs (liftUnit hm1 hm_le_r n₀ q)) := by
      unfold charHat
      rw [sum_units_split hm1 hm_le_r]
      congr 1
      refine Finset.sum_congr rfl fun n₀ _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hproj_eq, one_mul]
    -- Show ‖h‖₂ = l2Norm (projTail r hr1 hrL F)!
    have hnorm_h : Real.sqrt (((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2) =
        l2Norm (projTail r hr1 hrL F) := by
      unfold l2Norm l2NormSq
      congr 1
      rw [card_units_two_pow hr1]
      have hsum_c := T_plus_iter_sum_units_eq (m := m) (t := k) (L := r) hm1 (by omega)
        (fun y => ((‖h y‖ ^ 2 : ℝ) : ℂ))
      have hsum_r : ∑ x : (ZMod (2 ^ r))ˣ, ‖projTail r hr1 hrL F x‖ ^ 2 =
          (2 ^ (m - 1) : ℝ) * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2 := by
        have h2c : (2 : ℂ) ^ (m - 1) = (((2 : ℝ) ^ (m - 1) : ℝ) : ℂ) := by norm_cast
        rw [h2c, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at hsum_c
        have hre := Complex.ofReal_injective hsum_c
        rw [← hre]
        refine Finset.sum_congr rfl fun x _ => by rw [hproj_eq x]
      rw [hsum_r, ← mul_assoc]
      congr 1
      push_cast
      have hexp2 : r - 1 = (m - 1) + k := by omega
      rw [hexp2, pow_add]; field_simp
    have hk_eq : k = r / 2 := by omega
    rw [hhat_eq, hlhs_eq]
    rw [hnorm_h] at hcore
    have hbound1 : ‖((Fintype.card (ZMod (2 ^ r))ˣ : ℂ))⁻¹ *
          ∑ n₀ : (ZMod (2 ^ m))ˣ, ∑ q ∈ Finset.range (2 ^ k),
            (1 : ℂ) * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
            star (χs (liftUnit hm1 hm_le_r n₀ q))‖ ≤
        Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) *
          l2Norm (projTail r hr1 hrL F) := by
      have hkr : r - (r + 1) / 2 = r / 2 := by omega
      exact hcore.trans_eq (by rw [hkr])
    refine ⟨hbound1, ?_⟩
    -- Compare per-r bound with global bound
    have h1 : Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have : 2 * ((r + 1) / 2) ≤ L + 1 := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (L₀ + 1) / 2 ≤ r / 2 := by omega
      have : (((L₀ + 1) / 2 : ℕ) : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : l2Norm (projTail r hr1 hrL F) ≤ l2Norm F := l2Norm_projTail_le hr1 hrL F
    have h12 : Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) ≤
        Real.sqrt ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2) :=
      mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
    exact mul_le_mul h12 h3 (Real.sqrt_nonneg _) (by positivity)

/-- Exact average of `exp(i ∑_{j < d} c_{a+j} w_j(y))` over `y ∈ ZMod (2 ^ d)`. -/
private lemma factorized_tail_avg (c : ℕ → ℝ) (a d : ℕ) :
    ((2 ^ d : ℂ))⁻¹ * ∑ y : ZMod (2 ^ d),
      Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
    ∏ j ∈ Finset.range d, ((1 + Complex.exp (Complex.I * (c (a + j) : ℂ))) / 2) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have : NeZero (2 ^ (d + 1)) := ⟨Nat.ne_of_gt (pow_pos (by omega) (d + 1))⟩
    have : NeZero (2 ^ d) := ⟨Nat.ne_of_gt (pow_pos (by omega) d)⟩
    have hsplit : ∑ y : ZMod (2 ^ (d + 1)),
          Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
        (1 + Complex.exp (Complex.I * (c a : ℂ))) *
          ∑ u : ZMod (2 ^ d),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)) := by
      let E := (Finset.univ : Finset (ZMod (2 ^ (d + 1)))).filter (fun y => y.val % 2 = 0)
      let O := (Finset.univ : Finset (ZMod (2 ^ (d + 1)))).filter (fun y => y.val % 2 = 1)
      have hEO : (Finset.univ : Finset (ZMod (2 ^ (d + 1)))) = E ∪ O := by
        ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, E, O, true_and]
        exact (true_iff _).mpr (Nat.mod_two_eq_zero_or_one y.val)
      have hdisj : Disjoint E O := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [E, O, Finset.mem_filter] at h1 h2; omega
      rw [hEO, Finset.sum_union hdisj]
      have hshift_sum : ∀ y : ZMod (2 ^ (d + 1)),
          Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
          Complex.exp (Complex.I * ((c a : ℂ) * (isOddBit (y.val : ℤ) : ℂ))) *
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d,
              (c (a + 1 + j) : ℂ) * (w_plus j (((T_plus (y.val : ℤ) : ZMod (2 ^ d)).val : ℤ)) : ℂ)) := by
        intro y
        have hsum_step : ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ) =
            (c a : ℂ) * (isOddBit (y.val : ℤ) : ℂ) +
              ∑ j ∈ Finset.range d,
                (c (a + 1 + j) : ℂ) * (w_plus j (((T_plus (y.val : ℤ) : ZMod (2 ^ d)).val : ℤ)) : ℂ) := by
          rw [Finset.sum_range_succ', add_comm, add_zero]
          refine congrArg₂ (· + ·) (by simp [w_plus]) ?_
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < d := Finset.mem_range.mp hj
          have hidx : a + (j + 1) = a + 1 + j := by omega
          have hbit : w_plus (j + 1) (y.val : ℤ) =
              w_plus j (((T_plus (y.val : ℤ) : ZMod (2 ^ d)).val : ℤ)) := by
            unfold w_plus
            rw [Function.iterate_succ_apply]
            have hmod : T_plus (y.val : ℤ) % (2 ^ d : ℤ) =
                (((T_plus (y.val : ℤ) : ZMod (2 ^ d)).val : ℤ)) % (2 ^ d : ℤ) := by
              simpa using zmod_intCast_mod_eq (m := 2 ^ d) (T_plus (y.val : ℤ))
            exact w_plus_modEq hj_lt hmod
          rw [hidx, hbit]
        rw [hsum_step, mul_add, Complex.exp_add]
      have hE : ∑ y ∈ E,
            Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
          ∑ u : ZMod (2 ^ d),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ZMod (2 ^ (d + 1)) =>
            (T_plus (y.val : ℤ) : ZMod (2 ^ d))) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : ∀ y ∈ E.filter (fun y => (T_plus (y.val : ℤ) : ZMod (2 ^ d)) = u),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)) := by
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyE, hyu⟩
          have heven := (Finset.mem_filter.mp hyE).2
          rw [hshift_sum y, hyu]
          have hbit : isOddBit (y.val : ℤ) = 0 := by
            unfold isOddBit
            have h0 : (y.val : ℤ) % 2 = 0 := by omega
            simp only [h0, ↓reduceIte]
          rw [hbit]; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hcard : (E.filter (fun y => (T_plus (y.val : ℤ) : ZMod (2 ^ d)) = u)).card = 1 := by
          dsimp only [E]; rw [Finset.filter_filter]; exact T_plus_step_zmod_bij_even d u
        rw [hcard, Nat.cast_one, one_mul]
      have hO : ∑ y ∈ O,
            Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
          Complex.exp (Complex.I * (c a : ℂ)) *
          ∑ u : ZMod (2 ^ d),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ZMod (2 ^ (d + 1)) =>
            (T_plus (y.val : ℤ) : ZMod (2 ^ d))) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : ∀ y ∈ O.filter (fun y => (T_plus (y.val : ℤ) : ZMod (2 ^ d)) = u),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range (d + 1), (c (a + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) =
            Complex.exp (Complex.I * (c a : ℂ)) *
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)) := by
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyO, hyu⟩
          have hodd := (Finset.mem_filter.mp hyO).2
          rw [hshift_sum y, hyu]
          have hbit : isOddBit (y.val : ℤ) = 1 := by
            unfold isOddBit
            have h1 : ¬ ((y.val : ℤ) % 2 = 0) := by omega
            simp only [h1, ↓reduceIte]
          rw [hbit]; simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have hcard : (O.filter (fun y => (T_plus (y.val : ℤ) : ZMod (2 ^ d)) = u)).card = 1 := by
          dsimp only [O]; rw [Finset.filter_filter]; exact T_plus_step_zmod_bij_odd d u
        rw [hcard, Nat.cast_one, one_mul]
      rw [hE, hO]; ring
    rw [hsplit, Finset.prod_range_succ']
    have hih := ih (a + 1)
    have h2eq : ((2 ^ (d + 1) : ℂ))⁻¹ = (2 : ℂ)⁻¹ * ((2 ^ d : ℂ))⁻¹ := by
      rw [pow_succ', mul_inv]
    rw [h2eq]
    calc (2 : ℂ)⁻¹ * ((2 ^ d : ℂ))⁻¹ *
          ((1 + Complex.exp (Complex.I * (c a : ℂ))) *
            ∑ u : ZMod (2 ^ d),
              Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ)))
        = ((1 + Complex.exp (Complex.I * (c a : ℂ))) / 2) *
          (((2 ^ d : ℂ))⁻¹ * ∑ u : ZMod (2 ^ d),
            Complex.exp (Complex.I * ∑ j ∈ Finset.range d, (c (a + 1 + j) : ℂ) * (w_plus j (u.val : ℤ) : ℂ))) := by ring
      _ = ((1 + Complex.exp (Complex.I * (c a : ℂ))) / 2) *
          ∏ j ∈ Finset.range d, ((1 + Complex.exp (Complex.I * (c (a + 1 + j) : ℂ))) / 2) := by rw [hih]
      _ = (∏ j ∈ Finset.range d, ((1 + Complex.exp (Complex.I * (c (a + (j + 1)) : ℂ))) / 2)) *
          ((1 + Complex.exp (Complex.I * (c (a + 0) : ℂ))) / 2) := by
        rw [mul_comm, add_zero]
        congr 1; refine Finset.prod_congr rfl fun j _ => by rw [show a + 1 + j = a + (j + 1) by omega]

/-- **Pillar 2, Theorem 7 (`theorem_factorized_sliding_split_character_sum_bound`):**
Factorized sliding-split character-sum bound across ALL conductors `2 ^ r ≤ 2 ^ L` (including
`r > 2 * L₀`!) for arbitrary real weights `(c_j)_{j=L₀}^{L-1}`. -/
theorem theorem_factorized_sliding_split_character_sum_bound
    {L₀ L r : ℕ} (hL₀ : 1 ≤ L₀) (hL₀L : L₀ < L)
    (c : ℕ → ℝ) (χ : (ZMod (2 ^ L))ˣ →* ℂ)
    (hcond : HasConductor χ r) (hr2 : 2 ≤ r) :
    (r ≤ L₀ → charHat (factorizedPhase L₀ L c) χ = 0) ∧
    (L₀ < r →
      ‖charHat (factorizedPhase L₀ L c) χ‖ ≤
        (∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)|) *
          Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) ∧
      (∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)|) *
          Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) ≤
        Real.sqrt ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2)) := by
  have hrL : r ≤ L := hcond.1
  have hr1 : 1 ≤ r := by omega
  have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (pow_pos (by omega) L)⟩
  have : NeZero (2 ^ r) := ⟨Nat.ne_of_gt (pow_pos (by omega) r)⟩
  rcases hcond.2 with ⟨rfl, _⟩ | ⟨_, hfac, hprimL⟩
  · omega
  have havg_tail := factorized_tail_avg c
  -- Norm of (1 + exp(i * θ)) / 2 is |cos(θ / 2)|!
  have hcos_norm : ∀ θ : ℝ, ‖(1 + Complex.exp (Complex.I * (θ : ℂ))) / 2‖ = |Real.cos (θ / 2)| := by
    intro θ
    have h1 : (1 + Complex.exp (Complex.I * (θ : ℂ))) / 2 =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * ((Real.cos (θ / 2) : ℝ) : ℂ) := by
      have hcos : ((Real.cos (θ / 2) : ℝ) : ℂ) =
          (Complex.exp ((θ / 2 : ℂ) * Complex.I) + Complex.exp (-(θ / 2 : ℂ) * Complex.I)) / 2 := by
        have h := Complex.ofReal_cos (θ / 2)
        rw [h, Complex.cos]
        push_cast; ring_nf
      rw [hcos]
      have he1 : Complex.exp (Complex.I * (θ / 2 : ℂ)) * Complex.exp ((θ / 2 : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (Complex.I * (θ / 2 : ℂ)) * Complex.exp (-(θ / 2 : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show Complex.I * (θ / 2 : ℂ) + -(θ / 2 : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
      push_cast
      linear_combination (1 / 2 : ℂ) * (he1.symm + he2.symm)
    rw [h1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  constructor
  · -- Part 1: r ≤ L₀ ⟹ charHat (factorizedPhase L₀ L c) χ = 0
    intro hrL₀
    -- Subtract the mean μ so we can apply Theorem 6!
    let μ : ℂ := ((Fintype.card (ZMod (2 ^ L))ˣ : ℂ))⁻¹ * ∑ x : (ZMod (2 ^ L))ˣ, factorizedPhase L₀ L c x
    let F0 : (ZMod (2 ^ L))ˣ → ℂ := fun x => factorizedPhase L₀ L c x - μ
    have hmean0 : ∑ x : (ZMod (2 ^ L))ˣ, F0 x = 0 := by
      simp only [F0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
      have hne : (Fintype.card (ZMod (2 ^ L))ˣ : ℂ) ≠ 0 := by
        rw [card_units_two_pow (by omega)]; exact_mod_cast two_pow_ne_zero_complex (L - 1)
      field_simp [hne]; ring
    have htail0 : ∃ g : ZMod (2 ^ (L - L₀)) → ℂ,
        ∀ x : (ZMod (2 ^ L))ˣ, F0 x = g ((T_plus^[L₀] (x.val.val : ℤ) : ℤ) : ZMod (2 ^ (L - L₀))) := by
      refine ⟨fun y => Complex.exp (Complex.I * ∑ j ∈ Finset.range (L - L₀),
          (c (L₀ + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) - μ, fun x => ?_⟩
      dsimp only [F0, factorizedPhase]
      congr 2; congr 1
      have hico : ∑ j ∈ Finset.Ico L₀ L, (c j : ℂ) * (w_plus j (x.val.val : ℤ) : ℂ) =
          ∑ j ∈ Finset.range (L - L₀), (c (L₀ + j) : ℂ) * (w_plus (L₀ + j) (x.val.val : ℤ) : ℂ) := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [hico]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < L - L₀ := Finset.mem_range.mp hj
      congr 2
      unfold w_plus
      rw [add_comm L₀ j, Function.iterate_add_apply]
      have : NeZero (2 ^ (L - L₀)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
      exact w_plus_modEq hj_lt (by simpa using zmod_intCast_mod_eq (m := 2 ^ (L - L₀)) (T_plus^[L₀] (x.val.val : ℤ)))
    have h0 := (theorem_universal_sliding_split_character_sum_bound hL₀ hL₀L F0 hmean0 htail0 χ hcond).1 hrL₀
    -- Show ∑ x, star (χ x) = 0 because χ is non-principal (r ≥ 2)!
    have hχ_orth : ∑ x : (ZMod (2 ^ L))ˣ, star (χ x) = 0 := by
      have hnottriv : ∃ y : (ZMod (2 ^ L))ˣ, χ y ≠ 1 := by
        by_contra hall
        push Not at hall
        exact hprimL fun x y _ => (hall x).trans (hall y).symm
      obtain ⟨y, hy⟩ := hnottriv
      have hmul : star (χ y) * ∑ x : (ZMod (2 ^ L))ˣ, star (χ x) = ∑ x : (ZMod (2 ^ L))ˣ, star (χ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x _ => y * x) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun z _ => ⟨y⁻¹ * z, Finset.mem_univ _, mul_inv_cancel_left y z⟩)
          (fun x _ => by rw [map_mul, star_mul', mul_comm])
      have hne1 : star (χ y) ≠ 1 := fun h => hy (by simpa using congr_arg star h)
      have : (star (χ y) - 1) * ∑ x : (ZMod (2 ^ L))ˣ, star (χ x) = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
    have hdiff : charHat F0 χ = charHat (factorizedPhase L₀ L c) χ := by
      unfold charHat F0
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hχ_orth, mul_zero, sub_zero]
    rw [← hdiff, h0]
  · -- Part 2: L₀ < r ≤ L (including r > 2 * L₀!)
    intro hr_gt
    -- Induce primitive χs : (ZMod (2 ^ r))ˣ →* ℂ
    obtain ⟨χs, hχs_val, hχs_prim⟩ := inducePrimChar hr2 hrL χ hfac hprimL
    -- Factor out γ_r = ∏_{j=r}^{L-1} (1 + e^{i c_j})/2 by averaging over q < 2^(L - r)
    let γr : ℂ := ∏ j ∈ Finset.Ico r L, ((1 + Complex.exp (Complex.I * (c j : ℂ))) / 2)
    have hhat_factor : charHat (factorizedPhase L₀ L c) χ =
        γr * charHat (factorizedPhase L₀ r c) χs := by
      unfold charHat
      rw [sum_units_split hr1 hrL, card_units_two_pow (by omega : 1 ≤ L), card_units_two_pow hr1]
      have hq_avg : ∀ x₀ : (ZMod (2 ^ r))ˣ,
          ((2 ^ (L - r) : ℂ))⁻¹ * ∑ q ∈ Finset.range (2 ^ (L - r)),
            factorizedPhase L₀ L c (liftUnit hr1 hrL x₀ q) * star (χ (liftUnit hr1 hrL x₀ q)) =
          γr * (factorizedPhase L₀ r c x₀ * star (χs x₀)) := by
        intro x₀
        have hterm : ∀ q ∈ Finset.range (2 ^ (L - r)),
            factorizedPhase L₀ L c (liftUnit hr1 hrL x₀ q) * star (χ (liftUnit hr1 hrL x₀ q)) =
            factorizedPhase L₀ r c x₀ * star (χs x₀) *
              Complex.exp (Complex.I * ∑ j ∈ Finset.range (L - r),
                (c (r + j) : ℂ) * (w_plus j ((T_plus^[r] (x₀.val.val : ℤ) +
                  3 ^ K_plus r (x₀.val.val : ℤ) * (q : ℤ)) : ℤ) : ℂ)) := by
          intro q hq
          have hq_lt : q < 2 ^ (L - r) := Finset.mem_range.mp hq
          have hχ_eq : χ (liftUnit hr1 hrL x₀ q) = χs x₀ := by
            rw [hχs_val]
            apply hfac
            rw [liftUnit_val hr1 hrL x₀ hq_lt, liftUnit_val hr1 hrL x₀ (pow_pos (by omega) _),
              mul_zero, add_zero, Nat.add_mul_mod_self_left]
          rw [hχ_eq]
          unfold factorizedPhase
          rw [← Finset.sum_Ico_consecutive (f := fun j => (c j : ℂ) * (w_plus j ((liftUnit hr1 hrL x₀ q).val.val : ℤ) : ℂ)) (by omega) hrL,
            mul_add, Complex.exp_add]
          have hprefix : ∑ j ∈ Finset.Ico L₀ r, (c j : ℂ) * (w_plus j ((liftUnit hr1 hrL x₀ q).val.val : ℤ) : ℂ) =
              ∑ j ∈ Finset.Ico L₀ r, (c j : ℂ) * (w_plus j (x₀.val.val : ℤ) : ℂ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [liftUnit_val hr1 hrL x₀ hq_lt]
            have h1 : ((x₀.val.val + 2 ^ r * q : ℕ) : ℤ) = 2 ^ r * (q : ℤ) + (x₀.val.val : ℤ) := by push_cast; ring
            rw [h1, w_plus_periodic (Finset.mem_Ico.mp hj).2]
          have htail_s : ∑ j ∈ Finset.Ico r L, (c j : ℂ) * (w_plus j ((liftUnit hr1 hrL x₀ q).val.val : ℤ) : ℂ) =
              ∑ j ∈ Finset.range (L - r),
                (c (r + j) : ℂ) * (w_plus j ((T_plus^[r] (x₀.val.val : ℤ) +
                  3 ^ K_plus r (x₀.val.val : ℤ) * (q : ℤ)) : ℤ) : ℂ) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [liftUnit_val hr1 hrL x₀ hq_lt]
            congr 2
            unfold w_plus
            rw [add_comm r j, Function.iterate_add_apply]
            have h1 : ((x₀.val.val + 2 ^ r * q : ℕ) : ℤ) = 2 ^ r * (q : ℤ) + (x₀.val.val : ℤ) := by push_cast; ring
            rw [h1, (T_plus_iterate_linear r (q : ℤ) (x₀.val.val : ℤ)).2, add_comm]
          rw [hprefix, htail_s]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have : NeZero (2 ^ (L - r)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
        have h3u : IsUnit ((3 : ZMod (2 ^ (L - r))) ^ K_plus r (x₀.val.val : ℤ)) :=
          (isUnit_three_zmod_two_pow (L - r)).pow _
        have hbij : ∑ q ∈ Finset.range (2 ^ (L - r)),
              Complex.exp (Complex.I * ∑ j ∈ Finset.range (L - r),
                (c (r + j) : ℂ) * (w_plus j (T_plus^[r] (x₀.val.val : ℤ) +
                  3 ^ K_plus r (x₀.val.val : ℤ) * (q : ℤ)) : ℂ)) =
            ∑ y : ZMod (2 ^ (L - r)),
              Complex.exp (Complex.I * ∑ j ∈ Finset.range (L - r),
                (c (r + j) : ℂ) * (w_plus j (y.val : ℤ) : ℂ)) := by
          let C0 : ZMod (2 ^ (L - r)) := (T_plus^[r] (x₀.val.val : ℤ) : ZMod (2 ^ (L - r)))
          let S0 : ZMod (2 ^ (L - r)) := (3 : ZMod (2 ^ (L - r))) ^ K_plus r (x₀.val.val : ℤ)
          refine Finset.sum_bij (fun q _ => C0 + S0 * (q : ZMod (2 ^ (L - r))))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro q₁ hq₁ q₂ hq₂ heq
            have h1 := h3u.mul_left_cancel (add_left_cancel heq)
            have hv := congr_arg ZMod.val h1
            rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₁),
              ZMod.val_natCast_of_lt (Finset.mem_range.mp hq₂)] at hv
          · intro y _
            let qz : ZMod (2 ^ (L - r)) := S0⁻¹ * (y - C0)
            refine ⟨qz.val, Finset.mem_range.mpr (ZMod.val_lt qz), ?_⟩
            rw [ZMod.natCast_zmod_val]; dsimp only [qz]
            rw [← mul_assoc, ZMod.mul_inv_of_unit _ h3u, one_mul]; ring
          · intro q _
            congr 2
            refine Finset.sum_congr rfl fun j hj => ?_
            congr 2
            apply w_plus_modEq (Finset.mem_range.mp hj)
            have hcast : ((((T_plus^[r] (x₀.val.val : ℤ) + 3 ^ K_plus r (x₀.val.val : ℤ) * (q : ℤ)) -
                (((C0 + S0 * (q : ZMod (2 ^ (L - r)))).val : ℤ))) : ℤ) : ZMod (2 ^ (L - r))) = 0 := by
              push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [C0, S0]; ring
            have hdvd : ((2 ^ (L - r) : ℕ) : ℤ) ∣ _ :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (L - r))).mp hcast
            obtain ⟨t, ht⟩ := hdvd
            have : T_plus^[r] (x₀.val.val : ℤ) + 3 ^ K_plus r (x₀.val.val : ℤ) * (q : ℤ) =
                2 ^ (L - r) * t + ((C0 + S0 * (q : ZMod (2 ^ (L - r)))).val : ℤ) := by
              push_cast at ht; omega
            rw [this, Int.mul_add_emod_self_left]
        rw [hbij, mul_left_comm, havg_tail r (L - r)]
        have hγ_eq : γr = ∏ j ∈ Finset.range (L - r), ((1 + Complex.exp (Complex.I * (c (r + j) : ℂ))) / 2) := by
          dsimp only [γr]; rw [Finset.prod_Ico_eq_prod_range]
        rw [← hγ_eq, mul_comm]
      have hpow_eq : ((2 ^ (L - 1) : ℕ) : ℂ)⁻¹ = ((2 ^ (r - 1) : ℕ) : ℂ)⁻¹ * ((2 ^ (L - r) : ℂ))⁻¹ := by
        push_cast; rw [← mul_inv, ← pow_add]; congr 2; omega
      rw [hpow_eq, mul_assoc, Finset.mul_sum]
      simp_rw [hq_avg, ← Finset.mul_sum]
      ring
    -- Now bound ‖charHat (factorizedPhase L₀ r c) χs‖ via sliding_split_core_bound!
    let m := (r + 1) / 2
    let k := r - m
    have hm1 : 1 ≤ m := by omega
    have hm_le_r : m ≤ r := by omega
    have hk_eq : k = r / 2 := by omega
    have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (pow_pos (by omega) m)⟩
    have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (pow_pos (by omega) k)⟩
    -- Define prefix φ on G_m and tail h on ZMod (2^k) covering BOTH m ≤ L₀ and m > L₀!
    let φ : (ZMod (2 ^ m))ˣ → ℂ := fun n₀ =>
      Complex.exp (Complex.I * ∑ j ∈ Finset.Ico L₀ m, (c j : ℂ) * (w_plus j (n₀.val.val : ℤ) : ℂ))
    let h : ZMod (2 ^ k) → ℂ := fun u =>
      Complex.exp (Complex.I * ∑ j ∈ Finset.Ico (max L₀ m) r,
        (c j : ℂ) * (w_plus (j - m) (u.val : ℤ) : ℂ))
    have hφ_norm : ∀ n₀, ‖φ n₀‖ ≤ 1 := by
      intro n₀
      dsimp only [φ]
      have hreal : Complex.I * ∑ j ∈ Finset.Ico L₀ m, (c j : ℂ) * (w_plus j (n₀.val.val : ℤ) : ℂ) =
          (((∑ j ∈ Finset.Ico L₀ m, c j * (w_plus j (n₀.val.val : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hreal, Complex.norm_exp_ofReal_mul_I]
    have hh_norm : ∀ u, ‖h u‖ = 1 := by
      intro u
      dsimp only [h]
      have hreal : Complex.I * ∑ j ∈ Finset.Ico (max L₀ m) r, (c j : ℂ) * (w_plus (j - m) (u.val : ℤ) : ℂ) =
          (((∑ j ∈ Finset.Ico (max L₀ m) r, c j * (w_plus (j - m) (u.val : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hreal, Complex.norm_exp_ofReal_mul_I]
    have hsplit_r : charHat (factorizedPhase L₀ r c) χs =
        ((Fintype.card (ZMod (2 ^ r))ˣ : ℂ))⁻¹ *
          ∑ n₀ : (ZMod (2 ^ m))ˣ, ∑ q ∈ Finset.range (2 ^ k),
            φ n₀ * h ((T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ) : ℤ) : ZMod (2 ^ k)) *
            star (χs (liftUnit hm1 hm_le_r n₀ q)) := by
      unfold charHat
      rw [sum_units_split hm1 hm_le_r]
      congr 1
      refine Finset.sum_congr rfl fun n₀ _ => Finset.sum_congr rfl fun q hq => ?_
      congr 1
      dsimp only [factorizedPhase, φ, h]
      rw [← Complex.exp_add, ← mul_add]
      congr 2
      have hsplit_ico : Finset.Ico L₀ r = Finset.Ico L₀ m ∪ Finset.Ico (max L₀ m) r := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, max_le_iff]; omega
      have hdisj_ico : Disjoint (Finset.Ico L₀ m) (Finset.Ico (max L₀ m) r) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ico, max_le_iff] at h1 h2; omega
      rw [hsplit_ico, Finset.sum_union hdisj_ico]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [liftUnit_val hm1 hm_le_r n₀ (Finset.mem_range.mp hq)]
        have h1 : ((n₀.val.val + 2 ^ m * q : ℕ) : ℤ) = 2 ^ m * (q : ℤ) + (n₀.val.val : ℤ) := by push_cast; ring
        rw [h1, w_plus_periodic (Finset.mem_Ico.mp hj).2]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : m ≤ j := le_trans (le_max_right L₀ m) (Finset.mem_Ico.mp hj).1
        have hjl : j - m < k := by have := (Finset.mem_Ico.mp hj).2; omega
        congr 2
        unfold w_plus
        have hj_eq : j = (j - m) + m := by omega
        conv_lhs => rw [hj_eq, Function.iterate_add_apply]
        exact w_plus_modEq hjl (by simpa using zmod_intCast_mod_eq (m := 2 ^ k) (T_plus^[m] ((liftUnit hm1 hm_le_r n₀ q).val.val : ℤ)))
    have hcore := sliding_split_core_bound hr2 χs hχs_prim φ hφ_norm h
    dsimp only at hcore
    have hh_l2 : Real.sqrt (((2 ^ k : ℝ))⁻¹ * ∑ y : ZMod (2 ^ k), ‖h y‖ ^ 2) = 1 := by
      simp only [hh_norm, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [inv_mul_cancel₀ (by positivity), Real.sqrt_one]
    rw [hh_l2, mul_one] at hcore
    have hγ_norm : ‖γr‖ = ∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)| := by
      dsimp only [γr]
      rw [norm_prod]
      exact Finset.prod_congr rfl fun j _ => hcos_norm (c j)
    have hbound1 : ‖charHat (factorizedPhase L₀ L c) χ‖ ≤
        (∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)|) *
          Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) := by
      rw [hhat_factor, norm_mul, hγ_norm, hsplit_r, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      have hkr : r - (r + 1) / 2 = r / 2 := by omega
      exact hcore.trans_eq (by rw [hkr])
    refine ⟨hbound1, ?_⟩
    have hprod_le1 : ∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)| ≤ 1 := by
      have hgen : ∀ s : Finset ℕ, ∏ j ∈ s, |Real.cos (c j / 2)| ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          calc |Real.cos (c a / 2)| * ∏ j ∈ s, |Real.cos (c j / 2)|
              ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) ih
                (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
      exact hgen (Finset.Ico r L)
    have h1 : Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      have : 2 * ((r + 1) / 2) ≤ L + 1 := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (L₀ + 1) / 2 ≤ r / 2 := by omega
      have : (((L₀ + 1) / 2 : ℕ) : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc (∏ j ∈ Finset.Ico r L, |Real.cos (c j / 2)|) *
          Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2)
        ≤ 1 * Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hprod_le1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (((r + 1) / 2 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((r / 2 : ℕ) : ℝ) / 2) := by rw [one_mul]
      _ ≤ Real.sqrt ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((L₀ + 1) / 2 : ℕ) : ℝ) / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)

/-! ### Exact 5-Line Bitwise Hensel Polynomial Uniformity & 6-Line Valuation Tail (`Theorem 8`) -/

private lemma int_poly_taylor_order2 (P : Polynomial ℤ) (a h : ℤ) :
    ∃ R : ℤ, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * R := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Rp, hp⟩ := ihp
    obtain ⟨Rq, hq⟩ := ihq
    refine ⟨Rp + Rq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n c =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      -- monomial (n+1) c = X * monomial n c
      have hev : (Polynomial.monomial (n + 1) c).eval (a + h) = (a + h) * (Polynomial.monomial n c).eval (a + h) := by
        simp [pow_succ']; ring
      have heva : (Polynomial.monomial (n + 1) c).eval a = a * (Polynomial.monomial n c).eval a := by
        simp [pow_succ']; ring
      have hderiv : (Polynomial.monomial (n + 1) c).derivative.eval a =
          (Polynomial.monomial n c).eval a + a * (Polynomial.monomial n c).derivative.eval a := by
        simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
        cases n with
        | zero => simp
        | succ k => push_cast; rw [pow_succ']; ring
      rw [hev, heva, hderiv, hR]
      refine ⟨(Polynomial.monomial n c).derivative.eval a + a * R + h * R, ?_⟩
      ring

private lemma int_poly_eval_modEq (P : Polynomial ℤ) {a b m : ℤ} (h : m ∣ a - b) :
    m ∣ P.eval a - P.eval b := by
  obtain ⟨k, hk⟩ := h
  have hab : a = b + m * k := by omega
  obtain ⟨R, hR⟩ := int_poly_taylor_order2 P b (m * k)
  rw [hab, hR]
  refine ⟨P.derivative.eval b * k + m * k ^ 2 * R, ?_⟩
  ring

private lemma poly_extract_two_pow (R : Polynomial ℤ) (hR : R ≠ 0) :
    ∃ (c : ℕ) (R' : Polynomial ℤ),
      R = Polynomial.C ((2 : ℤ) ^ c) * R' ∧ R'.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
  -- Strong induction on the sum of natAbs of coefficients
  have haux : ∀ (N : ℕ) (P : Polynomial ℤ), P ≠ 0 →
      (∑ i ∈ P.support, (P.coeff i).natAbs) ≤ N →
      ∃ (c : ℕ) (P' : Polynomial ℤ),
        P = Polynomial.C ((2 : ℤ) ^ c) * P' ∧ P'.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro P hPne hN
      by_cases hmod : P.map (Int.castRingHom (ZMod 2)) ≠ 0
      · exact ⟨0, P, by simp, hmod⟩
      · push Not at hmod
        -- Every coefficient of P is even!
        have heven : ∀ i : ℕ, (2 : ℤ) ∣ P.coeff i := by
          intro i
          have hci : (P.map (Int.castRingHom (ZMod 2))).coeff i = 0 := by rw [hmod]; simp
          rw [Polynomial.coeff_map, eq_intCast] at hci
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hci
        -- Define Q with Q.coeff i = P.coeff i / 2
        let Q : Polynomial ℤ := ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i / 2)
        have hPQ : P = Polynomial.C (2 : ℤ) * Q := by
          ext i
          rw [Polynomial.coeff_C_mul]
          dsimp only [Q]
          change P.coeff i = 2 * (Polynomial.lcoeff ℤ i) (∑ j ∈ P.support, Polynomial.monomial j (P.coeff j / 2))
          rw [map_sum]
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
          rw [Finset.sum_ite_eq']
          by_cases hi : i ∈ P.support
          · simp only [hi, ↓reduceIte]
            obtain ⟨k, hk⟩ := heven i
            omega
          · simp only [hi, ↓reduceIte, mul_zero]
            exact Polynomial.notMem_support_iff.mp hi
        have hQne : Q ≠ 0 := by intro h0; apply hPne; rw [hPQ, h0, mul_zero]
        have hQsum_lt : (∑ i ∈ Q.support, (Q.coeff i).natAbs) < ∑ i ∈ P.support, (P.coeff i).natAbs := by
          have hsupp : Q.support = P.support := by
            ext i
            simp only [Polynomial.mem_support_iff]
            have hci : P.coeff i = 2 * Q.coeff i := by
              have := congr_arg (fun p => p.coeff i) hPQ
              simpa [Polynomial.coeff_C_mul] using this
            omega
          rw [hsupp]
          have hne_supp : P.support.Nonempty := Polynomial.support_nonempty.mpr hPne
          refine Finset.sum_lt_sum (fun i _ => ?_) ?_
          · have hci : P.coeff i = 2 * Q.coeff i := by
              have := congr_arg (fun p => p.coeff i) hPQ
              simpa [Polynomial.coeff_C_mul] using this
            omega
          · obtain ⟨i₀, hi₀⟩ := hne_supp
            have hci : P.coeff i₀ = 2 * Q.coeff i₀ := by
              have := congr_arg (fun p => p.coeff i₀) hPQ
              simpa [Polynomial.coeff_C_mul] using this
            have hne0 : P.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
            exact ⟨i₀, hi₀, by omega⟩
        obtain ⟨c, P', hQP', hP'mod⟩ := ih (∑ i ∈ Q.support, (Q.coeff i).natAbs) (by omega) Q hQne le_rfl
        refine ⟨c + 1, P', ?_, hP'mod⟩
        rw [hPQ, hQP', ← mul_assoc, ← map_mul, pow_succ']
  exact haux _ R hR le_rfl

private lemma poly_two_X_branch (Q : Polynomial ℤ)
    (hQ : Q.map (Int.castRingHom (ZMod 2)) ≠ 0)
    (heval0 : (Q.map (Int.castRingHom (ZMod 2))).eval 0 = 0) :
    ∃ (r₀ c₀ : ℕ) (R₀ : Polynomial ℤ),
      1 ≤ c₀ ∧ c₀ ≤ r₀ ∧
      (Polynomial.X : Polynomial (ZMod 2)) ^ r₀ ∣ Q.map (Int.castRingHom (ZMod 2)) ∧
      Q.comp (Polynomial.C (2 : ℤ) * Polynomial.X) = Polynomial.C ((2 : ℤ) ^ c₀) * R₀ ∧
      R₀.map (Int.castRingHom (ZMod 2)) ≠ 0 ∧
      (R₀.map (Int.castRingHom (ZMod 2))).natDegree ≤ c₀ := by
  let Q2 : Polynomial (ZMod 2) := Q.map (Int.castRingHom (ZMod 2))
  have hsupp_ne : Q2.support.Nonempty := Polynomial.support_nonempty.mpr hQ
  let r₀ : ℕ := Q2.support.min' hsupp_ne
  have hr₀_mem : r₀ ∈ Q2.support := Finset.min'_mem _ _
  have hr₀_ne0 : Q2.coeff r₀ ≠ 0 := Polynomial.mem_support_iff.mp hr₀_mem
  have hr₀_min : ∀ j < r₀, Q2.coeff j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ Q2.support := Polynomial.mem_support_iff.mpr hne
    have := Finset.min'_le _ _ hmem
    omega
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    rw [hr0] at hr₀_ne0
    have hev0 : Q2.coeff 0 = 0 := by
      have h : Q2.eval 0 = Q2.coeff 0 := Polynomial.coeff_zero_eq_eval_zero Q2 |>.symm
      exact h.symm.trans heval0
    exact hr₀_ne0 hev0
  -- X^r₀ ∣ Q2 in (ZMod 2)[X]
  have hX_dvd : (Polynomial.X : Polynomial (ZMod 2)) ^ r₀ ∣ Q2 := by
    refine ⟨∑ i ∈ Q2.support, Polynomial.monomial (i - r₀) (Q2.coeff i), ?_⟩
    ext j
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hj : r₀ ≤ j
    · simp only [hj, ↓reduceIte]
      change Q2.coeff j = (Polynomial.lcoeff (ZMod 2) (j - r₀))
        (∑ i ∈ Q2.support, Polynomial.monomial (i - r₀) (Q2.coeff i))
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hmem : j ∈ Q2.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b hb hbj
          have hge : r₀ ≤ b := Finset.min'_le _ _ hb
          have hne : b - r₀ ≠ j - r₀ := by omega
          simp [hne]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem]
        symm; refine Finset.sum_eq_zero fun b hb => ?_
        have hge : r₀ ≤ b := Finset.min'_le _ _ hb
        have hne : b - r₀ ≠ j - r₀ := by
          intro heq
          have hbj : b = j := by omega
          exact hmem (hbj ▸ hb)
        simp [hne]
    · simp only [hj, ↓reduceIte]
      exact hr₀_min j (by omega)
  -- Coefficients of Q(2*X): coeff j = 2^j * Q.coeff j
  have hcomp_coeff_all : ∀ (P : Polynomial ℤ) (j : ℕ),
      (P.comp (Polynomial.C (2 : ℤ) * Polynomial.X)).coeff j = (2 : ℤ) ^ j * P.coeff j := by
    intro P j
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq => simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
    | monomial n c =>
      rw [Polynomial.monomial_comp]
      have h1 : Polynomial.C c * (Polynomial.C (2 : ℤ) * Polynomial.X) ^ n =
          Polynomial.monomial n ((2 : ℤ) ^ n * c) := by
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        congr 1; ring
      rw [h1, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      simp only [Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · ring
  have hcomp_coeff : ∀ j : ℕ,
      (Q.comp (Polynomial.C (2 : ℤ) * Polynomial.X)).coeff j = (2 : ℤ) ^ j * Q.coeff j :=
    hcomp_coeff_all Q
  have hQ_r₀_odd : ¬ ((2 : ℤ) ∣ Q.coeff r₀) := by
    intro hdvd
    apply hr₀_ne0
    dsimp only [Q2]; rw [Polynomial.coeff_map, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hcomp_ne : Q.comp (Polynomial.C (2 : ℤ) * Polynomial.X) ≠ 0 := by
    intro h0
    have := congr_arg (fun p => p.coeff r₀) h0
    rw [hcomp_coeff r₀, Polynomial.coeff_zero] at this
    have hQr0_ne : Q.coeff r₀ ≠ 0 := fun h => hQ_r₀_odd (by rw [h]; exact dvd_zero 2)
    have h2ne : (2 : ℤ) ^ r₀ ≠ 0 := by positivity
    exact mul_ne_zero h2ne hQr0_ne this
  obtain ⟨c₀, R₀, hcomp_eq, hR₀_ne⟩ := poly_extract_two_pow _ hcomp_ne
  have hc₀_pos : 1 ≤ c₀ := by
    by_contra h0
    have hc0 : c₀ = 0 := by omega
    rw [hc0, pow_zero, map_one, one_mul] at hcomp_eq
    apply hR₀_ne
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ← hcomp_eq, hcomp_coeff j]
    by_cases hj : j = 0
    · subst hj
      rw [pow_zero, one_mul]
      have hev0 : Q2.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero Q2).trans heval0
      simpa [Q2] using hev0
    · have h2dvd : (2 : ℤ) ∣ (2 : ℤ) ^ j * Q.coeff j :=
        dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) hj) _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2dvd
  have hc₀_le : c₀ ≤ r₀ := by
    have hcr := congr_arg (fun p => p.coeff r₀) hcomp_eq
    rw [hcomp_coeff r₀, Polynomial.coeff_C_mul] at hcr
    by_contra hgt
    have hpow : (2 : ℤ) ^ c₀ = (2 : ℤ) ^ r₀ * (2 : ℤ) ^ (c₀ - r₀) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, mul_assoc] at hcr
    have hcancel : Q.coeff r₀ = (2 : ℤ) ^ (c₀ - r₀) * R₀.coeff r₀ :=
      mul_left_cancel₀ (by positivity : (2 : ℤ) ^ r₀ ≠ 0) hcr
    have h2dvd : (2 : ℤ) ∣ Q.coeff r₀ := by
      rw [hcancel]; exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) _
    exact hQ_r₀_odd h2dvd
  have hdeg_le : (R₀.map (Int.castRingHom (ZMod 2))).natDegree ≤ c₀ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [Polynomial.coeff_map, eq_intCast]
    have hcj := congr_arg (fun p => p.coeff j) hcomp_eq
    rw [hcomp_coeff j, Polynomial.coeff_C_mul] at hcj
    have hpow : (2 : ℤ) ^ j = (2 : ℤ) ^ c₀ * (2 : ℤ) ^ (j - c₀) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, mul_assoc] at hcj
    have hcancel : (2 : ℤ) ^ (j - c₀) * Q.coeff j = R₀.coeff j :=
      mul_left_cancel₀ (by positivity : (2 : ℤ) ^ c₀ ≠ 0) hcj
    have h2dvd : (2 : ℤ) ∣ R₀.coeff j := by
      rw [← hcancel]; exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) _
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2dvd
  exact ⟨r₀, c₀, R₀, hc₀_pos, hc₀_le, hX_dvd, hcomp_eq, hR₀_ne, hdeg_le⟩

private lemma eval_map_zmod2 (Q : Polynomial ℤ) (x : ℤ) :
    (Q.map (Int.castRingHom (ZMod 2))).eval (Int.castRingHom (ZMod 2) x) =
      Int.castRingHom (ZMod 2) (Q.eval x) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom (ZMod 2)) x).symm

private lemma hensel_valuation_tail_aux :
    ∀ (m : ℕ), 1 ≤ m → ∀ (Q : Polynomial ℤ),
      Q.map (Int.castRingHom (ZMod 2)) ≠ 0 →
      let D := (Q.map (Int.castRingHom (ZMod 2))).natDegree
      (((Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q.eval (x : ℤ))).card : ℝ) /
        (2 ^ m : ℝ) ≤
        if D = 0 then 0 else (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
  intro m
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 Q hQne
    dsimp only
    let Q2 : Polynomial (ZMod 2) := Q.map (Int.castRingHom (ZMod 2))
    let D : ℕ := Q2.natDegree
    change (((Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q.eval (x : ℤ))).card : ℝ) /
        (2 ^ m : ℝ) ≤
        if D = 0 then 0 else (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ))
    by_cases hD0 : D = 0
    · simp only [hD0, ↓reduceIte]
      have hconst : Q2 = Polynomial.C (Q2.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hD0
      have hc0 : Q2.coeff 0 = 1 := by
        have hne0 : Q2.coeff 0 ≠ 0 := by intro h0; apply hQne; change Q2 = 0; rw [hconst, h0, map_zero]
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hne0
      have hzero : ((Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q.eval (x : ℤ))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hdvd
        have h2dvd : (2 : ℤ) ∣ Q.eval (x : ℤ) :=
          dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
        have hmod0 : Int.castRingHom (ZMod 2) (Q.eval (x : ℤ)) = 0 := by
          rw [eq_intCast]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2dvd
        have hmod1 : Int.castRingHom (ZMod 2) (Q.eval (x : ℤ)) = 1 := by
          have hev := eval_map_zmod2 Q (x : ℤ)
          rw [← hev]
          change Q2.eval _ = 1
          rw [hconst, hc0, Polynomial.eval_C]
        rw [hmod0] at hmod1
        exact zero_ne_one hmod1
      rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
    · simp only [hD0, ↓reduceIte]
      have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
      have hD_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      -- Split range (2^m) into even 2*y and odd 2*y + 1 (y < 2^(m-1))
      let S := (Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q.eval (x : ℤ))
      let S_ev := (Finset.range (2 ^ (m - 1))).filter (fun y : ℕ => (2 ^ m : ℤ) ∣ Q.eval ((2 * y : ℕ) : ℤ))
      let S_od := (Finset.range (2 ^ (m - 1))).filter (fun y : ℕ => (2 ^ m : ℤ) ∣ Q.eval ((2 * y + 1 : ℕ) : ℤ))
      have hcard_split : S.card = S_ev.card + S_od.card := by
        have hpart : S = S.filter (fun x => x % 2 = 0) ∪ S.filter (fun x => x % 2 = 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          have := Nat.mod_two_eq_zero_or_one x; tauto
        have hdisj : Disjoint (S.filter (fun x => x % 2 = 0)) (S.filter (fun x => x % 2 = 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm1]
        congr 1
        · refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hmod⟩
            rcases Finset.mem_filter.mp hxS with ⟨hxlt, hdvd⟩
            rw [Finset.mem_range] at hxlt
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have : 2 * (x / 2) = x := by omega
            rwa [this]
          · intro x₁ hx₁ x₂ hx₂ heq
            have m1 := (Finset.mem_filter.mp hx₁).2
            have m2 := (Finset.mem_filter.mp hx₂).2
            omega
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hylt, hdvd⟩
            rw [Finset.mem_range] at hylt
            refine ⟨2 * y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩, by omega⟩, by omega⟩
        · refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS, hmod⟩
            rcases Finset.mem_filter.mp hxS with ⟨hxlt, hdvd⟩
            rw [Finset.mem_range] at hxlt
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have : 2 * (x / 2) + 1 = x := by omega
            rwa [this]
          · intro x₁ hx₁ x₂ hx₂ heq
            have m1 := (Finset.mem_filter.mp hx₁).2
            have m2 := (Finset.mem_filter.mp hx₂).2
            omega
          · intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hylt, hdvd⟩
            rw [Finset.mem_range] at hylt
            refine ⟨2 * y + 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩, by omega⟩, by omega⟩
      -- Helper to bound a branch with polynomial P(2*Y) = 2^c * R
      have hbranch_bound : ∀ (P : Polynomial ℤ) (c : ℕ) (R : Polynomial ℤ),
          1 ≤ c → c ≤ D →
          P.comp (Polynomial.C (2 : ℤ) * Polynomial.X) = Polynomial.C ((2 : ℤ) ^ c) * R →
          R.map (Int.castRingHom (ZMod 2)) ≠ 0 →
          (R.map (Int.castRingHom (ZMod 2))).natDegree ≤ c →
          (((Finset.range (2 ^ (m - 1))).filter
            (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ))).card : ℝ) / (2 ^ m : ℝ) ≤
          if c = D then (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ))
          else (c : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
        intro P c R hc1 hcD hcomp hRne hDR
        have heval_eq : ∀ y : ℕ, P.eval ((2 * y : ℕ) : ℤ) = (2 : ℤ) ^ c * R.eval (y : ℤ) := by
          intro y
          have h1 := congr_arg (Polynomial.eval (y : ℤ)) hcomp
          simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X] at h1
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
        by_cases hmc : m ≤ c
        · -- Trivial bound: card ≤ 2^(m-1), so ratio ≤ 1/2
          have hle_half : (((Finset.range (2 ^ (m - 1))).filter
              (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ))).card : ℝ) / (2 ^ m : ℝ) ≤ 1 / 2 := by
            have hcard : ((Finset.range (2 ^ (m - 1))).filter
                (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ))).card ≤ 2 ^ (m - 1) :=
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
            have hpowm : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hm1]
            rw [hpowm, div_le_iff₀ (by positivity)]
            have hcr : (((Finset.range (2 ^ (m - 1))).filter
                (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ))).card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
              exact_mod_cast hcard
            linarith
          have h2pow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
            have hexp : (-1 : ℝ) ≤ -(m : ℝ) / (D : ℝ) := by
              rw [le_div_iff₀ hD_real]
              have : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast (hmc.trans hcD)
              linarith
            calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          split_ifs
          · have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
            calc _ ≤ 1 / 2 := hle_half
              _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := h2pow_ge
              _ ≤ (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := le_mul_of_one_le_left (by positivity) hD1
          · have hc1r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
            calc _ ≤ 1 / 2 := hle_half
              _ ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := h2pow_ge
              _ ≤ (c : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := le_mul_of_one_le_left (by positivity) hc1r
        · -- m > c: reduce to m' = m - c ≥ 1 via periodicity mod 2^(m - c)!
          have hmc_lt : c < m := by omega
          let m' := m - c
          have hm'1 : 1 ≤ m' := by omega
          have hm'_lt : m' < m := by omega
          have hdvd_iff : ∀ y : ℕ, (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ) ↔ (2 ^ m' : ℤ) ∣ R.eval (y : ℤ) := by
            intro y
            rw [heval_eq y]
            have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ c * (2 : ℤ) ^ m' := by
              rw [← pow_add, show c + m' = m by omega]
            rw [hpow]
            exact mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ c ≠ 0)
          -- Periodicity of 2^m' ∣ R(y) over range (2^(m-1)) = 2^(c-1) copies of range (2^m')!
          have hcard_per : ((Finset.range (2 ^ (m - 1))).filter
              (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card =
              2 ^ (c - 1) * ((Finset.range (2 ^ m')).filter
                (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card := by
            have hprod_eq : ((Finset.range (2 ^ (m - 1))).filter
                (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card =
                (Finset.range (2 ^ (c - 1)) ×ˢ (Finset.range (2 ^ m')).filter
                  (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card := by
              refine Finset.card_bij (fun y _ => (y / 2 ^ m', y % 2 ^ m')) ?_ ?_ ?_
              · intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hylt, hdvd⟩
                rw [Finset.mem_range] at hylt
                rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
                have hpow_m1 : 2 ^ (m - 1) = 2 ^ m' * 2 ^ (c - 1) := by
                  rw [← pow_add]; congr 1; omega
                refine ⟨Nat.div_lt_of_lt_mul (by rwa [← hpow_m1]), Nat.mod_lt _ (pow_pos (by omega) m'), ?_⟩
                have hdiff : (2 ^ m' : ℤ) ∣ ((y : ℤ) - ((y % 2 ^ m' : ℕ) : ℤ)) := by
                  refine ⟨(y / 2 ^ m' : ℕ), ?_⟩
                  have hnat : y = 2 ^ m' * (y / 2 ^ m') + y % 2 ^ m' := (Nat.div_add_mod y (2 ^ m')).symm
                  have hz : (y : ℤ) = (2 : ℤ) ^ m' * ((y / 2 ^ m' : ℕ) : ℤ) + ((y % 2 ^ m' : ℕ) : ℤ) := by
                    exact_mod_cast hnat
                  linarith
                have hpdiff := int_poly_eval_modEq R hdiff
                obtain ⟨k₁, hk₁⟩ := hdvd
                obtain ⟨k₂, hk₂⟩ := hpdiff
                exact ⟨k₁ - k₂, by linarith⟩
              · intro y₁ _ y₂ _ heq
                have h1 := (Prod.mk.inj heq).1
                have h2 := (Prod.mk.inj heq).2
                have e1 := Nat.div_add_mod y₁ (2 ^ m')
                have e2 := Nat.div_add_mod y₂ (2 ^ m')
                rw [← e1, ← e2, h1, h2]
              · intro ⟨q, r⟩ hqr
                rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hqr
                rcases hqr with ⟨hq, hr, hdvd⟩
                refine ⟨2 ^ m' * q + r, ?_, ?_⟩
                · rw [Finset.mem_filter, Finset.mem_range]
                  have hpow_m1 : 2 ^ (m - 1) = 2 ^ m' * 2 ^ (c - 1) := by
                    rw [← pow_add]; congr 1; omega
                  refine ⟨?_, ?_⟩
                  · calc 2 ^ m' * q + r < 2 ^ m' * q + 2 ^ m' := by omega
                      _ = 2 ^ m' * (q + 1) := by ring
                      _ ≤ 2 ^ m' * 2 ^ (c - 1) := Nat.mul_le_mul_left _ hq
                      _ = 2 ^ (m - 1) := hpow_m1.symm
                  · have hdiff : (2 ^ m' : ℤ) ∣ (((2 ^ m' * q + r : ℕ) : ℤ) - (r : ℤ)) :=
                      ⟨(q : ℤ), by push_cast; ring⟩
                    have hpdiff := int_poly_eval_modEq R hdiff
                    obtain ⟨k₁, hk₁⟩ := hdvd
                    obtain ⟨k₂, hk₂⟩ := hpdiff
                    exact ⟨k₁ + k₂, by linarith⟩
                · ext
                  · dsimp only; rw [Nat.mul_add_div (pow_pos (by omega) m'), Nat.div_eq_of_lt hr, add_zero]
                  · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            rw [hprod_eq, Finset.card_product, Finset.card_range]
          have hratio_eq : (((Finset.range (2 ^ (m - 1))).filter
              (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ))).card : ℝ) / (2 ^ m : ℝ) =
              (1 / 2 : ℝ) * ((((Finset.range (2 ^ m')).filter
                (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card : ℝ) / (2 ^ m' : ℝ)) := by
            have hfeq : (Finset.range (2 ^ (m - 1))).filter (fun y : ℕ => (2 ^ m : ℤ) ∣ P.eval ((2 * y : ℕ) : ℤ)) =
                (Finset.range (2 ^ (m - 1))).filter (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ)) := by
              ext y; simp only [Finset.mem_filter, hdvd_iff]
            rw [hfeq, hcard_per]
            push_cast
            have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (c - 1) * (2 : ℝ) ^ m' := by
              rw [mul_assoc, ← pow_add, ← pow_succ']
              congr 1; omega
            rw [hpow]; field_simp
          rw [hratio_eq]
          have hih := ih m' hm'_lt hm'1 R hRne
          dsimp only at hih
          let DR := (R.map (Int.castRingHom (ZMod 2))).natDegree
          change (((Finset.range (2 ^ m')).filter (fun x : ℕ => (2 ^ m' : ℤ) ∣ R.eval (x : ℤ))).card : ℝ) /
              (2 ^ m' : ℝ) ≤
              if DR = 0 then 0 else (DR : ℝ) * (2 : ℝ) ^ (-(m' : ℝ) / (DR : ℝ)) at hih
          by_cases hDR0 : DR = 0
          · simp only [hDR0, ↓reduceIte] at hih
            have h0 : (1 / 2 : ℝ) * ((((Finset.range (2 ^ m')).filter
                (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card : ℝ) / (2 ^ m' : ℝ)) ≤ 0 := by linarith
            split_ifs <;> linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ D) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ))),
              mul_nonneg (by positivity : (0 : ℝ) ≤ c) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)))]
          · simp only [hDR0, ↓reduceIte] at hih
            have hDR_pos : 1 ≤ DR := Nat.pos_of_ne_zero hDR0
            have hDR_le_D : (DR : ℝ) ≤ (D : ℝ) := by exact_mod_cast (hDR.trans hcD)
            have hDR_le_c : (DR : ℝ) ≤ (c : ℝ) := by exact_mod_cast hDR
            have hexp_le : -(m' : ℝ) / (DR : ℝ) ≤ -(m' : ℝ) / (D : ℝ) := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg m') (by exact_mod_cast hDR_pos) hDR_le_D
            have hpow_le : (2 : ℝ) ^ (-(m' : ℝ) / (DR : ℝ)) ≤ (2 : ℝ) ^ (-(m' : ℝ) / (D : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            have hsplit_pow : (2 : ℝ) ^ (-(m' : ℝ) / (D : ℝ)) =
                (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              have hm'r : (m' : ℝ) = (m : ℝ) - (c : ℝ) := by
                dsimp only [m']; exact Nat.cast_sub hmc_lt.le
              rw [hm'r]; ring
            have hstep : (1 / 2 : ℝ) * ((((Finset.range (2 ^ m')).filter
                (fun y : ℕ => (2 ^ m' : ℤ) ∣ R.eval (y : ℤ))).card : ℝ) / (2 ^ m' : ℝ)) ≤
                ((c : ℝ) / 2) * (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
              calc _ ≤ (1 / 2 : ℝ) * ((DR : ℝ) * (2 : ℝ) ^ (-(m' : ℝ) / (DR : ℝ))) :=
                    mul_le_mul_of_nonneg_left hih (by norm_num)
                _ ≤ (1 / 2 : ℝ) * ((c : ℝ) * (2 : ℝ) ^ (-(m' : ℝ) / (D : ℝ))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul hDR_le_c hpow_le (by positivity) (by positivity)) (by norm_num)
                _ = ((c : ℝ) / 2) * (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by
                    rw [hsplit_pow]; ring
            split_ifs with hcD_eq
            · rw [hcD_eq] at hstep
              have h1 : ((D : ℝ) / (D : ℝ)) = 1 := div_self (by positivity)
              rw [h1, Real.rpow_one] at hstep
              linarith
            · have hcD_lt : (c : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hD_real).mpr (by exact_mod_cast hcD)
              have h2le : (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) ≤ 2 := by
                calc (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hcD_lt
                  _ = 2 := Real.rpow_one 2
              have hhalf : ((c : ℝ) / 2) * (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) ≤ (c : ℝ) := by nlinarith
              calc _ ≤ ((c : ℝ) / 2) * (2 : ℝ) ^ ((c : ℝ) / (D : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := hstep
                _ ≤ (c : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) :=
                    mul_le_mul_of_nonneg_right hhalf (by positivity)
      -- Now analyze which of 0, 1 are roots of Q2!
      have htotal_split : (S.card : ℝ) / (2 ^ m : ℝ) =
          (S_ev.card : ℝ) / (2 ^ m : ℝ) + (S_od.card : ℝ) / (2 ^ m : ℝ) := by
        rw [hcard_split, Nat.cast_add, add_div]
      rw [htotal_split]
      -- Auxiliary: if Q2.eval 0 ≠ 0 then S_ev = ∅
      have hno_ev : Q2.eval 0 ≠ 0 → (S_ev.card : ℝ) / (2 ^ m : ℝ) = 0 := by
        intro hne
        have hempty : S_ev = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ hdvd
          have h2dvd : (2 : ℤ) ∣ Q.eval ((2 * y : ℕ) : ℤ) :=
            dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
          have h0 : Int.castRingHom (ZMod 2) (Q.eval ((2 * y : ℕ) : ℤ)) = 0 := by
            rw [eq_intCast]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2dvd
          have hev := eval_map_zmod2 Q ((2 * y : ℕ) : ℤ)
          have h2y0 : Int.castRingHom (ZMod 2) ((2 * y : ℕ) : ℤ) = 0 := by
            have h2z : (2 : ZMod 2) = 0 := by decide
            simp [h2z]
          rw [h2y0, h0] at hev
          exact hne hev
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      have hno_od : Q2.eval 1 ≠ 0 → (S_od.card : ℝ) / (2 ^ m : ℝ) = 0 := by
        intro hne
        have hempty : S_od = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ hdvd
          have h2dvd : (2 : ℤ) ∣ Q.eval ((2 * y + 1 : ℕ) : ℤ) :=
            dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
          have h0 : Int.castRingHom (ZMod 2) (Q.eval ((2 * y + 1 : ℕ) : ℤ)) = 0 := by
            rw [eq_intCast]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2dvd
          have hev := eval_map_zmod2 Q ((2 * y + 1 : ℕ) : ℤ)
          have h2y1 : Int.castRingHom (ZMod 2) ((2 * y + 1 : ℕ) : ℤ) = 1 := by
            have h2z : (2 : ZMod 2) = 0 := by decide
            simp [h2z]
          rw [h2y1, h0] at hev
          exact hne hev
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      -- Shift Q1(X) = Q(X + 1) for the odd branch
      let Q1 : Polynomial ℤ := Q.comp (Polynomial.X + 1)
      have hQ1_map : Q1.map (Int.castRingHom (ZMod 2)) = Q2.comp (Polynomial.X + 1) := by
        dsimp only [Q1, Q2]
        rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
      have hQ1_ne : Q1.map (Int.castRingHom (ZMod 2)) ≠ 0 := by
        intro h0
        apply hQne
        have hcomp := congr_arg (fun p => p.comp (Polynomial.X + 1)) h0
        rw [hQ1_map, Polynomial.comp_assoc] at hcomp
        have h11 : (Polynomial.X + 1 : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
          simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
          have : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
            rw [← Polynomial.C_1, ← map_add]
            have h11z : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11z, map_zero]
          rw [this, add_zero]
        rw [h11, Polynomial.comp_X, Polynomial.zero_comp] at hcomp
        exact hcomp
      have hQ1_eval : ∀ y : ℕ, Q1.eval ((2 * y : ℕ) : ℤ) = Q.eval ((2 * y + 1 : ℕ) : ℤ) := by
        intro y; dsimp only [Q1]; simp
      have hS_od_eq : S_od = (Finset.range (2 ^ (m - 1))).filter
          (fun y : ℕ => (2 ^ m : ℤ) ∣ Q1.eval ((2 * y : ℕ) : ℤ)) := by
        ext y; simp only [S_od, Finset.mem_filter, hQ1_eval]
      by_cases h0 : Q2.eval 0 = 0 <;> by_cases h1 : Q2.eval 1 = 0
      · -- BOTH 0 and 1 are roots of Q2!
        obtain ⟨r₀, c₀, R₀, hc₀1, hc₀r₀, hXdvd, hcomp₀, hR₀ne, hDR₀⟩ := poly_two_X_branch Q hQne h0
        have hQ1_e0 : (Q1.map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
          rw [hQ1_map, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]
          exact h1
        obtain ⟨r₁, c₁, R₁, hc₁1, hc₁r₁, hX1dvd, hcomp₁, hR₁ne, hDR₁⟩ := poly_two_X_branch Q1 hQ1_ne hQ1_e0
        -- Show (X + 1)^r₁ ∣ Q2 in (ZMod 2)[X]
        have hXp1_dvd : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r₁ ∣ Q2 := by
          obtain ⟨T, hT⟩ := hX1dvd
          rw [hQ1_map] at hT
          have hT' := congr_arg (fun p => p.comp (Polynomial.X + 1)) hT
          rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hT'
          have h11 : (Polynomial.X + 1 : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
            simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
            have : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
              rw [← Polynomial.C_1, ← map_add]
              have h11z : (1 : ZMod 2) + 1 = 0 := by decide
              rw [h11z, map_zero]
            rw [this, add_zero]
          rw [h11, Polynomial.comp_X] at hT'
          exact ⟨T.comp (Polynomial.X + 1), hT'⟩
        -- Since X and X + 1 are coprime, X^r₀ * (X + 1)^r₁ ∣ Q2, so r₀ + r₁ ≤ D!
        have hcop : IsCoprime (Polynomial.X : Polynomial (ZMod 2)) (Polynomial.X + 1) :=
          ⟨1, 1, by
            simp only [one_mul]
            have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
              have : (2 : ZMod 2) = 0 := by decide
              rw [← Polynomial.C_ofNat, this, map_zero]
            have : (Polynomial.X : Polynomial (ZMod 2)) + (Polynomial.X + 1) = 1 := by
              rw [← add_assoc, ← two_mul, h2z, zero_mul, zero_add]
            exact this⟩
        have hmul_dvd : (Polynomial.X : Polynomial (ZMod 2)) ^ r₀ * (Polynomial.X + 1) ^ r₁ ∣ Q2 :=
          (hcop.pow (m := r₀) (n := r₁)).mul_dvd hXdvd hXp1_dvd
        have hr_sum_le : r₀ + r₁ ≤ D := by
          have hdeg_dvd := Polynomial.natDegree_le_of_dvd hmul_dvd hQne
          have hmonX : ((Polynomial.X : Polynomial (ZMod 2)) ^ r₀).Monic := Polynomial.monic_X_pow r₀
          have hmonXp1 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r₁).Monic :=
            (by rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C (1 : ZMod 2) :
              (Polynomial.X + 1 : Polynomial (ZMod 2)).Monic).pow r₁
          have hdeg_prod : ((Polynomial.X : Polynomial (ZMod 2)) ^ r₀ * (Polynomial.X + 1) ^ r₁).natDegree = r₀ + r₁ := by
            rw [hmonX.natDegree_mul hmonXp1, Polynomial.natDegree_X_pow,
              (by rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C (1 : ZMod 2) :
                (Polynomial.X + 1 : Polynomial (ZMod 2)).Monic).natDegree_pow,
              ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
          omega
        have hc₀D : c₀ ≤ D := by omega
        have hc₁D : c₁ ≤ D := by omega
        have hc₀_ne : c₀ ≠ D := by omega
        have hc₁_ne : c₁ ≠ D := by omega
        have hb0 := hbranch_bound Q c₀ R₀ hc₀1 hc₀D hcomp₀ hR₀ne hDR₀
        have hb1 := hbranch_bound Q1 c₁ R₁ hc₁1 hc₁D hcomp₁ hR₁ne hDR₁
        simp only [hc₀_ne, hc₁_ne, ↓reduceIte] at hb0 hb1
        rw [hS_od_eq]
        have hc_sum : (c₀ : ℝ) + (c₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show c₀ + c₁ ≤ D by omega)
        calc (S_ev.card : ℝ) / (2 ^ m : ℝ) + _
            ≤ (c₀ : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) + (c₁ : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) :=
              add_le_add hb0 hb1
          _ = ((c₀ : ℝ) + (c₁ : ℝ)) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) := by ring
          _ ≤ (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / (D : ℝ)) :=
              mul_le_mul_of_nonneg_right hc_sum (by positivity)
      · -- Only 0 is a root of Q2
        rw [hno_od h1, add_zero]
        obtain ⟨r₀, c₀, R₀, hc₀1, hc₀r₀, hXdvd, hcomp₀, hR₀ne, hDR₀⟩ := poly_two_X_branch Q hQne h0
        have hr₀_le : r₀ ≤ D := by
          have := Polynomial.natDegree_le_of_dvd hXdvd hQne
          rwa [Polynomial.natDegree_X_pow] at this
        have hc₀D : c₀ ≤ D := hc₀r₀.trans hr₀_le
        have hb0 := hbranch_bound Q c₀ R₀ hc₀1 hc₀D hcomp₀ hR₀ne hDR₀
        split_ifs at hb0 with heq
        · exact hb0
        · exact hb0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc₀D) (by positivity))
      · -- Only 1 is a root of Q2
        rw [hno_ev h0, zero_add, hS_od_eq]
        have hQ1_e0 : (Q1.map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
          rw [hQ1_map, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, zero_add]
          exact h1
        obtain ⟨r₁, c₁, R₁, hc₁1, hc₁r₁, hX1dvd, hcomp₁, hR₁ne, hDR₁⟩ := poly_two_X_branch Q1 hQ1_ne hQ1_e0
        have hXp1_dvd : (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r₁ ∣ Q2 := by
          obtain ⟨T, hT⟩ := hX1dvd
          rw [hQ1_map] at hT
          have hT' := congr_arg (fun p => p.comp (Polynomial.X + 1)) hT
          rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hT'
          have h11 : (Polynomial.X + 1 : Polynomial (ZMod 2)).comp (Polynomial.X + 1) = Polynomial.X := by
            simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc]
            have : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
              rw [← Polynomial.C_1, ← map_add]
              have h11z : (1 : ZMod 2) + 1 = 0 := by decide
              rw [h11z, map_zero]
            rw [this, add_zero]
          rw [h11, Polynomial.comp_X] at hT'
          exact ⟨T.comp (Polynomial.X + 1), hT'⟩
        have hr₁_le : r₁ ≤ D := by
          have hdeg := Polynomial.natDegree_le_of_dvd hXp1_dvd hQne
          have hmon : (Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := by
            rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C (1 : ZMod 2)
          rw [hmon.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one] at hdeg
          exact hdeg
        have hc₁D : c₁ ≤ D := hc₁r₁.trans hr₁_le
        have hb1 := hbranch_bound Q1 c₁ R₁ hc₁1 hc₁D hcomp₁ hR₁ne hDR₁
        split_ifs at hb1 with heq
        · exact hb1
        · exact hb1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc₁D) (by positivity))
      · -- Neither 0 nor 1 is a root of Q2
        rw [hno_ev h0, hno_od h1, add_zero]
        positivity

/-- **Pillar 2, Theorem 8 (`theorem_bitwise_hensel_exact_bernoulli_polynomial_tails`):**
1. **Exact Bitwise Hensel Uniformity (`Wave 284B Thm 2A`):** For EVERY integer polynomial
   `P : Polynomial ℤ`, every `v, L, x₀ : ℕ` with `2 * v + 1 < L`, `x₀ < 2 ^ (v + 1)`, and
   exact `2`-adic valuation `v₂(P'(x₀)) = v`, ALL `L - (2 * v + 1)` tail parity bits
   `(w_{2v+1}(P(x)), ..., w_{L-1}(P(x)))` are **exact uniform i.i.d. Bernoulli(1/2)**:
   every target bitstring `β : Fin (L - (2 * v + 1)) → Fin 2` is hit with exact multiplicity `2 ^ v`!
2. **6-Line Elementary Valuation Tail Bound (`Wave 284B Lemma 2.2`):** Writing
   `P' = 2^{c₂} * Q₀` with `Q₀` primitive mod `2` and `D = deg(Q₀ mod 2)`, for all `c₂ < V ≤ L`:
   `ℙ_{x < 2^L}(2^V ∣ P'(x)) ≤ if D = 0 then 0 else D * 2^(-(V - c₂) / D)`. -/
theorem theorem_bitwise_hensel_exact_bernoulli_polynomial_tails :
    (∀ (P : Polynomial ℤ) (v L x₀ : ℕ),
      2 * v + 1 < L → x₀ < 2 ^ (v + 1) →
      (2 ^ v : ℤ) ∣ P.derivative.eval (x₀ : ℤ) →
      ¬ ((2 ^ (v + 1) : ℤ) ∣ P.derivative.eval (x₀ : ℤ)) →
      ∀ (β : Fin (L - (2 * v + 1)) → Fin 2),
        ((Finset.range (2 ^ L)).filter (fun x : ℕ =>
          x % 2 ^ (v + 1) = x₀ ∧
          ∀ i : Fin (L - (2 * v + 1)), w_plus (2 * v + 1 + i.val) (P.eval (x : ℤ)) = (β i).val)).card =
          2 ^ v) ∧
    (∀ (P Q₀ : Polynomial ℤ) (c₂ V L : ℕ),
      P.derivative = Polynomial.C ((2 : ℤ) ^ c₂) * Q₀ →
      Q₀.map (Int.castRingHom (ZMod 2)) ≠ 0 →
      c₂ < V → V ≤ L →
      let D := (Q₀.map (Int.castRingHom (ZMod 2))).natDegree
      (((Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ V : ℤ) ∣ P.derivative.eval (x : ℤ))).card : ℝ) /
        (2 ^ L : ℝ) ≤
        if D = 0 then 0 else (D : ℝ) * (2 : ℝ) ^ (-((V - c₂ : ℕ) : ℝ) / (D : ℝ))) := by
  constructor
  · -- Part 1: 5-line Bitwise Hensel Chain-Rule!
    intro P v L x₀ hvL hx₀ hdvd hndvd β
    -- For any y ≡ x₀ (mod 2^(v+1)), v₂(P'(y)) = v as well!
    have hval_inv : ∀ y : ℕ, y % 2 ^ (v + 1) = x₀ →
        ∃ u : ℤ, Odd u ∧ P.derivative.eval (y : ℤ) = (2 : ℤ) ^ v * u := by
      intro y hy
      have hdiff : (2 ^ (v + 1) : ℤ) ∣ ((y : ℤ) - (x₀ : ℤ)) := by
        refine ⟨(y / 2 ^ (v + 1) : ℕ), ?_⟩
        have hnat : y = 2 ^ (v + 1) * (y / 2 ^ (v + 1)) + x₀ := by
          have := Nat.div_add_mod y (2 ^ (v + 1)); omega
        have hz : (y : ℤ) = (2 : ℤ) ^ (v + 1) * ((y / 2 ^ (v + 1) : ℕ) : ℤ) + (x₀ : ℤ) := by
          exact_mod_cast hnat
        linarith
      have hpdiff := int_poly_eval_modEq P.derivative hdiff
      obtain ⟨k₀, hk₀⟩ := hdvd
      obtain ⟨k₁, hk₁⟩ := hpdiff
      have heval : P.derivative.eval (y : ℤ) = (2 : ℤ) ^ v * (k₀ + 2 * k₁) := by
        rw [pow_succ] at hk₁; linarith
      refine ⟨k₀ + 2 * k₁, ?_, heval⟩
      rw [Int.odd_iff]
      by_contra hnotodd
      have h2k₀ : (2 : ℤ) ∣ k₀ := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨k₀', hk₀'⟩ := h2k₀
      apply hndvd
      refine ⟨k₀', ?_⟩
      rw [hk₀, hk₀', pow_succ]; ring
    -- Inductive step: for every t ≤ L - (2*v + 1), there is a UNIQUE y < 2^(v + 1 + t) matching x₀ and the first t bits!
    have huniq : ∀ (t : ℕ) (ht : t ≤ L - (2 * v + 1)),
        ((Finset.range (2 ^ (v + 1 + t))).filter (fun y : ℕ =>
          y % 2 ^ (v + 1) = x₀ ∧
          ∀ (j : ℕ) (hj : j < t),
            w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, by omega⟩).val)).card = 1 := by
      intro t
      induction t with
      | zero =>
        intro _
        have hset : (Finset.range (2 ^ (v + 1 + 0))).filter (fun y : ℕ =>
            y % 2 ^ (v + 1) = x₀ ∧
            ∀ (j : ℕ) (hj : j < 0), w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, by omega⟩).val) = {x₀} := by
          ext y
          simp only [add_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hlt, hmod, _⟩; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
          · rintro rfl; exact ⟨hx₀, Nat.mod_eq_of_lt hx₀, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
        rw [hset, Finset.card_singleton]
      | succ t ih =>
        intro ht_le
        have hih := ih (by omega)
        rw [Finset.card_eq_one] at hih
        obtain ⟨y₀, hy₀_eq⟩ := hih
        have hy₀_mem : y₀ ∈ (Finset.range (2 ^ (v + 1 + t))).filter (fun y : ℕ =>
            y % 2 ^ (v + 1) = x₀ ∧
            ∀ (j : ℕ) (hj : j < t),
              w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, by omega⟩).val) := by
          rw [hy₀_eq]; exact Finset.mem_singleton_self y₀
        rcases Finset.mem_filter.mp hy₀_mem with ⟨hy₀_lt, hy₀_mod, hy₀_bits⟩
        rw [Finset.mem_range] at hy₀_lt
        -- Flip lemma: for b ∈ {0, 1}, w_{2v+1+t}(P(y₀ + 2^(v+1+t) * b)) = (w_{2v+1+t}(P(y₀)) + b) % 2!
        let m := v + 1 + t
        have hflip : ∀ b : ℕ,
            w_plus (m + v) (P.eval ((y₀ + 2 ^ m * b : ℕ) : ℤ)) =
              (w_plus (m + v) (P.eval (y₀ : ℤ)) + b) % 2 := by
          intro b
          obtain ⟨u, hu_odd, hu_eq⟩ := hval_inv y₀ hy₀_mod
          obtain ⟨R, hR⟩ := int_poly_taylor_order2 P (y₀ : ℤ) ((2 : ℤ) ^ m * (b : ℤ))
          have hcast : ((y₀ + 2 ^ m * b : ℕ) : ℤ) = (y₀ : ℤ) + (2 : ℤ) ^ m * (b : ℤ) := by push_cast; ring
          rw [hcast, hR, hu_eq]
          have h2m_ge : m + v + 1 ≤ 2 * m := by dsimp only [m]; omega
          have hterm : P.eval (y₀ : ℤ) + (2 : ℤ) ^ v * u * ((2 : ℤ) ^ m * (b : ℤ)) +
              ((2 : ℤ) ^ m * (b : ℤ)) ^ 2 * R =
              (2 : ℤ) ^ (m + v) * (u * (b : ℤ) + (2 : ℤ) ^ (m - v) * (b : ℤ) ^ 2 * R) + P.eval (y₀ : ℤ) := by
            have he1 : (2 : ℤ) ^ v * (2 : ℤ) ^ m = (2 : ℤ) ^ (m + v) := by rw [← pow_add, add_comm]
            have he2 : (2 : ℤ) ^ (m + v) * (2 : ℤ) ^ (m - v) = ((2 : ℤ) ^ m) ^ 2 := by
              rw [← pow_add, ← pow_mul]
              congr 1; dsimp only [m]; omega
            linear_combination (u * (b : ℤ)) * he1 + ((b : ℤ) ^ 2 * R) * he2.symm
          unfold w_plus
          rw [hterm, (T_plus_iterate_linear (m + v) _ _).2]
          -- Reduce mod 2: 3^K * (u * b + 2^(m-v) * b^2 * R) ≡ b (mod 2) since 3^K and u are odd and m - v ≥ 1!
          have h3K_odd : (3 : ℤ) ^ K_plus (m + v) (P.eval (y₀ : ℤ)) % 2 = 1 :=
            Int.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
          have hu_mod : u % 2 = 1 := Int.odd_iff.mp hu_odd
          have h2mv_even : (2 : ℤ) ^ (m - v) % 2 = 0 := by
            have : (2 : ℤ) ∣ (2 : ℤ) ^ (m - v) := dvd_pow_self (2 : ℤ) (by dsimp only [m]; omega)
            exact Int.emod_eq_zero_of_dvd this
          have hmod_prod : ((3 : ℤ) ^ K_plus (m + v) (P.eval (y₀ : ℤ)) *
              (u * (b : ℤ) + (2 : ℤ) ^ (m - v) * (b : ℤ) ^ 2 * R)) % 2 = (b : ℤ) % 2 := by
            rw [Int.mul_emod, h3K_odd, one_mul, Int.emod_emod, Int.add_emod, Int.mul_emod u, hu_mod,
              one_mul, Int.emod_emod, Int.mul_emod ((2 : ℤ) ^ (m - v) * _), Int.mul_emod ((2 : ℤ) ^ (m - v)),
              h2mv_even, zero_mul, Int.zero_emod, zero_mul, Int.zero_emod, add_zero, Int.emod_emod]
          unfold isOddBit
          have hsum_mod : ((3 : ℤ) ^ K_plus (m + v) (P.eval (y₀ : ℤ)) *
              (u * (b : ℤ) + (2 : ℤ) ^ (m - v) * (b : ℤ) ^ 2 * R) +
              T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 =
              ((b : ℤ) + T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 := by
            rw [Int.add_emod, hmod_prod, ← Int.add_emod]
          rw [hsum_mod]
          have h1 : (T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0 ∨ (T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 1 :=
            Int.emod_two_eq_zero_or_one _
          have hb2 : (b : ℤ) % 2 = 0 ∨ (b : ℤ) % 2 = 1 := Int.emod_two_eq_zero_or_one _
          rcases h1 with h1 | h1 <;> rcases hb2 with hb2 | hb2
          · have hs : ((b : ℤ) + T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0 := by rw [Int.add_emod, hb2, h1]; norm_num
            simp only [hs, h1, ↓reduceIte, zero_add]; omega
          · have hs : ¬ (((b : ℤ) + T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0) := by rw [Int.add_emod, hb2, h1]; norm_num
            simp only [hs, h1, ↓reduceIte, zero_add]; omega
          · have hs : ¬ (((b : ℤ) + T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0) := by rw [Int.add_emod, hb2, h1]; norm_num
            have h1' : ¬ ((T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0) := by omega
            simp only [hs, h1', ↓reduceIte]; omega
          · have hs : ((b : ℤ) + T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0 := by rw [Int.add_emod, hb2, h1]; norm_num
            have h1' : ¬ ((T_plus^[m + v] (P.eval (y₀ : ℤ))) % 2 = 0) := by omega
            simp only [hs, h1', ↓reduceIte]; omega
        -- For any y = y₀ + 2^m * b, the earlier bits j < t are unchanged because 2^(2v+1+j) ∣ 2^(m+v) ∣ P(y) - P(y₀)!
        have hearlier : ∀ (b j : ℕ), j < t →
            w_plus (2 * v + 1 + j) (P.eval ((y₀ + 2 ^ m * b : ℕ) : ℤ)) =
              w_plus (2 * v + 1 + j) (P.eval (y₀ : ℤ)) := by
          intro b j hj
          apply w_plus_modEq (L := m + v) (by dsimp only [m]; omega)
          obtain ⟨u, _, hu_eq⟩ := hval_inv y₀ hy₀_mod
          obtain ⟨R, hR⟩ := int_poly_taylor_order2 P (y₀ : ℤ) ((2 : ℤ) ^ m * (b : ℤ))
          have hcast : ((y₀ + 2 ^ m * b : ℕ) : ℤ) = (y₀ : ℤ) + (2 : ℤ) ^ m * (b : ℤ) := by push_cast; ring
          rw [hcast, hR, hu_eq]
          have he1 : (2 : ℤ) ^ v * (2 : ℤ) ^ m = (2 : ℤ) ^ (m + v) := by rw [← pow_add, add_comm]
          have he2 : (2 : ℤ) ^ (m + v) * (2 : ℤ) ^ (m - v) = ((2 : ℤ) ^ m) ^ 2 := by
            rw [← pow_add, ← pow_mul]; congr 1; dsimp only [m]; omega
          have hterm : P.eval (y₀ : ℤ) + (2 : ℤ) ^ v * u * ((2 : ℤ) ^ m * (b : ℤ)) +
              ((2 : ℤ) ^ m * (b : ℤ)) ^ 2 * R =
              (2 : ℤ) ^ (m + v) * (u * (b : ℤ) + (2 : ℤ) ^ (m - v) * (b : ℤ) ^ 2 * R) + P.eval (y₀ : ℤ) := by
            linear_combination (u * (b : ℤ)) * he1 + ((b : ℤ) ^ 2 * R) * he2.symm
          rw [hterm, Int.mul_add_emod_self_left]
        -- Pick the unique bit b* ∈ {0, 1} solving (w_{m+v}(P(y₀)) + b*) % 2 = (β ⟨t, _⟩).val
        let target : ℕ := (β ⟨t, by omega⟩).val
        let w0 : ℕ := w_plus (m + v) (P.eval (y₀ : ℤ))
        have hw0_lt : w0 < 2 := isOddBit_lt_two _
        have htarget_lt : target < 2 := (β ⟨t, by omega⟩).isLt
        let bstar : ℕ := if w0 = target then 0 else 1
        let ystar : ℕ := y₀ + 2 ^ m * bstar
        have hset : (Finset.range (2 ^ (v + 1 + (t + 1)))).filter (fun y : ℕ =>
            y % 2 ^ (v + 1) = x₀ ∧
            ∀ (j : ℕ) (hj : j < t + 1),
              w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, by omega⟩).val) = {ystar} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hylt, hymod, hybits⟩
            have hy_lo_lt : y % 2 ^ m < 2 ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
            have hy_div_lt : y / 2 ^ m < 2 := by
              have hpow : 2 ^ (v + 1 + (t + 1)) = 2 ^ m * 2 := by
                dsimp only [m]; rw [show v + 1 + (t + 1) = (v + 1 + t) + 1 by omega, pow_succ]
              exact Nat.div_lt_of_lt_mul (by rwa [← hpow])
            have hy_lo_eq : y % 2 ^ m = y₀ := by
              have hmem : y % 2 ^ m ∈ (Finset.range (2 ^ m)).filter (fun z : ℕ =>
                  z % 2 ^ (v + 1) = x₀ ∧
                  ∀ (j : ℕ) (hj : j < t),
                    w_plus (2 * v + 1 + j) (P.eval (z : ℤ)) = (β ⟨j, by omega⟩).val) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lo_lt, ?_, ?_⟩
                · rw [Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by dsimp only [m]; omega)), hymod]
                · intro j hj
                  have hdiv_y : y = y % 2 ^ m + 2 ^ m * (y / 2 ^ m) := by
                    have := Nat.div_add_mod y (2 ^ m); omega
                  have hsame : w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) =
                      w_plus (2 * v + 1 + j) (P.eval ((y % 2 ^ m : ℕ) : ℤ)) := by
                    apply w_plus_modEq (L := m + v) (by dsimp only [m]; omega)
                    have hy_mod_v : (y % 2 ^ m) % 2 ^ (v + 1) = x₀ := by
                      rw [Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by dsimp only [m]; omega)), hymod]
                    obtain ⟨u, _, hu_eq⟩ := hval_inv (y % 2 ^ m) hy_mod_v
                    obtain ⟨R, hR⟩ := int_poly_taylor_order2 P ((y % 2 ^ m : ℕ) : ℤ) ((2 : ℤ) ^ m * ((y / 2 ^ m : ℕ) : ℤ))
                    have hcast : (y : ℤ) = ((y % 2 ^ m : ℕ) : ℤ) + (2 : ℤ) ^ m * ((y / 2 ^ m : ℕ) : ℤ) := by
                      exact_mod_cast hdiv_y
                    rw [hcast, hR, hu_eq]
                    have he1 : (2 : ℤ) ^ v * (2 : ℤ) ^ m = (2 : ℤ) ^ (m + v) := by rw [← pow_add, add_comm]
                    have he2 : (2 : ℤ) ^ (m + v) * (2 : ℤ) ^ (m - v) = ((2 : ℤ) ^ m) ^ 2 := by
                      rw [← pow_add, ← pow_mul]; congr 1; dsimp only [m]; omega
                    have hterm : P.eval ((y % 2 ^ m : ℕ) : ℤ) + (2 : ℤ) ^ v * u * ((2 : ℤ) ^ m * ((y / 2 ^ m : ℕ) : ℤ)) +
                        ((2 : ℤ) ^ m * ((y / 2 ^ m : ℕ) : ℤ)) ^ 2 * R =
                        (2 : ℤ) ^ (m + v) * (u * ((y / 2 ^ m : ℕ) : ℤ) + (2 : ℤ) ^ (m - v) * ((y / 2 ^ m : ℕ) : ℤ) ^ 2 * R) +
                        P.eval ((y % 2 ^ m : ℕ) : ℤ) := by
                      linear_combination (u * ((y / 2 ^ m : ℕ) : ℤ)) * he1 +
                        (((y / 2 ^ m : ℕ) : ℤ) ^ 2 * R) * he2.symm
                    rw [hterm, Int.mul_add_emod_self_left]
                  rw [← hsame]; exact hybits j (by omega)
              have hmem' : y % 2 ^ m ∈ ({y₀} : Finset ℕ) := by rwa [← hy₀_eq]
              exact Finset.mem_singleton.mp hmem'
            have hy_decomp : y = y₀ + 2 ^ m * (y / 2 ^ m) := by
              have := Nat.div_add_mod y (2 ^ m); omega
            have hbit_t := hybits t (Nat.lt_succ_self t)
            have hmv : 2 * v + 1 + t = m + v := by dsimp only [m]; omega
            rw [hy_decomp, hmv, hflip (y / 2 ^ m)] at hbit_t
            have hb_eq : y / 2 ^ m = bstar := by
              have hq_cases : y / 2 ^ m = 0 ∨ y / 2 ^ m = 1 :=
                Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hy_div_lt)
              have hbt : (w0 + y / 2 ^ m) % 2 = target := hbit_t
              dsimp only [bstar]
              rcases hq_cases with hq0 | hq1
              · rw [hq0, add_zero, Nat.mod_eq_of_lt hw0_lt] at hbt
                rw [hq0]; simp [hbt]
              · rw [hq1] at hbt ⊢
                have hne : w0 ≠ target := by omega
                simp [hne]
            rw [hy_decomp, hb_eq]
          · rintro rfl
            have hpow : 2 ^ (v + 1 + (t + 1)) = 2 ^ m * 2 := by
              dsimp only [m]; rw [show v + 1 + (t + 1) = (v + 1 + t) + 1 by omega, pow_succ]
            have hb_le : bstar ≤ 1 := by dsimp only [bstar]; split_ifs <;> omega
            have hystar_lt : ystar < 2 ^ (v + 1 + (t + 1)) := by
              dsimp only [ystar]
              have hy0m : y₀ < 2 ^ m := hy₀_lt
              calc y₀ + 2 ^ m * bstar < 2 ^ m + 2 ^ m * bstar := by omega
                _ = 2 ^ m * (bstar + 1) := by ring
                _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_left _ (by omega)
                _ = 2 ^ (v + 1 + (t + 1)) := hpow.symm
            refine ⟨hystar_lt, ?_, ?_⟩
            · dsimp only [ystar]
              have hdvd_m : 2 ^ (v + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by dsimp only [m]; omega)
              obtain ⟨c, hc⟩ := hdvd_m
              rw [hc, mul_assoc, Nat.add_mul_mod_self_left, hy₀_mod]
            · intro j hj
              by_cases hjt : j < t
              · rw [hearlier bstar j hjt]; exact hy₀_bits j hjt
              · have hjeq : j = t := by omega
                have hfin : (⟨j, by omega⟩ : Fin (L - (2 * v + 1))) = ⟨t, Nat.lt_of_succ_le ht_le⟩ :=
                  Fin.ext hjeq
                have hmv : 2 * v + 1 + j = m + v := by dsimp only [m]; omega
                rw [hfin, hmv, hflip bstar]
                change (w0 + bstar) % 2 = target
                dsimp only [bstar]
                split_ifs <;> omega
        rw [hset, Finset.card_singleton]
    -- Apply huniq at t = L - (2*v + 1), giving a unique y₀ < 2^(L - v), and lift 2^v times to range (2^L)!
    have ht_eq : v + 1 + (L - (2 * v + 1)) = L - v := by omega
    have hu := huniq (L - (2 * v + 1)) le_rfl
    rw [ht_eq, Finset.card_eq_one] at hu
    obtain ⟨y₀, hy₀_eq⟩ := hu
    have hy₀_mem : y₀ ∈ (Finset.range (2 ^ (L - v))).filter (fun y : ℕ =>
        y % 2 ^ (v + 1) = x₀ ∧
        ∀ (j : ℕ) (hj : j < L - (2 * v + 1)),
          w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, hj⟩).val) := by
      rw [hy₀_eq]; exact Finset.mem_singleton_self y₀
    rcases Finset.mem_filter.mp hy₀_mem with ⟨hy₀_lt, hy₀_mod, hy₀_bits⟩
    rw [Finset.mem_range] at hy₀_lt
    -- For any q < 2^v and y < 2^(L - v) with y ≡ x₀ (mod 2^(v+1)), P(y + 2^(L-v)*q) ≡ P(y) (mod 2^L)!
    have hlift_mod : ∀ (y q : ℕ), y % 2 ^ (v + 1) = x₀ →
        P.eval ((y + 2 ^ (L - v) * q : ℕ) : ℤ) % (2 ^ L : ℤ) = P.eval (y : ℤ) % (2 ^ L : ℤ) := by
      intro y q hymod
      obtain ⟨u, _, hu_eq⟩ := hval_inv y hymod
      obtain ⟨R, hR⟩ := int_poly_taylor_order2 P (y : ℤ) ((2 : ℤ) ^ (L - v) * (q : ℤ))
      have hcast : ((y + 2 ^ (L - v) * q : ℕ) : ℤ) = (y : ℤ) + (2 : ℤ) ^ (L - v) * (q : ℤ) := by push_cast; ring
      rw [hcast, hR, hu_eq]
      have he1 : (2 : ℤ) ^ v * (2 : ℤ) ^ (L - v) = (2 : ℤ) ^ L := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have he2 : (2 : ℤ) ^ L * (2 : ℤ) ^ (L - 2 * v) = ((2 : ℤ) ^ (L - v)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; omega
      have hterm : P.eval (y : ℤ) + (2 : ℤ) ^ v * u * ((2 : ℤ) ^ (L - v) * (q : ℤ)) +
          ((2 : ℤ) ^ (L - v) * (q : ℤ)) ^ 2 * R =
          (2 : ℤ) ^ L * (u * (q : ℤ) + (2 : ℤ) ^ (L - 2 * v) * (q : ℤ) ^ 2 * R) + P.eval (y : ℤ) := by
        linear_combination (u * (q : ℤ)) * he1 + ((q : ℤ) ^ 2 * R) * he2.symm
      rw [hterm, Int.mul_add_emod_self_left]
    -- Biject filtered range (2^L) with range (2^v) via q ↦ y₀ + 2^(L - v) * q!
    have hbij : ((Finset.range (2 ^ L)).filter (fun x : ℕ =>
          x % 2 ^ (v + 1) = x₀ ∧
          ∀ i : Fin (L - (2 * v + 1)), w_plus (2 * v + 1 + i.val) (P.eval (x : ℤ)) = (β i).val)).card =
        (Finset.range (2 ^ v)).card := by
      refine Finset.card_bij (fun x _ => x / 2 ^ (L - v)) ?_ ?_ ?_
      · intro x hx
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        rw [Finset.mem_range]
        have hpow : 2 ^ L = 2 ^ (L - v) * 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        exact Nat.div_lt_of_lt_mul (by rwa [← hpow])
      · intro x₁ hx₁ x₂ hx₂ heq
        -- Both x₁ % 2^(L - v) and x₂ % 2^(L - v) equal y₀!
        have hrem : ∀ x, x ∈ (Finset.range (2 ^ L)).filter (fun x : ℕ =>
            x % 2 ^ (v + 1) = x₀ ∧
            ∀ i : Fin (L - (2 * v + 1)), w_plus (2 * v + 1 + i.val) (P.eval (x : ℤ)) = (β i).val) →
            x % 2 ^ (L - v) = y₀ := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, hxmod, hxbits⟩
          have hrmod : (x % 2 ^ (L - v)) % 2 ^ (v + 1) = x₀ := by
            rw [Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega)), hxmod]
          have hmem : x % 2 ^ (L - v) ∈ (Finset.range (2 ^ (L - v))).filter (fun y : ℕ =>
              y % 2 ^ (v + 1) = x₀ ∧
              ∀ (j : ℕ) (hj : j < L - (2 * v + 1)),
                w_plus (2 * v + 1 + j) (P.eval (y : ℤ)) = (β ⟨j, hj⟩).val) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) _)), hrmod, ?_⟩
            intro j hj
            have hdecomp : x = x % 2 ^ (L - v) + 2 ^ (L - v) * (x / 2 ^ (L - v)) := by
              have := Nat.div_add_mod x (2 ^ (L - v)); omega
            have hsame : w_plus (2 * v + 1 + j) (P.eval (x : ℤ)) =
                w_plus (2 * v + 1 + j) (P.eval ((x % 2 ^ (L - v) : ℕ) : ℤ)) := by
              apply w_plus_modEq (L := L) (by omega)
              conv_lhs => rw [hdecomp]
              exact hlift_mod (x % 2 ^ (L - v)) (x / 2 ^ (L - v)) hrmod
            rw [← hsame]; exact hxbits ⟨j, hj⟩
          rw [hy₀_eq] at hmem
          exact Finset.mem_singleton.mp hmem
        have r1 := hrem x₁ hx₁
        have r2 := hrem x₂ hx₂
        have e1 := Nat.div_add_mod x₁ (2 ^ (L - v))
        have e2 := Nat.div_add_mod x₂ (2 ^ (L - v))
        rw [← e1, ← e2, heq, r1, r2]
      · intro q hq
        rw [Finset.mem_range] at hq
        refine ⟨y₀ + 2 ^ (L - v) * q, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          have hpow : 2 ^ L = 2 ^ (L - v) * 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          refine ⟨?_, ?_, ?_⟩
          · calc y₀ + 2 ^ (L - v) * q < 2 ^ (L - v) + 2 ^ (L - v) * q := by omega
              _ = 2 ^ (L - v) * (q + 1) := by ring
              _ ≤ 2 ^ (L - v) * 2 ^ v := Nat.mul_le_mul_left _ hq
              _ = 2 ^ L := hpow.symm
          · obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ L - v)
            rw [hc, mul_assoc, Nat.add_mul_mod_self_left, hy₀_mod]
          · intro i
            have hsame : w_plus (2 * v + 1 + i.val) (P.eval ((y₀ + 2 ^ (L - v) * q : ℕ) : ℤ)) =
                w_plus (2 * v + 1 + i.val) (P.eval (y₀ : ℤ)) :=
              w_plus_modEq (L := L) (by omega) (hlift_mod y₀ q hy₀_mod)
            rw [hsame]; exact hy₀_bits i.val i.isLt
        · rw [add_comm, Nat.mul_add_div (pow_pos (by omega) _), Nat.div_eq_of_lt hy₀_lt, add_zero]
    rw [hbij, Finset.card_range]
  · -- Part 2: 6-line Elementary Valuation Tail Bound!
    intro P Q₀ c₂ V L hP' hQ₀ne hc₂V hVL
    dsimp only
    let m := V - c₂
    have hm1 : 1 ≤ m := by omega
    have hmL : m ≤ L := by omega
    have hdvd_iff : ∀ x : ℕ, (2 ^ V : ℤ) ∣ P.derivative.eval (x : ℤ) ↔ (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ) := by
      intro x
      rw [hP', Polynomial.eval_mul, Polynomial.eval_C]
      have hpow : (2 : ℤ) ^ V = (2 : ℤ) ^ c₂ * (2 : ℤ) ^ m := by
        rw [← pow_add, show c₂ + m = V by omega]
      rw [hpow]
      exact mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ c₂ ≠ 0)
    -- Lift count from range (2^m) to range (2^L) by exact periodicity mod 2^m!
    have hcard_per : ((Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ V : ℤ) ∣ P.derivative.eval (x : ℤ))).card =
        2 ^ (L - m) * ((Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ))).card := by
      have hfeq : (Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ V : ℤ) ∣ P.derivative.eval (x : ℤ)) =
          (Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ)) := by
        ext x; simp only [Finset.mem_filter, hdvd_iff]
      rw [hfeq]
      have hprod : ((Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ))).card =
          (Finset.range (2 ^ (L - m)) ×ˢ
            (Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ))).card := by
        refine Finset.card_bij (fun x _ => (x / 2 ^ m, x % 2 ^ m)) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxlt, hdvd⟩
          rw [Finset.mem_range] at hxlt
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
          have hpow : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← pow_add, Nat.add_sub_cancel' hmL]
          refine ⟨Nat.div_lt_of_lt_mul (by rwa [← hpow]), Nat.mod_lt _ (pow_pos (by omega) m), ?_⟩
          have hdiff : (2 ^ m : ℤ) ∣ ((x : ℤ) - ((x % 2 ^ m : ℕ) : ℤ)) := by
            refine ⟨(x / 2 ^ m : ℕ), ?_⟩
            have hnat : x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := (Nat.div_add_mod x (2 ^ m)).symm
            have hz : (x : ℤ) = (2 : ℤ) ^ m * ((x / 2 ^ m : ℕ) : ℤ) + ((x % 2 ^ m : ℕ) : ℤ) := by
              exact_mod_cast hnat
            linarith
          obtain ⟨k₁, hk₁⟩ := hdvd
          obtain ⟨k₂, hk₂⟩ := int_poly_eval_modEq Q₀ hdiff
          exact ⟨k₁ - k₂, by linarith⟩
        · intro x₁ _ x₂ _ heq
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          have e1 := Nat.div_add_mod x₁ (2 ^ m)
          have e2 := Nat.div_add_mod x₂ (2 ^ m)
          rw [← e1, ← e2, h1, h2]
        · intro ⟨q, r⟩ hqr
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hqr
          rcases hqr with ⟨hq, hr, hdvd⟩
          refine ⟨2 ^ m * q + r, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            have hpow : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by rw [← pow_add, Nat.add_sub_cancel' hmL]
            refine ⟨?_, ?_⟩
            · calc 2 ^ m * q + r < 2 ^ m * q + 2 ^ m := by omega
                _ = 2 ^ m * (q + 1) := by ring
                _ ≤ 2 ^ m * 2 ^ (L - m) := Nat.mul_le_mul_left _ hq
                _ = 2 ^ L := hpow.symm
            · have hdiff : (2 ^ m : ℤ) ∣ (((2 ^ m * q + r : ℕ) : ℤ) - (r : ℤ)) :=
                ⟨(q : ℤ), by push_cast; ring⟩
              obtain ⟨k₁, hk₁⟩ := hdvd
              obtain ⟨k₂, hk₂⟩ := int_poly_eval_modEq Q₀ hdiff
              exact ⟨k₁ + k₂, by linarith⟩
          · ext
            · dsimp only; rw [Nat.mul_add_div (pow_pos (by omega) m), Nat.div_eq_of_lt hr, add_zero]
            · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hprod, Finset.card_product, Finset.card_range]
    have hratio : (((Finset.range (2 ^ L)).filter (fun x : ℕ => (2 ^ V : ℤ) ∣ P.derivative.eval (x : ℤ))).card : ℝ) /
          (2 ^ L : ℝ) =
        (((Finset.range (2 ^ m)).filter (fun x : ℕ => (2 ^ m : ℤ) ∣ Q₀.eval (x : ℤ))).card : ℝ) / (2 ^ m : ℝ) := by
      rw [hcard_per]
      push_cast
      have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - m) * (2 : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmL]
      rw [hpow]; field_simp
    rw [hratio]
    exact hensel_valuation_tail_aux m hm1 Q₀ hQ₀ne

end Pillar2SlidingSplitAndHensel

/-! ============================================================================================
## PILLAR 3 — COMPLETE `q = 3` UNIQUENESS FOR `L^p(ℤ_q)` INTEGRABILITY & 6-LINE `L^∞` SANDWICH
============================================================================================ -/

section Pillar3QAdicSyracuseLp

/-- Partial sum `S_{j+1}(a) = ∑_{i ≤ j} (a i + 1)` for a word `a : Fin n → ℕ`
(representing `a_i + 1 ≥ 1`). -/
def syrPartSum {n : ℕ} (a : Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ j.val), (a i + 1)

/-- Total sum `S_n(a) = ∑_i (a i + 1)`. -/
def syrTotalSum {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (a i + 1)

/-- The `q`-adic Syracuse cylinder map `β_n^{(q)}(a) = ∑_{j=0}^{n-1} q^j * 2^{-S_{j+1}(a)}`
in `ZMod (q ^ n)`. -/
noncomputable def syrBeta (q n : ℕ) (a : Fin n → ℕ) : ZMod (q ^ n) :=
  ∑ j : Fin n, (q : ZMod (q ^ n)) ^ j.val * ((2 : ZMod (q ^ n))⁻¹) ^ (syrPartSum a j)

/-- The `q`-adic Syracuse weight `2^{-S_n(a)}` of word `a : Fin n → ℕ`. -/
noncomputable def syrWordWeight {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, ((1 / 2 : ℝ) ^ (a i + 1))

/-- The finite-scale `q`-adic Syracuse density `ρ_n^{(q)}(z)` on `ZMod (q ^ n)`. -/
noncomputable def syrRho (q n : ℕ) (z : ZMod (q ^ n)) : ℝ :=
  (q : ℝ) ^ n * ∑' a : Fin n → ℕ, if syrBeta q n a = z then syrWordWeight a else 0

/-- The `p`-th power of the `L^p(ℤ_q)` norm of `ρ_n^{(q)}`:
`‖ρ_n^{(q)}‖_p^p = q^{-n} ∑_{z < q^n} (ρ_n^{(q)}(z))^p`. -/
noncomputable def syrLpPow (q n : ℕ) (p : ℝ) : ℝ :=
  ((q : ℝ) ^ n)⁻¹ * ∑ z ∈ Finset.range (q ^ n), (syrRho q n (z : ZMod (q ^ n))) ^ p

private lemma syrLpPow_eq_univ {q n : ℕ} [NeZero (q ^ n)] (p : ℝ) :
    syrLpPow q n p = ((q : ℝ) ^ n)⁻¹ * ∑ z : ZMod (q ^ n), (syrRho q n z) ^ p := by
  unfold syrLpPow
  congr 1
  refine Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod (q ^ n))) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ < q ^ n := Finset.mem_range.mp hr₁
    have h2 : r₂ < q ^ n := Finset.mem_range.mp hr₂
    have hv := congr_arg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

private lemma syrWordWeight_eq_pow {n : ℕ} (a : Fin n → ℕ) :
    syrWordWeight a = (1 / 2 : ℝ) ^ (syrTotalSum a) := by
  unfold syrWordWeight syrTotalSum
  rw [Finset.prod_pow_eq_pow_sum]

private lemma syrWordWeight_nonneg {n : ℕ} (a : Fin n → ℕ) : 0 ≤ syrWordWeight a := by
  rw [syrWordWeight_eq_pow]
  positivity

private def finSuccEquiv (n : ℕ) : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) where
  toFun a := (a 0, fun i => a i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv a := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by ext <;> rfl

private lemma summable_and_tsum_prod_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    Summable (fun a : Fin n → ℕ => ∏ i : Fin n, r ^ (a i + 1)) ∧
    ∑' a : Fin n → ℕ, (∏ i : Fin n, r ^ (a i + 1)) = (r / (1 - r)) ^ n := by
  have h1_sum : Summable (fun k : ℕ => r ^ (k + 1)) := by
    have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left r
    exact hg.congr fun k => (pow_succ' r k).symm
  have h1_tsum : ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
    have h := tsum_geometric_of_lt_one hr0 hr1
    calc ∑' k : ℕ, r ^ (k + 1)
        = ∑' k : ℕ, r * r ^ k := by congr 1; ext k; exact pow_succ' r k
      _ = r * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = r * (1 - r)⁻¹ := by rw [h]
      _ = r / (1 - r) := by rw [div_eq_mul_inv]
  induction n with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · simp
  | succ m ih =>
    have hprod_sum : Summable (fun p : ℕ × (Fin m → ℕ) =>
        r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1)) := by
      refine summable_of_sum_le (c := (∑' k : ℕ, r ^ (k + 1)) *
          (∑' b : Fin m → ℕ, ∏ i : Fin m, r ^ (b i + 1)))
        (fun p => mul_nonneg (pow_nonneg hr0 _) (Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)) ?_
      intro s
      have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ s, r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1)
          ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
              r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
              mul_nonneg (pow_nonneg hr0 _) (Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
        _ = (∑ k ∈ s.image Prod.fst, r ^ (k + 1)) *
            (∑ b ∈ s.image Prod.snd, ∏ i : Fin m, r ^ (b i + 1)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by
              dsimp only
              rw [Finset.mul_sum]
        _ ≤ (∑' k : ℕ, r ^ (k + 1)) * (∑' b : Fin m → ℕ, ∏ i : Fin m, r ^ (b i + 1)) :=
            mul_le_mul (h1_sum.sum_le_tsum _ fun _ _ => pow_nonneg hr0 _)
              (ih.1.sum_le_tsum _ fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
              (tsum_nonneg fun _ => pow_nonneg hr0 _)
    have hcomp : Summable (fun a : Fin (m + 1) → ℕ => ∏ i : Fin (m + 1), r ^ (a i + 1)) := by
      have h1 : Summable ((fun p : ℕ × (Fin m → ℕ) =>
          r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1)) ∘ finSuccEquiv m) :=
        (finSuccEquiv m).summable_iff.mpr hprod_sum
      exact h1.congr fun a => by
        simp only [Function.comp_apply, finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]
    refine ⟨hcomp, ?_⟩
    have htsum_eq : ∑' a : Fin (m + 1) → ℕ, ∏ i : Fin (m + 1), r ^ (a i + 1) =
        ∑' p : ℕ × (Fin m → ℕ), (r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1)) := by
      have h1 := Equiv.tsum_eq (finSuccEquiv m)
        (fun p : ℕ × (Fin m → ℕ) => r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1))
      rw [← h1]
      congr 1; ext a
      simp only [finSuccEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]
    rw [htsum_eq]
    have hmul_eq : (∑' k : ℕ, r ^ (k + 1)) * (∑' b : Fin m → ℕ, ∏ i : Fin m, r ^ (b i + 1)) =
        ∑' p : ℕ × (Fin m → ℕ), (r ^ (p.1 + 1) * ∏ i : Fin m, r ^ (p.2 i + 1)) :=
      h1_sum.tsum_mul_tsum ih.1 hprod_sum
    rw [← hmul_eq, h1_tsum, ih.2, pow_succ']

private lemma summable_syrWordWeight (n : ℕ) : Summable (syrWordWeight (n := n)) :=
  (summable_and_tsum_prod_geom (1 / 2 : ℝ) (by norm_num) (by norm_num) n).1

private lemma summable_syrRho_term (q n : ℕ) (z : ZMod (q ^ n)) :
    Summable (fun a : Fin n → ℕ => if syrBeta q n a = z then syrWordWeight a else 0) := by
  refine Summable.of_nonneg_of_le
    (fun a => by split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl])
    (fun a => by split_ifs <;> [exact le_rfl; exact syrWordWeight_nonneg a])
    (summable_syrWordWeight n)

private lemma syrRho_nonneg (q n : ℕ) (z : ZMod (q ^ n)) : 0 ≤ syrRho q n z := by
  unfold syrRho
  refine mul_nonneg (by positivity) ?_
  exact tsum_nonneg fun a => by split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl]

private lemma two_mul_inv_zmod {m : ℕ} (hm : Odd m) :
    (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
  exact ZMod.mul_inv_of_unit 2 hu

private lemma two_inv_mul_zmod {m : ℕ} (hm : Odd m) :
    (2 : ZMod m)⁻¹ * (2 : ZMod m) = 1 := by
  rw [mul_comm, two_mul_inv_zmod hm]

private lemma syrPartSum_cons_zero {n : ℕ} (k : ℕ) (a : Fin n → ℕ) :
    syrPartSum (Fin.cons k a) 0 = k + 1 := by
  unfold syrPartSum
  have hset : Finset.univ.filter (fun i : Fin (n + 1) => i.val ≤ (0 : Fin (n + 1)).val) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Finset.mem_singleton,
      Fin.ext_iff, Nat.le_zero]
  rw [hset, Finset.sum_singleton, Fin.cons_zero]

private lemma syrPartSum_cons_succ {n : ℕ} (k : ℕ) (a : Fin n → ℕ) (j : Fin n) :
    syrPartSum (Fin.cons k a) j.succ = (k + 1) + syrPartSum a j := by
  unfold syrPartSum
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.cons_zero, Fin.val_succ,
    Nat.add_le_add_iff_right, Fin.cons_succ]
  rw [Finset.sum_filter]

private lemma syrBeta_cons {q n : ℕ} (hq : Odd q) (k : ℕ) (a : Fin n → ℕ) :
    syrBeta q (n + 1) (Fin.cons k a) =
      ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ (k + 1) *
        (1 + (q : ZMod (q ^ (n + 1))) * (syrBeta q n a).val) := by
  have hqn : Odd (q ^ n) := hq.pow
  have hqn1 : Odd (q ^ (n + 1)) := hq.pow
  have hq0 : 0 < q := hq.pos
  have : NeZero (q ^ n) := ⟨Nat.ne_of_gt (pow_pos hq0 n)⟩
  have : NeZero (q ^ (n + 1)) := ⟨Nat.ne_of_gt (pow_pos hq0 (n + 1))⟩
  unfold syrBeta
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, syrPartSum_cons_zero, Fin.val_succ]
  have hsum : ∑ j : Fin n, (q : ZMod (q ^ (n + 1))) ^ (j.val + 1) *
      ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ syrPartSum (Fin.cons k a) j.succ =
      ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ (k + 1) *
        ((q : ZMod (q ^ (n + 1))) *
          ∑ j : Fin n, (q : ZMod (q ^ (n + 1))) ^ j.val *
            ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ syrPartSum a j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [syrPartSum_cons_succ, pow_add, pow_succ']
    ring
  rw [hsum]
  have hfact : ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ (k + 1) +
      ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ (k + 1) *
        ((q : ZMod (q ^ (n + 1))) *
          ∑ j : Fin n, (q : ZMod (q ^ (n + 1))) ^ j.val *
            ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ syrPartSum a j) =
      ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ (k + 1) *
        (1 + (q : ZMod (q ^ (n + 1))) *
          ∑ j : Fin n, (q : ZMod (q ^ (n + 1))) ^ j.val *
            ((2 : ZMod (q ^ (n + 1)))⁻¹) ^ syrPartSum a j) := by ring
  rw [hfact]
  congr 2
  have hdiv : q ^ n ∣ q ^ (n + 1) := ⟨q, pow_succ q n⟩
  have hqmul : ∀ u v : ZMod (q ^ (n + 1)),
      ZMod.castHom hdiv (ZMod (q ^ n)) u = ZMod.castHom hdiv (ZMod (q ^ n)) v →
      (q : ZMod (q ^ (n + 1))) * u = (q : ZMod (q ^ (n + 1))) * v := by
    intro u v huv
    have hsub : ZMod.castHom hdiv (ZMod (q ^ n)) (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    have hnat : q ^ n ∣ (u - v).val := by
      have h1 := (ZMod.natCast_eq_zero_iff (u - v).val (q ^ n)).mp
      rw [← ZMod.natCast_zmod_val (u - v)] at hsub
      simpa [map_natCast] using h1 (by simpa [map_natCast] using hsub)
    obtain ⟨t, ht⟩ := hnat
    have hmul0 : (q : ZMod (q ^ (n + 1))) * (u - v) = 0 := by
      rw [← ZMod.natCast_zmod_val (u - v), ht]
      push_cast
      rw [← mul_assoc, ← pow_succ']
      have hself : ((q ^ (n + 1) : ℕ) : ZMod (q ^ (n + 1))) = 0 := ZMod.natCast_self (q ^ (n + 1))
      have hself' : (q : ZMod (q ^ (n + 1))) ^ (n + 1) = 0 := by exact_mod_cast hself
      rw [hself', zero_mul]
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul0)
  apply hqmul
  rw [map_sum, map_natCast, ZMod.natCast_zmod_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_pow, map_natCast]
  congr 2
  have h2 : ZMod.castHom hdiv (ZMod (q ^ n)) (2 : ZMod (q ^ (n + 1))) *
      ZMod.castHom hdiv (ZMod (q ^ n)) ((2 : ZMod (q ^ (n + 1)))⁻¹) = 1 := by
    rw [← map_mul, two_mul_inv_zmod hqn1, map_one]
  have h2' : (2 : ZMod (q ^ n)) *
      ZMod.castHom hdiv (ZMod (q ^ n)) ((2 : ZMod (q ^ (n + 1)))⁻¹) = 1 := by
    simpa [map_ofNat] using h2
  calc ZMod.castHom hdiv (ZMod (q ^ n)) ((2 : ZMod (q ^ (n + 1)))⁻¹)
      = (2 : ZMod (q ^ n))⁻¹ * ((2 : ZMod (q ^ n)) *
          ZMod.castHom hdiv (ZMod (q ^ n)) ((2 : ZMod (q ^ (n + 1)))⁻¹)) := by
        rw [← mul_assoc, two_inv_mul_zmod hqn, one_mul]
    _ = (2 : ZMod (q ^ n))⁻¹ := by rw [h2', mul_one]

/-- Exact functional equation for `ρ_{n+1}^{(q)}`:
`ρ_{n+1}^{(q)}(z) = (1/2) * ρ_{n+1}^{(q)}(2z) + (q/2) * 1_{q ∣ (2z - 1)} * ρ_n^{(q)}((2z-1)/q)`. -/
private lemma syrRho_functional_eq {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (z : ZMod (q ^ (n + 1))) :
    syrRho q (n + 1) z =
      (1 / 2 : ℝ) * syrRho q (n + 1) (2 * z) +
      if (2 * z).val % q = 1 then
        ((q : ℝ) / 2) * syrRho q n (((2 * z).val / q : ℕ) : ZMod (q ^ n))
      else 0 := by
  have hq0 : 0 < q := by omega
  have hqn1 : Odd (q ^ (n + 1)) := hq.pow
  have hqn0 : 0 < q ^ n := pow_pos hq0 n
  have hqn1_pos : 0 < q ^ (n + 1) := pow_pos hq0 (n + 1)
  have : NeZero (q ^ (n + 1)) := ⟨Nat.ne_of_gt hqn1_pos⟩
  have : NeZero (q ^ n) := ⟨Nat.ne_of_gt hqn0⟩
  let g : (Fin (n + 1) → ℕ) → ℝ := fun a => if syrBeta q (n + 1) a = z then syrWordWeight a else 0
  have hg_sum : Summable g := summable_syrRho_term q (n + 1) z
  let gp : ℕ × (Fin n → ℕ) → ℝ := fun p => g (Fin.cons p.1 p.2)
  have hgp_sum : Summable gp := (finSuccEquiv n).symm.summable_iff.mpr hg_sum
  have hgp_fib : ∀ k : ℕ, Summable (fun b : Fin n → ℕ => gp (k, b)) := fun k =>
    hgp_sum.comp_injective (fun b₁ b₂ h => Prod.mk.inj h |>.2)
  have hsplit : ∑' a, g a =
      (∑' b : Fin n → ℕ, gp (0, b)) +
      (∑' p : ℕ × (Fin n → ℕ), gp (p.1 + 1, p.2)) := by
    have he1 : ∑' a, g a = ∑' p : ℕ × (Fin n → ℕ), gp p :=
      (Equiv.tsum_eq (finSuccEquiv n).symm g).symm
    rw [he1]
    have hgp_nn : ∀ p, 0 ≤ gp p := fun p => by
      dsimp only [gp, g]; split_ifs <;> [exact syrWordWeight_nonneg _; exact le_rfl]
    let gp0 : ℕ × (Fin n → ℕ) → ℝ := fun p => if p.1 = 0 then gp p else 0
    let gp1 : ℕ × (Fin n → ℕ) → ℝ := fun p => if p.1 ≠ 0 then gp p else 0
    have hgp0_sum : Summable gp0 := Summable.of_nonneg_of_le
      (fun p => by dsimp only [gp0]; split_ifs <;> [exact hgp_nn p; exact le_rfl])
      (fun p => by dsimp only [gp0]; split_ifs <;> [exact le_rfl; exact hgp_nn p]) hgp_sum
    have hgp1_sum : Summable gp1 := Summable.of_nonneg_of_le
      (fun p => by dsimp only [gp1]; split_ifs <;> [exact hgp_nn p; exact le_rfl])
      (fun p => by dsimp only [gp1]; split_ifs <;> [exact le_rfl; exact hgp_nn p]) hgp_sum
    have hsum_eq : ∑' p, gp p = (∑' p, gp0 p) + (∑' p, gp1 p) := by
      rw [← hgp0_sum.tsum_add hgp1_sum]
      congr 1; ext p; dsimp only [gp0, gp1]; by_cases h : p.1 = 0 <;> simp [h]
    rw [hsum_eq]
    congr 1
    · refine tsum_eq_tsum_of_ne_zero_bij (fun b => (0, b.1)) ?_ ?_ ?_
      · intro b₁ b₂ h; exact Subtype.ext (Prod.mk.inj h).2
      · intro p hp
        simp only [Function.mem_support, gp0] at hp
        have hp0 : p.1 = 0 := by by_contra h; simp [h] at hp
        refine ⟨⟨p.2, ?_⟩, ?_⟩
        · simp only [Function.mem_support]; intro h0; apply hp
          have heq : p = (0, p.2) := Prod.ext hp0 rfl
          rw [heq]; simp [h0]
        · exact Prod.ext hp0.symm rfl
      · intro b; simp [gp0]
    · refine tsum_eq_tsum_of_ne_zero_bij (fun p => (p.1.1 + 1, p.1.2)) ?_ ?_ ?_
      · intro p₁ p₂ h
        have h1 := Prod.mk.inj h
        exact Subtype.ext (Prod.ext (Nat.succ.inj h1.1) h1.2)
      · intro p hp
        simp only [Function.mem_support, gp1] at hp
        have hp1 : p.1 ≠ 0 := by by_contra h; simp [h] at hp
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1
        refine ⟨⟨(k, p.2), ?_⟩, ?_⟩
        · simp only [Function.mem_support]; intro h0; apply hp
          have heq : p = (k + 1, p.2) := Prod.ext hk rfl
          rw [heq]; simp [h0]
        · exact Prod.ext hk.symm rfl
      · intro p; simp [gp1]
  have htail : ∑' p : ℕ × (Fin n → ℕ), gp (p.1 + 1, p.2) =
      (1 / 2 : ℝ) * ∑' a : Fin (n + 1) → ℕ,
        if syrBeta q (n + 1) a = 2 * z then syrWordWeight a else 0 := by
    rw [← tsum_mul_left]
    have hterm : ∀ p : ℕ × (Fin n → ℕ),
        gp (p.1 + 1, p.2) =
          (1 / 2 : ℝ) * (if syrBeta q (n + 1) (Fin.cons p.1 p.2) = 2 * z
            then syrWordWeight (Fin.cons p.1 p.2) else 0) := by
      intro ⟨k, b⟩
      simp only [gp, g]
      have hβ : syrBeta q (n + 1) (Fin.cons (k + 1) b) = z ↔
          syrBeta q (n + 1) (Fin.cons k b) = 2 * z := by
        rw [syrBeta_cons hq (k + 1) b, syrBeta_cons hq k b,
          pow_succ' ((2 : ZMod (q ^ (n + 1)))⁻¹) (k + 1), mul_assoc]
        constructor
        · intro h
          rw [← h, ← mul_assoc, two_mul_inv_zmod hqn1, one_mul]
        · intro h
          rw [h, ← mul_assoc, two_inv_mul_zmod hqn1, one_mul]
      have hw : syrWordWeight (Fin.cons (k + 1) b) =
          (1 / 2 : ℝ) * syrWordWeight (Fin.cons k b) := by
        simp only [syrWordWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [pow_succ' (1 / 2 : ℝ) (k + 1), mul_assoc]
      by_cases hcond : syrBeta q (n + 1) (Fin.cons k b) = 2 * z
      · simp only [hβ.mpr hcond, hcond, ↓reduceIte, hw]
      · simp only [mt hβ.mp hcond, hcond, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    exact Equiv.tsum_eq (finSuccEquiv n).symm (fun a => (1 / 2 : ℝ) *
      if syrBeta q (n + 1) a = 2 * z then syrWordWeight a else 0)
  have hhead : ∑' b : Fin n → ℕ, gp (0, b) =
      if (2 * z).val % q = 1 then
        (1 / 2 : ℝ) * ∑' b : Fin n → ℕ,
          if syrBeta q n b = (((2 * z).val / q : ℕ) : ZMod (q ^ n))
          then syrWordWeight b else 0
      else 0 := by
    have hcond : ∀ b : Fin n → ℕ,
        syrBeta q (n + 1) (Fin.cons 0 b) = z ↔
          (2 * z).val % q = 1 ∧
          syrBeta q n b = (((2 * z).val / q : ℕ) : ZMod (q ^ n)) := by
      intro b
      rw [syrBeta_cons hq 0 b, zero_add, pow_one]
      have heq : (2 : ZMod (q ^ (n + 1)))⁻¹ *
          (1 + (q : ZMod (q ^ (n + 1))) * ((syrBeta q n b).val : ZMod (q ^ (n + 1)))) = z ↔
          1 + (q : ZMod (q ^ (n + 1))) * ((syrBeta q n b).val : ZMod (q ^ (n + 1))) = 2 * z := by
        constructor
        · intro h; rw [← h, ← mul_assoc, two_mul_inv_zmod hqn1, one_mul]
        · intro h; rw [h, ← mul_assoc, two_inv_mul_zmod hqn1, one_mul]
      rw [heq]
      have hlt : 1 + q * (syrBeta q n b).val < q ^ (n + 1) := by
        have hb : (syrBeta q n b).val < q ^ n := ZMod.val_lt _
        have hstep1 : 1 + q * (syrBeta q n b).val < q + q * (syrBeta q n b).val := by omega
        have hstep2 : q + q * (syrBeta q n b).val = q * ((syrBeta q n b).val + 1) := by ring
        have hstep3 : q * ((syrBeta q n b).val + 1) ≤ q * q ^ n := Nat.mul_le_mul_left q hb
        rw [pow_succ']
        omega
      have hval_lhs : (1 + (q : ZMod (q ^ (n + 1))) *
          ((syrBeta q n b).val : ZMod (q ^ (n + 1)))).val = 1 + q * (syrBeta q n b).val := by
        have : (1 + (q : ZMod (q ^ (n + 1))) * ((syrBeta q n b).val : ZMod (q ^ (n + 1)))) =
            ((1 + q * (syrBeta q n b).val : ℕ) : ZMod (q ^ (n + 1))) := by push_cast; ring
        rw [this, ZMod.val_natCast_of_lt hlt]
      constructor
      · intro h
        have hv : 1 + q * (syrBeta q n b).val = (2 * z).val := by rw [← hval_lhs, h]
        constructor
        · rw [← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · have hdiv_eq : (2 * z).val / q = (syrBeta q n b).val := by
            rw [← hv, Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt (by omega), zero_add]
          rw [hdiv_eq, ZMod.natCast_zmod_val]
      · rintro ⟨hmod, hbeta⟩
        have hlt_div : (2 * z).val / q < q ^ n := by
          have hzlt : (2 * z).val < q * q ^ n := by
            rw [← pow_succ']; exact ZMod.val_lt (2 * z)
          exact Nat.div_lt_of_lt_mul hzlt
        have hval_b : (syrBeta q n b).val = (2 * z).val / q := by
          rw [hbeta, ZMod.val_natCast_of_lt hlt_div]
        have hnat : 1 + q * (syrBeta q n b).val = (2 * z).val := by
          rw [hval_b]
          have := Nat.div_add_mod (2 * z).val q
          omega
        have : ((1 + q * (syrBeta q n b).val : ℕ) : ZMod (q ^ (n + 1))) = 2 * z := by
          rw [hnat, ZMod.natCast_zmod_val]
        simpa [Nat.cast_add, Nat.cast_mul] using this
    by_cases hmod : (2 * z).val % q = 1
    · simp only [hmod, ↓reduceIte, ← tsum_mul_left]
      congr 1
      ext b
      simp only [gp, g, hcond b, hmod, true_and]
      have hw : syrWordWeight (Fin.cons 0 b) = (1 / 2 : ℝ) * syrWordWeight b := by
        simp only [syrWordWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add, pow_one]
      split_ifs <;> [exact hw; ring]
    · simp only [hmod, ↓reduceIte]
      have hzero : ∀ b : Fin n → ℕ, gp (0, b) = 0 := by
        intro b; simp only [gp, g, hcond b, hmod, false_and, ↓reduceIte]
      simp [hzero]
  unfold syrRho
  change (q : ℝ) ^ (n + 1) * ∑' a, g a = _
  rw [hsplit, mul_add, htail, hhead, add_comm]
  congr 1
  · ring
  · split_ifs
    · rw [pow_succ']; ring
    · ring

private lemma rpow_add_ge_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  by_cases h0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  · have hab : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
    have haux : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ p ≤ x := by
      intro x hx0 hx1
      by_cases hx : x = 0
      · subst hx; simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · calc x ^ p ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx0 (Ne.symm hx)) hx1 hp
          _ = x := Real.rpow_one x
    have h1 : (a / (a + b)) ^ p ≤ a / (a + b) :=
      haux _ (div_nonneg ha hab.le) (div_le_one_of_le₀ (by linarith) hab.le)
    have h2 : (b / (a + b)) ^ p ≤ b / (a + b) :=
      haux _ (div_nonneg hb hab.le) (div_le_one_of_le₀ (by linarith) hab.le)
    have hsum : (a / (a + b)) ^ p + (b / (a + b)) ^ p ≤ 1 := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp
      linarith
    rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div] at hsum
    exact (div_le_one (Real.rpow_pos_of_pos hab p)).mp hsum

private lemma syrRho_support_subgroup {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    (z : ZMod (q ^ n)) (hz : ¬ ∃ k : ℕ, (2 : ZMod q) ^ k * (z.val : ZMod q) = 1) :
    syrRho q n z = 0 := by
  have hq0 : 0 < q := by omega
  have hqn : Odd (q ^ n) := hq.pow
  have : NeZero q := ⟨by omega⟩
  have : NeZero (q ^ n) := ⟨Nat.ne_of_gt (pow_pos hq0 n)⟩
  unfold syrRho
  have hzero : ∀ a : Fin n → ℕ, (if syrBeta q n a = z then syrWordWeight a else 0) = 0 := by
    intro a
    refine ite_eq_right_iff.mpr fun hba => False.elim (hz ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcons : a = Fin.cons (a 0) (fun i => a i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons, syrBeta_cons hq] at hba
    refine ⟨a 0 + 1, ?_⟩
    have hmul : (2 : ZMod (q ^ (m + 1))) ^ (a 0 + 1) * z =
        1 + (q : ZMod (q ^ (m + 1))) * (syrBeta q m (fun i => a i.succ)).val := by
      rw [← hba, ← mul_assoc, ← mul_pow, two_mul_inv_zmod hqn, one_pow, one_mul]
    have hdiv : q ∣ q ^ (m + 1) := dvd_pow_self q (Nat.succ_ne_zero m)
    have hmap := congr_arg (ZMod.castHom hdiv (ZMod q)) hmul
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at hmap
    rw [← ZMod.natCast_zmod_val z] at hmap
    simpa [map_natCast] using hmap
  simp [hzero]

private lemma syrLpPow_step_lower {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (_hn : 1 ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) * syrLpPow q n p ≤ syrLpPow q (n + 1) p := by
  have hq0 : 0 < q := by omega
  have hqn_pos : 0 < q ^ n := pow_pos hq0 n
  have hqn1_pos : 0 < q ^ (n + 1) := pow_pos hq0 (n + 1)
  have : NeZero q := ⟨by omega⟩
  have : NeZero (q ^ n) := ⟨Nat.ne_of_gt hqn_pos⟩
  have : NeZero (q ^ (n + 1)) := ⟨Nat.ne_of_gt hqn1_pos⟩
  have h2u_q : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq)
  let u2 : (ZMod q)ˣ := h2u_q.unit
  let d : ℕ := orderOf u2
  have hd_pos : 0 < d := orderOf_pos u2
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hu1 : u2 = 1 := orderOf_eq_one_iff.mp hd1
    have h21 : (2 : ZMod q) = 1 := congr_arg Units.val hu1
    have h10 : (1 : ZMod q) = 0 := by linear_combination h21
    have hq1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h10)
    have hq_le := Nat.le_of_dvd Nat.one_pos hq1
    omega
  let coset (j : ℕ) : Finset (ZMod (q ^ (n + 1))) :=
    Finset.univ.filter (fun z => (z.val : ZMod q) = ((u2⁻¹ ^ (j + 1) : (ZMod q)ˣ) : ZMod q))
  let A (j : ℕ) : ℝ :=
    ((q : ℝ) ^ (n + 1))⁻¹ * ∑ z ∈ coset j, (syrRho q (n + 1) z) ^ p
  have h2u_qn1 : IsUnit (2 : ZMod (q ^ (n + 1))) :=
    (ZMod.isUnit_iff_coprime 2 (q ^ (n + 1))).mpr (Nat.coprime_two_left.mpr hq.pow)
  have h2_mod_q : ∀ z : ZMod (q ^ (n + 1)),
      ((2 * z).val : ZMod q) = (2 : ZMod q) * (z.val : ZMod q) := by
    intro z
    have hdiv : q ∣ q ^ (n + 1) := dvd_pow_self q (Nat.succ_ne_zero n)
    have h1 := map_mul (ZMod.castHom hdiv (ZMod q)) (2 : ZMod (q ^ (n + 1))) z
    rw [← ZMod.natCast_zmod_val (2 * z), ← ZMod.natCast_zmod_val z] at h1
    simpa [map_natCast, map_ofNat] using h1
  have h2_bij : ∀ j : ℕ,
      ∑ z ∈ coset (j + 1), (syrRho q (n + 1) (2 * z)) ^ p =
      ∑ w ∈ coset j, (syrRho q (n + 1) w) ^ p := by
    intro j
    refine Finset.sum_bij (fun z _ => 2 * z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [h2_mod_q, hz]
      have : (2 : ZMod q) * ((u2⁻¹ ^ (j + 1 + 1) : (ZMod q)ˣ) : ZMod q) =
          (((u2 * u2⁻¹ ^ (j + 2)) : (ZMod q)ˣ) : ZMod q) := by simp [u2]
      rw [this, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
    · intro z₁ _ z₂ _ h
      exact h2u_qn1.mul_left_cancel h
    · intro w hw
      refine ⟨(2 : ZMod (q ^ (n + 1)))⁻¹ * w, ?_, ?_⟩
      · simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hm : (2 : ZMod q) * (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q) =
            (w.val : ZMod q) := by
          rw [← h2_mod_q, ← mul_assoc, two_mul_inv_zmod hq.pow, one_mul]
        have hm' : (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q) =
            ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) * (w.val : ZMod q) := by
          calc (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q)
              = ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) * ((2 : ZMod q) *
                  (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q)) := by
                rw [← mul_assoc]
                have : ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 : ZMod q) = 1 := by
                  have h1 := congr_arg Units.val (inv_mul_cancel u2)
                  simp [u2] at h1 ⊢
                rw [this, one_mul]
            _ = _ := by rw [hm]
        rw [hm', hw]
        simp [pow_succ']
      · rw [← mul_assoc, two_mul_inv_zmod hq.pow, one_mul]
  have hcoset_per : coset d = coset 0 := by
    ext z
    simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpow : u2⁻¹ ^ (d + 1) = u2⁻¹ ^ 1 := by
      rw [pow_add, inv_pow, pow_orderOf_eq_one, inv_one, one_mul]
    rw [hpow]
  have hA_step : ∀ j : ℕ, j + 1 < d → A (j + 1) = (2 : ℝ) ^ (-p) * A j := by
    intro j hj
    have hno1 : ∀ z ∈ coset (j + 1), (2 * z).val % q ≠ 1 := by
      intro z hz h1
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hmod1 : ((2 * z).val : ZMod q) = 1 := by
        rw [← Nat.div_add_mod (2 * z).val q, h1]
        push_cast; simp
      rw [h2_mod_q, hz] at hmod1
      have hu_eq : (u2⁻¹ ^ (j + 1) : (ZMod q)ˣ) = 1 := by
        apply Units.ext
        have : (2 : ZMod q) * ((u2⁻¹ ^ (j + 1 + 1) : (ZMod q)ˣ) : ZMod q) =
            ((u2⁻¹ ^ (j + 1) : (ZMod q)ˣ) : ZMod q) := by
          have : (2 : ZMod q) * ((u2⁻¹ ^ (j + 1 + 1) : (ZMod q)ˣ) : ZMod q) =
              (((u2 * u2⁻¹ ^ (j + 2)) : (ZMod q)ˣ) : ZMod q) := by simp [u2]
          rw [this, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
        rw [← this, hmod1]; rfl
      have hdvd : d ∣ (j + 1) := by
        dsimp only [d]; rw [← orderOf_inv u2]; exact orderOf_dvd_of_pow_eq_one hu_eq
      have hle := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    have hsum : ∑ z ∈ coset (j + 1), (syrRho q (n + 1) z) ^ p =
        (2 : ℝ) ^ (-p) * ∑ z ∈ coset (j + 1), (syrRho q (n + 1) (2 * z)) ^ p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [syrRho_functional_eq hq hq3 z, ite_eq_right_iff.mpr (fun h => False.elim (hno1 z hz h)),
        add_zero, Real.mul_rpow (by positivity) (syrRho_nonneg _ _ _)]
      congr 1
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    simp only [A, hsum, h2_bij j]
    ring
  have hA_pow : ∀ j : ℕ, j < d → A j = ((2 : ℝ) ^ (-p)) ^ j * A 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hA_step j hj, ih (by omega), pow_succ']
      ring
  have hdisj : Set.PairwiseDisjoint (Finset.range d : Set ℕ) coset := by
    intro i hi j hj hij
    change Disjoint (coset i) (coset j)
    rw [Finset.disjoint_left]
    intro z hzi hzj
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hzi hzj
    have heq : (u2⁻¹ ^ (i + 1) : (ZMod q)ˣ) = u2⁻¹ ^ (j + 1) := by
      apply Units.ext; rw [← hzi, hzj]
    have hlt_contra : ∀ a b : ℕ, a < b → b < d →
        (u2⁻¹ ^ (a + 1) : (ZMod q)ˣ) = u2⁻¹ ^ (b + 1) → False := by
      intro a b hab hbd hpow_eq
      have hpow1 : (u2⁻¹ : (ZMod q)ˣ) ^ (b - a) = 1 := by
        have h1 : u2⁻¹ ^ (a + 1) * u2⁻¹ ^ (b - a) = u2⁻¹ ^ (a + 1) * 1 := by
          rw [← pow_add, mul_one]
          have : a + 1 + (b - a) = b + 1 := by omega
          rw [this, ← hpow_eq]
        exact mul_left_cancel h1
      have hdvd : d ∣ (b - a) := by
        dsimp only [d]; rw [← orderOf_inv u2]; exact orderOf_dvd_of_pow_eq_one hpow1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hlt_contra i j hlt hj heq
    · exact hlt_contra j i hlt hi heq.symm
  have htotal : syrLpPow q (n + 1) p = ∑ j ∈ Finset.range d, A j := by
    rw [syrLpPow_eq_univ]
    simp only [A]
    rw [← Finset.mul_sum, ← Finset.sum_biUnion hdisj]
    congr 1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    have hsupp : syrRho q (n + 1) z = 0 := by
      refine syrRho_support_subgroup hq hq3 (Nat.succ_pos n) z ?_
      rintro ⟨k, hk⟩
      apply hz
      rw [Finset.mem_biUnion]
      let r := (k + d - 1) % d
      have hr : r < d := Nat.mod_lt _ hd_pos
      refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpow_r : (u2 ^ (r + 1) : (ZMod q)ˣ) = u2 ^ k := by
        have hmod : (r + 1) % d = k % d := by
          dsimp only [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : k + d - 1 + 1 = k + d := by omega
          rw [this, Nat.add_mod_right]
        rw [← pow_mod_orderOf, ← pow_mod_orderOf u2 k, hmod]
      have hk' : ((u2 ^ (r + 1) : (ZMod q)ˣ) : ZMod q) * (z.val : ZMod q) = 1 := by
        rw [hpow_r]; simpa [u2] using hk
      calc (z.val : ZMod q)
          = ((u2⁻¹ ^ (r + 1) : (ZMod q)ˣ) : ZMod q) *
              (((u2 ^ (r + 1) : (ZMod q)ˣ) : ZMod q) * (z.val : ZMod q)) := by
            rw [← mul_assoc]
            have : ((u2⁻¹ ^ (r + 1) : (ZMod q)ˣ) : ZMod q) *
                ((u2 ^ (r + 1) : (ZMod q)ˣ) : ZMod q) = 1 := by
              rw [← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
            rw [this, one_mul]
        _ = _ := by rw [hk', mul_one]
    rw [hsupp, Real.zero_rpow (by linarith)]
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h2np_lt1 : (2 : ℝ) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2p_gt1
  have hgeom_sum : syrLpPow q (n + 1) p =
      A 0 * ((1 - ((2 : ℝ) ^ (-p)) ^ d) / (1 - (2 : ℝ) ^ (-p))) := by
    rw [htotal]
    have hsum_eq : ∑ j ∈ Finset.range d, A j =
        (∑ j ∈ Finset.range d, ((2 : ℝ) ^ (-p)) ^ j) * A 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => hA_pow j (Finset.mem_range.mp hj)
    rw [hsum_eq, geom_sum_eq (ne_of_lt h2np_lt1)]
    have hne : 1 - (2 : ℝ) ^ (-p) ≠ 0 := by linarith
    have hne' : (2 : ℝ) ^ (-p) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hcoset0_mod : ∀ z ∈ coset 0, (2 * z).val % q = 1 := by
    intro z hz
    simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have h1 : ((2 * z).val : ZMod q) = 1 := by
      rw [h2_mod_q, hz]
      have hmul := congr_arg Units.val (mul_inv_cancel u2)
      simp [u2] at hmul ⊢
    have h1' : (((2 * z).val % q : ℕ) : ZMod q) = (1 : ZMod q) := by
      rw [ZMod.natCast_mod]; exact h1
    have hlt1 : (2 * z).val % q < q := Nat.mod_lt _ hq0
    have hv1 := congr_arg ZMod.val h1'
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_one'' (by omega)] at hv1
    exact hv1
  have hcoset0_bij : ∑ z ∈ coset 0, (syrRho q n (((2 * z).val / q : ℕ) : ZMod (q ^ n))) ^ p =
      ∑ y : ZMod (q ^ n), (syrRho q n y) ^ p := by
    refine Finset.sum_bij (fun z _ => (((2 * z).val / q : ℕ) : ZMod (q ^ n)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro z₁ hz₁ z₂ hz₂ heq
      have hm1 := hcoset0_mod z₁ hz₁
      have hm2 := hcoset0_mod z₂ hz₂
      have hlt1 : (2 * z₁).val / q < q ^ n :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact ZMod.val_lt _)
      have hlt2 : (2 * z₂).val / q < q ^ n :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact ZMod.val_lt _)
      have hd_eq : (2 * z₁).val / q = (2 * z₂).val / q := by
        have := congr_arg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
      have hv_eq : (2 * z₁).val = (2 * z₂).val := by
        have e1 := Nat.div_add_mod (2 * z₁).val q
        have e2 := Nat.div_add_mod (2 * z₂).val q
        rw [hd_eq, hm1] at e1
        rw [hm2] at e2
        omega
      have hz2 : 2 * z₁ = 2 * z₂ := by
        rw [← ZMod.natCast_zmod_val (2 * z₁), ← ZMod.natCast_zmod_val (2 * z₂), hv_eq]
      exact h2u_qn1.mul_left_cancel hz2
    · intro y _
      let w : ZMod (q ^ (n + 1)) := ((1 + q * y.val : ℕ) : ZMod (q ^ (n + 1)))
      have hlt_w : 1 + q * y.val < q ^ (n + 1) := by
        have hy : y.val < q ^ n := ZMod.val_lt y
        have hstep1 : 1 + q * y.val < q + q * y.val := by omega
        have hstep2 : q + q * y.val = q * (y.val + 1) := by ring
        have hstep3 : q * (y.val + 1) ≤ q * q ^ n := Nat.mul_le_mul_left q hy
        rw [pow_succ']
        omega
      have h2w : 2 * ((2 : ZMod (q ^ (n + 1)))⁻¹ * w) = w := by
        rw [← mul_assoc, two_mul_inv_zmod hq.pow, one_mul]
      refine ⟨(2 : ZMod (q ^ (n + 1)))⁻¹ * w, ?_, ?_⟩
      · simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hw1 : (w.val : ZMod q) = 1 := by
          simp only [w, ZMod.val_natCast_of_lt hlt_w]
          push_cast; simp
        have hm : (2 : ZMod q) * (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q) = 1 := by
          rw [← h2_mod_q, h2w, hw1]
        calc (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q)
            = ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) *
                ((2 : ZMod q) * (((2 : ZMod (q ^ (n + 1)))⁻¹ * w).val : ZMod q)) := by
              rw [← mul_assoc]
              have : ((u2⁻¹ : (ZMod q)ˣ) : ZMod q) * (2 : ZMod q) = 1 := by
                have hinv := congr_arg Units.val (inv_mul_cancel u2)
                simp [u2] at hinv ⊢
              rw [this, one_mul]
          _ = ((u2⁻¹ ^ 1 : (ZMod q)ˣ) : ZMod q) := by rw [hm, mul_one, pow_one]
      · rw [h2w]
        simp only [w, ZMod.val_natCast_of_lt hlt_w]
        rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt (by omega), zero_add,
          ZMod.natCast_zmod_val]
  have hA0_lb : (1 - ((2 : ℝ) ^ (-p)) ^ d) * A 0 ≥
      ((q : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow q n p := by
    have hterm_ge : ∀ z ∈ coset 0,
        (syrRho q (n + 1) z) ^ p ≥
          (2 : ℝ) ^ (-p) * (syrRho q (n + 1) (2 * z)) ^ p +
          ((q : ℝ) / 2) ^ p * (syrRho q n (((2 * z).val / q : ℕ) : ZMod (q ^ n))) ^ p := by
      intro z hz
      rw [syrRho_functional_eq hq hq3 z, ite_eq_left_iff.mpr (fun h => False.elim (h (hcoset0_mod z hz)))]
      have h1 := rpow_add_ge_add_rpow
        (a := (1 / 2 : ℝ) * syrRho q (n + 1) (2 * z))
        (b := ((q : ℝ) / 2) * syrRho q n (((2 * z).val / q : ℕ) : ZMod (q ^ n)))
        (mul_nonneg (by norm_num) (syrRho_nonneg q (n + 1) (2 * z)))
        (mul_nonneg (by positivity) (syrRho_nonneg q n (((2 * z).val / q : ℕ) : ZMod (q ^ n)))) hp
      rw [Real.mul_rpow (by positivity) (syrRho_nonneg _ _ _),
        Real.mul_rpow (by positivity) (syrRho_nonneg _ _ _)] at h1
      have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [hhalf] at h1
      exact h1
    have hsum_ge := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcoset0_bij] at hsum_ge
    have h2z_sum : ∑ z ∈ coset 0, (syrRho q (n + 1) (2 * z)) ^ p =
        ∑ w ∈ coset (d - 1), (syrRho q (n + 1) w) ^ p := by
      have hd1 : d - 1 + 1 = d := by omega
      rw [← hcoset_per, ← hd1]
      exact h2_bij (d - 1)
    rw [h2z_sum] at hsum_ge
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ ((q : ℝ) ^ (n + 1))⁻¹)
    rw [mul_add, ← mul_assoc, mul_comm (((q : ℝ) ^ (n + 1))⁻¹) ((2 : ℝ) ^ (-p)), mul_assoc] at hmul_ge
    have hAd : A (d - 1) = ((2 : ℝ) ^ (-p)) ^ (d - 1) * A 0 := hA_pow (d - 1) (by omega)
    have hpow_d : (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (-p)) ^ (d - 1) = ((2 : ℝ) ^ (-p)) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hterm2 : ((q : ℝ) ^ (n + 1))⁻¹ * (((q : ℝ) / 2) ^ p * ∑ y : ZMod (q ^ n), (syrRho q n y) ^ p) =
        ((q : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow q n p := by
      rw [syrLpPow_eq_univ]
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.rpow_sub (by positivity : (0 : ℝ) < q), Real.rpow_one, pow_succ']
      field_simp
    have hA0_eq : A 0 ≥ ((2 : ℝ) ^ (-p)) ^ d * A 0 + ((q : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow q n p := by
      calc A 0 = ((q : ℝ) ^ (n + 1))⁻¹ * ∑ z ∈ coset 0, (syrRho q (n + 1) z) ^ p := rfl
        _ ≥ (2 : ℝ) ^ (-p) * A (d - 1) +
            ((q : ℝ) ^ (n + 1))⁻¹ * (((q : ℝ) / 2) ^ p * ∑ y : ZMod (q ^ n), (syrRho q n y) ^ p) := hmul_ge
        _ = ((2 : ℝ) ^ (-p)) ^ d * A 0 + ((q : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow q n p := by
            rw [hAd, ← mul_assoc, hpow_d, hterm2]
    linarith
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  have hdiv := div_le_div_of_nonneg_right hA0_lb h1m_pos.le
  rw [show (1 - ((2 : ℝ) ^ (-p)) ^ d) * A 0 / (1 - (2 : ℝ) ^ (-p)) =
      A 0 * ((1 - ((2 : ℝ) ^ (-p)) ^ d) / (1 - (2 : ℝ) ^ (-p))) by ring] at hdiv
  rw [← hgeom_sum] at hdiv
  have hden : (2 : ℝ) ^ p * (1 - (2 : ℝ) ^ (-p)) = (2 : ℝ) ^ p - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) * syrLpPow q n p
      = ((q : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow q n p / (1 - (2 : ℝ) ^ (-p)) := by
        rw [← hden]
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
        have h1m_ne : 1 - (2 : ℝ) ^ (-p) ≠ 0 := ne_of_gt h1m_pos
        field_simp
    _ ≤ syrLpPow q (n + 1) p := hdiv

private lemma syrLpPow_lower_all {q n : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (hn : 1 ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (n - 1) * syrLpPow q 1 p ≤ syrLpPow q n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ m ih =>
    have hstep := syrLpPow_step_lower hq hq3 (Nat.succ_pos m) hp
    have hfac_nn : 0 ≤ (q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
      have h2p : (1 : ℝ) < (2 : ℝ) ^ p := by
        calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
      exact div_nonneg (by positivity) (by linarith)
    calc ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (m + 1) * syrLpPow q 1 p
        = ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) *
            (((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ m * syrLpPow q 1 p) := by
          rw [pow_succ', mul_assoc]
      _ ≤ ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) * syrLpPow q (m + 1) p :=
          mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m)) hfac_nn
      _ ≤ syrLpPow q (m + 2) p := hstep

private lemma syrLpPow_one_pos {q : ℕ} (hq3 : 3 ≤ q) {p : ℝ} (_hp : 1 ≤ p) :
    0 < syrLpPow q 1 p := by
  have hq0 : 0 < q := by omega
  have : NeZero (q ^ 1) := ⟨by simp; omega⟩
  rw [syrLpPow_eq_univ]
  refine mul_pos (by positivity) ?_
  have hmem : syrBeta q 1 (fun _ => 0) ∈ (Finset.univ : Finset (ZMod (q ^ 1))) := Finset.mem_univ _
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun z _ => Real.rpow_nonneg (syrRho_nonneg q 1 z) p) hmem)
  have hpos_rho : 0 < syrRho q 1 (syrBeta q 1 (fun _ => 0)) := by
    unfold syrRho
    refine mul_pos (by positivity) ?_
    have hle := Summable.le_tsum (summable_syrRho_term q 1 (syrBeta q 1 (fun _ => 0)))
      (fun _ => 0) (fun a _ => by split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl])
    simp only [↓reduceIte] at hle
    have hw : 0 < syrWordWeight (fun _ : Fin 1 => 0) := by
      rw [syrWordWeight_eq_pow]; positivity
    linarith
  exact Real.rpow_pos_of_pos hpos_rho p

private def syrWordNat {q : ℕ} (a : Fin q → ℕ) : ℕ :=
  ∑ j : Fin q, 3 ^ j.val * 2 ^ (syrTotalSum a - syrPartSum a j)

private lemma syrPartSum_le_total {q : ℕ} (a : Fin q → ℕ) (j : Fin q) :
    syrPartSum a j ≤ syrTotalSum a := by
  unfold syrPartSum syrTotalSum
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma syrPartSum_last {q : ℕ} (a : Fin (q + 1) → ℕ) :
    syrPartSum a (Fin.last q) = syrTotalSum a := by
  unfold syrPartSum syrTotalSum
  congr 1
  ext i
  simp [Nat.lt_succ_iff.mp i.isLt]

private lemma syrWordNat_snoc {q : ℕ} (a : Fin (q + 1) → ℕ) :
    syrWordNat a = 3 ^ q + 2 ^ (a (Fin.last q) + 1) * syrWordNat (fun i : Fin q => a i.castSucc) := by
  unfold syrWordNat
  rw [Fin.sum_univ_castSucc, syrPartSum_last, Nat.sub_self, pow_zero, mul_one,
    Fin.val_last, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have htot : syrTotalSum a = syrTotalSum (fun i : Fin q => a i.castSucc) + (a (Fin.last q) + 1) := by
    unfold syrTotalSum
    rw [Fin.sum_univ_castSucc]
  have hps : syrPartSum a j.castSucc = syrPartSum (fun i : Fin q => a i.castSucc) j := by
    unfold syrPartSum
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, Fin.is_lt, not_le_of_gt, ↓reduceIte, add_zero]
    rw [Finset.sum_filter]
  have hle := syrPartSum_le_total (fun i : Fin q => a i.castSucc) j
  have hexp : syrTotalSum a - syrPartSum a j.castSucc =
      (a (Fin.last q) + 1) + (syrTotalSum (fun i : Fin q => a i.castSucc) -
        syrPartSum (fun i : Fin q => a i.castSucc) j) := by
    rw [htot, hps]; omega
  rw [hexp, pow_add, Fin.val_castSucc]
  ring

private lemma syrWordNat_odd {q : ℕ} (hq : 1 ≤ q) (a : Fin q → ℕ) : Odd (syrWordNat a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [syrWordNat_snoc]
  have h3 : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
  have h2 : Even (2 ^ (a (Fin.last m) + 1) * syrWordNat (fun i : Fin m => a i.castSucc)) := by
    rw [pow_succ', mul_assoc]
    exact even_two_mul _
  exact h3.add_even h2

private lemma two_pow_mul_odd_inj {k₁ k₂ u₁ u₂ : ℕ} (h1 : Odd u₁) (h2 : Odd u₂)
    (heq : 2 ^ k₁ * u₁ = 2 ^ k₂ * u₂) : k₁ = k₂ ∧ u₁ = u₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ u₁ u₂
    · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
    · have hsub : k₂ = k₁ + (k₂ - k₁) := by omega
      rw [hsub, pow_add, mul_assoc] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) k₁) heq
      have heven : Even (2 ^ (k₂ - k₁) * u₂) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ - k₁ ≠ 0)
        rw [hd, pow_succ', mul_assoc]
        exact even_two_mul _
      rw [← hcancel] at heven
      exact (Nat.not_even_iff_odd.mpr h1) heven
  subst hk
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < 2) k₁) heq⟩

private lemma syrWordNat_inj_of_same_sum {q : ℕ} {a b : Fin q → ℕ}
    (hs : syrTotalSum a = syrTotalSum b) (hN : syrWordNat a = syrWordNat b) : a = b := by
  induction q with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [syrTotalSum] at hs
      omega
    · rw [syrWordNat_snoc a, syrWordNat_snoc b] at hN
      have hmul : 2 ^ (a (Fin.last m) + 1) * syrWordNat (fun i : Fin m => a i.castSucc) =
          2 ^ (b (Fin.last m) + 1) * syrWordNat (fun i : Fin m => b i.castSucc) := by omega
      have hodd_a := syrWordNat_odd (by omega) (fun i : Fin m => a i.castSucc)
      have hodd_b := syrWordNat_odd (by omega) (fun i : Fin m => b i.castSucc)
      obtain ⟨hlast1, hN'⟩ := two_pow_mul_odd_inj hodd_a hodd_b hmul
      have hlast : a (Fin.last m) = b (Fin.last m) := by omega
      have hta : syrTotalSum a = syrTotalSum (fun i : Fin m => a i.castSucc) + (a (Fin.last m) + 1) := by
        unfold syrTotalSum; rw [Fin.sum_univ_castSucc]
      have htb : syrTotalSum b = syrTotalSum (fun i : Fin m => b i.castSucc) + (b (Fin.last m) + 1) := by
        unfold syrTotalSum; rw [Fin.sum_univ_castSucc]
      have hs' : syrTotalSum (fun i : Fin m => a i.castSucc) =
          syrTotalSum (fun i : Fin m => b i.castSucc) := by omega
      have hpre := ih hs' hN'
      ext i
      refine Fin.lastCases ?_ (fun j => congr_fun hpre j) i
      exact hlast

private lemma syrWordNat_cast_eq {q : ℕ} (a : Fin q → ℕ) :
    (syrWordNat a : ZMod (3 ^ q)) = (2 : ZMod (3 ^ q)) ^ (syrTotalSum a) * syrBeta 3 q a := by
  have h3q : Odd (3 ^ q) := Odd.pow ⟨1, rfl⟩
  unfold syrWordNat syrBeta
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  have hle := syrPartSum_le_total a j
  have hpow : (2 : ZMod (3 ^ q)) ^ syrTotalSum a *
      ((2 : ZMod (3 ^ q))⁻¹) ^ syrPartSum a j =
      (2 : ZMod (3 ^ q)) ^ (syrTotalSum a - syrPartSum a j) := by
    have hsplit : syrTotalSum a = (syrTotalSum a - syrPartSum a j) + syrPartSum a j :=
      (Nat.sub_add_cancel hle).symm
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, two_mul_inv_zmod h3q, one_pow, mul_one]
  rw [← mul_assoc, mul_comm ((2 : ZMod (3 ^ q)) ^ syrTotalSum a), mul_assoc, hpow]

private lemma syrWordNat_lt {q d : ℕ} (hq : 1 ≤ q) (a : Fin q → ℕ) (hs : syrTotalSum a = q + d) :
    syrWordNat a < 2 ^ (d + 1) * 3 ^ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hbound : ∀ (n : ℕ) (b : Fin (n + 1) → ℕ) (e : ℕ),
      syrTotalSum b = (n + 1) + e → syrWordNat b < 2 ^ (e + 1) * 3 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro b e _
      simp [syrWordNat, syrTotalSum, syrPartSum]
      have h1 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    | succ k ih =>
      intro b e hsum
      rw [syrWordNat_snoc]
      let b' : Fin (k + 1) → ℕ := fun i => b i.castSucc
      have htot : syrTotalSum b = syrTotalSum b' + (b (Fin.last (k + 1)) + 1) := by
        unfold syrTotalSum; rw [Fin.sum_univ_castSucc]
      have hge : k + 1 ≤ syrTotalSum b' := by
        unfold syrTotalSum
        calc k + 1 = ∑ _ : Fin (k + 1), 1 := by simp
          _ ≤ ∑ i : Fin (k + 1), (b' i + 1) := Finset.sum_le_sum fun _ _ => by omega
      let e' := syrTotalSum b' - (k + 1)
      have he' : syrTotalSum b' = (k + 1) + e' := by omega
      have hih := ih b' e' he'
      have hexp : (b (Fin.last (k + 1)) + 1) + (e' + 1) = 1 + (e + 1) := by omega
      have h1 : 2 ^ (b (Fin.last (k + 1)) + 1) * syrWordNat b' <
          2 * (2 ^ (e + 1) * 3 ^ (k + 1)) := by
        calc 2 ^ (b (Fin.last (k + 1)) + 1) * syrWordNat b'
            < 2 ^ (b (Fin.last (k + 1)) + 1) * (2 ^ (e' + 1) * 3 ^ (k + 1)) :=
              Nat.mul_lt_mul_of_pos_left hih (pow_pos (by omega) _)
          _ = 2 ^ ((b (Fin.last (k + 1)) + 1) + (e' + 1)) * 3 ^ (k + 1) := by
              rw [← mul_assoc, ← pow_add]
          _ = 2 ^ (1 + (e + 1)) * 3 ^ (k + 1) := by rw [hexp]
          _ = 2 * (2 ^ (e + 1) * 3 ^ (k + 1)) := by rw [pow_add, pow_one, mul_assoc]
      have h3 : 3 ^ (k + 1) ≤ 2 ^ (e + 1) * 3 ^ (k + 1) :=
        Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      have h4 : 2 ^ (e + 1) * 3 ^ (k + 2) = 3 * (2 ^ (e + 1) * 3 ^ (k + 1)) := by
        rw [pow_succ]; ring
      change 3 ^ (k + 1) + 2 ^ (b (Fin.last (k + 1)) + 1) * syrWordNat b' < 2 ^ (e + 1) * 3 ^ (k + 2)
      omega
  exact hbound m a d hs

private lemma syrRho_linf_part1 {q : ℕ} (hq : 1 ≤ q) (z : ZMod (3 ^ q)) :
    (3 : ℝ) ^ q * ∑' a : Fin q → ℕ,
      (if syrTotalSum a < 6 * q then (if syrBeta 3 q a = z then syrWordWeight a else 0) else 0) ≤
      5 * (q : ℝ) * (3 / 2 : ℝ) ^ q := by
  have : NeZero (3 ^ q) := ⟨Nat.ne_of_gt (pow_pos (by omega) q)⟩
  let f : (Fin q → ℕ) → ℝ := fun a => if syrBeta 3 q a = z then syrWordWeight a else 0
  let f_lo : (Fin q → ℕ) → ℝ := fun a => if syrTotalSum a < 6 * q then f a else 0
  let B : Finset (Fin q → ℕ) := Fintype.piFinset fun _ : Fin q => Finset.range (6 * q)
  have hsupp : ∀ a, a ∉ B → f_lo a = 0 := by
    intro a ha
    dsimp only [f_lo]
    refine ite_eq_right_iff.mpr fun hlt => False.elim (ha ?_)
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi : a i + 1 ≤ ∑ j : Fin q, (a j + 1) :=
      Finset.single_le_sum (f := fun j : Fin q => a j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold syrTotalSum at hlt
    omega
  have hge_q : ∀ a : Fin q → ℕ, q ≤ syrTotalSum a := fun a => by
    unfold syrTotalSum
    calc q = ∑ _ : Fin q, 1 := by simp
      _ ≤ ∑ i : Fin q, (a i + 1) := Finset.sum_le_sum fun _ _ => by omega
  have hgroup' : ∑ a ∈ B, f_lo a ≤
      ∑ d ∈ Finset.range (5 * q),
        ∑ a ∈ B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z),
          (1 / 2 : ℝ) ^ (q + d) := by
    have h1 : ∑ a ∈ B, f_lo a =
        ∑ a ∈ B.filter (fun a => syrTotalSum a < 6 * q ∧ syrBeta 3 q a = z),
          syrWordWeight a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [f_lo, f]
      by_cases hlt : syrTotalSum a < 6 * q <;> by_cases hβ : syrBeta 3 q a = z <;> simp [hlt, hβ]
    rw [h1]
    have hsub : B.filter (fun a => syrTotalSum a < 6 * q ∧ syrBeta 3 q a = z) ⊆
        (Finset.range (5 * q)).biUnion
          (fun d => B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haB, hlt, hβ⟩
      rw [Finset.mem_biUnion]
      refine ⟨syrTotalSum a - q, Finset.mem_range.mpr (by have := hge_q a; omega), ?_⟩
      exact Finset.mem_filter.mpr ⟨haB, by have := hge_q a; omega, hβ⟩
    calc ∑ a ∈ B.filter (fun a => syrTotalSum a < 6 * q ∧ syrBeta 3 q a = z), syrWordWeight a
        ≤ ∑ a ∈ (Finset.range (5 * q)).biUnion
            (fun d => B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z)),
            syrWordWeight a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => syrWordWeight_nonneg a
      _ = ∑ d ∈ Finset.range (5 * q),
            ∑ a ∈ B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z),
              syrWordWeight a := by
          rw [Finset.sum_biUnion]
          intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.1
          have e2 := (Finset.mem_filter.mp h2).2.1
          omega
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a ha => ?_
          rw [syrWordWeight_eq_pow, (Finset.mem_filter.mp ha).2.1]
  have hcard_le : ∀ d : ℕ,
      (B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z)).card ≤ 2 ^ d := by
    intro d
    let S := B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z)
    have hinj : Set.InjOn (fun a => syrWordNat a / (2 * 3 ^ q)) (S : Set (Fin q → ℕ)) := by
      intro a ha b hb heq
      dsimp only at heq
      rcases Finset.mem_filter.mp ha with ⟨_, hsa, hβa⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hsb, hβb⟩
      have hmod3 : syrWordNat a % (3 ^ q) = syrWordNat b % (3 ^ q) := by
        have ha' := syrWordNat_cast_eq a
        have hb' := syrWordNat_cast_eq b
        rw [hsa, hβa] at ha'
        rw [hsb, hβb] at hb'
        have hzeq : (syrWordNat a : ZMod (3 ^ q)) = (syrWordNat b : ZMod (3 ^ q)) :=
          ha'.trans hb'.symm
        have hv := congr_arg ZMod.val hzeq
        simpa [ZMod.val_natCast] using hv
      have hmod2 : syrWordNat a % 2 = syrWordNat b % 2 := by
        rw [Nat.odd_iff.mp (syrWordNat_odd hq a), Nat.odd_iff.mp (syrWordNat_odd hq b)]
      have hmod6 : syrWordNat a % (2 * 3 ^ q) = syrWordNat b % (2 * 3 ^ q) := by
        have hcop : Nat.Coprime 2 (3 ^ q) := Nat.coprime_two_left.mpr (Odd.pow ⟨1, rfl⟩)
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod2, hmod3⟩
      have hNeq : syrWordNat a = syrWordNat b := by
        have e1 := Nat.div_add_mod (syrWordNat a) (2 * 3 ^ q)
        have e2 := Nat.div_add_mod (syrWordNat b) (2 * 3 ^ q)
        rw [heq, hmod6] at e1
        omega
      exact syrWordNat_inj_of_same_sum (hsa.trans hsb.symm) hNeq
    have hmaps : Set.MapsTo (fun a => syrWordNat a / (2 * 3 ^ q)) (S : Set (Fin q → ℕ))
        (Finset.range (2 ^ d) : Set ℕ) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨_, hsa, _⟩
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt := syrWordNat_lt hq a hsa
      have heq_mul : 2 ^ (d + 1) * 3 ^ q = (2 * 3 ^ q) * 2 ^ d := by rw [pow_succ']; ring
      rw [heq_mul] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    calc S.card ≤ (Finset.range (2 ^ d)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 2 ^ d := Finset.card_range _
  change (3 : ℝ) ^ q * ∑' a, f_lo a ≤ 5 * (q : ℝ) * (3 / 2 : ℝ) ^ q
  calc (3 : ℝ) ^ q * ∑' a, f_lo a
      = (3 : ℝ) ^ q * ∑ a ∈ B, f_lo a := by rw [tsum_eq_sum hsupp]
    _ ≤ (3 : ℝ) ^ q * ∑ d ∈ Finset.range (5 * q),
          ∑ a ∈ B.filter (fun a => syrTotalSum a = q + d ∧ syrBeta 3 q a = z),
            (1 / 2 : ℝ) ^ (q + d) := mul_le_mul_of_nonneg_left hgroup' (by positivity)
    _ ≤ (3 : ℝ) ^ q * ∑ d ∈ Finset.range (5 * q), (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (q + d) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by positivity)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le d) (by positivity)
    _ = 5 * (q : ℝ) * (3 / 2 : ℝ) ^ q := by
        have hterm : ∀ d : ℕ, (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (q + d) = (1 / 2 : ℝ) ^ q := by
          intro d
          rw [pow_add, mul_left_comm, ← mul_pow]
          norm_num
        simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat]
        rw [div_pow, div_pow, one_pow]
        ring

private lemma syrRho_linf_part2 {q : ℕ} (hq : 1 ≤ q) (z : ZMod (3 ^ q)) :
    (3 : ℝ) ^ q * ∑' a : Fin q → ℕ,
      (if 6 * q ≤ syrTotalSum a then (if syrBeta 3 q a = z then syrWordWeight a else 0) else 0) ≤
      (q : ℝ) * (3 / 2 : ℝ) ^ q := by
  let f : (Fin q → ℕ) → ℝ := fun a => if syrBeta 3 q a = z then syrWordWeight a else 0
  let f_hi : (Fin q → ℕ) → ℝ := fun a => if 6 * q ≤ syrTotalSum a then f a else 0
  have hf_nn : ∀ a, 0 ≤ f a := fun a => by
    dsimp only [f]; split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl]
  have hf_sum : Summable f := summable_syrRho_term 3 q z
  have hhi_sum : Summable f_hi := Summable.of_nonneg_of_le
    (fun a => by dsimp only [f_hi]; by_cases h : 6 * q ≤ syrTotalSum a <;> simp [h, hf_nn a])
    (fun a => by dsimp only [f_hi]; by_cases h : 6 * q ≤ syrTotalSum a <;> [simp [h]; simp [h, hf_nn a]])
    hf_sum
  obtain ⟨hch_sum, hch_tsum⟩ := summable_and_tsum_prod_geom (5 / 6 : ℝ) (by norm_num) (by norm_num) q
  have hch_tsum5 : ∑' a : Fin q → ℕ, (∏ i : Fin q, (5 / 6 : ℝ) ^ (a i + 1)) = (5 : ℝ) ^ q := by
    rw [hch_tsum]; norm_num
  have hpt : ∀ a : Fin q → ℕ, f_hi a ≤ ((3 / 5 : ℝ) ^ (6 * q)) * (∏ i : Fin q, (5 / 6 : ℝ) ^ (a i + 1)) := by
    intro a
    dsimp only [f_hi, f]
    by_cases hge : 6 * q ≤ syrTotalSum a
    · by_cases hβ : syrBeta 3 q a = z
      · simp only [hge, hβ, ↓reduceIte]
        rw [syrWordWeight_eq_pow, Finset.prod_pow_eq_pow_sum]
        have hpow_le : (5 / 3 : ℝ) ^ (6 * q) ≤ (5 / 3 : ℝ) ^ (syrTotalSum a) :=
          pow_le_pow_right₀ (by norm_num) hge
        have hmul := mul_le_mul_of_nonneg_right hpow_le
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (syrTotalSum a))
        have hprod_eq : (5 / 3 : ℝ) ^ syrTotalSum a * (1 / 2 : ℝ) ^ syrTotalSum a =
            (5 / 6 : ℝ) ^ syrTotalSum a := by
          rw [← mul_pow]; norm_num
        rw [hprod_eq] at hmul
        have hcancel : (3 / 5 : ℝ) ^ (6 * q) * (5 / 3 : ℝ) ^ (6 * q) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ syrTotalSum a
            = (3 / 5 : ℝ) ^ (6 * q) * ((5 / 3 : ℝ) ^ (6 * q) * (1 / 2 : ℝ) ^ syrTotalSum a) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ ≤ (3 / 5 : ℝ) ^ (6 * q) * (5 / 6 : ℝ) ^ syrTotalSum a :=
              mul_le_mul_of_nonneg_left hmul (pow_nonneg (by norm_num) _)
          _ = (3 / 5 : ℝ) ^ (6 * q) * (5 / 6 : ℝ) ^ (∑ i : Fin q, (a i + 1)) := rfl
      · simp only [hge, hβ, ↓reduceIte]
        exact mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
    · simp only [hge, ↓reduceIte]
      exact mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun _ _ => pow_nonneg (by norm_num) _)
  have hch_mul : Summable (fun a : Fin q → ℕ =>
      (3 / 5 : ℝ) ^ (6 * q) * ∏ i : Fin q, (5 / 6 : ℝ) ^ (a i + 1)) :=
    hch_sum.mul_left ((3 / 5 : ℝ) ^ (6 * q))
  have htsum_le : ∑' a, f_hi a ≤ (3 / 5 : ℝ) ^ (6 * q) * (5 : ℝ) ^ q := by
    have hsub_nn : 0 ≤ ∑' a, ((3 / 5 : ℝ) ^ (6 * q) * (∏ i : Fin q, (5 / 6 : ℝ) ^ (a i + 1)) - f_hi a) :=
      tsum_nonneg fun a => sub_nonneg.mpr (hpt a)
    rw [hch_mul.tsum_sub hhi_sum] at hsub_nn
    have hmul_tsum : ∑' a : Fin q → ℕ, ((3 / 5 : ℝ) ^ (6 * q) * ∏ i : Fin q, (5 / 6 : ℝ) ^ (a i + 1)) =
        (3 / 5 : ℝ) ^ (6 * q) * (5 : ℝ) ^ q := by
      rw [tsum_mul_left, hch_tsum5]
    linarith
  have hle1 : (3 : ℝ) ^ q * ((3 / 5 : ℝ) ^ (6 * q) * (5 : ℝ) ^ q) ≤ 1 := by
    have h6 : (3 / 5 : ℝ) ^ 6 = 729 / 15625 := by norm_num
    have hbase : (3 : ℝ) ^ q * ((3 / 5 : ℝ) ^ (6 * q) * (5 : ℝ) ^ q) = (2187 / 3125 : ℝ) ^ q := by
      rw [pow_mul, h6, ← mul_assoc, ← mul_pow, ← mul_pow]
      have : (3 : ℝ) * (729 / 15625 : ℝ) * 5 = 2187 / 3125 := by norm_num
      rw [this]
    rw [hbase]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) * (3 / 2 : ℝ) ^ q := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (q : ℝ) * (3 / 2 : ℝ) ^ q := mul_le_mul h1 h2 (by norm_num) (by positivity)
  change (3 : ℝ) ^ q * ∑' a, f_hi a ≤ (q : ℝ) * (3 / 2 : ℝ) ^ q
  calc (3 : ℝ) ^ q * ∑' a, f_hi a
      ≤ (3 : ℝ) ^ q * ((3 / 5 : ℝ) ^ (6 * q) * (5 : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left htsum_le (pow_nonneg (by norm_num) _)
    _ ≤ 1 := hle1
    _ ≤ (q : ℝ) * (3 / 2 : ℝ) ^ q := hq_ge1

private lemma syrRho_linf_upper_three {q : ℕ} (hq : 1 ≤ q) (z : ZMod (3 ^ q)) :
    syrRho 3 q z ≤ 6 * (q : ℝ) * (3 / 2 : ℝ) ^ q := by
  let f : (Fin q → ℕ) → ℝ := fun a => if syrBeta 3 q a = z then syrWordWeight a else 0
  let f_lo : (Fin q → ℕ) → ℝ := fun a => if syrTotalSum a < 6 * q then f a else 0
  let f_hi : (Fin q → ℕ) → ℝ := fun a => if 6 * q ≤ syrTotalSum a then f a else 0
  have hf_sum : Summable f := summable_syrRho_term 3 q z
  have hf_nn : ∀ a, 0 ≤ f a := fun a => by
    dsimp only [f]; split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl]
  have hlo_sum : Summable f_lo := Summable.of_nonneg_of_le
    (fun a => by by_cases h : syrTotalSum a < 6 * q <;> simp [f_lo, h, hf_nn a])
    (fun a => by by_cases h : syrTotalSum a < 6 * q <;> simp [f_lo, h, hf_nn a]) hf_sum
  have hhi_sum : Summable f_hi := Summable.of_nonneg_of_le
    (fun a => by by_cases h : 6 * q ≤ syrTotalSum a <;> simp [f_hi, h, hf_nn a])
    (fun a => by by_cases h : 6 * q ≤ syrTotalSum a <;> simp [f_hi, h, hf_nn a]) hf_sum
  have hsplit : ∑' a, f a = (∑' a, f_lo a) + (∑' a, f_hi a) := by
    rw [← hlo_sum.tsum_add hhi_sum]
    congr 1; ext a; dsimp only [f_lo, f_hi]
    by_cases h : syrTotalSum a < 6 * q
    · have h2 : ¬ 6 * q ≤ syrTotalSum a := by omega
      simp [h, h2]
    · have h2 : 6 * q ≤ syrTotalSum a := by omega
      simp [h, h2]
  calc syrRho 3 q z = (3 : ℝ) ^ q * ∑' a, f a := rfl
    _ = (3 : ℝ) ^ q * ∑' a, f_lo a + (3 : ℝ) ^ q * ∑' a, f_hi a := by rw [hsplit, mul_add]
    _ ≤ 5 * (q : ℝ) * (3 / 2 : ℝ) ^ q + (q : ℝ) * (3 / 2 : ℝ) ^ q :=
        add_le_add (syrRho_linf_part1 hq z) (syrRho_linf_part2 hq z)
    _ = 6 * (q : ℝ) * (3 / 2 : ℝ) ^ q := by ring

private lemma syrRho_neg_one_lower_three {q : ℕ} (_hq : 1 ≤ q) :
    (3 / 2 : ℝ) ^ q ≤ syrRho 3 q (-1) := by
  have h3q : Odd (3 ^ q) := Odd.pow ⟨1, rfl⟩
  have hbeta : syrBeta 3 q (fun _ => 0) = (-1 : ZMod (3 ^ q)) := by
    unfold syrBeta
    have hps : ∀ j : Fin q, syrPartSum (fun _ : Fin q => 0) j = j.val + 1 := by
      intro j
      unfold syrPartSum
      simp only [zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter (fun i : Fin q => i.val ≤ j.val)).card =
          (Finset.range (j.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    simp_rw [hps]
    have hgeom : (∑ j : Fin q, (3 : ZMod (3 ^ q)) ^ j.val * ((2 : ZMod (3 ^ q))⁻¹) ^ (j.val + 1)) *
        (1 - (3 : ZMod (3 ^ q)) * (2 : ZMod (3 ^ q))⁻¹) =
        (2 : ZMod (3 ^ q))⁻¹ * (1 - ((3 : ZMod (3 ^ q)) * (2 : ZMod (3 ^ q))⁻¹) ^ q) := by
      have hrewrite : ∑ j : Fin q, (3 : ZMod (3 ^ q)) ^ j.val * ((2 : ZMod (3 ^ q))⁻¹) ^ (j.val + 1) =
          (2 : ZMod (3 ^ q))⁻¹ * ∑ j ∈ Finset.range q, ((3 : ZMod (3 ^ q)) * (2 : ZMod (3 ^ q))⁻¹) ^ j := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, pow_succ']; ring
      rw [hrewrite, mul_assoc, geom_sum_mul_neg]
    have h3pow : ((3 : ZMod (3 ^ q)) * (2 : ZMod (3 ^ q))⁻¹) ^ q = 0 := by
      rw [mul_pow]
      have h0 : (3 : ZMod (3 ^ q)) ^ q = 0 := by
        exact_mod_cast ZMod.natCast_self (3 ^ q)
      rw [h0, zero_mul]
    rw [h3pow, sub_zero, mul_one] at hgeom
    have hfactor : (1 : ZMod (3 ^ q)) - 3 * (2 : ZMod (3 ^ q))⁻¹ = -(2 : ZMod (3 ^ q))⁻¹ := by
      have h2 := two_mul_inv_zmod h3q
      linear_combination -h2
    rw [hfactor] at hgeom
    have hmul2 := congr_arg (fun x => x * (-(2 : ZMod (3 ^ q)))) hgeom
    simp only [mul_assoc] at hmul2
    have hinv2 : -(2 : ZMod (3 ^ q))⁻¹ * -(2 : ZMod (3 ^ q)) = 1 := by
      rw [neg_mul_neg, two_inv_mul_zmod h3q]
    have hinv2' : (2 : ZMod (3 ^ q))⁻¹ * -(2 : ZMod (3 ^ q)) = -1 := by
      rw [mul_neg, two_inv_mul_zmod h3q]
    rw [hinv2, mul_one, hinv2'] at hmul2
    exact hmul2
  unfold syrRho
  have hle := Summable.le_tsum (summable_syrRho_term 3 q (-1)) (fun _ : Fin q => 0)
    (fun a _ => by split_ifs <;> [exact syrWordWeight_nonneg a; exact le_rfl])
  simp only [hbeta, ↓reduceIte] at hle
  rw [syrWordWeight_eq_pow] at hle
  have htot : syrTotalSum (fun _ : Fin q => 0) = q := by simp [syrTotalSum]
  rw [htot] at hle
  calc (3 / 2 : ℝ) ^ q = (3 : ℝ) ^ q * (1 / 2 : ℝ) ^ q := by rw [← mul_pow]; ring
    _ ≤ (3 : ℝ) ^ q * ∑' a : Fin q → ℕ, if syrBeta 3 q a = -1 then syrWordWeight a else 0 :=
      mul_le_mul_of_nonneg_left hle (by positivity)

private lemma strictConvexOn_const_rpow {c : ℝ} (hc0 : 0 < c) (hc1 : c ≠ 1) :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => c ^ x) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc0 hc1
  have hneq : x * Real.log c ≠ y * Real.log c := fun h => hxy (mul_right_cancel₀ hlog h)
  have hexp := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log c)) (Set.mem_univ (y * Real.log c))
    hneq ha hb hab
  simp only [smul_eq_mul] at hexp ⊢
  rw [Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hc0, Real.rpow_def_of_pos hc0]
  have heq : (a * x + b * y) * Real.log c = a * (x * Real.log c) + b * (y * Real.log c) := by ring
  simpa [mul_comm (Real.log c), heq] using hexp

private lemma strictConvexOn_g_three :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ x + (1 / 2 : ℝ) ^ x - 1) := by
  have h1 := strictConvexOn_const_rpow (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
  have h2 := strictConvexOn_const_rpow (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hlt1 := h1.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  have hlt2 := h2.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at hlt1 hlt2 ⊢
  nlinarith

private lemma three_rpow_ratio_gt_one_of_gt_two {p : ℝ} (hp : 2 < p) :
    1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
  have h2p : (1 : ℝ) < (2 : ℝ) ^ p := by
    calc (1 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  rw [one_lt_div (by linarith)]
  let g : ℝ → ℝ := fun x => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ x + (1 / 2 : ℝ) ^ x - 1
  have hg1 : g 1 = 0 := by norm_num [g]
  have hg2 : g 2 = 0 := by norm_num [g]
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have ha_pos : 0 < (p - 2) / (p - 1) := div_pos (by linarith) (by linarith)
  have hb_pos : 0 < 1 / (p - 1) := div_pos (by norm_num) (by linarith)
  have hab : (p - 2) / (p - 1) + 1 / (p - 1) = 1 := by
    rw [← add_div, show p - 2 + 1 = p - 1 by ring, div_self hp1_ne]
  have hcomb : ((p - 2) / (p - 1)) • (1 : ℝ) + (1 / (p - 1)) • p = 2 := by
    simp only [smul_eq_mul]
    rw [mul_one, one_div_mul_eq_div, ← add_div, show p - 2 + p = 2 * (p - 1) by ring,
      mul_div_cancel_right₀ _ hp1_ne]
  have hlt := strictConvexOn_g_three.2 (Set.mem_univ 1) (Set.mem_univ p)
    (by linarith : (1 : ℝ) ≠ p) ha_pos hb_pos hab
  change g (((p - 2) / (p - 1)) • (1 : ℝ) + (1 / (p - 1)) • p) <
    ((p - 2) / (p - 1)) • g 1 + (1 / (p - 1)) • g p at hlt
  rw [hcomb, hg2, hg1] at hlt
  simp only [smul_eq_mul, mul_zero, zero_add] at hlt
  have hgp : 0 < g p := by nlinarith
  have hmul : 0 < (2 : ℝ) ^ p * g p := mul_pos (by positivity) hgp
  have heq : (2 : ℝ) ^ p * g p = (3 : ℝ) ^ (p - 1) - ((2 : ℝ) ^ p - 1) := by
    dsimp [g]
    have h1 : (2 : ℝ) ^ p * ((3 / 2 : ℝ) ^ p) = (3 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : (3 : ℝ) ^ (p - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ p := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    rw [h3]
    linear_combination (1 / 3 : ℝ) * h1 + h2
  linarith

private lemma three_rpow_ratio_lt_one_of_mem_Ioo {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) < 1 := by
  have h2p : (1 : ℝ) < (2 : ℝ) ^ p := by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le
  rw [div_lt_one (by linarith)]
  let g : ℝ → ℝ := fun x => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ x + (1 / 2 : ℝ) ^ x - 1
  have hg1 : g 1 = 0 := by norm_num [g]
  have hg2 : g 2 = 0 := by norm_num [g]
  have hlt := strictConvexOn_g_three.2 (Set.mem_univ 1) (Set.mem_univ 2)
    (by norm_num : (1 : ℝ) ≠ 2) (by linarith : (0 : ℝ) < 2 - p)
    (by linarith : (0 : ℝ) < p - 1) (by ring : (2 - p) + (p - 1) = 1)
  change g ((2 - p) • (1 : ℝ) + (p - 1) • (2 : ℝ)) <
    (2 - p) • g 1 + (p - 1) • g 2 at hlt
  have hcomb : (2 - p) • (1 : ℝ) + (p - 1) • (2 : ℝ) = p := by simp [smul_eq_mul]; ring
  rw [hcomb, hg1, hg2] at hlt
  simp only [smul_eq_mul, mul_zero, add_zero] at hlt
  have hmul : (2 : ℝ) ^ p * g p < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
  have heq : (2 : ℝ) ^ p * g p = (3 : ℝ) ^ (p - 1) - ((2 : ℝ) ^ p - 1) := by
    dsimp [g]
    have h1 : (2 : ℝ) ^ p * ((3 / 2 : ℝ) ^ p) = (3 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : (3 : ℝ) ^ (p - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ p := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    rw [h3]
    linear_combination (1 / 3 : ℝ) * h1 + h2
  linarith

private lemma q_ge_5_rpow_ratio_gt_one {q : ℕ} (hq5 : 5 ≤ q) {p : ℝ} (hp : 1 < p) :
    1 < (q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := by
  have h2p : (1 : ℝ) < (2 : ℝ) ^ p := by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  rw [one_lt_div (by linarith)]
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let f : ℝ → ℝ := fun x => Real.exp (Real.log (q : ℝ) * (x - 1)) - Real.exp (Real.log 2 * x) + 1
  have hf_eq : ∀ x : ℝ, f x = (q : ℝ) ^ (x - 1) - (2 : ℝ) ^ x + 1 := fun x => by
    dsimp [f]
    rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf1 : f 1 = 0 := by rw [hf_eq]; norm_num
  have hderiv : ∀ x : ℝ,
      HasDerivAt f (Real.exp (Real.log (q : ℝ) * (x - 1)) * Real.log (q : ℝ) -
        Real.exp (Real.log 2 * x) * Real.log 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => Real.log (q : ℝ) * (y - 1)) (Real.log (q : ℝ)) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (Real.log (q : ℝ))
    have h2 : HasDerivAt (fun y : ℝ => Real.log 2 * y) (Real.log 2) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log 2)
    simpa [f] using ((h1.exp).sub (h2.exp)).add_const (1 : ℝ)
  have hderiv_pos : ∀ x : ℝ, 1 ≤ x →
      0 < Real.exp (Real.log (q : ℝ) * (x - 1)) * Real.log (q : ℝ) -
        Real.exp (Real.log 2 * x) * Real.log 2 := by
    intro x hx
    rw [← Real.rpow_def_of_pos hq_pos, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_gt : 2 * Real.log 2 < Real.log (q : ℝ) := by
      have h4q : (4 : ℝ) < (q : ℝ) := by linarith
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [← hlog4]
      exact Real.log_lt_log (by norm_num) h4q
    have hpow_ge : (2 : ℝ) ^ (x - 1) ≤ (q : ℝ) ^ (x - 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have h2x : (2 : ℝ) ^ x = (2 : ℝ) ^ (x - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
    have h1 : (2 : ℝ) ^ (x - 1) * (2 * Real.log 2) < (2 : ℝ) ^ (x - 1) * Real.log (q : ℝ) :=
      mul_lt_mul_of_pos_left hlog_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have h2 : (2 : ℝ) ^ (x - 1) * Real.log (q : ℝ) ≤ (q : ℝ) ^ (x - 1) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_ge (Real.log_nonneg (by linarith))
    have h3 : (2 : ℝ) ^ x * Real.log 2 = (2 : ℝ) ^ (x - 1) * (2 * Real.log 2) := by
      rw [h2x]; ring
    linarith
  have hmono : StrictMonoOn f (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        exact hderiv_pos x (le_of_lt hx))
  have hfp : f 1 < f p := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp.le) hp
  rw [hf1, hf_eq] at hfp
  linarith

/-- **Pillar 3, Theorem 9 (`theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup`):**
Unconditional 6-line `L^∞` sandwich `(3/2)^q ≤ ρ_q(-1) ≤ ‖ρ_q‖_∞ ≤ 6 * q * (3/2)^q` (`∀ q ≥ 1`)
AND unconditional super-critical `L^p` blow-up
`‖ρ_q‖_p^p ≥ (3^(p-1) / (2^p - 1))^(q-1) * ‖ρ_1‖_p^p` (`∀ p ≥ 1`, strictly exponentially
blowing up to `+∞` for every `p > 2`). -/
theorem theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup :
    (∀ q : ℕ, 1 ≤ q →
      (3 / 2 : ℝ) ^ q ≤ syrRho 3 q (-1) ∧
      ∀ z : ZMod (3 ^ q), syrRho 3 q z ≤ 6 * (q : ℝ) * (3 / 2 : ℝ) ^ q) ∧
    (∀ (q : ℕ) (p : ℝ), 1 ≤ q → 1 ≤ p →
      ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (q - 1) * syrLpPow 3 1 p ≤ syrLpPow 3 q p) ∧
    (∀ p : ℝ, 2 < p →
      1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop Filter.atTop) := by
  refine ⟨fun q hq => ⟨syrRho_neg_one_lower_three hq, fun z => syrRho_linf_upper_three hq z⟩,
    fun q p hq hp => syrLpPow_lower_all ⟨1, rfl⟩ le_rfl hq hp,
    fun p hp => ⟨three_rpow_ratio_gt_one_of_gt_two hp, ?_⟩⟩
  have hr : 1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := three_rpow_ratio_gt_one_of_gt_two hp
  have h1pos : 0 < syrLpPow 3 1 p := syrLpPow_one_pos le_rfl (by linarith)
  have htend : Filter.Tendsto (fun q : ℕ =>
      ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (q - 1) * syrLpPow 3 1 p)
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun q : ℕ => ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (q - 1))
        Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).comp (Filter.tendsto_sub_atTop_nat 1)
    exact hpow.atTop_mul_const h1pos
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  exact syrLpPow_lower_all ⟨1, rfl⟩ le_rfl hq (by linarith)

/-- **Pillar 3, Theorem 10 (`theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp`):**
Complete unconditional `q = 3` uniqueness theorem for `q`-adic Syracuse `L^p(ℤ_q)` integrability:
for EVERY odd `q ≥ 3`, `n ≥ 1`, and `p ≥ 1`,
`‖ρ_n^{(q)}‖_p^p ≥ (q^(p-1) / (2^p - 1))^(n-1) * ‖ρ_1^{(q)}‖_p^p`;
for EVERY odd `q ≥ 5` and EVERY `p > 1`, `q^(p-1) / (2^p - 1) > 1` strictly and
`‖ρ_n^{(q)}‖_p^p → +∞` exponentially; whereas uniquely at `q = 3`,
`3^(p-1) / (2^p - 1) < 1` for all `p ∈ (1, 2)`. -/
theorem theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp :
    (∀ (q n : ℕ) (p : ℝ), Odd q → 3 ≤ q → 1 ≤ n → 1 ≤ p →
      ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (n - 1) * syrLpPow q 1 p ≤ syrLpPow q n p) ∧
    (∀ (q : ℕ) (p : ℝ), Odd q → 5 ≤ q → 1 < p →
      1 < (q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
      Filter.Tendsto (fun n : ℕ => syrLpPow q n p) Filter.atTop Filter.atTop) ∧
    (∀ p : ℝ, 1 < p → p < 2 →
      (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) < 1) := by
  refine ⟨fun q n p hq hq3 hn hp => syrLpPow_lower_all hq hq3 hn hp,
    fun q p hq hq5 hp => ⟨q_ge_5_rpow_ratio_gt_one hq5 hp, ?_⟩,
    fun p hp1 hp2 => three_rpow_ratio_lt_one_of_mem_Ioo hp1 hp2⟩
  have hr : 1 < (q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) := q_ge_5_rpow_ratio_gt_one hq5 hp
  have h1pos : 0 < syrLpPow q 1 p := syrLpPow_one_pos (by omega) (le_of_lt hp)
  have htend : Filter.Tendsto (fun n : ℕ =>
      ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (n - 1) * syrLpPow q 1 p)
      Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun n : ℕ => ((q : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (n - 1))
        Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).comp (Filter.tendsto_sub_atTop_nat 1)
    exact hpow.atTop_mul_const h1pos
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ htend
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact syrLpPow_lower_all hq (by omega) hn (le_of_lt hp)

end Pillar3QAdicSyracuseLp

end Collatz.Wave285

/-! ============================================================================================
## EOF AXIOM AUDIT — ALL 10 PUBLIC THEOREMS
============================================================================================ -/

#print axioms Collatz.Wave285.theorem_previsible_lazy_ssrw_and_exact_sign_involution
#print axioms Collatz.Wave285.theorem_foster_lyapunov_uniform_coalescence_rate
#print axioms Collatz.Wave285.theorem_natural_density_one_synchronous_mtuple_and_growing_block_coalescence_on_frozen_iter
#print axioms Collatz.Wave285.theorem_ginf_affine_coalescence_classification_and_mod_m_equidistribution
#print axioms Collatz.Wave285.theorem_q_equals_3_uniqueness_for_algebraic_coalescence
#print axioms Collatz.Wave285.theorem_universal_sliding_split_character_sum_bound
#print axioms Collatz.Wave285.theorem_factorized_sliding_split_character_sum_bound
#print axioms Collatz.Wave285.theorem_bitwise_hensel_exact_bernoulli_polynomial_tails
#print axioms Collatz.Wave285.theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup
#print axioms Collatz.Wave285.theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp
