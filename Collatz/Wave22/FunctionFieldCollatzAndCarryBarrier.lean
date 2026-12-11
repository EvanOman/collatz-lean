import Collatz.Statement
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Wave 22B — Carry-Free Function-Field Collatz (`𝔽_2[t]`), Carry-Blindness Barrier & Quantitative Binary Carry-Forcing on Frozen `Collatz.iter`

This module develops two tightly linked halves:

## Half I — Carry-Free Function-Field Collatz over `𝔽_2[t]` & The Carry-Blindness Barrier
1. **Exact `𝔽_2[t]` ↔ Bit-Vector Isomorphism (`natToF2Poly_clStep`, `ffStep_bitvector_isomorphism`):**
   Formalizes the Hicks–Mullen–Yucas–Zavislak carry-free Collatz map
   `ffStep f = if f.coeff 0 = 0 then f.divX else ((X + 1) * f + 1).divX` on `Polynomial (ZMod 2)`
   together with the general family `ffStepAB a b f = if f.coeff 0 = 0 then f.divX else (a * f + b).divX`,
   and proves exact equivariant isomorphism with the carryless bit-vector map
   `clStep n = if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) ^^^ 1) / 2` on `ℕ`.
2. **Global Dynamics of Carry-Free `3n + 1` (`ff_no_divergent_orbit`, `ff_collatz_conjecture`, `ff_no_nontrivial_cycle`):**
   Proves `natDegree (ffStep f) ≤ natDegree f` (zero divergent orbits), AND proves the **complete
   polynomial Collatz conjecture over `𝔽_2[t]`** (Hicks–Mullen–Yucas–Zavislak 2008): every nonzero
   `f : Polynomial (ZMod 2)` reaches `1` in at most `f.natDegree * (f.natDegree + 3) / 2` steps!
   Thus deleting binary carries from `3n + 1` eliminates both divergence and nontrivial cycles.
3. **Unified `X`-Adic Parity-Vector Bijection & Böhm–Sontacchi Polynomial Cycle Identity
   (`ffAB_parity_bijection`, `ffAB_cycle_equation`):**
   Proves that for EVERY `a b : Polynomial (ZMod 2)` with `a.coeff 0 = 1` and `b.coeff 0 = 1`,
   the `k`-step parity vector of `ffStepAB a b` induces a bijection from `Fin (2 ^ k)` (equivalently
   `𝔽_2[t] / (X ^ k)`) onto `Fin k → ZMod 2`, and every `S`-step cycle satisfies
   `(X ^ S + a ^ K) * f = b * C_w(a, S, f)`.
4. **The Carry-Blindness Elimination Barrier (`carry_blindness_barrier`) & Certified Nontrivial Cycles:**
   - For carry-free `3n + b` (`ffStepB b = ffStepAB (X + 1) b`), every orbit still has uniformly bounded
     degree (zero divergent orbits), exact `X`-adic parity bijection, and exact Böhm–Sontacchi cycle
     equation — yet `b = X^3 + X^2 + 1`, `b = X^4 + X^3 + X^2 + X + 1`, and `b = X^5 + X + 1` exhibit
     certified nontrivial primitive cycles (with `K/S ∈ {1/5, 1/2, 2/3, 3/4}`).
   - For carry-free `5n + 1` (`ffStep5 = ffStepAB (X^2 + 1) 1`), constant term remains `b = 1` while
     degree can grow by `+1` on odd steps (`ffStep5_natDegree_le`). Using Freshman's Dream
     `X ^ (2 ^ m) + (X^2 + 1) ^ (2 ^ (m - 1)) = 1` in characteristic `2`, we prove
     **`ffStep5_freshman_dream_cycles`** and **`ffStep5_infinitely_many_primitive_cycles`**:
     every parity word of length `2 ^ m` and Hamming weight `2 ^ (m - 1)` produces an exact `2 ^ m`-cycle,
     yielding infinitely many primitive cycles of exact minimal period `2 ^ m` for every `m ≥ 1`.

## Half II — Quantitative Binary Carry-Forcing on Frozen `Collatz.iter`
Directly on frozen `Collatz.step` and `Collatz.iter` from `Collatz/Statement.lean`:
1. **Exact Closed-Form Binary Carry Decomposition (`collatz_odd_carry_decomp`, `collatz_iter2_carry_decomp`):**
   For every odd `n`, `oddCarry n = 2 * (n &&& (n / 2)) + 1 ≥ 1` satisfies
   `Collatz.step n = clOdd n + 2 * oddCarry n` and `Collatz.iter 2 n = clStep n + oddCarry n`,
   with `oddCarry n = 1 ↔ (n &&& (n / 2)) = 0` (no adjacent `1`-bits).
2. **Exact Bit-Length / MSB-Carry Conservation Law (`collatz_bitLen_msb_carry_conservation`):**
   For every `n ≥ 1` and `T : ℕ`,
   `bitLen (Collatz.iter T n) + evenCount T n = bitLen n + oddCount T n + msbCarryCount T n`,
   forcing `bitLen (Collatz.iter T n) ≤ bitLen n + msbCarryCount T n + 1`.
3. **Two-Step MSB-Carry Forcing & Universal `1/3` MSB-Carry Rate (`collatz_universal_msb_carry_rate`):**
   Two consecutive odd steps without an extra even step cannot both avoid MSB carry; a 4-state
   potential proves `oddCount T n + bitLen (Collatz.iter T n) ≤ 3 * msbCarryCount T n + bitLen n + 2`
   for EVERY `n ≥ 1` and `T : ℕ`.
4. **Divergent-Orbit Carry-Forcing (`collatz_divergent_msb_carry_forcing`, `collatz_every_orbit_hits_msb_carry`):**
   Every orbit hits an MSB-carry step; every divergent orbit has unbounded MSB-carry steps, at least
   `1/3` MSB-carry odd-step density at every record peak, and every MSB-carry step on a divergent
   orbit has `oddCarry x ≥ 3` (adjacent `1`-bits).
5. **Nontrivial Cycle Carry-Obstruction (`collatz_cycle_msb_carry_exact`, `collatz_nontrivial_cycle_carry_obstruction`):**
   On any cycle `Collatz.iter T n = n` (`n ≥ 1, T ≥ 1`): `msbCarryCount T n = evenCount T n - oddCount T n`
   and `31 * oddCount T n < 53 * msbCarryCount T n` (`> 58.49%` MSB-carry odd steps, zero-MSB-carry
   cycles impossible). On any **nontrivial** cycle (avoiding `1`), every MSB-carry step must have
   adjacent `1`-bits (`oddCarry x ≥ 3`), eliminating all sparse/minimal-carry nontrivial cycles and
   forcing `31 * oddCount T n < 53 * nonSparseOddCount T n` and `115 * oddCount T n < 53 * totalOddCarry T n`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier

open Polynomial
open Collatz

/-!
===============================================================================
SECTION 1: `𝔽_2[t]` POLYNOMIAL HELPERS, CARRY-FREE COLLATZ & BIT-VECTOR ISOMORPHISM
===============================================================================
-/

section FunctionFieldCore

/-- Characteristic-2 cancellation in `Polynomial (ZMod 2)`. -/
lemma poly_add_self (f : Polynomial (ZMod 2)) : f + f = 0 :=
  CharTwo.add_self_eq_zero f

lemma poly_add_cancel_left (f g : Polynomial (ZMod 2)) : f + (f + g) = g := by
  rw [← add_assoc, poly_add_self, zero_add]

lemma poly_add_cancel_right (f g : Polynomial (ZMod 2)) : (f + g) + g = f := by
  rw [add_assoc, poly_add_self, add_zero]

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma zmod2_ne_zero_iff (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  fin_cases c
  · exact ⟨fun h => absurd rfl h, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ h => by cases h⟩

lemma zmod2_add_self (c : ZMod 2) : c + c = 0 :=
  CharTwo.add_self_eq_zero c

lemma poly_mul_X_cancel {p q : Polynomial (ZMod 2)} (h : X * p = X * q) : p = q := by
  ext n
  have := congrArg (fun r => r.coeff (n + 1)) h
  simpa [coeff_X_mul] using this

lemma poly_mul_X_pow_cancel {S : ℕ} {p q : Polynomial (ZMod 2)} (h : X ^ S * p = X ^ S * q) :
    p = q := by
  ext n
  have := congrArg (fun r => r.coeff (n + S)) h
  simpa [coeff_X_pow_mul'] using this

lemma X_dvd_iff_coeff_zero (f : Polynomial (ZMod 2)) : X ∣ f ↔ f.coeff 0 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · intro h0
    refine ⟨f.divX, ?_⟩
    have h := X_mul_divX_add f
    rw [h0, map_zero, add_zero] at h
    exact h.symm

/-- General carry-free compressed Collatz step on `Polynomial (ZMod 2)` with multiplier `a`
and odd-step constant `b`. -/
noncomputable def ffStepAB (a b f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  if f.coeff 0 = 0 then f.divX else (a * f + b).divX

/-- `k`-fold iteration of `ffStepAB a b`. -/
noncomputable def ffIterAB (a b : Polynomial (ZMod 2)) : ℕ → Polynomial (ZMod 2) → Polynomial (ZMod 2)
  | 0, f => f
  | k + 1, f => ffIterAB a b k (ffStepAB a b f)

/-- Exact carry-free `3n + 1` map on `Polynomial (ZMod 2)`:
`f / X` if `X ∣ f`, else `((X + 1) * f + 1) / X`. -/
noncomputable def ffStep (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffStepAB (X + 1) 1 f

/-- `k`-fold iteration of `ffStep`. -/
noncomputable def ffIter (k : ℕ) (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffIterAB (X + 1) 1 k f

/-- Carry-free `3n + b` map on `Polynomial (ZMod 2)`. -/
noncomputable def ffStepB (b f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffStepAB (X + 1) b f

/-- `k`-fold iteration of `ffStepB b`. -/
noncomputable def ffIterB (b : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffIterAB (X + 1) b k f

/-- Carry-free `5n + 1` map on `Polynomial (ZMod 2)`:
`f / X` if `X ∣ f`, else `((X ^ 2 + 1) * f + 1) / X`. -/
noncomputable def ffStep5 (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffStepAB (X ^ 2 + 1) 1 f

/-- `k`-fold iteration of `ffStep5`. -/
noncomputable def ffIter5 (k : ℕ) (f : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  ffIterAB (X ^ 2 + 1) 1 k f

lemma ffIterAB_add (a b : Polynomial (ZMod 2)) (k m : ℕ) (f : Polynomial (ZMod 2)) :
    ffIterAB a b (k + m) f = ffIterAB a b m (ffIterAB a b k f) := by
  induction k generalizing f with
  | zero => simp [ffIterAB]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (ffStepAB a b f)

lemma ffIterAB_succ_right (a b : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) :
    ffIterAB a b (k + 1) f = ffStepAB a b (ffIterAB a b k f) := by
  rw [ffIterAB_add]
  rfl

lemma ffIter_add (k m : ℕ) (f : Polynomial (ZMod 2)) :
    ffIter (k + m) f = ffIter m (ffIter k f) :=
  ffIterAB_add (X + 1) 1 k m f

lemma ffIter_succ_left (k : ℕ) (f : Polynomial (ZMod 2)) :
    ffIter (k + 1) f = ffIter k (ffStep f) := rfl

lemma ffIter_succ_right (k : ℕ) (f : Polynomial (ZMod 2)) :
    ffIter (k + 1) f = ffStep (ffIter k f) :=
  ffIterAB_succ_right (X + 1) 1 k f

lemma ffIter_zero (f : Polynomial (ZMod 2)) : ffIter 0 f = f := rfl

lemma ffIter5_add (k m : ℕ) (f : Polynomial (ZMod 2)) :
    ffIter5 (k + m) f = ffIter5 m (ffIter5 k f) :=
  ffIterAB_add (X ^ 2 + 1) 1 k m f

/-- Exact divisibility by `X` of the odd-branch numerator `a * f + b` when `a(0) = b(0) = f(0) = 1`. -/
theorem X_mul_ffStepAB (a b f : Polynomial (ZMod 2))
    (ha : a.coeff 0 = 1) (hb : b.coeff 0 = 1) :
    X * ffStepAB a b f = if f.coeff 0 = 0 then f else a * f + b := by
  unfold ffStepAB
  split_ifs with h0
  · have h := X_mul_divX_add f
    rw [h0, map_zero, add_zero] at h
    exact h
  · have hf1 : f.coeff 0 = 1 := (zmod2_ne_zero_iff _).mp h0
    have hnum0 : (a * f + b).coeff 0 = 0 := by
      simp [Polynomial.mul_coeff_zero, ha, hb, hf1]
      exact zmod2_add_self 1
    have h := X_mul_divX_add (a * f + b)
    rw [hnum0, map_zero, add_zero] at h
    exact h

/-- Simplified odd-step formula for carry-free `3n + 1`: `ffStep f = f + f.divX` when `f.coeff 0 ≠ 0`. -/
theorem ffStep_odd_eq_add_divX {f : Polynomial (ZMod 2)} (h0 : f.coeff 0 ≠ 0) :
    ffStep f = f + f.divX := by
  unfold ffStep ffStepAB
  simp only [h0, ↓reduceIte]
  ext n
  simp [coeff_divX, add_mul, coeff_X_mul, coeff_one]

/-- Exact `f + 1` transformation on odd steps of `ffStep`:
`ffStep f + 1 = (X + 1) * (f + 1).divX`. -/
theorem ffStep_odd_add_one {f : Polynomial (ZMod 2)} (h0 : f.coeff 0 ≠ 0) :
    ffStep f + 1 = (X + 1) * (f + 1).divX := by
  have hf1 : f.coeff 0 = 1 := (zmod2_ne_zero_iff _).mp h0
  have h1 : X * (ffStep f + 1) = (X + 1) * (f + 1) := by
    rw [mul_add, mul_one]
    have hx := X_mul_ffStepAB (X + 1) 1 f (by simp) (by simp)
    change X * ffStep f = if f.coeff 0 = 0 then f else (X + 1) * f + 1 at hx
    simp only [h0, ↓reduceIte] at hx
    rw [hx]
    ring
  have h2 : X * (f + 1).divX = f + 1 := by
    have h := X_mul_divX_add (f + 1)
    have h0' : (f + 1).coeff 0 = 0 := by
      simp [hf1, zmod2_add_self]
    rw [h0', map_zero, add_zero] at h
    exact h
  have h3 : X * (ffStep f + 1) = X * ((X + 1) * (f + 1).divX) := by
    calc
      X * (ffStep f + 1) = (X + 1) * (f + 1) := h1
      _ = (X + 1) * (X * (f + 1).divX) := by rw [h2]
      _ = X * ((X + 1) * (f + 1).divX) := by ring
  exact poly_mul_X_cancel h3

/-- Bit-vector encoding of `ℕ` as `Polynomial (ZMod 2)`: bit `i` of `n` is the coefficient of `X ^ i`. -/
noncomputable def natToF2Poly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 => C (((n + 1) % 2 : ℕ) : ZMod 2) + X * natToF2Poly ((n + 1) / 2)
termination_by n => n

lemma natToF2Poly_zero : natToF2Poly 0 = 0 := by simp [natToF2Poly]

lemma natToF2Poly_eq (n : ℕ) :
    natToF2Poly n = C ((n % 2 : ℕ) : ZMod 2) + X * natToF2Poly (n / 2) := by
  cases n with
  | zero => simp [natToF2Poly]
  | succ m => rw [natToF2Poly]

lemma natToF2Poly_one : natToF2Poly 1 = 1 := by
  rw [natToF2Poly_eq 1]
  simp [natToF2Poly_zero]

lemma natToF2Poly_coeff_zero (n : ℕ) :
    (natToF2Poly n).coeff 0 = ((n % 2 : ℕ) : ZMod 2) := by
  rw [natToF2Poly_eq]
  simp

lemma natToF2Poly_divX (n : ℕ) :
    (natToF2Poly n).divX = natToF2Poly (n / 2) := by
  rw [natToF2Poly_eq]
  ext k
  simp [coeff_divX, coeff_X_mul]

lemma natToF2Poly_coeff (n i : ℕ) :
    (natToF2Poly n).coeff i = if n.testBit i then 1 else 0 := by
  induction i generalizing n with
  | zero =>
    rw [natToF2Poly_coeff_zero, Nat.testBit_zero]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  | succ i ih =>
    rw [← coeff_divX, natToF2Poly_divX, ih, Nat.testBit_succ]

lemma natToF2Poly_two_mul (n : ℕ) :
    natToF2Poly (2 * n) = X * natToF2Poly n := by
  rw [natToF2Poly_eq]
  simp [Nat.mul_div_cancel_left n (by decide : 0 < 2)]

lemma natToF2Poly_xor (a b : ℕ) :
    natToF2Poly (a ^^^ b) = natToF2Poly a + natToF2Poly b := by
  ext i
  rw [coeff_add, natToF2Poly_coeff, natToF2Poly_coeff, natToF2Poly_coeff, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem natToF2Poly_injective : Function.Injective natToF2Poly := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have hc : (natToF2Poly a).coeff i = (natToF2Poly b).coeff i := by rw [h]
  rw [natToF2Poly_coeff, natToF2Poly_coeff] at hc
  cases ha : a.testBit i <;> cases hb : b.testBit i
  · rfl
  · simp [ha, hb] at hc
  · simp [ha, hb] at hc
  · rfl

/-- Inverse decoding from `Polynomial (ZMod 2)` back to `ℕ`. -/
noncomputable def f2PolyToNat (f : Polynomial (ZMod 2)) : ℕ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), if f.coeff i = 0 then 0 else 2 ^ i

lemma f2PolyToNat_testBit_aux (f : Polynomial (ZMod 2)) (m i : ℕ) :
    (∑ j ∈ Finset.range m, if f.coeff j = 0 then 0 else 2 ^ j).testBit i =
      (decide (i < m) && decide (f.coeff i ≠ 0)) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt : (∑ j ∈ Finset.range m, if f.coeff j = 0 then 0 else 2 ^ j) < 2 ^ m := by
      clear ih i
      induction m with
      | zero => simp
      | succ m ih2 =>
        rw [Finset.sum_range_succ, pow_succ]
        split_ifs <;> omega
    by_cases hfm : f.coeff m = 0
    · simp only [hfm, ↓reduceIte, add_zero, ih]
      by_cases him : i = m
      · subst him; simp [hfm]
      · have hiff : (i < m + 1) ↔ (i < m) := by omega
        simp [hiff]
    · simp only [hfm, ↓reduceIte]
      have hdisj :
          (∑ j ∈ Finset.range m, if f.coeff j = 0 then 0 else 2 ^ j) + 2 ^ m =
            (∑ j ∈ Finset.range m, if f.coeff j = 0 then 0 else 2 ^ j) ||| 2 ^ m := by
        set s := ∑ j ∈ Finset.range m, if f.coeff j = 0 then 0 else 2 ^ j
        rw [Nat.add_comm, Nat.or_comm]
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hkm : k < m
        · have hne : m ≠ k := by omega
          have hdiv : (2 ^ m + s) % 2 ^ m = s := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          have htb : (2 ^ m + s).testBit k = s.testBit k := by
            have h1 := Nat.testBit_mod_two_pow (2 ^ m + s) m k
            simp only [hdiv, hkm, decide_true, Bool.true_and] at h1
            exact h1.symm
          simp [htb, hne]
        · have hge : m ≤ k := by omega
          have h0 : s.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge))
          rw [h0, Bool.or_false]
          by_cases hkeq : k = m
          · rw [hkeq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_div_left _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlt]
            simp
          · have hkgt : m < k := by omega
            have hlt2 : 2 ^ m + s < 2 ^ k := by
              have h2 : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ] at h2
              omega
            have hne : m ≠ k := by omega
            simp [Nat.testBit_lt_two_pow hlt2, hne]
      rw [hdisj, Nat.testBit_or, ih, Nat.testBit_two_pow]
      by_cases him : i = m
      · subst him; simp [hfm]
      · have hne : m ≠ i := by omega
        have hiff : (i < m + 1) ↔ (i < m) := by omega
        simp [hne, hiff]

theorem natToF2Poly_f2PolyToNat (f : Polynomial (ZMod 2)) :
    natToF2Poly (f2PolyToNat f) = f := by
  ext i
  rw [natToF2Poly_coeff, f2PolyToNat, f2PolyToNat_testBit_aux]
  by_cases hi : i < f.natDegree + 1
  · by_cases h0 : f.coeff i = 0
    · simp [hi, h0]
    · have h1 : f.coeff i = 1 := (zmod2_ne_zero_iff _).mp h0
      simp [hi, h1]
  · have h0 : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hi, h0]

theorem f2PolyToNat_natToF2Poly (n : ℕ) :
    f2PolyToNat (natToF2Poly n) = n :=
  natToF2Poly_injective (natToF2Poly_f2PolyToNat (natToF2Poly n))

/-- Exact `Equiv` between `ℕ` and `Polynomial (ZMod 2)`. -/
noncomputable def natEquivF2Poly : ℕ ≃ Polynomial (ZMod 2) where
  toFun := natToF2Poly
  invFun := f2PolyToNat
  left_inv := f2PolyToNat_natToF2Poly
  right_inv := natToF2Poly_f2PolyToNat

lemma natToF2Poly_eq_zero_iff (n : ℕ) : natToF2Poly n = 0 ↔ n = 0 := by
  constructor
  · intro h
    exact natToF2Poly_injective (by simpa [natToF2Poly_zero] using h)
  · rintro rfl
    exact natToF2Poly_zero

lemma natToF2Poly_natDegree_lt_of_lt {n k : ℕ} (hn : n < 2 ^ k) (hk : 0 < k) :
    (natToF2Poly n).natDegree < k := by
  by_cases hn0 : n = 0
  · subst hn0; simpa [natToF2Poly_zero] using hk
  · rw [Polynomial.natDegree_lt_iff_degree_lt (by rwa [ne_eq, natToF2Poly_eq_zero_iff])]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [natToF2Poly_coeff]
    have hlt : n < 2 ^ m := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hm)
    simp [Nat.testBit_lt_two_pow hlt]

lemma natToF2Poly_natDegree {n : ℕ} (hn : 0 < n) :
    (natToF2Poly n).natDegree = Nat.log 2 n := by
  have hne : natToF2Poly n ≠ 0 := by
    rw [ne_eq, natToF2Poly_eq_zero_iff]; omega
  apply le_antisymm
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hdeg := natToF2Poly_natDegree_lt_of_lt hlt (Nat.succ_pos _)
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [natToF2Poly_coeff]
    have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have htb : n.testBit (Nat.log 2 n) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hq : n / 2 ^ Nat.log 2 n = 1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using hge
        · simpa [pow_succ, mul_comm] using hlt
      simp [hq]
    simp [htb]

/-- Carry-free odd step on `ℕ`: `clOdd n = (n ^^^ (2 * n)) ^^^ 1`. -/
def clOdd (n : ℕ) : ℕ :=
  (n ^^^ (2 * n)) ^^^ 1

/-- Carry-free compressed `3n + 1` map on `ℕ`. -/
def clStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else clOdd n / 2

/-- `k`-fold iteration of `clStep`. -/
def clIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => clIter k (clStep n)

/-- Carry-free compressed `3n + b` map on `ℕ` (for odd `b`). -/
def clStepB (b n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n ^^^ (2 * n)) ^^^ b) / 2

/-- `k`-fold iteration of `clStepB b`. -/
def clIterB (b : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => clIterB b k (clStepB b n)

/-- Carry-free compressed `5n + 1` map on `ℕ`: `((n ^^^ (4 * n)) ^^^ 1) / 2` on odd `n`. -/
def clStep5 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n ^^^ (4 * n)) ^^^ 1) / 2

/-- `k`-fold iteration of `clStep5`. -/
def clIter5 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => clIter5 k (clStep5 n)

/-- On odd `n`, `clOdd n = 2 * (n ^^^ (n / 2))`. -/
theorem clOdd_eq_two_mul_xor_div2 {n : ℕ} (hn : n % 2 = 1) :
    clOdd n = 2 * (n ^^^ (n / 2)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold clOdd
  cases i with
  | zero =>
    have h0 : n.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hn]
    have h2 : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
    have h1 : (1 : ℕ).testBit 0 = true := by decide
    have hr : (2 * (n ^^^ (n / 2))).testBit 0 = false := by rw [Nat.testBit_zero]; simp
    rw [Nat.testBit_xor, Nat.testBit_xor, h0, h2, h1, hr]
    decide
  | succ i =>
    have h1 : (1 : ℕ).testBit (i + 1) = false := by
      exact Nat.testBit_lt_two_pow (by
        have : 2 ≤ 2 ^ (i + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
    have h2 : (2 * n).testBit (i + 1) = n.testBit i := by
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
    have h3 : (2 * (n ^^^ (n / 2))).testBit (i + 1) = (n ^^^ (n / 2)).testBit i := by
      rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h4 : n.testBit (i + 1) = (n / 2).testBit i := by
      rw [Nat.testBit_succ]
    simp [Nat.testBit_xor, h1, h2, h3, h4, Bool.xor_comm]

/-- On odd `n`, `clStep n = n ^^^ (n / 2)`. -/
theorem clStep_odd_eq_xor_div2 {n : ℕ} (hn : n % 2 = 1) :
    clStep n = n ^^^ (n / 2) := by
  unfold clStep
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, clOdd_eq_two_mul_xor_div2 hn,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Exact equivariance between `clStepB b` on `ℕ` and `ffStepB (natToF2Poly b)` on `𝔽_2[t]`. -/
theorem natToF2Poly_clStepB (b n : ℕ) :
    natToF2Poly (clStepB b n) = ffStepB (natToF2Poly b) (natToF2Poly n) := by
  unfold clStepB ffStepB ffStepAB
  by_cases h0 : n % 2 = 0
  · have hc0 : (natToF2Poly n).coeff 0 = 0 := by rw [natToF2Poly_coeff_zero, h0]; simp
    simp only [h0, hc0, ↓reduceIte, natToF2Poly_divX]
  · have h1 : n % 2 = 1 := by omega
    have hc1 : (natToF2Poly n).coeff 0 ≠ 0 := by rw [natToF2Poly_coeff_zero, h1]; decide
    simp only [h0, hc1, ↓reduceIte]
    rw [← natToF2Poly_divX, natToF2Poly_xor, natToF2Poly_xor, natToF2Poly_two_mul]
    congr 1
    ring

/-- Exact equivariance between `clStep` on `ℕ` and `ffStep` on `𝔽_2[t]`. -/
theorem natToF2Poly_clStep (n : ℕ) :
    natToF2Poly (clStep n) = ffStep (natToF2Poly n) := by
  have h := natToF2Poly_clStepB 1 n
  simpa [clStep, clOdd, clStepB, ffStep, ffStepB, natToF2Poly_one] using h

/-- Exact equivariance of iterates between `clIter` and `ffIter`. -/
theorem natToF2Poly_clIter (k n : ℕ) :
    natToF2Poly (clIter k n) = ffIter k (natToF2Poly n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simpa [clIter, ffIter, ffIterAB, ffStep, natToF2Poly_clStep] using ih (clStep n)

/-- Exact equivariance of iterates between `clIterB b` and `ffIterB (natToF2Poly b)`. -/
theorem natToF2Poly_clIterB (b k n : ℕ) :
    natToF2Poly (clIterB b k n) = ffIterB (natToF2Poly b) k (natToF2Poly n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simpa [clIterB, ffIterB, ffIterAB, ffStepB, natToF2Poly_clStepB] using ih (clStepB b n)

/-- Exact equivariance between `clStep5` on `ℕ` and `ffStep5` on `𝔽_2[t]`. -/
theorem natToF2Poly_clStep5 (n : ℕ) :
    natToF2Poly (clStep5 n) = ffStep5 (natToF2Poly n) := by
  unfold clStep5 ffStep5 ffStepAB
  by_cases h0 : n % 2 = 0
  · have hc0 : (natToF2Poly n).coeff 0 = 0 := by rw [natToF2Poly_coeff_zero, h0]; simp
    simp only [h0, hc0, ↓reduceIte, natToF2Poly_divX]
  · have h1 : n % 2 = 1 := by omega
    have hc1 : (natToF2Poly n).coeff 0 ≠ 0 := by rw [natToF2Poly_coeff_zero, h1]; decide
    simp only [h0, hc1, ↓reduceIte]
    rw [← natToF2Poly_divX, natToF2Poly_xor, natToF2Poly_xor, natToF2Poly_one]
    have h4 : natToF2Poly (4 * n) = X ^ 2 * natToF2Poly n := by
      have : 4 * n = 2 * (2 * n) := by ring
      rw [this, natToF2Poly_two_mul, natToF2Poly_two_mul]
      ring
    rw [h4]
    congr 1
    ring

/-- Exact equivariance of iterates between `clIter5` and `ffIter5`. -/
theorem natToF2Poly_clIter5 (k n : ℕ) :
    natToF2Poly (clIter5 k n) = ffIter5 k (natToF2Poly n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simpa [clIter5, ffIter5, ffIterAB, ffStep5, natToF2Poly_clStep5] using ih (clStep5 n)

/-- Flagship isomorphism theorem: `(ℕ, clStep)` and `(Polynomial (ZMod 2), ffStep)` are
conjugate via `natEquivF2Poly`. -/
theorem ffStep_bitvector_isomorphism :
    (∀ n, natEquivF2Poly (clStep n) = ffStep (natEquivF2Poly n)) ∧
    (∀ f, natEquivF2Poly.symm (ffStep f) = clStep (natEquivF2Poly.symm f)) := by
  refine ⟨natToF2Poly_clStep, fun f => ?_⟩
  apply natEquivF2Poly.injective
  simp [natEquivF2Poly, natToF2Poly_clStep, natToF2Poly_f2PolyToNat]

end FunctionFieldCore

/-!
===============================================================================
SECTION 2: GLOBAL DYNAMICS OF CARRY-FREE `3n + 1`, FULL `𝔽_2[t]` COLLATZ THEOREM,
EXACT `X`-ADIC PARITY BIJECTION & BÖHM–SONTACCHI POLYNOMIAL CYCLE EQUATION
===============================================================================
-/

section FunctionFieldDynamics

/-- Every step of `ffStep` has non-increasing degree: `(ffStep f).natDegree ≤ f.natDegree`. -/
theorem ffStep_natDegree_le (f : Polynomial (ZMod 2)) :
    (ffStep f).natDegree ≤ f.natDegree := by
  by_cases h0 : f.coeff 0 = 0
  · simp [ffStep, ffStepAB, h0, natDegree_divX_le]
  · rw [ffStep_odd_eq_add_divX h0]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le le_rfl natDegree_divX_le)

/-- On an odd polynomial `f`, `ffStep` preserves `natDegree` exactly and stays nonzero. -/
theorem ffStep_odd_natDegree_eq {f : Polynomial (ZMod 2)} (h0 : f.coeff 0 ≠ 0) :
    (ffStep f).natDegree = f.natDegree ∧ ffStep f ≠ 0 := by
  rw [ffStep_odd_eq_add_divX h0]
  have hf0 : f ≠ 0 := by
    intro h; rw [h, coeff_zero] at h0; exact h0 rfl
  have hle : (f + f.divX).natDegree ≤ f.natDegree :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le le_rfl natDegree_divX_le)
  have htop : (f + f.divX).coeff f.natDegree ≠ 0 := by
    rw [coeff_add, coeff_divX]
    have hhi : f.coeff (f.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [hhi, add_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hne : f + f.divX ≠ 0 := by
    intro h; rw [h, coeff_zero] at htop; exact htop rfl
  exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero htop), hne⟩

/-- On a nonzero even polynomial `f`, `ffStep f` strictly drops `natDegree` by `1` and stays nonzero. -/
theorem ffStep_even_natDegree_lt {f : Polynomial (ZMod 2)} (hf : f ≠ 0) (h0 : f.coeff 0 = 0) :
    (ffStep f).natDegree = f.natDegree - 1 ∧ (ffStep f).natDegree < f.natDegree ∧ ffStep f ≠ 0 := by
  have heq : ffStep f = f.divX := by simp [ffStep, ffStepAB, h0]
  rw [heq]
  have hdeg_pos : 0 < f.natDegree := by
    by_contra hle
    have hzero : f.natDegree = 0 := by omega
    have hC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hzero
    rw [h0, map_zero] at hC
    exact hf hC
  have hne : f.divX ≠ 0 := by
    intro hdiv
    have hx := X_mul_divX_add f
    rw [hdiv, mul_zero, zero_add, h0, map_zero] at hx
    exact hf hx.symm
  refine ⟨natDegree_divX_eq_natDegree_tsub_one, ?_, hne⟩
  rw [natDegree_divX_eq_natDegree_tsub_one]
  omega

/-- Every iterate of `ffStep` preserves the degree ceiling `(ffIter k f).natDegree ≤ f.natDegree`. -/
theorem ffIter_natDegree_le (k : ℕ) (f : Polynomial (ZMod 2)) :
    (ffIter k f).natDegree ≤ f.natDegree := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (ih (ffStep f)) (ffStep_natDegree_le f)

/-- Helper: any sequence confined to polynomials of degree `≤ D` is eventually repeating. -/
theorem eventually_repeating_of_natDegree_le
    (iterF : ℕ → Polynomial (ZMod 2) → Polynomial (ZMod 2))
    (f : Polynomial (ZMod 2)) (D : ℕ)
    (hbound : ∀ k, (iterF k f).natDegree ≤ D) :
    ∃ i j, i < j ∧ iterF i f = iterF j f := by
  have hsub : ∀ (g : Polynomial (ZMod 2)) (m : ℕ),
      (∑ i ∈ Finset.range m, if g.coeff i = 0 then 0 else 2 ^ i) < 2 ^ m := by
    intro g m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      split_ifs <;> omega
  let enc : Fin (2 ^ (D + 1) + 1) → Fin (2 ^ (D + 1)) := fun t =>
    ⟨f2PolyToNat (iterF t.val f), by
      have hdeg := hbound t.val
      unfold f2PolyToNat
      have h1 := hsub (iterF t.val f) ((iterF t.val f).natDegree + 1)
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hnotinj : ¬ Function.Injective enc := by
    intro hinj
    have hcard := Fintype.card_le_of_injective enc hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  have hval : f2PolyToNat (iterF a.val f) = f2PolyToNat (iterF b.val f) :=
    congrArg Fin.val hab
  have heq : iterF a.val f = iterF b.val f := by
    have := congrArg natToF2Poly hval
    simpa [natToF2Poly_f2PolyToNat] using this
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact ⟨a.val, b.val, hlt, heq⟩
  · exact ⟨b.val, a.val, hgt, heq.symm⟩

/-- **Zero Divergent Orbits in `𝔽_2[t]`:** Every orbit of `ffStep` has non-increasing degree
and is eventually periodic. -/
theorem ff_no_divergent_orbit (f : Polynomial (ZMod 2)) :
    (∀ k, (ffIter k f).natDegree ≤ f.natDegree) ∧
    (∃ i j, i < j ∧ ffIter i f = ffIter j f) := by
  refine ⟨fun k => ffIter_natDegree_le k f, ?_⟩
  exact eventually_repeating_of_natDegree_le ffIter f f.natDegree
    (fun k => ffIter_natDegree_le k f)

/-- Core odd-run countdown lemma: if `f.coeff 0 = 1` and the lowest nonzero coefficient of `f + 1`
is at position `m ≥ 1`, then after `m` steps `ffIter m f` is even of the same degree. -/
private lemma ffIter_odd_countdown :
    ∀ (m : ℕ), 1 ≤ m → ∀ (f : Polynomial (ZMod 2)),
      f.coeff 0 = 1 →
      (∀ j < m, (f + 1).coeff j = 0) →
      (f + 1).coeff m ≠ 0 →
      (ffIter m f).coeff 0 = 0 ∧
      (ffIter m f).natDegree = f.natDegree ∧
      ffIter m f ≠ 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro f hf0 hlow htop
    have hf0_ne : f.coeff 0 ≠ 0 := by rw [hf0]; decide
    have hdeg_ne := ffStep_odd_natDegree_eq hf0_ne
    have htr := ffStep_odd_add_one hf0_ne
    cases m with
    | zero =>
      -- m + 1 = 1: after 1 step, coeff 0 becomes 0
      have hc0 : (ffStep f + 1).coeff 0 ≠ 0 := by
        rw [htr]
        have : ((X + 1) * (f + 1).divX).coeff 0 = (f + 1).coeff 1 := by
          rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, zero_add, coeff_divX]
        rw [this]
        exact htop
      have hstep0 : (ffStep f).coeff 0 = 0 := by
        rw [coeff_add, coeff_one] at hc0
        simp only [↓reduceIte] at hc0
        rcases zmod2_eq_zero_or_one ((ffStep f).coeff 0) with h | h
        · exact h
        · exfalso; rw [h, zmod2_add_self] at hc0; exact hc0 rfl
      exact ⟨hstep0, hdeg_ne.1, hdeg_ne.2⟩
    | succ m' =>
      -- m + 1 = m' + 2 >= 2: after 1 step, coeff 0 is still 1 and lowest nonzero coeff shifts to m' + 1
      have hcoeff_shift : ∀ k, (ffStep f + 1).coeff k =
          if k = 0 then (f + 1).coeff 1 else (f + 1).coeff k + (f + 1).coeff (k + 1) := by
        intro k
        rw [htr, add_mul, one_mul, coeff_add]
        cases k with
        | zero => simp [coeff_divX]
        | succ k => simp [coeff_X_mul, coeff_divX]
      have hlow' : ∀ j < m' + 1, (ffStep f + 1).coeff j = 0 := by
        intro j hj
        rw [hcoeff_shift]
        split_ifs with hj0
        · exact hlow 1 (by omega)
        · rw [hlow j (by omega), hlow (j + 1) (by omega), add_zero]
      have htop' : (ffStep f + 1).coeff (m' + 1) ≠ 0 := by
        rw [hcoeff_shift]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [hlow (m' + 1) (by omega), zero_add]
        exact htop
      have hf1_0 : (ffStep f).coeff 0 = 1 := by
        have h0' := hlow' 0 (Nat.succ_pos m')
        rw [coeff_add, coeff_one] at h0'
        simp only [↓reduceIte] at h0'
        rcases zmod2_eq_zero_or_one ((ffStep f).coeff 0) with h | h
        · rw [h, zero_add] at h0'; exact absurd h0' (by decide)
        · exact h
      have hrec := ih (Nat.succ_pos m') (ffStep f) hf1_0 hlow' htop'
      rw [ffIter_succ_left]
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      rw [hrec.2.1, hdeg_ne.1]

/-- **Complete Polynomial Collatz Conjecture in `𝔽_2[t]` (Hicks–Mullen–Yucas–Zavislak 2008):**
Every nonzero `f : Polynomial (ZMod 2)` reaches `1` under `ffStep` in at most
`f.natDegree * (f.natDegree + 3) / 2` steps. -/
theorem ff_collatz_conjecture (f : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    ∃ k ≤ f.natDegree * (f.natDegree + 3) / 2, ffIter k f = 1 := by
  suffices h : ∀ d : ℕ, ∀ f : Polynomial (ZMod 2), f ≠ 0 → f.natDegree = d →
      ∃ k ≤ d * (d + 3) / 2, ffIter k f = 1 by
    exact h f.natDegree f hf rfl
  intro d
  induction d with
  | zero =>
    intro f hf hdeg
    have hC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc1 : f.coeff 0 = 1 := by
      rcases zmod2_eq_zero_or_one (f.coeff 0) with h0 | h1
      · exfalso; rw [h0, map_zero] at hC; exact hf hC
      · exact h1
    rw [hc1, map_one] at hC
    exact ⟨0, by simp, hC⟩
  | succ d ih =>
    intro f hf hdeg
    by_cases h0 : f.coeff 0 = 0
    · -- Even step drops degree immediately in 1 step
      have hdrop := ffStep_even_natDegree_lt hf h0
      have hdeg' : (ffStep f).natDegree = d := by omega
      rcases ih (ffStep f) hdrop.2.2 hdeg' with ⟨k, hk, hreach⟩
      refine ⟨k + 1, ?_, hreach⟩
      have h1 : (d + 1) * (d + 1 + 3) = d * (d + 3) + 2 * (d + 2) := by ring
      omega
    · -- Odd step: f + 1 ≠ 0 because deg f = d + 1 > 0
      have hf1 : f.coeff 0 = 1 := (zmod2_ne_zero_iff _).mp h0
      have hg_ne : f + 1 ≠ 0 := by
        intro hzero
        have hfeq : f = 1 := by
          have := congrArg (· + 1) hzero
          simpa [poly_add_cancel_right] using this
        rw [hfeq, natDegree_one] at hdeg
        omega
      have hex : ∃ i, (f + 1).coeff i ≠ 0 := by
        refine ⟨(f + 1).natDegree, Polynomial.leadingCoeff_ne_zero.mpr hg_ne⟩
      classical
      let m := Nat.find hex
      have hm_spec : (f + 1).coeff m ≠ 0 := Nat.find_spec hex
      have hm_low : ∀ j < m, (f + 1).coeff j = 0 := fun j hj =>
        by_contra (fun hne => Nat.find_min hex hj hne)
      have hm_pos : 1 ≤ m := by
        by_contra hle
        have hm0 : m = 0 := by omega
        rw [hm0, coeff_add, coeff_one] at hm_spec
        simp only [↓reduceIte, hf1, zmod2_add_self] at hm_spec
        exact hm_spec rfl
      have hm_le : m ≤ d + 1 := by
        have hdeg_g : (f + 1).natDegree ≤ d + 1 := by
          calc (f + 1).natDegree ≤ max f.natDegree (1 : Polynomial (ZMod 2)).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ = d + 1 := by simp [hdeg]
        have hle_deg : m ≤ (f + 1).natDegree := Polynomial.le_natDegree_of_ne_zero hm_spec
        omega
      have hcd := ffIter_odd_countdown m hm_pos f hf1 hm_low hm_spec
      have hdrop := ffStep_even_natDegree_lt hcd.2.2 hcd.1
      have hdeg' : (ffIter (m + 1) f).natDegree = d := by
        rw [ffIter_succ_right]
        omega
      have hne' : ffIter (m + 1) f ≠ 0 := by
        rw [ffIter_succ_right]
        exact hdrop.2.2
      rcases ih (ffIter (m + 1) f) hne' hdeg' with ⟨k, hk, hreach⟩
      refine ⟨m + 1 + k, ?_, ?_⟩
      · have h1 : (d + 1) * (d + 1 + 3) = d * (d + 3) + 2 * (d + 2) := by ring
        omega
      · rw [ffIter_add, hreach]

/-- Corollary: `ffStep` has **ZERO nontrivial cycles** (`f = 1` is the unique nonzero periodic point). -/
theorem ff_no_nontrivial_cycle {f : Polynomial (ZMod 2)} {k : ℕ}
    (hf : f ≠ 0) (hk : 1 ≤ k) (hcyc : ffIter k f = f) : f = 1 := by
  have hfix1 : ∀ t, ffIter t 1 = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : ffStep 1 = 1 := by
        rw [ffStep_odd_eq_add_divX (by simp)]
        simp [divX_one]
      rw [ffIter_succ_left, h1, ih]
  rcases ff_collatz_conjecture f hf with ⟨m, _, hm⟩
  -- Pick multiple of k exceeding m
  have hper : ∀ q, ffIter (q * k) f = f := by
    intro q
    induction q with
    | zero => simp [ffIter_zero]
    | succ q ih =>
      rw [Nat.succ_mul, ffIter_add, ih, hcyc]
  have hle : m ≤ m * k := Nat.le_mul_of_pos_right m (by omega)
  have hsplit : ffIter (m * k) f = ffIter (m * k - m) (ffIter m f) := by
    rw [← ffIter_add, Nat.add_sub_cancel' hle]
  rw [hper m, hm, hfix1] at hsplit
  exact hsplit

/-!
### Exact `X`-Adic Parity-Vector Bijection & Polynomial Böhm–Sontacchi Equation for `ffStepAB a b`
-/

/-- The `k`-step parity vector of `ffStepAB a b` starting from `f`. -/
noncomputable def ffParityVec (a b : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) : Fin k → ZMod 2 :=
  fun i => (ffIterAB a b i.val f).coeff 0

/-- Two polynomials agree modulo `X ^ k` iff their first `k` coefficients agree. -/
lemma ffStepAB_congr_mod_X_pow (a b f g : Polynomial (ZMod 2)) (k : ℕ)
    (hfg : ∀ j < k + 1, f.coeff j = g.coeff j) :
    ∀ j < k, (ffStepAB a b f).coeff j = (ffStepAB a b g).coeff j := by
  have h0 : f.coeff 0 = g.coeff 0 := hfg 0 (Nat.succ_pos k)
  unfold ffStepAB
  rw [h0]
  split_ifs with hg0
  · intro j hj
    rw [coeff_divX, coeff_divX]
    exact hfg (j + 1) (by omega)
  · intro j hj
    rw [coeff_divX, coeff_divX, coeff_add, coeff_add]
    congr 1
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hlt : x.2 < k + 1 := by omega
    rw [hfg x.2 hlt]

/-- Exact mod-`X ^ k` determination of the `k`-step parity vector (both directions!). -/
theorem ffParityVec_eq_iff_coeff_eq (a b : Polynomial (ZMod 2))
    (ha : a.coeff 0 = 1) (k : ℕ) (f g : Polynomial (ZMod 2)) :
    ffParityVec a b k f = ffParityVec a b k g ↔ ∀ j < k, f.coeff j = g.coeff j := by
  induction k generalizing f g with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    constructor
    · intro hvec
      have h0 : f.coeff 0 = g.coeff 0 := by
        have := congrFun hvec ⟨0, Nat.succ_pos k⟩
        simpa [ffParityVec, ffIterAB] using this
      have htail : ffParityVec a b k (ffStepAB a b f) = ffParityVec a b k (ffStepAB a b g) := by
        funext i
        have := congrFun hvec ⟨i.val + 1, by omega⟩
        simpa [ffParityVec, ffIterAB] using this
      have hstep : ∀ j < k, (ffStepAB a b f).coeff j = (ffStepAB a b g).coeff j :=
        (ih (ffStepAB a b f) (ffStepAB a b g)).mp htail
      intro j hj
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        cases j with
        | zero => exact h0
        | succ j =>
          have hs := hstep j (by omega)
          unfold ffStepAB at hs
          rw [h0] at hs
          split_ifs at hs with hg0
          · simpa [coeff_divX] using hs
          · rw [coeff_divX, coeff_divX, coeff_add, coeff_add] at hs
            have hmul : (a * f).coeff (j + 1) = (a * g).coeff (j + 1) := by
              have := congrArg (· + b.coeff (j + 1)) hs
              simpa [add_assoc, zmod2_add_self] using this
            have hdiff : (a * (f + g)).coeff (j + 1) = 0 := by
              rw [mul_add, coeff_add, hmul, zmod2_add_self]
            rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y => a.coeff x * (f + g).coeff y)] at hdiff
            rw [Finset.sum_range_succ'] at hdiff
            have hrest : ∑ t ∈ Finset.range (j + 1), a.coeff (t + 1) * (f + g).coeff (j + 1 - (t + 1)) = 0 := by
              apply Finset.sum_eq_zero
              intro t ht
              rw [Finset.mem_range] at ht
              have hlt : j + 1 - (t + 1) < j + 1 := by omega
              have heq := ihj (j + 1 - (t + 1)) hlt (by omega)
              rw [coeff_add, heq, zmod2_add_self, mul_zero]
            rw [hrest, zero_add, Nat.sub_zero, ha, one_mul, coeff_add] at hdiff
            have := congrArg (· + g.coeff (j + 1)) hdiff
            simpa [add_assoc, zmod2_add_self] using this
    · intro hfg
      funext i
      cases i with
      | mk iv hi =>
        cases iv with
        | zero =>
          simpa [ffParityVec, ffIterAB] using hfg 0 (Nat.succ_pos k)
        | succ iv =>
          have hstep := ffStepAB_congr_mod_X_pow a b f g k hfg
          have htail := (ih (ffStepAB a b f) (ffStepAB a b g)).mpr hstep
          have := congrFun htail ⟨iv, by omega⟩
          simpa [ffParityVec, ffIterAB] using this

/-- **Unified `X`-Adic Parity-Vector Bijection Theorem:**
For EVERY `a b : Polynomial (ZMod 2)` with `a.coeff 0 = 1`, and EVERY `k : ℕ`,
the `k`-step parity vector of `ffStepAB a b` is a bijection from `Fin (2 ^ k)`
(representing `𝔽_2[t] / (X ^ k)`) onto `Fin k → ZMod 2`. -/
theorem ffAB_parity_bijection (a b : Polynomial (ZMod 2)) (ha : a.coeff 0 = 1) (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec a b k (natToF2Poly r.val)) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → ZMod 2) := by
    simp [ZMod.card]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro r s hrs
  rw [ffParityVec_eq_iff_coeff_eq a b ha k] at hrs
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hc := hrs j hj
    rw [natToF2Poly_coeff, natToF2Poly_coeff] at hc
    cases hr : r.val.testBit j <;> cases hs : s.val.testBit j
    · rfl
    · simp [hr, hs] at hc
    · simp [hr, hs] at hc
    · rfl
  · have hge : k ≤ j := by omega
    have hr0 : r.val.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) hge))
    have hs0 : s.val.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by decide) hge))
    rw [hr0, hs0]

/-- Specialization: exact `X`-adic parity bijection for carry-free `3n + 1` (`ffStep`). -/
theorem ff_parity_bijection (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec (X + 1) 1 k (natToF2Poly r.val)) :=
  ffAB_parity_bijection (X + 1) 1 (by simp) k

/-- Specialization: exact `X`-adic parity bijection for carry-free `5n + 1` (`ffStep5`). -/
theorem ff5_parity_bijection (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec (X ^ 2 + 1) 1 k (natToF2Poly r.val)) :=
  ffAB_parity_bijection (X ^ 2 + 1) 1 (by simp) k

/-- Odd-step count along `k` steps of `ffStepAB a b` from `f`. -/
noncomputable def ffOddCount (a b : Polynomial (ZMod 2)) : ℕ → Polynomial (ZMod 2) → ℕ
  | 0, _ => 0
  | k + 1, f => (if f.coeff 0 = 0 then 0 else 1) + ffOddCount a b k (ffStepAB a b f)

/-- Polynomial Böhm–Sontacchi parity-word numerator `C_w(a)` built along a `k`-step trajectory. -/
noncomputable def ffCycleNum (a b : Polynomial (ZMod 2)) : ℕ → Polynomial (ZMod 2) → Polynomial (ZMod 2)
  | 0, _ => 0
  | k + 1, f =>
    if f.coeff 0 = 0 then
      X * ffCycleNum a b k (ffStepAB a b f)
    else
      a ^ ffOddCount a b k (ffStepAB a b f) + X * ffCycleNum a b k (ffStepAB a b f)

/-- Exact polynomial affine trajectory identity for `ffStepAB a b`:
`X ^ k * ffIterAB a b k f = a ^ (ffOddCount a b k f) * f + b * ffCycleNum a b k f`. -/
theorem ffAB_affine_iter (a b : Polynomial (ZMod 2))
    (ha : a.coeff 0 = 1) (hb : b.coeff 0 = 1) :
    ∀ k f, X ^ k * ffIterAB a b k f =
      a ^ ffOddCount a b k f * f + b * ffCycleNum a b k f := by
  intro k
  induction k with
  | zero =>
    intro f
    simp [ffIterAB, ffOddCount, ffCycleNum]
  | succ k ih =>
    intro f
    have hstep := X_mul_ffStepAB a b f ha hb
    have hrec := ih (ffStepAB a b f)
    by_cases h0 : f.coeff 0 = 0
    · simp only [h0, ↓reduceIte] at hstep
      simp only [ffIterAB, ffOddCount, ffCycleNum, h0, ↓reduceIte, zero_add]
      calc
        X ^ (k + 1) * ffIterAB a b k (ffStepAB a b f)
            = X * (X ^ k * ffIterAB a b k (ffStepAB a b f)) := by ring
        _ = X * (a ^ ffOddCount a b k (ffStepAB a b f) * ffStepAB a b f +
              b * ffCycleNum a b k (ffStepAB a b f)) := by rw [hrec]
        _ = a ^ ffOddCount a b k (ffStepAB a b f) * (X * ffStepAB a b f) +
              b * (X * ffCycleNum a b k (ffStepAB a b f)) := by ring
        _ = a ^ ffOddCount a b k (ffStepAB a b f) * f +
              b * (X * ffCycleNum a b k (ffStepAB a b f)) := by rw [hstep]
    · simp only [h0, ↓reduceIte] at hstep
      simp only [ffIterAB, ffOddCount, ffCycleNum, h0, ↓reduceIte]
      calc
        X ^ (k + 1) * ffIterAB a b k (ffStepAB a b f)
            = X * (X ^ k * ffIterAB a b k (ffStepAB a b f)) := by ring
        _ = X * (a ^ ffOddCount a b k (ffStepAB a b f) * ffStepAB a b f +
              b * ffCycleNum a b k (ffStepAB a b f)) := by rw [hrec]
        _ = a ^ ffOddCount a b k (ffStepAB a b f) * (X * ffStepAB a b f) +
              b * (X * ffCycleNum a b k (ffStepAB a b f)) := by ring
        _ = a ^ ffOddCount a b k (ffStepAB a b f) * (a * f + b) +
              b * (X * ffCycleNum a b k (ffStepAB a b f)) := by rw [hstep]
        _ = a ^ (1 + ffOddCount a b k (ffStepAB a b f)) * f +
              b * (a ^ ffOddCount a b k (ffStepAB a b f) +
                X * ffCycleNum a b k (ffStepAB a b f)) := by
              rw [pow_add, pow_one]; ring

/-- **Exact Polynomial Böhm–Sontacchi Cycle Equation** for `ffStepAB a b`:
if `ffIterAB a b S f = f`, then `(X ^ S + a ^ K) * f = b * ffCycleNum a b S f`. -/
theorem ffAB_cycle_equation (a b : Polynomial (ZMod 2))
    (ha : a.coeff 0 = 1) (hb : b.coeff 0 = 1)
    {S : ℕ} {f : Polynomial (ZMod 2)} (hcyc : ffIterAB a b S f = f) :
    (X ^ S + a ^ ffOddCount a b S f) * f = b * ffCycleNum a b S f := by
  have h := ffAB_affine_iter a b ha hb S f
  rw [hcyc] at h
  calc
    (X ^ S + a ^ ffOddCount a b S f) * f
        = X ^ S * f + a ^ ffOddCount a b S f * f := by ring
    _ = (a ^ ffOddCount a b S f * f + b * ffCycleNum a b S f) +
          a ^ ffOddCount a b S f * f := by rw [h]
    _ = (a ^ ffOddCount a b S f * f + a ^ ffOddCount a b S f * f) +
          b * ffCycleNum a b S f := by ring
    _ = b * ffCycleNum a b S f := by rw [poly_add_self, zero_add]

/-- Specialization: exact polynomial cycle equation for carry-free `3n + 1` (`ffStep`). -/
theorem ff_cycle_equation {S : ℕ} {f : Polynomial (ZMod 2)} (hcyc : ffIter S f = f) :
    (X ^ S + (X + 1) ^ ffOddCount (X + 1) 1 S f) * f = ffCycleNum (X + 1) 1 S f := by
  have h := ffAB_cycle_equation (X + 1) 1 (by simp) (by simp) hcyc
  simpa using h

/-- Specialization: exact polynomial cycle equation for carry-free `5n + 1` (`ffStep5`). -/
theorem ff5_cycle_equation {S : ℕ} {f : Polynomial (ZMod 2)} (hcyc : ffIter5 S f = f) :
    (X ^ S + (X ^ 2 + 1) ^ ffOddCount (X ^ 2 + 1) 1 S f) * f = ffCycleNum (X ^ 2 + 1) 1 S f := by
  have h := ffAB_cycle_equation (X ^ 2 + 1) 1 (by simp) (by simp) hcyc
  simpa using h

end FunctionFieldDynamics

/-!
===============================================================================
SECTION 3: THE CARRY-BLINDNESS ELIMINATION BARRIER, CERTIFIED `ffStepB` CYCLES,
CARRY-FREE `5n + 1` (`ffStep5`) & THE FRESHMAN'S-DREAM INFINITE CYCLE FAMILY
===============================================================================
-/

section CarryBlindnessBarrier

/-- Uniform degree ceiling for carry-free `3n + b` (`ffStepB b`):
`(ffStepB b f).natDegree ≤ max f.natDegree b.natDegree`. -/
theorem ffStepB_natDegree_le (b f : Polynomial (ZMod 2)) :
    (ffStepB b f).natDegree ≤ max f.natDegree b.natDegree := by
  unfold ffStepB ffStepAB
  split_ifs with h0
  · exact le_trans natDegree_divX_le (le_max_left _ _)
  · have h1 : ((X + 1) * f + b).divX.natDegree = ((X + 1) * f + b).natDegree - 1 :=
      natDegree_divX_eq_natDegree_tsub_one
    have h2 : ((X + 1) * f + b).natDegree ≤ max ((X + 1) * f).natDegree b.natDegree :=
      Polynomial.natDegree_add_le _ _
    have h3 : ((X + 1) * f).natDegree ≤ (X + 1 : Polynomial (ZMod 2)).natDegree + f.natDegree :=
      Polynomial.natDegree_mul_le
    have hx1 : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
      have : (X + 1 : Polynomial (ZMod 2)) = X + C 1 := by simp
      rw [this, Polynomial.natDegree_X_add_C]
    rw [hx1] at h3
    omega

/-- Every iterate of `ffStepB b` stays below `max f.natDegree b.natDegree`. -/
theorem ffIterB_natDegree_le (b : Polynomial (ZMod 2)) (k : ℕ) (f : Polynomial (ZMod 2)) :
    (ffIterB b k f).natDegree ≤ max f.natDegree b.natDegree := by
  induction k generalizing f with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have h1 := ih (ffStepB b f)
    have h2 := ffStepB_natDegree_le b f
    exact le_trans h1 (max_le h2 (le_max_right _ _))

/-- **Zero Divergent Orbits for Carry-Free `3n + b` (`ffStepB b`):**
For EVERY odd `b` and EVERY `f`, the orbit is confined to degree `≤ max f.natDegree b.natDegree`
and is eventually periodic. -/
theorem ffStepB_no_divergent_orbit (b f : Polynomial (ZMod 2)) :
    (∀ k, (ffIterB b k f).natDegree ≤ max f.natDegree b.natDegree) ∧
    (∃ i j, i < j ∧ ffIterB b i f = ffIterB b j f) := by
  refine ⟨fun k => ffIterB_natDegree_le b k f, ?_⟩
  exact eventually_repeating_of_natDegree_le (ffIterB b) f (max f.natDegree b.natDegree)
    (fun k => ffIterB_natDegree_le b k f)

/-- Helper: lift a certified primitive cycle of `clIterB b` on `ℕ` to `ffIterB (natToF2Poly b)` on `𝔽_2[t]`. -/
lemma lift_clIterB_cycle (b S n : ℕ)
    (hcyc : clIterB b S n = n)
    (hmin : ∀ p, 0 < p → p < S → clIterB b p n ≠ n) :
    ffIterB (natToF2Poly b) S (natToF2Poly n) = natToF2Poly n ∧
    (∀ p, 0 < p → p < S → ffIterB (natToF2Poly b) p (natToF2Poly n) ≠ natToF2Poly n) := by
  refine ⟨?_, fun p hp hlt heq => hmin p hp hlt ?_⟩
  · rw [← natToF2Poly_clIterB, hcyc]
  · rw [← natToF2Poly_clIterB] at heq
    exact natToF2Poly_injective heq

/-- Helper: lift a certified primitive cycle of `clIter5` on `ℕ` to `ffIter5` on `𝔽_2[t]`. -/
lemma lift_clIter5_cycle (S n : ℕ)
    (hcyc : clIter5 S n = n)
    (hmin : ∀ p, 0 < p → p < S → clIter5 p n ≠ n) :
    ffIter5 S (natToF2Poly n) = natToF2Poly n ∧
    (∀ p, 0 < p → p < S → ffIter5 p (natToF2Poly n) ≠ natToF2Poly n) := by
  refine ⟨?_, fun p hp hlt heq => hmin p hp hlt ?_⟩
  · rw [← natToF2Poly_clIter5, hcyc]
  · rw [← natToF2Poly_clIter5] at heq
    exact natToF2Poly_injective heq

/-- Certified nontrivial primitive cycles in the zero-divergence carry-free `3n + b` family:
- `b = 13` (`X^3 + X^2 + 1`): primitive 3-cycle `[1, 7, 2]` (`S = 3, K = 2`, ratio `2/3`),
- `b = 31` (`X^4 + X^3 + X^2 + X + 1`): primitive 4-cycle `[1, 14, 7, 11]` (`S = 4, K = 3`, ratio `3/4`),
- `b = 35` (`X^5 + X + 1`): THREE distinct nontrivial primitive cycles simultaneously:
  `[13, 26]` (`S = 2, K = 1`), `[7, 21, 14]` (`S = 3, K = 2`), and `[1, 16, 8, 4, 2]` (`S = 5, K = 1`),
  all distinct from the fixed point `35`. -/
theorem ffStepB_certified_nontrivial_cycles :
    -- b = 13: primitive 3-cycle at f = 1
    (ffIterB (natToF2Poly 13) 3 (natToF2Poly 1) = natToF2Poly 1 ∧
      ∀ p, 0 < p → p < 3 → ffIterB (natToF2Poly 13) p (natToF2Poly 1) ≠ natToF2Poly 1) ∧
    -- b = 31: primitive 4-cycle at f = 1
    (ffIterB (natToF2Poly 31) 4 (natToF2Poly 1) = natToF2Poly 1 ∧
      ∀ p, 0 < p → p < 4 → ffIterB (natToF2Poly 31) p (natToF2Poly 1) ≠ natToF2Poly 1) ∧
    -- b = 35: three distinct nontrivial primitive cycles of periods 2, 3, and 5
    (ffIterB (natToF2Poly 35) 2 (natToF2Poly 13) = natToF2Poly 13 ∧
      ∀ p, 0 < p → p < 2 → ffIterB (natToF2Poly 35) p (natToF2Poly 13) ≠ natToF2Poly 13) ∧
    (ffIterB (natToF2Poly 35) 3 (natToF2Poly 7) = natToF2Poly 7 ∧
      ∀ p, 0 < p → p < 3 → ffIterB (natToF2Poly 35) p (natToF2Poly 7) ≠ natToF2Poly 7) ∧
    (ffIterB (natToF2Poly 35) 5 (natToF2Poly 1) = natToF2Poly 1 ∧
      ∀ p, 0 < p → p < 5 → ffIterB (natToF2Poly 35) p (natToF2Poly 1) ≠ natToF2Poly 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lift_clIterB_cycle 13 3 1 (by decide) (by intro p hp hlt; interval_cases p <;> decide)
  · exact lift_clIterB_cycle 31 4 1 (by decide) (by intro p hp hlt; interval_cases p <;> decide)
  · exact lift_clIterB_cycle 35 2 13 (by decide) (by intro p hp hlt; interval_cases p; decide)
  · exact lift_clIterB_cycle 35 3 7 (by decide) (by intro p hp hlt; interval_cases p <;> decide)
  · exact lift_clIterB_cycle 35 5 1 (by decide) (by intro p hp hlt; interval_cases p <;> decide)

/-!
### Carry-Free `5n + 1` (`ffStep5`): Degree Growth, Concrete Cycles & Freshman's-Dream Infinite Family
-/

/-- In carry-free `5n + 1` (`ffStep5`), degree can increase by at most `+1` per step. -/
theorem ffStep5_natDegree_le (f : Polynomial (ZMod 2)) :
    (ffStep5 f).natDegree ≤ f.natDegree + 1 := by
  unfold ffStep5 ffStepAB
  split_ifs with h0
  · exact le_trans natDegree_divX_le (Nat.le_succ _)
  · have h1 : ((X ^ 2 + 1) * f + 1).divX.natDegree = ((X ^ 2 + 1) * f + 1).natDegree - 1 :=
      natDegree_divX_eq_natDegree_tsub_one
    have h2 : ((X ^ 2 + 1) * f + 1).natDegree ≤ max ((X ^ 2 + 1) * f).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
      Polynomial.natDegree_add_le _ _
    have h3 : ((X ^ 2 + 1) * f).natDegree ≤ (X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree + f.natDegree :=
      Polynomial.natDegree_mul_le
    have hx2 : (X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      have : (X ^ 2 + 1 : Polynomial (ZMod 2)) = X ^ 2 + C 1 := by simp
      rw [this, Polynomial.natDegree_X_pow_add_C]
    rw [natDegree_one] at h2
    rw [hx2] at h3
    omega

/-- Concrete degree-growth witnesses for `ffStep5`:
- `f = X^3 + 1` (`9`): reaches degree `25` in `30` steps (from degree `3`),
- certified primitive cycles of periods `2`, `4`, `8`, `8`: `[1, 2]`, `[7, 13, 28, 14]`,
  `[25, ...]` and `[35, ...]`. -/
theorem ffStep5_degree_growth_and_certified_cycles :
    -- Strict degree growth witness: deg(ffIter5 30 (X^3 + 1)) = 25 > 3 = deg(X^3 + 1)
    ((ffIter5 30 (natToF2Poly 9)).natDegree = 25 ∧ (natToF2Poly 9).natDegree = 3) ∧
    -- Period-2 cycle [1, 2]
    (ffIter5 2 (natToF2Poly 1) = natToF2Poly 1 ∧
      ∀ p, 0 < p → p < 2 → ffIter5 p (natToF2Poly 1) ≠ natToF2Poly 1) ∧
    -- Nontrivial period-4 primitive cycle [7, 13, 28, 14]
    (ffIter5 4 (natToF2Poly 7) = natToF2Poly 7 ∧
      ∀ p, 0 < p → p < 4 → ffIter5 p (natToF2Poly 7) ≠ natToF2Poly 7) ∧
    -- Nontrivial period-8 primitive cycle starting at 25 = X^4 + X^3 + 1
    (ffIter5 8 (natToF2Poly 25) = natToF2Poly 25 ∧
      ∀ p, 0 < p → p < 8 → ffIter5 p (natToF2Poly 25) ≠ natToF2Poly 25) ∧
    -- Nontrivial period-8 primitive cycle starting at 35 = X^5 + X + 1
    (ffIter5 8 (natToF2Poly 35) = natToF2Poly 35 ∧
      ∀ p, 0 < p → p < 8 → ffIter5 p (natToF2Poly 35) ≠ natToF2Poly 35) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [← natToF2Poly_clIter5, natToF2Poly_natDegree (by decide)]
      decide
    · rw [natToF2Poly_natDegree (by decide)]
      decide
  · exact lift_clIter5_cycle 2 1 (by decide) (by intro p hp hlt; interval_cases p; decide)
  · exact lift_clIter5_cycle 4 7 (by decide) (by intro p hp hlt; interval_cases p <;> decide)
  · exact lift_clIter5_cycle 8 25 (by decide) (by intro p hp hlt; interval_cases p <;> decide)
  · exact lift_clIter5_cycle 8 35 (by decide) (by intro p hp hlt; interval_cases p <;> decide)

/-- Freshman's Dream for `2 ^ k`-th powers in `Polynomial (ZMod 2)`:
`(p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k)`. -/
theorem poly_add_pow_two_pow (p q : Polynomial (ZMod 2)) (k : ℕ) :
    (p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    calc
      (p ^ 2 ^ k + q ^ 2 ^ k) * (p ^ 2 ^ k + q ^ 2 ^ k)
          = p ^ 2 ^ k * p ^ 2 ^ k +
              (p ^ 2 ^ k * q ^ 2 ^ k + p ^ 2 ^ k * q ^ 2 ^ k) +
              q ^ 2 ^ k * q ^ 2 ^ k := by ring
      _ = p ^ 2 ^ k * p ^ 2 ^ k + q ^ 2 ^ k * q ^ 2 ^ k := by
            rw [poly_add_self, add_zero]
      _ = p ^ (2 ^ k * 2) + q ^ (2 ^ k * 2) := by
            rw [pow_mul, pow_mul, pow_two, pow_two]

/-- Freshman's Dream unit identity for `ffStep5`:
for every `m ≥ 1`, `X ^ (2 ^ m) + (X ^ 2 + 1) ^ (2 ^ (m - 1)) = 1`. -/
theorem ff5_freshman_dream_unit {m : ℕ} (hm : 1 ≤ m) :
    (X : Polynomial (ZMod 2)) ^ (2 ^ m) + (X ^ 2 + 1) ^ (2 ^ (m - 1)) = 1 := by
  rw [poly_add_pow_two_pow, ← pow_mul, one_pow]
  have hexp : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hexp, ← add_assoc, poly_add_self, zero_add]

/-- Helper: `ffOddCount` equals the Hamming weight of `ffParityVec`. -/
lemma ffOddCount_eq_card_parityVec (a b : Polynomial (ZMod 2)) :
    ∀ k f, ffOddCount a b k f =
      (Finset.univ.filter (fun i : Fin k => ffParityVec a b k f i ≠ 0)).card := by
  intro k
  induction k with
  | zero =>
    intro f
    simp [ffOddCount]
  | succ k ih =>
    intro f
    rw [ffOddCount, ih (ffStepAB a b f)]
    -- Partition Fin (k + 1) into 0 and Fin.succ
    have hsplit :
        (Finset.univ.filter (fun i : Fin (k + 1) => ffParityVec a b (k + 1) f i ≠ 0)).card =
        (if f.coeff 0 = 0 then 0 else 1) +
        (Finset.univ.filter (fun i : Fin k => ffParityVec a b k (ffStepAB a b f) i ≠ 0)).card := by
      have hemb :
          Finset.univ.filter (fun i : Fin (k + 1) => ffParityVec a b (k + 1) f i ≠ 0) =
          (if f.coeff 0 = 0 then ∅ else {(0 : Fin (k + 1))}) ∪
          (Finset.univ.filter (fun i : Fin k => ffParityVec a b k (ffStepAB a b f) i ≠ 0)).map
            ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext i
        cases i using Fin.cases with
        | zero =>
          by_cases h0 : f.coeff 0 = 0
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, ↓reduceIte,
              Finset.empty_union, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_ne_zero,
              and_false, exists_false, iff_false]
            change ¬ (f.coeff 0 ≠ 0)
            exact not_not.mpr h0
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, ↓reduceIte,
              Finset.mem_union, Finset.mem_singleton, true_or, iff_true]
            exact h0
        | succ j =>
          by_cases h0 : f.coeff 0 = 0
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, ↓reduceIte,
              Finset.empty_union, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
              exists_eq_right]
            rfl
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, ↓reduceIte,
              Finset.mem_union, Finset.mem_singleton, Fin.succ_ne_zero, false_or, Finset.mem_map,
              Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
            rfl
      rw [hemb, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        by_cases h0 : f.coeff 0 = 0 <;> simp [h0]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_map] at hx2
        rcases hx2 with ⟨j, _, rfl⟩
        by_cases h0 : f.coeff 0 = 0
        · simp [h0] at hx1
        · simp [h0] at hx1
    exact hsplit.symm

/-- **FLAGSHIP THEOREM — Freshman's-Dream Exact Cycle Construction for `ffStep5`:**
For EVERY `m ≥ 1` and EVERY parity vector `w : Fin (2 ^ m) → ZMod 2` of Hamming weight
`2 ^ (m - 1)`, there exists an explicit `f : Polynomial (ZMod 2)` whose `2 ^ m`-step parity
vector under `ffStep5` is `w` AND which satisfies `ffIter5 (2 ^ m) f = f`! -/
theorem ffStep5_freshman_dream_cycles {m : ℕ} (hm : 1 ≤ m)
    (w : Fin (2 ^ m) → ZMod 2)
    (hw : (Finset.univ.filter (fun i : Fin (2 ^ m) => w i ≠ 0)).card = 2 ^ (m - 1)) :
    ∃ f : Polynomial (ZMod 2),
      ffParityVec (X ^ 2 + 1) 1 (2 ^ m) f = w ∧ ffIter5 (2 ^ m) f = f := by
  have hbij := ff5_parity_bijection (2 ^ m)
  rcases hbij.2 w with ⟨r, hr⟩
  let f₀ := natToF2Poly r.val
  have hf₀_vec : ffParityVec (X ^ 2 + 1) 1 (2 ^ m) f₀ = w := hr
  have hf₀_odd : ffOddCount (X ^ 2 + 1) 1 (2 ^ m) f₀ = 2 ^ (m - 1) := by
    rw [ffOddCount_eq_card_parityVec, hf₀_vec, hw]
  let fw := ffCycleNum (X ^ 2 + 1) 1 (2 ^ m) f₀
  have haff0 := ffAB_affine_iter (X ^ 2 + 1) 1 (by simp) (by simp) (2 ^ m) f₀
  rw [hf₀_odd, one_mul] at haff0
  have hunit : (X ^ 2 + 1 : Polynomial (ZMod 2)) ^ (2 ^ (m - 1)) = X ^ (2 ^ m) + 1 := by
    have hu := ff5_freshman_dream_unit hm
    calc
      (X ^ 2 + 1 : Polynomial (ZMod 2)) ^ (2 ^ (m - 1))
          = X ^ (2 ^ m) + (X ^ (2 ^ m) + (X ^ 2 + 1) ^ (2 ^ (m - 1))) :=
            (poly_add_cancel_left _ _).symm
      _ = X ^ (2 ^ m) + 1 := by rw [hu]
  -- Show f₀ + fw = X ^ (2 ^ m) * (ffIter5 (2^m) f₀ + f₀), hence fw agrees with f₀ on first 2^m coeffs!
  have hdiff : fw + f₀ = X ^ (2 ^ m) * (ffIter5 (2 ^ m) f₀ + f₀) := by
    calc
      fw + f₀ = ((X ^ (2 ^ m) + 1) * f₀ + fw) + X ^ (2 ^ m) * f₀ := by
            have : (X ^ (2 ^ m) + 1) * f₀ + fw + X ^ (2 ^ m) * f₀ =
                (X ^ (2 ^ m) * f₀ + X ^ (2 ^ m) * f₀) + (fw + f₀) := by ring
            rw [this, poly_add_self, zero_add]
      _ = X ^ (2 ^ m) * ffIter5 (2 ^ m) f₀ + X ^ (2 ^ m) * f₀ := by
            rw [← hunit, ← haff0]; rfl
      _ = X ^ (2 ^ m) * (ffIter5 (2 ^ m) f₀ + f₀) := by ring
  have hcoeff_eq : ∀ j < 2 ^ m, fw.coeff j = f₀.coeff j := by
    intro j hj
    have h0 : (fw + f₀).coeff j = 0 := by
      rw [hdiff, coeff_X_pow_mul']
      simp [not_le.mpr hj]
    rw [coeff_add] at h0
    have := congrArg (· + f₀.coeff j) h0
    simpa [add_assoc, zmod2_add_self] using this
  have hfw_vec : ffParityVec (X ^ 2 + 1) 1 (2 ^ m) fw = w := by
    rw [← hf₀_vec]
    exact (ffParityVec_eq_iff_coeff_eq (X ^ 2 + 1) 1 (by simp) (2 ^ m) fw f₀).mpr hcoeff_eq
  -- Also fw has the EXACT same ffOddCount and ffCycleNum as f₀!
  have hfw_odd : ffOddCount (X ^ 2 + 1) 1 (2 ^ m) fw = 2 ^ (m - 1) := by
    rw [ffOddCount_eq_card_parityVec, hfw_vec, hw]
  have hfw_cnum : ffCycleNum (X ^ 2 + 1) 1 (2 ^ m) fw = fw := by
    have hcongr : ∀ (a b : Polynomial (ZMod 2)) (k : ℕ) (p q : Polynomial (ZMod 2)),
        (∀ j < k, p.coeff j = q.coeff j) →
        ffOddCount a b k p = ffOddCount a b k q ∧
        ffCycleNum a b k p = ffCycleNum a b k q := by
      intro a b k
      induction k with
      | zero =>
        intro p q _
        simp [ffOddCount, ffCycleNum]
      | succ k ih =>
        intro p q hpq
        have h0 : p.coeff 0 = q.coeff 0 := hpq 0 (Nat.succ_pos k)
        have hstep := ffStepAB_congr_mod_X_pow a b p q k hpq
        have hrec := ih (ffStepAB a b p) (ffStepAB a b q) hstep
        simp [ffOddCount, ffCycleNum, h0, hrec.1, hrec.2]
    exact (hcongr (X ^ 2 + 1) 1 (2 ^ m) fw f₀ hcoeff_eq).2
  -- Now apply ffAB_affine_iter directly to fw!
  have haffw := ffAB_affine_iter (X ^ 2 + 1) 1 (by simp) (by simp) (2 ^ m) fw
  rw [hfw_odd, hfw_cnum, one_mul, hunit] at haffw
  have hXeq : X ^ (2 ^ m) * ffIter5 (2 ^ m) fw = X ^ (2 ^ m) * fw := by
    calc
      X ^ (2 ^ m) * ffIter5 (2 ^ m) fw
          = (X ^ (2 ^ m) + 1) * fw + fw := haffw
      _ = X ^ (2 ^ m) * fw + (fw + fw) := by ring
      _ = X ^ (2 ^ m) * fw := by rw [poly_add_self, add_zero]
  exact ⟨fw, hfw_vec, poly_mul_X_pow_cancel hXeq⟩

/-- **Corollary — Infinitely Many Distinct Primitive Cycles in `ffStep5`:**
For EVERY `m ≥ 1`, there exists `f : Polynomial (ZMod 2)` with **exact minimal period `2 ^ m`**
under `ffStep5`! -/
theorem ffStep5_infinitely_many_primitive_cycles (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Polynomial (ZMod 2),
      ffIter5 (2 ^ m) f = f ∧
      (∀ p, 0 < p → p < 2 ^ m → ffIter5 p f ≠ f) := by
  let w : Fin (2 ^ m) → ZMod 2 := fun i => if i.val < 2 ^ (m - 1) then 1 else 0
  have hhalf : 2 ^ (m - 1) < 2 ^ m := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
    have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
    omega
  have hw : (Finset.univ.filter (fun i : Fin (2 ^ m) => w i ≠ 0)).card = 2 ^ (m - 1) := by
    have hbij :
        (Finset.univ.filter (fun i : Fin (2 ^ m) => w i ≠ 0)) =
        (Finset.range (2 ^ (m - 1))).attach.image
          (fun x => ⟨x.val, lt_trans (Finset.mem_range.mp x.property) hhalf⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, w]
      constructor
      · intro hne
        have hlt : i.val < 2 ^ (m - 1) := by
          by_contra hge
          simp [hge] at hne
        exact ⟨⟨i.val, Finset.mem_range.mpr hlt⟩, Fin.ext rfl⟩
      · rintro ⟨⟨x, hx⟩, hEq⟩
        have hval : x = i.val := congrArg Fin.val hEq
        have hlt : i.val < 2 ^ (m - 1) := hval ▸ Finset.mem_range.mp hx
        simp [hlt]
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  rcases ffStep5_freshman_dream_cycles hm w hw with ⟨f, hvec, hcyc⟩
  refine ⟨f, hcyc, fun p hp hlt hper => ?_⟩
  have hshift : ∀ i, (ffIter5 (i + p) f).coeff 0 = (ffIter5 i f).coeff 0 := by
    intro i
    rw [Nat.add_comm, ffIter5_add, hper]
  by_cases hple : p ≤ 2 ^ (m - 1)
  · let i := 2 ^ (m - 1) - p
    have hi_lt : i < 2 ^ (m - 1) := by omega
    have hi_m : i < 2 ^ m := lt_trans hi_lt hhalf
    have hip : i + p = 2 ^ (m - 1) := by omega
    have h1 : (ffIter5 i f).coeff 0 = 1 := by
      have := congrFun hvec ⟨i, hi_m⟩
      simp [ffParityVec, w, hi_lt] at this
      exact this
    have h0 : (ffIter5 (i + p) f).coeff 0 = 0 := by
      have := congrFun hvec ⟨2 ^ (m - 1), hhalf⟩
      simp only [ffParityVec, w, lt_irrefl, ↓reduceIte] at this
      change (ffIter5 (2 ^ (m - 1)) f).coeff 0 = 0 at this
      simpa [hip] using this
    rw [hshift i, h1] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  · have hp_ge : 2 ^ (m - 1) ≤ p := by omega
    have h1 : f.coeff 0 = 1 := by
      have := congrFun hvec ⟨0, Nat.two_pow_pos m⟩
      have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
      simp [ffParityVec, ffIterAB, w, hpos] at this
      exact this
    have h0 : (ffIter5 p f).coeff 0 = 0 := by
      have := congrFun hvec ⟨p, hlt⟩
      simp [ffParityVec, w, not_lt.mpr hp_ge] at this
      exact this
    rw [hper, h1] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) h0

/-- **FLAGSHIP THEOREM — THE CARRY-BLINDNESS ELIMINATION BARRIER (`carry_blindness_barrier`):**
Packages the complete structural dichotomy of carry-free polynomial Collatz over `𝔽_2[t]`:
1. **(Carry-Deletion Collapse of `3n + 1`):** Exact carry-free `3n + 1` (`ffStep`) satisfies
   the exact `X`-adic parity bijection AND exact Böhm–Sontacchi polynomial cycle equation, yet
   has ZERO divergent orbits AND ZERO nontrivial cycles (every `f ≠ 0` reaches `1`).
2. **(Zero-Divergence Cycle Barrier via `ffStepB`):** There exists a carry-free polynomial
   Collatz map `T = ffStepB b` (with multiplier `X + 1`, `b = X^5 + X + 1`) that SIMULTANEOUSLY
   satisfies:
   (i) exact `X`-adic parity-vector bijection on all `2 ^ k` classes for every `k`,
   (ii) uniformly bounded degree / **zero divergent orbits** (every orbit eventually periodic),
   (iii) exact Böhm–Sontacchi polynomial cycle equation `(X^S + (X+1)^K) * f = b * C_w`, AND
   (iv) **multiple distinct certified nontrivial primitive cycles** (periods `2`, `3`, and `5`)!
3. **(Constant-Term-`1` Degree-Growth Barrier via `ffStep5`):** Keeping `b = 1` and allowing
   degree growth `+1` on odd steps (`ffStep5`) preserves exact `X`-adic parity bijection AND
   exact `b = 1` Böhm–Sontacchi cycle equation, yet admits **infinitely many primitive cycles**
   (one of exact minimal period `2 ^ m` for every `m ≥ 1`)! -/
theorem carry_blindness_barrier :
    -- Part 1: exact carry-free 3n + 1 collapses completely to 1
    ((∀ k, Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec (X + 1) 1 k (natToF2Poly r.val))) ∧
     (∀ f : Polynomial (ZMod 2), f ≠ 0 → ∃ k, ffIter k f = 1) ∧
     (∀ f : Polynomial (ZMod 2), ∀ k, f ≠ 0 → 1 ≤ k → ffIter k f = f → f = 1)) ∧
    -- Part 2: zero-divergence carry-free 3n + b simultaneously has parity bijection,
    --         zero divergence, Böhm-Sontacchi cycle equation, and nontrivial primitive cycles
    (∃ b : Polynomial (ZMod 2),
      b.coeff 0 = 1 ∧
      (∀ k, Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec (X + 1) b k (natToF2Poly r.val))) ∧
      (∀ f, (∀ k, (ffIterB b k f).natDegree ≤ max f.natDegree b.natDegree) ∧
            (∃ i j, i < j ∧ ffIterB b i f = ffIterB b j f)) ∧
      (∀ S f, ffIterB b S f = f →
        (X ^ S + (X + 1) ^ ffOddCount (X + 1) b S f) * f = b * ffCycleNum (X + 1) b S f) ∧
      (∃ f₁ f₂ : Polynomial (ZMod 2),
        f₁ ≠ f₂ ∧ f₁ ≠ b ∧ f₂ ≠ b ∧
        ffIterB b 2 f₁ = f₁ ∧ (∀ p, 0 < p → p < 2 → ffIterB b p f₁ ≠ f₁) ∧
        ffIterB b 3 f₂ = f₂ ∧ (∀ p, 0 < p → p < 3 → ffIterB b p f₂ ≠ f₂))) ∧
    -- Part 3: constant-term-1 degree-growth world ffStep5 has parity bijection,
    --         b=1 Böhm-Sontacchi equation, and infinitely many primitive cycles
    ((∀ k, Function.Bijective (fun r : Fin (2 ^ k) => ffParityVec (X ^ 2 + 1) 1 k (natToF2Poly r.val))) ∧
     (∀ S f, ffIter5 S f = f →
        (X ^ S + (X ^ 2 + 1) ^ ffOddCount (X ^ 2 + 1) 1 S f) * f = ffCycleNum (X ^ 2 + 1) 1 S f) ∧
     (∀ m, 1 ≤ m → ∃ f, ffIter5 (2 ^ m) f = f ∧ ∀ p, 0 < p → p < 2 ^ m → ffIter5 p f ≠ f)) := by
  refine ⟨⟨ff_parity_bijection, fun f hf => ?_, fun f k hf hk hc => ff_no_nontrivial_cycle hf hk hc⟩,
          ⟨natToF2Poly 35, ?_, ffAB_parity_bijection (X + 1) (natToF2Poly 35) (by simp),
            ffStepB_no_divergent_orbit (natToF2Poly 35),
            fun S f hc => ffAB_cycle_equation (X + 1) (natToF2Poly 35) (by simp) (by
              rw [natToF2Poly_coeff_zero]; decide) hc,
            ⟨natToF2Poly 13, natToF2Poly 7, ?_, ?_, ?_,
              ffStepB_certified_nontrivial_cycles.2.2.1.1,
              ffStepB_certified_nontrivial_cycles.2.2.1.2,
              ffStepB_certified_nontrivial_cycles.2.2.2.1.1,
              ffStepB_certified_nontrivial_cycles.2.2.2.1.2⟩⟩,
          ⟨ff5_parity_bijection, fun S f hc => ff5_cycle_equation hc,
            ffStep5_infinitely_many_primitive_cycles⟩⟩
  · rcases ff_collatz_conjecture f hf with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rw [natToF2Poly_coeff_zero]; decide
  · intro h; exact (by decide : (13 : ℕ) ≠ 7) (natToF2Poly_injective h)
  · intro h; exact (by decide : (13 : ℕ) ≠ 35) (natToF2Poly_injective h)
  · intro h; exact (by decide : (7 : ℕ) ≠ 35) (natToF2Poly_injective h)

end CarryBlindnessBarrier

/-!
===============================================================================
SECTION 4: QUANTITATIVE BINARY CARRY-FORCING ON FROZEN `Collatz.iter`
===============================================================================
-/

section IntegerCarryForcing

/-- Standard binary full-adder identity: `a + b = (a ^^^ b) + 2 * (a &&& b)`. -/
theorem add_eq_xor_add_two_mul_and (a b : ℕ) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv_lt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hrec := ih (a / 2) hdiv_lt (b / 2)
      have hxor_div : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
      have hand_div : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [← Nat.testBit_succ, Nat.testBit_and, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
      have hxor_mod : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
        have h0 := Nat.testBit_xor a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hx2 : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hx2 with hx2 | hx2 <;>
          simp [ha2, hb2, hx2] at h0 ⊢
      have hand_mod : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
        have h0 := Nat.testBit_and a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hx2 : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
        rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rcases hx2 with hx2 | hx2 <;>
          simp [ha2, hb2, hx2] at h0 ⊢
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdx := Nat.div_add_mod (a ^^^ b) 2
      have hdn := Nat.div_add_mod (a &&& b) 2
      rw [hxor_div, hxor_mod] at hdx
      rw [hand_div, hand_mod] at hdn
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2
      · rcases hb2 with hb2 | hb2
        · simp only [ha2, hb2] at hda hdb hdx hdn
          change 2 * (a / 2 ^^^ b / 2) + 0 = a ^^^ b at hdx
          change 2 * (a / 2 &&& b / 2) + 0 = a &&& b at hdn
          omega
        · simp only [ha2, hb2] at hda hdb hdx hdn
          change 2 * (a / 2 ^^^ b / 2) + 1 = a ^^^ b at hdx
          change 2 * (a / 2 &&& b / 2) + 0 = a &&& b at hdn
          omega
      · rcases hb2 with hb2 | hb2
        · simp only [ha2, hb2] at hda hdb hdx hdn
          change 2 * (a / 2 ^^^ b / 2) + 1 = a ^^^ b at hdx
          change 2 * (a / 2 &&& b / 2) + 0 = a &&& b at hdn
          omega
        · simp only [ha2, hb2] at hda hdb hdx hdn
          change 2 * (a / 2 ^^^ b / 2) + 0 = a ^^^ b at hdx
          change 2 * (a / 2 &&& b / 2) + 1 = a &&& b at hdn
          omega

/-- Helper: on odd `n`, `Collatz.iter 2 n = (3 * n + 1) / 2`. -/
lemma collatz_iter2_odd {n : ℕ} (hn : n % 2 = 1) :
    Collatz.iter 2 n = (3 * n + 1) / 2 := by
  have hstep1 : Collatz.step n = 3 * n + 1 := by
    unfold Collatz.step
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  have heven : (3 * n + 1) % 2 = 0 := by omega
  change Collatz.step (Collatz.step n) = (3 * n + 1) / 2
  rw [hstep1]
  unfold Collatz.step
  simp [heven]

/-- Exact binary carry functional on odd Collatz steps:
`oddCarry n = 2 * (n &&& (n / 2)) + 1`. -/
def oddCarry (n : ℕ) : ℕ :=
  2 * (n &&& (n / 2)) + 1

/-- **Exact Binary Carry Decomposition of Frozen `Collatz.step`:**
For every odd `n`, `Collatz.step n = clOdd n + 2 * oddCarry n`. -/
theorem collatz_odd_carry_decomp {n : ℕ} (hn : n % 2 = 1) :
    Collatz.step n = clOdd n + 2 * oddCarry n := by
  have hstep : Collatz.step n = 3 * n + 1 := by
    unfold Collatz.step
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  rw [hstep, clOdd_eq_two_mul_xor_div2 hn, oddCarry]
  have hadd := add_eq_xor_add_two_mul_and n (n / 2)
  have hdiv : n = 2 * (n / 2) + 1 := by omega
  omega

/-- **Exact Additive Split of Compressed Frozen `Collatz.iter 2 n`:**
For every odd `n`, `Collatz.iter 2 n = clStep n + oddCarry n` — literally the
carry-free `𝔽_2[t]` step plus the exact binary carry functional! -/
theorem collatz_iter2_carry_decomp {n : ℕ} (hn : n % 2 = 1) :
    Collatz.iter 2 n = clStep n + oddCarry n := by
  rw [collatz_iter2_odd hn, clStep_odd_eq_xor_div2 hn, oddCarry]
  have hadd := add_eq_xor_add_two_mul_and n (n / 2)
  omega

/-- Binary carry NEVER vanishes on any odd integer: `1 ≤ oddCarry n`. -/
theorem oddCarry_pos (n : ℕ) : 1 ≤ oddCarry n := by
  unfold oddCarry; omega

/-- **Exact Minimal-Carry Characterization:**
`oddCarry n = 1` iff `(n &&& (n / 2)) = 0` (i.e. `n` is sparse / Zeckendorf: no adjacent `1`-bits). -/
theorem oddCarry_eq_one_iff (n : ℕ) :
    oddCarry n = 1 ↔ (n &&& (n / 2)) = 0 := by
  unfold oddCarry; omega

/-- Non-minimal carry means `oddCarry n ≥ 3` (because `oddCarry n` is always odd!). -/
theorem oddCarry_ge_three_of_ne_one {n : ℕ} (h : oddCarry n ≠ 1) :
    3 ≤ oddCarry n := by
  unfold oddCarry at h ⊢
  omega

/-- Exact bit-length of a natural number: `0` for `0`, else `Nat.log 2 n + 1`. -/
def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.log 2 n + 1

lemma bitLen_pos {n : ℕ} (hn : 0 < n) : 1 ≤ bitLen n := by
  unfold bitLen
  have hne : n ≠ 0 := by omega
  simp [hne]

lemma two_pow_bitLen_sub_one_le {n : ℕ} (hn : 0 < n) :
    2 ^ (bitLen n - 1) ≤ n := by
  unfold bitLen
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 hne

lemma lt_two_pow_bitLen {n : ℕ} (hn : 0 < n) :
    n < 2 ^ bitLen n := by
  unfold bitLen
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact Nat.lt_pow_succ_log_self (by decide) n

lemma bitLen_eq_of_bounds {n d : ℕ} (hd : 1 ≤ d)
    (hlo : 2 ^ (d - 1) ≤ n) (hhi : n < 2 ^ d) : bitLen n = d := by
  have hpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  have hne : n ≠ 0 := by omega
  unfold bitLen
  simp only [hne, ↓reduceIte]
  have hlog_ge : d - 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide) hlo
  have hlog_lt : Nat.log 2 n < d :=
    Nat.log_lt_of_lt_pow hne hhi
  omega

lemma bitLen_mono {a b : ℕ} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0
  · subst ha; simp [bitLen]
  · have hb : b ≠ 0 := by omega
    unfold bitLen
    simp only [ha, hb, ↓reduceIte]
    exact Nat.add_le_add_right (Nat.log_mono_right hab) 1

/-- Contrast: carry-free `clStep` NEVER increases `bitLen` (`bitLen (clStep n) = bitLen n` on odd `n`). -/
theorem bitLen_clStep_odd {n : ℕ} (hn : n % 2 = 1) :
    bitLen (clStep n) = bitLen n := by
  have hpos : 0 < n := by omega
  have hcl : clStep n = n ^^^ (n / 2) := clStep_odd_eq_xor_div2 hn
  rw [hcl]
  have hd : 1 ≤ bitLen n := bitLen_pos hpos
  have hlo : 2 ^ (bitLen n - 1) ≤ n := two_pow_bitLen_sub_one_le hpos
  have hhi : n < 2 ^ bitLen n := lt_two_pow_bitLen hpos
  have hdiv_lt : n / 2 < 2 ^ (bitLen n - 1) := by
    have : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    omega
  apply bitLen_eq_of_bounds hd
  · -- Top bit (bitLen n - 1) of n ^^^ (n / 2) is 1, so >= 2 ^ (bitLen n - 1)
    have htb_n : n.testBit (bitLen n - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hq : n / 2 ^ (bitLen n - 1) = 1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using hlo
        · have : 2 * 2 ^ (bitLen n - 1) = 2 ^ bitLen n := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
          omega
      simp [hq]
    have htb_div : (n / 2).testBit (bitLen n - 1) = false :=
      Nat.testBit_lt_two_pow hdiv_lt
    have htb_xor : (n ^^^ (n / 2)).testBit (bitLen n - 1) = true := by
      rw [Nat.testBit_xor, htb_n, htb_div]; rfl
    by_contra hlt
    push Not at hlt
    have hf := Nat.testBit_lt_two_pow hlt
    rw [hf] at htb_xor
    exact Bool.noConfusion htb_xor
  · exact Nat.xor_lt_two_pow hhi (lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **Sparse Odd MSB Ceiling:** If `(n &&& (n / 2)) = 0` and `0 < n`, then
`3 * n < 2 ^ (bitLen n + 1)`, so `2 ^ (bitLen n + 1) ≤ 3 * n + 1 ↔ 3 * n + 1 = 2 ^ (bitLen n + 1)`! -/
theorem sparse_odd_three_mul_lt {n : ℕ} (hpos : 0 < n) (hsp : (n &&& (n / 2)) = 0) :
    3 * n < 2 ^ (bitLen n + 1) := by
  have hand2 : (n &&& (2 * n)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases i with
    | zero =>
      have : (2 * n).testBit 0 = false := by rw [Nat.testBit_zero]; simp
      simp [this]
    | succ i =>
      have h1 : n.testBit (i + 1) = (n / 2).testBit i := Nat.testBit_succ n i
      have h2 : (2 * n).testBit (i + 1) = n.testBit i := by
        rw [Nat.testBit_succ, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
      rw [h1, h2, Bool.and_comm]
      have h0 := congrArg (fun x => x.testBit i) hsp
      simpa [Nat.testBit_and] using h0
  have h3 : 3 * n = n ^^^ (2 * n) := by
    have hadd := add_eq_xor_add_two_mul_and n (2 * n)
    rw [hand2, mul_zero, add_zero] at hadd
    omega
  rw [h3]
  have hlt1 : n < 2 ^ (bitLen n + 1) := by
    have := lt_two_pow_bitLen hpos
    rw [pow_succ]; omega
  have hlt2 : 2 * n < 2 ^ (bitLen n + 1) := by
    have := lt_two_pow_bitLen hpos
    rw [pow_succ]; omega
  exact Nat.xor_lt_two_pow hlt1 hlt2

/-- Exact MSB-carry step indicator on `Collatz.step`. -/
def isMsbCarryStep (n : ℕ) : Bool :=
  (n % 2 == 1) && decide (2 ^ (bitLen n + 1) ≤ 3 * n + 1)

lemma isMsbCarryStep_eq_true_iff (n : ℕ) :
    isMsbCarryStep n = true ↔ n % 2 = 1 ∧ 2 ^ (bitLen n + 1) ≤ 3 * n + 1 := by
  simp [isMsbCarryStep]

lemma collatz_iter_two_pow (k : ℕ) : Collatz.iter k (2 ^ k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : Collatz.step (2 ^ (k + 1)) = 2 ^ k := by
      unfold Collatz.step
      have hev : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ]
      omega
    simpa [Collatz.iter, hstep] using ih

/-- **Sparse MSB-Carry Collapse:** Any odd integer with minimal binary carry (`oddCarry n = 1`)
that triggers an MSB-carry step MUST satisfy `3 * n + 1 = 2 ^ (bitLen n + 1)` and reaches `1`
in `bitLen n + 2` steps of frozen `Collatz.iter`! -/
theorem sparse_msb_carry_reaches_one {n : ℕ}
    (hcarry : oddCarry n = 1) (hmsb : isMsbCarryStep n = true) :
    3 * n + 1 = 2 ^ (bitLen n + 1) ∧ Collatz.iter (bitLen n + 2) n = 1 := by
  rw [isMsbCarryStep_eq_true_iff] at hmsb
  have hpos : 0 < n := by omega
  have hsp : (n &&& (n / 2)) = 0 := (oddCarry_eq_one_iff n).mp hcarry
  have hlt := sparse_odd_three_mul_lt hpos hsp
  have heq : 3 * n + 1 = 2 ^ (bitLen n + 1) := by omega
  refine ⟨heq, ?_⟩
  have hstep : Collatz.step n = 2 ^ (bitLen n + 1) := by
    unfold Collatz.step
    have hne : n % 2 ≠ 0 := by omega
    simp [hne, heq]
  have hadd : bitLen n + 2 = (bitLen n + 1) + 1 := by omega
  rw [hadd]
  change Collatz.iter (bitLen n + 1) (Collatz.step n) = 1
  rw [hstep]
  exact collatz_iter_two_pow (bitLen n + 1)

/-- Positivity preservation of frozen `Collatz.step` and `Collatz.iter`. -/
lemma collatz_step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split_ifs with h0
  · omega
  · omega

lemma collatz_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih => exact ih (collatz_step_pos hn)

lemma collatz_iter_add (k m n : ℕ) :
    Collatz.iter (k + m) n = Collatz.iter m (Collatz.iter k n) := by
  induction k generalizing n with
  | zero => simp [Collatz.iter]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

lemma collatz_iter_succ_right (k n : ℕ) :
    Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
  rw [collatz_iter_add]
  rfl

/-- Exact bit-length drop on an even step of frozen `Collatz.step`. -/
theorem bitLen_collatz_step_even {n : ℕ} (hn : 0 < n) (hev : n % 2 = 0) :
    bitLen (Collatz.step n) + 1 = bitLen n := by
  have hstep : Collatz.step n = n / 2 := by simp [Collatz.step, hev]
  rw [hstep]
  have hge2 : 2 ≤ n := by omega
  have hd2 : 2 ≤ bitLen n := by
    have hlt := lt_two_pow_bitLen hn
    have h1 : 1 ≤ bitLen n := bitLen_pos hn
    by_contra h
    have hbe : bitLen n = 1 := by omega
    rw [hbe] at hlt
    omega
  have hlo := two_pow_bitLen_sub_one_le hn
  have hhi := lt_two_pow_bitLen hn
  have hpow1 : 2 ^ (bitLen n - 1) = 2 * 2 ^ (bitLen n - 2) := by
    rw [← pow_succ']
    congr 1; omega
  have hpow2 : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
    rw [← pow_succ']
    congr 1; omega
  have hbl : bitLen (n / 2) = bitLen n - 1 := by
    apply bitLen_eq_of_bounds (by omega)
    · have : bitLen n - 1 - 1 = bitLen n - 2 := by omega
      rw [this]; omega
    · omega
  omega

/-- Exact bit-length evolution on an odd step of frozen `Collatz.step`:
`bitLen (3n + 1) = bitLen n + 1` (no MSB carry) or `bitLen n + 2` (MSB carry). -/
theorem bitLen_collatz_step_odd {n : ℕ} (hn : n % 2 = 1) :
    bitLen (Collatz.step n) =
      bitLen n + 1 + if isMsbCarryStep n then 1 else 0 := by
  have hpos : 0 < n := by omega
  have hstep : Collatz.step n = 3 * n + 1 := by
    unfold Collatz.step
    have hne : n % 2 ≠ 0 := by omega
    simp [hne]
  rw [hstep]
  have hd : 1 ≤ bitLen n := bitLen_pos hpos
  have hlo := two_pow_bitLen_sub_one_le hpos
  have hhi := lt_two_pow_bitLen hpos
  have hpow_d : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hpow_d1 : 2 ^ (bitLen n + 1) = 2 * 2 ^ bitLen n := by rw [pow_succ']
  have hpow_d2 : 2 ^ (bitLen n + 2) = 4 * 2 ^ bitLen n := by
    rw [pow_add]; ring
  by_cases hmsb : 2 ^ (bitLen n + 1) ≤ 3 * n + 1
  · have ht : isMsbCarryStep n = true := (isMsbCarryStep_eq_true_iff n).mpr ⟨hn, hmsb⟩
    simp only [ht, ↓reduceIte]
    apply bitLen_eq_of_bounds (by omega)
    · simpa [Nat.add_sub_cancel] using hmsb
    · omega
  · have hf : isMsbCarryStep n = false := by
      cases h : isMsbCarryStep n with
      | false => rfl
      | true => exfalso; exact hmsb ((isMsbCarryStep_eq_true_iff n).mp h).2
    simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero]
    apply bitLen_eq_of_bounds (by omega)
    · simp only [Nat.add_sub_cancel]; omega
    · omega

/-- Exact compressed odd-step bit-length law on `Collatz.iter 2 n = (3n + 1) / 2`:
bit-length increases by `+1` iff `n` triggers an MSB carry, and stays constant otherwise! -/
theorem bitLen_collatz_iter2_odd {n : ℕ} (hn : n % 2 = 1) :
    bitLen (Collatz.iter 2 n) =
      bitLen n + if isMsbCarryStep n then 1 else 0 := by
  have hpos : 0 < n := by omega
  have hstep_pos : 0 < Collatz.step n := collatz_step_pos hpos
  have hstep_ev : Collatz.step n % 2 = 0 := by
    unfold Collatz.step
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]; omega
  have h2 : Collatz.iter 2 n = Collatz.step (Collatz.step n) := rfl
  rw [h2]
  have hev := bitLen_collatz_step_even hstep_pos hstep_ev
  have hodd := bitLen_collatz_step_odd hn
  omega

/-- Counts along the first `T` steps of frozen `Collatz.iter` starting from `n`. -/
def oddCount (T n : ℕ) : ℕ :=
  (Finset.range T).filter (fun i => Collatz.iter i n % 2 = 1) |>.card

def evenCount (T n : ℕ) : ℕ :=
  (Finset.range T).filter (fun i => Collatz.iter i n % 2 = 0) |>.card

def msbCarryCount (T n : ℕ) : ℕ :=
  (Finset.range T).filter (fun i => isMsbCarryStep (Collatz.iter i n) = true) |>.card

def nonSparseOddCount (T n : ℕ) : ℕ :=
  (Finset.range T).filter (fun i => Collatz.iter i n % 2 = 1 ∧ 3 ≤ oddCarry (Collatz.iter i n)) |>.card

def totalOddCarry (T n : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range T).filter (fun i => Collatz.iter i n % 2 = 1), oddCarry (Collatz.iter i n)

lemma oddCount_zero (n : ℕ) : oddCount 0 n = 0 := by simp [oddCount]
lemma evenCount_zero (n : ℕ) : evenCount 0 n = 0 := by simp [evenCount]
lemma msbCarryCount_zero (n : ℕ) : msbCarryCount 0 n = 0 := by simp [msbCarryCount]

lemma oddCount_succ (T n : ℕ) :
    oddCount (T + 1) n = oddCount T n + if Collatz.iter T n % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma evenCount_succ (T n : ℕ) :
    evenCount (T + 1) n = evenCount T n + if Collatz.iter T n % 2 = 0 then 1 else 0 := by
  unfold evenCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma msbCarryCount_succ (T n : ℕ) :
    msbCarryCount (T + 1) n =
      msbCarryCount T n + if isMsbCarryStep (Collatz.iter T n) = true then 1 else 0 := by
  unfold msbCarryCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma oddCount_add_evenCount (T n : ℕ) : oddCount T n + evenCount T n = T := by
  induction T with
  | zero => simp [oddCount_zero, evenCount_zero]
  | succ T ih =>
    rw [oddCount_succ, evenCount_succ]
    have hmod : Collatz.iter T n % 2 = 0 ∨ Collatz.iter T n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

lemma msbCarryCount_le_oddCount (T n : ℕ) : msbCarryCount T n ≤ oddCount T n := by
  unfold msbCarryCount oddCount
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, ((isMsbCarryStep_eq_true_iff _).mp hi.2).1⟩

/-- **FLAGSHIP THEOREM — Exact Bit-Length / MSB-Carry Conservation Law on Frozen `Collatz.iter`:**
For EVERY `n ≥ 1` and EVERY `T : ℕ`:
`bitLen (Collatz.iter T n) + evenCount T n = bitLen n + oddCount T n + msbCarryCount T n`. -/
theorem collatz_bitLen_msb_carry_conservation {n : ℕ} (hn : 0 < n) (T : ℕ) :
    bitLen (Collatz.iter T n) + evenCount T n =
      bitLen n + oddCount T n + msbCarryCount T n := by
  induction T with
  | zero => simp [Collatz.iter, oddCount_zero, evenCount_zero, msbCarryCount_zero]
  | succ T ih =>
    rw [collatz_iter_succ_right, oddCount_succ, evenCount_succ, msbCarryCount_succ]
    have hpos : 0 < Collatz.iter T n := collatz_iter_pos hn T
    have hmod : Collatz.iter T n % 2 = 0 ∨ Collatz.iter T n % 2 = 1 := by omega
    rcases hmod with hev | hodd
    · have hbl := bitLen_collatz_step_even hpos hev
      have hmsb : isMsbCarryStep (Collatz.iter T n) = false := by
        cases h : isMsbCarryStep (Collatz.iter T n) with
        | false => rfl
        | true =>
          have := ((isMsbCarryStep_eq_true_iff _).mp h).1
          omega
      simp only [hev, hmsb, ↓reduceIte, Bool.false_eq_true, add_zero]
      have hne1 : ¬ (0 = 1) := by decide
      simp only [hne1, ↓reduceIte, add_zero]
      omega
    · have hbl := bitLen_collatz_step_odd hodd
      have h10 : ¬ (1 = 0) := by decide
      simp only [hodd, h10, ↓reduceIte, add_zero]
      cases hmsb : isMsbCarryStep (Collatz.iter T n) <;> simp [hmsb] at hbl ⊢ <;> omega

/-- Every odd step is immediately followed by an even step, so `oddCount T n ≤ evenCount T n + 1`
(sharper: `oddCount T n ≤ evenCount T n` whenever `Collatz.iter T n` is odd!). -/
theorem collatz_oddCount_le_evenCount_add_one (n T : ℕ) :
    oddCount T n + (if Collatz.iter T n % 2 = 0 then 0 else 1) ≤
      evenCount T n + (if n % 2 = 0 then 0 else 1) := by
  induction T with
  | zero =>
    simp only [Collatz.iter, oddCount_zero, evenCount_zero, zero_add]
    exact le_rfl
  | succ T ih =>
    rw [collatz_iter_succ_right, oddCount_succ, evenCount_succ]
    have hmod : Collatz.iter T n % 2 = 0 ∨ Collatz.iter T n % 2 = 1 := by omega
    rcases hmod with hev | hodd
    · have h01 : ¬ (0 = 1) := by decide
      simp only [hev, h01, ↓reduceIte, add_zero] at ih ⊢
      by_cases hnext : Collatz.step (Collatz.iter T n) % 2 = 0 <;> simp [hnext] <;> omega
    · have h10 : ¬ (1 = 0) := by decide
      have hnext_ev : Collatz.step (Collatz.iter T n) % 2 = 0 := by
        unfold Collatz.step
        simp only [hodd, h10, ↓reduceIte]; omega
      simp only [hodd, h10, hnext_ev, ↓reduceIte, add_zero] at ih ⊢
      omega

/-- **Height-Growth Carry-Cost Law:** Every bit of height growth in frozen `Collatz.iter`
requires at least one MSB-carry step:
`bitLen (Collatz.iter T n) ≤ bitLen n + msbCarryCount T n + 1`. -/
theorem collatz_bitLen_le_add_msbCarry {n : ℕ} (hn : 0 < n) (T : ℕ) :
    bitLen (Collatz.iter T n) ≤ bitLen n + msbCarryCount T n + 1 := by
  have hcons := collatz_bitLen_msb_carry_conservation hn T
  have hodd := collatz_oddCount_le_evenCount_add_one n T
  split_ifs at hodd <;> omega

/-- **Two-Step No-Consecutive-Non-MSB-Carry Lemma:**
If `x` is odd and NOT an MSB-carry step, and `y = Collatz.iter 2 x = (3x + 1)/2` is odd,
then `y` is GUARANTEED to be an MSB-carry step! -/
theorem collatz_no_consecutive_non_msb_odd {x : ℕ}
    (hx : x % 2 = 1) (hnmsb : isMsbCarryStep x = false)
    (hy : Collatz.iter 2 x % 2 = 1) :
    isMsbCarryStep (Collatz.iter 2 x) = true := by
  have hpos : 0 < x := by omega
  have hbl_y : bitLen (Collatz.iter 2 x) = bitLen x := by
    have h := bitLen_collatz_iter2_odd hx
    simpa [hnmsb] using h
  have hy_eq : Collatz.iter 2 x = (3 * x + 1) / 2 := collatz_iter2_odd hx
  have hlo : 2 ^ (bitLen x - 1) ≤ x := two_pow_bitLen_sub_one_le hpos
  have hd : 1 ≤ bitLen x := bitLen_pos hpos
  have hpow1 : 2 ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have hpow2 : 2 ^ (bitLen x + 1) = 4 * 2 ^ (bitLen x - 1) := by
    rw [pow_succ', hpow1]; ring
  rw [isMsbCarryStep_eq_true_iff]
  refine ⟨hy, ?_⟩
  rw [hbl_y, hy_eq]
  -- 2 * ((3x + 1)/2) = 3x + 1 >= 3 * 2^(d-1) + 1
  -- So 2 * (3 * y + 1) = 3 * (3x + 1) + 2 = 9x + 5 >= 9 * 2^(d-1) + 5 > 8 * 2^(d-1) = 2 * 2^(d+1)
  omega

/-- 4-state potential function `carryPot x ∈ {0, 1, 2}` for proving the universal `1/3` MSB-carry rate:
- `2` if `x` is odd and NOT an MSB-carry step,
- `1` if `x` is odd and IS an MSB-carry step,
- `1` if `x` is even and `x / 2` is odd and NOT an MSB-carry step,
- `0` if `x` is even and (`x / 2` is even or an MSB-carry step). -/
def carryPot (x : ℕ) : ℕ :=
  if x % 2 = 1 then
    if isMsbCarryStep x then 1 else 2
  else
    if (x / 2) % 2 = 1 ∧ isMsbCarryStep (x / 2) = false then 1 else 0

lemma carryPot_le_two (x : ℕ) : carryPot x ≤ 2 := by
  unfold carryPot
  split_ifs <;> omega

/-- Potential invariant on frozen `Collatz.iter`:
`2 * oddCount T n + carryPot (Collatz.iter T n) ≤ 2 * msbCarryCount T n + evenCount T n + carryPot n`. -/
theorem collatz_carryPot_invariant (n T : ℕ) :
    2 * oddCount T n + carryPot (Collatz.iter T n) ≤
      2 * msbCarryCount T n + evenCount T n + carryPot n := by
  induction T with
  | zero => simp [Collatz.iter, oddCount_zero, evenCount_zero, msbCarryCount_zero]
  | succ T ih =>
    rw [collatz_iter_succ_right, oddCount_succ, evenCount_succ, msbCarryCount_succ]
    set x := Collatz.iter T n
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod with hev | hodd
    · -- x is even: step x = x / 2, Δ(odd)=0, Δ(msb)=0, Δ(even)=1
      have hstep : Collatz.step x = x / 2 := by simp [Collatz.step, hev]
      have h01 : ¬ (0 = 1) := by decide
      have hne1 : x % 2 ≠ 1 := by omega
      have hmsb_f : isMsbCarryStep x = false := by
        cases h : isMsbCarryStep x with
        | false => rfl
        | true => exfalso; exact hne1 ((isMsbCarryStep_eq_true_iff x).mp h).1
      simp only [hev, h01, hmsb_f, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [hstep]
      -- Check carryPot (x / 2) <= carryPot x + 1
      have hpot : carryPot (x / 2) ≤ carryPot x + 1 := by
        unfold carryPot
        simp only [hne1, ↓reduceIte]
        by_cases h1 : (x / 2) % 2 = 1
        · cases hm : isMsbCarryStep (x / 2) <;> simp [h1]
        · simp [h1]
          split_ifs <;> omega
      omega
    · -- x is odd: step x = 3x + 1 (even), (step x) / 2 = iter 2 x
      have h10 : ¬ (1 = 0) := by decide
      have hne0 : x % 2 ≠ 0 := by omega
      have hstep : Collatz.step x = 3 * x + 1 := by
        unfold Collatz.step; simp [hne0]
      have hstep_ne1 : Collatz.step x % 2 ≠ 1 := by rw [hstep]; omega
      simp only [hodd, h10, ↓reduceIte, add_zero]
      cases hmsb : isMsbCarryStep x with
      | true =>
        -- x is odd MSB-carry: Δ(2K) = 2, Δ(2M) = 2, carryPot x = 1, carryPot (step x) ≤ 1
        simp only [↓reduceIte]
        have hpx : carryPot x = 1 := by simp [carryPot, hodd, hmsb]
        have hps : carryPot (Collatz.step x) ≤ 1 := by
          unfold carryPot
          simp only [hstep_ne1, ↓reduceIte]
          split_ifs <;> omega
        omega
      | false =>
        -- x is odd NON-MSB-carry: Δ(2K) = 2, Δ(2M) = 0, carryPot x = 2, carryPot (step x) = 0!
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hpx : carryPot x = 2 := by simp [carryPot, hodd, hmsb]
        have hiter2 : Collatz.step x / 2 = Collatz.iter 2 x := by
          rw [hstep, collatz_iter2_odd hodd]
        have hps : carryPot (Collatz.step x) = 0 := by
          unfold carryPot
          simp only [hstep_ne1, ↓reduceIte, hiter2]
          have hnot : ¬ (Collatz.iter 2 x % 2 = 1 ∧ isMsbCarryStep (Collatz.iter 2 x) = false) := by
            rintro ⟨hy1, hyf⟩
            have hyt := collatz_no_consecutive_non_msb_odd hodd hmsb hy1
            rw [hyt] at hyf
            exact Bool.noConfusion hyf
          simp [hnot]
        omega

/-- **FLAGSHIP THEOREM — Universal `1/3` MSB-Carry Rate Theorem on Frozen `Collatz.iter`:**
For EVERY `n ≥ 1` and EVERY `T : ℕ`:
`oddCount T n + bitLen (Collatz.iter T n) ≤ 3 * msbCarryCount T n + bitLen n + 2`!
In particular, at EVERY step `T` where `Collatz.iter T n ≥ n`, at least `1/3` of all odd steps
(up to the tight additive constant `2`) MUST be MSB-carry steps! -/
theorem collatz_universal_msb_carry_rate {n : ℕ} (hn : 0 < n) (T : ℕ) :
    oddCount T n + bitLen (Collatz.iter T n) ≤
      3 * msbCarryCount T n + bitLen n + 2 := by
  have hcons := collatz_bitLen_msb_carry_conservation hn T
  have hpot := collatz_carryPot_invariant n T
  have hle2 := carryPot_le_two n
  omega

/-- Multiplicative lower bound on frozen `Collatz.iter`:
`3 ^ oddCount T n * n ≤ 2 ^ evenCount T n * Collatz.iter T n`, with strict `<`
whenever `1 ≤ oddCount T n`. -/
theorem collatz_iter_mult_lower_bound {n : ℕ} (hn : 0 < n) (T : ℕ) :
    3 ^ oddCount T n * n ≤ 2 ^ evenCount T n * Collatz.iter T n ∧
    (1 ≤ oddCount T n → 3 ^ oddCount T n * n < 2 ^ evenCount T n * Collatz.iter T n) := by
  induction T with
  | zero =>
    simp [Collatz.iter, oddCount_zero, evenCount_zero]
  | succ T ih =>
    rw [collatz_iter_succ_right, oddCount_succ, evenCount_succ]
    have hpos : 0 < Collatz.iter T n := collatz_iter_pos hn T
    have hmod : Collatz.iter T n % 2 = 0 ∨ Collatz.iter T n % 2 = 1 := by omega
    rcases hmod with hev | hodd
    · have hstep : Collatz.step (Collatz.iter T n) = Collatz.iter T n / 2 := by
        simp [Collatz.step, hev]
      have hne1 : ¬ (0 = 1) := by decide
      simp only [hev, hne1, ↓reduceIte, add_zero]
      rw [hstep, pow_succ]
      have h2mul : 2 * (Collatz.iter T n / 2) = Collatz.iter T n := by omega
      have hmul : 2 ^ evenCount T n * 2 * (Collatz.iter T n / 2) =
          2 ^ evenCount T n * Collatz.iter T n := by
        calc 2 ^ evenCount T n * 2 * (Collatz.iter T n / 2)
            = 2 ^ evenCount T n * (2 * (Collatz.iter T n / 2)) := by ring
          _ = 2 ^ evenCount T n * Collatz.iter T n := by rw [h2mul]
      rw [hmul]
      exact ih
    · have hstep : Collatz.step (Collatz.iter T n) = 3 * Collatz.iter T n + 1 := by
        unfold Collatz.step
        have hne : Collatz.iter T n % 2 ≠ 0 := by omega
        simp [hne]
      have h10 : ¬ (1 = 0) := by decide
      simp only [hodd, h10, ↓reduceIte, add_zero]
      rw [hstep, pow_succ]
      have h2pos : 0 < 2 ^ evenCount T n := Nat.two_pow_pos (evenCount T n)
      have hstrict : 3 ^ oddCount T n * 3 * n <
          2 ^ evenCount T n * (3 * Collatz.iter T n + 1) := by
        calc
          3 ^ oddCount T n * 3 * n = 3 * (3 ^ oddCount T n * n) := by ring
          _ ≤ 3 * (2 ^ evenCount T n * Collatz.iter T n) :=
                Nat.mul_le_mul_left 3 ih.1
          _ = 2 ^ evenCount T n * (3 * Collatz.iter T n) := by ring
          _ < 2 ^ evenCount T n * (3 * Collatz.iter T n + 1) := by
                rw [mul_add, mul_one]; omega
      exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- **FLAGSHIP THEOREM — Exact MSB-Carry Conservation & `31/53 > 58.49%` Density Law on ANY Cycle
of Frozen `Collatz.iter`:**
For any `n ≥ 1` and `T ≥ 1` with `Collatz.iter T n = n`:
1. `1 ≤ oddCount T n` and `3 ^ oddCount T n < 2 ^ evenCount T n`,
2. Exact conservation: `oddCount T n + msbCarryCount T n = evenCount T n`,
3. Sharp rational lower bound: `31 * oddCount T n < 53 * msbCarryCount T n`
   (in particular `1 ≤ msbCarryCount T n`: **zero-MSB-carry cycles are impossible**!). -/
theorem collatz_cycle_msb_carry_exact {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T)
    (hcyc : Collatz.iter T n = n) :
    1 ≤ oddCount T n ∧
    3 ^ oddCount T n < 2 ^ evenCount T n ∧
    oddCount T n + msbCarryCount T n = evenCount T n ∧
    31 * oddCount T n < 53 * msbCarryCount T n ∧
    1 ≤ msbCarryCount T n := by
  have hcons := collatz_bitLen_msb_carry_conservation hn T
  rw [hcyc] at hcons
  have hexact : oddCount T n + msbCarryCount T n = evenCount T n := by omega
  have hodd_pos : 1 ≤ oddCount T n := by
    by_contra h0
    have hk0 : oddCount T n = 0 := by omega
    have hsum := oddCount_add_evenCount T n
    have hs : evenCount T n = T := by omega
    -- If all steps are even, 2^T * n = n with T >= 1, impossible for n > 0!
    have hpow_even : ∀ k m, oddCount k m = 0 → 2 ^ k * Collatz.iter k m = m := by
      intro k
      induction k with
      | zero => intro m _; simp [Collatz.iter]
      | succ k ih =>
        intro m hok
        rw [oddCount_succ] at hok
        have hprev : oddCount k m = 0 := by omega
        have hevk : Collatz.iter k m % 2 = 0 := by
          by_cases h1 : Collatz.iter k m % 2 = 1
          · simp [h1] at hok
          · omega
        rw [collatz_iter_succ_right, pow_succ]
        have hstep : Collatz.step (Collatz.iter k m) = Collatz.iter k m / 2 := by
          simp [Collatz.step, hevk]
        rw [hstep]
        have h2 : 2 * (Collatz.iter k m / 2) = Collatz.iter k m := by omega
        calc 2 ^ k * 2 * (Collatz.iter k m / 2)
            = 2 ^ k * (2 * (Collatz.iter k m / 2)) := by ring
          _ = 2 ^ k * Collatz.iter k m := by rw [h2]
          _ = m := ih m hprev
    have heq := hpow_even T n hk0
    rw [hcyc] at heq
    have h2ge : 2 ≤ 2 ^ T := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hT
    nlinarith
  have hmult := (collatz_iter_mult_lower_bound hn T).2 hodd_pos
  rw [hcyc] at hmult
  have h3lt2 : 3 ^ oddCount T n < 2 ^ evenCount T n :=
    Nat.lt_of_mul_lt_mul_right hmult
  -- Lift 3^K < 2^S using 2^84 < 3^53:
  have h84_53 : (2 : ℕ) ^ 84 < 3 ^ 53 := by decide
  have hpow_lt : 2 ^ (84 * oddCount T n) < 2 ^ (53 * evenCount T n) := by
    calc
      2 ^ (84 * oddCount T n) = (2 ^ 84) ^ oddCount T n := by rw [pow_mul]
      _ < (3 ^ 53) ^ oddCount T n := Nat.pow_lt_pow_left h84_53 (by omega)
      _ = (3 ^ oddCount T n) ^ 53 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ evenCount T n) ^ 53 := Nat.pow_lt_pow_left h3lt2 (by decide)
      _ = 2 ^ (53 * evenCount T n) := by rw [← pow_mul, mul_comm]
  have hlin : 84 * oddCount T n < 53 * evenCount T n :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  have h31_53 : 31 * oddCount T n < 53 * msbCarryCount T n := by omega
  have hmsb_pos : 1 ≤ msbCarryCount T n := by omega
  exact ⟨hodd_pos, h3lt2, hexact, h31_53, hmsb_pos⟩

/-- **Zero-MSB-Carry Implies Boundedness:** If an orbit never triggers an MSB-carry step,
it is permanently trapped below `2 ^ (bitLen n + 1)`. -/
theorem collatz_zero_msb_carry_bounded {n : ℕ} (hn : 0 < n)
    (hzero : ∀ T, msbCarryCount T n = 0) :
    ∀ T, Collatz.iter T n < 2 ^ (bitLen n + 1) := by
  intro T
  have hbl := collatz_bitLen_le_add_msbCarry hn T
  rw [hzero T, add_zero] at hbl
  have hpos : 0 < Collatz.iter T n := collatz_iter_pos hn T
  exact lt_of_lt_of_le (lt_two_pow_bitLen hpos) (Nat.pow_le_pow_right (by decide) hbl)

/-- **Universal MSB-Carry Forcing:** EVERY positive integer `n ≥ 1` eventually hits an
MSB-carry step along frozen `Collatz.iter`! -/
theorem collatz_every_orbit_hits_msb_carry {n : ℕ} (hn : 0 < n) :
    ∃ T, isMsbCarryStep (Collatz.iter T n) = true := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ T, msbCarryCount T n = 0 := by
    intro T
    induction T with
    | zero => exact msbCarryCount_zero n
    | succ T ih =>
      rw [msbCarryCount_succ, ih]
      simp [hnone T]
  have hbdd := collatz_zero_msb_carry_bounded hn hzero
  -- Bounded orbit in Fin (2 ^ (bitLen n + 1)) must repeat by pigeonhole
  let B := 2 ^ (bitLen n + 1)
  let enc : Fin (B + 1) → Fin B := fun t => ⟨Collatz.iter t.val n, hbdd t.val⟩
  have hnotinj : ¬ Function.Injective enc := by
    intro hinj
    have hcard := Fintype.card_le_of_injective enc hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  have heq : Collatz.iter a.val n = Collatz.iter b.val n := congrArg Fin.val hab
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  obtain ⟨i, j, hij, hij_eq⟩ : ∃ i j, i < j ∧ Collatz.iter i n = Collatz.iter j n := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact ⟨a.val, b.val, hlt, heq⟩
    · exact ⟨b.val, a.val, hgt, heq.symm⟩
  -- Then y = iter i n lies on a cycle of period P = j - i >= 1
  let y := Collatz.iter i n
  have hy_pos : 0 < y := collatz_iter_pos hn i
  have hP : 1 ≤ j - i := by omega
  have hcyc : Collatz.iter (j - i) y = y := by
    change Collatz.iter (j - i) (Collatz.iter i n) = Collatz.iter i n
    rw [← collatz_iter_add, Nat.add_sub_cancel' (le_of_lt hij)]
    exact hij_eq.symm
  have hmsb_pos := (collatz_cycle_msb_carry_exact hy_pos hP hcyc).2.2.2.2
  -- Contradiction: msbCarryCount (j - i) y >= 1 implies some step t < j - i has MSB carry!
  have hne_empty : ((Finset.range (j - i)).filter (fun t => isMsbCarryStep (Collatz.iter t y) = true)).Nonempty :=
    Finset.card_pos.mp (by unfold msbCarryCount at hmsb_pos; omega)
  rcases hne_empty with ⟨t, ht⟩
  rw [Finset.mem_filter] at ht
  have hhit : isMsbCarryStep (Collatz.iter (i + t) n) = true := by
    rw [collatz_iter_add]; exact ht.2
  exact hnone (i + t) hhit

/-- **FLAGSHIP THEOREM — Quantitative Divergent-Orbit Carry-Forcing on Frozen `Collatz.iter`:**
If `n ≥ 1` has a divergent orbit (`∀ B, ∃ T, B ≤ Collatz.iter T n`), then:
1. `n` never reaches `1` (`∀ t, Collatz.iter t n ≠ 1`),
2. **Unbounded MSB-carry steps:** `∀ M, ∃ T, M ≤ msbCarryCount T n`,
3. **Explicit height-growth & `1/3` odd-step rate law:** at every time `T` with `B ≤ Collatz.iter T n` (`B ≥ 1`),
   `bitLen B ≤ bitLen n + msbCarryCount T n + 1` AND `oddCount T n + bitLen B ≤ 3 * msbCarryCount T n + bitLen n + 2`,
4. **Forced adjacent-`1`-bit carry at EVERY MSB-carry step:** every MSB-carry step `x = Collatz.iter i n`
   along the orbit has `oddCarry x ≥ 3` (`(x &&& (x / 2)) ≥ 1`), so `msbCarryCount T n ≤ nonSparseOddCount T n`
   for every `T` (hence non-sparse odd steps are also unbounded with rate `≥ 1/3` at every record peak)! -/
theorem collatz_divergent_msb_carry_forcing {n : ℕ} (hn : 0 < n)
    (hdiv : ∀ B, ∃ T, B ≤ Collatz.iter T n) :
    (∀ t, Collatz.iter t n ≠ 1) ∧
    (∀ M, ∃ T, M ≤ msbCarryCount T n) ∧
    (∀ B T, 1 ≤ B → B ≤ Collatz.iter T n →
      bitLen B ≤ bitLen n + msbCarryCount T n + 1 ∧
      oddCount T n + bitLen B ≤ 3 * msbCarryCount T n + bitLen n + 2) ∧
    (∀ i, isMsbCarryStep (Collatz.iter i n) = true → 3 ≤ oddCarry (Collatz.iter i n)) ∧
    (∀ T, msbCarryCount T n ≤ nonSparseOddCount T n) := by
  have hno1 : ∀ t, Collatz.iter t n ≠ 1 := by
    intro t ht
    -- If iter t n = 1, the orbit is bounded by max(iter 0..t, 4)
    have hper1 : ∀ k, Collatz.iter k 1 ≤ 4 := by
      intro k
      have hmod : Collatz.iter k 1 = Collatz.iter (k % 3) 1 := by
        have h3 : Collatz.iter 3 1 = 1 := by decide
        have hq : ∀ q, Collatz.iter (3 * q) 1 = 1 := by
          intro q
          induction q with
          | zero => rfl
          | succ q ih =>
            rw [Nat.mul_succ, collatz_iter_add, ih, h3]
        conv_lhs => rw [← Nat.div_add_mod k 3, collatz_iter_add, hq (k / 3)]
      rw [hmod]
      have hlt3 : k % 3 < 3 := Nat.mod_lt k (by decide)
      interval_cases (k % 3) <;> decide
    let M0 := (Finset.range (t + 1)).sup (fun i => Collatz.iter i n)
    rcases hdiv (max M0 4 + 1) with ⟨T, hT⟩
    by_cases hle : T ≤ t
    · have hmem : T ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
      have hsup : Collatz.iter T n ≤ M0 := Finset.le_sup (f := fun i => Collatz.iter i n) hmem
      omega
    · have hge : t ≤ T := by omega
      have hsplit : Collatz.iter T n = Collatz.iter (T - t) (Collatz.iter t n) := by
        rw [← collatz_iter_add, Nat.add_sub_cancel' hge]
      rw [ht] at hsplit
      have hb4 := hper1 (T - t)
      omega
  have hunbdd : ∀ M, ∃ T, M ≤ msbCarryCount T n := by
    intro M
    rcases hdiv (2 ^ (bitLen n + M + 1)) with ⟨T, hT⟩
    have hblB : bitLen (2 ^ (bitLen n + M + 1)) = bitLen n + M + 2 := by
      apply bitLen_eq_of_bounds (by omega)
      · simp
      · have hpow : 2 ^ (bitLen n + M + 2) = 2 * 2 ^ (bitLen n + M + 1) := by rw [pow_succ']
        have hpos := Nat.two_pow_pos (bitLen n + M + 1)
        omega
    have hmono := bitLen_mono hT
    have hle := collatz_bitLen_le_add_msbCarry hn T
    exact ⟨T, by omega⟩
  have hrate : ∀ B T, 1 ≤ B → B ≤ Collatz.iter T n →
      bitLen B ≤ bitLen n + msbCarryCount T n + 1 ∧
      oddCount T n + bitLen B ≤ 3 * msbCarryCount T n + bitLen n + 2 := by
    intro B T _ hBT
    have hmono := bitLen_mono hBT
    have h1 := collatz_bitLen_le_add_msbCarry hn T
    have h2 := collatz_universal_msb_carry_rate hn T
    exact ⟨by omega, by omega⟩
  have hge3 : ∀ i, isMsbCarryStep (Collatz.iter i n) = true → 3 ≤ oddCarry (Collatz.iter i n) := by
    intro i hmsb
    apply oddCarry_ge_three_of_ne_one
    intro hc1
    have hreach := (sparse_msb_carry_reaches_one hc1 hmsb).2
    rw [← collatz_iter_add] at hreach
    exact hno1 (i + (bitLen (Collatz.iter i n) + 2)) hreach
  have hns : ∀ T, msbCarryCount T n ≤ nonSparseOddCount T n := by
    intro T
    unfold msbCarryCount nonSparseOddCount
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, ((isMsbCarryStep_eq_true_iff _).mp hi.2).1, hge3 i hi.2⟩
  exact ⟨hno1, hunbdd, hrate, hge3, hns⟩

/-- **FLAGSHIP THEOREM — Quantitative Nontrivial-Cycle Carry-Obstruction on Frozen `Collatz.iter`:**
For ANY nontrivial cycle `Collatz.iter T n = n` (`n ≥ 1`, `T ≥ 1`, avoiding `1`):
1. Every MSB-carry step `x = Collatz.iter i n` MUST have `oddCarry x ≥ 3` (adjacent `1`-bits),
2. **Zero-Adjacent-Bit / Minimal-Carry Nontrivial Cycles Are Impossible:**
   it is IMPOSSIBLE that every odd step in the cycle has `oddCarry x = 1`,
3. **Over `31/53 > 58.49%` of all odd steps have adjacent `1`-bits:**
   `31 * oddCount T n < 53 * nonSparseOddCount T n`,
4. **Total Binary Carry Lower Bound:**
   `oddCount T n + 2 * msbCarryCount T n ≤ totalOddCarry T n`, hence
   **`115 * oddCount T n < 53 * totalOddCarry T n`** (average binary carry per odd step `> 115 / 53 ≈ 2.17`)! -/
theorem collatz_nontrivial_cycle_carry_obstruction {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T)
    (hcyc : Collatz.iter T n = n) (hno1 : ∀ i, Collatz.iter i n ≠ 1) :
    (∀ i, isMsbCarryStep (Collatz.iter i n) = true → 3 ≤ oddCarry (Collatz.iter i n)) ∧
    ¬ (∀ i < T, Collatz.iter i n % 2 = 1 → oddCarry (Collatz.iter i n) = 1) ∧
    31 * oddCount T n < 53 * nonSparseOddCount T n ∧
    oddCount T n + 2 * msbCarryCount T n ≤ totalOddCarry T n ∧
    115 * oddCount T n < 53 * totalOddCarry T n := by
  have hbase := collatz_cycle_msb_carry_exact hn hT hcyc
  have hge3 : ∀ i, isMsbCarryStep (Collatz.iter i n) = true → 3 ≤ oddCarry (Collatz.iter i n) := by
    intro i hmsb
    apply oddCarry_ge_three_of_ne_one
    intro hc1
    have hreach := (sparse_msb_carry_reaches_one hc1 hmsb).2
    rw [← collatz_iter_add] at hreach
    exact hno1 (i + (bitLen (Collatz.iter i n) + 2)) hreach
  have hmsb_le_ns : msbCarryCount T n ≤ nonSparseOddCount T n := by
    unfold msbCarryCount nonSparseOddCount
    apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, ((isMsbCarryStep_eq_true_iff _).mp hi.2).1, hge3 i hi.2⟩
  have h31_ns : 31 * oddCount T n < 53 * nonSparseOddCount T n := by
    have := hbase.2.2.2.1
    omega
  have hno_sparse : ¬ (∀ i < T, Collatz.iter i n % 2 = 1 → oddCarry (Collatz.iter i n) = 1) := by
    intro hall
    have hne : ((Finset.range T).filter (fun i => isMsbCarryStep (Collatz.iter i n) = true)).Nonempty :=
      Finset.card_pos.mp (by have := hbase.2.2.2.2; unfold msbCarryCount at this; omega)
    rcases hne with ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hodd := ((isMsbCarryStep_eq_true_iff _).mp hi.2).1
    have hc1 := hall i hi.1 hodd
    have hc3 := hge3 i hi.2
    omega
  -- Total binary carry lower bound: oddCarry >= 1 on every odd step, and >= 3 on every MSB-carry step
  have hsum_lb : oddCount T n + 2 * msbCarryCount T n ≤ totalOddCarry T n := by
    let oddSet := (Finset.range T).filter (fun i => Collatz.iter i n % 2 = 1)
    let msbSet := (Finset.range T).filter (fun i => isMsbCarryStep (Collatz.iter i n) = true)
    have hsub : msbSet ⊆ oddSet := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, ((isMsbCarryStep_eq_true_iff _).mp hi.2).1⟩
    have hpt : ∀ i ∈ oddSet,
        (1 + if i ∈ msbSet then 2 else 0) ≤ oddCarry (Collatz.iter i n) := by
      intro i hi
      split_ifs with hm
      · have hmsb : isMsbCarryStep (Collatz.iter i n) = true := (Finset.mem_filter.mp hm).2
        have := hge3 i hmsb
        omega
      · exact oddCarry_pos _
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, smul_eq_mul] at hsum1
    change oddCount T n + msbCarryCount T n * 2 ≤ totalOddCarry T n at hsum1
    omega
  have h115 : 115 * oddCount T n < 53 * totalOddCarry T n := by
    have := hbase.2.2.2.1
    omega
  exact ⟨hge3, hno_sparse, h31_ns, hsum_lb, h115⟩

end IntegerCarryForcing

/-!
===============================================================================
SECTION 5: AXIOM AUDIT FOR ALL PUBLIC THEOREMS
===============================================================================
-/

#print axioms X_mul_ffStepAB
#print axioms ffStep_odd_eq_add_divX
#print axioms ffStep_odd_add_one
#print axioms natToF2Poly_injective
#print axioms natToF2Poly_f2PolyToNat
#print axioms f2PolyToNat_natToF2Poly
#print axioms clOdd_eq_two_mul_xor_div2
#print axioms clStep_odd_eq_xor_div2
#print axioms natToF2Poly_clStepB
#print axioms natToF2Poly_clStep
#print axioms natToF2Poly_clIter
#print axioms natToF2Poly_clIterB
#print axioms natToF2Poly_clStep5
#print axioms natToF2Poly_clIter5
#print axioms ffStep_bitvector_isomorphism
#print axioms ffStep_natDegree_le
#print axioms ffStep_odd_natDegree_eq
#print axioms ffStep_even_natDegree_lt
#print axioms ffIter_natDegree_le
#print axioms eventually_repeating_of_natDegree_le
#print axioms ff_no_divergent_orbit
#print axioms ff_collatz_conjecture
#print axioms ff_no_nontrivial_cycle
#print axioms ffParityVec_eq_iff_coeff_eq
#print axioms ffAB_parity_bijection
#print axioms ff_parity_bijection
#print axioms ff5_parity_bijection
#print axioms ffAB_affine_iter
#print axioms ffAB_cycle_equation
#print axioms ff_cycle_equation
#print axioms ff5_cycle_equation
#print axioms ffStepB_natDegree_le
#print axioms ffIterB_natDegree_le
#print axioms ffStepB_no_divergent_orbit
#print axioms ffStepB_certified_nontrivial_cycles
#print axioms ffStep5_natDegree_le
#print axioms ffStep5_degree_growth_and_certified_cycles
#print axioms poly_add_pow_two_pow
#print axioms ff5_freshman_dream_unit
#print axioms ffStep5_freshman_dream_cycles
#print axioms ffStep5_infinitely_many_primitive_cycles
#print axioms carry_blindness_barrier
#print axioms add_eq_xor_add_two_mul_and
#print axioms collatz_odd_carry_decomp
#print axioms collatz_iter2_carry_decomp
#print axioms oddCarry_pos
#print axioms oddCarry_eq_one_iff
#print axioms oddCarry_ge_three_of_ne_one
#print axioms bitLen_clStep_odd
#print axioms sparse_odd_three_mul_lt
#print axioms sparse_msb_carry_reaches_one
#print axioms bitLen_collatz_step_even
#print axioms bitLen_collatz_step_odd
#print axioms bitLen_collatz_iter2_odd
#print axioms collatz_bitLen_msb_carry_conservation
#print axioms collatz_oddCount_le_evenCount_add_one
#print axioms collatz_bitLen_le_add_msbCarry
#print axioms collatz_no_consecutive_non_msb_odd
#print axioms collatz_carryPot_invariant
#print axioms collatz_universal_msb_carry_rate
#print axioms collatz_iter_mult_lower_bound
#print axioms collatz_cycle_msb_carry_exact
#print axioms collatz_zero_msb_carry_bounded
#print axioms collatz_every_orbit_hits_msb_carry
#print axioms collatz_divergent_msb_carry_forcing
#print axioms collatz_nontrivial_cycle_carry_obstruction

end Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
