import Collatz.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave 19C — Lagarias (1985) & Bernstein (1994) 2-Adic Shift Conjugacy, Böhm–Sontacchi (1978) Equivalence & Complete `ℤ`-Cycle Sign-Duality

This module delivers three iconic, 100% kernel-verified pillars directly connected to frozen
`Collatz.iter`, using strictly targeted already-built imports (zero monolithic `import Mathlib`,
zero measure theory or `p`-adic completion bloat, pure elementary `ℕ`/`ℤ`/`ℚ` arithmetic),
zero `sorry` / `admit` / `native_decide` / custom `axiom`, and zero warnings:

## Pillar 1 — Lagarias (1985) & Bernstein (1994) Exact 2-Adic Shift Conjugacy & Isometry on `ℤ / 2^K ℤ`
- **`terras_compressed_bridge`:** Exact step-count bridge `T_iter K n = Collatz.iter (K + onesCount K n) n`,
  exact parity-sum affine formula `2 ^ K * T_iter K n = 3 ^ (onesCount K n) * n + compressedCarry K n`,
  translation law `T_iter K (n + 2 ^ K * t) = T_iter K n + 3 ^ (onesCount K n) * t`, and
  `T_iter K n % 2` depends solely on `n % 2 ^ (K + 1)`.
- **`lagarias_parity_vector_bijection` (Lagarias 1985 Theorem B):** For every `K : ℕ`, `parityVec K`
  is `2^K`-periodic and restricts to a bijection on `Fin (2 ^ K)` (both injectivity and unique
  existence `∀ v < 2^K, ∃! n < 2^K, parityVec K n = v`).
- **`lagarias_two_adic_isometry`:** Exact 2-adic isometry `parityVec K m = parityVec K n ↔ m ≡ n [MOD 2^K]`,
  divisibility form `∀ j ≤ K, parityVec j m = parityVec j n ↔ 2^j ∣ Int.natAbs (m - n)`, and exact
  first-differing-bit law `v = twoVal (Int.natAbs (m - n))`.
- **`lagarias_shift_conjugacy`:** Exact conjugacy to the 2-adic right-shift:
  `parityVec K (T n) = parityVec (K + 1) n / 2` and `parityVec K (T_iter t n) = parityVec (K + t) n / 2^t`.
- **`bernstein_periodic_rational_cycle`:** For every nonempty binary word `w : List Bool` of length
  `L ≥ 1` with `k = w.count true` ones, `bernsteinRat w = wordBohmNum w / (2^L - 3^k)` lies in the
  2-adic localization `ℤ_{(2)}` (odd denominator), evolves by cyclic rotation
  `TRat_iter t (bernsteinRat w) = bernsteinRat (w.rotate t)`, realizes `w` periodically forever, and
  satisfies exact `L`-step periodicity `TRat_iter L (bernsteinRat w) = bernsteinRat w`.
- **`every_nat_two_adic_limit_of_rational_cycles`:** Every `n : ℕ` and every precision `K ≥ 1` is
  approximated mod `2^K` in `ℤ_{(2)}` (matching all `K` parity bits of `n`) by BOTH a minimal
  `K`-periodic rational cycle and a strictly positive (`x_w > 0`) rational `3n + 1` cycle.

## Pillar 2 — Böhm–Sontacchi (1978) Exact Equivalence & Small-Denominator Catalan Obstruction on Frozen `Collatz.iter`
- **`bohm_sontacchi_equivalence` (Böhm–Sontacchi 1978):** For every odd `n ≥ 1`,
  `(∃ t ≥ 1, Collatz.iter t n = n)` holds iff there exist `L ≥ 1`, `k ≥ 1`, and strictly increasing
  `0 ≤ d_0 < ... < d_{k-1} < L` with `3^k < 2^L` and
  `(2^L - 3^k) * n = ∑ j ∈ Finset.range k, 3^(k - 1 - j) * 2^(d j)`.
- **`bohm_sontacchi_nontrivial_correspondence`:** Exact characterization of nontrivial cycles `n > 1`
  as non-repeating words `w ≠ (List.replicate r [true, false]).flatten`.
- **`bohm_num_two_and_three_adic_valuations` & `bohm_sontacchi_cycle_uniqueness`:** For every
  strictly increasing `d_0 < ... < d_{k-1}` (`k ≥ 1`), `twoVal (bohmNum k d) = d 0`,
  `bohmNum k d % 2 = 1 ↔ d 0 = 0`, `¬ (3 ∣ bohmNum k d)`, and unique determination of `(k, d)` and
  `n` from `n mod 2^L` on length-`L` cycles.
- **`catalan_two_pow_sub_three_pow_eq_one` & `catalan_three_pow_sub_two_pow_eq_one`:** Purely
  elementary Levi ben Gerson / Catalan classification of `|2^L - 3^k| = 1`:
  `2^L - 3^k = 1 ↔ (k = 1 ∧ L = 2)` and `3^k - 2^L = 1 ↔ (k = 1 ∧ L = 1) ∨ (k = 2 ∧ L = 3)`.
- **`no_nontrivial_cycle_denominator_one`, `no_cycle_denominator_five_small_cases`, &
  `no_nontrivial_cycle_period_le_five`:** Zero nontrivial cycles with `2^L - 3^k = 1`, zero integer
  cycles with `2^L - 3^k = 5` for `k ≤ 3, L ≤ 5` (including all 10 triples at `(k, L) = (3, 5)`), and
  zero nontrivial compressed cycles of period `1 ≤ L ≤ 5`.

## Pillar 3 — Complete `ℤ`-Extension of `3n + 1` & Exact Negative-Integer / `3n - 1` Cycle Sign-Duality
- **`compressed_int_neg_duality`:** Exact sign duality `TInt_iter k (-(n : ℤ)) = -(TMinus_iter k n : ℤ)`
  on `ℕ`/`ℤ` and `TRat_iter k (-q) = -(TMinusRat_iter k q)` on `ℤ_{(2)}`.
- **`bernstein_denominator_sign_dichotomy`:** Exact sign law for every nonempty word `w` (`k ≥ 1`):
  `3^k < 2^L → 0 < bernsteinRat w` and `2^L < 3^k → bernsteinRat w < 0` (yielding a positive
  `3n - 1` rational cycle `-bernsteinRat w > 0`).
- **`five_known_int_collatz_cycles_certified`:** Full kernel certification of all five known
  pairwise-disjoint `ℤ`-cycles `{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`, and
  `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}`, their Bernstein formulas `x_w`, and
  their `3n - 1` duals.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi

open Collatz

/-! ## Section 0: Core Definitions and Elementary Arithmetic Helpers -/

/-- Elementary 2-adic valuation on `ℕ` (`twoVal 0 = 0`; for `m > 0`, largest `v` with `2^v ∣ m`). -/
def twoVal (m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else if m % 2 = 0 then 1 + twoVal (m / 2)
  else 0
termination_by m
decreasing_by omega

private lemma twoVal_zero : twoVal 0 = 0 := by
  rw [twoVal]; simp

private lemma twoVal_odd {m : ℕ} (h : m % 2 = 1) : twoVal m = 0 := by
  have h0 : m ≠ 0 := by omega
  rw [twoVal]; simp [h0, h]

private lemma twoVal_two_mul {m : ℕ} (hm : m ≠ 0) : twoVal (2 * m) = 1 + twoVal m := by
  have h0 : 2 * m ≠ 0 := by omega
  have he : (2 * m) % 2 = 0 := by omega
  rw [twoVal]
  simp [h0, he]

private lemma twoVal_pow_two_mul {a m : ℕ} (hm : m ≠ 0) :
    twoVal (2 ^ a * m) = a + twoVal m := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by ring
    have hne : 2 ^ a * m ≠ 0 := by positivity
    rw [hmul, twoVal_two_mul hne, ih]
    omega

private lemma twoVal_pow_two_mul_odd {a m : ℕ} (hm : m % 2 = 1) :
    twoVal (2 ^ a * m) = a := by
  have hne : m ≠ 0 := by omega
  rw [twoVal_pow_two_mul hne, twoVal_odd hm]
  omega

private lemma pow_two_twoVal_dvd (m : ℕ) : 2 ^ twoVal m ∣ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases he : m % 2 = 0
      · have hlt : m / 2 < m := by omega
        have hEq : m = 2 * (m / 2) := by omega
        have hne : m / 2 ≠ 0 := by omega
        have hv : twoVal m = 1 + twoVal (m / 2) := by
          conv_lhs => rw [hEq]
          exact twoVal_two_mul hne
        rw [hv, pow_add, pow_one]
        conv_rhs => rw [hEq]
        exact mul_dvd_mul_left 2 (ih (m / 2) hlt)
      · have ho : m % 2 = 1 := by omega
        rw [twoVal_odd ho]; simp

private lemma div_pow_two_twoVal_odd {m : ℕ} (hm : m ≠ 0) :
    (m / 2 ^ twoVal m) % 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m % 2 = 0
    · have hlt : m / 2 < m := by omega
      have hEq : m = 2 * (m / 2) := by omega
      have hne : m / 2 ≠ 0 := by omega
      have hv : twoVal m = 1 + twoVal (m / 2) := by
        conv_lhs => rw [hEq]
        exact twoVal_two_mul hne
      rw [hv, pow_add, pow_one]
      have hdiv : m / (2 * 2 ^ twoVal (m / 2)) = (m / 2) / 2 ^ twoVal (m / 2) := by
        set k := m / 2
        rw [hEq]
        exact Nat.mul_div_mul_left k (2 ^ twoVal k) (by omega)
      rw [hdiv]
      exact ih (m / 2) hlt hne
    · have ho : m % 2 = 1 := by omega
      rw [twoVal_odd ho]; simpa using ho

private lemma pow_two_dvd_iff_le_twoVal {m j : ℕ} (hm : m ≠ 0) :
    2 ^ j ∣ m ↔ j ≤ twoVal m := by
  constructor
  · intro hd
    by_contra hlt
    have hgt : twoVal m + 1 ≤ j := by omega
    have h1 : 2 ^ (twoVal m + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hgt
    have h2 : 2 ^ (twoVal m + 1) ∣ m := dvd_trans h1 hd
    have h3 : 2 ^ twoVal m ∣ m := pow_two_twoVal_dvd m
    rcases h3 with ⟨q, hq⟩
    have hq_eq : q = m / 2 ^ twoVal m := by
      set v := twoVal m
      rw [hq, Nat.mul_div_cancel_left q (by positivity)]
    have hodd : q % 2 = 1 := hq_eq ▸ div_pow_two_twoVal_odd hm
    rcases h2 with ⟨r, hr⟩
    have h4 : 2 ^ twoVal m * q = 2 ^ twoVal m * (2 * r) := by
      calc 2 ^ twoVal m * q = m := hq.symm
        _ = 2 ^ (twoVal m + 1) * r := hr
        _ = 2 ^ twoVal m * (2 * r) := by ring
    have hq2 : q = 2 * r := Nat.eq_of_mul_eq_mul_left (by positivity) h4
    omega
  · intro hle
    exact dvd_trans (Nat.pow_dvd_pow 2 hle) (pow_two_twoVal_dvd m)

/-- Standard compressed Collatz map on `ℕ`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `k`-fold iteration of `T` on `ℕ`. -/
def T_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => T_iter k (T n)

/-- Compressed Collatz map on `ℤ` (using Euclidean division/mod by 2). -/
def TInt (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- `k`-fold iteration of `TInt` on `ℤ`. -/
def TInt_iter : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => TInt_iter k (TInt x)

/-- Compressed `3n - 1` map on `ℕ`. -/
def TMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- `k`-fold iteration of `TMinus` on `ℕ`. -/
def TMinus_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => TMinus_iter k (TMinus n)

private lemma T_iter_zero (n : ℕ) : T_iter 0 n = n := rfl

private lemma T_iter_succ_left (k n : ℕ) : T_iter (k + 1) n = T_iter k (T n) := rfl

private lemma T_iter_succ_right (k n : ℕ) : T_iter (k + 1) n = T (T_iter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (T n)

private lemma T_iter_add (a b n : ℕ) : T_iter (a + b) n = T_iter b (T_iter a n) := by
  induction a generalizing n with
  | zero => simp [T_iter]
  | succ a ih =>
    rw [Nat.succ_add, T_iter_succ_left, T_iter_succ_left, ih (T n)]

private lemma Collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add, Collatz.iter, Collatz.iter, ih (Collatz.step n)]

private lemma Collatz_iter_succ_right (k n : ℕ) :
    Collatz.iter (k + 1) n = Collatz.step (Collatz.iter k n) := by
  rw [Collatz_iter_add k 1 n]; rfl

private lemma T_eq_Collatz_iter (n : ℕ) :
    T n = Collatz.iter (1 + n % 2) n := by
  by_cases h : n % 2 = 0
  · simp [T, h, Collatz.iter, Collatz.step]
  · have h1 : n % 2 = 1 := by omega
    have he : (3 * n + 1) % 2 = 0 := by omega
    simp [T, h1, Collatz.iter, Collatz.step, he]

/-- Number of odd steps among `T_iter 0 n, ..., T_iter (K - 1) n`. -/
def onesCount (K n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range K, T_iter i n % 2

/-- Exact `K`-bit parity vector integer `< 2 ^ K` of `n`. -/
def parityVec (K n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range K, (T_iter i n % 2) * 2 ^ i

/-- `K`-bit parity word `List Bool` of `n`. -/
def parityWord (K n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin K => decide (T_iter i.1 n % 2 = 1))

/-- Exact affine carry `compressedCarry K n` satisfying
    `2 ^ K * T_iter K n = 3 ^ (onesCount K n) * n + compressedCarry K n`. -/
def compressedCarry : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K + 1, n =>
    if T_iter K n % 2 = 0 then compressedCarry K n
    else 3 * compressedCarry K n + 2 ^ K

private lemma onesCount_zero (n : ℕ) : onesCount 0 n = 0 := by
  simp [onesCount]

private lemma onesCount_succ (K n : ℕ) :
    onesCount (K + 1) n = onesCount K n + T_iter K n % 2 := by
  simp [onesCount, Finset.sum_range_succ]

private lemma onesCount_eq_filter_card (K n : ℕ) :
    onesCount K n = ((Finset.range K).filter (fun i => T_iter i n % 2 = 1)).card := by
  induction K with
  | zero => simp [onesCount]
  | succ K ih =>
    rw [onesCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : T_iter K n % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
    · have h0 : T_iter K n % 2 = 0 := by omega
      simp [h0]

private lemma onesCount_le (K n : ℕ) : onesCount K n ≤ K := by
  rw [onesCount_eq_filter_card]
  calc ((Finset.range K).filter (fun i => T_iter i n % 2 = 1)).card
      ≤ (Finset.range K).card := Finset.card_filter_le _ _
    _ = K := Finset.card_range K

private lemma parityVec_zero (n : ℕ) : parityVec 0 n = 0 := by
  simp [parityVec]

private lemma parityVec_succ (K n : ℕ) :
    parityVec (K + 1) n = parityVec K n + (T_iter K n % 2) * 2 ^ K := by
  simp [parityVec, Finset.sum_range_succ]

private lemma parityVec_lt (K n : ℕ) : parityVec K n < 2 ^ K := by
  induction K with
  | zero => simp [parityVec]
  | succ K ih =>
    rw [parityVec_succ]
    have hb : T_iter K n % 2 ≤ 1 := by omega
    have hmul : (T_iter K n % 2) * 2 ^ K ≤ 2 ^ K := by
      calc (T_iter K n % 2) * 2 ^ K ≤ 1 * 2 ^ K := Nat.mul_le_mul_right _ hb
        _ = 2 ^ K := Nat.one_mul _
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
    omega

private lemma parityVec_bit_eq {K m n : ℕ} (h : parityVec K m = parityVec K n) :
    ∀ i < K, T_iter i m % 2 = T_iter i n % 2 := by
  induction K with
  | zero => intro i hi; omega
  | succ K ih =>
    rw [parityVec_succ, parityVec_succ] at h
    have hltm : parityVec K m < 2 ^ K := parityVec_lt K m
    have hltn : parityVec K n < 2 ^ K := parityVec_lt K n
    have hbm : T_iter K m % 2 < 2 := Nat.mod_lt _ (by omega)
    have hbn : T_iter K n % 2 < 2 := Nat.mod_lt _ (by omega)
    have htop : T_iter K m % 2 = T_iter K n % 2 := by
      have hdiv1 : (parityVec K m + (T_iter K m % 2) * 2 ^ K) / 2 ^ K = T_iter K m % 2 := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltm, Nat.zero_add]
      have hdiv2 : (parityVec K n + (T_iter K n % 2) * 2 ^ K) / 2 ^ K = T_iter K n % 2 := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltn, Nat.zero_add]
      rw [← hdiv1, h, hdiv2]
    have hlo : parityVec K m = parityVec K n := by
      rw [htop] at h; omega
    intro i hi
    by_cases hik : i < K
    · exact ih hlo i hik
    · have : i = K := by omega
      subst this; exact htop

private lemma parityVec_eq_iff_bits (K m n : ℕ) :
    parityVec K m = parityVec K n ↔ ∀ i < K, T_iter i m % 2 = T_iter i n % 2 := by
  constructor
  · exact parityVec_bit_eq
  · intro h
    simp only [parityVec]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]

private lemma onesCount_eq_of_bits {K m n : ℕ}
    (h : ∀ i < K, T_iter i m % 2 = T_iter i n % 2) :
    onesCount K m = onesCount K n := by
  simp only [onesCount]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact h i (Finset.mem_range.mp hi)

private lemma compressedCarry_eq_of_bits {K m n : ℕ}
    (h : ∀ i < K, T_iter i m % 2 = T_iter i n % 2) :
    compressedCarry K m = compressedCarry K n := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hpre : ∀ i < K, T_iter i m % 2 = T_iter i n % 2 := fun i hi => h i (by omega)
    have hK : T_iter K m % 2 = T_iter K n % 2 := h K (by omega)
    simp only [compressedCarry, hK, ih hpre]

private lemma two_mul_T (n : ℕ) :
    2 * T n = if n % 2 = 0 then n else 3 * n + 1 := by
  by_cases h : n % 2 = 0
  · simp [T, h]; omega
  · simp [T, h]; omega

private lemma T_add_two_mul (y s : ℕ) :
    T (y + 2 * s) = if y % 2 = 0 then T y + s else T y + 3 * s := by
  have hmod : (y + 2 * s) % 2 = y % 2 := by omega
  by_cases h : y % 2 = 0
  · simp [T, h, hmod]; omega
  · simp [T, h, hmod]; omega

private lemma T_iter_add_pow_two_mul (K n t : ℕ) :
    T_iter K (n + 2 ^ K * t) = T_iter K n + 3 ^ (onesCount K n) * t ∧
    (∀ i < K, T_iter i (n + 2 ^ K * t) % 2 = T_iter i n % 2) := by
  induction K generalizing t with
  | zero =>
    simp [T_iter, onesCount]
  | succ K ih =>
    have hsplit : n + 2 ^ (K + 1) * t = n + 2 ^ K * (2 * t) := by ring
    obtain ⟨hK, hbits⟩ := ih (2 * t)
    have hKe : T_iter K (n + 2 ^ (K + 1) * t) = T_iter K n + 2 * (3 ^ (onesCount K n) * t) := by
      rw [hsplit, hK]; ring
    have hmodK : T_iter K (n + 2 ^ (K + 1) * t) % 2 = T_iter K n % 2 := by
      rw [hKe]; omega
    constructor
    · rw [T_iter_succ_right, T_iter_succ_right, hKe, T_add_two_mul, onesCount_succ]
      by_cases h : T_iter K n % 2 = 0
      · simp [h]
      · have h1 : T_iter K n % 2 = 1 := by omega
        simp [h1]; ring
    · intro i hi
      by_cases hik : i < K
      · rw [hsplit]; exact hbits i hik
      · have : i = K := by omega
        subst this; exact hmodK

private lemma T_iter_eq_Collatz_iter (K n : ℕ) :
    T_iter K n = Collatz.iter (K + onesCount K n) n := by
  induction K with
  | zero => simp [T_iter, onesCount, Collatz.iter]
  | succ K ih =>
    rw [T_iter_succ_right, onesCount_succ]
    have hidx : K + 1 + (onesCount K n + T_iter K n % 2) =
        (K + onesCount K n) + (1 + T_iter K n % 2) := by omega
    rw [hidx, Collatz_iter_add, ← ih, T_eq_Collatz_iter]

private lemma compressed_affine_identity (K n : ℕ) :
    2 ^ K * T_iter K n = 3 ^ (onesCount K n) * n + compressedCarry K n := by
  induction K with
  | zero => simp [T_iter, onesCount, compressedCarry]
  | succ K ih =>
    rw [T_iter_succ_right, onesCount_succ, compressedCarry]
    have hmul : 2 ^ (K + 1) * T (T_iter K n) = 2 ^ K * (2 * T (T_iter K n)) := by ring
    rw [hmul, two_mul_T]
    by_cases h : T_iter K n % 2 = 0
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih
    · have h1 : T_iter K n % 2 = 1 := by omega
      simp only [h1, show (1 = 0) = False by decide, ↓reduceIte]
      calc 2 ^ K * (3 * T_iter K n + 1)
          = 3 * (2 ^ K * T_iter K n) + 2 ^ K := by ring
        _ = 3 * (3 ^ onesCount K n * n + compressedCarry K n) + 2 ^ K := by rw [ih]
        _ = 3 ^ (onesCount K n + 1) * n + (3 * compressedCarry K n + 2 ^ K) := by ring

/-! ## Section 1 (Pillar 1A): Lagarias (1985) 2-Adic Bijection, Isometry & Shift Conjugacy -/

/-- **Pillar 1.1 (`terras_compressed_bridge`):**
Exact step-count bridge from compressed `T_iter` to frozen `Collatz.iter`, exact parity-sum affine
identity, exact `2^K`-translation law, and dependence of `T_iter K n % 2` solely on `n % 2^(K+1)`. -/
theorem terras_compressed_bridge (K n : ℕ) :
    T_iter K n = Collatz.iter (K + onesCount K n) n ∧
    2 ^ K * T_iter K n = 3 ^ (onesCount K n) * n + compressedCarry K n ∧
    (∀ t : ℕ, T_iter K (n + 2 ^ K * t) = T_iter K n + 3 ^ (onesCount K n) * t) ∧
    T_iter K (n % 2 ^ (K + 1)) % 2 = T_iter K n % 2 := by
  refine ⟨T_iter_eq_Collatz_iter K n, compressed_affine_identity K n,
    fun t => (T_iter_add_pow_two_mul K n t).1, ?_⟩
  have hdiv : n = n % 2 ^ (K + 1) + 2 ^ (K + 1) * (n / 2 ^ (K + 1)) := by
    have := Nat.mod_add_div n (2 ^ (K + 1))
    omega
  have hbit := (T_iter_add_pow_two_mul (K + 1) (n % 2 ^ (K + 1)) (n / 2 ^ (K + 1))).2 K (by omega)
  rw [← hdiv] at hbit
  exact hbit.symm

private lemma parityVec_add_pow_two_mul (K n t : ℕ) :
    parityVec K (n + 2 ^ K * t) = parityVec K n := by
  rw [parityVec_eq_iff_bits]
  exact (T_iter_add_pow_two_mul K n t).2

private lemma parityVec_mod (K n : ℕ) :
    parityVec K (n % 2 ^ K) = parityVec K n := by
  have hdiv : n = n % 2 ^ K + 2 ^ K * (n / 2 ^ K) := by
    have := Nat.mod_add_div n (2 ^ K)
    omega
  conv_rhs => rw [hdiv]
  exact (parityVec_add_pow_two_mul K (n % 2 ^ K) (n / 2 ^ K)).symm

private lemma coprime_three_pow_two_pow (c K : ℕ) : Nat.Coprime (3 ^ c) (2 ^ K) :=
  (show Nat.Coprime 3 2 by decide).pow c K

private lemma parityVec_eq_iff_modEq (K m n : ℕ) :
    parityVec K m = parityVec K n ↔ m ≡ n [MOD 2 ^ K] := by
  constructor
  · intro h
    have hbits := parityVec_bit_eq h
    have hc : onesCount K m = onesCount K n := onesCount_eq_of_bits hbits
    have hcarry : compressedCarry K m = compressedCarry K n := compressedCarry_eq_of_bits hbits
    have hm := compressed_affine_identity K m
    have hn := compressed_affine_identity K n
    rw [hc, hcarry] at hm
    have hmod_add :
        3 ^ onesCount K n * m + compressedCarry K n ≡
          3 ^ onesCount K n * n + compressedCarry K n [MOD 2 ^ K] := by
      rw [← hm, ← hn]
      show (2 ^ K * T_iter K m) % 2 ^ K = (2 ^ K * T_iter K n) % 2 ^ K
      simp
    have hmod_mul : 3 ^ onesCount K n * m ≡ 3 ^ onesCount K n * n [MOD 2 ^ K] :=
      Nat.ModEq.add_right_cancel' (compressedCarry K n) hmod_add
    exact Nat.ModEq.cancel_left_of_coprime (coprime_three_pow_two_pow (onesCount K n) K).symm hmod_mul
  · intro hmod
    rw [← parityVec_mod K m, ← parityVec_mod K n]
    rw [hmod]

/-- Restriction of `parityVec K` to `Fin (2 ^ K) → Fin (2 ^ K)`. -/
def parityVecFin (K : ℕ) (x : Fin (2 ^ K)) : Fin (2 ^ K) :=
  ⟨parityVec K x.1, parityVec_lt K x.1⟩

/-- **Pillar 1.2 (`lagarias_parity_vector_bijection`, Lagarias 1985 Theorem B):**
For every `K : ℕ`, `parityVec K` is `2^K`-periodic and restricts to a bijection on `Fin (2 ^ K)`. -/
theorem lagarias_parity_vector_bijection (K : ℕ) :
    (∀ n t : ℕ, parityVec K (n + 2 ^ K * t) = parityVec K n) ∧
    Function.Bijective (parityVecFin K) ∧
    (∀ m n : ℕ, m < 2 ^ K → n < 2 ^ K → parityVec K m = parityVec K n → m = n) ∧
    (∀ v : ℕ, v < 2 ^ K → ∃! n : ℕ, n < 2 ^ K ∧ parityVec K n = v) := by
  have hinj_nat : ∀ m n : ℕ, m < 2 ^ K → n < 2 ^ K → parityVec K m = parityVec K n → m = n := by
    intro m n hm hn hEq
    have hmod : m ≡ n [MOD 2 ^ K] := (parityVec_eq_iff_modEq K m n).mp hEq
    change m % 2 ^ K = n % 2 ^ K at hmod
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hmod
    exact hmod
  have hinj_fin : Function.Injective (parityVecFin K) := by
    intro x y hxy
    apply Fin.ext
    exact hinj_nat x.1 y.1 x.2 y.2 (congrArg Fin.val hxy)
  have hbij : Function.Bijective (parityVecFin K) :=
    Finite.injective_iff_bijective.mp hinj_fin
  refine ⟨parityVec_add_pow_two_mul K, hbij, hinj_nat, ?_⟩
  intro v hv
  obtain ⟨x, hx⟩ := hbij.2 ⟨v, hv⟩
  refine ⟨x.1, ⟨x.2, congrArg Fin.val hx⟩, ?_⟩
  rintro n ⟨hn, hnv⟩
  exact hinj_nat n x.1 hn x.2 (hnv.trans (congrArg Fin.val hx).symm)

private lemma modEq_iff_dvd_natAbs_sub (M m n : ℕ) :
    m ≡ n [MOD M] ↔ M ∣ Int.natAbs ((m : ℤ) - (n : ℤ)) := by
  constructor
  · intro h
    have hZ : ((m : ℤ) ≡ (n : ℤ) [ZMOD (M : ℤ)]) := Int.natCast_modEq_iff.mpr h
    have hdZ : (M : ℤ) ∣ (m : ℤ) - (n : ℤ) := Int.modEq_iff_dvd.mp hZ.symm
    exact Int.ofNat_dvd_left.mp hdZ
  · intro hd
    have hdZ : (M : ℤ) ∣ (m : ℤ) - (n : ℤ) := Int.ofNat_dvd_left.mpr hd
    have hZ : ((m : ℤ) ≡ (n : ℤ) [ZMOD (M : ℤ)]) := (Int.modEq_iff_dvd.mpr hdZ).symm
    exact Int.natCast_modEq_iff.mp hZ

/-- **Pillar 1.3 (`lagarias_two_adic_isometry`):**
Exact 2-adic isometry of `parityVec K`: agreement of the first `j` parity bits is equivalent to
congruence mod `2^j`, and whenever `m % 2^K ≠ n % 2^K`, the very first bit where `parityVec K m`
and `parityVec K n` differ is `twoVal (Int.natAbs (m - n))`. -/
theorem lagarias_two_adic_isometry (K m n : ℕ) :
    (parityVec K m = parityVec K n ↔ m ≡ n [MOD 2 ^ K]) ∧
    (∀ j ≤ K, parityVec j m = parityVec j n ↔ 2 ^ j ∣ Int.natAbs ((m : ℤ) - (n : ℤ))) ∧
    (m % 2 ^ K ≠ n % 2 ^ K →
      let v := twoVal (Int.natAbs ((m : ℤ) - (n : ℤ)))
      v < K ∧
      parityVec v m = parityVec v n ∧
      (∀ i < v, T_iter i m % 2 = T_iter i n % 2) ∧
      T_iter v m % 2 ≠ T_iter v n % 2) := by
  refine ⟨parityVec_eq_iff_modEq K m n, ?_, ?_⟩
  · intro j _
    rw [parityVec_eq_iff_modEq, modEq_iff_dvd_natAbs_sub]
  · intro hne
    set d : ℕ := Int.natAbs ((m : ℤ) - (n : ℤ))
    have hd0 : d ≠ 0 := by
      intro h0
      have hmn : m = n := by omega
      exact hne (by rw [hmn])
    have hndvdK : ¬ (2 ^ K ∣ d) := by
      intro hdK
      have hmod : m ≡ n [MOD 2 ^ K] := (modEq_iff_dvd_natAbs_sub (2 ^ K) m n).mpr hdK
      exact hne hmod
    have hvlt : twoVal d < K := by
      by_contra hge
      have hle : K ≤ twoVal d := by omega
      exact hndvdK ((pow_two_dvd_iff_le_twoVal hd0).mpr hle)
    have hveq : parityVec (twoVal d) m = parityVec (twoVal d) n := by
      rw [parityVec_eq_iff_modEq, modEq_iff_dvd_natAbs_sub]
      exact pow_two_twoVal_dvd d
    have hvbits : ∀ i < twoVal d, T_iter i m % 2 = T_iter i n % 2 :=
      parityVec_bit_eq hveq
    have hvdiff : T_iter (twoVal d) m % 2 ≠ T_iter (twoVal d) n % 2 := by
      intro heq
      have hsucc : parityVec (twoVal d + 1) m = parityVec (twoVal d + 1) n := by
        rw [parityVec_succ, parityVec_succ, hveq, heq]
      have hdsucc : 2 ^ (twoVal d + 1) ∣ d :=
        (modEq_iff_dvd_natAbs_sub (2 ^ (twoVal d + 1)) m n).mp
          ((parityVec_eq_iff_modEq (twoVal d + 1) m n).mp hsucc)
      have hle := (pow_two_dvd_iff_le_twoVal hd0).mp hdsucc
      omega
    exact ⟨hvlt, hveq, hvbits, hvdiff⟩

private lemma parityVec_succ_shift (K n : ℕ) :
    parityVec (K + 1) n = n % 2 + 2 * parityVec K (T n) := by
  simp only [parityVec]
  rw [Finset.sum_range_succ', pow_zero, mul_one, T_iter_zero]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [T_iter_succ_left]
  ring

/-- **Pillar 1.4 (`lagarias_shift_conjugacy`):**
Exact conjugacy of `T` to the 2-adic right-shift `σ(v) = v / 2` on parity vectors. -/
theorem lagarias_shift_conjugacy (K n : ℕ) :
    parityVec (K + 1) n = n % 2 + 2 * parityVec K (T n) ∧
    parityVec K (T n) = parityVec (K + 1) n / 2 ∧
    (∀ t : ℕ, parityVec K (T_iter t n) = parityVec (K + t) n / 2 ^ t) := by
  have h1 := parityVec_succ_shift K n
  have h2 : parityVec K (T n) = parityVec (K + 1) n / 2 := by
    rw [h1]
    have hm : n % 2 < 2 := Nat.mod_lt n (by omega)
    omega
  refine ⟨h1, h2, ?_⟩
  clear h1 h2
  intro t
  induction t generalizing n with
  | zero => simp [T_iter]
  | succ t ih =>
    rw [T_iter_succ_left, ih (T n)]
    have hstep : parityVec (K + t) (T n) = parityVec (K + t + 1) n / 2 := by
      have hs := parityVec_succ_shift (K + t) n
      have hm : n % 2 < 2 := Nat.mod_lt n (by omega)
      rw [hs]; omega
    rw [hstep, Nat.div_div_eq_div_mul]
    have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by ring
    have hidx : K + t + 1 = K + (t + 1) := by omega
    rw [hpow, hidx]

/-! ## Section 2 (Pillar 1B): Bernstein (1994) Periodic Rational Cycles & 2-Adic Density in `ℤ_{(2)}` -/

/-- A rational number lies in the 2-adic localization `ℤ_{(2)}` iff its reduced denominator is odd. -/
def IsTwoAdicInt (q : ℚ) : Prop :=
  q.den % 2 = 1

/-- 2-adic parity of a rational in `ℤ_{(2)}` (`true` iff odd numerator). -/
def ratParity (q : ℚ) : Bool :=
  decide (q.num % 2 ≠ 0)

/-- Compressed Collatz map on `ℤ_{(2)} ⊆ ℚ`. -/
def TRat (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q + 1) / 2

/-- `k`-fold iteration of `TRat` on `ℚ`. -/
def TRat_iter : ℕ → ℚ → ℚ
  | 0, q => q
  | k + 1, q => TRat_iter k (TRat q)

/-- Compressed `3n - 1` map on `ℤ_{(2)} ⊆ ℚ`. -/
def TMinusRat (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q - 1) / 2

/-- `k`-fold iteration of `TMinusRat` on `ℚ`. -/
def TMinusRat_iter : ℕ → ℚ → ℚ
  | 0, q => q
  | k + 1, q => TMinusRat_iter k (TMinusRat q)

/-- Exact Böhm–Sontacchi / Bernstein numerator directly on a binary parity word `w : List Bool`. -/
def wordBohmNum : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * wordBohmNum w
  | true :: w => 3 ^ (w.count true) + 2 * wordBohmNum w

/-- Exact Böhm–Sontacchi numerator from an index function `d : ℕ → ℕ` of `k` odd steps. -/
def bohmNum (k : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (d j)

/-- Strictly increasing list of indices where `w : List Bool` is `true`. -/
def onesIndices : List Bool → List ℕ
  | [] => []
  | false :: w => (onesIndices w).map (· + 1)
  | true :: w => 0 :: (onesIndices w).map (· + 1)

/-- Exact Bernstein denominator `(2^L : ℤ) - (3^k : ℤ)` for a binary word `w`. -/
def wordDen (w : List Bool) : ℤ :=
  (2 ^ w.length : ℤ) - (3 ^ (w.count true) : ℤ)

/-- Exact Bernstein periodic rational `x_w = wordBohmNum w / (2^L - 3^k) ∈ ℤ_{(2)}`. -/
def bernsteinRat (w : List Bool) : ℚ :=
  (wordBohmNum w : ℚ) / (wordDen w : ℚ)

private lemma wordDen_odd {w : List Bool} (hw : 1 ≤ w.length) :
    wordDen w % 2 ≠ 0 := by
  unfold wordDen
  have h2 : (2 ^ w.length : ℤ) % 2 = 0 := by
    have hL : w.length = (w.length - 1) + 1 := by omega
    rw [hL, pow_succ]
    omega
  have h3 : (3 ^ (w.count true) : ℤ) % 2 = 1 := by
    induction w.count true with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  omega

private lemma wordDen_ne_zero {w : List Bool} (hw : 1 ≤ w.length) :
    wordDen w ≠ 0 := by
  have ho := wordDen_odd hw
  intro h0
  rw [h0] at ho
  exact ho rfl

private lemma rat_div_odd_den_props (a b : ℤ) (hb : b % 2 ≠ 0) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    IsTwoAdicInt q ∧ (q.num % 2 = 0 ↔ a % 2 = 0) := by
  intro q
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hb; exact hb rfl
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hqden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have hcrossQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    field_simp [hqden0, hbQ] at hq_eq
    linarith
  have hcrossZ : q.num * b = a * (q.den : ℤ) := by
    exact_mod_cast hcrossQ
  have hdvd_nat : q.den ∣ b.natAbs := by
    have h1 : q.den ∣ (a * (q.den : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left q.den a.natAbs
    rw [← hcrossZ, Int.natAbs_mul] at h1
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hden_odd : q.den % 2 = 1 := by
    by_contra hne
    have h2den : 2 ∣ q.den := by omega
    have h2b : 2 ∣ b.natAbs := dvd_trans h2den hdvd_nat
    have h2bZ : (2 : ℤ) ∣ b := Int.ofNat_dvd_left.mpr h2b
    omega
  refine ⟨hden_odd, ?_⟩
  have hmod : (q.num * b) % 2 = (a * (q.den : ℤ)) % 2 := congrArg (· % 2) hcrossZ
  have hb1 : b % 2 = 1 := by omega
  have hd1 : (q.den : ℤ) % 2 = 1 := by omega
  have hlhs : (q.num * b) % 2 = q.num % 2 := by
    rw [Int.mul_emod, hb1, mul_one, Int.emod_emod]
  have hrhs : (a * (q.den : ℤ)) % 2 = a % 2 := by
    rw [Int.mul_emod, hd1, mul_one, Int.emod_emod]
  rw [hlhs, hrhs] at hmod
  rw [hmod]

private lemma wordBohmNum_append_false (w : List Bool) :
    wordBohmNum (w ++ [false]) = wordBohmNum w := by
  induction w with
  | nil => simp [wordBohmNum]
  | cons b w ih =>
    cases b
    · simp [wordBohmNum, ih]
    · simp [wordBohmNum, ih, List.count_append]

private lemma wordBohmNum_append_true (w : List Bool) :
    wordBohmNum (w ++ [true]) = 3 * wordBohmNum w + 2 ^ w.length := by
  induction w with
  | nil => simp [wordBohmNum]
  | cons b w ih =>
    cases b
    · simp only [List.cons_append, wordBohmNum, List.length_cons, ih]
      ring
    · simp only [List.cons_append, wordBohmNum, List.length_cons, List.count_append,
        List.count_cons_self, List.count_nil, ih]
      ring

private lemma wordBohmNum_append_replicate_false (w : List Bool) (m : ℕ) :
    wordBohmNum (w ++ List.replicate m false) = wordBohmNum w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrep : List.replicate (m + 1) false = List.replicate m false ++ [false] :=
      List.replicate_succ'
    rw [hrep, ← List.append_assoc, wordBohmNum_append_false, ih]

private lemma wordBohmNum_parityWord (K n : ℕ) :
    wordBohmNum (parityWord K n) = compressedCarry K n := by
  induction K with
  | zero => simp [parityWord, wordBohmNum, compressedCarry]
  | succ K ih =>
    have hpw : parityWord (K + 1) n =
        parityWord K n ++ [decide (T_iter K n % 2 = 1)] := by
      unfold parityWord
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hpw, compressedCarry]
    have hlen : (parityWord K n).length = K := by simp [parityWord]
    by_cases h : T_iter K n % 2 = 0
    · simp [h, wordBohmNum_append_false, ih]
    · have h1 : T_iter K n % 2 = 1 := by omega
      have ht : decide (T_iter K n % 2 = 1) = true := by simp [h1]
      simp [h, ht, wordBohmNum_append_true, ih, hlen]

private lemma count_true_parityWord (K n : ℕ) :
    (parityWord K n).count true = onesCount K n := by
  induction K with
  | zero => simp [parityWord, onesCount]
  | succ K ih =>
    have hpw : parityWord (K + 1) n =
        parityWord K n ++ [decide (T_iter K n % 2 = 1)] := by
      unfold parityWord
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [hpw, List.count_append, ih, onesCount_succ]
    by_cases h : T_iter K n % 2 = 1
    · simp [h]
    · have h0 : T_iter K n % 2 = 0 := by omega
      simp [h0]

private lemma onesIndices_length (w : List Bool) :
    (onesIndices w).length = w.count true := by
  induction w with
  | nil => simp [onesIndices]
  | cons b w ih =>
    cases b <;> simp [onesIndices, ih]

private lemma wordBohmNum_eq_bohmNum_onesIndices (w : List Bool) :
    wordBohmNum w = bohmNum (onesIndices w).length (fun j => (onesIndices w).getD j 0) := by
  induction w with
  | nil => simp [wordBohmNum, bohmNum, onesIndices]
  | cons b w ih =>
    cases b
    · simp only [wordBohmNum, onesIndices, List.length_map, bohmNum] at ih ⊢
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < (onesIndices w).length := Finset.mem_range.mp hj
      have hget : ((onesIndices w).map (· + 1)).getD j 0 = (onesIndices w).getD j 0 + 1 := by
        simp [List.getD_eq_getElem?_getD, hj']
      rw [hget]
      ring
    · simp only [wordBohmNum, onesIndices, List.length_cons, List.length_map, bohmNum] at ih ⊢
      rw [Finset.sum_range_succ', ← onesIndices_length w]
      simp only [Nat.sub_zero, List.getD_cons_zero, pow_zero, mul_one]
      rw [add_comm, ih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < (onesIndices w).length := Finset.mem_range.mp hj
      have hsub : (onesIndices w).length + 1 - 1 - (j + 1) = (onesIndices w).length - 1 - j := by
        omega
      have hget : (0 :: (onesIndices w).map (· + 1)).getD (j + 1) 0 =
          (onesIndices w).getD j 0 + 1 := by
        simp [List.getD_eq_getElem?_getD, hj']
      rw [hsub, hget]
      ring

private lemma TRat_bernsteinRat_cons (b : Bool) (w : List Bool) :
    IsTwoAdicInt (bernsteinRat (b :: w)) ∧
    ratParity (bernsteinRat (b :: w)) = b ∧
    TRat (bernsteinRat (b :: w)) = bernsteinRat (w ++ [b]) := by
  have hlen : 1 ≤ (b :: w).length := by simp
  have hden_odd : wordDen (b :: w) % 2 ≠ 0 := wordDen_odd hlen
  have hden_ne : wordDen (b :: w) ≠ 0 := wordDen_ne_zero hlen
  have hden_eq : wordDen (w ++ [b]) = wordDen (b :: w) := by
    unfold wordDen
    simp [List.count_append]
    cases b <;> simp
  have hprops := rat_div_odd_den_props (wordBohmNum (b :: w) : ℤ) (wordDen (b :: w)) hden_odd
  have hq_def : ((wordBohmNum (b :: w) : ℤ) : ℚ) / (wordDen (b :: w) : ℚ) =
      bernsteinRat (b :: w) := by
    simp [bernsteinRat]
  rw [hq_def] at hprops
  refine ⟨hprops.1, ?_, ?_⟩
  · cases b
    · have heven : ((wordBohmNum (false :: w) : ℤ) % 2) = 0 := by
        simp [wordBohmNum]
      have hnum0 : (bernsteinRat (false :: w)).num % 2 = 0 := hprops.2.mpr heven
      simp [ratParity, hnum0]
    · have h3odd : (3 ^ (w.count true) : ℤ) % 2 = 1 := by
        induction w.count true with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have hodd : ((wordBohmNum (true :: w) : ℤ) % 2) ≠ 0 := by
        simp only [wordBohmNum, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
        omega
      have hnum1 : (bernsteinRat (true :: w)).num % 2 ≠ 0 := by
        intro h0; exact hodd (hprops.2.mp h0)
      simp [ratParity, hnum1]
  · have hdenQ : (wordDen (b :: w) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
    cases b
    · have heven : ((wordBohmNum (false :: w) : ℤ) % 2) = 0 := by simp [wordBohmNum]
      have hnum0 : (bernsteinRat (false :: w)).num % 2 = 0 := hprops.2.mpr heven
      rw [TRat]
      simp only [hnum0, ↓reduceIte]
      simp only [bernsteinRat, hden_eq, wordBohmNum, wordBohmNum_append_false, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp [hdenQ]
    · have h3odd : (3 ^ (w.count true) : ℤ) % 2 = 1 := by
        induction w.count true with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have hodd : ((wordBohmNum (true :: w) : ℤ) % 2) ≠ 0 := by
        simp only [wordBohmNum, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
        omega
      have hnum1 : (bernsteinRat (true :: w)).num % 2 ≠ 0 := by
        intro h0; exact hodd (hprops.2.mp h0)
      rw [TRat]
      simp only [hnum1, ↓reduceIte]
      simp only [bernsteinRat, hden_eq, wordBohmNum, wordBohmNum_append_true]
      have hden_expand : (wordDen (true :: w) : ℚ) =
          (2 : ℚ) ^ (w.length + 1) - (3 : ℚ) ^ (w.count true + 1) := by
        unfold wordDen
        simp
      field_simp [hdenQ]
      rw [hden_expand]
      push_cast
      ring

private lemma TRat_bernsteinRat_rotate1 {w : List Bool} (hw : 1 ≤ w.length) :
    IsTwoAdicInt (bernsteinRat w) ∧
    ratParity (bernsteinRat w) = w[0]'(by omega) ∧
    TRat (bernsteinRat w) = bernsteinRat (w.rotate 1) := by
  cases w with
  | nil => simp at hw
  | cons b w' =>
    have hrot : (b :: w').rotate 1 = w' ++ [b] := by
      simp [List.rotate_cons_succ]
    rw [hrot]
    exact TRat_bernsteinRat_cons b w'

/-- **Pillar 1.5 (`bernstein_periodic_rational_cycle`):**
Every nonempty binary word `w` of length `L ≥ 1` generates an exact periodic rational `3n + 1`
cycle `bernsteinRat w ∈ ℤ_{(2)}` evolving by cyclic rotation and repeating parity pattern `w`
forever. -/
theorem bernstein_periodic_rational_cycle (w : List Bool) (hw : 1 ≤ w.length) :
    wordDen w % 2 ≠ 0 ∧
    IsTwoAdicInt (bernsteinRat w) ∧
    (∀ t : ℕ, TRat_iter t (bernsteinRat w) = bernsteinRat (w.rotate t)) ∧
    (∀ t : ℕ, IsTwoAdicInt (TRat_iter t (bernsteinRat w)) ∧
      ratParity (TRat_iter t (bernsteinRat w)) = w[t % w.length]'(Nat.mod_lt _ (by omega))) ∧
    TRat_iter w.length (bernsteinRat w) = bernsteinRat w ∧
    wordBohmNum w = bohmNum (onesIndices w).length (fun j => (onesIndices w).getD j 0) := by
  have hrot_iter : ∀ t : ℕ, TRat_iter t (bernsteinRat w) = bernsteinRat (w.rotate t) := by
    intro t
    induction t generalizing w with
    | zero => simp [TRat_iter]
    | succ t ih =>
      rw [TRat_iter]
      have h1 := (TRat_bernsteinRat_rotate1 hw).2.2
      rw [h1]
      have hw1 : 1 ≤ (w.rotate 1).length := by simpa using hw
      rw [ih (w.rotate 1) hw1, List.rotate_rotate, Nat.add_comm]
  refine ⟨wordDen_odd hw, (TRat_bernsteinRat_rotate1 hw).1, hrot_iter, ?_, ?_,
    wordBohmNum_eq_bohmNum_onesIndices w⟩
  · intro t
    rw [hrot_iter t]
    have hwt : 1 ≤ (w.rotate t).length := by simpa using hw
    have hstep := TRat_bernsteinRat_rotate1 hwt
    refine ⟨hstep.1, ?_⟩
    rw [hstep.2.1]
    rw [List.getElem_rotate]
    simp
  · rw [hrot_iter w.length, List.rotate_length]

/-- **Pillar 1.6 (`every_nat_two_adic_limit_of_rational_cycles`):**
2-adic density of rational `3n + 1` cycles in `ℤ_{(2)}`: for every `n : ℕ` and every `K ≥ 1`,
both the minimal `K`-periodic word `w = parityWord K n` and the strictly positive rational cycle
word `w_pos = parityWord K n ++ [true] ++ List.replicate (2 * K) false` generate periodic rational
cycles matching `n` mod `2^K` in `ℤ_{(2)}` and matching all `K` parity bits of `n`. -/
theorem every_nat_two_adic_limit_of_rational_cycles (n K : ℕ) (hK : 1 ≤ K) :
    let w := parityWord K n
    (w.length = K ∧
      wordDen w % 2 ≠ 0 ∧
      TRat_iter K (bernsteinRat w) = bernsteinRat w ∧
      wordDen w * (n : ℤ) ≡ (wordBohmNum w : ℤ) [ZMOD (2 ^ K : ℤ)] ∧
      (∀ i < K, ratParity (TRat_iter i (bernsteinRat w)) = decide (T_iter i n % 2 = 1))) ∧
    (∃ w_pos : List Bool,
      1 ≤ w_pos.length ∧
      1 ≤ w_pos.count true ∧
      0 < wordDen w_pos ∧
      wordDen w_pos % 2 ≠ 0 ∧
      0 < bernsteinRat w_pos ∧
      TRat_iter w_pos.length (bernsteinRat w_pos) = bernsteinRat w_pos ∧
      wordDen w_pos * (n : ℤ) ≡ (wordBohmNum w_pos : ℤ) [ZMOD (2 ^ K : ℤ)] ∧
      (∀ i < K, ratParity (TRat_iter i (bernsteinRat w_pos)) = decide (T_iter i n % 2 = 1))) := by
  intro w
  have hw_len : w.length = K := by simp [w, parityWord]
  have hw_pos : 1 ≤ w.length := by omega
  have hw_cnt : w.count true = onesCount K n := count_true_parityWord K n
  have hw_num : wordBohmNum w = compressedCarry K n := wordBohmNum_parityWord K n
  have hcyc := bernstein_periodic_rational_cycle w hw_pos
  have haff : (2 ^ K : ℤ) * (T_iter K n : ℤ) =
      (3 ^ (onesCount K n) : ℤ) * (n : ℤ) + (compressedCarry K n : ℤ) := by
    exact_mod_cast compressed_affine_identity K n
  have hmod1 : wordDen w * (n : ℤ) ≡ (wordBohmNum w : ℤ) [ZMOD (2 ^ K : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(T_iter K n : ℤ) - (n : ℤ), ?_⟩
    unfold wordDen
    rw [hw_len, hw_cnt, hw_num]
    linarith
  have hbits1 : ∀ i < K, ratParity (TRat_iter i (bernsteinRat w)) = decide (T_iter i n % 2 = 1) := by
    intro i hi
    have hb := (hcyc.2.2.2.1 i).2
    rw [hb]
    simp [w, parityWord, Nat.mod_eq_of_lt hi]
  refine ⟨⟨hw_len, hcyc.1, by rw [← hw_len]; exact hcyc.2.2.2.2.1, hmod1, hbits1⟩, ?_⟩
  -- Strictly positive rational cycle approximant of length 3*K + 1
  let w_pos : List Bool := w ++ [true] ++ List.replicate (2 * K) false
  have hL : w_pos.length = 3 * K + 1 := by
    simp [w_pos, hw_len]; omega
  have hL_ge : 1 ≤ w_pos.length := by omega
  have hk : w_pos.count true = onesCount K n + 1 := by
    simp [w_pos, List.count_append, List.count_replicate, hw_cnt]
  have hk_ge : 1 ≤ w_pos.count true := by omega
  have hnum_pos_eq : wordBohmNum w_pos = 3 * compressedCarry K n + 2 ^ K := by
    simp only [w_pos]
    rw [wordBohmNum_append_replicate_false, wordBohmNum_append_true, hw_num, hw_len]
  have hpow_lt : 3 ^ (w_pos.count true) < 2 ^ w_pos.length := by
    rw [hk, hL]
    have h1 : 3 ^ (onesCount K n + 1) ≤ 3 ^ (K + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (onesCount_le K n))
    have h2 : 3 ^ (K + 1) < 4 ^ (K + 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    have h3 : 4 ^ (K + 1) = 2 ^ (2 * K + 2) := by
      calc 4 ^ (K + 1) = (2 ^ 2) ^ (K + 1) := by norm_num
        _ = 2 ^ (2 * (K + 1)) := by rw [← pow_mul]
        _ = 2 ^ (2 * K + 2) := by ring
    have h4 : 2 ^ (2 * K + 2) ≤ 2 ^ (3 * K + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hden_pos : 0 < wordDen w_pos := by
    unfold wordDen
    have hltZ : (3 ^ w_pos.count true : ℤ) < (2 ^ w_pos.length : ℤ) := by exact_mod_cast hpow_lt
    linarith
  have hrat_pos : 0 < bernsteinRat w_pos := by
    unfold bernsteinRat
    have hnum_gt : (0 : ℚ) < (wordBohmNum w_pos : ℚ) := by
      rw [hnum_pos_eq]
      have : 0 < 3 * compressedCarry K n + 2 ^ K := by positivity
      exact_mod_cast this
    have hden_gt : (0 : ℚ) < (wordDen w_pos : ℚ) := by exact_mod_cast hden_pos
    exact div_pos hnum_gt hden_gt
  have hcyc_pos := bernstein_periodic_rational_cycle w_pos hL_ge
  have hmod_pos : wordDen w_pos * (n : ℤ) ≡ (wordBohmNum w_pos : ℤ) [ZMOD (2 ^ K : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨3 * (T_iter K n : ℤ) + 1 - (2 ^ (2 * K + 1) : ℤ) * (n : ℤ), ?_⟩
    unfold wordDen
    rw [hL, hk, hnum_pos_eq]
    have hpow_split : (2 : ℤ) ^ (3 * K + 1) = (2 : ℤ) ^ K * (2 : ℤ) ^ (2 * K + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow3 : (3 : ℤ) ^ (onesCount K n + 1) = 3 * (3 : ℤ) ^ (onesCount K n) := by
      rw [pow_succ]; ring
    push_cast
    rw [hpow_split, hpow3]
    linarith
  have hbits_pos : ∀ i < K,
      ratParity (TRat_iter i (bernsteinRat w_pos)) = decide (T_iter i n % 2 = 1) := by
    intro i hi
    have hb := (hcyc_pos.2.2.2.1 i).2
    have himod : i % w_pos.length = i := Nat.mod_eq_of_lt (by omega)
    rw [hb]
    have hlt_w : i < w.length := by omega
    have hlt_pos : i < w_pos.length := by omega
    have hidx : w_pos[i % w_pos.length]'(Nat.mod_lt _ (by omega)) = w[i]'hlt_w := by
      have hmod_step : w_pos[i % w_pos.length]'(Nat.mod_lt _ (by omega)) = w_pos[i]'hlt_pos := by
        congr 1
      rw [hmod_step]
      simp only [w_pos, List.append_assoc]
      exact List.getElem_append_left hlt_w
    rw [hidx]
    simp [w, parityWord]
  exact ⟨w_pos, hL_ge, hk_ge, hden_pos, hcyc_pos.1, hrat_pos, hcyc_pos.2.2.2.2.1, hmod_pos, hbits_pos⟩

/-! ## Section 3 (Pillar 2): Böhm–Sontacchi (1978) Equivalence, Valuations & Catalan Obstruction -/

private lemma TRat_natCast (n : ℕ) : TRat (n : ℚ) = (T n : ℚ) := by
  have hnum : ((n : ℚ).num) = (n : ℤ) := Rat.num_natCast n
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    simp only [TRat, hnum, hZ, ↓reduceIte, T, h]
    have hmul : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) := by
      have : n = 2 * (n / 2) := by omega
      exact_mod_cast this
    rw [hmul]; ring
  · have hZ : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [TRat, hnum, hZ, ↓reduceIte, T, h]
    have hmul : 3 * (n : ℚ) + 1 = 2 * (((3 * n + 1) / 2 : ℕ) : ℚ) := by
      have : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
      exact_mod_cast this
    rw [hmul]; ring

private lemma TRat_iter_natCast (t n : ℕ) : TRat_iter t (n : ℚ) = (T_iter t n : ℚ) := by
  induction t generalizing n with
  | zero => simp [TRat_iter, T_iter]
  | succ t ih =>
    rw [TRat_iter, T_iter_succ_left, TRat_natCast, ih (T n)]

private lemma Collatz_iter_odd_hits_T_iter (t n : ℕ) (hodd : Collatz.iter t n % 2 = 1) :
    ∃ L : ℕ, L + onesCount L n = t ∧ T_iter L n = Collatz.iter t n := by
  -- Show by induction on L that if L + onesCount L n ≤ t, we can step until equality.
  suffices h : ∀ d L : ℕ, L + onesCount L n + d = t →
      ∃ L' : ℕ, L' + onesCount L' n = t ∧ T_iter L' n = Collatz.iter t n by
    exact h t 0 (by simp [onesCount])
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L hEq
    by_cases hd0 : d = 0
    · refine ⟨L, by omega, ?_⟩
      rw [T_iter_eq_Collatz_iter]
      congr 1; omega
    · by_cases hTe : T_iter L n % 2 = 0
      · have hnext : (L + 1) + onesCount (L + 1) n + (d - 1) = t := by
          rw [onesCount_succ, hTe]; omega
        exact ih (d - 1) (by omega) (L + 1) hnext
      · have hTo : T_iter L n % 2 = 1 := by omega
        by_cases hd1 : d = 1
        · -- Impossible: t = (L + onesCount L n) + 1 lands on 3*(T_iter L n) + 1, which is even!
          have ht : t = (L + onesCount L n) + 1 := by omega
          rw [ht, Collatz_iter_succ_right, ← T_iter_eq_Collatz_iter] at hodd
          simp [Collatz.step, hTo] at hodd
          omega
        · have hnext : (L + 1) + onesCount (L + 1) n + (d - 2) = t := by
            rw [onesCount_succ, hTo]; omega
          exact ih (d - 2) (by omega) (L + 1) hnext

private lemma onesIndices_strictMono (w : List Bool) :
    ∀ i j, i < j → j < (onesIndices w).length →
      (onesIndices w).getD i 0 < (onesIndices w).getD j 0 := by
  induction w with
  | nil => intro i j _ hj; simp [onesIndices] at hj
  | cons b w ih =>
    cases b
    · intro i j hij hj
      simp only [onesIndices, List.length_map] at hj ⊢
      have hi : i < (onesIndices w).length := by omega
      have hgi : ((onesIndices w).map (· + 1)).getD i 0 = (onesIndices w).getD i 0 + 1 := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hgj : ((onesIndices w).map (· + 1)).getD j 0 = (onesIndices w).getD j 0 + 1 := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hgi, hgj]
      exact Nat.add_lt_add_right (ih i j hij hj) 1
    · intro i j hij hj
      simp only [onesIndices, List.length_cons, List.length_map] at hj ⊢
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < (onesIndices w).length := by omega
        have hgj : (0 :: (onesIndices w).map (· + 1)).getD (j' + 1) 0 =
            (onesIndices w).getD j' 0 + 1 := by
          simp [List.getD_eq_getElem?_getD, hj']
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, hgj]
          omega
        | succ i' =>
          have hi' : i' < (onesIndices w).length := by omega
          have hgi : (0 :: (onesIndices w).map (· + 1)).getD (i' + 1) 0 =
              (onesIndices w).getD i' 0 + 1 := by
            simp [List.getD_eq_getElem?_getD, hi']
          rw [hgi, hgj]
          exact Nat.add_lt_add_right (ih i' j' (by omega) hj') 1

private lemma onesIndices_lt_length (w : List Bool) :
    ∀ j < (onesIndices w).length, (onesIndices w).getD j 0 < w.length := by
  induction w with
  | nil => intro j hj; simp [onesIndices] at hj
  | cons b w ih =>
    cases b
    · intro j hj
      simp only [onesIndices, List.length_map, List.length_cons] at hj ⊢
      have hgj : ((onesIndices w).map (· + 1)).getD j 0 = (onesIndices w).getD j 0 + 1 := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      exact Nat.add_lt_add_right (ih j hj) 1
    · intro j hj
      simp only [onesIndices, List.length_cons, List.length_map] at hj ⊢
      cases j with
      | zero => simp
      | succ j' =>
        have hj' : j' < (onesIndices w).length := by omega
        have hgj : (0 :: (onesIndices w).map (· + 1)).getD (j' + 1) 0 =
            (onesIndices w).getD j' 0 + 1 := by
          simp [List.getD_eq_getElem?_getD, hj']
        rw [hgj]
        exact Nat.add_lt_add_right (ih j' hj') 1

/-- Construct a length-`L` binary word whose `true` indices are exactly `{d 0, ..., d (k-1)}`. -/
private def wordFromIndices (L k : ℕ) (d : ℕ → ℕ) : List Bool :=
  List.ofFn (fun i : Fin L => decide (∃ j ∈ Finset.range k, d j = i.1))

private lemma wordFromIndices_onesIndices (L k : ℕ) (d : ℕ → ℕ)
    (hmono : ∀ i j, i < j → j < k → d i < d j)
    (hlt : ∀ j < k, d j < L) :
    onesIndices (wordFromIndices L k d) = List.ofFn (fun j : Fin k => d j) := by
  induction L generalizing k d with
  | zero =>
    have hk0 : k = 0 := by
      by_contra h
      have := hlt 0 (by omega)
      omega
    subst hk0
    simp [wordFromIndices, onesIndices]
  | succ L ih =>
    have hcons : wordFromIndices (L + 1) k d =
        decide (∃ j ∈ Finset.range k, d j = 0) ::
          List.ofFn (fun i : Fin L => decide (∃ j ∈ Finset.range k, d j = i.1 + 1)) := by
      unfold wordFromIndices
      rw [List.ofFn_succ]
      rfl
    rw [hcons]
    by_cases h0 : ∃ j ∈ Finset.range k, d j = 0
    · -- Since d is strictly increasing, d 0 = 0 and k ≥ 1!
      obtain ⟨j0, hj0_mem, hj0_eq⟩ := h0
      have hj0_lt : j0 < k := Finset.mem_range.mp hj0_mem
      have hk_pos : 1 ≤ k := by omega
      have hd0 : d 0 = 0 := by
        by_cases hjz : j0 = 0
        · subst hjz; exact hj0_eq
        · have := hmono 0 j0 (by omega) hj0_lt; omega
      have hdec : decide (∃ j ∈ Finset.range k, d j = 0) = true :=
        decide_eq_true ⟨j0, hj0_mem, hj0_eq⟩
      rw [hdec, onesIndices]
      let d' : ℕ → ℕ := fun j => d (j + 1) - 1
      have hpos : ∀ j < k - 1, 1 ≤ d (j + 1) := by
        intro j hj
        have := hmono 0 (j + 1) (by omega) (by omega)
        omega
      have htail_eq :
          List.ofFn (fun i : Fin L => decide (∃ j ∈ Finset.range k, d j = i.1 + 1)) =
            wordFromIndices L (k - 1) d' := by
        unfold wordFromIndices
        congr 1; funext i
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj, hdj⟩
          have hjlt : j < k := Finset.mem_range.mp hj
          have hjne : j ≠ 0 := by intro h; subst h; omega
          refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [d']
          have : j - 1 + 1 = j := by omega
          rw [this]; omega
        · rintro ⟨j, hj, hdj⟩
          have hjlt : j < k - 1 := Finset.mem_range.mp hj
          have hp := hpos j hjlt
          refine ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [d'] at hdj
          omega
      rw [htail_eq]
      have hih := ih (k - 1) d'
        (by
          intro i j hij hj
          have h1 := hmono (i + 1) (j + 1) (by omega) (by omega)
          have hp1 := hpos i (by omega)
          have hp2 := hpos j hj
          simp only [d']; omega)
        (by
          intro j hj
          have h1 := hlt (j + 1) (by omega)
          have hp := hpos j hj
          simp only [d']; omega)
      rw [hih, List.map_ofFn]
      have hk_eq : k = (k - 1) + 1 := by omega
      apply List.ext_getElem
      · simp; omega
      · intro idx hi1 hi2
        cases idx with
        | zero => simp [hd0]
        | succ idx' =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, Function.comp_apply, d']
          have hp := hpos idx' (by simp at hi1; omega)
          omega
    · have hdec : decide (∃ j ∈ Finset.range k, d j = 0) = false := decide_eq_false h0
      rw [hdec, onesIndices]
      have hpos : ∀ j < k, 1 ≤ d j := by
        intro j hj
        by_contra h
        exact h0 ⟨j, Finset.mem_range.mpr hj, by omega⟩
      let d' : ℕ → ℕ := fun j => d j - 1
      have htail_eq :
          List.ofFn (fun i : Fin L => decide (∃ j ∈ Finset.range k, d j = i.1 + 1)) =
            wordFromIndices L k d' := by
        unfold wordFromIndices
        congr 1; funext i
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj, hdj⟩
          refine ⟨j, hj, ?_⟩
          simp only [d']; omega
        · rintro ⟨j, hj, hdj⟩
          have hp := hpos j (Finset.mem_range.mp hj)
          refine ⟨j, hj, ?_⟩
          simp only [d'] at hdj; omega
      rw [htail_eq]
      have hih := ih k d'
        (by
          intro i j hij hj
          have h1 := hmono i j hij hj
          have hp1 := hpos i (by omega)
          have hp2 := hpos j hj
          simp only [d']; omega)
        (by
          intro j hj
          have h1 := hlt j hj
          have hp := hpos j hj
          simp only [d']; omega)
      rw [hih, List.map_ofFn]
      apply List.ext_getElem
      · simp
      · intro idx hi1 hi2
        simp only [List.getElem_ofFn, Function.comp_apply, d']
        have hp := hpos idx (by simp at hi2; exact hi2)
        omega

private lemma single_le_sum_nat {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → ℕ) {a : α} (ha : a ∈ s) : f a ≤ ∑ x ∈ s, f x := by
  rw [← Finset.add_sum_erase s f ha]
  omega

private lemma bohmNum_pos {k : ℕ} {d : ℕ → ℕ} (hk : 1 ≤ k) :
    0 < bohmNum k d := by
  unfold bohmNum
  have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hterm : 0 < 3 ^ (k - 1 - 0) * 2 ^ (d 0) := by positivity
  have hle := single_le_sum_nat (fun j => 3 ^ (k - 1 - j) * 2 ^ (d j)) hmem
  omega

/-- **Pillar 2.1 (`bohm_sontacchi_equivalence`, Böhm–Sontacchi 1978 Theorem):**
For every odd `n ≥ 1`, `n` lies on a periodic orbit of frozen `Collatz.iter` if and only if
`n` satisfies the exact Böhm–Sontacchi Diophantine cycle equation. -/
theorem bohm_sontacchi_equivalence (n : ℕ) (hn : n % 2 = 1) :
    (∃ t : ℕ, 1 ≤ t ∧ Collatz.iter t n = n) ↔
    (∃ (L k : ℕ) (d : ℕ → ℕ),
      1 ≤ L ∧ 1 ≤ k ∧
      (∀ i j, i < j → j < k → d i < d j) ∧
      (∀ j < k, d j < L) ∧
      3 ^ k < 2 ^ L ∧
      (2 ^ L - 3 ^ k) * n = bohmNum k d) := by
  constructor
  · rintro ⟨t, ht, hcyc⟩
    have hodd_t : Collatz.iter t n % 2 = 1 := by rw [hcyc]; exact hn
    obtain ⟨L, hLt, hTL⟩ := Collatz_iter_odd_hits_T_iter t n hodd_t
    rw [hcyc] at hTL
    have hL_pos : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      rw [hL0, onesCount_zero] at hLt
      omega
    let w := parityWord L n
    have hw_len : w.length = L := by simp [w, parityWord]
    have hw_cnt : w.count true = onesCount L n := count_true_parityWord L n
    set k := onesCount L n with hk_def
    have hk_pos : 1 ≤ k := by
      have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      have hle : T_iter 0 n % 2 ≤ onesCount L n :=
        single_le_sum_nat (fun i => T_iter i n % 2) h0
      simp only [T_iter_zero] at hle
      omega
    let d : ℕ → ℕ := fun j => (onesIndices w).getD j 0
    have hidx_len : (onesIndices w).length = k := by
      rw [onesIndices_length, hw_cnt]
    have hbohm_eq : compressedCarry L n = bohmNum k d := by
      rw [← wordBohmNum_parityWord L n, wordBohmNum_eq_bohmNum_onesIndices w, hidx_len]
    have haff := compressed_affine_identity L n
    rw [hTL, ← hk_def, hbohm_eq] at haff
    have hpos_num : 0 < bohmNum k d := bohmNum_pos hk_pos
    have hpow_lt : 3 ^ k < 2 ^ L := by
      by_contra hge
      have hle : 2 ^ L ≤ 3 ^ k := by omega
      have hmul : 2 ^ L * n ≤ 3 ^ k * n := Nat.mul_le_mul_right n hle
      omega
    have hdioph : (2 ^ L - 3 ^ k) * n = bohmNum k d := by
      rw [Nat.sub_mul]
      omega
    refine ⟨L, k, d, hL_pos, hk_pos, ?_, ?_, hpow_lt, hdioph⟩
    · intro i j hij hj
      exact onesIndices_strictMono w i j hij (by rw [hidx_len]; exact hj)
    · intro j hj
      have := onesIndices_lt_length w j (by rw [hidx_len]; exact hj)
      rwa [hw_len] at this
  · rintro ⟨L, k, d, hL, hk, hmono, hlt, hpow_lt, hdioph⟩
    let w := wordFromIndices L k d
    have hw_len : w.length = L := by simp [w, wordFromIndices]
    have hones : onesIndices w = List.ofFn (fun j : Fin k => d j) :=
      wordFromIndices_onesIndices L k d hmono hlt
    have hw_cnt : w.count true = k := by
      rw [← onesIndices_length w, hones, List.length_ofFn]
    have hw_num : wordBohmNum w = bohmNum k d := by
      rw [wordBohmNum_eq_bohmNum_onesIndices w, hones]
      simp only [List.length_ofFn, bohmNum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have hget : (List.ofFn (fun i : Fin k => d i)).getD j 0 = d j := by
        simp [List.getD_eq_getElem?_getD, hj']
      rw [hget]
    have hden_pos : 0 < wordDen w := by
      unfold wordDen
      rw [hw_len, hw_cnt]
      have : (3 ^ k : ℤ) < (2 ^ L : ℤ) := by exact_mod_cast hpow_lt
      linarith
    have hden_eq : (wordDen w : ℚ) = ((2 ^ L - 3 ^ k : ℕ) : ℚ) := by
      unfold wordDen
      rw [hw_len, hw_cnt, Nat.cast_sub (le_of_lt hpow_lt)]
      push_cast; rfl
    have hbern_eq : bernsteinRat w = (n : ℚ) := by
      unfold bernsteinRat
      rw [hw_num, hden_eq]
      have hne : ((2 ^ L - 3 ^ k : ℕ) : ℚ) ≠ 0 := by
        have : 0 < 2 ^ L - 3 ^ k := by omega
        exact_mod_cast (show 2 ^ L - 3 ^ k ≠ 0 by omega)
      rw [div_eq_iff hne, mul_comm]
      exact_mod_cast hdioph.symm
    have hcyc := (bernstein_periodic_rational_cycle w (by omega)).2.2.2.2.1
    rw [hw_len, hbern_eq, TRat_iter_natCast] at hcyc
    have hTL : T_iter L n = n := by exact_mod_cast hcyc
    refine ⟨L + onesCount L n, by omega, ?_⟩
    rw [← T_iter_eq_Collatz_iter L n, hTL]

private lemma T_iter_one_even_odd (t : ℕ) :
    T_iter t 1 = if t % 2 = 0 then 1 else 2 := by
  induction t with
  | zero => simp [T_iter]
  | succ t ih =>
    rw [T_iter_succ_right, ih]
    by_cases h : t % 2 = 0
    · have h1 : (t + 1) % 2 ≠ 0 := by omega
      simp [h, h1, T]
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [h, h1, T]

private lemma parityWord_one_two_mul (r : ℕ) :
    parityWord (2 * r) 1 = (List.replicate r [true, false]).flatten := by
  induction r with
  | zero => simp [parityWord]
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
    have hpw : parityWord (2 * r + 2) 1 =
        parityWord (2 * r) 1 ++
          [decide (T_iter (2 * r) 1 % 2 = 1), decide (T_iter (2 * r + 1) 1 % 2 = 1)] := by
      have h1 : parityWord (2 * r + 2) 1 =
          parityWord (2 * r + 1) 1 ++ [decide (T_iter (2 * r + 1) 1 % 2 = 1)] := by
        unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
      have h0 : parityWord (2 * r + 1) 1 =
          parityWord (2 * r) 1 ++ [decide (T_iter (2 * r) 1 % 2 = 1)] := by
        unfold parityWord; rw [List.ofFn_succ', List.concat_eq_append]; rfl
      rw [h1, h0, List.append_assoc]; rfl
    have hev : T_iter (2 * r) 1 % 2 = 1 := by rw [T_iter_one_even_odd]; simp
    have hod : T_iter (2 * r + 1) 1 % 2 = 0 := by rw [T_iter_one_even_odd]; simp
    rw [h2, hpw, ih, hev, hod]
    have hrep : List.replicate (r + 1) [true, false] =
        List.replicate r [true, false] ++ [[true, false]] := List.replicate_succ'
    rw [hrep, List.flatten_append]
    simp

/-- **Pillar 2.2 (`bohm_sontacchi_nontrivial_correspondence`):**
Exact correspondence between trivial/nontrivial odd integer cycles (`n = 1` vs `n > 1`) and
repeating `[true, false]^r` vs non-repeating parity words. -/
theorem bohm_sontacchi_nontrivial_correspondence (n : ℕ) (hn : n % 2 = 1)
    (w : List Bool) (hw : 1 ≤ w.length) (hbern : bernsteinRat w = (n : ℚ)) :
    T_iter w.length n = n ∧
    w = parityWord w.length n ∧
    (n = 1 ↔ ∃ r : ℕ, 1 ≤ r ∧ w = (List.replicate r [true, false]).flatten) ∧
    (1 < n ↔ ∀ r : ℕ, w ≠ (List.replicate r [true, false]).flatten) := by
  have hcyc := bernstein_periodic_rational_cycle w hw
  have hTL : T_iter w.length n = n := by
    have h := hcyc.2.2.2.2.1
    rw [hbern, TRat_iter_natCast] at h
    exact_mod_cast h
  have hw_eq : w = parityWord w.length n := by
    apply List.ext_getElem
    · simp [parityWord]
    · intro i hi1 hi2
      have hb := (hcyc.2.2.2.1 i).2
      have himod : i % w.length = i := Nat.mod_eq_of_lt hi1
      simp only [himod] at hb
      rw [hbern, TRat_iter_natCast] at hb
      have hratp : ratParity ((T_iter i n : ℕ) : ℚ) = decide (T_iter i n % 2 = 1) := by
        unfold ratParity
        rw [Rat.num_natCast]
        apply decide_eq_decide.mpr
        omega
      rw [hratp] at hb
      rw [← hb]
      simp [parityWord]
  have htriv : n = 1 ↔ ∃ r : ℕ, 1 ≤ r ∧ w = (List.replicate r [true, false]).flatten := by
    constructor
    · intro h1
      subst h1
      have heven : w.length % 2 = 0 := by
        rw [T_iter_one_even_odd] at hTL
        by_contra hodd
        simp [hodd] at hTL
      refine ⟨w.length / 2, by omega, ?_⟩
      have hlen2 : w.length = 2 * (w.length / 2) := by omega
      conv_lhs => rw [hw_eq, hlen2, parityWord_one_two_mul]
    · rintro ⟨r, hr, hwf⟩
      have hlen : w.length = 2 * r := by
        rw [hwf, List.length_flatten, List.map_replicate, List.sum_replicate]
        simp [Nat.mul_comm]
      have hpw1 : w = parityWord w.length 1 := by
        rw [hlen, parityWord_one_two_mul, hwf]
      have hpw_eq : parityWord w.length n = parityWord w.length 1 := hw_eq.symm.trans hpw1
      have hpar_eq : parityVec w.length n = parityVec w.length 1 := by
        rw [parityVec_eq_iff_bits]
        intro i hi
        have hgi := congrArg (fun l => l.getD i false) hpw_eq
        simp only [parityWord, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
          Option.getD_some, decide_eq_decide] at hgi
        omega
      -- Both n and 1 satisfy the exact same affine equation with the same (L, k, carry)!
      have hbits := parityVec_bit_eq hpar_eq
      have hc : onesCount w.length n = onesCount w.length 1 := onesCount_eq_of_bits hbits
      have hcarry : compressedCarry w.length n = compressedCarry w.length 1 :=
        compressedCarry_eq_of_bits hbits
      have hT1 : T_iter w.length 1 = 1 := by
        rw [T_iter_one_even_odd, hlen]; simp
      have haff_n := compressed_affine_identity w.length n
      have haff_1 := compressed_affine_identity w.length 1
      rw [hTL, hc, hcarry] at haff_n
      rw [hT1] at haff_1
      have hlt_pow : 3 ^ onesCount w.length 1 < 2 ^ w.length := by
        have hpos : 0 < compressedCarry w.length 1 := by
          rw [← wordBohmNum_parityWord, ← hpw1, wordBohmNum_eq_bohmNum_onesIndices]
          apply bohmNum_pos
          rw [onesIndices_length, hwf, List.count_flatten]
          have : 0 < r := by omega
          simp [List.map_replicate, List.sum_replicate]
          omega
        omega
      have hdiff : (2 ^ w.length - 3 ^ onesCount w.length 1) * n =
          (2 ^ w.length - 3 ^ onesCount w.length 1) * 1 := by
        rw [Nat.sub_mul, Nat.sub_mul]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hdiff
  refine ⟨hTL, hw_eq, htriv, ?_⟩
  constructor
  · intro hgt r hwf
    have hr : 1 ≤ r := by
      by_contra hr0
      have : r = 0 := by omega
      subst this
      simp at hwf
      rw [hwf] at hw; simp at hw
    have h1 := htriv.mpr ⟨r, hr, hwf⟩
    omega
  · intro hne
    by_contra hle
    have h1 : n = 1 := by omega
    obtain ⟨r, _, hwf⟩ := htriv.mp h1
    exact hne r hwf

/-- **Pillar 2.3 (`bohm_num_two_and_three_adic_valuations`):**
For any `k ≥ 1` and strictly increasing `d_0 < ... < d_{k-1}`, the exact 2-adic valuation of
`bohmNum k d` equals `d 0` (so `bohmNum k d` is odd iff `d 0 = 0`), and `3 ∤ bohmNum k d` always. -/
theorem bohm_num_two_and_three_adic_valuations (k : ℕ) (d : ℕ → ℕ)
    (hk : 1 ≤ k) (hmono : ∀ i j, i < j → j < k → d i < d j) :
    twoVal (bohmNum k d) = d 0 ∧
    (bohmNum k d % 2 = 1 ↔ d 0 = 0) ∧
    ¬ (3 ∣ bohmNum k d) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  -- 1. Exact 2-adic valuation = d 0
  let R : ℕ := ∑ j ∈ Finset.range (k - 1), 3 ^ (k - 2 - j) * 2 ^ (d (j + 1) - d 0 - 1)
  have hfactor : bohmNum k d = 2 ^ (d 0) * (3 ^ (k - 1) + 2 * R) := by
    unfold bohmNum
    conv_lhs => rw [hk_eq, Finset.sum_range_succ']
    simp only [Nat.sub_zero, add_comm]
    rw [Nat.mul_add, mul_comm (2 ^ (d 0)) (3 ^ (k - 1))]
    congr 1
    · congr 2; omega
    rw [show 2 ^ d 0 * (2 * R) = ∑ j ∈ Finset.range (k - 1),
        2 ^ d 0 * (2 * (3 ^ (k - 2 - j) * 2 ^ (d (j + 1) - d 0 - 1))) by
      simp only [R, Finset.mul_sum]]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' : j < k - 1 := Finset.mem_range.mp hj
    have hgt : d 0 < d (j + 1) := hmono 0 (j + 1) (by omega) (by omega)
    have hsub1 : 1 + (k - 1) - 1 - (j + 1) = k - 2 - j := by omega
    have hpow2 : 2 ^ d (j + 1) = 2 ^ d 0 * (2 * 2 ^ (d (j + 1) - d 0 - 1)) := by
      have hexp : d (j + 1) = d 0 + 1 + (d (j + 1) - d 0 - 1) := by omega
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hsub1, hpow2]; ring
  have h3odd : 3 ^ (k - 1) % 2 = 1 := by
    induction (k - 1) with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have hodd_fac : (3 ^ (k - 1) + 2 * R) % 2 = 1 := by omega
  have h2val : twoVal (bohmNum k d) = d 0 := by
    rw [hfactor, twoVal_pow_two_mul_odd hodd_fac]
  have hodd_iff : bohmNum k d % 2 = 1 ↔ d 0 = 0 := by
    constructor
    · intro ho
      have := twoVal_odd ho
      omega
    · intro hd0
      rw [hfactor, hd0, pow_zero, one_mul]
      exact hodd_fac
  -- 2. Never divisible by 3
  have hndvd3 : ¬ (3 ∣ bohmNum k d) := by
    unfold bohmNum
    have hsplit : ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (d j) =
        (∑ j ∈ Finset.range (k - 1), 3 ^ (k - 1 - j) * 2 ^ (d j)) +
          2 ^ (d (k - 1)) := by
      conv_lhs => rw [hk_eq, Finset.sum_range_succ]
      simp
    rw [hsplit]
    have h3sum : 3 ∣ ∑ j ∈ Finset.range (k - 1), 3 ^ (k - 1 - j) * 2 ^ (d j) := by
      apply Finset.dvd_sum
      intro j hj
      have hj' : j < k - 1 := Finset.mem_range.mp hj
      have hexp : 1 ≤ k - 1 - j := by omega
      have h3p : 3 ∣ 3 ^ (k - 1 - j) := by
        rw [show k - 1 - j = (k - 1 - j - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left 3 _
      exact dvd_mul_of_dvd_left h3p _
    have h3pow2 : ¬ (3 ∣ 2 ^ (d (k - 1))) := by
      have hcop : Nat.Coprime 3 (2 ^ (d (k - 1))) := (show Nat.Coprime 3 2 by decide).pow_right _
      intro hd
      have : 3 ∣ 1 := hcop.symm ▸ Nat.dvd_gcd hd (dvd_refl 3)
      omega
    intro hd
    exact h3pow2 ((Nat.dvd_add_right h3sum).mp hd)
  exact ⟨h2val, hodd_iff, hndvd3⟩

/-- **Pillar 2.4 (`bohm_sontacchi_cycle_uniqueness`):**
Parity-vector uniqueness on integer cycles: two length-`L` cycles congruent mod `2^L` must have
the exact same parity word AND must be equal; hence on any positive integer cycle `n` of length
`L`, the Böhm–Sontacchi parameters `(k, d)` are uniquely determined by `n mod 2^L`. -/
theorem bohm_sontacchi_cycle_uniqueness (L : ℕ) (hL : 1 ≤ L) :
    (∀ n₁ n₂ : ℕ, T_iter L n₁ = n₁ → T_iter L n₂ = n₂ →
      n₁ ≡ n₂ [MOD 2 ^ L] → parityWord L n₁ = parityWord L n₂ ∧ n₁ = n₂) ∧
    (∀ (n k₁ k₂ : ℕ) (d₁ d₂ : ℕ → ℕ),
      (∀ i j, i < j → j < k₁ → d₁ i < d₁ j) → (∀ j < k₁, d₁ j < L) →
      (∀ i j, i < j → j < k₂ → d₂ i < d₂ j) → (∀ j < k₂, d₂ j < L) →
      3 ^ k₁ < 2 ^ L → 3 ^ k₂ < 2 ^ L →
      (2 ^ L - 3 ^ k₁) * n = bohmNum k₁ d₁ →
      (2 ^ L - 3 ^ k₂) * n = bohmNum k₂ d₂ →
      k₁ = k₂ ∧ ∀ j < k₁, d₁ j = d₂ j) := by
  constructor
  · intro n₁ n₂ h1 h2 hmod
    have hpar : parityVec L n₁ = parityVec L n₂ := (parityVec_eq_iff_modEq L n₁ n₂).mpr hmod
    have hbits := parityVec_bit_eq hpar
    have hpw : parityWord L n₁ = parityWord L n₂ := by
      apply List.ext_getElem
      · simp [parityWord]
      · intro i hi1 _
        simp only [parityWord, List.getElem_ofFn, decide_eq_decide]
        have hi : i < L := by simp [parityWord] at hi1; exact hi1
        have := hbits i hi
        omega
    have hc : onesCount L n₁ = onesCount L n₂ := onesCount_eq_of_bits hbits
    have hcarry : compressedCarry L n₁ = compressedCarry L n₂ :=
      compressedCarry_eq_of_bits hbits
    have haff1 := compressed_affine_identity L n₁
    have haff2 := compressed_affine_identity L n₂
    rw [h1, hc, hcarry] at haff1
    rw [h2] at haff2
    have hdiffZ : ((2 ^ L : ℤ) - (3 ^ onesCount L n₂ : ℤ)) * ((n₁ : ℤ) - (n₂ : ℤ)) = 0 := by
      have h1Z : (2 ^ L : ℤ) * (n₁ : ℤ) =
          (3 ^ onesCount L n₂ : ℤ) * (n₁ : ℤ) + (compressedCarry L n₂ : ℤ) := by
        exact_mod_cast haff1
      have h2Z : (2 ^ L : ℤ) * (n₂ : ℤ) =
          (3 ^ onesCount L n₂ : ℤ) * (n₂ : ℤ) + (compressedCarry L n₂ : ℤ) := by
        exact_mod_cast haff2
      linarith
    have hden_ne : (2 ^ L : ℤ) - (3 ^ onesCount L n₂ : ℤ) ≠ 0 := by
      have hw : wordDen (parityWord L n₂) ≠ 0 := wordDen_ne_zero (by simp [parityWord]; exact hL)
      unfold wordDen at hw
      rwa [show (parityWord L n₂).length = L by simp [parityWord],
        count_true_parityWord] at hw
    have hsub0 : (n₁ : ℤ) - (n₂ : ℤ) = 0 :=
      (mul_eq_zero.mp hdiffZ).resolve_left hden_ne
    exact ⟨hpw, by omega⟩
  · intro n k₁ k₂ d₁ d₂ hmono1 hlt1 hmono2 hlt2 hpow1 hpow2 hEq1 hEq2
    let w₁ := wordFromIndices L k₁ d₁
    let w₂ := wordFromIndices L k₂ d₂
    have h1_len : w₁.length = L := by simp [w₁, wordFromIndices]
    have h2_len : w₂.length = L := by simp [w₂, wordFromIndices]
    have h1_ones : onesIndices w₁ = List.ofFn (fun j : Fin k₁ => d₁ j) :=
      wordFromIndices_onesIndices L k₁ d₁ hmono1 hlt1
    have h2_ones : onesIndices w₂ = List.ofFn (fun j : Fin k₂ => d₂ j) :=
      wordFromIndices_onesIndices L k₂ d₂ hmono2 hlt2
    have h1_cnt : w₁.count true = k₁ := by rw [← onesIndices_length w₁, h1_ones, List.length_ofFn]
    have h2_cnt : w₂.count true = k₂ := by rw [← onesIndices_length w₂, h2_ones, List.length_ofFn]
    have h1_num : wordBohmNum w₁ = bohmNum k₁ d₁ := by
      rw [wordBohmNum_eq_bohmNum_onesIndices w₁, h1_ones]
      simp only [List.length_ofFn, bohmNum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < k₁ := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hj']
    have h2_num : wordBohmNum w₂ = bohmNum k₂ d₂ := by
      rw [wordBohmNum_eq_bohmNum_onesIndices w₂, h2_ones]
      simp only [List.length_ofFn, bohmNum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' : j < k₂ := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hj']
    have hbern1 : bernsteinRat w₁ = (n : ℚ) := by
      unfold bernsteinRat wordDen
      rw [h1_len, h1_cnt, h1_num]
      have hden_cast : (((2 ^ L : ℤ) - (3 ^ k₁ : ℤ) : ℤ) : ℚ) = ((2 ^ L - 3 ^ k₁ : ℕ) : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hpow1)]; push_cast; rfl
      rw [hden_cast]
      have hne : ((2 ^ L - 3 ^ k₁ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 2 ^ L - 3 ^ k₁ ≠ 0 by omega)
      rw [div_eq_iff hne, mul_comm]; exact_mod_cast hEq1.symm
    have hbern2 : bernsteinRat w₂ = (n : ℚ) := by
      unfold bernsteinRat wordDen
      rw [h2_len, h2_cnt, h2_num]
      have hden_cast : (((2 ^ L : ℤ) - (3 ^ k₂ : ℤ) : ℤ) : ℚ) = ((2 ^ L - 3 ^ k₂ : ℕ) : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hpow2)]; push_cast; rfl
      rw [hden_cast]
      have hne : ((2 ^ L - 3 ^ k₂ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show 2 ^ L - 3 ^ k₂ ≠ 0 by omega)
      rw [div_eq_iff hne, mul_comm]; exact_mod_cast hEq2.symm
    -- Both w₁ and w₂ equal parityWord L n!
    have hcyc1 := bernstein_periodic_rational_cycle w₁ (by omega)
    have hcyc2 := bernstein_periodic_rational_cycle w₂ (by omega)
    have hw_eq : w₁ = w₂ := by
      apply List.ext_getElem
      · rw [h1_len, h2_len]
      · intro i hi1 hi2
        have hb1 := (hcyc1.2.2.2.1 i).2
        have hb2 := (hcyc2.2.2.2.1 i).2
        have hm1 : i % w₁.length = i := Nat.mod_eq_of_lt hi1
        have hm2 : i % w₂.length = i := Nat.mod_eq_of_lt hi2
        simp only [hm1] at hb1
        simp only [hm2] at hb2
        rw [hbern1] at hb1
        rw [hbern2] at hb2
        rw [← hb1, hb2]
    have hones_eq : List.ofFn (fun j : Fin k₁ => d₁ j) = List.ofFn (fun j : Fin k₂ => d₂ j) := by
      rw [← h1_ones, ← h2_ones, hw_eq]
    have hk_eq : k₁ = k₂ := by
      have := congrArg List.length hones_eq
      simpa using this
    refine ⟨hk_eq, ?_⟩
    intro j hj
    have hget := congrArg (fun l => l.getD j 0) hones_eq
    have hj2 : j < k₂ := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, hj2, ↓reduceDIte,
      Option.getD_some] at hget
    exact hget

private lemma three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

private lemma three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1] at ih ⊢; omega
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1] at ih ⊢; omega

/-- **Pillar 2.5 (`catalan_two_pow_sub_three_pow_eq_one`):**
Purely elementary (mod 8!) classification of `2 ^ L - 3 ^ k = 1` for `k ≥ 1, L ≥ 1`:
`(k, L) = (1, 2)` is the UNIQUE solution. -/
theorem catalan_two_pow_sub_three_pow_eq_one (k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    (2 ^ L - 3 ^ k = 1 ∧ 3 ^ k < 2 ^ L) ↔ (k = 1 ∧ L = 2) := by
  constructor
  · rintro ⟨hsub, hlt⟩
    have hEq : 2 ^ L = 3 ^ k + 1 := by omega
    have hL_le : L ≤ 2 := by
      by_contra hge
      have hL3 : 3 ≤ L := by omega
      have h8 : 2 ^ L % 8 = 0 := by
        have : L = (L - 3) + 3 := by omega
        rw [this, pow_add]; norm_num
      have h3m := three_pow_mod_eight k
      omega
    interval_cases L
    · -- L = 1: 2 = 3^k + 1 → 3^k = 1 → k = 0, contradicts hk
      have h31 : 3 ^ k = 1 := by omega
      have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    · -- L = 2: 4 = 3^k + 1 → 3^k = 3 → k = 1
      have h33 : 3 ^ k = 3 := by omega
      have hk1 : k = 1 := by
        by_contra hne
        have hk2 : 2 ≤ k := by omega
        have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hk2
        omega
      exact ⟨hk1, rfl⟩
  · rintro ⟨rfl, rfl⟩
    omega

private lemma dvd_pow_two_eq_pow_two {a n : ℕ} (ha : a ∣ 2 ^ n) : ∃ m ≤ n, a = 2 ^ m := by
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; rcases ha with ⟨q, hq⟩; simp at hq
  set m := twoVal a
  set q := a / 2 ^ m
  have ha_eq : a = 2 ^ m * q := by
    have hd := pow_two_twoVal_dvd a
    rcases hd with ⟨r, hr⟩
    have hr_eq : r = q := by
      change r = a / 2 ^ m
      rw [hr, Nat.mul_div_cancel_left _ (by positivity)]
    rwa [← hr_eq]
  have hq_odd : q % 2 = 1 := div_pow_two_twoVal_odd ha0
  have hq_dvd : q ∣ 2 ^ n := dvd_trans ⟨2 ^ m, by rw [mul_comm]; exact ha_eq⟩ ha
  have hcop : Nat.Coprime q (2 ^ n) := by
    have hcop2 : Nat.Coprime q 2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd2 : Nat.gcd q 2 ∣ 2 := Nat.gcd_dvd_right q 2
      have hle2 : Nat.gcd q 2 ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
      have hpos : 0 < Nat.gcd q 2 := Nat.gcd_pos_of_pos_right q (by omega)
      have hne2 : Nat.gcd q 2 ≠ 2 := by
        intro h2
        have : 2 ∣ q := h2 ▸ Nat.gcd_dvd_left q 2
        omega
      omega
    exact hcop2.pow_right n
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hq_dvd))
  have hm_le : m ≤ n := by
    have h2m : 2 ^ m ∣ 2 ^ n := by rw [ha_eq, hq1, mul_one] at ha; exact ha
    by_contra hgt
    have hle : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    have : 2 ^ m ≤ 2 ^ n := Nat.le_of_dvd (by positivity) h2m
    omega
  exact ⟨m, hm_le, by rw [ha_eq, hq1, mul_one]⟩

/-- **Pillar 2.5b (`catalan_three_pow_sub_two_pow_eq_one`, Levi ben Gerson 1343):**
Elementary classification of `3 ^ k - 2 ^ L = 1` for `k ≥ 1, L ≥ 1`: the ONLY solutions are
`(k, L) = (1, 1)` (the `{-1}` cycle) and `(k, L) = (2, 3)` (the `{-5, -7, -10}` cycle). -/
theorem catalan_three_pow_sub_two_pow_eq_one (k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    3 ^ k = 2 ^ L + 1 ↔ (k = 1 ∧ L = 1) ∨ (k = 2 ∧ L = 3) := by
  constructor
  · intro hEq
    by_cases hL1 : L = 1
    · subst hL1
      have h33 : 3 ^ k = 3 := by omega
      have hk1 : k = 1 := by
        by_contra hne
        have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      left; exact ⟨hk1, rfl⟩
    · have hL2 : 2 ≤ L := by omega
      have h4 : 2 ^ L % 4 = 0 := by
        have : L = (L - 2) + 2 := by omega
        rw [this, pow_add]; norm_num
      have h3m := three_pow_mod_four k
      have hkeven : k % 2 = 0 := by
        by_contra hodd
        simp [hodd] at h3m
        omega
      set m := k / 2
      have hk2m : k = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ L := by
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
        have hsq : (3 ^ m) ^ 2 = 3 ^ k := by rw [← pow_mul, mul_comm, ← hk2m]
        zify [h1]
        have hEqZ : (3 ^ k : ℤ) = (2 ^ L : ℤ) + 1 := by exact_mod_cast hEq
        have hsqZ : ((3 ^ m : ℤ) ^ 2) = (3 ^ k : ℤ) := by exact_mod_cast hsq
        nlinarith
      obtain ⟨a, _, ha⟩ := dvd_pow_two_eq_pow_two ⟨3 ^ m + 1, hfac.symm⟩
      obtain ⟨b, _, hb⟩ := dvd_pow_two_eq_pow_two ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
      have hdiff : 2 ^ b = 2 ^ a + 2 := by
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
        omega
      have ha_le : a ≤ 1 := by
        by_contra hge
        have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by
          by_contra hb1
          have : b ≤ 1 := by omega
          have h2a : 4 ≤ 2 ^ a := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha2
          interval_cases b <;> omega
        have h4a : 2 ^ a % 4 = 0 := by
          have : a = (a - 2) + 2 := by omega
          rw [this, pow_add]; norm_num
        have h4b : 2 ^ b % 4 = 0 := by
          have : b = (b - 2) + 2 := by omega
          rw [this, pow_add]; norm_num
        omega
      have ha1 : a = 1 := by
        by_contra hne
        have ha0 : a = 0 := by omega
        rw [ha0] at hdiff
        have h2b3 : 2 ^ b = 3 := by omega
        have hb_gt : 1 ≤ b := by
          by_contra hb0
          have hb_eq : b = 0 := by omega
          rw [hb_eq] at h2b3
          omega
        have h2b : 2 ^ b % 2 = 0 := by
          have : b = (b - 1) + 1 := by omega
          rw [this, pow_succ]; omega
        omega
      have h3m : 3 ^ m = 3 := by rw [ha1] at ha; omega
      have hm_eq : m = 1 := by
        by_contra hne
        have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hk2 : k = 2 := by omega
      have h2L8 : 2 ^ L = 8 := by rw [hk2] at hEq; omega
      have hL3 : L = 3 := by
        have hL_lt : L < 4 := by
          by_contra hge
          have : 2 ^ 4 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        interval_cases L <;> first | rfl | norm_num at h2L8
      right; exact ⟨hk2, hL3⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Pillar 2.6 (`no_nontrivial_cycle_denominator_one`):**
No nontrivial odd Collatz cycle (`n > 1`) can ever have denominator `2 ^ L - 3 ^ k = 1`. -/
theorem no_nontrivial_cycle_denominator_one (n L k : ℕ) (d : ℕ → ℕ)
    (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hL : 1 ≤ L) (hk : 1 ≤ k) (hlt : ∀ j < k, d j < L)
    (hden1 : 2 ^ L - 3 ^ k = 1) (hpow : 3 ^ k < 2 ^ L)
    (hdioph : (2 ^ L - 3 ^ k) * n = bohmNum k d) : False := by
  obtain ⟨rfl, rfl⟩ := (catalan_two_pow_sub_three_pow_eq_one k L hk hL).mp ⟨hden1, hpow⟩
  rw [hden1, one_mul] at hdioph
  simp only [bohmNum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
    one_mul] at hdioph
  have hd0 : d 0 < 2 := hlt 0 (by omega)
  interval_cases d 0 <;> omega

/-- **Pillar 2.7 (`no_cycle_denominator_five_small_cases`):**
Exhaustive small-case classification for `2 ^ L - 3 ^ k = 5` with `1 ≤ k ≤ 3, 1 ≤ L ≤ 5`:
both `(k, L) = (1, 3)` and all 10 strictly increasing triples at `(k, L) = (3, 5)` have
`¬ (5 ∣ bohmNum k d)`. -/
theorem no_cycle_denominator_five_small_cases (k L : ℕ) (d : ℕ → ℕ)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hL1 : 1 ≤ L) (hL5 : L ≤ 5)
    (hmono : ∀ i j, i < j → j < k → d i < d j)
    (hlt : ∀ j < k, d j < L)
    (hden5 : 2 ^ L - 3 ^ k = 5) (hpow : 3 ^ k < 2 ^ L) :
    ¬ (5 ∣ bohmNum k d) := by
  interval_cases k <;> interval_cases L
  all_goals try omega
  · -- (k = 1, L = 3): bohmNum = 2^(d 0), d 0 < 3
    simp only [bohmNum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    have h0 : d 0 < 3 := hlt 0 (by omega)
    interval_cases d 0 <;> decide
  · -- (k = 3, L = 5): bohmNum = 9*2^(d 0) + 3*2^(d 1) + 2^(d 2), 0 ≤ d 0 < d 1 < d 2 < 5
    have hsum : bohmNum 3 d = 9 * 2 ^ d 0 + 3 * 2 ^ d 1 + 2 ^ d 2 := by
      simp [bohmNum, Finset.sum_range_succ]
    rw [hsum]
    have h01 : d 0 < d 1 := hmono 0 1 (by omega) (by omega)
    have h12 : d 1 < d 2 := hmono 1 2 (by omega) (by omega)
    have h2 : d 2 < 5 := hlt 2 (by omega)
    have h1 : d 1 < 5 := by omega
    have h0 : d 0 < 5 := by omega
    interval_cases d 0 <;> interval_cases d 1 <;> interval_cases d 2 <;> omega

/-- **Pillar 2.8 (`no_nontrivial_cycle_period_le_five`):**
No odd integer `n > 1` lies on a compressed Collatz cycle `T_iter L n = n` of period `1 ≤ L ≤ 5`. -/
theorem no_nontrivial_cycle_period_le_five (n L : ℕ)
    (hn_odd : n % 2 = 1) (hn_gt : 1 < n)
    (hL1 : 1 ≤ L) (hL5 : L ≤ 5) (hcyc : T_iter L n = n) : False := by
  let w := parityWord L n
  have hw_len : w.length = L := by simp [w, parityWord]
  have hw_cnt : w.count true = onesCount L n := count_true_parityWord L n
  set k := onesCount L n with hk_def
  let d : ℕ → ℕ := fun j => (onesIndices w).getD j 0
  have hk_pos : 1 ≤ k := by
    have h0 : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have hle : T_iter 0 n % 2 ≤ onesCount L n :=
      single_le_sum_nat (fun i => T_iter i n % 2) h0
    simp only [T_iter_zero] at hle; omega
  have hidx_len : (onesIndices w).length = k := by rw [onesIndices_length, hw_cnt]
  have hmono : ∀ i j, i < j → j < k → d i < d j := fun i j hij hj =>
    onesIndices_strictMono w i j hij (by rw [hidx_len]; exact hj)
  have hlt : ∀ j < k, d j < L := fun j hj => by
    have := onesIndices_lt_length w j (by rw [hidx_len]; exact hj)
    rwa [hw_len] at this
  have hbohm_eq : compressedCarry L n = bohmNum k d := by
    rw [← wordBohmNum_parityWord L n, wordBohmNum_eq_bohmNum_onesIndices w, hidx_len]
  have haff := compressed_affine_identity L n
  rw [hcyc, ← hk_def, hbohm_eq] at haff
  have hpos_num : 0 < bohmNum k d := bohmNum_pos hk_pos
  have hpow : 3 ^ k < 2 ^ L := by
    by_contra hge
    have hmul : 2 ^ L * n ≤ 3 ^ k * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hdioph : (2 ^ L - 3 ^ k) * n = bohmNum k d := by
    rw [Nat.sub_mul]; omega
  have hk_le : k ≤ 3 := by
    by_contra hge
    have : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ L ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hL5
    omega
  have hd0_eq : d 0 = 0 := by
    -- n is odd and 2^L - 3^k is odd, so bohmNum k d is odd, hence d 0 = 0!
    have h2L_even : 2 ^ L % 2 = 0 := by
      have : L = (L - 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have h3k_odd : 3 ^ k % 2 = 1 := by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ]; omega
    have hbohm_odd : bohmNum k d % 2 = 1 := by
      rw [← hdioph]
      have hden_odd : (2 ^ L - 3 ^ k) % 2 = 1 := by omega
      rw [Nat.mul_mod, hden_odd, hn_odd]
    exact (bohm_num_two_and_three_adic_valuations k d hk_pos hmono).2.1.mp hbohm_odd
  interval_cases L <;> interval_cases k
  all_goals try omega
  · -- L = 2, k = 1, D = 1
    exact no_nontrivial_cycle_denominator_one n 2 1 d hn_odd hn_gt (by omega) (by omega)
      hlt (by norm_num) (by norm_num) hdioph
  · -- L = 3, k = 1, D = 5
    exact no_cycle_denominator_five_small_cases 1 3 d (by omega) (by omega) (by omega) (by omega)
      hmono hlt (by norm_num) (by norm_num) ⟨n, by omega⟩
  · -- L = 4, k = 1, D = 13: bohmNum = 2^(d 0) = 1
    simp only [bohmNum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul, hd0_eq] at hdioph
    omega
  · -- L = 4, k = 2, D = 7: bohmNum = 3 + 2^(d 1), 0 < d 1 < 4
    have hsum : bohmNum 2 d = 3 + 2 ^ d 1 := by
      simp [bohmNum, Finset.sum_range_succ, hd0_eq]
    rw [hsum] at hdioph
    have h01 : 0 < d 1 := hd0_eq ▸ hmono 0 1 (by omega) (by omega)
    have h1 : d 1 < 4 := hlt 1 (by omega)
    interval_cases d 1 <;> omega
  · -- L = 5, k = 1, D = 29: bohmNum = 1
    simp only [bohmNum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      one_mul, hd0_eq] at hdioph
    omega
  · -- L = 5, k = 2, D = 23: bohmNum = 3 + 2^(d 1), 0 < d 1 < 5
    have hsum : bohmNum 2 d = 3 + 2 ^ d 1 := by
      simp [bohmNum, Finset.sum_range_succ, hd0_eq]
    rw [hsum] at hdioph
    have h01 : 0 < d 1 := hd0_eq ▸ hmono 0 1 (by omega) (by omega)
    have h1 : d 1 < 5 := hlt 1 (by omega)
    interval_cases d 1 <;> omega
  · -- L = 5, k = 3, D = 5
    exact no_cycle_denominator_five_small_cases 3 5 d (by omega) (by omega) (by omega) (by omega)
      hmono hlt (by norm_num) (by norm_num) ⟨n, by omega⟩

/-! ## Section 4 (Pillar 3): Complete `ℤ`-Extension, Sign-Duality & All Five Known `ℤ`-Cycles -/

private lemma TInt_natCast (n : ℕ) : TInt (n : ℤ) = (T n : ℤ) := by
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    simp only [TInt, hZ, ↓reduceIte, T, h]
    omega
  · have hZ : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [TInt, hZ, ↓reduceIte, T, h]
    omega

private lemma TInt_neg_natCast (n : ℕ) : TInt (-(n : ℤ)) = -(TMinus n : ℤ) := by
  by_cases h : n % 2 = 0
  · have hZ : (-(n : ℤ)) % 2 = 0 := by omega
    simp only [TInt, hZ, ↓reduceIte, TMinus, h]
    omega
  · have hZ : (-(n : ℤ)) % 2 ≠ 0 := by omega
    simp only [TInt, hZ, ↓reduceIte, TMinus, h]
    have h1 : 1 ≤ n := by omega
    omega

private lemma TRat_neg (q : ℚ) : TRat (-q) = -(TMinusRat q) := by
  have hnum : (-q).num = -q.num := Rat.neg_num q
  by_cases h : q.num % 2 = 0
  · have hn : (-q.num) % 2 = 0 := by omega
    simp only [TRat, TMinusRat, hnum, hn, h, ↓reduceIte]
    ring
  · have hn : (-q.num) % 2 ≠ 0 := by omega
    simp only [TRat, TMinusRat, hnum, hn, h, ↓reduceIte]
    ring

/-- **Pillar 3.1 (`compressed_int_neg_duality`):**
Exact embedding of `T` on `ℕ` into `TInt` on `ℤ` and exact sign-duality between negative-integer
`3n + 1` dynamics and positive-integer `3n - 1` dynamics (on both `ℤ` and `ℚ`). -/
theorem compressed_int_neg_duality :
    (∀ k n : ℕ, TInt_iter k (n : ℤ) = (T_iter k n : ℤ)) ∧
    (∀ k n : ℕ, TInt_iter k (-(n : ℤ)) = -(TMinus_iter k n : ℤ)) ∧
    (∀ k : ℕ, ∀ q : ℚ, TRat_iter k (-q) = -(TMinusRat_iter k q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      rw [TInt_iter, T_iter_succ_left, TInt_natCast, ih (T n)]
  · intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      rw [TInt_iter, TMinus_iter, TInt_neg_natCast, ih (TMinus n)]
  · intro k
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      rw [TRat_iter, TMinusRat_iter, TRat_neg, ih (TMinusRat q)]

/-- **Pillar 3.2 (`bernstein_denominator_sign_dichotomy`):**
Exact sign dichotomy for every nonempty periodic binary word `w`:
- `k ≥ 1` and `3^k < 2^L` yields a strictly positive rational `3n + 1` cycle `x_w > 0`;
- `k ≥ 1` and `2^L < 3^k` yields a strictly negative rational `3n + 1` cycle `x_w < 0`,
  whose negation `-x_w > 0` is a strictly positive rational `3n - 1` cycle under `TMinusRat`;
- `k = 0` yields the zero cycle `x_w = 0`. -/
theorem bernstein_denominator_sign_dichotomy (w : List Bool) (hw : 1 ≤ w.length) :
    (1 ≤ w.count true → 0 < wordBohmNum w) ∧
    (1 ≤ w.count true → 3 ^ (w.count true) < 2 ^ w.length → 0 < bernsteinRat w) ∧
    (1 ≤ w.count true → 2 ^ w.length < 3 ^ (w.count true) →
      bernsteinRat w < 0 ∧
      0 < -bernsteinRat w ∧
      TMinusRat_iter w.length (-bernsteinRat w) = -bernsteinRat w) ∧
    (w.count true = 0 → bernsteinRat w = 0) := by
  have hpos_num : 1 ≤ w.count true → 0 < wordBohmNum w := by
    intro hk
    rw [wordBohmNum_eq_bohmNum_onesIndices w]
    apply bohmNum_pos
    rw [onesIndices_length]; exact hk
  refine ⟨hpos_num, ?_, ?_, ?_⟩
  · intro hk hlt
    unfold bernsteinRat wordDen
    have hnum : (0 : ℚ) < (wordBohmNum w : ℚ) := by exact_mod_cast hpos_num hk
    have hden : (0 : ℚ) < (((2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) : ℤ) : ℚ) := by
      have : (3 ^ w.count true : ℤ) < (2 ^ w.length : ℤ) := by exact_mod_cast hlt
      have hZ : (0 : ℤ) < (2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) := by linarith
      exact_mod_cast hZ
    exact div_pos hnum hden
  · intro hk hlt
    have hneg : bernsteinRat w < 0 := by
      unfold bernsteinRat wordDen
      have hnum : (0 : ℚ) < (wordBohmNum w : ℚ) := by exact_mod_cast hpos_num hk
      have hden : (((2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) : ℤ) : ℚ) < 0 := by
        have : (2 ^ w.length : ℤ) < (3 ^ w.count true : ℤ) := by exact_mod_cast hlt
        have hZ : (2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) < 0 := by linarith
        exact_mod_cast hZ
      have hden_pos : (0 : ℚ) < -(((2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) : ℤ) : ℚ) := by
        linarith
      have hrew : (wordBohmNum w : ℚ) / (((2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) : ℤ) : ℚ) =
          -((wordBohmNum w : ℚ) / -(((2 ^ w.length : ℤ) - (3 ^ w.count true : ℤ) : ℤ) : ℚ)) := by
        ring
      rw [hrew]
      exact neg_lt_zero.mpr (div_pos hnum hden_pos)
    have hcyc := (bernstein_periodic_rational_cycle w hw).2.2.2.2.1
    have hdual := compressed_int_neg_duality.2.2 w.length (-bernsteinRat w)
    rw [neg_neg] at hdual
    have hminus_cyc : TMinusRat_iter w.length (-bernsteinRat w) = -bernsteinRat w := by
      have h1 : -(TMinusRat_iter w.length (-bernsteinRat w)) = bernsteinRat w := by
        rw [← hdual, hcyc]
      linarith
    exact ⟨hneg, by linarith, hminus_cyc⟩
  · intro hk0
    have h0 : wordBohmNum w = 0 := by
      rw [wordBohmNum_eq_bohmNum_onesIndices w, onesIndices_length, hk0]
      simp [bohmNum]
    simp [bernsteinRat, h0]

/-- The five known pairwise-disjoint `ℤ`-cycles of `TInt`. -/
def cycleZero : List ℤ := [0]
def cycleOne : List ℤ := [1, 2]
def cycleNegOne : List ℤ := [-1]
def cycleNegFive : List ℤ := [-5, -7, -10]
def cycleNegSeventeen : List ℤ := [-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]

/-- Exact parity words of the five known `ℤ`-cycles. -/
def wordZero : List Bool := [false]
def wordOne : List Bool := [true, false]
def wordNegOne : List Bool := [true]
def wordNegFive : List Bool := [true, true, false]
def wordNegSeventeen : List Bool :=
  [true, true, true, true, false, true, true, true, false, false, false]

/-- Decidable check that a nonempty list `c` is a `TInt`-cycle of exact length `c.length`. -/
def IsTIntCycle (c : List ℤ) : Bool :=
  match c with
  | [] => false
  | x :: xs =>
    let pairs := c.zip (xs ++ [x])
    c.Nodup && pairs.all (fun p => decide (TInt p.1 = p.2))

private lemma disjoint_of_all_not_mem {l₁ l₂ : List ℤ}
    (h : l₁.all (fun x => !l₂.contains x) = true) : List.Disjoint l₁ l₂ := by
  intro a ha₁ ha₂
  have h1 := List.all_eq_true.mp h a ha₁
  simp at h1
  exact h1 ha₂

/-- **Pillar 3.3 (`five_known_int_collatz_cycles_certified`):**
Full kernel certification of all FIVE known pairwise-disjoint `ℤ`-cycles of `TInt`:
`{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`, and `{-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}`,
together with their exact periodicities, 100% pairwise disjointness across all 10 pairs, exact
Bernstein rational formulas `bernsteinRat w`, and `TMinus` positive `3n - 1` dual cycles. -/
theorem five_known_int_collatz_cycles_certified :
    -- 1. All five are verified nodup TInt-cycles of periods 1, 2, 1, 3, 11
    IsTIntCycle cycleZero = true ∧
    IsTIntCycle cycleOne = true ∧
    IsTIntCycle cycleNegOne = true ∧
    IsTIntCycle cycleNegFive = true ∧
    IsTIntCycle cycleNegSeventeen = true ∧
    TInt_iter 1 0 = 0 ∧
    TInt_iter 2 1 = 1 ∧
    TInt_iter 1 (-1) = -1 ∧
    TInt_iter 3 (-5) = -5 ∧
    TInt_iter 11 (-17) = -17 ∧
    -- 2. All 5 cycles are 100% pairwise disjoint (all 10 pairs)
    List.Disjoint cycleZero cycleOne ∧
    List.Disjoint cycleZero cycleNegOne ∧
    List.Disjoint cycleZero cycleNegFive ∧
    List.Disjoint cycleZero cycleNegSeventeen ∧
    List.Disjoint cycleOne cycleNegOne ∧
    List.Disjoint cycleOne cycleNegFive ∧
    List.Disjoint cycleOne cycleNegSeventeen ∧
    List.Disjoint cycleNegOne cycleNegFive ∧
    List.Disjoint cycleNegOne cycleNegSeventeen ∧
    List.Disjoint cycleNegFive cycleNegSeventeen ∧
    -- 3. Exact Bernstein formula x_w = bohmNum w / (2^L - 3^k) for all 5 cycles
    (wordBohmNum wordZero = 0 ∧ wordDen wordZero = 1 ∧ bernsteinRat wordZero = (0 : ℚ)) ∧
    (wordBohmNum wordOne = 1 ∧ wordDen wordOne = 1 ∧ bernsteinRat wordOne = (1 : ℚ)) ∧
    (wordBohmNum wordNegOne = 1 ∧ wordDen wordNegOne = -1 ∧ bernsteinRat wordNegOne = (-1 : ℚ)) ∧
    (wordBohmNum wordNegFive = 5 ∧ wordDen wordNegFive = -1 ∧ bernsteinRat wordNegFive = (-5 : ℚ)) ∧
    (wordBohmNum wordNegSeventeen = 2363 ∧ wordDen wordNegSeventeen = -139 ∧
      bernsteinRat wordNegSeventeen = (-17 : ℚ)) ∧
    -- 4. Exact positive 3n - 1 dual cycles under TMinus
    TMinus_iter 1 1 = 1 ∧
    TMinus_iter 3 5 = 5 ∧
    TMinus_iter 11 17 = 17 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    disjoint_of_all_not_mem (by decide), disjoint_of_all_not_mem (by decide),
    disjoint_of_all_not_mem (by decide), disjoint_of_all_not_mem (by decide),
    disjoint_of_all_not_mem (by decide), disjoint_of_all_not_mem (by decide),
    disjoint_of_all_not_mem (by decide), disjoint_of_all_not_mem (by decide),
    disjoint_of_all_not_mem (by decide), disjoint_of_all_not_mem (by decide),
    ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, ?_⟩
    norm_num [bernsteinRat, wordBohmNum, wordDen, wordZero]
  · refine ⟨by decide, by decide, ?_⟩
    norm_num [bernsteinRat, wordBohmNum, wordDen, wordOne]
  · refine ⟨by decide, by decide, ?_⟩
    norm_num [bernsteinRat, wordBohmNum, wordDen, wordNegOne]
  · refine ⟨by decide, by decide, ?_⟩
    norm_num [bernsteinRat, wordBohmNum, wordDen, wordNegFive]
  · refine ⟨by decide, by decide, ?_⟩
    norm_num [bernsteinRat, wordBohmNum, wordDen, wordNegSeventeen]

/-! ## Section 5: Axiom Audit on Every Public Theorem -/

#print axioms terras_compressed_bridge
#print axioms lagarias_parity_vector_bijection
#print axioms lagarias_two_adic_isometry
#print axioms lagarias_shift_conjugacy
#print axioms bernstein_periodic_rational_cycle
#print axioms every_nat_two_adic_limit_of_rational_cycles
#print axioms bohm_sontacchi_equivalence
#print axioms bohm_sontacchi_nontrivial_correspondence
#print axioms bohm_num_two_and_three_adic_valuations
#print axioms bohm_sontacchi_cycle_uniqueness
#print axioms catalan_two_pow_sub_three_pow_eq_one
#print axioms catalan_three_pow_sub_two_pow_eq_one
#print axioms no_nontrivial_cycle_denominator_one
#print axioms no_cycle_denominator_five_small_cases
#print axioms no_nontrivial_cycle_period_le_five
#print axioms compressed_int_neg_duality
#print axioms bernstein_denominator_sign_dichotomy
#print axioms five_known_int_collatz_cycles_certified

end Collatz.Wave19.TwoAdicConjugacyAndBohmSontacchi
