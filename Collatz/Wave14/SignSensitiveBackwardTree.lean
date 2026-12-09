import Collatz.Statement
import Collatz.Wave12.Wave12RedTeam

/-!
# Wave 14B — Sign-Sensitive Arithmetic Invariants of the Backward Collatz Tree (`3n+1` vs. `3n-1` & `3n+5` Basins)

This module formalizes the exact structural asymmetries of the backward Collatz tree across
signed affine maps `3n + d` (`gcd(d, 6) = 1`), sharp tree-completeness and minimal-counterexample
sieve reductions (`2`-adic forward, `3`-adic backward, and an infinite non-dropping Mersenne
coalescence family), and an honest boundary audit against Wave 13D's five countermodels.

## Architecture

* **Section 1 (Signed `3n + d` dynamics & backward branching):**
  `stepZ`, `shortStepZ`, exact bridges to `Collatz.step`, `minusControl`, and `stepD`;
  `pos_preserving_iff`, `neg_one_unique_neg_pos_preserving`; `IsOddPred`,
  `no_odd_pred_of_three_dvd`, `no_smaller_reaches_three_dvd`, and `one_of_three_branches_dead`.
* **Section 2 (Positivity-block uniqueness of `d = 1` & `d = 2^k₀ - 3` spectral gap):**
  `HasPositivityBlock`, `pos_odd_no_positivity_block_iff` (`d = 1` is the unique positive odd
  `d` coprime to 3 with zero positivity-blocked backward branches); `root_family_self_loop`,
  `root_family_blocked_below`, `root_family_next_two_children`, `root_family_spectral_gap`,
  `root_first_live_comparison`, and `plus_one_unique_root_family`.
* **Section 3 (Tree-completeness equivalences, coalescence, and minimal counterexamples):**
  `Coalesce`, `universalOne_iff_adjacent_coalesce`, `conjecture_iff_adjacent_coalesce`,
  `conjecture_iff_odd_adjacent_coalesce`, `minus_adjacent_coalesce_fails`,
  `plus5_adjacent_coalesce_fails`, `four_mul_coalesce_sign`, `IsMinBad`,
  `not_conjecture_iff_exists_isMinBad`, `isMinBad_no_drop`, `isMinBad_no_smaller_pred`,
  `isMinBad_no_smaller_coalesce`, `isMinBad_minus_five`, `isMinBad_plus5_three`,
  `isMinBad_plus13_thirteen`.
* **Section 4 (Minimal-counterexample sieve: `2`-adic forward + `3`-adic backward + Mersenne coalescence):**
  `wordK`, `wordC`, `wordC_not_three_dvd`, `shortStepZ_iterate_of_dvd`,
  `backward_word_exclusion`, `plus_backward_word_exclusion`, `minus_backward_word_boundary`,
  `min_bad_plus_mod_four`, `min_bad_plus_mod_three`, `min_bad_plus_mod_nine`,
  `min_bad_plus_mod_twelve`, `min_bad_plus_mod_sixteen`, `min_bad_plus_mod_36`,
  `min_bad_minus_mod_twelve`, `five_and_seventeen_exact_cycle_boundaries`,
  `mersenne_pred_coalesce`, `min_bad_not_mersenne_pred`, `min_bad_plus_mod_64_ne_15`.
* **Section 5 (Honest boundary audit):**
  `three_dvd_escapes_all_backward_words`, `backward_sieve_class_bijection`,
  `forward_word_mod_bijection`, `finite_sieve_survivor_family`,
  `plus439_positivity_blocks_and_cycle`, `rational_family_positivity_block`, and
  `wave14b_boundary_summary`.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

namespace Collatz.Wave14.SignSensitiveBackwardTree

open Collatz.Wave1.AdversarialBarriers (shortStep shortIter shortIter_realized allOdd_formula
  allOdd_strict minusControl)
open Collatz.Wave7.RedTeam.Dynamics (UniversalOne)
open Collatz.Wave10.RedTeam.Seal (minus_cycles)
open Collatz.Wave12.RedTeam (stepD stepD_two_mul stepD_odd basinD basinD_disjoint_of_cycles)

/-! ## Section 1: Unified signed `3n + d` dynamics and exact backward branching -/

/-- Ordinary step of `3n + d` on `ℤ` for any signed odd parameter `d`. -/
def stepZ (d n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else 3 * n + d

/-- Compressed step of `3n + d` on `ℤ`: `n / 2` if even, `(3n + d) / 2` if odd. -/
def shortStepZ (d n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

theorem stepZ_even {d n : ℤ} (h : n % 2 = 0) : stepZ d n = n / 2 := by
  simp [stepZ, h]

theorem stepZ_odd {d n : ℤ} (h : n % 2 ≠ 0) : stepZ d n = 3 * n + d := by
  simp [stepZ, h]

theorem shortStepZ_even {d n : ℤ} (h : n % 2 = 0) : shortStepZ d n = n / 2 := by
  simp [shortStepZ, h]

theorem shortStepZ_odd {d n : ℤ} (h : n % 2 ≠ 0) : shortStepZ d n = (3 * n + d) / 2 := by
  simp [shortStepZ, h]

theorem stepZ_one_nat (n : ℕ) : stepZ 1 (n : ℤ) = (Collatz.step n : ℤ) := by
  unfold stepZ Collatz.step
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp [h, hz]

theorem stepZ_neg_one_nat {n : ℕ} (hn : 0 < n) :
    stepZ (-1) (n : ℤ) = (minusControl n : ℤ) := by
  unfold stepZ minusControl
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp [h, hz]
    omega

theorem stepZ_pos_nat (d n : ℕ) : stepZ (d : ℤ) (n : ℤ) = (stepD d n : ℤ) := by
  unfold stepZ stepD
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp [h, hz]

theorem shortStepZ_one_nat (n : ℕ) : shortStepZ 1 (n : ℤ) = (shortStep n : ℤ) := by
  unfold shortStepZ shortStep
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    simp [h, hz]
  · have hz : (n : ℤ) % 2 ≠ 0 := by omega
    simp [h, hz]

theorem stepZ_iterate_one_nat (k n : ℕ) :
    (stepZ 1)^[k] (n : ℤ) = (Collatz.step^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepZ_one_nat, ih]

private theorem minusControl_pos {n : ℕ} (hn : 0 < n) : 0 < minusControl n := by
  unfold minusControl
  split <;> omega

private theorem minusControl_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < minusControl^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (minusControl_pos hn)

theorem stepZ_iterate_neg_one_nat (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (stepZ (-1))^[k] (n : ℤ) = (minusControl^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepZ_neg_one_nat hn,
      ih (minusControl_pos hn)]

theorem stepZ_iterate_pos_nat (d k n : ℕ) :
    (stepZ (d : ℤ))^[k] (n : ℤ) = ((stepD d)^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepZ_pos_nat, ih]

theorem shortStepZ_iterate_one_nat (k n : ℕ) :
    (shortStepZ 1)^[k] (n : ℤ) = (shortIter k n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, shortIter, shortStepZ_one_nat, ih]

/-- Every short step of `3n - 1` on a positive integer equals one or two ordinary `minusControl` steps. -/
theorem shortStepZ_neg_one_eq_iter {n : ℕ} (hn : 0 < n) :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧ shortStepZ (-1) (n : ℤ) = (minusControl^[e] n : ℤ) := by
  by_cases h : n % 2 = 0
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hz : (n : ℤ) % 2 = 0 := by omega
    simp [shortStepZ, minusControl, h, hz]
  · refine ⟨2, Or.inr rfl, ?_⟩
    have hz : (n : ℤ) % 2 ≠ 0 := by omega
    have hev : (3 * n - 1) % 2 = 0 := by omega
    simp only [shortStepZ, hz, ↓reduceIte, Function.iterate_succ_apply, Function.iterate_zero_apply,
      minusControl, h, hev]
    omega

theorem shortStepZ_neg_one_iterate_realized (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, (shortStepZ (-1))^[k] (n : ℤ) = (minusControl^[j] n : ℤ) := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨e, -, he⟩ := shortStepZ_neg_one_eq_iter hn
    rw [he]
    obtain ⟨j, hj⟩ := ih (minusControl_iterate_pos hn e)
    exact ⟨j + e, by rw [Function.iterate_add_apply, hj]⟩

/-- **Positivity preservation characterization:** `stepZ d` maps positive integers to positive
integers if and only if `-2 ≤ d`. -/
theorem pos_preserving_iff (d : ℤ) :
    (∀ n : ℤ, 0 < n → 0 < stepZ d n) ↔ -2 ≤ d := by
  constructor
  · intro h
    have h1 := h 1 (by omega)
    simp [stepZ] at h1
    omega
  · intro hd n hn
    unfold stepZ
    split_ifs with he
    · omega
    · omega

/-- **Uniqueness of `d = -1` among negative odd parameters:** `3n - 1` is the *only* negative
parameter with `gcd(d, 6) = 1` that preserves the positive integers. -/
theorem neg_one_unique_neg_pos_preserving {d : ℤ} (hneg : d < 0) (hodd : d % 2 = 1) :
    (∀ n : ℤ, 0 < n → 0 < stepZ d n) ↔ d = -1 := by
  rw [pos_preserving_iff]
  omega

/-- Odd Syracuse backward branching relation for `3n + d`: `w` is an odd positive predecessor of `a`
with `k ≥ 1` halvings (`3w + d = 2^k · a`). -/
def IsOddPred (d a w : ℤ) (k : ℕ) : Prop :=
  0 < w ∧ w % 2 = 1 ∧ 1 ≤ k ∧ 3 * w + d = (2 : ℤ) ^ k * a

/-- Existence of an odd predecessor at exponent `k` is equivalent to `3 ∣ (2^k · a - d)` together
with the Archimedean positivity bound `d < 2^k · a`. -/
theorem isOddPred_iff {d a : ℤ} (hd : d % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (∃ w : ℤ, IsOddPred d a w k) ↔ (3 : ℤ) ∣ ((2 : ℤ) ^ k * a - d) ∧ d < (2 : ℤ) ^ k * a := by
  have hev : (2 : ℤ) ^ k % 2 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]
    omega
  constructor
  · rintro ⟨w, hwpos, -, -, heq⟩
    refine ⟨⟨w, by linarith⟩, by linarith⟩
  · rintro ⟨⟨w, hw⟩, hlt⟩
    refine ⟨w, by linarith, ?_, hk, by linarith⟩
    have hmul : ((2 : ℤ) ^ k * a) % 2 = 0 := by
      rw [Int.mul_emod, hev]
      simp
    omega

theorem isOddPred_unique {d a w₁ w₂ : ℤ} {k : ℕ}
    (h1 : IsOddPred d a w₁ k) (h2 : IsOddPred d a w₂ k) : w₁ = w₂ := by
  linarith [h1.2.2.2, h2.2.2.2]

private theorem stepZ_pow_two_mul (d a : ℤ) (k : ℕ) :
    (stepZ d)^[k] ((2 : ℤ) ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    have hmul : (2 : ℤ) ^ k * 2 * a = 2 * ((2 : ℤ) ^ k * a) := by ring
    have hev : ((2 : ℤ) ^ k * 2 * a) % 2 = 0 := by rw [hmul]; exact Int.mul_emod_right 2 _
    have hdiv : (2 : ℤ) ^ k * 2 * a / 2 = (2 : ℤ) ^ k * a := by
      rw [hmul]; exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [stepZ_even hev, hdiv]
    exact ih

/-- Every odd backward predecessor `w` of `a` at exponent `k` reaches `a` in `k + 1` ordinary steps. -/
theorem isOddPred_reaches {d a w : ℤ} {k : ℕ} (h : IsOddPred d a w k) :
    (stepZ d)^[k + 1] w = a := by
  have hodd : w % 2 ≠ 0 := by have := h.2.1; omega
  rw [Function.iterate_succ_apply, stepZ_odd hodd, h.2.2.2]
  exact stepZ_pow_two_mul d a k

/-- Multiples of `3` are dead leaves of the odd Syracuse backward tree whenever `3 ∤ d`. -/
theorem no_odd_pred_of_three_dvd {d a w : ℤ} {k : ℕ}
    (hd3 : ¬ (3 : ℤ) ∣ d) (ha3 : (3 : ℤ) ∣ a) : ¬ IsOddPred d a w k := by
  rintro ⟨-, -, -, heq⟩
  apply hd3
  obtain ⟨q, rfl⟩ := ha3
  exact ⟨(2 : ℤ) ^ k * q - w, by linarith⟩

/-- **Leaf impenetrability of multiples of `3`:** under ANY `3n + d` with `3 ∤ d`, NO strictly
smaller positive integer `m < n` can EVER reach a multiple of `3` (`3 ∣ n`) in any number of steps. -/
theorem no_smaller_reaches_three_dvd {d m n : ℤ} (hd3 : ¬ (3 : ℤ) ∣ d)
    (hm : 0 < m) (hmn : m < n) (hn3 : (3 : ℤ) ∣ n) :
    ∀ t : ℕ, (stepZ d)^[t] m ≠ n := by
  intro t
  induction t generalizing m with
  | zero =>
    simp
    omega
  | succ t ih =>
    intro h
    -- If every step along `m → ... → n` were even, the value would never increase;
    -- hence there must be an odd step, and after the LAST odd step only halvings occur.
    have hex : ∃ j < t + 1, ((stepZ d)^[j] m) % 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hle : ∀ s ≤ t + 1, 0 ≤ (stepZ d)^[s] m ∧ (stepZ d)^[s] m ≤ m := by
        intro s hs
        induction s with
        | zero => simp; omega
        | succ s ihs =>
          obtain ⟨hnn, hprev⟩ := ihs (by omega)
          have hev := hall s (by omega)
          rw [Function.iterate_succ_apply', stepZ_even hev]
          omega
      have := (hle (t + 1) le_rfl).2
      omega
    -- Take the largest index `j < t + 1` with odd iterate!
    have key : ∀ (r : ℕ) (x : ℤ),
        (∀ i < r, ((stepZ d)^[i] x) % 2 = 0) →
        (stepZ d)^[r] x = n → (3 : ℤ) ∣ x := by
      intro r
      induction r with
      | zero =>
        intro x _ hx
        simp only [Function.iterate_zero_apply] at hx
        rwa [hx]
      | succ r ihr =>
        intro x hev hx
        have hx0 := hev 0 (by omega)
        simp only [Function.iterate_zero_apply] at hx0
        have hstep : stepZ d x = x / 2 := stepZ_even hx0
        have hdiv : (3 : ℤ) ∣ (x / 2) := by
          refine ihr (x / 2) (fun i hi => ?_) ?_
          · have := hev (i + 1) (by omega)
            rwa [Function.iterate_succ_apply, hstep] at this
          · rwa [Function.iterate_succ_apply, hstep] at hx
        obtain ⟨q, hq⟩ := hdiv
        have hx2 : x = 2 * (x / 2) := by omega
        exact ⟨2 * q, by linarith⟩
    -- Find the largest `j ≤ t` where `(stepZ d)^[j] m` is odd via induction on `t` from the end.
    have hasLastOdd : ∀ (N : ℕ) (P : ℕ → Prop) [DecidablePred P],
        (∃ j < N, P j) → ∃ j < N, P j ∧ ∀ i, j < i → i < N → ¬ P i := by
      intro N P _ hP
      induction N with
      | zero => obtain ⟨j, hj, _⟩ := hP; omega
      | succ N ihN =>
        by_cases hlast : P N
        · exact ⟨N, Nat.lt_succ_self N, hlast, fun i hi1 hi2 => by omega⟩
        · obtain ⟨j, hj, hPj⟩ := hP
          have hjN : j < N := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · exact hlt
            · exact absurd hPj hlast
          obtain ⟨j0, hj0, hPj0, hmax⟩ := ihN ⟨j, hjN, hPj⟩
          refine ⟨j0, Nat.lt_succ_of_lt hj0, hPj0, fun i hi1 hi2 => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi2) with hlt | rfl
          · exact hmax i hi1 hlt
          · exact hlast
    classical
    obtain ⟨j, hj, hjodd, hmax⟩ := hasLastOdd (t + 1) (fun i => ((stepZ d)^[i] m) % 2 ≠ 0) hex
    set u := (stepZ d)^[j] m with hu_def
    have hnext : (stepZ d)^[j + 1] m = 3 * u + d := by
      rw [Function.iterate_succ_apply', stepZ_odd hjodd]
    have htail : (stepZ d)^[t + 1 - (j + 1)] (3 * u + d) = n := by
      rw [← hnext, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j + 1 ≤ t + 1), h]
    have hev_tail : ∀ i < t + 1 - (j + 1), ((stepZ d)^[i] (3 * u + d)) % 2 = 0 := by
      intro i hi
      have hnot := hmax (i + (j + 1)) (by omega) (by omega)
      push Not at hnot
      rwa [Function.iterate_add_apply, hnext] at hnot
    have h3dvd : (3 : ℤ) ∣ (3 * u + d) := key (t + 1 - (j + 1)) (3 * u + d) hev_tail htail
    obtain ⟨q, hq⟩ := h3dvd
    exact hd3 ⟨q - u, by linarith⟩

/-- **Exact mod-9 dead-leaf periodicity:** for any `d, a` with `3 ∤ d` and `3 ∤ a`, three
consecutive valid odd-branch exponents `k, k + 2, k + 4` hit all three residue classes modulo `3`.
In particular, **exactly one of the three children is a dead leaf (`3 ∣ w`)** and the other two are
live (`w % 3 = 1` and `w % 3 = 2`). -/
theorem one_of_three_branches_dead {d a w₀ w₁ w₂ : ℤ} {k : ℕ}
    (ha3 : ¬ (3 : ℤ) ∣ a)
    (h0 : IsOddPred d a w₀ k) (h1 : IsOddPred d a w₁ (k + 2)) (h2 : IsOddPred d a w₂ (k + 4)) :
    (w₀ % 3 ≠ w₁ % 3 ∧ w₁ % 3 ≠ w₂ % 3 ∧ w₀ % 3 ≠ w₂ % 3) ∧
    ((3 : ℤ) ∣ w₀ ∨ (3 : ℤ) ∣ w₁ ∨ (3 : ℤ) ∣ w₂) := by
  have e0 := h0.2.2.2
  have e1 := h1.2.2.2
  have e2 := h2.2.2.2
  have h2k : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ k := by
    intro hdiv
    have h3p : Prime (3 : ℤ) := Int.prime_three
    have := h3p.dvd_of_dvd_pow hdiv
    omega
  have ha_mod : ((2 : ℤ) ^ k * a) % 3 ≠ 0 := by
    intro hzero
    have hdiv : (3 : ℤ) ∣ (2 : ℤ) ^ k * a := Int.dvd_of_emod_eq_zero hzero
    rcases Int.prime_three.dvd_or_dvd hdiv with h | h
    · exact h2k h
    · exact ha3 h
  have hd1 : w₁ - w₀ = (2 : ℤ) ^ k * a := by
    have hp : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by ring
    rw [hp] at e1
    linarith
  have hd2 : w₂ - w₁ = 4 * ((2 : ℤ) ^ k * a) := by
    have hp1 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by ring
    have hp2 : (2 : ℤ) ^ (k + 4) = 16 * (2 : ℤ) ^ k := by ring
    rw [hp1] at e1
    rw [hp2] at e2
    linarith
  have hne01 : w₀ % 3 ≠ w₁ % 3 := by omega
  have hne12 : w₁ % 3 ≠ w₂ % 3 := by omega
  have hne02 : w₀ % 3 ≠ w₂ % 3 := by omega
  refine ⟨⟨hne01, hne12, hne02⟩, ?_⟩
  have hm0 : w₀ % 3 = 0 ∨ w₀ % 3 = 1 ∨ w₀ % 3 = 2 := by omega
  have hm1 : w₁ % 3 = 0 ∨ w₁ % 3 = 1 ∨ w₁ % 3 = 2 := by omega
  have hm2 : w₂ % 3 = 0 ∨ w₂ % 3 = 1 ∨ w₂ % 3 = 2 := by omega
  rcases hm0 with h | h | h
  · exact Or.inl (Int.dvd_of_emod_eq_zero h)
  · rcases hm1 with h' | h' | h'
    · exact Or.inr (Or.inl (Int.dvd_of_emod_eq_zero h'))
    · omega
    · rcases hm2 with h'' | h'' | h''
      · exact Or.inr (Or.inr (Int.dvd_of_emod_eq_zero h''))
      · omega
      · omega
  · rcases hm1 with h' | h' | h'
    · exact Or.inr (Or.inl (Int.dvd_of_emod_eq_zero h'))
    · rcases hm2 with h'' | h'' | h''
      · exact Or.inr (Or.inr (Int.dvd_of_emod_eq_zero h''))
      · omega
      · omega
    · omega

/-! ## Section 2: Positivity-block uniqueness of `d = 1` & the `d = 2^k₀ - 3` spectral gap -/

/-- A parameter `d` has a **positivity-blocked backward branch** when some odd positive `a`
coprime to `3` satisfies the congruence `3 ∣ (2^k · a - d)` at an exponent `k ≥ 1` where
`2^k · a ≤ d`, preventing a positive odd predecessor. -/
def HasPositivityBlock (d : ℤ) : Prop :=
  ∃ a : ℤ, 0 < a ∧ a % 2 = 1 ∧ ¬ (3 : ℤ) ∣ a ∧
    ∃ k : ℕ, 1 ≤ k ∧ (3 : ℤ) ∣ ((2 : ℤ) ^ k * a - d) ∧ (2 : ℤ) ^ k * a ≤ d

theorem plus_one_no_positivity_block : ¬ HasPositivityBlock 1 := by
  rintro ⟨a, ha, -, -, k, hk, -, hle⟩
  have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
      _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  nlinarith

theorem minus_one_no_positivity_block : ¬ HasPositivityBlock (-1) := by
  rintro ⟨a, ha, -, -, k, hk, -, hle⟩
  have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
      _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  nlinarith

/-- **Uniqueness of `d = 1` for zero positivity blocks:** among all positive odd integers `d`
coprime to `3`, `d = 1` is the UNIQUE parameter with no positivity-blocked backward branches. -/
theorem pos_odd_no_positivity_block_iff {d : ℤ} (hd : 0 < d) (hodd : d % 2 = 1)
    (hd3 : ¬ (3 : ℤ) ∣ d) : ¬ HasPositivityBlock d ↔ d = 1 := by
  constructor
  · intro hno
    by_contra hne
    have hge5 : 5 ≤ d := by
      have hmod : d % 3 = 1 ∨ d % 3 = 2 := by
        have := Int.emod_nonneg d (by norm_num : (3 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 3)
        have hnz : d % 3 ≠ 0 := fun h => hd3 (Int.dvd_of_emod_eq_zero h)
        omega
      omega
    apply hno
    by_cases hmod : d % 3 = 2
    · refine ⟨1, by omega, by omega, by omega, 1, le_rfl, ?_, by omega⟩
      exact Int.dvd_of_emod_eq_zero (by omega)
    · have hmod1 : d % 3 = 1 := by
        have hnz : d % 3 ≠ 0 := fun h => hd3 (Int.dvd_of_emod_eq_zero h)
        omega
      refine ⟨1, by omega, by omega, by omega, 2, by omega, ?_, by omega⟩
      exact Int.dvd_of_emod_eq_zero (by omega)
  · rintro rfl
    exact plus_one_no_positivity_block

/-- In the root-loop family `d = 2^k₀ - 3` (`k₀ ≥ 1`, covering `d = -1, 1, 5, 13, 29, ...`),
`1` is a 1-Syracuse-step self-loop at exponent `k₀`, and reaches itself in `k₀ + 1` ordinary steps. -/
theorem root_family_self_loop {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 1 k₀ ∧
    (stepZ ((2 : ℤ) ^ k₀ - 3))^[k₀ + 1] 1 = 1 := by
  have hpred : IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 1 k₀ := ⟨by omega, by omega, hk₀, by ring⟩
  exact ⟨hpred, isOddPred_reaches hpred⟩

/-- Every positive exponent `k < k₀` of the same parity as `k₀` is a positivity-blocked slot at
the root `a = 1` for `d = 2^k₀ - 3`. -/
theorem root_family_blocked_below {k₀ k : ℕ} (hk : 1 ≤ k) (hlt : k < k₀)
    (hpar : k % 2 = k₀ % 2) :
    (3 : ℤ) ∣ ((2 : ℤ) ^ k * 1 - ((2 : ℤ) ^ k₀ - 3)) ∧
    (2 : ℤ) ^ k * 1 ≤ (2 : ℤ) ^ k₀ - 3 := by
  obtain ⟨m, hm⟩ : ∃ m, k₀ = k + 2 * m ∧ 1 ≤ m := ⟨(k₀ - k) / 2, by omega, by omega⟩
  have h4m : (3 : ℤ) ∣ ((4 : ℤ) ^ m - 1) := by
    have : ((4 : ℤ) ^ m - 1) % 3 = 0 := by
      clear hm hlt hk hpar
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ]; omega
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨q, hq⟩ := h4m
  have hpow : (2 : ℤ) ^ k₀ = (2 : ℤ) ^ k * (4 : ℤ) ^ m := by
    rw [hm.1, pow_add, pow_mul]
    norm_num
  constructor
  · refine ⟨1 - (2 : ℤ) ^ k * q, ?_⟩
    rw [hpow]
    linear_combination -((2 : ℤ) ^ k) * hq
  · have h2k : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h4ge : (4 : ℤ) ≤ (4 : ℤ) ^ m := by
      calc (4 : ℤ) = (4 : ℤ) ^ 1 := by norm_num
        _ ≤ (4 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm.2
    rw [hpow]
    nlinarith

/-- In the root-loop family `d = 2^k₀ - 3`, the first two non-root odd predecessors of `1` occur
at `k₀ + 2` (giving `2^k₀ + 1`) and `k₀ + 4` (giving `5 · 2^k₀ + 1`), and NO odd predecessor of
`1` exists at any exponent `< k₀`, at `k₀ + 1`, or at `k₀ + 3`. -/
theorem root_family_next_two_children {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 ((2 : ℤ) ^ k₀ + 1) (k₀ + 2) ∧
    IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 (5 * (2 : ℤ) ^ k₀ + 1) (k₀ + 4) ∧
    (∀ k < k₀, ∀ w, ¬ IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 w k) ∧
    (∀ w, ¬ IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 w (k₀ + 1)) ∧
    (∀ w, ¬ IsOddPred ((2 : ℤ) ^ k₀ - 3) 1 w (k₀ + 3)) := by
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k₀ := by positivity
  have h2k_ev : (2 : ℤ) ^ k₀ % 2 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
    rw [pow_succ]; omega
  refine ⟨⟨by omega, by omega, by omega, by ring⟩,
    ⟨by omega, by omega, by omega, by ring⟩,
    fun k hlt w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (k₀ - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : 2 * (2 : ℤ) ^ (k₀ - 1) = (2 : ℤ) ^ k₀ := by
      conv_rhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
      ring
    have heq := hw.2.2.2
    have hw1 : 1 ≤ w := hw.1
    -- `3w + (2^k₀ - 3) = 2^k` implies `2^k₀ ≤ 2^k`, contradicting `k < k₀`!
    linarith
  · have heq := hw.2.2.2
    have hp : (2 : ℤ) ^ (k₀ + 1) = 2 * (2 : ℤ) ^ k₀ := by ring
    have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ k₀ := ⟨w - 1, by linarith⟩
    have := Int.prime_three.dvd_of_dvd_pow h3
    omega
  · have heq := hw.2.2.2
    have hp : (2 : ℤ) ^ (k₀ + 3) = 8 * (2 : ℤ) ^ k₀ := by ring
    have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ k₀ := ⟨(w - 1) - 2 * (2 : ℤ) ^ k₀, by linarith⟩
    have := Int.prime_three.dvd_of_dvd_pow h3
    omega

private theorem two_pow_mod_three (k : ℕ) :
    (k % 2 = 0 → (2 : ℤ) ^ k % 3 = 1) ∧ (k % 2 = 1 → (2 : ℤ) ^ k % 3 = 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro h
    · have hk1 : k % 2 = 1 := by omega
      have h2 := ih.2 hk1
      rw [pow_succ]; omega
    · have hk0 : k % 2 = 0 := by omega
      have h1 := ih.1 hk0
      rw [pow_succ]; omega

/-- **Root-branching spectral gap dichotomy for `d = 2^k₀ - 3`:**
- When `k₀` is **even** (`d = 1, 13, 61, ...`), the first non-root child `2^k₀ + 1` is **LIVE**
  (`3 ∤ (2^k₀ + 1)`), while the second child `5 · 2^k₀ + 1` is a dead leaf.
- When `k₀` is **odd** (`d = -1, 5, 29, ...`), the first non-root child `2^k₀ + 1` is a **DEAD
  LEAF** (`3 ∣ (2^k₀ + 1)`), forcing a 2-bit spectral jump to `5 · 2^k₀ + 1`! -/
theorem root_family_spectral_gap (k₀ : ℕ) :
    (k₀ % 2 = 0 → ¬ (3 : ℤ) ∣ ((2 : ℤ) ^ k₀ + 1) ∧ (3 : ℤ) ∣ (5 * (2 : ℤ) ^ k₀ + 1)) ∧
    (k₀ % 2 = 1 → (3 : ℤ) ∣ ((2 : ℤ) ^ k₀ + 1) ∧ ¬ (3 : ℤ) ∣ (5 * (2 : ℤ) ^ k₀ + 1)) := by
  have hm := two_pow_mod_three k₀
  constructor <;> intro hpar
  · have h2 := hm.1 hpar
    refine ⟨fun hdiv => ?_, Int.dvd_of_emod_eq_zero (by omega)⟩
    have := Int.emod_eq_zero_of_dvd hdiv
    omega
  · have h2 := hm.2 hpar
    refine ⟨Int.dvd_of_emod_eq_zero (by omega), fun hdiv => ?_⟩
    have := Int.emod_eq_zero_of_dvd hdiv
    omega

/-- **Concrete root-tree comparison (`3n+1` vs `3n-1`, `3n+5`, `3n+13`):**
- `3n + 1`: `first_live = 5` (no positivity blocks).
- `3n - 1`: `w(3) = 3` is a dead leaf (`3 ∣ 3`), `first_live = 11`.
- `3n + 5`: `k = 1` positivity-blocked, `w(5) = 9` is a dead leaf (`3 ∣ 9`), `first_live = 41`.
- `3n + 13`: `k = 2` positivity-blocked, `first_live = 17`. -/
theorem root_first_live_comparison :
    (IsOddPred 1 1 5 4 ∧ ¬ (3 : ℤ) ∣ (5 : ℤ) ∧ ¬ HasPositivityBlock 1) ∧
    (IsOddPred (-1) 1 3 3 ∧ (3 : ℤ) ∣ (3 : ℤ) ∧ IsOddPred (-1) 1 11 5 ∧ ¬ (3 : ℤ) ∣ (11 : ℤ)) ∧
    (HasPositivityBlock 5 ∧ IsOddPred 5 1 9 5 ∧ (3 : ℤ) ∣ (9 : ℤ) ∧
      IsOddPred 5 1 41 7 ∧ ¬ (3 : ℤ) ∣ (41 : ℤ)) ∧
    (HasPositivityBlock 13 ∧ IsOddPred 13 1 17 6 ∧ ¬ (3 : ℤ) ∣ (17 : ℤ)) := by
  refine ⟨⟨⟨by omega, by omega, by omega, by norm_num⟩, by omega, plus_one_no_positivity_block⟩,
    ⟨⟨by omega, by omega, by omega, by norm_num⟩, by omega,
     ⟨by omega, by omega, by omega, by norm_num⟩, by omega⟩,
    ⟨⟨1, by omega, by omega, by omega, 1, by omega, by norm_num, by norm_num⟩,
     ⟨by omega, by omega, by omega, by norm_num⟩, by omega,
     ⟨by omega, by omega, by omega, by norm_num⟩, by omega⟩,
    ⟨⟨1, by omega, by omega, by omega, 2, by omega, by norm_num, by norm_num⟩,
     ⟨by omega, by omega, by omega, by norm_num⟩, by omega⟩⟩

/-- **Exact algebraic uniqueness of `3n + 1` in the `2^k₀ - 3` family:** `k₀ = 2` (`d = 1`) is
the UNIQUE member with both zero positivity-blocked backward slots AND a live first non-root child. -/
theorem plus_one_unique_root_family {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (¬ HasPositivityBlock ((2 : ℤ) ^ k₀ - 3) ∧ ¬ (3 : ℤ) ∣ ((2 : ℤ) ^ k₀ + 1)) ↔ k₀ = 2 := by
  constructor
  · rintro ⟨hno, hlive⟩
    have hev : k₀ % 2 = 0 := by
      by_contra hodd
      have h1 : k₀ % 2 = 1 := by omega
      exact hlive ((root_family_spectral_gap k₀).2 h1).1
    by_contra hne
    have hge4 : 4 ≤ k₀ := by omega
    apply hno
    obtain ⟨hdvd, hle⟩ := root_family_blocked_below (k₀ := k₀) (k := 2) (by omega) (by omega)
      (by omega)
    exact ⟨1, by omega, by omega, by omega, 2, by omega, hdvd, hle⟩
  · rintro rfl
    refine ⟨by simpa using plus_one_no_positivity_block, by norm_num⟩

/-! ## Section 3: Tree-completeness equivalences, coalescence, and minimal counterexamples -/

/-- Two states `a, b` **coalesce** under `T` if their forward orbits eventually meet. -/
def Coalesce (T : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∃ i j : ℕ, T^[i] a = T^[j] b

theorem Coalesce.refl (T : ℕ → ℕ) (a : ℕ) : Coalesce T a a := ⟨0, 0, rfl⟩

theorem Coalesce.symm {T : ℕ → ℕ} {a b : ℕ} (h : Coalesce T a b) : Coalesce T b a := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

theorem Coalesce.trans {T : ℕ → ℕ} {a b c : ℕ}
    (hab : Coalesce T a b) (hbc : Coalesce T b c) : Coalesce T a c := by
  obtain ⟨i, j, hij⟩ := hab
  obtain ⟨r, s, hrs⟩ := hbc
  rcases le_total j r with hjr | hrj
  · refine ⟨(r - j) + i, s, ?_⟩
    rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hjr, hrs]
  · refine ⟨i, (j - r) + s, ?_⟩
    rw [Function.iterate_add_apply, ← hrs, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hrj, hij]

/-- Reaching `1` is equivalent to coalescing with `1` whenever `1` lies on a finite cycle. -/
theorem reaches_one_iff_coalesce_one {T : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (h1 : T^[p] 1 = 1) (n : ℕ) :
    (∃ k, T^[k] n = 1) ↔ Coalesce T n 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, 0, hk⟩
  · rintro ⟨i, j, hij⟩
    have hfix : T^[p * j] 1 = 1 := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed h1 j
    have hle : j ≤ p * j := Nat.le_mul_of_pos_left j hp
    refine ⟨(p * j - j) + i, ?_⟩
    rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, hfix]

/-- **Adjacent-integer tree-completeness equivalence:** for any map with a `1`-cycle,
`UniversalOne T` holds iff every consecutive pair `(m, m + 1)` coalesces. -/
theorem universalOne_iff_adjacent_coalesce {T : ℕ → ℕ} {p : ℕ} (hp : 0 < p) (h1 : T^[p] 1 = 1) :
    UniversalOne T ↔ ∀ m : ℕ, 0 < m → Coalesce T m (m + 1) := by
  constructor
  · intro hU m hm
    obtain ⟨i, hi⟩ := hU m hm
    obtain ⟨j, hj⟩ := hU (m + 1) (by omega)
    exact ⟨i, j, hi.trans hj.symm⟩
  · intro hadj n hn
    rw [reaches_one_iff_coalesce_one hp h1]
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Coalesce.refl T 1
      · exact (hadj k hk).symm.trans (ih hk)

private theorem iter_eq_iterate_step (k n : ℕ) : Collatz.iter k n = Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Collatz.iter, Function.iterate_succ_apply, ih]

theorem conjecture_iff_universalOne : Collatz.Conjecture ↔ UniversalOne Collatz.step := by
  constructor <;> intro h n hn <;> obtain ⟨k, hk⟩ := h n hn <;>
    exact ⟨k, by simpa [iter_eq_iterate_step] using hk⟩

theorem conjecture_iff_adjacent_coalesce :
    Collatz.Conjecture ↔ ∀ m : ℕ, 0 < m → Coalesce Collatz.step m (m + 1) := by
  rw [conjecture_iff_universalOne]
  exact universalOne_iff_adjacent_coalesce (p := 3) (by norm_num) (by decide)

/-- **Odd-adjacent coalescence equivalence:** `Collatz.Conjecture` holds iff every consecutive
pair of odd integers `(2k + 1, 2k + 3)` coalesces. -/
theorem conjecture_iff_odd_adjacent_coalesce :
    Collatz.Conjecture ↔ ∀ k : ℕ, Coalesce Collatz.step (2 * k + 1) (2 * k + 3) := by
  rw [conjecture_iff_universalOne]
  constructor
  · intro hU k
    obtain ⟨i, hi⟩ := hU (2 * k + 1) (by omega)
    obtain ⟨j, hj⟩ := hU (2 * k + 3) (by omega)
    exact ⟨i, j, hi.trans hj.symm⟩
  · intro hodd
    have hodd_one : ∀ k : ℕ, Coalesce Collatz.step (2 * k + 1) 1 := by
      intro k
      induction k with
      | zero => exact Coalesce.refl _ 1
      | succ k ih => exact (hodd k).symm.trans ih
    intro n hn
    rw [reaches_one_iff_coalesce_one (p := 3) (by norm_num) (by decide)]
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    obtain ⟨k, rfl⟩ := hm
    have hpow : Collatz.step^[e] (2 ^ e * (2 * k + 1)) = 2 * k + 1 := by
      have hZ := stepZ_pow_two_mul 1 (2 * k + 1 : ℕ) e
      rw [show (2 : ℤ) ^ e * ((2 * k + 1 : ℕ) : ℤ) = ((2 ^ e * (2 * k + 1) : ℕ) : ℤ) by push_cast; ring,
        stepZ_iterate_one_nat] at hZ
      exact_mod_cast hZ
    exact (Coalesce.trans ⟨e, 0, hpow⟩ (hodd_one k))

/-- Adjacent coalescence genuinely **fails** for `3n - 1`: `(4, 5)` and `(3, 5)` never coalesce. -/
theorem minus_adjacent_coalesce_fails :
    ¬ Coalesce minusControl 4 5 ∧ ¬ Coalesce minusControl 3 5 := by
  have h1 : minusControl^[2] 1 = 1 := minus_cycles.1
  have h51 : ∀ k, minusControl^[k] 5 ≠ 1 := minus_cycles.2.2.2.1
  have h4 : minusControl^[2] 4 = 1 := by decide
  have h3 : minusControl^[4] 3 = 1 := by decide
  constructor
  · rintro h
    have h5c : Coalesce minusControl 5 1 := h.symm.trans ⟨2, 0, h4⟩
    obtain ⟨k, hk⟩ := (reaches_one_iff_coalesce_one (p := 2) (by norm_num) h1 5).mpr h5c
    exact h51 k hk
  · rintro h
    have h5c : Coalesce minusControl 5 1 := h.symm.trans ⟨4, 0, h3⟩
    obtain ⟨k, hk⟩ := (reaches_one_iff_coalesce_one (p := 2) (by norm_num) h1 5).mpr h5c
    exact h51 k hk

private theorem plus5_stays (L : List ℕ) (hL : ∀ x ∈ L, stepD 5 x ∈ L) (x : ℕ) (hx : x ∈ L)
    (k : ℕ) : (stepD 5)^[k] x ∈ L := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (hL x hx)

private theorem plus5_not_coalesce_of_disj {a b : ℕ} (L₁ L₂ : List ℕ)
    (ha : a ∈ L₁) (c₁ : ∀ x ∈ L₁, stepD 5 x ∈ L₁)
    (hb : b ∈ L₂) (c₂ : ∀ x ∈ L₂, stepD 5 x ∈ L₂)
    (hdisj : ∀ x ∈ L₁, x ∉ L₂) : ¬ Coalesce (stepD 5) a b := by
  rintro ⟨i, j, hij⟩
  have h1 := plus5_stays L₁ c₁ a ha i
  have h2 := plus5_stays L₂ c₂ b hb j
  rw [hij] at h1
  exact hdisj _ h1 h2

/-- Adjacent coalescence genuinely **fails** for `3n + 5`: `(2, 3)`, `(4, 5)`, `(18, 19)`, and
`(22, 23)` all lie in disjoint basins. -/
theorem plus5_adjacent_coalesce_fails :
    ¬ Coalesce (stepD 5) 2 3 ∧ ¬ Coalesce (stepD 5) 4 5 ∧
    ¬ Coalesce (stepD 5) 18 19 ∧ ¬ Coalesce (stepD 5) 22 23 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact plus5_not_coalesce_of_disj
      [1, 8, 4, 2] [3, 14, 7, 26, 13, 44, 22, 11, 38, 19, 62, 31, 98, 49, 152, 76]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact plus5_not_coalesce_of_disj
      [1, 8, 4, 2] [5, 20, 10]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact plus5_not_coalesce_of_disj
      [18, 9, 32, 16, 8, 4, 2, 1] [19, 62, 31, 98, 49, 152, 76, 38]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- Note: `22 → 11 → 38 → 19` (19-basin) while `23` is in the 23-cycle!
    exact plus5_not_coalesce_of_disj
      [22, 11, 38, 19, 62, 31, 98, 49, 152, 76] [23, 74, 37, 116, 58, 29, 92, 46]
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Sign-sensitive `4u`-coalescence law:**
- Under `3n + 1`, `8k + 4` and `8k + 5` (gap `+1`) ALWAYS coalesce in 3 steps.
- Under `3n - 1`, `8k + 3` and `8k + 4` (gap `-1`) ALWAYS coalesce in 3 steps (while `(4, 5)` fails).
- Under `3n + 5`, `8k + 4` and `8k + 9` (gap `+5`) ALWAYS coalesce in 3 steps (while `(4, 5)` fails). -/
theorem four_mul_coalesce_sign (k : ℕ) :
    Collatz.step^[3] (8 * k + 4) = Collatz.step^[3] (8 * k + 5) ∧
    minusControl^[3] (8 * k + 3) = minusControl^[3] (8 * k + 4) ∧
    (stepD 5)^[3] (8 * k + 4) = (stepD 5)^[3] (8 * k + 9) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Collatz.step^[3] (8 * k + 4) = 6 * k + 4 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Collatz.step]
      have a1 : (8 * k + 4) % 2 = 0 := by omega
      have a2 : (8 * k + 4) / 2 = 4 * k + 2 := by omega
      have a3 : (4 * k + 2) % 2 = 0 := by omega
      have a4 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
      simp [a1, a2, a3, a4]; omega
    have h2 : Collatz.step^[3] (8 * k + 5) = 6 * k + 4 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Collatz.step]
      have a1 : (8 * k + 5) % 2 ≠ 0 := by omega
      have a2 : (3 * (8 * k + 5) + 1) % 2 = 0 := by omega
      have a3 : (3 * (8 * k + 5) + 1) / 2 = 12 * k + 8 := by omega
      have a4 : (12 * k + 8) % 2 = 0 := by omega
      have a5 : (12 * k + 8) / 2 = 6 * k + 4 := by omega
      simp [a1, a2, a3, a4, a5]
    exact h1.trans h2.symm
  · have h1 : minusControl^[3] (8 * k + 3) = 6 * k + 2 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, minusControl]
      have a1 : (8 * k + 3) % 2 ≠ 0 := by omega
      have a2 : (3 * (8 * k + 3) - 1) % 2 = 0 := by omega
      have a3 : (3 * (8 * k + 3) - 1) / 2 = 12 * k + 4 := by omega
      have a4 : (12 * k + 4) % 2 = 0 := by omega
      have a5 : (12 * k + 4) / 2 = 6 * k + 2 := by omega
      simp [a1, a2, a3, a4, a5]
    have h2 : minusControl^[3] (8 * k + 4) = 6 * k + 2 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, minusControl]
      have a1 : (8 * k + 4) % 2 = 0 := by omega
      have a2 : (8 * k + 4) / 2 = 4 * k + 2 := by omega
      have a3 : (4 * k + 2) % 2 = 0 := by omega
      have a4 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
      simp [a1, a2, a3, a4]; omega
    exact h1.trans h2.symm
  · have h1 : (stepD 5)^[3] (8 * k + 4) = 6 * k + 8 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, stepD]
      have a1 : (8 * k + 4) % 2 = 0 := by omega
      have a2 : (8 * k + 4) / 2 = 4 * k + 2 := by omega
      have a3 : (4 * k + 2) % 2 = 0 := by omega
      have a4 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
      simp [a1, a2, a3, a4]; omega
    have h2 : (stepD 5)^[3] (8 * k + 9) = 6 * k + 8 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, stepD]
      have a1 : (8 * k + 9) % 2 ≠ 0 := by omega
      have a2 : (3 * (8 * k + 9) + 5) % 2 = 0 := by omega
      have a3 : (3 * (8 * k + 9) + 5) / 2 = 12 * k + 16 := by omega
      have a4 : (12 * k + 16) % 2 = 0 := by omega
      have a5 : (12 * k + 16) / 2 = 6 * k + 8 := by omega
      simp [a1, a2, a3, a4, a5]
    exact h1.trans h2.symm

/-- `n` is the **minimal positive counterexample** to `UniversalOne T`. -/
def IsMinBad (T : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ (∀ k : ℕ, T^[k] n ≠ 1) ∧ ∀ m : ℕ, 0 < m → m < n → ∃ k : ℕ, T^[k] m = 1

theorem not_universalOne_iff_exists_isMinBad (T : ℕ → ℕ) :
    ¬ UniversalOne T ↔ ∃ n : ℕ, IsMinBad T n := by
  classical
  constructor
  · intro hnot
    have hex : ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, T^[k] n ≠ 1 := by
      unfold UniversalOne at hnot
      push Not at hnot
      exact hnot
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm hlt => ?_⟩
    have hnotm := Nat.find_min hex hlt
    push Not at hnotm
    exact hnotm hm
  · rintro ⟨n, hn, hbad, -⟩ hU
    obtain ⟨k, hk⟩ := hU n hn
    exact hbad k hk

theorem not_conjecture_iff_exists_isMinBad :
    ¬ Collatz.Conjecture ↔ ∃ n : ℕ, IsMinBad Collatz.step n := by
  rw [conjecture_iff_universalOne]
  exact not_universalOne_iff_exists_isMinBad Collatz.step

/-- **Forward drop exclusion:** a minimal counterexample `n_*` can never hit any positive integer
strictly smaller than `n_*`. -/
theorem isMinBad_no_drop {T : ℕ → ℕ} {n : ℕ} (h : IsMinBad T n) (k : ℕ)
    (hpos : 0 < T^[k] n) : n ≤ T^[k] n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := h.2.2 (T^[k] n) hpos hlt
  exact h.2.1 (j + k) (by rw [Function.iterate_add_apply, hj])

/-- **Backward predecessor exclusion:** no strictly smaller positive integer `m < n_*` can ever
reach `n_*`. -/
theorem isMinBad_no_smaller_pred {T : ℕ → ℕ} {n : ℕ} {p : ℕ} (hp : 0 < p) (h1 : T^[p] 1 = 1)
    (h : IsMinBad T n) {m : ℕ} (hm : 0 < m) (hmn : m < n) (k : ℕ) : T^[k] m ≠ n := by
  intro hk
  obtain ⟨j, hj⟩ := h.2.2 m hm hmn
  have hcoal : Coalesce T n 1 := Coalesce.trans ⟨0, k, hk.symm⟩ ⟨j, 0, hj⟩
  obtain ⟨r, hr⟩ := (reaches_one_iff_coalesce_one hp h1 n).mpr hcoal
  exact h.2.1 r hr

/-- **Coalescence exclusion:** no strictly smaller positive integer `m < n_*` can coalesce with
`n_*`. -/
theorem isMinBad_no_smaller_coalesce {T : ℕ → ℕ} {n : ℕ} {p : ℕ} (hp : 0 < p) (h1 : T^[p] 1 = 1)
    (h : IsMinBad T n) {m : ℕ} (hm : 0 < m) (hmn : m < n) : ¬ Coalesce T m n := by
  intro hcoal
  obtain ⟨j, hj⟩ := h.2.2 m hm hmn
  have hnc : Coalesce T n 1 := hcoal.symm.trans ⟨j, 0, hj⟩
  obtain ⟨r, hr⟩ := (reaches_one_iff_coalesce_one hp h1 n).mpr hnc
  exact h.2.1 r hr

/-- The exact minimal counterexample of `3n - 1` is `n_* = 5`. -/
theorem isMinBad_minus_five : IsMinBad minusControl 5 := by
  refine ⟨by norm_num, minus_cycles.2.2.2.1, fun m hm hlt => ?_⟩
  interval_cases m
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩

/-- The exact minimal counterexample of `3n + 5` is `n_* = 3` (which enters the `19`-cycle). -/
theorem isMinBad_plus5_three : IsMinBad (stepD 5) 3 := by
  refine ⟨by norm_num, fun k hk => ?_, fun m hm hlt => ?_⟩
  · have hmem := plus5_stays
      [3, 14, 7, 26, 13, 44, 22, 11, 38, 19, 62, 31, 98, 49, 152, 76]
      (by decide) 3 (by decide) k
    rw [hk] at hmem
    exact absurd hmem (by decide)
  · interval_cases m
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem plus13_stays (L : List ℕ) (hL : ∀ x ∈ L, stepD 13 x ∈ L) (x : ℕ) (hx : x ∈ L)
    (k : ℕ) : (stepD 13)^[k] x ∈ L := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (hL x hx)

/-- The exact minimal counterexample of `3n + 13` is `n_* = 13` (`1..12` all reach `1`, while
`13 → 52 → 26 → 13` is a scaled copy of the `1`-cycle). -/
theorem isMinBad_plus13_thirteen : IsMinBad (stepD 13) 13 := by
  refine ⟨by norm_num, fun k hk => ?_, fun m hm hlt => ?_⟩
  · have hmem := plus13_stays [13, 52, 26] (by decide) 13 (by decide) k
    rw [hk] at hmem
    exact absurd hmem (by decide)
  · interval_cases m
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨17, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨12, by decide⟩
    · exact ⟨18, by decide⟩
    · exact ⟨9, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨16, by decide⟩
    · exact ⟨13, by decide⟩
    · exact ⟨15, by decide⟩
    · exact ⟨19, by decide⟩

/-! ## Section 4: Minimal-counterexample sieve (`2`-adic forward + `3`-adic backward + Mersenne coalescence) -/

/-- Number of odd (`true`) steps in a parity word `w`. -/
def wordK : List Bool → ℕ
  | [] => 0
  | false :: w => wordK w
  | true :: w => wordK w + 1

/-- Parity-word affine numerator in prepend convention (`C([]) = 0`, `C(0::w) = 2 C(w)`,
`C(1::w) = 3^{K(w)} + 2 C(w)`). -/
def wordC : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * wordC w
  | true :: w => 3 ^ wordK w + 2 * wordC w

/-- For every parity word with at least one odd step, `3 ∤ wordC w`. -/
theorem wordC_not_three_dvd : ∀ w : List Bool, 0 < wordK w → ¬ 3 ∣ wordC w
  | [], h => by simp [wordK] at h
  | false :: w, h => by
    simp only [wordK, wordC] at h ⊢
    intro hdiv
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdiv with h32 | h3w
    · omega
    · exact wordC_not_three_dvd w h h3w
  | true :: w, _ => by
    simp only [wordC]
    rcases Nat.eq_zero_or_pos (wordK w) with hk | hk
    · have hcw : wordC w = 0 := by
        clear * - hk
        induction w with
        | nil => rfl
        | cons b w ih =>
          cases b
          · simp [wordK] at hk; simp [wordC, ih hk]
          · simp [wordK] at hk
      rw [hk, hcw]
      norm_num
    · have h3pow : 3 ∣ 3 ^ wordK w := dvd_pow_self 3 hk.ne'
      intro hdiv
      have h2w : 3 ∣ 2 * wordC w := (Nat.dvd_add_right h3pow).mp hdiv
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2w with h32 | h3w
      · omega
      · exact wordC_not_three_dvd w hk h3w

/-- **Automatic Word-Following Theorem (all signed odd `d : ℤ`):**
If `2^|w| ∣ (3^{K(w)} · m + d · C(w))`, then `m` automatically follows the parity word `w` under
`shortStepZ d`, and `2^|w| · (shortStepZ d)^[|w|] m = 3^{K(w)} · m + d · C(w)`. -/
theorem shortStepZ_iterate_of_dvd {d : ℤ} (hd : d % 2 = 1) :
    ∀ (w : List Bool) (m : ℤ),
      (2 : ℤ) ^ w.length ∣ ((3 : ℤ) ^ wordK w * m + d * (wordC w : ℤ)) →
      (2 : ℤ) ^ w.length * (shortStepZ d)^[w.length] m =
        (3 : ℤ) ^ wordK w * m + d * (wordC w : ℤ)
  | [], m, _ => by simp [wordK, wordC]
  | false :: w, m, hdiv => by
    simp only [List.length_cons, wordK, wordC, Nat.cast_mul, Nat.cast_ofNat] at hdiv ⊢
    obtain ⟨q, hq⟩ := hdiv
    have h3odd : ((3 : ℤ) ^ wordK w) % 2 = 1 := by
      clear * -
      induction wordK w with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have hm_ev : m % 2 = 0 := by
      have h2 : (2 : ℤ) ∣ (3 : ℤ) ^ wordK w * m + d * (2 * (wordC w : ℤ)) :=
        ⟨(2 : ℤ) ^ w.length * q, by rw [hq, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      have hprod_eq : (3 : ℤ) ^ wordK w * m = 2 * (r - d * (wordC w : ℤ)) := by linarith
      have hprod : ((3 : ℤ) ^ wordK w * m) % 2 = 0 := by rw [hprod_eq]; exact Int.mul_emod_right 2 _
      rw [Int.mul_emod, h3odd] at hprod
      omega
    have hdiv' : (2 : ℤ) ^ w.length ∣ ((3 : ℤ) ^ wordK w * (m / 2) + d * (wordC w : ℤ)) := by
      refine ⟨q, ?_⟩
      have hm2 : 2 * (m / 2) = m := by omega
      have hq' : 2 * ((3 : ℤ) ^ wordK w * (m / 2) + d * (wordC w : ℤ)) =
          2 * ((2 : ℤ) ^ w.length * q) := by
        calc 2 * ((3 : ℤ) ^ wordK w * (m / 2) + d * (wordC w : ℤ))
            = (3 : ℤ) ^ wordK w * (2 * (m / 2)) + d * (2 * (wordC w : ℤ)) := by ring
          _ = (3 : ℤ) ^ wordK w * m + d * (2 * (wordC w : ℤ)) := by rw [hm2]
          _ = (2 : ℤ) ^ (w.length + 1) * q := hq
          _ = 2 * ((2 : ℤ) ^ w.length * q) := by rw [pow_succ]; ring
      linarith
    have ih := shortStepZ_iterate_of_dvd hd w (m / 2) hdiv'
    rw [Function.iterate_succ_apply, shortStepZ_even hm_ev, pow_succ]
    have hm2 : 2 * (m / 2) = m := by omega
    calc (2 : ℤ) ^ w.length * 2 * (shortStepZ d)^[w.length] (m / 2)
        = 2 * ((2 : ℤ) ^ w.length * (shortStepZ d)^[w.length] (m / 2)) := by ring
      _ = 2 * ((3 : ℤ) ^ wordK w * (m / 2) + d * (wordC w : ℤ)) := by rw [ih]
      _ = (3 : ℤ) ^ wordK w * (2 * (m / 2)) + d * (2 * (wordC w : ℤ)) := by ring
      _ = (3 : ℤ) ^ wordK w * m + d * (2 * (wordC w : ℤ)) := by rw [hm2]
  | true :: w, m, hdiv => by
    simp only [List.length_cons, wordK, wordC, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat] at hdiv ⊢
    obtain ⟨q, hq⟩ := hdiv
    have h3odd : ((3 : ℤ) ^ wordK w) % 2 = 1 := by
      clear * -
      induction wordK w with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have h3md_mod : (3 * m + d) % 2 = 0 := by
      have h2 : (2 : ℤ) ∣ ((3 : ℤ) ^ (wordK w + 1) * m + d * ((3 : ℤ) ^ wordK w + 2 * (wordC w : ℤ))) :=
        ⟨(2 : ℤ) ^ w.length * q, by rw [hq, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      have h1 : ((3 : ℤ) ^ wordK w * (3 * m + d)) % 2 = 0 := by
        have : (3 : ℤ) ^ wordK w * (3 * m + d) =
            (3 : ℤ) ^ (wordK w + 1) * m + d * ((3 : ℤ) ^ wordK w + 2 * (wordC w : ℤ)) -
              2 * (d * (wordC w : ℤ)) := by rw [pow_succ]; ring
        omega
      rw [Int.mul_emod, h3odd] at h1
      omega
    have hm_odd : m % 2 ≠ 0 := by omega
    have h3md_ev : 2 * ((3 * m + d) / 2) = 3 * m + d := by omega
    have hdiv' : (2 : ℤ) ^ w.length ∣
        ((3 : ℤ) ^ wordK w * ((3 * m + d) / 2) + d * (wordC w : ℤ)) := by
      refine ⟨q, ?_⟩
      have hq' : 2 * ((3 : ℤ) ^ wordK w * ((3 * m + d) / 2) + d * (wordC w : ℤ)) =
          2 * ((2 : ℤ) ^ w.length * q) := by
        calc 2 * ((3 : ℤ) ^ wordK w * ((3 * m + d) / 2) + d * (wordC w : ℤ))
            = (3 : ℤ) ^ wordK w * (2 * ((3 * m + d) / 2)) + 2 * (d * (wordC w : ℤ)) := by ring
          _ = (3 : ℤ) ^ wordK w * (3 * m + d) + 2 * (d * (wordC w : ℤ)) := by rw [h3md_ev]
          _ = (3 : ℤ) ^ (wordK w + 1) * m + d * ((3 : ℤ) ^ wordK w + 2 * (wordC w : ℤ)) := by
              rw [pow_succ]; ring
          _ = (2 : ℤ) ^ (w.length + 1) * q := hq
          _ = 2 * ((2 : ℤ) ^ w.length * q) := by rw [pow_succ]; ring
      linarith
    have ih := shortStepZ_iterate_of_dvd hd w ((3 * m + d) / 2) hdiv'
    rw [Function.iterate_succ_apply, shortStepZ_odd hm_odd, pow_succ]
    calc (2 : ℤ) ^ w.length * 2 * (shortStepZ d)^[w.length] ((3 * m + d) / 2)
        = 2 * ((2 : ℤ) ^ w.length * (shortStepZ d)^[w.length] ((3 * m + d) / 2)) := by ring
      _ = 2 * ((3 : ℤ) ^ wordK w * ((3 * m + d) / 2) + d * (wordC w : ℤ)) := by rw [ih]
      _ = (3 : ℤ) ^ wordK w * (2 * ((3 * m + d) / 2)) + 2 * (d * (wordC w : ℤ)) := by ring
      _ = (3 : ℤ) ^ wordK w * (3 * m + d) + 2 * (d * (wordC w : ℤ)) := by rw [h3md_ev]
      _ = (3 : ℤ) ^ (wordK w + 1) * m + d * ((3 : ℤ) ^ wordK w + 2 * (wordC w : ℤ)) := by
          rw [pow_succ]; ring

/-- **Master `3`-adic Backward-Exclusion Theorem (all signed odd `d : ℤ`):**
For any climbing parity word `w` (`2^|w| < 3^{K(w)}`) and any `n : ℤ` satisfying the single
`3`-adic congruence `3^{K(w)} ∣ (2^|w| · n - d · C(w))`, positivity `d · C(w) < 2^|w| · n`, and
strict descent `-d · C(w) < (3^{K(w)} - 2^|w|) · n`, the quotient
`m = (2^|w| · n - d · C(w)) / 3^{K(w)}` satisfies `0 < m < n` and `(shortStepZ d)^[|w|] m = n`. -/
theorem backward_word_exclusion {d : ℤ} (hd : d % 2 = 1) (w : List Bool) {n : ℤ}
    (hcong : (3 : ℤ) ^ wordK w ∣ ((2 : ℤ) ^ w.length * n - d * (wordC w : ℤ)))
    (hpos : d * (wordC w : ℤ) < (2 : ℤ) ^ w.length * n)
    (hdesc : -(d * (wordC w : ℤ)) < ((3 : ℤ) ^ wordK w - (2 : ℤ) ^ w.length) * n) :
    ∃ m : ℤ, 0 < m ∧ m < n ∧ (shortStepZ d)^[w.length] m = n := by
  obtain ⟨m, hm⟩ := hcong
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ wordK w := by positivity
  have hm_pos : 0 < m := by nlinarith
  have hm_lt : m < n := by nlinarith
  have hdiv2 : (2 : ℤ) ^ w.length ∣ ((3 : ℤ) ^ wordK w * m + d * (wordC w : ℤ)) :=
    ⟨n, by linarith⟩
  have hit := shortStepZ_iterate_of_dvd hd w m hdiv2
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ w.length := by positivity
  refine ⟨m, hm_pos, hm_lt, ?_⟩
  have heq : (2 : ℤ) ^ w.length * (shortStepZ d)^[w.length] m = (2 : ℤ) ^ w.length * n := by
    linarith
  exact mul_left_cancel₀ h2pos.ne' heq

/-- **For `3n + 1`, strict descent `m < n` is AUTOMATIC for every climbing word!**
Any `n` in the `3`-adic class `3^{K(w)} ∣ (2^|w| · n - C(w))` above the positivity threshold
`C(w) < 2^|w| · n` cannot be `IsMinBad Collatz.step n`. -/
theorem plus_backward_word_exclusion (w : List Bool)
    (hclimb : (2 : ℕ) ^ w.length < 3 ^ wordK w) {n : ℕ}
    (hcong : (3 : ℤ) ^ wordK w ∣ ((2 : ℤ) ^ w.length * (n : ℤ) - (wordC w : ℤ)))
    (hpos : (wordC w : ℤ) < (2 : ℤ) ^ w.length * (n : ℤ)) :
    ¬ IsMinBad Collatz.step n := by
  intro hmin
  have hdesc : -((1 : ℤ) * (wordC w : ℤ)) < ((3 : ℤ) ^ wordK w - (2 : ℤ) ^ w.length) * (n : ℤ) := by
    have h1 : (0 : ℤ) < (3 : ℤ) ^ wordK w - (2 : ℤ) ^ w.length := by
      have : ((2 : ℕ) ^ w.length : ℤ) < ((3 : ℕ) ^ wordK w : ℤ) := by exact_mod_cast hclimb
      push_cast at this; linarith
    have hn : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmin.1
    have hc : (0 : ℤ) ≤ (wordC w : ℤ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨mZ, hmpos, hmlt, hreach⟩ :=
    backward_word_exclusion (d := 1) (by omega) w (by simpa using hcong) (by simpa using hpos) hdesc
  lift mZ to ℕ using hmpos.le with m
  have hm_pos : 0 < m := by omega
  have hm_lt : m < n := by omega
  rw [shortStepZ_iterate_one_nat] at hreach
  have hshort : shortIter w.length m = n := by exact_mod_cast hreach
  obtain ⟨j, -, -, hj⟩ := shortIter_realized w.length m
  rw [hshort, iter_eq_iterate_step] at hj
  exact isMinBad_no_smaller_pred (p := 3) (by norm_num) (by decide) hmin hm_pos hm_lt j hj.symm

/-- **Sign-reversed boundary for `3n - 1`:** at a climbing word `w`, `m < n` holds above
`C(w) / (3^K - 2^L)`, whereas equality `(3^K - 2^L) · n = C(w)` produces a fixed point
`(shortStepZ (-1))^[|w|] n = n` (a cycle of `3n - 1` escaping backward exclusion!). -/
theorem minus_backward_word_boundary (w : List Bool) {n : ℕ}
    (hcong : (3 : ℤ) ^ wordK w ∣ ((2 : ℤ) ^ w.length * (n : ℤ) + (wordC w : ℤ))) :
    (((wordC w : ℤ) < ((3 : ℤ) ^ wordK w - (2 : ℤ) ^ w.length) * (n : ℤ)) →
      ¬ IsMinBad minusControl n) ∧
    (((wordC w : ℤ) = ((3 : ℤ) ^ wordK w - (2 : ℤ) ^ w.length) * (n : ℤ)) →
      (shortStepZ (-1))^[w.length] (n : ℤ) = (n : ℤ)) := by
  constructor
  · intro hgt hmin
    have hpos : (-1 : ℤ) * (wordC w : ℤ) < (2 : ℤ) ^ w.length * (n : ℤ) := by
      have hc : (0 : ℤ) ≤ (wordC w : ℤ) := Nat.cast_nonneg _
      have h2n : (0 : ℤ) < (2 : ℤ) ^ w.length * (n : ℤ) := by
        have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hmin.1
        positivity
      linarith
    obtain ⟨mZ, hmpos, hmlt, hreach⟩ :=
      backward_word_exclusion (d := -1) (by omega) w (by simpa [sub_eq_add_neg] using hcong)
        hpos (by linarith)
    lift mZ to ℕ using hmpos.le with m
    have hm_pos : 0 < m := by omega
    have hm_lt : m < n := by omega
    obtain ⟨j, hj⟩ := shortStepZ_neg_one_iterate_realized w.length hm_pos
    rw [hj] at hreach
    have hnat : minusControl^[j] m = n := by exact_mod_cast hreach
    exact isMinBad_no_smaller_pred (p := 2) (by norm_num) minus_cycles.1 hmin hm_pos hm_lt j hnat
  · intro heq
    have hdiv2 : (2 : ℤ) ^ w.length ∣ ((3 : ℤ) ^ wordK w * (n : ℤ) + (-1 : ℤ) * (wordC w : ℤ)) :=
      ⟨n, by linarith⟩
    have hit := shortStepZ_iterate_of_dvd (d := -1) (by omega) w (n : ℤ) hdiv2
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ w.length := by positivity
    have h2eq : (2 : ℤ) ^ w.length * (shortStepZ (-1))^[w.length] (n : ℤ) =
        (2 : ℤ) ^ w.length * (n : ℤ) := by linarith
    exact mul_left_cancel₀ h2pos.ne' h2eq

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split <;> omega

private theorem step_iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

/-- Under `3n + 1`, every minimal counterexample satisfies `n_* ≡ 3 (mod 4)` (whereas `3n - 1`'s
minimal counterexample `5` satisfies `5 ≡ 1 (mod 4)`!). -/
theorem min_bad_plus_mod_four {n : ℕ} (h : IsMinBad Collatz.step n) : n % 4 = 3 := by
  have hn1 : 1 < n := by
    by_contra hle
    have : n = 1 := by have := h.1; omega
    subst this
    exact h.2.1 0 rfl
  have hodd : n % 2 = 1 := by
    by_contra hev
    have hev0 : n % 2 = 0 := by omega
    have h1 : Collatz.step^[1] n = n / 2 := by simp [Collatz.step, hev0]
    have hdrop := isMinBad_no_drop h 1 (step_iterate_pos h.1 1)
    omega
  by_contra hne3
  have h14 : n % 4 = 1 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have h3 : Collatz.step^[3] (4 * k + 1) = 3 * k + 1 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Collatz.step]
    have a1 : (4 * k + 1) % 2 ≠ 0 := by omega
    have a2 : (3 * (4 * k + 1) + 1) % 2 = 0 := by omega
    have a3 : (3 * (4 * k + 1) + 1) / 2 = 6 * k + 2 := by omega
    have a4 : (6 * k + 2) % 2 = 0 := by omega
    have a5 : (6 * k + 2) / 2 = 3 * k + 1 := by omega
    simp [a1, a2, a3, a4, a5]
  have hdrop := isMinBad_no_drop h 3 (step_iterate_pos h.1 3)
  rw [h3] at hdrop
  omega

/-- Under `3n + 1`, `n_* % 3 ≠ 2` (1-step backward exclusion `w = [true]`, `m = (2n - 1)/3 < n`). -/
theorem min_bad_plus_mod_three {n : ℕ} (h : IsMinBad Collatz.step n) : n % 3 ≠ 2 := by
  intro h2
  have hn1 : 1 < n := by
    by_contra hle
    have : n = 1 := by have := h.1; omega
    subst this
    exact h.2.1 0 rfl
  refine plus_backward_word_exclusion [true] (by decide) ?_ ?_ h
  · change (3 : ℤ) ∣ (2 * (n : ℤ) - 1)
    exact Int.dvd_of_emod_eq_zero (by omega)
  · change (1 : ℤ) < 2 * (n : ℤ)
    omega

/-- Under `3n + 1`, `n_* % 9 ≠ 4` (2-odd-step backward exclusion `w = [true, true, false]`,
`m = (8n - 5)/9 < n`, e.g., `27 < 31` reaches `31` in 5 steps!). -/
theorem min_bad_plus_mod_nine {n : ℕ} (h : IsMinBad Collatz.step n) : n % 9 ≠ 4 := by
  intro h4
  refine plus_backward_word_exclusion [true, true, false] (by decide) ?_ ?_ h
  · change (9 : ℤ) ∣ (8 * (n : ℤ) - 5)
    exact Int.dvd_of_emod_eq_zero (by omega)
  · change (5 : ℤ) < 8 * (n : ℤ)
    have := h.1
    omega

/-- Combined mod-12 constraint for `3n + 1`: `n_* ≡ 3` or `7 (mod 12)` (eliminating `5` and `17`,
which are both `5 mod 12`!). -/
theorem min_bad_plus_mod_twelve {n : ℕ} (h : IsMinBad Collatz.step n) :
    n % 12 = 3 ∨ n % 12 = 7 := by
  have h4 := min_bad_plus_mod_four h
  have h3 := min_bad_plus_mod_three h
  omega

/-- Combined mod-16 forward constraint for `3n + 1`: `n_* % 16 ∈ {7, 11, 15}` (since `16k + 3`
drops to `9k + 2` in 4 short steps). -/
theorem min_bad_plus_mod_sixteen {n : ℕ} (h : IsMinBad Collatz.step n) :
    n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15 := by
  have h4 := min_bad_plus_mod_four h
  by_contra hne
  have h3 : n % 16 = 3 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 16 * k + 3 := ⟨n / 16, by omega⟩
  have hdrop6 : Collatz.step^[6] (16 * k + 3) = 9 * k + 2 := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Collatz.step]
    have a1 : (16 * k + 3) % 2 ≠ 0 := by omega
    have a2 : (3 * (16 * k + 3) + 1) % 2 = 0 := by omega
    have a3 : (3 * (16 * k + 3) + 1) / 2 = 24 * k + 5 := by omega
    have a4 : (24 * k + 5) % 2 ≠ 0 := by omega
    have a5 : (3 * (24 * k + 5) + 1) % 2 = 0 := by omega
    have a6 : (3 * (24 * k + 5) + 1) / 2 = 36 * k + 8 := by omega
    have a7 : (36 * k + 8) % 2 = 0 := by omega
    have a8 : (36 * k + 8) / 2 = 18 * k + 4 := by omega
    have a9 : (18 * k + 4) % 2 = 0 := by omega
    have a10 : (18 * k + 4) / 2 = 9 * k + 2 := by omega
    simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  have hdrop := isMinBad_no_drop h 6 (step_iterate_pos h.1 6)
  rw [hdrop6] at hdrop
  omega

/-- Combined mod-36 constraint for `3n + 1`: only 5 of 36 residue classes survive (`13.89%`),
eliminating `31 mod 36` via the mod-9 backward exclusion! -/
theorem min_bad_plus_mod_36 {n : ℕ} (h : IsMinBad Collatz.step n) :
    n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27 := by
  have h12 := min_bad_plus_mod_twelve h
  have h9 := min_bad_plus_mod_nine h
  omega

/-- Under `3n - 1`, every minimal counterexample satisfies `n_* ≡ 5` or `9 (mod 12)` — **completely
disjoint** from `3n + 1`'s `{3, 7} (mod 12)`! -/
theorem min_bad_minus_mod_twelve {n : ℕ} (h : IsMinBad minusControl n) :
    n % 12 = 5 ∨ n % 12 = 9 := by
  have hn1 : 1 < n := by
    by_contra hle
    have : n = 1 := by have := h.1; omega
    subst this
    exact h.2.1 0 rfl
  have hodd : n % 2 = 1 := by
    by_contra hev
    have hev0 : n % 2 = 0 := by omega
    have h1 : minusControl^[1] n = n / 2 := by simp [minusControl, hev0]
    have hdrop := isMinBad_no_drop h 1 (minusControl_iterate_pos h.1 1)
    omega
  have h4 : n % 4 = 1 := by
    by_contra hne1
    have h34 : n % 4 = 3 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have h3 : minusControl^[3] (4 * k + 3) = 3 * k + 2 := by
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, minusControl]
      have a1 : (4 * k + 3) % 2 ≠ 0 := by omega
      have a2 : (3 * (4 * k + 3) - 1) % 2 = 0 := by omega
      have a3 : (3 * (4 * k + 3) - 1) / 2 = 6 * k + 4 := by omega
      have a4 : (6 * k + 4) % 2 = 0 := by omega
      have a5 : (6 * k + 4) / 2 = 3 * k + 2 := by omega
      simp [a1, a2, a3, a4, a5]
    have hdrop := isMinBad_no_drop h 3 (minusControl_iterate_pos h.1 3)
    rw [h3] at hdrop
    omega
  have h3 : n % 3 ≠ 1 := by
    intro h13
    have hb := (minus_backward_word_boundary [true] (n := n) (by
      simp only [List.length_cons, List.length_nil, wordK, wordC]
      exact Int.dvd_of_emod_eq_zero (by omega))).1
    refine hb ?_ h
    simp only [List.length_cons, List.length_nil, wordK, wordC]
    omega
  omega

/-- **Exact cycle boundaries of `5` and `17` under `3n - 1`:**
- `w₅ = [true, true, false]` (`K = 2, L = 3, C = 5`) eliminates every `n ≡ 5 (mod 9)` with `n ≥ 6`
  from being `IsMinBad minusControl n`, while `n = 5` sits on the exact fixed-point boundary `m = 5`.
- `w₁₇ = 11110111000` (`K = 7, L = 11, C = 2363`) eliminates every `n ≡ 17 (mod 3^7)` with `n ≥ 18`,
  while `n = 17` sits on the exact fixed-point boundary `m = 17`. -/
theorem five_and_seventeen_exact_cycle_boundaries :
    (∀ n : ℕ, n % 9 = 5 → 6 ≤ n → ¬ IsMinBad minusControl n) ∧
    (shortStepZ (-1))^[3] 5 = 5 ∧
    (∀ n : ℕ, n % 2187 = 17 → 18 ≤ n → ¬ IsMinBad minusControl n) ∧
    (shortStepZ (-1))^[11] 17 = 17 := by
  let w5 : List Bool := [true, true, false]
  let w17 : List Bool := [true, true, true, true, false, true, true, true, false, false, false]
  refine ⟨fun n hmod hge => ?_, ?_, fun n hmod hge => ?_, ?_⟩
  · refine (minus_backward_word_boundary w5 (n := n) ?_).1 ?_
    · change (9 : ℤ) ∣ (8 * (n : ℤ) + 5)
      exact Int.dvd_of_emod_eq_zero (by omega)
    · change (5 : ℤ) < (9 - 8) * (n : ℤ)
      omega
  · exact (minus_backward_word_boundary w5 (n := 5) (by decide)).2 (by decide)
  · refine (minus_backward_word_boundary w17 (n := n) ?_).1 ?_
    · change (2187 : ℤ) ∣ (2048 * (n : ℤ) + 2363)
      exact Int.dvd_of_emod_eq_zero (by omega)
    · change (2363 : ℤ) < (2187 - 2048) * (n : ℤ)
      omega
  · exact (minus_backward_word_boundary w17 (n := 17) (by decide)).2 (by decide)

private theorem shortIter_add (a b n : ℕ) :
    shortIter (a + b) n = shortIter b (shortIter a n) := by
  induction a generalizing n with
  | zero => simp [shortIter]
  | succ a ih => simp [Nat.succ_add, shortIter, ih]

/-- **Infinite Mersenne-Predecessor Coalescence Family (every `t ≥ 0`):**
Whenever `a > 0` and `(3^t · a) % 4 = 3`, the strictly smaller integer `m = 2^t · a - 1` and
`n = 2m + 1 = 2^(t+1) · a - 1` coalesce at `(3^(t+1) · a - 1) / 4` in `t + 2` and `t + 3`
compressed steps respectively. For every `t ≥ 3`, `3^(t+1) > 2^(t+3)` so the `(t+3)`-step
forward stopping-time sieve misses these classes, AND they include multiples of `3`! -/
theorem mersenne_pred_coalesce (t a : ℕ) (ha : 0 < a) (hmod : (3 ^ t * a) % 4 = 3) :
    shortIter (t + 3) (2 ^ (t + 1) * a - 1) = (3 ^ (t + 1) * a - 1) / 4 ∧
    shortIter (t + 2) (2 ^ t * a - 1) = (3 ^ (t + 1) * a - 1) / 4 := by
  have h3a_pos : 0 < 3 ^ t * a := Nat.mul_pos (Nat.pow_pos (by decide)) ha
  have h3a_mod : (3 ^ (t + 1) * a) % 4 = 1 := by
    rw [pow_succ, mul_right_comm]
    omega
  constructor
  · rw [show t + 3 = (t + 1) + 2 by omega, shortIter_add,
      allOdd_formula (t + 1) (t + 1) a ha le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hev1 : (3 ^ (t + 1) * a - 1) % 2 = 0 := by omega
    have hev2 : ((3 ^ (t + 1) * a - 1) / 2) % 2 = 0 := by omega
    simp only [shortIter, shortStep, hev1, ↓reduceIte, hev2]
    omega
  · rw [shortIter_add, allOdd_formula t t a ha le_rfl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hev1 : (3 ^ t * a - 1) % 2 = 0 := by omega
    have hodd2 : ((3 ^ t * a - 1) / 2) % 2 ≠ 0 := by omega
    simp only [shortIter, shortStep, hev1, ↓reduceIte, hodd2]
    have hpow : 3 ^ (t + 1) * a = 3 * (3 ^ t * a) := by rw [pow_succ]; ring
    omega

/-- No element of the infinite Mersenne-predecessor coalescence family can be `IsMinBad Collatz.step`. -/
theorem min_bad_not_mersenne_pred (t a : ℕ) (ha : 0 < a) (hmod : (3 ^ t * a) % 4 = 3) :
    ¬ IsMinBad Collatz.step (2 ^ (t + 1) * a - 1) := by
  intro hmin
  obtain ⟨h1, h2⟩ := mersenne_pred_coalesce t a ha hmod
  obtain ⟨j1, -, -, hj1⟩ := shortIter_realized (t + 3) (2 ^ (t + 1) * a - 1)
  obtain ⟨j2, -, -, hj2⟩ := shortIter_realized (t + 2) (2 ^ t * a - 1)
  rw [iter_eq_iterate_step] at hj1 hj2
  have hcoal : Coalesce Collatz.step (2 ^ t * a - 1) (2 ^ (t + 1) * a - 1) :=
    ⟨j2, j1, by rw [← hj2, ← hj1, h1, h2]⟩
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hm_pos : 0 < 2 ^ t * a - 1 := by
    have ha3 : 2 ≤ 2 ^ t * a := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp at hmod; omega
      · have : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
        nlinarith
    omega
  have hm_lt : 2 ^ t * a - 1 < 2 ^ (t + 1) * a - 1 := by
    have : 2 ^ (t + 1) * a = 2 * (2 ^ t * a) := by rw [pow_succ]; ring
    omega
  exact isMinBad_no_smaller_coalesce (p := 3) (by norm_num) (by decide) hmin hm_pos hm_lt hcoal

/-- **First non-dropping pure `2`-adic coalescence exclusion (`t = 3`, `15 mod 64`):**
`3^4 = 81 > 64 = 2^6`, so the 6-step forward sieve misses `15 mod 64`, and `15, 207, 399` are
multiples of `3` missed by the entire `3`-adic backward sieve — yet `n_* % 64 ≠ 15`! -/
theorem min_bad_plus_mod_64_ne_15 {n : ℕ} (h : IsMinBad Collatz.step n) : n % 64 ≠ 15 := by
  intro h15
  obtain ⟨s, rfl⟩ : ∃ s, n = 64 * s + 15 := ⟨n / 64, by omega⟩
  have heq : 64 * s + 15 = 2 ^ (3 + 1) * (4 * s + 1) - 1 := by omega
  rw [heq] at h
  exact min_bad_not_mersenne_pred 3 (4 * s + 1) (by omega) (by omega) h

/-! ## Section 5: Honest boundary audit against Wave 13D's five countermodels -/

/-- **Hard `1/3` leaf floor of the `3`-adic backward sieve:** for every odd `d` coprime to `3`
and every climbing word `w` (`K(w) ≥ 1`), NO multiple of `3` lies in `w`'s `3`-adic exclusion
class. -/
theorem three_dvd_escapes_all_backward_words {d : ℤ} (hd3 : ¬ (3 : ℤ) ∣ d)
    (w : List Bool) (hk : 0 < wordK w) {n : ℤ} (hn3 : (3 : ℤ) ∣ n) :
    ¬ (3 : ℤ) ^ wordK w ∣ ((2 : ℤ) ^ w.length * n - d * (wordC w : ℤ)) := by
  intro hdiv
  have h3dvd : (3 : ℤ) ∣ ((2 : ℤ) ^ w.length * n - d * (wordC w : ℤ)) :=
    dvd_trans (dvd_pow_self (3 : ℤ) hk.ne') hdiv
  have h3n : (3 : ℤ) ∣ (2 : ℤ) ^ w.length * n := dvd_mul_of_dvd_right hn3 _
  have h3dC : (3 : ℤ) ∣ d * (wordC w : ℤ) := by
    have : d * (wordC w : ℤ) = (2 : ℤ) ^ w.length * n - ((2 : ℤ) ^ w.length * n - d * (wordC w : ℤ)) := by
      ring
    rw [this]
    exact dvd_sub h3n h3dvd
  rcases Int.prime_three.dvd_or_dvd h3dC with h | h
  · exact hd3 h
  · exact wordC_not_three_dvd w hk (Int.ofNat_dvd.mp h)

private theorem zmod_isUnit_of_coprime_natAbs {d : ℤ} {M : ℕ} (hco : Nat.Coprime d.natAbs M) :
    IsUnit (d : ZMod M) := by
  have huNat : IsUnit ((d.natAbs : ℕ) : ZMod M) := (ZMod.isUnit_iff_coprime d.natAbs M).mpr hco
  rcases Int.natAbs_eq d with h | h
  · rw [h]
    simpa using huNat
  · rw [h]
    simpa using huNat.neg

/-- **Sign- and `d`-blindness of asymptotic `3`-adic backward-sieve counts:** multiplication by
`d` is a bijection on `ZMod (3^K)` carrying `3n + 1`'s backward-excluded classes onto `3n + d`'s
whenever `3 ∤ d`. -/
theorem backward_sieve_class_bijection {d : ℤ} (hd3 : ¬ (3 : ℤ) ∣ d) (K : ℕ) :
    Function.Bijective (fun r : ZMod (3 ^ K) => (d : ZMod (3 ^ K)) * r) ∧
    ∀ (w : List Bool), wordK w = K → ∀ r : ZMod (3 ^ K),
      ((2 : ZMod (3 ^ K)) ^ w.length * r = (wordC w : ZMod (3 ^ K)) ↔
       (2 : ZMod (3 ^ K)) ^ w.length * ((d : ZMod (3 ^ K)) * r) =
         (d : ZMod (3 ^ K)) * (wordC w : ZMod (3 ^ K))) := by
  have hu : IsUnit (d : ZMod (3 ^ K)) := by
    apply zmod_isUnit_of_coprime_natAbs
    have hnd : ¬ 3 ∣ d.natAbs := fun h => hd3 (Int.ofNat_dvd_left.mpr h)
    have hco3 : Nat.Coprime d.natAbs 3 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd)
    exact hco3.pow_right K
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨?_, fun w _ r => ?_⟩
  · rw [← hu_eq]
    exact Units.mulLeft_bijective u
  · constructor
    · intro h
      calc (2 : ZMod (3 ^ K)) ^ w.length * ((d : ZMod (3 ^ K)) * r)
          = (d : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ w.length * r) := by ring
        _ = (d : ZMod (3 ^ K)) * (wordC w : ZMod (3 ^ K)) := by rw [h]
    · intro h
      have h' : (u : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ w.length * r) =
          (u : ZMod (3 ^ K)) * (wordC w : ZMod (3 ^ K)) := by
        rw [hu_eq]
        calc (d : ZMod (3 ^ K)) * ((2 : ZMod (3 ^ K)) ^ w.length * r)
            = (2 : ZMod (3 ^ K)) ^ w.length * ((d : ZMod (3 ^ K)) * r) := by ring
          _ = (d : ZMod (3 ^ K)) * (wordC w : ZMod (3 ^ K)) := h
      exact Units.mul_right_inj u |>.mp h'

/-- **Sign- and `d`-blindness of asymptotic `2`-adic forward-sieve counts:** multiplication by
any odd `d` is a bijection on `ZMod (2^L)` carrying `3n + 1`'s `w`-following residue class onto
`3n + d`'s `w`-following residue class. -/
theorem forward_word_mod_bijection {d : ℤ} (hd : d % 2 = 1) (L : ℕ) :
    Function.Bijective (fun r : ZMod (2 ^ L) => (d : ZMod (2 ^ L)) * r) ∧
    ∀ (w : List Bool), w.length = L → ∀ r : ZMod (2 ^ L),
      ((3 : ZMod (2 ^ L)) ^ wordK w * r + (wordC w : ZMod (2 ^ L)) = 0 ↔
       (3 : ZMod (2 ^ L)) ^ wordK w * ((d : ZMod (2 ^ L)) * r) +
         (d : ZMod (2 ^ L)) * (wordC w : ZMod (2 ^ L)) = 0) := by
  have hu : IsUnit (d : ZMod (2 ^ L)) := by
    apply zmod_isUnit_of_coprime_natAbs
    have hnd : ¬ 2 ∣ d.natAbs := by omega
    have hco2 : Nat.Coprime d.natAbs 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd)
    exact hco2.pow_right L
  obtain ⟨u, hu_eq⟩ := hu
  refine ⟨?_, fun w _ r => ?_⟩
  · rw [← hu_eq]
    exact Units.mulLeft_bijective u
  · constructor
    · intro h
      calc (3 : ZMod (2 ^ L)) ^ wordK w * ((d : ZMod (2 ^ L)) * r) +
            (d : ZMod (2 ^ L)) * (wordC w : ZMod (2 ^ L))
          = (d : ZMod (2 ^ L)) * ((3 : ZMod (2 ^ L)) ^ wordK w * r + (wordC w : ZMod (2 ^ L))) := by
              ring
        _ = 0 := by rw [h, mul_zero]
    · intro h
      have h' : (u : ZMod (2 ^ L)) * ((3 : ZMod (2 ^ L)) ^ wordK w * r + (wordC w : ZMod (2 ^ L))) =
          (u : ZMod (2 ^ L)) * 0 := by
        rw [hu_eq, mul_zero]
        calc (d : ZMod (2 ^ L)) * ((3 : ZMod (2 ^ L)) ^ wordK w * r + (wordC w : ZMod (2 ^ L)))
            = (3 : ZMod (2 ^ L)) ^ wordK w * ((d : ZMod (2 ^ L)) * r) +
                (d : ZMod (2 ^ L)) * (wordC w : ZMod (2 ^ L)) := by ring
          _ = 0 := h
      exact Units.mul_right_inj u |>.mp h'

/-- **Finite-Sieve Barrier Theorem:** for EVERY horizon `r ≥ 1`, `n = 7 · 2^(2r) - 1` is:
1. divisible by `3` (so it escapes the ENTIRE `3`-adic backward-exclusion sieve at EVERY depth),
2. strictly climbing for `2r` consecutive compressed steps (so it escapes the `2r`-step forward
   stopping-time sieve), AND
3. outside the `t = 2r - 1` Mersenne-predecessor coalescence class (`(3^(2r-1) · 7) % 4 = 1 ≠ 3`).
Hence NO finite-modulus forward + backward sieve can prove `Collatz.Conjecture` alone. -/
theorem finite_sieve_survivor_family (r : ℕ) (hr : 1 ≤ r) :
    let n := 7 * 2 ^ (2 * r) - 1
    3 ∣ n ∧
    (∀ k ≤ 2 * r, shortIter k n = 7 * 3 ^ k * 2 ^ (2 * r - k) - 1) ∧
    (∀ k < 2 * r, shortIter k n < shortIter (k + 1) n) ∧
    (3 ^ (2 * r - 1) * 7) % 4 = 1 := by
  intro n
  have h4r : 2 ^ (2 * r) % 3 = 1 := by
    have : 2 ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
    rw [this]
    clear * -
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ]; omega
  have h2pos : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · have h := allOdd_formula (2 * r) k 7 (by norm_num) hk
    rw [show 2 ^ (2 * r) * 7 - 1 = n by simp [n, mul_comm]] at h
    rw [h]
    ring_nf
  · have h := allOdd_strict (2 * r) k 7 (by norm_num) hk
    rwa [show 2 ^ (2 * r) * 7 - 1 = n by simp [n, mul_comm]] at h
  · have hodd : (2 * r - 1) % 2 = 1 := by omega
    have h3m : ∀ j : ℕ, (j % 2 = 0 → 3 ^ j % 4 = 1) ∧ (j % 2 = 1 → 3 ^ j % 4 = 3) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        constructor <;> intro hpar
        · have := ih.2 (by omega); rw [pow_succ]; omega
        · have := ih.1 (by omega); rw [pow_succ]; omega
    have h3 := (h3m (2 * r - 1)).2 hodd
    omega

private def stepDRun (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => stepDRun d k (stepD d n)

private theorem stepDRun_eq (d k n : ℕ) : stepDRun d k n = (stepD d)^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [stepDRun, Function.iterate_succ_apply, ih]

set_option maxRecDepth 4096 in
/-- **Countermodel 3 audit (`3n + 439`):** `d = 439` fails `pos_odd_no_positivity_block_iff`
(4 positivity-blocked slots at `a = 1`, `k ∈ {2, 4, 6, 8}`), flips the mod-4 class (`439 ≡ 3 mod 4`,
so its minimal valley `4513 ≡ 1 mod 4`), and `4513` lies on a 326-step cycle of `3n + 439`. -/
theorem plus439_positivity_blocks_and_cycle :
    HasPositivityBlock 439 ∧
    4513 % 4 = 1 ∧
    (stepD 439)^[326] 4513 = 4513 := by
  refine ⟨⟨1, by omega, by omega, by omega, 2, by omega, by norm_num, by norm_num⟩,
    by norm_num, ?_⟩
  rw [← stepDRun_eq]
  rfl

/-- **Countermodel 4 audit (rational two-circuit family `D = 2^S - 3^K > 1`):** every odd `D > 1`
coprime to `3` has a positivity-blocked backward branch at `a = 1`. -/
theorem rational_family_positivity_block {D : ℤ} (hD1 : 1 < D) (hodd : D % 2 = 1)
    (hD3 : ¬ (3 : ℤ) ∣ D) : HasPositivityBlock D := by
  by_contra hno
  exact hD1.ne' ((pos_odd_no_positivity_block_iff (by omega) hodd hD3).mp hno)

/-- **Wave 14B master boundary summary:**
1. Exact algebraic separation of `d = 1` from `3n - 1`, `3n + 5`, `3n + 13`, `3n + 439`, and
   every rational denominator `D > 1` via positivity-block uniqueness and the root spectral gap.
2. Exact tree-completeness equivalence (`Collatz.Conjecture ↔` adjacent coalescence) that genuinely
   fails on `3n - 1` and `3n + 5`, together with the sharp `n_*` constraints (`{3, 7} mod 12`,
   `≠ 4 mod 9`, `≠ 15 mod 64`) that separate `3n + 1` from `3n - 1`'s `{5, 9} mod 12`.
3. Honest boundary: asymptotic `2`-adic forward and `3`-adic backward sieve counts are sign- and
   `d`-blind, `3 ∣ n` escapes ALL `3`-adic backward sieves, and `n = 7 · 2^(2r) - 1` escapes every
   finite-horizon forward + backward sieve. -/
theorem wave14b_boundary_summary :
    (∀ d : ℤ, 0 < d → d % 2 = 1 → ¬ (3 : ℤ) ∣ d → (¬ HasPositivityBlock d ↔ d = 1)) ∧
    (∀ k₀ : ℕ, 1 ≤ k₀ →
      ((¬ HasPositivityBlock ((2 : ℤ) ^ k₀ - 3) ∧ ¬ (3 : ℤ) ∣ ((2 : ℤ) ^ k₀ + 1)) ↔ k₀ = 2)) ∧
    (Collatz.Conjecture ↔ ∀ m : ℕ, 0 < m → Coalesce Collatz.step m (m + 1)) ∧
    (¬ Coalesce minusControl 4 5 ∧ ¬ Coalesce (stepD 5) 2 3) ∧
    (∀ n : ℕ, IsMinBad Collatz.step n →
      (n % 12 = 3 ∨ n % 12 = 7) ∧ n % 9 ≠ 4 ∧ n % 64 ≠ 15) ∧
    (IsMinBad minusControl 5 ∧ IsMinBad (stepD 5) 3 ∧ IsMinBad (stepD 13) 13) ∧
    (∀ r : ℕ, 1 ≤ r →
      3 ∣ (7 * 2 ^ (2 * r) - 1) ∧
      ∀ k < 2 * r, shortIter k (7 * 2 ^ (2 * r) - 1) < shortIter (k + 1) (7 * 2 ^ (2 * r) - 1)) := by
  refine ⟨fun _ h1 h2 h3 => pos_odd_no_positivity_block_iff h1 h2 h3,
    fun _ hk => plus_one_unique_root_family hk,
    conjecture_iff_adjacent_coalesce,
    ⟨minus_adjacent_coalesce_fails.1, plus5_adjacent_coalesce_fails.1⟩,
    fun _ h => ⟨min_bad_plus_mod_twelve h, min_bad_plus_mod_nine h, min_bad_plus_mod_64_ne_15 h⟩,
    ⟨isMinBad_minus_five, isMinBad_plus5_three, isMinBad_plus13_thirteen⟩,
    fun r hr => ⟨(finite_sieve_survivor_family r hr).1, (finite_sieve_survivor_family r hr).2.2.1⟩⟩

end Collatz.Wave14.SignSensitiveBackwardTree

/-! ## Axiom audit (all public theorems) -/

#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_even
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_odd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_even
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_odd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_neg_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_pos_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_iterate_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_iterate_neg_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.stepZ_iterate_pos_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_iterate_one_nat
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_neg_one_eq_iter
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_neg_one_iterate_realized
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.pos_preserving_iff
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.neg_one_unique_neg_pos_preserving
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isOddPred_iff
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isOddPred_unique
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isOddPred_reaches
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.no_odd_pred_of_three_dvd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.no_smaller_reaches_three_dvd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.one_of_three_branches_dead
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.plus_one_no_positivity_block
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.minus_one_no_positivity_block
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.pos_odd_no_positivity_block_iff
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.root_family_self_loop
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.root_family_blocked_below
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.root_family_next_two_children
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.root_family_spectral_gap
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.root_first_live_comparison
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.plus_one_unique_root_family
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.Coalesce.refl
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.Coalesce.symm
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.Coalesce.trans
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.reaches_one_iff_coalesce_one
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.universalOne_iff_adjacent_coalesce
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.conjecture_iff_universalOne
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.conjecture_iff_adjacent_coalesce
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.conjecture_iff_odd_adjacent_coalesce
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.minus_adjacent_coalesce_fails
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.plus5_adjacent_coalesce_fails
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.four_mul_coalesce_sign
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.not_universalOne_iff_exists_isMinBad
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.not_conjecture_iff_exists_isMinBad
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_no_drop
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_no_smaller_pred
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_no_smaller_coalesce
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_minus_five
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_plus5_three
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.isMinBad_plus13_thirteen
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.wordC_not_three_dvd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.shortStepZ_iterate_of_dvd
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.backward_word_exclusion
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.plus_backward_word_exclusion
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.minus_backward_word_boundary
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_four
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_three
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_nine
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_twelve
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_sixteen
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_36
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_minus_mod_twelve
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.five_and_seventeen_exact_cycle_boundaries
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.mersenne_pred_coalesce
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_not_mersenne_pred
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.min_bad_plus_mod_64_ne_15
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.three_dvd_escapes_all_backward_words
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.backward_sieve_class_bijection
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.forward_word_mod_bijection
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.finite_sieve_survivor_family
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.plus439_positivity_blocks_and_cycle
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.rational_family_positivity_block
#print axioms Collatz.Wave14.SignSensitiveBackwardTree.wave14b_boundary_summary
