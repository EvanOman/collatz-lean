import Collatz.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave 23D — Exact Binary-Extension Popcount Stopping-Time Trees, Unconditional Hamming-Weight Cycle/Divergence Floors & `3n ± 1` / `5n + 1` Separation

This module establishes an unconditional, all-`ℕ` (zero `RawFloor`) structural axis directly on
frozen `Collatz.iter` via **exact binary Hamming-weight (`popcount`) stopping-time reduction trees**:

1. **Binary Hamming Weight (`popcount`) & Bit-Length (`bitLen`) API.**
   Exact identities for `popcount` and `bitLen` under multiplication by `2`, addition of `2^a`,
   low-bit and top-bit decompositions, and Mersenne numbers `popcount (2^m - 1) = m`.

2. **Exact Binary-Extension Stopping-Time Lifting Engine (`stopping_time_lift_add_pow2`,
   `popcount_tree_reduction`).**
   Using Terras shortcut steps (`terrasStep`, `terrasIter`, `terrasOddCount`), we prove the exact
   modular affine identity on frozen `Collatz.iter`:
   `Collatz.iter (S + K) (q * 2^S + r) = 3^K * q + Collatz.iter (S + K) r`
   for all `S q r : ℕ` (`K = terrasOddCount S r`). Consequently, whenever `3^K < 2^S` and
   `Collatz.iter (S + K) r ≤ r` (including `r = 1` at `(S, K) = (2, 1)`!), every extension
   `2^a + r` with `a ≥ S` drops strictly in `S + K` steps (`stopping_time_lift_add_pow2`),
   reducing the remaining weight-`w` exceptions to the finite child set
   `E_w = {2^a + r | r ∈ E_{w-1}, bitLen r ≤ a < S(r)}` (`popcount_tree_reduction`).

3. **Kernel-Certified All-`ℕ` Stopping-Time Bounds (`w ≤ 6`) & Exact Sharpness.**
   Using a compact reflected `StopTree` checker (`checkTree_sound`) with zero shards and zero
   `native_decide`, we certify all 1,898 nodes of `E_1 ∪ ... ∪ E_6` and prove the unconditional
   all-`ℕ` bounds:
   * `popcount n ≤ 1` (`n > 1`) ⇒ `∃ t ≤ 1, Collatz.iter t n < n` (sharp at `n = 2`)
   * `popcount n ≤ 2` (`n > 1`) ⇒ `∃ t ≤ 6, Collatz.iter t n < n` (sharp at `n = 3`)
   * `popcount n ≤ 3` (`n > 1`) ⇒ `∃ t ≤ 11, Collatz.iter t n < n` (sharp at `n = 7`)
   * `popcount n ≤ 4` (`n > 1`) ⇒ `∃ t ≤ 96, Collatz.iter t n < n` (sharp at `n = 27`)
   * `popcount n ≤ 5` (`n > 1`) ⇒ `∃ t ≤ 223, Collatz.iter t n < n` (sharp at `n = 2^39 + 27`)
   * `popcount n ≤ 6` (`n > 1`) ⇒ `∃ t ≤ 349, Collatz.iter t n < n` (sharp at `n = 2^49 + 2^45 + 27`)

4. **Unconditional Cycle & Divergent-Orbit Minimum-Element Hamming-Weight Floors.**
   Directly on frozen `Collatz.iter` (zero `RawFloor`, all `n : ℕ`):
   * `collatz_nontrivial_cycle_min_popcount_ge`: the minimum element `x_min` of any nontrivial
     periodic orbit satisfies `7 ≤ popcount x_min`.
   * `collatz_divergent_min_popcount_ge`: the minimum element `x_min` of any orbit that never drops
     below its start (in particular, the minimum element of any unbounded/divergent orbit)
     satisfies `7 ≤ popcount x_min`.

5. **Closed-Form Infinite Parametric Families & Mersenne (`2^m - 1`) Co-Popcount Contrast.**
   Exact closed-form dropping identities for `2^a + 1`, `2^a + 3`, `2^a + 7`, `2^a + 11`, and
   `2^a + 27`, contrasted with `2^m - 1` (`popcount = m`, zero `0`-bits), whose stopping time is
   strictly greater than `2 * m` for all `m ≥ 1` (`mersenne_popcount_and_stopping_lower_bound`).

6. **Sharp Control-Map Separation (`3n + 1` vs `3n - 1` and `5n + 1`) at `popcount = 2`.**
   On frozen `Collatz.iter`, every `n > 1` with `popcount n ≤ 6` (in particular `popcount n = 2`)
   has a finite stopping time; on `3n - 1`, `5` and `17` (`popcount = 2`) never drop below
   themselves; on `5n + 1`, `17` (`popcount = 2`) and `13` (`popcount = 3`) never drop below
   themselves (`popcount_two_separates_3n1_from_3n_minus_1_and_5n_plus_1`).

7. **Honest Epistemic Walls (`wave23d_honest_walls`).**
   * `finite_stopping_time_all_iff_collatz`: `Collatz.Conjecture` is equivalent to finite stopping
     time across all Hamming weights `w : ℕ`.
   * `popcount_can_increase_on_drop` & `popcount_can_increase_above_six_on_drop`: a single
     stopping-time drop can strictly increase `popcount` (`2^a + 1`: `2 → 3`; `2^a + 27`: `5 → 38`),
     so bounded-popcount stopping time does not by itself keep orbits inside `popcount ≤ 6`.

Nothing in this module proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave23.HammingWeightStoppingAndBranching

open Collatz

/-! ## Section 1: Binary Hamming Weight (`popcount`) and Bit-Length (`bitLen`) -/

/-- Binary Hamming weight: number of `1`-bits in the base-2 representation of `n`. -/
def popcount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

/-- Binary bit-length: smallest `L` such that `n < 2 ^ L` (with `bitLen 0 = 0`). -/
def bitLen (n : ℕ) : ℕ :=
  if n = 0 then 0 else 1 + bitLen (n / 2)
termination_by n

theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]
  simp

theorem popcount_one : popcount 1 = 1 := by
  rw [popcount]
  simp [popcount_zero]

theorem popcount_eq_zero_iff {n : ℕ} : popcount n = 0 ↔ n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro h
      by_cases hn : n = 0
      · exact hn
      · rw [popcount] at h
        simp only [hn, ↓reduceIte] at h
        have hmod : n % 2 = 0 := by omega
        have hdiv : popcount (n / 2) = 0 := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hzero : n / 2 = 0 := (ih (n / 2) hlt).mp hdiv
        omega
    · rintro rfl
      exact popcount_zero

theorem popcount_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < popcount n := by
  by_contra h
  have h0 : popcount n = 0 := by omega
  have : n = 0 := popcount_eq_zero_iff.mp h0
  omega

theorem popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  by_cases hn : n = 0
  · subst hn; simp [popcount_zero]
  · rw [popcount]
    have h2n : 2 * n ≠ 0 := by omega
    simp only [h2n, ↓reduceIte]
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    rw [hmod, hdiv, Nat.zero_add]

theorem popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = popcount n + 1 := by
  rw [popcount]
  have hne : 2 * n + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  omega

theorem popcount_mul_pow2 (n k : ℕ) : popcount (n * 2 ^ k) = popcount n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : n * 2 ^ (k + 1) = 2 * (n * 2 ^ k) := by ring
    rw [hEq, popcount_two_mul, ih]

theorem popcount_pow2 (a : ℕ) : popcount (2 ^ a) = 1 := by
  have h := popcount_mul_pow2 1 a
  simpa [popcount_one] using h

theorem popcount_add_mul_pow2_of_lt {a q r : ℕ} (hr : r < 2 ^ a) :
    popcount (q * 2 ^ a + r) = popcount q + popcount r := by
  induction a generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [popcount_zero]
  | succ a ih =>
    have hr2 : r / 2 < 2 ^ a := by
      have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      omega
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hEq : q * 2 ^ (a + 1) + r = 2 * (q * 2 ^ a + r / 2) := by
        have hp : q * 2 ^ (a + 1) = 2 * (q * 2 ^ a) := by ring
        omega
      have hrEq : r = 2 * (r / 2) := by omega
      rw [hEq, popcount_two_mul, ih hr2]
      conv_rhs => rw [hrEq, popcount_two_mul]
    · have hEq : q * 2 ^ (a + 1) + r = 2 * (q * 2 ^ a + r / 2) + 1 := by
        have hp : q * 2 ^ (a + 1) = 2 * (q * 2 ^ a) := by ring
        omega
      have hrEq : r = 2 * (r / 2) + 1 := by omega
      rw [hEq, popcount_two_mul_add_one, ih hr2]
      conv_rhs => rw [hrEq, popcount_two_mul_add_one]
      omega

theorem popcount_add_pow2_of_lt {a r : ℕ} (hr : r < 2 ^ a) :
    popcount (2 ^ a + r) = 1 + popcount r := by
  have h := popcount_add_mul_pow2_of_lt (q := 1) hr
  simpa [popcount_one] using h

theorem popcount_pow2_sub_one (m : ℕ) : popcount (2 ^ m - 1) = m := by
  induction m with
  | zero => simp [popcount_zero]
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hEq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [hEq, popcount_two_mul_add_one, ih]

/-- Structural-fuel evaluator for `popcount` that reduces directly under `decide`. -/
def popcountFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + popcountFuel f (n / 2)

theorem popcountFuel_eq : ∀ f n, n < 2 ^ f → popcountFuel f n = popcount n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [popcountFuel, popcount_zero]
  | succ f ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp [popcountFuel, popcount_zero]
    · rw [popcountFuel, popcount]
      simp only [hn0, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ f := by
        have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (n / 2) hdiv]

theorem bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen]
  simp

theorem bitLen_one : bitLen 1 = 1 := by
  rw [bitLen]
  simp [bitLen_zero]

theorem bitLen_two_mul_add_bit (q b : ℕ) (hb : b < 2) (hq : 0 < q) :
    bitLen (2 * q + b) = 1 + bitLen q := by
  rw [bitLen]
  have hne : 2 * q + b ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hdiv : (2 * q + b) / 2 = q := by omega
  rw [hdiv]

theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [bitLen_zero]
    · rw [bitLen]
      simp only [hn, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hsub := ih (n / 2) hlt
      have hp : 2 ^ (1 + bitLen (n / 2)) = 2 * 2 ^ bitLen (n / 2) := by ring
      omega

theorem two_pow_bitLen_sub_one_le {n : ℕ} (hn : 0 < n) : 2 ^ (bitLen n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [bitLen_one]
    · have hne : n ≠ 0 := by omega
      have hdiv_pos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hsub := ih (n / 2) hlt hdiv_pos
      have hbl_pos : 1 ≤ bitLen (n / 2) := by
        rw [bitLen]
        have hnd : n / 2 ≠ 0 := by omega
        simp only [hnd, ↓reduceIte]
        omega
      rw [bitLen]
      simp only [hne, ↓reduceIte]
      have hsub_eq : 1 + bitLen (n / 2) - 1 = (bitLen (n / 2) - 1) + 1 := by omega
      rw [hsub_eq, Nat.pow_succ]
      omega

theorem bitLen_le_of_lt_two_pow {n a : ℕ} (h : n < 2 ^ a) : bitLen n ≤ a := by
  induction a generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using h
    subst hn0; simp [bitLen_zero]
  | succ a ih =>
    by_cases hn : n = 0
    · subst hn; simp [bitLen_zero]
    · rw [bitLen]
      simp only [hn, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ a := by
        have hp : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
        omega
      have := ih hdiv
      omega

theorem bitLen_add_pow2_of_lt {a r : ℕ} (hr : r < 2 ^ a) : bitLen (2 ^ a + r) = a + 1 := by
  have hle : bitLen (2 ^ a + r) ≤ a + 1 := by
    apply bitLen_le_of_lt_two_pow
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    omega
  have hlt : 2 ^ a ≤ 2 ^ a + r := by omega
  have hpos : 0 < 2 ^ a + r := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    omega
  have hge : a + 1 ≤ bitLen (2 ^ a + r) := by
    by_contra hlt'
    have hle' : bitLen (2 ^ a + r) ≤ a := by omega
    have hpow : 2 ^ bitLen (2 ^ a + r) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle'
    have hstrict := lt_two_pow_bitLen (2 ^ a + r)
    omega
  omega

theorem odd_popcount_one_eq_one {n : ℕ} (hodd : n % 2 = 1) (hp : popcount n = 1) : n = 1 := by
  have hEq : n = 2 * (n / 2) + 1 := by omega
  rw [hEq, popcount_two_mul_add_one] at hp
  have h0 : popcount (n / 2) = 0 := by omega
  have hd : n / 2 = 0 := popcount_eq_zero_iff.mp h0
  omega

/-- Every positive integer `q` splits uniquely at its lowest `1`-bit as `(2 * q' + 1) * 2 ^ k`. -/
theorem exists_low_bit_decomp {q : ℕ} (hq : 0 < q) :
    ∃ k q', q = (2 * q' + 1) * 2 ^ k ∧ popcount q = popcount q' + 1 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases Nat.mod_two_eq_zero_or_one q with hmod | hmod
    · have hdiv_pos : 0 < q / 2 := by omega
      have hdiv_lt : q / 2 < q := Nat.div_lt_self hq (by decide)
      obtain ⟨k, q', hEq, hpop⟩ := ih (q / 2) hdiv_lt hdiv_pos
      refine ⟨k + 1, q', ?_, ?_⟩
      · have hqEq : q = 2 * (q / 2) := by omega
        calc
          q = 2 * ((2 * q' + 1) * 2 ^ k) := by rw [hqEq, hEq]
          _ = (2 * q' + 1) * 2 ^ (k + 1) := by ring
      · have hqEq : q = 2 * (q / 2) := by omega
        rw [hqEq, popcount_two_mul, hpop]
    · refine ⟨0, q / 2, ?_, ?_⟩
      · omega
      · have hqEq : q = 2 * (q / 2) + 1 := by omega
        conv_lhs => rw [hqEq]
        exact popcount_two_mul_add_one (q / 2)

/-- Every positive integer `n` decomposes uniquely at its top `1`-bit as `2 ^ a + r` with `r < 2 ^ a`. -/
theorem exists_top_bit_decomp {n : ℕ} (hn : 0 < n) :
    ∃ a r, n = 2 ^ a + r ∧ r < 2 ^ a ∧ bitLen r ≤ a ∧ popcount n = 1 + popcount r := by
  let a := bitLen n - 1
  have hbl_pos : 1 ≤ bitLen n := by
    rw [bitLen]
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  have hle : 2 ^ a ≤ n := two_pow_bitLen_sub_one_le hn
  have hlt_full : n < 2 ^ (a + 1) := by
    have : a + 1 = bitLen n := by omega
    rw [this]
    exact lt_two_pow_bitLen n
  let r := n - 2 ^ a
  have hr : r < 2 ^ a := by
    have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by ring
    omega
  refine ⟨a, r, by omega, hr, bitLen_le_of_lt_two_pow hr, ?_⟩
  have hEq : n = 2 ^ a + r := by omega
  rw [hEq, popcount_add_pow2_of_lt hr]

/-! ## Section 2: Terras Shortcut Dynamics & Exact Binary-Extension Lifting Engine -/

/-- `n` has a finite stopping time under frozen `Collatz.iter`. -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ t : ℕ, Collatz.iter t n < n

/-- One Terras shortcut step: `n / 2` if even (1 Collatz step), `(3 * n + 1) / 2` if odd (2 Collatz steps). -/
def terrasStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `S`-fold iteration of `terrasStep`. -/
def terrasIter : ℕ → ℕ → ℕ
  | 0, n => n
  | S + 1, n => terrasIter S (terrasStep n)

/-- Number of odd steps encountered during `S` Terras steps starting from `n`. -/
def terrasOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | S + 1, n => (if n % 2 = 0 then 0 else 1) + terrasOddCount S (terrasStep n)

/-- Exact lifting predicate: `S` Terras steps contract `3^K < 2^S` and satisfy `terrasIter S r ≤ r`.
    Crucially, `r = 1` satisfies `LiftDropsAt 2 1` (`3^1 < 2^2` and `terrasIter 2 1 = 1 ≤ 1`). -/
def LiftDropsAt (S r : ℕ) : Prop :=
  3 ^ terrasOddCount S r < 2 ^ S ∧ terrasIter S r ≤ r

/-- Exact `(t, K, S)` strict-drop predicate directly on frozen `Collatz.iter`. -/
def DropsInSteps (t K S n : ℕ) : Prop :=
  t = K + S ∧ K = terrasOddCount S n ∧ 3 ^ K < 2 ^ S ∧ Collatz.iter t n < n

theorem collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq, Collatz.iter, ih, Collatz.iter]

theorem collatz_step_pos {n : ℕ} (hn : 0 < n) : 0 < Collatz.step n := by
  unfold Collatz.step
  split_ifs with h
  · omega
  · omega

theorem collatz_iter_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => simpa [Collatz.iter] using hn
  | succ k ih =>
    rw [Collatz.iter]
    exact ih (collatz_step_pos hn)

theorem collatz_iter_even_drop {n : ℕ} (h1 : 1 < n) (heven : n % 2 = 0) :
    Collatz.iter 1 n < n := by
  simp [Collatz.iter, Collatz.step, heven]
  omega

/-- Exact correspondence between `S` Terras steps and `S + K` steps of frozen `Collatz.iter`. -/
theorem collatz_iter_terras (S n : ℕ) :
    Collatz.iter (S + terrasOddCount S n) n = terrasIter S n := by
  induction S generalizing n with
  | zero => simp [Collatz.iter, terrasIter, terrasOddCount]
  | succ S ih =>
    unfold terrasIter terrasOddCount terrasStep
    split_ifs with h
    · have hEq : S + 1 + (0 + terrasOddCount S (n / 2)) =
          1 + (S + terrasOddCount S (n / 2)) := by omega
      rw [hEq, collatz_iter_add]
      have h1 : Collatz.iter 1 n = n / 2 := by
        simp [Collatz.iter, Collatz.step, h]
      rw [h1]
      exact ih (n / 2)
    · have hEq : S + 1 + (1 + terrasOddCount S ((3 * n + 1) / 2)) =
          2 + (S + terrasOddCount S ((3 * n + 1) / 2)) := by omega
      rw [hEq, collatz_iter_add]
      have h2 : Collatz.iter 2 n = (3 * n + 1) / 2 := by
        have hodd : n % 2 = 1 := by omega
        have hev : (3 * n + 1) % 2 = 0 := by omega
        simp [Collatz.iter, Collatz.step, h, hev]
      rw [h2]
      exact ih ((3 * n + 1) / 2)

/-- Exact modular affine identity for `S` Terras steps on `q * 2^S + r` (valid for ALL `S, q, r : ℕ`). -/
theorem terras_add_mul_pow2 (S q r : ℕ) :
    terrasIter S (q * 2 ^ S + r) = 3 ^ terrasOddCount S r * q + terrasIter S r ∧
    terrasOddCount S (q * 2 ^ S + r) = terrasOddCount S r := by
  induction S generalizing q r with
  | zero =>
    simp [terrasIter, terrasOddCount]
  | succ S ih =>
    have hp : q * 2 ^ (S + 1) = 2 * (q * 2 ^ S) := by ring
    have hmod_eq : (q * 2 ^ (S + 1) + r) % 2 = r % 2 := by
      rw [hp]; omega
    unfold terrasIter terrasOddCount
    rw [hmod_eq]
    by_cases h : r % 2 = 0
    · have hstep : terrasStep (q * 2 ^ (S + 1) + r) = q * 2 ^ S + r / 2 := by
        unfold terrasStep
        rw [hmod_eq]
        simp only [h, ↓reduceIte]
        rw [hp]
        omega
      have hstep_r : terrasStep r = r / 2 := by
        unfold terrasStep; simp only [h, ↓reduceIte]
      simp only [h, ↓reduceIte, hstep, hstep_r]
      obtain ⟨hI, hK⟩ := ih q (r / 2)
      refine ⟨?_, by omega⟩
      simpa using hI
    · have hstep : terrasStep (q * 2 ^ (S + 1) + r) = (3 * q) * 2 ^ S + (3 * r + 1) / 2 := by
        unfold terrasStep
        rw [hmod_eq]
        simp only [h, ↓reduceIte]
        have hp3 : 3 * (q * 2 ^ (S + 1) + r) + 1 = 2 * ((3 * q) * 2 ^ S) + (3 * r + 1) := by
          rw [hp]; ring
        rw [hp3]
        omega
      have hstep_r : terrasStep r = (3 * r + 1) / 2 := by
        unfold terrasStep; simp only [h, ↓reduceIte]
      simp only [h, ↓reduceIte, hstep, hstep_r]
      obtain ⟨hI, hK⟩ := ih (3 * q) ((3 * r + 1) / 2)
      refine ⟨?_, by omega⟩
      rw [hI]
      have hpow : 3 ^ (1 + terrasOddCount S ((3 * r + 1) / 2)) * q =
          3 ^ terrasOddCount S ((3 * r + 1) / 2) * (3 * q) := by
        rw [Nat.pow_add, Nat.pow_one]
        ring
      omega

/-- Direct frozen-`Collatz.iter` affine identity on `q * 2^S + r`. -/
theorem collatz_iter_add_mul_pow2 (S q r : ℕ) :
    Collatz.iter (S + terrasOddCount S r) (q * 2 ^ S + r) =
      3 ^ terrasOddCount S r * q + Collatz.iter (S + terrasOddCount S r) r := by
  obtain ⟨hI, hK⟩ := terras_add_mul_pow2 S q r
  calc
    Collatz.iter (S + terrasOddCount S r) (q * 2 ^ S + r)
      = Collatz.iter (S + terrasOddCount S (q * 2 ^ S + r)) (q * 2 ^ S + r) := by rw [hK]
    _ = terrasIter S (q * 2 ^ S + r) := collatz_iter_terras S (q * 2 ^ S + r)
    _ = 3 ^ terrasOddCount S r * q + terrasIter S r := hI
    _ = 3 ^ terrasOddCount S r * q + Collatz.iter (S + terrasOddCount S r) r := by
        rw [collatz_iter_terras]

/-- Core modular stopping-time lift: if `LiftDropsAt S r`, then EVERY `q * 2^S + r` (`q ≥ 1`)
    strictly drops in `S + terrasOddCount S r` steps of frozen `Collatz.iter`. -/
theorem stopping_time_lift_mul_pow2 {S q r : ℕ} (hq : 0 < q) (hdrop : LiftDropsAt S r) :
    Collatz.iter (S + terrasOddCount S r) (q * 2 ^ S + r) < q * 2 ^ S + r := by
  rw [collatz_iter_add_mul_pow2, collatz_iter_terras]
  have h1 : 3 ^ terrasOddCount S r * q < 2 ^ S * q :=
    Nat.mul_lt_mul_of_pos_right hdrop.1 hq
  have h2 : terrasIter S r ≤ r := hdrop.2
  have hcomm : 2 ^ S * q = q * 2 ^ S := Nat.mul_comm _ _
  omega

/-- **Core Binary-Extension Lifting Theorem (`stopping_time_lift_add_pow2`):**
    If `3^K < 2^S` and `Collatz.iter (S + K) r ≤ r` (with `K = terrasOddCount S r`), then for
    EVERY `a ≥ S` (all the way to `∞`), `2^a + r` follows the exact same parity vector for
    `S + K` steps and satisfies:
    `Collatz.iter (S + K) (2^a + r) = 3^K * 2^(a - S) + Collatz.iter (S + K) r < 2^a + r`. -/
theorem stopping_time_lift_add_pow2 {S r a : ℕ} (ha : S ≤ a)
    (hpow : 3 ^ terrasOddCount S r < 2 ^ S)
    (hrec : Collatz.iter (S + terrasOddCount S r) r ≤ r) :
    Collatz.iter (S + terrasOddCount S r) (2 ^ a + r) =
      3 ^ terrasOddCount S r * 2 ^ (a - S) + Collatz.iter (S + terrasOddCount S r) r ∧
    Collatz.iter (S + terrasOddCount S r) (2 ^ a + r) < 2 ^ a + r := by
  have hpowEq : 2 ^ (a - S) * 2 ^ S = 2 ^ a := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ha]
  have hEq : Collatz.iter (S + terrasOddCount S r) (2 ^ a + r) =
      3 ^ terrasOddCount S r * 2 ^ (a - S) + Collatz.iter (S + terrasOddCount S r) r := by
    rw [← hpowEq]
    exact collatz_iter_add_mul_pow2 S (2 ^ (a - S)) r
  have hq : 0 < 2 ^ (a - S) := Nat.pos_of_ne_zero (by positivity)
  have hlift : LiftDropsAt S r := by
    refine ⟨hpow, ?_⟩
    rwa [← collatz_iter_terras]
  have hlt : Collatz.iter (S + terrasOddCount S r) (2 ^ a + r) < 2 ^ a + r := by
    rw [← hpowEq]
    exact stopping_time_lift_mul_pow2 hq hlift
  exact ⟨hEq, hlt⟩

/-- Direct corollary of `stopping_time_lift_add_pow2` from `DropsInSteps t K S r`. -/
theorem stopping_time_lift_of_dropsInSteps {t K S r a : ℕ}
    (hd : DropsInSteps t K S r) (ha : S ≤ a) :
    Collatz.iter t (2 ^ a + r) = 3 ^ K * 2 ^ (a - S) + Collatz.iter t r ∧
    Collatz.iter t (2 ^ a + r) < 2 ^ a + r := by
  rcases hd with ⟨ht, hK, hpow, hlt⟩
  subst hK
  have ht' : t = S + terrasOddCount S r := by omega
  subst ht'
  exact stopping_time_lift_add_pow2 ha hpow (Nat.le_of_lt hlt)

/-- `x` is covered by a modular lifting drop within `T` Collatz steps. -/
def LiftCovered (T x : ℕ) : Prop :=
  ∃ S q r, 0 < q ∧ x = q * 2 ^ S + r ∧ LiftDropsAt S r ∧ S + terrasOddCount S r ≤ T

theorem LiftCovered.drops {T x : ℕ} (h : LiftCovered T x) :
    ∃ t ≤ T, Collatz.iter t x < x := by
  rcases h with ⟨S, q, r, hq, rfl, hdrop, hT⟩
  exact ⟨S + terrasOddCount S r, hT, stopping_time_lift_mul_pow2 hq hdrop⟩

/-- Upward closure: adding any higher `2^a`-bit (`r < 2^a`) preserves `LiftCovered T`. -/
theorem LiftCovered.add_pow2 {T r a : ℕ} (h : LiftCovered T r) (hr : r < 2 ^ a) :
    LiftCovered T (2 ^ a + r) := by
  rcases h with ⟨S, q, r', hq, rfl, hdrop, hT⟩
  have h2S_lt : 2 ^ S < 2 ^ a := by
    have hle : 2 ^ S ≤ q * 2 ^ S := by
      calc 2 ^ S = 1 * 2 ^ S := (Nat.one_mul _).symm
        _ ≤ q * 2 ^ S := Nat.mul_le_mul_right _ hq
    omega
  have hSa : S ≤ a := by
    by_contra hlt
    have haS : a ≤ S := by omega
    have := Nat.pow_le_pow_right (n := 2) (by decide) haS
    omega
  have hpowEq : 2 ^ (a - S) * 2 ^ S = 2 ^ a := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hSa]
  refine ⟨S, 2 ^ (a - S) + q, r', Nat.add_pos_right _ hq, ?_, hdrop, hT⟩
  calc
    2 ^ a + (q * 2 ^ S + r') = 2 ^ (a - S) * 2 ^ S + q * 2 ^ S + r' := by
      rw [hpowEq]; omega
    _ = (2 ^ (a - S) + q) * 2 ^ S + r' := by ring

/-- **Recursive Finite-Tree Reduction Theorem (`popcount_tree_reduction`):**
    Suppose every odd `r` of weight `w` (`1 ≤ w`) is either already `LiftCovered T r` or appears
    in a finite exception list `E` whose entries `(r, S)` each satisfy `LiftDropsAt S r` and
    `S + terrasOddCount S r ≤ T`. Then every odd `x` of weight `w + 1` is EITHER
    `LiftCovered T x` OR lies in the finite child set
    `{2^a + r | (r, S) ∈ E, bitLen r ≤ a < S}`. -/
theorem popcount_tree_reduction {T w : ℕ} (hw : 1 ≤ w) (E : List (ℕ × ℕ))
    (hE_valid : ∀ p ∈ E, LiftDropsAt p.2 p.1 ∧ p.2 + terrasOddCount p.2 p.1 ≤ T)
    (hE_cover : ∀ r, r % 2 = 1 → popcount r = w → LiftCovered T r ∨ ∃ S, (r, S) ∈ E) :
    ∀ x, x % 2 = 1 → popcount x = w + 1 →
      LiftCovered T x ∨ ∃ r S a, (r, S) ∈ E ∧ bitLen r ≤ a ∧ a < S ∧ x = 2 ^ a + r := by
  intro x hodd hxpop
  have hxpos : 0 < x := by omega
  obtain ⟨a, r, hxEq, hrlt, hbl, hpopEq⟩ := exists_top_bit_decomp hxpos
  have hrpop : popcount r = w := by omega
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, popcount_zero] at hrpop
    omega
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hrlt
    omega
  have hrodd : r % 2 = 1 := by
    have h2a : 2 ∣ 2 ^ a := by
      have : 2 ^ a = 2 * 2 ^ (a - 1) := by
        have h1 : a = (a - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.pow_succ]
        ring
      omega
    omega
  rcases hE_cover r hrodd hrpop with hcov | ⟨S, hmem⟩
  · left
    rw [hxEq]
    exact hcov.add_pow2 hrlt
  · by_cases hSa : S ≤ a
    · left
      obtain ⟨hdrop, hT⟩ := hE_valid (r, S) hmem
      have hpowEq : 2 ^ (a - S) * 2 ^ S = 2 ^ a := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hSa]
      refine ⟨S, 2 ^ (a - S), r, Nat.pos_of_ne_zero (by positivity), ?_, hdrop, hT⟩
      rw [hxEq, hpowEq]
    · right
      exact ⟨r, S, a, hmem, hbl, by omega, hxEq⟩

/-! ## Section 3: Compact Reflected `StopTree` Checker & Soundness Theorem -/

/-- Tail-recursive Terras simulator returning `(K + terrasOddCount S n, terrasIter S n)`. -/
def terrasRun : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, K => (K, n)
  | S + 1, n, K =>
      if n % 2 = 0 then terrasRun S (n / 2) K
      else terrasRun S ((3 * n + 1) / 2) (K + 1)

theorem terrasRun_eq (S n K : ℕ) :
    terrasRun S n K = (K + terrasOddCount S n, terrasIter S n) := by
  induction S generalizing n K with
  | zero => simp [terrasRun, terrasOddCount, terrasIter]
  | succ S ih =>
    unfold terrasRun terrasOddCount terrasIter terrasStep
    split_ifs with h
    · rw [ih]
      simp
    · rw [ih]
      ext
      · dsimp; omega
      · rfl

/-- Compact binary-extension stopping-time certificate tree.
    * `L S` (`leaf`): terminal node certifying `r` drops in `S` Terras steps.
    * `B S cs` (`branch`): internal node certifying `LiftDropsAt S r` plus subtrees for `a ∈ [L, S)`.
    * `BL S ss` (`leafBranch`): penultimate-level internal node whose children are all leaves. -/
inductive StopTree where
  | L (S : ℕ)
  | B (S : ℕ) (cs : List StopTree)
  | BL (S : ℕ) (ss : List ℕ)

/-- Reflected checker for a leaf node `(r, S)` against step budget `T`. -/
def checkLeaf (T r S : ℕ) : Bool :=
  let ky := terrasRun S r 0
  Nat.ble (S + ky.1) T && (Nat.ble r 1 || Nat.blt ky.2 r)

/-- Reflected checker for a lifting internal node `(r, S)` against step budget `T`. -/
def checkLift (T r S : ℕ) : Bool :=
  let ky := terrasRun S r 0
  Nat.ble (S + ky.1) T && Nat.blt (3 ^ ky.1) (2 ^ S) &&
    Nat.ble ky.2 r && (Nat.ble r 1 || Nat.blt ky.2 r)

/-- Indexed list checker: verifies `p (a + i) xs[i] = true` for all `i < xs.length`. -/
def checkListIndexed {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | a, x :: xs => p a x && checkListIndexed p (a + 1) xs

/-- Reflected `StopTree` verifier, structurally recursive on extra-bit depth `d`. -/
def checkTree (T : ℕ) : ℕ → ℕ → ℕ → StopTree → Bool
  | 0, r, _, .L S => checkLeaf T r S
  | 1, r, L, .BL S ss =>
      checkLift T r S && (ss.length == S - L) &&
        checkListIndexed (fun a s => checkLeaf T (2 ^ a + r) s) L ss
  | d + 1, r, L, .B S cs =>
      checkLift T r S && (cs.length == S - L) &&
        checkListIndexed (fun a t => checkTree T d (2 ^ a + r) (a + 1) t) L cs
  | _, _, _, _ => false

theorem checkLeaf_sound {T r S : ℕ} (h : checkLeaf T r S = true) :
    S + terrasOddCount S r ≤ T ∧ (1 < r → terrasIter S r < r) := by
  unfold checkLeaf at h
  rw [terrasRun_eq, Nat.zero_add] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1, fun hr => ?_⟩
  rcases h.2 with hle | hlt
  · omega
  · exact hlt

theorem checkLift_sound {T r S : ℕ} (h : checkLift T r S = true) :
    S + terrasOddCount S r ≤ T ∧ LiftDropsAt S r ∧ (1 < r → terrasIter S r < r) := by
  unfold checkLift at h
  rw [terrasRun_eq, Nat.zero_add] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, fun hr => ?_⟩
  rcases h.2 with hle | hlt
  · omega
  · exact hlt

theorem checkListIndexed_sound {α : Type} {p : ℕ → α → Bool} {a : ℕ} {xs : List α}
    (h : checkListIndexed p a xs = true) :
    ∀ i (hi : i < xs.length), p (a + i) xs[i] = true := by
  induction xs generalizing a with
  | nil =>
    intro i hi; simp at hi
  | cons x xs ih =>
    simp only [checkListIndexed, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero =>
      simpa using h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hrec := ih h.2 i hi'
      have ha : a + (i + 1) = a + 1 + i := by omega
      simpa [ha] using hrec

/-- **Master Soundness Theorem (`checkTree_sound`):**
    If `checkTree T d r (bitLen r) tree = true`, then EVERY integer `x = q * 2^(bitLen r) + r`
    with `popcount q ≤ d` and `1 < x` drops strictly within `T` steps of frozen `Collatz.iter`. -/
theorem checkTree_sound {T d r : ℕ} {tree : StopTree}
    (hcheck : checkTree T d r (bitLen r) tree = true) :
    ∀ q : ℕ, popcount q ≤ d → 1 < q * 2 ^ bitLen r + r →
      ∃ t ≤ T, Collatz.iter t (q * 2 ^ bitLen r + r) < q * 2 ^ bitLen r + r := by
  induction d generalizing r tree with
  | zero =>
    cases tree with
    | L S =>
      intro q hq hgt
      have hq0 : q = 0 := popcount_eq_zero_iff.mp (by omega)
      subst hq0
      simp only [Nat.zero_mul, Nat.zero_add] at hgt ⊢
      obtain ⟨hT, hlt⟩ := checkLeaf_sound hcheck
      refine ⟨S + terrasOddCount S r, hT, ?_⟩
      rw [collatz_iter_terras]
      exact hlt hgt
    | B S cs => simp [checkTree] at hcheck
    | BL S ss => simp [checkTree] at hcheck
  | succ d ih =>
    cases tree with
    | L S => simp [checkTree] at hcheck
    | BL S ss =>
      cases d with
      | succ d' =>
        change false = true at hcheck
        contradiction
      | zero =>
        change (checkLift T r S && (ss.length == S - bitLen r) &&
          checkListIndexed (fun a s => checkLeaf T (2 ^ a + r) s) (bitLen r) ss) = true at hcheck
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨hlift, hlen⟩, hlist⟩ := hcheck
        obtain ⟨hT, hdrop, hself⟩ := checkLift_sound hlift
        intro q hq hgt
        by_cases hq0 : q = 0
        · subst hq0
          simp only [Nat.zero_mul, Nat.zero_add] at hgt ⊢
          refine ⟨S + terrasOddCount S r, hT, ?_⟩
          rw [collatz_iter_terras]
          exact hself hgt
        · obtain ⟨k, q', hqEq, hqpop⟩ := exists_low_bit_decomp (by omega : 0 < q)
          have hq'0 : q' = 0 := popcount_eq_zero_iff.mp (by omega)
          subst hq'0
          have hqpow : q = 2 ^ k := by simpa using hqEq
          let a := k + bitLen r
          have hxEq : q * 2 ^ bitLen r + r = 2 ^ a + r := by
            rw [hqpow, ← Nat.pow_add]
          rw [hxEq] at hgt ⊢
          by_cases hSa : S ≤ a
          · have hpowEq : 2 ^ (a - S) * 2 ^ S = 2 ^ a := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hSa]
            refine ⟨S + terrasOddCount S r, hT, ?_⟩
            rw [← hpowEq]
            exact stopping_time_lift_mul_pow2 (Nat.pos_of_ne_zero (by positivity)) hdrop
          · have hi : a - bitLen r < ss.length := by omega
            have hleaf := checkListIndexed_sound hlist (a - bitLen r) hi
            have haEq : bitLen r + (a - bitLen r) = a := by omega
            rw [haEq] at hleaf
            obtain ⟨hTs, hlts⟩ := checkLeaf_sound hleaf
            refine ⟨ss[a - bitLen r] + terrasOddCount ss[a - bitLen r] (2 ^ a + r), hTs, ?_⟩
            rw [collatz_iter_terras]
            exact hlts hgt
    | B S cs =>
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hlift, hlen⟩, hlist⟩ := hcheck
      obtain ⟨hT, hdrop, hself⟩ := checkLift_sound hlift
      intro q hq hgt
      by_cases hq0 : q = 0
      · subst hq0
        simp only [Nat.zero_mul, Nat.zero_add] at hgt ⊢
        refine ⟨S + terrasOddCount S r, hT, ?_⟩
        rw [collatz_iter_terras]
        exact hself hgt
      · obtain ⟨k, q', hqEq, hqpop⟩ := exists_low_bit_decomp (by omega : 0 < q)
        let a := k + bitLen r
        have hxEq : q * 2 ^ bitLen r + r = (2 * q' + 1) * 2 ^ a + r := by
          rw [hqEq, Nat.mul_assoc, ← Nat.pow_add]
        by_cases hSa : S ≤ a
        · have hpowEq : 2 ^ (a - S) * 2 ^ S = 2 ^ a := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hSa]
          have hdecomp : q * 2 ^ bitLen r + r =
              ((2 * q' + 1) * 2 ^ (a - S)) * 2 ^ S + r := by
            rw [hxEq, ← hpowEq]
            ring
          refine ⟨S + terrasOddCount S r, hT, ?_⟩
          rw [hdecomp]
          exact stopping_time_lift_mul_pow2
            (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))) hdrop
        · have hi : a - bitLen r < cs.length := by omega
          have hchild := checkListIndexed_sound hlist (a - bitLen r) hi
          have haEq : bitLen r + (a - bitLen r) = a := by omega
          rw [haEq] at hchild
          have hrlt : r < 2 ^ a := by
            calc r < 2 ^ bitLen r := lt_two_pow_bitLen r
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
          have hbl' : bitLen (2 ^ a + r) = a + 1 := bitLen_add_pow2_of_lt hrlt
          rw [← hbl'] at hchild
          have hdecomp : q * 2 ^ bitLen r + r =
              q' * 2 ^ bitLen (2 ^ a + r) + (2 ^ a + r) := by
            rw [hxEq, hbl']
            have hp : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
            rw [hp]
            ring
          rw [hdecomp] at hgt ⊢
          exact ih hchild q' (by omega) hgt

/-- Bridge from a verified root `StopTree` at `r = 1` to ALL `n > 1` with `popcount n ≤ d + 1`. -/
theorem popcount_stopping_of_checkTree {T d : ℕ} {tree : StopTree}
    (hT : 1 ≤ T) (hcheck : checkTree T d 1 1 tree = true) :
    ∀ n : ℕ, 1 < n → popcount n ≤ d + 1 → ∃ t ≤ T, Collatz.iter t n < n := by
  intro n h1 hpop
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · exact ⟨1, hT, collatz_iter_even_drop h1 hev⟩
  · have hnEq : n = (n / 2) * 2 ^ bitLen 1 + 1 := by
      rw [bitLen_one]; omega
    have hqpop : popcount (n / 2) ≤ d := by
      have h2 : n = 2 * (n / 2) + 1 := by omega
      rw [h2, popcount_two_mul_add_one] at hpop
      omega
    have hcheck' : checkTree T d 1 (bitLen 1) tree = true := by
      simpa [bitLen_one] using hcheck
    rw [hnEq] at h1 ⊢
    exact checkTree_sound hcheck' (n / 2) hqpop h1

/-! ## Section 4: Kernel-Certified All-`ℕ` Stopping-Time Bounds (`w ≤ 1..6`) & Exact Sharpness -/

open StopTree

/-- `w ≤ 1`: every `n > 1` with `popcount n ≤ 1` is an even power of `2` and drops in `1` step. -/
theorem collatz_popcount_le_1_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 1 → ∃ t ≤ 1, Collatz.iter t n < n := by
  intro n h1 hpop
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · exact ⟨1, le_rfl, collatz_iter_even_drop h1 hev⟩
  · have hp1 : popcount n = 1 := by
      have hpos := popcount_pos_of_pos (by omega : 0 < n)
      omega
    have := odd_popcount_one_eq_one hodd hp1
    omega

private def treeW2 : StopTree :=
  BL 2 [4]

private def treeW3 : StopTree :=
  B 2 [BL 4 [7, 5]]

private def treeW4 : StopTree :=
  B 2 [
    B 4 [
      BL 7 [7, 5, 8, 51],
      BL 5 [59]
    ]
  ]

private def treeW5 : StopTree :=
  B 2 [
    B 4 [
      B 7 [
        BL 7 [56, 54, 8],
        B 5 [],
        BL 8 [42, 29],
        BL 51 [8, 21, 10, 15, 15, 20, 16, 16, 21, 26, 35, 21, 24, 48, 23, 27, 27, 59, 39, 65, 42, 32, 32, 40, 35, 51, 127, 67, 121, 70, 42, 72, 70, 81, 56, 48, 48, 70, 50, 51, 50, 65, 53, 65]
      ],
      B 5 [
        BL 59 [7, 45, 40, 24, 13, 24, 13, 27, 24, 16, 23, 29, 39, 26, 23, 34, 32, 50, 27, 40, 34, 29, 40, 35, 48, 53, 62, 45, 40, 39, 50, 43, 65, 51, 137, 81, 86, 65, 62, 73, 89, 116, 62, 56, 92, 61, 88, 56, 69, 61, 62, 64, 77, 62]
      ]
    ]
  ]

private def treeW6 : StopTree :=
  B 2 [
    B 4 [
      B 7 [
        B 7 [
          BL 56 [54, 8, 21, 10, 13, 80, 13, 42, 26, 27, 20, 43, 32, 29, 40, 26, 32, 40, 26, 35, 96, 35, 40, 43, 58, 46, 59, 40, 42, 88, 59, 62, 69, 53, 118, 62, 104, 62, 99, 78, 72, 54, 70, 58, 54, 58, 65, 59, 54, 69, 62],
          BL 54 [31, 8, 13, 16, 13, 13, 18, 24, 16, 37, 27, 35, 64, 43, 37, 37, 97, 32, 39, 51, 34, 40, 43, 32, 43, 37, 43, 43, 43, 81, 75, 59, 81, 51, 54, 62, 81, 54, 56, 53, 59, 59, 54, 99, 59, 54, 53, 56],
          BL 8 [13]
        ],
        B 5 [],
        B 8 [
          BL 42 [12, 16, 12, 20, 43, 13, 37, 20, 21, 23, 21, 45, 32, 23, 35, 39, 35, 32, 39, 51, 32, 34, 50, 77, 65, 53, 42, 40, 46, 46, 45, 40, 48, 43, 45],
          BL 29 [10, 13, 13, 43, 54, 48, 61, 20, 21, 40, 50, 56, 56, 32, 24, 29, 27, 31, 27, 32, 31]
        ],
        B 51 [
          B 8 [],
          BL 21 [15, 16, 27, 21, 18, 24, 24, 40, 26, 24, 29, 31],
          B 10 [],
          BL 15 [12, 13, 24, 16],
          BL 15 [13, 20, 20],
          BL 20 [23, 18, 21, 18, 29, 21, 23],
          BL 16 [15, 21],
          BL 16 [21],
          BL 21 [26, 24, 27, 78, 24],
          BL 26 [29, 24, 21, 43, 23, 24, 39, 27, 31],
          BL 35 [35, 43, 37, 43, 32, 24, 26, 27, 42, 32, 34, 34, 35, 37, 34, 80, 43],
          BL 21 [40, 34],
          BL 24 [35, 56, 29, 31],
          BL 48 [29, 62, 35, 29, 40, 40, 53, 34, 31, 39, 32, 34, 58, 35, 37, 92, 39, 46, 45, 65, 46, 48, 51, 46, 59, 50, 56],
          BL 23 [24],
          BL 27 [24, 42, 32, 29],
          BL 27 [37, 35, 89],
          BL 59 [50, 32, 32, 75, 35, 39, 51, 40, 39, 43, 46, 43, 51, 73, 43, 46, 83, 45, 88, 53, 69, 73, 59, 54, 54, 127, 70, 67, 72, 62, 56, 62, 58, 61],
          BL 39 [27, 29, 35, 34, 51, 39, 45, 53, 39, 37, 53, 40, 42],
          BL 65 [32, 35, 40, 34, 37, 35, 35, 39, 39, 50, 46, 100, 65, 56, 65, 59, 69, 61, 78, 65, 56, 69, 81, 61, 59, 56, 58, 56, 64, 64, 58, 59, 72, 61, 62, 69, 72, 67],
          BL 42 [40, 34, 54, 124, 37, 97, 35, 59, 58, 59, 43, 40, 59, 43],
          BL 32 [31, 34, 43],
          BL 32 [42, 34],
          BL 40 [35, 46, 37, 42, 37, 40, 51, 39, 46],
          BL 35 [40, 40, 39],
          BL 51 [40, 48, 67, 78, 102, 53, 58, 50, 54, 91, 50, 61, 111, 61, 78, 51, 50, 54],
          BL 127 [40, 43, 53, 81, 56, 108, 54, 85, 70, 51, 78, 53, 61, 56, 111, 56, 64, 58, 86, 62, 62, 165, 65, 92, 85, 69, 65, 65, 94, 92, 67, 73, 70, 81, 83, 89, 118, 102, 83, 86, 86, 119, 118, 80, 154, 86, 104, 146, 89, 94, 115, 89, 94, 97, 97, 102, 180, 118, 129, 113, 111, 108, 127, 130, 105, 116, 119, 113, 119, 140, 110, 130, 123, 121, 140, 134, 129, 116, 134, 126, 127, 137, 127, 130, 130, 138, 146, 130, 123, 124, 127, 126, 130],
          BL 67 [78, 54, 59, 62, 61, 62, 58, 89, 85, 69, 81, 105, 104, 67, 72, 61, 67, 59, 107, 73, 72, 94, 81, 80, 107, 70, 62, 73, 64, 65, 70, 75],
          BL 121 [73, 54, 65, 50, 50, 59, 45, 69, 54, 53, 59, 78, 69, 108, 85, 89, 138, 65, 107, 118, 83, 123, 65, 116, 86, 70, 81, 149, 78, 89, 78, 88, 137, 89, 94, 89, 105, 157, 121, 86, 102, 115, 105, 92, 89, 111, 86, 119, 91, 116, 127, 102, 132, 111, 123, 127, 105, 108, 121, 119, 159, 105, 110, 105, 194, 111, 142, 111, 151, 156, 129, 143, 126, 127, 143, 143, 140, 130, 121, 127, 130, 124, 124, 124, 124],
          BL 70 [56, 83, 50, 43, 54, 54, 45, 51, 48, 61, 58, 102, 100, 58, 64, 62, 67, 75, 73, 81, 62, 67, 75, 70, 75, 118, 70, 70, 88, 88, 85, 78, 72],
          BL 42 [80, 62, 45, 43],
          BL 72 [46, 45, 53, 54, 59, 65, 78, 61, 77, 64, 54, 77, 70, 70, 78, 65, 81, 83, 62, 59, 61, 72, 78, 70, 75, 67, 81, 73, 91, 83, 80, 78, 86],
          BL 70 [51, 75, 96, 64, 58, 73, 110, 149, 85, 70, 64, 62, 62, 59, 73, 62, 70, 88, 81, 65, 70, 72, 78, 73, 111, 86, 69, 81, 89, 89],
          BL 81 [54, 70, 59, 100, 64, 97, 70, 73, 64, 80, 70, 78, 61, 64, 67, 89, 92, 104, 118, 104, 77, 69, 81, 78, 88, 91, 70, 73, 78, 81, 110, 86, 80, 81, 130, 92, 88, 86, 88, 85],
          BL 56 [73, 50, 89, 107, 58, 72, 61, 56, 51, 70, 53, 54, 81, 58],
          BL 48 [53, 81, 56, 54, 70],
          BL 48 [54, 46, 69, 51],
          BL 70 [51, 96, 51, 75, 59, 65, 59, 81, 116, 97, 89, 78, 75, 83, 64, 73, 64, 73, 86, 77, 81, 89, 70, 69, 94],
          BL 50 [54, 65, 58, 59],
          BL 51 [58, 65, 53, 54],
          BL 50 [53, 56],
          BL 65 [78, 78, 54, 89, 86, 81, 78, 59, 65, 62, 73, 61, 62, 67, 70, 70],
          BL 53 [58, 86, 62],
          BL 65 [53, 73, 54, 56, 83, 58, 62, 91, 70, 65, 62, 67, 78, 72]
        ]
      ],
      B 5 [
        B 59 [
          BL 7 [8],
          BL 45 [8, 10, 16, 23, 20, 15, 20, 27, 16, 26, 21, 42, 27, 26, 48, 26, 26, 48, 29, 39, 43, 53, 56, 40, 35, 51, 65, 54, 54, 46, 46, 46, 43, 46, 43, 56, 46, 51],
          BL 40 [15, 24, 16, 12, 13, 15, 32, 16, 18, 73, 20, 26, 23, 27, 27, 27, 61, 53, 29, 39, 34, 99, 43, 54, 51, 37, 46, 37, 46, 42, 50, 45],
          BL 24 [27, 34, 13, 16, 26, 18, 40, 21, 27, 21, 23, 21, 26, 23, 27],
          BL 13 [13, 12, 16],
          BL 24 [31, 35, 21, 46, 20, 18, 27, 46, 20, 21, 32, 23, 26],
          BL 13 [58],
          BL 27 [21, 15, 16, 35, 18, 20, 21, 40, 24, 27, 24, 45, 26, 35],
          BL 24 [23, 31, 81, 51, 21, 42, 31, 37, 39, 29],
          BL 16 [20],
          BL 23 [21, 23, 56, 21, 27, 40, 24],
          BL 29 [35, 35, 23, 21, 27, 23, 24, 26, 27, 34, 32, 31],
          BL 39 [37, 35, 31, 39, 32, 24, 27, 37, 27, 32, 34, 34, 40, 35, 34, 97, 35, 39, 37, 43, 40],
          BL 26 [21, 48, 24, 26, 24, 135, 27],
          BL 23 [29, 27, 24],
          BL 34 [29, 35, 35, 46, 35, 69, 42, 59, 48, 37, 43, 51, 35],
          BL 32 [27, 32, 32, 40, 35, 37, 37, 42, 43, 40],
          BL 50 [51, 62, 29, 48, 42, 70, 37, 34, 42, 42, 39, 42, 43, 42, 43, 53, 51, 81, 46, 58, 53, 65, 54, 62, 73, 83, 51],
          BL 27 [32, 31, 32],
          BL 40 [46, 42, 43, 35, 34, 48, 42, 51, 100, 54, 37, 40, 42, 39, 42],
          BL 34 [59, 51, 94, 53, 37, 54, 46, 35],
          BL 29 [34, 31],
          BL 40 [34, 39, 45, 46, 88, 35, 45, 46, 46, 43, 43, 43],
          BL 35 [40, 46, 39, 35, 34, 46],
          BL 48 [46, 43, 54, 48, 48, 100, 51, 62, 64, 54, 45, 43, 62, 65, 45, 46, 50, 53],
          BL 53 [35, 37, 39, 65, 42, 65, 46, 70, 72, 48, 51, 48, 48, 54, 75, 53, 54, 58, 54, 61, 80, 54],
          BL 62 [53, 75, 39, 50, 39, 46, 56, 54, 46, 51, 69, 54, 56, 81, 48, 53, 70, 53, 94, 54, 54, 75, 61, 62, 59, 65, 70, 73, 80, 65],
          BL 45 [70, 48, 43, 59, 64, 46, 70, 46, 43, 54, 46, 75],
          BL 40 [37, 59, 40, 46, 39, 64],
          BL 39 [43, 43, 46, 40],
          BL 50 [46, 78, 43, 53, 54, 70, 59, 48, 46, 54, 59, 53, 64, 51],
          BL 43 [70, 45, 62, 48, 42, 45],
          BL 65 [83, 69, 62, 65, 62, 86, 78, 102, 64, 64, 62, 86, 148, 61, 61, 62, 65, 70, 67, 61, 62, 86, 80, 70, 77, 72, 67],
          BL 51 [48, 88, 96, 69, 97, 51, 50, 64, 59, 67, 85, 53],
          BL 137 [72, 78, 88, 132, 86, 142, 81, 96, 81, 159, 107, 61, 77, 88, 91, 78, 105, 83, 75, 130, 78, 85, 104, 91, 104, 89, 115, 105, 100, 159, 118, 116, 107, 104, 100, 104, 97, 135, 107, 170, 102, 134, 203, 138, 156, 140, 105, 129, 153, 184, 116, 153, 127, 126, 145, 118, 110, 108, 119, 107, 116, 116, 134, 118, 162, 118, 165, 146, 143, 134, 124, 127, 121, 143, 124, 145, 149, 140, 162, 165, 184, 140, 146, 146, 149, 145, 192, 149, 146, 143, 135, 146, 162, 145, 140, 138, 173],
          BL 81 [113, 78, 59, 65, 73, 51, 105, 51, 59, 91, 64, 58, 70, 78, 81, 94, 69, 92, 83, 78, 78, 85, 121, 107, 126, 161, 151, 89, 92, 85, 94, 85, 100, 92, 115, 94, 100, 105, 96, 88],
          BL 86 [70, 54, 75, 67, 62, 51, 72, 51, 59, 54, 67, 64, 75, 64, 64, 85, 70, 89, 94, 92, 111, 91, 78, 73, 100, 70, 81, 75, 81, 75, 92, 113, 81, 77, 78, 86, 81, 85, 81, 88, 83, 85, 105, 88],
          BL 65 [67, 54, 77, 50, 65, 50, 59, 51, 54, 54, 58, 70, 62, 62, 65, 64, 70, 65, 62, 67, 64, 67],
          BL 62 [83, 70, 104, 70, 86, 62, 99, 56, 61, 75, 111, 100, 61, 59, 64, 70, 65, 67],
          BL 73 [54, 62, 65, 70, 96, 59, 58, 100, 75, 89, 72, 75, 70, 80, 70, 72, 67, 73, 78, 97, 70, 69, 78, 81, 70, 72, 77, 77],
          BL 89 [65, 65, 72, 214, 127, 62, 77, 78, 89, 92, 70, 75, 72, 123, 92, 73, 73, 92, 89, 86, 80, 94, 73, 96, 107, 105, 104, 97, 111, 86, 127, 121, 123, 94, 108, 115, 91, 88, 89, 99, 89, 88, 94],
          BL 116 [56, 69, 94, 72, 130, 89, 88, 73, 62, 83, 148, 70, 78, 108, 70, 96, 83, 129, 86, 111, 96, 100, 129, 100, 94, 111, 130, 97, 108, 94, 146, 102, 94, 88, 108, 107, 89, 189, 92, 176, 91, 96, 108, 113, 121, 97, 99, 108, 108, 99, 111, 108, 124, 116, 146, 121, 148, 111, 111, 107, 108, 111, 111, 119, 130, 121, 145, 135, 134],
          BL 62 [73, 62, 64, 56, 77, 67, 127, 75, 61, 59, 64, 70, 69, 91],
          BL 56 [59, 54, 59, 61, 116, 61, 59],
          BL 92 [83, 65, 123, 69, 85, 65, 65, 97, 105, 119, 100, 91, 96, 151, 80, 127, 77, 92, 92, 86, 75, 81, 116, 78, 78, 89, 100, 92, 107, 86, 86, 89, 97, 88, 137, 135, 92, 97, 110, 111, 111, 96],
          BL 61 [65, 67, 59, 59, 62, 73, 59, 88, 62, 70],
          BL 88 [70, 132, 92, 58, 78, 64, 70, 89, 73, 86, 73, 73, 75, 83, 78, 94, 70, 73, 75, 81, 129, 78, 96, 97, 127, 85, 88, 130, 138, 97, 119, 92, 94, 145, 96, 91],
          BL 56 [62, 67, 65],
          BL 69 [127, 105, 62, 65, 64, 73, 78, 65, 65, 78, 80, 73, 67, 73, 73],
          BL 61 [96, 70, 64, 59, 70, 62],
          BL 62 [64, 72, 69, 89, 67, 83],
          BL 64 [58, 59, 62, 64, 62, 67, 65],
          BL 77 [61, 137, 100, 108, 70, 67, 72, 69, 88, 72, 73, 70, 83, 72, 73, 77, 75, 80, 78],
          BL 62 [65, 61, 65]
        ]
      ]
    ]
  ]

private theorem cert_w2 : checkTree 6 1 1 1 treeW2 = true := by decide
private theorem cert_w3 : checkTree 11 2 1 1 treeW3 = true := by decide
private theorem cert_w4 : checkTree 96 3 1 1 treeW4 = true := by decide
private theorem cert_w5 : checkTree 223 4 1 1 treeW5 = true := by decide
private theorem cert_w6 : checkTree 349 5 1 1 treeW6 = true := by decide

/-- `w ≤ 2`: every `n > 1` with `popcount n ≤ 2` drops below `n` in at most `6` steps. -/
theorem collatz_popcount_le_2_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 2 → ∃ t ≤ 6, Collatz.iter t n < n :=
  popcount_stopping_of_checkTree (by decide) cert_w2

/-- `w ≤ 3`: every `n > 1` with `popcount n ≤ 3` drops below `n` in at most `11` steps. -/
theorem collatz_popcount_le_3_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 3 → ∃ t ≤ 11, Collatz.iter t n < n :=
  popcount_stopping_of_checkTree (by decide) cert_w3

/-- `w ≤ 4`: every `n > 1` with `popcount n ≤ 4` drops below `n` in at most `96` steps. -/
theorem collatz_popcount_le_4_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 4 → ∃ t ≤ 96, Collatz.iter t n < n :=
  popcount_stopping_of_checkTree (by decide) cert_w4

/-- `w ≤ 5`: every `n > 1` with `popcount n ≤ 5` drops below `n` in at most `223` steps. -/
theorem collatz_popcount_le_5_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 5 → ∃ t ≤ 223, Collatz.iter t n < n :=
  popcount_stopping_of_checkTree (by decide) cert_w5

/-- **Flagship All-`ℕ` Popcount Stopping-Time Theorem (`w ≤ 6`):**
    Unconditionally for EVERY natural number `n > 1` (all the way to `∞`, zero `RawFloor`)
    with binary Hamming weight `popcount n ≤ 6`, `n` drops strictly below itself in at most
    `349` steps of frozen `Collatz.iter`. -/
theorem collatz_popcount_le_6_finite_stopping_time :
    ∀ n : ℕ, 1 < n → popcount n ≤ 6 → ∃ t ≤ 349, Collatz.iter t n < n :=
  popcount_stopping_of_checkTree (by decide) cert_w6

/-- Reflected checker certifying `∀ t < k, orig ≤ Collatz.iter t cur`. -/
def noDropBefore : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, cur, orig => Nat.ble orig cur && noDropBefore k (Collatz.step cur) orig

theorem noDropBefore_sound {k cur orig : ℕ} (h : noDropBefore k cur orig = true) :
    ∀ t < k, orig ≤ Collatz.iter t cur := by
  induction k generalizing cur with
  | zero =>
    intro t ht; omega
  | succ k ih =>
    simp only [noDropBefore, Bool.and_eq_true, Nat.ble_eq] at h
    intro t ht
    cases t with
    | zero => simpa [Collatz.iter] using h.1
    | succ t =>
      rw [Collatz.iter]
      exact ih h.2 t (by omega)

/-- **Exact Sharpness of Uniform Stopping-Time Bounds (`w = 1..6`):**
    Each uniform bound `T_max(1) = 1`, `T_max(2) = 6`, `T_max(3) = 11`, `T_max(4) = 96`,
    `T_max(5) = 223`, `T_max(6) = 349` is exact and attained by an explicit witness of that
    Hamming weight (`2`, `3`, `7`, `27`, `2^39 + 27`, `2^49 + 2^45 + 27`). -/
theorem stopping_time_bounds_sharp_le_6 :
    (popcount 2 = 1 ∧ (∀ t < 1, 2 ≤ Collatz.iter t 2) ∧ Collatz.iter 1 2 < 2) ∧
    (popcount 3 = 2 ∧ (∀ t < 6, 3 ≤ Collatz.iter t 3) ∧ Collatz.iter 6 3 < 3) ∧
    (popcount 7 = 3 ∧ (∀ t < 11, 7 ≤ Collatz.iter t 7) ∧ Collatz.iter 11 7 < 7) ∧
    (popcount 27 = 4 ∧ (∀ t < 96, 27 ≤ Collatz.iter t 27) ∧ Collatz.iter 96 27 < 27) ∧
    (popcount 549755813915 = 5 ∧ (∀ t < 223, 549755813915 ≤ Collatz.iter t 549755813915) ∧
      Collatz.iter 223 549755813915 < 549755813915) ∧
    (popcount 598134325510171 = 6 ∧ (∀ t < 349, 598134325510171 ≤ Collatz.iter t 598134325510171) ∧
      Collatz.iter 349 598134325510171 < 598134325510171) := by
  refine ⟨⟨by rw [← popcountFuel_eq 3 2 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩,
          ⟨by rw [← popcountFuel_eq 3 3 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩,
          ⟨by rw [← popcountFuel_eq 4 7 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩,
          ⟨by rw [← popcountFuel_eq 6 27 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩,
          ⟨by rw [← popcountFuel_eq 41 549755813915 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩,
          ⟨by rw [← popcountFuel_eq 51 598134325510171 (by decide)]; decide, noDropBefore_sound (by decide), by decide⟩⟩

/-! ## Section 5: Unconditional Cycle & Divergent-Orbit Minimum-Element Hamming-Weight Floors -/

/-- Any `n > 1` whose frozen-`Collatz.iter` orbit never drops below `n` has `popcount n ≥ 7`. -/
theorem collatz_never_drops_popcount_ge_7 {n : ℕ} (h1 : 1 < n)
    (hnever : ∀ t : ℕ, n ≤ Collatz.iter t n) : 7 ≤ popcount n := by
  by_contra hlt
  have hle : popcount n ≤ 6 := by omega
  obtain ⟨t, _, hdrop⟩ := collatz_popcount_le_6_finite_stopping_time n h1 hle
  have := hnever t
  omega

private theorem exists_min_nat {P : ℕ → Prop} (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hk, hPk⟩ := hlt
      exact ih k hk hPk
    · refine ⟨n, hn, fun k hPk => ?_⟩
      by_contra hkn
      exact hlt ⟨k, by omega, hPk⟩

private theorem collatz_iter_one_mem (k : ℕ) :
    Collatz.iter k 1 = 1 ∨ Collatz.iter k 1 = 4 ∨ Collatz.iter k 1 = 2 := by
  have h3 : ∀ m, Collatz.iter (3 * m) 1 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hEq : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [hEq, collatz_iter_add, ih]
      decide
  have hrem : k = 3 * (k / 3) + k % 3 := by omega
  rw [hrem, collatz_iter_add, h3]
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h | h | h
  · rw [h]; left; rfl
  · rw [h]; right; left; decide
  · rw [h]; right; right; decide

private theorem collatz_periodic_mul {p x : ℕ} (hper : Collatz.iter p x = x) (m : ℕ) :
    Collatz.iter (m * p) x = x := by
  induction m with
  | zero => simp [Collatz.iter]
  | succ m ih =>
    have hEq : (m + 1) * p = m * p + p := by ring
    rw [hEq, collatz_iter_add, ih, hper]

/-- A positive periodic point of frozen `Collatz.iter` avoids `1` iff it avoids `{1, 2, 4}`. -/
theorem collatz_periodic_avoids_one_iff {p x : ℕ} (hp : 0 < p) (hper : Collatz.iter p x = x) :
    (∀ k, Collatz.iter k x ≠ 1) ↔ (x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) := by
  constructor
  · intro havoid
    refine ⟨?_, ?_, ?_⟩
    · intro h1; exact havoid 0 (by simpa [Collatz.iter] using h1)
    · intro h2; subst h2; exact havoid 1 (by decide)
    · intro h4; subst h4; exact havoid 2 (by decide)
  · rintro ⟨h1, h2, h4⟩ k hk
    have hmul : k ≤ (k + 1) * p := by
      calc k ≤ k + 1 := by omega
        _ = (k + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (k + 1) * p := Nat.mul_le_mul_left _ hp
    have hback : Collatz.iter ((k + 1) * p - k) 1 = x := by
      calc Collatz.iter ((k + 1) * p - k) 1
          = Collatz.iter ((k + 1) * p - k) (Collatz.iter k x) := by rw [hk]
        _ = Collatz.iter (k + ((k + 1) * p - k)) x := (collatz_iter_add _ _ _).symm
        _ = Collatz.iter ((k + 1) * p) x := by rw [Nat.add_sub_of_le hmul]
        _ = x := collatz_periodic_mul hper (k + 1)
    rcases collatz_iter_one_mem ((k + 1) * p - k) with h | h | h
    · exact h1 (hback.symm.trans h)
    · exact h4 (hback.symm.trans h)
    · exact h2 (hback.symm.trans h)

/-- **Unconditional Nontrivial-Cycle Minimum Hamming-Weight Floor (`≥ 7`):**
    For ANY nontrivial periodic orbit of frozen `Collatz.iter` (`0 < p`, `Collatz.iter p x = x`,
    `0 < x`, and `x ∉ {1, 2, 4}`), its minimum element `x_min` satisfies `1 < x_min`,
    `∀ t, x_min ≤ Collatz.iter t x_min`, and **`7 ≤ popcount x_min`**. -/
theorem collatz_nontrivial_cycle_min_popcount_ge {p x : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hper : Collatz.iter p x = x)
    (hnontriv : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    ∃ k₀, let x_min := Collatz.iter k₀ x
      1 < x_min ∧
      (∀ k, x_min ≤ Collatz.iter k x) ∧
      (∀ t, x_min ≤ Collatz.iter t x_min) ∧
      7 ≤ popcount x_min := by
  have hne : ∃ m, ∃ k, Collatz.iter k x = m := ⟨x, 0, rfl⟩
  obtain ⟨m, ⟨k₀, hk₀⟩, hmin⟩ := exists_min_nat hne
  have hm_pos : 0 < m := hk₀ ▸ collatz_iter_pos k₀ hx
  have havoid : ∀ k, Collatz.iter k x ≠ 1 := (collatz_periodic_avoids_one_iff hp hper).mpr hnontriv
  have hm_ne_one : m ≠ 1 := fun h1 => havoid k₀ (hk₀.trans h1)
  have hm_gt_one : 1 < m := by omega
  have hle_all : ∀ k, m ≤ Collatz.iter k x := fun k => hmin (Collatz.iter k x) ⟨k, rfl⟩
  have hnever : ∀ t, m ≤ Collatz.iter t m := by
    intro t
    calc m ≤ Collatz.iter (k₀ + t) x := hle_all (k₀ + t)
      _ = Collatz.iter t (Collatz.iter k₀ x) := collatz_iter_add k₀ t x
      _ = Collatz.iter t m := by rw [hk₀]
  refine ⟨k₀, ?_⟩
  dsimp only
  rw [hk₀]
  exact ⟨hm_gt_one, hle_all, hnever, collatz_never_drops_popcount_ge_7 hm_gt_one hnever⟩

/-- **Unconditional Divergent-Orbit Minimum Hamming-Weight Floor (`≥ 7`):**
    For ANY positive `n : ℕ` whose frozen-`Collatz.iter` orbit is unbounded
    (`∀ M, ∃ k, M < Collatz.iter k n`), the orbit attains a minimum element `x_min = Collatz.iter k₀ n`
    satisfying `1 < x_min`, `∀ t, x_min ≤ Collatz.iter t x_min`, and **`7 ≤ popcount x_min`**. -/
theorem collatz_divergent_min_popcount_ge {n : ℕ} (hn : 0 < n)
    (hdiv : ∀ M : ℕ, ∃ k : ℕ, M < Collatz.iter k n) :
    ∃ k₀, let x_min := Collatz.iter k₀ n
      1 < x_min ∧
      (∀ k, x_min ≤ Collatz.iter k n) ∧
      (∀ t, x_min ≤ Collatz.iter t x_min) ∧
      7 ≤ popcount x_min := by
  have hne : ∃ m, ∃ k, Collatz.iter k n = m := ⟨n, 0, rfl⟩
  obtain ⟨m, ⟨k₀, hk₀⟩, hmin⟩ := exists_min_nat hne
  have hm_pos : 0 < m := hk₀ ▸ collatz_iter_pos k₀ hn
  have hm_ne_one : m ≠ 1 := by
    intro h1
    -- If Collatz.iter k₀ n = 1, then all later iterates lie in {1, 2, 4}, contradicting unboundedness.
    -- Compute maximum over the finite prefix k < k₀ to contradict hdiv.
    have hpref : ∀ B, ∃ M, ∀ j < B, Collatz.iter j n ≤ M := by
      intro B
      induction B with
      | zero => exact ⟨0, fun j hj => by omega⟩
      | succ B ih =>
        obtain ⟨M, hM⟩ := ih
        refine ⟨max M (Collatz.iter B n), fun j hj => ?_⟩
        by_cases hjb : j < B
        · exact le_trans (hM j hjb) (le_max_left _ _)
        · have hjEq : j = B := by omega
          subst hjEq
          exact le_max_right _ _
    obtain ⟨M₀, hM₀⟩ := hpref k₀
    obtain ⟨k, hk⟩ := hdiv (max M₀ 4)
    by_cases hlt : k < k₀
    · have := hM₀ k hlt
      omega
    · have hkEq : k = k₀ + (k - k₀) := by omega
      rw [hkEq, collatz_iter_add, hk₀, h1] at hk
      rcases collatz_iter_one_mem (k - k₀) with h | h | h <;> omega
  have hm_gt_one : 1 < m := by omega
  have hle_all : ∀ k, m ≤ Collatz.iter k n := fun k => hmin (Collatz.iter k n) ⟨k, rfl⟩
  have hnever : ∀ t, m ≤ Collatz.iter t m := by
    intro t
    calc m ≤ Collatz.iter (k₀ + t) n := hle_all (k₀ + t)
      _ = Collatz.iter t (Collatz.iter k₀ n) := collatz_iter_add k₀ t n
      _ = Collatz.iter t m := by rw [hk₀]
  refine ⟨k₀, ?_⟩
  dsimp only
  rw [hk₀]
  exact ⟨hm_gt_one, hle_all, hnever, collatz_never_drops_popcount_ge_7 hm_gt_one hnever⟩

/-! ## Section 6: Closed-Form Infinite Parametric Families & Mersenne (`2^m - 1`) Contrast -/

/-- Exact closed-form stopping law for `2^a + 1` (`∀ a ≥ 2`, `3` steps). -/
theorem collatz_pow2_add_1_closed_form {a : ℕ} (ha : 2 ≤ a) :
    Collatz.iter 3 (2 ^ a + 1) = 3 * 2 ^ (a - 2) + 1 ∧
    Collatz.iter 3 (2 ^ a + 1) < 2 ^ a + 1 := by
  have h := stopping_time_lift_add_pow2 (S := 2) (r := 1) ha (by decide) (by decide)
  have hK : terrasOddCount 2 1 = 1 := by decide
  have hy : Collatz.iter 3 1 = 1 := by decide
  simpa [hK, hy] using h

/-- Exact closed-form stopping law for `2^a + 3` (`∀ a ≥ 4`, `6` steps). -/
theorem collatz_pow2_add_3_closed_form {a : ℕ} (ha : 4 ≤ a) :
    Collatz.iter 6 (2 ^ a + 3) = 9 * 2 ^ (a - 4) + 2 ∧
    Collatz.iter 6 (2 ^ a + 3) < 2 ^ a + 3 := by
  have h := stopping_time_lift_add_pow2 (S := 4) (r := 3) ha (by decide) (by decide)
  have hK : terrasOddCount 4 3 = 2 := by decide
  have hy : Collatz.iter 6 3 = 2 := by decide
  simpa [hK, hy] using h

/-- Exact closed-form stopping law for `2^a + 7` (`∀ a ≥ 7`, `11` steps). -/
theorem collatz_pow2_add_7_closed_form {a : ℕ} (ha : 7 ≤ a) :
    Collatz.iter 11 (2 ^ a + 7) = 81 * 2 ^ (a - 7) + 5 ∧
    Collatz.iter 11 (2 ^ a + 7) < 2 ^ a + 7 := by
  have h := stopping_time_lift_add_pow2 (S := 7) (r := 7) ha (by decide) (by decide)
  have hK : terrasOddCount 7 7 = 4 := by decide
  have hy : Collatz.iter 11 7 = 5 := by decide
  simpa [hK, hy] using h

/-- Exact closed-form stopping law for `2^a + 11` (`∀ a ≥ 5`, `8` steps). -/
theorem collatz_pow2_add_11_closed_form {a : ℕ} (ha : 5 ≤ a) :
    Collatz.iter 8 (2 ^ a + 11) = 27 * 2 ^ (a - 5) + 10 ∧
    Collatz.iter 8 (2 ^ a + 11) < 2 ^ a + 11 := by
  have h := stopping_time_lift_add_pow2 (S := 5) (r := 11) ha (by decide) (by decide)
  have hK : terrasOddCount 5 11 = 3 := by decide
  have hy : Collatz.iter 8 11 = 10 := by decide
  simpa [hK, hy] using h

/-- Exact closed-form stopping law for `2^a + 27` (`∀ a ≥ 59`, `96` steps). -/
theorem collatz_pow2_add_27_closed_form {a : ℕ} (ha : 59 ≤ a) :
    Collatz.iter 96 (2 ^ a + 27) = 3 ^ 37 * 2 ^ (a - 59) + 23 ∧
    Collatz.iter 96 (2 ^ a + 27) < 2 ^ a + 27 := by
  have h := stopping_time_lift_add_pow2 (S := 59) (r := 27) ha (by decide) (by decide)
  have hK : terrasOddCount 59 27 = 37 := by decide
  have hy : Collatz.iter 96 27 = 23 := by decide
  simpa [hK, hy] using h

/-- Exact Terras glide formula on Mersenne-like numbers `c * 2^k - 1` (`c ≥ 1`). -/
private theorem mersenne_terras_exact (k : ℕ) :
    ∀ c : ℕ, 0 < c →
      terrasIter k (c * 2 ^ k - 1) = c * 3 ^ k - 1 ∧
      terrasOddCount k (c * 2 ^ k - 1) = k := by
  induction k with
  | zero =>
    intro c _
    simp [terrasIter, terrasOddCount]
  | succ k ih =>
    intro c hc
    have hpow_pos : 1 ≤ c * 2 ^ k := Nat.mul_pos hc (Nat.pos_of_ne_zero (by positivity))
    have hodd : (c * 2 ^ (k + 1) - 1) % 2 = 1 := by
      have hp : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by ring
      omega
    have hstep : terrasStep (c * 2 ^ (k + 1) - 1) = (3 * c) * 2 ^ k - 1 := by
      unfold terrasStep
      have hne : (c * 2 ^ (k + 1) - 1) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hp : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by ring
      have hp3 : 3 * c * 2 ^ k = 3 * (c * 2 ^ k) := by ring
      rw [hp, hp3]
      omega
    unfold terrasIter terrasOddCount
    have hne : (c * 2 ^ (k + 1) - 1) % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, hstep]
    obtain ⟨hI, hK⟩ := ih (3 * c) (by omega)
    refine ⟨?_, by omega⟩
    rw [hI]
    have hring : 3 * c * 3 ^ k = c * 3 ^ (k + 1) := by ring
    rw [hring]

/-- **Mersenne (`2^m - 1`, `popcount = m`, zero `0`-bits) Unbounded Stopping-Time Contrast:**
    For every `m ≥ 1`:
    1. `popcount (2^m - 1) = m`,
    2. `Collatz.iter (2 * m) (2^m - 1) = 3^m - 1`,
    3. `∀ t ≤ 2 * m, 2^m - 1 ≤ Collatz.iter t (2^m - 1)` (hence the stopping time of `2^m - 1`
       exceeds `2 * m` and diverges to `∞` as `m → ∞`). -/
theorem mersenne_popcount_and_stopping_lower_bound (m : ℕ) :
    popcount (2 ^ m - 1) = m ∧
    Collatz.iter (2 * m) (2 ^ m - 1) = 3 ^ m - 1 ∧
    ∀ t ≤ 2 * m, 2 ^ m - 1 ≤ Collatz.iter t (2 ^ m - 1) := by
  have heven_step : ∀ k ≤ m, Collatz.iter (2 * k) (2 ^ m - 1) = 3 ^ k * 2 ^ (m - k) - 1 := by
    intro k hk
    have hsplit : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    obtain ⟨hI, hK⟩ := mersenne_terras_exact k (2 ^ (m - k)) (Nat.pos_of_ne_zero (by positivity))
    have hiter := collatz_iter_terras k (2 ^ (m - k) * 2 ^ k - 1)
    rw [hK, hI] at hiter
    have h2k : k + k = 2 * k := by omega
    rw [h2k, ← hsplit] at hiter
    rw [hiter, Nat.mul_comm]
  refine ⟨popcount_pow2_sub_one m, ?_, ?_⟩
  · have h := heven_step m le_rfl
    simpa using h
  · intro t ht
    rcases Nat.mod_two_eq_zero_or_one t with hev | hodd
    · let k := t / 2
      have hk : k ≤ m := by omega
      have htEq : t = 2 * k := by omega
      rw [htEq, heven_step k hk]
      have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      have hmul : 2 ^ m ≤ 3 ^ k * 2 ^ (m - k) := by
        calc 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
          _ ≤ 3 ^ k * 2 ^ (m - k) := Nat.mul_le_mul_right _ hpow
      omega
    · let k := t / 2
      have hk : k < m := by omega
      have htEq : t = 2 * k + 1 := by omega
      rw [htEq, collatz_iter_add, heven_step k (by omega)]
      have hmk_pos : 1 ≤ m - k := by omega
      have h2mk : 2 ∣ 2 ^ (m - k) := by
        have hEq : m - k = (m - k - 1) + 1 := by omega
        rw [hEq, Nat.pow_succ]
        exact ⟨2 ^ (m - k - 1), by ring⟩
      have hpos : 1 ≤ 3 ^ k * 2 ^ (m - k) :=
        Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))
      have hodd_val : (3 ^ k * 2 ^ (m - k) - 1) % 2 = 1 := by
        rcases h2mk with ⟨d, hd⟩
        have hmul2 : 3 ^ k * 2 ^ (m - k) = 2 * (3 ^ k * d) := by rw [hd]; ring
        rw [hmul2]
        have h2pos : 1 ≤ 2 * (3 ^ k * d) := by rw [← hmul2]; exact hpos
        omega
      have h1 : Collatz.iter 1 (3 ^ k * 2 ^ (m - k) - 1) =
          3 * (3 ^ k * 2 ^ (m - k) - 1) + 1 := by
        simp [Collatz.iter, Collatz.step, hodd_val]
      rw [h1]
      have hpow : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
      have hmul : 2 ^ m ≤ 3 ^ k * 2 ^ (m - k) := by
        calc 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          _ ≤ 3 ^ k * 2 ^ (m - k) := Nat.mul_le_mul_right _ hpow
      omega

/-! ## Section 7: Sharp Control-Map Separation (`3n + 1` vs `3n - 1` and `5n + 1`) at `popcount = 2` -/

/-- One step of the `3n - 1` control map on `ℕ`. -/
def stepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k`-fold iteration of `stepMinus`. -/
def iterMinus : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterMinus k (stepMinus n)

/-- One step of the `5n + 1` control map on `ℕ`. -/
def stepFive (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

/-- `k`-fold iteration of `stepFive`. -/
def iterFive : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterFive k (stepFive n)

private theorem iterMinus_add (a b n : ℕ) :
    iterMinus (a + b) n = iterMinus b (iterMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterMinus]
  | succ a ih =>
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq, iterMinus, ih, iterMinus]

private theorem iterFive_add (a b n : ℕ) :
    iterFive (a + b) n = iterFive b (iterFive a n) := by
  induction a generalizing n with
  | zero => simp [iterFive]
  | succ a ih =>
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [hEq, iterFive, ih, iterFive]

private theorem periodic_lower_bound {it : ℕ → ℕ → ℕ}
    (hzero : ∀ n, it 0 n = n)
    (hadd : ∀ a b n, it (a + b) n = it b (it a n))
    {p x : ℕ} (hp : 0 < p) (hper : it p x = x)
    (hrem : ∀ r < p, x ≤ it r x) :
    ∀ t : ℕ, x ≤ it t x := by
  have hmul : ∀ m, it (m * p) x = x := by
    intro m
    induction m with
    | zero => simpa using hzero x
    | succ m ih =>
      have hEq : (m + 1) * p = m * p + p := by ring
      rw [hEq, hadd, ih, hper]
  intro t
  have ht : t = (t / p) * p + t % p := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod t p).symm
  rw [ht, hadd, hmul]
  exact hrem (t % p) (Nat.mod_lt t hp)

private def noDropBeforeGen (stepFn : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, cur, orig => Nat.ble orig cur && noDropBeforeGen stepFn k (stepFn cur) orig

private theorem noDropBeforeGen_minus_sound {k cur orig : ℕ}
    (h : noDropBeforeGen stepMinus k cur orig = true) :
    ∀ t < k, orig ≤ iterMinus t cur := by
  induction k generalizing cur with
  | zero => intro t ht; omega
  | succ k ih =>
    simp only [noDropBeforeGen, Bool.and_eq_true, Nat.ble_eq] at h
    intro t ht
    cases t with
    | zero => simpa [iterMinus] using h.1
    | succ t =>
      rw [iterMinus]
      exact ih h.2 t (by omega)

private theorem noDropBeforeGen_five_sound {k cur orig : ℕ}
    (h : noDropBeforeGen stepFive k cur orig = true) :
    ∀ t < k, orig ≤ iterFive t cur := by
  induction k generalizing cur with
  | zero => intro t ht; omega
  | succ k ih =>
    simp only [noDropBeforeGen, Bool.and_eq_true, Nat.ble_eq] at h
    intro t ht
    cases t with
    | zero => simpa [iterFive] using h.1
    | succ t =>
      rw [iterFive]
      exact ih h.2 t (by omega)

theorem iterMinus_five_ge : ∀ t : ℕ, 5 ≤ iterMinus t 5 :=
  periodic_lower_bound (fun _ => rfl) iterMinus_add (p := 5) (by decide) (by decide)
    (noDropBeforeGen_minus_sound (by decide))

theorem iterMinus_seventeen_ge : ∀ t : ℕ, 17 ≤ iterMinus t 17 :=
  periodic_lower_bound (fun _ => rfl) iterMinus_add (p := 18) (by decide) (by decide)
    (noDropBeforeGen_minus_sound (by decide))

theorem iterFive_seventeen_ge : ∀ t : ℕ, 17 ≤ iterFive t 17 :=
  periodic_lower_bound (fun _ => rfl) iterFive_add (p := 10) (by decide) (by decide)
    (noDropBeforeGen_five_sound (by decide))

theorem iterFive_thirteen_ge : ∀ t : ℕ, 13 ≤ iterFive t 13 :=
  periodic_lower_bound (fun _ => rfl) iterFive_add (p := 10) (by decide) (by decide)
    (noDropBeforeGen_five_sound (by decide))

/-- **Sharp `popcount = 2` Control-Map Separation (`3n + 1` vs `3n - 1` and `5n + 1`):**
    * On frozen `Collatz.iter` (`3n + 1`), EVERY `n > 1` with `popcount n ≤ 6` (in particular every
      `n > 1` with `popcount n = 2`) has a finite stopping time (`≤ 6` for `popcount = 2`,
      `≤ 349` for `popcount ≤ 6`).
    * On `3n - 1`, `5` and `17` already have `popcount = 2` yet NEVER drop below themselves.
    * On `5n + 1`, `17` (`popcount = 2`) and `13` (`popcount = 3`) NEVER drop below themselves. -/
theorem popcount_two_separates_3n1_from_3n_minus_1_and_5n_plus_1 :
    (∀ n : ℕ, 1 < n → popcount n = 2 → ∃ t ≤ 6, Collatz.iter t n < n) ∧
    (∀ n : ℕ, 1 < n → popcount n ≤ 6 → ∃ t ≤ 349, Collatz.iter t n < n) ∧
    (popcount 5 = 2 ∧ (∀ t, 5 ≤ iterMinus t 5) ∧
      popcount 17 = 2 ∧ (∀ t, 17 ≤ iterMinus t 17)) ∧
    (popcount 17 = 2 ∧ (∀ t, 17 ≤ iterFive t 17) ∧
      popcount 13 = 3 ∧ (∀ t, 13 ≤ iterFive t 13)) := by
  refine ⟨fun n h1 hp => collatz_popcount_le_2_finite_stopping_time n h1 (by omega),
          collatz_popcount_le_6_finite_stopping_time,
          ⟨by rw [← popcountFuel_eq 4 5 (by decide)]; decide, iterMinus_five_ge,
           by rw [← popcountFuel_eq 6 17 (by decide)]; decide, iterMinus_seventeen_ge⟩,
          ⟨by rw [← popcountFuel_eq 6 17 (by decide)]; decide, iterFive_seventeen_ge,
           by rw [← popcountFuel_eq 5 13 (by decide)]; decide, iterFive_thirteen_ge⟩⟩

/-! ## Section 8: Honest Epistemic Walls (`wave23d_honest_walls`) -/

/-- **Honest Wall 1:** `Collatz.Conjecture` is equivalent to finite stopping time across ALL
    binary Hamming weights `w : ℕ`. -/
theorem finite_stopping_time_all_iff_collatz :
    Collatz.Conjecture ↔
      ∀ w : ℕ, ∀ n : ℕ, 1 < n → popcount n = w → HasFiniteStoppingTime n := by
  constructor
  · intro hconj w n h1 _
    obtain ⟨k, hk⟩ := hconj n (by omega)
    exact ⟨k, by omega⟩
  · intro hstop n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h1 : n = 1
      · subst h1; exact ⟨0, rfl⟩
      · have hgt : 1 < n := by omega
        obtain ⟨t, ht⟩ := hstop (popcount n) n hgt rfl
        have hpos : 0 < Collatz.iter t n := collatz_iter_pos t hn
        obtain ⟨k, hk⟩ := ih (Collatz.iter t n) ht hpos
        refine ⟨t + k, ?_⟩
        rw [collatz_iter_add, hk]

/-- **Honest Wall 2a:** A stopping-time drop can strictly increase `popcount`: for every `a ≥ 3`,
    `n = 2^a + 1` has `popcount n = 2`, drops in `3` steps to `3 * 2^(a - 2) + 1 < n`, and
    its dropped value has `popcount = 3 > 2`. -/
theorem popcount_can_increase_on_drop {a : ℕ} (ha : 3 ≤ a) :
    popcount (2 ^ a + 1) = 2 ∧
    Collatz.iter 3 (2 ^ a + 1) < 2 ^ a + 1 ∧
    popcount (Collatz.iter 3 (2 ^ a + 1)) = 3 := by
  obtain ⟨hEq, hlt⟩ := collatz_pow2_add_1_closed_form (by omega : 2 ≤ a)
  have h1lt : 1 < 2 ^ a := by
    have : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  have hpop_in : popcount (2 ^ a + 1) = 2 := by
    rw [popcount_add_pow2_of_lt h1lt, popcount_one]
  have hpop_out : popcount (3 * 2 ^ (a - 2) + 1) = 3 := by
    have h1lt' : 1 < 2 ^ (a - 2) := by
      have : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [popcount_add_mul_pow2_of_lt h1lt']
    have h3 : popcount 3 = 2 := by rw [← popcountFuel_eq 3 3 (by decide)]; decide
    rw [h3, popcount_one]
  exact ⟨hpop_in, hlt, by rw [hEq, hpop_out]⟩

/-- **Honest Wall 2b:** A single stopping-time drop from `popcount = 5 ≤ 6` can jump far outside
    the certified `popcount ≤ 6` band: for every `a ≥ 64`, `2^a + 27` has `popcount = 5`, drops
    in `96` steps to `3^37 * 2^(a - 59) + 23`, and its dropped value has `popcount = 38`. -/
theorem popcount_can_increase_above_six_on_drop {a : ℕ} (ha : 64 ≤ a) :
    popcount (2 ^ a + 27) = 5 ∧
    Collatz.iter 96 (2 ^ a + 27) < 2 ^ a + 27 ∧
    popcount (Collatz.iter 96 (2 ^ a + 27)) = 38 := by
  obtain ⟨hEq, hlt⟩ := collatz_pow2_add_27_closed_form (by omega : 59 ≤ a)
  have h27lt : 27 < 2 ^ a := by
    have : 2 ^ 5 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpop_in : popcount (2 ^ a + 27) = 5 := by
    rw [popcount_add_pow2_of_lt h27lt]
    have h27 : popcount 27 = 4 := by rw [← popcountFuel_eq 6 27 (by decide)]; decide
    omega
  have h23lt : 23 < 2 ^ (a - 59) := by
    have : 2 ^ 5 ≤ 2 ^ (a - 59) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpop_out : popcount (3 ^ 37 * 2 ^ (a - 59) + 23) = 38 := by
    rw [popcount_add_mul_pow2_of_lt h23lt]
    have h37 : popcount (3 ^ 37) = 34 := by rw [← popcountFuel_eq 60 (3 ^ 37) (by decide)]; decide
    have h23 : popcount 23 = 4 := by rw [← popcountFuel_eq 6 23 (by decide)]; decide
    omega
  exact ⟨hpop_in, hlt, by rw [hEq, hpop_out]⟩

/-- **Master Honest Epistemic Walls Theorem (`wave23d_honest_walls`):**
    Bundles:
    1. Exact equivalence of all-weight finite stopping time with `Collatz.Conjecture`,
    2. Strict popcount increase on stopping-time drop (`2 → 3` for all `2^a + 1`, `a ≥ 3`),
    3. Escape from the certified `popcount ≤ 6` region in a single drop (`5 → 38` for all
       `2^a + 27`, `a ≥ 64`),
    4. Unbounded stopping times as `popcount = m → ∞` along the Mersenne family `2^m - 1`. -/
theorem wave23d_honest_walls :
    (Collatz.Conjecture ↔
      ∀ w : ℕ, ∀ n : ℕ, 1 < n → popcount n = w → HasFiniteStoppingTime n) ∧
    (∀ a ≥ 3, popcount (2 ^ a + 1) = 2 ∧
      Collatz.iter 3 (2 ^ a + 1) < 2 ^ a + 1 ∧
      popcount (Collatz.iter 3 (2 ^ a + 1)) = 3) ∧
    (∀ a ≥ 64, popcount (2 ^ a + 27) = 5 ∧
      Collatz.iter 96 (2 ^ a + 27) < 2 ^ a + 27 ∧
      popcount (Collatz.iter 96 (2 ^ a + 27)) = 38) ∧
    (∀ m ≥ 1, popcount (2 ^ m - 1) = m ∧
      ∀ t ≤ 2 * m, 2 ^ m - 1 ≤ Collatz.iter t (2 ^ m - 1)) := by
  refine ⟨finite_stopping_time_all_iff_collatz,
          fun a ha => popcount_can_increase_on_drop ha,
          fun a ha => popcount_can_increase_above_six_on_drop ha,
          fun m _ => ?_⟩
  obtain ⟨hp, _, hlb⟩ := mersenne_popcount_and_stopping_lower_bound m
  exact ⟨hp, hlb⟩

/-! ## Section 9: Complete Public-Theorem Axiom Audit -/

#print axioms popcount_zero
#print axioms popcount_one
#print axioms popcount_eq_zero_iff
#print axioms popcount_pos_of_pos
#print axioms popcount_two_mul
#print axioms popcount_two_mul_add_one
#print axioms popcount_mul_pow2
#print axioms popcount_pow2
#print axioms popcount_add_mul_pow2_of_lt
#print axioms popcount_add_pow2_of_lt
#print axioms popcount_pow2_sub_one
#print axioms popcountFuel_eq
#print axioms bitLen_zero
#print axioms bitLen_one
#print axioms bitLen_two_mul_add_bit
#print axioms lt_two_pow_bitLen
#print axioms two_pow_bitLen_sub_one_le
#print axioms bitLen_le_of_lt_two_pow
#print axioms bitLen_add_pow2_of_lt
#print axioms odd_popcount_one_eq_one
#print axioms exists_low_bit_decomp
#print axioms exists_top_bit_decomp
#print axioms collatz_iter_add
#print axioms collatz_step_pos
#print axioms collatz_iter_pos
#print axioms collatz_iter_even_drop
#print axioms collatz_iter_terras
#print axioms terras_add_mul_pow2
#print axioms collatz_iter_add_mul_pow2
#print axioms stopping_time_lift_mul_pow2
#print axioms stopping_time_lift_add_pow2
#print axioms stopping_time_lift_of_dropsInSteps
#print axioms LiftCovered.drops
#print axioms LiftCovered.add_pow2
#print axioms popcount_tree_reduction
#print axioms terrasRun_eq
#print axioms checkLeaf_sound
#print axioms checkLift_sound
#print axioms checkListIndexed_sound
#print axioms checkTree_sound
#print axioms popcount_stopping_of_checkTree
#print axioms collatz_popcount_le_1_finite_stopping_time
#print axioms collatz_popcount_le_2_finite_stopping_time
#print axioms collatz_popcount_le_3_finite_stopping_time
#print axioms collatz_popcount_le_4_finite_stopping_time
#print axioms collatz_popcount_le_5_finite_stopping_time
#print axioms collatz_popcount_le_6_finite_stopping_time
#print axioms noDropBefore_sound
#print axioms stopping_time_bounds_sharp_le_6
#print axioms collatz_never_drops_popcount_ge_7
#print axioms collatz_periodic_avoids_one_iff
#print axioms collatz_nontrivial_cycle_min_popcount_ge
#print axioms collatz_divergent_min_popcount_ge
#print axioms collatz_pow2_add_1_closed_form
#print axioms collatz_pow2_add_3_closed_form
#print axioms collatz_pow2_add_7_closed_form
#print axioms collatz_pow2_add_11_closed_form
#print axioms collatz_pow2_add_27_closed_form
#print axioms mersenne_popcount_and_stopping_lower_bound
#print axioms iterMinus_five_ge
#print axioms iterMinus_seventeen_ge
#print axioms iterFive_seventeen_ge
#print axioms iterFive_thirteen_ge
#print axioms popcount_two_separates_3n1_from_3n_minus_1_and_5n_plus_1
#print axioms finite_stopping_time_all_iff_collatz
#print axioms popcount_can_increase_on_drop
#print axioms popcount_can_increase_above_six_on_drop
#print axioms wave23d_honest_walls

end Collatz.Wave23.HammingWeightStoppingAndBranching
