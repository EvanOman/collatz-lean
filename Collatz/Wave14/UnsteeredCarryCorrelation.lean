import Collatz.Wave13.CarryAutomatonAndDriftForcing
import Collatz.Statement

/-!
# Wave 14F: Unsteered Post-Horizon Carry Correlation, Sparse-Binary Carry Isolation,
# Zero-Run Decoupling & Exact Carry-Drift Bounds (> 2^71)

This module formalizes Pillars 1 and 3 of Wave 14F on top of Wave 13F's shortcut Collatz
machinery (`T = Tg 3 2`, `Tg 3 1` for `3n - 1`, `Tg 5 3` for `5n + 1`, `oddCount`, `shadow`,
`post_horizon_streak_iff`, `post_horizon_word_class`).

## Architecture

* **Section 1 (Binary bits, Hamming weight, zero-runs & carry indicator):**
  `bit`, `popcount`, `HasZeroRun`, `carryAt`, `sparseSum`, `WellSeparated`, and the exact
  characterization `hasZeroRun_iff_decomp : HasZeroRun n a g ↔ ∃ q u, u < 2^a ∧ n = 2^(a+g)*q + u`.
* **Section 2 (Pillar 1 — Exact sparse-binary & block-separated carry isolation):**
  Rational gap thresholds (`three_pow_le_two_pow_of_17_27`, `three_pow_le_two_pow_of_41_65`,
  `three_pow_lt_two_pow_of_le`), `block_no_carry_general`, `block_carry_isolation_general`,
  `block_carry_isolation`, exact bitwise decoupling (`block_bit_decoupling_lo`,
  `block_bit_decoupling_hi`), exact block-additive Hamming weight (`popcount_block_isolated`,
  `popcount_horizon_block_isolated`), and iterated `w`-block sparse isolation
  (`sparse_mul_popcount`, `sparse_horizon_popcount`, `sparse_horizon_no_carry_at_gap`).
* **Section 3 (Pillar 1 — Post-horizon valuation bounds & carry-free crash vs. long carry chain):**
  `v2_add_two_pow_mul_eq`, `v2_add_two_pow_mul_cancel`, `sparse_block_post_horizon_streak_exact`
  (when `K ≥ 1` and `3^K ≤ 2^g`, the high block `q` is 100% causally invisible to the entire
  post-horizon odd streak `v₂(H + 1) < a + g`), `low_zero_gap_post_horizon_streak_cap`,
  `low_zero_gap_long_chain_iff` (exact crash vs. carry-chain dichotomy), and
  `sparse_immediate_halvings` (carry-free post-horizon crash).
* **Section 4 (Pillar 3 — Zero-run decoupling, LTE for `3^K ± 1`, sharpness & algebraic families):**
  Self-contained exact LTE (`v2_three_pow_sub_one_odd`, `v2_three_pow_add_one_even`,
  `v2_three_pow_add_one_odd`, `v2_three_pow_sub_one_even`, `v2_three_pow_sub_one_even_full`),
  zero-run carry-cap & decoupling (`zeroRun_initial_streak_cap`, `zeroRun_mersenne_sharp`,
  `zeroRun_window_parity_decoupled`, `zeroRun_window_oddCount_decoupled`,
  `zeroRun_window_streak_bound`), sharpness on `3^K - 1` and `3^K - 2`, and exact algebraic
  laws for Pillar 2's families (`two_pow_mul_three_pow_sub_one_coalesces`,
  `two_pow_add_two_pow_sub_one_horizon`, `two_pow_add_two_pow_sub_one_crash_odd`,
  `two_pow_add_two_pow_sub_one_crash_even`, `two_pow_sub_two_pow_sub_one_horizon`,
  `two_pow_sub_two_pow_sub_one_crash`, `three_pow_add_two_pow_streak_bound`,
  `three_pow_sub_two_pow_streak_bound`, `half_three_pow_sub_one_odd_streak`,
  `half_three_pow_sub_one_even_crash`).
* **Section 5 (Pillar 3 — Post-horizon carry-bias equidistribution & `3n±1`/`5n+1` controls):**
  `odd_mul_add_mod_bijection`, `post_horizon_residue_card`, `post_horizon_parity_zero_bias`,
  `post_horizon_exact_streak_card`, the exact binary carry-bit distribution law
  `carry_add_exact_count` (`#{m < 2^j M : carryAt j (p^K m) r = 1} = (r % 2^j) * M`),
  `carry_zero_when_divisible`, and `controls_post_horizon_zero_bias`.
* **Section 6 (Kernel-checked `> 2^71` witnesses via `decide +kernel`):**
  `worked_cosparse_record` (`2^78 - 2^73 - 1`, `0.6333/bit` peak gain),
  `worked_beam_gain_record` (`3603960565806965719039`, `0.6722/bit` peak gain),
  `worked_beam_glide_record` (`2403166474460333080575`, `8.067/bit` glide), and
  `worked_near_pow3_record` (`3^48 - 2`, 77 bits).

Nothing here proves or refutes `Collatz.Conjecture`.
-/

namespace Collatz.Wave14F

open Collatz.Wave10.BaseSix
open Collatz.Wave13F

/-! ## 0. Private 2-adic valuation helpers (zero deprecations, zero warnings) -/

private theorem v2_pow_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private theorem v2_pow_succ_not_dvd {n : ℕ} (hn : 0 < n) :
    ¬ 2 ^ (padicValNat 2 n + 1) ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_succ_multiplicity_not_dvd (by omega)

private theorem le_v2_of_dvd {k n : ℕ} (hn : 0 < n) (h : 2 ^ k ∣ n) : k ≤ padicValNat 2 n := by
  by_contra hlt
  push Not at hlt
  exact v2_pow_succ_not_dvd hn ((Nat.pow_dvd_pow 2 hlt).trans h)

private theorem v2_lt_of_not_dvd {k n : ℕ} (h : ¬ 2 ^ k ∣ n) : padicValNat 2 n < k := by
  by_contra hge
  push Not at hge
  exact h ((Nat.pow_dvd_pow 2 hge).trans (v2_pow_dvd n))

private theorem v2_eq_of_dvd_not_dvd {k n : ℕ} (hn : 0 < n)
    (h1 : 2 ^ k ∣ n) (h2 : ¬ 2 ^ (k + 1) ∣ n) : padicValNat 2 n = k := by
  have hge := le_v2_of_dvd hn h1
  have hlt := v2_lt_of_not_dvd h2
  omega

private theorem v2_two_pow (a : ℕ) : padicValNat 2 (2 ^ a) = a := by
  refine v2_eq_of_dvd_not_dvd (by positivity) (dvd_refl _) ?_
  intro h
  have hle := Nat.le_of_dvd (by positivity) h
  rw [pow_succ] at hle
  have : 0 < 2 ^ a := by positivity
  omega

private theorem v2_of_odd {n : ℕ} (h : n % 2 = 1) : padicValNat 2 n = 0 := by
  refine v2_eq_of_dvd_not_dvd (by omega) (by simp) ?_
  simp only [Nat.zero_add, pow_one]
  omega

private theorem v2_mul_two {n : ℕ} (hn : 0 < n) : padicValNat 2 (2 * n) = 1 + padicValNat 2 n := by
  set v := padicValNat 2 n
  refine v2_eq_of_dvd_not_dvd (by omega) ?_ ?_
  · rw [show 1 + v = v + 1 by omega, pow_succ']
    exact mul_dvd_mul_left 2 (v2_pow_dvd n)
  · intro h
    rw [show 1 + v + 1 = (v + 1) + 1 by omega, pow_succ'] at h
    exact v2_pow_succ_not_dvd hn ((mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h)

private theorem v2_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  set va := padicValNat 2 a
  set vb := padicValNat 2 b
  obtain ⟨ua, hua⟩ := v2_pow_dvd a
  obtain ⟨ub, hub⟩ := v2_pow_dvd b
  have hua_odd : ua % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ ua := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := h2
    have hdv : 2 ^ (va + 1) ∣ a := ⟨k, by
      calc a = 2 ^ va * ua := hua
        _ = 2 ^ va * (2 * k) := by rw [hk]
        _ = 2 ^ (va + 1) * k := by rw [pow_succ]; ring⟩
    exact v2_pow_succ_not_dvd ha hdv
  have hub_odd : ub % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ ub := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨k, hk⟩ := h2
    have hdv : 2 ^ (vb + 1) ∣ b := ⟨k, by
      calc b = 2 ^ vb * ub := hub
        _ = 2 ^ vb * (2 * k) := by rw [hk]
        _ = 2 ^ (vb + 1) * k := by rw [pow_succ]; ring⟩
    exact v2_pow_succ_not_dvd hb hdv
  have hprod : a * b = 2 ^ (va + vb) * (ua * ub) := by
    rw [hua, hub, pow_add]; ring
  have hodd_prod : (ua * ub) % 2 = 1 := by
    rw [Nat.mul_mod, hua_odd, hub_odd]
  refine v2_eq_of_dvd_not_dvd (Nat.mul_pos ha hb) ⟨ua * ub, hprod⟩ ?_
  intro h
  rw [hprod, pow_succ] at h
  have h2 : 2 ∣ ua * ub := by
    obtain ⟨k, hk⟩ := h
    have hpos : 0 < 2 ^ (va + vb) := by positivity
    refine ⟨k, ?_⟩
    have : 2 ^ (va + vb) * (ua * ub) = 2 ^ (va + vb) * (2 * k) := by rw [hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  omega

/-! ## 1. Binary bits, Hamming weight, zero-runs, and carry indicator -/

/-- The `i`-th binary bit of `n` (little-endian). -/
def bit (n i : ℕ) : ℕ := (n / 2 ^ i) % 2

/-- Binary Hamming weight (number of `1`-bits in the binary expansion of `n`). -/
def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- `n` has a binary run of `g` consecutive zero bits starting at bit position `a`. -/
def HasZeroRun (n a g : ℕ) : Prop := ∀ i < g, bit n (a + i) = 0

/-- Binary carry bit out of position `j - 1` when adding `x` and `y`. -/
def carryAt (j x y : ℕ) : ℕ := (x % 2 ^ j + y % 2 ^ j) / 2 ^ j

/-- Sum of powers of `2` for a list of bit positions. -/
def sparseSum : List ℕ → ℕ
  | [] => 0
  | e :: es => 2 ^ e + sparseSum es

/-- Ascending list of bit positions starting at `≥ lo` with consecutive gaps `≥ g`. -/
def WellSeparated (g : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, e :: es => lo ≤ e ∧ WellSeparated g (e + g) es

theorem bit_lt_two (n i : ℕ) : bit n i < 2 := Nat.mod_lt _ (by norm_num)

theorem bit_add_mul_two_pow_lo (G q x i : ℕ) (hi : i < G) :
    bit (2 ^ G * q + x) i = bit x i := by
  unfold bit
  have h1 : 2 ^ G = 2 ^ i * 2 ^ (G - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
  have h2 : (2 ^ G * q + x) / 2 ^ i = 2 ^ (G - i) * q + x / 2 ^ i := by
    rw [h1, mul_assoc, Nat.mul_add_div (by positivity)]
  have hge : 1 ≤ G - i := by omega
  have heven : 2 ∣ 2 ^ (G - i) := by
    rw [show 2 ^ (G - i) = 2 * 2 ^ (G - i - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hge]]
    exact dvd_mul_right 2 _
  rw [h2]
  obtain ⟨k, hk⟩ := heven
  rw [hk, mul_assoc, Nat.mul_add_mod]

theorem bit_add_mul_two_pow_hi (G q x i : ℕ) (hx : x < 2 ^ G) :
    bit (2 ^ G * q + x) (G + i) = bit q i := by
  unfold bit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hx, Nat.add_zero]

theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]; simp

theorem popcount_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  rw [popcount]; simp [hn]

theorem popcount_two_mul (q : ℕ) : popcount (2 * q) = popcount q := by
  by_cases hq : q = 0
  · subst hq; simp [popcount_zero]
  · rw [popcount_of_ne_zero (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by norm_num : 0 < 2)]

theorem popcount_two_mul_add_one (q : ℕ) : popcount (2 * q + 1) = popcount q + 1 := by
  rw [popcount_of_ne_zero (by omega)]
  have hmod : (2 * q + 1) % 2 = 1 := by omega
  have hdiv : (2 * q + 1) / 2 = q := by omega
  rw [hmod, hdiv, Nat.add_comm]

theorem popcount_mul_two_pow : ∀ G q : ℕ, popcount (2 ^ G * q) = popcount q
  | 0, q => by simp
  | G + 1, q => by
    rw [pow_succ', mul_assoc, popcount_two_mul, popcount_mul_two_pow G q]

theorem popcount_add_mul_two_pow : ∀ G q x : ℕ, x < 2 ^ G →
    popcount (2 ^ G * q + x) = popcount q + popcount x
  | 0, q, x, hx => by
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [popcount_zero]
  | G + 1, q, x, hx => by
    have hx2 : x / 2 < 2 ^ G := by rw [pow_succ'] at hx; omega
    rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
    · have e : 2 ^ (G + 1) * q + x = 2 * (2 ^ G * q + x / 2) := by
        rw [pow_succ', mul_assoc]; omega
      have ex : x = 2 * (x / 2) := by omega
      rw [e, popcount_two_mul, popcount_add_mul_two_pow G q (x / 2) hx2]
      conv_rhs => rw [ex, popcount_two_mul]
    · have e : 2 ^ (G + 1) * q + x = 2 * (2 ^ G * q + x / 2) + 1 := by
        rw [pow_succ', mul_assoc]; omega
      have ex : x = 2 * (x / 2) + 1 := by omega
      rw [e, popcount_two_mul_add_one, popcount_add_mul_two_pow G q (x / 2) hx2]
      conv_rhs => rw [ex, popcount_two_mul_add_one]
      ring

theorem popcount_two_pow (e : ℕ) : popcount (2 ^ e) = 1 := by
  have h := popcount_mul_two_pow e 1
  rw [mul_one] at h
  rw [h, popcount_of_ne_zero (by omega)]
  simp [popcount_zero]

theorem popcount_two_pow_sub_one : ∀ a : ℕ, popcount (2 ^ a - 1) = a
  | 0 => by simp [popcount_zero]
  | a + 1 => by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have e : 2 ^ (a + 1) - 1 = 2 * (2 ^ a - 1) + 1 := by
      rw [pow_succ']; omega
    rw [e, popcount_two_mul_add_one, popcount_two_pow_sub_one a]

/-- **Zero-run structural decomposition.** `n` has `g` consecutive `0`-bits starting at bit `a`
if and only if `n = 2^(a + g) * q + u` with `u < 2^a`. -/
theorem hasZeroRun_iff_decomp (n a : ℕ) : ∀ g : ℕ,
    HasZeroRun n a g ↔ ∃ q u, u < 2 ^ a ∧ n = 2 ^ (a + g) * q + u
  | 0 => by
    constructor
    · intro _
      exact ⟨n / 2 ^ a, n % 2 ^ a, Nat.mod_lt _ (by positivity), by
        rw [Nat.add_zero, Nat.div_add_mod]⟩
    · intro _ i hi; omega
  | g + 1 => by
    constructor
    · intro h
      have hprev : HasZeroRun n a g := fun i hi => h i (by omega)
      obtain ⟨q, u, hu, rfl⟩ := (hasZeroRun_iff_decomp n a g).mp hprev
      have hbit : bit (2 ^ (a + g) * q + u) (a + g) = 0 := h g (by omega)
      have hu' : u < 2 ^ (a + g) := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hq : q % 2 = 0 := by
        unfold bit at hbit
        rwa [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hu', Nat.add_zero] at hbit
      refine ⟨q / 2, u, hu, ?_⟩
      have hq2 : q = 2 * (q / 2) := by omega
      rw [show a + (g + 1) = (a + g) + 1 by omega, pow_succ]
      calc 2 ^ (a + g) * q + u = 2 ^ (a + g) * (2 * (q / 2)) + u := by rw [← hq2]
        _ = 2 ^ (a + g) * 2 * (q / 2) + u := by ring
    · rintro ⟨q, u, hu, rfl⟩ i hi
      have hu' : u < 2 ^ (a + i) := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h1 : 2 ^ (a + (g + 1)) = 2 ^ (a + i) * 2 ^ (g + 1 - i) := by
        rw [← pow_add, show a + i + (g + 1 - i) = a + (g + 1) by omega]
      unfold bit
      rw [h1, mul_assoc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hu', Nat.add_zero]
      rw [show 2 ^ (g + 1 - i) = 2 * 2 ^ (g - i) by
        rw [← pow_succ', show g - i + 1 = g + 1 - i by omega]]
      rw [mul_assoc, Nat.mul_mod_right]

/-! ## 2. Pillar 1: Exact sparse-binary & block-separated carry isolation -/

/-- Explicit rational gap threshold (`17/27 ≈ 0.6296`): `27 K ≤ 17 g → 3^K ≤ 2^g`. -/
theorem three_pow_le_two_pow_of_17_27 (K g : ℕ) (h : 27 * K ≤ 17 * g) : 3 ^ K ≤ 2 ^ g := by
  have h1 : (3 ^ K) ^ 17 ≤ (2 ^ g) ^ 17 := by
    calc (3 ^ K) ^ 17 = (3 ^ 17) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 27) ^ K := Nat.pow_le_pow_left (by norm_num) K
      _ = 2 ^ (27 * K) := by rw [← pow_mul]
      _ ≤ 2 ^ (17 * g) := Nat.pow_le_pow_right (by norm_num) h
      _ = (2 ^ g) ^ 17 := by rw [← pow_mul, mul_comm]
  by_contra hlt
  push Not at hlt
  exact absurd (Nat.pow_lt_pow_left hlt (by norm_num : 17 ≠ 0)) (not_lt.mpr h1)

/-- Tight rational gap threshold (`41/65 ≈ 0.63077`, within `0.0004` of `1/log₂ 3`):
`65 K ≤ 41 g → 3^K ≤ 2^g`. -/
theorem three_pow_le_two_pow_of_41_65 (K g : ℕ) (h : 65 * K ≤ 41 * g) : 3 ^ K ≤ 2 ^ g := by
  have h1 : (3 ^ K) ^ 41 ≤ (2 ^ g) ^ 41 := by
    calc (3 ^ K) ^ 41 = (3 ^ 41) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 65) ^ K := Nat.pow_le_pow_left (by norm_num) K
      _ = 2 ^ (65 * K) := by rw [← pow_mul]
      _ ≤ 2 ^ (41 * g) := Nat.pow_le_pow_right (by norm_num) h
      _ = (2 ^ g) ^ 41 := by rw [← pow_mul, mul_comm]
  by_contra hlt
  push Not at hlt
  exact absurd (Nat.pow_lt_pow_left hlt (by norm_num : 41 ≠ 0)) (not_lt.mpr h1)

/-- For `K ≥ 1`, `3^K ≤ 2^g` automatically strengthens to strict inequality `3^K < 2^g`
(since `3^K` is odd and `2^g` is even for `g ≥ 1`). -/
theorem three_pow_lt_two_pow_of_le (K g : ℕ) (hK : 1 ≤ K) (h : 3 ^ K ≤ 2 ^ g) : 3 ^ K < 2 ^ g := by
  have h3 : 3 ≤ 3 ^ K := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hg : 1 ≤ g := by
    by_contra hg0
    have : g = 0 := by omega
    subst this; simp at h; omega
  have hodd : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have heven : 2 ^ g % 2 = 0 := by
    rw [show 2 ^ g = 2 * 2 ^ (g - 1) by rw [← pow_succ', Nat.sub_add_cancel hg]]
    exact Nat.mul_mod_right 2 _
  have hne : 3 ^ K ≠ 2 ^ g := by intro heq; rw [heq] at hodd; omega
  omega

/-- **Zero-carry low-block bound.** When `u < 2^a`, `r < p^K`, and `p^K ≤ 2^g`,
the low block `p^K u + r` stays strictly below `2^(a + g)`. -/
theorem block_no_carry_general (p K a g u r : ℕ)
    (hu : u < 2 ^ a) (hr : r < p ^ K) (hgap : p ^ K ≤ 2 ^ g) :
    p ^ K * u + r < 2 ^ (a + g) := by
  calc p ^ K * u + r < p ^ K * u + p ^ K := by omega
    _ = p ^ K * (u + 1) := by ring
    _ ≤ p ^ K * 2 ^ a := Nat.mul_le_mul_left _ hu
    _ ≤ 2 ^ g * 2 ^ a := Nat.mul_le_mul_right _ hgap
    _ = 2 ^ (a + g) := by rw [pow_add, mul_comm]

/-- **Exact block carry isolation (general multiplier `p`).** When a zero-gap of width `g`
separates high block `q` from low block `u < 2^a` and `p^K ≤ 2^g`, multiplication by `p^K`
plus any remainder `r < p^K` produces zero carry across bit `a + g`. -/
theorem block_carry_isolation_general (p K a g q u r : ℕ)
    (hu : u < 2 ^ a) (hr : r < p ^ K) (hgap : p ^ K ≤ 2 ^ g) :
    (p ^ K * (2 ^ (a + g) * q + u) + r) / 2 ^ (a + g) = p ^ K * q ∧
    (p ^ K * (2 ^ (a + g) * q + u) + r) % 2 ^ (a + g) = p ^ K * u + r := by
  have hlt := block_no_carry_general p K a g u r hu hr hgap
  have e : p ^ K * (2 ^ (a + g) * q + u) + r = 2 ^ (a + g) * (p ^ K * q) + (p ^ K * u + r) := by
    ring
  rw [e]
  exact ⟨by rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

/-- **Collatz horizon block carry isolation.** For `n = 2^B (2^(a+g) q + u) + s` with `s < 2^B`,
`u < 2^a`, and `3^(oddCount B s) ≤ 2^g`, the horizon state `T^B n` splits carry-free at bit `a + g`. -/
theorem block_carry_isolation (B s a g q u : ℕ)
    (hs : s < 2 ^ B) (hu : u < 2 ^ a) (hgap : 3 ^ oddCount B s ≤ 2 ^ g) :
    T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s) / 2 ^ (a + g) = 3 ^ oddCount B s * q ∧
    T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s) % 2 ^ (a + g) =
      3 ^ oddCount B s * u + T^[B] s := by
  rw [shadow B s]
  exact block_carry_isolation_general 3 (oddCount B s) a g q u (T^[B] s)
    hu (shadow_remainder_lt B s hs) hgap

/-- Exact bit-level decoupling below the gap: bits `i < a + g` of the horizon state depend
only on `(u, s)`, never on `q`. -/
theorem block_bit_decoupling_lo (B s a g q u i : ℕ) (hi : i < a + g) :
    bit (T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s)) i = bit (3 ^ oddCount B s * u + T^[B] s) i := by
  rw [shadow B s]
  rw [show 3 ^ oddCount B s * (2 ^ (a + g) * q + u) + T^[B] s =
    2 ^ (a + g) * (3 ^ oddCount B s * q) + (3 ^ oddCount B s * u + T^[B] s) by ring]
  exact bit_add_mul_two_pow_lo (a + g) _ _ i hi

/-- Exact bit-level decoupling above the gap: bits `a + g + i` of the horizon state equal
bit `i` of `3^K * q`, never seeing `(u, s)` beyond `K = oddCount B s`. -/
theorem block_bit_decoupling_hi (B s a g q u i : ℕ)
    (hs : s < 2 ^ B) (hu : u < 2 ^ a) (hgap : 3 ^ oddCount B s ≤ 2 ^ g) :
    bit (T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s)) (a + g + i) = bit (3 ^ oddCount B s * q) i := by
  rw [shadow B s]
  have hlt := block_no_carry_general 3 (oddCount B s) a g u (T^[B] s)
    hu (shadow_remainder_lt B s hs) hgap
  rw [show 3 ^ oddCount B s * (2 ^ (a + g) * q + u) + T^[B] s =
    2 ^ (a + g) * (3 ^ oddCount B s * q) + (3 ^ oddCount B s * u + T^[B] s) by ring]
  exact bit_add_mul_two_pow_hi (a + g) _ _ i hlt

/-- **Exact block-additive Hamming weight.** Zero carry across the gap means `popcount` splits
additively between high and low blocks. -/
theorem popcount_block_isolated (p K a g q u r : ℕ)
    (hu : u < 2 ^ a) (hr : r < p ^ K) (hgap : p ^ K ≤ 2 ^ g) :
    popcount (p ^ K * (2 ^ (a + g) * q + u) + r) =
      popcount (p ^ K * q) + popcount (p ^ K * u + r) := by
  have hlt := block_no_carry_general p K a g u r hu hr hgap
  rw [show p ^ K * (2 ^ (a + g) * q + u) + r =
    2 ^ (a + g) * (p ^ K * q) + (p ^ K * u + r) by ring]
  exact popcount_add_mul_two_pow (a + g) _ _ hlt

/-- Collatz horizon specialization of `popcount_block_isolated`. -/
theorem popcount_horizon_block_isolated (B s a g q u : ℕ)
    (hs : s < 2 ^ B) (hu : u < 2 ^ a) (hgap : 3 ^ oddCount B s ≤ 2 ^ g) :
    popcount (T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s)) =
      popcount (3 ^ oddCount B s * q) + popcount (3 ^ oddCount B s * u + T^[B] s) := by
  rw [shadow B s]
  exact popcount_block_isolated 3 (oddCount B s) a g q u (T^[B] s)
    hu (shadow_remainder_lt B s hs) hgap

private theorem wellSeparated_shift (g : ℕ) : ∀ (lo d : ℕ) (es : List ℕ),
    WellSeparated g (lo + d) es → WellSeparated g lo (es.map (· - d))
  | _, _, [], _ => trivial
  | lo, d, e :: es, ⟨hle, hrest⟩ => by
    simp only [List.map_cons, WellSeparated]
    refine ⟨by omega, ?_⟩
    have e' : e + g = (e - d + g) + d := by omega
    rw [e'] at hrest
    exact wellSeparated_shift g (e - d + g) d es hrest

private theorem sparseSum_shift (d : ℕ) : ∀ (lo : ℕ) (g : ℕ) (es : List ℕ),
    WellSeparated g (lo + d) es → sparseSum es = 2 ^ d * sparseSum (es.map (· - d))
  | _, _, [], _ => by simp [sparseSum]
  | lo, g, e :: es, ⟨hle, hrest⟩ => by
    simp only [List.map_cons, sparseSum]
    have he : 2 ^ e = 2 ^ d * 2 ^ (e - d) := by
      rw [← pow_add, show d + (e - d) = e by omega]
    have hrest' : WellSeparated g ((e - d + g) + d) es := by
      rwa [show e - d + g + d = e + g by omega]
    rw [he, sparseSum_shift d (e - d + g) g es hrest', mul_add]

/-- **Iterated `w`-block sparse multiplication Hamming weight.** If `es` is a list of `w`
bit positions separated by gaps `≥ g` and `p^K < 2^g`, then every `1`-bit of `sparseSum es`
spawns a carry-free, non-overlapping copy of `p^K`: `popcount(p^K * sparseSum es) = w * popcount(p^K)`. -/
theorem sparse_mul_popcount (p K g : ℕ) (hgap : p ^ K < 2 ^ g) :
    ∀ (es : List ℕ), WellSeparated g 0 es →
      popcount (p ^ K * sparseSum es) = es.length * popcount (p ^ K)
  | [], _ => by simp [sparseSum, popcount_zero]
  | e :: es, ⟨_, hrest⟩ => by
    have hshift := sparseSum_shift (e + g) 0 g es (by simpa using hrest)
    have hws := wellSeparated_shift g 0 (e + g) es (by simpa using hrest)
    have ih := sparse_mul_popcount p K g hgap (es.map (· - (e + g))) hws
    simp only [sparseSum, List.length_cons]
    rw [hshift]
    have e1 : p ^ K * (2 ^ e + 2 ^ (e + g) * sparseSum (es.map (· - (e + g)))) =
        2 ^ e * (2 ^ g * (p ^ K * sparseSum (es.map (· - (e + g)))) + p ^ K) := by
      rw [pow_add]; ring
    rw [e1, popcount_mul_two_pow, popcount_add_mul_two_pow g _ _ hgap, ih, List.length_map]
    ring
termination_by es => es.length
decreasing_by
  simp

/-- **Sparse horizon Hamming-weight law.** For `m = sparseSum es` whose lowest `1`-bit is at
position `≥ g`, consecutive gaps `≥ g`, `s < 2^B`, `K = oddCount B s ≥ 1`, and `3^K ≤ 2^g`,
the horizon state has exact Hamming weight `es.length * popcount(3^K) + popcount(T^B s)`. -/
theorem sparse_horizon_popcount (B s g : ℕ) (es : List ℕ)
    (hs : s < 2 ^ B) (hK : 1 ≤ oddCount B s)
    (hgap : 3 ^ oddCount B s ≤ 2 ^ g) (hws : WellSeparated g g es) :
    popcount (T^[B] (2 ^ B * sparseSum es + s)) =
      es.length * popcount (3 ^ oddCount B s) + popcount (T^[B] s) := by
  have hlt3 : 3 ^ oddCount B s < 2 ^ g := three_pow_lt_two_pow_of_le _ _ hK hgap
  have hr : T^[B] s < 2 ^ g := lt_trans (shadow_remainder_lt B s hs) hlt3
  have hshift := sparseSum_shift g 0 g es (by simpa using hws)
  have hws0 := wellSeparated_shift g 0 g es (by simpa using hws)
  rw [shadow B s, hshift,
    show 3 ^ oddCount B s * (2 ^ g * sparseSum (es.map (· - g))) + T^[B] s =
      2 ^ g * (3 ^ oddCount B s * sparseSum (es.map (· - g))) + T^[B] s by ring,
    popcount_add_mul_two_pow g _ _ hr,
    sparse_mul_popcount 3 (oddCount B s) g hlt3 _ hws0, List.length_map]

/-- Zero binary carry out of bit `g - 1` when `2^g ∣ m` and `r < 2^g`. -/
theorem sparse_horizon_no_carry_at_gap (K g q r : ℕ) (hr : r < 2 ^ g) :
    carryAt g (3 ^ K * (2 ^ g * q)) r = 0 := by
  unfold carryAt
  have hmod : (3 ^ K * (2 ^ g * q)) % 2 ^ g = 0 := by
    rw [show 3 ^ K * (2 ^ g * q) = 2 ^ g * (3 ^ K * q) by ring, Nat.mul_mod_right]
  rw [hmod, Nat.zero_add, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]

/-! ## 3. Pillar 1: Post-horizon `v₂` bounds & carry-free crash vs. long carry chain -/

/-- Exact 2-adic valuation of `2^G * q + x` when `0 < x < 2^G`: completely independent of `q`,
and strictly less than `G`. -/
theorem v2_add_two_pow_mul_eq (G q x : ℕ) (hx0 : 0 < x) (hx : x < 2 ^ G) :
    padicValNat 2 (2 ^ G * q + x) = padicValNat 2 x ∧ padicValNat 2 x < G := by
  set v := padicValNat 2 x
  have hlt : v < G := v2_lt_of_not_dvd (fun hdvd => absurd (Nat.le_of_dvd hx0 hdvd) (not_le.mpr hx))
  have hdvd1 : 2 ^ v ∣ 2 ^ G * q + x :=
    dvd_add ((Nat.pow_dvd_pow 2 (le_of_lt hlt)).trans (dvd_mul_right _ _)) (v2_pow_dvd x)
  have hndvd : ¬ 2 ^ (v + 1) ∣ 2 ^ G * q + x := by
    intro h
    have hdvd_hi : 2 ^ (v + 1) ∣ 2 ^ G * q :=
      (Nat.pow_dvd_pow 2 hlt).trans (dvd_mul_right _ _)
    exact v2_pow_succ_not_dvd hx0 ((Nat.dvd_add_right hdvd_hi).mp h)
  exact ⟨v2_eq_of_dvd_not_dvd (by omega) hdvd1 hndvd, hlt⟩

/-- **Resonance / carry-amplified valuation.** When `v₂(x) = G` exactly and `q` is odd,
the lowest bits cancel and `v₂(2^G * q + x) ≥ G + 1`. -/
theorem v2_add_two_pow_mul_cancel (G q x : ℕ) (hx0 : 0 < x)
    (hdvd : 2 ^ G ∣ x) (hxodd : (x / 2 ^ G) % 2 = 1) (hqodd : q % 2 = 1) :
    G + 1 ≤ padicValNat 2 (2 ^ G * q + x) := by
  obtain ⟨u, rfl⟩ := hdvd
  rw [Nat.mul_div_right _ (by positivity)] at hxodd
  have heven : 2 ∣ q + u := by omega
  obtain ⟨k, hk⟩ := heven
  have hdvd2 : 2 ^ (G + 1) ∣ 2 ^ G * q + 2 ^ G * u := by
    refine ⟨k, ?_⟩
    rw [← mul_add, hk, pow_succ]; ring
  exact le_v2_of_dvd (by omega) hdvd2

/-- **Block-isolated post-horizon streak theorem.** If `s < 2^B`, `K = oddCount B s ≥ 1`,
`u < 2^a`, and the zero-gap `g` satisfies `3^K ≤ 2^g`, then for EVERY high block `q`:
the carry from `3^K u + T^B s + 1` never reaches bit `a + g`, and the exact post-horizon
odd streak length is `v₂(3^K u + T^B s + 1) < a + g`, independent of `q`. -/
theorem sparse_block_post_horizon_streak_exact (B s a g q u : ℕ)
    (hs : s < 2 ^ B) (hK : 1 ≤ oddCount B s)
    (hu : u < 2 ^ a) (hgap : 3 ^ oddCount B s ≤ 2 ^ g) :
    3 ^ oddCount B s * u + T^[B] s + 1 < 2 ^ (a + g) ∧
    padicValNat 2 (T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s) + 1) =
      padicValNat 2 (3 ^ oddCount B s * u + T^[B] s + 1) ∧
    padicValNat 2 (T^[B] (2 ^ B * (2 ^ (a + g) * q + u) + s) + 1) < a + g := by
  have hlt3 := three_pow_lt_two_pow_of_le _ _ hK hgap
  have hr := shadow_remainder_lt B s hs
  have hlow : 3 ^ oddCount B s * u + T^[B] s + 1 < 2 ^ (a + g) := by
    calc 3 ^ oddCount B s * u + T^[B] s + 1
          ≤ 3 ^ oddCount B s * u + 3 ^ oddCount B s := by omega
      _ = 3 ^ oddCount B s * (u + 1) := by ring
      _ ≤ 3 ^ oddCount B s * 2 ^ a := Nat.mul_le_mul_left _ hu
      _ < 2 ^ g * 2 ^ a := Nat.mul_lt_mul_of_pos_right hlt3 (by positivity)
      _ = 2 ^ (a + g) := by rw [pow_add, mul_comm]
  rw [shadow B s,
    show 3 ^ oddCount B s * (2 ^ (a + g) * q + u) + T^[B] s + 1 =
      2 ^ (a + g) * (3 ^ oddCount B s * q) + (3 ^ oddCount B s * u + T^[B] s + 1) by ring]
  obtain ⟨hv, hltv⟩ := v2_add_two_pow_mul_eq (a + g) (3 ^ oddCount B s * q)
    (3 ^ oddCount B s * u + T^[B] s + 1) (by omega) hlow
  exact ⟨hlow, hv, by omega⟩

/-- Special case `u = 0`: a low zero-gap of `G` bits in `m = 2^G q` with `3^K ≤ 2^G` (`K ≥ 1`)
forces the post-horizon odd streak to equal `v₂(T^B s + 1) < G`, completely independent of `q`. -/
theorem low_zero_gap_post_horizon_streak_cap (B s G q : ℕ)
    (hs : s < 2 ^ B) (hK : 1 ≤ oddCount B s) (hgap : 3 ^ oddCount B s ≤ 2 ^ G) :
    padicValNat 2 (T^[B] (2 ^ B * (2 ^ G * q) + s) + 1) = padicValNat 2 (T^[B] s + 1) ∧
    padicValNat 2 (T^[B] (2 ^ B * (2 ^ G * q) + s) + 1) < G := by
  have h := sparse_block_post_horizon_streak_exact B s 0 G q 0 hs hK (by norm_num) hgap
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at h
  exact ⟨h.2.1, h.2.2⟩

/-- **Exact carry-free crash vs. long carry chain dichotomy.** For `m = 2^G * q`:
1. A post-horizon odd streak of length `≥ G` happens if and only if `2^G ∣ T^B s + 1`
   (which is impossible whenever `3^K < 2^G`, because `T^B s + 1 ≤ 3^K`).
2. Whenever `T^B s` is even and `G ≥ 1`, `T^B(2^B (2^G q) + s)` is immediately even (0 post-horizon
   odd steps — immediate carry-free crash). -/
theorem low_zero_gap_long_chain_iff (B s G q : ℕ) :
    ((∀ i < G, T^[B + i] (2 ^ B * (2 ^ G * q) + s) % 2 = 1) ↔ 2 ^ G ∣ T^[B] s + 1) ∧
    (1 ≤ G → T^[B] s % 2 = 0 → T^[B] (2 ^ B * (2 ^ G * q) + s) % 2 = 0) := by
  constructor
  · rw [post_horizon_streak_iff]
    have hdvd : 2 ^ G ∣ 3 ^ oddCount B s * (2 ^ G * q) := ⟨3 ^ oddCount B s * q, by ring⟩
    rw [show 3 ^ oddCount B s * (2 ^ G * q) + T^[B] s + 1 =
      3 ^ oddCount B s * (2 ^ G * q) + (T^[B] s + 1) by ring]
    exact Nat.dvd_add_right hdvd
  · intro hG hev
    rw [shadow B s]
    have h2 : 2 ∣ 2 ^ G := by
      rw [show 2 ^ G = 2 * 2 ^ (G - 1) by rw [← pow_succ', Nat.sub_add_cancel hG]]
      exact dvd_mul_right 2 _
    obtain ⟨k, hk⟩ := h2
    rw [hk, show 3 ^ oddCount B s * (2 * k * q) + T^[B] s =
      2 * (3 ^ oddCount B s * k * q) + T^[B] s by ring, Nat.mul_add_mod, hev]

/-- **Helper: `k` consecutive halvings when `2^k ∣ n`.** -/
theorem halvings_of_dvd : ∀ k n : ℕ, 2 ^ k ∣ n →
    (∀ i < k, T^[i] n % 2 = 0) ∧ T^[k] n = n / 2 ^ k
  | 0, n, _ => ⟨fun _ hi => by omega, by simp⟩
  | k + 1, n, hdvd => by
    have h2 : 2 ∣ n := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hdvd
    have hmod : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    have hT : T n = n / 2 := T_even hmod
    have hdvd' : 2 ^ k ∣ n / 2 := by
      obtain ⟨m, rfl⟩ := hdvd
      refine ⟨m, ?_⟩
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
    obtain ⟨hevs, hval⟩ := halvings_of_dvd k (n / 2) hdvd'
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i with
      | zero => exact hmod
      | succ i => rw [Function.iterate_succ_apply, hT]; exact hevs i (by omega)
    · rw [Function.iterate_succ_apply, hT, hval, Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Carry-free immediate post-horizon crash.** If `0 < T^B s < 2^G`, letting
`v = v₂(T^B s)`, every `m = 2^G * q` undergoes `v` consecutive carry-free halvings right
after horizon `B`, landing on the odd state `2^(G - v) * (3^K q) + T^B s / 2^v`. -/
theorem sparse_immediate_halvings (B s G q : ℕ) (hpos : 0 < T^[B] s) (hlt : T^[B] s < 2 ^ G) :
    let v := padicValNat 2 (T^[B] s)
    v < G ∧
    (∀ i < v, T^[B + i] (2 ^ B * (2 ^ G * q) + s) % 2 = 0) ∧
    T^[B + v] (2 ^ B * (2 ^ G * q) + s) =
      2 ^ (G - v) * (3 ^ oddCount B s * q) + T^[B] s / 2 ^ v ∧
    T^[B + v] (2 ^ B * (2 ^ G * q) + s) % 2 = 1 := by
  set v := padicValNat 2 (T^[B] s)
  have hvlt : v < G := (v2_add_two_pow_mul_eq G (3 ^ oddCount B s * q) (T^[B] s) hpos hlt).2
  have hH : T^[B] (2 ^ B * (2 ^ G * q) + s) = 2 ^ G * (3 ^ oddCount B s * q) + T^[B] s := by
    rw [shadow B s]; ring
  have hdvd_s : 2 ^ v ∣ T^[B] s := v2_pow_dvd (T^[B] s)
  have hdvd_H : 2 ^ v ∣ T^[B] (2 ^ B * (2 ^ G * q) + s) := by
    rw [hH]
    exact dvd_add ((Nat.pow_dvd_pow 2 (le_of_lt hvlt)).trans (dvd_mul_right _ _)) hdvd_s
  obtain ⟨hevs, hdiv⟩ := halvings_of_dvd v _ hdvd_H
  have hstate : T^[B + v] (2 ^ B * (2 ^ G * q) + s) =
      2 ^ (G - v) * (3 ^ oddCount B s * q) + T^[B] s / 2 ^ v := by
    rw [iterate_add_apply', hdiv, hH,
      show 2 ^ G = 2 ^ v * 2 ^ (G - v) by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hvlt)],
      mul_assoc, Nat.mul_add_div (by positivity)]
  have hodd_s : (T^[B] s / 2 ^ v) % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ T^[B] s / 2 ^ v := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, hm⟩ := h2
    have hdv1 : 2 ^ (v + 1) ∣ T^[B] s := by
      refine ⟨m, ?_⟩
      have hback := Nat.mul_div_cancel' hdvd_s
      rw [hm] at hback
      rw [← hback, pow_succ]; ring
    exact v2_pow_succ_not_dvd hpos hdv1
  have hodd_H : T^[B + v] (2 ^ B * (2 ^ G * q) + s) % 2 = 1 := by
    rw [hstate]
    have hge : 1 ≤ G - v := by omega
    rw [show 2 ^ (G - v) = 2 * 2 ^ (G - v - 1) by rw [← pow_succ', Nat.sub_add_cancel hge],
      mul_assoc, Nat.mul_add_mod, hodd_s]
  refine ⟨hvlt, fun i hi => ?_, hstate, hodd_H⟩
  rw [iterate_add_apply']
  exact hevs i hi

/-! ## 4. Pillar 3: Zero-run decoupling, LTE for `3^K ± 1`, sharpness & algebraic families -/

private theorem three_pow_mod_four (a : ℕ) :
    (a % 2 = 0 → 3 ^ a % 4 = 1) ∧ (a % 2 = 1 → 3 ^ a % 4 = 3) := by
  induction a with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ a ih =>
    constructor
    · intro h
      have h1 := ih.2 (by omega)
      rw [pow_succ, Nat.mul_mod, h1]
    · intro h
      have h0 := ih.1 (by omega)
      rw [pow_succ, Nat.mul_mod, h0]

private theorem three_pow_mod_eight (a : ℕ) :
    (a % 2 = 0 → 3 ^ a % 8 = 1) ∧ (a % 2 = 1 → 3 ^ a % 8 = 3) := by
  induction a with
  | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
  | succ a ih =>
    constructor
    · intro h
      have h1 := ih.2 (by omega)
      rw [pow_succ, Nat.mul_mod, h1]
    · intro h
      have h0 := ih.1 (by omega)
      rw [pow_succ, Nat.mul_mod, h0]

private theorem nine_pow_odd_mod_sixteen (k : ℕ) : 9 ^ (2 * k + 1) % 16 = 9 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

/-- Exact LTE (odd case): `v₂(3^a - 1) = 1` for every odd `a`. -/
theorem v2_three_pow_sub_one_odd (a : ℕ) (ha : a % 2 = 1) : padicValNat 2 (3 ^ a - 1) = 1 := by
  have hmod := (three_pow_mod_four a).2 ha
  have h3 : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)

/-- Exact LTE (`3^a + 1`, even `a`): `v₂(3^a + 1) = 1`. -/
theorem v2_three_pow_add_one_even (a : ℕ) (ha : a % 2 = 0) : padicValNat 2 (3 ^ a + 1) = 1 := by
  have hmod := (three_pow_mod_four a).1 ha
  refine v2_eq_of_dvd_not_dvd (Nat.succ_pos _) ?_ ?_
  · rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega

/-- Exact LTE (`3^a + 1`, odd `a`): `v₂(3^a + 1) = 2`. -/
theorem v2_three_pow_add_one_odd (a : ℕ) (ha : a % 2 = 1) : padicValNat 2 (3 ^ a + 1) = 2 := by
  have hmod := (three_pow_mod_eight a).2 ha
  refine v2_eq_of_dvd_not_dvd (Nat.succ_pos _) ?_ ?_
  · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
  · rw [show (2 : ℕ) ^ 3 = 8 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega

/-- Exact LTE (even case): `v₂(3^(2a) - 1) = 3 + v₂(a)` for every `a > 0`. -/
theorem v2_three_pow_sub_one_even : ∀ a : ℕ, 0 < a →
    padicValNat 2 (3 ^ (2 * a) - 1) = 3 + padicValNat 2 a := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    rcases Nat.mod_two_eq_zero_or_one a with hev | hodd
    · set b := a / 2
      have hb : 0 < b := by omega
      have ha2 : a = 2 * b := by omega
      have h1 : 1 ≤ 3 ^ (2 * b) := Nat.one_le_pow _ _ (by norm_num)
      have hfac : 3 ^ (2 * a) - 1 = (3 ^ (2 * b) - 1) * (3 ^ (2 * b) + 1) := by
        have hsq : 3 ^ (2 * a) = 3 ^ (2 * b) * 3 ^ (2 * b) := by
          rw [ha2, ← pow_add, show 2 * b + 2 * b = 2 * (2 * b) by ring]
        rw [hsq]
        have h1sq : 1 ≤ 3 ^ (2 * b) * 3 ^ (2 * b) := Nat.mul_pos (by omega) (by omega)
        zify [h1, h1sq]
        ring
      have hpos1 : 0 < 3 ^ (2 * b) - 1 := by
        have : 9 ≤ 3 ^ (2 * b) := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (2 * b) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hfac, v2_mul hpos1 (by omega), ih b (by omega) hb,
        v2_three_pow_add_one_even (2 * b) (by omega), ha2, v2_mul_two hb]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      have hpow : 3 ^ (2 * (2 * k + 1)) = 9 ^ (2 * k + 1) := by
        rw [pow_mul]; norm_num
      have hmod16 : 9 ^ (2 * k + 1) % 16 = 9 := nine_pow_odd_mod_sixteen k
      have hge9 : 9 ≤ 9 ^ (2 * k + 1) := by
        calc 9 = 9 ^ 1 := by norm_num
          _ ≤ 9 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hval : padicValNat 2 (3 ^ (2 * (2 * k + 1)) - 1) = 3 := by
        rw [hpow]
        exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)
      rw [hval, v2_of_odd (by omega)]

/-- Exact LTE (`3^a - 1`, even `a > 0`): `v₂(3^a - 1) = 2 + v₂(a)`. -/
theorem v2_three_pow_sub_one_even_full (a : ℕ) (hpos : 0 < a) (hev : a % 2 = 0) :
    padicValNat 2 (3 ^ a - 1) = 2 + padicValNat 2 a := by
  set b := a / 2
  have hb : 0 < b := by omega
  have ha : a = 2 * b := by omega
  rw [ha, v2_three_pow_sub_one_even b hb, v2_mul_two hb]
  ring

/-- **Zero-run initial odd-streak cap (with sharpness on `2^a - 1`).**
Any `n` having a binary run of `g ≥ 1` zeros starting at bit `a` has initial odd streak
`v₂(n + 1) ≤ a`, with equality if and only if `n % 2^a = 2^a - 1`. -/
theorem zeroRun_initial_streak_cap (n a g : ℕ) (hg : 1 ≤ g) (hrun : HasZeroRun n a g) :
    padicValNat 2 (n + 1) ≤ a ∧ (padicValNat 2 (n + 1) = a ↔ n % 2 ^ a = 2 ^ a - 1) := by
  obtain ⟨q, u, hu, rfl⟩ := (hasZeroRun_iff_decomp n a g).mp hrun
  have hmod_u : (2 ^ (a + g) * q + u) % 2 ^ a = u := by
    rw [pow_add, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  have hlt : u + 1 < 2 ^ (a + g) := by
    have hpow : 2 ^ a * 2 ≤ 2 ^ (a + g) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg)
    omega
  rw [show 2 ^ (a + g) * q + u + 1 = 2 ^ (a + g) * q + (u + 1) by ring]
  have hv := (v2_add_two_pow_mul_eq (a + g) q (u + 1) (by omega) hlt).1
  rw [hv, hmod_u]
  have hle : padicValNat 2 (u + 1) ≤ a := by
    have hlt' : padicValNat 2 (u + 1) < a + 1 := v2_lt_of_not_dvd (fun hdvd => by
      have hle' := Nat.le_of_dvd (by omega) hdvd
      rw [pow_succ] at hle'
      omega)
    omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hdvd : 2 ^ a ∣ u + 1 := by rw [← heq]; exact v2_pow_dvd (u + 1)
    have hge := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro heq
    have hu1 : u + 1 = 2 ^ a := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
    rw [hu1, v2_two_pow]

/-- **Sharpness on `2^a - 1`.** `2^a - 1` achieves the exact zero-run streak cap `a`,
escapes to `3^a - 1`, and immediately turns even for `a ≥ 1`. -/
theorem zeroRun_mersenne_sharp (a : ℕ) :
    padicValNat 2 ((2 ^ a - 1) + 1) = a ∧
    T^[a] (2 ^ a - 1) = 3 ^ a - 1 ∧
    (1 ≤ a → T^[a] (2 ^ a - 1) % 2 = 0) := by
  refine ⟨?_, mersenne_escape a, fun ha => ?_⟩
  · rw [Nat.sub_add_cancel Nat.one_le_two_pow, v2_two_pow]
  · rw [mersenne_escape a]
    have hodd : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- **Zero-run window parity decoupling.** If `n` has a run of `g` zeros starting at bit `a`,
then for ALL `t < g`, the parity of `T^(a + t) n` equals the parity of `T^(a + t) (n % 2^a)`:
the high bits above the zero run cannot inject a single parity bit across the `g`-step window! -/
theorem zeroRun_window_parity_decoupled (n a g t : ℕ) (hrun : HasZeroRun n a g) (ht : t < g) :
    T^[a + t] n % 2 = T^[a + t] (n % 2 ^ a) % 2 := by
  obtain ⟨q, u, hu, rfl⟩ := (hasZeroRun_iff_decomp n a g).mp hrun
  have hmod : (2 ^ (a + g) * q + u) % 2 ^ a = u := by
    rw [pow_add, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  rw [hmod,
    show 2 ^ (a + g) * q + u = 2 ^ (a + t) * (2 ^ (g - t) * q) + u by
      rw [← mul_assoc, ← pow_add, show a + t + (g - t) = a + g by omega],
    shadow (a + t) u]
  have hge : 1 ≤ g - t := by omega
  rw [show 2 ^ (g - t) = 2 * 2 ^ (g - t - 1) by rw [← pow_succ', Nat.sub_add_cancel hge],
    show 3 ^ oddCount (a + t) u * (2 * 2 ^ (g - t - 1) * q) + T^[a + t] u =
      2 * (3 ^ oddCount (a + t) u * 2 ^ (g - t - 1) * q) + T^[a + t] u by ring,
    Nat.mul_add_mod]

/-- **Zero-run odd-step count decoupling.** All `a + g` parities of `n` are determined solely
by the low `a` bits `n % 2^a`. -/
theorem zeroRun_window_oddCount_decoupled (n a g : ℕ) (hrun : HasZeroRun n a g) :
    oddCount (a + g) n = oddCount (a + g) (n % 2 ^ a) := by
  obtain ⟨q, u, hu, rfl⟩ := (hasZeroRun_iff_decomp n a g).mp hrun
  have hmod : (2 ^ (a + g) * q + u) % 2 ^ a = u := by
    rw [pow_add, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  rw [hmod]
  exact oddCountG_shadow 3 2 (a + g) u q

/-- **Zero-run local odd-streak bound.** If `n` has a run of `g` zeros starting at bit `a`,
any odd streak of length `j ≤ g` beginning at step `a` satisfies
`2^j ≤ 3^(oddCount a (n % 2^a)) ≤ 3^a`. -/
theorem zeroRun_window_streak_bound (n a g j : ℕ) (hrun : HasZeroRun n a g) (hj : j ≤ g)
    (hstreak : ∀ i < j, T^[a + i] n % 2 = 1) :
    2 ^ j ≤ 3 ^ oddCount a (n % 2 ^ a) ∧ 3 ^ oddCount a (n % 2 ^ a) ≤ 3 ^ a := by
  have hlow : ∀ i < j, T^[a + i] (n % 2 ^ a) % 2 = 1 := fun i hi => by
    rw [← zeroRun_window_parity_decoupled n a g i hrun (by omega)]
    exact hstreak i hi
  have hdvd : 2 ^ j ∣ T^[a] (n % 2 ^ a) + 1 := by
    rw [← all_odd_iff]
    intro i hi
    rw [← iterate_add_apply']
    exact hlow i hi
  have hlt := shadow_remainder_lt a (n % 2 ^ a) (Nat.mod_lt _ (by positivity))
  refine ⟨?_, Nat.pow_le_pow_right (by norm_num) (oddCountG_le 3 2 a _)⟩
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Exact crash law on `3^K - 1`.** For `K ≥ 1`, `3^K - 1` has 0 initial odd steps and
undergoes exactly `v = v₂(3^K - 1)` halvings (`1` for odd `K`, `2 + v₂(K)` for even `K > 0`),
landing on the odd number `(3^K - 1) / 2^v`. -/
theorem three_pow_sub_one_crash_sharp (K : ℕ) (hK : 1 ≤ K) :
    let v := padicValNat 2 (3 ^ K - 1)
    (∀ i < v, T^[i] (3 ^ K - 1) % 2 = 0) ∧
    T^[v] (3 ^ K - 1) = (3 ^ K - 1) / 2 ^ v ∧
    T^[v] (3 ^ K - 1) % 2 = 1 := by
  set v := padicValNat 2 (3 ^ K - 1)
  have h3 : 3 ≤ 3 ^ K := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hdvd : 2 ^ v ∣ 3 ^ K - 1 := v2_pow_dvd (3 ^ K - 1)
  obtain ⟨hevs, hval⟩ := halvings_of_dvd v (3 ^ K - 1) hdvd
  have hodd : ((3 ^ K - 1) / 2 ^ v) % 2 = 1 := by
    by_contra hne
    have h2 : 2 ∣ (3 ^ K - 1) / 2 ^ v := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, hm⟩ := h2
    have hdv1 : 2 ^ (v + 1) ∣ 3 ^ K - 1 := by
      refine ⟨m, ?_⟩
      have hback := Nat.mul_div_cancel' hdvd
      rw [hm] at hback
      rw [← hback, pow_succ]; ring
    exact v2_pow_succ_not_dvd (by omega) hdv1
  exact ⟨hevs, hval, by rw [hval]; exact hodd⟩

/-- **Sharpness on `3^K - 2`.** For `K ≥ 1`, `3^K - 2` has exact odd streak length
`v₂(3^K - 1)` (`1` for odd `K`, `2 + v₂(K)` for even `K > 0`). -/
theorem three_pow_sub_two_streak_sharp (K : ℕ) (hK : 1 ≤ K) :
    (∀ i < padicValNat 2 (3 ^ K - 1), T^[i] (3 ^ K - 2) % 2 = 1) ∧
    T^[padicValNat 2 (3 ^ K - 1)] (3 ^ K - 2) % 2 = 0 := by
  have h3 : 3 ≤ 3 ^ K := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have heq : (3 ^ K - 2) + 1 = 3 ^ K - 1 := by omega
  have h := streak_exact (3 ^ K - 2)
  rwa [heq] at h

/-- **Family 2c exact Mersenne coalescence law.** `2^a * 3^K - 1` takes `a` consecutive odd
steps and lands on `3^(a + K) - 1 = T^(a + K)(2^(a + K) - 1)` — explaining why all pairs
`(a, K)` with the same `a + K` coalesce onto the identical Mersenne orbit. -/
theorem two_pow_mul_three_pow_sub_one_coalesces (a K : ℕ) :
    padicValNat 2 ((2 ^ a * 3 ^ K - 1) + 1) = a ∧
    T^[a] (2 ^ a * 3 ^ K - 1) = 3 ^ (a + K) - 1 ∧
    T^[a] (2 ^ a * 3 ^ K - 1) = T^[a + K] (2 ^ (a + K) - 1) := by
  have hpos : 1 ≤ 2 ^ a * 3 ^ K := Nat.mul_pos (by positivity) (by positivity)
  have hodd : 3 ^ K % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hv : padicValNat 2 ((2 ^ a * 3 ^ K - 1) + 1) = a := by
    rw [Nat.sub_add_cancel hpos, v2_mul (by positivity) (by positivity),
      v2_two_pow a, v2_of_odd hodd, Nat.add_zero]
  have hrun : T^[a] (2 ^ a * 3 ^ K - 1) = 3 ^ (a + K) - 1 := by
    have h := odd_run a (3 ^ K) (Nat.one_le_pow _ _ (by norm_num))
    rw [mul_comm (3 ^ K) (2 ^ a)] at h
    rw [h, mul_comm (3 ^ K) (3 ^ a), ← pow_add]
  exact ⟨hv, hrun, by rw [hrun, mersenne_escape]⟩

/-- **Family 1a horizon & crash law (`2^L + 2^a - 1`).** For `L > a`, `T^a(2^L + 2^a - 1)` is
`3^a * 2^(L - a) + (3^a - 1)`, which is immediately even (0 post-horizon odd steps). -/
theorem two_pow_add_two_pow_sub_one_horizon (L a : ℕ) (hLa : a < L) :
    T^[a] (2 ^ L + 2 ^ a - 1) = 3 ^ a * 2 ^ (L - a) + (3 ^ a - 1) ∧
    (1 ≤ a → T^[a] (2 ^ L + 2 ^ a - 1) % 2 = 0) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hpow : 2 ^ L = 2 ^ a * 2 ^ (L - a) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hLa)]
  have e : 2 ^ L + 2 ^ a - 1 = 2 ^ a * 2 ^ (L - a) + (2 ^ a - 1) := by
    rw [hpow]; omega
  have hT : T^[a] (2 ^ L + 2 ^ a - 1) = 3 ^ a * 2 ^ (L - a) + (3 ^ a - 1) := by
    rw [e, shadow a (2 ^ a - 1), mersenne_oddCount, mersenne_escape]
  refine ⟨hT, fun ha => ?_⟩
  rw [hT]
  have hge : 1 ≤ L - a := by omega
  have hev1 : 2 ^ (L - a) % 2 = 0 := by
    rw [show 2 ^ (L - a) = 2 * 2 ^ (L - a - 1) by rw [← pow_succ', Nat.sub_add_cancel hge]]
    exact Nat.mul_mod_right 2 _
  have hmul : (3 ^ a * 2 ^ (L - a)) % 2 = 0 := by rw [Nat.mul_mod, hev1]; simp
  have hodd3 : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h3 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Family 1a exact 1-step crash when `a` is odd and `L ≥ a + 2`. -/
theorem two_pow_add_two_pow_sub_one_crash_odd (L a : ℕ) (hodd : a % 2 = 1) (hL : a + 2 ≤ L) :
    padicValNat 2 (T^[a] (2 ^ L + 2 ^ a - 1)) = 1 := by
  rw [(two_pow_add_two_pow_sub_one_horizon L a (by omega)).1]
  have h4 : 4 ∣ 2 ^ (L - a) := by
    rw [show 2 ^ (L - a) = 4 * 2 ^ (L - a - 2) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (L - a - 2) = L - a by omega]]
    exact dvd_mul_right 4 _
  obtain ⟨k, hk⟩ := h4
  have hmod := (three_pow_mod_four a).2 hodd
  have h3 : 3 ≤ 3 ^ a := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hk, show 3 ^ a * (4 * k) = 4 * (3 ^ a * k) by ring]
  exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)

/-- Family 1a exact Mersenne-matching crash when `a > 0` is even and `L - a > 2 + v₂(a)`. -/
theorem two_pow_add_two_pow_sub_one_crash_even (L a : ℕ)
    (hpos : 0 < a) (hev : a % 2 = 0) (hgap : 2 + padicValNat 2 a < L - a) :
    padicValNat 2 (T^[a] (2 ^ L + 2 ^ a - 1)) = 2 + padicValNat 2 a := by
  rw [(two_pow_add_two_pow_sub_one_horizon L a (by omega)).1]
  set v := 2 + padicValNat 2 a
  have hv_eq : padicValNat 2 (3 ^ a - 1) = v := v2_three_pow_sub_one_even_full a hpos hev
  have h3 : 9 ≤ 3 ^ a := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdvd_s : 2 ^ v ∣ 3 ^ a - 1 := by rw [← hv_eq]; exact v2_pow_dvd (3 ^ a - 1)
  have hndvd_s : ¬ 2 ^ (v + 1) ∣ 3 ^ a - 1 := by
    rw [← hv_eq]; exact v2_pow_succ_not_dvd (by omega)
  have hdvd_hi : 2 ^ (v + 1) ∣ 3 ^ a * 2 ^ (L - a) :=
    (Nat.pow_dvd_pow 2 hgap).trans (dvd_mul_left _ _)
  have hdvd1 : 2 ^ v ∣ 3 ^ a * 2 ^ (L - a) + (3 ^ a - 1) :=
    dvd_add ((Nat.pow_dvd_pow 2 (by omega)).trans hdvd_hi) hdvd_s
  have hndvd2 : ¬ 2 ^ (v + 1) ∣ 3 ^ a * 2 ^ (L - a) + (3 ^ a - 1) := fun h =>
    hndvd_s ((Nat.dvd_add_right hdvd_hi).mp h)
  exact v2_eq_of_dvd_not_dvd (by omega) hdvd1 hndvd2

/-- **Family 1b horizon law (`2^L - 2^a - 1`).** For `a + 2 ≤ L`, `T^a(2^L - 2^a - 1)` equals
`3^a * (2^(L - a) - 1) - 1`. -/
theorem two_pow_sub_two_pow_sub_one_horizon (L a : ℕ) (hL : a + 2 ≤ L) :
    T^[a] (2 ^ L - 2 ^ a - 1) = 3 ^ a * (2 ^ (L - a) - 1) - 1 := by
  have hLa : 4 ≤ 2 ^ (L - a) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1a : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h13 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hpow : 2 ^ L = 2 ^ a * 2 ^ (L - a) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hgeL : 2 ^ a + 1 ≤ 2 ^ L := by
    rw [hpow]
    have : 2 ^ a * 4 ≤ 2 ^ a * 2 ^ (L - a) := Nat.mul_le_mul_left _ hLa
    omega
  have e : 2 ^ L - 2 ^ a - 1 = 2 ^ a * (2 ^ (L - a) - 2) + (2 ^ a - 1) := by
    have hmul : 2 ^ a * (2 ^ (L - a) - 2) + 2 ^ a + 2 ^ a = 2 ^ a * 2 ^ (L - a) := by
      have : 2 ^ a * (2 ^ (L - a) - 2) + 2 ^ a * 2 = 2 ^ a * (2 ^ (L - a) - 2 + 2) := by ring
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
    omega
  rw [e, shadow a (2 ^ a - 1), mersenne_oddCount, mersenne_escape]
  have hmul3 : 3 ^ a * (2 ^ (L - a) - 2) + 3 ^ a = 3 ^ a * (2 ^ (L - a) - 1) := by
    have hsub : (2 ^ (L - a) - 2) + 1 = 2 ^ (L - a) - 1 := by omega
    calc 3 ^ a * (2 ^ (L - a) - 2) + 3 ^ a = 3 ^ a * ((2 ^ (L - a) - 2) + 1) := by ring
      _ = 3 ^ a * (2 ^ (L - a) - 1) := by rw [hsub]
  omega

/-- **Family 1b bounded tiny-crash law (`2^L - 2^a - 1`).** For `a + 3 ≤ L`, `2^L - 2^a - 1`
NEVER suffers a long post-horizon crash: its exact crash length is `1` (even `a`) or `2`
(odd `a`) — explaining why `2^78 - 2^73 - 1` (`a = 73` odd) escapes after just 2 halvings! -/
theorem two_pow_sub_two_pow_sub_one_crash (L a : ℕ) (hL : a + 3 ≤ L) :
    (a % 2 = 0 → padicValNat 2 (T^[a] (2 ^ L - 2 ^ a - 1)) = 1) ∧
    (a % 2 = 1 → padicValNat 2 (T^[a] (2 ^ L - 2 ^ a - 1)) = 2) := by
  rw [two_pow_sub_two_pow_sub_one_horizon L a (by omega)]
  have h8 : 8 ∣ 2 ^ (L - a) := by
    rw [show 2 ^ (L - a) = 8 * 2 ^ (L - a - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (L - a - 3) = L - a by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨k, hk⟩ := h8
  have hkpos : 1 ≤ k := by
    have hpos : 0 < 2 ^ (L - a) := by positivity
    omega
  have h3pos : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hprod_ge : 3 ^ a + 2 ≤ 8 * (3 ^ a * k) := by nlinarith
  have hval : 3 ^ a * (2 ^ (L - a) - 1) - 1 = 8 * (3 ^ a * k) - (3 ^ a + 1) := by
    rw [hk]
    have h1 : 3 ^ a * (8 * k - 1) + 3 ^ a = 8 * (3 ^ a * k) := by
      have : 3 ^ a * (8 * k - 1) + 3 ^ a = 3 ^ a * (8 * k - 1 + 1) := by ring
      rw [Nat.sub_add_cancel (by omega)] at this
      linarith
    omega
  rw [hval]
  constructor
  · intro hev
    have hmod := (three_pow_mod_four a).1 hev
    exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)
  · intro hodd
    have hmod := (three_pow_mod_eight a).2 hodd
    exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)

/-- **Family 2b bounded initial streak (`3^K + 2^a`).** For every `a ≥ 3`, the initial odd
streak of `3^K + 2^a` is capped at `v₂(3^K + 1) ≤ 2` (`1` if `K` even, `2` if `K` odd). -/
theorem three_pow_add_two_pow_streak_bound (K a : ℕ) (ha : 3 ≤ a) :
    padicValNat 2 ((3 ^ K + 2 ^ a) + 1) = padicValNat 2 (3 ^ K + 1) ∧
    padicValNat 2 ((3 ^ K + 2 ^ a) + 1) ≤ 2 := by
  have h8 : 8 ∣ 2 ^ a := by
    rw [show 2 ^ a = 8 * 2 ^ (a - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (a - 3) = a by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨k, hk⟩ := h8
  rcases Nat.mod_two_eq_zero_or_one K with hev | hodd
  · have hv := v2_three_pow_add_one_even K hev
    have hmod := (three_pow_mod_four K).1 hev
    have hval : padicValNat 2 ((3 ^ K + 2 ^ a) + 1) = 1 := by
      rw [hk]
      refine v2_eq_of_dvd_not_dvd (Nat.succ_pos _) ?_ ?_
      · rw [pow_one, Nat.dvd_iff_mod_eq_zero]; omega
      · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
    omega
  · have hv := v2_three_pow_add_one_odd K hodd
    have hmod := (three_pow_mod_eight K).2 hodd
    have hval : padicValNat 2 ((3 ^ K + 2 ^ a) + 1) = 2 := by
      rw [hk]
      refine v2_eq_of_dvd_not_dvd (Nat.succ_pos _) ?_ ?_
      · rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
      · rw [show (2 : ℕ) ^ 3 = 8 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
    omega

/-- **Family 2b bounded initial streak (`3^K - 2^a`).** For every `a ≥ 3` with `2^a ≤ 3^K`,
the initial odd streak of `3^K - 2^a` is likewise capped at `v₂(3^K + 1) ≤ 2`. -/
theorem three_pow_sub_two_pow_streak_bound (K a : ℕ) (ha : 3 ≤ a) (hle : 2 ^ a ≤ 3 ^ K) :
    padicValNat 2 ((3 ^ K - 2 ^ a) + 1) = padicValNat 2 (3 ^ K + 1) ∧
    padicValNat 2 ((3 ^ K - 2 ^ a) + 1) ≤ 2 := by
  have h8 : 8 ∣ 2 ^ a := by
    rw [show 2 ^ a = 8 * 2 ^ (a - 3) by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (a - 3) = a by omega]]
    exact dvd_mul_right 8 _
  obtain ⟨k, hk⟩ := h8
  rcases Nat.mod_two_eq_zero_or_one K with hev | hodd
  · have hv := v2_three_pow_add_one_even K hev
    have hmod := (three_pow_mod_four K).1 hev
    have hval : padicValNat 2 ((3 ^ K - 2 ^ a) + 1) = 1 := by
      rw [hk] at hle ⊢; exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)
    omega
  · have hv := v2_three_pow_add_one_odd K hodd
    have hmod := (three_pow_mod_eight K).2 hodd
    have hval : padicValNat 2 ((3 ^ K - 2 ^ a) + 1) = 2 := by
      rw [hk] at hle ⊢; exact v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)
    omega

/-- **Family 2a odd case (`(3^K - 1)/2` for odd `K`).** Always odd with exact odd streak `1`. -/
theorem half_three_pow_sub_one_odd_streak (K : ℕ) (hodd : K % 2 = 1) :
    ((3 ^ K - 1) / 2) % 2 = 1 ∧ padicValNat 2 ((3 ^ K - 1) / 2 + 1) = 1 := by
  have hmod := (three_pow_mod_eight K).2 hodd
  have h3 : 3 ≤ 3 ^ K := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hval : padicValNat 2 ((3 ^ K - 1) / 2 + 1) = 1 :=
    v2_eq_of_dvd_not_dvd (by omega) (by omega) (by omega)
  exact ⟨by omega, hval⟩

/-- **Family 2a even case (`(3^K - 1)/2` for even `K > 0`).** Immediately even with exact
halving count `1 + v₂(K)`. -/
theorem half_three_pow_sub_one_even_crash (K : ℕ) (hpos : 0 < K) (hev : K % 2 = 0) :
    ((3 ^ K - 1) / 2) % 2 = 0 ∧ padicValNat 2 ((3 ^ K - 1) / 2) = 1 + padicValNat 2 K := by
  have hmod := (three_pow_mod_four K).1 hev
  have h3 : 9 ≤ 3 ^ K := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2dvd : 2 ∣ 3 ^ K - 1 := by omega
  have hv := v2_three_pow_sub_one_even_full K hpos hev
  have hmul : 2 * ((3 ^ K - 1) / 2) = 3 ^ K - 1 := Nat.mul_div_cancel' h2dvd
  have hv2 : padicValNat 2 (2 * ((3 ^ K - 1) / 2)) = 1 + padicValNat 2 ((3 ^ K - 1) / 2) :=
    v2_mul_two (by omega)
  rw [hmul, hv] at hv2
  exact ⟨by omega, by omega⟩

/-! ## 5. Pillar 3: Exact post-horizon carry-bias equidistribution & control comparison -/

private theorem odd_pow_coprime_two_pow (p K j : ℕ) (hp : p % 2 = 1) :
    Nat.Coprime (p ^ K) (2 ^ j) := by
  have hc : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  exact (hc.pow_left K).pow_right j

/-- **Exact linear bijection mod `2^j`.** For any odd multiplier `p`, any `K, r, j`, and any
target residue `y < 2^j`, there is a unique class `m₀ < 2^j` such that
`(p^K * m + r) % 2^j = y ↔ m % 2^j = m₀`. -/
theorem odd_mul_add_mod_bijection (p K r j y : ℕ) (hp : p % 2 = 1) (hy : y < 2 ^ j) :
    ∃! m₀, m₀ < 2 ^ j ∧ ∀ m, (p ^ K * m + r) % 2 ^ j = y ↔ m % 2 ^ j = m₀ := by
  set M := 2 ^ j
  have hM : 0 < M := by positivity
  have hcop : Nat.Coprime (p ^ K) M := odd_pow_coprime_two_pow p K j hp
  have hinv : ∃ u, (p ^ K * u) % M = 1 % M := by
    have hbez : ((Nat.gcd (p ^ K) M : ℕ) : ℤ) =
        (p ^ K : ℤ) * Nat.gcdA (p ^ K) M + (M : ℤ) * Nat.gcdB (p ^ K) M :=
      Nat.gcd_eq_gcd_ab (p ^ K) M
    rw [hcop.gcd_eq_one] at hbez
    set u := ((Nat.gcdA (p ^ K) M % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
    have hu_cast : (u : ℤ) = (Nat.gcdA (p ^ K) M % (M : ℤ) + (M : ℤ)) % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    refine ⟨u, ?_⟩
    have hcongr : ((p ^ K * u : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (M : ℤ)] := by
      rw [Nat.cast_mul, hu_cast]
      have h1 : (p ^ K : ℤ) * ((Nat.gcdA (p ^ K) M % (M : ℤ) + (M : ℤ)) % (M : ℤ)) ≡
          (p ^ K : ℤ) * Nat.gcdA (p ^ K) M [ZMOD (M : ℤ)] := by
        refine Int.ModEq.mul_left _ ?_
        rw [Int.ModEq, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
      have h2 : (p ^ K : ℤ) * Nat.gcdA (p ^ K) M ≡ (1 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Nat.gcdB (p ^ K) M, ?_⟩
        have hbez' : (1 : ℤ) = (p ^ K : ℤ) * Nat.gcdA (p ^ K) M + (M : ℤ) * Nat.gcdB (p ^ K) M := by
          simpa using hbez
        linarith
      exact h1.trans h2
    have hmod_z : ((p ^ K * u : ℕ) : ℤ) % (M : ℤ) = (1 : ℤ) % (M : ℤ) := hcongr
    exact_mod_cast hmod_z
  obtain ⟨u, hu⟩ := hinv
  set diff := (y + M - r % M) % M
  set m₀ := (u * diff) % M
  have hm₀_lt : m₀ < M := Nat.mod_lt _ hM
  have hsol : (p ^ K * m₀ + r) % M = y := by
    have h1 : (p ^ K * m₀) % M = diff := by
      calc (p ^ K * m₀) % M
            = (p ^ K * (u * diff)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((p ^ K * u) * diff) % M := by rw [mul_assoc]
        _ = ((p ^ K * u) % M * (diff % M)) % M := by rw [Nat.mul_mod]
        _ = (1 % M * (diff % M)) % M := by rw [hu]
        _ = (1 * diff) % M := by rw [← Nat.mul_mod]
        _ = diff % M := by rw [one_mul]
        _ = diff := Nat.mod_eq_of_lt (Nat.mod_lt _ hM)
    have hrmod : r % M < M := Nat.mod_lt _ hM
    calc (p ^ K * m₀ + r) % M
          = ((p ^ K * m₀) % M + r % M) % M := by rw [Nat.add_mod]
      _ = (diff + r % M) % M := by rw [h1]
      _ = ((y + M - r % M) % M + r % M) % M := rfl
      _ = ((y + M - r % M) + r % M) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (y + M) % M := by rw [Nat.sub_add_cancel (by omega)]
      _ = y % M := Nat.add_mod_right y M
      _ = y := Nat.mod_eq_of_lt hy
  have hiff : ∀ m, (p ^ K * m + r) % M = y ↔ m % M = m₀ := fun m => by
    constructor
    · intro hm
      have hmul : (p ^ K * m) % M = (p ^ K * m₀) % M := by
        have h1 : ((p ^ K * m) % M + r % M) % M = ((p ^ K * m₀) % M + r % M) % M := by
          rw [← Nat.add_mod, ← Nat.add_mod, hm, hsol]
        have ha := Nat.mod_lt (p ^ K * m) hM
        have hb := Nat.mod_lt (p ^ K * m₀) hM
        have hc := Nat.mod_lt r hM
        set A := (p ^ K * m) % M
        set B := (p ^ K * m₀) % M
        set C := r % M
        change (A + C) % M = (B + C) % M at h1
        have hAC : (A + C < M ∧ (A + C) % M = A + C) ∨ (M ≤ A + C ∧ (A + C) % M = A + C - M) := by
          by_cases h : A + C < M
          · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
          · right
            have hle : M ≤ A + C := by omega
            have hlt : A + C - M < M := by omega
            refine ⟨hle, ?_⟩
            calc (A + C) % M = ((A + C - M) + M) % M := by rw [Nat.sub_add_cancel hle]
              _ = (A + C - M) % M := Nat.add_mod_right _ M
              _ = A + C - M := Nat.mod_eq_of_lt hlt
        have hBC : (B + C < M ∧ (B + C) % M = B + C) ∨ (M ≤ B + C ∧ (B + C) % M = B + C - M) := by
          by_cases h : B + C < M
          · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
          · right
            have hle : M ≤ B + C := by omega
            have hlt : B + C - M < M := by omega
            refine ⟨hle, ?_⟩
            calc (B + C) % M = ((B + C - M) + M) % M := by rw [Nat.sub_add_cancel hle]
              _ = (B + C - M) % M := Nat.add_mod_right _ M
              _ = B + C - M := Nat.mod_eq_of_lt hlt
        rcases hAC with ⟨_, hAC⟩ | ⟨_, hAC⟩ <;> rcases hBC with ⟨_, hBC⟩ | ⟨_, hBC⟩ <;>
          (rw [hAC, hBC] at h1; omega)
      calc m % M = (1 * m) % M := by rw [one_mul]
        _ = (1 % M * (m % M)) % M := by rw [Nat.mul_mod]
        _ = ((p ^ K * u) % M * (m % M)) % M := by rw [← hu]
        _ = (p ^ K * u * m) % M := by rw [← Nat.mul_mod]
        _ = (u * (p ^ K * m)) % M := by ring_nf
        _ = (u % M * ((p ^ K * m) % M)) % M := by rw [Nat.mul_mod]
        _ = (u % M * ((p ^ K * m₀) % M)) % M := by rw [hmul]
        _ = (u * (p ^ K * m₀)) % M := by rw [← Nat.mul_mod]
        _ = (p ^ K * u * m₀) % M := by ring_nf
        _ = ((p ^ K * u) % M * (m₀ % M)) % M := by rw [Nat.mul_mod]
        _ = (1 % M * (m₀ % M)) % M := by rw [hu]
        _ = (1 * m₀) % M := by rw [← Nat.mul_mod]
        _ = m₀ := by rw [one_mul, Nat.mod_eq_of_lt hm₀_lt]
    · intro hm
      have hmul : (p ^ K * m) % M = (p ^ K * m₀) % M := by
        calc (p ^ K * m) % M = ((p ^ K % M) * (m % M)) % M := Nat.mul_mod _ _ _
          _ = ((p ^ K % M) * (m₀ % M)) % M := by rw [hm, Nat.mod_eq_of_lt hm₀_lt]
          _ = (p ^ K * m₀) % M := (Nat.mul_mod _ _ _).symm
      rw [Nat.add_mod, hmul, ← Nat.add_mod, hsol]
  refine ⟨m₀, ⟨hm₀_lt, hiff⟩, fun m₁ ⟨_, h1⟩ => ?_⟩
  have := (h1 m₀).mp ((hiff m₀).mpr (Nat.mod_eq_of_lt hm₀_lt))
  rw [Nat.mod_eq_of_lt hm₀_lt] at this
  exact this.symm

/-- **Post-horizon residue equidistribution.** For EVERY odd multiplier `p`, EVERY shadow `s`,
and EVERY target residue `y < 2^j`, among `m < 2^j * M`, exactly `M` multipliers satisfy
`((Tg p c)^[B] (2^B m + s)) % 2^j = y`. -/
theorem post_horizon_residue_card (p c : ℕ) (hp : p % 2 = 1) (B s j M y : ℕ) (hy : y < 2 ^ j) :
    ((Finset.range (2 ^ j * M)).filter
      (fun m => (Tg p c)^[B] (2 ^ B * m + s) % 2 ^ j = y)).card = M := by
  obtain ⟨m₀, ⟨hm₀, hiff⟩, _⟩ :=
    odd_mul_add_mod_bijection p (oddCountG p c B s) ((Tg p c)^[B] s) j y hp hy
  have hfilt : (Finset.range (2 ^ j * M)).filter
      (fun m => (Tg p c)^[B] (2 ^ B * m + s) % 2 ^ j = y) =
      (Finset.range (2 ^ j * M)).filter (fun m => m % 2 ^ j = m₀) := by
    ext m
    simp only [Finset.mem_filter, (shadow_general p c B s m).2]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hiff m).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hiff m).mpr h2⟩⟩
  rw [hfilt]
  exact card_residue_class (2 ^ j) m₀ M hm₀

/-- **Exact zero marginal post-horizon parity bias.** For EVERY odd multiplier `p`, EVERY
shadow `s`, and EVERY post-horizon step `i`, among `m < 2^(i+1) * M`, exactly half (`2^i * M`)
have `(Tg p c)^[B + i] (2^B m + s)` odd and exactly half have it even. -/
theorem post_horizon_parity_zero_bias (p c : ℕ) (hp : p % 2 = 1) (B s i M : ℕ) :
    ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 1)).card = 2 ^ i * M ∧
    ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 0)).card = 2 ^ i * M := by
  have hodd : ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 1)).card = 2 ^ i * M := by
    let e0 : ℕ → ℕ := fun k => 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i
    let e1 : ℕ → ℕ := fun k => e0 k + 2 ^ i
    let pick : ℕ → ℕ := fun k =>
      if (Tg p c)^[B + i] (2 ^ B * e0 k + s) % 2 = 1 then e0 k else e1 k
    have he0_lt : ∀ k < 2 ^ i * M, e0 k < 2 ^ (i + 1) * M := fun k hk => by
      have hq : k / 2 ^ i < M := Nat.div_lt_of_lt_mul (mul_comm (2 ^ i) M ▸ hk)
      have hr : k % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
      show 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i < 2 ^ (i + 1) * M
      have hmul_le : 2 ^ (i + 1) * (k / 2 ^ i + 1) ≤ 2 ^ (i + 1) * M := Nat.mul_le_mul_left _ hq
      have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
      rw [mul_add, mul_one] at hmul_le
      omega
    have he1_lt : ∀ k < 2 ^ i * M, e1 k < 2 ^ (i + 1) * M := fun k hk => by
      have hq : k / 2 ^ i < M := Nat.div_lt_of_lt_mul (mul_comm (2 ^ i) M ▸ hk)
      have hr : k % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
      show 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i < 2 ^ (i + 1) * M
      have hmul_le : 2 ^ (i + 1) * (k / 2 ^ i + 1) ≤ 2 ^ (i + 1) * M := Nat.mul_le_mul_left _ hq
      have h2 : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
      rw [mul_add, mul_one] at hmul_le
      omega
    have he0_mod : ∀ k, e0 k % 2 ^ i = k % 2 ^ i := fun k => by
      show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i) % 2 ^ i = k % 2 ^ i
      rw [pow_succ, mul_assoc, Nat.mul_add_mod, Nat.mod_mod]
    have he1_mod : ∀ k, e1 k % 2 ^ i = k % 2 ^ i := fun k => by
      show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i) % 2 ^ i = k % 2 ^ i
      rw [show 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i =
        2 ^ i * (2 * (k / 2 ^ i) + 1) + k % 2 ^ i by rw [pow_succ]; ring,
        Nat.mul_add_mod, Nat.mod_mod]
    have he0_div : ∀ k, e0 k / 2 ^ i = 2 * (k / 2 ^ i) := fun k => by
      show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i) / 2 ^ i = 2 * (k / 2 ^ i)
      rw [pow_succ, mul_assoc, Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.add_zero]
    have he1_div : ∀ k, e1 k / 2 ^ i = 2 * (k / 2 ^ i) + 1 := fun k => by
      show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i) / 2 ^ i = 2 * (k / 2 ^ i) + 1
      rw [show 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i =
        2 ^ i * (2 * (k / 2 ^ i) + 1) + k % 2 ^ i by rw [pow_succ]; ring,
        Nat.mul_add_div (by positivity),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.add_zero]
    have hflip : ∀ k, (Tg p c)^[B + i] (2 ^ B * e1 k + s) % 2 =
        ((Tg p c)^[B + i] (2 ^ B * e0 k + s) + 1) % 2 := fun k => by
      have hp1 := post_parity_step p c hp B s i (k % 2 ^ i) (e1 k) (he1_mod k)
      have hp0 := post_parity_step p c hp B s i (k % 2 ^ i) (e0 k) (he0_mod k)
      rw [he1_div k] at hp1
      rw [he0_div k] at hp0
      omega
    have himg : (Finset.range (2 ^ (i + 1) * M)).filter
        (fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 1) =
        (Finset.range (2 ^ i * M)).image pick := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, hpar⟩
        have hq : m / 2 ^ (i + 1) < M := Nat.div_lt_of_lt_mul (mul_comm (2 ^ (i + 1)) M ▸ hm)
        have hr : m % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
        let k := 2 ^ i * (m / 2 ^ (i + 1)) + m % 2 ^ i
        have hk_lt : k < 2 ^ i * M := by
          show 2 ^ i * (m / 2 ^ (i + 1)) + m % 2 ^ i < 2 ^ i * M
          have hmul_le : 2 ^ i * (m / 2 ^ (i + 1) + 1) ≤ 2 ^ i * M := Nat.mul_le_mul_left _ hq
          rw [mul_add, mul_one] at hmul_le
          omega
        have hk_div : k / 2 ^ i = m / 2 ^ (i + 1) := by
          show (2 ^ i * (m / 2 ^ (i + 1)) + m % 2 ^ i) / 2 ^ i = m / 2 ^ (i + 1)
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
        have hk_mod : k % 2 ^ i = m % 2 ^ i := by
          show (2 ^ i * (m / 2 ^ (i + 1)) + m % 2 ^ i) % 2 ^ i = m % 2 ^ i
          rw [Nat.mul_add_mod, Nat.mod_mod]
        have hdm := Nat.div_add_mod m (2 ^ (i + 1))
        have hrm : m % 2 ^ (i + 1) = m % 2 ^ i ∨ m % 2 ^ (i + 1) = m % 2 ^ i + 2 ^ i := by
          have h1 := Nat.mod_pow_succ (x := m) (b := 2) (k := i)
          rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h2 | h2 <;> rw [h2] at h1
          · left; simpa using h1
          · right; simpa [mul_one, add_comm] using h1
        have hm_cases : m = e0 k ∨ m = e1 k := by
          rcases hrm with hrm | hrm
          · left; show m = 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i
            rw [hk_div, hk_mod, ← hrm, hdm]
          · right; show m = 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i
            rw [hk_div, hk_mod, add_assoc, ← hrm, hdm]
        refine ⟨k, hk_lt, ?_⟩
        dsimp only [pick]
        rcases hm_cases with hm0 | hm1
        · rw [← hm0, ite_eq_left_iff]; intro hc; exact absurd hpar hc
        · have hf := hflip k
          rw [← hm1] at hf
          have h0ne : ¬ (Tg p c)^[B + i] (2 ^ B * e0 k + s) % 2 = 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h h0ne), ← hm1]
      · rintro ⟨k, hk, rfl⟩
        dsimp only [pick]
        split_ifs with h0
        · exact ⟨he0_lt k hk, h0⟩
        · have hf := hflip k
          exact ⟨he1_lt k hk, by omega⟩
    rw [himg, Finset.card_image_of_injOn, Finset.card_range]
    intro k1 _ k2 _ heq
    have hmod_pick : ∀ k, pick k % 2 ^ i = k % 2 ^ i := fun k => by
      dsimp only [pick]; split_ifs
      · exact he0_mod k
      · exact he1_mod k
    have hdiv_pick : ∀ k, pick k / 2 ^ (i + 1) = k / 2 ^ i := fun k => by
      dsimp only [pick]; split_ifs
      · show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i) / 2 ^ (i + 1) = k / 2 ^ i
        have hr : k % 2 ^ i < 2 ^ (i + 1) :=
          lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
      · show (2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i) / 2 ^ (i + 1) = k / 2 ^ i
        have hr : k % 2 ^ i + 2 ^ i < 2 ^ (i + 1) := by
          have := Nat.mod_lt k (by positivity : 0 < 2 ^ i)
          rw [pow_succ]; omega
        rw [show 2 ^ (i + 1) * (k / 2 ^ i) + k % 2 ^ i + 2 ^ i =
          2 ^ (i + 1) * (k / 2 ^ i) + (k % 2 ^ i + 2 ^ i) by ring,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
    have h1 : k1 % 2 ^ i = k2 % 2 ^ i := by rw [← hmod_pick k1, ← hmod_pick k2, heq]
    have h2 : k1 / 2 ^ i = k2 / 2 ^ i := by rw [← hdiv_pick k1, ← hdiv_pick k2, heq]
    rw [← Nat.div_add_mod k1 (2 ^ i), ← Nat.div_add_mod k2 (2 ^ i), h1, h2]
  refine ⟨hodd, ?_⟩
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ (i + 1) * M))
    (p := fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 1)
  have h0eq : (Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 0) =
      (Finset.range (2 ^ (i + 1) * M)).filter
        (fun m => ¬ (Tg p c)^[B + i] (2 ^ B * m + s) % 2 = 1) := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  rw [h0eq]
  rw [hodd, Finset.card_range] at hcomp
  have h2M : 2 ^ (i + 1) * M = 2 * (2 ^ i * M) := by rw [pow_succ]; ring
  omega

/-- **Exact geometric(`1/2`) post-horizon odd-streak distribution.**
For every shadow `s` and every streak length `j`, among `m < 2^(j+1) * M`, **exactly `M`**
multipliers have post-horizon odd streak *exactly* `j` (`v₂(3^K m + T^B s + 1) = j`). -/
theorem post_horizon_exact_streak_card (B s j M : ℕ) :
    ((Finset.range (2 ^ (j + 1) * M)).filter
      (fun m => padicValNat 2 (3 ^ oddCount B s * m + T^[B] s + 1) = j)).card = M := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlt : 2 ^ j - 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have hiff : ∀ m, padicValNat 2 (3 ^ oddCount B s * m + T^[B] s + 1) = j ↔
      T^[B] (2 ^ B * m + s) % 2 ^ (j + 1) = 2 ^ j - 1 := fun m => by
    rw [shadow B s]
    set x := 3 ^ oddCount B s * m + T^[B] s
    have hpow2 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    constructor
    · intro hv
      have hdvd : 2 ^ j ∣ x + 1 := by rw [← hv]; exact v2_pow_dvd (x + 1)
      have hndvd : ¬ 2 ^ (j + 1) ∣ x + 1 := by rw [← hv]; exact v2_pow_succ_not_dvd (by omega)
      obtain ⟨k, hk⟩ := hdvd
      have hodd : k % 2 = 1 := by
        by_contra hev
        have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨k', rfl⟩ := h2
        exact hndvd ⟨k', by rw [hk, pow_succ]; ring⟩
      have hq : x = 2 ^ (j + 1) * (k / 2) + (2 ^ j - 1) := by
        set k' := k / 2
        have hk2 : k = 2 * k' + 1 := by omega
        have hx1 : x + 1 = 2 ^ (j + 1) * k' + 2 ^ j := by
          calc x + 1 = 2 ^ j * k := hk
            _ = 2 ^ j * (2 * k' + 1) := by rw [hk2]
            _ = 2 ^ (j + 1) * k' + 2 ^ j := by rw [hpow2]; ring
        omega
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · intro hmod
      have hdm := Nat.div_add_mod x (2 ^ (j + 1))
      rw [hmod] at hdm
      have hx1 : x + 1 = 2 ^ (j + 1) * (x / 2 ^ (j + 1)) + 2 ^ j := by omega
      have hdvd : 2 ^ j ∣ x + 1 :=
        ⟨2 * (x / 2 ^ (j + 1)) + 1, by rw [hx1, hpow2]; ring⟩
      have hndvd : ¬ 2 ^ (j + 1) ∣ x + 1 := by
        intro h
        have h0 := Nat.mod_eq_zero_of_dvd h
        rw [hx1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow2]; omega)] at h0
        omega
      exact v2_eq_of_dvd_not_dvd (by omega) hdvd hndvd
  have hfilt : (Finset.range (2 ^ (j + 1) * M)).filter
      (fun m => padicValNat 2 (3 ^ oddCount B s * m + T^[B] s + 1) = j) =
      (Finset.range (2 ^ (j + 1) * M)).filter
        (fun m => T^[B] (2 ^ B * m + s) % 2 ^ (j + 1) = 2 ^ j - 1) := by
    ext m; simp only [Finset.mem_filter, hiff]
  rw [hfilt]
  exact post_horizon_residue_card 3 2 (by norm_num) B s (j + 1) M (2 ^ j - 1) hlt

/-- **Exact binary carry-bit distribution law.** For any odd multiplier `p`, any `K, r, j, M`,
the number of multipliers `m < 2^j * M` where adding `(p^K * m) + r` generates a binary carry
out of bit `j - 1` (`carryAt j (p^K * m) r = 1`) is **EXACTLY `(r % 2^j) * M`**. -/
theorem carry_add_exact_count (p K r j M : ℕ) (hp : p % 2 = 1) :
    ((Finset.range (2 ^ j * M)).filter
      (fun m => carryAt j (p ^ K * m) r = 1)).card = (r % 2 ^ j) * M := by
  set P := 2 ^ j
  set rj := r % P
  have hP : 0 < P := by positivity
  have hrj : rj < P := Nat.mod_lt r hP
  have hcarry_iff : ∀ m, carryAt j (p ^ K * m) r = 1 ↔ P - rj ≤ (p ^ K * m) % P := fun m => by
    show ((p ^ K * m) % P + rj) / P = 1 ↔ P - rj ≤ (p ^ K * m) % P
    have hxm : (p ^ K * m) % P < P := Nat.mod_lt _ hP
    constructor
    · intro h
      have hge : P ≤ (p ^ K * m) % P + rj := by
        by_contra hlt; push Not at hlt
        rw [Nat.div_eq_of_lt hlt] at h; omega
      omega
    · intro h
      have hlo : P ≤ (p ^ K * m) % P + rj := by omega
      have hhi : (p ^ K * m) % P + rj < 2 * P := by omega
      have hq := Nat.div_add_mod ((p ^ K * m) % P + rj) P
      have hrm := Nat.mod_lt ((p ^ K * m) % P + rj) hP
      have hge1 : 1 ≤ ((p ^ K * m) % P + rj) / P := (Nat.one_le_div_iff hP).mpr hlo
      have hlt2 : ((p ^ K * m) % P + rj) / P < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
  have hfib : (Finset.range (P * M)).filter (fun m => carryAt j (p ^ K * m) r = 1) =
      (Finset.Ico (P - rj) P).biUnion
        (fun y => (Finset.range (P * M)).filter (fun m => (p ^ K * m) % P = y)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hc⟩
      exact ⟨(p ^ K * m) % P, ⟨(hcarry_iff m).mp hc, Nat.mod_lt _ hP⟩, hm, rfl⟩
    · rintro ⟨y, ⟨hy1, _⟩, hm, rfl⟩
      exact ⟨hm, (hcarry_iff m).mpr hy1⟩
  rw [hfib, Finset.card_biUnion]
  · have heach : ∀ y ∈ Finset.Ico (P - rj) P,
        ((Finset.range (P * M)).filter (fun m => (p ^ K * m) % P = y)).card = M := fun y hy => by
      have hy_lt : y < P := (Finset.mem_Ico.mp hy).2
      obtain ⟨m₀, ⟨hm₀, hiff⟩, _⟩ := odd_mul_add_mod_bijection p K 0 j y hp hy_lt
      have heq : (Finset.range (P * M)).filter (fun m => (p ^ K * m) % P = y) =
          (Finset.range (P * M)).filter (fun m => m % P = m₀) := by
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hiff m).mp (by simpa using h2)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, by simpa using (hiff m).mpr h2⟩⟩
      rw [heq]
      exact card_residue_class P m₀ M hm₀
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      Nat.sub_sub_self (le_of_lt hrj)]
  · intro y1 _ y2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_filter] at hm1 hm2
    exact hne (hm1.2.symm.trans hm2.2)

/-- When `2^j ∣ r`, the carry into bit `j` is identically `0` for every `m` — yet by
`post_horizon_parity_zero_bias`, the post-horizon parity stream remains 100% unbiased. -/
theorem carry_zero_when_divisible (p K r j m : ℕ) (hdvd : 2 ^ j ∣ r) :
    carryAt j (p ^ K * m) r = 0 := by
  unfold carryAt
  rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]

/-- **Control comparison (`3n+1`, `3n-1`, `5n+1`).** All three maps obey the exact same
zero-bias post-horizon parity equidistribution theorem: local carry mixing is multiplier-blind. -/
theorem controls_post_horizon_zero_bias (B s i M : ℕ) :
    ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg 3 2)^[B + i] (2 ^ B * m + s) % 2 = 1)).card = 2 ^ i * M ∧
    ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg 3 1)^[B + i] (2 ^ B * m + s) % 2 = 1)).card = 2 ^ i * M ∧
    ((Finset.range (2 ^ (i + 1) * M)).filter
      (fun m => (Tg 5 3)^[B + i] (2 ^ B * m + s) % 2 = 1)).card = 2 ^ i * M :=
  ⟨(post_horizon_parity_zero_bias 3 2 (by norm_num) B s i M).1,
   (post_horizon_parity_zero_bias 3 1 (by norm_num) B s i M).1,
   (post_horizon_parity_zero_bias 5 3 (by norm_num) B s i M).1⟩

/-! ## 6. Kernel-checked `> 2^71` worked witnesses from Pillar 2 -/

/-- **Family 1b algebraic record (`2^78 - 2^73 - 1`, 78 bits).**
Pure algebraic low-complement start beating Wave 13F's `0.6177/bit` peak gain (`0.6333/bit`,
peak `+49.365` bits at step `144`, 66 steps past its 78-bit horizon): confirms the exact
2-step crash after step `73`, the post-horizon peak `> 2^49 * n₀`, crossing `< 2^71` at
shortcut step `329`, and return to `1` at frozen step `1094`. -/
theorem worked_cosparse_record :
    2 ^ 78 - 2 ^ 73 - 1 = 292786721937918003249151 ∧
    2 ^ 71 ≤ 292786721937918003249151 ∧
    T^[73] 292786721937918003249151 % 4 = 0 ∧
    T^[75] 292786721937918003249151 % 2 = 1 ∧
    2 ^ 49 * 292786721937918003249151 < T^[144] 292786721937918003249151 ∧
    T^[329] 292786721937918003249151 = 1919983568423780541713 ∧
    1919983568423780541713 < 2 ^ 71 ∧
    Collatz.iter 1094 292786721937918003249151 = 1 := by
  decide +kernel

/-- **Family 4a peak-gain beam-search record (72 bits, `0.6722/bit`).**
Beats Wave 13F's `0.6177/bit` by `+8.8%` (`+48.136` bits at step `85`), crosses `< 2^71` at
step `386`, and reaches `1` at frozen step `1080`. -/
theorem worked_beam_gain_record :
    2 ^ 71 ≤ 3603960565806965719039 ∧
    3603960565806965719039 < 2 ^ 72 ∧
    2 ^ 48 * 3603960565806965719039 < T^[85] 3603960565806965719039 ∧
    T^[386] 3603960565806965719039 = 1993731180209325666875 ∧
    1993731180209325666875 < 2 ^ 71 ∧
    Collatz.iter 1080 3603960565806965719039 = 1 := by
  decide +kernel

/-- **Family 4a glide beam-search record (72 bits, `8.067/bit`).**
Beats Wave 13F's `6.350/bit` by `+27.0%` (glide `573` steps, peak `+47.251` bits at step `116`),
crosses `< 2^71` at step `573`, and reaches `1` at frozen step `1462`. -/
theorem worked_beam_glide_record :
    2 ^ 71 ≤ 2403166474460333080575 ∧
    2403166474460333080575 < 2 ^ 72 ∧
    2 ^ 47 * 2403166474460333080575 < T^[116] 2403166474460333080575 ∧
    T^[573] 2403166474460333080575 = 1353222764439789115334 ∧
    1353222764439789115334 < 2 ^ 71 ∧
    Collatz.iter 1462 2403166474460333080575 = 1 := by
  decide +kernel

/-- **Family 2b near-power-of-3 witness (`3^48 - 2`, 77 bits).**
Crosses `< 2^71` at shortcut step `53` and returns to `1` at frozen step `495`. -/
theorem worked_near_pow3_record :
    3 ^ 48 - 2 = 79766443076872509863359 ∧
    2 ^ 71 ≤ 79766443076872509863359 ∧
    T^[53] 79766443076872509863359 = 1823341840652210404520 ∧
    1823341840652210404520 < 2 ^ 71 ∧
    Collatz.iter 495 79766443076872509863359 = 1 := by
  decide +kernel

end Collatz.Wave14F

/-! ## Axiom audit: every public theorem -/

#print axioms Collatz.Wave14F.bit_lt_two
#print axioms Collatz.Wave14F.bit_add_mul_two_pow_lo
#print axioms Collatz.Wave14F.bit_add_mul_two_pow_hi
#print axioms Collatz.Wave14F.popcount_zero
#print axioms Collatz.Wave14F.popcount_of_ne_zero
#print axioms Collatz.Wave14F.popcount_two_mul
#print axioms Collatz.Wave14F.popcount_two_mul_add_one
#print axioms Collatz.Wave14F.popcount_mul_two_pow
#print axioms Collatz.Wave14F.popcount_add_mul_two_pow
#print axioms Collatz.Wave14F.popcount_two_pow
#print axioms Collatz.Wave14F.popcount_two_pow_sub_one
#print axioms Collatz.Wave14F.hasZeroRun_iff_decomp
#print axioms Collatz.Wave14F.three_pow_le_two_pow_of_17_27
#print axioms Collatz.Wave14F.three_pow_le_two_pow_of_41_65
#print axioms Collatz.Wave14F.three_pow_lt_two_pow_of_le
#print axioms Collatz.Wave14F.block_no_carry_general
#print axioms Collatz.Wave14F.block_carry_isolation_general
#print axioms Collatz.Wave14F.block_carry_isolation
#print axioms Collatz.Wave14F.block_bit_decoupling_lo
#print axioms Collatz.Wave14F.block_bit_decoupling_hi
#print axioms Collatz.Wave14F.popcount_block_isolated
#print axioms Collatz.Wave14F.popcount_horizon_block_isolated
#print axioms Collatz.Wave14F.sparse_mul_popcount
#print axioms Collatz.Wave14F.sparse_horizon_popcount
#print axioms Collatz.Wave14F.sparse_horizon_no_carry_at_gap
#print axioms Collatz.Wave14F.v2_add_two_pow_mul_eq
#print axioms Collatz.Wave14F.v2_add_two_pow_mul_cancel
#print axioms Collatz.Wave14F.sparse_block_post_horizon_streak_exact
#print axioms Collatz.Wave14F.low_zero_gap_post_horizon_streak_cap
#print axioms Collatz.Wave14F.low_zero_gap_long_chain_iff
#print axioms Collatz.Wave14F.halvings_of_dvd
#print axioms Collatz.Wave14F.sparse_immediate_halvings
#print axioms Collatz.Wave14F.v2_three_pow_sub_one_odd
#print axioms Collatz.Wave14F.v2_three_pow_add_one_even
#print axioms Collatz.Wave14F.v2_three_pow_add_one_odd
#print axioms Collatz.Wave14F.v2_three_pow_sub_one_even
#print axioms Collatz.Wave14F.v2_three_pow_sub_one_even_full
#print axioms Collatz.Wave14F.zeroRun_initial_streak_cap
#print axioms Collatz.Wave14F.zeroRun_mersenne_sharp
#print axioms Collatz.Wave14F.zeroRun_window_parity_decoupled
#print axioms Collatz.Wave14F.zeroRun_window_oddCount_decoupled
#print axioms Collatz.Wave14F.zeroRun_window_streak_bound
#print axioms Collatz.Wave14F.three_pow_sub_one_crash_sharp
#print axioms Collatz.Wave14F.three_pow_sub_two_streak_sharp
#print axioms Collatz.Wave14F.two_pow_mul_three_pow_sub_one_coalesces
#print axioms Collatz.Wave14F.two_pow_add_two_pow_sub_one_horizon
#print axioms Collatz.Wave14F.two_pow_add_two_pow_sub_one_crash_odd
#print axioms Collatz.Wave14F.two_pow_add_two_pow_sub_one_crash_even
#print axioms Collatz.Wave14F.two_pow_sub_two_pow_sub_one_horizon
#print axioms Collatz.Wave14F.two_pow_sub_two_pow_sub_one_crash
#print axioms Collatz.Wave14F.three_pow_add_two_pow_streak_bound
#print axioms Collatz.Wave14F.three_pow_sub_two_pow_streak_bound
#print axioms Collatz.Wave14F.half_three_pow_sub_one_odd_streak
#print axioms Collatz.Wave14F.half_three_pow_sub_one_even_crash
#print axioms Collatz.Wave14F.odd_mul_add_mod_bijection
#print axioms Collatz.Wave14F.post_horizon_residue_card
#print axioms Collatz.Wave14F.post_horizon_parity_zero_bias
#print axioms Collatz.Wave14F.post_horizon_exact_streak_card
#print axioms Collatz.Wave14F.carry_add_exact_count
#print axioms Collatz.Wave14F.carry_zero_when_divisible
#print axioms Collatz.Wave14F.controls_post_horizon_zero_bias
#print axioms Collatz.Wave14F.worked_cosparse_record
#print axioms Collatz.Wave14F.worked_beam_gain_record
#print axioms Collatz.Wave14F.worked_beam_glide_record
#print axioms Collatz.Wave14F.worked_near_pow3_record
