import Collatz.Wave28.SturmianMahlerCarryAndMultiDefect
import Collatz.Wave23.HammingWeightStoppingAndBranching
import Mathlib.Data.Nat.Choose.Basic

/-!
# Wave 29B — Zero-Density Low-`popcount`/Low-Complexity Orbits via Benford's Law, Exact T13 Sturmian `bitLen`-Walk Coupling, Universal Excess-Drift Sublinear-Run Refutations & Astronomical `aperSeq` Floor

This module deepens Test 15 directly on frozen `Collatz.iter` (`Collatz/Statement.lean`) across
two pillars, building on Wave 28B's Benford leading-prefix law, T13 exponential Sturmian windows,
and multi-defect `aperSeq` coupled recurrence:

## Pillar 1 — Zero-Density Low-`popcount`, Low-`zeroCount` & Low-Transition Steps + Exact T13 Sturmian `bitLen`-Walk Coupling
- **`divergent_low_popcount_zero_density`:** For EVERY odd divergent orbit `x₀` with `c_∞ < ∞`
  (`Summable (syrTerm x₀)`) and EVERY fixed bound `B : ℕ`, the asymptotic natural density of
  `{K : popcount (syrOdd x₀ K) ≤ B}` is **identically `0`** (via prefix monotonicity
  `popcount (x / 2^{bitLen x - b}) ≤ popcount x` + Benford's law + binomial tail decay).
- **`divergent_low_zeros_and_transitions_zero_density`:** By the same Benford leading-prefix
  mechanism (plus an exact Gray-code bijection `w ↦ (w ^^^ (w / 2)) - 2^{b - 1}` for binary
  `01`/`10` run boundaries), BOTH `{K : zeroCount (syrOdd x₀ K) ≤ B}` and
  `{K : bitTransitions (syrOdd x₀ K) ≤ B}` have **asymptotic natural density `0`** for every `B : ℕ`.
- **`divergent_t13_sturmian_bitlen_walk_coupling`:** Combines exact bit-length conservation
  `bitLen (x_{a + L}) - bitLen (x_a) = L + syrMsbWindow x₀ a L - (S_{a + L} - S_a)` with Wave 28B's
  T13 exponential windows `[K', K' + W')` (`W' ≥ c_win · β^{K / 9} ≥ c_win · β^{K / 10}`) to lock
  the `bitLen` walk to `L · log₂ 3 - (S_{a + L} - S_a)` with **`< 1` error** (and exact `± 1`
  equal-length `bitLen + S` balance) across every subwindow `[a, a + L) ⊆ [K', K' + W')`.

## Pillar 2 — Universal Excess-Drift Global Integrality Lock, Critical-Drift `O(log K)`-Run Shadow Refutation, Astronomical `aperSeq` Floor & Honest Wall
- **`divergent_excess_drift_sublinear_run_obstruction`:** Exact universal excess-drift integrality
  lock `L · S(p) + 1 ≤ (K · log₂ 3 - S_K) + log₂(syrScaled x₀ K) + log₂(D + C)` (with explicit
  harmonic-sum bound `log₂ x₀ + (1 / (3 ln 2)) ∑_{j < K} 1 / x_j`), sharpening under `c_∞ < ∞` to
  `L · S(p) + 1 < (K · log₂ 3 - S_K) + log₂(D · c_∞ + C)` whenever `2^{S_K} ≤ 3^K` — ruling out
  ARBITRARILY SLOW sublinear runs (`O(log K)`, `O(log log K)`, `O(√K)`) whenever
  `L_m · S(p) - (K_m · log₂ 3 - S_{K_m}) → +∞` — plus an unconditional (`c_∞ = ∞` allowed!) cap
  via Wave 26B's sub-exponential Euler product.
- **`wave29b_kills_critical_drift_sublinear_shadow`:** Explicit `{1, 2}`-valued, strictly aperiodic,
  critical-drift (`S_K / K → log₂ 3`), automatically finite-`c_∞` shadow `critSubSeq` whose
  `[1, 2]`-runs have **logarithmic length `L_m = 2^m = log₂ K_m`** (`L_m / K_m → 0`, evading
  Wave 26B's `0.196 K`, Wave 27B's `0.0284 K`, and every `Ω(√K)` cap by an unbounded factor!),
  proved **100% unconditionally impossible** for EVERY odd `x₀` and EVERY shift `K₀` on frozen
  `Collatz.iter`.
- **`aperSeq_forces_astronomical_start_past_barina`:** Extends Wave 28B's coupled recurrence
  `9^{4m + 2} q_m = 2^{12m + 17} q_{m + 1} + 5` down to `m = 0`, proves exact `3^{8m + 4}` modular
  locking `3^{8m + 4} ∣ (2^{12m + 17} q_{m + 1} + 5)` for all `m ≥ 0`, and derives **100%
  unconditionally on frozen `Collatz.iter`**:
  - Pure `m = 0..15` product floor at `K₀ = 0` (`q₁₆ ≥ 5`): **`q₀ > 2^{91}`** and **`x₀ > 2^{95}`**
    (`> 2^{24}×` past Bařina's `2^{71}` frontier!),
  - Modular `3^{124}`-boosted floor at `m = 15` (`q₁₆ > 2^{197}`): **`q₀ > 2^{286}`** and
    **`x₀ > 2^{290}`** (`> 2^{219}×` past `2^{71}`!) at `K₀ = 0`, AND for **arbitrary shift `K₀`**,
    **`q₁ > 2^{275}`** and **`syrOdd x₀ (K₀ + 5) > 2^{292}`**!
- **`wave29b_honest_wall`:** Proves (1) the exact `3n - 1` `5`-cycle contrast where `popcount ≤ 3`,
  `zeroCount ≤ 1`, and `bitTransitions ≤ 2` ALL have **asymptotic density `1`**, and (2) that
  `aperSeq` (`L ≤ 2 √K + 2`, linear excess `E_K ≈ 0.085 K`) still evades Pillar 2's excess-drift
  lock `3 L_m - E_{K_m} → +∞` for all `K ≥ 5500` (`3 L < K log₂ 3 - aperSum K`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave23.HammingWeightStoppingAndBranching
  (popcount popcount_zero popcount_one popcount_two_mul popcount_two_mul_add_one
   popcount_add_mul_pow2_of_lt popcount_add_pow2_of_lt popcount_pow2_sub_one)
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave26.GlobalIntegralityAndCarryDivergence
open Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling
open Collatz.Wave28.SturmianMahlerCarryAndMultiDefect
open Filter Topology
open scoped Classical

/-! ## Section 0: Public Definitions & Shared Elementary Helpers -/

section SharedDefsAndHelpers

/-- Number of `0`-bits in the binary representation of `n` (`bitLen n - popcount n`). -/
def zeroCount (n : ℕ) : ℕ :=
  bitLen n - popcount n

/-- Number of binary `01` / `10` bit transitions inside the `bitLen n`-bit representation of `n`. -/
def bitTransitions (n : ℕ) : ℕ :=
  ((Finset.range (bitLen n - 1)).filter (fun i => n.testBit i ≠ n.testBit (i + 1))).card

/-- Count of odd Syracuse steps `k < N` with `popcount (syrOdd x₀ k) ≤ B`. -/
def lowPopcountCount (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => popcount (syrOdd x₀ k) ≤ B)).card

/-- Count of odd Syracuse steps `k < N` with `zeroCount (syrOdd x₀ k) ≤ B`. -/
def lowZeroCount (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => zeroCount (syrOdd x₀ k) ≤ B)).card

/-- Count of odd Syracuse steps `k < N` with `bitTransitions (syrOdd x₀ k) ≤ B`. -/
def lowTransitionCount (x₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => bitTransitions (syrOdd x₀ k) ≤ B)).card

/-- Count of `3n - 1` odd steps `k < N` with `popcount (syrMinusIter k y₀) ≤ B`. -/
def lowPopcountCountMinus (y₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => popcount (syrMinusIter k y₀) ≤ B)).card

/-- Count of `3n - 1` odd steps `k < N` with `zeroCount (syrMinusIter k y₀) ≤ B`. -/
def lowZeroCountMinus (y₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => zeroCount (syrMinusIter k y₀) ≤ B)).card

/-- Count of `3n - 1` odd steps `k < N` with `bitTransitions (syrMinusIter k y₀) ≤ B`. -/
def lowTransitionCountMinus (y₀ B N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun k => bitTransitions (syrMinusIter k y₀) ≤ B)).card

/-- Sturmian MSB-carry count on the contiguous window `[a, a + L)`. -/
noncomputable def sturmianMsbCount (θ : ℝ) (a L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun r => sturmianMsb θ (a + r) = true)).card

/-- Smooth critical-drift target curve `f(k) = k log₂ 3 - 2 log₂(k + 8) + 6` (`f(0) = 0`). -/
noncomputable def critTarget (k : ℕ) : ℝ :=
  (k : ℝ) * (Real.log 3 / Real.log 2) -
    2 * (Real.log ((k + 8 : ℕ) : ℝ) / Real.log 2) + 6

/-- Base `{1, 2}`-valued critical-drift sequence `⌊f(k + 1)⌋₊ - ⌊f(k)⌋₊`. -/
noncomputable def critBaseVal (k : ℕ) : ℕ :=
  ⌊critTarget (k + 1)⌋₊ - ⌊critTarget k⌋₊

/-- Explicit strictly aperiodic critical-drift `{1, 2}`-valued shadow with logarithmic `[1, 2]`-runs
`L_m = 2^m = log₂ K_m` at `K_m = 2^{2^m}` (`m ≥ 3`). -/
noncomputable def critSubSeq (k : ℕ) : ℕ :=
  let m := Nat.log 2 (Nat.log 2 k)
  if 3 ≤ m ∧ 2 ^ 2 ^ m ≤ k ∧ k < 2 ^ 2 ^ m + 2 * 2 ^ m then
    if k % 2 = 0 then 1 else 2
  else
    critBaseVal k

/-- Cumulative valuation sum `∑_{k < K} critSubSeq k`. -/
noncomputable def critSubSum (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, critSubSeq k

private theorem log_two_pos_29b : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem log2_three_gt_one_29b : (1 : ℝ) < Real.log 3 / Real.log 2 := by
  rw [one_lt_div log_two_pos_29b]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private theorem log2_three_lt_two_29b : Real.log 3 / Real.log 2 < 2 := by
  rw [div_lt_iff₀ log_two_pos_29b]
  have h : Real.log 3 < Real.log (2 ^ 2 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

private theorem log2_three_gt_19_12_29b : (19 / 12 : ℝ) < Real.log 3 / Real.log 2 := by
  have hlog2 := log_two_pos_29b
  have hpow : (2 : ℝ) ^ 19 < (3 : ℝ) ^ 12 := by norm_num
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  rw [div_lt_div_iff₀ (by norm_num) hlog2]
  linarith

private theorem log2_three_lt_8_5_29b : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hlog2 := log_two_pos_29b
  have hpow : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  rw [div_lt_div_iff₀ hlog2 (by norm_num)]
  linarith

private theorem three_pow_odd_29b (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem twoVal_of_odd_29b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_29b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_29b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_29b hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_29b hodd]
      simpa using hodd

private theorem syr_spec_29b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_29b (Nat.succ_pos (3 * x))

private theorem syrOdd_add_29b (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_29b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_29b x k 1

private theorem syrOdd_odd_29b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syr_spec_29b x).2

private theorem syrOdd_pos_29b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_29b hx k; omega

private theorem syrValSum_add_29b (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrVal x + syrValSum (syr x) (a + b) =
      (syrVal x + syrValSum (syr x) a) + syrValSum (syrOdd (syr x) a) b
    rw [ih (syr x)]
    omega

private theorem syrValSum_succ_29b (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  simpa [syrValSum, syrCValSum] using syrValSum_add_29b x k 1

private theorem syrScaled_pos_29b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    0 < syrScaled x₀ K := by
  have hge := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
  have hx0 : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  linarith

private theorem syrScaled_log_id_29b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
      (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
        Real.log (syrScaled x₀ K) / Real.log 2 := by
  have hlog2 := log_two_pos_29b
  have hxk : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_29b hx₀ K
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (syrValSum x₀ K) := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hsc : syrScaled x₀ K = (2 : ℝ) ^ (syrValSum x₀ K) / (3 : ℝ) ^ K * (syrOdd x₀ K : ℝ) := rfl
  have hlog_sc : Real.log (syrScaled x₀ K) =
      (syrValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 + Real.log (syrOdd x₀ K : ℝ) := by
    rw [hsc, Real.log_mul (div_pos h2 h3).ne' hxk.ne', Real.log_div h2.ne' h3.ne',
        Real.log_pow, Real.log_pow]
  field_simp [hlog2.ne']
  linarith

end SharedDefsAndHelpers

/-! ## Section 1: Pillar 1 — Zero-Density Low-`popcount`, Low-`zeroCount`, Low-`bitTransitions` & Exact T13 Sturmian `bitLen`-Walk Coupling -/

section Pillar1BenfordZeroDensityAndBitLenWalk

private theorem popcount_le_of_lt_two_pow {n m : ℕ} (hn : n < 2 ^ m) : popcount n ≤ m := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [popcount_zero]
  | succ m ih =>
    have hdiv : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    have hih := ih hdiv
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have heq : n = 2 * (n / 2) := by omega
      rw [heq, popcount_two_mul]; omega
    · have heq : n = 2 * (n / 2) + 1 := by omega
      rw [heq, popcount_two_mul_add_one]; omega

private theorem popcount_le_bitLen (n : ℕ) : popcount n ≤ bitLen n := by
  by_cases hn : n = 0
  · subst hn; simp [popcount_zero, bitLen]
  · exact popcount_le_of_lt_two_pow (lt_two_pow_bitLen (by omega))

private theorem popcount_eq_card_testBit {n m : ℕ} (hn : n < 2 ^ m) :
    popcount n = ((Finset.range m).filter (fun i => n.testBit i = true)).card := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [popcount_zero]
  | succ m ih =>
    have hdiv : n / 2 < 2 ^ m := by rw [pow_succ'] at hn; omega
    have hih := ih hdiv
    -- Split `Finset.range (m + 1)` into `{0}` and `{j + 1 | j < m}`
    have hsplit : (Finset.range (m + 1)).filter (fun i => n.testBit i = true) =
        ((Finset.range 1).filter (fun i => n.testBit i = true)) ∪
          (((Finset.range m).filter (fun j => (n / 2).testBit j = true)).image Nat.succ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases i with
      | zero =>
        simp only [Nat.succ_ne_zero, and_false, exists_false, or_false]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      | succ j =>
        simp only [Nat.lt_one_iff, Nat.succ_ne_zero, false_and, false_or, Nat.succ_inj, exists_eq_right]
        rw [Nat.testBit_succ]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    have hdisj : Disjoint ((Finset.range 1).filter (fun i => n.testBit i = true))
        (((Finset.range m).filter (fun j => (n / 2).testBit j = true)).image Nat.succ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2 with ⟨j, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Nat.succ_injective, ← hih]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have h0 : n.testBit 0 = false := by rw [Nat.testBit_zero]; simp [hm]
      have hcard0 : ((Finset.range 1).filter (fun i => n.testBit i = true)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [h0]
      have heq : n = 2 * (n / 2) := by omega
      rw [hcard0, zero_add]
      conv_lhs => rw [heq, popcount_two_mul]
    · have h1 : n.testBit 0 = true := by rw [Nat.testBit_zero]; simp [hm]
      have hcard1 : ((Finset.range 1).filter (fun i => n.testBit i = true)).card = 1 := by
        have hfilt : (Finset.range 1).filter (fun i => n.testBit i = true) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨by omega, h1⟩
        rw [hfilt, Finset.card_singleton]
      have heq : n = 2 * (n / 2) + 1 := by omega
      rw [hcard1]
      conv_lhs => rw [heq, popcount_two_mul_add_one]
      omega

/-- Exact binomial count of `m`-bit numbers with Hamming weight `j`. -/
private theorem card_range_two_pow_popcount_eq (m j : ℕ) :
    ((Finset.range (2 ^ m)).filter (fun y => popcount y = j)).card = Nat.choose m j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero =>
      have hfilt : (Finset.range (2 ^ 0)).filter (fun y => popcount y = 0) = {0} := by
        ext y; simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · rintro rfl; exact ⟨by omega, popcount_zero⟩
      rw [hfilt, Finset.card_singleton, Nat.choose_zero_right]
    | succ j =>
      rw [Nat.choose_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy
      have hy0 : y = 0 := by simp at hy; omega
      subst hy0; simp [popcount_zero]
  | succ m ih =>
    set ev := ((Finset.range (2 ^ m)).filter (fun q => popcount q = j)).image (fun q => 2 * q)
    set od := if j = 0 then ∅
      else ((Finset.range (2 ^ m)).filter (fun q => popcount q = j - 1)).image (fun q => 2 * q + 1)
    have hunion : (Finset.range (2 ^ (m + 1))).filter (fun y => popcount y = j) = ev ∪ od := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨hy, hp⟩
        have hq_lt : y / 2 < 2 ^ m := by rw [pow_succ'] at hy; omega
        rcases Nat.mod_two_eq_zero_or_one y with hm | hm
        · left
          dsimp only [ev]
          rw [Finset.mem_image]
          refine ⟨y / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, ?_⟩, by omega⟩
          have heq : y = 2 * (y / 2) := by omega
          rw [heq, popcount_two_mul] at hp; exact hp
        · right
          have heq : y = 2 * (y / 2) + 1 := by omega
          rw [heq, popcount_two_mul_add_one] at hp
          have hjne : j ≠ 0 := by omega
          dsimp only [od]
          simp only [hjne, ↓reduceIte, Finset.mem_image]
          exact ⟨y / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, by omega⟩, by omega⟩
      · rintro (hev | hod)
        · dsimp only [ev] at hev
          rcases Finset.mem_image.mp hev with ⟨q, hq, rfl⟩
          rcases Finset.mem_filter.mp hq with ⟨hq1, hq2⟩
          rw [Finset.mem_range] at hq1
          exact ⟨by rw [pow_succ']; omega, by rw [popcount_two_mul]; exact hq2⟩
        · dsimp only [od] at hod
          by_cases hj : j = 0
          · simp [hj] at hod
          · simp only [hj, ↓reduceIte, Finset.mem_image] at hod
            rcases hod with ⟨q, hq, rfl⟩
            rcases Finset.mem_filter.mp hq with ⟨hq1, hq2⟩
            rw [Finset.mem_range] at hq1
            exact ⟨by rw [pow_succ']; omega, by rw [popcount_two_mul_add_one]; omega⟩
    have hdisj : Disjoint ev od := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      dsimp only [ev, od] at hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨q₁, _, rfl⟩
      by_cases hj : j = 0
      · simp [hj] at hy2
      · simp only [hj, ↓reduceIte, Finset.mem_image] at hy2
        rcases hy2 with ⟨q₂, _, h⟩
        omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcard_ev : ev.card = Nat.choose m j := by
      dsimp only [ev]
      rw [Finset.card_image_of_injective _ (fun a b h => by omega), ih j]
    cases j with
    | zero =>
      have hcard_od : od.card = 0 := by simp [od]
      rw [hcard_ev, hcard_od, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ j' =>
      have hcard_od : od.card = Nat.choose m j' := by
        dsimp only [od]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), ih j']
      rw [hcard_ev, hcard_od, Nat.choose_succ_succ, add_comm]

/-- Exact binomial count of `m`-bit numbers with Hamming weight `≤ B`. -/
private theorem card_range_two_pow_popcount_le (m B : ℕ) :
    ((Finset.range (2 ^ m)).filter (fun y => popcount y ≤ B)).card =
      ∑ j ∈ Finset.range (B + 1), Nat.choose m j := by
  have hbi : (Finset.range (2 ^ m)).filter (fun y => popcount y ≤ B) =
      (Finset.range (B + 1)).biUnion (fun j => (Finset.range (2 ^ m)).filter (fun y => popcount y = j)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨hy, hp⟩; exact ⟨popcount y, by omega, hy, rfl⟩
    · rintro ⟨j, hj, hy, rfl⟩; exact ⟨hy, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (B + 1)) : Set ℕ)
      (fun j => (Finset.range (2 ^ m)).filter (fun y => popcount y = j)) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    exact hne (hy1.2.symm.trans hy2.2)
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ => card_range_two_pow_popcount_eq m j

/-- Elementary tail decay: `(∑_{j ≤ B} choose(m, j)) / 2^m → 0` as `m → ∞` for every fixed `B : ℕ`. -/
private theorem tendsto_binom_prefix_sum_div_two_pow_zero (B : ℕ) :
    Tendsto (fun m : ℕ => (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m)
      atTop (nhds 0) := by
  -- Show `choose m j ≤ m ^ j` and `(m + 1)^B / 2^m → 0` via `choose m (B + 1) ≤ 2^m`!
  have hchoose_le_pow : ∀ m j : ℕ, Nat.choose m j ≤ m ^ j := by
    intro m j
    have hmul : Nat.factorial j * Nat.choose m j ≤ m ^ j := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m j
    have hfac : 1 ≤ Nat.factorial j := Nat.factorial_pos j
    nlinarith
  have hsum_le : ∀ m : ℕ, (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) ≤
      ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B := by
    intro m
    calc ∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)
        ≤ ∑ _j ∈ Finset.range (B + 1), ((m + 1 : ℕ) : ℝ) ^ B := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjle : j ≤ B := by have := Finset.mem_range.mp hj; omega
          have h1 : (Nat.choose m j : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast hchoose_le_pow m j
          have h2 : (m : ℝ) ^ j ≤ ((m + 1 : ℕ) : ℝ) ^ j :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) (by push_cast; linarith) j
          have h3 : ((m + 1 : ℕ) : ℝ) ^ j ≤ ((m + 1 : ℕ) : ℝ) ^ B :=
            pow_le_pow_right₀ (by push_cast; linarith) hjle
          linarith
      _ = ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- For `m ≥ 2 * (B + 1)`: `(m / 2)^(B + 1) ≤ m.descFactorial (B + 1) = (B + 1)! * choose m (B + 1) ≤ (B + 1)! * 2^m`
  have hchoose_le_two_pow : ∀ m k : ℕ, Nat.choose m k ≤ 2 ^ m := by
    intro m k
    have hsum := Nat.sum_range_choose m
    by_cases hk : k < m + 1
    · rw [← hsum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  have hdesc_ge : ∀ m k : ℕ, 2 * k ≤ m → (m / 2) ^ k ≤ m.descFactorial k := by
    intro m k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h2k
      rw [Nat.descFactorial_succ, pow_succ']
      have hih := ih (by omega)
      have hfac : m / 2 ≤ m - k := by omega
      exact Nat.mul_le_mul hfac hih
  set C : ℝ := ((B + 1 : ℕ) : ℝ) * ((Nat.factorial (B + 1) : ℕ) : ℝ) * (3 : ℝ) ^ (B + 1)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hfac : 0 < Nat.factorial (B + 1) := Nat.factorial_pos (B + 1)
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (C / ε)
  refine ⟨max (max M0 (2 * (B + 1))) 4, fun m hm => ?_⟩
  have hm_M0 : M0 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm_2B : 2 * (B + 1) ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hm_4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnn : 0 ≤ (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m := by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  -- `(m + 1) ≤ 3 * (m / 2)` for `m ≥ 4`!
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ 3 * (m / 2))
  have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (B + 1) ≤ (3 : ℝ) ^ (B + 1) * ((m / 2 : ℕ) : ℝ) ^ (B + 1) := by
    calc ((m + 1 : ℕ) : ℝ) ^ (B + 1)
        ≤ (3 * ((m / 2 : ℕ) : ℝ)) ^ (B + 1) := pow_le_pow_left₀ (by positivity) hm1_le (B + 1)
      _ = (3 : ℝ) ^ (B + 1) * ((m / 2 : ℕ) : ℝ) ^ (B + 1) := mul_pow _ _ _
  have h2m_ge : ((m / 2 : ℕ) : ℝ) ^ (B + 1) ≤ ((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ m := by
    have hnat : (m / 2) ^ (B + 1) ≤ Nat.factorial (B + 1) * 2 ^ m := by
      calc (m / 2) ^ (B + 1)
          ≤ m.descFactorial (B + 1) := hdesc_ge m (B + 1) hm_2B
        _ = Nat.factorial (B + 1) * Nat.choose m (B + 1) := Nat.descFactorial_eq_factorial_mul_choose m (B + 1)
        _ ≤ Nat.factorial (B + 1) * 2 ^ m := Nat.mul_le_mul_left _ (hchoose_le_two_pow m (B + 1))
    exact_mod_cast hnat
  have hnum_le : ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B * (m : ℝ) ≤ C * (2 : ℝ) ^ m := by
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_succ : ((m + 1 : ℕ) : ℝ) ^ B * ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ (B + 1) := by
      rw [pow_succ]
    calc ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B * (m : ℝ)
        ≤ ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B * ((m + 1 : ℕ) : ℝ) := by
          gcongr
      _ = ((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (B + 1) := by rw [mul_assoc, hpow_succ]
      _ ≤ ((B + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (B + 1) * ((m / 2 : ℕ) : ℝ) ^ (B + 1)) := by gcongr
      _ ≤ ((B + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (B + 1) * (((Nat.factorial (B + 1) : ℕ) : ℝ) * (2 : ℝ) ^ m)) := by
          gcongr
      _ = C * (2 : ℝ) ^ m := by dsimp only [C]; ring
  have hdiv_le : (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m ≤ C / (m : ℝ) := by
    calc (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m
        ≤ (((B + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ B) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (hsum_le m) (by positivity)
      _ ≤ C / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]
          linarith
  have hCm_lt : C / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have hm_gt : C / ε < (m : ℝ) := by
      have : (M0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_M0
      linarith
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  linarith

/-- Unified Benford zero-density engine: any prefix-monotone property `P` whose count of qualifying
`b`-bit leading prefixes `w ∈ [2^{b-1}, 2^b)` is bounded by `∑_{j ≤ B} choose(b - 1, j)` has
**asymptotic natural density `0`** on EVERY finite-`c_∞` divergent orbit of frozen `Collatz.iter`. -/
private theorem zero_density_of_prefix_monotone {x₀ B : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) (hsum : Summable (syrTerm x₀))
    (P : ℕ → Prop) [DecidablePred P]
    (hmono : ∀ x b : ℕ, 1 ≤ b → b ≤ bitLen x → P x → P (x / 2 ^ (bitLen x - b)))
    (hcard : ∀ b : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter P).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  have hlog2 := log_two_pos_29b
  have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
  have hben := (divergent_benford_leading_prefix_law_and_syndeticity hx₀ hdiv hsum).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `b ≥ 1` so `(1 / Real.log 2) * (∑_{j ≤ B} choose(b - 1, j)) / 2^(b - 1) < ε / 2`
  have hdecay : Tendsto (fun m : ℕ =>
      (1 / Real.log 2) * ((∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m))
      atTop (nhds 0) := by
    simpa using (tendsto_binom_prefix_sum_div_two_pow_zero B).const_mul (1 / Real.log 2)
  obtain ⟨m, hm_lt⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2) (by linarith)
  set b : ℕ := m + 1
  have hb1 : 1 ≤ b := by omega
  have hm_bound : (1 / Real.log 2) * ((∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m) < ε / 2 := by
    have hd := hm_lt m le_rfl
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  set S : Finset ℕ := (Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter P
  -- Eventually `bitLen (syrOdd x₀ k) ≥ b`
  obtain ⟨K_bl, hK_bl⟩ := hescape (2 ^ b)
  have hbl_ge : ∀ k : ℕ, K_bl ≤ k → b ≤ bitLen (syrOdd x₀ k) := by
    intro k hk
    have hgt := hK_bl k hk
    have hlt := lt_two_pow_bitLen (syrOdd_pos_29b hx₀ k)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans hgt hlt)).le
  -- Bound the Benford sum over `S` by `< ε / 2`
  have hben_sum_lt : ∑ w ∈ S, (Real.log (1 + 1 / (w : ℝ)) / Real.log 2) < ε / 2 := by
    have hterm_le : ∀ w ∈ S, Real.log (1 + 1 / (w : ℝ)) / Real.log 2 ≤
        (1 / Real.log 2) / (2 : ℝ) ^ m := by
      intro w hw
      have hw_ico := (Finset.mem_filter.mp hw).1
      have hw_lo : 2 ^ m ≤ w := by simpa [b] using (Finset.mem_Ico.mp hw_ico).1
      have hw_pos : (0 : ℝ) < (w : ℝ) := by
        have : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos m) hw_lo
        exact_mod_cast this
      have hlog_le : Real.log (1 + 1 / (w : ℝ)) ≤ 1 / (w : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (w : ℝ))
        linarith
      have hinv_le : 1 / (w : ℝ) ≤ 1 / (2 : ℝ) ^ m :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw_lo)
      calc Real.log (1 + 1 / (w : ℝ)) / Real.log 2
          ≤ (1 / (2 : ℝ) ^ m) / Real.log 2 := div_le_div_of_nonneg_right (le_trans hlog_le hinv_le) hlog2.le
        _ = (1 / Real.log 2) / (2 : ℝ) ^ m := by ring
    have hcardR : (S.card : ℝ) ≤ ∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ) := by
      have hc := hcard b hb1
      simp only [b, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    calc ∑ w ∈ S, (Real.log (1 + 1 / (w : ℝ)) / Real.log 2)
        ≤ ∑ _w ∈ S, ((1 / Real.log 2) / (2 : ℝ) ^ m) := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * ((1 / Real.log 2) / (2 : ℝ) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) * ((1 / Real.log 2) / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (1 / Real.log 2) * ((∑ j ∈ Finset.range (B + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m) := by ring
      _ < ε / 2 := hm_bound
  -- Finite sum of Benford limits converges to `∑_{w ∈ S} log₂(1 + 1/w)`
  have hsum_tend : Tendsto (fun N : ℕ => ∑ w ∈ S, (benfordCount x₀ b w N : ℝ) / (N : ℝ))
      atTop (nhds (∑ w ∈ S, (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) := by
    have hgen : ∀ T : Finset ℕ, (∀ w ∈ T, 2 ^ (b - 1) ≤ w ∧ w < 2 ^ b) →
        Tendsto (fun N : ℕ => ∑ w ∈ T, (benfordCount x₀ b w N : ℝ) / (N : ℝ))
          atTop (nhds (∑ w ∈ T, (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a T ha ih =>
        intro hT
        have ha_b := hT a (Finset.mem_insert_self a T)
        have hT' := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
        have ha_t := (hben b a hb1 ha_b.1 ha_b.2).2
        have hadd := ha_t.add hT'
        simpa [Finset.sum_insert ha] using hadd
    exact hgen S fun w hw => Finset.mem_Ico.mp (Finset.mem_filter.mp hw).1
  have hKbl_tend : Tendsto (fun N : ℕ => (K_bl : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K_bl : ℝ) / δ)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by have := le_max_right N₀ 1; omega : 0 < N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    rw [div_lt_iff₀ hNpos]
    have hgt : (K_bl : ℝ) / δ < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
      linarith
    have := (div_lt_iff₀ hδ).mp hgt
    linarith
  have htot_tend : Tendsto (fun N : ℕ => (K_bl : ℝ) / (N : ℝ) + ∑ w ∈ S, (benfordCount x₀ b w N : ℝ) / (N : ℝ))
      atTop (nhds (0 + ∑ w ∈ S, (Real.log (1 + 1 / (w : ℝ)) / Real.log 2))) :=
    hKbl_tend.add hsum_tend
  rw [zero_add] at htot_tend
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htot_tend) (ε / 2) (by linarith)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnn : 0 ≤ (((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card : ℝ) / (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  -- Inclusion: `{k < N : P (x_k)} ⊆ range K_bl ∪ ⋃_{w ∈ S} {k < N : hasLeadingPrefix x_k b w}`
  have hcard_nat : ((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card ≤
      K_bl + ∑ w ∈ S, benfordCount x₀ b w N := by
    have hsub : (Finset.range N).filter (fun k => P (syrOdd x₀ k)) ⊆
        Finset.range K_bl ∪ S.biUnion (fun w => (Finset.range N).filter (fun k => hasLeadingPrefix (syrOdd x₀ k) b w = true)) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hPk⟩
      rw [Finset.mem_union]
      by_cases hkk : k < K_bl
      · exact Or.inl (Finset.mem_range.mpr hkk)
      · right
        have hbl := hbl_ge k (by omega)
        set x := syrOdd x₀ k
        have hx_pos : 0 < x := syrOdd_pos_29b hx₀ k
        set w := x / 2 ^ (bitLen x - b)
        have hw_lo : 2 ^ (b - 1) ≤ w := by
          dsimp only [w]
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add,
              show b - 1 + (bitLen x - b) = bitLen x - 1 by omega]
          exact two_pow_bitLen_sub_one_le hx_pos
        have hw_hi : w < 2 ^ b := by
          dsimp only [w]
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
              show b + (bitLen x - b) = bitLen x by omega]
          exact lt_two_pow_bitLen hx_pos
        have hw_mem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hw_lo, hw_hi⟩, hmono x b hb1 hbl hPk⟩
        rw [Finset.mem_biUnion]
        refine ⟨w, hw_mem, Finset.mem_filter.mpr ⟨hkN, ?_⟩⟩
        unfold hasLeadingPrefix
        simp only [decide_eq_true_eq]
        exact ⟨hbl, rfl⟩
    calc ((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card
        ≤ (Finset.range K_bl ∪ S.biUnion (fun w =>
            (Finset.range N).filter (fun k => hasLeadingPrefix (syrOdd x₀ k) b w = true))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range K_bl).card +
            (S.biUnion (fun w => (Finset.range N).filter (fun k => hasLeadingPrefix (syrOdd x₀ k) b w = true))).card :=
          Finset.card_union_le _ _
      _ ≤ K_bl + ∑ w ∈ S, benfordCount x₀ b w N := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left (Finset.card_biUnion_le) K_bl
  have hcardR : (((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card : ℝ) / (N : ℝ) ≤
      (K_bl : ℝ) / (N : ℝ) + ∑ w ∈ S, (benfordCount x₀ b w N : ℝ) / (N : ℝ) := by
    have hR : (((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card : ℝ) ≤
        (K_bl : ℝ) + ∑ w ∈ S, (benfordCount x₀ b w N : ℝ) := by exact_mod_cast hcard_nat
    calc (((Finset.range N).filter (fun k => P (syrOdd x₀ k))).card : ℝ) / (N : ℝ)
        ≤ ((K_bl : ℝ) + ∑ w ∈ S, (benfordCount x₀ b w N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hR hNpos.le
      _ = (K_bl : ℝ) / (N : ℝ) + ∑ w ∈ S, (benfordCount x₀ b w N : ℝ) / (N : ℝ) := by
          rw [add_div, Finset.sum_div]
  have hd := hN₁ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq, abs_lt] at hd
  linarith

/-- **Pillar 1.1 Flagship — Zero-Density Low-`popcount` Theorem (`divergent_low_popcount_zero_density`):**
1. **Prefix Monotonicity:** For every `x, b : ℕ` with `b ≤ bitLen x`,
   `popcount (x / 2 ^ (bitLen x - b)) ≤ popcount x`;
2. **Exact Binomial Prefix Bound:** For every `b ≥ 1` and `B : ℕ`,
   `((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => popcount w ≤ B)).card ≤ ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j`;
3. **Zero-Density Low-`popcount` Law:** For EVERY odd divergent orbit `x₀` with `c_∞ < ∞`
   (`Summable (syrTerm x₀)`) and EVERY fixed bound `B : ℕ`,
   `Tendsto (fun N => (lowPopcountCount x₀ B N : ℝ) / N) atTop (nhds 0)`! -/
theorem divergent_low_popcount_zero_density :
    (∀ x b : ℕ, b ≤ bitLen x → popcount (x / 2 ^ (bitLen x - b)) ≤ popcount x) ∧
    (∀ b B : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => popcount w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j) ∧
    (∀ x₀ B : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ → Summable (syrTerm x₀) →
      Tendsto (fun N : ℕ => (lowPopcountCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0)) := by
  have hmono : ∀ x b : ℕ, b ≤ bitLen x → popcount (x / 2 ^ (bitLen x - b)) ≤ popcount x := by
    intro x b _
    set k := bitLen x - b
    have hdecomp : (x / 2 ^ k) * 2 ^ k + x % 2 ^ k = x := by
      have := Nat.div_add_mod x (2 ^ k); rw [mul_comm] at this; exact this
    have hmod_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
    have hp := popcount_add_mul_pow2_of_lt (q := x / 2 ^ k) hmod_lt
    rw [hdecomp] at hp
    omega
  have hcard : ∀ b B : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => popcount w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j := by
    intro b B hb
    rw [← card_range_two_pow_popcount_le (b - 1) B]
    refine Finset.card_le_card_of_injOn (fun w => w - 2 ^ (b - 1)) (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
    · dsimp only
      rcases Finset.mem_filter.mp hw with ⟨hw_ico, hpw⟩
      rcases Finset.mem_Ico.mp hw_ico with ⟨hlo, hhi⟩
      have h2b : 2 ^ b = 2 ^ (b - 1) + 2 ^ (b - 1) := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hb]
      have hr_lt : w - 2 ^ (b - 1) < 2 ^ (b - 1) := by omega
      have hw_eq : 2 ^ (b - 1) + (w - 2 ^ (b - 1)) = w := by omega
      have hp_add := popcount_add_pow2_of_lt hr_lt
      rw [hw_eq] at hp_add
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, by omega⟩
    · dsimp only at heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw₂).1).1
      omega
  refine ⟨hmono, hcard, fun x₀ B hx₀ hdiv hsum => ?_⟩
  exact zero_density_of_prefix_monotone hx₀ hdiv hsum (fun x => popcount x ≤ B)
    (fun x b _ hbl h => le_trans (hmono x b hbl) h) (fun b hb => hcard b B hb)

private theorem bitLen_div_two_pow_prefix {x b : ℕ} (hb : 1 ≤ b) (hbl : b ≤ bitLen x) :
    bitLen (x / 2 ^ (bitLen x - b)) = b := by
  have hx_pos : 0 < x := by
    by_contra h
    have hx0 : x = 0 := by omega
    subst hx0; simp [bitLen] at hbl; omega
  have hlo : 2 ^ (b - 1) ≤ x / 2 ^ (bitLen x - b) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add,
        show b - 1 + (bitLen x - b) = bitLen x - 1 by omega]
    exact two_pow_bitLen_sub_one_le hx_pos
  have hhi : x / 2 ^ (bitLen x - b) < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show b + (bitLen x - b) = bitLen x by omega]
    exact lt_two_pow_bitLen hx_pos
  exact bitLen_eq_of_bounds hb hlo hhi

private theorem testBit_sub_two_pow_sub_one {m r i : ℕ} (hr : r < 2 ^ m) (hi : i < m) :
    ((2 ^ m - 1 - r).testBit i) = !(r.testBit i) := by
  induction m generalizing r i with
  | zero => omega
  | succ m ih =>
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hr2 : r / 2 < 2 ^ m := by rw [pow_succ'] at hr; omega
    have hsub_div : (2 ^ (m + 1) - 1 - r) / 2 = 2 ^ m - 1 - r / 2 := by
      rw [pow_succ']; omega
    have hsub_mod : (2 ^ (m + 1) - 1 - r) % 2 = 1 - r % 2 := by
      rw [pow_succ']; omega
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero, hsub_mod]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
    | succ i' =>
      rw [Nat.testBit_succ, Nat.testBit_succ, hsub_div]
      exact ih hr2 (by omega)

/-- **Pillar 1.2 Flagship — Simultaneous Zero-Density for Low `zeroCount` AND Low `bitTransitions` (`divergent_low_zeros_and_transitions_zero_density`):**
1. **Prefix Monotonicity:** For every `x, b : ℕ` with `1 ≤ b ≤ bitLen x`, BOTH
   `zeroCount (x / 2 ^ (bitLen x - b)) ≤ zeroCount x` AND
   `bitTransitions (x / 2 ^ (bitLen x - b)) ≤ bitTransitions x`;
2. **Exact Binomial Prefix Bounds (including Gray-Code Injection for `bitTransitions`):**
   For every `b ≥ 1` and `B : ℕ`, BOTH `zeroCount w ≤ B` and `bitTransitions w ≤ B` occur on at most
   `∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j` prefixes `w ∈ [2^{b - 1}, 2^b)`;
3. **Simultaneous Zero-Density Law:** For EVERY odd divergent orbit `x₀` with `c_∞ < ∞`
   (`Summable (syrTerm x₀)`) and EVERY fixed `B : ℕ`:
   `Tendsto (fun N => (lowZeroCount x₀ B N : ℝ) / N) atTop (nhds 0)` AND
   `Tendsto (fun N => (lowTransitionCount x₀ B N : ℝ) / N) atTop (nhds 0)`! -/
theorem divergent_low_zeros_and_transitions_zero_density :
    (∀ x b : ℕ, 1 ≤ b → b ≤ bitLen x →
      zeroCount (x / 2 ^ (bitLen x - b)) ≤ zeroCount x ∧
      bitTransitions (x / 2 ^ (bitLen x - b)) ≤ bitTransitions x) ∧
    (∀ b B : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => zeroCount w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j ∧
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => bitTransitions w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j) ∧
    (∀ x₀ B : ℕ, x₀ % 2 = 1 → IsDivergentOrbit x₀ → Summable (syrTerm x₀) →
      Tendsto (fun N : ℕ => (lowZeroCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (lowTransitionCount x₀ B N : ℝ) / (N : ℝ)) atTop (nhds 0)) := by
  have hmono : ∀ x b : ℕ, 1 ≤ b → b ≤ bitLen x →
      zeroCount (x / 2 ^ (bitLen x - b)) ≤ zeroCount x ∧
      bitTransitions (x / 2 ^ (bitLen x - b)) ≤ bitTransitions x := by
    intro x b hb hbl
    set k := bitLen x - b
    set w := x / 2 ^ k
    have hbl_w : bitLen w = b := bitLen_div_two_pow_prefix hb hbl
    refine ⟨?_, ?_⟩
    · -- `zeroCount w ≤ zeroCount x`
      unfold zeroCount
      rw [hbl_w]
      have hdecomp : w * 2 ^ k + x % 2 ^ k = x := by
        have := Nat.div_add_mod x (2 ^ k); rw [mul_comm] at this; exact this
      have hmod_lt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      have hp_eq : popcount x = popcount w + popcount (x % 2 ^ k) := by
        conv_lhs => rw [← hdecomp]
        exact popcount_add_mul_pow2_of_lt hmod_lt
      have hp_rem : popcount (x % 2 ^ k) ≤ k := popcount_le_of_lt_two_pow hmod_lt
      have hp_w : popcount w ≤ b := by rw [← hbl_w]; exact popcount_le_bitLen w
      omega
    · -- `bitTransitions w ≤ bitTransitions x` via `i ↦ i + k`
      unfold bitTransitions
      rw [hbl_w]
      refine Finset.card_le_card_of_injOn (fun i => i + k) (fun i hi => ?_) (fun i₁ _ i₂ _ h => by dsimp only at h; omega)
      dsimp only
      rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_ne⟩
      have hi_lt := Finset.mem_range.mp hi_r
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have htb : ∀ j : ℕ, w.testBit j = x.testBit (k + j) := fun j => by
        dsimp only [w]
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      rw [htb i, htb (i + 1)] at hi_ne
      rwa [add_comm i k, add_assoc]
  have hcard : ∀ b B : ℕ, 1 ≤ b →
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => zeroCount w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j ∧
      ((Finset.Ico (2 ^ (b - 1)) (2 ^ b)).filter (fun w => bitTransitions w ≤ B)).card ≤
        ∑ j ∈ Finset.range (B + 1), Nat.choose (b - 1) j := by
    intro b B hb
    set m := b - 1
    have h2b : 2 ^ b = 2 ^ m + 2 ^ m := by
      dsimp only [m]; rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hb]
    refine ⟨?_, ?_⟩
    · -- `zeroCount`: map `w ↦ (2^b - 1) - w = (2^m - 1) - (w - 2^m)`
      rw [← card_range_two_pow_popcount_le m B]
      refine Finset.card_le_card_of_injOn (fun w => 2 ^ b - 1 - w) (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
      · dsimp only
        rcases Finset.mem_filter.mp hw with ⟨hw_ico, hzw⟩
        rcases Finset.mem_Ico.mp hw_ico with ⟨hlo, hhi⟩
        have hbl_w : bitLen w = b := bitLen_eq_of_bounds hb hlo hhi
        set r := w - 2 ^ m
        have hr_lt : r < 2 ^ m := by dsimp only [r]; omega
        have hw_eq : 2 ^ m + r = w := by dsimp only [r]; omega
        have hcomp_eq : 2 ^ b - 1 - w = 2 ^ m - 1 - r := by omega
        have hcomp_lt : 2 ^ m - 1 - r < 2 ^ m := by have := Nat.one_le_two_pow (n := m); omega
        -- `popcount (2^m - 1 - r) + popcount r = m`
        have hpop_sum : popcount (2 ^ m - 1 - r) + popcount r = m := by
          rw [popcount_eq_card_testBit hcomp_lt, popcount_eq_card_testBit hr_lt]
          have hfilt_eq : (Finset.range m).filter (fun i => (2 ^ m - 1 - r).testBit i = true) =
              (Finset.range m).filter (fun i => ¬ (r.testBit i = true)) := by
            refine Finset.filter_congr fun i hi => ?_
            rw [testBit_sub_two_pow_sub_one hr_lt (Finset.mem_range.mp hi)]
            cases r.testBit i <;> simp
          rw [hfilt_eq]
          have hdisj : Disjoint ((Finset.range m).filter (fun i => ¬ (r.testBit i = true)))
              ((Finset.range m).filter (fun i => r.testBit i = true)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter] at hi1 hi2
            exact hi1.2 hi2.2
          have hunion : ((Finset.range m).filter (fun i => ¬ (r.testBit i = true))) ∪
              ((Finset.range m).filter (fun i => r.testBit i = true)) = Finset.range m := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter]
            by_cases h : r.testBit i = true <;> simp [h]
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
        have hpw : popcount w = 1 + popcount r := by
          rw [← hw_eq, popcount_add_pow2_of_lt hr_lt]
        unfold zeroCount at hzw
        rw [hbl_w, hpw] at hzw
        rw [hcomp_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcomp_lt, by omega⟩
      · dsimp only at heq
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw₁).1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hw₂).1).2
        omega
    · -- `bitTransitions`: exact Gray-code injection `w ↦ (w ^^^ (w / 2)) - 2^m`!
      rw [← card_range_two_pow_popcount_le m B]
      let gray : ℕ → ℕ := fun w => (w ^^^ (w / 2)) - 2 ^ m
      -- Key properties of `w ^^^ (w / 2)` for `w ∈ [2^m, 2^b)`:
      have hgray_props : ∀ w : ℕ, 2 ^ m ≤ w → w < 2 ^ b →
          2 ^ m ≤ w ^^^ (w / 2) ∧ w ^^^ (w / 2) < 2 ^ b ∧
          (∀ i : ℕ, i < m → (gray w).testBit i = decide (w.testBit i ≠ w.testBit (i + 1))) ∧
          popcount (gray w) = bitTransitions w := by
        intro w hlo hhi
        have hdiv_lt : w / 2 < 2 ^ m := by omega
        have hxor_lt : w ^^^ (w / 2) < 2 ^ b :=
          Nat.xor_lt_two_pow hhi (lt_of_lt_of_le hdiv_lt (by omega))
        have htb_top_w : w.testBit m = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hq : w / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by omega)
          simp [hq]
        have htb_top_d : (w / 2).testBit m = false := Nat.testBit_lt_two_pow hdiv_lt
        have htb_top_x : (w ^^^ (w / 2)).testBit m = true := by
          rw [Nat.testBit_xor, htb_top_w, htb_top_d]; rfl
        have hxor_ge : 2 ^ m ≤ w ^^^ (w / 2) := by
          by_contra hlt; push Not at hlt
          have hf := Nat.testBit_lt_two_pow hlt
          rw [hf] at htb_top_x; exact Bool.noConfusion htb_top_x
        have hgray_lt : gray w < 2 ^ m := by dsimp only [gray]; omega
        have hdecomp : 2 ^ m + gray w = w ^^^ (w / 2) := by dsimp only [gray]; omega
        have htb_gray : ∀ i : ℕ, i < m → (gray w).testBit i = decide (w.testBit i ≠ w.testBit (i + 1)) := by
          intro i hi
          have h1 : (w ^^^ (w / 2)).testBit i = (gray w).testBit i := by
            rw [← hdecomp, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow_m : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
            have hdiv : (2 ^ m + gray w) / 2 ^ i = 2 ^ (m - i) + gray w / 2 ^ i := by
              rw [hpow_m, Nat.mul_add_div (Nat.two_pow_pos i)]
            have hev : 2 ^ (m - i) % 2 = 0 := by
              rw [show m - i = (m - i - 1) + 1 by omega, pow_succ]; omega
            rw [hdiv]
            have hmod : (2 ^ (m - i) + gray w / 2 ^ i) % 2 = (gray w / 2 ^ i) % 2 := by omega
            rw [hmod]
          rw [← h1, Nat.testBit_xor, ← Nat.testBit_succ]
          cases w.testBit i <;> cases w.testBit (i + 1) <;> rfl
        have hpop_eq : popcount (gray w) = bitTransitions w := by
          rw [popcount_eq_card_testBit hgray_lt]
          unfold bitTransitions
          have hbl_w : bitLen w = b := bitLen_eq_of_bounds hb hlo hhi
          rw [hbl_w]
          change ((Finset.range m).filter (fun i => (gray w).testBit i = true)).card =
            ((Finset.range m).filter (fun i => w.testBit i ≠ w.testBit (i + 1))).card
          congr 1
          refine Finset.filter_congr fun i hi => ?_
          rw [htb_gray i (Finset.mem_range.mp hi), decide_eq_true_eq]
        exact ⟨hxor_ge, hxor_lt, htb_gray, hpop_eq⟩
      refine Finset.card_le_card_of_injOn gray (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
      · rcases Finset.mem_filter.mp hw with ⟨hw_ico, htw⟩
        rcases Finset.mem_Ico.mp hw_ico with ⟨hlo, hhi⟩
        have hgp := hgray_props w hlo hhi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [gray]; omega), by rw [hgp.2.2.2]; exact htw⟩
      · rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hw₁).1 with ⟨hlo1, hhi1⟩
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hw₂).1 with ⟨hlo2, hhi2⟩
        have hgp1 := hgray_props w₁ hlo1 hhi1
        have hgp2 := hgray_props w₂ hlo2 hhi2
        -- Equal `gray` ⇒ equal bits from `b - 1` down to `0` by descending induction!
        have hbits_ge : ∀ j : ℕ, m ≤ j → w₁.testBit j = w₂.testBit j := by
          intro j hj
          by_cases hjm : j = m
          · subst hjm
            have h1 : w₁.testBit m = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have hq : w₁ / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using hlo1) (by omega)
              simp [hq]
            have h2 : w₂.testBit m = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq]
              have hq : w₂ / 2 ^ m = 1 := Nat.div_eq_of_lt_le (by simpa using hlo2) (by omega)
              simp [hq]
            rw [h1, h2]
          · have hjb : b ≤ j := by omega
            have hlt1 : w₁ < 2 ^ j := lt_of_lt_of_le hhi1 (Nat.pow_le_pow_right (by decide) hjb)
            have hlt2 : w₂ < 2 ^ j := lt_of_lt_of_le hhi2 (Nat.pow_le_pow_right (by decide) hjb)
            rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
        have hbits_desc : ∀ d : ℕ, d ≤ m → w₁.testBit (m - d) = w₂.testBit (m - d) := by
          intro d
          induction d with
          | zero => intro _; exact hbits_ge m le_rfl
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            set i := m - (d + 1)
            have hi_lt : i < m := by dsimp only [i]; omega
            have hi_succ : i + 1 = m - d := by dsimp only [i]; omega
            have hgi : (gray w₁).testBit i = (gray w₂).testBit i := by rw [heq]
            rw [hgp1.2.2.1 i hi_lt, hgp2.2.2.1 i hi_lt, hi_succ] at hgi
            rw [← hprev] at hgi
            cases h1 : w₁.testBit i <;> cases h2 : w₂.testBit i <;> cases h3 : w₁.testBit (m - d) <;>
              simp [h1, h2, h3] at hgi ⊢
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hjm : m ≤ j
        · exact hbits_ge j hjm
        · have hj_eq : j = m - (m - j) := by omega
          rw [hj_eq]
          exact hbits_desc (m - j) (by omega)
  refine ⟨hmono, hcard, fun x₀ B hx₀ hdiv hsum => ⟨?_, ?_⟩⟩
  · exact zero_density_of_prefix_monotone hx₀ hdiv hsum (fun x => zeroCount x ≤ B)
      (fun x b hb hbl h => le_trans (hmono x b hb hbl).1 h) (fun b hb => (hcard b B hb).1)
  · exact zero_density_of_prefix_monotone hx₀ hdiv hsum (fun x => bitTransitions x ≤ B)
      (fun x b hb hbl h => le_trans (hmono x b hb hbl).2 h) (fun b hb => (hcard b B hb).2)

/-- **Pillar 1.3 Flagship — Exact T13 Sturmian `bitLen`-Walk Coupling (`divergent_t13_sturmian_bitlen_walk_coupling`):**
1. **Universal Exact `bitLen`-Walk Identity:** On EVERY odd `x₀` and EVERY `a L : ℕ`,
   `(bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ) = (L : ℤ) + (syrMsbWindow x₀ a L : ℤ) - ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ))`;
2. **Exact `< 1` Sturmian Count Error:** For EVERY `θ : ℝ` and EVERY `a L : ℕ`,
   `|(sturmianMsbCount θ a L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < 1`;
3. **Exponentially Growing T13 Sturmian `bitLen`-Walk Lock:** On EVERY exponentially growing
   divergent orbit (`C * β ^ K ≤ syrOdd x₀ K`, `1 < β`, `0 < C` — automatic under sub-`log₂ 3` drift),
   with `θ := Real.log (syrCInfty x₀) / Real.log 2`, there exist `c_win > 0` and `K₁` such that for
   EVERY `K ≥ K₁`, there exists a window `[K', K' + W')` (`K ≤ K'`,
   `c_win * β ^ (K / 9) ≤ W'`, `c_win * β ^ (K / 10) ≤ W'`) where for EVERY subwindow
   `[a, a + L) ⊆ [K', K' + W')`:
   - Exact integer walk equation with `sturmianMsbCount θ a L`,
   - **Exact `< 1` `bitLen`-walk lock:**
     `|((bitLen (syrOdd x₀ (a + L)) : ℝ) - (bitLen (syrOdd x₀ a) : ℝ)) - ((L : ℝ) * (Real.log 3 / Real.log 2) - ((syrValSum x₀ (a + L) : ℝ) - (syrValSum x₀ a : ℝ)))| < 1`,
   - **Exact `± 1` `bitLen + S` balance** across ANY two equal-length subwindows `[a, a + L), [b, b + L) ⊆ [K', K' + W')`! -/
theorem divergent_t13_sturmian_bitlen_walk_coupling :
    (∀ x₀ a L : ℕ, x₀ % 2 = 1 →
      (bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ) =
        (L : ℤ) + (syrMsbWindow x₀ a L : ℤ) -
          ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ))) ∧
    (∀ (θ : ℝ) (a L : ℕ),
      |(sturmianMsbCount θ a L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < 1) ∧
    (∀ (x₀ : ℕ), x₀ % 2 = 1 → IsDivergentOrbit x₀ →
      ∀ (β C : ℝ), 1 < β → 0 < C → ∀ K₀ : ℕ,
        (∀ K : ℕ, K₀ ≤ K → C * β ^ K ≤ (syrOdd x₀ K : ℝ)) →
        let θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
        ∃ c_win : ℝ, 0 < c_win ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          ∃ K' W' : ℕ, K ≤ K' ∧
            c_win * β ^ ((K : ℝ) / 9) ≤ (W' : ℝ) ∧
            c_win * β ^ ((K : ℝ) / 10) ≤ (W' : ℝ) ∧
            (∀ a L : ℕ, K' ≤ a → a + L ≤ K' + W' →
              (bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ) =
                (L : ℤ) + (sturmianMsbCount θ a L : ℤ) -
                  ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ)) ∧
              |((bitLen (syrOdd x₀ (a + L)) : ℝ) - (bitLen (syrOdd x₀ a) : ℝ)) -
                ((L : ℝ) * (Real.log 3 / Real.log 2) -
                  ((syrValSum x₀ (a + L) : ℝ) - (syrValSum x₀ a : ℝ)))| < 1) ∧
            (∀ a b L : ℕ, K' ≤ a → a + L ≤ K' + W' → K' ≤ b → b + L ≤ K' + W' →
              |(((bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ)) +
                  ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ))) -
                (((bitLen (syrOdd x₀ (b + L)) : ℤ) - (bitLen (syrOdd x₀ b) : ℤ)) +
                  ((syrValSum x₀ (b + L) : ℤ) - (syrValSum x₀ b : ℤ)))| ≤ 1)) := by
  have hwalk : ∀ x₀ a L : ℕ, x₀ % 2 = 1 →
      (bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ) =
        (L : ℤ) + (syrMsbWindow x₀ a L : ℤ) -
          ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ)) := by
    intro x₀ a L hx₀
    have htele : syrMsbCount x₀ (a + L) = syrMsbCount x₀ a + syrMsbWindow x₀ a L := by
      induction L with
      | zero => simp [syrMsbWindow]
      | succ L ih =>
        have h1 := (syr_collatz_counts_and_bitLen_conservation hx₀ (a + (L + 1))).2.2.1
        have h2 := (syr_collatz_counts_and_bitLen_conservation hx₀ (a + L)).2.2.1
        rw [h1, show a + (L + 1) = (a + L) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
        unfold syrMsbWindow at ih ⊢
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ← h2, ih]; omega
        · rw [← h2, ih]
    have hc1 := (syr_collatz_counts_and_bitLen_conservation hx₀ (a + L)).2.2.2
    have hc2 := (syr_collatz_counts_and_bitLen_conservation hx₀ a).2.2.2
    have hc1Z : (bitLen (syrOdd x₀ (a + L)) : ℤ) + (syrValSum x₀ (a + L) : ℤ) =
        (bitLen x₀ : ℤ) + ((a + L : ℕ) : ℤ) + (syrMsbCount x₀ (a + L) : ℤ) := by exact_mod_cast hc1
    have hc2Z : (bitLen (syrOdd x₀ a) : ℤ) + (syrValSum x₀ a : ℤ) =
        (bitLen x₀ : ℤ) + (a : ℤ) + (syrMsbCount x₀ a : ℤ) := by exact_mod_cast hc2
    have hteleZ : (syrMsbCount x₀ (a + L) : ℤ) = (syrMsbCount x₀ a : ℤ) + (syrMsbWindow x₀ a L : ℤ) := by
      exact_mod_cast htele
    push_cast at hc1Z
    linarith
  have hsturm_err : ∀ (θ : ℝ) (a L : ℕ),
      |(sturmianMsbCount θ a L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < 1 := by
    intro θ a L
    cases L with
    | zero =>
      simp [sturmianMsbCount]
    | succ L' =>
      set L := L' + 1
      set x : ℝ := (L : ℝ) * (Real.log 3 / Real.log 2 - 1)
      have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg L) (by linarith [log2_three_gt_one_29b])
      -- `x` is irrational (`3^L ≠ 2^{m + L}`), so `⌊x⌋₊ < x` strictly!
      have hx_gt_fl : (⌊x⌋₊ : ℝ) < x := by
        have hle := Nat.floor_le hx_nn
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          set m := ⌊x⌋₊
          have hlog2 := log_two_pos_29b
          have hmul : ((m + L : ℕ) : ℝ) * Real.log 2 = (L : ℝ) * Real.log 3 := by
            have h1 : (m : ℝ) = (L : ℝ) * (Real.log 3 / Real.log 2 - 1) := heq
            have h2 : (m : ℝ) * Real.log 2 = (L : ℝ) * (Real.log 3 / Real.log 2 - 1) * Real.log 2 :=
              congrArg (· * Real.log 2) h1
            have hdiv : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog2.ne'
            have hrew : (L : ℝ) * (Real.log 3 / Real.log 2 - 1) * Real.log 2 =
                (L : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
              calc _ = (L : ℝ) * (Real.log 3 / Real.log 2 * Real.log 2) - (L : ℝ) * Real.log 2 := by ring
                _ = _ := by rw [hdiv]
            rw [hrew] at h2
            push_cast
            linarith
          have hlog_eq : Real.log ((2 : ℝ) ^ (m + L)) = Real.log ((3 : ℝ) ^ L) := by
            rw [Real.log_pow, Real.log_pow]; exact hmul
          have hR : (2 : ℝ) ^ (m + L) = (3 : ℝ) ^ L :=
            Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
          have hnat : 2 ^ (m + L) = 3 ^ L := by exact_mod_cast hR
          have hodd := three_pow_odd_29b L
          have hev : 2 ^ (m + L) % 2 = 0 := by
            rw [show m + L = (m + L') + 1 by dsimp only [L]; omega, pow_succ]; omega
          omega
        · exact hlt
      have hx_lt_fl1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hbal := ((divergent_sturmian_boundary_lock.2 θ).2.1 a a L).1
      change sturmianMsbCount θ a L = ⌊x⌋₊ ∨ sturmianMsbCount θ a L = ⌊x⌋₊ + 1 at hbal
      rcases hbal with h | h <;> rw [h]
      · rw [abs_lt]; constructor <;> linarith
      · push_cast; rw [abs_lt]; constructor <;> linarith
  refine ⟨hwalk, hsturm_err, fun x₀ hx₀ hdiv β C hβ hC K₀ hgrow => ?_⟩
  dsimp only
  set θ : ℝ := Real.log (syrCInfty x₀) / Real.log 2
  obtain ⟨_, _, _, c_win, hc_win, K₁, hwin⟩ :=
    (divergent_exp_t13_sturmian_windows_and_balance hx₀ hdiv).2 β C hβ hC K₀ hgrow
  refine ⟨c_win, hc_win, K₁, fun K hK => ?_⟩
  obtain ⟨K', W', hKK', hW9, hW10, hbit, hbal, _⟩ := hwin K hK
  refine ⟨K', W', hKK', hW9, hW10, ?_, ?_⟩
  · intro a L ha1 ha2
    have hwin_eq : syrMsbWindow x₀ a L = sturmianMsbCount θ a L := by
      unfold syrMsbWindow sturmianMsbCount
      congr 1
      refine Finset.filter_congr fun r hr => ?_
      have hr_lt := Finset.mem_range.mp hr
      rw [show a + r = K' + ((a - K') + r) by omega, hbit ((a - K') + r) (by omega)]
    have hw := hwalk x₀ a L hx₀
    rw [hwin_eq] at hw
    refine ⟨hw, ?_⟩
    have hwR : (bitLen (syrOdd x₀ (a + L)) : ℝ) - (bitLen (syrOdd x₀ a) : ℝ) =
        (L : ℝ) + (sturmianMsbCount θ a L : ℝ) -
          ((syrValSum x₀ (a + L) : ℝ) - (syrValSum x₀ a : ℝ)) := by exact_mod_cast hw
    have herr := hsturm_err θ a L
    have hrew : ((bitLen (syrOdd x₀ (a + L)) : ℝ) - (bitLen (syrOdd x₀ a) : ℝ)) -
        ((L : ℝ) * (Real.log 3 / Real.log 2) - ((syrValSum x₀ (a + L) : ℝ) - (syrValSum x₀ a : ℝ))) =
        (sturmianMsbCount θ a L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1) := by
      rw [hwR]; ring
    rw [hrew]
    exact herr
  · intro a b L ha1 ha2 hb1 hb2
    have hwa := hwalk x₀ a L hx₀
    have hwb := hwalk x₀ b L hx₀
    have hrew : (((bitLen (syrOdd x₀ (a + L)) : ℤ) - (bitLen (syrOdd x₀ a) : ℤ)) +
          ((syrValSum x₀ (a + L) : ℤ) - (syrValSum x₀ a : ℤ))) -
        (((bitLen (syrOdd x₀ (b + L)) : ℤ) - (bitLen (syrOdd x₀ b) : ℤ)) +
          ((syrValSum x₀ (b + L) : ℤ) - (syrValSum x₀ b : ℤ))) =
        (syrMsbWindow x₀ a L : ℤ) - (syrMsbWindow x₀ b L : ℤ) := by linarith
    rw [hrew]
    exact hbal a b L ha1 ha2 hb1 hb2

end Pillar1BenfordZeroDensityAndBitLenWalk

/-! ## Section 2: Pillar 2 — Universal Excess-Drift Lock, Critical-Drift `O(log K)`-Run Refutation, Astronomical `aperSeq` Floor & Honest Wall -/

section Pillar2ExcessDriftCritShadowAndAperFloor

private theorem syrScaled_le_exp_harmonic {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    syrScaled x₀ K ≤
      (x₀ : ℝ) * Real.exp ((1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ)) := by
  have hprod_le : ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ))) ≤
      Real.exp (∑ j ∈ Finset.range K, (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ))) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      have hterm : 1 + (1 : ℝ) / (3 * (syrOdd x₀ K : ℝ)) ≤
          Real.exp ((1 : ℝ) / (3 * (syrOdd x₀ K : ℝ))) := by
        linarith [Real.add_one_le_exp ((1 : ℝ) / (3 * (syrOdd x₀ K : ℝ)))]
      have hnn1 : 0 ≤ ∏ j ∈ Finset.range K, (1 + (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ))) :=
        Finset.prod_nonneg fun _ _ => by positivity
      exact mul_le_mul ih hterm (by positivity) (Real.exp_pos _).le
  have hprod := (syr_scaled_product_eq_sum hx₀ K).2.1
  rw [hprod]
  have hsum_eq : ∑ j ∈ Finset.range K, (1 : ℝ) / (3 * (syrOdd x₀ j : ℝ)) =
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hsum_eq]
  exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg x₀)

/-- **Pillar 2.1 Flagship — Universal Excess-Drift Global Integrality Lock (`divergent_excess_drift_sublinear_run_obstruction`):**
For EVERY odd `x₀` (`x₀ % 2 = 1`) and EVERY nonempty expanding block `p`
(`2 ^ p.sum < 3 ^ p.length`, `D = 3^{p.length} - 2^{p.sum}`, `C = patCarry p`):
1. **Universal Excess-Drift Lock (ALL `K, L`, ZERO `c_∞` assumption!):** Whenever `HasBlockRun x₀ K p L`:
   - `(L * p.sum : ℝ) + 1 ≤ (K * log₂ 3 - S_K) + log₂(syrScaled x₀ K) + log₂(D + C)`,
   - `(L * p.sum : ℝ) + 1 ≤ (K * log₂ 3 - S_K) + log₂((D + C) * x₀) + (1 / (3 * log 2)) * ∑_{j < K} (1 / x_j)`;
2. **Finite-`c_∞` Sharp Excess-Drift Lock (Killing Arbitrarily Slow Sublinear Runs!):**
   If `Summable (syrTerm x₀)`:
   - For EVERY `K, L` with `HasBlockRun x₀ K p L`,
     `(L * p.sum : ℝ) + 1 < (K * log₂ 3 - S_K) + log₂((D + C) * syrCInfty x₀)`,
   - Whenever `2 ^ syrValSum x₀ K ≤ 3 ^ K`, the sharper bound
     `(L * p.sum : ℝ) + 1 < (K * log₂ 3 - S_K) + log₂(D * syrCInfty x₀ + C)` holds,
   - **Arbitrarily Slow Sublinear-Run Refutation:** It is IMPOSSIBLE for
     `(L * p.sum : ℝ) - (K * log₂ 3 - S_K)` to be unbounded above along `HasBlockRun x₀ K p L`
     (ZERO linear-run requirement — kills `O(log K)`, `O(log log K)`, `O(√K)` runs alike!);
3. **Unconditional Divergent Excess-Drift Cap (`c_∞ = ∞` Allowed!):**
   If `IsDivergentOrbit x₀`, then for EVERY `ε > 0`, eventually
   `(L * p.sum : ℝ) ≤ (K * log₂ 3 - S_K) + ε * K` along all `HasBlockRun x₀ K p L`! -/
theorem divergent_excess_drift_sublinear_run_obstruction {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ a ∈ p, 1 ≤ a) (hp_exp : 2 ^ p.sum < 3 ^ p.length) :
    let D := 3 ^ p.length - 2 ^ p.sum
    let C := patCarry p
    (∀ K L : ℕ, HasBlockRun x₀ K p L →
      (L * p.sum : ℝ) + 1 ≤
        ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
          Real.log (syrScaled x₀ K) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 ∧
      (L * p.sum : ℝ) + 1 ≤
        ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
          Real.log (((D + C : ℕ) : ℝ) * (x₀ : ℝ)) / Real.log 2 +
          (1 / (3 * Real.log 2)) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ)) ∧
    (Summable (syrTerm x₀) →
      (∀ K L : ℕ, HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) + 1 <
          ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
            Real.log (((D + C : ℕ) : ℝ) * syrCInfty x₀) / Real.log 2 ∧
        (2 ^ syrValSum x₀ K ≤ 3 ^ K →
          (L * p.sum : ℝ) + 1 <
            ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
              Real.log ((D : ℝ) * syrCInfty x₀ + (C : ℝ)) / Real.log 2)) ∧
      ¬ (∀ B : ℝ, ∃ K L : ℕ, HasBlockRun x₀ K p L ∧
          B ≤ (L * p.sum : ℝ) - ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)))) ∧
    (IsDivergentOrbit x₀ →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤
          ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) + ε * (K : ℝ)) := by
  dsimp only
  set D := 3 ^ p.length - 2 ^ p.sum
  set C := patCarry p
  have hlog2 := log_two_pos_29b
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hC_pos : 0 < C := by
    have := (divergent_expanding_block_run_lower_bound (K := 0) (L := 0) hx₀ hp_ne hp_pos hp_exp
      (fun j hj => by omega)).1.2
    exact this
  have hDC_pos : (0 : ℝ) < ((D + C : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + C)
  have hx0_pos : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast (by omega : 0 < x₀)
  -- Part 1: Universal excess-drift lock (no `c_∞` needed!)
  have hpart1 : ∀ K L : ℕ, HasBlockRun x₀ K p L →
      (L * p.sum : ℝ) + 1 ≤
        ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
          Real.log (syrScaled x₀ K) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 ∧
      (L * p.sum : ℝ) + 1 ≤
        ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
          Real.log (((D + C : ℕ) : ℝ) * (x₀ : ℝ)) / Real.log 2 +
          (1 / (3 * Real.log 2)) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
    intro K L hrun
    have hcap := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.2.2
    have hid := syrScaled_log_id_29b hx₀ K
    have hb1 : (L * p.sum : ℝ) + 1 ≤
        ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
          Real.log (syrScaled x₀ K) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 := by
      rw [hid] at hcap; linarith
    have hsc_pos := syrScaled_pos_29b hx₀ K
    have hexp := syrScaled_le_exp_harmonic hx₀ K
    have hlog_sc : Real.log (syrScaled x₀ K) ≤
        Real.log (x₀ : ℝ) + (1 / 3 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
      have hl := Real.log_le_log hsc_pos hexp
      rw [Real.log_mul hx0_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
      exact hl
    have hdiv_sc : Real.log (syrScaled x₀ K) / Real.log 2 ≤
        Real.log (x₀ : ℝ) / Real.log 2 +
          (1 / (3 * Real.log 2)) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by
      have h := div_le_div_of_nonneg_right hlog_sc hlog2.le
      rw [add_div] at h
      have hrew : (1 / 3 : ℝ) * (∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ)) / Real.log 2 =
          (1 / (3 * Real.log 2)) * ∑ j ∈ Finset.range K, (1 : ℝ) / (syrOdd x₀ j : ℝ) := by ring
      linarith
    have hlog_mul : Real.log (((D + C : ℕ) : ℝ) * (x₀ : ℝ)) / Real.log 2 =
        Real.log ((D + C : ℕ) : ℝ) / Real.log 2 + Real.log (x₀ : ℝ) / Real.log 2 := by
      rw [Real.log_mul hDC_pos.ne' hx0_pos.ne', add_div]
    exact ⟨hb1, by linarith⟩
  -- Part 2: Finite-`c_∞` sharp excess-drift lock & arbitrary sublinear-run refutation
  have hpart2 : Summable (syrTerm x₀) →
      (∀ K L : ℕ, HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) + 1 <
          ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
            Real.log (((D + C : ℕ) : ℝ) * syrCInfty x₀) / Real.log 2 ∧
        (2 ^ syrValSum x₀ K ≤ 3 ^ K →
          (L * p.sum : ℝ) + 1 <
            ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
              Real.log ((D : ℝ) * syrCInfty x₀ + (C : ℝ)) / Real.log 2)) ∧
      ¬ (∀ B : ℝ, ∃ K L : ℕ, HasBlockRun x₀ K p L ∧
          B ≤ (L * p.sum : ℝ) - ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ))) := by
    intro hsum
    have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
    have hc_pos : 0 < syrCInfty x₀ := lt_trans hx0_pos hlim.2.1
    have hboth : ∀ K L : ℕ, HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) + 1 <
          ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
            Real.log (((D + C : ℕ) : ℝ) * syrCInfty x₀) / Real.log 2 ∧
        (2 ^ syrValSum x₀ K ≤ 3 ^ K →
          (L * p.sum : ℝ) + 1 <
            ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) +
              Real.log ((D : ℝ) * syrCInfty x₀ + (C : ℝ)) / Real.log 2) := by
      intro K L hrun
      have hsc_pos := syrScaled_pos_29b hx₀ K
      have hsc_lt := hlim.2.2 K
      refine ⟨?_, ?_⟩
      · have hb1 := (hpart1 K L hrun).1
        have hlog_lt : Real.log (syrScaled x₀ K) / Real.log 2 < Real.log (syrCInfty x₀) / Real.log 2 :=
          div_lt_div_of_pos_right (Real.log_lt_log hsc_pos hsc_lt) hlog2
        have hlog_mul : Real.log (((D + C : ℕ) : ℝ) * syrCInfty x₀) / Real.log 2 =
            Real.log ((D + C : ℕ) : ℝ) / Real.log 2 + Real.log (syrCInfty x₀) / Real.log 2 := by
          rw [Real.log_mul hDC_pos.ne' hc_pos.ne', add_div]
        linarith
      · intro h23
        have hle1 := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.1
        have hle1R : (2 : ℝ) ^ (L * p.sum + 1) ≤ (D : ℝ) * (syrOdd x₀ K : ℝ) + (C : ℝ) := by
          exact_mod_cast hle1
        have h23R : (2 : ℝ) ^ syrValSum x₀ K ≤ (3 : ℝ) ^ K := by exact_mod_cast h23
        have hratio_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K :=
          (one_le_div (by positivity)).mpr h23R
        have hxk_eq : (syrOdd x₀ K : ℝ) = ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * syrScaled x₀ K := by
          unfold syrScaled
          have h2ne : (2 : ℝ) ^ syrValSum x₀ K ≠ 0 := by positivity
          have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
          field_simp [h2ne, h3ne]
        have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
        have hC_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
        have hlt_rhs : (D : ℝ) * (syrOdd x₀ K : ℝ) + (C : ℝ) <
            ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * ((D : ℝ) * syrCInfty x₀ + (C : ℝ)) := by
          rw [hxk_eq]
          have h1 : (D : ℝ) * (((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * syrScaled x₀ K) <
              (D : ℝ) * (((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * syrCInfty x₀) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsc_lt (by positivity)) hD_R
          have h2 : (C : ℝ) ≤ ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * (C : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right hratio_ge1 hC_R.le
          linarith
        have hlt2 : (2 : ℝ) ^ (L * p.sum + 1) <
            ((3 : ℝ) ^ K / (2 : ℝ) ^ syrValSum x₀ K) * ((D : ℝ) * syrCInfty x₀ + (C : ℝ)) :=
          lt_of_le_of_lt hle1R hlt_rhs
        have hl := Real.log_lt_log (by positivity) hlt2
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hl
        have hdiv := div_lt_div_of_pos_right hl hlog2
        rw [mul_div_cancel_right₀ _ hlog2.ne', add_div, sub_div, mul_div_assoc,
            mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
        linarith
    refine ⟨hboth, fun hunb => ?_⟩
    obtain ⟨K, L, hrun, hge⟩ := hunb (Real.log (((D + C : ℕ) : ℝ) * syrCInfty x₀) / Real.log 2)
    have hlt := (hboth K L hrun).1
    linarith
  -- Part 3: Unconditional divergent excess-drift cap (`c_∞ = ∞` allowed!)
  have hpart3 : IsDivergentOrbit x₀ →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤
          ((K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ)) + ε * (K : ℝ) := by
    intro hdiv ε hε
    have hsub := (divergent_euler_product_subexponential hx₀ hdiv).2.2
    have htend1 : Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2)) atTop (nhds 0) := by
      have h := hsub.div_const (Real.log 2)
      rw [zero_div] at h
      exact h.congr fun K => by rw [div_div]
    obtain ⟨Ka, hKa⟩ := (Metric.tendsto_atTop.mp htend1) (ε / 2) (by linarith)
    obtain ⟨Kb, hKb⟩ := exists_nat_gt ((|Real.log ((D + C : ℕ) : ℝ) / Real.log 2|) / (ε / 2))
    refine ⟨max (max Ka Kb) 1, fun K L hK hrun => ?_⟩
    have hKa' : Ka ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
    have hKb' : Kb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
    have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hb1 := (hpart1 K L hrun).1
    have h1 : Real.log (syrScaled x₀ K) / Real.log 2 < (ε / 2) * (K : ℝ) := by
      have hd := hKa K hKa'
      rw [Real.dist_eq, sub_zero] at hd
      have hlt : Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) < ε / 2 :=
        lt_of_le_of_lt (le_abs_self _) hd
      rw [div_lt_iff₀ (mul_pos hKpos hlog2)] at hlt
      rw [div_lt_iff₀ hlog2]
      linarith
    have h2 : Real.log ((D + C : ℕ) : ℝ) / Real.log 2 < (ε / 2) * (K : ℝ) := by
      have hgt : (|Real.log ((D + C : ℕ) : ℝ) / Real.log 2|) / (ε / 2) < (K : ℝ) := by
        have : (Kb : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKb'
        linarith
      have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hgt
      have hle := le_abs_self (Real.log ((D + C : ℕ) : ℝ) / Real.log 2)
      linarith
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 2.2 Explicit Critical-Drift `O(log K)`-Run Aperiodic Shadow `critSubSeq` & Unconditional Refutation -/

private theorem critTarget_zero : critTarget 0 = 0 := by
  unfold critTarget
  have h8 : Real.log ((0 + 8 : ℕ) : ℝ) = 3 * Real.log 2 := by
    have : ((0 + 8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [h8, mul_div_cancel_right₀ _ log_two_pos_29b.ne']
  ring

private theorem critTarget_step_bounds (k : ℕ) :
    1 < critTarget (k + 1) - critTarget k ∧ critTarget (k + 1) - critTarget k < 2 := by
  have hlog2 := log_two_pos_29b
  have hdiff : critTarget (k + 1) - critTarget k =
      Real.log 3 / Real.log 2 -
        2 * (Real.log (((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ)) / Real.log 2) := by
    unfold critTarget
    rw [Real.log_div (by positivity) (by positivity), sub_div]
    push_cast; ring
  rw [hdiff]
  have hratio_gt1 : (1 : ℝ) < ((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ) := by
    rw [one_lt_div (by positivity)]; push_cast; linarith
  have hratio_le : ((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ) ≤ 9 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast; linarith
  have hlog_pos : 0 < Real.log (((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ)) := Real.log_pos hratio_gt1
  have hlog_le : Real.log (((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ)) ≤ Real.log (9 / 8 : ℝ) :=
    Real.log_le_log (by positivity) hratio_le
  constructor
  · -- `3 / (9/8)^2 = 64/27 > 2` ⇒ `log 3 - 2 log(9/8) > log 2`!
    have h64 : (2 : ℝ) * (9 / 8 : ℝ) ^ 2 < 3 := by norm_num
    have hl := Real.log_lt_log (by positivity) h64
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    norm_num at hl
    have hsub : Real.log 2 < Real.log 3 - 2 * Real.log (((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ)) := by
      linarith
    have hdiv := (one_lt_div hlog2).mpr hsub
    rw [sub_div, mul_div_assoc] at hdiv
    exact hdiv
  · have : 0 < 2 * (Real.log (((k + 9 : ℕ) : ℝ) / ((k + 8 : ℕ) : ℝ)) / Real.log 2) := by positivity
    linarith [log2_three_lt_two_29b]

private theorem critTarget_nonneg (k : ℕ) : 0 ≤ critTarget k := by
  induction k with
  | zero => rw [critTarget_zero]
  | succ k ih => linarith [(critTarget_step_bounds k).1]

private theorem critBaseVal_mem (k : ℕ) : critBaseVal k = 1 ∨ critBaseVal k = 2 := by
  unfold critBaseVal
  have hs := critTarget_step_bounds k
  have hnn := critTarget_nonneg k
  have hnn1 := critTarget_nonneg (k + 1)
  have hfl_k := Nat.floor_le hnn
  have hfl_k1 := Nat.lt_floor_add_one (critTarget k)
  have hfl_s := Nat.floor_le hnn1
  have hfl_s1 := Nat.lt_floor_add_one (critTarget (k + 1))
  have hge1 : ⌊critTarget k⌋₊ + 1 ≤ ⌊critTarget (k + 1)⌋₊ := by
    have : (⌊critTarget k⌋₊ : ℝ) + 1 < (⌊critTarget (k + 1)⌋₊ : ℝ) + 1 := by linarith
    have hlt : (⌊critTarget k⌋₊ : ℝ) < (⌊critTarget (k + 1)⌋₊ : ℝ) := by linarith
    have hnat : ⌊critTarget k⌋₊ < ⌊critTarget (k + 1)⌋₊ := by exact_mod_cast hlt
    omega
  have hle2 : ⌊critTarget (k + 1)⌋₊ ≤ ⌊critTarget k⌋₊ + 2 := by
    have hlt : (⌊critTarget (k + 1)⌋₊ : ℝ) < ((⌊critTarget k⌋₊ + 3 : ℕ) : ℝ) := by push_cast; linarith
    have hnat : ⌊critTarget (k + 1)⌋₊ < ⌊critTarget k⌋₊ + 3 := by exact_mod_cast hlt
    omega
  omega

private theorem critBaseVal_sum (K : ℕ) :
    ∑ k ∈ Finset.range K, critBaseVal k = ⌊critTarget K⌋₊ := by
  induction K with
  | zero => simp [critTarget_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold critBaseVal
    have hmono : ⌊critTarget K⌋₊ ≤ ⌊critTarget (K + 1)⌋₊ :=
      Nat.floor_mono (by linarith [(critTarget_step_bounds K).1])
    omega

private theorem add_one_lt_two_pow_29b : ∀ m : ℕ, 3 ≤ m → m + 1 < 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases h3 : m < 3
    · interval_cases m <;> omega
    · have := ih (by omega); rw [pow_succ]; omega

private theorem add_five_le_two_pow_29b : ∀ m : ℕ, 3 ≤ m → m + 5 ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases h3 : m < 3
    · interval_cases m <;> omega
    · have := ih (by omega); rw [pow_succ]; omega

private theorem two_mul_le_two_pow_29b : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases h2 : m < 2
    · interval_cases m <;> omega
    · have := ih (by omega); rw [pow_succ]; omega

private theorem five_mul_le_two_pow_29b : ∀ m : ℕ, 5 ≤ m → 5 * m ≤ 2 ^ m := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm
    by_cases h5 : m < 5
    · interval_cases m <;> omega
    · have := ih (by omega); rw [pow_succ]; omega

private theorem critSubSeq_window_spec {m r : ℕ} (hm : 3 ≤ m) (hr : r < 2 * 2 ^ m) :
    critSubSeq (2 ^ 2 ^ m + r) = if r % 2 = 0 then 1 else 2 := by
  have hpow_gt : 2 * 2 ^ m < 2 ^ 2 ^ m := by
    calc 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
      _ < 2 ^ 2 ^ m := Nat.pow_lt_pow_right (by decide) (add_one_lt_two_pow_29b m hm)
  set k := 2 ^ 2 ^ m + r
  have hk_lo : 2 ^ 2 ^ m ≤ k := Nat.le_add_right _ _
  have hk_hi : k < 2 ^ (2 ^ m + 1) := by rw [pow_succ']; dsimp only [k]; omega
  have hlog1 : Nat.log 2 k = 2 ^ m := by
    have hge := Nat.le_log_of_pow_le (by decide) hk_lo
    have hlt := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos (2 ^ m); omega) hk_hi
    omega
  have hlog2 : Nat.log 2 (Nat.log 2 k) = m := by
    rw [hlog1, Nat.log_pow (by decide)]
  unfold critSubSeq
  dsimp only
  change (if 3 ≤ Nat.log 2 (Nat.log 2 k) ∧ 2 ^ 2 ^ Nat.log 2 (Nat.log 2 k) ≤ k ∧
      k < 2 ^ 2 ^ Nat.log 2 (Nat.log 2 k) + 2 * 2 ^ Nat.log 2 (Nat.log 2 k) then
      if k % 2 = 0 then 1 else 2 else critBaseVal k) = if r % 2 = 0 then 1 else 2
  rw [hlog2]
  have hcond : 3 ≤ m ∧ 2 ^ 2 ^ m ≤ k ∧ k < 2 ^ 2 ^ m + 2 * 2 ^ m := ⟨hm, hk_lo, by dsimp only [k]; omega⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hev : 2 ^ 2 ^ m % 2 = 0 := by
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, pow_succ]; omega
  have hmod : k % 2 = r % 2 := by dsimp only [k]; omega
  rw [hmod]

private theorem critSubSeq_outside_eq_base {k : ℕ}
    (h : ∀ m : ℕ, 3 ≤ m → ¬ (2 ^ 2 ^ m ≤ k ∧ k < 2 ^ 2 ^ m + 2 * 2 ^ m)) :
    critSubSeq k = critBaseVal k := by
  unfold critSubSeq
  dsimp only
  by_cases hc : 3 ≤ Nat.log 2 (Nat.log 2 k) ∧
      2 ^ 2 ^ Nat.log 2 (Nat.log 2 k) ≤ k ∧
      k < 2 ^ 2 ^ Nat.log 2 (Nat.log 2 k) + 2 * 2 ^ Nat.log 2 (Nat.log 2 k)
  · exact absurd ⟨hc.2.1, hc.2.2⟩ (h _ hc.1)
  · simp [hc]

private theorem critSubSeq_window_diff_bounds {j r : ℕ} (hj : 3 ≤ j) (hr : r ≤ 2 * 2 ^ j) :
    (∑ t ∈ Finset.range r, critSubSeq (2 ^ 2 ^ j + t) : ℝ) ≤
      (⌊critTarget (2 ^ 2 ^ j + r)⌋₊ : ℝ) - (⌊critTarget (2 ^ 2 ^ j)⌋₊ : ℝ) + 2 ∧
    (r = 2 * 2 ^ j →
      (∑ t ∈ Finset.range r, critSubSeq (2 ^ 2 ^ j + t) : ℝ) ≤
        (⌊critTarget (2 ^ 2 ^ j + r)⌋₊ : ℝ) - (⌊critTarget (2 ^ 2 ^ j)⌋₊ : ℝ)) ∧
    (⌊critTarget (2 ^ 2 ^ j + r)⌋₊ : ℝ) - (⌊critTarget (2 ^ 2 ^ j)⌋₊ : ℝ) -
        (∑ t ∈ Finset.range r, critSubSeq (2 ^ 2 ^ j + t) : ℝ) ≤
      (1 / 5 : ℝ) * (2 : ℝ) ^ j + 2 := by
  have hlog2 := log_two_pos_29b
  set K_j := 2 ^ 2 ^ j
  -- Exact sum of `critSubSeq` over `[K_j, K_j + r)` is `3 * (r / 2) + r % 2`
  have hsum_crit : ∑ t ∈ Finset.range r, critSubSeq (K_j + t) = 3 * (r / 2) + r % 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (by omega), critSubSeq_window_spec hj (by omega)]
      split_ifs <;> omega
  -- Exact bound `16 * (2 * 2^j) ≤ K_j` for `j ≥ 3`
  have h16_le : 16 * (2 * 2 ^ j) ≤ K_j := by
    calc 16 * (2 * 2 ^ j) = 2 ^ (j + 5) := by
          rw [show j + 5 = 5 + j by omega, pow_add]; norm_num; ring
      _ ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by decide) (add_five_le_two_pow_29b j hj)
  -- `2 * log₂((K_j + r + 8) / (K_j + 8)) < 1 / 4` (via `(17/16)^8 < 2`)
  have hlog_corr_nn : 0 ≤ 2 * (Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) / Real.log 2) := by
    have hge1 : (1 : ℝ) ≤ ((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    exact mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hge1) hlog2.le)
  have hlog_corr_lt : 2 * (Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) / Real.log 2) < 1 / 4 := by
    have hrat_le : ((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ) ≤ 17 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h16r : 16 * r ≤ K_j := le_trans (Nat.mul_le_mul_left 16 hr) h16_le
      have h16rR : 16 * (r : ℝ) ≤ (K_j : ℝ) := by exact_mod_cast h16r
      push_cast; linarith
    have h178 : (17 / 16 : ℝ) ^ 8 < 2 := by norm_num
    have hl := Real.log_lt_log (by positivity) h178
    rw [Real.log_pow] at hl
    norm_num at hl
    have hl2 : Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) ≤ Real.log (17 / 16 : ℝ) :=
      Real.log_le_log (by positivity) hrat_le
    have hlt8 : 8 * Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) < Real.log 2 := by linarith
    have hdiv := (div_lt_iff₀ hlog2).mpr
      (by linarith : Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) < (1 / 8 : ℝ) * Real.log 2)
    linarith
  have htdiff : critTarget (K_j + r) - critTarget K_j =
      (r : ℝ) * (Real.log 3 / Real.log 2) -
        2 * (Real.log (((K_j + r + 8 : ℕ) : ℝ) / ((K_j + 8 : ℕ) : ℝ)) / Real.log 2) := by
    unfold critTarget
    rw [Real.log_div (by positivity) (by positivity), sub_div]
    push_cast; ring
  have hfl_lo : critTarget (K_j + r) - critTarget K_j - 1 <
      (⌊critTarget (K_j + r)⌋₊ : ℝ) - (⌊critTarget K_j⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (critTarget (K_j + r)), Nat.floor_le (critTarget_nonneg K_j)]
  have hfl_hi : (⌊critTarget (K_j + r)⌋₊ : ℝ) - (⌊critTarget K_j⌋₊ : ℝ) <
      critTarget (K_j + r) - critTarget K_j + 1 := by
    linarith [Nat.floor_le (critTarget_nonneg (K_j + r)), Nat.lt_floor_add_one (critTarget K_j)]
  have hcrit_lo : (3 / 2 : ℝ) * (r : ℝ) - 1 / 2 ≤ ((3 * (r / 2) + r % 2 : ℕ) : ℝ) := by
    have hnat : 3 * r ≤ 2 * (3 * (r / 2) + r % 2) + 1 := by omega
    have hR : 3 * (r : ℝ) ≤ 2 * ((3 * (r / 2) + r % 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hcrit_hi : ((3 * (r / 2) + r % 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (r : ℝ) + 1 / 2 := by
    have hnat : 2 * (3 * (r / 2) + r % 2) ≤ 3 * r + 1 := by omega
    have hR : 2 * ((3 * (r / 2) + r % 2 : ℕ) : ℝ) ≤ 3 * (r : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hsum_critR : (∑ t ∈ Finset.range r, (critSubSeq (K_j + t) : ℝ)) =
      ((3 * (r / 2) + r % 2 : ℕ) : ℝ) := by exact_mod_cast hsum_crit
  rw [hsum_critR]
  refine ⟨?_, ?_, ?_⟩
  · -- Partial window: `sum_crit ≤ floor_diff + 2`
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have h32 : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by linarith [log2_three_gt_19_12_29b]
    have hrmul : (3 / 2 : ℝ) * (r : ℝ) ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := by
      have := mul_le_mul_of_nonneg_left h32.le hr_nn; linarith
    linarith
  · -- Full window `r = 2 * 2^j`: `sum_crit = 3 * 2^j ≤ floor_diff`
    intro hr_eq
    have hfull_eq : ((3 * (r / 2) + r % 2 : ℕ) : ℝ) = 3 * (2 : ℝ) ^ j := by
      rw [hr_eq, show 2 * 2 ^ j / 2 = 2 ^ j by omega, show 2 * 2 ^ j % 2 = 0 by omega]
      push_cast; ring
    have h2j_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : 8 ≤ 2 ^ j := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
      exact_mod_cast this
    have hrR : (r : ℝ) = 2 * (2 : ℝ) ^ j := by rw [hr_eq]; push_cast; ring
    have hmul19 : (19 / 6 : ℝ) * (2 : ℝ) ^ j ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := by
      rw [hrR]
      have h := mul_le_mul_of_nonneg_left log2_three_gt_19_12_29b.le (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ j)
      linarith
    rw [hfull_eq]
    linarith
  · -- Upper bound on excess loss: `floor_diff - sum_crit ≤ (1/5) * 2^j + 2`
    have hr_leR : (r : ℝ) ≤ 2 * (2 : ℝ) ^ j := by exact_mod_cast hr
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hmul85 : (r : ℝ) * (Real.log 3 / Real.log 2) ≤ (8 / 5 : ℝ) * (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left log2_three_lt_8_5_29b.le hr_nn; linarith
    linarith

/-- Unified inductive decomposition of `critSubSum K` vs `⌊critTarget K⌋₊` across all windows `j < n`. -/
private theorem critSubSum_vs_base_of_le (n : ℕ) :
    ∀ K : ℕ, K ≤ 2 ^ 2 ^ n →
      (critSubSum K : ℝ) ≤ (⌊critTarget K⌋₊ : ℝ) + 2 ∧
      (K = 2 ^ 2 ^ n → (critSubSum K : ℝ) ≤ (⌊critTarget K⌋₊ : ℝ)) ∧
      (⌊critTarget K⌋₊ : ℝ) - (critSubSum K : ℝ) ≤ (1 / 5 : ℝ) * (2 : ℝ) ^ n + 2 * (n : ℝ) := by
  have hsum_split : ∀ a b : ℕ, a ≤ b →
      critSubSum b = critSubSum a + ∑ t ∈ Finset.range (b - a), critSubSeq (a + t) ∧
      ⌊critTarget b⌋₊ = ⌊critTarget a⌋₊ + ∑ t ∈ Finset.range (b - a), critBaseVal (a + t) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    rw [Nat.add_sub_cancel_left]
    constructor
    · induction d with
      | zero => simp [critSubSum]
      | succ d ih =>
        unfold critSubSum at ih ⊢
        rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
    · rw [← critBaseVal_sum (a + d), ← critBaseVal_sum a]
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show a + (d + 1) = (a + d) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
  have hbase_range_eq : ∀ a d : ℕ,
      (∑ t ∈ Finset.range d, critBaseVal (a + t) : ℝ) =
        (⌊critTarget (a + d)⌋₊ : ℝ) - (⌊critTarget a⌋₊ : ℝ) := by
    intro a d
    have h := (hsum_split a (a + d) (Nat.le_add_right a d)).2
    rw [Nat.add_sub_cancel_left] at h
    have hR : (⌊critTarget (a + d)⌋₊ : ℝ) =
        (⌊critTarget a⌋₊ : ℝ) + ∑ t ∈ Finset.range d, (critBaseVal (a + t) : ℝ) := by exact_mod_cast h
    linarith
  have hwin_disj : ∀ j : ℕ, 3 ≤ j → 2 ^ 2 ^ j + 2 * 2 ^ j ≤ 2 ^ 2 ^ (j + 1) := by
    intro j hj
    have h1 : 2 * 2 ^ j < 2 ^ 2 ^ j := by
      calc 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
        _ < 2 ^ 2 ^ j := Nat.pow_lt_pow_right (by decide) (add_one_lt_two_pow_29b j hj)
    have h2 : 2 * 2 ^ 2 ^ j ≤ 2 ^ 2 ^ (j + 1) := by
      rw [← pow_succ', pow_succ (2 : ℕ) j]
      exact Nat.pow_le_pow_right (by decide) (by have := Nat.one_le_two_pow (n := j); omega)
    omega
  -- Helper: on any interval `[a, b)` disjoint from all `I_m` (`m ≥ 3`), `critSubSeq` equals `critBaseVal`
  have hflat : ∀ a b : ℕ, a ≤ b →
      (∀ k : ℕ, a ≤ k → k < b → ∀ m : ℕ, 3 ≤ m → ¬ (2 ^ 2 ^ m ≤ k ∧ k < 2 ^ 2 ^ m + 2 * 2 ^ m)) →
      (critSubSum b : ℝ) - (critSubSum a : ℝ) = (⌊critTarget b⌋₊ : ℝ) - (⌊critTarget a⌋₊ : ℝ) := by
    intro a b hab hout
    have hs := hsum_split a b hab
    have hcongr : ∑ t ∈ Finset.range (b - a), critSubSeq (a + t) =
        ∑ t ∈ Finset.range (b - a), critBaseVal (a + t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_lt := Finset.mem_range.mp ht
      exact critSubSeq_outside_eq_base (hout (a + t) (by omega) (by omega))
    have h1R : (critSubSum b : ℝ) = (critSubSum a : ℝ) + ((∑ t ∈ Finset.range (b - a), critSubSeq (a + t) : ℕ) : ℝ) := by
      exact_mod_cast hs.1
    have h2R : (⌊critTarget b⌋₊ : ℝ) = (⌊critTarget a⌋₊ : ℝ) + ((∑ t ∈ Finset.range (b - a), critBaseVal (a + t) : ℕ) : ℝ) := by
      exact_mod_cast hs.2
    rw [hcongr] at h1R
    linarith
  induction n with
  | zero =>
    intro K hK
    have hK_le : K ≤ 2 ^ 2 ^ 3 := le_trans hK (by decide)
    have hflat0 := hflat 0 K (Nat.zero_le K) fun k _ hk m hm ⟨hlo, _⟩ => by
      have hge : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ m :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm)
      omega
    simp only [critSubSum, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero,
      critTarget_zero, Nat.floor_zero] at hflat0
    have hEq : (critSubSum K : ℝ) = (⌊critTarget K⌋₊ : ℝ) := by simpa [critSubSum] using hflat0
    exact ⟨by linarith, fun _ => by linarith, by norm_num; linarith⟩
  | succ n ih =>
    intro K hK
    by_cases hKn : K ≤ 2 ^ 2 ^ n
    · have hsub := ih K hKn
      have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨hsub.1, fun hEq => ?_, ?_⟩
      · exfalso
        have hlt : 2 ^ 2 ^ n < 2 ^ 2 ^ (n + 1) :=
          Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (by omega))
        omega
      · push_cast; linarith
    · push Not at hKn
      -- Split into `n < 3` (no windows in `[2^{2^n}, 2^{2^{n+1}})`) vs `3 ≤ n` (exactly window `I_n`!)
      by_cases hn3 : n < 3
      · have hle3 : 2 ^ 2 ^ (n + 1) ≤ 2 ^ 2 ^ 3 :=
          Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
        have hflat0 := hflat 0 K (Nat.zero_le K) fun k _ hk m hm ⟨hlo, _⟩ => by
          have hge : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ m :=
            Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm)
          omega
        simp only [critSubSum, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero,
          critTarget_zero, Nat.floor_zero] at hflat0
        have hEq : (critSubSum K : ℝ) = (⌊critTarget K⌋₊ : ℝ) := by simpa [critSubSum] using hflat0
        have hpos : (0 : ℝ) ≤ (1 / 5 : ℝ) * (2 : ℝ) ^ (n + 1) + 2 * ((n + 1 : ℕ) : ℝ) := by positivity
        exact ⟨by linarith, fun _ => by linarith, by linarith⟩
      · push Not at hn3
        set K_n := 2 ^ 2 ^ n
        set E_n := K_n + 2 * 2 ^ n
        have hbase_n := ih K_n le_rfl
        have hprev_le : (critSubSum K_n : ℝ) ≤ (⌊critTarget K_n⌋₊ : ℝ) := hbase_n.2.1 rfl
        have hprev_loss : (⌊critTarget K_n⌋₊ : ℝ) - (critSubSum K_n : ℝ) ≤
            (1 / 5 : ℝ) * (2 : ℝ) ^ n + 2 * (n : ℝ) := hbase_n.2.2
        have hpow_succ : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n := by rw [pow_succ]; ring
        by_cases hKE : K ≤ E_n
        · -- `K` lies inside window `I_n = [K_n, E_n]`!
          set r := K - K_n
          have hr_le : r ≤ 2 * 2 ^ n := by dsimp only [r, E_n]; omega
          have hK_eq : K = K_n + r := by dsimp only [r]; omega
          have hw := critSubSeq_window_diff_bounds hn3 hr_le
          have hs := (hsum_split K_n K (by omega)).1
          have hsR : (critSubSum K : ℝ) =
              (critSubSum K_n : ℝ) + (∑ t ∈ Finset.range r, critSubSeq (K_n + t) : ℝ) := by
            exact_mod_cast hs
          rw [← hK_eq] at hw
          refine ⟨by linarith [hw.1], fun hEq => ?_, ?_⟩
          · exfalso
            have hlt : E_n < 2 ^ 2 ^ (n + 1) := by
              have hle := hwin_disj n hn3
              -- Actually `E_n = 2^{2^n} + 2 * 2^n < 2 * 2^{2^n} ≤ 2^{2^{n+1}}`
              have h1 : 2 * 2 ^ n < 2 ^ 2 ^ n := by
                calc 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
                  _ < 2 ^ 2 ^ n := Nat.pow_lt_pow_right (by decide) (add_one_lt_two_pow_29b n hn3)
              have h2 : 2 * 2 ^ 2 ^ n ≤ 2 ^ 2 ^ (n + 1) := by
                rw [← pow_succ', pow_succ (2 : ℕ) n]
                exact Nat.pow_le_pow_right (by decide) (by have := Nat.one_le_two_pow (n := n); omega)
              dsimp only [E_n, K_n]; omega
            omega
          · push_cast; linarith [hw.2.2]
        · -- `K` lies strictly past `E_n` inside the flat gap `(E_n, 2^{2^{n+1}}]`!
          push Not at hKE
          have hw := critSubSeq_window_diff_bounds hn3 (r := 2 * 2 ^ n) le_rfl
          have hsE := (hsum_split K_n E_n (Nat.le_add_right _ _)).1
          rw [show E_n - K_n = 2 * 2 ^ n by dsimp only [E_n]; omega] at hsE
          have hsER : (critSubSum E_n : ℝ) =
              (critSubSum K_n : ℝ) + (∑ t ∈ Finset.range (2 * 2 ^ n), critSubSeq (K_n + t) : ℝ) := by
            exact_mod_cast hsE
          have hgap := hflat E_n K (by omega) fun k hk1 hk2 m hm ⟨hlo, hhi⟩ => by
            by_cases hmn : m ≤ n
            · have hEm : 2 ^ 2 ^ m + 2 * 2 ^ m ≤ E_n := by
                have h1 : 2 ^ 2 ^ m ≤ K_n :=
                  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hmn)
                have h2 : 2 * 2 ^ m ≤ 2 * 2 ^ n :=
                  Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hmn)
                dsimp only [E_n]; omega
              omega
            · have hmn1 : n + 1 ≤ m := by omega
              have hge : 2 ^ 2 ^ (n + 1) ≤ 2 ^ 2 ^ m :=
                Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hmn1)
              omega
          have hfull_le : (critSubSum E_n : ℝ) ≤ (⌊critTarget E_n⌋₊ : ℝ) := by
            have := hw.2.1 rfl
            change (∑ t ∈ Finset.range (2 * 2 ^ n), critSubSeq (K_n + t) : ℝ) ≤
              (⌊critTarget E_n⌋₊ : ℝ) - (⌊critTarget K_n⌋₊ : ℝ) at this
            linarith
          have hfull_loss : (⌊critTarget E_n⌋₊ : ℝ) - (critSubSum E_n : ℝ) ≤
              (1 / 5 : ℝ) * (2 : ℝ) ^ (n + 1) + 2 * ((n + 1 : ℕ) : ℝ) := by
            have := hw.2.2
            change (⌊critTarget E_n⌋₊ : ℝ) - (⌊critTarget K_n⌋₊ : ℝ) -
              (∑ t ∈ Finset.range (2 * 2 ^ n), critSubSeq (K_n + t) : ℝ) ≤
              (1 / 5 : ℝ) * (2 : ℝ) ^ n + 2 at this
            push_cast; linarith
          refine ⟨by linarith, fun _ => by linarith, by linarith⟩

/-- **Pillar 2.2 Flagship — Explicit Critical-Drift `O(log K)`-Run Aperiodic Shadow & Unconditional Refutation (`wave29b_kills_critical_drift_sublinear_shadow`):**
1. **Binary `{1, 2}` Alphabet:** `∀ k, critSubSeq k = 1 ∨ critSubSeq k = 2`;
2. **Exact Logarithmic `[1, 2]`-Runs (`L_m = 2^m = log₂ K_m`, `L_m / K_m → 0`):**
   For every `m ≥ 3`, letting `K_m := 2 ^ 2 ^ m` and `L_m := 2 ^ m`:
   - `∀ j < L_m, critSubSeq (K_m + 2 * j) = 1 ∧ critSubSeq (K_m + 2 * j + 1) = 2`,
   - `Nat.log 2 K_m = L_m`,
   - `3 * (L_m : ℝ) - ((K_m : ℝ) * (Real.log 3 / Real.log 2) - (critSubSum K_m : ℝ)) ≥ (4 / 5 : ℝ) * (2 : ℝ) ^ m - 2 * (m : ℝ) + 3`
     (hence `→ +∞` as `m → ∞`!),
   - `Tendsto (fun m => ((2 ^ m : ℕ) : ℝ) / ((2 ^ 2 ^ m : ℕ) : ℝ)) atTop (nhds 0)`;
3. **Automatic `c_∞ < ∞`:** `Summable (fun k : ℕ => (2 : ℝ) ^ critSubSum k / (3 : ℝ) ^ (k + 1))`;
4. **Critical Drift (`S_K / K → log₂ 3`):**
   `Tendsto (fun K : ℕ => (critSubSum K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2))`;
5. **Strict Aperiodicity:** `∀ K₀ P : ℕ, 1 ≤ P → ∃ k : ℕ, critSubSeq (K₀ + k + P) ≠ critSubSeq (K₀ + k)`;
6. **100% Unconditional Refutation on Frozen `Collatz.iter` (NO `c_∞` hypothesis, ALL shifts `K₀`!):**
   For EVERY odd `x₀` (`x₀ % 2 = 1`) and EVERY shift `K₀ : ℕ`:
   `¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = critSubSeq k)`! -/
theorem wave29b_kills_critical_drift_sublinear_shadow :
    (∀ k : ℕ, critSubSeq k = 1 ∨ critSubSeq k = 2) ∧
    (∀ m : ℕ, 3 ≤ m →
      (∀ j : ℕ, j < 2 ^ m →
        critSubSeq (2 ^ 2 ^ m + 2 * j) = 1 ∧ critSubSeq (2 ^ 2 ^ m + 2 * j + 1) = 2) ∧
      Nat.log 2 (2 ^ 2 ^ m) = 2 ^ m ∧
      (4 / 5 : ℝ) * (2 : ℝ) ^ m - 2 * (m : ℝ) + 3 ≤
        3 * ((2 ^ m : ℕ) : ℝ) -
          (((2 ^ 2 ^ m : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (critSubSum (2 ^ 2 ^ m) : ℝ))) ∧
    Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) / ((2 ^ 2 ^ m : ℕ) : ℝ)) atTop (nhds 0) ∧
    Summable (fun k : ℕ => (2 : ℝ) ^ critSubSum k / (3 : ℝ) ^ (k + 1)) ∧
    Tendsto (fun K : ℕ => (critSubSum K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) ∧
    (∀ K₀ P : ℕ, 1 ≤ P → ∃ k : ℕ, critSubSeq (K₀ + k + P) ≠ critSubSeq (K₀ + k)) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = critSubSeq k)) := by
  have hlog2 := log_two_pos_29b
  -- 1. Binary `{1, 2}` alphabet
  have hbin : ∀ k : ℕ, critSubSeq k = 1 ∨ critSubSeq k = 2 := by
    intro k
    unfold critSubSeq
    dsimp only
    split_ifs
    · left; rfl
    · right; rfl
    · exact critBaseVal_mem k
  -- 2. Logarithmic `[1, 2]`-runs and diverging excess-drift margin
  have hruns : ∀ m : ℕ, 3 ≤ m →
      (∀ j : ℕ, j < 2 ^ m →
        critSubSeq (2 ^ 2 ^ m + 2 * j) = 1 ∧ critSubSeq (2 ^ 2 ^ m + 2 * j + 1) = 2) ∧
      Nat.log 2 (2 ^ 2 ^ m) = 2 ^ m ∧
      (4 / 5 : ℝ) * (2 : ℝ) ^ m - 2 * (m : ℝ) + 3 ≤
        3 * ((2 ^ m : ℕ) : ℝ) -
          (((2 ^ 2 ^ m : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (critSubSum (2 ^ 2 ^ m) : ℝ)) := by
    intro m hm
    refine ⟨fun j hj => ?_, Nat.log_pow (by decide) (2 ^ m), ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [critSubSeq_window_spec hm (by omega)]; simp
      · rw [show 2 ^ 2 ^ m + 2 * j + 1 = 2 ^ 2 ^ m + (2 * j + 1) by omega,
            critSubSeq_window_spec hm (by omega)]
        simp
    · set K_m := 2 ^ 2 ^ m
      have hloss := (critSubSum_vs_base_of_le m K_m le_rfl).2.2
      have hfl_gt : critTarget K_m - 1 < (⌊critTarget K_m⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (critTarget K_m)]
      -- `K_m + 8 ≤ 2 * K_m = 2 ^ (2^m + 1)` ⇒ `log₂(K_m + 8) ≤ 2^m + 1`
      have h8_le : K_m + 8 ≤ 2 ^ (2 ^ m + 1) := by
        have hKm_ge : 8 ≤ K_m := by
          have : 8 ≤ 2 ^ 2 ^ 3 := by decide
          exact le_trans this (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hm))
        rw [pow_succ']; dsimp only [K_m] at hKm_ge ⊢; omega
      have hlog_km : Real.log ((K_m + 8 : ℕ) : ℝ) / Real.log 2 ≤ ((2 ^ m : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hlog2]
        have hR : ((K_m + 8 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ m + 1) := by exact_mod_cast h8_le
        have hl := Real.log_le_log (by positivity) hR
        rw [Real.log_pow] at hl
        push_cast at hl ⊢
        linarith
      have htdef : critTarget K_m = (K_m : ℝ) * (Real.log 3 / Real.log 2) -
          2 * (Real.log ((K_m + 8 : ℕ) : ℝ) / Real.log 2) + 6 := rfl
      have h2m_cast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
      rw [h2m_cast] at hlog_km ⊢
      linarith
  -- 3. `L_m / K_m = 2^m / 2^{2^m} → 0`
  have hsublin : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ) / ((2 ^ 2 ^ m : ℕ) : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max M₀ 2, fun m hm => ?_⟩
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hnn : 0 ≤ ((2 ^ m : ℕ) : ℝ) / ((2 ^ 2 ^ m : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    -- `2^m * 2^m ≤ 2^{2^m}` for `m ≥ 2` (since `2 * m ≤ 2^m` for `m ≥ 2`!)
    have h2m_le : 2 * m ≤ 2 ^ m := two_mul_le_two_pow_29b m hm2
    have hpow_le : 2 ^ m * 2 ^ m ≤ 2 ^ 2 ^ m := by
      rw [← pow_add, show m + m = 2 * m by omega]
      exact Nat.pow_le_pow_right (by decide) h2m_le
    have hm_lt_2m : m < 2 ^ m := Nat.lt_two_pow_self
    have hdiv_le : ((2 ^ m : ℕ) : ℝ) / ((2 ^ 2 ^ m : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_div_iff₀ (by positivity) hm_pos, one_mul]
      have hnat : 2 ^ m * m ≤ 2 ^ 2 ^ m := le_trans (Nat.mul_le_mul_left _ hm_lt_2m.le) hpow_le
      exact_mod_cast hnat
    have h1m_lt : 1 / (m : ℝ) < ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [div_lt_iff₀ hm_pos]
      have hgt : 1 / ε < (m : ℝ) := by
        have : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    linarith
  -- 4. Automatic `c_∞ < ∞`: `Summable (fun k => 2^{critSubSum k} / 3^{k + 1})` via telescoping `1 / ((k + 7)(k + 8))`!
  have hsum_crit : Summable (fun k : ℕ => (2 : ℝ) ^ critSubSum k / (3 : ℝ) ^ (k + 1)) := by
    have htele_sum : Summable (fun k : ℕ => (1 : ℝ) / (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ))) := by
      refine summable_of_sum_range_le (c := 1) (fun _ => by positivity) fun N => ?_
      have hpart : ∑ k ∈ Finset.range N, (1 : ℝ) / (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ)) =
          1 / 7 - 1 / ((N + 7 : ℕ) : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : ((N + 7 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((N + 8 : ℕ) : ℝ) ≠ 0 := by positivity
          have h3 : ((N + 1 + 7 : ℕ) : ℝ) = ((N + 8 : ℕ) : ℝ) := by push_cast; ring
          rw [h3]
          field_simp [h1, h2]
          push_cast; ring
      rw [hpart]
      have : (0 : ℝ) ≤ 1 / ((N + 7 : ℕ) : ℝ) := by positivity
      linarith
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (htele_sum.mul_left (256 / 3))
    -- Pick `n = k + 1` so `k ≤ 2 ^ 2 ^ (k + 1)`
    have hk_le : k ≤ 2 ^ 2 ^ (k + 1) :=
      le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) (le_trans (by omega) Nat.lt_two_pow_self.le))
    have hub := (critSubSum_vs_base_of_le (k + 1) k hk_le).1
    have hfl_le : (⌊critTarget k⌋₊ : ℝ) ≤ critTarget k := Nat.floor_le (critTarget_nonneg k)
    have hcrit_le : (critSubSum k : ℝ) ≤ critTarget k + 2 := by linarith
    -- `2^{critSubSum k} ≤ 2^{critTarget k + 2} = 256 * 3^k / (k + 8)^2`!
    have hpow_le : (2 : ℝ) ^ critSubSum k ≤ 256 * (3 : ℝ) ^ k / ((k + 8 : ℕ) : ℝ) ^ 2 := by
      have hlog_lhs : Real.log ((2 : ℝ) ^ critSubSum k) ≤
          Real.log (256 * (3 : ℝ) ^ k / ((k + 8 : ℕ) : ℝ) ^ 2) := by
        rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
        have h256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
          rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, Real.log_pow]; norm_num
        rw [h256]
        unfold critTarget at hcrit_le
        have hmul := mul_le_mul_of_nonneg_right hcrit_le hlog2.le
        have hd3 : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hlog2.ne'
        have hdk : Real.log ((k + 8 : ℕ) : ℝ) / Real.log 2 * Real.log 2 = Real.log ((k + 8 : ℕ) : ℝ) :=
          div_mul_cancel₀ _ hlog2.ne'
        have hrew : ((k : ℝ) * (Real.log 3 / Real.log 2) -
            2 * (Real.log ((k + 8 : ℕ) : ℝ) / Real.log 2) + 6 + 2) * Real.log 2 =
            8 * Real.log 2 + (k : ℝ) * Real.log 3 - 2 * Real.log ((k + 8 : ℕ) : ℝ) := by
          calc _ = (k : ℝ) * (Real.log 3 / Real.log 2 * Real.log 2) -
                2 * (Real.log ((k + 8 : ℕ) : ℝ) / Real.log 2 * Real.log 2) + 8 * Real.log 2 := by ring
            _ = _ := by rw [hd3, hdk]; ring
        rw [hrew] at hmul
        push_cast at hmul ⊢
        linarith
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ critSubSum k),
          ← Real.exp_log (by positivity : (0 : ℝ) < 256 * (3 : ℝ) ^ k / ((k + 8 : ℕ) : ℝ) ^ 2)]
      exact Real.exp_le_exp.mpr hlog_lhs
    have hden_le : (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ)) ≤ ((k + 8 : ℕ) : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 7 ≤ k + 8)) (by positivity)
    have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    calc (2 : ℝ) ^ critSubSum k / ((3 : ℝ) ^ k * 3)
        ≤ (256 * (3 : ℝ) ^ k / ((k + 8 : ℕ) : ℝ) ^ 2) / ((3 : ℝ) ^ k * 3) :=
          div_le_div_of_nonneg_right hpow_le (by positivity)
      _ = (256 / 3 : ℝ) * (1 / ((k + 8 : ℕ) : ℝ) ^ 2) := by field_simp [h3ne]
      _ ≤ (256 / 3 : ℝ) * (1 / (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden_le) (by norm_num)
  -- 5. Critical drift: `critSubSum K / K → log₂ 3`
  have hdrift : Tendsto (fun K : ℕ => (critSubSum K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) := by
    -- Show `|critSubSum K - K * log₂ 3| ≤ 10 * log₂(K + 8) + 10` for all `K ≥ 1`, and `log₂(K + 8) / K → 0`!
    have hlog_div : Tendsto (fun K : ℕ => Real.log ((K + 8 : ℕ) : ℝ) / (K : ℝ)) atTop (nhds 0) := by
      -- Compare `log (K + 8) ≤ 2 * sqrt (K + 8)` via `log u ≤ u - 1` at `u = sqrt (K + 8)`!
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / ε) ^ 2)
      refine ⟨max N₀ 8, fun K hK => ?_⟩
      have hK8 : 8 ≤ K := le_trans (le_max_right _ _) hK
      have hK0 : N₀ ≤ K := le_trans (le_max_left _ _) hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hnn : 0 ≤ Real.log ((K + 8 : ℕ) : ℝ) / (K : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 8))) hKpos.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hsq_pos : 0 < Real.sqrt ((K + 8 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hlog_le : Real.log ((K + 8 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((K + 8 : ℕ) : ℝ) := by
        have h1 : Real.log ((K + 8 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((K + 8 : ℕ) : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((K + 8 : ℕ) : ℝ))]
          rw [Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsq_pos
        linarith
      have hsq_le : Real.sqrt ((K + 8 : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
        calc Real.sqrt ((K + 8 : ℕ) : ℝ)
            ≤ Real.sqrt (4 * (K : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K + 8 ≤ 4 * K))
          _ = Real.sqrt 4 * Real.sqrt (K : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (K : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hgt : (4 / ε) ^ 2 < (K : ℝ) := by
        have : (N₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
        linarith
      have hsq_gt : 4 / ε < Real.sqrt (K : ℝ) := by
        have := Real.sqrt_lt_sqrt (sq_nonneg (4 / ε)) hgt
        rwa [Real.sqrt_sq (by positivity)] at this
      have hdiv_lt : 4 / Real.sqrt (K : ℝ) < ε := by
        have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
        rw [div_lt_iff₀ hsqK_pos]
        have := (div_lt_iff₀ hε).mp hsq_gt
        linarith
      have hK_eq : (K : ℝ) = Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := (Real.mul_self_sqrt hKpos.le).symm
      have hstep : Real.log ((K + 8 : ℕ) : ℝ) / (K : ℝ) ≤ 4 / Real.sqrt (K : ℝ) := by
        have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
        rw [div_le_div_iff₀ hKpos hsqK_pos]
        have hle4 : Real.log ((K + 8 : ℕ) : ℝ) ≤ 4 * Real.sqrt (K : ℝ) := by linarith
        calc Real.log ((K + 8 : ℕ) : ℝ) * Real.sqrt (K : ℝ)
            ≤ 4 * Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := mul_le_mul_of_nonneg_right hle4 hsqK_pos.le
          _ = 4 * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := mul_assoc _ _ _
          _ = 4 * (K : ℝ) := by rw [← hK_eq]
      linarith
    have hconst_div : Tendsto (fun K : ℕ => (10 : ℝ) / (K : ℝ)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (10 / ε)
      refine ⟨max N₀ 1, fun K hK => ?_⟩
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by have := le_max_right N₀ 1; omega : 0 < K)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hKpos]
      have hgt : 10 / ε < (K : ℝ) := by
        have : (N₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
        linarith
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have herr_tend : Tendsto (fun K : ℕ => (10 / Real.log 2) * (Real.log ((K + 8 : ℕ) : ℝ) / (K : ℝ)) + 10 / (K : ℝ))
        atTop (nhds 0) := by
      simpa using (hlog_div.const_mul (10 / Real.log 2)).add hconst_div
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp herr_tend) ε hε
    refine ⟨max K₁ 2, fun K hK => ?_⟩
    have hK2 : 2 ≤ K := le_trans (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    -- Choose `n = Nat.log 2 (Nat.log 2 K) + 1`, so `K < 2 ^ 2 ^ n` and `2 ^ n ≤ 2 * Nat.log 2 K ≤ 2 * log₂ K`!
    set lg1 := Nat.log 2 K
    have hlg1_pos : 1 ≤ lg1 := by
      dsimp only [lg1]; exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ K)
    set n := Nat.log 2 lg1 + 1
    have hlg1_lt : lg1 < 2 ^ n := Nat.lt_pow_succ_log_self (by decide) lg1
    have hK_lt : K < 2 ^ 2 ^ n := by
      have h1 : K < 2 ^ (lg1 + 1) := Nat.lt_pow_succ_log_self (by decide) K
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have h2n_le : 2 ^ n ≤ 2 * lg1 := by
      dsimp only [n]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hlg1_le_log : (lg1 : ℝ) ≤ Real.log ((K + 8 : ℕ) : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have h1 : (2 : ℝ) ^ lg1 ≤ ((K + 8 : ℕ) : ℝ) := by
        have hnat : 2 ^ lg1 ≤ K := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast (by omega : 2 ^ lg1 ≤ K + 8)
      have hl := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at hl
    have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2n_le_log : (2 : ℝ) ^ n ≤ 2 * (Real.log ((K + 8 : ℕ) : ℝ) / Real.log 2) := by
      have hR : (2 : ℝ) ^ n ≤ 2 * (lg1 : ℝ) := by exact_mod_cast h2n_le
      linarith
    have hbounds := critSubSum_vs_base_of_le n K hK_lt.le
    have hfl_le : (⌊critTarget K⌋₊ : ℝ) ≤ critTarget K := Nat.floor_le (critTarget_nonneg K)
    have hfl_gt : critTarget K - 1 < (⌊critTarget K⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (critTarget K)]
    have hlogK_nn : 0 ≤ Real.log ((K + 8 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 8))) hlog2.le
    have habs_diff : |(critSubSum K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2)| ≤
        (10 / Real.log 2) * Real.log ((K + 8 : ℕ) : ℝ) + 10 := by
      have h10 : (10 / Real.log 2) * Real.log ((K + 8 : ℕ) : ℝ) =
          10 * (Real.log ((K + 8 : ℕ) : ℝ) / Real.log 2) := by ring
      have htdef : critTarget K = (K : ℝ) * (Real.log 3 / Real.log 2) -
          2 * (Real.log ((K + 8 : ℕ) : ℝ) / Real.log 2) + 6 := rfl
      rw [h10, abs_le]
      constructor <;> linarith [hbounds.1, hbounds.2.2, hfl_le, hfl_gt, htdef]
    have hdist_le : |(critSubSum K : ℝ) / (K : ℝ) - Real.log 3 / Real.log 2| ≤
        (10 / Real.log 2) * (Real.log ((K + 8 : ℕ) : ℝ) / (K : ℝ)) + 10 / (K : ℝ) := by
      have hrew : (critSubSum K : ℝ) / (K : ℝ) - Real.log 3 / Real.log 2 =
          ((critSubSum K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2)) / (K : ℝ) := by
        field_simp [hKpos.ne']
      rw [hrew, abs_div, abs_of_pos hKpos]
      have hdiv := div_le_div_of_nonneg_right habs_diff hKpos.le
      rw [add_div, mul_div_assoc] at hdiv
      exact hdiv
    have hd := hK₁ K (le_trans (le_max_left _ _) hK)
    rw [Real.dist_eq, sub_zero] at hd
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdist_le (lt_of_le_of_lt (le_abs_self _) hd)
  -- 6. Strict Aperiodicity (10-line contradiction against `critSubSum K / K → log₂ 3 > 3 / 2`!)
  have haper : ∀ K₀ P : ℕ, 1 ≤ P → ∃ k : ℕ, critSubSeq (K₀ + k + P) ≠ critSubSeq (K₀ + k) := by
    intro K₀ P hP
    by_contra hper
    push Not at hper
    -- Pick `m ≥ 3` with `K₀ ≤ 2^{2^m}` and `2 * P + 2 ≤ 2 * 2^m`
    set m := max 3 (max K₀ (P + 2))
    have hm3 : 3 ≤ m := le_max_left _ _
    have hK₀_le : K₀ ≤ 2 ^ 2 ^ m :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 3 _))
        (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le))
    have hP_lt : P < 2 ^ m :=
      lt_of_lt_of_le (by have := le_max_right K₀ (P + 2); have := le_max_right 3 (max K₀ (P + 2)); omega)
        Nat.lt_two_pow_self.le
    set K_m := 2 ^ 2 ^ m
    have hper_from : ∀ n : ℕ, critSubSeq (K_m + n + P) = critSubSeq (K_m + n) := by
      intro n
      have h := hper ((K_m - K₀) + n)
      rwa [show K₀ + (K_m - K₀ + n) = K_m + n by omega] at h
    by_cases hP_odd : P % 2 = 1
    · -- `P` odd: `critSubSeq (K_m + P) = 2 ≠ 1 = critSubSeq K_m`!
      have h0 : critSubSeq K_m = 1 := by simpa using (hruns m hm3).1 0 (Nat.two_pow_pos m) |>.1
      have h1 : critSubSeq (K_m + P) = 2 := by
        have hspec := critSubSeq_window_spec hm3 (r := P) (by omega)
        simp [hP_odd] at hspec
        exact hspec
      have heq := hper_from 0
      simp only [add_zero] at heq
      omega
    · -- `P` even: `critSubSeq (K_m + n)` is alternating `1, 2, 1, 2, ...` for ALL `n`, forcing drift `3 / 2 ≠ log₂ 3`!
      have halt : ∀ n : ℕ, critSubSeq (K_m + n) = if n % 2 = 0 then 1 else 2 := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases hnP : n < P
          · exact critSubSeq_window_spec hm3 (by omega)
          · have hprev := ih (n - P) (by omega)
            have heq := hper_from (n - P)
            rw [show K_m + (n - P) + P = K_m + n by omega] at heq
            rw [heq, hprev]
            have hmod : (n - P) % 2 = n % 2 := by omega
            rw [hmod]
      -- For `N ≥ 1`, `critSubSum (K_m + 2 * N) = critSubSum K_m + 3 * N`, so ratio → `3 / 2`!
      have hsum_alt : ∀ N : ℕ, critSubSum (K_m + 2 * N) = critSubSum K_m + 3 * N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          unfold critSubSum at ih ⊢
          rw [show K_m + 2 * (N + 1) = (K_m + 2 * N) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have h1 := halt (2 * N)
          have h2 := halt (2 * N + 1)
          simp only [show 2 * N % 2 = 0 by omega, ↓reduceIte] at h1
          simp only [show (2 * N + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h2
          rw [show K_m + 2 * N + 1 = K_m + (2 * N + 1) by omega, h1, h2]
          omega
      have hlim_32 : Tendsto (fun N : ℕ => (critSubSum (K_m + 2 * N) : ℝ) / ((K_m + 2 * N : ℕ) : ℝ))
          atTop (nhds (3 / 2 : ℝ)) := by
        have hcomp : Tendsto (fun N : ℕ => (critSubSum (K_m + 2 * N) : ℝ) / ((K_m + 2 * N : ℕ) : ℝ))
            atTop (nhds (Real.log 3 / Real.log 2)) :=
          hdrift.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by omega⟩)
        -- Directly compute limit = 3 / 2 and contradict `log₂ 3 > 19 / 12 > 3 / 2`!
        rw [Metric.tendsto_atTop] at hcomp
        have hgap : 0 < Real.log 3 / Real.log 2 - 3 / 2 := by linarith [log2_three_gt_19_12_29b]
        obtain ⟨N₁, hN₁⟩ := hcomp ((Real.log 3 / Real.log 2 - 3 / 2) / 2) (by linarith)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((critSubSum K_m : ℝ) / ((Real.log 3 / Real.log 2 - 3 / 2) / 2))
        set N := max N₁ (max N₂ 1)
        have hN_ge1 : N₁ ≤ N := le_max_left _ _
        have hN_ge2 : N₂ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
        have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
        have hd := hN₁ N hN_ge1
        rw [hsum_alt N, Real.dist_eq, abs_lt] at hd
        have hden_pos : (0 : ℝ) < ((K_m + 2 * N : ℕ) : ℝ) := by positivity
        have hratio_le : ((critSubSum K_m + 3 * N : ℕ) : ℝ) / ((K_m + 2 * N : ℕ) : ℝ) ≤
            (3 / 2 : ℝ) + (critSubSum K_m : ℝ) / (N : ℝ) := by
          have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have h1 : ((critSubSum K_m + 3 * N : ℕ) : ℝ) ≤
              (3 / 2 : ℝ) * ((K_m + 2 * N : ℕ) : ℝ) + (critSubSum K_m : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) K_m]
          have h2 : (critSubSum K_m : ℝ) / ((K_m + 2 * N : ℕ) : ℝ) ≤ (critSubSum K_m : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNposR (by exact_mod_cast (by omega : N ≤ K_m + 2 * N))
          have h3 := div_le_div_of_nonneg_right h1 hden_pos.le
          rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne'] at h3
          linarith
        have htail_lt : (critSubSum K_m : ℝ) / (N : ℝ) < (Real.log 3 / Real.log 2 - 3 / 2) / 2 := by
          have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          rw [div_lt_iff₀ hNposR]
          have hgt : (critSubSum K_m : ℝ) / ((Real.log 3 / Real.log 2 - 3 / 2) / 2) < (N : ℝ) := by
            have : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
            linarith
          have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (Real.log 3 / Real.log 2 - 3 / 2) / 2)).mp hgt
          linarith
        linarith
      -- Unreachable (hlim_32 already derived False? Wait: we closed the goal inside hlim_32 by linarith!)
      exact absurd (tendsto_nhds_unique hlim_32
        (hdrift.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by omega⟩)))
        (by linarith [log2_three_gt_19_12_29b])
  -- 7. 100% UNCONDITIONAL REFUTATION ON FROZEN `Collatz.iter`!
  have hkill : ∀ x₀ K₀ : ℕ, x₀ % 2 = 1 → ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = critSubSeq k) := by
    intro x₀ K₀ hx₀ hmatch
    -- Step A: `syrValSum x₀ (K₀ + k) = syrValSum x₀ K₀ + critSubSum k` for all `k`
    have hsum_shift : ∀ k : ℕ, syrValSum x₀ (K₀ + k) = syrValSum x₀ K₀ + critSubSum k := by
      intro k
      induction k with
      | zero => simp [critSubSum]
      | succ k ih =>
        rw [show K₀ + (k + 1) = (K₀ + k) + 1 by omega, syrValSum_succ_29b, ih, hmatch k]
        unfold critSubSum; rw [Finset.sum_range_succ]; omega
    -- Step B: Automatic `Summable (syrTerm x₀)` (`c_∞ < ∞`) from `hsum_crit`!
    have hsum_tail : Summable (fun k : ℕ => syrTerm x₀ (k + K₀)) := by
      have heq : (fun k : ℕ => syrTerm x₀ (k + K₀)) =
          fun k : ℕ => ((2 : ℝ) ^ syrValSum x₀ K₀ / (3 : ℝ) ^ K₀) * ((2 : ℝ) ^ critSubSum k / (3 : ℝ) ^ (k + 1)) := by
        ext k
        unfold syrTerm
        rw [add_comm k K₀, hsum_shift k, pow_add, show K₀ + k + 1 = K₀ + (k + 1) by omega, pow_add]
        ring
      rw [heq]
      exact hsum_crit.mul_left _
    have hsum_x0 : Summable (syrTerm x₀) := (summable_nat_add_iff K₀).mp hsum_tail
    -- Step C: Apply Pillar 2.1's finite-`c_∞` excess-drift lock to `p = [1, 2]`!
    have hno_unb :=
      (divergent_excess_drift_sublinear_run_obstruction hx₀ (p := [1, 2])
        (by decide) (by simp) (by decide)).2.1 hsum_x0 |>.2
    apply hno_unb
    intro B
    -- Pick `m ≥ 3` large enough so `(4/5) * 2^m - 2 * m + 3 - (K₀ * log₂ 3 - S_{K₀}) ≥ B`!
    -- Since `2 * m + 10 ≤ (2 / 5) * 2^m` for `m ≥ 8` (in fact `2^m ≥ 20 * m`? Easier: `2^m ≥ 5 * m` for `m ≥ 5`!)
    set shiftC : ℝ := (K₀ : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K₀ : ℝ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (5 * (|B| + |shiftC| + 10))
    set m := max (max m₀ 5) 3
    have hm3 : 3 ≤ m := le_max_right _ _
    have hm5 : 5 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    set K_m := 2 ^ 2 ^ m
    set L_m := 2 ^ m
    have hrun : HasBlockRun x₀ (K₀ + K_m) [1, 2] L_m := by
      intro j hj
      have ha := (hruns m hm3).1 j hj
      have hv0 : syrVal (syrOdd x₀ (K₀ + K_m + j * 2)) = 1 := by
        rw [show K₀ + K_m + j * 2 = K₀ + (K_m + 2 * j) by omega, hmatch, ha.1]
      have hv1 : syrVal (syr (syrOdd x₀ (K₀ + K_m + j * 2))) = 2 := by
        rw [← syrOdd_succ_29b, show K₀ + K_m + j * 2 + 1 = K₀ + (K_m + 2 * j + 1) by omega, hmatch, ha.2]
      change syrValVec (syrOdd x₀ (K₀ + K_m + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    refine ⟨K₀ + K_m, L_m, hrun, ?_⟩
    have hmarg := (hruns m hm3).2.2
    have hsum3 : (([1, 2] : List ℕ).sum : ℝ) = 3 := by norm_num
    rw [hsum3, hsum_shift K_m]
    -- Show `5 * m ≤ 2 ^ m` for `m ≥ 5`
    have h5m : 5 * m ≤ 2 ^ m := five_mul_le_two_pow_29b m hm5
    have h5mR : 5 * (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h5m
    have hm_gt : 5 * (|B| + |shiftC| + 10) < (m : ℝ) := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      linarith
    have h2m_gt : (2 / 5 : ℝ) * (2 : ℝ) ^ m ≥ 2 * (m : ℝ) := by linarith
    have hrew : ((L_m : ℝ) * 3) - (((K₀ + K_m : ℕ) : ℝ) * (Real.log 3 / Real.log 2) -
        ((syrValSum x₀ K₀ + critSubSum K_m : ℕ) : ℝ)) =
        (3 * ((2 ^ m : ℕ) : ℝ) - (((2 ^ 2 ^ m : ℕ) : ℝ) * (Real.log 3 / Real.log 2) - (critSubSum K_m : ℝ))) -
          shiftC := by
      dsimp only [L_m, K_m, shiftC]; push_cast; ring
    rw [hrew]
    have hB_le : B ≤ |B| := le_abs_self B
    have hS_le : shiftC ≤ |shiftC| := le_abs_self shiftC
    linarith
  exact ⟨hbin, hruns, hsublin, hsum_crit, hdrift, haper, hkill⟩

/-! ### 2.3 Astronomical Unconditional Floor on `aperSeq` (`q₀ > 2^{91}`, `x₀ > 2^{95}`, and with `3^{124}` Lock: `x₀ > 2^{290}` & `x_{K₀ + 5} > 2^{292}`!) -/

/-- General `M`-step product bound for the coupled `aperSeq` recurrence
`9^{4m + 2} q_m = 2^{12m + 17} q_{m + 1} + 5`. -/
private theorem aperSeq_coupled_product_bound (q : ℕ → ℕ) (M : ℕ)
    (hrec : ∀ m : ℕ, m < M → 9 ^ (4 * m + 2) * q m = 2 ^ (12 * m + 17) * q (m + 1) + 5) :
    2 ^ (6 * M * M + 11 * M) * q M ≤ 9 ^ (2 * M * M) * q 0 ∧
    (1 ≤ M → 2 ^ (6 * M * M + 11 * M) * q M < 9 ^ (2 * M * M) * q 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsub := ih fun m hm => hrec m (Nat.lt_succ_of_lt hm)
    have hstep := hrec M (Nat.lt_succ_self M)
    have hexp9 : 2 * (M + 1) * (M + 1) = 2 * M * M + (4 * M + 2) := by ring
    have hexp2 : 6 * (M + 1) * (M + 1) + 11 * (M + 1) = (6 * M * M + 11 * M) + (12 * M + 17) := by ring
    have hstrict : 2 ^ (6 * (M + 1) * (M + 1) + 11 * (M + 1)) * q (M + 1) <
        9 ^ (2 * (M + 1) * (M + 1)) * q 0 := by
      rw [hexp9, hexp2, pow_add 2, pow_add 9]
      have h2pos : 0 < 2 ^ (6 * M * M + 11 * M) := Nat.two_pow_pos _
      calc 2 ^ (6 * M * M + 11 * M) * 2 ^ (12 * M + 17) * q (M + 1)
          = 2 ^ (6 * M * M + 11 * M) * (2 ^ (12 * M + 17) * q (M + 1)) := mul_assoc _ _ _
        _ < 2 ^ (6 * M * M + 11 * M) * (2 ^ (12 * M + 17) * q (M + 1) + 5) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right (by decide)) h2pos
        _ = 2 ^ (6 * M * M + 11 * M) * (9 ^ (4 * M + 2) * q M) := by rw [← hstep]
        _ = 9 ^ (4 * M + 2) * (2 ^ (6 * M * M + 11 * M) * q M) := mul_left_comm _ _ _
        _ ≤ 9 ^ (4 * M + 2) * (9 ^ (2 * M * M) * q 0) := Nat.mul_le_mul_left _ hsub.1
        _ = 9 ^ (2 * M * M) * 9 ^ (4 * M + 2) * q 0 := by
            rw [← mul_assoc, mul_comm (9 ^ (4 * M + 2))]
    exact ⟨hstrict.le, fun _ => hstrict⟩

/-- Exact `3^{124}` modular lower bound on `q₁₆`: any `q` with `3^{124} ∣ (2^{197} * q + 5)` and
`q % 8 = 5` satisfies `2^{197} < q` (in fact `q ≥ r3 + 3^{124} = 245676923392072743738641138517873133558009508681492124144077`). -/
private theorem q16_mod_three_pow_124_floor {q : ℕ}
    (hdvd : 3 ^ 124 ∣ 2 ^ 197 * q + 5) (hmod8 : q % 8 = 5) :
    245676923392072743738641138517873133558009508681492124144077 ≤ q ∧ 2 ^ 197 < q := by
  set r3 : ℕ := 100119089099003815695173572327595125339759982850926184525596
  set c3 : ℕ := 138162585005400240900571400246321555176820601186243218571157
  have hid : 2 ^ 197 * r3 + 5 = 3 ^ 124 * c3 := by norm_num [r3, c3]
  have hr3_lt : r3 < 3 ^ 124 := by norm_num [r3]
  have hr3_mod8 : r3 % 8 = 4 := by norm_num [r3]
  have hsum_val : r3 + 3 ^ 124 = 245676923392072743738641138517873133558009508681492124144077 := by
    norm_num [r3]
  have hgt_197 : 2 ^ 197 < 245676923392072743738641138517873133558009508681492124144077 := by
    norm_num
  -- `3^124 ∣ 2^197 * (q - r3)` in `ℤ`, and `gcd(3^124, 2^197) = 1` ⇒ `q % 3^124 = r3`!
  have hdvdZ : ((3 ^ 124 : ℕ) : ℤ) ∣ ((2 ^ 197 : ℕ) : ℤ) * ((q : ℤ) - (r3 : ℤ)) := by
    rcases hdvd with ⟨t, ht⟩
    refine ⟨(t : ℤ) - (c3 : ℤ), ?_⟩
    have htZ : ((2 ^ 197 : ℕ) : ℤ) * (q : ℤ) + 5 = ((3 ^ 124 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast ht
    have hidZ : ((2 ^ 197 : ℕ) : ℤ) * (r3 : ℤ) + 5 = ((3 ^ 124 : ℕ) : ℤ) * (c3 : ℤ) := by exact_mod_cast hid
    rw [mul_sub, mul_sub, ← htZ, ← hidZ, add_sub_add_right_eq_sub]
  have hcop : Nat.Coprime (3 ^ 124) (2 ^ 197) :=
    ((by decide : Nat.Coprime 3 2).pow_left 124).pow_right 197
  have hcopZ : IsCoprime ((3 ^ 124 : ℕ) : ℤ) ((2 ^ 197 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd_diff : ((3 ^ 124 : ℕ) : ℤ) ∣ ((q : ℤ) - (r3 : ℤ)) :=
    hcopZ.dvd_of_dvd_mul_left hdvdZ
  rcases hdvd_diff with ⟨k, hk⟩
  -- Since `r3 < 3^124` and `q ≥ 0`, `k ≥ 0`!
  have hk_nn : 0 ≤ k := by
    by_contra hlt; push Not at hlt
    have hk_le : k ≤ -1 := Int.le_sub_one_of_lt hlt
    have h3_nn : (0 : ℤ) ≤ ((3 ^ 124 : ℕ) : ℤ) := Int.natCast_nonneg _
    have hmul_le : ((3 ^ 124 : ℕ) : ℤ) * k ≤ -((3 ^ 124 : ℕ) : ℤ) := by
      have := Int.mul_le_mul_of_nonneg_left hk_le h3_nn
      rwa [mul_neg_one] at this
    have hr3Z : (r3 : ℤ) < ((3 ^ 124 : ℕ) : ℤ) := by exact_mod_cast hr3_lt
    have hq_neg : (q : ℤ) < 0 := by
      have hq_eqZ : (q : ℤ) = (r3 : ℤ) + ((3 ^ 124 : ℕ) : ℤ) * k := eq_add_of_sub_eq' hk
      have hle_sub : (q : ℤ) ≤ (r3 : ℤ) - ((3 ^ 124 : ℕ) : ℤ) := by
        rw [hq_eqZ, sub_eq_add_neg]
        exact Int.add_le_add_left hmul_le (r3 : ℤ)
      exact lt_of_le_of_lt hle_sub (sub_neg.mpr hr3Z)
    exact not_lt_of_ge (Int.natCast_nonneg q) hq_neg
  set kn : ℕ := k.toNat
  have hq_eq : q = r3 + 3 ^ 124 * kn := by
    have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk_nn
    have hZ : (q : ℤ) = (r3 : ℤ) + ((3 ^ 124 : ℕ) : ℤ) * (kn : ℤ) := by
      rw [hkn]; exact eq_add_of_sub_eq' hk
    exact_mod_cast hZ
  have hkn_ne0 : kn ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hq_eq
    rw [hq_eq, hr3_mod8] at hmod8
    exact absurd hmod8 (by decide)
  have hge : r3 + 3 ^ 124 ≤ q := by
    rw [hq_eq]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hkn_ne0)) r3
  rw [hsum_val] at hge
  exact ⟨hge, lt_of_lt_of_le hgt_197 hge⟩

/-- Generic power-certificate engine for `aperSeq_forces_astronomical_start_past_barina`:
    parameterizing by free base variables `(b9, b2, q16)` keeps all exponents `> 256` symbolic
    so Lean never attempts ground `Nat.pow` evaluation above `exponentiation.threshold`. -/
private theorem aperSeq_power_certs_29b {b9 b2 q16 : ℕ}
    (hb2_pos : 0 < b2) (hb9_sq : b9 ^ 2 = 81)
    (hb2_500 : 500 * b2 = 1000) (hb2_4 : 4 = b2 ^ 2) (hb2_6 : 64 = b2 ^ 6) (hb2_8 : 256 = b2 ^ 8)
    (hb2_11 : 11 ≤ b2 ^ 4)
    (h64 : b9 ^ 64 * 1000 < 918 * b2 ^ 203)
    (hq1 : 101 * b2 ^ 197 < 100 * q16)
    (hq2 : 6464 * b2 ^ 197 < 8100 * q16)
    (hq3 : 6464 * b2 ^ 197 < 6400 * q16) :
    b2 ^ 286 * b9 ^ 512 < b2 ^ 1712 * q16 ∧
    b2 ^ 275 * b9 ^ 510 < b2 ^ 1695 * q16 ∧
    b2 ^ 91 * b9 ^ 512 < b2 ^ 1712 * 5 ∧
    (3 * b2 ^ 95 + 11) * b9 ^ 512 < 64 * (b2 ^ 1712 * 5) ∧
    (3 * b2 ^ 290 + 11) * b9 ^ 512 < 64 * (b2 ^ 1712 * q16) := by
  have hlt_l : ∀ k a b : ℕ, a < b → b2 ^ k * a < b2 ^ k * b :=
    fun _ _ _ h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos hb2_pos)
  have hlt_r : ∀ k a b : ℕ, a < b → a * b2 ^ k < b * b2 ^ k :=
    fun _ _ _ h => Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hb2_pos)
  have hlt_cl : ∀ c k a b : ℕ, 0 < c → a < b → c * b2 ^ k * a < c * b2 ^ k * b :=
    fun _ _ _ _ hc h => Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hc (Nat.pow_pos hb2_pos))
  have hlt_cr : ∀ c k a b : ℕ, 0 < c → a < b → a * (c * b2 ^ k) < b * (c * b2 ^ k) :=
    fun _ _ _ _ hc h => Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hc (Nat.pow_pos hb2_pos))
  have h9_512_ub : b9 ^ 512 * 100 < 101 * b2 ^ 1623 := by
    have hpow8 : (b9 ^ 64 * 1000) ^ 8 < (918 * b2 ^ 203) ^ 8 := Nat.pow_lt_pow_left h64 (by decide)
    have h918 : 918 ^ 8 * 100 < 101 * 500 * 1000 ^ 7 := by norm_num
    have hlhs : (b9 ^ 64 * 1000) ^ 8 = b9 ^ 512 * 1000 ^ 8 := by
      rw [mul_pow, ← pow_mul, show 64 * 8 = 512 by decide]
    have hrhs : (918 * b2 ^ 203) ^ 8 = 918 ^ 8 * b2 ^ 1624 := by
      rw [mul_pow, ← pow_mul, show 203 * 8 = 1624 by decide]
    rw [hlhs, hrhs] at hpow8
    have h1624 : b2 ^ 1624 = b2 * b2 ^ 1623 := by
      rw [show (1624 : ℕ) = 1623 + 1 by decide, pow_succ']
    have h1000_8 : 1000 ^ 8 = 1000 ^ 7 * 1000 := by
      rw [show (8 : ℕ) = 7 + 1 by decide, pow_succ]
    have hmul : b9 ^ 512 * 100 * 1000 ^ 8 < 101 * b2 ^ 1623 * 1000 ^ 8 := by
      calc b9 ^ 512 * 100 * 1000 ^ 8
          = b9 ^ 512 * 1000 ^ 8 * 100 := mul_right_comm _ _ _
        _ < 918 ^ 8 * b2 ^ 1624 * 100 := Nat.mul_lt_mul_of_pos_right hpow8 (by decide)
        _ = 918 ^ 8 * 100 * (b2 * b2 ^ 1623) := by rw [h1624, mul_right_comm]
        _ < (101 * 500 * 1000 ^ 7) * (b2 * b2 ^ 1623) :=
            hlt_cr b2 1623 _ _ hb2_pos h918
        _ = 101 * (500 * b2) * 1000 ^ 7 * b2 ^ 1623 := by
            rw [← mul_assoc, mul_right_comm (101 * 500) (1000 ^ 7) b2, mul_assoc 101 500 b2, mul_assoc]
        _ = 101 * b2 ^ 1623 * (1000 ^ 7 * 1000) := by
            rw [hb2_500, mul_assoc 101 1000, mul_comm 1000 (1000 ^ 7),
                mul_right_comm 101 (1000 ^ 7 * 1000) (b2 ^ 1623)]
        _ = 101 * b2 ^ 1623 * 1000 ^ 8 := by rw [← h1000_8]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h1 : b2 ^ 286 * b9 ^ 512 < b2 ^ 1712 * q16 := by
    have hpow_eq : b2 ^ 286 * b2 ^ 1623 = b2 ^ 1712 * b2 ^ 197 := by
      rw [← pow_add, ← pow_add, show 286 + 1623 = 1712 + 197 by decide]
    have hmul : b2 ^ 286 * b9 ^ 512 * 100 < b2 ^ 1712 * q16 * 100 := by
      calc b2 ^ 286 * b9 ^ 512 * 100
          = b2 ^ 286 * (b9 ^ 512 * 100) := mul_assoc _ _ _
        _ < b2 ^ 286 * (101 * b2 ^ 1623) := hlt_l 286 _ _ h9_512_ub
        _ = 101 * (b2 ^ 286 * b2 ^ 1623) := mul_left_comm _ _ _
        _ = 101 * (b2 ^ 1712 * b2 ^ 197) := by rw [hpow_eq]
        _ = b2 ^ 1712 * (101 * b2 ^ 197) := mul_left_comm _ _ _
        _ < b2 ^ 1712 * (100 * q16) := hlt_l 1712 _ _ hq1
        _ = b2 ^ 1712 * q16 * 100 := by rw [mul_comm 100 q16, ← mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2 : b2 ^ 275 * b9 ^ 510 < b2 ^ 1695 * q16 := by
    have hpow_eq : b2 ^ 275 * b2 ^ 1623 = b2 ^ 1695 * (64 * b2 ^ 197) := by
      rw [hb2_6, ← pow_add, ← pow_add, ← pow_add, show 275 + 1623 = 1695 + (6 + 197) by decide]
    have h9_split : b9 ^ 510 * 8100 = b9 ^ 512 * 100 := by
      rw [show (8100 : ℕ) = 81 * 100 by decide, ← hb9_sq, ← mul_assoc, ← pow_add,
          show 510 + 2 = 512 by decide]
    have hmul : b2 ^ 275 * b9 ^ 510 * 8100 < b2 ^ 1695 * q16 * 8100 := by
      calc b2 ^ 275 * b9 ^ 510 * 8100
          = b2 ^ 275 * (b9 ^ 510 * 8100) := mul_assoc _ _ _
        _ = b2 ^ 275 * (b9 ^ 512 * 100) := by rw [h9_split]
        _ < b2 ^ 275 * (101 * b2 ^ 1623) := hlt_l 275 _ _ h9_512_ub
        _ = 101 * (b2 ^ 275 * b2 ^ 1623) := mul_left_comm _ _ _
        _ = 101 * (b2 ^ 1695 * (64 * b2 ^ 197)) := by rw [hpow_eq]
        _ = b2 ^ 1695 * (101 * (64 * b2 ^ 197)) := mul_left_comm _ _ _
        _ = b2 ^ 1695 * (6464 * b2 ^ 197) := by rw [← mul_assoc 101 64, show 101 * 64 = 6464 by decide]
        _ < b2 ^ 1695 * (8100 * q16) := hlt_l 1695 _ _ hq2
        _ = b2 ^ 1695 * q16 * 8100 := by rw [mul_comm 8100 q16, ← mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h3 : b2 ^ 91 * b9 ^ 512 < b2 ^ 1712 * 5 := by
    have hpow_eq : b2 ^ 91 * b2 ^ 1623 = 4 * b2 ^ 1712 := by
      rw [hb2_4, ← pow_add, ← pow_add, show 91 + 1623 = 2 + 1712 by decide]
    have hmul : b2 ^ 91 * b9 ^ 512 * 100 < b2 ^ 1712 * 5 * 100 := by
      calc b2 ^ 91 * b9 ^ 512 * 100
          = b2 ^ 91 * (b9 ^ 512 * 100) := mul_assoc _ _ _
        _ < b2 ^ 91 * (101 * b2 ^ 1623) := hlt_l 91 _ _ h9_512_ub
        _ = 101 * (b2 ^ 91 * b2 ^ 1623) := mul_left_comm _ _ _
        _ = 101 * (4 * b2 ^ 1712) := by rw [hpow_eq]
        _ = 404 * b2 ^ 1712 := by rw [← mul_assoc, show 101 * 4 = 404 by decide]
        _ < 500 * b2 ^ 1712 := hlt_r 1712 _ _ (by decide)
        _ = b2 ^ 1712 * 5 * 100 := by rw [mul_comm 500, mul_assoc, show 5 * 100 = 500 by decide]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h4 : (3 * b2 ^ 95 + 11) * b9 ^ 512 < 64 * (b2 ^ 1712 * 5) := by
    have h11 : 11 ≤ b2 ^ 95 := le_trans hb2_11 (Nat.pow_le_pow_right hb2_pos (by decide))
    have h311 : 3 * b2 ^ 95 + 11 ≤ 4 * b2 ^ 95 := by
      calc 3 * b2 ^ 95 + 11 ≤ 3 * b2 ^ 95 + b2 ^ 95 := Nat.add_le_add_left h11 _
        _ = 4 * b2 ^ 95 := (Nat.succ_mul 3 _).symm
    have hpow_eq : 4 * b2 ^ 95 * b2 ^ 1623 = 256 * b2 ^ 1712 := by
      rw [hb2_4, hb2_8, ← pow_add, ← pow_add, ← pow_add, show 2 + 95 + 1623 = 8 + 1712 by decide]
    have hmul : (3 * b2 ^ 95 + 11) * b9 ^ 512 * 100 < 64 * (b2 ^ 1712 * 5) * 100 := by
      calc (3 * b2 ^ 95 + 11) * b9 ^ 512 * 100
          = (3 * b2 ^ 95 + 11) * (b9 ^ 512 * 100) := mul_assoc _ _ _
        _ ≤ (4 * b2 ^ 95) * (b9 ^ 512 * 100) := Nat.mul_le_mul_right _ h311
        _ < (4 * b2 ^ 95) * (101 * b2 ^ 1623) := hlt_cl 4 95 _ _ (by decide) h9_512_ub
        _ = 101 * (4 * b2 ^ 95 * b2 ^ 1623) := by rw [mul_left_comm, mul_assoc]
        _ = 101 * (256 * b2 ^ 1712) := by rw [hpow_eq]
        _ = 25856 * b2 ^ 1712 := by rw [← mul_assoc, show 101 * 256 = 25856 by decide]
        _ < 32000 * b2 ^ 1712 := hlt_r 1712 _ _ (by decide)
        _ = 64 * (b2 ^ 1712 * 5) * 100 := by
            rw [mul_comm (b2 ^ 1712) 5, ← mul_assoc 64 5,
                mul_right_comm (64 * 5) (b2 ^ 1712) 100, show 64 * 5 * 100 = 32000 by decide]
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h5 : (3 * b2 ^ 290 + 11) * b9 ^ 512 < 64 * (b2 ^ 1712 * q16) := by
    have h11 : 11 ≤ b2 ^ 290 := by
      refine le_trans hb2_11 ?_
      rw [show (290 : ℕ) = 4 + 143 + 143 by decide, pow_add, pow_add]
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb2_pos))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb2_pos))
    have h311 : 3 * b2 ^ 290 + 11 ≤ 4 * b2 ^ 290 := by
      calc 3 * b2 ^ 290 + 11 ≤ 3 * b2 ^ 290 + b2 ^ 290 := Nat.add_le_add_left h11 _
        _ = 4 * b2 ^ 290 := (Nat.succ_mul 3 _).symm
    have hpow_eq : 4 * b2 ^ 290 * b2 ^ 1623 = b2 ^ 1712 * (64 * b2 ^ 197) := by
      rw [hb2_4, hb2_6, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show 2 + 290 + 1623 = 1712 + (6 + 197) by decide]
    have hmul : (3 * b2 ^ 290 + 11) * b9 ^ 512 * 100 < 64 * (b2 ^ 1712 * q16) * 100 := by
      calc (3 * b2 ^ 290 + 11) * b9 ^ 512 * 100
          = (3 * b2 ^ 290 + 11) * (b9 ^ 512 * 100) := mul_assoc _ _ _
        _ ≤ (4 * b2 ^ 290) * (b9 ^ 512 * 100) := Nat.mul_le_mul_right _ h311
        _ < (4 * b2 ^ 290) * (101 * b2 ^ 1623) := hlt_cl 4 290 _ _ (by decide) h9_512_ub
        _ = 101 * (4 * b2 ^ 290 * b2 ^ 1623) := by rw [mul_left_comm, mul_assoc]
        _ = 101 * (b2 ^ 1712 * (64 * b2 ^ 197)) := by rw [hpow_eq]
        _ = b2 ^ 1712 * (101 * (64 * b2 ^ 197)) := mul_left_comm _ _ _
        _ = b2 ^ 1712 * (6464 * b2 ^ 197) := by rw [← mul_assoc 101 64, show 101 * 64 = 6464 by decide]
        _ < b2 ^ 1712 * (6400 * q16) := hlt_l 1712 _ _ hq3
        _ = 64 * (b2 ^ 1712 * q16) * 100 := by
            rw [show (6400 : ℕ) = 64 * 100 by decide, mul_assoc 64 100 q16,
                mul_left_comm (b2 ^ 1712) 64, mul_comm 100 q16, ← mul_assoc, ← mul_assoc,
                mul_assoc 64 (b2 ^ 1712) q16]
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Pillar 2.3 Flagship — Astronomical Unconditional Floor on `aperSeq` Past Bařina's `2^{71}` (`aperSeq_forces_astronomical_start_past_barina`):**
For EVERY odd `x₀` (`x₀ % 2 = 1`) and EVERY shift `K₀ : ℕ` realizing `aperSeq`
(`∀ k, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k`), setting
`K_m := K₀ + 4 * m * m + 1`, `L_m := 4 * m + 1`, and
`q_m := (syrOdd x₀ K_m + 5) / 2 ^ (3 * L_m + 2)`:
1. **Universal `m ≥ 0` Coupled Recurrence & `3^{8m + 4}` Modular Lock (Arbitrary Shift `K₀`!):**
   For EVERY `m : ℕ` (including `m = 0`!):
   - `twoVal (syrOdd x₀ K_m + 5) = 12 * m + 5`,
   - `2 ^ (12 * m + 5) * q_m = syrOdd x₀ K_m + 5`,
   - `q_m % 8 = 5`,
   - `9 ^ (4 * m + 2) * q_m = 2 ^ (12 * m + 17) * q_{m + 1} + 5`,
   - **Exact `3^{8m + 4}` Modular Lock:** `3 ^ (8 * m + 4) ∣ (2 ^ (12 * m + 17) * q_{m + 1} + 5)`;
2. **General `M`-Step Product Lock & Arbitrary-Shift Floor (`x_{K₀ + 5} > 2^{292}`!):**
   - For every `M ≥ 1`: `2 ^ (6 * M * M + 11 * M) * q_M < 9 ^ (2 * M * M) * q_0`,
   - From `m = 15`'s `3^{124}` modular lock: `2 ^ 197 < q_16`, `2 ^ 286 < q_0`,
     `2 ^ 275 < q_1`, AND **`2 ^ 292 < syrOdd x₀ (K₀ + 5)`** for **EVERY** shift `K₀`;
3. **At `K₀ = 0` (Direct Start Past Bařina's `2^{71}`):**
   - Exact starting relation `3 * x₀ + 11 = 64 * q_0`,
   - Pure-product bound (`m = 0..15`, `q₁₆ ≥ 5` alone): **`2 ^ 91 < q_0`** and **`2 ^ 95 < x₀`**
     (`> 2^{24}×` past `2^{71}`!),
   - Modular `3^{124}`-boosted bound: **`2 ^ 286 < q_0`** and **`2 ^ 290 < x₀`**
     (`> 2^{219}×` past `2^{71}`!)! -/
theorem aperSeq_forces_astronomical_start_past_barina {x₀ K₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hmatch : ∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k) :
    let q : ℕ → ℕ := fun m =>
      (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) / 2 ^ (12 * m + 5)
    (∀ m : ℕ,
      twoVal (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) = 12 * m + 5 ∧
      2 ^ (12 * m + 5) * q m = syrOdd x₀ (K₀ + 4 * m * m + 1) + 5 ∧
      q m % 8 = 5 ∧
      9 ^ (4 * m + 2) * q m = 2 ^ (12 * m + 17) * q (m + 1) + 5 ∧
      3 ^ (8 * m + 4) ∣ (2 ^ (12 * m + 17) * q (m + 1) + 5)) ∧
    (∀ M : ℕ, 1 ≤ M → 2 ^ (6 * M * M + 11 * M) * q M < 9 ^ (2 * M * M) * q 0) ∧
    (2 ^ 197 < q 16 ∧ 2 ^ 286 < q 0 ∧ 2 ^ 275 < q 1 ∧ 2 ^ 292 < syrOdd x₀ (K₀ + 5)) ∧
    (K₀ = 0 →
      3 * x₀ + 11 = 64 * q 0 ∧
      2 ^ 91 < q 0 ∧ 2 ^ 95 < x₀ ∧
      2 ^ 286 < q 0 ∧ 2 ^ 290 < x₀) := by
  dsimp only
  set q : ℕ → ℕ := fun m => (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) / 2 ^ (12 * m + 5)
  -- Wave 28B already proves everything for `m ≥ 1`; extend to `m = 0` cleanly!
  have h28 := (aperSeq_multidefect_mahler_z_and_cantor_rigidity.2.1 x₀ K₀ hx₀ hmatch).2.2
  -- Verify `m = 0` values of `aperSeq` (`aperSeq 0 = 1, 1 = 1, 2 = 2, 3 = 1, 4 = 1, 5 = 1, 6 = 2`)
  have ha0 : aperSeq 0 = 1 := by
    unfold aperSeq; simp [Nat.sqrt_eq 0]
  have ha1 : aperSeq 1 = 1 := by unfold aperSeq; simp
  have ha2 : aperSeq 2 = 2 := by
    unfold aperSeq; simp
  have ha3 : aperSeq 3 = 1 := by unfold aperSeq; simp
  have ha4 : aperSeq 4 = 1 := by
    unfold aperSeq
    have h4 : Nat.sqrt 4 = 2 := Nat.sqrt_eq 2
    simp [h4]
  have ha5 : aperSeq 5 = 1 := by unfold aperSeq; simp
  have ha6 : aperSeq 6 = 2 := by
    unfold aperSeq
    have hne : Nat.sqrt 6 * Nat.sqrt 6 ≠ 6 := by
      intro h
      have hle := Nat.sqrt_le 6
      rcases Nat.lt_or_ge (Nat.sqrt 6) 3 with hlt | hge
      · interval_cases (Nat.sqrt 6) <;> omega
      · have := Nat.mul_le_mul hge hge; omega
    simp [hne]
  have hrun0 : HasBlockRun x₀ (K₀ + 1) [1, 2] 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hv0 : syrVal (syrOdd x₀ (K₀ + 1)) = 1 := by rw [hmatch 1, ha1]
    have hv1 : syrVal (syr (syrOdd x₀ (K₀ + 1))) = 2 := by
      rw [← syrOdd_succ_29b, show K₀ + 1 + 1 = K₀ + 2 by omega, hmatch 2, ha2]
    change syrValVec (syrOdd x₀ (K₀ + 1 + 0 * 2)) 2 = [1, 2]
    simp only [zero_mul, add_zero, syrValVec, syrCValVec, hv0, hv1]
  have hdef0 : syrValVec (syrOdd x₀ (K₀ + 1 + 2 * 1)) 2 = [1, 1] := by
    have hv0 : syrVal (syrOdd x₀ (K₀ + 1 + 2 * 1)) = 1 := by
      rw [show K₀ + 1 + 2 * 1 = K₀ + 3 by omega, hmatch 3, ha3]
    have hv1 : syrVal (syr (syrOdd x₀ (K₀ + 1 + 2 * 1))) = 1 := by
      rw [← syrOdd_succ_29b, show K₀ + 1 + 2 * 1 + 1 = K₀ + 4 by omega, hmatch 4, ha4]
    simp only [syrValVec, syrCValVec, hv0, hv1]
  have hrun1_one : HasBlockRun x₀ (K₀ + 1 + 2 * 1 + 2) [1, 2] 1 := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hv0 : syrVal (syrOdd x₀ (K₀ + 1 + 2 * 1 + 2)) = 1 := by
      rw [show K₀ + 1 + 2 * 1 + 2 = K₀ + 5 by omega, hmatch 5, ha5]
    have hv1 : syrVal (syr (syrOdd x₀ (K₀ + 1 + 2 * 1 + 2))) = 2 := by
      rw [← syrOdd_succ_29b, show K₀ + 1 + 2 * 1 + 2 + 1 = K₀ + 6 by omega, hmatch 6, ha6]
    change syrValVec (syrOdd x₀ (K₀ + 1 + 2 * 1 + 2 + 0 * 2)) 2 = [1, 2]
    simp only [zero_mul, add_zero, syrValVec, syrCValVec, hv0, hv1]
  have hpin0 := multi_defect_two_adic_pinning_and_fp_uniqueness.2.2.2.2
    x₀ (K₀ + 1) 1 1 hx₀ (by decide) hrun0 hdef0 hrun1_one
  dsimp only at hpin0
  -- Combine `m = 0` and `m ≥ 1` into unified `hall`
  have hall : ∀ m : ℕ,
      twoVal (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) = 12 * m + 5 ∧
      2 ^ (12 * m + 5) * q m = syrOdd x₀ (K₀ + 4 * m * m + 1) + 5 ∧
      q m % 8 = 5 ∧
      9 ^ (4 * m + 2) * q m = 2 ^ (12 * m + 17) * q (m + 1) + 5 ∧
      3 ^ (8 * m + 4) ∣ (2 ^ (12 * m + 17) * q (m + 1) + 5) := by
    intro m
    have hrec_all :
        twoVal (syrOdd x₀ (K₀ + 4 * m * m + 1) + 5) = 12 * m + 5 ∧
        2 ^ (12 * m + 5) * q m = syrOdd x₀ (K₀ + 4 * m * m + 1) + 5 ∧
        q m % 8 = 5 ∧
        9 ^ (4 * m + 2) * q m = 2 ^ (12 * m + 17) * q (m + 1) + 5 := by
      cases m with
      | zero =>
        have h1 := h28 1 le_rfl
        dsimp only at h1
        have h1_mul : 2 ^ 17 * q 1 = syrOdd x₀ (K₀ + 5) + 5 := by
          simpa [q, show K₀ + 4 * 1 * 1 + 1 = K₀ + 5 by omega] using h1.2.1
        have h0_eq : q 0 = (syrOdd x₀ (K₀ + 1) + 5) / 2 ^ 5 := by simp [q]
        have hjump0 : syrOdd x₀ (K₀ + 5) + 5 = 9 ^ 2 * q 0 - 5 := by
          rw [h0_eq]
          simpa [show K₀ + 1 + 2 * 1 + 2 = K₀ + 5 by omega] using hpin0.2.2.2.1
        have hq0_mod8 : q 0 % 8 = 5 := by rw [h0_eq]; exact hpin0.2.2.1
        have hq0_pos : 1 ≤ q 0 := Nat.pos_of_ne_zero fun h => by rw [h] at hq0_mod8; norm_num at hq0_mod8
        have hrec0 : 9 ^ 2 * q 0 = 2 ^ 17 * q 1 + 5 := by
          have : 5 ≤ 9 ^ 2 * q 0 := le_trans (by decide : 5 ≤ 9 ^ 2) (Nat.le_mul_of_pos_right _ hq0_pos)
          omega
        refine ⟨by simpa using hpin0.1, by simpa [q] using hpin0.2.1, hq0_mod8, hrec0⟩
      | succ m' =>
        set m := m' + 1
        have hm := h28 m (by omega)
        dsimp only at hm
        have he1 : 3 * (4 * m + 1) + 2 = 12 * m + 5 := by omega
        have he2 : 3 * (4 * (m + 1) + 1) + 2 = 12 * m + 17 := by omega
        have he3 : 4 * m + 1 + 1 = 4 * m + 2 := by omega
        rw [he1, he2, he3] at hm
        exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
    refine ⟨hrec_all.1, hrec_all.2.1, hrec_all.2.2.1, hrec_all.2.2.2, ?_⟩
    refine ⟨q m, ?_⟩
    rw [← hrec_all.2.2.2, show 8 * m + 4 = 2 * (4 * m + 2) by omega, pow_mul]
    norm_num
  -- General M-step product lock
  have hprod : ∀ M : ℕ, 1 ≤ M → 2 ^ (6 * M * M + 11 * M) * q M < 9 ^ (2 * M * M) * q 0 :=
    fun M hM => (aperSeq_coupled_product_bound q M fun m _ => (hall m).2.2.2.1).2 hM
  -- Concrete `M = 16` product inequality: `2 ^ 1712 * q 16 < 9 ^ 512 * q 0`
  have hprod16 : 2 ^ 1712 * q 16 < 9 ^ 512 * q 0 := by
    have h := hprod 16 (by decide)
    rw [show 6 * 16 * 16 + 11 * 16 = 1712 by decide, show 2 * 16 * 16 = 512 by decide] at h
    exact h
  -- Concrete `m = 1..15` product inequality for `q 1` (arbitrary `K₀`!): `2 ^ 1695 * q 16 < 9 ^ 510 * q 1`
  have hprod1_16 : 2 ^ 1695 * q 16 < 9 ^ 510 * q 1 := by
    have hgen1 : ∀ k : ℕ, 2 ^ (6 * k * k + 23 * k) * q (k + 1) ≤ 9 ^ (2 * k * k + 4 * k) * q 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := (hall (k + 1)).2.2.2.1
        have he9 : 2 * (k + 1) * (k + 1) + 4 * (k + 1) = (2 * k * k + 4 * k) + (4 * (k + 1) + 2) := by ring
        have he2 : 6 * (k + 1) * (k + 1) + 23 * (k + 1) = (6 * k * k + 23 * k) + (12 * (k + 1) + 17) := by ring
        rw [he9, he2, pow_add 2, pow_add 9]
        calc 2 ^ (6 * k * k + 23 * k) * 2 ^ (12 * (k + 1) + 17) * q (k + 2)
            = 2 ^ (6 * k * k + 23 * k) * (2 ^ (12 * (k + 1) + 17) * q (k + 2)) := mul_assoc _ _ _
          _ ≤ 2 ^ (6 * k * k + 23 * k) * (2 ^ (12 * (k + 1) + 17) * q (k + 2) + 5) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ 5)
          _ = 2 ^ (6 * k * k + 23 * k) * (9 ^ (4 * (k + 1) + 2) * q (k + 1)) := by rw [← hstep]
          _ = 9 ^ (4 * (k + 1) + 2) * (2 ^ (6 * k * k + 23 * k) * q (k + 1)) := mul_left_comm _ _ _
          _ ≤ 9 ^ (4 * (k + 1) + 2) * (9 ^ (2 * k * k + 4 * k) * q 1) := Nat.mul_le_mul_left _ ih
          _ = 9 ^ (2 * k * k + 4 * k) * 9 ^ (4 * (k + 1) + 2) * q 1 := by
              rw [← mul_assoc, mul_comm (9 ^ (4 * (k + 1) + 2))]
    have hstep15 : 9 ^ 62 * q 15 = 2 ^ 197 * q 16 + 5 := by
      have h := (hall 15).2.2.2.1
      rw [show 4 * 15 + 2 = 62 by decide, show 12 * 15 + 17 = 197 by decide] at h
      exact h
    have h14 : 2 ^ 1498 * q 15 ≤ 9 ^ 448 * q 1 := by
      have h := hgen1 14
      rw [show 6 * 14 * 14 + 23 * 14 = 1498 by decide, show 2 * 14 * 14 + 4 * 14 = 448 by decide] at h
      exact h
    -- One strict step at `m = 15`: `2^1498 * q 15 ≤ 9^448 * q 1` and `9^62 * q 15 = 2^197 * q 16 + 5`!
    have he9 : 510 = 448 + 62 := by decide
    have he2 : 1695 = 1498 + 197 := by decide
    rw [he9, he2, pow_add 2, pow_add 9]
    have hlt_mul_pow2 : ∀ k a b : ℕ, a < b → 2 ^ k * a < 2 ^ k * b :=
      fun _ _ _ h => Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by decide))
    have hlt_step : 2 ^ 1498 * (2 ^ 197 * q 16) < 2 ^ 1498 * (2 ^ 197 * q 16 + 5) :=
      hlt_mul_pow2 1498 _ _ (Nat.lt_add_of_pos_right (by decide))
    have hstep_le : 9 ^ 62 * (2 ^ 1498 * q 15) ≤ 9 ^ 62 * (9 ^ 448 * q 1) :=
      Nat.mul_le_mul_left _ h14
    calc 2 ^ 1498 * 2 ^ 197 * q 16
        = 2 ^ 1498 * (2 ^ 197 * q 16) := mul_assoc _ _ _
      _ < 2 ^ 1498 * (2 ^ 197 * q 16 + 5) := hlt_step
      _ = 2 ^ 1498 * (9 ^ 62 * q 15) := by rw [← hstep15]
      _ = 9 ^ 62 * (2 ^ 1498 * q 15) := mul_left_comm _ _ _
      _ ≤ 9 ^ 62 * (9 ^ 448 * q 1) := hstep_le
      _ = 9 ^ 448 * 9 ^ 62 * q 1 := by rw [← mul_assoc, mul_comm (9 ^ 62)]
  -- Modular `3^{124}` lock on `q 16`!
  have hq16_mod : 245676923392072743738641138517873133558009508681492124144077 ≤ q 16 ∧ 2 ^ 197 < q 16 := by
    have hd := (hall 15).2.2.2.2
    rw [show 8 * 15 + 4 = 124 by decide, show 12 * 15 + 17 = 197 by decide] at hd
    exact q16_mod_three_pow_124_floor hd (hall 16).2.2.1
  set q16_min : ℕ := 245676923392072743738641138517873133558009508681492124144077
  have hq16_ge : q16_min ≤ q 16 := hq16_mod.1
  -- Fast symbolic power certificates via `aperSeq_power_certs_29b` (ZERO large-exponent reduction!)
  have hcerts := aperSeq_power_certs_29b (b9 := 9) (b2 := 2) (q16 := q16_min)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num [q16_min]) (by norm_num [q16_min]) (by norm_num [q16_min])
  have hq0_286 : 2 ^ 286 < q 0 := by
    have hlt : 2 ^ 286 * 9 ^ 512 < 9 ^ 512 * q 0 :=
      lt_of_lt_of_le hcerts.1 (le_trans (Nat.mul_le_mul_left _ hq16_ge) hprod16.le)
    exact Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm (2 ^ 286)] at hlt)
  have hq1_275 : 2 ^ 275 < q 1 := by
    have hlt : 2 ^ 275 * 9 ^ 510 < 9 ^ 510 * q 1 :=
      lt_of_lt_of_le hcerts.2.1 (le_trans (Nat.mul_le_mul_left _ hq16_ge) hprod1_16.le)
    exact Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm (2 ^ 275)] at hlt)
  have hx5_292 : 2 ^ 292 < syrOdd x₀ (K₀ + 5) := by
    have hx5_eq : 2 ^ 17 * q 1 = syrOdd x₀ (K₀ + 5) + 5 := by
      have h1 := (hall 1).2.1
      rw [show 12 * 1 + 5 = 17 by decide, show K₀ + 4 * 1 * 1 + 1 = K₀ + 5 by ring] at h1
      exact h1
    have hmul : 2 ^ 17 * (2 ^ 275 + 1) ≤ 2 ^ 17 * q 1 :=
      Nat.mul_le_mul_left (2 ^ 17) (Nat.add_one_le_of_lt hq1_275)
    have h292 : 2 ^ 17 * 2 ^ 275 = 2 ^ 292 := by rw [← pow_add, show 17 + 275 = 292 by decide]
    have h17_gt5 : 5 < 2 ^ 17 := by decide
    have hlt_add : 2 ^ 292 + 5 < syrOdd x₀ (K₀ + 5) + 5 := by
      calc 2 ^ 292 + 5
          < 2 ^ 292 + 2 ^ 17 := Nat.add_lt_add_left h17_gt5 _
        _ = 2 ^ 17 * (2 ^ 275 + 1) := by rw [mul_add, mul_one, h292]
        _ ≤ 2 ^ 17 * q 1 := hmul
        _ = syrOdd x₀ (K₀ + 5) + 5 := hx5_eq
    exact Nat.lt_of_add_lt_add_right hlt_add
  refine ⟨hall, hprod, ⟨hq16_mod.2, hq0_286, hq1_275, hx5_292⟩, fun hK0 => ?_⟩
  subst hK0
  -- Exact starting relation `3 * x₀ + 11 = 64 * q 0`!
  have hstep0 : 2 * syrOdd x₀ 1 = 3 * x₀ + 1 := by
    have hv0 : syrVal x₀ = 1 := by simpa [syrOdd, syrIter, syrCIter] using (hmatch 0).trans ha0
    have hsp := (syr_spec_29b x₀).1
    rw [hv0, pow_one] at hsp
    simpa [syrOdd, syrIter, syrCIter] using hsp
  have hq0_mul : 32 * q 0 = syrOdd x₀ 1 + 5 := by
    have h0 := (hall 0).2.1
    rw [show 2 ^ (12 * 0 + 5) = 32 by decide, show 0 + 4 * 0 * 0 + 1 = 1 by decide] at h0
    exact h0
  have hstart_eq : 3 * x₀ + 11 = 64 * q 0 := by
    calc 3 * x₀ + 11
        = (3 * x₀ + 1) + 10 := by ring
      _ = 2 * syrOdd x₀ 1 + 10 := by rw [← hstep0]
      _ = 2 * (syrOdd x₀ 1 + 5) := by ring
      _ = 2 * (32 * q 0) := by rw [← hq0_mul]
      _ = 64 * q 0 := by ring
  -- Pure product bound (`q 16 ≥ 5` alone, ZERO modular lock!): `2^91 < q 0` and `2^95 < x₀`!
  have hq16_ge5 : 5 ≤ q 16 := by
    rw [← (hall 16).2.2.1]
    exact Nat.mod_le (q 16) 8
  have hq0_91 : 2 ^ 91 < q 0 := by
    have hlt : 2 ^ 91 * 9 ^ 512 < 9 ^ 512 * q 0 :=
      lt_of_lt_of_le hcerts.2.2.1 (le_trans (Nat.mul_le_mul_left _ hq16_ge5) hprod16.le)
    exact Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm (2 ^ 91)] at hlt)
  have hx0_95 : 2 ^ 95 < x₀ := by
    have hlt : (3 * 2 ^ 95 + 11) * 9 ^ 512 < (3 * x₀ + 11) * 9 ^ 512 := by
      calc (3 * 2 ^ 95 + 11) * 9 ^ 512
          < 64 * (2 ^ 1712 * 5) := hcerts.2.2.2.1
        _ ≤ 64 * (2 ^ 1712 * q 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq16_ge5)
        _ < 64 * (9 ^ 512 * q 0) := Nat.mul_lt_mul_of_pos_left hprod16 (by decide)
        _ = (64 * q 0) * 9 ^ 512 := by rw [mul_left_comm, mul_comm (9 ^ 512)]
        _ = (3 * x₀ + 11) * 9 ^ 512 := by rw [hstart_eq]
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt2)
  have hx0_290 : 2 ^ 290 < x₀ := by
    have hlt : (3 * 2 ^ 290 + 11) * 9 ^ 512 < (3 * x₀ + 11) * 9 ^ 512 := by
      calc (3 * 2 ^ 290 + 11) * 9 ^ 512
          < 64 * (2 ^ 1712 * q16_min) := hcerts.2.2.2.2
        _ ≤ 64 * (2 ^ 1712 * q 16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq16_ge)
        _ < 64 * (9 ^ 512 * q 0) := Nat.mul_lt_mul_of_pos_left hprod16 (by decide)
        _ = (64 * q 0) * 9 ^ 512 := by rw [mul_left_comm, mul_comm (9 ^ 512)]
        _ = (3 * x₀ + 11) * 9 ^ 512 := by rw [hstart_eq]
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt2)
  exact ⟨hstart_eq, hq0_91, hx0_95, hq0_286, hx0_290⟩

/-! ### 2.4 Honest Wall — `3n - 1` `5`-Cycle Density-`1` Contrast & `aperSeq` Excess-Drift Survival Wall -/

private theorem syrMinusIter_five_cycle_29b (j : ℕ) :
    syrMinusIter j 5 = if j % 2 = 0 then 5 else 7 := by
  have h57 := wave27b_honest_wall.1.1
  have hsucc : ∀ n y : ℕ, syrMinusIter (n + 1) y = syrMinus (syrMinusIter n y) := by
    intro n; induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; exact ih (syrMinus y)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hsucc j 5, ih]
    by_cases hj : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      simp [hj, hodd, h57.1]
    · have hev : (j + 1) % 2 = 0 := by omega
      simp [hj, hev, h57.2.1]

/-- **Pillar 2.4 Flagship — Honest Wall (`wave29b_honest_wall`):**
1. **Exact `3n - 1` `5`-Cycle Contrast for Pillar 1:** Along `5 → 7 → 5` (`101₂ → 111₂ → 101₂`),
   EVERY step satisfies `popcount ≤ 3`, `zeroCount ≤ 1`, AND `bitTransitions ≤ 2`, so for EVERY `N`,
   `lowPopcountCountMinus 5 3 N = N`, `lowZeroCountMinus 5 1 N = N`, AND
   `lowTransitionCountMinus 5 2 N = N` — giving **exact asymptotic density `1`** for all three
   (maximally contrasting with **density `0`** on every finite-`c_∞` divergent orbit of frozen
   `Collatz.iter`!);
2. **Exact Excess-Drift Survival Wall on `aperSeq` for Pillar 2:** For EVERY `K ≥ 5500` and EVERY
   `L ≤ 2 * Nat.sqrt K + 2` (which bounds every `[1, 2]`- and `[2, 1]`-run of `aperSeq`),
   `3 * (L : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) - (aperSum K : ℝ)` (because `aperSeq` has
   linear excess `E_K ≥ (log₂ 3 - 3 / 2) K ≫ 6 √K`), cleanly separating critical/polylog-excess
   shadows (`critSubSeq`, unconditionally refuted by Pillar 2) from linear-excess `O(√K)`-run
   shadows (`aperSeq`)! -/
theorem wave29b_honest_wall :
    ((popcount 5 = 2 ∧ popcount 7 = 3 ∧ zeroCount 5 = 1 ∧ zeroCount 7 = 0 ∧
        bitTransitions 5 = 2 ∧ bitTransitions 7 = 0) ∧
      (∀ N : ℕ, lowPopcountCountMinus 5 3 N = N ∧
        lowZeroCountMinus 5 1 N = N ∧
        lowTransitionCountMinus 5 2 N = N) ∧
      Tendsto (fun N : ℕ => (lowPopcountCountMinus 5 3 N : ℝ) / (N : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ => (lowZeroCountMinus 5 1 N : ℝ) / (N : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ => (lowTransitionCountMinus 5 2 N : ℝ) / (N : ℝ)) atTop (nhds 1)) ∧
    (∀ K L : ℕ, 5500 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      3 * (L : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) - (aperSum K : ℝ)) := by
  -- Part 1: Exact `3n - 1` `5`-cycle values and density `1`
  have hp5 : popcount 5 = 2 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by decide, popcount_two_mul_add_one,
        show (2 : ℕ) = 2 * 1 by decide, popcount_two_mul, popcount_one]
  have hp7 : popcount 7 = 3 := by
    simpa using popcount_pow2_sub_one 3
  have hbl5 : bitLen 5 = 3 := bitLen_eq_of_bounds (by decide) (by decide) (by decide)
  have hbl7 : bitLen 7 = 3 := bitLen_eq_of_bounds (by decide) (by decide) (by decide)
  have hz5 : zeroCount 5 = 1 := by unfold zeroCount; rw [hbl5, hp5]
  have hz7 : zeroCount 7 = 0 := by unfold zeroCount; rw [hbl7, hp7]
  have ht5 : bitTransitions 5 = 2 := by unfold bitTransitions; rw [hbl5]; decide
  have ht7 : bitTransitions 7 = 0 := by unfold bitTransitions; rw [hbl7]; decide
  have hcnt : ∀ N : ℕ, lowPopcountCountMinus 5 3 N = N ∧
      lowZeroCountMinus 5 1 N = N ∧
      lowTransitionCountMinus 5 2 N = N := by
    intro N
    refine ⟨?_, ?_, ?_⟩
    · unfold lowPopcountCountMinus
      have h : (Finset.range N).filter (fun k => popcount (syrMinusIter k 5) ≤ 3) = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro k _
        rw [syrMinusIter_five_cycle_29b k]
        split_ifs <;> omega
      rw [h, Finset.card_range]
    · unfold lowZeroCountMinus
      have h : (Finset.range N).filter (fun k => zeroCount (syrMinusIter k 5) ≤ 1) = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro k _
        rw [syrMinusIter_five_cycle_29b k]
        split_ifs <;> omega
      rw [h, Finset.card_range]
    · unfold lowTransitionCountMinus
      have h : (Finset.range N).filter (fun k => bitTransitions (syrMinusIter k 5) ≤ 2) = Finset.range N := by
        rw [Finset.filter_eq_self]
        intro k _
        rw [syrMinusIter_five_cycle_29b k]
        split_ifs <;> omega
      rw [h, Finset.card_range]
  have hone : Tendsto (fun N : ℕ => (N : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact (div_self hpos.ne').symm
  -- Part 2: `aperSeq` excess-drift survival wall directly from Wave 27B's `8^L * 2^{aperSum K} < 3^K`!
  have hwall_aper : ∀ K L : ℕ, 5500 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      3 * (L : ℝ) < (K : ℝ) * (Real.log 3 / Real.log 2) - (aperSum K : ℝ) := by
    intro K L hK hL
    have hlt := (wave27b_honest_wall.2 K L hK hL).2.2
    have hlog2 := log_two_pos_29b
    have hR : (2 : ℝ) ^ (3 * L + aperSum K) < (3 : ℝ) ^ K := by
      have hnat : 2 ^ (3 * L + aperSum K) = 8 ^ L * 2 ^ aperSum K := by
        rw [pow_add, pow_mul]; norm_num
      rw [← hnat] at hlt
      exact_mod_cast hlt
    have hl := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hl
    have hdiv := div_lt_div_of_pos_right hl hlog2
    rw [mul_div_cancel_right₀ _ hlog2.ne', mul_div_assoc] at hdiv
    push_cast at hdiv
    linarith
  exact ⟨⟨⟨hp5, hp7, hz5, hz7, ht5, ht7⟩, hcnt,
      hone.congr fun N => by rw [(hcnt N).1],
      hone.congr fun N => by rw [(hcnt N).2.1],
      hone.congr fun N => by rw [(hcnt N).2.2]⟩,
    hwall_aper⟩

end Pillar2ExcessDriftCritShadowAndAperFloor

end Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions

/-! ## Complete Public-Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.divergent_low_popcount_zero_density
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.divergent_low_zeros_and_transitions_zero_density
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.divergent_t13_sturmian_bitlen_walk_coupling
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.divergent_excess_drift_sublinear_run_obstruction
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.wave29b_kills_critical_drift_sublinear_shadow
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.aperSeq_forces_astronomical_start_past_barina
#print axioms Collatz.Wave29.BenfordPopcountAndCriticalDriftObstructions.wave29b_honest_wall

