import Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
import Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier

/-!
# Wave 26B — Global-Integrality Divergent-Orbit Obstructions, Slow-vs-Exponential Dichotomy & Carry-Coupled Mahler Shadows

This module directly attacks Wave 25R's **Test 15 (Aperiodic Integrality Gate)** on frozen
`Collatz.iter` along three complementary pillars:

## Pillar 1 — Exact Slow (`c_∞ = ∞`) vs. Exponential (`c_∞ < ∞`) Divergence Dichotomy (Closing Wave 25R Audit #2A)
- **`divergent_euler_product_subexponential`:** For EVERY odd divergent orbit (`IsDivergentOrbit x₀`,
  ZERO `c_∞ < ∞` assumption!), proves the exact logarithmic identity
  `S_K / K + log(x_K) / (K · log 2) = log₂ 3 + log(syrScaled x₀ K) / (K · log 2)`, the
  sub-exponential Euler product ceiling `∀ ε > 0, eventually syrScaled x₀ K ≤ (1 + ε)^K`, and
  **`Tendsto (fun K => Real.log (syrScaled x₀ K) / K) atTop (nhds 0)`** — even when `c_∞ = ∞`!
- **`divergent_slow_vs_exponential_dichotomy`:** Exact, exhaustive dichotomy on EVERY divergent orbit:
  - **Case 1 (Sub-Exponential / Slow Divergence — including EVERY `c_∞ = ∞` orbit):**
    `¬ Summable (syrTerm x₀)` automatically forces `lim inf (log x_K) / K = 0` AND
    **`lim sup S_K / K = log₂ 3`** (cannot stay bounded below `log₂ 3`), while full sub-exponential
    growth `log(x_K) / K → 0` holds **iff** `S_K / K → log₂ 3` exactly (squeezing slow divergent
    orbits onto the zero-measure critical line `S_K / K = log₂ 3`).
  - **Case 2 (Exponential Divergence — `c · (1 + δ)^K ≤ x_K` eventually):**
    Automatically forces `Summable (fun j => 1 / x_j)`, finite `c_∞ ∈ (x₀, ∞)`, and the entire
    Wave 24C Mahler-`3/2` shadow theory (`2^{a_K} T_{K+1} = 3 T_K - 1`, `1 < T_K`, `¬ T_K → 1`).
- **`divergent_poly_bounded_forces_critical_slope`:** Every polynomially bounded divergent orbit
  (`x_K ≤ C · (K + 1)^d`, e.g. Wave 25R's `2K + 1` model) satisfies `log(x_K) / K → 0`,
  `S_K / K → log₂ 3`, and eventually sits inside EVERY rational bracket `p₁ / q₁ < S_K / K < p₂ / q₂`.

## Pillar 2 — Global-Integrality Expanding-Block Divisibility Locks & Direct Test-15 Refutation of Linear-Gap Aperiodic Shadows
- **`syr_unconditional_growth_ceiling`:** Exact unconditional ceiling `2^K · (x_K + 1) ≤ 3^K · (x₀ + 1)`
  for EVERY odd `x₀` and EVERY `K` (ZERO divergence or `c_∞ < ∞` assumption).
- **`divergent_expanding_block_run_lower_bound`:** Whenever ANY nonempty expanding valuation block `p`
  (`2^{S(p)} < 3^{K(p)}`, `D := 3^{K(p)} - 2^{S(p)} > 0`, `C := patCarry p > 0`) repeats `L` consecutive
  times starting at step `K`, global integrality unconditionally locks
  `2^{L · S(p)} · (D · x_{K + L · K(p)} + C) = 3^{L · K(p)} · (D · x_K + C)`, forcing BOTH
  **`2^{L · S(p) + 1} ∣ (D · x_K + C)`** AND **`2^{L · S(p) + K + 1} ≤ (D · (x₀ + 1) + C) · 3^K`**.
- **`divergent_periodic_run_linear_cap`:** Universal linear-cap run bounds on ALL odd orbits:
  - `p = [1]` (Mersenne runs): eventually **`1000 * L ≤ 586 * K`** (`L ≤ 0.586 K`);
  - `p = [1, 2]` (Wave 24C `aperSeq` block): eventually **`1000 * L ≤ 196 * K`** (`L ≤ 0.196 K`);
  - General expanding `p`: `∀ ε > 0`, eventually `L · S(p) ≤ (log₂ 3 - 1 + ε) · K`.
- **`slow_divergent_expanding_run_sublinear`:** Couples the block lock with actual `S_K` and proves
  that along ANY critical-slope / slow divergent orbit (`S_K / K → log₂ 3`), EVERY expanding block
  run collapses from linear `O(K)` all the way down to **sublinear `o(K)`** (`∀ ε > 0`, eventually
  `L ≤ ε · K`)!
- **`wave26b_kills_linear_gap_aperiodic_shadows`:** Constructs the concrete aperiodic shadow sequence
  `linGapSeq` (satisfying ALL five Wave 24C `aperSeq` shadow properties: values in `{1, 2}`, strict
  non-eventual-periodicity, uniform sub-`log₂ 3` drift `2(S(K+r) - S(K)) ≤ 3r + 1`, bounded Mahler
  tail `1 < T_K ≤ 20` obeying `2^{a_K} T_{K+1} = 3 T_K - 1`, and unique finite-horizon `2`-adic
  realizability at EVERY `K`), and proves **UNCONDITIONALLY FOR EVERY ODD `x₀` AND EVERY SHIFT `K₀`**
  that NO integer orbit of frozen `Collatz.iter` can realize `linGapSeq`!

## Pillar 3 — Exact `S_K`-Cancelling MSB-Carry Law (`M_K = K (log₂ 3 - 1) + O(1)`), `c_∞ < ∞ ↔ Bounded Carry Discrepancy` & Honest `aperSeq` Wall
- **`syr_collatz_counts_and_bitLen_conservation`:** Bridges Wave 22B's `oddCount`, `evenCount`,
  `msbCarryCount` at time `T_K = syrValSum x₀ K + K` directly to Syracuse:
  `bitLen (syrOdd x₀ K) + syrValSum x₀ K = bitLen x₀ + K + syrMsbCount x₀ K`.
- **`divergent_bitLen_msb_carry_and_mahler_coupling`:**
  - **Exact `S_K` Cancellation Identity (ALL odd `x₀`, ALL `K`):**
    `K · (log₂ 3 - 1) + log₂(syrScaled x₀ K) - bitLen x₀ < M_K ≤ K · (log₂ 3 - 1) + log₂(syrScaled x₀ K) - bitLen x₀ + 1`.
  - **Universal Exact MSB-Carry Density on EVERY Divergent Orbit (NO `c_∞ < ∞` or drift assumption!):**
    `Tendsto (fun K => (syrMsbCount x₀ K : ℝ) / K) atTop (nhds (Real.log 3 / Real.log 2 - 1))`
    (`≈ 58.49625%`) AND `M_K + K - S_K → +∞` (so eventually `S_K < K + M_K`).
  - **Exact `O(1)` Bounded Discrepancy & Mahler-Tail Coupling when `c_∞ < ∞`:**
    `-1 < M_K - K · (log₂ 3 - 1) < log₂(syrCInfty x₀) - bitLen x₀ + 1` for EVERY `K`!
  - **Exact `↔` Equivalence:** `Summable (syrTerm x₀) ↔ BddAbove (Set.range (fun K => M_K - K · (log₂ 3 - 1)))`,
    while `¬ Summable (syrTerm x₀)` forces `M_K - K · (log₂ 3 - 1) → +∞`!
- **`wave26b_honest_wall`:** Proves honestly that Wave 24C's `aperSeq` has NO `[1]`-run of length `4`,
  maximal `[1, 2]`- and `[2, 1]`-runs bounded by `L ≤ 2 · Nat.sqrt K + 2`, and for ALL `K ≥ 6000`
  satisfies BOTH `1000 * L < 195 * K` AND `8^L · 2^{aperSum K} < 3^K` — cleanly demarcating the
  exact sublinear-gap frontier of Test 15.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave26.GlobalIntegralityAndCarryDivergence

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Filter Topology

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section SharedHelpers

private theorem twoVal_of_odd_26b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_26b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_26b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_26b hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_26b hodd]
      simpa using hodd

private theorem syr_spec_26b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_26b (Nat.succ_pos (3 * x))

private theorem syrVal_pos_26b {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  have hev : (3 * x + 1) % 2 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  unfold syrVal syrCVal
  rw [hm, twoVal_two_mul_26b hm_pos]
  omega

private theorem syrOdd_add_26b (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (syr x)

private theorem syrValSum_add_26b (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrVal x + syrValSum (syr x) (a + b) =
      (syrVal x + syrValSum (syr x) a) + syrValSum (syrOdd (syr x) a) b
    rw [ih (syr x)]
    omega

private theorem syrOdd_succ_26b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_26b x k 1

private theorem syrValSum_succ_26b (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  simpa [syrValSum, syrCValSum] using syrValSum_add_26b x k 1

private theorem syrOdd_odd_26b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syr_spec_26b x).2

private theorem syrOdd_pos_26b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_26b hx k; omega

private theorem syrOdd_ge_one_26b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    1 ≤ syrOdd x k := syrOdd_pos_26b hx k

private theorem three_pow_odd_26b (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem log_two_pos_26b : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem syrScaled_pos_26b {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    0 < syrScaled x₀ K := by
  have hx0_ge : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ x₀)
  have hge := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
  linarith

private theorem syrScaled_log_identity {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    Real.log (syrScaled x₀ K) =
      (syrValSum x₀ K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 + Real.log (syrOdd x₀ K : ℝ) := by
  unfold syrScaled
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hxk_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_26b hx₀ K
  rw [Real.log_mul (div_pos h2pos h3pos).ne' hxk_pos.ne',
      Real.log_div h2pos.ne' h3pos.ne',
      Real.log_pow, Real.log_pow]

private theorem tendsto_const_div_nat_zero_26b (c : ℝ) :
    Tendsto (fun K : ℕ => c / (K : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨N + 1, fun K hK => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < K) : (0 : ℝ) < (K : ℝ))]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hN_lt : |c| / ε < (K : ℝ) := by
    have h1 : (N : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : N < K)
    linarith
  rw [div_lt_iff₀ hKpos]
  have := (div_lt_iff₀ hε).mp hN_lt
  linarith

private theorem tendsto_log_nat_add_one_div_zero_26b :
    Tendsto (fun K : ℕ => Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 / ε)
  set M : ℕ := M0 + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2M_lt : (2 : ℝ) / (M : ℝ) < ε / 2 := by
    have hM_gt : 4 / ε < (M : ℝ) := by
      have : (M0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : M0 < M)
      linarith
    have h1 : 4 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    rw [div_lt_iff₀ hM_pos]
    linarith
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp (tendsto_const_div_nat_zero_26b (Real.log (M : ℝ))))
    (ε / 2) (by linarith)
  refine ⟨max (K0 + 1) 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK0' : K0 ≤ K := by
    have := le_trans (le_max_left _ _) hK; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hKpos.le)]
  have hlog_ub : Real.log ((K + 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) + ((K + 1 : ℕ) : ℝ) / (M : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hKp1_pos hM_pos)
    rw [Real.log_div hKp1_pos.ne' hM_pos.ne'] at hsub
    linarith
  have hdiv_ub : Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ) ≤
      Real.log (M : ℝ) / (K : ℝ) + ((K + 1 : ℕ) : ℝ) / ((M : ℝ) * (K : ℝ)) := by
    calc Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)
        ≤ (Real.log (M : ℝ) + ((K + 1 : ℕ) : ℝ) / (M : ℝ)) / (K : ℝ) :=
          div_le_div_of_nonneg_right hlog_ub hKpos.le
      _ = Real.log (M : ℝ) / (K : ℝ) + ((K + 1 : ℕ) : ℝ) / ((M : ℝ) * (K : ℝ)) := by
          field_simp [hKpos.ne', hM_pos.ne']
  have h1 : Real.log (M : ℝ) / (K : ℝ) < ε / 2 := by
    have hd := hK0 K hK0'
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have h2 : ((K + 1 : ℕ) : ℝ) / ((M : ℝ) * (K : ℝ)) ≤ 2 / (M : ℝ) := by
    have hKp1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    rw [div_le_div_iff₀ (mul_pos hM_pos hKpos) hM_pos]
    nlinarith
  linarith

end SharedHelpers

/-! ## Section 1: Pillar 1 — Exact Slow (`c_∞ = ∞`) vs. Exponential (`c_∞ < ∞`) Divergence Dichotomy -/

section Pillar1SlowVsExponentialDichotomy

/-- **Pillar 1.1 Flagship (`divergent_euler_product_subexponential`):**
For EVERY odd divergent orbit (`IsDivergentOrbit x₀`, ZERO `c_∞ < ∞` assumption!):
1. **Exact logarithmic identity (`K ≥ 1`):**
   `S_K / K + log(x_K) / (K · log 2) = log₂ 3 + log(syrScaled x₀ K) / (K · log 2)`;
2. **Sub-exponential Euler product bound:** For EVERY `ε > 0`, eventually `syrScaled x₀ K ≤ (1 + ε)^K`;
3. **Zero exponential growth rate of `syrScaled`:**
   `Tendsto (fun K => Real.log (syrScaled x₀ K) / K) atTop (nhds 0)` — even when `c_∞ = ∞`! -/
theorem divergent_euler_product_subexponential {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (∀ K : ℕ, 1 ≤ K →
      (syrValSum x₀ K : ℝ) / (K : ℝ) +
        Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) =
      Real.log 3 / Real.log 2 +
        Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrScaled x₀ K ≤ (1 + ε) ^ K) ∧
    Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / (K : ℝ)) atTop (nhds 0) := by
  have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
  -- Part 1: Exact logarithmic identity
  have hlog_id : ∀ K : ℕ, 1 ≤ K →
      (syrValSum x₀ K : ℝ) / (K : ℝ) +
        Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) =
      Real.log 3 / Real.log 2 +
        Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) := by
    intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hid := syrScaled_log_identity hx₀ K
    rw [hid]
    field_simp [hKpos.ne', hlog2_pos.ne']
    ring
  -- Part 2: Sub-exponential bound `syrScaled x₀ K ≤ (1 + ε) ^ K`
  have hsubexp : ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrScaled x₀ K ≤ (1 + ε) ^ K := by
    intro ε hε
    set δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / (3 * δ))
    obtain ⟨K₀, hK₀⟩ := hescape B
    have htail_le : ∀ K : ℕ, K₀ ≤ K →
        syrScaled x₀ K ≤ syrScaled x₀ K₀ * (1 + δ) ^ (K - K₀) := by
      intro K hK
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      clear hK
      rw [Nat.add_sub_cancel_left]
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : syrScaled x₀ (K₀ + (m + 1)) =
            syrScaled x₀ (K₀ + m) * (1 + 1 / (3 * (syrOdd x₀ (K₀ + m) : ℝ))) := by
          have h1 := (syr_scaled_product_eq_sum hx₀ (K₀ + m)).2.1
          have h2 := (syr_scaled_product_eq_sum hx₀ (K₀ + (m + 1))).2.1
          rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega, Finset.prod_range_succ, ← mul_assoc] at h2
          rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega, h2, ← h1]
        have hx_gt : (B : ℝ) < (syrOdd x₀ (K₀ + m) : ℝ) := by
          exact_mod_cast hK₀ (K₀ + m) (by omega)
        have hinv_le : 1 / (3 * (syrOdd x₀ (K₀ + m) : ℝ)) ≤ δ := by
          have h1 : 1 / (3 * δ) < (syrOdd x₀ (K₀ + m) : ℝ) := lt_trans hB hx_gt
          have hxpos : (0 : ℝ) < (syrOdd x₀ (K₀ + m) : ℝ) := by
            exact_mod_cast syrOdd_pos_26b hx₀ (K₀ + m)
          have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ)).mp h1
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (syrOdd x₀ (K₀ + m) : ℝ))]
          linarith
        have hfac_le : 1 + 1 / (3 * (syrOdd x₀ (K₀ + m) : ℝ)) ≤ 1 + δ := by linarith
        rw [hstep, pow_succ]
        calc syrScaled x₀ (K₀ + m) * (1 + 1 / (3 * (syrOdd x₀ (K₀ + m) : ℝ)))
            ≤ (syrScaled x₀ K₀ * (1 + δ) ^ m) * (1 + δ) :=
              mul_le_mul ih hfac_le (by positivity) (by
                have := syrScaled_pos_26b hx₀ K₀; positivity)
          _ = syrScaled x₀ K₀ * ((1 + δ) ^ m * (1 + δ)) := by ring
    set ρ : ℝ := (1 + δ) / (1 + ε)
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hρ_lt1 : ρ < 1 := by
      dsimp only [ρ]
      rw [div_lt_one (by linarith)]
      dsimp only [δ]; linarith
    have htend0 : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1
    have hc_pos : 0 < syrScaled x₀ K₀ := syrScaled_pos_26b hx₀ K₀
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp htend0) (1 / syrScaled x₀ K₀) (by positivity)
    refine ⟨max K₀ K₂, fun K hK => ?_⟩
    have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK
    have hK_ge2 : K₂ ≤ K := le_trans (le_max_right _ _) hK
    have hρK : ρ ^ K < 1 / syrScaled x₀ K₀ := by
      have hd := hK₂ K hK_ge2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ_nn K)] at hd
      exact hd
    have hmul_lt : syrScaled x₀ K₀ * ρ ^ K < 1 := by
      have := (lt_div_iff₀ hc_pos).mp (by simpa [one_div] using hρK : ρ ^ K < 1 / syrScaled x₀ K₀)
      linarith
    have hpow_le : (1 + δ) ^ (K - K₀) ≤ (1 + δ) ^ K :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le K K₀)
    have h1e_pos : (0 : ℝ) < (1 + ε) ^ K := by positivity
    calc syrScaled x₀ K
        ≤ syrScaled x₀ K₀ * (1 + δ) ^ (K - K₀) := htail_le K hK_ge0
      _ ≤ syrScaled x₀ K₀ * (1 + δ) ^ K := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = (syrScaled x₀ K₀ * ρ ^ K) * (1 + ε) ^ K := by
          dsimp only [ρ]; rw [div_pow]; field_simp [h1e_pos.ne']
      _ ≤ 1 * (1 + ε) ^ K := mul_le_mul_of_nonneg_right hmul_lt.le h1e_pos.le
      _ = (1 + ε) ^ K := one_mul _
  -- Part 3: `log (syrScaled x₀ K) / K → 0`
  have htend : Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / (K : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    set ε : ℝ := Real.exp (η / 2) - 1
    have hε : 0 < ε := by
      dsimp only [ε]
      have : (1 : ℝ) < Real.exp (η / 2) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    obtain ⟨K₁, hK₁⟩ := hsubexp ε hε
    refine ⟨max K₁ 1, fun K hK => ?_⟩
    have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) hK
    have hKpos_nat : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hge1 : (1 : ℝ) ≤ syrScaled x₀ K := by
      have hx0_ge : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ x₀)
      exact le_trans hx0_ge (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
    have hlog_nn : 0 ≤ Real.log (syrScaled x₀ K) := Real.log_nonneg hge1
    have hle_exp : syrScaled x₀ K ≤ Real.exp ((K : ℝ) * (η / 2)) := by
      have h1 := hK₁ K hK1
      have h1e : 1 + ε = Real.exp (η / 2) := by dsimp only [ε]; ring
      rw [h1e, ← Real.exp_nat_mul] at h1
      exact h1
    have hlog_le : Real.log (syrScaled x₀ K) ≤ (K : ℝ) * (η / 2) := by
      calc Real.log (syrScaled x₀ K)
          ≤ Real.log (Real.exp ((K : ℝ) * (η / 2))) :=
            Real.log_le_log (syrScaled_pos_26b hx₀ K) hle_exp
        _ = (K : ℝ) * (η / 2) := Real.log_exp _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hKpos.le)]
    have hdiv_le : Real.log (syrScaled x₀ K) / (K : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hKpos]; linarith
    linarith
  exact ⟨hlog_id, hsubexp, htend⟩

/-- **Pillar 1.2 Flagship (`divergent_slow_vs_exponential_dichotomy`):**
Exact, exhaustive slow-vs-exponential divergence dichotomy on frozen `Collatz.iter` (closing Wave 25R
Audit #2A!): for EVERY odd `x₀` with `IsDivergentOrbit x₀`:
1. **`c_∞ = ∞` Critical-Slope Squeezing:** If `¬ Summable (syrTerm x₀)`, then:
   - `∀ δ > 0, ∀ K₀, ∃ K ≥ K₀, (syrOdd x₀ K : ℝ) < (1 + δ)^K` (`lim inf (log x_K) / K = 0`),
   - `∀ ε > 0`, eventually `S_K / K < log₂ 3 + ε` AND frequently `log₂ 3 - ε < S_K / K`
     (exact `lim sup S_K / K = log₂ 3`!),
   - `∀ p q, 0 < q → 2^p < 3^q → ∀ K₀, ∃ K ≥ K₀, p * K < q * S_K` (cannot stay below `log₂ 3`);
2. **Exact Sub-Exponential Critical-Line Equivalence:**
   `Tendsto (fun K => Real.log (syrOdd x₀ K : ℝ) / K) atTop (nhds 0) ↔
    Tendsto (fun K => (syrValSum x₀ K : ℝ) / K) atTop (nhds (Real.log 3 / Real.log 2))`;
3. **Exponential Divergence Automatically Activates Finite `c_∞` & Full Wave 24C Mahler Shadow Theory:**
   Whenever `∃ c δ > 0, ∃ K₀, ∀ K ≥ K₀, c * (1 + δ)^K ≤ x_K`, then `Summable (fun j => 1 / x_j)`,
   `Summable (syrTerm x₀)`, `syrScaled x₀ → syrCInfty x₀ > x₀`, `1 < mahlerTail x₀ K`,
   `2^{a_K} * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1`, and `¬ Tendsto (mahlerTail x₀) atTop (nhds 1)`;
4. **Exhaustive Sharp Dichotomy:** Every divergent odd orbit falls into EITHER Case 1 (sub-exponential
   `lim inf (log x_K)/K = 0` with `lim sup S_K / K = log₂ 3`) OR Case 2 (exponential `(1 + δ)^K ≤ x_K`
   eventually, automatically giving finite `c_∞` and full Wave 24C Mahler shadow theory). -/
theorem divergent_slow_vs_exponential_dichotomy {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (¬ Summable (syrTerm x₀) →
      (∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
      (∀ ε : ℝ, 0 < ε →
        (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → (syrValSum x₀ K : ℝ) / (K : ℝ) < Real.log 3 / Real.log 2 + ε) ∧
        (∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ Real.log 3 / Real.log 2 - ε < (syrValSum x₀ K : ℝ) / (K : ℝ))) ∧
      (∀ p q : ℕ, 0 < q → 2 ^ p < 3 ^ q → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ p * K < q * syrValSum x₀ K)) ∧
    (Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / (K : ℝ)) atTop (nhds 0) ↔
      Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2))) ∧
    ((∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → c * (1 + δ) ^ K ≤ (syrOdd x₀ K : ℝ)) →
      Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) ∧
      Summable (syrTerm x₀) ∧
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀ ∧
      (∀ K : ℕ, 1 < mahlerTail x₀ K ∧
        (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1) ∧
      ¬ Tendsto (mahlerTail x₀) atTop (nhds 1)) ∧
    (((∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
      (∀ ε : ℝ, 0 < ε →
        (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → (syrValSum x₀ K : ℝ) / (K : ℝ) < Real.log 3 / Real.log 2 + ε) ∧
        (∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ Real.log 3 / Real.log 2 - ε < (syrValSum x₀ K : ℝ) / (K : ℝ)))) ∨
     ((∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (1 + δ) ^ K ≤ (syrOdd x₀ K : ℝ)) ∧
      Summable (syrTerm x₀) ∧
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (∀ K : ℕ, 1 < mahlerTail x₀ K ∧
        (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1))) := by
  have hsub := divergent_euler_product_subexponential hx₀ hdiv
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
  have htend_scaled : Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ => (Real.log (syrScaled x₀ K) / (K : ℝ)) / Real.log 2)
        atTop (nhds (0 / Real.log 2)) := hsub.2.2.div_const (Real.log 2)
    rw [zero_div] at h1
    refine h1.congr fun K => by rw [div_div]
  -- Helper: universal upper bound `S_K / K < log₂ 3 + ε` eventually
  have hlimsup_ub : ∀ ε : ℝ, 0 < ε →
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → (syrValSum x₀ K : ℝ) / (K : ℝ) < Real.log 3 / Real.log 2 + ε := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htend_scaled) ε hε
    refine ⟨max K₁ 1, fun K hK => ?_⟩
    have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) hK
    have hKpos_nat : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hid := hsub.1 K hKpos_nat
    have hxk_nn : 0 ≤ Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) := by
      have hge1 : (1 : ℝ) ≤ (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_ge_one_26b hx₀ K
      exact div_nonneg (Real.log_nonneg hge1) (mul_pos hKpos hlog2_pos).le
    have hd := hK₁ K hK1
    rw [Real.dist_eq, sub_zero] at hd
    have hlt : Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) < ε :=
      lt_of_le_of_lt (le_abs_self _) hd
    linarith
  -- Helper: sub-exponential `lim inf` implies frequent return `S_K / K > log₂ 3 - ε`
  have hfreq_lb_of_subexp :
      (∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) →
      ∀ ε : ℝ, 0 < ε → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
        Real.log 3 / Real.log 2 - ε < (syrValSum x₀ K : ℝ) / (K : ℝ) := by
    intro hinf ε hε K₀
    set δ : ℝ := Real.exp (ε * Real.log 2 / 2) - 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      have : (1 : ℝ) < Real.exp (ε * Real.log 2 / 2) :=
        Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    obtain ⟨K, hK_ge, hK_lt⟩ := hinf δ hδ (max K₀ 1)
    have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
    have hKpos_nat : 1 ≤ K := le_trans (le_max_right _ _) hK_ge
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hxk_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_26b hx₀ K
    have hlog_xk_lt : Real.log (syrOdd x₀ K : ℝ) < (K : ℝ) * (ε * Real.log 2 / 2) := by
      have h1 : (1 + δ) ^ K = Real.exp ((K : ℝ) * (ε * Real.log 2 / 2)) := by
        have : 1 + δ = Real.exp (ε * Real.log 2 / 2) := by dsimp only [δ]; ring
        rw [this, ← Real.exp_nat_mul]
      rw [h1] at hK_lt
      calc Real.log (syrOdd x₀ K : ℝ)
          < Real.log (Real.exp ((K : ℝ) * (ε * Real.log 2 / 2))) :=
            Real.log_lt_log hxk_pos hK_lt
        _ = (K : ℝ) * (ε * Real.log 2 / 2) := Real.log_exp _
    have hterm_lt : Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) < ε / 2 := by
      rw [div_lt_iff₀ (mul_pos hKpos hlog2_pos)]
      linarith
    have hscaled_nn : 0 ≤ Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) := by
      have hge1 : (1 : ℝ) ≤ syrScaled x₀ K := by
        have hx0_ge : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ x₀)
        exact le_trans hx0_ge (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
      exact div_nonneg (Real.log_nonneg hge1) (mul_pos hKpos hlog2_pos).le
    have hid := hsub.1 K hKpos_nat
    exact ⟨K, hK_ge0, by linarith⟩
  -- Part 3: Exponential growth implies Summable & full Wave 24C Mahler shadow theory
  have hexp_imp :
      (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → c * (1 + δ) ^ K ≤ (syrOdd x₀ K : ℝ)) →
      Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) ∧
      Summable (syrTerm x₀) ∧
      Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
      (x₀ : ℝ) < syrCInfty x₀ ∧
      (∀ K : ℕ, 1 < mahlerTail x₀ K ∧
        (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1) ∧
      ¬ Tendsto (mahlerTail x₀) atTop (nhds 1) := by
    rintro ⟨c, δ, hc, hδ, K₀, hgrow⟩
    set r : ℝ := 1 / (1 + δ)
    have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by linarith)]; linarith
    have htail_inv : Summable (fun k : ℕ => (1 : ℝ) / (syrOdd x₀ (k + K₀) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
        ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (r ^ K₀ / c))
      intro k
      have hgk := hgrow (k + K₀) (by omega)
      have hden_pos : 0 < c * (1 + δ) ^ (k + K₀) := by positivity
      calc (1 : ℝ) / (syrOdd x₀ (k + K₀) : ℝ)
          ≤ 1 / (c * (1 + δ) ^ (k + K₀)) := one_div_le_one_div_of_le hden_pos hgk
        _ = (r ^ K₀ / c) * r ^ k := by
            dsimp only [r]
            rw [div_pow, div_pow, one_pow, one_pow, pow_add]
            have h1d : (1 + δ) ^ k ≠ 0 := by positivity
            have h1K : (1 + δ) ^ K₀ ≠ 0 := by positivity
            field_simp [hc.ne', h1d, h1K]
    have hinv : Summable (fun j : ℕ => (1 : ℝ) / (syrOdd x₀ j : ℝ)) :=
      (summable_nat_add_iff K₀).mp htail_inv
    have heq := divergent_c_infty_exists_iff hx₀
    have hsum : Summable (syrTerm x₀) := heq.2.2.1.mpr hinv
    have hlim := heq.2.2.2 hsum
    have hmahler : ∀ K : ℕ, 1 < mahlerTail x₀ K ∧
        (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1 := by
      intro K
      exact ⟨(divergent_mahler_tail_gt_one hx₀ hsum K).1,
        (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.1⟩
    have hnot1 : ¬ Tendsto (mahlerTail x₀) atTop (nhds 1) :=
      (divergent_no_monotone_a1_dominance hx₀ hsum).2.2
    exact ⟨hinv, hsum, hlim.1, hlim.2.1, hmahler, hnot1⟩
  -- Part 1: `¬ Summable (syrTerm x₀)` forces sub-exponential `lim inf` and `lim sup S_K / K = log₂ 3`
  have hpart1 : ¬ Summable (syrTerm x₀) →
      (∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
      (∀ ε : ℝ, 0 < ε →
        (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → (syrValSum x₀ K : ℝ) / (K : ℝ) < Real.log 3 / Real.log 2 + ε) ∧
        (∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ Real.log 3 / Real.log 2 - ε < (syrValSum x₀ K : ℝ) / (K : ℝ))) ∧
      (∀ p q : ℕ, 0 < q → 2 ^ p < 3 ^ q → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ p * K < q * syrValSum x₀ K) := by
    intro hnsum
    have hinf : ∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K := by
      intro δ hδ K₀
      by_contra hnot
      push Not at hnot
      exact hnsum (hexp_imp ⟨1, δ, by norm_num, hδ, K₀, fun K hK => by simpa using hnot K hK⟩).2.1
    have hfreq := hfreq_lb_of_subexp hinf
    have hrat : ∀ p q : ℕ, 0 < q → 2 ^ p < 3 ^ q → ∀ K₀ : ℕ,
        ∃ K : ℕ, K₀ ≤ K ∧ p * K < q * syrValSum x₀ K := by
      intro p q hq h23 K₀
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hpq_lt : (p : ℝ) / (q : ℝ) < Real.log 3 / Real.log 2 := by
        have hltR : (2 : ℝ) ^ p < (3 : ℝ) ^ q := by exact_mod_cast h23
        have hloglt := Real.log_lt_log (by positivity) hltR
        rw [Real.log_pow, Real.log_pow] at hloglt
        rw [div_lt_div_iff₀ hqR hlog2_pos]
        linarith
      obtain ⟨K, hK_ge, hK_gt⟩ := hfreq (Real.log 3 / Real.log 2 - (p : ℝ) / (q : ℝ)) (by linarith) (max K₀ 1)
      have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
      have hKpos : (0 : ℝ) < (K : ℝ) := by
        have : 1 ≤ K := le_trans (le_max_right _ _) hK_ge
        exact_mod_cast (by omega : 0 < K)
      have hgt' : (p : ℝ) / (q : ℝ) < (syrValSum x₀ K : ℝ) / (K : ℝ) := by linarith
      rw [div_lt_div_iff₀ hqR hKpos] at hgt'
      have hnat : p * K < q * syrValSum x₀ K := by exact_mod_cast (by linarith : (p : ℝ) * (K : ℝ) < (q : ℝ) * (syrValSum x₀ K : ℝ))
      exact ⟨K, hK_ge0, hnat⟩
    exact ⟨hinf, fun ε hε => ⟨hlimsup_ub ε hε, hfreq ε hε⟩, hrat⟩
  -- Part 2: Exact equivalence `log(x_K) / K → 0 ↔ S_K / K → log₂ 3`
  have hpart2 : Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / (K : ℝ)) atTop (nhds 0) ↔
      Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) := by
    constructor
    · intro hx0_lim
      have hx_div : Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2))
          atTop (nhds 0) := by
        have h1 := hx0_lim.div_const (Real.log 2)
        rw [zero_div] at h1
        exact h1.congr fun K => by rw [div_div]
      have hcomb : Tendsto (fun K : ℕ => Real.log 3 / Real.log 2 +
          Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) -
          Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2))
          atTop (nhds (Real.log 3 / Real.log 2 + 0 - 0)) :=
        (tendsto_const_nhds.add htend_scaled).sub hx_div
      simp only [add_zero, sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      linarith [hsub.1 K hK]
    · intro hS_lim
      have hcomb : Tendsto (fun K : ℕ =>
          Real.log 2 * (Real.log 3 / Real.log 2 +
            Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) -
            (syrValSum x₀ K : ℝ) / (K : ℝ)))
          atTop (nhds (Real.log 2 * (Real.log 3 / Real.log 2 + 0 - Real.log 3 / Real.log 2))) :=
        ((tendsto_const_nhds.add htend_scaled).sub hS_lim).const_mul (Real.log 2)
      simp only [add_zero, sub_self, mul_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hid := hsub.1 K hK
      have h1 : Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) =
          Real.log 3 / Real.log 2 + Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) -
          (syrValSum x₀ K : ℝ) / (K : ℝ) := by linarith
      rw [← h1]
      field_simp [hKpos.ne', hlog2_pos.ne']
  -- Part 4: Exhaustive sharp dichotomy
  have hpart4 :
      ((∀ δ : ℝ, 0 < δ → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ (syrOdd x₀ K : ℝ) < (1 + δ) ^ K) ∧
        (∀ ε : ℝ, 0 < ε →
          (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → (syrValSum x₀ K : ℝ) / (K : ℝ) < Real.log 3 / Real.log 2 + ε) ∧
          (∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ Real.log 3 / Real.log 2 - ε < (syrValSum x₀ K : ℝ) / (K : ℝ)))) ∨
      ((∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (1 + δ) ^ K ≤ (syrOdd x₀ K : ℝ)) ∧
        Summable (syrTerm x₀) ∧
        Tendsto (syrScaled x₀) atTop (nhds (syrCInfty x₀)) ∧
        (∀ K : ℕ, 1 < mahlerTail x₀ K ∧
          (2 : ℝ) ^ (syrVal (syrOdd x₀ K)) * mahlerTail x₀ (K + 1) = 3 * mahlerTail x₀ K - 1)) := by
    by_cases hexp : ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (1 + δ) ^ K ≤ (syrOdd x₀ K : ℝ)
    · right
      rcases hexp with ⟨δ, hδ, K₀, hgrow⟩
      have hi := hexp_imp ⟨1, δ, by norm_num, hδ, K₀, fun K hK => by simpa using hgrow K hK⟩
      exact ⟨⟨δ, hδ, K₀, hgrow⟩, hi.2.1, hi.2.2.1, hi.2.2.2.2.1⟩
    · left
      push Not at hexp
      exact ⟨hexp, fun ε hε => ⟨hlimsup_ub ε hε, hfreq_lb_of_subexp hexp ε hε⟩⟩
  exact ⟨hpart1, hpart2, hexp_imp, hpart4⟩

/-- **Pillar 1.3 Flagship (`divergent_poly_bounded_forces_critical_slope`):**
If a divergent odd orbit on frozen `Collatz.iter` satisfies a polynomial growth ceiling
`syrOdd x₀ K ≤ C * (K + 1)^d` for all `K` (e.g., Wave 25R's `2K + 1` model!), then:
1. `Tendsto (fun K => Real.log (syrOdd x₀ K : ℝ) / K) atTop (nhds 0)`,
2. `Tendsto (fun K => (syrValSum x₀ K : ℝ) / K) atTop (nhds (Real.log 3 / Real.log 2))`,
3. For EVERY rational bracket `p₁ / q₁ < log₂ 3 < p₂ / q₂` (`2^{p₁} < 3^{q₁}`, `3^{q₂} < 2^{p₂}`),
   eventually `p₁ * K < q₁ * syrValSum x₀ K ∧ q₂ * syrValSum x₀ K < p₂ * K`! -/
theorem divergent_poly_bounded_forces_critical_slope {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀)
    (hpoly : ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C * ((K + 1 : ℕ) : ℝ) ^ d) :
    Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / (K : ℝ)) atTop (nhds 0) ∧
    Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) ∧
    (∀ p₁ q₁ p₂ q₂ : ℕ, 0 < q₁ → 0 < q₂ → 2 ^ p₁ < 3 ^ q₁ → 3 ^ q₂ < 2 ^ p₂ →
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        p₁ * K < q₁ * syrValSum x₀ K ∧ q₂ * syrValSum x₀ K < p₂ * K) := by
  rcases hpoly with ⟨C, hC, d, hbound⟩
  have hlog_lim : Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / (K : ℝ)) atTop (nhds 0) := by
    have hub_lim : Tendsto (fun K : ℕ =>
        Real.log C / (K : ℝ) + (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)))
        atTop (nhds (0 + (d : ℝ) * 0)) :=
      (tendsto_const_div_nat_zero_26b (Real.log C)).add
        (tendsto_log_nat_add_one_div_zero_26b.const_mul (d : ℝ))
    simp only [mul_zero, add_zero] at hub_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hge1 : (1 : ℝ) ≤ (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_ge_one_26b hx₀ K
      exact div_nonneg (Real.log_nonneg hge1) hKpos.le
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hxk_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_26b hx₀ K
      have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ d := by positivity
      have hle := Real.log_le_log hxk_pos (hbound K)
      rw [Real.log_mul hC.ne' hKp1_pos.ne', Real.log_pow] at hle
      calc Real.log (syrOdd x₀ K : ℝ) / (K : ℝ)
          ≤ (Real.log C + (d : ℝ) * Real.log ((K + 1 : ℕ) : ℝ)) / (K : ℝ) :=
            div_le_div_of_nonneg_right hle hKpos.le
        _ = Real.log C / (K : ℝ) + (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)) := by
            field_simp [hKpos.ne']
  have hS_lim : Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop
      (nhds (Real.log 3 / Real.log 2)) :=
    (divergent_slow_vs_exponential_dichotomy hx₀ hdiv).2.1.mp hlog_lim
  have hbracket : ∀ p₁ q₁ p₂ q₂ : ℕ, 0 < q₁ → 0 < q₂ → 2 ^ p₁ < 3 ^ q₁ → 3 ^ q₂ < 2 ^ p₂ →
      ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        p₁ * K < q₁ * syrValSum x₀ K ∧ q₂ * syrValSum x₀ K < p₂ * K := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ h23₁ h32₂
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
    have hq₁R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
    have hq₂R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
    have hlo : (p₁ : ℝ) / (q₁ : ℝ) < Real.log 3 / Real.log 2 := by
      have hltR : (2 : ℝ) ^ p₁ < (3 : ℝ) ^ q₁ := by exact_mod_cast h23₁
      have hloglt := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow, Real.log_pow] at hloglt
      rw [div_lt_div_iff₀ hq₁R hlog2_pos]; linarith
    have hhi : Real.log 3 / Real.log 2 < (p₂ : ℝ) / (q₂ : ℝ) := by
      have hltR : (3 : ℝ) ^ q₂ < (2 : ℝ) ^ p₂ := by exact_mod_cast h32₂
      have hloglt := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow, Real.log_pow] at hloglt
      rw [div_lt_div_iff₀ hlog2_pos hq₂R]; linarith
    set ε : ℝ := min (Real.log 3 / Real.log 2 - (p₁ : ℝ) / (q₁ : ℝ))
        ((p₂ : ℝ) / (q₂ : ℝ) - Real.log 3 / Real.log 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hS_lim) ε hε
    refine ⟨max K₀ 1, fun K hK => ?_⟩
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : 1 ≤ K := le_trans (le_max_right _ _) hK
      exact_mod_cast (by omega : 0 < K)
    have hd := hK₀ K (le_trans (le_max_left _ _) hK)
    rw [Real.dist_eq, abs_lt] at hd
    have hε1 : ε ≤ Real.log 3 / Real.log 2 - (p₁ : ℝ) / (q₁ : ℝ) := min_le_left _ _
    have hε2 : ε ≤ (p₂ : ℝ) / (q₂ : ℝ) - Real.log 3 / Real.log 2 := min_le_right _ _
    have hgt : (p₁ : ℝ) / (q₁ : ℝ) < (syrValSum x₀ K : ℝ) / (K : ℝ) := by linarith
    have hlt : (syrValSum x₀ K : ℝ) / (K : ℝ) < (p₂ : ℝ) / (q₂ : ℝ) := by linarith
    rw [div_lt_div_iff₀ hq₁R hKpos] at hgt
    rw [div_lt_div_iff₀ hKpos hq₂R] at hlt
    exact ⟨by exact_mod_cast (by linarith : (p₁ : ℝ) * (K : ℝ) < (q₁ : ℝ) * (syrValSum x₀ K : ℝ)),
      by exact_mod_cast (by linarith : (q₂ : ℝ) * (syrValSum x₀ K : ℝ) < (p₂ : ℝ) * (K : ℝ))⟩
  exact ⟨hlog_lim, hS_lim, hbracket⟩

end Pillar1SlowVsExponentialDichotomy

/-! ## Section 2: Pillar 2 — Global-Integrality Expanding-Block Locks & Test-15 Linear-Gap Aperiodic Shadow Refutation -/

section Pillar2GlobalIntegralityAndTest15

/-- Exact affine carry of a finite valuation pattern `p : List ℕ`:
`2 ^ p.sum * syrOdd x p.length = 3 ^ p.length * x + patCarry p` whenever `syrValVec x p.length = p`. -/
def patCarry : List ℕ → ℕ
  | [] => 0
  | a :: rest => 3 ^ rest.length + 2 ^ a * patCarry rest

/-- Predicate: starting at odd step `K` of `x₀`, the valuation block `p` repeats `L` consecutive times. -/
def HasBlockRun (x₀ K : ℕ) (p : List ℕ) (L : ℕ) : Prop :=
  ∀ j : ℕ, j < L → syrValVec (syrOdd x₀ (K + j * p.length)) p.length = p

/-- Exact power-of-4 predicate (`k ∈ {1, 4, 16, 64, ...}`). -/
def isPowFour (k : ℕ) : Bool :=
  k ≠ 0 && 4 ^ Nat.log 4 k == k

/-- Concrete linear-gap aperiodic shadow valuation sequence for Test 15:
`2` on even non-powers-of-`4`, and `1` on odd indices and powers of `4`. -/
def linGapSeq (k : ℕ) : ℕ :=
  if k % 2 = 0 ∧ ¬ isPowFour k then 2 else 1

/-- Partial sum of `linGapSeq`. -/
def linGapSum (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, linGapSeq j

/-- Formal Mahler-`3/2` shadow tail of `linGapSeq`. -/
noncomputable def linGapTail (K : ℕ) : ℝ :=
  ∑' r : ℕ, (2 : ℝ) ^ (linGapSum (K + r) - linGapSum K) / (3 : ℝ) ^ (r + 1)

private theorem patCarry_spec (p : List ℕ) :
    ∀ x : ℕ, syrValVec x p.length = p →
      2 ^ p.sum * syrOdd x p.length = 3 ^ p.length * x + patCarry p := by
  induction p with
  | nil =>
    intro x _
    simp [patCarry, syrOdd, syrIter, syrCIter]
  | cons a rest ih =>
    intro x hvec
    simp only [List.length_cons, syrValVec, syrCValVec, List.cons.injEq] at hvec
    rcases hvec with ⟨ha, hrest⟩
    have hih := ih (syr x) hrest
    have hstep : 2 ^ a * syr x = 3 * x + 1 := by
      rw [← ha]; exact (syr_spec_26b x).1
    have hiter : syrOdd x (rest.length + 1) = syrOdd (syr x) rest.length := rfl
    rw [List.sum_cons, List.length_cons, pow_add, hiter, mul_assoc, hih, mul_add,
        ← mul_assoc, mul_comm (2 ^ a) (3 ^ rest.length), mul_assoc, hstep, patCarry, pow_succ]
    ring

private theorem patCarry_pos_and_odd {p : List ℕ} (hne : p ≠ []) (hpos : ∀ a ∈ p, 1 ≤ a) :
    0 < patCarry p ∧ patCarry p % 2 = 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : 1 ≤ a := hpos a (by simp)
    unfold patCarry
    have h3pos : 0 < 3 ^ rest.length := Nat.pow_pos (by decide)
    have h3odd : 3 ^ rest.length % 2 = 1 := three_pow_odd_26b rest.length
    have h2ev : (2 ^ a * patCarry rest) % 2 = 0 := by
      rw [show a = (a - 1) + 1 by omega, pow_succ, mul_assoc]
      have : 2 ^ (a - 1) * (2 * patCarry rest) = 2 * (2 ^ (a - 1) * patCarry rest) := by ring
      rw [this]; exact Nat.mul_mod_right 2 _
    exact ⟨by omega, by omega⟩

private theorem syrOdd_one_step_le {x : ℕ} (hx : x % 2 = 1) :
    2 * (syr x + 1) ≤ 3 * (x + 1) := by
  have hsp := (syr_spec_26b x).1
  have hv := syrVal_pos_26b hx
  have h2le : 2 ≤ 2 ^ syrVal x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by decide) hv
  have hmul : 2 * syr x ≤ 2 ^ syrVal x * syr x := Nat.mul_le_mul_right _ h2le
  omega

/-- **Pillar 2.1 Flagship (`syr_unconditional_growth_ceiling`):**
Exact unconditional orbit growth ceiling for EVERY odd `x₀` and EVERY `K : ℕ` (ZERO `c_∞ < ∞`
or divergence hypothesis):
`2 ^ K * (syrOdd x₀ K + 1) ≤ 3 ^ K * (x₀ + 1)` and `(syrOdd x₀ K : ℝ) + 1 ≤ (3 / 2)^K * (x₀ + 1)`. -/
theorem syr_unconditional_growth_ceiling {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    2 ^ K * (syrOdd x₀ K + 1) ≤ 3 ^ K * (x₀ + 1) ∧
    (syrOdd x₀ K : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ K * ((x₀ : ℝ) + 1) := by
  have hnat : 2 ^ K * (syrOdd x₀ K + 1) ≤ 3 ^ K * (x₀ + 1) := by
    induction K with
    | zero => simp [syrOdd, syrIter, syrCIter]
    | succ K ih =>
      rw [syrOdd_succ_26b, pow_succ, pow_succ]
      have hstep := syrOdd_one_step_le (syrOdd_odd_26b hx₀ K)
      calc 2 ^ K * 2 * (syr (syrOdd x₀ K) + 1)
          = 2 ^ K * (2 * (syr (syrOdd x₀ K) + 1)) := by ring
        _ ≤ 2 ^ K * (3 * (syrOdd x₀ K + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (2 ^ K * (syrOdd x₀ K + 1)) := by ring
        _ ≤ 3 * (3 ^ K * (x₀ + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ K * 3 * (x₀ + 1) := by ring
  have hR : (2 : ℝ) ^ K * ((syrOdd x₀ K : ℝ) + 1) ≤ (3 : ℝ) ^ K * ((x₀ : ℝ) + 1) := by
    exact_mod_cast hnat
  have hreal : (syrOdd x₀ K : ℝ) + 1 ≤ (3 / 2 : ℝ) ^ K * ((x₀ : ℝ) + 1) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h2pos]
    linarith
  exact ⟨hnat, hreal⟩

/-- **Pillar 2.2 Flagship (`divergent_expanding_block_run_lower_bound`):**
Exact global-integrality expanding-block `2`-adic lock for EVERY odd `x₀`, EVERY `K L : ℕ`, and
EVERY nonempty expanding block `p : List ℕ` (`2 ^ p.sum < 3 ^ p.length`):
letting `D := 3 ^ p.length - 2 ^ p.sum` and `C := patCarry p`, whenever `HasBlockRun x₀ K p L`:
1. `0 < D ∧ 0 < C`,
2. Exact affine lock: `2^(L * p.sum) * (D * x_{K + L * p.length} + C) = 3^(L * p.length) * (D * x_K + C)`,
3. Exact `2`-adic divisibility: `2^(L * p.sum + 1) ∣ (D * x_K + C)` and `2^(L * p.sum) ∣ (D * x_K + C)`,
4. Unconditional lower bound: `2^(L * p.sum + 1) ≤ D * x_K + C` and `2^(L * p.sum) ≤ D * x_K + C`,
5. Global-integrality ceiling: `2^(L * p.sum + K + 1) ≤ (D * (x₀ + 1) + C) * 3 ^ K`! -/
theorem divergent_expanding_block_run_lower_bound {x₀ K L : ℕ} (hx₀ : x₀ % 2 = 1)
    {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ a ∈ p, 1 ≤ a) (hp_exp : 2 ^ p.sum < 3 ^ p.length)
    (hrun : HasBlockRun x₀ K p L) :
    let D := 3 ^ p.length - 2 ^ p.sum
    let C := patCarry p
    (0 < D ∧ 0 < C) ∧
    2 ^ (L * p.sum) * (D * syrOdd x₀ (K + L * p.length) + C) =
      3 ^ (L * p.length) * (D * syrOdd x₀ K + C) ∧
    (2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C) ∧
      2 ^ (L * p.sum) ∣ (D * syrOdd x₀ K + C)) ∧
    (2 ^ (L * p.sum + 1) ≤ D * syrOdd x₀ K + C ∧
      2 ^ (L * p.sum) ≤ D * syrOdd x₀ K + C) ∧
    2 ^ (L * p.sum + K + 1) ≤ (D * (x₀ + 1) + C) * 3 ^ K := by
  dsimp only
  set D := 3 ^ p.length - 2 ^ p.sum
  set C := patCarry p
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hC_spec := patCarry_pos_and_odd hp_ne hp_pos
  have hC_pos : 0 < C := hC_spec.1
  have hC_odd : C % 2 = 1 := hC_spec.2
  have hsum_ge_len : p.length ≤ p.sum := by
    clear hrun hp_exp hD_pos hC_spec hC_pos hC_odd hp_ne D C
    induction p with
    | nil => simp
    | cons a rest ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha : 1 ≤ a := hp_pos a (by simp)
      have hr : rest.length ≤ rest.sum := ih (fun b hb => hp_pos b (by simp [hb]))
      omega
  have hp_len_pos : 1 ≤ p.length := List.length_pos_iff.mpr hp_ne
  have hsum_pos : 1 ≤ p.sum := le_trans hp_len_pos hsum_ge_len
  have hD_odd : D % 2 = 1 := by
    have h3o := three_pow_odd_26b p.length
    have h2e : 2 ^ p.sum % 2 = 0 := by
      rw [show p.sum = (p.sum - 1) + 1 by omega, pow_succ]; omega
    dsimp only [D]; omega
  -- Exact single-block affine invariance: `2^s * (D * y + C) = 3^k * (D * x + C)`
  have hone : ∀ x : ℕ, syrValVec x p.length = p →
      2 ^ p.sum * (D * syrOdd x p.length + C) = 3 ^ p.length * (D * x + C) := by
    intro x hvec
    have hsp := patCarry_spec p x hvec
    have hD_add : D + 2 ^ p.sum = 3 ^ p.length := Nat.sub_add_cancel hp_exp.le
    calc 2 ^ p.sum * (D * syrOdd x p.length + C)
        = D * (2 ^ p.sum * syrOdd x p.length) + 2 ^ p.sum * C := by ring
      _ = D * (3 ^ p.length * x + C) + 2 ^ p.sum * C := by rw [hsp]
      _ = 3 ^ p.length * D * x + (D + 2 ^ p.sum) * C := by ring
      _ = 3 ^ p.length * D * x + 3 ^ p.length * C := by rw [hD_add]
      _ = 3 ^ p.length * (D * x + C) := by ring
  -- Iterate `L` times
  have hlock : ∀ m : ℕ, m ≤ L →
      2 ^ (m * p.sum) * (D * syrOdd x₀ (K + m * p.length) + C) =
        3 ^ (m * p.length) * (D * syrOdd x₀ K + C) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hih := ih (by omega)
      have hstep := hone (syrOdd x₀ (K + m * p.length)) (hrun m (by omega))
      have hadd_idx : syrOdd x₀ (K + (m + 1) * p.length) =
          syrOdd (syrOdd x₀ (K + m * p.length)) p.length := by
        rw [show K + (m + 1) * p.length = (K + m * p.length) + p.length by ring]
        exact syrOdd_add_26b x₀ (K + m * p.length) p.length
      rw [hadd_idx, Nat.succ_mul, Nat.succ_mul, pow_add, pow_add]
      calc 2 ^ (m * p.sum) * 2 ^ p.sum * (D * syrOdd (syrOdd x₀ (K + m * p.length)) p.length + C)
          = 2 ^ (m * p.sum) * (2 ^ p.sum * (D * syrOdd (syrOdd x₀ (K + m * p.length)) p.length + C)) := by ring
        _ = 2 ^ (m * p.sum) * (3 ^ p.length * (D * syrOdd x₀ (K + m * p.length) + C)) := by rw [hstep]
        _ = 3 ^ p.length * (2 ^ (m * p.sum) * (D * syrOdd x₀ (K + m * p.length) + C)) := by ring
        _ = 3 ^ p.length * (3 ^ (m * p.length) * (D * syrOdd x₀ K + C)) := by rw [hih]
        _ = 3 ^ (m * p.length) * 3 ^ p.length * (D * syrOdd x₀ K + C) := by ring
  have hlockL := hlock L le_rfl
  -- Parity sharpness: `D * y + C` is EVEN because `D`, `y`, `C` are all odd!
  have hy_odd : syrOdd x₀ (K + L * p.length) % 2 = 1 := syrOdd_odd_26b hx₀ _
  have hDyC_even : 2 ∣ (D * syrOdd x₀ (K + L * p.length) + C) := by
    have hDy_odd : (D * syrOdd x₀ (K + L * p.length)) % 2 = 1 := by
      rw [Nat.mul_mod, hD_odd, hy_odd]
    omega
  obtain ⟨q, hq⟩ := hDyC_even
  have hdvd_mul : 2 ^ (L * p.sum + 1) ∣ 3 ^ (L * p.length) * (D * syrOdd x₀ K + C) := by
    refine ⟨q, ?_⟩
    rw [← hlockL, hq, pow_succ]
    ring
  have hcop : Nat.Coprime (2 ^ (L * p.sum + 1)) (3 ^ (L * p.length)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd1 : 2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C) :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  have hdvd0 : 2 ^ (L * p.sum) ∣ (D * syrOdd x₀ K + C) :=
    (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans hdvd1
  have hle1 : 2 ^ (L * p.sum + 1) ≤ D * syrOdd x₀ K + C :=
    Nat.le_of_dvd (by omega) hdvd1
  have hle0 : 2 ^ (L * p.sum) ≤ D * syrOdd x₀ K + C :=
    Nat.le_of_dvd (by omega) hdvd0
  -- Combine with unconditional ceiling `2 ^ K * (x_K + 1) ≤ 3 ^ K * (x₀ + 1)`
  have hceil := (syr_unconditional_growth_ceiling hx₀ K).1
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
  have hcomb : 2 ^ (L * p.sum + K + 1) ≤ (D * (x₀ + 1) + C) * 3 ^ K := by
    calc 2 ^ (L * p.sum + K + 1)
        = 2 ^ K * 2 ^ (L * p.sum + 1) := by
          rw [show L * p.sum + K + 1 = K + (L * p.sum + 1) by omega, pow_add]
      _ ≤ 2 ^ K * (D * syrOdd x₀ K + C) := Nat.mul_le_mul_left _ hle1
      _ = D * (2 ^ K * syrOdd x₀ K) + C * 2 ^ K := by ring
      _ ≤ D * (3 ^ K * (x₀ + 1)) + C * 3 ^ K := by
          have h1 : 2 ^ K * syrOdd x₀ K ≤ 3 ^ K * (x₀ + 1) := by
            have : 2 ^ K * syrOdd x₀ K ≤ 2 ^ K * (syrOdd x₀ K + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
            exact le_trans this hceil
          exact Nat.add_le_add (Nat.mul_le_mul_left D h1) (Nat.mul_le_mul_left C h2le3)
      _ = (D * (x₀ + 1) + C) * 3 ^ K := by ring
  exact ⟨⟨hD_pos, hC_pos⟩, hlockL, ⟨hdvd1, hdvd0⟩, ⟨hle1, hle0⟩, hcomb⟩

private theorem three_pow_200_lt_two_pow_317 : (3 : ℕ) ^ 200 < 2 ^ 317 := by
  have h1 : (3 : ℕ) ^ 200 = (3 ^ 25) ^ 8 := by rw [← pow_mul]
  have h2 : (2 : ℕ) ^ 317 = 2 ^ 5 * (2 ^ 39) ^ 8 := by rw [← pow_mul, ← pow_add]
  rw [h1, h2]
  norm_num

/-- **Pillar 2.3 Flagship (`divergent_periodic_run_linear_cap`):**
Universal linear-cap run bounds on ALL odd orbits of frozen `Collatz.iter` (ZERO `c_∞ < ∞` or even
divergence hypothesis!):
1. **`p = [1]` (Mersenne `a = 1` runs):**
   `2^(L + 1) ∣ (x_K + 1)`, `2^(L + K + 1) ≤ (x₀ + 1) * 3^K`, and eventually **`1000 * L ≤ 586 * K`**;
2. **`p = [1, 2]` (Wave 24C `aperSeq` block):**
   `2^(3 * L + 1) ∣ (x_K + 5)`, `2^(3 * L + K + 1) ≤ (x₀ + 6) * 3^K`, and eventually **`1000 * L ≤ 196 * K`**;
3. **General expanding block `p` (`2 ^ p.sum < 3 ^ p.length`):**
   `∀ ε > 0`, eventually `(L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - 1 + ε) * K`! -/
theorem divergent_periodic_run_linear_cap {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    ((∀ K L : ℕ, HasBlockRun x₀ K [1] L →
        2 ^ (L + 1) ∣ (syrOdd x₀ K + 1) ∧ 2 ^ (L + K + 1) ≤ (x₀ + 1) * 3 ^ K) ∧
      ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1] L → 1000 * L ≤ 586 * K) ∧
    ((∀ K L : ℕ, HasBlockRun x₀ K [1, 2] L →
        2 ^ (3 * L + 1) ∣ (syrOdd x₀ K + 5) ∧ 2 ^ (3 * L + K + 1) ≤ (x₀ + 6) * 3 ^ K) ∧
      ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1, 2] L → 1000 * L ≤ 196 * K) ∧
    (∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - 1 + ε) * (K : ℝ)) := by
  -- Part 1: `p = [1]`
  have hpart1_lock : ∀ K L : ℕ, HasBlockRun x₀ K [1] L →
      2 ^ (L + 1) ∣ (syrOdd x₀ K + 1) ∧ 2 ^ (L + K + 1) ≤ (x₀ + 1) * 3 ^ K := by
    intro K L hrun
    have hlb := divergent_expanding_block_run_lower_bound hx₀ (p := [1]) (by decide)
      (by simp) (by decide) hrun
    dsimp only at hlb
    have hD : 3 ^ ([1] : List ℕ).length - 2 ^ ([1] : List ℕ).sum = 1 := by decide
    have hC : patCarry [1] = 1 := by decide
    have hsum1 : ([1] : List ℕ).sum = 1 := by decide
    rw [hD, hC, hsum1] at hlb
    simp only [one_mul, mul_one] at hlb
    have hdvd : 2 ^ (L + 1) ∣ (syrOdd x₀ K + 1) := hlb.2.2.1.1
    have hle1 : 2 ^ (L + 1) ≤ syrOdd x₀ K + 1 := hlb.2.2.2.1.1
    have hceil := (syr_unconditional_growth_ceiling hx₀ K).1
    have htight : 2 ^ (L + K + 1) ≤ (x₀ + 1) * 3 ^ K := by
      calc 2 ^ (L + K + 1) = 2 ^ K * 2 ^ (L + 1) := by
            rw [show L + K + 1 = K + (L + 1) by omega, pow_add]
        _ ≤ 2 ^ K * (syrOdd x₀ K + 1) := Nat.mul_le_mul_left _ hle1
        _ ≤ 3 ^ K * (x₀ + 1) := hceil
        _ = (x₀ + 1) * 3 ^ K := by ring
    exact ⟨hdvd, htight⟩
  have hpart1_cap : ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1] L → 1000 * L ≤ 586 * K := by
    refine ⟨5 * (x₀ + 1) ^ 200 + 5, fun K L hK hrun => ?_⟩
    have htight := (hpart1_lock K L hrun).2
    have hpow : 2 ^ (200 * (L + K + 1)) < 2 ^ (K / 5 + 317 * K) := by
      have hlt_x0 : (x₀ + 1) ^ 200 < 2 ^ (K / 5) :=
        lt_trans (by omega : (x₀ + 1) ^ 200 < K / 5) Nat.lt_two_pow_self
      calc 2 ^ (200 * (L + K + 1))
          = (2 ^ (L + K + 1)) ^ 200 := by rw [mul_comm, pow_mul]
        _ ≤ ((x₀ + 1) * 3 ^ K) ^ 200 := Nat.pow_le_pow_left htight 200
        _ = (x₀ + 1) ^ 200 * (3 ^ 200) ^ K := by
            rw [mul_pow, ← pow_mul, mul_comm K 200, pow_mul]
        _ < 2 ^ (K / 5) * (2 ^ 317) ^ K :=
            Nat.mul_lt_mul_of_lt_of_le hlt_x0
              (Nat.pow_le_pow_left three_pow_200_lt_two_pow_317.le K) (by positivity)
        _ = 2 ^ (K / 5 + 317 * K) := by rw [← pow_mul, ← pow_add]
    have hlin := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  -- Part 2: `p = [1, 2]`
  have hpart2_lock : ∀ K L : ℕ, HasBlockRun x₀ K [1, 2] L →
      2 ^ (3 * L + 1) ∣ (syrOdd x₀ K + 5) ∧ 2 ^ (3 * L + K + 1) ≤ (x₀ + 6) * 3 ^ K := by
    intro K L hrun
    have hlb := divergent_expanding_block_run_lower_bound hx₀ (p := [1, 2]) (by decide)
      (by simp) (by decide) hrun
    dsimp only at hlb
    have hD : 3 ^ ([1, 2] : List ℕ).length - 2 ^ ([1, 2] : List ℕ).sum = 1 := by decide
    have hC : patCarry [1, 2] = 5 := by decide
    have hsum3 : ([1, 2] : List ℕ).sum = 3 := by decide
    rw [hD, hC, hsum3, one_mul, one_mul, mul_comm L 3] at hlb
    exact ⟨hlb.2.2.1.1, by simpa [show x₀ + 1 + 5 = x₀ + 6 by omega] using hlb.2.2.2.2⟩
  have hpart2_cap : ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1, 2] L → 1000 * L ≤ 196 * K := by
    refine ⟨5 * (x₀ + 6) ^ 200 + 5, fun K L hK hrun => ?_⟩
    have htight := (hpart2_lock K L hrun).2
    have hpow : 2 ^ (200 * (3 * L + K + 1)) < 2 ^ (K / 5 + 317 * K) := by
      have hlt_x0 : (x₀ + 6) ^ 200 < 2 ^ (K / 5) :=
        lt_trans (by omega : (x₀ + 6) ^ 200 < K / 5) Nat.lt_two_pow_self
      calc 2 ^ (200 * (3 * L + K + 1))
          = (2 ^ (3 * L + K + 1)) ^ 200 := by rw [mul_comm, pow_mul]
        _ ≤ ((x₀ + 6) * 3 ^ K) ^ 200 := Nat.pow_le_pow_left htight 200
        _ = (x₀ + 6) ^ 200 * (3 ^ 200) ^ K := by
            rw [mul_pow, ← pow_mul, mul_comm K 200, pow_mul]
        _ < 2 ^ (K / 5) * (2 ^ 317) ^ K :=
            Nat.mul_lt_mul_of_lt_of_le hlt_x0
              (Nat.pow_le_pow_left three_pow_200_lt_two_pow_317.le K) (by positivity)
        _ = 2 ^ (K / 5 + 317 * K) := by rw [← pow_mul, ← pow_add]
    have hlin := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  -- Part 3: General expanding block `p`
  have hpart3 : ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - 1 + ε) * (K : ℝ) := by
    intro p hp_ne hp_pos hp_exp ε hε
    set D := 3 ^ p.length - 2 ^ p.sum
    set C := patCarry p
    set A : ℕ := D * (x₀ + 1) + C
    have hA_pos : (0 : ℝ) < (A : ℝ) := by
      have := (patCarry_pos_and_odd hp_ne hp_pos).1
      exact_mod_cast (by omega : 0 < A)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Real.log (A : ℝ) / (ε * Real.log 2))
    refine ⟨max K₁ 1, fun K L hK hrun => ?_⟩
    have hcomb := (divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun).2.2.2.2
    have hcombR : (2 : ℝ) ^ (L * p.sum + K) ≤ (A : ℝ) * (3 : ℝ) ^ K := by
      have h1 : 2 ^ (L * p.sum + K) ≤ 2 ^ (L * p.sum + K + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      exact_mod_cast le_trans h1 hcomb
    have hlog := Real.log_le_log (by positivity) hcombR
    rw [Real.log_pow, Real.log_mul hA_pos.ne' (by positivity), Real.log_pow,
        Nat.cast_add, Nat.cast_mul] at hlog
    have hK_gt : Real.log (A : ℝ) / (ε * Real.log 2) < (K : ℝ) := by
      have : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
      linarith
    have hlogA_lt : Real.log (A : ℝ) < ε * Real.log 2 * (K : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hε hlog2_pos)).mp hK_gt
      linarith
    have hmul : ((L : ℝ) * (p.sum : ℝ)) * Real.log 2 ≤
        (Real.log 3 / Real.log 2 - 1 + ε) * (K : ℝ) * Real.log 2 := by
      have h3 : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 :=
        div_mul_cancel₀ _ hlog2_pos.ne'
      nlinarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  exact ⟨⟨hpart1_lock, hpart1_cap⟩, ⟨hpart2_lock, hpart2_cap⟩, hpart3⟩

/-- **Pillar 2.4 Flagship (`slow_divergent_expanding_run_sublinear`):**
1. **Actual-`S_K` Coupled Expanding-Block Lock (UNCONDITIONAL, even when `c_∞ = ∞`!):**
   For every expanding block `p` with `D = 3^{K(p)} - 2^{S(p)}` and `C = patCarry p`,
   `HasBlockRun x₀ K p L` forces
   `(2 : ℝ) ^ (L * p.sum + syrValSum x₀ K) ≤ D * 3^K * syrScaled x₀ K + C * 2^{syrValSum x₀ K}`;
2. **Slow / Critical-Slope Sublinear Collapse:**
   Along ANY divergent odd orbit with `S_K / K → log₂ 3` (equivalently `log(x_K) / K → 0`, including
   every polynomially bounded divergent orbit!), the maximal run length `L` of EVERY expanding block
   `p` collapses from linear `O(K)` to **sublinear `o(K)`**: `∀ ε > 0`, eventually `L ≤ ε · K`! -/
theorem slow_divergent_expanding_run_sublinear {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) :
    (∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ K L : ℕ, HasBlockRun x₀ K p L →
        (2 : ℝ) ^ (L * p.sum + syrValSum x₀ K) ≤
          ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * (3 : ℝ) ^ K * syrScaled x₀ K +
            (patCarry p : ℝ) * (2 : ℝ) ^ (syrValSum x₀ K)) ∧
    (Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
          (L : ℝ) ≤ ε * (K : ℝ)) := by
  have hpart1 : ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ K L : ℕ, HasBlockRun x₀ K p L →
        (2 : ℝ) ^ (L * p.sum + syrValSum x₀ K) ≤
          ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * (3 : ℝ) ^ K * syrScaled x₀ K +
            (patCarry p : ℝ) * (2 : ℝ) ^ (syrValSum x₀ K) := by
    intro p hp_ne hp_pos hp_exp K L hrun
    have hle0 := (divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun).2.2.2.1.2
    have hle0R : (2 : ℝ) ^ (L * p.sum) ≤
        ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) + (patCarry p : ℝ) := by
      exact_mod_cast hle0
    have hscaled : (2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ) = (3 : ℝ) ^ K * syrScaled x₀ K := by
      unfold syrScaled
      have h3ne : (3 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h3ne]
    rw [pow_add]
    calc (2 : ℝ) ^ (L * p.sum) * (2 : ℝ) ^ syrValSum x₀ K
        ≤ (((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) + (patCarry p : ℝ)) *
            (2 : ℝ) ^ syrValSum x₀ K :=
          mul_le_mul_of_nonneg_right hle0R (by positivity)
      _ = ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * ((2 : ℝ) ^ syrValSum x₀ K * (syrOdd x₀ K : ℝ)) +
            (patCarry p : ℝ) * (2 : ℝ) ^ syrValSum x₀ K := by ring
      _ = ((3 ^ p.length - 2 ^ p.sum : ℕ) : ℝ) * (3 : ℝ) ^ K * syrScaled x₀ K +
            (patCarry p : ℝ) * (2 : ℝ) ^ syrValSum x₀ K := by rw [hscaled]; ring
  have hpart2 :
      Tendsto (fun K : ℕ => (syrValSum x₀ K : ℝ) / (K : ℝ)) atTop (nhds (Real.log 3 / Real.log 2)) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
          (L : ℝ) ≤ ε * (K : ℝ) := by
    intro hS_lim p hp_ne hp_pos hp_exp ε hε
    have hlog_lim := (divergent_slow_vs_exponential_dichotomy hx₀ hdiv).2.1.mpr hS_lim
    set D := 3 ^ p.length - 2 ^ p.sum
    set C := patCarry p
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hC_pos : 0 < C := (patCarry_pos_and_odd hp_ne hp_pos).1
    have hDC_pos : (0 : ℝ) < ((D + C : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + C)
    have hp_sum_ge : 1 ≤ p.sum := by
      cases p with
      | nil => exact absurd rfl hp_ne
      | cons a rest =>
        simp only [List.sum_cons]
        have := hp_pos a (by simp); omega
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
    obtain ⟨Ka, hKa⟩ := (Metric.tendsto_atTop.mp hlog_lim) (ε * Real.log 2 / 2) (by positivity)
    obtain ⟨Kb, hKb⟩ := exists_nat_gt (Real.log ((D + C : ℕ) : ℝ) / (ε * Real.log 2 / 2))
    refine ⟨max (max Ka Kb) 1, fun K L hK hrun => ?_⟩
    have hK_a : Ka ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
    have hK_b : Kb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
    have hK_1 : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hle0 := (divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun).2.2.2.1.2
    have hxk_ge1 : 1 ≤ syrOdd x₀ K := syrOdd_ge_one_26b hx₀ K
    have hbound_nat : 2 ^ L ≤ (D + C) * syrOdd x₀ K := by
      have hpow : 2 ^ L ≤ 2 ^ (L * p.sum) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have hlin : D * syrOdd x₀ K + C ≤ (D + C) * syrOdd x₀ K := by nlinarith
      exact le_trans hpow (le_trans hle0 hlin)
    have hboundR : (2 : ℝ) ^ L ≤ ((D + C : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) := by
      exact_mod_cast hbound_nat
    have hlog := Real.log_le_log (by positivity) hboundR
    rw [Real.log_pow, Real.log_mul hDC_pos.ne' (by exact_mod_cast (syrOdd_pos_26b hx₀ K).ne')] at hlog
    have h1 : Real.log (syrOdd x₀ K : ℝ) / (K : ℝ) < ε * Real.log 2 / 2 := by
      have hd := hKa K hK_a
      rw [Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have h1' : Real.log (syrOdd x₀ K : ℝ) < (K : ℝ) * (ε * Real.log 2 / 2) := by
      have := (div_lt_iff₀ hKpos).mp h1; linarith
    have h2 : Real.log ((D + C : ℕ) : ℝ) < (K : ℝ) * (ε * Real.log 2 / 2) := by
      have hK_gt : Real.log ((D + C : ℕ) : ℝ) / (ε * Real.log 2 / 2) < (K : ℝ) := by
        have : (Kb : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_b
        linarith
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε * Real.log 2 / 2)).mp hK_gt
      linarith
    have hmul : (L : ℝ) * Real.log 2 ≤ ε * (K : ℝ) * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  exact ⟨hpart1, hpart2⟩

/-! ### 2.5 Concrete Test-15 Victory: Unconditional Refutation of Linear-Gap Aperiodic Shadow `linGapSeq` -/

private theorem isPowFour_eq_true_iff (k : ℕ) :
    isPowFour k = true ↔ ∃ m : ℕ, k = 4 ^ m := by
  unfold isPowFour
  simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨Nat.log 4 k, h.symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(Nat.pow_pos (by decide : 0 < 4)).ne', ?_⟩
    rw [Nat.log_pow (by decide : 1 < 4)]

private theorem isPowFour_false_between {m k : ℕ} (hlo : 4 ^ m < k) (hhi : k < 4 ^ (m + 1)) :
    isPowFour k = false := by
  cases h : isPowFour k with
  | false => rfl
  | true =>
    exfalso
    rcases (isPowFour_eq_true_iff k).mp h with ⟨r, rfl⟩
    have hr1 : m < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp hlo
    have hr2 : r < m + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp hhi
    omega

private theorem linGapSeq_pow_four (m : ℕ) : linGapSeq (4 ^ m) = 1 := by
  unfold linGapSeq
  have ht : isPowFour (4 ^ m) = true := (isPowFour_eq_true_iff _).mpr ⟨m, rfl⟩
  simp [ht]

private theorem linGapSeq_even_between {m k : ℕ} (hev : k % 2 = 0)
    (hlo : 4 ^ m < k) (hhi : k < 4 ^ (m + 1)) : linGapSeq k = 2 := by
  unfold linGapSeq
  have hf := isPowFour_false_between hlo hhi
  simp [hev, hf]

private theorem linGapSeq_odd {k : ℕ} (hodd : k % 2 = 1) : linGapSeq k = 1 := by
  unfold linGapSeq
  have hne : k % 2 ≠ 0 := by omega
  simp [hne]

/-- **Pillar 2.5 Flagship — Direct Test-15 Victory (`wave26b_kills_linear_gap_aperiodic_shadows`):**
Constructs the explicit aperiodic shadow `linGapSeq` satisfying EVERY property of Wave 24C's
`aperSeq` (`wave24c_honest_wall`):
1. `∀ k, linGapSeq k = 1 ∨ linGapSeq k = 2`,
2. Strict non-eventual-periodicity: `¬ ∃ P K₀, 0 < P ∧ ∀ k ≥ K₀, linGapSeq (k + P) = linGapSeq k`,
3. Uniform sub-`log₂ 3` drift: `∀ K r, 2 * (linGapSum (K + r) - linGapSum K) ≤ 3 * r + 1`,
4. Bounded Mahler-`3/2` shadow tail `1 < linGapTail K ≤ 20` obeying exact `3n - 1` recurrence
   `2^{linGapSeq K} * linGapTail (K + 1) = 3 * linGapTail K - 1`,
5. Unique finite-horizon `2`-adic realizability at EVERY horizon `K`,
AND proves **COMPLETELY UNCONDITIONALLY FOR EVERY ODD `x₀` AND EVERY SHIFT `K₀`** (ZERO `c_∞ < ∞`
assumption!) that NO integer orbit of frozen `Collatz.iter` can realize `linGapSeq`! -/
theorem wave26b_kills_linear_gap_aperiodic_shadows :
    (∀ k : ℕ, linGapSeq k = 1 ∨ linGapSeq k = 2) ∧
    (¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → linGapSeq (k + P) = linGapSeq k) ∧
    (∀ K r : ℕ, 2 * (linGapSum (K + r) - linGapSum K) ≤ 3 * r + 1) ∧
    (∀ K : ℕ,
      1 < linGapTail K ∧ linGapTail K ≤ 20 ∧
      (2 : ℝ) ^ (linGapSeq K) * linGapTail (K + 1) = 3 * linGapTail K - 1) ∧
    (∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => linGapSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r)) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = linGapSeq k)) := by
  have hvals : ∀ k : ℕ, linGapSeq k = 1 ∨ linGapSeq k = 2 := by
    intro k; unfold linGapSeq; split_ifs <;> simp
  have hpow4_ge : ∀ m : ℕ, m < 4 ^ m := by
    intro m
    calc m < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have hpow4_ev : ∀ m : ℕ, 1 ≤ m → 4 ^ m % 2 = 0 := by
    intro m hm
    rw [show m = (m - 1) + 1 by omega, pow_succ]
    omega
  -- Part 2: Strict non-eventual-periodicity
  have haper : ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → linGapSeq (k + P) = linGapSeq k := by
    rintro ⟨P, K₀, hP, hper⟩
    by_cases hPodd : P % 2 = 1
    · set m := K₀ + 2
      set k := 4 ^ m + 2
      have hm_lt : m < 4 ^ m := hpow4_ge m
      have hk_ge : K₀ ≤ k := by dsimp only [k]; omega
      have h4m_ge : 4 ≤ 4 ^ m := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
      have hk_ev : k % 2 = 0 := by
        have := hpow4_ev m (by dsimp only [m]; omega)
        dsimp only [k]; omega
      have hk_hi : k < 4 ^ (m + 1) := by rw [pow_succ]; dsimp only [k]; omega
      have hk2 : linGapSeq k = 2 := linGapSeq_even_between (m := m) hk_ev (by dsimp only [k]; omega) hk_hi
      have hkp1 : linGapSeq (k + P) = 1 := linGapSeq_odd (by omega)
      have := hper k hk_ge
      omega
    · set m := K₀ + P + 2
      set k := 4 ^ m
      have hm_lt : m < 4 ^ m := hpow4_ge m
      have hk_ge : K₀ ≤ k := by dsimp only [k]; omega
      have hk1 : linGapSeq k = 1 := linGapSeq_pow_four m
      have hkp_ev : (k + P) % 2 = 0 := by
        have := hpow4_ev m (by dsimp only [m]; omega)
        dsimp only [k]; omega
      have hP_lt : P < 3 * 4 ^ m := by omega
      have hkp_hi : k + P < 4 ^ (m + 1) := by rw [pow_succ]; dsimp only [k]; omega
      have hkp2 : linGapSeq (k + P) = 2 :=
        linGapSeq_even_between (m := m) hkp_ev (by dsimp only [k]; omega) hkp_hi
      have := hper k hk_ge
      omega
  -- Part 3: Uniform sub-`log₂ 3` drift
  have hsum_add : ∀ K r : ℕ, linGapSum (K + r) = linGapSum K + ∑ j ∈ Finset.range r, linGapSeq (K + j) := by
    intro K r
    induction r with
    | zero => simp [linGapSum]
    | succ r ih =>
      unfold linGapSum at ih ⊢
      rw [show K + (r + 1) = (K + r) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hdiff_eq : ∀ K r : ℕ, linGapSum (K + r) - linGapSum K = ∑ j ∈ Finset.range r, linGapSeq (K + j) := by
    intro K r; rw [hsum_add K r]; omega
  have hpair_le : ∀ n : ℕ, linGapSeq n + linGapSeq (n + 1) ≤ 3 := by
    intro n
    have h1 := hvals n
    have h2 := hvals (n + 1)
    by_cases hev : n % 2 = 0
    · have ha : linGapSeq (n + 1) = 1 := linGapSeq_odd (by omega)
      omega
    · have ha : linGapSeq n = 1 := linGapSeq_odd (by omega)
      omega
  have hdrift : ∀ K r : ℕ, 2 * (linGapSum (K + r) - linGapSum K) ≤ 3 * r + 1 := by
    intro K r
    rw [hdiff_eq K r]
    induction r using Nat.strongRecOn with
    | ind r ih =>
      cases r with
      | zero => simp
      | succ r' =>
        cases r' with
        | zero => simp; have := hvals K; omega
        | succ r'' =>
          have hsub := ih r'' (by omega)
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hp := hpair_le (K + r'')
          rw [show K + r'' + 1 = K + (r'' + 1) by omega] at hp
          omega
  -- Part 4: Bounded Mahler-`3/2` shadow tail `1 < linGapTail K ≤ 20` and exact `3n - 1` recurrence
  have hterm_majorant : ∀ K r : ℕ,
      (2 : ℝ) ^ (linGapSum (K + r) - linGapSum K) / (3 : ℝ) ^ (r + 1) ≤
      (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by
    intro K r
    have hd := hdrift K r
    have hsq : ((2 : ℝ) ^ (linGapSum (K + r) - linGapSum K)) ^ 2 ≤
        (2 * (29 / 10 : ℝ) ^ r) ^ 2 := by
      have h1 : ((2 : ℝ) ^ (linGapSum (K + r) - linGapSum K)) ^ 2 =
          (2 : ℝ) ^ (2 * (linGapSum (K + r) - linGapSum K)) := by rw [← pow_mul, mul_comm]
      have h2 : (2 : ℝ) ^ (2 * (linGapSum (K + r) - linGapSum K)) ≤ (2 : ℝ) ^ (3 * r + 1) :=
        pow_le_pow_right₀ (by norm_num) hd
      have h3 : (2 : ℝ) ^ (3 * r + 1) = 2 * (8 : ℝ) ^ r := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h4 : (2 * (29 / 10 : ℝ) ^ r) ^ 2 = 4 * (841 / 100 : ℝ) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h5 : (8 : ℝ) ^ r ≤ (841 / 100 : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) r
      rw [h1, h4]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 841 / 100) r]
    have hpow2 : (2 : ℝ) ^ (linGapSum (K + r) - linGapSum K) ≤ 2 * (29 / 10 : ℝ) ^ r := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (linGapSum (K + r) - linGapSum K),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 10) r]
    rw [pow_succ]
    calc (2 : ℝ) ^ (linGapSum (K + r) - linGapSum K) / ((3 : ℝ) ^ r * 3)
        ≤ (2 * (29 / 10 : ℝ) ^ r) / ((3 : ℝ) ^ r * 3) :=
          div_le_div_of_nonneg_right hpow2 (by positivity)
      _ = (2 / 3 : ℝ) * ((29 / 10 : ℝ) ^ r / (3 : ℝ) ^ r) := by ring
      _ = (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by rw [← div_pow]; norm_num
  have htail_summable : ∀ K : ℕ,
      Summable (fun r : ℕ => (2 : ℝ) ^ (linGapSum (K + r) - linGapSum K) / (3 : ℝ) ^ (r + 1)) :=
    fun K => Summable.of_nonneg_of_le (fun _ => by positivity) (hterm_majorant K)
      ((summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3))
  have htail_props : ∀ K : ℕ,
      1 < linGapTail K ∧ linGapTail K ≤ 20 ∧
      (2 : ℝ) ^ (linGapSeq K) * linGapTail (K + 1) = 3 * linGapTail K - 1 := by
    intro K
    have hub : linGapTail K ≤ 20 := by
      have hm := (summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3)
      have hle := Summable.tsum_le_tsum (hterm_majorant K) (htail_summable K) hm
      have hval : (∑' r : ℕ, (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r) = 20 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      unfold linGapTail; linarith
    have hlb : 1 < linGapTail K := by
      have hgeom_sum : Summable (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) := by
        have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
            fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
          ext r; rw [div_pow, pow_succ]; ring
        rw [hrew]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
      have hgeom_val : (∑' r : ℕ, (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) = 1 := by
        have hrew : (fun r : ℕ => (2 : ℝ) ^ r / (3 : ℝ) ^ (r + 1)) =
            fun r : ℕ => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ r := by
          ext r; rw [div_pow, pow_succ]; ring
        rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hge_r : ∀ r : ℕ, r ≤ linGapSum (K + r) - linGapSum K := by
        intro r; rw [hdiff_eq K r]
        calc r = ∑ _j ∈ Finset.range r, 1 := by simp
          _ ≤ ∑ j ∈ Finset.range r, linGapSeq (K + j) :=
              Finset.sum_le_sum fun j _ => by have := hvals (K + j); omega
      set m := K + 2
      set target := 4 ^ m + 2
      set j0 := target - K
      have hm_lt : m < 4 ^ m := hpow4_ge m
      have hK_le : K ≤ target := by dsimp only [target]; omega
      have hj0_eq : K + j0 = target := Nat.add_sub_cancel' hK_le
      have h4m_ge : 4 ≤ 4 ^ m := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)
      have ha2 : linGapSeq (K + j0) = 2 := by
        rw [hj0_eq]
        refine linGapSeq_even_between (m := m) ?_ (by dsimp only [target]; omega) ?_
        · have := hpow4_ev m (by dsimp only [m]; omega); dsimp only [target]; omega
        · rw [pow_succ]; dsimp only [target]; omega
      have hgt_at : j0 + 1 < linGapSum (K + (j0 + 1)) - linGapSum K := by
        rw [hdiff_eq K (j0 + 1), Finset.sum_range_succ, ha2]
        have hpre := hge_r j0; rw [hdiff_eq K j0] at hpre; omega
      unfold linGapTail
      rw [← hgeom_val]
      refine Summable.tsum_lt_tsum (i := j0 + 1) ?_ ?_ hgeom_sum (htail_summable K)
      · intro r
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hge_r r)) (by positivity)
      · exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hgt_at) (by positivity)
    have hrec : (2 : ℝ) ^ (linGapSeq K) * linGapTail (K + 1) = 3 * linGapTail K - 1 := by
      unfold linGapTail
      have hsplit := (htail_summable K).tsum_eq_zero_add
      have h0 : (2 : ℝ) ^ (linGapSum (K + 0) - linGapSum K) / (3 : ℝ) ^ (0 + 1) = 1 / 3 := by simp
      rw [hsplit, h0]
      have hterm_shift : ∀ r : ℕ,
          (2 : ℝ) ^ (linGapSum (K + (r + 1)) - linGapSum K) / (3 : ℝ) ^ (r + 1 + 1) =
          ((2 : ℝ) ^ linGapSeq K / 3) *
            ((2 : ℝ) ^ (linGapSum ((K + 1) + r) - linGapSum (K + 1)) / (3 : ℝ) ^ (r + 1)) := by
        intro r
        have hdiff_split : linGapSum (K + (r + 1)) - linGapSum K =
            linGapSeq K + (linGapSum ((K + 1) + r) - linGapSum (K + 1)) := by
          rw [hdiff_eq K (r + 1), hdiff_eq (K + 1) r, Finset.sum_range_succ']
          simp only [add_zero]
          have hcongr : ∑ j ∈ Finset.range r, linGapSeq (K + (j + 1)) =
              ∑ j ∈ Finset.range r, linGapSeq (K + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by congr 1; omega
          rw [hcongr]; ring
        rw [hdiff_split, pow_add, pow_succ (3 : ℝ) (r + 1)]; ring
      rw [tsum_congr hterm_shift, tsum_mul_left]; ring
    exact ⟨hlb, hub, hrec⟩
  -- Part 5: Finite-horizon `2`-adic realizability
  have hrealize : ∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => linGapSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r) := by
    intro K
    set pat : List ℕ := List.ofFn (fun i : Fin K => linGapSeq i.1)
    have hpos : ∀ a ∈ pat, 1 ≤ a := by
      intro a ha; rw [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩
      have := hvals i.1; omega
    have hlen : pat.length = K := List.length_ofFn
    simpa [hlen] using (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).1
  -- Part 6: UNCONDITIONAL GLOBAL-INTEGRALITY REFUTATION ON FROZEN `Collatz.iter`!
  have hrefute : ∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = linGapSeq k) := by
    intro x₀ K₀ hx₀ hmatch
    -- Choose `m := K₀ + 2 * (x₀ + 6) + 2` so `M := 4 ^ m` satisfies `M ≥ K₀ + 4` and `M = 2 * t` with `t ≥ x₀ + 6`.
    set m : ℕ := K₀ + 2 * (x₀ + 6) + 2
    set M : ℕ := 4 ^ m
    have hM_gt : m < M := hpow4_ge m
    have hM_ev : M % 2 = 0 := hpow4_ev m (by dsimp only [m]; omega)
    -- Starting at `K := K₀ + M + 1`, we have `L := M` consecutive `[1, 2]` blocks!
    set K : ℕ := K₀ + M + 1
    have hrun : HasBlockRun x₀ K [1, 2] M := by
      intro j hj
      have hidx0 : K + j * ([1, 2] : List ℕ).length = K₀ + (M + 1 + 2 * j) := by
        dsimp only [K]; simp [List.length_cons]; omega
      have hv0 : syrVal (syrOdd x₀ (K + j * 2)) = 1 := by
        have h1 := hmatch (M + 1 + 2 * j)
        rw [show K₀ + (M + 1 + 2 * j) = K + j * 2 by dsimp only [K]; omega] at h1
        rw [h1]
        exact linGapSeq_odd (by omega)
      have hv1 : syrVal (syr (syrOdd x₀ (K + j * 2))) = 2 := by
        have h1 := hmatch (M + 2 + 2 * j)
        have h2 : syrOdd x₀ (K₀ + (M + 2 + 2 * j)) = syr (syrOdd x₀ (K + j * 2)) := by
          rw [show K₀ + (M + 2 + 2 * j) = (K + j * 2) + 1 by dsimp only [K]; omega]
          exact syrOdd_succ_26b x₀ (K + j * 2)
        rw [h2] at h1
        rw [h1]
        refine linGapSeq_even_between (m := m) (by omega) (by dsimp only [M]; omega) ?_
        have h4m1 : 4 ^ (m + 1) = 4 * M := by dsimp only [M]; rw [pow_succ]; ring
        omega
      change syrValVec (syrOdd x₀ (K + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    have hlock := (divergent_periodic_run_linear_cap hx₀).2.1.1 K M hrun
    have hceil : 2 ^ (3 * M + K + 1) ≤ (x₀ + 6) * 3 ^ K := hlock.2
    -- Since `K = K₀ + M + 1 ≤ 2 * M` and `M = 2 * (M / 2)` with `x₀ + 6 < M / 2`:
    -- `16 ^ M ≤ 2 ^ (3 * M + K + 1) ≤ (x₀ + 6) * 3 ^ K ≤ (x₀ + 6) * 9 ^ M < 2 ^ (M / 2) * 9 ^ M ≤ 16 ^ M`!
    have hK_le : K ≤ 2 * M := by dsimp only [K, m] at *; omega
    have h16_le : 16 ^ M ≤ 2 ^ (3 * M + K + 1) := by
      calc 16 ^ M = (2 ^ 4) ^ M := by norm_num
        _ = 2 ^ (4 * M) := by rw [← pow_mul]
        _ ≤ 2 ^ (3 * M + K + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [K]; omega)
    have h3K_le : 3 ^ K ≤ 9 ^ M := by
      calc 3 ^ K ≤ 3 ^ (2 * M) := Nat.pow_le_pow_right (by decide) hK_le
        _ = (3 ^ 2) ^ M := by rw [pow_mul]
        _ = 9 ^ M := by norm_num
    set t : ℕ := M / 2
    have hM_eq : M = 2 * t := by dsimp only [t]; omega
    have hx0_lt : x₀ + 6 < 2 ^ t := by
      have ht_gt : x₀ + 6 < t := by dsimp only [t, m] at *; omega
      exact lt_trans ht_gt Nat.lt_two_pow_self
    have h2_9_le_16 : 2 ^ t * 9 ^ M ≤ 16 ^ M := by
      rw [hM_eq]
      calc 2 ^ t * 9 ^ (2 * t) = 2 ^ t * (9 ^ 2) ^ t := by rw [pow_mul]
        _ = (2 * 9 ^ 2) ^ t := by rw [← mul_pow]
        _ ≤ (16 ^ 2) ^ t := Nat.pow_le_pow_left (by decide) t
        _ = 16 ^ (2 * t) := by rw [← pow_mul]
    have hstrict : (x₀ + 6) * 3 ^ K < 16 ^ M := by
      calc (x₀ + 6) * 3 ^ K ≤ (x₀ + 6) * 9 ^ M := Nat.mul_le_mul_left _ h3K_le
        _ < 2 ^ t * 9 ^ M := Nat.mul_lt_mul_of_pos_right hx0_lt (by positivity)
        _ ≤ 16 ^ M := h2_9_le_16
    omega
  exact ⟨hvals, haper, hdrift, htail_props, hrealize, hrefute⟩

end Pillar2GlobalIntegralityAndTest15

/-! ## Section 3: Pillar 3 — Carry-Coupled Mahler Shadows (`S_K` Cancellation!) & Honest `aperSeq` Wall -/

section Pillar3CarryCoupledMahlerAndHonestWall

/-- Cumulative MSB-carry odd-step count along the first `K` Syracuse steps of `x₀`
(directly anchored to Wave 22B's `msbCarryCount` on frozen `Collatz.iter`). -/
def syrMsbCount (x₀ K : ℕ) : ℕ :=
  msbCarryCount (syrValSum x₀ K + K) x₀

private theorem iter_halve_26b (a y : ℕ) : Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

private theorem oddCount_add_26b (a b n : ℕ) :
    oddCount (a + b) n = oddCount a n + oddCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ, oddCount_succ, ih, collatz_iter_add]
    ring

private theorem evenCount_add_26b (a b n : ℕ) :
    evenCount (a + b) n = evenCount a n + evenCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [evenCount]
  | succ b ih =>
    rw [← Nat.add_assoc, evenCount_succ, evenCount_succ, ih, collatz_iter_add]
    ring

private theorem msbCarryCount_add_26b (a b n : ℕ) :
    msbCarryCount (a + b) n = msbCarryCount a n + msbCarryCount b (Collatz.iter a n) := by
  induction b with
  | zero => simp [msbCarryCount]
  | succ b ih =>
    rw [← Nat.add_assoc, msbCarryCount_succ, msbCarryCount_succ, ih, collatz_iter_add]
    ring

private theorem counts_even_halving_26b (a y : ℕ) :
    oddCount a (2 ^ a * y) = 0 ∧
    evenCount a (2 ^ a * y) = a ∧
    msbCarryCount a (2 ^ a * y) = 0 := by
  induction a with
  | zero => simp [oddCount, evenCount, msbCarryCount]
  | succ a ih =>
    have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step; simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    have h1 : oddCount (1 + a) (2 ^ (a + 1) * y) =
        oddCount 1 (2 ^ (a + 1) * y) + oddCount a (2 ^ a * y) := by
      simpa [Collatz.iter, hstep] using oddCount_add_26b 1 a (2 ^ (a + 1) * y)
    have h2 : evenCount (1 + a) (2 ^ (a + 1) * y) =
        evenCount 1 (2 ^ (a + 1) * y) + evenCount a (2 ^ a * y) := by
      simpa [Collatz.iter, hstep] using evenCount_add_26b 1 a (2 ^ (a + 1) * y)
    have h3 : msbCarryCount (1 + a) (2 ^ (a + 1) * y) =
        msbCarryCount 1 (2 ^ (a + 1) * y) + msbCarryCount a (2 ^ a * y) := by
      simpa [Collatz.iter, hstep] using msbCarryCount_add_26b 1 a (2 ^ (a + 1) * y)
    have ho1 : oddCount 1 (2 ^ (a + 1) * y) = 0 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, oddCount_succ]; simp [oddCount, Collatz.iter, hev]
    have he1 : evenCount 1 (2 ^ (a + 1) * y) = 1 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, evenCount_succ]; simp [evenCount, Collatz.iter, hev]
    have hm1 : msbCarryCount 1 (2 ^ (a + 1) * y) = 0 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, msbCarryCount_succ]
      have hf : isMsbCarryStep (2 ^ (a + 1) * y) = false := by
        cases h : isMsbCarryStep (2 ^ (a + 1) * y) with
        | false => rfl
        | true =>
          have := ((isMsbCarryStep_eq_true_iff _).mp h).1; omega
      simp [msbCarryCount, Collatz.iter, hf]
    refine ⟨?_, ?_, ?_⟩
    · calc oddCount (a + 1) (2 ^ (a + 1) * y)
          = oddCount (1 + a) (2 ^ (a + 1) * y) := by rw [Nat.add_comm]
        _ = 0 := by rw [h1, ho1, ih.1]
    · calc evenCount (a + 1) (2 ^ (a + 1) * y)
          = evenCount (1 + a) (2 ^ (a + 1) * y) := by rw [Nat.add_comm]
        _ = a + 1 := by rw [h2, he1, ih.2.1]; omega
    · calc msbCarryCount (a + 1) (2 ^ (a + 1) * y)
          = msbCarryCount (1 + a) (2 ^ (a + 1) * y) := by rw [Nat.add_comm]
        _ = 0 := by rw [h3, hm1, ih.2.2]

/-- **Pillar 3.1 Flagship (`syr_collatz_counts_and_bitLen_conservation`):**
Exact bridge between Wave 22B's frozen-`Collatz.iter` step counters and Syracuse coordinates for
EVERY odd `x₀` and EVERY `K : ℕ`:
1. `oddCount (syrValSum x₀ K + K) x₀ = K`,
2. `evenCount (syrValSum x₀ K + K) x₀ = syrValSum x₀ K`,
3. `syrMsbCount x₀ K = ((Finset.range K).filter (fun j => isMsbCarryStep (syrOdd x₀ j) = true)).card`,
4. **Exact Syracuse MSB-Carry Conservation:**
   `bitLen (syrOdd x₀ K) + syrValSum x₀ K = bitLen x₀ + K + syrMsbCount x₀ K`! -/
theorem syr_collatz_counts_and_bitLen_conservation {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    oddCount (syrValSum x₀ K + K) x₀ = K ∧
    evenCount (syrValSum x₀ K + K) x₀ = syrValSum x₀ K ∧
    syrMsbCount x₀ K =
      ((Finset.range K).filter (fun j => isMsbCarryStep (syrOdd x₀ j) = true)).card ∧
    bitLen (syrOdd x₀ K) + syrValSum x₀ K = bitLen x₀ + K + syrMsbCount x₀ K := by
  have hcounts :
      oddCount (syrValSum x₀ K + K) x₀ = K ∧
      evenCount (syrValSum x₀ K + K) x₀ = syrValSum x₀ K ∧
      syrMsbCount x₀ K =
        ((Finset.range K).filter (fun j => isMsbCarryStep (syrOdd x₀ j) = true)).card := by
    induction K with
    | zero => simp [syrValSum, syrCValSum, syrMsbCount, oddCount, evenCount, msbCarryCount]
    | succ K ih =>
      set T := syrValSum x₀ K + K
      set x := syrOdd x₀ K
      set a := syrVal x
      have hx_odd : x % 2 = 1 := syrOdd_odd_26b hx₀ K
      have hanch : Collatz.iter T x₀ = x := (syracuse_affine_identity hx₀ K).2.2.symm
      have hT_succ : syrValSum x₀ (K + 1) + (K + 1) = T + (1 + a) := by
        rw [syrValSum_succ_26b]; dsimp only [T, a, x]; omega
      have hstep_x : Collatz.step x = 2 ^ a * syr x := by
        unfold Collatz.step
        have hne : x % 2 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        exact (syr_spec_26b x).1.symm
      have hhalve := counts_even_halving_26b a (syr x)
      have ho_block : oddCount (1 + a) x = 1 := by
        rw [oddCount_add_26b]
        have h1 : Collatz.iter 1 x = 2 ^ a * syr x := by simpa [Collatz.iter] using hstep_x
        rw [h1, hhalve.1, add_zero, show (1 : ℕ) = 0 + 1 by rfl, oddCount_succ]
        simp [oddCount, Collatz.iter, hx_odd]
      have he_block : evenCount (1 + a) x = a := by
        rw [evenCount_add_26b]
        have h1 : Collatz.iter 1 x = 2 ^ a * syr x := by simpa [Collatz.iter] using hstep_x
        rw [h1, hhalve.2.1, show (1 : ℕ) = 0 + 1 by rfl, evenCount_succ]
        have hne : x % 2 ≠ 0 := by omega
        simp [evenCount, Collatz.iter, hne]
      have hm_block : msbCarryCount (1 + a) x = if isMsbCarryStep x = true then 1 else 0 := by
        rw [msbCarryCount_add_26b]
        have h1 : Collatz.iter 1 x = 2 ^ a * syr x := by simpa [Collatz.iter] using hstep_x
        rw [h1, hhalve.2.2, add_zero, show (1 : ℕ) = 0 + 1 by rfl, msbCarryCount_succ]
        simp [msbCarryCount, Collatz.iter]
        rfl
      have hfilt_succ :
          ((Finset.range (K + 1)).filter (fun j => isMsbCarryStep (syrOdd x₀ j) = true)).card =
          ((Finset.range K).filter (fun j => isMsbCarryStep (syrOdd x₀ j) = true)).card +
            if isMsbCarryStep x = true then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem]; simp
        · simp
      unfold syrMsbCount at ih ⊢
      rw [hT_succ]
      refine ⟨?_, ?_, ?_⟩
      · rw [oddCount_add_26b, hanch, ih.1, ho_block]
      · rw [evenCount_add_26b, hanch, ih.2.1, he_block, syrValSum_succ_26b]
      · rw [msbCarryCount_add_26b, hanch, ih.2.2, hm_block, hfilt_succ]
  have hcons := collatz_bitLen_msb_carry_conservation (by omega : 0 < x₀) (syrValSum x₀ K + K)
  have hanch := (syracuse_affine_identity hx₀ K).2.2.symm
  rw [hanch, hcounts.1, hcounts.2.1] at hcons
  exact ⟨hcounts.1, hcounts.2.1, hcounts.2.2, hcons⟩

private theorem bitLen_log2_bounds {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) / Real.log 2 < (bitLen n : ℝ) ∧
    (bitLen n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
  have hlo : (2 : ℝ) ^ (bitLen n - 1) ≤ (n : ℝ) := by exact_mod_cast two_pow_bitLen_sub_one_le hn
  have hhi : (n : ℝ) < (2 : ℝ) ^ bitLen n := by exact_mod_cast lt_two_pow_bitLen hn
  have h1 : 1 ≤ bitLen n := bitLen_pos hn
  have hlog_lo := Real.log_le_log (by positivity) hlo
  have hlog_hi := Real.log_lt_log (by exact_mod_cast hn) hhi
  rw [Real.log_pow] at hlog_lo hlog_hi
  have hsub : ((bitLen n - 1 : ℕ) : ℝ) = (bitLen n : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hsub] at hlog_lo
  constructor
  · rw [div_lt_iff₀ hlog2_pos]; linarith
  · have : (bitLen n : ℝ) - 1 ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    linarith

/-- **Pillar 3.2 Flagship — Exact `S_K`-Cancelling MSB-Carry Law, Universal `log₂ 3 - 1` Density,
`O(1)` Mahler-Coupled Discrepancy & Exact `c_∞ < ∞ ↔ BddAbove (M_K - K (log₂ 3 - 1))` Equivalence:**
For EVERY odd `x₀` (`x₀ % 2 = 1`):
1. **Exact `S_K`-Cancelled Two-Sided Bound (ALL `K`, ZERO hypotheses!):**
   `K · (log₂ 3 - 1) + log₂(syrScaled x₀ K) - bitLen x₀ < syrMsbCount x₀ K ≤
    K · (log₂ 3 - 1) + log₂(syrScaled x₀ K) - bitLen x₀ + 1`
   and universal lower discrepancy floor `K · (log₂ 3 - 1) - 1 < syrMsbCount x₀ K`;
2. **Universal Exact Asymptotic MSB-Carry Density on EVERY Divergent Orbit (NO `c_∞ < ∞`, NO drift assumption!):**
   If `IsDivergentOrbit x₀`, then:
   - `Tendsto (fun K => (syrMsbCount x₀ K : ℝ) / K) atTop (nhds (Real.log 3 / Real.log 2 - 1))`,
   - `∀ B : ℕ, ∃ K₁ : ℕ, ∀ K ≥ K₁, syrValSum x₀ K + B ≤ K + syrMsbCount x₀ K` (in particular
     eventually `syrValSum x₀ K < K + syrMsbCount x₀ K`, i.e. `S_K - K < M_K`!);
3. **Exact `O(1)` Bounded Discrepancy & Mahler-Tail Coupling when `c_∞ < ∞` (`Summable (syrTerm x₀)`):**
   For EVERY `K : ℕ`,
   `-1 < syrMsbCount x₀ K - K · (log₂ 3 - 1) < log₂(syrCInfty x₀) - bitLen x₀ + 1`
   AND `Real.log (x_K + mahlerTail x₀ K) / Real.log 2 = K · log₂ 3 - S_K + log₂(syrCInfty x₀)`;
4. **Exact IFF Characterization (`c_∞ < ∞ ↔ Bounded MSB-Carry Discrepancy`):**
   `Summable (syrTerm x₀) ↔ BddAbove (Set.range (fun K => (syrMsbCount x₀ K : ℝ) - K · (log₂ 3 - 1)))`,
   and when `¬ Summable (syrTerm x₀)` (`c_∞ = ∞`),
   `Tendsto (fun K => (syrMsbCount x₀ K : ℝ) - K · (log₂ 3 - 1)) atTop atTop`! -/
theorem divergent_bitLen_msb_carry_and_mahler_coupling {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    (∀ K : ℕ,
      (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
        Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) < (syrMsbCount x₀ K : ℝ) ∧
      (syrMsbCount x₀ K : ℝ) ≤
        (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
          Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) + 1 ∧
      (K : ℝ) * (Real.log 3 / Real.log 2 - 1) - 1 < (syrMsbCount x₀ K : ℝ)) ∧
    (IsDivergentOrbit x₀ →
      Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 3 / Real.log 2 - 1)) ∧
      (∀ B : ℕ, ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrValSum x₀ K + B ≤ K + syrMsbCount x₀ K) ∧
      (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrValSum x₀ K < K + syrMsbCount x₀ K)) ∧
    (Summable (syrTerm x₀) →
      (∀ K : ℕ,
        -1 < (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) ∧
        (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) <
          Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 1) ∧
      (∀ K : ℕ,
        Real.log ((syrOdd x₀ K : ℝ) + mahlerTail x₀ K) / Real.log 2 =
          (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
            Real.log (syrCInfty x₀) / Real.log 2)) ∧
    ((Summable (syrTerm x₀) ↔
        BddAbove (Set.range (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)))) ∧
      (¬ Summable (syrTerm x₀) →
        Tendsto (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) atTop atTop)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_26b
  have hx0_pos : 0 < x₀ := by omega
  -- Part 1: Exact `S_K`-cancelled two-sided bound!
  have hpart1 : ∀ K : ℕ,
      (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
        Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) < (syrMsbCount x₀ K : ℝ) ∧
      (syrMsbCount x₀ K : ℝ) ≤
        (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
          Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) + 1 ∧
      (K : ℝ) * (Real.log 3 / Real.log 2 - 1) - 1 < (syrMsbCount x₀ K : ℝ) := by
    intro K
    have hconsN := (syr_collatz_counts_and_bitLen_conservation hx₀ K).2.2.2
    have hconsR : (bitLen (syrOdd x₀ K) : ℝ) + (syrValSum x₀ K : ℝ) =
        (bitLen x₀ : ℝ) + (K : ℝ) + (syrMsbCount x₀ K : ℝ) := by exact_mod_cast hconsN
    have hblK := bitLen_log2_bounds (syrOdd_pos_26b hx₀ K)
    have hbl0 := bitLen_log2_bounds hx0_pos
    have hid := syrScaled_log_identity hx₀ K
    have hlog_xk : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 =
        (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
          Real.log (syrScaled x₀ K) / Real.log 2 := by
      rw [hid]
      field_simp [hlog2_pos.ne']
      ring
    have hlo : (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
        Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) < (syrMsbCount x₀ K : ℝ) := by
      linarith [hblK.1]
    have hhi : (syrMsbCount x₀ K : ℝ) ≤
        (K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
          Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) + 1 := by
      linarith [hblK.2]
    have hsc_ge : (x₀ : ℝ) ≤ syrScaled x₀ K := (syr_scaled_product_eq_sum hx₀ K).2.2.2.2.2
    have hlog_sc_ge : Real.log (x₀ : ℝ) / Real.log 2 ≤ Real.log (syrScaled x₀ K) / Real.log 2 :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hx0_pos) hsc_ge) hlog2_pos.le
    have hfloor : (K : ℝ) * (Real.log 3 / Real.log 2 - 1) - 1 < (syrMsbCount x₀ K : ℝ) := by
      linarith [hbl0.2]
    exact ⟨hlo, hhi, hfloor⟩
  -- Part 2: Universal exact asymptotic MSB-carry density on EVERY divergent orbit
  have hpart2 : IsDivergentOrbit x₀ →
      Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 3 / Real.log 2 - 1)) ∧
      (∀ B : ℕ, ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrValSum x₀ K + B ≤ K + syrMsbCount x₀ K) ∧
      (∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrValSum x₀ K < K + syrMsbCount x₀ K) := by
    intro hdiv
    have hsub := (divergent_euler_product_subexponential hx₀ hdiv).2.2
    have hscaled_div : Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2))
        atTop (nhds 0) := by
      have h1 := hsub.div_const (Real.log 2)
      rw [zero_div] at h1
      exact h1.congr fun K => by rw [div_div]
    have hlo_lim : Tendsto (fun K : ℕ =>
        (Real.log 3 / Real.log 2 - 1) +
          Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) - (bitLen x₀ : ℝ) / (K : ℝ))
        atTop (nhds (Real.log 3 / Real.log 2 - 1)) := by
      have h := ((tendsto_const_nhds (x := Real.log 3 / Real.log 2 - 1)).add hscaled_div).sub
        (tendsto_const_div_nat_zero_26b (bitLen x₀ : ℝ))
      simpa using h
    have hhi_lim : Tendsto (fun K : ℕ =>
        (Real.log 3 / Real.log 2 - 1) +
          Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) + (1 - (bitLen x₀ : ℝ)) / (K : ℝ))
        atTop (nhds (Real.log 3 / Real.log 2 - 1)) := by
      have h := ((tendsto_const_nhds (x := Real.log 3 / Real.log 2 - 1)).add hscaled_div).add
        (tendsto_const_div_nat_zero_26b (1 - (bitLen x₀ : ℝ)))
      simpa using h
    have htend_M : Tendsto (fun K : ℕ => (syrMsbCount x₀ K : ℝ) / (K : ℝ)) atTop
        (nhds (Real.log 3 / Real.log 2 - 1)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have h1 := (hpart1 K).1
        have hdiv_le := div_le_div_of_nonneg_right h1.le hKpos.le
        have hrew : ((K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
            Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ)) / (K : ℝ) =
            (Real.log 3 / Real.log 2 - 1) +
              Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) - (bitLen x₀ : ℝ) / (K : ℝ) := by
          field_simp [hKpos.ne', hlog2_pos.ne']
        linarith
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have h2 := (hpart1 K).2.1
        have hdiv_le := div_le_div_of_nonneg_right h2 hKpos.le
        have hrew : ((K : ℝ) * (Real.log 3 / Real.log 2 - 1) +
            Real.log (syrScaled x₀ K) / Real.log 2 - (bitLen x₀ : ℝ) + 1) / (K : ℝ) =
            (Real.log 3 / Real.log 2 - 1) +
              Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) + (1 - (bitLen x₀ : ℝ)) / (K : ℝ) := by
          field_simp [hKpos.ne', hlog2_pos.ne']
          ring
        linarith
    have hescape := (divergent_syrIter_tendsto_atTop.2.1 x₀ hx₀ hdiv).1
    have hgap_unb : ∀ B : ℕ, ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → syrValSum x₀ K + B ≤ K + syrMsbCount x₀ K := by
      intro B
      obtain ⟨K₁, hK₁⟩ := hescape (2 ^ (bitLen x₀ + B))
      refine ⟨K₁, fun K hK => ?_⟩
      have hgt := hK₁ K hK
      have hbl_ge : bitLen x₀ + B + 1 ≤ bitLen (syrOdd x₀ K) := by
        have hlt := lt_two_pow_bitLen (syrOdd_pos_26b hx₀ K)
        have hpow_lt : 2 ^ (bitLen x₀ + B) < 2 ^ bitLen (syrOdd x₀ K) := lt_trans hgt hlt
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
        omega
      have hcons := (syr_collatz_counts_and_bitLen_conservation hx₀ K).2.2.2
      omega
    obtain ⟨K₁, hK₁⟩ := hgap_unb 1
    exact ⟨htend_M, hgap_unb, ⟨K₁, fun K hK => by have := hK₁ K hK; omega⟩⟩
  -- Part 3: `O(1)` bounded discrepancy & Mahler-tail coupling when `c_∞ < ∞`
  have hpart3 : Summable (syrTerm x₀) →
      (∀ K : ℕ,
        -1 < (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) ∧
        (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) <
          Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 1) ∧
      (∀ K : ℕ,
        Real.log ((syrOdd x₀ K : ℝ) + mahlerTail x₀ K) / Real.log 2 =
          (K : ℝ) * (Real.log 3 / Real.log 2) - (syrValSum x₀ K : ℝ) +
            Real.log (syrCInfty x₀) / Real.log 2) := by
    intro hsum
    have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
    have hc_pos : 0 < syrCInfty x₀ := by
      have hx0R : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx0_pos
      linarith [hlim.2.1]
    refine ⟨fun K => ?_, fun K => ?_⟩
    · have hp1 := hpart1 K
      have hlt_c := hlim.2.2 K
      have hlog_lt : Real.log (syrScaled x₀ K) / Real.log 2 < Real.log (syrCInfty x₀) / Real.log 2 :=
        div_lt_div_of_pos_right (Real.log_lt_log (syrScaled_pos_26b hx₀ K) hlt_c) hlog2_pos
      exact ⟨by linarith [hp1.2.2], by linarith [hp1.2.1]⟩
    · have hdual := (mahler_tail_series_and_three_n_minus_one_recurrence hx₀ hsum K).2.2.2.2
      rw [hdual]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ syrValSum x₀ K := by positivity
      rw [Real.log_mul (div_pos h3pos h2pos).ne' hc_pos.ne',
          Real.log_div h3pos.ne' h2pos.ne',
          Real.log_pow, Real.log_pow]
      field_simp [hlog2_pos.ne']
  -- Part 4: Exact IFF `Summable (syrTerm x₀) ↔ BddAbove (discrepancy)` + divergence to `+∞` when `c_∞ = ∞`
  have hpart4 :
      (Summable (syrTerm x₀) ↔
        BddAbove (Set.range (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)))) ∧
      (¬ Summable (syrTerm x₀) →
        Tendsto (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) atTop atTop) := by
    have heq := divergent_c_infty_exists_iff hx₀
    have hiff : Summable (syrTerm x₀) ↔
        BddAbove (Set.range (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1))) := by
      constructor
      · intro hsum
        refine ⟨Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 1, ?_⟩
        rintro _ ⟨K, rfl⟩
        exact ((hpart3 hsum).1 K).2.le
      · rintro ⟨B, hB⟩
        rw [← heq.2.1]
        refine ⟨Real.exp ((B + (bitLen x₀ : ℝ)) * Real.log 2), ?_⟩
        rintro _ ⟨K, rfl⟩
        have hBK : (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) ≤ B :=
          hB ⟨K, rfl⟩
        have hlo := (hpart1 K).1
        have hlog_le : Real.log (syrScaled x₀ K) ≤ (B + (bitLen x₀ : ℝ)) * Real.log 2 := by
          have : Real.log (syrScaled x₀ K) / Real.log 2 < B + (bitLen x₀ : ℝ) := by linarith
          exact ((div_lt_iff₀ hlog2_pos).mp this).le
        calc syrScaled x₀ K = Real.exp (Real.log (syrScaled x₀ K)) :=
              (Real.exp_log (syrScaled_pos_26b hx₀ K)).symm
          _ ≤ Real.exp ((B + (bitLen x₀ : ℝ)) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
    have hdiv_top : ¬ Summable (syrTerm x₀) →
        Tendsto (fun K : ℕ =>
          (syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) atTop atTop := by
      intro hnsum
      have hnbdd : ¬ BddAbove (Set.range (syrScaled x₀)) := fun hb => hnsum (heq.2.1.mp hb)
      have hmono : Monotone (syrScaled x₀) :=
        (strictMono_nat_of_lt_succ fun k => (syr_scaled_product_eq_sum hx₀ k).2.2.2.2.1).monotone
      rw [tendsto_atTop_atTop]
      intro M
      set T : ℝ := Real.exp ((M + (bitLen x₀ : ℝ)) * Real.log 2)
      have hex : ∃ K₀ : ℕ, T < syrScaled x₀ K₀ := by
        by_contra hnot
        push Not at hnot
        exact hnbdd ⟨T, by rintro _ ⟨K, rfl⟩; exact hnot K⟩
      rcases hex with ⟨K₀, hK₀⟩
      refine ⟨K₀, fun K hK => ?_⟩
      have hsc_gt : T < syrScaled x₀ K := lt_of_lt_of_le hK₀ (hmono hK)
      have hlog_gt : (M + (bitLen x₀ : ℝ)) * Real.log 2 < Real.log (syrScaled x₀ K) := by
        calc (M + (bitLen x₀ : ℝ)) * Real.log 2
            = Real.log T := by dsimp only [T]; rw [Real.log_exp]
          _ < Real.log (syrScaled x₀ K) := Real.log_lt_log (by dsimp only [T]; positivity) hsc_gt
      have hdiv_gt : M + (bitLen x₀ : ℝ) < Real.log (syrScaled x₀ K) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr hlog_gt
      have hlo := (hpart1 K).1
      linarith
    exact ⟨hiff, hdiv_top⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### 3.3 Honest Test-15 Wall on Wave 24C's `aperSeq` -/

private theorem aperSeq_even_square (m : ℕ) : aperSeq ((2 * m) * (2 * m)) = 1 := by
  unfold aperSeq
  have hsq : Nat.sqrt ((2 * m) * (2 * m)) = 2 * m := Nat.sqrt_eq (2 * m)
  simp [hsq]

/-- **Pillar 3.3 Flagship — Honest Test-15 Wall on `aperSeq` (`wave26b_honest_wall`):**
Explicitly proves that Wave 24C's sublinear-gap aperiodic shadow `aperSeq` evades single-block
`2^{L S(p)}` global-integrality caps:
1. `aperSeq` has NO `[1]`-run of length `4`: `∀ K, ¬ (∀ j < 4, aperSeq (K + j) = 1)`;
2. Every `[1, 2]`-run of length `L` starting at ANY `K` in `aperSeq` satisfies `L ≤ 2 * Nat.sqrt K + 2`;
3. Every `[2, 1]`-run of length `L` starting at ANY `K` in `aperSeq` satisfies `L ≤ 2 * Nat.sqrt K + 2`;
4. For ALL `K ≥ 6000` and EVERY `L ≤ 2 * Nat.sqrt K + 2`:
   - `1000 * L < 195 * K` (strictly below the `0.195 K` global-integrality linear threshold!), AND
   - `8 ^ L * 2 ^ (aperSum K) < 3 ^ K` (strictly below even the actual-`S_K` `aperSeq` growth ratio
     `3^K / 2^{aperSum K}`!). -/
theorem wave26b_honest_wall :
    (∀ K : ℕ, ¬ (∀ j : ℕ, j < 4 → aperSeq (K + j) = 1)) ∧
    (∀ K L : ℕ, (∀ j : ℕ, j < L → aperSeq (K + 2 * j) = 1 ∧ aperSeq (K + 2 * j + 1) = 2) →
      L ≤ 2 * Nat.sqrt K + 2) ∧
    (∀ K L : ℕ, (∀ j : ℕ, j < L → aperSeq (K + 2 * j) = 2 ∧ aperSeq (K + 2 * j + 1) = 1) →
      L ≤ 2 * Nat.sqrt K + 2) ∧
    (∀ K L : ℕ, 6000 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      1000 * L < 195 * K ∧ 8 ^ L * 2 ^ (aperSum K) < 3 ^ K) := by
  -- Part 1: No 4 consecutive `1`s in `aperSeq` (consecutive even integers cannot both be squares!)
  have hno_sq_diff_two : ∀ a b : ℕ, b * b = a * a + 2 → False := by
    intro a b h
    have hab : a + 1 ≤ b := by by_contra hle; push Not at hle; nlinarith
    have hsq_ge : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hab hab
    by_cases ha0 : a = 0
    · rw [ha0] at h
      have : b ≤ 1 ∨ 2 ≤ b := by omega
      rcases this with h1 | h2 <;> nlinarith
    · have ha1 : 1 ≤ a := by omega
      nlinarith
  have hno4 : ∀ K : ℕ, ¬ (∀ j : ℕ, j < 4 → aperSeq (K + j) = 1) := by
    intro K hall
    have hsq_of_even_one : ∀ n : ℕ, n % 2 = 0 → aperSeq n = 1 →
        Nat.sqrt n * Nat.sqrt n = n := by
      intro n hev h1
      unfold aperSeq at h1
      by_contra hne
      simp [hev, hne] at h1
    by_cases hKev : K % 2 = 0
    · have h1 := hsq_of_even_one K hKev (hall 0 (by decide))
      have h2 := hsq_of_even_one (K + 2) (by omega) (hall 2 (by decide))
      exact hno_sq_diff_two (Nat.sqrt K) (Nat.sqrt (K + 2)) (by omega)
    · have h1 := hsq_of_even_one (K + 1) (by omega) (hall 1 (by decide))
      have h2 := hsq_of_even_one (K + 3) (by omega) (hall 3 (by decide))
      exact hno_sq_diff_two (Nat.sqrt (K + 1)) (Nat.sqrt (K + 3)) (by omega)
  -- Helper for Parts 2 & 3: if an even index `t ≥ K` satisfies `aperSeq (t + 2*j) = 2` for `j < L`,
  -- then `L ≤ 2 * Nat.sqrt K + 2` because the next even square `(2 * (Nat.sqrt K / 2 + 1))^2` hits it!
  have heven_two_run_le : ∀ K t L : ℕ, t = K ∨ t = K + 1 →
      (∀ j : ℕ, j < L → aperSeq (t + 2 * j) = 2) → L ≤ 2 * Nat.sqrt K + 2 := by
    intro K t L ht hrun
    cases L with
    | zero => omega
    | succ L' =>
      have ht2 : aperSeq t = 2 := by simpa using hrun 0 (Nat.succ_pos L')
      have htev : t % 2 = 0 := by
        unfold aperSeq at ht2
        by_contra hne
        simp [hne] at ht2
      set m : ℕ := Nat.sqrt K / 2 + 1
      have h2m_gt : Nat.sqrt K < 2 * m := by dsimp only [m]; omega
      have h2m_le : 2 * m ≤ Nat.sqrt K + 2 := by dsimp only [m]; omega
      have hK_lt_sq : K < (2 * m) * (2 * m) := by
        have h1 : K < (Nat.sqrt K + 1) * (Nat.sqrt K + 1) := Nat.lt_succ_sqrt K
        have h2 : Nat.sqrt K + 1 ≤ 2 * m := by omega
        nlinarith
      have ht_le_sq : t ≤ (2 * m) * (2 * m) := by rcases ht with rfl | rfl <;> omega
      have hsq_ev : ((2 * m) * (2 * m)) % 2 = 0 := by
        rw [show (2 * m) * (2 * m) = 2 * (2 * m * m) by ring]; exact Nat.mul_mod_right 2 _
      set j0 : ℕ := ((2 * m) * (2 * m) - t) / 2
      have hj0_eq : t + 2 * j0 = (2 * m) * (2 * m) := by dsimp only [j0]; omega
      have hL_le_j0 : L' + 1 ≤ j0 := by
        by_contra hgt
        push Not at hgt
        have h2 := hrun j0 (by omega)
        rw [hj0_eq, aperSeq_even_square m] at h2
        omega
      have hsqrt_sq : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
      have hdiff_le : (2 * m) * (2 * m) - t ≤ 4 * Nat.sqrt K + 4 := by
        have h1 : (2 * m) * (2 * m) ≤ (Nat.sqrt K + 2) * (Nat.sqrt K + 2) := by nlinarith
        have hexp : (Nat.sqrt K + 2) * (Nat.sqrt K + 2) =
            Nat.sqrt K * Nat.sqrt K + 4 * Nat.sqrt K + 4 := by ring
        have h2 : Nat.sqrt K * Nat.sqrt K ≤ t := by rcases ht with rfl | rfl <;> omega
        omega
      dsimp only [j0] at hL_le_j0
      omega
  have h12 : ∀ K L : ℕ,
      (∀ j : ℕ, j < L → aperSeq (K + 2 * j) = 1 ∧ aperSeq (K + 2 * j + 1) = 2) →
      L ≤ 2 * Nat.sqrt K + 2 := by
    intro K L hrun
    refine heven_two_run_le K (K + 1) L (Or.inr rfl) fun j hj => ?_
    rw [show K + 1 + 2 * j = K + 2 * j + 1 by omega]
    exact (hrun j hj).2
  have h21 : ∀ K L : ℕ,
      (∀ j : ℕ, j < L → aperSeq (K + 2 * j) = 2 ∧ aperSeq (K + 2 * j + 1) = 1) →
      L ≤ 2 * Nat.sqrt K + 2 := by
    intro K L hrun
    exact heven_two_run_le K K L (Or.inl rfl) fun j hj => (hrun j hj).1
  -- Part 4: For ALL `K ≥ 6000` and `L ≤ 2 * Nat.sqrt K + 2`:
  -- `1000 * L < 195 * K` AND `8 ^ L * 2 ^ (aperSum K) < 3 ^ K`!
  have hbelow : ∀ K L : ℕ, 6000 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      1000 * L < 195 * K ∧ 8 ^ L * 2 ^ (aperSum K) < 3 ^ K := by
    intro K L hK hL
    set s := Nat.sqrt K
    have hs_sq : s * s ≤ K := Nat.sqrt_le K
    have hs_ge : 77 ≤ s := by
      have : 77 * 77 ≤ K := by omega
      exact (Nat.le_sqrt).mpr this
    have h72 : 72 * s + 84 ≤ K := by nlinarith
    have hlin195 : 1000 * L < 195 * K := by nlinarith
    -- From Wave 24C `wave24c_honest_wall`: `2 * aperSum K ≤ 3 * K + 1`
    have hdriftK : 2 * aperSum K ≤ 3 * K + 1 := by
      have h := wave24c_honest_wall.2.2.1 0 K
      simpa [aperSum] using h
    -- Pure-`ℕ` square comparison using `2 * 8^6 < 9^6` (`524288 < 531441`)!
    have h96 : 2 * 8 ^ 6 < 9 ^ 6 := by decide
    have h6L : 6 * L + 1 ≤ K / 6 := by omega
    have hsq_lt : (8 ^ L * 2 ^ aperSum K) ^ 2 < (3 ^ K) ^ 2 := by
      have hlhs : (8 ^ L * 2 ^ aperSum K) ^ 2 = 2 ^ (6 * L + 2 * aperSum K) := by
        calc (8 ^ L * 2 ^ aperSum K) ^ 2
            = ((2 ^ 3) ^ L) ^ 2 * (2 ^ aperSum K) ^ 2 := by rw [mul_pow]; norm_num
          _ = 2 ^ (6 * L) * 2 ^ (2 * aperSum K) := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 2 <;> ring
          _ = 2 ^ (6 * L + 2 * aperSum K) := by rw [← pow_add]
      have hmid : 2 ^ (6 * L + 2 * aperSum K) ≤ 2 ^ (K / 6) * 8 ^ K := by
        calc 2 ^ (6 * L + 2 * aperSum K)
            ≤ 2 ^ (6 * L + (3 * K + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ (6 * L + 1) * 2 ^ (3 * K) := by
              rw [show 6 * L + (3 * K + 1) = (6 * L + 1) + 3 * K by omega, pow_add]
          _ = 2 ^ (6 * L + 1) * 8 ^ K := by rw [pow_mul]; norm_num
          _ ≤ 2 ^ (K / 6) * 8 ^ K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h6L)
      have hrhs_gt : 2 ^ (K / 6) * 8 ^ K < 9 ^ K := by
        set q := K / 6
        set r := K % 6
        have hK_eq : K = 6 * q + r := by dsimp only [q, r]; omega
        have hq_pos : 0 < q := by dsimp only [q]; omega
        rw [hK_eq, pow_add, pow_add]
        have hq_lt : 2 ^ q * 8 ^ (6 * q) < 9 ^ (6 * q) := by
          calc 2 ^ q * 8 ^ (6 * q) = 2 ^ q * (8 ^ 6) ^ q := by rw [pow_mul]
            _ = (2 * 8 ^ 6) ^ q := by rw [← mul_pow]
            _ < (9 ^ 6) ^ q := Nat.pow_lt_pow_left h96 hq_pos.ne'
            _ = 9 ^ (6 * q) := by rw [← pow_mul]
        have hr_le : 8 ^ r ≤ 9 ^ r := Nat.pow_le_pow_left (by decide) r
        calc 2 ^ q * (8 ^ (6 * q) * 8 ^ r)
            = (2 ^ q * 8 ^ (6 * q)) * 8 ^ r := by ring
          _ < 9 ^ (6 * q) * 8 ^ r := Nat.mul_lt_mul_of_pos_right hq_lt (by positivity)
          _ ≤ 9 ^ (6 * q) * 9 ^ r := Nat.mul_le_mul_left _ hr_le
      have h3sq : (3 ^ K) ^ 2 = 9 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hlhs, h3sq]
      exact lt_of_le_of_lt hmid hrhs_gt
    have hlt : 8 ^ L * 2 ^ aperSum K < 3 ^ K := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_left hge 2
      omega
    exact ⟨hlin195, hlt⟩
  exact ⟨hno4, h12, h21, hbelow⟩

end Pillar3CarryCoupledMahlerAndHonestWall

end Collatz.Wave26.GlobalIntegralityAndCarryDivergence

/-! ## Complete Public-Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_euler_product_subexponential
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_slow_vs_exponential_dichotomy
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_poly_bounded_forces_critical_slope
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.syr_unconditional_growth_ceiling
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_expanding_block_run_lower_bound
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_periodic_run_linear_cap
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.slow_divergent_expanding_run_sublinear
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.wave26b_kills_linear_gap_aperiodic_shadows
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.syr_collatz_counts_and_bitLen_conservation
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.divergent_bitLen_msb_carry_and_mahler_coupling
#print axioms Collatz.Wave26.GlobalIntegralityAndCarryDivergence.wave26b_honest_wall
