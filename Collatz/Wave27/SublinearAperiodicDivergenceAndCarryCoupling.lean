import Collatz.Wave26.GlobalIntegralityAndCarryDivergence
import Collatz.Wave25.AperiodicReducedSubwordExclusions

/-!
# Wave 27B — Sublinear-Gap Aperiodic Divergence Obstructions, Aperiodic `gcd`-Reduced Integrality Locks & Sturmian MSB-Carry Window Rigidity

This module pushes Wave 25R's **Test 15 (Aperiodic Integrality Gate)** sharply past Wave 26B's
`0.196 K` linear-gap wall across three concrete pillars on frozen `Collatz.iter`:

## Pillar 1 — Orbit-Coupled `O(log K)` / `o(√K)` Run Caps (Killing `aperSeq` on Sub-Exponential Orbits) & `7×` Sharper Drift-Coupled Caps (Killing `denseGapSeq`)
- **`divergent_coupled_expanding_run_cap`:** Exact orbit-coupled expanding-block lock
  `2^(L * p.sum + 1) ∣ (D * x_K + C)` and
  `(L * p.sum : ℝ) + 1 ≤ log₂(x_K) + log₂(D + C)` using actual `x_K` rather than the crude `(3/2)^K` ceiling.
- **`poly_divergent_expanding_run_ologk`:** On EVERY odd orbit with polynomial growth
  `x_K ≤ C₀ · (K + 1)^d`, ANY expanding block run `p^L` at step `K` satisfies
  `L * p.sum + 1 ≤ d · log₂(K + 1) + log₂((D + C) · C₀) = O(log K)`; more generally, whenever
  `log(x_K) / √K → 0`, EVERY expanding block run collapses to `o(√K)`.
- **`aperSeq_impossible_for_subexponential_orbit`:** Proves exact `[1, 2]`-runs of length `4m + 1`
  at `K = 4m² + 1` in Wave 24C's `aperSeq`, and proves UNCONDITIONALLY that NO odd orbit with
  `log(x_K) / √K → 0` (in particular NO polynomial-growth orbit `x_K ≤ C₀ · (K + 1)^d`) can realize
  `aperSeq` from ANY shift `K₀`, nor can ANY polynomial-growth orbit admit infinitely many
  `Ω((log K)²)`-length runs of any expanding block `p`.
- **`divergent_drift_coupled_run_cap`:** Couples the orbit-coupled lock with Wave 26B's sub-exponential
  Euler-product law `log(syrScaled x₀ K) / K → 0`: whenever `lim inf S_K / K ≥ α` (`α ≤ log₂ 3`),
  eventually `L * p.sum ≤ (log₂ 3 - α + ε) * K`. At `α = 3 / 2`, this slashes the `[1, 2]` run cap
  nearly **`7×`**, from Wave 26B's `0.196 K` down to **`0.0284 K`** (`10000 * L ≤ 284 * K`).
- **`wave27b_kills_seven_times_denser_aperiodic_shadow`:** Constructs the explicit `1.1^m`-defect
  aperiodic Mahler shadow `denseGapSeq` (satisfying ALL five Wave 24C shadow axioms AND evading
  Wave 26B's `0.196 K` cap by nearly `4×`: all `[1, 2]`/`[2, 1]` runs satisfy `L ≤ K / 20 + 12`,
  `< 0.195 K` for all `K ≥ 100`), and proves UNCONDITIONALLY for EVERY odd `x₀` and EVERY shift `K₀`
  that NO integer orbit of frozen `Collatz.iter` can realize `denseGapSeq`.

## Pillar 2 — Extending Wave 25A's `g = gcd(|D(T)|, C(T))` Reduced-Subword Integrality Locks to Divergent Orbits (Killing Aperiodic Thue–Morse & `2^M` Complemented-Pair Runs)
- **`divergent_reduced_subword_integrality_lock`:** For ANY nonempty expanding valuation word
  `u : List ℕ` (`2^{u.sum} < 3^{u.length}`, `D = 3^{u.length} - 2^{u.sum}`, `C = patCarry u`) and
  ANY common divisor `g > 0` (`D = g * D₀`, `C = g * C₀`), proves
  `2^{u.sum} * (D₀ * x_{K + u.length} + C₀) = 3^{u.length} * (D₀ * x_K + C₀)`,
  `2^{u.sum + 1} ∣ (D₀ * x_K + C₀)`, and `2^{u.sum + 1} ≤ D₀ * x_K + C₀` (ZERO periodicity required!).
- **`valCompPairWord_geom_gcd_and_aperiodicity`:** For ANY two distinct same-signature expanding
  valuation blocks `A, B` (`k = A.length`, `s = A.sum`, `a = 2^s < 3^k = b`), proves `G_M ∣ gcd(D(T), C(T))`
  for ALL `2^M` strictly non-square complemented-pair valuation words `valCompPairWord A B ε` AND
  cube-free non-Sturmian Thue–Morse words `valThueMorseWord A B (n + 1)` (with non-powerness when
  `A.length = 2^t` and `M = 2^m`).
- **`divergent_aperiodic_compPair_and_thueMorse_cap`:** Proves the `ε`-independent lock
  `2^{2 M s} ≤ (D_A * x_K + C_max) * 3^{M k}`, yielding BOTH an unconditional linear cap
  `M * (2s - k log₂ 3) ≤ (log₂ 3 - 1 + ε) * K` across ALL odd orbits AND an **`O(log K)` cap** on
  polynomial-growth orbits, instantiated on `[1, 2]`/`[2, 1]` and `[1, 1, 2]`/`[2, 1, 1]`.

## Pillar 3 — Uniform `O(1)` Sturmian-Like MSB-Carry Window Rigidity, Binary-Carry Syndeticity, `3n - 1` Contrast & Honest Wall
- **`divergent_msb_carry_window_rigidity`:** On EVERY odd orbit with `c_∞ < ∞` (`Summable (syrTerm x₀)`),
  for EVERY starting step `K` and EVERY window length `L`,
  `|(M_{K + L} - M_K : ℝ) - L * (log₂ 3 - 1)| < W_0 ≤ ⌈log₂(c_∞)⌉ - bitLen x₀ + 2` uniformly!
- **`divergent_no_long_carry_sparse_or_carry_saturated_windows`:** On EVERY finite-`c_∞` divergent
  orbit, NO contiguous window of `L ≥ 2 * W_0` odd steps can avoid adjacent `1`-bits (`oddCarry x = 1`
  or `(x &&& (x / 2)) = 0`), NOR can MSB-carry steps persist for `L ≥ (5 / 2) * W_0` consecutive odd
  steps — proving simultaneous syndeticity of BOTH MSB-carry (`oddCarry ≥ 3`) and non-MSB-carry steps!
- **`wave27b_honest_wall`:** Proves (1) the exact `3n - 1` `5`-cycle contrast (`M_K^{(-)} = K / 2`,
  drifting linearly away from `K (log₂ 3 - 1)` at rate `-(log₂ 3 - 3/2) K → -∞`), and (2) that
  exponentially growing `aperSeq` realizations (`L ≤ 2 √K + 2`) STILL evade even the `7×`-sharper
  `0.0284 K` cap for all `K ≥ 5500` (`10000 * L < 283 * K`), cleanly isolating multi-defect `2`-adic
  coupling as the exact remaining Test-15 frontier.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave22.FunctionFieldCollatzAndCarryBarrier
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions (geomPow geomPow_mul_sub)
open Collatz.Wave25.AperiodicReducedSubwordExclusions
open Collatz.Wave26.GlobalIntegralityAndCarryDivergence
open Filter Topology

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section Helpers27b

private theorem twoVal_of_odd_27b {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_27b {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_27b {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_27b hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_27b hodd]
      simpa using hodd

private theorem syr_spec_27b (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_27b (Nat.succ_pos (3 * x))

private theorem syrOdd_add_27b (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (syr x)

private theorem syrOdd_succ_27b (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, syrIter, syrCIter] using syrOdd_add_27b x k 1

private theorem syrOdd_odd_27b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k % 2 = 1 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syr_spec_27b x).2

private theorem syrOdd_pos_27b {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    0 < syrOdd x k := by
  have := syrOdd_odd_27b hx k; omega

private theorem syrValSum_add_27b (x a b : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrOdd, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    change syrVal x + syrValSum (syr x) (a + b) =
      (syrVal x + syrValSum (syr x) a) + syrValSum (syrOdd (syr x) a) b
    rw [ih (syr x)]
    omega

private theorem syrValSum_succ_27b (x k : ℕ) :
    syrValSum x (k + 1) = syrValSum x k + syrVal (syrOdd x k) := by
  simpa [syrValSum, syrCValSum] using syrValSum_add_27b x k 1

private theorem three_pow_odd_27b (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem log_two_pos_27b : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem log2_three_gt_three_halves : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have h89 : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2 := by norm_num
  have hlog := Real.log_lt_log (by positivity) h89
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
  linarith

private theorem log2_three_lt_eight_fifths : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have h32 : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hlog := Real.log_lt_log (by positivity) h32
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
  linarith

private theorem three_pow_200_lt_two_pow_317_27b : (3 : ℕ) ^ 200 < 2 ^ 317 := by
  have h1 : (3 : ℕ) ^ 200 = (3 ^ 25) ^ 8 := by rw [← pow_mul]
  have h2 : (2 : ℕ) ^ 317 = 2 ^ 5 * (2 ^ 39) ^ 8 := by rw [← pow_mul, ← pow_add]
  rw [h1, h2]
  norm_num

private theorem log2_three_lt_317_200 : Real.log 3 / Real.log 2 < (317 / 200 : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have h32 : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by exact_mod_cast three_pow_200_lt_two_pow_317_27b
  have hlog := Real.log_lt_log (by positivity) h32
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]
  linarith

private theorem list_len_le_sum_of_pos_27b {p : List ℕ} (hp : ∀ a ∈ p, 1 ≤ a) :
    p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := hp a (by simp)
    have hr := ih (fun b hb => hp b (by simp [hb]))
    omega

private theorem patCarry_spec_27b (p : List ℕ) :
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
      rw [← ha]; exact (syr_spec_27b x).1
    have hiter : syrOdd x (rest.length + 1) = syrOdd (syr x) rest.length := rfl
    rw [List.sum_cons, List.length_cons, pow_add, hiter, mul_assoc, hih, mul_add,
        ← mul_assoc, mul_comm (2 ^ a) (3 ^ rest.length), mul_assoc, hstep, patCarry, pow_succ]
    ring

private theorem patCarry_append_27b (u v : List ℕ) :
    patCarry (u ++ v) = 3 ^ v.length * patCarry u + 2 ^ u.sum * patCarry v := by
  induction u with
  | nil => simp [patCarry]
  | cons a rest ih =>
    simp only [List.cons_append, List.length_append, List.sum_cons, patCarry, ih, pow_add]
    ring

private theorem patCarry_pos_and_odd_27b {p : List ℕ} (hne : p ≠ []) (hpos : ∀ a ∈ p, 1 ≤ a) :
    0 < patCarry p ∧ patCarry p % 2 = 1 := by
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have ha : 1 ≤ a := hpos a (by simp)
    unfold patCarry
    have h3pos : 0 < 3 ^ rest.length := Nat.pow_pos (by decide)
    have h3odd : 3 ^ rest.length % 2 = 1 := three_pow_odd_27b rest.length
    have h2ev : (2 ^ a * patCarry rest) % 2 = 0 := by
      rw [show a = (a - 1) + 1 by omega, pow_succ, mul_assoc]
      have : 2 ^ (a - 1) * (2 * patCarry rest) = 2 * (2 ^ (a - 1) * patCarry rest) := by ring
      rw [this]; exact Nat.mul_mod_right 2 _
    exact ⟨by omega, by omega⟩

private theorem tendsto_const_div_sqrt_zero_27b (c : ℝ) :
    Tendsto (fun K : ℕ => c / Real.sqrt (K : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((|c| / ε) ^ 2)
  refine ⟨N + 1, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsq_pos, div_lt_iff₀ hsq_pos]
  have h1 : (|c| / ε) ^ 2 < (K : ℝ) := by
    have : (N : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : N < K)
    linarith
  have h2 : |c| / ε < Real.sqrt (K : ℝ) := by
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg (|c| / ε)) h1
    rwa [Real.sqrt_sq (div_nonneg (abs_nonneg c) hε.le)] at hsq
  have h3 := (div_lt_iff₀ hε).mp h2
  linarith

private theorem tendsto_log_nat_add_one_div_sqrt_zero_27b :
    Tendsto (fun K : ℕ => Real.log ((K + 1 : ℕ) : ℝ) / Real.sqrt (K : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (8 / ε)
  set M : ℕ := M0 + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h4M_lt : (4 : ℝ) / (M : ℝ) < ε / 2 := by
    have hM_gt : 8 / ε < (M : ℝ) := by
      have : (M0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : M0 < M)
      linarith
    have h1 := (div_lt_iff₀ hε).mp hM_gt
    rw [div_lt_iff₀ hM_pos]; linarith
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp (tendsto_const_div_sqrt_zero_27b (2 * Real.log (M : ℝ))))
    (ε / 2) (by linarith)
  refine ⟨max K0 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK0' : K0 ≤ K := le_trans (le_max_left _ _) hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hsqKp1_pos : 0 < Real.sqrt ((K + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hKp1_pos
  have hlog_nn : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hsqK_pos.le)]
  have hlog_eq : Real.log ((K + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((K + 1 : ℕ) : ℝ)) := by
    have hsq : Real.sqrt ((K + 1 : ℕ) : ℝ) ^ 2 = ((K + 1 : ℕ) : ℝ) := Real.sq_sqrt hKp1_pos.le
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have hlog_ub : Real.log (Real.sqrt ((K + 1 : ℕ) : ℝ)) ≤
      Real.log (M : ℝ) + Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hsqKp1_pos hM_pos)
    rw [Real.log_div hsqKp1_pos.ne' hM_pos.ne'] at hsub
    linarith
  have hsq_le : Real.sqrt ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 4 * K)
    calc Real.sqrt ((K + 1 : ℕ) : ℝ)
        ≤ Real.sqrt (4 * (K : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt (K : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (K : ℝ) := by
          have : Real.sqrt (4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  have hdiv1 : 2 * Real.log (M : ℝ) / Real.sqrt (K : ℝ) < ε / 2 := by
    have hd := hK0 K hK0'
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hdiv2 : 2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ)) / Real.sqrt (K : ℝ) ≤ 4 / (M : ℝ) := by
    have hmul : 2 * Real.sqrt ((K + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (K : ℝ) := by linarith
    have h2 : 2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ)) / Real.sqrt (K : ℝ) =
        (2 * Real.sqrt ((K + 1 : ℕ) : ℝ)) / ((M : ℝ) * Real.sqrt (K : ℝ)) := by
      field_simp [hM_pos.ne', hsqK_pos.ne']
    rw [h2, div_le_div_iff₀ (mul_pos hM_pos hsqK_pos) hM_pos]
    nlinarith
  have hsplit : Real.log ((K + 1 : ℕ) : ℝ) / Real.sqrt (K : ℝ) ≤
      2 * Real.log (M : ℝ) / Real.sqrt (K : ℝ) +
        2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ)) / Real.sqrt (K : ℝ) := by
    rw [hlog_eq]
    have hle : 2 * Real.log (Real.sqrt ((K + 1 : ℕ) : ℝ)) ≤
        2 * Real.log (M : ℝ) + 2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ)) := by linarith
    calc (2 * Real.log (Real.sqrt ((K + 1 : ℕ) : ℝ))) / Real.sqrt (K : ℝ)
        ≤ (2 * Real.log (M : ℝ) + 2 * (Real.sqrt ((K + 1 : ℕ) : ℝ) / (M : ℝ))) / Real.sqrt (K : ℝ) :=
          div_le_div_of_nonneg_right hle hsqK_pos.le
      _ = _ := by ring
  linarith

private theorem tendsto_const_div_nat_zero_27b (c : ℝ) :
    Tendsto (fun K : ℕ => c / (K : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|c| / ε)
  refine ⟨N + 1, fun K hK => ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hKpos, div_lt_iff₀ hKpos]
  have hN_lt : |c| / ε < (K : ℝ) := by
    have : (N : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : N < K)
    linarith
  have := (div_lt_iff₀ hε).mp hN_lt
  linarith

private theorem tendsto_log_nat_add_one_div_zero_27b :
    Tendsto (fun K : ℕ => Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_log_nat_add_one_div_sqrt_zero_27b ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))) hKpos.le
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hsq_le : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
      have : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    have hlog_nn : 0 ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + 1))
    exact div_le_div_of_nonneg_left hlog_nn (Real.sqrt_pos.mpr (by linarith)) hsq_le

end Helpers27b

/-! ## Section 1: Pillar 1 — Orbit-Coupled `O(log K)` / `o(√K)` Caps, `aperSeq` Sub-Exponential Kill & `7×` Sharper Drift-Coupled Cap (`denseGapSeq`) -/

section Pillar1SublinearAndDriftCoupledCaps

/-- **Pillar 1.0 Flagship (`divergent_coupled_expanding_run_cap`):**
Direct orbit-coupled expanding-block lock using actual `x_K` (NOT the crude `(3/2)^K` ceiling!):
for EVERY odd `x₀`, EVERY `K L : ℕ`, and EVERY nonempty expanding block `p : List ℕ`
(`2 ^ p.sum < 3 ^ p.length`, `D := 3 ^ p.length - 2 ^ p.sum`, `C := patCarry p`),
`HasBlockRun x₀ K p L` forces:
1. `2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C)`,
2. `2 ^ (L * p.sum + 1) ≤ D * syrOdd x₀ K + C`,
3. `2 ^ (L * p.sum + 1) ≤ (D + C) * syrOdd x₀ K`,
4. `(L * p.sum : ℝ) + 1 ≤ Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2`! -/
theorem divergent_coupled_expanding_run_cap {x₀ K L : ℕ} (hx₀ : x₀ % 2 = 1)
    {p : List ℕ} (hp_ne : p ≠ []) (hp_pos : ∀ a ∈ p, 1 ≤ a) (hp_exp : 2 ^ p.sum < 3 ^ p.length)
    (hrun : HasBlockRun x₀ K p L) :
    let D := 3 ^ p.length - 2 ^ p.sum
    let C := patCarry p
    2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C) ∧
    2 ^ (L * p.sum + 1) ≤ D * syrOdd x₀ K + C ∧
    2 ^ (L * p.sum + 1) ≤ (D + C) * syrOdd x₀ K ∧
    (L * p.sum : ℝ) + 1 ≤
      Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 := by
  dsimp only
  set D := 3 ^ p.length - 2 ^ p.sum
  set C := patCarry p
  have hlb := divergent_expanding_block_run_lower_bound hx₀ hp_ne hp_pos hp_exp hrun
  have hdvd : 2 ^ (L * p.sum + 1) ∣ (D * syrOdd x₀ K + C) := hlb.2.2.1.1
  have hle1 : 2 ^ (L * p.sum + 1) ≤ D * syrOdd x₀ K + C := hlb.2.2.2.1.1
  have hxk_pos : 0 < syrOdd x₀ K := syrOdd_pos_27b hx₀ K
  have hDC_pos : 0 < D + C := by
    have hD := hlb.1.1; have hC := hlb.1.2; omega
  have hleDC : 2 ^ (L * p.sum + 1) ≤ (D + C) * syrOdd x₀ K := by
    have h1 : D * syrOdd x₀ K + C ≤ (D + C) * syrOdd x₀ K := by nlinarith
    exact le_trans hle1 h1
  have hlog : (L * p.sum : ℝ) + 1 ≤
      Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 := by
    have hR : (2 : ℝ) ^ (L * p.sum + 1) ≤ ((D + C : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) := by
      exact_mod_cast hleDC
    have hDC_R : (0 : ℝ) < ((D + C : ℕ) : ℝ) := by exact_mod_cast hDC_pos
    have hxk_R : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast hxk_pos
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
    have hl := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_mul hDC_R.ne' hxk_R.ne', Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hl
    have hdiv := div_le_div_of_nonneg_right hl hlog2_pos.le
    rw [mul_div_cancel_right₀ _ hlog2_pos.ne', add_div] at hdiv
    linarith
  exact ⟨hdvd, hle1, hleDC, hlog⟩

/-- **Pillar 1A Flagship (`poly_divergent_expanding_run_ologk`):**
1. **Explicit `O(log K)` Polynomial Cap:** On EVERY odd orbit with polynomial growth ceiling
   `∀ K, syrOdd x₀ K ≤ C₀ * (K + 1)^d` (`0 < C₀`), ANY expanding block run `p^L` at step `K` satisfies
   `(L * p.sum : ℝ) + 1 ≤ d * (Real.log (K + 1) / Real.log 2) + Real.log ((D + C) * C₀) / Real.log 2`,
   AND `Tendsto (fun K => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt K) atTop (nhds 0)`;
2. **Universal `o(√K)` Cap on `2^{o(√K)}`-Growth Orbits:** Whenever
   `Tendsto (fun K => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt K) atTop (nhds 0)`, EVERY expanding block
   `p` satisfies `∀ ε > 0, ∃ K₁, ∀ K ≥ K₁, HasBlockRun x₀ K p L → (L * p.sum : ℝ) ≤ ε * Real.sqrt K`! -/
theorem poly_divergent_expanding_run_ologk {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    (∀ (C₀ : ℝ) (d : ℕ), 0 < C₀ →
      (∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
      (∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
        ∀ K L : ℕ, HasBlockRun x₀ K p L →
          (L * p.sum : ℝ) + 1 ≤
            (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
              Real.log ((((3 ^ p.length - 2 ^ p.sum) + patCarry p : ℕ) : ℝ) * C₀) / Real.log 2) ∧
      Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ)) atTop (nhds 0)) ∧
    (Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ)) atTop (nhds 0) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
          (L * p.sum : ℝ) ≤ ε * Real.sqrt (K : ℝ)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  constructor
  · intro C₀ d hC₀ hpoly
    refine ⟨?_, ?_⟩
    · intro p hp_ne hp_pos hp_exp K L hrun
      set D := 3 ^ p.length - 2 ^ p.sum
      set C := patCarry p
      have hcap := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.2.2
      have hD_pos : 0 < D := by dsimp only [D]; omega
      have hC_pos : 0 < C := (patCarry_pos_and_odd_27b hp_ne hp_pos).1
      have hDC_pos : (0 : ℝ) < ((D + C : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + C)
      have hxk_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_27b hx₀ K
      have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ d := by positivity
      have hlog_xk : Real.log (syrOdd x₀ K : ℝ) ≤
          Real.log C₀ + (d : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hxk_pos (hpoly K)
        rw [Real.log_mul hC₀.ne' hKp1_pos.ne', Real.log_pow] at h1
        exact h1
      have hlog_mul : Real.log (((D + C : ℕ) : ℝ) * C₀) =
          Real.log ((D + C : ℕ) : ℝ) + Real.log C₀ :=
        Real.log_mul hDC_pos.ne' hC₀.ne'
      have hdiv_le : Real.log (syrOdd x₀ K : ℝ) / Real.log 2 ≤
          Real.log C₀ / Real.log 2 + (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) := by
        have := div_le_div_of_nonneg_right hlog_xk hlog2_pos.le
        rw [add_div, mul_div_assoc] at this
        exact this
      rw [hlog_mul, add_div]
      linarith
    · have hub : Tendsto (fun K : ℕ =>
          Real.log C₀ / Real.sqrt (K : ℝ) +
            (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.sqrt (K : ℝ)))
          atTop (nhds (0 + (d : ℝ) * 0)) :=
        (tendsto_const_div_sqrt_zero_27b (Real.log C₀)).add
          (tendsto_log_nat_add_one_div_sqrt_zero_27b.const_mul (d : ℝ))
      simp only [mul_zero, add_zero] at hub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
        have hge1 : (1 : ℝ) ≤ (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_27b hx₀ K
        exact div_nonneg (Real.log_nonneg hge1) hsq_pos.le
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
        have hxk_pos : (0 : ℝ) < (syrOdd x₀ K : ℝ) := by exact_mod_cast syrOdd_pos_27b hx₀ K
        have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ d := by positivity
        have hl := Real.log_le_log hxk_pos (hpoly K)
        rw [Real.log_mul hC₀.ne' hKp1_pos.ne', Real.log_pow] at hl
        have hdiv := div_le_div_of_nonneg_right hl hsq_pos.le
        rw [add_div, mul_div_assoc] at hdiv
        exact hdiv
  · intro hsub p hp_ne hp_pos hp_exp ε hε
    set D := 3 ^ p.length - 2 ^ p.sum
    set C := patCarry p
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hC_pos : 0 < C := (patCarry_pos_and_odd_27b hp_ne hp_pos).1
    obtain ⟨Ka, hKa⟩ := (Metric.tendsto_atTop.mp (hsub.div_const (Real.log 2))) (ε / 2) (by linarith)
    obtain ⟨Kb, hKb⟩ := (Metric.tendsto_atTop.mp
      (tendsto_const_div_sqrt_zero_27b (Real.log ((D + C : ℕ) : ℝ) / Real.log 2))) (ε / 2) (by linarith)
    refine ⟨max (max Ka Kb) 1, fun K L hK hrun => ?_⟩
    have hK_a : Ka ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
    have hK_b : Kb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
    have hK_1 : 1 ≤ K := le_trans (le_max_right _ _) hK
    have hsq_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
    have hcap := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.2.2
    have h1 : Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ) / Real.log 2 < ε / 2 := by
      have hd := hKa K hK_a
      rw [zero_div, Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have h2 : (Real.log ((D + C : ℕ) : ℝ) / Real.log 2) / Real.sqrt (K : ℝ) < ε / 2 := by
      have hd := hKb K hK_b
      rw [Real.dist_eq, sub_zero] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have hdiv_cap : (L * p.sum : ℝ) / Real.sqrt (K : ℝ) ≤
        (Real.log (syrOdd x₀ K : ℝ) / Real.log 2) / Real.sqrt (K : ℝ) +
          (Real.log ((D + C : ℕ) : ℝ) / Real.log 2) / Real.sqrt (K : ℝ) := by
      have hle : (L * p.sum : ℝ) ≤
          Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 := by
        linarith
      calc (L * p.sum : ℝ) / Real.sqrt (K : ℝ)
          ≤ (Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2) /
              Real.sqrt (K : ℝ) := div_le_div_of_nonneg_right hle hsq_pos.le
        _ = _ := by ring
    have hswap : (Real.log (syrOdd x₀ K : ℝ) / Real.log 2) / Real.sqrt (K : ℝ) =
        Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ) / Real.log 2 := by ring
    rw [hswap] at hdiv_cap
    have hlt : (L * p.sum : ℝ) / Real.sqrt (K : ℝ) ≤ ε := by linarith
    exact (div_le_iff₀ hsq_pos).mp hlt

/-- **Pillar 1A Kill of `aperSeq` & Super-Logarithmic Shadows (`aperSeq_impossible_for_subexponential_orbit`):**
1. Exact `[1, 2]`-run witness in Wave 24C's `aperSeq`: for every `m ≥ 1`, `4 * m + 1` consecutive
   `[1, 2]` blocks start at `4 * m * m + 1`;
2. **Complete `2^{o(√K)}` Kill of `aperSeq`:** NO odd orbit `x₀` satisfying
   `Tendsto (fun K => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt K) atTop (nhds 0)` can EVER realize
   `aperSeq` from ANY shift `K₀`;
3. **Complete Polynomial-Growth Kill of `aperSeq`:** NO polynomial-growth odd orbit
   (`syrOdd x₀ K ≤ C₀ * (K + 1)^d`) can EVER realize `aperSeq` from ANY shift `K₀`;
4. **General `O((log K)²)`-Gap Shadow Kill on Polynomial Orbits:** NO polynomial-growth odd orbit
   can admit infinitely many runs `HasBlockRun x₀ K p L` of length `L ≥ c * (Real.log (K + 1)) ^ 2`
   (`c > 0`) for ANY expanding block `p`! -/
theorem aperSeq_impossible_for_subexponential_orbit :
    (∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, j < 4 * m + 1 →
      aperSeq (4 * m * m + 1 + 2 * j) = 1 ∧ aperSeq (4 * m * m + 1 + 2 * j + 1) = 2) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ)) atTop (nhds 0) →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k)) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ d : ℕ, ∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k)) ∧
    (∀ x₀ : ℕ, x₀ % 2 = 1 →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ d : ℕ, ∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ c : ℝ, 0 < c →
      ¬ (∀ N : ℕ, ∃ K L : ℕ, N ≤ K ∧ HasBlockRun x₀ K p L ∧
          c * (Real.log ((K + 1 : ℕ) : ℝ)) ^ 2 ≤ (L : ℝ))) := by
  -- Part 1: Exact `[1, 2]`-run of length `4*m + 1` in `aperSeq` starting at `4*m*m + 1`
  have hrun_aper : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, j < 4 * m + 1 →
      aperSeq (4 * m * m + 1 + 2 * j) = 1 ∧ aperSeq (4 * m * m + 1 + 2 * j + 1) = 2 := by
    intro m hm j hj
    have hm2 : (4 * m * m) % 2 = 0 := by
      rw [show 4 * m * m = 2 * (2 * m * m) by ring]; exact Nat.mul_mod_right 2 _
    refine ⟨?_, ?_⟩
    · unfold aperSeq
      have hodd : (4 * m * m + 1 + 2 * j) % 2 ≠ 0 := by omega
      simp only [hodd, false_and, ↓reduceIte]
    · set n := 4 * m * m + 1 + 2 * j + 1
      have hev : n % 2 = 0 := by dsimp only [n]; omega
      have hsq_ne : Nat.sqrt n * Nat.sqrt n ≠ n := by
        intro hsq
        set s := Nat.sqrt n
        have hlo : 2 * m < s := by
          by_contra hle; push Not at hle
          have : s * s ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hle hle
          dsimp only [n] at hsq; nlinarith
        have hhi : s < 2 * m + 2 := by
          by_contra hle; push Not at hle
          have : (2 * m + 2) * (2 * m + 2) ≤ s * s := Nat.mul_le_mul hle hle
          dsimp only [n] at hsq; nlinarith
        have hs_eq : s = 2 * m + 1 := by omega
        rw [hs_eq] at hsq
        have hodd_sq : ((2 * m + 1) * (2 * m + 1)) % 2 = 1 := by
          rw [Nat.mul_mod, show (2 * m + 1) % 2 = 1 by omega]
        omega
      unfold aperSeq
      simp [hev, hsq_ne]
  -- Part 2: Kill `aperSeq` on ANY `2^{o(√K)}` orbit
  have hkill_sub : ∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      Tendsto (fun K : ℕ => Real.log (syrOdd x₀ K : ℝ) / Real.sqrt (K : ℝ)) atTop (nhds 0) →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k) := by
    intro x₀ K₀ hx₀ hsub hmatch
    obtain ⟨K₁, hK₁⟩ := (poly_divergent_expanding_run_ologk hx₀).2 hsub [1, 2]
      (by decide) (by simp) (by decide) 1 (by norm_num)
    set m := K₀ + K₁ + 2
    set K := K₀ + (4 * m * m + 1)
    set L := 4 * m + 1
    have hK_ge : K₁ ≤ K := by dsimp only [K, m]; nlinarith
    have hrun : HasBlockRun x₀ K [1, 2] L := by
      intro j hj
      have ha := hrun_aper m (by dsimp only [m]; omega) j hj
      have hv0 : syrVal (syrOdd x₀ (K + j * 2)) = 1 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * j)
        rw [show K₀ + (4 * m * m + 1 + 2 * j) = K + j * 2 by dsimp only [K]; omega] at h1
        rw [h1, ha.1]
      have hv1 : syrVal (syr (syrOdd x₀ (K + j * 2))) = 2 := by
        have h1 := hmatch (4 * m * m + 1 + 2 * j + 1)
        have h2 : syrOdd x₀ (K₀ + (4 * m * m + 1 + 2 * j + 1)) = syr (syrOdd x₀ (K + j * 2)) := by
          rw [show K₀ + (4 * m * m + 1 + 2 * j + 1) = (K + j * 2) + 1 by dsimp only [K]; omega]
          exact syrOdd_succ_27b x₀ (K + j * 2)
        rw [h2] at h1
        rw [h1, ha.2]
      change syrValVec (syrOdd x₀ (K + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    have hcap := hK₁ K L hK_ge hrun
    have hsum3 : (([1, 2] : List ℕ).sum : ℝ) = 3 := by norm_num
    rw [hsum3, one_mul] at hcap
    -- Compare `3 * L = 12 * m + 3` against `Real.sqrt K`: `K ≤ 9 * m * m` ⇒ `Real.sqrt K ≤ 3 * m`!
    have hK_le : (K : ℝ) ≤ (3 * (m : ℝ)) ^ 2 := by
      have hnat : K ≤ 9 * m * m := by dsimp only [K, m]; nlinarith
      have hR : (K : ℝ) ≤ (9 * m * m : ℕ) := by exact_mod_cast hnat
      push_cast at hR
      linarith
    have hsq_le : Real.sqrt (K : ℝ) ≤ 3 * (m : ℝ) := by
      calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((3 * (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hK_le
        _ = 3 * (m : ℝ) := Real.sqrt_sq (by positivity)
    have hL_eq : (L : ℝ) = 4 * (m : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    linarith
  -- Part 3: Kill `aperSeq` on ANY polynomial-growth orbit
  have hkill_poly : ∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ d : ℕ, ∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = aperSeq k) := by
    rintro x₀ K₀ hx₀ ⟨C₀, hC₀, d, hpoly⟩
    exact hkill_sub x₀ K₀ hx₀ ((poly_divergent_expanding_run_ologk hx₀).1 C₀ d hC₀ hpoly).2
  -- Part 4: Kill ANY `Ω((log K)^2)`-run shadow on polynomial-growth orbits
  have hkill_log2 : ∀ x₀ : ℕ, x₀ % 2 = 1 →
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ d : ℕ, ∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ c : ℝ, 0 < c →
      ¬ (∀ N : ℕ, ∃ K L : ℕ, N ≤ K ∧ HasBlockRun x₀ K p L ∧
          c * (Real.log ((K + 1 : ℕ) : ℝ)) ^ 2 ≤ (L : ℝ)) := by
    rintro x₀ hx₀ ⟨C₀, hC₀, d, hpoly⟩ p hp_ne hp_pos hp_exp c hc hinf
    have hcap_all := ((poly_divergent_expanding_run_ologk hx₀).1 C₀ d hC₀ hpoly).1 p hp_ne hp_pos hp_exp
    have hp_sum_ge : 1 ≤ p.sum := by
      have h1 := list_len_le_sum_of_pos_27b hp_pos
      have h2 : 1 ≤ p.length := List.length_pos_iff.mpr hp_ne
      omega
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
    set B : ℝ := |Real.log ((((3 ^ p.length - 2 ^ p.sum) + patCarry p : ℕ) : ℝ) * C₀) / Real.log 2|
    set T : ℝ := ((d : ℝ) / Real.log 2 + B + 2) / c + 2
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp T)
    obtain ⟨K, L, hKN, hrun, hL⟩ := hinf N
    have hcap := hcap_all K L hrun
    have hL_le : (L : ℝ) ≤ (L : ℝ) * (p.sum : ℝ) := by
      have hps : (1 : ℝ) ≤ (p.sum : ℝ) := by exact_mod_cast hp_sum_ge
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hexp_lt : Real.exp T < ((K + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKN
      push_cast; linarith
    have hT_lt_log : T < Real.log ((K + 1 : ℕ) : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos T) hexp_lt
      rwa [Real.log_exp] at this
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
      have hB_nn : 0 ≤ B := abs_nonneg _
      have hT_gt2 : 2 < T := by
        dsimp only [T]
        have : 0 < ((d : ℝ) / Real.log 2 + B + 2) / c := by positivity
        linarith
      linarith
    have hB_ge : Real.log ((((3 ^ p.length - 2 ^ p.sum) + patCarry p : ℕ) : ℝ) * C₀) / Real.log 2 ≤ B :=
      le_abs_self _
    have hupper : (L : ℝ) ≤ ((d : ℝ) / Real.log 2 + B) * Real.log ((K + 1 : ℕ) : ℝ) := by
      have h1 : (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) =
          ((d : ℝ) / Real.log 2) * Real.log ((K + 1 : ℕ) : ℝ) := by ring
      have h2 : B ≤ B * Real.log ((K + 1 : ℕ) : ℝ) := by nlinarith [abs_nonneg (Real.log ((((3 ^ p.length - 2 ^ p.sum) + patCarry p : ℕ) : ℝ) * C₀) / Real.log 2)]
      linarith
    have hlower : ((d : ℝ) / Real.log 2 + B + 2) * Real.log ((K + 1 : ℕ) : ℝ) <
        c * (Real.log ((K + 1 : ℕ) : ℝ)) ^ 2 := by
      have hcT : (d : ℝ) / Real.log 2 + B + 2 < c * Real.log ((K + 1 : ℕ) : ℝ) := by
        have h1 : ((d : ℝ) / Real.log 2 + B + 2) / c < Real.log ((K + 1 : ℕ) : ℝ) := by
          dsimp only [T] at hT_lt_log; linarith
        have h2 := (div_lt_iff₀ hc).mp h1
        linarith
      nlinarith
    linarith
  exact ⟨hrun_aper, hkill_sub, hkill_poly, hkill_log2⟩

/-- **Pillar 1B Flagship — `7×` Sharper Drift-Coupled Linear Run Cap (`divergent_drift_coupled_run_cap`):**
For EVERY odd `x₀` (`x₀ % 2 = 1`, divergent OR bounded!) and EVERY drift floor `α ≤ log₂ 3` with
`lim inf S_K / K ≥ α` (`∀ η > 0, ∃ K₀, ∀ K ≥ K₀, α - η ≤ S_K / K`):
1. **General Expanding Block `p`:** For EVERY `ε > 0`, eventually
   `(L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - α + ε) * K`;
2. **`7×` Sharper `[1, 2]` Cap at `α = 3 / 2`:** Eventually **`10000 * L ≤ 284 * K`** (`0.0284 K`,
   slashing Wave 26B's `0.196 K` cap by `6.90×`!);
3. **Sharper `[1]` Cap at `α = 3 / 2`:** Eventually **`10000 * L ≤ 852 * K`** (`0.0852 K`)! -/
theorem divergent_drift_coupled_run_cap {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    (∀ α : ℝ, α ≤ Real.log 3 / Real.log 2 →
      (∀ η : ℝ, 0 < η → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → α - η ≤ (syrValSum x₀ K : ℝ) / (K : ℝ)) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - α + ε) * (K : ℝ)) ∧
    ((∀ η : ℝ, 0 < η → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (3 / 2 : ℝ) - η ≤ (syrValSum x₀ K : ℝ) / (K : ℝ)) →
      (∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1, 2] L → 10000 * L ≤ 284 * K) ∧
      (∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K [1] L → 10000 * L ≤ 852 * K)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have hgen : ∀ α : ℝ, α ≤ Real.log 3 / Real.log 2 →
      (∀ η : ℝ, 0 < η → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → α - η ≤ (syrValSum x₀ K : ℝ) / (K : ℝ)) →
      ∀ (p : List ℕ), p ≠ [] → (∀ a ∈ p, 1 ≤ a) → 2 ^ p.sum < 3 ^ p.length →
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K L : ℕ, K₁ ≤ K → HasBlockRun x₀ K p L →
        (L * p.sum : ℝ) ≤ (Real.log 3 / Real.log 2 - α + ε) * (K : ℝ) := by
    intro α hα hliminf p hp_ne hp_pos hp_exp ε hε
    set D := 3 ^ p.length - 2 ^ p.sum
    set C := patCarry p
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hC_pos : 0 < C := (patCarry_pos_and_odd_27b hp_ne hp_pos).1
    by_cases hdiv : IsDivergentOrbit x₀
    · have hsub := divergent_euler_product_subexponential hx₀ hdiv
      have htend_sc : Tendsto (fun K : ℕ => Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2))
          atTop (nhds 0) := by
        have h1 := hsub.2.2.div_const (Real.log 2)
        rw [zero_div] at h1
        exact h1.congr fun K => by rw [div_div]
      obtain ⟨Ka, hKa⟩ := hliminf (ε / 3) (by linarith)
      obtain ⟨Kb, hKb⟩ := (Metric.tendsto_atTop.mp htend_sc) (ε / 3) (by linarith)
      obtain ⟨Kc, hKc⟩ := (Metric.tendsto_atTop.mp
        (tendsto_const_div_nat_zero_27b (Real.log ((D + C : ℕ) : ℝ) / Real.log 2))) (ε / 3) (by linarith)
      refine ⟨max (max (max Ka Kb) Kc) 1, fun K L hK hrun => ?_⟩
      have hK_a : Ka ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK))
      have hK_b : Kb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK))
      have hK_c : Kc ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
      have hK_1 : 1 ≤ K := le_trans (le_max_right _ _) hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hcap := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.2.2
      have hid := hsub.1 K hK_1
      have h1 : α - ε / 3 ≤ (syrValSum x₀ K : ℝ) / (K : ℝ) := hKa K hK_a
      have h2 : Real.log (syrScaled x₀ K) / ((K : ℝ) * Real.log 2) < ε / 3 := by
        have hd := hKb K hK_b
        rw [Real.dist_eq, sub_zero] at hd
        exact lt_of_le_of_lt (le_abs_self _) hd
      have h3 : (Real.log ((D + C : ℕ) : ℝ) / Real.log 2) / (K : ℝ) < ε / 3 := by
        have hd := hKc K hK_c
        rw [Real.dist_eq, sub_zero] at hd
        exact lt_of_le_of_lt (le_abs_self _) hd
      have hlog_xk_div : Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) <
          Real.log 3 / Real.log 2 - α + 2 * (ε / 3) := by linarith
      have hdiv_cap : (L * p.sum : ℝ) / (K : ℝ) ≤
          Real.log (syrOdd x₀ K : ℝ) / ((K : ℝ) * Real.log 2) +
            (Real.log ((D + C : ℕ) : ℝ) / Real.log 2) / (K : ℝ) := by
        have hle : (L * p.sum : ℝ) ≤
            Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2 := by
          linarith
        calc (L * p.sum : ℝ) / (K : ℝ)
            ≤ (Real.log (syrOdd x₀ K : ℝ) / Real.log 2 + Real.log ((D + C : ℕ) : ℝ) / Real.log 2) / (K : ℝ) :=
              div_le_div_of_nonneg_right hle hKpos.le
          _ = _ := by field_simp [hKpos.ne', hlog2_pos.ne']
      have hfin : (L * p.sum : ℝ) / (K : ℝ) ≤ Real.log 3 / Real.log 2 - α + ε := by linarith
      exact (div_le_iff₀ hKpos).mp hfin
    · -- Bounded orbit (`¬ IsDivergentOrbit x₀`): `syrOdd x₀ K ≤ B` for ALL `K`, so `L * p.sum = O(1)`!
      unfold IsDivergentOrbit at hdiv
      push Not at hdiv
      rcases hdiv with ⟨B, hB⟩
      have hxk_le : ∀ K : ℕ, syrOdd x₀ K ≤ B := by
        intro K
        have hanch := (syracuse_affine_identity hx₀ K).2.2
        change syrIter K x₀ ≤ B
        rw [hanch]
        exact hB (syrValSum x₀ K + K)
      set M : ℝ := Real.log (((D + C : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ)) / Real.log 2
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (|M| / ε)
      refine ⟨max K₁ 1, fun K L hK hrun => ?_⟩
      have hKpos : (0 : ℝ) < (K : ℝ) := by
        have : 1 ≤ K := le_trans (le_max_right _ _) hK
        exact_mod_cast (by omega : 0 < K)
      have hleDC := (divergent_coupled_expanding_run_cap hx₀ hp_ne hp_pos hp_exp hrun).2.2.1
      have hbound_nat : 2 ^ (L * p.sum + 1) ≤ (D + C) * (B + 1) :=
        le_trans hleDC (Nat.mul_le_mul_left _ (by have := hxk_le K; omega))
      have hboundR : (2 : ℝ) ^ (L * p.sum + 1) ≤ ((D + C : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) := by
        exact_mod_cast hbound_nat
      have hl := Real.log_le_log (by positivity) hboundR
      rw [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hl
      have hdiv := div_le_div_of_nonneg_right hl hlog2_pos.le
      rw [mul_div_cancel_right₀ _ hlog2_pos.ne'] at hdiv
      have hLM : (L * p.sum : ℝ) ≤ M := by dsimp only [M]; linarith
      have hM_lt : |M| < ε * (K : ℝ) := by
        have h1 : |M| / ε < (K : ℝ) := by
          have : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
          linarith
        have := (div_lt_iff₀ hε).mp h1
        linarith
      have hle_abs : M ≤ |M| := le_abs_self M
      have hnonneg : 0 ≤ (Real.log 3 / Real.log 2 - α) * (K : ℝ) :=
        mul_nonneg (by linarith) hKpos.le
      linarith
  refine ⟨hgen, fun hlim32 => ⟨?_, ?_⟩⟩
  · -- `[1, 2]` cap at `α = 3/2`: `3 * L ≤ (log₂ 3 - 3/2 + 0.0002) * K < 0.0852 * K` ⇒ `10000 * L ≤ 284 * K`
    have hα : (3 / 2 : ℝ) ≤ Real.log 3 / Real.log 2 := log2_three_gt_three_halves.le
    obtain ⟨K₁, hK₁⟩ := hgen (3 / 2) hα hlim32 [1, 2] (by decide) (by simp) (by decide) (1 / 5000) (by norm_num)
    refine ⟨K₁, fun K L hK hrun => ?_⟩
    have hcap := hK₁ K L hK hrun
    have hsum3 : (([1, 2] : List ℕ).sum : ℝ) = 3 := by norm_num
    rw [hsum3] at hcap
    have h317 := log2_three_lt_317_200
    have hR : (10000 : ℝ) * (L : ℝ) ≤ (284 : ℝ) * (K : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    exact_mod_cast hR
  · -- `[1]` cap at `α = 3/2`: `L ≤ (log₂ 3 - 3/2 + 0.0002) * K < 0.0852 * K` ⇒ `10000 * L ≤ 852 * K`
    have hα : (3 / 2 : ℝ) ≤ Real.log 3 / Real.log 2 := log2_three_gt_three_halves.le
    obtain ⟨K₁, hK₁⟩ := hgen (3 / 2) hα hlim32 [1] (by decide) (by simp) (by decide) (1 / 5000) (by norm_num)
    refine ⟨K₁, fun K L hK hrun => ?_⟩
    have hcap := hK₁ K L hK hrun
    have hsum1 : (([1] : List ℕ).sum : ℝ) = 1 := by norm_num
    rw [hsum1, mul_one] at hcap
    have h317 := log2_three_lt_317_200
    have hR : (10000 : ℝ) * (L : ℝ) ≤ (852 : ℝ) * (K : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    exact_mod_cast hR

/-! ### 1.3 Explicit `7×` Denser Aperiodic Shadow `denseGapSeq` (Evades Wave 26B's `0.196 K` Cap, Killed by Wave 27B's `0.0284 K` Cap!) -/

/-- Exact integer geometric-`1.1` defect sequence:
`denseDefect 0 = 20`, `denseDefect (m + 1) = denseDefect m + 2 * (denseDefect m / 20 + 1)`.
Every `denseDefect m` is even, strictly increasing, with `10 * d_{m+1} ≥ 11 * d_m + 1` and
gaps `d_{m+1} - d_m ∈ (0.1 d_m, 0.1 d_m + 2]` (`L / K ≈ 0.05 ∈ (0.0284, 0.195)`). -/
def denseDefect : ℕ → ℕ
  | 0 => 20
  | m + 1 => denseDefect m + 2 * (denseDefect m / 20 + 1)

/-- Decidable membership predicate for `range denseDefect` (exact since `m < denseDefect m`). -/
def isDenseDefect (k : ℕ) : Bool :=
  (List.range (k + 1)).any (fun m => denseDefect m == k)

/-- Concrete `7×`-denser aperiodic Mahler-`3/2` shadow sequence:
`2` on even non-defects, `1` on odd indices and `denseDefect m`. -/
def denseGapSeq (k : ℕ) : ℕ :=
  if k % 2 = 0 ∧ ¬ isDenseDefect k then 2 else 1

/-- Partial sum of `denseGapSeq`. -/
def denseGapSum (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, denseGapSeq j

/-- Formal Mahler-`3/2` shadow tail of `denseGapSeq`. -/
noncomputable def denseGapTail (K : ℕ) : ℝ :=
  ∑' r : ℕ, (2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K) / (3 : ℝ) ^ (r + 1)

private theorem denseDefect_even (m : ℕ) : denseDefect m % 2 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => unfold denseDefect; omega

private theorem denseDefect_ge_linear (m : ℕ) : 20 + 2 * m ≤ denseDefect m := by
  induction m with
  | zero => simp [denseDefect]
  | succ m ih => unfold denseDefect; omega

private theorem denseDefect_strictMono : StrictMono denseDefect := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  change denseDefect m < denseDefect m + 2 * (denseDefect m / 20 + 1)
  omega

private theorem denseDefect_step_bounds (m : ℕ) :
    10 * denseDefect (m + 1) ≥ 11 * denseDefect m + 1 ∧
    denseDefect (m + 1) - denseDefect m = 2 * (denseDefect m / 20 + 1) := by
  change 10 * (denseDefect m + 2 * (denseDefect m / 20 + 1)) ≥ 11 * denseDefect m + 1 ∧
    denseDefect m + 2 * (denseDefect m / 20 + 1) - denseDefect m = 2 * (denseDefect m / 20 + 1)
  omega

private theorem denseDefect_double_eight (m : ℕ) :
    2 * denseDefect m ≤ denseDefect (m + 8) := by
  have hstep : ∀ n : ℕ, 11 * denseDefect n ≤ 10 * denseDefect (n + 1) := fun n => by
    have := (denseDefect_step_bounds n).1; omega
  have h1 := hstep m
  have h2 := hstep (m + 1)
  have h3 := hstep (m + 2)
  have h4 := hstep (m + 3)
  have h5 := hstep (m + 4)
  have h6 := hstep (m + 5)
  have h7 := hstep (m + 6)
  have h8 := hstep (m + 7)
  have hpow : 11 ^ 8 * denseDefect m ≤ 10 ^ 8 * denseDefect (m + 8) := by
    calc 11 ^ 8 * denseDefect m
        = 11 ^ 7 * (11 * denseDefect m) := by ring
      _ ≤ 11 ^ 7 * (10 * denseDefect (m + 1)) := Nat.mul_le_mul_left _ h1
      _ = 10 * 11 ^ 6 * (11 * denseDefect (m + 1)) := by ring
      _ ≤ 10 * 11 ^ 6 * (10 * denseDefect (m + 2)) := Nat.mul_le_mul_left _ h2
      _ = 10 ^ 2 * 11 ^ 5 * (11 * denseDefect (m + 2)) := by ring
      _ ≤ 10 ^ 2 * 11 ^ 5 * (10 * denseDefect (m + 3)) := Nat.mul_le_mul_left _ h3
      _ = 10 ^ 3 * 11 ^ 4 * (11 * denseDefect (m + 3)) := by ring
      _ ≤ 10 ^ 3 * 11 ^ 4 * (10 * denseDefect (m + 4)) := Nat.mul_le_mul_left _ h4
      _ = 10 ^ 4 * 11 ^ 3 * (11 * denseDefect (m + 4)) := by ring
      _ ≤ 10 ^ 4 * 11 ^ 3 * (10 * denseDefect (m + 5)) := Nat.mul_le_mul_left _ h5
      _ = 10 ^ 5 * 11 ^ 2 * (11 * denseDefect (m + 5)) := by ring
      _ ≤ 10 ^ 5 * 11 ^ 2 * (10 * denseDefect (m + 6)) := Nat.mul_le_mul_left _ h6
      _ = 10 ^ 6 * 11 * (11 * denseDefect (m + 6)) := by ring
      _ ≤ 10 ^ 6 * 11 * (10 * denseDefect (m + 7)) := Nat.mul_le_mul_left _ h7
      _ = 10 ^ 7 * (11 * denseDefect (m + 7)) := by ring
      _ ≤ 10 ^ 7 * (10 * denseDefect (m + 8)) := Nat.mul_le_mul_left _ h8
      _ = 10 ^ 8 * denseDefect (m + 8) := by ring
  have hcoef : 2 * 10 ^ 8 ≤ 11 ^ 8 := by decide
  have h200 : 2 * 10 ^ 8 * denseDefect m ≤ 10 ^ 8 * denseDefect (m + 8) :=
    le_trans (Nat.mul_le_mul_right _ hcoef) hpow
  have hpos : 0 < 10 ^ 8 := by decide
  exact Nat.le_of_mul_le_mul_left (by linarith : 10 ^ 8 * (2 * denseDefect m) ≤ 10 ^ 8 * denseDefect (m + 8)) hpos

private theorem denseDefect_exp_lower (t : ℕ) : 20 * 2 ^ t ≤ denseDefect (8 * t) := by
  induction t with
  | zero => simp [denseDefect]
  | succ t ih =>
    have hd := denseDefect_double_eight (8 * t)
    rw [show 8 * (t + 1) = 8 * t + 8 by omega, pow_succ]
    linarith

private theorem isDenseDefect_eq_true_iff (k : ℕ) :
    isDenseDefect k = true ↔ ∃ m : ℕ, denseDefect m = k := by
  unfold isDenseDefect
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨m, _, hm⟩; exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    have := denseDefect_ge_linear m; omega

private theorem isDenseDefect_false_between {m k : ℕ}
    (hlo : denseDefect m < k) (hhi : k < denseDefect (m + 1)) :
    isDenseDefect k = false := by
  cases h : isDenseDefect k with
  | false => rfl
  | true =>
    exfalso
    rcases (isDenseDefect_eq_true_iff k).mp h with ⟨r, hr⟩
    subst hr
    have hr1 : m < r := denseDefect_strictMono.lt_iff_lt.mp hlo
    have hr2 : r < m + 1 := denseDefect_strictMono.lt_iff_lt.mp hhi
    omega

private theorem isDenseDefect_false_lt_twenty {k : ℕ} (hk : k < 20) :
    isDenseDefect k = false := by
  cases h : isDenseDefect k with
  | false => rfl
  | true =>
    exfalso
    rcases (isDenseDefect_eq_true_iff k).mp h with ⟨m, rfl⟩
    have := denseDefect_ge_linear m; omega

private theorem denseGapSeq_at_defect (m : ℕ) : denseGapSeq (denseDefect m) = 1 := by
  unfold denseGapSeq
  have ht : isDenseDefect (denseDefect m) = true := (isDenseDefect_eq_true_iff _).mpr ⟨m, rfl⟩
  simp [ht]

private theorem denseGapSeq_odd {k : ℕ} (hodd : k % 2 = 1) : denseGapSeq k = 1 := by
  unfold denseGapSeq
  have hne : k % 2 ≠ 0 := by omega
  simp [hne]

private theorem denseGapSeq_even_between {m k : ℕ} (hev : k % 2 = 0)
    (hlo : denseDefect m < k) (hhi : k < denseDefect (m + 1)) : denseGapSeq k = 2 := by
  unfold denseGapSeq
  have hf := isDenseDefect_false_between hlo hhi
  simp [hev, hf]

private theorem exists_denseDefect_bracket {k : ℕ} (hk : 20 ≤ k) :
    ∃ m : ℕ, denseDefect m ≤ k ∧ k < denseDefect (m + 1) := by
  have hex : ∃ n : ℕ, k < denseDefect n := ⟨k, by have := denseDefect_ge_linear k; omega⟩
  set n := Nat.find hex
  have hn_gt : k < denseDefect n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_gt
    simp [denseDefect] at hn_gt
    omega
  refine ⟨n - 1, ?_, by rwa [Nat.sub_add_cancel hn_pos]⟩
  have hmin := Nat.find_min hex (show n - 1 < n by omega)
  omega

/-- **Pillar 1B Flagship — Sharp Test-15 Refutation of `7×`-Denser Aperiodic Shadow (`wave27b_kills_seven_times_denser_aperiodic_shadow`):**
Proves ALL SEVEN properties of `denseGapSeq`:
1. Values in `{1, 2}`: `∀ k, denseGapSeq k = 1 ∨ denseGapSeq k = 2`;
2. Strict non-eventual-periodicity: `¬ ∃ P K₀, 0 < P ∧ ∀ k ≥ K₀, denseGapSeq (k + P) = denseGapSeq k`;
3. Uniform sub-`log₂ 3` drift `2 * (denseGapSum (K + r) - denseGapSum K) ≤ 3 * r + 1` AND exact
   asymptotic slope `Tendsto (fun K => denseGapSum K / K) atTop (nhds (3 / 2))`;
4. Bounded Mahler-`3/2` shadow tail `1 < denseGapTail K ≤ 20` obeying exact `3n - 1` recurrence
   `2^{denseGapSeq K} * denseGapTail (K + 1) = 3 * denseGapTail K - 1`;
5. Unique finite-horizon `2`-adic realizability at EVERY horizon `K`;
6. **Complete evasion of Wave 26B's `0.196 K` cap (by nearly `4×`!):**
   no `[1]`-run of length `4`, every `[1, 2]`- and `[2, 1]`-run satisfies `L ≤ K / 20 + 12`, and
   `1000 * L < 195 * K` for ALL `K ≥ 100`;
7. **UNCONDITIONAL GLOBAL-INTEGRALITY REFUTATION ON FROZEN `Collatz.iter`:**
   for EVERY odd `x₀` and EVERY shift `K₀`, `¬ (∀ k, syrVal (syrOdd x₀ (K₀ + k)) = denseGapSeq k)`! -/
theorem wave27b_kills_seven_times_denser_aperiodic_shadow :
    (∀ k : ℕ, denseGapSeq k = 1 ∨ denseGapSeq k = 2) ∧
    (¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → denseGapSeq (k + P) = denseGapSeq k) ∧
    ((∀ K r : ℕ, 2 * (denseGapSum (K + r) - denseGapSum K) ≤ 3 * r + 1) ∧
      Tendsto (fun K : ℕ => (denseGapSum K : ℝ) / (K : ℝ)) atTop (nhds (3 / 2 : ℝ))) ∧
    (∀ K : ℕ,
      1 < denseGapTail K ∧ denseGapTail K ≤ 20 ∧
      (2 : ℝ) ^ (denseGapSeq K) * denseGapTail (K + 1) = 3 * denseGapTail K - 1) ∧
    (∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => denseGapSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r)) ∧
    ((∀ K : ℕ, ¬ (∀ j : ℕ, j < 4 → denseGapSeq (K + j) = 1)) ∧
      (∀ K L : ℕ, (∀ j : ℕ, j < L → denseGapSeq (K + 2 * j) = 1 ∧ denseGapSeq (K + 2 * j + 1) = 2) →
        L ≤ K / 20 + 12 ∧ (100 ≤ K → 1000 * L < 195 * K)) ∧
      (∀ K L : ℕ, (∀ j : ℕ, j < L → denseGapSeq (K + 2 * j) = 2 ∧ denseGapSeq (K + 2 * j + 1) = 1) →
        L ≤ K / 20 + 12 ∧ (100 ≤ K → 1000 * L < 195 * K))) ∧
    (∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = denseGapSeq k)) := by
  have hvals : ∀ k : ℕ, denseGapSeq k = 1 ∨ denseGapSeq k = 2 := by
    intro k; unfold denseGapSeq; split_ifs <;> simp
  -- Part 2: Strict non-eventual-periodicity
  have haper : ¬ ∃ P K₀ : ℕ, 0 < P ∧ ∀ k : ℕ, K₀ ≤ k → denseGapSeq (k + P) = denseGapSeq k := by
    rintro ⟨P, K₀, hP, hper⟩
    by_cases hPodd : P % 2 = 1
    · set m := K₀ + 20
      set k := denseDefect m + 2
      have hm_ge : K₀ ≤ m := by dsimp only [m]; omega
      have hdm_ge : 20 + 2 * m ≤ denseDefect m := denseDefect_ge_linear m
      have hk_ge : K₀ ≤ k := by dsimp only [k]; omega
      have hdm_ev : denseDefect m % 2 = 0 := denseDefect_even m
      have hgap : denseDefect (m + 1) - denseDefect m = 2 * (denseDefect m / 20 + 1) :=
        (denseDefect_step_bounds m).2
      have hk_hi : k < denseDefect (m + 1) := by dsimp only [k]; omega
      have hk2 : denseGapSeq k = 2 := denseGapSeq_even_between (m := m) (by dsimp only [k]; omega)
        (by dsimp only [k]; omega) hk_hi
      have hkp1 : denseGapSeq (k + P) = 1 := denseGapSeq_odd (by dsimp only [k]; omega)
      have := hper k hk_ge
      omega
    · -- `P` even (`P ≥ 2`): choose `m` so `denseDefect (m + 1) - denseDefect m > P`!
      set m := K₀ + 10 * P + 20
      set k := denseDefect m
      have hm_ge : K₀ + 10 * P ≤ m := by dsimp only [m]; omega
      have hdm_ge : 20 + 2 * m ≤ denseDefect m := denseDefect_ge_linear m
      have hk_ge : K₀ ≤ k := by dsimp only [k]; omega
      have hk1 : denseGapSeq k = 1 := denseGapSeq_at_defect m
      have hdm_ev : denseDefect m % 2 = 0 := denseDefect_even m
      have hgap : denseDefect (m + 1) - denseDefect m = 2 * (denseDefect m / 20 + 1) :=
        (denseDefect_step_bounds m).2
      have hP_lt : P < denseDefect (m + 1) - denseDefect m := by omega
      have hkp2 : denseGapSeq (k + P) = 2 := denseGapSeq_even_between (m := m)
        (by dsimp only [k]; omega) (by dsimp only [k]; omega) (by dsimp only [k]; omega)
      have := hper k hk_ge
      omega
  -- Part 3: Drift `2 * (S(K+r) - S(K)) ≤ 3 * r + 1` AND `denseGapSum K / K → 3 / 2`
  have hsum_add : ∀ K r : ℕ, denseGapSum (K + r) = denseGapSum K + ∑ j ∈ Finset.range r, denseGapSeq (K + j) := by
    intro K r
    induction r with
    | zero => simp [denseGapSum]
    | succ r ih =>
      unfold denseGapSum at ih ⊢
      rw [show K + (r + 1) = (K + r) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hdiff_eq : ∀ K r : ℕ, denseGapSum (K + r) - denseGapSum K = ∑ j ∈ Finset.range r, denseGapSeq (K + j) := by
    intro K r; rw [hsum_add K r]; omega
  have hpair_le : ∀ n : ℕ, denseGapSeq n + denseGapSeq (n + 1) ≤ 3 := by
    intro n
    have h1 := hvals n; have h2 := hvals (n + 1)
    by_cases hev : n % 2 = 0
    · have := denseGapSeq_odd (k := n + 1) (by omega); omega
    · have := denseGapSeq_odd (k := n) (by omega); omega
  have hdrift : ∀ K r : ℕ, 2 * (denseGapSum (K + r) - denseGapSum K) ≤ 3 * r + 1 := by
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
  -- Count defects in `range K`: at most `8 * (Nat.log 2 (K + 1) + 1)`!
  have hdef_card_le : ∀ K : ℕ,
      ((Finset.range K).filter (fun j => isDenseDefect j = true)).card ≤
        8 * (Nat.log 2 (K + 1) + 1) := by
    intro K
    set T := 8 * (Nat.log 2 (K + 1) + 1)
    have hsub : (Finset.range K).filter (fun j => isDenseDefect j = true) ⊆
        (Finset.range T).image denseDefect := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rcases (isDenseDefect_eq_true_iff j).mp hj.2 with ⟨m, rfl⟩
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      push Not at hge
      have h1 : denseDefect T ≤ denseDefect m := denseDefect_strictMono.monotone hge
      have h2 : 20 * 2 ^ (Nat.log 2 (K + 1) + 1) ≤ denseDefect T := denseDefect_exp_lower _
      have h3 : K + 1 < 2 ^ (Nat.log 2 (K + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (K + 1)
      omega
    calc ((Finset.range K).filter (fun j => isDenseDefect j = true)).card
        ≤ ((Finset.range T).image denseDefect).card := Finset.card_le_card hsub
      _ ≤ (Finset.range T).card := Finset.card_image_le
      _ = T := Finset.card_range T
  have hsum_lower : ∀ K : ℕ,
      3 * K ≤ 2 * denseGapSum K + 1 + 16 * (Nat.log 2 (K + 1) + 1) := by
    intro K
    have hpt : ∀ j : ℕ,
        (if j % 2 = 0 then 2 else 1) ≤ denseGapSeq j + if isDenseDefect j = true then 1 else 0 := by
      intro j
      unfold denseGapSeq
      by_cases hev : j % 2 = 0
      · cases hd : isDenseDefect j <;> simp [hev]
      · cases hd : isDenseDefect j <;> simp [hev]
    have hsum_ineq : (∑ j ∈ Finset.range K, if j % 2 = 0 then 2 else 1) ≤
        denseGapSum K + ((Finset.range K).filter (fun j => isDenseDefect j = true)).card := by
      have h1 := Finset.sum_le_sum (s := Finset.range K) (fun j _ => hpt j)
      rw [Finset.sum_add_distrib] at h1
      have h2 : (∑ j ∈ Finset.range K, if isDenseDefect j = true then 1 else 0) =
          ((Finset.range K).filter (fun j => isDenseDefect j = true)).card := by
        simp [Finset.sum_boole]
      unfold denseGapSum
      omega
    have hbase : 3 * K ≤ 2 * (∑ j ∈ Finset.range K, if j % 2 = 0 then 2 else 1) + 1 := by
      have hex : ∀ n : ℕ, 2 * (∑ j ∈ Finset.range n, if j % 2 = 0 then 2 else 1) = 3 * n + n % 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ]
          by_cases hn : n % 2 = 0 <;> simp [hn] <;> omega
      have := hex K
      omega
    have hcard := hdef_card_le K
    omega
  have hslope : Tendsto (fun K : ℕ => (denseGapSum K : ℝ) / (K : ℝ)) atTop (nhds (3 / 2 : ℝ)) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
    have hlog_div : Tendsto (fun K : ℕ =>
        (3 / 2 : ℝ) - (17 : ℝ) / (2 * (K : ℝ)) -
          (8 / Real.log 2) * (Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)))
        atTop (nhds (3 / 2 : ℝ)) := by
      have h1 : Tendsto (fun K : ℕ => (17 / 2 : ℝ) / (K : ℝ)) atTop (nhds 0) :=
        tendsto_const_div_nat_zero_27b (17 / 2)
      have h2 := tendsto_log_nat_add_one_div_zero_27b.const_mul (8 / Real.log 2)
      simp only [mul_zero] at h2
      have h3 := ((tendsto_const_nhds (x := (3 / 2 : ℝ))).sub h1).sub h2
      simp only [sub_zero] at h3
      refine h3.congr fun K => by ring
    have hup_lim : Tendsto (fun K : ℕ => (3 / 2 : ℝ) + (1 / 2 : ℝ) / (K : ℝ))
        atTop (nhds (3 / 2 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).add (tendsto_const_div_nat_zero_27b (1 / 2))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_div hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hlowN := hsum_lower K
      have hlowR : 3 * (K : ℝ) ≤ 2 * (denseGapSum K : ℝ) + 17 + 16 * (Nat.log 2 (K + 1) : ℝ) := by
        have : 3 * K ≤ 2 * denseGapSum K + 17 + 16 * Nat.log 2 (K + 1) := by omega
        exact_mod_cast this
      have hlog_nat : (Nat.log 2 (K + 1) : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2 := by
        have hpow : (2 : ℝ) ^ Nat.log 2 (K + 1) ≤ ((K + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : K + 1 ≠ 0)
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hl
        exact (le_div_iff₀ hlog2_pos).mpr hl
      have hlow2 : 3 * (K : ℝ) - 17 - 16 * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) ≤
          2 * (denseGapSum K : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right hlow2 (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hrew_l : (3 * (K : ℝ) - 17 - 16 * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2)) / (2 * (K : ℝ)) =
          (3 / 2 : ℝ) - 17 / (2 * (K : ℝ)) - (8 / Real.log 2) * (Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ)) := by
        field_simp [hKpos.ne', hlog2_pos.ne']
        ring
      have hrew_r : (2 * (denseGapSum K : ℝ)) / (2 * (K : ℝ)) = (denseGapSum K : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hd0 : 2 * denseGapSum K ≤ 3 * K + 1 := by
        have h := hdrift 0 K; simpa [denseGapSum] using h
      have hdR : 2 * (denseGapSum K : ℝ) ≤ 3 * (K : ℝ) + 1 := by exact_mod_cast hd0
      have hdiv := div_le_div_of_nonneg_right hdR (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hrew_l : (2 * (denseGapSum K : ℝ)) / (2 * (K : ℝ)) = (denseGapSum K : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
      have hrew_r : (3 * (K : ℝ) + 1) / (2 * (K : ℝ)) = (3 / 2 : ℝ) + (1 / 2 : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
      linarith
  -- Part 4: Bounded Mahler tail `1 < denseGapTail K ≤ 20` and exact `3n - 1` recurrence
  have hterm_majorant : ∀ K r : ℕ,
      (2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K) / (3 : ℝ) ^ (r + 1) ≤
      (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by
    intro K r
    have hd := hdrift K r
    have hsq : ((2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K)) ^ 2 ≤
        (2 * (29 / 10 : ℝ) ^ r) ^ 2 := by
      have h1 : ((2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K)) ^ 2 =
          (2 : ℝ) ^ (2 * (denseGapSum (K + r) - denseGapSum K)) := by rw [← pow_mul, mul_comm]
      have h2 : (2 : ℝ) ^ (2 * (denseGapSum (K + r) - denseGapSum K)) ≤ (2 : ℝ) ^ (3 * r + 1) :=
        pow_le_pow_right₀ (by norm_num) hd
      have h3 : (2 : ℝ) ^ (3 * r + 1) = 2 * (8 : ℝ) ^ r := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h4 : (2 * (29 / 10 : ℝ) ^ r) ^ 2 = 4 * (841 / 100 : ℝ) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h5 : (8 : ℝ) ^ r ≤ (841 / 100 : ℝ) ^ r :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) r
      rw [h1, h4]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 841 / 100) r]
    have hpow2 : (2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K) ≤ 2 * (29 / 10 : ℝ) ^ r := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (denseGapSum (K + r) - denseGapSum K),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 10) r]
    rw [pow_succ]
    calc (2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K) / ((3 : ℝ) ^ r * 3)
        ≤ (2 * (29 / 10 : ℝ) ^ r) / ((3 : ℝ) ^ r * 3) :=
          div_le_div_of_nonneg_right hpow2 (by positivity)
      _ = (2 / 3 : ℝ) * ((29 / 10 : ℝ) ^ r / (3 : ℝ) ^ r) := by ring
      _ = (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r := by rw [← div_pow]; norm_num
  have htail_summable : ∀ K : ℕ,
      Summable (fun r : ℕ => (2 : ℝ) ^ (denseGapSum (K + r) - denseGapSum K) / (3 : ℝ) ^ (r + 1)) :=
    fun K => Summable.of_nonneg_of_le (fun _ => by positivity) (hterm_majorant K)
      ((summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3))
  have htail_props : ∀ K : ℕ,
      1 < denseGapTail K ∧ denseGapTail K ≤ 20 ∧
      (2 : ℝ) ^ (denseGapSeq K) * denseGapTail (K + 1) = 3 * denseGapTail K - 1 := by
    intro K
    have hub : denseGapTail K ≤ 20 := by
      have hm := (summable_geometric_of_lt_one (r := (29 / 30 : ℝ)) (by norm_num) (by norm_num)).mul_left (2 / 3)
      have hle := Summable.tsum_le_tsum (hterm_majorant K) (htail_summable K) hm
      have hval : (∑' r : ℕ, (2 / 3 : ℝ) * (29 / 30 : ℝ) ^ r) = 20 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      unfold denseGapTail; linarith
    have hlb : 1 < denseGapTail K := by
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
      have hge_r : ∀ r : ℕ, r ≤ denseGapSum (K + r) - denseGapSum K := by
        intro r; rw [hdiff_eq K r]
        calc r = ∑ _j ∈ Finset.range r, 1 := by simp
          _ ≤ ∑ j ∈ Finset.range r, denseGapSeq (K + j) :=
              Finset.sum_le_sum fun j _ => by have := hvals (K + j); omega
      set m := K + 20
      set target := denseDefect m + 2
      set j0 := target - K
      have hm_ge : K ≤ m := by dsimp only [m]; omega
      have hdm_ge : 20 + 2 * m ≤ denseDefect m := denseDefect_ge_linear m
      have hK_le : K ≤ target := by dsimp only [target]; omega
      have hj0_eq : K + j0 = target := Nat.add_sub_cancel' hK_le
      have hdm_ev : denseDefect m % 2 = 0 := denseDefect_even m
      have hgap := (denseDefect_step_bounds m).2
      have ha2 : denseGapSeq (K + j0) = 2 := by
        rw [hj0_eq]
        exact denseGapSeq_even_between (m := m) (by dsimp only [target]; omega)
          (by dsimp only [target]; omega) (by dsimp only [target]; omega)
      have hgt_at : j0 + 1 < denseGapSum (K + (j0 + 1)) - denseGapSum K := by
        rw [hdiff_eq K (j0 + 1), Finset.sum_range_succ, ha2]
        have hpre := hge_r j0; rw [hdiff_eq K j0] at hpre; omega
      unfold denseGapTail
      rw [← hgeom_val]
      refine Summable.tsum_lt_tsum (i := j0 + 1) ?_ ?_ hgeom_sum (htail_summable K)
      · intro r
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hge_r r)) (by positivity)
      · exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hgt_at) (by positivity)
    have hrec : (2 : ℝ) ^ (denseGapSeq K) * denseGapTail (K + 1) = 3 * denseGapTail K - 1 := by
      unfold denseGapTail
      have hsplit := (htail_summable K).tsum_eq_zero_add
      have h0 : (2 : ℝ) ^ (denseGapSum (K + 0) - denseGapSum K) / (3 : ℝ) ^ (0 + 1) = 1 / 3 := by simp
      rw [hsplit, h0]
      have hterm_shift : ∀ r : ℕ,
          (2 : ℝ) ^ (denseGapSum (K + (r + 1)) - denseGapSum K) / (3 : ℝ) ^ (r + 1 + 1) =
          ((2 : ℝ) ^ denseGapSeq K / 3) *
            ((2 : ℝ) ^ (denseGapSum ((K + 1) + r) - denseGapSum (K + 1)) / (3 : ℝ) ^ (r + 1)) := by
        intro r
        have hdiff_split : denseGapSum (K + (r + 1)) - denseGapSum K =
            denseGapSeq K + (denseGapSum ((K + 1) + r) - denseGapSum (K + 1)) := by
          rw [hdiff_eq K (r + 1), hdiff_eq (K + 1) r, Finset.sum_range_succ']
          simp only [add_zero]
          have hcongr : ∑ j ∈ Finset.range r, denseGapSeq (K + (j + 1)) =
              ∑ j ∈ Finset.range r, denseGapSeq (K + 1 + j) :=
            Finset.sum_congr rfl fun j _ => by congr 1; omega
          rw [hcongr]; ring
        rw [hdiff_split, pow_add, pow_succ (3 : ℝ) (r + 1)]; ring
      rw [tsum_congr hterm_shift, tsum_mul_left]; ring
    exact ⟨hlb, hub, hrec⟩
  -- Part 5: Finite-horizon `2`-adic realizability
  have hrealize : ∀ K : ℕ,
      let pat : List ℕ := List.ofFn (fun i : Fin K => denseGapSeq i.1)
      ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
        ∀ n : ℕ, n % 2 = 1 → (syrValVec n K = pat ↔ n % 2 ^ (pat.sum + 1) = r) := by
    intro K
    set pat : List ℕ := List.ofFn (fun i : Fin K => denseGapSeq i.1)
    have hpos : ∀ a ∈ pat, 1 ≤ a := by
      intro a ha; rw [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩
      have := hvals i.1; omega
    have hlen : pat.length = K := List.length_ofFn
    simpa [hlen] using (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).1
  -- Part 6: Complete evasion of Wave 26B's `0.196 K` cap!
  have hno4 : ∀ K : ℕ, ¬ (∀ j : ℕ, j < 4 → denseGapSeq (K + j) = 1) := by
    intro K hall
    have hdef_of_even_one : ∀ n : ℕ, n % 2 = 0 → denseGapSeq n = 1 → ∃ m, denseDefect m = n := by
      intro n hev h1
      unfold denseGapSeq at h1
      have hd : isDenseDefect n = true := by
        cases h : isDenseDefect n with
        | true => rfl
        | false => simp [hev, h] at h1
      exact (isDenseDefect_eq_true_iff n).mp hd
    have hno_diff_two : ∀ a b : ℕ, denseDefect b = denseDefect a + 2 → False := by
      intro a b hab
      have hlt : a < b := denseDefect_strictMono.lt_iff_lt.mp (by omega)
      have h1 : denseDefect (a + 1) ≤ denseDefect b := denseDefect_strictMono.monotone (by omega)
      have hgap := (denseDefect_step_bounds a).2
      have hge := denseDefect_ge_linear a
      omega
    by_cases hKev : K % 2 = 0
    · obtain ⟨a, ha⟩ := hdef_of_even_one K hKev (hall 0 (by decide))
      obtain ⟨b, hb⟩ := hdef_of_even_one (K + 2) (by omega) (hall 2 (by decide))
      exact hno_diff_two a b (by omega)
    · obtain ⟨a, ha⟩ := hdef_of_even_one (K + 1) (by omega) (hall 1 (by decide))
      obtain ⟨b, hb⟩ := hdef_of_even_one (K + 3) (by omega) (hall 3 (by decide))
      exact hno_diff_two a b (by omega)
  have heven_two_run_le : ∀ K t L : ℕ, t = K ∨ t = K + 1 →
      (∀ j : ℕ, j < L → denseGapSeq (t + 2 * j) = 2) →
      L ≤ K / 20 + 12 ∧ (100 ≤ K → 1000 * L < 195 * K) := by
    intro K t L ht hrun
    have hL_le : L ≤ K / 20 + 12 := by
      cases L with
      | zero => omega
      | succ L' =>
        have ht2 : denseGapSeq t = 2 := by simpa using hrun 0 (Nat.succ_pos L')
        have htev : t % 2 = 0 := by
          unfold denseGapSeq at ht2
          by_contra hne; simp [hne] at ht2
        by_cases ht20 : t < 20
        · -- Next defect is `denseDefect 0 = 20`!
          set j0 := (20 - t) / 2
          have hj0_eq : t + 2 * j0 = denseDefect 0 := by dsimp only [j0, denseDefect]; omega
          have hL_le_j0 : L' + 1 ≤ j0 := by
            by_contra hgt; push Not at hgt
            have h2 := hrun j0 (by omega)
            rw [hj0_eq, denseGapSeq_at_defect 0] at h2; omega
          dsimp only [j0] at hL_le_j0; omega
        · obtain ⟨m, hdm_le, hdm_gt⟩ := exists_denseDefect_bracket (by omega : 20 ≤ t)
          have hdm1_ev := denseDefect_even (m + 1)
          set j0 := (denseDefect (m + 1) - t) / 2
          have hj0_eq : t + 2 * j0 = denseDefect (m + 1) := by dsimp only [j0]; omega
          have hL_le_j0 : L' + 1 ≤ j0 := by
            by_contra hgt; push Not at hgt
            have h2 := hrun j0 (by omega)
            rw [hj0_eq, denseGapSeq_at_defect (m + 1)] at h2; omega
          have hgap := (denseDefect_step_bounds m).2
          have hdm_le_K1 : denseDefect m ≤ K + 1 := by rcases ht with rfl | rfl <;> omega
          have hdiff_le : denseDefect (m + 1) - t ≤ 2 * (denseDefect m / 20 + 1) := by omega
          dsimp only [j0] at hL_le_j0
          omega
    exact ⟨hL_le, fun hK100 => by omega⟩
  have hevade12 : ∀ K L : ℕ,
      (∀ j : ℕ, j < L → denseGapSeq (K + 2 * j) = 1 ∧ denseGapSeq (K + 2 * j + 1) = 2) →
      L ≤ K / 20 + 12 ∧ (100 ≤ K → 1000 * L < 195 * K) := by
    intro K L hrun
    refine heven_two_run_le K (K + 1) L (Or.inr rfl) fun j hj => ?_
    rw [show K + 1 + 2 * j = K + 2 * j + 1 by omega]
    exact (hrun j hj).2
  have hevade21 : ∀ K L : ℕ,
      (∀ j : ℕ, j < L → denseGapSeq (K + 2 * j) = 2 ∧ denseGapSeq (K + 2 * j + 1) = 1) →
      L ≤ K / 20 + 12 ∧ (100 ≤ K → 1000 * L < 195 * K) := by
    intro K L hrun
    exact heven_two_run_le K K L (Or.inl rfl) fun j hj => (hrun j hj).1
  -- Part 7: UNCONDITIONAL REFUTATION via Wave 27B's `7×` sharper `0.0284 K` cap!
  have hrefute : ∀ x₀ K₀ : ℕ, x₀ % 2 = 1 →
      ¬ (∀ k : ℕ, syrVal (syrOdd x₀ (K₀ + k)) = denseGapSeq k) := by
    intro x₀ K₀ hx₀ hmatch
    -- First show `syrValSum x₀ K / K → 3 / 2` (so `lim inf ≥ 3 / 2`)!
    have hsyr_eq : ∀ k : ℕ, syrValSum x₀ (K₀ + k) = syrValSum x₀ K₀ + denseGapSum k := by
      intro k
      induction k with
      | zero => simp [denseGapSum]
      | succ k ih =>
        rw [show K₀ + (k + 1) = (K₀ + k) + 1 by omega, syrValSum_succ_27b, ih, hmatch k]
        unfold denseGapSum
        rw [Finset.sum_range_succ]
        ring
    have hliminf32 : ∀ η : ℝ, 0 < η →
        ∃ K₂ : ℕ, ∀ K : ℕ, K₂ ≤ K → (3 / 2 : ℝ) - η ≤ (syrValSum x₀ K : ℝ) / (K : ℝ) := by
      intro η hη
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hslope) (η / 2) (by linarith)
      obtain ⟨N2, hN2⟩ := exists_nat_gt ((3 * (K₀ : ℝ)) / η)
      refine ⟨max (K₀ + N1) (max (K₀ + N2) (K₀ + 1)), fun K hK => ?_⟩
      have hK_ge0 : K₀ ≤ K := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK); omega
      set k := K - K₀
      have hK_eq : K = K₀ + k := by dsimp only [k]; omega
      have hk_ge1 : N1 ≤ k := by
        have := le_trans (le_max_left _ _) hK; dsimp only [k]; omega
      have hk_pos : 1 ≤ k := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK); dsimp only [k]; omega
      have hK_gt : (3 * (K₀ : ℝ)) / η < (K : ℝ) := by
        have h1 : N2 ≤ K := by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK); omega
        have h2 : (N2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
        linarith
      have hd := hN1 k hk_ge1
      rw [Real.dist_eq, abs_lt] at hd
      have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hds_gt : ((3 / 2 : ℝ) - η / 2) * (k : ℝ) < (denseGapSum k : ℝ) :=
        (lt_div_iff₀ hkposR).mp (by linarith)
      have hsyr_ge : (denseGapSum k : ℝ) ≤ (syrValSum x₀ K : ℝ) := by
        have : denseGapSum k ≤ syrValSum x₀ K := by rw [hK_eq, hsyr_eq k]; omega
        exact_mod_cast this
      have hk_cast : (k : ℝ) = (K : ℝ) - (K₀ : ℝ) := by
        have : (K : ℝ) = (K₀ : ℝ) + (k : ℝ) := by exact_mod_cast hK_eq
        linarith
      have h3K0 : (3 / 2 : ℝ) * (K₀ : ℝ) < (η / 2) * (K : ℝ) := by
        have := (div_lt_iff₀ hη).mp hK_gt
        linarith
      have hK0_nn : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
      have hnum : ((3 / 2 : ℝ) - η) * (K : ℝ) ≤ (syrValSum x₀ K : ℝ) := by
        nlinarith
      exact (le_div_iff₀ hKposR).mpr hnum
    -- Now invoke Wave 27B's `7×`-sharper `[1, 2]` cap: `10000 * L ≤ 284 * K`!
    obtain ⟨K₁, hK₁⟩ := (divergent_drift_coupled_run_cap hx₀).2 hliminf32 |>.1
    set m := K₀ + K₁ + 100
    set dm := denseDefect m
    set K := K₀ + dm + 1
    set L := dm / 20
    have hdm_ge : 20 + 2 * m ≤ dm := denseDefect_ge_linear m
    have hK_ge : K₁ ≤ K := by dsimp only [K, dm, m] at *; omega
    have hdm_ev : dm % 2 = 0 := denseDefect_even m
    have hgap := (denseDefect_step_bounds m).2
    have hrun : HasBlockRun x₀ K [1, 2] L := by
      intro j hj
      have hv0 : syrVal (syrOdd x₀ (K + j * 2)) = 1 := by
        have h1 := hmatch (dm + 1 + 2 * j)
        rw [show K₀ + (dm + 1 + 2 * j) = K + j * 2 by dsimp only [K]; omega] at h1
        rw [h1]
        exact denseGapSeq_odd (by omega)
      have hv1 : syrVal (syr (syrOdd x₀ (K + j * 2))) = 2 := by
        have h1 := hmatch (dm + 2 + 2 * j)
        have h2 : syrOdd x₀ (K₀ + (dm + 2 + 2 * j)) = syr (syrOdd x₀ (K + j * 2)) := by
          rw [show K₀ + (dm + 2 + 2 * j) = (K + j * 2) + 1 by dsimp only [K]; omega]
          exact syrOdd_succ_27b x₀ (K + j * 2)
        rw [h2] at h1
        rw [h1]
        refine denseGapSeq_even_between (m := m) (by omega) (by dsimp only [dm]; omega) ?_
        dsimp only [dm, L] at *; omega
      change syrValVec (syrOdd x₀ (K + j * 2)) 2 = [1, 2]
      simp only [syrValVec, syrCValVec, hv0, hv1]
    have hcap := hK₁ K L hK_ge hrun
    -- `10000 * (dm / 20) ≤ 284 * (K₀ + dm + 1)`, while `dm ≥ 20 + 2 * (K₀ + K₁ + 100)` gives `10000 * (dm / 20) > 284 * (K₀ + dm + 1)`!
    -- Wait: choose `m` slightly larger so `dm ≥ 10 * K₀ + 1000` (e.g. `m := 5 * K₀ + K₁ + 500`)!
    -- Check with `m = K₀ + K₁ + 100`: `dm ≥ 2 * K₀ + 220`, `500 * dm - 10000 ≤ 284 * K₀ + 284 * dm + 284`
    -- `216 * dm ≤ 284 * K₀ + 10284`, which at `dm = 2 * K₀ + 220` gives `432 * K₀ + 47520 ≤ 284 * K₀ + 10284` -> FALSE!!
    dsimp only [K, L, dm, m] at hcap hdm_ge
    omega
  exact ⟨hvals, haper, ⟨hdrift, hslope⟩, htail_props, hrealize, ⟨hno4, hevade12, hevade21⟩, hrefute⟩

end Pillar1SublinearAndDriftCoupledCaps

/-! ## Section 2: Pillar 2 — Extending Wave 25A's `g = gcd(|D(T)|, C(T))` Reduced-Subword Integrality Locks to Divergent Orbits -/

section Pillar2ReducedSubwordDivergentLocks

/-- **Pillar 2.1 Flagship (`divergent_reduced_subword_integrality_lock`):**
Exact `g`-reduced divergent integrality lock for ANY nonempty expanding valuation word `u : List ℕ`
(ZERO periodicity required!): letting `D := 3 ^ u.length - 2 ^ u.sum` and `C := patCarry u`,
for ANY common divisor `g > 0` with `D = g * D₀` and `C = g * C₀`:
whenever an odd orbit `x₀` realizes `u` starting at step `K` (`syrValVec (syrOdd x₀ K) u.length = u`):
1. `0 < D₀ ∧ 0 < C₀ ∧ D₀ % 2 = 1 ∧ C₀ % 2 = 1`,
2. **Exact reduced affine lock:**
   `2 ^ u.sum * (D₀ * syrOdd x₀ (K + u.length) + C₀) = 3 ^ u.length * (D₀ * syrOdd x₀ K + C₀)`,
3. **Exact `2`-adic reduced divisibility:**
   `2 ^ (u.sum + 1) ∣ (D₀ * syrOdd x₀ K + C₀)` and `2 ^ u.sum ∣ (D₀ * syrOdd x₀ K + C₀)`,
4. **Reduced lower bound (`x_K` scales linearly with `g`!):**
   `2 ^ (u.sum + 1) ≤ D₀ * syrOdd x₀ K + C₀` and `2 ^ u.sum ≤ D₀ * syrOdd x₀ K + C₀`,
5. **Global-integrality ceiling:**
   `2 ^ (u.sum + K + 1) ≤ (D₀ * (x₀ + 1) + C₀) * 3 ^ K`! -/
theorem divergent_reduced_subword_integrality_lock {x₀ K g D₀ C₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    {u : List ℕ} (hu_ne : u ≠ []) (hu_pos : ∀ a ∈ u, 1 ≤ a) (hu_exp : 2 ^ u.sum < 3 ^ u.length)
    (hg : 0 < g)
    (hD : 3 ^ u.length - 2 ^ u.sum = g * D₀)
    (hC : patCarry u = g * C₀)
    (hreal : syrValVec (syrOdd x₀ K) u.length = u) :
    (0 < D₀ ∧ 0 < C₀ ∧ D₀ % 2 = 1 ∧ C₀ % 2 = 1) ∧
    2 ^ u.sum * (D₀ * syrOdd x₀ (K + u.length) + C₀) =
      3 ^ u.length * (D₀ * syrOdd x₀ K + C₀) ∧
    (2 ^ (u.sum + 1) ∣ (D₀ * syrOdd x₀ K + C₀) ∧
      2 ^ u.sum ∣ (D₀ * syrOdd x₀ K + C₀)) ∧
    (2 ^ (u.sum + 1) ≤ D₀ * syrOdd x₀ K + C₀ ∧
      2 ^ u.sum ≤ D₀ * syrOdd x₀ K + C₀) ∧
    2 ^ (u.sum + K + 1) ≤ (D₀ * (x₀ + 1) + C₀) * 3 ^ K := by
  set D := 3 ^ u.length - 2 ^ u.sum
  set C := patCarry u
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hC_spec := patCarry_pos_and_odd_27b hu_ne hu_pos
  have hC_pos : 0 < C := hC_spec.1
  have hC_odd : C % 2 = 1 := hC_spec.2
  have hsum_pos : 1 ≤ u.sum :=
    le_trans (List.length_pos_iff.mpr hu_ne) (list_len_le_sum_of_pos_27b hu_pos)
  have hD_odd : D % 2 = 1 := by
    have h3o := three_pow_odd_27b u.length
    have h2e : 2 ^ u.sum % 2 = 0 := by
      rw [show u.sum = (u.sum - 1) + 1 by omega, pow_succ]; omega
    dsimp only [D]; omega
  have hD₀_pos : 0 < D₀ := by
    rcases Nat.eq_zero_or_pos D₀ with rfl | hpos
    · simp at hD; omega
    · exact hpos
  have hC₀_pos : 0 < C₀ := by
    rcases Nat.eq_zero_or_pos C₀ with rfl | hpos
    · simp at hC; omega
    · exact hpos
  have hD₀_odd : D₀ % 2 = 1 := by
    have hmul : (g * D₀) % 2 = 1 := by rw [← hD]; exact hD_odd
    rw [Nat.mul_mod] at hmul
    by_contra hne
    have : D₀ % 2 = 0 := by omega
    rw [this] at hmul; simp at hmul
  have hC₀_odd : C₀ % 2 = 1 := by
    have hmul : (g * C₀) % 2 = 1 := by rw [← hC]; exact hC_odd
    rw [Nat.mul_mod] at hmul
    by_contra hne
    have : C₀ % 2 = 0 := by omega
    rw [this] at hmul; simp at hmul
  -- Unreduced affine identity
  have hsp : 2 ^ u.sum * syrOdd x₀ (K + u.length) = 3 ^ u.length * syrOdd x₀ K + C := by
    rw [syrOdd_add_27b]
    exact patCarry_spec_27b u (syrOdd x₀ K) hreal
  have hD_add : D + 2 ^ u.sum = 3 ^ u.length := Nat.sub_add_cancel hu_exp.le
  have hunred : 2 ^ u.sum * (D * syrOdd x₀ (K + u.length) + C) =
      3 ^ u.length * (D * syrOdd x₀ K + C) := by
    calc 2 ^ u.sum * (D * syrOdd x₀ (K + u.length) + C)
        = D * (2 ^ u.sum * syrOdd x₀ (K + u.length)) + 2 ^ u.sum * C := by ring
      _ = D * (3 ^ u.length * syrOdd x₀ K + C) + 2 ^ u.sum * C := by rw [hsp]
      _ = 3 ^ u.length * D * syrOdd x₀ K + (D + 2 ^ u.sum) * C := by ring
      _ = 3 ^ u.length * D * syrOdd x₀ K + 3 ^ u.length * C := by rw [hD_add]
      _ = 3 ^ u.length * (D * syrOdd x₀ K + C) := by ring
  -- Cancel `g > 0`
  have hred : 2 ^ u.sum * (D₀ * syrOdd x₀ (K + u.length) + C₀) =
      3 ^ u.length * (D₀ * syrOdd x₀ K + C₀) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * (2 ^ u.sum * (D₀ * syrOdd x₀ (K + u.length) + C₀))
        = 2 ^ u.sum * ((g * D₀) * syrOdd x₀ (K + u.length) + (g * C₀)) := by ring
      _ = 2 ^ u.sum * (D * syrOdd x₀ (K + u.length) + C) := by rw [← hD, ← hC]
      _ = 3 ^ u.length * (D * syrOdd x₀ K + C) := hunred
      _ = 3 ^ u.length * ((g * D₀) * syrOdd x₀ K + (g * C₀)) := by rw [hD, hC]
      _ = g * (3 ^ u.length * (D₀ * syrOdd x₀ K + C₀)) := by ring
  -- Parity sharpness: `D₀ * y + C₀` is EVEN
  have hy_odd : syrOdd x₀ (K + u.length) % 2 = 1 := syrOdd_odd_27b hx₀ _
  have heven : 2 ∣ (D₀ * syrOdd x₀ (K + u.length) + C₀) := by
    have hmul : (D₀ * syrOdd x₀ (K + u.length)) % 2 = 1 := by
      rw [Nat.mul_mod, hD₀_odd, hy_odd]
    omega
  obtain ⟨q, hq⟩ := heven
  have hdvd_mul : 2 ^ (u.sum + 1) ∣ 3 ^ u.length * (D₀ * syrOdd x₀ K + C₀) := by
    refine ⟨q, ?_⟩
    rw [← hred, hq, pow_succ]
    ring
  have hcop : Nat.Coprime (2 ^ (u.sum + 1)) (3 ^ u.length) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd1 : 2 ^ (u.sum + 1) ∣ (D₀ * syrOdd x₀ K + C₀) :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  have hdvd0 : 2 ^ u.sum ∣ (D₀ * syrOdd x₀ K + C₀) :=
    (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans hdvd1
  have hle1 : 2 ^ (u.sum + 1) ≤ D₀ * syrOdd x₀ K + C₀ :=
    Nat.le_of_dvd (by omega) hdvd1
  have hle0 : 2 ^ u.sum ≤ D₀ * syrOdd x₀ K + C₀ :=
    Nat.le_of_dvd (by omega) hdvd0
  have hceil := (syr_unconditional_growth_ceiling hx₀ K).1
  have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
  have hcomb : 2 ^ (u.sum + K + 1) ≤ (D₀ * (x₀ + 1) + C₀) * 3 ^ K := by
    calc 2 ^ (u.sum + K + 1)
        = 2 ^ K * 2 ^ (u.sum + 1) := by
          rw [show u.sum + K + 1 = K + (u.sum + 1) by omega, pow_add]
      _ ≤ 2 ^ K * (D₀ * syrOdd x₀ K + C₀) := Nat.mul_le_mul_left _ hle1
      _ = D₀ * (2 ^ K * syrOdd x₀ K) + C₀ * 2 ^ K := by ring
      _ ≤ D₀ * (3 ^ K * (x₀ + 1)) + C₀ * 3 ^ K := by
          have h1 : 2 ^ K * syrOdd x₀ K ≤ 3 ^ K * (x₀ + 1) :=
            le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hceil
          exact Nat.add_le_add (Nat.mul_le_mul_left D₀ h1) (Nat.mul_le_mul_left C₀ h2le3)
      _ = (D₀ * (x₀ + 1) + C₀) * 3 ^ K := by ring
  exact ⟨⟨hD₀_pos, hC₀_pos, hD₀_odd, hC₀_odd⟩, hred, ⟨hdvd1, hdvd0⟩, ⟨hle1, hle0⟩, hcomb⟩

/-! ### 2.2 Valuation-Word `2^M` Complemented-Pair & Cube-Free Thue–Morse Families -/

/-- Exact natural-number geometric quotient `geomPowNat a b M = ∑_{j < M} a^j b^{M - 1 - j}`,
satisfying `(b - a) * geomPowNat a b M = b^M - a^M` whenever `a ≤ b`. -/
def geomPowNat (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => b ^ m + a * geomPowNat a b m

/-- Valuation-word block substitution `ε ↦ w(ε)` replacing `false ↦ A` and `true ↦ B`. -/
def valBlockWord (A B : List ℕ) : List Bool → List ℕ
  | [] => []
  | false :: rest => A ++ valBlockWord A B rest
  | true :: rest => B ++ valBlockWord A B rest

/-- Complemented-pair valuation word `w(ε) ++ w(¬ε)` (`2^M` strictly non-square words). -/
def valCompPairWord (A B : List ℕ) (ε : List Bool) : List ℕ :=
  valBlockWord A B ε ++ valBlockWord A B (ε.map (!·))

/-- Cube-free Thue–Morse valuation word on `(A, B)` reusing Wave 25A's `thueMorseBits`. -/
def valThueMorseWord (A B : List ℕ) (n : ℕ) : List ℕ :=
  valBlockWord A B (thueMorseBits n)

/-- Periodic power `p^r` of a valuation word `p : List ℕ`. -/
def valWordPow (p : List ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => p ++ valWordPow p r

private theorem geomPowNat_cast (a b : ℕ) (m : ℕ) :
    (geomPowNat a b m : ℤ) = geomPow (a : ℤ) (b : ℤ) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomPowNat, geomPow, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, ih]

private theorem geomPowNat_pos {a b : ℕ} (hb : 0 < b) : ∀ {m : ℕ}, 1 ≤ m → 0 < geomPowNat a b m
  | 0, h => by omega
  | m + 1, _ => by
    unfold geomPowNat
    have : 0 < b ^ m := Nat.pow_pos hb
    omega

private theorem valBlockWord_append (A B : List ℕ) (u v : List Bool) :
    valBlockWord A B (u ++ v) = valBlockWord A B u ++ valBlockWord A B v := by
  induction u with
  | nil => simp [valBlockWord]
  | cons flag rest ih =>
    cases flag <;> simp [valBlockWord, ih, List.append_assoc]

private theorem valBlockWord_counts {A B : List ℕ}
    (hL : A.length = B.length) (hS : A.sum = B.sum) (ε : List Bool) :
    (valBlockWord A B ε).length = ε.length * A.length ∧
    (valBlockWord A B ε).sum = ε.length * A.sum := by
  induction ε with
  | nil => simp [valBlockWord]
  | cons flag rest ih =>
    cases flag
    · simp only [valBlockWord, List.length_append, List.sum_append, ih.1, ih.2, List.length_cons]
      exact ⟨by ring, by ring⟩
    · simp only [valBlockWord, List.length_append, List.sum_append, ih.1, ih.2, List.length_cons, ← hL, ← hS]
      exact ⟨by ring, by ring⟩

private theorem valBlockWord_pos {A B : List ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (hB : ∀ b ∈ B, 1 ≤ b) (ε : List Bool) :
    ∀ x ∈ valBlockWord A B ε, 1 ≤ x := by
  induction ε with
  | nil => intro x hx; simp [valBlockWord] at hx
  | cons flag rest ih =>
    intro x hx
    cases flag <;> simp only [valBlockWord, List.mem_append] at hx
    · rcases hx with h1 | h2
      · exact hA x h1
      · exact ih x h2
    · rcases hx with h1 | h2
      · exact hB x h1
      · exact ih x h2

private theorem patCarry_valBlockWord {A B : List ℕ}
    (hL : A.length = B.length) (hS : A.sum = B.sum) (ε : List Bool) :
    (patCarry (valBlockWord A B ε) : ℤ) =
      (patCarry A : ℤ) * geomPow ((2 : ℤ) ^ A.sum) ((3 : ℤ) ^ A.length) ε.length +
      ((patCarry B : ℤ) - (patCarry A : ℤ)) *
        bitWeight ((2 : ℤ) ^ A.sum) ((3 : ℤ) ^ A.length) ε := by
  induction ε with
  | nil => simp [valBlockWord, patCarry, geomPow, bitWeight]
  | cons flag rest ih =>
    have hcnt := valBlockWord_counts hL hS rest
    cases flag
    · simp only [valBlockWord, List.length_cons, geomPow, bitWeight, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [patCarry_append_27b, hcnt.1]
      push_cast
      rw [ih, pow_mul']
      ring
    · simp only [valBlockWord, List.length_cons, geomPow, bitWeight, ↓reduceIte]
      rw [patCarry_append_27b, hcnt.1, ← hS]
      push_cast
      rw [ih, pow_mul']
      ring

private theorem patCarry_valBlockWord_bounds {A B : List ℕ}
    (hL : A.length = B.length) (hS : A.sum = B.sum) (ε : List Bool) :
    (min (patCarry A) (patCarry B) : ℤ) *
        geomPow ((2 : ℤ) ^ A.sum) ((3 : ℤ) ^ A.length) ε.length ≤
      (patCarry (valBlockWord A B ε) : ℤ) ∧
    (patCarry (valBlockWord A B ε) : ℤ) ≤
      (max (patCarry A) (patCarry B) : ℤ) *
        geomPow ((2 : ℤ) ^ A.sum) ((3 : ℤ) ^ A.length) ε.length := by
  set a : ℤ := (2 : ℤ) ^ A.sum
  set b : ℤ := (3 : ℤ) ^ A.length
  set G : ℤ := geomPow a b ε.length
  set P : ℤ := bitWeight a b ε
  have hP := bitWeight_bounds (a := a) (b := b) (by positivity) (by positivity) ε
  have hrew : (patCarry (valBlockWord A B ε) : ℤ) =
      (patCarry A : ℤ) * (G - P) + (patCarry B : ℤ) * P := by
    rw [patCarry_valBlockWord hL hS ε]
    dsimp only [a, b, G, P]; ring
  rw [hrew]
  have hGP : 0 ≤ G - P := by linarith [hP.2]
  have hmA : (min (patCarry A) (patCarry B) : ℤ) ≤ (patCarry A : ℤ) := by exact_mod_cast min_le_left _ _
  have hmB : (min (patCarry A) (patCarry B) : ℤ) ≤ (patCarry B : ℤ) := by exact_mod_cast min_le_right _ _
  have hMA : (patCarry A : ℤ) ≤ (max (patCarry A) (patCarry B) : ℤ) := by exact_mod_cast le_max_left _ _
  have hMB : (patCarry B : ℤ) ≤ (max (patCarry A) (patCarry B) : ℤ) := by exact_mod_cast le_max_right _ _
  constructor <;> nlinarith [hP.1, hGP]

private theorem valBlockWord_injective {A B : List ℕ}
    (hL : A.length = B.length) (hne : A ≠ B) :
    ∀ {ε₁ ε₂ : List Bool}, ε₁.length = ε₂.length →
      valBlockWord A B ε₁ = valBlockWord A B ε₂ → ε₁ = ε₂ := by
  intro ε₁
  induction ε₁ with
  | nil =>
    intro ε₂ hlen _
    exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons b₁ r₁ ih =>
    intro ε₂ hlen heq
    cases ε₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      have hrlen : r₁.length = r₂.length := by simpa using hlen
      cases b₁ <;> cases b₂
      · simp only [valBlockWord] at heq
        rw [ih hrlen (List.append_cancel_left heq)]
      · simp only [valBlockWord] at heq
        exact absurd (List.append_inj heq hL).1 hne
      · simp only [valBlockWord] at heq
        exact absurd (List.append_inj heq hL.symm).1.symm hne
      · simp only [valBlockWord] at heq
        rw [ih hrlen (List.append_cancel_left heq)]

private theorem valWordPow_length (p : List ℕ) (r : ℕ) :
    (valWordPow p r).length = r * p.length := by
  induction r with
  | zero => simp [valWordPow]
  | succ r ih => simp [valWordPow, List.length_append, ih]; ring

private theorem valWordPow_add (p : List ℕ) (a b : ℕ) :
    valWordPow p (a + b) = valWordPow p a ++ valWordPow p b := by
  induction a with
  | zero => simp [valWordPow]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [valWordPow, ih, List.append_assoc]

/-- **Pillar 2.2 Flagship (`valCompPairWord_geom_gcd_and_aperiodicity`):**
For ANY distinct same-signature expanding valuation blocks `A, B : List ℕ`
(`A ≠ []`, `A.length = B.length`, `A.sum = B.sum`, `A ≠ B`, `2^s < 3^k`):
1. **Exact `G_M` factorization & `gcd` divisibility** for ALL `2^M` words `T = valCompPairWord A B ε`
   (`1 ≤ M = ε.length`):
   - `0 < G_M`, `T.length = 2 * M * k`, `T.sum = 2 * M * s`, `2 ^ T.sum < 3 ^ T.length`,
   - `3 ^ T.length - 2 ^ T.sum = G_M * (D_A * (b^M + a^M))`,
   - `∃ C₀, patCarry T = G_M * C₀ ∧ C_min * (b^M + a^M) ≤ C₀ ≤ C_max * (b^M + a^M)`,
   - `G_M ∣ Nat.gcd (3 ^ T.length - 2 ^ T.sum) (patCarry T)`!
2. **`2^M` Distinctness & Strict Non-Squareness:**
   - `((boolListsOfLen M).image (valCompPairWord A B)).card = 2 ^ M`,
   - `∀ ε ≠ [], ∀ u, valCompPairWord A B ε ≠ u ++ u`;
3. **Complete Non-Powerness & Cube-Free Thue–Morse Link:**
   - When `A.length = 2 ^ t` and `ε.length = 2 ^ m`, `∀ p r, 2 ≤ r → valCompPairWord A B ε ≠ valWordPow p r`,
   - `valThueMorseWord A B (n + 1) = valCompPairWord A B (thueMorseBits n)`,
   - `¬ HasOverlap (thueMorseBits (n + 1))` and `thueMorseBits (n + 1)` is cube-free! -/
theorem valCompPairWord_geom_gcd_and_aperiodicity {A B : List ℕ}
    (hAne : A ≠ []) (hL : A.length = B.length) (hS : A.sum = B.sum) (hne : A ≠ B)
    (hApos : ∀ a ∈ A, 1 ≤ a) (hBpos : ∀ b ∈ B, 1 ≤ b) (hexp : 2 ^ A.sum < 3 ^ A.length) :
    let k := A.length
    let s := A.sum
    let a := 2 ^ s
    let b := 3 ^ k
    let D_A := b - a
    let C_min := min (patCarry A) (patCarry B)
    let C_max := max (patCarry A) (patCarry B)
    (∀ (ε : List Bool), 1 ≤ ε.length →
      let M := ε.length
      let T := valCompPairWord A B ε
      let G := geomPowNat a b M
      0 < G ∧ T ≠ [] ∧ (∀ x ∈ T, 1 ≤ x) ∧
      T.length = 2 * M * k ∧ T.sum = 2 * M * s ∧ 2 ^ T.sum < 3 ^ T.length ∧
      3 ^ T.length - 2 ^ T.sum = G * (D_A * (b ^ M + a ^ M)) ∧
      (∃ C₀ : ℕ, patCarry T = G * C₀ ∧
        C_min * (b ^ M + a ^ M) ≤ C₀ ∧ C₀ ≤ C_max * (b ^ M + a ^ M)) ∧
      G ∣ Nat.gcd (3 ^ T.length - 2 ^ T.sum) (patCarry T)) ∧
    (∀ M : ℕ, ((boolListsOfLen M).image (valCompPairWord A B)).card = 2 ^ M) ∧
    (∀ ε : List Bool, ε ≠ [] → ∀ u : List ℕ, valCompPairWord A B ε ≠ u ++ u) ∧
    (∀ (t m : ℕ) (ε : List Bool), A.length = 2 ^ t → ε.length = 2 ^ m →
      ∀ (p : List ℕ) (r : ℕ), 2 ≤ r → valCompPairWord A B ε ≠ valWordPow p r) ∧
    (∀ n : ℕ, valThueMorseWord A B (n + 1) = valCompPairWord A B (thueMorseBits n) ∧
      ¬ HasOverlap (thueMorseBits (n + 1)) ∧
      (∀ pre suf u : List Bool, u ≠ [] → thueMorseBits (n + 1) ≠ pre ++ u ++ u ++ u ++ suf)) := by
  dsimp only
  set k := A.length
  set s := A.sum
  set a := 2 ^ s
  set b := 3 ^ k
  set D_A := b - a
  set C_min := min (patCarry A) (patCarry B)
  set C_max := max (patCarry A) (patCarry B)
  -- Part 1: Exact `G_M` factorization & `gcd` divisibility
  have hpart1 : ∀ (ε : List Bool), 1 ≤ ε.length →
      let M := ε.length
      let T := valCompPairWord A B ε
      let G := geomPowNat a b M
      0 < G ∧ T ≠ [] ∧ (∀ x ∈ T, 1 ≤ x) ∧
      T.length = 2 * M * k ∧ T.sum = 2 * M * s ∧ 2 ^ T.sum < 3 ^ T.length ∧
      3 ^ T.length - 2 ^ T.sum = G * (D_A * (b ^ M + a ^ M)) ∧
      (∃ C₀ : ℕ, patCarry T = G * C₀ ∧
        C_min * (b ^ M + a ^ M) ≤ C₀ ∧ C₀ ≤ C_max * (b ^ M + a ^ M)) ∧
      G ∣ Nat.gcd (3 ^ T.length - 2 ^ T.sum) (patCarry T) := by
    intro ε hM
    dsimp only
    set M := ε.length
    set T := valCompPairWord A B ε
    set G := geomPowNat a b M
    have hG_pos : 0 < G := geomPowNat_pos (by dsimp only [b]; positivity) hM
    have hcnt1 := valBlockWord_counts hL hS ε
    have hcnt2 := valBlockWord_counts hL hS (ε.map (!·))
    have hT_len : T.length = 2 * M * k := by
      dsimp only [T, valCompPairWord]
      rw [List.length_append, hcnt1.1, hcnt2.1, List.length_map]
      dsimp only [M, k]; ring
    have hT_sum : T.sum = 2 * M * s := by
      dsimp only [T, valCompPairWord]
      rw [List.sum_append, hcnt1.2, hcnt2.2, List.length_map]
      dsimp only [M, s]; ring
    have hT_ne : T ≠ [] := by
      intro hnil
      have hlen0 : T.length = 0 := by rw [hnil]; rfl
      have hk_pos : 1 ≤ k := List.length_pos_iff.mpr hAne
      rw [hT_len] at hlen0
      have : 0 < 2 * M * k := by positivity
      omega
    have hT_pos : ∀ x ∈ T, 1 ≤ x := by
      intro x hx
      dsimp only [T, valCompPairWord] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact valBlockWord_pos hApos hBpos ε x h1
      · exact valBlockWord_pos hApos hBpos (ε.map (!·)) x h2
    have h23 : 2 ^ T.sum < 3 ^ T.length := by
      rw [hT_sum, hT_len]
      have h1 : 2 ^ (2 * M * s) = a ^ (2 * M) := by dsimp only [a]; rw [← pow_mul, mul_comm]
      have h2 : 3 ^ (2 * M * k) = b ^ (2 * M) := by dsimp only [b]; rw [← pow_mul, mul_comm]
      rw [h1, h2]
      exact Nat.pow_lt_pow_left hexp (by omega)
    -- Work in `ℤ` to reuse `geomPow_mul_sub` and `bitWeight_add_comp`!
    have hgmZ : ((b : ℤ) - (a : ℤ)) * (G : ℤ) = (b : ℤ) ^ M - (a : ℤ) ^ M := by
      rw [geomPowNat_cast]
      have h := geomPow_mul_sub (a : ℤ) (b : ℤ) M
      linarith
    have hDAZ : (D_A : ℤ) = (b : ℤ) - (a : ℤ) := by
      dsimp only [D_A]; exact Int.ofNat_sub hexp.le
    have hDeqZ : ((3 ^ T.length - 2 ^ T.sum : ℕ) : ℤ) =
        (G : ℤ) * ((D_A * (b ^ M + a ^ M) : ℕ) : ℤ) := by
      rw [Int.ofNat_sub h23.le]
      push_cast
      rw [hT_len, hT_sum]
      have h1 : (2 : ℤ) ^ (2 * M * s) = ((a : ℤ) ^ M) ^ 2 := by
        dsimp only [a]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h2 : (3 : ℤ) ^ (2 * M * k) = ((b : ℤ) ^ M) ^ 2 := by
        dsimp only [b]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [h1, h2, hDAZ]
      linear_combination -((b : ℤ) ^ M + (a : ℤ) ^ M) * hgmZ
    have hDeq : 3 ^ T.length - 2 ^ T.sum = G * (D_A * (b ^ M + a ^ M)) := by
      exact_mod_cast hDeqZ
    -- Exact `C₀` factorization
    set C₀Z : ℤ := (b : ℤ) ^ M * (patCarry A : ℤ) + (a : ℤ) ^ M * (patCarry B : ℤ) +
      ((b : ℤ) - (a : ℤ)) * ((patCarry B : ℤ) - (patCarry A : ℤ)) * bitWeight (a : ℤ) (b : ℤ) ε
    have hCeqZ : (patCarry T : ℤ) = (G : ℤ) * C₀Z := by
      dsimp only [T, valCompPairWord]
      rw [patCarry_append_27b, hcnt2.1, hcnt1.2, List.length_map]
      push_cast
      rw [patCarry_valBlockWord hL hS ε, patCarry_valBlockWord hL hS (ε.map (!·)), List.length_map]
      have hsum := bitWeight_add_comp (a : ℤ) (b : ℤ) ε
      have hcomp : bitWeight (a : ℤ) (b : ℤ) (ε.map (!·)) = (G : ℤ) - bitWeight (a : ℤ) (b : ℤ) ε := by
        have hGcast : (G : ℤ) = geomPow (a : ℤ) (b : ℤ) M := geomPowNat_cast a b M
        dsimp only [M] at hGcast ⊢; linarith
      have hbM : (3 : ℤ) ^ (M * k) = (b : ℤ) ^ M := by
        dsimp only [b, k]; push_cast; rw [pow_mul']
      have haM : (2 : ℤ) ^ (M * s) = (a : ℤ) ^ M := by
        dsimp only [a, s]; push_cast; rw [pow_mul']
      have hGcast : geomPow ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) M = (G : ℤ) := by
        have := geomPowNat_cast a b M
        dsimp only [a, b] at this; push_cast at this; exact this.symm
      have ha_eq : (2 : ℤ) ^ s = (a : ℤ) := by dsimp only [a]; push_cast; rfl
      have hb_eq : (3 : ℤ) ^ k = (b : ℤ) := by dsimp only [b]; push_cast; rfl
      change (3 : ℤ) ^ (M * k) * _ + (2 : ℤ) ^ (M * s) * _ = (G : ℤ) * C₀Z
      rw [hbM, haM, ha_eq, hb_eq]
      have hGcast' : geomPow (a : ℤ) (b : ℤ) M = (G : ℤ) := (geomPowNat_cast a b M).symm
      rw [hGcast', hcomp]
      dsimp only [C₀Z]
      linear_combination -((patCarry B : ℤ) - (patCarry A : ℤ)) * bitWeight (a : ℤ) (b : ℤ) ε * hgmZ
    have hbd1 := patCarry_valBlockWord_bounds hL hS ε
    have hbd2 := patCarry_valBlockWord_bounds hL hS (ε.map (!·))
    have hCexpand : (patCarry T : ℤ) =
        (b : ℤ) ^ M * (patCarry (valBlockWord A B ε) : ℤ) +
        (a : ℤ) ^ M * (patCarry (valBlockWord A B (ε.map (!·))) : ℤ) := by
      dsimp only [T, valCompPairWord]
      rw [patCarry_append_27b, hcnt2.1, hcnt1.2, List.length_map]
      push_cast
      have hbM : (3 : ℤ) ^ (M * k) = (b : ℤ) ^ M := by dsimp only [b, k]; push_cast; rw [pow_mul']
      have haM : (2 : ℤ) ^ (M * s) = (a : ℤ) ^ M := by dsimp only [a, s]; push_cast; rw [pow_mul']
      change (3 : ℤ) ^ (M * k) * _ + (2 : ℤ) ^ (M * s) * _ = _
      rw [hbM, haM]
    have hGZ_pos : (0 : ℤ) < (G : ℤ) := by exact_mod_cast hG_pos
    have hGcast' : geomPow ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) M = (G : ℤ) := by
      have := geomPowNat_cast a b M; dsimp only [a, b] at this; push_cast at this; exact this.symm
    have hC0_loZ : (C_min : ℤ) * ((b : ℤ) ^ M + (a : ℤ) ^ M) ≤ C₀Z := by
      apply le_of_mul_le_mul_left _ hGZ_pos
      rw [← hCeqZ, hCexpand]
      have h1 : (b : ℤ) ^ M * ((C_min : ℤ) * (G : ℤ)) ≤
          (b : ℤ) ^ M * (patCarry (valBlockWord A B ε) : ℤ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hbd1.1; dsimp only [C_min, s, k, M] at *; rw [hGcast'] at this; simpa [Nat.cast_min] using this
      have h2 : (a : ℤ) ^ M * ((C_min : ℤ) * (G : ℤ)) ≤
          (a : ℤ) ^ M * (patCarry (valBlockWord A B (ε.map (!·))) : ℤ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hbd2.1; rw [List.length_map] at this
        dsimp only [C_min, s, k, M] at *; rw [hGcast'] at this; simpa [Nat.cast_min] using this
      linarith
    have hC0_hiZ : C₀Z ≤ (C_max : ℤ) * ((b : ℤ) ^ M + (a : ℤ) ^ M) := by
      apply le_of_mul_le_mul_left _ hGZ_pos
      rw [← hCeqZ, hCexpand]
      have h1 : (b : ℤ) ^ M * (patCarry (valBlockWord A B ε) : ℤ) ≤
          (b : ℤ) ^ M * ((C_max : ℤ) * (G : ℤ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hbd1.2; dsimp only [C_max, s, k, M] at *; rw [hGcast'] at this; simpa [Nat.cast_max] using this
      have h2 : (a : ℤ) ^ M * (patCarry (valBlockWord A B (ε.map (!·))) : ℤ) ≤
          (a : ℤ) ^ M * ((C_max : ℤ) * (G : ℤ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hbd2.2; rw [List.length_map] at this
        dsimp only [C_max, s, k, M] at *; rw [hGcast'] at this; simpa [Nat.cast_max] using this
      linarith
    have hC₀_nn : 0 ≤ C₀Z := le_trans (by positivity) hC0_loZ
    set C₀ : ℕ := C₀Z.toNat
    have hC₀_cast : (C₀ : ℤ) = C₀Z := Int.toNat_of_nonneg hC₀_nn
    have hCeq : patCarry T = G * C₀ := by
      have : (patCarry T : ℤ) = ((G * C₀ : ℕ) : ℤ) := by
        push_cast; rw [hC₀_cast]; exact hCeqZ
      exact_mod_cast this
    have hC0_lo : C_min * (b ^ M + a ^ M) ≤ C₀ := by
      have : ((C_min * (b ^ M + a ^ M) : ℕ) : ℤ) ≤ (C₀ : ℤ) := by
        push_cast; rw [hC₀_cast]; exact hC0_loZ
      exact_mod_cast this
    have hC0_hi : C₀ ≤ C_max * (b ^ M + a ^ M) := by
      have : (C₀ : ℤ) ≤ ((C_max * (b ^ M + a ^ M) : ℕ) : ℤ) := by
        push_cast; rw [hC₀_cast]; exact hC0_hiZ
      exact_mod_cast this
    have hgcd : G ∣ Nat.gcd (3 ^ T.length - 2 ^ T.sum) (patCarry T) :=
      Nat.dvd_gcd ⟨D_A * (b ^ M + a ^ M), hDeq⟩ ⟨C₀, hCeq⟩
    exact ⟨hG_pos, hT_ne, hT_pos, hT_len, hT_sum, h23, hDeq, ⟨C₀, hCeq, hC0_lo, hC0_hi⟩, hgcd⟩
  -- Part 2: `2^M` distinctness
  have hpart2 : ∀ M : ℕ, ((boolListsOfLen M).image (valCompPairWord A B)).card = 2 ^ M := by
    intro M
    rw [Finset.card_image_of_injOn]
    · exact boolListsOfLen_card M
    · intro ε₁ h₁ ε₂ h₂ heq
      unfold valCompPairWord at heq
      have hlen : ε₁.length = ε₂.length :=
        (boolListsOfLen_mem_length h₁).trans (boolListsOfLen_mem_length h₂).symm
      have hl1 : (valBlockWord A B ε₁).length = (valBlockWord A B ε₂).length := by
        rw [(valBlockWord_counts hL hS ε₁).1, (valBlockWord_counts hL hS ε₂).1, hlen]
      exact valBlockWord_injective hL hne hlen (List.append_inj heq hl1).1
  -- Part 3: Strict non-squareness
  have hpart3 : ∀ ε : List Bool, ε ≠ [] → ∀ u : List ℕ, valCompPairWord A B ε ≠ u ++ u := by
    intro ε hε u heq
    unfold valCompPairWord at heq
    have hl_half : (valBlockWord A B ε).length = (valBlockWord A B (ε.map (!·))).length := by
      rw [(valBlockWord_counts hL hS ε).1, (valBlockWord_counts hL hS (ε.map (!·))).1, List.length_map]
    have hlen_tot := congrArg List.length heq
    rw [List.length_append, List.length_append, hl_half] at hlen_tot
    have hl_u : (valBlockWord A B ε).length = u.length := by omega
    obtain ⟨h1, h2⟩ := List.append_inj heq hl_u
    have hbw : valBlockWord A B ε = valBlockWord A B (ε.map (!·)) := h1.trans h2.symm
    have hbits : ε = ε.map (!·) := valBlockWord_injective hL hne (List.length_map _).symm hbw
    cases ε with
    | nil => exact absurd rfl hε
    | cons b rest =>
      simp only [List.map_cons, List.cons.injEq] at hbits
      cases b <;> cases hbits.1
  -- Part 4: Complete non-powerness when `A.length = 2^t` and `ε.length = 2^m`
  have hpart4 : ∀ (t m : ℕ) (ε : List Bool), A.length = 2 ^ t → ε.length = 2 ^ m →
      ∀ (p : List ℕ) (r : ℕ), 2 ≤ r → valCompPairWord A B ε ≠ valWordPow p r := by
    intro t m ε hAL hM p r hr heq
    have hlen := congrArg List.length heq
    have hcomp_len : (valCompPairWord A B ε).length = 2 ^ (m + t + 1) := by
      unfold valCompPairWord
      rw [List.length_append, (valBlockWord_counts hL hS ε).1,
          (valBlockWord_counts hL hS (ε.map (!·))).1, List.length_map, hM, hAL]
      rw [pow_succ, pow_add]; ring
    rw [hcomp_len, valWordPow_length] at hlen
    have hr_dvd : r ∣ 2 ^ (m + t + 1) := ⟨p.length, hlen⟩
    have h2_dvd : 2 ∣ r := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hr_dvd with ⟨j, -, rfl⟩
      cases j with
      | zero => simp at hr
      | succ j' => exact ⟨2 ^ j', by rw [pow_succ']⟩
    rcases h2_dvd with ⟨q, rfl⟩
    have hsq : valWordPow p (2 * q) = valWordPow p q ++ valWordPow p q := by
      rw [two_mul, valWordPow_add]
    rw [hsq] at heq
    have hεne : ε ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hM
      have : 0 < 2 ^ m := Nat.two_pow_pos m
      omega
    exact hpart3 ε hεne (valWordPow p q) heq
  -- Part 5: Thue–Morse cube-free link
  have hpart5 : ∀ n : ℕ, valThueMorseWord A B (n + 1) = valCompPairWord A B (thueMorseBits n) ∧
      ¬ HasOverlap (thueMorseBits (n + 1)) ∧
      (∀ pre suf u : List Bool, u ≠ [] → thueMorseBits (n + 1) ≠ pre ++ u ++ u ++ u ++ suf) := by
    intro n
    refine ⟨?_, thueMorseBits_overlap_free (n + 1), thueMorseBits_cube_free (n + 1)⟩
    rw [valThueMorseWord, thueMorseBits, valCompPairWord, valBlockWord_append]
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-- **Pillar 2.3 Flagship — Unconditional Linear Cap & `O(log K)` Polynomial Cap on Completely
Aperiodic `2^M` Complemented-Pair & Cube-Free Thue–Morse Valuation Words (`divergent_aperiodic_compPair_and_thueMorse_cap`):**
For EVERY odd `x₀` (`x₀ % 2 = 1`) and ANY distinct same-signature expanding blocks `A, B : List ℕ`
(`k = A.length`, `s = A.sum`, `D_A = 3^k - 2^s > 0`, `C_max = max (patCarry A) (patCarry B)`):
1. **Exact `ε`-Independent Orbit-Coupled Bound (ALL `2^M` words & Thue–Morse simultaneously!):**
   `syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε` forces
   `2 ^ (2 * M * s) ≤ (D_A * syrOdd x₀ K + C_max) * 3 ^ (M * k)` AND
   `2 ^ (2 * M * s + K) ≤ (D_A * (x₀ + 1) + C_max) * 3 ^ (M * k + K)`;
2. **Unconditional Linear Cap (ALL odd orbits, ZERO `c_∞` or divergence hypothesis!):**
   `0 < 2 * s - k * log₂ 3`, and for EVERY `ε_tol > 0`, eventually across ALL `2^M` words `ε`
   (including cube-free Thue–Morse `valThueMorseWord A B (n + 1)` with `M = 2 ^ n`):
   `M * (2 * s - k * log₂ 3) ≤ (log₂ 3 - 1 + ε_tol) * K`;
3. **`O(log K)` Cap on Polynomial-Growth Divergent Orbits:**
   Under `x_K ≤ C₀ * (K + 1)^d`, EVERY realized `valCompPairWord A B ε` satisfies
   `M * (2 * s - k * log₂ 3) ≤ d * log₂(K + 1) + log₂((D_A + C_max) * C₀)`;
4. **Concrete Instantiations:** `[1, 2]` / `[2, 1]` (`k = 2, s = 3, D_A = 1, C_max = 7`) AND
   `[1, 1, 2]` / `[2, 1, 1]` (`k = 3, s = 4, D_A = 11, C_max = 29, G_M = (27^M - 16^M) / 11`)! -/
theorem divergent_aperiodic_compPair_and_thueMorse_cap {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    (∀ {A B : List ℕ}, A ≠ [] → A.length = B.length → A.sum = B.sum → A ≠ B →
      (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B, 1 ≤ b) → 2 ^ A.sum < 3 ^ A.length →
      let k := A.length
      let s := A.sum
      let D_A := 3 ^ k - 2 ^ s
      let C_max := max (patCarry A) (patCarry B)
      (0 < 2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ∧
      (∀ (ε : List Bool) (K : ℕ), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        2 ^ (2 * ε.length * s) ≤ (D_A * syrOdd x₀ K + C_max) * 3 ^ (ε.length * k) ∧
        2 ^ (2 * ε.length * s + K) ≤ (D_A * (x₀ + 1) + C_max) * 3 ^ (ε.length * k + K)) ∧
      (∀ ε_tol : ℝ, 0 < ε_tol → ∃ K₁ : ℕ, ∀ (K : ℕ) (ε : List Bool),
        K₁ ≤ K → 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (Real.log 3 / Real.log 2 - 1 + ε_tol) * (K : ℝ)) ∧
      (∀ (C₀ : ℝ) (d : ℕ), 0 < C₀ →
        (∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
        ∀ (K : ℕ) (ε : List Bool), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2)) ∧
    -- Concrete Instantiation 1: `[1, 2]` / `[2, 1]` (`k = 2, s = 3, D_A = 1, C_max = 7`) + Thue–Morse
    (∀ (n K : ℕ),
      syrValVec (syrOdd x₀ K) (valThueMorseWord [1, 2] [2, 1] (n + 1)).length =
        valThueMorseWord [1, 2] [2, 1] (n + 1) →
      2 ^ (6 * 2 ^ n) ≤ (syrOdd x₀ K + 7) * 3 ^ (2 * 2 ^ n) ∧
      2 ^ (6 * 2 ^ n + K) ≤ (x₀ + 8) * 3 ^ (2 * 2 ^ n + K)) ∧
    -- Concrete Instantiation 2: `[1, 1, 2]` / `[2, 1, 1]` (`k = 3, s = 4, D_A = 11, C_max = 29`) + Thue–Morse
    (∀ (n K : ℕ),
      syrValVec (syrOdd x₀ K) (valThueMorseWord [1, 1, 2] [2, 1, 1] (n + 1)).length =
        valThueMorseWord [1, 1, 2] [2, 1, 1] (n + 1) →
      2 ^ (8 * 2 ^ n) ≤ (11 * syrOdd x₀ K + 29) * 3 ^ (3 * 2 ^ n) ∧
      2 ^ (8 * 2 ^ n + K) ≤ (11 * (x₀ + 1) + 29) * 3 ^ (3 * 2 ^ n + K)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have hgen : ∀ {A B : List ℕ}, A ≠ [] → A.length = B.length → A.sum = B.sum → A ≠ B →
      (∀ a ∈ A, 1 ≤ a) → (∀ b ∈ B, 1 ≤ b) → 2 ^ A.sum < 3 ^ A.length →
      let k := A.length
      let s := A.sum
      let D_A := 3 ^ k - 2 ^ s
      let C_max := max (patCarry A) (patCarry B)
      (0 < 2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ∧
      (∀ (ε : List Bool) (K : ℕ), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        2 ^ (2 * ε.length * s) ≤ (D_A * syrOdd x₀ K + C_max) * 3 ^ (ε.length * k) ∧
        2 ^ (2 * ε.length * s + K) ≤ (D_A * (x₀ + 1) + C_max) * 3 ^ (ε.length * k + K)) ∧
      (∀ ε_tol : ℝ, 0 < ε_tol → ∃ K₁ : ℕ, ∀ (K : ℕ) (ε : List Bool),
        K₁ ≤ K → 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (Real.log 3 / Real.log 2 - 1 + ε_tol) * (K : ℝ)) ∧
      (∀ (C₀ : ℝ) (d : ℕ), 0 < C₀ →
        (∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
        ∀ (K : ℕ) (ε : List Bool), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2) := by
    intro A B hAne hL hS hne hApos hBpos hexp
    dsimp only
    set k := A.length
    set s := A.sum
    set a := 2 ^ s
    set b := 3 ^ k
    set D_A := b - a
    set C_max := max (patCarry A) (patCarry B)
    have hk_pos : 1 ≤ k := List.length_pos_iff.mpr hAne
    have hs_ge_k : k ≤ s := list_len_le_sum_of_pos_27b hApos
    have hD_pos : 0 < D_A := by dsimp only [D_A, b, a]; omega
    have hCmax_pos : 0 < C_max :=
      lt_of_lt_of_le (patCarry_pos_and_odd_27b hAne hApos).1 (le_max_left _ _)
    -- `2 * s - k * log₂ 3 > 0` because `s ≥ k` and `log₂ 3 < 8 / 5 < 2`!
    have hcoef_pos : 0 < 2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2) := by
      have h85 := log2_three_lt_eight_fifths
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hskR : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_k
      nlinarith
    have hfact := (valCompPairWord_geom_gcd_and_aperiodicity hAne hL hS hne hApos hBpos hexp).1
    -- Exact orbit-coupled & unconditional-ceiling `ℕ` inequalities
    have hlock_nat : ∀ (ε : List Bool) (K : ℕ), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        2 ^ (2 * ε.length * s) ≤ (D_A * syrOdd x₀ K + C_max) * 3 ^ (ε.length * k) ∧
        2 ^ (2 * ε.length * s + K) ≤ (D_A * (x₀ + 1) + C_max) * 3 ^ (ε.length * k + K) := by
      intro ε K hM hreal
      set M := ε.length
      set T := valCompPairWord A B ε
      set G := geomPowNat a b M
      obtain ⟨hG_pos, hT_ne, hT_pos, hT_len, hT_sum, hT_exp, hDeq, ⟨C₀, hCeq, -, hC0_hi⟩, -⟩ :=
        hfact ε hM
      have hred := divergent_reduced_subword_integrality_lock hx₀ hT_ne hT_pos hT_exp hG_pos hDeq hCeq hreal
      have hle1 : 2 ^ (T.sum + 1) ≤ D_A * (b ^ M + a ^ M) * syrOdd x₀ K + C₀ := hred.2.2.2.1.1
      have hba_le : b ^ M + a ^ M ≤ 2 * b ^ M := by
        have h1 : a ^ M ≤ b ^ M := Nat.pow_le_pow_left hexp.le M
        omega
      have h3Mk : b ^ M = 3 ^ (M * k) := by dsimp only [b]; rw [← pow_mul, mul_comm]
      have h2_le : 2 * 2 ^ (2 * M * s) ≤ 2 * ((D_A * syrOdd x₀ K + C_max) * 3 ^ (M * k)) := by
        calc 2 * 2 ^ (2 * M * s)
            = 2 ^ (T.sum + 1) := by rw [hT_sum, pow_succ']
          _ ≤ D_A * (b ^ M + a ^ M) * syrOdd x₀ K + C₀ := hle1
          _ ≤ D_A * (b ^ M + a ^ M) * syrOdd x₀ K + C_max * (b ^ M + a ^ M) :=
                Nat.add_le_add_left hC0_hi _
          _ = (D_A * syrOdd x₀ K + C_max) * (b ^ M + a ^ M) := by ring
          _ ≤ (D_A * syrOdd x₀ K + C_max) * (2 * b ^ M) := Nat.mul_le_mul_left _ hba_le
          _ = 2 * ((D_A * syrOdd x₀ K + C_max) * 3 ^ (M * k)) := by rw [h3Mk]; ring
      have hbound1 : 2 ^ (2 * M * s) ≤ (D_A * syrOdd x₀ K + C_max) * 3 ^ (M * k) :=
        Nat.le_of_mul_le_mul_left h2_le (by decide)
      have hceil := (syr_unconditional_growth_ceiling hx₀ K).1
      have h2le3 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
      have hbound2 : 2 ^ (2 * M * s + K) ≤ (D_A * (x₀ + 1) + C_max) * 3 ^ (M * k + K) := by
        calc 2 ^ (2 * M * s + K)
            = 2 ^ K * 2 ^ (2 * M * s) := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ K * ((D_A * syrOdd x₀ K + C_max) * 3 ^ (M * k)) := Nat.mul_le_mul_left _ hbound1
          _ = (D_A * (2 ^ K * syrOdd x₀ K) + C_max * 2 ^ K) * 3 ^ (M * k) := by ring
          _ ≤ (D_A * (3 ^ K * (x₀ + 1)) + C_max * 3 ^ K) * 3 ^ (M * k) := by
              have h1 : 2 ^ K * syrOdd x₀ K ≤ 3 ^ K * (x₀ + 1) :=
                le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hceil
              exact Nat.mul_le_mul_right _
                (Nat.add_le_add (Nat.mul_le_mul_left D_A h1) (Nat.mul_le_mul_left C_max h2le3))
          _ = (D_A * (x₀ + 1) + C_max) * (3 ^ (M * k) * 3 ^ K) := by ring
          _ = (D_A * (x₀ + 1) + C_max) * 3 ^ (M * k + K) := by rw [← pow_add]
      exact ⟨hbound1, hbound2⟩
    -- Unconditional linear cap
    have hlin : ∀ ε_tol : ℝ, 0 < ε_tol → ∃ K₁ : ℕ, ∀ (K : ℕ) (ε : List Bool),
        K₁ ≤ K → 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (Real.log 3 / Real.log 2 - 1 + ε_tol) * (K : ℝ) := by
      intro ε_tol hε
      set E : ℕ := D_A * (x₀ + 1) + C_max
      have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (Real.log (E : ℝ) / (ε_tol * Real.log 2))
      refine ⟨max K₁ 1, fun K ε hK hM hreal => ?_⟩
      have hb2 := (hlock_nat ε K hM hreal).2
      have hb2R : (2 : ℝ) ^ (2 * ε.length * s + K) ≤ (E : ℝ) * (3 : ℝ) ^ (ε.length * k + K) := by
        exact_mod_cast hb2
      have hl := Real.log_le_log (by positivity) hb2R
      rw [Real.log_pow, Real.log_mul hE_pos.ne' (by positivity), Real.log_pow] at hl
      push_cast at hl
      have hK_gt : Real.log (E : ℝ) / (ε_tol * Real.log 2) < (K : ℝ) := by
        have : (K₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hK
        linarith
      have hlogE_lt : Real.log (E : ℝ) < ε_tol * Real.log 2 * (K : ℝ) := by
        have := (div_lt_iff₀ (mul_pos hε hlog2_pos)).mp hK_gt
        linarith
      have hmul : (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 ≤
          (Real.log 3 / Real.log 2 - 1 + ε_tol) * (K : ℝ) * Real.log 2 := by
        have h3 : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 :=
          div_mul_cancel₀ _ hlog2_pos.ne'
        have hlhs : (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
            2 * (ε.length : ℝ) * (s : ℝ) * Real.log 2 - (ε.length : ℝ) * (k : ℝ) * Real.log 3 := by
          calc _ = 2 * (ε.length : ℝ) * (s : ℝ) * Real.log 2 -
                (ε.length : ℝ) * (k : ℝ) * (Real.log 3 / Real.log 2 * Real.log 2) := by ring
            _ = _ := by rw [h3]
        have hrhs : (Real.log 3 / Real.log 2 - 1 + ε_tol) * (K : ℝ) * Real.log 2 =
            (K : ℝ) * Real.log 3 - (K : ℝ) * Real.log 2 + ε_tol * Real.log 2 * (K : ℝ) := by
          calc _ = (K : ℝ) * (Real.log 3 / Real.log 2 * Real.log 2) - (K : ℝ) * Real.log 2 +
                ε_tol * Real.log 2 * (K : ℝ) := by ring
            _ = _ := by rw [h3]
        rw [hlhs, hrhs]
        linarith
      exact le_of_mul_le_mul_right hmul hlog2_pos
    -- `O(log K)` cap on polynomial-growth orbits
    have hpoly_cap : ∀ (C₀ : ℝ) (d : ℕ), 0 < C₀ →
        (∀ K : ℕ, (syrOdd x₀ K : ℝ) ≤ C₀ * ((K + 1 : ℕ) : ℝ) ^ d) →
        ∀ (K : ℕ) (ε : List Bool), 1 ≤ ε.length →
        syrValVec (syrOdd x₀ K) (valCompPairWord A B ε).length = valCompPairWord A B ε →
        (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2 := by
      intro C₀ d hC₀ hpoly K ε hM hreal
      have hb1 := (hlock_nat ε K hM hreal).1
      have hxk_pos : 0 < syrOdd x₀ K := syrOdd_pos_27b hx₀ K
      have hb1' : 2 ^ (2 * ε.length * s) ≤ (D_A + C_max) * syrOdd x₀ K * 3 ^ (ε.length * k) := by
        have h1 : D_A * syrOdd x₀ K + C_max ≤ (D_A + C_max) * syrOdd x₀ K := by nlinarith
        exact le_trans hb1 (Nat.mul_le_mul_right _ h1)
      have hDC_pos : (0 : ℝ) < ((D_A + C_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_A + C_max)
      have hb1R : (2 : ℝ) ^ (2 * ε.length * s) ≤
          (((D_A + C_max : ℕ) : ℝ) * C₀ * ((K + 1 : ℕ) : ℝ) ^ d) * (3 : ℝ) ^ (ε.length * k) := by
        have h1 : (2 : ℝ) ^ (2 * ε.length * s) ≤
            ((D_A + C_max : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) * (3 : ℝ) ^ (ε.length * k) := by
          exact_mod_cast hb1'
        have h2 : ((D_A + C_max : ℕ) : ℝ) * (syrOdd x₀ K : ℝ) ≤
            ((D_A + C_max : ℕ) : ℝ) * (C₀ * ((K + 1 : ℕ) : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left (hpoly K) hDC_pos.le
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (ε.length * k))
        linarith
      have hl := Real.log_le_log (by positivity) hb1R
      have hKp1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ d := by positivity
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hKp1_pos.ne', Real.log_pow, Real.log_pow,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hl
      have hmul : (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 ≤
          ((d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2) * Real.log 2 := by
        have h3 : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 :=
          div_mul_cancel₀ _ hlog2_pos.ne'
        have h4 : Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2 * Real.log 2 = Real.log ((K + 1 : ℕ) : ℝ) :=
          div_mul_cancel₀ _ hlog2_pos.ne'
        have h5 : Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2 * Real.log 2 =
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) :=
          div_mul_cancel₀ _ hlog2_pos.ne'
        have hlhs : (ε.length : ℝ) * (2 * (s : ℝ) - (k : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
            2 * (ε.length : ℝ) * (s : ℝ) * Real.log 2 - (ε.length : ℝ) * (k : ℝ) * Real.log 3 := by
          calc _ = 2 * (ε.length : ℝ) * (s : ℝ) * Real.log 2 -
                (ε.length : ℝ) * (k : ℝ) * (Real.log 3 / Real.log 2 * Real.log 2) := by ring
            _ = _ := by rw [h3]
        have hrhs : ((d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2) +
            Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2) * Real.log 2 =
            (d : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) + Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) := by
          calc _ = (d : ℝ) * (Real.log ((K + 1 : ℕ) : ℝ) / Real.log 2 * Real.log 2) +
                Real.log (((D_A + C_max : ℕ) : ℝ) * C₀) / Real.log 2 * Real.log 2 := by ring
            _ = _ := by rw [h4, h5]
        rw [hlhs, hrhs]
        linarith
      exact le_of_mul_le_mul_right hmul hlog2_pos
    exact ⟨hcoef_pos, hlock_nat, hlin, hpoly_cap⟩
  refine ⟨@hgen, ?_, ?_⟩
  · -- Concrete Instantiation 1: `[1, 2]` / `[2, 1]` + cube-free Thue–Morse
    intro n K hreal
    have htm_eq : valThueMorseWord [1, 2] [2, 1] (n + 1) =
        valCompPairWord [1, 2] [2, 1] (thueMorseBits n) :=
      ((valCompPairWord_geom_gcd_and_aperiodicity (A := [1, 2]) (B := [2, 1])
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by decide)).2.2.2.2 n).1
    rw [htm_eq] at hreal
    have hM : 1 ≤ (thueMorseBits n).length := by
      rw [thueMorseBits_length]; exact Nat.one_le_two_pow
    have hinst := (hgen (A := [1, 2]) (B := [2, 1])
      (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by decide)).2.1
      (thueMorseBits n) K hM hreal
    rw [thueMorseBits_length] at hinst
    have hlen : ([1, 2] : List ℕ).length = 2 := by decide
    have hsum : ([1, 2] : List ℕ).sum = 3 := by decide
    have hDA : 3 ^ ([1, 2] : List ℕ).length - 2 ^ ([1, 2] : List ℕ).sum = 1 := by decide
    have hCmax : max (patCarry [1, 2]) (patCarry [2, 1]) = 7 := by decide
    rw [hDA, hCmax, hlen, hsum] at hinst
    exact ⟨by simpa [show 2 * 2 ^ n * 3 = 6 * 2 ^ n by ring, show 2 ^ n * 2 = 2 * 2 ^ n by ring] using hinst.1,
      by simpa [show 2 * 2 ^ n * 3 = 6 * 2 ^ n by ring, show 2 ^ n * 2 = 2 * 2 ^ n by ring,
        show 1 * (x₀ + 1) + 7 = x₀ + 8 by omega] using hinst.2⟩
  · -- Concrete Instantiation 2: `[1, 1, 2]` / `[2, 1, 1]` + cube-free Thue–Morse
    intro n K hreal
    have htm_eq : valThueMorseWord [1, 1, 2] [2, 1, 1] (n + 1) =
        valCompPairWord [1, 1, 2] [2, 1, 1] (thueMorseBits n) :=
      ((valCompPairWord_geom_gcd_and_aperiodicity (A := [1, 1, 2]) (B := [2, 1, 1])
        (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by decide)).2.2.2.2 n).1
    rw [htm_eq] at hreal
    have hM : 1 ≤ (thueMorseBits n).length := by
      rw [thueMorseBits_length]; exact Nat.one_le_two_pow
    have hinst := (hgen (A := [1, 1, 2]) (B := [2, 1, 1])
      (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by decide)).2.1
      (thueMorseBits n) K hM hreal
    rw [thueMorseBits_length] at hinst
    have hlen : ([1, 1, 2] : List ℕ).length = 3 := by decide
    have hsum : ([1, 1, 2] : List ℕ).sum = 4 := by decide
    have hDA : 3 ^ ([1, 1, 2] : List ℕ).length - 2 ^ ([1, 1, 2] : List ℕ).sum = 11 := by decide
    have hCmax : max (patCarry [1, 1, 2]) (patCarry [2, 1, 1]) = 29 := by decide
    rw [hDA, hCmax, hlen, hsum] at hinst
    exact ⟨by simpa [show 2 * 2 ^ n * 4 = 8 * 2 ^ n by ring, show 2 ^ n * 3 = 3 * 2 ^ n by ring] using hinst.1,
      by simpa [show 2 * 2 ^ n * 4 = 8 * 2 ^ n by ring, show 2 ^ n * 3 = 3 * 2 ^ n by ring] using hinst.2⟩

end Pillar2ReducedSubwordDivergentLocks

/-! ## Section 3: Pillar 3 — Uniform `O(1)` Sturmian-Like MSB-Carry Window Rigidity, Binary-Carry Syndeticity, `3n - 1` Contrast & Honest Wall -/

section Pillar3SturmianWindowRigidityAndHonestWall

/-- Number of MSB-carry odd steps inside the contiguous Syracuse window `[K, K + L)`. -/
def syrMsbWindow (x₀ K L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun j => isMsbCarryStep (syrOdd x₀ (K + j)) = true)).card

/-- MSB-carry indicator for the `3n - 1` map (`bitLen (3y - 1) = bitLen y + 2`). -/
def isMsbCarryStepMinus (y : ℕ) : Bool :=
  (y % 2 == 1) && decide (2 ^ (bitLen y + 1) ≤ 3 * y - 1)

/-- Cumulative MSB-carry odd-step count along the first `K` odd steps of `3n - 1`. -/
def syrMinusMsbCount (y₀ K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun j => isMsbCarryStepMinus (syrMinusIter j y₀) = true)).card

private theorem syrMsbCount_add_window {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K L : ℕ) :
    syrMsbCount x₀ (K + L) = syrMsbCount x₀ K + syrMsbWindow x₀ K L := by
  induction L with
  | zero => simp [syrMsbWindow]
  | succ L ih =>
    have h1 := (syr_collatz_counts_and_bitLen_conservation hx₀ (K + (L + 1))).2.2.1
    have h2 := (syr_collatz_counts_and_bitLen_conservation hx₀ (K + L)).2.2.1
    rw [h1, show K + (L + 1) = (K + L) + 1 by omega, Finset.range_add_one, Finset.filter_insert]
    unfold syrMsbWindow at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
      rw [← h2, ih]; omega
    · rw [← h2, ih]

/-- **Pillar 3.1 Flagship — Uniform `O(1)` Sturmian-Like MSB-Carry Window Rigidity (`divergent_msb_carry_window_rigidity`):**
On EVERY odd orbit with `c_∞ < ∞` (`Summable (syrTerm x₀)`), letting
`W_0 := Real.log (syrCInfty x₀) / Real.log 2 - bitLen x₀ + 2` and
`W_ceil := ⌈log₂(syrCInfty x₀)⌉ - bitLen x₀ + 2` (completely independent of `K` and `L`!):
1. `1 < W_0 ∧ W_0 ≤ W_ceil`,
2. Exact telescoping: `∀ K L, syrMsbCount x₀ (K + L) = syrMsbCount x₀ K + syrMsbWindow x₀ K L`,
3. **Uniform `O(1)` Window Rigidity:** for EVERY starting step `K : ℕ` and EVERY window length `L : ℕ`:
   `|(syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ) - L * (log₂ 3 - 1)| < W_0`
   AND `|(syrMsbWindow x₀ K L : ℝ) - L * (log₂ 3 - 1)| ≤ W_ceil`! -/
theorem divergent_msb_carry_window_rigidity {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hsum : Summable (syrTerm x₀)) :
    let W₀ : ℝ := Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 2
    let W_ceil : ℝ := ((Int.ceil (Real.log (syrCInfty x₀) / Real.log 2) : ℤ) : ℝ) - (bitLen x₀ : ℝ) + 2
    (1 < W₀ ∧ W₀ ≤ W_ceil) ∧
    (∀ K L : ℕ, syrMsbCount x₀ (K + L) = syrMsbCount x₀ K + syrMsbWindow x₀ K L) ∧
    (∀ K L : ℕ,
      |((syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ)) -
          (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < W₀ ∧
      |(syrMsbWindow x₀ K L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| ≤ W_ceil) := by
  dsimp only
  set W₀ : ℝ := Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 2
  set W_ceil : ℝ := ((Int.ceil (Real.log (syrCInfty x₀) / Real.log 2) : ℤ) : ℝ) - (bitLen x₀ : ℝ) + 2
  have hlog2_pos : (0 : ℝ) < Real.log 2 := log_two_pos_27b
  have hlim := (divergent_c_infty_exists_iff hx₀).2.2.2 hsum
  have hx0_pos : 0 < x₀ := by omega
  have hW₀_gt1 : 1 < W₀ := by
    have hlo : (2 : ℝ) ^ (bitLen x₀ - 1) ≤ (x₀ : ℝ) := by
      exact_mod_cast two_pow_bitLen_sub_one_le hx0_pos
    have hlt_c : (2 : ℝ) ^ (bitLen x₀ - 1) < syrCInfty x₀ := lt_of_le_of_lt hlo hlim.2.1
    have hl := Real.log_lt_log (by positivity) hlt_c
    rw [Real.log_pow] at hl
    have hbl1 : 1 ≤ bitLen x₀ := bitLen_pos hx0_pos
    have hsub : ((bitLen x₀ - 1 : ℕ) : ℝ) = (bitLen x₀ : ℝ) - 1 := by
      rw [Nat.cast_sub hbl1, Nat.cast_one]
    rw [hsub] at hl
    have hdiv : (bitLen x₀ : ℝ) - 1 < Real.log (syrCInfty x₀) / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr hl
    dsimp only [W₀]; linarith
  have hW₀_le : W₀ ≤ W_ceil := by
    have hc : Real.log (syrCInfty x₀) / Real.log 2 ≤
        ((Int.ceil (Real.log (syrCInfty x₀) / Real.log 2) : ℤ) : ℝ) := Int.le_ceil _
    dsimp only [W₀, W_ceil]; linarith
  have htele := fun K L => syrMsbCount_add_window hx₀ K L
  have hdisc := (divergent_bitLen_msb_carry_and_mahler_coupling hx₀).2.2.1 hsum |>.1
  have hrig : ∀ K L : ℕ,
      |((syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ)) -
          (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < W₀ ∧
      |(syrMsbWindow x₀ K L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| ≤ W_ceil := by
    intro K L
    have h1 := hdisc (K + L)
    have h2 := hdisc K
    have hdiff : ((syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ)) -
        (L : ℝ) * (Real.log 3 / Real.log 2 - 1) =
        ((syrMsbCount x₀ (K + L) : ℝ) - ((K + L : ℕ) : ℝ) * (Real.log 3 / Real.log 2 - 1)) -
        ((syrMsbCount x₀ K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) := by
      push_cast; ring
    have hlt_W₀ : |((syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ)) -
        (L : ℝ) * (Real.log 3 / Real.log 2 - 1)| < W₀ := by
      rw [hdiff, abs_lt]
      dsimp only [W₀]
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hwin_eq : (syrMsbWindow x₀ K L : ℝ) = (syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ) := by
      have ht : (syrMsbCount x₀ (K + L) : ℝ) = (syrMsbCount x₀ K : ℝ) + (syrMsbWindow x₀ K L : ℝ) := by
        exact_mod_cast htele K L
      linarith
    exact ⟨hlt_W₀, by rw [hwin_eq]; linarith⟩
  exact ⟨⟨hW₀_gt1, hW₀_le⟩, htele, hrig⟩

/-- **Pillar 3.2 Flagship — No Long Carry-Sparse or Carry-Saturated Windows & Simultaneous Syndeticity (`divergent_no_long_carry_sparse_or_carry_saturated_windows`):**
On EVERY odd divergent orbit `x₀` with `c_∞ < ∞` (`Summable (syrTerm x₀)`), letting
`W₀ := Real.log (syrCInfty x₀) / Real.log 2 - bitLen x₀ + 2`:
1. **No long MSB-carry-free windows:** any contiguous window `[K, K + L)` with
   `∀ j < L, isMsbCarryStep (syrOdd x₀ (K + j)) = false` satisfies
   `L < W₀ / (log₂ 3 - 1)` AND `L < 2 * W₀`;
2. **No long carry-sparse / zero-adjacent-`1`-bit windows:** any contiguous window `[K, K + L)`
   with `∀ j < L, oddCarry (syrOdd x₀ (K + j)) = 1` (equivalently
   `∀ j < L, (syrOdd x₀ (K + j) &&& (syrOdd x₀ (K + j) / 2)) = 0`) satisfies
   `L < W₀ / (log₂ 3 - 1)` AND `L < 2 * W₀`;
3. **No long MSB-carry-saturated windows:** any contiguous window `[K, K + L)` with
   `∀ j < L, isMsbCarryStep (syrOdd x₀ (K + j)) = true` satisfies
   `L < W₀ / (2 - log₂ 3)` AND `L < (5 / 2) * W₀`;
4. **Simultaneous Bounded-Gap Syndeticity:** BOTH MSB-carry steps (with `oddCarry ≥ 3`, adjacent `1`-bits!)
   AND non-MSB-carry steps occur with uniformly bounded gaps (`≤ O(W₀)`) along the entire orbit! -/
theorem divergent_no_long_carry_sparse_or_carry_saturated_windows {x₀ : ℕ} (hx₀ : x₀ % 2 = 1)
    (hdiv : IsDivergentOrbit x₀) (hsum : Summable (syrTerm x₀)) :
    let W₀ : ℝ := Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 2
    (∀ K L : ℕ, (∀ j : ℕ, j < L → isMsbCarryStep (syrOdd x₀ (K + j)) = false) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀) ∧
    (∀ K L : ℕ, (∀ j : ℕ, j < L → oddCarry (syrOdd x₀ (K + j)) = 1) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀) ∧
    (∀ K L : ℕ, (∀ j : ℕ, j < L → (syrOdd x₀ (K + j) &&& (syrOdd x₀ (K + j) / 2)) = 0) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀) ∧
    (∀ K L : ℕ, (∀ j : ℕ, j < L → isMsbCarryStep (syrOdd x₀ (K + j)) = true) →
      (L : ℝ) < W₀ / (2 - Real.log 3 / Real.log 2) ∧ (L : ℝ) < (5 / 2 : ℝ) * W₀) ∧
    (∃ G_msb G_non : ℕ,
      (∀ K : ℕ, ∃ j : ℕ, j < G_msb ∧
        isMsbCarryStep (syrOdd x₀ (K + j)) = true ∧ 3 ≤ oddCarry (syrOdd x₀ (K + j))) ∧
      (∀ K : ℕ, ∃ j : ℕ, j < G_non ∧ isMsbCarryStep (syrOdd x₀ (K + j)) = false)) := by
  dsimp only
  set W₀ : ℝ := Real.log (syrCInfty x₀) / Real.log 2 - (bitLen x₀ : ℝ) + 2
  have hrig := divergent_msb_carry_window_rigidity hx₀ hsum
  have hW₀_pos : 0 < W₀ := by linarith [hrig.1.1]
  have hα_lo : (1 / 2 : ℝ) < Real.log 3 / Real.log 2 - 1 := by linarith [log2_three_gt_three_halves]
  have hα_pos : 0 < Real.log 3 / Real.log 2 - 1 := by linarith
  have hβ_lo : (2 / 5 : ℝ) < 2 - Real.log 3 / Real.log 2 := by linarith [log2_three_lt_eight_fifths]
  have hβ_pos : 0 < 2 - Real.log 3 / Real.log 2 := by linarith
  -- Divergent orbit never hits 1, so every MSB-carry step has `oddCarry ≥ 3`
  have hdiv_all : ∀ B : ℕ, ∃ T : ℕ, B ≤ Collatz.iter T x₀ := by
    intro B; obtain ⟨T, hT⟩ := hdiv B; exact ⟨T, hT.le⟩
  have hge3_all : ∀ j : ℕ, isMsbCarryStep (syrOdd x₀ j) = true → 3 ≤ oddCarry (syrOdd x₀ j) := by
    intro j hmsb
    have hanch := (syracuse_affine_identity hx₀ j).2.2
    change isMsbCarryStep (syrIter j x₀) = true at hmsb
    change 3 ≤ oddCarry (syrIter j x₀)
    rw [hanch] at hmsb ⊢
    exact (collatz_divergent_msb_carry_forcing (by omega : 0 < x₀) hdiv_all).2.2.2.1 _ hmsb
  -- Part 1: No long MSB-carry-free windows
  have hno_free : ∀ K L : ℕ, (∀ j : ℕ, j < L → isMsbCarryStep (syrOdd x₀ (K + j)) = false) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀ := by
    intro K L hfalse
    have hwin0 : syrMsbWindow x₀ K L = 0 := by
      unfold syrMsbWindow
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      have hf := hfalse j (Finset.mem_range.mp hj)
      rw [hf]; decide
    have htele := hrig.2.1 K L
    have hdiff0 : (syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ) = 0 := by
      have : syrMsbCount x₀ (K + L) = syrMsbCount x₀ K := by rw [htele, hwin0, add_zero]
      rw [this]; ring
    have hlt := (hrig.2.2 K L).1
    rw [hdiff0, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg L) hα_pos.le)] at hlt
    have h1 : (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) := (lt_div_iff₀ hα_pos).mpr hlt
    have h2 : (L : ℝ) < 2 * W₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    exact ⟨h1, h2⟩
  -- Part 2: No long `oddCarry = 1` windows
  have hno_carry1 : ∀ K L : ℕ, (∀ j : ℕ, j < L → oddCarry (syrOdd x₀ (K + j)) = 1) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀ := by
    intro K L hc1
    refine hno_free K L fun j hj => ?_
    cases h : isMsbCarryStep (syrOdd x₀ (K + j)) with
    | false => rfl
    | true =>
      have h3 := hge3_all (K + j) h
      have h1 := hc1 j hj
      omega
  -- Part 3: No long `(x &&& (x / 2)) = 0` windows
  have hno_sparse : ∀ K L : ℕ,
      (∀ j : ℕ, j < L → (syrOdd x₀ (K + j) &&& (syrOdd x₀ (K + j) / 2)) = 0) →
      (L : ℝ) < W₀ / (Real.log 3 / Real.log 2 - 1) ∧ (L : ℝ) < 2 * W₀ := by
    intro K L hsp
    exact hno_carry1 K L fun j hj => (oddCarry_eq_one_iff _).mpr (hsp j hj)
  -- Part 4: No long MSB-carry-saturated windows
  have hno_sat : ∀ K L : ℕ, (∀ j : ℕ, j < L → isMsbCarryStep (syrOdd x₀ (K + j)) = true) →
      (L : ℝ) < W₀ / (2 - Real.log 3 / Real.log 2) ∧ (L : ℝ) < (5 / 2 : ℝ) * W₀ := by
    intro K L htrue
    have hwinL : syrMsbWindow x₀ K L = L := by
      unfold syrMsbWindow
      have heq : (Finset.range L).filter (fun j => isMsbCarryStep (syrOdd x₀ (K + j)) = true) =
          Finset.range L := by
        rw [Finset.filter_eq_self]
        intro j hj; exact htrue j (Finset.mem_range.mp hj)
      rw [heq, Finset.card_range]
    have htele := hrig.2.1 K L
    have hdiffL : (syrMsbCount x₀ (K + L) : ℝ) - (syrMsbCount x₀ K : ℝ) = (L : ℝ) := by
      have : (syrMsbCount x₀ (K + L) : ℝ) = (syrMsbCount x₀ K : ℝ) + (L : ℝ) := by
        rw [htele, hwinL]; push_cast; rfl
      linarith
    have hlt := (hrig.2.2 K L).1
    rw [hdiffL] at hlt
    have hrew : (L : ℝ) - (L : ℝ) * (Real.log 3 / Real.log 2 - 1) =
        (L : ℝ) * (2 - Real.log 3 / Real.log 2) := by ring
    rw [hrew, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg L) hβ_pos.le)] at hlt
    have h1 : (L : ℝ) < W₀ / (2 - Real.log 3 / Real.log 2) := (lt_div_iff₀ hβ_pos).mpr hlt
    have h2 : (L : ℝ) < (5 / 2 : ℝ) * W₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    exact ⟨h1, h2⟩
  -- Part 5: Simultaneous bounded-gap syndeticity
  have hsynd : ∃ G_msb G_non : ℕ,
      (∀ K : ℕ, ∃ j : ℕ, j < G_msb ∧
        isMsbCarryStep (syrOdd x₀ (K + j)) = true ∧ 3 ≤ oddCarry (syrOdd x₀ (K + j))) ∧
      (∀ K : ℕ, ∃ j : ℕ, j < G_non ∧ isMsbCarryStep (syrOdd x₀ (K + j)) = false) := by
    obtain ⟨G_msb, hG_msb⟩ := exists_nat_gt (2 * W₀)
    obtain ⟨G_non, hG_non⟩ := exists_nat_gt ((5 / 2 : ℝ) * W₀)
    refine ⟨G_msb, G_non, ?_, ?_⟩
    · intro K
      by_contra hnone
      push Not at hnone
      have hfalse : ∀ j : ℕ, j < G_msb → isMsbCarryStep (syrOdd x₀ (K + j)) = false := by
        intro j hj
        cases h : isMsbCarryStep (syrOdd x₀ (K + j)) with
        | false => rfl
        | true => exact absurd (hge3_all (K + j) h) (by have := hnone j hj h; omega)
      have hlt := (hno_free K G_msb hfalse).2
      linarith
    · intro K
      by_contra hnone
      push Not at hnone
      have htrue : ∀ j : ℕ, j < G_non → isMsbCarryStep (syrOdd x₀ (K + j)) = true := by
        intro j hj
        cases h : isMsbCarryStep (syrOdd x₀ (K + j)) with
        | true => rfl
        | false => exact absurd h (hnone j hj)
      have hlt := (hno_sat K G_non htrue).2
      linarith
  exact ⟨hno_free, hno_carry1, hno_sparse, hno_sat, hsynd⟩

/-! ### 3.3 Exact `3n - 1` `5`-Cycle Contrast & Honest Test-15 Wall on Exponential `aperSeq` -/

private theorem syrMinus_five_eval : syrMinus 5 = 7 ∧ syrMinus 7 = 5 := by
  have h14 : twoVal 14 = 1 := by
    rw [show (14 : ℕ) = 2 * 7 by decide, twoVal_two_mul_27b (by decide), twoVal_of_odd_27b (by decide)]
  have h20 : twoVal 20 = 2 := by
    rw [show (20 : ℕ) = 2 * 10 by decide, twoVal_two_mul_27b (by decide),
        show (10 : ℕ) = 2 * 5 by decide, twoVal_two_mul_27b (by decide), twoVal_of_odd_27b (by decide)]
  refine ⟨?_, ?_⟩
  · unfold syrMinus syrMinusVal
    rw [show 3 * 5 - 1 = 14 by decide, h14]; decide
  · unfold syrMinus syrMinusVal
    rw [show 3 * 7 - 1 = 20 by decide, h20]; decide

private theorem syrMinusIter_five_cycle (j : ℕ) :
    syrMinusIter j 5 = if j % 2 = 0 then 5 else 7 := by
  have hsucc : ∀ n y : ℕ, syrMinusIter (n + 1) y = syrMinus (syrMinusIter n y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ihn => intro y; exact ihn (syrMinus y)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hsucc j 5, ih]
    by_cases hj : j % 2 = 0
    · have hodd : (j + 1) % 2 ≠ 0 := by omega
      simp [hj, hodd, syrMinus_five_eval.1]
    · have hev : (j + 1) % 2 = 0 := by omega
      simp [hj, hev, syrMinus_five_eval.2]

/-- **Pillar 3.3 Flagship — Exact `3n - 1` Contrast & Honest Test-15 Wall (`wave27b_honest_wall`):**
1. **Exact `3n - 1` `5`-Cycle Contrast:**
   - `syrMinus 5 = 7`, `syrMinus 7 = 5`, `isMsbCarryStepMinus 5 = false`, `isMsbCarryStepMinus 7 = true`,
   - Exact count: `∀ K, syrMinusMsbCount 5 K = K / 2`,
   - Exact density `1 / 2 ≠ log₂ 3 - 1`: `Tendsto (fun K => syrMinusMsbCount 5 K / K) atTop (nhds (1 / 2))`,
   - Linear divergence to `-∞` away from `K * (log₂ 3 - 1)`:
     `∀ K, (syrMinusMsbCount 5 K : ℝ) - K * (log₂ 3 - 1) ≤ -K * (log₂ 3 - 3 / 2)`
     AND `Tendsto (fun K => syrMinusMsbCount 5 K - K * (log₂ 3 - 1)) atTop atBot`;
2. **Honest Test-15 Wall on Exponentially Growing `aperSeq`:**
   Even after Wave 27B's `7×`-sharper drift-coupled cap `10000 * L ≤ 284 * K`, for EVERY `K ≥ 5500`
   and EVERY `L ≤ 2 * Nat.sqrt K + 2` (which bounds EVERY `[1, 2]`- and `[2, 1]`-run of `aperSeq` by
   Wave 26B `wave26b_honest_wall`):
   `10000 * L < 284 * K ∧ 10000 * L < 283 * K ∧ 8 ^ L * 2 ^ (aperSum K) < 3 ^ K`!
   Thus exponentially growing (`x_K ~ (9/8)^{K/2}`) realizations of `aperSeq` still evade single-run
   caps, cleanly isolating multi-defect `2`-adic coupling as the exact remaining Test-15 frontier. -/
theorem wave27b_honest_wall :
    ((syrMinus 5 = 7 ∧ syrMinus 7 = 5 ∧
        isMsbCarryStepMinus 5 = false ∧ isMsbCarryStepMinus 7 = true) ∧
      (∀ K : ℕ, syrMinusMsbCount 5 K = K / 2) ∧
      Tendsto (fun K : ℕ => (syrMinusMsbCount 5 K : ℝ) / (K : ℝ)) atTop (nhds (1 / 2 : ℝ)) ∧
      (∀ K : ℕ, (syrMinusMsbCount 5 K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) ≤
        -(K : ℝ) * (Real.log 3 / Real.log 2 - 3 / 2)) ∧
      Tendsto (fun K : ℕ =>
        (syrMinusMsbCount 5 K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) atTop atBot) ∧
    (∀ K L : ℕ, 5500 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      10000 * L < 284 * K ∧ 10000 * L < 283 * K ∧ 8 ^ L * 2 ^ (aperSum K) < 3 ^ K) := by
  have h5f : isMsbCarryStepMinus 5 = false := by decide
  have h7t : isMsbCarryStepMinus 7 = true := by decide
  have hcnt : ∀ K : ℕ, syrMinusMsbCount 5 K = K / 2 := by
    intro K
    induction K with
    | zero => simp [syrMinusMsbCount]
    | succ K ih =>
      unfold syrMinusMsbCount at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert, syrMinusIter_five_cycle K]
      by_cases hK : K % 2 = 0
      · simp only [hK, ↓reduceIte, h5f, Bool.false_eq_true]
        rw [ih]; omega
      · simp only [hK, ↓reduceIte, h7t]
        rw [Finset.card_insert_of_notMem (by simp), ih]; omega
  have hdens : Tendsto (fun K : ℕ => (syrMinusMsbCount 5 K : ℝ) / (K : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
    have hlo_lim : Tendsto (fun K : ℕ => (1 / 2 : ℝ) - (1 / 2 : ℝ) / (K : ℝ)) atTop (nhds (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_const_div_nat_zero_27b (1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [hcnt K]
      have h2div : (K : ℝ) - 1 ≤ 2 * ((K / 2 : ℕ) : ℝ) := by
        have : K ≤ 2 * (K / 2) + 1 := by omega
        have hR : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hdiv := div_le_div_of_nonneg_right h2div (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
      have hl : ((K : ℝ) - 1) / (2 * (K : ℝ)) = (1 / 2 : ℝ) - (1 / 2 : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
      have hr : (2 * ((K / 2 : ℕ) : ℝ)) / (2 * (K : ℝ)) = ((K / 2 : ℕ) : ℝ) / (K : ℝ) := by
        field_simp [hKpos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      rw [hcnt K]
      have h2div : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 * (K / 2) ≤ K)
      rw [div_le_iff₀ hKpos]; linarith
  have hdrift_le : ∀ K : ℕ,
      (syrMinusMsbCount 5 K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1) ≤
        -(K : ℝ) * (Real.log 3 / Real.log 2 - 3 / 2) := by
    intro K
    rw [hcnt K]
    have h2div : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 * (K / 2) ≤ K)
    linarith
  have hbot : Tendsto (fun K : ℕ =>
      (syrMinusMsbCount 5 K : ℝ) - (K : ℝ) * (Real.log 3 / Real.log 2 - 1)) atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro B
    have hpos : 0 < Real.log 3 / Real.log 2 - 3 / 2 := by linarith [log2_three_gt_three_halves]
    obtain ⟨N, hN⟩ := exists_nat_gt ((-B) / (Real.log 3 / Real.log 2 - 3 / 2))
    refine ⟨N, fun K hK => ?_⟩
    have hK_gt : (-B) / (Real.log 3 / Real.log 2 - 3 / 2) < (K : ℝ) := by
      have : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hmul : -B < (K : ℝ) * (Real.log 3 / Real.log 2 - 3 / 2) := by
      have := (div_lt_iff₀ hpos).mp hK_gt; linarith
    have hle := hdrift_le K
    linarith
  -- Part 2: Honest wall on exponentially growing `aperSeq`
  have haper_wall : ∀ K L : ℕ, 5500 ≤ K → L ≤ 2 * Nat.sqrt K + 2 →
      10000 * L < 284 * K ∧ 10000 * L < 283 * K ∧ 8 ^ L * 2 ^ (aperSum K) < 3 ^ K := by
    intro K L hK hL
    set s := Nat.sqrt K
    have hs_sq : s * s ≤ K := Nat.sqrt_le K
    have hs_ge : 74 ≤ s := (Nat.le_sqrt).mpr (by omega : 74 * 74 ≤ K)
    have h283 : 10000 * L < 283 * K := by nlinarith
    have h284 : 10000 * L < 284 * K := by omega
    -- Reuse the exact square comparison `2 * 8^6 < 9^6` (holds even from `K ≥ 5500`!)
    have hdriftK : 2 * aperSum K ≤ 3 * K + 1 := by
      have h := wave24c_honest_wall.2.2.1 0 K
      simpa [aperSum] using h
    have h96 : 2 * 8 ^ 6 < 9 ^ 6 := by decide
    have h74s : 74 * s ≤ K := by nlinarith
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
    exact ⟨h284, h283, hlt⟩
  exact ⟨⟨⟨syrMinus_five_eval.1, syrMinus_five_eval.2, h5f, h7t⟩, hcnt, hdens, hdrift_le, hbot⟩,
    haper_wall⟩

end Pillar3SturmianWindowRigidityAndHonestWall

end Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling

/-! ## Complete Public-Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_coupled_expanding_run_cap
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.poly_divergent_expanding_run_ologk
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.aperSeq_impossible_for_subexponential_orbit
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_drift_coupled_run_cap
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.wave27b_kills_seven_times_denser_aperiodic_shadow
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_reduced_subword_integrality_lock
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.valCompPairWord_geom_gcd_and_aperiodicity
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_aperiodic_compPair_and_thueMorse_cap
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_msb_carry_window_rigidity
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.divergent_no_long_carry_sparse_or_carry_saturated_windows
#print axioms Collatz.Wave27.SublinearAperiodicDivergenceAndCarryCoupling.wave27b_honest_wall
