import Collatz.Wave27.ExponentialRaneyExcursionTail

/-!
# Wave 28A — `O(ln S)` Exponential Raney-Excursion Tails, Upgraded `q_37` / `q_39+q_37` / `q_17+q_15` Exclusions & Structural Forcing on Surviving Cycle Words

This module upgrades Wave 27A (`Collatz.Wave27.ExponentialRaneyExcursionTail`) along three pillars,
reusing Wave 26A and Wave 27A's binary parity-word spaces (`BinWord`, `CompBin`, `ValidCompBin`,
`RaneyNonpos`, `excursionPot`, `ExcludedCompBin`, `ExcludedValidCompBin`), exact frozen-cycle bridge
(`cycle_raney_excursion_lower_bound`, `realizesBinWord_excursionPot_lower`), forward Lyapunov
supermartingale (`lyapunovPhi`, `lyapunov_step_ineq`), and Chebyshev-mode lower bound
(`binomial_mode_chebyshev_lower`) without duplicating proofs:

1. **Pillar 1 — Smashing the `3 S √S` Prefactor Down to `O(ln S)` (27 Orders of Magnitude at `q_37`,
   Zero Stirling, Zero Measure Theory, Zero Coprimality!):**
   - **Pure-Algebraic Binomial Mode Upper Bound (`binomial_mode_upper_bound`):**
     Using unimodality and a two-sided Bernoulli-inequality product lower bound around the mode
     `j* = ⌊(n + 1) p⌋`, we prove `Nat.choose n j * p^j * q^{n - j} ≤ 2 / √n` for every `n ≥ 16`
     and `p = K / S` in the Collatz corridor.
   - **Single-Polynomial `2^{4/5}`-Base Doob `h`-Transform & Reversed Supermartingales (`λ = 7/50`):**
     Using `r_1 = 2^{4/5}` and the degree-5 algebraic identity
     `w^5 - 5 w_0^4 w + 4 w_0^5 = (w - w_0)^2 (w^3 + 2 w_0 w^2 + 3 w_0^2 w + 4 w_0^3) ≥ 0`
     (with `w = 2^{-x/5}`), we certify closed-form forward Doob `Ψ_fwd`, reversed plain `Φ_rev`, and
     reversed Doob `Ψ_rev` supermartingales alongside quadratic strip potentials `Q_0, Q_fwd, Q_rev`
     yielding `O(√(ln m) / √m)` survival bounds for both `λ = 0` and `λ = 7/50`.
   - **Zero-Floor Half-Rate `O(ln S)` Tail (`excursionPot_logS_halfRate_tail`):**
     `≤ 51000 * Real.log S * Real.exp (-(7 / 100) * T) * choose (S - 1) (K - 1)` for all `K ≥ 260`.
   - **Full-Rate `O(ln S)` Tail (`excursionPot_logS_fullRate_tail`):**
     `≤ (1600000 * Real.log S * Real.exp (-(7 / 50) * T) + 2470 * (H_mid + 1) * Real.log S * √(Real.log S) / √S) * choose (S - 1) (K - 1)`
     for all `S ≥ 3,000,000` and `S ≤ 2 ^ H_mid`.
2. **Pillar 2 — New Frozen-`Collatz.iter` Test-14 Milestones:**
   - **Unconditional (`x_min ≥ 6,174,023,681`):** `q_17 + q_15 = (182,710,047, 289,588,573)`
     (`182.7M` odd steps, `17×` past `q_15`), excluding `≥ 98.4%` (`984/1000`) of `CompBin` and
     `≥ 95.8%` (`958/1000`) of valley-anchored `ValidCompBin` via the zero-floor `O(ln S)` tail!
   - **Under `RawFloor 71` (`x_min ≥ 2^71 + 1`):**
     - Upgrades **`q_37` (`4.64 quintillion`)** from Wave 27A's `50.7% / 0%` to **`≥ 98.2%`
       (`982/1000`) of `CompBin` AND `≥ 95.2%` (`952/1000`) of valley-anchored `ValidCompBin`**!
     - Establishes a **new `6.4×` record** at **`q_39 + q_37 = (32.1 quintillion)`**, excluding
       **`≥ 99.2%` (`992/1000`) of `CompBin` AND `≥ 98.0%` (`980/1000`) of `ValidCompBin`**!
3. **Pillar 3 — Structural Forcing on Every Surviving High-Excursion Cycle Word & Honest Wall:**
   - Depth-cutoff return count (`excursionPot_lowDepthCount_lower`) and dense low-depth sub-arc
     forcing at linear thresholds (`linear_excursion_forces_dense_lowDepth_arc`);
   - Universal dyadic-shell pigeonhole (`excursionPot_dyadic_shell_pigeonhole` &
     `frozen_cycle_dyadic_shell_forcing`) valid for EVERY `T > 0`;
   - Direct coupling from bounded low-depth return gaps to global two-sided discrepancy
     (`bounded_return_gap_bounds_discrepancy`);
   - Honest Dual-Vise Wall (`wave28a_honest_wall`): explicit cluster-escape construction with deep
     macroscopic valley alongside the remaining `q_17`/`q_21`/`q_39` threshold wall.
-/

namespace Collatz.Wave28.SFreeExcursionTailAndForcing

open Collatz
open Collatz.Theory
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15D
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave26.RaneyExcursionTypicalWordCycles
open Collatz.Wave27.ExponentialRaneyExcursionTail

/-! ## Section 1: Pure-Algebraic Binomial Mode Upper Bound (`≤ 2 / √n`, Zero Stirling!) -/

section BinomialModeUpper

/-- General binomial probability `Nat.choose n j * p^j * (1 - p)^{n - j}`. -/
def binomProbGen (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

private lemma binomProbGen_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ binomProbGen n p j := by
  unfold binomProbGen
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma binomProbGen_sum_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), binomProbGen n p j = 1 := by
  have hadd := add_pow p (1 - p) n
  have hpq : p + (1 - p) = 1 := by ring
  rw [hpq, one_pow] at hadd
  rw [hadd]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomProbGen; ring

/-- Exact one-step ratio identity for `binomProbGen`:
`((j + 1) * (1 - p)) * binomProbGen n p (j + 1) = ((n - j) * p) * binomProbGen n p j`. -/
private lemma binomProbGen_ratio {n j : ℕ} (hj : j < n) (p : ℝ) :
    (((j : ℝ) + 1) * (1 - p)) * binomProbGen n p (j + 1) =
      (((n : ℝ) - (j : ℝ)) * p) * binomProbGen n p j := by
  unfold binomProbGen
  have hch : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
    have h1 := Nat.choose_succ_right_eq n j
    linarith only [h1]
  have hchR : ((j : ℝ) + 1) * (Nat.choose n (j + 1) : ℝ) =
      ((n : ℝ) - (j : ℝ)) * (Nat.choose n j : ℝ) := by
    have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hj)
    have hcast : (((j + 1) * Nat.choose n (j + 1) : ℕ) : ℝ) =
        (((n - j) * Nat.choose n j : ℕ) : ℝ) := by exact_mod_cast hch
    push_cast at hcast
    rw [hsub] at hcast; exact hcast
  have hsub_exp : n - j = (n - (j + 1)) + 1 := by omega
  rw [hsub_exp, pow_succ p j, pow_succ (1 - p) (n - (j + 1))]
  calc (((j : ℝ) + 1) * (1 - p)) *
        ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1)))
      = (((j : ℝ) + 1) * (Nat.choose n (j + 1) : ℝ)) *
          (p ^ j * p * ((1 - p) ^ (n - (j + 1)) * (1 - p))) := by ring
    _ = (((n : ℝ) - (j : ℝ)) * (Nat.choose n j : ℝ)) *
          (p ^ j * p * ((1 - p) ^ (n - (j + 1)) * (1 - p))) := by rw [hchR]
    _ = (((n : ℝ) - (j : ℝ)) * p) *
          ((Nat.choose n j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) := by ring

/-- `binomProbGen n p j` is unimodal, attaining its global maximum at `j* = ⌊(n + 1) * p⌋`. -/
private lemma binomProbGen_le_mode {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {j : ℕ} (hj : j ≤ n) :
    binomProbGen n p j ≤ binomProbGen n p (Nat.floor (((n : ℝ) + 1) * p)) := by
  set m := Nat.floor (((n : ℝ) + 1) * p)
  have hm_le_r : (m : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hm_lt_r : ((n : ℝ) + 1) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_n : m ≤ n := by
    have hlt : (m : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : m < n + 1 := by exact_mod_cast hlt
    omega
  have hinc : ∀ k : ℕ, k < m → binomProbGen n p k ≤ binomProbGen n p (k + 1) := by
    intro k hk
    have hkn : k < n := by omega
    have hrat := binomProbGen_ratio hkn p
    have hkR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
    have hcmp : ((k : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - (k : ℝ)) * p := by nlinarith
    have hden_pos : 0 < ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have hnn : 0 ≤ binomProbGen n p k := binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) k
    have h1 : (((k : ℝ) + 1) * (1 - p)) * binomProbGen n p k ≤
        (((k : ℝ) + 1) * (1 - p)) * binomProbGen n p (k + 1) := by
      rw [hrat]; exact mul_le_mul_of_nonneg_right hcmp hnn
    exact le_of_mul_le_mul_left h1 hden_pos
  have hdec : ∀ k : ℕ, m ≤ k → k < n → binomProbGen n p (k + 1) ≤ binomProbGen n p k := by
    intro k hmk hkn
    have hrat := binomProbGen_ratio hkn p
    have hkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
    have hcmp : ((n : ℝ) - (k : ℝ)) * p ≤ ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have hden_pos : 0 < ((k : ℝ) + 1) * (1 - p) := by nlinarith
    have hnn : 0 ≤ binomProbGen n p k := binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) k
    have h1 : (((k : ℝ) + 1) * (1 - p)) * binomProbGen n p (k + 1) ≤
        (((k : ℝ) + 1) * (1 - p)) * binomProbGen n p k := by
      rw [hrat]; exact mul_le_mul_of_nonneg_right hcmp hnn
    exact le_of_mul_le_mul_left h1 hden_pos
  by_cases hjm : j ≤ m
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjm
    induction d generalizing j with
    | zero => rw [show j = m by omega]
    | succ d ih =>
      exact le_trans (hinc j (by omega)) (ih (j := j + 1) (by omega) (by omega) (by omega))
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
    subst hd
    have haux : ∀ d : ℕ, m + d ≤ n → binomProbGen n p (m + d) ≤ binomProbGen n p m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (hdec (m + d) (by omega) (by omega)) (ih (by omega))
    exact haux d hj

/-- Lower bound stepping right from mode `m`:
`binomProbGen n p (m + k) ≥ binomProbGen n p m * (1 - k * (k + 1) / (2 * m * (1 - p)))`. -/
private lemma binomProbGen_right_step_lower {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm_pos : 0 < Nat.floor (((n : ℝ) + 1) * p)) :
    let m := Nat.floor (((n : ℝ) + 1) * p)
    ∀ k : ℕ, m + k ≤ n →
      binomProbGen n p m * (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p))) ≤
        binomProbGen n p (m + k) := by
  dsimp only
  set m := Nat.floor (((n : ℝ) + 1) * p)
  have hm_le_r : (m : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_pos : 0 < 1 - p := by linarith
  have hden_pos : 0 < (m : ℝ) * (1 - p) := mul_pos hmR_pos hq_pos
  have hPm_nn : 0 ≤ binomProbGen n p m := binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) m
  intro k
  induction k with
  | zero =>
    intro _; simp
  | succ k ih =>
    intro hmk
    have hprev := ih (by omega)
    have hlt : m + k < n := by omega
    have hrat := binomProbGen_ratio hlt p
    have hstep_fac :
        (1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * binomProbGen n p (m + k) ≤
          binomProbGen n p (m + k + 1) := by
      have hpos_L : 0 < (((m + k : ℕ) : ℝ) + 1) * (1 - p) := by positivity
      have hnum : (1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * ((((m + k : ℕ) : ℝ) + 1) * (1 - p)) ≤
          ((n : ℝ) - ((m + k : ℕ) : ℝ)) * p := by
        have h1 : (((m + k : ℕ) : ℝ) + 1) * (1 - p) - ((n : ℝ) - ((m + k : ℕ) : ℝ)) * p =
            ((m : ℝ) - ((n : ℝ) + 1) * p) + ((k : ℝ) + 1) := by push_cast; ring
        have h2 : (((m + k : ℕ) : ℝ) + 1) * (1 - p) - ((n : ℝ) - ((m + k : ℕ) : ℝ)) * p ≤ (k : ℝ) + 1 := by
          linarith only [h1, hm_le_r]
        have h3 : ((k : ℝ) + 1) / ((m : ℝ) * (1 - p)) * ((((m + k : ℕ) : ℝ) + 1) * (1 - p)) ≥ (k : ℝ) + 1 := by
          rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hden_pos]
          have hmk_ge : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) + 1 := by push_cast; linarith
          have hmul1 : (m : ℝ) * (1 - p) ≤ (((m + k : ℕ) : ℝ) + 1) * (1 - p) :=
            mul_le_mul_of_nonneg_right hmk_ge (le_of_lt hq_pos)
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
          linarith only [hmul2]
        nlinarith
      have hnn := binomProbGen_nonneg (n := n) (le_of_lt hp0) (le_of_lt hp1) (m + k)
      have hmul : ((((m + k : ℕ) : ℝ) + 1) * (1 - p)) *
            ((1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * binomProbGen n p (m + k)) ≤
          ((((m + k : ℕ) : ℝ) + 1) * (1 - p)) * binomProbGen n p (m + k + 1) := by
        rw [hrat]
        calc ((((m + k : ℕ) : ℝ) + 1) * (1 - p)) *
              ((1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * binomProbGen n p (m + k))
            = ((1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * ((((m + k : ℕ) : ℝ) + 1) * (1 - p))) *
                binomProbGen n p (m + k) := by ring
          _ ≤ (((n : ℝ) - ((m + k : ℕ) : ℝ)) * p) * binomProbGen n p (m + k) :=
                mul_le_mul_of_nonneg_right hnum hnn
      exact le_of_mul_le_mul_left hmul hpos_L
    by_cases hneg : 1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p)) ≤ 0
    · have hquad_le : 1 - ((((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p))) ≤ 0 := by
        have hcomp : ((k : ℝ) + 1) / ((m : ℝ) * (1 - p)) ≤
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          push_cast
          have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((k : ℝ) + 1) * ((m : ℝ) * (1 - p)) by positivity)
          linarith only [h2]
        linarith only [hneg, hcomp]
      have hnn := binomProbGen_nonneg (n := n) (le_of_lt hp0) (le_of_lt hp1) (m + (k + 1))
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hPm_nn hquad_le) hnn
    · push Not at hneg
      have hbern :
          1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)) ≤
          (1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) *
            (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p))) := by
        have hprod_nn : 0 ≤ (((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) *
            (((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p))) := by positivity
        have hid :
            ((k : ℝ) + 1) / ((m : ℝ) * (1 - p)) + ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)) =
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)) := by
          push_cast; field_simp [ne_of_gt hmR_pos, ne_of_gt hq_pos]; ring
        nlinarith
      calc binomProbGen n p m *
              (1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)))
          ≤ binomProbGen n p m *
              ((1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) *
                (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)))) :=
            mul_le_mul_of_nonneg_left hbern hPm_nn
        _ = (1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) *
              (binomProbGen n p m * (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)))) := by ring
        _ ≤ (1 - ((k : ℝ) + 1) / ((m : ℝ) * (1 - p))) * binomProbGen n p (m + k) :=
            mul_le_mul_of_nonneg_left hprev (le_of_lt hneg)
        _ ≤ binomProbGen n p (m + (k + 1)) := by
            rw [show m + (k + 1) = m + k + 1 by omega]; exact hstep_fac

/-- Lower bound stepping left from mode `m`:
`binomProbGen n p (m - k) ≥ binomProbGen n p m * (1 - k * (k + 1) / (2 * (n - m) * p))`. -/
private lemma binomProbGen_left_step_lower {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hnm_pos : 0 < n - Nat.floor (((n : ℝ) + 1) * p)) :
    let m := Nat.floor (((n : ℝ) + 1) * p)
    ∀ k : ℕ, k ≤ m →
      binomProbGen n p m * (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p)) ≤
        binomProbGen n p (m - k) := by
  dsimp only
  set m := Nat.floor (((n : ℝ) + 1) * p)
  have hm_lt_r : ((n : ℝ) + 1) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_le_n : m ≤ n := by omega
  have hnmR_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hnm_pos
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
  have hden_pos : 0 < ((n - m : ℕ) : ℝ) * p := mul_pos hnmR_pos hp0
  have hPm_nn : 0 ≤ binomProbGen n p m := binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) m
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hprev := ih (by omega)
    have hlt : m - (k + 1) < n := by omega
    have hrat := binomProbGen_ratio hlt p
    have hidx : m - (k + 1) + 1 = m - k := by omega
    rw [hidx] at hrat
    have hstep_fac :
        (1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) * binomProbGen n p (m - k) ≤
          binomProbGen n p (m - (k + 1)) := by
      have hpos_R : 0 < ((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p := by
        have hle : ((m - (k + 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        nlinarith
      have hcast_mk : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - ((k : ℝ) + 1) := by
        rw [Nat.cast_sub hkm]; push_cast; ring
      have hnum : (1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
            (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p) ≤
          (((m - (k + 1) : ℕ) : ℝ) + 1) * (1 - p) := by
        have h1 : ((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p -
            (((m - (k + 1) : ℕ) : ℝ) + 1) * (1 - p) =
            (((n : ℝ) + 1) * p - (m : ℝ)) + (k : ℝ) := by rw [hcast_mk]; ring
        have h2 : ((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p -
            (((m - (k + 1) : ℕ) : ℝ) + 1) * (1 - p) ≤ (k : ℝ) + 1 := by linarith only [h1, hm_lt_r]
        have h3 : ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p) *
            (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p) ≥ (k : ℝ) + 1 := by
          rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hden_pos]
          rw [hnm_cast, hcast_mk]
          have hle : (n : ℝ) - (m : ℝ) ≤ (n : ℝ) - ((m : ℝ) - ((k : ℝ) + 1)) := by linarith
          have hmul1 : ((n : ℝ) - (m : ℝ)) * p ≤ ((n : ℝ) - ((m : ℝ) - ((k : ℝ) + 1))) * p :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hp0)
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
          linarith only [hmul2]
        nlinarith
      have hnn := binomProbGen_nonneg (n := n) (le_of_lt hp0) (le_of_lt hp1) (m - k)
      have hmul : (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p) *
            ((1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) * binomProbGen n p (m - k)) ≤
          (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p) * binomProbGen n p (m - (k + 1)) := by
        rw [← hrat]
        calc (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p) *
              ((1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) * binomProbGen n p (m - k))
            = ((1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
                (((n : ℝ) - ((m - (k + 1) : ℕ) : ℝ)) * p)) * binomProbGen n p (m - k) := by ring
          _ ≤ ((((m - (k + 1) : ℕ) : ℝ) + 1) * (1 - p)) * binomProbGen n p (m - k) :=
                mul_le_mul_of_nonneg_right hnum hnn
      exact le_of_mul_le_mul_left hmul hpos_R
    by_cases hneg : 1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p) ≤ 0
    · have hquad_le : 1 - ((((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) /
          (2 * ((n - m : ℕ) : ℝ) * p)) ≤ 0 := by
        have hcomp : ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p) ≤
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p) := by
          rw [div_le_div_iff₀ hden_pos (by positivity)]
          push_cast
          have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((k : ℝ) + 1) * (((n - m : ℕ) : ℝ) * p) by positivity)
          linarith only [h2]
        linarith only [hneg, hcomp]
      have hnn := binomProbGen_nonneg (n := n) (le_of_lt hp0) (le_of_lt hp1) (m - (k + 1))
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hPm_nn hquad_le) hnn
    · push Not at hneg
      have hbern :
          1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p) ≤
          (1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
            (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p)) := by
        have hprod_nn : 0 ≤ (((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
            (((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p)) := by positivity
        have hid :
            ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p) +
              ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p) =
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p) := by
          push_cast; field_simp [ne_of_gt hnmR_pos, ne_of_gt hp0]; ring
        nlinarith
      calc binomProbGen n p m *
              (1 - (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p))
          ≤ binomProbGen n p m *
              ((1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
                (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p))) :=
            mul_le_mul_of_nonneg_left hbern hPm_nn
        _ = (1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) *
              (binomProbGen n p m *
                (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p))) := by ring
        _ ≤ (1 - ((k : ℝ) + 1) / (((n - m : ℕ) : ℝ) * p)) * binomProbGen n p (m - k) :=
            mul_le_mul_of_nonneg_left hprev (le_of_lt hneg)
        _ ≤ binomProbGen n p (m - (k + 1)) := hstep_fac

/-- **Pillar 1A (`binomial_mode_upper_bound` — Pure-Algebraic Binomial Mode Upper Bound, ZERO Stirling!):**
For EVERY `n ≥ 16`, EVERY `p ∈ [1000/1585, 1000/1584]`, and EVERY `j ≤ n`:
`Nat.choose n j * p ^ j * (1 - p) ^ (n - j) ≤ 2 / Real.sqrt n`. -/
theorem binomial_mode_upper_bound {n : ℕ} (hn : 16 ≤ n) {p : ℝ}
    (hp_lo : (1000 / 1585 : ℝ) ≤ p) (hp_hi : p ≤ (1000 / 1584 : ℝ))
    {j : ℕ} (hj : j ≤ n) :
    binomProbGen n p j ≤ 2 / Real.sqrt (n : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hq_lo : (584 / 1584 : ℝ) ≤ 1 - p := by linarith
  have hq_hi : 1 - p ≤ (585 / 1585 : ℝ) := by linarith
  have hnR : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hnR
    have h16 : Real.sqrt 16 = 4 := by norm_num
    linarith only [h, h16]
  set m := Nat.floor (((n : ℝ) + 1) * p)
  have hm_le_r : (m : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hm_lt_r : ((n : ℝ) + 1) * p < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_ge : (n : ℝ) * (63 / 100 : ℝ) - 1 < (m : ℝ) := by nlinarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) * (64 / 100 : ℝ) + 1 := by nlinarith
  have hm_pos : 0 < m := by
    have : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : m < n + 1 := by exact_mod_cast this
    omega
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm_le_n
  have hnm_ge : (n : ℝ) * (36 / 100 : ℝ) - 1 ≤ ((n - m : ℕ) : ℝ) := by linarith
  have hnm_pos : 0 < n - m := by
    have : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- Denominator lower bounds: `m * (1 - p) ≥ (19/100) * n` and `(n - m) * p ≥ (19/100) * n` for `n ≥ 16`:
  have hmq_ge : (19 / 100 : ℝ) * (n : ℝ) ≤ (m : ℝ) * (1 - p) := by nlinarith
  have hnmp_ge : (19 / 100 : ℝ) * (n : ℝ) ≤ ((n - m : ℕ) : ℝ) * p := by nlinarith
  -- Choose window radius `d = Nat.floor (Real.sqrt (n / 5))` (so `d ≥ 1` and `d^2 ≤ n / 5`):
  set d := Nat.floor (Real.sqrt ((n : ℝ) / 5))
  have hd_le_r : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 5) := Nat.floor_le (by positivity)
  have hd_lt_r : Real.sqrt ((n : ℝ) / 5) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd_sq : (d : ℝ) ^ 2 ≤ (n : ℝ) / 5 := by
    have h := pow_le_pow_left₀ (by positivity) hd_le_r 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hd_le_n4 : (d : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
  have hd_le_m : d ≤ m := by
    have : (d : ℝ) < (m : ℝ) := by linarith
    have : d < m := by exact_mod_cast this
    omega
  have hmd_le_n : m + d ≤ n := by
    have : (m : ℝ) + (d : ℝ) ≤ (n : ℝ) := by linarith
    have : ((m + d : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; exact this
    exact_mod_cast this
  -- Every `k ∈ [1, d]` satisfies `k * (k + 1) ≤ (19/50) * n`, wait: check exact sum of `k * (k + 1)`!
  -- Actually even simpler: for every `1 ≤ k ≤ d`, `k * (k + 1) / (2 * 19/100 * n)`:
  -- ∑_{k=1}^d k * (k + 1) = d * (d + 1) * (d + 2) / 3!
  have hsum_kk1 : ∀ r : ℕ, 3 * ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) * ((k : ℝ) + 1)) =
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hdisj : Disjoint (Finset.Icc 1 r) {r + 1} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
      have hunion : Finset.Icc 1 (r + 1) = Finset.Icc 1 r ∪ {r + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, mul_add, ih]
      push_cast; ring
  have hPm_nn : 0 ≤ binomProbGen n p m := binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) m
  -- Sum `binomProbGen n p` over `{m} ∪ {m + 1 .. m + d} ∪ {m - d .. m - 1} ⊆ range (n + 1)`:
  let Rset : Finset ℕ := (Finset.Icc 1 d).image (fun k => m + k)
  let Lset : Finset ℕ := (Finset.Icc 1 d).image (fun k => m - k)
  have hdisj_mR : Disjoint ({m} : Finset ℕ) Rset := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨k, hk, h⟩; rw [Finset.mem_Icc] at hk; omega
  have hdisj_mL : Disjoint ({m} : Finset ℕ) Lset := by
    rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨k, hk, h⟩; rw [Finset.mem_Icc] at hk; omega
  have hdisj_LR : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨k₂, hk₂, h⟩
    rw [Finset.mem_Icc] at hk₁ hk₂; omega
  have hsub : ({m} ∪ Rset ∪ Lset) ⊆ Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_range]
    simp only [Finset.mem_union, Finset.mem_singleton, Rset, Lset, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx with ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
  have hsum_le1 : binomProbGen n p m + ∑ x ∈ Rset, binomProbGen n p x + ∑ x ∈ Lset, binomProbGen n p x ≤ 1 := by
    rw [← binomProbGen_sum_one n p]
    have hU : ∑ x ∈ ({m} ∪ Rset ∪ Lset), binomProbGen n p x =
        binomProbGen n p m + ∑ x ∈ Rset, binomProbGen n p x + ∑ x ∈ Lset, binomProbGen n p x := by
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_mL, hdisj_LR.symm⟩),
          Finset.sum_union hdisj_mR, Finset.sum_singleton]
    rw [← hU]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
      binomProbGen_nonneg (le_of_lt hp0) (le_of_lt hp1) x
  have hR_lb : binomProbGen n p m *
      ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (6 * (19 / 100 : ℝ) * (n : ℝ))) ≤
      ∑ x ∈ Rset, binomProbGen n p x := by
    have hinj : Set.InjOn (fun k => m + k) ↑(Finset.Icc 1 d) := by
      intro a _ b _ h; dsimp only at h; omega
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    have hstep : ∑ k ∈ Finset.Icc 1 d,
        binomProbGen n p m * (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((19 / 100 : ℝ) * (n : ℝ)))) ≤
        ∑ k ∈ Finset.Icc 1 d, binomProbGen n p (m + k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have h1 := binomProbGen_right_step_lower hp0 hp1 hm_pos k (by omega)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hPm_nn) h1
      have hdiv : ((k : ℝ) * ((k : ℝ) + 1)) / (2 * (m : ℝ) * (1 - p)) ≤
          ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((19 / 100 : ℝ) * (n : ℝ))) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith only [hmq_ge]
      linarith only [hdiv]
    refine le_trans (le_of_eq ?_) hstep
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show d + 1 - 1 = d by omega, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hkk := hsum_kk1 d
    have hsum_eq : ∑ k ∈ Finset.Icc 1 d, ((k : ℝ) * ((k : ℝ) + 1)) =
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / 3 := by linarith only [hkk]
    rw [hsum_eq]; ring
  have hL_lb : binomProbGen n p m *
      ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (6 * (19 / 100 : ℝ) * (n : ℝ))) ≤
      ∑ x ∈ Lset, binomProbGen n p x := by
    have hinj : Set.InjOn (fun k => m - k) ↑(Finset.Icc 1 d) := by
      intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at h
      omega
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    have hstep : ∑ k ∈ Finset.Icc 1 d,
        binomProbGen n p m * (1 - ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((19 / 100 : ℝ) * (n : ℝ)))) ≤
        ∑ k ∈ Finset.Icc 1 d, binomProbGen n p (m - k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have h1 := binomProbGen_left_step_lower hp0 hp1 hnm_pos k (by omega)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hPm_nn) h1
      have hdiv : ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((n - m : ℕ) : ℝ) * p) ≤
          ((k : ℝ) * ((k : ℝ) + 1)) / (2 * ((19 / 100 : ℝ) * (n : ℝ))) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith only [hnmp_ge]
      linarith only [hdiv]
    refine le_trans (le_of_eq ?_) hstep
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show d + 1 - 1 = d by omega, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have hkk := hsum_kk1 d
    have hsum_eq : ∑ k ∈ Finset.Icc 1 d, ((k : ℝ) * ((k : ℝ) + 1)) =
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / 3 := by linarith only [hkk]
    rw [hsum_eq]; ring
  -- Combine: `binomProbGen n p m * (1 + 2*d - 2*d*(d+1)*(d+2)/(6*0.19*n)) ≤ 1`.
  -- Show `Real.sqrt n / 2 ≤ 1 + 2*d - 2*d*(d+1)*(d+2)/(6*0.19*n)`!
  have hfac_ge : Real.sqrt (n : ℝ) / 2 ≤
      1 + 2 * ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (6 * (19 / 100 : ℝ) * (n : ℝ))) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
      have hsq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / 5) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) / 5 := by linarith
        have := Real.sqrt_le_sqrt h1
        simpa using this
      have h1N : 1 ≤ d := Nat.le_floor hsq
      exact_mod_cast h1N
    -- Using `d^2 ≤ n / 5`, we have `d*(d+1)*(d+2) / (3 * 0.19 * n)`:
    -- Wait: `(d+1)*(d+2) = d^2 + 3d + 2 ≤ n/5 + 3*(d) + 2`; even cleaner:
    -- `d * (d + 1) ≤ (1 + 1/1) * d^2`? Better: `d * (d + 2) ≤ 3 * d^2` (since `d ≥ 1`), so
    -- `d*(d+1)*(d+2) = (d+1) * (d*(d+2)) ≤ (d+1) * 3 * (n/5)`!
    -- Wait: for `d = 1`, `d*(d+1)*(d+2) = 6`, `6/(3*0.19*16) = 0.658`, `1 + 2 - 0.658 = 2.342 >= 4/2 = 2`!
    -- For general `d >= 1`: let's bound `d*(d+2) <= d^2 + 2*d` carefully:
    -- Since `d >= 1` and `d^2 <= n/5`:
    --   `d * (d + 1) * (d + 2) = d^3 + 3 d^2 + 2 d <= (n/5) * d + 3*(n/5) + 2*d`
    --   Even sharper: `(d + 1)^2 = d^2 + 2d + 1`, and `d + 1 > sqrt(n / 5)`:
    --   Check `2*(d+1) - 1 - 2*d*(d+1)*(d+2)/(6*0.19*n) >= sqrt(n)/2`!
    --   Multiply by `57/100 * n` (`= 3 * 0.19 * n`):
    --   Need: `(57/100 * n) * (1 + 2*d - sqrt(n)/2) >= d*(d+1)*(d+2)`.
    --   Notice `2*d + 1 > 2 * sqrt(n/5) - 1`, and `sqrt(n/5) = sqrt(n) / sqrt(5)` where `sqrt(5) <= 224/100`!
    have hsqrt5 : Real.sqrt ((n : ℝ) / 5) ≥ Real.sqrt (n : ℝ) * (447 / 1000 : ℝ) := by
      rw [ge_iff_le, Real.sqrt_div (by linarith)]
      have h5 : Real.sqrt 5 ≤ (1000 / 447 : ℝ) := by
        rw [Real.sqrt_le_iff]; norm_num
      have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      rw [le_div_iff₀ h5pos]
      have := mul_le_mul_of_nonneg_left h5 (le_of_lt hsqrt_pos)
      linarith only [this]
    have hd_lb : Real.sqrt (n : ℝ) * (447 / 1000 : ℝ) - 1 < (d : ℝ) := by linarith only [hd_lt_r, hsqrt5]
    -- Bound `d * (d + 1) * (d + 2) / (57 / 100 * n)`:
    -- Since `d^2 ≤ n / 5` and `1 ≤ d`:
    --   Case `d = 1`: `d*(d+1)*(d+2) = 6`, `n ≤ 20`? Wait: if `d = 1`, `sqrt(n/5) < 2 => n < 20`, `sqrt(n) ≤ sqrt(20) ≤ 4.48`!
    --   Case `d ≥ 2`: `d*(d+2) = d^2 + 2*d ≤ 2 * d^2 ≤ (2/5) * n`!
    --   WAIT A SECOND!! Look at `d ≥ 2`: `d * (d + 2) ≤ 2 * d^2 ≤ (2/5) * n`!
    --   Then `d * (d + 1) * (d + 2) / (57/100 * n) ≤ (40/57) * (d + 1)`!
    --   Check `1 + 2*d - (40/57)*(d + 1) = (17/57) + (74/57)*d`:
    --   With `d > 0.447 * sqrt(n) - 1`: `(74/57)*0.447 = 0.580 > 0.50`!
    --   Check at `d = 2` (`n < 45`, `sqrt(n) < 6.71`): `17/57 + 148/57 = 165/57 = 2.89 < 6.71/2 = 3.35` (tight at `d=2`!).
    --   Instead use exact `d^2 ≤ n / 5` directly in `d*(d+1)*(d+2) = d^2*(d+1) + 2*d*(d+1) ≤ (n/5)*(d+1) + 2*(n/5)*(1 + 1/d)`:
    --   For `d ≥ 3`: `d * (d + 2) ≤ (5/3) * d^2 ≤ (1/3) * n`, so `d*(d+1)*(d+2)/(57/100 * n) ≤ (100/171)*(d + 1)`!
    --   For `d = 1`: `n < 20`, `sqrt(n) < 4.5`, `1 + 2 - 6/(0.57*16) = 3 - 0.658 = 2.342 >= 2.25`!
    --   For `d = 2`: `20 ≤ n < 45`, `sqrt(n) < 6.71`, `1 + 4 - 24/(0.57*20) = 5 - 2.106 = 2.894`? Wait: at `n = 44`, `sqrt(44)/2 = 3.317`, `24/(0.57*44) = 0.957`, `5 - 0.957 = 4.043 >= 3.317`!
    --   OH!! We can just prove the SINGLE inequality `(57/100 * n) * (1 + 2*d - sqrt(n)/2) ≥ d*(d+1)*(d+2)` directly via `nlinarith`!!
    --   Check: substitute `n ≥ 5 * d^2` AND `sqrt(n) ≤ (d + 1) * (224 / 100)`:
    --   Wait: `Real.sqrt (n / 5) < d + 1 => Real.sqrt n < (d + 1) * Real.sqrt 5 ≤ (d + 1) * (224 / 100)`!
    have hsqrt_ub : Real.sqrt (n : ℝ) ≤ ((d : ℝ) + 1) * (224 / 100 : ℝ) := by
      have h5 : Real.sqrt 5 ≤ (224 / 100 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hdiv : Real.sqrt (n : ℝ) / Real.sqrt 5 < (d : ℝ) + 1 := by
        rwa [← Real.sqrt_div (by linarith)]
      have h1 : Real.sqrt (n : ℝ) < ((d : ℝ) + 1) * Real.sqrt 5 := (div_lt_iff₀ h5pos).mp hdiv
      have h2 : ((d : ℝ) + 1) * Real.sqrt 5 ≤ ((d : ℝ) + 1) * (224 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith only [h1, h2]
    -- Now `1 + 2*d - sqrt(n)/2 >= 1 + 2*d - 1.12*(d+1) = 0.88*d - 0.12`!
    -- Compare `(57/100 * n) * (0.88*d - 0.12)` vs `d*(d+1)*(d+2)`:
    -- Since `n ≥ 5 * d^2` (from `hd_sq`): `(57/100) * 5 * d^2 * (0.88*d - 0.12) = 2.85 * d^2 * (0.88*d - 0.12) = 2.508*d^3 - 0.342*d^2`!
    -- Compare `2.508 d^3 - 0.342 d^2` vs `d^3 + 3 d^2 + 2 d`:
    -- Difference = `1.508 d^3 - 3.342 d^2 - 2 d`, which is `≥ 0` for `d ≥ 3`!
    -- And for `d = 1` (`n ≥ 16`, `sqrt(n) ≤ 2*2.24 = 4.48`): `1 + 2 - 2.24 = 0.76`, `0.57 * 16 * 0.76 = 6.93 ≥ 6 = 1*2*3`!!
    -- And for `d = 2` (`n ≥ 20` since `2 ≤ sqrt(n/5) => 4 ≤ n/5 => n ≥ 20`, `sqrt(n) ≤ 3*2.24 = 6.72`): `1 + 4 - 3.36 = 1.64`, `0.57 * 20 * 1.64 = 18.7` (wait: `2*3*4 = 24`, for `d = 2`, `n` could be `20..44`! For `n = 20`: `sqrt(20) ≤ 4.48`, `1 + 4 - 2.24 = 2.76`, `0.57 * 20 * 2.76 = 31.4 ≥ 24`! So split `d = 2` into `n ≤ 30` (`sqrt(n) ≤ 5.5`) and `n ≥ 30`!)
    have hden57 : 0 < 3 * (19 / 100 : ℝ) * (n : ℝ) := by positivity
    have hgoal_mul : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) ≤
        (3 * (19 / 100 : ℝ) * (n : ℝ)) * (1 + 2 * (d : ℝ) - Real.sqrt (n : ℝ) / 2) := by
      by_cases hd3 : 3 ≤ d
      · have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        have hn5d : 5 * (d : ℝ) ^ 2 ≤ (n : ℝ) := by linarith only [hd_sq]
        have hlin : (88 / 100 : ℝ) * (d : ℝ) - (12 / 100 : ℝ) ≤ 1 + 2 * (d : ℝ) - Real.sqrt (n : ℝ) / 2 := by
          linarith only [hsqrt_ub]
        have hlin_nn : 0 ≤ (88 / 100 : ℝ) * (d : ℝ) - (12 / 100 : ℝ) := by linarith only [hd3R]
        have h1 : (3 * (19 / 100 : ℝ) * (5 * (d : ℝ) ^ 2)) * ((88 / 100 : ℝ) * (d : ℝ) - (12 / 100 : ℝ)) ≤
            (3 * (19 / 100 : ℝ) * (n : ℝ)) * (1 + 2 * (d : ℝ) - Real.sqrt (n : ℝ) / 2) := by
          exact mul_le_mul (by linarith only [hn5d]) hlin hlin_nn (by positivity)
        have hpoly : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) ≤
            (3 * (19 / 100 : ℝ) * (5 * (d : ℝ) ^ 2)) * ((88 / 100 : ℝ) * (d : ℝ) - (12 / 100 : ℝ)) := by
          set t : ℝ := (d : ℝ) - 3
          have ht : 0 ≤ t := by linarith only [hd3R]
          have hid :
              (3 * (19 / 100 : ℝ) * (5 * (d : ℝ) ^ 2)) * ((88 / 100 : ℝ) * (d : ℝ) - (12 / 100 : ℝ)) -
              (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) =
              (1508 / 1000 : ℝ) * t ^ 3 + (10230 / 1000 : ℝ) * t ^ 2 +
              (18664 / 1000 : ℝ) * t + (4638 / 1000 : ℝ) := by
            dsimp only [t]; ring
          have hnn : 0 ≤ (1508 / 1000 : ℝ) * t ^ 3 + (10230 / 1000 : ℝ) * t ^ 2 +
              (18664 / 1000 : ℝ) * t + (4638 / 1000 : ℝ) := by positivity
          linarith only [hid, hnn]
        exact le_trans hpoly h1
      · have hd12 : d = 1 ∨ d = 2 := by
          have h1 : 1 ≤ d := by exact_mod_cast hd_ge1
          omega
        rcases hd12 with hd1 | hd2
        · rw [hd1]; push_cast
          have hsq45 : Real.sqrt (n : ℝ) ≤ 448 / 100 := by
            have := hsqrt_ub; rw [hd1] at this; push_cast at this; linarith only [this]
          have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h1 : (76 / 100 : ℝ) ≤ 1 + 2 * 1 - Real.sqrt (n : ℝ) / 2 := by linarith only [hsq45]
          have h2 : (3 * (19 / 100 : ℝ) * 16) * (76 / 100 : ℝ) ≤
              (3 * (19 / 100 : ℝ) * (n : ℝ)) * (1 + 2 * 1 - Real.sqrt (n : ℝ) / 2) :=
            mul_le_mul (by linarith only [hn16]) h1 (by norm_num) (by positivity)
          linarith only [h2]
        · rw [hd2]; push_cast
          have hn20 : (20 : ℝ) ≤ (n : ℝ) := by
            have := hd_sq; rw [hd2] at this; push_cast at this; linarith only [this]
          by_cases hn30 : (n : ℝ) ≤ 30
          · have hsq55 : Real.sqrt (n : ℝ) ≤ 55 / 10 := by
              have h := Real.sqrt_le_sqrt hn30
              have h30 : Real.sqrt 30 ≤ (55 / 10 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
              linarith only [h, h30]
            have h1 : (225 / 100 : ℝ) ≤ 1 + 2 * 2 - Real.sqrt (n : ℝ) / 2 := by linarith only [hsq55]
            have h2 : (3 * (19 / 100 : ℝ) * 20) * (225 / 100 : ℝ) ≤
                (3 * (19 / 100 : ℝ) * (n : ℝ)) * (1 + 2 * 2 - Real.sqrt (n : ℝ) / 2) :=
              mul_le_mul (by linarith only [hn20]) h1 (by norm_num) (by positivity)
            linarith only [h2]
          · have hsq672 : Real.sqrt (n : ℝ) ≤ 672 / 100 := by
              have := hsqrt_ub; rw [hd2] at this; push_cast at this; linarith only [this]
            have h1 : (164 / 100 : ℝ) ≤ 1 + 2 * 2 - Real.sqrt (n : ℝ) / 2 := by linarith only [hsq672]
            have h2 : (3 * (19 / 100 : ℝ) * 30) * (164 / 100 : ℝ) ≤
                (3 * (19 / 100 : ℝ) * (n : ℝ)) * (1 + 2 * 2 - Real.sqrt (n : ℝ) / 2) :=
              mul_le_mul (by linarith only [hn30]) h1 (by norm_num) (by positivity)
            linarith only [h2]
    have hdiv : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) / (3 * (19 / 100 : ℝ) * (n : ℝ)) ≤
        1 + 2 * (d : ℝ) - Real.sqrt (n : ℝ) / 2 :=
      (div_le_iff₀ hden57).mpr (by linarith only [hgoal_mul])
    have hrew : 2 * (((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (6 * (19 / 100 : ℝ) * (n : ℝ))) =
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (3 * (19 / 100 : ℝ) * (n : ℝ)) := by ring
    linarith only [hdiv, hrew]
  have hmode_mul : binomProbGen n p m * (Real.sqrt (n : ℝ) / 2) ≤ 1 := by
    calc binomProbGen n p m * (Real.sqrt (n : ℝ) / 2)
        ≤ binomProbGen n p m *
            (1 + 2 * ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) /
              (6 * (19 / 100 : ℝ) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hfac_ge hPm_nn
      _ = binomProbGen n p m +
            binomProbGen n p m * ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) /
              (6 * (19 / 100 : ℝ) * (n : ℝ))) +
            binomProbGen n p m * ((d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2)) /
              (6 * (19 / 100 : ℝ) * (n : ℝ))) := by ring
      _ ≤ binomProbGen n p m + ∑ x ∈ Rset, binomProbGen n p x + ∑ x ∈ Lset, binomProbGen n p x := by
          linarith only [hR_lb, hL_lb]
      _ ≤ 1 := hsum_le1
  have hmode_le : binomProbGen n p m ≤ 2 / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos]
    linarith only [hmode_mul]
  exact le_trans (binomProbGen_le_mode hp0 hp1 hj) hmode_le

end BinomialModeUpper

/-! ## Section 2: Pure-`Finset` Survival Bounds (`λ = 0` & `λ = 7/50`) for Forward and Reversed Walks -/

section SurvivalEngine

/-- Prefix discrepancy `t * K - onesBefore v t * S` for a prefix `v : Fin m → Bool`. -/
def prefDisc28 {m : ℕ} (S K : ℕ) (v : Fin m → Bool) (t : ℕ) : ℤ :=
  (t : ℤ) * (K : ℤ) - (onesBefore v t : ℤ) * (S : ℤ)

/-- Forward depth walk starting from `x₀ : ℝ`: `X_t(v) = x₀ - prefDisc(v, t) / K`
(steps `+α` on `true`, `-1` on `false`). -/
noncomputable def fwdDepth {m : ℕ} (S K : ℕ) (x₀ : ℝ) (v : Fin m → Bool) (t : ℕ) : ℝ :=
  x₀ - (prefDisc28 S K v t : ℝ) / (K : ℝ)

/-- Reversed depth walk starting from `x₀ : ℝ`: `Y_t(v) = x₀ + prefDisc(v, t) / K`
(steps `+1` on `false`, `-α` on `true`). -/
noncomputable def revDepth {m : ℕ} (S K : ℕ) (x₀ : ℝ) (v : Fin m → Bool) (t : ℕ) : ℝ :=
  x₀ + (prefDisc28 S K v t : ℝ) / (K : ℝ)

/-- Extend `v : Fin m → Bool` by one bit at the end. -/
def snocBit28 {m : ℕ} (v : Fin m → Bool) (bit : Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.1 < m then v ⟨i.1, h⟩ else bit

lemma onesBefore_snocBit28_le {m : ℕ} (v : Fin m → Bool) (bit : Bool) {t : ℕ} (ht : t ≤ m) :
    onesBefore (snocBit28 v bit) t = onesBefore v t := by
  unfold onesBefore
  refine Finset.card_bij (fun i hi => ⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < m := lt_of_lt_of_le hi.1 ht
    have hbit : snocBit28 v bit i = v ⟨i.1, hlt⟩ := by simp [snocBit28, hlt]
    rw [hbit] at hi; exact ⟨hi.1, hi.2⟩
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1, by simp [snocBit28, j.2, hj.2]⟩

lemma onesCount_snocBit28 {m : ℕ} (v : Fin m → Bool) (bit : Bool) :
    onesCount (snocBit28 v bit) = onesCount v + (if bit = true then 1 else 0) := by
  have h1 := onesBefore_eq_onesCount (snocBit28 v bit) (le_refl (m + 1))
  rw [onesBefore_succ (snocBit28 v bit) (Nat.lt_succ_self m),
      onesBefore_snocBit28_le v bit (le_refl m),
      onesBefore_eq_onesCount v (le_refl m)] at h1
  have hlast : snocBit28 v bit ⟨m, Nat.lt_succ_self m⟩ = bit := by simp [snocBit28]
  rw [hlast] at h1; exact h1.symm

lemma prefDisc28_snocBit_le {S K m : ℕ} (v : Fin m → Bool) (bit : Bool) {t : ℕ} (ht : t ≤ m) :
    prefDisc28 S K (snocBit28 v bit) t = prefDisc28 S K v t := by
  unfold prefDisc28; rw [onesBefore_snocBit28_le v bit ht]

lemma prefDisc28_snocBit_last {S K m : ℕ} (v : Fin m → Bool) (bit : Bool) :
    prefDisc28 S K (snocBit28 v bit) (m + 1) =
      prefDisc28 S K v m + (K : ℤ) - (if bit = true then (S : ℤ) else 0) := by
  unfold prefDisc28
  rw [onesBefore_succ (snocBit28 v bit) (Nat.lt_succ_self m),
      onesBefore_snocBit28_le v bit (le_refl m)]
  have hlast : snocBit28 v bit ⟨m, Nat.lt_succ_self m⟩ = bit := by simp [snocBit28]
  rw [hlast]; cases bit <;> simp <;> ring

lemma onesCount_le_len {m : ℕ} (v : Fin m → Bool) : onesCount v ≤ m := by
  unfold onesCount
  calc (Finset.univ.filter (fun i : Fin m => v i = true)).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp

/-- Generic Bernoulli word weight `p^{ones(v)} * (1 - p)^{m - ones(v)}`. -/
noncomputable def bernWeight {m : ℕ} (p : ℝ) (v : Fin m → Bool) : ℝ :=
  p ^ (onesCount v) * (1 - p) ^ (m - onesCount v)

lemma bernWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Fin m → Bool) :
    0 ≤ bernWeight p v := by
  unfold bernWeight
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

lemma bernWeight_snoc_true {m : ℕ} (p : ℝ) (v : Fin m → Bool) :
    bernWeight p (snocBit28 v true) = p * bernWeight p v := by
  unfold bernWeight
  rw [onesCount_snocBit28]
  simp only [↓reduceIte]
  have hle := onesCount_le_len v
  have hsub : m + 1 - (onesCount v + 1) = m - onesCount v := by omega
  rw [hsub, pow_succ]; ring

lemma bernWeight_snoc_false {m : ℕ} (p : ℝ) (v : Fin m → Bool) :
    bernWeight p (snocBit28 v false) = (1 - p) * bernWeight p v := by
  unfold bernWeight
  rw [onesCount_snocBit28]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hle := onesCount_le_len v
  have hsub : m + 1 - onesCount v = (m - onesCount v) + 1 := by omega
  rw [hsub, pow_succ]; ring

/-- Equivalence `(Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool)` via `snocBit28`. -/
def snocEquiv (m : ℕ) : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) where
  toFun x := snocBit28 x.1 x.2
  invFun w := (fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩, w ⟨m, Nat.lt_succ_self m⟩)
  left_inv := fun ⟨v, bit⟩ => by
    refine Prod.ext ?_ ?_
    · funext i; simp [snocBit28, i.2]
    · simp [snocBit28]
  right_inv w := by
    funext i
    dsimp only [snocBit28]
    split_ifs with h
    · rfl
    · have hi := i.2
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]

/-- **Generic Forward Supermartingale Engine (with optional exponential reward `r : ℝ → ℝ` and
contraction factor `ρ > 0`):**
If `Φ : ℝ → ℝ` is nonnegative, `Φ x = 0` for `x < 0`, and satisfies the one-step contraction
`p * r x * Φ (x + α) + (1 - p) * Φ (x - 1) ≤ ρ * Φ x` for all `x ∈ D` (where `D` is a domain
predicate such that `Φ x = 0` outside `D`), then for every length `m`:
`∑_{v : ∀ t ≤ m, fwdDepth v t ∈ D} bernWeight p v * Φ(fwdDepth v m) * (∏_{t : v t = true} r(fwdDepth v t)) ≤ ρ^m * Φ x₀`. -/
lemma fwd_supermartingale_engine {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) (ρ : ℝ) (D : ℝ → Prop) [DecidablePred D]
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x) (hρ_nn : 0 ≤ ρ)
    (hstep : ∀ x, D x →
      ((K : ℝ) / (S : ℝ)) * r x * Φ (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x - 1) ≤ ρ * Φ x)
    (x₀ : ℝ) (m : ℕ) :
    ∑ v : Fin m → Bool,
      (if ∀ t : Fin (m + 1), D (fwdDepth S K x₀ v t.1) then
        bernWeight ((K : ℝ) / (S : ℝ)) v * Φ (fwdDepth S K x₀ v m) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
      else 0) ≤ ρ ^ m * Φ x₀ := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hSR]; exact_mod_cast (le_of_lt hKS)
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton, pow_zero, one_mul]
    have hbw : bernWeight p (Fin.elim0 : Fin 0 → Bool) = 1 := by
      unfold bernWeight onesCount; simp
    have hfd0 : fwdDepth S K x₀ (Fin.elim0 : Fin 0 → Bool) 0 = x₀ := by
      unfold fwdDepth prefDisc28; rw [onesBefore_zero]; simp
    have hprod0 : (∏ t ∈ Finset.univ.filter (fun t : Fin 0 => (Fin.elim0 : Fin 0 → Bool) t = true),
        r (fwdDepth S K x₀ Fin.elim0 t.1)) = 1 := by simp
    rw [hbw, hfd0, hprod0, one_mul, mul_one]
    split_ifs with h
    · exact le_refl _
    · exact hΦ_nn x₀
  | succ m ih =>
    let term : (Fin (m + 1) → Bool) → ℝ := fun w =>
      if ∀ t : Fin (m + 2), D (fwdDepth S K x₀ w t.1) then
        bernWeight p w * Φ (fwdDepth S K x₀ w (m + 1)) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => w t = true), r (fwdDepth S K x₀ w t.1)
      else 0
    have hsplit : ∑ w : Fin (m + 1) → Bool, term w =
        ∑ v : Fin m → Bool, (term (snocBit28 v true) + term (snocBit28 v false)) := by
      rw [← Equiv.sum_comp (snocEquiv m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => by simp [snocEquiv]
    change ∑ w : Fin (m + 1) → Bool, term w ≤ _
    rw [hsplit]
    have hprod_snoc : ∀ (v : Fin m → Bool) (bit : Bool),
        (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => snocBit28 v bit t = true),
          r (fwdDepth S K x₀ (snocBit28 v bit) t.1)) =
        (∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)) *
        (if bit = true then r (fwdDepth S K x₀ v m) else 1) := by
      intro v bit
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit28 v bit t = true))
          (Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v bit t = true)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hunion : Finset.univ.filter (fun t : Fin (m + 1) => snocBit28 v bit t = true) =
          Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit28 v bit t = true) ∪
          Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v bit t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        have ht := t.2
        constructor
        · intro hb; by_cases hlt : t.1 < m
          · exact Or.inl ⟨hlt, hb⟩
          · exact Or.inr ⟨by omega, hb⟩
        · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun t ht => ⟨t.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht.1⟩) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have hbit : snocBit28 v bit t = v ⟨t.1, ht.1⟩ := by simp [snocBit28, ht.1]
          rw [← hbit]; exact ht.2
        · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j.2, by simp [snocBit28, j.2, hj]⟩
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          unfold fwdDepth; rw [prefDisc28_snocBit_le v bit (le_of_lt ht.1)]
      · cases bit with
        | false =>
          have hemp : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v false t = true) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨heq, htrue⟩
            have hfin : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
            rw [hfin] at htrue; simp [snocBit28] at htrue
          rw [hemp, Finset.prod_empty]; simp
        | true =>
          have hsing : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v true t = true) =
              {⟨m, Nat.lt_succ_self m⟩} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨heq, _⟩; exact Fin.ext heq
            · rintro rfl; exact ⟨rfl, by simp [snocBit28]⟩
          rw [hsing, Finset.prod_singleton]
          unfold fwdDepth; rw [prefDisc28_snocBit_le v true (le_refl m)]; simp
    have hpair : ∀ v : Fin m → Bool,
        term (snocBit28 v true) + term (snocBit28 v false) ≤
        ρ * (if ∀ t : Fin (m + 1), D (fwdDepth S K x₀ v t.1) then
              bernWeight p v * Φ (fwdDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
            else 0) := by
      intro v
      split_ifs with halive
      · set x := fwdDepth S K x₀ v m
        have hxD : D x := halive ⟨m, Nat.lt_succ_self m⟩
        set P := ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => hr_nn _
        have hW_nn : 0 ≤ bernWeight p v * P := mul_nonneg (bernWeight_nonneg hp0 hp1 v) hP_nn
        have hT_le : term (snocBit28 v true) ≤ bernWeight p v * P * (p * r x * Φ (x + α)) := by
          dsimp only [term]
          split_ifs with hc
          · rw [bernWeight_snoc_true, hprod_snoc]
            simp only [↓reduceIte]
            have hnext : fwdDepth S K x₀ (snocBit28 v true) (m + 1) = x + α := by
              dsimp only [x, α]; unfold fwdDepth
              rw [prefDisc28_snocBit_last]; simp only [↓reduceIte]
              push_cast; field_simp [ne_of_gt hKR]; ring
            rw [hnext]; exact le_of_eq (by ring)
          · exact mul_nonneg hW_nn (mul_nonneg (mul_nonneg hp0 (hr_nn x)) (hΦ_nn _))
        have hF_le : term (snocBit28 v false) ≤ bernWeight p v * P * ((1 - p) * Φ (x - 1)) := by
          dsimp only [term]
          split_ifs with hc
          · rw [bernWeight_snoc_false, hprod_snoc]
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
            have hnext : fwdDepth S K x₀ (snocBit28 v false) (m + 1) = x - 1 := by
              dsimp only [x]; unfold fwdDepth
              rw [prefDisc28_snocBit_last]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
              push_cast; field_simp [ne_of_gt hKR]; ring
            rw [hnext]; exact le_of_eq (by ring)
          · exact mul_nonneg hW_nn (mul_nonneg (by linarith) (hΦ_nn _))
        have hs := hstep x hxD
        calc term (snocBit28 v true) + term (snocBit28 v false)
            ≤ bernWeight p v * P * (p * r x * Φ (x + α) + (1 - p) * Φ (x - 1)) := by
              linarith only [hT_le, hF_le]
          _ ≤ bernWeight p v * P * (ρ * Φ x) := mul_le_mul_of_nonneg_left hs hW_nn
          _ = ρ * (bernWeight p v * Φ x * P) := by ring
      · rw [mul_zero]
        have hdead : ∀ bit : Bool, ¬ ∀ t : Fin (m + 2), D (fwdDepth S K x₀ (snocBit28 v bit) t.1) := by
          intro bit hall; apply halive; intro t
          have h := hall ⟨t.1, Nat.lt_succ_of_lt t.2⟩
          unfold fwdDepth at h ⊢
          rwa [prefDisc28_snocBit_le v bit (Nat.lt_succ_iff.mp t.2)] at h
        simp only [term, hdead true, hdead false, ↓reduceIte, add_zero, le_refl]
    calc ∑ v : Fin m → Bool, (term (snocBit28 v true) + term (snocBit28 v false))
        ≤ ∑ v : Fin m → Bool, ρ * (if ∀ t : Fin (m + 1), D (fwdDepth S K x₀ v t.1) then
              bernWeight p v * Φ (fwdDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
            else 0) := Finset.sum_le_sum fun v _ => hpair v
      _ = ρ * ∑ v : Fin m → Bool, (if ∀ t : Fin (m + 1), D (fwdDepth S K x₀ v t.1) then
              bernWeight p v * Φ (fwdDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
            else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ * (ρ ^ m * Φ x₀) := mul_le_mul_of_nonneg_left ih hρ_nn
      _ = ρ ^ (m + 1) * Φ x₀ := by rw [pow_succ]; ring

/-- **Generic Reversed Supermartingale Engine:**
If `Φ : ℝ → ℝ` is nonnegative, `Φ x = 0` outside `D`, and satisfies
`(1 - p) * Φ (x + 1) + p * r (x - α) * Φ (x - α) ≤ ρ * Φ x` for all `x ∈ D`, then for every `m`:
`∑_{v : ∀ t ≤ m, revDepth v t ∈ D} bernWeight p v * Φ(revDepth v m) * (∏_{t : v t = true} r(revDepth v (t + 1))) ≤ ρ^m * Φ x₀`. -/
lemma rev_supermartingale_engine {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) (ρ : ℝ) (D : ℝ → Prop) [DecidablePred D]
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x) (hρ_nn : 0 ≤ ρ)
    (hstep : ∀ x, D x →
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x + 1) +
      ((K : ℝ) / (S : ℝ)) * r (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
        Φ (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ ρ * Φ x)
    (x₀ : ℝ) (m : ℕ) :
    ∑ v : Fin m → Bool,
      (if ∀ t : Fin (m + 1), D (revDepth S K x₀ v t.1) then
        bernWeight ((K : ℝ) / (S : ℝ)) v * Φ (revDepth S K x₀ v m) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
      else 0) ≤ ρ ^ m * Φ x₀ := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hSR]; exact_mod_cast (le_of_lt hKS)
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton, pow_zero, one_mul]
    have hbw : bernWeight p (Fin.elim0 : Fin 0 → Bool) = 1 := by
      unfold bernWeight onesCount; simp
    have hrd0 : revDepth S K x₀ (Fin.elim0 : Fin 0 → Bool) 0 = x₀ := by
      unfold revDepth prefDisc28; rw [onesBefore_zero]; simp
    have hprod0 : (∏ t ∈ Finset.univ.filter (fun t : Fin 0 => (Fin.elim0 : Fin 0 → Bool) t = true),
        r (revDepth S K x₀ Fin.elim0 (t.1 + 1))) = 1 := by simp
    rw [hbw, hrd0, hprod0, one_mul, mul_one]
    split_ifs with h
    · exact le_refl _
    · exact hΦ_nn x₀
  | succ m ih =>
    let term : (Fin (m + 1) → Bool) → ℝ := fun w =>
      if ∀ t : Fin (m + 2), D (revDepth S K x₀ w t.1) then
        bernWeight p w * Φ (revDepth S K x₀ w (m + 1)) *
          ∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => w t = true), r (revDepth S K x₀ w (t.1 + 1))
      else 0
    have hsplit : ∑ w : Fin (m + 1) → Bool, term w =
        ∑ v : Fin m → Bool, (term (snocBit28 v true) + term (snocBit28 v false)) := by
      rw [← Equiv.sum_comp (snocEquiv m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => by simp [snocEquiv]
    change ∑ w : Fin (m + 1) → Bool, term w ≤ _
    rw [hsplit]
    have hprod_snoc : ∀ (v : Fin m → Bool) (bit : Bool),
        (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => snocBit28 v bit t = true),
          r (revDepth S K x₀ (snocBit28 v bit) (t.1 + 1))) =
        (∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))) *
        (if bit = true then r (revDepth S K x₀ (snocBit28 v true) (m + 1)) else 1) := by
      intro v bit
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit28 v bit t = true))
          (Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v bit t = true)) := by
        rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
      have hunion : Finset.univ.filter (fun t : Fin (m + 1) => snocBit28 v bit t = true) =
          Finset.univ.filter (fun t : Fin (m + 1) => t.1 < m ∧ snocBit28 v bit t = true) ∪
          Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v bit t = true) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        have ht := t.2
        constructor
        · intro hb; by_cases hlt : t.1 < m
          · exact Or.inl ⟨hlt, hb⟩
          · exact Or.inr ⟨by omega, hb⟩
        · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun t ht => ⟨t.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht.1⟩) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have hbit : snocBit28 v bit t = v ⟨t.1, ht.1⟩ := by simp [snocBit28, ht.1]
          rw [← hbit]; exact ht.2
        · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j.2, by simp [snocBit28, j.2, hj]⟩
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          unfold revDepth; rw [prefDisc28_snocBit_le v bit (by omega)]
      · cases bit with
        | false =>
          have hemp : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v false t = true) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨heq, htrue⟩
            have hfin : t = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
            rw [hfin] at htrue; simp [snocBit28] at htrue
          rw [hemp, Finset.prod_empty]; simp
        | true =>
          have hsing : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = m ∧ snocBit28 v true t = true) =
              {⟨m, Nat.lt_succ_self m⟩} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨heq, _⟩; exact Fin.ext heq
            · rintro rfl; exact ⟨rfl, by simp [snocBit28]⟩
          rw [hsing, Finset.prod_singleton]; simp
    have hpair : ∀ v : Fin m → Bool,
        term (snocBit28 v true) + term (snocBit28 v false) ≤
        ρ * (if ∀ t : Fin (m + 1), D (revDepth S K x₀ v t.1) then
              bernWeight p v * Φ (revDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
            else 0) := by
      intro v
      split_ifs with halive
      · set x := revDepth S K x₀ v m
        have hxD : D x := halive ⟨m, Nat.lt_succ_self m⟩
        set P := ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => hr_nn _
        have hW_nn : 0 ≤ bernWeight p v * P := mul_nonneg (bernWeight_nonneg hp0 hp1 v) hP_nn
        have hT_le : term (snocBit28 v true) ≤ bernWeight p v * P * (p * r (x - α) * Φ (x - α)) := by
          dsimp only [term]
          split_ifs with hc
          · rw [bernWeight_snoc_true, hprod_snoc]
            simp only [↓reduceIte]
            have hnext : revDepth S K x₀ (snocBit28 v true) (m + 1) = x - α := by
              dsimp only [x, α]; unfold revDepth
              rw [prefDisc28_snocBit_last]; simp only [↓reduceIte]
              push_cast; field_simp [ne_of_gt hKR]; ring
            rw [hnext]; exact le_of_eq (by ring)
          · exact mul_nonneg hW_nn (mul_nonneg (mul_nonneg hp0 (hr_nn _)) (hΦ_nn _))
        have hF_le : term (snocBit28 v false) ≤ bernWeight p v * P * ((1 - p) * Φ (x + 1)) := by
          dsimp only [term]
          split_ifs with hc
          · rw [bernWeight_snoc_false, hprod_snoc]
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
            have hnext : revDepth S K x₀ (snocBit28 v false) (m + 1) = x + 1 := by
              dsimp only [x]; unfold revDepth
              rw [prefDisc28_snocBit_last]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
              push_cast; field_simp [ne_of_gt hKR]; ring
            rw [hnext]; exact le_of_eq (by ring)
          · exact mul_nonneg hW_nn (mul_nonneg (by linarith) (hΦ_nn _))
        have hs := hstep x hxD
        calc term (snocBit28 v true) + term (snocBit28 v false)
            ≤ bernWeight p v * P * ((1 - p) * Φ (x + 1) + p * r (x - α) * Φ (x - α)) := by
              linarith only [hT_le, hF_le]
          _ ≤ bernWeight p v * P * (ρ * Φ x) := mul_le_mul_of_nonneg_left hs hW_nn
          _ = ρ * (bernWeight p v * Φ x * P) := by ring
      · rw [mul_zero]
        have hdead : ∀ bit : Bool, ¬ ∀ t : Fin (m + 2), D (revDepth S K x₀ (snocBit28 v bit) t.1) := by
          intro bit hall; apply halive; intro t
          have h := hall ⟨t.1, Nat.lt_succ_of_lt t.2⟩
          unfold revDepth at h ⊢
          rwa [prefDisc28_snocBit_le v bit (Nat.lt_succ_iff.mp t.2)] at h
        simp only [term, hdead true, hdead false, ↓reduceIte, add_zero, le_refl]
    calc ∑ v : Fin m → Bool, (term (snocBit28 v true) + term (snocBit28 v false))
        ≤ ∑ v : Fin m → Bool, ρ * (if ∀ t : Fin (m + 1), D (revDepth S K x₀ v t.1) then
              bernWeight p v * Φ (revDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
            else 0) := Finset.sum_le_sum fun v _ => hpair v
      _ = ρ * ∑ v : Fin m → Bool, (if ∀ t : Fin (m + 1), D (revDepth S K x₀ v t.1) then
              bernWeight p v * Φ (revDepth S K x₀ v m) *
                ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
            else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ * (ρ ^ m * Φ x₀) := mul_le_mul_of_nonneg_left ih hρ_nn
      _ = ρ ^ (m + 1) * Φ x₀ := by rw [pow_succ]; ring

end SurvivalEngine

/-! ### Section 2B: Stopped-at-`H` First-Hitting Decomposition, Quadratic Strip Bounds & `λ = 0` Survival -/

section SurvivalZero

/-- The Collatz density corridor `1584 * K ≤ 1000 * S ≤ 1585 * K` with `1 ≤ K`. -/
abbrev Corridor28 (S K : ℕ) : Prop :=
  1 ≤ K ∧ 1584 * K ≤ 1000 * S ∧ 1000 * S ≤ 1585 * K

lemma corridor28_K_lt_S {S K : ℕ} (hC : Corridor28 S K) : K < S := by
  rcases hC with ⟨hK, hlo, _⟩; omega

lemma corridor28_params {S K : ℕ} (hC : Corridor28 S K) :
    let p : ℝ := (K : ℝ) / (S : ℝ)
    let α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
    (1000 / 1585 : ℝ) ≤ p ∧ p ≤ (1000 / 1584 : ℝ) ∧
    (584 / 1584 : ℝ) ≤ 1 - p ∧ 1 - p ≤ (585 / 1585 : ℝ) ∧
    (584 / 1000 : ℝ) ≤ α ∧ α ≤ (585 / 1000 : ℝ) ∧
    p * α = 1 - p := by
  rcases hC with ⟨hK, hlo, hhi⟩
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hloR : 1584 * (K : ℝ) ≤ 1000 * (S : ℝ) := by exact_mod_cast hlo
  have hhiR : 1000 * (S : ℝ) ≤ 1585 * (K : ℝ) := by exact_mod_cast hhi
  dsimp only
  have hp_lo : (1000 / 1585 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hSR]; linarith only [hhiR]
  have hp_hi : (K : ℝ) / (S : ℝ) ≤ (1000 / 1584 : ℝ) := by
    rw [div_le_div_iff₀ hSR (by norm_num)]; linarith only [hloR]
  have hα_lo : (584 / 1000 : ℝ) ≤ ((S : ℝ) - (K : ℝ)) / (K : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hKR]; linarith only [hloR]
  have hα_hi : ((S : ℝ) - (K : ℝ)) / (K : ℝ) ≤ (585 / 1000 : ℝ) := by
    rw [div_le_div_iff₀ hKR (by norm_num)]; linarith only [hhiR]
  have hpa : ((K : ℝ) / (S : ℝ)) * (((S : ℝ) - (K : ℝ)) / (K : ℝ)) = 1 - (K : ℝ) / (S : ℝ) := by
    field_simp [ne_of_gt hKR, ne_of_gt hSR]
  exact ⟨hp_lo, hp_hi, by linarith only [hp_hi], by linarith only [hp_lo], hα_lo, hα_hi, hpa⟩

/-- Prepend one bit at the start of `v : Fin m → Bool`. -/
def consBit28 {m : ℕ} (bit : Bool) (v : Fin m → Bool) : Fin (m + 1) → Bool :=
  fun i => if h : i.1 = 0 then bit else v ⟨i.1 - 1, by omega⟩

/-- Equivalence `Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool)` via `consBit28`. -/
def consEquiv (m : ℕ) : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) where
  toFun x := consBit28 x.1 x.2
  invFun w := (w ⟨0, Nat.zero_lt_succ m⟩, fun i => w ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  left_inv x := by
    rcases x with ⟨bit, v⟩
    ext
    · simp [consBit28]
    · rename_i i; simp [consBit28]
  right_inv w := by
    funext i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0
      subst hi; simp [consBit28]
    · simp only [consBit28, h0, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

lemma onesBefore_consBit28_succ {m : ℕ} (bit : Bool) (v : Fin m → Bool) (t : ℕ) :
    onesBefore (consBit28 bit v) (t + 1) = (if bit = true then 1 else 0) + onesBefore v t := by
  unfold onesBefore
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin (m + 1) => i.1 = 0 ∧ consBit28 bit v i = true))
      (Finset.univ.filter (fun i : Fin (m + 1) => 0 < i.1 ∧ i.1 < t + 1 ∧ consBit28 bit v i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin (m + 1) => i.1 < t + 1 ∧ consBit28 bit v i = true) =
      Finset.univ.filter (fun i : Fin (m + 1) => i.1 = 0 ∧ consBit28 bit v i = true) ∪
      Finset.univ.filter (fun i : Fin (m + 1) => 0 < i.1 ∧ i.1 < t + 1 ∧ consBit28 bit v i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hb⟩
      by_cases h0 : i.1 = 0
      · exact Or.inl ⟨h0, hb⟩
      · exact Or.inr ⟨by omega, hlt, hb⟩
    · rintro (⟨h0, hb⟩ | ⟨_, hlt, hb⟩)
      · exact ⟨by omega, hb⟩
      · exact ⟨hlt, hb⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · cases bit with
    | false =>
      have hemp : Finset.univ.filter (fun i : Fin (m + 1) => i.1 = 0 ∧ consBit28 false v i = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hb⟩; simp [consBit28, h0] at hb
      rw [hemp]; simp
    | true =>
      have hsing : Finset.univ.filter (fun i : Fin (m + 1) => i.1 = 0 ∧ consBit28 true v i = true) =
          {⟨0, Nat.zero_lt_succ m⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _⟩; exact Fin.ext h0
        · rintro rfl; exact ⟨rfl, by simp [consBit28]⟩
      rw [hsing]; simp
  · refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hne : i.1 ≠ 0 := by omega
      have hbit : consBit28 bit v i = v ⟨i.1 - 1, by omega⟩ := by simp [consBit28, hne]
      rw [hbit] at hi
      exact ⟨by omega, hi.2.2⟩
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, by omega, by simp [consBit28, hj.2]⟩

lemma onesCount_consBit28 {m : ℕ} (bit : Bool) (v : Fin m → Bool) :
    onesCount (consBit28 bit v) = (if bit = true then 1 else 0) + onesCount v := by
  have h1 := onesBefore_eq_onesCount (consBit28 bit v) (le_refl (m + 1))
  rw [onesBefore_consBit28_succ, onesBefore_eq_onesCount v (le_refl m)] at h1
  exact h1.symm

lemma bernWeight_cons_true {m : ℕ} (p : ℝ) (v : Fin m → Bool) :
    bernWeight p (consBit28 true v) = p * bernWeight p v := by
  unfold bernWeight
  rw [onesCount_consBit28]
  simp only [↓reduceIte]
  have hle := onesCount_le_len v
  have hsub : m + 1 - (1 + onesCount v) = m - onesCount v := by omega
  rw [hsub, add_comm 1, pow_succ]; ring

lemma bernWeight_cons_false {m : ℕ} (p : ℝ) (v : Fin m → Bool) :
    bernWeight p (consBit28 false v) = (1 - p) * bernWeight p v := by
  unfold bernWeight
  rw [onesCount_consBit28]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have hle := onesCount_le_len v
  have hsub : m + 1 - onesCount v = (m - onesCount v) + 1 := by omega
  rw [hsub, pow_succ]; ring

lemma fwdDepth_zero {S K m : ℕ} (x₀ : ℝ) (v : Fin m → Bool) :
    fwdDepth S K x₀ v 0 = x₀ := by
  unfold fwdDepth prefDisc28; rw [onesBefore_zero]; simp

lemma revDepth_zero {S K m : ℕ} (x₀ : ℝ) (v : Fin m → Bool) :
    revDepth S K x₀ v 0 = x₀ := by
  unfold revDepth prefDisc28; rw [onesBefore_zero]; simp

lemma fwdDepth_consBit_succ {S K m : ℕ} (hK : 1 ≤ K) (x₀ : ℝ) (bit : Bool) (v : Fin m → Bool) (t : ℕ) :
    fwdDepth S K x₀ (consBit28 bit v) (t + 1) =
      fwdDepth S K (if bit = true then x₀ + ((S : ℝ) - (K : ℝ)) / (K : ℝ) else x₀ - 1) v t := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  unfold fwdDepth prefDisc28
  rw [onesBefore_consBit28_succ]
  cases bit <;> simp <;> field_simp [ne_of_gt hKR] <;> ring

lemma revDepth_consBit_succ {S K m : ℕ} (hK : 1 ≤ K) (x₀ : ℝ) (bit : Bool) (v : Fin m → Bool) (t : ℕ) :
    revDepth S K x₀ (consBit28 bit v) (t + 1) =
      revDepth S K (if bit = true then x₀ - ((S : ℝ) - (K : ℝ)) / (K : ℝ) else x₀ + 1) v t := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  unfold revDepth prefDisc28
  rw [onesBefore_consBit28_succ]
  cases bit <;> simp <;> field_simp [ne_of_gt hKR] <;> ring

/-- Forward survival weighted sum: paths of length `m` from `x₀` staying `≥ 0`. -/
noncomputable def fwdSurvSum (S K : ℕ) (r : ℝ → ℝ) (x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1 then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
    else 0

/-- Forward hitting weighted sum: surviving paths that hit `≥ H` at some `t ≤ m`. -/
noncomputable def fwdHitSum (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if (∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1) ∧ (∃ t : Fin (m + 1), H ≤ fwdDepth S K x₀ v t.1) then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
    else 0

/-- Forward strip-staying weighted sum: paths staying in `[0, H)` for all `t ≤ m`. -/
noncomputable def fwdStaySum (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1 ∧ fwdDepth S K x₀ v t.1 < H then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)
    else 0

/-- Reversed survival weighted sum: paths of length `m` from `x₀` staying `≥ 0`. -/
noncomputable def revSurvSum (S K : ℕ) (r : ℝ → ℝ) (x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1 then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
    else 0

/-- Reversed hitting weighted sum: surviving paths that hit `≥ H` at some `t ≤ m`. -/
noncomputable def revHitSum (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if (∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1) ∧ (∃ t : Fin (m + 1), H ≤ revDepth S K x₀ v t.1) then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
    else 0

/-- Reversed strip-staying weighted sum: paths staying in `[0, H)` for all `t ≤ m`. -/
noncomputable def revStaySum (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ v : Fin m → Bool,
    if ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1 ∧ revDepth S K x₀ v t.1 < H then
      bernWeight ((K : ℝ) / (S : ℝ)) v *
        ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))
    else 0

lemma fwdSurvSum_eq_stay_add_hit (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) :
    fwdSurvSum S K r x₀ m = fwdStaySum S K r H x₀ m + fwdHitSum S K r H x₀ m := by
  unfold fwdSurvSum fwdStaySum fwdHitSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1
  · by_cases hh : ∃ t : Fin (m + 1), H ≤ fwdDepth S K x₀ v t.1
    · have hnot : ¬ ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1 ∧ fwdDepth S K x₀ v t.1 < H := by
        rcases hh with ⟨t, ht⟩; intro hall; linarith [(hall t).2]
      simp [ha, hh]
    · have hall : ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1 ∧ fwdDepth S K x₀ v t.1 < H := by
        intro t; refine ⟨ha t, ?_⟩
        by_contra hge; push Not at hge; exact hh ⟨t, hge⟩
      simp [ha, hh, hall]
  · have hnot : ¬ ∀ t : Fin (m + 1), 0 ≤ fwdDepth S K x₀ v t.1 ∧ fwdDepth S K x₀ v t.1 < H :=
      fun hall => ha fun t => (hall t).1
    simp [ha, hnot]

lemma revSurvSum_eq_stay_add_hit (S K : ℕ) (r : ℝ → ℝ) (H x₀ : ℝ) (m : ℕ) :
    revSurvSum S K r x₀ m = revStaySum S K r H x₀ m + revHitSum S K r H x₀ m := by
  unfold revSurvSum revStaySum revHitSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1
  · by_cases hh : ∃ t : Fin (m + 1), H ≤ revDepth S K x₀ v t.1
    · have hnot : ¬ ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1 ∧ revDepth S K x₀ v t.1 < H := by
        rcases hh with ⟨t, ht⟩; intro hall; linarith [(hall t).2]
      simp [ha, hh]
    · have hall : ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1 ∧ revDepth S K x₀ v t.1 < H := by
        intro t; refine ⟨ha t, ?_⟩
        by_contra hge; push Not at hge; exact hh ⟨t, hge⟩
      simp [ha, hh, hall]
  · have hnot : ¬ ∀ t : Fin (m + 1), 0 ≤ revDepth S K x₀ v t.1 ∧ revDepth S K x₀ v t.1 < H :=
      fun hall => ha fun t => (hall t).1
    simp [ha, hnot]

/-- Plain supermartingale upper bound on `fwdSurvSum`: `fwdSurvSum ≤ Φ x₀ / c_Φ`. -/
lemma fwdSurvSum_le_of_plain {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) {c_Φ : ℝ} (hc : 0 < c_Φ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x)
    (hstep : ∀ x, 0 ≤ x →
      ((K : ℝ) / (S : ℝ)) * r x * Φ (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x - 1) ≤ Φ x)
    (x₀ : ℝ) (m : ℕ) :
    fwdSurvSum S K r x₀ m ≤ Φ x₀ / c_Φ := by
  have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
  have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < S by omega))]; exact_mod_cast (le_of_lt hKS)
  have heng := fwd_supermartingale_engine hK hKS Φ r 1 (fun x => 0 ≤ x)
    hΦ_nn hr_nn (by norm_num) (fun x hx => by simpa using hstep x hx) x₀ m
  rw [one_pow, one_mul] at heng
  have hmul : c_Φ * fwdSurvSum S K r x₀ m ≤ Φ x₀ := by
    unfold fwdSurvSum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) heng
    split_ifs with ha
    · have hlb := hΦ_lb _ (ha ⟨m, Nat.lt_succ_self m⟩)
      have hW_nn : 0 ≤ bernWeight ((K : ℝ) / (S : ℝ)) v *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1) :=
        mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
      calc c_Φ * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1))
          ≤ Φ (fwdDepth S K x₀ v m) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)) :=
            mul_le_mul_of_nonneg_right hlb hW_nn
        _ = bernWeight ((K : ℝ) / (S : ℝ)) v * Φ (fwdDepth S K x₀ v m) *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1) := by ring
    · simp
  exact (le_div_iff₀ hc).mpr (by linarith only [hmul])

/-- Plain supermartingale upper bound on `revSurvSum`: `revSurvSum ≤ Φ x₀ / c_Φ`. -/
lemma revSurvSum_le_of_plain {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) {c_Φ : ℝ} (hc : 0 < c_Φ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x)
    (hstep : ∀ x, 0 ≤ x →
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x + 1) +
      ((K : ℝ) / (S : ℝ)) * r (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
        Φ (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ Φ x)
    (x₀ : ℝ) (m : ℕ) :
    revSurvSum S K r x₀ m ≤ Φ x₀ / c_Φ := by
  have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
  have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < S by omega))]; exact_mod_cast (le_of_lt hKS)
  have heng := rev_supermartingale_engine hK hKS Φ r 1 (fun x => 0 ≤ x)
    hΦ_nn hr_nn (by norm_num) (fun x hx => by simpa using hstep x hx) x₀ m
  rw [one_pow, one_mul] at heng
  have hmul : c_Φ * revSurvSum S K r x₀ m ≤ Φ x₀ := by
    unfold revSurvSum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) heng
    split_ifs with ha
    · have hlb := hΦ_lb _ (ha ⟨m, Nat.lt_succ_self m⟩)
      have hW_nn : 0 ≤ bernWeight ((K : ℝ) / (S : ℝ)) v *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)) :=
        mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
      calc c_Φ * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)))
          ≤ Φ (revDepth S K x₀ v m) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))) :=
            mul_le_mul_of_nonneg_right hlb hW_nn
        _ = bernWeight ((K : ℝ) / (S : ℝ)) v * Φ (revDepth S K x₀ v m) *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)) := by ring
    · simp
  exact (le_div_iff₀ hc).mpr (by linarith only [hmul])

lemma ite_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] {a b : ℝ}
    (hiff : P ↔ Q) (hab : P → a = b) :
    (if P then a else 0) = (if Q then b else 0) := by
  by_cases hP : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hP), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hP))]
    exact hab hP
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hP), ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mpr hP))]

/-- **Forward First-Hitting Optional-Stopping Bound (via Pointwise-Min Supermartingale):**
If `Φ` is a plain supermartingale (`c_Φ ≤ Φ ≤ 1` on `x ≥ 0`) and `Ψ` is a Doob supermartingale
(`M_hit ≤ Ψ` on `x ≥ H`), then for ALL `m` and ALL `x₀ ≥ 0`:
`fwdHitSum S K r H x₀ m ≤ min (Ψ x₀) (M_hit * Φ x₀) / (M_hit * c_Φ)`. -/
lemma fwdHitSum_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ Ψ r : ℝ → ℝ) {H c_Φ M_hit : ℝ} (hc : 0 < c_Φ) (hM : 0 < M_hit)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hΨ_nn : ∀ x, 0 ≤ Ψ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x) (hΦ_ub : ∀ x, 0 ≤ x → Φ x ≤ 1)
    (hΨ_hit : ∀ x, H ≤ x → M_hit ≤ Ψ x)
    (hΦ_step : ∀ x, 0 ≤ x →
      ((K : ℝ) / (S : ℝ)) * r x * Φ (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x - 1) ≤ Φ x)
    (hΨ_step : ∀ x, 0 ≤ x →
      ((K : ℝ) / (S : ℝ)) * r x * Ψ (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
      (1 - (K : ℝ) / (S : ℝ)) * Ψ (x - 1) ≤ Ψ x)
    (m : ℕ) :
    ∀ x₀ : ℝ, 0 ≤ x₀ →
      fwdHitSum S K r H x₀ m ≤ min (Ψ x₀) (M_hit * Φ x₀) / (M_hit * c_Φ) := by
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one hSR]; exact_mod_cast (le_of_lt hKS)
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hKS_R : (K : ℝ) < (S : ℝ) := by exact_mod_cast hKS
    exact div_pos (by linarith only [hKS_R]) hKR
  have hden_pos : 0 < M_hit * c_Φ := mul_pos hM hc
  have hc_le1 : c_Φ ≤ 1 := le_trans (hΦ_lb 0 (le_refl 0)) (hΦ_ub 0 (le_refl 0))
  induction m with
  | zero =>
    intro x₀ hx₀
    unfold fwdHitSum
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    have hbw : bernWeight p (Fin.elim0 : Fin 0 → Bool) = 1 := by unfold bernWeight onesCount; simp
    have hpr : (∏ t ∈ Finset.univ.filter (fun t : Fin 0 => (Fin.elim0 : Fin 0 → Bool) t = true),
        r (fwdDepth S K x₀ Fin.elim0 t.1)) = 1 := by simp
    by_cases hH : H ≤ x₀
    · have hcond : (∀ t : Fin (0 + 1), 0 ≤ fwdDepth S K x₀ Fin.elim0 t.1) ∧
          (∃ t : Fin (0 + 1), H ≤ fwdDepth S K x₀ Fin.elim0 t.1) := by
        refine ⟨fun t => ?_, ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
        · have ht : t.1 = 0 := by omega
          rw [ht, fwdDepth_zero]; exact hx₀
        · rw [fwdDepth_zero]; exact hH
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hbw, hpr, mul_one, le_div_iff₀ hden_pos, one_mul, le_min_iff]
      exact ⟨le_trans (by nlinarith) (hΨ_hit x₀ hH),
        mul_le_mul_of_nonneg_left (hΦ_lb x₀ hx₀) (le_of_lt hM)⟩
    · have hnot : ¬ ((∀ t : Fin (0 + 1), 0 ≤ fwdDepth S K x₀ Fin.elim0 t.1) ∧
          (∃ t : Fin (0 + 1), H ≤ fwdDepth S K x₀ Fin.elim0 t.1)) := by
        rintro ⟨_, ⟨t, ht⟩⟩
        have h0 : t.1 = 0 := by omega
        rw [h0, fwdDepth_zero] at ht; exact hH ht
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact div_nonneg (le_min (hΨ_nn x₀) (mul_nonneg (le_of_lt hM) (hΦ_nn x₀))) (le_of_lt hden_pos)
  | succ m ih =>
    intro x₀ hx₀
    by_cases hH : H ≤ x₀
    · have hhit_le_surv : fwdHitSum S K r H x₀ (m + 1) ≤ fwdSurvSum S K r x₀ (m + 1) := by
        unfold fwdHitSum fwdSurvSum
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1 h2
        · exact le_refl _
        · exfalso; exact h2 h1.1
        · exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
        · exact le_refl 0
      have hsurv := fwdSurvSum_le_of_plain hK hKS Φ r hc hΦ_nn hr_nn hΦ_lb hΦ_step x₀ (m + 1)
      have hmin : min (Ψ x₀) (M_hit * Φ x₀) = M_hit * Φ x₀ :=
        min_eq_right (le_trans (mul_le_of_le_one_right (le_of_lt hM) (hΦ_ub x₀ hx₀)) (hΨ_hit x₀ hH))
      rw [hmin, mul_div_mul_left _ _ (ne_of_gt hM)]
      exact le_trans hhit_le_surv hsurv
    · push Not at hH
      -- Split over the first bit `consEquiv m : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool)`.
      have hprod_cons : ∀ (bit : Bool) (v : Fin m → Bool),
          (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 bit v t = true),
            r (fwdDepth S K x₀ (consBit28 bit v) t.1)) =
          (if bit = true then r x₀ else 1) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
            r (fwdDepth S K (if bit = true then x₀ + α else x₀ - 1) v t.1)) := by
        intro bit v
        have hdisj : Disjoint
            (Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 bit v t = true))
            (Finset.univ.filter (fun t : Fin (m + 1) => 0 < t.1 ∧ consBit28 bit v t = true)) := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        have hunion : Finset.univ.filter (fun t : Fin (m + 1) => consBit28 bit v t = true) =
            Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 bit v t = true) ∪
            Finset.univ.filter (fun t : Fin (m + 1) => 0 < t.1 ∧ consBit28 bit v t = true) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro hb; by_cases h0 : t.1 = 0
            · exact Or.inl ⟨h0, hb⟩
            · exact Or.inr ⟨by omega, hb⟩
          · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · cases bit with
          | false =>
            have hemp : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 false v t = true) = ∅ := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨h0, hb⟩; simp [consBit28, h0] at hb
            rw [hemp, Finset.prod_empty]; simp
          | true =>
            have hsing : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 true v t = true) =
                {⟨0, Nat.zero_lt_succ m⟩} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨h0, _⟩; exact Fin.ext h0
              · rintro rfl; exact ⟨rfl, by simp [consBit28]⟩
            rw [hsing, Finset.prod_singleton, fwdDepth_zero]; simp
        · refine Finset.prod_bij (fun t ht => ⟨t.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hne : t.1 ≠ 0 := by omega
            have hbit : consBit28 bit v t = v ⟨t.1 - 1, by omega⟩ := by simp [consBit28, hne]
            rw [← hbit]; exact ht.2
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_, Fin.ext (by simp)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, by simp [consBit28, hj]⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hEq := fwdDepth_consBit_succ (S := S) hK x₀ bit v (t.1 - 1)
            rw [show t.1 - 1 + 1 = t.1 by omega] at hEq
            exact congrArg r hEq
      have hcond_iff : ∀ (bit : Bool) (v : Fin m → Bool),
          ((∀ t : Fin (m + 1 + 1), 0 ≤ fwdDepth S K x₀ (consBit28 bit v) t.1) ∧
           (∃ t : Fin (m + 1 + 1), H ≤ fwdDepth S K x₀ (consBit28 bit v) t.1)) ↔
          ((∀ t : Fin (m + 1), 0 ≤ fwdDepth S K (if bit = true then x₀ + α else x₀ - 1) v t.1) ∧
           (∃ t : Fin (m + 1), H ≤ fwdDepth S K (if bit = true then x₀ + α else x₀ - 1) v t.1)) := by
        intro bit v
        constructor
        · rintro ⟨ha, ⟨t, ht⟩⟩
          refine ⟨fun s => ?_, ?_⟩
          · have hs := ha ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩
            rwa [fwdDepth_consBit_succ hK] at hs
          · have htne : t.1 ≠ 0 := by
              intro h0; rw [h0, fwdDepth_zero] at ht; linarith only [hH, ht]
            refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
            have hidx : t.1 = (t.1 - 1) + 1 := by omega
            rw [hidx, fwdDepth_consBit_succ hK] at ht; exact ht
        · rintro ⟨ha, ⟨s, hs⟩⟩
          refine ⟨fun t => ?_, ⟨⟨s.1 + 1, Nat.succ_lt_succ s.2⟩, ?_⟩⟩
          · by_cases h0 : t.1 = 0
            · rw [h0, fwdDepth_zero]; exact hx₀
            · have hidx : t.1 = (t.1 - 1) + 1 := by omega
              rw [hidx, fwdDepth_consBit_succ hK]
              exact ha ⟨t.1 - 1, by omega⟩
          · rwa [fwdDepth_consBit_succ hK]
      have hsplit : fwdHitSum S K r H x₀ (m + 1) =
          p * r x₀ * fwdHitSum S K r H (x₀ + α) m +
          (1 - p) * fwdHitSum S K r H (x₀ - 1) m := by
        unfold fwdHitSum
        rw [← Equiv.sum_comp (consEquiv m), Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_ite, mul_zero]
          refine ite_zero_congr (by simpa [consEquiv] using hcond_iff true v) fun _ => ?_
          change bernWeight p (consBit28 true v) *
              (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 true v t = true),
                r (fwdDepth S K x₀ (consBit28 true v) t.1)) = _
          rw [bernWeight_cons_true, hprod_cons]; simp only [↓reduceIte]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_ite, mul_zero]
          refine ite_zero_congr (by simpa [consEquiv] using hcond_iff false v) fun _ => ?_
          change bernWeight p (consBit28 false v) *
              (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 false v t = true),
                r (fwdDepth S K x₀ (consBit28 false v) t.1)) = _
          rw [bernWeight_cons_false, hprod_cons]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
      have hT_bd : fwdHitSum S K r H (x₀ + α) m ≤ min (Ψ (x₀ + α)) (M_hit * Φ (x₀ + α)) / (M_hit * c_Φ) :=
        ih (x₀ + α) (by linarith only [hx₀, hα_pos])
      have hF_bd : fwdHitSum S K r H (x₀ - 1) m ≤ min (Ψ (x₀ - 1)) (M_hit * Φ (x₀ - 1)) / (M_hit * c_Φ) := by
        by_cases hx1 : 0 ≤ x₀ - 1
        · exact ih (x₀ - 1) hx1
        · push Not at hx1
          have hzero : fwdHitSum S K r H (x₀ - 1) m = 0 := by
            unfold fwdHitSum
            refine Finset.sum_eq_zero fun v _ => ?_
            have hnot : ¬ ((∀ t : Fin (m + 1), 0 ≤ fwdDepth S K (x₀ - 1) v t.1) ∧
                (∃ t : Fin (m + 1), H ≤ fwdDepth S K (x₀ - 1) v t.1)) := by
              rintro ⟨ha, _⟩
              have h0 := ha ⟨0, Nat.zero_lt_succ m⟩
              rw [fwdDepth_zero] at h0; linarith only [h0, hx1]
            simp only [hnot, ↓reduceIte]
          rw [hzero]
          exact div_nonneg (le_min (hΨ_nn _) (mul_nonneg (le_of_lt hM) (hΦ_nn _))) (le_of_lt hden_pos)
      rw [hsplit, le_div_iff₀ hden_pos, le_min_iff]
      constructor
      · have h1 : fwdHitSum S K r H (x₀ + α) m * (M_hit * c_Φ) ≤ Ψ (x₀ + α) :=
          le_trans ((le_div_iff₀ hden_pos).mp hT_bd) (min_le_left _ _)
        have h2 : fwdHitSum S K r H (x₀ - 1) m * (M_hit * c_Φ) ≤ Ψ (x₀ - 1) :=
          le_trans ((le_div_iff₀ hden_pos).mp hF_bd) (min_le_left _ _)
        calc (p * r x₀ * fwdHitSum S K r H (x₀ + α) m + (1 - p) * fwdHitSum S K r H (x₀ - 1) m) * (M_hit * c_Φ)
            = p * r x₀ * (fwdHitSum S K r H (x₀ + α) m * (M_hit * c_Φ)) +
              (1 - p) * (fwdHitSum S K r H (x₀ - 1) m * (M_hit * c_Φ)) := by ring
          _ ≤ p * r x₀ * Ψ (x₀ + α) + (1 - p) * Ψ (x₀ - 1) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 (hr_nn x₀)))
                (mul_le_mul_of_nonneg_left h2 (by linarith only [hp1]))
          _ ≤ Ψ x₀ := hΨ_step x₀ hx₀
      · have h1 : fwdHitSum S K r H (x₀ + α) m * (M_hit * c_Φ) ≤ M_hit * Φ (x₀ + α) :=
          le_trans ((le_div_iff₀ hden_pos).mp hT_bd) (min_le_right _ _)
        have h2 : fwdHitSum S K r H (x₀ - 1) m * (M_hit * c_Φ) ≤ M_hit * Φ (x₀ - 1) :=
          le_trans ((le_div_iff₀ hden_pos).mp hF_bd) (min_le_right _ _)
        calc (p * r x₀ * fwdHitSum S K r H (x₀ + α) m + (1 - p) * fwdHitSum S K r H (x₀ - 1) m) * (M_hit * c_Φ)
            = p * r x₀ * (fwdHitSum S K r H (x₀ + α) m * (M_hit * c_Φ)) +
              (1 - p) * (fwdHitSum S K r H (x₀ - 1) m * (M_hit * c_Φ)) := by ring
          _ ≤ p * r x₀ * (M_hit * Φ (x₀ + α)) + (1 - p) * (M_hit * Φ (x₀ - 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 (hr_nn x₀)))
                (mul_le_mul_of_nonneg_left h2 (by linarith only [hp1]))
          _ = M_hit * (p * r x₀ * Φ (x₀ + α) + (1 - p) * Φ (x₀ - 1)) := by ring
          _ ≤ M_hit * Φ x₀ := mul_le_mul_of_nonneg_left (hΦ_step x₀ hx₀) (le_of_lt hM)

/-- **Reversed First-Hitting Optional-Stopping Bound (via Pointwise-Min Supermartingale):** -/
lemma revHitSum_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ Ψ r : ℝ → ℝ) {H c_Φ M_hit : ℝ} (hc : 0 < c_Φ) (hM : 0 < M_hit)
    (hΦ_nn : ∀ x, 0 ≤ Φ x) (hΨ_nn : ∀ x, 0 ≤ Ψ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x) (hΦ_ub : ∀ x, 0 ≤ x → Φ x ≤ 1)
    (hΨ_hit : ∀ x, H ≤ x → M_hit ≤ Ψ x)
    (hΦ_step : ∀ x, 0 ≤ x →
      (1 - (K : ℝ) / (S : ℝ)) * Φ (x + 1) +
      ((K : ℝ) / (S : ℝ)) * r (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
        Φ (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ Φ x)
    (hΨ_step : ∀ x, 0 ≤ x →
      (1 - (K : ℝ) / (S : ℝ)) * Ψ (x + 1) +
      ((K : ℝ) / (S : ℝ)) * r (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
        Ψ (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ Ψ x)
    (m : ℕ) :
    ∀ x₀ : ℝ, 0 ≤ x₀ →
      revHitSum S K r H x₀ m ≤ min (Ψ x₀) (M_hit * Φ x₀) / (M_hit * c_Φ) := by
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one hSR]; exact_mod_cast (le_of_lt hKS)
  have hden_pos : 0 < M_hit * c_Φ := mul_pos hM hc
  have hc_le1 : c_Φ ≤ 1 := le_trans (hΦ_lb 0 (le_refl 0)) (hΦ_ub 0 (le_refl 0))
  induction m with
  | zero =>
    intro x₀ hx₀
    unfold revHitSum
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    have hbw : bernWeight p (Fin.elim0 : Fin 0 → Bool) = 1 := by unfold bernWeight onesCount; simp
    have hpr : (∏ t ∈ Finset.univ.filter (fun t : Fin 0 => (Fin.elim0 : Fin 0 → Bool) t = true),
        r (revDepth S K x₀ Fin.elim0 (t.1 + 1))) = 1 := by simp
    by_cases hH : H ≤ x₀
    · have hcond : (∀ t : Fin (0 + 1), 0 ≤ revDepth S K x₀ Fin.elim0 t.1) ∧
          (∃ t : Fin (0 + 1), H ≤ revDepth S K x₀ Fin.elim0 t.1) := by
        refine ⟨fun t => ?_, ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
        · have ht : t.1 = 0 := by omega
          rw [ht, revDepth_zero]; exact hx₀
        · rw [revDepth_zero]; exact hH
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hbw, hpr, mul_one, le_div_iff₀ hden_pos, one_mul, le_min_iff]
      exact ⟨le_trans (by nlinarith) (hΨ_hit x₀ hH),
        mul_le_mul_of_nonneg_left (hΦ_lb x₀ hx₀) (le_of_lt hM)⟩
    · have hnot : ¬ ((∀ t : Fin (0 + 1), 0 ≤ revDepth S K x₀ Fin.elim0 t.1) ∧
          (∃ t : Fin (0 + 1), H ≤ revDepth S K x₀ Fin.elim0 t.1)) := by
        rintro ⟨_, ⟨t, ht⟩⟩
        have h0 : t.1 = 0 := by omega
        rw [h0, revDepth_zero] at ht; exact hH ht
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      exact div_nonneg (le_min (hΨ_nn x₀) (mul_nonneg (le_of_lt hM) (hΦ_nn x₀))) (le_of_lt hden_pos)
  | succ m ih =>
    intro x₀ hx₀
    by_cases hH : H ≤ x₀
    · have hhit_le_surv : revHitSum S K r H x₀ (m + 1) ≤ revSurvSum S K r x₀ (m + 1) := by
        unfold revHitSum revSurvSum
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1 h2
        · exact le_refl _
        · exfalso; exact h2 h1.1
        · exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
        · exact le_refl 0
      have hsurv := revSurvSum_le_of_plain hK hKS Φ r hc hΦ_nn hr_nn hΦ_lb hΦ_step x₀ (m + 1)
      have hmin : min (Ψ x₀) (M_hit * Φ x₀) = M_hit * Φ x₀ :=
        min_eq_right (le_trans (mul_le_of_le_one_right (le_of_lt hM) (hΦ_ub x₀ hx₀)) (hΨ_hit x₀ hH))
      rw [hmin, mul_div_mul_left _ _ (ne_of_gt hM)]
      exact le_trans hhit_le_surv hsurv
    · push Not at hH
      have hprod_cons : ∀ (bit : Bool) (v : Fin m → Bool),
          (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 bit v t = true),
            r (revDepth S K x₀ (consBit28 bit v) (t.1 + 1))) =
          (if bit = true then r (x₀ - α) else 1) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true),
            r (revDepth S K (if bit = true then x₀ - α else x₀ + 1) v (t.1 + 1))) := by
        intro bit v
        have hdisj : Disjoint
            (Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 bit v t = true))
            (Finset.univ.filter (fun t : Fin (m + 1) => 0 < t.1 ∧ consBit28 bit v t = true)) := by
          rw [Finset.disjoint_filter]; intro t _ h1 h2; omega
        have hunion : Finset.univ.filter (fun t : Fin (m + 1) => consBit28 bit v t = true) =
            Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 bit v t = true) ∪
            Finset.univ.filter (fun t : Fin (m + 1) => 0 < t.1 ∧ consBit28 bit v t = true) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro hb; by_cases h0 : t.1 = 0
            · exact Or.inl ⟨h0, hb⟩
            · exact Or.inr ⟨by omega, hb⟩
          · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
        rw [hunion, Finset.prod_union hdisj]
        congr 1
        · cases bit with
          | false =>
            have hemp : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 false v t = true) = ∅ := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨h0, hb⟩; simp [consBit28, h0] at hb
            rw [hemp, Finset.prod_empty]; simp
          | true =>
            have hsing : Finset.univ.filter (fun t : Fin (m + 1) => t.1 = 0 ∧ consBit28 true v t = true) =
                {⟨0, Nat.zero_lt_succ m⟩} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨h0, _⟩; exact Fin.ext h0
              · rintro rfl; exact ⟨rfl, by simp [consBit28]⟩
            rw [hsing, Finset.prod_singleton]
            simp only [↓reduceIte]
            rw [show (0 : ℕ) + 1 = 0 + 1 from rfl, revDepth_consBit_succ hK, revDepth_zero]
            simp [α]
        · refine Finset.prod_bij (fun t ht => ⟨t.1 - 1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; omega⟩) ?_ ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hne : t.1 ≠ 0 := by omega
            have hbit : consBit28 bit v t = v ⟨t.1 - 1, by omega⟩ := by simp [consBit28, hne]
            rw [← hbit]; exact ht.2
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, ?_, Fin.ext (by simp)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, by simp [consBit28, hj]⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hidx : t.1 + 1 = ((t.1 - 1) + 1) + 1 := by omega
            rw [hidx, revDepth_consBit_succ hK]
      have hcond_iff : ∀ (bit : Bool) (v : Fin m → Bool),
          ((∀ t : Fin (m + 1 + 1), 0 ≤ revDepth S K x₀ (consBit28 bit v) t.1) ∧
           (∃ t : Fin (m + 1 + 1), H ≤ revDepth S K x₀ (consBit28 bit v) t.1)) ↔
          ((∀ t : Fin (m + 1), 0 ≤ revDepth S K (if bit = true then x₀ - α else x₀ + 1) v t.1) ∧
           (∃ t : Fin (m + 1), H ≤ revDepth S K (if bit = true then x₀ - α else x₀ + 1) v t.1)) := by
        intro bit v
        constructor
        · rintro ⟨ha, ⟨t, ht⟩⟩
          refine ⟨fun s => ?_, ?_⟩
          · have hs := ha ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩
            rwa [revDepth_consBit_succ hK] at hs
          · have htne : t.1 ≠ 0 := by
              intro h0; rw [h0, revDepth_zero] at ht; linarith only [hH, ht]
            refine ⟨⟨t.1 - 1, by omega⟩, ?_⟩
            have hidx : t.1 = (t.1 - 1) + 1 := by omega
            rw [hidx, revDepth_consBit_succ hK] at ht; exact ht
        · rintro ⟨ha, ⟨s, hs⟩⟩
          refine ⟨fun t => ?_, ⟨⟨s.1 + 1, Nat.succ_lt_succ s.2⟩, ?_⟩⟩
          · by_cases h0 : t.1 = 0
            · rw [h0, revDepth_zero]; exact hx₀
            · have hidx : t.1 = (t.1 - 1) + 1 := by omega
              rw [hidx, revDepth_consBit_succ hK]
              exact ha ⟨t.1 - 1, by omega⟩
          · rwa [revDepth_consBit_succ hK]
      have hsplit : revHitSum S K r H x₀ (m + 1) =
          p * r (x₀ - α) * revHitSum S K r H (x₀ - α) m +
          (1 - p) * revHitSum S K r H (x₀ + 1) m := by
        unfold revHitSum
        rw [← Equiv.sum_comp (consEquiv m), Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_ite, mul_zero]
          refine ite_zero_congr (by simpa [consEquiv] using hcond_iff true v) fun _ => ?_
          change bernWeight p (consBit28 true v) *
              (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 true v t = true),
                r (revDepth S K x₀ (consBit28 true v) (t.1 + 1))) = _
          rw [bernWeight_cons_true, hprod_cons]; simp only [↓reduceIte]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [mul_ite, mul_zero]
          refine ite_zero_congr (by simpa [consEquiv] using hcond_iff false v) fun _ => ?_
          change bernWeight p (consBit28 false v) *
              (∏ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => consBit28 false v t = true),
                r (revDepth S K x₀ (consBit28 false v) (t.1 + 1))) = _
          rw [bernWeight_cons_false, hprod_cons]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; ring
      have hF_bd : revHitSum S K r H (x₀ + 1) m ≤ min (Ψ (x₀ + 1)) (M_hit * Φ (x₀ + 1)) / (M_hit * c_Φ) :=
        ih (x₀ + 1) (by linarith only [hx₀])
      have hT_bd : revHitSum S K r H (x₀ - α) m ≤ min (Ψ (x₀ - α)) (M_hit * Φ (x₀ - α)) / (M_hit * c_Φ) := by
        by_cases hxa : 0 ≤ x₀ - α
        · exact ih (x₀ - α) hxa
        · push Not at hxa
          have hzero : revHitSum S K r H (x₀ - α) m = 0 := by
            unfold revHitSum
            refine Finset.sum_eq_zero fun v _ => ?_
            have hnot : ¬ ((∀ t : Fin (m + 1), 0 ≤ revDepth S K (x₀ - α) v t.1) ∧
                (∃ t : Fin (m + 1), H ≤ revDepth S K (x₀ - α) v t.1)) := by
              rintro ⟨ha, _⟩
              have h0 := ha ⟨0, Nat.zero_lt_succ m⟩
              rw [revDepth_zero] at h0; linarith only [h0, hxa]
            simp only [hnot, ↓reduceIte]
          rw [hzero]
          exact div_nonneg (le_min (hΨ_nn _) (mul_nonneg (le_of_lt hM) (hΦ_nn _))) (le_of_lt hden_pos)
      rw [hsplit, le_div_iff₀ hden_pos, le_min_iff]
      constructor
      · have h1 : revHitSum S K r H (x₀ + 1) m * (M_hit * c_Φ) ≤ Ψ (x₀ + 1) :=
          le_trans ((le_div_iff₀ hden_pos).mp hF_bd) (min_le_left _ _)
        have h2 : revHitSum S K r H (x₀ - α) m * (M_hit * c_Φ) ≤ Ψ (x₀ - α) :=
          le_trans ((le_div_iff₀ hden_pos).mp hT_bd) (min_le_left _ _)
        calc (p * r (x₀ - α) * revHitSum S K r H (x₀ - α) m + (1 - p) * revHitSum S K r H (x₀ + 1) m) * (M_hit * c_Φ)
            = (1 - p) * (revHitSum S K r H (x₀ + 1) m * (M_hit * c_Φ)) +
              p * r (x₀ - α) * (revHitSum S K r H (x₀ - α) m * (M_hit * c_Φ)) := by ring
          _ ≤ (1 - p) * Ψ (x₀ + 1) + p * r (x₀ - α) * Ψ (x₀ - α) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith only [hp1]))
                (mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 (hr_nn _)))
          _ ≤ Ψ x₀ := hΨ_step x₀ hx₀
      · have h1 : revHitSum S K r H (x₀ + 1) m * (M_hit * c_Φ) ≤ M_hit * Φ (x₀ + 1) :=
          le_trans ((le_div_iff₀ hden_pos).mp hF_bd) (min_le_right _ _)
        have h2 : revHitSum S K r H (x₀ - α) m * (M_hit * c_Φ) ≤ M_hit * Φ (x₀ - α) :=
          le_trans ((le_div_iff₀ hden_pos).mp hT_bd) (min_le_right _ _)
        calc (p * r (x₀ - α) * revHitSum S K r H (x₀ - α) m + (1 - p) * revHitSum S K r H (x₀ + 1) m) * (M_hit * c_Φ)
            = (1 - p) * (revHitSum S K r H (x₀ + 1) m * (M_hit * c_Φ)) +
              p * r (x₀ - α) * (revHitSum S K r H (x₀ - α) m * (M_hit * c_Φ)) := by ring
          _ ≤ (1 - p) * (M_hit * Φ (x₀ + 1)) + p * r (x₀ - α) * (M_hit * Φ (x₀ - α)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith only [hp1]))
                (mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 (hr_nn _)))
          _ = M_hit * ((1 - p) * Φ (x₀ + 1) + p * r (x₀ - α) * Φ (x₀ - α)) := by ring
          _ ≤ M_hit * Φ x₀ := mul_le_mul_of_nonneg_left (hΦ_step x₀ hx₀) (le_of_lt hM)

/-- Elementary exponential contraction bound: for `0 ≤ c ≤ 1`, `(1 - c)^m ≤ exp(-c * m)`. -/
lemma one_sub_pow_le_exp {c : ℝ} (hc1 : c ≤ 1) (m : ℕ) :
    (1 - c) ^ m ≤ Real.exp (-c * (m : ℝ)) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by
    have := Real.add_one_le_exp (-c); linarith only [this]
  have h2 : (1 - c) ^ m ≤ (Real.exp (-c)) ^ m :=
    pow_le_pow_left₀ (by linarith only [hc1]) h1 m
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_comm] using h2

/-- **Generic Forward Quadratic-Strip Bound (`fwdStaySum`):** -/
lemma fwdStaySum_quad_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) {H c_Q c_Φ : ℝ} (hH : 1 ≤ H) (hcQ1 : c_Q ≤ H ^ 2)
    (hcΦ : 0 < c_Φ) (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x)
    (hQ_step : ∀ x, 0 ≤ x → x < H →
      let Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
      ((K : ℝ) / (S : ℝ)) * r x * Q (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
      (1 - (K : ℝ) / (S : ℝ)) * Q (x - 1) ≤ (1 - c_Q / H ^ 2) * Q x)
    (x₀ : ℝ) (m : ℕ) :
    fwdStaySum S K r H x₀ m ≤ (2 * Φ x₀ / c_Φ) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
  set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
  have hH2_pos : 0 < H ^ 2 := by positivity
  have hρ_nn : 0 ≤ 1 - c_Q / H ^ 2 := by
    have : c_Q / H ^ 2 ≤ 1 := (div_le_one hH2_pos).mpr hcQ1
    linarith only [this]
  have hQ_nn : ∀ y, 0 ≤ Q y := by
    intro y; dsimp only [Q]; split_ifs with h
    · have : y ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith [h.1, hH]) (le_of_lt h.2)
      exact mul_nonneg (by linarith only [this, hH2_pos]) (hΦ_nn y)
    · exact le_refl 0
  have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
  have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < S by omega))]; exact_mod_cast (le_of_lt hKS)
  have heng := fwd_supermartingale_engine hK hKS Q r (1 - c_Q / H ^ 2) (fun y => 0 ≤ y ∧ y < H)
    hQ_nn hr_nn hρ_nn (fun x hx => hQ_step x hx.1 hx.2) x₀ m
  have hmul : (H ^ 2 * c_Φ) * fwdStaySum S K r H x₀ m ≤ (1 - c_Q / H ^ 2) ^ m * Q x₀ := by
    unfold fwdStaySum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) heng
    split_ifs with ha
    · have hm := ha ⟨m, Nat.lt_succ_self m⟩
      have hQ_lb : H ^ 2 * c_Φ ≤ Q (fwdDepth S K x₀ v m) := by
        dsimp only [Q]; simp only [hm, and_self, ↓reduceIte]
        have hsq : (fwdDepth S K x₀ v m) ^ 2 ≤ H ^ 2 :=
          sq_le_sq' (by linarith [hm.1, hH]) (le_of_lt hm.2)
        exact mul_le_mul (by linarith only [hsq]) (hΦ_lb _ hm.1) (le_of_lt hcΦ) (by linarith only [hsq, hH2_pos])
      have hW_nn : 0 ≤ bernWeight ((K : ℝ) / (S : ℝ)) v *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1) :=
        mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
      calc (H ^ 2 * c_Φ) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1))
          ≤ Q (fwdDepth S K x₀ v m) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1)) :=
            mul_le_mul_of_nonneg_right hQ_lb hW_nn
        _ = bernWeight ((K : ℝ) / (S : ℝ)) v * Q (fwdDepth S K x₀ v m) *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (fwdDepth S K x₀ v t.1) := by ring
    · simp
  have hQx₀ : Q x₀ ≤ 2 * H ^ 2 * Φ x₀ := by
    dsimp only [Q]; split_ifs with h
    · have : 2 * H ^ 2 - x₀ ^ 2 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg x₀]
      exact mul_le_mul_of_nonneg_right this (hΦ_nn x₀)
    · exact mul_nonneg (by positivity) (hΦ_nn x₀)
  have hexp : (1 - c_Q / H ^ 2) ^ m ≤ Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
    have h := one_sub_pow_le_exp ((div_le_one hH2_pos).mpr hcQ1) m
    have heq : -(c_Q / H ^ 2) * (m : ℝ) = -c_Q * (m : ℝ) / H ^ 2 := by ring
    rwa [heq] at h
  have hcomb : (H ^ 2 * c_Φ) * fwdStaySum S K r H x₀ m ≤
      (2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) :=
    calc (H ^ 2 * c_Φ) * fwdStaySum S K r H x₀ m
        ≤ (1 - c_Q / H ^ 2) ^ m * Q x₀ := hmul
      _ ≤ Real.exp (-c_Q * (m : ℝ) / H ^ 2) * (2 * H ^ 2 * Φ x₀) :=
          mul_le_mul hexp hQx₀ (hQ_nn x₀) (le_of_lt (Real.exp_pos _))
      _ = (2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by ring
  have hden_pos : 0 < H ^ 2 * c_Φ := mul_pos hH2_pos hcΦ
  calc fwdStaySum S K r H x₀ m
      ≤ ((2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2)) / (H ^ 2 * c_Φ) :=
        (le_div_iff₀ hden_pos).mpr (by linarith only [hcomb])
    _ = (2 * Φ x₀ / c_Φ) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
        field_simp [ne_of_gt hH2_pos, ne_of_gt hcΦ]

/-- **Generic Reversed Quadratic-Strip Bound (`revStaySum`):** -/
lemma revStaySum_quad_le {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    (Φ r : ℝ → ℝ) {H c_Q c_Φ : ℝ} (hH : 1 ≤ H) (hcQ1 : c_Q ≤ H ^ 2)
    (hcΦ : 0 < c_Φ) (hΦ_nn : ∀ x, 0 ≤ Φ x) (hr_nn : ∀ x, 0 ≤ r x)
    (hΦ_lb : ∀ x, 0 ≤ x → c_Φ ≤ Φ x)
    (hQ_step : ∀ x, 0 ≤ x → x < H →
      let Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
      (1 - (K : ℝ) / (S : ℝ)) * Q (x + 1) +
      ((K : ℝ) / (S : ℝ)) * r (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
        Q (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ (1 - c_Q / H ^ 2) * Q x)
    (x₀ : ℝ) (m : ℕ) :
    revStaySum S K r H x₀ m ≤ (2 * Φ x₀ / c_Φ) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
  set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
  have hH2_pos : 0 < H ^ 2 := by positivity
  have hρ_nn : 0 ≤ 1 - c_Q / H ^ 2 := by
    have : c_Q / H ^ 2 ≤ 1 := (div_le_one hH2_pos).mpr hcQ1
    linarith only [this]
  have hQ_nn : ∀ y, 0 ≤ Q y := by
    intro y; dsimp only [Q]; split_ifs with h
    · have : y ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith [h.1, hH]) (le_of_lt h.2)
      exact mul_nonneg (by linarith only [this, hH2_pos]) (hΦ_nn y)
    · exact le_refl 0
  have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
  have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < S by omega))]; exact_mod_cast (le_of_lt hKS)
  have heng := rev_supermartingale_engine hK hKS Q r (1 - c_Q / H ^ 2) (fun y => 0 ≤ y ∧ y < H)
    hQ_nn hr_nn hρ_nn (fun x hx => hQ_step x hx.1 hx.2) x₀ m
  have hmul : (H ^ 2 * c_Φ) * revStaySum S K r H x₀ m ≤ (1 - c_Q / H ^ 2) ^ m * Q x₀ := by
    unfold revStaySum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) heng
    split_ifs with ha
    · have hm := ha ⟨m, Nat.lt_succ_self m⟩
      have hQ_lb : H ^ 2 * c_Φ ≤ Q (revDepth S K x₀ v m) := by
        dsimp only [Q]; simp only [hm, and_self, ↓reduceIte]
        have hsq : (revDepth S K x₀ v m) ^ 2 ≤ H ^ 2 :=
          sq_le_sq' (by linarith [hm.1, hH]) (le_of_lt hm.2)
        exact mul_le_mul (by linarith only [hsq]) (hΦ_lb _ hm.1) (le_of_lt hcΦ) (by linarith only [hsq, hH2_pos])
      have hW_nn : 0 ≤ bernWeight ((K : ℝ) / (S : ℝ)) v *
          ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)) :=
        mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => hr_nn _)
      calc (H ^ 2 * c_Φ) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)))
          ≤ Q (revDepth S K x₀ v m) * (bernWeight ((K : ℝ) / (S : ℝ)) v *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1))) :=
            mul_le_mul_of_nonneg_right hQ_lb hW_nn
        _ = bernWeight ((K : ℝ) / (S : ℝ)) v * Q (revDepth S K x₀ v m) *
              ∏ t ∈ Finset.univ.filter (fun t : Fin m => v t = true), r (revDepth S K x₀ v (t.1 + 1)) := by ring
    · simp
  have hQx₀ : Q x₀ ≤ 2 * H ^ 2 * Φ x₀ := by
    dsimp only [Q]; split_ifs with h
    · have : 2 * H ^ 2 - x₀ ^ 2 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg x₀]
      exact mul_le_mul_of_nonneg_right this (hΦ_nn x₀)
    · exact mul_nonneg (by positivity) (hΦ_nn x₀)
  have hexp : (1 - c_Q / H ^ 2) ^ m ≤ Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
    have h := one_sub_pow_le_exp ((div_le_one hH2_pos).mpr hcQ1) m
    have heq : -(c_Q / H ^ 2) * (m : ℝ) = -c_Q * (m : ℝ) / H ^ 2 := by ring
    rwa [heq] at h
  have hcomb : (H ^ 2 * c_Φ) * revStaySum S K r H x₀ m ≤
      (2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) :=
    calc (H ^ 2 * c_Φ) * revStaySum S K r H x₀ m
        ≤ (1 - c_Q / H ^ 2) ^ m * Q x₀ := hmul
      _ ≤ Real.exp (-c_Q * (m : ℝ) / H ^ 2) * (2 * H ^ 2 * Φ x₀) :=
          mul_le_mul hexp hQx₀ (hQ_nn x₀) (le_of_lt (Real.exp_pos _))
      _ = (2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by ring
  have hden_pos : 0 < H ^ 2 * c_Φ := mul_pos hH2_pos hcΦ
  calc revStaySum S K r H x₀ m
      ≤ ((2 * H ^ 2 * Φ x₀) * Real.exp (-c_Q * (m : ℝ) / H ^ 2)) / (H ^ 2 * c_Φ) :=
        (le_div_iff₀ hden_pos).mpr (by linarith only [hcomb])
    _ = (2 * Φ x₀ / c_Φ) * Real.exp (-c_Q * (m : ℝ) / H ^ 2) := by
        field_simp [ne_of_gt hH2_pos, ne_of_gt hcΦ]

/-- **`λ = 0` Forward Survival Bound (arbitrary `x₀ ≥ 0`, `H ≥ 3`):** -/
lemma fwd_survival_zero_H_le {S K : ℕ} (hC : Corridor28 S K)
    {H x₀ : ℝ} (hH : 3 ≤ H) (hx₀ : 0 ≤ x₀) (m : ℕ) :
    fwdSurvSum S K (fun _ => 1) x₀ m ≤ (x₀ + 1) / (H + 1) + 2 * Real.exp (-(m : ℝ) / (4 * H ^ 2)) := by
  have hKS := corridor28_K_lt_S hC
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  let Φ : ℝ → ℝ := fun y => if 0 ≤ y then 1 else 0
  let Ψ : ℝ → ℝ := fun y => if 0 ≤ y then y + 1 else 0
  have hΦ_step : ∀ x, 0 ≤ x → p * 1 * Φ (x + α) + (1 - p) * Φ (x - 1) ≤ Φ x := by
    intro x hx; dsimp only [Φ]
    have hxα : 0 ≤ x + α := by linarith only [hx, hα_lo]
    simp only [hx, hxα, ↓reduceIte]
    split_ifs <;> linarith only [hp_lo, hp_hi]
  have hΨ_step : ∀ x, 0 ≤ x → p * 1 * Ψ (x + α) + (1 - p) * Ψ (x - 1) ≤ Ψ x := by
    intro x hx; dsimp only [Ψ]
    have hxα : 0 ≤ x + α := by linarith only [hx, hα_lo]
    simp only [hx, hxα, ↓reduceIte]
    have hlin : p * 1 * (x + α + 1) + (1 - p) * (x - 1 + 1) = x + 1 := by linear_combination hpa
    split_ifs with h1
    · exact le_of_eq hlin
    · have h0 : 0 ≤ (1 - p) * x := mul_nonneg (by linarith only [hp_hi]) hx
      linarith only [hlin, h0]
  have hhit := fwdHitSum_le hC.1 hKS Φ Ψ (fun _ => 1) (H := H) (c_Φ := 1) (M_hit := H + 1)
    (by norm_num) (by linarith only [hH])
    (fun y => by dsimp only [Φ]; split_ifs <;> norm_num)
    (fun y => by dsimp only [Ψ]; split_ifs with hy <;> linarith)
    (fun _ => by norm_num)
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun y hy => by
      dsimp only [Ψ]
      have hy0 : 0 ≤ y := by linarith only [hy, hH]
      simp only [hy0, ↓reduceIte]
      linarith only [hy])
    hΦ_step hΨ_step m x₀ hx₀
  have hhit' : fwdHitSum S K (fun _ => 1) H x₀ m ≤ (x₀ + 1) / (H + 1) := by
    refine le_trans hhit ?_
    rw [mul_one]
    exact div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (by dsimp only [Ψ]; simp only [hx₀, ↓reduceIte, le_refl]))
      (by linarith only [hH])
  have hstay := fwdStaySum_quad_le hC.1 hKS Φ (fun _ => 1) (H := H) (c_Q := 1 / 4) (c_Φ := 1)
    (by linarith only [hH]) (by nlinarith only [hH]) (by norm_num)
    (fun y => by dsimp only [Φ]; split_ifs <;> norm_num) (fun _ => by norm_num)
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun x hx0 hxH => by
      dsimp only
      set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
      change p * 1 * Q (x + α) + (1 - p) * Q (x - 1) ≤ (1 - (1 / 4 : ℝ) / H ^ 2) * Q x
      have hQx : Q x = 2 * H ^ 2 - x ^ 2 := by
        dsimp only [Q, Φ]; simp only [hx0, hxH, and_self, ↓reduceIte, mul_one]
      have hH_sq : (H + 1) ^ 2 ≤ 2 * H ^ 2 := by nlinarith only [hH]
      have hQ_plus : Q (x + α) ≤ 2 * H ^ 2 - (x + α) ^ 2 := by
        dsimp only [Q]; split_ifs with h
        · dsimp only [Φ]; simp only [h.1, ↓reduceIte, mul_one, le_refl]
        · have hlt : x + α ≤ H + 1 := by linarith only [hxH, hα_hi]
          have hsq : (x + α) ^ 2 ≤ (H + 1) ^ 2 := sq_le_sq' (by linarith only [hx0, hα_lo, hH]) hlt
          linarith only [hsq, hH_sq]
      rw [hQx]
      by_cases hx1 : 1 ≤ x
      · have hQ_minus : Q (x - 1) ≤ 2 * H ^ 2 - (x - 1) ^ 2 := by
          dsimp only [Q]; split_ifs with h
          · dsimp only [Φ]; simp only [h.1, ↓reduceIte, mul_one, le_refl]
          · exfalso; exact h ⟨by linarith only [hx1], by linarith only [hxH]⟩
        have hstep1 : p * 1 * Q (x + α) + (1 - p) * Q (x - 1) ≤
            p * (2 * H ^ 2 - (x + α) ^ 2) + (1 - p) * (2 * H ^ 2 - (x - 1) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hQ_plus (show 0 ≤ p by linarith only [hp_lo])
          have := mul_le_mul_of_nonneg_left hQ_minus (show 0 ≤ 1 - p by linarith only [hq_lo])
          linarith
        have hvar : p * (2 * H ^ 2 - (x + α) ^ 2) + (1 - p) * (2 * H ^ 2 - (x - 1) ^ 2) =
            (2 * H ^ 2 - x ^ 2) - 2 * x * (p * α - (1 - p)) - (p * α ^ 2 + (1 - p)) := by ring
        have hdrop : (1 / 2 : ℝ) ≤ p * α ^ 2 + (1 - p) := by
          have : p * α ^ 2 + (1 - p) = (1 - p) * α + (1 - p) := by
            calc p * α ^ 2 + (1 - p) = (p * α) * α + (1 - p) := by ring
              _ = (1 - p) * α + (1 - p) := by rw [hpa]
          have h1 : (584 / 1584 : ℝ) * (584 / 1000 : ℝ) ≤ (1 - p) * α :=
            mul_le_mul hq_lo hα_lo (by norm_num) (by linarith only [hq_lo])
          linarith only [this, h1, hq_lo]
        have hdiv_le : (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2 - x ^ 2) ≤ 1 / 2 := by
          have h1 : 2 * H ^ 2 - x ^ 2 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg x]
          have hH2 : (0 : ℝ) < H ^ 2 := by positivity
          calc (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2 - x ^ 2)
              ≤ (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 / 2 := by field_simp [ne_of_gt hH2]; ring
        rw [hpa, sub_self, mul_zero, sub_zero] at hvar
        linarith only [hstep1, hvar, hdrop, hdiv_le]
      · have hQ_minus : Q (x - 1) = 0 := by
          dsimp only [Q]; have hnot : ¬ (0 ≤ x - 1 ∧ x - 1 < H) := fun h => by linarith only [h.1, hx1]
          simp only [hnot, ↓reduceIte]
        rw [hQ_minus, mul_zero, add_zero, mul_one]
        have hsq : x ^ 2 ≤ (x + α) ^ 2 := sq_le_sq' (by linarith only [hx0, hα_lo]) (by linarith only [hα_lo])
        have hQx_nn : 0 ≤ 2 * H ^ 2 - x ^ 2 := by
          have : x ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith only [hx0, hH]) (le_of_lt hxH)
          nlinarith only [this, hH]
        have hple : p ≤ 1 - (1 / 4 : ℝ) / H ^ 2 := by
          have hH2 : (9 : ℝ) ≤ H ^ 2 := by nlinarith only [hH]
          have : (1 / 4 : ℝ) / H ^ 2 ≤ (1 / 4 : ℝ) / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH2
          linarith only [hp_hi, this]
        calc p * Q (x + α) ≤ p * (2 * H ^ 2 - x ^ 2) :=
              mul_le_mul_of_nonneg_left (le_trans hQ_plus (by linarith only [hsq])) (by linarith only [hp_lo])
          _ ≤ (1 - (1 / 4 : ℝ) / H ^ 2) * (2 * H ^ 2 - x ^ 2) :=
              mul_le_mul_of_nonneg_right hple hQx_nn)
    x₀ m
  have hstay' : fwdStaySum S K (fun _ => 1) H x₀ m ≤ 2 * Real.exp (-(m : ℝ) / (4 * H ^ 2)) := by
    have hΦx : Φ x₀ = 1 := by dsimp only [Φ]; simp only [hx₀, ↓reduceIte]
    rw [hΦx] at hstay
    have heq : -(1 / 4 : ℝ) * (m : ℝ) / H ^ 2 = -(m : ℝ) / (4 * H ^ 2) := by ring
    rw [heq] at hstay
    linarith only [hstay]
  rw [fwdSurvSum_eq_stay_add_hit S K (fun _ => 1) H x₀ m]
  linarith only [hhit', hstay']

/-- **`λ = 0` Reversed Survival Bound (arbitrary `x₀ ≥ 0`, `H ≥ 3`):** -/
lemma rev_survival_zero_H_le {S K : ℕ} (hC : Corridor28 S K)
    {H x₀ : ℝ} (hH : 3 ≤ H) (hx₀ : 0 ≤ x₀) (m : ℕ) :
    revSurvSum S K (fun _ => 1) x₀ m ≤ (x₀ + 1) / (H + 1) + 2 * Real.exp (-(m : ℝ) / (4 * H ^ 2)) := by
  have hKS := corridor28_K_lt_S hC
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  let Φ : ℝ → ℝ := fun y => if 0 ≤ y then 1 else 0
  let Ψ : ℝ → ℝ := fun y => if 0 ≤ y then y + 1 else 0
  have hΦ_step : ∀ x, 0 ≤ x → (1 - p) * Φ (x + 1) + p * 1 * Φ (x - α) ≤ Φ x := by
    intro x hx; dsimp only [Φ]
    have hx1 : 0 ≤ x + 1 := by linarith only [hx]
    simp only [hx, hx1, ↓reduceIte]
    split_ifs <;> linarith only [hp_lo, hp_hi]
  have hΨ_step : ∀ x, 0 ≤ x → (1 - p) * Ψ (x + 1) + p * 1 * Ψ (x - α) ≤ Ψ x := by
    intro x hx; dsimp only [Ψ]
    have hx1 : 0 ≤ x + 1 := by linarith only [hx]
    simp only [hx, hx1, ↓reduceIte]
    have hlin : (1 - p) * (x + 1 + 1) + p * 1 * (x - α + 1) = x + 1 := by linear_combination -hpa
    split_ifs with h1
    · exact le_of_eq hlin
    · have h0 : 0 ≤ p * 1 * (x - α + 1) :=
        mul_nonneg (by linarith only [hp_lo]) (by linarith only [hx, hα_hi])
      linarith only [hlin, h0]
  have hhit := revHitSum_le hC.1 hKS Φ Ψ (fun _ => 1) (H := H) (c_Φ := 1) (M_hit := H + 1)
    (by norm_num) (by linarith only [hH])
    (fun y => by dsimp only [Φ]; split_ifs <;> norm_num)
    (fun y => by dsimp only [Ψ]; split_ifs with hy <;> linarith)
    (fun _ => by norm_num)
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun y hy => by
      dsimp only [Ψ]
      have hy0 : 0 ≤ y := by linarith only [hy, hH]
      simp only [hy0, ↓reduceIte]
      linarith only [hy])
    hΦ_step hΨ_step m x₀ hx₀
  have hhit' : revHitSum S K (fun _ => 1) H x₀ m ≤ (x₀ + 1) / (H + 1) := by
    refine le_trans hhit ?_
    rw [mul_one]
    exact div_le_div_of_nonneg_right
      (le_trans (min_le_left _ _) (by dsimp only [Ψ]; simp only [hx₀, ↓reduceIte, le_refl]))
      (by linarith only [hH])
  have hstay := revStaySum_quad_le hC.1 hKS Φ (fun _ => 1) (H := H) (c_Q := 1 / 4) (c_Φ := 1)
    (by linarith only [hH]) (by nlinarith only [hH]) (by norm_num)
    (fun y => by dsimp only [Φ]; split_ifs <;> norm_num) (fun _ => by norm_num)
    (fun y hy => by dsimp only [Φ]; simp only [hy, ↓reduceIte, le_refl])
    (fun x hx0 hxH => by
      dsimp only
      set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * Φ y else 0
      change (1 - p) * Q (x + 1) + p * 1 * Q (x - α) ≤ (1 - (1 / 4 : ℝ) / H ^ 2) * Q x
      have hQx : Q x = 2 * H ^ 2 - x ^ 2 := by
        dsimp only [Q, Φ]; simp only [hx0, hxH, and_self, ↓reduceIte, mul_one]
      have hH_sq : (H + 1) ^ 2 ≤ 2 * H ^ 2 := by nlinarith only [hH]
      have hQ_plus : Q (x + 1) ≤ 2 * H ^ 2 - (x + 1) ^ 2 := by
        dsimp only [Q]; split_ifs with h
        · dsimp only [Φ]; simp only [h.1, ↓reduceIte, mul_one, le_refl]
        · have hlt : x + 1 ≤ H + 1 := by linarith only [hxH]
          have hsq : (x + 1) ^ 2 ≤ (H + 1) ^ 2 := sq_le_sq' (by linarith only [hx0, hH]) hlt
          linarith only [hsq, hH_sq]
      rw [hQx]
      by_cases hxa : α ≤ x
      · have hQ_minus : Q (x - α) ≤ 2 * H ^ 2 - (x - α) ^ 2 := by
          dsimp only [Q]; split_ifs with h
          · dsimp only [Φ]; simp only [h.1, ↓reduceIte, mul_one, le_refl]
          · exfalso; exact h ⟨by linarith only [hxa], by linarith only [hxH, hα_lo]⟩
        have hstep1 : (1 - p) * Q (x + 1) + p * 1 * Q (x - α) ≤
            (1 - p) * (2 * H ^ 2 - (x + 1) ^ 2) + p * (2 * H ^ 2 - (x - α) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hQ_plus (show 0 ≤ 1 - p by linarith only [hq_lo])
          have := mul_le_mul_of_nonneg_left hQ_minus (show 0 ≤ p by linarith only [hp_lo])
          linarith
        have hvar : (1 - p) * (2 * H ^ 2 - (x + 1) ^ 2) + p * (2 * H ^ 2 - (x - α) ^ 2) =
            (2 * H ^ 2 - x ^ 2) - 2 * x * ((1 - p) - p * α) - ((1 - p) + p * α ^ 2) := by ring
        have hdrop : (1 / 2 : ℝ) ≤ (1 - p) + p * α ^ 2 := by
          have : (1 - p) + p * α ^ 2 = (1 - p) + (1 - p) * α := by
            calc (1 - p) + p * α ^ 2 = (1 - p) + (p * α) * α := by ring
              _ = (1 - p) + (1 - p) * α := by rw [hpa]
          have h1 : (584 / 1584 : ℝ) * (584 / 1000 : ℝ) ≤ (1 - p) * α :=
            mul_le_mul hq_lo hα_lo (by norm_num) (by linarith only [hq_lo])
          linarith only [this, h1, hq_lo]
        have hdiv_le : (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2 - x ^ 2) ≤ 1 / 2 := by
          have h1 : 2 * H ^ 2 - x ^ 2 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg x]
          have hH2 : (0 : ℝ) < H ^ 2 := by positivity
          calc (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2 - x ^ 2)
              ≤ (1 / 4 : ℝ) / H ^ 2 * (2 * H ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 / 2 := by field_simp [ne_of_gt hH2]; ring
        rw [hpa, sub_self, mul_zero, sub_zero] at hvar
        linarith only [hstep1, hvar, hdrop, hdiv_le]
      · have hQ_minus : Q (x - α) = 0 := by
          dsimp only [Q]; have hnot : ¬ (0 ≤ x - α ∧ x - α < H) := fun h => by linarith only [h.1, hxa]
          simp only [hnot, ↓reduceIte]
        rw [hQ_minus, mul_zero, add_zero]
        have hsq : x ^ 2 ≤ (x + 1) ^ 2 := sq_le_sq' (by linarith only [hx0]) (by linarith)
        have hQx_nn : 0 ≤ 2 * H ^ 2 - x ^ 2 := by
          have : x ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith only [hx0, hH]) (le_of_lt hxH)
          nlinarith only [this, hH]
        have hqle : 1 - p ≤ 1 - (1 / 4 : ℝ) / H ^ 2 := by
          have hH2 : (9 : ℝ) ≤ H ^ 2 := by nlinarith only [hH]
          have : (1 / 4 : ℝ) / H ^ 2 ≤ (1 / 4 : ℝ) / 9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH2
          linarith only [hq_hi, this]
        calc (1 - p) * Q (x + 1) ≤ (1 - p) * (2 * H ^ 2 - x ^ 2) :=
              mul_le_mul_of_nonneg_left (le_trans hQ_plus (by linarith only [hsq])) (by linarith only [hq_lo])
          _ ≤ (1 - (1 / 4 : ℝ) / H ^ 2) * (2 * H ^ 2 - x ^ 2) :=
              mul_le_mul_of_nonneg_right hqle hQx_nn)
    x₀ m
  have hstay' : revStaySum S K (fun _ => 1) H x₀ m ≤ 2 * Real.exp (-(m : ℝ) / (4 * H ^ 2)) := by
    have hΦx : Φ x₀ = 1 := by dsimp only [Φ]; simp only [hx₀, ↓reduceIte]
    rw [hΦx] at hstay
    have heq : -(1 / 4 : ℝ) * (m : ℝ) / H ^ 2 = -(m : ℝ) / (4 * H ^ 2) := by ring
    rw [heq] at hstay
    linarith only [hstay]
  rw [revSurvSum_eq_stay_add_hit S K (fun _ => 1) H x₀ m]
  linarith only [hhit', hstay']

/-- Helper: `Real.log m ≥ 4` and `18 * Real.log m ≤ m` for every `m ≥ 100`. -/
lemma log_bounds_of_ge_100 {m : ℕ} (hm : 100 ≤ m) :
    4 ≤ Real.log (m : ℝ) ∧ 18 * Real.log (m : ℝ) ≤ (m : ℝ) := by
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog4 : 4 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hmR])]
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) 4
    linarith only [h1, hmR, show (272 / 100 : ℝ) ^ 4 ≤ 100 by norm_num]
  have hlog40 : Real.log 40 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (271 / 100 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt he_gt) 4
    linarith only [h1, show (40 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 by norm_num]
  have hlin : 18 * Real.log (m : ℝ) ≤ (m : ℝ) := by
    have hlog_split : Real.log (m : ℝ) = Real.log 40 + Real.log ((m : ℝ) / 40) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / 40 by positivity)
    linarith only [hlog_split, hlog40, hle, hmR]
  exact ⟨hlog4, hlin⟩

/-- Helper: `12 ≤ Real.log m` for every `m ≥ 300000`. -/
lemma log_ge_12_of_ge_300000 {m : ℕ} (hm : 300000 ≤ m) : 12 ≤ Real.log (m : ℝ) := by
  have hmR : (300000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.le_log_iff_exp_le (by linarith only [hmR])]
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h1 : (Real.exp 1) ^ 12 ≤ (272 / 100 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) 12
  have h2 : (272 / 100 : ℝ) ^ 12 ≤ 300000 := by norm_num
  linarith only [h1, h2, hmR]

/-- **`λ = 0` Survival Corollaries from `x₀ = 0` (`3 √(ln m)/√m` for `m ≥ 100`, `2 √(ln m)/√m` for `m ≥ 300000`):** -/
lemma fwd_survival_zero_le_3 {S K m : ℕ} (hC : Corridor28 S K) (hm : 100 ≤ m) :
    fwdSurvSum S K (fun _ => 1) 0 m ≤ 3 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases log_bounds_of_ge_100 hm with ⟨hlog4, hlin⟩
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog4]
  set H : ℝ := Real.sqrt ((m : ℝ) / (2 * Real.log (m : ℝ)))
  have hH_sq : H ^ 2 = (m : ℝ) / (2 * Real.log (m : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hH_ge3 : 3 ≤ H := by
    have h9 : (9 : ℝ) ≤ (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hlin]
    have := Real.sqrt_le_sqrt h9
    simpa [H, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hbd := fwd_survival_zero_H_le hC hH_ge3 (le_refl 0) m
  have hexp_eq : Real.exp (-(m : ℝ) / (4 * H ^ 2)) = 1 / Real.sqrt (m : ℝ) := by
    have harg : -(m : ℝ) / (4 * H ^ 2) = -(Real.log (m : ℝ) / 2) := by
      rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
    rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
      rw [Real.log_sqrt (by linarith only [hmR])]]
    rw [Real.exp_log (Real.sqrt_pos.mpr (by linarith only [hmR])), inv_eq_one_div]
  have hinvH : (0 + 1 : ℝ) / (H + 1) ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
    have h1 : (0 + 1 : ℝ) / (H + 1) ≤ 1 / H := by
      rw [zero_add]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hH_ge3]) (by linarith)
    have h2 : 1 / H = Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR]), one_div_div]
    linarith only [h1, h2]
  have hsqrt_log_ge2 : 2 ≤ Real.sqrt (Real.log (m : ℝ)) := by
    have := Real.sqrt_le_sqrt hlog4
    simpa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hsqrt2 : Real.sqrt (2 * Real.log (m : ℝ)) ≤ (2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  rw [hexp_eq] at hbd
  calc fwdSurvSum S K (fun _ => 1) 0 m
      ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) + 2 * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [hbd, hinvH]
    _ = (Real.sqrt (2 * Real.log (m : ℝ)) + 2) / Real.sqrt (m : ℝ) := by ring
    _ ≤ (3 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqrt_m_pos)
        linarith only [hsqrt2, hsqrt_log_ge2]

lemma rev_survival_zero_le_3 {S K m : ℕ} (hC : Corridor28 S K) (hm : 100 ≤ m) :
    revSurvSum S K (fun _ => 1) 0 m ≤ 3 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases log_bounds_of_ge_100 hm with ⟨hlog4, hlin⟩
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog4]
  set H : ℝ := Real.sqrt ((m : ℝ) / (2 * Real.log (m : ℝ)))
  have hH_sq : H ^ 2 = (m : ℝ) / (2 * Real.log (m : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hH_ge3 : 3 ≤ H := by
    have h9 : (9 : ℝ) ≤ (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hlin]
    have := Real.sqrt_le_sqrt h9
    simpa [H, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hbd := rev_survival_zero_H_le hC hH_ge3 (le_refl 0) m
  have hexp_eq : Real.exp (-(m : ℝ) / (4 * H ^ 2)) = 1 / Real.sqrt (m : ℝ) := by
    have harg : -(m : ℝ) / (4 * H ^ 2) = -(Real.log (m : ℝ) / 2) := by
      rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
    rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
      rw [Real.log_sqrt (by linarith only [hmR])]]
    rw [Real.exp_log (Real.sqrt_pos.mpr (by linarith only [hmR])), inv_eq_one_div]
  have hinvH : (0 + 1 : ℝ) / (H + 1) ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
    have h1 : (0 + 1 : ℝ) / (H + 1) ≤ 1 / H := by
      rw [zero_add]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hH_ge3]) (by linarith)
    have h2 : 1 / H = Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR]), one_div_div]
    linarith only [h1, h2]
  have hsqrt_log_ge2 : 2 ≤ Real.sqrt (Real.log (m : ℝ)) := by
    have := Real.sqrt_le_sqrt hlog4
    simpa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hsqrt2 : Real.sqrt (2 * Real.log (m : ℝ)) ≤ (2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  rw [hexp_eq] at hbd
  calc revSurvSum S K (fun _ => 1) 0 m
      ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) + 2 * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [hbd, hinvH]
    _ = (Real.sqrt (2 * Real.log (m : ℝ)) + 2) / Real.sqrt (m : ℝ) := by ring
    _ ≤ (3 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqrt_m_pos)
        linarith only [hsqrt2, hsqrt_log_ge2]

/-- Tighter `λ = 0` bound `≤ 2 * (x₀ + 1) * √(ln m) / √m` for `m ≥ 300000` (and `x₀ ≥ 0`). -/
lemma fwd_survival_zero_le_2_x0 {S K m : ℕ} (hC : Corridor28 S K) (hm : 300000 ≤ m)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    fwdSurvSum S K (fun _ => 1) x₀ m ≤ 2 * (x₀ + 1) * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hm100 : 100 ≤ m := by omega
  have hmR : (300000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases log_bounds_of_ge_100 hm100 with ⟨_, hlin⟩
  have hlog12 := log_ge_12_of_ge_300000 hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog12]
  set H : ℝ := Real.sqrt ((m : ℝ) / (2 * Real.log (m : ℝ)))
  have hH_sq : H ^ 2 = (m : ℝ) / (2 * Real.log (m : ℝ)) := Real.sq_sqrt (by positivity)
  have hH_ge3 : 3 ≤ H := by
    have h9 : (9 : ℝ) ≤ (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hlin]
    have := Real.sqrt_le_sqrt h9
    simpa [H, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hbd := fwd_survival_zero_H_le hC hH_ge3 hx₀ m
  have hexp_eq : Real.exp (-(m : ℝ) / (4 * H ^ 2)) = 1 / Real.sqrt (m : ℝ) := by
    have harg : -(m : ℝ) / (4 * H ^ 2) = -(Real.log (m : ℝ) / 2) := by
      rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
    rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
      rw [Real.log_sqrt (by linarith only [hmR])]]
    rw [Real.exp_log (Real.sqrt_pos.mpr (by linarith only [hmR])), inv_eq_one_div]
  have hinvH : (x₀ + 1) / (H + 1) ≤ (x₀ + 1) * Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
    have h1 : (x₀ + 1) / (H + 1) ≤ (x₀ + 1) / H :=
      div_le_div_of_nonneg_left (by linarith only [hx₀]) (by linarith only [hH_ge3]) (by linarith)
    have h2 : (x₀ + 1) / H = (x₀ + 1) * Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR])]; field_simp
    linarith only [h1, h2]
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  have hsqrt2 : Real.sqrt 2 ≤ (1415 / 1000 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt12 : (346 / 100 : ℝ) ≤ Real.sqrt (Real.log (m : ℝ)) := by
    have h1 : (346 / 100 : ℝ) ≤ Real.sqrt 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 346 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans h1 (Real.sqrt_le_sqrt hlog12)
  have hcomb : Real.sqrt (2 * Real.log (m : ℝ)) + 2 ≤ 2 * Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (Real.log (m : ℝ)))
    linarith only [h1, hsqrt12]
  rw [hexp_eq] at hbd
  calc fwdSurvSum S K (fun _ => 1) x₀ m
      ≤ (x₀ + 1) * Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) + 2 * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [hbd, hinvH]
    _ ≤ ((x₀ + 1) * Real.sqrt (2 * Real.log (m : ℝ)) + (x₀ + 1) * 2) / Real.sqrt (m : ℝ) := by
        have : 2 * (1 / Real.sqrt (m : ℝ)) = 2 / Real.sqrt (m : ℝ) := by ring
        rw [this, ← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hx₀]) (le_of_lt hsqrt_m_pos)
    _ = (x₀ + 1) * (Real.sqrt (2 * Real.log (m : ℝ)) + 2) / Real.sqrt (m : ℝ) := by ring
    _ ≤ (x₀ + 1) * (2 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by linarith only [hx₀])) (le_of_lt hsqrt_m_pos)
    _ = 2 * (x₀ + 1) * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by ring

lemma rev_survival_zero_le_2 {S K m : ℕ} (hC : Corridor28 S K) (hm : 300000 ≤ m) :
    revSurvSum S K (fun _ => 1) 0 m ≤ 2 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hm100 : 100 ≤ m := by omega
  have hmR : (300000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases log_bounds_of_ge_100 hm100 with ⟨_, hlin⟩
  have hlog12 := log_ge_12_of_ge_300000 hm
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog12]
  set H : ℝ := Real.sqrt ((m : ℝ) / (2 * Real.log (m : ℝ)))
  have hH_sq : H ^ 2 = (m : ℝ) / (2 * Real.log (m : ℝ)) := Real.sq_sqrt (by positivity)
  have hH_ge3 : 3 ≤ H := by
    have h9 : (9 : ℝ) ≤ (m : ℝ) / (2 * Real.log (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hlin]
    have := Real.sqrt_le_sqrt h9
    simpa [H, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using this
  have hbd := rev_survival_zero_H_le hC hH_ge3 (le_refl 0) m
  have hexp_eq : Real.exp (-(m : ℝ) / (4 * H ^ 2)) = 1 / Real.sqrt (m : ℝ) := by
    have harg : -(m : ℝ) / (4 * H ^ 2) = -(Real.log (m : ℝ) / 2) := by
      rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
    rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
      rw [Real.log_sqrt (by linarith only [hmR])]]
    rw [Real.exp_log (Real.sqrt_pos.mpr (by linarith only [hmR])), inv_eq_one_div]
  have hinvH : (0 + 1 : ℝ) / (H + 1) ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
    have h1 : (0 + 1 : ℝ) / (H + 1) ≤ 1 / H := by
      rw [zero_add]; exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hH_ge3]) (by linarith)
    have h2 : 1 / H = Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR]), one_div_div]
    linarith only [h1, h2]
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  have hsqrt2 : Real.sqrt 2 ≤ (1415 / 1000 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt12 : (346 / 100 : ℝ) ≤ Real.sqrt (Real.log (m : ℝ)) := by
    have h1 : (346 / 100 : ℝ) ≤ Real.sqrt 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 346 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans h1 (Real.sqrt_le_sqrt hlog12)
  have hcomb : Real.sqrt (2 * Real.log (m : ℝ)) + 2 ≤ 2 * Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg (Real.log (m : ℝ)))
    linarith only [h1, hsqrt12]
  rw [hexp_eq] at hbd
  calc revSurvSum S K (fun _ => 1) 0 m
      ≤ Real.sqrt (2 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) + 2 * (1 / Real.sqrt (m : ℝ)) := by
        linarith only [hbd, hinvH]
    _ = (Real.sqrt (2 * Real.log (m : ℝ)) + 2) / Real.sqrt (m : ℝ) := by ring
    _ ≤ (2 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right hcomb (le_of_lt hsqrt_m_pos)

end SurvivalZero

/-! ### Section 2C: Single-Polynomial `2^{4/5}` Doob & Reversed Supermartingales (`λ = 7/50`) -/

section SurvivalExp

/-- Exact exponential weight `r(x) = exp((7/50) * 2^{-x})`. -/
noncomputable def expWeight28 (x : ℝ) : ℝ :=
  Real.exp ((7 / 50 : ℝ) * (2 : ℝ) ^ (-x))

lemma expWeight28_pos (x : ℝ) : 0 < expWeight28 x := Real.exp_pos _
lemma expWeight28_nonneg (x : ℝ) : 0 ≤ expWeight28 x := le_of_lt (Real.exp_pos _)

lemma expWeight28_ge_one (x : ℝ) : 1 ≤ expWeight28 x := by
  unfold expWeight28
  exact Real.one_le_exp (mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)))

/-! #### Elementary Tiny-Exponent Integer-Power & Taylor Bounds -/

private lemma two_rpow_ge_of_pow {a b : ℕ} {p q : ℕ} (hq : q ≠ 0)
    (hN : a ^ q ≤ b ^ q * 2 ^ p) :
    ((a : ℝ) / (b : ℝ)) ≤ (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
  by_cases hb : b = 0
  · subst hb; simp; positivity
  · have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb)
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq)
    have hR : (a : ℝ) ^ q ≤ (b : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hN
    have hpow : ((a : ℝ) / (b : ℝ)) ^ q ≤ ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
      have hrhs : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (2 : ℝ) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
      rw [hrhs, div_pow, div_le_iff₀ (pow_pos hbR q)]
      linarith only [hR]
    exact le_of_pow_le_pow_left₀ hq (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hpow

private lemma two_rpow_le_of_pow {a b : ℕ} {p q : ℕ} (hq : q ≠ 0) (hb : b ≠ 0)
    (hN : b ^ q * 2 ^ p ≤ a ^ q) :
    (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ ((a : ℝ) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hR : (b : ℝ) ^ q * (2 : ℝ) ^ p ≤ (a : ℝ) ^ q := by exact_mod_cast hN
  have hpow : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ ((a : ℝ) / (b : ℝ)) ^ q := by
    have hlhs : ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
    rw [hlhs, div_pow, le_div_iff₀ (pow_pos hbR q)]
    linarith only [hR]
  exact le_of_pow_le_pow_left₀ hq (by positivity) hpow

private lemma two_rpow_neg_ge_of_pow {a b : ℕ} {p q : ℕ} (hq : q ≠ 0) (hb : b ≠ 0)
    (hN : a ^ q * 2 ^ p ≤ b ^ q) :
    ((a : ℝ) / (b : ℝ)) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hR : (a : ℝ) ^ q * (2 : ℝ) ^ p ≤ (b : ℝ) ^ q := by exact_mod_cast hN
  have hpow : ((a : ℝ) / (b : ℝ)) ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    have hrhs : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = 1 / (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          neg_mul, div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, inv_eq_one_div]
    rw [hrhs, div_pow, div_le_div_iff₀ (pow_pos hbR q) (by positivity)]
    linarith only [hR]
  exact le_of_pow_le_pow_left₀ hq (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hpow

private lemma two_rpow_neg_le_of_pow {a b : ℕ} {p q : ℕ} (hq : q ≠ 0) (hb : b ≠ 0)
    (hN : b ^ q ≤ a ^ q * 2 ^ p) :
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ ((a : ℝ) / (b : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq)
  have hR : (b : ℝ) ^ q ≤ (a : ℝ) ^ q * (2 : ℝ) ^ p := by exact_mod_cast hN
  have hpow : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q ≤ ((a : ℝ) / (b : ℝ)) ^ q := by
    have hlhs : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = 1 / (2 : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          neg_mul, div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, inv_eq_one_div]
    rw [hlhs, div_pow, div_le_div_iff₀ (by positivity) (pow_pos hbR q)]
    linarith only [hR]
  exact le_of_pow_le_pow_left₀ hq (by positivity) hpow

private lemma r1_ge : (17411 / 10000 : ℝ) ≤ (2 : ℝ) ^ ((4 : ℝ) / 5) :=
  two_rpow_ge_of_pow (a := 17411) (b := 10000) (p := 4) (q := 5) (by decide) (by norm_num)

private lemma inv_r1_ge : (5743 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-((4 : ℝ) / 5)) :=
  two_rpow_neg_ge_of_pow (a := 5743) (b := 10000) (p := 4) (q := 5) (by decide) (by decide) (by norm_num)

private lemma inv_r1_le : (2 : ℝ) ^ (-((4 : ℝ) / 5)) ≤ (5744 / 10000 : ℝ) :=
  two_rpow_neg_le_of_pow (a := 5744) (b := 10000) (p := 4) (q := 5) (by decide) (by decide) (by norm_num)

private lemma w1_le : (2 : ℝ) ^ (-((1 : ℝ) / 5)) ≤ (8706 / 10000 : ℝ) :=
  two_rpow_neg_le_of_pow (a := 8706) (b := 10000) (p := 1) (q := 5) (by decide) (by decide) (by norm_num)

private lemma r1_neg_alpha_ge {α : ℝ} (hα : α ≤ 585 / 1000) :
    (7225 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * α) := by
  have h1 : (7225 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-((15 : ℝ) / 32)) :=
    two_rpow_neg_ge_of_pow (a := 7225) (b := 10000) (p := 15) (q := 32) (by decide) (by decide) (by decide +kernel)
  refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα]))

private lemma r1_pos_alpha_ge {α : ℝ} (hα : 584 / 1000 ≤ α) :
    (13819 / 10000 : ℝ) ≤ (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
  have h1 : (13819 / 10000 : ℝ) ≤ (2 : ℝ) ^ ((7 : ℝ) / 15) :=
    two_rpow_ge_of_pow (a := 13819) (b := 10000) (p := 7) (q := 15) (by decide) (by decide +kernel)
  refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα]))

private lemma w_rev_le {x : ℝ} (hx : 1168 / 1000 ≤ x) :
    (2 : ℝ) ^ (-x / 5) ≤ (851 / 1000 : ℝ) := by
  have h1 : (2 : ℝ) ^ (-((7 : ℝ) / 30)) ≤ (851 / 1000 : ℝ) :=
    two_rpow_neg_le_of_pow (a := 851) (b := 1000) (p := 7) (q := 30) (by decide) (by decide) (by decide +kernel)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])) h1

private lemma r1_neg_415_le {x : ℝ} (hx : 415 / 1000 ≤ x) :
    (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (799 / 1000 : ℝ) := by
  have h1 : (2 : ℝ) ^ (-((13 : ℝ) / 40)) ≤ (799 / 1000 : ℝ) :=
    two_rpow_neg_le_of_pow (a := 799) (b := 1000) (p := 13) (q := 40) (by decide) (by decide) (by decide +kernel)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])) h1

private lemma two_pos_alpha_le {α : ℝ} (hα : α ≤ 585 / 1000) :
    (2 : ℝ) ^ α ≤ (1502 / 1000 : ℝ) := by
  have h1 : (2 : ℝ) ^ ((17 : ℝ) / 29) ≤ (1502 / 1000 : ℝ) :=
    two_rpow_le_of_pow (a := 1502) (b := 1000) (p := 17) (q := 29) (by decide) (by decide) (by decide +kernel)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα])) h1

private lemma two_neg_two_fifths_le : (2 : ℝ) ^ (-((2 : ℝ) / 5)) ≤ (758 / 1000 : ℝ) :=
  two_rpow_neg_le_of_pow (a := 758) (b := 1000) (p := 2) (q := 5) (by decide) (by decide) (by norm_num)

private lemma exp_le_11503 {t : ℝ} (ht : t ≤ 7 / 50) : Real.exp t ≤ 11503 / 10000 := by
  refine le_trans (Real.exp_le_exp.mpr ht) ?_
  have hbd := Real.exp_bound (x := (7 / 50 : ℝ)) (n := 4) (by norm_num) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  norm_num [Nat.factorial] at hle
  linarith

private lemma exp_le_1113 {t : ℝ} (ht : t ≤ (7 / 50 : ℝ) * (758 / 1000 : ℝ)) :
    Real.exp t ≤ 1113 / 1000 := by
  refine le_trans (Real.exp_le_exp.mpr ht) ?_
  have hbd := Real.exp_bound (x := (7 / 50 : ℝ) * (758 / 1000 : ℝ)) (n := 4) (by norm_num) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  norm_num [Nat.factorial] at hle
  linarith

private lemma exp_le_quad_small28 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    Real.exp t ≤ 1 + t + (53 / 100 : ℝ) * t ^ 2 := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  rw [abs_of_nonneg ht0] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  norm_num [Nat.factorial] at hle
  have hcube : t ^ 3 = t * t ^ 2 := by ring
  rw [hcube] at hle
  nlinarith [sq_nonneg t]

/-- **Linear-Exponential Comparison Lemma:**
For `x ≥ x₀`, with `w = 2^{-x/5}` and `w₀ = 2^{-x₀/5}`: `(x - x₀) * w ≤ (5000 / 693) * (w₀ - w)`. -/
private lemma sub_mul_two_rpow_le {x x₀ : ℝ} (hx : x₀ ≤ x) :
    (x - x₀) * (2 : ℝ) ^ (-x / 5) ≤ (5000 / 693 : ℝ) * ((2 : ℝ) ^ (-x₀ / 5) - (2 : ℝ) ^ (-x / 5)) := by
  have hw_pos : 0 < (2 : ℝ) ^ (-x / 5) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : (693 / 1000 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hrat : (2 : ℝ) ^ (-x₀ / 5) = (2 : ℝ) ^ ((x - x₀) / 5) * (2 : ℝ) ^ (-x / 5) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hexp_ge : 1 + ((x - x₀) / 5) * (693 / 1000 : ℝ) ≤ (2 : ℝ) ^ ((x - x₀) / 5) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.add_one_le_exp (Real.log 2 * ((x - x₀) / 5))
    have h2 : ((x - x₀) / 5) * (693 / 1000 : ℝ) ≤ Real.log 2 * ((x - x₀) / 5) := by
      have := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ (x - x₀) / 5 by linarith only [hx])
      linarith only [this]
    linarith only [h1, h2]
  have hmul := mul_le_mul_of_nonneg_right hexp_ge (le_of_lt hw_pos)
  rw [← hrat] at hmul
  linarith only [hmul]

/-- **Single-Line Degree-5 Young/AM-GM Identity:**
For ALL `w ≥ 0`, `w₀ ≥ 0`, `A, B : ℝ` with `0 ≤ B` and `A ≤ 5 * B * w₀ ^ 4`:
`A * w - B * w ^ 5 ≤ 4 * B * w₀ ^ 5`. -/
private lemma linear_sub_pow5_le {w w₀ A B : ℝ} (hw : 0 ≤ w) (hw₀ : 0 ≤ w₀) (hB : 0 ≤ B)
    (hcond : A ≤ 5 * B * w₀ ^ 4) :
    A * w - B * w ^ 5 ≤ 4 * B * w₀ ^ 5 := by
  have h1 : A * w ≤ (5 * B * w₀ ^ 4) * w := mul_le_mul_of_nonneg_right hcond hw
  have hid : (5 * B * w₀ ^ 4) * w - B * w ^ 5 =
      4 * B * w₀ ^ 5 - B * (w - w₀) ^ 2 * (w ^ 3 + 2 * w₀ * w ^ 2 + 3 * w₀ ^ 2 * w + 4 * w₀ ^ 3) := by
    ring
  have hnn : 0 ≤ B * (w - w₀) ^ 2 * (w ^ 3 + 2 * w₀ * w ^ 2 + 3 * w₀ ^ 2 * w + 4 * w₀ ^ 3) := by
    positivity
  linarith only [h1, hid, hnn]

/-! #### Monotonicity & Bounds for Wave 27A's `lyapunovPhi` (`Φ_fwd`) -/

private lemma lyapunovPhi_bounds_and_mono {x : ℝ} (hx : 0 ≤ x) :
    (47 / 100 : ℝ) ≤ lyapunovPhi x ∧ lyapunovPhi x ≤ 1 := by
  unfold lyapunovPhi
  simp only [hx, ↓reduceIte]
  set u : ℝ := (2 : ℝ) ^ (-x)
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu1 : u ≤ 1 := by
    have : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa [u] using this
  have h4 : (4 : ℝ) ^ (-x) = u ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  rw [h4]
  constructor
  · nlinarith [sq_nonneg (1 - u)]
  · nlinarith

private lemma lyapunovPhi_mono {x y : ℝ} (hxy : x ≤ y) : lyapunovPhi x ≤ lyapunovPhi y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := le_trans hx hxy
    unfold lyapunovPhi
    simp only [hx, hy, ↓reduceIte]
    set ux : ℝ := (2 : ℝ) ^ (-x)
    set uy : ℝ := (2 : ℝ) ^ (-y)
    have hux1 : ux ≤ 1 := by
      have : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      simpa [ux] using this
    have huy0 : 0 < uy := Real.rpow_pos_of_pos (by norm_num) _
    have huy_le : uy ≤ ux := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxy])
    have h4x : (4 : ℝ) ^ (-x) = ux ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    have h4y : (4 : ℝ) ^ (-y) = uy ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    rw [h4x, h4y]
    nlinarith
  · have h0 : lyapunovPhi x = 0 := by unfold lyapunovPhi; simp only [hx, ↓reduceIte]
    rw [h0]
    by_cases hy : 0 ≤ y
    · exact le_trans (by norm_num) (lyapunovPhi_bounds_and_mono hy).1
    · unfold lyapunovPhi; simp only [hy, ↓reduceIte, le_refl]

/-! #### Forward Doob `h`-Transform Potential `psiFwd` (`λ = 7/50`) -/

noncomputable def gFwd (x : ℝ) : ℝ :=
  1 + (1 / 50 : ℝ) * x - (65 / 100 : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)

noncomputable def psiFwd (x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x < 415 / 1000 then
    (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) * ((1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) * gFwd (x + 117 / 100))
  else if x < 416 / 1000 then
    (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) * gFwd (x + 585 / 1000)
  else if x < 1 then
    (1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) * gFwd (x + 585 / 1000)
  else gFwd x

private lemma gFwd_mono {x y : ℝ} (hxy : x ≤ y) : gFwd x ≤ gFwd y := by
  unfold gFwd
  have h1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxy])
  linarith only [hxy, h1]

private lemma gFwd_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gFwd x := by
  unfold gFwd
  have h1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ 1 := by
    have : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
    simpa using this
  linarith only [hx, h1]

private lemma psiFwd_nonneg (x : ℝ) : 0 ≤ psiFwd x := by
  unfold psiFwd
  split_ifs with h1 h2 h3 h4
  · exact le_refl 0
  · exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (gFwd_nonneg (by linarith)))
  · exact mul_nonneg (by norm_num) (gFwd_nonneg (by linarith))
  · exact mul_nonneg (by norm_num) (gFwd_nonneg (by linarith))
  · exact gFwd_nonneg (by linarith)

private lemma psiFwd_le_gFwd {x : ℝ} (hx : 0 ≤ x) : psiFwd x ≤ gFwd x := by
  have hr1 : (7225 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * (585 / 1000 : ℝ)) :=
    r1_neg_alpha_ge (le_refl _)
  have hmul_exp : ∀ y : ℝ, (2 : ℝ) ^ (-(4 / 5 : ℝ) * (y + 585 / 1000)) =
      (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * (585 / 1000 : ℝ)) := by
    intro y; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hmul_exp2 : ∀ y : ℝ, (2 : ℝ) ^ (-(4 / 5 : ℝ) * (y + 117 / 100)) =
      (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) * ((2 : ℝ) ^ (-(4 / 5 : ℝ) * (585 / 1000 : ℝ))) ^ 2 := by
    intro y; rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  unfold psiFwd
  have hnot0 : ¬ x < 0 := by linarith only [hx]
  simp only [hnot0, ↓reduceIte]
  split_ifs with h1 h2 h3
  · -- `0 ≤ x < 0.415`
    unfold gFwd; rw [hmul_exp2]
    set v : ℝ := (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)
    have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have hv1 : v ≤ 1 := by
      have : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
      simpa [v] using this
    have hr2 : (7225 / 10000 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (-(4 / 5 : ℝ) * (585 / 1000 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hr1 2
    have hmul_v := mul_le_mul_of_nonneg_left hr2 (le_of_lt hv0)
    nlinarith
  · -- `0.415 ≤ x < 0.416`
    unfold gFwd; rw [hmul_exp]
    set v : ℝ := (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)
    have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have hv_hi : v ≤ 799 / 1000 := r1_neg_415_le (by linarith only [h1])
    have hmul_v := mul_le_mul_of_nonneg_left hr1 (le_of_lt hv0)
    nlinarith
  · -- `0.416 ≤ x < 1`
    unfold gFwd; rw [hmul_exp]
    set v : ℝ := (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)
    have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have hv_hi : v ≤ 799 / 1000 := r1_neg_415_le (by linarith only [h2])
    have hmul_v := mul_le_mul_of_nonneg_left hr1 (le_of_lt hv0)
    nlinarith
  · exact le_refl _

private lemma psiFwd_zero_le : psiFwd 0 ≤ 36 / 100 := by
  unfold psiFwd gFwd
  simp only [lt_irrefl, ↓reduceIte, show (0 : ℝ) < 415 / 1000 by norm_num, zero_add]
  have hpow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * (117 / 100 : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * (117 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    linarith only [h1, h2]
  nlinarith only [hpow]

private lemma psiFwd_ge_linear {x : ℝ} (hx : 1 ≤ x) : (1 / 50 : ℝ) * x ≤ psiFwd x := by
  unfold psiFwd gFwd
  have h1 : ¬ x < 0 := by linarith only [hx]
  have h2 : ¬ x < 415 / 1000 := by linarith only [hx]
  have h3 : ¬ x < 416 / 1000 := by linarith only [hx]
  have h4 : ¬ x < 1 := by linarith only [hx]
  simp only [h1, h2, h3, h4, ↓reduceIte]
  have hpow : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ 1 := by
    have : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
    simpa using this
  linarith only [hpow]

/-- **One-Step Forward Doob Supermartingale Inequality (`psiFwd_step_ineq`):** -/
private lemma psiFwd_step_ineq {S K : ℕ} (hC : Corridor28 S K) {x : ℝ} (hx : 0 ≤ x) :
    ((K : ℝ) / (S : ℝ)) * expWeight28 x * psiFwd (x + ((S : ℝ) - (K : ℝ)) / (K : ℝ)) +
    (1 - (K : ℝ) / (S : ℝ)) * psiFwd (x - 1) ≤ psiFwd x := by
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  by_cases hx1 : x < 1
  · -- Sub-unit region `0 ≤ x < 1`: `psiFwd (x - 1) = 0`.
    have hxm : psiFwd (x - 1) = 0 := by
      unfold psiFwd; have : x - 1 < 0 := by linarith only [hx1]
      simp only [this, ↓reduceIte]
    rw [hxm, mul_zero, add_zero]
    have hexp_top : expWeight28 x ≤ 11503 / 10000 := by
      unfold expWeight28
      have hu : (2 : ℝ) ^ (-x) ≤ 1 := by
        have : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
        simpa using this
      exact exp_le_11503 (by linarith only [hu])
    by_cases h415 : x < 415 / 1000
    · -- `0 ≤ x < 0.415`: `x + α ∈ [0.584, 1)` so `psiFwd (x + α) = P_HI * E_MID * gFwd (x + α + 0.585)`.
      have hxa_ge : 416 / 1000 ≤ x + α := by linarith only [hx, hα_lo]
      have hxa_lt : x + α < 1 := by linarith only [h415, hα_hi]
      have hpsi_xa : psiFwd (x + α) = (1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) * gFwd (x + α + 585 / 1000) := by
        unfold psiFwd
        have h1 : ¬ x + α < 0 := by linarith only [hxa_ge]
        have h2 : ¬ x + α < 415 / 1000 := by linarith only [hxa_ge]
        have h3 : ¬ x + α < 416 / 1000 := by linarith only [hxa_ge]
        simp only [h1, h2, h3, hxa_lt, ↓reduceIte]
      have hpsi_x : psiFwd x =
          (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) * ((1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) * gFwd (x + 117 / 100)) := by
        unfold psiFwd; have h0 : ¬ x < 0 := by linarith only [hx]
        simp only [h0, h415, ↓reduceIte]
      rw [hpsi_xa, hpsi_x]
      have hg_le : gFwd (x + α + 585 / 1000) ≤ gFwd (x + 117 / 100) := gFwd_mono (by linarith only [hα_hi])
      have hg_nn : 0 ≤ gFwd (x + α + 585 / 1000) := gFwd_nonneg (by linarith only [hx, hα_lo])
      have hpe : p * expWeight28 x ≤ (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) :=
        mul_le_mul hp_hi hexp_top (expWeight28_nonneg x) (by norm_num)
      exact mul_le_mul hpe (mul_le_mul_of_nonneg_left hg_le (by norm_num)) (mul_nonneg (by norm_num) hg_nn) (by norm_num)
    · by_cases h416 : x < 416 / 1000
      · -- `0.415 ≤ x < 0.416`: `psiFwd (x + α) ≤ gFwd (x + α) ≤ gFwd (x + 0.585)`.
        have hpsi_xa : psiFwd (x + α) ≤ gFwd (x + 585 / 1000) :=
          le_trans (psiFwd_le_gFwd (by linarith only [hx, hα_lo])) (gFwd_mono (by linarith only [hα_hi]))
        have hpsi_x : psiFwd x = (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) * gFwd (x + 585 / 1000) := by
          unfold psiFwd; have h0 : ¬ x < 0 := by linarith only [hx]
          simp only [h0, h415, h416, ↓reduceIte]
        rw [hpsi_x]
        have hpe : p * expWeight28 x ≤ (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) :=
          mul_le_mul hp_hi hexp_top (expWeight28_nonneg x) (by norm_num)
        exact mul_le_mul hpe hpsi_xa (psiFwd_nonneg _) (by norm_num)
      · -- `0.416 ≤ x < 1`: `x + α ≥ 1`, `expWeight28 x ≤ 1113/1000`.
        have hexp_mid : expWeight28 x ≤ 1113 / 1000 := by
          unfold expWeight28
          have hu : (2 : ℝ) ^ (-x) ≤ 758 / 1000 := by
            have h1 : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-((2 : ℝ) / 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h416])
            exact le_trans h1 two_neg_two_fifths_le
          exact exp_le_1113 (by linarith only [hu])
        have hpsi_xa : psiFwd (x + α) ≤ gFwd (x + 585 / 1000) :=
          le_trans (psiFwd_le_gFwd (by linarith only [hx, hα_lo])) (gFwd_mono (by linarith only [hα_hi]))
        have hpsi_x : psiFwd x = (1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) * gFwd (x + 585 / 1000) := by
          unfold psiFwd; have h0 : ¬ x < 0 := by linarith only [hx]
          simp only [h0, h415, h416, hx1, ↓reduceIte]
        rw [hpsi_x]
        have hpe : p * expWeight28 x ≤ (1000 / 1584 : ℝ) * (1113 / 1000 : ℝ) :=
          mul_le_mul hp_hi hexp_mid (expWeight28_nonneg x) (by norm_num)
        exact mul_le_mul hpe hpsi_xa (psiFwd_nonneg _) (by norm_num)
  · -- Tail region `1 ≤ x`: single-polynomial degree-5 certificate!
    push Not at hx1
    have hpsi_x : psiFwd x = gFwd x := by
      unfold psiFwd
      have h1 : ¬ x < 0 := by linarith only [hx1]
      have h2 : ¬ x < 415 / 1000 := by linarith only [hx1]
      have h3 : ¬ x < 416 / 1000 := by linarith only [hx1]
      have h4 : ¬ x < 1 := by linarith only [hx1]
      simp only [h1, h2, h3, h4, ↓reduceIte]
    have hpsi_xa : psiFwd (x + α) = gFwd (x + α) := by
      unfold psiFwd
      have h1 : ¬ x + α < 0 := by linarith only [hx1, hα_lo]
      have h2 : ¬ x + α < 415 / 1000 := by linarith only [hx1, hα_lo]
      have h3 : ¬ x + α < 416 / 1000 := by linarith only [hx1, hα_lo]
      have h4 : ¬ x + α < 1 := by linarith only [hx1, hα_lo]
      simp only [h1, h2, h3, h4, ↓reduceIte]
    have hpsi_xm : psiFwd (x - 1) ≤ gFwd (x - 1) := psiFwd_le_gFwd (by linarith only [hx1])
    rw [hpsi_x, hpsi_xa]
    have hstep0 : p * expWeight28 x * gFwd (x + α) + (1 - p) * psiFwd (x - 1) ≤
        p * expWeight28 x * gFwd (x + α) + (1 - p) * gFwd (x - 1) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpsi_xm (by linarith only [hq_lo]))
    refine le_trans hstep0 ?_
    set w : ℝ := (2 : ℝ) ^ (-x / 5)
    have hw_pos : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
    have hw4_eq : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) = w ^ 4 := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hw5_eq : (2 : ℝ) ^ (-x) = w ^ 5 := by
      dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hu_le_half : (2 : ℝ) ^ (-x) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx1])
      rw [Real.rpow_neg_one] at h1; linarith only [h1]
    have hexp_lin : expWeight28 x ≤ 1 + (146 / 1000 : ℝ) * (2 : ℝ) ^ (-x) := by
      unfold expWeight28
      set t : ℝ := (7 / 50 : ℝ) * (2 : ℝ) ^ (-x)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have ht1 : t ≤ 7 / 100 := by dsimp only [t]; linarith only [hu_le_half]
      have hq := exp_le_quad_small28 ht0 (by linarith only [ht1])
      have hsq : t ^ 2 ≤ (7 / 100 : ℝ) * t := by nlinarith only [ht0, ht1]
      have hu_nn : 0 ≤ (2 : ℝ) ^ (-x) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      dsimp only [t] at hq hsq ⊢
      linarith only [hq, hsq, hu_nn]
    have hsplit : p * expWeight28 x * gFwd (x + α) + (1 - p) * gFwd (x - 1) - gFwd x ≤
        (p * gFwd (x + α) + (1 - p) * gFwd (x - 1) - gFwd x) +
        p * ((146 / 1000 : ℝ) * (2 : ℝ) ^ (-x)) * gFwd (x + α) := by
      have hg_nn : 0 ≤ gFwd (x + α) := gFwd_nonneg (by linarith only [hx1, hα_lo])
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_lin hg_nn)
        (show 0 ≤ p by linarith only [hp_lo])
      linarith only [hmul]
    -- Part 1: Laplacian drop `p * gFwd (x + α) + (1 - p) * gFwd (x - 1) - gFwd x ≤ -lap_f * w^4`
    have hlap : p * gFwd (x + α) + (1 - p) * gFwd (x - 1) - gFwd x ≤
        -((65 / 100 : ℝ) * ((1000 / 1584 : ℝ) * (7225 / 10000 : ℝ) + (1 - 1000 / 1584 : ℝ) * (17411 / 10000 : ℝ) - 1)) *
          w ^ 4 := by
      unfold gFwd
      have he_plus : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + α)) = w ^ 4 * (2 : ℝ) ^ (-(4 / 5 : ℝ) * α) := by
        rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have he_minus : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x - 1)) = w ^ 4 * (2 : ℝ) ^ ((4 : ℝ) / 5) := by
        rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [he_plus, he_minus, hw4_eq]
      have hlin_zero : p * (1 + (1 / 50 : ℝ) * (x + α)) + (1 - p) * (1 + (1 / 50 : ℝ) * (x - 1)) -
          (1 + (1 / 50 : ℝ) * x) = 0 := by linear_combination (1 / 50 : ℝ) * hpa
      have hcoeff_ge :
          (1000 / 1584 : ℝ) * (7225 / 10000 : ℝ) + (1 - 1000 / 1584 : ℝ) * (17411 / 10000 : ℝ) ≤
          p * (2 : ℝ) ^ (-(4 / 5 : ℝ) * α) + (1 - p) * (2 : ℝ) ^ ((4 : ℝ) / 5) := by
        have h1 : p * (7225 / 10000 : ℝ) ≤ p * (2 : ℝ) ^ (-(4 / 5 : ℝ) * α) :=
          mul_le_mul_of_nonneg_left (r1_neg_alpha_ge hα_hi) (by linarith only [hp_lo])
        have h2 : (1 - p) * (17411 / 10000 : ℝ) ≤ (1 - p) * (2 : ℝ) ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left r1_ge (by linarith only [hq_lo])
        linarith only [h1, h2, hp_hi]
      have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (show 0 ≤ w ^ 4 by positivity)
      linarith only [hlin_zero, hmul]
    -- Part 2: Excess term `p * (146/1000) * w^5 * gFwd (x + α) ≤ rhs_f * w^4`
    have hexcess : p * ((146 / 1000 : ℝ) * (2 : ℝ) ^ (-x)) * gFwd (x + α) ≤
        ((1000 / 1584 : ℝ) * (146 / 1000 : ℝ) *
          ((1 / 50 : ℝ) * (5000 / 693 : ℝ) * (8706 / 10000 : ℝ) +
           4 * ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * (785 / 1000 : ℝ) ^ 5)) * w ^ 4 := by
      rw [hw5_eq]
      have hxw : (x - 1) * w ≤ (5000 / 693 : ℝ) * ((8706 / 10000 : ℝ) - w) := by
        have h1 := sub_mul_two_rpow_le hx1
        have h2 : (2 : ℝ) ^ (-(1 : ℝ) / 5) ≤ 8706 / 10000 := by
          convert w1_le using 2; ring
        dsimp only [w] at h1 ⊢
        linarith only [h1, h2]
      have hg_ub : w * gFwd (x + α) ≤
          (1 / 50 : ℝ) * (5000 / 693 : ℝ) * (8706 / 10000 : ℝ) +
          (1 + (1 / 50 : ℝ) * (1 + 585 / 1000 : ℝ) - (1 / 50 : ℝ) * (5000 / 693 : ℝ)) * w -
          ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * w ^ 5 := by
        unfold gFwd
        have he_plus : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + α)) = w ^ 4 * (2 : ℝ) ^ (-(4 / 5 : ℝ) * α) := by
          rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [he_plus]
        have h1 : (7225 / 10000 : ℝ) * w ^ 5 ≤ w * (w ^ 4 * (2 : ℝ) ^ (-(4 / 5 : ℝ) * α)) := by
          have := mul_le_mul_of_nonneg_left (r1_neg_alpha_ge hα_hi) (show 0 ≤ w ^ 5 by positivity)
          linarith only [this]
        have h2 : w * (1 + (1 / 50 : ℝ) * (x + α)) ≤ w * (1 + (1 / 50 : ℝ) * (1 + 585 / 1000 : ℝ)) +
            (1 / 50 : ℝ) * ((x - 1) * w) := by
          have := mul_le_mul_of_nonneg_left hα_hi (le_of_lt hw_pos)
          linarith only [this]
        linarith only [h1, h2, hxw]
      have hpoly := linear_sub_pow5_le (le_of_lt hw_pos) (by norm_num : (0 : ℝ) ≤ 785 / 1000)
        (by norm_num : (0 : ℝ) ≤ (65 / 100 : ℝ) * (7225 / 10000 : ℝ))
        (by norm_num : 1 + (1 / 50 : ℝ) * (1 + 585 / 1000 : ℝ) - (1 / 50 : ℝ) * (5000 / 693 : ℝ) ≤
          5 * ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * (785 / 1000 : ℝ) ^ 4)
      have hwg : w * gFwd (x + α) ≤
          (1 / 50 : ℝ) * (5000 / 693 : ℝ) * (8706 / 10000 : ℝ) +
          4 * ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * (785 / 1000 : ℝ) ^ 5 := by
        linarith only [hg_ub, hpoly]
      have hwg_nn : 0 ≤ w * gFwd (x + α) := mul_nonneg (le_of_lt hw_pos) (gFwd_nonneg (by linarith only [hx1, hα_lo]))
      have hstep1 : p * (w * gFwd (x + α)) ≤ (1000 / 1584 : ℝ) *
          ((1 / 50 : ℝ) * (5000 / 693 : ℝ) * (8706 / 10000 : ℝ) +
           4 * ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * (785 / 1000 : ℝ) ^ 5) :=
        mul_le_mul hp_hi hwg hwg_nn (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hstep1 (show 0 ≤ (146 / 1000 : ℝ) * w ^ 4 by positivity)
      linarith only [hmul]
    have hcert :
        (1000 / 1584 : ℝ) * (146 / 1000 : ℝ) *
          ((1 / 50 : ℝ) * (5000 / 693 : ℝ) * (8706 / 10000 : ℝ) +
           4 * ((65 / 100 : ℝ) * (7225 / 10000 : ℝ)) * (785 / 1000 : ℝ) ^ 5) ≤
        (65 / 100 : ℝ) * ((1000 / 1584 : ℝ) * (7225 / 10000 : ℝ) +
          (1 - 1000 / 1584 : ℝ) * (17411 / 10000 : ℝ) - 1) := by norm_num
    have hfinal := mul_le_mul_of_nonneg_right hcert (show 0 ≤ w ^ 4 by positivity)
    linarith only [hsplit, hlap, hexcess, hfinal]

/-- **`λ = 7/50` Forward Survival Bound (`≤ 126 * √(ln m) / √m` for `m ≥ 16`):** -/
theorem fwd_survival_exp_le {S K m : ℕ} (hC : Corridor28 S K) (hm : 16 ≤ m) :
    fwdSurvSum S K expWeight28 0 m ≤ 126 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hKS := corridor28_K_lt_S hC
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  have hmR : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : 2 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hmR])]
    have he_lt : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) 2
    linarith only [h1, hmR, show (272 / 100 : ℝ) ^ 2 ≤ 16 by norm_num]
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog2]
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  -- Plain `lyapunovPhi` 1-step inequality via Wave 27A's `lyapunov_step_ineq`:
  have hΦ_step : ∀ x, 0 ≤ x → p * expWeight28 x * lyapunovPhi (x + α) + (1 - p) * lyapunovPhi (x - 1) ≤ lyapunovPhi x := by
    intro x hx
    have h1 := lyapunov_step_ineq hC.1 hC.2.1 hC.2.2 hx
    have hq_eq : 1 - (K : ℝ) / (S : ℝ) = ((S : ℝ) - (K : ℝ)) / (S : ℝ) := by
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
      field_simp [ne_of_gt hSR]
    dsimp only [p, α, expWeight28]; rwa [hq_eq]
  have hΦ_nn : ∀ x, 0 ≤ lyapunovPhi x := fun x => by
    by_cases hx : 0 ≤ x
    · exact le_trans (by norm_num) (lyapunovPhi_bounds_and_mono hx).1
    · unfold lyapunovPhi; simp only [hx, ↓reduceIte, le_refl]
  have hΦ0 : lyapunovPhi 0 = 47 / 100 := by
    unfold lyapunovPhi; simp only [le_refl, ↓reduceIte, neg_zero, Real.rpow_zero]; norm_num
  set H : ℝ := Real.sqrt ((m : ℝ) / (10 * Real.log (m : ℝ)))
  by_cases hH3 : 3 ≤ H
  · -- Main regime `H ≥ 3`: combine `fwdHitSum_le` (with `psiFwd`) and `fwdStaySum_quad_le` (`c_Q = 1/20`).
    have hH_sq : H ^ 2 = (m : ℝ) / (10 * Real.log (m : ℝ)) := Real.sq_sqrt (by positivity)
    have hhit := fwdHitSum_le hC.1 hKS lyapunovPhi psiFwd expWeight28
      (H := H) (c_Φ := 47 / 100) (M_hit := (1 / 50 : ℝ) * H)
      (by norm_num) (by linarith only [hH3]) hΦ_nn psiFwd_nonneg expWeight28_nonneg
      (fun x hx => (lyapunovPhi_bounds_and_mono hx).1)
      (fun x hx => (lyapunovPhi_bounds_and_mono hx).2)
      (fun x hx => le_trans (mul_le_mul_of_nonneg_left hx (by norm_num)) (psiFwd_ge_linear (by linarith only [hx, hH3])))
      hΦ_step (fun x hx => psiFwd_step_ineq hC hx) m 0 (le_refl 0)
    have hhit' : fwdHitSum S K expWeight28 H 0 m ≤ 39 / H := by
      refine le_trans hhit ?_
      have h1 : min (psiFwd 0) ((1 / 50 : ℝ) * H * lyapunovPhi 0) ≤ 36 / 100 :=
        le_trans (min_le_left _ _) psiFwd_zero_le
      have hden_pos : 0 < (1 / 50 : ℝ) * H * (47 / 100 : ℝ) := by positivity
      calc min (psiFwd 0) ((1 / 50 : ℝ) * H * lyapunovPhi 0) / ((1 / 50 : ℝ) * H * (47 / 100 : ℝ))
          ≤ (36 / 100 : ℝ) / ((1 / 50 : ℝ) * H * (47 / 100 : ℝ)) := div_le_div_of_nonneg_right h1 (le_of_lt hden_pos)
        _ = (1800 / 47 : ℝ) / H := by field_simp [ne_of_gt (show 0 < H by linarith only [hH3])]; ring
        _ ≤ 39 / H := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH3])
    have hstay := fwdStaySum_quad_le hC.1 hKS lyapunovPhi expWeight28
      (H := H) (c_Q := 1 / 20) (c_Φ := 47 / 100)
      (by linarith only [hH3]) (by nlinarith only [hH3]) (by norm_num) hΦ_nn expWeight28_nonneg
      (fun x hx => (lyapunovPhi_bounds_and_mono hx).1)
      (fun x hx0 hxH => by
        dsimp only
        set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * lyapunovPhi y else 0
        change p * expWeight28 x * Q (x + α) + (1 - p) * Q (x - 1) ≤ (1 - (1 / 20 : ℝ) / H ^ 2) * Q x
        have hQx : Q x = (2 * H ^ 2 - x ^ 2) * lyapunovPhi x := by
          dsimp only [Q]; simp only [hx0, hxH, and_self, ↓reduceIte]
        have hH_sq2 : (H + 1) ^ 2 ≤ 2 * H ^ 2 := by nlinarith only [hH3]
        have hQ_plus : Q (x + α) ≤ (2 * H ^ 2 - (x + α) ^ 2) * lyapunovPhi (x + α) := by
          dsimp only [Q]; split_ifs with h
          · exact le_refl _
          · have hlt : x + α ≤ H + 1 := by linarith only [hxH, hα_hi]
            have hsq : (x + α) ^ 2 ≤ (H + 1) ^ 2 := sq_le_sq' (by linarith only [hx0, hα_lo, hH3]) hlt
            exact mul_nonneg (by linarith only [hsq, hH_sq2]) (hΦ_nn _)
        have hQ_minus : Q (x - 1) ≤ (2 * H ^ 2 - (x - 1) ^ 2) * lyapunovPhi (x - 1) := by
          dsimp only [Q]; split_ifs with h
          · exact le_refl _
          · have hsq : (x - 1) ^ 2 ≤ (H + 1) ^ 2 :=
              sq_le_sq' (by linarith only [hx0, hH3]) (by linarith only [hxH])
            exact mul_nonneg (by linarith only [hsq, hH_sq2]) (hΦ_nn _)
        rw [hQx]
        have hstep1 : p * expWeight28 x * Q (x + α) + (1 - p) * Q (x - 1) ≤
            p * expWeight28 x * ((2 * H ^ 2 - (x + α) ^ 2) * lyapunovPhi (x + α)) +
            (1 - p) * ((2 * H ^ 2 - (x - 1) ^ 2) * lyapunovPhi (x - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hQ_plus (mul_nonneg (by linarith only [hp_lo]) (expWeight28_nonneg x)))
            (mul_le_mul_of_nonneg_left hQ_minus (by linarith only [hq_lo]))
        have hexpand :
            p * expWeight28 x * ((2 * H ^ 2 - (x + α) ^ 2) * lyapunovPhi (x + α)) +
            (1 - p) * ((2 * H ^ 2 - (x - 1) ^ 2) * lyapunovPhi (x - 1)) =
            (2 * H ^ 2 - x ^ 2) * (p * expWeight28 x * lyapunovPhi (x + α) + (1 - p) * lyapunovPhi (x - 1)) -
            2 * x * (p * α * expWeight28 x * lyapunovPhi (x + α) - (1 - p) * lyapunovPhi (x - 1)) -
            (p * α ^ 2 * expWeight28 x * lyapunovPhi (x + α) + (1 - p) * lyapunovPhi (x - 1)) := by ring
        have h1_nn : 0 ≤ 2 * H ^ 2 - x ^ 2 := by
          have : x ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith only [hx0, hH3]) (le_of_lt hxH)
          nlinarith only [this, hH3]
        have hbr1 := mul_le_mul_of_nonneg_left (hΦ_step x hx0) h1_nn
        have hbr2 : 0 ≤ 2 * x * (p * α * expWeight28 x * lyapunovPhi (x + α) - (1 - p) * lyapunovPhi (x - 1)) := by
          rw [hpa]
          have hmono := lyapunovPhi_mono (show x - 1 ≤ x + α by linarith only [hα_lo])
          have hr1 : lyapunovPhi (x + α) ≤ expWeight28 x * lyapunovPhi (x + α) :=
            le_mul_of_one_le_left (hΦ_nn _) (expWeight28_ge_one x)
          have hdiff : 0 ≤ (1 - p) * expWeight28 x * lyapunovPhi (x + α) - (1 - p) * lyapunovPhi (x - 1) := by
            have := mul_le_mul_of_nonneg_left (le_trans hmono hr1) (show 0 ≤ 1 - p by linarith only [hq_lo])
            linarith only [this]
          exact mul_nonneg (by linarith only [hx0]) hdiff
        have hbr3 : (1 / 10 : ℝ) ≤ p * α ^ 2 * expWeight28 x * lyapunovPhi (x + α) + (1 - p) * lyapunovPhi (x - 1) := by
          have hq_nn : 0 ≤ (1 - p) * lyapunovPhi (x - 1) := mul_nonneg (by linarith only [hq_lo]) (hΦ_nn _)
          have hpa2 : (584 / 1584 : ℝ) * (584 / 1000 : ℝ) ≤ p * α ^ 2 := by
            have heq : p * α ^ 2 = (1 - p) * α := by calc p * α ^ 2 = (p * α) * α := by ring
              _ = (1 - p) * α := by rw [hpa]
            rw [heq]; exact mul_le_mul hq_lo hα_lo (by norm_num) (by linarith only [hq_lo])
          have hΦ_ge : (47 / 100 : ℝ) ≤ lyapunovPhi (x + α) :=
            (lyapunovPhi_bounds_and_mono (by linarith only [hx0, hα_lo])).1
          have hrΦ : (47 / 100 : ℝ) ≤ expWeight28 x * lyapunovPhi (x + α) :=
            le_trans hΦ_ge (le_mul_of_one_le_left (hΦ_nn _) (expWeight28_ge_one x))
          have hmul := mul_le_mul hpa2 hrΦ (by norm_num) (by positivity)
          linarith only [hmul, hq_nn]
        have hdiv_le : (1 / 20 : ℝ) / H ^ 2 * ((2 * H ^ 2 - x ^ 2) * lyapunovPhi x) ≤ 1 / 10 := by
          have hH2 : (0 : ℝ) < H ^ 2 := by positivity
          have hle1 : (2 * H ^ 2 - x ^ 2) * lyapunovPhi x ≤ 2 * H ^ 2 := by
            have hΦ1 := (lyapunovPhi_bounds_and_mono hx0).2
            have h2 := mul_le_mul (show 2 * H ^ 2 - x ^ 2 ≤ 2 * H ^ 2 by nlinarith [sq_nonneg x])
              hΦ1 (hΦ_nn x) (by positivity)
            linarith only [h2]
          calc (1 / 20 : ℝ) / H ^ 2 * ((2 * H ^ 2 - x ^ 2) * lyapunovPhi x)
              ≤ (1 / 20 : ℝ) / H ^ 2 * (2 * H ^ 2) := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 1 / 10 := by field_simp [ne_of_gt hH2]; ring
        linarith only [hstep1, hexpand, hbr1, hbr2, hbr3, hdiv_le])
      0 m
    have hstay' : fwdStaySum S K expWeight28 H 0 m ≤ 2 / Real.sqrt (m : ℝ) := by
      rw [hΦ0] at hstay
      have harg : -(1 / 20 : ℝ) * (m : ℝ) / H ^ 2 = -(Real.log (m : ℝ) / 2) := by
        rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
      rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
        rw [Real.log_sqrt (by linarith only [hmR])],
        Real.exp_log hsqrt_m_pos, inv_eq_one_div] at hstay
      have h2 : (2 * (47 / 100 : ℝ) / (47 / 100 : ℝ)) = 2 := by norm_num
      have hrew : 2 * (1 / Real.sqrt (m : ℝ)) = 2 / Real.sqrt (m : ℝ) := by ring
      rw [h2, hrew] at hstay; exact hstay
    have hinvH : 39 / H = 39 * Real.sqrt (10 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR])]; field_simp
    have hsqrt10 : Real.sqrt (10 * Real.log (m : ℝ)) ≤ (317 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h10 : Real.sqrt 10 ≤ (317 / 100 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg _)
    have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log (m : ℝ)) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (m : ℝ) by linarith only [hlog2])
      simpa using this
    rw [fwdSurvSum_eq_stay_add_hit S K expWeight28 H 0 m]
    calc fwdStaySum S K expWeight28 H 0 m + fwdHitSum S K expWeight28 H 0 m
        ≤ 2 / Real.sqrt (m : ℝ) + 39 * Real.sqrt (10 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
          linarith only [hstay', hhit', hinvH]
      _ = (2 + 39 * Real.sqrt (10 * Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by ring
      _ ≤ (126 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqrt_m_pos)
          linarith only [hsqrt10, hsqrt_log_ge1]
  · -- Small-`m` regime `H < 3`: `fwdSurvSum ≤ 1 ≤ 126 * √(ln m) / √m`!
    push Not at hH3
    have hsurv1 : fwdSurvSum S K expWeight28 0 m ≤ 1 := by
      have h1 := fwdSurvSum_le_of_plain hC.1 hKS lyapunovPhi expWeight28 (c_Φ := 47 / 100)
        (by norm_num) hΦ_nn expWeight28_nonneg (fun x hx => (lyapunovPhi_bounds_and_mono hx).1) hΦ_step 0 m
      rw [hΦ0] at h1; linarith only [h1]
    have hdiv_ge : 1 ≤ 126 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      rw [le_div_iff₀ hsqrt_m_pos, one_mul]
      have hH_eq : Real.sqrt (m : ℝ) = H * Real.sqrt (10 * Real.log (m : ℝ)) := by
        dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR])]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 10 * Real.log (m : ℝ)))]
      have h10 : Real.sqrt (10 * Real.log (m : ℝ)) ≤ 4 * Real.sqrt (Real.log (m : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hmul : H * Real.sqrt (10 * Real.log (m : ℝ)) ≤ 3 * (4 * Real.sqrt (Real.log (m : ℝ))) :=
        mul_le_mul (le_of_lt hH3) h10 (Real.sqrt_nonneg _) (by norm_num)
      linarith only [hH_eq, hmul, Real.sqrt_nonneg (Real.log (m : ℝ))]
    exact le_trans hsurv1 hdiv_ge

/-! #### Reversed Plain (`eps = 0`) & Doob (`eps = 1/125`) Supermartingales `revPot` (`λ = 7/50`) -/

noncomputable def gRev (eps x : ℝ) : ℝ :=
  1 + eps * x - (86 / 100 : ℝ) * (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)

noncomputable def revPot (eps x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x < 584 / 1000 then (585 / 1585 : ℝ) * gRev eps (x + 1)
  else gRev eps x

private lemma gRev_mono {eps : ℝ} (heps : 0 ≤ eps) {x y : ℝ} (hxy : x ≤ y) :
    gRev eps x ≤ gRev eps y := by
  unfold gRev
  have h1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) ≤ (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxy])
  have h2 : eps * x ≤ eps * y := mul_le_mul_of_nonneg_left hxy heps
  linarith only [h1, h2]

private lemma gRev_nonneg {eps : ℝ} (heps : 0 ≤ eps) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gRev eps x := by
  unfold gRev
  have h1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ 1 := by
    have : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
    simpa using this
  have h2 : 0 ≤ eps * x := mul_nonneg heps hx
  linarith only [h1, h2]

private lemma revPot_nonneg {eps : ℝ} (heps : 0 ≤ eps) (x : ℝ) : 0 ≤ revPot eps x := by
  unfold revPot
  split_ifs with h1 h2
  · exact le_refl 0
  · exact mul_nonneg (by norm_num) (gRev_nonneg heps (by linarith))
  · exact gRev_nonneg heps (by linarith)

private lemma revPot_le_gRev_of_ge_583 {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 125)
    {y : ℝ} (hy : 583 / 1000 ≤ y) :
    revPot eps y ≤ gRev eps y := by
  unfold revPot
  have h0 : ¬ y < 0 := by linarith only [hy]
  simp only [h0, ↓reduceIte]
  split_ifs with h1
  · unfold gRev
    have he_plus : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (y + 1)) = (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) * (2 : ℝ) ^ (-((4 : ℝ) / 5)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [he_plus]
    set v : ℝ := (2 : ℝ) ^ (-(4 / 5 : ℝ) * y)
    have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
    have hv_hi : v ≤ 758 / 1000 := by
      have h1' : (2 : ℝ) ^ (-(4 / 5 : ℝ) * y) ≤ (2 : ℝ) ^ (-((2 : ℝ) / 5)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hy])
      exact le_trans h1' two_neg_two_fifths_le
    have hmul_v := mul_le_mul_of_nonneg_left inv_r1_ge (le_of_lt hv0)
    have hepsy : 0 ≤ eps * y := mul_nonneg heps0 (by linarith only [hy])
    nlinarith
  · exact le_refl _

private lemma revPot_zero_bounds {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 125) :
    (18 / 100 : ℝ) ≤ revPot eps 0 ∧ revPot eps 0 ≤ 1 / 5 := by
  unfold revPot gRev
  simp only [lt_irrefl, ↓reduceIte, show (0 : ℝ) < 584 / 1000 by norm_num, zero_add, mul_one]
  have h1 := inv_r1_ge
  have h2 := inv_r1_le
  constructor <;> nlinarith

private lemma revPot_ge_zero_val {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 125)
    {x : ℝ} (hx : 0 ≤ x) :
    revPot eps 0 ≤ revPot eps x := by
  unfold revPot
  have h0 : ¬ x < 0 := by linarith only [hx]
  simp only [lt_irrefl, show (0 : ℝ) < 584 / 1000 by norm_num, h0, ↓reduceIte, zero_add]
  split_ifs with h1
  · exact mul_le_mul_of_nonneg_left (gRev_mono heps0 (by linarith only [hx])) (by norm_num)
  · push Not at h1
    have hlo : (585 / 1585 : ℝ) * gRev eps 1 ≤ 1 / 5 := by
      have := (revPot_zero_bounds heps0 heps1).2
      unfold revPot at this
      simpa [show (0 : ℝ) < 584 / 1000 by norm_num] using this
    have hhi : 1 / 5 ≤ gRev eps x := by
      unfold gRev
      have hv : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ 758 / 1000 := by
        have h1' : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (-((2 : ℝ) / 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h1])
        exact le_trans h1' two_neg_two_fifths_le
      have hepsx : 0 ≤ eps * x := mul_nonneg heps0 hx
      linarith only [hv, hepsx]
    exact le_trans hlo hhi

private lemma revPot_zero_le_one {x : ℝ} (hx : 0 ≤ x) : revPot 0 x ≤ 1 := by
  unfold revPot gRev
  have h0 : ¬ x < 0 := by linarith only [hx]
  simp only [h0, ↓reduceIte, zero_mul, add_zero]
  split_ifs
  · have hpos : 0 < (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith only [hpos]
  · have hpos : 0 < (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) := Real.rpow_pos_of_pos (by norm_num) _
    linarith only [hpos]

private lemma psiRev_ge_linear {x : ℝ} (hx : 1 ≤ x) : (1 / 125 : ℝ) * x ≤ revPot (1 / 125) x := by
  unfold revPot gRev
  have h0 : ¬ x < 0 := by linarith only [hx]
  have h1 : ¬ x < 584 / 1000 := by linarith only [hx]
  simp only [h0, h1, ↓reduceIte]
  have hv : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ 1 := by
    have : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx])
    simpa using this
  linarith only [hv]

/-- **Unified One-Step Reversed Supermartingale Inequality (`revPot_step_ineq`):**
Holds for BOTH plain `eps = 0` (`Φ_rev`) and Doob `eps = 1/125` (`Ψ_rev`)! -/
private lemma revPot_step_ineq {S K : ℕ} (hC : Corridor28 S K)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 125)
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hcert1 : 1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ) ≤
      5 * ((86 / 100 : ℝ) * (13819 / 10000 : ℝ) -
        ((53 / 100 : ℝ) * ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) *
          (eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ) +
           (1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ)) * (851 / 1000 : ℝ)))) * w₀ ^ 4)
    (hcert2 :
      ((1000 / 1584 : ℝ) * (7 / 50 : ℝ) * (1502 / 1000 : ℝ)) *
        (eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ) +
         4 * ((86 / 100 : ℝ) * (13819 / 10000 : ℝ) -
           ((53 / 100 : ℝ) * ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) *
             (eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ) +
              (1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ)) * (851 / 1000 : ℝ)))) * w₀ ^ 5) ≤
      (86 / 100 : ℝ) * ((1000 / 1585 : ℝ) * ((13819 / 10000 : ℝ) - (5743 / 10000 : ℝ)) -
        (1 - (5743 / 10000 : ℝ))))
    {x : ℝ} (hx : 0 ≤ x) :
    (1 - (K : ℝ) / (S : ℝ)) * revPot eps (x + 1) +
    ((K : ℝ) / (S : ℝ)) * expWeight28 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
      revPot eps (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ revPot eps x := by
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  have hxp1 : revPot eps (x + 1) = gRev eps (x + 1) := by
    unfold revPot
    have h1 : ¬ x + 1 < 0 := by linarith only [hx]
    have h2 : ¬ x + 1 < 584 / 1000 := by linarith only [hx]
    simp only [h1, h2, ↓reduceIte]
  rw [hxp1]
  by_cases h1 : x < 584 / 1000
  · -- Region 1: `0 ≤ x < 0.584` -> `x - α < 0`, so `revPot eps (x - α) = 0`.
    have hxm : revPot eps (x - α) = 0 := by
      unfold revPot; have : x - α < 0 := by linarith only [h1, hα_lo]
      simp only [this, ↓reduceIte]
    have hrx : revPot eps x = (585 / 1585 : ℝ) * gRev eps (x + 1) := by
      unfold revPot; have h0 : ¬ x < 0 := by linarith only [hx]
      simp only [h0, h1, ↓reduceIte]
    rw [hxm, mul_zero, add_zero, hrx]
    exact mul_le_mul_of_nonneg_right hq_hi (gRev_nonneg heps0 (by linarith only [hx]))
  · push Not at h1
    have hrx : revPot eps x = gRev eps x := by
      unfold revPot
      have h0 : ¬ x < 0 := by linarith only [h1]
      have h2 : ¬ x < 584 / 1000 := by linarith only [h1]
      simp only [h0, h2, ↓reduceIte]
    rw [hrx]
    by_cases h2 : x < 1168 / 1000
    · -- Region 2: `0.584 ≤ x < 1.168`: single-line linear-in-`v` certificate!
      have hterm2 : p * expWeight28 (x - α) * revPot eps (x - α) ≤
          p * (11503 / 10000 : ℝ) * ((585 / 1585 : ℝ) * gRev eps (x - α + 1)) := by
        by_cases hxa : x - α < 0
        · have h0 : revPot eps (x - α) = 0 := by unfold revPot; simp only [hxa, ↓reduceIte]
          rw [h0, mul_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (gRev_nonneg heps0 (by linarith only [h1, hα_hi])))
        · push Not at hxa
          have hlt : x - α < 584 / 1000 := by linarith only [h2, hα_lo]
          have hrm : revPot eps (x - α) = (585 / 1585 : ℝ) * gRev eps (x - α + 1) := by
            unfold revPot; have hn : ¬ x - α < 0 := by linarith only [hxa]
            simp only [hn, hlt, ↓reduceIte]
          have hexp : expWeight28 (x - α) ≤ 11503 / 10000 := by
            unfold expWeight28
            have hu : (2 : ℝ) ^ (-(x - α)) ≤ 1 := by
              have : (2 : ℝ) ^ (-(x - α)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxa])
              simpa using this
            exact exp_le_11503 (by linarith only [hu])
          rw [hrm]
          have hg_nn : 0 ≤ (585 / 1585 : ℝ) * gRev eps (x - α + 1) :=
            mul_nonneg (by norm_num) (gRev_nonneg heps0 (by linarith only [hxa]))
          have hpe := mul_le_mul_of_nonneg_left hexp (show 0 ≤ p by linarith only [hp_lo])
          exact mul_le_mul_of_nonneg_right hpe hg_nn
      refine le_trans (add_le_add (le_refl _) hterm2) ?_
      unfold gRev
      set v : ℝ := (2 : ℝ) ^ (-(4 / 5 : ℝ) * x)
      have hv0 : 0 < v := Real.rpow_pos_of_pos (by norm_num) _
      have hv_hi : v ≤ 10000 / 13819 := by
        have h1' : (13819 / 10000 : ℝ) * v ≤ 1 := by
          have ha := r1_pos_alpha_ge (le_refl (584 / 1000 : ℝ))
          have h2' : (2 : ℝ) ^ ((4 / 5 : ℝ) * (584 / 1000 : ℝ)) * v ≤ 1 := by
            dsimp only [v]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have : (2 : ℝ) ^ ((4 / 5 : ℝ) * (584 / 1000 : ℝ) + -(4 / 5 : ℝ) * x) ≤ (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h1])
            simpa using this
          have h3' := mul_le_mul_of_nonneg_right ha (le_of_lt hv0)
          linarith only [h2', h3']
        linarith only [h1']
      have he_p1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) = v * (2 : ℝ) ^ (-((4 : ℝ) / 5)) := by
        dsimp only [v]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have he_ma : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x - α + 1)) =
          v * (2 : ℝ) ^ (-((4 : ℝ) / 5)) * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
        dsimp only [v]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [he_p1, he_ma]
      have hge1 : (5743 / 10000 : ℝ) * v ≤ v * (2 : ℝ) ^ (-((4 : ℝ) / 5)) := by
        have := mul_le_mul_of_nonneg_left inv_r1_ge (le_of_lt hv0); linarith only [this]
      have hge2 : (5743 / 10000 : ℝ) * (13819 / 10000 : ℝ) * v ≤
          v * (2 : ℝ) ^ (-((4 : ℝ) / 5)) * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
        have h_prod : (5743 / 10000 : ℝ) * (13819 / 10000 : ℝ) ≤
            (2 : ℝ) ^ (-((4 : ℝ) / 5)) * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) :=
          mul_le_mul inv_r1_ge (r1_pos_alpha_ge hα_lo) (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
        have := mul_le_mul_of_nonneg_left h_prod (le_of_lt hv0); linarith only [this]
      have hterm_a : (1 - p) * (1 + eps * (x + 1) - (86 / 100 : ℝ) * (v * (2 : ℝ) ^ (-((4 : ℝ) / 5)))) ≤
          (1 - p) * (1 + eps * (x + 1) - (86 / 100 : ℝ) * ((5743 / 10000 : ℝ) * v)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hge1]) (by linarith only [hq_lo])
      have hterm_b : p * (11503 / 10000 : ℝ) * ((585 / 1585 : ℝ) *
            (1 + eps * (x - α + 1) - (86 / 100 : ℝ) * (v * (2 : ℝ) ^ (-((4 : ℝ) / 5)) * (2 : ℝ) ^ ((4 / 5 : ℝ) * α)))) ≤
          p * (11503 / 10000 : ℝ) * ((585 / 1585 : ℝ) *
            (1 + eps * (x - 584 / 1000 + 1) - (86 / 100 : ℝ) * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ) * v))) := by
        have hlin_a : eps * (x - α + 1) ≤ eps * (x - 584 / 1000 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hα_lo]) heps0
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hlin_a, hge2]) (by norm_num))
          (by positivity)
      -- Now everything is linear in `x`, `v`, `p`, `eps`! Bound `v ≤ 10000/13819`, `x ≥ 584/1000`, `eps ≤ 1/125`, `p ∈ [P_LO, P_HI]`!
      set cp : ℝ := p * (11503 / 10000 : ℝ) * (585 / 1585 : ℝ)
      have hcp_lo : (1000 / 1585 : ℝ) * (11503 / 10000 : ℝ) * (585 / 1585 : ℝ) ≤ cp := by
        dsimp only [cp]; linarith only [hp_lo]
      have hcp_hi : cp ≤ (1000 / 1584 : ℝ) * (11503 / 10000 : ℝ) * (585 / 1585 : ℝ) := by
        dsimp only [cp]; linarith only [hp_hi]
      have hcoeff_x : 0 ≤ p - cp := by linarith only [hp_lo, hcp_hi]
      have hcoeff_v : 0 ≤ (86 / 100 : ℝ) * (1 - (1 - p) * (5743 / 10000 : ℝ) - cp * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ))) := by
        linarith only [hq_hi, hcp_hi]
      have hx_term : eps * (p - cp) * (584 / 1000 : ℝ) ≤ eps * (p - cp) * x :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg heps0 hcoeff_x)
      have hv_term : (86 / 100 : ℝ) * (1 - (1 - p) * (5743 / 10000 : ℝ) -
            cp * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ))) * v ≤
          (86 / 100 : ℝ) * (1 - (1 - p) * (5743 / 10000 : ℝ) -
            cp * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ))) * (10000 / 13819 : ℝ) :=
        mul_le_mul_of_nonneg_left hv_hi hcoeff_v
      -- Bound the `eps` term conservatively: `(p - cp)*0.584 - (1-p) - cp*0.416 ≥ -0.5` so `eps * (...) ≥ -(1/125)*(1/2)`:
      have heps_term : -(1 / 125 : ℝ) * (1 / 2 : ℝ) ≤
          eps * ((p - cp) * (584 / 1000 : ℝ) - (1 - p) - cp * (1 - 584 / 1000 : ℝ)) := by
        have h1' : -(1 / 2 : ℝ) ≤ (p - cp) * (584 / 1000 : ℝ) - (1 - p) - cp * (1 - 584 / 1000 : ℝ) := by
          linarith only [hp_lo, hcp_hi]
        have h2' := mul_le_mul_of_nonneg_left h1' heps0
        linarith only [h2', heps1]
      -- And constant part `(p - cp) - coeff_v * (10000/13819) ≥ 0.005 > 1/250 = 0.004`:
      have hconst : (1 / 125 : ℝ) * (1 / 2 : ℝ) ≤
          (p - cp) - (86 / 100 : ℝ) * (1 - (1 - p) * (5743 / 10000 : ℝ) -
            cp * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ))) * (10000 / 13819 : ℝ) := by
        -- Linear in `p`! Express directly in terms of `p` via `cp = p * ...`:
        dsimp only [cp]; linarith only [hp_lo, hp_hi]
      have halg :
          ((1 - p) * (1 + eps * (x + 1) - (86 / 100 : ℝ) * ((5743 / 10000 : ℝ) * v)) +
           p * (11503 / 10000 : ℝ) * ((585 / 1585 : ℝ) *
            (1 + eps * (x - 584 / 1000 + 1) - (86 / 100 : ℝ) * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ) * v)))) -
          (1 + eps * x - (86 / 100 : ℝ) * v) =
          -(p - cp) - eps * ((p - cp) * x - (1 - p) - cp * (1 - 584 / 1000 : ℝ)) +
          (86 / 100 : ℝ) * (1 - (1 - p) * (5743 / 10000 : ℝ) -
            cp * ((5743 / 10000 : ℝ) * (13819 / 10000 : ℝ))) * v := by
        dsimp only [cp]; ring
      linarith only [hterm_a, hterm_b, halg, hx_term, hv_term, heps_term, hconst]
    · -- Region 3: `1.168 ≤ x`: single-polynomial degree-5 certificate!
      push Not at h2
      have hrm_le : revPot eps (x - α) ≤ gRev eps (x - α) :=
        revPot_le_gRev_of_ge_583 heps0 heps1 (by linarith only [h2, hα_hi])
      refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hrm_le
        (mul_nonneg (by linarith only [hp_lo]) (expWeight28_nonneg _)))) ?_
      set w : ℝ := (2 : ℝ) ^ (-x / 5)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
      have hw_hi : w ≤ 851 / 1000 := w_rev_le h2
      have hw4_eq : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) = w ^ 4 := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hw5_eq : (2 : ℝ) ^ (-x) = w ^ 5 := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hu_rev_le : (2 : ℝ) ^ (-(x - α)) ≤ (1502 / 1000 : ℝ) * w ^ 5 := by
        have heq : (2 : ℝ) ^ (-(x - α)) = (2 : ℝ) ^ α * (2 : ℝ) ^ (-x) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [heq, hw5_eq]
        exact mul_le_mul_of_nonneg_right (two_pos_alpha_le hα_hi) (by positivity)
      have ht_small : (7 / 50 : ℝ) * (2 : ℝ) ^ (-(x - α)) ≤ 1 / 10 := by
        have hw5_le : w ^ 5 ≤ (851 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hw_pos) hw_hi 5
        linarith only [hu_rev_le, hw5_le]
      have hexp_ub : expWeight28 (x - α) ≤
          1 + ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) * w ^ 5 +
          (53 / 100 : ℝ) * ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) ^ 2 * w ^ 10 := by
        unfold expWeight28
        set t : ℝ := (7 / 50 : ℝ) * (2 : ℝ) ^ (-(x - α))
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        have hq := exp_le_quad_small28 ht0 ht_small
        have ht_le : t ≤ ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) * w ^ 5 := by
          dsimp only [t]; linarith only [hu_rev_le]
        have ht2_le : t ^ 2 ≤ (((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) * w ^ 5) ^ 2 :=
          pow_le_pow_left₀ ht0 ht_le 2
        have hrew : (((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) * w ^ 5) ^ 2 =
            ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) ^ 2 * w ^ 10 := by ring
        linarith only [hq, ht_le, ht2_le, hrew]
      have hsplit : (1 - p) * gRev eps (x + 1) + p * expWeight28 (x - α) * gRev eps (x - α) - gRev eps x ≤
          ((1 - p) * gRev eps (x + 1) + p * gRev eps (x - α) - gRev eps x) +
          p * (((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) * w ^ 5 +
               (53 / 100 : ℝ) * ((7 / 50 : ℝ) * (1502 / 1000 : ℝ)) ^ 2 * w ^ 10) * gRev eps (x - α) := by
        have hg_nn : 0 ≤ gRev eps (x - α) := gRev_nonneg heps0 (by linarith only [h2, hα_hi])
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_ub hg_nn)
          (show 0 ≤ p by linarith only [hp_lo])
        linarith only [hmul]
      -- Part 1: Laplacian drop
      have hlap : (1 - p) * gRev eps (x + 1) + p * gRev eps (x - α) - gRev eps x ≤
          -((86 / 100 : ℝ) * ((1000 / 1585 : ℝ) * ((13819 / 10000 : ℝ) - (5743 / 10000 : ℝ)) -
            (1 - (5743 / 10000 : ℝ)))) * w ^ 4 := by
        unfold gRev
        have he_p1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) = w ^ 4 * (2 : ℝ) ^ (-((4 : ℝ) / 5)) := by
          rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        have he_ma : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x - α)) = w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
          rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [he_p1, he_ma, hw4_eq]
        have hlin_zero : (1 - p) * (1 + eps * (x + 1)) + p * (1 + eps * (x - α)) - (1 + eps * x) = 0 := by
          linear_combination -eps * hpa
        have hcoeff_ge :
            (1000 / 1585 : ℝ) * ((13819 / 10000 : ℝ) - (5743 / 10000 : ℝ)) + (5743 / 10000 : ℝ) ≤
            (1 - p) * (2 : ℝ) ^ (-((4 : ℝ) / 5)) + p * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
          have h1' := mul_le_mul_of_nonneg_left inv_r1_ge (show 0 ≤ 1 - p by linarith only [hq_lo])
          have h2' := mul_le_mul_of_nonneg_left (r1_pos_alpha_ge hα_lo) (show 0 ≤ p by linarith only [hp_lo])
          linarith only [h1', h2', hp_lo]
        have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (show 0 ≤ w ^ 4 by positivity)
        linarith only [hlin_zero, hmul]
      -- Part 2: Excess term absorbed into ONE single `A * w - B * w^5` polynomial!
      have hxw : (x - 1168 / 1000 : ℝ) * w ≤ (5000 / 693 : ℝ) * ((851 / 1000 : ℝ) - w) := by
        have h1' := sub_mul_two_rpow_le h2
        have h2' : (2 : ℝ) ^ (-(1168 / 1000 : ℝ) / 5) ≤ 851 / 1000 := w_rev_le (le_refl _)
        dsimp only [w] at h1' ⊢
        linarith only [h1', h2']
      have hwg_ub : w * gRev eps (x - α) ≤
          eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ) +
          (1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ)) * w -
          ((86 / 100 : ℝ) * (13819 / 10000 : ℝ)) * w ^ 5 := by
        unfold gRev
        have he_ma : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x - α)) = w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
          rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [he_ma]
        have h1' : (13819 / 10000 : ℝ) * w ^ 5 ≤ w * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α)) := by
          have := mul_le_mul_of_nonneg_left (r1_pos_alpha_ge hα_lo) (show 0 ≤ w ^ 5 by positivity)
          linarith only [this]
        have h2' : eps * (x - α) ≤ eps * (x - 1168 / 1000 + 584 / 1000) :=
          mul_le_mul_of_nonneg_left (by linarith only [hα_lo]) heps0
        have h3' := mul_le_mul_of_nonneg_left h2' (le_of_lt hw_pos)
        have h4' := mul_le_mul_of_nonneg_left hxw heps0
        linarith only [h1', h3', h4']
      have hwg_pos_ub : w * gRev eps (x - α) ≤
          eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ) +
          (1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ)) * (851 / 1000 : ℝ) := by
        have hclin_nn : 0 ≤ 1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ) := by linarith only [heps0, heps1]
        have h1' := mul_le_mul_of_nonneg_left hw_hi hclin_nn
        have h2' : 0 ≤ ((86 / 100 : ℝ) * (13819 / 10000 : ℝ)) * w ^ 5 := by positivity
        linarith only [hwg_ub, h1', h2']
      set k1 : ℝ := (7 / 50 : ℝ) * (1502 / 1000 : ℝ)
      set c0 : ℝ := eps * (5000 / 693 : ℝ) * (851 / 1000 : ℝ)
      set clin : ℝ := 1 + eps * (584 / 1000 : ℝ) - eps * (5000 / 693 : ℝ)
      set B : ℝ := (86 / 100 : ℝ) * (13819 / 10000 : ℝ) -
          ((53 / 100 : ℝ) * k1 * (c0 + clin * (851 / 1000 : ℝ)))
      have hB_nn : 0 ≤ B := by
        dsimp only [B, k1, c0, clin]; linarith only [heps0, heps1]
      have hquad_part : (53 / 100 : ℝ) * k1 * w ^ 5 * (w * gRev eps (x - α)) ≤
          ((53 / 100 : ℝ) * k1 * (c0 + clin * (851 / 1000 : ℝ))) * w ^ 5 := by
        have := mul_le_mul_of_nonneg_left hwg_pos_ub (show 0 ≤ (53 / 100 : ℝ) * k1 * w ^ 5 by positivity)
        linarith only [this]
      have hcomb_wg : w * gRev eps (x - α) + (53 / 100 : ℝ) * k1 * w ^ 5 * (w * gRev eps (x - α)) ≤
          c0 + clin * w - B * w ^ 5 := by
        have hrew : (c0 + clin * w - (86 / 100 : ℝ) * (13819 / 10000 : ℝ) * w ^ 5) +
            (53 / 100 : ℝ) * k1 * (c0 + clin * (851 / 1000 : ℝ)) * w ^ 5 = c0 + clin * w - B * w ^ 5 := by
          dsimp only [B]; ring
        linarith only [hwg_ub, hquad_part, hrew]
      have hpoly := linear_sub_pow5_le (le_of_lt hw_pos) hw₀ hB_nn (by
        dsimp only [clin, B, k1, c0]; exact hcert1)
      have hwg_tot : w * gRev eps (x - α) + (53 / 100 : ℝ) * k1 * w ^ 5 * (w * gRev eps (x - α)) ≤
          c0 + 4 * B * w₀ ^ 5 := by linarith only [hcomb_wg, hpoly]
      have hwg_tot_nn : 0 ≤ w * gRev eps (x - α) + (53 / 100 : ℝ) * k1 * w ^ 5 * (w * gRev eps (x - α)) := by
        have hg_nn : 0 ≤ gRev eps (x - α) := gRev_nonneg heps0 (by linarith only [h2, hα_hi])
        positivity
      have hexcess : p * (k1 * w ^ 5 + (53 / 100 : ℝ) * k1 ^ 2 * w ^ 10) * gRev eps (x - α) ≤
          ((1000 / 1584 : ℝ) * k1 * (c0 + 4 * B * w₀ ^ 5)) * w ^ 4 := by
        have hrew : p * (k1 * w ^ 5 + (53 / 100 : ℝ) * k1 ^ 2 * w ^ 10) * gRev eps (x - α) =
            (p * (w * gRev eps (x - α) + (53 / 100 : ℝ) * k1 * w ^ 5 * (w * gRev eps (x - α)))) * (k1 * w ^ 4) := by ring
        rw [hrew]
        have h1' := mul_le_mul hp_hi hwg_tot hwg_tot_nn (by norm_num)
        have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ k1 * w ^ 4 by positivity)
        linarith only [h2']
      have hfinal := mul_le_mul_of_nonneg_right hcert2 (show 0 ≤ w ^ 4 by positivity)
      have hrew_fin : (1000 / 1584 : ℝ) * k1 * (c0 + 4 * B * w₀ ^ 5) * w ^ 4 =
          (1000 / 1584 : ℝ) * (7 / 50 : ℝ) * (1502 / 1000 : ℝ) * (c0 + 4 * B * w₀ ^ 5) * w ^ 4 := by
        dsimp only [k1]; ring
      linarith only [hsplit, hlap, hexcess, hfinal, hrew_fin]

private lemma phiRev_step_ineq {S K : ℕ} (hC : Corridor28 S K) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (K : ℝ) / (S : ℝ)) * revPot 0 (x + 1) +
    ((K : ℝ) / (S : ℝ)) * expWeight28 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
      revPot 0 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ revPot 0 x :=
  revPot_step_ineq hC (le_refl 0) (by norm_num) (w₀ := 655 / 1000) (by norm_num) (by norm_num) (by norm_num) hx

private lemma psiRev_step_ineq {S K : ℕ} (hC : Corridor28 S K) {x : ℝ} (hx : 0 ≤ x) :
    (1 - (K : ℝ) / (S : ℝ)) * revPot (1 / 125) (x + 1) +
    ((K : ℝ) / (S : ℝ)) * expWeight28 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) *
      revPot (1 / 125) (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤ revPot (1 / 125) x :=
  revPot_step_ineq hC (by norm_num) (le_refl _) (w₀ := 646 / 1000) (by norm_num) (by norm_num) (by norm_num) hx

/-- **Exact 2-Line Cross-Term Positivity for `Q_rev` (`Φ_rev = revPot 0`):**
`revPot 0 (x + 1) - expWeight28 (x - α) * revPot 0 (x - α) ≥ 0` for ALL `x ≥ 0`! -/
private lemma phiRev_cross_nonneg {S K : ℕ} (hC : Corridor28 S K) {x : ℝ} (hx : 0 ≤ x) :
    expWeight28 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) * revPot 0 (x - ((S : ℝ) - (K : ℝ)) / (K : ℝ)) ≤
      revPot 0 (x + 1) := by
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  have hpar := corridor28_params hC
  rcases hpar with ⟨_, _, _, _, hα_lo, hα_hi, _⟩
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  have hxp1 : revPot 0 (x + 1) = gRev 0 (x + 1) := by
    unfold revPot
    have h1 : ¬ x + 1 < 0 := by linarith only [hx]
    have h2 : ¬ x + 1 < 584 / 1000 := by linarith only [hx]
    simp only [h1, h2, ↓reduceIte]
  rw [hxp1]
  by_cases hxa : x - α < 0
  · have h0 : revPot 0 (x - α) = 0 := by unfold revPot; simp only [hxa, ↓reduceIte]
    rw [h0, mul_zero]; exact gRev_nonneg (le_refl 0) (by linarith only [hx])
  · push Not at hxa
    by_cases hmid : x < 1168 / 1000
    · -- Case 1: `α ≤ x < 1.168`, so `0 ≤ x - α < 0.584`: `1.1503 * (585/1585) < 1`!
      have hlt : x - α < 584 / 1000 := by linarith only [hmid, hα_lo]
      have hrm : revPot 0 (x - α) = (585 / 1585 : ℝ) * gRev 0 (x - α + 1) := by
        unfold revPot; have hn : ¬ x - α < 0 := by linarith only [hxa]
        simp only [hn, hlt, ↓reduceIte]
      have hexp : expWeight28 (x - α) ≤ 11503 / 10000 := by
        unfold expWeight28
        have hu : (2 : ℝ) ^ (-(x - α)) ≤ 1 := by
          have : (2 : ℝ) ^ (-(x - α)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hxa])
          simpa using this
        exact exp_le_11503 (by linarith only [hu])
      have hg_mono : gRev 0 (x - α + 1) ≤ gRev 0 (x + 1) := gRev_mono (le_refl 0) (by linarith only [hα_lo])
      have hg_nn : 0 ≤ gRev 0 (x + 1) := gRev_nonneg (le_refl 0) (by linarith only [hx])
      rw [hrm]
      have h1 : expWeight28 (x - α) * ((585 / 1585 : ℝ) * gRev 0 (x - α + 1)) ≤
          (11503 / 10000 : ℝ) * ((585 / 1585 : ℝ) * gRev 0 (x + 1)) :=
        mul_le_mul hexp (mul_le_mul_of_nonneg_left hg_mono (by norm_num))
          (mul_nonneg (by norm_num) (gRev_nonneg (le_refl 0) (by linarith only [hxa]))) (by norm_num)
      nlinarith only [h1, hg_nn]
    · -- Case 2: `1.168 ≤ x`: `0.86 * (1.3819 - 0.5744) = 0.694 >> 0.148 * 1.502 * 0.851 = 0.189`!
      push Not at hmid
      have hrm : revPot 0 (x - α) ≤ gRev 0 (x - α) :=
        revPot_le_gRev_of_ge_583 (le_refl 0) (by norm_num) (by linarith only [hmid, hα_hi])
      refine le_trans (mul_le_mul_of_nonneg_left hrm (expWeight28_nonneg _)) ?_
      set w : ℝ := (2 : ℝ) ^ (-x / 5)
      have hw_pos : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
      have hw_hi : w ≤ 851 / 1000 := w_rev_le hmid
      have hw4_eq : (2 : ℝ) ^ (-(4 / 5 : ℝ) * x) = w ^ 4 := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hw5_eq : (2 : ℝ) ^ (-x) = w ^ 5 := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hu_rev_le : (2 : ℝ) ^ (-(x - α)) ≤ (1502 / 1000 : ℝ) * w ^ 5 := by
        have heq : (2 : ℝ) ^ (-(x - α)) = (2 : ℝ) ^ α * (2 : ℝ) ^ (-x) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [heq, hw5_eq]
        exact mul_le_mul_of_nonneg_right (two_pos_alpha_le hα_hi) (by positivity)
      have ht_small : (7 / 50 : ℝ) * (2 : ℝ) ^ (-(x - α)) ≤ 1 / 10 := by
        have hw5_le : w ^ 5 ≤ (851 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hw_pos) hw_hi 5
        linarith only [hu_rev_le, hw5_le]
      have hexp_lin : expWeight28 (x - α) ≤ 1 + (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5 := by
        unfold expWeight28
        set t : ℝ := (7 / 50 : ℝ) * (2 : ℝ) ^ (-(x - α))
        have ht0 : 0 ≤ t := by dsimp only [t]; positivity
        have hq := exp_le_quad_small28 ht0 ht_small
        have hsq : t ^ 2 ≤ (1 / 10 : ℝ) * t := by nlinarith only [ht0, ht_small]
        have ht_le : t ≤ (7 / 50 : ℝ) * ((1502 / 1000 : ℝ) * w ^ 5) := by
          dsimp only [t]; linarith only [hu_rev_le]
        have hlin1 : Real.exp t ≤ 1 + (1053 / 1000 : ℝ) * t := by linarith only [hq, hsq]
        have hlin2 : (1053 / 1000 : ℝ) * t ≤ (1053 / 1000 : ℝ) * ((7 / 50 : ℝ) * ((1502 / 1000 : ℝ) * w ^ 5)) :=
          mul_le_mul_of_nonneg_left ht_le (by norm_num)
        have hlin3 : (1053 / 1000 : ℝ) * ((7 / 50 : ℝ) * ((1502 / 1000 : ℝ) * w ^ 5)) ≤
            (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5 := by
          have := mul_le_mul_of_nonneg_right (show (1053 / 1000 : ℝ) * (7 / 50 : ℝ) * (1502 / 1000 : ℝ) ≤
            (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) by norm_num) (show 0 ≤ w ^ 5 by positivity)
          linarith only [this]
        linarith only [hlin1, hlin2, hlin3]
      unfold gRev
      simp only [zero_mul, add_zero]
      have he_p1 : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) = w ^ 4 * (2 : ℝ) ^ (-((4 : ℝ) / 5)) := by
        rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have he_ma : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x - α)) = w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α) := by
        rw [← hw4_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [he_p1, he_ma]
      have hg_nn : 0 ≤ 1 - (86 / 100 : ℝ) * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α)) := by
        have := gRev_nonneg (le_refl 0) hxa
        unfold gRev at this; simp only [zero_mul, add_zero] at this; rwa [he_ma] at this
      have h1 : expWeight28 (x - α) * (1 - (86 / 100 : ℝ) * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α))) ≤
          (1 + (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5) *
            (1 - (86 / 100 : ℝ) * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α))) :=
        mul_le_mul_of_nonneg_right hexp_lin hg_nn
      have h2 : (1 + (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5) *
            (1 - (86 / 100 : ℝ) * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α))) ≤
          1 + (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5 -
          (86 / 100 : ℝ) * (13819 / 10000 : ℝ) * w ^ 4 := by
        have hdrop : 0 ≤ ((148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5) *
            ((86 / 100 : ℝ) * (w ^ 4 * (2 : ℝ) ^ ((4 / 5 : ℝ) * α))) := by positivity
        have hpos_a := mul_le_mul_of_nonneg_left (r1_pos_alpha_ge hα_lo) (show 0 ≤ w ^ 4 by positivity)
        linarith only [hdrop, hpos_a]
      have h3 : w ^ 4 * (2 : ℝ) ^ (-((4 : ℝ) / 5)) ≤ (5744 / 10000 : ℝ) * w ^ 4 := by
        have := mul_le_mul_of_nonneg_left inv_r1_le (show 0 ≤ w ^ 4 by positivity)
        linarith only [this]
      have h4 : (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 5 ≤
          ((148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * (851 / 1000 : ℝ)) * w ^ 4 := by
        have := mul_le_mul_of_nonneg_left hw_hi (show 0 ≤ (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * w ^ 4 by positivity)
        linarith only [this]
      have h5 : (148 / 1000 : ℝ) * (1502 / 1000 : ℝ) * (851 / 1000 : ℝ) * w ^ 4 ≤
          (86 / 100 : ℝ) * ((13819 / 10000 : ℝ) - (5744 / 10000 : ℝ)) * w ^ 4 :=
        mul_le_mul_of_nonneg_right (by norm_num) (show 0 ≤ w ^ 4 by positivity)
      linarith only [h1, h2, h3, h4, h5]

/-- **`λ = 7/50` Reversed Survival Bound (`≤ 343 * √(ln m) / √m` for `m ≥ 16`):** -/
theorem rev_survival_exp_le {S K m : ℕ} (hC : Corridor28 S K) (hm : 16 ≤ m) :
    revSurvSum S K expWeight28 0 m ≤ 343 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
  have hKS := corridor28_K_lt_S hC
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, hq_lo, hq_hi, hα_lo, hα_hi, hpa⟩
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set α : ℝ := ((S : ℝ) - (K : ℝ)) / (K : ℝ)
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  change (584 / 1584 : ℝ) ≤ 1 - p at hq_lo
  change 1 - p ≤ (585 / 1585 : ℝ) at hq_hi
  change (584 / 1000 : ℝ) ≤ α at hα_lo
  change α ≤ (585 / 1000 : ℝ) at hα_hi
  change p * α = 1 - p at hpa
  have hmR : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : 2 ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hmR])]
    have he_lt : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt he_lt) 2
    linarith only [h1, hmR, show (272 / 100 : ℝ) ^ 2 ≤ 16 by norm_num]
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith only [hlog2]
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith only [hmR])
  have hΦ0_pos : 0 < revPot 0 0 := lt_of_lt_of_le (by norm_num) (revPot_zero_bounds (le_refl 0) (by norm_num)).1
  have hΦ0_ge : (18 / 100 : ℝ) ≤ revPot 0 0 := (revPot_zero_bounds (le_refl 0) (by norm_num)).1
  have hΨ0_le : revPot (1 / 125) 0 ≤ 1 / 5 := (revPot_zero_bounds (by norm_num) (le_refl _)).2
  set H : ℝ := Real.sqrt ((m : ℝ) / (6 * Real.log (m : ℝ)))
  by_cases hH3 : 3 ≤ H
  · have hH_sq : H ^ 2 = (m : ℝ) / (6 * Real.log (m : ℝ)) := Real.sq_sqrt (by positivity)
    have hhit := revHitSum_le hC.1 hKS (revPot 0) (revPot (1 / 125)) expWeight28
      (H := H) (c_Φ := revPot 0 0) (M_hit := (1 / 125 : ℝ) * H)
      hΦ0_pos (by linarith only [hH3]) (revPot_nonneg (le_refl 0)) (revPot_nonneg (by norm_num)) expWeight28_nonneg
      (fun x hx => revPot_ge_zero_val (le_refl 0) (by norm_num) hx)
      (fun x hx => revPot_zero_le_one hx)
      (fun x hx => le_trans (mul_le_mul_of_nonneg_left hx (by norm_num)) (psiRev_ge_linear (by linarith only [hx, hH3])))
      (fun x hx => phiRev_step_ineq hC hx) (fun x hx => psiRev_step_ineq hC hx) m 0 (le_refl 0)
    have hhit' : revHitSum S K expWeight28 H 0 m ≤ 139 / H := by
      refine le_trans hhit ?_
      have h1 : min (revPot (1 / 125) 0) ((1 / 125 : ℝ) * H * revPot 0 0) ≤ 1 / 5 :=
        le_trans (min_le_left _ _) hΨ0_le
      have hden_ge : (1 / 125 : ℝ) * H * (18 / 100 : ℝ) ≤ (1 / 125 : ℝ) * H * revPot 0 0 :=
        mul_le_mul_of_nonneg_left hΦ0_ge (by positivity)
      calc min (revPot (1 / 125) 0) ((1 / 125 : ℝ) * H * revPot 0 0) / ((1 / 125 : ℝ) * H * revPot 0 0)
          ≤ (1 / 5 : ℝ) / ((1 / 125 : ℝ) * H * (18 / 100 : ℝ)) :=
            div_le_div₀ (by norm_num) h1 (by positivity) hden_ge
        _ = (1250 / 9 : ℝ) / H := by field_simp [ne_of_gt (show 0 < H by linarith only [hH3])]; ring
        _ ≤ 139 / H := div_le_div_of_nonneg_right (by norm_num) (by linarith only [hH3])
    have hstay := revStaySum_quad_le hC.1 hKS (revPot 0) expWeight28
      (H := H) (c_Q := 1 / 12) (c_Φ := revPot 0 0)
      (by linarith only [hH3]) (by nlinarith only [hH3]) hΦ0_pos (revPot_nonneg (le_refl 0)) expWeight28_nonneg
      (fun x hx => revPot_ge_zero_val (le_refl 0) (by norm_num) hx)
      (fun x hx0 hxH => by
        dsimp only
        set Q : ℝ → ℝ := fun y => if 0 ≤ y ∧ y < H then (2 * H ^ 2 - y ^ 2) * revPot 0 y else 0
        change (1 - p) * Q (x + 1) + p * expWeight28 (x - α) * Q (x - α) ≤ (1 - (1 / 12 : ℝ) / H ^ 2) * Q x
        have hQx : Q x = (2 * H ^ 2 - x ^ 2) * revPot 0 x := by
          dsimp only [Q]; simp only [hx0, hxH, and_self, ↓reduceIte]
        have hH_sq2 : (H + 1) ^ 2 ≤ 2 * H ^ 2 := by nlinarith only [hH3]
        have hQ_plus : Q (x + 1) ≤ (2 * H ^ 2 - (x + 1) ^ 2) * revPot 0 (x + 1) := by
          dsimp only [Q]; split_ifs with h
          · exact le_refl _
          · have hlt : x + 1 ≤ H + 1 := by linarith only [hxH]
            have hsq : (x + 1) ^ 2 ≤ (H + 1) ^ 2 := sq_le_sq' (by linarith only [hx0, hH3]) hlt
            exact mul_nonneg (by linarith only [hsq, hH_sq2]) (revPot_nonneg (le_refl 0) _)
        have hQ_minus : Q (x - α) ≤ (2 * H ^ 2 - (x - α) ^ 2) * revPot 0 (x - α) := by
          dsimp only [Q]; split_ifs with h
          · exact le_refl _
          · have hsq : (x - α) ^ 2 ≤ (H + 1) ^ 2 :=
              sq_le_sq' (by linarith only [hx0, hH3, hα_hi]) (by linarith only [hxH, hα_lo])
            exact mul_nonneg (by linarith only [hsq, hH_sq2]) (revPot_nonneg (le_refl 0) _)
        rw [hQx]
        have hstep1 : (1 - p) * Q (x + 1) + p * expWeight28 (x - α) * Q (x - α) ≤
            (1 - p) * ((2 * H ^ 2 - (x + 1) ^ 2) * revPot 0 (x + 1)) +
            p * expWeight28 (x - α) * ((2 * H ^ 2 - (x - α) ^ 2) * revPot 0 (x - α)) :=
          add_le_add (mul_le_mul_of_nonneg_left hQ_plus (by linarith only [hq_lo]))
            (mul_le_mul_of_nonneg_left hQ_minus (mul_nonneg (by linarith only [hp_lo]) (expWeight28_nonneg _)))
        have hexpand :
            (1 - p) * ((2 * H ^ 2 - (x + 1) ^ 2) * revPot 0 (x + 1)) +
            p * expWeight28 (x - α) * ((2 * H ^ 2 - (x - α) ^ 2) * revPot 0 (x - α)) =
            (2 * H ^ 2 - x ^ 2) * ((1 - p) * revPot 0 (x + 1) + p * expWeight28 (x - α) * revPot 0 (x - α)) -
            2 * x * ((1 - p) * revPot 0 (x + 1) - p * α * expWeight28 (x - α) * revPot 0 (x - α)) -
            ((1 - p) * revPot 0 (x + 1) + p * α ^ 2 * expWeight28 (x - α) * revPot 0 (x - α)) := by ring
        have h1_nn : 0 ≤ 2 * H ^ 2 - x ^ 2 := by
          have : x ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith only [hx0, hH3]) (le_of_lt hxH)
          nlinarith only [this, hH3]
        have hbr1 := mul_le_mul_of_nonneg_left (phiRev_step_ineq hC hx0) h1_nn
        have hbr2 : 0 ≤ 2 * x * ((1 - p) * revPot 0 (x + 1) - p * α * expWeight28 (x - α) * revPot 0 (x - α)) := by
          rw [hpa]
          have hcross := phiRev_cross_nonneg hC hx0
          have hdiff : 0 ≤ (1 - p) * revPot 0 (x + 1) - (1 - p) * expWeight28 (x - α) * revPot 0 (x - α) := by
            have := mul_le_mul_of_nonneg_left hcross (show 0 ≤ 1 - p by linarith only [hq_lo])
            linarith only [this]
          exact mul_nonneg (by linarith only [hx0]) hdiff
        have hbr3 : (1 / 6 : ℝ) ≤ (1 - p) * revPot 0 (x + 1) + p * α ^ 2 * expWeight28 (x - α) * revPot 0 (x - α) := by
          have h2_nn : 0 ≤ p * α ^ 2 * expWeight28 (x - α) * revPot 0 (x - α) :=
            mul_nonneg (mul_nonneg (by positivity) (expWeight28_nonneg _)) (revPot_nonneg (le_refl 0) _)
          have hΦ1 : (1 / 2 : ℝ) ≤ revPot 0 (x + 1) := by
            have hxp1 : revPot 0 (x + 1) = gRev 0 (x + 1) := by
              unfold revPot
              have ha : ¬ x + 1 < 0 := by linarith only [hx0]
              have hb : ¬ x + 1 < 584 / 1000 := by linarith only [hx0]
              simp only [ha, hb, ↓reduceIte]
            rw [hxp1]; unfold gRev; simp only [zero_mul, add_zero]
            have hv : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) ≤ 5744 / 10000 := by
              have h1' : (2 : ℝ) ^ (-(4 / 5 : ℝ) * (x + 1)) ≤ (2 : ℝ) ^ (-((4 : ℝ) / 5)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hx0])
              exact le_trans h1' inv_r1_le
            linarith only [hv]
          have hmul := mul_le_mul hq_lo hΦ1 (by norm_num) (by linarith only [hq_lo])
          linarith only [hmul, h2_nn]
        have hdiv_le : (1 / 12 : ℝ) / H ^ 2 * ((2 * H ^ 2 - x ^ 2) * revPot 0 x) ≤ 1 / 6 := by
          have hH2 : (0 : ℝ) < H ^ 2 := by positivity
          have hle1 : (2 * H ^ 2 - x ^ 2) * revPot 0 x ≤ 2 * H ^ 2 := by
            have h2 := mul_le_mul (show 2 * H ^ 2 - x ^ 2 ≤ 2 * H ^ 2 by nlinarith [sq_nonneg x])
              (revPot_zero_le_one hx0) (revPot_nonneg (le_refl 0) x) (by positivity)
            linarith only [h2]
          calc (1 / 12 : ℝ) / H ^ 2 * ((2 * H ^ 2 - x ^ 2) * revPot 0 x)
              ≤ (1 / 12 : ℝ) / H ^ 2 * (2 * H ^ 2) := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 1 / 6 := by field_simp [ne_of_gt hH2]; ring
        linarith only [hstep1, hexpand, hbr1, hbr2, hbr3, hdiv_le])
      0 m
    have hstay' : revStaySum S K expWeight28 H 0 m ≤ 2 / Real.sqrt (m : ℝ) := by
      have harg : -(1 / 12 : ℝ) * (m : ℝ) / H ^ 2 = -(Real.log (m : ℝ) / 2) := by
        rw [hH_sq]; field_simp [ne_of_gt hlog_pos]; ring
      rw [harg, Real.exp_neg, show Real.log (m : ℝ) / 2 = Real.log (Real.sqrt (m : ℝ)) by
        rw [Real.log_sqrt (by linarith only [hmR])],
        Real.exp_log hsqrt_m_pos, inv_eq_one_div] at hstay
      have h2 : 2 * revPot 0 0 / revPot 0 0 = 2 := by field_simp [ne_of_gt hΦ0_pos]
      have hrew : 2 * (1 / Real.sqrt (m : ℝ)) = 2 / Real.sqrt (m : ℝ) := by ring
      rw [h2, hrew] at hstay; exact hstay
    have hinvH : 139 / H = 139 * Real.sqrt (6 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR])]; field_simp
    have hsqrt6 : Real.sqrt (6 * Real.log (m : ℝ)) ≤ (245 / 100 : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have h6 : Real.sqrt 6 ≤ (245 / 100 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
    have hsqrt_log_ge1 : 1 ≤ Real.sqrt (Real.log (m : ℝ)) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (m : ℝ) by linarith only [hlog2])
      simpa using this
    rw [revSurvSum_eq_stay_add_hit S K expWeight28 H 0 m]
    calc revStaySum S K expWeight28 H 0 m + revHitSum S K expWeight28 H 0 m
        ≤ 2 / Real.sqrt (m : ℝ) + 139 * Real.sqrt (6 * Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
          linarith only [hstay', hhit', hinvH]
      _ = (2 + 139 * Real.sqrt (6 * Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by ring
      _ ≤ (343 * Real.sqrt (Real.log (m : ℝ))) / Real.sqrt (m : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hsqrt_m_pos)
          linarith only [hsqrt6, hsqrt_log_ge1]
  · push Not at hH3
    have hsurv1 : revSurvSum S K expWeight28 0 m ≤ 1 := by
      have h1 := revSurvSum_le_of_plain hC.1 hKS (revPot 0) expWeight28 (c_Φ := revPot 0 0)
        hΦ0_pos (revPot_nonneg (le_refl 0)) expWeight28_nonneg
        (fun x hx => revPot_ge_zero_val (le_refl 0) (by norm_num) hx)
        (fun x hx => phiRev_step_ineq hC hx) 0 m
      rwa [div_self (ne_of_gt hΦ0_pos)] at h1
    have hdiv_ge : 1 ≤ 343 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (m : ℝ) := by
      rw [le_div_iff₀ hsqrt_m_pos, one_mul]
      have hH_eq : Real.sqrt (m : ℝ) = H * Real.sqrt (6 * Real.log (m : ℝ)) := by
        dsimp only [H]; rw [Real.sqrt_div (by linarith only [hmR])]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 6 * Real.log (m : ℝ)))]
      have h6 : Real.sqrt (6 * Real.log (m : ℝ)) ≤ 3 * Real.sqrt (Real.log (m : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hmul : H * Real.sqrt (6 * Real.log (m : ℝ)) ≤ 3 * (3 * Real.sqrt (Real.log (m : ℝ))) :=
        mul_le_mul (le_of_lt hH3) h6 (Real.sqrt_nonneg _) (by norm_num)
      linarith only [hH_eq, hmul, Real.sqrt_nonneg (Real.log (m : ℝ))]
    exact le_trans hsurv1 hdiv_ge

end SurvivalExp

/-! ## Section 3: 3-Segment Split of `RaneyNonpos` & Pillar 1 `O(ln S)` Exponential Tails -/

section ThreeSegmentTail

/-- Concatenation equivalence `(Fin a → Bool) × (Fin b → Bool) ≃ (Fin n → Bool)` when `a + b = n`. -/
def append2Equiv {a b n : ℕ} (hab : a + b = n) :
    (Fin a → Bool) × (Fin b → Bool) ≃ (Fin n → Bool) where
  toFun x i := if h : i.1 < a then x.1 ⟨i.1, h⟩ else x.2 ⟨i.1 - a, by omega⟩
  invFun w := (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨a + j.1, by omega⟩)
  left_inv x := by
    rcases x with ⟨u, v⟩
    ext i
    · simp [i.2]
    · have hnot : ¬ a + i.1 < a := by omega
      simp [hnot]
  right_inv w := by
    funext i
    by_cases h : i.1 < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

lemma onesCount_append2 {a b n : ℕ} (hab : a + b = n) (u : Fin a → Bool) (v : Fin b → Bool) :
    onesCount (append2Equiv hab (u, v)) = onesCount u + onesCount v := by
  unfold onesCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.1 < a ∧ append2Equiv hab (u, v) i = true))
      (Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ append2Equiv hab (u, v) i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin n => append2Equiv hab (u, v) i = true) =
      Finset.univ.filter (fun i : Fin n => i.1 < a ∧ append2Equiv hab (u, v) i = true) ∪
      Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ append2Equiv hab (u, v) i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro hb; by_cases h : i.1 < a
      · exact Or.inl ⟨h, hb⟩
      · exact Or.inr ⟨by omega, hb⟩
    · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i hi => ⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hbit : append2Equiv hab (u, v) i = u ⟨i.1, hi.1⟩ := by simp [append2Equiv, hi.1]
      rw [← hbit]; exact hi.2
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j.2, by simp [append2Equiv, j.2, hj]⟩
  · refine Finset.card_bij (fun i hi => ⟨i.1 - a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hnot : ¬ i.1 < a := by omega
      have hbit : append2Equiv hab (u, v) i = v ⟨i.1 - a, by omega⟩ := by simp [append2Equiv, hnot]
      rw [← hbit]; exact hi.2
    · intro x hx y hy h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨a + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬ a + j.1 < a := by omega
      exact ⟨by omega, by simp [append2Equiv, hnot, hj]⟩

lemma bernWeight_append2 {a b n : ℕ} (hab : a + b = n) (p : ℝ) (u : Fin a → Bool) (v : Fin b → Bool) :
    bernWeight p (append2Equiv hab (u, v)) = bernWeight p u * bernWeight p v := by
  unfold bernWeight
  rw [onesCount_append2]
  have hu := onesCount_le_len u
  have hv := onesCount_le_len v
  have hsub : n - (onesCount u + onesCount v) = (a - onesCount u) + (b - onesCount v) := by omega
  rw [hsub, pow_add, pow_add]; ring

lemma onesBefore_append2_le {a b n : ℕ} (hab : a + b = n) (u : Fin a → Bool) (v : Fin b → Bool)
    {t : ℕ} (ht : t ≤ a) :
    onesBefore (append2Equiv hab (u, v)) t = onesBefore u t := by
  unfold onesBefore
  refine Finset.card_bij (fun i hi => ⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hlt : i.1 < a := lt_of_lt_of_le hi.1 ht
    have hbit : append2Equiv hab (u, v) i = u ⟨i.1, hlt⟩ := by simp [append2Equiv, hlt]
    rw [← hbit]; exact hi
  · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1, by simp [append2Equiv, j.2, hj.2]⟩

lemma onesBefore_append2_ge {a b n : ℕ} (hab : a + b = n) (u : Fin a → Bool) (v : Fin b → Bool)
    {t : ℕ} (ht : a ≤ t) :
    onesBefore (append2Equiv hab (u, v)) t = onesCount u + onesBefore v (t - a) := by
  unfold onesBefore onesCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.1 < a ∧ append2Equiv hab (u, v) i = true))
      (Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < t ∧ append2Equiv hab (u, v) i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : Finset.univ.filter (fun i : Fin n => i.1 < t ∧ append2Equiv hab (u, v) i = true) =
      Finset.univ.filter (fun i : Fin n => i.1 < a ∧ append2Equiv hab (u, v) i = true) ∪
      Finset.univ.filter (fun i : Fin n => a ≤ i.1 ∧ i.1 < t ∧ append2Equiv hab (u, v) i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hb⟩; by_cases h : i.1 < a
      · exact Or.inl ⟨h, hb⟩
      · exact Or.inr ⟨by omega, hlt, hb⟩
    · rintro (⟨hlt, hb⟩ | ⟨_, hlt, hb⟩)
      · exact ⟨by omega, hb⟩
      · exact ⟨hlt, hb⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun i hi => ⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hbit : append2Equiv hab (u, v) i = u ⟨i.1, hi.1⟩ := by simp [append2Equiv, hi.1]
      rw [← hbit]; exact hi.2
    · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j.2, by simp [append2Equiv, j.2, hj]⟩
  · refine Finset.card_bij (fun i hi => ⟨i.1 - a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hnot : ¬ i.1 < a := by omega
      have hbit : append2Equiv hab (u, v) i = v ⟨i.1 - a, by omega⟩ := by simp [append2Equiv, hnot]
      rw [← hbit]; exact ⟨by omega, hi.2.2⟩
    · intro x hx y hy h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨a + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hnot : ¬ a + j.1 < a := by omega
      exact ⟨by omega, by omega, by simp [append2Equiv, hnot, hj.2]⟩

lemma bernWeight_sum_one (m : ℕ) (p : ℝ) : ∑ v : Fin m → Bool, bernWeight p v = 1 := by
  induction m with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]; unfold bernWeight onesCount; simp
  | succ m ih =>
    rw [← Equiv.sum_comp (snocEquiv m), Fintype.sum_prod_type]
    have hstep : ∀ v : Fin m → Bool,
        ∑ b : Bool, bernWeight p (snocEquiv m (v, b)) = bernWeight p v := by
      intro v; simp only [Fintype.sum_bool, snocEquiv, Equiv.coe_fn_mk,
        bernWeight_snoc_true, bernWeight_snoc_false]; ring
    rw [Finset.sum_congr rfl fun v _ => hstep v, ih]

/-- Exact sum of `bernWeight p v` over words `v : Fin m → Bool` with `onesCount v = j` equals `binomProbGen m p j`. -/
lemma sum_bernWeight_onesCount_eq (m : ℕ) (p : ℝ) (j : ℕ) :
    ∑ v ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun v => onesCount v = j), bernWeight p v =
      binomProbGen m p j := by
  have hconst : ∀ v ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun v => onesCount v = j),
      bernWeight p v = p ^ j * (1 - p) ^ (m - j) := by
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold bernWeight; rw [hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  unfold binomProbGen
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).filter (fun v => onesCount v = j)).card = Nat.choose m j := by
    have heq : (Finset.univ : Finset (Fin m → Bool)).filter (fun v => onesCount v = j) =
        (Finset.powersetCard j (Finset.univ : Finset (Fin m))).image (fun s i => decide (i ∈ s)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · intro hv
        refine ⟨Finset.univ.filter (fun i : Fin m => v i = true), ⟨Finset.subset_univ _, hv⟩, ?_⟩
        funext i; simp
      · rintro ⟨s, ⟨_, hsc⟩, rfl⟩
        unfold onesCount
        have : Finset.univ.filter (fun i : Fin m => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [this]; exact hsc
    rw [heq, Finset.card_image_of_injective]
    · rw [Finset.card_powersetCard, Finset.card_fin]
    · intro s₁ s₂ h
      ext i
      have hi := congrFun h i
      simpa using hi
  rw [hcard]; ring

/-- Reversal equivalence `(Fin m → Bool) ≃ (Fin m → Bool)` sending `v i ↦ v (m - 1 - i)`. -/
def revWordEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun v i := v ⟨m - 1 - i.1, by omega⟩
  invFun v i := v ⟨m - 1 - i.1, by omega⟩
  left_inv v := by funext i; dsimp; congr 1; apply Fin.ext; dsimp; omega
  right_inv v := by funext i; dsimp; congr 1; apply Fin.ext; dsimp; omega

lemma onesCount_revWord {m : ℕ} (v : Fin m → Bool) : onesCount (revWordEquiv m v) = onesCount v := by
  unfold onesCount
  refine Finset.card_bij (fun i _ => ⟨m - 1 - i.1, by omega⟩) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨m - 1 - j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change v ⟨m - 1 - (m - 1 - j.1), _⟩ = true
    convert hj using 2; apply Fin.ext; dsimp; omega

lemma bernWeight_revWord {m : ℕ} (p : ℝ) (v : Fin m → Bool) :
    bernWeight p (revWordEquiv m v) = bernWeight p v := by
  unfold bernWeight; rw [onesCount_revWord]

lemma onesBefore_revWord {m : ℕ} (v : Fin m → Bool) {t : ℕ} (ht : t ≤ m) :
    onesBefore (revWordEquiv m v) t + onesBefore v (m - t) = onesCount v := by
  unfold onesBefore onesCount
  have hcard1 : (Finset.univ.filter (fun i : Fin m => i.1 < t ∧ revWordEquiv m v i = true)).card =
      (Finset.univ.filter (fun j : Fin m => m - t ≤ j.1 ∧ v j = true)).card := by
    refine Finset.card_bij (fun i _ => ⟨m - 1 - i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, hi.2⟩
    · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨m - 1 - j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
      change v ⟨m - 1 - (m - 1 - j.1), _⟩ = true
      convert hj.2 using 2; apply Fin.ext; dsimp; omega
  rw [hcard1, ← Finset.card_union_of_disjoint]
  · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
    · intro hb; by_cases h : j.1 < m - t
      · exact Or.inr ⟨h, hb⟩
      · exact Or.inl ⟨by omega, hb⟩
  · rw [Finset.disjoint_filter]; intro j _ h1 h2; omega

/-- **3-Segment Split Equivalence (`split3Equiv`):**
Splits `w : Fin S → Bool` into `(u : Fin m₁ → Bool, v_mid : Fin m₂ → Bool, v_end : Fin m₃ → Bool)`
where `v_end` is ALREADY REVERSED (`v_end j = w (S - 1 - j)`). -/
def split3Equiv {m₁ m₂ m₃ S : ℕ} (hsum : m₁ + m₂ + m₃ = S) :
    (Fin m₁ → Bool) × (Fin m₂ → Bool) × (Fin m₃ → Bool) ≃ (Fin S → Bool) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (append2Equiv (rfl : m₁ + m₂ = m₁ + m₂)) (revWordEquiv m₃))).trans
    (append2Equiv hsum)

lemma split3Equiv_apply {m₁ m₂ m₃ S : ℕ} (hsum : m₁ + m₂ + m₃ = S)
    (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool) :
    split3Equiv hsum (u, vm, ve) =
      append2Equiv hsum (append2Equiv (rfl : m₁ + m₂ = m₁ + m₂) (u, vm), revWordEquiv m₃ ve) := rfl

lemma onesCount_split3 {m₁ m₂ m₃ S : ℕ} (hsum : m₁ + m₂ + m₃ = S)
    (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool) :
    onesCount (split3Equiv hsum (u, vm, ve)) = onesCount u + onesCount vm + onesCount ve := by
  rw [split3Equiv_apply, onesCount_append2, onesCount_append2, onesCount_revWord]

lemma bernWeight_split3 {m₁ m₂ m₃ S : ℕ} (hsum : m₁ + m₂ + m₃ = S) (p : ℝ)
    (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool) :
    bernWeight p (split3Equiv hsum (u, vm, ve)) = bernWeight p u * bernWeight p vm * bernWeight p ve := by
  rw [split3Equiv_apply, bernWeight_append2, bernWeight_append2, bernWeight_revWord]

lemma fwdDepth_split3_left {m₁ m₂ m₃ n S K : ℕ} (hsum : m₁ + m₂ + m₃ = n)
    (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool) (x₀ : ℝ) {t : ℕ} (ht : t ≤ m₁) :
    fwdDepth S K x₀ (split3Equiv hsum (u, vm, ve)) t = fwdDepth S K x₀ u t := by
  unfold fwdDepth prefDisc28
  rw [split3Equiv_apply, onesBefore_append2_le hsum _ _ (by omega), onesBefore_append2_le rfl u vm ht]

lemma fwdDepth_split3_right {m₁ m₂ m₃ S K : ℕ} (hsum : m₁ + m₂ + m₃ = S)
    (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool)
    (hones : onesCount u + onesCount vm + onesCount ve = K) {t : ℕ} (ht : t ≤ m₃) :
    fwdDepth S K 0 (split3Equiv hsum (u, vm, ve)) (S - t) = revDepth S K 0 ve t := by
  unfold fwdDepth revDepth prefDisc28
  rw [split3Equiv_apply]
  have hge : m₁ + m₂ ≤ S - t := by omega
  rw [onesBefore_append2_ge hsum _ _ hge, onesCount_append2]
  have hsub : S - t - (m₁ + m₂) = m₃ - t := by omega
  rw [hsub]
  have hrev := onesBefore_revWord ve ht
  have hrev2 : onesBefore (revWordEquiv m₃ ve) (m₃ - t) = onesCount ve - onesBefore ve t := by
    have h1 := onesBefore_revWord (revWordEquiv m₃ ve) ht
    have hinv : revWordEquiv m₃ (revWordEquiv m₃ ve) = ve := (revWordEquiv m₃).left_inv ve
    rw [hinv, onesCount_revWord] at h1
    omega
  have hSt : ((S - t : ℕ) : ℤ) = (S : ℤ) - (t : ℤ) := by
    have : t ≤ S := by omega
    exact Nat.cast_sub this
  have hve_le : onesBefore ve t ≤ onesCount ve := by
    rw [← onesBefore_eq_onesCount ve (le_refl m₃)]
    unfold onesBefore; refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi.2⟩
  have hcast : (((onesCount u + onesCount vm + (onesCount ve - onesBefore ve t) : ℕ) : ℤ)) =
      (K : ℤ) - (onesBefore ve t : ℤ) := by
    have : onesCount u + onesCount vm + (onesCount ve - onesBefore ve t) + onesBefore ve t = K := by omega
    omega
  rw [hrev2, hSt, hcast]
  have hid : ((S : ℤ) - (t : ℤ)) * (K : ℤ) - ((K : ℤ) - (onesBefore ve t : ℤ)) * (S : ℤ) =
      -((t : ℤ) * (K : ℤ) - (onesBefore ve t : ℤ) * (S : ℤ)) := by ring
  rw [hid]; push_cast; ring

/-- **Master 3-Segment Factorization on `RaneyNonpos S K`:**
For ANY `m₁ + m₂ + m₃ = S` with `16 ≤ m₂`, `Corridor28 S K`, and ANY nonnegative `r₁, r₃ : ℝ → ℝ`:
`∑_{w ∈ RaneyNonpos S K} bernWeight p w * (∏_{i < m₁, w i = true} r₁(fwdDepth w i)) * (∏_{m₁ + m₂ ≤ i < S, w i = true} r₃(fwdDepth w i))`
`≤ (2 / √m₂) * fwdSurvSum S K r₁ 0 m₁ * revSurvSum S K r₃ 0 m₃`. -/
lemma raneyNonpos_split3_bound {S K m₁ m₂ m₃ : ℕ} (hC : Corridor28 S K)
    (hsum : m₁ + m₂ + m₃ = S) (hm₂ : 16 ≤ m₂)
    (r₁ r₃ : ℝ → ℝ) (hr₁ : ∀ x, 0 ≤ r₁ x) (hr₃ : ∀ x, 0 ≤ r₃ x) :
    ∑ w ∈ RaneyNonpos S K,
      bernWeight ((K : ℝ) / (S : ℝ)) w *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), r₁ (fwdDepth S K 0 w i.1)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), r₃ (fwdDepth S K 0 w i.1)) ≤
      (2 / Real.sqrt (m₂ : ℝ)) * fwdSurvSum S K r₁ 0 m₁ * revSurvSum S K r₃ 0 m₃ := by
  have hKS := corridor28_K_lt_S hC
  have hS : 0 < S := by omega
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hC.1
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, _, _, _, _, _⟩
  set p : ℝ := (K : ℝ) / (S : ℝ)
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  have hp0 : 0 ≤ p := by linarith only [hp_lo]
  have hp1 : p ≤ 1 := by linarith only [hp_hi]
  let F : (Fin S → Bool) → ℝ := fun w =>
    if w ∈ RaneyNonpos S K then
      bernWeight p w *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), r₁ (fwdDepth S K 0 w i.1)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), r₃ (fwdDepth S K 0 w i.1))
    else 0
  have hLHS : ∑ w ∈ RaneyNonpos S K,
      bernWeight p w *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), r₁ (fwdDepth S K 0 w i.1)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), r₃ (fwdDepth S K 0 w i.1)) =
      ∑ w : Fin S → Bool, F w := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp
  rw [hLHS, ← Equiv.sum_comp (split3Equiv hsum), Fintype.sum_prod_type]
  -- Swap sum order to `∑ u, ∑ ve, ∑ vm`:
  have hterm : ∀ (u : Fin m₁ → Bool) (vm : Fin m₂ → Bool) (ve : Fin m₃ → Bool),
      F (split3Equiv hsum (u, vm, ve)) ≤
      (if ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 then
        bernWeight p u * ∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1) else 0) *
      (if ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then
        bernWeight p ve * ∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1)) else 0) *
      (if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) := by
    intro u vm ve
    dsimp only [F]
    by_cases hw : split3Equiv hsum (u, vm, ve) ∈ RaneyNonpos S K
    · set w := split3Equiv hsum (u, vm, ve)
      have hw' := mem_raneyNonpos_iff.mp hw
      have hcomp := (mem_compBin_iff hS).mp hw'.1
      have hones_w : onesCount u + onesCount vm + onesCount ve = K := by
        rw [← onesCount_split3 hsum u vm ve]; exact hcomp.1
      have hall_nonpos : ∀ t : ℕ, t ≤ S → prefDisc28 S K w t ≤ 0 := by
        intro t ht
        by_cases htS : t = S
        · rw [htS]; unfold prefDisc28
          rw [onesBefore_eq_onesCount _ (le_refl S), onesCount_split3 hsum, hones_w, mul_comm]; simp
        · exact hw'.2 t (by omega)
      have hu_ok : ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 := by
        intro t
        rw [← fwdDepth_split3_left hsum u vm ve 0 (Nat.lt_succ_iff.mp t.2)]
        unfold fwdDepth
        have hleR : (prefDisc28 S K w t.1 : ℝ) ≤ 0 := by exact_mod_cast (hall_nonpos t.1 (by omega))
        have := div_nonpos_of_nonpos_of_nonneg hleR (le_of_lt hKR)
        linarith only [this]
      have hv_ok : ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 := by
        intro t
        rw [← fwdDepth_split3_right hsum u vm ve hones_w (Nat.lt_succ_iff.mp t.2)]
        unfold fwdDepth
        have hleR : (prefDisc28 S K w (S - t.1) : ℝ) ≤ 0 := by exact_mod_cast (hall_nonpos (S - t.1) (by omega))
        have := div_nonpos_of_nonpos_of_nonneg hleR (le_of_lt hKR)
        linarith only [this]
      simp only [hw, hu_ok, hv_ok, hones_w, forall_const, ↓reduceIte]
      have hbw : bernWeight p w = bernWeight p u * bernWeight p vm * bernWeight p ve :=
        bernWeight_split3 hsum p u vm ve
      have hprodL :
          (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), r₁ (fwdDepth S K 0 w i.1)) =
          (∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1)) := by
        refine Finset.prod_bij (fun i hi => ⟨i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hbit : w i = u ⟨i.1, hi.1⟩ := by
            dsimp only [w]; rw [split3Equiv_apply]
            simp [append2Equiv, show i.1 < m₁ + m₂ by omega, hi.1]
          rw [← hbit]; exact hi.2
        · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨⟨t.1, by omega⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨t.2, ?_⟩
          dsimp only [w]; rw [split3Equiv_apply]
          simp [append2Equiv, show t.1 < m₁ + m₂ by omega, t.2, ht]
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact congrArg r₁ (fwdDepth_split3_left hsum u vm ve 0 (le_of_lt hi.1))
      have hprodR :
          (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), r₃ (fwdDepth S K 0 w i.1)) =
          (∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1))) := by
        refine Finset.prod_bij (fun i hi => ⟨S - 1 - i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hbit : w i = ve ⟨S - 1 - i.1, by omega⟩ := by
            dsimp only [w]; rw [split3Equiv_apply]
            have hnot : ¬ i.1 < m₁ + m₂ := by omega
            simp only [append2Equiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte, revWordEquiv]
            congr 1; apply Fin.ext; dsimp; omega
          rw [← hbit]; exact hi.2
        · intro a ha b hb h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨⟨S - 1 - t.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
          dsimp only [w]; rw [split3Equiv_apply]
          have hnot : ¬ S - 1 - t.1 < m₁ + m₂ := by omega
          simp only [append2Equiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte, revWordEquiv]
          convert ht using 2; apply Fin.ext; dsimp; omega
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have h1 := fwdDepth_split3_right hsum u vm ve hones_w (t := S - 1 - i.1 + 1) (by omega)
          have hidx : S - (S - 1 - i.1 + 1) = i.1 := by omega
          rw [hidx] at h1
          exact congrArg r₃ h1
      rw [hbw, hprodL, hprodR]; exact le_of_eq (by ring)
    · simp only [hw, ↓reduceIte]
      have h1 : 0 ≤ (if ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 then
          bernWeight p u * ∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1) else 0) := by
        split_ifs
        · exact mul_nonneg (bernWeight_nonneg hp0 hp1 u) (Finset.prod_nonneg fun _ _ => hr₁ _)
        · exact le_refl 0
      have h2 : 0 ≤ (if ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then
          bernWeight p ve * ∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1)) else 0) := by
        split_ifs
        · exact mul_nonneg (bernWeight_nonneg hp0 hp1 ve) (Finset.prod_nonneg fun _ _ => hr₃ _)
        · exact le_refl 0
      have h3 : 0 ≤ (if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) := by
        split_ifs
        · exact bernWeight_nonneg hp0 hp1 vm
        · exact le_refl 0
      exact mul_nonneg (mul_nonneg h1 h2) h3
  -- Sum `hterm` over `(u, (vm, ve))` and apply `binomial_mode_upper_bound` to the `vm` sum!
  have hmid_le : ∀ (u : Fin m₁ → Bool) (ve : Fin m₃ → Bool),
      (∑ vm : Fin m₂ → Bool, if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) ≤
        2 / Real.sqrt (m₂ : ℝ) := by
    intro u ve
    by_cases hle : onesCount u + onesCount ve ≤ K
    · set j : ℕ := K - (onesCount u + onesCount ve)
      have heq : (∑ vm : Fin m₂ → Bool, if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) =
          ∑ vm ∈ Finset.univ.filter (fun vm : Fin m₂ → Bool => onesCount vm = j), bernWeight p vm := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun vm _ => ?_
        refine ite_zero_congr ⟨fun h => by omega, fun h => by omega⟩ fun _ => rfl
      rw [heq, sum_bernWeight_onesCount_eq]
      by_cases hjm : j ≤ m₂
      · exact binomial_mode_upper_bound hm₂ hp_lo hp_hi hjm
      · unfold binomProbGen
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity
    · have hzero : (∑ vm : Fin m₂ → Bool, if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) = 0 := by
        refine Finset.sum_eq_zero fun vm _ => ?_
        have hnot : ¬ onesCount u + onesCount vm + onesCount ve = K := by omega
        simp only [hnot, ↓reduceIte]
      rw [hzero]; positivity
  calc ∑ u : Fin m₁ → Bool, ∑ x : (Fin m₂ → Bool) × (Fin m₃ → Bool), F (split3Equiv hsum (u, x))
      = ∑ u : Fin m₁ → Bool, ∑ ve : Fin m₃ → Bool, ∑ vm : Fin m₂ → Bool, F (split3Equiv hsum (u, vm, ve)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ u : Fin m₁ → Bool, ∑ ve : Fin m₃ → Bool, ∑ vm : Fin m₂ → Bool,
          (if ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 then
            bernWeight p u * ∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1) else 0) *
          (if ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then
            bernWeight p ve * ∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1)) else 0) *
          (if onesCount u + onesCount vm + onesCount ve = K then bernWeight p vm else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ve _ => Finset.sum_le_sum fun vm _ => hterm u vm ve
    _ ≤ ∑ u : Fin m₁ → Bool, ∑ ve : Fin m₃ → Bool,
          (if ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 then
            bernWeight p u * ∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1) else 0) *
          (if ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then
            bernWeight p ve * ∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1)) else 0) *
          (2 / Real.sqrt (m₂ : ℝ)) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ve _ => ?_
        rw [← Finset.mul_sum]
        have h1 : 0 ≤ (if ∀ t : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u t.1 then
            bernWeight p u * ∏ t ∈ Finset.univ.filter (fun t : Fin m₁ => u t = true), r₁ (fwdDepth S K 0 u t.1) else 0) := by
          split_ifs
          · exact mul_nonneg (bernWeight_nonneg hp0 hp1 u) (Finset.prod_nonneg fun _ _ => hr₁ _)
          · exact le_refl 0
        have h2 : 0 ≤ (if ∀ t : Fin (m₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then
            bernWeight p ve * ∏ t ∈ Finset.univ.filter (fun t : Fin m₃ => ve t = true), r₃ (revDepth S K 0 ve (t.1 + 1)) else 0) := by
          split_ifs
          · exact mul_nonneg (bernWeight_nonneg hp0 hp1 ve) (Finset.prod_nonneg fun _ _ => hr₃ _)
          · exact le_refl 0
        exact mul_le_mul_of_nonneg_left (hmid_le u ve) (mul_nonneg h1 h2)
    _ = (2 / Real.sqrt (m₂ : ℝ)) * fwdSurvSum S K r₁ 0 m₁ * revSurvSum S K r₃ 0 m₃ := by
        unfold fwdSurvSum revSurvSum
        dsimp only [p]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

/-- Helper: express `excursionPot S K w` on `w ∈ RaneyNonpos S K` as `∑_{i : w i = true} 2^{-fwdDepth S K 0 w i.1}`. -/
lemma excursionPot_eq_sum_fwdDepth {S K : ℕ} (hK : 1 ≤ K) (hKS : K < S)
    {w : Fin S → Bool} (hw : w ∈ RaneyNonpos S K) :
    excursionPot S K w =
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => w i = true), (2 : ℝ) ^ (-fwdDepth S K 0 w i.1) := by
  have hS : 0 < S := by omega
  have hmax := maxBinDisc_eq_zero_of_mem_raneyNonpos hS hw
  unfold excursionPot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmax]
  unfold fwdDepth prefDisc28 binDisc
  congr 1; simp; ring

/-- Helper: convert a `RaneyNonpos S K` `bernWeight`-weighted sum bound into a `CompBin S K` cardinality bound! -/
lemma compBin_filter_le_of_raney_bern {S K : ℕ} (hC : Corridor28 S K) (hS16 : 16 ≤ S)
    (P : (Fin S → Bool) → Prop) [DecidablePred P]
    (hP_rot : ∀ b ∈ BinWord S K, ∀ u : Fin S, P (rotBin u b) ↔ P b)
    {B : ℝ}
    (hB : ∑ w ∈ (RaneyNonpos S K).filter P, bernWeight ((K : ℝ) / (S : ℝ)) w ≤ B) :
    (((CompBin S K).filter P).card : ℝ) ≤
      3 * (S : ℝ) * Real.sqrt (S : ℝ) * B * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hKS := corridor28_K_lt_S hC
  have hS : 0 < S := by omega
  let f : (Fin S → Bool) → ℝ := fun b => if P b then 1 else 0
  have hcard_eq : (((CompBin S K).filter P).card : ℝ) = ∑ b ∈ CompBin S K, f b := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => by dsimp only [f]; split_ifs <;> simp
  have hrot : ∀ b ∈ BinWord S K, ∀ u : Fin S, f (rotBin u b) = f b := by
    intro b hb u; dsimp only [f]
    exact ite_zero_congr (hP_rot b hb u) fun _ => rfl
  have h1 := sum_compBin_le_mul_raneyNonpos hC.1 (le_of_lt hKS) f
    (fun b _ => by dsimp only [f]; split_ifs <;> norm_num) hrot
  have hraney_eq : ∑ w ∈ RaneyNonpos S K, f w = (((RaneyNonpos S K).filter P).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => by dsimp only [f]; split_ifs <;> simp
  have hbw_const : ∀ w ∈ (RaneyNonpos S K).filter P,
      bernWeight ((K : ℝ) / (S : ℝ)) w =
        ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hcomp := (mem_compBin_iff hS).mp (mem_raneyNonpos_iff.mp hw.1).1
    unfold bernWeight; rw [hcomp.1]
    have hq : 1 - (K : ℝ) / (S : ℝ) = ((S : ℝ) - (K : ℝ)) / (S : ℝ) := by
      have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
      field_simp [ne_of_gt hSR]
    rw [hq]
  have hsum_bw : (((RaneyNonpos S K).filter P).card : ℝ) *
      (((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K)) ≤ B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hbw_const]
    exact hB
  have hcheb := binomial_mode_chebyshev_lower hS16 hC.1 hKS
  have hchoose_id : (K : ℝ) * (Nat.choose S K : ℝ) = (S : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hN : K * Nat.choose S K = S * Nat.choose (S - 1) (K - 1) := by
      have h := Nat.add_one_mul_choose_eq (S - 1) (K - 1)
      have hS1 : S - 1 + 1 = S := by omega
      have hK1 : K - 1 + 1 = K := by omega
      rw [hS1, hK1] at h; linarith only [h]
    exact_mod_cast hN
  have hpos_bw : 0 < ((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K) := by
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hKSR : (K : ℝ) < (S : ℝ) := by exact_mod_cast hKS
    have hq_pos : 0 < ((S : ℝ) - (K : ℝ)) / (S : ℝ) := div_pos (by linarith only [hKSR]) hSR
    have hp_pos : 0 < (K : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hC.1) hSR
    positivity
  have hcard_raney_le : (((RaneyNonpos S K).filter P).card : ℝ) ≤
      3 * Real.sqrt (S : ℝ) * (Nat.choose S K : ℝ) * B := by
    have hmul : (((RaneyNonpos S K).filter P).card : ℝ) *
          (((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K)) *
          (3 * Real.sqrt (S : ℝ) * (Nat.choose S K : ℝ)) ≤
        B * (3 * Real.sqrt (S : ℝ) * (Nat.choose S K : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_bw (by positivity)
    have hlb : (((RaneyNonpos S K).filter P).card : ℝ) ≤
        (((RaneyNonpos S K).filter P).card : ℝ) *
          (((K : ℝ) / (S : ℝ)) ^ K * (((S : ℝ) - (K : ℝ)) / (S : ℝ)) ^ (S - K)) *
          (3 * Real.sqrt (S : ℝ) * (Nat.choose S K : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hcheb (Nat.cast_nonneg ((RaneyNonpos S K).filter P).card)
      linarith only [h1]
    linarith only [hlb, hmul]
  calc (((CompBin S K).filter P).card : ℝ)
      = ∑ b ∈ CompBin S K, f b := hcard_eq
    _ ≤ (K : ℝ) * (((RaneyNonpos S K).filter P).card : ℝ) := by rwa [hraney_eq] at h1
    _ ≤ (K : ℝ) * (3 * Real.sqrt (S : ℝ) * (Nat.choose S K : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hcard_raney_le (by positivity)
    _ = 3 * ((K : ℝ) * (Nat.choose S K : ℝ)) * Real.sqrt (S : ℝ) * B := by ring
    _ = 3 * (S : ℝ) * Real.sqrt (S : ℝ) * B * (Nat.choose (S - 1) (K - 1) : ℝ) := by
        rw [hchoose_id]; ring

/-- **Pillar 1 Flagship 1A — Zero-Floor Half-Rate `O(ln S)` Exponential Tail (`excursionPot_logS_halfRate_tail`):**
For EVERY `(K, S)` in the Collatz corridor `Corridor28 S K` with `260 ≤ K` and EVERY `T : ℝ`:
`|{b ∈ CompBin S K : excursionPot S K b ≥ T}| ≤ 51000 * Real.log S * exp(-(7/100) * T) * choose (S - 1) (K - 1)`.
ZERO Stirling, ZERO measure theory, ZERO coprimality, ZERO `1/√S` floor! -/
theorem excursionPot_logS_halfRate_tail {S K : ℕ} (hC : Corridor28 S K) (hK260 : 260 ≤ K) (T : ℝ) :
    (((CompBin S K).filter (fun b => T ≤ excursionPot S K b)).card : ℝ) ≤
      51000 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hKS := corridor28_K_lt_S hC
  have hS412 : 412 ≤ S := by rcases hC with ⟨_, hlo, _⟩; omega
  have hSR : (412 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS412
  set L : ℕ := S / 2
  -- Left split `(L, m₂L, m₃L)` and right split `(m₁R, m₂R, S - L)`:
  set m₂L : ℕ := (S - L) / 2
  set m₃L : ℕ := S - L - m₂L
  set m₁R : ℕ := L / 2
  set m₂R : ℕ := L - m₁R
  have hsumL : L + m₂L + m₃L = S := by omega
  have hsumR : m₁R + m₂R + (S - L) = S := by omega
  have hL_ge : 206 ≤ L := by omega
  have hSL_ge : 206 ≤ S - L := by omega
  have hm₂L_ge : 100 ≤ m₂L := by omega
  have hm₃L_ge : 100 ≤ m₃L := by omega
  have hm₁R_ge : 100 ≤ m₁R := by omega
  have hm₂R_ge : 100 ≤ m₂R := by omega
  -- Helper: split `excursionPot S K w` at `L` on `RaneyNonpos S K`:
  have hraney_ind :
      ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b), bernWeight ((K : ℝ) / (S : ℝ)) w ≤
      Real.exp (-(7 / 100 : ℝ) * T) *
        ((∑ w ∈ RaneyNonpos S K, bernWeight ((K : ℝ) / (S : ℝ)) w *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => L + m₂L ≤ i.1 ∧ w i = true), (1 : ℝ))) +
         (∑ w ∈ RaneyNonpos S K, bernWeight ((K : ℝ) / (S : ℝ)) w *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁R ∧ w i = true), (1 : ℝ)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁R + m₂R ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
    have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hKS)
    calc ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b), bernWeight ((K : ℝ) / (S : ℝ)) w
        ≤ ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b),
            Real.exp (-(7 / 100 : ℝ) * T) *
              (bernWeight ((K : ℝ) / (S : ℝ)) w *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => L + m₂L ≤ i.1 ∧ w i = true), (1 : ℝ)) +
               bernWeight ((K : ℝ) / (S : ℝ)) w *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁R ∧ w i = true), (1 : ℝ)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁R + m₂R ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [Finset.mem_filter] at hw
          simp only [Finset.prod_const_one, mul_one]
          have hex := excursionPot_eq_sum_fwdDepth hC.1 hKS hw.1
          -- Partition `excursionPot S K w = E_L + E_R`:
          have hdisj : Disjoint
              (Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true))
              (Finset.univ.filter (fun i : Fin S => L ≤ i.1 ∧ w i = true)) := by
            rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
          have hunion : Finset.univ.filter (fun i : Fin S => w i = true) =
              Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true) ∪
              Finset.univ.filter (fun i : Fin S => L ≤ i.1 ∧ w i = true) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            constructor
            · intro hb; by_cases h : i.1 < L
              · exact Or.inl ⟨h, hb⟩
              · exact Or.inr ⟨by omega, hb⟩
            · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
          rw [hunion, Finset.sum_union hdisj] at hex
          set EL : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true),
              (2 : ℝ) ^ (-fwdDepth S K 0 w i.1)
          set ER : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin S => L ≤ i.1 ∧ w i = true),
              (2 : ℝ) ^ (-fwdDepth S K 0 w i.1)
          have hprodL :
              (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) =
              Real.exp ((7 / 50 : ℝ) * EL) := by
            unfold expWeight28; rw [← Real.exp_sum, ← Finset.mul_sum]
          have hprodR :
              (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁R + m₂R ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) =
              Real.exp ((7 / 50 : ℝ) * ER) := by
            have hidx : m₁R + m₂R = L := by omega
            simp_rw [hidx]; unfold expWeight28; rw [← Real.exp_sum, ← Finset.mul_sum]
          rw [hprodL, hprodR]
          have h1_le : 1 ≤ Real.exp (-(7 / 100 : ℝ) * T) * (Real.exp ((7 / 50 : ℝ) * EL) + Real.exp ((7 / 50 : ℝ) * ER)) := by
            have hT : T ≤ EL + ER := by linarith only [hw.2, hex]
            by_cases hLhalf : T / 2 ≤ EL
            · have h1 : 1 ≤ Real.exp (-(7 / 100 : ℝ) * T) * Real.exp ((7 / 50 : ℝ) * EL) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hLhalf])
              have h2 : 0 ≤ Real.exp (-(7 / 100 : ℝ) * T) * Real.exp ((7 / 50 : ℝ) * ER) := by positivity
              linarith only [h1, h2]
            · have hRhalf : T / 2 ≤ ER := by linarith only [hT, hLhalf]
              have h1 : 1 ≤ Real.exp (-(7 / 100 : ℝ) * T) * Real.exp ((7 / 50 : ℝ) * ER) := by
                rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [hRhalf])
              have h2 : 0 ≤ Real.exp (-(7 / 100 : ℝ) * T) * Real.exp ((7 / 50 : ℝ) * EL) := by positivity
              linarith only [h1, h2]
          have hbw_nn := bernWeight_nonneg hp0 hp1 w
          have hmul := mul_le_mul_of_nonneg_left h1_le hbw_nn
          linarith only [hmul]
      _ ≤ ∑ w ∈ RaneyNonpos S K,
            Real.exp (-(7 / 100 : ℝ) * T) *
              (bernWeight ((K : ℝ) / (S : ℝ)) w *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => L + m₂L ≤ i.1 ∧ w i = true), (1 : ℝ)) +
               bernWeight ((K : ℝ) / (S : ℝ)) w *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁R ∧ w i = true), (1 : ℝ)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁R + m₂R ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
            mul_nonneg (le_of_lt (Real.exp_pos _)) (add_nonneg
              (mul_nonneg (mul_nonneg (bernWeight_nonneg hp0 hp1 w) (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _))
                (Finset.prod_nonneg fun _ _ => by norm_num))
              (mul_nonneg (mul_nonneg (bernWeight_nonneg hp0 hp1 w) (Finset.prod_nonneg fun _ _ => by norm_num))
                (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _)))
  -- Apply `raneyNonpos_split3_bound` to BOTH terms!
  have hleft_bd := raneyNonpos_split3_bound hC hsumL (by omega) expWeight28 (fun _ => 1)
    expWeight28_nonneg (fun _ => by norm_num)
  have hright_bd := raneyNonpos_split3_bound hC hsumR (by omega) (fun _ => 1) expWeight28
    (fun _ => by norm_num) expWeight28_nonneg
  have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by linarith only [hSR])
  -- Helper: `1 / (√a * √b * √c) ≤ 6 / (S * √S)` whenever `49/100 * S ≤ a`, `24/100 * S ≤ b`, `24/100 * S ≤ c`:
  have hprod_sqrt : ∀ (a b c : ℕ),
      (49 / 100 : ℝ) * (S : ℝ) ≤ (a : ℝ) →
      (24 / 100 : ℝ) * (S : ℝ) ≤ (b : ℝ) →
      (24 / 100 : ℝ) * (S : ℝ) ≤ (c : ℝ) →
      1 / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (c : ℝ)) ≤ 6 / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    intro a b c ha hb hc
    have hden_pos : 0 < Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (c : ℝ) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith only [ha, hSR]))
        (Real.sqrt_pos.mpr (by linarith only [hb, hSR]))) (Real.sqrt_pos.mpr (by linarith only [hc, hSR]))
    have hS3_pos : 0 < (S : ℝ) * Real.sqrt (S : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    rw [div_le_div_iff₀ hden_pos hS3_pos, one_mul]
    have hsq_le : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤ (6 * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (c : ℝ))) ^ 2 := by
      have hLHS_sq : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hRHS_sq : (6 * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) * Real.sqrt (c : ℝ))) ^ 2 =
          36 * ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]; ring
      rw [hLHS_sq, hRHS_sq]
      have hab : ((49 / 100 : ℝ) * (S : ℝ)) * ((24 / 100 : ℝ) * (S : ℝ)) ≤ (a : ℝ) * (b : ℝ) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have habc : (((49 / 100 : ℝ) * (S : ℝ)) * ((24 / 100 : ℝ) * (S : ℝ))) * ((24 / 100 : ℝ) * (S : ℝ)) ≤
          ((a : ℝ) * (b : ℝ)) * (c : ℝ) :=
        mul_le_mul hab hc (by positivity) (by positivity)
      have h36 : (S : ℝ) ^ 3 ≤ 36 * ((((49 / 100 : ℝ) * (S : ℝ)) * ((24 / 100 : ℝ) * (S : ℝ))) * ((24 / 100 : ℝ) * (S : ℝ))) := by
        have : (1 : ℝ) ≤ 36 * ((49 / 100 : ℝ) * (24 / 100 : ℝ) * (24 / 100 : ℝ)) := by norm_num
        have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ (S : ℝ) ^ 3 by positivity)
        linarith only [hmul]
      linarith only [h36, habc]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hleft_val :
      (2 / Real.sqrt (m₂L : ℝ)) * fwdSurvSum S K expWeight28 0 L * revSurvSum S K (fun _ => 1) 0 m₃L ≤
      4536 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    have h1 := fwd_survival_exp_le hC (by omega : 16 ≤ L)
    have h2 := rev_survival_zero_le_3 hC hm₃L_ge
    have hlogL : Real.sqrt (Real.log (L : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show L ≤ S by omega)))
    have hlog3 : Real.sqrt (Real.log (m₃L : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show m₃L ≤ S by omega)))
    have hf_nn : 0 ≤ fwdSurvSum S K expWeight28 0 L := by
      unfold fwdSurvSum; refine Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (bernWeight_nonneg (by positivity) (by rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hKS)) v)
          (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _)
      · exact le_refl 0
    have hr_nn : 0 ≤ revSurvSum S K (fun _ => 1) 0 m₃L := by
      unfold revSurvSum; refine Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (bernWeight_nonneg (by positivity) (by rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hKS)) v)
          (Finset.prod_nonneg fun _ _ => by norm_num)
      · exact le_refl 0
    have h1' : fwdSurvSum S K expWeight28 0 L ≤ 126 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (L : ℝ) :=
      le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL (by norm_num)) (Real.sqrt_nonneg _))
    have h2' : revSurvSum S K (fun _ => 1) 0 m₃L ≤ 3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₃L : ℝ) :=
      le_trans h2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) (Real.sqrt_nonneg _))
    have hmul1 : (2 / Real.sqrt (m₂L : ℝ)) * fwdSurvSum S K expWeight28 0 L * revSurvSum S K (fun _ => 1) 0 m₃L ≤
        (2 / Real.sqrt (m₂L : ℝ)) * (126 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (L : ℝ)) *
          (3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₃L : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1' (by positivity)) h2' hr_nn (by positivity)
    have hrew : (2 / Real.sqrt (m₂L : ℝ)) * (126 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (L : ℝ)) *
          (3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₃L : ℝ)) =
        756 * Real.log (S : ℝ) * (1 / (Real.sqrt (L : ℝ) * Real.sqrt (m₂L : ℝ) * Real.sqrt (m₃L : ℝ))) := by
      have hsq : Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ)) = Real.log (S : ℝ) :=
        Real.mul_self_sqrt hlogS_nn
      calc _ = 756 * (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ))) *
              (1 / (Real.sqrt (L : ℝ) * Real.sqrt (m₂L : ℝ) * Real.sqrt (m₃L : ℝ))) := by ring
        _ = _ := by rw [hsq]
    have hsq6 := hprod_sqrt L m₂L m₃L
      (by have : 49 * S ≤ 100 * L := by omega
          have hR : (49 : ℝ) * (S : ℝ) ≤ 100 * (L : ℝ) := by exact_mod_cast this
          linarith only [hR])
      (by have : 24 * S ≤ 100 * m₂L := by omega
          have hR : (24 : ℝ) * (S : ℝ) ≤ 100 * (m₂L : ℝ) := by exact_mod_cast this
          linarith only [hR])
      (by have : 24 * S ≤ 100 * m₃L := by omega
          have hR : (24 : ℝ) * (S : ℝ) ≤ 100 * (m₃L : ℝ) := by exact_mod_cast this
          linarith only [hR])
    calc _ ≤ 756 * Real.log (S : ℝ) * (1 / (Real.sqrt (L : ℝ) * Real.sqrt (m₂L : ℝ) * Real.sqrt (m₃L : ℝ))) := by
          linarith only [hmul1, hrew]
      _ ≤ 756 * Real.log (S : ℝ) * (6 / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq6 (by positivity)
      _ = 4536 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
  have hright_val :
      (2 / Real.sqrt (m₂R : ℝ)) * fwdSurvSum S K (fun _ => 1) 0 m₁R * revSurvSum S K expWeight28 0 (S - L) ≤
      12348 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    have h1 := fwd_survival_zero_le_3 hC hm₁R_ge
    have h2 := rev_survival_exp_le hC (by omega : 16 ≤ S - L)
    have hlog1 : Real.sqrt (Real.log (m₁R : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show m₁R ≤ S by omega)))
    have hlogR : Real.sqrt (Real.log ((S - L : ℕ) : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show S - L ≤ S by omega)))
    have hr_nn : 0 ≤ revSurvSum S K expWeight28 0 (S - L) := by
      unfold revSurvSum; refine Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (bernWeight_nonneg (by positivity) (by rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hKS)) v)
          (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _)
      · exact le_refl 0
    have h1' : fwdSurvSum S K (fun _ => 1) 0 m₁R ≤ 3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁R : ℝ) :=
      le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) (Real.sqrt_nonneg _))
    have h2' : revSurvSum S K expWeight28 0 (S - L) ≤ 343 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt ((S - L : ℕ) : ℝ) :=
      le_trans h2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogR (by norm_num)) (Real.sqrt_nonneg _))
    have hmul1 : (2 / Real.sqrt (m₂R : ℝ)) * fwdSurvSum S K (fun _ => 1) 0 m₁R * revSurvSum S K expWeight28 0 (S - L) ≤
        (2 / Real.sqrt (m₂R : ℝ)) * (3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁R : ℝ)) *
          (343 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt ((S - L : ℕ) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1' (by positivity)) h2' hr_nn (by positivity)
    have hrew : (2 / Real.sqrt (m₂R : ℝ)) * (3 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁R : ℝ)) *
          (343 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt ((S - L : ℕ) : ℝ)) =
        2058 * Real.log (S : ℝ) * (1 / (Real.sqrt ((S - L : ℕ) : ℝ) * Real.sqrt (m₁R : ℝ) * Real.sqrt (m₂R : ℝ))) := by
      have hsq : Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ)) = Real.log (S : ℝ) :=
        Real.mul_self_sqrt hlogS_nn
      calc _ = 2058 * (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ))) *
              (1 / (Real.sqrt ((S - L : ℕ) : ℝ) * Real.sqrt (m₁R : ℝ) * Real.sqrt (m₂R : ℝ))) := by ring
        _ = _ := by rw [hsq]
    have hsq6 := hprod_sqrt (S - L) m₁R m₂R
      (by have : 49 * S ≤ 100 * (S - L) := by omega
          have hR : (49 : ℝ) * (S : ℝ) ≤ 100 * ((S - L : ℕ) : ℝ) := by exact_mod_cast this
          linarith only [hR])
      (by have : 24 * S ≤ 100 * m₁R := by omega
          have hR : (24 : ℝ) * (S : ℝ) ≤ 100 * (m₁R : ℝ) := by exact_mod_cast this
          linarith only [hR])
      (by have : 24 * S ≤ 100 * m₂R := by omega
          have hR : (24 : ℝ) * (S : ℝ) ≤ 100 * (m₂R : ℝ) := by exact_mod_cast this
          linarith only [hR])
    calc _ ≤ 2058 * Real.log (S : ℝ) * (1 / (Real.sqrt ((S - L : ℕ) : ℝ) * Real.sqrt (m₁R : ℝ) * Real.sqrt (m₂R : ℝ))) := by
          linarith only [hmul1, hrew]
      _ ≤ 2058 * Real.log (S : ℝ) * (6 / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq6 (by positivity)
      _ = 12348 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
  have hB : ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b), bernWeight ((K : ℝ) / (S : ℝ)) w ≤
      16884 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    have hsum_le :
        (∑ w ∈ RaneyNonpos S K, bernWeight ((K : ℝ) / (S : ℝ)) w *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => L + m₂L ≤ i.1 ∧ w i = true), (1 : ℝ))) +
        (∑ w ∈ RaneyNonpos S K, bernWeight ((K : ℝ) / (S : ℝ)) w *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁R ∧ w i = true), (1 : ℝ)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁R + m₂R ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1))) ≤
        16884 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
      have h1 := le_trans hleft_bd hleft_val
      have h2 := le_trans hright_bd hright_val
      exact le_trans (add_le_add h1 h2) (le_of_eq (by ring))
    calc _ ≤ Real.exp (-(7 / 100 : ℝ) * T) * (16884 * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
          le_trans hraney_ind (mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.exp_pos _)))
      _ = 16884 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
  have hcomp := compBin_filter_le_of_raney_bern hC (by omega)
    (fun b => T ≤ excursionPot S K b)
    (fun b hb u => by rw [excursionPot_rotBin (show 0 < S by omega) (mem_binWord_iff.mp hb) u]) hB
  have hS3_pos : 0 < (S : ℝ) * Real.sqrt (S : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hcancel :
      3 * (S : ℝ) * Real.sqrt (S : ℝ) *
        (16884 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
        (Nat.choose (S - 1) (K - 1) : ℝ) =
      50652 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    field_simp [ne_of_gt hS3_pos]; ring
  rw [hcancel] at hcomp
  have hnn : 0 ≤ Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    positivity
  linarith only [hcomp, hnn]

/-- **Helper for Full-Rate Case 2 (Suffix 3-Segment Bound from arbitrary `0 ≤ x₀ < H_mid`):** -/
private lemma raney_suffix_zero_bound {S K r : ℕ} (hC : Corridor28 S K)
    (hr : 900000 ≤ r) (hrS : r ≤ S) (r_ones : ℕ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    (∑ v ∈ (Finset.univ : Finset (Fin r → Bool)).filter
        (fun v => onesCount v = r_ones ∧ ∀ s : Fin (r + 1), 0 ≤ fwdDepth S K x₀ v s.1 ∧
          ∀ s : Fin (r + 1), 0 ≤ revDepth S K 0 (revWordEquiv r v) s.1),
      bernWeight ((K : ℝ) / (S : ℝ)) v) ≤
      (43 * (x₀ + 1) * Real.log (S : ℝ)) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
  have hKS := corridor28_K_lt_S hC
  have hpar := corridor28_params hC
  rcases hpar with ⟨hp_lo, hp_hi, _, _, _, _, _⟩
  set p : ℝ := (K : ℝ) / (S : ℝ)
  change (1000 / 1585 : ℝ) ≤ p at hp_lo
  change p ≤ (1000 / 1584 : ℝ) at hp_hi
  have hp0 : 0 ≤ p := by linarith only [hp_lo]
  have hp1 : p ≤ 1 := by linarith only [hp_hi]
  set r₁ : ℕ := r / 3
  set r₃ : ℕ := r / 3
  set r₂ : ℕ := r - r₁ - r₃
  have hsum : r₁ + r₂ + r₃ = r := by omega
  have hr₁_ge : 300000 ≤ r₁ := by omega
  have hr₂_ge : 16 ≤ r₂ := by omega
  have hr₃_ge : 300000 ≤ r₃ := by omega
  let G : (Fin r → Bool) → ℝ := fun v =>
    if onesCount v = r_ones ∧ (∀ s : Fin (r + 1), 0 ≤ fwdDepth S K x₀ v s.1) ∧
       (∀ s : Fin (r + 1), 0 ≤ revDepth S K 0 (revWordEquiv r v) s.1) then bernWeight p v else 0
  have hLHS :
      (∑ v ∈ (Finset.univ : Finset (Fin r → Bool)).filter
        (fun v => onesCount v = r_ones ∧ ∀ s : Fin (r + 1), 0 ≤ fwdDepth S K x₀ v s.1 ∧
          ∀ s : Fin (r + 1), 0 ≤ revDepth S K 0 (revWordEquiv r v) s.1), bernWeight p v) =
      ∑ v : Fin r → Bool, G v := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => ?_
    refine ite_zero_congr ⟨fun ⟨h1, h2⟩ => ⟨h1, fun s => (h2 s).1, (h2 ⟨0, Nat.zero_lt_succ r⟩).2⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, fun s => ⟨h2 s, h3⟩⟩⟩ fun _ => rfl
  rw [hLHS, ← Equiv.sum_comp (split3Equiv hsum), Fintype.sum_prod_type]
  have hterm : ∀ (u : Fin r₁ → Bool) (vm : Fin r₂ → Bool) (ve : Fin r₃ → Bool),
      G (split3Equiv hsum (u, vm, ve)) ≤
      (if ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 then bernWeight p u else 0) *
      (if ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then bernWeight p ve else 0) *
      (if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) := by
    intro u vm ve
    dsimp only [G]
    by_cases hv : onesCount (split3Equiv hsum (u, vm, ve)) = r_ones ∧
        (∀ s : Fin (r + 1), 0 ≤ fwdDepth S K x₀ (split3Equiv hsum (u, vm, ve)) s.1) ∧
        (∀ s : Fin (r + 1), 0 ≤ revDepth S K 0 (revWordEquiv r (split3Equiv hsum (u, vm, ve))) s.1)
    · have hones_ok : onesCount u + onesCount vm + onesCount ve = r_ones := by
        rw [← onesCount_split3 hsum u vm ve]; exact hv.1
      have hu_ok : ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 := by
        intro t
        rw [← fwdDepth_split3_left hsum u vm ve x₀ (Nat.lt_succ_iff.mp t.2)]
        exact hv.2.1 ⟨t.1, by omega⟩
      have hve_ok : ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 := by
        intro t
        have hrev_eq : onesBefore (revWordEquiv r (split3Equiv hsum (u, vm, ve))) t.1 = onesBefore ve t.1 := by
          unfold onesBefore
          refine Finset.card_bij (fun i hi => ⟨i.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have hbit : revWordEquiv r (split3Equiv hsum (u, vm, ve)) i = ve ⟨i.1, by omega⟩ := by
              rw [split3Equiv_apply]
              change append2Equiv hsum (append2Equiv (rfl : r₁ + r₂ = r₁ + r₂) (u, vm), revWordEquiv r₃ ve)
                ⟨r - 1 - i.1, _⟩ = ve ⟨i.1, by omega⟩
              have hnot : ¬ r - 1 - i.1 < r₁ + r₂ := by omega
              simp only [append2Equiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte, revWordEquiv]
              congr 1; apply Fin.ext; dsimp; omega
            rw [← hbit]; exact hi
          · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hj.1, ?_⟩
            rw [split3Equiv_apply]
            change append2Equiv hsum (append2Equiv (rfl : r₁ + r₂ = r₁ + r₂) (u, vm), revWordEquiv r₃ ve)
              ⟨r - 1 - j.1, _⟩ = true
            have hnot : ¬ r - 1 - j.1 < r₁ + r₂ := by omega
            simp only [append2Equiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte, revWordEquiv]
            convert hj.2 using 2; apply Fin.ext; dsimp; omega
        have h3 := hv.2.2 ⟨t.1, by omega⟩
        unfold revDepth prefDisc28 at h3 ⊢
        rwa [hrev_eq] at h3
      simp only [hv, hu_ok, hve_ok, hones_ok, forall_const, and_self, ↓reduceIte]
      rw [bernWeight_split3 hsum]; exact le_of_eq (by ring)
    · simp only [hv, ↓reduceIte]
      have h1 : 0 ≤ (if ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 then bernWeight p u else 0) := by
        split_ifs
        · exact bernWeight_nonneg hp0 hp1 u
        · exact le_refl 0
      have h2 : 0 ≤ (if ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then bernWeight p ve else 0) := by
        split_ifs
        · exact bernWeight_nonneg hp0 hp1 ve
        · exact le_refl 0
      have h3 : 0 ≤ (if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) := by
        split_ifs
        · exact bernWeight_nonneg hp0 hp1 vm
        · exact le_refl 0
      exact mul_nonneg (mul_nonneg h1 h2) h3
  have hmid_le : ∀ (u : Fin r₁ → Bool) (ve : Fin r₃ → Bool),
      (∑ vm : Fin r₂ → Bool, if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) ≤
        2 / Real.sqrt (r₂ : ℝ) := by
    intro u ve
    by_cases hle : onesCount u + onesCount ve ≤ r_ones
    · set j : ℕ := r_ones - (onesCount u + onesCount ve)
      have heq : (∑ vm : Fin r₂ → Bool, if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) =
          ∑ vm ∈ Finset.univ.filter (fun vm : Fin r₂ → Bool => onesCount vm = j), bernWeight p vm := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun vm _ => ite_zero_congr ⟨fun h => by omega, fun h => by omega⟩ fun _ => rfl
      rw [heq, sum_bernWeight_onesCount_eq]
      by_cases hjm : j ≤ r₂
      · exact binomial_mode_upper_bound hr₂_ge hp_lo hp_hi hjm
      · unfold binomProbGen; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity
    · have hzero : (∑ vm : Fin r₂ → Bool, if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) = 0 := by
        refine Finset.sum_eq_zero fun vm _ => ?_
        have hnot : ¬ onesCount u + onesCount vm + onesCount ve = r_ones := by omega
        simp only [hnot, ↓reduceIte]
      rw [hzero]; positivity
  have hfac :
      (∑ u : Fin r₁ → Bool, ∑ x : (Fin r₂ → Bool) × (Fin r₃ → Bool), G (split3Equiv hsum (u, x))) ≤
      (2 / Real.sqrt (r₂ : ℝ)) * fwdSurvSum S K (fun _ => 1) x₀ r₁ * revSurvSum S K (fun _ => 1) 0 r₃ := by
    calc ∑ u : Fin r₁ → Bool, ∑ x : (Fin r₂ → Bool) × (Fin r₃ → Bool), G (split3Equiv hsum (u, x))
        = ∑ u : Fin r₁ → Bool, ∑ ve : Fin r₃ → Bool, ∑ vm : Fin r₂ → Bool, G (split3Equiv hsum (u, vm, ve)) := by
          refine Finset.sum_congr rfl fun u _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ ≤ ∑ u : Fin r₁ → Bool, ∑ ve : Fin r₃ → Bool, ∑ vm : Fin r₂ → Bool,
            (if ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 then bernWeight p u else 0) *
            (if ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then bernWeight p ve else 0) *
            (if onesCount u + onesCount vm + onesCount ve = r_ones then bernWeight p vm else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ve _ => Finset.sum_le_sum fun vm _ => hterm u vm ve
      _ ≤ ∑ u : Fin r₁ → Bool, ∑ ve : Fin r₃ → Bool,
            (if ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 then bernWeight p u else 0) *
            (if ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then bernWeight p ve else 0) *
            (2 / Real.sqrt (r₂ : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun ve _ => ?_
          rw [← Finset.mul_sum]
          have h1 : 0 ≤ (if ∀ t : Fin (r₁ + 1), 0 ≤ fwdDepth S K x₀ u t.1 then bernWeight p u else 0) := by
            split_ifs
            · exact bernWeight_nonneg hp0 hp1 u
            · exact le_refl 0
          have h2 : 0 ≤ (if ∀ t : Fin (r₃ + 1), 0 ≤ revDepth S K 0 ve t.1 then bernWeight p ve else 0) := by
            split_ifs
            · exact bernWeight_nonneg hp0 hp1 ve
            · exact le_refl 0
          exact mul_le_mul_of_nonneg_left (hmid_le u ve) (mul_nonneg h1 h2)
      _ = (2 / Real.sqrt (r₂ : ℝ)) * fwdSurvSum S K (fun _ => 1) x₀ r₁ * revSurvSum S K (fun _ => 1) 0 r₃ := by
          unfold fwdSurvSum revSurvSum
          dsimp only [p]
          simp only [Finset.prod_const_one, mul_one]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h1 := fwd_survival_zero_le_2_x0 hC hr₁_ge hx₀
  have h2 := rev_survival_zero_le_2 hC hr₃_ge
  have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ S by omega))
  have hlog1 : Real.sqrt (Real.log (r₁ : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show r₁ ≤ S by omega)))
  have hlog3 : Real.sqrt (Real.log (r₃ : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show r₃ ≤ S by omega)))
  have hr_nn : 0 ≤ revSurvSum S K (fun _ => 1) 0 r₃ := by
    unfold revSurvSum; refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (by simp)
    · exact le_refl 0
  have h1' : fwdSurvSum S K (fun _ => 1) x₀ r₁ ≤ 2 * (x₀ + 1) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (r₁ : ℝ) :=
    le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by linarith only [hx₀])) (Real.sqrt_nonneg _))
  have h2' : revSurvSum S K (fun _ => 1) 0 r₃ ≤ 2 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (r₃ : ℝ) :=
    le_trans h2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) (Real.sqrt_nonneg _))
  have hmul : (2 / Real.sqrt (r₂ : ℝ)) * fwdSurvSum S K (fun _ => 1) x₀ r₁ * revSurvSum S K (fun _ => 1) 0 r₃ ≤
      8 * (x₀ + 1) * Real.log (S : ℝ) * (1 / (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left h1' (show 0 ≤ 2 / Real.sqrt (r₂ : ℝ) by positivity)) h2' hr_nn (by positivity)
    have hsq : Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ)) = Real.log (S : ℝ) :=
      Real.mul_self_sqrt hlogS_nn
    have hrew : (2 / Real.sqrt (r₂ : ℝ)) * (2 * (x₀ + 1) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (r₁ : ℝ)) *
          (2 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (r₃ : ℝ)) =
        8 * (x₀ + 1) * Real.log (S : ℝ) * (1 / (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) := by
      calc _ = 8 * (x₀ + 1) * (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ))) *
              (1 / (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) := by ring
        _ = _ := by rw [hsq]
    exact le_trans hstep (le_of_eq hrew)
  -- `r₁, r₂, r₃ ≥ (33/100) * r`, so `1 / (√r₁ √r₂ √r₃) ≤ 6 / (r √r)` (`6^2 * 0.33^3 = 1.29 > 1`)!
  have hsqrt_r : 1 / (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ)) ≤
      (53 / 10 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    have hrR : (900000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hden_pos : 0 < Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
        (Real.sqrt_pos.mpr (by positivity))
    have hr3_pos : 0 < (r : ℝ) * Real.sqrt (r : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
    rw [div_le_div_iff₀ hden_pos hr3_pos, one_mul]
    have ha : (33 / 100 : ℝ) * (r : ℝ) ≤ (r₁ : ℝ) := by
      have : 33 * r ≤ 100 * r₁ := by omega
      have hR : (33 : ℝ) * (r : ℝ) ≤ 100 * (r₁ : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hb : (33 / 100 : ℝ) * (r : ℝ) ≤ (r₂ : ℝ) := by
      have : 33 * r ≤ 100 * r₂ := by omega
      have hR : (33 : ℝ) * (r : ℝ) ≤ 100 * (r₂ : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hc : (33 / 100 : ℝ) * (r : ℝ) ≤ (r₃ : ℝ) := by
      have : 33 * r ≤ 100 * r₃ := by omega
      have hR : (33 : ℝ) * (r : ℝ) ≤ 100 * (r₃ : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hsq_le : ((r : ℝ) * Real.sqrt (r : ℝ)) ^ 2 ≤
        ((53 / 10 : ℝ) * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) ^ 2 := by
      have hL : ((r : ℝ) * Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hR : ((53 / 10 : ℝ) * (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) ^ 2 =
          (2809 / 100 : ℝ) * ((r₁ : ℝ) * (r₂ : ℝ) * (r₃ : ℝ)) := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hL, hR]
      have hab : ((33 / 100 : ℝ) * (r : ℝ)) * ((33 / 100 : ℝ) * (r : ℝ)) ≤ (r₁ : ℝ) * (r₂ : ℝ) :=
        mul_le_mul ha hb (by positivity) (by positivity)
      have habc : (((33 / 100 : ℝ) * (r : ℝ)) * ((33 / 100 : ℝ) * (r : ℝ))) * ((33 / 100 : ℝ) * (r : ℝ)) ≤
          ((r₁ : ℝ) * (r₂ : ℝ)) * (r₃ : ℝ) :=
        mul_le_mul hab hc (by positivity) (by positivity)
      have h28 : (r : ℝ) ^ 3 ≤ (2809 / 100 : ℝ) * ((((33 / 100 : ℝ) * (r : ℝ)) * ((33 / 100 : ℝ) * (r : ℝ))) * ((33 / 100 : ℝ) * (r : ℝ))) := by
        have : (1 : ℝ) ≤ (2809 / 100 : ℝ) * ((33 / 100 : ℝ) * (33 / 100 : ℝ) * (33 / 100 : ℝ)) := by norm_num
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (r : ℝ) ^ 3 by positivity)
        linarith only [this]
      linarith only [h28, habc]
    exact le_of_sq_le_sq hsq_le (by positivity)
  calc _ ≤ 8 * (x₀ + 1) * Real.log (S : ℝ) * (1 / (Real.sqrt (r₁ : ℝ) * Real.sqrt (r₂ : ℝ) * Real.sqrt (r₃ : ℝ))) :=
        le_trans hfac hmul
    _ ≤ 8 * (x₀ + 1) * Real.log (S : ℝ) * ((53 / 10 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
    _ ≤ (43 * (x₀ + 1) * Real.log (S : ℝ)) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
        have hrew : 8 * (x₀ + 1) * Real.log (S : ℝ) * ((53 / 10 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) =
            ((424 / 10 : ℝ) * (x₀ + 1) * Real.log (S : ℝ)) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by
          have hnn : 0 ≤ (x₀ + 1) * Real.log (S : ℝ) := by positivity
          linarith only [hnn]) (by positivity)

/-- **Pillar 1 Flagship 1B — Full-Rate `O(ln S)` Exponential Tail (`excursionPot_logS_fullRate_tail`):**
For EVERY `(K, S)` in `Corridor28 S K` with `3000000 ≤ S`, EVERY `H_mid : ℕ` with `S ≤ 2 ^ H_mid`,
and EVERY `T : ℝ`:
`|{b ∈ CompBin S K : excursionPot S K b ≥ T}|`
`≤ (1600000 * Real.log S * exp(-(7/50) * T) + 2470 * (H_mid + 1) * Real.log S * √(Real.log S) / √S) * choose (S - 1) (K - 1)`. -/
theorem excursionPot_logS_fullRate_tail {S K H_mid : ℕ} (hC : Corridor28 S K)
    (hS3M : 3000000 ≤ S) (hHmid : S ≤ 2 ^ H_mid) (T : ℝ) :
    (((CompBin S K).filter (fun b => T ≤ excursionPot S K b)).card : ℝ) ≤
      (1600000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) +
        2470 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ)) *
      (Nat.choose (S - 1) (K - 1) : ℝ) := by
  have hKS := corridor28_K_lt_S hC
  have hS : 0 < S := by omega
  have hSR : (3000000 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS3M
  have hlogS_nn : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by linarith only [hSR])
  have hp0 : (0 : ℝ) ≤ (K : ℝ) / (S : ℝ) := by positivity
  have hp1 : (K : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (le_of_lt hKS)
  set p : ℝ := (K : ℝ) / (S : ℝ)
  set m₁ : ℕ := S / 3
  set m₃ : ℕ := S / 3
  set m₂ : ℕ := S - m₁ - m₃
  have hsum : m₁ + m₂ + m₃ = S := by omega
  have hm₁_ge : 1000000 ≤ m₁ := by omega
  have hm₂_ge : 1000000 ≤ m₂ := by omega
  have hm₃_ge : 1000000 ≤ m₃ := by omega
  -- Split `RaneyNonpos S K ∩ {T ≤ excursionPot}` into Case 1 (deep middle) and Case 2 (dips `< H_mid`).
  let DeepMid : (Fin S → Bool) → Prop := fun w =>
    ∀ t : Fin S, m₁ ≤ t.1 → t.1 < m₁ + m₂ → (H_mid : ℝ) ≤ fwdDepth S K 0 w t.1
  have hpart :
      ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b), bernWeight p w =
      (∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter DeepMid, bernWeight p w) +
      (∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter (fun w => ¬ DeepMid w), bernWeight p w) :=
    (Finset.sum_filter_add_sum_filter_not _ DeepMid _).symm
  -- === CASE 1: Deep middle (`E_mid ≤ 1`, so `E_left + E_right ≥ T - 1`) ===
  have hcase1 :
      ∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter DeepMid, bernWeight p w ≤
      (530000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T)) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
    have hstep1 :
        ∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter DeepMid, bernWeight p w ≤
        (11503 / 10000 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
          ∑ w ∈ RaneyNonpos S K, bernWeight p w *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter DeepMid,
              (11503 / 10000 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
                (bernWeight p w *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1))) := by
            refine Finset.sum_le_sum fun w hw => ?_
            simp only [Finset.mem_filter] at hw
            have hex := excursionPot_eq_sum_fwdDepth hC.1 hKS hw.1.1
            -- Partition `Finset.univ.filter (w i = true)` into `< m₁`, `[m₁, m₁+m₂)`, `≥ m₁+m₂`:
            have hd1 : Disjoint
                (Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true))
                (Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true)) := by
              rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
            have hd2 : Disjoint
                (Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true) ∪
                 Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true))
                (Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true)) := by
              rw [Finset.disjoint_union_left]; constructor <;>
                (rw [Finset.disjoint_filter]; intro i _ h1 h2; omega)
            have hun : Finset.univ.filter (fun i : Fin S => w i = true) =
                (Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true) ∪
                 Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true)) ∪
                Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
              constructor
              · intro hb
                by_cases h1 : i.1 < m₁
                · exact Or.inl (Or.inl ⟨h1, hb⟩)
                · by_cases h2 : i.1 < m₁ + m₂
                  · exact Or.inl (Or.inr ⟨by omega, h2, hb⟩)
                  · exact Or.inr ⟨by omega, hb⟩
              · rintro ((⟨_, hb⟩ | ⟨_, _, hb⟩) | ⟨_, hb⟩) <;> exact hb
            rw [hun, Finset.sum_union hd2, Finset.sum_union hd1] at hex
            set EL := ∑ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), (2 : ℝ) ^ (-fwdDepth S K 0 w i.1)
            set EM := ∑ i ∈ Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true),
                (2 : ℝ) ^ (-fwdDepth S K 0 w i.1)
            set ER := ∑ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), (2 : ℝ) ^ (-fwdDepth S K 0 w i.1)
            have hEM_le : EM ≤ 1 := by
              have hterm_le : ∀ i ∈ Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true),
                  (2 : ℝ) ^ (-fwdDepth S K 0 w i.1) ≤ 1 / (S : ℝ) := by
                intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hdep := hw.2 i hi.1 hi.2.1
                have h1 : (2 : ℝ) ^ (-fwdDepth S K 0 w i.1) ≤ (2 : ℝ) ^ (-(H_mid : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hdep])
                have h2 : (2 : ℝ) ^ (-(H_mid : ℝ)) = 1 / (2 : ℝ) ^ H_mid := by
                  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_eq_one_div]
                rw [h2] at h1
                have hH_R : (S : ℝ) ≤ (2 : ℝ) ^ H_mid := by exact_mod_cast hHmid
                exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hH_R)
              calc EM ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true), (1 / (S : ℝ)) :=
                    Finset.sum_le_sum hterm_le
                _ = ((Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true)).card : ℝ) * (1 / (S : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (S : ℝ) * (1 / (S : ℝ)) := by
                    have hcard : (Finset.univ.filter (fun i : Fin S => m₁ ≤ i.1 ∧ i.1 < m₁ + m₂ ∧ w i = true)).card ≤ S := by
                      calc _ ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_filter_le _ _
                        _ = S := by simp
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
                _ = 1 := by field_simp [ne_of_gt (show (0 : ℝ) < (S : ℝ) by positivity)]
            have hprodL :
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) =
                Real.exp ((7 / 50 : ℝ) * EL) := by unfold expWeight28; rw [← Real.exp_sum, ← Finset.mul_sum]
            have hprodR :
                (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) =
                Real.exp ((7 / 50 : ℝ) * ER) := by unfold expWeight28; rw [← Real.exp_sum, ← Finset.mul_sum]
            rw [hprodL, hprodR]
            have h1_le : 1 ≤ (11503 / 10000 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
                (Real.exp ((7 / 50 : ℝ) * EL) * Real.exp ((7 / 50 : ℝ) * ER)) := by
              have hT : T - 1 ≤ EL + ER := by linarith only [hw.1.2, hex, hEM_le]
              have hexp1 : Real.exp (7 / 50 : ℝ) ≤ 11503 / 10000 := exp_le_11503 (le_refl _)
              have hprod_ge : 1 ≤ Real.exp (7 / 50 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
                  (Real.exp ((7 / 50 : ℝ) * EL) * Real.exp ((7 / 50 : ℝ) * ER)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                exact Real.one_le_exp (by linarith only [hT])
              have hmul := mul_le_mul_of_nonneg_right hexp1
                (show 0 ≤ Real.exp (-(7 / 50 : ℝ) * T) * (Real.exp ((7 / 50 : ℝ) * EL) * Real.exp ((7 / 50 : ℝ) * ER)) by positivity)
              linarith only [hprod_ge, hmul]
            have hmul := mul_le_mul_of_nonneg_left h1_le (bernWeight_nonneg hp0 hp1 w)
            linarith only [hmul]
        _ ≤ ∑ w ∈ RaneyNonpos S K,
              (11503 / 10000 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
                (bernWeight p w *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin S => i.1 < m₁ ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1)) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin S => m₁ + m₂ ≤ i.1 ∧ w i = true), expWeight28 (fwdDepth S K 0 w i.1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              fun w _ _ => mul_nonneg (by positivity)
                (mul_nonneg (mul_nonneg (bernWeight_nonneg hp0 hp1 w) (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _))
                  (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _))
    have hsplit3 := raneyNonpos_split3_bound hC hsum (by omega) expWeight28 expWeight28 expWeight28_nonneg expWeight28_nonneg
    have hf1 := fwd_survival_exp_le hC (by omega : 16 ≤ m₁)
    have hr3 := rev_survival_exp_le hC (by omega : 16 ≤ m₃)
    have hlog1 : Real.sqrt (Real.log (m₁ : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show m₁ ≤ S by omega)))
    have hlog3 : Real.sqrt (Real.log (m₃ : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show m₃ ≤ S by omega)))
    have hr_nn : 0 ≤ revSurvSum S K expWeight28 0 m₃ := by
      unfold revSurvSum; refine Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (bernWeight_nonneg hp0 hp1 v) (Finset.prod_nonneg fun _ _ => expWeight28_nonneg _)
      · exact le_refl 0
    have hf1' : fwdSurvSum S K expWeight28 0 m₁ ≤ 126 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁ : ℝ) :=
      le_trans hf1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) (Real.sqrt_nonneg _))
    have hr3' : revSurvSum S K expWeight28 0 m₃ ≤ 343 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₃ : ℝ) :=
      le_trans hr3 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) (Real.sqrt_nonneg _))
    have hsqrt_thirds : 1 / (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ)) ≤
        (53 / 10 : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
      have hden_pos : 0 < Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ) :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
          (Real.sqrt_pos.mpr (by positivity))
      have hS3_pos : 0 < (S : ℝ) * Real.sqrt (S : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      rw [div_le_div_iff₀ hden_pos hS3_pos, one_mul]
      have ha : (33 / 100 : ℝ) * (S : ℝ) ≤ (m₁ : ℝ) := by
        have : 33 * S ≤ 100 * m₁ := by omega
        have hR : (33 : ℝ) * (S : ℝ) ≤ 100 * (m₁ : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hb : (33 / 100 : ℝ) * (S : ℝ) ≤ (m₂ : ℝ) := by
        have : 33 * S ≤ 100 * m₂ := by omega
        have hR : (33 : ℝ) * (S : ℝ) ≤ 100 * (m₂ : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hc : (33 / 100 : ℝ) * (S : ℝ) ≤ (m₃ : ℝ) := by
        have : 33 * S ≤ 100 * m₃ := by omega
        have hR : (33 : ℝ) * (S : ℝ) ≤ 100 * (m₃ : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hsq_le : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤
          ((53 / 10 : ℝ) * (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ))) ^ 2 := by
        have hL : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hR : ((53 / 10 : ℝ) * (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ))) ^ 2 =
            (2809 / 100 : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ) * (m₃ : ℝ)) := by
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        rw [hL, hR]
        have hab := mul_le_mul ha hb (by positivity) (by positivity)
        have habc := mul_le_mul hab hc (by positivity) (by positivity)
        have h28 : (S : ℝ) ^ 3 ≤ (2809 / 100 : ℝ) * ((((33 / 100 : ℝ) * (S : ℝ)) * ((33 / 100 : ℝ) * (S : ℝ))) * ((33 / 100 : ℝ) * (S : ℝ))) := by
          have : (1 : ℝ) ≤ (2809 / 100 : ℝ) * ((33 / 100 : ℝ) * (33 / 100 : ℝ) * (33 / 100 : ℝ)) := by norm_num
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ (S : ℝ) ^ 3 by positivity)
          linarith only [this]
        linarith only [h28, habc]
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hprod_bd :
        (2 / Real.sqrt (m₂ : ℝ)) * fwdSurvSum S K expWeight28 0 m₁ * revSurvSum S K expWeight28 0 m₃ ≤
        (86436 * (53 / 10 : ℝ) * Real.log (S : ℝ)) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hf1' (show 0 ≤ 2 / Real.sqrt (m₂ : ℝ) by positivity)) hr3' hr_nn (by positivity)
      have hsq : Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ)) = Real.log (S : ℝ) :=
        Real.mul_self_sqrt hlogS_nn
      have hrew : (2 / Real.sqrt (m₂ : ℝ)) * (126 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁ : ℝ)) *
            (343 * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₃ : ℝ)) =
          86436 * Real.log (S : ℝ) * (1 / (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ))) := by
        calc _ = 86436 * (Real.sqrt (Real.log (S : ℝ)) * Real.sqrt (Real.log (S : ℝ))) *
                (1 / (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ))) := by ring
          _ = _ := by rw [hsq]
      calc _ ≤ 86436 * Real.log (S : ℝ) * (1 / (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) * Real.sqrt (m₃ : ℝ))) :=
            le_trans hmul (le_of_eq hrew)
        _ ≤ 86436 * Real.log (S : ℝ) * ((53 / 10 : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_thirds (by positivity)
        _ = (86436 * (53 / 10 : ℝ) * Real.log (S : ℝ)) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
    have hconst_le : (11503 / 10000 : ℝ) * (86436 * (53 / 10 : ℝ)) ≤ 530000 := by norm_num
    calc _ ≤ (11503 / 10000 : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) *
            ((86436 * (53 / 10 : ℝ) * Real.log (S : ℝ)) / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hsplit3 hprod_bd) (by positivity))
      _ = ((11503 / 10000 : ℝ) * (86436 * (53 / 10 : ℝ))) *
            (Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) / ((S : ℝ) * Real.sqrt (S : ℝ))) := by ring
      _ ≤ 530000 * (Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = (530000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T)) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
  -- === CASE 2: Middle dips below `H_mid` — disjoint partition by first hitting time `τ ∈ [m₁, m₁ + m₂)` ===
  have hcase2 :
      ∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter (fun w => ¬ DeepMid w), bernWeight p w ≤
      821 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / ((S : ℝ) ^ 2) := by
    -- First drop `T ≤ excursionPot`:
    have hdropT :
        ∑ w ∈ ((RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b)).filter (fun w => ¬ DeepMid w), bernWeight p w ≤
        ∑ w ∈ (RaneyNonpos S K).filter (fun w => ¬ DeepMid w), bernWeight p w :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun w hw => by simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1.1, hw.2⟩)
        fun w _ _ => bernWeight_nonneg hp0 hp1 w
    -- Define the exact first-hit predicate `FirstHit t w` for `t ∈ Ico m₁ (m₁ + m₂)`:
    let FirstHit : ℕ → (Fin S → Bool) → Prop := fun t w =>
      fwdDepth S K 0 w t < (H_mid : ℝ) ∧ ∀ s : ℕ, m₁ ≤ s → s < t → (H_mid : ℝ) ≤ fwdDepth S K 0 w s
    have hpart_tau :
        ∑ w ∈ (RaneyNonpos S K).filter (fun w => ¬ DeepMid w), bernWeight p w ≤
        ∑ t ∈ Finset.Ico m₁ (m₁ + m₂),
          ∑ w ∈ (RaneyNonpos S K).filter (FirstHit t), bernWeight p w := by
      have hsub : (RaneyNonpos S K).filter (fun w => ¬ DeepMid w) ⊆
          (Finset.Ico m₁ (m₁ + m₂)).biUnion (fun t => (RaneyNonpos S K).filter (FirstHit t)) := by
        intro w hw
        simp only [Finset.mem_filter, DeepMid] at hw
        push Not at hw
        rcases hw with ⟨hwR, ⟨t₀, ht₀_ge, ht₀_lt, ht₀_dep⟩⟩
        have hex : ∃ n : ℕ, m₁ ≤ n ∧ n < m₁ + m₂ ∧ fwdDepth S K 0 w n < (H_mid : ℝ) :=
          ⟨t₀.1, ht₀_ge, ht₀_lt, ht₀_dep⟩
        classical
        set τ := Nat.find hex
        have hτ := Nat.find_spec hex
        rw [Finset.mem_biUnion]
        refine ⟨τ, Finset.mem_Ico.mpr ⟨hτ.1, hτ.2.1⟩, Finset.mem_filter.mpr ⟨hwR, hτ.2.2, ?_⟩⟩
        intro s hs1 hs2
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex hs2 ⟨hs1, lt_trans hs2 hτ.2.1, hlt⟩
      have hdisj_fh : Set.PairwiseDisjoint (↑(Finset.Ico m₁ (m₁ + m₂)) : Set ℕ)
          (fun t => (RaneyNonpos S K).filter (FirstHit t)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_filter, FirstHit] at hw₁ hw₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hw₁.2.1, hw₂.2.2 t₁ ht₁.1 hlt]
        · linarith [hw₂.2.1, hw₁.2.2 t₂ ht₂.1 hgt]
      calc _ ≤ ∑ w ∈ (Finset.Ico m₁ (m₁ + m₂)).biUnion (fun t => (RaneyNonpos S K).filter (FirstHit t)), bernWeight p w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => bernWeight_nonneg hp0 hp1 w
        _ = ∑ t ∈ Finset.Ico m₁ (m₁ + m₂), ∑ w ∈ (RaneyNonpos S K).filter (FirstHit t), bernWeight p w :=
            Finset.sum_biUnion hdisj_fh
    -- For each `t ∈ Ico m₁ (m₁ + m₂)`, split `w = u ++ v` (`u : Fin t → Bool`, `v : Fin (S - t) → Bool`):
    let PreHit : (t : ℕ) → (Fin t → Bool) → Prop := fun t u =>
      (∀ s : Fin (t + 1), 0 ≤ fwdDepth S K 0 u s.1) ∧
      fwdDepth S K 0 u t < (H_mid : ℝ) ∧
      ∀ s : ℕ, m₁ ≤ s → s < t → (H_mid : ℝ) ≤ fwdDepth S K 0 u s
    have hfixed_t : ∀ t ∈ Finset.Ico m₁ (m₁ + m₂),
        ∑ w ∈ (RaneyNonpos S K).filter (FirstHit t), bernWeight p w ≤
        (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) *
          ∑ u ∈ (Finset.univ : Finset (Fin t → Bool)).filter (PreHit t), bernWeight p u := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      have hadd : t + (S - t) = S := by omega
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hC.1
      have hLHS_t : ∑ w ∈ (RaneyNonpos S K).filter (FirstHit t), bernWeight p w =
          ∑ w : Fin S → Bool, if w ∈ RaneyNonpos S K ∧ FirstHit t w then bernWeight p w else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext w; simp
      rw [hLHS_t, ← Equiv.sum_comp (append2Equiv hadd), Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : PreHit t u
      · have hmul_pre :
            (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) *
              (if PreHit t u then bernWeight p u else 0) =
            bernWeight p u *
              (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) := by
          simp only [hu, ↓reduceIte]; ring
        rw [hmul_pre]
        set x₀ : ℝ := fwdDepth S K 0 u t
        have hx₀_nn : 0 ≤ x₀ := hu.1 ⟨t, Nat.lt_succ_self t⟩
        have hx₀_lt : x₀ < (H_mid : ℝ) := hu.2.1
        have hsuf_bd := raney_suffix_zero_bound hC (r := S - t) (by omega) (by omega) (K - onesCount u) hx₀_nn
        have hsuf_le_H : (43 * (x₀ + 1) * Real.log (S : ℝ)) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ)) ≤
            43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx₀_lt]) hlogS_nn) (by positivity)
        have hv_sub :
            (∑ v : Fin (S - t) → Bool,
              if append2Equiv hadd (u, v) ∈ RaneyNonpos S K ∧ FirstHit t (append2Equiv hadd (u, v)) then
                bernWeight p (append2Equiv hadd (u, v)) else 0) ≤
            bernWeight p u *
              (∑ v ∈ (Finset.univ : Finset (Fin (S - t) → Bool)).filter
                (fun v => onesCount v = K - onesCount u ∧ ∀ s : Fin ((S - t) + 1), 0 ≤ fwdDepth S K x₀ v s.1 ∧
                  ∀ s : Fin ((S - t) + 1), 0 ≤ revDepth S K 0 (revWordEquiv (S - t) v) s.1), bernWeight p v) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [bernWeight_append2]
          split_ifs with h1 h2
          · exact le_refl _
          · exfalso; apply h2
            have hwR := mem_raneyNonpos_iff.mp h1.1
            have hcomp := (mem_compBin_iff hS).mp hwR.1
            have hones_uv : onesCount u + onesCount v = K := by
              rw [← onesCount_append2 hadd u v]; exact hcomp.1
            have hall_nonpos : ∀ idx : ℕ, idx ≤ S → prefDisc28 S K (append2Equiv hadd (u, v)) idx ≤ 0 := by
              intro idx hidx
              by_cases hS_eq : idx = S
              · rw [hS_eq]; unfold prefDisc28
                rw [onesBefore_eq_onesCount _ (le_refl S), onesCount_append2, hones_uv, mul_comm]; simp
              · exact hwR.2 idx (by omega)
            refine ⟨by omega, fun s => ⟨?_, fun s' => ?_⟩⟩
            · -- `0 ≤ fwdDepth S K x₀ v s.1`
              have hdep_eq : fwdDepth S K x₀ v s.1 = fwdDepth S K 0 (append2Equiv hadd (u, v)) (t + s.1) := by
                dsimp only [x₀]; unfold fwdDepth prefDisc28
                rw [onesBefore_append2_ge hadd u v (by omega), onesBefore_eq_onesCount u (le_refl t),
                    show t + s.1 - t = s.1 by omega]
                push_cast; ring
              rw [hdep_eq]; unfold fwdDepth
              have hle : (prefDisc28 S K (append2Equiv hadd (u, v)) (t + s.1) : ℝ) ≤ 0 := by
                exact_mod_cast (hall_nonpos (t + s.1) (by omega))
              have := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hKR)
              linarith only [this]
            · -- `0 ≤ revDepth S K 0 (revWordEquiv (S - t) v) s'.1`
              have hrev_eq : revDepth S K 0 (revWordEquiv (S - t) v) s'.1 =
                  fwdDepth S K 0 (append2Equiv hadd (u, v)) (S - s'.1) := by
                unfold revDepth fwdDepth prefDisc28
                have hge : t ≤ S - s'.1 := by omega
                rw [onesBefore_append2_ge hadd u v hge]
                have hsub : S - s'.1 - t = (S - t) - s'.1 := by omega
                rw [hsub]
                have hrev := onesBefore_revWord v (show s'.1 ≤ S - t by omega)
                have hS_sub : ((S - s'.1 : ℕ) : ℤ) = (S : ℤ) - (s'.1 : ℤ) := Nat.cast_sub (by omega)
                have hob_le : onesBefore (revWordEquiv (S - t) v) s'.1 ≤ onesCount v := by
                  rw [← onesCount_revWord v, ← onesBefore_eq_onesCount (revWordEquiv (S - t) v) (le_refl (S - t))]
                  unfold onesBefore; refine Finset.card_le_card fun i hi => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi.2⟩
                have hcast : ((onesCount u + onesBefore v (S - t - s'.1) : ℕ) : ℤ) =
                    (K : ℤ) - (onesBefore (revWordEquiv (S - t) v) s'.1 : ℤ) := by omega
                rw [hS_sub, hcast]
                have hid : ((S : ℤ) - (s'.1 : ℤ)) * (K : ℤ) -
                    ((K : ℤ) - (onesBefore (revWordEquiv (S - t) v) s'.1 : ℤ)) * (S : ℤ) =
                    -((s'.1 : ℤ) * (K : ℤ) - (onesBefore (revWordEquiv (S - t) v) s'.1 : ℤ) * (S : ℤ)) := by ring
                rw [hid]; push_cast; ring
              rw [hrev_eq]; unfold fwdDepth
              have hle : (prefDisc28 S K (append2Equiv hadd (u, v)) (S - s'.1) : ℝ) ≤ 0 := by
                exact_mod_cast (hall_nonpos (S - s'.1) (by omega))
              have := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hKR)
              linarith only [this]
          · exact mul_nonneg (bernWeight_nonneg hp0 hp1 u) (bernWeight_nonneg hp0 hp1 v)
          · simp
        exact le_trans hv_sub (mul_le_mul_of_nonneg_left (le_trans hsuf_bd hsuf_le_H) (bernWeight_nonneg hp0 hp1 u))
      · -- `¬ PreHit t u`: impossible for `append2Equiv hadd (u, v) ∈ RaneyNonpos ∧ FirstHit t`!
        have hif0 : (if PreHit t u then bernWeight p u else 0) = 0 :=
          ite_eq_right_of_eq_false _ _ (eq_false hu)
        rw [hif0, mul_zero]
        have hzero : ∀ v : Fin (S - t) → Bool,
            ¬ (append2Equiv hadd (u, v) ∈ RaneyNonpos S K ∧ FirstHit t (append2Equiv hadd (u, v))) := by
          rintro v ⟨hwR, hfh⟩
          apply hu
          have hwR' := mem_raneyNonpos_iff.mp hwR
          refine ⟨fun s => ?_, ?_, fun s hs1 hs2 => ?_⟩
          · have hle := hwR'.2 s.1 (by omega)
            have hdep : fwdDepth S K 0 u s.1 = fwdDepth S K 0 (append2Equiv hadd (u, v)) s.1 := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u v (Nat.lt_succ_iff.mp s.2)]
            rw [hdep]; unfold fwdDepth
            have hleR : (prefDisc28 S K (append2Equiv hadd (u, v)) s.1 : ℝ) ≤ 0 := by exact_mod_cast hle
            have := div_nonpos_of_nonpos_of_nonneg hleR (le_of_lt hKR)
            linarith only [this]
          · have hdep : fwdDepth S K 0 u t = fwdDepth S K 0 (append2Equiv hadd (u, v)) t := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u v (le_refl t)]
            rw [hdep]; exact hfh.1
          · have hdep : fwdDepth S K 0 u s = fwdDepth S K 0 (append2Equiv hadd (u, v)) s := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u v (le_of_lt hs2)]
            rw [hdep]; exact hfh.2 s hs1 hs2
        have hsum0 : (∑ v : Fin (S - t) → Bool,
            if append2Equiv hadd (u, v) ∈ RaneyNonpos S K ∧ FirstHit t (append2Equiv hadd (u, v)) then
              bernWeight p (append2Equiv hadd (u, v)) else 0) = 0 :=
          Finset.sum_eq_zero fun v _ => by simp only [hzero v, ↓reduceIte]
        rw [hsum0]
    -- Uniform bound on `1 / ((S - t) * √(S - t))` for `t < m₁ + m₂` (so `S - t ≥ m₃ ≥ (33/100) * S`):
    have hst_bound : ∀ t ∈ Finset.Ico m₁ (m₁ + m₂),
        43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ)) ≤
        43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
      intro t ht; rw [Finset.mem_Ico] at ht
      have hge33 : (33 / 100 : ℝ) * (S : ℝ) ≤ ((S - t : ℕ) : ℝ) := by
        have : 33 * S ≤ 100 * (S - t) := by omega
        have hR : (33 : ℝ) * (S : ℝ) ≤ 100 * ((S - t : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have hst_posN : (0 : ℝ) < ((S - t : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - t by omega)
      have hst_pos : 0 < ((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ) :=
        mul_pos hst_posN (Real.sqrt_pos.mpr hst_posN)
      have hS3_pos : 0 < (S : ℝ) * Real.sqrt (S : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
      have hinv : 1 / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ)) ≤ (53 / 10 : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by
        rw [div_le_div_iff₀ hst_pos hS3_pos, one_mul]
        have hsq : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 ≤
            ((53 / 10 : ℝ) * (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) ^ 2 := by
          have hL : ((S : ℝ) * Real.sqrt (S : ℝ)) ^ 2 = (S : ℝ) ^ 3 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          have hR : ((53 / 10 : ℝ) * (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) ^ 2 =
              (2809 / 100 : ℝ) * ((S - t : ℕ) : ℝ) ^ 3 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hst_posN)]; ring
          rw [hL, hR]
          have hcub := pow_le_pow_left₀ (by positivity) hge33 3
          have h28 : (S : ℝ) ^ 3 ≤ (2809 / 100 : ℝ) * ((33 / 100 : ℝ) * (S : ℝ)) ^ 3 := by
            have : (1 : ℝ) ≤ (2809 / 100 : ℝ) * (33 / 100 : ℝ) ^ 3 := by norm_num
            have := mul_le_mul_of_nonneg_right this (show 0 ≤ (S : ℝ) ^ 3 by positivity)
            linarith only [this]
          linarith only [h28, hcub]
        exact le_of_sq_le_sq hsq (by positivity)
      calc 43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))
          = (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ)) * (1 / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) := by ring
        _ ≤ (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ)) * ((53 / 10 : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ)) := by ring
    -- Disjointness of `PreHit t` over `t ∈ Ico m₁ (m₁ + m₂)` embeds into `fwdSurvSum S K (fun _ => 1) 0 m₁`!
    have hpre_sum_le :
        (∑ t ∈ Finset.Ico m₁ (m₁ + m₂),
          ∑ u ∈ (Finset.univ : Finset (Fin t → Bool)).filter (PreHit t), bernWeight p u) ≤
        fwdSurvSum S K (fun _ => 1) 0 m₁ := by
      -- For each `t`, pad `u : Fin t → Bool` with `y : Fin (m₁ + m₂ - t) → Bool` to `z : Fin (m₁ + m₂) → Bool`!
      let M : ℕ := m₁ + m₂
      let S_t : ℕ → Finset (Fin M → Bool) := fun t =>
        (Finset.univ : Finset (Fin M → Bool)).filter (fun z =>
          (∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 z s.1) ∧
          fwdDepth S K 0 z t < (H_mid : ℝ) ∧
          ∀ s : ℕ, m₁ ≤ s → s < t → (H_mid : ℝ) ≤ fwdDepth S K 0 z s)
      have hterm_eq : ∀ t ∈ Finset.Ico m₁ (m₁ + m₂),
          (∑ u ∈ (Finset.univ : Finset (Fin t → Bool)).filter (PreHit t), bernWeight p u) ≤
          ∑ z ∈ S_t t, bernWeight p z := by
        intro t ht; rw [Finset.mem_Ico] at ht
        have hadd : t + (M - t) = M := by omega
        have hpad : (∑ u ∈ (Finset.univ : Finset (Fin t → Bool)).filter (PreHit t), bernWeight p u) =
            ∑ u ∈ (Finset.univ : Finset (Fin t → Bool)).filter (PreHit t),
              ∑ y : Fin (M - t) → Bool, bernWeight p (append2Equiv hadd (u, y)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp_rw [bernWeight_append2, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
        rw [hpad, ← Finset.sum_product']
        have hsub : ((Finset.univ : Finset (Fin t → Bool)).filter (PreHit t) ×ˢ (Finset.univ : Finset (Fin (M - t) → Bool))).image
            (append2Equiv hadd) ⊆ S_t t := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨⟨u, y⟩, huy, rfl⟩
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at huy
          simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun s => ?_, ?_, fun s hs1 hs2 => ?_⟩
          · have hdep : fwdDepth S K 0 (append2Equiv hadd (u, y)) s.1 = fwdDepth S K 0 u s.1 := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u y (by omega)]
            rw [hdep]; exact huy.1 ⟨s.1, by omega⟩
          · have hdep : fwdDepth S K 0 (append2Equiv hadd (u, y)) t = fwdDepth S K 0 u t := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u y (le_refl t)]
            rw [hdep]; exact huy.2.1
          · have hdep : fwdDepth S K 0 (append2Equiv hadd (u, y)) s = fwdDepth S K 0 u s := by
              unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u y (le_of_lt hs2)]
            rw [hdep]; exact huy.2.2 s hs1 hs2
        calc ∑ x ∈ (Finset.univ.filter (PreHit t) ×ˢ Finset.univ), bernWeight p (append2Equiv hadd x)
            = ∑ z ∈ ((Finset.univ.filter (PreHit t) ×ˢ Finset.univ).image (append2Equiv hadd)), bernWeight p z :=
              (Finset.sum_image fun _ _ _ _ h => (append2Equiv hadd).injective h).symm
          _ ≤ ∑ z ∈ S_t t, bernWeight p z :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => bernWeight_nonneg hp0 hp1 z
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico m₁ (m₁ + m₂)) : Set ℕ) S_t := by
        intro t₁ ht₁ t₂ ht₂ hne
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hz₁.2.1, hz₂.2.2 t₁ ht₁.1 hlt]
        · linarith [hz₂.2.1, hz₁.2.2 t₂ ht₂.1 hgt]
      have hbi_sub : (Finset.Ico m₁ (m₁ + m₂)).biUnion S_t ⊆
          (Finset.univ : Finset (Fin M → Bool)).filter (fun z => ∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 z s.1) := by
        intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨t, _, hzt⟩
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and] at hzt ⊢
        exact hzt.1
      have hM_eq :
          (∑ z ∈ (Finset.univ : Finset (Fin M → Bool)).filter (fun z => ∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 z s.1),
            bernWeight p z) = fwdSurvSum S K (fun _ => 1) 0 m₁ := by
        have hadd : m₁ + m₂ = M := rfl
        rw [Finset.sum_filter, ← Equiv.sum_comp (append2Equiv hadd), Fintype.sum_prod_type]
        unfold fwdSurvSum; simp only [Finset.prod_const_one, mul_one]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hcond : ∀ y : Fin m₂ → Bool,
            (∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 (append2Equiv hadd (u, y)) s.1) ↔
            (∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u s.1) := by
          intro y; refine forall_congr' fun s => ?_
          have hdep : fwdDepth S K 0 (append2Equiv hadd (u, y)) s.1 = fwdDepth S K 0 u s.1 := by
            unfold fwdDepth prefDisc28; rw [onesBefore_append2_le hadd u y (Nat.lt_succ_iff.mp s.2)]
          rw [hdep]
        have heq : (∑ y : Fin m₂ → Bool,
              if ∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 (append2Equiv hadd (u, y)) s.1 then
                bernWeight p (append2Equiv hadd (u, y)) else 0) =
            ∑ y : Fin m₂ → Bool, (if ∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 u s.1 then bernWeight p u else 0) * bernWeight p y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [ite_mul, zero_mul]
          exact ite_zero_congr (hcond y) fun _ => bernWeight_append2 hadd p u y
        rw [heq, ← Finset.mul_sum, bernWeight_sum_one, mul_one]
      calc ∑ t ∈ Finset.Ico m₁ (m₁ + m₂), ∑ u ∈ Finset.univ.filter (PreHit t), bernWeight p u
          ≤ ∑ t ∈ Finset.Ico m₁ (m₁ + m₂), ∑ z ∈ S_t t, bernWeight p z := Finset.sum_le_sum hterm_eq
        _ = ∑ z ∈ (Finset.Ico m₁ (m₁ + m₂)).biUnion S_t, bernWeight p z := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin M → Bool => ∀ s : Fin (m₁ + 1), 0 ≤ fwdDepth S K 0 z s.1),
              bernWeight p z := Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun z _ _ => bernWeight_nonneg hp0 hp1 z
        _ = fwdSurvSum S K (fun _ => 1) 0 m₁ := hM_eq
    -- Bound `fwdSurvSum S K (fun _ => 1) 0 m₁ ≤ 2 * √(ln S) / √m₁ ≤ (36/10) * √(ln S) / √S`!
    have hsurv_m1 : fwdSurvSum S K (fun _ => 1) 0 m₁ ≤ (36 / 10 : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by
      have h1 := fwd_survival_zero_le_2_x0 hC (by omega : 300000 ≤ m₁) (le_refl 0)
      have hlog1 : Real.sqrt (Real.log (m₁ : ℝ)) ≤ Real.sqrt (Real.log (S : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast (show m₁ ≤ S by omega)))
      have hsqrt_m1 : 1 / Real.sqrt (m₁ : ℝ) ≤ (18 / 10 : ℝ) / Real.sqrt (S : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)), one_mul]
        have h33 : (33 / 100 : ℝ) * (S : ℝ) ≤ (m₁ : ℝ) := by
          have : 33 * S ≤ 100 * m₁ := by omega
          have hR : (33 : ℝ) * (S : ℝ) ≤ 100 * (m₁ : ℝ) := by exact_mod_cast this
          linarith only [hR]
        have hsq : (Real.sqrt (S : ℝ)) ^ 2 ≤ ((18 / 10 : ℝ) * Real.sqrt (m₁ : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith only [h33]
        exact le_of_sq_le_sq hsq (by positivity)
      calc fwdSurvSum S K (fun _ => 1) 0 m₁
          ≤ 2 * (0 + 1) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (m₁ : ℝ) :=
            le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt (Real.log (S : ℝ)) * (1 / Real.sqrt (m₁ : ℝ)) := by ring
        _ ≤ 2 * Real.sqrt (Real.log (S : ℝ)) * ((18 / 10 : ℝ) / Real.sqrt (S : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_m1 (by positivity)
        _ = (36 / 10 : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by ring
    -- Combine `hdropT`, `hpart_tau`, `hfixed_t`, `hst_bound`, `hpre_sum_le`, `hsurv_m1`!
    have hsum_step :
        (∑ t ∈ Finset.Ico m₁ (m₁ + m₂), ∑ w ∈ (RaneyNonpos S K).filter (FirstHit t), bernWeight p w) ≤
        (43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
          fwdSurvSum S K (fun _ => 1) 0 m₁ := by
      calc _ ≤ ∑ t ∈ Finset.Ico m₁ (m₁ + m₂),
              (43 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / (((S - t : ℕ) : ℝ) * Real.sqrt ((S - t : ℕ) : ℝ))) *
                ∑ u ∈ Finset.univ.filter (PreHit t), bernWeight p u := Finset.sum_le_sum hfixed_t
        _ ≤ ∑ t ∈ Finset.Ico m₁ (m₁ + m₂),
              (43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
                ∑ u ∈ Finset.univ.filter (PreHit t), bernWeight p u :=
            Finset.sum_le_sum fun t ht =>
              mul_le_mul_of_nonneg_right (hst_bound t ht) (Finset.sum_nonneg fun u _ => bernWeight_nonneg hp0 hp1 u)
        _ = (43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
              ∑ t ∈ Finset.Ico m₁ (m₁ + m₂), ∑ u ∈ Finset.univ.filter (PreHit t), bernWeight p u :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hpre_sum_le (by positivity)
    have hmul_final :
        (43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
          ((36 / 10 : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ)) =
        (82044 / 100 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / ((S : ℝ) ^ 2) := by
      have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) := Real.mul_self_sqrt (by positivity)
      calc (43 * (53 / 10 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) / ((S : ℝ) * Real.sqrt (S : ℝ))) *
            ((36 / 10 : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ))
          = ((82044 / 100 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ))) /
              ((S : ℝ) * (Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ))) := by ring
        _ = (82044 / 100 : ℝ) * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / ((S : ℝ) ^ 2) := by
            rw [hsq]; ring
    exact le_trans (le_trans hdropT (le_trans hpart_tau (le_trans hsum_step
      (mul_le_mul_of_nonneg_left hsurv_m1 (by positivity))))) (by
        rw [hmul_final]
        have hnn : 0 ≤ ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) := by positivity
        exact div_le_div_of_nonneg_right (by linarith only [hnn]) (by positivity))
  have hB : ∑ w ∈ (RaneyNonpos S K).filter (fun b => T ≤ excursionPot S K b), bernWeight p w ≤
      (530000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T)) / ((S : ℝ) * Real.sqrt (S : ℝ)) +
      821 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / ((S : ℝ) ^ 2) := by
    rw [hpart]; linarith only [hcase1, hcase2]
  have hcomp := compBin_filter_le_of_raney_bern hC (by omega)
    (fun b => T ≤ excursionPot S K b)
    (fun b hb u => by rw [excursionPot_rotBin (show 0 < S by omega) (mem_binWord_iff.mp hb) u]) hB
  have hS_ne : (S : ℝ) ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (S : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hrew :
      3 * (S : ℝ) * Real.sqrt (S : ℝ) *
        ((530000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T)) / ((S : ℝ) * Real.sqrt (S : ℝ)) +
         821 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / ((S : ℝ) ^ 2)) =
      1590000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) +
      2463 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by
    have hsq : Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) = (S : ℝ) := Real.mul_self_sqrt (by positivity)
    rw [mul_add]
    congr 1
    · field_simp [hS_ne, hsq_ne]; ring
    · have hS2 : (S : ℝ) ^ 2 = (S : ℝ) * Real.sqrt (S : ℝ) * Real.sqrt (S : ℝ) := by rw [mul_assoc, hsq]; ring
      rw [hS2]; field_simp [hS_ne, hsq_ne]; ring
  rw [hrew] at hcomp
  refine le_trans hcomp (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : 0 ≤ Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) := by positivity
  have h2 : 0 ≤ ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by positivity
  have h1' : 1590000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) ≤
      1600000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (1590000 : ℝ) ≤ 1600000) h1
    linarith only [this]
  have h2' : 2463 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) ≤
      2470 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by
    calc 2463 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ)
        = 2463 * (((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ)) := by ring
      _ ≤ 2470 * (((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) h2
      _ = 2470 * ((H_mid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) := by ring
  linarith only [h1', h2']

end ThreeSegmentTail

/-! ## Section 4: Pillar 2 — Upgraded Frozen-`Collatz.iter` Test-14 Milestones
(`q_17 + q_15` Unconditional, Upgraded `RawFloor 71` `q_37`, and New `6.4×` Record `q_39 + q_37`) -/

section UpgradedTest14Milestones

/-- Helper: bridge `CompBin` survival upper bound `C * choose (S - 1) (K - 1)` to BOTH
`ExcludedCompBin ≥ pNum / pDen` and `ExcludedValidCompBin ≥ vNum / vDen`. -/
private lemma exclusion_of_surv_frac {S K pNum pDen vNum vDen : ℕ} {T C : ℝ}
    (hK : 1 ≤ K) (hKS : K < S) (h2S : 2 ≤ S)
    (hpDen : 0 < pDen) (hpLe : pNum ≤ pDen) (hvDen : 0 < vDen) (hvLe : vNum ≤ vDen)
    (hsurv : (((CompBin S K).filter (fun b => T ≤ excursionPot S K b)).card : ℝ) ≤
      C * (Nat.choose (S - 1) (K - 1) : ℝ))
    (hC_comp : C ≤ ((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ))
    (hC_valid : C * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤ ((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ)) :
    ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤ ((ExcludedCompBin S K T).card : ℝ) ∧
    ((vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) ≤ ((ExcludedValidCompBin S K T).card : ℝ) := by
  have hS : 0 < S := by omega
  let Surv := (CompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hSurv_eq : Surv = (CompBin S K).filter (fun b => T ≤ excursionPot S K b) := by
    ext b; simp [Surv, not_lt]
  have hsurv' : (Surv.card : ℝ) ≤ C * (Nat.choose (S - 1) (K - 1) : ℝ) := by rwa [hSurv_eq]
  have hpart_comp : (ExcludedCompBin S K T).card + Surv.card = Nat.choose (S - 1) (K - 1) := by
    unfold ExcludedCompBin
    rw [Finset.card_filter_add_card_filter_not, compBin_card hK (le_of_lt hKS)]
  have hpart_compR : ((ExcludedCompBin S K T).card : ℝ) + (Surv.card : ℝ) =
      (Nat.choose (S - 1) (K - 1) : ℝ) := by exact_mod_cast hpart_comp
  have hpDen_pos : (0 : ℝ) < (pDen : ℝ) := by exact_mod_cast hpDen
  have hpSub : ((pDen - pNum : ℕ) : ℝ) = (pDen : ℝ) - (pNum : ℝ) := Nat.cast_sub hpLe
  have hcomp_goal : ((pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) ≤
      ((ExcludedCompBin S K T).card : ℝ) := by
    have h1 : (Surv.card : ℝ) ≤ (((pDen : ℝ) - (pNum : ℝ)) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
      rw [← hpSub]; exact le_trans hsurv' (mul_le_mul_of_nonneg_right hC_comp (Nat.cast_nonneg _))
    have h2 : (1 - (pNum : ℝ) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) =
        (((pDen : ℝ) - (pNum : ℝ)) / (pDen : ℝ)) * (Nat.choose (S - 1) (K - 1) : ℝ) := by
      field_simp [ne_of_gt hpDen_pos]
    linarith only [h1, h2, hpart_compR]
  refine ⟨hcomp_goal, ?_⟩
  let SurvValid := (ValidCompBin S K).filter (fun b => ¬ excursionPot S K b < T)
  have hsub_valid : SurvValid ⊆ Surv := by
    intro b hb
    simp only [SurvValid, Surv, Finset.mem_filter] at hb ⊢
    have hvb := (mem_validCompBin_iff h2S).mp hb.1
    exact ⟨(mem_compBin_iff hS).mpr ⟨hvb.1, hvb.2.1⟩, hb.2⟩
  have hsv_le : (SurvValid.card : ℝ) ≤ (Surv.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_valid
  have hpart_valid : (ExcludedValidCompBin S K T).card + SurvValid.card = Nat.choose (S - 2) (K - 1) := by
    unfold ExcludedValidCompBin
    rw [Finset.card_filter_add_card_filter_not, validCompBin_card hK hKS]
  have hpart_validR : ((ExcludedValidCompBin S K T).card : ℝ) + (SurvValid.card : ℝ) =
      (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hpart_valid
  have hrel : (S - K) * Nat.choose (S - 1) (K - 1) = (S - 1) * Nat.choose (S - 2) (K - 1) := by
    have h1 : S - 1 = (S - 2) + 1 := by omega
    have h2 : S - K = ((S - 2) + 1) - (K - 1) := by omega
    rw [h1, h2]
    have hsym1 := Nat.choose_symm (show K - 1 ≤ (S - 2) + 1 by omega)
    have hsym2 := Nat.choose_symm (show K - 1 ≤ S - 2 by omega)
    rw [← hsym1, ← hsym2]
    have hsucc := Nat.add_one_mul_choose_eq (S - 2) ((S - 2) - (K - 1))
    have hidx : (S - 2) - (K - 1) + 1 = (S - 2) + 1 - (K - 1) := by omega
    rw [hidx] at hsucc
    linarith only [hsucc]
  have hrelR : ((S - K : ℕ) : ℝ) * (Nat.choose (S - 1) (K - 1) : ℝ) =
      ((S - 1 : ℕ) : ℝ) * (Nat.choose (S - 2) (K - 1) : ℝ) := by exact_mod_cast hrel
  have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
  have hchoose_eq : (Nat.choose (S - 1) (K - 1) : ℝ) =
      (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hSKpos)]; linarith only [hrelR]
  have hvDen_pos : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvDen
  have hvSub : ((vDen - vNum : ℕ) : ℝ) = (vDen : ℝ) - (vNum : ℝ) := Nat.cast_sub hvLe
  have hsv_bd : (SurvValid.card : ℝ) ≤ (((vDen : ℝ) - (vNum : ℝ)) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    calc (SurvValid.card : ℝ)
        ≤ (Surv.card : ℝ) := hsv_le
      _ ≤ C * (Nat.choose (S - 1) (K - 1) : ℝ) := hsurv'
      _ = (C * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ))) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
          rw [hchoose_eq]; ring
      _ ≤ (((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hC_valid (Nat.cast_nonneg _)
      _ = (((vDen : ℝ) - (vNum : ℝ)) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by rw [hvSub]
  have h2 : (1 - (vNum : ℝ) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) =
      (((vDen : ℝ) - (vNum : ℝ)) / (vDen : ℝ)) * (Nat.choose (S - 2) (K - 1) : ℝ) := by
    field_simp [ne_of_gt hvDen_pos]
  linarith only [hsv_bd, h2, hpart_validR]

/-- Dyadic bridge for the half-rate tail: whenever `694 * k2 ≤ 70 * T`,
`Real.exp (-(7 / 100) * T) ≤ 1 / 2 ^ k2` (using `Real.log 2 ≤ 694 / 1000`). -/
private lemma exp_neg_seven_hundredths_le_inv_two_pow {T : ℝ} {k2 : ℕ}
    (hk : 694 * (k2 : ℝ) ≤ 70 * T) :
    Real.exp (-(7 / 100 : ℝ) * T) ≤ 1 / (2 : ℝ) ^ k2 := by
  have hlog2 : Real.log 2 ≤ 694 / 1000 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hexp_le : -(7 / 100 : ℝ) * T ≤ -((k2 : ℝ) * Real.log 2) := by
    have h1 : (k2 : ℝ) * Real.log 2 ≤ (k2 : ℝ) * (694 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith only [hk, h1]
  calc Real.exp (-(7 / 100 : ℝ) * T)
      ≤ Real.exp (-((k2 : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr hexp_le
    _ = (Real.exp ((k2 : ℝ) * Real.log 2))⁻¹ := Real.exp_neg _
    _ = 1 / (2 : ℝ) ^ k2 := by
        rw [mul_comm (k2 : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.rpow_natCast, inv_eq_one_div]

/-- Helper: `Real.log S ≤ (7 / 10) * b` whenever `1 ≤ S ≤ 2 ^ b`. -/
private lemma log_le_seven_tenths_bit {S b : ℕ} (hS : 1 ≤ S) (hb : S ≤ 2 ^ b) :
    Real.log (S : ℝ) ≤ (7 / 10 : ℝ) * (b : ℝ) := by
  have hlog2 : Real.log 2 ≤ 7 / 10 := log_two_three_enclosure_42_upper.2.2
  have h1 : Real.log (S : ℝ) ≤ Real.log ((2 : ℝ) ^ b) :=
    Real.log_le_log (by exact_mod_cast hS) (by exact_mod_cast hb)
  rw [Real.log_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)
  linarith only [h1, h2]

/-- Pure-`ℕ` certificate for the zero-floor half-rate `O(ln S)` tail (`excursionPot_logS_halfRate_tail`). -/
def HalfRateLogSCert (K S xFloor k2 b pNum pDen vNum vDen : ℕ) : Prop :=
  260 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  S ≤ 2 ^ b ∧
  0 < pDen ∧ pNum ≤ pDen ∧
  0 < vDen ∧ vNum ≤ vDen ∧
  let gN := S * log2Lo42 - K * log3Hi42
  694 * k2 * (10 ^ 42 + gN) ≤ 210 * xFloor * gN ∧
  51000 * 7 * b * pDen ≤ 10 * (pDen - pNum) * 2 ^ k2 ∧
  51000 * 7 * b * (S - 1) * vDen ≤ 10 * (vDen - vNum) * (S - K) * 2 ^ k2

instance (K S xFloor k2 b pNum pDen vNum vDen : ℕ) :
    Decidable (HalfRateLogSCert K S xFloor k2 b pNum pDen vNum vDen) := by
  unfold HalfRateLogSCert; infer_instance

private lemma unconditional_of_halfRate_cert {K S k2 b pNum pDen vNum vDen : ℕ}
    (hc : HalfRateLogSCert K S 6174023681 k2 b pNum pDen vNum vDen) :
    UnconditionalTypicalExclusion K S pNum pDen vNum vDen := by
  rcases hc with ⟨hK260, hlo, hhi, hg_pos, _, hSb, hpDen, hpLe, hvDen, hvLe, hk2_cert, hcomp_cert, hval_cert⟩
  have hC : Corridor28 S K := ⟨by omega, hlo, hhi⟩
  have hKS := corridor28_K_lt_S hC
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set gN := S * log2Lo42 - K * log3Hi42
  set T : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  have hT_ge : 694 * (k2 : ℝ) ≤ 70 * T := by
    have hden_pos : (0 : ℝ) < (10 : ℝ) ^ 42 + (gN : ℝ) := by positivity
    have hN : 694 * (k2 : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ 210 * (6174023681 : ℝ) * (gN : ℝ) := by
      have h0 : ((694 * k2 * (10 ^ 42 + gN) : ℕ) : ℝ) ≤ ((210 * 6174023681 * gN : ℕ) : ℝ) := by
        exact_mod_cast hk2_cert
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
    have h1 : 694 * (k2 : ℝ) ≤ 210 * (6174023681 : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) := by
      rw [← mul_div_assoc, le_div_iff₀ hden_pos]; linarith only [hN]
    have h2 : 210 * (6174023681 : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) ≤ 70 * T := by
      have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 210 * 6174023681)
      have hrew : 70 * T = 210 * (6174023681 : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) := by
        dsimp only [T]; ring
      linarith only [hmul, hrew]
    exact le_trans h1 h2
  have htail := excursionPot_logS_halfRate_tail hC hK260 T
  have hlog := log_le_seven_tenths_bit (show 1 ≤ S by omega) hSb
  have hexp := exp_neg_seven_hundredths_le_inv_two_pow hT_ge
  set C : ℝ := 51000 * ((7 / 10 : ℝ) * (b : ℝ)) * (1 / (2 : ℝ) ^ k2)
  have hsurv : (((CompBin S K).filter (fun w => T ≤ excursionPot S K w)).card : ℝ) ≤
      C * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hprod : 51000 * Real.log (S : ℝ) * Real.exp (-(7 / 100 : ℝ) * T) ≤ C := by
      dsimp only [C]
      have h1 : 51000 * Real.log (S : ℝ) ≤ 51000 * ((7 / 10 : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      exact mul_le_mul h1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
    exact le_trans htail (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  have hC_comp : C ≤ ((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ) := by
    dsimp only [C]
    have hrew : 51000 * ((7 / 10 : ℝ) * (b : ℝ)) * (1 / (2 : ℝ) ^ k2) =
        (51000 * 7 * (b : ℝ)) / (10 * (2 : ℝ) ^ k2) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by exact_mod_cast hpDen)]
    have h0 : ((51000 * 7 * b * pDen : ℕ) : ℝ) ≤ ((10 * (pDen - pNum) * 2 ^ k2 : ℕ) : ℝ) := by
      exact_mod_cast hcomp_cert
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
    linarith only [h0]
  have hC_valid : C * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤ ((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ) := by
    dsimp only [C]
    have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
    have hrew : 51000 * ((7 / 10 : ℝ) * (b : ℝ)) * (1 / (2 : ℝ) ^ k2) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) =
        (51000 * 7 * (b : ℝ) * ((S - 1 : ℕ) : ℝ)) / (10 * ((S - K : ℕ) : ℝ) * (2 : ℝ) ^ k2) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by exact_mod_cast hvDen)]
    have h0 : ((51000 * 7 * b * (S - 1) * vDen : ℕ) : ℝ) ≤ ((10 * (vDen - vNum) * (S - K) * 2 ^ k2 : ℕ) : ℝ) := by
      exact_mod_cast hval_cert
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
    linarith only [h0]
  obtain ⟨hExC, hExV⟩ := exclusion_of_surv_frac (by omega) hKS (by omega) hpDen hpLe hvDen hvLe hsurv hC_comp hC_valid
  refine ⟨h32, hExC, hExV, fun w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo' := (realizesBinWord_excursionPot_lower hw.1 hreal).2.1
  linarith only [hw.2, hlo']

/-- Pure-`ℕ` certificate for the full-rate `O(ln S)` tail (`excursionPot_logS_fullRate_tail`). -/
def FullRateLogSCert (K S xFloor k2 Hmid Lsq Sq pNum pDen vNum vDen : ℕ) : Prop :=
  1 ≤ K ∧
  1584 * K ≤ 1000 * S ∧
  1000 * S ≤ 1585 * K ∧
  3000000 ≤ S ∧
  K * log3Hi42 < S * log2Lo42 ∧
  1 ≤ xFloor ∧
  S ≤ 2 ^ Hmid ∧
  70 * Hmid ≤ Lsq * Lsq ∧
  0 < Sq ∧ Sq * Sq ≤ S ∧
  0 < pDen ∧ pNum ≤ pDen ∧
  0 < vDen ∧ vNum ≤ vDen ∧
  let gN := S * log2Lo42 - K * log3Hi42
  5 * k2 * (10 ^ 42 + gN) ≤ 3 * xFloor * gN ∧
  (1600000 * 7 * Hmid * 10 * Sq + 2470 * (Hmid + 1) * 7 * Hmid * Lsq * 2 ^ k2) * pDen ≤
    100 * (pDen - pNum) * Sq * 2 ^ k2 ∧
  (1600000 * 7 * Hmid * 10 * Sq + 2470 * (Hmid + 1) * 7 * Hmid * Lsq * 2 ^ k2) * (S - 1) * vDen ≤
    100 * (vDen - vNum) * (S - K) * Sq * 2 ^ k2

instance (K S xFloor k2 Hmid Lsq Sq pNum pDen vNum vDen : ℕ) :
    Decidable (FullRateLogSCert K S xFloor k2 Hmid Lsq Sq pNum pDen vNum vDen) := by
  unfold FullRateLogSCert; infer_instance

private lemma rawFloor_of_fullRate_cert {B K S k2 Hmid Lsq Sq pNum pDen vNum vDen : ℕ}
    (hB1 : 1 ≤ B) (hc : FullRateLogSCert K S (2 ^ B + 1) k2 Hmid Lsq Sq pNum pDen vNum vDen) :
    RawFloorTypicalExclusion B K S pNum pDen vNum vDen := by
  rcases hc with ⟨hK1, hlo, hhi, hS3M, hg_pos, _, hHmid, hLsq, hSq_pos, hSq_le,
    hpDen, hpLe, hvDen, hvLe, hk2_cert, hcomp_cert, hval_cert⟩
  have hC : Corridor28 S K := ⟨hK1, hlo, hhi⟩
  have hKS := corridor28_K_lt_S hC
  obtain ⟨h32, hD_ge⟩ := two_pow_sub_three_pow_div_ge hg_pos
  set gN := S * log2Lo42 - K * log3Hi42
  set T : ℝ := 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
  have h5k2_le_T : 5 * (k2 : ℝ) ≤ T := by
    have hden_pos : (0 : ℝ) < (10 : ℝ) ^ 42 + (gN : ℝ) := by positivity
    have hN : 5 * (k2 : ℝ) * ((10 : ℝ) ^ 42 + (gN : ℝ)) ≤ 3 * ((2 ^ B + 1 : ℕ) : ℝ) * (gN : ℝ) := by
      have h0 : ((5 * k2 * (10 ^ 42 + gN) : ℕ) : ℝ) ≤ ((3 * (2 ^ B + 1) * gN : ℕ) : ℝ) := by
        exact_mod_cast hk2_cert
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h0
      push_cast; exact h0
    have h1 : 5 * (k2 : ℝ) ≤ 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) := by
      rw [← mul_div_assoc, le_div_iff₀ hden_pos]; linarith only [hN]
    have h2 : 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((gN : ℝ) / ((10 : ℝ) ^ 42 + (gN : ℝ))) ≤ T := by
      have hmul := mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 3 * ((2 ^ B + 1 : ℕ) : ℝ))
      have hrew : T = 3 * ((2 ^ B + 1 : ℕ) : ℝ) * (((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S) := by
        dsimp only [T]; ring
      linarith only [hmul, hrew]
    exact le_trans h1 h2
  have htail := excursionPot_logS_fullRate_tail hC hS3M hHmid T
  have hlog := log_le_seven_tenths_bit (show 1 ≤ S by omega) hHmid
  have hexp : Real.exp (-(7 / 50 : ℝ) * T) ≤ 1 / (2 : ℝ) ^ k2 := by
    have h1 := exp_neg_seven_fiftieths_le_two_zpow h5k2_le_T
    rwa [zpow_neg, zpow_natCast, inv_eq_one_div] at h1
  have hsqrt_log : Real.sqrt (Real.log (S : ℝ)) ≤ (Lsq : ℝ) / 10 := by
    have h1 : Real.log (S : ℝ) ≤ ((Lsq : ℝ) / 10) ^ 2 := by
      have hN : (70 : ℝ) * (Hmid : ℝ) ≤ (Lsq : ℝ) * (Lsq : ℝ) := by exact_mod_cast hLsq
      have : (7 / 10 : ℝ) * (Hmid : ℝ) ≤ ((Lsq : ℝ) / 10) ^ 2 := by nlinarith only [hN]
      exact le_trans hlog this
    calc Real.sqrt (Real.log (S : ℝ)) ≤ Real.sqrt (((Lsq : ℝ) / 10) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (Lsq : ℝ) / 10 := Real.sqrt_sq (by positivity)
  have hSq_le_sqrt : (Sq : ℝ) ≤ Real.sqrt (S : ℝ) := by
    have hN : (Sq : ℝ) ^ 2 ≤ (S : ℝ) := by rw [sq]; exact_mod_cast hSq_le
    calc (Sq : ℝ) = Real.sqrt ((Sq : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg Sq)).symm
      _ ≤ Real.sqrt (S : ℝ) := Real.sqrt_le_sqrt hN
  have hSqR_pos : (0 : ℝ) < (Sq : ℝ) := by exact_mod_cast hSq_pos
  set C : ℝ :=
    (1600000 * 7 * (Hmid : ℝ) * 10 * (Sq : ℝ) +
      2470 * ((Hmid : ℝ) + 1) * 7 * (Hmid : ℝ) * (Lsq : ℝ) * (2 : ℝ) ^ k2) /
    (100 * (Sq : ℝ) * (2 : ℝ) ^ k2)
  have hsurv : (((CompBin S K).filter (fun w => T ≤ excursionPot S K w)).card : ℝ) ≤
      C * (Nat.choose (S - 1) (K - 1) : ℝ) := by
    have hpart1 : 1600000 * Real.log (S : ℝ) * Real.exp (-(7 / 50 : ℝ) * T) ≤
        1600000 * ((7 / 10 : ℝ) * (Hmid : ℝ)) * (1 / (2 : ℝ) ^ k2) := by
      have h1 : 1600000 * Real.log (S : ℝ) ≤ 1600000 * ((7 / 10 : ℝ) * (Hmid : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      exact mul_le_mul h1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
    have hpart2 : 2470 * ((Hmid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) / Real.sqrt (S : ℝ) ≤
        2470 * ((Hmid : ℝ) + 1) * ((7 / 10 : ℝ) * (Hmid : ℝ)) * ((Lsq : ℝ) / 10) / (Sq : ℝ) := by
      have hnum : 2470 * ((Hmid : ℝ) + 1) * Real.log (S : ℝ) * Real.sqrt (Real.log (S : ℝ)) ≤
          2470 * ((Hmid : ℝ) + 1) * ((7 / 10 : ℝ) * (Hmid : ℝ)) * ((Lsq : ℝ) / 10) := by
        have h1 : 2470 * ((Hmid : ℝ) + 1) * Real.log (S : ℝ) ≤
            2470 * ((Hmid : ℝ) + 1) * ((7 / 10 : ℝ) * (Hmid : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        exact mul_le_mul h1 hsqrt_log (Real.sqrt_nonneg _) (by positivity)
      exact div_le_div₀ (by positivity) hnum hSqR_pos hSq_le_sqrt
    have hC_eq :
        1600000 * ((7 / 10 : ℝ) * (Hmid : ℝ)) * (1 / (2 : ℝ) ^ k2) +
        2470 * ((Hmid : ℝ) + 1) * ((7 / 10 : ℝ) * (Hmid : ℝ)) * ((Lsq : ℝ) / 10) / (Sq : ℝ) = C := by
      dsimp only [C]; field_simp [ne_of_gt hSqR_pos]; ring
    exact le_trans htail (mul_le_mul_of_nonneg_right (by linarith only [hpart1, hpart2, hC_eq]) (Nat.cast_nonneg _))
  have hC_comp : C ≤ ((pDen - pNum : ℕ) : ℝ) / (pDen : ℝ) := by
    dsimp only [C]
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hpDen)]
    have h0 : (((1600000 * 7 * Hmid * 10 * Sq + 2470 * (Hmid + 1) * 7 * Hmid * Lsq * 2 ^ k2) * pDen : ℕ) : ℝ) ≤
        ((100 * (pDen - pNum) * Sq * 2 ^ k2 : ℕ) : ℝ) := by exact_mod_cast hcomp_cert
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    linarith only [h0]
  have hC_valid : C * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) ≤ ((vDen - vNum : ℕ) : ℝ) / (vDen : ℝ) := by
    dsimp only [C]
    have hSKpos : (0 : ℝ) < ((S - K : ℕ) : ℝ) := by exact_mod_cast (show 0 < S - K by omega)
    have hrew :
        (1600000 * 7 * (Hmid : ℝ) * 10 * (Sq : ℝ) +
          2470 * ((Hmid : ℝ) + 1) * 7 * (Hmid : ℝ) * (Lsq : ℝ) * (2 : ℝ) ^ k2) /
        (100 * (Sq : ℝ) * (2 : ℝ) ^ k2) * (((S - 1 : ℕ) : ℝ) / ((S - K : ℕ) : ℝ)) =
        ((1600000 * 7 * (Hmid : ℝ) * 10 * (Sq : ℝ) +
          2470 * ((Hmid : ℝ) + 1) * 7 * (Hmid : ℝ) * (Lsq : ℝ) * (2 : ℝ) ^ k2) * ((S - 1 : ℕ) : ℝ)) /
        (100 * ((S - K : ℕ) : ℝ) * (Sq : ℝ) * (2 : ℝ) ^ k2) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by exact_mod_cast hvDen)]
    have h0 : (((1600000 * 7 * Hmid * 10 * Sq + 2470 * (Hmid + 1) * 7 * Hmid * Lsq * 2 ^ k2) * (S - 1) * vDen : ℕ) : ℝ) ≤
        ((100 * (vDen - vNum) * (S - K) * Sq * 2 ^ k2 : ℕ) : ℝ) := by exact_mod_cast hval_cert
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    linarith only [h0]
  obtain ⟨hExC, hExV⟩ := exclusion_of_surv_frac hK1 hKS (by omega) hpDen hpLe hvDen hvLe hsurv hC_comp hC_valid
  refine ⟨h32, hExC, hExV, fun hRB w hw n L hreal => ?_⟩
  simp only [ExcludedCompBin, Finset.mem_filter] at hw
  have hlo' := (realizesBinWord_excursionPot_lower hw.1 hreal).2.2 B hB1 hRB
  linarith only [hw.2, hlo']

/-- **Pillar 2 Flagship 2A (`wave28a_unconditional_q17_plus_q15_exclusion`):**
**NEW 17× UNCONDITIONAL RECORD** on frozen `Collatz.iter` (`x_min ≥ 6,174,023,681`, zero unproved
hypotheses!) at the semiconvergent `q_17 + q_15 = (182,710,047, 289,588,573)` (`182.7M` odd steps):
excludes **`≥ 98.4%` (`984/1000`) of `CompBin`** AND **`≥ 95.8%` (`958/1000`) of valley-anchored
`ValidCompBin`** via our zero-floor `O(ln S)` half-rate tail! -/
theorem wave28a_unconditional_q17_plus_q15_exclusion :
    UnconditionalTypicalExclusion 182710047 289588573 984 1000 958 1000 :=
  unconditional_of_halfRate_cert (k2 := 26) (b := 29) (by decide +kernel)

/-- **Pillar 2 Flagship 2B (`wave28a_barina_q37_and_q39_plus_q37_exclusions`):**
Under Barina's `RawFloor 71` (`x_min ≥ 2^71 + 1`), our `O(ln S)` full-rate tail:
1. Upgrades **`q_37 = (4,640,282,259,296,926,456, 7,354,673,373,747,273,033)` (`4.64 quintillion`)**
   from Wave 27A's `50.7% CompBin / 0% ValidCompBin` to **`≥ 98.2%` (`982/1000`) `CompBin` AND
   `≥ 95.2%` (`952/1000`) `ValidCompBin`**!
2. Establishes a **NEW 6.4× RECORD** at **`q_39 + q_37 = (32,084,415,465,708,098,409,
   50,852,595,370,705,246,466)` (`32.1 quintillion`)** (where Wave 27A's `3 S √S` tail was vacuous
   by a factor of `10^{14}`!), excluding **`≥ 99.2%` (`992/1000`) `CompBin` AND `≥ 98.0%`
   (`980/1000`) `ValidCompBin`**! -/
theorem wave28a_barina_q37_and_q39_plus_q37_exclusions :
    RawFloorTypicalExclusion 71 4640282259296926456 7354673373747273033 982 1000 952 1000 ∧
    RawFloorTypicalExclusion 71 32084415465708098409 50852595370705246466 992 1000 980 1000 :=
  ⟨rawFloor_of_fullRate_cert (by omega) (k2 := 38) (Hmid := 63) (Lsq := 67) (Sq := 2711950105) (by decide +kernel),
   rawFloor_of_fullRate_cert (by omega) (k2 := 52) (Hmid := 66) (Lsq := 68) (Sq := 7131100572) (by decide +kernel)⟩

end UpgradedTest14Milestones

/-! ## Section 5: Pillar 3 — Structural Forcing on Every Surviving High-Excursion Cycle Word & Honest Dual-Vise Wall -/

section StructuralForcingAndHonestWall

/-- Normalized depth `(maxBinDisc S K b - binDisc S K b i) / K ≥ 0` at position `i : Fin S`. -/
noncomputable def depthAt (S K : ℕ) (b : Fin S → Bool) (i : Fin S) : ℝ :=
  ((maxBinDisc S K b - binDisc S K b i.1 : ℤ) : ℝ) / (K : ℝ)

/-- Count of odd (`true`) positions of `b` at normalized depth strictly below `H`. -/
noncomputable def lowDepthCount (S K : ℕ) (b : Fin S → Bool) (H : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin S => b i = true ∧ depthAt S K b i < H)).card

/-- Count of odd (`true`) positions of `b` in the dyadic depth shell `[d, d + 1)`. -/
noncomputable def shellCount (S K : ℕ) (b : Fin S → Bool) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin S =>
    b i = true ∧ (d : ℝ) ≤ depthAt S K b i ∧ depthAt S K b i < (d : ℝ) + 1)).card

lemma depthAt_nonneg {S K : ℕ} (hS : 0 < S) (b : Fin S → Bool) (i : Fin S) :
    0 ≤ depthAt S K b i := by
  unfold depthAt
  have hle : binDisc S K b i.1 ≤ maxBinDisc S K b := by
    rw [maxBinDisc_eq_sup' hS]
    exact Finset.le_sup' (f := fun t : Fin S => binDisc S K b t.1) (Finset.mem_univ i)
  have hnum : (0 : ℝ) ≤ ((maxBinDisc S K b - binDisc S K b i.1 : ℤ) : ℝ) := by
    exact_mod_cast (sub_nonneg.mpr hle)
  exact div_nonneg hnum (Nat.cast_nonneg K)

lemma excursionPot_eq_sum_depthAt {S K : ℕ} (b : Fin S → Bool) :
    excursionPot S K b =
      ∑ i ∈ Finset.univ.filter (fun i : Fin S => b i = true), (2 : ℝ) ^ (-depthAt S K b i) := rfl

/-- **Pillar 3A — Depth-Cutoff Return-Count Forcing (`excursionPot_lowDepthCount_lower`):**
For EVERY `1 ≤ K ≤ S`, EVERY `b ∈ BinWord S K`, and EVERY cutoff `H : ℝ`:
`excursionPot S K b ≤ lowDepthCount S K b H + K * 2 ^ (-H)`.
In particular, whenever `T ≤ excursionPot S K b`, `T - K * 2 ^ (-H) ≤ lowDepthCount S K b H`. -/
theorem excursionPot_lowDepthCount_lower {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} (hb : b ∈ BinWord S K) (H : ℝ) :
    excursionPot S K b ≤ (lowDepthCount S K b H : ℝ) + (K : ℝ) * (2 : ℝ) ^ (-H) := by
  have hS : 0 < S := by omega
  have hones : onesCount b = K := mem_binWord_iff.mp hb
  rw [excursionPot_eq_sum_depthAt]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin S => depthAt S K b i < H)]
  have hlow :
      ∑ i ∈ (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => depthAt S K b i < H),
        (2 : ℝ) ^ (-depthAt S K b i) ≤ (lowDepthCount S K b H : ℝ) := by
    have hcard : ((Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => depthAt S K b i < H)).card =
        lowDepthCount S K b H := by
      unfold lowDepthCount; congr 1; ext i; simp
    calc _ ≤ ∑ _i ∈ (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => depthAt S K b i < H), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hnn := depthAt_nonneg (K := K) hS b i
          have h1 : (2 : ℝ) ^ (-depthAt S K b i) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hnn])
          simpa using h1
      _ = (lowDepthCount S K b H : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hhigh :
      ∑ i ∈ (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => ¬ depthAt S K b i < H),
        (2 : ℝ) ^ (-depthAt S K b i) ≤ (K : ℝ) * (2 : ℝ) ^ (-H) := by
    have hle_K : ((Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => ¬ depthAt S K b i < H)).card ≤ K := by
      calc _ ≤ (Finset.univ.filter (fun i : Fin S => b i = true)).card := Finset.card_filter_le _ _
        _ = K := hones
    calc _ ≤ ∑ _i ∈ (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => ¬ depthAt S K b i < H),
            (2 : ℝ) ^ (-H) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_filter, not_lt] at hi
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hi.2])
      _ = (((Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => ¬ depthAt S K b i < H)).card : ℝ) *
            (2 : ℝ) ^ (-H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 : ℝ) ^ (-H) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_K) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  linarith only [hlow, hhigh]

/-- **Pillar 3A Corollary (`linear_excursion_forces_dense_lowDepth_arc`):**
At any linear threshold `ε * K ≤ excursionPot S K b` (`0 < ε`) with `2 ^ (-H) ≤ ε / 2`:
1. `(ε / 2) * K ≤ lowDepthCount S K b H` (linear fraction of odd steps at depth `< H`);
2. Whenever `B ≥ 1` satisfies `S + B ≤ B * lowDepthCount S K b H`, there exist TWO distinct odd
   positions `i₁, i₂ : Fin S` at depth `< H` inside a common contiguous window of length `B`
   (`i₁.1 < i₂.1 ∧ i₂.1 < i₁.1 + B`)! -/
theorem linear_excursion_forces_dense_lowDepth_arc {S K : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} (hb : b ∈ BinWord S K) {ε H : ℝ}
    (hlin : ε * (K : ℝ) ≤ excursionPot S K b) (hH : (2 : ℝ) ^ (-H) ≤ ε / 2) :
    (ε / 2) * (K : ℝ) ≤ (lowDepthCount S K b H : ℝ) ∧
    ∀ B : ℕ, 1 ≤ B → S + B ≤ B * lowDepthCount S K b H →
      ∃ i₁ i₂ : Fin S,
        b i₁ = true ∧ depthAt S K b i₁ < H ∧
        b i₂ = true ∧ depthAt S K b i₂ < H ∧
        i₁.1 < i₂.1 ∧ i₂.1 < i₁.1 + B := by
  have h1 := excursionPot_lowDepthCount_lower hK hKS hb H
  have hmul : (K : ℝ) * (2 : ℝ) ^ (-H) ≤ (K : ℝ) * (ε / 2) :=
    mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg K)
  refine ⟨by linarith only [hlin, h1, hmul], fun B hB hSB => ?_⟩
  -- Pigeonhole on `f : i ↦ i.1 / B` mapping `LowSet` into `Finset.range ((S + B - 1) / B)`:
  let LowSet := Finset.univ.filter (fun i : Fin S => b i = true ∧ depthAt S K b i < H)
  let Q : ℕ := (S + B - 1) / B
  have hmaps : ∀ i ∈ LowSet, i.1 / B ∈ Finset.range Q := by
    intro i _
    rw [Finset.mem_range]
    have hi : i.1 < S := i.2
    have hdiv : i.1 / B < (S + B - 1) / B := by
      have h1' : (i.1 / B + 1) * B ≤ S + B - 1 := by
        have hmul_eq : (i.1 / B + 1) * B = B * (i.1 / B) + B := by ring
        have hdm := Nat.div_add_mod i.1 B
        omega
      have h2' := Nat.div_le_div_right (c := B) h1'
      rw [Nat.mul_div_cancel _ (by omega)] at h2'
      omega
    exact hdiv
  have hcard_lt : (Finset.range Q).card < LowSet.card := by
    rw [Finset.card_range]
    change Q < lowDepthCount S K b H
    have hQ_le : Q * B ≤ S + B - 1 := Nat.div_mul_le_self (S + B - 1) B
    by_contra hge; push Not at hge
    have hmul_le : lowDepthCount S K b H * B ≤ Q * B := Nat.mul_le_mul_right B hge
    have hcomm : B * lowDepthCount S K b H = lowDepthCount S K b H * B := mul_comm _ _
    omega
  obtain ⟨a, ha, c, hc, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  simp only [LowSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
  have hval_ne : a.1 ≠ c.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine ⟨a, c, ha.1, ha.2, hc.1, hc.2, hlt, ?_⟩
    have ha_dm := Nat.div_add_mod a.1 B
    have hc_dm := Nat.div_add_mod c.1 B
    rw [heq] at ha_dm
    have hc_m : c.1 % B < B := Nat.mod_lt _ (by omega)
    omega
  · refine ⟨c, a, hc.1, hc.2, ha.1, ha.2, hgt, ?_⟩
    have ha_dm := Nat.div_add_mod a.1 B
    have hc_dm := Nat.div_add_mod c.1 B
    rw [heq] at ha_dm
    have ha_m : a.1 % B < B := Nat.mod_lt _ (by omega)
    omega

/-- **Pillar 3B — Universal Dyadic-Shell Pigeonhole (`excursionPot_dyadic_shell_pigeonhole`):**
Works for **EVERY `T > 0`** (including sublinear `T` at `q_15..q_39`!):
If `b ∈ BinWord S K`, `T ≤ excursionPot S K b`, and `K * 2 ^ (-(D + 1)) ≤ T / 2`, then there exists
an explicit dyadic shell `d ∈ {0, ..., D}` containing at least `(T * 2 ^ d) / (2 * (D + 1))` odd
positions at depth `∈ [d, d + 1)`. -/
theorem excursionPot_dyadic_shell_pigeonhole {S K D : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} (hb : b ∈ BinWord S K) {T : ℝ}
    (hT : T ≤ excursionPot S K b)
    (hD : (K : ℝ) * (2 : ℝ) ^ (-((D : ℝ) + 1)) ≤ T / 2) :
    ∃ d ∈ Finset.range (D + 1),
      (T * (2 : ℝ) ^ d) / (2 * ((D : ℝ) + 1)) ≤ (shellCount S K b d : ℝ) := by
  have hS : 0 < S := by omega
  have hones : onesCount b = K := mem_binWord_iff.mp hb
  -- Split `excursionPot S K b` into `depth < D + 1` (partitioned into shells `0..D`) and `depth ≥ D + 1`:
  let Low := (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => depthAt S K b i < (D : ℝ) + 1)
  let High := (Finset.univ.filter (fun i : Fin S => b i = true)).filter (fun i => ¬ depthAt S K b i < (D : ℝ) + 1)
  have hpart : excursionPot S K b =
      (∑ i ∈ Low, (2 : ℝ) ^ (-depthAt S K b i)) + (∑ i ∈ High, (2 : ℝ) ^ (-depthAt S K b i)) := by
    rw [excursionPot_eq_sum_depthAt]
    exact (Finset.sum_filter_add_sum_filter_not _ (fun i : Fin S => depthAt S K b i < (D : ℝ) + 1) _).symm
  have hHigh_le : ∑ i ∈ High, (2 : ℝ) ^ (-depthAt S K b i) ≤ T / 2 := by
    have hcard : High.card ≤ K := by
      calc High.card ≤ (Finset.univ.filter (fun i : Fin S => b i = true)).card := Finset.card_filter_le _ _
        _ = K := hones
    calc ∑ i ∈ High, (2 : ℝ) ^ (-depthAt S K b i)
        ≤ ∑ _i ∈ High, (2 : ℝ) ^ (-((D : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [High, Finset.mem_filter, not_lt] at hi
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hi.2])
      _ = (High.card : ℝ) * (2 : ℝ) ^ (-((D : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 : ℝ) ^ (-((D : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      _ ≤ T / 2 := hD
  have hLow_ge : T / 2 ≤ ∑ i ∈ Low, (2 : ℝ) ^ (-depthAt S K b i) := by linarith only [hT, hpart, hHigh_le]
  let Shell : ℕ → Finset (Fin S) := fun d =>
    Finset.univ.filter (fun i : Fin S => b i = true ∧ (d : ℝ) ≤ depthAt S K b i ∧ depthAt S K b i < (d : ℝ) + 1)
  have hLow_sub : Low ⊆ (Finset.range (D + 1)).biUnion Shell := by
    intro i hi
    simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hnn := depthAt_nonneg (K := K) hS b i
    set d : ℕ := Nat.floor (depthAt S K b i)
    have hd_le : (d : ℝ) ≤ depthAt S K b i := Nat.floor_le hnn
    have hd_lt : depthAt S K b i < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd_rng : d < D + 1 := by
      have : (d : ℝ) < (D : ℝ) + 1 := lt_of_le_of_lt hd_le hi.2
      have hcast : (d : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; exact this
      exact_mod_cast hcast
    rw [Finset.mem_biUnion]
    exact ⟨d, Finset.mem_range.mpr hd_rng, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hd_le, hd_lt⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (D + 1)) : Set ℕ) Shell := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Shell, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hlt
      linarith only [hi₁.2.2, hi₂.2.1, h1]
    · have h1 : (d₂ : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast hgt
      linarith only [hi₂.2.2, hi₁.2.1, h1]
  have hsum_shells :
      ∑ i ∈ Low, (2 : ℝ) ^ (-depthAt S K b i) ≤
      ∑ d ∈ Finset.range (D + 1), (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by
    calc ∑ i ∈ Low, (2 : ℝ) ^ (-depthAt S K b i)
        ≤ ∑ i ∈ (Finset.range (D + 1)).biUnion Shell, (2 : ℝ) ^ (-depthAt S K b i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hLow_sub fun _ _ _ => le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      _ = ∑ d ∈ Finset.range (D + 1), ∑ i ∈ Shell d, (2 : ℝ) ^ (-depthAt S K b i) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ d ∈ Finset.range (D + 1), (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          calc ∑ i ∈ Shell d, (2 : ℝ) ^ (-depthAt S K b i)
              ≤ ∑ _i ∈ Shell d, (2 : ℝ) ^ (-(d : ℝ)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                simp only [Shell, Finset.mem_filter] at hi
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hi.2.2.1])
            _ = (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have hT2_le : T / 2 ≤ ∑ d ∈ Finset.range (D + 1), (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) :=
    le_trans hLow_ge hsum_shells
  have hne_rng : (Finset.range (D + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ D)⟩
  have hconst_le : ∑ _d ∈ Finset.range (D + 1), (T / (2 * ((D : ℝ) + 1))) ≤
      ∑ d ∈ Finset.range (D + 1), (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    have hrew : ((D + 1 : ℕ) : ℝ) * (T / (2 * ((D : ℝ) + 1))) = T / 2 := by
      push_cast; field_simp [ne_of_gt hD1_pos]
    rw [hrew]; exact hT2_le
  obtain ⟨d, hd, hdg⟩ := Finset.exists_le_of_sum_le hne_rng hconst_le
  refine ⟨d, hd, ?_⟩
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_right hdg (le_of_lt h2d_pos)
  have hcancel : (shellCount S K b d : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) * (2 : ℝ) ^ d = (shellCount S K b d : ℝ) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, mul_assoc, inv_mul_cancel₀ (ne_of_gt h2d_pos), mul_one]
  rw [hcancel] at hmul
  have hL : T / (2 * ((D : ℝ) + 1)) * (2 : ℝ) ^ d = (T * (2 : ℝ) ^ d) / (2 * ((D : ℝ) + 1)) := by ring
  linarith only [hmul, hL]

/-- **Pillar 3B Frozen-`Collatz.iter` Instantiation (`frozen_cycle_dyadic_shell_forcing`):**
Every nontrivial frozen `Collatz.iter` cycle realizing `b ∈ CompBin S K` MUST pile up anomalously
many odd steps in an explicit low-depth dyadic shell `d ≤ D` (both unconditionally with
`x_min ≥ 6,174,023,681` and under `RawFloor B`). -/
theorem frozen_cycle_dyadic_shell_forcing {S K n L D : ℕ} {b : Fin S → Bool}
    (hb : b ∈ CompBin S K) (hreal : RealizesBinWord S K n L b) :
    let T_u : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
    ((K : ℝ) * (2 : ℝ) ^ (-((D : ℝ) + 1)) ≤ T_u / 2 →
      ∃ d ∈ Finset.range (D + 1), (T_u * (2 : ℝ) ^ d) / (2 * ((D : ℝ) + 1)) ≤ (shellCount S K b d : ℝ)) ∧
    ∀ B : ℕ, 1 ≤ B → RawFloor B →
      let T_B : ℝ := 3 * ((2 ^ B + 1 : ℕ) : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) / (2 : ℝ) ^ S
      (K : ℝ) * (2 : ℝ) ^ (-((D : ℝ) + 1)) ≤ T_B / 2 →
        ∃ d ∈ Finset.range (D + 1), (T_B * (2 : ℝ) ^ d) / (2 * ((D : ℝ) + 1)) ≤ (shellCount S K b d : ℝ) := by
  have hlo := realizesBinWord_excursionPot_lower hb hreal
  have hS : 0 < S := by
    by_contra h0; push Not at h0
    have hS0 : S = 0 := by omega
    have h32 : 3 ^ K < 2 ^ S := hlo.1
    rw [hS0] at h32
    have : 1 ≤ 3 ^ K := Nat.one_le_pow K 3 (by decide)
    omega
  have hcomp := (mem_compBin_iff hS).mp hb
  have hK1 : 1 ≤ K := by
    rw [← hcomp.1]
    have hmem0 : (⟨0, hS⟩ : Fin S) ∈ Finset.univ.filter (fun i : Fin S => b i = true) := by
      simp [hcomp.2]
    exact Finset.card_pos.mpr ⟨⟨0, hS⟩, hmem0⟩
  have hKS : K ≤ S := le_of_lt (by
    have h32 : 3 ^ K < 2 ^ S := hlo.1
    by_contra hge; push Not at hge
    have h1 : 2 ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hge
    have h2 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    omega)
  have hbW : b ∈ BinWord S K := mem_binWord_iff.mpr hcomp.1
  refine ⟨fun hD => excursionPot_dyadic_shell_pigeonhole hK1 hKS hbW hlo.2.1 hD,
    fun B hB1 hRB hD => excursionPot_dyadic_shell_pigeonhole hK1 hKS hbW (hlo.2.2 B hB1 hRB) hD⟩

/-- **Pillar 3C — Direct Coupling From Bounded Low-Depth Return Gaps to Global Discrepancy
(`bounded_return_gap_bounds_discrepancy`):**
If every position `t ≤ S` lies within distance `B` of some position `s : Fin S` at depth `≤ H`,
then global two-sided discrepancy `maxBinDisc S K b - binDisc S K b t` is uniformly bounded by
`H * K + B * S` (i.e. normalized depth everywhere is `≤ H + B * (S / K)`!). -/
theorem bounded_return_gap_bounds_discrepancy {S K B : ℕ} (hK : 1 ≤ K) (hKS : K ≤ S)
    {b : Fin S → Bool} {H : ℝ}
    (hgap : ∀ t : ℕ, t ≤ S → ∃ s : Fin S, t ≤ s.1 + B ∧ s.1 ≤ t + B ∧ depthAt S K b s ≤ H) :
    ∀ t : ℕ, t ≤ S → ((maxBinDisc S K b - binDisc S K b t : ℤ) : ℝ) ≤ H * (K : ℝ) + (B : ℝ) * (S : ℝ) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  -- 1-Lipschitz step bound on `binDisc`: `|binDisc S K b t₁ - binDisc S K b t₂| ≤ |t₁ - t₂| * S`:
  have hstep : ∀ a c : ℕ, a ≤ c → c ≤ S →
      binDisc S K b a - binDisc S K b c ≤ ((c - a : ℕ) : ℤ) * (S : ℤ) ∧
      binDisc S K b c - binDisc S K b a ≤ ((c - a : ℕ) : ℤ) * (S : ℤ) := by
    intro a c hac hcS
    have hdiff_ones : onesBefore b a ≤ onesBefore b c ∧ onesBefore b c ≤ onesBefore b a + (c - a) := by
      unfold onesBefore
      constructor
      · exact Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨by omega, hi.2⟩
      · have hsub : Finset.univ.filter (fun i : Fin S => i.1 < c ∧ b i = true) ⊆
            Finset.univ.filter (fun i : Fin S => i.1 < a ∧ b i = true) ∪
            Finset.univ.filter (fun i : Fin S => a ≤ i.1 ∧ i.1 < c) := by
          intro i hi; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
          by_cases h : i.1 < a
          · exact Or.inl ⟨h, hi.2⟩
          · exact Or.inr ⟨by omega, hi.1⟩
        have hmid_card : (Finset.univ.filter (fun i : Fin S => a ≤ i.1 ∧ i.1 < c)).card ≤ c - a := by
          have hbij : (Finset.univ.filter (fun i : Fin S => a ≤ i.1 ∧ i.1 < c)).card = (Finset.Ico a c).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_Ico.mpr hi
            · intro _ _ _ _ h; exact Fin.ext h
            · intro n hn; rw [Finset.mem_Ico] at hn
              exact ⟨⟨n, by omega⟩, by simp [hn.1, hn.2], rfl⟩
          rw [hbij, Nat.card_Ico]
        calc _ ≤ (Finset.univ.filter (fun i : Fin S => i.1 < a ∧ b i = true) ∪
                  Finset.univ.filter (fun i : Fin S => a ≤ i.1 ∧ i.1 < c)).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun i : Fin S => i.1 < a ∧ b i = true)).card +
              (Finset.univ.filter (fun i : Fin S => a ≤ i.1 ∧ i.1 < c)).card := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter (fun i : Fin S => i.1 < a ∧ b i = true)).card + (c - a) :=
              Nat.add_le_add_left hmid_card _
    unfold binDisc
    have hca : ((c - a : ℕ) : ℤ) = (c : ℤ) - (a : ℤ) := Nat.cast_sub hac
    have hKSZ : (K : ℤ) ≤ (S : ℤ) := by exact_mod_cast hKS
    have h1 : (onesBefore b c : ℤ) - (onesBefore b a : ℤ) ≤ ((c - a : ℕ) : ℤ) := by omega
    have h2 : (0 : ℤ) ≤ (onesBefore b c : ℤ) - (onesBefore b a : ℤ) := by omega
    have h3 : ((c : ℤ) - (a : ℤ)) * (K : ℤ) ≤ ((c - a : ℕ) : ℤ) * (S : ℤ) := by
      rw [← hca]; exact mul_le_mul_of_nonneg_left hKSZ (by positivity)
    have h4 : ((onesBefore b c : ℤ) - (onesBefore b a : ℤ)) * (S : ℤ) ≤ ((c - a : ℕ) : ℤ) * (S : ℤ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 : (0 : ℤ) ≤ ((c : ℤ) - (a : ℤ)) * (K : ℤ) := mul_nonneg (by omega) (by positivity)
    have h6 : (0 : ℤ) ≤ ((onesBefore b c : ℤ) - (onesBefore b a : ℤ)) * (S : ℤ) :=
      mul_nonneg h2 (by positivity)
    constructor <;> nlinarith only [h3, h4, h5, h6]
  intro t ht
  obtain ⟨s, hts, hst, hdep⟩ := hgap t ht
  have hs_dep : ((maxBinDisc S K b - binDisc S K b s.1 : ℤ) : ℝ) ≤ H * (K : ℝ) := by
    unfold depthAt at hdep
    exact (div_le_iff₀ hKR).mp hdep
  have hlip : ((binDisc S K b s.1 - binDisc S K b t : ℤ) : ℝ) ≤ (B : ℝ) * (S : ℝ) := by
    by_cases hle : t ≤ s.1
    · have h1 := (hstep t s.1 hle (le_of_lt s.2)).2
      have h2 : ((s.1 - t : ℕ) : ℤ) * (S : ℤ) ≤ (B : ℤ) * (S : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.1 - t ≤ B by omega)) (by positivity)
      exact_mod_cast (le_trans h1 h2)
    · have h1 := (hstep s.1 t (by omega) ht).1
      have h2 : ((t - s.1 : ℕ) : ℤ) * (S : ℤ) ≤ (B : ℤ) * (S : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show t - s.1 ≤ B by omega)) (by positivity)
      exact_mod_cast (le_trans h1 h2)
  have hadd : ((maxBinDisc S K b - binDisc S K b t : ℤ) : ℝ) =
      ((maxBinDisc S K b - binDisc S K b s.1 : ℤ) : ℝ) + ((binDisc S K b s.1 - binDisc S K b t : ℤ) : ℝ) := by
    push_cast; ring
  linarith only [hadd, hs_dep, hlip]

/-! #### Explicit Sturmian-Cluster Escape Word & Honest Dual-Vise Wall (`wave28a_honest_wall`) -/

/-- Explicit cluster-escape word `sturmClusterWord S K m`:
A Sturmian balanced prefix of length `L = 8 * m` (with `onesBefore t = ⌈t * K / S⌉` staying at
depth `< 2`), followed by ALL remaining `K - ⌈L * K / S⌉` ones in one block (plunging to a
macroscopic valley of depth `≥ K / 4`), followed by zeros returning to `0`. -/
def sturmClusterWord (S K m : ℕ) : Fin S → Bool :=
  let L := 8 * m
  let c : ℕ → ℕ := fun t => (t * K + S - 1) / S
  fun i =>
    if i.1 < L then decide (c (i.1 + 1) = c i.1 + 1)
    else if i.1 < L + (K - c L) then true
    else false

lemma sturmClusterWord_properties {S K m : ℕ} (hC : Corridor28 S K) (hm1 : 1 ≤ m) (h16m : 16 * m ≤ K) :
    let w := sturmClusterWord S K m
    w ∈ CompBin S K ∧
    maxBinDisc S K w = 0 ∧
    (m : ℝ) ≤ excursionPot S K w ∧
    ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t := by
  have hKS := corridor28_K_lt_S hC
  have hS : 0 < S := by omega
  have hS_lt_2K : S < 2 * K := by rcases hC with ⟨_, _, hhi⟩; omega
  have hSK_ge : K ≤ 2 * (S - K) := by rcases hC with ⟨_, hlo, _⟩; omega
  let L : ℕ := 8 * m
  let c : ℕ → ℕ := fun t => (t * K + S - 1) / S
  let w : Fin S → Bool := sturmClusterWord S K m
  have hc0 : c 0 = 0 := by dsimp only [c]; exact Nat.div_eq_of_lt (by omega)
  have hc1 : c 1 = 1 := by
    dsimp only [c]
    have h1 : 1 * K + S - 1 = S + (K - 1) := by omega
    rw [h1, Nat.add_div_left _ hS, Nat.div_eq_of_lt (by omega)]
  have hc_step : ∀ t : ℕ, c (t + 1) = c t ∨ c (t + 1) = c t + 1 := by
    intro t; dsimp only [c]
    have hadd : (t + 1) * K = t * K + K := by ring
    have hle : t * K + S - 1 ≤ (t + 1) * K + S - 1 := by omega
    have hge := Nat.div_le_div_right (c := S) hle
    have hlt : (t + 1) * K + S - 1 < (t * K + S - 1) + S := by omega
    have hup : ((t + 1) * K + S - 1) / S ≤ (t * K + S - 1) / S + 1 := by
      have h1 : (t * K + S - 1 + S) / S = (t * K + S - 1) / S + 1 := Nat.add_div_right _ hS
      rw [← h1]; exact Nat.div_le_div_right (le_of_lt hlt)
    omega
  have hcL_le : c L ≤ L := by
    dsimp only [c]
    have h1 : L * K ≤ L * S := Nat.mul_le_mul_left L (le_of_lt hKS)
    have h2 : (L + 1) * S = L * S + S := by ring
    have h3 : L * K + S - 1 < (L + 1) * S := by omega
    have h4 : (L * K + S - 1) / S < L + 1 := (Nat.div_lt_iff_lt_mul hS).mpr h3
    omega
  have hcL_ge : 4 * m ≤ c L := by
    dsimp only [c]
    have h1 : 4 * m * S < 8 * m * K := by nlinarith only [hS_lt_2K, hm1]
    have h2 : 4 * m * S ≤ L * K + S - 1 := by dsimp only [L]; omega
    exact (Nat.le_div_iff_mul_le hS).mpr h2
  have hLK_le_S : L + (K - c L) ≤ S := by
    have : L - c L ≤ 4 * m := by omega
    have : 2 * (L - c L) ≤ K := by omega
    omega
  -- Exact `onesBefore w t`:
  have hones_le_L : ∀ t : ℕ, t ≤ L → onesBefore w t = c t := by
    intro t
    induction t with
    | zero => intro _; rw [onesBefore_zero, hc0]
    | succ t ih =>
      intro ht
      rw [onesBefore_succ w (by omega), ih (by omega)]
      have hbit : w ⟨t, by omega⟩ = decide (c (t + 1) = c t + 1) := by
        dsimp only [w, sturmClusterWord]
        split_ifs with hlt
        · rfl
        · exfalso; exact hlt (by omega)
        · exfalso; exact hlt (by omega)
      rw [hbit]
      rcases hc_step t with h0 | h1
      · have hne : decide (c (t + 1) = c t + 1) = false := decide_eq_false (by omega)
        rw [hne]; simp [h0]
      · simp [h1]
  have hones_mid : ∀ t : ℕ, L ≤ t → t ≤ L + (K - c L) → onesBefore w t = c L + (t - L) := by
    intro t hLt htU
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLt
    induction d with
    | zero => simpa using hones_le_L L (le_refl L)
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      rw [show L + (d + 1) = (L + d) + 1 by omega, onesBefore_succ w (by omega), hprev]
      have hbit : w ⟨L + d, by omega⟩ = true := by
        dsimp only [w, sturmClusterWord]
        split_ifs with h1 h2
        · exfalso; omega
        · rfl
        · exfalso; exact h2 (by dsimp only [L, c] at *; omega)
      rw [hbit]; simp; omega
  have hones_hi : ∀ t : ℕ, L + (K - c L) ≤ t → t ≤ S → onesBefore w t = K := by
    intro t hLt htS
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLt
    induction d with
    | zero =>
      have h1 := hones_mid (L + (K - c L)) (by omega) (le_refl _)
      have h2 : c L + (L + (K - c L) - L) = K := by omega
      rw [h2] at h1; exact h1
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      rw [show L + (K - c L) + (d + 1) = (L + (K - c L) + d) + 1 by omega,
          onesBefore_succ w (by omega), hprev]
      have hbit : w ⟨L + (K - c L) + d, by omega⟩ = false := by
        dsimp only [w, sturmClusterWord]
        split_ifs with h1 h2
        · exfalso; omega
        · exfalso; dsimp only [L, c] at *; omega
        · rfl
      rw [hbit]; simp
  have honesCount : onesCount w = K := by
    rw [← onesBefore_eq_onesCount w (le_refl S)]; exact hones_hi S hLK_le_S (le_refl S)
  have hw0 : w ⟨0, hS⟩ = true := by
    dsimp only [w, sturmClusterWord]
    split_ifs with h1
    · exact decide_eq_true (by change c 1 = c 0 + 1; rw [hc0, hc1])
    · exfalso; omega
    · exfalso; omega
  have hmem : w ∈ CompBin S K := (mem_compBin_iff hS).mpr ⟨honesCount, hw0⟩
  have hnonpos : ∀ t : ℕ, t ≤ S → binDisc S K w t ≤ 0 := by
    intro t ht
    unfold binDisc
    by_cases h1 : t ≤ L
    · rw [hones_le_L t h1]
      have hdiv : t * K ≤ c t * S := by
        dsimp only [c]
        have hdm := Nat.div_add_mod (t * K + S - 1) S
        have hmod : (t * K + S - 1) % S < S := Nat.mod_lt _ hS
        have hmul_comm : S * ((t * K + S - 1) / S) = ((t * K + S - 1) / S) * S := mul_comm _ _
        omega
      have hdivZ : (t : ℤ) * (K : ℤ) ≤ (c t : ℤ) * (S : ℤ) := by exact_mod_cast hdiv
      linarith only [hdivZ]
    · by_cases h2 : t ≤ L + (K - c L)
      · rw [hones_mid t (by omega) h2]
        have hdivL : L * K ≤ c L * S := by
          dsimp only [c]
          have hdm := Nat.div_add_mod (L * K + S - 1) S
          have hmod : (L * K + S - 1) % S < S := Nat.mod_lt _ hS
          have hmul_comm : S * ((L * K + S - 1) / S) = ((L * K + S - 1) / S) * S := mul_comm _ _
          omega
        have h1' : (t - L) * K ≤ (t - L) * S := Nat.mul_le_mul_left (t - L) (le_of_lt hKS)
        have h2' : t * K = L * K + (t - L) * K := by
          rw [← add_mul, Nat.add_sub_of_le (by omega)]
        have h3' : (c L + (t - L)) * S = c L * S + (t - L) * S := by ring
        have hsub : t * K ≤ (c L + (t - L)) * S := by omega
        have hsubZ : (t : ℤ) * (K : ℤ) ≤ ((c L + (t - L) : ℕ) : ℤ) * (S : ℤ) := by exact_mod_cast hsub
        linarith only [hsubZ]
      · rw [hones_hi t (by omega) ht]
        have : t * K ≤ K * S := by nlinarith
        have hZ : (t : ℤ) * (K : ℤ) ≤ (K : ℤ) * (S : ℤ) := by exact_mod_cast this
        linarith only [hZ]
  have hmax0 : maxBinDisc S K w = 0 := by
    rw [maxBinDisc_eq_sup' hS]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => hnonpos i.1 (le_of_lt i.2)
    · have h0 : binDisc S K w 0 = 0 := by unfold binDisc; rw [onesBefore_zero]; ring
      rw [← h0]; exact Finset.le_sup' (f := fun t : Fin S => binDisc S K w t.1) (Finset.mem_univ ⟨0, hS⟩)
  -- Lower bound `excursionPot S K w ≥ m`:
  have hex_ge : (m : ℝ) ≤ excursionPot S K w := by
    rw [excursionPot_eq_sum_depthAt]
    let Pref := Finset.univ.filter (fun i : Fin S => i.1 < L ∧ w i = true)
    have hsub : Pref ⊆ Finset.univ.filter (fun i : Fin S => w i = true) :=
      fun i hi => by simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
    have hcard_pref : Pref.card = c L := by
      change onesBefore w L = c L; exact hones_le_L L (le_refl L)
    have hterm_ge : ∀ i ∈ Pref, (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-depthAt S K w i) := by
      intro i hi
      simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hdep_le2 : depthAt S K w i ≤ 2 := by
        unfold depthAt
        rw [hmax0, zero_sub]
        have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hC.1
        rw [div_le_iff₀ hKR]
        unfold binDisc
        rw [hones_le_L i.1 (le_of_lt hi.1)]
        have hup : c i.1 * S ≤ i.1 * K + S - 1 := Nat.div_mul_le_self (i.1 * K + S - 1) S
        have hup2 : c i.1 * S ≤ i.1 * K + 2 * K := by omega
        have hZ : (c i.1 : ℤ) * (S : ℤ) - (i.1 : ℤ) * (K : ℤ) ≤ 2 * (K : ℤ) := by omega
        have hR : ((c i.1 : ℤ) * (S : ℤ) - (i.1 : ℤ) * (K : ℤ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hZ
        push_cast at hR ⊢; linarith only [hR]
      have hpow : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-depthAt S K w i) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hdep_le2])
      have h14 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      rw [h14] at hpow; exact hpow
    calc (m : ℝ) = (4 * (m : ℝ)) * (1 / 4 : ℝ) := by ring
      _ ≤ (c L : ℝ) * (1 / 4 : ℝ) := by
          have hcR : (4 * m : ℝ) ≤ (c L : ℝ) := by exact_mod_cast hcL_ge
          linarith only [hcR]
      _ = ∑ _i ∈ Pref, (1 / 4 : ℝ) := by rw [Finset.sum_const, hcard_pref, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Pref, (2 : ℝ) ^ (-depthAt S K w i) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin S => w i = true), (2 : ℝ) ^ (-depthAt S K w i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  -- Macroscopic deep valley at `t := L + (K - c L)`:
  have hvalley : ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t := by
    have ht_lt : L + (K - c L) < S := by
      have : 2 * (S - K) ≥ K := hSK_ge
      have : L - c L ≤ 4 * m := by omega
      omega
    refine ⟨⟨L + (K - c L), ht_lt⟩, ?_⟩
    unfold depthAt
    rw [hmax0, zero_sub]
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hC.1
    rw [le_div_iff₀ hKR]
    unfold binDisc
    rw [hones_mid (L + (K - c L)) (by omega) (le_refl _)]
    have hK_eq : c L + (L + (K - c L) - L) = K := by omega
    rw [hK_eq]
    have hgap4 : K ≤ 4 * (S - (L + (K - c L))) := by
      have : L - c L ≤ 4 * m := by omega
      omega
    have hK2 : K * K ≤ 4 * (K * S - (L + (K - c L)) * K) := by
      have hfac : K * S - (L + (K - c L)) * K = (S - (L + (K - c L))) * K := by
        rw [Nat.sub_mul, mul_comm K S]
      rw [hfac]
      have hprod := Nat.mul_le_mul_right K hgap4
      linarith only [hprod]
    have hZ : (K : ℝ) * (K : ℝ) ≤ 4 * ((K : ℝ) * (S : ℝ) - ((L + (K - c L) : ℕ) : ℝ) * (K : ℝ)) := by
      have hle : (L + (K - c L)) * K ≤ K * S := by nlinarith only [hLK_le_S]
      have hN : ((K * K : ℕ) : ℝ) ≤ ((4 * (K * S - (L + (K - c L)) * K) : ℕ) : ℝ) := by exact_mod_cast hK2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul] at hN
      push_cast at hN ⊢; linarith only [hN]
    push_cast at hZ ⊢; linarith only [hZ]
  exact ⟨hmem, hmax0, hex_ge, hvalley⟩

/-- **Pillar 3D — Honest Dual-Vise Wall (`wave28a_honest_wall`):**
Explicitly records what STILL escapes Wave 28A's `O(ln S)` exponential tails and structural forcing:
1. **Cluster-Escape Words (All Corridor `(K, S)` & Sublinear `m ≤ K / 16`):**
   `sturmClusterWord S K m` lies in `CompBin S K` with `maxBinDisc = 0`, escapes `excursionPot < m`,
   AND simultaneously plunges to a macroscopic valley of depth `≥ K / 4` (escaping uniform bounded-
   discrepancy exclusions).
2. **Unconditional `q_21 = (6,586,818,670, 10,439,860,591)` Exact Shutoff (reusing Wave 27A):**
   `T_uncond(q_21) < 1`, so `ExcludedCompBin = ∅` (zero words excluded by any `excursionPot < T` tail!).
3. **Unconditional `q_17` (`171.9M`) & `RawFloor 71` `q_39` (`27.4Q`) Constant-Prefactor Wall:**
   At `q_17` (`T_0 ≈ 33.14`) and `RawFloor 71` `q_39` (`T_0 ≈ 71.59`), the `O(ln S)` full-rate tail
   prefactor `1600000 * ln S * exp(-(7/50) * T)` still exceeds `1`! -/
theorem wave28a_honest_wall :
    (∀ {S K m : ℕ}, Corridor28 S K → 1 ≤ m → 16 * m ≤ K →
      let w := sturmClusterWord S K m
      w ∈ CompBin S K ∧ maxBinDisc S K w = 0 ∧ (m : ℝ) ≤ excursionPot S K w ∧
      ∃ t : Fin S, (1 / 4 : ℝ) * (K : ℝ) ≤ depthAt S K w t) ∧
    (let K21 := 6586818670
     let S21 := 10439860591
     let T21 : ℝ := 3 * (6174023681 : ℝ) * ((2 ^ S21 - 3 ^ K21 : ℕ) : ℝ) / (2 : ℝ) ^ S21
     T21 < 1 ∧ ExcludedCompBin S21 K21 T21 = ∅) ∧
    (1 < 1600000 * Real.log (272500658 : ℝ) * Real.exp (-(7 / 50 : ℝ) * 34) ∧
     1 < 1600000 * Real.log (43497921996957973433 : ℝ) * Real.exp (-(7 / 50 : ℝ) * 72)) := by
  refine ⟨fun hC hm1 h16m => sturmClusterWord_properties hC hm1 h16m, wave27a_honest_wall.2.1, ?_⟩
  -- Constant-prefactor wall at `q_17` (`T ≤ 34`) and `q_39` (`T ≤ 72`):
  have hlog2_ge : (69 / 100 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hq17_log : 19 ≤ Real.log (272500658 : ℝ) := by
    have h1 : (2 : ℝ) ^ (28 : ℕ) ≤ (272500658 : ℝ) := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, hlog2_ge]
  have hq17_exp : 1 / (2 : ℝ) ^ (7 : ℕ) ≤ Real.exp (-(7 / 50 : ℝ) * 34) := by
    have harg : -(((7 : ℕ) : ℝ) * Real.log 2) ≤ -(7 / 50 : ℝ) * 34 := by push_cast; linarith only [hlog2_ge]
    calc 1 / (2 : ℝ) ^ (7 : ℕ) = (Real.exp (((7 : ℕ) : ℝ) * Real.log 2))⁻¹ := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
      _ = Real.exp (-(((7 : ℕ) : ℝ) * Real.log 2)) := (Real.exp_neg _).symm
      _ ≤ Real.exp (-(7 / 50 : ℝ) * 34) := Real.exp_le_exp.mpr harg
  have hq39_log : 44 ≤ Real.log (43497921996957973433 : ℝ) := by
    have h1 : (2 : ℝ) ^ (65 : ℕ) ≤ (43497921996957973433 : ℝ) := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, hlog2_ge]
  have hq39_exp : 1 / (2 : ℝ) ^ (15 : ℕ) ≤ Real.exp (-(7 / 50 : ℝ) * 72) := by
    have harg : -(((15 : ℕ) : ℝ) * Real.log 2) ≤ -(7 / 50 : ℝ) * 72 := by push_cast; linarith only [hlog2_ge]
    calc 1 / (2 : ℝ) ^ (15 : ℕ) = (Real.exp (((15 : ℕ) : ℝ) * Real.log 2))⁻¹ := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div]
      _ = Real.exp (-(((15 : ℕ) : ℝ) * Real.log 2)) := (Real.exp_neg _).symm
      _ ≤ Real.exp (-(7 / 50 : ℝ) * 72) := Real.exp_le_exp.mpr harg
  constructor
  · have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hq17_log (by norm_num : (0 : ℝ) ≤ 1600000))
      hq17_exp (by positivity) (by positivity)
    linarith only [h1]
  · have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hq39_log (by norm_num : (0 : ℝ) ≤ 1600000))
      hq39_exp (by positivity) (by positivity)
    linarith only [h1]

end StructuralForcingAndHonestWall

/-! ## Axiom Audit for Every Public Theorem -/

#print axioms binomial_mode_upper_bound
#print axioms fwd_survival_exp_le
#print axioms rev_survival_exp_le
#print axioms excursionPot_logS_halfRate_tail
#print axioms excursionPot_logS_fullRate_tail
#print axioms wave28a_unconditional_q17_plus_q15_exclusion
#print axioms wave28a_barina_q37_and_q39_plus_q37_exclusions
#print axioms excursionPot_lowDepthCount_lower
#print axioms linear_excursion_forces_dense_lowDepth_arc
#print axioms excursionPot_dyadic_shell_pigeonhole
#print axioms frozen_cycle_dyadic_shell_forcing
#print axioms bounded_return_gap_bounds_discrepancy
#print axioms wave28a_honest_wall

end Collatz.Wave28.SFreeExcursionTailAndForcing
