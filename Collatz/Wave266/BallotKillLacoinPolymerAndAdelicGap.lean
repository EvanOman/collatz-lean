import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wave 266 — Ballot-Safe Zero-Penalty Kill, Complex-Phase Polymer Localization & Pair-Tilt,
# Single-Slab Cauchy–Schwarz / S-Unit Resonance Freedom, & Adelic Ruelle–Lasota–Yorke Spectral Gap

This standalone module (`Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap`)
formalizes 12 top-level theorems across three pillars, 100% unconditionally (zero `sorry`,
zero `admit`, zero `native_decide`, zero custom axioms, zero floating-point grid bins,
standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Pillar 1 — Zero-Ridout `E_1(L)` Ballot-Safe Swap & Zero-Penalty 2-Step Kill Backward Induction:**
   - `theorem_ballot_safe_swap_invariance_EKL`
   - `theorem_ballot_two_step_kill_margin_and_rho_sq`
   - `theorem_ballot_zero_penalty_backward_induction`

2. **Pillar 2 — Complex-Phase Polymer Strong Disorder, 2-Replica Bound State, Spike-Plus-Sea Refutation,
   & Single-Slab `n^{1/3}` Reduction:**
   - `theorem_polymer_2replica_exact_bound_state`
   - `theorem_polymer_spike_plus_sea_ratio_identity`
   - `theorem_lacoin_pair_tilt_exact_offdiag_vanishing`
   - `theorem_lacoin_elem_power_and_bessel_tail`
   - `theorem_sol_single_slab_cauchy_schwarz_and_sunit_3term_free`

3. **Pillar 3 — Adelic Positivity-Cut Ruelle–Lasota–Yorke Spectral Gap, `q = 4` Sign Flip,
   & Exact `S`-Adelic Scaling Conjugacy No-Go:**
   - `theorem_mellin_q4_sign_flip_and_5x_supermartingale`
   - `theorem_adelic_2adic_level_nilpotency`
   - `theorem_adelic_holder_wasserstein_contraction`
   - `theorem_s_adelic_scaling_conjugacy_3x_plus_c`
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap

open scoped BigOperators
open Classical
open MeasureTheory Filter Topology

/-! ============================================================================================
## PILLAR 1 — ZERO-RIDOUT `E_1(L)` BALLOT-SAFE SWAP & ZERO-PENALTY 2-STEP KILL BACKWARD INDUCTION
============================================================================================ -/

section Pillar1BallotKill

/-- Critical Terras slope `θ = log_2 3 = log 3 / log 2`. -/
noncomputable def thetaLog : ℝ := Real.log 3 / Real.log 2

/-- Critical geometric parameter `p_c = log_3 2 = log 2 / log 3`. -/
noncomputable def pCrit : ℝ := Real.log 2 / Real.log 3

/-- Critical pair-sum-3 probability `q_3(p_c) = 2 p_c^2 (1 - p_c)`. -/
noncomputable def q3Crit : ℝ := 2 * pCrit ^ 2 * (1 - pCrit)

/-- Unconstrained critical contraction base `ρ_* = 1 - q_3(p_c) / 4`. -/
noncomputable def rhoStar : ℝ := 1 - (1 / 2 : ℝ) * pCrit ^ 2 * (1 - pCrit)

/-- Prefix partial sum `S_m(b) = ∑_{j=0}^{m-1} b_j`. -/
def partialSum (b : ℕ → ℕ) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, b j

/-- Reversed ballot height `H_m^{rev}(b) = (K θ - L) + a_last + S_m(b) - (m + 1) θ`. -/
noncomputable def H_rev (K L a_last : ℕ) (b : ℕ → ℕ) (m : ℕ) : ℝ :=
  ((K : ℝ) * thetaLog - (L : ℝ)) + (a_last : ℝ) + (partialSum b m : ℝ) -
    ((m + 1 : ℕ) : ℝ) * thetaLog

/-- `(K, L)`-independent shifted walk `W_t^{(u)} = u θ + a_last + S_{2t}(b) - (2t + 1) θ`. -/
noncomputable def W_walk (u a_last : ℕ) (b : ℕ → ℕ) (t : ℕ) : ℝ :=
  (u : ℝ) * thetaLog + (a_last : ℝ) + (partialSum b (2 * t) : ℝ) -
    ((2 * t + 1 : ℕ) : ℝ) * thetaLog

/-- Adjacent-pair swap `(b_{2t}, b_{2t+1}) ↦ (b_{2t+1}, b_{2t})`. -/
def swapPair (b : ℕ → ℕ) (t : ℕ) : ℕ → ℕ :=
  fun m => if m = 2 * t then b (2 * t + 1) else if m = 2 * t + 1 then b (2 * t) else b m

/-- Exact Terras ballot slice membership `E_K(L)` in zero-overshoot reversed coordinates. -/
def inEKL (K L a_last : ℕ) (b : ℕ → ℕ) : Prop :=
  1 ≤ a_last ∧
  (∀ m < K - 1, 1 ≤ b m) ∧
  a_last + partialSum b (K - 1) = L ∧
  (∀ m < K - 1, 0 < H_rev K L a_last b m)

private lemma swapPair_involutive (b : ℕ → ℕ) (t : ℕ) : swapPair (swapPair b t) t = b := by
  funext m
  unfold swapPair
  by_cases h1 : m = 2 * t
  · subst h1; simp
  · by_cases h2 : m = 2 * t + 1
    · subst h2; simp
    · simp [h1, h2]

private lemma partialSum_swapPair_of_ne (b : ℕ → ℕ) (t m : ℕ) (hm : m ≠ 2 * t + 1) :
    partialSum (swapPair b t) m = partialSum b m := by
  unfold partialSum
  by_cases hle : m ≤ 2 * t
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    unfold swapPair
    have h1 : j ≠ 2 * t := by omega
    have h2 : j ≠ 2 * t + 1 := by omega
    simp [h1, h2]
  · have hge : 2 * t + 2 ≤ m := by omega
    have hsub : ∀ f : ℕ → ℕ,
        ∑ j ∈ Finset.range m, f j =
          (∑ j ∈ Finset.range (2 * t), f j) + f (2 * t) + f (2 * t + 1) +
            ∑ j ∈ Finset.Ico (2 * t + 2) m, f j := by
      intro f
      have h1 : ∑ j ∈ Finset.range m, f j =
          (∑ j ∈ Finset.range (2 * t + 2), f j) + ∑ j ∈ Finset.Ico (2 * t + 2) m, f j := by
        rw [Finset.sum_range_add_sum_Ico _ hge]
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsub (swapPair b t), hsub b]
    have hpre : ∑ j ∈ Finset.range (2 * t), swapPair b t j = ∑ j ∈ Finset.range (2 * t), b j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < 2 * t := Finset.mem_range.mp hj
      unfold swapPair
      have h1 : j ≠ 2 * t := by omega
      have h2 : j ≠ 2 * t + 1 := by omega
      simp [h1, h2]
    have hpost : ∑ j ∈ Finset.Ico (2 * t + 2) m, swapPair b t j =
        ∑ j ∈ Finset.Ico (2 * t + 2) m, b j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjge : 2 * t + 2 ≤ j := (Finset.mem_Ico.mp hj).1
      unfold swapPair
      have h1 : j ≠ 2 * t := by omega
      have h2 : j ≠ 2 * t + 1 := by omega
      simp [h1, h2]
    have h0 : swapPair b t (2 * t) = b (2 * t + 1) := by unfold swapPair; simp
    have h1 : swapPair b t (2 * t + 1) = b (2 * t) := by unfold swapPair; simp
    rw [hpre, hpost, h0, h1]
    omega

private lemma partialSum_swapPair_mid (b : ℕ → ℕ) (t : ℕ) :
    partialSum (swapPair b t) (2 * t + 1) = partialSum b (2 * t) + b (2 * t + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ]
  have hpre : ∑ j ∈ Finset.range (2 * t), swapPair b t j = ∑ j ∈ Finset.range (2 * t), b j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < 2 * t := Finset.mem_range.mp hj
    unfold swapPair
    have h1 : j ≠ 2 * t := by omega
    have h2 : j ≠ 2 * t + 1 := by omega
    simp [h1, h2]
  have hmid : swapPair b t (2 * t) = b (2 * t + 1) := by unfold swapPair; simp
  rw [hpre, hmid]

/-- **Theorem 1 (Wave 265B — Exact Ballot-Safe Swap Invariance on `E_K(L)`).**
Whenever `b_{2t} + b_{2t+1} = 3`, `1 ≤ b_{2t}`, `1 ≤ b_{2t+1}`, `δ_L = K θ - L - u θ > 0`, and
`W_t^{(u)} ≥ θ - 1`, swapping `(b_{2t}, b_{2t+1}) = (1, 2) ↔ (2, 1)` leaves `H_rev` unchanged at
every `m ≠ 2t + 1`, keeps `H_rev(2t + 1) > 0`, and preserves the exact Terras ballot set `E_K(L)`
identically. -/
theorem theorem_ballot_safe_swap_invariance_EKL
    (K L u a_last t : ℕ) (b : ℕ → ℕ)
    (ht : 2 * t + 1 < K - 1)
    (hdelta : 0 < ((K : ℝ) * thetaLog - (L : ℝ)) - (u : ℝ) * thetaLog)
    (hb_pos0 : 1 ≤ b (2 * t)) (hb_pos1 : 1 ≤ b (2 * t + 1))
    (hpair : b (2 * t) + b (2 * t + 1) = 3)
    (hsafe : thetaLog - 1 ≤ W_walk u a_last b t) :
    ((b (2 * t) = 1 ∧ b (2 * t + 1) = 2) ∨ (b (2 * t) = 2 ∧ b (2 * t + 1) = 1)) ∧
    swapPair b t (2 * t) + swapPair b t (2 * t + 1) = 3 ∧
    (∀ m, m ≠ 2 * t + 1 → H_rev K L a_last (swapPair b t) m = H_rev K L a_last b m) ∧
    0 < H_rev K L a_last (swapPair b t) (2 * t + 1) ∧
    (inEKL K L a_last b ↔ inEKL K L a_last (swapPair b t)) := by
  have hcases : (b (2 * t) = 1 ∧ b (2 * t + 1) = 2) ∨ (b (2 * t) = 2 ∧ b (2 * t + 1) = 1) := by
    omega
  have h0 : swapPair b t (2 * t) = b (2 * t + 1) := by unfold swapPair; simp
  have h1 : swapPair b t (2 * t + 1) = b (2 * t) := by unfold swapPair; simp
  have hpair' : swapPair b t (2 * t) + swapPair b t (2 * t + 1) = 3 := by omega
  have hH_ne : ∀ m, m ≠ 2 * t + 1 →
      H_rev K L a_last (swapPair b t) m = H_rev K L a_last b m := by
    intro m hm
    unfold H_rev
    rw [partialSum_swapPair_of_ne b t m hm]
  have hH_mid : 0 < H_rev K L a_last (swapPair b t) (2 * t + 1) := by
    unfold H_rev
    rw [partialSum_swapPair_mid]
    have hb1R : (1 : ℝ) ≤ (b (2 * t + 1) : ℝ) := by exact_mod_cast hb_pos1
    have hcast : ((partialSum b (2 * t) + b (2 * t + 1) : ℕ) : ℝ) =
        (partialSum b (2 * t) : ℝ) + (b (2 * t + 1) : ℝ) := by push_cast; rfl
    have hcast2 : (((2 * t + 1 + 1 : ℕ) : ℝ)) = ((2 * t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    unfold W_walk at hsafe
    linarith
  have hW_same : W_walk u a_last (swapPair b t) t = W_walk u a_last b t := by
    unfold W_walk
    rw [partialSum_swapPair_of_ne b t (2 * t) (by omega)]
  have hH_mid_orig : 0 < H_rev K L a_last b (2 * t + 1) := by
    have hinv := swapPair_involutive b t
    have hpos0' : 1 ≤ swapPair b t (2 * t + 1) := by rw [h1]; exact hb_pos0
    unfold H_rev
    have hmid_orig : partialSum b (2 * t + 1) = partialSum b (2 * t) + b (2 * t) := by
      unfold partialSum; rw [Finset.sum_range_succ]
    rw [hmid_orig]
    have hb0R : (1 : ℝ) ≤ (b (2 * t) : ℝ) := by exact_mod_cast hb_pos0
    have hcast : ((partialSum b (2 * t) + b (2 * t) : ℕ) : ℝ) =
        (partialSum b (2 * t) : ℝ) + (b (2 * t) : ℝ) := by push_cast; rfl
    have hcast2 : (((2 * t + 1 + 1 : ℕ) : ℝ)) = ((2 * t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast2]
    unfold W_walk at hsafe
    linarith
  have hEKL_imp : ∀ f : ℕ → ℕ,
      (∀ m, m ≠ 2 * t + 1 → H_rev K L a_last (swapPair f t) m = H_rev K L a_last f m) →
      0 < H_rev K L a_last (swapPair f t) (2 * t + 1) →
      inEKL K L a_last f → inEKL K L a_last (swapPair f t) := by
    intro f hf_ne hf_mid ⟨ha, hbf, hsum, hHf⟩
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro m hm
      unfold swapPair
      by_cases hm1 : m = 2 * t
      · simp [hm1]; exact hbf (2 * t + 1) ht
      · by_cases hm2 : m = 2 * t + 1
        · simp [hm2]; exact hbf (2 * t) (by omega)
        · simp [hm1, hm2]; exact hbf m hm
    · rw [partialSum_swapPair_of_ne f t (K - 1) (by omega)]
      exact hsum
    · intro m hm
      by_cases hmeq : m = 2 * t + 1
      · subst hmeq; exact hf_mid
      · rw [hf_ne m hmeq]; exact hHf m hm
  refine ⟨hcases, hpair', hH_ne, hH_mid, ?_⟩
  constructor
  · exact hEKL_imp b hH_ne hH_mid
  · intro hmem
    rw [← swapPair_involutive b t]
    refine hEKL_imp (swapPair b t) ?_ ?_ hmem
    · intro m hm
      rw [swapPair_involutive b t]
      exact (hH_ne m hm).symm
    · rw [swapPair_involutive b t]
      exact hH_mid_orig

private lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

private lemma pCrit_gt_five_eighths : (5 / 8 : ℝ) < pCrit := by
  unfold pCrit
  rw [div_lt_div_iff₀ (by norm_num) log3_pos]
  have h1 : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

private lemma pCrit_lt_one : pCrit < 1 := by
  unfold pCrit
  rw [div_lt_one log3_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

private lemma pCrit_pos : 0 < pCrit := div_pos log2_pos log3_pos

private lemma rhoStar_pos : 0 < rhoStar := by
  unfold rhoStar
  have hp0 := pCrit_pos
  have hp1 := pCrit_lt_one
  nlinarith [sq_nonneg pCrit]

private lemma rhoStar_lt_one : rhoStar < 1 := by
  unfold rhoStar
  have hp0 := pCrit_pos
  have hp1 := pCrit_lt_one
  have hsq : 0 < pCrit ^ 2 := sq_pos_of_pos hp0
  nlinarith

/-- **Theorem 2 (Wave 265B — Exact 2-Step Unsafe-Strip Kill Margin & Zero-Penalty `ρ_*^2` Bound).**
Purely analytically (using `2^3 = 8 < 9 = 3^2` and `3^5 = 243 < 256 = 2^8`, zero floats):
1. `3 - 3 (log 3 / log 2) < -(log 3 / log 2)` (2-step unsafe-strip instant kill);
2. `1 - (log 2 / log 3)^4 < (1 - (1/2) (log 2 / log 3)^2 (1 - log 2 / log 3))^2` (`1 - p_c^4 < ρ_*^2`). -/
theorem theorem_ballot_two_step_kill_margin_and_rho_sq :
    3 - 3 * (Real.log 3 / Real.log 2) < -(Real.log 3 / Real.log 2) ∧
    1 - (Real.log 2 / Real.log 3) ^ 4 <
      (1 - (1 / 2 : ℝ) * (Real.log 2 / Real.log 3) ^ 2 * (1 - Real.log 2 / Real.log 3)) ^ 2 := by
  constructor
  · have h89 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h89
    push_cast at h89
    have htheta : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) log2_pos]
      linarith
    linarith
  · set p : ℝ := pCrit
    have hp_gt : (5 / 8 : ℝ) < p := pCrit_gt_five_eighths
    have hp_pos : 0 < p := pCrit_pos
    set t : ℝ := p - 5 / 8
    have ht_pos : 0 < t := sub_pos.mpr hp_gt
    have hp_eq : p = 5 / 8 + t := by dsimp [t]; ring
    have hpoly : 0 < p ^ 4 - 2 * p ^ 3 + 5 * p ^ 2 + 4 * p - 4 := by
      rw [hp_eq]
      have hid :
          (5 / 8 + t) ^ 4 - 2 * (5 / 8 + t) ^ 3 + 5 * (5 / 8 + t) ^ 2 + 4 * (5 / 8 + t) - 4 =
            481 / 4096 + (1137 / 128) * t + (115 / 32) * t ^ 2 + (1 / 2) * t ^ 3 + t ^ 4 := by
        ring
      rw [hid]
      positivity
    have hdiff :
        (1 - (1 / 2 : ℝ) * p ^ 2 * (1 - p)) ^ 2 - (1 - p ^ 4) =
          (1 / 4 : ℝ) * p ^ 2 * (p ^ 4 - 2 * p ^ 3 + 5 * p ^ 2 + 4 * p - 4) := by
      ring
    have hpos : 0 < (1 - (1 / 2 : ℝ) * p ^ 2 * (1 - p)) ^ 2 - (1 - p ^ 4) := by
      rw [hdiff]
      positivity
    change 1 - p ^ 4 < (1 - (1 / 2 : ℝ) * p ^ 2 * (1 - p)) ^ 2
    linarith

/-- Exact `NegBin(2, p)` PMF supported on `b ≥ 2`: `P(B = b) = (b - 1) p^2 (1 - p)^{b - 2}`. -/
noncomputable def pmfNegBin2 (p : ℝ) (b : ℕ) : ℝ :=
  if b < 2 then 0 else ((b - 1 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (b - 2)

private lemma pmfNegBin2_nonneg {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : ℕ) :
    0 ≤ pmfNegBin2 p b := by
  unfold pmfNegBin2
  split_ifs
  · exact le_rfl
  · have h1 : 0 ≤ 1 - p := by linarith
    positivity

private lemma pmfNegBin2_two (p : ℝ) : pmfNegBin2 p 2 = p ^ 2 := by
  unfold pmfNegBin2; norm_num

private lemma pmfNegBin2_three (p : ℝ) : pmfNegBin2 p 3 = 2 * p ^ 2 * (1 - p) := by
  unfold pmfNegBin2; norm_num

private lemma hasSum_pmfNegBin2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasSum (pmfNegBin2 p) 1 := by
  set r : ℝ := 1 - p
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun k : ℕ => r ^ k) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have h3 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) (r / (1 - r) ^ 2 + (1 - r)⁻¹) := by
    simpa [add_mul, one_mul] using h1.add h2
  have h4 : HasSum (fun k : ℕ => p ^ 2 * (((k : ℝ) + 1) * r ^ k))
      (p ^ 2 * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) := h3.mul_left (p ^ 2)
  have hval : p ^ 2 * (r / (1 - r) ^ 2 + (1 - r)⁻¹) = 1 := by
    have hsub : 1 - r = p := by dsimp [r]; ring
    rw [hsub]
    have hpne : p ≠ 0 := hp0.ne'
    field_simp [hpne]
    dsimp [r]; ring
  rw [hval] at h4
  have hshift : HasSum (fun k : ℕ => pmfNegBin2 p (k + 2)) 1 := by
    refine h4.congr_fun fun k => ?_
    unfold pmfNegBin2
    have hlt : ¬ (k + 2 < 2) := by omega
    simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
    have hk1 : k + 2 - 1 = k + 1 := by omega
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hk1, hcast]
    dsimp [r]; ring
  have h0 : pmfNegBin2 p 0 = 0 := by unfold pmfNegBin2; simp
  have h01 : pmfNegBin2 p 1 = 0 := by unfold pmfNegBin2; simp
  rw [← hasSum_nat_add_iff' 2]
  simpa [Finset.sum_range_succ, h0, h01] using hshift

/-- Exact finite-horizon ballot-safe expectation recurrence indexed by remaining steps `rem = T - t`. -/
noncomputable def ballotSurv : ℕ → ℝ → ℝ
  | 0, w => if -thetaLog < w then 1 else 0
  | rem + 1, w =>
      if -thetaLog < w then
        ∑' b : ℕ, pmfNegBin2 pCrit b *
          (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
          ballotSurv rem (w + (b : ℝ) - 2 * thetaLog)
      else 0

/-- Finite-horizon ballot DP `f(t, w)` over `t ∈ [0, T]`. -/
noncomputable def ballotDP (T t : ℕ) (w : ℝ) : ℝ := ballotSurv (T - t) w

private lemma ballotSurv_bounds : ∀ (rem : ℕ) (w : ℝ), 0 ≤ ballotSurv rem w ∧ ballotSurv rem w ≤ 1
  | 0, w => by
      unfold ballotSurv
      split_ifs <;> constructor <;> norm_num
  | rem + 1, w => by
      have hpmf := hasSum_pmfNegBin2 pCrit_pos pCrit_lt_one
      have hsum_pmf : Summable (pmfNegBin2 pCrit) := hpmf.summable
      have ih := ballotSurv_bounds rem
      unfold ballotSurv
      split_ifs with hw
      · have hle : ∀ b : ℕ,
            pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
              ballotSurv rem (w + (b : ℝ) - 2 * thetaLog) ≤ pmfNegBin2 pCrit b := by
          intro b
          have h0 : 0 ≤ pmfNegBin2 pCrit b := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b
          have hf0 : 0 ≤ (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) := by
            split_ifs <;> norm_num
          have hf1 : (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) ≤ 1 := by
            split_ifs <;> norm_num
          have hih := ih (w + (b : ℝ) - 2 * thetaLog)
          calc pmfNegBin2 pCrit b *
                (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv rem (w + (b : ℝ) - 2 * thetaLog)
              ≤ pmfNegBin2 pCrit b * 1 * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hf1 h0) hih.2 hih.1 (by positivity)
            _ = pmfNegBin2 pCrit b := by ring
        have hnn : ∀ b : ℕ,
            0 ≤ pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
              ballotSurv rem (w + (b : ℝ) - 2 * thetaLog) := by
          intro b
          have h0 : 0 ≤ pmfNegBin2 pCrit b := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b
          have hf0 : 0 ≤ (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) := by
            split_ifs <;> norm_num
          exact mul_nonneg (mul_nonneg h0 hf0) (ih _).1
        have hsumm : Summable (fun b : ℕ =>
            pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
              ballotSurv rem (w + (b : ℝ) - 2 * thetaLog)) :=
          Summable.of_nonneg_of_le hnn hle hsum_pmf
        refine ⟨tsum_nonneg hnn, ?_⟩
        calc ∑' b : ℕ, pmfNegBin2 pCrit b *
              (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
              ballotSurv rem (w + (b : ℝ) - 2 * thetaLog)
            ≤ ∑' b : ℕ, pmfNegBin2 pCrit b := hsumm.tsum_le_tsum hle hsum_pmf
          _ = 1 := hpmf.tsum_eq
      · exact ⟨le_rfl, by norm_num⟩

private lemma ballotSurv_le_rhoStar_zpow :
    ∀ (rem : ℕ) (w : ℝ), ballotSurv rem w ≤ rhoStar ^ ((rem : ℤ) - 1) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro w
    have hpmf := hasSum_pmfNegBin2 pCrit_pos pCrit_lt_one
    have hsum_pmf : Summable (pmfNegBin2 pCrit) := hpmf.summable
    have hrho_pos : 0 < rhoStar := rhoStar_pos
    have hrho_lt : rhoStar < 1 := rhoStar_lt_one
    match rem with
    | 0 =>
      have hb := (ballotSurv_bounds 0 w).2
      have hinv : (1 : ℝ) ≤ rhoStar ^ ((0 : ℤ) - 1) := by
        simp only [zero_sub, zpow_neg_one]
        exact one_le_inv₀ hrho_pos |>.mpr hrho_lt.le
      exact hb.trans hinv
    | 1 =>
      have hb := (ballotSurv_bounds 1 w).2
      simpa using hb
    | m + 2 =>
      unfold ballotSurv
      split_ifs with hw
      · by_cases hsafe : thetaLog - 1 ≤ w
        · -- Case 1: Safe strip `w ≥ θ - 1` (single-step contraction `ρ_*`)
          have hC_nn : 0 ≤ rhoStar ^ ((m + 1 : ℕ) - 1 : ℤ) := zpow_nonneg hrho_pos.le _
          have hterm_le : ∀ b : ℕ,
              pmfNegBin2 pCrit b * (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b : ℝ) - 2 * thetaLog) ≤
              (pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1)) *
                rhoStar ^ ((m + 1 : ℕ) - 1 : ℤ) := by
            intro b
            have h0 : 0 ≤ pmfNegBin2 pCrit b := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b
            have hf0 : 0 ≤ (if b = 3 then (3 / 4 : ℝ) else 1) := by split_ifs <;> norm_num
            have hif : (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) =
                (if b = 3 then (3 / 4 : ℝ) else 1) := by simp [hsafe]
            rw [hif]
            exact mul_le_mul_of_nonneg_left (ih (m + 1) (by omega) _) (mul_nonneg h0 hf0)
          have hnn : ∀ b : ℕ,
              0 ≤ pmfNegBin2 pCrit b * (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b : ℝ) - 2 * thetaLog) := by
            intro b
            have h0 : 0 ≤ pmfNegBin2 pCrit b := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b
            have hf0 : 0 ≤ (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) := by
              split_ifs <;> norm_num
            exact mul_nonneg (mul_nonneg h0 hf0) (ballotSurv_bounds _ _).1
          have hrhs_eq : (fun b : ℕ => pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1)) =
              fun b : ℕ => pmfNegBin2 pCrit b - (if b = 3 then (1 / 4 : ℝ) * pmfNegBin2 pCrit 3 else 0) := by
            funext b
            by_cases hb3 : b = 3
            · subst hb3; simp; ring
            · simp [hb3]
          have hsum_single : Summable (fun b : ℕ => if b = 3 then (1 / 4 : ℝ) * pmfNegBin2 pCrit 3 else 0) :=
            summable_of_ne_finset_zero (s := {3}) fun b hb => by
              have hne : b ≠ 3 := fun h => hb (Finset.mem_singleton.mpr h)
              simp [hne]
          have hsum_rhs0 : Summable (fun b : ℕ => pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1)) := by
            rw [hrhs_eq]; exact hsum_pmf.sub hsum_single
          have hsum_rhs : Summable (fun b : ℕ =>
              (pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1)) *
                rhoStar ^ ((m + 1 : ℕ) - 1 : ℤ)) :=
            hsum_rhs0.mul_right _
          have hsum_lhs : Summable (fun b : ℕ =>
              pmfNegBin2 pCrit b * (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b : ℝ) - 2 * thetaLog)) :=
            Summable.of_nonneg_of_le hnn hterm_le hsum_rhs
          have htsum_rhs0 :
              ∑' b : ℕ, pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1) = rhoStar := by
            rw [hrhs_eq, hsum_pmf.tsum_sub hsum_single, hpmf.tsum_eq, tsum_ite_eq,
                pmfNegBin2_three]
            unfold rhoStar; ring
          calc ∑' b : ℕ, pmfNegBin2 pCrit b * (if b = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b : ℝ) - 2 * thetaLog)
              ≤ ∑' b : ℕ, (pmfNegBin2 pCrit b * (if b = 3 then (3 / 4 : ℝ) else 1)) *
                  rhoStar ^ ((m + 1 : ℕ) - 1 : ℤ) :=
                hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
            _ = rhoStar * rhoStar ^ ((m + 1 : ℕ) - 1 : ℤ) := by
                rw [tsum_mul_right, htsum_rhs0]
            _ = rhoStar ^ (((m + 2 : ℕ) : ℤ) - 1) := by
                rw [← zpow_one_add₀ hrho_pos.ne']
                congr 1; push_cast; ring
        · -- Case 2: Unsafe strip `-θ < w < θ - 1` (2-step kill `(2, 2)` + `1 - p_c^4 < ρ_*^2`)
          have hkill_margin : 3 - 3 * thetaLog < -thetaLog :=
            theorem_ballot_two_step_kill_margin_and_rho_sq.1
          have hrho_sq : 1 - pCrit ^ 4 < rhoStar ^ 2 :=
            theorem_ballot_two_step_kill_margin_and_rho_sq.2
          have hC_nn : 0 ≤ rhoStar ^ ((m : ℤ) - 1) := zpow_nonneg hrho_pos.le _
          have hstep2 : ∀ b1 : ℕ,
              ballotSurv (m + 1) (w + (b1 : ℝ) - 2 * thetaLog) ≤
                (if b1 = 2 then 1 - pCrit ^ 2 else 1) * rhoStar ^ ((m : ℤ) - 1) := by
            intro b1
            set w1 : ℝ := w + (b1 : ℝ) - 2 * thetaLog
            unfold ballotSurv
            by_cases hw1 : -thetaLog < w1
            · simp only [hw1, ↓reduceIte]
              have hinner_le : ∀ b2 : ℕ,
                  pmfNegBin2 pCrit b2 * (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) *
                    ballotSurv m (w1 + (b2 : ℝ) - 2 * thetaLog) ≤
                  (if b1 = 2 ∧ b2 = 2 then 0 else pmfNegBin2 pCrit b2) * rhoStar ^ ((m : ℤ) - 1) := by
                intro b2
                by_cases h22 : b1 = 2 ∧ b2 = 2
                · rcases h22 with ⟨rfl, rfl⟩
                  have hdead : ¬ (-thetaLog < w1 + (2 : ℝ) - 2 * thetaLog) := by
                    dsimp [w1]; linarith
                  have hzero : ballotSurv m (w1 + (2 : ℝ) - 2 * thetaLog) = 0 := by
                    cases m with
                    | zero => unfold ballotSurv; simp [hdead]
                    | succ k => unfold ballotSurv; simp [hdead]
                  simp [hzero]
                · simp only [h22, ↓reduceIte]
                  have h0 : 0 ≤ pmfNegBin2 pCrit b2 := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b2
                  have hf1 : (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) ≤ 1 := by
                    split_ifs <;> norm_num
                  have hih := ih m (by omega) (w1 + (b2 : ℝ) - 2 * thetaLog)
                  have hnn_b := (ballotSurv_bounds m (w1 + (b2 : ℝ) - 2 * thetaLog)).1
                  calc pmfNegBin2 pCrit b2 *
                        (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) *
                        ballotSurv m (w1 + (b2 : ℝ) - 2 * thetaLog)
                      ≤ pmfNegBin2 pCrit b2 * 1 * rhoStar ^ ((m : ℤ) - 1) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hf1 h0) hih hnn_b (by positivity)
                    _ = pmfNegBin2 pCrit b2 * rhoStar ^ ((m : ℤ) - 1) := by ring
              have hinner_nn : ∀ b2 : ℕ,
                  0 ≤ pmfNegBin2 pCrit b2 *
                    (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) *
                    ballotSurv m (w1 + (b2 : ℝ) - 2 * thetaLog) := by
                intro b2
                have h0 : 0 ≤ pmfNegBin2 pCrit b2 := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b2
                have hf0 : 0 ≤ (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) := by
                  split_ifs <;> norm_num
                exact mul_nonneg (mul_nonneg h0 hf0) (ballotSurv_bounds _ _).1
              have hrhs_fn : (fun b2 : ℕ => if b1 = 2 ∧ b2 = 2 then 0 else pmfNegBin2 pCrit b2) =
                  fun b2 : ℕ => pmfNegBin2 pCrit b2 -
                    (if b1 = 2 ∧ b2 = 2 then pmfNegBin2 pCrit 2 else 0) := by
                funext b2
                by_cases h22 : b1 = 2 ∧ b2 = 2
                · rcases h22 with ⟨rfl, rfl⟩; simp
                · simp [h22]
              have hsum_pt : Summable (fun b2 : ℕ => if b1 = 2 ∧ b2 = 2 then pmfNegBin2 pCrit 2 else 0) :=
                summable_of_ne_finset_zero (s := {2}) fun b2 hb2 => by
                  have hne : b2 ≠ 2 := fun h => hb2 (Finset.mem_singleton.mpr h)
                  simp [hne]
              have hsum_r0 : Summable (fun b2 : ℕ => if b1 = 2 ∧ b2 = 2 then 0 else pmfNegBin2 pCrit b2) := by
                rw [hrhs_fn]; exact hsum_pmf.sub hsum_pt
              have hsum_r := hsum_r0.mul_right (rhoStar ^ ((m : ℤ) - 1))
              have hsum_l := Summable.of_nonneg_of_le hinner_nn hinner_le hsum_r
              have htsum_r0 :
                  ∑' b2 : ℕ, (if b1 = 2 ∧ b2 = 2 then 0 else pmfNegBin2 pCrit b2) =
                    if b1 = 2 then 1 - pCrit ^ 2 else 1 := by
                rw [hrhs_fn, hsum_pmf.tsum_sub hsum_pt, hpmf.tsum_eq]
                by_cases hb1 : b1 = 2
                · subst hb1; simp [tsum_ite_eq, pmfNegBin2_two]
                · simp [hb1]
              calc ∑' b2 : ℕ, pmfNegBin2 pCrit b2 *
                    (if b2 = 3 ∧ thetaLog - 1 ≤ w1 then (3 / 4 : ℝ) else 1) *
                    ballotSurv m (w1 + (b2 : ℝ) - 2 * thetaLog)
                  ≤ ∑' b2 : ℕ, (if b1 = 2 ∧ b2 = 2 then 0 else pmfNegBin2 pCrit b2) *
                      rhoStar ^ ((m : ℤ) - 1) :=
                    hsum_l.tsum_le_tsum hinner_le hsum_r
                _ = (if b1 = 2 then 1 - pCrit ^ 2 else 1) * rhoStar ^ ((m : ℤ) - 1) := by
                    rw [tsum_mul_right, htsum_r0]
            · simp only [hw1, ↓reduceIte]
              have hfac : 0 ≤ (if b1 = 2 then 1 - pCrit ^ 2 else 1) := by
                split_ifs
                · have hp1 := pCrit_lt_one; have hp0 := pCrit_pos; nlinarith
                · norm_num
              exact mul_nonneg hfac hC_nn
          have houter_le : ∀ b1 : ℕ,
              pmfNegBin2 pCrit b1 * (if b1 = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b1 : ℝ) - 2 * thetaLog) ≤
              (pmfNegBin2 pCrit b1 * (if b1 = 2 then 1 - pCrit ^ 2 else 1)) *
                rhoStar ^ ((m : ℤ) - 1) := by
            intro b1
            have h0 : 0 ≤ pmfNegBin2 pCrit b1 := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b1
            have hif : (if b1 = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) = 1 := by
              simp [hsafe]
            rw [hif, mul_one, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hstep2 b1) h0
          have houter_nn : ∀ b1 : ℕ,
              0 ≤ pmfNegBin2 pCrit b1 * (if b1 = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b1 : ℝ) - 2 * thetaLog) := by
            intro b1
            have h0 : 0 ≤ pmfNegBin2 pCrit b1 := pmfNegBin2_nonneg pCrit_pos.le pCrit_lt_one.le b1
            have hif : (if b1 = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) = 1 := by
              simp [hsafe]
            rw [hif, mul_one]
            exact mul_nonneg h0 (ballotSurv_bounds _ _).1
          have houter_fn : (fun b1 : ℕ => pmfNegBin2 pCrit b1 * (if b1 = 2 then 1 - pCrit ^ 2 else 1)) =
              fun b1 : ℕ => pmfNegBin2 pCrit b1 - (if b1 = 2 then pCrit ^ 4 else 0) := by
            funext b1
            by_cases hb1 : b1 = 2
            · subst hb1; simp [pmfNegBin2_two]; ring
            · simp [hb1]
          have hsum_pt2 : Summable (fun b1 : ℕ => if b1 = 2 then pCrit ^ 4 else 0) :=
            summable_of_ne_finset_zero (s := {2}) fun b1 hb1 => by
              have hne : b1 ≠ 2 := fun h => hb1 (Finset.mem_singleton.mpr h)
              simp [hne]
          have hsum_or0 : Summable (fun b1 : ℕ => pmfNegBin2 pCrit b1 * (if b1 = 2 then 1 - pCrit ^ 2 else 1)) := by
            rw [houter_fn]; exact hsum_pmf.sub hsum_pt2
          have hsum_or := hsum_or0.mul_right (rhoStar ^ ((m : ℤ) - 1))
          have hsum_ol := Summable.of_nonneg_of_le houter_nn houter_le hsum_or
          have htsum_or0 :
              ∑' b1 : ℕ, pmfNegBin2 pCrit b1 * (if b1 = 2 then 1 - pCrit ^ 2 else 1) =
                1 - pCrit ^ 4 := by
            rw [houter_fn, hsum_pmf.tsum_sub hsum_pt2, hpmf.tsum_eq, tsum_ite_eq]
          calc ∑' b1 : ℕ, pmfNegBin2 pCrit b1 * (if b1 = 3 ∧ thetaLog - 1 ≤ w then (3 / 4 : ℝ) else 1) *
                ballotSurv (m + 1) (w + (b1 : ℝ) - 2 * thetaLog)
              ≤ ∑' b1 : ℕ, (pmfNegBin2 pCrit b1 * (if b1 = 2 then 1 - pCrit ^ 2 else 1)) *
                  rhoStar ^ ((m : ℤ) - 1) :=
                hsum_ol.tsum_le_tsum houter_le hsum_or
            _ = (1 - pCrit ^ 4) * rhoStar ^ ((m : ℤ) - 1) := by
                rw [tsum_mul_right, htsum_or0]
            _ ≤ rhoStar ^ 2 * rhoStar ^ ((m : ℤ) - 1) :=
                mul_le_mul_of_nonneg_right hrho_sq.le hC_nn
            _ = rhoStar ^ (((m + 2 : ℕ) : ℤ) - 1) := by
                rw [← zpow_natCast rhoStar 2, ← zpow_add₀ hrho_pos.ne']
                congr 1; push_cast; ring
      · exact zpow_nonneg hrho_pos.le _

/-- **Theorem 3 (Wave 265B — Zero-Penalty 2-Step Kill Backward Induction).**
For EVERY finite horizon `T`, EVERY `0 ≤ t ≤ T`, and EVERY `w > -log_2 3`, the exact ballot-safe
DP recurrence with `NegBin(2, p_c)` weights satisfies `ballotDP T t w ≤ ρ_*^(T - t - 1)` (both
as an integer power for all `t ≤ T`, and as a natural power for all `t < T`), incurring ZERO
contraction penalty from the ballot boundary. -/
theorem theorem_ballot_zero_penalty_backward_induction
    (T t : ℕ) (ht : t ≤ T) (w : ℝ) (_hw : -thetaLog < w) :
    ballotDP T t w ≤ rhoStar ^ ((T : ℤ) - (t : ℤ) - 1) ∧
    (t < T → ballotDP T t w ≤ rhoStar ^ (T - t - 1)) := by
  have hmain := ballotSurv_le_rhoStar_zpow (T - t) w
  have hz : ((T - t : ℕ) : ℤ) - 1 = (T : ℤ) - (t : ℤ) - 1 := by omega
  constructor
  · unfold ballotDP; rwa [hz] at hmain
  · intro hlt
    unfold ballotDP
    have hnat : ((T - t : ℕ) : ℤ) - 1 = ((T - t - 1 : ℕ) : ℤ) := by omega
    rw [hnat, zpow_natCast] at hmain
    exact hmain

end Pillar1BallotKill

/-! ============================================================================================
## PILLAR 2 — COMPLEX-PHASE POLYMER STRONG DISORDER, 2-REPLICA BOUND STATE,
## SPIKE-PLUS-SEA REFUTATION, & SINGLE-SLAB `n^{1/3}` REDUCTION
============================================================================================ -/

section Pillar2LacoinPolymer

/-- Exact 2-replica transfer operator on `d : ℕ`. -/
def replicaOp (p q : ℝ) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => (p ^ 2 + q ^ 2) * R 0 + 4 * p * q * R 1
  | d + 1 => (p ^ 2 + q ^ 2) * R (d + 1) + p * q * (R d + R (d + 2))

/-- Exact universal 2-replica bound state `R(d) = (1 / √3)^d`. -/
noncomputable def replicaBoundState (d : ℕ) : ℝ := (1 / Real.sqrt 3) ^ d

/-- Exact 2-replica bound-state eigenvalue `λ_2(p, q) = 1 + (4 / √3 - 2) p q`. -/
noncomputable def replicaEigenvalue (p q : ℝ) : ℝ := 1 + (4 / Real.sqrt 3 - 2) * p * q

/-- **Theorem 4 (Wave 265C — Exact 2-Replica Bound State & Universal Size-Biased IPR).**
For every `p, q > 0` with `p + q = 1`:
1. `R(d) = (1 / √3)^d` is an exact eigenvector of the 2-replica transfer operator `T` with
   eigenvalue `λ_2 = 1 + (4 / √3 - 2) p q > 1`;
2. The exact normalized size-biased IPR is `R(0) / (R(0) + 2 ∑_{d ≥ 1} R(d)) = 2 - √3`,
   independent of `(p, q)` (i.e. independent of coupling `u ≠ 0`). -/
theorem theorem_polymer_2replica_exact_bound_state
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    (∀ d : ℕ, replicaOp p q replicaBoundState d =
      replicaEigenvalue p q * replicaBoundState d) ∧
    1 < replicaEigenvalue p q ∧
    replicaBoundState 0 /
      (replicaBoundState 0 + 2 * ∑' d : ℕ, replicaBoundState (d + 1)) =
      2 - Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_gt1 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp2q2 : p ^ 2 + q ^ 2 = 1 - 2 * p * q := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro d
    cases d with
    | zero =>
      unfold replicaOp replicaBoundState replicaEigenvalue
      simp only [pow_zero, pow_one]
      rw [hp2q2]
      ring
    | succ d =>
      simp only [replicaOp, replicaBoundState, replicaEigenvalue]
      rw [hp2q2]
      have hpow : (1 / Real.sqrt 3) ^ (d + 2) = (1 / Real.sqrt 3) ^ d * (1 / 3) := by
        rw [pow_add]
        congr 1
        rw [div_pow, one_pow, hsq3]
      have hpow1 : (1 / Real.sqrt 3) ^ (d + 1) = (1 / Real.sqrt 3) ^ d * (1 / Real.sqrt 3) := by
        rw [pow_succ]
      rw [hpow, hpow1]
      field_simp [hs3_ne]
      nlinarith [hsq3]
  · unfold replicaEigenvalue
    have h4 : 2 < 4 / Real.sqrt 3 := by
      rw [lt_div_iff₀ hs3_pos]
      have h12 : (2 * Real.sqrt 3) ^ 2 < 4 ^ 2 := by nlinarith [hsq3]
      nlinarith [hs3_pos]
    nlinarith [mul_pos hp hq]
  · have hr0 : 0 ≤ 1 / Real.sqrt 3 := by positivity
    have hr1 : 1 / Real.sqrt 3 < 1 := by rw [div_lt_one hs3_pos]; exact hs3_gt1
    have hgeom : HasSum (fun d : ℕ => (1 / Real.sqrt 3) ^ d) (1 - 1 / Real.sqrt 3)⁻¹ :=
      hasSum_geometric_of_lt_one hr0 hr1
    have hshift : ∑' d : ℕ, replicaBoundState (d + 1) =
        (1 / Real.sqrt 3) * (1 - 1 / Real.sqrt 3)⁻¹ := by
      have hfun : (fun d : ℕ => replicaBoundState (d + 1)) =
          fun d : ℕ => (1 / Real.sqrt 3) * (1 / Real.sqrt 3) ^ d := by
        funext d; unfold replicaBoundState; rw [pow_succ'];
      rw [hfun, tsum_mul_left, hgeom.tsum_eq]
    rw [hshift]
    unfold replicaBoundState
    simp only [pow_zero]
    have hden1 : Real.sqrt 3 - 1 ≠ 0 := sub_ne_zero.mpr hs3_gt1.ne'
    have hden2 : Real.sqrt 3 + 1 ≠ 0 := by linarith
    have h1 : 1 - 1 / Real.sqrt 3 = (Real.sqrt 3 - 1) / Real.sqrt 3 := by
      field_simp [hs3_ne]
    rw [h1]
    field_simp [hs3_ne, hden1, hden2]
    nlinarith [hsq3]

/-- Squared `ℓ^2` norm on a finite support `S`. -/
noncomputable def vecNormSq (S : Finset ℕ) (x : ℕ → ℂ) : ℝ := ∑ s ∈ S, ‖x s‖ ^ 2

/-- Fourth `ℓ^4` power on a finite support `S`. -/
noncomputable def vecL4Pow4 (S : Finset ℕ) (x : ℕ → ℂ) : ℝ := ∑ s ∈ S, ‖x s‖ ^ 4

/-- Normalized Inverse Participation Ratio `IPR(hat x) = ‖x‖_4^4 / (‖x‖_2^2)^2`. -/
noncomputable def vecIPR (S : Finset ℕ) (x : ℕ → ℂ) : ℝ :=
  vecL4Pow4 S x / (vecNormSq S x) ^ 2

private lemma vecL4Pow4_le_normSq_sq (S : Finset ℕ) (x : ℕ → ℂ) :
    vecL4Pow4 S x ≤ (vecNormSq S x) ^ 2 := by
  unfold vecL4Pow4 vecNormSq
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hnn1 : 0 ≤ ‖x a‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ s, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpow : ‖x a‖ ^ 4 = (‖x a‖ ^ 2) ^ 2 := by ring
    rw [hpow]
    nlinarith

/-- **Theorem 5 (Wave 265C — Exact Disjoint Spike-Plus-Sea Ratio Identity & Foster–Lyapunov Refutation).**
1. For any disjoint spike and sea supports `S_spike ∩ S_sea = ∅`, any `ε ∈ (0, 1)`, and any
   evolved spike `v` (`f_L = ‖v‖_2^2`) and sea `w_W` (`m_W = ‖w_W‖_2^2`, `q_W = ‖w_W‖_4^4`)
   with initial sea IPR `a_W`, the exact ratio `IPR(hat y_{ε, W}) / IPR(x_{ε, W})` obeys the
   closed-form disjoint identity and, as `a_W → 0, q_W → 0, m_W → 1`, converges to
   `‖v‖_4^4 / (ε f_L + (1 - ε))^2`, which as `ε → 0⁺` converges to `‖v‖_4^4 = f_L^2 IPR(hat v) ≤ f_L^2`.
2. On any probability space `(Ω, μ)`, if `0 < R_lim ω ≤ (f_L ω)^2` and `E[ln f_L] < 0`, then
   `E[ln R_lim] ≤ 2 E[ln f_L] < 0` and for EVERY `β > 0`,
   `E[R_lim^(-β)] ≥ exp(-2 β E[ln f_L]) > 1` (refuting uniform Foster–Lyapunov drift on
   `-ln IPR` and `IPR^(-β)` for all `L ≥ 1, β > 0`). -/
theorem theorem_polymer_spike_plus_sea_ratio_identity :
    -- Part 1: Exact disjoint spike-plus-sea identity & double limit
    (∀ (S_spike S_sea : Finset ℕ), Disjoint S_spike S_sea →
       ∀ (v : ℕ → ℂ), (∀ s ∈ S_sea, v s = 0) →
       ∀ (w : ℕ → ℕ → ℂ), (∀ W, ∀ s ∈ S_spike, w W s = 0) →
       ∀ (a : ℕ → ℝ) (ε : ℝ), 0 < ε → ε < 1 →
       let fL := vecNormSq S_spike v
       let y : ℕ → ℕ → ℂ := fun W s =>
         (Real.sqrt ε : ℂ) * v s + (Real.sqrt (1 - ε) : ℂ) * w W s
       -- (a) Exact disjoint identity for every W
       (∀ W, vecNormSq (S_spike ∪ S_sea) (y W) = ε * fL + (1 - ε) * vecNormSq S_sea (w W) ∧
             vecL4Pow4 (S_spike ∪ S_sea) (y W) =
               ε ^ 2 * vecL4Pow4 S_spike v + (1 - ε) ^ 2 * vecL4Pow4 S_sea (w W)) ∧
       -- (b) Sea-delocalization limit W → ∞
       (Tendsto a atTop (𝓝 0) →
        Tendsto (fun W => vecL4Pow4 S_sea (w W)) atTop (𝓝 0) →
        Tendsto (fun W => vecNormSq S_sea (w W)) atTop (𝓝 1) →
        Tendsto (fun W => vecIPR (S_spike ∪ S_sea) (y W) / (ε ^ 2 + (1 - ε) ^ 2 * a W)) atTop
          (𝓝 (vecL4Pow4 S_spike v / (ε * fL + (1 - ε)) ^ 2))) ∧
       -- (c) Spike-vanishing limit ε → 0⁺ and exact inequality ≤ f_L^2
       (Tendsto (fun e : ℝ => vecL4Pow4 S_spike v / (e * fL + (1 - e)) ^ 2) (𝓝 0)
          (𝓝 (vecL4Pow4 S_spike v)) ∧
        (0 < fL → vecL4Pow4 S_spike v = fL ^ 2 * vecIPR S_spike v) ∧
        vecL4Pow4 S_spike v ≤ fL ^ 2)) ∧
    -- Part 2: E[ln f_L] < 0 forces E[ln R_lim] ≤ 2 E[ln f_L] < 0 and E[R_lim^(-β)] ≥ exp(-2 β E[ln f_L]) > 1
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
       (fL R_lim : Ω → ℝ),
       (∀ ω, 0 < fL ω) → (∀ ω, 0 < R_lim ω) →
       (∀ ω, R_lim ω ≤ (fL ω) ^ 2) →
       Integrable (fun ω => Real.log (fL ω)) μ →
       Integrable (fun ω => Real.log (R_lim ω)) μ →
       (∫ ω, Real.log (fL ω) ∂μ < 0) →
       (∫ ω, Real.log (R_lim ω) ∂μ ≤ 2 * ∫ ω, Real.log (fL ω) ∂μ ∧
        ∫ ω, Real.log (R_lim ω) ∂μ < 0) ∧
       (∀ β : ℝ, 0 < β → Integrable (fun ω => (R_lim ω) ^ (-β)) μ →
         Real.exp (-2 * β * ∫ ω, Real.log (fL ω) ∂μ) ≤ ∫ ω, (R_lim ω) ^ (-β) ∂μ ∧
         1 < Real.exp (-2 * β * ∫ ω, Real.log (fL ω) ∂μ))) := by
  constructor
  · intro S_spike S_sea hdisj v hv_supp w hw_supp a ε hε0 hε1
    dsimp only
    set fL := vecNormSq S_spike v
    let y : ℕ → ℕ → ℂ := fun W s =>
      (Real.sqrt ε : ℂ) * v s + (Real.sqrt (1 - ε) : ℂ) * w W s
    have hε0' : 0 ≤ ε := hε0.le
    have h1ε0 : 0 ≤ 1 - ε := by linarith
    have hdisj_id : ∀ W,
        vecNormSq (S_spike ∪ S_sea) (y W) = ε * fL + (1 - ε) * vecNormSq S_sea (w W) ∧
        vecL4Pow4 (S_spike ∪ S_sea) (y W) =
          ε ^ 2 * vecL4Pow4 S_spike v + (1 - ε) ^ 2 * vecL4Pow4 S_sea (w W) := by
      intro W
      have hsp_norm : ∀ s ∈ S_spike, ‖y W s‖ ^ 2 = ε * ‖v s‖ ^ 2 := by
        intro s hs
        dsimp [y]
        rw [hw_supp W s hs, mul_zero, add_zero, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε0']
      have hsea_norm : ∀ s ∈ S_sea, ‖y W s‖ ^ 2 = (1 - ε) * ‖w W s‖ ^ 2 := by
        intro s hs
        dsimp [y]
        rw [hv_supp s hs, mul_zero, zero_add, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg (1 - ε)), mul_pow, Real.sq_sqrt h1ε0]
      constructor
      · unfold vecNormSq
        rw [Finset.sum_union hdisj,
            Finset.sum_congr rfl hsp_norm, Finset.sum_congr rfl hsea_norm,
            ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
      · unfold vecL4Pow4
        rw [Finset.sum_union hdisj]
        have hsp4 : ∀ s ∈ S_spike, ‖y W s‖ ^ 4 = ε ^ 2 * ‖v s‖ ^ 4 := by
          intro s hs
          calc ‖y W s‖ ^ 4 = (‖y W s‖ ^ 2) ^ 2 := by ring
            _ = (ε * ‖v s‖ ^ 2) ^ 2 := by rw [hsp_norm s hs]
            _ = ε ^ 2 * ‖v s‖ ^ 4 := by ring
        have hsea4 : ∀ s ∈ S_sea, ‖y W s‖ ^ 4 = (1 - ε) ^ 2 * ‖w W s‖ ^ 4 := by
          intro s hs
          calc ‖y W s‖ ^ 4 = (‖y W s‖ ^ 2) ^ 2 := by ring
            _ = ((1 - ε) * ‖w W s‖ ^ 2) ^ 2 := by rw [hsea_norm s hs]
            _ = (1 - ε) ^ 2 * ‖w W s‖ ^ 4 := by ring
        rw [Finset.sum_congr rfl hsp4, Finset.sum_congr rfl hsea4,
            ← Finset.mul_sum, ← Finset.mul_sum]
    refine ⟨hdisj_id, ?_, ?_, ?_, vecL4Pow4_le_normSq_sq S_spike v⟩
    · intro ha hq hm
      have hfL_nn : 0 ≤ fL := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnum : Tendsto (fun W => vecL4Pow4 (S_spike ∪ S_sea) (y W)) atTop
          (𝓝 (ε ^ 2 * vecL4Pow4 S_spike v)) := by
        have heq : (fun W => vecL4Pow4 (S_spike ∪ S_sea) (y W)) =
            fun W => ε ^ 2 * vecL4Pow4 S_spike v + (1 - ε) ^ 2 * vecL4Pow4 S_sea (w W) :=
          funext fun W => (hdisj_id W).2
        rw [heq]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hq)
      have hden1 : Tendsto (fun W => (vecNormSq (S_spike ∪ S_sea) (y W)) ^ 2) atTop
          (𝓝 ((ε * fL + (1 - ε)) ^ 2)) := by
        have heq : (fun W => (vecNormSq (S_spike ∪ S_sea) (y W)) ^ 2) =
            fun W => (ε * fL + (1 - ε) * vecNormSq S_sea (w W)) ^ 2 :=
          funext fun W => by rw [(hdisj_id W).1]
        rw [heq]
        have h1 : Tendsto (fun W => ε * fL + (1 - ε) * vecNormSq S_sea (w W)) atTop
            (𝓝 (ε * fL + (1 - ε) * 1)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hm)
        simpa using h1.pow 2
      have hden2 : Tendsto (fun W => ε ^ 2 + (1 - ε) ^ 2 * a W) atTop (𝓝 (ε ^ 2)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ha)
      have hden1_ne : (ε * fL + (1 - ε)) ^ 2 ≠ 0 := by positivity
      have hden2_ne : ε ^ 2 ≠ 0 := by positivity
      have hlim := (hnum.div hden1 hden1_ne).div hden2 hden2_ne
      have hsimp : ε ^ 2 * vecL4Pow4 S_spike v / (ε * fL + (1 - ε)) ^ 2 / ε ^ 2 =
          vecL4Pow4 S_spike v / (ε * fL + (1 - ε)) ^ 2 := by
        field_simp [hden2_ne]
      rw [hsimp] at hlim
      exact hlim
    · have hne0 : ((0 : ℝ) * fL + (1 - 0)) ^ 2 ≠ 0 := by norm_num
      have hcont : ContinuousAt (fun e : ℝ => vecL4Pow4 S_spike v / (e * fL + (1 - e)) ^ 2) 0 := by
        refine ContinuousAt.div continuousAt_const ?_ hne0
        exact ((continuousAt_id.mul continuousAt_const).add
          (continuousAt_const.sub continuousAt_id)).pow 2
      simpa using hcont.tendsto
    · intro hfL_pos
      unfold vecIPR
      have hne : fL ^ 2 ≠ 0 := by positivity
      change vecL4Pow4 S_spike v = fL ^ 2 * (vecL4Pow4 S_spike v / fL ^ 2)
      field_simp [hne]
  · intro Ω _ μ _ fL R_lim hfL_pos hR_pos hR_le hint_fL hint_R hneg
    have hlog_le : ∀ ω, Real.log (R_lim ω) ≤ 2 * Real.log (fL ω) := by
      intro ω
      calc Real.log (R_lim ω) ≤ Real.log ((fL ω) ^ 2) :=
            Real.log_le_log (hR_pos ω) (hR_le ω)
        _ = 2 * Real.log (fL ω) := by rw [Real.log_pow]; norm_num
    have hint_le : ∫ ω, Real.log (R_lim ω) ∂μ ≤ 2 * ∫ ω, Real.log (fL ω) ∂μ := by
      calc ∫ ω, Real.log (R_lim ω) ∂μ
          ≤ ∫ ω, 2 * Real.log (fL ω) ∂μ :=
            integral_mono hint_R (hint_fL.const_mul 2) hlog_le
        _ = 2 * ∫ ω, Real.log (fL ω) ∂μ := integral_const_mul 2 _
    refine ⟨⟨hint_le, by linarith⟩, ?_⟩
    intro β hβ hint_pow
    set c : ℝ := -2 * β * ∫ ω, Real.log (fL ω) ∂μ
    have hc_pos : 0 < c := by dsimp [c]; nlinarith
    have hpt : ∀ ω, Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c)) ≤ (R_lim ω) ^ (-β) := by
      intro ω
      have hexp1 : 1 + (-2 * β * Real.log (fL ω) - c) ≤
          Real.exp (-2 * β * Real.log (fL ω) - c) := by
        linarith [Real.add_one_le_exp (-2 * β * Real.log (fL ω) - c)]
      have h1 : Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c)) ≤
          Real.exp (-2 * β * Real.log (fL ω)) := by
        calc Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c))
            ≤ Real.exp c * Real.exp (-2 * β * Real.log (fL ω) - c) :=
              mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos c).le
          _ = Real.exp (-2 * β * Real.log (fL ω)) := by
              rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-2 * β * Real.log (fL ω)) ≤ (R_lim ω) ^ (-β) := by
        rw [Real.rpow_def_of_pos (hR_pos ω)]
        apply Real.exp_le_exp.mpr
        have hl := hlog_le ω
        nlinarith
      exact h1.trans h2
    have hint_lin : Integrable (fun ω => Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c))) μ :=
      ((integrable_const (1 : ℝ)).add
        ((hint_fL.const_mul (-2 * β)).sub (integrable_const c))).const_mul (Real.exp c)
    have hcalc : ∫ ω, Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c)) ∂μ = Real.exp c := by
      have h1 : ∫ ω, (1 + (-2 * β * Real.log (fL ω) - c)) ∂μ =
          (∫ _ω, (1 : ℝ) ∂μ) + ∫ ω, (-2 * β * Real.log (fL ω) - c) ∂μ :=
        integral_add (integrable_const 1) ((hint_fL.const_mul (-2 * β)).sub (integrable_const c))
      have h2 : ∫ ω, (-2 * β * Real.log (fL ω) - c) ∂μ =
          (∫ ω, -2 * β * Real.log (fL ω) ∂μ) - ∫ _ω, c ∂μ :=
        integral_sub (hint_fL.const_mul (-2 * β)) (integrable_const c)
      have huniv : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
      rw [integral_const_mul, h1, h2, integral_const_mul, integral_const, integral_const]
      simp only [huniv, smul_eq_mul]
      dsimp [c]; ring
    refine ⟨?_, Real.one_lt_exp_iff.mpr hc_pos⟩
    calc Real.exp c
        = ∫ ω, Real.exp c * (1 + (-2 * β * Real.log (fL ω) - c)) ∂μ := hcalc.symm
      _ ≤ ∫ ω, (R_lim ω) ^ (-β) ∂μ := integral_mono hint_lin hint_pow hpt

/-- Unit-circle complex character `e(t) = exp(2π i t)`. -/
noncomputable def eUnit (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private lemma eUnit_zero : eUnit 0 = 1 := by unfold eUnit; simp

private lemma eUnit_add (x y : ℝ) : eUnit (x + y) = eUnit x * eUnit y := by
  unfold eUnit; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma eUnit_int (k : ℤ) : eUnit (k : ℝ) = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℤ) : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_eUnit (x : ℝ) : ‖eUnit x‖ = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eUnit_conj (x : ℝ) : starRingEnd ℂ (eUnit x) = eUnit (-x) := by
  have h1 : eUnit x * eUnit (-x) = 1 := by
    rw [← eUnit_add, add_neg_cancel, eUnit_zero]
  have h2 : eUnit x * starRingEnd ℂ (eUnit x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eUnit]; norm_num
  have hne : eUnit x ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma continuous_eUnit : Continuous eUnit := by
  unfold eUnit
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma integral_eUnit_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, eUnit ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [eUnit_zero]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun ψ : ℝ => c⁻¹ * eUnit ((k : ℝ) * ψ)) (eUnit ((k : ℝ) * x)) x := fun x _ => by
      have harg : (fun ψ : ℝ => c⁻¹ * eUnit ((k : ℝ) * ψ)) =
          fun ψ : ℝ => c⁻¹ * Complex.exp (c * (ψ : ℂ)) := by
        ext ψ; unfold eUnit; dsimp [c]; congr 2; push_cast; ring
      have hval : eUnit ((k : ℝ) * x) = Complex.exp (c * (x : ℂ)) := by
        unfold eUnit; dsimp [c]; congr 1; push_cast; ring
      rw [harg, hval]
      have h1 : HasDerivAt (fun ψ : ℝ => c * (ψ : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (h1.cexp).const_mul c⁻¹
      convert h2 using 1
      field_simp [hc_ne]
    have hint : IntervalIntegrable (fun ψ : ℝ => eUnit ((k : ℝ) * ψ)) volume 0 1 :=
      (continuous_eUnit.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_one, mul_zero, eUnit_int k, eUnit_zero, sub_self]

/-- Concrete 1-site vertical pair-correlated Lacoin tilt density
`dP̃/dP(θ₁, θ₂) = 1 - 2 ε Re(e(θ₁) conj(e(θ₂)))`. -/
noncomputable def lacoinTiltDensity (ε t1 t2 : ℝ) : ℂ :=
  ((1 - 2 * ε * (eUnit t1 * starRingEnd ℂ (eUnit t2)).re : ℝ) : ℂ)

private lemma lacoinTiltDensity_eq (ε t1 t2 : ℝ) :
    lacoinTiltDensity ε t1 t2 = 1 - (ε : ℂ) * (eUnit t1 * eUnit (-t2) + eUnit (-t1) * eUnit t2) := by
  unfold lacoinTiltDensity
  have hre : ((2 * (eUnit t1 * starRingEnd ℂ (eUnit t2)).re : ℝ) : ℂ) =
      eUnit t1 * starRingEnd ℂ (eUnit t2) + starRingEnd ℂ (eUnit t1 * starRingEnd ℂ (eUnit t2)) := by
    rw [Complex.add_conj]
  have hconj : starRingEnd ℂ (eUnit t1 * starRingEnd ℂ (eUnit t2)) = eUnit (-t1) * eUnit t2 := by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, eUnit_conj]
  push_cast
  have hmul : (2 : ℂ) * (ε : ℂ) * ((eUnit t1 * starRingEnd ℂ (eUnit t2)).re : ℂ) =
      (ε : ℂ) * ((2 * (eUnit t1 * starRingEnd ℂ (eUnit t2)).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmul, hre, hconj, eUnit_conj]

/-- Abstract zero-mean site-independent vertical pair-tilted phase expectation on `B : Finset ℤ`. -/
structure LacoinPairExpectation (Ω : Type*) (B : Finset ℤ) (ε : ℝ) where
  E : (Ω → ℂ) → ℂ
  w1 : ℤ → Ω → ℂ
  w2 : ℤ → Ω → ℂ
  E_const : ∀ c : ℂ, E (fun _ => c) = c
  E_add : ∀ f g : Ω → ℂ, E (fun ω => f ω + g ω) = E f + E g
  E_smul : ∀ (c : ℂ) (f : Ω → ℂ), E (fun ω => c * f ω) = c * E f
  norm_w1 : ∀ s ω, ‖w1 s ω‖ = 1
  norm_w2 : ∀ s ω, ‖w2 s ω‖ = 1
  mean_w1 : ∀ s, E (fun ω => w1 s ω) = 0
  mean_w2 : ∀ s, E (fun ω => w2 s ω) = 0
  mean_conj_w1 : ∀ s, E (fun ω => starRingEnd ℂ (w1 s ω)) = 0
  mean_conj_w2 : ∀ s, E (fun ω => starRingEnd ℂ (w2 s ω)) = 0
  pair_corr : ∀ s, E (fun ω => w1 s ω * starRingEnd ℂ (w2 s ω)) =
    if s ∈ B then (-ε : ℂ) else 0
  pair_corr_conj : ∀ s, E (fun ω => w2 s ω * starRingEnd ℂ (w1 s ω)) =
    if s ∈ B then (-ε : ℂ) else 0
  site_indep : ∀ (s : ℤ) (F G : ℂ → ℂ → ℂ),
    E (fun ω => F (w1 s ω) (w2 s ω) * G (w1 (s - 1) ω) (w2 (s - 1) ω)) =
      E (fun ω => F (w1 s ω) (w2 s ω)) * E (fun ω => G (w1 (s - 1) ω) (w2 (s - 1) ω))

/-- Exact 2-step complex-phase polymer recurrence
`v_{2, s} = p x_s + √(pq)(w1_s + w2_s) x_{s-1} + q w2_s w1_{s-1} x_{s-2}`. -/
noncomputable def polymerTwoStep (p q : ℝ) (w1 w2 : ℤ → ℂ) (x : ℤ → ℂ) (s : ℤ) : ℂ :=
  (p : ℂ) * x s +
    (Real.sqrt (p * q) : ℂ) * (w1 s + w2 s) * x (s - 1) +
    (q : ℂ) * w2 s * w1 (s - 1) * x (s - 2)

private lemma lacoinExpect_sum {Ω : Type*} {B : Finset ℤ} {ε : ℝ}
    (L : LacoinPairExpectation Ω B ε) {ι : Type*} (S : Finset ι) (f : ι → Ω → ℂ) :
    L.E (fun ω => ∑ i ∈ S, f i ω) = ∑ i ∈ S, L.E (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using L.E_const 0
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := funext fun ω => Finset.sum_insert ha
    rw [hfun, L.E_add, ih, Finset.sum_insert ha]

/-- **Theorem 6 (Wave 265C — Vertical Pair-Correlated Lacoin Tilt Exact Off-Diagonal Vanishing).**
1. The concrete Haar-measure vertical pair-correlated tilt `dP̃/dP = 1 - 2 ε Re(w1 conj(w2))`
   on `[0, 1]^2` has exact normalization `1`, exact zero marginals `Ẽ[w1] = Ẽ[w2] = 0`, and
   exact negative vertical correlation `Ẽ[w1 conj(w2)] = -ε`.
2. Under ANY zero-mean site-independent vertical pair-tilted expectation `L` on `B : Finset ℤ`,
   for EVERY `p, q ≥ 0` with `p + q = 1` and EVERY finitely supported vector `x : ℤ → ℂ`
   (supported in `S`), ALL off-diagonal cross terms in `Ẽ[‖v_2‖_2^2]` vanish identically and
   `Ẽ[‖v_2‖_2^2] = ∑_{s ∈ S} ‖x_s‖^2 ((p^2 + q^2) + 2pq(1 - ε 1_{s+1 ∈ B}))
                 = ∑_{s ∈ S} ‖x_s‖^2 (1 - 2pq ε 1_{s+1 ∈ B})`. -/
theorem theorem_lacoin_pair_tilt_exact_offdiag_vanishing :
    -- Part 1: Concrete 1-site Haar pair-tilt exact moments
    (∀ ε : ℝ,
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, lacoinTiltDensity ε t1 t2) = 1 ∧
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, eUnit t1 * lacoinTiltDensity ε t1 t2) = 0 ∧
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, eUnit t2 * lacoinTiltDensity ε t1 t2) = 0 ∧
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
        eUnit t1 * starRingEnd ℂ (eUnit t2) * lacoinTiltDensity ε t1 t2) = (-ε : ℂ)) ∧
    -- Part 2: Exact 2-step off-diagonal vanishing & Feynman–Kac expectation for arbitrary x
    (∀ {Ω : Type*} (B : Finset ℤ) (ε p q : ℝ) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (_hpq : p + q = 1)
       (L : LacoinPairExpectation Ω B ε) (S : Finset ℤ) (x : ℤ → ℂ)
       (_hsupp : ∀ s, s ∉ S → x s = 0),
       let S2 : Finset ℤ := S ∪ S.image (· + 1) ∪ S.image (· + 2)
       L.E (fun ω => ∑ s ∈ S2,
             ((‖polymerTwoStep p q (fun r => L.w1 r ω) (fun r => L.w2 r ω) x s‖ ^ 2 : ℝ) : ℂ)) =
         ∑ s ∈ S, (((‖x s‖ ^ 2 : ℝ) *
           ((p ^ 2 + q ^ 2) + 2 * p * q * (1 - if s + 1 ∈ B then ε else 0)) : ℝ) : ℂ) ∧
       ∑ s ∈ S, (((‖x s‖ ^ 2 : ℝ) *
           ((p ^ 2 + q ^ 2) + 2 * p * q * (1 - if s + 1 ∈ B then ε else 0)) : ℝ) : ℂ) =
         ∑ s ∈ S, (((‖x s‖ ^ 2 : ℝ) *
           (1 - 2 * p * q * (if s + 1 ∈ B then ε else 0)) : ℝ) : ℂ)) := by
  constructor
  · intro ε
    have hI0 : ∫ t in (0 : ℝ)..1, eUnit (0 * t) = 1 := by simpa using integral_eUnit_int_mul 0
    have hI1 : ∫ t in (0 : ℝ)..1, eUnit t = 0 := by simpa using integral_eUnit_int_mul 1
    have hIm1 : ∫ t in (0 : ℝ)..1, eUnit (-t) = 0 := by
      simpa using integral_eUnit_int_mul (-1)
    have hI2 : ∫ t in (0 : ℝ)..1, eUnit (2 * t) = 0 := by
      simpa using integral_eUnit_int_mul 2
    have hIm2 : ∫ t in (0 : ℝ)..1, eUnit (-(2 * t)) = 0 := by
      have h := integral_eUnit_int_mul (-2)
      simp only [Int.cast_neg, Int.cast_ofNat, neg_mul] at h
      simpa using h
    have hint_e : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => eUnit ((k : ℝ) * t)) volume 0 1 :=
      fun k => (continuous_eUnit.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hint1 : IntervalIntegrable (fun t : ℝ => eUnit t) volume 0 1 := by
      simpa using hint_e 1
    have hintm1 : IntervalIntegrable (fun t : ℝ => eUnit (-t)) volume 0 1 := by
      simpa using hint_e (-1)
    have hint2 : IntervalIntegrable (fun t : ℝ => eUnit (2 * t)) volume 0 1 := by
      simpa using hint_e 2
    have hintm2 : IntervalIntegrable (fun t : ℝ => eUnit (-(2 * t))) volume 0 1 := by
      have h := hint_e (-2)
      simp only [Int.cast_neg, Int.cast_ofNat, neg_mul] at h
      exact h
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hinner : ∀ t1 : ℝ, ∫ t2 in (0 : ℝ)..1, lacoinTiltDensity ε t1 t2 = 1 := by
        intro t1
        have hfun : (fun t2 => lacoinTiltDensity ε t1 t2) =
            fun t2 => (1 : ℂ) - ((ε : ℂ) * eUnit t1 * eUnit (-t2) +
              (ε : ℂ) * eUnit (-t1) * eUnit t2) := by
          ext t2; rw [lacoinTiltDensity_eq]; ring
        rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
              ((hintm1.const_mul _).add (hint1.const_mul _)),
            intervalIntegral.integral_add (hintm1.const_mul _) (hint1.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hIm1, hI1]
        simp
      simp [hinner]
    · have hinner : ∀ t1 : ℝ, ∫ t2 in (0 : ℝ)..1, eUnit t1 * lacoinTiltDensity ε t1 t2 = eUnit t1 := by
        intro t1
        have hfun : (fun t2 => eUnit t1 * lacoinTiltDensity ε t1 t2) =
            fun t2 => eUnit t1 - ((ε : ℂ) * eUnit t1 * eUnit t1 * eUnit (-t2) +
              (ε : ℂ) * (eUnit t1 * eUnit (-t1)) * eUnit t2) := by
          ext t2; rw [lacoinTiltDensity_eq]; ring
        rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
              ((hintm1.const_mul _).add (hint1.const_mul _)),
            intervalIntegral.integral_add (hintm1.const_mul _) (hint1.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hIm1, hI1]
        simp
      simp [hinner, hI1]
    · have hinner : ∀ t1 : ℝ, ∫ t2 in (0 : ℝ)..1, eUnit t2 * lacoinTiltDensity ε t1 t2 =
          -(ε : ℂ) * eUnit t1 := by
        intro t1
        have hfun : (fun t2 => eUnit t2 * lacoinTiltDensity ε t1 t2) =
            fun t2 => eUnit t2 - ((ε : ℂ) * eUnit t1 * (1 : ℂ) +
              (ε : ℂ) * eUnit (-t1) * eUnit (2 * t2)) := by
          ext t2; rw [lacoinTiltDensity_eq]
          have h1 : eUnit t2 * eUnit (-t2) = 1 := by rw [← eUnit_add, add_neg_cancel, eUnit_zero]
          have h2 : eUnit t2 * eUnit t2 = eUnit (2 * t2) := by rw [← eUnit_add]; congr 1; ring
          calc eUnit t2 * (1 - (ε : ℂ) * (eUnit t1 * eUnit (-t2) + eUnit (-t1) * eUnit t2))
              = eUnit t2 - ((ε : ℂ) * eUnit t1 * (eUnit t2 * eUnit (-t2)) +
                  (ε : ℂ) * eUnit (-t1) * (eUnit t2 * eUnit t2)) := by ring
            _ = eUnit t2 - ((ε : ℂ) * eUnit t1 * 1 + (ε : ℂ) * eUnit (-t1) * eUnit (2 * t2)) := by
                  rw [h1, h2]
        rw [hfun, intervalIntegral.integral_sub hint1
              (intervalIntegrable_const.add (hint2.const_mul _)),
            intervalIntegral.integral_add intervalIntegrable_const (hint2.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI1, hI2]
        simp
      simp [hinner, intervalIntegral.integral_const_mul, hI1]
    · have hinner : ∀ t1 : ℝ,
          ∫ t2 in (0 : ℝ)..1,
            eUnit t1 * starRingEnd ℂ (eUnit t2) * lacoinTiltDensity ε t1 t2 =
          -(ε : ℂ) := by
        intro t1
        have hfun : (fun t2 => eUnit t1 * starRingEnd ℂ (eUnit t2) * lacoinTiltDensity ε t1 t2) =
            fun t2 => eUnit t1 * eUnit (-t2) -
              ((ε : ℂ) * eUnit (2 * t1) * eUnit (-(2 * t2)) + (ε : ℂ) * (1 : ℂ)) := by
          ext t2
          rw [eUnit_conj, lacoinTiltDensity_eq]
          have h1 : eUnit t1 * eUnit (-t1) = 1 := by rw [← eUnit_add, add_neg_cancel, eUnit_zero]
          have h2 : eUnit (-t2) * eUnit t2 = 1 := by rw [← eUnit_add, neg_add_cancel, eUnit_zero]
          have h3 : eUnit t1 * eUnit t1 = eUnit (2 * t1) := by rw [← eUnit_add]; congr 1; ring
          have h4 : eUnit (-t2) * eUnit (-t2) = eUnit (-(2 * t2)) := by
            rw [← eUnit_add]; congr 1; ring
          calc eUnit t1 * eUnit (-t2) *
                (1 - (ε : ℂ) * (eUnit t1 * eUnit (-t2) + eUnit (-t1) * eUnit t2))
              = eUnit t1 * eUnit (-t2) -
                  ((ε : ℂ) * (eUnit t1 * eUnit t1) * (eUnit (-t2) * eUnit (-t2)) +
                   (ε : ℂ) * (eUnit t1 * eUnit (-t1)) * (eUnit (-t2) * eUnit t2)) := by ring
            _ = eUnit t1 * eUnit (-t2) -
                  ((ε : ℂ) * eUnit (2 * t1) * eUnit (-(2 * t2)) + (ε : ℂ) * 1) := by
                  rw [h1, h2, h3, h4]; ring
        rw [hfun, intervalIntegral.integral_sub (hintm1.const_mul _)
              ((hintm2.const_mul _).add intervalIntegrable_const),
            intervalIntegral.integral_add (hintm2.const_mul _) intervalIntegrable_const,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hIm1, hIm2]
        simp
      simp [hinner]
  · intro Ω B ε p q hp hq hpq L S x hsupp
    dsimp only
    set S2 : Finset ℤ := S ∪ S.image (· + 1) ∪ S.image (· + 2)
    have hnormSq_eq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    -- Per-site exact expectation: all 6 off-diagonal cross terms vanish identically!
    have hsite : ∀ s : ℤ,
        L.E (fun ω =>
          ((‖polymerTwoStep p q (fun r => L.w1 r ω) (fun r => L.w2 r ω) x s‖ ^ 2 : ℝ) : ℂ)) =
        ((p ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ) +
        ((2 * p * q * (1 - if s ∈ B then ε else 0) * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ) +
        ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ) := by
      intro s
      have hsqpq : (Real.sqrt (p * q) : ℂ) * (Real.sqrt (p * q) : ℂ) = (p : ℂ) * (q : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hp hq), Complex.ofReal_mul]
      have hexpand : ∀ ω : Ω,
          ((‖polymerTwoStep p q (fun r => L.w1 r ω) (fun r => L.w2 r ω) x s‖ ^ 2 : ℝ) : ℂ) =
          -- Diagonal terms
          ((p ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ) +
          (((p * q * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ) *
            (2 + L.w1 s ω * starRingEnd ℂ (L.w2 s ω) +
              L.w2 s ω * starRingEnd ℂ (L.w1 s ω))) +
          ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ) +
          -- Cross term A * conj B + conj A * B
          (((p : ℂ) * (Real.sqrt (p * q) : ℂ) * x s * starRingEnd ℂ (x (s - 1))) *
            (starRingEnd ℂ (L.w1 s ω) + starRingEnd ℂ (L.w2 s ω))) +
          (((p : ℂ) * (Real.sqrt (p * q) : ℂ) * starRingEnd ℂ (x s) * x (s - 1)) *
            (L.w1 s ω + L.w2 s ω)) +
          -- Cross term A * conj C + conj A * C
          (((p : ℂ) * (q : ℂ) * x s * starRingEnd ℂ (x (s - 2))) *
            (starRingEnd ℂ (L.w2 s ω) * starRingEnd ℂ (L.w1 (s - 1) ω))) +
          (((p : ℂ) * (q : ℂ) * starRingEnd ℂ (x s) * x (s - 2)) *
            (L.w2 s ω * L.w1 (s - 1) ω)) +
          -- Cross term B * conj C + conj B * C
          (((Real.sqrt (p * q) : ℂ) * (q : ℂ) * x (s - 1) * starRingEnd ℂ (x (s - 2))) *
            (((L.w1 s ω + L.w2 s ω) * starRingEnd ℂ (L.w2 s ω)) *
              starRingEnd ℂ (L.w1 (s - 1) ω))) +
          (((Real.sqrt (p * q) : ℂ) * (q : ℂ) * starRingEnd ℂ (x (s - 1)) * x (s - 2)) *
            (((starRingEnd ℂ (L.w1 s ω) + starRingEnd ℂ (L.w2 s ω)) * L.w2 s ω) *
              L.w1 (s - 1) ω)) := by
        intro ω
        rw [hnormSq_eq]
        unfold polymerTwoStep
        have hw1 : L.w1 s ω * starRingEnd ℂ (L.w1 s ω) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, L.norm_w1]; norm_num
        have hw2 : L.w2 s ω * starRingEnd ℂ (L.w2 s ω) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, L.norm_w2]; norm_num
        have hw1p : L.w1 (s - 1) ω * starRingEnd ℂ (L.w1 (s - 1) ω) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, L.norm_w1]; norm_num
        have hx0 : (‖x s‖ : ℂ) ^ 2 = x s * starRingEnd ℂ (x s) := by
          simpa [Complex.ofReal_pow] using hnormSq_eq (x s)
        have hx1 : (‖x (s - 1)‖ : ℂ) ^ 2 = x (s - 1) * starRingEnd ℂ (x (s - 1)) := by
          simpa [Complex.ofReal_pow] using hnormSq_eq (x (s - 1))
        have hx2 : (‖x (s - 2)‖ : ℂ) ^ 2 = x (s - 2) * starRingEnd ℂ (x (s - 2)) := by
          simpa [Complex.ofReal_pow] using hnormSq_eq (x (s - 2))
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [hx0, hx1, hx2]
        linear_combination
          (x (s - 1) * starRingEnd ℂ (x (s - 1))) *
            (L.w1 s ω + L.w2 s ω) * (starRingEnd ℂ (L.w1 s ω) + starRingEnd ℂ (L.w2 s ω)) *
            hsqpq +
          (p : ℂ) * (q : ℂ) * (x (s - 1) * starRingEnd ℂ (x (s - 1))) * (hw1 + hw2) +
          (q : ℂ) ^ 2 * (x (s - 2) * starRingEnd ℂ (x (s - 2))) *
            (L.w1 (s - 1) ω * starRingEnd ℂ (L.w1 (s - 1) ω) * hw2 + hw1p)
      have hfun : (fun ω => ((‖polymerTwoStep p q (fun r => L.w1 r ω)
          (fun r => L.w2 r ω) x s‖ ^ 2 : ℝ) : ℂ)) = fun ω => _ := funext hexpand
      rw [hfun]
      -- Apply linearity of L.E term by term
      simp only [L.E_add, L.E_const, L.E_smul]
      -- All 6 off-diagonal cross terms vanish identically!
      have hc3 : L.E (fun ω => starRingEnd ℂ (L.w2 s ω) * starRingEnd ℂ (L.w1 (s - 1) ω)) = 0 := by
        have h := L.site_indep s (fun _ b => starRingEnd ℂ b) (fun a _ => starRingEnd ℂ a)
        rw [h, L.mean_conj_w1, mul_zero]
      have hc4 : L.E (fun ω => L.w2 s ω * L.w1 (s - 1) ω) = 0 := by
        have h := L.site_indep s (fun _ b => b) (fun a _ => a)
        rw [h, L.mean_w1, mul_zero]
      have hc5 : L.E (fun ω => ((L.w1 s ω + L.w2 s ω) * starRingEnd ℂ (L.w2 s ω)) *
          starRingEnd ℂ (L.w1 (s - 1) ω)) = 0 := by
        have h := L.site_indep s (fun a b => (a + b) * starRingEnd ℂ b)
          (fun a _ => starRingEnd ℂ a)
        rw [h, L.mean_conj_w1, mul_zero]
      have hc6 : L.E (fun ω => ((starRingEnd ℂ (L.w1 s ω) + starRingEnd ℂ (L.w2 s ω)) * L.w2 s ω) *
          L.w1 (s - 1) ω) = 0 := by
        have h := L.site_indep s (fun a b => (starRingEnd ℂ a + starRingEnd ℂ b) * b)
          (fun a _ => a)
        rw [h, L.mean_w1, mul_zero]
      rw [L.mean_w1, L.mean_w2, L.mean_conj_w1, L.mean_conj_w2, hc3, hc4, hc5, hc6,
          L.pair_corr, L.pair_corr_conj]
      simp only [add_zero, mul_zero]
      by_cases hsB : s ∈ B
      · simp only [hsB, ↓reduceIte]; push_cast; ring
      · simp only [hsB, ↓reduceIte]; push_cast; ring
    -- Sum over S2 and reindex shifts s-1 and s-2 back to S
    rw [lacoinExpect_sum]
    have hsum_eq :
        ∑ s ∈ S2, L.E (fun ω =>
          ((‖polymerTwoStep p q (fun r => L.w1 r ω) (fun r => L.w2 r ω) x s‖ ^ 2 : ℝ) : ℂ)) =
        (∑ s ∈ S2, ((p ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ)) +
        (∑ s ∈ S2, ((2 * p * q * (1 - if s ∈ B then ε else 0) * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ)) +
        (∑ s ∈ S2, ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [hsite, Finset.sum_add_distrib]
    rw [hsum_eq]
    have hS0 : ∑ s ∈ S2, ((p ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ S, ((p ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ) := by
      refine (Finset.sum_subset (by
        intro s hs; exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)) ?_).symm
      intro s _ hs
      simp [hsupp s hs]
    have hS1 : ∑ s ∈ S2, ((2 * p * q * (1 - if s ∈ B then ε else 0) * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ S, ((2 * p * q * (1 - if s + 1 ∈ B then ε else 0) * ‖x s‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ∑ s ∈ S.image (· + 1),
          ((2 * p * q * (1 - if s ∈ B then ε else 0) * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ) =
          ∑ s ∈ S2, ((2 * p * q * (1 - if s ∈ B then ε else 0) * ‖x (s - 1)‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_subset (by
          intro s hs; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)) ?_
        intro s _ hs
        have hns : s - 1 ∉ S := by
          intro hmem
          apply hs
          exact Finset.mem_image.mpr ⟨s - 1, hmem, by omega⟩
        simp [hsupp (s - 1) hns]
      rw [← hsub, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun s _ => by simp
    have hS2 : ∑ s ∈ S2, ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ S, ((q ^ 2 * ‖x s‖ ^ 2 : ℝ) : ℂ) := by
      have hsub : ∑ s ∈ S.image (· + 2), ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ) =
          ∑ s ∈ S2, ((q ^ 2 * ‖x (s - 2)‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_subset (by
          intro s hs; exact Finset.mem_union_right _ hs) ?_
        intro s _ hs
        have hns : s - 2 ∉ S := by
          intro hmem
          apply hs
          exact Finset.mem_image.mpr ⟨s - 2, hmem, by omega⟩
        simp [hsupp (s - 2) hns]
      rw [← hsub, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hS0, hS1, hS2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    constructor
    · refine Finset.sum_congr rfl fun s _ => ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hid : p ^ 2 + q ^ 2 + 2 * p * q = 1 := by nlinarith
      push_cast
      have hidC : ((p : ℂ) ^ 2 + (q : ℂ) ^ 2 + 2 * (p : ℂ) * (q : ℂ)) = 1 := by
        exact_mod_cast hid
      linear_combination (‖x s‖ ^ 2 : ℂ) * hidC

/-- **Theorem 7 (Wave 265C — Elementary Power Lower Bound & Modified Bessel `I_0` Tail Bound).**
1. For every `a ∈ [-1, 1]` and every `q ∈ (0, 1)`:
   `(1 + a)^q ≥ 1 + q a - (1 - q) a^2`.
2. For every `z : ℝ`:
   `∑' m : ℕ, ((z^2 / 4)^m / (m!)^2) ≤ exp(z^2 / 4)` (`I_0(z) ≤ exp(z^2 / 4)`). -/
theorem theorem_lacoin_elem_power_and_bessel_tail :
    (∀ a q : ℝ, -1 ≤ a → a ≤ 1 → 0 < q → q < 1 →
      1 + q * a - (1 - q) * a ^ 2 ≤ (1 + a) ^ q) ∧
    (∀ z : ℝ,
      ∑' m : ℕ, ((z ^ 2 / 4) ^ m / ((m.factorial : ℝ) ^ 2)) ≤ Real.exp (z ^ 2 / 4)) := by
  constructor
  · intro a q ha1 _ha2 hq0 hq1
    by_cases hneg1 : a = -1
    · subst hneg1
      have h0 : (1 + (-1 : ℝ)) ^ q = 0 := by
        rw [add_neg_cancel, Real.zero_rpow hq0.ne']
      rw [h0]; ring_nf; exact le_rfl
    · have hx_pos : 0 < 1 + a := lt_of_le_of_ne (by linarith) (by intro h; apply hneg1; linarith)
      have hlog : Real.log (1 + a) ≤ a := by
        have h := Real.log_le_sub_one_of_pos hx_pos
        linarith
      have hr_pos : 0 < 1 - q := by linarith
      have h1 : -(1 - q) * a ≤ -(1 - q) * Real.log (1 + a) := by nlinarith
      have h2 : 1 - (1 - q) * a ≤ Real.exp (-(1 - q) * Real.log (1 + a)) :=
        calc 1 - (1 - q) * a
            ≤ Real.exp (-(1 - q) * a) := by linarith [Real.add_one_le_exp (-(1 - q) * a)]
          _ ≤ Real.exp (-(1 - q) * Real.log (1 + a)) := Real.exp_le_exp.mpr h1
      have hfac : 1 + q * a - (1 - q) * a ^ 2 = (1 + a) * (1 - (1 - q) * a) := by ring
      have hrpow : (1 + a) * Real.exp (-(1 - q) * Real.log (1 + a)) = (1 + a) ^ q := by
        rw [Real.rpow_def_of_pos hx_pos]
        nth_rw 1 [← Real.exp_log hx_pos]
        rw [← Real.exp_add]
        congr 1; ring
      rw [hfac, ← hrpow]
      exact mul_le_mul_of_nonneg_left h2 hx_pos.le
  · intro z
    set u : ℝ := z ^ 2 / 4
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hexp : HasSum (fun m : ℕ => u ^ m / (m.factorial : ℝ)) (Real.exp u) := by
      rw [Real.exp_eq_exp_ℝ]
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
      simpa [div_eq_mul_inv] using h
    have hnn : ∀ m : ℕ, 0 ≤ u ^ m / ((m.factorial : ℝ) ^ 2) := fun m => by positivity
    have hle : ∀ m : ℕ, u ^ m / ((m.factorial : ℝ) ^ 2) ≤ u ^ m / (m.factorial : ℝ) := by
      intro m
      have hf1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hsq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (pow_nonneg hu m) hf_pos hsq
    have hsum_lhs : Summable (fun m : ℕ => u ^ m / ((m.factorial : ℝ) ^ 2)) :=
      Summable.of_nonneg_of_le hnn hle hexp.summable
    calc ∑' m : ℕ, u ^ m / ((m.factorial : ℝ) ^ 2)
        ≤ ∑' m : ℕ, u ^ m / (m.factorial : ℝ) := hsum_lhs.tsum_le_tsum hle hexp.summable
      _ = Real.exp u := hexp.tsum_eq

private lemma sixteen_nine_mod4 (x y : ℕ) :
    (16 ^ x * 9 ^ y) % 4 = if x = 0 then 1 else 0 := by
  have h9 : 9 ^ y % 4 = 1 := by
    induction y with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  cases x with
  | zero => simp [h9]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h4 : 4 ∣ 16 ^ (k + 1) * 9 ^ y :=
      dvd_mul_of_dvd_left (dvd_trans (by norm_num : 4 ∣ 16) (dvd_pow_self 16 (by omega))) _
    exact Nat.mod_eq_zero_of_dvd h4

private lemma sixteen_nine_mod3 (x y : ℕ) :
    (16 ^ x * 9 ^ y) % 3 = if y = 0 then 1 else 0 := by
  have h16 : 16 ^ x % 3 = 1 := by
    induction x with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  cases y with
  | zero => simp [h16]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h3 : 3 ∣ 16 ^ x * 9 ^ (k + 1) :=
      dvd_mul_of_dvd_right (dvd_trans (by norm_num : 3 ∣ 9) (dvd_pow_self 9 (by omega))) _
    exact Nat.mod_eq_zero_of_dvd h3

private lemma sunit_16_9_reduced_impossible (a b c d e f : ℕ)
    (hmin2 : a = 0 ∨ c = 0 ∨ e = 0) (hmin3 : b = 0 ∨ d = 0 ∨ f = 0) :
    16 ^ a * 9 ^ b + 16 ^ c * 9 ^ d ≠ 16 ^ e * 9 ^ f := by
  intro heq
  have hmod4 : ((16 ^ a * 9 ^ b) % 4 + (16 ^ c * 9 ^ d) % 4) % 4 = (16 ^ e * 9 ^ f) % 4 := by
    rw [← Nat.add_mod, heq]
  rw [sixteen_nine_mod4 a b, sixteen_nine_mod4 c d, sixteen_nine_mod4 e f] at hmod4
  have he0_and_one : (a = 0 ∧ c ≠ 0 ∧ e = 0) ∨ (a ≠ 0 ∧ c = 0 ∧ e = 0) := by
    by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> by_cases he : e = 0 <;>
      simp [ha, hc, he] at hmod4 hmin2 ⊢
  have hf_ge1 : f ≠ 0 := by
    intro hf0
    subst hf0
    rcases he0_and_one with ⟨rfl, hc, rfl⟩ | ⟨ha, rfl, rfl⟩
    · have h16 : 16 ≤ 16 ^ c := by
        calc 16 = 16 ^ 1 := by norm_num
          _ ≤ 16 ^ c := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hc)
      have h9d : 1 ≤ 9 ^ d := Nat.one_le_pow d 9 (by norm_num)
      have hprod : 16 ≤ 16 ^ c * 9 ^ d := by nlinarith
      simp only [pow_zero, one_mul, mul_one] at heq
      have hbad : 16 ≤ 1 := calc
        16 ≤ 16 ^ c * 9 ^ d := hprod
        _ ≤ 9 ^ b + 16 ^ c * 9 ^ d := Nat.le_add_left _ _
        _ = 1 := heq
      omega
    · have h16 : 16 ≤ 16 ^ a := by
        calc 16 = 16 ^ 1 := by norm_num
          _ ≤ 16 ^ a := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero ha)
      have h9b : 1 ≤ 9 ^ b := Nat.one_le_pow b 9 (by norm_num)
      have hprod : 16 ≤ 16 ^ a * 9 ^ b := by nlinarith
      simp only [pow_zero, one_mul, mul_one] at heq
      have hbad : 16 ≤ 1 := calc
        16 ≤ 16 ^ a * 9 ^ b := hprod
        _ ≤ 16 ^ a * 9 ^ b + 9 ^ d := Nat.le_add_right _ _
        _ = 1 := heq
      omega
  have hmod3 : ((16 ^ a * 9 ^ b) % 3 + (16 ^ c * 9 ^ d) % 3) % 3 = (16 ^ e * 9 ^ f) % 3 := by
    rw [← Nat.add_mod, heq]
  rw [sixteen_nine_mod3 a b, sixteen_nine_mod3 c d, sixteen_nine_mod3 e f] at hmod3
  by_cases hb : b = 0 <;> by_cases hd : d = 0 <;>
    simp [hb, hd, hf_ge1] at hmod3 hmin3

/-- **Theorem 8 (Wave 265C — Single-Slab Cauchy–Schwarz Reduction & Zero 3-Term `S`-Unit Resonances on `{16^a 9^b}`).**
1. Exact 1-line Cauchy–Schwarz single-slab reduction on any measure space `(α, μ)`:
   `(∫ √(f_n) dμ)^2 ≤ (∫ exp(2 ε Y) dμ) * (∫ exp(-2 ε Y) f_n dμ)`.
2. 100% elementary proof (mod-4 + mod-3, zero Catalan/Mihăilescu) that
   `16^a * 9^b + 16^c * 9^d ≠ 16^e * 9^f` for ALL `a, b, c, d, e, f : ℕ`. -/
theorem theorem_sol_single_slab_cauchy_schwarz_and_sunit_3term_free :
    -- Part 1: Single-slab Cauchy–Schwarz reduction
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (ε : ℝ) (Y fn : α → ℝ)
       (_hfn_nn : ∀ x, 0 ≤ fn x)
       (_h1 : Integrable (fun x => Real.exp (2 * ε * Y x)) μ)
       (_h2 : Integrable (fun x => Real.exp (-2 * ε * Y x) * fn x) μ)
       (_h3 : Integrable (fun x => Real.sqrt (fn x)) μ),
       (∫ x, Real.sqrt (fn x) ∂μ) ^ 2 ≤
         (∫ x, Real.exp (2 * ε * Y x) ∂μ) *
         (∫ x, Real.exp (-2 * ε * Y x) * fn x ∂μ)) ∧
    -- Part 2: Zero 3-term S-unit resonances on {16^a * 9^b}
    (∀ a b c d e f : ℕ, 16 ^ a * 9 ^ b + 16 ^ c * 9 ^ d ≠ 16 ^ e * 9 ^ f) := by
  constructor
  · intro α _ μ ε Y fn hfn_nn h1 h2 h3
    set A : ℝ := ∫ x, Real.exp (2 * ε * Y x) ∂μ
    set B : ℝ := ∫ x, Real.sqrt (fn x) ∂μ
    set C : ℝ := ∫ x, Real.exp (-2 * ε * Y x) * fn x ∂μ
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
      intro t
      have hpt : ∀ x : α,
          0 ≤ t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x) +
                Real.exp (-2 * ε * Y x) * fn x := by
        intro x
        have hsq :
            (t * Real.exp (ε * Y x) - Real.exp (-ε * Y x) * Real.sqrt (fn x)) ^ 2 =
              t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x) +
                Real.exp (-2 * ε * Y x) * fn x := by
          have he1 : Real.exp (ε * Y x) ^ 2 = Real.exp (2 * ε * Y x) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-ε * Y x) ^ 2 = Real.exp (-2 * ε * Y x) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have he3 : Real.exp (ε * Y x) * Real.exp (-ε * Y x) = 1 := by
            rw [← Real.exp_add]; simp
          have hsf : Real.sqrt (fn x) ^ 2 = fn x := Real.sq_sqrt (hfn_nn x)
          calc (t * Real.exp (ε * Y x) - Real.exp (-ε * Y x) * Real.sqrt (fn x)) ^ 2
              = t ^ 2 * Real.exp (ε * Y x) ^ 2 -
                  2 * t * (Real.exp (ε * Y x) * Real.exp (-ε * Y x)) * Real.sqrt (fn x) +
                  Real.exp (-ε * Y x) ^ 2 * Real.sqrt (fn x) ^ 2 := by ring
            _ = t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x) +
                  Real.exp (-2 * ε * Y x) * fn x := by rw [he1, he2, he3, hsf]; ring
        rw [← hsq]
        exact sq_nonneg _
      have hnn : 0 ≤ ∫ x, (t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x) +
          Real.exp (-2 * ε * Y x) * fn x) ∂μ := integral_nonneg hpt
      have hadd : ∫ x, (t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x) +
          Real.exp (-2 * ε * Y x) * fn x) ∂μ =
          (∫ x, (t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x)) ∂μ) +
          ∫ x, Real.exp (-2 * ε * Y x) * fn x ∂μ :=
        integral_add ((h1.const_mul (t ^ 2)).sub (h3.const_mul (2 * t))) h2
      have hsub : ∫ x, (t ^ 2 * Real.exp (2 * ε * Y x) - 2 * t * Real.sqrt (fn x)) ∂μ =
          (∫ x, t ^ 2 * Real.exp (2 * ε * Y x) ∂μ) - ∫ x, 2 * t * Real.sqrt (fn x) ∂μ :=
        integral_sub (h1.const_mul (t ^ 2)) (h3.const_mul (2 * t))
      rw [hadd, hsub, integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have hA_nn : 0 ≤ A := integral_nonneg fun x => (Real.exp_pos _).le
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0] at hq
        have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
        linarith
      rw [hA0, hB0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hq := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hA0]; ring
      rw [hsimp] at hq
      have hdiv : B ^ 2 / A ≤ C := by linarith
      exact (div_le_iff₀ hA_pos).mp hdiv |> fun h => by linarith
  · intro a b c d e f heq
    set m : ℕ := min a (min c e)
    set n : ℕ := min b (min d f)
    have hma : m ≤ a := min_le_left _ _
    have hmc : m ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
    have hme : m ≤ e := le_trans (min_le_right _ _) (min_le_right _ _)
    have hnb : n ≤ b := min_le_left _ _
    have hnd : n ≤ d := le_trans (min_le_right _ _) (min_le_left _ _)
    have hnf : n ≤ f := le_trans (min_le_right _ _) (min_le_right _ _)
    have hfac : (16 ^ m * 9 ^ n) * (16 ^ (a - m) * 9 ^ (b - n) + 16 ^ (c - m) * 9 ^ (d - n)) =
        (16 ^ m * 9 ^ n) * (16 ^ (e - m) * 9 ^ (f - n)) := by
      have h1 : 16 ^ m * 9 ^ n * (16 ^ (a - m) * 9 ^ (b - n)) = 16 ^ a * 9 ^ b := by
        calc 16 ^ m * 9 ^ n * (16 ^ (a - m) * 9 ^ (b - n))
            = (16 ^ m * 16 ^ (a - m)) * (9 ^ n * 9 ^ (b - n)) := by ring
          _ = 16 ^ (m + (a - m)) * 9 ^ (n + (b - n)) := by rw [← pow_add, ← pow_add]
          _ = 16 ^ a * 9 ^ b := by rw [Nat.add_sub_of_le hma, Nat.add_sub_of_le hnb]
      have h2 : 16 ^ m * 9 ^ n * (16 ^ (c - m) * 9 ^ (d - n)) = 16 ^ c * 9 ^ d := by
        calc 16 ^ m * 9 ^ n * (16 ^ (c - m) * 9 ^ (d - n))
            = (16 ^ m * 16 ^ (c - m)) * (9 ^ n * 9 ^ (d - n)) := by ring
          _ = 16 ^ (m + (c - m)) * 9 ^ (n + (d - n)) := by rw [← pow_add, ← pow_add]
          _ = 16 ^ c * 9 ^ d := by rw [Nat.add_sub_of_le hmc, Nat.add_sub_of_le hnd]
      have h3 : 16 ^ m * 9 ^ n * (16 ^ (e - m) * 9 ^ (f - n)) = 16 ^ e * 9 ^ f := by
        calc 16 ^ m * 9 ^ n * (16 ^ (e - m) * 9 ^ (f - n))
            = (16 ^ m * 16 ^ (e - m)) * (9 ^ n * 9 ^ (f - n)) := by ring
          _ = 16 ^ (m + (e - m)) * 9 ^ (n + (f - n)) := by rw [← pow_add, ← pow_add]
          _ = 16 ^ e * 9 ^ f := by rw [Nat.add_sub_of_le hme, Nat.add_sub_of_le hnf]
      rw [mul_add, h1, h2, h3, heq]
    have hpos : 0 < 16 ^ m * 9 ^ n := by positivity
    have hred : 16 ^ (a - m) * 9 ^ (b - n) + 16 ^ (c - m) * 9 ^ (d - n) =
        16 ^ (e - m) * 9 ^ (f - n) := Nat.eq_of_mul_eq_mul_left hpos hfac
    have hmin2 : a - m = 0 ∨ c - m = 0 ∨ e - m = 0 := by
      dsimp [m]; omega
    have hmin3 : b - n = 0 ∨ d - n = 0 ∨ f - n = 0 := by
      dsimp [n]; omega
    exact sunit_16_9_reduced_impossible (a - m) (b - n) (c - m) (d - n) (e - m) (f - n)
      hmin2 hmin3 hred

end Pillar2LacoinPolymer

/-! ============================================================================================
## PILLAR 3 — ADELIC POSITIVITY-CUT RUELLE–LASOTA–YORKE SPECTRAL GAP, `q = 4` SIGN FLIP,
## & EXACT `S`-ADELIC SCALING CONJUGACY NO-GO
============================================================================================ -/

section Pillar3AdelicGap

/-- Continuum Mellin symbol `K_q(s) = q^{s - 1/2} / (2^{s + 1/2} - 1)`. -/
noncomputable def mellinK (q s : ℝ) : ℝ :=
  q ^ (s - 1 / 2) / (2 ^ (s + 1 / 2) - 1)

/-- Explicit rational escape supermartingale exponent `β_5 = -3/16` for `5x + 1`. -/
noncomputable def beta5 : ℝ := -3 / 16

private lemma rpow_five_neg_three_sixteenths_le : (5 : ℝ) ^ (-3 / 16 : ℝ) ≤ 37 / 50 := by
  have h1 : ((5 : ℝ) ^ (-3 / 16 : ℝ)) ^ (16 : ℕ) ≤ (37 / 50 : ℝ) ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast ((5 : ℝ) ^ (-3 / 16 : ℝ)) 16, ← Real.rpow_mul (by norm_num)]
    have hexp : (-3 / 16 : ℝ) * (16 : ℕ) = (-3 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast]
    norm_num
  have hnn2 : 0 ≤ (37 / 50 : ℝ) := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) hnn2 h1

private lemma rpow_two_thirteen_sixteenths_ge : (72 / 41 : ℝ) ≤ (2 : ℝ) ^ (13 / 16 : ℝ) := by
  have h1 : (72 / 41 : ℝ) ^ (16 : ℕ) ≤ ((2 : ℝ) ^ (13 / 16 : ℝ)) ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (13 / 16 : ℝ)) 16, ← Real.rpow_mul (by norm_num)]
    have hexp : (13 / 16 : ℝ) * (16 : ℕ) = (13 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  have hnn2 : 0 ≤ (2 : ℝ) ^ (13 / 16 : ℝ) := Real.rpow_nonneg (by norm_num) _
  exact le_of_pow_le_pow_left₀ (by norm_num : 16 ≠ 0) hnn2 h1

/-- **Theorem 9 (Wave 265D — Exact `q = 4` Mellin Sign Flip & `5x + 1` Global Strict Escape Supermartingale).**
1. For every real `q > 2`: `K_q(1/2) = 1`, `deriv (fun s => Real.log (K_q s)) (1/2) = Real.log (q / 4)`,
   with exact sign flip at `q = 4`: strictly negative on `(2, 4)`, `0` at `q = 4`, strictly positive on `(4, ∞)`.
2. For `q = 5, c = 1` with explicit rational exponent `β_5 = -3/16`:
   `∑' a : ℕ, (1/2)^(a+1) * ((5 x + 1) / 2^(a+1))^(beta5) < (98 / 100) * x^(beta5)` for ALL `x > 0`. -/
theorem theorem_mellin_q4_sign_flip_and_5x_supermartingale :
    (∀ q : ℝ, 2 < q →
      mellinK q (1 / 2) = 1 ∧
      deriv (fun s => Real.log (mellinK q s)) (1 / 2) = Real.log (q / 4) ∧
      (q < 4 → deriv (fun s => Real.log (mellinK q s)) (1 / 2) < 0) ∧
      (q = 4 → deriv (fun s => Real.log (mellinK q s)) (1 / 2) = 0) ∧
      (4 < q → 0 < deriv (fun s => Real.log (mellinK q s)) (1 / 2))) ∧
    (∀ x : ℝ, 0 < x →
      (∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (((5 * x + 1) / (2 : ℝ) ^ (a + 1)) ^ beta5)) <
        (98 / 100 : ℝ) * x ^ beta5) := by
  constructor
  · intro q hq
    have hq_pos : 0 < q := by linarith
    have hval : mellinK q (1 / 2) = 1 := by
      unfold mellinK; norm_num
    have hd_num : HasDerivAt (fun s : ℝ => q ^ (s - 1 / 2)) (Real.log q) (1 / 2) := by
      have hlin : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 (1 / 2) := (hasDerivAt_id _).sub_const _
      have h := hlin.const_rpow hq_pos
      simpa using h
    have hd_den : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (s + 1 / 2) - 1) (2 * Real.log 2) (1 / 2) := by
      have hlin : HasDerivAt (fun s : ℝ => s + 1 / 2) 1 (1 / 2) := (hasDerivAt_id _).add_const _
      have h := (hlin.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
      convert h using 1
      have hval2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) = 2 := by norm_num
      rw [hval2]; ring
    have hden_ne : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) - 1 ≠ 0 := by norm_num
    have hd_K : HasDerivAt (mellinK q) (Real.log q - 2 * Real.log 2) (1 / 2) := by
      have hfun : mellinK q = (fun s : ℝ => q ^ (s - 1 / 2)) / (fun s : ℝ => (2 : ℝ) ^ (s + 1 / 2) - 1) := by
        funext s; rfl
      rw [hfun]
      convert hd_num.div hd_den hden_ne using 1
      have h1 : q ^ ((1 / 2 : ℝ) - 1 / 2) = 1 := by norm_num
      have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) - 1 = 1 := by norm_num
      rw [h1, h2]; ring
    have hd_log : HasDerivAt (fun s => Real.log (mellinK q s)) (Real.log (q / 4)) (1 / 2) := by
      have h := hd_K.log (by rw [hval]; norm_num)
      rw [hval, div_one] at h
      have hlog4 : Real.log q - 2 * Real.log 2 = Real.log (q / 4) := by
        rw [Real.log_div hq_pos.ne' (by norm_num)]
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith
      rwa [hlog4] at h
    have hderiv_eq : deriv (fun s => Real.log (mellinK q s)) (1 / 2) = Real.log (q / 4) :=
      hd_log.deriv
    refine ⟨hval, hderiv_eq, ?_, ?_, ?_⟩
    · intro hlt
      rw [hderiv_eq]
      exact Real.log_neg (by positivity) (by linarith)
    · intro heq
      subst heq
      rw [hderiv_eq]; norm_num
    · intro hgt
      rw [hderiv_eq]
      exact Real.log_pos (by linarith)
  · intro x hx
    set r : ℝ := (2 : ℝ) ^ (-(13 / 16 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt1 : r < 1 := by
      dsimp [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hterm : ∀ a : ℕ,
        (1 / 2 : ℝ) ^ (a + 1) * (((5 * x + 1) / (2 : ℝ) ^ (a + 1)) ^ beta5) =
          (5 * x + 1) ^ beta5 * (r * r ^ a) := by
      intro a
      have h5x1 : 0 < 5 * x + 1 := by linarith
      have h2a : (0 : ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
      rw [Real.div_rpow h5x1.le h2a.le, ← Real.rpow_natCast (2 : ℝ) (a + 1),
          ← Real.rpow_mul (by norm_num)]
      have hinv : (1 / 2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (a + 1), Real.rpow_neg (by norm_num)]
      have hrpow : r * r ^ a = (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) * beta5) := by
        dsimp [r]
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; unfold beta5; ring
      rw [hinv, hrpow, Real.rpow_sub (by norm_num)]; ring
    have hgeom : HasSum (fun a : ℕ => r ^ a) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr_pos.le hr_lt1
    have htsum : ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * (((5 * x + 1) / (2 : ℝ) ^ (a + 1)) ^ beta5) =
        (5 * x + 1) ^ beta5 * (r * (1 - r)⁻¹) := by
      have hfun : (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * (((5 * x + 1) / (2 : ℝ) ^ (a + 1)) ^ beta5)) =
          fun a : ℕ => ((5 * x + 1) ^ beta5 * r) * r ^ a := by
        funext a; rw [hterm a]; ring
      rw [hfun, tsum_mul_left, hgeom.tsum_eq]; ring
    rw [htsum]
    have h5x_lt : (5 * x + 1) ^ beta5 < (5 * x) ^ beta5 :=
      Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by unfold beta5; norm_num)
    have h5x_mul : (5 * x) ^ beta5 = (5 : ℝ) ^ beta5 * x ^ beta5 :=
      Real.mul_rpow (by norm_num) hx.le
    have hr_factor : r * (1 - r)⁻¹ = ((2 : ℝ) ^ (13 / 16 : ℝ) - 1)⁻¹ := by
      dsimp [r]
      rw [Real.rpow_neg (by norm_num)]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (13 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have hgt1 : 1 < (2 : ℝ) ^ (13 / 16 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      have hne1 : (2 : ℝ) ^ (13 / 16 : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hpos2.ne', hne1]
    have hr_fac_pos : 0 < r * (1 - r)⁻¹ := mul_pos hr_pos (inv_pos.mpr (by linarith))
    have hconst_le : (5 : ℝ) ^ beta5 * (r * (1 - r)⁻¹) ≤ 98 / 100 := by
      rw [hr_factor]
      have h1 : (5 : ℝ) ^ beta5 ≤ 37 / 50 := rpow_five_neg_three_sixteenths_le
      have h2 : (72 / 41 : ℝ) - 1 ≤ (2 : ℝ) ^ (13 / 16 : ℝ) - 1 := by
        linarith [rpow_two_thirteen_sixteenths_ge]
      have h3 : ((2 : ℝ) ^ (13 / 16 : ℝ) - 1)⁻¹ ≤ ((72 / 41 : ℝ) - 1)⁻¹ :=
        inv_anti₀ (by norm_num) h2
      have h5nn : 0 ≤ (5 : ℝ) ^ beta5 := Real.rpow_nonneg (by norm_num) _
      calc (5 : ℝ) ^ beta5 * ((2 : ℝ) ^ (13 / 16 : ℝ) - 1)⁻¹
          ≤ (37 / 50 : ℝ) * ((72 / 41 : ℝ) - 1)⁻¹ :=
            mul_le_mul h1 h3 (by positivity) (by norm_num)
        _ ≤ 98 / 100 := by norm_num
    have hxpow_pos : 0 < x ^ beta5 := Real.rpow_pos_of_pos hx _
    calc (5 * x + 1) ^ beta5 * (r * (1 - r)⁻¹)
        < (5 * x) ^ beta5 * (r * (1 - r)⁻¹) := mul_lt_mul_of_pos_right h5x_lt hr_fac_pos
      _ = ((5 : ℝ) ^ beta5 * (r * (1 - r)⁻¹)) * x ^ beta5 := by rw [h5x_mul]; ring
      _ ≤ (98 / 100 : ℝ) * x ^ beta5 := mul_le_mul_of_nonneg_right hconst_le hxpow_pos.le

/-- `2`-adic inverse branch `ψ_a(w) = (2^a w - c) q^{-1}` on `ZMod (2^m)`. -/
def psiBranch (m : ℕ) (q c : ℤ) (a : ℕ) (w : ZMod (2 ^ m)) : ZMod (2 ^ m) :=
  ((2 : ZMod (2 ^ m)) ^ a * w - (c : ZMod (2 ^ m))) * (q : ZMod (2 ^ m))⁻¹

/-- Level-`k` `2`-adic invariance on `ZMod (2^m)`: `f(w + 2^k u) = f(w)` for all `w, u`. -/
def IsLevelInvariant (m k : ℕ) (f : ZMod (2 ^ m) → ℝ) : Prop :=
  ∀ w u : ZMod (2 ^ m), f (w + (2 : ZMod (2 ^ m)) ^ k * u) = f w

/-- Set of odd residues `(ℤ / 2^m ℤ)^×` inside `ZMod (2^m)`. -/
def oddZMod (m : ℕ) : Finset (ZMod (2 ^ m)) :=
  Finset.univ.filter (fun w => w.val % 2 = 1)

/-- General weighted `2`-adic transfer operator built from inverse branches `ψ_{a+1}`. -/
noncomputable def transferOp2Adic (m : ℕ) (q c : ℤ) (wt : ℕ → ℝ)
    (f : ZMod (2 ^ m) → ℝ) (w : ZMod (2 ^ m)) : ℝ :=
  ∑' a : ℕ, wt a * f (psiBranch m q c (a + 1) w)

/-- Exact Haar-weighted `2`-adic Perron–Frobenius operator `(P_2 f)(w) = ∑_{a ≥ 1} 2^{-a} f(ψ_a(w))`. -/
noncomputable def pfOp2Adic (m : ℕ) (q c : ℤ) : (ZMod (2 ^ m) → ℝ) → (ZMod (2 ^ m) → ℝ) :=
  transferOp2Adic m q c (fun a => (1 / 2 : ℝ) ^ (a + 1))

private lemma two_pow_eq_zero_zmod (m k : ℕ) (hk : m ≤ k) :
    ((2 : ZMod (2 ^ m)) ^ k) = 0 := by
  have h1 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
    have h : ((2 : ZMod (2 ^ m)) ^ m) = ((2 ^ m : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
    rw [h, ZMod.natCast_self]
  rw [← Nat.add_sub_of_le hk, pow_add, h1, zero_mul]

private lemma psiBranch_shift (m : ℕ) (q c : ℤ) (a k : ℕ) (ha : 1 ≤ a)
    (w u : ZMod (2 ^ m)) :
    psiBranch m q c a (w + (2 : ZMod (2 ^ m)) ^ k * u) =
      psiBranch m q c a w +
        (2 : ZMod (2 ^ m)) ^ (k + 1) *
          ((2 : ZMod (2 ^ m)) ^ (a - 1) * u * (q : ZMod (2 ^ m))⁻¹) := by
  unfold psiBranch
  have hpow : (2 : ZMod (2 ^ m)) ^ a * (2 : ZMod (2 ^ m)) ^ k =
      (2 : ZMod (2 ^ m)) ^ (k + 1) * (2 : ZMod (2 ^ m)) ^ (a - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc ((2 : ZMod (2 ^ m)) ^ a * (w + (2 : ZMod (2 ^ m)) ^ k * u) - (c : ZMod (2 ^ m))) *
        (q : ZMod (2 ^ m))⁻¹
      = ((2 : ZMod (2 ^ m)) ^ a * w - (c : ZMod (2 ^ m))) * (q : ZMod (2 ^ m))⁻¹ +
        ((2 : ZMod (2 ^ m)) ^ a * (2 : ZMod (2 ^ m)) ^ k) * u * (q : ZMod (2 ^ m))⁻¹ := by ring
    _ = ((2 : ZMod (2 ^ m)) ^ a * w - (c : ZMod (2 ^ m))) * (q : ZMod (2 ^ m))⁻¹ +
        (2 : ZMod (2 ^ m)) ^ (k + 1) *
          ((2 : ZMod (2 ^ m)) ^ (a - 1) * u * (q : ZMod (2 ^ m))⁻¹) := by rw [hpow]; ring

private lemma zmod_intCast_unit_of_odd {m : ℕ} {q : ℤ} (hq : q % 2 = 1) :
    (q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹ = 1 := by
  have hcop : IsCoprime q (2 ^ m : ℤ) := by
    refine IsCoprime.pow_right ?_
    have h2 : Int.gcd q 2 = 1 := by
      have : q = 2 * (q / 2) + 1 := by omega
      have h1 : Int.gcd (2 * (q / 2) + 1) 2 = Int.gcd 1 2 := by
        simp [add_comm]
      rw [← this] at h1
      simp [h1]
    exact (Int.isCoprime_iff_gcd_eq_one).mpr h2
  have hunit : IsUnit (q : ZMod (2 ^ m)) := by
    rcases hcop with ⟨x, y, hxy⟩
    have hcast : (x : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)) = 1 := by
      have h := congr_arg (Int.cast (R := ZMod (2 ^ m))) hxy
      push_cast at h
      have h0 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := two_pow_eq_zero_zmod m m le_rfl
      simpa [h0] using h
    exact isUnit_iff_exists_inv.mpr ⟨(x : ZMod (2 ^ m)), by rw [mul_comm]; exact hcast⟩
  exact ZMod.mul_inv_of_unit _ hunit

private lemma oddZMod_val_add_even {m : ℕ} (hm : 1 ≤ m) {w1 w2 : ZMod (2 ^ m)}
    (h1 : w1 ∈ oddZMod m) (h2 : w2 ∈ oddZMod m) :
    ∃ u : ZMod (2 ^ m), w2 = w1 + (2 : ZMod (2 ^ m)) ^ 1 * u := by
  have hw1 : w1.val % 2 = 1 := (Finset.mem_filter.mp h1).2
  have hw2 : w2.val % 2 = 1 := (Finset.mem_filter.mp h2).2
  have h2dvd : 2 ∣ (2 ^ m : ℕ) := dvd_pow_self 2 (by omega)
  have heven : (w2 - w1).val % 2 = 0 := by
    have hEq : (w2 - w1 : ZMod (2 ^ m)) = (((w2.val : ℤ) - (w1.val : ℤ) : ℤ) : ZMod (2 ^ m)) := by
      simp
    have hz : ((w2 - w1).val : ℤ) ≡ (w2.val : ℤ) - (w1.val : ℤ) [ZMOD (2 ^ m : ℕ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, hEq]
    have hz2 : ((w2 - w1).val : ℤ) % 2 = ((w2.val : ℤ) - (w1.val : ℤ)) % 2 :=
      hz.of_dvd (by exact_mod_cast h2dvd)
    omega
  refine ⟨((w2 - w1).val / 2 : ℕ), ?_⟩
  have hmul : (2 : ℕ) * ((w2 - w1).val / 2) = (w2 - w1).val := by omega
  have hcast : (2 : ZMod (2 ^ m)) ^ 1 * (((w2 - w1).val / 2 : ℕ) : ZMod (2 ^ m)) = w2 - w1 := by
    rw [pow_one]
    have h2 : (2 : ZMod (2 ^ m)) * (((w2 - w1).val / 2 : ℕ) : ZMod (2 ^ m)) =
        ((2 * ((w2 - w1).val / 2) : ℕ) : ZMod (2 ^ m)) := by push_cast; rfl
    rw [h2, hmul, ZMod.natCast_zmod_val]
  rw [hcast]; ring

private lemma card_oddZMod (m : ℕ) (hm : 1 ≤ m) : (oddZMod m).card = 2 ^ (m - 1) := by
  have hbij : (oddZMod m).card = (Finset.range (2 ^ (m - 1))).card := by
    refine Finset.card_bij (fun w _ => w.val / 2) ?_ ?_ ?_
    · intro w hw
      have hlt : w.val < 2 ^ m := w.val_lt
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      exact Finset.mem_range.mpr (by omega)
    · intro w1 hw1 w2 hw2 heq
      have h1 : w1.val % 2 = 1 := (Finset.mem_filter.mp hw1).2
      have h2 : w2.val % 2 = 1 := (Finset.mem_filter.mp hw2).2
      have hval : w1.val = w2.val := by omega
      exact ZMod.val_injective (2 ^ m) hval
    · intro k hk
      have hklt : k < 2 ^ (m - 1) := Finset.mem_range.mp hk
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hlt : 2 * k + 1 < 2 ^ m := by omega
      refine ⟨((2 * k + 1 : ℕ) : ZMod (2 ^ m)), ?_, ?_⟩
      · have hval : (((2 * k + 1 : ℕ) : ZMod (2 ^ m))).val = 2 * k + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · have hval : (((2 * k + 1 : ℕ) : ZMod (2 ^ m))).val = 2 * k + 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        omega
  rw [hbij, Finset.card_range]

private lemma oddZMod_val_mod2_eq {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    ((z : ZMod (2 ^ m)).val : ℤ) % 2 = z % 2 := by
  have h2dvd : (2 : ℤ) ∣ (2 ^ m : ℕ) := by
    have : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    exact_mod_cast this
  have hz : ((z : ZMod (2 ^ m)).val : ℤ) ≡ z [ZMOD (2 ^ m : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hz.of_dvd h2dvd

private lemma pfOp2Adic_preserves_odd_sum (m : ℕ) (hm : 2 ≤ m) (q c : ℤ)
    (hq : q % 2 = 1) (hc : c % 2 = 1) (f : ZMod (2 ^ m) → ℝ) :
    ∑ w ∈ oddZMod m, pfOp2Adic m q c f w = ∑ u ∈ oddZMod m, f u := by
  have hq_unit : (q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹ = 1 := zmod_intCast_unit_of_odd hq
  have hq_unit' : (q : ZMod (2 ^ m))⁻¹ * (q : ZMod (2 ^ m)) = 1 := by rw [mul_comm]; exact hq_unit
  -- For each w, f(psiBranch ... w) is bounded, so the geometric series is summable.
  have hsum_w : ∀ w : ZMod (2 ^ m),
      Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * f (psiBranch m q c (a + 1) w)) := by
    intro w
    set M : ℝ := ∑ u : ZMod (2 ^ m), |f u|
    have hM : ∀ u : ZMod (2 ^ m), |f u| ≤ M := fun u =>
      Finset.single_le_sum (f := fun v : ZMod (2 ^ m) => |f v|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    refine Summable.of_norm_bounded (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * M) ?_ ?_
    · have hg : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ a) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hg1 : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) := by
        simpa [pow_succ'] using hg.mul_left (1 / 2 : ℝ)
      exact hg1.mul_right M
    · intro a
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  -- Swap finite sum over oddZMod m with tsum over a, then split at m - 1.
  unfold pfOp2Adic transferOp2Adic
  rw [← Summable.tsum_finsetSum (fun w _ => hsum_w w)]
  have hsum_tot : Summable (fun a : ℕ => ∑ w ∈ oddZMod m,
      (1 / 2 : ℝ) ^ (a + 1) * f (psiBranch m q c (a + 1) w)) :=
    summable_sum fun w _ => hsum_w w
  rw [← hsum_tot.sum_add_tsum_nat_add (m - 1)]
  -- Tail part: a + (m - 1) + 1 ≥ m, so 2^(a + m) = 0 in ZMod (2^m), psiBranch = -c * q⁻¹
  set u0 : ZMod (2 ^ m) := -(c : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹
  have hu0_odd : u0 ∈ oddZMod m := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hqu0 : (q : ZMod (2 ^ m)) * u0 = -(c : ZMod (2 ^ m)) := by
      dsimp [u0]; rw [← mul_assoc, mul_comm (q : ZMod (2 ^ m)), mul_assoc, hq_unit, mul_one]
    have hmod_lhs : (((q : ZMod (2 ^ m)) * u0).val : ℤ) % 2 = (q * (u0.val : ℤ)) % 2 := by
      have heq : (q : ZMod (2 ^ m)) * u0 = ((q * (u0.val : ℤ) : ℤ) : ZMod (2 ^ m)) := by simp
      rw [heq, oddZMod_val_mod2_eq (by omega)]
    have hmod_rhs : ((-(c : ZMod (2 ^ m))).val : ℤ) % 2 = (-c) % 2 := by
      have heq : -(c : ZMod (2 ^ m)) = ((-c : ℤ) : ZMod (2 ^ m)) := by simp
      rw [heq, oddZMod_val_mod2_eq (by omega)]
    rw [hqu0, hmod_rhs, Int.mul_emod, hq] at hmod_lhs
    omega
  have htail : ∑' a : ℕ, ∑ w ∈ oddZMod m,
      (1 / 2 : ℝ) ^ (a + (m - 1) + 1) * f (psiBranch m q c (a + (m - 1) + 1) w) = f u0 := by
    have hconst : ∀ a : ℕ, ∑ w ∈ oddZMod m,
        (1 / 2 : ℝ) ^ (a + (m - 1) + 1) * f (psiBranch m q c (a + (m - 1) + 1) w) =
        ((1 / 2 : ℝ) ^ (a + 1) * f u0) := by
      intro a
      have hpsi : ∀ w : ZMod (2 ^ m), psiBranch m q c (a + (m - 1) + 1) w = u0 := by
        intro w
        unfold psiBranch
        rw [two_pow_eq_zero_zmod m (a + (m - 1) + 1) (by omega), zero_mul, zero_sub]
      simp only [hpsi, Finset.sum_const, nsmul_eq_mul, card_oddZMod m (by omega)]
      have hpow : (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ (a + (m - 1) + 1) = (1 / 2 : ℝ) ^ (a + 1) := by
        rw [add_right_comm a (m - 1) 1, pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ (m - 1)),
            mul_assoc]
        have h1 : (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ (m - 1) = 1 := by rw [← mul_pow]; norm_num
        rw [h1, mul_one]
      rw [← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, hpow]
    simp_rw [hconst]
    have hgeom : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) 1 := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      have h1 : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 := by norm_num
      rw [h1] at h
      simpa [pow_succ'] using h
    rw [tsum_mul_right, hgeom.tsum_eq, one_mul]
  -- Head part: for each 0 ≤ a < m - 1, group w ∈ oddZMod m by u = psiBranch m q c (a + 1) w
  let Sa : ℕ → Finset (ZMod (2 ^ m)) := fun a =>
    (oddZMod m).filter (fun u => ((q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))).val % 2 ^ (a + 2) = 2 ^ (a + 1))
  have hhead_a : ∀ a ∈ Finset.range (m - 1),
      ∑ w ∈ oddZMod m, (1 / 2 : ℝ) ^ (a + 1) * f (psiBranch m q c (a + 1) w) =
        ∑ u ∈ Sa a, f u := by
    intro a ha
    have ha_lt : a < m - 1 := Finset.mem_range.mp ha
    have ha2_le : a + 2 ≤ m := by omega
    rw [← Finset.mul_sum]
    have hmap_mem : ∀ w ∈ oddZMod m, psiBranch m q c (a + 1) w ∈ Sa a := by
      intro w hw
      have hw_odd : w.val % 2 = 1 := (Finset.mem_filter.mp hw).2
      set u := psiBranch m q c (a + 1) w
      have hquc : (q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (a + 1) * w := by
        dsimp [u]; unfold psiBranch
        calc (q : ZMod (2 ^ m)) * (((2 : ZMod (2 ^ m)) ^ (a + 1) * w - (c : ZMod (2 ^ m))) *
              (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m))
            = ((2 : ZMod (2 ^ m)) ^ (a + 1) * w - (c : ZMod (2 ^ m))) *
              ((q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m)) := by ring
          _ = (2 : ZMod (2 ^ m)) ^ (a + 1) * w := by rw [hq_unit, mul_one]; ring
      have hu_odd : u ∈ oddZMod m := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : (((q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))).val : ℤ) % 2 =
            (q * (u.val : ℤ) + c) % 2 := by
          have heq : (q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m)) =
              ((q * (u.val : ℤ) + c : ℤ) : ZMod (2 ^ m)) := by simp
          rw [heq, oddZMod_val_mod2_eq (by omega)]
        have h2 : (((2 : ZMod (2 ^ m)) ^ (a + 1) * w).val : ℤ) % 2 =
            (((2 : ℕ) ^ (a + 1) * w.val : ℕ) : ℤ) % 2 := by
          have heq : (2 : ZMod (2 ^ m)) ^ (a + 1) * w =
              ((((2 : ℕ) ^ (a + 1) * w.val : ℕ) : ℤ) : ZMod (2 ^ m)) := by simp
          rw [heq, oddZMod_val_mod2_eq (by omega)]
        rw [hquc, h2] at h1
        have h2even : (((2 : ℕ) ^ (a + 1) * w.val : ℕ) : ℤ) % 2 = 0 := by
          have : 2 ∣ 2 ^ (a + 1) * w.val := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          omega
        rw [h2even, Int.add_emod, Int.mul_emod, hq, hc] at h1
        omega
      refine Finset.mem_filter.mpr ⟨hu_odd, ?_⟩
      rw [hquc]
      have hdvd : 2 ^ (a + 2) ∣ 2 ^ m := Nat.pow_dvd_pow 2 ha2_le
      have hval_eq : ((2 : ZMod (2 ^ m)) ^ (a + 1) * w).val = (2 ^ (a + 1) * w.val) % 2 ^ m := by
        have heq : (2 : ZMod (2 ^ m)) ^ (a + 1) * w = (((2 ^ (a + 1) * w.val : ℕ)) : ZMod (2 ^ m)) := by
          simp
        rw [heq, ZMod.val_natCast]
      rw [hval_eq, Nat.mod_mod_of_dvd _ hdvd]
      have hsplit : w.val = 2 * (w.val / 2) + 1 := by omega
      have hcalc : 2 ^ (a + 1) * w.val = 2 ^ (a + 2) * (w.val / 2) + 2 ^ (a + 1) := by
        calc 2 ^ (a + 1) * w.val = 2 ^ (a + 1) * (2 * (w.val / 2) + 1) := by rw [← hsplit]
          _ = 2 ^ (a + 2) * (w.val / 2) + 2 ^ (a + 1) := by ring
      rw [hcalc, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    -- Group sum by fibers over Sa a
    rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
    -- Every fiber has exact cardinality 2^(a + 1)
    have hfiber : ∀ u ∈ Sa a,
        ((oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u)).card = 2 ^ (a + 1) := by
      intro u hu
      have hmod : ((q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))).val % 2 ^ (a + 2) = 2 ^ (a + 1) :=
        (Finset.mem_filter.mp hu).2
      set y : ZMod (2 ^ m) := (q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))
      have hdvd1 : 2 ^ (a + 1) ∣ y.val := by
        have h1 : 2 ^ (a + 1) ∣ 2 ^ (a + 2) := Nat.pow_dvd_pow 2 (by omega)
        have h2 : y.val = 2 ^ (a + 2) * (y.val / 2 ^ (a + 2)) + 2 ^ (a + 1) := by
          have := Nat.div_add_mod y.val (2 ^ (a + 2)); omega
        rw [h2]; exact dvd_add (dvd_mul_of_dvd_left h1 _) dvd_rfl
      set w0 : ℕ := y.val / 2 ^ (a + 1)
      have hw0_mul : 2 ^ (a + 1) * w0 = y.val := Nat.mul_div_cancel' hdvd1
      have hw0_lt : w0 < 2 ^ (m - (a + 1)) := by
        have h2m : 2 ^ m = 2 ^ (a + 1) * 2 ^ (m - (a + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have haux : ∀ yv : ℕ, 2 ^ (a + 1) * w0 = yv → yv < 2 ^ m → w0 < 2 ^ (m - (a + 1)) := by
          intro yv hmul hlt
          rw [h2m] at hlt
          exact Nat.lt_of_mul_lt_mul_left (by rwa [hmul])
        exact haux y.val hw0_mul y.val_lt
      have hw0_odd : w0 % 2 = 1 := by
        have h1 : y.val = 2 ^ (a + 2) * (w0 / 2) + 2 ^ (a + 1) * (w0 % 2) := by
          have := Nat.div_add_mod w0 2
          calc y.val = 2 ^ (a + 1) * w0 := hw0_mul.symm
            _ = 2 ^ (a + 1) * (2 * (w0 / 2) + w0 % 2) := by rw [this]
            _ = 2 ^ (a + 2) * (w0 / 2) + 2 ^ (a + 1) * (w0 % 2) := by ring
        have hmod' : (2 ^ (a + 1) * (w0 % 2)) % 2 ^ (a + 2) = 2 ^ (a + 1) := by
          rw [h1, Nat.mul_add_mod] at hmod; exact hmod
        rcases Nat.mod_two_eq_zero_or_one w0 with h0 | h1'
        · rw [h0] at hmod'; simp at hmod'
          have hpos : 0 < 2 ^ (a + 1) := by positivity
          omega
        · exact h1'
      have hbij : ((oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u)).card =
          (Finset.range (2 ^ (a + 1))).card := by
        refine Finset.card_bij (fun w _ => w.val / 2 ^ (m - (a + 1))) ?_ ?_ ?_
        · intro w _
          have hlt : w.val < 2 ^ m := w.val_lt
          have h2m : 2 ^ m = 2 ^ (a + 1) * 2 ^ (m - (a + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← h2m]))
        · intro w1 hw1 w2 hw2 hdiv
          have hmod_eq : ∀ w ∈ (oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u),
              w.val % 2 ^ (m - (a + 1)) = w0 := by
            intro w hw
            have hpsi : psiBranch m q c (a + 1) w = u := (Finset.mem_filter.mp hw).2
            have heq_y : (2 : ZMod (2 ^ m)) ^ (a + 1) * w = y := by
              dsimp [y]; rw [← hpsi]; unfold psiBranch
              calc (2 : ZMod (2 ^ m)) ^ (a + 1) * w
                  = ((2 : ZMod (2 ^ m)) ^ (a + 1) * w - (c : ZMod (2 ^ m))) * 1 +
                    (c : ZMod (2 ^ m)) := by ring
                _ = ((2 : ZMod (2 ^ m)) ^ (a + 1) * w - (c : ZMod (2 ^ m))) *
                    ((q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m)) := by
                      rw [hq_unit]
                _ = (q : ZMod (2 ^ m)) *
                    (((2 : ZMod (2 ^ m)) ^ (a + 1) * w - (c : ZMod (2 ^ m))) *
                      (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m)) := by ring
            have hmod_m : (2 ^ (a + 1) * w.val) % 2 ^ m = y.val := by
              have hcast : (((2 ^ (a + 1) * w.val : ℕ)) : ZMod (2 ^ m)) = y := by
                simpa [ZMod.natCast_zmod_val] using heq_y
              rw [← hcast, ZMod.val_natCast]
            have h2m : 2 ^ m = 2 ^ (a + 1) * 2 ^ (m - (a + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have haux : ∀ wv yv : ℕ, (2 ^ (a + 1) * wv) % 2 ^ m = yv →
                2 ^ (a + 1) * w0 = yv → wv % 2 ^ (m - (a + 1)) = w0 := by
              intro wv yv hm_eq hmul_eq
              rw [h2m, Nat.mul_mod_mul_left, ← hmul_eq] at hm_eq
              exact Nat.eq_of_mul_eq_mul_left (by positivity) hm_eq
            exact haux w.val y.val hmod_m hw0_mul
          have hm1 := hmod_eq w1 hw1
          have hm2 := hmod_eq w2 hw2
          have hval : w1.val = w2.val := by
            have h1 := Nat.div_add_mod w1.val (2 ^ (m - (a + 1)))
            have h2 := Nat.div_add_mod w2.val (2 ^ (m - (a + 1)))
            rw [← h1, ← h2, hdiv, hm1, hm2]
          exact ZMod.val_injective (2 ^ m) hval
        · intro j hj
          have hj_lt : j < 2 ^ (a + 1) := Finset.mem_range.mp hj
          set n : ℕ := j * 2 ^ (m - (a + 1)) + w0
          have h2m : 2 ^ m = 2 ^ (a + 1) * 2 ^ (m - (a + 1)) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hn_lt : n < 2 ^ m := by
            have h1 : (j + 1) * 2 ^ (m - (a + 1)) ≤ 2 ^ (a + 1) * 2 ^ (m - (a + 1)) :=
              Nat.mul_le_mul_right _ hj_lt
            dsimp [n]; rw [h2m]; nlinarith
          have hn_val : ((n : ZMod (2 ^ m))).val = n := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn_lt]
          refine ⟨(n : ZMod (2 ^ m)), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hn_val]
              have h2d : 2 ∣ 2 ^ (m - (a + 1)) := dvd_pow_self 2 (by omega)
              rcases h2d with ⟨t, ht⟩
              dsimp [n]
              rw [ht, Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2, hw0_odd]
              norm_num
            · have heq_y : (2 : ZMod (2 ^ m)) ^ (a + 1) * (n : ZMod (2 ^ m)) = y := by
                have hprod : 2 ^ (a + 1) * n = j * 2 ^ m + y.val := by
                  dsimp [n]; rw [mul_add, ← hw0_mul, h2m]; ring
                have hcast : ((2 ^ (a + 1) * n : ℕ) : ZMod (2 ^ m)) = y := by
                  rw [hprod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
                      ZMod.natCast_zmod_val]
                simpa using hcast
              unfold psiBranch
              rw [heq_y]
              dsimp [y]
              calc ((q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m)) - (c : ZMod (2 ^ m))) *
                    (q : ZMod (2 ^ m))⁻¹
                  = u * ((q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹) := by ring
                _ = u := by rw [hq_unit, mul_one]
          · rw [hn_val]
            dsimp [n]
            rw [mul_comm j, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hw0_lt, add_zero]
      rw [hbij, Finset.card_range]
    have hsum_fib : ∑ u ∈ Sa a, ∑ w ∈ (oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u),
        f (psiBranch m q c (a + 1) w) = ∑ u ∈ Sa a, ((2 ^ (a + 1) : ℕ) : ℝ) * f u := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcongr : ∑ w ∈ (oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u),
          f (psiBranch m q c (a + 1) w) =
          ∑ _w ∈ (oddZMod m).filter (fun w => psiBranch m q c (a + 1) w = u), f u :=
        Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      rw [hcongr, Finset.sum_const, hfiber u hu, nsmul_eq_mul]
    rw [hsum_fib, ← Finset.mul_sum, ← mul_assoc]
    have hcancel : (1 / 2 : ℝ) ^ (a + 1) * ((2 ^ (a + 1) : ℕ) : ℝ) = 1 := by
      push_cast; rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    rw [hcancel, one_mul]
  rw [Finset.sum_congr rfl hhead_a, htail]
  -- Now show {u0} and Sa a (0 ≤ a < m - 1) partition oddZMod m disjointly!
  have hdisj_Sa : Set.PairwiseDisjoint (↑(Finset.range (m - 1)) : Set ℕ) Sa := by
    intro a1 ha1 a2 ha2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2
    wlog hlt : a1 < a2 generalizing a1 a2
    · exact this ha2 ha1 hne.symm hu2 hu1 h2 h1 (by omega)
    have hdvd : 2 ^ (a1 + 2) ∣ 2 ^ (a2 + 2) := Nat.pow_dvd_pow 2 (by omega)
    have hdvd2 : 2 ^ (a1 + 2) ∣ 2 ^ (a2 + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hmod_eq := Nat.mod_mod_of_dvd ((q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))).val hdvd
    rw [h2, Nat.mod_eq_zero_of_dvd hdvd2] at hmod_eq
    rw [h1] at hmod_eq
    have hpos : 0 < 2 ^ (a1 + 1) := by positivity
    omega
  have hdisj_u0 : u0 ∉ (Finset.range (m - 1)).biUnion Sa := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨a, _, hua⟩
    have hmod := (Finset.mem_filter.mp hua).2
    have hquc : (q : ZMod (2 ^ m)) * u0 + (c : ZMod (2 ^ m)) = 0 := by
      dsimp [u0]
      calc (q : ZMod (2 ^ m)) * (-(c : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m))
          = -(c : ZMod (2 ^ m)) * ((q : ZMod (2 ^ m)) * (q : ZMod (2 ^ m))⁻¹) + (c : ZMod (2 ^ m)) := by ring
        _ = 0 := by rw [hq_unit, mul_one]; ring
    rw [hquc] at hmod
    simp at hmod
    have hpos : 0 < 2 ^ (a + 1) := by positivity
    omega
  have hunion : insert u0 ((Finset.range (m - 1)).biUnion Sa) = oddZMod m := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨a, _, hua⟩)
      · exact hu0_odd
      · exact (Finset.mem_filter.mp hua).1
    · intro hu
      set y : ZMod (2 ^ m) := (q : ZMod (2 ^ m)) * u + (c : ZMod (2 ^ m))
      by_cases hy0 : y = 0
      · left
        have h1 : (q : ZMod (2 ^ m)) * u = -(c : ZMod (2 ^ m)) := by
          dsimp [y] at hy0; exact eq_neg_of_add_eq_zero_left hy0
        calc u = ((q : ZMod (2 ^ m)) * u) * (q : ZMod (2 ^ m))⁻¹ := by
              rw [mul_comm, ← mul_assoc, hq_unit', one_mul]
          _ = u0 := by rw [h1]
      · right
        have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
        have hy_even : y.val % 2 = 0 := by
          have hu_odd : u.val % 2 = 1 := (Finset.mem_filter.mp hu).2
          have h1 : (y.val : ℤ) % 2 = (q * (u.val : ℤ) + c) % 2 := by
            have heq : y = ((q * (u.val : ℤ) + c : ℤ) : ZMod (2 ^ m)) := by
              dsimp [y]; simp
            rw [heq, oddZMod_val_mod2_eq (by omega)]
          rw [Int.add_emod, Int.mul_emod, hq, hc] at h1
          omega
        set v : ℕ := y.val.factorization 2
        have hv_ge1 : 1 ≤ v :=
          (Nat.prime_two.dvd_iff_one_le_factorization hy_pos.ne').mp (Nat.dvd_of_mod_eq_zero hy_even)
        have hdvd_v : 2 ^ v ∣ y.val := Nat.ordProj_dvd y.val 2
        have hndvd : ¬ (2 ^ (v + 1) ∣ y.val) := Nat.pow_succ_factorization_not_dvd hy_pos.ne' Nat.prime_two
        have hv_lt : v < m := by
          by_contra hge
          have hle : m ≤ v := by omega
          have hd : 2 ^ m ∣ y.val := dvd_trans (Nat.pow_dvd_pow 2 hle) hdvd_v
          have hylt : y.val < 2 ^ m := y.val_lt
          exact (Nat.le_of_dvd hy_pos hd).not_gt hylt
        refine ⟨v - 1, by omega, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
        have hv1 : v - 1 + 1 = v := by omega
        have hv2 : v - 1 + 2 = v + 1 := by omega
        rw [hv1, hv2]
        rcases hdvd_v with ⟨t, ht⟩
        have ht_odd : t % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
          · exfalso; apply hndvd
            rcases Nat.dvd_of_mod_eq_zero h0 with ⟨s, hs⟩
            exact ⟨s, by rw [ht, hs]; ring⟩
          · exact h1
        have hsplit : y.val = 2 ^ (v + 1) * (t / 2) + 2 ^ v := by
          have := Nat.div_add_mod t 2
          calc y.val = 2 ^ v * t := ht
            _ = 2 ^ v * (2 * (t / 2) + 1) := by rw [← ht_odd, this]
            _ = 2 ^ (v + 1) * (t / 2) + 2 ^ v := by ring
        rw [hsplit, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [← Finset.sum_biUnion hdisj_Sa, add_comm, ← Finset.sum_insert hdisj_u0, hunion]

/-- **Theorem 10 (Wave 265D — Exact `2`-Adic Level Nilpotency on `ZMod (2^m)`).**
For every `m ≥ 2` and odd integers `q, c`:
1. Every inverse branch `ψ_a(w) = (2^a w - c) q^{-1}` (`a ≥ 1`) satisfies
   `ψ_a(w + 2^{m-1} u) = ψ_a(w)` identically in `ZMod (2^m)`.
2. Any transfer operator `L_wt` built from `{ψ_{a+1}}` drops `2`-adic resolution level strictly
   from `k + 1` to `k` (`IsLevelInvariant m (k + 1) f → IsLevelInvariant m k (L_wt f)`), so
   `L_wt^[m - 1] f` is constant on the odd units `(ℤ / 2^m ℤ)^×`.
3. For the exact Haar-weighted `2`-adic Perron–Frobenius operator `P_2`, every zero-mean
   non-constant `2`-adic mode (`∑_{w ∈ (ℤ / 2^m ℤ)^×} f(w) = 0`) is annihilated identically by
   `P_2^[m - 1]`: `(P_2^[m - 1] f)(w) = 0` for ALL odd `w ∈ (ℤ / 2^m ℤ)^×`. -/
theorem theorem_adelic_2adic_level_nilpotency
    (m : ℕ) (hm : 2 ≤ m) (q c : ℤ) (hq : q % 2 = 1) (hc : c % 2 = 1) :
    -- (1) Branch shift invariance at level m - 1
    (∀ a : ℕ, 1 ≤ a → ∀ w u : ZMod (2 ^ m),
      psiBranch m q c a (w + (2 : ZMod (2 ^ m)) ^ (m - 1) * u) = psiBranch m q c a w) ∧
    -- (2) Level drop for any weighted transfer operator built from ψ_{a+1}
    (∀ (wt : ℕ → ℝ) (k : ℕ) (f : ZMod (2 ^ m) → ℝ),
      IsLevelInvariant m (k + 1) f → IsLevelInvariant m k (transferOp2Adic m q c wt f)) ∧
    -- (3) Exact nilpotency of (m - 1)-th iterate on all zero-mean odd modes for P_2
    (∀ f : ZMod (2 ^ m) → ℝ,
      (∑ w ∈ oddZMod m, f w = 0) →
      ∀ w ∈ oddZMod m, ((pfOp2Adic m q c)^[m - 1] f) w = 0) := by
  have h1 : ∀ a : ℕ, 1 ≤ a → ∀ w u : ZMod (2 ^ m),
      psiBranch m q c a (w + (2 : ZMod (2 ^ m)) ^ (m - 1) * u) = psiBranch m q c a w := by
    intro a ha w u
    rw [psiBranch_shift m q c a (m - 1) ha w u]
    have hzero : (2 : ZMod (2 ^ m)) ^ (m - 1 + 1) = 0 :=
      two_pow_eq_zero_zmod m (m - 1 + 1) (by omega)
    rw [hzero, zero_mul, add_zero]
  have h2 : ∀ (wt : ℕ → ℝ) (k : ℕ) (f : ZMod (2 ^ m) → ℝ),
      IsLevelInvariant m (k + 1) f → IsLevelInvariant m k (transferOp2Adic m q c wt f) := by
    intro wt k f hf w u
    unfold transferOp2Adic
    congr 1; funext a
    rw [psiBranch_shift m q c (a + 1) k (by omega) w u, hf]
  refine ⟨h1, h2, ?_⟩
  intro f hzero
  -- Induction: (P_2^[j] f) is level-(m - j) invariant and preserves zero odd sum
  have hiter : ∀ j : ℕ, j ≤ m →
      IsLevelInvariant m (m - j) ((pfOp2Adic m q c)^[j] f) ∧
      ∑ w ∈ oddZMod m, ((pfOp2Adic m q c)^[j] f) w = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun w u => ?_, hzero⟩
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
      rw [two_pow_eq_zero_zmod m m le_rfl, zero_mul, add_zero]
    | succ j ih =>
      intro hj
      obtain ⟨hinv, hsum⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · have hstep : m - j = (m - (j + 1)) + 1 := by omega
        rw [hstep] at hinv
        exact h2 _ (m - (j + 1)) _ hinv
      · rw [pfOp2Adic_preserves_odd_sum m hm q c hq hc, hsum]
  obtain ⟨hinv1, hsum1⟩ := hiter (m - 1) (by omega)
  have hm1 : m - (m - 1) = 1 := by omega
  rw [hm1] at hinv1
  intro w hw
  have hconst : ∀ w' ∈ oddZMod m, ((pfOp2Adic m q c)^[m - 1] f) w' = ((pfOp2Adic m q c)^[m - 1] f) w := by
    intro w' hw'
    obtain ⟨u, hu⟩ := oddZMod_val_add_even (by omega) hw hw'
    rw [hu, hinv1]
  have hsum_eq : ∑ w' ∈ oddZMod m, ((pfOp2Adic m q c)^[m - 1] f) w' =
      ((oddZMod m).card : ℝ) * ((pfOp2Adic m q c)^[m - 1] f) w := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum1
  have hcard_pos : (0 : ℝ) < ((oddZMod m).card : ℝ) := by
    rw [card_oddZMod m (by omega)]; positivity
  exact (mul_eq_zero.mp hsum1).resolve_left hcard_pos.ne'

/-- Predual Syracuse Markov operator `(P φ)(x) = ∑' a, (1/2)^(a+1) * φ((3x + 1)/2^(a+1))`. -/
noncomputable def predualSyracuseOp (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1))

private lemma holder_contraction_factor_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (3 : ℝ) ^ β / ((2 : ℝ) ^ (β + 1) - 1) < 1 := by
  have h2pow : (2 : ℝ) ^ (β + 1) = 2 * (2 : ℝ) ^ β := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hden_pos : 0 < (2 : ℝ) ^ (β + 1) - 1 := by
    have : 1 < (2 : ℝ) ^ (β + 1) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [div_lt_one hden_pos]
  -- Show (3/2)^β + (1/2)^β < 2 via strict convexity of exp on [0, 1]
  have hsc : StrictConvexOn ℝ Set.univ Real.exp := strictConvexOn_exp
  have hlt1 : (3 / 2 : ℝ) ^ β < (1 - β) * 1 + β * (3 / 2) := by
    have hlog_ne : (0 : ℝ) ≠ Real.log (3 / 2) := (Real.log_pos (by norm_num)).ne
    have h := hsc.2 (Set.mem_univ 0) (Set.mem_univ (Real.log (3 / 2))) hlog_ne
      (by linarith : 0 < 1 - β) hβ0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at h
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log (3 / 2)) β]
    exact h
  have hlt2 : (1 / 2 : ℝ) ^ β < (1 - β) * 1 + β * (1 / 2) := by
    have hlog_ne : (0 : ℝ) ≠ Real.log (1 / 2) := (Real.log_neg (by norm_num) (by norm_num)).ne'
    have h := hsc.2 (Set.mem_univ 0) (Set.mem_univ (Real.log (1 / 2))) hlog_ne
      (by linarith : 0 < 1 - β) hβ0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at h
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log (1 / 2)) β]
    exact h
  have hsum : (3 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β < 2 := by linarith
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : ((3 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) * (2 : ℝ) ^ β < 2 * (2 : ℝ) ^ β :=
    mul_lt_mul_of_pos_right hsum h2b_pos
  have hsimp : ((3 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) * (2 : ℝ) ^ β = (3 : ℝ) ^ β + 1 := by
    rw [add_mul, Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow, div_mul_cancel₀ _ h2b_pos.ne', div_mul_cancel₀ _ h2b_pos.ne']
  rw [hsimp, ← h2pow] at hmul
  linarith

/-- **Theorem 11 (Wave 265D — Adelic `β`-Hölder / Wasserstein Contraction & Spectral Gap).**
For any `β ∈ (0, 1)`, any `C ≥ 0`, and any `β`-Hölder function `φ : ℝ → ℝ` on `[0, ∞)` with
`|φ x - φ y| ≤ C |x - y|^β` for all `x, y ≥ 0`, the predual Syracuse Markov operator `P`
satisfies `|(P φ)(x) - (P φ)(y)| ≤ (3^β / (2^(β + 1) - 1)) * C * |x - y|^β` for all `x, y ≥ 0`,
with strict contraction factor `3^β / (2^(β + 1) - 1) < 1` for EVERY `β ∈ (0, 1)`. -/
theorem theorem_adelic_holder_wasserstein_contraction
    (β C : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (φ : ℝ → ℝ) (hφ : ∀ x ≥ 0, ∀ y ≥ 0, |φ x - φ y| ≤ C * |x - y| ^ β) :
    (∀ x ≥ 0, ∀ y ≥ 0,
      |predualSyracuseOp φ x - predualSyracuseOp φ y| ≤
        ((3 : ℝ) ^ β / ((2 : ℝ) ^ (β + 1) - 1)) * C * |x - y| ^ β) ∧
    (3 : ℝ) ^ β / ((2 : ℝ) ^ (β + 1) - 1) < 1 := by
  refine ⟨?_, holder_contraction_factor_lt_one hβ0 hβ1⟩
  intro x hx y hy
  have hsumm_pt : ∀ z ≥ 0,
      Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * z + 1) / (2 : ℝ) ^ (a + 1))) := by
    intro z hz
    set M : ℝ := |φ 0| + C * (3 * z + 1) ^ β
    have hg : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * M) := by
      have h0 : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ a) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ'] using (h0.mul_left (1 / 2 : ℝ)).mul_right M
    refine Summable.of_norm_bounded hg fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have harg_nn : 0 ≤ (3 * z + 1) / (2 : ℝ) ^ (a + 1) := by positivity
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a + 1) := one_le_pow₀ (by norm_num)
    have harg_le : (3 * z + 1) / (2 : ℝ) ^ (a + 1) ≤ 3 * z + 1 :=
      div_le_self (by linarith) h2ge1
    have hφ_bd : |φ ((3 * z + 1) / (2 : ℝ) ^ (a + 1))| ≤ M := by
      have htri : |φ ((3 * z + 1) / (2 : ℝ) ^ (a + 1))| ≤
          |φ 0| + |φ ((3 * z + 1) / (2 : ℝ) ^ (a + 1)) - φ 0| := by
        simpa [add_sub_cancel] using abs_add_le (φ 0) (φ ((3 * z + 1) / (2 : ℝ) ^ (a + 1)) - φ 0)
      have hhol := hφ ((3 * z + 1) / (2 : ℝ) ^ (a + 1)) harg_nn 0 le_rfl
      rw [sub_zero, abs_of_nonneg harg_nn] at hhol
      have hpow_le : ((3 * z + 1) / (2 : ℝ) ^ (a + 1)) ^ β ≤ (3 * z + 1) ^ β :=
        Real.rpow_le_rpow harg_nn harg_le hβ0.le
      have hC_mul : C * ((3 * z + 1) / (2 : ℝ) ^ (a + 1)) ^ β ≤ C * (3 * z + 1) ^ β :=
        mul_le_mul_of_nonneg_left hpow_le hC
      dsimp [M]; linarith
    exact mul_le_mul_of_nonneg_left hφ_bd (by positivity)
  have hsx := hsumm_pt x hx
  have hsy := hsumm_pt y hy
  unfold predualSyracuseOp
  rw [← hsx.tsum_sub hsy]
  set r : ℝ := (2 : ℝ) ^ (-(β + 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : HasSum (fun a : ℕ => r ^ a) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr_pos.le hr_lt1
  have hdiff_bd : ∀ a : ℕ,
      ‖(1 / 2 : ℝ) ^ (a + 1) * φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) -
        (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * y + 1) / (2 : ℝ) ^ (a + 1))‖ ≤
        ((3 : ℝ) ^ β * C * |x - y| ^ β * r) * r ^ a := by
    intro a
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hax : 0 ≤ (3 * x + 1) / (2 : ℝ) ^ (a + 1) := by positivity
    have hay : 0 ≤ (3 * y + 1) / (2 : ℝ) ^ (a + 1) := by positivity
    have hhol := hφ _ hax _ hay
    have hsub : |(3 * x + 1) / (2 : ℝ) ^ (a + 1) - (3 * y + 1) / (2 : ℝ) ^ (a + 1)| =
        (3 / (2 : ℝ) ^ (a + 1)) * |x - y| := by
      have heq : (3 * x + 1) / (2 : ℝ) ^ (a + 1) - (3 * y + 1) / (2 : ℝ) ^ (a + 1) =
          (3 / (2 : ℝ) ^ (a + 1)) * (x - y) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    rw [hsub, Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.div_rpow (by norm_num) (by positivity)] at hhol
    have hr_id : (1 / 2 : ℝ) ^ (a + 1) * ((3 : ℝ) ^ β / ((2 : ℝ) ^ (a + 1)) ^ β) =
        (3 : ℝ) ^ β * (r * r ^ a) := by
      have h1 : (1 / 2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (a + 1), Real.rpow_neg (by norm_num)]
      have h2 : ((2 : ℝ) ^ (a + 1)) ^ β = (2 : ℝ) ^ (((a + 1 : ℕ) : ℝ) * β) := by
        rw [← Real.rpow_natCast (2 : ℝ) (a + 1), ← Real.rpow_mul (by norm_num)]
      have h3 : r * r ^ a = (2 : ℝ) ^ (-((a + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) * β) := by
        dsimp [r]
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h1, h2, h3, Real.rpow_sub (by norm_num)]; ring
    calc (1 / 2 : ℝ) ^ (a + 1) * |φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) -
            φ ((3 * y + 1) / (2 : ℝ) ^ (a + 1))|
        ≤ (1 / 2 : ℝ) ^ (a + 1) * (C * (((3 : ℝ) ^ β / ((2 : ℝ) ^ (a + 1)) ^ β) * |x - y| ^ β)) :=
          mul_le_mul_of_nonneg_left hhol (by positivity)
      _ = ((1 / 2 : ℝ) ^ (a + 1) * ((3 : ℝ) ^ β / ((2 : ℝ) ^ (a + 1)) ^ β)) * (C * |x - y| ^ β) := by
          ring
      _ = ((3 : ℝ) ^ β * C * |x - y| ^ β * r) * r ^ a := by rw [hr_id]; ring
  have hsum_bd : Summable (fun a : ℕ => ((3 : ℝ) ^ β * C * |x - y| ^ β * r) * r ^ a) :=
    hgeom.summable.mul_left _
  have hnorm_le : ‖∑' a : ℕ, ((1 / 2 : ℝ) ^ (a + 1) * φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) -
      (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * y + 1) / (2 : ℝ) ^ (a + 1)))‖ ≤
      ∑' a : ℕ, ((3 : ℝ) ^ β * C * |x - y| ^ β * r) * r ^ a := by
    have hnorm_sum : Summable (fun a : ℕ =>
        ‖(1 / 2 : ℝ) ^ (a + 1) * φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) -
          (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * y + 1) / (2 : ℝ) ^ (a + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_bd hsum_bd
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hdiff_bd hsum_bd)
  rw [Real.norm_eq_abs] at hnorm_le
  rw [tsum_mul_left, hgeom.tsum_eq] at hnorm_le
  have hr_fac : r * (1 - r)⁻¹ = ((2 : ℝ) ^ (β + 1) - 1)⁻¹ := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (β + 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hgt : 1 < (2 : ℝ) ^ (β + 1) := Real.one_lt_rpow (by norm_num) (by linarith)
    field_simp [hpos.ne', (sub_pos.mpr hgt).ne']
  calc |∑' a : ℕ, ((1 / 2 : ℝ) ^ (a + 1) * φ ((3 * x + 1) / (2 : ℝ) ^ (a + 1)) -
          (1 / 2 : ℝ) ^ (a + 1) * φ ((3 * y + 1) / (2 : ℝ) ^ (a + 1)))|
      ≤ (3 : ℝ) ^ β * C * |x - y| ^ β * r * (1 - r)⁻¹ := hnorm_le
    _ = (3 : ℝ) ^ β * (r * (1 - r)⁻¹) * C * |x - y| ^ β := by ring
    _ = ((3 : ℝ) ^ β / ((2 : ℝ) ^ (β + 1) - 1)) * C * |x - y| ^ β := by
        rw [hr_fac, div_eq_mul_inv]

/-- `2`-adic valuation `a(c, z2) = v_2((3 z2 + c).val)` on `ZMod (2^M)`. -/
def v2Adelic (M c : ℕ) (z2 : ZMod (2 ^ M)) : ℕ :=
  (3 * z2 + (c : ZMod (2 ^ M))).val.factorization 2

/-- Simultaneous `{2, 3, ∞}`-adelic Syracuse map `T_{3, c}` on `(ZMod (2^M)) × (ZMod (3^N)) × ℝ`
(returning the valuation `a = v2Adelic M c z2` together with the exact `(ZMod (2^(M - a))) × (ZMod (3^N)) × ℝ` image). -/
noncomputable def adelicSyracuse3c (M N c : ℕ) (p : ZMod (2 ^ M) × ZMod (3 ^ N) × ℝ) :
    Σ a : ℕ, ZMod (2 ^ (M - a)) × ZMod (3 ^ N) × ℝ :=
  let a := v2Adelic M c p.1
  ⟨a,
    (((3 * p.1 + (c : ZMod (2 ^ M))).val / 2 ^ a : ℕ) : ZMod (2 ^ (M - a))),
    (3 * p.2.1 + (c : ZMod (3 ^ N))) * ((2 : ZMod (3 ^ N)) ^ a)⁻¹,
    (3 * p.2.2 + (c : ℝ)) / (2 : ℝ) ^ a⟩

/-- Diagonal `{2, 3, ∞}`-adelic scaling `Φ_c(z2, z3, x) = (c z2, c z3, c x)`. -/
def adelicScale (M N c : ℕ) (p : ZMod (2 ^ M) × ZMod (3 ^ N) × ℝ) :
    ZMod (2 ^ M) × ZMod (3 ^ N) × ℝ :=
  ((c : ZMod (2 ^ M)) * p.1, (c : ZMod (3 ^ N)) * p.2.1, (c : ℝ) * p.2.2)

/-- Exact Syracuse map `T_{3, c}` on `ℚ`: `(3x + c) / 2^{v_2(num(3x + c))}`. -/
def syrQ (c : ℕ) (x : ℚ) : ℚ :=
  let y : ℚ := 3 * x + (c : ℚ)
  y / (2 : ℚ) ^ (y.num.natAbs.factorization 2)

/-- Exact positive odd integer Syracuse map `T_{3, c}` on `ℕ`: `(3n + c) / 2^{v_2(3n + c)}`. -/
def syrNat (c n : ℕ) : ℕ :=
  (3 * n + c) / 2 ^ ((3 * n + c).factorization 2)

private lemma v2Adelic_scale_inv (M c : ℕ) (hc : Nat.Coprime c 6) (z2 : ZMod (2 ^ M)) :
    v2Adelic M c ((c : ZMod (2 ^ M)) * z2) = v2Adelic M 1 z2 := by
  unfold v2Adelic
  set y : ZMod (2 ^ M) := 3 * z2 + 1
  have hcy : 3 * ((c : ZMod (2 ^ M)) * z2) + (c : ZMod (2 ^ M)) = (c : ZMod (2 ^ M)) * y := by
    dsimp [y]; ring
  rw [hcy]
  by_cases hy0 : y = 0
  · have h3z : (3 * z2 + ((1 : ℕ) : ZMod (2 ^ M))) = 0 := by simpa [y] using hy0
    rw [hy0, mul_zero, h3z]
  · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero y).mp h))
    have hc_cop : Nat.Coprime c (2 ^ M) :=
      (hc.coprime_dvd_right (by norm_num : 2 ∣ 6)).pow_right M
    have hcy_ne : (c : ZMod (2 ^ M)) * y ≠ 0 := by
      intro h0
      have hu : IsUnit (c : ZMod (2 ^ M)) := (ZMod.isUnit_iff_coprime c (2 ^ M)).mpr hc_cop
      exact hy0 ((hu.mul_right_eq_zero).mp h0)
    have hcy_pos : 0 < ((c : ZMod (2 ^ M)) * y).val :=
      Nat.pos_of_ne_zero (fun h => hcy_ne ((ZMod.val_eq_zero _).mp h))
    set a := y.val.factorization 2
    have hdvd_y : 2 ^ a ∣ y.val := Nat.ordProj_dvd y.val 2
    have hndvd_y : ¬ (2 ^ (a + 1) ∣ y.val) :=
      Nat.pow_succ_factorization_not_dvd hy_pos.ne' Nat.prime_two
    have ha_lt : a < M := by
      by_contra hge
      have hd : 2 ^ M ∣ y.val := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd_y
      exact (Nat.le_of_dvd hy_pos hd).not_gt y.val_lt
    have hval_cy : ((c : ZMod (2 ^ M)) * y).val = (c * y.val) % 2 ^ M := by
      have h : (c : ZMod (2 ^ M)) * y = (((c * y.val : ℕ)) : ZMod (2 ^ M)) := by simp
      rw [h, ZMod.val_natCast]
    have hdvd_a : 2 ^ a ∣ ((c : ZMod (2 ^ M)) * y).val := by
      rw [hval_cy]
      have h1 : 2 ^ a ∣ c * y.val := dvd_mul_of_dvd_right hdvd_y c
      have h2 : 2 ^ a ∣ 2 ^ M := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.dvd_mod_iff h2).mpr h1
    have hndvd_a1 : ¬ (2 ^ (a + 1) ∣ ((c : ZMod (2 ^ M)) * y).val) := by
      intro hd
      rw [hval_cy] at hd
      have h2 : 2 ^ (a + 1) ∣ 2 ^ M := Nat.pow_dvd_pow 2 (by omega)
      have h3 : 2 ^ (a + 1) ∣ c * y.val := (Nat.dvd_mod_iff h2).mp hd
      have hcop2 : Nat.Coprime (2 ^ (a + 1)) c :=
        (hc.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm.pow_left (a + 1)
      exact hndvd_y (hcop2.dvd_of_dvd_mul_left h3)
    have hle : a ≤ ((c : ZMod (2 ^ M)) * y).val.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hcy_pos.ne').mp hdvd_a
    have hlt : ((c : ZMod (2 ^ M)) * y).val.factorization 2 < a + 1 := by
      by_contra hge
      exact hndvd_a1 ((Nat.prime_two.pow_dvd_iff_le_factorization hcy_pos.ne').mpr (by omega))
    have h3z : (3 * z2 + ((1 : ℕ) : ZMod (2 ^ M))) = y := by simp [y]
    rw [h3z]
    omega

private lemma factorization2_mul_odd {c n : ℕ} (hc : c % 2 = 1) (hn : n ≠ 0) :
    (c * n).factorization 2 = n.factorization 2 := by
  have hc0 : c ≠ 0 := by omega
  rw [Nat.factorization_mul hc0 hn, Finsupp.add_apply]
  have hvc : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  omega

private lemma syrQ_scale_conj (c : ℕ) (hc : c % 2 = 1) (x : ℚ) :
    syrQ c ((c : ℚ) * x) = (c : ℚ) * syrQ 1 x := by
  unfold syrQ
  dsimp only
  set y : ℚ := 3 * x + 1
  have hy_eq : 3 * ((c : ℚ) * x) + (c : ℚ) = (c : ℚ) * y := by dsimp [y]; ring
  have hy1_eq : (3 : ℚ) * x + ((1 : ℕ) : ℚ) = y := by simp [y]
  rw [hy_eq, hy1_eq]
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero, zero_div, mul_zero]
  · have hc0 : c ≠ 0 := by omega
    have hcy_ne : (c : ℚ) * y ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hc0) hy0
    have hrel : ((c : ℚ) * y).num.natAbs * y.den = c * y.num.natAbs * ((c : ℚ) * y).den := by
      have hq : (((c : ℚ) * y).num : ℚ) * (y.den : ℚ) =
          ((c : ℤ) * y.num : ℚ) * (((c : ℚ) * y).den : ℚ) := by
        have h1 : (c : ℚ) * y = (((c : ℚ) * y).num : ℚ) / (((c : ℚ) * y).den : ℚ) :=
          (Rat.num_div_den _).symm
        have h2 : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
        have hd1 : (((c : ℚ) * y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
        have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz y)
        have h3 : (((c : ℚ) * y).num : ℚ) / (((c : ℚ) * y).den : ℚ) =
            (c : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) := by rw [← h1, ← h2]
        field_simp [hd1, hd2] at h3
        push_cast; linarith
      have hint : ((c : ℚ) * y).num * (y.den : ℤ) = (c : ℤ) * y.num * (((c : ℚ) * y).den : ℤ) := by
        exact_mod_cast hq
      have hnat := congr_arg Int.natAbs hint
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
      exact hnat
    have hd_dvd : ((c : ℚ) * y).den ∣ y.den := by
      have h := Rat.mul_den_dvd (c : ℚ) y
      simpa using h
    have hq_div : y.den / ((c : ℚ) * y).den ∣ c := by
      have hdpos : 0 < ((c : ℚ) * y).den := Rat.den_pos _
      have hmul : ((c : ℚ) * y).num.natAbs * (y.den / ((c : ℚ) * y).den) = c * y.num.natAbs := by
        have h1 : ((c : ℚ) * y).num.natAbs * (y.den / ((c : ℚ) * y).den) * ((c : ℚ) * y).den =
            c * y.num.natAbs * ((c : ℚ) * y).den := by
          rw [mul_assoc, Nat.div_mul_cancel hd_dvd, hrel]
        exact Nat.eq_of_mul_eq_mul_right hdpos h1
      have hcop_y : Nat.Coprime y.num.natAbs y.den := y.reduced
      have hcop_q : Nat.Coprime y.num.natAbs (y.den / ((c : ℚ) * y).den) :=
        hcop_y.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd)
      have hdvd_prod : (y.den / ((c : ℚ) * y).den) ∣ y.num.natAbs * c :=
        ⟨((c : ℚ) * y).num.natAbs, by linarith⟩
      exact hcop_q.symm.dvd_of_dvd_mul_left hdvd_prod
    have hq_odd : (y.den / ((c : ℚ) * y).den) % 2 = 1 := by
      rcases hq_div with ⟨k, hk⟩
      have hmod := congr_arg (· % 2) hk
      rw [Nat.mul_mod, hc] at hmod
      rcases Nat.mod_two_eq_zero_or_one (y.den / ((c : ℚ) * y).den) with h0 | h1
      · rw [h0] at hmod; simp at hmod
      · exact h1
    have hval_eq : ((c : ℚ) * y).num.natAbs.factorization 2 = y.num.natAbs.factorization 2 := by
      have hnum1 : ((c : ℚ) * y).num.natAbs ≠ 0 := by
        intro h0; exact hcy_ne (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
      have hnum2 : y.num.natAbs ≠ 0 := by
        intro h0; exact hy0 (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
      have hdpos : 0 < ((c : ℚ) * y).den := Rat.den_pos _
      have hmul : ((c : ℚ) * y).num.natAbs * (y.den / ((c : ℚ) * y).den) = c * y.num.natAbs := by
        have h1 : ((c : ℚ) * y).num.natAbs * (y.den / ((c : ℚ) * y).den) * ((c : ℚ) * y).den =
            c * y.num.natAbs * ((c : ℚ) * y).den := by
          rw [mul_assoc, Nat.div_mul_cancel hd_dvd, hrel]
        exact Nat.eq_of_mul_eq_mul_right hdpos h1
      have h1 := congr_arg (fun n => n.factorization 2) hmul
      rw [mul_comm ((c : ℚ) * y).num.natAbs, factorization2_mul_odd hq_odd hnum1,
          factorization2_mul_odd hc hnum2] at h1
      exact h1
    rw [hval_eq, mul_div_assoc]

private lemma syrQ_natCast (c n : ℕ) (_hn : 1 ≤ n) :
    syrQ c (n : ℚ) = ((syrNat c n : ℕ) : ℚ) := by
  unfold syrQ syrNat
  dsimp only
  have hcast : (3 : ℚ) * (n : ℚ) + (c : ℚ) = ((3 * n + c : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast]
  have hnum : (((3 * n + c : ℕ) : ℚ)).num.natAbs = 3 * n + c := by
    rw [Rat.num_natCast, Int.natAbs_natCast]
  rw [hnum]
  have hdvd : 2 ^ ((3 * n + c).factorization 2) ∣ 3 * n + c := Nat.ordProj_dvd (3 * n + c) 2
  have hpow_ne : ((2 : ℚ) ^ ((3 * n + c).factorization 2)) ≠ 0 := by positivity
  rw [div_eq_iff hpow_ne]
  have hnat : (3 * n + c) / 2 ^ ((3 * n + c).factorization 2) *
      2 ^ ((3 * n + c).factorization 2) = 3 * n + c := Nat.div_mul_cancel hdvd
  exact_mod_cast hnat.symm

/-- **Theorem 12 (Wave 265D — Exact `{2, 3, ∞}`-Adelic Scaling Conjugacy `3x + 1 ≅ 3x + c` & `c = 5` Cycle Bijection).**
1. For EVERY positive integer `c` with `Nat.Coprime c 6` and EVERY `M, N : ℕ`, the diagonal
   scaling `Φ_c(z2, z3, x) = (c z2, c z3, c x)` satisfies the exact `{2, 3, ∞}`-adelic
   conjugacy `T_{3, c} (Φ_c p) = Φ_c (T_{3, 1} p)` simultaneously at all three places
   (`v_2` invariant, `ZMod (2^(M - a))`, `ZMod (3^N)`, and `ℝ`).
2. Directly on `ℚ`, `syrQ c (c * x) = c * syrQ 1 x` identically for every odd `c` and every `x : ℚ`.
3. Explicitly for `c = 5`: EVERY positive integer cycle `(n_0, ..., n_{K-1})` of `3x + 5` maps
   bijectively under `x ↦ x / 5` onto an exact positive rational cycle of `3x + 1` (illustrated
   explicitly by `{1} ↦ {1/5}` and `{19, 31, 49} ↦ {19/5, 31/5, 49/5}`). -/
theorem theorem_s_adelic_scaling_conjugacy_3x_plus_c :
    -- (1) Exact simultaneous {2, 3, ∞}-adelic conjugacy for all coprime c to 6
    (∀ (M N c : ℕ) (_hc : Nat.Coprime c 6) (p : ZMod (2 ^ M) × ZMod (3 ^ N) × ℝ),
      let res1 := adelicSyracuse3c M N 1 p
      let resc := adelicSyracuse3c M N c (adelicScale M N c p)
      resc.1 = res1.1 ∧
      (∀ (h : resc.1 = res1.1),
        (cast (by rw [h]) resc.2.1 : ZMod (2 ^ (M - res1.1))) =
          (c : ZMod (2 ^ (M - res1.1))) * res1.2.1 ∧
        resc.2.2.1 = (c : ZMod (3 ^ N)) * res1.2.2.1 ∧
        resc.2.2.2 = (c : ℝ) * res1.2.2.2)) ∧
    -- (2) Exact global conjugacy on ℚ for every odd c
    (∀ (c : ℕ), c % 2 = 1 → ∀ x : ℚ, syrQ c ((c : ℚ) * x) = (c : ℚ) * syrQ 1 x) ∧
    -- (3) Explicit c = 5 bijection: every positive integer cycle of 3x + 5 maps bijectively under
    -- x ↦ x / 5 onto a positive rational cycle of 3x + 1, with concrete witnesses {1/5} & {19/5, 31/5, 49/5}
    ((∀ (K : ℕ) (cyc : Fin K → ℕ) (_hpos : ∀ i, 1 ≤ cyc i),
        (∀ i : Fin K, syrNat 5 (cyc i) = cyc ⟨(i.val + 1) % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          intro hK; subst hK; exact Fin.elim0 i))⟩) ↔
        (∀ i : Fin K,
          syrQ 1 ((cyc i : ℚ) / 5) =
            ((cyc ⟨(i.val + 1) % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
              intro hK; subst hK; exact Fin.elim0 i))⟩ : ℚ) / 5))) ∧
      syrQ 1 (1 / 5) = 1 / 5 ∧
      syrQ 1 (19 / 5) = 31 / 5 ∧ syrQ 1 (31 / 5) = 49 / 5 ∧ syrQ 1 (49 / 5) = 19 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N c hc p
    dsimp only [adelicSyracuse3c, adelicScale]
    have ha_eq : v2Adelic M c ((c : ZMod (2 ^ M)) * p.1) = v2Adelic M 1 p.1 :=
      v2Adelic_scale_inv M c hc p.1
    refine ⟨ha_eq, ?_⟩
    intro h
    set a := v2Adelic M 1 p.1
    refine ⟨?_, ?_, ?_⟩
    · -- 2-adic coordinate in ZMod (2^(M - a))
      have hcast_eq :
          (cast (by rw [h])
            ((((3 * ((c : ZMod (2 ^ M)) * p.1) + (c : ZMod (2 ^ M))).val /
                2 ^ v2Adelic M c ((c : ZMod (2 ^ M)) * p.1) : ℕ) :
              ZMod (2 ^ (M - v2Adelic M c ((c : ZMod (2 ^ M)) * p.1))))) :
            ZMod (2 ^ (M - a))) =
          (((3 * ((c : ZMod (2 ^ M)) * p.1) + (c : ZMod (2 ^ M))).val / 2 ^ a : ℕ) :
            ZMod (2 ^ (M - a))) := by
        generalize_proofs pf
        revert pf
        rw [ha_eq]
        intro _
        rfl
      rw [hcast_eq]
      set y : ZMod (2 ^ M) := 3 * p.1 + 1
      have hcy : 3 * ((c : ZMod (2 ^ M)) * p.1) + (c : ZMod (2 ^ M)) = (c : ZMod (2 ^ M)) * y := by
        dsimp [y]; ring
      rw [hcy]
      by_cases hy0 : y = 0
      · have h3p : (3 * p.1 + ((1 : ℕ) : ZMod (2 ^ M))) = 0 := by simpa [y] using hy0
        rw [hy0, mul_zero, h3p]; simp
      · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h0 => hy0 ((ZMod.val_eq_zero y).mp h0))
        have ha_eq_fac : a = y.val.factorization 2 := by
          dsimp [a, v2Adelic, y]; simp
        have hdvd_y : 2 ^ a ∣ y.val := by rw [ha_eq_fac]; exact Nat.ordProj_dvd y.val 2
        have ha_le : a ≤ M := by
          by_contra hgt
          have hd : 2 ^ M ∣ y.val := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd_y
          exact (Nat.le_of_dvd hy_pos hd).not_gt y.val_lt
        have hval_cy : ((c : ZMod (2 ^ M)) * y).val = (c * y.val) % 2 ^ M := by
          have h1 : (c : ZMod (2 ^ M)) * y = (((c * y.val : ℕ)) : ZMod (2 ^ M)) := by simp
          rw [h1, ZMod.val_natCast]
        have h2M : 2 ^ M = 2 ^ a * 2 ^ (M - a) := by rw [← pow_add, Nat.add_sub_of_le ha_le]
        have hdiv : ((c : ZMod (2 ^ M)) * y).val / 2 ^ a = (c * (y.val / 2 ^ a)) % 2 ^ (M - a) := by
          rw [hval_cy]
          have haux : ∀ yv : ℕ, 2 ^ a ∣ yv →
              (c * yv) % 2 ^ M / 2 ^ a = (c * (yv / 2 ^ a)) % 2 ^ (M - a) := by
            intro yv hd
            have hmul_y : c * yv = 2 ^ a * (c * (yv / 2 ^ a)) := by
              calc c * yv = c * (2 ^ a * (yv / 2 ^ a)) := by rw [Nat.mul_div_cancel' hd]
                _ = 2 ^ a * (c * (yv / 2 ^ a)) := by ring
            rw [hmul_y, h2M, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by positivity)]
          exact haux y.val hdvd_y
        rw [hdiv]
        have h3p : (3 * p.1 + ((1 : ℕ) : ZMod (2 ^ M))) = y := by simp [y]
        rw [h3p]
        simp [ZMod.natCast_mod, a]
    · -- 3-adic coordinate in ZMod (3^N)
      rw [ha_eq]
      ring
    · -- Archimedean coordinate in ℝ
      rw [ha_eq]
      ring
  · intro c hc x
    exact syrQ_scale_conj c hc x
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro K cyc hpos
      have h5 : (5 : ℕ) % 2 = 1 := by norm_num
      constructor
      · intro hcyc i
        have hstep := hcyc i
        have hQ := syrQ_scale_conj 5 h5 ((cyc i : ℚ) / 5)
        have h5mul : ((5 : ℕ) : ℚ) * ((cyc i : ℚ) / 5) = (cyc i : ℚ) := by push_cast; ring
        rw [h5mul, syrQ_natCast 5 (cyc i) (hpos i), hstep] at hQ
        norm_num at hQ
        linarith
      · intro hcyc i
        have hstep := hcyc i
        have hQ := syrQ_scale_conj 5 h5 ((cyc i : ℚ) / 5)
        have h5mul : ((5 : ℕ) : ℚ) * ((cyc i : ℚ) / 5) = (cyc i : ℚ) := by push_cast; ring
        rw [h5mul, syrQ_natCast 5 (cyc i) (hpos i), hstep] at hQ
        norm_num at hQ
        have hnatQ : ((syrNat 5 (cyc i) : ℕ) : ℚ) =
            ((cyc ⟨(i.val + 1) % K, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
              intro hK; subst hK; exact Fin.elim0 i))⟩ : ℕ) : ℚ) := by linarith
        exact_mod_cast hnatQ
    · have h := syrQ_scale_conj 5 (by norm_num) (1 / 5 : ℚ)
      have h1 : ((5 : ℕ) : ℚ) * (1 / 5 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
      rw [h1, syrQ_natCast 5 1 (by norm_num)] at h
      have hs : syrNat 5 1 = 1 := by
        unfold syrNat
        have hv : (3 * 1 + 5).factorization 2 = 3 := by
          have : 3 * 1 + 5 = 2 ^ 3 := by norm_num
          rw [this, Nat.prime_two.factorization_pow]; simp
        rw [hv]; norm_num
      rw [hs] at h; norm_num at h; linarith
    · have h := syrQ_scale_conj 5 (by norm_num) (19 / 5 : ℚ)
      have h1 : ((5 : ℕ) : ℚ) * (19 / 5 : ℚ) = ((19 : ℕ) : ℚ) := by norm_num
      rw [h1, syrQ_natCast 5 19 (by norm_num)] at h
      have hs : syrNat 5 19 = 31 := by
        unfold syrNat
        have hv : (3 * 19 + 5).factorization 2 = 1 := by
          have : 3 * 19 + 5 = 2 ^ 1 * 31 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
        rw [hv]; norm_num
      rw [hs] at h; norm_num at h; linarith
    · have h := syrQ_scale_conj 5 (by norm_num) (31 / 5 : ℚ)
      have h1 : ((5 : ℕ) : ℚ) * (31 / 5 : ℚ) = ((31 : ℕ) : ℚ) := by norm_num
      rw [h1, syrQ_natCast 5 31 (by norm_num)] at h
      have hs : syrNat 5 31 = 49 := by
        unfold syrNat
        have hv : (3 * 31 + 5).factorization 2 = 1 := by
          have : 3 * 31 + 5 = 2 ^ 1 * 49 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
        rw [hv]; norm_num
      rw [hs] at h; norm_num at h; linarith
    · have h := syrQ_scale_conj 5 (by norm_num) (49 / 5 : ℚ)
      have h1 : ((5 : ℕ) : ℚ) * (49 / 5 : ℚ) = ((49 : ℕ) : ℚ) := by norm_num
      rw [h1, syrQ_natCast 5 49 (by norm_num)] at h
      have hs : syrNat 5 49 = 19 := by
        unfold syrNat
        have hv : (3 * 49 + 5).factorization 2 = 3 := by
          have : 3 * 49 + 5 = 2 ^ 3 * 19 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
        rw [hv]; norm_num
      rw [hs] at h; norm_num at h; linarith

end Pillar3AdelicGap

end Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap

#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_ballot_safe_swap_invariance_EKL
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_ballot_two_step_kill_margin_and_rho_sq
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_ballot_zero_penalty_backward_induction
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_polymer_2replica_exact_bound_state
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_polymer_spike_plus_sea_ratio_identity
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_lacoin_pair_tilt_exact_offdiag_vanishing
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_lacoin_elem_power_and_bessel_tail
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_sol_single_slab_cauchy_schwarz_and_sunit_3term_free
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_mellin_q4_sign_flip_and_5x_supermartingale
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_adelic_2adic_level_nilpotency
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_adelic_holder_wasserstein_contraction
#print axioms Collatz.Wave266.BallotKillLacoinPolymerAndAdelicGap.theorem_s_adelic_scaling_conjugacy_3x_plus_c
