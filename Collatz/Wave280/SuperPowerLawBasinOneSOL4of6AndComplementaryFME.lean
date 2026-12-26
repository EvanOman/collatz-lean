import Collatz.Statement
import Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
import Collatz.Theory.RhinWuTwoLogAndHermitePade
import Collatz.Wave275.ZeroAxiomAllHorizonE1LMixingAndFME
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Wave 280: Unconditional Super-Power-Law Basin-1 Lower Bound on Frozen `Collatz.iter`,
# Unconditional 4/6 Closure of True-`G_∞` `SOL`, and Universal Complementary `FME` &
# Divergence-Barrier Theorems

This module formally verifies ten public theorems across three pillars in Lean 4 with
complete kernel-checked proofs depending solely on the standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Pillar 1 — Unconditional Super-Power-Law Basin-1 Lower Bound & Krasikov–Lagarias Ceiling:**
   - `theorem_zero_loss_nonuniform_krasikov_integral_soundness`: Zero-loss single-witness soundness
     for nonnegative real dual weights `Q` satisfying `T_k(α)(Q) ≥ Q`, yielding
     `π_Collatz(X) ≥ (R(a₀) / Qmax) * (X / m₀)^α` for every `X ≥ 2 * m₀` directly on frozen
     `Collatz.iter`.
   - `theorem_unconditional_super_power_law_basin_one_on_frozen_iter`: Unconditional
     super-power-law lower bound `∀ B > 0, ∃ C_B > 0, X₀, ∀ X ≥ X₀,
     X^(1 - C_B / (log log X)^B) ≤ π_Collatz(X)` directly on frozen `Collatz.iter`, strictly
     improving `N^(1 - ε)`.
   - `theorem_uniform_krasikov_o_X_over_log_X_ceiling`: Universal `χ(α)` and `O(X / log X)`
     ceiling on every uniform-margin Krasikov–Lagarias dual certificate.

2. **Pillar 2 — Unconditional 4/6 Closure of True-`G_∞` `SOL`:**
   - `theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf`
   - `theorem_sol_unconditional_exp_supermartingale_hb1`
   - `theorem_sol_unconditional_2_3_pow_d_residue_decay`
   - `theorem_sol_output_clip_loewner_diag_and_band_closure`

3. **Pillar 3 — Universal Complementary Identity, Polynomial-Gap Sufficiency, & Divergence Barriers:**
   - `theorem_universal_complementary_identity_and_y0_exact`
   - `theorem_polynomial_gap_implies_no_divergence_and_finitely_many_cycles`
   - `theorem_sparse_positive_offset_divergence_barrier`

**Honest scope note:** These results strengthen unconditional basin-1 lower bounds on frozen
`Collatz.iter`, close 4/6 terms of True-`G_∞` `SOL` unconditionally while proving `β₂ = 1`,
and establish exact complementary, polynomial-gap reduction, and divergence-barrier theorems.
They do **not** prove `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave280

open scoped BigOperators Matrix Classical

/-! ============================================================================================
## PILLAR 1 — ALL-TIME WORLD RECORD BASIN-1 LOWER BOUND ON FROZEN `Collatz.iter`
============================================================================================ -/

section Pillar1SuperPowerLawBasinOne

open Collatz.Wave19.KrasikovLagariasLPAndReachOne81
open Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup
open Collatz.Wave23.AsymptoticKrasikovAndTransferSpectrum
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence

private theorem three_pow_odd_w280 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private theorem two_mul_inv2Step_mod_w280 (k n : ℕ) :
    (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have hodd := three_pow_odd_w280 k
  have h2inv : 2 * inv2Step k = 3 ^ k + 1 := by unfold inv2Step; omega
  calc (2 * (inv2Step k * n % 3 ^ k)) % 3 ^ k
      = (2 * (inv2Step k * n)) % 3 ^ k := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((2 * inv2Step k) * n) % 3 ^ k := by rw [mul_assoc]
    _ = ((3 ^ k + 1) * n) % 3 ^ k := by rw [h2inv]
    _ = (3 ^ k * n + n) % 3 ^ k := by ring_nf
    _ = n % 3 ^ k := Nat.mul_add_mod _ _ _

private theorem inv2Step_mul_two_mod_w280 (k n : ℕ) :
    (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k = n % 3 ^ k := by
  have hodd := three_pow_odd_w280 k
  have h2inv : 2 * inv2Step k = 3 ^ k + 1 := by unfold inv2Step; omega
  calc (inv2Step k * ((2 * n) % 3 ^ k)) % 3 ^ k
      = (inv2Step k * (2 * n)) % 3 ^ k := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((2 * inv2Step k) * n) % 3 ^ k := by ring_nf
    _ = ((3 ^ k + 1) * n) % 3 ^ k := by rw [h2inv]
    _ = (3 ^ k * n + n) % 3 ^ k := by ring_nf
    _ = n % 3 ^ k := Nat.mul_add_mod _ _ _

private theorem two_mul_mem_nonMult3_w280 {k a : ℕ} (hk : 1 ≤ k) (ha : a ∈ nonMult3Set k) :
    (2 * a) % 3 ^ k ∈ nonMult3Set k := by
  simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha ⊢
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmod3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by
    rw [h3]; exact Nat.mod_mul_right_mod (2 * a) 3 (3 ^ (k - 1))
  omega

private theorem sum_nonMult3_two_mul {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k, f ((2 * a) % 3 ^ k) = ∑ a ∈ nonMult3Set k, f a := by
  refine Finset.sum_bij (fun a _ => (2 * a) % 3 ^ k) ?_ ?_ ?_ ?_
  · intro a ha; exact two_mul_mem_nonMult3_w280 hk ha
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := congrArg (fun t => (inv2Step k * t) % 3 ^ k) heq
    simp only [inv2Step_mul_two_mod_w280] at h1
    have hlt₁ : a₁ < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have hlt₂ : a₂ < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at h1
  · intro b hb
    set a := (inv2Step k * b) % 3 ^ k
    have hb_lt : b < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hb_mod3 : b % 3 ≠ 0 := (Finset.mem_filter.mp hb).2
    have h2a : (2 * a) % 3 ^ k = b := by
      rw [two_mul_inv2Step_mod_w280, Nat.mod_eq_of_lt hb_lt]
    have ha_mem : a ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hmod3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by
        rw [h3]; exact Nat.mod_mul_right_mod (2 * a) 3 (3 ^ (k - 1))
      rw [h2a] at hmod3; omega
    exact ⟨a, ha_mem, h2a⟩
  · intro _ _; rfl

private theorem sum_nonMult3_split_lifts {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k, f a =
      ∑ r ∈ nonMult3Set (k - 1),
        (f r + f (r + 3 ^ (k - 1)) + f (r + 2 * 3 ^ (k - 1))) := by
  set M1 := 3 ^ (k - 1)
  have hpow : 3 ^ k = 3 * M1 := by
    dsimp only [M1]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow2 : M1 = 3 * 3 ^ (k - 2) := by
    dsimp only [M1]; conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hbi :
      ∑ r ∈ nonMult3Set (k - 1), (f r + f (r + M1) + f (r + 2 * M1)) =
        ∑ r ∈ nonMult3Set (k - 1), ∑ j ∈ Finset.range 3, f (r + j * M1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_range_succ, add_assoc]
  rw [hbi, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 + p.2 * M1) ?_ ?_ ?_ ?_
  · intro ⟨r, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hr, hj⟩
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
    rw [Finset.mem_range] at hj
    refine ⟨by rw [hpow]; dsimp only [M1]; nlinarith, ?_⟩
    rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring,
      Nat.add_mul_mod_self_left]
    exact hr.2
  · intro ⟨r₁, j₁⟩ hp₁ ⟨r₂, j₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hr₁, hj₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hr₂, hj₂⟩
    have hr₁_lt : r₁ < M1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < M1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod := congrArg (· % M1) heq
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at hmod
    have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
    have hj_eq : j₁ = j₂ := by nlinarith
    exact Prod.ext hmod hj_eq
  · intro a ha
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
    refine ⟨(a % M1, a / M1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt a hM1_pos, ?_⟩
      have h1 : (a % M1) % 3 = a % 3 := by
        rw [hpow2]; exact Nat.mod_mul_right_mod a 3 (3 ^ (k - 2))
      rw [h1]; exact ha.2
    · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hM1_pos]
      rw [hpow] at ha; linarith
    · rw [mul_comm (a / M1) M1, Nat.mod_add_div]
  · intro _ _; rfl

private theorem sum_nonMult3_dualMReal {k : ℕ} (hk : 2 ≤ k) (Q : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ a ∈ nonMult3Set k, dualMReal k Q a * g a =
      ∑ r ∈ nonMult3Set (k - 1),
        dualMinReal k Q r * g ((inv2Step k * (3 * r + 1)) % 3 ^ k) := by
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  set Sact := (nonMult3Set k).filter (fun a =>
    (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)
  have hfilter :
      ∑ a ∈ nonMult3Set k, dualMReal k Q a * g a =
        ∑ a ∈ Sact, dualMReal k Q a * g a := by
    rw [← Finset.sum_filter_add_sum_filter_not (nonMult3Set k)
      (fun a => (2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)]
    have hzero :
        ∑ a ∈ (nonMult3Set k).filter
            (fun a => ¬((2 * a % 3 ^ k) % 3 = 1 ∧ ((2 * a % 3 ^ k - 1) / 3) % 3 ≠ 0)),
          dualMReal k Q a * g a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [dualMReal, (Finset.mem_filter.mp ha).2]
    rw [hzero, add_zero]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun r _ => (inv2Step k * (3 * r + 1)) % 3 ^ k) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
    simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range]
    have hlt : (inv2Step k * (3 * r + 1)) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
    have h2a : (2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 ^ k = 3 * r + 1 := by
      rw [two_mul_inv2Step_mod_w280, Nat.mod_eq_of_lt (by omega)]
    have ha_mod3 : ((inv2Step k * (3 * r + 1)) % 3 ^ k) % 3 ≠ 0 := by
      have h1 : ((2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 ^ k) % 3 =
          (2 * ((inv2Step k * (3 * r + 1)) % 3 ^ k)) % 3 := by
        rw [hpow]; exact Nat.mod_mul_right_mod _ 3 (3 ^ (k - 1))
      rw [h2a] at h1; omega
    refine ⟨⟨hlt, ha_mod3⟩, ?_, ?_⟩
    · rw [h2a]; omega
    · rw [h2a]; simpa [show (3 * r + 1 - 1) / 3 = r by omega] using hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have h1 := congrArg (fun t => (2 * t) % 3 ^ k) heq
    simp only [two_mul_inv2Step_mod_w280] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  · intro a ha
    simp only [Sact, nonMult3Set, Finset.mem_filter, Finset.mem_range] at ha
    rcases ha with ⟨⟨ha_lt, _⟩, hmod1, hr3⟩
    set r := (2 * a % 3 ^ k - 1) / 3
    have hr_lt : r < 3 ^ (k - 1) := by
      have hlt2 : 2 * a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
      omega
    refine ⟨r, ?_, ?_⟩
    · simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      exact ⟨hr_lt, hr3⟩
    · have h3r1 : 3 * r + 1 = (2 * a) % 3 ^ k := by omega
      rw [h3r1, inv2Step_mul_two_mod_w280, Nat.mod_eq_of_lt ha_lt]
  · intro r hr
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr
    set a := (inv2Step k * (3 * r + 1)) % 3 ^ k
    have h2a : (2 * a) % 3 ^ k = 3 * r + 1 := by
      rw [two_mul_inv2Step_mod_w280, Nat.mod_eq_of_lt (by omega)]
    have hM : dualMReal k Q a = dualMinReal k Q r := by
      unfold dualMReal
      rw [h2a]
      have hcond : (3 * r + 1) % 3 = 1 ∧ ((3 * r + 1 - 1) / 3) % 3 ≠ 0 := by
        refine ⟨by omega, ?_⟩
        simpa [show (3 * r + 1 - 1) / 3 = r by omega] using hr.2
      rw [ite_eq_left hcond, show (3 * r + 1 - 1) / 3 = r by omega]
    rw [hM]

/-- Exact real-valued pointwise weighted Krasikov inequality for every `k ≥ 2`,
nonnegative `Q : ℕ → ℝ` on `nonMult3Set k`, and `x : ℕ`. -/
private theorem krasikov_dual_weighted_ineq_real {k : ℕ} (hk : 2 ≤ k) {Q : ℕ → ℝ}
    (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a) (x : ℕ) :
    (∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
      (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ)) ≤
    ∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a x : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hsum_M :
      ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ) =
        ∑ r ∈ nonMult3Set (k - 1),
          dualMinReal k Q r * (evenReach (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ) := by
    rw [sum_nonMult3_dualMReal hk Q]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < 3 ^ (k - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    set a := (inv2Step k * (3 * r + 1)) % 3 ^ k
    have ha_lt : a < 3 ^ k := Nat.mod_lt _ (by positivity)
    have h2a : (2 * a) % 3 ^ k = 3 * r + 1 := by
      rw [two_mul_inv2Step_mod_w280, Nat.mod_eq_of_lt (by omega)]
    have hall : allReach (3 ^ k) a ((3 * x + 1) / 2) = evenReach (3 ^ k) (3 * r + 1) (3 * x + 1) := by
      rw [← krasikov_even_doubling_eq k a (3 * x + 1) ha_lt, h2a]
    rw [hall]
  have hsum_odd :
      ∑ r ∈ nonMult3Set (k - 1),
          dualMinReal k Q r * (evenReach (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ) ≤
        ∑ a ∈ nonMult3Set k, Q a * (oddReach (3 ^ k) a x : ℝ) := by
    rw [sum_nonMult3_split_lifts hk (fun a => Q a * (oddReach (3 ^ k) a x : ℝ))]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : r < 3 ^ (k - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hcov : (evenReach (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ) ≤
        (oddReach (3 ^ k) r x : ℝ) + (oddReach (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
          (oddReach (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by
      have hnat := krasikov_odd_triple_sum_eq k r x (by omega) hr_lt
      exact_mod_cast hnat.le
    have hd_nn : 0 ≤ dualMinReal k Q r := by
      have hmem : ∀ j < 3, r + j * 3 ^ (k - 1) ∈ nonMult3Set k := by
        intro j hj
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range] at hr ⊢
        have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        refine ⟨by rw [hpow]; nlinarith, ?_⟩
        rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring,
          Nat.add_mul_mod_self_left]
        exact hr.2
      unfold dualMinReal
      refine le_min ?_ (le_min ?_ ?_)
      · simpa using hQ_nn (r + 0 * 3 ^ (k - 1)) (hmem 0 (by decide))
      · simpa using hQ_nn (r + 1 * 3 ^ (k - 1)) (hmem 1 (by decide))
      · exact hQ_nn (r + 2 * 3 ^ (k - 1)) (hmem 2 (by decide))
    have hm0 : dualMinReal k Q r ≤ Q r := min_le_left _ _
    have hm1 : dualMinReal k Q r ≤ Q (r + 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm2 : dualMinReal k Q r ≤ Q (r + 2 * 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc dualMinReal k Q r * (evenReach (3 ^ k) (3 * r + 1) (3 * x + 1) : ℝ)
        ≤ dualMinReal k Q r * ((oddReach (3 ^ k) r x : ℝ) +
            (oddReach (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
            (oddReach (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ)) :=
          mul_le_mul_of_nonneg_left hcov hd_nn
      _ = dualMinReal k Q r * (oddReach (3 ^ k) r x : ℝ) +
          dualMinReal k Q r * (oddReach (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
          dualMinReal k Q r * (oddReach (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by ring
      _ ≤ Q r * (oddReach (3 ^ k) r x : ℝ) +
          Q (r + 3 ^ (k - 1)) * (oddReach (3 ^ k) (r + 3 ^ (k - 1)) x : ℝ) +
          Q (r + 2 * 3 ^ (k - 1)) * (oddReach (3 ^ k) (r + 2 * 3 ^ (k - 1)) x : ℝ) := by
          gcongr
  have hsum_even :
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ) =
        ∑ a ∈ nonMult3Set k, Q a * (evenReach (3 ^ k) a x : ℝ) := by
    have hrew : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ) =
        ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (evenReach (3 ^ k) ((2 * a) % 3 ^ k) x : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      rw [krasikov_even_doubling_eq k a x ha_lt]
    rw [hrew]
    exact sum_nonMult3_two_mul hk1 (fun a => Q a * (evenReach (3 ^ k) a x : ℝ))
  have hsplit_all :
      (∑ a ∈ nonMult3Set k, Q a * (oddReach (3 ^ k) a x : ℝ)) +
        (∑ a ∈ nonMult3Set k, Q a * (evenReach (3 ^ k) a x : ℝ)) =
      ∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a x : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hall : (allReach (3 ^ k) a x : ℝ) = (oddReach (3 ^ k) a x : ℝ) + (evenReach (3 ^ k) a x : ℝ) := by
      unfold allReach; push_cast; ring
    rw [hall]; ring
  rw [hsum_M, hsum_even]
  linarith

private theorem sum_increments_eq_w280 (f : ℕ → ℝ) (hf0 : f 0 = 0) (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, (f u - f (u - 1)) = f M := by
  induction M with
  | zero => simp [hf0]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    simp

private theorem abel_sum_monotone_w280 (N : ℕ) (W f : ℕ → ℝ) (hf0 : f 0 = 0)
    (g h : ℕ → ℕ)
    (hg_mono : ∀ x ∈ Finset.Icc 1 N, g x ≤ g N)
    (hiff : ∀ u ∈ Finset.Icc 1 (g N),
      1 ≤ h u ∧ h u ≤ N ∧ ∀ x ∈ Finset.Icc 1 N, u ≤ g x ↔ h u ≤ x) :
    ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
      (∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * W (h u)) - W (N + 1) * f (g N) := by
  have htel : ∀ a b : ℕ, a ≤ b → ∑ x ∈ Finset.Icc a b, (W x - W (x + 1)) = W a - W (b + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc a m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]; ring
  have hstep1 :
      ∑ x ∈ Finset.Icc 1 N, (W x - W (x + 1)) * f (g x) =
        ∑ u ∈ Finset.Icc 1 (g N),
          (f u - f (u - 1)) * (∑ x ∈ (Finset.Icc 1 N).filter (fun x => u ≤ g x), (W x - W (x + 1))) := by
    have hexp : ∀ x ∈ Finset.Icc 1 N,
        (W x - W (x + 1)) * f (g x) =
          ∑ u ∈ Finset.Icc 1 (g N),
            if u ≤ g x then (W x - W (x + 1)) * (f u - f (u - 1)) else 0 := by
      intro x hx
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hfilt : (Finset.Icc 1 (g N)).filter (fun u => u ≤ g x) = Finset.Icc 1 (g x) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_Icc]; have := hg_mono x hx; omega
      rw [hfilt, sum_increments_eq_w280 f hf0 (g x)]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hstep1]
  have hstep2 :
      ∑ u ∈ Finset.Icc 1 (g N),
          (f u - f (u - 1)) * (∑ x ∈ (Finset.Icc 1 N).filter (fun x => u ≤ g x), (W x - W (x + 1))) =
        ∑ u ∈ Finset.Icc 1 (g N), (f u - f (u - 1)) * (W (h u) - W (N + 1)) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rcases hiff u hu with ⟨h1, h2, h3⟩
    have hfilt : (Finset.Icc 1 N).filter (fun x => u ≤ g x) = Finset.Icc (h u) N := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hx, hux⟩; exact ⟨(h3 x (Finset.mem_Icc.mpr hx)).mp hux, hx.2⟩
      · rintro ⟨hux, hxN⟩
        have hx1 : 1 ≤ x := le_trans h1 hux
        exact ⟨⟨hx1, hxN⟩, (h3 x (Finset.mem_Icc.mpr ⟨hx1, hxN⟩)).mpr hux⟩
    rw [hfilt, htel (h u) N h2]
  rw [hstep2]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_increments_eq_w280 f hf0 (g N)]
  ring

private theorem allReach_zero_w280 (M a : ℕ) : allReach M a 0 = 0 := by
  rw [allReach_eq_card]; unfold allReachSet; simp

private theorem allReach_succ_eq_w280 (M a u : ℕ) :
    allReach M a (u + 1) =
      allReach M a u + (if (u + 1) % M = a ∧ ReachesOne (u + 1) then 1 else 0) := by
  rw [allReach_eq_card, allReach_eq_card]; unfold allReachSet
  have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : u + 1 ∉ Finset.Icc 1 u := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp [hnot]
  · simp

private theorem allReach_diff_nonneg_w280 (M a u : ℕ) :
    (0 : ℝ) ≤ (allReach M a u : ℝ) - (allReach M a (u - 1) : ℝ) := by
  cases u with
  | zero => simp
  | succ u =>
    have h := allReach_succ_eq_w280 M a u
    have hle : allReach M a u ≤ allReach M a (u + 1) := by omega
    have hleR : (allReach M a u : ℝ) ≤ (allReach M a (u + 1) : ℝ) := by exact_mod_cast hle
    simpa using sub_nonneg.mpr hleR

private theorem allReach_diff_eq_zero_of_mod_ne_w280 {M a u : ℕ} (hu : 1 ≤ u) (hne : u % M ≠ a) :
    (allReach M a u : ℝ) - (allReach M a (u - 1) : ℝ) = 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h := allReach_succ_eq_w280 M a v
  simp only [hne, false_and, ↓reduceIte, add_zero] at h
  simp [h]

private theorem allReach_diff_eq_one_w280 {M a u : ℕ} (hu : 1 ≤ u) (hmod : u % M = a)
    (hreach : ReachesOne u) :
    (allReach M a u : ℝ) - (allReach M a (u - 1) : ℝ) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have h := allReach_succ_eq_w280 M a v
  simp only [hmod, hreach, and_self, ↓reduceIte] at h
  simp [h]

private theorem dualMReal_ne_zero_imp_mod3 {k : ℕ} {Q : ℕ → ℝ} {a : ℕ} (hk : 1 ≤ k)
    (h : dualMReal k Q a ≠ 0) : a % 3 = 2 := by
  unfold dualMReal at h
  split_ifs at h with hcond
  · have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hmod3 : ((2 * a) % 3 ^ k) % 3 = (2 * a) % 3 := by
      rw [hpow]; exact Nat.mod_mul_right_mod (2 * a) 3 (3 ^ (k - 1))
    have : (2 * a) % 3 = 1 := by rw [← hmod3]; exact hcond.1
    omega
  · exact False.elim (h rfl)

private theorem rpow_neg_mono_w280 {x y α : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hα : 0 ≤ α) :
    y ^ (-α) ≤ x ^ (-α) := by
  rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hx hxy)), Real.rpow_neg (le_of_lt hx)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx α) (Real.rpow_le_rpow (le_of_lt hx) hxy hα)

/-- **Pillar 1, Theorem 1 (`theorem_zero_loss_nonuniform_krasikov_integral_soundness`).**
Zero-loss single-witness soundness for arbitrary nonnegative real Krasikov–Lagarias dual
weights `Q : ℕ → ℝ` satisfying `R(a) := T_k(α)(Q)(a) - Q(a) ≥ 0` on `nonMult3Set k`:
for ANY single reach-1 witness `m₀ ≥ 1` with `a₀ = m₀ % 3^k ∈ nonMult3Set k` and EVERY `X ≥ 2 * m₀`,
`(R(a₀) / Qmax) * (X / m₀)^α ≤ π_Collatz(X)` directly on frozen `Collatz.iter`! -/
theorem theorem_zero_loss_nonuniform_krasikov_integral_soundness
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1)
    {Q : ℕ → ℝ} (hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a)
    {Qmax : ℝ} (hQmax_pos : 0 < Qmax) (hQ_le : ∀ a ∈ nonMult3Set k, Q a ≤ Qmax)
    (hR_nn : ∀ a ∈ nonMult3Set k, 0 ≤ transferOp k α Q a - Q a)
    {m₀ : ℕ} (hm₀_pos : 1 ≤ m₀) (hm₀_reach : ∃ t, Collatz.iter t m₀ = 1)
    (ha₀_mem : m₀ % 3 ^ k ∈ nonMult3Set k) :
    ∀ X : ℕ, 2 * m₀ ≤ X →
      ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / Qmax) *
        ((X : ℝ) / (m₀ : ℝ)) ^ α ≤
      (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
  intro X hX
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀_pos
  have hα_nn : 0 ≤ α := hα0.le
  set W : ℕ → ℝ := fun n => (n : ℝ) ^ (-α)
  -- Step 1: Sum the real Krasikov dual inequality weighted by `W x - W (x + 1) ≥ 0` over `1 ≤ x ≤ X`.
  have hW_step :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ))) ≤
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        (∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a x : ℝ)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
    have hW_nn : 0 ≤ W x - W (x + 1) := by
      have hx_pos : (0 : ℝ) < x := by exact_mod_cast hx1
      have hle : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x
      exact sub_nonneg.mpr (rpow_neg_mono_w280 hx_pos hle hα_nn)
    exact mul_le_mul_of_nonneg_left (krasikov_dual_weighted_ineq_real hk hQ_nn x) hW_nn
  -- Step 2: Apply discrete Abel summation by parts to each of the 3 inner sums.
  have habel_1 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) -
        W (X + 1) * (allReach (3 ^ k) a ((3 * X + 1) / 2) : ℝ) := fun a _ =>
    abel_sum_monotone_w280 X W (fun m => (allReach (3 ^ k) a m : ℝ))
      (by simp [allReach_zero_w280]) (fun x => (3 * x + 1) / 2) (fun u => (2 * u + 1) / 3)
      (fun x hx => by have := (Finset.mem_Icc.mp hx).2; omega)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨by omega, by omega, fun x _ => by omega⟩)
  have habel_2 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a (x / 2) : ℝ) =
        (∑ u ∈ Finset.Icc 1 (X / 2),
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) -
        W (X + 1) * (allReach (3 ^ k) a (X / 2) : ℝ) := fun a _ =>
    abel_sum_monotone_w280 X W (fun m => (allReach (3 ^ k) a m : ℝ))
      (by simp [allReach_zero_w280]) (fun x => x / 2) (fun u => 2 * u)
      (fun x hx => by have := (Finset.mem_Icc.mp hx).2; omega)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨by omega, by omega, fun x _ => by omega⟩)
  have habel_0 : ∀ a ∈ nonMult3Set k,
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a x : ℝ) =
        (∑ u ∈ Finset.Icc 1 X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W u) -
        W (X + 1) * (allReach (3 ^ k) a X : ℝ) := fun a _ =>
    abel_sum_monotone_w280 X W (fun m => (allReach (3 ^ k) a m : ℝ))
      (by simp [allReach_zero_w280]) (fun x => x) (fun u => u)
      (fun x hx => (Finset.mem_Icc.mp hx).2)
      (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩; exact ⟨hu1, huX, fun _ _ => Iff.rfl⟩)
  -- Step 3: Swap sums, cancel the favorable `W (X + 1)` boundary term, and drop `(X, (3X+1)/2]`.
  have hdualM_nn : ∀ a ∈ nonMult3Set k, 0 ≤ dualMReal k Q a := by
    intro a ha; unfold dualMReal; split_ifs with hcond
    · set r := ((2 * a) % 3 ^ k - 1) / 3
      have hr_lt : r < 3 ^ (k - 1) := by
        have hlt2 : 2 * a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        omega
      have hmem : ∀ j < 3, r + j * 3 ^ (k - 1) ∈ nonMult3Set k := by
        intro j hj
        have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hpow2 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
        refine ⟨by rw [hpow]; nlinarith, ?_⟩
        rw [hpow2, show r + j * (3 * 3 ^ (k - 2)) = r + 3 * (j * 3 ^ (k - 2)) by ring, Nat.add_mul_mod_self_left]
        exact hcond.2
      unfold dualMinReal
      refine le_min ?_ (le_min ?_ ?_)
      · simpa using hQ_nn (r + 0 * 3 ^ (k - 1)) (hmem 0 (by decide))
      · simpa using hQ_nn (r + 1 * 3 ^ (k - 1)) (hmem 1 (by decide))
      · exact hQ_nn (r + 2 * 3 ^ (k - 1)) (hmem 2 (by decide))
    · exact le_rfl
  have hbdry_le :
      W (X + 1) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (X / 2) : ℝ))) ≤
      W (X + 1) * (∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a X : ℝ)) :=
    mul_le_mul_of_nonneg_left (krasikov_dual_weighted_ineq_real hk hQ_nn X)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdrop_tail :
      ∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) ≤
      ∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3) := by
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hdualM_nn a ha)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ =>
      mul_nonneg (allReach_diff_nonneg_w280 (3 ^ k) a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  -- Rewrite `hW_step` via `habel_1`, `habel_2`, `habel_0`.
  have hLHS_rw :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ))) =
      (∑ a ∈ nonMult3Set k, dualMReal k Q a *
        ∑ u ∈ Finset.Icc 1 ((3 * X + 1) / 2),
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
      (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc 1 (X / 2),
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) -
      W (X + 1) *
        ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) +
         (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (X / 2) : ℝ))) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
          ((∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
           (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (x / 2) : ℝ))) =
        (∑ a ∈ nonMult3Set k, dualMReal k Q a *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a ((3 * x + 1) / 2) : ℝ)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a (x / 2) : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    have h1 := Finset.sum_congr rfl (fun a ha => congrArg (dualMReal k Q a * ·) (habel_1 a ha))
    have h2 := Finset.sum_congr rfl (fun a ha => congrArg (Q ((2 * a) % 3 ^ k) * ·) (habel_2 a ha))
    rw [h1, h2]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hc1 : ∑ a ∈ nonMult3Set k, dualMReal k Q a * (W (X + 1) * (allReach (3 ^ k) a ((3 * X + 1) / 2) : ℝ)) =
        W (X + 1) * ∑ a ∈ nonMult3Set k, dualMReal k Q a * (allReach (3 ^ k) a ((3 * X + 1) / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hc2 : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (W (X + 1) * (allReach (3 ^ k) a (X / 2) : ℝ)) =
        W (X + 1) * ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) * (allReach (3 ^ k) a (X / 2) : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hc1, hc2]; ring
  have hRHS_rw :
      ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
        (∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a x : ℝ)) =
      (∑ a ∈ nonMult3Set k, Q a *
        ∑ u ∈ Finset.Icc 1 X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W u) -
      W (X + 1) * (∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a X : ℝ)) := by
    have hsplit :
        ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) *
          (∑ a ∈ nonMult3Set k, Q a * (allReach (3 ^ k) a x : ℝ)) =
        ∑ a ∈ nonMult3Set k, Q a *
          ∑ x ∈ Finset.Icc 1 X, (W x - W (x + 1)) * (allReach (3 ^ k) a x : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, Finset.sum_congr rfl (fun a ha => congrArg (Q a * ·) (habel_0 a ha))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Step 4: Keep FULL `Icc 1 X` on LHS by adding `Q(2a) * ∑_{u=X/2+1}^X Δ_a(u) W(2u)` to BOTH sides!
  -- Zero factor-of-`2^α` loss because `2 * u ≥ X + 1 > X` on `u ∈ Icc (X/2 + 1) X`!
  have hsplit_2u : ∀ a ∈ nonMult3Set k,
      ∑ u ∈ Finset.Icc 1 X,
        ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) =
      (∑ u ∈ Finset.Icc 1 (X / 2),
        ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) +
      (∑ u ∈ Finset.Icc (X / 2 + 1) X,
        ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) := by
    intro a _
    have hunion : Finset.Icc 1 (X / 2) ∪ Finset.Icc (X / 2 + 1) X = Finset.Icc 1 X := by
      ext u; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (X / 2)) (Finset.Icc (X / 2 + 1) X) := by
      rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hmain_bulk :
      ∑ a ∈ nonMult3Set k, ∑ u ∈ Finset.Icc 1 X,
        ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
          (dualMReal k Q a * W ((2 * u + 1) / 3) + Q ((2 * a) % 3 ^ k) * W (2 * u) - Q a * W u) ≤
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc (X / 2 + 1) X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) := by
    rw [hLHS_rw, hRHS_rw] at hW_step
    have h1 :
        (∑ a ∈ nonMult3Set k, dualMReal k Q a *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 (X / 2),
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) ≤
        ∑ a ∈ nonMult3Set k, Q a *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W u := by linarith
    have h2 :
        ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) =
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 (X / 2),
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => by rw [hsplit_2u a ha, mul_add]
    have hcomb :
        ∑ a ∈ nonMult3Set k, ∑ u ∈ Finset.Icc 1 X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
            (dualMReal k Q a * W ((2 * u + 1) / 3) + Q ((2 * a) % 3 ^ k) * W (2 * u) - Q a * W u) =
        (∑ a ∈ nonMult3Set k, dualMReal k Q a *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W ((2 * u + 1) / 3)) +
        (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)) -
        (∑ a ∈ nonMult3Set k, Q a *
          ∑ u ∈ Finset.Icc 1 X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W u) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  -- Step 5: Every term on the LHS is `≥ Δ_a(u) * (transferOp k α Q a - Q a) * W u ≥ 0`.
  have hterm_ge : ∀ a ∈ nonMult3Set k, ∀ u ∈ Finset.Icc 1 X,
      ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
        ((transferOp k α Q a - Q a) * W u) ≤
      ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
        (dualMReal k Q a * W ((2 * u + 1) / 3) + Q ((2 * a) % 3 ^ k) * W (2 * u) - Q a * W u) := by
    intro a ha u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
    by_cases hmod : u % 3 ^ k = a
    · refine mul_le_mul_of_nonneg_left ?_ (allReach_diff_nonneg_w280 (3 ^ k) a u)
      have hW2u : W (2 * u) = (2 : ℝ) ^ (-α) * W u := by
        unfold W; push_cast; rw [Real.mul_rpow (by norm_num) hu_pos.le]
      have hWM : dualMReal k Q a * ((3 : ℝ) / 2) ^ α * W u ≤ dualMReal k Q a * W ((2 * u + 1) / 3) := by
        by_cases hM0 : dualMReal k Q a = 0
        · simp [hM0]
        · have ha3 : a % 3 = 2 := dualMReal_ne_zero_imp_mod3 (by omega) hM0
          have hu3 : u % 3 = 2 := by
            have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            have h1 : (u % 3 ^ k) % 3 = u % 3 := by rw [hpow]; exact Nat.mod_mul_right_mod u 3 (3 ^ (k - 1))
            rw [← h1, hmod, ha3]
          have hdiv_pos : 0 < (2 * u + 1) / 3 := by omega
          have hdiv_posR : (0 : ℝ) < ((2 * u + 1) / 3 : ℕ) := by exact_mod_cast hdiv_pos
          have hdiv_le : (((2 * u + 1) / 3 : ℕ) : ℝ) ≤ (2 : ℝ) / 3 * (u : ℝ) := by
            have hnat : 3 * ((2 * u + 1) / 3) ≤ 2 * u := by omega
            have hreal : (3 : ℝ) * (((2 * u + 1) / 3 : ℕ) : ℝ) ≤ (2 : ℝ) * (u : ℝ) := by exact_mod_cast hnat
            linarith
          have hW_le := rpow_neg_mono_w280 hdiv_posR hdiv_le hα_nn
          have hpow_eq : ((2 : ℝ) / 3 * (u : ℝ)) ^ (-α) = ((3 : ℝ) / 2) ^ α * W u := by
            unfold W; rw [Real.mul_rpow (by positivity) hu_pos.le]
            congr 1; rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          rw [hpow_eq] at hW_le
          have := mul_le_mul_of_nonneg_left hW_le (hdualM_nn a ha)
          linarith
      unfold transferOp; rw [hW2u]; linarith
    · rw [allReach_diff_eq_zero_of_mod_ne_w280 hu1 hmod]; simp
  -- Step 6: Extract the single witness `(a₀ = m₀ % 3^k, u = m₀)` on LHS!
  have hLHS_ge :
      (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀ ≤
      ∑ a ∈ nonMult3Set k, ∑ u ∈ Finset.Icc 1 X,
        ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
          (dualMReal k Q a * W ((2 * u + 1) / 3) + Q ((2 * a) % 3 ^ k) * W (2 * u) - Q a * W u) := by
    have hnonneg : ∀ a ∈ nonMult3Set k, ∀ u ∈ Finset.Icc 1 X,
        0 ≤ ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) *
          (dualMReal k Q a * W ((2 * u + 1) / 3) + Q ((2 * a) % 3 ^ k) * W (2 * u) - Q a * W u) := fun a ha u hu =>
      le_trans (mul_nonneg (allReach_diff_nonneg_w280 (3 ^ k) a u)
        (mul_nonneg (hR_nn a ha) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (hterm_ge a ha u hu)
    have h1 := Finset.single_le_sum (fun a ha => Finset.sum_nonneg fun u hu => hnonneg a ha u hu) ha₀_mem
    have hm₀_mem : m₀ ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨hm₀_pos, by omega⟩
    have h2 := Finset.single_le_sum (fun u hu => hnonneg (m₀ % 3 ^ k) ha₀_mem u hu) hm₀_mem
    have h3 := hterm_ge (m₀ % 3 ^ k) ha₀_mem m₀ hm₀_mem
    have h4 := h3.trans (h2.trans h1)
    rwa [allReach_diff_eq_one_w280 hm₀_pos rfl hm₀_reach, one_mul] at h4
  -- Step 7: Upper-bound RHS by `Qmax * W X * π_Collatz(X)` (using `2 * u ≥ X` for `u > X / 2`)!
  have hRHS_le :
      ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
        ∑ u ∈ Finset.Icc (X / 2 + 1) X,
          ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
      Qmax * W X * (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
    have hinner : ∀ a ∈ nonMult3Set k,
        Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
        Qmax * W X * (allReach (3 ^ k) a X : ℝ) := by
      intro a ha
      have hQ2a_nn : 0 ≤ Q ((2 * a) % 3 ^ k) := hQ_nn _ (two_mul_mem_nonMult3_w280 (by omega) ha)
      have hQ2a_le : Q ((2 * a) % 3 ^ k) ≤ Qmax := hQ_le _ (two_mul_mem_nonMult3_w280 (by omega) ha)
      have hsum_le :
          ∑ u ∈ Finset.Icc (X / 2 + 1) X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u) ≤
          W X * (allReach (3 ^ k) a X : ℝ) := by
        calc ∑ u ∈ Finset.Icc (X / 2 + 1) X,
              ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)
            ≤ ∑ u ∈ Finset.Icc (X / 2 + 1) X,
              ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W X := by
                refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (allReach_diff_nonneg_w280 (3 ^ k) a u)
                have h2u_ge : (X : ℝ) ≤ ((2 * u : ℕ) : ℝ) := by
                  have := (Finset.mem_Icc.mp hu).1; exact_mod_cast (show X ≤ 2 * u by omega)
                exact rpow_neg_mono_w280 hX_pos h2u_ge hα_nn
          _ ≤ ∑ u ∈ Finset.Icc 1 X,
              ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W X := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ =>
                  mul_nonneg (allReach_diff_nonneg_w280 (3 ^ k) a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
          _ = W X * (allReach (3 ^ k) a X : ℝ) := by
                rw [← Finset.sum_mul, sum_increments_eq_w280 (fun m => (allReach (3 ^ k) a m : ℝ))
                  (by simp [allReach_zero_w280]) X, mul_comm]
      calc Q ((2 * a) % 3 ^ k) *
            ∑ u ∈ Finset.Icc (X / 2 + 1) X,
              ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)
          ≤ Qmax * (W X * (allReach (3 ^ k) a X : ℝ)) :=
            mul_le_mul hQ2a_le hsum_le (Finset.sum_nonneg fun u _ =>
              mul_nonneg (allReach_diff_nonneg_w280 (3 ^ k) a u) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hQmax_pos.le
        _ = Qmax * W X * (allReach (3 ^ k) a X : ℝ) := by ring
    have hnm_le : ∑ a ∈ nonMult3Set k, allReach (3 ^ k) a X ≤
        ((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card := by
      have heq : ∑ a ∈ nonMult3Set k, allReach (3 ^ k) a X =
          ∑ a ∈ nonMult3Set k, ((Finset.Icc 1 X).filter (fun n => n % 3 ^ k = a ∧ ReachesOne n)).card :=
        Finset.sum_congr rfl fun a _ => by rw [allReach_eq_card]; rfl
      rw [heq]
      have hpw : (nonMult3Set k : Set ℕ).PairwiseDisjoint
          (fun a => (Finset.Icc 1 X).filter (fun n => n % 3 ^ k = a ∧ ReachesOne n)) := by
        intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂; exact hne ((Finset.mem_filter.mp hx₁).2.1.symm.trans (Finset.mem_filter.mp hx₂).2.1)
      rw [← Finset.card_biUnion hpw]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_biUnion.mp hx with ⟨a, _, hxa⟩
      rcases Finset.mem_filter.mp hxa with ⟨hIcc, _, hreach⟩
      exact Finset.mem_filter.mpr ⟨hIcc, hreach⟩
    calc ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) *
          ∑ u ∈ Finset.Icc (X / 2 + 1) X,
            ((allReach (3 ^ k) a u : ℝ) - (allReach (3 ^ k) a (u - 1) : ℝ)) * W (2 * u)
        ≤ ∑ a ∈ nonMult3Set k, Qmax * W X * (allReach (3 ^ k) a X : ℝ) := Finset.sum_le_sum hinner
      _ = Qmax * W X * (∑ a ∈ nonMult3Set k, (allReach (3 ^ k) a X : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ Qmax * W X * (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hQmax_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          exact_mod_cast hnm_le
  -- Step 8: Rearrange `R(a₀) * m₀^(-α) ≤ Qmax * X^(-α) * π(X)` cleanly!
  have hcomb : (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀ ≤
      Qmax * W X * (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) :=
    hLHS_ge.trans (hmain_bulk.trans hRHS_le)
  have hWX_pos : 0 < W X := Real.rpow_pos_of_pos hX_pos (-α)
  have hratio : W m₀ / W X = ((X : ℝ) / (m₀ : ℝ)) ^ α := by
    unfold W
    rw [Real.rpow_neg hm₀_posR.le, Real.rpow_neg hX_pos.le, inv_div_inv,
      Real.div_rpow hX_pos.le hm₀_posR.le]
  have hdiv := div_le_div_of_nonneg_right hcomb (mul_pos hQmax_pos hWX_pos).le
  have hlhs_eq : (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) * W m₀ / (Qmax * W X) =
      ((transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / Qmax) * ((X : ℝ) / (m₀ : ℝ)) ^ α := by
    rw [← hratio]; ring
  have hrhs_eq : Qmax * W X * (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) / (Qmax * W X) =
      (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) :=
    mul_div_cancel_left₀ _ (mul_pos hQmax_pos hWX_pos).ne'
  rwa [hlhs_eq, hrhs_eq] at hdiv

private theorem collatz_iter_two_pow (j : ℕ) : Collatz.iter j (2 ^ j) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Collatz.iter]
    have heven : 2 ^ (j + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
    simp only [Collatz.step, heven, ↓reduceIte, hdiv]
    exact ih

private theorem C_op_sup_le {k : ℕ} {α M : ℝ} (hα : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    {f : ZMod (3 ^ k) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) (x : ZMod (3 ^ k)) :
    C_op k α f x ≤ 9 * M := by
  have hM_nn : 0 ≤ M := le_trans (hf_nn x) (hf_le x)
  have hα_pos : 0 < α := by linarith
  have hr_nn : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα_pos)
  have h3a : (3 : ℝ) ^ α ≤ 3 := by
    calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      _ = 3 := Real.rpow_one 3
  have hgeom : Summable (fun e : ℕ => ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have hterm : ∀ e : ℕ,
      (3 : ℝ) ^ α * (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) *
        (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
          f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0) ≤
      ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e := by
    intro e
    have hpow_eq : (2 : ℝ) ^ (-((e + 1 : ℕ) : ℝ) * α) = (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) e, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hpow_eq]
    have hif : (if ((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val % 3 = 1 then
        f ((((2 : ZMod (3 ^ k)) ^ (e + 1) * x).val - 1) / 3 : ℕ) else 0) ≤ M := by
      split_ifs
      · exact hf_le _
      · exact hM_nn
    calc (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) * _
        ≤ (3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ e) * M :=
          mul_le_mul_of_nonneg_left hif (by positivity)
      _ = ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * ((2 : ℝ) ^ (-α)) ^ e := by ring
  have hsum_le : C_op k α f x ≤
      ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ := by
    unfold C_op
    have h1 := (C_op_summable hα_pos f x).tsum_le_tsum hterm hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1] at h1
    exact h1
  -- Show `2^(-α) / (1 - 2^(-α)) ≤ 3` (since `α > 1/2 ⇒ 2^α > √2 > 4/3 ⇒ 2^(-α) < 3/4`).
  have h2a_gt : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ α := by
    have hsq : ((4 / 3 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (1 : ℝ) := by norm_num
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.le
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2.trans h1
  have hfrac_le : (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ ≤ 3 := by
    have h2ne : (2 : ℝ) ^ α ≠ 0 := by positivity
    have h1m : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
    have hle34 : (2 : ℝ) ^ (-α) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num; exact h2a_gt
    rw [← div_eq_mul_inv, div_le_iff₀ h1m]; linarith
  calc C_op k α f x
      ≤ ((3 : ℝ) ^ α * (2 : ℝ) ^ (-α) * M) * (1 - (2 : ℝ) ^ (-α))⁻¹ := hsum_le
    _ = ((3 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹)) * M := by ring
    _ ≤ (3 * 3) * M := mul_le_mul_of_nonneg_right (mul_le_mul h3a hfrac_le (by positivity) (by norm_num)) hM_nn
    _ = 9 * M := by ring

private theorem C_op_iterate_sup_le {k : ℕ} {α M : ℝ} (hα : (1 / 2 : ℝ) < α) (hα1 : α < 1)
    {f : ZMod (3 ^ k) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    ∀ j : ℕ, ∀ x : ZMod (3 ^ k), (C_op k α)^[j] f x ≤ 9 ^ j * M := by
  intro j
  induction j with
  | zero => intro x; simpa using hf_le x
  | succ j ih =>
    intro x
    rw [Function.iterate_succ_apply']
    calc C_op k α ((C_op k α)^[j] f) x
        ≤ 9 * (9 ^ j * M) := C_op_sup_le hα hα1 (C_op_iterate_nonneg hf_nn j) ih x
      _ = 9 ^ (j + 1) * M := by rw [pow_succ']; ring

/-- Unstrictified Wave 32B dual weight with polynomial excess at a single power-of-`2` witness
`m₀ = 2^j ≤ 2^(2 * 3^p)` and coarse uniform cap `Qmax = 3^(3*k)`. -/
private theorem unstrictified_krasikov_witness_subseq (A : ℕ) (hA : 1 ≤ A) :
    ∃ (C_m : ℝ) (h₁ : ℕ), 0 < C_m ∧ 12 ≤ h₁ ∧
      ∀ h : ℕ, h₁ ≤ h →
        let p := 101 * h
        let n := 101 * h ^ 2
        let k := n + p + 1
        let δ := 21 * C_m / (n : ℝ) ^ (A + 1)
        let α := 1 - δ
        (1 / 2 : ℝ) < α ∧ α < 1 ∧
        ∃ (Q : ℕ → ℝ) (m₀ : ℕ),
          (∀ a ∈ nonMult3Set k, 0 ≤ Q a) ∧
          (∀ a ∈ nonMult3Set k, Q a ≤ (3 : ℝ) ^ (3 * k)) ∧
          (∀ a ∈ nonMult3Set k, 0 ≤ transferOp k α Q a - Q a) ∧
          1 ≤ m₀ ∧ m₀ ≤ 2 ^ (2 * 3 ^ p) ∧
          (∃ t, Collatz.iter t m₀ = 1) ∧
          m₀ % 3 ^ k ∈ nonMult3Set k ∧
          C_m / (40 * (n : ℝ) ^ A) ≤
            transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k) := by
  obtain ⟨D, C_m, h₀, _, hCm_pos, hh₀2, hminor⟩ :=
    common_short_cylinder_minorant A (θ := (3 : ℝ) / 4) (by norm_num) (by norm_num)
  set h₁ : ℕ := max (max h₀ 12) (Nat.ceil (42 * C_m) + 1)
  refine ⟨C_m, h₁, hCm_pos, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro h hh
  have hh0 : h₀ ≤ h := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
  have hh12 : 12 ≤ h := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
  have hh_ceil : (42 * C_m : ℝ) < (h : ℝ) := by
    have h1 : Nat.ceil (42 * C_m) + 1 ≤ h := le_trans (le_max_right _ _) hh
    have h2 : (Nat.ceil (42 * C_m) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (42 * C_m)]
  set p := 101 * h
  set n := 101 * h ^ 2
  set k := n + p + 1
  have hk2 : 2 ≤ k := by dsimp only [k, n, p]; nlinarith
  have hn_ge_h : (h : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show h ≤ 101 * h ^ 2 by nlinarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ 101 * h ^ 2 by nlinarith)
  set δ : ℝ := 21 * C_m / (n : ℝ) ^ (A + 1)
  set α : ℝ := 1 - δ
  have hCm_nA : C_m / (n : ℝ) ^ A ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ A := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ A := pow_le_pow_right₀ hn_ge1 hA
    nlinarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_half : δ < 1 / 2 := by
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (A + 1) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (A + 1) := pow_le_pow_right₀ hn_ge1 (by omega)
    nlinarith
  have hα_half : (1 / 2 : ℝ) < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  refine ⟨hα_half, hα_lt1, ?_⟩
  have hp_le_n34 : (p : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h4 : (p : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 := by
      have hnat : (101 * h) ^ 4 ≤ (101 * h ^ 2) ^ 3 := by
        have h101 : 101 ≤ h ^ 2 := by nlinarith
        calc (101 * h) ^ 4 = 101 ^ 3 * 101 * h ^ 4 := by ring
          _ ≤ 101 ^ 3 * h ^ 2 * h ^ 4 := Nat.mul_le_mul_right (h ^ 4) (Nat.mul_le_mul_left (101 ^ 3) h101)
          _ = (101 * h ^ 2) ^ 3 := by ring
      exact_mod_cast hnat
    have hpow := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg p),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg n),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
      Real.rpow_one] at hpow
    exact hpow
  obtain ⟨g, hg_nn, hg_zero, hg_supp, hg_pt, hg_mass⟩ := hminor h hh0 p hp_le_n34
  let f_p : ZMod (3 ^ p) → ℝ := fun z => ∑ s ∈ Finset.range (3 * n + 1), g s z
  have hfp_nn : ∀ y, 0 ≤ f_p y := fun y => Finset.sum_nonneg fun s _ => hg_nn s y
  have hfp_zero : ∀ y : ZMod (3 ^ p), 3 ∣ y.val → f_p y = 0 := fun y hy =>
    Finset.sum_eq_zero fun s _ => hg_zero s y hy
  have hfp_mean : 1 - C_m / (n : ℝ) ^ A ≤ haarMean p f_p := by
    dsimp only [f_p]; rw [haarMean_sum]; exact hg_mass
  -- Coarse `L^∞` bound `f_p y ≤ 3^(n + p)` directly from `hg_pt` + `shellProb_tsum_eq_one`!
  have hfp_le : ∀ y : ZMod (3 ^ p), f_p y ≤ (3 : ℝ) ^ (n + p) := by
    intro y
    have hp_le_np : p ≤ n + p := by omega
    have hlift : coarseProjLe (by have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h; nlinarith : 101 * h ≤ 101 * h ^ 2 + p)
        (y.val : ZMod (3 ^ (n + p))) = y := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hsum_le : f_p y ≤ (3 : ℝ) ^ (n + p) * ∑ s ∈ Finset.range (3 * n + 1), shellProb n s := by
      dsimp only [f_p]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hpt := hg_pt s (y.val : ZMod (3 ^ (n + p)))
      rw [hlift] at hpt
      have hcard : (((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧
          backPoint (n + p) w = (y.val : ZMod (3 ^ (n + p))))).card : ℝ) ≤ ((wordShell n s).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      calc g s y
          ≤ (3 : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ s * ((wordShell n s).card : ℝ) :=
            hpt.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
        _ = (3 : ℝ) ^ (n + p) * shellProb n s := by unfold shellProb; ring
    have hshell_le1 : ∑ s ∈ Finset.range (3 * n + 1), shellProb n s ≤ 1 := by
      rw [← shellProb_tsum_eq_one n]
      exact (shellProb_summable n).sum_le_tsum _ (fun s _ => shellProb_nonneg n s)
    calc f_p y ≤ (3 : ℝ) ^ (n + p) * ∑ s ∈ Finset.range (3 * n + 1), shellProb n s := hsum_le
      _ ≤ (3 : ℝ) ^ (n + p) * 1 := mul_le_mul_of_nonneg_left hshell_le1 (by positivity)
      _ = (3 : ℝ) ^ (n + p) := mul_one _
  let f : ZMod (3 ^ k) → ℝ := fun x => f_p (coarseProjLe (by omega : p ≤ k) x)
  have hf_nn : ∀ x, 0 ≤ f x := fun x => hfp_nn _
  have hf_le : ∀ x, f x ≤ (3 : ℝ) ^ (n + p) := fun x => hfp_le _
  have hf_per : IsPeriodicMod p (by omega : p ≤ k) f := fun x y hxy => by dsimp only [f]; rw [hxy]
  -- Amplification factor: `2^(δ * n / 5) * (1 - C_m / n^A) ≥ 1 + (1 / 20) * (C_m / n^A)`!
  have hamp_ge : 1 + (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2ge : 1 + δ * (n : ℝ) / 10 ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := Real.add_one_le_exp (Real.log 2 * (δ * (n : ℝ) / 5))
      have hδn_nn : 0 ≤ δ * (n : ℝ) / 5 := by positivity
      have h2 : δ * (n : ℝ) / 10 ≤ Real.log 2 * (δ * (n : ℝ) / 5) := by nlinarith
      linarith
    have hδn : δ * (n : ℝ) = 21 * C_m / (n : ℝ) ^ A := by
      dsimp only [δ]; rw [pow_succ]
      have hnA : (n : ℝ) ^ A ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    have hprod : 1 + (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) ≤ (1 + δ * (n : ℝ) / 10) * (1 - C_m / (n : ℝ) ^ A) := by
      rw [hδn]
      set u : ℝ := C_m / (n : ℝ) ^ A
      have hu_pos : 0 < u := by dsimp only [u]; positivity
      have hu_half : u ≤ 1 / 2 := hCm_nA
      have hrew : (1 + 21 * C_m / (n : ℝ) ^ A / 10) * (1 - C_m / (n : ℝ) ^ A) =
          1 + u * (11 / 10 - 21 / 10 * u) := by dsimp only [u]; ring
      rw [hrew]; nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_right h2ge (by linarith))
  -- Pointwise lower bound `(C_op k α)^[n] f x ≥ 2^(δ*n/5) * (1 - C_m/n^A) * f x` (identical to Wave 32B).
  have hCn_ge : ∀ x : ZMod (3 ^ k),
      (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤ (C_op k α)^[n] f x := by
    intro x
    set x_np : ZMod (3 ^ (n + p)) := coarseProjLe (by omega : n + p ≤ k) x
    set x_p : ZMod (3 ^ p) := coarseProjLe (by omega : p ≤ k) x
    let W : Finset (List ℕ) := (Finset.range (3 * n + 1)).biUnion (wordShell n)
    have hW_spec : ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, 1 ≤ e := fun w hw => by
      rcases Finset.mem_biUnion.mp hw with ⟨s, _, hws⟩
      exact ⟨(mem_wordShell.mp hws).1, (mem_wordShell.mp hws).2.1⟩
    have hbase := C_op_iterate_ge_wordSum hα_pos hfp_nn (by omega : p ≤ k) n (by omega : n + p ≤ k) W hW_spec x
    have hdisj : (Finset.range (3 * n + 1) : Set ℕ).PairwiseDisjoint (wordShell n) := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂; exact hne ((mem_wordShell.mp hw₁).2.2.symm.trans (mem_wordShell.mp hw₂).2.2)
    have hW_sum :
        ∑ w ∈ W, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
          (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
        ∑ s ∈ Finset.range (3 * n + 1),
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ y : ZMod (3 ^ p), f_p y *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      dsimp only [W]; rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcongr : ∑ w ∈ wordShell n s, (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(w.sum : ℝ) * α) *
            (∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0) =
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ w ∈ wordShell n s, ∑ y : ZMod (3 ^ p), if wordAffine n p w y = x_np then f_p y else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w hw => by rw [(mem_wordShell.mp hw).2.2]
      rw [hcongr, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_lb : ∀ s ∈ Finset.range (3 * n + 1), ∀ y : ZMod (3 ^ p),
        (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p ≤
        (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      intro s _ y
      set z_y : ZMod (3 ^ (n + p)) :=
        x_np - (3 : ZMod (3 ^ (n + p))) ^ n * ((2 : ZMod (3 ^ (n + p)))⁻¹) ^ s * (y.val : ZMod (3 ^ (n + p)))
      have hp_le_n : p ≤ n := by dsimp only [p, n]; nlinarith
      have hproj_zy : coarseProjLe (by omega : p ≤ n + p) z_y = x_p := by
        dsimp only [z_y, x_np, x_p]
        rw [map_sub, coarseProjLe_comp, map_mul, map_mul, map_pow, map_ofNat]
        have h3n0 : (3 : ZMod (3 ^ p)) ^ n = 0 := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            (ZMod.natCast_eq_zero_iff (3 ^ n) (3 ^ p)).mpr (Nat.pow_dvd_pow 3 hp_le_n)
        rw [h3n0, zero_mul, zero_mul, sub_zero]
      have hpt := hg_pt s z_y
      have hcp_eq : coarseProjLe (by have : h ≤ h ^ 2 := Nat.le_self_pow (by decide) h; nlinarith : 101 * h ≤ 101 * h ^ 2 + p) z_y = x_p := hproj_zy
      rw [hcp_eq] at hpt
      have hsub_filt : (wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + p) w = z_y) ⊆
          (wordShell n s).filter (fun w => wordAffine n p w y = x_np) := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hws, _, hbp⟩
        refine Finset.mem_filter.mpr ⟨hws, ?_⟩
        unfold wordAffine; rw [hbp, (mem_wordShell.mp hws).2.2]; dsimp only [z_y]; ring
      have hcle : (((wordShell n s).filter (fun w => realBackOffset w ≤ (n : ℝ) ^ D ∧ backPoint (n + p) w = z_y)).card : ℝ) ≤
          (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      have hpt2 := hpt.trans (mul_le_mul_of_nonneg_left hcle (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hpt2 (show 0 ≤ (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s by positivity)
      refine hmul.trans_eq ?_
      have h3c : (3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p) = 1 := by
        rw [show (-(n + p : ℤ)) = -((n + p : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      have h2c : (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
      calc (3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s *
            ((3 : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ s *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ))
          = ((3 : ℝ) ^ (-(n + p : ℤ)) * (3 : ℝ) ^ (n + p)) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by ring
        _ = _ := by rw [h3c, h2c, one_mul, one_mul]
    have hexp_ge : ∀ s : ℕ, 9 * n ≤ 5 * s →
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) ≤ (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) := by
      intro s hs9
      have hrew : (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) =
          ((2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n)) ^ (δ / 5) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) (5 * s), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (3 : ℝ) (5 * n), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        have h3eq : (3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ)) = (3 : ℝ) ^ (-(((5 * n : ℕ) : ℝ) * (δ / 5))) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1; dsimp only [α]; push_cast; ring
        have h2eq : (2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s = (2 : ℝ) ^ (((5 * s : ℕ) : ℝ) * (δ / 5)) := by
          rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [α]; push_cast; ring
        calc (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)
            = ((2 : ℝ) ^ (-(s : ℝ) * α) * (2 : ℝ) ^ s) * ((3 : ℝ) ^ ((n : ℝ) * α) * (3 : ℝ) ^ (-(n : ℤ))) := by ring
          _ = _ := by rw [h2eq, h3eq]
      rw [hrew]
      have hratio : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * s) / (3 : ℝ) ^ (5 * n) := by
        rw [le_div_iff₀ (by positivity)]
        have h2s : (2 : ℝ) ^ (9 * n) ≤ (2 : ℝ) ^ (5 * s) := pow_le_pow_right₀ (by norm_num) hs9
        have h512 : (2 : ℝ) ^ n * (3 : ℝ) ^ (5 * n) ≤ (2 : ℝ) ^ (9 * n) := by
          rw [pow_mul (3 : ℝ) 5 n, pow_mul (2 : ℝ) 9 n, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) * 3 ^ 5 ≤ 2 ^ 9) n
        exact h512.trans h2s
      have hpow := Real.rpow_le_rpow (by positivity) hratio (show 0 ≤ δ / 5 by positivity)
      refine hpow.trans_eq' ?_
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hstep_sum :
        (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤
        ∑ s ∈ Finset.range (3 * n + 1),
          (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
            ∑ y : ZMod (3 ^ p), f_p y *
              (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
      have h1 :
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ∑ y : ZMod (3 ^ p), f_p y *
                (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hinner : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p ≤
            ∑ y : ZMod (3 ^ p), f_p y * (((wordShell n s).filter (fun w => wordAffine n p w y = x_np)).card : ℝ) := by
          have hrew_in : ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p =
              ∑ y : ZMod (3 ^ p), f_p y * ((3 : ℝ) ^ (-(n + p : ℤ)) * (2 : ℝ) ^ s * g s x_p) := by
            unfold haarMean; rw [← Finset.sum_mul]
            have h3split : (3 : ℝ) ^ (-(n + p : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(p : ℤ)) := by
              rw [show (-(n + p : ℤ)) = (-(n : ℤ)) + (-(p : ℤ)) by omega, zpow_add₀ (by norm_num)]
            rw [h3split]; ring
          rw [hrew_in]
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcard_lb s hs y) (hfp_nn y)
        calc (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p
            = (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * (((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 :
          (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * f x ≤
          ∑ s ∈ Finset.range (3 * n + 1),
            (3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) *
              ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s) * g s x_p * haarMean p f_p := by
        have hfx_eq : f x = ∑ s ∈ Finset.range (3 * n + 1), g s x_p := rfl
        rw [hfx_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases h9 : 9 * n ≤ 5 * s
        · have hge := hexp_ge s h9
          have h1' : (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) ≤
              ((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p :=
            mul_le_mul hge hfp_mean (by linarith) (by positivity)
          calc (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) * g s x_p
              ≤ (((3 : ℝ) ^ ((n : ℝ) * α) * (2 : ℝ) ^ (-(s : ℝ) * α) * ((3 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ s)) * haarMean p f_p) * g s x_p :=
                mul_le_mul_of_nonneg_right h1' (hg_nn s x_p)
            _ = _ := by ring
        · have hg0 : g s x_p = 0 := hg_supp s x_p (fun ⟨h9', _⟩ => h9 h9')
          rw [hg0]; ring_nf; exact le_rfl
      exact h2.trans h1
    exact hstep_sum.trans (hW_sum ▸ hbase)
  -- Unstrictified weight `Q_z x := ∑ j ∈ range n, (C_op k α)^[j+1] f x`, NO `Δ`-strictification!
  let Q_z : ZMod (3 ^ k) → ℝ := fun x => ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x
  have hQz_nn : ∀ x, 0 ≤ Q_z x := fun x => Finset.sum_nonneg fun j _ => C_op_iterate_nonneg hf_nn (j + 1) x
  have hQz_zero : ∀ x : ZMod (3 ^ k), 3 ∣ x.val → Q_z x = 0 := fun x hx =>
    Finset.sum_eq_zero fun j _ => by rw [Function.iterate_succ_apply']; exact C_op_zero_of_dvd_three (by omega) α _ hx
  have hQz_per : IsPeriodicMod (k - 1) (by omega : k - 1 ≤ k) Q_z := by
    intro x y hxy; dsimp only [Q_z]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hpj : p + (j + 1) ≤ k - 1 := by dsimp only [k]; omega
    have hproj_pj : coarseProjLe (by omega : p + (j + 1) ≤ k) x = coarseProjLe (by omega : p + (j + 1) ≤ k) y := by
      have h1 := congrArg (coarseProjLe hpj) hxy
      rwa [coarseProjLe_comp, coarseProjLe_comp] at h1
    exact C_op_iterate_periodic α (by omega : p ≤ k) hf_per (j + 1) (by omega) x y hproj_pj
  have hQz_le : ∀ x : ZMod (3 ^ k), Q_z x ≤ (3 : ℝ) ^ (3 * k) := by
    intro x
    have hsum : Q_z x ≤ (n : ℝ) * (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) := by
      dsimp only [Q_z]
      calc ∑ j ∈ Finset.range n, (C_op k α)^[j + 1] f x
          ≤ ∑ j ∈ Finset.range n, (9 : ℝ) ^ (j + 1) * (3 : ℝ) ^ (n + p) :=
            Finset.sum_le_sum fun j _ => C_op_iterate_sup_le hα_half hα_lt1 hf_nn hf_le (j + 1) x
        _ ≤ ∑ _j ∈ Finset.range n, (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by positivity)
        _ = (n : ℝ) * (9 : ℝ) ^ n * (3 : ℝ) ^ (n + p) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hn_le_3p : (n : ℝ) ≤ (3 : ℝ) ^ p := by
      have hnat : n ≤ 3 ^ p := by
        have h1 : n ≤ 2 ^ p := by
          have : 101 * h ^ 2 ≤ 2 ^ (101 * h) := by
            have h2h : h ^ 2 ≤ 2 ^ (2 * h) := by
              have hle : h ≤ 2 ^ h := Nat.lt_two_pow_self.le
              calc h ^ 2 = h * h := sq h
                _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul hle hle
                _ = 2 ^ (2 * h) := by rw [← pow_add]; ring_nf
            have h101 : 101 ≤ 2 ^ 7 := by decide
            calc 101 * h ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * h) := Nat.mul_le_mul h101 h2h
              _ = 2 ^ (7 + 2 * h) := (pow_add 2 7 (2 * h)).symm
              _ ≤ 2 ^ (101 * h) := Nat.pow_le_pow_right (by decide) (by omega)
          exact this
        exact h1.trans (Nat.pow_le_pow_left (by decide) p)
      exact_mod_cast hnat
    have h9n : (9 : ℝ) ^ n = (3 : ℝ) ^ (2 * n) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
    calc Q_z x ≤ (3 : ℝ) ^ p * (3 : ℝ) ^ (2 * n) * (3 : ℝ) ^ (n + p) := by
          rw [← h9n]
          exact hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_3p (by positivity)) (by positivity))
      _ = (3 : ℝ) ^ (3 * n + 2 * p) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (3 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by dsimp only [k]; omega)
  let Q : ℕ → ℝ := fun a => Q_z (a : ZMod (3 ^ k))
  let R : ZMod (3 ^ k) → ℝ := fun x => ((3 : ℝ) / 2) ^ α * M_lin k (fun z => (C_op k α)^[n] f z - f z) x
  have hR_eq : ∀ a ∈ nonMult3Set k, transferOp k α Q a - Q a = R (a : ZMod (3 ^ k)) := by
    intro a ha
    have ha_lt : a < 3 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hdual := dualMReal_eq_M_lin hk2 hQz_zero hQz_per ha_lt
    have h2a_cast : (((2 * a) % 3 ^ k : ℕ) : ZMod (3 ^ k)) = 2 * (a : ZMod (3 ^ k)) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    unfold transferOp; dsimp only [Q]
    rw [hdual, h2a_cast]
    set x : ZMod (3 ^ k) := (a : ZMod (3 ^ k))
    have hM_sum : M_lin k Q_z x = ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j + 1] f) x := by
      unfold M_lin; dsimp only [Q_z]; split_ifs <;> simp
    have hsub_sum : Q_z x - (2 : ℝ) ^ (-α) * U_op k Q_z x =
        ((3 : ℝ) / 2) ^ α * ∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j] f) x := by
      have hU_sum : U_op k Q_z x = ∑ j ∈ Finset.range n, U_op k ((C_op k α)^[j + 1] f) x := rfl
      rw [hU_sum, Finset.mul_sum, Finset.mul_sum]
      dsimp only [Q_z]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Function.iterate_succ_apply']; exact C_op_shift_identity hα_pos _ x
    have htele : (∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j + 1] f) x) -
        (∑ j ∈ Finset.range n, M_lin k ((C_op k α)^[j] f) x) =
        M_lin k ((C_op k α)^[n] f) x - M_lin k f x := by
      have h1 := Finset.sum_range_sub (fun j => M_lin k ((C_op k α)^[j] f) x) n
      rw [Finset.sum_sub_distrib] at h1
      simpa only [Function.iterate_zero_apply] using h1
    have hM_sub : M_lin k ((C_op k α)^[n] f) x - M_lin k f x =
        M_lin k (fun z => (C_op k α)^[n] f z - f z) x := by unfold M_lin; split_ifs <;> ring
    dsimp only [R, U_op] at hsub_sum ⊢
    rw [hM_sum, ← hM_sub, ← htele]; linarith
  have hR_nn : ∀ x : ZMod (3 ^ k), 0 ≤ R x := by
    intro x; dsimp only [R]; unfold M_lin
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · have hge := hCn_ge ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      have hfx_nn := hf_nn ((((2 * x).val - 1) / 3 : ℕ) : ZMod (3 ^ k))
      have hamp1 : 1 ≤ (2 : ℝ) ^ (δ * (n : ℝ) / 5) * (1 - C_m / (n : ℝ) ^ A) := by
        have : 0 ≤ (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) := by positivity
        linarith
      nlinarith
    · exact le_rfl
  -- Pick `y₀ : ZMod (3^p)` with `f_p y₀ ≥ 1 / 2` (from `haarMean p f_p ≥ 1 - C_m / n^A ≥ 1 / 2`).
  have hex_y0 : ∃ y₀ : ZMod (3 ^ p), (1 / 2 : ℝ) ≤ f_p y₀ := by
    by_contra hall; push Not at hall
    have hlt : haarMean p f_p < 1 / 2 := by
      have : NeZero (3 ^ p) := ⟨by positivity⟩
      unfold haarMean
      have hsum : ∑ y : ZMod (3 ^ p), f_p y < ∑ _y : ZMod (3 ^ p), (1 / 2 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hall y)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
      have h3p_pos : (0 : ℝ) < (3 : ℝ) ^ (-(p : ℤ)) := by positivity
      have hmul := mul_lt_mul_of_pos_left hsum h3p_pos
      refine hmul.trans_eq ?_
      rw [zpow_neg, zpow_natCast, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
        inv_mul_cancel₀ (by positivity), one_mul]
    linarith
  rcases hex_y0 with ⟨y₀, hy₀_ge⟩
  have hy₀_ndvd : ¬ (3 ∣ y₀.val) := fun h3 => by linarith [hfp_zero y₀ h3]
  set a_p : ℕ := (inv2Step (p + 1) * (3 * y₀.val + 1)) % 3 ^ (p + 1)
  have h2ap : (2 * a_p) % 3 ^ (p + 1) = 3 * y₀.val + 1 := by
    have hlt : 3 * y₀.val + 1 < 3 ^ (p + 1) := by
      have := y₀.val_lt; rw [pow_succ']; omega
    rw [two_mul_inv2Step_mod_w280, Nat.mod_eq_of_lt hlt]
  have hap_ndvd : ¬ (3 ∣ a_p) := by
    intro h3
    have h3dvd : 3 ∣ 3 ^ (p + 1) := dvd_pow_self 3 (by omega)
    have hmod : ((2 * a_p) % 3 ^ (p + 1)) % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3, mul_zero, Nat.zero_mod]
    rw [h2ap] at hmod; omega
  -- Primitive root mod `3^(p+1)` gives `m₀ = 2^j ≤ 2^(2 * 3^p)` with `2^j ≡ a_p [MOD 3^(p+1)]`!
  rcases two_pow_surj_mod_pow isPrimRoot2Prime_three (p + 1) (by omega) a_p hap_ndvd with ⟨j, hj_lt, hj_mod⟩
  set m₀ : ℕ := 2 ^ j
  have hm₀_pos : 1 ≤ m₀ := Nat.one_le_pow j 2 (by decide)
  have hm₀_le : m₀ ≤ 2 ^ (2 * 3 ^ p) := Nat.pow_le_pow_right (by decide) (by simpa using hj_lt.le)
  have hm₀_reach : ∃ t, Collatz.iter t m₀ = 1 := ⟨j, collatz_iter_two_pow j⟩
  have ha₀_mem : m₀ % 3 ^ k ∈ nonMult3Set k := by
    simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    intro h0
    have hcop : Nat.Coprime (2 ^ j) 3 := (by decide : Nat.Coprime 2 3).pow_left j
    have hdvd : 3 ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h0
    have : 3 ∣ Nat.gcd (2 ^ j) 3 := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop.gcd_eq_one] at this; omega
  refine ⟨Q, m₀, fun a _ => hQz_nn _, fun a _ => hQz_le _, fun a ha => by rw [hR_eq a ha]; exact hR_nn _,
    hm₀_pos, hm₀_le, hm₀_reach, ha₀_mem, ?_⟩
  rw [hR_eq _ ha₀_mem]
  -- Evaluate `R (m₀ % 3^k)`: `(2 * m₀) % 3^(p+1) = 3 * y₀.val + 1`, so `r ≡ y₀.val [MOD 3^p]`!
  have hp1_le_k : p + 1 ≤ k := by dsimp only [k, n, p]; nlinarith
  have hdvd_p1 : 3 ^ (p + 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 hp1_le_k
  have h2m0_modp1 : ((2 * (m₀ % 3 ^ k)) % 3 ^ k) % 3 ^ (p + 1) = 3 * y₀.val + 1 := by
    rw [Nat.mod_mod_of_dvd _ hdvd_p1, Nat.mul_mod, Nat.mod_mod_of_dvd _ hdvd_p1, ← Nat.mul_mod]
    have h1 : (2 * m₀) % 3 ^ (p + 1) = (2 * a_p) % 3 ^ (p + 1) := by
      rw [Nat.mul_mod, hj_mod, ← Nat.mul_mod]
    rw [h1, h2ap]
  have h2val : (2 * ((m₀ % 3 ^ k : ℕ) : ZMod (3 ^ k))).val = (2 * (m₀ % 3 ^ k)) % 3 ^ k := by
    rw [show (2 : ZMod (3 ^ k)) * ((m₀ % 3 ^ k : ℕ) : ZMod (3 ^ k)) =
      (((2 * (m₀ % 3 ^ k)) : ℕ) : ZMod (3 ^ k)) by push_cast; rfl, ZMod.val_natCast]
  set u := (2 * (m₀ % 3 ^ k)) % 3 ^ k
  have hu_mod3 : u % 3 = 1 := by
    have h3dvd : 3 ∣ 3 ^ (p + 1) := dvd_pow_self 3 (by omega)
    rw [← Nat.mod_mod_of_dvd u h3dvd, h2m0_modp1]; omega
  set r := (u - 1) / 3
  have hr_modp : r % 3 ^ p = y₀.val := by
    have hpowp : 3 ^ (p + 1) = 3 * 3 ^ p := by rw [pow_succ']
    have hu_eq : u = 3 * r + 1 := by omega
    have h1 : (3 * r + 1) % (3 * 3 ^ p) = 3 * y₀.val + 1 := by rw [← hu_eq, ← hpowp]; exact h2m0_modp1
    have hlt_y : 3 * y₀.val + 1 < 3 * 3 ^ p := by have := y₀.val_lt; omega
    have hlt_r : 3 * (r % 3 ^ p) + 1 < 3 * 3 ^ p := by
      have := Nat.mod_lt r (show 0 < 3 ^ p by positivity); omega
    have h2 : (3 * r + 1) % (3 * 3 ^ p) = 3 * (r % 3 ^ p) + 1 := by
      have hdiv : r = 3 ^ p * (r / 3 ^ p) + r % 3 ^ p := (Nat.div_add_mod r (3 ^ p)).symm
      calc (3 * r + 1) % (3 * 3 ^ p)
          = (3 * 3 ^ p * (r / 3 ^ p) + (3 * (r % 3 ^ p) + 1)) % (3 * 3 ^ p) := by
              congr 1; linarith
        _ = (3 * (r % 3 ^ p) + 1) % (3 * 3 ^ p) := Nat.mul_add_mod _ _ _
        _ = 3 * (r % 3 ^ p) + 1 := Nat.mod_eq_of_lt hlt_r
    rw [h2] at h1; omega
  have hfr : f (r : ZMod (3 ^ k)) = f_p y₀ := by
    dsimp only [f]
    have hproj : coarseProjLe (by omega : p ≤ k) (r : ZMod (3 ^ k)) = y₀ := by
      rw [map_natCast, ← ZMod.natCast_mod, hr_modp, ZMod.natCast_zmod_val]
    rw [hproj]
  dsimp only [R]; unfold M_lin
  rw [h2val]
  simp only [hu_mod3, ↓reduceIte]
  change C_m / (40 * (n : ℝ) ^ A) ≤ ((3 : ℝ) / 2) ^ α * ((C_op k α)^[n] f (r : ZMod (3 ^ k)) - f (r : ZMod (3 ^ k)))
  have h32_ge1 : (1 : ℝ) ≤ ((3 : ℝ) / 2) ^ α := Real.one_le_rpow (by norm_num) hα_pos.le
  have hdiff_ge : (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) * (1 / 2 : ℝ) ≤
      (C_op k α)^[n] f (r : ZMod (3 ^ k)) - f (r : ZMod (3 ^ k)) := by
    have hge := hCn_ge (r : ZMod (3 ^ k))
    rw [hfr] at hge ⊢
    have h1 : (1 + (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A)) * f_p y₀ ≤ (C_op k α)^[n] f (r : ZMod (3 ^ k)) :=
      (mul_le_mul_of_nonneg_right hamp_ge (hfp_nn y₀)).trans hge
    have hc_nn : 0 ≤ (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) := by positivity
    nlinarith
  have hgoal1 : C_m / (40 * (n : ℝ) ^ A) = (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) * (1 / 2 : ℝ) := by ring
  rw [hgoal1]
  have hnn : 0 ≤ (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) * (1 / 2 : ℝ) := by positivity
  calc (1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) * (1 / 2 : ℝ)
      = 1 * ((1 / 20 : ℝ) * (C_m / (n : ℝ) ^ A) * (1 / 2 : ℝ)) := (one_mul _).symm
    _ ≤ ((3 : ℝ) / 2) ^ α * ((C_op k α)^[n] f (r : ZMod (3 ^ k)) - f (r : ZMod (3 ^ k))) :=
        mul_le_mul h32_ge1 hdiff_ge hnn (by positivity)

/-- **Pillar 1, Theorem 2 (`theorem_unconditional_super_power_law_basin_one_on_frozen_iter`).**
All-time unconditional world-record lower bound on the Collatz basin of `1` directly on frozen
`Collatz.iter`: for EVERY real `B > 0`, there exist `C_B > 0` and `X₀ ≥ 16` such that for all
`X ≥ X₀`, `X^(1 - C_B / (log (log X))^B) ≤ #{1 ≤ n ≤ X | ∃ t, Collatz.iter t n = 1}`. -/
theorem theorem_unconditional_super_power_law_basin_one_on_frozen_iter
    (B : ℝ) (hB : 0 < B) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        (X : ℝ) ^ (1 - C_B / (Real.log (Real.log (X : ℝ))) ^ B) ≤
          (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ) := by
  set A : ℕ := Nat.ceil B + 1
  have hA1 : 1 ≤ A := by omega
  have hB_le_2A : B ≤ (2 * A + 2 : ℕ) := by
    have h1 := Nat.le_ceil B
    dsimp only [A]; push_cast; linarith
  obtain ⟨C_m, h₁, hCm_pos, hh₁12, hsub⟩ := unstrictified_krasikov_witness_subseq A hA1
  -- Set explicit scaling constants.
  set κ : ℝ := 202 * Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ_pos : 0 < κ := by positivity
  set C₁ : ℝ := 21 * C_m * (2 * κ) ^ (2 * A + 2)
  set C_B : ℝ := C₁ + 1
  have hCB_pos : 0 < C_B := by positivity
  -- Use `t^p / exp(t) → 0` for `t = Real.log (Real.log X)` to obtain a single clean threshold `T₀`!
  have hlim_half : Filter.Tendsto (fun t : ℝ => t ^ (B + 2) * Real.exp (-t / 2)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B + 2) (1 / 2 : ℝ) (by norm_num)
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ => by rw [show -(1 / 2 : ℝ) * t = -t / 2 by ring]⟩)
  have hlim_full : Filter.Tendsto (fun t : ℝ => t ^ (B + 2) * Real.exp (-t)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B + 2) (1 : ℝ) (by norm_num)
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ => by rw [show -(1 : ℝ) * t = -t by ring]⟩)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_half) (1 / (4 * Real.log 2 + 4)) (by positivity)
  set C_pen : ℝ := |Real.log (40 / C_m)| + (A : ℝ) * Real.log 101 + 2 * (A : ℝ) + 609 * Real.log 3 + 10
  have hCpen_pos : 0 < C_pen := by dsimp only [C_pen]; positivity
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hlim_full) (1 / (2 * C_pen)) (by positivity)
  set T₀ : ℝ := max (max (max T₁ T₂) (2 * κ * (h₁ : ℝ) + 2 * κ)) 10
  set X₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp T₀)) + 1)
  refine ⟨C_B, hCB_pos, X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge_ee : Real.exp (Real.exp T₀) < (X : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp T₀)) + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : (Nat.ceil (Real.exp (Real.exp T₀)) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (Real.exp (Real.exp T₀))]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  set Lx : ℝ := Real.log (X : ℝ)
  set t : ℝ := Real.log Lx
  have hLx_gt : Real.exp T₀ < Lx := by
    dsimp only [Lx]
    rw [← Real.log_exp (Real.exp T₀)]
    exact Real.log_lt_log (Real.exp_pos _) hX_ge_ee
  have hLx_pos : 0 < Lx := lt_trans (Real.exp_pos _) hLx_gt
  have ht_gt : T₀ < t := by
    dsimp only [t]
    rw [← Real.log_exp T₀]
    exact Real.log_lt_log (Real.exp_pos _) hLx_gt
  have ht10 : (10 : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
  have ht_ge1 : (1 : ℝ) ≤ t := by linarith
  have ht_T₁ : T₁ ≤ t := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) ht_gt.le
  have ht_T₂ : T₂ ≤ t := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) ht_gt.le
  have ht_h₁ : 2 * κ * (h₁ : ℝ) + 2 * κ ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_gt.le
  -- Choose `h = ⌊ t / (202 * log 3) ⌋` so `3^p ≤ √(log X)`!
  set h : ℕ := Nat.floor (t / κ)
  have hh_ge : h₁ ≤ h := by
    have hdiv : (h₁ : ℝ) ≤ t / κ := by rw [le_div_iff₀ hκ_pos]; nlinarith
    exact Nat.le_floor hdiv
  have hh_lb : t / (2 * κ) ≤ (h : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (t / κ)
    have h2 : 1 ≤ t / (2 * κ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : t / κ - 1 ≥ t / (2 * κ) := by
      have : t / κ - t / (2 * κ) = t / (2 * κ) := by ring
      linarith
    exact h3.trans hfl.le
  have hh_ub : (h : ℝ) ≤ t / κ := Nat.floor_le (by positivity)
  have hh12 : 12 ≤ h := le_trans hh₁12 hh_ge
  set p := 101 * h
  set n := 101 * h ^ 2
  set k := n + p + 1
  set δ : ℝ := 21 * C_m / (n : ℝ) ^ (A + 1)
  set α : ℝ := 1 - δ
  rcases hsub h hh_ge with ⟨hα_half, hα_lt1, Q, m₀, hQ_nn, hQ_le, hR_nn, hm₀_pos, hm₀_le, hm₀_reach, ha₀_mem, hR_lb⟩
  -- Bound `3^p ≤ √Lx`!
  have h3p_le : ((3 ^ p : ℕ) : ℝ) ≤ Real.sqrt Lx := by
    have hp_log : (p : ℝ) * Real.log 3 ≤ t / 2 := by
      have hp_eq : (p : ℝ) = 101 * (h : ℝ) := by dsimp only [p]; push_cast; rfl
      rw [hp_eq]
      have h1 : (h : ℝ) * κ ≤ t := (le_div_iff₀ hκ_pos).mp hh_ub
      dsimp only [κ] at h1; linarith
    have hexp := Real.exp_le_exp.mpr hp_log
    have hlhs : Real.exp ((p : ℝ) * Real.log 3) = ((3 ^ p : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; rfl
    have hrhs : Real.exp (t / 2) = Real.sqrt Lx := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hLx_pos]
      dsimp only [t]; congr 1; ring
    rwa [hlhs, hrhs] at hexp
  -- Show `2 * log 2 * 3^p ≤ Lx / (2 * t^B)` and `2 * m₀ ≤ X`!
  have hhalf_small : t ^ (B + 2) * Real.exp (-t / 2) < 1 / (4 * Real.log 2 + 4) := by
    have h1 := hT₁ t ht_T₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hsqrt_div : Real.sqrt Lx / Lx = Real.exp (-t / 2) := by
    have hLx_eq : Lx = Real.exp t := (Real.exp_log hLx_pos).symm
    have hsq_eq : Real.sqrt Lx = Real.exp (t / 2) := by
      rw [hLx_eq, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hsq_eq, hLx_eq, ← Real.exp_sub]; congr 1; ring
  have h2m0_log : (2 * Real.log 2 + 1) * ((3 ^ p : ℕ) : ℝ) ≤ Lx / (2 * t ^ B) := by
    have ht2_ge1 : (1 : ℝ) ≤ t ^ (2 : ℝ) := Real.one_le_rpow ht_ge1 (by norm_num)
    have htB_le : t ^ B ≤ t ^ (B + 2) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    have h1 : (2 * Real.log 2 + 1) * Real.exp (-t / 2) ≤ 1 / (2 * t ^ B) := by
      have h2 : t ^ B * Real.exp (-t / 2) ≤ 1 / (4 * Real.log 2 + 4) :=
        (mul_le_mul_of_nonneg_right htB_le (Real.exp_pos _).le).trans hhalf_small.le
      rw [le_div_iff₀ (by positivity)]
      have h2' : 2 * t ^ B * Real.exp (-t / 2) ≤ 2 / (4 * Real.log 2 + 4) := by
        calc 2 * t ^ B * Real.exp (-t / 2) = 2 * (t ^ B * Real.exp (-t / 2)) := by ring
          _ ≤ 2 * (1 / (4 * Real.log 2 + 4)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 2 / (4 * Real.log 2 + 4) := by ring
      have h3 : (2 * Real.log 2 + 1) * (2 * t ^ B * Real.exp (-t / 2)) ≤
          (2 * Real.log 2 + 1) * (2 / (4 * Real.log 2 + 4)) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      have h4 : (2 * Real.log 2 + 1) * (2 / (4 * Real.log 2 + 4)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]; linarith
      linarith
    have h2 : (2 * Real.log 2 + 1) * Real.sqrt Lx ≤ 1 / (2 * t ^ B) * Lx := by
      have hmul := mul_le_mul_of_nonneg_right h1 hLx_pos.le
      rw [← hsqrt_div] at hmul
      rwa [mul_assoc, div_mul_cancel₀ _ hLx_pos.ne'] at hmul
    have h3 : (2 * Real.log 2 + 1) * ((3 ^ p : ℕ) : ℝ) ≤ (2 * Real.log 2 + 1) * Real.sqrt Lx :=
      mul_le_mul_of_nonneg_left h3p_le (by positivity)
    calc (2 * Real.log 2 + 1) * ((3 ^ p : ℕ) : ℝ)
        ≤ (2 * Real.log 2 + 1) * Real.sqrt Lx := h3
      _ ≤ 1 / (2 * t ^ B) * Lx := h2
      _ = Lx / (2 * t ^ B) := by ring
  have h2m0_le_X : 2 * m₀ ≤ X := by
    have hreal : ((2 * m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      have h1 : ((2 * m₀ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * 3 ^ p) := by exact_mod_cast Nat.mul_le_mul_left 2 hm₀_le
      have hlog_le : Real.log (2 * (2 : ℝ) ^ (2 * 3 ^ p)) ≤ Lx := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h3p1 : (1 : ℝ) ≤ ((3 ^ p : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow p 3 (by decide)
        have htB1 : (1 : ℝ) ≤ t ^ B := Real.one_le_rpow ht_ge1 hB.le
        have h2 : Lx / (2 * t ^ B) ≤ Lx := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        push_cast at *
        linarith [Real.log_two_lt_d9]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), Real.exp_log hX_pos] at hexp
      exact h1.trans hexp
    exact_mod_cast hreal
  -- Apply Theorem 1 (`theorem_zero_loss_nonuniform_krasikov_integral_soundness`)!
  have hpi_ge := theorem_zero_loss_nonuniform_krasikov_integral_soundness
    (by dsimp only [k, n, p]; nlinarith : 2 ≤ k) (by linarith) hα_lt1
    hQ_nn (by positivity : (0 : ℝ) < (3 : ℝ) ^ (3 * k)) hQ_le hR_nn
    hm₀_pos hm₀_reach ha₀_mem X h2m0_le_X
  set πX : ℝ := (((Finset.Icc 1 X).filter (fun n => ∃ t, Collatz.iter t n = 1)).card : ℝ)
  have hpi_lb : (C_m / (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k))) * ((X : ℝ) / ((2 : ℝ) ^ (2 * 3 ^ p))) ^ α ≤ πX := by
    have hR_div : C_m / (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k)) ≤
        (transferOp k α Q (m₀ % 3 ^ k) - Q (m₀ % 3 ^ k)) / (3 : ℝ) ^ (3 * k) := by
      have h1 := div_le_div_of_nonneg_right hR_lb (show (0 : ℝ) ≤ (3 : ℝ) ^ (3 * k) by positivity)
      rwa [div_div] at h1
    have hXm_le : ((X : ℝ) / ((2 : ℝ) ^ (2 * 3 ^ p))) ^ α ≤ ((X : ℝ) / (m₀ : ℝ)) ^ α := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      refine div_le_div_of_nonneg_left hX_pos.le (by exact_mod_cast hm₀_pos) ?_
      exact_mod_cast hm₀_le
    exact (mul_le_mul hR_div hXm_le (by positivity) (div_nonneg (hR_nn _ ha₀_mem) (by positivity))).trans hpi_ge
  -- Bound `δ ≤ C₁ / t^B` and the penalty `log(...) ≤ Lx / (2 * t^B)`!
  have hδ_le : δ ≤ C₁ / t ^ B := by
    have ht_pos : 0 < t := by linarith
    have ht2κ_pos : 0 < t / (2 * κ) := div_pos ht_pos (by positivity)
    have hn_lb : (t / (2 * κ)) ^ 2 ≤ (n : ℝ) := by
      have h1 : (h : ℝ) ^ 2 ≤ (n : ℝ) := by
        dsimp only [n]; push_cast; nlinarith [sq_nonneg (h : ℝ)]
      exact (pow_le_pow_left₀ ht2κ_pos.le hh_lb 2).trans h1
    have hn_pow : (t / (2 * κ)) ^ (2 * A + 2) ≤ (n : ℝ) ^ (A + 1) := by
      have h2A : 2 * (A + 1) = 2 * A + 2 := by ring
      calc (t / (2 * κ)) ^ (2 * A + 2) = ((t / (2 * κ)) ^ 2) ^ (A + 1) := by rw [← pow_mul, h2A]
        _ ≤ (n : ℝ) ^ (A + 1) := pow_le_pow_left₀ (pow_nonneg ht2κ_pos.le 2) hn_lb (A + 1)
    have ht_pow : t ^ B ≤ t ^ (2 * A + 2) := by
      rw [← Real.rpow_natCast t (2 * A + 2)]
      exact Real.rpow_le_rpow_of_exponent_le ht_ge1 hB_le_2A
    have h1 : δ ≤ 21 * C_m / (t / (2 * κ)) ^ (2 * A + 2) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos ht2κ_pos _) hn_pow
    have h2 : 21 * C_m / (t / (2 * κ)) ^ (2 * A + 2) = C₁ / t ^ (2 * A + 2) := by
      dsimp only [C₁]; rw [div_pow]; field_simp [ht_pos.ne']
    have h3 : C₁ / t ^ (2 * A + 2) ≤ C₁ / t ^ B :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ht_pos B) ht_pow
    exact h1.trans (h2 ▸ h3)
  have hfull_small : t ^ (B + 2) * Real.exp (-t) < 1 / (2 * C_pen) := by
    have h1 := hT₂ t ht_T₂
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hpen_le : Real.log (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k) / C_m) ≤ Lx / (2 * t ^ B) := by
    have hlog_eq : Real.log (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k) / C_m) =
        Real.log (40 / C_m) + (A : ℝ) * Real.log (n : ℝ) + (3 * k : ℕ) * Real.log 3 := by
      have hrew : 40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k) / C_m = (40 / C_m) * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k) := by ring
      rw [hrew, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
    rw [hlog_eq]
    have hlogn : Real.log (n : ℝ) ≤ Real.log 101 + 2 * (h : ℝ) := by
      have hn_eq : (n : ℝ) = 101 * (h : ℝ) ^ 2 := by dsimp only [n]; push_cast; rfl
      rw [hn_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlogh : Real.log (h : ℝ) ≤ (h : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      push_cast; linarith
    have hh_le_t : (h : ℝ) ≤ t := by
      have hκ1 : (1 : ℝ) ≤ κ := by
        dsimp only [κ]
        have : (1 : ℝ) < Real.log 3 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          exact Real.exp_one_lt_d9.trans (by norm_num)
        linarith
      exact hh_ub.trans (div_le_self (by linarith) hκ1)
    have h3k_le : ((3 * k : ℕ) : ℝ) ≤ 609 * t ^ 2 := by
      have hnat : 3 * k ≤ 609 * h ^ 2 := by dsimp only [k, n, p]; nlinarith
      have hreal : ((3 * k : ℕ) : ℝ) ≤ 609 * (h : ℝ) ^ 2 := by exact_mod_cast hnat
      exact hreal.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg h) hh_le_t 2) (by norm_num))
    have htot_le : Real.log (40 / C_m) + (A : ℝ) * Real.log (n : ℝ) + ((3 * k : ℕ) : ℝ) * Real.log 3 ≤ C_pen * t ^ 2 := by
      have ht2_ge1 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
      have ht_le_t2 : t ≤ t ^ 2 := by nlinarith
      have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
      have h101_nn : (0 : ℝ) ≤ Real.log 101 := Real.log_nonneg (by norm_num)
      have hterm1 : Real.log (40 / C_m) ≤ |Real.log (40 / C_m)| * t ^ 2 :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht2_ge1)
      have hterm2 : (A : ℝ) * Real.log (n : ℝ) ≤ ((A : ℝ) * Real.log 101 + 2 * (A : ℝ)) * t ^ 2 := by
        have hstep1 : Real.log (n : ℝ) ≤ Real.log 101 * t ^ 2 + 2 * t ^ 2 := by
          have h101_t2 : Real.log 101 ≤ Real.log 101 * t ^ 2 := le_mul_of_one_le_right h101_nn ht2_ge1
          linarith
        calc (A : ℝ) * Real.log (n : ℝ) ≤ (A : ℝ) * (Real.log 101 * t ^ 2 + 2 * t ^ 2) :=
              mul_le_mul_of_nonneg_left hstep1 hA_nn
          _ = ((A : ℝ) * Real.log 101 + 2 * (A : ℝ)) * t ^ 2 := by ring
      have hterm3 : ((3 * k : ℕ) : ℝ) * Real.log 3 ≤ (609 * Real.log 3) * t ^ 2 := by
        have := mul_le_mul_of_nonneg_right h3k_le hlog3_pos.le; linarith
      have h10 : (0 : ℝ) ≤ 10 * t ^ 2 := by positivity
      dsimp only [C_pen]; linarith
    have hCpen_t2 : C_pen * t ^ 2 ≤ Lx / (2 * t ^ B) := by
      have ht_pos : 0 < t := by linarith
      have hLx_eq : Lx = Real.exp t := (Real.exp_log hLx_pos).symm
      rw [le_div_iff₀ (by positivity), hLx_eq]
      have hpow_add : t ^ 2 * t ^ B = t ^ (B + 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; congr 1; ring
      have hmul : t ^ (B + 2) ≤ (1 / (2 * C_pen)) * Real.exp t := by
        have h := mul_le_mul_of_nonneg_right hfull_small.le (Real.exp_pos t).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
        exact h
      have h2 : 2 * C_pen * t ^ (B + 2) ≤ Real.exp t := by
        have h := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * C_pen by positivity)
        have hne : (2 * C_pen : ℝ) ≠ 0 := by positivity
        rwa [← mul_assoc, mul_one_div_cancel hne, one_mul] at h
      calc C_pen * t ^ 2 * (2 * t ^ B) = 2 * C_pen * (t ^ 2 * t ^ B) := by ring
        _ = 2 * C_pen * t ^ (B + 2) := by rw [hpow_add]
        _ ≤ Real.exp t := h2
    exact htot_le.trans hCpen_t2
  -- Combine `hpi_lb` via `Real.log`!
  have hlhs_pos : 0 < (C_m / (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k))) * ((X : ℝ) / ((2 : ℝ) ^ (2 * 3 ^ p))) ^ α := by
    positivity
  have hpi_pos : 0 < πX := lt_of_lt_of_le hlhs_pos hpi_lb
  have hlog_pi : (1 - C_B / t ^ B) * Lx ≤ Real.log πX := by
    have h1 := Real.log_le_log hlhs_pos hpi_lb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_div hX_pos.ne' (by positivity), Real.log_pow] at h1
    have hlog_inv : Real.log (C_m / (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k))) =
        -Real.log (40 * (n : ℝ) ^ A * (3 : ℝ) ^ (3 * k) / C_m) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at h1
    have hm0_term : α * ((2 * 3 ^ p : ℕ) : ℝ) * Real.log 2 ≤ Lx / (2 * t ^ B) := by
      have hα_le1 : α ≤ 1 := hα_lt1.le
      have h23p : ((2 * 3 ^ p : ℕ) : ℝ) * Real.log 2 ≤ (2 * Real.log 2 + 1) * ((3 ^ p : ℕ) : ℝ) := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ p by positivity]
      calc α * ((2 * 3 ^ p : ℕ) : ℝ) * Real.log 2
          ≤ 1 * (((2 * 3 ^ p : ℕ) : ℝ) * Real.log 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hα_le1 (by positivity)
        _ ≤ (2 * Real.log 2 + 1) * ((3 ^ p : ℕ) : ℝ) := by rw [one_mul]; exact h23p
        _ ≤ Lx / (2 * t ^ B) := h2m0_log
    have hδLx : δ * Lx ≤ C₁ / t ^ B * Lx := mul_le_mul_of_nonneg_right hδ_le hLx_pos.le
    have hrew : (1 - C_B / t ^ B) * Lx = (1 - C₁ / t ^ B) * Lx - Lx / (2 * t ^ B) - Lx / (2 * t ^ B) := by
      dsimp only [C_B]; ring
    dsimp only [α, Lx] at h1 hm0_term hδLx ⊢
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_pi
  rw [Real.exp_log hpi_pos] at hexp
  refine hexp.trans_eq' ?_
  rw [Real.rpow_def_of_pos hX_pos]; dsimp only [Lx, t]; congr 1; ring

/-- Krasikov–Lagarias uniform-margin defect function `χ(α) = (1/3)(3/2)^α + 2^(-α) - 1`. -/
noncomputable def chiKL (α : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((3 : ℝ) / 2) ^ α + (2 : ℝ) ^ (-α) - 1

/-- **Pillar 1, Theorem 3 (`theorem_uniform_krasikov_o_X_over_log_X_ceiling`).**
Exact information-theoretic ceiling on EVERY uniform-margin Krasikov–Lagarias dual certificate:
for all `k ≥ 2`, `α ∈ (0, 1)`, nonnegative `Q ≤ Qmax` (`Qmax > 0`) on `nonMult3Set k` with uniform
margin `η ≤ transferOp k α Q a - Q a`, we have:
1. `η / Qmax ≤ chiKL α ≤ (1 - α) / 3`, and
2. for every `X ≥ 2`, `(η / Qmax) * X^α ≤ (1 / (3 * exp 1)) * (X / log X)` — proving uniform-margin
   Krasikov–Lagarias is unconditionally capped at `O(X / log X)` and can NEVER reach positive density! -/
theorem theorem_uniform_krasikov_o_X_over_log_X_ceiling
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Q : ℕ → ℝ} (_hQ_nn : ∀ a ∈ nonMult3Set k, 0 ≤ Q a)
    {Qmax η : ℝ} (hQmax_pos : 0 < Qmax) (hQ_le : ∀ a ∈ nonMult3Set k, Q a ≤ Qmax)
    (hmargin : ∀ a ∈ nonMult3Set k, η ≤ transferOp k α Q a - Q a) :
    η / Qmax ≤ chiKL α ∧
    chiKL α ≤ (1 - α) / 3 ∧
    ∀ X : ℕ, 2 ≤ X →
      (η / Qmax) * (X : ℝ) ^ α ≤ (1 / (3 * Real.exp 1)) * ((X : ℝ) / Real.log (X : ℝ)) := by
  -- Step 1: Sum `dualMReal k Q a` over `nonMult3Set k` and bound each triple-min by the triple-average!
  have hsum_M : ∑ a ∈ nonMult3Set k, dualMReal k Q a ≤ (1 / 3 : ℝ) * ∑ a ∈ nonMult3Set k, Q a := by
    have h1 := sum_nonMult3_dualMReal hk Q (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, sum_nonMult3_split_lifts hk Q, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hm0 : dualMinReal k Q r ≤ Q r := min_le_left _ _
    have hm1 : dualMinReal k Q r ≤ Q (r + 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm2 : dualMinReal k Q r ≤ Q (r + 2 * 3 ^ (k - 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hsum_2 : ∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k) = ∑ a ∈ nonMult3Set k, Q a :=
    sum_nonMult3_two_mul (by omega) Q
  have hcard_pos : (0 : ℝ) < ((nonMult3Set k).card : ℝ) := by
    have h1 : 1 ∈ nonMult3Set k := by
      simp only [nonMult3Set, Finset.mem_filter, Finset.mem_range]
      exact ⟨calc 1 < 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk, by decide⟩
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  -- Step 2: Sum `η ≤ transferOp k α Q a - Q a` over `nonMult3Set k`.
  have hsum_margin : η * ((nonMult3Set k).card : ℝ) ≤ chiKL α * ∑ a ∈ nonMult3Set k, Q a := by
    calc η * ((nonMult3Set k).card : ℝ)
        = ∑ _a ∈ nonMult3Set k, η := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ nonMult3Set k, (transferOp k α Q a - Q a) := Finset.sum_le_sum hmargin
      _ = ((3 : ℝ) / 2) ^ α * (∑ a ∈ nonMult3Set k, dualMReal k Q a) +
          (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult3Set k, Q ((2 * a) % 3 ^ k)) -
          (∑ a ∈ nonMult3Set k, Q a) := by
            unfold transferOp
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((3 : ℝ) / 2) ^ α * ((1 / 3 : ℝ) * ∑ a ∈ nonMult3Set k, Q a) +
          (2 : ℝ) ^ (-α) * (∑ a ∈ nonMult3Set k, Q a) - (∑ a ∈ nonMult3Set k, Q a) := by
            rw [hsum_2]
            linarith [mul_le_mul_of_nonneg_left hsum_M (show 0 ≤ ((3 : ℝ) / 2) ^ α by positivity)]
      _ = chiKL α * ∑ a ∈ nonMult3Set k, Q a := by unfold chiKL; ring
  -- Step 3: Convexity of `χ(α)` on `[0, 1]` gives `0 ≤ chiKL α ≤ (1 - α) / 3`!
  have hchi_le : chiKL α ≤ (1 - α) / 3 := by
    -- Each `c^α` (`c > 0`) is convex on `[0, 1]`, so `c^α ≤ (1 - α) * 1 + α * c`.
    have hconv : ∀ c : ℝ, 0 < c → c ^ α ≤ (1 - α) + α * c := by
      intro c hc
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log c))
        (show 0 ≤ 1 - α by linarith) hα0.le (by ring : (1 - α) + α = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log hc, mul_one] at h
      rwa [Real.rpow_def_of_pos hc, mul_comm]
    have h1 := hconv ((3 : ℝ) / 2) (by norm_num)
    have h2 := hconv ((1 : ℝ) / 2) (by norm_num)
    have h2eq : ((1 : ℝ) / 2) ^ α = (2 : ℝ) ^ (-α) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [h2eq] at h2
    unfold chiKL; linarith
  have hchi_nn : 0 ≤ chiKL α := by
    -- `chiKL α = (1/3)*exp(α*log(3/2)) + exp(-α*log 2) - 1 ≥ (1/3)*(3/2)*exp((α-1)*log(3/2)) + (1/2)*exp((1-α)*log 2) - 1`
    -- By `1 + x ≤ exp x`: `≥ (1/2)*(1 + (α-1)*log(3/2)) + (1/2)*(1 + (1-α)*log 2) - 1 = ((1-α)/2)*log(4/3) ≥ 0`!
    have h1 : (3 / 2 : ℝ) ^ α = (3 / 2 : ℝ) * Real.exp ((α - 1) * Real.log (3 / 2)) := by
      calc (3 / 2 : ℝ) ^ α = Real.exp (Real.log (3 / 2) * α) := Real.rpow_def_of_pos (by norm_num) α
        _ = Real.exp (Real.log (3 / 2) + (α - 1) * Real.log (3 / 2)) := by congr 1; ring
        _ = Real.exp (Real.log (3 / 2)) * Real.exp ((α - 1) * Real.log (3 / 2)) := Real.exp_add _ _
        _ = (3 / 2 : ℝ) * Real.exp ((α - 1) * Real.log (3 / 2)) := by rw [Real.exp_log (by norm_num)]
    have h2 : (2 : ℝ) ^ (-α) = (1 / 2 : ℝ) * Real.exp ((1 - α) * Real.log 2) := by
      calc (2 : ℝ) ^ (-α) = Real.exp (Real.log 2 * (-α)) := Real.rpow_def_of_pos (by norm_num) (-α)
        _ = Real.exp (-Real.log 2 + (1 - α) * Real.log 2) := by congr 1; ring
        _ = Real.exp (-Real.log 2) * Real.exp ((1 - α) * Real.log 2) := Real.exp_add _ _
        _ = (1 / 2 : ℝ) * Real.exp ((1 - α) * Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have he1 := Real.add_one_le_exp ((α - 1) * Real.log (3 / 2))
    have he2 := Real.add_one_le_exp ((1 - α) * Real.log 2)
    have hlog43 : 0 < Real.log 2 - Real.log (3 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      exact Real.log_pos (by norm_num)
    unfold chiKL; rw [h1, h2]
    nlinarith
  have hQsum_le : ∑ a ∈ nonMult3Set k, Q a ≤ Qmax * ((nonMult3Set k).card : ℝ) := by
    calc ∑ a ∈ nonMult3Set k, Q a ≤ ∑ _a ∈ nonMult3Set k, Qmax := Finset.sum_le_sum hQ_le
      _ = Qmax * ((nonMult3Set k).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hη_le : η / Qmax ≤ chiKL α := by
    rw [div_le_iff₀ hQmax_pos]
    have h1 : η * ((nonMult3Set k).card : ℝ) ≤ chiKL α * Qmax * ((nonMult3Set k).card : ℝ) :=
      hsum_margin.trans (by nlinarith [mul_le_mul_of_nonneg_left hQsum_le hchi_nn])
    nlinarith
  refine ⟨hη_le, hchi_le, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  -- Elementary bound: `δ * X^(1 - δ) ≤ (1 / e) * (X / log X)` for all `δ > 0`, `X > 1`!
  set δ : ℝ := 1 - α
  have hδ_pos : 0 < δ := by linarith
  have hu : δ * Real.log (X : ℝ) * Real.exp (-(δ * Real.log (X : ℝ))) ≤ 1 / Real.exp 1 := by
    have h1 : δ * Real.log (X : ℝ) ≤ Real.exp (δ * Real.log (X : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (δ * Real.log (X : ℝ) - 1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(δ * Real.log (X : ℝ)))).le
    calc δ * Real.log (X : ℝ) * Real.exp (-(δ * Real.log (X : ℝ)))
        ≤ Real.exp (δ * Real.log (X : ℝ) - 1) * Real.exp (-(δ * Real.log (X : ℝ))) := h2
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have hX_pow : (X : ℝ) ^ α = (X : ℝ) * Real.exp (-(δ * Real.log (X : ℝ))) := by
    calc (X : ℝ) ^ α = Real.exp (Real.log (X : ℝ) * α) := Real.rpow_def_of_pos hX_pos α
      _ = Real.exp (Real.log (X : ℝ) + -(δ * Real.log (X : ℝ))) := by congr 1; dsimp only [δ]; ring
      _ = Real.exp (Real.log (X : ℝ)) * Real.exp (-(δ * Real.log (X : ℝ))) := Real.exp_add _ _
      _ = (X : ℝ) * Real.exp (-(δ * Real.log (X : ℝ))) := by rw [Real.exp_log hX_pos]
  calc (η / Qmax) * (X : ℝ) ^ α
      ≤ ((1 - α) / 3) * (X : ℝ) ^ α := mul_le_mul_of_nonneg_right (hη_le.trans hchi_le) (by positivity)
    _ = (1 / 3 : ℝ) * (δ * Real.log (X : ℝ) * Real.exp (-(δ * Real.log (X : ℝ)))) * ((X : ℝ) / Real.log (X : ℝ)) := by
        rw [hX_pow]; dsimp only [δ]; field_simp [hlogX_pos.ne']
    _ ≤ (1 / 3 : ℝ) * (1 / Real.exp 1) * ((X : ℝ) / Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)
    _ = (1 / (3 * Real.exp 1)) * ((X : ℝ) / Real.log (X : ℝ)) := by ring

end Pillar1SuperPowerLawBasinOne

/-! ============================================================================================
## PILLAR 2 — UNCONDITIONAL 4/6 CLOSURE OF TRUE-`G_∞` `SOL`
============================================================================================ -/

section Pillar2TrueGInfSOL

/-- Standard additive character `e(t) = exp(2πi t)`. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private theorem ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

private theorem ePhase_add (a b : ℝ) : ePhase (a + b) = ePhase a * ePhase b := by
  unfold ePhase; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem ePhase_neg (a : ℝ) : ePhase (-a) = (ePhase a)⁻¹ := by
  unfold ePhase; rw [← Complex.exp_neg]; congr 1; push_cast; ring

private theorem ePhase_int (n : ℤ) : ePhase (n : ℝ) = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem ePhase_nat (n : ℕ) : ePhase (n : ℝ) = 1 := by
  simpa using ePhase_int (n : ℤ)

private theorem ePhase_nat_mul (n : ℕ) (t : ℝ) : ePhase ((n : ℝ) * t) = (ePhase t) ^ n := by
  unfold ePhase; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private theorem norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem star_ePhase (t : ℝ) : star (ePhase t) = ePhase (-t) := by
  unfold ePhase
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem ePhase_eq_one_iff_int (t : ℝ) : ePhase t = 1 ↔ ∃ n : ℤ, t = n := by
  unfold ePhase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ) = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      linear_combination hn
    have h2 : (t : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi h1
    exact_mod_cast h2
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

private theorem sum_ePhase_div (M : ℕ) (hM : 0 < M) (d : ℤ) :
    ∑ r ∈ Finset.range M, ePhase ((d : ℝ) * (r : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hpow : ∀ r : ℕ, ePhase ((d : ℝ) * (r : ℝ) / (M : ℝ)) = (ePhase ((d : ℝ) / (M : ℝ))) ^ r := fun r => by
    rw [show (d : ℝ) * (r : ℝ) / (M : ℝ) = (r : ℝ) * ((d : ℝ) / (M : ℝ)) by ring, ePhase_nat_mul]
  simp_rw [hpow]
  by_cases hdvd : (M : ℤ) ∣ d
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have h1 : ePhase (((M : ℝ) * (q : ℝ)) / (M : ℝ)) = 1 := by
      rw [mul_div_cancel_left₀ _ hM0, ePhase_int]
    have hrew : ∀ r : ℕ, ePhase ((((M : ℤ) * q : ℤ) : ℝ) / (M : ℝ)) ^ r = 1 := fun r => by
      push_cast; rw [h1, one_pow]
    simp_rw [hrew, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    set z : ℂ := ePhase ((d : ℝ) / (M : ℝ))
    have hz_ne1 : z ≠ 1 := by
      intro h1
      rcases (ePhase_eq_one_iff_int _).mp h1 with ⟨q, hq⟩
      have hmul : (d : ℝ) = (M : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hM0).mp hq; linarith
      have hint : d = (M : ℤ) * q := by exact_mod_cast hmul
      exact hdvd ⟨q, hint⟩
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [← ePhase_nat_mul, mul_div_cancel₀ _ hM0, ePhase_int]
    have hgeom := geom_sum_mul z M
    rw [hzM, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hz_ne1)

/-- Exact `2`-adic / `3`-adic subset frequency `N(J) = ∑_{j ∈ J} 3^{|J ∩ [0, j)|} 2^{k - 1 - j}`. -/
def subsetWordNum (k : ℕ) (J : Finset ℕ) : ℕ :=
  ∑ j ∈ J, 3 ^ ((J.filter (· < j)).card) * 2 ^ (k - 1 - j)

/-- **5-Line `2`-Adic Valuation Injectivity (`Wave 276D Lemma 1.1(2)`):**
for distinct `s`-element subsets `J, J' ⊆ {0, ..., k - 1}`, `2^k ∤ (N(J) - N(J'))`! -/
private theorem subsetWordNum_injOn_mod_two_pow {k s : ℕ} {J J' : Finset ℕ}
    (hJ : J ∈ (Finset.range k).powersetCard s) (hJ' : J' ∈ (Finset.range k).powersetCard s)
    (hdvd : ((2 ^ k : ℕ) : ℤ) ∣ ((subsetWordNum k J : ℤ) - (subsetWordNum k J' : ℤ))) :
    J = J' := by
  rcases Finset.mem_powersetCard.mp hJ with ⟨hJ_sub, hJ_card⟩
  rcases Finset.mem_powersetCard.mp hJ' with ⟨hJ'_sub, hJ'_card⟩
  by_contra hne
  -- Take the largest element `j₀` of `symmDiff J J'`.
  let D : Finset ℕ := (J \ J') ∪ (J' \ J)
  have hD_ne : D.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rcases Finset.union_eq_empty.mp hemp with ⟨h1, h2⟩
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
      (Finset.sdiff_eq_empty_iff_subset.mp h2))
  set j₀ := D.max' hD_ne
  have hj₀_mem : j₀ ∈ D := Finset.max'_mem D hD_ne
  have hj₀_lt_k : j₀ < k := by
    rcases Finset.mem_union.mp hj₀_mem with h | h
    · exact Finset.mem_range.mp (hJ_sub (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_range.mp (hJ'_sub (Finset.mem_sdiff.mp h).1)
  have hagree_gt : ∀ j : ℕ, j₀ < j → (j ∈ J ↔ j ∈ J') := by
    intro j hj
    constructor
    · intro hjJ
      by_contra hjJ'
      have : j ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjJ, hjJ'⟩)
      have := Finset.le_max' D j this; omega
    · intro hjJ'
      by_contra hjJ
      have : j ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjJ', hjJ⟩)
      have := Finset.le_max' D j this; omega
  have hrank_gt : ∀ j : ℕ, j₀ < j → (J.filter (· < j)).card = (J'.filter (· < j)).card := by
    intro j hj
    have hge_eq : J.filter (fun x => ¬ x < j) = J'.filter (fun x => ¬ x < j) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hx, hge⟩; exact ⟨(hagree_gt x (by omega)).mp hx, hge⟩
      · rintro ⟨hx, hge⟩; exact ⟨(hagree_gt x (by omega)).mpr hx, hge⟩
    have hcard_ge : (J.filter (fun x => ¬ x < j)).card = (J'.filter (fun x => ¬ x < j)).card :=
      congrArg Finset.card hge_eq
    have h1 := Finset.card_filter_add_card_filter_not (s := J) (p := (· < j))
    have h2 := Finset.card_filter_add_card_filter_not (s := J') (p := (· < j))
    omega
  set e := k - 1 - j₀
  have he1_le_k : e + 1 ≤ k := by dsimp only [e]; omega
  have hdvd_e1 : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ ((subsetWordNum k J : ℤ) - (subsetWordNum k J' : ℤ)) :=
    dvd_trans (by exact_mod_cast Nat.pow_dvd_pow 2 he1_le_k) hdvd
  -- Split both sums into `j > j₀` (identical!), `j = j₀` (sole odd multiple of `2^e`), and `j < j₀` (`2^(e+1) ∣ ·`).
  have hsplit : ∀ S : Finset ℕ, (subsetWordNum k S : ℤ) =
      (∑ j ∈ S.filter (· > j₀), ((3 ^ ((S.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) +
      (if j₀ ∈ S then ((3 ^ ((S.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) +
      (∑ j ∈ S.filter (· < j₀), ((3 ^ ((S.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) := by
    intro S
    have h1 : S = S.filter (· > j₀) ∪ (S.filter (· = j₀) ∪ S.filter (· < j₀)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hx; rcases lt_trichotomy x j₀ with h | h | h
        · exact Or.inr (Or.inr ⟨hx, h⟩)
        · exact Or.inr (Or.inl ⟨hx, h⟩)
        · exact Or.inl ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (S.filter (· > j₀)) (S.filter (· = j₀) ∪ S.filter (· < j₀)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hgt := (Finset.mem_filter.mp hx1).2
      rcases Finset.mem_union.mp hx2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
    have hd2 : Disjoint (S.filter (· = j₀)) (S.filter (· < j₀)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega
    let g : ℕ → ℕ := fun j => 3 ^ ((S.filter (· < j)).card) * 2 ^ (k - 1 - j)
    have hsplit_nat : subsetWordNum k S =
        (∑ j ∈ S.filter (· > j₀), g j) +
        (if j₀ ∈ S then 3 ^ ((S.filter (· < j₀)).card) * 2 ^ e else 0) +
        (∑ j ∈ S.filter (· < j₀), g j) := by
      change ∑ j ∈ S, g j = _
      have hsum_u : ∑ j ∈ S, g j = ∑ j ∈ S.filter (· > j₀) ∪ (S.filter (· = j₀) ∪ S.filter (· < j₀)), g j := by
        rw [← h1]
      rw [hsum_u, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 1; congr 1
      by_cases hmem : j₀ ∈ S
      · rw [ite_eq_left hmem]
        have hsing : S.filter (· = j₀) = {j₀} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [hsing, Finset.sum_singleton]
      · rw [ite_eq_right hmem]
        have hemp : S.filter (· = j₀) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hx heq; exact hmem (heq ▸ hx)
        rw [hemp, Finset.sum_empty]
    rw [hsplit_nat, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1; congr 1
    by_cases hmem : j₀ ∈ S <;> simp [hmem]
  have hgt_eq :
      ∑ j ∈ J.filter (· > j₀), ((3 ^ ((J.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ) =
      ∑ j ∈ J'.filter (· > j₀), ((3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ) := by
    have hset : J.filter (· > j₀) = J'.filter (· > j₀) := by
      ext j; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨(hagree_gt j h.2).mp h.1, h.2⟩,
        fun h => ⟨(hagree_gt j h.2).mpr h.1, h.2⟩⟩
    rw [hset]
    refine Finset.sum_congr rfl fun j hj => by rw [hrank_gt j (Finset.mem_filter.mp hj).2]
  have hlt_dvd : ∀ S : Finset ℕ, ((2 ^ (e + 1) : ℕ) : ℤ) ∣
      ∑ j ∈ S.filter (· < j₀), ((3 ^ ((S.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ) := by
    intro S
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < j₀ := (Finset.mem_filter.mp hj).2
    have he_le : e + 1 ≤ k - 1 - j := by dsimp only [e]; omega
    have hd : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ ((2 ^ (k - 1 - j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 he_le
    exact dvd_trans hd (by push_cast; exact dvd_mul_left _ _)
  rw [hsplit J, hsplit J', hgt_eq] at hdvd_e1
  have hmid_dvd : ((2 ^ (e + 1) : ℕ) : ℤ) ∣
      ((if j₀ ∈ J then ((3 ^ ((J.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) -
       (if j₀ ∈ J' then ((3 ^ ((J'.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0)) := by
    have hrew :
        (if j₀ ∈ J then ((3 ^ ((J.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) -
        (if j₀ ∈ J' then ((3 ^ ((J'.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) =
        (((∑ j ∈ J'.filter (· > j₀), ((3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) +
          (if j₀ ∈ J then ((3 ^ ((J.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) +
          (∑ j ∈ J.filter (· < j₀), ((3 ^ ((J.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ))) -
         ((∑ j ∈ J'.filter (· > j₀), ((3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) +
          (if j₀ ∈ J' then ((3 ^ ((J'.filter (· < j₀)).card) * 2 ^ e : ℕ) : ℤ) else 0) +
          (∑ j ∈ J'.filter (· < j₀), ((3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)))) -
        (∑ j ∈ J.filter (· < j₀), ((3 ^ ((J.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) +
        (∑ j ∈ J'.filter (· < j₀), ((3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) : ℕ) : ℤ)) := by ring
    rw [hrew]
    exact dvd_add (dvd_sub hdvd_e1 (hlt_dvd J)) (hlt_dvd J')
  have hodd_pow3 : ∀ m : ℕ, ¬ (((2 ^ (e + 1) : ℕ) : ℤ) ∣ ((3 ^ m * 2 ^ e : ℕ) : ℤ)) := by
    intro m hd
    have hd_nat : 2 ^ (e + 1) ∣ 3 ^ m * 2 ^ e := Int.ofNat_dvd.mp hd
    rw [pow_succ'] at hd_nat
    have h2 : 2 ∣ 3 ^ m := (mul_dvd_mul_iff_right (by positivity : 2 ^ e ≠ 0)).mp hd_nat
    have hodd := three_pow_odd_w280 m
    have := Nat.dvd_iff_mod_eq_zero.mp h2; omega
  rcases Finset.mem_union.mp hj₀_mem with h | h
  · rcases Finset.mem_sdiff.mp h with ⟨h1, h2⟩
    rw [ite_eq_left h1, ite_eq_right h2, sub_zero] at hmid_dvd
    exact hodd_pow3 _ hmid_dvd
  · rcases Finset.mem_sdiff.mp h with ⟨h1, h2⟩
    rw [ite_eq_right h2, ite_eq_left h1, zero_sub, dvd_neg] at hmid_dvd
    exact hodd_pow3 _ hmid_dvd

/-- True-`G_∞` SOL polynomial `P_{k, s}(φ) = 2^{-k/2} ∑_{|J| = s} e(-N(J) φ)`. -/
noncomputable def solPoly (k s : ℕ) (φ : ℝ) : ℂ :=
  (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
    ∑ J ∈ (Finset.range k).powersetCard s, ePhase (-(subsetWordNum k J : ℝ) * φ)

/-- True-`G_∞` SOL spine density `f_k^{(1)}(φ) = ∑_{s=0}^k ‖P_{k, s}(φ)‖^2`. -/
noncomputable def fSpine (k : ℕ) (φ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (k + 1), ‖solPoly k s φ‖ ^ 2

/-- Spatial mean `μ_k(φ)` of `|u_s^{(k)}(φ)|^2`. -/
noncomputable def spineMean (k : ℕ) (φ : ℝ) : ℝ :=
  if fSpine k φ = 0 then (k : ℝ) / 2
  else (∑ s ∈ Finset.range (k + 1), (s : ℝ) * ‖solPoly k s φ‖ ^ 2) / fSpine k φ

/-- Spatial variance `V_k(φ) = ∑_s (s - μ_k(φ))^2 |u_s^{(k)}(φ)|^2`. -/
noncomputable def spineVar (k : ℕ) (φ : ℝ) : ℝ :=
  if fSpine k φ = 0 then 0
  else (∑ s ∈ Finset.range (k + 1), ((s : ℝ) - spineMean k φ) ^ 2 * ‖solPoly k s φ‖ ^ 2) / fSpine k φ

/-- Exact conditional spine expectation `𝔼_spine[F(ψ_k) | ψ₀]` on the `2^k`-fiber. -/
noncomputable def spineExpect (k : ℕ) (ψ₀ : ℝ) (F : ℝ → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) *
    ∑ r ∈ Finset.range (2 ^ k),
      fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) * F ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))

/-- Exact conditional spine probability `ℙ_spine(P(ψ_k) | ψ₀)` on the `2^k`-fiber. -/
noncomputable def spineProb (k : ℕ) (ψ₀ : ℝ) (P : ℝ → Prop) : ℝ :=
  (2 : ℝ) ^ (-(k : ℤ)) *
    ∑ r ∈ Finset.range (2 ^ k),
      if P ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) then fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) else 0

private theorem fSpine_nonneg (k : ℕ) (φ : ℝ) : 0 ≤ fSpine k φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem spineVar_nonneg (k : ℕ) (φ : ℝ) : 0 ≤ spineVar k φ := by
  unfold spineVar; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fSpine_nonneg k φ)

private theorem spineVar_le_centered (k : ℕ) (φ : ℝ) :
    fSpine k φ * spineVar k φ ≤
      ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * ‖solPoly k s φ‖ ^ 2 := by
  unfold spineVar
  by_cases hf : fSpine k φ = 0
  · rw [ite_eq_left hf, mul_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [ite_eq_right hf, mul_div_cancel₀ _ hf]
    set μ := spineMean k φ
    have hmean : ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - μ) * ‖solPoly k s φ‖ ^ 2 = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ s ∈ Finset.range (k + 1), (s : ℝ) * ‖solPoly k s φ‖ ^ 2) - μ * fSpine k φ = 0
      dsimp only [μ]; unfold spineMean; rw [ite_eq_right hf, div_mul_cancel₀ _ hf, sub_self]
    have hexp :
        ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * ‖solPoly k s φ‖ ^ 2 =
        (∑ s ∈ Finset.range (k + 1), ((s : ℝ) - μ) ^ 2 * ‖solPoly k s φ‖ ^ 2) +
        (μ - (k : ℝ) / 2) ^ 2 * fSpine k φ := by
      have hpt : ∀ s : ℕ, ((s : ℝ) - (k : ℝ) / 2) ^ 2 * ‖solPoly k s φ‖ ^ 2 =
          ((s : ℝ) - μ) ^ 2 * ‖solPoly k s φ‖ ^ 2 +
          2 * (μ - (k : ℝ) / 2) * (((s : ℝ) - μ) * ‖solPoly k s φ‖ ^ 2) +
          (μ - (k : ℝ) / 2) ^ 2 * ‖solPoly k s φ‖ ^ 2 := fun s => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmean, mul_zero, add_zero]; rfl
    rw [hexp]
    linarith [mul_nonneg (sq_nonneg (μ - (k : ℝ) / 2)) (fSpine_nonneg k φ)]

/-- Exact binomial variance sum `∑_{s=0}^k (2s - k)^2 * C(k, s) = k * 2^k`. -/
private theorem sum_binomial_sq_dev (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * (k.choose s : ℝ) =
      (k : ℝ) * (2 : ℝ) ^ k / 4 := by
  have h4 : ∀ n : ℕ,
      ∑ s ∈ Finset.range (n + 1), (2 * (s : ℝ) - (n : ℝ)) ^ 2 * (n.choose s : ℝ) =
        (n : ℝ) * (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_sub]
      have hsplit :
          ∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * ((n + 1).choose (s + 1) : ℝ) =
          (∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose s : ℝ)) +
          (∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose (s + 1) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add]; push_cast; ring
      rw [hsplit]
      have hshift :
          (∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose (s + 1) : ℝ)) +
          (-((n + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ s ∈ Finset.range (n + 1), (2 * (s : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose s : ℝ) := by
        have hdrop : ∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose (s + 1) : ℝ) =
            ∑ s ∈ Finset.range n, (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose (s + 1) : ℝ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
        rw [hdrop, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, zero_sub]
      have hcomb :
          (∑ s ∈ Finset.range (n + 1), (2 * ((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose s : ℝ)) +
          (∑ s ∈ Finset.range (n + 1), (2 * (s : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 * (n.choose s : ℝ)) =
          2 * (∑ s ∈ Finset.range (n + 1), (2 * (s : ℝ) - (n : ℝ)) ^ 2 * (n.choose s : ℝ)) +
          2 * (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by push_cast; ring
      have hsum_bin : ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [add_assoc, hshift, hcomb, ih, hsum_bin, pow_succ]; push_cast; ring
  have h := h4 k
  have hrew : ∑ s ∈ Finset.range (k + 1), (2 * (s : ℝ) - (k : ℝ)) ^ 2 * (k.choose s : ℝ) =
      4 * ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * (k.choose s : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  linarith

/-- Elementary sub-Gaussian inequality `Real.cosh u ≤ Real.exp (u^2 / 2)` for all `u : ℝ`. -/
private theorem real_cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (by linarith)
      rwa [Real.cosh_neg, neg_sq] at this
  intro x hx
  -- Step 1: `Real.sinh y ≤ y * Real.cosh y` for all `y ≥ 0` (derivative of `y cosh y - sinh y` is `y sinh y ≥ 0`).
  have hsinh_le : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
    intro y hy
    let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t ∈ Set.Icc 0 y, HasDerivAt g (t * Real.sinh t) t := fun t _ => by
      have h1 : HasDerivAt (fun t => t * Real.cosh t) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1; ring
    have hmono : MonotoneOn g (Set.Icc 0 y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := (interior_subset ht).1
          exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
    have h0 : g 0 ≤ g y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
    simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  -- Step 2: `h(t) = Real.exp (-t^2 / 2) * Real.cosh t` is antitone on `[0, x]`, with `h(0) = 1`.
  let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hderiv : ∀ t ∈ Set.Icc 0 x, HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => -(t ^ 2 / 2)) (-t) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun t => Real.exp (-(t ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * -t) t := h1.exp
    have h3 : HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * -t * Real.cosh t + Real.exp (-(t ^ 2 / 2)) * Real.sinh t) t :=
      h2.mul (Real.hasDerivAt_cosh t)
    convert h3 using 1; ring
  have hanti : AntitoneOn h (Set.Icc 0 x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hsinh_le t ht0)))
  have hle : h x ≤ h 0 := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [h, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (x ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Sub-Gaussian binomial MGF bound: for every `k ≥ 1` and `β ∈ [0, 2)`,
`2^(-k) ∑_{s=0}^k C(k, s) exp(β (s - k/2)^2 / k) ≤ (1 - β / 2)^(-1/2)`. -/
private theorem binomial_subgaussian_mgf {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β < 2) :
    (2 : ℝ) ^ (-(k : ℤ)) *
      ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) ≤
    (1 - β / 2) ^ (-(1 / 2 : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqpi_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  -- Step 1: Exact Gaussian integral identity `exp(a^2) = (1 / √π) * ∫ x, exp(-x^2 + 2 a x)`.
  have hgauss_id : ∀ a : ℝ,
      Real.exp (a ^ 2) = (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * a * x) := by
    intro a
    have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) + 2 * a * x)) =
        fun x => Real.exp (a ^ 2) * Real.exp (-((x - a) ^ 2)) := by
      funext x; rw [← Real.exp_add]; congr 1; ring
    rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub_right_eq_self (fun y => Real.exp (-(y ^ 2))) a]
    have hg1 : ∫ y : ℝ, Real.exp (-(y ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg1, mul_comm (Real.exp (a ^ 2)), ← mul_assoc, inv_mul_cancel₀ hsqpi_pos.ne', one_mul]
  have hint_a : ∀ a : ℝ, MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2) + 2 * a * x)) := by
    intro a
    have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) + 2 * a * x)) =
        fun x => Real.exp (a ^ 2) * Real.exp (-1 * (x - a) ^ 2) := by
      funext x; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_right a).const_mul _
  -- Helper: integrability & linearity of a finite sum for Bochner integrals over `ℝ`.
  have hint_sum_able : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ s ∈ S, MeasureTheory.Integrable (f s)) →
      MeasureTheory.Integrable (fun x : ℝ => ∑ s ∈ S, f s x) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hf
      have h1 : (fun x : ℝ => ∑ s ∈ insert a S, f s x) = fun x => f a x + ∑ s ∈ S, f s x := by
        funext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a S)).add (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
  have hint_fsum : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ s ∈ S, MeasureTheory.Integrable (f s)) →
      ∫ x : ℝ, ∑ s ∈ S, f s x = ∑ s ∈ S, ∫ x : ℝ, f s x := by
    intro S f
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hf
      have h1 : (fun x : ℝ => ∑ s ∈ insert a S, f s x) = fun x => f a x + ∑ s ∈ S, f s x := by
        funext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a S))
        (hint_sum_able S f (fun s hs => hf s (Finset.mem_insert_of_mem hs))),
        ih (fun s hs => hf s (Finset.mem_insert_of_mem hs))]
  -- Step 2: Write `a_s = √(β / k) * (s - k / 2)` and swap the finite sum with `∫ x : ℝ`.
  set c : ℝ := Real.sqrt (β / (k : ℝ))
  have hc_sq : c ^ 2 = β / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hterm_eq : ∀ s : ℕ,
      (k.choose s : ℝ) * Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) =
      (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, (k.choose s : ℝ) * Real.exp (-(x ^ 2) + 2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x) := by
    intro s
    have hsq : (c * ((s : ℝ) - (k : ℝ) / 2)) ^ 2 = β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ) := by
      rw [mul_pow, hc_sq]; ring
    rw [← hsq, hgauss_id, MeasureTheory.integral_const_mul]; ring
  simp_rw [hterm_eq]
  rw [← Finset.mul_sum, ← hint_fsum (Finset.range (k + 1)) _ (fun s _ => (hint_a _).const_mul _)]
  -- Step 3: Inside the integral, `2^(-k) ∑ C(k, s) exp(2 c x (s - k/2)) = cosh(c x)^k ≤ exp(β x^2 / 2)`!
  rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
  have hpointwise : ∀ x : ℝ,
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * Real.exp (-(x ^ 2) + 2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x) ≤
      Real.exp (-(1 - β / 2) * x ^ 2) := by
    intro x
    set u : ℝ := c * x
    have hbin : (2 : ℝ) ^ (-(k : ℤ)) * ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * Real.exp (2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x) = (Real.cosh u) ^ k := by
      have hcosh : (Real.cosh u) ^ k = (2 : ℝ) ^ (-(k : ℤ)) * (Real.exp u + Real.exp (-u)) ^ k := by
        rw [Real.cosh_eq, div_pow, zpow_neg, zpow_natCast, div_eq_inv_mul]
      rw [hcosh, add_pow]; congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpow : Real.exp u ^ s * Real.exp (-u) ^ (k - s) = Real.exp (2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; rw [Nat.cast_sub hs_le]; dsimp only [u]; ring
      rw [hpow, mul_comm]
    have hfac : (2 : ℝ) ^ (-(k : ℤ)) * ∑ s ∈ Finset.range (k + 1),
        (k.choose s : ℝ) * Real.exp (-(x ^ 2) + 2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x) =
        Real.exp (-(x ^ 2)) * (Real.cosh u) ^ k := by
      rw [← hbin, mul_left_comm]; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [Real.exp_add]; ring
    rw [hfac]
    have hcosh_le : (Real.cosh u) ^ k ≤ Real.exp (β * x ^ 2 / 2) := by
      calc (Real.cosh u) ^ k ≤ (Real.exp (u ^ 2 / 2)) ^ k :=
            pow_le_pow_left₀ (Real.cosh_pos u).le (real_cosh_le_exp_half_sq u) k
        _ = Real.exp ((k : ℝ) * (u ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (β * x ^ 2 / 2) := by
            congr 1; dsimp only [u]; rw [mul_pow, hc_sq]; field_simp [hk_pos.ne']
    calc Real.exp (-(x ^ 2)) * (Real.cosh u) ^ k
        ≤ Real.exp (-(x ^ 2)) * Real.exp (β * x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcosh_le (Real.exp_pos _).le
      _ = Real.exp (-(1 - β / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_lhs : MeasureTheory.Integrable (fun x : ℝ => (2 : ℝ) ^ (-(k : ℤ)) *
      ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * Real.exp (-(x ^ 2) + 2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x)) :=
    (hint_sum_able _ _ (fun s _ => (hint_a _).const_mul _)).const_mul _
  have hint_rhs : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(1 - β / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs hpointwise
  have hg := integral_gaussian (1 - β / 2)
  have hrhs_eq : (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-(1 - β / 2) * x ^ 2) =
      (1 - β / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [hg, Real.sqrt_div hpi_pos.le, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    have hsq_pos : 0 < Real.sqrt (1 - β / 2) := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsqpi_pos.ne', hsq_pos.ne']
  calc (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, (2 : ℝ) ^ (-(k : ℤ)) *
          ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * Real.exp (-(x ^ 2) + 2 * (c * ((s : ℝ) - (k : ℝ) / 2)) * x)
      ≤ (Real.sqrt Real.pi)⁻¹ * ∫ x : ℝ, Real.exp (-(1 - β / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 - β / 2) ^ (-(1 / 2 : ℝ)) := hrhs_eq

/-- **Pillar 2, Theorem 4 (`theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf`).**
For EVERY `k : ℕ` and EVERY deterministic starting point `ψ₀ : ℝ`:
1. Exact pointwise `2^k`-fiber Parseval (`Wave 276D Lemma 1.1(2)`):
   `2^(-k) ∑_{r=0}^{2^k - 1} ‖P_{k, s}((ψ₀ + r) / 2^k)‖^2 = 2^(-k) * C(k, s)` for all `s ≤ k`;
2. Exact probability normalization: `spineExpect k ψ₀ (fun _ => 1) = 1`;
3. Pointwise-in-`ψ₀` spatial variance cap: `spineExpect k ψ₀ (spineVar k) ≤ k / 4`;
4. Pointwise-in-`ψ₀` sub-Gaussian MGF bound (`Wave 278B Thm 1A Step A`):
   for every `1 ≤ k` and `0 ≤ β < 2`, `spineExpect k ψ₀ (fun φ => exp(β V_k(φ) / k)) ≤ (1 - β/2)^(-1/2)`
   (and for `β = 1`, `≤ √2`). -/
theorem theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf (k : ℕ) (ψ₀ : ℝ) :
    (∀ s : ℕ, s ≤ k →
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 =
        (2 : ℝ) ^ (-(k : ℤ)) * (k.choose s : ℝ)) ∧
    spineExpect k ψ₀ (fun _ => 1) = 1 ∧
    spineExpect k ψ₀ (spineVar k) ≤ (k : ℝ) / 4 ∧
    (∀ β : ℝ, 0 ≤ β → β < 2 → 1 ≤ k →
      spineExpect k ψ₀ (fun φ => Real.exp (β * spineVar k φ / (k : ℝ))) ≤ (1 - β / 2) ^ (-(1 / 2 : ℝ))) := by
  -- Part 1: Exact pointwise `2^k`-fiber Parseval via `subsetWordNum_injOn_mod_two_pow`!
  have hparseval : ∀ s : ℕ, s ≤ k →
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 =
        (2 : ℝ) ^ (-(k : ℤ)) * (k.choose s : ℝ) := by
    intro s _
    set S := (Finset.range k).powersetCard s
    have hnorm_sq : ∀ φ : ℝ, (‖solPoly k s φ‖ ^ 2 : ℂ) =
        (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) *
          ∑ J ∈ S, ∑ J' ∈ S, ePhase ((((subsetWordNum k J' : ℤ) - (subsetWordNum k J : ℤ) : ℤ) : ℝ) * φ) := by
      intro φ
      have h1 : (‖solPoly k s φ‖ ^ 2 : ℂ) = solPoly k s φ * star (solPoly k s φ) := by
        rw [mul_comm, RCLike.star_def, Complex.conj_mul']
      rw [h1]; unfold solPoly
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, map_sum]
      have hc2 : (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) =
          (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -(k : ℝ) / 2 + -(k : ℝ) / 2 = -(k : ℝ) by ring, Real.rpow_neg (by norm_num),
          Real.rpow_natCast, zpow_neg, zpow_natCast]
      calc (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (∑ J ∈ S, ePhase (-(subsetWordNum k J : ℝ) * φ)) *
            ((∑ J' ∈ S, (starRingEnd ℂ) (ePhase (-(subsetWordNum k J' : ℝ) * φ))) * (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ))
          = ((((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)) *
              ((∑ J ∈ S, ePhase (-(subsetWordNum k J : ℝ) * φ)) *
               (∑ J' ∈ S, (starRingEnd ℂ) (ePhase (-(subsetWordNum k J' : ℝ) * φ)))) := by ring
        _ = (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) *
              ∑ J ∈ S, ∑ J' ∈ S, ePhase (-(subsetWordNum k J : ℝ) * φ) *
                (starRingEnd ℂ) (ePhase (-(subsetWordNum k J' : ℝ) * φ)) := by
              rw [hc2, Finset.sum_mul_sum]
        _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
              rw [← RCLike.star_def, star_ePhase, ← ePhase_add]
              congr 1; push_cast; ring
    have hC : (((2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(k : ℤ)) * (k.choose s : ℝ) : ℝ) : ℂ) := by
      push_cast
      simp_rw [hnorm_sq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∑ J ∈ S, ∑ r ∈ Finset.range (2 ^ k), ∑ J' ∈ S,
          ePhase ((((subsetWordNum k J' : ℤ) - (subsetWordNum k J : ℤ) : ℤ) : ℝ) * ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))) =
          ((2 ^ k : ℕ) : ℂ) * (S.card : ℂ) := by
        have hswap : ∀ J ∈ S, ∑ r ∈ Finset.range (2 ^ k), ∑ J' ∈ S,
            ePhase ((((subsetWordNum k J' : ℤ) - (subsetWordNum k J : ℤ) : ℤ) : ℝ) * ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))) =
            ((2 ^ k : ℕ) : ℂ) := by
          intro J hJ
          rw [Finset.sum_comm]
          have hterm : ∀ J' ∈ S, ∑ r ∈ Finset.range (2 ^ k),
              ePhase ((((subsetWordNum k J' : ℤ) - (subsetWordNum k J : ℤ) : ℤ) : ℝ) * ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))) =
              if J' = J then ((2 ^ k : ℕ) : ℂ) else 0 := by
            intro J' hJ'
            set d : ℤ := (subsetWordNum k J' : ℤ) - (subsetWordNum k J : ℤ)
            have hfac : ∀ r : ℕ,
                ePhase ((d : ℝ) * ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))) =
                ePhase ((d : ℝ) * ψ₀ / (2 ^ k : ℝ)) * ePhase ((d : ℝ) * (r : ℝ) / ((2 ^ k : ℕ) : ℝ)) := fun r => by
              rw [← ePhase_add]; congr 1; push_cast; ring
            simp_rw [hfac, ← Finset.mul_sum, sum_ePhase_div (2 ^ k) (by positivity) d]
            by_cases heq : J' = J
            · subst heq
              have hd0 : d = 0 := sub_self _
              rw [ite_eq_left rfl, ite_eq_left (by rw [hd0]; exact dvd_zero _), hd0]
              simp [ePhase_zero]
            · have hndvd : ¬ (((2 ^ k : ℕ) : ℤ) ∣ d) := fun hd =>
                heq (subsetWordNum_injOn_mod_two_pow hJ' hJ hd)
              rw [ite_eq_right heq, ite_eq_right hndvd, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S J, ite_eq_left hJ]
        rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hinner]
      have hScard : (S.card : ℂ) = (k.choose s : ℂ) := by
        dsimp only [S]; rw [Finset.card_powersetCard, Finset.card_range]
      rw [hScard]
      have h2c : (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) * ((2 ^ k : ℕ) : ℂ) = 1 := by
        have h2ne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ h2ne]
      have h2cast : (((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) = (2 : ℂ) ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; push_cast; rfl
      calc (2 : ℂ) ^ (-(k : ℤ)) * ((((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) * (((2 ^ k : ℕ) : ℂ) * (k.choose s : ℂ)))
          = (2 : ℂ) ^ (-(k : ℤ)) * (((((2 : ℝ) ^ (-(k : ℤ)) : ℝ) : ℂ) * ((2 ^ k : ℕ) : ℂ)) * (k.choose s : ℂ)) := by ring
        _ = (2 : ℂ) ^ (-(k : ℤ)) * (k.choose s : ℂ) := by rw [h2c, one_mul]
    exact Complex.ofReal_injective hC
  -- Part 2: Exact normalization `spineExpect k ψ₀ 1 = 1`.
  have hnorm1 : spineExpect k ψ₀ (fun _ => 1) = 1 := by
    unfold spineExpect fSpine
    simp_rw [mul_one]
    rw [Finset.sum_comm, Finset.mul_sum]
    have h1 : ∑ s ∈ Finset.range (k + 1),
        (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 =
        ∑ s ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(k : ℤ)) * (k.choose s : ℝ) :=
      Finset.sum_congr rfl fun s hs => hparseval s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    rw [h1, ← Finset.mul_sum]
    have hbin : ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast Nat.sum_range_choose k
    rw [hbin, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  -- Part 3: Pointwise variance cap `spineExpect k ψ₀ (spineVar k) ≤ k / 4`.
  have hvar : spineExpect k ψ₀ (spineVar k) ≤ (k : ℝ) / 4 := by
    unfold spineExpect
    calc (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
            fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))
        ≤ (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
            ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => spineVar_le_centered k _) (by positivity)
      _ = ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 *
            ((2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring
      _ = (2 : ℝ) ^ (-(k : ℤ)) * ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * (k.choose s : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => by
            rw [hparseval s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring
      _ = (k : ℝ) / 4 := by
          rw [sum_binomial_sq_dev k, zpow_neg, zpow_natCast]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
  -- Part 4: Pointwise sub-Gaussian MGF bound via Jensen + Parseval + `binomial_subgaussian_mgf`!
  refine ⟨hparseval, hnorm1, hvar, fun β hβ0 hβ2 hk1 => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hjensen : ∀ φ : ℝ,
      fSpine k φ * Real.exp (β * spineVar k φ / (k : ℝ)) ≤
        ∑ s ∈ Finset.range (k + 1), ‖solPoly k s φ‖ ^ 2 * Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
    intro φ
    by_cases hf : fSpine k φ = 0
    · rw [hf, zero_mul]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · have hf_pos : 0 < fSpine k φ := lt_of_le_of_ne (fSpine_nonneg k φ) (Ne.symm hf)
      have hvar_div : β * spineVar k φ / (k : ℝ) ≤
          ∑ s ∈ Finset.range (k + 1), (‖solPoly k s φ‖ ^ 2 / fSpine k φ) * (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
        have h1 := spineVar_le_centered k φ
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β / ((k : ℝ) * fSpine k φ) by positivity)
        have hlhs : β / ((k : ℝ) * fSpine k φ) * (fSpine k φ * spineVar k φ) = β * spineVar k φ / (k : ℝ) := by
          field_simp [hk_pos.ne', hf_pos.ne']
        have hrhs : β / ((k : ℝ) * fSpine k φ) *
            ∑ s ∈ Finset.range (k + 1), ((s : ℝ) - (k : ℝ) / 2) ^ 2 * ‖solPoly k s φ‖ ^ 2 =
            ∑ s ∈ Finset.range (k + 1), (‖solPoly k s φ‖ ^ 2 / fSpine k φ) * (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        linarith
      have hsum_w : ∑ s ∈ Finset.range (k + 1), ‖solPoly k s φ‖ ^ 2 / fSpine k φ = 1 := by
        rw [← Finset.sum_div]; exact div_self hf_pos.ne'
      have hcvx := convexOn_exp.map_sum_le (t := Finset.range (k + 1))
        (w := fun s => ‖solPoly k s φ‖ ^ 2 / fSpine k φ)
        (p := fun s => β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ))
        (fun s _ => div_nonneg (sq_nonneg _) hf_pos.le) hsum_w (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hcvx
      have hexp_le := (Real.exp_le_exp.mpr hvar_div).trans hcvx
      have hmul := mul_le_mul_of_nonneg_left hexp_le hf_pos.le
      refine hmul.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by field_simp [hf_pos.ne']
  unfold spineExpect
  calc (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
          fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) * Real.exp (β * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) / (k : ℝ))
      ≤ (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
          ∑ s ∈ Finset.range (k + 1),
            ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2 * Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hjensen _) (by positivity)
    _ = ∑ s ∈ Finset.range (k + 1),
          ((2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), ‖solPoly k s ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ))‖ ^ 2) *
          Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, mul_assoc]
    _ = (2 : ℝ) ^ (-(k : ℤ)) * ∑ s ∈ Finset.range (k + 1),
          (k.choose s : ℝ) * Real.exp (β * ((s : ℝ) - (k : ℝ) / 2) ^ 2 / (k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => by
          rw [hparseval s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring
    _ ≤ (1 - β / 2) ^ (-(1 / 2 : ℝ)) := binomial_subgaussian_mgf hk1 hβ0 hβ2

/-- Exact 1-step recursion for `solPoly (k + 1) s φ`. -/
private theorem solPoly_succ_rec (k s : ℕ) (φ : ℝ) :
    solPoly (k + 1) s φ =
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((if s ≤ k then solPoly k s (2 * φ) else 0) +
         (if 1 ≤ s then ePhase (-(3 : ℝ) ^ (s - 1) * φ) * solPoly k (s - 1) (2 * φ) else 0)) := by
  have hsplit : (Finset.range (k + 1)).powersetCard s =
      ((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∉ J) ∪
      ((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∈ J) := by
    ext J; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∉ J))
      (((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∈ J)) := by
    rw [Finset.disjoint_left]; intro J h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hnum_notmem : ∀ J : Finset ℕ, J ⊆ Finset.range k → subsetWordNum (k + 1) J = 2 * subsetWordNum k J := by
    intro J hJ; unfold subsetWordNum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp (hJ hj)
    have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
    rw [hexp, pow_succ]; ring
  have hnum_insert : ∀ J' : Finset ℕ, J' ⊆ Finset.range k → J'.card = s - 1 →
      subsetWordNum (k + 1) (insert k J') = 2 * subsetWordNum k J' + 3 ^ (s - 1) := by
    intro J' hJ' hcard
    have hk_not : k ∉ J' := fun h => lt_irrefl k (Finset.mem_range.mp (hJ' h))
    unfold subsetWordNum
    rw [Finset.sum_insert hk_not]
    have hfilt_k : ((insert k J').filter (· < k)).card = s - 1 := by
      have heq : (insert k J').filter (· < k) = J' := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hj, hlt⟩
          · exact False.elim (lt_irrefl _ hlt)
          · exact hj
        · intro hj; exact ⟨Or.inr hj, Finset.mem_range.mp (hJ' hj)⟩
      rw [heq, hcard]
    have hsum_rest : ∑ j ∈ J', 3 ^ (((insert k J').filter (· < j)).card) * 2 ^ (k + 1 - 1 - j) =
        2 * ∑ j ∈ J', 3 ^ ((J'.filter (· < j)).card) * 2 ^ (k - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp (hJ' hj)
      have hfeq : (insert k J').filter (· < j) = J'.filter (· < j) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
        · rintro ⟨rfl | hx, hlt⟩
          · omega
          · exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hfeq, hexp, pow_succ]; ring
    rw [hfilt_k, hsum_rest, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one, add_comm]
  have hpart1 :
      ∑ J ∈ ((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∉ J),
        ePhase (-(subsetWordNum (k + 1) J : ℝ) * φ) =
      if s ≤ k then ∑ J ∈ (Finset.range k).powersetCard s, ePhase (-(subsetWordNum k J : ℝ) * (2 * φ)) else 0 := by
    have hset : ((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∉ J) = (Finset.range k).powersetCard s := by
      ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_range]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, hk⟩; refine ⟨fun x hx => ?_, hcard⟩
        have hlt := hsub hx; have hne : x ≠ k := fun h => hk (h ▸ hx); omega
      · rintro ⟨hsub, hcard⟩; refine ⟨⟨fun x hx => Nat.lt_succ_of_lt (hsub hx), hcard⟩, fun hk => lt_irrefl k (hsub hk)⟩
    rw [hset]
    by_cases hsk : s ≤ k
    · rw [ite_eq_left hsk]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [hnum_notmem J (Finset.mem_powersetCard.mp hJ).1]
      congr 1; push_cast; ring
    · rw [ite_eq_right hsk]
      have hemp : (Finset.range k).powersetCard s = ∅ := by
        rw [Finset.powersetCard_eq_empty, Finset.card_range]; omega
      rw [hemp, Finset.sum_empty]
  have hpart2 :
      ∑ J ∈ ((Finset.range (k + 1)).powersetCard s).filter (fun J => k ∈ J),
        ePhase (-(subsetWordNum (k + 1) J : ℝ) * φ) =
      if 1 ≤ s then
        ePhase (-(3 : ℝ) ^ (s - 1) * φ) *
          ∑ J' ∈ (Finset.range k).powersetCard (s - 1), ePhase (-(subsetWordNum k J' : ℝ) * (2 * φ))
      else 0 := by
    by_cases hs1 : 1 ≤ s
    · rw [ite_eq_left hs1, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun J' _ => insert k J') ?_ ?_ ?_ ?_
      · intro J' hJ'
        rcases Finset.mem_powersetCard.mp hJ' with ⟨hsub, hcard⟩
        have hk_not : k ∉ J' := fun h => lt_irrefl k (Finset.mem_range.mp (hsub h))
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self k J'⟩
        · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hsub hx')))
        · rw [Finset.card_insert_of_notMem hk_not, hcard]; omega
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have hk1 : k ∉ J₁ := fun h => lt_irrefl k (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hJ₁).1 h))
        have hk2 : k ∉ J₂ := fun h => lt_irrefl k (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hJ₂).1 h))
        have h1 := congrArg (fun S => S.erase k) heq
        simpa [Finset.erase_insert hk1, Finset.erase_insert hk2] using h1
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJp, hkJ⟩
        rcases Finset.mem_powersetCard.mp hJp with ⟨hsub, hcard⟩
        refine ⟨J.erase k, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hkJ⟩
        · intro x hx; rcases Finset.mem_erase.mp hx with ⟨hne, hxJ⟩
          have := Finset.mem_range.mp (hsub hxJ); exact Finset.mem_range.mpr (by omega)
        · rw [Finset.card_erase_of_mem hkJ, hcard]
      · intro J' hJ'
        rcases Finset.mem_powersetCard.mp hJ' with ⟨hsub, hcard⟩
        rw [hnum_insert J' hsub hcard, ← ePhase_add]
        congr 1; push_cast; ring
    · rw [ite_eq_right hs1]
      have hs0 : s = 0 := by omega
      subst hs0
      have hemp : ((Finset.range (k + 1)).powersetCard 0).filter (fun J => k ∈ J) = ∅ := by
        ext J; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, hcard⟩ hkJ
        rw [Finset.card_eq_zero.mp hcard] at hkJ; exact Finset.notMem_empty k hkJ
      rw [hemp, Finset.sum_empty]
  have hpow_fac : (((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; push_cast; ring
  unfold solPoly
  rw [hsplit, Finset.sum_union hdisj, hpart1, hpart2, hpow_fac]
  split_ifs <;> ring

private theorem solPoly_add_int (k s : ℕ) (φ : ℝ) (n : ℤ) :
    solPoly k s (φ + (n : ℝ)) = solPoly k s φ := by
  unfold solPoly; congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_add, ePhase_add]
  have h1 : ePhase (-(subsetWordNum k J : ℝ) * (n : ℝ)) = 1 := by
    have hcast : -(subsetWordNum k J : ℝ) * (n : ℝ) = (((-(subsetWordNum k J : ℤ) * n : ℤ) : ℝ)) := by push_cast; ring
    rw [hcast, ePhase_int]
  rw [h1, mul_one]

private theorem fSpine_add_int (k : ℕ) (φ : ℝ) (n : ℤ) :
    fSpine k (φ + (n : ℝ)) = fSpine k φ := by
  unfold fSpine; refine Finset.sum_congr rfl fun s _ => by rw [solPoly_add_int]

/-- Normalized 1-step overlap `r_k(ψ) ∈ [-1, 1]` of the True-`G_∞` SOL spine chain. -/
noncomputable def spineOverlap (k : ℕ) (ψ : ℝ) : ℝ :=
  if fSpine k ψ = 0 then 0
  else (∑ s ∈ Finset.range k,
    (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re) / fSpine k ψ

private theorem ePhase_neg_three_pow_half (s : ℕ) : ePhase (-(3 : ℝ) ^ s / 2) = -1 := by
  have hodd := three_pow_odd_w280 s
  set q := (3 ^ s) / 2
  have h3q : (3 : ℝ) ^ s = 2 * (q : ℝ) + 1 := by
    have hnat : 3 ^ s = 2 * q + 1 := by omega
    exact_mod_cast hnat
  have hrew : -(3 : ℝ) ^ s / 2 = ((-(q : ℤ) : ℤ) : ℝ) + (-(1 / 2 : ℝ)) := by
    rw [h3q]; push_cast; ring
  rw [hrew, ePhase_add, ePhase_int, one_mul]
  unfold ePhase
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Exact 1-step spine multiplicative transition identity:
`f_{k+1}((ψ + b)/2) = f_k(ψ) * (1 + (-1)^b * r_k(ψ))` for `b ∈ {0, 1}`! -/
private theorem fSpine_step_identity (k : ℕ) (ψ : ℝ) (b : ℕ) (hb : b = 0 ∨ b = 1) :
    fSpine (k + 1) ((ψ + (b : ℝ)) / 2) =
      fSpine k ψ * (1 + (if b = 0 then (1 : ℝ) else -1) * spineOverlap k ψ) := by
  have h2ψ : 2 * ((ψ + (b : ℝ)) / 2) = ψ + ((b : ℤ) : ℝ) := by push_cast; ring
  have hpol_shift : ∀ s : ℕ, solPoly k s (2 * ((ψ + (b : ℝ)) / 2)) = solPoly k s ψ := fun s => by
    rw [h2ψ, solPoly_add_int]
  have hphase_b : ∀ s : ℕ,
      ePhase (-(3 : ℝ) ^ s * ((ψ + (b : ℝ)) / 2)) =
        ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) * ePhase (-(3 : ℝ) ^ s * ψ / 2) := by
    intro s
    rcases hb with rfl | rfl
    · simp; congr 1; ring
    · simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      rw [show -(3 : ℝ) ^ s * ((ψ + (1 : ℕ)) / 2) = -(3 : ℝ) ^ s * ψ / 2 + -(3 : ℝ) ^ s / 2 by push_cast; ring,
        ePhase_add, ePhase_neg_three_pow_half s, mul_neg_one]
  have hnorm_half : ‖(((2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hterm : ∀ s ∈ Finset.range (k + 2),
      ‖solPoly (k + 1) s ((ψ + (b : ℝ)) / 2)‖ ^ 2 =
        (1 / 2 : ℝ) *
          ((if s ≤ k then ‖solPoly k s ψ‖ ^ 2 else 0) +
           (if 1 ≤ s then ‖solPoly k (s - 1) ψ‖ ^ 2 else 0) +
           (if s ≤ k ∧ 1 ≤ s then
             2 * (if b = 0 then (1 : ℝ) else -1) *
               (star (solPoly k s ψ) * (ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ)).re
            else 0)) := by
    intro s _
    rw [solPoly_succ_rec, norm_mul, mul_pow, hnorm_half]
    congr 1
    set A : ℂ := if s ≤ k then solPoly k s ψ else 0
    set B : ℂ := if 1 ≤ s then
      ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) * ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ else 0
    have hAB : (if s ≤ k then solPoly k s (2 * ((ψ + (b : ℝ)) / 2)) else 0) +
        (if 1 ≤ s then ePhase (-(3 : ℝ) ^ (s - 1) * ((ψ + (b : ℝ)) / 2)) * solPoly k (s - 1) (2 * ((ψ + (b : ℝ)) / 2)) else 0) =
        A + B := by
      dsimp only [A, B]; simp_rw [hpol_shift, hphase_b]
    rw [hAB]
    have hnsq : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (star A * B).re := by
      have h1 : ‖A + B‖ ^ 2 = Complex.normSq (A + B) := (Complex.normSq_eq_norm_sq _).symm
      rw [h1, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      congr 1
      have hre : (A * (starRingEnd ℂ) B).re = (star A * B).re := by
        have hconj := Complex.conj_re (A * (starRingEnd ℂ) B)
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] at hconj
        rw [← hconj]; simp [RCLike.star_def, mul_comm]
      linarith
    rw [hnsq]
    have hA2 : ‖A‖ ^ 2 = if s ≤ k then ‖solPoly k s ψ‖ ^ 2 else 0 := by dsimp only [A]; split_ifs <;> simp
    have hB2 : ‖B‖ ^ 2 = if 1 ≤ s then ‖solPoly k (s - 1) ψ‖ ^ 2 else 0 := by
      dsimp only [B]
      by_cases hs1 : 1 ≤ s
      · rw [ite_eq_left hs1, ite_eq_left hs1, norm_mul, norm_mul, norm_ePhase, mul_one, Complex.norm_real]
        have hsgn : |if b = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
        rw [Real.norm_eq_abs, hsgn, one_mul]
      · rw [ite_eq_right hs1, ite_eq_right hs1, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hcross : 2 * (star A * B).re =
        if s ≤ k ∧ 1 ≤ s then
          2 * (if b = 0 then (1 : ℝ) else -1) *
            (star (solPoly k s ψ) * (ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ)).re
        else 0 := by
      dsimp only [A, B]
      by_cases h1 : s ≤ k <;> by_cases h2 : 1 ≤ s
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hrew : star (solPoly k s ψ) *
            (((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) * ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ) =
            ((if b = 0 then (1 : ℝ) else -1 : ℝ) : ℂ) *
              (star (solPoly k s ψ) * (ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ)) := by ring
        rw [hrew, Complex.re_ofReal_mul]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hA2, hB2, hcross]
  have hsum1 : ∑ s ∈ Finset.range (k + 2), (if s ≤ k then ‖solPoly k s ψ‖ ^ 2 else 0) = fSpine k ψ := by
    rw [Finset.sum_range_succ, ite_eq_right (by omega : ¬ k + 1 ≤ k), add_zero]
    exact Finset.sum_congr rfl fun s hs => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
  have hsum2 : ∑ s ∈ Finset.range (k + 2), (if 1 ≤ s then ‖solPoly k (s - 1) ψ‖ ^ 2 else 0) = fSpine k ψ := by
    rw [Finset.sum_range_succ', ite_eq_right (by decide : ¬ 1 ≤ 0), add_zero]
    exact Finset.sum_congr rfl fun s _ => by simp
  have hsum3 : ∑ s ∈ Finset.range (k + 2),
      (if s ≤ k ∧ 1 ≤ s then
        2 * (if b = 0 then (1 : ℝ) else -1) *
          (star (solPoly k s ψ) * (ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ)).re
       else 0) =
      2 * (if b = 0 then (1 : ℝ) else -1) *
        ∑ s ∈ Finset.range k, (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re := by
    rw [Finset.sum_range_succ', ite_eq_right (by omega : ¬ (0 ≤ k ∧ 1 ≤ 0)), add_zero,
      Finset.sum_range_succ, ite_eq_right (by omega : ¬ (k + 1 ≤ k ∧ 1 ≤ k + 1)), add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt : s < k := Finset.mem_range.mp hs
    rw [ite_eq_left (by omega : s + 1 ≤ k ∧ 1 ≤ s + 1)]; simp
  have hsum_lhs : fSpine (k + 1) ((ψ + (b : ℝ)) / 2) =
      (1 / 2 : ℝ) * (fSpine k ψ + fSpine k ψ +
        2 * (if b = 0 then (1 : ℝ) else -1) *
          ∑ s ∈ Finset.range k, (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re) := by
    let f1 : ℕ → ℝ := fun s => if s ≤ k then ‖solPoly k s ψ‖ ^ 2 else 0
    let f2 : ℕ → ℝ := fun s => if 1 ≤ s then ‖solPoly k (s - 1) ψ‖ ^ 2 else 0
    let f3 : ℕ → ℝ := fun s => if s ≤ k ∧ 1 ≤ s then
        2 * (if b = 0 then (1 : ℝ) else -1) *
          (star (solPoly k s ψ) * (ePhase (-(3 : ℝ) ^ (s - 1) * ψ / 2) * solPoly k (s - 1) ψ)).re
      else 0
    have hstep : ∑ s ∈ Finset.range (k + 2), ‖solPoly (k + 1) s ((ψ + (b : ℝ)) / 2)‖ ^ 2 =
        ∑ s ∈ Finset.range (k + 2), (1 / 2 : ℝ) * (f1 s + f2 s + f3 s) :=
      Finset.sum_congr rfl fun s hs => hterm s hs
    calc fSpine (k + 1) ((ψ + (b : ℝ)) / 2)
        = ∑ s ∈ Finset.range (k + 2), (1 / 2 : ℝ) * (f1 s + f2 s + f3 s) := hstep
      _ = (1 / 2 : ℝ) * ((∑ s ∈ Finset.range (k + 2), f1 s) + (∑ s ∈ Finset.range (k + 2), f2 s) +
            (∑ s ∈ Finset.range (k + 2), f3 s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = _ := by rw [hsum1, hsum2, hsum3]
  rw [hsum_lhs]
  by_cases hf : fSpine k ψ = 0
  · have hall0 : ∀ s ∈ Finset.range (k + 1), solPoly k s ψ = 0 := by
      intro s hs
      have hle : ‖solPoly k s ψ‖ ^ 2 ≤ ∑ t ∈ Finset.range (k + 1), ‖solPoly k t ψ‖ ^ 2 :=
        Finset.single_le_sum (f := fun t => ‖solPoly k t ψ‖ ^ 2) (fun _ _ => sq_nonneg _) hs
      have hle' : ‖solPoly k s ψ‖ ^ 2 ≤ fSpine k ψ := hle
      have hsq0 : ‖solPoly k s ψ‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hcross0 : ∑ s ∈ Finset.range k,
        (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re = 0 :=
      Finset.sum_eq_zero fun s hs => by
        rw [hall0 s (Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))]; simp
    rw [hf, hcross0]; simp
  · set F : ℝ := fSpine k ψ
    set C : ℝ := ∑ s ∈ Finset.range k, (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re
    set sgn : ℝ := if b = 0 then (1 : ℝ) else -1
    have hOv : spineOverlap k ψ = C / F := by unfold spineOverlap; exact ite_eq_right hf
    rw [hOv]
    change (1 / 2 : ℝ) * (F + F + 2 * sgn * C) = F * (1 + sgn * (C / F))
    field_simp [hf]; ring

/-- **4-Line Pointwise Discrete Heisenberg Lower Bound (`Wave 276D Lemma 1.1(1)`):**
for every `k : ℕ` and every `ψ : ℝ`, `1 / (8 * V_k(ψ) + 2) ≤ 1 - |r_k(ψ)|`! -/
private theorem discrete_heisenberg_bound (k : ℕ) (ψ : ℝ) :
    1 / (8 * spineVar k ψ + 2) ≤ 1 - |spineOverlap k ψ| := by
  by_cases hf : fSpine k ψ = 0
  · unfold spineVar spineOverlap; rw [ite_eq_left hf, ite_eq_left hf]; norm_num
  · have hf_pos : 0 < fSpine k ψ := lt_of_le_of_ne (fSpine_nonneg k ψ) (Ne.symm hf)
    let a : ℤ → ℝ := fun s =>
      if 0 ≤ s ∧ s ≤ k then ‖solPoly k s.toNat ψ‖ / Real.sqrt (fSpine k ψ) else 0
    have ha_nn : ∀ s : ℤ, 0 ≤ a s := fun s => by dsimp only [a]; split_ifs <;> positivity
    have ha_sq_sum : ∑ t ∈ Finset.range (k + 1), (a (t : ℤ)) ^ 2 = 1 := by
      have hrew : ∀ t ∈ Finset.range (k + 1), (a (t : ℤ)) ^ 2 = ‖solPoly k t ψ‖ ^ 2 / fSpine k ψ := fun t ht => by
        have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        dsimp only [a]
        rw [ite_eq_left (⟨Int.natCast_nonneg t, by exact_mod_cast ht_le⟩ : (0 : ℤ) ≤ t ∧ (t : ℤ) ≤ k),
          Int.toNat_natCast, div_pow, Real.sq_sqrt hf_pos.le]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
      exact div_self hf_pos.ne'
    have hoverlap_le : |spineOverlap k ψ| ≤ ∑ s ∈ Finset.range k, a ((s + 1 : ℕ) : ℤ) * a (s : ℤ) := by
      unfold spineOverlap; rw [ite_eq_right hf, abs_div, abs_of_pos hf_pos]
      rw [div_le_iff₀ hf_pos, Finset.sum_mul]
      calc |∑ s ∈ Finset.range k, (star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re|
          ≤ ∑ s ∈ Finset.range k, |(star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.range k, ‖solPoly k (s + 1) ψ‖ * ‖solPoly k s ψ‖ := by
            refine Finset.sum_le_sum fun s _ => ?_
            calc |(star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)).re|
                ≤ ‖star (solPoly k (s + 1) ψ) * (ePhase (-(3 : ℝ) ^ s * ψ / 2) * solPoly k s ψ)‖ := Complex.abs_re_le_norm _
              _ = ‖solPoly k (s + 1) ψ‖ * ‖solPoly k s ψ‖ := by
                  rw [norm_mul, norm_mul, norm_star, norm_ePhase, one_mul]
        _ = ∑ s ∈ Finset.range k, a ((s + 1 : ℕ) : ℤ) * a (s : ℤ) * fSpine k ψ := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_lt : s < k := Finset.mem_range.mp hs
            dsimp only [a]
            rw [ite_eq_left (⟨Int.natCast_nonneg (s + 1), by exact_mod_cast hs_lt⟩ : (0 : ℤ) ≤ (s + 1 : ℕ) ∧ ((s + 1 : ℕ) : ℤ) ≤ k),
              ite_eq_left (⟨Int.natCast_nonneg s, by exact_mod_cast hs_lt.le⟩ : (0 : ℤ) ≤ s ∧ (s : ℤ) ≤ k),
              Int.toNat_natCast, Int.toNat_natCast]
            have hsq : Real.sqrt (fSpine k ψ) * Real.sqrt (fSpine k ψ) = fSpine k ψ := Real.mul_self_sqrt hf_pos.le
            have hne : Real.sqrt (fSpine k ψ) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
            field_simp [hne]; rw [sq, hsq]
    -- Define `D := ∑_{s ∈ Icc (-1) k} (a(s + 1) - a(s))^2` and show `D ≤ 2 * (1 - |spineOverlap k ψ|)`.
    set I : Finset ℤ := Finset.Icc (-1 : ℤ) (k : ℤ)
    set D : ℝ := ∑ s ∈ I, (a (s + 1) - a s) ^ 2
    have ha_neg1 : a (-1) = 0 := by dsimp only [a]; rw [ite_eq_right (by omega)]
    have ha_k1 : a ((k : ℤ) + 1) = 0 := by dsimp only [a]; rw [ite_eq_right (by omega)]
    have hsum_a_I : ∑ s ∈ I, (a s) ^ 2 = 1 := by
      have h1 : I = insert (-1 : ℤ) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
        ext z; simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hz : z = -1
          · exact Or.inl hz
          · exact Or.inr ⟨z.toNat, by omega, by omega⟩
        · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), ha_neg1, zero_pow (by decide : 2 ≠ 0), zero_add, Finset.sum_map]
      exact ha_sq_sum
    have hsum_as1_I : ∑ s ∈ I, (a (s + 1)) ^ 2 = 1 := by
      have h1 : ∑ s ∈ I, (a (s + 1)) ^ 2 = ∑ t ∈ Finset.Icc (0 : ℤ) ((k : ℤ) + 1), (a t) ^ 2 := by
        refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
        · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro s₁ _ s₂ _ h; omega
        · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [h1]
      have h2 : Finset.Icc (0 : ℤ) ((k : ℤ) + 1) = insert ((k : ℤ) + 1) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hz : z = (k : ℤ) + 1
          · exact Or.inl hz
          · exact Or.inr ⟨z.toNat, by omega, by omega⟩
        · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
      rw [h2, Finset.sum_insert (by simp; omega), ha_k1, zero_pow (by decide : 2 ≠ 0), zero_add, Finset.sum_map]
      exact ha_sq_sum
    have hsum_cross_I : ∑ s ∈ I, a (s + 1) * a s = ∑ s ∈ Finset.range k, a ((s + 1 : ℕ) : ℤ) * a (s : ℤ) := by
      have h1 : I = insert (-1 : ℤ) (insert (k : ℤ) ((Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩)) := by
        ext z; simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hz1 : z = -1
          · exact Or.inl hz1
          · by_cases hzk : z = k
            · exact Or.inr (Or.inl hzk)
            · exact Or.inr (Or.inr ⟨z.toNat, by omega, by omega⟩)
        · rintro (rfl | rfl | ⟨n, hn, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ha_neg1, ha_k1,
        mul_zero, zero_mul, zero_add, zero_add, Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => by simp [Nat.cast_add]
    have hD_le : D ≤ 2 * (1 - |spineOverlap k ψ|) := by
      have hD_eq : D = 2 - 2 * ∑ s ∈ I, a (s + 1) * a s := by
        dsimp only [D]
        have hpt : ∀ s : ℤ, (a (s + 1) - a s) ^ 2 = (a (s + 1)) ^ 2 + (a s) ^ 2 - 2 * (a (s + 1) * a s) := fun s => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_as1_I, hsum_a_I]; ring
      rw [hD_eq, hsum_cross_I]; linarith
    -- Telescoping identity: `∑_{s ∈ I} (s + 1/2 - μ) * (a(s+1)^2 - a(s)^2) = -1`!
    set μ := spineMean k ψ
    have htele : ∑ s ∈ I, ((s : ℝ) + 1 / 2 - μ) * ((a (s + 1)) ^ 2 - (a s) ^ 2) = -1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hshift : ∑ s ∈ I, ((s : ℝ) + 1 / 2 - μ) * (a (s + 1)) ^ 2 =
          ∑ t ∈ Finset.range (k + 1), ((t : ℝ) - 1 / 2 - μ) * (a (t : ℤ)) ^ 2 := by
        have h1 : ∑ s ∈ I, ((s : ℝ) + 1 / 2 - μ) * (a (s + 1)) ^ 2 =
            ∑ t ∈ Finset.Icc (0 : ℤ) ((k : ℤ) + 1), ((t : ℝ) - 1 / 2 - μ) * (a t) ^ 2 := by
          refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
          · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro s₁ _ s₂ _ h; omega
          · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s _; push_cast; ring
        rw [h1]
        have h2 : Finset.Icc (0 : ℤ) ((k : ℤ) + 1) = insert ((k : ℤ) + 1) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hz : z = (k : ℤ) + 1
            · exact Or.inl hz
            · exact Or.inr ⟨z.toNat, by omega, by omega⟩
          · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
        rw [h2, Finset.sum_insert (by simp; omega), ha_k1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => by simp
      have hsecond : ∑ s ∈ I, ((s : ℝ) + 1 / 2 - μ) * (a s) ^ 2 =
          ∑ t ∈ Finset.range (k + 1), ((t : ℝ) + 1 / 2 - μ) * (a (t : ℤ)) ^ 2 := by
        have h1 : I = insert (-1 : ℤ) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
          ext z; simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hz : z = -1
            · exact Or.inl hz
            · exact Or.inr ⟨z.toNat, by omega, by omega⟩
          · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
        rw [h1, Finset.sum_insert (by simp), ha_neg1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => by simp
      rw [hshift, hsecond, ← Finset.sum_sub_distrib]
      have hpt : ∀ t ∈ Finset.range (k + 1),
          ((t : ℝ) - 1 / 2 - μ) * (a (t : ℤ)) ^ 2 - ((t : ℝ) + 1 / 2 - μ) * (a (t : ℤ)) ^ 2 = -(a (t : ℤ)) ^ 2 :=
        fun t _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, ha_sq_sum]
    -- Cauchy–Schwarz gives `1 ≤ D * (4 * spineVar k ψ + 1)`.
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun s => a (s + 1) - a s)
      (fun s => ((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s))
    have hcs_lhs : (∑ s ∈ I, (a (s + 1) - a s) * (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s))) ^ 2 = 1 := by
      have hrew : ∑ s ∈ I, (a (s + 1) - a s) * (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s)) = -1 := by
        rw [← htele]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hrew]; norm_num
    have hsecond_le : ∑ s ∈ I, (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s)) ^ 2 ≤ 4 * spineVar k ψ + 1 := by
      have hpt : ∀ s ∈ I, (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s)) ^ 2 ≤
          2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a (s + 1)) ^ 2 + 2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a s) ^ 2 := by
        intro s _
        have hsq : (a (s + 1) + a s) ^ 2 ≤ 2 * (a (s + 1)) ^ 2 + 2 * (a s) ^ 2 := by nlinarith [sq_nonneg (a (s + 1) - a s)]
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((s : ℝ) + 1 / 2 - μ))
        linarith [show (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s)) ^ 2 = ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a (s + 1) + a s) ^ 2 by ring]
      have h1 : ∑ s ∈ I, 2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a (s + 1)) ^ 2 =
          ∑ t ∈ Finset.range (k + 1), 2 * ((t : ℝ) - 1 / 2 - μ) ^ 2 * (a (t : ℤ)) ^ 2 := by
        have hs1 : ∑ s ∈ I, 2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a (s + 1)) ^ 2 =
            ∑ t ∈ Finset.Icc (0 : ℤ) ((k : ℤ) + 1), 2 * ((t : ℝ) - 1 / 2 - μ) ^ 2 * (a t) ^ 2 := by
          refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
          · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro s₁ _ s₂ _ h; omega
          · intro t ht; rcases Finset.mem_Icc.mp ht with ⟨h1, h2⟩; exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s _; push_cast; ring
        rw [hs1]
        have h2 : Finset.Icc (0 : ℤ) ((k : ℤ) + 1) = insert ((k : ℤ) + 1) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hz : z = (k : ℤ) + 1
            · exact Or.inl hz
            · exact Or.inr ⟨z.toNat, by omega, by omega⟩
          · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
        rw [h2, Finset.sum_insert (by simp; omega), ha_k1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => by simp
      have h2 : ∑ s ∈ I, 2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a s) ^ 2 =
          ∑ t ∈ Finset.range (k + 1), 2 * ((t : ℝ) + 1 / 2 - μ) ^ 2 * (a (t : ℤ)) ^ 2 := by
        have hs2 : I = insert (-1 : ℤ) ((Finset.range (k + 1)).map ⟨Nat.cast, Nat.cast_injective⟩) := by
          ext z; simp only [I, Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hz : z = -1
            · exact Or.inl hz
            · exact Or.inr ⟨z.toNat, by omega, by omega⟩
          · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
        rw [hs2, Finset.sum_insert (by simp), ha_neg1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => by simp
      have hvar_eq : ∑ t ∈ Finset.range (k + 1), ((t : ℝ) - μ) ^ 2 * (a (t : ℤ)) ^ 2 = spineVar k ψ := by
        unfold spineVar; rw [ite_eq_right hf, Finset.sum_div]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        dsimp only [a, μ]
        rw [ite_eq_left (⟨Int.natCast_nonneg t, by exact_mod_cast ht_le⟩ : (0 : ℤ) ≤ t ∧ (t : ℤ) ≤ k),
          Int.toNat_natCast, div_pow, Real.sq_sqrt hf_pos.le]; ring
      calc ∑ s ∈ I, (((s : ℝ) + 1 / 2 - μ) * (a (s + 1) + a s)) ^ 2
          ≤ ∑ s ∈ I, (2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a (s + 1)) ^ 2 + 2 * ((s : ℝ) + 1 / 2 - μ) ^ 2 * (a s) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (∑ t ∈ Finset.range (k + 1), 2 * ((t : ℝ) - 1 / 2 - μ) ^ 2 * (a (t : ℤ)) ^ 2) +
            (∑ t ∈ Finset.range (k + 1), 2 * ((t : ℝ) + 1 / 2 - μ) ^ 2 * (a (t : ℤ)) ^ 2) := by
              rw [Finset.sum_add_distrib, h1, h2]
        _ = 4 * (∑ t ∈ Finset.range (k + 1), ((t : ℝ) - μ) ^ 2 * (a (t : ℤ)) ^ 2) +
            ∑ t ∈ Finset.range (k + 1), (a (t : ℤ)) ^ 2 := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = 4 * spineVar k ψ + 1 := by rw [hvar_eq, ha_sq_sum]
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1_le : 1 ≤ D * (4 * spineVar k ψ + 1) := by
      rw [hcs_lhs] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hsecond_le hD_nn)
    have hV_nn := spineVar_nonneg k ψ
    have h1_le2 : 1 ≤ (1 - |spineOverlap k ψ|) * (8 * spineVar k ψ + 2) := by
      have := mul_le_mul_of_nonneg_right hD_le (show 0 ≤ 4 * spineVar k ψ + 1 by linarith)
      linarith
    exact (div_le_iff₀ (by linarith : 0 < 8 * spineVar k ψ + 2)).mpr h1_le2

/-- Closed-form exponential-supermartingale exponent parameter `D(L, B)` (`Wave 278B Theorem 1A`). -/
noncomputable def hb1ParamD (L : ℕ) (B : ℝ) : ℝ :=
  (Nat.floor (8 * B / Real.log (L : ℝ)) : ℝ) + 1 +
    2 * Real.sqrt 2 * (1 - Real.exp (-1)) * B * (L : ℝ) ^ (-(1 / 8 : ℝ))

private noncomputable def spPsi (ψ₀ : ℝ) (k r : ℕ) : ℝ :=
  (ψ₀ + ((r % 2 ^ k : ℕ) : ℝ)) / (2 ^ k : ℝ)

private def spBit (k r : ℕ) : ℕ := (r / 2 ^ k) % 2

private noncomputable def spPTrans (ψ₀ : ℝ) (k r : ℕ) : ℝ :=
  (1 + (if spBit k r = 0 then (1 : ℝ) else -1) * spineOverlap k (spPsi ψ₀ k r)) / 2

private noncomputable def spDelta (ψ₀ : ℝ) (k r : ℕ) : ℝ :=
  1 - |spineOverlap k (spPsi ψ₀ k r)|

private noncomputable def spPEsc (ψ₀ : ℝ) (k r : ℕ) : ℝ := spDelta ψ₀ k r / 2

private def spIsEsc (ψ₀ : ℝ) (k r : ℕ) : Prop :=
  (0 ≤ spineOverlap k (spPsi ψ₀ k r) ∧ spBit k r = 1) ∨
    (spineOverlap k (spPsi ψ₀ k r) < 0 ∧ spBit k r = 0)

private noncomputable def spEps (k : ℕ) : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ))

private def spIsTight (ψ₀ : ℝ) (k r : ℕ) : Prop := spDelta ψ₀ k r < spEps k

private noncomputable def spNEsc (ψ₀ : ℝ) (k₀ k r : ℕ) : ℕ :=
  ((Finset.Ico k₀ k).filter (fun j => spIsTight ψ₀ j r ∧ spIsEsc ψ₀ j r)).card

private noncomputable def spMartFactor (ψ₀ : ℝ) (k₀ K_max j r : ℕ) : ℝ :=
  if spNEsc ψ₀ k₀ j r ≤ K_max ∧ spIsTight ψ₀ j r then
    Real.exp ((1 - Real.exp (-1)) * spPEsc ψ₀ j r - (if spIsEsc ψ₀ j r then (1 : ℝ) else 0))
  else 1

private noncomputable def spMart (ψ₀ : ℝ) (k₀ K_max k r : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico k₀ k, spMartFactor ψ₀ k₀ K_max j r

private theorem spPsi_succ (ψ₀ : ℝ) (k r : ℕ) :
    spPsi ψ₀ (k + 1) r = (spPsi ψ₀ k r + (spBit k r : ℝ)) / 2 := by
  unfold spPsi spBit
  have hmod : r % 2 ^ (k + 1) = r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2) := by
    have h1 := Nat.div_add_mod (r / 2 ^ k) 2
    have h2 := Nat.div_add_mod r (2 ^ k)
    have h3 : r % 2 ^ (k + 1) = r % (2 ^ k * 2) := by rw [pow_succ]
    rw [h3]
    have h4 : r = 2 ^ k * (2 * (r / 2 ^ k / 2) + (r / 2 ^ k) % 2) + r % 2 ^ k := by
      rw [← h1] at h2; exact h2.symm
    have hbit : (r / 2 ^ k) % 2 ≤ 1 := by omega
    have hrm : r % 2 ^ k < 2 ^ k := Nat.mod_lt r (by positivity)
    have hlt : r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2) < 2 ^ k * 2 := by
      calc r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2)
          ≤ r % 2 ^ k + 2 ^ k * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbit) _
        _ < 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ k * 2 := by ring
    conv_lhs => rw [h4]
    have hrew : 2 ^ k * (2 * (r / 2 ^ k / 2) + (r / 2 ^ k) % 2) + r % 2 ^ k =
        (2 ^ k * 2) * (r / 2 ^ k / 2) + (r % 2 ^ k + 2 ^ k * ((r / 2 ^ k) % 2)) := by ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod, pow_succ]; push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]; ring

private theorem spF_step (ψ₀ : ℝ) (k r : ℕ) :
    fSpine (k + 1) (spPsi ψ₀ (k + 1) r) = 2 * spPTrans ψ₀ k r * fSpine k (spPsi ψ₀ k r) := by
  have hb : spBit k r = 0 ∨ spBit k r = 1 := by unfold spBit; omega
  rw [spPsi_succ ψ₀ k r, fSpine_step_identity k (spPsi ψ₀ k r) (spBit k r) hb]
  unfold spPTrans; ring

private theorem spF_prod (ψ₀ : ℝ) (k r : ℕ) :
    fSpine k (spPsi ψ₀ k r) = (2 : ℝ) ^ k * ∏ j ∈ Finset.range k, spPTrans ψ₀ j r := by
  induction k with
  | zero =>
    have h0 : fSpine 0 (spPsi ψ₀ 0 r) = 1 := by
      unfold fSpine solPoly; simp [Finset.powersetCard_zero, subsetWordNum, ePhase_zero]
    simp [h0]
  | succ k ih =>
    rw [spF_step ψ₀ k r, ih, Finset.prod_range_succ, pow_succ]; ring

private theorem spMarg (ψ₀ : ℝ) (n k : ℕ) (hkn : k ≤ n) (G : ℕ → ℝ)
    (hG : ∀ r, G r = G (r % 2 ^ k)) :
    (2 : ℝ) ^ (-(n : ℤ)) * ∑ r ∈ Finset.range (2 ^ n), fSpine n (spPsi ψ₀ n r) * G r =
    (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), fSpine k (spPsi ψ₀ k r) * G r := by
  induction n with
  | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn; rw [hk0]
  | succ n ih =>
    by_cases hkeq : k = n + 1
    · rw [hkeq]
    · have hkle : k ≤ n := by omega
      have hstep :
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * ∑ r ∈ Finset.range (2 ^ (n + 1)), fSpine (n + 1) (spPsi ψ₀ (n + 1) r) * G r =
          (2 : ℝ) ^ (-(n : ℤ)) * ∑ r ∈ Finset.range (2 ^ n), fSpine n (spPsi ψ₀ n r) * G r := by
        have hsplit_r : ∑ r ∈ Finset.range (2 ^ (n + 1)), fSpine (n + 1) (spPsi ψ₀ (n + 1) r) * G r =
            ∑ r ∈ Finset.range (2 ^ n),
              (fSpine (n + 1) (spPsi ψ₀ (n + 1) r) * G r +
               fSpine (n + 1) (spPsi ψ₀ (n + 1) (r + 2 ^ n)) * G (r + 2 ^ n)) := by
          rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ n) r]
        rw [hsplit_r]
        have hpair : ∀ r ∈ Finset.range (2 ^ n),
            fSpine (n + 1) (spPsi ψ₀ (n + 1) r) * G r +
            fSpine (n + 1) (spPsi ψ₀ (n + 1) (r + 2 ^ n)) * G (r + 2 ^ n) =
            2 * (fSpine n (spPsi ψ₀ n r) * G r) := by
          intro r hr
          have hr_lt : r < 2 ^ n := Finset.mem_range.mp hr
          have hG_eq : G (r + 2 ^ n) = G r := by
            rw [hG (r + 2 ^ n), hG r]
            rcases Nat.pow_dvd_pow 2 hkle with ⟨q, hq⟩
            rw [hq, Nat.add_mul_mod_self_left]
          have hpsi_eq : spPsi ψ₀ n (r + 2 ^ n) = spPsi ψ₀ n r := by unfold spPsi; rw [Nat.add_mod_right]
          have hb0 : spBit n r = 0 := by unfold spBit; rw [Nat.div_eq_of_lt hr_lt]
          have hb1 : spBit n (r + 2 ^ n) = 1 := by unfold spBit; rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hr_lt]
          rw [hG_eq, spF_step ψ₀ n r, spF_step ψ₀ n (r + 2 ^ n), hpsi_eq]
          unfold spPTrans; rw [hpsi_eq, hb0, hb1]; norm_num; ring
        rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
        have h2pow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(n : ℤ)) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
        rw [← mul_assoc, h2pow]
      rw [hstep]; exact ih hkle

private theorem spMart_nonneg (ψ₀ : ℝ) (k₀ K_max k r : ℕ) : 0 ≤ spMart ψ₀ k₀ K_max k r := by
  unfold spMart; refine Finset.prod_nonneg fun j _ => ?_
  unfold spMartFactor; split_ifs <;> positivity

private theorem spMart_expect_le_one (ψ₀ : ℝ) (k₀ K_max k : ℕ) (hk0 : k₀ ≤ k) :
    (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), fSpine k (spPsi ψ₀ k r) * spMart ψ₀ k₀ K_max k r ≤ 1 := by
  induction k, hk0 using Nat.le_induction with
  | base =>
    have hM1 : ∀ r, spMart ψ₀ k₀ K_max k₀ r = 1 := fun r => by unfold spMart; simp
    simp_rw [hM1]
    have hrew : ∀ r ∈ Finset.range (2 ^ k₀), fSpine k₀ (spPsi ψ₀ k₀ r) * 1 = fSpine k₀ ((ψ₀ + (r : ℝ)) / (2 ^ k₀ : ℝ)) * 1 :=
      fun r hr => by unfold spPsi; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [Finset.sum_congr rfl hrew]
    exact le_of_eq (theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf k₀ ψ₀).2.1
  | succ k hk0 ih =>
    have hsplit_r : ∑ r ∈ Finset.range (2 ^ (k + 1)), fSpine (k + 1) (spPsi ψ₀ (k + 1) r) * spMart ψ₀ k₀ K_max (k + 1) r =
        ∑ r ∈ Finset.range (2 ^ k),
          (fSpine (k + 1) (spPsi ψ₀ (k + 1) r) * spMart ψ₀ k₀ K_max (k + 1) r +
           fSpine (k + 1) (spPsi ψ₀ (k + 1) (r + 2 ^ k)) * spMart ψ₀ k₀ K_max (k + 1) (r + 2 ^ k)) := by
      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [add_comm (2 ^ k) r]
    rw [hsplit_r]
    have hpair_le : ∀ r ∈ Finset.range (2 ^ k),
        fSpine (k + 1) (spPsi ψ₀ (k + 1) r) * spMart ψ₀ k₀ K_max (k + 1) r +
        fSpine (k + 1) (spPsi ψ₀ (k + 1) (r + 2 ^ k)) * spMart ψ₀ k₀ K_max (k + 1) (r + 2 ^ k) ≤
        2 * (fSpine k (spPsi ψ₀ k r) * spMart ψ₀ k₀ K_max k r) := by
      intro r hr
      have hr_lt : r < 2 ^ k := Finset.mem_range.mp hr
      have hmod_lt : ∀ j ≤ k, (r + 2 ^ k) % 2 ^ j = r % 2 ^ j := fun j hjk => by
        rcases Nat.pow_dvd_pow 2 hjk with ⟨q, hq⟩; rw [hq, Nat.add_mul_mod_self_left]
      have hbit_lt : ∀ j < k, spBit j (r + 2 ^ k) = spBit j r := fun j hjk => by
        unfold spBit
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk.le]
        have h2dvd : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
        rcases h2dvd with ⟨q, hq⟩; rw [hq, Nat.add_mul_mod_self_left]
      have hpsi_lt : ∀ j ≤ k, spPsi ψ₀ j (r + 2 ^ k) = spPsi ψ₀ j r := fun j hjk => by
        unfold spPsi; rw [hmod_lt j hjk]
      have hN_eq : ∀ j ≤ k, spNEsc ψ₀ k₀ j (r + 2 ^ k) = spNEsc ψ₀ k₀ j r := fun j hjk => by
        unfold spNEsc
        exact congrArg Finset.card (Finset.filter_congr fun i hi => by
          have hik : i < k := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hjk
          have hψi := hpsi_lt i hik.le
          have hbi := hbit_lt i hik
          exact and_congr (by unfold spIsTight spDelta; rw [hψi]) (by unfold spIsEsc; rw [hψi, hbi]))
      have hM_eq : spMart ψ₀ k₀ K_max k (r + 2 ^ k) = spMart ψ₀ k₀ K_max k r := by
        unfold spMart; refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hψj := hpsi_lt j hjk.le
        have hbj := hbit_lt j hjk
        have hNj := hN_eq j hjk.le
        have hT_eq : spIsTight ψ₀ j (r + 2 ^ k) ↔ spIsTight ψ₀ j r := by unfold spIsTight spDelta; rw [hψj]
        have hE_eq : spIsEsc ψ₀ j (r + 2 ^ k) ↔ spIsEsc ψ₀ j r := by unfold spIsEsc; rw [hψj, hbj]
        have hP_eq : spPEsc ψ₀ j (r + 2 ^ k) = spPEsc ψ₀ j r := by unfold spPEsc spDelta; rw [hψj]
        unfold spMartFactor
        by_cases hst : spNEsc ψ₀ k₀ j r ≤ K_max ∧ spIsTight ψ₀ j r
        · have hst' : spNEsc ψ₀ k₀ j (r + 2 ^ k) ≤ K_max ∧ spIsTight ψ₀ j (r + 2 ^ k) :=
            ⟨hNj.symm ▸ hst.1, hT_eq.mpr hst.2⟩
          rw [ite_eq_left hst', ite_eq_left hst, hP_eq]
          by_cases he : spIsEsc ψ₀ j r
          · have he' : spIsEsc ψ₀ j (r + 2 ^ k) := hE_eq.mpr he
            rw [ite_eq_left he', ite_eq_left he]
          · have he' : ¬ spIsEsc ψ₀ j (r + 2 ^ k) := fun h => he (hE_eq.mp h)
            rw [ite_eq_right he', ite_eq_right he]
        · have hst' : ¬ (spNEsc ψ₀ k₀ j (r + 2 ^ k) ≤ K_max ∧ spIsTight ψ₀ j (r + 2 ^ k)) :=
            fun h => hst ⟨hNj ▸ h.1, hT_eq.mp h.2⟩
          rw [ite_eq_right hst', ite_eq_right hst]
      have hM_succ : ∀ x : ℕ, spMart ψ₀ k₀ K_max (k + 1) x =
          spMart ψ₀ k₀ K_max k x * spMartFactor ψ₀ k₀ K_max k x := fun x => by
        unfold spMart; rw [Finset.prod_Ico_succ_top hk0]
      rw [hM_succ r, hM_succ (r + 2 ^ k), hM_eq, spF_step ψ₀ k r, spF_step ψ₀ k (r + 2 ^ k), hpsi_lt k le_rfl]
      have hrew :
          2 * spPTrans ψ₀ k r * fSpine k (spPsi ψ₀ k r) * (spMart ψ₀ k₀ K_max k r * spMartFactor ψ₀ k₀ K_max k r) +
          2 * spPTrans ψ₀ k (r + 2 ^ k) * fSpine k (spPsi ψ₀ k r) * (spMart ψ₀ k₀ K_max k r * spMartFactor ψ₀ k₀ K_max k (r + 2 ^ k)) =
          2 * (fSpine k (spPsi ψ₀ k r) * spMart ψ₀ k₀ K_max k r) *
            (spPTrans ψ₀ k r * spMartFactor ψ₀ k₀ K_max k r +
             spPTrans ψ₀ k (r + 2 ^ k) * spMartFactor ψ₀ k₀ K_max k (r + 2 ^ k)) := by ring
      rw [hrew]
      suffices hexp1 :
          spPTrans ψ₀ k r * spMartFactor ψ₀ k₀ K_max k r +
          spPTrans ψ₀ k (r + 2 ^ k) * spMartFactor ψ₀ k₀ K_max k (r + 2 ^ k) ≤ 1 by
        have hmul := mul_le_mul_of_nonneg_left hexp1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            (mul_nonneg (fSpine_nonneg k (spPsi ψ₀ k r)) (spMart_nonneg ψ₀ k₀ K_max k r)))
        rwa [mul_one] at hmul
      have hb0 : spBit k r = 0 := by unfold spBit; rw [Nat.div_eq_of_lt hr_lt]
      have hb1 : spBit k (r + 2 ^ k) = 1 := by unfold spBit; rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hr_lt]
      set ov : ℝ := spineOverlap k (spPsi ψ₀ k r)
      have hp0 : spPTrans ψ₀ k r = (1 + ov) / 2 := by unfold spPTrans; rw [hb0]; simp [ov]
      have hp1 : spPTrans ψ₀ k (r + 2 ^ k) = (1 - ov) / 2 := by
        unfold spPTrans; rw [hpsi_lt k le_rfl, hb1]; simp [ov]; ring
      have hST_eq : (spNEsc ψ₀ k₀ k (r + 2 ^ k) ≤ K_max ∧ spIsTight ψ₀ k (r + 2 ^ k)) ↔
          (spNEsc ψ₀ k₀ k r ≤ K_max ∧ spIsTight ψ₀ k r) := by
        unfold spIsTight spDelta; rw [hN_eq k le_rfl, hpsi_lt k le_rfl]
      have hpesc_eq : spPEsc ψ₀ k (r + 2 ^ k) = spPEsc ψ₀ k r := by unfold spPEsc spDelta; rw [hpsi_lt k le_rfl]
      by_cases hST : spNEsc ψ₀ k₀ k r ≤ K_max ∧ spIsTight ψ₀ k r
      · have hq0 : spMartFactor ψ₀ k₀ K_max k r =
            Real.exp ((1 - Real.exp (-1)) * spPEsc ψ₀ k r - (if spIsEsc ψ₀ k r then (1 : ℝ) else 0)) := by
          unfold spMartFactor; exact ite_eq_left hST
        have hq1 : spMartFactor ψ₀ k₀ K_max k (r + 2 ^ k) =
            Real.exp ((1 - Real.exp (-1)) * spPEsc ψ₀ k r - (if spIsEsc ψ₀ k (r + 2 ^ k) then (1 : ℝ) else 0)) := by
          unfold spMartFactor; rw [ite_eq_left (hST_eq.mpr hST), hpesc_eq]
        rw [hq0, hq1, hp0, hp1]
        set c₁ : ℝ := 1 - Real.exp (-1)
        set pe : ℝ := spPEsc ψ₀ k r
        have hbernoulli :
            ((1 + ov) / 2) * Real.exp (c₁ * pe - (if spIsEsc ψ₀ k r then (1 : ℝ) else 0)) +
            ((1 - ov) / 2) * Real.exp (c₁ * pe - (if spIsEsc ψ₀ k (r + 2 ^ k) then (1 : ℝ) else 0)) =
            Real.exp (c₁ * pe) * (1 - c₁ * pe) := by
          by_cases hov : 0 ≤ ov
          · have he0 : ¬ spIsEsc ψ₀ k r := by
              unfold spIsEsc; rw [hb0]; change ¬ ((0 ≤ ov ∧ 0 = 1) ∨ (ov < 0 ∧ 0 = 0))
              rintro (⟨_, h⟩ | ⟨h, _⟩)
              · omega
              · linarith
            have he1 : spIsEsc ψ₀ k (r + 2 ^ k) := by unfold spIsEsc; rw [hpsi_lt k le_rfl, hb1]; exact Or.inl ⟨hov, rfl⟩
            have hpe : pe = (1 - ov) / 2 := by dsimp only [pe]; unfold spPEsc spDelta; change (1 - |ov|) / 2 = _; rw [abs_of_nonneg hov]
            rw [ite_eq_right he0, ite_eq_left he1, sub_zero, Real.exp_sub, hpe]
            dsimp only [c₁]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']; ring
          · push Not at hov
            have he0 : spIsEsc ψ₀ k r := by unfold spIsEsc; rw [hb0]; exact Or.inr ⟨hov, rfl⟩
            have he1 : ¬ spIsEsc ψ₀ k (r + 2 ^ k) := by
              unfold spIsEsc; rw [hpsi_lt k le_rfl, hb1]; change ¬ ((0 ≤ ov ∧ 1 = 1) ∨ (ov < 0 ∧ 1 = 0))
              rintro (⟨h, _⟩ | ⟨_, h⟩)
              · linarith
              · omega
            have hpe : pe = (1 + ov) / 2 := by dsimp only [pe]; unfold spPEsc spDelta; change (1 - |ov|) / 2 = _; rw [abs_of_neg hov]; ring
            rw [ite_eq_left he0, ite_eq_right he1, sub_zero, Real.exp_sub, hpe]
            dsimp only [c₁]; rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']; ring
        rw [hbernoulli]
        have h1x : 1 - c₁ * pe ≤ Real.exp (-(c₁ * pe)) := by linarith [Real.add_one_le_exp (-(c₁ * pe))]
        calc Real.exp (c₁ * pe) * (1 - c₁ * pe)
            ≤ Real.exp (c₁ * pe) * Real.exp (-(c₁ * pe)) := mul_le_mul_of_nonneg_left h1x (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      · have hq0 : spMartFactor ψ₀ k₀ K_max k r = 1 := by unfold spMartFactor; exact ite_eq_right hST
        have hq1 : spMartFactor ψ₀ k₀ K_max k (r + 2 ^ k) = 1 := by unfold spMartFactor; exact ite_eq_right (fun h => hST (hST_eq.mp h))
        rw [hq0, hq1, hp0, hp1]; linarith
    have h2pow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    calc (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
            (fSpine (k + 1) (spPsi ψ₀ (k + 1) r) * spMart ψ₀ k₀ K_max (k + 1) r +
             fSpine (k + 1) (spPsi ψ₀ (k + 1) (r + 2 ^ k)) * spMart ψ₀ k₀ K_max (k + 1) (r + 2 ^ k))
        ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), 2 * (fSpine k (spPsi ψ₀ k r) * spMart ψ₀ k₀ K_max k r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_le) (by positivity)
      _ = (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), fSpine k (spPsi ψ₀ k r) * spMart ψ₀ k₀ K_max k r := by
          rw [← Finset.mul_sum, ← mul_assoc, h2pow]
      _ ≤ 1 := ih

/-- **Pillar 2, Theorem 5 (`theorem_sol_unconditional_exp_supermartingale_hb1`).**
Complete unconditional 8-line exponential supermartingale closure of Pillar II `(H-B1*)`
(`Wave 276D Theorem 1A` upgraded to `Wave 278B Theorem 1A`, ZERO `(H-Var_alpha)`, ZERO `(H-Esc*)`!):
1. For EVERY `L ≥ 16`, EVERY `B > 0`, and EVERY deterministic `ψ₀ : ℝ`:
   `spineProb L ψ₀ (fun φ => 2^L * exp(-B) < fSpine L φ) ≤ 3 * exp(-((3/32) * c₁ * log L) / (D + √(D^2 + (3/16) * c₁ * log L)))`;
2. In particular, for EVERY fixed `A > 0` (`B = A * log L`), there exist `C₁ > 0` and `c₀ > 0`
   such that for ALL `L ≥ 16` and ALL `ψ₀ : ℝ`:
   `spineProb L ψ₀ (fun φ => 2^L * exp(-(A * log L)) < fSpine L φ) ≤ C₁ * exp(-c₀ * √(log L))`! -/
theorem theorem_sol_unconditional_exp_supermartingale_hb1 :
    (∀ (L : ℕ), 16 ≤ L → ∀ (B : ℝ), 0 < B → ∀ (ψ₀ : ℝ),
      spineProb L ψ₀ (fun φ => (2 : ℝ) ^ L * Real.exp (-B) < fSpine L φ) ≤
        3 * Real.exp (-((3 / 32 : ℝ) * (1 - Real.exp (-1)) * Real.log (L : ℝ)) /
          (hb1ParamD L B + Real.sqrt (hb1ParamD L B ^ 2 + (3 / 16 : ℝ) * (1 - Real.exp (-1)) * Real.log (L : ℝ))))) ∧
    (∀ (A : ℝ), 0 < A → ∃ C₁ c₀ : ℝ, 0 < C₁ ∧ 0 < c₀ ∧
      ∀ (L : ℕ), 16 ≤ L → ∀ (ψ₀ : ℝ),
        spineProb L ψ₀ (fun φ => (2 : ℝ) ^ L * Real.exp (-(A * Real.log (L : ℝ))) < fSpine L φ) ≤
          C₁ * Real.exp (-c₀ * Real.sqrt (Real.log (L : ℝ)))) := by
  have hmain : ∀ (L : ℕ), 16 ≤ L → ∀ (B : ℝ), 0 < B → ∀ (ψ₀ : ℝ),
      spineProb L ψ₀ (fun φ => (2 : ℝ) ^ L * Real.exp (-B) < fSpine L φ) ≤
        3 * Real.exp (-((3 / 32 : ℝ) * (1 - Real.exp (-1)) * Real.log (L : ℝ)) /
          (hb1ParamD L B + Real.sqrt (hb1ParamD L B ^ 2 + (3 / 16 : ℝ) * (1 - Real.exp (-1)) * Real.log (L : ℝ)))) := by
    intro L hL16 B hB ψ₀
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL16R : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
    set c₁ : ℝ := 1 - Real.exp (-1)
    have hc1_pos : 0 < c₁ := by
      have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      dsimp only [c₁]; linarith
    -- Set `k₀ = ⌊ L^(1/4) ⌋` (`2 ≤ k₀ ≤ L^(1/4) < L`).
    set k₀ : ℕ := Nat.floor ((L : ℝ) ^ (1 / 4 : ℝ))
    have hk0_ge2 : 2 ≤ k₀ := by
      have h16_4 : (2 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hL16R (by norm_num)
        have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      exact Nat.le_floor h16_4
    have hk0_le_rpow : (k₀ : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hk0_lt_L : k₀ < L := by
      have h1 : (L : ℝ) ^ (1 / 4 : ℝ) < (L : ℝ) := by
        calc (L : ℝ) ^ (1 / 4 : ℝ) < (L : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
          _ = (L : ℝ) := Real.rpow_one _
      exact_mod_cast (lt_of_le_of_lt hk0_le_rpow h1)
    have hk0_ge_half : (L : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (k₀ : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((L : ℝ) ^ (1 / 4 : ℝ))
      have h2k0 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk0_ge2
      have h2 : (2 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := le_trans h2k0 hk0_le_rpow
      linarith
    set c_min : ℝ := Real.log (2 / spEps k₀)
    have hcmin_gt : Real.log (L : ℝ) / 8 < c_min := by
      have hinv : 2 / spEps k₀ = 2 * Real.sqrt (k₀ : ℝ) := by
        unfold spEps; rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, div_inv_eq_mul]
      have h2sq : (L : ℝ) ^ (1 / 8 : ℝ) < 2 * Real.sqrt (k₀ : ℝ) := by
        have hsq : Real.sqrt ((L : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ Real.sqrt (k₀ : ℝ) := Real.sqrt_le_sqrt hk0_ge_half
        have h1 : Real.sqrt ((L : ℝ) ^ (1 / 4 : ℝ)) = (L : ℝ) ^ (1 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
        have h2 : Real.sqrt ((L : ℝ) ^ (1 / 4 : ℝ) / 2) = (L : ℝ) ^ (1 / 8 : ℝ) / Real.sqrt 2 := by
          rw [Real.sqrt_div (by positivity), h1]
        have hsq2_lt : Real.sqrt 2 < 2 := by
          have : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          rwa [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
        have hL8_pos : 0 < (L : ℝ) ^ (1 / 8 : ℝ) := by positivity
        have hdiv : (L : ℝ) ^ (1 / 8 : ℝ) < 2 * ((L : ℝ) ^ (1 / 8 : ℝ) / Real.sqrt 2) := by
          rw [← mul_div_assoc, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          nlinarith
        linarith
      dsimp only [c_min]; rw [hinv]
      have hlog := Real.log_lt_log (by positivity) h2sq
      rwa [Real.log_rpow hL_pos, show (1 / 8 : ℝ) * Real.log (L : ℝ) = Real.log (L : ℝ) / 8 by ring] at hlog
    have hcmin_pos : 0 < c_min := lt_trans (by positivity) hcmin_gt
    set K_max : ℕ := Nat.floor (B / c_min)
    have hKmax_le : (K_max : ℝ) ≤ (Nat.floor (8 * B / Real.log (L : ℝ)) : ℝ) := by
      have h1 : B / c_min ≤ 8 * B / Real.log (L : ℝ) := by
        rw [div_le_div_iff₀ hcmin_pos hlogL_pos]; nlinarith
      exact_mod_cast Nat.floor_mono h1
    -- Step A: Weighted harmonic average `U(r) := (1/H) ∑_{k ∈ Ico k₀ L} (16 V_k + k + 4) / k^2` has `𝔼[e^{U/16}] ≤ 2`!
    set H : ℝ := ∑ k ∈ Finset.Ico k₀ L, (1 : ℝ) / (k : ℝ)
    have hH_gt : (3 / 4 : ℝ) * Real.log (L : ℝ) ≤ H := by
      have htele : Real.log (L : ℝ) - Real.log (k₀ : ℝ) ≤ H := by
        have hstep : ∀ k ∈ Finset.Ico k₀ L, Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
          intro k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Ico.mp hk).1; omega)
          rw [← Real.log_div (by positivity) hk_pos.ne']
          have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']
          rw [h1]; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (k : ℝ) by positivity)]
        have hsum_tele : ∑ k ∈ Finset.Ico k₀ L, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
            Real.log (L : ℝ) - Real.log (k₀ : ℝ) := by
          have hgen : ∀ n : ℕ, k₀ ≤ n →
              ∑ k ∈ Finset.Ico k₀ n, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
              Real.log (n : ℝ) - Real.log (k₀ : ℝ) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring
          exact hgen L hk0_lt_L.le
        rw [← hsum_tele]; exact Finset.sum_le_sum hstep
      have hlogk0 : Real.log (k₀ : ℝ) ≤ (1 / 4 : ℝ) * Real.log (L : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast (show 0 < k₀ by omega)) hk0_le_rpow
        rwa [Real.log_rpow hL_pos] at h1
      linarith
    have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) hH_gt
    let X_step (k r : ℕ) : ℝ := 16 * spineVar k (spPsi ψ₀ k r) + (k : ℝ) + 4
    let U_avg (r : ℕ) : ℝ := (1 / H) * ∑ k ∈ Finset.Ico k₀ L, X_step k r / ((k : ℝ) ^ 2)
    have hEU_le : (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
        fSpine L (spPsi ψ₀ L r) * Real.exp (U_avg r / 16) ≤ 2 := by
      have hjensen_r : ∀ r : ℕ, Real.exp (U_avg r / 16) ≤
          ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) * Real.exp (X_step k r / (16 * (k : ℝ))) := by
        intro r
        have hsum_w : ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) = 1 := by
          have hrew : ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) = (1 / H) * ∑ k ∈ Finset.Ico k₀ L, (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hrew]; exact one_div_mul_cancel hH_pos.ne'
        have harg : U_avg r / 16 = ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) * (X_step k r / (16 * (k : ℝ))) := by
          dsimp only [U_avg]; rw [mul_div_right_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [harg]
        simpa only [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.Ico k₀ L)
          (w := fun k => 1 / (H * (k : ℝ))) (p := fun k => X_step k r / (16 * (k : ℝ)))
          (fun k hk => by
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Ico.mp hk).1; omega)
            exact div_nonneg zero_le_one (mul_nonneg hH_pos.le hkpos.le))
          hsum_w (fun _ _ => Set.mem_univ _)
      have hterm_k : ∀ k ∈ Finset.Ico k₀ L,
          (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
            fSpine L (spPsi ψ₀ L r) * Real.exp (X_step k r / (16 * (k : ℝ))) ≤
          Real.exp (3 / 16 : ℝ) * Real.sqrt 2 := by
        intro k hk
        have hk2 : 2 ≤ k := le_trans hk0_ge2 (Finset.mem_Ico.mp hk).1
        have hkL : k ≤ L := (Finset.mem_Ico.mp hk).2.le
        have hdep : ∀ r, Real.exp (X_step k r / (16 * (k : ℝ))) = Real.exp (X_step k (r % 2 ^ k) / (16 * (k : ℝ))) := by
          intro r; dsimp only [X_step]; unfold spPsi; rw [Nat.mod_mod]
        rw [spMarg ψ₀ L k hkL _ hdep]
        have hrew : ∀ r ∈ Finset.range (2 ^ k),
            fSpine k (spPsi ψ₀ k r) * Real.exp (X_step k r / (16 * (k : ℝ))) ≤
            Real.exp (3 / 16 : ℝ) * (fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) *
              Real.exp (1 * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) / (k : ℝ))) := by
          intro r hr
          have hr_lt : r < 2 ^ k := Finset.mem_range.mp hr
          have hpsi_eq : spPsi ψ₀ k r = (ψ₀ + (r : ℝ)) / (2 ^ k : ℝ) := by unfold spPsi; rw [Nat.mod_eq_of_lt hr_lt]
          rw [hpsi_eq]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hk_ge2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          have hexp_le : X_step k r / (16 * (k : ℝ)) ≤ (3 / 16 : ℝ) + 1 * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) / (k : ℝ) := by
            dsimp only [X_step]; rw [hpsi_eq]
            have h4k : 4 / (16 * (k : ℝ)) ≤ 2 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have hsp : (16 * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) + (k : ℝ) + 4) / (16 * (k : ℝ)) =
                1 * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) / (k : ℝ) + 1 / 16 + 4 / (16 * (k : ℝ)) := by
              field_simp [hk_pos.ne']
            linarith
          have he := Real.exp_le_exp.mpr hexp_le
          rw [Real.exp_add] at he
          have := mul_le_mul_of_nonneg_left he (fSpine_nonneg k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)))
          linarith
        have hmgf := (theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf k ψ₀).2.2.2 1 (by norm_num) (by norm_num) (by omega)
        have hsqrt2 : (1 - (1 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
          rw [show (1 - (1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
            Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
        rw [hsqrt2] at hmgf
        calc (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k), fSpine k (spPsi ψ₀ k r) * Real.exp (X_step k r / (16 * (k : ℝ)))
            ≤ (2 : ℝ) ^ (-(k : ℤ)) * ∑ r ∈ Finset.range (2 ^ k),
                Real.exp (3 / 16 : ℝ) * (fSpine k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) *
                  Real.exp (1 * spineVar k ((ψ₀ + (r : ℝ)) / (2 ^ k : ℝ)) / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrew) (by positivity)
          _ = Real.exp (3 / 16 : ℝ) * spineExpect k ψ₀ (fun φ => Real.exp (1 * spineVar k φ / (k : ℝ))) := by
              unfold spineExpect; rw [← Finset.mul_sum]; ring
          _ ≤ Real.exp (3 / 16 : ℝ) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      have hnum : Real.exp (3 / 16 : ℝ) * Real.sqrt 2 ≤ 2 := by
        have he1 : Real.exp (3 / 16 : ℝ) ≤ 5 / 4 := by
          have h2 : 1 - (3 / 16 : ℝ) ≤ Real.exp (-(3 / 16 : ℝ)) := by linarith [Real.add_one_le_exp (-(3 / 16 : ℝ))]
          have h3 : Real.exp (3 / 16 : ℝ) ≤ 1 / (1 - (3 / 16 : ℝ)) := by
            rw [le_div_iff₀ (by norm_num)]
            calc Real.exp (3 / 16 : ℝ) * (1 - (3 / 16 : ℝ))
                ≤ Real.exp (3 / 16 : ℝ) * Real.exp (-(3 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.exp_pos (3 / 16 : ℝ), Real.sqrt_nonneg 2]
      calc (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), fSpine L (spPsi ψ₀ L r) * Real.exp (U_avg r / 16)
          ≤ (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
              fSpine L (spPsi ψ₀ L r) * ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) * Real.exp (X_step k r / (16 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hjensen_r r) (fSpine_nonneg _ _)) (by positivity)
        _ = ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) *
              ((2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), fSpine L (spPsi ψ₀ L r) * Real.exp (X_step k r / (16 * (k : ℝ)))) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => by
              refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) * (Real.exp (3 / 16 : ℝ) * Real.sqrt 2) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hterm_k k hk)
              (by
                have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Ico.mp hk).1; omega)
                exact div_nonneg zero_le_one (mul_nonneg hH_pos.le hkpos.le))
        _ = Real.exp (3 / 16 : ℝ) * Real.sqrt 2 := by
            rw [← Finset.sum_mul]
            have hsum_w : ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) = 1 := by
              have hrew : ∑ k ∈ Finset.Ico k₀ L, (1 / (H * (k : ℝ))) = (1 / H) * ∑ k ∈ Finset.Ico k₀ L, (1 : ℝ) / (k : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
              rw [hrew]; exact one_div_mul_cancel hH_pos.ne'
            rw [hsum_w, one_mul]
        _ ≤ 2 := hnum
    -- Step C: Pathwise decomposition on `E_B = {r < 2^L | 2^L * exp(-B) < fSpine L (spPsi ψ₀ L r)}`!
    set D : ℝ := hb1ParamD L B
    have hD_pos : 0 < D := by dsimp only [D, hb1ParamD]; positivity
    set Rstar : ℝ := (2 * c₁ * H) / (D + Real.sqrt (D ^ 2 + (1 / 4 : ℝ) * c₁ * H))
    have hR_pos : 0 < Rstar := by dsimp only [Rstar]; positivity
    have hquad_bal : Rstar / 16 = c₁ * H / Rstar - D := by
      set S := Real.sqrt (D ^ 2 + (1 / 4 : ℝ) * c₁ * H)
      have hS_sq : S ^ 2 = D ^ 2 + (1 / 4 : ℝ) * c₁ * H := Real.sq_sqrt (by positivity)
      have hDS_pos : 0 < D + S := by positivity
      have h1 : c₁ * H / Rstar = (D + S) / 2 := by
        dsimp only [Rstar]; field_simp [hc1_pos.ne', hH_pos.ne', hDS_pos.ne']
        dsimp only [S]; congr 2; ring
      have h2 : Rstar = 8 * (S - D) := by
        dsimp only [Rstar]; rw [div_eq_iff hDS_pos.ne']
        have : (S - D) * (D + S) = S ^ 2 - D ^ 2 := by ring
        nlinarith
      rw [h1, h2]; ring
    have hpath_eb : ∀ r ∈ Finset.range (2 ^ L),
        (2 : ℝ) ^ L * Real.exp (-B) < fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ)) →
        Real.exp (Rstar / 16) ≤ Real.exp (U_avg r / 16) + spMart ψ₀ k₀ K_max L r := by
      intro r hr hEB
      have hr_lt : r < 2 ^ L := Finset.mem_range.mp hr
      have hpsiL : spPsi ψ₀ L r = (ψ₀ + (r : ℝ)) / (2 ^ L : ℝ) := by unfold spPsi; rw [Nat.mod_eq_of_lt hr_lt]
      rw [← hpsiL, spF_prod ψ₀ L r] at hEB
      have hprod_gt : Real.exp (-B) < ∏ j ∈ Finset.range L, spPTrans ψ₀ j r := by
        exact (mul_lt_mul_iff_right₀ (show (0 : ℝ) < (2 : ℝ) ^ L by positivity)).mp hEB
      have hp_le1 : ∀ j, spPTrans ψ₀ j r ≤ 1 := by
        intro j
        have hheis := discrete_heisenberg_bound j (spPsi ψ₀ j r)
        have hpos_heis : 0 < 1 / (8 * spineVar j (spPsi ψ₀ j r) + 2) := by
          have := spineVar_nonneg j (spPsi ψ₀ j r); positivity
        have hov_le1 : |spineOverlap j (spPsi ψ₀ j r)| ≤ 1 := by linarith
        unfold spPTrans
        rcases abs_le.mp hov_le1 with ⟨h1, h2⟩
        split_ifs <;> linarith
      have hp_pos : ∀ j ∈ Finset.range L, 0 < spPTrans ψ₀ j r := by
        intro j hj
        have hp_nn : ∀ i, 0 ≤ spPTrans ψ₀ i r := fun i => by
          have hheis := discrete_heisenberg_bound i (spPsi ψ₀ i r)
          have hpos_heis : 0 < 1 / (8 * spineVar i (spPsi ψ₀ i r) + 2) := by
            have := spineVar_nonneg i (spPsi ψ₀ i r); positivity
          have hov_le1 : |spineOverlap i (spPsi ψ₀ i r)| ≤ 1 := by linarith
          unfold spPTrans; rcases abs_le.mp hov_le1 with ⟨h1, h2⟩; split_ifs <;> linarith
        by_contra hle; push Not at hle
        have h0 : spPTrans ψ₀ j r = 0 := le_antisymm hle (hp_nn j)
        have hprod0 : ∏ i ∈ Finset.range L, spPTrans ψ₀ i r = 0 := Finset.prod_eq_zero hj h0
        linarith [Real.exp_pos (-B)]
      have hlog_sum : ∑ j ∈ Finset.Ico k₀ L, -Real.log (spPTrans ψ₀ j r) < B := by
        have h1 : ∑ j ∈ Finset.range L, -Real.log (spPTrans ψ₀ j r) < B := by
          have hlog := Real.log_lt_log (Real.exp_pos (-B)) hprod_gt
          rw [Real.log_exp, Real.log_prod (fun j hj => (hp_pos j hj).ne')] at hlog
          rw [Finset.sum_neg_distrib]; linarith
        have hsub : ∑ j ∈ Finset.Ico k₀ L, -Real.log (spPTrans ψ₀ j r) ≤ ∑ j ∈ Finset.range L, -Real.log (spPTrans ψ₀ j r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun j hj _ => neg_nonneg.mpr (Real.log_nonpos (hp_pos j hj).le (hp_le1 j)))
        linarith
      have hloose : ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), spEps j < 2 * B := by
        have hpt : ∀ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), spEps j / 2 ≤ -Real.log (spPTrans ψ₀ j r) := by
          intro j hj
          have hnt : spEps j ≤ spDelta ψ₀ j r := not_lt.mp (Finset.mem_filter.mp hj).2
          have hple : spPTrans ψ₀ j r ≤ 1 - spEps j / 2 := by
            have hov : spPTrans ψ₀ j r ≤ (1 + |spineOverlap j (spPsi ψ₀ j r)|) / 2 := by
              unfold spPTrans; split_ifs <;> linarith [le_abs_self (spineOverlap j (spPsi ψ₀ j r)), neg_le_abs (spineOverlap j (spPsi ψ₀ j r))]
            unfold spDelta at hnt; linarith
          have hlog_le : Real.log (spPTrans ψ₀ j r) ≤ -(spEps j / 2) :=
            (Real.log_le_sub_one_of_pos (hp_pos j (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2))).trans (by linarith)
          linarith
        have hsum1 : ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), spEps j / 2 ≤
            ∑ j ∈ Finset.Ico k₀ L, -Real.log (spPTrans ψ₀ j r) :=
          (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j hj _ => neg_nonneg.mpr (Real.log_nonpos (hp_pos j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).le (hp_le1 j))))
        rw [← Finset.sum_div] at hsum1; linarith
      have hN_le : spNEsc ψ₀ k₀ L r ≤ K_max := by
        have hpt : ∀ j ∈ (Finset.Ico k₀ L).filter (fun j => spIsTight ψ₀ j r ∧ spIsEsc ψ₀ j r),
            c_min ≤ -Real.log (spPTrans ψ₀ j r) := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjI, htight, hesc⟩
          have hpeq : spPTrans ψ₀ j r = spPEsc ψ₀ j r := by
            unfold spPTrans spPEsc spDelta
            rcases hesc with ⟨hov, hb1⟩ | ⟨hov, hb0⟩
            · rw [hb1, abs_of_nonneg hov]; simp; ring
            · rw [hb0, abs_of_neg hov]; simp
          have hlt : spPTrans ψ₀ j r < spEps k₀ / 2 := by
            rw [hpeq]; unfold spPEsc
            have hε_mono : spEps j ≤ spEps k₀ := by
              unfold spEps
              exact rpow_neg_mono_w280 (by exact_mod_cast (show 0 < k₀ by omega))
                (by exact_mod_cast (Finset.mem_Ico.mp hjI).1) (by norm_num)
            have ht' : spDelta ψ₀ j r < spEps j := htight
            linarith
          have hlog_lt := Real.log_lt_log (hp_pos j (Finset.mem_range.mpr (Finset.mem_Ico.mp hjI).2)) hlt
          have hc_eq : c_min = -Real.log (spEps k₀ / 2) := by
            dsimp only [c_min]; rw [← Real.log_inv, inv_div]
          linarith
        have hsum_c : (spNEsc ψ₀ k₀ L r : ℝ) * c_min < B := by
          calc (spNEsc ψ₀ k₀ L r : ℝ) * c_min
              = ∑ _j ∈ (Finset.Ico k₀ L).filter (fun j => spIsTight ψ₀ j r ∧ spIsEsc ψ₀ j r), c_min := by
                rw [Finset.sum_const, nsmul_eq_mul]; rfl
            _ ≤ ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => spIsTight ψ₀ j r ∧ spIsEsc ψ₀ j r), -Real.log (spPTrans ψ₀ j r) :=
                Finset.sum_le_sum hpt
            _ ≤ ∑ j ∈ Finset.Ico k₀ L, -Real.log (spPTrans ψ₀ j r) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun j hj _ => neg_nonneg.mpr (Real.log_nonpos (hp_pos j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).le (hp_le1 j)))
            _ < B := hlog_sum
        exact Nat.le_floor ((le_div_iff₀ hcmin_pos).mpr hsum_c.le)
      have hall_stop : ∀ j ∈ Finset.Ico k₀ L, spNEsc ψ₀ k₀ j r ≤ K_max := fun j hj => by
        unfold spNEsc
        have hsub : (Finset.Ico k₀ j).filter (fun i => spIsTight ψ₀ i r ∧ spIsEsc ψ₀ i r) ⊆
            (Finset.Ico k₀ L).filter (fun i => spIsTight ψ₀ i r ∧ spIsEsc ψ₀ i r) :=
          Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Finset.mem_Ico.mp hj).2.le)
        exact (Finset.card_le_card hsub).trans hN_le
      set Λ : ℝ := ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => spIsTight ψ₀ j r), spPEsc ψ₀ j r
      have hU_pos : 0 < U_avg r := by
        dsimp only [U_avg]
        refine mul_pos (by positivity) (Finset.sum_pos (fun j hj => ?_) ⟨k₀, Finset.mem_Ico.mpr ⟨le_rfl, hk0_lt_L⟩⟩)
        have hV := spineVar_nonneg j (spPsi ψ₀ j r)
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by have := (Finset.mem_Ico.mp hj).1; omega)
        dsimp only [X_step]; positivity
      have hH_div_U : H / U_avg r ≤ ∑ j ∈ Finset.Ico k₀ L, 1 / X_step j r := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k₀ L)
          (fun j => 1 / Real.sqrt (X_step j r))
          (fun j => Real.sqrt (X_step j r) / (j : ℝ))
        have hX_pos : ∀ j ∈ Finset.Ico k₀ L, 0 < X_step j r := fun j hj => by
          have hV := spineVar_nonneg j (spPsi ψ₀ j r)
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by have := (Finset.mem_Ico.mp hj).1; omega)
          dsimp only [X_step]; positivity
        have hlhs : ∑ j ∈ Finset.Ico k₀ L, (1 / Real.sqrt (X_step j r)) * (Real.sqrt (X_step j r) / (j : ℝ)) = H := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : Real.sqrt (X_step j r) ≠ 0 := (Real.sqrt_pos.mpr (hX_pos j hj)).ne'
          field_simp [hne]
        have hr1 : ∑ j ∈ Finset.Ico k₀ L, (1 / Real.sqrt (X_step j r)) ^ 2 = ∑ j ∈ Finset.Ico k₀ L, 1 / X_step j r :=
          Finset.sum_congr rfl fun j hj => by rw [div_pow, one_pow, Real.sq_sqrt (hX_pos j hj).le]
        have hr2 : ∑ j ∈ Finset.Ico k₀ L, (Real.sqrt (X_step j r) / (j : ℝ)) ^ 2 = H * U_avg r := by
          dsimp only [U_avg]; rw [← mul_assoc, mul_one_div_cancel hH_pos.ne', one_mul]
          refine Finset.sum_congr rfl fun j hj => by rw [div_pow, Real.sq_sqrt (hX_pos j hj).le]
        rw [hlhs, hr1, hr2] at hcs
        rw [div_le_iff₀ hU_pos]
        have hmul : H * H ≤ H * ((∑ j ∈ Finset.Ico k₀ L, 1 / X_step j r) * U_avg r) := by nlinarith [hcs]
        exact le_of_mul_le_mul_left hmul hH_pos
      have hsum_a_le : ∑ j ∈ Finset.Ico k₀ L, 1 / X_step j r ≤ Λ + 2 * Real.sqrt 2 * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico k₀ L) (fun j => spIsTight ψ₀ j r)]
        have hpartT : ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => spIsTight ψ₀ j r), 1 / X_step j r ≤ Λ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hheis := discrete_heisenberg_bound j (spPsi ψ₀ j r)
          have hV := spineVar_nonneg j (spPsi ψ₀ j r)
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1; omega)
          have h2v : 1 / (16 * spineVar j (spPsi ψ₀ j r) + 4) = (1 / (8 * spineVar j (spPsi ψ₀ j r) + 2)) / 2 := by
            have hne1 : 8 * spineVar j (spPsi ψ₀ j r) + 2 ≠ 0 := by linarith
            have hne2 : 16 * spineVar j (spPsi ψ₀ j r) + 4 ≠ 0 := by linarith
            field_simp [hne1, hne2]; ring
          have h1 : 1 / (16 * spineVar j (spPsi ψ₀ j r) + 4) ≤ spPEsc ψ₀ j r := by unfold spPEsc spDelta; linarith
          have h2 : 1 / X_step j r ≤ 1 / (16 * spineVar j (spPsi ψ₀ j r) + 4) := by
            dsimp only [X_step]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
          exact h2.trans h1
        have hpartL : ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), 1 / X_step j r ≤
            2 * Real.sqrt 2 * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) := by
          have hk0_inv : (k₀ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ)) := by
            have h1 := rpow_neg_mono_w280 (by positivity : 0 < (L : ℝ) ^ (1 / 4 : ℝ) / 2) hk0_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 2)
            refine h1.trans_eq ?_
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hL_pos.le,
              Real.rpow_neg (by norm_num), div_inv_eq_mul, ← Real.sqrt_eq_rpow, mul_comm]
            congr 2; norm_num
          have hpt : ∀ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r),
              1 / X_step j r ≤ (Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ))) * spEps j := by
            intro j hj
            have hj_ge : k₀ ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
            have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
            have hV := spineVar_nonneg j (spPsi ψ₀ j r)
            have h1 : 1 / X_step j r ≤ 1 / (j : ℝ) := by dsimp only [X_step]; exact one_div_le_one_div_of_le hj_pos (by linarith)
            have h2 : 1 / (j : ℝ) = ((j : ℝ) ^ (-(1 / 2 : ℝ))) * spEps j := by
              unfold spEps; rw [← Real.rpow_add hj_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
                Real.rpow_neg_one, one_div]
            have h3 : (j : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
              rpow_neg_mono_w280 (by exact_mod_cast (show 0 < k₀ by omega)) (by exact_mod_cast hj_ge) (by norm_num)
            calc 1 / X_step j r ≤ ((j : ℝ) ^ (-(1 / 2 : ℝ))) * spEps j := h2 ▸ h1
              _ ≤ (Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ))) * spEps j :=
                mul_le_mul_of_nonneg_right (h3.trans hk0_inv) (by unfold spEps; positivity)
          calc ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), 1 / X_step j r
              ≤ ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), (Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ))) * spEps j :=
                Finset.sum_le_sum hpt
            _ = (Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ))) * ∑ j ∈ (Finset.Ico k₀ L).filter (fun j => ¬ spIsTight ψ₀ j r), spEps j := by
                rw [← Finset.mul_sum]
            _ ≤ (Real.sqrt 2 * (L : ℝ) ^ (-(1 / 8 : ℝ))) * (2 * B) :=
                mul_le_mul_of_nonneg_left hloose.le (by positivity)
            _ = 2 * Real.sqrt 2 * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
        linarith
      have hM_lb : Real.exp (c₁ * Λ - (K_max : ℝ)) ≤ spMart ψ₀ k₀ K_max L r := by
        have hM_eq : spMart ψ₀ k₀ K_max L r = Real.exp (c₁ * Λ - (spNEsc ψ₀ k₀ L r : ℝ)) := by
          unfold spMart
          have h1 : ∏ j ∈ Finset.Ico k₀ L, spMartFactor ψ₀ k₀ K_max j r =
              ∏ j ∈ Finset.Ico k₀ L, Real.exp (if spIsTight ψ₀ j r then c₁ * spPEsc ψ₀ j r - (if spIsEsc ψ₀ j r then (1 : ℝ) else 0) else 0) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hst := hall_stop j hj
            unfold spMartFactor
            by_cases ht : spIsTight ψ₀ j r
            · rw [ite_eq_left ⟨hst, ht⟩, ite_eq_left ht]
            · rw [ite_eq_right (fun h => ht h.2), ite_eq_right ht, Real.exp_zero]
          rw [h1, ← Real.exp_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; unfold spNEsc; congr 1; ext j; simp only [Finset.mem_filter]; tauto
        rw [hM_eq]; exact Real.exp_le_exp.mpr (sub_le_sub_left (by exact_mod_cast hN_le) _)
      by_cases hU : Rstar ≤ U_avg r
      · have h1 : Real.exp (Rstar / 16) ≤ Real.exp (U_avg r / 16) := Real.exp_le_exp.mpr (by linarith)
        linarith [spMart_nonneg ψ₀ k₀ K_max L r]
      · push Not at hU
        have hΛ_ge : H / Rstar - 2 * Real.sqrt 2 * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Λ := by
          have h1 : H / Rstar ≤ H / U_avg r := div_le_div_of_nonneg_left hH_pos.le hU_pos hU.le
          linarith
        have hexp_ge : Rstar / 16 ≤ c₁ * Λ - (K_max : ℝ) := by
          have h1 : c₁ * H / Rstar - D ≤ c₁ * Λ - (K_max : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hΛ_ge hc1_pos.le
            have hexp_mul : c₁ * (H / Rstar - 2 * Real.sqrt 2 * B * (L : ℝ) ^ (-(1 / 8 : ℝ))) =
                c₁ * H / Rstar - 2 * Real.sqrt 2 * c₁ * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
            have hD_eq : D = (Nat.floor (8 * B / Real.log (L : ℝ)) : ℝ) + 1 +
                2 * Real.sqrt 2 * c₁ * B * (L : ℝ) ^ (-(1 / 8 : ℝ)) := rfl
            linarith [hmul, hexp_mul, hD_eq, hKmax_le]
          linarith [hquad_bal]
        have h2 : Real.exp (Rstar / 16) ≤ spMart ψ₀ k₀ K_max L r := (Real.exp_le_exp.mpr hexp_ge).trans hM_lb
        linarith [Real.exp_pos (U_avg r / 16)]
    have hprob_le : spineProb L ψ₀ (fun φ => (2 : ℝ) ^ L * Real.exp (-B) < fSpine L φ) ≤ 3 * Real.exp (-(Rstar / 16)) := by
      have hpt_ind : ∀ r ∈ Finset.range (2 ^ L),
          (if (2 : ℝ) ^ L * Real.exp (-B) < fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ)) then
            fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ)) else 0) ≤
          Real.exp (-(Rstar / 16)) * (fSpine L (spPsi ψ₀ L r) * (Real.exp (U_avg r / 16) + spMart ψ₀ k₀ K_max L r)) := by
        intro r hr
        have hr_lt : r < 2 ^ L := Finset.mem_range.mp hr
        have hpsiL : spPsi ψ₀ L r = (ψ₀ + (r : ℝ)) / (2 ^ L : ℝ) := by unfold spPsi; rw [Nat.mod_eq_of_lt hr_lt]
        split_ifs with hEB
        · have hge_exp := hpath_eb r hr hEB
          rw [← hpsiL]
          have hmul := mul_le_mul_of_nonneg_left hge_exp (mul_nonneg (Real.exp_pos (-(Rstar / 16))).le (fSpine_nonneg L (spPsi ψ₀ L r)))
          have hcancel : Real.exp (-(Rstar / 16)) * fSpine L (spPsi ψ₀ L r) * Real.exp (Rstar / 16) = fSpine L (spPsi ψ₀ L r) := by
            rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          linarith
        · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (fSpine_nonneg _ _) (add_nonneg (Real.exp_pos _).le (spMart_nonneg ψ₀ k₀ K_max L r)))
      unfold spineProb
      calc (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
              (if (2 : ℝ) ^ L * Real.exp (-B) < fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ)) then
                fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ)) else 0)
          ≤ (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
              Real.exp (-(Rstar / 16)) * (fSpine L (spPsi ψ₀ L r) * (Real.exp (U_avg r / 16) + spMart ψ₀ k₀ K_max L r)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_ind) (by positivity)
        _ = Real.exp (-(Rstar / 16)) *
              ((2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), fSpine L (spPsi ψ₀ L r) * Real.exp (U_avg r / 16) +
               (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), fSpine L (spPsi ψ₀ L r) * spMart ψ₀ k₀ K_max L r) := by
            have h1 : ∀ r : ℕ,
                Real.exp (-(Rstar / 16)) * (fSpine L (spPsi ψ₀ L r) * (Real.exp (U_avg r / 16) + spMart ψ₀ k₀ K_max L r)) =
                Real.exp (-(Rstar / 16)) * (fSpine L (spPsi ψ₀ L r) * Real.exp (U_avg r / 16) +
                  fSpine L (spPsi ψ₀ L r) * spMart ψ₀ k₀ K_max L r) := fun r => by ring
            simp_rw [h1]; rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ ≤ Real.exp (-(Rstar / 16)) * (2 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add hEU_le (spMart_expect_le_one ψ₀ k₀ K_max L hk0_lt_L.le)) (Real.exp_pos _).le
        _ = 3 * Real.exp (-(Rstar / 16)) := by ring
    -- Monotonicity of `H ↦ (c₁ * H / 8) / (D + √(D^2 + c₁ * H / 4))` using `H ≥ (3/4) * log L`!
    have hR_ge : ((3 / 32 : ℝ) * c₁ * Real.log (L : ℝ)) /
        (D + Real.sqrt (D ^ 2 + (3 / 16 : ℝ) * c₁ * Real.log (L : ℝ))) ≤ Rstar / 16 := by
      -- Notice `Rstar / 16 = (1/2) * (√(D^2 + (1/4)*c₁*H) - D)` is manifestly increasing in `H`!
      set S₁ := Real.sqrt (D ^ 2 + (3 / 16 : ℝ) * c₁ * Real.log (L : ℝ))
      set S₂ := Real.sqrt (D ^ 2 + (1 / 4 : ℝ) * c₁ * H)
      have hS₁_le_S₂ : S₁ ≤ S₂ := Real.sqrt_le_sqrt (by nlinarith)
      have h1 : ((3 / 32 : ℝ) * c₁ * Real.log (L : ℝ)) / (D + S₁) = (S₁ - D) / 2 := by
        have hsq : S₁ ^ 2 = D ^ 2 + (3 / 16 : ℝ) * c₁ * Real.log (L : ℝ) := Real.sq_sqrt (by positivity)
        rw [div_eq_iff (by positivity : D + S₁ ≠ 0)]; nlinarith
      have h2 : Rstar / 16 = (S₂ - D) / 2 := by
        have hsq : S₂ ^ 2 = D ^ 2 + (1 / 4 : ℝ) * c₁ * H := Real.sq_sqrt (by positivity)
        dsimp only [Rstar]; rw [div_div, div_eq_iff (by positivity : (D + S₂) * 16 ≠ 0)]; nlinarith
      rw [h1, h2]; linarith
    refine hprob_le.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div]; linarith
  -- Part 2: Crisp `B = A * log L` corollary `≤ C₁ * exp(-c₀ * √(log L))`!
  refine ⟨hmain, fun A hA => ?_⟩
  set c₁ : ℝ := 1 - Real.exp (-1)
  have hc1_pos : 0 < c₁ := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    dsimp only [c₁]; linarith
  set c₀ : ℝ := Real.sqrt ((3 / 16 : ℝ) * c₁) / 4
  have hc0_pos : 0 < c₀ := by positivity
  -- Bound `D_L_A := hb1ParamD L (A * log L) ≤ D₀` uniformly for `L ≥ 16`!
  set D₀ : ℝ := 8 * A + 1 + 2 * Real.sqrt 2 * c₁ * A * 8
  have hD0_pos : 0 < D₀ := by positivity
  set C₁ : ℝ := 3 * Real.exp (D₀ / 2)
  refine ⟨C₁, c₀, by positivity, hc0_pos, fun L hL16 ψ₀ => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL16R : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hD_le_D0 : hb1ParamD L (A * Real.log (L : ℝ)) ≤ D₀ := by
    dsimp only [hb1ParamD, D₀]
    have hfl : (Nat.floor (8 * (A * Real.log (L : ℝ)) / Real.log (L : ℝ)) : ℝ) ≤ 8 * A := by
      have h1 : 8 * (A * Real.log (L : ℝ)) / Real.log (L : ℝ) = 8 * A := by field_simp [hlogL_pos.ne']
      rw [h1]; exact Nat.floor_le (by positivity)
    have hlog_rpow : Real.log (L : ℝ) * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 8 := by
      have h1 : Real.log ((L : ℝ) ^ (1 / 8 : ℝ)) ≤ (L : ℝ) ^ (1 / 8 : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [Real.log_rpow hL_pos] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L : ℝ) ^ (-(1 / 8 : ℝ)) by positivity)
      rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero] at h2
      linarith
    have hterm : 2 * Real.sqrt 2 * c₁ * (A * Real.log (L : ℝ)) * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        2 * Real.sqrt 2 * c₁ * A * 8 := by
      calc 2 * Real.sqrt 2 * c₁ * (A * Real.log (L : ℝ)) * (L : ℝ) ^ (-(1 / 8 : ℝ))
          = (2 * Real.sqrt 2 * c₁ * A) * (Real.log (L : ℝ) * (L : ℝ) ^ (-(1 / 8 : ℝ))) := by ring
        _ ≤ (2 * Real.sqrt 2 * c₁ * A) * 8 := mul_le_mul_of_nonneg_left hlog_rpow (by positivity)
    linarith
  have hbase := hmain L hL16 (A * Real.log (L : ℝ)) (mul_pos hA hlogL_pos) ψ₀
  refine hbase.trans ?_
  -- Use `((3/32) c₁ log L) / (D + √(D^2 + (3/16) c₁ log L)) = (√(D^2 + (3/16) c₁ log L) - D) / 2 ≥ √((3/16) c₁ log L) / 2 - D₀ / 2`!
  set D := hb1ParamD L (A * Real.log (L : ℝ))
  have hD_pos : 0 < D := by dsimp only [D, hb1ParamD]; positivity
  set S := Real.sqrt (D ^ 2 + (3 / 16 : ℝ) * c₁ * Real.log (L : ℝ))
  have hS_sq : S ^ 2 = D ^ 2 + (3 / 16 : ℝ) * c₁ * Real.log (L : ℝ) := Real.sq_sqrt (by positivity)
  have hrat : ((3 / 32 : ℝ) * c₁ * Real.log (L : ℝ)) / (D + S) = (S - D) / 2 := by
    rw [div_eq_iff (by positivity : D + S ≠ 0)]; nlinarith
  have hS_ge : Real.sqrt ((3 / 16 : ℝ) * c₁ * Real.log (L : ℝ)) ≤ S :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg D])
  have hS_split : Real.sqrt ((3 / 16 : ℝ) * c₁ * Real.log (L : ℝ)) =
      Real.sqrt ((3 / 16 : ℝ) * c₁) * Real.sqrt (Real.log (L : ℝ)) :=
    Real.sqrt_mul (by positivity) _
  have hexp_cmp : -((3 / 32 : ℝ) * c₁ * Real.log (L : ℝ)) / (D + S) ≤ D₀ / 2 - c₀ * Real.sqrt (Real.log (L : ℝ)) := by
    rw [neg_div, hrat]
    have h1 : c₀ * Real.sqrt (Real.log (L : ℝ)) ≤ S / 2 := by
      dsimp only [c₀]
      have hnn : 0 ≤ Real.sqrt ((3 / 16 : ℝ) * c₁) * Real.sqrt (Real.log (L : ℝ)) := by positivity
      linarith
    linarith
  calc 3 * Real.exp (-((3 / 32 : ℝ) * c₁ * Real.log (L : ℝ)) / (D + S))
      ≤ 3 * Real.exp (D₀ / 2 - c₀ * Real.sqrt (Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_cmp) (by norm_num)
    _ = C₁ * Real.exp (-c₀ * Real.sqrt (Real.log (L : ℝ))) := by
        dsimp only [C₁]; rw [sub_eq_add_neg, Real.exp_add]; ring

/-! ### Theorem 6: Unconditional `(2/3)^d` Residue-Class Exponential Decay (`Wave 277B Theorem 1A`) -/

/-- Exact orthogonality `∫ φ in (0:ℝ)..1, ePhase (m * φ) = if m = 0 then 1 else 0`. -/
private theorem integral_ePhase_int (m : ℤ) :
    ∫ φ in (0 : ℝ)..1, ePhase ((m : ℝ) * φ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [ePhase_zero]
  · rw [ite_eq_right hm]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hmC
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun φ : ℝ => ePhase ((m : ℝ) * φ) / c) (ePhase ((m : ℝ) * x)) x := by
      intro x _
      have harg : HasDerivAt (fun φ : ℝ => c * (φ : ℂ)) c x := by
        have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
        simpa using h1.const_mul c
      have hexp : HasDerivAt (fun φ : ℝ => Complex.exp (c * (φ : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x :=
        harg.cexp
      have hdiv := hexp.div_const c
      have heq_f : (fun φ : ℝ => ePhase ((m : ℝ) * φ) / c) = fun φ : ℝ => Complex.exp (c * (φ : ℂ)) / c := by
        funext φ; unfold ePhase; congr 2; dsimp only [c]; push_cast; ring
      have heq_d : Complex.exp (c * (x : ℂ)) * c / c = ePhase ((m : ℝ) * x) := by
        rw [mul_div_cancel_right₀ _ hc]; unfold ePhase; congr 1; dsimp only [c]; push_cast; ring
      rw [heq_f, ← heq_d]; exact hdiv
    have hcont : Continuous (fun φ : ℝ => ePhase ((m : ℝ) * φ)) := by
      unfold ePhase
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : ePhase ((m : ℝ) * (1 : ℝ)) = 1 := by rw [mul_one]; exact ePhase_int m
    have h0 : ePhase ((m : ℝ) * (0 : ℝ)) = 1 := by rw [mul_zero]; exact ePhase_zero
    rw [h1, h0, sub_self]

/-- Finite-sum interval integrability helper (pointwise form). -/
private theorem intervalIntegrable_finset_sum_w280 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (S : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ S, f i x) MeasureTheory.volume a b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsum : (fun x => ∑ j ∈ insert i S, f j x) = fun x => f i x + ∑ j ∈ S, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i S)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Finite-sum linearity of interval integrals (both `ℝ` and `ℂ`). -/
private theorem intervalIntegral_finset_sum_w280 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (S : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ S, f i x = ∑ i ∈ S, ∫ x in a..b, f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsum : (fun x => ∑ j ∈ insert i S, f j x) = fun x => f i x + ∑ j ∈ S, f j x := by
      funext x; exact Finset.sum_insert hi
    have hint_S : IntervalIntegrable (fun x => ∑ j ∈ S, f j x) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum_w280 S f (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [hsum, Finset.sum_insert hi, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i S)) hint_S,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Finite-sum continuity helper. -/
private theorem continuous_finset_sum_w280 {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (S : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i S hi ih =>
    have hsum : (fun x : ℝ => ∑ j ∈ insert i S, f j x) = fun x => f i x + ∑ j ∈ S, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i S)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Exact finite trigonometric-polynomial Parseval identity on `[0, 1]`. -/
private theorem trigPoly_parseval (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ φ in (0 : ℝ)..1, ‖∑ m ∈ S, c m * ePhase ((m : ℝ) * φ)‖ ^ 2 = ∑ m ∈ S, ‖c m‖ ^ 2 := by
  have hC : (((∫ φ in (0 : ℝ)..1, ‖∑ m ∈ S, c m * ePhase ((m : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ)) =
      (((∑ m ∈ S, ‖c m‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ φ : ℝ,
        ((‖∑ m ∈ S, c m * ePhase ((m : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ m' ∈ S, (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ) := by
      intro φ
      have hnsq : ((‖∑ m ∈ S, c m * ePhase ((m : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) =
          (∑ m ∈ S, c m * ePhase ((m : ℝ) * φ)) * star (∑ m' ∈ S, c m' * ePhase ((m' : ℝ) * φ)) := by
        rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
      rw [hnsq, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
      rw [star_mul, star_ePhase]
      calc c m * ePhase ((m : ℝ) * φ) * (ePhase (-((m' : ℝ) * φ)) * star (c m'))
          = (c m * star (c m')) * (ePhase ((m : ℝ) * φ) * ePhase (-((m' : ℝ) * φ))) := by ring
        _ = (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ) := by
            rw [← ePhase_add]; congr 2; push_cast; ring
    simp_rw [hpt]
    have hint_term : ∀ m m' : ℤ, IntervalIntegrable (fun φ : ℝ => (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ))
        MeasureTheory.volume 0 1 := fun m m' => by
      refine Continuous.intervalIntegrable ?_ 0 1
      unfold ePhase
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    rw [intervalIntegral_finset_sum_w280 S (fun m φ => ∑ m' ∈ S, (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ))
      (fun m _ => intervalIntegrable_finset_sum_w280 S _ (fun m' _ => hint_term m m'))]
    have hinner : ∀ m ∈ S,
        ∫ φ in (0 : ℝ)..1, ∑ m' ∈ S, (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ) =
        ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [intervalIntegral_finset_sum_w280 S (fun m' φ => (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ))
        (fun m' _ => hint_term m m')]
      have hterm : ∀ m' ∈ S,
          ∫ φ in (0 : ℝ)..1, (c m * star (c m')) * ePhase (((m - m' : ℤ) : ℝ) * φ) =
          if m' = m then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro m' _
        rw [intervalIntegral.integral_const_mul, integral_ePhase_int (m - m')]
        by_cases heq : m' = m
        · subst heq
          rw [ite_eq_left rfl, ite_eq_left (sub_self _), mul_one, Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
        · have hne : m - m' ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
          rw [ite_eq_right heq, ite_eq_right hne, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S m, ite_eq_left hm]
    rw [Finset.sum_congr rfl hinner]; push_cast; rfl
  exact Complex.ofReal_injective hC

/-- Elementary upper bound `subsetWordNum L J < 3^L * 2^L` for all `J ⊆ range L`. -/
private theorem subsetWordNum_lt_six_pow (L : ℕ) {J : Finset ℕ} (hJ : J ⊆ Finset.range L) :
    subsetWordNum L J < 3 ^ L * 2 ^ L := by
  have hsum_pow2 : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ (n - 1 - j) < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero]
      have hrew : ∑ j ∈ Finset.range n, 2 ^ (n + 1 - 1 - j) = 2 * ∑ j ∈ Finset.range n, 2 ^ (n - 1 - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
      rw [hrew, pow_succ]; omega
  unfold subsetWordNum
  calc ∑ j ∈ J, 3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j)
      ≤ ∑ j ∈ J, 3 ^ L * 2 ^ (L - 1 - j) := by
        refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) ?_)
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_le_card hJ).trans (by simp))
    _ ≤ ∑ j ∈ Finset.range L, 3 ^ L * 2 ^ (L - 1 - j) :=
        Finset.sum_le_sum_of_subset hJ
    _ = 3 ^ L * ∑ j ∈ Finset.range L, 2 ^ (L - 1 - j) := by rw [← Finset.mul_sum]
    _ < 3 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_left (hsum_pow2 L) (by positivity)

/-- Off-diagonal Gram function `A_{0, d}^{(L)}(φ) = ∑_{m=0}^{L-d} conj(P_{L, m}(3^d φ)) * P_{L, m+d}(φ)`. -/
noncomputable def solA0 (L d : ℕ) (φ : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (L + 1 - d), star (solPoly L m ((3 : ℝ) ^ d * φ)) * solPoly L (m + d) φ

/-- Exact integer Fourier coefficient `Ahat_{0, d}^{(L)}(m)` of `solA0 L d`. -/
noncomputable def solA0Coeff (L d : ℕ) (m : ℤ) : ℂ :=
  (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range (L + 1 - d),
      ∑ J₁ ∈ (Finset.range L).powersetCard k,
        ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
          if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0

/-- Explicit finite Fourier support box for `solA0 L d`. -/
def solA0Supp (L d : ℕ) : Finset ℤ :=
  Finset.Icc (-((3 ^ L * 2 ^ L : ℕ) : ℤ)) ((3 ^ (L + d) * 2 ^ L : ℕ) : ℤ)

/-- Exact `2^L`-fiber residue-class energy `E_r^{(0, d)} = ∑_{m ≡ r [2^L]} ‖Ahat_{0, d}^{(L)}(m)‖^2`. -/
noncomputable def resEnergyA0 (L d : ℕ) (r : ZMod (2 ^ L)) : ℝ :=
  ∑ m ∈ (solA0Supp L d).filter (fun m : ℤ => (m : ZMod (2 ^ L)) = r), ‖solA0Coeff L d m‖ ^ 2

/-- Exact Fourier coefficient `Bhat_{L, r'}(n)` of `B_{L, r'}(ψ) = ∑_{k=0}^{r'} conj(P_{L, k}(ψ)) P_{r', k}(ψ)`. -/
private noncomputable def solBCoeff (L r' : ℕ) (n : ℤ) : ℂ :=
  (((2 : ℝ) ^ (-((L + r' : ℝ) / 2)) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range (r' + 1),
      ∑ J₁ ∈ (Finset.range L).powersetCard k,
        ∑ J₂ ∈ (Finset.range r').powersetCard k,
          if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ)) = n then (1 : ℂ) else 0

private def solBSupp (L r' : ℕ) : Finset ℤ :=
  Finset.Icc (-((3 ^ r' * 2 ^ r' : ℕ) : ℤ)) ((3 ^ L * 2 ^ L : ℕ) : ℤ)

/-- Geometric-gap modular weight `W_c(L, d)` (`Wave 277B Theorem 1A Step 1`). -/
noncomputable def geomGapWeight (L d : ℕ) (c : ZMod (3 ^ d)) : ℝ :=
  ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c),
    (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ))

/-- **4-Line Geometric-Gap Lemma (`Wave 277B Theorem 1A Step 1`):**
for EVERY `L ≥ 1`, EVERY `1 ≤ d ≤ L`, and EVERY residue class `c : ZMod (3^d)`,
`geomGapWeight L d c ≤ (2 / 3)^d`! -/
private theorem geomGapWeight_le (L d : ℕ) (hd : 1 ≤ d) (c : ZMod (3 ^ d)) :
    geomGapWeight L d c ≤ (2 / 3 : ℝ) ^ d := by
  -- Define `M_mod d H = ∑ j ∈ H, 3^(rank) * u^j ∈ ZMod (3^d)` where `u = 2⁻¹ mod 3^d`.
  have hcop2 : ∀ n : ℕ, Nat.Coprime 2 (3 ^ n) := fun n => (by decide : Nat.Coprime 2 3).pow_right n
  have h2unit : ∀ n : ℕ, IsUnit ((2 : ℕ) : ZMod (3 ^ n)) := fun n => (ZMod.isUnit_iff_coprime 2 (3 ^ n)).mpr (hcop2 n)
  let u2 (n : ℕ) : ZMod (3 ^ n) := ((2 : ℕ) : ZMod (3 ^ n))⁻¹
  have hu2_mul : ∀ n : ℕ, (2 : ZMod (3 ^ n)) * u2 n = 1 := fun n => by
    dsimp only [u2]
    have h := ZMod.mul_inv_of_unit ((2 : ℕ) : ZMod (3 ^ n)) (h2unit n)
    simpa [Nat.cast_ofNat] using h
  let Mmod (n : ℕ) (H : Finset ℕ) : ZMod (3 ^ n) :=
    ∑ j ∈ H, (3 : ZMod (3 ^ n)) ^ ((H.filter (· < j)).card) * (u2 n) ^ j
  -- Prove the `L`-independent bound `∑_{H ∈ powersetCard d (range L), Mmod d H = c'} 2^(-(H.sup id + 1)) ≤ (2/3)^d`!
  have hgen : ∀ (m : ℕ), 1 ≤ m → ∀ (c' : ZMod (3 ^ m)),
      ∑ H ∈ ((Finset.range L).powersetCard m).filter (fun H => Mmod m H = c'),
        (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) ≤ (2 / 3 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro c'
      -- Every `1`-element subset `H = {j}` has `Mmod 1 {j} = (u2 1)^j = (-1)^j` in `ZMod 3`.
      have hu1 : u2 1 = (-1 : ZMod 3) := by
        have h1 : (2 : ZMod 3) * u2 1 = 1 := hu2_mul 1
        have h2 : (2 : ZMod 3) * (-1 : ZMod 3) = 1 := by decide
        have h3 : ((2 : ℕ) : ZMod (3 ^ 1)) * u2 1 = ((2 : ℕ) : ZMod (3 ^ 1)) * (-1 : ZMod 3) := by
          simpa [Nat.cast_ofNat] using h1.trans h2.symm
        exact (h2unit 1).mul_left_cancel h3
      have hsum_parity : ∀ (p : ℕ),
          ∑ j ∈ (Finset.range L).filter (fun j => j % 2 = p), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ 2 / 3 := by
        intro p
        have h1 : ∑ j ∈ (Finset.range L).filter (fun j => j % 2 = p), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤
            ∑ t ∈ Finset.range L, (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ t) := by
          have hinj : Set.InjOn (fun j => j / 2) ((Finset.range L).filter (fun j => j % 2 = p)) := by
            intro j₁ hj₁ j₂ hj₂ hdiv
            dsimp only at hdiv
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            omega
          have hmap : ∀ j ∈ (Finset.range L).filter (fun j => j % 2 = p), j / 2 ∈ Finset.range L := fun j hj =>
            Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega)
          have hpt : ∀ j ∈ (Finset.range L).filter (fun j => j % 2 = p),
              (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (j / 2)) := by
            intro j _
            have hpow : (2 : ℝ) ^ (2 * (j / 2) + 1) ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hrew : (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (j / 2)) = ((2 : ℝ) ^ (2 * (j / 2) + 1))⁻¹ := by
              rw [one_div, one_div, inv_pow, ← mul_inv, pow_succ', pow_mul]; norm_num
            rw [zpow_neg, zpow_natCast, hrew]
            exact inv_anti₀ (by positivity) hpow
          calc ∑ j ∈ (Finset.range L).filter (fun j => j % 2 = p), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
              ≤ ∑ j ∈ (Finset.range L).filter (fun j => j % 2 = p), (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (j / 2)) :=
                Finset.sum_le_sum hpt
            _ = ∑ t ∈ ((Finset.range L).filter (fun j => j % 2 = p)).image (fun j => j / 2),
                  (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ t) :=
                (Finset.sum_image (f := fun t => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ t)) (fun x hx y hy h => hinj hx hy h)).symm
            _ ≤ ∑ t ∈ Finset.range L, (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ t) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) (fun _ _ _ => by positivity)
        have hgeom : ∑ t ∈ Finset.range L, (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ t) ≤ 2 / 3 := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hrew : (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ L - 1) / (1 / 4 - 1)) = (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ L) := by ring
          rw [hrew]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ L by positivity]
        exact h1.trans hgeom
      -- Rewrite the `powersetCard 1` sum via `j ↦ {j}`.
      have hcard1 :
          ∑ H ∈ ((Finset.range L).powersetCard 1).filter (fun H => Mmod 1 H = c'), (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) =
          ∑ j ∈ (Finset.range L).filter (fun j => (-1 : ZMod 3) ^ j = c'), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        symm
        refine Finset.sum_bij (fun j _ => ({j} : Finset ℕ)) ?_ ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjL, hmc⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hjL, Finset.card_singleton j⟩, ?_⟩
          dsimp only [Mmod]; rw [Finset.sum_singleton]
          have hf0 : ({j} : Finset ℕ).filter (· < j) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact lt_irrefl _
          rw [hf0, Finset.card_empty, pow_zero, one_mul, show u2 1 = (-1 : ZMod 3) from hu1]; exact hmc
        · intro j₁ _ j₂ _ h; exact Finset.singleton_injective h
        · intro H hH
          rcases Finset.mem_filter.mp hH with ⟨hHp, hmc⟩
          rcases Finset.mem_powersetCard.mp hHp with ⟨hsub, hcard⟩
          rcases Finset.card_eq_one.mp hcard with ⟨j, rfl⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨hsub (Finset.mem_singleton_self j), ?_⟩, rfl⟩
          dsimp only [Mmod] at hmc; rw [Finset.sum_singleton] at hmc
          have hf0 : ({j} : Finset ℕ).filter (· < j) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro rfl; exact lt_irrefl _
          rw [hf0, Finset.card_empty, pow_zero, one_mul, show u2 1 = (-1 : ZMod 3) from hu1] at hmc
          exact hmc
        · intro j _; simp
      rw [hcard1, show (2 / 3 : ℝ) ^ 1 = 2 / 3 by ring]
      -- In `ZMod 3`, `(-1)^j` equals `1` if `j % 2 = 0` and `-1` if `j % 2 = 1`!
      have hneg1 : ∀ j : ℕ, (-1 : ZMod 3) ^ j = if j % 2 = 0 then (1 : ZMod 3) else (-1 : ZMod 3) := fun j => by
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hmod : (t + t) % 2 = 0 := by omega
          rw [ite_eq_left hmod, ← two_mul, pow_mul]; norm_num
        · have hmod : ¬ (2 * t + 1) % 2 = 0 := by omega
          rw [ite_eq_right hmod, pow_add, pow_mul]; norm_num
      by_cases hc1 : c' = (1 : ZMod 3)
      · subst hc1
        have hsub : (Finset.range L).filter (fun j => (-1 : ZMod 3) ^ j = (1 : ZMod 3)) ⊆
            (Finset.range L).filter (fun j => j % 2 = 0) := by
          intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjL, hval⟩
          rw [hneg1 j] at hval
          refine Finset.mem_filter.mpr ⟨hjL, ?_⟩
          by_contra hne; rw [ite_eq_right hne] at hval; revert hval; decide
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hsum_parity 0)
      · by_cases hc2 : c' = (-1 : ZMod 3)
        · subst hc2
          have hsub : (Finset.range L).filter (fun j => (-1 : ZMod 3) ^ j = (-1 : ZMod 3)) ⊆
              (Finset.range L).filter (fun j => j % 2 = 1) := by
            intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjL, hval⟩
            rw [hneg1 j] at hval
            refine Finset.mem_filter.mpr ⟨hjL, ?_⟩
            by_cases h0 : j % 2 = 0
            · rw [ite_eq_left h0] at hval
              have hne3 : (1 : ZMod 3) ≠ (-1 : ZMod 3) := by decide
              exact False.elim (hne3 hval)
            · omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hsum_parity 1)
        · have hemp : (Finset.range L).filter (fun j => (-1 : ZMod 3) ^ j = c') = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hval; rw [hneg1 j] at hval; split_ifs at hval
            · exact hc1 hval.symm
            · exact hc2 hval.symm
          rw [hemp, Finset.sum_empty]; norm_num
    | succ m hm ih =>
      intro c'
      -- Project `c'` from `ZMod (3^(m+1))` down to `ZMod (3^m)`.
      let proj : ZMod (3 ^ (m + 1)) →+* ZMod (3 ^ m) := ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m))
      have hproj_u : proj (u2 (m + 1)) = u2 m := by
        have h1 : (2 : ZMod (3 ^ m)) * proj (u2 (m + 1)) = 1 := by
          have := congrArg proj (hu2_mul (m + 1))
          simpa [map_mul, map_one, map_ofNat] using this
        have h2 := congrArg (fun x => u2 m * x) h1
        have h3 : u2 m * (2 : ZMod (3 ^ m)) = 1 := by rw [mul_comm]; exact hu2_mul m
        rw [← mul_assoc, h3, one_mul, mul_one] at h2
        exact h2
      have hproj_M : ∀ H : Finset ℕ, proj (Mmod (m + 1) H) = Mmod m H := fun H => by
        dsimp only [Mmod]; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, map_pow, hproj_u, map_ofNat]
      -- Every `H` of card `m + 1` splits uniquely as `insert j H'` with `j = H.sup id` and `H' = H.erase j` of card `m`.
      have hM_insert : ∀ (H' : Finset ℕ) (j : ℕ), H'.card = m → (∀ x ∈ H', x < j) →
          Mmod (m + 1) (insert j H') = Mmod (m + 1) H' + (3 : ZMod (3 ^ (m + 1))) ^ m * (u2 (m + 1)) ^ j := by
        intro H' j hcard hlt
        have hj_not : j ∉ H' := fun h => lt_irrefl j (hlt j h)
        dsimp only [Mmod]; rw [Finset.sum_insert hj_not]
        have hf_j : ((insert j H').filter (· < j)).card = m := by
          have heq : (insert j H').filter (· < j) = H' := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hx, h⟩
              · exact False.elim (lt_irrefl _ h)
              · exact hx
            · intro hx; exact ⟨Or.inr hx, hlt x hx⟩
          rw [heq, hcard]
        have hrest : ∑ x ∈ H', (3 : ZMod (3 ^ (m + 1))) ^ (((insert j H').filter (· < x)).card) * (u2 (m + 1)) ^ x =
            ∑ x ∈ H', (3 : ZMod (3 ^ (m + 1))) ^ ((H'.filter (· < x)).card) * (u2 (m + 1)) ^ x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hfeq : (insert j H').filter (· < x) = H'.filter (· < x) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hy, h⟩
              · exact False.elim (lt_asymm (hlt x hx) h)
              · exact ⟨hy, h⟩
            · rintro ⟨hy, h⟩; exact ⟨Or.inr hy, h⟩
          rw [hfeq]
        rw [hf_j, hrest]; exact add_comm _ _
      -- For fixed `H'` with `Mmod m H' = proj c'`, the `j > H'.sup id` satisfying `Mmod (m+1) (insert j H') = c'` all share ONE parity!
      have hparity_unique : ∀ (H' : Finset ℕ) (j₁ j₂ : ℕ),
          H'.card = m → (∀ x ∈ H', x < j₁) → (∀ x ∈ H', x < j₂) →
          Mmod (m + 1) (insert j₁ H') = c' → Mmod (m + 1) (insert j₂ H') = c' →
          j₁ % 2 = j₂ % 2 := by
        intro H' j₁ j₂ hcard hlt1 hlt2 hm1 hm2
        rw [hM_insert H' j₁ hcard hlt1] at hm1
        rw [hM_insert H' j₂ hcard hlt2] at hm2
        have hdiff : (3 : ZMod (3 ^ (m + 1))) ^ m * ((u2 (m + 1)) ^ j₁ - (u2 (m + 1)) ^ j₂) = 0 := by
          linear_combination hm1 - hm2
        set M := max j₁ j₂
        have hmul2 : (3 : ZMod (3 ^ (m + 1))) ^ m * ((2 : ZMod (3 ^ (m + 1))) ^ (M - j₁) - (2 : ZMod (3 ^ (m + 1))) ^ (M - j₂)) = 0 := by
          have h1 := congrArg (fun x => x * (2 : ZMod (3 ^ (m + 1))) ^ M) hdiff
          have hcancel : ∀ j ≤ M, (u2 (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ M = (2 : ZMod (3 ^ (m + 1))) ^ (M - j) := fun j hj => by
            calc (u2 (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ M
                = (u2 (m + 1)) ^ j * ((2 : ZMod (3 ^ (m + 1))) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ (M - j)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hj]
              _ = ((2 : ZMod (3 ^ (m + 1))) * u2 (m + 1)) ^ j * (2 : ZMod (3 ^ (m + 1))) ^ (M - j) := by
                  rw [mul_pow]; ring
              _ = (2 : ZMod (3 ^ (m + 1))) ^ (M - j) := by rw [hu2_mul (m + 1), one_pow, one_mul]
          have h2 : (3 : ZMod (3 ^ (m + 1))) ^ m * ((u2 (m + 1)) ^ j₁ - (u2 (m + 1)) ^ j₂) * (2 : ZMod (3 ^ (m + 1))) ^ M =
              (3 : ZMod (3 ^ (m + 1))) ^ m * ((u2 (m + 1)) ^ j₁ * (2 : ZMod (3 ^ (m + 1))) ^ M -
                (u2 (m + 1)) ^ j₂ * (2 : ZMod (3 ^ (m + 1))) ^ M) := by ring
          rw [h2, hcancel j₁ (le_max_left _ _), hcancel j₂ (le_max_right _ _), zero_mul] at h1
          exact h1
        -- Project `(2^(M - j₁) - 2^(M - j₂))` mod `3`: `3^(m+1) ∣ 3^m * (2^(M-j₁) - 2^(M-j₂))` ⇒ `3 ∣ (2^(M-j₁) - 2^(M-j₂))`!
        have hdvd3 : (3 : ℤ) ∣ (((2 : ℤ) ^ (M - j₁)) - ((2 : ℤ) ^ (M - j₂))) := by
          have hcast : (((3 ^ m : ℕ) * (((2 : ℤ) ^ (M - j₁)) - ((2 : ℤ) ^ (M - j₂))) : ℤ) : ZMod (3 ^ (m + 1))) = 0 := by
            push_cast; exact hmul2
          have hdvd_all : ((3 ^ (m + 1) : ℕ) : ℤ) ∣ (3 ^ m : ℤ) * ((2 : ℤ) ^ (M - j₁) - (2 : ℤ) ^ (M - j₂)) := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (m + 1))).mp hcast
            simpa using this
          rw [Nat.cast_pow, pow_succ] at hdvd_all
          exact (mul_dvd_mul_iff_left (by positivity : ((3 : ℤ) ^ m) ≠ 0)).mp (by simpa [mul_comm] using hdvd_all)
        -- In `ℤ`, `2^a ≡ (-1)^a (mod 3)`, so `3 ∣ (2^a - 2^b) ↔ a % 2 = b % 2`!
        have h2mod3 : ∀ a : ℕ, ((2 : ℤ) ^ a) % 3 = if a % 2 = 0 then 1 else 2 := fun a => by
          induction a with
          | zero => decide
          | succ a iha =>
            rw [pow_succ, Int.mul_emod, iha]
            by_cases ha : a % 2 = 0
            · rw [ite_eq_left ha, ite_eq_right (by omega : ¬ (a + 1) % 2 = 0)]; norm_num
            · rw [ite_eq_right ha, ite_eq_left (by omega : (a + 1) % 2 = 0)]; norm_num
        have hmod_eq : ((2 : ℤ) ^ (M - j₁)) % 3 = ((2 : ℤ) ^ (M - j₂)) % 3 := by
          rcases hdvd3 with ⟨q, hq⟩; omega
        rw [h2mod3, h2mod3] at hmod_eq
        have hsub_par : (M - j₁) % 2 = (M - j₂) % 2 := by
          by_cases h1 : (M - j₁) % 2 = 0 <;> by_cases h2 : (M - j₂) % 2 = 0
          · omega
          · rw [ite_eq_left h1, ite_eq_right h2] at hmod_eq; norm_num at hmod_eq
          · rw [ite_eq_right h1, ite_eq_left h2] at hmod_eq; norm_num at hmod_eq
          · omega
        have hj1M : j₁ ≤ M := le_max_left _ _
        have hj2M : j₂ ≤ M := le_max_right _ _
        omega
      -- Helper: summing `2^(-(j+1))` over `j ∈ Ico (a+1) L` of ONE parity `p` is `≤ (2/3) * 2^(-(a+1))`!
      have htail_par : ∀ (a p : ℕ),
          ∑ j ∈ (Finset.Ico (a + 1) L).filter (fun j => j % 2 = p), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤
            (2 / 3 : ℝ) * (2 : ℝ) ^ (-((a + 1 : ℕ) : ℤ)) := by
        intro a p
        have hshift :
            ∑ j ∈ (Finset.Ico (a + 1) L).filter (fun j => j % 2 = p), (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) =
            (2 : ℝ) ^ (-((a + 1 : ℕ) : ℤ)) *
              ∑ t ∈ (Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p), (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - (a + 1)) ?_ ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjI, hp⟩
            rcases Finset.mem_Ico.mp hjI with ⟨hlo, hhi⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hlo]⟩
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).1
            have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).1
            omega
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htR, hp⟩
            have htlt : t < L - (a + 1) := Finset.mem_range.mp htR
            refine ⟨t + (a + 1), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩, by omega⟩
          · intro j hj
            have hlo : a + 1 ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
            rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← mul_inv, ← pow_add]
            congr 2; omega
        rw [hshift, mul_comm (2 / 3 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        -- All `t` with `(t + (a + 1)) % 2 = p` have the SAME `t % 2`, so `t ↦ t / 2` is injective!
        have hinj : Set.InjOn (fun t => t / 2) ((Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p)) := by
          intro t₁ ht₁ t₂ ht₂ hdiv
          dsimp only at hdiv
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          omega
        have hmap : ∀ t ∈ (Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p),
            t / 2 ∈ Finset.range (L - (a + 1)) := fun t ht =>
          Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega)
        have hpt : ∀ t ∈ (Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p),
            (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (t / 2)) := fun t _ => by
          have hpow : (2 : ℝ) ^ (2 * (t / 2) + 1) ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hrew : (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (t / 2)) = ((2 : ℝ) ^ (2 * (t / 2) + 1))⁻¹ := by
            rw [one_div, one_div, inv_pow, ← mul_inv, pow_succ', pow_mul]; norm_num
          rw [zpow_neg, zpow_natCast, hrew]; exact inv_anti₀ (by positivity) hpow
        calc ∑ t ∈ (Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p), (2 : ℝ) ^ (-((t + 1 : ℕ) : ℤ))
            ≤ ∑ t ∈ (Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p), (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ (t / 2)) :=
              Finset.sum_le_sum hpt
          _ = ∑ q ∈ ((Finset.range (L - (a + 1))).filter (fun t => (t + (a + 1)) % 2 = p)).image (fun t => t / 2),
                (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ q) :=
              (Finset.sum_image (f := fun q => (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ q)) (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ q ∈ Finset.range (L - (a + 1)), (1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ q) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) (fun _ _ _ => by positivity)
          _ ≤ 2 / 3 := by
              rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
              have hrew : (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ (L - (a + 1)) - 1) / (1 / 4 - 1)) =
                  (2 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (L - (a + 1))) := by ring
              rw [hrew]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (L - (a + 1)) by positivity]
      -- Group the LHS over `H' = H.erase (H.sup id)`!
      set S_prev := ((Finset.range L).powersetCard m).filter (fun H' => Mmod m H' = proj c')
      set S_curr := ((Finset.range L).powersetCard (m + 1)).filter (fun H => Mmod (m + 1) H = c')
      have hgroup :
          ∑ H ∈ S_curr, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) =
          ∑ H' ∈ S_prev, ∑ j ∈ (Finset.Ico (H'.sup id + 1) L).filter (fun j => Mmod (m + 1) (insert j H') = c'),
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_sigma']
        symm
        refine Finset.sum_bij (fun p _ => insert p.2 p.1) ?_ ?_ ?_ ?_
        · rintro ⟨H', j⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hH', hj⟩
          dsimp only at hH' hj
          rcases Finset.mem_filter.mp hH' with ⟨hH'p, _⟩
          rcases Finset.mem_powersetCard.mp hH'p with ⟨hsub, hcard⟩
          rcases Finset.mem_filter.mp hj with ⟨hjI, hM⟩
          rcases Finset.mem_Ico.mp hjI with ⟨hlo, hhi⟩
          have hlt : ∀ x ∈ H', x < j := fun x hx => by
            have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
          have hj_not : j ∉ H' := fun h => lt_irrefl j (hlt j h)
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hM⟩
          · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_range.mpr hhi
            · exact hsub hx'
          · rw [Finset.card_insert_of_notMem hj_not, hcard]
        · rintro ⟨H₁, j₁⟩ hp₁ ⟨H₂, j₂⟩ hp₂ heq
          have hmax : ∀ (H' : Finset ℕ) (j : ℕ), H'.sup id < j → (insert j H').sup id = j := fun H' j hlt => by
            rw [Finset.sup_insert]; exact max_eq_left hlt.le
          have hlt1 : H₁.sup id < j₁ := by
            have h := (Finset.mem_sigma.mp hp₁).2; dsimp only at h
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1; omega
          have hlt2 : H₂.sup id < j₂ := by
            have h := (Finset.mem_sigma.mp hp₂).2; dsimp only at h
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1; omega
          have hj_eq : j₁ = j₂ := by
            have h1 := congrArg (fun S => S.sup id) heq
            rwa [hmax H₁ j₁ hlt1, hmax H₂ j₂ hlt2] at h1
          subst hj_eq
          have hnot1 : j₁ ∉ H₁ := fun h => by have := Finset.le_sup (f := id) h; simp only [id] at this; omega
          have hnot2 : j₁ ∉ H₂ := fun h => by have := Finset.le_sup (f := id) h; simp only [id] at this; omega
          have hH_eq : H₁ = H₂ := by
            have := congrArg (fun S => S.erase j₁) heq
            simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
          subst hH_eq; rfl
        · intro H hH
          rcases Finset.mem_filter.mp hH with ⟨hHp, hM⟩
          rcases Finset.mem_powersetCard.mp hHp with ⟨hsub, hcard⟩
          have hne : H.Nonempty := Finset.card_pos.mp (by omega)
          set j := H.max' hne
          have hjH : j ∈ H := Finset.max'_mem H hne
          have hjL : j < L := Finset.mem_range.mp (hsub hjH)
          set H' := H.erase j
          have hH'_sub : H' ⊆ Finset.range L := (Finset.erase_subset j H).trans hsub
          have hH'_card : H'.card = m := by rw [Finset.card_erase_of_mem hjH, hcard]; omega
          have hlt_j : ∀ x ∈ H', x < j := fun x hx => by
            rcases Finset.mem_erase.mp hx with ⟨hne_x, hxH⟩
            have hle := Finset.le_max' H x hxH
            omega
          have hsup_lt : H'.sup id < j := by
            have hne' : H'.Nonempty := Finset.card_pos.mp (by omega)
            rcases Finset.exists_mem_eq_sup H' hne' id with ⟨x, hx, hsup⟩
            rw [hsup]; exact hlt_j x hx
          have hH'_M : Mmod m H' = proj c' := by
            have h1 := congrArg proj hM
            rw [← Finset.insert_erase hjH, hM_insert H' j hH'_card hlt_j] at h1
            have h3m0 : proj ((3 : ZMod (3 ^ (m + 1))) ^ m) = 0 := by
              rw [map_pow, map_ofNat, show (3 : ZMod (3 ^ m)) = ((3 : ℕ) : ZMod (3 ^ m)) by rfl, ← Nat.cast_pow, ZMod.natCast_self]
            rw [map_add, map_mul, h3m0, zero_mul, add_zero, hproj_M H'] at h1
            exact h1
          refine ⟨⟨H', j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hH'_sub, hH'_card⟩, hH'_M⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, hjL⟩, by dsimp only; rwa [Finset.insert_erase hjH]⟩⟩,
            Finset.insert_erase hjH⟩
        · rintro ⟨H', j⟩ hp
          have hlo : H'.sup id < j := by
            have h := (Finset.mem_sigma.mp hp).2; dsimp only at h
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1; omega
          have hmax : (insert j H').sup id = j := by rw [Finset.sup_insert]; exact max_eq_left hlo.le
          rw [hmax]
      rw [hgroup]
      have hinner_le : ∀ H' ∈ S_prev,
          ∑ j ∈ (Finset.Ico (H'.sup id + 1) L).filter (fun j => Mmod (m + 1) (insert j H') = c'),
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤
          (2 / 3 : ℝ) * (2 : ℝ) ^ (-((H'.sup id + 1 : ℕ) : ℤ)) := by
        intro H' hH'
        have hH'_card : H'.card = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH').1).2
        set T := (Finset.Ico (H'.sup id + 1) L).filter (fun j => Mmod (m + 1) (insert j H') = c')
        by_cases hT : T.Nonempty
        · rcases hT with ⟨j₀, hj₀⟩
          have hsub : T ⊆ (Finset.Ico (H'.sup id + 1) L).filter (fun j => j % 2 = j₀ % 2) := by
            intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjI, hMj⟩
            rcases Finset.mem_filter.mp hj₀ with ⟨hj₀I, hMj₀⟩
            have hlt_j : ∀ x ∈ H', x < j := fun x hx => by
              have := Finset.le_sup (f := id) hx; simp only [id] at this; have := (Finset.mem_Ico.mp hjI).1; omega
            have hlt_j₀ : ∀ x ∈ H', x < j₀ := fun x hx => by
              have := Finset.le_sup (f := id) hx; simp only [id] at this; have := (Finset.mem_Ico.mp hj₀I).1; omega
            exact Finset.mem_filter.mpr ⟨hjI, hparity_unique H' j j₀ hH'_card hlt_j hlt_j₀ hMj hMj₀⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (htail_par (H'.sup id) (j₀ % 2))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty]; positivity
      calc ∑ H' ∈ S_prev, ∑ j ∈ (Finset.Ico (H'.sup id + 1) L).filter (fun j => Mmod (m + 1) (insert j H') = c'),
              (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))
          ≤ ∑ H' ∈ S_prev, (2 / 3 : ℝ) * (2 : ℝ) ^ (-((H'.sup id + 1 : ℕ) : ℤ)) := Finset.sum_le_sum hinner_le
        _ = (2 / 3 : ℝ) * ∑ H' ∈ S_prev, (2 : ℝ) ^ (-((H'.sup id + 1 : ℕ) : ℤ)) := by rw [← Finset.mul_sum]
        _ ≤ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_left (ih (proj c')) (by norm_num)
        _ = (2 / 3 : ℝ) ^ (m + 1) := by rw [pow_succ']
  -- Relate `-(subsetWordNum L H : ZMod (3^d)) = c` to `Mmod d H = -(u2 d)^(L - 1) * c`!
  by_cases hL0 : L = 0
  · subst hL0; unfold geomGapWeight
    have hemp : (Finset.range 0).powersetCard d = ∅ := by rw [Finset.powersetCard_eq_empty]; simp; omega
    rw [hemp]; simp; positivity
  · have hcast_N : ∀ H ∈ (Finset.range L).powersetCard d,
        ((subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (2 : ZMod (3 ^ d)) ^ (L - 1) * Mmod d H := by
      intro H hH
      have hsub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp hH).1
      unfold subsetWordNum; push_cast
      dsimp only [Mmod]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ L - 1 := by have := Finset.mem_range.mp (hsub hj); omega
      have h2eq : (2 : ZMod (3 ^ d)) ^ (L - 1) * (u2 d) ^ j = (2 : ZMod (3 ^ d)) ^ (L - 1 - j) := by
        have hsplit : L - 1 = (L - 1 - j) + j := (Nat.sub_add_cancel hj_le).symm
        conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow, hu2_mul d, one_pow, mul_one]
      calc (3 : ZMod (3 ^ d)) ^ ((H.filter (· < j)).card) * (2 : ZMod (3 ^ d)) ^ (L - 1 - j)
          = (3 : ZMod (3 ^ d)) ^ ((H.filter (· < j)).card) * ((2 : ZMod (3 ^ d)) ^ (L - 1) * (u2 d) ^ j) := by rw [h2eq]
        _ = (2 : ZMod (3 ^ d)) ^ (L - 1) * ((3 : ZMod (3 ^ d)) ^ ((H.filter (· < j)).card) * (u2 d) ^ j) := by ring
    set c' : ZMod (3 ^ d) := -((u2 d) ^ (L - 1) * c)
    have hfilt_eq :
        ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c) =
        ((Finset.range L).powersetCard d).filter (fun H => Mmod d H = c') := by
      refine Finset.filter_congr fun H hH => ?_
      rw [hcast_N H hH]
      have h2u : (u2 d) ^ (L - 1) * (2 : ZMod (3 ^ d)) ^ (L - 1) = 1 := by
        rw [← mul_pow, mul_comm, hu2_mul d, one_pow]
      constructor
      · intro h
        have h1 := congrArg (fun x => -((u2 d) ^ (L - 1) * x)) h
        dsimp only [c']
        calc Mmod d H = 1 * Mmod d H := (one_mul _).symm
          _ = ((u2 d) ^ (L - 1) * (2 : ZMod (3 ^ d)) ^ (L - 1)) * Mmod d H := by rw [h2u]
          _ = -((u2 d) ^ (L - 1) * -((2 : ZMod (3 ^ d)) ^ (L - 1) * Mmod d H)) := by ring
          _ = -((u2 d) ^ (L - 1) * c) := h1
      · intro h
        dsimp only [c'] at h
        calc -((2 : ZMod (3 ^ d)) ^ (L - 1) * Mmod d H)
            = -((2 : ZMod (3 ^ d)) ^ (L - 1) * -((u2 d) ^ (L - 1) * c)) := by rw [h]
          _ = ((u2 d) ^ (L - 1) * (2 : ZMod (3 ^ d)) ^ (L - 1)) * c := by ring
          _ = c := by rw [h2u, one_mul]
    unfold geomGapWeight; rw [hfilt_eq]
    exact hgen d hd c'

/-- 2-Adic Bijection Residue-Energy Bound on `B_{L, r'}` (`Wave 277B Theorem 1A Step 3`):
for every `r' ≤ L` and every `s₀ : ZMod (2^L)`, `∑_{n ≡ s₀ [2^L]} ‖solBCoeff L r' n‖^2 ≤ 2^(-(L - r'))`! -/
private theorem solB_residue_energy_le (L r' : ℕ) (hr' : r' ≤ L) (s₀ : ZMod (2 ^ L)) :
    ∑ n ∈ (solBSupp L r').filter (fun n : ℤ => (n : ZMod (2 ^ L)) = s₀), ‖solBCoeff L r' n‖ ^ 2 ≤
      (2 : ℝ) ^ (-((L - r' : ℕ) : ℤ)) := by
  set S_res := (solBSupp L r').filter (fun n : ℤ => (n : ZMod (2 ^ L)) = s₀)
  rw [← trigPoly_parseval S_res (solBCoeff L r')]
  -- Prove pointwise `‖∑ n ∈ S_res, solBCoeff L r' n * ePhase (n * φ)‖ ≤ 2^(-(L - r')/2)`!
  have hpt_norm : ∀ φ : ℝ,
      ‖∑ n ∈ S_res, solBCoeff L r' n * ePhase ((n : ℝ) * φ)‖ ≤ (2 : ℝ) ^ (-((L - r' : ℕ) : ℝ) / 2) := by
    intro φ
    -- Expand `solBCoeff L r' n` and swap the sum over `n ∈ S_res` inside `(k, J₂, J₁)`!
    have hexpand :
        ∑ n ∈ S_res, solBCoeff L r' n * ePhase ((n : ℝ) * φ) =
        (((2 : ℝ) ^ (-((L + r' : ℝ) / 2)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (r' + 1),
            ∑ J₂ ∈ (Finset.range r').powersetCard k,
              ∑ J₁ ∈ ((Finset.range L).powersetCard k).filter
                (fun J₁ => (((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ZMod (2 ^ L)) = s₀),
                ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ) := by
      unfold solBCoeff
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hdist_k : ∀ n : ℤ,
          (∑ k ∈ Finset.range (r' + 1),
            ∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range r').powersetCard k,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then (1 : ℂ) else 0) * ePhase ((n : ℝ) * φ) =
          ∑ k ∈ Finset.range (r' + 1),
            (∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range r').powersetCard k,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then (1 : ℂ) else 0) * ePhase ((n : ℝ) * φ) :=
        fun n => Finset.sum_mul _ _ _
      simp_rw [hdist_k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hclean :
          ∑ n ∈ S_res,
            (∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range r').powersetCard k,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then (1 : ℂ) else 0) * ePhase ((n : ℝ) * φ) =
          ∑ J₂ ∈ (Finset.range r').powersetCard k,
            ∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ n ∈ S_res,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then ePhase ((n : ℝ) * φ) else 0 := by
        have hdist : ∀ n : ℤ,
            (∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range r').powersetCard k,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then (1 : ℂ) else 0) * ePhase ((n : ℝ) * φ) =
            ∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range r').powersetCard k,
                if (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) = n then ePhase ((n : ℝ) * φ) else 0 := fun n => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₂ _ => by split_ifs <;> simp
        simp_rw [hdist]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext J₁; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hclean]
      refine Finset.sum_congr rfl fun J₂ hJ₂ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun J₁ hJ₁ => ?_
      set n₀ : ℤ := (subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ)
      have hn₀_supp : n₀ ∈ solBSupp L r' := by
        have h1 := subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₁).1
        have h2 := subsetWordNum_lt_six_pow r' (Finset.mem_powersetCard.mp hJ₂).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hite_sum : ∑ n ∈ S_res, (if n₀ = n then ePhase ((n : ℝ) * φ) else 0) =
          if n₀ ∈ S_res then ePhase ((n₀ : ℝ) * φ) else 0 := by
        have hsym : ∀ n, (if n₀ = n then ePhase ((n : ℝ) * φ) else 0) = (if n = n₀ then ePhase ((n : ℝ) * φ) else 0) := fun n => by
          by_cases h : n₀ = n
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        simp_rw [hsym]; rw [Finset.sum_ite_eq' S_res n₀]
      rw [hite_sum]
      have hmem_iff : n₀ ∈ S_res ↔ (n₀ : ZMod (2 ^ L)) = s₀ := by
        dsimp only [S_res]; rw [Finset.mem_filter]; exact and_iff_right hn₀_supp
      by_cases hm : (n₀ : ZMod (2 ^ L)) = s₀
      · rw [ite_eq_left (hmem_iff.mpr hm), ite_eq_left hm]
      · rw [ite_eq_right (fun h => hm (hmem_iff.mp h)), ite_eq_right hm]
    rw [hexpand, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    -- For each `(k, J₂)`, the inner filter over `J₁` has card `≤ 1` by `subsetWordNum_injOn_mod_two_pow`!
    have hinner_norm : ∀ k ∈ Finset.range (r' + 1), ∀ J₂ ∈ (Finset.range r').powersetCard k,
        ‖∑ J₁ ∈ ((Finset.range L).powersetCard k).filter
            (fun J₁ => (((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ZMod (2 ^ L)) = s₀),
            ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ)‖ ≤ 1 := by
      intro k _ J₂ _
      set F := ((Finset.range L).powersetCard k).filter
        (fun J₁ => (((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ZMod (2 ^ L)) = s₀)
      have hcard_le1 : F.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB => by
        rcases Finset.mem_filter.mp hA with ⟨hAp, hAm⟩
        rcases Finset.mem_filter.mp hB with ⟨hBp, hBm⟩
        have hzero : (((subsetWordNum L A : ℤ) - (subsetWordNum L B : ℤ) : ℤ) : ZMod (2 ^ L)) = 0 := by
          have hsub : ((subsetWordNum L A : ℤ) - (subsetWordNum r' J₂ : ℤ)) -
              ((subsetWordNum L B : ℤ) - (subsetWordNum r' J₂ : ℤ)) =
              (subsetWordNum L A : ℤ) - (subsetWordNum L B : ℤ) := by ring
          rw [← hsub, Int.cast_sub, hAm, hBm, sub_self]
        have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ ((subsetWordNum L A : ℤ) - (subsetWordNum L B : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ L)).mp hzero
        exact subsetWordNum_injOn_mod_two_pow hAp hBp hdvd
      calc ‖∑ J₁ ∈ F, ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ)‖
          ≤ ∑ J₁ ∈ F, ‖ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ)‖ := norm_sum_le _ _
        _ = (F.card : ℝ) := by simp [norm_ePhase]
        _ ≤ 1 := by exact_mod_cast hcard_le1
    have htot_norm :
        ‖∑ k ∈ Finset.range (r' + 1), ∑ J₂ ∈ (Finset.range r').powersetCard k,
          ∑ J₁ ∈ ((Finset.range L).powersetCard k).filter
            (fun J₁ => (((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ZMod (2 ^ L)) = s₀),
            ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ)‖ ≤ (2 : ℝ) ^ r' := by
      calc ‖_‖ ≤ ∑ k ∈ Finset.range (r' + 1),
            ‖∑ J₂ ∈ (Finset.range r').powersetCard k,
              ∑ J₁ ∈ ((Finset.range L).powersetCard k).filter
                (fun J₁ => (((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ZMod (2 ^ L)) = s₀),
                ePhase ((((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ) : ℤ) : ℝ) * φ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (r' + 1), ∑ J₂ ∈ (Finset.range r').powersetCard k, (1 : ℝ) :=
            Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans (Finset.sum_le_sum fun J₂ hJ₂ => hinner_norm k hk J₂ hJ₂)
        _ = ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_range]
        _ = (2 : ℝ) ^ r' := by exact_mod_cast Nat.sum_range_choose r'
    calc (2 : ℝ) ^ (-((L + r' : ℝ) / 2)) * ‖_‖
        ≤ (2 : ℝ) ^ (-((L + r' : ℝ) / 2)) * (2 : ℝ) ^ r' := mul_le_mul_of_nonneg_left htot_norm (by positivity)
      _ = (2 : ℝ) ^ (-((L - r' : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) r', ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; rw [Nat.cast_sub hr']; ring
  have hsq_le : ∀ φ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ n ∈ S_res, solBCoeff L r' n * ePhase ((n : ℝ) * φ)‖ ^ 2 ≤ (2 : ℝ) ^ (-((L - r' : ℕ) : ℤ)) := by
    intro φ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt_norm φ) 2
    refine h1.trans_eq ?_
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -((L - r' : ℕ) : ℝ) / 2 * (2 : ℕ) = -((L - r' : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
  have hcont : Continuous (fun φ : ℝ => ‖∑ n ∈ S_res, solBCoeff L r' n * ePhase ((n : ℝ) * φ)‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_finset_sum_w280 S_res _ fun n _ => continuous_const.mul ?_
    unfold ePhase
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  calc ∫ φ in (0 : ℝ)..1, ‖∑ n ∈ S_res, solBCoeff L r' n * ePhase ((n : ℝ) * φ)‖ ^ 2
      ≤ ∫ _φ in (0 : ℝ)..1, (2 : ℝ) ^ (-((L - r' : ℕ) : ℤ)) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1)
          intervalIntegrable_const hsq_le
    _ = (2 : ℝ) ^ (-((L - r' : ℕ) : ℤ)) := by simp

/-- **Pillar 2, Theorem 6 (`theorem_sol_unconditional_2_3_pow_d_residue_decay`).**
Unconditional exponential off-diagonal decay across ALL `2^L` residue classes (`Wave 277B Theorem 1A`):
for EVERY `L ≥ 1`, EVERY `0 ≤ d ≤ L`, and EVERY residue class `r : ZMod (2^L)`:
1. `geomGapWeight L d c ≤ (2/3)^d` for all `d ≥ 1` and all `c : ZMod (3^d)`;
2. `resEnergyA0 L d r ≤ (2/3)^d` for EVERY residue class `r : ZMod (2^L)`;
3. `∫ φ in (0:ℝ)..1, ‖solA0 L d ((3 : ℝ) ^ a * φ)‖ ^ 2 ≤ (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d` for all `a : ℕ`! -/
theorem theorem_sol_unconditional_2_3_pow_d_residue_decay :
    (∀ (L d : ℕ), 1 ≤ d → ∀ (c : ZMod (3 ^ d)), geomGapWeight L d c ≤ (2 / 3 : ℝ) ^ d) ∧
    (∀ (L d : ℕ), 1 ≤ L → d ≤ L → ∀ (r : ZMod (2 ^ L)), resEnergyA0 L d r ≤ (2 / 3 : ℝ) ^ d) ∧
    (∀ (L d a : ℕ), 1 ≤ L → d ≤ L →
      ∫ φ in (0 : ℝ)..1, ‖solA0 L d ((3 : ℝ) ^ a * φ)‖ ^ 2 ≤ (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d) := by
  have hres : ∀ (L d : ℕ), 1 ≤ L → d ≤ L → ∀ (r : ZMod (2 ^ L)), resEnergyA0 L d r ≤ (2 / 3 : ℝ) ^ d := by
    intro L d _ hdL r
    by_cases hd0 : d = 0
    · subst hd0
      -- When `d = 0`, `solA0Coeff L 0 m = solBCoeff L L m` and `solA0Supp L 0 = solBSupp L L`!
      have hcoef : ∀ m : ℤ, solA0Coeff L 0 m = solBCoeff L L m := fun m => by
        unfold solA0Coeff solBCoeff
        have h2 : (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) = (((2 : ℝ) ^ (-((L + L : ℝ) / 2)) : ℝ) : ℂ) := by
          congr 1; rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num),
            show ((L + L : ℝ) / 2) = (L : ℝ) by ring, Real.rpow_natCast]
        rw [h2]; congr 1
        refine Finset.sum_congr (by simp) fun k _ =>
          Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun J₂ _ => by simp
      have hsupp : solA0Supp L 0 = solBSupp L L := by unfold solA0Supp solBSupp; simp
      unfold resEnergyA0; rw [hsupp]
      simp_rw [hcoef]
      simpa using solB_residue_energy_le L L le_rfl r
    · have hd1 : 1 ≤ d := by omega
      -- Step 2: Exact `H ⊔ T` factorization of `solA0Coeff L d m`!
      have hHT_factor : ∀ m : ℤ,
          solA0Coeff L d m =
            ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
              (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
                solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) := by
        intro m
        -- Exact bijection on `J₂ ∈ powersetCard (k + d) (range L)` splitting into `H` (first `d` elements) and shifted `T`!
        have hword_HT : ∀ (H : Finset ℕ) (T : Finset ℕ),
            H ∈ (Finset.range L).powersetCard d → T ⊆ Finset.range (L - 1 - H.sup id) →
            subsetWordNum L (H ∪ T.image (· + (H.sup id + 1))) =
              subsetWordNum L H + 3 ^ d * subsetWordNum (L - 1 - H.sup id) T := by
          intro H T hH hT
          have hH_card : H.card = d := (Finset.mem_powersetCard.mp hH).2
          have hH_sub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp hH).1
          have hdisj : Disjoint H (T.image (· + (H.sup id + 1))) := by
            rw [Finset.disjoint_left]; intro x hxH hxT
            rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
            have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
          have hlt_HT : ∀ h ∈ H, ∀ x ∈ T.image (· + (H.sup id + 1)), h < x := by
            intro h hh x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
            have := Finset.le_sup (f := id) hh; simp only [id] at this; omega
          unfold subsetWordNum; rw [Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun h hh => ?_
            have hfeq : (H ∪ T.image (· + (H.sup id + 1))).filter (· < h) = H.filter (· < h) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_union]; constructor
              · rintro ⟨hyH | hyT, hlt⟩
                · exact ⟨hyH, hlt⟩
                · exact False.elim (lt_asymm (hlt_HT h hh y hyT) hlt)
              · rintro ⟨hyH, hlt⟩; exact ⟨Or.inl hyH, hlt⟩
            rw [hfeq]
          · rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hfeq : (H ∪ T.image (· + (H.sup id + 1))).filter (· < t + (H.sup id + 1)) =
                H ∪ (T.filter (· < t)).image (· + (H.sup id + 1)) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]; constructor
              · rintro ⟨hyH | ⟨s, hs, rfl⟩, hlt⟩
                · exact Or.inl hyH
                · exact Or.inr ⟨s, ⟨hs, by omega⟩, rfl⟩
              · rintro (hyH | ⟨s, ⟨hs, hlt⟩, rfl⟩)
                · exact ⟨Or.inl hyH, hlt_HT y hyH _ (Finset.mem_image_of_mem _ ht)⟩
                · exact ⟨Or.inr ⟨s, hs, rfl⟩, by omega⟩
            have hdisj2 : Disjoint H ((T.filter (· < t)).image (· + (H.sup id + 1))) :=
              hdisj.mono_right (Finset.image_subset_image (Finset.filter_subset _ _))
            have hcard_eq : ((H ∪ T.image (· + (H.sup id + 1))).filter (· < t + (H.sup id + 1))).card =
                d + (T.filter (· < t)).card := by
              rw [hfeq, Finset.card_union_of_disjoint hdisj2, hH_card,
                Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            have hexp : L - 1 - (t + (H.sup id + 1)) = (L - 1 - H.sup id) - 1 - t := by omega
            rw [hcard_eq, pow_add, hexp]; ring
        -- Prove the exact `(k, J₂) ↔ (H, k, T)` bijection over `k ∈ range (L + 1 - d)`!
        have hbij_HT : ∀ J₁ ∈ (Finset.range L).powerset,
            ∑ k ∈ Finset.range (L + 1 - d),
              (if J₁.card = k then
                ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0
               else 0) =
            ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
              ∑ k ∈ Finset.range (L - 1 - H.sup id + 1),
                (if J₁.card = k then
                  ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                    if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                        (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0
                 else 0) := by
          intro J₁ _
          -- Simplify both sides by evaluating the `if J₁.card = k`!
          set k := J₁.card
          have hLHS :
              ∑ k' ∈ Finset.range (L + 1 - d),
                (if k = k' then ∑ J₂ ∈ (Finset.range L).powersetCard (k' + d),
                    if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0
                 else 0) =
              if k ≤ L - d then
                ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0
              else 0 := by
            have h1 : ∀ k' : ℕ, (if k = k' then ∑ J₂ ∈ (Finset.range L).powersetCard (k' + d),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0 else 0) =
                (if k' = k then ∑ J₂ ∈ (Finset.range L).powersetCard (k' + d),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0 else 0) :=
              fun k' => by
                by_cases h : k = k'
                · subst h; simp
                · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
            simp_rw [h1, Finset.sum_ite_eq']
            by_cases hk : k ≤ L - d
            · rw [ite_eq_left (Finset.mem_range.mpr (by omega)), ite_eq_left hk]
            · rw [ite_eq_right (fun h => hk (by have := Finset.mem_range.mp h; omega)), ite_eq_right hk]
          have hRHS :
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ∑ k' ∈ Finset.range (L - 1 - H.sup id + 1),
                  (if k = k' then
                    ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k',
                      if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                          (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0
                   else 0) =
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                  if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                      (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun H _ => ?_
            have h1 : ∀ k' : ℕ, (if k = k' then ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k',
                  if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                      (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0 else 0) =
                (if k' = k then ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k',
                  if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                      (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0 else 0) :=
              fun k' => by
                by_cases h : k = k'
                · subst h; simp
                · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
            simp_rw [h1, Finset.sum_ite_eq']
            by_cases hk : k ≤ L - 1 - H.sup id
            · rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
            · rw [ite_eq_right (fun h => hk (by have := Finset.mem_range.mp h; omega))]
              have hemp : (Finset.range (L - 1 - H.sup id)).powersetCard k = ∅ := by
                rw [Finset.powersetCard_eq_empty, Finset.card_range]; omega
              rw [hemp, Finset.sum_empty]
          rw [hLHS, hRHS]
          -- Both sides count the EXACT same pairs! First note when `¬ k ≤ L - d`, every `H` has `L - 1 - H.sup id < k`!
          by_cases hk : k ≤ L - d
          · rw [ite_eq_left hk]
            -- Rewrite the LHS by filtering `J₂` to those satisfying `3^d * N(J₁) - N(J₂) = m`, and RHS similarly via `sum_sigma'`!
            rw [Finset.sum_sigma']
            have hbi_all :
                ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                  (if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) =
                ∑ p ∈ ((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powersetCard k),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) -
                      (subsetWordNum L (p.1 ∪ p.2.image (· + (p.1.sup id + 1))) : ℤ)) = m then (1 : ℂ) else 0 := by
              symm
              refine Finset.sum_bij (fun p _ => p.1 ∪ p.2.image (· + (p.1.sup id + 1))) ?_ ?_ ?_ ?_
              · rintro ⟨H, T⟩ hp
                rcases Finset.mem_sigma.mp hp with ⟨hH, hT⟩
                dsimp only at hH hT
                rcases Finset.mem_powersetCard.mp hH with ⟨hHsub, hHcard⟩
                rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
                have hdisj : Disjoint H (T.image (· + (H.sup id + 1))) := by
                  rw [Finset.disjoint_left]; intro x hxH hxT
                  rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
                  have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
                refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
                · intro x hx; rcases Finset.mem_union.mp hx with hxH | hxT
                  · exact hHsub hxH
                  · rcases Finset.mem_image.mp hxT with ⟨t, ht, rfl⟩
                    have ht_lt : t < L - 1 - H.sup id := Finset.mem_range.mp (hTsub ht)
                    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
                    rcases Finset.exists_mem_eq_sup H hHne id with ⟨h0, hh0, hsup0⟩
                    have hh0_lt : h0 < L := Finset.mem_range.mp (hHsub hh0)
                    simp only [id] at hsup0
                    dsimp only
                    exact Finset.mem_range.mpr (by omega)
                · rw [Finset.card_union_of_disjoint hdisj, hHcard,
                    Finset.card_image_of_injective _ (fun _ _ h => by omega), hTcard]; omega
              · rintro ⟨H₁, T₁⟩ hp₁ ⟨H₂, T₂⟩ hp₂ heq
                rcases Finset.mem_sigma.mp hp₁ with ⟨hH₁, _⟩
                rcases Finset.mem_sigma.mp hp₂ with ⟨hH₂, _⟩
                have hH1_card : H₁.card = d := (Finset.mem_powersetCard.mp hH₁).2
                have hH2_card : H₂.card = d := (Finset.mem_powersetCard.mp hH₂).2
                -- `H₁` is uniquely characterized as the `d` smallest elements of `S := H₁ ∪ T₁'`!
                have hH_eq : H₁ = H₂ := by
                  have hlt1 : ∀ x ∈ H₁, ∀ y ∈ T₁.image (· + (H₁.sup id + 1)), x < y := fun x hx y hy => by
                    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
                    have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                  have hlt2 : ∀ x ∈ H₂, ∀ y ∈ T₂.image (· + (H₂.sup id + 1)), x < y := fun x hx y hy => by
                    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
                    have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                  have hsub12 : H₁ ⊆ H₂ ∨ H₂ ⊆ H₁ := by
                    by_cases hle : H₁.sup id ≤ H₂.sup id
                    · left; intro x hx
                      have hxS : x ∈ H₂ ∪ T₂.image (· + (H₂.sup id + 1)) := heq ▸ Finset.mem_union_left _ hx
                      rcases Finset.mem_union.mp hxS with hx2 | hxT2
                      · exact hx2
                      · rcases Finset.mem_image.mp hxT2 with ⟨t, _, rfl⟩
                        have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                    · right; intro x hx
                      have hxS : x ∈ H₁ ∪ T₁.image (· + (H₁.sup id + 1)) := heq.symm ▸ Finset.mem_union_left _ hx
                      rcases Finset.mem_union.mp hxS with hx1 | hxT1
                      · exact hx1
                      · rcases Finset.mem_image.mp hxT1 with ⟨t, _, rfl⟩
                        have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                  rcases hsub12 with h | h
                  · exact Finset.eq_of_subset_of_card_le h (by omega)
                  · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
                subst hH_eq
                have hdisj1 : Disjoint H₁ (T₁.image (· + (H₁.sup id + 1))) := by
                  rw [Finset.disjoint_left]; intro x hxH hxT
                  rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
                  have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
                have hdisj2 : Disjoint H₁ (T₂.image (· + (H₁.sup id + 1))) := by
                  rw [Finset.disjoint_left]; intro x hxH hxT
                  rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
                  have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
                have himg_eq : T₁.image (· + (H₁.sup id + 1)) = T₂.image (· + (H₁.sup id + 1)) := by
                  have h1 := congrArg (fun S => S \ H₁) heq
                  simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
                have hT_eq : T₁ = T₂ := by
                  ext t; constructor
                  · intro ht
                    have : t + (H₁.sup id + 1) ∈ T₂.image (· + (H₁.sup id + 1)) := himg_eq ▸ Finset.mem_image_of_mem _ ht
                    rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
                  · intro ht
                    have : t + (H₁.sup id + 1) ∈ T₁.image (· + (H₁.sup id + 1)) := himg_eq.symm ▸ Finset.mem_image_of_mem _ ht
                    rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
                subst hT_eq; rfl
              · intro J₂ hJ₂
                rcases Finset.mem_powersetCard.mp hJ₂ with ⟨hsub, hcard⟩
                -- Take `H` = first `d` elements of `J₂.sort (· ≤ ·)`!
                let lst := J₂.sort (· ≤ ·)
                have hlen : lst.length = k + d := by rw [Finset.length_sort, hcard]
                have hnd : lst.Nodup := J₂.sort_nodup (· ≤ ·)
                have hsorted : lst.Pairwise (· < ·) :=
                  ((J₂.pairwise_sort (· ≤ ·)).and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
                let H : Finset ℕ := (lst.take d).toFinset
                have htake_len : (lst.take d).length = d := by rw [List.length_take, hlen]; omega
                have hH_card : H.card = d := by
                  dsimp only [H]; rw [List.toFinset_card_of_nodup hnd.take, htake_len]
                have hH_sub_J2 : H ⊆ J₂ := by
                  intro x hx; have hx' := List.mem_of_mem_take (List.mem_toFinset.mp hx)
                  exact (Finset.mem_sort (· ≤ ·)).mp hx'
                have hH_sub : H ⊆ Finset.range L := hH_sub_J2.trans hsub
                -- Every element of `J₂ \ H` is strictly `> H.sup id`!
                have hgt_H : ∀ y ∈ J₂ \ H, H.sup id < y := by
                  intro y hy
                  rcases Finset.mem_sdiff.mp hy with ⟨hyJ, hyH⟩
                  have hy_lst : y ∈ lst := (Finset.mem_sort (· ≤ ·)).mpr hyJ
                  have hy_not_take : y ∉ lst.take d := fun h => hyH (List.mem_toFinset.mpr h)
                  have hy_drop : y ∈ lst.drop d := by
                    have h1 : y ∈ lst.take d ++ lst.drop d := by rwa [List.take_append_drop]
                    exact (List.mem_append.mp h1).resolve_left hy_not_take
                  have hneH : H.Nonempty := Finset.card_pos.mp (by omega)
                  rcases Finset.exists_mem_eq_sup H hneH id with ⟨h0, hh0, hsup0⟩
                  rw [hsup0]; simp only [id]
                  have hh0_take : h0 ∈ lst.take d := List.mem_toFinset.mp hh0
                  have hpw := List.pairwise_append.mp (by rwa [List.take_append_drop] : (lst.take d ++ lst.drop d).Pairwise (· < ·))
                  exact hpw.2.2 h0 hh0_take y hy_drop
                let T : Finset ℕ := (J₂ \ H).image (fun y => y - (H.sup id + 1))
                have hT_sub : T ⊆ Finset.range (L - 1 - H.sup id) := by
                  intro t ht; rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
                  have hyL : y < L := Finset.mem_range.mp (hsub (Finset.mem_sdiff.mp hy).1)
                  have hgt := hgt_H y hy
                  exact Finset.mem_range.mpr (by omega)
                have hT_card : T.card = k := by
                  dsimp only [T]
                  have hinj : Set.InjOn (fun y => y - (H.sup id + 1)) (J₂ \ H : Finset ℕ) := by
                    intro y₁ hy₁ y₂ hy₂ h
                    dsimp only at h
                    have h1 := hgt_H y₁ (Finset.mem_coe.mp hy₁)
                    have h2 := hgt_H y₂ (Finset.mem_coe.mp hy₂)
                    omega
                  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub_J2, hcard, hH_card]; omega
                have hrecon : H ∪ T.image (· + (H.sup id + 1)) = J₂ := by
                  ext x; simp only [Finset.mem_union, Finset.mem_image, T]; constructor
                  · rintro (hxH | ⟨t, ⟨y, hy, rfl⟩, rfl⟩)
                    · exact hH_sub_J2 hxH
                    · have := hgt_H y hy; rw [Nat.sub_add_cancel (by omega)]; exact (Finset.mem_sdiff.mp hy).1
                  · intro hxJ
                    by_cases hxH : x ∈ H
                    · exact Or.inl hxH
                    · refine Or.inr ⟨x - (H.sup id + 1), ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxH⟩, rfl⟩, ?_⟩
                      have := hgt_H x (Finset.mem_sdiff.mpr ⟨hxJ, hxH⟩); omega
                exact ⟨⟨H, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hH_sub, hH_card⟩,
                  Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩⟩, hrecon⟩
              · intro _ _; rfl
            rw [hbi_all]
            -- Expand both `Finset.sigma` sums via `Finset.sum_sigma`!
            rw [Finset.sum_sigma, Finset.sum_sigma]
            have hpt_H : ∀ H ∈ (Finset.range L).powersetCard d,
                ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                  (if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L (H ∪ T.image (· + (H.sup id + 1))) : ℤ)) = m then (1 : ℂ) else 0) =
                if (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d)) then
                  ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                    if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                        (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0
                else 0 := by
              intro H hH
              by_cases hmod : (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))
              · rw [ite_eq_left hmod]
                have hdvd : ((3 ^ d : ℕ) : ℤ) ∣ (m + (subsetWordNum L H : ℤ)) := by
                  have hz : ((m + (subsetWordNum L H : ℤ) : ℤ) : ZMod (3 ^ d)) = 0 := by
                    rw [Int.cast_add, ← hmod, neg_add_cancel]
                  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ d)).mp hz
                refine Finset.sum_congr rfl fun T hT => ?_
                rw [hword_HT H T hH (Finset.mem_powersetCard.mp hT).1]
                have hiff : (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - ((subsetWordNum L H + 3 ^ d * subsetWordNum (L - 1 - H.sup id) T : ℕ) : ℤ)) = m ↔
                    ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                      (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) := by
                  rcases hdvd with ⟨q, hq⟩
                  have h3pos : (0 : ℤ) < ((3 ^ d : ℕ) : ℤ) := by positivity
                  have hdivq : (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) = q := by
                    rw [hq, Int.mul_ediv_cancel_left q h3pos.ne']
                  rw [hdivq]
                  push_cast at hq ⊢
                  constructor <;> intro h
                  · have hmul : ((3 ^ d : ℕ) : ℤ) * ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                        ((3 ^ d : ℕ) : ℤ) * q := by push_cast; linarith
                    exact Int.eq_of_mul_eq_mul_left h3pos.ne' hmul
                  · have hmul := congrArg (fun x => ((3 ^ d : ℕ) : ℤ) * x) h
                    push_cast at hmul; linarith
                by_cases hcond : ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                    (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)
                · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
                · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]
              · rw [ite_eq_right hmod]
                refine Finset.sum_eq_zero fun T hT => ?_
                rw [hword_HT H T hH (Finset.mem_powersetCard.mp hT).1]
                refine ite_eq_right fun heq => hmod ?_
                have hcast := congrArg (fun x : ℤ => (x : ZMod (3 ^ d))) heq
                have h30 : ((3 ^ d : ℕ) : ZMod (3 ^ d)) = 0 := ZMod.natCast_self (3 ^ d)
                simp only [Nat.cast_mul, Nat.cast_add, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
                  h30, zero_mul, add_zero, zero_sub] at hcast
                simpa [Int.cast_neg] using hcast
            rw [Finset.sum_congr rfl hpt_H, ← Finset.sum_filter]
          · rw [ite_eq_right hk]
            symm; refine Finset.sum_eq_zero fun H hH => ?_
            have hH_card : H.card = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
            have hsup_ge : d - 1 ≤ H.sup id := by
              have hsub_s : H ⊆ Finset.range (H.sup id + 1) := fun x hx =>
                Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hx; simp only [id] at this; omega)
              have hcard_le : H.card ≤ H.sup id + 1 := (Finset.card_le_card hsub_s).trans (by rw [Finset.card_range])
              omega
            have hemp : (Finset.range (L - 1 - H.sup id)).powersetCard k = ∅ := by
              rw [Finset.powersetCard_eq_empty, Finset.card_range]; omega
            rw [hemp, Finset.sum_empty]
        -- Now assemble `solA0Coeff L d m` by summing `hbij_HT` over `J₁ ∈ (range L).powerset`!
        have hLHS_pow :
            ∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k,
              ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                (if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) =
            ∑ J₁ ∈ (Finset.range L).powerset, ∑ k ∈ Finset.range (L + 1 - d),
              if J₁.card = k then
                ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                  if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext J₁; simp [Finset.mem_powersetCard, Finset.mem_powerset]
        have hRHS_pow :
            ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
              ∑ k ∈ Finset.range (L - 1 - H.sup id + 1),
                ∑ J₁ ∈ (Finset.range L).powersetCard k,
                  ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                    (if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                        (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0) =
            ∑ J₁ ∈ (Finset.range L).powerset,
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ∑ k ∈ Finset.range (L - 1 - H.sup id + 1),
                  if J₁.card = k then
                    ∑ T ∈ (Finset.range (L - 1 - H.sup id)).powersetCard k,
                      if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum (L - 1 - H.sup id) T : ℤ)) =
                          (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0
                  else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun H _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext J₁; simp [Finset.mem_powersetCard, Finset.mem_powerset]
        unfold solA0Coeff solBCoeff
        rw [hLHS_pow, Finset.sum_congr rfl hbij_HT, ← hRHS_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H hH => ?_
        have hH_sub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).1
        have hH_ne : H.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2; omega)
        have hsup_lt : H.sup id < L := by
          rcases Finset.exists_mem_eq_sup H hH_ne id with ⟨h0, hh0, hsup0⟩
          rw [hsup0]; exact Finset.mem_range.mp (hH_sub hh0)
        have hpow_eq : (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) =
            (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            (((2 : ℝ) ^ (-(((L : ℝ) + ((L - 1 - H.sup id : ℕ) : ℝ)) / 2)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hsub : ((L - 1 - H.sup id : ℕ) : ℝ) = (L : ℝ) - 1 - ((H.sup id : ℕ) : ℝ) := by
            have h2 : (L - 1 - H.sup id) + (H.sup id + 1) = L := by omega
            have h3 : ((L - 1 - H.sup id : ℕ) : ℝ) + ((H.sup id + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast h2
            push_cast at h3; linarith
          rw [zpow_neg, zpow_natCast, show -((H.sup id + 1 : ℕ) : ℝ) / 2 + -(((L : ℝ) + ((L - 1 - H.sup id : ℕ) : ℝ)) / 2) = -(L : ℝ) by
            rw [hsub]; push_cast; ring, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        rw [hpow_eq, mul_assoc]
      -- Step 3: Cauchy–Schwarz at each `m` using `geomGapWeight L d (m : ZMod (3^d)) ≤ (2/3)^d`!
      have hm_sq : ∀ m : ℤ,
          ‖solA0Coeff L d m‖ ^ 2 ≤
            (2 / 3 : ℝ) ^ d *
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := by
        intro m
        rw [hHT_factor m]
        set F := ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d)))
        have htri : ‖∑ H ∈ F, (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ≤
            ∑ H ∈ F, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) *
              ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
          (fun H => (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2))
          (fun H => ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖)
        have hsq_w : ∑ H ∈ F, ((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2)) ^ 2 = geomGapWeight L d (m : ZMod (3 ^ d)) := by
          unfold geomGapWeight; refine Finset.sum_congr rfl fun H _ => ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show -((H.sup id + 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = -((H.sup id + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
        calc ‖∑ H ∈ F, (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
                solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2
            ≤ (∑ H ∈ F, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) *
                ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ geomGapWeight L d (m : ZMod (3 ^ d)) *
                ∑ H ∈ F, ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := by
              rw [← hsq_w]; exact hcs
          _ ≤ (2 / 3 : ℝ) ^ d *
                ∑ H ∈ F, ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (geomGapWeight_le L d hd1 _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      -- Step 4: Sum over `m ∈ (solA0Supp L d).filter (· ≡ r [2^L])`, swap `H`, apply `solB_residue_energy_le`!
      set M_r := (solA0Supp L d).filter (fun m : ℤ => (m : ZMod (2 ^ L)) = r)
      have hswap :
          ∑ m ∈ M_r, ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
            ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 =
          ∑ H ∈ (Finset.range L).powersetCard d,
            ∑ m ∈ M_r.filter (fun m : ℤ => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
              ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      have hH_bound : ∀ H ∈ (Finset.range L).powersetCard d,
          ∑ m ∈ M_r.filter (fun m : ℤ => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
            ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 ≤
          (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) := by
        intro H hH
        set r' := L - 1 - H.sup id
        have hH_sub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp hH).1
        have hH_ne : H.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp hH).2; omega)
        have hsup_lt : H.sup id < L := by
          rcases Finset.exists_mem_eq_sup H hH_ne id with ⟨h0, hh0, hsup0⟩
          rw [hsup0]; exact Finset.mem_range.mp (hH_sub hh0)
        have hr'_le : r' ≤ L := by dsimp only [r']; omega
        have hcop3 : Nat.Coprime (3 ^ d) (2 ^ L) := ((by decide : Nat.Coprime 3 2).pow_left d).pow_right L
        have h3unit : IsUnit ((3 ^ d : ℕ) : ZMod (2 ^ L)) := (ZMod.isUnit_iff_coprime (3 ^ d) (2 ^ L)).mpr hcop3
        set s₀ : ZMod (2 ^ L) := ((3 ^ d : ℕ) : ZMod (2 ^ L))⁻¹ * (r + (subsetWordNum L H : ZMod (2 ^ L)))
        set M_H := M_r.filter (fun m : ℤ => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d)))
        -- For every `m ∈ M_H`, `n := (m + N(H)) / 3^d` satisfies `3^d * n = m + N(H)`, so `m ↦ n` is injective and maps into `n ≡ s₀ [2^L]`!
        have hdiv_exact : ∀ m ∈ M_H,
            ((3 ^ d : ℕ) : ℤ) * ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) = m + (subsetWordNum L H : ℤ) := by
          intro m hm
          have hmod := (Finset.mem_filter.mp hm).2
          have hz : ((m + (subsetWordNum L H : ℤ) : ℤ) : ZMod (3 ^ d)) = 0 := by
            rw [Int.cast_add, ← hmod, neg_add_cancel]
          exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ d)).mp hz)
        have hinj : Set.InjOn (fun m : ℤ => (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) M_H := by
          intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          have h1 := hdiv_exact m₁ hm₁
          have h2 := hdiv_exact m₂ hm₂
          rw [h] at h1; linarith
        -- Restrict to `m` where `solBCoeff ≠ 0`, which forces `n ∈ solBSupp L r'`!
        set M_H_nz := M_H.filter (fun m => ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) ∈ solBSupp L r')
        have hzero_out : ∀ m ∈ M_H, ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) ∉ solBSupp L r' →
            ‖solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 = 0 := by
          intro m _ hnot
          have hcoef0 : solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) = 0 := by
            unfold solBCoeff
            have hsum0 : ∑ k ∈ Finset.range (r' + 1), ∑ J₁ ∈ (Finset.range L).powersetCard k,
                ∑ J₂ ∈ (Finset.range r').powersetCard k,
                  (if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum r' J₂ : ℤ)) =
                      (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun J₁ hJ₁ => Finset.sum_eq_zero fun J₂ hJ₂ => ?_
              refine ite_eq_right fun heq => hnot ?_
              rw [← heq]
              have h1 := subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₁).1
              have h2 := subsetWordNum_lt_six_pow r' (Finset.mem_powersetCard.mp hJ₂).1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [hsum0, mul_zero]
          rw [hcoef0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        have hfilt_eq : ∑ m ∈ M_H, ‖solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 =
            ∑ m ∈ M_H_nz, ‖solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
          have hnotS : ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) ∉ solBSupp L r' := fun h =>
            hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
          exact hzero_out m hm hnotS
        have hmap_sub : M_H_nz.image (fun m : ℤ => (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)) ⊆
            (solBSupp L r').filter (fun n : ℤ => (n : ZMod (2 ^ L)) = s₀) := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rcases Finset.mem_filter.mp hm with ⟨hmH, hnSupp⟩
          refine Finset.mem_filter.mpr ⟨hnSupp, ?_⟩
          have hm_r : (m : ZMod (2 ^ L)) = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hmH).1).2
          have hcast := congrArg (fun x : ℤ => (x : ZMod (2 ^ L))) (hdiv_exact m hmH)
          simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, hm_r] at hcast
          have h3inv : ((3 ^ d : ℕ) : ZMod (2 ^ L))⁻¹ * ((3 ^ d : ℕ) : ZMod (2 ^ L)) = 1 := by
            rw [mul_comm]; exact ZMod.mul_inv_of_unit ((3 ^ d : ℕ) : ZMod (2 ^ L)) h3unit
          dsimp only [s₀]
          calc (((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ) : ℤ) : ZMod (2 ^ L))
              = (((3 ^ d : ℕ) : ZMod (2 ^ L))⁻¹ * ((3 ^ d : ℕ) : ZMod (2 ^ L))) * _ := by rw [h3inv, one_mul]
            _ = ((3 ^ d : ℕ) : ZMod (2 ^ L))⁻¹ * (r + (subsetWordNum L H : ZMod (2 ^ L))) := by rw [mul_assoc, hcast]
        have hL_sub_r' : L - r' = H.sup id + 1 := by dsimp only [r']; omega
        calc ∑ m ∈ M_H, ‖solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2
            = ∑ m ∈ M_H_nz, ‖solBCoeff L r' ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := hfilt_eq
          _ = ∑ n ∈ M_H_nz.image (fun m : ℤ => (m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ)), ‖solBCoeff L r' n‖ ^ 2 :=
              (Finset.sum_image (f := fun n => ‖solBCoeff L r' n‖ ^ 2)
                (fun x hx y hy h => hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)).symm
          _ ≤ ∑ n ∈ (solBSupp L r').filter (fun n : ℤ => (n : ZMod (2 ^ L)) = s₀), ‖solBCoeff L r' n‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ => sq_nonneg _)
          _ ≤ (2 : ℝ) ^ (-((L - r' : ℕ) : ℤ)) := solB_residue_energy_le L r' hr'_le s₀
          _ = (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) := by rw [hL_sub_r']
      -- Step 5: 4-line combinatorial injection proving `∑_{|H|=d} 2^(-(H.sup id + 1)) ≤ 1`!
      have hnegbin : ∑ H ∈ (Finset.range L).powersetCard d, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) ≤ 1 := by
        have hnat_sum : ∑ H ∈ (Finset.range L).powersetCard d, 2 ^ (L - 1 - H.sup id) ≤ 2 ^ L := by
          have hcard_sig :
              (((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powerset)).card =
              ∑ H ∈ (Finset.range L).powersetCard d, 2 ^ (L - 1 - H.sup id) := by
            rw [Finset.card_sigma]
            refine Finset.sum_congr rfl fun H _ => by rw [Finset.card_powerset, Finset.card_range]
          rw [← hcard_sig]
          -- Use `Finset.card_le_card_of_injOn` cleanly!
          have hcard_le := Finset.card_le_card_of_injOn
            (f := fun p : (_ : Finset ℕ) × Finset ℕ => p.1 ∪ p.2.image (· + (p.1.sup id + 1)))
            (s := ((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powerset))
            (t := (Finset.range L).powerset)
            (fun p hp => by
              rcases Finset.mem_sigma.mp hp with ⟨hH, hT⟩
              rcases Finset.mem_powersetCard.mp hH with ⟨hHsub, hHcard⟩
              have hTsub := Finset.mem_powerset.mp hT
              refine Finset.mem_powerset.mpr fun x hx => ?_
              rcases Finset.mem_union.mp hx with hxH | hxT
              · exact hHsub hxH
              · rcases Finset.mem_image.mp hxT with ⟨t, ht, rfl⟩
                have := Finset.mem_range.mp (hTsub ht)
                have hne : p.1.Nonempty := Finset.card_pos.mp (by omega)
                rcases Finset.exists_mem_eq_sup p.1 hne id with ⟨h0, hh0, hsup0⟩
                have := Finset.mem_range.mp (hHsub hh0)
                exact Finset.mem_range.mpr (by omega))
            (fun p₁ hp₁ p₂ hp₂ heq => by
              dsimp only at heq
              rcases Finset.mem_sigma.mp hp₁ with ⟨hH₁, _⟩
              rcases Finset.mem_sigma.mp hp₂ with ⟨hH₂, _⟩
              have hH1_card : p₁.1.card = d := (Finset.mem_powersetCard.mp hH₁).2
              have hH2_card : p₂.1.card = d := (Finset.mem_powersetCard.mp hH₂).2
              have hH_eq : p₁.1 = p₂.1 := by
                have hsub12 : p₁.1 ⊆ p₂.1 ∨ p₂.1 ⊆ p₁.1 := by
                  by_cases hle : p₁.1.sup id ≤ p₂.1.sup id
                  · left; intro x hx
                    have hxS : x ∈ p₂.1 ∪ p₂.2.image (· + (p₂.1.sup id + 1)) := heq ▸ Finset.mem_union_left _ hx
                    rcases Finset.mem_union.mp hxS with hx2 | hxT2
                    · exact hx2
                    · rcases Finset.mem_image.mp hxT2 with ⟨t, _, rfl⟩
                      have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                  · right; intro x hx
                    have hxS : x ∈ p₁.1 ∪ p₁.2.image (· + (p₁.1.sup id + 1)) := heq.symm ▸ Finset.mem_union_left _ hx
                    rcases Finset.mem_union.mp hxS with hx1 | hxT1
                    · exact hx1
                    · rcases Finset.mem_image.mp hxT1 with ⟨t, _, rfl⟩
                      have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                rcases hsub12 with h | h
                · exact Finset.eq_of_subset_of_card_le h (by omega)
                · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
              rcases p₁ with ⟨H₁, T₁⟩; rcases p₂ with ⟨H₂, T₂⟩
              dsimp only at hH_eq heq; subst hH_eq
              have hdisj1 : Disjoint H₁ (T₁.image (· + (H₁.sup id + 1))) := by
                rw [Finset.disjoint_left]; intro x hxH hxT
                rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
                have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
              have hdisj2 : Disjoint H₁ (T₂.image (· + (H₁.sup id + 1))) := by
                rw [Finset.disjoint_left]; intro x hxH hxT
                rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
                have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
              have himg_eq : T₁.image (· + (H₁.sup id + 1)) = T₂.image (· + (H₁.sup id + 1)) := by
                have h1 := congrArg (fun S => S \ H₁) heq
                simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
              have hT_eq : T₁ = T₂ := by
                ext t; constructor
                · intro ht
                  have : t + (H₁.sup id + 1) ∈ T₂.image (· + (H₁.sup id + 1)) := himg_eq ▸ Finset.mem_image_of_mem _ ht
                  rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
                · intro ht
                  have : t + (H₁.sup id + 1) ∈ T₁.image (· + (H₁.sup id + 1)) := himg_eq.symm ▸ Finset.mem_image_of_mem _ ht
                  rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
              subst hT_eq; rfl)
          simpa [Finset.card_powerset, Finset.card_range] using hcard_le
        have hreal_sum : ∑ H ∈ (Finset.range L).powersetCard d, (2 : ℝ) ^ (L - 1 - H.sup id) ≤ (2 : ℝ) ^ L := by
          exact_mod_cast hnat_sum
        have hmul := mul_le_mul_of_nonneg_left hreal_sum (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℤ)) by positivity)
        have h1 : (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ L = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
        rw [h1, Finset.mul_sum] at hmul
        refine (Finset.sum_congr rfl fun H hH => ?_).trans_le hmul
        have hH_sub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp hH).1
        have hH_ne : H.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp hH).2; omega)
        have hsup_lt : H.sup id < L := by
          rcases Finset.exists_mem_eq_sup H hH_ne id with ⟨h0, hh0, hsup0⟩
          rw [hsup0]; exact Finset.mem_range.mp (hH_sub hh0)
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        have hpow_L : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1 - H.sup id) * (2 : ℝ) ^ (H.sup id + 1) := by
          rw [← pow_add, show L - 1 - H.sup id + (H.sup id + 1) = L by omega]
        rw [hpow_L, mul_inv]
        have hne : (2 : ℝ) ^ (L - 1 - H.sup id) ≠ 0 := by positivity
        field_simp [hne]
      unfold resEnergyA0
      calc ∑ m ∈ M_r, ‖solA0Coeff L d m‖ ^ 2
          ≤ ∑ m ∈ M_r, (2 / 3 : ℝ) ^ d *
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 :=
            Finset.sum_le_sum fun m _ => hm_sq m
        _ = (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d,
              ∑ m ∈ M_r.filter (fun m : ℤ => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = (m : ZMod (3 ^ d))),
                ‖solBCoeff L (L - 1 - H.sup id) ((m + (subsetWordNum L H : ℤ)) / ((3 ^ d : ℕ) : ℤ))‖ ^ 2 := by
            rw [← Finset.mul_sum, hswap]
        _ ≤ (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hH_bound) (by positivity)
        _ ≤ (2 / 3 : ℝ) ^ d * 1 := mul_le_mul_of_nonneg_left hnegbin (by positivity)
        _ = (2 / 3 : ℝ) ^ d := mul_one _
  refine ⟨fun L d hd c => geomGapWeight_le L d hd c, hres, fun L d a hL1 hdL => ?_⟩
  -- Part 3: Express `solA0 L d (3^a * φ)` as a finite trig polynomial over `solA0Supp L d` and apply Parseval!
  have htrig : ∀ φ : ℝ,
      solA0 L d ((3 : ℝ) ^ a * φ) =
        ∑ m ∈ solA0Supp L d, solA0Coeff L d m * ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ) := by
    intro φ
    unfold solA0 solPoly solA0Coeff
    have hc2 : (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(L : ℝ) / 2 + -(L : ℝ) / 2 = -(L : ℝ) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hLHS :
        ∑ k ∈ Finset.range (L + 1 - d),
          star ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₁ ∈ (Finset.range L).powersetCard k,
            ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ a * φ)))) *
          ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
            ePhase (-(subsetWordNum L J₂ : ℝ) * ((3 : ℝ) ^ a * φ))) =
        (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
            ePhase (((((3 ^ a : ℕ) : ℤ) * (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) : ℤ) : ℝ) * φ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
      calc (∑ J₁ ∈ (Finset.range L).powersetCard k, star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ a * φ))))) *
            (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
              ePhase (-(subsetWordNum L J₂ : ℝ) * ((3 : ℝ) ^ a * φ)))
          = ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ)) *
              ((∑ J₁ ∈ (Finset.range L).powersetCard k, star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ a * φ))))) *
               (∑ J₂ ∈ (Finset.range L).powersetCard (k + d), ePhase (-(subsetWordNum L J₂ : ℝ) * ((3 : ℝ) ^ a * φ)))) := by ring
        _ = (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) *
              ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
                star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ d * ((3 : ℝ) ^ a * φ)))) *
                  ePhase (-(subsetWordNum L J₂ : ℝ) * ((3 : ℝ) ^ a * φ)) := by rw [hc2, Finset.sum_mul_sum]
        _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun J₂ _ => ?_
              rw [star_ePhase, ← ePhase_add]; congr 1; push_cast; ring
    rw [hLHS]
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    have hRHS_swap :
        ∑ m ∈ solA0Supp L d,
          (∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
            if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) *
            ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ) =
        ∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
          ∑ m ∈ solA0Supp L d,
            if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then
              ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ)
            else 0 := by
      have hdist : ∀ m : ℤ,
          (∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
            if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) *
            ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ) =
          ∑ k ∈ Finset.range (L + 1 - d), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + d),
            if (((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then
              ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ)
            else 0 := fun m => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₂ _ => by split_ifs <;> simp
      simp_rw [hdist]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_comm
    rw [hRHS_swap]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J₁ hJ₁ => Finset.sum_congr rfl fun J₂ hJ₂ => ?_
    set m₀ : ℤ := ((3 ^ d * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)
    have hm₀_mem : m₀ ∈ solA0Supp L d := by
      have h1 := subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₁).1
      have h2 := subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₂).1
      have h3 : 3 ^ d * subsetWordNum L J₁ < 3 ^ (L + d) * 2 ^ L := by
        calc 3 ^ d * subsetWordNum L J₁ < 3 ^ d * (3 ^ L * 2 ^ L) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
          _ = 3 ^ (L + d) * 2 ^ L := by rw [pow_add]; ring
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsym : ∀ m : ℤ, (if m₀ = m then ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ) else 0) =
        (if m = m₀ then ePhase (((((3 ^ a : ℕ) : ℤ) * m : ℤ) : ℝ) * φ) else 0) := fun m => by
      by_cases h : m₀ = m
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp_rw [hsym]; rw [Finset.sum_ite_eq' (solA0Supp L d) m₀, ite_eq_left hm₀_mem]
  -- Re-index `m ↦ 3^a * m` (injective!) and apply `trigPoly_parseval`!
  have hinj3 : Function.Injective (fun m : ℤ => ((3 ^ a : ℕ) : ℤ) * m) := fun m₁ m₂ h =>
    Int.eq_of_mul_eq_mul_left (by positivity : ((3 ^ a : ℕ) : ℤ) ≠ 0) h
  set S_img := (solA0Supp L d).image (fun m : ℤ => ((3 ^ a : ℕ) : ℤ) * m)
  let c_img : ℤ → ℂ := fun n => if ((3 ^ a : ℕ) : ℤ) ∣ n then solA0Coeff L d (n / ((3 ^ a : ℕ) : ℤ)) else 0
  have htrig_img : ∀ φ : ℝ,
      solA0 L d ((3 : ℝ) ^ a * φ) = ∑ n ∈ S_img, c_img n * ePhase ((n : ℝ) * φ) := fun φ => by
    rw [htrig φ]; dsimp only [S_img]; rw [Finset.sum_image (fun x _ y _ h => hinj3 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c_img]
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left m (by positivity : ((3 ^ a : ℕ) : ℤ) ≠ 0)]
  simp_rw [htrig_img]
  rw [trigPoly_parseval S_img c_img]
  have hsum_img : ∑ n ∈ S_img, ‖c_img n‖ ^ 2 = ∑ m ∈ solA0Supp L d, ‖solA0Coeff L d m‖ ^ 2 := by
    dsimp only [S_img]; rw [Finset.sum_image (fun x _ y _ h => hinj3 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c_img]
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left m (by positivity : ((3 ^ a : ℕ) : ℤ) ≠ 0)]
  rw [hsum_img]
  -- Partition `solA0Supp L d` by `(m : ZMod (2^L))`!
  have hpart : ∑ m ∈ solA0Supp L d, ‖solA0Coeff L d m‖ ^ 2 = ∑ r : ZMod (2 ^ L), resEnergyA0 L d r := by
    unfold resEnergyA0
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℤ => (m : ZMod (2 ^ L))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ r : ZMod (2 ^ L), resEnergyA0 L d r
      ≤ ∑ _r : ZMod (2 ^ L), (2 / 3 : ℝ) ^ d := Finset.sum_le_sum fun r _ => hres L d hL1 hdL r
    _ = (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card (2 ^ L), nsmul_eq_mul]; push_cast; rfl

/-! ### Theorem 7: Output-Space Clipping Loewner Sandwich, Pointwise-on-`ℝ` Diagonal Extinction,
Unconditional `‖DeltaBar_out‖_op → 0` Closure, & 6-Line `β₂ = 1` Lower Bound
(`Wave 277B Theorems 1B, 2A–2B` + `Wave 278B Theorems 1C & 2A`) -/

/-- Output-space vector `v_s(φ) ∈ ℂ^W` with `(v_s)_a = conj(P_{L, s-a}(3^a φ))` for `a ≤ s ≤ a + L`. -/
noncomputable def solVec (L W s : ℕ) (φ : ℝ) (a : Fin W) : ℂ :=
  if a.val ≤ s ∧ s ≤ a.val + L then star (solPoly L (s - a.val) ((3 : ℝ) ^ a.val * φ)) else 0

/-- Exact Hermitian Gram matrix `A(φ) = ∑_{s=0}^{W+L-1} v_s(φ) v_s(φ)^*`. -/
noncomputable def solGram (L W : ℕ) (φ : ℝ) (a b : Fin W) : ℂ :=
  ∑ s ∈ Finset.range (W + L), solVec L W s φ a * star (solVec L W s φ b)

/-- Output-space clipping scalar weight `q_s(φ) = min(1, (M_* / (L + 1)) / ‖v_s(φ)‖_2^2) ∈ [0, 1]`. -/
noncomputable def solOutQ (L W : ℕ) (Mstar : ℝ) (s : ℕ) (φ : ℝ) : ℝ :=
  if ∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2 = 0 then 1
  else min 1 ((Mstar / ((L : ℝ) + 1)) / (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2))

/-- Output-space clipped Gram matrix `A_out(φ) = ∑_s q_s(φ) v_s(φ) v_s(φ)^*`. -/
noncomputable def solOutClip (L W : ℕ) (Mstar : ℝ) (φ : ℝ) (a b : Fin W) : ℂ :=
  ∑ s ∈ Finset.range (W + L), ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ b)

/-- Output-space clipping excess `E_out(φ) = A(φ) - A_out(φ) = ∑_s (1 - q_s(φ)) v_s(φ) v_s(φ)^*`. -/
noncomputable def solOutExcess (L W : ℕ) (Mstar : ℝ) (φ : ℝ) (a b : Fin W) : ℂ :=
  solGram L W φ a b - solOutClip L W Mstar φ a b

/-- Fiber-averaged excess matrix `Δ_out(θ₀) = 2^(-L) ∑_{r=0}^{2^L-1} E_out((θ₀ + r) / 2^L)`. -/
noncomputable def solDeltaOut (L W : ℕ) (Mstar θ₀ : ℝ) (a b : Fin W) : ℂ :=
  (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) *
    ∑ r ∈ Finset.range (2 ^ L), solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) a b

/-- Exact Lebesgue mean matrix `DeltaBar_out = ∫_0^1 E_out(φ) dφ`. -/
noncomputable def solDeltaBarOut (L W : ℕ) (Mstar : ℝ) (a b : Fin W) : ℂ :=
  ∫ φ in (0 : ℝ)..1, solOutExcess L W Mstar φ a b

private theorem solPoly_continuous (k s : ℕ) : Continuous (solPoly k s) := by
  unfold solPoly
  refine continuous_const.mul (continuous_finset_sum_w280 _ _ fun J _ => ?_)
  unfold ePhase
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

private theorem fSpine_continuous (k : ℕ) : Continuous (fSpine k) := by
  unfold fSpine
  exact continuous_finset_sum_w280 _ _ fun s _ => (solPoly_continuous k s).norm.pow 2

private theorem solVec_continuous (L W s : ℕ) (a : Fin W) : Continuous (fun φ => solVec L W s φ a) := by
  unfold solVec; split_ifs
  · exact continuous_star.comp ((solPoly_continuous L (s - a.val)).comp (continuous_const.mul continuous_id))
  · exact continuous_const

private theorem solOutQ_bounds (L W : ℕ) {Mstar : ℝ} (hM : 0 < Mstar) (s : ℕ) (φ : ℝ) :
    0 ≤ solOutQ L W Mstar s φ ∧ solOutQ L W Mstar s φ ≤ 1 ∧
      solOutQ L W Mstar s φ * (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2) ≤ Mstar / ((L : ℝ) + 1) := by
  set S : ℝ := ∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold solOutQ
  by_cases hS0 : S = 0
  · rw [ite_eq_left hS0]
    refine ⟨by norm_num, le_rfl, ?_⟩
    rw [hS0, mul_zero]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    rw [ite_eq_right hS0]
    refine ⟨le_min zero_le_one (div_nonneg (by positivity) hS_pos.le), min_le_left _ _, ?_⟩
    calc min 1 ((Mstar / ((L : ℝ) + 1)) / S) * S
        ≤ ((Mstar / ((L : ℝ) + 1)) / S) * S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS_pos.le
      _ = Mstar / ((L : ℝ) + 1) := div_mul_cancel₀ _ hS_pos.ne'

private theorem solOutQ_continuous (L W : ℕ) {Mstar : ℝ} (hM : 0 < Mstar) (s : ℕ) :
    Continuous (solOutQ L W Mstar s) := by
  set M' : ℝ := Mstar / ((L : ℝ) + 1)
  have hM'_pos : 0 < M' := by dsimp only [M']; positivity
  have hS_cont : Continuous (fun φ : ℝ => ∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2) :=
    continuous_finset_sum_w280 _ _ fun a _ => (solVec_continuous L W s a).norm.pow 2
  -- Rewrite `solOutQ` globally as `M' / max M' S` (zero case split, manifestly continuous because `max M' S ≥ M' > 0`!)
  have heq : solOutQ L W Mstar s = fun φ => M' / max M' (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2) := by
    funext φ; unfold solOutQ
    set S : ℝ := ∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2
    by_cases hS0 : S = 0
    · rw [ite_eq_left hS0, hS0, max_eq_left hM'_pos.le, div_self hM'_pos.ne']
    · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
      rw [ite_eq_right hS0]
      by_cases hle : S ≤ M'
      · rw [max_eq_left hle, div_self hM'_pos.ne', min_eq_left ((one_le_div hS_pos).mpr hle)]
      · push Not at hle
        rw [max_eq_right hle.le, min_eq_right ((div_le_one hS_pos).mpr hle.le)]
  rw [heq]
  exact continuous_const.div (continuous_const.max hS_cont) (fun φ => (lt_of_lt_of_le hM'_pos (le_max_left _ _)).ne')

private theorem solOutExcess_continuous (L W : ℕ) {Mstar : ℝ} (hM : 0 < Mstar) (a b : Fin W) :
    Continuous (fun φ => solOutExcess L W Mstar φ a b) := by
  unfold solOutExcess solGram solOutClip
  refine (continuous_finset_sum_w280 _ _ fun s _ =>
    (solVec_continuous L W s a).mul (continuous_star.comp (solVec_continuous L W s b))).sub
    (continuous_finset_sum_w280 _ _ fun s _ =>
      ((Complex.continuous_ofReal.comp (solOutQ_continuous L W hM s)).mul (solVec_continuous L W s a)).mul
        (continuous_star.comp (solVec_continuous L W s b)))

/-- Periodic integral invariance: if `g` is continuous and `1`-periodic, then for any `c : ℝ` and `N ≥ 1`,
`∫ φ in (0:ℝ)..1, g (φ + c) = ∫ φ in (0:ℝ)..1, g φ` and `∫ φ in (0:ℝ)..1, g (N * φ) = ∫ φ in (0:ℝ)..1, g φ`! -/
private theorem periodic_integral_shift {g : ℝ → ℝ} (_hg : Continuous g) (hper : ∀ x : ℝ, g (x + 1) = g x) (c : ℝ) :
    ∫ φ in (0 : ℝ)..1, g (φ + c) = ∫ φ in (0 : ℝ)..1, g φ := by
  have hper_f : Function.Periodic g 1 := hper
  rw [intervalIntegral.integral_comp_add_right g c, zero_add, add_comm 1 c]
  simpa using hper_f.intervalIntegral_add_eq c 0

private theorem periodic_integral_mul_nat {g : ℝ → ℝ} (hg : Continuous g) (hper : ∀ x : ℝ, g (x + 1) = g x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∫ φ in (0 : ℝ)..1, g ((N : ℝ) * φ) = ∫ φ in (0 : ℝ)..1, g φ := by
  have hper_f : Function.Periodic g 1 := hper
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [intervalIntegral.integral_comp_mul_left g (by linarith : (N : ℝ) ≠ 0)]
  rw [mul_zero, mul_one, smul_eq_mul]
  have hsum : ∫ x in (0 : ℝ)..(N : ℝ), g x = (N : ℝ) * ∫ x in (0 : ℝ)..1, g x := by
    have hgen : ∀ n : ℕ, ∫ x in (0 : ℝ)..(n : ℝ), g x = (n : ℝ) * ∫ x in (0 : ℝ)..1, g x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := (n : ℝ))
          (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), ih]
        have hstep : ∫ x in (n : ℝ)..((n : ℝ) + 1), g x = ∫ x in (0 : ℝ)..1, g x := by
          simpa using hper_f.intervalIntegral_add_eq (n : ℝ) 0
        rw [hstep]; ring
    exact hgen N
  rw [hsum, inv_mul_cancel_left₀ hN_pos.ne']

/-- **Pointwise `3^d`-Fiber Cap on `fSpine L` (`Wave 277B Theorem 1B`):**
for EVERY `1 ≤ d ≤ L` and EVERY `φ : ℝ`,
`3^(-d) ∑_{t=0}^{3^d - 1} fSpine L (φ + t / 3^d) ≤ 2^(-L) ∑_{m < d} C(L, m)^2 + 2^L * (2/3)^d`! -/
private theorem fSpine_three_pow_avg_le (L d : ℕ) (hd1 : 1 ≤ d) (hdL : d ≤ L) (φ : ℝ) :
    (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), fSpine L (φ + (t : ℝ) / (3 ^ d : ℝ)) ≤
      (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d, ((L.choose m : ℝ) ^ 2) +
        (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d := by
  have hsplit_f : ∀ ψ : ℝ, fSpine L ψ =
      (∑ m ∈ Finset.range d, ‖solPoly L m ψ‖ ^ 2) + (∑ m ∈ Finset.Ico d (L + 1), ‖solPoly L m ψ‖ ^ 2) := fun ψ => by
    unfold fSpine
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d ≤ L + 1)]
  simp_rw [hsplit_f, Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ ?_
  · -- Low-weight part `m < d`: pointwise `‖solPoly L m ψ‖^2 ≤ 2^(-L) * C(L, m)^2`!
    have hlow_pt : ∀ ψ : ℝ, ∑ m ∈ Finset.range d, ‖solPoly L m ψ‖ ^ 2 ≤
        (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d, ((L.choose m : ℝ) ^ 2) := by
      intro ψ; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
      unfold solPoly
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      have h2 : ((2 : ℝ) ^ (-(L : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(L : ℤ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show -(L : ℝ) / 2 * (2 : ℕ) = -(L : ℝ) by push_cast; ring,
          Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri : ‖∑ J ∈ (Finset.range L).powersetCard m, ePhase (-(subsetWordNum L J : ℝ) * ψ)‖ ≤ (L.choose m : ℝ) := by
        calc ‖_‖ ≤ ∑ J ∈ (Finset.range L).powersetCard m, ‖ePhase (-(subsetWordNum L J : ℝ) * ψ)‖ := norm_sum_le _ _
          _ = (L.choose m : ℝ) := by simp [norm_ePhase, Finset.card_powersetCard, Finset.card_range]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    calc (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ∑ m ∈ Finset.range d, ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2
        ≤ (3 : ℝ) ^ (-(d : ℤ)) * ∑ _t ∈ Finset.range (3 ^ d),
            ((2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d, ((L.choose m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hlow_pt _) (by positivity)
      _ = (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d, ((L.choose m : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, zpow_neg, zpow_natCast]
          have h3ne : ((3 : ℝ) ^ d) ≠ 0 := by positivity
          push_cast; rw [inv_mul_cancel₀ h3ne, one_mul]
  · -- High-weight part `m ∈ Ico d (L + 1)`: `H ⊔ T` factorization + `3^d`-fiber orthogonality + `geomGapWeight_le`!
    -- Step 1: Exact `H ⊔ T` factorization of `solPoly L m ψ` for `d ≤ m ≤ L`!
    have hpoly_HT : ∀ (m : ℕ), d ≤ m → m ≤ L → ∀ (ψ : ℝ),
        solPoly L m ψ =
          ∑ H ∈ (Finset.range L).powersetCard d,
            (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              ePhase (-(subsetWordNum L H : ℝ) * ψ) *
                solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * ψ) := by
      intro m hdm hmL ψ
      have hword_HT : ∀ (H T : Finset ℕ),
          H ∈ (Finset.range L).powersetCard d → T ⊆ Finset.range (L - 1 - H.sup id) →
          subsetWordNum L (H ∪ T.image (· + (H.sup id + 1))) =
            subsetWordNum L H + 3 ^ d * subsetWordNum (L - 1 - H.sup id) T := by
        intro H T hH hT
        have hH_card : H.card = d := (Finset.mem_powersetCard.mp hH).2
        have hdisj : Disjoint H (T.image (· + (H.sup id + 1))) := by
          rw [Finset.disjoint_left]; intro x hxH hxT
          rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
          have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
        have hlt_HT : ∀ h ∈ H, ∀ x ∈ T.image (· + (H.sup id + 1)), h < x := by
          intro h hh x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          have := Finset.le_sup (f := id) hh; simp only [id] at this; omega
        unfold subsetWordNum; rw [Finset.sum_union hdisj]; congr 1
        · refine Finset.sum_congr rfl fun h hh => ?_
          have hfeq : (H ∪ T.image (· + (H.sup id + 1))).filter (· < h) = H.filter (· < h) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union]; constructor
            · rintro ⟨hyH | hyT, hlt⟩
              · exact ⟨hyH, hlt⟩
              · exact False.elim (lt_asymm (hlt_HT h hh y hyT) hlt)
            · rintro ⟨hyH, hlt⟩; exact ⟨Or.inl hyH, hlt⟩
          rw [hfeq]
        · rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hfeq : (H ∪ T.image (· + (H.sup id + 1))).filter (· < t + (H.sup id + 1)) =
              H ∪ (T.filter (· < t)).image (· + (H.sup id + 1)) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]; constructor
            · rintro ⟨hyH | ⟨s, hs, rfl⟩, hlt⟩
              · exact Or.inl hyH
              · exact Or.inr ⟨s, ⟨hs, by omega⟩, rfl⟩
            · rintro (hyH | ⟨s, ⟨hs, hlt⟩, rfl⟩)
              · exact ⟨Or.inl hyH, hlt_HT y hyH _ (Finset.mem_image_of_mem _ ht)⟩
              · exact ⟨Or.inr ⟨s, hs, rfl⟩, by omega⟩
          have hdisj2 : Disjoint H ((T.filter (· < t)).image (· + (H.sup id + 1))) :=
            hdisj.mono_right (Finset.image_subset_image (Finset.filter_subset _ _))
          have hcard_eq : ((H ∪ T.image (· + (H.sup id + 1))).filter (· < t + (H.sup id + 1))).card =
              d + (T.filter (· < t)).card := by
            rw [hfeq, Finset.card_union_of_disjoint hdisj2, hH_card,
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
          have hexp : L - 1 - (t + (H.sup id + 1)) = (L - 1 - H.sup id) - 1 - t := by omega
          rw [hcard_eq, pow_add, hexp]; ring
      unfold solPoly
      rw [Finset.mul_sum]
      have hbi :
          ∑ J ∈ (Finset.range L).powersetCard m, (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ePhase (-(subsetWordNum L J : ℝ) * ψ) =
          ∑ p ∈ ((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powersetCard (m - d)),
            (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ePhase (-(subsetWordNum L (p.1 ∪ p.2.image (· + (p.1.sup id + 1))) : ℝ) * ψ) := by
        symm
        refine Finset.sum_bij (fun p _ => p.1 ∪ p.2.image (· + (p.1.sup id + 1))) ?_ ?_ ?_ ?_
        · rintro ⟨H, T⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hH, hT⟩
          dsimp only at hH hT
          rcases Finset.mem_powersetCard.mp hH with ⟨hHsub, hHcard⟩
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          have hdisj : Disjoint H (T.image (· + (H.sup id + 1))) := by
            rw [Finset.disjoint_left]; intro x hxH hxT
            rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
            have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx; rcases Finset.mem_union.mp hx with hxH | hxT
            · exact hHsub hxH
            · rcases Finset.mem_image.mp hxT with ⟨t, ht, rfl⟩
              have := Finset.mem_range.mp (hTsub ht)
              have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
              rcases Finset.exists_mem_eq_sup H hHne id with ⟨h0, hh0, hsup0⟩
              simp only [id] at hsup0
              have := Finset.mem_range.mp (hHsub hh0)
              dsimp only
              exact Finset.mem_range.mpr (by omega)
          · rw [Finset.card_union_of_disjoint hdisj, hHcard,
              Finset.card_image_of_injective _ (fun _ _ h => by omega), hTcard]; omega
        · rintro ⟨H₁, T₁⟩ hp₁ ⟨H₂, T₂⟩ hp₂ heq
          rcases Finset.mem_sigma.mp hp₁ with ⟨hH₁, _⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨hH₂, _⟩
          have hH1_card : H₁.card = d := (Finset.mem_powersetCard.mp hH₁).2
          have hH2_card : H₂.card = d := (Finset.mem_powersetCard.mp hH₂).2
          have hH_eq : H₁ = H₂ := by
            have hsub12 : H₁ ⊆ H₂ ∨ H₂ ⊆ H₁ := by
              by_cases hle : H₁.sup id ≤ H₂.sup id
              · left; intro x hx
                have hxS : x ∈ H₂ ∪ T₂.image (· + (H₂.sup id + 1)) := heq ▸ Finset.mem_union_left _ hx
                rcases Finset.mem_union.mp hxS with hx2 | hxT2
                · exact hx2
                · rcases Finset.mem_image.mp hxT2 with ⟨t, _, rfl⟩
                  have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
              · right; intro x hx
                have hxS : x ∈ H₁ ∪ T₁.image (· + (H₁.sup id + 1)) := heq.symm ▸ Finset.mem_union_left _ hx
                rcases Finset.mem_union.mp hxS with hx1 | hxT1
                · exact hx1
                · rcases Finset.mem_image.mp hxT1 with ⟨t, _, rfl⟩
                  have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
            rcases hsub12 with h | h
            · exact Finset.eq_of_subset_of_card_le h (by omega)
            · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
          subst hH_eq
          have hdisj1 : Disjoint H₁ (T₁.image (· + (H₁.sup id + 1))) := by
            rw [Finset.disjoint_left]; intro x hxH hxT
            rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
            have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
          have hdisj2 : Disjoint H₁ (T₂.image (· + (H₁.sup id + 1))) := by
            rw [Finset.disjoint_left]; intro x hxH hxT
            rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
            have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
          have himg_eq : T₁.image (· + (H₁.sup id + 1)) = T₂.image (· + (H₁.sup id + 1)) := by
            have h1 := congrArg (fun S => S \ H₁) heq
            simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
          have hT_eq : T₁ = T₂ := by
            ext t; constructor
            · intro ht
              have : t + (H₁.sup id + 1) ∈ T₂.image (· + (H₁.sup id + 1)) := himg_eq ▸ Finset.mem_image_of_mem _ ht
              rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
            · intro ht
              have : t + (H₁.sup id + 1) ∈ T₁.image (· + (H₁.sup id + 1)) := himg_eq.symm ▸ Finset.mem_image_of_mem _ ht
              rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
          subst hT_eq; rfl
        · intro J hJ
          rcases Finset.mem_powersetCard.mp hJ with ⟨hsub, hcard⟩
          let lst := J.sort (· ≤ ·)
          have hlen : lst.length = m := by rw [Finset.length_sort, hcard]
          have hnd : lst.Nodup := J.sort_nodup (· ≤ ·)
          let H : Finset ℕ := (lst.take d).toFinset
          have htake_len : (lst.take d).length = d := by rw [List.length_take, hlen]; omega
          have hH_card : H.card = d := by dsimp only [H]; rw [List.toFinset_card_of_nodup hnd.take, htake_len]
          have hH_sub_J : H ⊆ J := fun x hx => (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
          have hsorted : lst.Pairwise (· < ·) :=
            ((J.pairwise_sort (· ≤ ·)).and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
          have hgt_H : ∀ y ∈ J \ H, H.sup id < y := by
            intro y hy; rcases Finset.mem_sdiff.mp hy with ⟨hyJ, hyH⟩
            have hy_lst : y ∈ lst := (Finset.mem_sort (· ≤ ·)).mpr hyJ
            have hy_drop : y ∈ lst.drop d := by
              have h1 : y ∈ lst.take d ++ lst.drop d := by rwa [List.take_append_drop]
              exact (List.mem_append.mp h1).resolve_left (fun h => hyH (List.mem_toFinset.mpr h))
            have hneH : H.Nonempty := Finset.card_pos.mp (by omega)
            rcases Finset.exists_mem_eq_sup H hneH id with ⟨h0, hh0, hsup0⟩
            rw [hsup0]; simp only [id]
            have hpw := List.pairwise_append.mp (by rwa [List.take_append_drop] : (lst.take d ++ lst.drop d).Pairwise (· < ·))
            exact hpw.2.2 h0 (List.mem_toFinset.mp hh0) y hy_drop
          let T : Finset ℕ := (J \ H).image (fun y => y - (H.sup id + 1))
          have hT_sub : T ⊆ Finset.range (L - 1 - H.sup id) := by
            intro t ht; rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
            have hyL := Finset.mem_range.mp (hsub (Finset.mem_sdiff.mp hy).1)
            have hgt := hgt_H y hy; exact Finset.mem_range.mpr (by omega)
          have hT_card : T.card = m - d := by
            dsimp only [T]
            have hinj : Set.InjOn (fun y => y - (H.sup id + 1)) (J \ H : Finset ℕ) := fun y₁ hy₁ y₂ hy₂ h => by
              dsimp only at h
              have := hgt_H y₁ (Finset.mem_coe.mp hy₁); have := hgt_H y₂ (Finset.mem_coe.mp hy₂); omega
            rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub_J, hcard, hH_card]
          have hrecon : H ∪ T.image (· + (H.sup id + 1)) = J := by
            ext x; simp only [Finset.mem_union, Finset.mem_image, T]; constructor
            · rintro (hxH | ⟨t, ⟨y, hy, rfl⟩, rfl⟩)
              · exact hH_sub_J hxH
              · have := hgt_H y hy; rw [Nat.sub_add_cancel (by omega)]; exact (Finset.mem_sdiff.mp hy).1
            · intro hxJ
              by_cases hxH : x ∈ H
              · exact Or.inl hxH
              · refine Or.inr ⟨x - (H.sup id + 1), ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxH⟩, rfl⟩, ?_⟩
                have := hgt_H x (Finset.mem_sdiff.mpr ⟨hxJ, hxH⟩); omega
          exact ⟨⟨H, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hH_sub_J.trans hsub, hH_card⟩,
            Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩⟩, hrecon⟩
        · intro _ _; rfl
      rw [hbi, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun H hH => ?_
      have hH_sub : H ⊆ Finset.range L := (Finset.mem_powersetCard.mp hH).1
      have hH_ne : H.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp hH).2; omega)
      have hsup_lt : H.sup id < L := by
        rcases Finset.exists_mem_eq_sup H hH_ne id with ⟨h0, hh0, hsup0⟩
        rw [hsup0]; exact Finset.mem_range.mp (hH_sub hh0)
      have hpow_fac : (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) =
          (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((2 : ℝ) ^ (-((L - 1 - H.sup id : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2
        have h2 : (L - 1 - H.sup id) + (H.sup id + 1) = L := by omega
        have h3 : ((L - 1 - H.sup id : ℕ) : ℝ) + ((H.sup id + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast h2
        linarith
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hword_HT H T hH (Finset.mem_powersetCard.mp hT).1, hpow_fac]
      have hph : ePhase (-((subsetWordNum L H + 3 ^ d * subsetWordNum (L - 1 - H.sup id) T : ℕ) : ℝ) * ψ) =
          ePhase (-(subsetWordNum L H : ℝ) * ψ) * ePhase (-(subsetWordNum (L - 1 - H.sup id) T : ℝ) * ((3 : ℝ) ^ d * ψ)) := by
        rw [← ePhase_add]; congr 1; push_cast; ring
      rw [hph]; ring
    -- Step 2: For each `m ∈ Ico d (L + 1)`, `3^d`-fiber orthogonality + Cauchy–Schwarz + `geomGapWeight_le`!
    have hm_avg : ∀ m ∈ Finset.Ico d (L + 1),
        (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2 ≤
        (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d,
          ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
      intro m hm
      have hdm : d ≤ m := (Finset.mem_Ico.mp hm).1
      have hmL : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
      -- Group `solPoly L m (φ + t / 3^d)` by `c : ZMod (3^d)`!
      let Gc (c : ZMod (3 ^ d)) : ℂ :=
        ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c),
          (((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            ePhase (-(subsetWordNum L H : ℝ) * φ) *
              solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)
      have hgroup_t : ∀ t : ℕ,
          solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ)) =
            ∑ c : ZMod (3 ^ d), Gc c * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ)) := by
        intro t
        rw [hpoly_HT m hdm hmL]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [Gc]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun H hH => ?_
        have hHc : (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c := (Finset.mem_filter.mp hH).2
        have h3shift : (3 : ℝ) ^ d * (φ + (t : ℝ) / (3 ^ d : ℝ)) = (3 : ℝ) ^ d * φ + ((t : ℤ) : ℝ) := by
          have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
          push_cast; field_simp [h3ne]
        rw [h3shift, solPoly_add_int]
        have hph_t : ePhase (-(subsetWordNum L H : ℝ) * (φ + (t : ℝ) / (3 ^ d : ℝ))) =
            ePhase (-(subsetWordNum L H : ℝ) * φ) * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ)) := by
          rw [mul_add, ePhase_add]; congr 1
          have hdvd : ((3 ^ d : ℕ) : ℤ) ∣ (-(subsetWordNum L H : ℤ) - (c.val : ℤ)) := by
            have hz : ((-(subsetWordNum L H : ℤ) - (c.val : ℤ) : ℤ) : ZMod (3 ^ d)) = 0 := by
              rw [Int.cast_sub, Int.cast_neg, hHc, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ d)).mp hz
          rcases hdvd with ⟨q, hq⟩
          have hrew : -(subsetWordNum L H : ℝ) * ((t : ℝ) / (3 ^ d : ℝ)) =
              ((q * (t : ℤ) : ℤ) : ℝ) + (c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ) := by
            have hqR : -(subsetWordNum L H : ℝ) = (c.val : ℝ) + ((3 ^ d : ℕ) : ℝ) * (q : ℝ) := by
              have : -(subsetWordNum L H : ℤ) = (c.val : ℤ) + ((3 ^ d : ℕ) : ℤ) * q := by linarith
              exact_mod_cast this
            rw [hqR]; push_cast
            have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
            field_simp [h3ne]; ring
          rw [hrew, ePhase_add, ePhase_int, one_mul]
        rw [hph_t]; ring
      -- Exact `3^d`-fiber Parseval on `∑ c, Gc c * ePhase (c.val * t / 3^d)`!
      have hparseval3 :
          (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2 =
          ∑ c : ZMod (3 ^ d), ‖Gc c‖ ^ 2 := by
        have hC : (((3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2 : ℝ) : ℂ) =
            (((∑ c : ZMod (3 ^ d), ‖Gc c‖ ^ 2 : ℝ) : ℂ)) := by
          push_cast; simp_rw [hgroup_t]
          have hpt : ∀ t : ℕ, ((‖∑ c : ZMod (3 ^ d), Gc c * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ))‖ : ℝ) : ℂ) ^ 2 =
              ∑ c : ZMod (3 ^ d), ∑ c' : ZMod (3 ^ d),
                (Gc c * star (Gc c')) * ePhase ((((c.val : ℤ) - (c'.val : ℤ) : ℤ) : ℝ) * (t : ℝ) / ((3 ^ d : ℕ) : ℝ)) := by
            intro t
            rw [show ((‖∑ c : ZMod (3 ^ d), Gc c * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ))‖ : ℝ) : ℂ) ^ 2 =
                (∑ c, Gc c * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ))) *
                star (∑ c', Gc c' * ePhase ((c'.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ))) by
              rw [mul_comm, RCLike.star_def, Complex.conj_mul']]
            rw [star_sum, Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
            rw [star_mul, star_ePhase]
            calc Gc c * ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ)) * (ePhase (-((c'.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ))) * star (Gc c'))
                = (Gc c * star (Gc c')) * (ePhase ((c.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ)) * ePhase (-((c'.val : ℝ) * (t : ℝ) / (3 ^ d : ℝ)))) := by ring
              _ = _ := by rw [← ePhase_add]; congr 2; push_cast; ring
          simp_rw [hpt]
          rw [Finset.sum_comm]
          have hinner : ∀ c : ZMod (3 ^ d),
              ∑ t ∈ Finset.range (3 ^ d), ∑ c' : ZMod (3 ^ d),
                (Gc c * star (Gc c')) * ePhase ((((c.val : ℤ) - (c'.val : ℤ) : ℤ) : ℝ) * (t : ℝ) / ((3 ^ d : ℕ) : ℝ)) =
              ((3 ^ d : ℕ) : ℂ) * ((‖Gc c‖ : ℝ) : ℂ) ^ 2 := by
            intro c; rw [Finset.sum_comm]
            have hterm : ∀ c' : ZMod (3 ^ d),
                ∑ t ∈ Finset.range (3 ^ d), (Gc c * star (Gc c')) *
                  ePhase ((((c.val : ℤ) - (c'.val : ℤ) : ℤ) : ℝ) * (t : ℝ) / ((3 ^ d : ℕ) : ℝ)) =
                if c' = c then ((3 ^ d : ℕ) : ℂ) * ((‖Gc c‖ : ℝ) : ℂ) ^ 2 else 0 := by
              intro c'
              rw [← Finset.mul_sum, sum_ePhase_div (3 ^ d) (by positivity) ((c.val : ℤ) - (c'.val : ℤ))]
              by_cases heq : c' = c
              · subst heq; rw [ite_eq_left rfl, ite_eq_left (by simp)]
                rw [mul_comm (Gc c'), RCLike.star_def, Complex.conj_mul', mul_comm]
              · have hndvd : ¬ (((3 ^ d : ℕ) : ℤ) ∣ ((c.val : ℤ) - (c'.val : ℤ))) := by
                  intro hd
                  have hlt1 : (c.val : ℤ) < ((3 ^ d : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt c
                  have hlt2 : (c'.val : ℤ) < ((3 ^ d : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt c'
                  rcases hd with ⟨q, hq⟩
                  have hq0 : q = 0 := by nlinarith
                  have hval : c'.val = c.val := by rw [hq0, mul_zero] at hq; omega
                  exact heq (ZMod.val_injective (3 ^ d) hval)
                rw [ite_eq_right heq, ite_eq_right hndvd, mul_zero]
            rw [Finset.sum_congr rfl fun c' _ => hterm c', Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]
          rw [Finset.sum_congr rfl fun c _ => hinner c, ← Finset.mul_sum, ← mul_assoc]
          have h3c : ((3 : ℂ) ^ (-(d : ℤ))) * ((3 ^ d : ℕ) : ℂ) = 1 := by
            rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (pow_ne_zero d (by norm_num))]
          rw [h3c, one_mul]
        exact Complex.ofReal_injective hC
      rw [hparseval3]
      -- Bound `‖Gc c‖^2 ≤ (2/3)^d * ∑_{H in filter c} ‖solPoly (L - 1 - H.sup id) (m - d) (3^d φ)‖^2`!
      have hGc_le : ∀ c : ZMod (3 ^ d),
          ‖Gc c‖ ^ 2 ≤ (2 / 3 : ℝ) ^ d *
            ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c),
              ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
        intro c
        set F := ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c)
        have htri : ‖Gc c‖ ≤ ∑ H ∈ F, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) *
            ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ := by
          dsimp only [Gc]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_ePhase, mul_one]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
          (fun H => (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2))
          (fun H => ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖)
        have hsq_w : ∑ H ∈ F, ((2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2)) ^ 2 = geomGapWeight L d c := by
          unfold geomGapWeight; refine Finset.sum_congr rfl fun H _ => ?_
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show -((H.sup id + 1 : ℕ) : ℝ) / 2 * (2 : ℕ) = -((H.sup id + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
        calc ‖Gc c‖ ^ 2 ≤ (∑ H ∈ F, (2 : ℝ) ^ (-((H.sup id + 1 : ℕ) : ℝ) / 2) *
              ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ geomGapWeight L d c * ∑ H ∈ F, ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
              rw [← hsq_w]; exact hcs
          _ ≤ (2 / 3 : ℝ) ^ d * ∑ H ∈ F, ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (geomGapWeight_le L d hd1 c) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ∑ c : ZMod (3 ^ d), ‖Gc c‖ ^ 2
          ≤ ∑ c : ZMod (3 ^ d), (2 / 3 : ℝ) ^ d *
              ∑ H ∈ ((Finset.range L).powersetCard d).filter (fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)) = c),
                ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := Finset.sum_le_sum fun c _ => hGc_le c
        _ = (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d,
              ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (g := fun H => (-(subsetWordNum L H : ℤ) : ZMod (3 ^ d)))
              (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    -- Step 3: Swap `m ∈ Ico d (L + 1)` and `t ∈ range (3^d)`, bound `fSpine r' ψ ≤ 2^r'`, and sum `2^r' ≤ 2^L`!
    have hf_le_pow2 : ∀ (r' : ℕ) (ψ : ℝ), fSpine r' ψ ≤ (2 : ℝ) ^ r' := by
      intro r' ψ; unfold fSpine
      have hterm : ∀ k ∈ Finset.range (r' + 1), ‖solPoly r' k ψ‖ ^ 2 ≤ (r'.choose k : ℝ) := by
        intro k _
        unfold solPoly
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        have h2 : ((2 : ℝ) ^ (-(r' : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(r' : ℤ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show -(r' : ℝ) / 2 * (2 : ℕ) = -(r' : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
        have htri : ‖∑ J ∈ (Finset.range r').powersetCard k, ePhase (-(subsetWordNum r' J : ℝ) * ψ)‖ ≤ (r'.choose k : ℝ) := by
          calc ‖_‖ ≤ ∑ J ∈ (Finset.range r').powersetCard k, ‖ePhase (-(subsetWordNum r' J : ℝ) * ψ)‖ := norm_sum_le _ _
            _ = (r'.choose k : ℝ) := by simp [norm_ePhase, Finset.card_powersetCard, Finset.card_range]
        have hch_le : (r'.choose k : ℝ) ≤ (2 : ℝ) ^ r' := by
          have : r'.choose k ≤ ∑ j ∈ Finset.range (r' + 1), r'.choose j := by
            by_cases hk : k ≤ r'
            · exact Finset.single_le_sum (f := fun j => r'.choose j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          rw [Nat.sum_range_choose] at this; exact_mod_cast this
        rw [h2, zpow_neg, zpow_natCast]
        calc ((2 : ℝ) ^ r')⁻¹ * ‖_‖ ^ 2 ≤ ((2 : ℝ) ^ r')⁻¹ * (r'.choose k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
          _ = (((2 : ℝ) ^ r')⁻¹ * (r'.choose k : ℝ)) * (r'.choose k : ℝ) := by ring
          _ ≤ 1 * (r'.choose k : ℝ) := mul_le_mul_of_nonneg_right
              ((inv_mul_le_one₀ (by positivity)).mpr hch_le) (Nat.cast_nonneg _)
          _ = (r'.choose k : ℝ) := one_mul _
      calc ∑ k ∈ Finset.range (r' + 1), ‖solPoly r' k ψ‖ ^ 2
          ≤ ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ r' := by exact_mod_cast Nat.sum_range_choose r'
    have hsum_2r' : ∑ H ∈ (Finset.range L).powersetCard d, (2 : ℝ) ^ (L - 1 - H.sup id) ≤ (2 : ℝ) ^ L := by
      have hnat : ∑ H ∈ (Finset.range L).powersetCard d, 2 ^ (L - 1 - H.sup id) ≤ 2 ^ L := by
        have hcard_sig :
            (((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powerset)).card =
            ∑ H ∈ (Finset.range L).powersetCard d, 2 ^ (L - 1 - H.sup id) := by
          rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun H _ => by rw [Finset.card_powerset, Finset.card_range]
        rw [← hcard_sig]
        have hcard_le := Finset.card_le_card_of_injOn
          (f := fun p : (_ : Finset ℕ) × Finset ℕ => p.1 ∪ p.2.image (· + (p.1.sup id + 1)))
          (s := ((Finset.range L).powersetCard d).sigma (fun H => (Finset.range (L - 1 - H.sup id)).powerset))
          (t := (Finset.range L).powerset)
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hH, hT⟩
            rcases Finset.mem_powersetCard.mp hH with ⟨hHsub, hHcard⟩
            have hTsub := Finset.mem_powerset.mp hT
            refine Finset.mem_powerset.mpr fun x hx => ?_
            rcases Finset.mem_union.mp hx with hxH | hxT
            · exact hHsub hxH
            · rcases Finset.mem_image.mp hxT with ⟨t, ht, rfl⟩
              have := Finset.mem_range.mp (hTsub ht)
              have hne : p.1.Nonempty := Finset.card_pos.mp (by omega)
              rcases Finset.exists_mem_eq_sup p.1 hne id with ⟨h0, hh0, hsup0⟩
              simp only [id] at hsup0
              have := Finset.mem_range.mp (hHsub hh0); exact Finset.mem_range.mpr (by omega))
          (fun p₁ hp₁ p₂ hp₂ heq => by
            dsimp only at heq
            rcases Finset.mem_sigma.mp hp₁ with ⟨hH₁, _⟩
            rcases Finset.mem_sigma.mp hp₂ with ⟨hH₂, _⟩
            have hH1_card : p₁.1.card = d := (Finset.mem_powersetCard.mp hH₁).2
            have hH2_card : p₂.1.card = d := (Finset.mem_powersetCard.mp hH₂).2
            have hH_eq : p₁.1 = p₂.1 := by
              have hsub12 : p₁.1 ⊆ p₂.1 ∨ p₂.1 ⊆ p₁.1 := by
                by_cases hle : p₁.1.sup id ≤ p₂.1.sup id
                · left; intro x hx
                  have hxS : x ∈ p₂.1 ∪ p₂.2.image (· + (p₂.1.sup id + 1)) := heq ▸ Finset.mem_union_left _ hx
                  rcases Finset.mem_union.mp hxS with hx2 | hxT2
                  · exact hx2
                  · rcases Finset.mem_image.mp hxT2 with ⟨t, _, rfl⟩
                    have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
                · right; intro x hx
                  have hxS : x ∈ p₁.1 ∪ p₁.2.image (· + (p₁.1.sup id + 1)) := heq.symm ▸ Finset.mem_union_left _ hx
                  rcases Finset.mem_union.mp hxS with hx1 | hxT1
                  · exact hx1
                  · rcases Finset.mem_image.mp hxT1 with ⟨t, _, rfl⟩
                    have := Finset.le_sup (f := id) hx; simp only [id] at this; omega
              rcases hsub12 with h | h
              · exact Finset.eq_of_subset_of_card_le h (by omega)
              · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
            rcases p₁ with ⟨H₁, T₁⟩; rcases p₂ with ⟨H₂, T₂⟩
            dsimp only at hH_eq heq; subst hH_eq
            have hdisj1 : Disjoint H₁ (T₁.image (· + (H₁.sup id + 1))) := by
              rw [Finset.disjoint_left]; intro x hxH hxT
              rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
              have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
            have hdisj2 : Disjoint H₁ (T₂.image (· + (H₁.sup id + 1))) := by
              rw [Finset.disjoint_left]; intro x hxH hxT
              rcases Finset.mem_image.mp hxT with ⟨t, _, rfl⟩
              have := Finset.le_sup (f := id) hxH; simp only [id] at this; omega
            have himg_eq : T₁.image (· + (H₁.sup id + 1)) = T₂.image (· + (H₁.sup id + 1)) := by
              have h1 := congrArg (fun S => S \ H₁) heq
              simpa [Finset.union_sdiff_cancel_left hdisj1, Finset.union_sdiff_cancel_left hdisj2] using h1
            have hT_eq : T₁ = T₂ := by
              ext t; constructor
              · intro ht
                have : t + (H₁.sup id + 1) ∈ T₂.image (· + (H₁.sup id + 1)) := himg_eq ▸ Finset.mem_image_of_mem _ ht
                rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
              · intro ht
                have : t + (H₁.sup id + 1) ∈ T₁.image (· + (H₁.sup id + 1)) := himg_eq.symm ▸ Finset.mem_image_of_mem _ ht
                rcases Finset.mem_image.mp this with ⟨s, hs, h⟩; rwa [show t = s by omega]
            subst hT_eq; rfl)
        simpa [Finset.card_powerset, Finset.card_range] using hcard_le
      exact_mod_cast hnat
    calc (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ∑ m ∈ Finset.Ico d (L + 1), ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2
        = ∑ m ∈ Finset.Ico d (L + 1), (3 : ℝ) ^ (-(d : ℤ)) * ∑ t ∈ Finset.range (3 ^ d), ‖solPoly L m (φ + (t : ℝ) / (3 ^ d : ℝ))‖ ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Ico d (L + 1), (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d,
            ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := Finset.sum_le_sum hm_avg
      _ = (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d,
            ∑ m ∈ Finset.Ico d (L + 1), ‖solPoly (L - 1 - H.sup id) (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d, fSpine (L - 1 - H.sup id) ((3 : ℝ) ^ d * φ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H hH => ?_) (by positivity)
            set r' := L - 1 - H.sup id
            have hshift : ∑ m ∈ Finset.Ico d (L + 1), ‖solPoly r' (m - d) ((3 : ℝ) ^ d * φ)‖ ^ 2 =
                ∑ k ∈ Finset.range (L + 1 - d), ‖solPoly r' k ((3 : ℝ) ^ d * φ)‖ ^ 2 := by
              refine Finset.sum_bij (fun m _ => m - d) ?_ ?_ ?_ ?_
              · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
              · intro m₁ hm₁ m₂ hm₂ h; have := (Finset.mem_Ico.mp hm₁).1; have := (Finset.mem_Ico.mp hm₂).1; omega
              · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro _ _; rfl
            rw [hshift]; unfold fSpine
            have hzero_gt : ∀ k : ℕ, r' < k → solPoly r' k ((3 : ℝ) ^ d * φ) = 0 := fun k hk => by
              unfold solPoly
              have hemp : (Finset.range r').powersetCard k = ∅ := by rw [Finset.powersetCard_eq_empty, Finset.card_range]; omega
              rw [hemp, Finset.sum_empty, mul_zero]
            have hsub : Finset.range (r' + 1) ⊆ Finset.range (L + 1 - d) := by
              have hH_card : H.card = d := (Finset.mem_powersetCard.mp hH).2
              have hsup_ge : d - 1 ≤ H.sup id := by
                have hsub_s : H ⊆ Finset.range (H.sup id + 1) := fun x hx =>
                  Finset.mem_range.mpr (by have := Finset.le_sup (f := id) hx; simp only [id] at this; omega)
                have hcard_le : H.card ≤ H.sup id + 1 := (Finset.card_le_card hsub_s).trans (by rw [Finset.card_range])
                omega
              exact Finset.range_mono (by dsimp only [r']; omega)
            rw [Finset.sum_subset hsub (fun k _ hnot => by
              have hk_gt : r' < k := by have := Finset.mem_range.not.mp hnot; omega
              rw [hzero_gt k hk_gt, norm_zero, zero_pow (by decide : 2 ≠ 0)])]
      _ ≤ (2 / 3 : ℝ) ^ d * ∑ H ∈ (Finset.range L).powersetCard d, (2 : ℝ) ^ (L - 1 - H.sup id) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => hf_le_pow2 _ _) (by positivity)
      _ ≤ (2 / 3 : ℝ) ^ d * (2 : ℝ) ^ L := mul_le_mul_of_nonneg_left hsum_2r' (by positivity)
      _ = (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d := mul_comm _ _

/-- Exact Lebesgue normalization `∫ φ in (0:ℝ)..1, fSpine L φ = 1`. -/
private theorem integral_fSpine_eq_one (L : ℕ) : ∫ φ in (0 : ℝ)..1, fSpine L φ = 1 := by
  have h1 : ∀ φ : ℝ, fSpine L φ = ∑ s ∈ Finset.range (L + 1), ‖solPoly L s φ‖ ^ 2 := fun _ => rfl
  simp_rw [h1]
  rw [intervalIntegral_finset_sum_w280 (Finset.range (L + 1)) (fun s φ => ‖solPoly L s φ‖ ^ 2)
    (fun s _ => ((solPoly_continuous L s).norm.pow 2).intervalIntegrable 0 1)]
  have hterm : ∀ s ∈ Finset.range (L + 1), ∫ φ in (0 : ℝ)..1, ‖solPoly L s φ‖ ^ 2 = (2 : ℝ) ^ (-(L : ℤ)) * (L.choose s : ℝ) := by
    intro s hs
    have hsL : s ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    -- Express `solPoly L s φ` as a finite trig polynomial over `Icc (-(3^L * 2^L)) 0` using `subsetWordNum_injOn_mod_two_pow`!
    set S_s := (Finset.range L).powersetCard s
    have hinj : Set.InjOn (fun J : Finset ℕ => -(subsetWordNum L J : ℤ)) S_s := by
      intro J₁ hJ₁ J₂ hJ₂ heq
      have h0 : (subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ) = 0 := by linarith
      exact subsetWordNum_injOn_mod_two_pow hJ₁ hJ₂ (by rw [h0]; exact dvd_zero _)
    set M_s := S_s.image (fun J : Finset ℕ => -(subsetWordNum L J : ℤ))
    let c_s : ℤ → ℂ := fun _ => (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ)
    have htrig : ∀ φ : ℝ, solPoly L s φ = ∑ m ∈ M_s, c_s m * ePhase ((m : ℝ) * φ) := fun φ => by
      unfold solPoly; rw [Finset.mul_sum]; dsimp only [M_s, c_s]
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun J _ => by congr 2
    simp_rw [htrig]; rw [trigPoly_parseval M_s c_s]
    have hnorm_c : ∀ m : ℤ, ‖c_s m‖ ^ 2 = (2 : ℝ) ^ (-(L : ℤ)) := fun _ => by
      dsimp only [c_s]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -(L : ℝ) / 2 * (2 : ℕ) = -(L : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, zpow_neg, zpow_natCast]
    simp_rw [hnorm_c]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact_mod_cast (by rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_range] : M_s.card = L.choose s)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbin : ∑ s ∈ Finset.range (L + 1), (L.choose s : ℝ) = (2 : ℝ) ^ L := by exact_mod_cast Nat.sum_range_choose L
  rw [hbin, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- Unconditional covariance decay corollary of `fSpine_three_pow_avg_le` (`Wave 277B Theorem 1B`):
for EVERY `1 ≤ d₀ ≤ d` with `d₀ ≤ L`:
`∫ φ in (0:ℝ)..1, fSpine L φ * fSpine L (3^d * φ) ≤ 2^(-L) ∑_{m < d₀} C(L, m)^2 + 2^L * (2/3)^d₀`! -/
private theorem fSpine_cov_le (L d d₀ : ℕ) (hd0_1 : 1 ≤ d₀) (hd0_d : d₀ ≤ d) (hd0_L : d₀ ≤ L) :
    ∫ φ in (0 : ℝ)..1, fSpine L φ * fSpine L ((3 : ℝ) ^ d * φ) ≤
      (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d₀, ((L.choose m : ℝ) ^ 2) +
        (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d₀ := by
  have hper_f : ∀ x : ℝ, fSpine L (x + 1) = fSpine L x := fun x => by simpa using fSpine_add_int L x 1
  have hper_3d : ∀ x : ℝ, fSpine L ((3 : ℝ) ^ d * (x + 1)) = fSpine L ((3 : ℝ) ^ d * x) := fun x => by
    have hrew : (3 : ℝ) ^ d * (x + 1) = (3 : ℝ) ^ d * x + (((3 ^ d : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [hrew, fSpine_add_int]
  have hper_prod : ∀ x : ℝ, fSpine L (x + 1) * fSpine L ((3 : ℝ) ^ d * (x + 1)) =
      fSpine L x * fSpine L ((3 : ℝ) ^ d * x) := fun x => by rw [hper_f, hper_3d]
  have hcont_prod : Continuous (fun φ : ℝ => fSpine L φ * fSpine L ((3 : ℝ) ^ d * φ)) :=
    (fSpine_continuous L).mul ((fSpine_continuous L).comp (continuous_const.mul continuous_id))
  -- For every `t : ℕ`, `fSpine L (3^d * (φ + t / 3^d₀)) = fSpine L (3^d * φ)` because `3^d₀ ∣ 3^d`!
  have h3d_inv : ∀ (t : ℕ) (φ : ℝ),
      fSpine L ((3 : ℝ) ^ d * (φ + (t : ℝ) / (3 ^ d₀ : ℝ))) = fSpine L ((3 : ℝ) ^ d * φ) := by
    intro t φ
    have hrew : (3 : ℝ) ^ d * (φ + (t : ℝ) / (3 ^ d₀ : ℝ)) =
        (3 : ℝ) ^ d * φ + (((3 ^ (d - d₀) * t : ℕ) : ℤ) : ℝ) := by
      have hpow : (3 : ℝ) ^ d = (3 : ℝ) ^ (d - d₀) * (3 : ℝ) ^ d₀ := by
        rw [← pow_add, Nat.sub_add_cancel hd0_d]
      have h3ne : (3 : ℝ) ^ d₀ ≠ 0 := by positivity
      push_cast; rw [mul_add]; congr 1; rw [hpow]; field_simp [h3ne]
    rw [hrew, fSpine_add_int]
  -- Average the integral over shifts `φ ↦ φ + t / 3^d₀` (`t ∈ range (3^d₀)`):
  have havg_eq :
      ∫ φ in (0 : ℝ)..1, fSpine L φ * fSpine L ((3 : ℝ) ^ d * φ) =
      ∫ φ in (0 : ℝ)..1, ((3 : ℝ) ^ (-(d₀ : ℤ)) * ∑ t ∈ Finset.range (3 ^ d₀), fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ))) *
        fSpine L ((3 : ℝ) ^ d * φ) := by
    have hshift_t : ∀ t ∈ Finset.range (3 ^ d₀),
        ∫ φ in (0 : ℝ)..1, fSpine L φ * fSpine L ((3 : ℝ) ^ d * φ) =
        ∫ φ in (0 : ℝ)..1, fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ)) * fSpine L ((3 : ℝ) ^ d * φ) := fun t _ => by
      rw [← periodic_integral_shift hcont_prod hper_prod ((t : ℝ) / (3 ^ d₀ : ℝ))]
      refine intervalIntegral.integral_congr fun φ _ => by rw [h3d_inv t φ]
    have hsum_eq :
        (3 : ℝ) ^ (-(d₀ : ℤ)) * ∑ t ∈ Finset.range (3 ^ d₀),
          ∫ φ in (0 : ℝ)..1, fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ)) * fSpine L ((3 : ℝ) ^ d * φ) =
        ∫ φ in (0 : ℝ)..1, fSpine L φ * fSpine L ((3 : ℝ) ^ d * φ) := by
      rw [← Finset.sum_congr rfl hshift_t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        zpow_neg, zpow_natCast]
      have h3ne : (3 : ℝ) ^ d₀ ≠ 0 := by positivity
      push_cast; rw [inv_mul_cancel₀ h3ne, one_mul]
    rw [← hsum_eq, ← intervalIntegral_finset_sum_w280 (Finset.range (3 ^ d₀))
      (fun t φ => fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ)) * fSpine L ((3 : ℝ) ^ d * φ)) (fun t _ =>
      (((fSpine_continuous L).comp (continuous_id.add continuous_const)).mul
        ((fSpine_continuous L).comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => by rw [mul_assoc, Finset.sum_mul]
  rw [havg_eq]
  set C := (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range d₀, ((L.choose m : ℝ) ^ 2) + (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d₀
  have hcont_L : Continuous (fun φ : ℝ =>
      ((3 : ℝ) ^ (-(d₀ : ℤ)) * ∑ t ∈ Finset.range (3 ^ d₀), fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ))) *
        fSpine L ((3 : ℝ) ^ d * φ)) :=
    (continuous_const.mul (continuous_finset_sum_w280 _ _ fun t _ => (fSpine_continuous L).comp (continuous_id.add continuous_const))).mul
      ((fSpine_continuous L).comp (continuous_const.mul continuous_id))
  have hcont_R : Continuous (fun φ : ℝ => C * fSpine L ((3 : ℝ) ^ d * φ)) :=
    continuous_const.mul ((fSpine_continuous L).comp (continuous_const.mul continuous_id))
  calc ∫ φ in (0 : ℝ)..1, ((3 : ℝ) ^ (-(d₀ : ℤ)) * ∑ t ∈ Finset.range (3 ^ d₀), fSpine L (φ + (t : ℝ) / (3 ^ d₀ : ℝ))) *
          fSpine L ((3 : ℝ) ^ d * φ)
      ≤ ∫ φ in (0 : ℝ)..1, C * fSpine L ((3 : ℝ) ^ d * φ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont_L.intervalIntegrable 0 1) (hcont_R.intervalIntegrable 0 1)
          (fun φ _ => mul_le_mul_of_nonneg_right (fSpine_three_pow_avg_le L d₀ hd0_1 hd0_L φ) (fSpine_nonneg _ _))
    _ = C * ∫ φ in (0 : ℝ)..1, fSpine L (((3 ^ d : ℕ) : ℝ) * φ) := by rw [intervalIntegral.integral_const_mul]; push_cast; rfl
    _ = C * 1 := by
        rw [periodic_integral_mul_nat (fSpine_continuous L) hper_f (Nat.one_le_pow d 3 (by decide)),
          integral_fSpine_eq_one L]
    _ = C := mul_one C

/-- Exact mean of `subsetWordNum L J` over all `2^L` subsets `J ⊆ range L` (`Wave 278B Theorem 2A (2.1)`):
`∑_{J ⊆ range L} subsetWordNum L J = L * 4^(L - 1)` for every `L ≥ 1`! -/
private theorem sum_subsetWordNum_powerset (L : ℕ) (hL : 1 ≤ L) :
    ∑ J ∈ (Finset.range L).powerset, subsetWordNum L J = L * 4 ^ (L - 1) := by
  unfold subsetWordNum
  -- Swap `J` and `j ∈ range L`:
  have hswap :
      ∑ J ∈ (Finset.range L).powerset, ∑ j ∈ J, 3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j) =
      ∑ j ∈ Finset.range L, ∑ J ∈ ((Finset.range L).powerset).filter (fun J => j ∈ J),
        3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j) := by
    have h1 : ∀ J ∈ (Finset.range L).powerset,
        ∑ j ∈ J, 3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j) =
        ∑ j ∈ Finset.range L, if j ∈ J then 3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j) else 0 := fun J hJ => by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_powerset.mp hJ h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ j ∈ Finset.range L,
      ∑ J ∈ ((Finset.range L).powerset).filter (fun J => j ∈ J),
        3 ^ ((J.filter (· < j)).card) * 2 ^ (L - 1 - j) = 4 ^ (L - 1) := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    -- Biject `{J ⊆ range L | j ∈ J}` with `(A, B) ∈ powerset (range j) × powerset (Ico (j+1) L)`!
    have hbij :
        ∑ J ∈ ((Finset.range L).powerset).filter (fun J => j ∈ J), 3 ^ ((J.filter (· < j)).card) =
        ∑ A ∈ (Finset.range j).powerset, ∑ _B ∈ (Finset.Ico (j + 1) L).powerset, 3 ^ A.card := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => insert j (p.1 ∪ p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨A, B⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, Finset.mem_insert_self j _⟩
        rcases Finset.mem_insert.mp hx with rfl | hxAB
        · exact Finset.mem_range.mpr hjL
        · rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (Finset.mem_powerset.mp hA hxA)) hjL)
          · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB hxB)).2
      · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hA₁, hB₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hA₂, hB₂⟩
        have hAeq : A₁ = A₂ := by
          ext x; constructor
          · intro hx
            have hxlt : x < j := Finset.mem_range.mp (Finset.mem_powerset.mp hA₁ hx)
            have hxS : x ∈ insert j (A₂ ∪ B₂) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
            rcases Finset.mem_insert.mp hxS with rfl | hxAB
            · exact False.elim (lt_irrefl _ hxlt)
            · rcases Finset.mem_union.mp hxAB with hxA2 | hxB2
              · exact hxA2
              · have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB₂ hxB2)).1; omega
          · intro hx
            have hxlt : x < j := Finset.mem_range.mp (Finset.mem_powerset.mp hA₂ hx)
            have hxS : x ∈ insert j (A₁ ∪ B₁) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
            rcases Finset.mem_insert.mp hxS with rfl | hxAB
            · exact False.elim (lt_irrefl _ hxlt)
            · rcases Finset.mem_union.mp hxAB with hxA1 | hxB1
              · exact hxA1
              · have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB₁ hxB1)).1; omega
        have hBeq : B₁ = B₂ := by
          ext x; constructor
          · intro hx
            have hxgt : j < x := by have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB₁ hx)).1; omega
            have hxS : x ∈ insert j (A₂ ∪ B₂) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
            rcases Finset.mem_insert.mp hxS with rfl | hxAB
            · exact False.elim (lt_irrefl _ hxgt)
            · rcases Finset.mem_union.mp hxAB with hxA2 | hxB2
              · have := Finset.mem_range.mp (Finset.mem_powerset.mp hA₂ hxA2); omega
              · exact hxB2
          · intro hx
            have hxgt : j < x := by have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB₂ hx)).1; omega
            have hxS : x ∈ insert j (A₁ ∪ B₁) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
            rcases Finset.mem_insert.mp hxS with rfl | hxAB
            · exact False.elim (lt_irrefl _ hxgt)
            · rcases Finset.mem_union.mp hxAB with hxA1 | hxB1
              · have := Finset.mem_range.mp (Finset.mem_powerset.mp hA₁ hxA1); omega
              · exact hxB1
        subst hAeq; subst hBeq; rfl
      · intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJp, hjJ⟩
        have hJsub := Finset.mem_powerset.mp hJp
        refine ⟨(J.filter (· < j), J.filter (· > j)), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩, ?_⟩
        · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxJ, hxgt⟩
          exact Finset.mem_Ico.mpr ⟨by omega, Finset.mem_range.mp (hJsub hxJ)⟩
        · ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩); exact hjJ; exact hx; exact hx
          · intro hx; rcases lt_trichotomy x j with h | rfl | h
            · exact Or.inr (Or.inl ⟨hx, h⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hx, h⟩)
      · rintro ⟨A, B⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
        have hfilt : (insert j (A ∪ B)).filter (· < j) = A := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]; constructor
          · rintro ⟨rfl | hxA | hxB, hlt⟩
            · exact False.elim (lt_irrefl _ hlt)
            · exact hxA
            · have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hB hxB)).1; omega
          · intro hxA; exact ⟨Or.inr (Or.inl hxA), Finset.mem_range.mp (Finset.mem_powerset.mp hA hxA)⟩
        rw [hfilt]
    have hsum3 : ∑ A ∈ (Finset.range j).powerset, 3 ^ A.card = 4 ^ j := by
      have hgen : ∀ n : ℕ, ∑ A ∈ (Finset.range n).powerset, 3 ^ A.card = 4 ^ n := by
        intro n
        have hpart : ∑ A ∈ (Finset.range n).powerset, 3 ^ A.card =
            ∑ k ∈ Finset.range (n + 1), ∑ _A ∈ (Finset.range n).powersetCard k, 3 ^ k := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
            (fun A hA => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card (Finset.mem_powerset.mp hA)).trans (by simp))))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hfeq : ((Finset.range n).powerset).filter (fun A => A.card = k) = (Finset.range n).powersetCard k := by
            ext A; simp [Finset.mem_powersetCard, Finset.mem_powerset]
          rw [hfeq]
          exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
        rw [hpart]
        have hbin : ∑ k ∈ Finset.range (n + 1), ∑ _A ∈ (Finset.range n).powersetCard k, 3 ^ k =
            ∑ k ∈ Finset.range (n + 1), 3 ^ k * 1 ^ (n - k) * n.choose k := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul, one_pow, mul_one, mul_comm]
        have h4pow : 4 ^ n = (3 + 1) ^ n := by norm_num
        rw [hbin, h4pow, add_pow]; simp
      exact hgen j
    rw [← Finset.sum_mul, hbij]
    have hinner : ∑ A ∈ (Finset.range j).powerset, ∑ _B ∈ (Finset.Ico (j + 1) L).powerset, 3 ^ A.card =
        4 ^ j * 2 ^ (L - 1 - j) := by
      have hcardB : ((Finset.Ico (j + 1) L).powerset).card = 2 ^ (L - 1 - j) := by
        rw [Finset.card_powerset, Nat.card_Ico]; congr 1; omega
      simp_rw [Finset.sum_const, hcardB, smul_eq_mul, ← Finset.mul_sum, hsum3]; ring
    rw [hinner, mul_assoc, ← mul_pow, show 2 * 2 = 4 by norm_num, ← pow_add, show j + (L - 1 - j) = L - 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem solOutClip_loewner_and_cap :
    ∀ (L W : ℕ) (Mstar : ℝ), 0 < Mstar → ∀ (φ : ℝ) (x : Fin W → ℂ),
      0 ≤ (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ∧
      (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ≤
        (∑ a : Fin W, ∑ b : Fin W, star (x a) * solGram L W φ a b * x b).re ∧
      (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ≤
        Mstar * ∑ a : Fin W, ‖x a‖ ^ 2 := by
  -- Helper identity for quadratic forms of `∑_s w_s v_s v_s^*`:
  have hquad : ∀ (L W : ℕ) (w : ℕ → ℝ) (φ : ℝ) (x : Fin W → ℂ),
      (∑ a : Fin W, ∑ b : Fin W, star (x a) *
        (∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ b)) * x b).re =
      ∑ s ∈ Finset.range (W + L), w s * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 := by
    intro L W w φ x
    have hC :
        ∑ a : Fin W, ∑ b : Fin W, star (x a) *
          (∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ b)) * x b =
        ∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * ((‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ a b : Fin W,
          star (x a) * (∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ b)) * x b =
          ∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * ((star (x a) * solVec L W s φ a) * star (star (x b) * solVec L W s φ b)) := by
        intro a b; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by rw [star_mul, star_star]; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hswap : ∀ b : Fin W,
          ∑ a : Fin W, ∑ s ∈ Finset.range (W + L), ((w s : ℝ) : ℂ) * ((star (x a) * solVec L W s φ a) * star (star (x b) * solVec L W s φ b)) =
          ∑ s ∈ Finset.range (W + L), ∑ a : Fin W, ((w s : ℝ) : ℂ) * ((star (x a) * solVec L W s φ a) * star (star (x b) * solVec L W s φ b)) :=
        fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun b _ => hswap b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      calc ∑ a : Fin W, ∑ b : Fin W, ((w s : ℝ) : ℂ) * ((star (x a) * solVec L W s φ a) * star (star (x b) * solVec L W s φ b))
          = ((w s : ℝ) : ℂ) * ∑ a : Fin W, ∑ b : Fin W, (star (x a) * solVec L W s φ a) * star (star (x b) * solVec L W s φ b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = ((w s : ℝ) : ℂ) * ((∑ a : Fin W, star (x a) * solVec L W s φ a) * star (∑ b : Fin W, star (x b) * solVec L W s φ b)) := by
              rw [star_sum, Finset.sum_mul_sum]
        _ = ((w s : ℝ) : ℂ) * ((‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow, mul_comm (∑ a : Fin W, _), RCLike.star_def, Complex.conj_mul']
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  intro L W Mstar hM φ x
  have hclip := hquad L W (fun s => solOutQ L W Mstar s φ) φ x
  have hgram := hquad L W (fun _ => 1) φ x
  have hgram_eq :
      (∑ a : Fin W, ∑ b : Fin W, star (x a) * solGram L W φ a b * x b).re =
      ∑ s ∈ Finset.range (W + L), ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 := by
    have h1 : ∀ a b : Fin W, solGram L W φ a b =
        ∑ s ∈ Finset.range (W + L), (((1 : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ b)) := fun a b => by
      unfold solGram; refine Finset.sum_congr rfl fun s _ => by simp
    simp_rw [h1]; rw [hgram]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [show (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re =
        ∑ s ∈ Finset.range (W + L), solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 from hclip]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (solOutQ_bounds L W hM s φ).1 (sq_nonneg _)
  · rw [hgram_eq, show (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re =
        ∑ s ∈ Finset.range (W + L), solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 from hclip]
    exact Finset.sum_le_sum fun s _ => mul_le_of_le_one_left (sq_nonneg _) (solOutQ_bounds L W hM s φ).2.1
  · rw [show (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re =
        ∑ s ∈ Finset.range (W + L), solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 from hclip]
    have hterm_s : ∀ s ∈ Finset.range (W + L),
        solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 ≤
        (Mstar / ((L : ℝ) + 1)) * ∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0 := by
      intro s _
      have hcs : ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2 ≤
          (∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0) *
          (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2) := by
        have htri : ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ≤
            ∑ a : Fin W, (if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ else 0) * ‖solVec L W s φ a‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          by_cases hcond : a.val ≤ s ∧ s ≤ a.val + L
          · rw [ite_eq_left hcond, norm_mul, norm_star]
          · have hv0 : solVec L W s φ a = 0 := by unfold solVec; exact ite_eq_right hcond
            rw [hv0, mul_zero, norm_zero, ite_eq_right hcond, zero_mul]
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin W))
          (fun a => if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ else 0)
          (fun a => ‖solVec L W s φ a‖)
        have hrew : ∑ a : Fin W, (if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ else 0) ^ 2 =
            ∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [← hrew]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      calc solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2
          ≤ solOutQ L W Mstar s φ * ((∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0) *
              (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (solOutQ_bounds L W hM s φ).1
        _ = (solOutQ L W Mstar s φ * (∑ a : Fin W, ‖solVec L W s φ a‖ ^ 2)) *
              (∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0) := by ring
        _ ≤ (Mstar / ((L : ℝ) + 1)) * (∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0) :=
            mul_le_mul_of_nonneg_right (solOutQ_bounds L W hM s φ).2.2
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    calc ∑ s ∈ Finset.range (W + L), solOutQ L W Mstar s φ * ‖∑ a : Fin W, star (x a) * solVec L W s φ a‖ ^ 2
        ≤ ∑ s ∈ Finset.range (W + L), (Mstar / ((L : ℝ) + 1)) * ∑ a : Fin W, if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0 :=
          Finset.sum_le_sum hterm_s
      _ = (Mstar / ((L : ℝ) + 1)) * ∑ a : Fin W, ∑ s ∈ Finset.range (W + L), if a.val ≤ s ∧ s ≤ a.val + L then ‖x a‖ ^ 2 else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Mstar / ((L : ℝ) + 1)) * ∑ a : Fin W, ((L : ℝ) + 1) * ‖x a‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfeq : (Finset.range (W + L)).filter (fun s => a.val ≤ s ∧ s ≤ a.val + L) =
              Finset.Icc a.val (a.val + L) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            exact ⟨fun h => h.2, fun h => ⟨by have := a.isLt; omega, h⟩⟩
          rw [hfeq, Nat.card_Icc, show a.val + L + 1 - a.val = L + 1 by omega]; push_cast; rfl
      _ = Mstar * ∑ a : Fin W, ‖x a‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- PART 2 of Theorem 7: 6-line pointwise-on-`ℝ` matrix-diagonal extinction. -/
private theorem solDeltaOut_diag_le :
    ∀ (L W : ℕ) (Mstar : ℝ), 0 < Mstar → ∀ (ε : ℝ),
      (∀ ψ₀ : ℝ, spineProb L ψ₀ (fun φ => Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L φ) ≤ ε) →
      ∀ (θ₀ : ℝ) (a : Fin W), (solDeltaOut L W Mstar θ₀ a a).re ≤ 3 * ε := by
  have hpart2_pt : ∀ (L W : ℕ) (Mstar : ℝ), 0 < Mstar → ∀ (φ : ℝ) (a : Fin W),
      (solOutExcess L W Mstar φ a a).re ≤
        (if Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L ((3 : ℝ) ^ a.val * φ) then fSpine L ((3 : ℝ) ^ a.val * φ) else 0) +
        (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
          if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
            (if Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L ((3 : ℝ) ^ b.val * φ) then fSpine L ((3 : ℝ) ^ b.val * φ) else 0)
          else 0 := by
    intro L W Mstar hM φ a
    set τ := Mstar / ((L : ℝ) + 1) ^ 2
    set τ' := Mstar / ((L : ℝ) + 1) ^ 3
    have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
    have hτ'_pos : 0 < τ' := by dsimp only [τ']; positivity
    have hex_aa : (solOutExcess L W Mstar φ a a).re =
        ∑ m ∈ Finset.range (L + 1), (1 - solOutQ L W Mstar (a.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2 := by
      unfold solOutExcess solGram solOutClip
      rw [← Finset.sum_sub_distrib, Complex.re_sum]
      have hterm_s : ∀ s ∈ Finset.range (W + L),
          (solVec L W s φ a * star (solVec L W s φ a) -
            ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ a)).re =
          if a.val ≤ s ∧ s ≤ a.val + L then
            (1 - solOutQ L W Mstar s φ) * ‖solPoly L (s - a.val) ((3 : ℝ) ^ a.val * φ)‖ ^ 2
          else 0 := by
        intro s _
        have hrew : solVec L W s φ a * star (solVec L W s φ a) -
            ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ a) =
            (((1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
          have hnsq : solVec L W s φ a * star (solVec L W s φ a) = ((‖solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
          rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← hnsq]; ring
        rw [hrew, Complex.ofReal_re]
        unfold solVec; split_ifs
        · rw [norm_star]
        · simp
      rw [Finset.sum_congr rfl hterm_s, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun m _ => a.val + m) ?_ ?_ ?_ ?_
      · intro m hm; have hmL := Finset.mem_range.mp hm; have haW := a.isLt
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro s hs; rcases Finset.mem_filter.mp hs with ⟨_, h1, h2⟩
        exact ⟨s - a.val, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m _; rw [Nat.add_sub_cancel_left]
    rw [hex_aa]
    by_cases hgt : τ' < fSpine L ((3 : ℝ) ^ a.val * φ)
    · rw [ite_eq_left hgt]
      have h1 : ∑ m ∈ Finset.range (L + 1), (1 - solOutQ L W Mstar (a.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2 ≤
          fSpine L ((3 : ℝ) ^ a.val * φ) := by
        unfold fSpine; refine Finset.sum_le_sum fun m _ => ?_
        have hq := (solOutQ_bounds L W hM (a.val + m) φ).1
        nlinarith [sq_nonneg ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖]
      have h2 : 0 ≤ (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
          if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
            (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then fSpine L ((3 : ℝ) ^ b.val * φ) else 0)
          else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => by split_ifs <;> [exact fSpine_nonneg _ _; exact le_rfl; exact le_rfl])
      linarith
    · rw [ite_eq_right hgt, zero_add]
      have hle_τ' : fSpine L ((3 : ℝ) ^ a.val * φ) ≤ τ' := not_lt.mp hgt
      -- For each `m`, `‖P_{L, m}‖^2 ≤ τ'` and `1 - q_s ≤ 1_{E_s}`!
      have h1_sub_q : ∀ s : ℕ, 1 - solOutQ L W Mstar s φ ≤
          (1 / τ) * ∑ b : Fin W,
            if b.val ≤ s ∧ s ≤ b.val + L then
              (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (s - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0)
            else 0 := by
        intro s
        set S := ∑ b : Fin W, ‖solVec L W s φ b‖ ^ 2
        by_cases hS : Mstar / ((L : ℝ) + 1) < S
        · -- By pigeonhole, some `b : Fin W` with `b ≤ s ≤ b + L` has `‖solPoly L (s - b) (3^b φ)‖^2 > τ`!
          have hex : ∃ b : Fin W, b.val ≤ s ∧ s ≤ b.val + L ∧ τ < ‖solPoly L (s - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 := by
            by_contra hall; push Not at hall
            have hsum_le : S ≤ Mstar / ((L : ℝ) + 1) := by
              have hpt : ∀ b : Fin W, ‖solVec L W s φ b‖ ^ 2 ≤ if b.val ≤ s ∧ s ≤ b.val + L then τ else 0 := fun b => by
                unfold solVec; by_cases hc : b.val ≤ s ∧ s ≤ b.val + L
                · rw [ite_eq_left hc, ite_eq_left hc, norm_star]; exact hall b hc.1 hc.2
                · rw [ite_eq_right hc, ite_eq_right hc, norm_zero, zero_pow (by decide : 2 ≠ 0)]
              have hcard_le : ((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ s ∧ s ≤ b.val + L)).card ≤ L + 1 := by
                have hinj : Set.InjOn (fun b : Fin W => b.val) ((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ s ∧ s ≤ b.val + L)) :=
                  fun b₁ _ b₂ _ h => Fin.ext h
                have hsub : ((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ s ∧ s ≤ b.val + L)).image Fin.val ⊆
                    Finset.Icc (s - L) s := by
                  intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
                  rcases (Finset.mem_filter.mp hb).2 with ⟨h1, h2⟩
                  exact Finset.mem_Icc.mpr ⟨by omega, h1⟩
                calc _ = (((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ s ∧ s ≤ b.val + L)).image Fin.val).card :=
                      (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.Icc (s - L) s).card := Finset.card_le_card hsub
                  _ ≤ L + 1 := by rw [Nat.card_Icc]; omega
              calc S ≤ ∑ b : Fin W, if b.val ≤ s ∧ s ≤ b.val + L then τ else 0 := Finset.sum_le_sum fun b _ => hpt b
                _ = (((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ s ∧ s ≤ b.val + L)).card : ℝ) * τ := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((L : ℝ) + 1) * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hτ_pos.le
                _ = Mstar / ((L : ℝ) + 1) := by dsimp only [τ]; field_simp [(by positivity : (L : ℝ) + 1 ≠ 0)]
            linarith
          rcases hex with ⟨b₀, hb1, hb2, hbτ⟩
          have hf_gt : τ < fSpine L ((3 : ℝ) ^ b₀.val * φ) := by
            have hle : ‖solPoly L (s - b₀.val) ((3 : ℝ) ^ b₀.val * φ)‖ ^ 2 ≤ fSpine L ((3 : ℝ) ^ b₀.val * φ) :=
              Finset.single_le_sum (f := fun k => ‖solPoly L k ((3 : ℝ) ^ b₀.val * φ)‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
            linarith
          have hsingle : τ ≤ ∑ b : Fin W, if b.val ≤ s ∧ s ≤ b.val + L then
              (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (s - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0) else 0 := by
            have h1 := Finset.single_le_sum (f := fun b : Fin W => if b.val ≤ s ∧ s ≤ b.val + L then
              (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (s - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0) else 0)
              (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ b₀)
            rw [ite_eq_left ⟨hb1, hb2⟩, ite_eq_left hf_gt] at h1
            linarith
          have hq0 := (solOutQ_bounds L W hM s φ).1
          have hmul := mul_le_mul_of_nonneg_left hsingle (show 0 ≤ 1 / τ by positivity)
          rw [one_div_mul_cancel hτ_pos.ne'] at hmul
          linarith
        · push Not at hS
          have hq1 : solOutQ L W Mstar s φ = 1 := by
            unfold solOutQ; by_cases hS0 : S = 0
            · exact ite_eq_left hS0
            · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
              rw [ite_eq_right hS0, min_eq_left ((one_le_div hS_pos).mpr hS)]
          rw [hq1, sub_self]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      have hterm_m : ∀ m ∈ Finset.range (L + 1),
          (1 - solOutQ L W Mstar (a.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2 ≤
          (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
            if b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L then
              (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (a.val + m - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0)
            else 0 := by
        intro m hm
        have hP_le : ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2 ≤ τ' :=
          (Finset.single_le_sum (f := fun k => ‖solPoly L k ((3 : ℝ) ^ a.val * φ)‖ ^ 2)
            (fun _ _ => sq_nonneg _) hm).trans hle_τ'
        have h1mq_nn : 0 ≤ 1 - solOutQ L W Mstar (a.val + m) φ := sub_nonneg.mpr (solOutQ_bounds L W hM _ _).2.1
        have hrat : τ' * (1 / τ) = 1 / ((L : ℝ) + 1) := by
          dsimp only [τ, τ']; field_simp [hM.ne', (by positivity : (L : ℝ) + 1 ≠ 0)]
        calc (1 - solOutQ L W Mstar (a.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2
            ≤ (1 - solOutQ L W Mstar (a.val + m) φ) * τ' := mul_le_mul_of_nonneg_left hP_le h1mq_nn
          _ = τ' * (1 - solOutQ L W Mstar (a.val + m) φ) := mul_comm _ _
          _ ≤ τ' * ((1 / τ) * ∑ b : Fin W, _) := mul_le_mul_of_nonneg_left (h1_sub_q (a.val + m)) hτ'_pos.le
          _ = (1 / ((L : ℝ) + 1)) * ∑ b : Fin W, _ := by rw [← mul_assoc, hrat]
      calc ∑ m ∈ Finset.range (L + 1), (1 - solOutQ L W Mstar (a.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ a.val * φ)‖ ^ 2
          ≤ ∑ m ∈ Finset.range (L + 1), (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
              if b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L then
                (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (a.val + m - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0)
              else 0 := Finset.sum_le_sum hterm_m
        _ = (1 / ((L : ℝ) + 1)) * ∑ b : Fin W, ∑ m ∈ Finset.range (L + 1),
              if b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L then
                (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then ‖solPoly L (a.val + m - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2 else 0)
              else 0 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
              if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
                (if τ < fSpine L ((3 : ℝ) ^ b.val * φ) then fSpine L ((3 : ℝ) ^ b.val * φ) else 0)
              else 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity)
            by_cases hband : b.val ≤ a.val + L ∧ a.val ≤ b.val + L
            · rw [ite_eq_left hband]
              by_cases hgtb : τ < fSpine L ((3 : ℝ) ^ b.val * φ)
              · rw [ite_eq_left hgtb]
                simp_rw [ite_eq_left hgtb]
                rw [← Finset.sum_filter]
                have hinj : Set.InjOn (fun m => a.val + m - b.val)
                    ((Finset.range (L + 1)).filter (fun m => b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L)) := by
                  intro m₁ hm₁ m₂ hm₂ h
                  dsimp only at h
                  have := (Finset.mem_filter.mp hm₁).2.1; have := (Finset.mem_filter.mp hm₂).2.1; omega
                have hsub : ((Finset.range (L + 1)).filter (fun m => b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L)).image
                    (fun m => a.val + m - b.val) ⊆ Finset.range (L + 1) := by
                  intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
                  rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
                calc ∑ m ∈ (Finset.range (L + 1)).filter (fun m => b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L),
                        ‖solPoly L (a.val + m - b.val) ((3 : ℝ) ^ b.val * φ)‖ ^ 2
                    = ∑ k ∈ ((Finset.range (L + 1)).filter (fun m => b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L)).image
                          (fun m => a.val + m - b.val), ‖solPoly L k ((3 : ℝ) ^ b.val * φ)‖ ^ 2 :=
                      (Finset.sum_image (f := fun k => ‖solPoly L k ((3 : ℝ) ^ b.val * φ)‖ ^ 2)
                        (fun x hx y hy h => hinj hx hy h)).symm
                  _ ≤ fSpine L ((3 : ℝ) ^ b.val * φ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
              · rw [ite_eq_right hgtb]; simp [ite_eq_right hgtb]
            · rw [ite_eq_right hband]
              have hzero : ∀ m ∈ Finset.range (L + 1), ¬ (b.val ≤ a.val + m ∧ a.val + m ≤ b.val + L) := fun m hm => by
                have := Finset.mem_range.mp hm; omega
              rw [Finset.sum_eq_zero fun m hm => ite_eq_right (hzero m hm)]
  -- Fiber-averaging `hpart2_pt` over `r ∈ range (2^L)` using `Nat.Coprime (3^b) (2^L)`!
  have hfiber_shift : ∀ (L b : ℕ) (c θ₀ : ℝ),
      (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
        (if c < fSpine L ((3 : ℝ) ^ b * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) then
          fSpine L ((3 : ℝ) ^ b * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) else 0) =
      spineProb L ((3 : ℝ) ^ b * θ₀) (fun φ => c < fSpine L φ) := by
    intro L b c θ₀
    unfold spineProb; refine congrArg ((2 : ℝ) ^ (-(L : ℤ)) * ·) ?_
    have hcop : Nat.Coprime (3 ^ b) (2 ^ L) := ((by decide : Nat.Coprime 3 2).pow_left b).pow_right L
    have hunit : IsUnit ((3 ^ b : ℕ) : ZMod (2 ^ L)) := (ZMod.isUnit_iff_coprime (3 ^ b) (2 ^ L)).mpr hcop
    refine Finset.sum_bij (fun r _ => (3 ^ b * r) % 2 ^ L) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < 2 ^ L := Finset.mem_range.mp hr₁
      have h2 : r₂ < 2 ^ L := Finset.mem_range.mp hr₂
      have hmod : ((3 ^ b : ℕ) : ZMod (2 ^ L)) * (r₁ : ZMod (2 ^ L)) = ((3 ^ b : ℕ) : ZMod (2 ^ L)) * (r₂ : ZMod (2 ^ L)) := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod (2 ^ L))) heq
        simpa [ZMod.natCast_mod, Nat.cast_mul] using hcast
      have hreq : (r₁ : ZMod (2 ^ L)) = (r₂ : ZMod (2 ^ L)) := hunit.mul_left_cancel hmod
      have hval := congrArg ZMod.val hreq
      simpa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using hval
    · intro s hs
      have hsL : s < 2 ^ L := Finset.mem_range.mp hs
      set u : ZMod (2 ^ L) := ((3 ^ b : ℕ) : ZMod (2 ^ L))⁻¹ * (s : ZMod (2 ^ L))
      refine ⟨u.val, Finset.mem_range.mpr (ZMod.val_lt u), ?_⟩
      have hcast : (((3 ^ b * u.val) % 2 ^ L : ℕ) : ZMod (2 ^ L)) = (s : ZMod (2 ^ L)) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        dsimp only [u]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by positivity : 0 < 2 ^ L)), ZMod.val_natCast_of_lt hsL] at hval
      exact hval
    · intro r _
      have hdiv := Nat.div_add_mod (3 ^ b * r) (2 ^ L)
      have harg : (3 : ℝ) ^ b * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) =
          ((3 : ℝ) ^ b * θ₀ + (((3 ^ b * r) % 2 ^ L : ℕ) : ℝ)) / (2 ^ L : ℝ) +
            (((3 ^ b * r / 2 ^ L : ℕ) : ℤ) : ℝ) := by
        have hnatR : (2 : ℝ) ^ L * ((3 ^ b * r / 2 ^ L : ℕ) : ℝ) + (((3 ^ b * r) % 2 ^ L : ℕ) : ℝ) =
            (3 : ℝ) ^ b * (r : ℝ) := by exact_mod_cast hdiv
        have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
        rw [Int.cast_natCast]; field_simp [h2ne]; linarith
      rw [harg, fSpine_add_int]
  intro L W Mstar hM ε hε θ₀ a
  have hε_nn : 0 ≤ ε := by
    have h1 := hε 0
    have hnn : 0 ≤ spineProb L 0 (fun φ => Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L φ) := by
      unfold spineProb; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
      split_ifs <;> [exact fSpine_nonneg _ _; exact le_rfl]
    exact hnn.trans h1
  have hτ'_le_τ : Mstar / ((L : ℝ) + 1) ^ 3 ≤ Mstar / ((L : ℝ) + 1) ^ 2 := by
    refine div_le_div_of_nonneg_left hM.le (by positivity) ?_
    have h1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
    nlinarith
  have hε_τ : ∀ ψ₀ : ℝ, spineProb L ψ₀ (fun φ => Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L φ) ≤ ε := by
    intro ψ₀
    refine (le_trans ?_ (hε ψ₀))
    unfold spineProb; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
    by_cases h1 : Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ))
    · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_lt hτ'_le_τ h1)]
    · rw [ite_eq_right h1]; split_ifs <;> [exact fSpine_nonneg _ _; exact le_rfl]
  have hre_delta : (solDeltaOut L W Mstar θ₀ a a).re =
      (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) a a).re := by
    unfold solDeltaOut; rw [Complex.re_ofReal_mul, Complex.re_sum]
  rw [hre_delta]
  have hband_card : (((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L)).card : ℝ) ≤
      2 * (L : ℝ) + 1 := by
    have hnat : ((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L)).card ≤ 2 * L + 1 := by
      have hsub : ((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L)).image Fin.val ⊆
          Finset.Icc (a.val - L) (a.val + L) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rcases (Finset.mem_filter.mp hb).2 with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h1⟩
      calc _ = (((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L)).image Fin.val).card :=
            (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm
        _ ≤ (Finset.Icc (a.val - L) (a.val + L)).card := Finset.card_le_card hsub
        _ ≤ 2 * L + 1 := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  calc (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L), (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) a a).re
      ≤ (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
          ((if Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L ((3 : ℝ) ^ a.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) then
              fSpine L ((3 : ℝ) ^ a.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) else 0) +
           (1 / ((L : ℝ) + 1)) * ∑ b : Fin W,
              if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
                (if Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) then
                  fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) else 0)
              else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hpart2_pt L W Mstar hM _ a) (by positivity)
    _ = spineProb L ((3 : ℝ) ^ a.val * θ₀) (fun φ => Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L φ) +
        (1 / ((L : ℝ) + 1)) * ∑ b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L),
          spineProb L ((3 : ℝ) ^ b.val * θ₀) (fun φ => Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L φ) := by
        rw [Finset.sum_add_distrib, mul_add, hfiber_shift L a.val _ θ₀]
        congr 1
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hpull : ∀ b : Fin W,
            ∑ r ∈ Finset.range (2 ^ L),
              (if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
                (if Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) then
                  fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) else 0)
              else 0) =
            if b.val ≤ a.val + L ∧ a.val ≤ b.val + L then
              ∑ r ∈ Finset.range (2 ^ L),
                (if Mstar / ((L : ℝ) + 1) ^ 2 < fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) then
                  fSpine L ((3 : ℝ) ^ b.val * ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ))) else 0)
            else 0 := fun b => by split_ifs <;> simp
        simp_rw [hpull]
        rw [← Finset.sum_filter, mul_left_comm, Finset.mul_sum]
        refine congrArg ((1 / ((L : ℝ) + 1)) * ·) ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hfiber_shift L b.val _ θ₀]
    _ ≤ ε + (1 / ((L : ℝ) + 1)) * ∑ _b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L), ε :=
        add_le_add (hε _) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hε_τ _) (by positivity))
    _ = ε + (((Finset.univ : Finset (Fin W)).filter (fun b => b.val ≤ a.val + L ∧ a.val ≤ b.val + L)).card : ℝ) / ((L : ℝ) + 1) * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε + ((2 * (L : ℝ) + 1) / ((L : ℝ) + 1)) * ε := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hband_card (by positivity)) hε_nn)
    _ ≤ 3 * ε := by
        have h2 : (2 * (L : ℝ) + 1) / ((L : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        nlinarith

/-- PART 3 of Theorem 7: Unconditional operator-norm closure `‖DeltaBar_out‖_op → 0` in `Target B*`. -/
private theorem solDeltaBarOut_row_sum_tendsto :
    ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ W : ℕ, W ≤ L ^ 2 → ∀ a : Fin W,
      ∑ b : Fin W, ‖solDeltaBarOut L W ((2 : ℝ) ^ L / ((L : ℝ) ^ 10)) a b‖ < δ := by
  intro δ hδ
  -- Extract the `A = 14` exponential-supermartingale decay constants `C₁, c₀` from Theorem 5!
  rcases theorem_sol_unconditional_exp_supermartingale_hb1.2 14 (by norm_num) with ⟨C₁, c₀, hC1_pos, hc0_pos, hT5⟩
  -- Elementary helper: `2^(-L) * (∑_{m < L / 10} C(L, m))^2 ≤ (99 / 100)^L` for ALL `L ≥ 1`!
  have hbinom_tail : ∀ L : ℕ, (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range (L / 10), ((L.choose m : ℝ) ^ 2) ≤ (99 / 100 : ℝ) ^ L := by
    intro L
    have hsum_sq : ∑ m ∈ Finset.range (L / 10), ((L.choose m : ℝ) ^ 2) ≤ (∑ m ∈ Finset.range (L / 10), (L.choose m : ℝ)) ^ 2 := by
      have hgen : ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 ≤ f x) → ∑ x ∈ S, (f x) ^ 2 ≤ (∑ x ∈ S, f x) ^ 2 := by
        intro S f
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert x S hx ih =>
          intro hf
          rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
          have h1 := ih (fun y hy => hf y (Finset.mem_insert_of_mem hy))
          have h2 : 0 ≤ 2 * f x * ∑ y ∈ S, f y := mul_nonneg (mul_nonneg (by norm_num) (hf x (Finset.mem_insert_self x S)))
            (Finset.sum_nonneg fun y hy => hf y (Finset.mem_insert_of_mem hy))
          linarith
      exact hgen _ _ (fun _ _ => Nat.cast_nonneg _)
    have hchern : ∑ m ∈ Finset.range (L / 10), (L.choose m : ℝ) ≤ (9 : ℝ) ^ ((L : ℝ) / 10) * (10 / 9 : ℝ) ^ L := by
      have h1 : ∑ m ∈ Finset.range (L / 10), (L.choose m : ℝ) ≤
          (9 : ℝ) ^ ((L : ℝ) / 10) * ∑ m ∈ Finset.range (L / 10), (L.choose m : ℝ) * (1 / 9 : ℝ) ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : (m : ℝ) ≤ (L : ℝ) / 10 := by
          have hlt : m < L / 10 := Finset.mem_range.mp hm
          have hmul : 10 * m ≤ L := by omega
          have hR : 10 * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmul
          linarith
        have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ ((L : ℝ) / 10) * (1 / 9 : ℝ) ^ m := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (9 : ℝ) m, ← Real.rpow_neg (by norm_num),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 9)]
          exact Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) (L.choose m)]
      have h2 : ∑ m ∈ Finset.range (L / 10), (L.choose m : ℝ) * (1 / 9 : ℝ) ^ m ≤
          ∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 / 9 : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
      have h3 : ∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 / 9 : ℝ) ^ m = (10 / 9 : ℝ) ^ L := by
        have hbin := add_pow (1 / 9 : ℝ) 1 L
        rw [show (1 / 9 : ℝ) + 1 = 10 / 9 by norm_num] at hbin
        rw [hbin]; refine Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity))
    have hbase_le : (9 : ℝ) ^ (1 / 5 : ℝ) * (100 / 162 : ℝ) ≤ 99 / 100 := by
      have hpow5 : ((9 : ℝ) ^ (1 / 5 : ℝ) * (100 / 162 : ℝ)) ^ 5 ≤ (99 / 100 : ℝ) ^ 5 := by
        rw [mul_pow, ← Real.rpow_natCast ((9 : ℝ) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) hpow5
    calc (2 : ℝ) ^ (-(L : ℤ)) * ∑ m ∈ Finset.range (L / 10), ((L.choose m : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (-(L : ℤ)) * ((9 : ℝ) ^ ((L : ℝ) / 10) * (10 / 9 : ℝ) ^ L) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsum_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hchern 2)) (by positivity)
      _ = ((9 : ℝ) ^ (1 / 5 : ℝ) * (100 / 162 : ℝ)) ^ L := by
          rw [mul_pow, ← Real.rpow_natCast ((9 : ℝ) ^ ((L : ℝ) / 10)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9),
            show (L : ℝ) / 10 * (2 : ℕ) = (1 / 5 : ℝ) * (L : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9), Real.rpow_natCast,
            zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, mul_comm L 2, pow_mul]
          rw [mul_left_comm, ← mul_pow, ← mul_pow]
          congr 1; norm_num
      _ ≤ (99 / 100 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) hbase_le L
  -- Choose `L₀` large enough so BOTH the near-band `O(log L * exp(-c₀ √(log L)))` AND far-band `O(L^(-1/2))` are `< δ / 2`!
  -- Step 1: `Tendsto` of `u(L) := (109 * log L + 3) * (3 * C₁ * exp(-c₀ √(log L)))` to `0`!
  have hnear_lim : ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      (109 * Real.log (L : ℝ) + 3) * (3 * C₁ * Real.exp (-c₀ * Real.sqrt (Real.log (L : ℝ)))) < δ / 2 := by
    -- For `t = c₀ √(log L) > 0`, `exp(-t) ≤ 6 / t^3` (from `t^3 / 6 ≤ exp(t)`), so `(log L) * exp(-c₀ √(log L)) ≤ (6 / c₀^3) / √(log L) → 0`!
    have hexp_t3 : ∀ t : ℝ, 0 < t → Real.exp (-t) ≤ 6 / t ^ 3 := by
      intro t ht
      have h1 := Real.sum_le_exp_of_nonneg ht.le 4
      have hsum4 : ∑ i ∈ Finset.range 4, t ^ i / (i.factorial : ℝ) = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum4] at h1
      have ht3 : t ^ 3 / 6 ≤ Real.exp t := by nlinarith [sq_nonneg t]
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left ht3 (inv_nonneg.mpr (Real.exp_pos t).le)
      rw [inv_mul_cancel₀ (Real.exp_pos t).ne'] at hmul
      linarith
    -- Choose `M` so `(109 * 6 / c₀^3 + 3 * 6 / c₀^3) * 3 * C₁ / M < δ / 2` and `M ≤ √(log L₁)`.
    set K_n : ℝ := 3 * C₁ * (112 * 6 / c₀ ^ 3)
    set M : ℝ := max 1 (2 * K_n / δ + 1)
    set L₁ : ℕ := max 16 (Nat.ceil (Real.exp (M ^ 2)))
    refine ⟨L₁, fun L hL => ?_⟩
    have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
    have hlog_ge : M ^ 2 ≤ Real.log (L : ℝ) := by
      have h1 : Real.exp (M ^ 2) ≤ (L : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hL))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hsq_ge : M ≤ Real.sqrt (Real.log (L : ℝ)) := by
      have := Real.sqrt_le_sqrt hlog_ge
      rwa [Real.sqrt_sq (by linarith)] at this
    have hlog_ge1 : 1 ≤ Real.log (L : ℝ) := by nlinarith
    set s := Real.sqrt (Real.log (L : ℝ))
    have hs_pos : 0 < s := by linarith
    have hs_sq : s ^ 2 = Real.log (L : ℝ) := Real.sq_sqrt (by linarith)
    have he := hexp_t3 (c₀ * s) (mul_pos hc0_pos hs_pos)
    have hterm1 : (109 * Real.log (L : ℝ) + 3) ≤ 112 * s ^ 2 := by rw [hs_sq]; linarith
    have hprod : (109 * Real.log (L : ℝ) + 3) * (3 * C₁ * Real.exp (-c₀ * s)) ≤ K_n / s := by
      have hneg : -c₀ * s = -(c₀ * s) := by ring
      rw [hneg]
      calc (109 * Real.log (L : ℝ) + 3) * (3 * C₁ * Real.exp (-(c₀ * s)))
          ≤ (112 * s ^ 2) * (3 * C₁ * (6 / (c₀ * s) ^ 3)) :=
            mul_le_mul hterm1 (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
        _ = K_n / s := by dsimp only [K_n]; field_simp [hc0_pos.ne', hs_pos.ne']
    have hK_lt : K_n / s < δ / 2 := by
      have hM_gt : 2 * K_n / δ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rw [div_lt_iff₀ hs_pos]
      have h1 : 2 * K_n < δ * s := by
        have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hM_gt hsq_ge)
        linarith
      linarith
    exact lt_of_le_of_lt hprod hK_lt
  -- Step 2: Far-band tail `2 * L * (3 * L^7 * (L^(-9) + (99/100)^(L/2) + (2/3)^(L/20))) < δ / 2` for `L ≥ L₂`!
  have hfar_lim : ∃ L₂ : ℕ, ∀ L : ℕ, L₂ ≤ L →
      2 * (L : ℝ) * (Real.sqrt (8 * (L : ℝ) ^ 13) *
        (Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)))) < δ / 2 := by
    -- Bound `(99/100)^(L/2) ≤ C / L^9` and `(2/3)^(L/20) ≤ C / L^9` using `1 + x ≤ exp(x)` ⇒ `x^10 / 10! ≤ exp(x)`!
    -- Even simpler: `((100/99)^k) ≥ (k / 100)^10 / 10!`? Wait: `100 / 99 = 1 + 1/99`, so by `(1 + u)^n ≥ C(n, 10) u^10` or `exp(x) ≥ x^10 / 10!`!
    have hexp_10 : ∀ x : ℝ, 0 < x → x ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp x := fun x hx => by
      have h1 := Real.sum_le_exp_of_nonneg hx.le 11
      have h2 : x ^ 10 / (Nat.factorial 10 : ℝ) ≤ ∑ i ∈ Finset.range 11, x ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity) (Finset.mem_range.mpr (by decide))
      exact h2.trans h1
    have hdecay9 : ∀ (r : ℝ), 0 < r → r < 1 → ∃ C_r : ℝ, 0 < C_r ∧ ∀ L : ℕ, 1 ≤ L → r ^ L ≤ C_r / (L : ℝ) ^ 10 := by
      intro r hr0 hr1
      set a := -Real.log r
      have ha : 0 < a := neg_pos.mpr (Real.log_neg hr0 hr1)
      refine ⟨(Nat.factorial 10 : ℝ) / a ^ 10, by positivity, fun L hL1 => ?_⟩
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hrew : r ^ L = Real.exp (-(a * (L : ℝ))) := by
        dsimp only [a]; rw [neg_mul, neg_neg, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
      rw [hrew, Real.exp_neg, le_div_iff₀ (by positivity)]
      have h10 := hexp_10 (a * (L : ℝ)) (mul_pos ha hL_pos)
      rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial 10 : ℝ))] at h10
      have hinv := (inv_le_inv₀ (Real.exp_pos (a * (L : ℝ))) (by positivity : 0 < a ^ 10 * (L : ℝ) ^ 10 / (Nat.factorial 10 : ℝ))).mpr
        ((div_le_iff₀ (by positivity)).mpr (by linarith))
      have hmul := mul_le_mul_of_nonneg_right hinv (show 0 ≤ (L : ℝ) ^ 10 by positivity)
      refine hmul.trans_eq ?_
      field_simp [ha.ne', hL_pos.ne']
    rcases hdecay9 (Real.sqrt (99 / 100 : ℝ)) (by positivity) (by rw [Real.sqrt_lt' (by norm_num)]; norm_num) with ⟨C_a, hCa, hdec_a⟩
    rcases hdecay9 ((2 / 3 : ℝ) ^ (1 / 20 : ℝ)) (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)) with ⟨C_b, hCb, hdec_b⟩
    set K_f : ℝ := 6 * (C_a + (3 / 2 : ℝ) * C_b + 1)
    set L₂ : ℕ := max 100 (Nat.ceil ((2 * K_f / δ) ^ 2) + 1)
    refine ⟨L₂, fun L hL => ?_⟩
    have hL100 : 100 ≤ L := le_trans (le_max_left _ _) hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hsq_a : Real.sqrt ((99 / 100 : ℝ) ^ L) ≤ C_a / (L : ℝ) ^ 9 := by
      have h1 : Real.sqrt ((99 / 100 : ℝ) ^ L) = (Real.sqrt (99 / 100 : ℝ)) ^ L := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [h1]
      have h2 := hdec_a L (by omega)
      have h3 : C_a / (L : ℝ) ^ 10 ≤ C_a / (L : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left hCa.le (by positivity) (pow_le_pow_right₀ hL_ge1 (by decide))
      exact h2.trans h3
    have hsq_b : (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) ≤ ((3 / 2 : ℝ) * C_b) / (L : ℝ) ^ 9 := by
      have hfloor : (L : ℝ) / 20 - 1 ≤ ((L / 10 : ℕ) : ℝ) / 2 := by
        have hnat : L ≤ 10 * (L / 10) + 9 := by omega
        have hR : (L : ℝ) ≤ 10 * ((L / 10 : ℕ) : ℝ) + 9 := by exact_mod_cast hnat
        linarith
      have h1 : (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) ≤ (2 / 3 : ℝ) ^ ((L : ℝ) / 20 - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfloor
      have h2 : (2 / 3 : ℝ) ^ ((L : ℝ) / 20 - 1) = (3 / 2 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 20 : ℝ)) ^ L := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_eq_mul_inv, inv_div, mul_comm,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        congr 2; ring
      have h3 := hdec_b L (by omega)
      have h4 : C_b / (L : ℝ) ^ 10 ≤ C_b / (L : ℝ) ^ 9 :=
        div_le_div_of_nonneg_left hCb.le (by positivity) (pow_le_pow_right₀ hL_ge1 (by decide))
      calc (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ)
          ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) ^ (1 / 20 : ℝ)) ^ L := h2 ▸ h1
        _ ≤ (3 / 2 : ℝ) * (C_b / (L : ℝ) ^ 9) := mul_le_mul_of_nonneg_left (h3.trans h4) (by norm_num)
        _ = ((3 / 2 : ℝ) * C_b) / (L : ℝ) ^ 9 := by ring
    have hsq8 : Real.sqrt (8 * (L : ℝ) ^ 13) ≤ 3 * (L : ℝ) ^ (13 / 2 : ℝ) := by
      have h13 : Real.sqrt ((L : ℝ) ^ 13) = (L : ℝ) ^ (13 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L : ℝ) 13, ← Real.rpow_mul hL_pos.le]
        congr 1; norm_num
      rw [Real.sqrt_mul (by norm_num), h13]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hLneg9 : (L : ℝ) ^ (-(9 : ℝ)) = 1 / (L : ℝ) ^ 9 := by
      rw [Real.rpow_neg hL_pos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have htot : 2 * (L : ℝ) * (Real.sqrt (8 * (L : ℝ) ^ 13) *
        (Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)))) ≤
        K_f / Real.sqrt (L : ℝ) := by
      have hsum3 : Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)) ≤
          (C_a + (3 / 2 : ℝ) * C_b + 1) / (L : ℝ) ^ 9 := by
        rw [hLneg9]; linarith [add_div (C_a + (3 / 2 : ℝ) * C_b) 1 ((L : ℝ) ^ 9), add_div C_a ((3 / 2 : ℝ) * C_b) ((L : ℝ) ^ 9)]
      have hpow_comb : (L : ℝ) * ((L : ℝ) ^ (13 / 2 : ℝ) / (L : ℝ) ^ 9) ≤ 1 / Real.sqrt (L : ℝ) := by
        have hLHS : (L : ℝ) * ((L : ℝ) ^ (13 / 2 : ℝ) / (L : ℝ) ^ 9) = (L : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [mul_div_assoc', ← Real.rpow_natCast (L : ℝ) 9]
          nth_rw 1 [← Real.rpow_one (L : ℝ)]
          rw [← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]
          congr 1; norm_num
        have hRHS : 1 / Real.sqrt (L : ℝ) = (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL_pos.le]
        rw [hLHS, hRHS]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      calc 2 * (L : ℝ) * (Real.sqrt (8 * (L : ℝ) ^ 13) * _)
          ≤ 2 * (L : ℝ) * ((3 * (L : ℝ) ^ (13 / 2 : ℝ)) * ((C_a + (3 / 2 : ℝ) * C_b + 1) / (L : ℝ) ^ 9)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq8 hsum3 (by positivity) (by positivity)) (by positivity)
        _ = K_f * ((L : ℝ) * ((L : ℝ) ^ (13 / 2 : ℝ) / (L : ℝ) ^ 9)) := by dsimp only [K_f]; ring
        _ ≤ K_f * (1 / Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hpow_comb (by dsimp only [K_f]; positivity)
        _ = K_f / Real.sqrt (L : ℝ) := by ring
    have hKf_lt : K_f / Real.sqrt (L : ℝ) < δ / 2 := by
      have hL_gt : (2 * K_f / δ) ^ 2 < (L : ℝ) := by
        have h1 : (Nat.ceil ((2 * K_f / δ) ^ 2) + 1 : ℕ) ≤ L := le_trans (le_max_right _ _) hL
        have h2 : ((2 * K_f / δ) ^ 2) ≤ (Nat.ceil ((2 * K_f / δ) ^ 2) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil ((2 * K_f / δ) ^ 2) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
        linarith
      have hsq_gt : 2 * K_f / δ < Real.sqrt (L : ℝ) := by
        have := Real.sqrt_lt_sqrt (by positivity) hL_gt
        rwa [Real.sqrt_sq (by dsimp only [K_f]; positivity)] at this
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hL_pos)]
      have := (div_lt_iff₀ hδ).mp hsq_gt
      linarith
    exact lt_of_le_of_lt htot hKf_lt
  rcases hnear_lim with ⟨L₁, hL₁⟩
  rcases hfar_lim with ⟨L₂, hL₂⟩
  -- Require also `L ≥ 600` (so `54 * log L + 1 ≤ L / 10`? Wait: `54 * log L` grows slower than `L/10`, we don't even need `d_* ≤ L/10` because `d₀ = min d (L/10)` works for ALL `d`!)
  refine ⟨max (max L₁ L₂) 600, fun L hL W hW a => ?_⟩
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL600 : 600 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL16 : 16 ≤ L := by omega
  set Mstar : ℝ := (2 : ℝ) ^ L / ((L : ℝ) ^ 10)
  have hM_pos : 0 < Mstar := by dsimp only [Mstar]; positivity
  set ε : ℝ := C₁ * Real.exp (-c₀ * Real.sqrt (Real.log (L : ℝ)))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Show `Mstar / (L + 1)^3 ≥ 2^L / L^14 = 2^L * exp(-(14 * log L))` (since `L + 1 ≤ 2 L` and `8 ≤ L` ⇒ `(L+1)^3 ≤ 8 L^3 ≤ L^4`)!
  have hτ'_ge : (2 : ℝ) ^ L * Real.exp (-(14 * Real.log (L : ℝ))) ≤ Mstar / ((L : ℝ) + 1) ^ 3 := by
    have h1 : ((L : ℝ) + 1) ^ 3 ≤ (L : ℝ) ^ 4 := by
      have hL8 : (8 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 8 ≤ L by omega)
      have h2 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
      calc ((L : ℝ) + 1) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
        _ = 8 * (L : ℝ) ^ 3 := by ring
        _ ≤ (L : ℝ) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hL8 (by positivity)
        _ = (L : ℝ) ^ 4 := by ring
    have hexp : Real.exp (-(14 * Real.log (L : ℝ))) = ((L : ℝ) ^ 14)⁻¹ := by
      rw [Real.exp_neg, mul_comm 14, Real.exp_mul, Real.exp_log hL_pos, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hexp]; dsimp only [Mstar]; rw [div_div]
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (L : ℝ) ^ 10 * ((L : ℝ) + 1) ^ 3 ≤ (L : ℝ) ^ 10 * (L : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (L : ℝ) ^ 10 * (L : ℝ) ^ 4 = (L : ℝ) ^ 14 by ring]
  have hspine_ε : ∀ ψ₀ : ℝ, spineProb L ψ₀ (fun φ => Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L φ) ≤ ε := by
    intro ψ₀
    refine (le_trans ?_ (hT5 L hL16 ψ₀))
    unfold spineProb; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
    by_cases h1 : Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L ((ψ₀ + (r : ℝ)) / (2 ^ L : ℝ))
    · rw [ite_eq_left h1, ite_eq_left (lt_of_le_of_lt hτ'_ge h1)]
    · rw [ite_eq_right h1]; split_ifs <;> [exact fSpine_nonneg _ _; exact le_rfl]
  -- Integral of diagonal excess `∫_0^1 (solOutExcess L W Mstar φ b b).re ≤ 3 * ε` for ALL `b : Fin W`!
  have hdiag_int : ∀ b : Fin W, ∫ φ in (0 : ℝ)..1, (solOutExcess L W Mstar φ b b).re ≤ 3 * ε := by
    intro b
    have hper_ex : ∀ x : ℝ, (solOutExcess L W Mstar (x + 1) b b).re = (solOutExcess L W Mstar x b b).re := by
      intro x
      have hvec : ∀ s : ℕ, ∀ c : Fin W, solVec L W s (x + 1) c = solVec L W s x c := fun s c => by
        unfold solVec; split_ifs
        · have hrew : (3 : ℝ) ^ c.val * (x + 1) = (3 : ℝ) ^ c.val * x + (((3 ^ c.val : ℕ) : ℤ) : ℝ) := by push_cast; ring
          rw [hrew, solPoly_add_int]
        · rfl
      have hq : ∀ s : ℕ, solOutQ L W Mstar s (x + 1) = solOutQ L W Mstar s x := fun s => by
        unfold solOutQ; simp_rw [hvec s]
      unfold solOutExcess solGram solOutClip; simp_rw [hvec, hq]
    have hcont_ex : Continuous (fun φ : ℝ => (solOutExcess L W Mstar φ b b).re) :=
      Complex.continuous_re.comp (solOutExcess_continuous L W hM_pos b b)
    -- Write `∫_0^1 g(φ) = ∫_0^1 (2^(-L) ∑_{r < 2^L} g((θ₀ + r) / 2^L)) dθ₀` using `periodic_integral_mul_nat` & `periodic_integral_shift`!
    have havg_eq :
        ∫ φ in (0 : ℝ)..1, (solOutExcess L W Mstar φ b b).re =
        ∫ θ₀ in (0 : ℝ)..1, (solDeltaOut L W Mstar θ₀ b b).re := by
      have hre_d : ∀ θ₀ : ℝ, (solDeltaOut L W Mstar θ₀ b b).re =
          (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
            (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re := fun θ₀ => by
        unfold solDeltaOut; rw [Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [hre_d]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_w280 (Finset.range (2 ^ L))
          (fun r θ₀ => (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re) (fun r _ =>
          (hcont_ex.comp ((continuous_id.add continuous_const).div_const _)).intervalIntegrable 0 1)]
      -- Substitute `u = (θ₀ + r) / 2^L` on each interval `[r/2^L, (r+1)/2^L]`!
      have hpiece : ∀ r : ℕ,
          ∫ θ₀ in (0 : ℝ)..1, (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re =
          (2 : ℝ) ^ L * ∫ u in ((r : ℝ) / (2 : ℝ) ^ L)..(((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L),
            (solOutExcess L W Mstar u b b).re := by
        intro r
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
        have hrew : (fun θ₀ : ℝ => (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re) =
            fun θ₀ => (solOutExcess L W Mstar (((2 : ℝ) ^ L)⁻¹ * θ₀ + (r : ℝ) / (2 : ℝ) ^ L) b b).re := by
          funext θ₀; congr 2; field_simp [h2pos.ne']
        rw [hrew, intervalIntegral.integral_comp_mul_add (fun u => (solOutExcess L W Mstar u b b).re)
          (inv_ne_zero h2pos.ne') ((r : ℝ) / (2 : ℝ) ^ L)]
        rw [inv_inv, smul_eq_mul, mul_zero, zero_add, mul_one]
        congr 2; push_cast; field_simp [h2pos.ne']; ring
      simp_rw [hpiece, ← Finset.mul_sum]
      have htele : ∀ n : ℕ, ∑ r ∈ Finset.range n,
          ∫ u in ((r : ℝ) / (2 : ℝ) ^ L)..(((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L), (solOutExcess L W Mstar u b b).re =
          ∫ u in (0 : ℝ)..((n : ℝ) / (2 : ℝ) ^ L), (solOutExcess L W Mstar u b b).re := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
            (hcont_ex.intervalIntegrable _ _) (hcont_ex.intervalIntegrable _ _)]
      rw [htele (2 ^ L)]
      have h1 : (((2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L) = 1 := by push_cast; exact div_self (by positivity)
      rw [h1, ← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
    rw [havg_eq]
    have hcont_d : Continuous (fun θ₀ : ℝ => (solDeltaOut L W Mstar θ₀ b b).re) := by
      have hrew : (fun θ₀ : ℝ => (solDeltaOut L W Mstar θ₀ b b).re) =
          fun θ₀ => (2 : ℝ) ^ (-(L : ℤ)) * ∑ r ∈ Finset.range (2 ^ L),
            (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re := by
        funext θ₀; unfold solDeltaOut; rw [Complex.re_ofReal_mul, Complex.re_sum]
      rw [hrew]
      exact continuous_const.mul (continuous_finset_sum_w280 (Finset.range (2 ^ L))
        (fun r θ₀ => (solOutExcess L W Mstar ((θ₀ + (r : ℝ)) / (2 ^ L : ℝ)) b b).re) fun r _ =>
        hcont_ex.comp ((continuous_id.add continuous_const).div_const _))
    calc ∫ θ₀ in (0 : ℝ)..1, (solDeltaOut L W Mstar θ₀ b b).re
        ≤ ∫ _θ₀ in (0 : ℝ)..1, (3 * ε) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont_d.intervalIntegrable 0 1) intervalIntegrable_const
            (fun θ₀ _ => solDeltaOut_diag_le L W Mstar hM_pos ε hspine_ε θ₀ b)
      _ = 3 * ε := by simp
  -- Pointwise Cauchy–Schwarz on `E_out`: `‖E_out(φ) a b‖ ≤ √((E_out a a).re * (E_out b b).re)`!
  have hex_cs : ∀ (φ : ℝ) (b : Fin W),
      ‖solOutExcess L W Mstar φ a b‖ ≤
        Real.sqrt ((solOutExcess L W Mstar φ a a).re * (solOutExcess L W Mstar φ b b).re) := by
    intro φ b
    have hE_form : ∀ x y : Fin W, solOutExcess L W Mstar φ x y =
        ∑ s ∈ Finset.range (W + L), (((1 - solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ x * star (solVec L W s φ y)) := fun x y => by
      unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    have hdiag_form : ∀ x : Fin W, (solOutExcess L W Mstar φ x x).re =
        ∑ s ∈ Finset.range (W + L), (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ x‖ ^ 2 := fun x => by
      rw [hE_form x x, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hnsq : solVec L W s φ x * star (solVec L W s φ x) = ((‖solVec L W s φ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
      rw [mul_assoc, hnsq, ← Complex.ofReal_mul, Complex.ofReal_re]
    have htri : ‖solOutExcess L W Mstar φ a b‖ ≤
        ∑ s ∈ Finset.range (W + L),
          (Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖) *
          (Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ b‖) := by
      rw [hE_form a b]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      have h1mq : 0 ≤ 1 - solOutQ L W Mstar s φ := sub_nonneg.mpr (solOutQ_bounds L W hM_pos s φ).2.1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mq, norm_star]
      have hsq := Real.mul_self_sqrt h1mq
      calc (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖ * ‖solVec L W s φ b‖
          = (Real.sqrt (1 - solOutQ L W Mstar s φ) * Real.sqrt (1 - solOutQ L W Mstar s φ)) *
              ‖solVec L W s φ a‖ * ‖solVec L W s φ b‖ := by rw [hsq]
        _ = (Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖) *
              (Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ b‖) := by ring
        _ ≤ _ := le_rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (W + L))
      (fun s => Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖)
      (fun s => Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ b‖)
    have hsq_x : ∀ x : Fin W, ∑ s ∈ Finset.range (W + L), (Real.sqrt (1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ x‖) ^ 2 =
        (solOutExcess L W Mstar φ x x).re := fun x => by
      rw [hdiag_form x]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (solOutQ_bounds L W hM_pos s φ).2.1)]
    rw [hsq_x a, hsq_x b] at hcs
    have hsq_le := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    exact (Real.le_sqrt_of_sq_le hsq_le)
  -- Integral Cauchy–Schwarz helper for continuous nonnegative functions:
  have hint_cs : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ Real.sqrt ((∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x)) := by
    intro f g hf hg hf_nn hg_nn
    set A := ∫ x in (0 : ℝ)..1, f x
    set B := ∫ x in (0 : ℝ)..1, g x
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hf_nn x)
    have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hg_nn x)
    have hI_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => Real.sqrt_nonneg _)
    -- Use AM-GM `2 √(f g) ≤ t f + t⁻¹ g` for all `t > 0`!
    by_cases hA0 : A = 0
    · have h0 : ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ 0 := by
        by_contra hpos; push Not at hpos
        set t := (B + 1) / (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x))
        have ht : 0 < t := by dsimp only [t]; positivity
        have ham : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * Real.sqrt (f x * g x) ≤ t * f x + t⁻¹ * g x := fun x _ => by
          have hsq : 0 ≤ (Real.sqrt (t * f x) - Real.sqrt (t⁻¹ * g x)) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt (t * f x) * Real.sqrt (t⁻¹ * g x) = Real.sqrt (f x * g x) := by
            rw [← Real.sqrt_mul (mul_nonneg ht.le (hf_nn x))]; congr 1; field_simp [ht.ne']
          nlinarith [Real.sq_sqrt (mul_nonneg ht.le (hf_nn x)), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) (hg_nn x))]
        have hint_f : IntervalIntegrable (fun x => t * f x) MeasureTheory.volume 0 1 :=
          (continuous_const.mul hf).intervalIntegrable 0 1
        have hint_g : IntervalIntegrable (fun x => t⁻¹ * g x) MeasureTheory.volume 0 1 :=
          (continuous_const.mul hg).intervalIntegrable 0 1
        have hint_m : ∫ x in (0 : ℝ)..1, 2 * Real.sqrt (f x * g x) ≤ ∫ x in (0 : ℝ)..1, (t * f x + t⁻¹ * g x) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_const.mul ((hf.mul hg).sqrt)).intervalIntegrable 0 1)
            (hint_f.add hint_g) ham
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_f hint_g,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_m
        change 2 * ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ t * A + t⁻¹ * B at hint_m
        rw [hA0, mul_zero, zero_add] at hint_m
        dsimp only [t] at hint_m
        rw [inv_div] at hint_m
        have hmul := mul_le_mul_of_nonneg_right hint_m (show 0 ≤ B + 1 by linarith)
        have hcancel : (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x)) / (B + 1) * B * (B + 1) =
            (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x)) * B := by field_simp [(by linarith : B + 1 ≠ 0)]
        rw [hcancel] at hmul; nlinarith
      have hI0 : ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) = 0 := le_antisymm h0 hI_nn
      rw [hI0]; exact Real.sqrt_nonneg _
    · by_cases hB0 : B = 0
      · have h0 : ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ 0 := by
          by_contra hpos; push Not at hpos
          set t := (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x)) / (A + 1)
          have ht : 0 < t := by dsimp only [t]; positivity
          have ham : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * Real.sqrt (f x * g x) ≤ t * f x + t⁻¹ * g x := fun x _ => by
            have hsq : 0 ≤ (Real.sqrt (t * f x) - Real.sqrt (t⁻¹ * g x)) ^ 2 := sq_nonneg _
            have h1 : Real.sqrt (t * f x) * Real.sqrt (t⁻¹ * g x) = Real.sqrt (f x * g x) := by
              rw [← Real.sqrt_mul (mul_nonneg ht.le (hf_nn x))]; congr 1; field_simp [ht.ne']
            nlinarith [Real.sq_sqrt (mul_nonneg ht.le (hf_nn x)), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) (hg_nn x))]
          have hint_f : IntervalIntegrable (fun x => t * f x) MeasureTheory.volume 0 1 :=
            (continuous_const.mul hf).intervalIntegrable 0 1
          have hint_g : IntervalIntegrable (fun x => t⁻¹ * g x) MeasureTheory.volume 0 1 :=
            (continuous_const.mul hg).intervalIntegrable 0 1
          have hint_m : ∫ x in (0 : ℝ)..1, 2 * Real.sqrt (f x * g x) ≤ ∫ x in (0 : ℝ)..1, (t * f x + t⁻¹ * g x) :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((continuous_const.mul ((hf.mul hg).sqrt)).intervalIntegrable 0 1)
              (hint_f.add hint_g) ham
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_f hint_g,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_m
          change 2 * ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ t * A + t⁻¹ * B at hint_m
          rw [hB0, mul_zero, add_zero] at hint_m
          dsimp only [t] at hint_m
          have hmul := mul_le_mul_of_nonneg_right hint_m (show 0 ≤ A + 1 by linarith)
          have hcancel : (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x)) / (A + 1) * A * (A + 1) =
              (∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x)) * A := by field_simp [(by linarith : A + 1 ≠ 0)]
          rw [hcancel] at hmul; nlinarith
        have hI0 : ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) = 0 := le_antisymm h0 hI_nn
        rw [hI0]; exact Real.sqrt_nonneg _
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        set t := Real.sqrt (B / A)
        have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
        have ham : ∀ x ∈ Set.Icc (0 : ℝ) 1, 2 * Real.sqrt (f x * g x) ≤ t * f x + t⁻¹ * g x := fun x _ => by
          have hsq : 0 ≤ (Real.sqrt (t * f x) - Real.sqrt (t⁻¹ * g x)) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt (t * f x) * Real.sqrt (t⁻¹ * g x) = Real.sqrt (f x * g x) := by
            rw [← Real.sqrt_mul (mul_nonneg ht.le (hf_nn x))]; congr 1; field_simp [ht.ne']
          nlinarith [Real.sq_sqrt (mul_nonneg ht.le (hf_nn x)), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr ht.le) (hg_nn x))]
        have hint_f : IntervalIntegrable (fun x => t * f x) MeasureTheory.volume 0 1 :=
          (continuous_const.mul hf).intervalIntegrable 0 1
        have hint_g : IntervalIntegrable (fun x => t⁻¹ * g x) MeasureTheory.volume 0 1 :=
          (continuous_const.mul hg).intervalIntegrable 0 1
        have hint_m : ∫ x in (0 : ℝ)..1, 2 * Real.sqrt (f x * g x) ≤ ∫ x in (0 : ℝ)..1, (t * f x + t⁻¹ * g x) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_const.mul ((hf.mul hg).sqrt)).intervalIntegrable 0 1)
            (hint_f.add hint_g) ham
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_f hint_g,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_m
        change 2 * ∫ x in (0 : ℝ)..1, Real.sqrt (f x * g x) ≤ t * A + t⁻¹ * B at hint_m
        have htA : t * A = Real.sqrt (A * B) := by
          dsimp only [t]; rw [Real.sqrt_div hB_pos.le, div_mul_eq_mul_div,
            show Real.sqrt B * A = Real.sqrt B * (Real.sqrt A * Real.sqrt A) by rw [Real.mul_self_sqrt hA_pos.le],
            mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hA_pos).ne', ← Real.sqrt_mul hB_pos.le, mul_comm]
        have htB : t⁻¹ * B = Real.sqrt (A * B) := by
          dsimp only [t]; rw [Real.sqrt_div hB_pos.le, inv_div, div_mul_eq_mul_div,
            show Real.sqrt A * B = Real.sqrt A * (Real.sqrt B * Real.sqrt B) by rw [Real.mul_self_sqrt hB_pos.le],
            mul_div_assoc, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hB_pos).ne', ← Real.sqrt_mul hA_pos.le]
        linarith
  -- Entry bound 1 (near diagonal): `‖solDeltaBarOut L W Mstar a b‖ ≤ 3 * ε` for ALL `b : Fin W`!
  have hnear_entry : ∀ b : Fin W, ‖solDeltaBarOut L W Mstar a b‖ ≤ 3 * ε := by
    intro b
    have hdiag_nn : ∀ (x : Fin W) (φ : ℝ), 0 ≤ (solOutExcess L W Mstar φ x x).re := fun x φ => by
      have h1 : solOutExcess L W Mstar φ x x =
          ∑ s ∈ Finset.range (W + L), (((1 - solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ x * star (solVec L W s φ x)) := by
        unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by push_cast; ring
      rw [h1, Complex.re_sum]
      refine Finset.sum_nonneg fun s _ => ?_
      have hnsq : solVec L W s φ x * star (solVec L W s φ x) = ((‖solVec L W s φ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
      rw [mul_assoc, hnsq, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (sub_nonneg.mpr (solOutQ_bounds L W hM_pos s φ).2.1) (sq_nonneg _)
    calc ‖solDeltaBarOut L W Mstar a b‖
        ≤ ∫ φ in (0 : ℝ)..1, ‖solOutExcess L W Mstar φ a b‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ φ in (0 : ℝ)..1, Real.sqrt ((solOutExcess L W Mstar φ a a).re * (solOutExcess L W Mstar φ b b).re) :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((solOutExcess_continuous L W hM_pos a b).norm.intervalIntegrable 0 1)
            ((((Complex.continuous_re.comp (solOutExcess_continuous L W hM_pos a a)).mul
              (Complex.continuous_re.comp (solOutExcess_continuous L W hM_pos b b))).sqrt).intervalIntegrable 0 1)
            (fun φ _ => hex_cs φ b)
      _ ≤ Real.sqrt ((∫ φ in (0 : ℝ)..1, (solOutExcess L W Mstar φ a a).re) *
            (∫ φ in (0 : ℝ)..1, (solOutExcess L W Mstar φ b b).re)) :=
          hint_cs _ _ (Complex.continuous_re.comp (solOutExcess_continuous L W hM_pos a a))
            (Complex.continuous_re.comp (solOutExcess_continuous L W hM_pos b b)) (hdiag_nn a) (hdiag_nn b)
      _ ≤ Real.sqrt ((3 * ε) * (3 * ε)) :=
          Real.sqrt_le_sqrt (mul_le_mul (hdiag_int a) (hdiag_int b)
            (intervalIntegral.integral_nonneg (by norm_num) (fun φ _ => hdiag_nn b φ)) (by positivity))
      _ = 3 * ε := Real.sqrt_mul_self (by positivity)
  -- Entry bound 2 (far band): for `b : Fin W` with `d := max a.val b.val - min a.val b.val ≥ d_* := ⌈54 log L⌉`:
  -- if `d > L` then `solDeltaBarOut = 0`; if `d_* ≤ d ≤ L` then `‖solDeltaBarOut‖ ≤ √(8 L^13) * (√((99/100)^L) + (2/3)^((L/10)/2) + L^(-9))`!
  set dstar : ℕ := Nat.ceil (54 * Real.log (L : ℝ))
  have hfar_entry : ∀ b : Fin W, dstar ≤ max a.val b.val - min a.val b.val →
      ‖solDeltaBarOut L W Mstar a b‖ ≤
        if max a.val b.val - min a.val b.val ≤ L then
          Real.sqrt (8 * (L : ℝ) ^ 13) *
            (Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)))
        else 0 := by
    intro b hdb
    set d := max a.val b.val - min a.val b.val
    by_cases hdL : d ≤ L
    · rw [ite_eq_left hdL]
      -- Use continuous indicator `h_ab(φ) = min 1 (∑_{s ∈ [max a b, min a b + L]} ‖v_s(φ)‖^2 / M')`!
      set M' : ℝ := Mstar / ((L : ℝ) + 1)
      have hM'_pos : 0 < M' := by dsimp only [M']; positivity
      set S_ab : Finset ℕ := (Finset.range (W + L)).filter (fun s => a.val ≤ s ∧ s ≤ a.val + L ∧ b.val ≤ s ∧ s ≤ b.val + L)
      let h_ab : ℝ → ℝ := fun φ => min 1 (∑ s ∈ S_ab, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M')
      have hsum_cont : Continuous (fun φ : ℝ => ∑ s ∈ S_ab, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M') :=
        continuous_finset_sum_w280 S_ab (fun s φ => (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M') fun s _ =>
          (continuous_finset_sum_w280 (Finset.univ : Finset (Fin W)) (fun c φ => ‖solVec L W s φ c‖ ^ 2)
            fun c _ => (solVec_continuous L W s c).norm.pow 2).div_const M'
      have hh_cont : Continuous h_ab := continuous_const.min hsum_cont
      have hh_nn : ∀ φ : ℝ, 0 ≤ h_ab φ := fun φ =>
        le_min zero_le_one (Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM'_pos.le)
      have hpt_far : ∀ φ : ℝ,
          ‖solOutExcess L W Mstar φ a b‖ ≤ Real.sqrt (h_ab φ * (fSpine L ((3 : ℝ) ^ a.val * φ) * fSpine L ((3 : ℝ) ^ b.val * φ))) := by
        intro φ
        -- First bound `‖solOutExcess a b‖ ≤ √(f_L(3^a φ) * f_L(3^b φ))` (since `E_out x x ≤ A x x = f_L(3^x φ)`!).
        have hE_le_f : ∀ x : Fin W, (solOutExcess L W Mstar φ x x).re ≤ fSpine L ((3 : ℝ) ^ x.val * φ) := fun x => by
          have h1 : (solOutExcess L W Mstar φ x x).re =
              ∑ m ∈ Finset.range (L + 1), (1 - solOutQ L W Mstar (x.val + m) φ) * ‖solPoly L m ((3 : ℝ) ^ x.val * φ)‖ ^ 2 := by
            unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib, Complex.re_sum]
            have ht : ∀ s ∈ Finset.range (W + L),
                (solVec L W s φ x * star (solVec L W s φ x) -
                  ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ x * star (solVec L W s φ x)).re =
                if x.val ≤ s ∧ s ≤ x.val + L then
                  (1 - solOutQ L W Mstar s φ) * ‖solPoly L (s - x.val) ((3 : ℝ) ^ x.val * φ)‖ ^ 2 else 0 := fun s _ => by
              have hnsq : solVec L W s φ x * star (solVec L W s φ x) = ((‖solVec L W s φ x‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
              have hrew : solVec L W s φ x * star (solVec L W s φ x) -
                  ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ x * star (solVec L W s φ x) =
                  (((1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ x‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← hnsq]; ring
              rw [hrew, Complex.ofReal_re]; unfold solVec; split_ifs
              · rw [norm_star]
              · simp
            rw [Finset.sum_congr rfl ht, ← Finset.sum_filter]; symm
            refine Finset.sum_bij (fun m _ => x.val + m) ?_ ?_ ?_ ?_
            · intro m hm; have := Finset.mem_range.mp hm; have := x.isLt; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
            · intro m₁ _ m₂ _ h; omega
            · intro s hs; rcases Finset.mem_filter.mp hs with ⟨_, h1, h2⟩; exact ⟨s - x.val, Finset.mem_range.mpr (by omega), by omega⟩
            · intro m _; rw [Nat.add_sub_cancel_left]
          rw [h1]; unfold fSpine; refine Finset.sum_le_sum fun m _ => ?_
          have hq := (solOutQ_bounds L W hM_pos (x.val + m) φ).1
          nlinarith [sq_nonneg ‖solPoly L m ((3 : ℝ) ^ x.val * φ)‖]
        by_cases hsum_ge1 : 1 ≤ ∑ s ∈ S_ab, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M'
        · have hh1 : h_ab φ = 1 := min_eq_left hsum_ge1
          rw [hh1, one_mul]
          refine (hex_cs φ b).trans (Real.sqrt_le_sqrt ?_)
          have ha_nn : 0 ≤ (solOutExcess L W Mstar φ a a).re := by
            have := hE_le_f a; unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib, Complex.re_sum]
            refine Finset.sum_nonneg fun s _ => ?_
            have hnsq : solVec L W s φ a * star (solVec L W s φ a) = ((‖solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
            have hrew : solVec L W s φ a * star (solVec L W s φ a) -
                ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ a * star (solVec L W s φ a) =
                (((1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← hnsq]; ring
            rw [hrew, Complex.ofReal_re]
            exact mul_nonneg (sub_nonneg.mpr (solOutQ_bounds L W hM_pos s φ).2.1) (sq_nonneg _)
          have hb_nn : 0 ≤ (solOutExcess L W Mstar φ b b).re := by
            unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib, Complex.re_sum]
            refine Finset.sum_nonneg fun s _ => ?_
            have hnsq : solVec L W s φ b * star (solVec L W s φ b) = ((‖solVec L W s φ b‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow, mul_comm, RCLike.star_def, Complex.conj_mul']
            have hrew : solVec L W s φ b * star (solVec L W s φ b) -
                ((solOutQ L W Mstar s φ : ℝ) : ℂ) * solVec L W s φ b * star (solVec L W s φ b) =
                (((1 - solOutQ L W Mstar s φ) * ‖solVec L W s φ b‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← hnsq]; ring
            rw [hrew, Complex.ofReal_re]
            exact mul_nonneg (sub_nonneg.mpr (solOutQ_bounds L W hM_pos s φ).2.1) (sq_nonneg _)
          exact mul_le_mul (hE_le_f a) (hE_le_f b) hb_nn (fSpine_nonneg _ _)
        · push Not at hsum_ge1
          -- Every `s ∈ S_ab` has `‖v_s(φ)‖^2 < M'`, so `q_s = 1`, hence `solOutExcess a b = 0`!
          have hE0 : solOutExcess L W Mstar φ a b = 0 := by
            unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun s hs => ?_
            by_cases hcond : a.val ≤ s ∧ s ≤ a.val + L ∧ b.val ≤ s ∧ s ≤ b.val + L
            · have hsS : s ∈ S_ab := Finset.mem_filter.mpr ⟨hs, hcond⟩
              have hlt : (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M' < 1 :=
                lt_of_le_of_lt (Finset.single_le_sum (f := fun t => (∑ c : Fin W, ‖solVec L W t φ c‖ ^ 2) / M')
                  (fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM'_pos.le) hsS) hsum_ge1
              have hle : ∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2 ≤ M' := ((div_lt_one hM'_pos).mp hlt).le
              have hq1 : solOutQ L W Mstar s φ = 1 := by
                unfold solOutQ; by_cases hS0 : ∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2 = 0
                · exact ite_eq_left hS0
                · have hS_pos : 0 < ∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2 :=
                    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hS0)
                  rw [ite_eq_right hS0, min_eq_left ((one_le_div hS_pos).mpr hle)]
              rw [hq1]; simp
            · by_cases ha : a.val ≤ s ∧ s ≤ a.val + L
              · have hb : ¬ (b.val ≤ s ∧ s ≤ b.val + L) := fun h => hcond ⟨ha.1, ha.2, h.1, h.2⟩
                have hv0 : solVec L W s φ b = 0 := by unfold solVec; exact ite_eq_right hb
                rw [hv0]; simp
              · have hv0 : solVec L W s φ a = 0 := by unfold solVec; exact ite_eq_right ha
                rw [hv0]; simp
          rw [hE0, norm_zero]; exact Real.sqrt_nonneg _
      -- Bound `∫_0^1 h_ab(φ) ≤ 8 * L^13 * 2^(-L)`!
      have hh_int : ∫ φ in (0 : ℝ)..1, h_ab φ ≤ 8 * (L : ℝ) ^ 13 * (2 : ℝ) ^ (-(L : ℤ)) := by
        have hle_sum : ∀ φ ∈ Set.Icc (0 : ℝ) 1, h_ab φ ≤ ∑ s ∈ S_ab, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M' :=
          fun φ _ => min_le_right _ _
        have hint_each : ∀ s ∈ S_ab, ∫ φ in (0 : ℝ)..1, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M' ≤ ((L : ℝ) + 1) / M' := by
          intro s _
          rw [intervalIntegral.integral_div, intervalIntegral_finset_sum_w280 (Finset.univ : Finset (Fin W))
            (fun c φ => ‖solVec L W s φ c‖ ^ 2)
            (fun c _ => ((solVec_continuous L W s c).norm.pow 2).intervalIntegrable 0 1)]
          refine div_le_div_of_nonneg_right ?_ hM'_pos.le
          have hc_int : ∀ c : Fin W, ∫ φ in (0 : ℝ)..1, ‖solVec L W s φ c‖ ^ 2 ≤ if c.val ≤ s ∧ s ≤ c.val + L then 1 else 0 := by
            intro c
            by_cases hcond : c.val ≤ s ∧ s ≤ c.val + L
            · rw [ite_eq_left hcond]
              have hpt : ∀ φ : ℝ, ‖solVec L W s φ c‖ ^ 2 ≤ fSpine L ((3 : ℝ) ^ c.val * φ) := fun φ => by
                unfold solVec; rw [ite_eq_left hcond, norm_star]
                exact Finset.single_le_sum (f := fun k => ‖solPoly L k ((3 : ℝ) ^ c.val * φ)‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
              calc ∫ φ in (0 : ℝ)..1, ‖solVec L W s φ c‖ ^ 2
                  ≤ ∫ φ in (0 : ℝ)..1, fSpine L (((3 ^ c.val : ℕ) : ℝ) * φ) := by
                    refine intervalIntegral.integral_mono_on (by norm_num)
                      (((solVec_continuous L W s c).norm.pow 2).intervalIntegrable 0 1)
                      (((fSpine_continuous L).comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
                      (fun φ _ => by push_cast; exact hpt φ)
                _ = 1 := by
                    rw [periodic_integral_mul_nat (fSpine_continuous L) (fun x => by simpa using fSpine_add_int L x 1)
                      (Nat.one_le_pow c.val 3 (by decide)), integral_fSpine_eq_one L]
            · rw [ite_eq_right hcond]
              have h0 : ∀ φ : ℝ, ‖solVec L W s φ c‖ ^ 2 = 0 := fun φ => by unfold solVec; rw [ite_eq_right hcond]; simp
              simp [h0]
          have hcard_c : ((Finset.univ : Finset (Fin W)).filter (fun c => c.val ≤ s ∧ s ≤ c.val + L)).card ≤ L + 1 := by
            have hsub : ((Finset.univ : Finset (Fin W)).filter (fun c => c.val ≤ s ∧ s ≤ c.val + L)).image Fin.val ⊆
                Finset.Icc (s - L) s := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
              rcases (Finset.mem_filter.mp hc).2 with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, h1⟩
            calc _ = (((Finset.univ : Finset (Fin W)).filter (fun c => c.val ≤ s ∧ s ≤ c.val + L)).image Fin.val).card :=
                  (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm
              _ ≤ (Finset.Icc (s - L) s).card := Finset.card_le_card hsub
              _ ≤ L + 1 := by rw [Nat.card_Icc]; omega
          calc ∑ c : Fin W, ∫ φ in (0 : ℝ)..1, ‖solVec L W s φ c‖ ^ 2
              ≤ ∑ c : Fin W, if c.val ≤ s ∧ s ≤ c.val + L then (1 : ℝ) else 0 := Finset.sum_le_sum fun c _ => hc_int c
            _ = (((Finset.univ : Finset (Fin W)).filter (fun c => c.val ≤ s ∧ s ≤ c.val + L)).card : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (L : ℝ) + 1 := by exact_mod_cast hcard_c
        have hSab_card : (S_ab.card : ℝ) ≤ (L : ℝ) + 1 := by
          have hsub : S_ab ⊆ Finset.Icc a.val (a.val + L) := fun s hs => by
            rcases (Finset.mem_filter.mp hs).2 with ⟨h1, h2, _, _⟩; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          have hle : S_ab.card ≤ L + 1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
          exact_mod_cast hle
        calc ∫ φ in (0 : ℝ)..1, h_ab φ
            ≤ ∫ φ in (0 : ℝ)..1, ∑ s ∈ S_ab, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M' :=
              intervalIntegral.integral_mono_on (by norm_num) (hh_cont.intervalIntegrable 0 1)
                (hsum_cont.intervalIntegrable 0 1) hle_sum
          _ = ∑ s ∈ S_ab, ∫ φ in (0 : ℝ)..1, (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M' :=
              intervalIntegral_finset_sum_w280 S_ab (fun s φ => (∑ c : Fin W, ‖solVec L W s φ c‖ ^ 2) / M') fun s _ =>
                ((continuous_finset_sum_w280 (Finset.univ : Finset (Fin W)) (fun c φ => ‖solVec L W s φ c‖ ^ 2)
                  fun c _ => (solVec_continuous L W s c).norm.pow 2).div_const M').intervalIntegrable 0 1
          _ ≤ ∑ _s ∈ S_ab, ((L : ℝ) + 1) / M' := Finset.sum_le_sum hint_each
          _ = (S_ab.card : ℝ) * (((L : ℝ) + 1) / M') := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((L : ℝ) + 1) * (((L : ℝ) + 1) / M') := mul_le_mul_of_nonneg_right hSab_card (by positivity)
          _ = ((L : ℝ) + 1) ^ 3 * (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(L : ℤ)) := by
              dsimp only [M', Mstar]; rw [zpow_neg, zpow_natCast]; field_simp [(by positivity : (L : ℝ) + 1 ≠ 0), (by positivity : (2 : ℝ) ^ L ≠ 0)]
          _ ≤ 8 * (L : ℝ) ^ 13 * (2 : ℝ) ^ (-(L : ℤ)) := by
              have h2L : ((L : ℝ) + 1) ^ 3 ≤ 8 * (L : ℝ) ^ 3 := by
                have h1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith [show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast (show 1 ≤ L by omega)]
                calc ((L : ℝ) + 1) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
                  _ = 8 * (L : ℝ) ^ 3 := by ring
              have hmul := mul_le_mul_of_nonneg_right h2L (show 0 ≤ (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(L : ℤ)) by positivity)
              linarith [show 8 * (L : ℝ) ^ 3 * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(L : ℤ))) = 8 * (L : ℝ) ^ 13 * (2 : ℝ) ^ (-(L : ℤ)) by ring,
                show ((L : ℝ) + 1) ^ 3 * ((L : ℝ) ^ 10 * (2 : ℝ) ^ (-(L : ℤ))) = ((L : ℝ) + 1) ^ 3 * (L : ℝ) ^ 10 * (2 : ℝ) ^ (-(L : ℤ)) by ring]
      -- Bound `∫_0^1 fSpine L (3^a φ) * fSpine L (3^b φ)` via `fSpine_cov_le` at `d₀ = min d (L / 10)`!
      set d₀ : ℕ := min d (L / 10)
      have hd0_1 : 1 ≤ d₀ := by
        have hd_ge1 : 1 ≤ d := by
          have hlog1 : 1 < Real.log (L : ℝ) := by
            have h1 : Real.exp 1 < (L : ℝ) :=
              lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < (600 : ℝ)) (by exact_mod_cast hL600)
            have h2 := Real.log_lt_log (Real.exp_pos 1) h1
            rwa [Real.log_exp] at h2
          have hce : 1 ≤ dstar := Nat.one_le_iff_ne_zero.mpr (by
            intro h0; have hle : 54 * Real.log (L : ℝ) ≤ (dstar : ℝ) := Nat.le_ceil _
            rw [h0] at hle; simp at hle; linarith)
          omega
        exact le_min hd_ge1 (by omega)
      have hd0_d : d₀ ≤ d := min_le_left _ _
      have hd0_L10 : d₀ ≤ L / 10 := min_le_right _ _
      have hcov : ∫ φ in (0 : ℝ)..1, fSpine L ((3 : ℝ) ^ a.val * φ) * fSpine L ((3 : ℝ) ^ b.val * φ) ≤
          (99 / 100 : ℝ) ^ L + (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d₀ := by
        -- Rewrite `f_L(3^a φ) f_L(3^b φ) = g(3^(min a b) * φ)` where `g(ψ) = f_L(ψ) * f_L(3^d * ψ)`!
        set m_ab := min a.val b.val
        have heq_ab : ∀ φ : ℝ, fSpine L ((3 : ℝ) ^ a.val * φ) * fSpine L ((3 : ℝ) ^ b.val * φ) =
            fSpine L (((3 ^ m_ab : ℕ) : ℝ) * φ) * fSpine L ((3 : ℝ) ^ d * (((3 ^ m_ab : ℕ) : ℝ) * φ)) := by
          intro φ
          rcases le_total a.val b.val with hab | hba
          · have hm : m_ab = a.val := min_eq_left hab
            have hd_eq : d = b.val - a.val := by dsimp only [d]; rw [max_eq_right hab, min_eq_left hab]
            rw [hm, hd_eq]; push_cast; congr 2; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
          · have hm : m_ab = b.val := min_eq_right hba
            have hd_eq : d = a.val - b.val := by dsimp only [d]; rw [max_eq_left hba, min_eq_right hba]
            rw [hm, hd_eq, mul_comm]; push_cast; congr 2; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hba]
        simp_rw [heq_ab]
        have hper_g : ∀ x : ℝ, fSpine L (x + 1) * fSpine L ((3 : ℝ) ^ d * (x + 1)) =
            fSpine L x * fSpine L ((3 : ℝ) ^ d * x) := fun x => by
          have h1 : fSpine L (x + 1) = fSpine L x := by simpa using fSpine_add_int L x 1
          have h2 : (3 : ℝ) ^ d * (x + 1) = (3 : ℝ) ^ d * x + (((3 ^ d : ℕ) : ℤ) : ℝ) := by push_cast; ring
          rw [h1, h2, fSpine_add_int]
        rw [periodic_integral_mul_nat (g := fun ψ => fSpine L ψ * fSpine L ((3 : ℝ) ^ d * ψ))
          ((fSpine_continuous L).mul ((fSpine_continuous L).comp (continuous_const.mul continuous_id)))
          hper_g (Nat.one_le_pow m_ab 3 (by decide))]
        refine (fSpine_cov_le L d d₀ hd0_1 hd0_d (by omega)).trans ?_
        refine add_le_add ?_ le_rfl
        have hsub : Finset.range d₀ ⊆ Finset.range (L / 10) := Finset.range_mono hd0_L10
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) (by positivity)).trans
          (hbinom_tail L)
      -- Bound `(2/3)^(d₀ / 2) ≤ (2/3)^((L/10)/2) + L^(-9)`!
      have h23_d0 : Real.sqrt ((2 / 3 : ℝ) ^ d₀) ≤ (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)) := by
        have hsq : Real.sqrt ((2 / 3 : ℝ) ^ d₀) = (2 / 3 : ℝ) ^ ((d₀ : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        rw [hsq]
        by_cases hmin : d ≤ L / 10
        · have hd0_eq : d₀ = d := min_eq_left hmin
          rw [hd0_eq]
          have h27 : 27 * Real.log (L : ℝ) ≤ (d : ℝ) / 2 := by
            have h1 : 54 * Real.log (L : ℝ) ≤ (dstar : ℝ) := Nat.le_ceil _
            have h2 : (dstar : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdb
            linarith
          have hlog23 : Real.log (2 / 3 : ℝ) ≤ -(1 / 3 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)]
          have hL_pow : (2 / 3 : ℝ) ^ ((d : ℝ) / 2) ≤ (L : ℝ) ^ (-(9 : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3), Real.rpow_def_of_pos hL_pos]
            refine Real.exp_le_exp.mpr ?_
            have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
            nlinarith
          linarith [show 0 ≤ (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) by positivity]
        · have hd0_eq : d₀ = L / 10 := min_eq_right (le_of_not_ge hmin)
          rw [hd0_eq]; linarith [show 0 ≤ (L : ℝ) ^ (-(9 : ℝ)) by positivity]
      -- Combine via `hint_cs` and `√(x + y) ≤ √x + √y`!
      have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := fun x y hx hy => by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
      calc ‖solDeltaBarOut L W Mstar a b‖
          ≤ ∫ φ in (0 : ℝ)..1, ‖solOutExcess L W Mstar φ a b‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ φ in (0 : ℝ)..1, Real.sqrt (h_ab φ * (fSpine L ((3 : ℝ) ^ a.val * φ) * fSpine L ((3 : ℝ) ^ b.val * φ))) :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((solOutExcess_continuous L W hM_pos a b).norm.intervalIntegrable 0 1)
              (((hh_cont.mul (((fSpine_continuous L).comp (continuous_const.mul continuous_id)).mul
                ((fSpine_continuous L).comp (continuous_const.mul continuous_id)))).sqrt).intervalIntegrable 0 1)
              (fun φ _ => hpt_far φ)
        _ ≤ Real.sqrt ((∫ φ in (0 : ℝ)..1, h_ab φ) *
              (∫ φ in (0 : ℝ)..1, fSpine L ((3 : ℝ) ^ a.val * φ) * fSpine L ((3 : ℝ) ^ b.val * φ))) :=
            hint_cs _ _ hh_cont (((fSpine_continuous L).comp (continuous_const.mul continuous_id)).mul
              ((fSpine_continuous L).comp (continuous_const.mul continuous_id))) hh_nn (fun φ => mul_nonneg (fSpine_nonneg _ _) (fSpine_nonneg _ _))
        _ ≤ Real.sqrt ((8 * (L : ℝ) ^ 13 * (2 : ℝ) ^ (-(L : ℤ))) * ((99 / 100 : ℝ) ^ L + (2 : ℝ) ^ L * (2 / 3 : ℝ) ^ d₀)) :=
            Real.sqrt_le_sqrt (mul_le_mul hh_int hcov
              (intervalIntegral.integral_nonneg (by norm_num) (fun φ _ => mul_nonneg (fSpine_nonneg _ _) (fSpine_nonneg _ _)))
              (by positivity))
        _ = Real.sqrt (8 * (L : ℝ) ^ 13) * Real.sqrt ((2 : ℝ) ^ (-(L : ℤ)) * (99 / 100 : ℝ) ^ L + (2 / 3 : ℝ) ^ d₀) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1
            rw [mul_assoc, mul_add, ← mul_assoc ((2 : ℝ) ^ (-(L : ℤ))), zpow_neg, zpow_natCast,
              inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ Real.sqrt (8 * (L : ℝ) ^ 13) * (Real.sqrt ((99 / 100 : ℝ) ^ L) + Real.sqrt ((2 / 3 : ℝ) ^ d₀)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            refine (hsqrt_add _ _ (by positivity) (by positivity)).trans (add_le_add ?_ le_rfl)
            refine Real.sqrt_le_sqrt ?_
            have h2le1 : (2 : ℝ) ^ (-(L : ℤ)) ≤ 1 := by
              rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
            nlinarith [show 0 ≤ (99 / 100 : ℝ) ^ L by positivity]
        _ ≤ Real.sqrt (8 * (L : ℝ) ^ 13) *
              (Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _); linarith
    · rw [ite_eq_right hdL]
      -- When `d > L`, `solOutExcess L W Mstar φ a b = 0` for all `φ`!
      have hE0 : ∀ φ : ℝ, solOutExcess L W Mstar φ a b = 0 := fun φ => by
        unfold solOutExcess solGram solOutClip; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases ha : a.val ≤ s ∧ s ≤ a.val + L
        · have hb : ¬ (b.val ≤ s ∧ s ≤ b.val + L) := fun h => hdL (by dsimp only [d]; omega)
          have hv0 : solVec L W s φ b = 0 := by unfold solVec; exact ite_eq_right hb
          rw [hv0]; simp
        · have hv0 : solVec L W s φ a = 0 := by unfold solVec; exact ite_eq_right ha
          rw [hv0]; simp
      unfold solDeltaBarOut; simp [hE0]
  -- Sum `‖solDeltaBarOut L W Mstar a b‖` over `b : Fin W` by splitting into `d < dstar` (at most `2 dstar + 1` terms) and `dstar ≤ d ≤ L` (at most `2 L` terms)!
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin W)) (fun b => max a.val b.val - min a.val b.val < dstar)]
  have hnear_card : (((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).card : ℝ) ≤
      109 * Real.log (L : ℝ) + 3 := by
    have hnat : ((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).card ≤ 2 * dstar + 1 := by
      have hsub : ((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).image Fin.val ⊆
          Finset.Icc (a.val - dstar) (a.val + dstar) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        have hlt := (Finset.mem_filter.mp hb).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc _ = (((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).image Fin.val).card :=
            (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm
        _ ≤ (Finset.Icc (a.val - dstar) (a.val + dstar)).card := Finset.card_le_card hsub
        _ ≤ 2 * dstar + 1 := by rw [Nat.card_Icc]; omega
    have hd_ub : (dstar : ℝ) ≤ 54 * Real.log (L : ℝ) + 1 := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 54 * Real.log (L : ℝ) by
        exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))))
      linarith
    have hR : (((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).card : ℝ) ≤ 2 * (dstar : ℝ) + 1 := by
      exact_mod_cast hnat
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast (show 1 ≤ L by omega))]
  have hfar_card : (((Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar) ∧
      max a.val b.val - min a.val b.val ≤ L)).card : ℝ) ≤ 2 * (L : ℝ) := by
    have hnat : ((Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar) ∧
        max a.val b.val - min a.val b.val ≤ L)).card ≤ 2 * L := by
      -- Exclude `b = a` since `dstar ≥ 1`!
      have hd_ge1 : 1 ≤ dstar := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have hle : 54 * Real.log (L : ℝ) ≤ (dstar : ℝ) := Nat.le_ceil _
        rw [h0] at hle; simp at hle
        have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
        linarith)
      have hsub : ((Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar) ∧
          max a.val b.val - min a.val b.val ≤ L)).image Fin.val ⊆ (Finset.Icc (a.val - L) (a.val + L)).erase a.val := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        rcases (Finset.mem_filter.mp hb).2 with ⟨hge, hle⟩
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      calc _ = (((Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar) ∧
                max a.val b.val - min a.val b.val ≤ L)).image Fin.val).card := (Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)).symm
        _ ≤ ((Finset.Icc (a.val - L) (a.val + L)).erase a.val).card := Finset.card_le_card hsub
        _ ≤ 2 * L := by
            rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hsum_near : ∑ b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar),
      ‖solDeltaBarOut L W Mstar a b‖ < δ / 2 := by
    calc _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar), (3 * ε) :=
          Finset.sum_le_sum fun b _ => hnear_entry b
      _ = (((Finset.univ : Finset (Fin W)).filter (fun b => max a.val b.val - min a.val b.val < dstar)).card : ℝ) * (3 * ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (109 * Real.log (L : ℝ) + 3) * (3 * ε) := mul_le_mul_of_nonneg_right hnear_card (by positivity)
      _ < δ / 2 := by dsimp only [ε]; rw [← mul_assoc 3]; exact hL₁ L hL1
  have hsum_far : ∑ b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar)),
      ‖solDeltaBarOut L W Mstar a b‖ < δ / 2 := by
    set B_val := Real.sqrt (8 * (L : ℝ) ^ 13) *
      (Real.sqrt ((99 / 100 : ℝ) ^ L) + (2 / 3 : ℝ) ^ ((L / 10 : ℕ) / 2 : ℝ) + (L : ℝ) ^ (-(9 : ℝ)))
    have hB_nn : 0 ≤ B_val := by dsimp only [B_val]; positivity
    calc _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar)),
            if max a.val b.val - min a.val b.val ≤ L then B_val else 0 :=
          Finset.sum_le_sum fun b hb => hfar_entry b (not_lt.mp (Finset.mem_filter.mp hb).2)
      _ = (((Finset.univ : Finset (Fin W)).filter (fun b => ¬ (max a.val b.val - min a.val b.val < dstar) ∧
            max a.val b.val - min a.val b.val ≤ L)).card : ℝ) * B_val := by
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (L : ℝ)) * B_val := mul_le_mul_of_nonneg_right hfar_card hB_nn
      _ < δ / 2 := hL₂ L hL2
  linarith

/-- PART 4 of Theorem 7: 6-line unconditional `β₂ = 1` lower bound (`Wave 278B Theorem 2A`). -/
private theorem fSpine_l2_lower_bound :
    ∀ L : ℕ, 1 ≤ L →
      ((2 : ℝ) ^ L) / (16 * ((L : ℝ) + 1) ^ 3) < ∫ φ in (0 : ℝ)..1, (fSpine L φ) ^ 2 := by
  intro L hL1
  -- Identify `∫_0^1 (fSpine L φ)^2 = ∑ m ∈ solA0Supp L 0, ‖solA0Coeff L 0 m‖^2` using `solA0 L 0 φ = (fSpine L φ : ℂ)`!
  have hf_eq_A0 : ∀ φ : ℝ, (fSpine L φ : ℂ) = solA0 L 0 φ := fun φ => by
    unfold fSpine solA0
    rw [show L + 1 - 0 = L + 1 by omega]; push_cast
    refine Finset.sum_congr rfl fun m _ => by
      rw [pow_zero, one_mul, add_zero, RCLike.star_def, Complex.conj_mul']
  have htrig0 : ∀ φ : ℝ, solA0 L 0 φ = ∑ m ∈ solA0Supp L 0, solA0Coeff L 0 m * ePhase ((m : ℝ) * φ) := by
    intro φ
    unfold solA0 solPoly solA0Coeff
    have hc2 : (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(L : ℝ) / 2 + -(L : ℝ) / 2 = -(L : ℝ) by ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hLHS :
        ∑ k ∈ Finset.range (L + 1 - 0),
          star ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₁ ∈ (Finset.range L).powersetCard k,
            ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ 0 * φ))) *
          ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
            ePhase (-(subsetWordNum L J₂ : ℝ) * φ)) =
        (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
            ePhase (((((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ) : ℤ) : ℝ) * φ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
      calc (∑ J₁ ∈ (Finset.range L).powersetCard k, star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ 0 * φ)))) *
            (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0), ePhase (-(subsetWordNum L J₂ : ℝ) * φ))
          = ((((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(L : ℝ) / 2) : ℝ) : ℂ)) *
              ((∑ J₁ ∈ (Finset.range L).powersetCard k, star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ 0 * φ)))) *
               (∑ J₂ ∈ (Finset.range L).powersetCard (k + 0), ePhase (-(subsetWordNum L J₂ : ℝ) * φ))) := by ring
        _ = (((2 : ℝ) ^ (-(L : ℤ)) : ℝ) : ℂ) * ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
              star (ePhase (-(subsetWordNum L J₁ : ℝ) * ((3 : ℝ) ^ 0 * φ))) * ePhase (-(subsetWordNum L J₂ : ℝ) * φ) := by
              rw [hc2, Finset.sum_mul_sum]
        _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun J₂ _ => ?_
              rw [star_ePhase, ← ePhase_add]; congr 1; push_cast; ring
    rw [hLHS]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    have hswap :
        ∑ m ∈ solA0Supp L 0,
          (∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
            if (((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) * ePhase ((m : ℝ) * φ) =
        ∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
          ∑ m ∈ solA0Supp L 0,
            if (((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then ePhase ((m : ℝ) * φ) else 0 := by
      have hdist : ∀ m : ℤ,
          (∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
            if (((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) * ePhase ((m : ℝ) * φ) =
          ∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
            if (((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then ePhase ((m : ℝ) * φ) else 0 := fun m => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J₂ _ => by split_ifs <;> simp
      simp_rw [hdist]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun J₁ _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J₁ hJ₁ => Finset.sum_congr rfl fun J₂ hJ₂ => ?_
    set m₀ : ℤ := ((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)
    have hm₀_mem : m₀ ∈ solA0Supp L 0 := by
      have h1 : (subsetWordNum L J₁ : ℤ) < ((3 ^ L * 2 ^ L : ℕ) : ℤ) := by
        exact_mod_cast subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₁).1
      have h2 : (subsetWordNum L J₂ : ℤ) < ((3 ^ L * 2 ^ L : ℕ) : ℤ) := by
        exact_mod_cast subsetWordNum_lt_six_pow L (Finset.mem_powersetCard.mp hJ₂).1
      exact Finset.mem_Icc.mpr ⟨by dsimp only [m₀]; push_cast at h1 h2 ⊢; omega, by dsimp only [m₀]; rw [add_zero]; push_cast at h1 h2 ⊢; omega⟩
    have hsym : ∀ m : ℤ, (if m₀ = m then ePhase ((m : ℝ) * φ) else 0) = (if m = m₀ then ePhase ((m : ℝ) * φ) else 0) := fun m => by
      by_cases h : m₀ = m
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp_rw [hsym]; rw [Finset.sum_ite_eq' (solA0Supp L 0) m₀, ite_eq_left hm₀_mem]
  have hparseval_f : ∫ φ in (0 : ℝ)..1, (fSpine L φ) ^ 2 = ∑ m ∈ solA0Supp L 0, ‖solA0Coeff L 0 m‖ ^ 2 := by
    have hnsq : ∀ φ : ℝ, (fSpine L φ) ^ 2 = ‖solA0 L 0 φ‖ ^ 2 := fun φ => by
      rw [← hf_eq_A0 φ, Complex.norm_real, Real.norm_of_nonneg (fSpine_nonneg L φ)]
    simp_rw [hnsq, htrig0]; exact trigPoly_parseval (solA0Supp L 0) (solA0Coeff L 0)
  rw [hparseval_f]
  -- Let `B_cut := L * 2^(L - 1)` and `G := (range L).powerset.filter (fun J => subsetWordNum L J ≤ B_cut)`.
  set B_cut : ℕ := L * 2 ^ (L - 1)
  set G : Finset (Finset ℕ) := (Finset.range L).powerset.filter (fun J => subsetWordNum L J ≤ B_cut)
  -- Step 1: Markov from `sum_subsetWordNum_powerset L hL1` gives `2^(L - 1) < G.card`!
  have hG_gt : 2 ^ (L - 1) < G.card := by
    set Gc := (Finset.range L).powerset.filter (fun J => ¬ (subsetWordNum L J ≤ B_cut))
    have hGc_mul : (B_cut + 1) * Gc.card ≤ L * 4 ^ (L - 1) := by
      calc (B_cut + 1) * Gc.card
          = ∑ _J ∈ Gc, (B_cut + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ J ∈ Gc, subsetWordNum L J := Finset.sum_le_sum fun J hJ => by
            have := (Finset.mem_filter.mp hJ).2; omega
        _ ≤ ∑ J ∈ (Finset.range L).powerset, subsetWordNum L J :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = L * 4 ^ (L - 1) := sum_subsetWordNum_powerset L hL1
    have hB_prod : B_cut * 2 ^ (L - 1) = L * 4 ^ (L - 1) := by
      dsimp only [B_cut]; rw [mul_assoc, ← mul_pow]; norm_num
    have hGc_lt : Gc.card < 2 ^ (L - 1) := by
      by_contra hge; push Not at hge
      have h1 : (B_cut + 1) * 2 ^ (L - 1) ≤ (B_cut + 1) * Gc.card := Nat.mul_le_mul_left _ hge
      have h2 : (B_cut + 1) * 2 ^ (L - 1) = L * 4 ^ (L - 1) + 2 ^ (L - 1) := by
        rw [add_mul, one_mul, hB_prod]
      have hpos : 0 < 2 ^ (L - 1) := by positivity
      omega
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.range L).powerset) (p := fun J => subsetWordNum L J ≤ B_cut)
    have hpow2 : ((Finset.range L).powerset).card = 2 * 2 ^ (L - 1) := by
      rw [Finset.card_powerset, Finset.card_range, ← pow_succ', Nat.sub_add_cancel hL1]
    change G.card + Gc.card = ((Finset.range L).powerset).card at htot
    omega
  -- Step 2: Cardinality Cauchy–Schwarz: `P := ∑_{k < L+1} (G_k.card)^2 > 4^(L-1) / (L + 1)`!
  let G_k (k : ℕ) : Finset (Finset ℕ) := G.filter (fun J => J.card = k)
  have hG_sum : ∑ k ∈ Finset.range (L + 1), (G_k k).card = G.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := G) (t := Finset.range (L + 1)) (g := Finset.card) (f := fun _ => (1 : ℕ))
      (fun J hJ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1)).trans (by simp))))
    simpa [G_k] using h1
  set P_real : ℝ := ∑ k ∈ Finset.range (L + 1), ((G_k k).card : ℝ) ^ 2
  have hP_gt : ((4 : ℝ) ^ (L - 1)) / ((L : ℝ) + 1) < P_real := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (L + 1)) (fun _ => (1 : ℝ)) (fun k => ((G_k k).card : ℝ))
    have h1 : ∑ k ∈ Finset.range (L + 1), (1 : ℝ) * ((G_k k).card : ℝ) = (G.card : ℝ) := by
      simp_rw [one_mul]; exact_mod_cast hG_sum
    have h2 : ∑ _k ∈ Finset.range (L + 1), (1 : ℝ) ^ 2 = (L : ℝ) + 1 := by simp
    rw [h1, h2] at hcs
    have hG_gtR : (2 : ℝ) ^ (L - 1) < (G.card : ℝ) := by exact_mod_cast hG_gt
    have hsq_gt : (4 : ℝ) ^ (L - 1) < (G.card : ℝ) ^ 2 := by
      have h4 : (4 : ℝ) ^ (L - 1) = ((2 : ℝ) ^ (L - 1)) ^ 2 := by rw [← pow_mul, mul_comm (L - 1) 2, pow_mul]; norm_num
      rw [h4]; exact pow_lt_pow_left₀ hG_gtR (by positivity) (by decide)
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- Step 3: Difference Cauchy–Schwarz over `I := Icc (-B_cut : ℤ) (B_cut : ℤ)`!
  set I : Finset ℤ := Finset.Icc (-(B_cut : ℤ)) (B_cut : ℤ)
  have hI_sub : I ⊆ solA0Supp L 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
    have hB_le : (B_cut : ℤ) < (3 : ℤ) ^ L * (2 : ℤ) ^ L := by
      have hL_le_3L : L < 3 ^ L := by
        have : ∀ n : ℕ, n < 3 ^ n := fun n => by
          induction n with
          | zero => decide
          | succ n ihn => rw [pow_succ]; omega
        exact this L
      have h2le : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : B_cut < 3 ^ L * 2 ^ L := calc B_cut = L * 2 ^ (L - 1) := rfl
        _ ≤ L * 2 ^ L := Nat.mul_le_mul_left L h2le
        _ < 3 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hL_le_3L (by positivity)
      exact_mod_cast hnat
    exact Finset.mem_Icc.mpr ⟨by push_cast; omega, by rw [add_zero]; push_cast; omega⟩
  let R_cnt (m : ℤ) : ℝ :=
    ∑ k ∈ Finset.range (L + 1), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard k,
      if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℝ) else 0
  have hnorm_R : ∀ m : ℤ, ‖solA0Coeff L 0 m‖ = (2 : ℝ) ^ (-(L : ℤ)) * R_cnt m := fun m => by
    unfold solA0Coeff
    have hsum_cast :
        ∑ k ∈ Finset.range (L + 1 - 0), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard (k + 0),
          (if (((3 ^ 0 * subsetWordNum L J₁ : ℕ) : ℤ) - (subsetWordNum L J₂ : ℤ)) = m then (1 : ℂ) else 0) =
        ((R_cnt m : ℝ) : ℂ) := by
      dsimp only [R_cnt]; rw [show L + 1 - 0 = L + 1 by omega]; push_cast
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J₁ _ => Finset.sum_congr rfl fun J₂ _ => by
        simp; split_ifs <;> simp
    rw [hsum_cast, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
  have hsum_R_ge : P_real ≤ ∑ m ∈ I, R_cnt m := by
    have hswap : ∑ m ∈ I, R_cnt m =
        ∑ k ∈ Finset.range (L + 1), ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard k,
          if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ)) ∈ I then (1 : ℝ) else 0 := by
      dsimp only [R_cnt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J₂ _ => ?_
      set d0 : ℤ := (subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ)
      have hsym : ∀ m : ℤ, (if d0 = m then (1 : ℝ) else 0) = (if m = d0 then (1 : ℝ) else 0) := fun m => by
        by_cases h : d0 = m
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      simp_rw [hsym]; rw [Finset.sum_ite_eq' I d0]
    rw [hswap]
    refine Finset.sum_le_sum fun k _ => ?_
    have hGk_sub : G_k k ⊆ (Finset.range L).powersetCard k := fun J hJ => by
      rcases Finset.mem_filter.mp hJ with ⟨hJG, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hJG).1, hcard⟩
    calc ((G_k k).card : ℝ) ^ 2
        = ∑ _J₁ ∈ G_k k, ∑ _J₂ ∈ G_k k, (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ ∑ J₁ ∈ G_k k, ∑ J₂ ∈ G_k k, if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ)) ∈ I then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun J₁ hJ₁ => Finset.sum_le_sum fun J₂ hJ₂ => ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₁).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ₂).1).2
          rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      _ ≤ ∑ J₁ ∈ (Finset.range L).powersetCard k, ∑ J₂ ∈ (Finset.range L).powersetCard k,
            if ((subsetWordNum L J₁ : ℤ) - (subsetWordNum L J₂ : ℤ)) ∈ I then (1 : ℝ) else 0 := by
          refine (Finset.sum_le_sum fun J₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hGk_sub (fun _ _ _ => by split_ifs <;> norm_num)).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hGk_sub (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hI_card : (I.card : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ L := by
    have hnat : I.card ≤ (L + 1) * 2 ^ L := by
      dsimp only [I]
      rw [Int.card_Icc]
      have h1 : (B_cut : ℤ) + 1 - -(B_cut : ℤ) = ((2 * B_cut + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]
      have h2B : 2 * B_cut = L * 2 ^ L := by
        dsimp only [B_cut]; rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hL1]
      have h2ge1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      have hL1pow : (L + 1) * 2 ^ L = L * 2 ^ L + 2 ^ L := by ring
      omega
    exact_mod_cast hnat
  have hcs_I := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) R_cnt
  have hsum_R2 : P_real ^ 2 / (((L : ℝ) + 1) * (2 : ℝ) ^ L) ≤ ∑ m ∈ I, (R_cnt m) ^ 2 := by
    have h1 : ∑ m ∈ I, (1 : ℝ) * R_cnt m = ∑ m ∈ I, R_cnt m := by simp
    have h2 : ∑ _m ∈ I, (1 : ℝ) ^ 2 = (I.card : ℝ) := by simp
    rw [h1, h2] at hcs_I
    have hP_nn : 0 ≤ P_real := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP2 : P_real ^ 2 ≤ (I.card : ℝ) * ∑ m ∈ I, (R_cnt m) ^ 2 :=
      (pow_le_pow_left₀ hP_nn hsum_R_ge 2).trans hcs_I
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hP2.trans (mul_le_mul_of_nonneg_right hI_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h4pow : ((2 : ℝ) ^ (-(L : ℤ))) ^ 2 = ((4 : ℝ) ^ L)⁻¹ := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num
  have hP2_gt : (((4 : ℝ) ^ (L - 1)) / ((L : ℝ) + 1)) ^ 2 < P_real ^ 2 :=
    pow_lt_pow_left₀ hP_gt (by positivity) (by decide)
  have halg : ((4 : ℝ) ^ L)⁻¹ * ((((4 : ℝ) ^ (L - 1)) / ((L : ℝ) + 1)) ^ 2 / (((L : ℝ) + 1) * (2 : ℝ) ^ L)) =
      ((2 : ℝ) ^ L) / (16 * ((L : ℝ) + 1) ^ 3) := by
    have h4L : (4 : ℝ) ^ L = 4 * (4 : ℝ) ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel hL1]
    have h42 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
    have h4ne : (4 : ℝ) ^ (L - 1) ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hLne : (L : ℝ) + 1 ≠ 0 := by positivity
    rw [div_pow, h4L]
    have hsq : ((4 : ℝ) ^ (L - 1)) ^ 2 / (4 * (4 : ℝ) ^ (L - 1)) = (4 : ℝ) ^ (L - 1) / 4 := by
      field_simp [h4ne]
    have h416 : (4 : ℝ) ^ (L - 1) / 4 = ((2 : ℝ) ^ L) ^ 2 / 16 := by
      have : 4 * (4 : ℝ) ^ (L - 1) = ((2 : ℝ) ^ L) ^ 2 := by rw [← h4L, h42]
      linarith
    calc (4 * (4 : ℝ) ^ (L - 1))⁻¹ * (((4 : ℝ) ^ (L - 1)) ^ 2 / ((L : ℝ) + 1) ^ 2 / (((L : ℝ) + 1) * (2 : ℝ) ^ L))
        = (((4 : ℝ) ^ (L - 1)) ^ 2 / (4 * (4 : ℝ) ^ (L - 1))) / (((L : ℝ) + 1) ^ 3 * (2 : ℝ) ^ L) := by
            field_simp [h4ne, hLne, h2ne]
      _ = (((2 : ℝ) ^ L) ^ 2 / 16) / (((L : ℝ) + 1) ^ 3 * (2 : ℝ) ^ L) := by rw [hsq, h416]
      _ = ((2 : ℝ) ^ L) / (16 * ((L : ℝ) + 1) ^ 3) := by field_simp [h2ne, hLne]
  calc ((2 : ℝ) ^ L) / (16 * ((L : ℝ) + 1) ^ 3)
      = ((4 : ℝ) ^ L)⁻¹ * ((((4 : ℝ) ^ (L - 1)) / ((L : ℝ) + 1)) ^ 2 / (((L : ℝ) + 1) * (2 : ℝ) ^ L)) := halg.symm
    _ < ((4 : ℝ) ^ L)⁻¹ * (P_real ^ 2 / (((L : ℝ) + 1) * (2 : ℝ) ^ L)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hP2_gt (by positivity)) (by positivity)
    _ ≤ ((4 : ℝ) ^ L)⁻¹ * ∑ m ∈ I, (R_cnt m) ^ 2 := mul_le_mul_of_nonneg_left hsum_R2 (by positivity)
    _ = ∑ m ∈ I, ‖solA0Coeff L 0 m‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hnorm_R m, mul_pow, h4pow]
    _ ≤ ∑ m ∈ solA0Supp L 0, ‖solA0Coeff L 0 m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => sq_nonneg _)

/-- **Pillar 2, Theorem 7 (`theorem_sol_output_clip_loewner_diag_and_band_closure`).**
Complete unconditional closure of Items 3 & 4 of True-`G_∞` SOL + 6-line `β₂ = 1` lower bound
(`Wave 277B Theorems 2A–2B` + `Wave 278B Theorems 1C & 2A`):
1. *(Output-Space Clipping Loewner Sandwich & Deterministic Operator-Norm Cap)*: for ALL `L W : ℕ`,
   `Mstar > 0`, `φ : ℝ`, and `x : Fin W → ℂ`:
   `0 ≤ Re ⟨x, A_out x⟩ ≤ Re ⟨x, A x⟩` AND `Re ⟨x, A_out x⟩ ≤ Mstar * ∑ a, ‖x a‖^2`;
2. *(6-Line Pointwise-on-`ℝ` Matrix-Diagonal Extinction)*: for ALL `L W : ℕ`, `Mstar > 0`, `θ₀ : ℝ`,
   `a : Fin W`, and any uniform spine tail cap `ε`:
   `(solDeltaOut L W Mstar θ₀ a a).re ≤ 3 * ε`;
3. *(Unconditional Operator-Norm Closure `‖DeltaBar_out‖_op → 0` in `Target B*`)*:
   for EVERY `δ > 0`, there exists `L₀` such that for ALL `L ≥ L₀`, ALL `W ≤ L^2`, and ALL `a : Fin W`:
   `∑ b : Fin W, ‖solDeltaBarOut L W (2^L / L^10) a b‖ < δ`;
4. *(6-Line Unconditional `β₂ = 1` Lower Bound)*: for EVERY `L ≥ 1`:
   `2^L / (16 * (L + 1)^3) < ∫ φ in (0:ℝ)..1, (fSpine L φ)^2`! -/
theorem theorem_sol_output_clip_loewner_diag_and_band_closure :
    (∀ (L W : ℕ) (Mstar : ℝ), 0 < Mstar → ∀ (φ : ℝ) (x : Fin W → ℂ),
      0 ≤ (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ∧
      (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ≤
        (∑ a : Fin W, ∑ b : Fin W, star (x a) * solGram L W φ a b * x b).re ∧
      (∑ a : Fin W, ∑ b : Fin W, star (x a) * solOutClip L W Mstar φ a b * x b).re ≤
        Mstar * ∑ a : Fin W, ‖x a‖ ^ 2) ∧
    (∀ (L W : ℕ) (Mstar : ℝ), 0 < Mstar → ∀ (ε : ℝ),
      (∀ ψ₀ : ℝ, spineProb L ψ₀ (fun φ => Mstar / ((L : ℝ) + 1) ^ 3 < fSpine L φ) ≤ ε) →
      ∀ (θ₀ : ℝ) (a : Fin W), (solDeltaOut L W Mstar θ₀ a a).re ≤ 3 * ε) ∧
    (∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ W : ℕ, W ≤ L ^ 2 → ∀ a : Fin W,
      ∑ b : Fin W, ‖solDeltaBarOut L W ((2 : ℝ) ^ L / ((L : ℝ) ^ 10)) a b‖ < δ) ∧
    (∀ L : ℕ, 1 ≤ L →
      ((2 : ℝ) ^ L) / (16 * ((L : ℝ) + 1) ^ 3) < ∫ φ in (0 : ℝ)..1, (fSpine L φ) ^ 2) :=
  ⟨solOutClip_loewner_and_cap, solDeltaOut_diag_le, solDeltaBarOut_row_sum_tendsto, fSpine_l2_lower_bound⟩

end Pillar2TrueGInfSOL

/-! ============================================================================================
## PILLAR 3 — UNIVERSAL COMPLEMENTARY IDENTITY, POLYNOMIAL-GAP SUFFICIENCY ON `Collatz.iter`,
## & SPARSE-POSITIVE-OFFSET / CONSTANT-`b` DIVERGENCE BARRIERS
============================================================================================ -/

section Pillar3ComplementaryFMEAndBarriers

open Collatz.Wave268.SturmianDualBezoutAndZeroLLTBallotRN
open Collatz.Wave269
open Collatz.Wave275
open Collatz.Theory.RhinWuTwoLogAndHermitePade

/-- Compressed `q x + 1` map on `ℕ`. -/
def T_q_plus (q n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (q * n + 1) / 2

/-- Compressed `q x - 1` map on `ℕ`. -/
def T_q_minus (q n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (q * n - 1) / 2

/-- Number of odd steps along the first `L` iterates of `T_q_plus q` starting from `x`. -/
def oddCountQ (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => (if x % 2 = 0 then 0 else 1) + oddCountQ q L (T_q_plus q x)

/-- Exact affine carry polynomial `Q_q(w)` satisfying
`2^L * (T_q_plus q)^[L] x = q^(oddCountQ q L x) * x + carryQ q L x`. -/
def carryQ (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x =>
      if x % 2 = 0 then 2 * carryQ q L (x / 2)
      else q ^ (oddCountQ q L ((q * x + 1) / 2)) + 2 * carryQ q L ((q * x + 1) / 2)

private theorem complementary_general_scale {q : ℕ} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ (L a x : ℕ), x ≤ a * 2 ^ L →
      (T_q_plus q)^[L] x + (T_q_minus q)^[L] (a * 2 ^ L - x) = a * q ^ (oddCountQ q L x) := by
  intro L
  induction L with
  | zero =>
    intro a x hle
    simp only [Function.iterate_zero_apply, pow_zero, mul_one, oddCountQ] at hle ⊢
    omega
  | succ L ih =>
    intro a x hle
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCountQ]
    have h2a : a * 2 ^ (L + 1) = 2 * (a * 2 ^ L) := by rw [pow_succ]; ring
    by_cases hx : x % 2 = 0
    · have hsub_even : (a * 2 ^ (L + 1) - x) % 2 = 0 := by rw [h2a]; omega
      have hsub_div : (a * 2 ^ (L + 1) - x) / 2 = a * 2 ^ L - x / 2 := by rw [h2a]; omega
      have hx_le : x / 2 ≤ a * 2 ^ L := by rw [h2a] at hle; omega
      simp only [T_q_plus, T_q_minus, hx, hsub_even, ↓reduceIte, zero_add, hsub_div]
      exact ih a (x / 2) hx_le
    · have hsub_odd : (a * 2 ^ (L + 1) - x) % 2 ≠ 0 := by rw [h2a]; omega
      have hx_lt : x < a * 2 ^ (L + 1) := by
        have heven : (a * 2 ^ (L + 1)) % 2 = 0 := by rw [h2a]; omega
        omega
      have h2_qa : q * (a * 2 ^ (L + 1)) = 2 * ((q * a) * 2 ^ L) := by rw [pow_succ]; ring
      have hle_q : q * x + 1 ≤ q * (a * 2 ^ (L + 1)) := by
        have hmul := Nat.mul_le_mul_left q hx_lt
        rw [Nat.mul_succ] at hmul; omega
      have hq_sub : (q * (a * 2 ^ (L + 1) - x) - 1) / 2 = (q * a) * 2 ^ L - (q * x + 1) / 2 := by
        have hqx_odd : (q * x) % 2 = 1 := by rw [Nat.mul_mod, hq_odd]; omega
        have hmul_sub : q * (a * 2 ^ (L + 1) - x) = q * (a * 2 ^ (L + 1)) - q * x := Nat.mul_sub_left_distrib _ _ _
        rw [hmul_sub, h2_qa]
        rw [h2_qa] at hle_q
        omega
      have hx'_le : (q * x + 1) / 2 ≤ (q * a) * 2 ^ L := by
        rw [h2_qa] at hle_q; omega
      simp only [T_q_plus, T_q_minus, hx, hsub_odd, ↓reduceIte, hq_sub]
      rw [ih (q * a) ((q * x + 1) / 2) hx'_le]
      rw [show 1 + oddCountQ q L ((q * x + 1) / 2) = oddCountQ q L ((q * x + 1) / 2) + 1 by omega, pow_succ]
      ring

private theorem T_q_minus_pos {q : ℕ} (hq3 : 3 ≤ q) :
    ∀ (L m : ℕ), 1 ≤ m → 1 ≤ (T_q_minus q)^[L] m := by
  intro L
  induction L with
  | zero => intro m hm; simpa using hm
  | succ L ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    unfold T_q_minus; split_ifs with h
    · omega
    · have : 3 * m ≤ q * m := Nat.mul_le_mul_right m hq3
      omega

private theorem T_q_plus_affine_identity {q : ℕ} (hq_odd : q % 2 = 1) :
    ∀ (L x : ℕ), 2 ^ L * (T_q_plus q)^[L] x = q ^ (oddCountQ q L x) * x + carryQ q L x := by
  intro L
  induction L with
  | zero => intro x; simp [oddCountQ, carryQ]
  | succ L ih =>
    intro x
    rw [Function.iterate_succ_apply, oddCountQ, carryQ]
    by_cases hx : x % 2 = 0
    · simp only [T_q_plus, hx, ↓reduceIte, zero_add]
      have h := ih (x / 2)
      have hmul : 2 * (2 ^ L * (T_q_plus q)^[L] (x / 2)) = 2 * (q ^ oddCountQ q L (x / 2) * (x / 2) + carryQ q L (x / 2)) :=
        congrArg (2 * ·) h
      have h2x : 2 * (x / 2) = x := by omega
      rw [pow_succ']
      calc 2 * 2 ^ L * (T_q_plus q)^[L] (x / 2)
          = 2 * (2 ^ L * (T_q_plus q)^[L] (x / 2)) := by ring
        _ = 2 * (q ^ oddCountQ q L (x / 2) * (x / 2) + carryQ q L (x / 2)) := hmul
        _ = q ^ oddCountQ q L (x / 2) * (2 * (x / 2)) + 2 * carryQ q L (x / 2) := by ring
        _ = q ^ oddCountQ q L (x / 2) * x + 2 * carryQ q L (x / 2) := by rw [h2x]
    · simp only [T_q_plus, hx, ↓reduceIte]
      have h := ih ((q * x + 1) / 2)
      have hmul := congrArg (2 * ·) h
      have hqx_odd : (q * x) % 2 = 1 := by rw [Nat.mul_mod, hq_odd]; omega
      have h2y : 2 * ((q * x + 1) / 2) = q * x + 1 := by omega
      rw [pow_succ', show 1 + oddCountQ q L ((q * x + 1) / 2) = oddCountQ q L ((q * x + 1) / 2) + 1 by omega, pow_succ']
      calc 2 * 2 ^ L * (T_q_plus q)^[L] ((q * x + 1) / 2)
          = 2 * (2 ^ L * (T_q_plus q)^[L] ((q * x + 1) / 2)) := by ring
        _ = 2 * (q ^ oddCountQ q L ((q * x + 1) / 2) * ((q * x + 1) / 2) + carryQ q L ((q * x + 1) / 2)) := hmul
        _ = q ^ oddCountQ q L ((q * x + 1) / 2) * (2 * ((q * x + 1) / 2)) + 2 * carryQ q L ((q * x + 1) / 2) := by ring
        _ = q ^ oddCountQ q L ((q * x + 1) / 2) * (q * x + 1) + 2 * carryQ q L ((q * x + 1) / 2) := by rw [h2y]
        _ = q * q ^ oddCountQ q L ((q * x + 1) / 2) * x + (q ^ oddCountQ q L ((q * x + 1) / 2) + 2 * carryQ q L ((q * x + 1) / 2)) := by ring

/-- **Pillar 3, Theorem 8 (`theorem_universal_complementary_identity_and_y0_exact`).**
For EVERY odd `q ≥ 3`, EVERY `L ≥ 1`, and EVERY `x < 2^L`:
1. Exact complementary identity in `ℕ`: `(T_q_plus q)^[L] x + (T_q_minus q)^[L] (2^L - x) = q^(K(w))`;
2. Strict remainder bound: `(T_q_plus q)^[L] x ≤ q^(K(w)) - 1` (zero wrap-around on ALL `2^L` words!);
3. Exact `y_0(w)` identity for `3x + 1`: `T_{3x+1}^L(x) < 3^(K(w))` and
   `(2^L * T_{3x+1}^L(x)) % 3^(K(w)) = carryQ 3 L x % 3^(K(w))` literally in `ℕ` for all `2^L` words! -/
theorem theorem_universal_complementary_identity_and_y0_exact
    {q : ℕ} (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) {L x : ℕ} (_hL : 1 ≤ L) (hx : x < 2 ^ L) :
    (T_q_plus q)^[L] x + (T_q_minus q)^[L] (2 ^ L - x) = q ^ (oddCountQ q L x) ∧
    (T_q_plus q)^[L] x ≤ q ^ (oddCountQ q L x) - 1 ∧
    2 ^ L * (T_q_plus q)^[L] x = q ^ (oddCountQ q L x) * x + carryQ q L x ∧
    ((T_q_plus q)^[L] x < q ^ (oddCountQ q L x) ∧
      (2 ^ L * (T_q_plus q)^[L] x) % q ^ (oddCountQ q L x) = carryQ q L x % q ^ (oddCountQ q L x)) := by
  have hcomp := complementary_general_scale hq_odd hq3 L 1 x (by simpa using hx.le)
  simp only [one_mul] at hcomp
  have hpos := T_q_minus_pos hq3 L (2 ^ L - x) (by omega)
  have haff := T_q_plus_affine_identity hq_odd L x
  have hmod : (2 ^ L * (T_q_plus q)^[L] x) % q ^ (oddCountQ q L x) = carryQ q L x % q ^ (oddCountQ q L x) := by
    rw [haff, Nat.mul_add_mod]
  exact ⟨hcomp, by omega, haff, ⟨by omega, hmod⟩⟩

private theorem collatz_iter_add_w280 (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.add_right_comm, Collatz.iter, Collatz.iter, ih]

private theorem collatz_iter_mod_period {n p : ℕ} (_hp : 1 ≤ p) (hper : Collatz.iter p n = n) :
    ∀ k : ℕ, Collatz.iter k n = Collatz.iter (k % p) n := by
  intro k
  have hmul : ∀ q : ℕ, Collatz.iter (q * p) n = n := by
    intro q
    induction q with
    | zero => simp [Collatz.iter]
    | succ q ih => rw [Nat.succ_mul, collatz_iter_add_w280, ih, hper]
  conv_lhs => rw [← Nat.div_add_mod k p, mul_comm p (k / p), collatz_iter_add_w280, hmul]

private def embedIdxW280 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => embedIdxW280 n t + (if (T_comp^[t] n) % 2 = 0 then 1 else 2)

private theorem embedIdxW280_strictMono (n : ℕ) : StrictMono (embedIdxW280 n) :=
  strictMono_nat_of_lt_succ fun t => by
    show embedIdxW280 n t < embedIdxW280 n t + (if (T_comp^[t] n) % 2 = 0 then 1 else 2)
    split_ifs <;> omega

private theorem collatz_iter_embedIdxW280 (n t : ℕ) :
    Collatz.iter (embedIdxW280 n t) n = T_comp^[t] n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [embedIdxW280, collatz_iter_add_w280, ih, Function.iterate_succ_apply']
    set y := T_comp^[t] n
    by_cases hy : y % 2 = 0
    · simp [T_comp, Collatz.iter, Collatz.step, hy]
    · have h3y : (3 * y + 1) % 2 = 0 := by omega
      simp [T_comp, Collatz.iter, Collatz.step, hy, h3y]

private theorem terras_affine_identity_w280 (L x : ℕ) :
    2 ^ L * T_comp^[L] x =
      3 ^ (countTrue (terrasVec L x)) * x + carryTerras (terrasVec L x) := by
  induction L with
  | zero =>
    simp only [pow_zero, Function.iterate_zero_apply, one_mul]
    have hc0 : countTrue (terrasVec 0 x) = 0 := by unfold countTrue; simp
    have hcar0 : carryTerras (terrasVec 0 x) = 0 := by unfold carryTerras; simp
    rw [hc0, hcar0, pow_zero, one_mul, add_zero]
  | succ L ih =>
    have hstep_it : T_comp^[L + 1] x = T_comp (T_comp^[L] x) := Function.iterate_succ_apply' T_comp L x
    set y := T_comp^[L] x
    have hpref_eq : ∀ i : Fin L, terrasVec (L + 1) x i.castSucc = terrasVec L x i := fun _ => rfl
    have hlast : terrasVec (L + 1) x (Fin.last L) = decide (y % 2 = 1) := rfl
    have hcnt_succ : countTrue (terrasVec (L + 1) x) =
        countTrue (terrasVec L x) + if y % 2 = 1 then 1 else 0 := by
      unfold countTrue
      have h1 : ∀ {n : ℕ} (f : Fin n → Bool),
          (Finset.univ.filter (fun i : Fin n => f i = true)).card =
          ∑ i : Fin n, if f i = true then 1 else 0 := fun f => by rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, h1, Fin.sum_univ_castSucc]
      simp only [hpref_eq, hlast, decide_eq_true_eq]
    have hpref_lt : ∀ i : Fin L, countTruePrefix (terrasVec (L + 1) x) i.val =
        countTruePrefix (terrasVec L x) i.val := by
      intro i; unfold countTruePrefix
      refine Finset.card_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
      · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
    have hpref_L : countTruePrefix (terrasVec (L + 1) x) L = countTrue (terrasVec L x) := by
      unfold countTruePrefix countTrue
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk; exact ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
    have hcar_succ : carryTerras (terrasVec (L + 1) x) =
        if y % 2 = 1 then 3 * carryTerras (terrasVec L x) + 2 ^ L else carryTerras (terrasVec L x) := by
      unfold carryTerras
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hpref_eq, hlast, decide_eq_true_eq, hpref_L]
      by_cases hy : y % 2 = 1
      · rw [ite_eq_left hy, ite_eq_left hy, hcnt_succ, ite_eq_left hy, Nat.add_sub_cancel, Nat.sub_self,
          pow_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : terrasVec L x i = true
        · rw [ite_eq_left hi, ite_eq_left hi, hpref_lt i]
          have hlt_cnt : countTruePrefix (terrasVec L x) i.val < countTrue (terrasVec L x) := by
            unfold countTruePrefix countTrue
            refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
            intro hsub
            have hi_mem : i ∈ Finset.univ.filter (fun j : Fin L => terrasVec L x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
            have := (Finset.mem_filter.mp (hsub hi_mem)).2.1; omega
          have hexp : countTrue (terrasVec L x) - countTruePrefix (terrasVec L x) i.val =
              (countTrue (terrasVec L x) - 1 - countTruePrefix (terrasVec L x) i.val) + 1 := by omega
          rw [hexp, pow_succ']; ring
        · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
      · rw [ite_eq_right hy, ite_eq_right hy, add_zero, hcnt_succ, ite_eq_right hy, add_zero]
        refine Finset.sum_congr rfl fun i _ => by rw [hpref_lt i]
    rw [hstep_it, hcnt_succ, hcar_succ, pow_succ']
    by_cases hy : y % 2 = 1
    · have hy_ne0 : y % 2 ≠ 0 := by omega
      have hT : T_comp y = (3 * y + 1) / 2 := by unfold T_comp; exact ite_eq_right hy_ne0
      have h2T : 2 * T_comp y = 3 * y + 1 := by rw [hT]; omega
      rw [ite_eq_left hy, ite_eq_left hy]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * (3 * y + 1) := by rw [h2T]
        _ = 3 * (2 ^ L * y) + 2 ^ L := by ring
        _ = 3 * (3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x)) + 2 ^ L := by rw [ih]
        _ = 3 ^ (countTrue (terrasVec L x) + 1) * x + (3 * carryTerras (terrasVec L x) + 2 ^ L) := by rw [pow_succ]; ring
    · have hy0 : y % 2 = 0 := by omega
      have hT : T_comp y = y / 2 := by unfold T_comp; exact ite_eq_left hy0
      have h2T : 2 * T_comp y = y := by rw [hT]; omega
      rw [ite_eq_right hy, ite_eq_right hy, add_zero]
      calc 2 * 2 ^ L * T_comp y = 2 ^ L * (2 * T_comp y) := by ring
        _ = 2 ^ L * y := by rw [h2T]
        _ = 3 ^ countTrue (terrasVec L x) * x + carryTerras (terrasVec L x) := ih

private theorem terrasVec_eq_of_all_gt {L m : ℕ} (hL : 1 ≤ L)
    (hgt : ∀ t ∈ Finset.Icc 1 L, 2 ^ t < 3 ^ countTrue (terrasVec t m)) :
    terrasVec L m ∈ E1_set L := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsurv : ∀ t : Fin L, p_c * ((t.val : ℝ) + 1) < (countTruePrefix (terrasVec L m) (t.val + 1) : ℝ) := by
    intro t
    have h := hgt (t.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcnt_eq : countTruePrefix (terrasVec L m) (t.val + 1) = countTrue (terrasVec (t.val + 1) m) := by
      unfold countTruePrefix countTrue
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
    rw [hcnt_eq]
    have hR : (2 : ℝ) ^ (t.val + 1) < (3 : ℝ) ^ countTrue (terrasVec (t.val + 1) m) := by exact_mod_cast h
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    unfold p_c
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3_pos]
    push_cast at hlog; linarith
  have hK_ge : K_star L ≤ countTrue (terrasVec L m) := by
    have h1 := hsurv ⟨L - 1, by omega⟩
    have hL1 : L - 1 + 1 = L := by omega
    have hcastL : ((⟨L - 1, by omega⟩ : Fin L).val : ℝ) + 1 = (L : ℝ) := by dsimp only; exact_mod_cast hL1
    have hprefL : countTruePrefix (terrasVec L m) L = countTrue (terrasVec L m) := by
      unfold countTruePrefix countTrue; congr 1; ext i; simp
    rw [hL1, hcastL, hprefL] at h1
    have h2 : (L : ℝ) / θ_c = p_c * (L : ℝ) := by
      unfold p_c θ_c
      field_simp [hlog2_pos.ne', hlog3_pos.ne']
    rw [← h2] at h1
    exact Nat.ceil_le.mpr h1.le
  have hK_le : countTrue (terrasVec L m) ≤ L := by
    unfold countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
  exact Finset.mem_biUnion.mpr ⟨countTrue (terrasVec L m), Finset.mem_Icc.mpr ⟨hK_ge, hK_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hsurv⟩⟩

private theorem terrasVec_mod_eq_w280 : ∀ (L a b : ℕ), a % 2 ^ L = b % 2 ^ L → terrasVec L a = terrasVec L b := by
  intro L
  induction L with
  | zero => intro a b _; ext i; exact Fin.elim0 i
  | succ L ih =>
    intro a b hmod
    have hmod2 : a % 2 = b % 2 := by
      have h2 : 2 ∣ 2 ^ (L + 1) := dvd_pow_self 2 (by omega)
      rw [← Nat.mod_mod_of_dvd a h2, hmod, Nat.mod_mod_of_dvd b h2]
    have hstep_mod : T_comp a % 2 ^ L = T_comp b % 2 ^ L := by
      unfold T_comp
      have hdiv2 : ∀ n : ℕ, (n / 2) % 2 ^ L = (n % (2 * 2 ^ L)) / 2 := fun n => by
        rw [Nat.mod_mul_right_div_self]
      by_cases ha : a % 2 = 0
      · have hb : b % 2 = 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        rw [pow_succ'] at hmod
        rw [hdiv2 a, hdiv2 b, hmod]
      · have hb : b % 2 ≠ 0 := by omega
        simp only [ha, hb, ↓reduceIte]
        rw [pow_succ'] at hmod
        rw [hdiv2 (3 * a + 1), hdiv2 (3 * b + 1)]
        have h3 : (3 * a + 1) % (2 * 2 ^ L) = (3 * b + 1) % (2 * 2 ^ L) := by
          rw [Nat.add_mod, Nat.mul_mod, hmod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [h3]
    ext ⟨i, hi⟩
    cases i with
    | zero =>
      change decide (a % 2 = 1) = decide (b % 2 = 1)
      rw [hmod2]
    | succ j =>
      have hj := congrFun (ih (T_comp a) (T_comp b) hstep_mod) ⟨j, by omega⟩
      change decide ((T_comp^[j + 1] a) % 2 = 1) = decide ((T_comp^[j + 1] b) % 2 = 1)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact hj

/-- **Pillar 3, Theorem 9 (`theorem_polynomial_gap_implies_no_divergence_and_finitely_many_cycles`).**
Using our repository's zero-axiom effective Rhin–Wu bound `two_log_power_bound_nine_effective`
directly on frozen `Collatz.iter`, even a **polynomial** lower bound `x_min(L) ≥ C * L^11`
(for ANY `C > 0` and all sufficiently large `L`) ALREADY implies BOTH:
1. `NoDivergence` on frozen `Collatz.iter`, AND
2. `FinitelyManyCycles` (`{n | 1 ≤ n ∧ ∃ p ≥ 1, Collatz.iter p n = n}.Finite`) on frozen `Collatz.iter`! -/
theorem theorem_polynomial_gap_implies_no_divergence_and_finitely_many_cycles
    (hPolyGap : ∃ (C : ℝ) (L₀ : ℕ), 0 < C ∧
      ∀ L ≥ L₀, ∀ x ∈ E1_coeff L, 1 ≤ x → C * (L : ℝ) ^ 11 ≤ (x : ℝ)) :
    (¬ ∃ n : ℕ, 1 ≤ n ∧ Filter.Tendsto (fun t => Collatz.iter t n) Filter.atTop Filter.atTop) ∧
    {n : ℕ | 1 ≤ n ∧ ∃ p : ℕ, 1 ≤ p ∧ Collatz.iter p n = n}.Finite := by
  obtain ⟨C, L₀, hC_pos, hgap⟩ := hPolyGap
  -- Core unified lemma: NO integer `m ≥ M₀` can satisfy `∀ t ≥ 1, m ≤ T_comp^[t] m`!
  set L₁ : ℕ := max (max L₀ 2) (Nat.ceil (2048 * Real.exp (3 * 10 ^ 12) / C) + 1)
  set M₀ : ℕ := max 2 (Nat.ceil (2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10) + 1)
  have hno_large : ∀ m : ℕ, M₀ ≤ m → (∀ t : ℕ, 1 ≤ t → m ≤ T_comp^[t] m) → False := by
    intro m hm hstay
    have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
    have hm_odd : m % 2 = 1 := by
      have h1 := hstay 1 le_rfl
      simp only [Function.iterate_one] at h1
      unfold T_comp at h1; by_cases he : m % 2 = 0
      · rw [ite_eq_left he] at h1; omega
      · omega
    -- First show `∃ t ≥ 1, 3 ^ countTrue (terrasVec t m) ≤ 2 ^ t`.
    have hex_drop : ∃ t : ℕ, 1 ≤ t ∧ 3 ^ countTrue (terrasVec t m) ≤ 2 ^ t := by
      by_contra hnone; push Not at hnone
      set L := max (max L₀ 1) (max m (Nat.ceil ((m : ℝ) / C) + 1)) + 1
      have hL1 : 1 ≤ L := by omega
      have hLL0 : L₀ ≤ L := by omega
      have hm_lt_2L : m < 2 ^ L := lt_of_le_of_lt (by omega : m ≤ L) Nat.lt_two_pow_self
      have hm_E1 : terrasVec L m ∈ E1_set L := terrasVec_eq_of_all_gt hL1 fun t ht =>
        hnone t (Finset.mem_Icc.mp ht).1
      have hm_coeff : m ∈ E1_coeff L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_2L, hm_E1⟩
      have hbound := hgap L hLL0 m hm_coeff (by omega)
      have hL_gt : (m : ℝ) / C < (L : ℝ) := by
        have h1 : Nat.ceil ((m : ℝ) / C) + 1 ≤ L := by omega
        have h2 : (Nat.ceil ((m : ℝ) / C) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil ((m : ℝ) / C)]
      have hL_le11 : (L : ℝ) ≤ (L : ℝ) ^ 11 := by
        have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ 11 := pow_le_pow_right₀ hL1R (by decide)
      have hcm : (m : ℝ) < C * (L : ℝ) := (div_lt_iff₀ hC_pos).mp hL_gt |> fun h => by linarith
      have hcm11 : (m : ℝ) < C * (L : ℝ) ^ 11 := lt_of_lt_of_le hcm (mul_le_mul_of_nonneg_left hL_le11 hC_pos.le)
      linarith
    set t := Nat.find hex_drop
    have ⟨ht1, h3le2⟩ : 1 ≤ t ∧ 3 ^ countTrue (terrasVec t m) ≤ 2 ^ t := Nat.find_spec hex_drop
    have ht_min : ∀ s : ℕ, 1 ≤ s → s < t → 2 ^ s < 3 ^ countTrue (terrasVec s m) := by
      intro s hs1 hst
      by_contra hle; push Not at hle
      exact Nat.find_min hex_drop hst ⟨hs1, hle⟩
    have ht2 : 2 ≤ t := by
      by_contra hlt; have ht_eq1 : t = 1 := by omega
      have hc1 : countTrue (terrasVec 1 m) = 1 := by
        have h1 : (Finset.univ.filter (fun j : Fin 1 => terrasVec 1 m j = true)) = {⟨0, by decide⟩} := by
          ext ⟨j, hj⟩; simp [Fin.ext_iff, terrasVec, hm_odd]
        unfold countTrue; rw [h1, Finset.card_singleton]
      have h3le2' : 3 ^ countTrue (terrasVec 1 m) ≤ 2 ^ 1 := by rw [← ht_eq1]; exact h3le2
      rw [hc1] at h3le2'; omega
    set K_t := countTrue (terrasVec t m)
    have hKt_pos : 0 < K_t := by
      unfold K_t countTrue
      exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [terrasVec, hm_odd]⟩⟩
    have hKt_le_t : K_t ≤ t := by
      unfold K_t countTrue; exact le_trans (Finset.card_le_univ _) (by simp)
    -- Prefix bound `2^i ≤ 3^(countTruePrefix (terrasVec t m) i)` for all `i < t`.
    have hpref_ok : ∀ i : Fin t, 2 ^ i.val ≤ 3 ^ countTruePrefix (terrasVec t m) i.val := by
      intro i
      cases hi : i.val with
      | zero => exact Nat.one_le_pow _ _ (by norm_num)
      | succ s =>
        have hcnt_eq : countTruePrefix (terrasVec t m) (s + 1) = countTrue (terrasVec (s + 1) m) := by
          unfold countTruePrefix countTrue
          refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
          · intro j₁ _ j₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro k hk; exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt, (Finset.mem_filter.mp hk).2⟩, Fin.ext rfl⟩
        rw [hcnt_eq]; exact (ht_min (s + 1) (by omega) (by omega)).le
    -- Carry bound `carryTerras (terrasVec t m) < t * 2 ^ t`.
    have hcar_lt : carryTerras (terrasVec t m) < t * 2 ^ t := by
      have hcar_le : 3 * carryTerras (terrasVec t m) ≤ t * 3 ^ K_t := by
        unfold carryTerras; rw [Finset.mul_sum]
        calc ∑ i : Fin t, 3 * (if terrasVec t m i = true then 3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 2 ^ i.val else 0)
            ≤ ∑ _i : Fin t, 3 ^ K_t := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : terrasVec t m i = true
              · rw [ite_eq_left hi]
                have hlt_cnt : countTruePrefix (terrasVec t m) i.val < K_t := by
                  unfold K_t countTruePrefix countTrue
                  refine Finset.card_lt_card ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, ?_⟩
                  intro hsub
                  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin t => terrasVec t m j = true) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                  have := (Finset.mem_filter.mp (hsub hi_mem)).2.1; omega
                calc 3 * (3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 2 ^ i.val)
                    ≤ 3 * (3 ^ (K_t - 1 - countTruePrefix (terrasVec t m) i.val) * 3 ^ countTruePrefix (terrasVec t m) i.val) :=
                      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (hpref_ok i))
                  _ = 3 ^ (1 + (K_t - 1 - countTruePrefix (terrasVec t m) i.val) + countTruePrefix (terrasVec t m) i.val) := by
                      rw [pow_add, pow_add, pow_one]; ring
                  _ = 3 ^ K_t := by congr 1; omega
              · rw [ite_eq_right hi, mul_zero]; exact Nat.zero_le _
          _ = t * 3 ^ K_t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have h1 : 3 * carryTerras (terrasVec t m) ≤ t * 2 ^ t := le_trans hcar_le (Nat.mul_le_mul_left t h3le2)
      have hpos : 0 < t * 2 ^ t := Nat.mul_pos (by omega) (by positivity)
      omega
    -- Apply `terras_affine_identity t m` + `two_log_power_bound_nine_effective t K_t`!
    have hid := terras_affine_identity_w280 t m
    have hgap_nat : (2 ^ t - 3 ^ K_t) * m < t * 2 ^ t := by
      have h1 : 2 ^ t * m ≤ 2 ^ t * T_comp^[t] m := Nat.mul_le_mul_left (2 ^ t) (hstay t ht1)
      have h2 : 2 ^ t * m ≤ 3 ^ K_t * m + carryTerras (terrasVec t m) := by rwa [← hid]
      have h3 : (2 ^ t - 3 ^ K_t) * m + 3 ^ K_t * m = 2 ^ t * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h3le2]
      omega
    have hgap_real : (1 - (3 : ℝ) ^ K_t / (2 : ℝ) ^ t) * (m : ℝ) < (t : ℝ) := by
      have h1 : ((2 : ℝ) ^ t - (3 : ℝ) ^ K_t) * (m : ℝ) < (t : ℝ) * (2 : ℝ) ^ t := by
        have hcast : (((2 ^ t - 3 ^ K_t) * m : ℕ) : ℝ) < ((t * 2 ^ t : ℕ) : ℝ) := by exact_mod_cast hgap_nat
        rw [Nat.cast_mul, Nat.cast_sub h3le2] at hcast
        simpa [Nat.cast_pow] using hcast
      have hdiv := div_lt_div_of_pos_right h1 (show (0 : ℝ) < (2 : ℝ) ^ t by positivity)
      rwa [mul_div_cancel_right₀ _ (by positivity), mul_div_right_comm, sub_div, div_self (by positivity)] at hdiv
    set Δ : ℝ := (t : ℝ) * Real.log 2 - (K_t : ℝ) * Real.log 3
    have hΔ_nn : 0 ≤ Δ := by
      have h32 : (3 : ℝ) ^ K_t ≤ (2 : ℝ) ^ t := by exact_mod_cast h3le2
      have hlog := Real.log_le_log (by positivity) h32
      rw [Real.log_pow, Real.log_pow] at hlog; dsimp only [Δ]; linarith
    set δ : ℝ := 1 / (Real.exp (3 * 10 ^ 12) * (K_t : ℝ) ^ 9)
    have hδ_pos : 0 < δ := by
      have hKt_posR : (0 : ℝ) < (K_t : ℝ) := by exact_mod_cast hKt_pos
      dsimp only [δ]; positivity
    have hδ_le1 : δ ≤ 1 := by
      have hK1 : (1 : ℝ) ≤ (K_t : ℝ) := by exact_mod_cast hKt_pos
      have hKp1 : (1 : ℝ) ≤ (K_t : ℝ) ^ 9 := one_le_pow₀ hK1
      have hexp1 : (1 : ℝ) ≤ Real.exp (3 * 10 ^ 12) := Real.one_le_exp (by norm_num)
      dsimp only [δ]; rw [div_le_one (by positivity)]; nlinarith
    have hΔ_ge_δ : δ ≤ Δ := by
      have hrw := two_log_power_bound_nine_effective t K_t hKt_pos
      rwa [abs_of_nonneg hΔ_nn] at hrw
    have hratio_eq : (3 : ℝ) ^ K_t / (2 : ℝ) ^ t = Real.exp (-Δ) := by
      have h1 : Real.log ((3 : ℝ) ^ K_t / (2 : ℝ) ^ t) = -Δ := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; dsimp only [Δ]; ring
      rw [← h1, Real.exp_log (by positivity)]
    have hexp_le : Real.exp (-Δ) ≤ 1 - δ / 2 := by
      have h1 : Real.exp (-Δ) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have h3 : Real.exp (-δ) ≤ 1 / (1 + δ) := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by linarith) h2
      have h4 : 1 / (1 + δ) ≤ 1 - δ / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hm_lt : (m : ℝ) < 2 * Real.exp (3 * 10 ^ 12) * (t : ℝ) ^ 10 := by
      have h1 : (δ / 2) * (m : ℝ) < (t : ℝ) := by
        rw [hratio_eq] at hgap_real
        have : δ / 2 ≤ 1 - Real.exp (-Δ) := by linarith
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      have h2 : (m : ℝ) < (t : ℝ) / (δ / 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (t : ℝ) / (δ / 2) = 2 * Real.exp (3 * 10 ^ 12) * ((t : ℝ) * (K_t : ℝ) ^ 9) := by
        have hK_pos : (0 : ℝ) < (K_t : ℝ) := by exact_mod_cast hKt_pos
        dsimp only [δ]; field_simp [hK_pos.ne', (Real.exp_pos _).ne']
      have hKt_leR : (K_t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hKt_le_t
      have hprod : (t : ℝ) * (K_t : ℝ) ^ 9 ≤ (t : ℝ) ^ 10 := by
        calc (t : ℝ) * (K_t : ℝ) ^ 9 ≤ (t : ℝ) * (t : ℝ) ^ 9 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hKt_leR 9) (Nat.cast_nonneg _)
          _ = (t : ℝ) ^ 10 := by ring
      calc (m : ℝ) < 2 * Real.exp (3 * 10 ^ 12) * ((t : ℝ) * (K_t : ℝ) ^ 9) := by rwa [← h3]
        _ ≤ 2 * Real.exp (3 * 10 ^ 12) * (t : ℝ) ^ 10 := mul_le_mul_of_nonneg_left hprod (by positivity)
    -- Since `m ≥ M₀ > 2 * exp(3e12) * (L₁ + 2)^10`, we get `L₁ ≤ t - 1`!
    have hL1_le : L₁ ≤ t - 1 := by
      have hm_gt : 2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10 < (m : ℝ) := by
        have h1 : Nat.ceil (2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10) + 1 ≤ m := le_trans (le_max_right _ _) hm
        have h2 : (Nat.ceil (2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10)]
      have hpow_lt : ((L₁ + 2 : ℕ) : ℝ) ^ 10 < (t : ℝ) ^ 10 := by
        have h1 : 2 * Real.exp (3 * 10 ^ 12) * ((L₁ + 2 : ℕ) : ℝ) ^ 10 < 2 * Real.exp (3 * 10 ^ 12) * (t : ℝ) ^ 10 :=
          lt_trans hm_gt hm_lt
        exact (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * Real.exp (3 * 10 ^ 12))).mp h1
      by_contra hlt; push Not at hlt
      have hle : (t : ℝ) ≤ ((L₁ + 2 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ L₁ + 2 by omega)
      have := pow_le_pow_left₀ (Nat.cast_nonneg t) hle 10
      linarith
    -- Contradict `hPolyGap` at `L = t - 1 ≥ L₁ ≥ L₀` using `m' = m % 2^(t - 1) ∈ E1_coeff (t - 1)`!
    set m' := m % 2 ^ (t - 1)
    have hm'_pos : 1 ≤ m' := by
      have h2 : 2 ∣ 2 ^ (t - 1) := dvd_pow_self 2 (by omega)
      have hodd' : m' % 2 = 1 := by dsimp only [m']; rw [Nat.mod_mod_of_dvd m h2]; exact hm_odd
      omega
    have hm'_le : m' ≤ m := Nat.mod_le m _
    have hm'_E1 : terrasVec (t - 1) m' ∈ E1_set (t - 1) := by
      have heq := terrasVec_mod_eq_w280 (t - 1) m' m (by dsimp only [m']; rw [Nat.mod_mod])
      rw [heq]
      exact terrasVec_eq_of_all_gt (by omega) fun s hs =>
        ht_min s (Finset.mem_Icc.mp hs).1 (by have := (Finset.mem_Icc.mp hs).2; omega)
    have hm'_coeff : m' ∈ E1_coeff (t - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hm'_E1⟩
    have hgap_m' : C * ((t - 1 : ℕ) : ℝ) ^ 11 ≤ (m' : ℝ) :=
      hgap (t - 1) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1_le) m' hm'_coeff hm'_pos
    have hm'_leR : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
    have ht_le2 : (t : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 2 * (t - 1) by omega)
    have ht10_le : (t : ℝ) ^ 10 ≤ 1024 * ((t - 1 : ℕ) : ℝ) ^ 10 := by
      calc (t : ℝ) ^ 10 ≤ (2 * ((t - 1 : ℕ) : ℝ)) ^ 10 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le2 10
        _ = 1024 * ((t - 1 : ℕ) : ℝ) ^ 10 := by ring
    have hcontra_lt : C * ((t - 1 : ℕ) : ℝ) ^ 11 < 2048 * Real.exp (3 * 10 ^ 12) * ((t - 1 : ℕ) : ℝ) ^ 10 := by
      calc C * ((t - 1 : ℕ) : ℝ) ^ 11 ≤ (m : ℝ) := hgap_m'.trans hm'_leR
        _ < 2 * Real.exp (3 * 10 ^ 12) * (t : ℝ) ^ 10 := hm_lt
        _ ≤ 2 * Real.exp (3 * 10 ^ 12) * (1024 * ((t - 1 : ℕ) : ℝ) ^ 10) :=
            mul_le_mul_of_nonneg_left ht10_le (by positivity)
        _ = 2048 * Real.exp (3 * 10 ^ 12) * ((t - 1 : ℕ) : ℝ) ^ 10 := by ring
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t - 1 by omega)
    have ht1_ge : 2048 * Real.exp (3 * 10 ^ 12) / C < ((t - 1 : ℕ) : ℝ) := by
      have h1 : Nat.ceil (2048 * Real.exp (3 * 10 ^ 12) / C) + 1 ≤ t - 1 := le_trans (le_max_right _ _) hL1_le
      have h2 : (Nat.ceil (2048 * Real.exp (3 * 10 ^ 12) / C) : ℝ) + 1 ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2048 * Real.exp (3 * 10 ^ 12) / C)]
    have hcontra_ge : 2048 * Real.exp (3 * 10 ^ 12) * ((t - 1 : ℕ) : ℝ) ^ 10 < C * ((t - 1 : ℕ) : ℝ) ^ 11 := by
      have h1 : 2048 * Real.exp (3 * 10 ^ 12) < C * ((t - 1 : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hC_pos).mp ht1_ge; linarith
      have h2 := mul_lt_mul_of_pos_right h1 (pow_pos ht1_pos 10)
      calc 2048 * Real.exp (3 * 10 ^ 12) * ((t - 1 : ℕ) : ℝ) ^ 10
          < (C * ((t - 1 : ℕ) : ℝ)) * ((t - 1 : ℕ) : ℝ) ^ 10 := h2
        _ = C * ((t - 1 : ℕ) : ℝ) ^ 11 := by ring
    linarith
  -- Deduce BOTH `NoDivergence` AND `FinitelyManyCycles` from `hno_large`!
  refine ⟨?_, ?_⟩
  · -- Part 1: `NoDivergence` on frozen `Collatz.iter`.
    rintro ⟨n, _, hdiv⟩
    have hdiv_T : Filter.Tendsto (fun t => T_comp^[t] n) Filter.atTop Filter.atTop :=
      (hdiv.comp (embedIdxW280_strictMono n).tendsto_atTop).congr (fun t => collatz_iter_embedIdxW280 n t)
    obtain ⟨t_start, ht_start⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hdiv_T M₀)
    have hS_ne : ∃ v : ℕ, ∃ t ≥ t_start, T_comp^[t] n = v := ⟨T_comp^[t_start] n, t_start, le_rfl, rfl⟩
    set m := Nat.find hS_ne
    obtain ⟨t₀, ht0_ge, ht0_eq⟩ : ∃ t ≥ t_start, T_comp^[t] n = m := Nat.find_spec hS_ne
    have hm_min : ∀ t ≥ t_start, m ≤ T_comp^[t] n := fun t ht => Nat.find_min' hS_ne ⟨t, ht, rfl⟩
    have hm_ge : M₀ ≤ m := by rw [← ht0_eq]; exact ht_start t₀ ht0_ge
    exact hno_large m hm_ge fun t _ => by
      conv_rhs => rw [← ht0_eq, ← Function.iterate_add_apply]
      exact hm_min (t + t₀) (by omega)
  · -- Part 2: `FinitelyManyCycles` on frozen `Collatz.iter`!
    let OrbitFinset (m : ℕ) : Finset ℕ :=
      if h : ∃ p : ℕ, 1 ≤ p ∧ Collatz.iter p m = m then
        (Finset.range (Nat.find h)).image (fun k => Collatz.iter k m)
      else ∅
    refine Set.Finite.subset ((Finset.range M₀).biUnion OrbitFinset).finite_toSet ?_
    intro n hn
    rcases hn with ⟨hn1, p, hp1, hper⟩
    let S : Finset ℕ := (Finset.range p).image (fun k => Collatz.iter k n)
    have hS_ne : S.Nonempty := ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp1, rfl⟩⟩
    set m := S.min' hS_ne
    have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    rcases Finset.mem_image.mp hm_mem with ⟨t₀, ht₀_lt, ht₀_eq⟩
    rw [Finset.mem_range] at ht₀_lt
    have hm_per : ∃ q : ℕ, 1 ≤ q ∧ Collatz.iter q m = m :=
      ⟨p, hp1, by rw [← ht₀_eq, ← collatz_iter_add_w280, add_comm, collatz_iter_add_w280, hper]⟩
    have hm_min_iter : ∀ k : ℕ, m ≤ Collatz.iter k m := by
      intro k
      have hk : Collatz.iter k m = Collatz.iter ((t₀ + k) % p) n := by
        rw [← ht₀_eq, ← collatz_iter_add_w280, collatz_iter_mod_period hp1 hper]
      rw [hk]
      exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨(t₀ + k) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp1), rfl⟩)
    have hm_lt_M0 : m < M₀ := by
      by_contra hge; push Not at hge
      exact hno_large m hge fun t _ => by
        rw [← collatz_iter_embedIdxW280 m t]; exact hm_min_iter _
    have hn_from_m : Collatz.iter (p - t₀) m = n := by
      rw [← ht₀_eq, ← collatz_iter_add_w280, show t₀ + (p - t₀) = p by omega, hper]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨m, Finset.mem_range.mpr hm_lt_M0, ?_⟩
    dsimp only [OrbitFinset]
    rw [dite_eq_left hm_per]
    set q := Nat.find hm_per
    have ⟨hq1, hq_per⟩ := Nat.find_spec hm_per
    refine Finset.mem_image.mpr ⟨(p - t₀) % q, Finset.mem_range.mpr (Nat.mod_lt _ hq1), ?_⟩
    rw [← collatz_iter_mod_period hq1 hq_per, hn_from_m]

/-- Explicit strictly increasing divergent orbit for the sparse positive-offset barrier (`d ∈ {1, 7}`). -/
def steerOrbit : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      let x := steerOrbit k
      if x % 4 = 3 then (3 * x + 1) / 2 else (3 * x + 7) / 2

/-- Sparse positive offset `d(x) ∈ {1, 7}` (`d(x) ≡ 1 [MOD 6]`), equal to `1` outside the steered orbit. -/
noncomputable def steerOffset (x : ℕ) : ℕ :=
  if (∃ k, steerOrbit k = x) ∧ x % 4 = 1 then 7 else 1

/-- Sparse positive-offset Collatz map `T_d(x) = (3x + d(x))/2` (odd), `x/2` (even). -/
noncomputable def steerMap (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + steerOffset x) / 2

/-- Constant odd `3x + b` compressed map on `ℤ`. -/
def T_const_b (b : ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + b) / 2

private theorem steerOrbit_odd_and_step (k : ℕ) :
    steerOrbit k % 2 = 1 ∧ 3 * steerOrbit k < 2 * steerOrbit (k + 1) := by
  have hodd : ∀ j, steerOrbit j % 2 = 1 := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      simp only [steerOrbit]
      split_ifs with h <;> omega
  refine ⟨hodd k, ?_⟩
  have hk := hodd k
  simp only [steerOrbit]
  split_ifs with h <;> omega

private theorem steerOrbit_geom_lb (k : ℕ) :
    ((3 : ℝ) / 2) ^ k ≤ (steerOrbit k : ℝ) := by
  induction k with
  | zero => simp [steerOrbit]
  | succ k ih =>
    have hstep := (steerOrbit_odd_and_step k).2
    have hstepR : (3 : ℝ) * (steerOrbit k : ℝ) ≤ 2 * (steerOrbit (k + 1) : ℝ) := by exact_mod_cast hstep.le
    rw [pow_succ']
    linarith [mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 3 / 2 by norm_num)]

private theorem steerMap_iter_one (k : ℕ) : steerMap^[k] 1 = steerOrbit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hodd := (steerOrbit_odd_and_step k).1
    have hne : steerOrbit k % 2 ≠ 0 := by omega
    have hmap : steerMap (steerOrbit k) = (3 * steerOrbit k + steerOffset (steerOrbit k)) / 2 := by
      unfold steerMap; exact ite_eq_right hne
    rw [hmap]
    change (3 * steerOrbit k + steerOffset (steerOrbit k)) / 2 =
      if steerOrbit k % 4 = 3 then (3 * steerOrbit k + 1) / 2 else (3 * steerOrbit k + 7) / 2
    by_cases h4 : steerOrbit k % 4 = 3
    · have hne1 : ¬ ((∃ j, steerOrbit j = steerOrbit k) ∧ steerOrbit k % 4 = 1) := by omega
      have hoff : steerOffset (steerOrbit k) = 1 := by unfold steerOffset; exact ite_eq_right hne1
      rw [hoff, ite_eq_left h4]
    · have h1 : steerOrbit k % 4 = 1 := by omega
      have hex : (∃ j, steerOrbit j = steerOrbit k) ∧ steerOrbit k % 4 = 1 := ⟨⟨k, rfl⟩, h1⟩
      have hoff : steerOffset (steerOrbit k) = 7 := by unfold steerOffset; exact ite_eq_left hex
      rw [hoff, ite_eq_right h4]

/-- **Pillar 3, Theorem 10 (`theorem_sparse_positive_offset_divergence_barrier`).**
1. **Sparse-Positive-Offset Divergence Barrier (`Wave 278C Theorem 2.1`):** `steerMap` has positive
   offsets `d(x) ∈ {1, 7}` (`d(x) ≡ 1 [MOD 6]`), agrees with `3x + 1` outside at most
   `⌊log X / log(3/2)⌋ + 1` integers up to `X`, yet has the strictly increasing divergent orbit
   `steerMap^[k] 1 ≥ (3/2)^k → +∞`!
2. **Constant-`b` Modular-Trap Impossibility (`Wave 278C Theorem 3.1`):** By sharp contrast,
   for EVERY constant odd `b : ℤ` and EVERY `m ≥ 1`, `T_const_b b` has ZERO nonempty proper
   forward-invariant subsets on `ZMod (2^m)` (every nonempty forward-invariant subset is `Finset.univ`)! -/
theorem theorem_sparse_positive_offset_divergence_barrier :
    (∀ x : ℕ, (steerOffset x = 1 ∨ steerOffset x = 7) ∧ steerOffset x % 6 = 1) ∧
    (∀ k : ℕ, ((3 : ℝ) / 2) ^ k ≤ ((steerMap^[k] 1 : ℕ) : ℝ)) ∧
    Filter.Tendsto (fun k => steerMap^[k] 1) Filter.atTop Filter.atTop ∧
    (∀ X : ℕ, 1 ≤ X →
      ((Finset.Icc 1 X).filter (fun x => steerOffset x ≠ 1)).card ≤
        Nat.floor (Real.log (X : ℝ) / Real.log (3 / 2)) + 1) ∧
    (∀ (b : ℤ), b % 2 = 1 → ∀ (m : ℕ), 1 ≤ m →
      ∀ (S : Finset (ZMod (2 ^ m))), S.Nonempty →
        (∀ x : ℤ, (x : ZMod (2 ^ m)) ∈ S → (T_const_b b x : ZMod (2 ^ m)) ∈ S) →
        S = Finset.univ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; unfold steerOffset; split_ifs <;> omega
  · intro k; rw [steerMap_iter_one]; exact steerOrbit_geom_lb k
  · rw [Filter.tendsto_atTop_atTop]
    intro B
    have hlim : Filter.Tendsto (fun k : ℕ => ((3 : ℝ) / 2) ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (B : ℝ))
    refine ⟨N, fun k hk => ?_⟩
    have h1 : (B : ℝ) ≤ ((steerMap^[k] 1 : ℕ) : ℝ) := (hN k hk).trans (by rw [steerMap_iter_one]; exact steerOrbit_geom_lb k)
    exact_mod_cast h1
  · intro X hX1
    set K := Nat.floor (Real.log (X : ℝ) / Real.log (3 / 2)) + 1
    have hsub : (Finset.Icc 1 X).filter (fun x => steerOffset x ≠ 1) ⊆ (Finset.range K).image steerOrbit := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, hxne⟩
      have hx_le : x ≤ X := (Finset.mem_Icc.mp hxI).2
      have hex : ∃ k, steerOrbit k = x := by
        unfold steerOffset at hxne
        split_ifs at hxne with h
        · exact h.1
        · exact False.elim (hxne rfl)
      rcases hex with ⟨k, rfl⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      have hpow : ((3 : ℝ) / 2) ^ k ≤ (X : ℝ) := (steerOrbit_geom_lb k).trans (by exact_mod_cast hx_le)
      have hlog32 : 0 < Real.log ((3 : ℝ) / 2) := Real.log_pos (by norm_num)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hk_le : (k : ℝ) ≤ Real.log (X : ℝ) / Real.log ((3 : ℝ) / 2) := (le_div_iff₀ hlog32).mpr hlog
      have hk_fl : k ≤ Nat.floor (Real.log (X : ℝ) / Real.log ((3 : ℝ) / 2)) := Nat.le_floor hk_le
      dsimp only [K]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  · intro b hb_odd m _hm S hS_ne hS_inv
    have hiter_inv : ∀ (n : ℕ) (x : ℤ), (x : ZMod (2 ^ m)) ∈ S → ((T_const_b b)^[n] x : ZMod (2 ^ m)) ∈ S := by
      intro n
      induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        exact hS_inv _ (ih x hx)
    rcases hS_ne with ⟨r₀, hr₀⟩
    ext r
    simp only [Finset.mem_univ, iff_true]
    set x₀ : ℤ := (r₀.val : ℤ)
    have hx₀_eq : (x₀ : ZMod (2 ^ m)) = r₀ := by
      dsimp only [x₀]; norm_cast; exact ZMod.natCast_zmod_val r₀
    have hK_const : ∃ K : ℕ, ∀ t : ℤ, (T_const_b b)^[m] (x₀ + t * 2 ^ m) = (T_const_b b)^[m] x₀ + (3 : ℤ) ^ K * t := by
      have hind : ∀ (n : ℕ) (z : ℤ), ∃ K : ℕ, ∀ t : ℤ,
          (T_const_b b)^[n] (z + t * 2 ^ n) = (T_const_b b)^[n] z + (3 : ℤ) ^ K * t := by
        intro n
        induction n with
        | zero => intro z; exact ⟨0, fun t => by simp⟩
        | succ n ih =>
          intro z
          by_cases hz : z % 2 = 0
          · rcases ih (z / 2) with ⟨K, hK⟩
            refine ⟨K, fun t => ?_⟩
            have h2p : t * (2 : ℤ) ^ (n + 1) = 2 * (t * (2 : ℤ) ^ n) := by rw [pow_succ]; ring
            have hz' : (z + t * 2 ^ (n + 1)) % 2 = 0 := by rw [h2p]; omega
            have hdiv : (z + t * 2 ^ (n + 1)) / 2 = z / 2 + t * 2 ^ n := by rw [h2p]; omega
            have hstep1 : T_const_b b (z + t * 2 ^ (n + 1)) = z / 2 + t * 2 ^ n := by
              unfold T_const_b; rw [ite_eq_left hz', hdiv]
            have hstep2 : T_const_b b z = z / 2 := by unfold T_const_b; exact ite_eq_left hz
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep1, hstep2]
            exact hK t
          · rcases ih ((3 * z + b) / 2) with ⟨K, hK⟩
            refine ⟨K + 1, fun t => ?_⟩
            have h2p : t * (2 : ℤ) ^ (n + 1) = 2 * (t * (2 : ℤ) ^ n) := by rw [pow_succ]; ring
            have hz' : (z + t * 2 ^ (n + 1)) % 2 ≠ 0 := by rw [h2p]; omega
            have hdiv : (3 * (z + t * 2 ^ (n + 1)) + b) / 2 = (3 * z + b) / 2 + (3 * t) * 2 ^ n := by
              have h3z : (3 * z + b) % 2 = 0 := by omega
              have hrew : 3 * (z + t * 2 ^ (n + 1)) + b = (3 * z + b) + 2 * (3 * t * 2 ^ n) := by rw [h2p]; ring
              rw [hrew]; omega
            have hstep1 : T_const_b b (z + t * 2 ^ (n + 1)) = (3 * z + b) / 2 + (3 * t) * 2 ^ n := by
              unfold T_const_b; rw [ite_eq_right hz', hdiv]
            have hstep2 : T_const_b b z = (3 * z + b) / 2 := by unfold T_const_b; exact ite_eq_right hz
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep1, hstep2, hK (3 * t), pow_succ]; ring
      exact hind m x₀
    rcases hK_const with ⟨K, hK⟩
    have hcop : Nat.Coprime (3 ^ K) (2 ^ m) := ((by decide : Nat.Coprime 3 2).pow_left K).pow_right m
    have hunit : IsUnit ((3 ^ K : ℕ) : ZMod (2 ^ m)) := (ZMod.isUnit_iff_coprime (3 ^ K) (2 ^ m)).mpr hcop
    set u_z : ZMod (2 ^ m) := ((3 ^ K : ℕ) : ZMod (2 ^ m))⁻¹ * (r - ((T_const_b b)^[m] x₀ : ZMod (2 ^ m)))
    set t : ℤ := (u_z.val : ℤ)
    have ht_cast : (t : ZMod (2 ^ m)) = u_z := by
      dsimp only [t]; norm_cast; exact ZMod.natCast_zmod_val u_z
    have hmem_start : ((x₀ + t * 2 ^ m : ℤ) : ZMod (2 ^ m)) ∈ S := by
      have hcast : ((x₀ + t * 2 ^ m : ℤ) : ZMod (2 ^ m)) = r₀ := by
        push_cast
        have h2m0 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
          rw [show (2 : ZMod (2 ^ m)) = ((2 : ℕ) : ZMod (2 ^ m)) by rfl, ← Nat.cast_pow, ZMod.natCast_self]
        rw [h2m0, mul_zero, add_zero, hx₀_eq]
      rwa [hcast]
    have hmem_end := hiter_inv m (x₀ + t * 2 ^ m) hmem_start
    have hend_eq : (((T_const_b b)^[m] (x₀ + t * 2 ^ m) : ℤ) : ZMod (2 ^ m)) = r := by
      rw [hK t]
      push_cast
      rw [ht_cast]
      have h3inv : (3 : ZMod (2 ^ m)) ^ K * ((3 ^ K : ℕ) : ZMod (2 ^ m))⁻¹ = 1 := by
        have hmul := ZMod.mul_inv_of_unit ((3 ^ K : ℕ) : ZMod (2 ^ m)) hunit
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hmul
      dsimp only [u_z]
      rw [← mul_assoc, h3inv, one_mul, add_sub_cancel]
    rwa [hend_eq] at hmem_end

end Pillar3ComplementaryFMEAndBarriers

end Collatz.Wave280

/-! ============================================================================================
## EOF AXIOM AUDIT (ALL 10 PUBLIC THEOREMS — STRICTLY STANDARD AXIOMS ONLY)
============================================================================================ -/

#print axioms Collatz.Wave280.theorem_zero_loss_nonuniform_krasikov_integral_soundness
#print axioms Collatz.Wave280.theorem_unconditional_super_power_law_basin_one_on_frozen_iter
#print axioms Collatz.Wave280.theorem_uniform_krasikov_o_X_over_log_X_ceiling
#print axioms Collatz.Wave280.theorem_pointwise_2k_fiber_parseval_and_subgaussian_mgf
#print axioms Collatz.Wave280.theorem_sol_unconditional_exp_supermartingale_hb1
#print axioms Collatz.Wave280.theorem_sol_unconditional_2_3_pow_d_residue_decay
#print axioms Collatz.Wave280.theorem_sol_output_clip_loewner_diag_and_band_closure
#print axioms Collatz.Wave280.theorem_universal_complementary_identity_and_y0_exact
#print axioms Collatz.Wave280.theorem_polynomial_gap_implies_no_divergence_and_finitely_many_cycles
#print axioms Collatz.Wave280.theorem_sparse_positive_offset_divergence_barrier
