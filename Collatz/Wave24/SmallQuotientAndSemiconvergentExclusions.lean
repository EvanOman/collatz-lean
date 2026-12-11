import Collatz.Wave20.ConvergentSwapAndDensityObstruction

/-!
# Wave 24A — Breaking the `K(v)` Residue Wall via Stern–Brocot Modular Descent & Eliahou Semiconvergent Linear-Density Cycle Exclusions

Wave 23A (`Collatz.Wave23.TwoWindowAndDiscrepancyExclusions`) pushed single-residue `0 < |R| < D`
cycle exclusions to their exact sharp ceiling `K(X) + K(Y) < K(v)` (`wave23a_residue_bound_wall`),
reaching `58.2%` at `q_13`, `56.8%` at `q_19`, and `94.0%` at `q_21`, while remaining below `50%`
whenever `K(v) < K(u)` (e.g. `47.6%` at `q_23` and `31.2%` at `q_17 + 2 · v_17`) and covering
only single straddling pairs.

This module smashes the linear `K(v)` wall via **Small-Quotient Stern–Brocot Modular Descent**
and extends linear-density exclusions across the **Eliahou–Hercher semiconvergent corridor** and
**composite multiples `g · (u ++ v)`**:

1. **Reduced `redSix`, mod-8 quotient obstruction, and symmetric `v`-form identity.**
   Dividing `redB u [] X X'` by `6` gives
   `redSix u X X' = 3^(K(X) + K(u) - 1) + 8 · D(u) · (flatDefectWeight X' - flatDefectWeight X)`
   (`redB_eq_six_mul_redSix`, `prefix_redSix_dvd`). Whenever `redSix = q · D` with `3 ≤ S`,
   2-adic reduction forces `q % 8 = 5 ∨ q % 8 = 7` (`redSix_quotient_mod_eight`). We also establish
   the exact symmetric `v`-form determinant
   `defectZ (u ++ v) · D(v) - defectZ v · D(u ++ v) = -2^(S(v) - 2) · 3^K`
   (`standardFlatPair_det_v_exact`).

2. **Generalized Stern–Brocot Modular Descent (`SBState`) — smashing `K(v)` down to `O(log² K)`.**
   Writing `d · redSix = q · D(u ++ v)` yields the modular invariant `SBState u v isL M Meff d C`:
   * `isL = true`:  `D(u) ∣ (q · 3^a · D(v) - s · d · 3^b)` and `|q| · 3^Meff ≤ C · 3^K(u)`,
   * `isL = false`: `D(v) ∣ (q · 3^a · D(u) - s · d · 3^b)` and `|q| · 3^Meff ≤ C · 3^K(v)`,
   where `b - a = K(u) + K(v) - M - 1` and `a = 0 ∨ b = 0`.
   Descending the Stern–Brocot tree along `sbBuild p u₀ v₀`:
   * Same-direction peels (`.left` in mode `L`, `.right` in mode `R`) preserve `q` and `C` with
     **zero growth** (`sbState_peel_left_same`, `sbState_peel_right_same`), regardless of partial
     quotient size.
   * Direction flips (`L ↔ R`, occurring only at continued-fraction boundaries) multiply `C + d` by
     the universal two-sided Padé gap factor `K(mod)^9 + 1` (`two_sided_gap_bound`,
     `sbState_flip_L_to_R`, `sbState_flip_R_to_L`).
   * At any anchor `(u₀, v₀)` with `d < |D(mul₀)|`, either `a = 0` (`G · (C + d) · 3^K(mul₀) < 3^Meff`)
     or `a > 0` (`G · (C · 3^(M - Meff + 1) + d) < 3^K(mod₀)`) forces `D(mul₀) ∣ d · 3^b`,
     contradicting `d < |D(mul₀)|` (`sbState_contradiction_a0`, `sbState_contradiction_apos`).
   * **Unified `TightBounds` propagation (`tightBounds_of_top`, `tightBounds_step_left`,
     `tightBounds_step_right`):** `3^K < 2^S ≤ 2 · 3^K` at the top pair alone implies
     `|D(u')| ≤ 3^K(u')` and `|D(v')| ≤ 3^K(v')` at every ancestor node, covering BOTH straddling
     convergents/semiconvergents AND non-straddling positive-cone Eliahou semiconvergents
     `a · q_{2n+1} + b · q_{2n-1}` in a single theorem (`sb_descent_bounded_disc_no_dcycle`,
     `sb_descent_flat_no_cycle`).

3. **Composite-multiple `g · (u ++ v)` (`g ≥ 2`) geometric-quotient exclusions.**
   For any `g ≥ 2`, `D(w₀^g) = D(w₀) · geomPow (2^S₀) (3^K₀) g` with `gcd(geomPow, 6) = 1`.
   Since every non-identity block flip strictly decreases `flatDefectWeight`
   (`blockFlipSet_strictly_decreases_weight`), every prefix `B = 1` block-flip rewrite up to
   `(g - 1) · K₀ - ⌈log₃ K₀⌉` (`(g - 1) / g` of the entire word) carries no Collatz cycle
   (`composite_multiple_block_flip_large`).

4. **Certified Tests 8–10, Eliahou–Hercher `< q_23` signature, frozen `Collatz.iter`, and Honest Wall.**
   * `B = 1` past-`K(v)` exclusions reach **`99.62%`** at `q_13` (`≥ 2^32,252`), **`99.991%`** at
     `q_15` (`≥ 2^1,831,844`), **`99.9995%`** at `q_19` (`≥ 2^67,557,339`), **`99.99997%`** at
     `q_21` (`≥ 2^1,119,264,795`), **`99.999996%`** at Eliahou–Hercher's unique `< q_23` signature
     `q_21 + q_22 = (72,057,431,991, 114,208,327,604)` (`≥ 2^12,244,358,792` words), and
     **`99.999998%`** at `q_23` (`≥ 2^23,369,452,784` words, where Wave 23A was `< 50%`), plus
     semiconvergents `q_13 + q_11`, `2·q_13 + q_11`, `q_17 + 2·v_17`, unrestricted flat `93%–95%`
     windows past `K(v)`, and composite multiples up to `55 · q_21` (`≥ 2^60,440,319,284` words).
   * `wave24a_honest_wall` proves that `M = 0` (100% whole-word) can never satisfy the descent
     stopping inequality and that stopping at `|D(mul₀)| = 1` is algebraically solvable.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord countOneOne countTwoOne flatDefectWeight
  flat_defect_pos_sum cutDenZ flat_signature_bijection)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave17.GlobalSixPertAndStripSwaps
open Collatz.Wave20.ConvergentSwapAndDensityObstruction

/-! ## Section 0: Elementary Helpers, Two-Sided Padé Gap, and `TightBounds` Propagation -/

section Helpers

private theorem sp_counts' {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

private theorem sp_flat' {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : FlatWord u ∧ FlatWord v := by
  induction h with
  | base =>
    exact ⟨fun c hc => Or.inl (List.mem_singleton.mp hc),
      fun c hc => Or.inr (List.mem_singleton.mp hc)⟩
  | left _ ih => exact ⟨ih.1, Collatz.Wave15D.flat_append_iff.mpr ih⟩
  | right _ ih => exact ⟨Collatz.Wave15D.flat_append_iff.mpr ih, ih.2⟩

private theorem cutDenZ_coprime_smooth_w24 {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (i j : ℕ) : IsCoprime (cutDenZ w) (2 ^ i * 3 ^ j) := by
  unfold cutDenZ
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h2 : IsCoprime ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) 2 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    have e : (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w =
        -(3 ^ circuitOdds w) + 2 * 2 ^ s := by rw [hs, pow_succ]; ring
    rw [e]
    exact ((h23.pow_left (m := circuitOdds w)).neg_left).add_mul_left_left _
  have h3 : IsCoprime ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) 3 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have e : (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w =
        2 ^ circuitSteps w + 3 * (-(3 ^ k)) := by rw [hk, pow_succ]; ring
    rw [e]
    exact (h23.symm.pow_left (m := circuitSteps w)).add_mul_left_left _
  exact (h2.pow_right).mul_right (h3.pow_right)

private theorem cutDenZ_coprime_three_pow {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (j : ℕ) : IsCoprime (cutDenZ w) ((3 : ℤ) ^ j) := by
  simpa using cutDenZ_coprime_smooth_w24 hK hS 0 j

private theorem cycle_dvd_defectZ_w24 {x : ℕ} {w : List Circuit} (hp : CircuitPath x w x)
    (hne : w ≠ []) : cutDenZ w ∣ defectZ w ∧ 0 < cutDenZ w := by
  have hlt := closed_path_sign hp hne
  have h := cycle_defect hp hne
  have hc : (cutDen w : ℤ) = cutDenZ w := by
    unfold cutDen cutDenZ
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  rw [hc] at h
  refine ⟨⟨_, h.symm⟩, ?_⟩
  unfold cutDenZ
  have : (3 : ℤ) ^ circuitOdds w < 2 ^ circuitSteps w := by exact_mod_cast hlt
  linarith

private theorem dcycle_dvd_defectZ_w24 {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w ∣ (d : ℤ) * defectZ w := by
  have h := dpath_cycle_identity hp
  refine ⟨(x : ℤ) - d, ?_⟩
  unfold defectZ cutDenZ
  linear_combination (-1 : ℤ) * h

private theorem abs_le_of_dvd_ne_zero_w24 {g m : ℤ} (h : g ∣ m) (hm : m ≠ 0) : |g| ≤ |m| :=
  Int.le_of_dvd (abs_pos.mpr hm) ((abs_dvd_abs g m).mpr h)

private theorem log23_enclosure_30_w24 :
    (693147180559945309417232121458 : ℝ) ≤ (10 : ℝ) ^ 30 * Real.log 2 ∧
    (10 : ℝ) ^ 30 * Real.log 2 ≤ (693147180559945309417232121459 : ℝ) ∧
    (1098612288668109691395245236922 : ℝ) ≤ (10 : ℝ) ^ 30 * Real.log 3 ∧
    (10 : ℝ) ^ 30 * Real.log 3 ≤ (1098612288668109691395245236923 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 33 39 29
  have c1 : 693147180559945309417232121458000 ≤ log2Lo 33 39 29 := by decide +kernel
  have c2 : log2Hi 33 39 29 ≤ 693147180559945309417232121459000 := by decide +kernel
  have c3 : 1098612288668109691395245236922000 ≤ log3Lo 33 39 29 := by decide +kernel
  have c4 : log3Hi 33 39 29 ≤ 1098612288668109691395245236923000 := by decide +kernel
  have r1 : (693147180559945309417232121458000 : ℝ) ≤ log2Lo 33 39 29 := by exact_mod_cast c1
  have r2 : (log2Hi 33 39 29 : ℝ) ≤ 693147180559945309417232121459000 := by exact_mod_cast c2
  have r3 : (1098612288668109691395245236922000 : ℝ) ≤ log3Lo 33 39 29 := by exact_mod_cast c3
  have r4 : (log3Hi 33 39 29 : ℝ) ≤ 1098612288668109691395245236923000 := by exact_mod_cast c4
  have h10 : (10 : ℝ) ^ 33 = 1000 * (10 : ℝ) ^ 30 := by norm_num
  rw [h10] at h2lo h2hi h3lo h3hi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem sign_pos_of_enclosure_w24 {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30_w24
  have hR : (K : ℝ) * 1098612288668109691395245236923 <
      S * 693147180559945309417232121458 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h3hi (Nat.cast_nonneg (α := ℝ) K)
  have h2 := mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg (α := ℝ) S)
  have h3 : (10 : ℝ) ^ 30 * ((K : ℝ) * Real.log 3) < (10 : ℝ) ^ 30 * (S * Real.log 2) := by
    linarith
  have h4 : (K : ℝ) * Real.log 3 < S * Real.log 2 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
    rw [Real.log_pow, Real.log_pow]; exact h4
  have h6 : (3 : ℝ) ^ K < (2 : ℝ) ^ S :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem two_pow_lt_two_mul_three_pow_of_enclosure_w24 {S K : ℕ} (hS : 1 ≤ S)
    (h : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 2 * 3 ^ K := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30_w24
  have hR : ((S - 1 : ℕ) : ℝ) * 693147180559945309417232121459 <
      K * 1098612288668109691395245236922 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (α := ℝ) (S - 1))
  have h2 := mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg (α := ℝ) K)
  have h3 : (10 : ℝ) ^ 30 * (((S - 1 : ℕ) : ℝ) * Real.log 2) <
      (10 : ℝ) ^ 30 * (K * Real.log 3) := by linarith
  have h4 : ((S - 1 : ℕ) : ℝ) * Real.log 2 < K * Real.log 3 :=
    lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((2 : ℝ) ^ (S - 1)) < Real.log ((3 : ℝ) ^ K) := by
    rw [Real.log_pow, Real.log_pow]; exact h4
  have h6 : (2 : ℝ) ^ (S - 1) < (3 : ℝ) ^ K :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  have h7 : 2 ^ (S - 1) < 3 ^ K := by exact_mod_cast h6
  have h8 : 2 ^ S = 2 * 2 ^ (S - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']
  omega

/-- **Universal two-sided Padé gap bound.** For every `S ≥ 1` and `K ≥ 2` (either sign of
`2^S - 3^K`), `3^K ≤ (K^9 + 1) · |2^S - 3^K|`. -/
theorem two_sided_gap_bound {S K : ℕ} (hS : 1 ≤ S) (hK : 2 ≤ K) :
    (3 : ℤ) ^ K ≤ ((K : ℤ) ^ 9 + 1) * |(2 : ℤ) ^ S - 3 ^ K| := by
  have hne : 2 ^ S ≠ 3 ^ K := by
    intro heq
    have h2 : 2 ^ S % 2 = 0 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
      rw [pow_succ]; omega
    have h3 : 3 ^ K % 2 = 1 := by
      clear heq h2 hK
      induction K with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Negative sign: `2^S < 3^K`
    have hltR : (2 : ℝ) ^ S < (3 : ℝ) ^ K := by exact_mod_cast hlt
    have hlog : (S : ℝ) * Real.log 2 < (K : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow, Real.log_pow] at h
    have hexp : Real.exp ((K : ℝ) * Real.log 3 - S * Real.log 2) = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hT := two_log_power_bound_nine_of_two_le S K hK
    rw [abs_of_neg (by linarith)] at hT
    have hadd := Real.add_one_le_exp ((K : ℝ) * Real.log 3 - S * Real.log 2)
    rw [hexp] at hadd
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hK9 : (0 : ℝ) < (K : ℝ) ^ 9 := by
      have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    have h1 : (1 + 1 / (K : ℝ) ^ 9) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ K := by
      rw [← le_div_iff₀ h2pos]; linarith
    have e : (K : ℝ) ^ 9 * (1 + 1 / (K : ℝ) ^ 9) = (K : ℝ) ^ 9 + 1 := by field_simp
    have h2 : ((K : ℝ) ^ 9 + 1) * (2 : ℝ) ^ S ≤ (K : ℝ) ^ 9 * (3 : ℝ) ^ K := by
      calc ((K : ℝ) ^ 9 + 1) * (2 : ℝ) ^ S
          = (K : ℝ) ^ 9 * ((1 + 1 / (K : ℝ) ^ 9) * (2 : ℝ) ^ S) := by rw [← mul_assoc, e]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK9.le
    have hR : (3 : ℝ) ^ K ≤ ((K : ℝ) ^ 9 + 1) * ((3 : ℝ) ^ K - (2 : ℝ) ^ S) := by
      have e2 : ((K : ℝ) ^ 9 + 1) * ((3 : ℝ) ^ K - (2 : ℝ) ^ S) =
          (K : ℝ) ^ 9 * (3 : ℝ) ^ K - ((K : ℝ) ^ 9 + 1) * (2 : ℝ) ^ S + (3 : ℝ) ^ K := by ring
      rw [e2]; linarith
    have hZ : (3 : ℤ) ^ K ≤ ((K : ℤ) ^ 9 + 1) * ((3 : ℤ) ^ K - 2 ^ S) := by exact_mod_cast hR
    have habs : |(2 : ℤ) ^ S - 3 ^ K| = (3 : ℤ) ^ K - 2 ^ S := by
      have hneg : (2 : ℤ) ^ S - 3 ^ K < 0 := by
        have hltZ : (2 : ℤ) ^ S < 3 ^ K := by exact_mod_cast hlt
        linarith
      rw [abs_of_neg hneg]; ring
    rwa [habs]
  · -- Positive sign: `3^K < 2^S`
    have hp := pos_sign_gap_bound hK hgt
    have habs : |(2 : ℤ) ^ S - 3 ^ K| = (2 : ℤ) ^ S - 3 ^ K := by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ S - 3 ^ K := by
        have hgtZ : (3 : ℤ) ^ K < 2 ^ S := by exact_mod_cast hgt
        linarith
      exact abs_of_pos hpos
    rw [habs]
    have hltZ : (3 : ℤ) ^ K < 2 ^ S := by exact_mod_cast hgt
    linarith

/-- Exact denominator append identity (left factor isolated):
`D(u ++ v) = D(u) · 2^S(v) + 3^K(u) · D(v)`. -/
theorem cutDenZ_append_L (u v : List Circuit) :
    cutDenZ (u ++ v) = cutDenZ u * (2 : ℤ) ^ circuitSteps v +
      (3 : ℤ) ^ circuitOdds u * cutDenZ v := by
  unfold cutDenZ
  rw [steps_append, odds_append, pow_add, pow_add]
  ring

/-- Exact denominator append identity (right factor isolated):
`D(u ++ v) = D(v) · 2^S(u) + 3^K(v) · D(u)`. -/
theorem cutDenZ_append_R (u v : List Circuit) :
    cutDenZ (u ++ v) = cutDenZ v * (2 : ℤ) ^ circuitSteps u +
      (3 : ℤ) ^ circuitOdds v * cutDenZ u := by
  unfold cutDenZ
  rw [steps_append, odds_append, pow_add, pow_add]
  ring

/-- Whenever `2^S(w) ≤ 2 · 3^K(w)`, the denominator satisfies `|D(w)| ≤ 3^K(w)`. -/
theorem abs_cutDenZ_le_three_pow {w : List Circuit}
    (hup : 2 ^ circuitSteps w ≤ 2 * 3 ^ circuitOdds w) :
    |cutDenZ w| ≤ (3 : ℤ) ^ circuitOdds w := by
  unfold cutDenZ
  have hupZ : (2 : ℤ) ^ circuitSteps w ≤ 2 * 3 ^ circuitOdds w := by exact_mod_cast hup
  have h2pos : (0 : ℤ) ≤ 2 ^ circuitSteps w := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Elementary Mihăilescu/Levi-ben-Gerson bound: for every `K ≥ 3` and `S ≥ 3`, `1 < |2^S - 3^K|`. -/
theorem abs_two_pow_sub_three_pow_gt_one {S K : ℕ} (hS : 3 ≤ S) (hK : 3 ≤ K) :
    1 < |(2 : ℤ) ^ S - 3 ^ K| := by
  have hmod8_2 : (2 ^ S) % 8 = 0 := by
    obtain ⟨s, rfl⟩ : ∃ s, S = 3 + s := ⟨S - 3, by omega⟩
    rw [pow_add]; norm_num
  have hmod8_3 : (3 ^ K) % 8 = 1 ∨ (3 ^ K) % 8 = 3 := by
    clear hS hK hmod8_2
    induction K with
    | zero => left; decide
    | succ k ih => rw [pow_succ]; rcases ih with h | h <;> omega
  have hne0 : (2 : ℤ) ^ S - 3 ^ K ≠ 0 := by
    intro h
    have : 2 ^ S = 3 ^ K := by exact_mod_cast (sub_eq_zero.mp h)
    omega
  have hne1 : (2 : ℤ) ^ S - 3 ^ K ≠ 1 := by
    intro h
    have : 2 ^ S = 3 ^ K + 1 := by exact_mod_cast (by linarith : (2 : ℤ) ^ S = 3 ^ K + 1)
    omega
  have hne_m1 : (2 : ℤ) ^ S - 3 ^ K ≠ -1 := by
    intro h
    have hnat : 3 ^ K = 2 ^ S + 1 := by
      have : (3 : ℤ) ^ K = 2 ^ S + 1 := by linarith
      exact_mod_cast this
    -- `3^K ≡ 1 (mod 8)` forces `K` even: write `K = 2 * m` with `m ≥ 2`.
    have hKeven : K % 2 = 0 := by
      by_contra hodd
      have h3m8 : (3 ^ K) % 8 = 3 := by
        obtain ⟨m, rfl⟩ : ∃ m, K = 2 * m + 1 := ⟨K / 2, by omega⟩
        rw [pow_succ, pow_mul]
        have h9 : (3 ^ 2) ^ m % 8 = 1 := by
          clear hnat hodd hS hK hmod8_2 hmod8_3 hne0 hne1 h
          induction m with
          | zero => decide
          | succ j ih => rw [pow_succ]; omega
        omega
      omega
    obtain ⟨m, rfl⟩ : ∃ m, K = 2 * m := ⟨K / 2, by omega⟩
    have hm2 : 2 ≤ m := by omega
    have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ S := by
      have hsq : 3 ^ (2 * m) = (3 ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      zify [h3m]
      have hz : ((3 ^ m : ℕ) : ℤ) ^ 2 = (2 : ℤ) ^ S + 1 := by
        rw [← Nat.cast_pow, ← hsq]; exact_mod_cast hnat
      nlinarith
    -- Every divisor of `2^S` is a power of `2`; `gcd(3^m - 1, 3^m + 1) = 2`, and `4 ∣ 3^m + 1`
    -- (since `3^m ≡ 1 (mod 4)` for even `m` or `3^m ≡ 3 (mod 4)` for odd `m`), so one factor is `2`.
    have h4 : ¬ (4 ∣ (3 ^ m - 1) ∧ 4 ∣ (3 ^ m + 1)) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      omega
    have hd1 : 3 ^ m - 1 ∣ 2 ^ S := ⟨3 ^ m + 1, hfac.symm⟩
    have hd2 : 3 ^ m + 1 ∣ 2 ^ S := ⟨3 ^ m - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have h9le : 9 ≤ 3 ^ m := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    -- Since `8 ≤ 3^m - 1 = 2^i` and `10 ≤ 3^m + 1 = 2^j`, we have `i ≥ 3` and `j ≥ 3`,
    -- so `4 ∣ 3^m - 1` and `4 ∣ 3^m + 1`, contradiction!
    have hi2 : 2 ≤ i := by
      by_contra hlt
      have : 2 ^ i ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4a : 4 ∣ 3 ^ m - 1 := by
      rw [hi]; exact Nat.pow_dvd_pow 2 hi2
    have h4b : 4 ∣ 3 ^ m + 1 := by
      rw [hj]; exact Nat.pow_dvd_pow 2 hj2
    exact h4 ⟨h4a, h4b⟩
  rcases le_or_gt 0 ((2 : ℤ) ^ S - 3 ^ K) with hnn | hneg
  · rw [abs_of_nonneg hnn]; omega
  · rw [abs_of_neg hneg]; omega

/-- **Unified tight-bounds invariant on a Stern–Brocot pair `(u, v)`:**
`2^S(u) ≤ 2 · 3^K(u)`, `2^S(v) ≤ 2 · 3^K(v)`, and `3^K(u) < 2^S(u)`.
Crucially, `v` is NOT required to have negative sign (`2^S(v) < 3^K(v)`), so this covers both
straddling convergents/semiconvergents AND positive-cone Eliahou semiconvergents
`a · q_{2n+1} + b · q_{2n-1}` uniformly. -/
def TightBounds (u v : List Circuit) : Prop :=
  2 ^ circuitSteps u ≤ 2 * 3 ^ circuitOdds u ∧
  2 ^ circuitSteps v ≤ 2 * 3 ^ circuitOdds v ∧
  3 ^ circuitOdds u < 2 ^ circuitSteps u

private theorem sp_u_pos_of_sum_pos {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    3 ^ circuitOdds u < 2 ^ circuitSteps u := by
  obtain ⟨hKu, -, hKv, -⟩ := sp_counts' huv
  have huni := standardFlatPair_unimodular huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hSw : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have h1 : circuitOdds u * circuitSteps (u ++ v) < circuitSteps u * circuitOdds (u ++ v) := by
    rw [hKw, hSw]; nlinarith
  have hpow : (3 ^ circuitOdds u) ^ circuitOdds (u ++ v) <
      (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by
    calc (3 ^ circuitOdds u) ^ circuitOdds (u ++ v)
        = (3 ^ circuitOdds (u ++ v)) ^ circuitOdds u := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (2 ^ circuitSteps (u ++ v)) ^ circuitOdds u :=
          Nat.pow_lt_pow_left hlt (by omega)
      _ = 2 ^ (circuitOdds u * circuitSteps (u ++ v)) := by
          rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (circuitSteps u * circuitOdds (u ++ v)) :=
          Nat.pow_le_pow_right (by norm_num) h1.le
      _ = (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_left (by omega : circuitOdds (u ++ v) ≠ 0)).mp hpow

private theorem sp_u_two_pow_le_of_v_neg {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    2 ^ circuitSteps u ≤ 2 * 3 ^ circuitOdds u := by
  obtain ⟨hKu, -, hKv, -⟩ := sp_counts' huv
  have huni := standardFlatPair_unimodular huv
  have hpow : (2 ^ circuitSteps u) ^ circuitOdds v < (2 * 3 ^ circuitOdds u) ^ circuitOdds v := by
    calc (2 ^ circuitSteps u) ^ circuitOdds v
        = 2 ^ (circuitSteps u * circuitOdds v) := by rw [← pow_mul]
      _ = 2 ^ (circuitOdds u * circuitSteps v + 1) := by rw [huni]
      _ = 2 * (2 ^ circuitSteps v) ^ circuitOdds u := by
          rw [pow_succ', Nat.mul_comm (circuitOdds u), pow_mul]
      _ < 2 * (3 ^ circuitOdds v) ^ circuitOdds u :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt_v (by omega)) (by norm_num)
      _ = 2 * (3 ^ circuitOdds u) ^ circuitOdds v := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (circuitOdds v)]
      _ ≤ 2 ^ circuitOdds v * (3 ^ circuitOdds u) ^ circuitOdds v :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = (2 * 3 ^ circuitOdds u) ^ circuitOdds v := by rw [mul_pow]
  exact ((Nat.pow_lt_pow_iff_left (by omega : circuitOdds v ≠ 0)).mp hpow).le

/-- Top-level entry to `TightBounds`: `3^K(u ++ v) < 2^S(u ++ v) ≤ 2 · 3^K(u ++ v)` alone
implies `TightBounds u v` (no sign hypothesis on `v`). -/
theorem tightBounds_of_top {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hup : 2 ^ circuitSteps (u ++ v) ≤ 2 * 3 ^ circuitOdds (u ++ v)) :
    TightBounds u v := by
  have hu_pos := sp_u_pos_of_sum_pos huv hlt
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hSw : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have hv_up : 2 ^ circuitSteps v ≤ 2 * 3 ^ circuitOdds v := by
    have h1 : 3 ^ circuitOdds u * 2 ^ circuitSteps v ≤ 3 ^ circuitOdds u * (2 * 3 ^ circuitOdds v) := by
      calc 3 ^ circuitOdds u * 2 ^ circuitSteps v
          ≤ 2 ^ circuitSteps u * 2 ^ circuitSteps v :=
            Nat.mul_le_mul_right _ hu_pos.le
        _ = 2 ^ circuitSteps (u ++ v) := by rw [hSw, pow_add]
        _ ≤ 2 * 3 ^ circuitOdds (u ++ v) := hup
        _ = 3 ^ circuitOdds u * (2 * 3 ^ circuitOdds v) := by rw [hKw, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hu_up : 2 ^ circuitSteps u ≤ 2 * 3 ^ circuitOdds u := by
    rcases lt_or_ge (2 ^ circuitSteps v) (3 ^ circuitOdds v) with hlt_v | hge_v
    · exact sp_u_two_pow_le_of_v_neg huv hlt_v
    · have h1 : 2 ^ circuitSteps u * 3 ^ circuitOdds v ≤ (2 * 3 ^ circuitOdds u) * 3 ^ circuitOdds v := by
        calc 2 ^ circuitSteps u * 3 ^ circuitOdds v
            ≤ 2 ^ circuitSteps u * 2 ^ circuitSteps v := Nat.mul_le_mul_left _ hge_v
          _ = 2 ^ circuitSteps (u ++ v) := by rw [hSw, pow_add]
          _ ≤ 2 * 3 ^ circuitOdds (u ++ v) := hup
          _ = (2 * 3 ^ circuitOdds u) * 3 ^ circuitOdds v := by rw [hKw, pow_add]; ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  exact ⟨hu_up, hv_up, hu_pos⟩

/-- Backwards propagation of `TightBounds` along a `.left` step `(u, v) ↦ (u, u ++ v)`. -/
theorem tightBounds_step_left {u v : List Circuit} (ht : TightBounds u (u ++ v)) :
    TightBounds u v := by
  obtain ⟨hu_up, huv_up, hu_pos⟩ := ht
  have hv_up : 2 ^ circuitSteps v ≤ 2 * 3 ^ circuitOdds v := by
    have h1 : 3 ^ circuitOdds u * 2 ^ circuitSteps v ≤ 3 ^ circuitOdds u * (2 * 3 ^ circuitOdds v) := by
      calc 3 ^ circuitOdds u * 2 ^ circuitSteps v
          ≤ 2 ^ circuitSteps u * 2 ^ circuitSteps v := Nat.mul_le_mul_right _ hu_pos.le
        _ = 2 ^ circuitSteps (u ++ v) := by rw [steps_append, pow_add]
        _ ≤ 2 * 3 ^ circuitOdds (u ++ v) := huv_up
        _ = 3 ^ circuitOdds u * (2 * 3 ^ circuitOdds v) := by rw [odds_append, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  exact ⟨hu_up, hv_up, hu_pos⟩

/-- Backwards propagation of `TightBounds` along a `.right` step `(u, v) ↦ (u ++ v, v)`. -/
theorem tightBounds_step_right {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (ht : TightBounds (u ++ v) v) :
    TightBounds u v :=
  tightBounds_of_top huv ht.2.2 ht.1

/-- Slope bound `200 · S ≤ 317 · K` for ANY positive-sign word with `2^S < 2 · 3^K` and `79335 ≤ K`
(not restricted to straddling pairs). -/
theorem tight_pair_slope_bound {w : List Circuit}
    (hup : 2 ^ circuitSteps w < 2 * 3 ^ circuitOdds w)
    (hK : 79335 ≤ circuitOdds w) :
    200 * circuitSteps w ≤ 317 * circuitOdds w := by
  have hupR : (2 : ℝ) ^ circuitSteps w < 2 * (3 : ℝ) ^ circuitOdds w := by exact_mod_cast hup
  have hlog : (circuitSteps w : ℝ) * Real.log 2 <
      Real.log 2 + (circuitOdds w : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) hupR
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    exact h
  obtain ⟨h2lo, h2hi, -, h3hi⟩ := log23_enclosure_30_w24
  have hKR : (79335 : ℝ) ≤ circuitOdds w := by exact_mod_cast hK
  have hSR : (0 : ℝ) ≤ circuitSteps w := Nat.cast_nonneg _
  have h1 : (200 : ℝ) * circuitSteps w * 693147180559945309417232121458 ≤
      (10 : ℝ) ^ 30 * (200 * ((circuitSteps w : ℝ) * Real.log 2)) := by nlinarith
  have h2 : (10 : ℝ) ^ 30 * (200 * (Real.log 2 + (circuitOdds w : ℝ) * Real.log 3)) ≤
      200 * 693147180559945309417232121459 +
        200 * (circuitOdds w : ℝ) * 1098612288668109691395245236923 := by nlinarith
  have h3 : (10 : ℝ) ^ 30 * (200 * ((circuitSteps w : ℝ) * Real.log 2)) <
      (10 : ℝ) ^ 30 * (200 * (Real.log 2 + (circuitOdds w : ℝ) * Real.log 3)) := by
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 30 by positivity]
  have h4 : (200 : ℝ) * circuitSteps w < 317 * circuitOdds w := by nlinarith
  have h5 : 200 * circuitSteps w < 317 * circuitOdds w := by exact_mod_cast h4
  omega

/-- Monotonicity of `n ↦ 3^n / (n^9 + 1)` for `n ≥ 10`:
`(m^9 + 1) · 3^n ≤ (n^9 + 1) · 3^m` whenever `10 ≤ n ≤ m`. -/
theorem three_pow_div_poly_mono {n m : ℕ} (hn : 10 ≤ n) (hnm : n ≤ m) :
    ((m : ℤ) ^ 9 + 1) * (3 : ℤ) ^ n ≤ ((n : ℤ) ^ 9 + 1) * (3 : ℤ) ^ m := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    have h10k : (10 : ℤ) ≤ k := by exact_mod_cast le_trans hn hnk
    -- Key step: `((k+1)^9 + 1) ≤ 3 * (k^9 + 1)` for `k ≥ 10` (since `(11/10)^9 ≈ 2.358 < 3`).
    have hstep : (((k + 1 : ℕ) : ℤ) ^ 9 + 1) ≤ 3 * ((k : ℤ) ^ 9 + 1) := by
      push_cast
      have hsub : 3 * ((k : ℤ) ^ 9 + 1) - (((k : ℤ) + 1) ^ 9 + 1) =
          (2 * (k : ℤ) ^ 9 - 9 * k ^ 8 - 36 * k ^ 7 - 84 * k ^ 6 - 126 * k ^ 5 -
            126 * k ^ 4 - 84 * k ^ 3 - 36 * k ^ 2 - 9 * k + 1) := by ring
      have hpos : (0 : ℤ) ≤ 2 * (k : ℤ) ^ 9 - 9 * k ^ 8 - 36 * k ^ 7 - 84 * k ^ 6 -
          126 * k ^ 5 - 126 * k ^ 4 - 84 * k ^ 3 - 36 * k ^ 2 - 9 * k + 1 := by
        have hk0 : (0 : ℤ) ≤ k - 10 := by linarith
        set t : ℤ := k - 10
        have hk : (k : ℤ) = t + 10 := by omega
        rw [hk]
        have hexp : 2 * (t + 10) ^ 9 - 9 * (t + 10) ^ 8 - 36 * (t + 10) ^ 7 -
            84 * (t + 10) ^ 6 - 126 * (t + 10) ^ 5 - 126 * (t + 10) ^ 4 -
            84 * (t + 10) ^ 3 - 36 * (t + 10) ^ 2 - 9 * (t + 10) + 1 =
            2 * t ^ 9 + 171 * t ^ 8 + 6444 * t ^ 7 + 140196 * t ^ 6 + 1935234 * t ^ 5 +
            17507574 * t ^ 4 + 103188876 * t ^ 3 + 378461844 * t ^ 2 + 770770071 * t +
            642052311 := by ring
        rw [hexp]; positivity
      linarith
    have h3n : (0 : ℤ) ≤ (3 : ℤ) ^ n := by positivity
    calc (((k + 1 : ℕ) : ℤ) ^ 9 + 1) * (3 : ℤ) ^ n
        ≤ (3 * ((k : ℤ) ^ 9 + 1)) * (3 : ℤ) ^ n := mul_le_mul_of_nonneg_right hstep h3n
      _ = 3 * (((k : ℤ) ^ 9 + 1) * (3 : ℤ) ^ n) := by ring
      _ ≤ 3 * (((n : ℤ) ^ 9 + 1) * (3 : ℤ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((n : ℤ) ^ 9 + 1) * (3 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Upper mechanical prefix discrepancy bound relative to slope `S / K`: every prefix `p` of `w`
satisfies `S(p) · K ≤ K(p) · S + B · K`. -/
def PrefixDiscrepancyLe24 (K S B : ℕ) (w : List Circuit) : Prop :=
  ∀ p r, w = p ++ r → circuitSteps p * K ≤ circuitOdds p * S + B * K

private def flatDefectWeightAcc24 (p : List Circuit) : List Circuit → ℕ
  | [] => 0
  | c :: rest =>
      (if c = ⟨2, 1⟩ then 2 ^ circuitSteps p * 3 ^ circuitOdds rest else 0) +
        flatDefectWeightAcc24 (p ++ [c]) rest

private theorem flatDefectWeightAcc24_eq {p r : List Circuit} (hr : FlatWord r) :
    flatDefectWeightAcc24 p r = 2 ^ circuitSteps p * flatDefectWeight r := by
  induction r generalizing p with
  | nil => simp [flatDefectWeightAcc24, flatDefectWeight]
  | cons c rest ih =>
    have hrest : FlatWord rest := fun c' hc' => hr c' (by simp [hc'])
    rcases hr c (by simp) with rfl | rfl
    · have hne : (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ := by decide
      simp only [flatDefectWeightAcc24, hne, ↓reduceIte, zero_add, flatDefectWeight]
      rw [ih hrest, steps_append]
      have hs : circuitSteps [(⟨1, 1⟩ : Circuit)] = 2 := rfl
      rw [hs, pow_add]; ring
    · simp only [flatDefectWeightAcc24, ↓reduceIte, flatDefectWeight]
      rw [ih hrest, steps_append]
      have hs : circuitSteps [(⟨2, 1⟩ : Circuit)] = 3 := rfl
      rw [hs, pow_add]; ring

private theorem discrepancy_term_le24 {K S B sp kp kx : ℕ} (hK : 0 < K)
    (hup : 2 ^ S ≤ 2 * 3 ^ K) (hpk : kp ≤ kx) (hkx : kx ≤ K)
    (hdisc : sp * K ≤ kp * S + B * K) :
    2 ^ sp * 3 ^ (kx - kp) ≤ 2 ^ (B + 1) * 3 ^ kx := by
  have hpow : (2 ^ sp * 3 ^ (kx - kp)) ^ K ≤ (2 ^ (B + 1) * 3 ^ kx) ^ K := by
    calc (2 ^ sp * 3 ^ (kx - kp)) ^ K
        = 2 ^ (sp * K) * (3 ^ K) ^ (kx - kp) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (kx - kp) K]
      _ ≤ 2 ^ (kp * S + B * K) * (3 ^ K) ^ (kx - kp) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdisc)
      _ = (2 ^ B) ^ K * (2 ^ S) ^ kp * (3 ^ K) ^ (kx - kp) := by
            rw [pow_add, Nat.mul_comm kp S, pow_mul, pow_mul]; ring
      _ ≤ (2 ^ B) ^ K * (2 * 3 ^ K) ^ kp * (3 ^ K) ^ (kx - kp) := by
            have := Nat.pow_le_pow_left hup kp
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = (2 ^ B) ^ K * 2 ^ kp * ((3 ^ K) ^ kp * (3 ^ K) ^ (kx - kp)) := by
            rw [mul_pow]; ring
      _ = (2 ^ B) ^ K * 2 ^ kp * (3 ^ kx) ^ K := by
            rw [← pow_add, Nat.add_sub_of_le hpk, ← pow_mul 3 K kx, Nat.mul_comm K kx, pow_mul 3 kx K]
      _ ≤ (2 ^ B) ^ K * 2 ^ K * (3 ^ kx) ^ K :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (le_trans hpk hkx)))
      _ = (2 ^ (B + 1) * 3 ^ kx) ^ K := by
            rw [mul_pow, pow_succ, mul_pow]
  exact (Nat.pow_le_pow_iff_left hK.ne').mp hpow

private theorem flatDefectWeightAcc24_le_of_disc {K S B : ℕ} (hK : 0 < K)
    (hup : 2 ^ S ≤ 2 * 3 ^ K) :
    ∀ p r : List Circuit, FlatWord r → circuitOdds (p ++ r) ≤ K →
      (∀ q s, p ++ r = q ++ s → circuitSteps q * K ≤ circuitOdds q * S + B * K) →
      9 * flatDefectWeightAcc24 p r ≤
        countTwoOne r * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ r) := by
  intro p r
  induction r generalizing p with
  | nil => simp [flatDefectWeightAcc24, countTwoOne]
  | cons c rest ih =>
    intro hr hle hdisc
    have hrest : FlatWord rest := fun c' hc' => hr c' (by simp [hc'])
    have heq : p ++ (c :: rest) = (p ++ [c]) ++ rest := by simp
    have hih := ih (p ++ [c]) hrest (by rw [← heq]; exact hle) (by rw [← heq]; exact hdisc)
    rw [← heq] at hih
    rcases hr c (by simp) with rfl | rfl
    · have hne : (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ := by decide
      have hc2 : countTwoOne ((⟨1, 1⟩ : Circuit) :: rest) = countTwoOne rest := by simp [countTwoOne]
      simp only [flatDefectWeightAcc24, hne, ↓reduceIte, zero_add, hc2]
      exact hih
    · have hc2 : countTwoOne ((⟨2, 1⟩ : Circuit) :: rest) = countTwoOne rest + 1 := by
        simp [countTwoOne]
      simp only [flatDefectWeightAcc24, ↓reduceIte, hc2]
      have hkp : circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) =
          circuitOdds p + 2 + circuitOdds rest := by
        rw [odds_append, show ((⟨2, 1⟩ : Circuit) :: rest) = [⟨2, 1⟩] ++ rest from rfl, odds_append]
        have : circuitOdds [(⟨2, 1⟩ : Circuit)] = 2 := rfl
        omega
      have hterm := discrepancy_term_le24 hK hup
        (by omega : circuitOdds p ≤ circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest)) hle
        (hdisc p ((⟨2, 1⟩ : Circuit) :: rest) rfl)
      have h9 : 9 * (2 ^ circuitSteps p * 3 ^ circuitOdds rest) =
          2 ^ circuitSteps p * 3 ^ (circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) - circuitOdds p) := by
        have e : circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) - circuitOdds p =
            circuitOdds rest + 2 := by omega
        rw [e, pow_add]; ring
      have hadd : (countTwoOne rest + 1) * 2 ^ (B + 1) *
          3 ^ circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) =
          2 ^ (B + 1) * 3 ^ circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) +
          countTwoOne rest * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) := by ring
      rw [hadd]; linarith

private theorem bounded_discrepancy_flatDefectWeight_le24 {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hX' : FlatWord X')
    (hle : circuitOdds X' ≤ K) (hdisc : PrefixDiscrepancyLe24 K S B X') :
    9 * flatDefectWeight X' ≤ countTwoOne X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
  have h := flatDefectWeightAcc24_le_of_disc hK hup [] X' hX' hle hdisc
  rw [flatDefectWeightAcc24_eq hX'] at h
  simpa [circuitSteps] using h

private theorem flatDefectWeight_le_extremal_max24 {w : List Circuit} (hw : FlatWord w) :
    flatDefectWeight w ≤ 4 ^ countOneOne w * (9 ^ countTwoOne w - 8 ^ countTwoOne w) := by
  induction w with
  | nil => simp [flatDefectWeight, countOneOne, countTwoOne]
  | cons c rest ih =>
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have ih' := ih hrest
    have hKr := (flat_signature_bijection hrest).2.1
    set α := countOneOne rest
    set β := countTwoOne rest
    rcases hw c (by simp) with rfl | rfl
    · have e1 : flatDefectWeight ((⟨1, 1⟩ : Circuit) :: rest) = 4 * flatDefectWeight rest := by
        simp [flatDefectWeight]
      have e2 : countOneOne ((⟨1, 1⟩ : Circuit) :: rest) = α + 1 := by simp [countOneOne, α]
      have e3 : countTwoOne ((⟨1, 1⟩ : Circuit) :: rest) = β := by simp [countTwoOne, β]
      rw [e1, e2, e3, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 4 ih'
    · have e1 : flatDefectWeight ((⟨2, 1⟩ : Circuit) :: rest) =
          3 ^ circuitOdds rest + 8 * flatDefectWeight rest := by simp [flatDefectWeight]
      have e2 : countOneOne ((⟨2, 1⟩ : Circuit) :: rest) = α := by simp [countOneOne, α]
      have e3 : countTwoOne ((⟨2, 1⟩ : Circuit) :: rest) = β + 1 := by simp [countTwoOne, β]
      rw [e1, e2, e3]
      have h3 : 3 ^ circuitOdds rest ≤ 4 ^ α * 9 ^ β := by
        rw [hKr, pow_add, pow_mul]
        have : (3 : ℕ) ^ 2 = 9 := by norm_num
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) α)
      have hle1 : 8 ^ β ≤ 9 ^ β := Nat.pow_le_pow_left (by norm_num) β
      have hle2 : 8 ^ (β + 1) ≤ 9 ^ (β + 1) := Nat.pow_le_pow_left (by norm_num) (β + 1)
      have hstep : 4 ^ α * 9 ^ β + 8 * (4 ^ α * (9 ^ β - 8 ^ β)) =
          4 ^ α * (9 ^ (β + 1) - 8 ^ (β + 1)) := by
        zify [hle1, hle2]; ring
      omega

private theorem flat_defect_weight_sharp_exp24 {X : List Circuit} (hX : FlatWord X)
    (hα : 100 * countOneOne X ≤ 17 * circuitOdds X + 200) :
    4 ^ countOneOne X * 9 ^ countTwoOne X ≤ 9 * 3 ^ ((209 * circuitOdds X) / 200) := by
  have hsig := flat_signature_bijection hX
  set α := countOneOne X
  set β := countTwoOne X
  set kx := circuitOdds X
  have hid : 3 ^ α * (4 ^ α * 9 ^ β) = 4 ^ α * 3 ^ kx := by
    have hkx : kx = α + 2 * β := hsig.2.1
    rw [hkx, pow_add, pow_mul]
    have : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [this]; ring
  have h43 : 4 ^ 34 ≤ 3 ^ 43 := by norm_num
  have hpow34 : (4 ^ α * 9 ^ β) ^ 34 ≤ 3 ^ (9 * α + 34 * kx) := by
    have h1 : (3 ^ α) ^ 34 * (4 ^ α * 9 ^ β) ^ 34 ≤ (3 ^ α) ^ 34 * 3 ^ (9 * α + 34 * kx) := by
      calc (3 ^ α) ^ 34 * (4 ^ α * 9 ^ β) ^ 34
          = (3 ^ α * (4 ^ α * 9 ^ β)) ^ 34 := by rw [← mul_pow]
        _ = (4 ^ α * 3 ^ kx) ^ 34 := by rw [hid]
        _ = (4 ^ 34) ^ α * (3 ^ kx) ^ 34 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm α 34, pow_mul]
        _ ≤ (3 ^ 43) ^ α * (3 ^ kx) ^ 34 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h43 α)
        _ = (3 ^ α) ^ 34 * 3 ^ (9 * α + 34 * kx) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1; ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hexp : 100 * (9 * α + 34 * kx) ≤ 3400 * ((209 * kx) / 200 + 2) := by omega
  have hpow100 : ((4 ^ α * 9 ^ β) ^ 34) ^ 100 ≤ ((3 ^ ((209 * kx) / 200 + 2)) ^ 34) ^ 100 := by
    calc ((4 ^ α * 9 ^ β) ^ 34) ^ 100
        ≤ (3 ^ (9 * α + 34 * kx)) ^ 100 := Nat.pow_le_pow_left hpow34 100
      _ = 3 ^ (100 * (9 * α + 34 * kx)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 3 ^ (3400 * ((209 * kx) / 200 + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = ((3 ^ ((209 * kx) / 200 + 2)) ^ 34) ^ 100 := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hpow34' := (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp hpow100
  have hfin := (Nat.pow_le_pow_iff_left (by decide : 34 ≠ 0)).mp hpow34'
  have e9 : 3 ^ ((209 * kx) / 200 + 2) = 9 * 3 ^ ((209 * kx) / 200) := by rw [pow_add]; ring
  rwa [e9] at hfin

end Helpers

/-! ## Section 1: `redSix`, Mod-8 Quotient Obstruction, and Symmetric `v`-Form Identity -/

section RedSixAndVForm

/-- Reduced prefix residue after cancelling the universal factor `6` from `redB u [] X X'`:
`redSix u X X' = 3^(K(X) + K(u) - 1) + 8 · D(u) · (flatDefectWeight X' - flatDefectWeight X)`. -/
def redSix (u X X' : List Circuit) : ℤ :=
  (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) +
    8 * cutDenZ u * ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ))

/-- Exact factor-of-6 reduction from Wave 20B's `redB u [] X X'` to `redSix u X X'` on flat words. -/
theorem redB_eq_six_mul_redSix {u X X' : List Circuit}
    (hX : FlatWord X) (hX' : FlatWord X') :
    redB u [] X X' = 6 * redSix u X X' := by
  unfold redB redSix
  have h1 : defectZ X' = 6 * (flatDefectWeight X' : ℤ) := flat_defect_pos_sum hX'
  have h2 : defectZ X = 6 * (flatDefectWeight X : ℤ) := flat_defect_pos_sum hX
  have hK0 : circuitOdds ([] : List Circuit) = 0 := rfl
  have hS0 : circuitSteps ([] : List Circuit) = 0 := rfl
  rw [h1, h2, hK0, hS0, zero_add, zero_add]
  ring

/-- **Exact prefix-window `redSix` divisibility.** Every `g` dividing both `D(u ++ v)` and
`t · defectZ (X' ++ M)` divides `t · redSix u X X'`. -/
theorem prefix_redSix_dvd {u v X X' M : List Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M)
    (hX' : FlatWord X') (hSX : circuitSteps X' = circuitSteps X)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (X' ++ M)) :
    g ∣ t * redSix u X X' := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hKw : circuitOdds (u ++ v) = circuitOdds X + circuitOdds M := by rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have hj : defectZ (X' ++ M) - defectZ (u ++ v) =
      (3 : ℤ) ^ circuitOdds M * (defectZ X' - defectZ X) := by
    rw [heq, defectZ_append X' M, defectZ_append X M, hSX]; ring
  have hd := standardFlatPair_det_u_exact huv
  unfold cocycleDet at hd
  have h1 : (2 : ℤ) ^ circuitSteps (u ++ v) = 8 * 2 ^ (circuitSteps (u ++ v) - 3) := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = s + 3 := ⟨circuitSteps (u ++ v) - 3, by omega⟩
    rw [hs, Nat.add_sub_cancel, pow_add]; ring
  have h3 : (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ (circuitOdds u - 1) =
      (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) * (3 : ℤ) ^ circuitOdds M := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hD : cutDenZ (u ++ v) = (2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v) := rfl
  have hex : (6 * redSix u X X') * (3 : ℤ) ^ circuitOdds M =
      8 * (defectZ (X' ++ M) * cutDenZ u - defectZ u * cutDenZ (u ++ v)) -
        6 * (3 : ℤ) ^ (circuitOdds u - 1) * cutDenZ (u ++ v) := by
    unfold redSix
    have hWX' : defectZ X' = 6 * (flatDefectWeight X' : ℤ) := flat_defect_pos_sum hX'
    have hWX : defectZ X = 6 * (flatDefectWeight X : ℤ) := flat_defect_pos_sum hX
    have hid : defectZ (X' ++ M) * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
        6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * (3 : ℤ) ^ (circuitOdds u - 1) +
          cutDenZ u * ((3 : ℤ) ^ circuitOdds M * (defectZ X' - defectZ X)) := by
      linear_combination cutDenZ u * hj - hd
    rw [hid, hWX', hWX, hD]
    linear_combination (6 * (3 : ℤ) ^ (circuitOdds u - 1)) * h1 - 6 * h3
  have hcop : IsCoprime g ((2 : ℤ) ^ 1 * (3 : ℤ) ^ (circuitOdds M + 1)) :=
    IsCoprime.of_isCoprime_of_dvd_left
      (cutDenZ_coprime_smooth_w24 (w := u ++ v) (by rw [odds_append]; omega)
        (by rw [steps_append]; omega) 1 (circuitOdds M + 1)) hgD
  have hdvd : g ∣ (t * redSix u X X') * ((2 : ℤ) ^ 1 * (3 : ℤ) ^ (circuitOdds M + 1)) := by
    have e : (t * redSix u X X') * ((2 : ℤ) ^ 1 * (3 : ℤ) ^ (circuitOdds M + 1)) =
        8 * (t * defectZ (X' ++ M) * cutDenZ u - t * defectZ u * cutDenZ (u ++ v)) -
          t * (6 * (3 : ℤ) ^ (circuitOdds u - 1)) * cutDenZ (u ++ v) := by
      have hp3 : (3 : ℤ) ^ (circuitOdds M + 1) = 3 * (3 : ℤ) ^ circuitOdds M := by rw [pow_succ']
      rw [hp3, pow_one]
      linear_combination t * hex
    rw [e]
    exact dvd_sub
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hgW _) (dvd_mul_of_dvd_right hgD _)) _)
      (dvd_mul_of_dvd_right hgD _)
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- **Mod-8 small-quotient obstruction for `redSix`.** Whenever `redSix u X X' = q · D(u ++ v)`
with `3 ≤ S(u ++ v)`, `q` is forced into `{5, 7} (mod 8)` (in particular `q ∉ {0, 1, 2, 3, 4}`
and `q ∉ {-2, -4, -5, -6, -7, -8}`). -/
theorem redSix_quotient_mod_eight {u v X X' : List Circuit} {q : ℤ}
    (hS : 3 ≤ circuitSteps (u ++ v))
    (hq : redSix u X X' = q * cutDenZ (u ++ v)) :
    q % 8 = 5 ∨ q % 8 = 7 := by
  have h3pow : ∀ n : ℕ, ((3 : ℤ) ^ n) % 8 = 1 ∨ ((3 : ℤ) ^ n) % 8 = 3 := by
    intro n
    induction n with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> omega
  have h2pow : ((2 : ℤ) ^ circuitSteps (u ++ v)) % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = 3 + s := ⟨circuitSteps (u ++ v) - 3, by omega⟩
    rw [hs, pow_add]; norm_num
  have hDmod : cutDenZ (u ++ v) % 8 = 7 ∨ cutDenZ (u ++ v) % 8 = 5 := by
    unfold cutDenZ
    rcases h3pow (circuitOdds (u ++ v)) with h | h <;> omega
  have hRmod : redSix u X X' % 8 = 1 ∨ redSix u X X' % 8 = 3 := by
    unfold redSix
    have h8 : 8 * cutDenZ u * ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)) =
        8 * (cutDenZ u * ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ))) := by ring
    rw [h8]
    rcases h3pow (circuitOdds X + circuitOdds u - 1) with h | h <;> omega
  have hqmod : (q * cutDenZ (u ++ v)) % 8 = ((q % 8) * (cutDenZ (u ++ v) % 8)) % 8 :=
    Int.mul_emod q (cutDenZ (u ++ v)) 8
  have hq8 : 0 ≤ q % 8 ∧ q % 8 < 8 :=
    ⟨Int.emod_nonneg q (by decide), Int.emod_lt_of_pos q (by decide)⟩
  rw [hq, hqmod] at hRmod
  rcases hDmod with hD | hD <;> rw [hD] at hRmod <;> rcases hRmod with hR | hR <;> omega

/-- **Exact symmetric `v`-form Christoffel determinant.** For every `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`,
`defectZ (u ++ v) · D(v) - defectZ v · D(u ++ v) = -2^(S(v) - 2) · 3^K(u ++ v)`. -/
theorem standardFlatPair_det_v_exact {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    defectZ (u ++ v) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      -(2 : ℤ) ^ (circuitSteps v - 2) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
  induction huv with
  | base => decide
  | @left u v huv ih =>
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
    have hdu := standardFlatPair_det_u_exact huv
    unfold cocycleDet at hdu
    -- Use `defectZ (u ++ (u ++ v)) = 3^K(u++v) * defectZ u + 2^S(u) * defectZ (u ++ v)`
    -- and `cutDenZ (u ++ (u ++ v)) = cutDenZ u * 2^S(u++v) + 3^K(u) * cutDenZ (u ++ v)`!
    have hd1 : defectZ (u ++ (u ++ v)) =
        (3 : ℤ) ^ circuitOdds (u ++ v) * defectZ u + (2 : ℤ) ^ circuitSteps u * defectZ (u ++ v) :=
      defectZ_append u (u ++ v)
    have hD1 : cutDenZ (u ++ (u ++ v)) =
        cutDenZ u * (2 : ℤ) ^ circuitSteps (u ++ v) + (3 : ℤ) ^ circuitOdds u * cutDenZ (u ++ v) :=
      cutDenZ_append_L u (u ++ v)
    have hpow2 : (2 : ℤ) ^ (circuitSteps (u ++ v) - 2) =
        2 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) := by
      have hSw : 3 ≤ circuitSteps (u ++ v) := by rw [steps_append]; omega
      obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = s + 3 := ⟨circuitSteps (u ++ v) - 3, by omega⟩
      rw [hs, show s + 3 - 2 = s + 1 by omega, Nat.add_sub_cancel, pow_succ']
    have hpow3 : (3 : ℤ) ^ circuitOdds (u ++ (u ++ v)) =
        3 * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ (circuitOdds u - 1) := by
      have hu3 : (3 : ℤ) ^ circuitOdds u = 3 * (3 : ℤ) ^ (circuitOdds u - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, circuitOdds u = k + 1 := ⟨circuitOdds u - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ']
      rw [odds_append u (u ++ v), pow_add, hu3]; ring
    have hDu : (2 : ℤ) ^ circuitSteps u = cutDenZ u + (3 : ℤ) ^ circuitOdds u := by
      unfold cutDenZ; ring
    have hDuv : (2 : ℤ) ^ circuitSteps (u ++ v) =
        cutDenZ (u ++ v) + (3 : ℤ) ^ circuitOdds (u ++ v) := by
      unfold cutDenZ; ring
    rw [hd1, hD1, hpow2, hpow3]
    linear_combination (3 : ℤ) ^ circuitOdds (u ++ v) * hdu +
      (defectZ (u ++ v) * cutDenZ (u ++ v)) * hDu - (defectZ (u ++ v) * cutDenZ u) * hDuv
  | @right u v huv ih =>
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
    have hd1 : defectZ ((u ++ v) ++ v) =
        (3 : ℤ) ^ circuitOdds v * defectZ (u ++ v) + (2 : ℤ) ^ circuitSteps (u ++ v) * defectZ v :=
      defectZ_append (u ++ v) v
    have hD1 : cutDenZ ((u ++ v) ++ v) =
        cutDenZ (u ++ v) * (2 : ℤ) ^ circuitSteps v + (3 : ℤ) ^ circuitOdds (u ++ v) * cutDenZ v :=
      cutDenZ_append_L (u ++ v) v
    have hDuv : (2 : ℤ) ^ circuitSteps (u ++ v) =
        cutDenZ (u ++ v) + (3 : ℤ) ^ circuitOdds (u ++ v) := by unfold cutDenZ; ring
    have hDv : (2 : ℤ) ^ circuitSteps v = cutDenZ v + (3 : ℤ) ^ circuitOdds v := by
      unfold cutDenZ; ring
    have hpow3 : (3 : ℤ) ^ circuitOdds ((u ++ v) ++ v) =
        (3 : ℤ) ^ circuitOdds v * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      rw [odds_append, pow_add]; ring
    rw [hd1, hD1, hpow3]
    linear_combination (3 : ℤ) ^ circuitOdds v * ih +
      (defectZ v * cutDenZ v) * hDuv - (defectZ v * cutDenZ (u ++ v)) * hDv

end RedSixAndVForm

/-! ## Section 2: Generalized Stern–Brocot Modular Descent (`SBState`) -/

section SBDescentCore

/-- **Generalized Stern–Brocot modular descent state** at a pair `(u, v)`.
Setting `eZ := (K(u) + K(v) : ℤ) - M - 1`, `a := (-eZ).toNat`, `b := eZ.toNat`
(so `(b : ℤ) - a = K(u) + K(v) - M - 1` and `a = 0 ∨ b = 0`):
* `isL = true`:  `D(u) ∣ (q · 3^a · D(v) - s · d · 3^b)` and `|q| · 3^Meff ≤ C · 3^K(u)`.
* `isL = false`: `D(v) ∣ (q · 3^a · D(u) - s · d · 3^b)` and `|q| · 3^Meff ≤ C · 3^K(v)`. -/
def SBState (u v : List Circuit) (isL : Bool) (M Meff : ℕ) (d C : ℤ) : Prop :=
  let eZ : ℤ := (circuitOdds u + circuitOdds v : ℤ) - (M : ℤ) - 1
  let a : ℕ := (-eZ).toNat
  let b : ℕ := eZ.toNat
  ∃ (q s : ℤ), (s = 1 ∨ s = -1) ∧
    if isL then
      cutDenZ u ∣ (q * (3 : ℤ) ^ a * cutDenZ v - s * d * (3 : ℤ) ^ b) ∧
      |q| * (3 : ℤ) ^ Meff ≤ C * (3 : ℤ) ^ circuitOdds u
    else
      cutDenZ v ∣ (q * (3 : ℤ) ^ a * cutDenZ u - s * d * (3 : ℤ) ^ b) ∧
      |q| * (3 : ℤ) ^ Meff ≤ C * (3 : ℤ) ^ circuitOdds v

private theorem toNat_exp_cancel {D x y : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hcop : ∀ m : ℕ, IsCoprime D ((3 : ℤ) ^ m))
    (hdvd : D ∣ x * (3 : ℤ) ^ a₁ - y * (3 : ℤ) ^ b₁)
    (heq : (b₂ : ℤ) - (a₂ : ℤ) = (b₁ : ℤ) - (a₁ : ℤ))
    (hmin : a₂ = 0 ∨ b₂ = 0) :
    D ∣ x * (3 : ℤ) ^ a₂ - y * (3 : ℤ) ^ b₂ := by
  rcases hmin with rfl | rfl
  · -- `a₂ = 0`, so `b₂ = b₁ - a₁`, `a₁ ≤ b₁`, and `b₁ = a₁ + b₂`.
    have hab : b₁ = a₁ + b₂ := by omega
    have hfac : x * (3 : ℤ) ^ a₁ - y * (3 : ℤ) ^ b₁ =
        (x * (3 : ℤ) ^ 0 - y * (3 : ℤ) ^ b₂) * (3 : ℤ) ^ a₁ := by
      rw [hab, pow_add, pow_zero]; ring
    rw [hfac] at hdvd
    exact (hcop a₁).dvd_of_dvd_mul_right hdvd
  · -- `b₂ = 0`, so `a₂ = a₁ - b₁`, `b₁ ≤ a₁`, and `a₁ = b₁ + a₂`.
    have hab : a₁ = b₁ + a₂ := by omega
    have hfac : x * (3 : ℤ) ^ a₁ - y * (3 : ℤ) ^ b₁ =
        (x * (3 : ℤ) ^ a₂ - y * (3 : ℤ) ^ 0) * (3 : ℤ) ^ b₁ := by
      rw [hab, pow_add, pow_zero]; ring
    rw [hfac] at hdvd
    exact (hcop b₁).dvd_of_dvd_mul_right hdvd

/-- **Entry into `SBState` from the `3n + d` (or `d = 1` Collatz) cycle equation.**
Given `u ++ v = X ++ M_w` with `1 ≤ K(X)`, `Meff ≤ K(M_w)`, `|W(X') - W(X)| · 3^Meff ≤ A · 3^K`,
and `3^K ≤ Gw · D(u ++ v)`, we enter `SBState u v true K(M_w) Meff d (d · Gw · (1 + 8 · A))`. -/
theorem sbState_init {u v X X' Mw : List Circuit} {Meff : ℕ} {d Gw A : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ Mw)
    (hX' : FlatWord X') (hSX : circuitSteps X' = circuitSteps X)
    (hKX1 : 1 ≤ circuitOdds X) (hMeff : Meff ≤ circuitOdds Mw)
    (hd : 0 < d) (hGw : 0 ≤ Gw) (_hA : 0 ≤ A)
    (hDpos : 0 < cutDenZ (u ++ v))
    (hDu_le : |cutDenZ u| ≤ (3 : ℤ) ^ circuitOdds u)
    (hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ Gw * cutDenZ (u ++ v))
    (hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ Meff ≤
      A * (3 : ℤ) ^ circuitOdds (u ++ v))
    (hcyc : cutDenZ (u ++ v) ∣ d * defectZ (X' ++ Mw)) :
    SBState u v true (circuitOdds Mw) Meff d (d * Gw * (1 + 8 * A)) := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hKwM : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  have hdvd6 := prefix_redSix_dvd huv heq hX' hSX dvd_rfl hcyc
  obtain ⟨q, hq⟩ := hdvd6
  -- `d * redSix u X X' = cutDenZ (u ++ v) * q`
  have hq' : q * cutDenZ (u ++ v) = d * redSix u X X' := by linarith
  -- Bound `|q| * 3^Meff ≤ d * Gw * (1 + 8 * A) * 3^K(u)`
  have hRsize : |redSix u X X'| * (3 : ℤ) ^ Meff ≤
      (1 + 8 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
    have habs : |redSix u X X'| ≤ (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) +
        8 * |cutDenZ u| * |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| := by
      unfold redSix
      calc _ ≤ |(3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1)| +
            |8 * cutDenZ u * ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ))| :=
            abs_add_le _ _
        _ = (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) +
            8 * |cutDenZ u| * |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 8)]
    have hterm1 : (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) * (3 : ℤ) ^ Meff ≤
        (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hterm2 : 8 * |cutDenZ u| * |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| *
        (3 : ℤ) ^ Meff ≤ 8 * A * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      have h1 : |cutDenZ u| * (|(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| *
          (3 : ℤ) ^ Meff) ≤ (3 : ℤ) ^ circuitOdds u * (A * (3 : ℤ) ^ circuitOdds (u ++ v)) :=
        mul_le_mul hDu_le hBdW (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right habs (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
    linarith
  have hq_bound : |q| * (3 : ℤ) ^ Meff ≤ d * Gw * (1 + 8 * A) * (3 : ℤ) ^ circuitOdds u := by
    have h1 : |q| * cutDenZ (u ++ v) = d * |redSix u X X'| := by
      have := congrArg abs hq'
      rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_pos hd] at this
      exact this
    have h2 : |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (d * Gw * (1 + 8 * A) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      calc |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v)
          ≤ |q| * (3 : ℤ) ^ Meff * (Gw * cutDenZ (u ++ v)) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = Gw * ((|q| * cutDenZ (u ++ v)) * (3 : ℤ) ^ Meff) := by ring
        _ = d * Gw * (|redSix u X X'| * (3 : ℤ) ^ Meff) := by rw [h1]; ring
        _ ≤ d * Gw * ((1 + 8 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u) :=
            mul_le_mul_of_nonneg_left hRsize (by positivity)
        _ = (d * Gw * (1 + 8 * A) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
            ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- Congruence mod `D(u)`: `D(u) ∣ q * D(v) - d * 3^(K(X) - 1)`
  have hdvd_u : cutDenZ u ∣ q * cutDenZ v - 1 * d * (3 : ℤ) ^ (circuitOdds X - 1) := by
    have hraw : cutDenZ u ∣ q * cutDenZ (u ++ v) - d * (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) := by
      refine ⟨8 * d * ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)), ?_⟩
      rw [hq']; unfold redSix; ring
    have hsub : q * cutDenZ (u ++ v) - d * (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) =
        cutDenZ u * (q * (2 : ℤ) ^ circuitSteps v) +
        (q * cutDenZ v - 1 * d * (3 : ℤ) ^ (circuitOdds X - 1)) * (3 : ℤ) ^ circuitOdds u := by
      rw [cutDenZ_append_L u v]
      have hpow : (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) =
          (3 : ℤ) ^ (circuitOdds X - 1) * (3 : ℤ) ^ circuitOdds u := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    rw [hsub] at hraw
    have hdvd_mul : cutDenZ u ∣
        (q * cutDenZ v - 1 * d * (3 : ℤ) ^ (circuitOdds X - 1)) * (3 : ℤ) ^ circuitOdds u :=
      (dvd_add_right (dvd_mul_right (cutDenZ u) _)).mp hraw
    exact (cutDenZ_coprime_three_pow (by omega) (by omega) (circuitOdds u)).dvd_of_dvd_mul_right hdvd_mul
  -- Match `eZ = K(u) + K(v) - K(Mw) - 1 = K(X) - 1 ≥ 0`, so `a = 0`, `b = K(X) - 1`.
  refine ⟨q, 1, Or.inl rfl, ?_⟩
  simp only [↓reduceIte]
  have heZ : ((circuitOdds u + circuitOdds v : ℤ) - (circuitOdds Mw : ℤ) - 1) =
      ((circuitOdds X - 1 : ℕ) : ℤ) := by omega
  have ha0 : (-((circuitOdds u + circuitOdds v : ℤ) - (circuitOdds Mw : ℤ) - 1)).toNat = 0 := by
    rw [heZ]; omega
  have hb0 : ((circuitOdds u + circuitOdds v : ℤ) - (circuitOdds Mw : ℤ) - 1).toNat =
      circuitOdds X - 1 := by
    rw [heZ]; exact Int.toNat_natCast _
  rw [ha0, hb0, pow_zero, mul_one]
  exact ⟨hdvd_u, hq_bound⟩

/-- **Zero-cost `.left` peel in mode `L`:** descending `(u, u ++ v) → (u, v)` in mode `L`
preserves `q` and `C` completely (zero overhead growth, valid for ALL `a, b`). -/
theorem sbState_peel_left_same {u v : List Circuit} {M Meff : ℕ} {d C : ℤ}
    (hK : 0 < circuitOdds u) (hS : 0 < circuitSteps u)
    (hst : SBState u (u ++ v) true M Meff d C) :
    SBState u v true M Meff d C := by
  unfold SBState at hst ⊢
  obtain ⟨q, s, hs, hdvd, hq⟩ := hst
  refine ⟨q, s, hs, ?_⟩
  refine ⟨?_, hq⟩
  set e1 : ℤ := (circuitOdds u + circuitOdds (u ++ v) : ℤ) - (M : ℤ) - 1
  set e2 : ℤ := (circuitOdds u + circuitOdds v : ℤ) - (M : ℤ) - 1
  have hraw : cutDenZ u ∣
      (q * cutDenZ v) * (3 : ℤ) ^ ((-e1).toNat + circuitOdds u) -
        (s * d) * (3 : ℤ) ^ e1.toNat := by
    have h1 : q * (3 : ℤ) ^ (-e1).toNat * cutDenZ (u ++ v) - s * d * (3 : ℤ) ^ e1.toNat =
        cutDenZ u * (q * (3 : ℤ) ^ (-e1).toNat * (2 : ℤ) ^ circuitSteps v) +
        ((q * cutDenZ v) * (3 : ℤ) ^ ((-e1).toNat + circuitOdds u) -
          (s * d) * (3 : ℤ) ^ e1.toNat) := by
      rw [cutDenZ_append_L u v, pow_add]; ring
    rw [h1] at hdvd
    exact (dvd_add_right (dvd_mul_right (cutDenZ u) _)).mp hdvd
  have hgoal : cutDenZ u ∣
      (q * cutDenZ v) * (3 : ℤ) ^ (-e2).toNat - (s * d) * (3 : ℤ) ^ e2.toNat := by
    apply toNat_exp_cancel (cutDenZ_coprime_three_pow hK hS) hraw
    · have he1 : (e1.toNat : ℤ) - ((-e1).toNat : ℤ) = e1 := by omega
      have he2 : (e2.toNat : ℤ) - ((-e2).toNat : ℤ) = e2 := by omega
      have hKu : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
      omega
    · omega
  convert hgoal using 1; ring

/-- **Zero-cost `.right` peel in mode `R`:** descending `(u ++ v, v) → (u, v)` in mode `R`
preserves `q` and `C` completely (zero overhead growth, valid for ALL `a, b`). -/
theorem sbState_peel_right_same {u v : List Circuit} {M Meff : ℕ} {d C : ℤ}
    (hK : 0 < circuitOdds v) (hS : 0 < circuitSteps v)
    (hst : SBState (u ++ v) v false M Meff d C) :
    SBState u v false M Meff d C := by
  unfold SBState at hst ⊢
  obtain ⟨q, s, hs, hdvd, hq⟩ := hst
  refine ⟨q, s, hs, ?_⟩
  refine ⟨?_, hq⟩
  set e1 : ℤ := (circuitOdds (u ++ v) + circuitOdds v : ℤ) - (M : ℤ) - 1
  set e2 : ℤ := (circuitOdds u + circuitOdds v : ℤ) - (M : ℤ) - 1
  have hraw : cutDenZ v ∣
      (q * cutDenZ u) * (3 : ℤ) ^ ((-e1).toNat + circuitOdds v) -
        (s * d) * (3 : ℤ) ^ e1.toNat := by
    have h1 : q * (3 : ℤ) ^ (-e1).toNat * cutDenZ (u ++ v) - s * d * (3 : ℤ) ^ e1.toNat =
        cutDenZ v * (q * (3 : ℤ) ^ (-e1).toNat * (2 : ℤ) ^ circuitSteps u) +
        ((q * cutDenZ u) * (3 : ℤ) ^ ((-e1).toNat + circuitOdds v) -
          (s * d) * (3 : ℤ) ^ e1.toNat) := by
      rw [cutDenZ_append_R u v, pow_add]; ring
    rw [h1] at hdvd
    exact (dvd_add_right (dvd_mul_right (cutDenZ v) _)).mp hdvd
  have hgoal : cutDenZ v ∣
      (q * cutDenZ u) * (3 : ℤ) ^ (-e2).toNat - (s * d) * (3 : ℤ) ^ e2.toNat := by
    apply toNat_exp_cancel (cutDenZ_coprime_three_pow hK hS) hraw
    · have he1 : (e1.toNat : ℤ) - ((-e1).toNat : ℤ) = e1 := by omega
      have he2 : (e2.toNat : ℤ) - ((-e2).toNat : ℤ) = e2 := by omega
      have hKu : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
      omega
    · omega
  convert hgoal using 1; ring

/-- **Direction flip `L → R` along a `.right` step `(u ++ v, v) → (u, v)`** (when `a = 0`, i.e.,
`M + 1 ≤ K(u ++ v) + K(v)`). Multiplies `C + d` by the gap factor `G` of `u ++ v`. -/
theorem sbState_flip_L_to_R {u v : List Circuit} {M Meff : ℕ} {d C G : ℤ}
    (hKv : 0 < circuitOdds v) (hSv : 0 < circuitSteps v)
    (ha0 : M + 1 ≤ circuitOdds (u ++ v) + circuitOdds v)
    (hMeff : Meff ≤ M) (hd : 0 < d) (hG : 0 ≤ G)
    (hDv_le : |cutDenZ v| ≤ (3 : ℤ) ^ circuitOdds v)
    (hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ G * |cutDenZ (u ++ v)|)
    (hst : SBState (u ++ v) v true M Meff d C) :
    SBState u v false M Meff d (G * (C + d)) := by
  unfold SBState at hst ⊢
  obtain ⟨q, s, hs, hdvd, hq⟩ := hst
  set e1 : ℤ := (circuitOdds (u ++ v) + circuitOdds v : ℤ) - (M : ℤ) - 1
  set e2 : ℤ := (circuitOdds u + circuitOdds v : ℤ) - (M : ℤ) - 1
  have he1_nn : 0 ≤ e1 := by omega
  have ha1 : (-e1).toNat = 0 := by omega
  rw [ha1, pow_zero, mul_one] at hdvd
  obtain ⟨q', hq'⟩ := hdvd
  -- `q * D(v) - s * d * 3^e1.toNat = D(u ++ v) * q'`
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> decide
  have hq'_bound : |q'| * (3 : ℤ) ^ Meff ≤ G * (C + d) * (3 : ℤ) ^ circuitOdds v := by
    have h1 : |q'| * |cutDenZ (u ++ v)| * (3 : ℤ) ^ Meff ≤
        (C + d) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
      have htri : |q'| * |cutDenZ (u ++ v)| ≤ |q| * |cutDenZ v| + d * (3 : ℤ) ^ e1.toNat := by
        have e : |cutDenZ (u ++ v) * q'| = |q'| * |cutDenZ (u ++ v)| := by
          rw [abs_mul, mul_comm]
        rw [← e, ← hq']
        calc |q * cutDenZ v - s * d * (3 : ℤ) ^ e1.toNat|
            ≤ |q * cutDenZ v| + |s * d * (3 : ℤ) ^ e1.toNat| := abs_sub _ _
          _ = |q| * |cutDenZ v| + d * (3 : ℤ) ^ e1.toNat := by
              rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ e1.toNat by positivity)]
      have ht1 : |q| * |cutDenZ v| * (3 : ℤ) ^ Meff ≤
          C * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
        have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds (u ++ v) := le_trans (by positivity) hq
        have := mul_le_mul hq hDv_le (abs_nonneg _) hCnn
        linarith
      have ht2 : d * (3 : ℤ) ^ e1.toNat * (3 : ℤ) ^ Meff ≤
          d * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
        have hp : (3 : ℤ) ^ e1.toNat * (3 : ℤ) ^ Meff ≤
            (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
          rw [← pow_add, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          omega
        have := mul_le_mul_of_nonneg_left hp hd.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
      linarith
    have h2 : |q'| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (G * (C + d) * (3 : ℤ) ^ circuitOdds v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      calc |q'| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v)
          ≤ |q'| * (3 : ℤ) ^ Meff * (G * |cutDenZ (u ++ v)|) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = G * (|q'| * |cutDenZ (u ++ v)| * (3 : ℤ) ^ Meff) := by ring
        _ ≤ G * ((C + d) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v) :=
            mul_le_mul_of_nonneg_left h1 hG
        _ = (G * (C + d) * (3 : ℤ) ^ circuitOdds v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- Congruence mod `D(v)`: `D(v) ∣ q' * 3^a₂ * D(u) - (-s) * d * 3^b₂`
  have hdvd_v : cutDenZ v ∣
      q' * (3 : ℤ) ^ (-e2).toNat * cutDenZ u - (-s) * d * (3 : ℤ) ^ e2.toNat := by
    have hraw : cutDenZ v ∣
        (q' * cutDenZ u) * (3 : ℤ) ^ circuitOdds v - ((-s) * d) * (3 : ℤ) ^ e1.toNat := by
      refine ⟨q - q' * (2 : ℤ) ^ circuitSteps u, ?_⟩
      have hD := cutDenZ_append_R u v
      linear_combination -hq' - q' * hD
    have hgoal : cutDenZ v ∣
        (q' * cutDenZ u) * (3 : ℤ) ^ (-e2).toNat - ((-s) * d) * (3 : ℤ) ^ e2.toNat := by
      apply toNat_exp_cancel (cutDenZ_coprime_three_pow hKv hSv) hraw
      · have he2 : (e2.toNat : ℤ) - ((-e2).toNat : ℤ) = e2 := by omega
        have hKu : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
        omega
      · omega
    convert hgoal using 1; ring
  refine ⟨q', -s, ?_, ?_⟩
  · rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hdvd_v, hq'_bound⟩

/-- **Direction flip `R → L` along a `.left` step `(u, u ++ v) → (u, v)`** (when `a = 0`, i.e.,
`M + 1 ≤ K(u) + K(u ++ v)`). Multiplies `C + d` by the gap factor `G` of `u ++ v`. -/
theorem sbState_flip_R_to_L {u v : List Circuit} {M Meff : ℕ} {d C G : ℤ}
    (hKu : 0 < circuitOdds u) (hSu : 0 < circuitSteps u)
    (ha0 : M + 1 ≤ circuitOdds u + circuitOdds (u ++ v))
    (hMeff : Meff ≤ M) (hd : 0 < d) (hG : 0 ≤ G)
    (hDu_le : |cutDenZ u| ≤ (3 : ℤ) ^ circuitOdds u)
    (hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ G * |cutDenZ (u ++ v)|)
    (hst : SBState u (u ++ v) false M Meff d C) :
    SBState u v true M Meff d (G * (C + d)) := by
  unfold SBState at hst ⊢
  obtain ⟨q, s, hs, hdvd, hq⟩ := hst
  set e1 : ℤ := (circuitOdds u + circuitOdds (u ++ v) : ℤ) - (M : ℤ) - 1
  set e2 : ℤ := (circuitOdds u + circuitOdds v : ℤ) - (M : ℤ) - 1
  have he1_nn : 0 ≤ e1 := by omega
  have ha1 : (-e1).toNat = 0 := by omega
  rw [ha1, pow_zero, mul_one] at hdvd
  obtain ⟨q', hq'⟩ := hdvd
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> decide
  have hq'_bound : |q'| * (3 : ℤ) ^ Meff ≤ G * (C + d) * (3 : ℤ) ^ circuitOdds u := by
    have h1 : |q'| * |cutDenZ (u ++ v)| * (3 : ℤ) ^ Meff ≤
        (C + d) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      have htri : |q'| * |cutDenZ (u ++ v)| ≤ |q| * |cutDenZ u| + d * (3 : ℤ) ^ e1.toNat := by
        have e : |cutDenZ (u ++ v) * q'| = |q'| * |cutDenZ (u ++ v)| := by
          rw [abs_mul, mul_comm]
        rw [← e, ← hq']
        calc |q * cutDenZ u - s * d * (3 : ℤ) ^ e1.toNat|
            ≤ |q * cutDenZ u| + |s * d * (3 : ℤ) ^ e1.toNat| := abs_sub _ _
          _ = |q| * |cutDenZ u| + d * (3 : ℤ) ^ e1.toNat := by
              rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ e1.toNat by positivity)]
      have ht1 : |q| * |cutDenZ u| * (3 : ℤ) ^ Meff ≤
          C * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
        have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds (u ++ v) := le_trans (by positivity) hq
        have := mul_le_mul hq hDu_le (abs_nonneg _) hCnn
        linarith
      have ht2 : d * (3 : ℤ) ^ e1.toNat * (3 : ℤ) ^ Meff ≤
          d * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
        have hp : (3 : ℤ) ^ e1.toNat * (3 : ℤ) ^ Meff ≤
            (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
          rw [← pow_add, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          omega
        have := mul_le_mul_of_nonneg_left hp hd.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
      linarith
    have h2 : |q'| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (G * (C + d) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      calc |q'| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v)
          ≤ |q'| * (3 : ℤ) ^ Meff * (G * |cutDenZ (u ++ v)|) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = G * (|q'| * |cutDenZ (u ++ v)| * (3 : ℤ) ^ Meff) := by ring
        _ ≤ G * ((C + d) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u) :=
            mul_le_mul_of_nonneg_left h1 hG
        _ = (G * (C + d) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hdvd_u : cutDenZ u ∣
      q' * (3 : ℤ) ^ (-e2).toNat * cutDenZ v - (-s) * d * (3 : ℤ) ^ e2.toNat := by
    have hraw : cutDenZ u ∣
        (q' * cutDenZ v) * (3 : ℤ) ^ circuitOdds u - ((-s) * d) * (3 : ℤ) ^ e1.toNat := by
      refine ⟨q - q' * (2 : ℤ) ^ circuitSteps v, ?_⟩
      have hD := cutDenZ_append_L u v
      linear_combination -hq' - q' * hD
    have hgoal : cutDenZ u ∣
        (q' * cutDenZ v) * (3 : ℤ) ^ (-e2).toNat - ((-s) * d) * (3 : ℤ) ^ e2.toNat := by
      apply toNat_exp_cancel (cutDenZ_coprime_three_pow hKu hSu) hraw
      · have he2 : (e2.toNat : ℤ) - ((-e2).toNat : ℤ) = e2 := by omega
        have hKv : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
        omega
      · omega
    convert hgoal using 1; ring
  refine ⟨q', -s, ?_, ?_⟩
  · rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · simp only [↓reduceIte]
    exact ⟨hdvd_u, hq'_bound⟩

private theorem sbState_eq_zero_contradiction {w_mul : List Circuit} {q s d : ℤ} {a b : ℕ}
    (hK : 0 < circuitOdds w_mul) (hS : 0 < circuitSteps w_mul)
    (hs : s = 1 ∨ s = -1) (hd : 0 < d) (hdlt : d < |cutDenZ w_mul|)
    (heq : q * (3 : ℤ) ^ a * cutDenZ w_mul - s * d * (3 : ℤ) ^ b = 0) : False := by
  have hdvd : cutDenZ w_mul ∣ d * (3 : ℤ) ^ b := by
    rcases hs with rfl | rfl
    · exact ⟨q * (3 : ℤ) ^ a, by linarith⟩
    · exact ⟨-(q * (3 : ℤ) ^ a), by linarith⟩
  have hdvd_d : cutDenZ w_mul ∣ d :=
    (cutDenZ_coprime_three_pow hK hS b).dvd_of_dvd_mul_right hdvd
  have hle := abs_le_of_dvd_ne_zero_w24 hdvd_d hd.ne'
  rw [abs_of_pos hd] at hle
  linarith

/-- **Stopping contradiction (`a = 0` regime, `M + 1 ≤ K(u₀) + K(v₀)`):**
If `G · (C + d) · 3^K(mul₀) < 3^Meff` and `d < |D(mul₀)|`, `SBState u₀ v₀ isL M Meff d C` is absurd. -/
theorem sbState_contradiction_a0 {u₀ v₀ : List Circuit} {isL : Bool} {M Meff : ℕ} {d C G : ℤ}
    (hKu : 0 < circuitOdds u₀) (hSu : 0 < circuitSteps u₀)
    (hKv : 0 < circuitOdds v₀) (hSv : 0 < circuitSteps v₀)
    (ha0 : M + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hMeff : Meff ≤ M) (hd : 0 < d) (hG : 0 < G)
    (hDmul_le : |cutDenZ (if isL then v₀ else u₀)| ≤
      (3 : ℤ) ^ circuitOdds (if isL then v₀ else u₀))
    (hDmul_gt : d < |cutDenZ (if isL then v₀ else u₀)|)
    (hgap : (3 : ℤ) ^ circuitOdds (if isL then u₀ else v₀) ≤
      G * |cutDenZ (if isL then u₀ else v₀)|)
    (hsmall : G * (C + d) * (3 : ℤ) ^ circuitOdds (if isL then v₀ else u₀) < (3 : ℤ) ^ Meff)
    (hst : SBState u₀ v₀ isL M Meff d C) : False := by
  obtain ⟨q, s, hs, hbody⟩ := hst
  set eZ : ℤ := (circuitOdds u₀ + circuitOdds v₀ : ℤ) - (M : ℤ) - 1
  have ha : (-eZ).toNat = 0 := by omega
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> decide
  cases isL
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody hDmul_le hDmul_gt hgap hsmall
    obtain ⟨hdvd, hq⟩ := hbody
    have hlt : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
        |cutDenZ v₀| := by
      have h1 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| *
          (3 : ℤ) ^ Meff ≤ (C + d) * (3 : ℤ) ^ circuitOdds v₀ * (3 : ℤ) ^ circuitOdds u₀ := by
        rw [ha, pow_zero, mul_one]
        have htri : |q * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| ≤
            |q| * |cutDenZ u₀| + d * (3 : ℤ) ^ eZ.toNat := by
          calc _ ≤ |q * cutDenZ u₀| + |s * d * (3 : ℤ) ^ eZ.toNat| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ eZ.toNat by positivity)]
        have ht1 : |q| * |cutDenZ u₀| * (3 : ℤ) ^ Meff ≤
            C * (3 : ℤ) ^ circuitOdds v₀ * (3 : ℤ) ^ circuitOdds u₀ := by
          have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds v₀ := le_trans (by positivity) hq
          have := mul_le_mul hq hDmul_le (abs_nonneg _) hCnn; linarith
        have ht2 : d * (3 : ℤ) ^ eZ.toNat * (3 : ℤ) ^ Meff ≤
            d * (3 : ℤ) ^ circuitOdds v₀ * (3 : ℤ) ^ circuitOdds u₀ := by
          have hp : (3 : ℤ) ^ eZ.toNat * (3 : ℤ) ^ Meff ≤
              (3 : ℤ) ^ circuitOdds v₀ * (3 : ℤ) ^ circuitOdds u₀ := by
            rw [← pow_add, ← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
          have := mul_le_mul_of_nonneg_left hp hd.le; linarith
        have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
        linarith
      have h2 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| *
          (3 : ℤ) ^ Meff * G < |cutDenZ v₀| * (3 : ℤ) ^ Meff * G := by
        have h3v : (0 : ℤ) < (3 : ℤ) ^ circuitOdds v₀ := by positivity
        calc _ ≤ G * ((C + d) * (3 : ℤ) ^ circuitOdds v₀ * (3 : ℤ) ^ circuitOdds u₀) := by
              nlinarith
          _ = (G * (C + d) * (3 : ℤ) ^ circuitOdds u₀) * (3 : ℤ) ^ circuitOdds v₀ := by ring
          _ < (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds v₀ := mul_lt_mul_of_pos_right hsmall h3v
          _ ≤ (3 : ℤ) ^ Meff * (G * |cutDenZ v₀|) := mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = |cutDenZ v₀| * (3 : ℤ) ^ Meff * G := by ring
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h2 hG.le) (by positivity)
    have h0 : q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat = 0 := by
      by_contra hne
      have := abs_le_of_dvd_ne_zero_w24 hdvd hne
      linarith
    exact sbState_eq_zero_contradiction hKu hSu hs hd hDmul_gt h0
  · simp only [↓reduceIte] at hbody hDmul_le hDmul_gt hgap hsmall
    obtain ⟨hdvd, hq⟩ := hbody
    have hlt : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
        |cutDenZ u₀| := by
      have h1 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| *
          (3 : ℤ) ^ Meff ≤ (C + d) * (3 : ℤ) ^ circuitOdds u₀ * (3 : ℤ) ^ circuitOdds v₀ := by
        rw [ha, pow_zero, mul_one]
        have htri : |q * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| ≤
            |q| * |cutDenZ v₀| + d * (3 : ℤ) ^ eZ.toNat := by
          calc _ ≤ |q * cutDenZ v₀| + |s * d * (3 : ℤ) ^ eZ.toNat| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ eZ.toNat by positivity)]
        have ht1 : |q| * |cutDenZ v₀| * (3 : ℤ) ^ Meff ≤
            C * (3 : ℤ) ^ circuitOdds u₀ * (3 : ℤ) ^ circuitOdds v₀ := by
          have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds u₀ := le_trans (by positivity) hq
          have := mul_le_mul hq hDmul_le (abs_nonneg _) hCnn; linarith
        have ht2 : d * (3 : ℤ) ^ eZ.toNat * (3 : ℤ) ^ Meff ≤
            d * (3 : ℤ) ^ circuitOdds u₀ * (3 : ℤ) ^ circuitOdds v₀ := by
          have hp : (3 : ℤ) ^ eZ.toNat * (3 : ℤ) ^ Meff ≤
              (3 : ℤ) ^ circuitOdds u₀ * (3 : ℤ) ^ circuitOdds v₀ := by
            rw [← pow_add, ← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
          have := mul_le_mul_of_nonneg_left hp hd.le; linarith
        have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
        linarith
      have h2 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| *
          (3 : ℤ) ^ Meff * G < |cutDenZ u₀| * (3 : ℤ) ^ Meff * G := by
        have h3u : (0 : ℤ) < (3 : ℤ) ^ circuitOdds u₀ := by positivity
        calc _ ≤ G * ((C + d) * (3 : ℤ) ^ circuitOdds u₀ * (3 : ℤ) ^ circuitOdds v₀) := by
              nlinarith
          _ = (G * (C + d) * (3 : ℤ) ^ circuitOdds v₀) * (3 : ℤ) ^ circuitOdds u₀ := by ring
          _ < (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds u₀ := mul_lt_mul_of_pos_right hsmall h3u
          _ ≤ (3 : ℤ) ^ Meff * (G * |cutDenZ u₀|) := mul_le_mul_of_nonneg_left hgap (by positivity)
          _ = |cutDenZ u₀| * (3 : ℤ) ^ Meff * G := by ring
      exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right h2 hG.le) (by positivity)
    have h0 : q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat = 0 := by
      by_contra hne
      have := abs_le_of_dvd_ne_zero_w24 hdvd hne
      linarith
    exact sbState_eq_zero_contradiction hKv hSv hs hd hDmul_gt h0

/-- **Stopping contradiction (`a > 0` regime, `K(u₀) + K(v₀) < M + 1`):**
When `G · (C · 3^(M - Meff + 1) + d) < 3^K(mod₀)` and `d < |D(mul₀)|`, `SBState` is absurd
(no upper bound on `M` needed when `Meff = M`!). -/
theorem sbState_contradiction_apos {u₀ v₀ : List Circuit} {isL : Bool} {M Meff : ℕ} {d C G : ℤ}
    (hKu : 0 < circuitOdds u₀) (hSu : 0 < circuitSteps u₀)
    (hKv : 0 < circuitOdds v₀) (hSv : 0 < circuitSteps v₀)
    (hapos : circuitOdds u₀ + circuitOdds v₀ < M + 1)
    (hMeff : Meff ≤ M) (hd : 0 < d) (hG : 0 < G)
    (hDmul_le : |cutDenZ (if isL then v₀ else u₀)| ≤
      (3 : ℤ) ^ circuitOdds (if isL then v₀ else u₀))
    (hDmul_gt : d < |cutDenZ (if isL then v₀ else u₀)|)
    (hgap : (3 : ℤ) ^ circuitOdds (if isL then u₀ else v₀) ≤
      G * |cutDenZ (if isL then u₀ else v₀)|)
    (hsmall : G * (C * (3 : ℤ) ^ (M - Meff + 1) + d) <
      (3 : ℤ) ^ circuitOdds (if isL then u₀ else v₀))
    (hst : SBState u₀ v₀ isL M Meff d C) : False := by
  obtain ⟨q, s, hs, hbody⟩ := hst
  set eZ : ℤ := (circuitOdds u₀ + circuitOdds v₀ : ℤ) - (M : ℤ) - 1
  have hb : eZ.toNat = 0 := by omega
  have ha : (-eZ).toNat + circuitOdds u₀ + circuitOdds v₀ = M + 1 := by omega
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> decide
  cases isL
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody hDmul_le hDmul_gt hgap hsmall
    obtain ⟨hdvd, hq⟩ := hbody
    have hlt : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
        |cutDenZ v₀| := by
      have h1 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| ≤
          C * (3 : ℤ) ^ (M - Meff + 1) + d := by
        rw [hb, pow_zero, mul_one]
        have htri : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d| ≤
            |q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ u₀| + d := by
          calc _ ≤ |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀| + |s * d| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ (-eZ).toNat by positivity)]
        have ht1 : (|q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ u₀|) * (3 : ℤ) ^ Meff ≤
            (C * (3 : ℤ) ^ (M - Meff + 1)) * (3 : ℤ) ^ Meff := by
          have hp : (3 : ℤ) ^ circuitOdds v₀ * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds u₀) =
              (3 : ℤ) ^ (M - Meff + 1) * (3 : ℤ) ^ Meff := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds v₀ := le_trans (by positivity) hq
          calc (|q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ u₀|) * (3 : ℤ) ^ Meff
              = (|q| * (3 : ℤ) ^ Meff) * ((3 : ℤ) ^ (-eZ).toNat * |cutDenZ u₀|) := by ring
            _ ≤ (C * (3 : ℤ) ^ circuitOdds v₀) * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds u₀) :=
                mul_le_mul hq (mul_le_mul_of_nonneg_left hDmul_le (by positivity))
                  (by positivity) hCnn
            _ = C * ((3 : ℤ) ^ circuitOdds v₀ * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds u₀)) := by
                ring
            _ = (C * (3 : ℤ) ^ (M - Meff + 1)) * (3 : ℤ) ^ Meff := by rw [hp]; ring
        have ht1' := le_of_mul_le_mul_right ht1 (by positivity : (0 : ℤ) < (3 : ℤ) ^ Meff)
        linarith
      have h2 : G * |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
          G * |cutDenZ v₀| := by
        calc G * _ ≤ G * (C * (3 : ℤ) ^ (M - Meff + 1) + d) := mul_le_mul_of_nonneg_left h1 hG.le
          _ < (3 : ℤ) ^ circuitOdds v₀ := hsmall
          _ ≤ G * |cutDenZ v₀| := hgap
      exact lt_of_mul_lt_mul_left h2 hG.le
    have h0 : q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ u₀ - s * d * (3 : ℤ) ^ eZ.toNat = 0 := by
      by_contra hne
      have := abs_le_of_dvd_ne_zero_w24 hdvd hne
      linarith
    exact sbState_eq_zero_contradiction hKu hSu hs hd hDmul_gt h0
  · simp only [↓reduceIte] at hbody hDmul_le hDmul_gt hgap hsmall
    obtain ⟨hdvd, hq⟩ := hbody
    have hlt : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
        |cutDenZ u₀| := by
      have h1 : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| ≤
          C * (3 : ℤ) ^ (M - Meff + 1) + d := by
        rw [hb, pow_zero, mul_one]
        have htri : |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d| ≤
            |q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ v₀| + d := by
          calc _ ≤ |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀| + |s * d| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_mul, hsabs, one_mul, abs_of_pos hd,
                abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ (-eZ).toNat by positivity)]
        have ht1 : (|q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ v₀|) * (3 : ℤ) ^ Meff ≤
            (C * (3 : ℤ) ^ (M - Meff + 1)) * (3 : ℤ) ^ Meff := by
          have hp : (3 : ℤ) ^ circuitOdds u₀ * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds v₀) =
              (3 : ℤ) ^ (M - Meff + 1) * (3 : ℤ) ^ Meff := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hCnn : (0 : ℤ) ≤ C * (3 : ℤ) ^ circuitOdds u₀ := le_trans (by positivity) hq
          calc (|q| * (3 : ℤ) ^ (-eZ).toNat * |cutDenZ v₀|) * (3 : ℤ) ^ Meff
              = (|q| * (3 : ℤ) ^ Meff) * ((3 : ℤ) ^ (-eZ).toNat * |cutDenZ v₀|) := by ring
            _ ≤ (C * (3 : ℤ) ^ circuitOdds u₀) * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds v₀) :=
                mul_le_mul hq (mul_le_mul_of_nonneg_left hDmul_le (by positivity))
                  (by positivity) hCnn
            _ = C * ((3 : ℤ) ^ circuitOdds u₀ * ((3 : ℤ) ^ (-eZ).toNat * (3 : ℤ) ^ circuitOdds v₀)) := by
                ring
            _ = (C * (3 : ℤ) ^ (M - Meff + 1)) * (3 : ℤ) ^ Meff := by rw [hp]; ring
        have ht1' := le_of_mul_le_mul_right ht1 (by positivity : (0 : ℤ) < (3 : ℤ) ^ Meff)
        linarith
      have h2 : G * |q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat| <
          G * |cutDenZ u₀| := by
        calc G * _ ≤ G * (C * (3 : ℤ) ^ (M - Meff + 1) + d) := mul_le_mul_of_nonneg_left h1 hG.le
          _ < (3 : ℤ) ^ circuitOdds u₀ := hsmall
          _ ≤ G * |cutDenZ u₀| := hgap
      exact lt_of_mul_lt_mul_left h2 hG.le
    have h0 : q * (3 : ℤ) ^ (-eZ).toNat * cutDenZ v₀ - s * d * (3 : ℤ) ^ eZ.toNat = 0 := by
      by_contra hne
      have := abs_le_of_dvd_ne_zero_w24 hdvd hne
      linarith
    exact sbState_eq_zero_contradiction hKv hSv hs hd hDmul_gt h0

end SBDescentCore

/-! ## Section 3: Top-Down Stern–Brocot Descent Driver (`sbBuild`, `sbDescentBound`) -/

section SBDriver

/-- Top-down Stern–Brocot pair builder: `sbBuild (b :: p) u₀ v₀` applies step `b` at the TOP of
`sbBuild p u₀ v₀` (`false` = `.left`, `true` = `.right`), so induction on `p` peels from the top. -/
def sbBuild : List Bool → List Circuit → List Circuit → List Circuit × List Circuit
  | [], u, v => (u, v)
  | false :: p, u, v => let uv := sbBuild p u v; (uv.1, uv.1 ++ uv.2)
  | true :: p, u, v => let uv := sbBuild p u v; (uv.1 ++ uv.2, uv.2)

/-- Signature mirror of `sbBuild` on pairs `(K, S)`. -/
def sbSigBuild : List Bool → ℕ × ℕ → ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [], a, b => (a, b)
  | false :: p, a, b => let ab := sbSigBuild p a b; (ab.1, (ab.1.1 + ab.2.1, ab.1.2 + ab.2.2))
  | true :: p, a, b => let ab := sbSigBuild p a b; ((ab.1.1 + ab.2.1, ab.1.2 + ab.2.2), ab.2)

/-- Computable universal Padé overhead tracker along a top-down path `p`:
multiplies `C + d` by `(K(mod)^9 + 1)` ONLY at direction flips (`L ↔ R`), with zero growth on
same-direction peels. -/
def sbDescentBound : List Bool → ℕ × ℕ → ℕ × ℕ → Bool → ℤ → ℤ → Bool × ℤ
  | [], _, _, isL, C, _ => (isL, C)
  | false :: p, a, b, true, C, d => sbDescentBound p a b true C d
  | true :: p, a, b, false, C, d => sbDescentBound p a b false C d
  | true :: p, a, b, true, C, d =>
      let ab := sbSigBuild p a b
      let ku_top : ℤ := (ab.1.1 + ab.2.1 : ℕ)
      sbDescentBound p a b false ((ku_top ^ 9 + 1) * (C + d)) d
  | false :: p, a, b, false, C, d =>
      let ab := sbSigBuild p a b
      let kv_top : ℤ := (ab.1.1 + ab.2.1 : ℕ)
      sbDescentBound p a b true ((kv_top ^ 9 + 1) * (C + d)) d

theorem sbBuild_standard (p : List Bool) {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    StandardPair u₀ v₀ (sbBuild p u v).1 (sbBuild p u v).2 := by
  induction p with
  | nil => exact h
  | cons m p ih =>
    cases m
    · exact StandardPair.left ih
    · exact StandardPair.right ih

theorem sbBuild_sig (p : List Bool) (u v : List Circuit) :
    sbSigBuild p (circuitOdds u, circuitSteps u) (circuitOdds v, circuitSteps v) =
      ((circuitOdds (sbBuild p u v).1, circuitSteps (sbBuild p u v).1),
        (circuitOdds (sbBuild p u v).2, circuitSteps (sbBuild p u v).2)) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    cases m <;> simp only [sbSigBuild, sbBuild, ih, odds_append, steps_append]

private theorem sbBuild_counts_ge (p : List Bool) (u₀ v₀ : List Circuit) :
    circuitOdds u₀ ≤ circuitOdds (sbBuild p u₀ v₀).1 ∧
    circuitOdds v₀ ≤ circuitOdds (sbBuild p u₀ v₀).2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons m p ih =>
    cases m <;> simp only [sbBuild, odds_append] <;> omega

private theorem sbDescentBound_ge (p : List Bool) (a b : ℕ × ℕ) (isL : Bool) (C d : ℤ)
    (hC : 0 ≤ C) (hd : 0 < d) :
    C ≤ (sbDescentBound p a b isL C d).2 := by
  induction p generalizing isL C with
  | nil => exact le_rfl
  | cons m p ih =>
    cases m <;> cases isL
    · simp only [sbDescentBound]
      have h1 : C ≤ (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 * (C + d) + (C + d) := by
        have hnn : (0 : ℤ) ≤ (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 * (C + d) := by
          positivity
        linarith
      have h2 : C ≤ ((((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 + 1) * (C + d) := by
        linarith
      exact le_trans h2 (ih true _ (le_trans hC h2))
    · simp only [sbDescentBound]; exact ih true C hC
    · simp only [sbDescentBound]; exact ih false C hC
    · simp only [sbDescentBound]
      have h1 : C ≤ (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 * (C + d) + (C + d) := by
        have hnn : (0 : ℤ) ≤ (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 * (C + d) := by
          positivity
        linarith
      have h2 : C ≤ ((((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) ^ 9 + 1) * (C + d) := by
        linarith
      exact le_trans h2 (ih false _ (le_trans hC h2))

/-- **Pure `a = 0` Stern–Brocot descent driver:** if `M + 1 ≤ K(u₀) + K(v₀)`, descends any
top-down path `p` from `sbBuild p u₀ v₀` to `(u₀, v₀)` tracking exact universal Padé overhead. -/
theorem sbState_descend_a0 (p : List Bool) {u₀ v₀ : List Circuit}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    {isL : Bool} {M Meff : ℕ} {d C : ℤ}
    (hM : M + 1 ≤ circuitOdds u₀ + circuitOdds v₀) (hMeff : Meff ≤ M) (hd : 0 < d)
    (hKu0 : 2 ≤ circuitOdds u₀) (_hKv0 : 2 ≤ circuitOdds v₀)
    (ht : TightBounds (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2)
    (hst : SBState (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2 isL M Meff d C) :
    let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
      (circuitOdds v₀, circuitSteps v₀) isL C d
    SBState u₀ v₀ res.1 M Meff d res.2 := by
  induction p generalizing isL C with
  | nil => exact hst
  | cons m p ih =>
    have hsp := sbBuild_standard p h0
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' hsp
    obtain ⟨hKu_ge, hKv_ge⟩ := sbBuild_counts_ge p u₀ v₀
    have hsig := sbBuild_sig p u₀ v₀
    cases m
    · -- `false`: top step is `.left` `(u', u' ++ v')`
      simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_left ht
      cases isL
      · -- `R → L` flip!
        have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
            (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)|) :=
          two_sided_gap_bound (by rw [steps_append]; omega) (by rw [odds_append]; omega)
        have hst' := sbState_flip_R_to_L (by omega) (by omega)
          (by rw [odds_append]; omega) hMeff hd (by positivity)
          (abs_cutDenZ_le_three_pow ht'.1) hgap hst
        have hres := ih ht' hst'
        simpa only [sbDescentBound, hsig, odds_append] using hres
      · -- `L → L` zero-cost peel!
        have hst' := sbState_peel_left_same (by omega) (by omega) hst
        simpa only [sbDescentBound] using ih ht' hst'
    · -- `true`: top step is `.right` `(u' ++ v', v')`
      simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_right hsp ht
      cases isL
      · -- `R → R` zero-cost peel!
        have hst' := sbState_peel_right_same (by omega) (by omega) hst
        simpa only [sbDescentBound] using ih ht' hst'
      · -- `L → R` flip!
        have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
            (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)|) :=
          two_sided_gap_bound (by rw [steps_append]; omega) (by rw [odds_append]; omega)
        have hst' := sbState_flip_L_to_R (by omega) (by omega)
          (by rw [odds_append]; omega) hMeff hd (by positivity)
          (abs_cutDenZ_le_three_pow ht'.2.1) hgap hst
        have hres := ih ht' hst'
        simpa only [sbDescentBound, hsig, odds_append] using hres

/-- **Universal all-`M` Stern–Brocot descent refutation (`Meff = M`, ZERO upper bound on `M`!):**
Handles BOTH `M + 1 ≤ K(u₀) + K(v₀)` (full descent to `(u₀, v₀)`) AND `M + 1 > K(u₀) + K(v₀)`
(automatic early `a > 0` stop at the first flip node where `K(u') + K(v') < M + 1`, using
monotonicity of `n ↦ 3^n / (n^9 + 1)` for `n ≥ 10`). -/
theorem sbState_refute_all_M (p : List Bool) {u₀ v₀ : List Circuit}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    {isL : Bool} {M : ℕ} {d C : ℤ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hKu0 : 10 ≤ circuitOdds u₀) (hKv0 : 10 ≤ circuitOdds v₀)
    (hd_lt_u0 : d < |cutDenZ u₀|) (hd_lt_v0 : d < |cutDenZ v₀|)
    (hsmall_a0 :
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) isL C d
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      ((kmod : ℤ) ^ 9 + 1) * (res.2 + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ M)
    (hsmall_apos :
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) isL C d
      let kmin : ℕ := min (circuitOdds u₀) (circuitOdds v₀)
      ((kmin : ℤ) ^ 9 + 1) * (3 * res.2 + d) < (3 : ℤ) ^ kmin)
    (ht : TightBounds (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2)
    (hst : SBState (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2 isL M M d C) : False := by
  induction p generalizing isL C with
  | nil =>
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' h0
    simp only [sbBuild] at ht hst
    simp only [sbDescentBound] at hsmall_a0 hsmall_apos
    have hgap_u : (3 : ℤ) ^ circuitOdds u₀ ≤ ((circuitOdds u₀ : ℤ) ^ 9 + 1) * |cutDenZ u₀| :=
      two_sided_gap_bound (by omega) (by omega)
    have hgap_v : (3 : ℤ) ^ circuitOdds v₀ ≤ ((circuitOdds v₀ : ℤ) ^ 9 + 1) * |cutDenZ v₀| :=
      two_sided_gap_bound (by omega) (by omega)
    rcases le_or_gt (M + 1) (circuitOdds u₀ + circuitOdds v₀) with ha0 | hapos
    · apply sbState_contradiction_a0 (isL := isL) (C := C) (by omega) (by omega) (by omega) (by omega) ha0
        le_rfl hd (G := ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1)
        (by positivity)
      · cases isL <;> [exact abs_cutDenZ_le_three_pow ht.1; exact abs_cutDenZ_le_three_pow ht.2.1]
      · cases isL <;> [exact hd_lt_u0; exact hd_lt_v0]
      · cases isL <;> [exact hgap_v; exact hgap_u]
      · cases isL <;> exact hsmall_a0
      · exact hst
    · -- `a > 0` stop at `(u₀, v₀)`!
      have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
          (if isL then circuitOdds u₀ else circuitOdds v₀) := by
        cases isL <;> [exact min_le_right _ _; exact min_le_left _ _]
      have hmono := three_pow_div_poly_mono (by omega : 10 ≤ min (circuitOdds u₀) (circuitOdds v₀))
        hmod_ge
      have hsm : (((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) *
          (C * (3 : ℤ) ^ (M - M + 1) + d) <
          (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) := by
        rw [Nat.sub_self, zero_add, pow_one]
        have hpos : (0 : ℤ) < 3 * C + d := by linarith
        have h1 : (((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) *
            (C * 3 + d) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
            (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) *
            (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
          calc _ = (((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) *
                  (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) * (3 * C + d) := by ring
            _ ≤ (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) * (3 * C + d) :=
                mul_le_mul_of_nonneg_right hmono hpos.le
            _ = (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 * C + d) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) := by ring
            _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) :=
                mul_lt_mul_of_pos_right hsmall_apos (by positivity)
            _ = _ := by ring
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      apply sbState_contradiction_apos (isL := isL) (C := C) (by omega) (by omega) (by omega)
        (by omega) hapos le_rfl hd
        (G := ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) (by positivity)
      · cases isL <;> [exact abs_cutDenZ_le_three_pow ht.1; exact abs_cutDenZ_le_three_pow ht.2.1]
      · cases isL <;> [exact hd_lt_u0; exact hd_lt_v0]
      · cases isL <;> [exact hgap_v; exact hgap_u]
      · cases isL <;> exact hsm
      · exact hst
  | cons m p ih =>
    have hsp := sbBuild_standard p h0
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' hsp
    obtain ⟨hKu_ge, hKv_ge⟩ := sbBuild_counts_ge p u₀ v₀
    have hsig := sbBuild_sig p u₀ v₀
    -- Helper: if `d < |D(z)|` at `(u₀, v₀)`, Wait: for an intermediate early `a > 0` stop at
    -- `(u', v')`, we need `d < |D(mul')|`. Notice `3^K(mul') ≤ (K(mul')^9 + 1) * |D(mul')|`
    -- and `(kmin^9 + 1) * (3 * res.2 + d) < 3^kmin` ALREADY implies `d < |D(mul')|` for ANY
    -- `kmin ≤ K(mul')`!
    have hd_lt_any : ∀ w : List Circuit, min (circuitOdds u₀) (circuitOdds v₀) ≤ circuitOdds w →
        1 ≤ circuitSteps w → d < |cutDenZ w| := by
      intro w hKw hSw
      have hgap_w : (3 : ℤ) ^ circuitOdds w ≤ ((circuitOdds w : ℤ) ^ 9 + 1) * |cutDenZ w| :=
        two_sided_gap_bound hSw (by omega)
      have hmono := three_pow_div_poly_mono (by omega : 10 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hKw
      have hres_ge : C ≤ (sbDescentBound (m :: p) (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) isL C d).2 := sbDescentBound_ge _ _ _ _ _ _ hC hd
      have h3d : (0 : ℤ) ≤ (sbDescentBound (m :: p) (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) isL C d).2 := le_trans hC hres_ge
      have hsm_d : (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * d <
          (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
        have hle : (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * d ≤
            (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) *
              (3 * (sbDescentBound (m :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) isL C d).2 + d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact lt_of_le_of_lt hle hsmall_apos
      have h1 : (((circuitOdds w : ℤ) ^ 9 + 1) * d) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
          (((circuitOdds w : ℤ) ^ 9 + 1) * |cutDenZ w|) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
        calc _ = (((circuitOdds w : ℤ) ^ 9 + 1) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * d := by
              ring
          _ ≤ (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 : ℤ) ^ circuitOdds w * d :=
              mul_le_mul_of_nonneg_right hmono hd.le
          _ = (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * d * (3 : ℤ) ^ circuitOdds w := by
              ring
          _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) * (3 : ℤ) ^ circuitOdds w :=
              mul_lt_mul_of_pos_right hsm_d (by positivity)
          _ ≤ (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                (((circuitOdds w : ℤ) ^ 9 + 1) * |cutDenZ w|) :=
              mul_le_mul_of_nonneg_left hgap_w (by positivity)
          _ = _ := by ring
      have h2 := lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀))
      exact lt_of_mul_lt_mul_left h2 (by positivity : (0 : ℤ) ≤ (circuitOdds w : ℤ) ^ 9 + 1)
    cases m
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_left ht
      cases isL
      · -- `R → L` flip at `(u', u' ++ v')`!
        rcases le_or_gt (M + 1) (circuitOdds (sbBuild p u₀ v₀).1 +
            circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) with ha0 | hapos
        · have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
              (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)|) :=
            two_sided_gap_bound (by rw [steps_append]; omega) (by rw [odds_append]; omega)
          have hst' := sbState_flip_R_to_L (by omega) (by omega) ha0 le_rfl hd (by positivity)
            (abs_cutDenZ_le_three_pow ht'.1) hgap hst
          have hC' : 0 ≤ (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              (C + d)) := by positivity
          apply ih hC' _ _ ht' hst'
          · simpa only [sbDescentBound, hsig, odds_append] using hsmall_a0
          · simpa only [sbDescentBound, hsig, odds_append] using hsmall_apos
        · -- Early `a > 0` stop right here at `(u', u' ++ v')`!
          have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
              circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [odds_append]; omega
          have hmono := three_pow_div_poly_mono
            (by omega : 10 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hmod_ge
          have hres_ge : C ≤ (sbDescentBound (false :: p) (circuitOdds u₀, circuitSteps u₀)
              (circuitOdds v₀, circuitSteps v₀) false C d).2 :=
            sbDescentBound_ge _ _ _ _ _ _ hC hd
          have hsm : (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              (C * (3 : ℤ) ^ (M - M + 1) + d)) <
              (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [Nat.sub_self, zero_add, pow_one]
            have hCd : 3 * C + d ≤ 3 * (sbDescentBound (false :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) false C d).2 + d := by linarith
            have hsm0 : (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 * C + d) <
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCd (by positivity)) hsmall_apos
            have h1 : (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                (C * 3 + d)) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
                (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
              calc _ = (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                      (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * (3 * C + d) := by ring
                _ ≤ (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                      (3 * C + d) := mul_le_mul_of_nonneg_right hmono (by linarith)
                _ = (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 * C + d) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by ring
                _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
                    mul_lt_mul_of_pos_right hsm0 (by positivity)
                _ = _ := by ring
            exact lt_of_mul_lt_mul_right h1 (by positivity)
          exact sbState_contradiction_apos (isL := false) (C := C) (by omega) (by omega)
            (by rw [odds_append]; omega) (by rw [steps_append]; omega) hapos le_rfl hd
            (G := (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1)
            (by positivity) (abs_cutDenZ_le_three_pow ht.1)
            (hd_lt_any (sbBuild p u₀ v₀).1 (by omega) (by omega))
            (two_sided_gap_bound (S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (by rw [steps_append]; omega) (by rw [odds_append]; omega))
            hsm hst
      · -- `L → L` zero-cost peel!
        have hst' := sbState_peel_left_same (by omega) (by omega) hst
        exact ih hC (by dsimp only [sbDescentBound] at hsmall_a0 ⊢; exact hsmall_a0)
          (by dsimp only [sbDescentBound] at hsmall_apos ⊢; exact hsmall_apos) ht' hst'
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_right hsp ht
      cases isL
      · -- `R → R` zero-cost peel!
        have hst' := sbState_peel_right_same (by omega) (by omega) hst
        exact ih hC (by dsimp only [sbDescentBound] at hsmall_a0 ⊢; exact hsmall_a0)
          (by dsimp only [sbDescentBound] at hsmall_apos ⊢; exact hsmall_apos) ht' hst'
      · -- `L → R` flip at `(u' ++ v', v')`!
        rcases le_or_gt (M + 1) (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) +
            circuitOdds (sbBuild p u₀ v₀).2) with ha0 | hapos
        · have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
              (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)|) :=
            two_sided_gap_bound (by rw [steps_append]; omega) (by rw [odds_append]; omega)
          have hst' := sbState_flip_L_to_R (by omega) (by omega) ha0 le_rfl hd (by positivity)
            (abs_cutDenZ_le_three_pow ht'.2.1) hgap hst
          have hC' : 0 ≤ (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              (C + d)) := by positivity
          apply ih hC' _ _ ht' hst'
          · simpa only [sbDescentBound, hsig, odds_append] using hsmall_a0
          · simpa only [sbDescentBound, hsig, odds_append] using hsmall_apos
        · -- Early `a > 0` stop right here at `(u' ++ v', v')`!
          have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
              circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [odds_append]; omega
          have hmono := three_pow_div_poly_mono
            (by omega : 10 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hmod_ge
          have hres_ge : C ≤ (sbDescentBound (true :: p) (circuitOdds u₀, circuitSteps u₀)
              (circuitOdds v₀, circuitSteps v₀) true C d).2 :=
            sbDescentBound_ge _ _ _ _ _ _ hC hd
          have hsm : (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
              (C * (3 : ℤ) ^ (M - M + 1) + d)) <
              (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [Nat.sub_self, zero_add, pow_one]
            have hCd : 3 * C + d ≤ 3 * (sbDescentBound (true :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) true C d).2 + d := by linarith
            have hsm0 : (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 * C + d) <
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCd (by positivity)) hsmall_apos
            have h1 : (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                (C * 3 + d)) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
                (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
              calc _ = (((circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1) *
                      (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * (3 * C + d) := by ring
                _ ≤ (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                      (3 * C + d) := mul_le_mul_of_nonneg_right hmono (by linarith)
                _ = (((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) ^ 9 + 1) * (3 * C + d) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by ring
                _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
                    mul_lt_mul_of_pos_right hsm0 (by positivity)
                _ = _ := by ring
            exact lt_of_mul_lt_mul_right h1 (by positivity)
          exact sbState_contradiction_apos (isL := true) (C := C) (by rw [odds_append]; omega)
            (by rw [steps_append]; omega) (by omega) (by omega) hapos le_rfl hd
            (G := (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) ^ 9 + 1)
            (by positivity) (abs_cutDenZ_le_three_pow ht.2.1)
            (hd_lt_any (sbBuild p u₀ v₀).2 (by omega) (by omega))
            (two_sided_gap_bound (S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (by rw [steps_append]; omega) (by rw [odds_append]; omega))
            hsm hst

private theorem christoffel_prefix_disc_one_w24 {u v X M : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M) :
    PrefixDiscrepancyLe24 (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) 1 X := by
  intro p r hpr
  have h1 := (christoffel_prefix_height huv
    (show u ++ v = p ++ (r ++ M) by rw [heq, hpr, List.append_assoc])).2
  unfold kdet at h1
  have hZ : (circuitSteps p : ℤ) * circuitOdds (u ++ v) ≤
      (circuitOdds p : ℤ) * circuitSteps (u ++ v) + 1 * circuitOdds (u ++ v) := by linarith
  exact_mod_cast hZ

/-- **Flagship 1 — Past-`K(v)` Bounded-Discrepancy `3n + d` / Collatz Exclusion (ALL `1 ≤ K(X) ≤ K - M_min`).**
For ANY anchor `(u₀, v₀)` (`10 ≤ K(u₀), K(v₀)`), ANY top-down Stern–Brocot path `p`, and ANY
bounded-discrepancy prefix rewrite `X' ++ M` of `(u ++ v)` (`3^K < 2^S ≤ 2 · 3^K`, straddling OR
positive-cone semiconvergent!), if `d < |D(u₀)|, |D(v₀)|` and the descent bound passes, then
`X' ++ M` carries NO `3n + d` cycle (and in particular NO Collatz cycle when `d = 1`). -/
theorem sb_descent_bounded_disc_no_dcycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {B d x : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 10 ≤ circuitOdds u₀) (hKv0 : 10 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X) (hKX1 : 1 ≤ circuitOdds X)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) B X')
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hd : 0 < d) (hd_lt_u0 : (d : ℤ) < |cutDenZ u₀|) (hd_lt_v0 : (d : ℤ) < |cutDenZ v₀|)
    (hsmall_a0 :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := (d : ℤ) * ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ) * (2 : ℤ) ^ (B + 1))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit d
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      ((kmod : ℤ) ^ 9 + 1) * (res.2 + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ circuitOdds Mw)
    (hsmall_apos :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := (d : ℤ) * ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ) * (2 : ℤ) ^ (B + 1))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit d
      let kmin : ℕ := min (circuitOdds u₀) (circuitOdds v₀)
      ((kmin : ℤ) ^ 9 + 1) * (3 * res.2 + d) < (3 : ℤ) ^ kmin) :
    ¬ DPath d x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  have hKw : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  have hcyc : cutDenZ (u ++ v) ∣ (d : ℤ) * defectZ (X' ++ Mw) := by
    rw [← hDeq]; exact dcycle_dvd_defectZ_w24 hp
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hDpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ; have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      exact_mod_cast hlt
    linarith
  have hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound (S := circuitSteps (u ++ v)) (K := circuitOdds (u ++ v))
      (by rw [steps_append]; omega) (by rw [odds_append]; omega)
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v)| =
        cutDenZ (u ++ v) := abs_of_pos hDpos
    rwa [habs] at h1
  -- Bound `|W(X') - W(X)| ≤ K * 2^(B+1) * 3^K(X)`
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hdiscX : PrefixDiscrepancyLe24 (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) 1 X :=
    christoffel_prefix_disc_one_w24 huv heq
  have hWX' := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX' (by omega) hdisc
  have hWX := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX (by omega) hdiscX
  have hc2X' : countTwoOne X' ≤ circuitOdds (u ++ v) := by
    have := (flat_signature_bijection hX').2.1; omega
  have hc2X : countTwoOne X ≤ circuitOdds (u ++ v) := by
    have := (flat_signature_bijection hX).2.1; omega
  have hW_le' : flatDefectWeight X' ≤
      circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' ≤
        circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
      rw [hKX]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc2X')
    have h9 : 9 * flatDefectWeight X' ≤ 9 * (circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X) := by
      have := le_trans hWX' h1; omega
    exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hW_le : flatDefectWeight X ≤
      circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
    have h2 : 2 ^ 2 ≤ 2 ^ (B + 1) ∨ B = 0 := by
      rcases Nat.eq_zero_or_pos B with rfl | hB
      · exact Or.inr rfl
      · exact Or.inl (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases h2 with h2le | rfl
    · have h1 : countTwoOne X * 2 ^ 2 * 3 ^ circuitOdds X ≤
          circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hc2X h2le)
      have h9 : 9 * flatDefectWeight X ≤ 9 * (circuitOdds (u ++ v) * 2 ^ (B + 1) * 3 ^ circuitOdds X) := by
        have := le_trans hWX h1; omega
      exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
    · have h1 : 9 * flatDefectWeight X ≤ circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X := by
        have := Nat.mul_le_mul_right (3 ^ circuitOdds X) (Nat.mul_le_mul_right 4 hc2X)
        exact le_trans hWX this
      have h9 : 9 * flatDefectWeight X ≤ 9 * (circuitOdds (u ++ v) * 2 ^ (0 + 1) * 3 ^ circuitOdds X) := by
        have h4 : circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X =
            2 * (circuitOdds (u ++ v) * 2 ^ (0 + 1) * 3 ^ circuitOdds X) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ circuitOdds Mw ≤
      ((circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have hdiff : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| ≤
        (circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by
      have ha : (flatDefectWeight X' : ℤ) ≤
          (circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by
        exact_mod_cast hW_le'
      have hb : (flatDefectWeight X : ℤ) ≤
          (circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by
        exact_mod_cast hW_le
      have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
      have h0b : (0 : ℤ) ≤ flatDefectWeight X := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) *
            (3 : ℤ) ^ circuitOdds Mw := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = ((circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
          rw [hKw, pow_add]; ring
  have hst := sbState_init huv heq hX' hSX hKX1 le_rfl (by exact_mod_cast hd) (by positivity)
    (by positivity) hDpos (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  have hCe : (d : ℤ) * ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) *
      (1 + 8 * ((circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1))) =
      (d : ℤ) * ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) *
      (1 + 8 * (circuitOdds (u ++ v) : ℤ) * (2 : ℤ) ^ (B + 1)) := by ring
  rw [hCe] at hst
  exact sbState_refute_all_M p h0 (by exact_mod_cast hd) (by positivity) hKu0 hKv0
    hd_lt_u0 hd_lt_v0 hsmall_a0 hsmall_apos ht hst

/-- **Flagship 2 — Past-`K(v)` Bounded-Discrepancy Collatz Cycle Exclusion (`d = 1`, `B = 1` sharp).**
Uses `4 / 9 ≤ 1` to replace `1 + 8 · K · 4` with the tighter `1 + 8 · K`, excluding every `B = 1`
prefix rewrite `X' ++ Mw` of `sbBuild p u₀ v₀` with `1 ≤ K(X)` and `K(Mw) ≥ M_min` (zero upper
bound on `K(Mw)`!). -/
theorem sb_descent_B1_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {x : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 10 ≤ circuitOdds u₀) (hKv0 : 10 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X) (hKX1 : 1 ≤ circuitOdds X)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) 1 X')
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall_a0 :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ circuitOdds Mw)
    (hsmall_apos :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmin : ℕ := min (circuitOdds u₀) (circuitOdds v₀)
      ((kmin : ℤ) ^ 9 + 1) * (3 * res.2 + 1) < (3 : ℤ) ^ kmin) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  obtain ⟨hKu0', hSu0', hKv0', hSv0'⟩ := sp_counts' h0
  have hKw : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_w24 hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound (S := circuitSteps (u ++ v)) (K := circuitOdds (u ++ v))
      (by rw [steps_append]; omega) (by rw [odds_append]; omega)
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v)| =
        cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hdiscX := christoffel_prefix_disc_one_w24 huv heq
  have hWX' := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX' (by omega) hdisc
  have hWX := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX (by omega) hdiscX
  have hc2X' : countTwoOne X' ≤ circuitOdds (u ++ v) := by
    have := (flat_signature_bijection hX').2.1; omega
  have hc2X : countTwoOne X ≤ circuitOdds (u ++ v) := by
    have := (flat_signature_bijection hX).2.1; omega
  have hW_le' : flatDefectWeight X' ≤ circuitOdds (u ++ v) * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X' * 2 ^ (1 + 1) * 3 ^ circuitOdds X' ≤
        circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X := by
      rw [hKX]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hc2X')
    have h9 : 9 * flatDefectWeight X' ≤ 9 * (circuitOdds (u ++ v) * 3 ^ circuitOdds X) := by
      have h4 : circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X =
          4 * (circuitOdds (u ++ v) * 3 ^ circuitOdds X) := by ring
      have := le_trans hWX' h1; omega
    exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hW_le : flatDefectWeight X ≤ circuitOdds (u ++ v) * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X * 2 ^ (1 + 1) * 3 ^ circuitOdds X ≤
        circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hc2X)
    have h9 : 9 * flatDefectWeight X ≤ 9 * (circuitOdds (u ++ v) * 3 ^ circuitOdds X) := by
      have h4 : circuitOdds (u ++ v) * 4 * 3 ^ circuitOdds X =
          4 * (circuitOdds (u ++ v) * 3 ^ circuitOdds X) := by ring
      have := le_trans hWX h1; omega
    exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ circuitOdds Mw ≤
      (circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have hdiff : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| ≤
        (circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds X := by
      have ha : (flatDefectWeight X' : ℤ) ≤ (circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds X := by
        exact_mod_cast hW_le'
      have hb : (flatDefectWeight X : ℤ) ≤ (circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds X := by
        exact_mod_cast hW_le
      have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
      have h0b : (0 : ℤ) ≤ flatDefectWeight X := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds Mw :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (circuitOdds (u ++ v) : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) := by rw [hKw, pow_add]; ring
  have hst0 := sbState_init huv heq hX' hSX hKX1 le_rfl one_pos (by positivity)
    (by positivity) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  have hst : SBState u v true (circuitOdds Mw) (circuitOdds Mw) 1
      (((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * (1 + 8 * (circuitOdds (u ++ v) : ℤ))) := by
    simpa only [one_mul] using hst0
  have hSu0_3 : 3 ≤ circuitSteps u₀ := by
    have hfl := (sp_flat' h0).1; have := flat_signature_bijection hfl; omega
  have hgt_u0 : (1 : ℤ) < |cutDenZ u₀| := abs_two_pow_sub_three_pow_gt_one hSu0_3 (by omega)
  have hgt_v0 : (1 : ℤ) < |cutDenZ v₀| := abs_two_pow_sub_three_pow_gt_one hSv0' (by omega)
  exact sbState_refute_all_M p h0 one_pos (by positivity) hKu0 hKv0 hgt_u0 hgt_v0
    hsmall_a0 hsmall_apos ht hst

/-- **Flagship 2b — Sharp `a = 0` Past-`K(v)` `B = 1` Collatz Cycle Exclusion.**
Uses the cancelled exponent form `kmul + d ≤ K(Mw)` and `((kmod)^9 + 1) · (res.2 + 1) < 3^d`
for fast kernel verification at arbitrarily large convergents (up to `q_23 = 137.5B`). -/
theorem sb_descent_B1_a0_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {d_exp x : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X) (hKX1 : 1 ≤ circuitOdds X)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) 1 X')
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ circuitOdds Mw ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  obtain ⟨hKu0', hSu0', hKv0', hSv0'⟩ := sp_counts' h0
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_w24 hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hgap : (3 : ℤ) ^ K ≤ ((K : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound (S := circuitSteps (u ++ v)) (K := circuitOdds (u ++ v))
      (by rw [steps_append]; omega) (by rw [odds_append]; omega)
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v)| =
        cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hdiscX := christoffel_prefix_disc_one_w24 huv heq
  have hWX' := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX' (by omega) hdisc
  have hWX := bounded_discrepancy_flatDefectWeight_le24
    (by omega) hup hX (by omega) hdiscX
  have hc2X' : countTwoOne X' ≤ K := by
    have := (flat_signature_bijection hX').2.1; omega
  have hc2X : countTwoOne X ≤ K := by
    have := (flat_signature_bijection hX).2.1; omega
  have hW_le' : flatDefectWeight X' ≤ K * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X' * 2 ^ (1 + 1) * 3 ^ circuitOdds X' ≤ K * 4 * 3 ^ circuitOdds X := by
      rw [hKX]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hc2X')
    have h9 : 9 * flatDefectWeight X' ≤ 9 * (K * 3 ^ circuitOdds X) := by
      have h4 : K * 4 * 3 ^ circuitOdds X = 4 * (K * 3 ^ circuitOdds X) := by ring
      have := le_trans hWX' h1; omega
    exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hW_le : flatDefectWeight X ≤ K * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X * 2 ^ (1 + 1) * 3 ^ circuitOdds X ≤ K * 4 * 3 ^ circuitOdds X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 4 hc2X)
    have h9 : 9 * flatDefectWeight X ≤ 9 * (K * 3 ^ circuitOdds X) := by
      have h4 : K * 4 * 3 ^ circuitOdds X = 4 * (K * 3 ^ circuitOdds X) := by ring
      have := le_trans hWX h1; omega
    exact Nat.le_of_mul_le_mul_left h9 (by norm_num)
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ circuitOdds Mw ≤
      (K : ℤ) * (3 : ℤ) ^ K := by
    have hdiff : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| ≤
        (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by
      have ha : (flatDefectWeight X' : ℤ) ≤ (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by exact_mod_cast hW_le'
      have hb : (flatDefectWeight X : ℤ) ≤ (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by exact_mod_cast hW_le
      have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
      have h0b : (0 : ℤ) ≤ flatDefectWeight X := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((K : ℤ) * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds Mw :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (K : ℤ) * (3 : ℤ) ^ K := by rw [hKw, pow_add]; ring
  have hst0 := sbState_init huv heq hX' hSX hKX1 le_rfl one_pos (by positivity)
    (by positivity) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  have hst : SBState u v true (circuitOdds Mw) (circuitOdds Mw) 1
      (((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))) := by
    simpa only [one_mul] using hst0
  have hdesc := sbState_descend_a0 p h0 hMle le_rfl one_pos (by omega) (by omega) ht hst
  set res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀) (circuitOdds v₀, circuitSteps v₀)
    true (((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))) 1
  have ht0 : TightBounds u₀ v₀ := by
    have haux : ∀ q : List Bool, TightBounds (sbBuild q u₀ v₀).1 (sbBuild q u₀ v₀).2 →
        TightBounds u₀ v₀ := by
      intro q
      induction q with
      | nil => exact id
      | cons m q ih =>
        intro htq
        have hsp := sbBuild_standard q h0
        cases m
        · exact ih (tightBounds_step_left htq)
        · exact ih (tightBounds_step_right hsp htq)
    exact haux p ht
  have hSu0_3 : 3 ≤ circuitSteps u₀ := by
    have hfl := (sp_flat' h0).1; have := flat_signature_bijection hfl; omega
  have hgt_u0 : (1 : ℤ) < |cutDenZ u₀| := abs_two_pow_sub_three_pow_gt_one hSu0_3 hKu0
  have hgt_v0 : (1 : ℤ) < |cutDenZ v₀| := abs_two_pow_sub_three_pow_gt_one hSv0' hKv0
  have hgap_u0 : (3 : ℤ) ^ circuitOdds u₀ ≤ ((circuitOdds u₀ : ℤ) ^ 9 + 1) * |cutDenZ u₀| :=
    two_sided_gap_bound (S := circuitSteps u₀) (K := circuitOdds u₀) (by omega) (by omega)
  have hgap_v0 : (3 : ℤ) ^ circuitOdds v₀ ≤ ((circuitOdds v₀ : ℤ) ^ 9 + 1) * |cutDenZ v₀| :=
    two_sided_gap_bound (S := circuitSteps v₀) (K := circuitOdds v₀) (by omega) (by omega)
  obtain ⟨hsum_le, hlt_d⟩ := hsmall
  have hfull : (((if res.1 then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) *
      (res.2 + 1) * (3 : ℤ) ^ (if res.1 then circuitOdds v₀ else circuitOdds u₀) <
      (3 : ℤ) ^ circuitOdds Mw := by
    calc _ < (3 : ℤ) ^ d_exp * (3 : ℤ) ^ (if res.1 then circuitOdds v₀ else circuitOdds u₀) :=
          mul_lt_mul_of_pos_right hlt_d (by positivity)
      _ = (3 : ℤ) ^ ((if res.1 then circuitOdds v₀ else circuitOdds u₀) + d_exp) := by
          rw [← pow_add, Nat.add_comm]
      _ ≤ (3 : ℤ) ^ circuitOdds Mw := pow_le_pow_right₀ (by norm_num) hsum_le
  cases hres : res.1 with
  | false =>
    simp only [hres, Bool.false_eq_true, ↓reduceIte] at hfull hdesc
    exact sbState_contradiction_a0 (isL := false) (C := res.2) (by omega) (by omega)
      (by omega) (by omega) hMle le_rfl one_pos
      (G := (circuitOdds v₀ : ℤ) ^ 9 + 1) (by positivity)
      (abs_cutDenZ_le_three_pow ht0.1) hgt_u0 hgap_v0 hfull hdesc
  | true =>
    simp only [hres, ↓reduceIte] at hfull hdesc
    exact sbState_contradiction_a0 (isL := true) (C := res.2) (by omega) (by omega)
      (by omega) (by omega) hMle le_rfl one_pos
      (G := (circuitOdds u₀ : ℤ) ^ 9 + 1) (by positivity)
      (abs_cutDenZ_le_three_pow ht0.2.1) hgt_v0 hgap_u0 hfull hdesc

/-- **Flagship 3 — Past-`K(v)` Unrestricted Flat Window Exclusion (NO discrepancy bound!).**
Using `flat_defect_weight_sharp_exp24` (`4^α · 9^β ≤ 9 · 3^((209 · K(X)) / 200)`) together with
`sbState_descend_a0`, excludes EVERY arbitrary flat prefix rewrite `X' ++ Mw` with
`M + 1 ≤ K(u₀) + K(v₀)`, `kmul + d_exp ≤ K - (209 · K(X)) / 200`, and
`((kmod)^9 + 1) · (res.2 + 1) < 3^d_exp`. -/
theorem sb_descent_unrestricted_flat_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {d_exp x : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X) (hKX1 : 1 ≤ circuitOdds X)
    (hK79 : 79335 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (h209 : (209 * circuitOdds X) / 200 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * 73
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - (209 * circuitOdds X) / 200 ∧
        ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set S := circuitSteps (u ++ v)
  set Meff := K - (209 * circuitOdds X) / 200
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  obtain ⟨hKu0', hSu0', hKv0', hSv0'⟩ := sp_counts' h0
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : S = circuitSteps X + circuitSteps Mw := by
    show circuitSteps (u ++ v) = _; rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_w24 hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup.le
  have hgap : (3 : ℤ) ^ K ≤ ((K : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound (S := circuitSteps (u ++ v)) (K := circuitOdds (u ++ v))
      (by rw [steps_append]; omega) (by omega)
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v)| =
        cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  have hslope := tight_pair_slope_bound hup hK79
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hsigX := flat_signature_bijection hX
  have hsigX' := flat_signature_bijection hX'
  have hα_eq : countOneOne X' = countOneOne X := by omega
  have hα_bd : 100 * countOneOne X ≤ 17 * circuitOdds X + 200 := by
    have h1 := (christoffel_prefix_height huv heq).2
    unfold kdet at h1
    have h1N : circuitSteps X * K ≤ circuitOdds X * S + K := by exact_mod_cast (by linarith :
      (circuitSteps X : ℤ) * K ≤ (circuitOdds X : ℤ) * S + K)
    have h2 : 100 * countOneOne X * K ≤ (17 * circuitOdds X + 200) * K := by
      have hα_nat : countOneOne X + 3 * circuitOdds X = 2 * circuitSteps X := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hWX' : flatDefectWeight X' ≤ 9 * 3 ^ ((209 * circuitOdds X) / 200) := by
    have h1 := flatDefectWeight_le_extremal_max24 hX'
    have h2 := flat_defect_weight_sharp_exp24 hX' (by rw [hα_eq, hKX]; exact hα_bd)
    rw [hKX] at h2
    have h3 : 4 ^ countOneOne X' * (9 ^ countTwoOne X' - 8 ^ countTwoOne X') ≤
        4 ^ countOneOne X' * 9 ^ countTwoOne X' := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact le_trans h1 (le_trans h3 h2)
  have hWX : flatDefectWeight X ≤ 9 * 3 ^ ((209 * circuitOdds X) / 200) := by
    have h1 := flatDefectWeight_le_extremal_max24 hX
    have h2 := flat_defect_weight_sharp_exp24 hX hα_bd
    have h3 : 4 ^ countOneOne X * (9 ^ countTwoOne X - 8 ^ countTwoOne X) ≤
        4 ^ countOneOne X * 9 ^ countTwoOne X := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact le_trans h1 (le_trans h3 h2)
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ Meff ≤
      9 * (3 : ℤ) ^ K := by
    have hdiff : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| ≤
        9 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200) := by
      have ha : (flatDefectWeight X' : ℤ) ≤ 9 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200) := by
        exact_mod_cast hWX'
      have hb : (flatDefectWeight X : ℤ) ≤ 9 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200) := by
        exact_mod_cast hWX
      have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
      have h0b : (0 : ℤ) ≤ flatDefectWeight X := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ (9 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200)) * (3 : ℤ) ^ Meff :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = 9 * ((3 : ℤ) ^ ((209 * circuitOdds X) / 200) * (3 : ℤ) ^ Meff) := by ring
      _ = 9 * (3 : ℤ) ^ K := by rw [← pow_add, show (209 * circuitOdds X) / 200 + Meff = K by omega]
  have hMeff_le : Meff ≤ circuitOdds Mw := by omega
  have hst0 := sbState_init huv heq hX' hSX hKX1 hMeff_le one_pos (by positivity)
    (by norm_num : (0 : ℤ) ≤ 9) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  have hst : SBState u v true (circuitOdds Mw) Meff 1 (((K : ℤ) ^ 9 + 1) * 73) := by
    have e : (1 : ℤ) * ((K : ℤ) ^ 9 + 1) * (1 + 8 * 9) = ((K : ℤ) ^ 9 + 1) * 73 := by ring
    rwa [e] at hst0
  have hdesc := sbState_descend_a0 p h0 hMle hMeff_le one_pos (by omega) (by omega) ht hst
  set res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀) (circuitOdds v₀, circuitSteps v₀)
    true (((K : ℤ) ^ 9 + 1) * 73) 1
  have ht0 : TightBounds u₀ v₀ := by
    have haux : ∀ q : List Bool, TightBounds (sbBuild q u₀ v₀).1 (sbBuild q u₀ v₀).2 →
        TightBounds u₀ v₀ := by
      intro q
      induction q with
      | nil => exact id
      | cons m q ih =>
        intro htq
        have hsp := sbBuild_standard q h0
        cases m
        · exact ih (tightBounds_step_left htq)
        · exact ih (tightBounds_step_right hsp htq)
    exact haux p ht
  have hSu0_3 : 3 ≤ circuitSteps u₀ := by
    have hfl := (sp_flat' h0).1; have := flat_signature_bijection hfl; omega
  have hgt_u0 : (1 : ℤ) < |cutDenZ u₀| := abs_two_pow_sub_three_pow_gt_one hSu0_3 hKu0
  have hgt_v0 : (1 : ℤ) < |cutDenZ v₀| := abs_two_pow_sub_three_pow_gt_one hSv0' hKv0
  have hgap_u0 : (3 : ℤ) ^ circuitOdds u₀ ≤ ((circuitOdds u₀ : ℤ) ^ 9 + 1) * |cutDenZ u₀| :=
    two_sided_gap_bound (S := circuitSteps u₀) (K := circuitOdds u₀) (by omega) (by omega)
  have hgap_v0 : (3 : ℤ) ^ circuitOdds v₀ ≤ ((circuitOdds v₀ : ℤ) ^ 9 + 1) * |cutDenZ v₀| :=
    two_sided_gap_bound (S := circuitSteps v₀) (K := circuitOdds v₀) (by omega) (by omega)
  obtain ⟨hsum_le, hlt_d⟩ := hsmall
  have hfull : (((if res.1 then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) ^ 9 + 1) *
      (res.2 + 1) * (3 : ℤ) ^ (if res.1 then circuitOdds v₀ else circuitOdds u₀) <
      (3 : ℤ) ^ Meff := by
    calc _ < (3 : ℤ) ^ d_exp * (3 : ℤ) ^ (if res.1 then circuitOdds v₀ else circuitOdds u₀) :=
          mul_lt_mul_of_pos_right hlt_d (by positivity)
      _ = (3 : ℤ) ^ ((if res.1 then circuitOdds v₀ else circuitOdds u₀) + d_exp) := by
          rw [← pow_add, Nat.add_comm]
      _ ≤ (3 : ℤ) ^ Meff := pow_le_pow_right₀ (by norm_num) hsum_le
  cases hres : res.1 with
  | false =>
    simp only [hres, Bool.false_eq_true, ↓reduceIte] at hfull hdesc
    exact sbState_contradiction_a0 (isL := false) (C := res.2) (by omega) (by omega)
      (by omega) (by omega) hMle hMeff_le one_pos
      (G := (circuitOdds v₀ : ℤ) ^ 9 + 1) (by positivity)
      (abs_cutDenZ_le_three_pow ht0.1) hgt_u0 hgap_v0 hfull hdesc
  | true =>
    simp only [hres, ↓reduceIte] at hfull hdesc
    exact sbState_contradiction_a0 (isL := true) (C := res.2) (by omega) (by omega)
      (by omega) (by omega) hMle hMeff_le one_pos
      (G := (circuitOdds u₀ : ℤ) ^ 9 + 1) (by positivity)
      (abs_cutDenZ_le_three_pow ht0.2.1) hgt_v0 hgap_u0 hfull hdesc

end SBDriver

/-! ## Section 4: Composite Multiples `g · (u ++ v)` (`g ≥ 2`) Geometric-Quotient Exclusions -/

section CompositeMultiples

/-- Geometric sum `∑_{i=0}^{g-1} a^i · b^(g - 1 - i)` factoring `a^g - b^g = (a - b) · geomPow a b g`. -/
def geomPow (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | g + 1 => b ^ g + a * geomPow a b g

theorem geomPow_mul_sub (a b : ℤ) (g : ℕ) :
    (a - b) * geomPow a b g = a ^ g - b ^ g := by
  induction g with
  | zero => simp [geomPow]
  | succ k ih =>
    simp only [geomPow]
    have : (a - b) * (b ^ k + a * geomPow a b k) =
        a * ((a - b) * geomPow a b k) + a * b ^ k - b ^ (k + 1) := by rw [pow_succ]; ring
    rw [this, ih, pow_succ]; ring

theorem wordPow_odds (w : List Circuit) (g : ℕ) :
    circuitOdds (wordPow w g) = g * circuitOdds w := by
  induction g with
  | zero => simp [wordPow, circuitOdds]
  | succ k ih =>
    simp only [wordPow, odds_append, ih]
    ring

theorem wordPow_steps (w : List Circuit) (g : ℕ) :
    circuitSteps (wordPow w g) = g * circuitSteps w := by
  induction g with
  | zero => simp [wordPow, circuitSteps]
  | succ k ih =>
    simp only [wordPow, steps_append, ih]
    ring

theorem cutDenZ_wordPow (w : List Circuit) (g : ℕ) :
    cutDenZ (wordPow w g) = cutDenZ w * geomPow ((2 : ℤ) ^ circuitSteps w) ((3 : ℤ) ^ circuitOdds w) g := by
  unfold cutDenZ
  rw [wordPow_steps, wordPow_odds, geomPow_mul_sub, pow_mul', pow_mul']

theorem defectZ_wordPow (w : List Circuit) (g : ℕ) :
    defectZ (wordPow w g) =
      defectZ w * geomPow ((2 : ℤ) ^ circuitSteps w) ((3 : ℤ) ^ circuitOdds w) g := by
  induction g with
  | zero =>
    have h0 : defectZ ([] : List Circuit) = 0 := by decide
    simp only [wordPow, geomPow, h0, mul_zero]
  | succ k ih =>
    simp only [wordPow, defectZ_append, wordPow_odds, geomPow, ih]
    have hpow : (3 : ℤ) ^ (k * circuitOdds w) = ((3 : ℤ) ^ circuitOdds w) ^ k := by rw [pow_mul']
    rw [hpow]; ring

theorem geomPow_ge_mul_three_pow {S K g : ℕ} (hlt : 3 ^ K ≤ 2 ^ S) :
    (g : ℤ) * ((3 : ℤ) ^ K) ^ (g - 1) ≤ geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) g := by
  have hle : (3 : ℤ) ^ K ≤ 2 ^ S := by exact_mod_cast hlt
  induction g with
  | zero => simp [geomPow]
  | succ k ih =>
    cases k with
    | zero => simp [geomPow]
    | succ m =>
      have hih : ((m + 1 : ℕ) : ℤ) * ((3 : ℤ) ^ K) ^ m ≤
          geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) (m + 1) := by
        simpa only [Nat.add_sub_cancel] using ih
      have h1 : ((m + 1 : ℕ) : ℤ) * ((3 : ℤ) ^ K) ^ (m + 1) ≤
          (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) (m + 1) := by
        calc ((m + 1 : ℕ) : ℤ) * ((3 : ℤ) ^ K) ^ (m + 1)
            = (3 : ℤ) ^ K * (((m + 1 : ℕ) : ℤ) * ((3 : ℤ) ^ K) ^ m) := by rw [pow_succ]; ring
          _ ≤ (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) (m + 1) :=
              mul_le_mul hle hih (by positivity) (by positivity)
      show ((m + 2 : ℕ) : ℤ) * ((3 : ℤ) ^ K) ^ (m + 1) ≤
        ((3 : ℤ) ^ K) ^ (m + 1) + (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) (m + 1)
      push_cast at h1 ⊢
      linarith

theorem geomPow_coprime_smooth {S K g : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K) (hg : 1 ≤ g) (i j : ℕ) :
    IsCoprime (geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) g) ((2 : ℤ) ^ i * 3 ^ j) := by
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hmod2 : ∀ n : ℕ, 1 ≤ n → IsCoprime (geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) n) 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
    simp only [geomPow]
    have e : ((3 : ℤ) ^ K) ^ m + (2 : ℤ) ^ (s + 1) * geomPow ((2 : ℤ) ^ (s + 1)) ((3 : ℤ) ^ K) m =
        ((3 : ℤ) ^ K) ^ m + 2 * ((2 : ℤ) ^ s * geomPow ((2 : ℤ) ^ (s + 1)) ((3 : ℤ) ^ K) m) := by
      rw [pow_succ]; ring
    rw [e]
    exact ((h23.pow_left).pow_left).add_mul_left_left _
  have hmod3 : ∀ n : ℕ, 1 ≤ n → IsCoprime (geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ K) n) 3 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        show IsCoprime (((3 : ℤ) ^ K) ^ 0 + (2 : ℤ) ^ S * 0) 3
        simp only [pow_zero, mul_zero, add_zero]
        exact isCoprime_one_left
      | succ r =>
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        have hih := ih (by omega)
        rw [hk] at hih ⊢
        change IsCoprime (((3 : ℤ) ^ (k + 1)) ^ (r + 1) +
            (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ (k + 1)) (r + 1)) 3
        have e : ((3 : ℤ) ^ (k + 1)) ^ (r + 1) +
            (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ (k + 1)) (r + 1) =
            (2 : ℤ) ^ S * geomPow ((2 : ℤ) ^ S) ((3 : ℤ) ^ (k + 1)) (r + 1) +
            3 * ((3 : ℤ) ^ k * ((3 : ℤ) ^ (k + 1)) ^ r) := by
          rw [pow_succ ((3 : ℤ) ^ (k + 1)) r, pow_succ (3 : ℤ) k]; ring
        rw [e]
        exact ((h23.symm.pow_left).mul_left hih).add_mul_left_left _
  exact ((hmod2 g hg).pow_right).mul_right ((hmod3 g hg).pow_right)

/-- **Composite-multiple geometric-quotient exclusion (`g ≥ 2`).**
On ANY positive-sign word `w₀` (`1 ≤ K₀, S₀`, `3^K₀ < 2^S₀`) and ANY `g ≥ 2`, rewriting a prefix
`X` of `w₀^g = X ++ M` to `X'` with `flatDefectWeight X' ≠ flatDefectWeight X` and
`|flatDefectWeight X' - flatDefectWeight X| < g · 3^((g - 1) · K₀)` carries NO Collatz cycle. -/
theorem composite_multiple_prefix_no_cycle {w₀ X X' Mw : List Circuit} {g x : ℕ}
    (hw₀ : FlatWord w₀) (hK0 : 1 ≤ circuitOdds w₀) (hS0 : 1 ≤ circuitSteps w₀)
    (hlt : 3 ^ circuitOdds w₀ < 2 ^ circuitSteps w₀) (hg : 2 ≤ g)
    (heq : wordPow w₀ g = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X)
    (hneW : flatDefectWeight X' ≠ flatDefectWeight X)
    (hbd : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| <
      (g : ℤ) * (3 : ℤ) ^ ((g - 1) * circuitOdds w₀)) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  have hflatg : FlatWord (wordPow w₀ g) := by
    clear heq hbd hneW hp hg
    induction g with
    | zero => intro c hc; simp [wordPow] at hc
    | succ k ih => exact Collatz.Wave15D.flat_append_iff.mpr ⟨hw₀, ih⟩
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflatg)).1
  have hKg : circuitOdds (wordPow w₀ g) = circuitOdds X + circuitOdds Mw := by
    rw [heq, odds_append]
  have hSg : circuitSteps (wordPow w₀ g) = circuitSteps X + circuitSteps Mw := by
    rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX, ← hKg, wordPow_odds] at this
    have : 1 ≤ g * circuitOdds w₀ := Nat.mul_pos (by omega) hK0
    omega
  obtain ⟨hdvd, _⟩ := cycle_dvd_defectZ_w24 hp hne
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (wordPow w₀ g) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKg, ← hSg]
  rw [hDeq, cutDenZ_wordPow] at hdvd
  set G := geomPow ((2 : ℤ) ^ circuitSteps w₀) ((3 : ℤ) ^ circuitOdds w₀) g
  have hGdvd : G ∣ defectZ (X' ++ Mw) := dvd_trans (dvd_mul_left G _) hdvd
  have hj : defectZ (X' ++ Mw) =
      defectZ (wordPow w₀ g) + (3 : ℤ) ^ circuitOdds Mw * (defectZ X' - defectZ X) := by
    rw [heq, defectZ_append X' Mw, defectZ_append X Mw, hSX]; ring
  have hWX' : defectZ X' = 6 * (flatDefectWeight X' : ℤ) := flat_defect_pos_sum hX'
  have hWX : defectZ X = 6 * (flatDefectWeight X : ℤ) := flat_defect_pos_sum hX
  rw [hj, defectZ_wordPow, hWX', hWX] at hGdvd
  have hGdvd2 : G ∣ ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)) *
      ((2 : ℤ) ^ 1 * (3 : ℤ) ^ (circuitOdds Mw + 1)) := by
    have hsub := (dvd_add_right (dvd_mul_left G (defectZ w₀))).mp hGdvd
    have e : (3 : ℤ) ^ circuitOdds Mw * (6 * (flatDefectWeight X' : ℤ) - 6 * (flatDefectWeight X : ℤ)) =
        ((flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)) *
          ((2 : ℤ) ^ 1 * (3 : ℤ) ^ (circuitOdds Mw + 1)) := by rw [pow_succ]; ring
    rwa [e] at hsub
  have hGdvd3 : G ∣ (flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ) :=
    (geomPow_coprime_smooth hS0 hK0 (by omega) 1 (circuitOdds Mw + 1)).dvd_of_dvd_mul_right hGdvd2
  have hGge : (g : ℤ) * (3 : ℤ) ^ ((g - 1) * circuitOdds w₀) ≤ G := by
    have h1 := geomPow_ge_mul_three_pow (g := g) hlt.le
    rwa [← pow_mul, Nat.mul_comm (circuitOdds w₀)] at h1
  have hneZ : (flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ) ≠ 0 := by
    intro h0; exact hneW (by exact_mod_cast sub_eq_zero.mp h0)
  have hle := abs_le_of_dvd_ne_zero_w24 hGdvd3 hneZ
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hGge
  rw [abs_of_pos hGpos] at hle
  linarith

/-- Identity-word exclusion on `w₀^g`: if `w₀` fails the cycle divisibility `D(w₀) ∣ defectZ w₀`,
then `w₀^g` carries no Collatz cycle for any `g ≥ 1`. -/
theorem composite_multiple_identity_no_cycle {w₀ : List Circuit} {g x : ℕ}
    (hK0 : 1 ≤ circuitOdds w₀) (hlt : 3 ^ circuitOdds w₀ < 2 ^ circuitSteps w₀) (hg : 1 ≤ g)
    (hno : ¬ cutDenZ w₀ ∣ defectZ w₀) :
    ¬ CircuitPath x (wordPow w₀ g) x := by
  intro hp
  have hne : wordPow w₀ g ≠ [] := by
    intro hnil
    have : circuitOdds (wordPow w₀ g) = 0 := by rw [hnil]; rfl
    rw [wordPow_odds] at this
    have : 1 ≤ g * circuitOdds w₀ := Nat.mul_pos (by omega) hK0
    omega
  obtain ⟨hdvd, _⟩ := cycle_dvd_defectZ_w24 hp hne
  rw [cutDenZ_wordPow, defectZ_wordPow] at hdvd
  set G := geomPow ((2 : ℤ) ^ circuitSteps w₀) ((3 : ℤ) ^ circuitOdds w₀) g
  have hGpos : 0 < G := by
    have h1 := geomPow_ge_mul_three_pow (g := g) hlt.le
    exact lt_of_lt_of_le (by positivity) h1
  obtain ⟨q, hq⟩ := hdvd
  exact hno ⟨q, mul_right_cancel₀ hGpos.ne' (by linarith)⟩

end CompositeMultiples

/-! ## Section 5: Excluded Classes, Block-Flip Monotonicity, Frozen `Collatz.iter`, and Cardinality -/

section ClassesAndCardinality

/-- Local block expansion matching Wave 23A (`true ↦ [(1,1),(2,1)]`, `false ↦ [(2,1)]`). -/
def expandBlocks24 (bs : List Bool) : List Circuit :=
  bs.flatMap (fun b => if b then [⟨1, 1⟩, ⟨2, 1⟩] else [⟨2, 1⟩])

/-- All `2^(count true bs)` words obtained by independently flipping `[(1,1),(2,1)]` blocks. -/
def blockFlipSet24 : List Bool → Finset (List Circuit)
  | [] => {[]}
  | false :: rest => (blockFlipSet24 rest).image (fun w => ⟨2, 1⟩ :: w)
  | true :: rest =>
      (blockFlipSet24 rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
      (blockFlipSet24 rest).image (fun w => ⟨2, 1⟩ :: ⟨1, 1⟩ :: w)

private theorem blockFlipSet24_card (bs : List Bool) :
    (blockFlipSet24 bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [blockFlipSet24]
  | cons b rest ih =>
    cases b
    · have hc : (false :: rest).count true = rest.count true := by simp
      rw [hc, blockFlipSet24, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · have hc : (true :: rest).count true = rest.count true + 1 := by simp
      rw [hc, blockFlipSet24, pow_succ]
      have hdisj : Disjoint
          ((blockFlipSet24 rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((blockFlipSet24 rest).image (fun w => (⟨2, 1⟩ : Circuit) :: ⟨1, 1⟩ :: w)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
        have : (⟨2, 1⟩ : Circuit) = ⟨1, 1⟩ := (List.cons.inj heq).1
        exact (by decide : (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩) this
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2), ih]
      ring

private theorem expandBlocks24_countOneOne (bs : List Bool) :
    countOneOne (expandBlocks24 bs) = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · have h1 : expandBlocks24 (false :: rest) = ⟨2, 1⟩ :: expandBlocks24 rest := rfl
      have hc : (false :: rest).count true = rest.count true := by simp
      rw [h1, hc]; unfold countOneOne at ih ⊢; simp [ih]
    · have h1 : expandBlocks24 (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks24 rest := rfl
      have hc : (true :: rest).count true = rest.count true + 1 := by simp
      rw [h1, hc]; unfold countOneOne at ih ⊢; simp [ih]

private theorem blockFlipSet24_mem_facts (bs : List Bool) :
    ∀ w ∈ blockFlipSet24 bs, FlatWord w ∧
      circuitOdds w = circuitOdds (expandBlocks24 bs) ∧
      circuitSteps w = circuitSteps (expandBlocks24 bs) := by
  induction bs with
  | nil =>
    intro w hw
    rw [blockFlipSet24, Finset.mem_singleton] at hw; subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl⟩
  | cons b rest ih =>
    intro w hw
    cases b
    · simp only [blockFlipSet24, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hfl, hK, hS⟩ := ih w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inr rfl
        · exact hfl c hc'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBlocks24 rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBlocks24 rest)
        rw [steps_append, steps_append, hS]
    · simp only [blockFlipSet24, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · exact Or.inr rfl
            · exact hfl c hc''
        · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
              circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 rest)
          rw [odds_append, odds_append, hK]
        · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
              circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 rest)
          rw [steps_append, steps_append, hS]
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr rfl
          · rcases List.mem_cons.mp hc' with rfl | hc''
            · exact Or.inl rfl
            · exact hfl c hc''
        · change circuitOdds ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') =
              circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') =
              circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 rest)
          rw [steps_append, steps_append, hS]; rfl

/-- **Strict monotonicity of `flatDefectWeight` under block flips.**
Every `w ∈ blockFlipSet24 bs` satisfies `flatDefectWeight w ≤ flatDefectWeight (expandBlocks24 bs)`,
with strict inequality whenever `w ≠ expandBlocks24 bs` (each `[(1,1),(2,1)] ↦ [(2,1),(1,1)]` flip
subtracts `3^K(tail) > 0`). -/
theorem blockFlipSet24_strictly_decreases_weight (bs : List Bool) :
    ∀ w ∈ blockFlipSet24 bs,
      flatDefectWeight w ≤ flatDefectWeight (expandBlocks24 bs) ∧
      (w ≠ expandBlocks24 bs → flatDefectWeight w < flatDefectWeight (expandBlocks24 bs)) := by
  induction bs with
  | nil =>
    intro w hw
    rw [blockFlipSet24, Finset.mem_singleton] at hw; subst hw
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | cons b rest ih =>
    intro w hw
    cases b
    · simp only [blockFlipSet24, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hle, hlt⟩ := ih w' hw'
      have hK := (blockFlipSet24_mem_facts rest w' hw').2.1
      have he1 : flatDefectWeight ((⟨2, 1⟩ : Circuit) :: w') =
          3 ^ circuitOdds w' + 8 * flatDefectWeight w' := by simp [flatDefectWeight]
      have he2 : flatDefectWeight (expandBlocks24 (false :: rest)) =
          3 ^ circuitOdds (expandBlocks24 rest) + 8 * flatDefectWeight (expandBlocks24 rest) := by
        simp [expandBlocks24, flatDefectWeight]
      rw [he1, he2, hK]
      refine ⟨by omega, fun hne => ?_⟩
      have hne' : w' ≠ expandBlocks24 rest := fun h => hne (by rw [h]; rfl)
      have := hlt hne'
      omega
    · simp only [blockFlipSet24, Finset.mem_union, Finset.mem_image] at hw
      have he2 : flatDefectWeight (expandBlocks24 (true :: rest)) =
          4 * (3 ^ circuitOdds (expandBlocks24 rest) + 8 * flatDefectWeight (expandBlocks24 rest)) := by
        simp [expandBlocks24, flatDefectWeight]
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨hle, hlt⟩ := ih w' hw'
        have hK := (blockFlipSet24_mem_facts rest w' hw').2.1
        have he1 : flatDefectWeight ((⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w') =
            4 * (3 ^ circuitOdds w' + 8 * flatDefectWeight w') := by simp [flatDefectWeight]
        rw [he1, he2, hK]
        refine ⟨by omega, fun hne => ?_⟩
        have hne' : w' ≠ expandBlocks24 rest := fun h => hne (by rw [h]; rfl)
        have := hlt hne'
        omega
      · obtain ⟨hle, _⟩ := ih w' hw'
        have hK := (blockFlipSet24_mem_facts rest w' hw').2.1
        have he1 : flatDefectWeight ((⟨2, 1⟩ : Circuit) :: ⟨1, 1⟩ :: w') =
            3 ^ (1 + circuitOdds w') + 8 * (4 * flatDefectWeight w') := by
          have hk1 : circuitOdds ((⟨1, 1⟩ : Circuit) :: w') = 1 + circuitOdds w' := by
            change circuitOdds ([⟨1, 1⟩] ++ w') = _; rw [odds_append]; rfl
          simp [flatDefectWeight, hk1]
        rw [he1, he2, hK, pow_add, pow_one]
        have h3pos : 0 < 3 ^ circuitOdds (expandBlocks24 rest) := by positivity
        exact ⟨by omega, fun _ => by omega⟩

private theorem blockFlipSet24_disc_preserved {K S : ℕ} (h32 : 3 * K ≤ 2 * S) :
    ∀ (bs : List Bool) (a : List Circuit),
      (∀ p r, expandBlocks24 bs = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K) →
      ∀ w ∈ blockFlipSet24 bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K := by
  intro bs
  induction bs with
  | nil =>
    intro a hdisc w hw p r hpr
    rw [blockFlipSet24, Finset.mem_singleton] at hw; subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp; exact hdisc [] [] rfl
  | cons b rest ih =>
    intro a hdisc w hw p r hpr
    cases b
    · simp only [blockFlipSet24, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBlocks24 (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBlocks24 rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * K ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBlocks24 (false :: rest) = ⟨2, 1⟩ :: expandBlocks24 rest from rfl, h₀]; rfl)
          have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀ =
              circuitSteps a + circuitSteps (⟨2, 1⟩ :: p₀) := by
            rw [steps_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
          have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀ =
              circuitOdds a + circuitOdds (⟨2, 1⟩ :: p₀) := by
            rw [odds_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
          rw [eS, eK]; exact h
        have hres := ih (a ++ [⟨2, 1⟩]) hstep w' hw' p' r hr'
        have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p' =
            circuitSteps a + circuitSteps (⟨2, 1⟩ :: p') := by
          rw [steps_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p' =
            circuitOdds a + circuitOdds (⟨2, 1⟩ :: p') := by
          rw [odds_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, odds_append]; omega
        rwa [eS, eK] at hres
    · simp only [blockFlipSet24, Finset.mem_union, Finset.mem_image] at hw
      have hstep : ∀ p₀ r₀, expandBlocks24 rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * K ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBlocks24 (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks24 rest from rfl, h₀]; rfl)
        have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀ =
            circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl,
            steps_append]; omega
        have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀ =
            circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl,
            odds_append]; omega
        rw [eS, eK]; exact h
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · cases p with
        | nil => exact hdisc [] (expandBlocks24 (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBlocks24 rest) (by simp [expandBlocks24])
          | cons c₂ p₂ =>
            simp only [List.cons_append, List.cons.injEq] at hr₁
            obtain ⟨rfl, hr₂⟩ := hr₁
            have hres := ih (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₂ r hr₂
            have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₂ =
                circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
              rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl,
                steps_append]; omega
            have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
              rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl,
                odds_append]; omega
            rwa [eS, eK] at hres
      · cases p with
        | nil => exact hdisc [] (expandBlocks24 (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil =>
            have h0 := hdisc [] (expandBlocks24 (true :: rest)) rfl
            simp only [show circuitSteps ([] : List Circuit) = 0 from rfl,
              show circuitOdds ([] : List Circuit) = 0 from rfl, Nat.add_zero] at h0
            have eS : circuitSteps [(⟨2, 1⟩ : Circuit)] = 3 := rfl
            have eK : circuitOdds [(⟨2, 1⟩ : Circuit)] = 2 := rfl
            rw [eS, eK]; nlinarith
          | cons c₂ p₂ =>
            simp only [List.cons_append, List.cons.injEq] at hr₁
            obtain ⟨rfl, hr₂⟩ := hr₁
            have hres := ih (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₂ r hr₂
            have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₂ =
                circuitSteps a + circuitSteps (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) := by
              rw [steps_append, show (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) = [⟨2, 1⟩, ⟨1, 1⟩] ++ p₂ from rfl,
                steps_append]
              have : circuitSteps [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] =
                  circuitSteps [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] := rfl
              omega
            have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                circuitOdds a + circuitOdds (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) := by
              rw [odds_append, show (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) = [⟨2, 1⟩, ⟨1, 1⟩] ++ p₂ from rfl,
                odds_append]
              have : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] =
                  circuitOdds [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] := rfl
              omega
            rwa [eS, eK] at hres

private theorem standardPair_block_decomp24 {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v) :
    (∃ bu, u = expandBlocks24 bu) ∧ (∃ bv, v = expandBlocks24 bv) := by
  induction h with
  | base => exact ⟨⟨[true], rfl⟩, ⟨[false], rfl⟩⟩
  | left _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu, rfl⟩, ⟨bu ++ bv, by simp [expandBlocks24, List.flatMap_append]⟩⟩
  | right _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu ++ bv, by simp [expandBlocks24, List.flatMap_append]⟩, ⟨bv, rfl⟩⟩

private theorem blocks_prefix_with_odds24 (bs : List Bool) :
    ∀ n, n ≤ circuitOdds (expandBlocks24 bs) →
      ∃ b₁ b₂, bs = b₁ ++ b₂ ∧ circuitOdds (expandBlocks24 b₁) ≤ n ∧
        n ≤ circuitOdds (expandBlocks24 b₁) + 2 := by
  induction bs with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, by simp [expandBlocks24, circuitOdds] at hn; omega⟩
  | cons b rest ih =>
    intro n hn
    by_cases h2 : n ≤ 2
    · exact ⟨[], b :: rest, rfl, Nat.zero_le _, h2⟩
    · cases b
      · have hK : circuitOdds (expandBlocks24 (false :: rest)) = 2 + circuitOdds (expandBlocks24 rest) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks24 rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 2) (by omega)
        have hK1 : circuitOdds (expandBlocks24 (false :: b₁)) = 2 + circuitOdds (expandBlocks24 b₁) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks24 b₁) = _; rw [odds_append]; rfl
        exact ⟨false :: b₁, b₂, rfl, by omega, by omega⟩
      · have hK : circuitOdds (expandBlocks24 (true :: rest)) = 3 + circuitOdds (expandBlocks24 rest) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 3) (by omega)
        have hK1 : circuitOdds (expandBlocks24 (true :: b₁)) = 3 + circuitOdds (expandBlocks24 b₁) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24 b₁) = _; rw [odds_append]; rfl
        exact ⟨true :: b₁, b₂, rfl, by omega, by omega⟩

private theorem flat_prefix_with_odds24 {w : List Circuit} (hw : FlatWord w) :
    ∀ n, n ≤ circuitOdds w →
      ∃ X b, w = X ++ b ∧ circuitOdds X ≤ n ∧ n ≤ circuitOdds X + 1 := by
  induction w with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, le_trans hn (Nat.le_succ _)⟩
  | cons c rest ih =>
    intro n hn
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have hc : circuitOdds (c :: rest) = circuitOdds [c] + circuitOdds rest := odds_append [c] rest
    by_cases h1 : n ≤ 1
    · exact ⟨[], c :: rest, rfl, Nat.zero_le _, h1⟩
    · have key : ∀ k, circuitOdds [c] = k → 1 ≤ k → k ≤ 2 →
          ∃ X b, c :: rest = X ++ b ∧ circuitOdds X ≤ n ∧ n ≤ circuitOdds X + 1 := by
        intro k hk hk1 hk2
        obtain ⟨X, b, hXb, h2, h3⟩ := ih hrest (n - k) (by omega)
        have hcX : circuitOdds (c :: X) = circuitOdds [c] + circuitOdds X := odds_append [c] X
        exact ⟨c :: X, b, by rw [hXb]; rfl, by omega, by omega⟩
      rcases hw c (by simp) with rfl | rfl
      · exact key 1 rfl (by norm_num) (by norm_num)
      · exact key 2 rfl (by norm_num) (by norm_num)

private theorem prefix_counts_lower_bound24 {u v X r : List Circuit} {q m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ r) (hq : q ≤ circuitOdds X)
    (hα : m * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v))
    (hβ : (m + 1) * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v)) :
    m ≤ min (countOneOne X) (countTwoOne X) := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hsigw := flat_signature_bijection hflat
  obtain ⟨h0, h1⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0 h1
  obtain ⟨hKu, -, -, -⟩ := sp_counts' huv
  have hKpos : (0 : ℤ) < circuitOdds (u ++ v) := by
    have : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
    exact_mod_cast this
  have hqX : (q : ℤ) ≤ circuitOdds X := by exact_mod_cast hq
  have hkx : (circuitOdds X : ℤ) = countOneOne X + 2 * countTwoOne X := by exact_mod_cast hsigX.2.1
  have hsx : (circuitSteps X : ℤ) = 2 * countOneOne X + 3 * countTwoOne X := by
    exact_mod_cast hsigX.2.2.1
  have hkw : (circuitOdds (u ++ v) : ℤ) =
      countOneOne (u ++ v) + 2 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.1
  have hsw : (circuitSteps (u ++ v) : ℤ) =
      2 * countOneOne (u ++ v) + 3 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.2.1
  have hA : (0 : ℤ) ≤ 2 * circuitSteps (u ++ v) - 3 * circuitOdds (u ++ v) := by
    have := Int.natCast_nonneg (countOneOne (u ++ v)); linarith
  have hB : (0 : ℤ) ≤ 2 * circuitOdds (u ++ v) - circuitSteps (u ++ v) := by
    have := Int.natCast_nonneg (countTwoOne (u ++ v)); linarith
  have tA := mul_le_mul_of_nonneg_right hqX hA
  have tB := mul_le_mul_of_nonneg_right hqX hB
  have hαz : (m : ℤ) * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v) := by exact_mod_cast hα
  have hβz : ((m : ℤ) + 1) * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v) := by exact_mod_cast hβ
  have eα : (countOneOne X : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitSteps X * circuitOdds (u ++ v)) - 3 * (circuitOdds X * circuitOdds (u ++ v)) := by
    have : (countOneOne X : ℤ) = 2 * circuitSteps X - 3 * circuitOdds X := by linarith
    rw [this]; ring
  have eβ : (countTwoOne X : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitOdds X * circuitOdds (u ++ v)) - circuitSteps X * circuitOdds (u ++ v) := by
    have : (countTwoOne X : ℤ) = 2 * circuitOdds X - circuitSteps X := by linarith
    rw [this]; ring
  have rα : (m : ℤ) * circuitOdds (u ++ v) ≤ (countOneOne X : ℤ) * circuitOdds (u ++ v) := by
    rw [eα]; nlinarith
  have rβ : (m : ℤ) * circuitOdds (u ++ v) ≤ (countTwoOne X : ℤ) * circuitOdds (u ++ v) := by
    rw [eβ]; nlinarith
  exact le_min (by exact_mod_cast le_of_mul_le_mul_right rα hKpos)
    (by exact_mod_cast le_of_mul_le_mul_right rβ hKpos)

/-- **Excluded Class 1 (`DescentB1Class`):** `B = 1` bounded-discrepancy past-`K(v)` prefix rewrites
resolved by Stern–Brocot modular descent (reaching `99.6%` to `99.999998%` of `K`). -/
def DescentB1Class (w : List Circuit) : Prop :=
  ∃ (p : List Bool) (u₀ v₀ X X' Mw : List Circuit) (d_exp : ℕ),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
    3 ≤ circuitOdds u₀ ∧ 3 ≤ circuitOdds v₀ ∧
    (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw ∧
    FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    1 ≤ circuitOdds X ∧
    PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) 1 X' ∧
    3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀ ∧
    (let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
     let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
     let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
       (circuitOdds v₀, circuitSteps v₀) true Cinit 1
     let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
     let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
     kmul + d_exp ≤ circuitOdds Mw ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) ∧
    w = X' ++ Mw

/-- **Excluded Class 2 (`DescentFlatClass`):** unrestricted flat past-`K(v)` prefix rewrites
(no discrepancy bound!) resolved by Stern–Brocot modular descent (reaching `93%–95.25%` of `K`). -/
def DescentFlatClass (w : List Circuit) : Prop :=
  ∃ (p : List Bool) (u₀ v₀ X X' Mw : List Circuit) (d_exp : ℕ),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
    3 ≤ circuitOdds u₀ ∧ 3 ≤ circuitOdds v₀ ∧
    (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw ∧
    FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    1 ≤ circuitOdds X ∧
    79335 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀ ∧
    (209 * circuitOdds X) / 200 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    (let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
     let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * 73
     let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
       (circuitOdds v₀, circuitSteps v₀) true Cinit 1
     let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
     let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
     kmul + d_exp ≤ K - (209 * circuitOdds X) / 200 ∧
       ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) ∧
    w = X' ++ Mw

/-- **Excluded Class 3 (`CompositeMultipleClass`):** composite-multiple `g · w₀` (`g ≥ 2`) prefix
rewrites resolved by geometric-quotient divisibility (covering `(g - 1) / g` of the entire word). -/
def CompositeMultipleClass (w : List Circuit) : Prop :=
  ∃ (w₀ X X' Mw : List Circuit) (g : ℕ),
    FlatWord w₀ ∧ 1 ≤ circuitOdds w₀ ∧ 1 ≤ circuitSteps w₀ ∧
    3 ^ circuitOdds w₀ < 2 ^ circuitSteps w₀ ∧ 2 ≤ g ∧
    wordPow w₀ g = X ++ Mw ∧
    FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    ((flatDefectWeight X' ≠ flatDefectWeight X ∧
      |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| <
        (g : ℤ) * (3 : ℤ) ^ ((g - 1) * circuitOdds w₀)) ∨
      (X' = X ∧ ¬ cutDenZ w₀ ∣ defectZ w₀)) ∧
    w = X' ++ Mw

theorem descent_B1_class_no_cycle {w : List Circuit} {x : ℕ} (h : DescentB1Class w) :
    ¬ CircuitPath x w x := by
  rcases h with ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hX', hKX, hSX, hKX1, hdisc,
    hlt, hup, hMle, hsm, rfl⟩
  exact sb_descent_B1_a0_no_cycle p h0 hKu0 hKv0 heq hX' hKX hSX hKX1 hdisc hlt hup hMle hsm

theorem descent_flat_class_no_cycle {w : List Circuit} {x : ℕ} (h : DescentFlatClass w) :
    ¬ CircuitPath x w x := by
  rcases h with ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hX', hKX, hSX, hKX1, hK79,
    hlt, hup, hMle, h209, hsm, rfl⟩
  exact sb_descent_unrestricted_flat_no_cycle p h0 hKu0 hKv0 heq hX' hKX hSX hKX1 hK79
    hlt hup hMle h209 hsm

theorem composite_multiple_class_no_cycle {w : List Circuit} {x : ℕ} (h : CompositeMultipleClass w) :
    ¬ CircuitPath x w x := by
  rcases h with ⟨w₀, X, X', Mw, g, hw₀, hK0, hS0, hlt, hg, heq, hX', hKX, hSX, hcase, rfl⟩
  rcases hcase with ⟨hneW, hbd⟩ | ⟨rfl, hno⟩
  · exact composite_multiple_prefix_no_cycle hw₀ hK0 hS0 hlt hg heq hX' hKX hSX hneW hbd
  · rw [← heq]; exact composite_multiple_identity_no_cycle hK0 hlt (by omega) hno

/-- **Direct anchoring of all Wave 24A classes (and all rotations/powers) to frozen `Collatz.iter`.** -/
theorem wave24a_classes_anchored_to_frozen_iter {r x : ℕ} {w a' b' : List Circuit}
    (hcl : DescentB1Class w ∨ DescentFlatClass w ∨ CompositeMultipleClass w)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  rintro ⟨hp, -⟩
  rcases hcl with h1 | h2 | h3
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => descent_B1_class_no_cycle h1
    rcases h1 with ⟨p, u₀, v₀, X, X', Mw, -, h0, -, -, heq, hX', hKX, -, hKX1, -, -, -, -, -, rfl⟩
    have hflat : FlatWord ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
      Collatz.Wave15D.flat_append_iff.mpr (sp_flat' (sbBuild_standard p h0))
    have hMw : FlatWord Mw := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
    have hw : FlatWord (X' ++ Mw) := Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hMw⟩
    have hne : X' ++ Mw ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
      rw [odds_append, hKX] at this; omega
    exact no_cycle_rotation_power_closed hw hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => descent_flat_class_no_cycle h2
    rcases h2 with ⟨p, u₀, v₀, X, X', Mw, -, h0, -, -, heq, hX', hKX, -, hKX1, -, -, -, -, -, -, rfl⟩
    have hflat : FlatWord ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
      Collatz.Wave15D.flat_append_iff.mpr (sp_flat' (sbBuild_standard p h0))
    have hMw : FlatWord Mw := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
    have hw : FlatWord (X' ++ Mw) := Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hMw⟩
    have hne : X' ++ Mw ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
      rw [odds_append, hKX] at this; omega
    exact no_cycle_rotation_power_closed hw hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => composite_multiple_class_no_cycle h3
    rcases h3 with ⟨w₀, X, X', Mw, g, hw₀, hK0, -, -, hg, heq, hX', hKX, -, -, rfl⟩
    have hflatg : FlatWord (wordPow w₀ g) := by
      clear heq hg hno hrot hp
      induction g with
      | zero => intro c hc; simp [wordPow] at hc
      | succ k ih => exact Collatz.Wave15D.flat_append_iff.mpr ⟨hw₀, ih⟩
    have hMw : FlatWord Mw := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflatg)).2
    have hw : FlatWord (X' ++ Mw) := Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hMw⟩
    have hne : X' ++ Mw ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
      have hKg : circuitOdds (wordPow w₀ g) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
      rw [odds_append, hKX, ← hKg, wordPow_odds] at this
      have : 1 ≤ g * circuitOdds w₀ := Nat.mul_pos (by omega) hK0
      omega
    exact no_cycle_rotation_power_closed hw hne hno hrot hr hp

/-- **Exponential `B = 1` past-`K(v)` cardinality theorem (`K - Mmin` odd steps, `≥ 2^m` words).** -/
theorem descent_B1_class_large (p : List Bool) {u₀ v₀ : List Circuit} {Mmin d_exp m : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMmin : Mmin + 3 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMtop : Mmin + 3 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ Mmin ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      m * K + 3 * (K - Mmin - 2) * K ≤ 2 * (K - Mmin - 2) * S)
    (hβ :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      (m + 1) * K + (K - Mmin - 2) * S ≤ 2 * (K - Mmin - 2) * K) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧
        circuitOdds w = circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        circuitSteps w = circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set S := circuitSteps (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  have hblk_uv : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p hblk
  obtain ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩⟩ := standardPair_block_decomp24 hblk_uv
  have hexp : u ++ v = expandBlocks24 (bu ++ bv) := by
    rw [hbu, hbv]; simp [expandBlocks24, List.flatMap_append]
  set n := K - Mmin
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := blocks_prefix_with_odds24 (bu ++ bv) n (by rw [← hexp]; omega)
  set X := expandBlocks24 b₁
  set Mw := expandBlocks24 b₂
  have heq : u ++ v = X ++ Mw := by
    rw [hexp, hb]; simp [expandBlocks24, List.flatMap_append, X, Mw]
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hMge : Mmin ≤ circuitOdds Mw := by omega
  have hMle : circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  have hKX1 : 1 ≤ circuitOdds X := by omega
  have h32 : 3 * K ≤ 2 * S := by
    have hpow : 3 ^ (2 * K) < 2 ^ (2 * S) := by
      rw [Nat.mul_comm 2, Nat.mul_comm 2, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    by_contra hgt
    have hge : 2 * S ≤ 3 * K := by omega
    have h89 : 2 ^ (3 * K) < 3 ^ (2 * K) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num : 2 ^ 3 < 3 ^ 2) (by omega)
    have hle2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    omega
  have hdiscX0 := christoffel_prefix_disc_one_w24 huv heq
  have hm := prefix_counts_lower_bound24 huv heq (by omega : n - 2 ≤ circuitOdds X) hα hβ
  have hcard : 2 ^ m ≤ (blockFlipSet24 b₁).card := by
    rw [blockFlipSet24_card, ← expandBlocks24_countOneOne]
    exact Nat.pow_le_pow_right (by norm_num) (le_trans hm (min_le_left _ _))
  refine ⟨(blockFlipSet24 b₁).image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hflX', hKX', hSX'⟩ := blockFlipSet24_mem_facts b₁ X' hX'mem
    have hdiscX' : PrefixDiscrepancyLe24 K S 1 X' := by
      intro pref rest hpr
      have h := blockFlipSet24_disc_preserved h32 b₁ [] (by
        intro p₀ r₀ h₀
        have h1 := hdiscX0 p₀ r₀ h₀
        change (0 + circuitSteps p₀) * K ≤ (0 + circuitOdds p₀) * S + K
        linarith) X' hX'mem pref rest hpr
      change (0 + circuitSteps pref) * K ≤ (0 + circuitOdds pref) * S + K at h
      linarith
    have hsm' :
        let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
        let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) true Cinit 1
        let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
        let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
        kmul + d_exp ≤ circuitOdds Mw ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp :=
      ⟨le_trans hsmall.1 hMge, hsmall.2⟩
    have hcl : DescentB1Class (X' ++ Mw) :=
      ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hflX', hKX', hSX', hKX1, hdiscX',
        hlt, hup, hMle, hsm', rfl⟩
    exact ⟨hcl,
      by show circuitOdds (X' ++ Mw) = circuitOdds (u ++ v); rw [heq, odds_append, odds_append, hKX'],
      by show circuitSteps (X' ++ Mw) = circuitSteps (u ++ v); rw [heq, steps_append, steps_append, hSX'],
      fun x => descent_B1_class_no_cycle hcl⟩

/-- **Exponential unrestricted flat past-`K(v)` cardinality theorem (`n` odd steps, `≥ 2^m` words).** -/
theorem descent_flat_class_large (p : List Bool) {u₀ v₀ : List Circuit} {n d_exp m : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hK79 : 79335 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hn1 : 2 ≤ n) (hnle : n ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) - n + 2 ≤
      circuitOdds u₀ + circuitOdds v₀)
    (h209 : (209 * n) / 200 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * 73
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - (209 * n) / 200 ∧
        ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      m * K + 3 * (n - 2) * K ≤ 2 * (n - 2) * S)
    (hβ :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      (m + 1) * K + (n - 2) * S ≤ 2 * (n - 2) * K) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧
        circuitOdds w = circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        circuitSteps w = circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  obtain ⟨X, Mw, heq, hX1, hX2⟩ := flat_prefix_with_odds24 hflat n hnle
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hKX1 : 1 ≤ circuitOdds X := by omega
  have hMle' : circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  have h209_mono : (209 * circuitOdds X) / 200 ≤ (209 * n) / 200 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 209 hX1)
  have h209' : (209 * circuitOdds X) / 200 ≤ K := le_trans h209_mono h209
  have hsm' :
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * 73
      let res := sbDescentBound p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - (209 * circuitOdds X) / 200 ∧
        ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp :=
    ⟨by omega, hsmall.2⟩
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  obtain ⟨W₀, hcard, hW₀⟩ :=
    Collatz.Wave16D.flat_words_with_signature (countOneOne X) (countTwoOne X)
  have hm := prefix_counts_lower_bound24 huv heq (by omega : n - 2 ≤ circuitOdds X) hα hβ
  refine ⟨W₀.image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h), hcard]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hm)
      (Collatz.Wave16D.two_pow_min_le_choose _ _)
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hfl, hK', hS'⟩ := hW₀ X' hX'mem
    have hK : circuitOdds X' = circuitOdds X := by omega
    have hS : circuitSteps X' = circuitSteps X := by omega
    have hcl : DescentFlatClass (X' ++ Mw) :=
      ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hfl, hK, hS, hKX1, hK79, hlt, hup,
        hMle', h209', hsm', rfl⟩
    exact ⟨hcl, by show circuitOdds (X' ++ Mw) = circuitOdds (u ++ v); rw [heq, odds_append, odds_append, hK],
      by rw [heq, steps_append, steps_append, hS],
      fun x => descent_flat_class_no_cycle hcl⟩

private theorem expandBlocks24_rep (bs : List Bool) (g : ℕ) :
    wordPow (expandBlocks24 bs) g = expandBlocks24 (List.replicate g bs).flatten := by
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [wordPow, ih, List.replicate_succ, List.flatten_cons]
    simp only [expandBlocks24, List.flatMap_append]

private theorem flat_wordPow {w : List Circuit} (hw : FlatWord w) (g : ℕ) :
    FlatWord (wordPow w g) := by
  induction g with
  | zero => intro c hc; simp [wordPow] at hc
  | succ k ih => exact Collatz.Wave15D.flat_append_iff.mpr ⟨hw, ih⟩

private theorem wordPow_prefix_disc_one {u v : List Circuit} {g : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    PrefixDiscrepancyLe24 (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) 1 (wordPow (u ++ v) g) := by
  intro p r hpr
  induction g generalizing p r with
  | zero =>
    simp only [wordPow] at hpr
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp; simp [circuitSteps, circuitOdds]
  | succ k ih =>
    simp only [wordPow] at hpr
    rcases List.append_eq_append_iff.mp hpr with ⟨s, hs1, hs2⟩ | ⟨s, hs1, _⟩
    · have hsub := ih s r hs2
      rw [hs1, steps_append (u ++ v) s, odds_append (u ++ v) s]
      nlinarith
    · have h1 := (christoffel_prefix_height huv hs1).2
      unfold kdet at h1
      have hZ : (circuitSteps p : ℤ) * circuitOdds (u ++ v) ≤
          (circuitOdds p : ℤ) * circuitSteps (u ++ v) + 1 * circuitOdds (u ++ v) := by linarith
      exact_mod_cast hZ

private theorem wordPow_prefix_countOneOne_ge {u v X r : List Circuit} {g q m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : wordPow (u ++ v) g = X ++ r) (hq : q ≤ circuitOdds X)
    (hα : m * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v)) :
    m ≤ countOneOne X := by
  have hge0 : circuitOdds X * circuitSteps (u ++ v) ≤ circuitSteps X * circuitOdds (u ++ v) := by
    clear hq hα
    induction g generalizing X r with
    | zero =>
      simp only [wordPow] at heq
      have hX : X = [] := (List.append_eq_nil_iff.mp heq.symm).1
      subst hX; simp [circuitOdds, circuitSteps]
    | succ k ih =>
      simp only [wordPow] at heq
      rcases List.append_eq_append_iff.mp heq with ⟨s, hs1, hs2⟩ | ⟨s, hs1, _⟩
      · have hsub := ih hs2
        rw [hs1, steps_append (u ++ v) s, odds_append (u ++ v) s]
        nlinarith
      · have h0 := (christoffel_prefix_height huv hs1).1
        unfold kdet at h0
        exact_mod_cast (by linarith : (circuitOdds X : ℤ) * circuitSteps (u ++ v) ≤
          (circuitSteps X : ℤ) * circuitOdds (u ++ v))
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  have hflatg : FlatWord (wordPow (u ++ v) g) := flat_wordPow hflat g
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflatg)).1
  have hsigX := flat_signature_bijection hX
  have hsigw := flat_signature_bijection hflat
  obtain ⟨hKu, -, -, -⟩ := sp_counts' huv
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  have hA : 3 * circuitOdds (u ++ v) ≤ 2 * circuitSteps (u ++ v) := by omega
  have h1 : m * circuitOdds (u ++ v) + 3 * circuitOdds X * circuitOdds (u ++ v) ≤
      2 * circuitOdds X * circuitSteps (u ++ v) := by nlinarith
  have h2 : m * circuitOdds (u ++ v) ≤ countOneOne X * circuitOdds (u ++ v) := by
    have hkx : circuitOdds X = countOneOne X + 2 * countTwoOne X := hsigX.2.1
    have hsx : circuitSteps X = 2 * countOneOne X + 3 * countTwoOne X := hsigX.2.2.1
    nlinarith
  exact Nat.le_of_mul_le_mul_right h2 hKpos

/-- **Exponential composite-multiple cardinality theorem (`g · (u ++ v)`, `g ≥ 2`, `(g - 1) / g` density).**
On ANY `g ≥ 2` and ANY positive-sign `StandardPair [⟨1,1⟩,⟨2,1⟩] [⟨2,1⟩] u v` with
`2^(g · S₀) ≤ 2 · 3^(g · K₀)` and `¬ D(u ++ v) ∣ defectZ (u ++ v)`, flipping any subset of
`[(1,1),(2,1)]` blocks inside the first `n = (g - 1) · K₀ - d` odd steps of `(u ++ v)^g` (where
`K₀ < 3^d`) yields `≥ 2^m` distinct excluded words in `CompositeMultipleClass` of signature
`(g · K₀, g · S₀)`. -/
theorem composite_multiple_block_flip_large {u v : List Circuit} {g d m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hupg : 2 ^ (g * circuitSteps (u ++ v)) ≤ 2 * 3 ^ (g * circuitOdds (u ++ v)))
    (hno0 : ¬ cutDenZ (u ++ v) ∣ defectZ (u ++ v))
    (hg : 2 ≤ g) (hd : d + 3 ≤ (g - 1) * circuitOdds (u ++ v))
    (hKlt : circuitOdds (u ++ v) < 3 ^ d)
    (hα : m * circuitOdds (u ++ v) +
        3 * ((g - 1) * circuitOdds (u ++ v) - d - 2) * circuitOdds (u ++ v) ≤
      2 * ((g - 1) * circuitOdds (u ++ v) - d - 2) * circuitSteps (u ++ v)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧
        circuitOdds w = g * circuitOdds (u ++ v) ∧
        circuitSteps w = g * circuitSteps (u ++ v) ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set w₀ := u ++ v
  set K₀ := circuitOdds w₀
  set S₀ := circuitSteps w₀
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts' huv
  have hK0pos : 1 ≤ K₀ := by show 1 ≤ circuitOdds (u ++ v); rw [odds_append]; omega
  have hS0pos : 1 ≤ S₀ := by show 1 ≤ circuitSteps (u ++ v); rw [steps_append]; omega
  have hw0flat : FlatWord w₀ := Collatz.Wave15D.flat_append_iff.mpr (sp_flat' huv)
  obtain ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩⟩ := standardPair_block_decomp24 hblk
  have hexp0 : w₀ = expandBlocks24 (bu ++ bv) := by
    show u ++ v = _; rw [hbu, hbv]; simp [expandBlocks24, List.flatMap_append]
  set bsg := (List.replicate g (bu ++ bv)).flatten
  have hexpg : wordPow w₀ g = expandBlocks24 bsg := by
    rw [hexp0, expandBlocks24_rep]
  set n := (g - 1) * K₀ - d
  have hnle : n ≤ circuitOdds (expandBlocks24 bsg) := by
    rw [← hexpg, wordPow_odds]
    have hKeq : circuitOdds w₀ = K₀ := rfl
    rw [hKeq]
    have : (g - 1) * K₀ ≤ g * K₀ := Nat.mul_le_mul_right K₀ (by omega)
    omega
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := blocks_prefix_with_odds24 bsg n hnle
  set X := expandBlocks24 b₁
  set Mw := expandBlocks24 b₂
  have heq : wordPow w₀ g = X ++ Mw := by
    rw [hexpg, hb]; simp [expandBlocks24, List.flatMap_append, X, Mw]
  have hdiscg := wordPow_prefix_disc_one (g := g) huv
  have hdiscX0 : PrefixDiscrepancyLe24 (g * K₀) (g * S₀) 1 X := by
    intro pref rest hpr
    have h := hdiscg pref (rest ++ Mw) (by rw [heq, hpr, List.append_assoc])
    have : circuitSteps pref * (g * K₀) = g * (circuitSteps pref * K₀) := by ring
    have : circuitOdds pref * (g * S₀) + 1 * (g * K₀) =
        g * (circuitOdds pref * S₀ + 1 * K₀) := by ring
    nlinarith
  have hm := wordPow_prefix_countOneOne_ge huv heq (by omega : n - 2 ≤ circuitOdds X) hα
  have hcard : 2 ^ m ≤ (blockFlipSet24 b₁).card := by
    rw [blockFlipSet24_card, ← expandBlocks24_countOneOne]
    exact Nat.pow_le_pow_right (by norm_num) hm
  have hsigng : 3 ^ (g * K₀) < 2 ^ (g * S₀) := by
    rw [Nat.mul_comm g K₀, Nat.mul_comm g S₀, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hlt (by omega)
  have hflatg : FlatWord (wordPow w₀ g) := flat_wordPow hw0flat g
  have hXflat : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflatg)).1
  have hKXle_g : circuitOdds X ≤ g * K₀ := by
    have : (g - 1) * K₀ ≤ g * K₀ := Nat.mul_le_mul_right K₀ (by omega)
    omega
  have hWX := bounded_discrepancy_flatDefectWeight_le24 (Nat.mul_pos (by omega) hK0pos)
    hupg hXflat hKXle_g hdiscX0
  have hc2X : countTwoOne X ≤ g * K₀ := by
    have := (flat_signature_bijection hXflat).2.1; omega
  have hWX_lt : flatDefectWeight X < g * 3 ^ ((g - 1) * K₀) := by
    have hpow_le : 3 ^ circuitOdds X ≤ 3 ^ ((g - 1) * K₀ - d) :=
      Nat.pow_le_pow_right (by norm_num) h1
    have h9 : 9 * flatDefectWeight X < 9 * (g * 3 ^ ((g - 1) * K₀)) := by
      have hsub : d + ((g - 1) * K₀ - d) = (g - 1) * K₀ := by omega
      calc 9 * flatDefectWeight X
          ≤ countTwoOne X * 2 ^ (1 + 1) * 3 ^ circuitOdds X := hWX
        _ ≤ (g * K₀) * 4 * 3 ^ ((g - 1) * K₀ - d) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right 4 hc2X) hpow_le
        _ = 4 * g * (K₀ * 3 ^ ((g - 1) * K₀ - d)) := by ring
        _ < 4 * g * (3 ^ d * 3 ^ ((g - 1) * K₀ - d)) := by
            have h4g : 0 < 4 * g := by omega
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_right hKlt (by positivity)) h4g
        _ = 4 * g * 3 ^ ((g - 1) * K₀) := by rw [← pow_add, hsub]
        _ ≤ 9 * (g * 3 ^ ((g - 1) * K₀)) := by
            have : 0 ≤ g * 3 ^ ((g - 1) * K₀) := Nat.zero_le _
            nlinarith
    omega
  refine ⟨(blockFlipSet24 b₁).image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hflX', hKX', hSX'⟩ := blockFlipSet24_mem_facts b₁ X' hX'mem
    obtain ⟨hWle, hWlt⟩ := blockFlipSet24_strictly_decreases_weight b₁ X' hX'mem
    have hKw' : circuitOdds (X' ++ Mw) = g * K₀ := by
      rw [odds_append, hKX', ← odds_append, ← heq, wordPow_odds]
    have hSw' : circuitSteps (X' ++ Mw) = g * S₀ := by
      rw [steps_append, hSX', ← steps_append, ← heq, wordPow_steps]
    have hcl : CompositeMultipleClass (X' ++ Mw) := by
      refine ⟨w₀, X, X', Mw, g, hw0flat, hK0pos, hS0pos, hlt, hg, heq, hflX', hKX', hSX', ?_, rfl⟩
      by_cases hXeq : X' = X
      · exact Or.inr ⟨hXeq, hno0⟩
      · left
        have hltW : flatDefectWeight X' < flatDefectWeight X := hWlt hXeq
        refine ⟨hltW.ne, ?_⟩
        have ha : (flatDefectWeight X' : ℤ) < (flatDefectWeight X : ℤ) := by exact_mod_cast hltW
        have hb : (flatDefectWeight X : ℤ) < (g : ℤ) * (3 : ℤ) ^ ((g - 1) * K₀) := by
          exact_mod_cast hWX_lt
        have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
        rw [abs_of_neg (by linarith)]
        linarith
    exact ⟨hcl, hKw', hSw', by rw [hKw', hSw']; exact hsigng,
      fun x => composite_multiple_class_no_cycle hcl⟩

end ClassesAndCardinality

/-! ## Section 6: Honest Wall & Mandatory Wave 17F Tests 8, 9, and 10 -/

section HonestWallAndTests8to10

/-- **Honest Wall (`wave24a_honest_wall`):** explicitly characterizes the remaining boundary of the
Stern–Brocot modular descent mechanism:
1. **`M = 0` (100% whole-word) is unreachable:** for EVERY `G ≥ 1`, `C ≥ 1`, `d ≥ 1`, and
   `kmul ≥ 1`, `3^0 = 1 < G · (C + d) · 3^kmul`, so the descent stopping inequality can NEVER fire
   with empty fixed tail `M = 0` (it always requires a nonempty fixed arc `K(M) ≥ kmul + 1 = Ω(log² K)`).
2. **Unit-denominator base `|D(mul₀)| = 1` is algebraically solvable:** at `v₀ = [⟨2, 1⟩]`
   (`D(v₀) = -1`), the exact equation `q · D(v₀) = 3^e` admits the integer solution `q = -3^e`
   for every `e : ℕ`, so the descent MUST stop at an anchor with `1 < |D(mul₀)|`. -/
theorem wave24a_honest_wall :
    (∀ G C d : ℤ, ∀ kmul : ℕ, 1 ≤ G → 1 ≤ C → 1 ≤ d → 1 ≤ kmul →
      ¬ (G * (C + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ 0)) ∧
    (∀ e : ℕ, ∃ q : ℤ, q * cutDenZ [(⟨2, 1⟩ : Circuit)] = (3 : ℤ) ^ e) := by
  refine ⟨?_, ?_⟩
  · intro G C d kmul hG hC hd hk
    have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ kmul := by
      have : (3 : ℤ) ^ 1 ≤ (3 : ℤ) ^ kmul := pow_le_pow_right₀ (by norm_num) hk
      simpa using this
    have h1 : (2 : ℤ) ≤ C + d := by linarith
    have h2 : (2 : ℤ) ≤ G * (C + d) := by nlinarith
    have h4 : (6 : ℤ) ≤ G * (C + d) * (3 : ℤ) ^ kmul := by nlinarith
    simp only [pow_zero]
    linarith
  · intro e
    refine ⟨-(3 : ℤ) ^ e, ?_⟩
    have hv : cutDenZ [(⟨2, 1⟩ : Circuit)] = -1 := by decide
    rw [hv]; ring

private def rlTop24 (runs : List (Bool × ℕ)) : List Bool :=
  (runs.flatMap (fun q => List.replicate q.2 q.1)).reverse

private theorem sbBuild_anchor_data (base_runs top_runs : List (Bool × ℕ))
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv : ℕ}
    (hbase : sbSigBuild (rlTop24 base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24 top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hS1 : 1 ≤ Su + Sv) :
    ∃ u₀ v₀ : List Circuit,
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
      StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
      circuitOdds u₀ = Ku0 ∧ circuitSteps u₀ = Su0 ∧
      circuitOdds v₀ = Kv0 ∧ circuitSteps v₀ = Sv0 ∧
      circuitOdds ((sbBuild (rlTop24 top_runs) u₀ v₀).1 ++ (sbBuild (rlTop24 top_runs) u₀ v₀).2) =
        Ku + Kv ∧
      circuitSteps ((sbBuild (rlTop24 top_runs) u₀ v₀).1 ++ (sbBuild (rlTop24 top_runs) u₀ v₀).2) =
        Su + Sv ∧
      3 ^ (Ku + Kv) < 2 ^ (Su + Sv) ∧
      2 ^ (Su + Sv) < 2 * 3 ^ (Ku + Kv) := by
  let uInit : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
  let vInit : List Circuit := [⟨2, 1⟩]
  have hInit1 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] uInit vInit := StandardPair.right .base
  have hInit2 : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] uInit vInit := .base
  let p0 := rlTop24 base_runs
  let p := rlTop24 top_runs
  let u₀ := (sbBuild p0 uInit vInit).1
  let v₀ := (sbBuild p0 uInit vInit).2
  have hb := sbBuild_sig p0 uInit vInit
  have e1 : (circuitOdds uInit, circuitSteps uInit) = (3, 5) := rfl
  have e2 : (circuitOdds vInit, circuitSteps vInit) = (2, 3) := rfl
  rw [e1, e2, hbase] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨hKu0, hSu0⟩, hKv0, hSv0⟩ := hb
  have ht := sbBuild_sig p u₀ v₀
  rw [← hKu0, ← hSu0, ← hKv0, ← hSv0, htop] at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨⟨hKu, hSu⟩, hKv, hSv⟩ := ht
  refine ⟨u₀, v₀, sbBuild_standard p0 hInit1, sbBuild_standard p0 hInit2,
    hKu0.symm, hSu0.symm, hKv0.symm, hSv0.symm, ?_, ?_,
    sign_pos_of_enclosure_w24 hpos, two_pow_lt_two_mul_three_pow_of_enclosure_w24 hS1 hup⟩
  · rw [odds_append, ← hKu, ← hKv]
  · rw [steps_append, ← hSu, ← hSv]

private theorem B1_witness_helper (base_runs top_runs : List (Bool × ℕ))
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv Mmin d_exp m : ℕ}
    (hbase : sbSigBuild (rlTop24 base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24 top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hKu0 : 3 ≤ Ku0) (hKv0 : 3 ≤ Kv0) (hS1 : 1 ≤ Su + Sv)
    (hMmin : Mmin + 3 ≤ Ku + Kv) (hMtop : Mmin + 3 ≤ Ku0 + Kv0)
    (hsmall :
      let K := Ku + Kv
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBound (rlTop24 top_runs) (Ku0, Su0) (Kv0, Sv0) true Cinit 1
      let kmod : ℕ := if res.1 then Ku0 else Kv0
      let kmul : ℕ := if res.1 then Kv0 else Ku0
      kmul + d_exp ≤ Mmin ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα : m * (Ku + Kv) + 3 * (Ku + Kv - Mmin - 2) * (Ku + Kv) ≤
      2 * (Ku + Kv - Mmin - 2) * (Su + Sv))
    (hβ : (m + 1) * (Ku + Kv) + (Ku + Kv - Mmin - 2) * (Su + Sv) ≤
      2 * (Ku + Kv - Mmin - 2) * (Ku + Kv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u₀, v₀, h0, hblk, eKu0, eSu0, eKv0, eSv0, eK, eS, hlt, hup'⟩ :=
    sbBuild_anchor_data base_runs top_runs hbase htop hpos hup hS1
  obtain ⟨W, hcard, hW⟩ := descent_B1_class_large (rlTop24 top_runs) (Mmin := Mmin)
    (d_exp := d_exp) (m := m) h0 hblk (by rw [eKu0]; exact hKu0) (by rw [eKv0]; exact hKv0)
    (by rw [eK, eS]; exact hlt) (by rw [eK, eS]; exact hup'.le)
    (by rw [eK]; exact hMmin) (by rw [eKu0, eKv0]; exact hMtop)
    (by rw [eK, eKu0, eSu0, eKv0, eSv0]; exact hsmall)
    (by rw [eK, eS]; exact hα) (by rw [eK, eS]; exact hβ)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
    exact ⟨hcl, hKw.trans eK, hSw.trans eS, by rw [hKw, hSw, eK, eS]; exact hlt, hno⟩⟩

private theorem flat_witness_helper (base_runs top_runs : List (Bool × ℕ))
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv n d_exp m : ℕ}
    (hbase : sbSigBuild (rlTop24 base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24 top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hKu0 : 3 ≤ Ku0) (hKv0 : 3 ≤ Kv0) (hS1 : 1 ≤ Su + Sv)
    (hK79 : 79335 ≤ Ku + Kv) (hn1 : 2 ≤ n) (hnle : n ≤ Ku + Kv)
    (hMle : Ku + Kv - n + 2 ≤ Ku0 + Kv0) (h209 : (209 * n) / 200 ≤ Ku + Kv)
    (hsmall :
      let K := Ku + Kv
      let Cinit : ℤ := ((K : ℤ) ^ 9 + 1) * 73
      let res := sbDescentBound (rlTop24 top_runs) (Ku0, Su0) (Kv0, Sv0) true Cinit 1
      let kmod : ℕ := if res.1 then Ku0 else Kv0
      let kmul : ℕ := if res.1 then Kv0 else Ku0
      kmul + d_exp ≤ K - (209 * n) / 200 ∧ ((kmod : ℤ) ^ 9 + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα : m * (Ku + Kv) + 3 * (n - 2) * (Ku + Kv) ≤ 2 * (n - 2) * (Su + Sv))
    (hβ : (m + 1) * (Ku + Kv) + (n - 2) * (Su + Sv) ≤ 2 * (n - 2) * (Ku + Kv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u₀, v₀, h0, _, eKu0, eSu0, eKv0, eSv0, eK, eS, hlt, hup'⟩ :=
    sbBuild_anchor_data base_runs top_runs hbase htop hpos hup hS1
  obtain ⟨W, hcard, hW⟩ := descent_flat_class_large (rlTop24 top_runs) (n := n)
    (d_exp := d_exp) (m := m) h0 (by rw [eKu0]; exact hKu0) (by rw [eKv0]; exact hKv0)
    (by rw [eK]; exact hK79) (by rw [eK, eS]; exact hlt) (by rw [eK, eS]; exact hup')
    hn1 (by rw [eK]; exact hnle) (by rw [eK, eKu0, eKv0]; exact hMle)
    (by rw [eK]; exact h209) (by rw [eK, eKu0, eSu0, eKv0, eSv0]; exact hsmall)
    (by rw [eK, eS]; exact hα) (by rw [eK, eS]; exact hβ)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
    exact ⟨hcl, hKw.trans eK, hSw.trans eS, by rw [hKw, hSw, eK, eS]; exact hlt, hno⟩⟩

/-- **Wave 17F Tests 8 & 10a — Past-`K(v)` `B = 1` Convergent Witnesses (`q_13, q_15, q_19, q_21, q_23`).**
Breaks `wave23a_residue_bound_wall` at EVERY odd convergent:
* `q_13` (`190,537`): **`99.62%`** (`≥ 2^32,252` words — vs Wave 23A `58.23%`, `2^18,852`).
* `q_15` (`10,781,274`): **`99.991%`** (`≥ 2^1,831,844` words — vs Wave 23A `98.23%`, `2^1,799,587`).
* `q_19` (`397,573,379`): **`99.9995%`** (`≥ 2^67,557,339` words — vs Wave 23A `56.76%`, `2^38,342,616`).
* `q_21` (`6,586,818,670`): **`99.99997%`** (`≥ 2^1,119,264,795` words — vs Wave 23A `93.96%`, `2^1,051,707,471`).
* `q_23` (`137,528,045,312`): **`99.999998%`** (`≥ 2^23,369,452,784` words — where Wave 23A was `< 50%`!). -/
theorem wave24a_convergent_past_Kv_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 32252 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1831844 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 10781274 ∧ circuitSteps w = 17087915 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 67557339 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 397573379 ∧ circuitSteps w = 630138897 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1119264795 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 6586818670 ∧ circuitSteps w = 10439860591 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369452784 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b9 : List (Bool × ℕ) :=
    [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2)]
  let b10 : List (Bool × ℕ) := b9 ++ [(true, 23)]
  have hb9 : sbSigBuild (rlTop24 b9) (3, 5) (2, 3) = ((306, 485), (665, 1054)) := by decide +kernel
  have hb10 : sbSigBuild (rlTop24 b10) (3, 5) (2, 3) = ((15601, 24727), (665, 1054)) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- q_13 (K = 190,537, Mmin = 729, d = 423, m = 32,252)
    exact B1_witness_helper b9 [(true, 23), (false, 2), (true, 2), (false, 1)]
      (Ku := 79335) (Su := 125743) (Kv := 111202) (Sv := 176251) (Mmin := 729) (d_exp := 423)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_15 (K = 10,781,274, Mmin = 960, d = 654, m = 1,831,844)
    exact B1_witness_helper b9
      [(true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55)]
      (Ku := 190537) (Su := 301994) (Kv := 10590737) (Sv := 16785921) (Mmin := 960) (d_exp := 654)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_19 (K = 397,573,379, Mmin = 1865, d = 1200, m = 67,557,339)
    exact B1_witness_helper b10
      [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)]
      (Ku := 171928773) (Su := 272500658) (Kv := 225644606) (Sv := 357638239)
      (Mmin := 1865) (d_exp := 1200)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_21 (K = 6,586,818,670, Mmin = 2211, d = 1546, m = 1,119,264,795)
    exact B1_witness_helper b10
      [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)]
      (Ku := 397573379) (Su := 630138897) (Kv := 6189245291) (Sv := 9809721694)
      (Mmin := 2211) (d_exp := 1546)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_23 (K = 137,528,045,312, Mmin = 3017, d = 2352, m = 23,369,452,784)
    exact B1_witness_helper b10
      [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9), (true, 1)]
      (Ku := 72057431991) (Su := 114208327604) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 3017) (d_exp := 2352)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)

/-- **Wave 17F Tests 8 & 10b — Eliahou–Hercher Semiconvergent Corridor Witnesses.**
Certifies BOTH straddling semiconvergents AND non-straddling positive-cone semiconvergents:
* **Eliahou–Hercher's unique `< q_23` signature `q_21 + q_22 = (72,057,431,991, 114,208,327,604)`:**
  **`99.999996%`** (`M = 2,602`, **`≥ 2^12,244,358,792`** excluded positive-sign words!).
* **Straddling semiconvergent `q_17 + 2 · v_17 = (171,928,773, 272,500,658)`** (where `K(v)/K = 31.24%`):
  **`99.9989%`** (`M = 1,855`, **`≥ 2^29,214,681`** words).
* **Positive-cone semiconvergent `q_13 + q_11 = (269,872, 427,737)`** (non-straddling, `D(v) > 0`!):
  **`99.73%`** (`M = 732`, **`≥ 2^45,733`** words).
* **Positive-cone semiconvergent `2 · q_13 + q_11 = (460,409, 729,731)`** (non-straddling, `D(v) > 0`!):
  **`99.73%`** (`M = 1,245`, **`≥ 2^78,023`** words). -/
theorem wave24a_eliahou_semiconvergent_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 12244358792 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 29214681 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 171928773 ∧ circuitSteps w = 272500658 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 45733 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 269872 ∧ circuitSteps w = 427737 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 78023 ≤ W.card ∧
      ∀ w ∈ W, DescentB1Class w ∧ circuitOdds w = 460409 ∧ circuitSteps w = 729731 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b9 : List (Bool × ℕ) :=
    [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2)]
  let b10 : List (Bool × ℕ) := b9 ++ [(true, 23)]
  have hb9 : sbSigBuild (rlTop24 b9) (3, 5) (2, 3) = ((306, 485), (665, 1054)) := by decide +kernel
  have hb10 : sbSigBuild (rlTop24 b10) (3, 5) (2, 3) = ((15601, 24727), (665, 1054)) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q_21 + q_22 (Eliahou unique < q_23, K = 72,057,431,991, Mmin = 2602, d = 1937, m = 12,244,358,792)
    exact B1_witness_helper b10
      [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9)]
      (Ku := 6586818670) (Su := 10439860591) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 2602) (d_exp := 1937)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_17 + 2 * v_17 (straddling semiconvergent, K = 171,928,773, Mmin = 1855, d = 1190, m = 29,214,681)
    exact B1_witness_helper b10
      [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4), (true, 2)]
      (Ku := 118212940) (Su := 187363077) (Kv := 53715833) (Sv := 85137581)
      (Mmin := 1855) (d_exp := 1190)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- q_13 + q_11 (positive-cone semiconvergent, K = 269,872, Mmin = 732, d = 426, m = 45,733)
    exact B1_witness_helper b9 [(true, 23), (false, 2), (true, 2), (false, 2)]
      (Ku := 79335) (Su := 125743) (Kv := 190537) (Sv := 301994)
      (Mmin := 732) (d_exp := 426)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · -- 2 * q_13 + q_11 (positive-cone semiconvergent, K = 460,409, Mmin = 1245, d = 580, m = 78,023)
    exact B1_witness_helper b10 [(false, 2), (true, 2), (false, 2), (true, 1)]
      (Ku := 269872) (Su := 427737) (Kv := 190537) (Sv := 301994)
      (Mmin := 1245) (d_exp := 580)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)

/-- **Wave 17F Tests 8 & 10c — Unrestricted Flat (NO discrepancy cap!) Past-`K(v)` Witnesses.**
Breaks `K(v)` even for arbitrary unrestricted flat rearrangements:
* `q_13`: **`95.00%` of `K`** (`≥ 2^30,757` words — vs Wave 23A `55.58%`, `2^17,995`).
* `q_19`: **`93.00%` of `K`** (`≥ 2^62,828,620` words — vs Wave 23A `54.05%`, `2^36,516,818`).
* `q_21 + q_22`: **`95.00%` of `K`** (`≥ 2^11,632,141,272` words).
* `q_23`: **`95.25%` of `K`** (`≥ 2^22,260,175,188` words — where Wave 23A was `45.3%`!). -/
theorem wave24a_unrestricted_flat_past_Kv_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 30757 ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧ circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 62828620 ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧ circuitOdds w = 397573379 ∧ circuitSteps w = 630138897 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 11632141272 ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧ circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 22260175188 ≤ W.card ∧
      ∀ w ∈ W, DescentFlatClass w ∧ circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b10 : List (Bool × ℕ) :=
    [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23)]
  let b17 : List (Bool × ℕ) :=
    b10 ++ [(false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4)]
  let b21 : List (Bool × ℕ) :=
    b17 ++ [(true, 3), (false, 1), (true, 1), (false, 15)]
  have hb10 : sbSigBuild (rlTop24 b10) (3, 5) (2, 3) = ((15601, 24727), (665, 1054)) := by
    decide +kernel
  have hb17 : sbSigBuild (rlTop24 b17) (3, 5) (2, 3) =
      ((10781274, 17087915), (53715833, 85137581)) := by decide +kernel
  have hb21 : sbSigBuild (rlTop24 b21) (3, 5) (2, 3) =
      ((397573379, 630138897), (6189245291, 9809721694)) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- q_13 at 95% (n = 181,010, d = 360, m = 30,757)
    exact flat_witness_helper b10 [(false, 2), (true, 2), (false, 1)]
      (Ku := 79335) (Su := 125743) (Kv := 111202) (Sv := 176251) (n := 181010) (d_exp := 360)
      hb10 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_19 at 93% (n = 369,743,242, d = 468, m = 62,828,620)
    exact flat_witness_helper b17 [(true, 3), (false, 1)]
      (Ku := 171928773) (Su := 272500658) (Kv := 225644606) (Sv := 357638239)
      (n := 369743242) (d_exp := 468)
      hb17 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_21 + q_22 at 95% (n = 68,454,560,391, d = 579, m = 11,632,141,272)
    exact flat_witness_helper b21 [(true, 1), (false, 9)]
      (Ku := 6586818670) (Su := 10439860591) (Kv := 65470613321) (Sv := 103768467013)
      (n := 68454560391) (d_exp := 579)
      hb21 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_23 at 95.25% (n = 131,000,000,000, d = 993, m = 22,260,175,188)
    exact flat_witness_helper b21 [(true, 1), (false, 9), (true, 1)]
      (Ku := 72057431991) (Su := 114208327604) (Kv := 65470613321) (Sv := 103768467013)
      (n := 131000000000) (d_exp := 993)
      hb21 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)

private theorem christoffel_not_dvd_defectZ {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hsize : (3 : ℤ) ^ circuitOdds u < cutDenZ (u ++ v)) :
    ¬ cutDenZ (u ++ v) ∣ defectZ (u ++ v) := by
  intro hdvd
  have h1 : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ ([] ++ (u ++ v)) := by simpa using hdvd
  have hflNil : FlatWord ([] : List Circuit) := fun _ h => by simp at h
  have hdvd6 := prefix_redSix_dvd huv (List.nil_append (u ++ v)).symm hflNil rfl dvd_rfl h1
  rw [one_mul] at hdvd6
  have hr6 : redSix u [] [] = (3 : ℤ) ^ (circuitOdds u - 1) := by
    unfold redSix; simp [circuitOdds]
  rw [hr6] at hdvd6
  have hDpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ; have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      exact_mod_cast hlt
    linarith
  have hle := abs_le_of_dvd_ne_zero_w24 hdvd6 (by positivity)
  rw [abs_of_pos hDpos, abs_of_pos (by positivity)] at hle
  have h3le : (3 : ℤ) ^ (circuitOdds u - 1) ≤ (3 : ℤ) ^ circuitOdds u :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  linarith

private theorem composite_witness_helper (runs : List (Bool × ℕ)) {Ku Su Kv Sv g d d_kv m : ℕ}
    (hsig : sbSigBuild (rlTop24 runs) (3, 5) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hupg : (g * (Su + Sv) - 1) * 693147180559945309417232121459 <
      (g * (Ku + Kv)) * 1098612288668109691395245236922)
    (hS1 : 1 ≤ g * (Su + Sv)) (hg : 2 ≤ g) (hd : d + 3 ≤ (g - 1) * (Ku + Kv))
    (hKlt : Ku + Kv < 3 ^ d) (hdkv_le : d_kv ≤ Kv) (hKvgap : (Ku + Kv) ^ 9 + 1 < 3 ^ d_kv)
    (hα : m * (Ku + Kv) + 3 * ((g - 1) * (Ku + Kv) - d - 2) * (Ku + Kv) ≤
      2 * ((g - 1) * (Ku + Kv) - d - 2) * (Su + Sv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧ circuitOdds w = g * (Ku + Kv) ∧
        circuitSteps w = g * (Su + Sv) ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  let uInit : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
  let vInit : List Circuit := [⟨2, 1⟩]
  let p := rlTop24 runs
  let u := (sbBuild p uInit vInit).1
  let v := (sbBuild p uInit vInit).2
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p (StandardPair.right .base)
  have hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p .base
  have hb := sbBuild_sig p uInit vInit
  have e1 : (circuitOdds uInit, circuitSteps uInit) = (3, 5) := rfl
  have e2 : (circuitOdds vInit, circuitSteps vInit) = (2, 3) := rfl
  rw [e1, e2, hsig] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨hKu, hSu⟩, hKv, hSv⟩ := hb
  have hKw : circuitOdds (u ++ v) = Ku + Kv := by rw [odds_append, ← hKu, ← hKv]
  have hSw : circuitSteps (u ++ v) = Su + Sv := by rw [steps_append, ← hSu, ← hSv]
  have hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    rw [hKw, hSw]; exact sign_pos_of_enclosure_w24 hpos
  have hupg' : 2 ^ (g * circuitSteps (u ++ v)) ≤ 2 * 3 ^ (g * circuitOdds (u ++ v)) := by
    rw [hKw, hSw]; exact (two_pow_lt_two_mul_three_pow_of_enclosure_w24 hS1 hupg).le
  have hKu_ge : 1 ≤ Ku := by
    have h1 := (sp_counts' huv).1; exact hKu ▸ h1
  have hKv_ge : 2 ≤ Kv := by
    have h1 := (sp_counts' huv).2.2.1; exact hKv ▸ h1
  have hno0 : ¬ cutDenZ (u ++ v) ∣ defectZ (u ++ v) := by
    apply christoffel_not_dvd_defectZ huv hlt
    have hpade := two_sided_gap_bound (S := circuitSteps (u ++ v)) (K := circuitOdds (u ++ v))
      (by have := (sp_counts' huv).2.1; rw [steps_append]; omega) (by omega)
    have hDpos : 0 < cutDenZ (u ++ v) := by
      unfold cutDenZ; have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
        exact_mod_cast hlt
      linarith
    have habsD : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ circuitOdds (u ++ v)| = cutDenZ (u ++ v) :=
      abs_of_pos hDpos
    rw [habsD] at hpade
    have hKvgap' : (Ku + Kv) ^ 9 + 1 < 3 ^ Kv :=
      lt_of_lt_of_le hKvgap (Nat.pow_le_pow_right (by norm_num) hdkv_le)
    have hKvZ : ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) < (3 : ℤ) ^ circuitOdds v := by
      rw [hKw, ← hKv]; exact_mod_cast hKvgap'
    have h3u : (0 : ℤ) < (3 : ℤ) ^ circuitOdds u := by positivity
    have h1 : ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * (3 : ℤ) ^ circuitOdds u <
        ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by
      calc _ < (3 : ℤ) ^ circuitOdds v * (3 : ℤ) ^ circuitOdds u := mul_lt_mul_of_pos_right hKvZ h3u
        _ = (3 : ℤ) ^ circuitOdds (u ++ v) := by rw [odds_append, pow_add]; ring
        _ ≤ ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := hpade
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  obtain ⟨W, hcard, hW⟩ := composite_multiple_block_flip_large (g := g) (d := d) (m := m)
    huv hblk hlt hupg' hno0 hg (by rw [hKw]; exact hd) (by rw [hKw]; exact hKlt)
    (by rw [hKw, hSw]; exact hα)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hcl, hK, hS, hsg, hno⟩ := hW w hw
    exact ⟨hcl, by rw [hK, hKw], by rw [hS, hSw], hsg, hno⟩⟩

/-- **Wave 17F Tests 8 & 10d — Composite-Multiple `g · (u ++ v)` Witnesses (`2·q_13`, `55·q_13`, `2·q_21`, `55·q_21`).**
Covers `(g - 1) / g` linear density on non-coprime multiples (`50%` at `2·q_13` with `2^32,374`,
`98.18%` at `55·q_13` with `2^1,748,355`, `50%` at `2·q_21` with `2^1,119,265,168`, and
`98.18%` at `55·q_21` with **`≥ 2^60,440,319,284`** words!). -/
theorem wave24a_composite_multiple_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 32374 ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧ circuitOdds w = 2 * 190537 ∧
        circuitSteps w = 2 * 301994 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1748355 ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧ circuitOdds w = 55 * 190537 ∧
        circuitSteps w = 55 * 301994 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1119265168 ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧ circuitOdds w = 2 * 6586818670 ∧
        circuitSteps w = 2 * 10439860591 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 60440319284 ≤ W.card ∧
      ∀ w ∈ W, CompositeMultipleClass w ∧ circuitOdds w = 55 * 6586818670 ∧
        circuitSteps w = 55 * 10439860591 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
        ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let r13 : List (Bool × ℕ) :=
    [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
      (false, 2), (true, 2), (false, 1)]
  let r21 : List (Bool × ℕ) :=
    r13 ++ [(true, 1), (false, 55), (true, 1), (false, 4), (true, 3), (false, 1),
      (true, 1), (false, 15)]
  have h13 : sbSigBuild (rlTop24 r13) (3, 5) (2, 3) = ((79335, 125743), (111202, 176251)) := by
    decide +kernel
  have h21 : sbSigBuild (rlTop24 r21) (3, 5) (2, 3) =
      ((397573379, 630138897), (6189245291, 9809721694)) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact composite_witness_helper r13 (g := 2) (d := 12) (d_kv := 102) (m := 32374) h13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact composite_witness_helper r13 (g := 55) (d := 12) (d_kv := 102) (m := 1748355) h13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact composite_witness_helper r21 (g := 2) (d := 21) (d_kv := 187) (m := 1119265168) h21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact composite_witness_helper r21 (g := 55) (d := 21) (d_kv := 187) (m := 60440319284) h21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

private theorem dfits_mk24 {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Wave 17F Test 9a (Tail-cap & `d = 1` deletion — `(17, 27)` `3n + 71515` control cycle):**
Deleting the positive fixed-tail bound `M ≥ Mmin` and `d = 1` admits a certified coprime
`3n + 71515` whole-word cycle (`M = 0`) on the `(17, 27)` straddling pair where `SBState` holds
at `M = 0` without contradiction. -/
theorem wave24a_tail_and_offset_deletion_witness :
    ∃ (u v X' : List Circuit),
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      FlatWord X' ∧ circuitOdds X' = circuitOdds (u ++ v) ∧
      circuitSteps X' = circuitSteps (u ++ v) ∧
      DPath 71515 12672571 X' 12672571 ∧ Nat.Coprime 12672571 71515 ∧
      cutDenZ (u ++ v) ∣ (71515 : ℤ) * redSix u (u ++ v) X' ∧
      SBState u v true 0 0 71515
        (71515 * ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) *
          (1 + 8 * |(flatDefectWeight X' : ℤ) - (flatDefectWeight (u ++ v) : ℤ)|)) := by
  let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  let v : List Circuit := u ++ u ++ [⟨2, 1⟩]
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v :=
    StandardPair.left (StandardPair.left (StandardPair.right (StandardPair.right .base)))
  let X' : List Circuit :=
    [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  have hdp : DPath 71515 12672571 X' 12672571 :=
    .cons (dfits_mk24 9522307 6372043 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk24 7159609 4796911 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk24 8099257 1807781 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk24 9156361 2042693 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk24 10345603 2306969 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk24 7777081 5208559 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                (.cons (dfits_mk24 8793913 1962149 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                  (.cons (dfits_mk24 9937849 2216357 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                    (.cons (dfits_mk24 11224777 2502341 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                      (.cons (dfits_mk24 12672571 2824073 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                        (.nil 12672571))))))))))
  have hfl : FlatWord X' := by unfold FlatWord; decide
  have hK : circuitOdds X' = circuitOdds (u ++ v) := by decide
  have hS : circuitSteps X' = circuitSteps (u ++ v) := by decide
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by decide
  have hup_w : 2 ^ circuitSteps (u ++ v) ≤ 2 * 3 ^ circuitOdds (u ++ v) := by decide
  have ht := tightBounds_of_top huv hlt_w hup_w
  have hDeq : cutDenZ X' = cutDenZ (u ++ v) := by unfold cutDenZ; rw [hK, hS]
  have hcyc : cutDenZ (u ++ v) ∣ (71515 : ℤ) * defectZ (X' ++ []) := by
    rw [List.append_nil, ← hDeq]; exact dcycle_dvd_defectZ_w24 hdp
  have hdvd6 := prefix_redSix_dvd huv (List.append_nil (u ++ v)).symm hfl hS dvd_rfl hcyc
  have hDpos : 0 < cutDenZ (u ++ v) := by decide
  have hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v) := by decide
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight (u ++ v) : ℤ)| * (3 : ℤ) ^ 0 ≤
      |(flatDefectWeight X' : ℤ) - (flatDefectWeight (u ++ v) : ℤ)| * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (by have : (1 : ℤ) = 3 ^ 0 := rfl; rw [this]; exact pow_le_pow_right₀ (by norm_num) (Nat.zero_le _))
  have hst := sbState_init huv (List.append_nil (u ++ v)).symm hfl hS
    (by decide) le_rfl (by norm_num : (0 : ℤ) < 71515) (by positivity)
    (abs_nonneg _) hDpos (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  exact ⟨u, v, X', huv, hlt_w, hfl, hK, hS, hdp, by decide, hdvd6, hst⟩

/-- **Wave 17F Test 9b (Base-modulus deletion):** deleting `1 < |cutDenZ mul₀|` (`v₀ = [⟨2, 1⟩]`,
`|D(v₀)| = 1`) admits exact integer solutions `q · D(v₀) = 3^e` for every `e`. -/
theorem wave24a_base_modulus_deletion_witness :
    |cutDenZ [(⟨2, 1⟩ : Circuit)]| = 1 ∧
    ∀ e : ℕ, ∃ q : ℤ, q * cutDenZ [(⟨2, 1⟩ : Circuit)] = (3 : ℤ) ^ e :=
  ⟨by decide, wave24a_honest_wall.2⟩

/-- **Wave 17F Test 9c (Slope-cap `2^S ≤ 2 · 3^K` deletion):** deleting `2^S ≤ 2 · 3^K` admits
the steep flat word `[⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩]` (`K = 3, S = 6`) where `|cutDenZ u| = 37 > 27 = 3^K`. -/
theorem wave24a_slope_cap_deletion_witness :
    ∃ u : List Circuit, FlatWord u ∧
      2 * 3 ^ circuitOdds u < 2 ^ circuitSteps u ∧
      (3 : ℤ) ^ circuitOdds u < |cutDenZ u| :=
  ⟨[⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩], by unfold FlatWord; decide, by decide, by decide⟩

/-- **Wave 17F Test 9d (Christoffel anchor deletion):** weakening `StandardPair` to `FlatWord`
admits a certified coprime `3n + 5` cycle through `29` on `((1,1)(2,1))^4`. -/
theorem wave24a_anchor_deletion_witness :
    ∃ w : List Circuit, FlatWord w ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      DPath 5 29 w 29 ∧ Nat.Coprime 29 5 := by
  refine ⟨[⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩],
    by unfold FlatWord; decide, by decide, ?_, by decide⟩
  exact .cons (dfits_mk24 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
    (.cons (dfits_mk24 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk24 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk24 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk24 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk24 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk24 23 17 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.cons (dfits_mk24 29 7 (by decide) (by decide) (by norm_num) (by norm_num)
                    (by decide))
                  (.nil 29))))))))

end HonestWallAndTests8to10

end Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.two_sided_gap_bound
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.cutDenZ_append_L
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.cutDenZ_append_R
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.abs_cutDenZ_le_three_pow
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.abs_two_pow_sub_three_pow_gt_one
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.tightBounds_of_top
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.tightBounds_step_left
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.tightBounds_step_right
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.tight_pair_slope_bound
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.three_pow_div_poly_mono
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.redB_eq_six_mul_redSix
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.prefix_redSix_dvd
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.redSix_quotient_mod_eight
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.standardFlatPair_det_v_exact
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_init
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_peel_left_same
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_peel_right_same
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_flip_L_to_R
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_flip_R_to_L
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_contradiction_a0
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_contradiction_apos
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbBuild_standard
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbBuild_sig
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_descend_a0
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sbState_refute_all_M
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sb_descent_bounded_disc_no_dcycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sb_descent_B1_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sb_descent_B1_a0_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.sb_descent_unrestricted_flat_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.geomPow_mul_sub
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wordPow_odds
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wordPow_steps
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.cutDenZ_wordPow
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.defectZ_wordPow
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.geomPow_ge_mul_three_pow
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.geomPow_coprime_smooth
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.composite_multiple_prefix_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.composite_multiple_identity_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.blockFlipSet24_strictly_decreases_weight
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.descent_B1_class_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.descent_flat_class_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.composite_multiple_class_no_cycle
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_classes_anchored_to_frozen_iter
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.descent_B1_class_large
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.descent_flat_class_large
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.composite_multiple_block_flip_large
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_honest_wall
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_convergent_past_Kv_witnesses
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_eliahou_semiconvergent_witnesses
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_unrestricted_flat_past_Kv_witnesses
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_composite_multiple_witnesses
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_tail_and_offset_deletion_witness
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_base_modulus_deletion_witness
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_slope_cap_deletion_witness
#print axioms Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions.wave24a_anchor_deletion_witness
