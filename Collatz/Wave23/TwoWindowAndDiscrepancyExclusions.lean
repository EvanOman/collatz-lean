import Collatz.Wave20.ConvergentSwapAndDensityObstruction

/-!
# Wave 23A — Beyond-50% Linear-Density, Two-Window, and Bounded-Discrepancy Cycle Exclusions

Wave 20B (`Collatz.Wave20.ConvergentSwapAndDensityObstruction`) used the cycle equation
`cutDen w ∣ defectZ w` via the reduced residue `redB` to exclude all flat rearrangements of a
single prefix window carrying at most half of the odd steps of `v` (`2 * K(X) ≤ K(v)`), reaching
`47.0%` of odd steps (`≥ 2^{525,853,757}` words) at `q_21` and staying below `50%` at every
convergent.

This module pushes that mechanism past `50%` and to its exact sharp ceiling:

1. **Two-window reduced residue (`redTwo`) and universal non-vanishing.**
   For `u ++ v = X ++ M ++ Y` rewritten to `w₁ = X' ++ M ++ Y'` (both a prefix window `X` and a
   suffix window `Y` rewritten independently with fixed middle `M`), multiplying the `u`-form
   identity by `8 · 2^S(Y)` and using `2^S ≡ 3^K (mod D)` cancels `3^(K(M) + K(Y))` from all
   terms, producing a single reduced residue `redTwo u X X' Y Y'` (`two_window_reduced_dvd`).
   Whenever `1 < cutDenZ u` (true for every straddling pair with `4 ≤ K`), `redTwo`, `redA`,
   and `redC` are all non-zero by `{2, 3}`-coprimality of `cutDenZ u` (`redTwo_ne_zero`).

2. **Sharp flat-window exponent — breaking `50%` at `q_13`, `q_15`, `q_19`, `q_21`.**
   Using the exact identity `3^α · (4^α · 9^β) = 4^α · 3^K(X)` together with the Christoffel
   slope bound `200 · S ≤ 317 · K` (`4^34 < 3^43`), we bound `4^α · 9^β ≤ 9 · 3^((209·K(X))/200)`
   (`flat_defect_weight_sharp_exp`). This yields:
   * `christoffel_two_window_no_cycle` — **all `K`, unconditionally**: any flat two-window
     rewrite with `6 · (K(X) + K(Y)) ≤ 5 · K(v)` (`83.3%` of `K(v)`) carries no Collatz cycle.
   * `christoffel_95pct_window_no_cycle` — for `100,000 ≤ K(v)`: any flat prefix rewrite with
     `21 · K(X) ≤ 20 · K(v)` (`95.24%` of `K(v)` — `55.6%` at `q_13`, `93.6%` at `q_15`,
     `54.1%` at `q_19`, `89.5%` at `q_21`, `≥ 2^{1,001,626,204}` words at `q_21`).
   * `christoffel_sharp_two_window_no_cycle` — for `100,000 ≤ K(v)`: any balanced two-window
     flat rewrite with `41 · K(X) ≤ 20 · K(v)` and `41 · K(Y) ≤ 20 · K(v)` (`97.56%` of `K(v)` —
     `56.9%` at `q_13`, `95.8%` at `q_15`, `55.4%` at `q_19`, `91.7%` at `q_21`,
     `≥ 2^{1,026,056,108}` words at `q_21`).

3. **Bounded-discrepancy (`L^∞`) rearrangements and global two-swap exclusion.**
   Under `PrefixDiscrepancyLe K S B`, the `(4/3)^α` blowup disappears completely:
   `9 · flatDefectWeight X' ≤ countTwoOne X' · 2^(B + 1) · 3^K(X')`
   (`bounded_discrepancy_flatDefectWeight_le`), extending exclusions up to `K(v) - O(log K + B)`
   (`94.0%` at `q_21` with `≥ 2^{1,051,707,471}` `B = 1` words, `98.2%` at `q_15`).
   The same two-window + interior-residue machinery resolves arbitrary disjoint two-swap
   neighbours at any two positions whenever `K(u) + 2 · L + 6 ≤ K(v)` (`christoffel_two_swap_no_cycle`).

4. **Sharp ceiling of the `0 < |R| < D` mechanism (`wave23a_residue_bound_wall`).**
   We prove the exact global maximizer `flatDefectWeight ((1,1)^α ++ (2,1)^β) = 4^α · (9^β - 8^β)`
   and show that whenever `K(X) + K(Y) ≥ K(v)` (fixed middle `K(M) ≤ K(u)`), `D < redTwo` and
   `D < redB` even at zero perturbation (`X' = X`, `Y' = Y`), proving that `K(v) < K` is a hard
   wall of the `u`-form `0 < |R| < D` mechanism (100% whole-word exclusion is impossible via
   `|redTwo| < D`), alongside an explicit discrepancy-separation witness at `(29, 46)`.

5. **Wave 17F Tests 8, 9, and 10 + frozen `Collatz.iter` anchoring.**
   Certified positive-sign non-vacuity and convergent witnesses at `q_13`, `q_15`, `q_19`, `q_21`,
   hypothesis-deletion countermodels (`3n + 5` anchor deletion, `3n + 71515` window-cap deletion,
   `(29, 46)` discrepancy deletion), and direct anchoring to frozen `Collatz.iter`.

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave23.TwoWindowAndDiscrepancyExclusions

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

/-! ## Section 0: local elementary helpers -/

section Helpers

private theorem sp_counts {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

private theorem sp_flat {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : FlatWord u ∧ FlatWord v := by
  induction h with
  | base =>
    exact ⟨fun c hc => Or.inl (List.mem_singleton.mp hc),
      fun c hc => Or.inr (List.mem_singleton.mp hc)⟩
  | left _ ih => exact ⟨ih.1, Collatz.Wave15D.flat_append_iff.mpr ih⟩
  | right _ ih => exact ⟨Collatz.Wave15D.flat_append_iff.mpr ih, ih.2⟩

private theorem sp_twoOne {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : 1 ≤ countTwoOne v := by
  induction h with
  | base => decide
  | left _ ih => rw [Collatz.Wave15D.countTwoOne_append]; omega
  | right _ ih => exact ih

private theorem cutDenZ_coprime_smooth' {w : List Circuit} (hK : 0 < circuitOdds w)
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

private theorem cycle_dvd_defectZ' {x : ℕ} {w : List Circuit} (hp : CircuitPath x w x)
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

private theorem dcycle_dvd_defectZ' {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w ∣ (d : ℤ) * defectZ w := by
  have h := dpath_cycle_identity hp
  refine ⟨(x : ℤ) - d, ?_⟩
  unfold defectZ cutDenZ
  linear_combination (-1 : ℤ) * h

private theorem abs_le_of_dvd_ne_zero' {g m : ℤ} (h : g ∣ m) (hm : m ≠ 0) : |g| ≤ |m| :=
  Int.le_of_dvd (abs_pos.mpr hm) ((abs_dvd_abs g m).mpr h)

private theorem flat_prefix_with_odds' {w : List Circuit} (hw : FlatWord w) :
    ∀ n, n ≤ circuitOdds w →
      ∃ X b, w = X ++ b ∧ circuitOdds X ≤ n ∧ n ≤ circuitOdds X + 1 := by
  induction w with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, le_trans hn (Nat.le_succ _)⟩
  | cons c rest ih =>
    intro n hn
    have hrest : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
    have hc : circuitOdds (c :: rest) = circuitOdds [c] + circuitOdds rest :=
      odds_append [c] rest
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

private theorem log23_enclosure_30' :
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

private theorem sign_pos_of_enclosure' {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30'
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

private theorem sign_neg_of_enclosure' {S K : ℕ}
    (h : S * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 3 ^ K := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30'
  have hR : (S : ℝ) * 693147180559945309417232121459 <
      K * 1098612288668109691395245236922 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (α := ℝ) S)
  have h2 := mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg (α := ℝ) K)
  have h3 : (10 : ℝ) ^ 30 * ((S : ℝ) * Real.log 2) < (10 : ℝ) ^ 30 * (K * Real.log 3) := by
    linarith
  have h4 : (S : ℝ) * Real.log 2 < K * Real.log 3 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((2 : ℝ) ^ S) < Real.log ((3 : ℝ) ^ K) := by
    rw [Real.log_pow, Real.log_pow]; exact h4
  have h6 : (2 : ℝ) ^ S < (3 : ℝ) ^ K :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem two_window_word_facts {u v X X' M Y Y' : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y) :
    X' ++ M ++ Y' ≠ [] ∧ cutDenZ (X' ++ M ++ Y') = cutDenZ (u ++ v) ∧
      circuitOdds (X' ++ M ++ Y') = circuitOdds (u ++ v) ∧
      circuitSteps (X' ++ M ++ Y') = circuitSteps (u ++ v) := by
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hKe : circuitOdds (X' ++ M ++ Y') = circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append, odds_append, odds_append, hKX, hKY]
  have hSe : circuitSteps (X' ++ M ++ Y') = circuitSteps (u ++ v) := by
    rw [heq, steps_append, steps_append, steps_append, steps_append, hSX, hSY]
  refine ⟨?_, ?_, hKe, hSe⟩
  · intro hnil
    rw [hnil, odds_append] at hKe
    have : circuitOdds ([] : List Circuit) = 0 := rfl
    omega
  · unfold cutDenZ; rw [hKe, hSe]

end Helpers

/-! ## Section 1: Exact Two-Window Identity, Non-Vanishing `redTwo`, and Common-Divisor Cap -/

section TwoWindowIdentity

/-- **Two-window defect jump.** Rewriting both a prefix window `X` to `X'` and a suffix window
`Y` to `Y'` (preserving signatures) shifts `defectZ` by
`3^(K(M) + K(Y)) · (defectZ X' - defectZ X) + 2^(S(X) + S(M)) · (defectZ Y' - defectZ Y)`. -/
theorem two_window_defectZ_jump (X X' M Y Y' : List Circuit)
    (hSX : circuitSteps X' = circuitSteps X) (hKY : circuitOdds Y' = circuitOdds Y) :
    defectZ (X' ++ M ++ Y') - defectZ (X ++ M ++ Y) =
      (3 : ℤ) ^ (circuitOdds M + circuitOdds Y) * (defectZ X' - defectZ X) +
        (2 : ℤ) ^ (circuitSteps X + circuitSteps M) * (defectZ Y' - defectZ Y) := by
  rw [defectZ_append (X' ++ M) Y', defectZ_append (X ++ M) Y,
    defectZ_append X' M, defectZ_append X M,
    steps_append, steps_append, pow_add, pow_add, hSX, hKY]
  ring

/-- Reduced residue for a simultaneous prefix-window (`X ↦ X'`) and suffix-window (`Y ↦ Y'`)
rewrite of a Christoffel word `u ++ v = X ++ M ++ Y`. -/
def redTwo (u X X' Y Y' : List Circuit) : ℤ :=
  6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) +
    8 * cutDenZ u *
      ((2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
        3 ^ circuitOdds X * (defectZ Y' - defectZ Y))

/-- **Exact algebraic congruence for `redTwo`** (no cycle hypothesis, every `K`). -/
theorem two_window_redTwo_exact {u v X X' M Y Y' : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hSX : circuitSteps X' = circuitSteps X) (hKY : circuitOdds Y' = circuitOdds Y) :
    redTwo u X X' Y Y' * (3 : ℤ) ^ (circuitOdds M + circuitOdds Y) =
      8 * (2 : ℤ) ^ circuitSteps Y *
        (defectZ (X' ++ M ++ Y') * cutDenZ u - defectZ u * cutDenZ (u ++ v)) -
      (6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds u - 1) +
        8 * cutDenZ u * (defectZ Y' - defectZ Y)) * cutDenZ (u ++ v) := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts huv
  have hKw : circuitOdds (u ++ v) = circuitOdds X + circuitOdds M + circuitOdds Y := by
    rw [heq, odds_append, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps M + circuitSteps Y := by
    rw [heq, steps_append, steps_append]
  have hSw' : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have hj := two_window_defectZ_jump X X' M Y Y' hSX hKY
  rw [← heq] at hj
  have hd := standardFlatPair_det_u_exact huv
  unfold cocycleDet at hd
  have hid : defectZ (X' ++ M ++ Y') * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
      6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) +
        cutDenZ u * ((3 : ℤ) ^ (circuitOdds M + circuitOdds Y) * (defectZ X' - defectZ X) +
          (2 : ℤ) ^ (circuitSteps X + circuitSteps M) * (defectZ Y' - defectZ Y)) := by
    linear_combination cutDenZ u * hj - hd
  have h1 : (2 : ℤ) ^ circuitSteps (u ++ v) = 8 * 2 ^ (circuitSteps (u ++ v) - 3) := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps (u ++ v) = s + 3 := ⟨circuitSteps (u ++ v) - 3, by omega⟩
    rw [hs, Nat.add_sub_cancel, pow_add]; ring
  have h2 : (2 : ℤ) ^ circuitSteps Y * 2 ^ (circuitSteps X + circuitSteps M) =
      2 ^ circuitSteps (u ++ v) := by
    rw [← pow_add]; congr 1; omega
  have h3 : (3 : ℤ) ^ circuitOdds (u ++ v) * 3 ^ (circuitOdds u - 1) =
      3 ^ (circuitOdds X + circuitOdds u - 1) * 3 ^ (circuitOdds M + circuitOdds Y) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h4 : (3 : ℤ) ^ circuitOdds (u ++ v) =
      3 ^ circuitOdds X * 3 ^ (circuitOdds M + circuitOdds Y) := by
    rw [← pow_add]; congr 1; omega
  have hD : cutDenZ (u ++ v) = 2 ^ circuitSteps (u ++ v) - 3 ^ circuitOdds (u ++ v) := rfl
  unfold redTwo
  rw [hid, hD]
  linear_combination
    (6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds u - 1)) * h1 +
    (-(8 * cutDenZ u * (defectZ Y' - defectZ Y))) * h2 +
    (-(6 * (2 : ℤ) ^ circuitSteps Y)) * h3 +
    (-(8 * cutDenZ u * (defectZ Y' - defectZ Y))) * h4

/-- **Two-window reduction of the cycle equation.** Every `g` dividing both `D(u ++ v)` and
`t * defectZ (X' ++ M ++ Y')` divides `t * redTwo u X X' Y Y'`. -/
theorem two_window_reduced_dvd {u v X X' M Y Y' : List Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hSX : circuitSteps X' = circuitSteps X) (hKY : circuitOdds Y' = circuitOdds Y)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (X' ++ M ++ Y')) :
    g ∣ t * redTwo u X X' Y Y' := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts huv
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hSw' : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  have hcop : IsCoprime g (2 ^ 0 * 3 ^ (circuitOdds M + circuitOdds Y)) :=
    IsCoprime.of_isCoprime_of_dvd_left
      (cutDenZ_coprime_smooth' (by omega) (by omega) 0 (circuitOdds M + circuitOdds Y)) hgD
  have hex := two_window_redTwo_exact huv heq hSX hKY
  have hdvd : g ∣ (t * redTwo u X X' Y Y') * (2 ^ 0 * 3 ^ (circuitOdds M + circuitOdds Y)) := by
    have e : (t * redTwo u X X' Y Y') * (2 ^ 0 * 3 ^ (circuitOdds M + circuitOdds Y)) =
        8 * (2 : ℤ) ^ circuitSteps Y *
          (t * defectZ (X' ++ M ++ Y') * cutDenZ u - t * defectZ u * cutDenZ (u ++ v)) -
        t * (6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds u - 1) +
          8 * cutDenZ u * (defectZ Y' - defectZ Y)) * cutDenZ (u ++ v) := by
      rw [pow_zero, one_mul]
      linear_combination t * hex
    rw [e]
    exact dvd_sub
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hgW _) (dvd_mul_of_dvd_right hgD _)) _)
      (dvd_mul_of_dvd_right hgD _)
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- On every straddling Christoffel pair (`3^K < 2^S`, `2^S(v) < 3^K(v)`) with `4 ≤ K`,
the left half `u` has strictly positive denominator `1 < cutDenZ u`. -/
theorem straddling_pair_cutDenZ_u_gt_one {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK4 : 4 ≤ circuitOdds (u ++ v)) :
    1 < cutDenZ u := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts huv
  have huni := standardFlatPair_unimodular huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hSw : circuitSteps (u ++ v) = circuitSteps u + circuitSteps v := steps_append u v
  -- First show `3^K(u) < 2^S(u)` via unimodularity + `3^K < 2^S`.
  have hlt_u : 3 ^ circuitOdds u < 2 ^ circuitSteps u := by
    have hpow : (3 ^ circuitOdds u) ^ circuitOdds (u ++ v) <
        (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by
      have h1 : circuitOdds u * circuitSteps (u ++ v) <
          circuitSteps u * circuitOdds (u ++ v) := by
        rw [hKw, hSw]; nlinarith
      calc (3 ^ circuitOdds u) ^ circuitOdds (u ++ v)
          = (3 ^ circuitOdds (u ++ v)) ^ circuitOdds u := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ < (2 ^ circuitSteps (u ++ v)) ^ circuitOdds u :=
            Nat.pow_lt_pow_left hlt_w (by omega)
        _ = 2 ^ (circuitOdds u * circuitSteps (u ++ v)) := by
            rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (circuitSteps u * circuitOdds (u ++ v)) :=
            Nat.pow_le_pow_right (by norm_num) h1.le
        _ = (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by rw [← pow_mul]
    exact (Nat.pow_lt_pow_iff_left (by omega : circuitOdds (u ++ v) ≠ 0)).mp hpow
  -- Next show `3 ≤ circuitSteps u`: if `circuitSteps u = 2` then `K(u) = 1` and `2*K(v) = S(v)+1`,
  -- contradicting `2^S(v) < 3^K(v)` for `K(v) ≥ 3`.
  have hSu3 : 3 ≤ circuitSteps u := by
    by_contra hlt3
    have hSu2 : circuitSteps u = 2 := by omega
    have hKu1 : circuitOdds u = 1 := by
      have hfl := (sp_flat huv).1
      have hsig := flat_signature_bijection hfl
      omega
    have hSv_eq : circuitSteps v + 1 = 2 * circuitOdds v := by
      rw [hSu2, hKu1] at huni; omega
    have hKv3 : 3 ≤ circuitOdds v := by omega
    have h43 : 2 * 3 ^ circuitOdds v < 4 ^ circuitOdds v := by
      obtain ⟨j, hj⟩ : ∃ j, circuitOdds v = 3 + j := ⟨circuitOdds v - 3, by omega⟩
      rw [hj, pow_add, pow_add]
      have hle : 3 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have hp : 0 < 3 ^ j := by positivity
      have : 2 * 3 ^ 3 < 4 ^ 3 := by norm_num
      nlinarith
    have h2Sv : 2 * 2 ^ circuitSteps v = 4 ^ circuitOdds v := by
      calc 2 * 2 ^ circuitSteps v = 2 ^ (circuitSteps v + 1) := by rw [pow_succ']
        _ = 2 ^ (2 * circuitOdds v) := by rw [hSv_eq]
        _ = 4 ^ circuitOdds v := by rw [pow_mul]; norm_num
    omega
  -- Now `2^S(u) - 3^K(u) > 0` and cannot be `1` mod `8` since `8 ∣ 2^S(u)` and `3^K(u) % 8 ∈ {1, 3}`.
  have hmod8 : (3 ^ circuitOdds u) % 8 = 1 ∨ (3 ^ circuitOdds u) % 8 = 3 := by
    induction circuitOdds u with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ]
      rcases ih with h | h <;> omega
  have h2mod8 : (2 ^ circuitSteps u) % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps u = 3 + s := ⟨circuitSteps u - 3, by omega⟩
    rw [hs, pow_add]; norm_num
  have hne1 : 2 ^ circuitSteps u ≠ 3 ^ circuitOdds u + 1 := by omega
  unfold cutDenZ
  have hlt_uz : (3 : ℤ) ^ circuitOdds u < 2 ^ circuitSteps u := by exact_mod_cast hlt_u
  have hne1z : (2 : ℤ) ^ circuitSteps u ≠ 3 ^ circuitOdds u + 1 := by exact_mod_cast hne1
  omega

/-- **Universal non-vanishing of `redTwo`.** Whenever `1 < cutDenZ u` (in particular on every
straddling pair with `4 ≤ K`), `redTwo u X X' Y Y'` is non-zero regardless of `X, X', Y, Y'`,
because `redTwo ≡ 6 · 2^S(Y) · 3^(K(X)+K(u)-1) (mod D(u))` and `gcd(D(u), 6) = 1`. -/
theorem redTwo_ne_zero {u v : List Circuit} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hDu : 1 < cutDenZ u) (X X' Y Y' : List Circuit) :
    redTwo u X X' Y Y' ≠ 0 := by
  intro h0
  obtain ⟨hKu, hSu, -, -⟩ := sp_counts huv
  have hdvd : cutDenZ u ∣ 6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) := by
    refine ⟨-(8 * ((2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
      3 ^ circuitOdds X * (defectZ Y' - defectZ Y))), ?_⟩
    unfold redTwo at h0
    linarith
  have hdvd' : cutDenZ u ∣ (2 : ℤ) ^ (circuitSteps Y + 1) *
      3 ^ (circuitOdds X + circuitOdds u) := by
    have e : (2 : ℤ) ^ (circuitSteps Y + 1) * 3 ^ (circuitOdds X + circuitOdds u) =
        6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) := by
      have hk : circuitOdds X + circuitOdds u = (circuitOdds X + circuitOdds u - 1) + 1 := by omega
      conv_lhs => rw [hk, pow_succ, pow_succ]
      ring
    rwa [e]
  have hcop := cutDenZ_coprime_smooth' (w := u) (by omega) (by omega)
    (circuitSteps Y + 1) (circuitOdds X + circuitOdds u)
  have h1 : cutDenZ u ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa [one_mul] using hdvd')
  have hle : |cutDenZ u| ≤ 1 := abs_le_of_dvd_ne_zero' h1 one_ne_zero
  rw [abs_of_pos (by omega)] at hle
  omega

/-- Universal non-vanishing of `redA` whenever `1 < cutDenZ u`. -/
theorem redA_ne_zero_of_cutDenZ_u_gt_one {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (hDu : 1 < cutDenZ u) (X X' b : List Circuit) :
    redA u X X' b ≠ 0 := by
  intro h0
  obtain ⟨hKu, hSu, -, -⟩ := sp_counts huv
  have hdvd : cutDenZ u ∣ 6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) *
      3 ^ (circuitOdds u - 1 - circuitOdds b) := by
    refine ⟨-(defectZ X' - defectZ X), ?_⟩
    unfold redA at h0; linarith
  have hdvd' : cutDenZ u ∣ (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3 + 1) *
      3 ^ (circuitOdds u - 1 - circuitOdds b + 1) := by
    have e : (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3 + 1) *
        3 ^ (circuitOdds u - 1 - circuitOdds b + 1) =
        6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) *
          3 ^ (circuitOdds u - 1 - circuitOdds b) := by
      rw [pow_succ, pow_succ]; ring
    rwa [e]
  have hcop := cutDenZ_coprime_smooth' (w := u) (by omega) (by omega)
    (circuitSteps X + circuitSteps b - 3 + 1) (circuitOdds u - 1 - circuitOdds b + 1)
  have h1 : cutDenZ u ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa [one_mul] using hdvd')
  have hle : |cutDenZ u| ≤ 1 := abs_le_of_dvd_ne_zero' h1 one_ne_zero
  rw [abs_of_pos (by omega)] at hle
  omega

/-- Universal non-vanishing of `redC` whenever `1 < cutDenZ u`. -/
theorem redC_ne_zero_of_cutDenZ_u_gt_one {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (hDu : 1 < cutDenZ u) (X X' b : List Circuit) :
    redC u X X' b ≠ 0 := by
  intro h0
  obtain ⟨hKu, hSu, -, -⟩ := sp_counts huv
  have hdvd : cutDenZ u ∣ 6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) := by
    refine ⟨-((3 : ℤ) ^ (circuitOdds b + 1 - circuitOdds u) * (defectZ X' - defectZ X)), ?_⟩
    unfold redC at h0; linarith
  have hdvd' : cutDenZ u ∣ (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3 + 1) * 3 ^ 1 := by
    have e : (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3 + 1) * 3 ^ 1 =
        6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps b - 3) := by
      rw [pow_succ, pow_one]; ring
    rwa [e]
  have hcop := cutDenZ_coprime_smooth' (w := u) (by omega) (by omega)
    (circuitSteps X + circuitSteps b - 3 + 1) 1
  have h1 : cutDenZ u ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa [one_mul] using hdvd')
  have hle : |cutDenZ u| ≤ 1 := abs_le_of_dvd_ne_zero' h1 one_ne_zero
  rw [abs_of_pos (by omega)] at hle
  omega

/-- **Size of the two-window residue `redTwo`.** -/
theorem redTwo_size {u v X X' Y Y' : List Circuit} {BdX BdY : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hBdX : |defectZ X' - defectZ X| ≤ BdX) (hBdY : |defectZ Y' - defectZ Y| ≤ BdY) :
    |redTwo u X X' Y Y'| * 3 ^ circuitOdds v ≤
      (2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
          16 * 2 ^ circuitSteps Y * BdX + 16 * 3 ^ circuitOdds X * BdY) := by
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hDu := christoffel_cutDenZ_u_le huv hsign
  have hsz : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hsign
  have hBdX0 : 0 ≤ BdX := le_trans (abs_nonneg _) hBdX
  have hBdY0 : 0 ≤ BdY := le_trans (abs_nonneg _) hBdY
  have hpow : (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) * 3 ^ circuitOdds v * 3 =
      3 ^ circuitOdds X * 3 ^ circuitOdds (u ++ v) := by
    rw [odds_append, ← pow_add, ← pow_succ, ← pow_add]
    congr 1; omega
  have habs : |redTwo u X X' Y Y'| ≤
      6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) +
        8 * |cutDenZ u| * ((2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY) := by
    unfold redTwo
    have h1 := abs_add_le
      (6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1))
      (8 * cutDenZ u *
        ((2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
          3 ^ circuitOdds X * (defectZ Y' - defectZ Y)))
    have h2 : |8 * cutDenZ u *
        ((2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
          3 ^ circuitOdds X * (defectZ Y' - defectZ Y))| =
        8 * |cutDenZ u| *
          |(2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
            3 ^ circuitOdds X * (defectZ Y' - defectZ Y)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 8)]
    have h3 : |(2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
        3 ^ circuitOdds X * (defectZ Y' - defectZ Y)| ≤
        (2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY := by
      calc _ ≤ |(2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X)| +
            |3 ^ circuitOdds X * (defectZ Y' - defectZ Y)| := abs_add_le _ _
        _ = (2 : ℤ) ^ circuitSteps Y * |defectZ X' - defectZ X| +
            3 ^ circuitOdds X * |defectZ Y' - defectZ Y| := by
          rw [abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ circuitSteps Y),
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds X)]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left hBdX (by positivity))
          (mul_le_mul_of_nonneg_left hBdY (by positivity))
    have h4 : |6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1)| =
        6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) :=
      abs_of_nonneg (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ 8 * |cutDenZ u|)
    linarith
  have hv0 : (0 : ℤ) ≤ 3 ^ circuitOdds v := by positivity
  have hXY0 : (0 : ℤ) ≤ 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X := by positivity
  have hB0 : (0 : ℤ) ≤ 8 * ((2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY) := by
    positivity
  calc |redTwo u X X' Y Y'| * 3 ^ circuitOdds v
      ≤ (6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) +
          8 * |cutDenZ u| * ((2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY)) *
          3 ^ circuitOdds v := mul_le_mul_of_nonneg_right habs hv0
    _ = 2 * (2 : ℤ) ^ circuitSteps Y *
          (3 ^ (circuitOdds X + circuitOdds u - 1) * 3 ^ circuitOdds v * 3) +
        8 * ((2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY) *
          (|cutDenZ u| * 3 ^ circuitOdds v) := by ring
    _ ≤ 2 * (2 : ℤ) ^ circuitSteps Y * (3 ^ circuitOdds X * 2 ^ circuitSteps (u ++ v)) +
        8 * ((2 : ℤ) ^ circuitSteps Y * BdX + 3 ^ circuitOdds X * BdY) *
          (2 * 2 ^ circuitSteps (u ++ v)) := by
        rw [hpow]
        have i1 : (2 : ℤ) * 2 ^ circuitSteps Y * (3 ^ circuitOdds X * 3 ^ circuitOdds (u ++ v)) ≤
            2 * 2 ^ circuitSteps Y * (3 ^ circuitOdds X * 2 ^ circuitSteps (u ++ v)) := by
          have : 3 ^ circuitOdds X * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
              3 ^ circuitOdds X * 2 ^ circuitSteps (u ++ v) :=
            mul_le_mul_of_nonneg_left hsz (by positivity)
          exact mul_le_mul_of_nonneg_left this (by positivity)
        have i2 := mul_le_mul_of_nonneg_left hDu hB0
        linarith
    _ = (2 : ℤ) ^ circuitSteps (u ++ v) *
          (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
            16 * 2 ^ circuitSteps Y * BdX + 16 * 3 ^ circuitOdds X * BdY) := by ring

/-- **Common-divisor cap for two-window rewrites of Christoffel words.** -/
theorem two_window_common_divisor_cap {u v X X' M Y Y' : List Circuit} {g t BdX BdY : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hSX : circuitSteps X' = circuitSteps X) (hKY : circuitOdds Y' = circuitOdds Y)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hDu : 1 < cutDenZ u)
    (hBdX : |defectZ X' - defectZ X| ≤ BdX) (hBdY : |defectZ Y' - defectZ Y| ≤ BdY)
    (ht : t ≠ 0) (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (X' ++ M ++ Y')) :
    |g| * 3 ^ circuitOdds v ≤
      |t| * ((2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
          16 * 2 ^ circuitSteps Y * BdX + 16 * 3 ^ circuitOdds X * BdY)) := by
  have hdvd := two_window_reduced_dvd huv heq hSX hKY hgD hgW
  have hne : t * redTwo u X X' Y Y' ≠ 0 := mul_ne_zero ht (redTwo_ne_zero huv hDu X X' Y Y')
  have hle := abs_le_of_dvd_ne_zero' hdvd hne
  rw [abs_mul] at hle
  have hsz := redTwo_size huv hsign hBdX hBdY
  have hv0 : (0 : ℤ) ≤ 3 ^ circuitOdds v := by positivity
  calc |g| * 3 ^ circuitOdds v
      ≤ |t| * |redTwo u X X' Y Y'| * 3 ^ circuitOdds v := mul_le_mul_of_nonneg_right hle hv0
    _ = |t| * (|redTwo u X X' Y Y'| * 3 ^ circuitOdds v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsz (abs_nonneg t)

/-- **Two-window exclusion by explicit integer size criterion.** -/
theorem two_window_no_cycle_of_size {u v X X' M Y Y' : List Circuit} {x : ℕ} {BdX BdY : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hDu : 1 < cutDenZ u)
    (hBdX : |defectZ X' - defectZ X| ≤ BdX) (hBdY : |defectZ Y' - defectZ Y| ≤ BdY)
    (hsize : (2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
          16 * 2 ^ circuitSteps Y * BdX + 16 * 3 ^ circuitOdds X * BdY) <
      cutDenZ (u ++ v) * 3 ^ circuitOdds v) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  intro hp
  obtain ⟨hne, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  obtain ⟨hdvd, hpos⟩ := cycle_dvd_defectZ' hp hne
  rw [hDe] at hdvd hpos
  have hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hcap := two_window_common_divisor_cap (g := cutDenZ (u ++ v)) (t := 1) huv heq
    hSX hKY hsign hDu hBdX hBdY one_ne_zero dvd_rfl (by rwa [one_mul])
  rw [abs_of_pos hpos, abs_one, one_mul] at hcap
  linarith

/-- **`3n + d` offset bound for two-window rewrites.** -/
theorem two_window_dcycle_offset_bound {u v X X' M Y Y' : List Circuit} {d x : ℕ} {BdX BdY : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) (hDu : 1 < cutDenZ u)
    (hBdX : |defectZ X' - defectZ X| ≤ BdX) (hBdY : |defectZ Y' - defectZ Y| ≤ BdY)
    (hd : 0 < d) (hp : DPath d x (X' ++ M ++ Y') x) :
    cutDenZ (u ++ v) * 3 ^ circuitOdds v ≤
      (d : ℤ) * ((2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
          16 * 2 ^ circuitSteps Y * BdX + 16 * 3 ^ circuitOdds X * BdY)) := by
  obtain ⟨-, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  have hdvd := dcycle_dvd_defectZ' hp
  rw [hDe] at hdvd
  have hpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt
    linarith
  have hcap := two_window_common_divisor_cap (g := cutDenZ (u ++ v)) (t := (d : ℤ)) huv heq
    hSX hKY hlt.le hDu hBdX hBdY (by exact_mod_cast hd.ne') dvd_rfl hdvd
  rwa [abs_of_pos hpos, abs_of_nonneg (Int.natCast_nonneg d)] at hcap

end TwoWindowIdentity

/-! ## Section 2: Sharp Exponential Flat-Window Bounds & Beyond-50% Exclusions -/

section SharpFlatWindows

/-- On every straddling pair (`2^S(v) < 3^K(v)`), `2^S < 2 * 3^K` (pure integer proof via
unimodularity `S * K(v) = K * S(v) + 1`). -/
theorem straddling_pair_two_pow_lt_two_mul_three_pow {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    2 ^ circuitSteps (u ++ v) < 2 * 3 ^ circuitOdds (u ++ v) := by
  obtain ⟨hKu, -, hKv, -⟩ := sp_counts huv
  have huni : circuitSteps (u ++ v) * circuitOdds v =
      circuitOdds (u ++ v) * circuitSteps v + 1 := by
    have h := standardFlatPair_unimodular huv
    rw [odds_append, steps_append, Nat.add_mul, Nat.add_mul, h]; ring
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  have hpow : (2 ^ circuitSteps (u ++ v)) ^ circuitOdds v <
      (2 * 3 ^ circuitOdds (u ++ v)) ^ circuitOdds v := by
    calc (2 ^ circuitSteps (u ++ v)) ^ circuitOdds v
        = 2 ^ (circuitSteps (u ++ v) * circuitOdds v) := by rw [← pow_mul]
      _ = 2 ^ (circuitOdds (u ++ v) * circuitSteps v + 1) := by rw [huni]
      _ = 2 * (2 ^ circuitSteps v) ^ circuitOdds (u ++ v) := by
          rw [pow_succ', Nat.mul_comm (circuitOdds (u ++ v)), pow_mul]
      _ < 2 * (3 ^ circuitOdds v) ^ circuitOdds (u ++ v) :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt_v hKpos.ne') (by norm_num)
      _ = 2 * (3 ^ circuitOdds (u ++ v)) ^ circuitOdds v := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm (circuitOdds v)]
      _ ≤ 2 ^ circuitOdds v * (3 ^ circuitOdds (u ++ v)) ^ circuitOdds v :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ = (2 * 3 ^ circuitOdds (u ++ v)) ^ circuitOdds v := by rw [mul_pow]
  exact (Nat.pow_lt_pow_iff_left (by omega : circuitOdds v ≠ 0)).mp hpow

/-- On any positive-sign Christoffel word with `2^S < 2 * 3^K`, every suffix `Y` satisfies
`2^S(Y) ≤ 2 * 3^K(Y)`. -/
theorem christoffel_suffix_two_pow_le {u v p Y : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (h : u ++ v = p ++ Y)
    (hsign : 3 ^ circuitOdds (u ++ v) ≤ 2 ^ circuitSteps (u ++ v))
    (hup : 2 ^ circuitSteps (u ++ v) ≤ 2 * 3 ^ circuitOdds (u ++ v)) :
    2 ^ circuitSteps Y ≤ 2 * 3 ^ circuitOdds Y := by
  have hsuf := (christoffel_split_pow_le huv h hsign).2
  have hKw : circuitOdds (u ++ v) = circuitOdds p + circuitOdds Y := by rw [h, odds_append]
  have h1 : 2 ^ circuitSteps Y * 3 ^ circuitOdds p ≤
      2 * 3 ^ circuitOdds Y * 3 ^ circuitOdds p := by
    calc 2 ^ circuitSteps Y * 3 ^ circuitOdds p
        ≤ 2 ^ circuitSteps (u ++ v) := hsuf
      _ ≤ 2 * 3 ^ circuitOdds (u ++ v) := hup
      _ = 2 * 3 ^ circuitOdds Y * 3 ^ circuitOdds p := by
          rw [hKw, pow_add]; ring
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

/-- On every straddling pair with `79,335 ≤ K`, the slope satisfies `200 * S ≤ 317 * K`,
equivalently `100 * (2 * S - 3 * K) ≤ 17 * K`. -/
theorem straddling_pair_slope_bound {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK : 79335 ≤ circuitOdds (u ++ v)) :
    200 * circuitSteps (u ++ v) ≤ 317 * circuitOdds (u ++ v) := by
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hupR : (2 : ℝ) ^ circuitSteps (u ++ v) < 2 * (3 : ℝ) ^ circuitOdds (u ++ v) := by
    exact_mod_cast hup
  have hlog : (circuitSteps (u ++ v) : ℝ) * Real.log 2 <
      Real.log 2 + (circuitOdds (u ++ v) : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) hupR
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    exact h
  obtain ⟨h2lo, h2hi, -, h3hi⟩ := log23_enclosure_30'
  have hKR : (79335 : ℝ) ≤ circuitOdds (u ++ v) := by exact_mod_cast hK
  have hSR : (0 : ℝ) ≤ circuitSteps (u ++ v) := Nat.cast_nonneg _
  have h1 : (200 : ℝ) * circuitSteps (u ++ v) * 693147180559945309417232121458 ≤
      (10 : ℝ) ^ 30 * (200 * ((circuitSteps (u ++ v) : ℝ) * Real.log 2)) := by nlinarith
  have h2 : (10 : ℝ) ^ 30 * (200 * (Real.log 2 + (circuitOdds (u ++ v) : ℝ) * Real.log 3)) ≤
      200 * 693147180559945309417232121459 +
        200 * (circuitOdds (u ++ v) : ℝ) * 1098612288668109691395245236923 := by nlinarith
  have h3 : (10 : ℝ) ^ 30 * (200 * ((circuitSteps (u ++ v) : ℝ) * Real.log 2)) <
      (10 : ℝ) ^ 30 * (200 * (Real.log 2 + (circuitOdds (u ++ v) : ℝ) * Real.log 3)) := by
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 30 by positivity]
  have h4 : (200 : ℝ) * circuitSteps (u ++ v) < 317 * circuitOdds (u ++ v) := by nlinarith
  have h5 : 200 * circuitSteps (u ++ v) < 317 * circuitOdds (u ++ v) := by exact_mod_cast h4
  omega

/-- **Sharp exponential flat-defect bound.** On any flat word `X` whose `(1,1)` count satisfies
`100 * α ≤ 17 * K(X) + 200`, we have `4^α · 9^β ≤ 9 · 3^((209 · K(X)) / 200)`. -/
theorem flat_defect_weight_sharp_exp {X : List Circuit} (hX : FlatWord X)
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
  have e9 : 3 ^ ((209 * kx) / 200 + 2) = 9 * 3 ^ ((209 * kx) / 200) := by
    rw [pow_add]; ring
  rwa [e9] at hfin

private theorem prefix_alpha_bound {u v X r : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ r)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) (hK : 79335 ≤ circuitOdds (u ++ v)) :
    100 * countOneOne X ≤ 17 * circuitOdds X + 200 := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hX := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hsig := flat_signature_bijection hX
  have hslope := straddling_pair_slope_bound huv hlt_v hK
  obtain ⟨-, h1⟩ := christoffel_prefix_height huv heq
  unfold kdet at h1
  have hKpos : (0 : ℤ) < circuitOdds (u ++ v) := by
    have : 0 < circuitOdds (u ++ v) := by omega
    exact_mod_cast this
  have hαeq : (countOneOne X : ℤ) = 2 * circuitSteps X - 3 * circuitOdds X := by
    have a1 : (circuitOdds X : ℤ) = countOneOne X + 2 * countTwoOne X := by exact_mod_cast hsig.2.1
    have a2 : (circuitSteps X : ℤ) = 2 * countOneOne X + 3 * countTwoOne X := by
      exact_mod_cast hsig.2.2.1
    linarith
  have hslopeZ : 200 * (circuitSteps (u ++ v) : ℤ) ≤ 317 * circuitOdds (u ++ v) := by
    exact_mod_cast hslope
  have hmul : (100 * (countOneOne X : ℤ)) * circuitOdds (u ++ v) ≤
      (17 * (circuitOdds X : ℤ) + 200) * circuitOdds (u ++ v) := by
    have hX0 : (0 : ℤ) ≤ circuitOdds X := Nat.cast_nonneg _
    nlinarith
  have hle : (100 * (countOneOne X : ℤ)) ≤ 17 * circuitOdds X + 200 :=
    le_of_mul_le_mul_right hmul hKpos
  exact_mod_cast hle

private theorem suffix_alpha_bound {u v p Y : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = p ++ Y)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) (hK : 79335 ≤ circuitOdds (u ++ v)) :
    100 * countOneOne Y ≤ 17 * circuitOdds Y + 200 := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hY := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
  have hsig := flat_signature_bijection hY
  have hslope := straddling_pair_slope_bound huv hlt_v hK
  obtain ⟨h0, -⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0
  have hKw : (circuitOdds (u ++ v) : ℤ) = circuitOdds p + circuitOdds Y := by
    rw [heq, odds_append]; push_cast; rfl
  have hSw : (circuitSteps (u ++ v) : ℤ) = circuitSteps p + circuitSteps Y := by
    rw [heq, steps_append]; push_cast; rfl
  have hYht : (circuitSteps Y : ℤ) * circuitOdds (u ++ v) ≤
      (circuitOdds Y : ℤ) * circuitSteps (u ++ v) := by
    have e : (circuitSteps Y : ℤ) * circuitOdds (u ++ v) -
        (circuitOdds Y : ℤ) * circuitSteps (u ++ v) =
        -((circuitSteps p : ℤ) * circuitOdds (u ++ v) -
          (circuitOdds p : ℤ) * circuitSteps (u ++ v)) := by rw [hKw, hSw]; ring
    linarith
  have hKpos : (0 : ℤ) < circuitOdds (u ++ v) := by
    have : 0 < circuitOdds (u ++ v) := by omega
    exact_mod_cast this
  have hαeq : (countOneOne Y : ℤ) = 2 * circuitSteps Y - 3 * circuitOdds Y := by
    have a1 : (circuitOdds Y : ℤ) = countOneOne Y + 2 * countTwoOne Y := by exact_mod_cast hsig.2.1
    have a2 : (circuitSteps Y : ℤ) = 2 * countOneOne Y + 3 * countTwoOne Y := by
      exact_mod_cast hsig.2.2.1
    linarith
  have hslopeZ : 200 * (circuitSteps (u ++ v) : ℤ) ≤ 317 * circuitOdds (u ++ v) := by
    exact_mod_cast hslope
  have hmul : (100 * (countOneOne Y : ℤ)) * circuitOdds (u ++ v) ≤
      (17 * (circuitOdds Y : ℤ) + 200) * circuitOdds (u ++ v) := by
    have hY0 : (0 : ℤ) ≤ circuitOdds Y := Nat.cast_nonneg _
    nlinarith
  have hle : (100 * (countOneOne Y : ℤ)) ≤ 17 * circuitOdds Y + 200 :=
    le_of_mul_le_mul_right hmul hKpos
  exact_mod_cast hle

private theorem two_pow_le_three_pow_19_12 (a b : ℕ) (h : 12 * a ≤ 19 * b) :
    2 ^ a ≤ 3 ^ b := by
  have h19 : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
  have hpow : (2 ^ a) ^ 19 ≤ (3 ^ b) ^ 19 := by
    calc (2 ^ a) ^ 19 = (2 ^ 19) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (3 ^ 12) ^ a := Nat.pow_le_pow_left h19 a
      _ = 3 ^ (12 * a) := by rw [← pow_mul]
      _ ≤ 3 ^ (19 * b) := Nat.pow_le_pow_right (by norm_num) h
      _ = (3 ^ b) ^ 19 := by rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num : 19 ≠ 0)).mp hpow

private theorem K9_le_three_pow_div9 {K n : ℕ} (h105 : n ≤ 10 ^ 105 → K < 82 * n)
    (hpade : K < n ^ 9) (hK : 79335 ≤ K) :
    K ^ 9 + 1 ≤ 3 ^ (n / 9) ∧ 968 ≤ n := by
  by_cases hmax : n ≤ 10 ^ 105
  · have h82 := h105 hmax
    have hn : 968 ≤ n := by omega
    refine ⟨?_, hn⟩
    have hq : n / 1024 + 1 ≤ 2 ^ (n / 1024) := Nat.lt_two_pow_self
    have hK2 : K < 2 ^ (n / 1024 + 17) := by
      have : K < 2 ^ 17 * (n / 1024 + 1) := by norm_num; omega
      calc K < 2 ^ 17 * (n / 1024 + 1) := this
        _ ≤ 2 ^ 17 * 2 ^ (n / 1024) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 1024 + 17) := by rw [← pow_add, Nat.add_comm]
    have hK9 : K ^ 9 < 2 ^ ((n / 1024 + 17) * 9) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hK2 (by norm_num)
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 1024 + 17) * 9) := hK9
      _ ≤ 3 ^ (n / 9) := two_pow_le_three_pow_19_12 _ _ (by omega)
  · have hbig : 10 ^ 105 < n := by omega
    have hn : 100000 ≤ n := by
      have : (100000 : ℕ) ≤ 10 ^ 105 := by norm_num
      omega
    refine ⟨?_, by omega⟩
    have hq : n / 4096 + 1 ≤ 2 ^ (n / 4096) := Nat.lt_two_pow_self
    have hn2 : n < 2 ^ (n / 4096 + 12) := by
      have : n < 2 ^ 12 * (n / 4096 + 1) := by norm_num; omega
      calc n < 2 ^ 12 * (n / 4096 + 1) := this
        _ ≤ 2 ^ 12 * 2 ^ (n / 4096) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 4096 + 12) := by rw [← pow_add, Nat.add_comm]
    have hn9 : n ^ 9 < 2 ^ ((n / 4096 + 12) * 9) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hn2 (by norm_num)
    have hK9 : K ^ 9 < 2 ^ ((n / 4096 + 12) * 9 * 9) := by
      rw [pow_mul _ _ 9]; exact Nat.pow_lt_pow_left (lt_trans hpade hn9) (by norm_num)
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 4096 + 12) * 9 * 9) := hK9
      _ ≤ 3 ^ (n / 9) := two_pow_le_three_pow_19_12 _ _ (by omega)

private theorem K9_le_three_pow_div500 {K n : ℕ} (h105 : n ≤ 10 ^ 105 → K < 82 * n)
    (hpade : K < n ^ 9) (hn : 100000 ≤ n) :
    K ^ 9 + 1 ≤ 3 ^ (n / 500) := by
  by_cases hmax : n ≤ 10 ^ 105
  · have h82 := h105 hmax
    have hq : n / 65536 + 1 ≤ 2 ^ (n / 65536) := Nat.lt_two_pow_self
    have hK2 : K < 2 ^ (n / 65536 + 23) := by
      have : K < 2 ^ 23 * (n / 65536 + 1) := by norm_num; omega
      calc K < 2 ^ 23 * (n / 65536 + 1) := this
        _ ≤ 2 ^ 23 * 2 ^ (n / 65536) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 65536 + 23) := by rw [← pow_add, Nat.add_comm]
    have hK9 : K ^ 9 < 2 ^ ((n / 65536 + 23) * 9) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hK2 (by norm_num)
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 65536 + 23) * 9) := hK9
      _ ≤ 3 ^ (n / 500) := two_pow_le_three_pow_19_12 _ _ (by omega)
  · have hbig : 10 ^ 105 < n := by omega
    have hq : n / 262144 + 1 ≤ 2 ^ (n / 262144) := Nat.lt_two_pow_self
    have hn2 : n < 2 ^ (n / 262144 + 18) := by
      have : n < 2 ^ 18 * (n / 262144 + 1) := by norm_num; omega
      calc n < 2 ^ 18 * (n / 262144 + 1) := this
        _ ≤ 2 ^ 18 * 2 ^ (n / 262144) := Nat.mul_le_mul_left _ hq
        _ = 2 ^ (n / 262144 + 18) := by rw [← pow_add, Nat.add_comm]
    have hn9 : n ^ 9 < 2 ^ ((n / 262144 + 18) * 9) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hn2 (by norm_num)
    have hK9 : K ^ 9 < 2 ^ ((n / 262144 + 18) * 9 * 9) := by
      rw [pow_mul _ _ 9]; exact Nat.pow_lt_pow_left (lt_trans hpade hn9) (by norm_num)
    have h105 : 10 ^ 105 < n := hbig
    have h1e7 : 10000000 ≤ n := by
      have : (10000000 : ℕ) ≤ 10 ^ 105 := by norm_num
      omega
    calc K ^ 9 + 1 ≤ 2 ^ ((n / 262144 + 18) * 9 * 9) := hK9
      _ ≤ 3 ^ (n / 500) := two_pow_le_three_pow_19_12 _ _ (by omega)

/-- **Tightened gap bounds on straddling pairs**: `2^S ≤ 3^(K(v)/9) · D` for all `K ≥ 79,335`,
and `2^S ≤ 3^(K(v)/500) · D` for all `100,000 ≤ K(v)`. -/
theorem straddling_pair_gap_sharp {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (79335 ≤ circuitOdds (u ++ v) →
      (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 3 ^ (circuitOdds v / 9) * cutDenZ (u ++ v) ∧
        968 ≤ circuitOdds v ∧ 0 < cutDenZ (u ++ v)) ∧
    (100000 ≤ circuitOdds v →
      (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 3 ^ (circuitOdds v / 500) * cutDenZ (u ++ v) ∧
        0 < cutDenZ (u ++ v)) := by
  obtain ⟨h105, hpade⟩ := straddling_pair_balance huv hlt_w hlt_v
  have hpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
    linarith
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  constructor
  · intro hK
    obtain ⟨h9, hn⟩ := K9_le_three_pow_div9 h105 hpade hK
    have hgap := pos_sign_gap_bound (by omega : 2 ≤ circuitOdds (u ++ v)) hlt_w
    have h9z : ((circuitOdds (u ++ v) : ℤ)) ^ 9 + 1 ≤ 3 ^ (circuitOdds v / 9) := by exact_mod_cast h9
    exact ⟨le_trans hgap (mul_le_mul_of_nonneg_right h9z hpos.le), hn, hpos⟩
  · intro hn
    have h9 := K9_le_three_pow_div500 h105 hpade hn
    have hgap := pos_sign_gap_bound (by omega : 2 ≤ circuitOdds (u ++ v)) hlt_w
    have h9z : ((circuitOdds (u ++ v) : ℤ)) ^ 9 + 1 ≤ 3 ^ (circuitOdds v / 500) := by
      exact_mod_cast h9
    exact ⟨le_trans hgap (mul_le_mul_of_nonneg_right h9z hpos.le), hpos⟩

private theorem two_window_below_floor_no_cycle {u v X X' M Y Y' : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hKs : circuitOdds (u ++ v) ≤ 79334) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  intro hp
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXMY := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hXM := Collatz.Wave15D.flat_append_iff.mp hXMY.1
  have hfw : FlatWord (X' ++ M ++ Y') :=
    Collatz.Wave15D.flat_append_iff.mpr ⟨Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXM.2⟩, hY'⟩
  have hsigX := flat_signature_bijection hXM.1
  have hsigX' := flat_signature_bijection hX'
  have hsigY := flat_signature_bijection hXMY.2
  have hsigY' := flat_signature_bijection hY'
  have hb1 : 1 ≤ countTwoOne (X' ++ M ++ Y') := by
    have h1 := sp_twoOne huv
    have h2 : countTwoOne (u ++ v) = countTwoOne u + countTwoOne v :=
      Collatz.Wave15D.countTwoOne_append u v
    have h3 : countTwoOne (u ++ v) = countTwoOne X + countTwoOne M + countTwoOne Y := by
      rw [heq, Collatz.Wave15D.countTwoOne_append, Collatz.Wave15D.countTwoOne_append]
    rw [Collatz.Wave15D.countTwoOne_append, Collatz.Wave15D.countTwoOne_append]
    omega
  obtain ⟨hne, -, hKe, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  have hlt := closed_path_sign hp hne
  have hcyc := cycle_defect hp hne
  exact (flat_word_not_dvd_defectZ_le_79334 hfw hb1 hlt (by omega)).1 ⟨_, hcyc.symm⟩

private theorem two_window_sharp_core {u v X X' M Y Y' : List Circuit} {x e : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ M ++ Y) (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hKbig : 79335 ≤ circuitOdds (u ++ v))
    (hgap : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) →
      (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 3 ^ e * cutDenZ (u ++ v))
    (hexp : circuitOdds X + circuitOdds Y +
      (9 * max (circuitOdds X) (circuitOdds Y)) / 200 + e + 8 ≤ circuitOdds v) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  intro hp
  obtain ⟨hne, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  obtain ⟨-, hpos⟩ := cycle_dvd_defectZ' hp hne
  rw [hDe] at hpos
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hDu := straddling_pair_cutDenZ_u_gt_one huv hlt_w hlt_v (by omega)
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXMY := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hXM := Collatz.Wave15D.flat_append_iff.mp hXMY.1
  have hαX := prefix_alpha_bound huv (show u ++ v = X ++ (M ++ Y) by rw [heq, List.append_assoc])
    hlt_v hKbig
  have hαY := suffix_alpha_bound huv heq hlt_v hKbig
  have hWX := flat_defect_weight_sharp_exp hXM.1 hαX
  have hWY := flat_defect_weight_sharp_exp hXMY.2 hαY
  have hBdX : |defectZ X' - defectZ X| ≤ 54 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200) := by
    have h1 := flat_window_defect_diff_le hXM.1 hX' hKX hSX
    have h2 : (4 : ℤ) ^ countOneOne X * 9 ^ countTwoOne X ≤
        9 * (3 : ℤ) ^ ((209 * circuitOdds X) / 200) := by exact_mod_cast hWX
    linarith
  have hBdY : |defectZ Y' - defectZ Y| ≤ 54 * (3 : ℤ) ^ ((209 * circuitOdds Y) / 200) := by
    have h1 := flat_window_defect_diff_le hXMY.2 hY' hKY hSY
    have h2 : (4 : ℤ) ^ countOneOne Y * 9 ^ countTwoOne Y ≤
        9 * (3 : ℤ) ^ ((209 * circuitOdds Y) / 200) := by exact_mod_cast hWY
    linarith
  have h2SY : (2 : ℤ) ^ circuitSteps Y ≤ 2 * (3 : ℤ) ^ circuitOdds Y := by
    exact_mod_cast christoffel_suffix_two_pow_le huv heq hlt_w.le hup.le
  set E := circuitOdds X + circuitOdds Y + (9 * max (circuitOdds X) (circuitOdds Y)) / 200 with hE
  have hE1 : circuitOdds X + circuitOdds Y ≤ E := by omega
  have hE2 : circuitOdds Y + (209 * circuitOdds X) / 200 ≤ E := by
    have : circuitOdds X ≤ max (circuitOdds X) (circuitOdds Y) := le_max_left _ _
    omega
  have hE3 : circuitOdds X + (209 * circuitOdds Y) / 200 ≤ E := by
    have : circuitOdds Y ≤ max (circuitOdds X) (circuitOdds Y) := le_max_right _ _
    omega
  have hp1 : (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) ≤ 3 ^ E :=
    pow_le_pow_right₀ (by norm_num) hE1
  have hp2 : (3 : ℤ) ^ (circuitOdds Y + (209 * circuitOdds X) / 200) ≤ 3 ^ E :=
    pow_le_pow_right₀ (by norm_num) hE2
  have hp3 : (3 : ℤ) ^ (circuitOdds X + (209 * circuitOdds Y) / 200) ≤ 3 ^ E :=
    pow_le_pow_right₀ (by norm_num) hE3
  have hterm : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X +
      16 * (2 : ℤ) ^ circuitSteps Y * (54 * 3 ^ ((209 * circuitOdds X) / 200)) +
      16 * (3 : ℤ) ^ circuitOdds X * (54 * 3 ^ ((209 * circuitOdds Y) / 200)) <
      (3 : ℤ) ^ (E + 8) := by
    have t1 : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X ≤ 4 * 3 ^ E := by
      calc 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X
          ≤ 2 * (2 * (3 : ℤ) ^ circuitOdds Y) * 3 ^ circuitOdds X := by
            have := mul_le_mul_of_nonneg_right h2SY (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds X)
            linarith
        _ = 4 * (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) := by rw [pow_add]; ring
        _ ≤ 4 * 3 ^ E := by linarith
    have t2 : 16 * (2 : ℤ) ^ circuitSteps Y * (54 * 3 ^ ((209 * circuitOdds X) / 200)) ≤
        1728 * 3 ^ E := by
      calc 16 * (2 : ℤ) ^ circuitSteps Y * (54 * 3 ^ ((209 * circuitOdds X) / 200))
          ≤ 16 * (2 * (3 : ℤ) ^ circuitOdds Y) * (54 * 3 ^ ((209 * circuitOdds X) / 200)) := by
            have := mul_le_mul_of_nonneg_right h2SY
              (by positivity : (0 : ℤ) ≤ 54 * 3 ^ ((209 * circuitOdds X) / 200))
            linarith
        _ = 1728 * (3 : ℤ) ^ (circuitOdds Y + (209 * circuitOdds X) / 200) := by rw [pow_add]; ring
        _ ≤ 1728 * 3 ^ E := by linarith
    have t3 : 16 * (3 : ℤ) ^ circuitOdds X * (54 * 3 ^ ((209 * circuitOdds Y) / 200)) ≤
        864 * 3 ^ E := by
      calc 16 * (3 : ℤ) ^ circuitOdds X * (54 * 3 ^ ((209 * circuitOdds Y) / 200))
          = 864 * (3 : ℤ) ^ (circuitOdds X + (209 * circuitOdds Y) / 200) := by rw [pow_add]; ring
        _ ≤ 864 * 3 ^ E := by linarith
    have hEpos : (0 : ℤ) < 3 ^ E := by positivity
    have e8 : (3 : ℤ) ^ (E + 8) = 6561 * 3 ^ E := by rw [pow_add]; ring
    rw [e8]; linarith
  refine two_window_no_cycle_of_size huv heq hKX hSX hKY hSY hDu hBdX hBdY ?_ hp
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hgp := hgap hlt_w
  calc (2 : ℤ) ^ circuitSteps (u ++ v) *
        (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
          16 * 2 ^ circuitSteps Y * (54 * 3 ^ ((209 * circuitOdds X) / 200)) +
          16 * 3 ^ circuitOdds X * (54 * 3 ^ ((209 * circuitOdds Y) / 200)))
      < (2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ (E + 8) := mul_lt_mul_of_pos_left hterm h2S
    _ ≤ (3 ^ e * cutDenZ (u ++ v)) * 3 ^ (E + 8) :=
        mul_le_mul_of_nonneg_right hgp (by positivity)
    _ = cutDenZ (u ++ v) * 3 ^ (E + e + 8) := by
        rw [show E + e + 8 = e + (E + 8) by omega, pow_add]; ring
    _ ≤ cutDenZ (u ++ v) * 3 ^ circuitOdds v :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hpos.le

/-- **Flagship 1 — Unconditional All-`K` Two-Window Exclusion (`83.33%` of `K(v)`).**
For EVERY straddling Christoffel pair `(u, v)` (no `K` threshold), rewriting BOTH a prefix
window `X` and a suffix window `Y` into arbitrary flat words `X'`, `Y'` of the same signatures
with `6 * (K(X) + K(Y)) ≤ 5 * K(v)` never carries a Collatz cycle. -/
theorem christoffel_two_window_no_cycle {u v X X' M Y Y' : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ M ++ Y) (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hwin : 6 * (circuitOdds X + circuitOdds Y) ≤ 5 * circuitOdds v) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  by_cases hKs : circuitOdds (u ++ v) ≤ 79334
  · exact two_window_below_floor_no_cycle huv heq hX' hY' hKX hSX hKY hSY hKs
  · intro hp
    obtain ⟨hne, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
    obtain ⟨-, hpos⟩ := cycle_dvd_defectZ' hp hne
    rw [hDe] at hpos
    have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
        unfold cutDenZ at hpos; linarith
      exact_mod_cast this
    obtain ⟨hgap, hn, -⟩ := (straddling_pair_gap_sharp huv hlt_w hlt_v).1 (by omega)
    have hmax : max (circuitOdds X) (circuitOdds Y) ≤ circuitOdds X + circuitOdds Y := by omega
    exact two_window_sharp_core (e := circuitOdds v / 9) huv hlt_v heq hX' hY'
      hKX hSX hKY hSY (by omega) (fun _ => hgap) (by omega) hp

/-- **Flagship 2 — Sharp Single Prefix Window Exclusion (`95.24%` of `K(v)` for `100,000 ≤ K(v)`).**
Exceeds `50%` of all odd steps already at `q_13` (`55.6%`) and `q_19` (`54.1%`), and reaches
`89.5%` at `q_21` and `93.6%` at `q_15`. -/
theorem christoffel_95pct_window_no_cycle {u v X X' b : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ b) (hX' : FlatWord X')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKv : 100000 ≤ circuitOdds v)
    (hwin : 21 * circuitOdds X ≤ 20 * circuitOdds v) :
    ¬ CircuitPath x (X' ++ b) x := by
  have heq' : u ++ v = X ++ b ++ [] := by rw [List.append_nil]; exact heq
  have hY' : FlatWord ([] : List Circuit) := fun _ hc => by simp at hc
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  intro hp
  have hp' : CircuitPath x (X' ++ b ++ []) x := by simpa using hp
  exact two_window_sharp_core (e := circuitOdds v / 500) huv hlt_v heq' hX' hY'
    hKX hSX rfl rfl (by omega)
    (fun hlt_w => ((straddling_pair_gap_sharp huv hlt_w hlt_v).2 hKv).1)
    (by
      have h0 : circuitOdds ([] : List Circuit) = 0 := rfl
      rw [h0]; omega) hp'

/-- **Flagship 3 — Sharp Balanced Two-Window Exclusion (`97.56%` of `K(v)` for `100,000 ≤ K(v)`).**
Splitting the rearranged budget across both a prefix window `X` and a suffix window `Y` cuts the
extremal `(4/3)^α` exponent in half, reaching `56.9%` at `q_13`, `55.4%` at `q_19`, `91.7%` at
`q_21`, and `95.8%` at `q_15`. -/
theorem christoffel_sharp_two_window_no_cycle {u v X X' M Y Y' : List Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ M ++ Y) (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hKv : 100000 ≤ circuitOdds v)
    (hwinX : 41 * circuitOdds X ≤ 20 * circuitOdds v)
    (hwinY : 41 * circuitOdds Y ≤ 20 * circuitOdds v) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  exact two_window_sharp_core (e := circuitOdds v / 500) huv hlt_v heq hX' hY'
    hKX hSX hKY hSY (by omega)
    (fun hlt_w => ((straddling_pair_gap_sharp huv hlt_w hlt_v).2 hKv).1)
    (by
      have hmax : 41 * max (circuitOdds X) (circuitOdds Y) ≤ 20 * circuitOdds v := by
        rcases le_total (circuitOdds X) (circuitOdds Y) with h | h
        · rw [max_eq_right h]; exact hwinY
        · rw [max_eq_left h]; exact hwinX
      omega)

end SharpFlatWindows

/-! ## Section 3: Bounded-Discrepancy (`L^∞`) Rearrangements and Global Two-Swap Exclusion -/

section BoundedDiscrepancyAndTwoSwap

/-- Upper mechanical prefix discrepancy bound relative to slope `S / K`: every prefix `p` of `w`
satisfies `S(p) · K ≤ K(p) · S + B · K`. -/
def PrefixDiscrepancyLe (K S B : ℕ) (w : List Circuit) : Prop :=
  ∀ p r, w = p ++ r → circuitSteps p * K ≤ circuitOdds p * S + B * K

private def flatDefectWeightAcc (p : List Circuit) : List Circuit → ℕ
  | [] => 0
  | c :: rest =>
      (if c = ⟨2, 1⟩ then 2 ^ circuitSteps p * 3 ^ circuitOdds rest else 0) +
        flatDefectWeightAcc (p ++ [c]) rest

private theorem flatDefectWeightAcc_eq {p r : List Circuit} (hr : FlatWord r) :
    flatDefectWeightAcc p r = 2 ^ circuitSteps p * flatDefectWeight r := by
  induction r generalizing p with
  | nil => simp [flatDefectWeightAcc, flatDefectWeight]
  | cons c rest ih =>
    have hrest : FlatWord rest := fun c' hc' => hr c' (by simp [hc'])
    rcases hr c (by simp) with rfl | rfl
    · have hne : (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ := by decide
      simp only [flatDefectWeightAcc, hne, ↓reduceIte, zero_add, flatDefectWeight]
      rw [ih hrest, steps_append]
      have hs : circuitSteps [(⟨1, 1⟩ : Circuit)] = 2 := rfl
      rw [hs, pow_add]; ring
    · simp only [flatDefectWeightAcc, ↓reduceIte, flatDefectWeight]
      rw [ih hrest, steps_append]
      have hs : circuitSteps [(⟨2, 1⟩ : Circuit)] = 3 := rfl
      rw [hs, pow_add]; ring

private theorem discrepancy_term_le {K S B sp kp kx : ℕ} (hK : 0 < K)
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

private theorem flatDefectWeightAcc_le_of_disc {K S B : ℕ} (hK : 0 < K)
    (hup : 2 ^ S ≤ 2 * 3 ^ K) :
    ∀ p r : List Circuit, FlatWord r → circuitOdds (p ++ r) ≤ K →
      (∀ q s, p ++ r = q ++ s → circuitSteps q * K ≤ circuitOdds q * S + B * K) →
      9 * flatDefectWeightAcc p r ≤
        countTwoOne r * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ r) := by
  intro p r
  induction r generalizing p with
  | nil => simp [flatDefectWeightAcc, countTwoOne]
  | cons c rest ih =>
    intro hr hle hdisc
    have hrest : FlatWord rest := fun c' hc' => hr c' (by simp [hc'])
    have heq : p ++ (c :: rest) = (p ++ [c]) ++ rest := by simp
    have hih := ih (p ++ [c]) hrest (by rw [← heq]; exact hle) (by rw [← heq]; exact hdisc)
    rw [← heq] at hih
    rcases hr c (by simp) with rfl | rfl
    · have hne : (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ := by decide
      have hc2 : countTwoOne ((⟨1, 1⟩ : Circuit) :: rest) = countTwoOne rest := by
        simp [countTwoOne]
      simp only [flatDefectWeightAcc, hne, ↓reduceIte, zero_add, hc2]
      exact hih
    · have hc2 : countTwoOne ((⟨2, 1⟩ : Circuit) :: rest) = countTwoOne rest + 1 := by
        simp [countTwoOne]
      simp only [flatDefectWeightAcc, ↓reduceIte, hc2]
      have hkp : circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) =
          circuitOdds p + 2 + circuitOdds rest := by
        rw [odds_append, show ((⟨2, 1⟩ : Circuit) :: rest) = [⟨2, 1⟩] ++ rest from rfl,
          odds_append]
        have : circuitOdds [(⟨2, 1⟩ : Circuit)] = 2 := rfl
        omega
      have hterm := discrepancy_term_le hK hup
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
          countTwoOne rest * 2 ^ (B + 1) *
            3 ^ circuitOdds (p ++ (⟨2, 1⟩ : Circuit) :: rest) := by ring
      rw [hadd]
      linarith

/-- **Bounded-discrepancy defect bound.** For any flat word `X'` with `K(X') ≤ K` and upper
prefix discrepancy `≤ B`, the exponential `(4/3)^α` blowup vanishes completely:
`9 · flatDefectWeight X' ≤ countTwoOne X' · 2^(B + 1) · 3^K(X')`. -/
theorem bounded_discrepancy_flatDefectWeight_le {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hX' : FlatWord X')
    (hle : circuitOdds X' ≤ K) (hdisc : PrefixDiscrepancyLe K S B X') :
    9 * flatDefectWeight X' ≤ countTwoOne X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
  have h := flatDefectWeightAcc_le_of_disc hK hup [] X' hX' hle hdisc
  rw [flatDefectWeightAcc_eq hX'] at h
  simpa [circuitSteps] using h

private theorem christoffel_subword_disc_one {u v a X b : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b) :
    PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) 1 X := by
  intro p r hpr
  have h1 := (christoffel_prefix_height huv
    (show u ++ v = (a ++ p) ++ (r ++ b) by rw [heq, hpr]; simp [List.append_assoc])).2
  have h2 := (christoffel_prefix_height huv
    (show u ++ v = a ++ (X ++ b) by rw [heq, List.append_assoc])).1
  unfold kdet at h1 h2
  rw [steps_append a p, odds_append a p] at h1
  push_cast at h1 h2
  have hz : ((circuitSteps p * circuitOdds (u ++ v) : ℕ) : ℤ) ≤
      ((circuitOdds p * circuitSteps (u ++ v) + 1 * circuitOdds (u ++ v) : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hz

private theorem bounded_disc_diff_le {u v a X X' b : List Circuit} {B : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = a ++ X ++ b)
    (hup : 2 ^ circuitSteps (u ++ v) ≤ 2 * 3 ^ circuitOdds (u ++ v))
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hB : 1 ≤ B) (hdisc' : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B X') :
    |defectZ X' - defectZ X| ≤
      (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hX : FlatWord X :=
    (Collatz.Wave15D.flat_append_iff.mp (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1).2
  have hleX : circuitOdds X ≤ circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append]; omega
  have hdiscX : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B X := by
    intro p r hpr
    have h1 := christoffel_subword_disc_one huv heq p r hpr
    have : 1 * circuitOdds (u ++ v) ≤ B * circuitOdds (u ++ v) := Nat.mul_le_mul_right _ hB
    omega
  have bX := bounded_discrepancy_flatDefectWeight_le hKpos hup hX hleX hdiscX
  have bX' := bounded_discrepancy_flatDefectWeight_le hKpos hup hX' (by omega) hdisc'
  rw [hKX] at bX'
  have hcX : countTwoOne X ≤ circuitOdds X := by
    have := (flat_signature_bijection hX).2.1; omega
  have hcX' : countTwoOne X' ≤ circuitOdds X := by
    have := (flat_signature_bijection hX').2.1; omega
  have fX : 6 * flatDefectWeight X ≤ circuitOdds X * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X * 2 ^ (B + 1) * 3 ^ circuitOdds X ≤
        circuitOdds X * 2 ^ (B + 1) * 3 ^ circuitOdds X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcX)
    omega
  have fX' : 6 * flatDefectWeight X' ≤ circuitOdds X * 2 ^ (B + 1) * 3 ^ circuitOdds X := by
    have h1 : countTwoOne X' * 2 ^ (B + 1) * 3 ^ circuitOdds X ≤
        circuitOdds X * 2 ^ (B + 1) * 3 ^ circuitOdds X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcX')
    omega
  have zX : (6 * flatDefectWeight X : ℤ) ≤
      (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by exact_mod_cast fX
  have zX' : (6 * flatDefectWeight X' : ℤ) ≤
      (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by exact_mod_cast fX'
  have hdefX : defectZ X = 6 * (flatDefectWeight X : ℤ) := flat_defect_pos_sum hX
  have hdefX' : defectZ X' = 6 * (flatDefectWeight X' : ℤ) := flat_defect_pos_sum hX'
  rw [hdefX, hdefX', abs_sub_le_iff]
  constructor <;> nlinarith [Int.natCast_nonneg (flatDefectWeight X),
    Int.natCast_nonneg (flatDefectWeight X')]

/-- **Flagship 4 — Bounded-Discrepancy Two-Window Exclusion (explicit size criterion).**
For any straddling pair `(u, v)` with `4 ≤ K` and any `1 ≤ B`, rewriting `X` and `Y` into
`B`-bounded-discrepancy flat words `X'`, `Y'` carries no Collatz cycle whenever
`2^S · (4 + 32 · (K(X) + K(Y)) · 2^(B + 1)) · 3^(K(X) + K(Y)) < D · 3^K(v)`. -/
theorem christoffel_bounded_discrepancy_no_cycle {u v X X' M Y Y' : List Circuit} {x B : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ M ++ Y) (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hK4 : 4 ≤ circuitOdds (u ++ v)) (hB : 1 ≤ B)
    (hdiscX : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B X')
    (hdiscY : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B Y')
    (hsize : (2 : ℤ) ^ circuitSteps (u ++ v) *
        (4 + 32 * ((circuitOdds X : ℤ) + circuitOdds Y) * 2 ^ (B + 1)) *
          3 ^ (circuitOdds X + circuitOdds Y) <
      cutDenZ (u ++ v) * 3 ^ circuitOdds v) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  intro hp
  obtain ⟨hne, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  obtain ⟨-, hpos⟩ := cycle_dvd_defectZ' hp hne
  rw [hDe] at hpos
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hDu := straddling_pair_cutDenZ_u_gt_one huv hlt_w hlt_v hK4
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hBdX := bounded_disc_diff_le (a := []) huv (by simpa [List.append_assoc] using heq)
    hup.le hX' hKX hB hdiscX
  have hBdY := bounded_disc_diff_le (a := X ++ M) (b := []) huv
    (by simpa [List.append_assoc] using heq) hup.le hY' hKY hB hdiscY
  have h2SY : (2 : ℤ) ^ circuitSteps Y ≤ 2 * (3 : ℤ) ^ circuitOdds Y := by
    exact_mod_cast christoffel_suffix_two_pow_le huv heq hlt_w.le hup.le
  refine two_window_no_cycle_of_size huv heq hKX hSX hKY hSY hDu hBdX hBdY ?_ hp
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hinner : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X +
      16 * (2 : ℤ) ^ circuitSteps Y * ((circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X) +
      16 * (3 : ℤ) ^ circuitOdds X * ((circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds Y) ≤
      (4 + 32 * ((circuitOdds X : ℤ) + circuitOdds Y) * 2 ^ (B + 1)) *
        3 ^ (circuitOdds X + circuitOdds Y) := by
    have t1 : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X ≤
        4 * 3 ^ (circuitOdds X + circuitOdds Y) := by
      calc 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X
          ≤ 2 * (2 * (3 : ℤ) ^ circuitOdds Y) * 3 ^ circuitOdds X := by
            have := mul_le_mul_of_nonneg_right h2SY (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds X)
            linarith
        _ = 4 * 3 ^ (circuitOdds X + circuitOdds Y) := by rw [pow_add]; ring
    have t2 : 16 * (2 : ℤ) ^ circuitSteps Y *
        ((circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X) ≤
        32 * (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ (circuitOdds X + circuitOdds Y) := by
      have hposX : (0 : ℤ) ≤ (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X := by positivity
      calc 16 * (2 : ℤ) ^ circuitSteps Y *
            ((circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X)
          ≤ 16 * (2 * (3 : ℤ) ^ circuitOdds Y) *
            ((circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds X) := by
            have := mul_le_mul_of_nonneg_right h2SY hposX; linarith
        _ = 32 * (circuitOdds X : ℤ) * 2 ^ (B + 1) * 3 ^ (circuitOdds X + circuitOdds Y) := by
            rw [pow_add]; ring
    have t3 : 16 * (3 : ℤ) ^ circuitOdds X *
        ((circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds Y) ≤
        32 * (circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ (circuitOdds X + circuitOdds Y) := by
      have e : 16 * (3 : ℤ) ^ circuitOdds X *
          ((circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ circuitOdds Y) =
          16 * (circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ (circuitOdds X + circuitOdds Y) := by
        rw [pow_add]; ring
      rw [e]
      have : (0 : ℤ) ≤ (circuitOdds Y : ℤ) * 2 ^ (B + 1) * 3 ^ (circuitOdds X + circuitOdds Y) := by
        positivity
      linarith
    linarith
  have := mul_le_mul_of_nonneg_left hinner h2S.le
  linarith

/-- **Bounded-discrepancy exclusion via Padé gap (`K(X) + K(Y) ≤ K(v) - Δ_log`).**
Quantifies the exact `B` vs rearranged fraction tradeoff: any `B`-bounded-discrepancy
two-window rewrite with `(K^9 + 1) · (4 + 32 · K · 2^(B + 1)) < 3^(K(v) - (K(X) + K(Y)))`
carries no Collatz cycle. -/
theorem christoffel_bounded_discrepancy_of_gap {u v X X' M Y Y' : List Circuit} {x B : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = X ++ M ++ Y) (hX' : FlatWord X') (hY' : FlatWord Y')
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKY : circuitOdds Y' = circuitOdds Y) (hSY : circuitSteps Y' = circuitSteps Y)
    (hK4 : 4 ≤ circuitOdds (u ++ v)) (hB : 1 ≤ B)
    (hdiscX : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B X')
    (hdiscY : PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B Y')
    (hle : circuitOdds X + circuitOdds Y ≤ circuitOdds v)
    (hgap : (circuitOdds (u ++ v) ^ 9 + 1) * (4 + 32 * circuitOdds (u ++ v) * 2 ^ (B + 1)) <
      3 ^ (circuitOdds v - (circuitOdds X + circuitOdds Y))) :
    ¬ CircuitPath x (X' ++ M ++ Y') x := by
  intro hp
  obtain ⟨hne, hDe, -, -⟩ := two_window_word_facts huv heq hKX hSX hKY hSY
  obtain ⟨-, hpos⟩ := cycle_dvd_defectZ' hp hne
  rw [hDe] at hpos
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hpade := pos_sign_gap_bound (by omega : 2 ≤ circuitOdds (u ++ v)) hlt_w
  have hXYle : circuitOdds X + circuitOdds Y ≤ circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append]; omega
  have hgapZ : (((circuitOdds (u ++ v) : ℤ)) ^ 9 + 1) *
      (4 + 32 * (circuitOdds (u ++ v) : ℤ) * 2 ^ (B + 1)) <
      3 ^ (circuitOdds v - (circuitOdds X + circuitOdds Y)) := by exact_mod_cast hgap
  refine christoffel_bounded_discrepancy_no_cycle huv hlt_v heq hX' hY'
    hKX hSX hKY hSY hK4 hB hdiscX hdiscY ?_ hp
  have hcoef : (4 + 32 * ((circuitOdds X : ℤ) + circuitOdds Y) * 2 ^ (B + 1)) ≤
      4 + 32 * (circuitOdds (u ++ v) : ℤ) * 2 ^ (B + 1) := by
    have : (circuitOdds X : ℤ) + circuitOdds Y ≤ circuitOdds (u ++ v) := by exact_mod_cast hXYle
    nlinarith [show (0 : ℤ) < 2 ^ (B + 1) by positivity]
  have h3XY : (0 : ℤ) < 3 ^ (circuitOdds X + circuitOdds Y) := by positivity
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hpow : (3 : ℤ) ^ (circuitOdds v - (circuitOdds X + circuitOdds Y)) *
      3 ^ (circuitOdds X + circuitOdds Y) = 3 ^ circuitOdds v := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc (2 : ℤ) ^ circuitSteps (u ++ v) *
        (4 + 32 * ((circuitOdds X : ℤ) + circuitOdds Y) * 2 ^ (B + 1)) *
          3 ^ (circuitOdds X + circuitOdds Y)
      ≤ (2 : ℤ) ^ circuitSteps (u ++ v) *
        (4 + 32 * (circuitOdds (u ++ v) : ℤ) * 2 ^ (B + 1)) *
          3 ^ (circuitOdds X + circuitOdds Y) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef h2S.le) h3XY.le
    _ ≤ (((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v)) *
        (4 + 32 * (circuitOdds (u ++ v) : ℤ) * 2 ^ (B + 1)) *
          3 ^ (circuitOdds X + circuitOdds Y) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpade (by positivity)) h3XY.le
    _ = (((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) *
          (4 + 32 * (circuitOdds (u ++ v) : ℤ) * 2 ^ (B + 1))) *
        (cutDenZ (u ++ v) * 3 ^ (circuitOdds X + circuitOdds Y)) := by ring
    _ < 3 ^ (circuitOdds v - (circuitOdds X + circuitOdds Y)) *
        (cutDenZ (u ++ v) * 3 ^ (circuitOdds X + circuitOdds Y)) :=
        mul_lt_mul_of_pos_right hgapZ (mul_pos hpos h3XY)
    _ = cutDenZ (u ++ v) *
        (3 ^ (circuitOdds v - (circuitOdds X + circuitOdds Y)) *
          3 ^ (circuitOdds X + circuitOdds Y)) := by ring
    _ = cutDenZ (u ++ v) * 3 ^ circuitOdds v := by rw [hpow]

private theorem swap_facts' {c₁ c₂ : Circuit}
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    circuitOdds [c₂, c₁] = 3 ∧ circuitSteps [c₂, c₁] = 5 ∧
    circuitOdds [c₁, c₂] = 3 ∧ circuitSteps [c₁, c₂] = 5 ∧
    |defectZ [c₂, c₁] - defectZ [c₁, c₂]| ≤ 6 := by
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Flagship 5 — Global Arbitrary Two-Swap Exclusion (any two disjoint positions).**
Resolves Wave 20B's open problem on two distant swaps whenever `K(v) - K(u) ≥ 3·L + 6` and
`2000 · 2^S < D · 3^L` (which holds across `q_13`, `q_15`, `q_19`, `q_21` and every balanced
straddling pair with `K(u) < K(v)`). -/
theorem christoffel_two_swap_no_cycle {u v p q r : List Circuit} {c₁ c₂ d₁ d₂ : Circuit}
    {x L : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (heq : u ++ v = p ++ [c₁, c₂] ++ q ++ [d₁, d₂] ++ r)
    (hswap1 : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hswap2 : (d₁ = ⟨1, 1⟩ ∧ d₂ = ⟨2, 1⟩) ∨ (d₁ = ⟨2, 1⟩ ∧ d₂ = ⟨1, 1⟩))
    (hK4 : 4 ≤ circuitOdds (u ++ v))
    (hL : 2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ L)
    (hbal : circuitOdds u + 3 * L + 6 ≤ circuitOdds v) :
    ¬ CircuitPath x (p ++ [c₂, c₁] ++ q ++ [d₂, d₁] ++ r) x := by
  intro hp
  obtain ⟨hK1', hS1', hK1, hS1, hΔ1⟩ := swap_facts' hswap1
  obtain ⟨hK2', hS2', hK2, hS2, hΔ2⟩ := swap_facts' hswap2
  have h2S : (0 : ℤ) < 2 ^ circuitSteps (u ++ v) := by positivity
  have hpos : 0 < cutDenZ (u ++ v) := by
    by_contra hneg
    have : cutDenZ (u ++ v) * 3 ^ L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
      unfold cutDenZ at hpos; linarith
    exact_mod_cast this
  have hDu := straddling_pair_cutDenZ_u_gt_one huv hlt_w hlt_v hK4
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hKw : circuitOdds (u ++ v) = circuitOdds p + 3 + circuitOdds q + 3 + circuitOdds r := by
    rw [heq, odds_append, odds_append, odds_append, odds_append, hK1, hK2]
  have hKw' : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hmono : ∀ e, L ≤ e → 2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ e := by
    intro e he
    exact lt_of_lt_of_le hL (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) hpos.le)
  -- Prefix/suffix powers against `3^K`
  have h2Sp : (2 : ℤ) ^ circuitSteps p ≤ 4 * (3 : ℤ) ^ circuitOdds p := by
    have h1 := (christoffel_split_pow_le huv
      (show u ++ v = p ++ ([c₁, c₂] ++ q ++ [d₁, d₂] ++ r) by rw [heq]; simp [List.append_assoc])
      hlt_w.le).1
    have h2 : 2 ^ circuitSteps p * 3 ^ (circuitOdds (u ++ v) - circuitOdds p) ≤
        4 * 3 ^ circuitOdds p * 3 ^ (circuitOdds (u ++ v) - circuitOdds p) := by
      have hk : circuitOdds ([c₁, c₂] ++ q ++ [d₁, d₂] ++ r) =
          circuitOdds (u ++ v) - circuitOdds p := by
        rw [odds_append, odds_append, odds_append, hK1, hK2]; omega
      rw [hk] at h1
      calc 2 ^ circuitSteps p * 3 ^ (circuitOdds (u ++ v) - circuitOdds p)
          ≤ 2 * 2 ^ circuitSteps (u ++ v) := h1
        _ ≤ 2 * (2 * 3 ^ circuitOdds (u ++ v)) := Nat.mul_le_mul_left 2 hup.le
        _ = 4 * 3 ^ circuitOdds p * 3 ^ (circuitOdds (u ++ v) - circuitOdds p) := by
            have : circuitOdds p + (circuitOdds (u ++ v) - circuitOdds p) = circuitOdds (u ++ v) := by
              omega
            rw [mul_assoc, ← pow_add, this]; ring
    exact_mod_cast Nat.le_of_mul_le_mul_right h2 (by positivity)
  by_cases hqbig : circuitOdds u + L ≤ circuitOdds q
  · -- Case 1: middle gap `q` is large; use two-window `redTwo` with `X = p ++ [c₁, c₂]`, `M = q`, `Y = [d₁, d₂] ++ r`.
    set X := p ++ [c₁, c₂]
    set X' := p ++ [c₂, c₁]
    set Y := [d₁, d₂] ++ r
    set Y' := [d₂, d₁] ++ r
    have heq2 : u ++ v = X ++ q ++ Y := by rw [heq]; simp [X, Y, List.append_assoc]
    have hp2 : CircuitPath x (X' ++ q ++ Y') x := by
      simpa [X', Y', List.append_assoc] using hp
    have hKX : circuitOdds X' = circuitOdds X := by
      dsimp only [X, X']; rw [odds_append, odds_append, hK1, hK1']
    have hSX : circuitSteps X' = circuitSteps X := by
      dsimp only [X, X']; rw [steps_append, steps_append, hS1, hS1']
    have hKY : circuitOdds Y' = circuitOdds Y := by
      dsimp only [Y, Y']; rw [odds_append, odds_append, hK2, hK2']
    have hSY : circuitSteps Y' = circuitSteps Y := by
      dsimp only [Y, Y']; rw [steps_append, steps_append, hS2, hS2']
    have hKXval : circuitOdds X = circuitOdds p + 3 := by
      dsimp only [X]; rw [odds_append, hK1]
    have hKYval : circuitOdds Y = 3 + circuitOdds r := by
      dsimp only [Y]; rw [odds_append, hK2]
    have hBdX : |defectZ X' - defectZ X| ≤ 24 * (3 : ℤ) ^ circuitOdds p := by
      have hj := window_defectZ_jump p [c₁, c₂] [c₂, c₁] [] (by omega) (by omega)
      simp only [List.append_nil, show circuitOdds ([] : List Circuit) = 0 from rfl, pow_zero,
        mul_one] at hj
      rw [show defectZ X' - defectZ X =
          (2 : ℤ) ^ circuitSteps p * (defectZ [c₂, c₁] - defectZ [c₁, c₂]) from hj,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ circuitSteps p)]
      calc (2 : ℤ) ^ circuitSteps p * |defectZ [c₂, c₁] - defectZ [c₁, c₂]|
          ≤ (4 * (3 : ℤ) ^ circuitOdds p) * 6 := mul_le_mul h2Sp hΔ1 (abs_nonneg _) (by positivity)
        _ = 24 * (3 : ℤ) ^ circuitOdds p := by ring
    have hBdY : |defectZ Y' - defectZ Y| ≤ 6 * (3 : ℤ) ^ circuitOdds r := by
      have hj := window_defectZ_jump [] [d₁, d₂] [d₂, d₁] r (by omega) (by omega)
      simp only [List.nil_append, show circuitSteps ([] : List Circuit) = 0 from rfl, pow_zero,
        one_mul] at hj
      rw [show defectZ Y' - defectZ Y =
          (3 : ℤ) ^ circuitOdds r * (defectZ [d₂, d₁] - defectZ [d₁, d₂]) from hj,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds r)]
      nlinarith [show (0 : ℤ) ≤ 3 ^ circuitOdds r by positivity]
    have h2SY : (2 : ℤ) ^ circuitSteps Y ≤ 2 * (3 : ℤ) ^ circuitOdds Y := by
      exact_mod_cast christoffel_suffix_two_pow_le huv heq2 hlt_w.le hup.le
    refine two_window_no_cycle_of_size huv heq2 hKX hSX hKY hSY hDu hBdX hBdY ?_ hp2
    have h3XY : (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) * 3 ^ L ≤ 3 ^ circuitOdds v := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hinner : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X +
        16 * (2 : ℤ) ^ circuitSteps Y * (24 * 3 ^ circuitOdds p) +
        16 * (3 : ℤ) ^ circuitOdds X * (6 * 3 ^ circuitOdds r) ≤
        2000 * (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) := by
      have h3p : (3 : ℤ) ^ circuitOdds p ≤ 3 ^ circuitOdds X :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3r : (3 : ℤ) ^ circuitOdds r ≤ 3 ^ circuitOdds Y :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have t1 : 2 * (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds X ≤
          4 * (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) := by
        have := mul_le_mul_of_nonneg_right h2SY (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds X)
        rw [pow_add]; linarith
      have t2 : 16 * (2 : ℤ) ^ circuitSteps Y * (24 * 3 ^ circuitOdds p) ≤
          768 * (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) := by
        have h1 : (2 : ℤ) ^ circuitSteps Y * 3 ^ circuitOdds p ≤
            2 * 3 ^ circuitOdds Y * 3 ^ circuitOdds X :=
          mul_le_mul h2SY h3p (by positivity) (by positivity)
        rw [pow_add]; linarith
      have t3 : 16 * (3 : ℤ) ^ circuitOdds X * (6 * 3 ^ circuitOdds r) ≤
          96 * (3 : ℤ) ^ (circuitOdds X + circuitOdds Y) := by
        have h1 : (3 : ℤ) ^ circuitOdds X * 3 ^ circuitOdds r ≤
            3 ^ circuitOdds X * 3 ^ circuitOdds Y :=
          mul_le_mul_of_nonneg_left h3r (by positivity)
        rw [pow_add]; linarith
      have hpos3 : (0 : ℤ) ≤ 3 ^ (circuitOdds X + circuitOdds Y) := by positivity
      linarith
    calc (2 : ℤ) ^ circuitSteps (u ++ v) *
          (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
            16 * 2 ^ circuitSteps Y * (24 * 3 ^ circuitOdds p) +
            16 * 3 ^ circuitOdds X * (6 * 3 ^ circuitOdds r))
        ≤ (2 : ℤ) ^ circuitSteps (u ++ v) * (2000 * 3 ^ (circuitOdds X + circuitOdds Y)) :=
          mul_le_mul_of_nonneg_left hinner h2S.le
      _ = (2000 * (2 : ℤ) ^ circuitSteps (u ++ v)) * 3 ^ (circuitOdds X + circuitOdds Y) := by ring
      _ < (cutDenZ (u ++ v) * 3 ^ L) * 3 ^ (circuitOdds X + circuitOdds Y) :=
          mul_lt_mul_of_pos_right hL (by positivity)
      _ = cutDenZ (u ++ v) * (3 ^ (circuitOdds X + circuitOdds Y) * 3 ^ L) := by ring
      _ ≤ cutDenZ (u ++ v) * 3 ^ circuitOdds v := mul_le_mul_of_nonneg_left h3XY hpos.le
  · -- Case 2: middle gap `q` is small (`K(q) < K(u) + L`), so `X = [c₁,c₂] ++ q ++ [d₁,d₂]` is a
    -- short interior window with `K(X) < K(u) + L + 6 ≤ K(v) - L`. Handle via `redA`, `redB`, `redC`!
    set X := [c₁, c₂] ++ q ++ [d₁, d₂]
    set X' := [c₂, c₁] ++ q ++ [d₂, d₁]
    have heq1 : u ++ v = p ++ X ++ r := by rw [heq]; simp [X, List.append_assoc]
    have hp1 : CircuitPath x (p ++ X' ++ r) x := by
      simpa [X', List.append_assoc] using hp
    have hKX : circuitOdds X' = circuitOdds X := by
      dsimp only [X, X']
      rw [odds_append, odds_append, odds_append, odds_append, hK1, hK1', hK2, hK2']
    have hSX : circuitSteps X' = circuitSteps X := by
      dsimp only [X, X']
      rw [steps_append, steps_append, steps_append, steps_append, hS1, hS1', hS2, hS2']
    have hKXval : circuitOdds X = circuitOdds q + 6 := by
      dsimp only [X]; rw [odds_append, odds_append, hK1, hK2]; omega
    have hSXval : circuitSteps X = circuitSteps q + 10 := by
      dsimp only [X]; rw [steps_append, steps_append, hS1, hS2]; omega
    -- Subword `2^S(X) ≤ 4 * 3^K(X)` via `christoffel_subword_disc_one`
    have h2SX : (2 : ℤ) ^ circuitSteps X ≤ 4 * (3 : ℤ) ^ circuitOdds X := by
      have hdiscX := christoffel_subword_disc_one huv heq1 X [] (List.append_nil X).symm
      have hKpos : 0 < circuitOdds (u ++ v) := by omega
      have hleX : circuitOdds X ≤ circuitOdds (u ++ v) := by
        rw [heq1, odds_append (p ++ X) r, odds_append p X]; omega
      have h := discrepancy_term_le hKpos hup.le (le_refl (circuitOdds X)) hleX hdiscX
      have hnat : 2 ^ circuitSteps X ≤ 4 * 3 ^ circuitOdds X := by
        simpa [Nat.sub_self, pow_zero, mul_one] using h
      exact_mod_cast hnat
    -- Bound `|defectZ X' - defectZ X| ≤ 102 * 3^K(X)`
    have hBdX : |defectZ X' - defectZ X| ≤ 102 * (3 : ℤ) ^ circuitOdds X := by
      have hj := two_window_defectZ_jump [c₁, c₂] [c₂, c₁] q [d₁, d₂] [d₂, d₁]
        (by omega) (by omega)
      have h2Sq : (2 : ℤ) ^ circuitSteps q ≤ 4 * (3 : ℤ) ^ circuitOdds q := by
        have hdiscq := christoffel_subword_disc_one (a := p ++ [c₁, c₂]) (b := [d₁, d₂] ++ r) huv
          (by rw [heq]; simp [List.append_assoc]) q [] (List.append_nil q).symm
        have hKpos : 0 < circuitOdds (u ++ v) := by omega
        have hleq : circuitOdds q ≤ circuitOdds (u ++ v) := by omega
        have h := discrepancy_term_le hKpos hup.le (le_refl (circuitOdds q)) hleq hdiscq
        have hnat : 2 ^ circuitSteps q ≤ 4 * 3 ^ circuitOdds q := by
          simpa [Nat.sub_self, pow_zero, mul_one] using h
        exact_mod_cast hnat
      have h1 : |defectZ X' - defectZ X| ≤
          (3 : ℤ) ^ (circuitOdds q + 3) * 6 + (2 : ℤ) ^ (5 + circuitSteps q) * 6 := by
        rw [show defectZ X' - defectZ X = _ from hj, hK2, hS1]
        calc _ ≤ |(3 : ℤ) ^ (circuitOdds q + 3) * (defectZ [c₂, c₁] - defectZ [c₁, c₂])| +
              |(2 : ℤ) ^ (5 + circuitSteps q) * (defectZ [d₂, d₁] - defectZ [d₁, d₂])| :=
            abs_add_le _ _
          _ = (3 : ℤ) ^ (circuitOdds q + 3) * |defectZ [c₂, c₁] - defectZ [c₁, c₂]| +
              (2 : ℤ) ^ (5 + circuitSteps q) * |defectZ [d₂, d₁] - defectZ [d₁, d₂]| := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ (circuitOdds q + 3)),
              abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ (5 + circuitSteps q))]
          _ ≤ _ := add_le_add
            (mul_le_mul_of_nonneg_left hΔ1 (by positivity))
            (mul_le_mul_of_nonneg_left hΔ2 (by positivity))
      have ha : (3 : ℤ) ^ (circuitOdds q + 3) * 6 ≤ 6 * (3 : ℤ) ^ circuitOdds X := by
        have : (3 : ℤ) ^ (circuitOdds q + 3) ≤ 3 ^ circuitOdds X :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hb : (2 : ℤ) ^ (5 + circuitSteps q) * 6 ≤ 96 * (3 : ℤ) ^ circuitOdds X := by
        have h3q : (3 : ℤ) ^ circuitOdds q ≤ 3 ^ circuitOdds X :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have e5 : (2 : ℤ) ^ (5 + circuitSteps q) = 32 * 2 ^ circuitSteps q := by rw [pow_add]; ring
        rw [e5]
        have : 32 * (2 : ℤ) ^ circuitSteps q * 6 ≤ 32 * (4 * (3 : ℤ) ^ circuitOdds q) * 6 := by
          linarith
        -- Note `3^6 = 729`, so `3^K(q) * 729 = 3^K(X)` gives huge headroom: `768 ≤ 96 * 729`!
        have h3X : (3 : ℤ) ^ circuitOdds X = 729 * (3 : ℤ) ^ circuitOdds q := by
          rw [hKXval, pow_add]; ring
        have hq0 : (0 : ℤ) ≤ 3 ^ circuitOdds q := by positivity
        linarith
      linarith
    obtain ⟨hne1, hDe1⟩ := by
      have hKe1 : circuitOdds (p ++ X' ++ r) = circuitOdds (u ++ v) := by
        rw [heq1, odds_append (p ++ X') r, odds_append p X',
          odds_append (p ++ X) r, odds_append p X, hKX]
      have hSe1 : circuitSteps (p ++ X' ++ r) = circuitSteps (u ++ v) := by
        rw [heq1, steps_append (p ++ X') r, steps_append p X',
          steps_append (p ++ X) r, steps_append p X, hSX]
      have hne' : p ++ X' ++ r ≠ [] := by
        intro hnil; rw [hnil] at hKe1
        have : circuitOdds ([] : List Circuit) = 0 := rfl; omega
      exact (⟨hne', by unfold cutDenZ; rw [hKe1, hSe1]⟩ :
        p ++ X' ++ r ≠ [] ∧ cutDenZ (p ++ X' ++ r) = cutDenZ (u ++ v))
    obtain ⟨hdvd1, -⟩ := cycle_dvd_defectZ' hp1 hne1
    rw [hDe1] at hdvd1
    obtain ⟨hB, hA, hC⟩ := window_reduced_dvd (g := cutDenZ (u ++ v)) (t := 1) huv heq1 hKX hSX
      dvd_rfl (by rwa [one_mul])
    have hsuf := (christoffel_split_pow_le huv heq1 hlt_w.le).2
    have hsufZ : (2 : ℤ) ^ circuitSteps r * 3 ^ (circuitOdds p + circuitOdds X) ≤
        2 ^ circuitSteps (u ++ v) := by
      have : circuitOdds (p ++ X) = circuitOdds p + circuitOdds X := odds_append p X
      rw [this] at hsuf; exact_mod_cast hsuf
    have hDu_le := christoffel_cutDenZ_u_le huv hlt_w.le
    by_cases hru : circuitOdds r + 1 ≤ circuitOdds u
    · -- Subcase 2a: `K(r) < K(u)` -> use `redA`!
      have hdvdA := hA hru (by omega)
      rw [one_mul] at hdvdA
      have hleA := abs_le_of_dvd_ne_zero' hdvdA (redA_ne_zero_of_cutDenZ_u_gt_one huv hDu X X' r)
      rw [abs_of_pos hpos] at hleA
      set j := circuitOdds u - 1 - circuitOdds r
      have hpowA : (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8 =
          2 ^ circuitSteps X * 2 ^ circuitSteps r := by
        have : circuitSteps X + circuitSteps r - 3 + 3 =
          circuitSteps X + circuitSteps r := by omega
        calc (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8
            = 2 ^ (circuitSteps X + circuitSteps r - 3 + 3) := by rw [pow_add]; ring
          _ = 2 ^ (circuitSteps X + circuitSteps r) := by rw [this]
          _ = 2 ^ circuitSteps X * 2 ^ circuitSteps r := by rw [pow_add]
      have h3j : (3 : ℤ) ^ j * 3 ^ circuitOdds v * 3 = 3 ^ (circuitOdds p + circuitOdds X) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have habsA : |redA u X X' r| * 3 ^ circuitOdds v ≤
          (2 : ℤ) ^ circuitSteps (u ++ v) * (205 * 3 ^ circuitOdds X) := by
        have h1 : |redA u X X' r| ≤
            6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 3 ^ j +
              |cutDenZ u| * (102 * 3 ^ circuitOdds X) := by
          unfold redA
          calc _ ≤ |6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 3 ^ j| +
                |cutDenZ u * (defectZ X' - defectZ X)| := abs_add_le _ _
            _ = 6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 3 ^ j +
                |cutDenZ u| * |defectZ X' - defectZ X| := by
              rw [abs_of_nonneg (by positivity), abs_mul]
            _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdX (abs_nonneg _))
        have h2 : 4 * (6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 3 ^ j *
            3 ^ circuitOdds v) ≤ 4 * ((2 : ℤ) ^ circuitSteps (u ++ v) * (3 ^ circuitOdds X)) := by
          have e : 4 * (6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 3 ^ j *
              3 ^ circuitOdds v) =
              ((2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8) *
                (3 ^ j * 3 ^ circuitOdds v * 3) := by ring
          rw [e, hpowA, h3j]
          calc (2 : ℤ) ^ circuitSteps X * 2 ^ circuitSteps r * 3 ^ (circuitOdds p + circuitOdds X)
              = 2 ^ circuitSteps X * (2 ^ circuitSteps r * 3 ^ (circuitOdds p + circuitOdds X)) := by
                ring
            _ ≤ (4 * 3 ^ circuitOdds X) * 2 ^ circuitSteps (u ++ v) :=
                mul_le_mul h2SX hsufZ (by positivity) (by positivity)
            _ = 4 * ((2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ circuitOdds X) := by ring
        have hv0 : (0 : ℤ) ≤ 3 ^ circuitOdds v := by positivity
        have h3 := mul_le_mul_of_nonneg_right h1 hv0
        have h4 : |cutDenZ u| * (102 * (3 : ℤ) ^ circuitOdds X) * 3 ^ circuitOdds v ≤
            204 * (2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ circuitOdds X := by
          have e : |cutDenZ u| * (102 * (3 : ℤ) ^ circuitOdds X) * 3 ^ circuitOdds v =
              102 * 3 ^ circuitOdds X * (|cutDenZ u| * 3 ^ circuitOdds v) := by ring
          rw [e]
          have := mul_le_mul_of_nonneg_left hDu_le (by positivity : (0 : ℤ) ≤ 102 * 3 ^ circuitOdds X)
          linarith
        linarith
      have hcapA := le_trans (mul_le_mul_of_nonneg_right hleA (by positivity : (0 : ℤ) ≤ 3 ^ circuitOdds v))
        habsA
      have h3XL : (3 : ℤ) ^ circuitOdds X * 3 ^ L ≤ 3 ^ circuitOdds v := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hcontra : (2 : ℤ) ^ circuitSteps (u ++ v) * (205 * 3 ^ circuitOdds X) <
          cutDenZ (u ++ v) * 3 ^ circuitOdds v := by
        calc (2 : ℤ) ^ circuitSteps (u ++ v) * (205 * 3 ^ circuitOdds X)
            < (2000 * (2 : ℤ) ^ circuitSteps (u ++ v)) * 3 ^ circuitOdds X := by
              nlinarith [show (0 : ℤ) < 3 ^ circuitOdds X by positivity]
          _ < (cutDenZ (u ++ v) * 3 ^ L) * 3 ^ circuitOdds X :=
              mul_lt_mul_of_pos_right hL (by positivity)
          _ = cutDenZ (u ++ v) * (3 ^ circuitOdds X * 3 ^ L) := by ring
          _ ≤ cutDenZ (u ++ v) * 3 ^ circuitOdds v := mul_le_mul_of_nonneg_left h3XL hpos.le
      linarith
    · -- Subcase 2b: `K(u) ≤ K(r) + 1`. Split on `L ≤ K(p)` (`redC`) vs `K(p) < L` (`redB`)!
      by_cases hpL : L ≤ circuitOdds p
      · -- `redC`: cancels `3^(K(p) + K(X))` leaving `3^K(p) ≥ 3^L`!
        have hdvdC := hC (by omega) (by omega)
        rw [one_mul] at hdvdC
        have hleC := abs_le_of_dvd_ne_zero' hdvdC (redC_ne_zero_of_cutDenZ_u_gt_one huv hDu X X' r)
        rw [abs_of_pos hpos] at hleC
        set j := circuitOdds r + 1 - circuitOdds u
        have hpowC : (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8 =
            2 ^ circuitSteps X * 2 ^ circuitSteps r := by
          have : circuitSteps X + circuitSteps r - 3 + 3 = circuitSteps X + circuitSteps r := by omega
          calc (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8
              = 2 ^ (circuitSteps X + circuitSteps r - 3 + 3) := by rw [pow_add]; ring
            _ = 2 ^ (circuitSteps X + circuitSteps r) := by rw [this]
            _ = 2 ^ circuitSteps X * 2 ^ circuitSteps r := by rw [pow_add]
        have h3j : (3 : ℤ) ^ j * 3 ^ (circuitOdds p + circuitOdds X) = 3 * 3 ^ circuitOdds v := by
          rw [← pow_add, ← pow_succ']; congr 1; omega
        have habsC : |redC u X X' r| * 3 ^ (circuitOdds p + circuitOdds X) ≤
            (2 : ℤ) ^ circuitSteps (u ++ v) * (615 * 3 ^ circuitOdds X) := by
          have h1 : |redC u X X' r| ≤
              6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) +
                (3 : ℤ) ^ j * |cutDenZ u| * (102 * 3 ^ circuitOdds X) := by
            unfold redC
            calc _ ≤ |6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3)| +
                  |(3 : ℤ) ^ j * cutDenZ u * (defectZ X' - defectZ X)| := abs_add_le _ _
              _ = 6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) +
                  (3 : ℤ) ^ j * |cutDenZ u| * |defectZ X' - defectZ X| := by
                rw [abs_of_nonneg (by positivity), abs_mul, abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℤ) ≤ 3 ^ j)]
              _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hBdX (by positivity))
          have h2 : 4 * (6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) *
              3 ^ (circuitOdds p + circuitOdds X)) ≤
              12 * ((2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ circuitOdds X) := by
            have e : 4 * (6 * (2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) *
                3 ^ (circuitOdds p + circuitOdds X)) =
                3 * (((2 : ℤ) ^ (circuitSteps X + circuitSteps r - 3) * 8) *
                  3 ^ (circuitOdds p + circuitOdds X)) := by ring
            rw [e, hpowC]
            calc 3 * ((2 : ℤ) ^ circuitSteps X * 2 ^ circuitSteps r *
                    3 ^ (circuitOdds p + circuitOdds X))
                = 3 * (2 ^ circuitSteps X *
                    (2 ^ circuitSteps r * 3 ^ (circuitOdds p + circuitOdds X))) := by ring
              _ ≤ 3 * ((4 * 3 ^ circuitOdds X) * 2 ^ circuitSteps (u ++ v)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h2SX hsufZ (by positivity) (by positivity)) (by norm_num)
              _ = 12 * ((2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ circuitOdds X) := by ring
          have h3 := mul_le_mul_of_nonneg_right h1
            (by positivity : (0 : ℤ) ≤ 3 ^ (circuitOdds p + circuitOdds X))
          have h4 : (3 : ℤ) ^ j * |cutDenZ u| * (102 * 3 ^ circuitOdds X) *
              3 ^ (circuitOdds p + circuitOdds X) ≤
              612 * (2 : ℤ) ^ circuitSteps (u ++ v) * 3 ^ circuitOdds X := by
            have e : (3 : ℤ) ^ j * |cutDenZ u| * (102 * 3 ^ circuitOdds X) *
                3 ^ (circuitOdds p + circuitOdds X) =
                102 * 3 ^ circuitOdds X * (|cutDenZ u| *
                  (3 ^ j * 3 ^ (circuitOdds p + circuitOdds X))) := by ring
            rw [e, h3j]
            have := mul_le_mul_of_nonneg_left hDu_le
              (by positivity : (0 : ℤ) ≤ 306 * 3 ^ circuitOdds X)
            linarith
          linarith
        have hcapC := le_trans (mul_le_mul_of_nonneg_right hleC
          (by positivity : (0 : ℤ) ≤ 3 ^ (circuitOdds p + circuitOdds X))) habsC
        have h3pL : (3 : ℤ) ^ circuitOdds X * 3 ^ L ≤ 3 ^ (circuitOdds p + circuitOdds X) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hcontra : (2 : ℤ) ^ circuitSteps (u ++ v) * (615 * 3 ^ circuitOdds X) <
            cutDenZ (u ++ v) * 3 ^ (circuitOdds p + circuitOdds X) := by
          calc (2 : ℤ) ^ circuitSteps (u ++ v) * (615 * 3 ^ circuitOdds X)
              < (2000 * (2 : ℤ) ^ circuitSteps (u ++ v)) * 3 ^ circuitOdds X := by
                nlinarith [show (0 : ℤ) < 3 ^ circuitOdds X by positivity]
            _ < (cutDenZ (u ++ v) * 3 ^ L) * 3 ^ circuitOdds X :=
                mul_lt_mul_of_pos_right hL (by positivity)
            _ = cutDenZ (u ++ v) * (3 ^ circuitOdds X * 3 ^ L) := by ring
            _ ≤ cutDenZ (u ++ v) * 3 ^ (circuitOdds p + circuitOdds X) :=
                mul_le_mul_of_nonneg_left h3pL hpos.le
        linarith
      · -- Subcase 2c: `K(p) < L` and `K(q) < K(u) + L`, so `K(X) + L ≤ K(v) - K(p)` -> `redB`!
        have hcapB := window_common_divisor_cap (g := cutDenZ (u ++ v)) (t := 1) huv heq1 hKX hSX
          hlt_w.le (by omega) hBdX one_ne_zero dvd_rfl (by rwa [one_mul])
        rw [abs_of_pos hpos, abs_one, one_mul] at hcapB
        have h3XL : (3 : ℤ) ^ circuitOdds X * 3 ^ L ≤ 3 ^ (circuitOdds v - circuitOdds p) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hcontra : (2 : ℤ) ^ circuitSteps (u ++ v) *
            (2 * 3 ^ circuitOdds X + 16 * (102 * 3 ^ circuitOdds X)) <
            cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds p) := by
          calc (2 : ℤ) ^ circuitSteps (u ++ v) *
                (2 * 3 ^ circuitOdds X + 16 * (102 * 3 ^ circuitOdds X))
              = (1634 * (2 : ℤ) ^ circuitSteps (u ++ v)) * 3 ^ circuitOdds X := by ring
            _ < (2000 * (2 : ℤ) ^ circuitSteps (u ++ v)) * 3 ^ circuitOdds X := by
                nlinarith [show (0 : ℤ) < 3 ^ circuitOdds X by positivity]
            _ < (cutDenZ (u ++ v) * 3 ^ L) * 3 ^ circuitOdds X :=
                mul_lt_mul_of_pos_right hL (by positivity)
            _ = cutDenZ (u ++ v) * (3 ^ circuitOdds X * 3 ^ L) := by ring
            _ ≤ cutDenZ (u ++ v) * 3 ^ (circuitOdds v - circuitOdds p) :=
                mul_le_mul_of_nonneg_left h3XL hpos.le
        linarith

end BoundedDiscrepancyAndTwoSwap

/-! ## Section 4: Packaged Classes, Rotations/Powers, Frozen `Collatz.iter`, and Cardinality -/

section ClassesAndCardinality

/-- Sharp single-prefix-window class (`21 * K(X) ≤ 20 * K(v)` and `100,000 ≤ K(v)`). -/
def WideWindowClass (w : List Circuit) : Prop :=
  ∃ (u v X X' b : List Circuit),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
    u ++ v = X ++ b ∧ FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧
    circuitSteps X' = circuitSteps X ∧ 100000 ≤ circuitOdds v ∧
    21 * circuitOdds X ≤ 20 * circuitOdds v ∧ w = X' ++ b

/-- Sharp balanced two-window class (`41 * K(X) ≤ 20 * K(v)`, `41 * K(Y) ≤ 20 * K(v)`, `100,000 ≤ K(v)`). -/
def SharpTwoWindowClass (w : List Circuit) : Prop :=
  ∃ (u v X X' M Y Y' : List Circuit),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
    u ++ v = X ++ M ++ Y ∧ FlatWord X' ∧ FlatWord Y' ∧
    circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    circuitOdds Y' = circuitOdds Y ∧ circuitSteps Y' = circuitSteps Y ∧
    100000 ≤ circuitOdds v ∧
    41 * circuitOdds X ≤ 20 * circuitOdds v ∧ 41 * circuitOdds Y ≤ 20 * circuitOdds v ∧
    w = X' ++ M ++ Y'

/-- Bounded-discrepancy two-window class (`B`-bounded upper prefix discrepancy via Padé gap). -/
def BoundedDiscrepancyClass (B : ℕ) (w : List Circuit) : Prop :=
  ∃ (u v X X' M Y Y' : List Circuit),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
    u ++ v = X ++ M ++ Y ∧ FlatWord X' ∧ FlatWord Y' ∧
    circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    circuitOdds Y' = circuitOdds Y ∧ circuitSteps Y' = circuitSteps Y ∧
    4 ≤ circuitOdds (u ++ v) ∧ 1 ≤ B ∧
    PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B X' ∧
    PrefixDiscrepancyLe (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) B Y' ∧
    circuitOdds X + circuitOdds Y ≤ circuitOdds v ∧
    (circuitOdds (u ++ v) ^ 9 + 1) * (4 + 32 * circuitOdds (u ++ v) * 2 ^ (B + 1)) <
      3 ^ (circuitOdds v - (circuitOdds X + circuitOdds Y)) ∧
    w = X' ++ M ++ Y'

theorem wide_window_class_no_cycle {w : List Circuit} {x : ℕ} (h : WideWindowClass w) :
    ¬ CircuitPath x w x := by
  obtain ⟨u, v, X, X', b, huv, hlt_v, heq, hX', hKX, hSX, hKv, hwin, rfl⟩ := h
  exact christoffel_95pct_window_no_cycle huv hlt_v heq hX' hKX hSX hKv hwin

theorem sharp_two_window_class_no_cycle {w : List Circuit} {x : ℕ} (h : SharpTwoWindowClass w) :
    ¬ CircuitPath x w x := by
  obtain ⟨u, v, X, X', M, Y, Y', huv, hlt_v, heq, hX', hY', hKX, hSX, hKY, hSY, hKv, hX, hY, rfl⟩ := h
  exact christoffel_sharp_two_window_no_cycle huv hlt_v heq hX' hY' hKX hSX hKY hSY hKv hX hY

theorem bounded_discrepancy_class_no_cycle {B : ℕ} {w : List Circuit} {x : ℕ}
    (h : BoundedDiscrepancyClass B w) :
    ¬ CircuitPath x w x := by
  obtain ⟨u, v, X, X', M, Y, Y', huv, hlt_v, heq, hX', hY', hKX, hSX, hKY, hSY,
    hK4, hB, hdiscX, hdiscY, hle, hgap, rfl⟩ := h
  exact christoffel_bounded_discrepancy_of_gap huv hlt_v heq hX' hY' hKX hSX hKY hSY
    hK4 hB hdiscX hdiscY hle hgap

theorem wide_window_class_no_cycle_rotations {w a' b' : List Circuit} {r x : ℕ}
    (h : WideWindowClass w) (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => wide_window_class_no_cycle h
  obtain ⟨u, v, X, X', b, huv, -, heq, hX', hKX, hSX, -, -, hwe⟩ := h
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hw : FlatWord w := by rw [hwe]; exact Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXb.2⟩
  have hne : w ≠ [] := by
    rw [hwe]
    simpa using (two_window_word_facts (M := b) (Y := []) (Y' := []) huv
      (by simpa using heq) hKX hSX rfl rfl).1
  exact no_cycle_rotation_power_closed hw hne hno hrot hr

theorem sharp_two_window_class_no_cycle_rotations {w a' b' : List Circuit} {r x : ℕ}
    (h : SharpTwoWindowClass w) (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => sharp_two_window_class_no_cycle h
  obtain ⟨u, v, X, X', M, Y, Y', huv, -, heq, hX', hY', hKX, hSX, hKY, hSY, -, -, -, hwe⟩ := h
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXMY := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hXM := Collatz.Wave15D.flat_append_iff.mp hXMY.1
  have hw : FlatWord w := by
    rw [hwe]
    exact Collatz.Wave15D.flat_append_iff.mpr ⟨Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXM.2⟩, hY'⟩
  have hne : w ≠ [] := by
    rw [hwe]; exact (two_window_word_facts huv heq hKX hSX hKY hSY).1
  exact no_cycle_rotation_power_closed hw hne hno hrot hr

theorem bounded_discrepancy_class_no_cycle_rotations {B : ℕ} {w a' b' : List Circuit} {r x : ℕ}
    (h : BoundedDiscrepancyClass B w) (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => bounded_discrepancy_class_no_cycle h
  obtain ⟨u, v, X, X', M, Y, Y', huv, -, heq, hX', hY', hKX, hSX, hKY, hSY,
    -, -, -, -, -, -, hwe⟩ := h
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXMY := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hXM := Collatz.Wave15D.flat_append_iff.mp hXMY.1
  have hw : FlatWord w := by
    rw [hwe]
    exact Collatz.Wave15D.flat_append_iff.mpr ⟨Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hXM.2⟩, hY'⟩
  have hne : w ≠ [] := by
    rw [hwe]; exact (two_window_word_facts huv heq hKX hSX hKY hSY).1
  exact no_cycle_rotation_power_closed hw hne hno hrot hr

/-- **Direct anchoring to frozen `Collatz.iter`.** No periodic point of `Collatz.iter` admits
any circuit-word realisation (or rotation/power thereof) in `WideWindowClass`,
`SharpTwoWindowClass`, or `BoundedDiscrepancyClass B`. -/
theorem wave23a_classes_anchored_to_frozen_iter {B r x : ℕ} {w a' b' : List Circuit}
    (hcl : WideWindowClass w ∨ SharpTwoWindowClass w ∨ BoundedDiscrepancyClass B w)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  rintro ⟨hp, -⟩
  rcases hcl with h1 | h2 | h3
  · exact wide_window_class_no_cycle_rotations h1 hrot hr hp
  · exact sharp_two_window_class_no_cycle_rotations h2 hrot hr hp
  · exact bounded_discrepancy_class_no_cycle_rotations h3 hrot hr hp

private theorem prefix_counts_lower_bound {u v X r : List Circuit} {q m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ r) (hq : q ≤ circuitOdds X)
    (hα : m * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v))
    (hβ : (m + 1) * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v)) :
    m ≤ min (countOneOne X) (countTwoOne X) := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hsigw := flat_signature_bijection hflat
  obtain ⟨h0, h1⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0 h1
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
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

private theorem suffix_counts_lower_bound {u v p Y : List Circuit} {q m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = p ++ Y) (hq : q ≤ circuitOdds Y)
    (hα : (m + 2) * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v))
    (hβ : m * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v)) :
    m ≤ min (countOneOne Y) (countTwoOne Y) := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hpY := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigY := flat_signature_bijection hpY.2
  have hsigw := flat_signature_bijection hflat
  obtain ⟨h0, h1⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0 h1
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hKpos : (0 : ℤ) < circuitOdds (u ++ v) := by
    have : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
    exact_mod_cast this
  have hKw : (circuitOdds (u ++ v) : ℤ) = circuitOdds p + circuitOdds Y := by
    rw [heq, odds_append]; push_cast; rfl
  have hSw : (circuitSteps (u ++ v) : ℤ) = circuitSteps p + circuitSteps Y := by
    rw [heq, steps_append]; push_cast; rfl
  have hYlo : -(circuitOdds (u ++ v) : ℤ) + 1 ≤
      (circuitSteps Y : ℤ) * circuitOdds (u ++ v) - (circuitOdds Y : ℤ) * circuitSteps (u ++ v) := by
    have e : (circuitSteps Y : ℤ) * circuitOdds (u ++ v) -
        (circuitOdds Y : ℤ) * circuitSteps (u ++ v) =
        -((circuitSteps p : ℤ) * circuitOdds (u ++ v) -
          (circuitOdds p : ℤ) * circuitSteps (u ++ v)) := by rw [hKw, hSw]; ring
    linarith
  have hYhi : (circuitSteps Y : ℤ) * circuitOdds (u ++ v) -
      (circuitOdds Y : ℤ) * circuitSteps (u ++ v) ≤ 0 := by
    have e : (circuitSteps Y : ℤ) * circuitOdds (u ++ v) -
        (circuitOdds Y : ℤ) * circuitSteps (u ++ v) =
        -((circuitSteps p : ℤ) * circuitOdds (u ++ v) -
          (circuitOdds p : ℤ) * circuitSteps (u ++ v)) := by rw [hKw, hSw]; ring
    linarith
  have hqY : (q : ℤ) ≤ circuitOdds Y := by exact_mod_cast hq
  have hky : (circuitOdds Y : ℤ) = countOneOne Y + 2 * countTwoOne Y := by exact_mod_cast hsigY.2.1
  have hsy : (circuitSteps Y : ℤ) = 2 * countOneOne Y + 3 * countTwoOne Y := by
    exact_mod_cast hsigY.2.2.1
  have hkw : (circuitOdds (u ++ v) : ℤ) =
      countOneOne (u ++ v) + 2 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.1
  have hsw : (circuitSteps (u ++ v) : ℤ) =
      2 * countOneOne (u ++ v) + 3 * countTwoOne (u ++ v) := by exact_mod_cast hsigw.2.2.1
  have hA : (0 : ℤ) ≤ 2 * circuitSteps (u ++ v) - 3 * circuitOdds (u ++ v) := by
    have := Int.natCast_nonneg (countOneOne (u ++ v)); linarith
  have hB : (0 : ℤ) ≤ 2 * circuitOdds (u ++ v) - circuitSteps (u ++ v) := by
    have := Int.natCast_nonneg (countTwoOne (u ++ v)); linarith
  have tA := mul_le_mul_of_nonneg_right hqY hA
  have tB := mul_le_mul_of_nonneg_right hqY hB
  have hαz : ((m : ℤ) + 2) * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v) := by exact_mod_cast hα
  have hβz : (m : ℤ) * circuitOdds (u ++ v) + q * circuitSteps (u ++ v) ≤
      2 * q * circuitOdds (u ++ v) := by exact_mod_cast hβ
  have eα : (countOneOne Y : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitSteps Y * circuitOdds (u ++ v)) - 3 * (circuitOdds Y * circuitOdds (u ++ v)) := by
    have : (countOneOne Y : ℤ) = 2 * circuitSteps Y - 3 * circuitOdds Y := by linarith
    rw [this]; ring
  have eβ : (countTwoOne Y : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitOdds Y * circuitOdds (u ++ v)) - circuitSteps Y * circuitOdds (u ++ v) := by
    have : (countTwoOne Y : ℤ) = 2 * circuitOdds Y - circuitSteps Y := by linarith
    rw [this]; ring
  have rα : (m : ℤ) * circuitOdds (u ++ v) ≤ (countOneOne Y : ℤ) * circuitOdds (u ++ v) := by
    rw [eα]; nlinarith
  have rβ : (m : ℤ) * circuitOdds (u ++ v) ≤ (countTwoOne Y : ℤ) * circuitOdds (u ++ v) := by
    rw [eβ]; nlinarith
  exact le_min (by exact_mod_cast le_of_mul_le_mul_right rα hKpos)
    (by exact_mod_cast le_of_mul_le_mul_right rβ hKpos)

/-- **Exponential cardinality of `WideWindowClass`** (`21 * K(X) ≤ 20 * K(v)`). -/
theorem wide_window_class_large {u v : List Circuit} {m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hKv : 100000 ≤ circuitOdds v)
    (hα : m * circuitOdds (u ++ v) + 3 * ((20 * circuitOdds v) / 21 - 2) * circuitOdds (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 21 - 2) * circuitSteps (u ++ v))
    (hβ : (m + 1) * circuitOdds (u ++ v) + ((20 * circuitOdds v) / 21 - 2) * circuitSteps (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 21 - 2) * circuitOdds (u ++ v)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = circuitOdds (u ++ v) ∧
        circuitSteps w = circuitSteps (u ++ v) ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  set n := (20 * circuitOdds v) / 21
  obtain ⟨X, b, heq, hX1, hX2⟩ := flat_prefix_with_odds' hflat n (by omega)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hwin : 21 * circuitOdds X ≤ 20 * circuitOdds v := by omega
  obtain ⟨W₀, hcard, hW₀⟩ :=
    Collatz.Wave16D.flat_words_with_signature (countOneOne X) (countTwoOne X)
  have hm := prefix_counts_lower_bound huv heq (by omega : n - 2 ≤ circuitOdds X) hα hβ
  refine ⟨W₀.image (fun X' => X' ++ b), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun p q h => List.append_cancel_right h), hcard]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hm)
      (Collatz.Wave16D.two_pow_min_le_choose _ _)
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hfl, hK', hS'⟩ := hW₀ X' hX'mem
    have hK : circuitOdds X' = circuitOdds X := by omega
    have hS : circuitSteps X' = circuitSteps X := by omega
    refine ⟨⟨u, v, X, X', b, huv, hlt_v, heq, hfl, hK, hS, hKv, hwin, rfl⟩,
      by rw [heq, odds_append, odds_append, hK],
      by rw [heq, steps_append, steps_append, hS],
      fun x => christoffel_95pct_window_no_cycle huv hlt_v heq hfl hK hS hKv hwin⟩

/-- **Exponential cardinality of `SharpTwoWindowClass`** (`41 * K(X) ≤ 20 * K(v)` and
`41 * K(Y) ≤ 20 * K(v)`), multiplying the independent prefix and suffix choices. -/
theorem sharp_two_window_class_large {u v : List Circuit} {mX mY : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hKv : 100000 ≤ circuitOdds v)
    (hαX : mX * circuitOdds (u ++ v) + 3 * ((20 * circuitOdds v) / 41 - 2) * circuitOdds (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 41 - 2) * circuitSteps (u ++ v))
    (hβX : (mX + 1) * circuitOdds (u ++ v) + ((20 * circuitOdds v) / 41 - 2) * circuitSteps (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 41 - 2) * circuitOdds (u ++ v))
    (hαY : (mY + 2) * circuitOdds (u ++ v) + 3 * ((20 * circuitOdds v) / 41 - 2) * circuitOdds (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 41 - 2) * circuitSteps (u ++ v))
    (hβY : mY * circuitOdds (u ++ v) + ((20 * circuitOdds v) / 41 - 2) * circuitSteps (u ++ v) ≤
      2 * ((20 * circuitOdds v) / 41 - 2) * circuitOdds (u ++ v)) :
    ∃ W : Finset (List Circuit), 2 ^ (mX + mY) ≤ W.card ∧
      ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = circuitOdds (u ++ v) ∧
        circuitSteps w = circuitSteps (u ++ v) ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat huv)
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  set n := (20 * circuitOdds v) / 41
  obtain ⟨X, r, hXr, hX1, hX2⟩ := flat_prefix_with_odds' hflat n (by omega)
  have hrflat := (Collatz.Wave15D.flat_append_iff.mp (hXr ▸ hflat)).2
  have hKr : circuitOdds r = circuitOdds (u ++ v) - circuitOdds X := by
    have : circuitOdds (u ++ v) = circuitOdds X + circuitOdds r := by rw [hXr, odds_append]
    omega
  obtain ⟨M, Y, hMY, hM1, hM2⟩ := flat_prefix_with_odds' hrflat (circuitOdds r - n + 1) (by omega)
  have heq : u ++ v = X ++ M ++ Y := by rw [hXr, hMY, List.append_assoc]
  have hKY_eq : circuitOdds r = circuitOdds M + circuitOdds Y := by rw [hMY, odds_append]
  have hY1 : circuitOdds Y ≤ n := by omega
  have hY2 : n - 2 ≤ circuitOdds Y := by omega
  have hwinX : 41 * circuitOdds X ≤ 20 * circuitOdds v := by omega
  have hwinY : 41 * circuitOdds Y ≤ 20 * circuitOdds v := by omega
  have hXflat := (Collatz.Wave15D.flat_append_iff.mp (hXr ▸ hflat)).1
  have hYflat := (Collatz.Wave15D.flat_append_iff.mp (hMY ▸ hrflat)).2
  have hsigX := flat_signature_bijection hXflat
  have hsigY := flat_signature_bijection hYflat
  obtain ⟨WX, hcardX, hWX⟩ :=
    Collatz.Wave16D.flat_words_with_signature (countOneOne X) (countTwoOne X)
  obtain ⟨WY, hcardY, hWY⟩ :=
    Collatz.Wave16D.flat_words_with_signature (countOneOne Y) (countTwoOne Y)
  have hmX := prefix_counts_lower_bound huv hXr (by omega : n - 2 ≤ circuitOdds X) hαX hβX
  have hmY := suffix_counts_lower_bound huv heq hY2 hαY hβY
  -- Injectivity of `(X', Y') ↦ X' ++ M ++ Y'` on `WX ×ˢ WY` (every `X' ∈ WX` has the same length!)
  have hlenX : ∀ X' ∈ WX, X'.length = countOneOne X + countTwoOne X := by
    intro X' hX'
    obtain ⟨hfl, hK', hS'⟩ := hWX X' hX'
    have hs := flat_signature_bijection hfl
    omega
  have hinj : Set.InjOn (fun p : List Circuit × List Circuit => p.1 ++ M ++ p.2)
      (WX ×ˢ WY : Finset (List Circuit × List Circuit)) := by
    intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq'
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hl : x1.length = x2.length := by rw [hlenX x1 h1.1, hlenX x2 h2.1]
    have h1' : x1 ++ (M ++ y1) = x2 ++ (M ++ y2) := by simpa [List.append_assoc] using heq'
    obtain ⟨hx, hmy⟩ := List.append_inj h1' hl
    have hy : y1 = y2 := List.append_cancel_left hmy
    exact Prod.ext hx hy
  refine ⟨(WX ×ˢ WY).image (fun p => p.1 ++ M ++ p.2), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcardX, hcardY, pow_add]
    exact Nat.mul_le_mul
      (le_trans (Nat.pow_le_pow_right (by norm_num) hmX) (Collatz.Wave16D.two_pow_min_le_choose _ _))
      (le_trans (Nat.pow_le_pow_right (by norm_num) hmY) (Collatz.Wave16D.two_pow_min_le_choose _ _))
  · intro w hw
    obtain ⟨⟨X', Y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hX'm, hY'm⟩ := Finset.mem_product.mp hmem
    obtain ⟨hflX, hKX', hSX'⟩ := hWX X' hX'm
    obtain ⟨hflY, hKY', hSY'⟩ := hWY Y' hY'm
    have hKX : circuitOdds X' = circuitOdds X := by omega
    have hSX : circuitSteps X' = circuitSteps X := by omega
    have hKY : circuitOdds Y' = circuitOdds Y := by omega
    have hSY : circuitSteps Y' = circuitSteps Y := by omega
    refine ⟨⟨u, v, X, X', M, Y, Y', huv, hlt_v, heq, hflX, hflY, hKX, hSX, hKY, hSY,
        hKv, hwinX, hwinY, rfl⟩,
      by rw [heq, odds_append, odds_append, odds_append, odds_append, hKX, hKY],
      by rw [heq, steps_append, steps_append, steps_append, steps_append, hSX, hSY],
      fun x => christoffel_sharp_two_window_no_cycle huv hlt_v heq hflX hflY
        hKX hSX hKY hSY hKv hwinX hwinY⟩

/-! ### Block-flip exponential family for `BoundedDiscrepancyClass 1` (`B = 1`) -/

private def expandBlocks (bs : List Bool) : List Circuit :=
  bs.flatMap (fun b => if b then [⟨1, 1⟩, ⟨2, 1⟩] else [⟨2, 1⟩])

private def blockFlipSet : List Bool → Finset (List Circuit)
  | [] => {[]}
  | false :: rest => (blockFlipSet rest).image (fun w => ⟨2, 1⟩ :: w)
  | true :: rest =>
      (blockFlipSet rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
        (blockFlipSet rest).image (fun w => ⟨2, 1⟩ :: ⟨1, 1⟩ :: w)

private theorem blockFlipSet_card (bs : List Bool) :
    (blockFlipSet bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [blockFlipSet]
  | cons b rest ih =>
    cases b
    · simp only [blockFlipSet, List.count_cons]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp
    · simp only [blockFlipSet, List.count_cons, beq_self_eq_true, ↓reduceIte]
      have hdisj : Disjoint
          ((blockFlipSet rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((blockFlipSet rest).image (fun w => (⟨2, 1⟩ : Circuit) :: ⟨1, 1⟩ :: w)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, -, h2'⟩ := Finset.mem_image.mp h2
        have : (⟨2, 1⟩ : Circuit) = ⟨1, 1⟩ := (List.cons.inj h2').1
        exact absurd this (by decide)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        ih, pow_succ]
      ring

private theorem expandBlocks_countOneOne (bs : List Bool) :
    countOneOne (expandBlocks bs) = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · have h : expandBlocks (false :: rest) = ⟨2, 1⟩ :: expandBlocks rest := rfl
      rw [h, List.count_cons]
      unfold countOneOne at ih ⊢
      simp [ih]
    · have h : expandBlocks (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks rest := rfl
      rw [h, List.count_cons]
      unfold countOneOne at ih ⊢
      simp [ih]

private theorem blockFlipSet_mem_facts (bs : List Bool) :
    ∀ w ∈ blockFlipSet bs,
      FlatWord w ∧ circuitOdds w = circuitOdds (expandBlocks bs) ∧
        circuitSteps w = circuitSteps (expandBlocks bs) := by
  induction bs with
  | nil =>
    intro w hw
    rw [blockFlipSet, Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl⟩
  | cons b rest ih =>
    intro w hw
    cases b
    · simp only [blockFlipSet, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hfl, hK, hS⟩ := ih w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · simp at hc; rcases hc with rfl | hc'
        · exact Or.inr rfl
        · exact hfl c hc'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBlocks rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBlocks rest)
        rw [steps_append, steps_append, hS]
    · simp only [blockFlipSet, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · simp at hc; rcases hc with rfl | rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact hfl c hc'
        · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
              circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks rest)
          rw [odds_append, odds_append, hK]
        · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
              circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks rest)
          rw [steps_append, steps_append, hS]
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · simp at hc; rcases hc with rfl | rfl | hc'
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact hfl c hc'
        · change circuitOdds ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') =
              circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') =
              circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks rest)
          rw [steps_append, steps_append, hS]; rfl

private theorem blockFlipSet_disc_preserved {K S : ℕ} (h32 : 3 * K ≤ 2 * S) :
    ∀ (bs : List Bool) (a : List Circuit),
      (∀ p r, expandBlocks bs = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K) →
      ∀ w ∈ blockFlipSet bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K := by
  intro bs
  induction bs with
  | nil =>
    intro a hdisc w hw p r hpr
    rw [blockFlipSet, Finset.mem_singleton] at hw; subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp
    exact hdisc [] [] rfl
  | cons b rest ih =>
    intro a hdisc w hw p r hpr
    cases b
    · simp only [blockFlipSet, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBlocks (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBlocks rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * K ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBlocks (false :: rest) = ⟨2, 1⟩ :: expandBlocks rest from rfl, h₀]; rfl)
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
    · simp only [blockFlipSet, Finset.mem_union, Finset.mem_image] at hw
      have hstep : ∀ p₀ r₀, expandBlocks rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * K ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBlocks (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks rest from rfl, h₀]; rfl)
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
        | nil => exact hdisc [] (expandBlocks (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBlocks rest) (by simp [expandBlocks])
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
        | nil => exact hdisc [] (expandBlocks (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil =>
            -- Flipped midpoint `[⟨2, 1⟩]`: `S` rises by 3, `K` rises by 2, and `3*K ≤ 2*S`, so height DROPS!
            have h0 := hdisc [] (expandBlocks (true :: rest)) rfl
            simp only [show circuitSteps ([] : List Circuit) = 0 from rfl,
              show circuitOdds ([] : List Circuit) = 0 from rfl, Nat.add_zero] at h0
            have eS : circuitSteps [(⟨2, 1⟩ : Circuit)] = 3 := rfl
            have eK : circuitOdds [(⟨2, 1⟩ : Circuit)] = 2 := rfl
            rw [eS, eK]
            nlinarith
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

private theorem standardPair_block_decomp {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v) :
    (∃ bu, u = expandBlocks bu) ∧ (∃ bv, v = expandBlocks bv) := by
  induction h with
  | base => exact ⟨⟨[true], rfl⟩, ⟨[false], rfl⟩⟩
  | left _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu, rfl⟩, ⟨bu ++ bv, by simp [expandBlocks, List.flatMap_append]⟩⟩
  | right _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu ++ bv, by simp [expandBlocks, List.flatMap_append]⟩, ⟨bv, rfl⟩⟩

private theorem blocks_prefix_with_odds (bs : List Bool) :
    ∀ n, n ≤ circuitOdds (expandBlocks bs) →
      ∃ b₁ b₂, bs = b₁ ++ b₂ ∧ circuitOdds (expandBlocks b₁) ≤ n ∧
        n ≤ circuitOdds (expandBlocks b₁) + 2 := by
  induction bs with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, by simp [expandBlocks, circuitOdds] at hn; omega⟩
  | cons b rest ih =>
    intro n hn
    by_cases h2 : n ≤ 2
    · exact ⟨[], b :: rest, rfl, Nat.zero_le _, h2⟩
    · cases b
      · have hK : circuitOdds (expandBlocks (false :: rest)) = 2 + circuitOdds (expandBlocks rest) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 2) (by omega)
        have hK1 : circuitOdds (expandBlocks (false :: b₁)) = 2 + circuitOdds (expandBlocks b₁) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks b₁) = _; rw [odds_append]; rfl
        exact ⟨false :: b₁, b₂, rfl, by omega, by omega⟩
      · have hK : circuitOdds (expandBlocks (true :: rest)) = 3 + circuitOdds (expandBlocks rest) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 3) (by omega)
        have hK1 : circuitOdds (expandBlocks (true :: b₁)) = 3 + circuitOdds (expandBlocks b₁) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks b₁) = _; rw [odds_append]; rfl
        exact ⟨true :: b₁, b₂, rfl, by omega, by omega⟩

/-- **Exponential `B = 1` bounded-discrepancy family reaching `K(v) - d` odd steps.**
On any straddling Christoffel pair below `5/3` (every `StandardPair [⟨1,1⟩,⟨2,1⟩] [⟨2,1⟩] u v`,
including all convergents from `q_5` onward), flipping any subset of `[(1,1),(2,1)]` blocks
inside a prefix of length `K(v) - d` preserves `PrefixDiscrepancyLe K S 1` and yields
`2^(countOneOne X)` distinct excluded words in `BoundedDiscrepancyClass 1`. -/
theorem block_flip_bounded_discrepancy_large {u v : List Circuit} {d m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK4 : 4 ≤ circuitOdds (u ++ v)) (hd : d + 3 ≤ circuitOdds v)
    (hgap : (circuitOdds (u ++ v) ^ 9 + 1) * (4 + 32 * circuitOdds (u ++ v) * 4) < 3 ^ d)
    (hα : m * circuitOdds (u ++ v) + 3 * (circuitOdds v - d - 2) * circuitOdds (u ++ v) ≤
      2 * (circuitOdds v - d - 2) * circuitSteps (u ++ v))
    (hβ : (m + 1) * circuitOdds (u ++ v) + (circuitOdds v - d - 2) * circuitSteps (u ++ v) ≤
      2 * (circuitOdds v - d - 2) * circuitOdds (u ++ v)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = circuitOdds (u ++ v) ∧
        circuitSteps w = circuitSteps (u ++ v) ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := standardPair_block_decomp hblk
  have hexp : expandBlocks bu ++ expandBlocks bv = expandBlocks (bu ++ bv) := by
    simp [expandBlocks, List.flatMap_append]
  have hKw : circuitOdds (expandBlocks bu ++ expandBlocks bv) =
      circuitOdds (expandBlocks bu) + circuitOdds (expandBlocks bv) := odds_append _ _
  set n := circuitOdds (expandBlocks bv) - d
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := blocks_prefix_with_odds (bu ++ bv) n (by rw [← hexp]; omega)
  set X := expandBlocks b₁
  set M := expandBlocks b₂
  have heq : expandBlocks bu ++ expandBlocks bv = X ++ M ++ [] := by
    rw [List.append_nil, hexp, hb, expandBlocks, List.flatMap_append]; rfl
  have heqXM : expandBlocks bu ++ expandBlocks bv = X ++ M := by simpa using heq
  have h32 : 3 * circuitOdds (expandBlocks bu ++ expandBlocks bv) ≤
      2 * circuitSteps (expandBlocks bu ++ expandBlocks bv) := by
    have hpow : 3 ^ (2 * circuitOdds (expandBlocks bu ++ expandBlocks bv)) <
        2 ^ (2 * circuitSteps (expandBlocks bu ++ expandBlocks bv)) := by
      rw [Nat.mul_comm 2, Nat.mul_comm 2, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left hlt_w (by decide : 2 ≠ 0)
    by_contra hgt
    have hge : 2 * circuitSteps (expandBlocks bu ++ expandBlocks bv) ≤
        3 * circuitOdds (expandBlocks bu ++ expandBlocks bv) := by omega
    have h89 : 2 ^ (3 * circuitOdds (expandBlocks bu ++ expandBlocks bv)) <
        3 ^ (2 * circuitOdds (expandBlocks bu ++ expandBlocks bv)) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num : 2 ^ 3 < 3 ^ 2) (by omega)
    have hle2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    omega
  have hdiscX0 : PrefixDiscrepancyLe (circuitOdds (expandBlocks bu ++ expandBlocks bv))
      (circuitSteps (expandBlocks bu ++ expandBlocks bv)) 1 X :=
    christoffel_subword_disc_one (a := []) (b := M) huv (by simpa using heqXM)
  have hm := prefix_counts_lower_bound huv heqXM (by omega : n - 2 ≤ circuitOdds X) hα hβ
  have hcard : 2 ^ m ≤ (blockFlipSet b₁).card := by
    rw [blockFlipSet_card, ← expandBlocks_countOneOne]
    exact Nat.pow_le_pow_right (by norm_num) (le_trans hm (min_le_left _ _))
  refine ⟨(blockFlipSet b₁).image (fun X' => X' ++ M), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun p q h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hflX', hKX', hSX'⟩ := blockFlipSet_mem_facts b₁ X' hX'mem
    have hdiscX' : PrefixDiscrepancyLe (circuitOdds (expandBlocks bu ++ expandBlocks bv))
        (circuitSteps (expandBlocks bu ++ expandBlocks bv)) 1 X' := by
      intro p r hpr
      have h := blockFlipSet_disc_preserved h32 b₁ [] (by
        intro p₀ r₀ h₀; simpa [circuitSteps, circuitOdds] using hdiscX0 p₀ r₀ h₀) X' hX'mem p r hpr
      simpa [circuitSteps, circuitOdds] using h
    have hdiscNil : PrefixDiscrepancyLe (circuitOdds (expandBlocks bu ++ expandBlocks bv))
        (circuitSteps (expandBlocks bu ++ expandBlocks bv)) 1 [] := by
      intro p r hpr
      have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
      subst hp; simp [circuitSteps, circuitOdds]
    have hflNil : FlatWord ([] : List Circuit) := fun _ h => by simp at h
    have hle : circuitOdds X + circuitOdds ([] : List Circuit) ≤
        circuitOdds (expandBlocks bv) := by
      change circuitOdds X + 0 ≤ _; omega
    have hgap' : (circuitOdds (expandBlocks bu ++ expandBlocks bv) ^ 9 + 1) *
        (4 + 32 * circuitOdds (expandBlocks bu ++ expandBlocks bv) * 2 ^ (1 + 1)) <
        3 ^ (circuitOdds (expandBlocks bv) - (circuitOdds X + circuitOdds ([] : List Circuit))) := by
      have hsub : d ≤ circuitOdds (expandBlocks bv) - (circuitOdds X + circuitOdds ([] : List Circuit)) := by
        change d ≤ circuitOdds (expandBlocks bv) - (circuitOdds X + 0); omega
      exact lt_of_lt_of_le hgap (Nat.pow_le_pow_right (by norm_num) hsub)
    have hcl : BoundedDiscrepancyClass 1 (X' ++ M) :=
      ⟨expandBlocks bu, expandBlocks bv, X, X', M, [], [], huv, hlt_v, heq,
        hflX', hflNil, hKX', hSX', rfl, rfl, hK4, le_rfl, hdiscX', hdiscNil, hle, hgap',
        by simp⟩
    exact ⟨hcl, by rw [heqXM, odds_append, odds_append, hKX'],
      by rw [heqXM, steps_append, steps_append, hSX'],
      fun x => bounded_discrepancy_class_no_cycle hcl⟩

end ClassesAndCardinality

/-! ## Section 5: Sharp Ceiling of the `0 < |R| < D` Residue Mechanism (Pillar 2) -/

section ResidueWall

/-- Exact closed form of `flatDefectWeight` on the extremal word `(1,1)^α ++ (2,1)^β`:
`flatDefectWeight (replicate α ⟨1,1⟩ ++ replicate β ⟨2,1⟩) = 4^α · (9^β - 8^β)`. -/
theorem flatDefectWeight_extremal_max (α β : ℕ) :
    flatDefectWeight (List.replicate α (⟨1, 1⟩ : Circuit) ++ List.replicate β ⟨2, 1⟩) =
      4 ^ α * (9 ^ β - 8 ^ β) := by
  induction α with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, pow_zero, one_mul]
    induction β with
    | zero => simp [flatDefectWeight]
    | succ b ih =>
      have hK : circuitOdds (List.replicate b (⟨2, 1⟩ : Circuit)) = 2 * b := by
        clear ih
        induction b with
        | zero => rfl
        | succ k ihk =>
          rw [List.replicate_succ]
          change circuitOdds ([⟨2, 1⟩] ++ List.replicate k ⟨2, 1⟩) = 2 * (k + 1)
          rw [odds_append, ihk]; change 2 + 2 * k = 2 * (k + 1); omega
      rw [List.replicate_succ]
      simp only [flatDefectWeight, ↓reduceIte, hK, ih]
      have hle : 8 ^ b ≤ 9 ^ b := Nat.pow_le_pow_left (by norm_num) b
      have h3 : 3 ^ (2 * b) = 9 ^ b := by rw [pow_mul]; norm_num
      rw [h3]
      zify [hle, Nat.pow_le_pow_left (by norm_num : 8 ≤ 9) (b + 1)]
      ring
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [flatDefectWeight, show (⟨1, 1⟩ : Circuit) ≠ ⟨2, 1⟩ by decide, ↓reduceIte,
      zero_add, ih, pow_succ']
    ring

/-- **Global maximizer of `flatDefectWeight`.** Every flat word with `α` circuits `(1,1)` and
`β` circuits `(2,1)` satisfies `flatDefectWeight w ≤ 4^α · (9^β - 8^β)`, achieved with equality
by `(1,1)^α ++ (2,1)^β`. -/
theorem flatDefectWeight_le_extremal_max {w : List Circuit} (hw : FlatWord w) :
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

/-- **Hard `K(v)` wall for `redB`.** On ANY straddling pair (`2^S < 2 · 3^K`), for ANY prefix
`X` with `K(v) ≤ K(X)` and ANY rewrite `X'` with `defectZ X ≤ defectZ X'` (including both the
identity `X' = X` and the extremal word `X_max`), `cutDenZ (u ++ v) < redB u [] X X'`. -/
theorem redB_window_ceiling_wall {u v X X' : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK4 : 4 ≤ circuitOdds (u ++ v))
    (hwin : circuitOdds v ≤ circuitOdds X)
    (hge : defectZ X ≤ defectZ X') :
    cutDenZ (u ++ v) < redB u [] X X' := by
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hDu := straddling_pair_cutDenZ_u_gt_one huv hlt_w hlt_v hK4
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hDlt : cutDenZ (u ++ v) < (3 : ℤ) ^ circuitOdds (u ++ v) := by
    unfold cutDenZ
    have : (2 : ℤ) ^ circuitSteps (u ++ v) < 2 * 3 ^ circuitOdds (u ++ v) := by exact_mod_cast hup
    linarith
  have hpow : 2 * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      6 * (3 : ℤ) ^ (circuitOdds ([] : List Circuit) + circuitOdds X + circuitOdds u - 1) := by
    have hk : circuitOdds (u ++ v) ≤
        (circuitOdds ([] : List Circuit) + circuitOdds X + circuitOdds u - 1) + 1 := by
      rw [odds_append]; change circuitOdds u + circuitOdds v ≤ 0 + circuitOdds X + circuitOdds u - 1 + 1
      omega
    have h1 : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        3 ^ ((circuitOdds ([] : List Circuit) + circuitOdds X + circuitOdds u - 1) + 1) :=
      pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ] at h1
    linarith
  have hterm2 : (0 : ℤ) ≤ (2 : ℤ) ^ (circuitSteps ([] : List Circuit) + 3) *
      cutDenZ u * (defectZ X' - defectZ X) := by
    have : 0 ≤ defectZ X' - defectZ X := by linarith
    have : 0 ≤ cutDenZ u := by omega
    positivity
  unfold redB
  have h3pos : (0 : ℤ) < 3 ^ circuitOdds (u ++ v) := by positivity
  linarith

/-- **Hard `K(v)` wall for `redTwo` (impossibility of 100% whole-word exclusion via `|redTwo| < D`).**
On ANY straddling pair (`2^S < 2 · 3^K`) with `4 ≤ K`, for ANY two-window split
`u ++ v = X ++ M ++ Y` with `K(v) ≤ K(X) + K(Y)` (equivalently `K(M) ≤ K(u)`) and ANY rewrites
with `defectZ X ≤ defectZ X'` and `defectZ Y ≤ defectZ Y'` (including the identity `X' = X, Y' = Y`),
`cutDenZ (u ++ v) < redTwo u X X' Y Y'`. -/
theorem redTwo_window_ceiling_wall {u v X X' M Y Y' : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M ++ Y)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hK4 : 4 ≤ circuitOdds (u ++ v))
    (hwin : circuitOdds v ≤ circuitOdds X + circuitOdds Y)
    (hgeX : defectZ X ≤ defectZ X') (hgeY : defectZ Y ≤ defectZ Y') :
    cutDenZ (u ++ v) < redTwo u X X' Y Y' := by
  obtain ⟨hKu, -, -, -⟩ := sp_counts huv
  have hDu := straddling_pair_cutDenZ_u_gt_one huv hlt_w hlt_v hK4
  have hup := straddling_pair_two_pow_lt_two_mul_three_pow huv hlt_v
  have hDlt : cutDenZ (u ++ v) < (3 : ℤ) ^ circuitOdds (u ++ v) := by
    unfold cutDenZ
    have : (2 : ℤ) ^ circuitSteps (u ++ v) < 2 * 3 ^ circuitOdds (u ++ v) := by exact_mod_cast hup
    linarith
  -- Lower bound `3^K(Y) ≤ 2 * 2^S(Y)` from `christoffel_split_pow_le` on prefix `X ++ M`!
  have h2SYlo : (3 : ℤ) ^ circuitOdds Y ≤ 2 * (2 : ℤ) ^ circuitSteps Y := by
    have hpre := (christoffel_split_pow_le huv heq hlt_w.le).1
    have hSw : circuitSteps (u ++ v) = circuitSteps (X ++ M) + circuitSteps Y := by
      rw [heq, steps_append]
    have h1 : 3 ^ circuitOdds Y * 2 ^ circuitSteps (X ++ M) ≤
        2 * 2 ^ circuitSteps Y * 2 ^ circuitSteps (X ++ M) := by
      calc 3 ^ circuitOdds Y * 2 ^ circuitSteps (X ++ M)
          = 2 ^ circuitSteps (X ++ M) * 3 ^ circuitOdds Y := by ring
        _ ≤ 2 * 2 ^ circuitSteps (u ++ v) := hpre
        _ = 2 * 2 ^ circuitSteps Y * 2 ^ circuitSteps (X ++ M) := by
            rw [hSw, pow_add]; ring
    exact_mod_cast Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hterm1 : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      6 * (2 : ℤ) ^ circuitSteps Y * 3 ^ (circuitOdds X + circuitOdds u - 1) := by
    have hpow : (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        3 ^ circuitOdds Y * (3 * 3 ^ (circuitOdds X + circuitOdds u - 1)) := by
      rw [← pow_succ', ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      rw [odds_append]; omega
    have h3pos : (0 : ℤ) ≤ 3 * 3 ^ (circuitOdds X + circuitOdds u - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2SYlo h3pos
    linarith
  have hterm2 : (0 : ℤ) ≤ 8 * cutDenZ u *
      ((2 : ℤ) ^ circuitSteps Y * (defectZ X' - defectZ X) +
        3 ^ circuitOdds X * (defectZ Y' - defectZ Y)) := by
    have : 0 ≤ defectZ X' - defectZ X := by linarith
    have : 0 ≤ defectZ Y' - defectZ Y := by linarith
    have : 0 ≤ cutDenZ u := by omega
    positivity
  unfold redTwo
  linarith

/-- **Master Wall Theorem (`wave23a_residue_bound_wall`).** Combines the exact theoretical ceiling
of the `u`-form `0 < |R| < D` mechanism:
1. For EVERY straddling pair (`4 ≤ K`), `K(X) + K(Y) ≥ K(v)` forces `D < redTwo` (and `D < redB`)
   even at zero perturbation — so the `u`-form residue mechanism can NEVER reach 100% of `K`.
2. Even strictly below `K(v)`, deleting the bounded-discrepancy hypothesis allows `X_max` to
   breach `|redB| < D`: explicit straddling witness at `(29, 46)` (`K(X) = 8 < K(v) = 12`) with
   `redB u [] X X < D < redB u [] X X_max`. -/
theorem wave23a_residue_bound_wall :
    (∀ {u v X M Y : List Circuit}, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v → u ++ v = X ++ M ++ Y →
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) →
      2 ^ circuitSteps v < 3 ^ circuitOdds v → 4 ≤ circuitOdds (u ++ v) →
      circuitOdds v ≤ circuitOdds X + circuitOdds Y →
      cutDenZ (u ++ v) < redTwo u X X Y Y) ∧
    (∃ (u v X Xmax b : List Circuit),
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      u ++ v = X ++ b ∧ FlatWord Xmax ∧
      circuitOdds Xmax = circuitOdds X ∧ circuitSteps Xmax = circuitSteps X ∧
      circuitOdds X < circuitOdds v ∧
      redB u [] X X < cutDenZ (u ++ v) ∧ cutDenZ (u ++ v) < redB u [] X Xmax) := by
  refine ⟨fun huv heq hlt_w hlt_v hK4 hwin =>
    redTwo_window_ceiling_wall huv heq hlt_w hlt_v hK4 hwin le_rfl le_rfl, ?_⟩
  let u0 : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  let v12 : List Circuit := u0 ++ u0 ++ [⟨2, 1⟩]
  let u17 : List Circuit := u0 ++ v12
  have huv0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u0 v12 :=
    StandardPair.left (StandardPair.left (StandardPair.right (StandardPair.right .base)))
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u17 v12 := StandardPair.right huv0
  let X : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩]
  let Xmax : List Circuit := [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  let b : List Circuit := [⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] ++ v12
  refine ⟨u17, v12, X, Xmax, b, huv, by decide, by decide, rfl, by unfold FlatWord; decide,
    by decide, by decide, by decide, by decide, by decide⟩

end ResidueWall

/-! ## Section 6: Mandatory Wave 17F Tests 8, 9, and 10 -/

section Tests8to10

private def sbSig' : List Bool → ℕ × ℕ → ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [], a, b => (a, b)
  | false :: p, a, b => sbSig' p a (a.1 + b.1, a.2 + b.2)
  | true :: p, a, b => sbSig' p (a.1 + b.1, a.2 + b.2) b

private def rlPath' (l : List (Bool × ℕ)) : List Bool :=
  l.flatMap (fun q => List.replicate q.2 q.1)

private theorem sbPair_standard' (p : List Bool) {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    StandardPair u₀ v₀ (Collatz.Wave16D.sbPair p u v).1 (Collatz.Wave16D.sbPair p u v).2 := by
  induction p generalizing u v with
  | nil => exact h
  | cons m p ih =>
    cases m
    · exact ih (.left h)
    · exact ih (.right h)

private theorem sbPair_sig' (p : List Bool) (u v : List Circuit) :
    sbSig' p (circuitOdds u, circuitSteps u) (circuitOdds v, circuitSteps v) =
      ((circuitOdds (Collatz.Wave16D.sbPair p u v).1,
          circuitSteps (Collatz.Wave16D.sbPair p u v).1),
        (circuitOdds (Collatz.Wave16D.sbPair p u v).2,
          circuitSteps (Collatz.Wave16D.sbPair p u v).2)) := by
  induction p generalizing u v with
  | nil => rfl
  | cons m p ih =>
    cases m
    · simp only [sbSig', Collatz.Wave16D.sbPair]
      rw [← ih u (u ++ v), odds_append, steps_append]
    · simp only [sbSig', Collatz.Wave16D.sbPair]
      rw [← ih (u ++ v) v, odds_append, steps_append]

private theorem convergent_pair_data (p : List Bool) {Ku Su Kv Sv : ℕ}
    (hsig : sbSig' (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922) :
    ∃ u v : List Circuit,
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds u = Ku ∧ circuitOdds v = Kv ∧
      circuitOdds (u ++ v) = Ku + Kv ∧ circuitSteps (u ++ v) = Su + Sv ∧
      3 ^ (Ku + Kv) < 2 ^ (Su + Sv) ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v := by
  have h := sbPair_sig' (true :: p) [(⟨1, 1⟩ : Circuit)] [(⟨2, 1⟩ : Circuit)]
  have e1 : (circuitOdds [(⟨1, 1⟩ : Circuit)], circuitSteps [(⟨1, 1⟩ : Circuit)]) = (1, 2) := rfl
  have e2 : (circuitOdds [(⟨2, 1⟩ : Circuit)], circuitSteps [(⟨2, 1⟩ : Circuit)]) = (2, 3) := rfl
  rw [e1, e2, hsig] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩]
      (Collatz.Wave16D.sbPair (true :: p) [⟨1, 1⟩] [⟨2, 1⟩]).1
      (Collatz.Wave16D.sbPair (true :: p) [⟨1, 1⟩] [⟨2, 1⟩]).2 :=
    sbPair_standard' p .base
  refine ⟨_, _, sbPair_standard' (true :: p) .base, hblk, h1.symm, h3.symm, ?_, ?_,
    sign_pos_of_enclosure' hpos, ?_⟩
  · rw [odds_append, ← h1, ← h3]
  · rw [steps_append, ← h2, ← h4]
  · rw [← h3, ← h4]; exact sign_neg_of_enclosure' hneg

private theorem convergent_all_three_witnesses (p : List Bool) {Ku Su Kv Sv m1 m2X m2Y mb : ℕ}
    (hsig : sbSig' (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922)
    (hKv : 100000 ≤ Kv)
    (h1α : m1 * (Ku + Kv) + 3 * ((20 * Kv) / 21 - 2) * (Ku + Kv) ≤
      2 * ((20 * Kv) / 21 - 2) * (Su + Sv))
    (h1β : (m1 + 1) * (Ku + Kv) + ((20 * Kv) / 21 - 2) * (Su + Sv) ≤
      2 * ((20 * Kv) / 21 - 2) * (Ku + Kv))
    (h2αX : m2X * (Ku + Kv) + 3 * ((20 * Kv) / 41 - 2) * (Ku + Kv) ≤
      2 * ((20 * Kv) / 41 - 2) * (Su + Sv))
    (h2βX : (m2X + 1) * (Ku + Kv) + ((20 * Kv) / 41 - 2) * (Su + Sv) ≤
      2 * ((20 * Kv) / 41 - 2) * (Ku + Kv))
    (h2αY : (m2Y + 2) * (Ku + Kv) + 3 * ((20 * Kv) / 41 - 2) * (Ku + Kv) ≤
      2 * ((20 * Kv) / 41 - 2) * (Su + Sv))
    (h2βY : m2Y * (Ku + Kv) + ((20 * Kv) / 41 - 2) * (Su + Sv) ≤
      2 * ((20 * Kv) / 41 - 2) * (Ku + Kv))
    (hbgap : ((Ku + Kv) ^ 9 + 1) * (4 + 32 * (Ku + Kv) * 4) < 3 ^ 250)
    (hbα : mb * (Ku + Kv) + 3 * (Kv - 250 - 2) * (Ku + Kv) ≤
      2 * (Kv - 250 - 2) * (Su + Sv))
    (hbβ : (mb + 1) * (Ku + Kv) + (Kv - 250 - 2) * (Su + Sv) ≤
      2 * (Kv - 250 - 2) * (Ku + Kv)) :
    (∃ W : Finset (List Circuit), 2 ^ m1 ≤ W.card ∧
      ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ (m2X + m2Y) ≤ W.card ∧
      ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ mb ≤ W.card ∧
      ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  obtain ⟨u, v, huv, hblk, -, hKvEq, hK, hS, hsign, hlt_v⟩ := convergent_pair_data p hsig hpos hneg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, hcard, hW⟩ := wide_window_class_large (m := m1) huv hlt_v (by rw [hKvEq]; exact hKv)
      (by rw [hK, hS, hKvEq]; exact h1α) (by rw [hK, hS, hKvEq]; exact h1β)
    exact ⟨W, hcard, fun w hw => by
      obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
      exact ⟨hcl, hKw.trans hK, hSw.trans hS, by rw [hKw, hSw, hK, hS]; exact hsign, hno⟩⟩
  · obtain ⟨W, hcard, hW⟩ := sharp_two_window_class_large (mX := m2X) (mY := m2Y) huv hlt_v
      (by rw [hKvEq]; exact hKv)
      (by rw [hK, hS, hKvEq]; exact h2αX) (by rw [hK, hS, hKvEq]; exact h2βX)
      (by rw [hK, hS, hKvEq]; exact h2αY) (by rw [hK, hS, hKvEq]; exact h2βY)
    exact ⟨W, hcard, fun w hw => by
      obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
      exact ⟨hcl, hKw.trans hK, hSw.trans hS, by rw [hKw, hSw, hK, hS]; exact hsign, hno⟩⟩
  · obtain ⟨W, hcard, hW⟩ := block_flip_bounded_discrepancy_large (d := 250) (m := mb) huv hblk
      (by rw [hK, hS]; exact hsign) hlt_v (by omega) (by omega)
      (by rw [hK]; exact hbgap) (by rw [hK, hS, hKvEq]; exact hbα) (by rw [hK, hS, hKvEq]; exact hbβ)
    exact ⟨W, hcard, fun w hw => by
      obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
      exact ⟨hcl, hKw.trans hK, hSw.trans hS, by rw [hKw, hSw, hK, hS]; exact hsign, hno⟩⟩

/-- **Wave 17F Tests 8 and 10 — Positive-sign non-vacuity and exponential cardinality gain at
`q_13`, `q_15`, `q_19`, and `q_21`.**
* `q_13` (`K = 190,537`): `≥ 2^17995` (`WideWindowClass`, 55.6%), `≥ 2^18432` (`SharpTwoWindowClass`,
  56.9%), `≥ 2^18852` (`BoundedDiscrepancyClass 1`, 58.2%) — vs Wave 20B's `2^9447` (29.2%).
* `q_15` (`K = 10,781,274`): `≥ 2^1713933` (93.6%), `≥ 2^1755734` (95.8%), `≥ 2^1799587` (98.2%).
* `q_19` (`K = 397,573,379`): `≥ 2^36516818` (54.1%), `≥ 2^37407470` (55.4%), `≥ 2^38342616`
  (56.8%) — vs Wave 20B's `2^19171329` (28.4%).
* `q_21` (`K = 6,586,818,670`): `≥ 2^1001626204` (89.5%), `≥ 2^1026056108` (91.7%),
  `≥ 2^1051707471` (94.0%) — vs Wave 20B's `2^525853757` (47.0%), doubling the exponent and
  breaking `2^(10^9)`. -/
theorem wave23a_convergent_witnesses_q13_q15_q19_q21 :
    -- q_13 = 79335 + 111202 = 190537
    ((∃ W : Finset (List Circuit), 2 ^ 17995 ≤ W.card ∧
        ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = 79335 + 111202 ∧
          circuitSteps w = 125743 + 176251 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ (9217 + 9215) ≤ W.card ∧
        ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = 79335 + 111202 ∧
          circuitSteps w = 125743 + 176251 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ 18852 ≤ W.card ∧
        ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = 79335 + 111202 ∧
          circuitSteps w = 125743 + 176251 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x)) ∧
    -- q_15 = 190537 + 10590737 = 10781274
    ((∃ W : Finset (List Circuit), 2 ^ 1713933 ≤ W.card ∧
        ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = 190537 + 10590737 ∧
          circuitSteps w = 301994 + 16785921 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ (877868 + 877866) ≤ W.card ∧
        ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = 190537 + 10590737 ∧
          circuitSteps w = 301994 + 16785921 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ 1799587 ≤ W.card ∧
        ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = 190537 + 10590737 ∧
          circuitSteps w = 301994 + 16785921 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x)) ∧
    -- q_19 = 171928773 + 225644606 = 397573379
    ((∃ W : Finset (List Circuit), 2 ^ 36516818 ≤ W.card ∧
        ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = 171928773 + 225644606 ∧
          circuitSteps w = 272500658 + 357638239 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ (18703736 + 18703734) ≤ W.card ∧
        ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = 171928773 + 225644606 ∧
          circuitSteps w = 272500658 + 357638239 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ 38342616 ≤ W.card ∧
        ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = 171928773 + 225644606 ∧
          circuitSteps w = 272500658 + 357638239 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x)) ∧
    -- q_21 = 397573379 + 6189245291 = 6586818670
    ((∃ W : Finset (List Circuit), 2 ^ 1001626204 ≤ W.card ∧
        ∀ w ∈ W, WideWindowClass w ∧ circuitOdds w = 397573379 + 6189245291 ∧
          circuitSteps w = 630138897 + 9809721694 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ (513028055 + 513028053) ≤ W.card ∧
        ∀ w ∈ W, SharpTwoWindowClass w ∧ circuitOdds w = 397573379 + 6189245291 ∧
          circuitSteps w = 630138897 + 9809721694 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x) ∧
      (∃ W : Finset (List Circuit), 2 ^ 1051707471 ≤ W.card ∧
        ∀ w ∈ W, BoundedDiscrepancyClass 1 w ∧ circuitOdds w = 397573379 + 6189245291 ∧
          circuitSteps w = 630138897 + 9809721694 ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
          ∀ x : ℕ, ¬ CircuitPath x w x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact convergent_all_three_witnesses
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact convergent_all_three_witnesses
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact convergent_all_three_witnesses
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact convergent_all_three_witnesses
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

/-- **Test 10 — Global two-swap criterion holds at `q_13`, `q_15`, `q_19`, and `q_21`.**
At each of these four convergents, every disjoint two-swap neighbour (at ANY two positions in
`u ++ v`) is excluded by `christoffel_two_swap_no_cycle` with `L = 250`. -/
theorem wave23a_two_swap_convergent_witnesses :
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      circuitOdds (u ++ v) = 79335 + 111202 ∧ circuitSteps (u ++ v) = 125743 + 176251 ∧
      2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ 250 ∧
      circuitOdds u + 3 * 250 + 6 ≤ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      circuitOdds (u ++ v) = 190537 + 10590737 ∧ circuitSteps (u ++ v) = 301994 + 16785921 ∧
      2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ 250 ∧
      circuitOdds u + 3 * 250 + 6 ≤ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      circuitOdds (u ++ v) = 171928773 + 225644606 ∧
      circuitSteps (u ++ v) = 272500658 + 357638239 ∧
      2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ 250 ∧
      circuitOdds u + 3 * 250 + 6 ≤ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      circuitOdds (u ++ v) = 397573379 + 6189245291 ∧
      circuitSteps (u ++ v) = 630138897 + 9809721694 ∧
      2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ 250 ∧
      circuitOdds u + 3 * 250 + 6 ≤ circuitOdds v) := by
  have key : ∀ (p : List Bool) {Ku Su Kv Sv : ℕ},
      sbSig' (true :: p) (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)) →
      (Ku + Kv) * 1098612288668109691395245236923 <
        (Su + Sv) * 693147180559945309417232121458 →
      Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922 →
      2000 * ((Ku + Kv) ^ 9 + 1) < 3 ^ 250 →
      Ku + 3 * 250 + 6 ≤ Kv →
      ∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
        2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
        circuitOdds (u ++ v) = Ku + Kv ∧ circuitSteps (u ++ v) = Su + Sv ∧
        2000 * (2 : ℤ) ^ circuitSteps (u ++ v) < cutDenZ (u ++ v) * 3 ^ 250 ∧
        circuitOdds u + 3 * 250 + 6 ≤ circuitOdds v := by
    intro p Ku Su Kv Sv hsig hpos hneg h2000 hbal
    obtain ⟨u, v, huv, -, hKu, hKv, hK, hS, hsign, hlt_v⟩ := convergent_pair_data p hsig hpos hneg
    have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rw [hK, hS]; exact hsign
    have hDpos : 0 < cutDenZ (u ++ v) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
      linarith
    have hpade := pos_sign_gap_bound (by omega : 2 ≤ circuitOdds (u ++ v)) hlt_w
    have h2000Z : 2000 * (((circuitOdds (u ++ v) : ℤ)) ^ 9 + 1) < (3 : ℤ) ^ 250 := by
      rw [hK]; exact_mod_cast h2000
    refine ⟨u, v, huv, hlt_v, hK, hS, ?_, by rw [hKu, hKv]; exact hbal⟩
    calc 2000 * (2 : ℤ) ^ circuitSteps (u ++ v)
        ≤ 2000 * (((circuitOdds (u ++ v) : ℤ) ^ 9 + 1) * cutDenZ (u ++ v)) :=
          mul_le_mul_of_nonneg_left hpade (by norm_num)
      _ = (2000 * ((circuitOdds (u ++ v) : ℤ) ^ 9 + 1)) * cutDenZ (u ++ v) := by ring
      _ < (3 : ℤ) ^ 250 * cutDenZ (u ++ v) := mul_lt_mul_of_pos_right h2000Z hDpos
      _ = cutDenZ (u ++ v) * 3 ^ 250 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact key
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key
      (rlPath' [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)])
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem dfits_mk' {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Wave 17F Test 9a (Christoffel anchor deletion).** Weakening `StandardPair` to `FlatWord`
in `two_window_dcycle_offset_bound` admits a certified `3n + 5` cycle through `29` on
`((1,1)(2,1))^4` that strictly violates the two-window offset bound (`30536304615 > 786432000`). -/
theorem wave23a_anchor_deletion_witness :
    ∃ (u v X X' M Y Y' : List Circuit),
      FlatWord u ∧ FlatWord v ∧ u ++ v = X ++ M ++ Y ∧
      circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
      circuitOdds Y' = circuitOdds Y ∧ circuitSteps Y' = circuitSteps Y ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      DPath 5 29 (X' ++ M ++ Y') 29 ∧ Nat.Coprime 29 5 ∧
      |defectZ X' - defectZ X| ≤ 6 ∧ |defectZ Y' - defectZ Y| ≤ 0 ∧
      ¬ (cutDenZ (u ++ v) * 3 ^ circuitOdds v ≤
        (5 : ℤ) * ((2 : ℤ) ^ circuitSteps (u ++ v) *
          (2 * 2 ^ circuitSteps Y * 3 ^ circuitOdds X +
            16 * 2 ^ circuitSteps Y * 6 + 16 * 3 ^ circuitOdds X * 0))) := by
  refine ⟨[⟨2, 1⟩], [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩],
    [⟨2, 1⟩, ⟨1, 1⟩], [⟨1, 1⟩, ⟨2, 1⟩],
    [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩], [], [],
    by unfold FlatWord; decide, by unfold FlatWord; decide, rfl,
    by decide, by decide, rfl, rfl, by decide, ?_, by decide, by decide, by decide, by decide⟩
  exact .cons (dfits_mk' 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
    (.cons (dfits_mk' 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk' 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk' 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk' 23 17 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk' 29 7 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk' 23 17 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.cons (dfits_mk' 29 7 (by decide) (by decide) (by norm_num) (by norm_num)
                    (by decide))
                  (.nil 29))))))))

/-- **Wave 17F Test 9b (Window-cap deletion + `3n + 71515` control cycle).** Deleting the window
cap `K(X) + K(Y) < K(v)` on the `(17, 27)` straddling pair (`K(v) = 12 < K(X) = 17`) admits a
certified coprime `3n + 71515` cycle through `12,672,571` on a whole-word flat rearrangement AND
causes `cutDenZ (u ++ v) < redB u [] (u ++ v) X'` (destroying `|red| < D`). -/
theorem wave23a_window_cap_deletion_witness :
    ∃ (u v X' : List Circuit),
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      FlatWord X' ∧ circuitOdds X' = circuitOdds (u ++ v) ∧
      circuitSteps X' = circuitSteps (u ++ v) ∧
      circuitOdds v < circuitOdds X' ∧
      DPath 71515 12672571 X' 12672571 ∧ Nat.Coprime 12672571 71515 ∧
      cutDenZ (u ++ v) < redB u [] (u ++ v) X' := by
  let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  let v : List Circuit := u ++ u ++ [⟨2, 1⟩]
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v :=
    StandardPair.left (StandardPair.left (StandardPair.right (StandardPair.right .base)))
  let X' : List Circuit :=
    [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  refine ⟨u, v, X', huv, by decide, by decide, by unfold FlatWord; decide,
    by decide, by decide, by decide, ?_, by decide, by decide⟩
  exact .cons (dfits_mk' 9522307 6372043 (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide))
    (.cons (dfits_mk' 7159609 4796911 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk' 8099257 1807781 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk' 9156361 2042693 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk' 10345603 2306969 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.cons (dfits_mk' 7777081 5208559 (by decide) (by decide) (by norm_num) (by norm_num)
                (by decide))
              (.cons (dfits_mk' 8793913 1962149 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.cons (dfits_mk' 9937849 2216357 (by decide) (by decide) (by norm_num)
                    (by norm_num) (by decide))
                  (.cons (dfits_mk' 11224777 2502341 (by decide) (by decide) (by norm_num)
                      (by norm_num) (by decide))
                    (.cons (dfits_mk' 12672571 2824073 (by decide) (by decide) (by norm_num)
                        (by norm_num) (by decide))
                      (.nil 12672571))))))))))

/-- **Wave 17F Test 9c (Discrepancy-bound deletion).** On the `(29, 46)` straddling pair with
prefix `K(X) = 8 < K(v) = 12`, keeping `B = 1` discrepancy preserves `redB < D`
(`1,694,577,218,886 < 1,738,366,812,781`), whereas deleting the discrepancy cap allows `X_max`
to breach `D < redB` (`1,738,366,812,781 < 1,843,735,768,326`). -/
theorem wave23a_discrepancy_deletion_witness :
    ∃ (u v X Xmax b : List Circuit),
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧ 2 ^ circuitSteps v < 3 ^ circuitOdds v ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      u ++ v = X ++ b ∧ FlatWord Xmax ∧
      circuitOdds Xmax = circuitOdds X ∧ circuitSteps Xmax = circuitSteps X ∧
      circuitOdds X < circuitOdds v ∧
      redB u [] X X < cutDenZ (u ++ v) ∧ cutDenZ (u ++ v) < redB u [] X Xmax :=
  wave23a_residue_bound_wall.2

end Tests8to10

end Collatz.Wave23.TwoWindowAndDiscrepancyExclusions

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_defectZ_jump
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_redTwo_exact
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_reduced_dvd
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.straddling_pair_cutDenZ_u_gt_one
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redTwo_ne_zero
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redA_ne_zero_of_cutDenZ_u_gt_one
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redC_ne_zero_of_cutDenZ_u_gt_one
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redTwo_size
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_common_divisor_cap
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_no_cycle_of_size
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.two_window_dcycle_offset_bound
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.straddling_pair_two_pow_lt_two_mul_three_pow
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_suffix_two_pow_le
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.straddling_pair_slope_bound
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.flat_defect_weight_sharp_exp
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.straddling_pair_gap_sharp
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_two_window_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_95pct_window_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_sharp_two_window_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.bounded_discrepancy_flatDefectWeight_le
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_bounded_discrepancy_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_bounded_discrepancy_of_gap
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.christoffel_two_swap_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wide_window_class_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.sharp_two_window_class_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.bounded_discrepancy_class_no_cycle
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wide_window_class_no_cycle_rotations
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.sharp_two_window_class_no_cycle_rotations
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.bounded_discrepancy_class_no_cycle_rotations
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_classes_anchored_to_frozen_iter
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wide_window_class_large
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.sharp_two_window_class_large
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.block_flip_bounded_discrepancy_large
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.flatDefectWeight_extremal_max
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.flatDefectWeight_le_extremal_max
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redB_window_ceiling_wall
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.redTwo_window_ceiling_wall
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_residue_bound_wall
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_convergent_witnesses_q13_q15_q19_q21
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_two_swap_convergent_witnesses
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_anchor_deletion_witness
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_window_cap_deletion_witness
#print axioms Collatz.Wave23.TwoWindowAndDiscrepancyExclusions.wave23a_discrepancy_deletion_witness
