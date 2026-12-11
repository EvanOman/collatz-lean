import Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions

/-!
# Wave 24B — Non-Flat & Arbitrary-Parity-Word `SBState` Stern–Brocot Modular Descent & T13 `O(log K)` Arc Compression

Wave 24A (`Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions`) broke the linear `K(v)`
single-residue barrier via Stern–Brocot modular descent (`SBState`), reducing the required fixed
Christoffel tail to `O(log² K)` (`M = 729` at `q_13` through `M = 3,017` at `q_23`), **but only
for flat words (`FlatWord`, rises `k_i ∈ {1, 2}`, falls `l_i = 1`)** and using the universal
exponent-9 Padé factor `K^9 + 1` on every direction flip.

This module generalizes Stern–Brocot modular descent **beyond flat words to ARBITRARY Collatz
circuit/parity words** (`k_i ≥ 1, l_i ≥ 1` unrestricted — ZERO `FlatWord` hypothesis!) and
compresses the fixed Christoffel arc `M` by **`4.3×–7.1×`** via Theory Track T13's exponent-1
continued-fraction window `1 / (82 K)` (valid through `K ≤ 10^105`):

1. **T13 Exponent-1 Two-Sided Gap Bound & Compressed `SBState` Descent (Section 1):**
   - `two_sided_gap_bound_t13`: `3^K ≤ (82 K + 1) · |2^S - 3^K|` for every `1 ≤ S` and
     `1 ≤ K ≤ 10^105` (derived directly from T13's `two_log_window_sharp_nat`), replacing
     Wave 24A's `K^9 + 1` factor on every `L ↔ R` direction flip.
   - `sbState_descend_t13_a0` & `sbState_refute_t13_all_M`: T13-powered `a = 0` and all-`M`
     descent refutations, slashing the fixed Christoffel arc from `M = 729 → 141` at `q_13`
     (`5.17×`), `960 → 178` at `q_15` (`5.39×`), `1,865 → 264` at `q_19` (`7.06×`), `2,211 → 312`
     at `q_21` (`7.09×`), `2,602 → 610` at Eliahou's unique `< q_23` signature `q_21 + q_22`
     (`4.27×`), and `3,017 → 640` at `q_23` (`4.71×`).

2. **General Non-Flat `defectZ` Algebra & Sharp Universal Bounds (Section 2 — NO `FlatWord`!):**
   - `defectZ_eq_circuitOffset_sub_cutDenZ`: exact universal identity
     `defectZ w = (circuitOffset w : ℤ) - cutDenZ w` for EVERY `w : List Circuit`.
   - **Sub-Pillar 1A (Arbitrary Non-Flat Bounded Discrepancy):** Under `PrefixDiscrepancyLe24 K S B X'`
     and `∀ c ∈ X', 1 ≤ c.rise` (arbitrary rises `k_i ≥ 1` and arbitrary falls `l_i ≥ 1`!),
     `|defectZ X'| ≤ (K(X') + 1) · 2^(B + 1) · 3^K(X')` (`nonflat_bounded_disc_defectZ_bound`).
   - **Sub-Pillar 1B (COMPLETELY UNRESTRICTED Arbitrary Circuit Words — ZERO flatness, ZERO rise
     cap, ZERO fall cap, ZERO discrepancy cap!):** For EVERY `X' : List Circuit` with
     `∀ c ∈ X', 1 ≤ c.fall`, we prove the sharp 4-line universal theorem
     `2 · circuitOffset X' ≤ 2^(S(X') - K(X')) · 3^K(X')`
     (`nonflat_unrestricted_circuitOffset_bound`), yielding
     `|defectZ X'| ≤ 2^(S(X') - K(X')) · 3^K(X') ≤ 12 · 3^((137 · K(X')) / 100)` on any
     Christoffel-matched prefix (`nonflat_unrestricted_defectZ_bound`,
     `nonflat_unrestricted_exp_bound`). Because `log₃(9 / 2) = 2 - log₃ 2 ≈ 1.36907`, this
     yields a **`60.8%–71.7%` linear-density exclusion** of **100% of arbitrary circuit words**
     (within `1.3%` of the sharp `1 / (2 - log₃ 2) ≈ 73.04%` ceiling)!

3. **Non-Flat `redGen` / `redGenV` & Dual-Mode (`u`-Form and `v`-Form) `SBState` Entry (Section 3):**
   - Dividing `redB u [] X X'` by `2` gives
     `redGen u X X' = 3^(K(X) + K(u)) + 4 · D(u) · (defectZ X' - defectZ X)`,
     while Wave 24A's `standardFlatPair_det_v_exact` yields the symmetric `v`-form
     `redGenV v X X' = -3^(K(X) + K(v)) + 4 · D(v) · (defectZ X' - defectZ X)`.
   - Both enter Wave 24A's exact `SBState` invariant at `M = K(Mw) - 1` (`isL = true` and
     `isL = false` respectively) with **zero `FlatWord X'` assumption**
     (`sbState_init_nonflat_L`, `sbState_init_nonflat_R`), driving both
     `sb_descent_nonflat_bounded_disc_no_dcycle` / `sb_descent_nonflat_bounded_disc_a0_no_cycle`
     and `sb_descent_nonflat_unrestricted_a0_no_cycle`.

4. **Arbitrary-Position Subword-Anchor Theorems & Frozen `Collatz.iter` Anchoring (Section 4):**
   - By cyclic rotation invariance of `CircuitPath` on arbitrary valid `List Circuit`
     (`no_cycle_rotation_power_closed_nonflat`), ANY Collatz cycle word `w = A ++ Mw ++ B`
     containing the Christoffel subword `Mw` **anywhere** inside its period is excluded — both
     under `B`-discrepancy on `B ++ A` (`nonflat_bounded_disc_subword_anywhere_no_cycle`) and
     under **completely unrestricted** non-flat parity on `A, B`
     (`nonflat_unrestricted_subword_anywhere_no_cycle`), anchored directly to frozen `Collatz.iter`
     for all rotations and powers (`wave24b_classes_anchored_to_frozen_iter`).

5. **Strictly Non-Flat Exponential Cardinality, Honest Wall, and Mandatory Wave 17F Tests 8–10
   (Sections 5–6):**
   - Strictly non-flat (`¬ FlatWord w`) `B = 1` block-substitution family (`[⟨1,1⟩,⟨2,1⟩] ↦ [⟨3,2⟩]`)
     reaching `99.925%`–`99.9999995%` (`≥ 2^23,369,453,187` strictly non-flat words at `q_23`).
   - Strictly non-flat (`¬ FlatWord w`) unrestricted run-length family (`bitsToCircuits`)
     reaching **`60.8%–71.7%`** (`≥ 2^27,954,637,703` strictly non-flat words at Eliahou `q_21 + q_22`,
     **`≥ 2^55,909,275,434`** strictly non-flat words at `q_23`!).
   - Certified non-flat `3n + d` hypothesis-deletion witnesses (Test 9) and explicit two-part
     `wave24b_honest_wall` (sharpness of the `1 / (2 - log₃ 2) ≈ 73.04%` unrestricted ceiling and
     impossibility of `M = 0` inside `SBState` alone).

Nothing here proves or refutes `Collatz.Conjecture`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace Collatz.Wave24.NonFlatSBDescentAndGeneralCycles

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
open Collatz.Wave24.SmallQuotientAndSemiconvergentExclusions

/-! ## Section 0: Shared Private Arithmetic & StandardPair Helpers -/

section Helpers

private theorem sp_counts_24b {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

private theorem sp_flat_24b {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : FlatWord u ∧ FlatWord v := by
  induction h with
  | base =>
    exact ⟨fun c hc => Or.inl (List.mem_singleton.mp hc),
      fun c hc => Or.inr (List.mem_singleton.mp hc)⟩
  | left _ ih => exact ⟨ih.1, Collatz.Wave15D.flat_append_iff.mpr ih⟩
  | right _ ih => exact ⟨Collatz.Wave15D.flat_append_iff.mpr ih, ih.2⟩

private theorem cutDenZ_coprime_smooth_24b {w : List Circuit} (hK : 0 < circuitOdds w)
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

private theorem cutDenZ_coprime_three_24b {w : List Circuit} (hK : 0 < circuitOdds w)
    (hS : 0 < circuitSteps w) (j : ℕ) : IsCoprime (cutDenZ w) ((3 : ℤ) ^ j) := by
  simpa using cutDenZ_coprime_smooth_24b hK hS 0 j

private theorem cycle_dvd_defectZ_24b {x : ℕ} {w : List Circuit} (hp : CircuitPath x w x)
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

private theorem dcycle_dvd_defectZ_24b {d x : ℕ} {w : List Circuit} (hp : DPath d x w x) :
    cutDenZ w ∣ (d : ℤ) * defectZ w := by
  have h := dpath_cycle_identity hp
  refine ⟨(x : ℤ) - d, ?_⟩
  unfold defectZ cutDenZ
  linear_combination (-1 : ℤ) * h

private theorem circuitPath_valid {x y : ℕ} {w : List Circuit} (hp : CircuitPath x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit
      exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem dpath_valid {d x y : ℕ} {w : List Circuit} (hp : DPath d x w y) :
    ValidWord w := by
  induction hp with
  | nil => intro c hc; simp at hc
  | cons hfit _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hr, hf, _, _, _⟩ := hfit
      exact ⟨hr, hf⟩
    · exact ih c hmem

private theorem log23_enclosure_30_24b :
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

private theorem sign_pos_of_enclosure_24b {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30_24b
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

private theorem two_pow_lt_two_mul_three_pow_of_enclosure_24b {S K : ℕ} (hS : 1 ≤ S)
    (h : (S - 1) * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 2 * 3 ^ K := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30_24b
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

private theorem discrepancy_term_le_24b {K S B sp kp kx : ℕ} (hK : 0 < K)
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

private theorem christoffel_prefix_disc_one_24b {u v X M : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ M) :
    PrefixDiscrepancyLe24 (circuitOdds (u ++ v)) (circuitSteps (u ++ v)) 1 X := by
  intro p r hpr
  have h1 := (christoffel_prefix_height huv
    (show u ++ v = p ++ (r ++ M) by rw [heq, hpr, List.append_assoc])).2
  unfold kdet at h1
  have hZ : (circuitSteps p : ℤ) * circuitOdds (u ++ v) ≤
      (circuitOdds p : ℤ) * circuitSteps (u ++ v) + 1 * circuitOdds (u ++ v) := by linarith
  exact_mod_cast hZ

private theorem sbBuild_counts_ge_24b (p : List Bool) (u₀ v₀ : List Circuit) :
    circuitOdds u₀ ≤ circuitOdds (sbBuild p u₀ v₀).1 ∧
    circuitOdds v₀ ≤ circuitOdds (sbBuild p u₀ v₀).2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons m p ih =>
    cases m <;> simp only [sbBuild, odds_append] <;> omega

private theorem tightBounds_descend_24b {u₀ v₀ : List Circuit}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀) :
    ∀ p : List Bool, TightBounds (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2 → TightBounds u₀ v₀ := by
  intro p
  induction p with
  | nil => exact id
  | cons m p ih =>
    intro ht
    have hsp := sbBuild_standard p h0
    cases m
    · exact ih (tightBounds_step_left ht)
    · exact ih (tightBounds_step_right hsp ht)

end Helpers

/-! ## Section 1: T13 Exponent-1 Two-Sided Gap Bound & Compressed `SBState` Descent -/

section T13Descent

/-- **T13 exponent-1 two-sided gap bound (`1 ≤ K ≤ 10^105`).**
Replaces Wave 24A's universal Padé factor `K^9 + 1` by **`82 · K + 1`** across every convergent
past `q_200` (`K ≤ 10^105`), derived directly from T13's `two_log_window_sharp_nat`. -/
theorem two_sided_gap_bound_t13 {S K : ℕ} (hS : 1 ≤ S) (hK : 1 ≤ K) (hmax : K ≤ 10 ^ 105) :
    (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * |(2 : ℤ) ^ S - 3 ^ K| := by
  have hne : 2 ^ S ≠ 3 ^ K := by
    intro heq
    have h2 : 2 ^ S % 2 = 0 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
      rw [pow_succ]; omega
    have h3 : 3 ^ K % 2 = 1 := by
      clear heq h2 hK hmax
      induction K with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    omega
  have hT := two_log_window_sharp_nat S K (by omega) hmax
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h82K : (0 : ℝ) < 82 * (K : ℝ) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Negative sign: `2^S < 3^K`
    have hltR : (2 : ℝ) ^ S < (3 : ℝ) ^ K := by exact_mod_cast hlt
    have hlog : (S : ℝ) * Real.log 2 < (K : ℝ) * Real.log 3 := by
      have h := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow, Real.log_pow] at h
    rw [abs_of_neg (by linarith)] at hT
    have hexp : Real.exp ((K : ℝ) * Real.log 3 - S * Real.log 2) = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hadd := Real.add_one_le_exp ((K : ℝ) * Real.log 3 - S * Real.log 2)
    rw [hexp] at hadd
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have h1 : (1 + 1 / (82 * (K : ℝ))) * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ K := by
      rw [← le_div_iff₀ h2pos]; linarith
    have e : 82 * (K : ℝ) * (1 + 1 / (82 * (K : ℝ))) = 82 * (K : ℝ) + 1 := by field_simp
    have h2 : (82 * (K : ℝ) + 1) * (2 : ℝ) ^ S ≤ 82 * (K : ℝ) * (3 : ℝ) ^ K := by
      calc (82 * (K : ℝ) + 1) * (2 : ℝ) ^ S
          = 82 * (K : ℝ) * ((1 + 1 / (82 * (K : ℝ))) * (2 : ℝ) ^ S) := by rw [← mul_assoc, e]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h82K.le
    have hR : (3 : ℝ) ^ K ≤ (82 * (K : ℝ) + 1) * ((3 : ℝ) ^ K - (2 : ℝ) ^ S) := by
      have e2 : (82 * (K : ℝ) + 1) * ((3 : ℝ) ^ K - (2 : ℝ) ^ S) =
          82 * (K : ℝ) * (3 : ℝ) ^ K - (82 * (K : ℝ) + 1) * (2 : ℝ) ^ S + (3 : ℝ) ^ K := by ring
      rw [e2]; linarith
    have hZ : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * ((3 : ℤ) ^ K - 2 ^ S) := by exact_mod_cast hR
    have habs : |(2 : ℤ) ^ S - 3 ^ K| = (3 : ℤ) ^ K - 2 ^ S := by
      have hltZ : (2 : ℤ) ^ S < 3 ^ K := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; ring
    rwa [habs]
  · -- Positive sign: `3^K < 2^S`
    have hgtR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hgt
    have hlog : (K : ℝ) * Real.log 3 < (S : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log (by positivity) hgtR
      rwa [Real.log_pow, Real.log_pow] at h
    rw [abs_of_pos (by linarith)] at hT
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hadd := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - K * Real.log 3)
    rw [hexp] at hadd
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
    have h1 : (1 + 1 / (82 * (K : ℝ))) * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S := by
      rw [← le_div_iff₀ h3pos]; linarith
    have h2 : (3 : ℝ) ^ K / (82 * (K : ℝ)) ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
      have e : (1 + 1 / (82 * (K : ℝ))) * (3 : ℝ) ^ K =
          (3 : ℝ) ^ K + (3 : ℝ) ^ K / (82 * (K : ℝ)) := by ring
      linarith
    have h3 : (3 : ℝ) ^ K ≤ 82 * (K : ℝ) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
      have := (div_le_iff₀ h82K).mp h2; linarith
    have hR : (3 : ℝ) ^ K ≤ (82 * (K : ℝ) + 1) * ((2 : ℝ) ^ S - (3 : ℝ) ^ K) := by
      nlinarith
    have hZ : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * ((2 : ℤ) ^ S - 3 ^ K) := by exact_mod_cast hR
    have habs : |(2 : ℤ) ^ S - 3 ^ K| = (2 : ℤ) ^ S - 3 ^ K := by
      have hgtZ : (3 : ℤ) ^ K < 2 ^ S := by exact_mod_cast hgt
      exact abs_of_pos (by linarith)
    rwa [habs]

/-- Monotonicity of `n ↦ 3^n / (82 · n + 1)` for `1 ≤ n ≤ m`:
`(82 · m + 1) · 3^n ≤ (82 · n + 1) · 3^m`. -/
theorem three_pow_div_t13_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (82 * (m : ℤ) + 1) * (3 : ℤ) ^ n ≤ (82 * (n : ℤ) + 1) * (3 : ℤ) ^ m := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih =>
    have h1k : (1 : ℤ) ≤ k := by exact_mod_cast le_trans hn hnk
    have hstep : 82 * ((k + 1 : ℕ) : ℤ) + 1 ≤ 3 * (82 * (k : ℤ) + 1) := by push_cast; omega
    have h3n : (0 : ℤ) ≤ (3 : ℤ) ^ n := by positivity
    calc (82 * ((k + 1 : ℕ) : ℤ) + 1) * (3 : ℤ) ^ n
        ≤ (3 * (82 * (k : ℤ) + 1)) * (3 : ℤ) ^ n := mul_le_mul_of_nonneg_right hstep h3n
      _ = 3 * ((82 * (k : ℤ) + 1) * (3 : ℤ) ^ n) := by ring
      _ ≤ 3 * ((82 * (n : ℤ) + 1) * (3 : ℤ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (82 * (n : ℤ) + 1) * (3 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring

/-- Computable T13 Stern–Brocot descent tracker using the exponent-1 gap factor `82 · k + 1` on
every direction flip (and zero cost on every same-direction peel). -/
def sbDescentBoundT13 : List Bool → (ℕ × ℕ) → (ℕ × ℕ) → Bool → ℤ → ℤ → Bool × ℤ
  | [], _, _, isL, C, _ => (isL, C)
  | false :: p, a, b, isL, C, d =>
    if isL then sbDescentBoundT13 p a b true C d
    else
      let sig := sbSigBuild p a b
      sbDescentBoundT13 p a b true ((82 * ((sig.1.1 + sig.2.1 : ℕ) : ℤ) + 1) * (C + d)) d
  | true :: p, a, b, isL, C, d =>
    if isL then
      let sig := sbSigBuild p a b
      sbDescentBoundT13 p a b false ((82 * ((sig.1.1 + sig.2.1 : ℕ) : ℤ) + 1) * (C + d)) d
    else sbDescentBoundT13 p a b false C d

private theorem sbDescentBoundT13_ge (p : List Bool) (a b : ℕ × ℕ) (isL : Bool) (C d : ℤ)
    (hC : 0 ≤ C) (hd : 0 < d) : C ≤ (sbDescentBoundT13 p a b isL C d).2 := by
  induction p generalizing isL C with
  | nil => exact le_rfl
  | cons m p ih =>
    cases m
    · cases isL
      · simp only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte]
        have h1 : C ≤ (82 * (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) + 1) *
            (C + d) := by nlinarith
        exact le_trans h1 (ih true _ (by linarith))
      · exact ih true C hC
    · cases isL
      · exact ih false C hC
      · simp only [sbDescentBoundT13, ↓reduceIte]
        have h1 : C ≤ (82 * (((sbSigBuild p a b).1.1 + (sbSigBuild p a b).2.1 : ℕ) : ℤ) + 1) *
            (C + d) := by nlinarith
        exact le_trans h1 (ih false _ (by linarith))

/-- **T13-powered Stern–Brocot modular descent (`a = 0` regime, `K(top) ≤ 10^105`).**
Descends `SBState` along `sbBuild p u₀ v₀` replacing every `K^9 + 1` flip factor by `82 · K + 1`. -/
theorem sbState_descend_t13_a0 (p : List Bool) {u₀ v₀ : List Circuit}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    {isL : Bool} {M Meff : ℕ} {d C : ℤ}
    (hMle : M + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hMeff : Meff ≤ M) (hd : 0 < d)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (ht : TightBounds (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2)
    (hst : SBState (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2 isL M Meff d C) :
    let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
      (circuitOdds v₀, circuitSteps v₀) isL C d
    SBState u₀ v₀ res.1 M Meff d res.2 := by
  induction p generalizing isL C with
  | nil => exact hst
  | cons m p ih =>
    have hsp := sbBuild_standard p h0
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b hsp
    obtain ⟨hKu_ge, hKv_ge⟩ := sbBuild_counts_ge_24b p u₀ v₀
    have hsig := sbBuild_sig p u₀ v₀
    have hmax_sub : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 := by
      cases m <;> simp only [sbBuild, odds_append] at hmax ⊢ <;> omega
    have hmax_sum : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 := hmax_sub
    cases m
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_left ht
      cases isL
      · -- `R → L` flip at `(u', u' ++ v')` with T13 factor `82 · K(u' ++ v') + 1`
        have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
            (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)| :=
          two_sided_gap_bound_t13 (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sum
        have hst' := sbState_flip_R_to_L (by omega) (by omega)
          (by rw [odds_append]; omega) hMeff hd (by positivity)
          (abs_cutDenZ_le_three_pow ht'.1) hgap hst
        have hres := ih hmax_sub ht' hst'
        simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hres
      · -- `L → L` zero-cost peel
        have hst' := sbState_peel_left_same (by omega) (by omega) hst
        exact ih hmax_sub ht' hst'
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_right hsp ht
      cases isL
      · -- `R → R` zero-cost peel
        have hst' := sbState_peel_right_same (by omega) (by omega) hst
        exact ih hmax_sub ht' hst'
      · -- `L → R` flip at `(u' ++ v', v')` with T13 factor `82 · K(u' ++ v') + 1`
        have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
            (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)| :=
          two_sided_gap_bound_t13 (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sum
        have hst' := sbState_flip_L_to_R (by omega) (by omega)
          (by rw [odds_append]; omega) hMeff hd (by positivity)
          (abs_cutDenZ_le_three_pow ht'.2.1) hgap hst
        have hres := ih hmax_sub ht' hst'
        simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hres

/-- **Universal all-`M` T13 Stern–Brocot descent refutation (`Meff = M`, ZERO upper bound on `M`,
`K(top) ≤ 10^105`).** Combines `a = 0` termination at `(u₀, v₀)` with automatic early `a > 0`
refutation at the first flip node where `K(u') + K(v') < M + 1`. -/
theorem sbState_refute_t13_all_M (p : List Bool) {u₀ v₀ : List Circuit}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    {isL : Bool} {M : ℕ} {d C : ℤ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hd_lt_u0 : d < |cutDenZ u₀|) (hd_lt_v0 : d < |cutDenZ v₀|)
    (hsmall_a0 :
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) isL C d
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      (82 * (kmod : ℤ) + 1) * (res.2 + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ M)
    (hsmall_apos :
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) isL C d
      let kmin : ℕ := min (circuitOdds u₀) (circuitOdds v₀)
      (82 * (kmin : ℤ) + 1) * (3 * res.2 + d) < (3 : ℤ) ^ kmin)
    (ht : TightBounds (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2)
    (hst : SBState (sbBuild p u₀ v₀).1 (sbBuild p u₀ v₀).2 isL M M d C) : False := by
  induction p generalizing isL C with
  | nil =>
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b h0
    simp only [sbBuild] at ht hst hmax
    simp only [sbDescentBoundT13] at hsmall_a0 hsmall_apos
    have hmax_u : circuitOdds u₀ ≤ 10 ^ 105 := by rw [odds_append] at hmax; omega
    have hmax_v : circuitOdds v₀ ≤ 10 ^ 105 := by rw [odds_append] at hmax; omega
    have hgap_u : (3 : ℤ) ^ circuitOdds u₀ ≤ (82 * (circuitOdds u₀ : ℤ) + 1) * |cutDenZ u₀| :=
      two_sided_gap_bound_t13 (by omega) (by omega) hmax_u
    have hgap_v : (3 : ℤ) ^ circuitOdds v₀ ≤ (82 * (circuitOdds v₀ : ℤ) + 1) * |cutDenZ v₀| :=
      two_sided_gap_bound_t13 (by omega) (by omega) hmax_v
    rcases le_or_gt (M + 1) (circuitOdds u₀ + circuitOdds v₀) with ha0 | hapos
    · apply sbState_contradiction_a0 (isL := isL) (C := C) (by omega) (by omega) (by omega) (by omega)
        ha0 le_rfl hd (G := 82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1)
        (by positivity)
      · cases isL <;> [exact abs_cutDenZ_le_three_pow ht.1; exact abs_cutDenZ_le_three_pow ht.2.1]
      · cases isL <;> [exact hd_lt_u0; exact hd_lt_v0]
      · cases isL <;> [exact hgap_v; exact hgap_u]
      · cases isL <;> exact hsmall_a0
      · exact hst
    · have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
          (if isL then circuitOdds u₀ else circuitOdds v₀) := by
        cases isL <;> [exact min_le_right _ _; exact min_le_left _ _]
      have hmono := three_pow_div_t13_mono (by omega : 1 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hmod_ge
      have hsm : (82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1) *
          (C * (3 : ℤ) ^ (M - M + 1) + d) <
          (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) := by
        rw [Nat.sub_self, zero_add, pow_one]
        have hpos : (0 : ℤ) < 3 * C + d := by linarith
        have h1 : (82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1) *
            (C * 3 + d) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
            (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) *
            (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
          calc _ = (82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1) *
                  (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) * (3 * C + d) := by ring
            _ ≤ (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) * (3 * C + d) :=
                mul_le_mul_of_nonneg_right hmono hpos.le
            _ = (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 * C + d) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) := by ring
            _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                  (3 : ℤ) ^ (if isL then circuitOdds u₀ else circuitOdds v₀) :=
                mul_lt_mul_of_pos_right hsmall_apos (by positivity)
            _ = _ := by ring
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      apply sbState_contradiction_apos (isL := isL) (C := C) (by omega) (by omega) (by omega)
        (by omega) hapos le_rfl hd
        (G := 82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1) (by positivity)
      · cases isL <;> [exact abs_cutDenZ_le_three_pow ht.1; exact abs_cutDenZ_le_three_pow ht.2.1]
      · cases isL <;> [exact hd_lt_u0; exact hd_lt_v0]
      · cases isL <;> [exact hgap_v; exact hgap_u]
      · cases isL <;> exact hsm
      · exact hst
  | cons m p ih =>
    have hsp := sbBuild_standard p h0
    obtain ⟨hKu0, -, hKv0, -⟩ := sp_counts_24b h0
    obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b hsp
    obtain ⟨hKu_ge, hKv_ge⟩ := sbBuild_counts_ge_24b p u₀ v₀
    have hsig := sbBuild_sig p u₀ v₀
    have hmax_sub : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 := by
      cases m <;> simp only [sbBuild, odds_append] at hmax ⊢ <;> omega
    have hd_lt_any : ∀ w : List Circuit, min (circuitOdds u₀) (circuitOdds v₀) ≤ circuitOdds w →
        circuitOdds w ≤ 10 ^ 105 → 1 ≤ circuitSteps w → d < |cutDenZ w| := by
      intro w hKw hKw_max hSw
      have hgap_w : (3 : ℤ) ^ circuitOdds w ≤ (82 * (circuitOdds w : ℤ) + 1) * |cutDenZ w| :=
        two_sided_gap_bound_t13 hSw (by omega) hKw_max
      have hmono := three_pow_div_t13_mono (by omega : 1 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hKw
      have hres_ge : C ≤ (sbDescentBoundT13 (m :: p) (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) isL C d).2 := sbDescentBoundT13_ge _ _ _ _ _ _ hC hd
      have hsm_d : (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * d <
          (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
        have hle : (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * d ≤
            (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) *
              (3 * (sbDescentBoundT13 (m :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) isL C d).2 + d) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact lt_of_le_of_lt hle hsmall_apos
      have h1 : ((82 * (circuitOdds w : ℤ) + 1) * d) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
          ((82 * (circuitOdds w : ℤ) + 1) * |cutDenZ w|) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
        calc _ = ((82 * (circuitOdds w : ℤ) + 1) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * d := by
              ring
          _ ≤ (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 : ℤ) ^ circuitOdds w * d :=
              mul_le_mul_of_nonneg_right hmono hd.le
          _ = (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * d * (3 : ℤ) ^ circuitOdds w := by
              ring
          _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) * (3 : ℤ) ^ circuitOdds w :=
              mul_lt_mul_of_pos_right hsm_d (by positivity)
          _ ≤ (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                ((82 * (circuitOdds w : ℤ) + 1) * |cutDenZ w|) :=
              mul_le_mul_of_nonneg_left hgap_w (by positivity)
          _ = _ := by ring
      have h2 := lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀))
      exact lt_of_mul_lt_mul_left h2 (by positivity : (0 : ℤ) ≤ 82 * (circuitOdds w : ℤ) + 1)
    cases m
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_left ht
      cases isL
      · rcases le_or_gt (M + 1) (circuitOdds (sbBuild p u₀ v₀).1 +
            circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) with ha0 | hapos
        · have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
              (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)| :=
            two_sided_gap_bound_t13 (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sub
          have hst' := sbState_flip_R_to_L (by omega) (by omega) ha0 le_rfl hd (by positivity)
            (abs_cutDenZ_le_three_pow ht'.1) hgap hst
          have hC' : 0 ≤ (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              (C + d) := by positivity
          apply ih hC' hmax_sub _ _ ht' hst'
          · simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hsmall_a0
          · simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hsmall_apos
        · have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
              circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by rw [odds_append]; omega
          have hmono := three_pow_div_t13_mono (by omega : 1 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hmod_ge
          have hres_ge : C ≤ (sbDescentBoundT13 (false :: p) (circuitOdds u₀, circuitSteps u₀)
              (circuitOdds v₀, circuitSteps v₀) false C d).2 :=
            sbDescentBoundT13_ge _ _ _ _ _ _ hC hd
          have hsm : (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              (C * (3 : ℤ) ^ (M - M + 1) + d) <
              (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [Nat.sub_self, zero_add, pow_one]
            have hCd : 3 * C + d ≤ 3 * (sbDescentBoundT13 (false :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) false C d).2 + d := by linarith
            have hsm0 : (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 * C + d) <
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCd (by positivity)) hsmall_apos
            have h1 : ((82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                (C * 3 + d)) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
                (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
              calc _ = ((82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                      (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * (3 * C + d) := by ring
                _ ≤ (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                      (3 * C + d) := mul_le_mul_of_nonneg_right hmono (by linarith)
                _ = (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 * C + d) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by ring
                _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
                    mul_lt_mul_of_pos_right hsm0 (by positivity)
                _ = _ := by ring
            exact lt_of_mul_lt_mul_right h1 (by positivity)
          exact sbState_contradiction_apos (isL := false) (C := C) (by omega) (by omega)
            (by rw [odds_append]; omega) (by rw [steps_append]; omega) hapos le_rfl hd
            (G := 82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1)
            (by positivity) (abs_cutDenZ_le_three_pow ht.1)
            (hd_lt_any (sbBuild p u₀ v₀).1 (by omega) (by rw [odds_append] at hmax_sub; omega) (by omega))
            (two_sided_gap_bound_t13
              (S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sub)
            hsm hst
      · have hst' := sbState_peel_left_same (by omega) (by omega) hst
        exact ih hC hmax_sub (by dsimp only [sbDescentBoundT13] at hsmall_a0 ⊢; exact hsmall_a0)
          (by dsimp only [sbDescentBoundT13] at hsmall_apos ⊢; exact hsmall_apos) ht' hst'
    · simp only [sbBuild] at ht hst
      have ht' := tightBounds_step_right hsp ht
      cases isL
      · have hst' := sbState_peel_right_same (by omega) (by omega) hst
        exact ih hC hmax_sub (by dsimp only [sbDescentBoundT13] at hsmall_a0 ⊢; exact hsmall_a0)
          (by dsimp only [sbDescentBoundT13] at hsmall_apos ⊢; exact hsmall_apos) ht' hst'
      · rcases le_or_gt (M + 1) (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) +
            circuitOdds (sbBuild p u₀ v₀).2) with ha0 | hapos
        · have hgap : (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
              (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                |cutDenZ ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)| :=
            two_sided_gap_bound_t13 (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sub
          have hst' := sbState_flip_L_to_R (by omega) (by omega) ha0 le_rfl hd (by positivity)
            (abs_cutDenZ_le_three_pow ht'.2.1) hgap hst
          have hC' : 0 ≤ (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              (C + d) := by positivity
          apply ih hC' hmax_sub _ _ ht' hst'
          · simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hsmall_a0
          · simpa only [sbDescentBoundT13, Bool.false_eq_true, ↓reduceIte, hsig, odds_append] using hsmall_apos
        · have hmod_ge : min (circuitOdds u₀) (circuitOdds v₀) ≤
              circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by rw [odds_append]; omega
          have hmono := three_pow_div_t13_mono (by omega : 1 ≤ min (circuitOdds u₀) (circuitOdds v₀)) hmod_ge
          have hres_ge : C ≤ (sbDescentBoundT13 (true :: p) (circuitOdds u₀, circuitSteps u₀)
              (circuitOdds v₀, circuitSteps v₀) true C d).2 :=
            sbDescentBoundT13_ge _ _ _ _ _ _ hC hd
          have hsm : (82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
              (C * (3 : ℤ) ^ (M - M + 1) + d) <
              (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by
            rw [Nat.sub_self, zero_add, pow_one]
            have hCd : 3 * C + d ≤ 3 * (sbDescentBoundT13 (true :: p) (circuitOdds u₀, circuitSteps u₀)
                (circuitOdds v₀, circuitSteps v₀) true C d).2 + d := by linarith
            have hsm0 : (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 * C + d) <
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCd (by positivity)) hsmall_apos
            have h1 : ((82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                (C * 3 + d)) * (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) <
                (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) := by
              calc _ = ((82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1) *
                      (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀)) * (3 * C + d) := by ring
                _ ≤ (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) *
                      (3 * C + d) := mul_le_mul_of_nonneg_right hmono (by linarith)
                _ = (82 * ((min (circuitOdds u₀) (circuitOdds v₀) : ℕ) : ℤ) + 1) * (3 * C + d) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) := by ring
                _ < (3 : ℤ) ^ min (circuitOdds u₀) (circuitOdds v₀) *
                      (3 : ℤ) ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
                    mul_lt_mul_of_pos_right hsm0 (by positivity)
                _ = _ := by ring
            exact lt_of_mul_lt_mul_right h1 (by positivity)
          exact sbState_contradiction_apos (isL := true) (C := C) (by rw [odds_append]; omega)
            (by rw [steps_append]; omega) (by omega) (by omega) hapos le_rfl hd
            (G := 82 * (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) : ℤ) + 1)
            (by positivity) (abs_cutDenZ_le_three_pow ht.2.1)
            (hd_lt_any (sbBuild p u₀ v₀).2 (by omega) (by rw [odds_append] at hmax_sub; omega) (by omega))
            (two_sided_gap_bound_t13
              (S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
              (by rw [steps_append]; omega) (by rw [odds_append]; omega) hmax_sub)
            hsm hst

end T13Descent

/-! ## Section 2: General Non-Flat `defectZ` Algebra & Sharp Universal Bounds -/

section NonFlatAlgebra

/-- Exact cocycle append identity for `circuitOffset` on arbitrary `List Circuit`
(NO `FlatWord` hypothesis). -/
theorem circuitOffset_append (a b : List Circuit) :
    circuitOffset (a ++ b) =
      3 ^ circuitOdds b * circuitOffset a + 2 ^ circuitSteps a * circuitOffset b := by
  induction a with
  | nil => simp [circuitOffset, circuitSteps]
  | cons c rest ih =>
    simp only [List.cons_append, circuitOffset, odds_append]
    rw [ih]
    have hK : circuitOdds (c :: rest) = c.rise + circuitOdds rest := by
      simp [circuitOdds]
    have hS : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := by
      simp [circuitSteps]
    rw [hS, pow_add, pow_add]
    ring

/-- **Exact universal identity relating `defectZ`, `circuitOffset`, and `cutDenZ`** on EVERY
`w : List Circuit` (arbitrary rises `k_i` and falls `l_i`, ZERO `FlatWord` hypothesis). -/
theorem defectZ_eq_circuitOffset_sub_cutDenZ (w : List Circuit) :
    defectZ w = (circuitOffset w : ℤ) - cutDenZ w := by
  induction w with
  | nil => simp [defectZ, circuitOffset, cutDenZ, circuitFallSum, circuitSteps, circuitOdds]
  | cons c rest ih =>
    have h1 : defectZ (c :: rest) =
        (3 : ℤ) ^ circuitOdds rest * defectZ [c] + (2 : ℤ) ^ circuitSteps [c] * defectZ rest := by
      simpa using defectZ_append [c] rest
    have hD : cutDenZ (c :: rest) =
        (3 : ℤ) ^ circuitOdds rest * cutDenZ [c] + (2 : ℤ) ^ circuitSteps [c] * cutDenZ rest := by
      have := cutDenZ_append_L [c] rest
      unfold cutDenZ at *
      have hK : circuitOdds (c :: rest) = circuitOdds [c] + circuitOdds rest := odds_append [c] rest
      have hS : circuitSteps (c :: rest) = circuitSteps [c] + circuitSteps rest := steps_append [c] rest
      rw [hK, hS, pow_add, pow_add]; ring
    have hsing : defectZ [c] = ((3 ^ c.rise - 2 ^ c.rise : ℕ) : ℤ) - cutDenZ [c] := by
      have h23 : 2 ^ c.rise ≤ 3 ^ c.rise := Nat.pow_le_pow_left (by decide) c.rise
      have hdef := defectZ_singleton c.rise c.fall
      have hDc : cutDenZ [c] = (2 : ℤ) ^ (c.rise + c.fall) - (3 : ℤ) ^ c.rise := by
        unfold cutDenZ; simp [circuitSteps, circuitOdds]
      rw [hdef, hDc, Nat.cast_sub h23]; push_cast; ring
    have hoff : (circuitOffset (c :: rest) : ℤ) =
        (3 : ℤ) ^ circuitOdds rest * ((3 ^ c.rise - 2 ^ c.rise : ℕ) : ℤ) +
          (2 : ℤ) ^ (c.rise + c.fall) * (circuitOffset rest : ℤ) := by
      simp only [circuitOffset]; push_cast; ring
    have hSc : circuitSteps [c] = c.rise + c.fall := by simp [circuitSteps]
    rw [h1, hD, hsing, ih, hoff, hSc]
    ring

private def circuitOffsetAcc (p : List Circuit) : List Circuit → ℕ
  | [] => 0
  | c :: rest =>
      2 ^ circuitSteps p * 3 ^ circuitOdds rest * (3 ^ c.rise - 2 ^ c.rise) +
        circuitOffsetAcc (p ++ [c]) rest

private theorem circuitOffsetAcc_eq (p r : List Circuit) :
    circuitOffsetAcc p r = 2 ^ circuitSteps p * circuitOffset r := by
  induction r generalizing p with
  | nil => simp [circuitOffsetAcc, circuitOffset]
  | cons c rest ih =>
    simp only [circuitOffsetAcc, circuitOffset]
    rw [ih (p ++ [c]), steps_append]
    have hSc : circuitSteps [c] = c.rise + c.fall := by simp [circuitSteps]
    rw [hSc, pow_add]; ring

private theorem circuitOffsetAcc_le_of_disc {K S B : ℕ} (hK : 0 < K)
    (hup : 2 ^ S ≤ 2 * 3 ^ K) :
    ∀ p r : List Circuit, circuitOdds (p ++ r) ≤ K →
      (∀ q s, p ++ r = q ++ s → circuitSteps q * K ≤ circuitOdds q * S + B * K) →
      circuitOffsetAcc p r ≤ r.length * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ r) := by
  intro p r
  induction r generalizing p with
  | nil => simp [circuitOffsetAcc]
  | cons c rest ih =>
    intro hle hdisc
    have heq : p ++ (c :: rest) = (p ++ [c]) ++ rest := by simp
    have hih := ih (p ++ [c]) (by rw [← heq]; exact hle) (by rw [← heq]; exact hdisc)
    rw [← heq] at hih
    simp only [circuitOffsetAcc, List.length_cons]
    have hkp : circuitOdds (p ++ c :: rest) = circuitOdds p + c.rise + circuitOdds rest := by
      rw [odds_append, show (c :: rest) = [c] ++ rest from rfl, odds_append]
      have : circuitOdds [c] = c.rise := by simp [circuitOdds]
      omega
    have hterm := discrepancy_term_le_24b hK hup
      (by omega : circuitOdds p ≤ circuitOdds (p ++ c :: rest)) hle (hdisc p (c :: rest) rfl)
    have hsub : 3 ^ c.rise - 2 ^ c.rise ≤ 3 ^ c.rise := Nat.sub_le _ _
    have hhead : 2 ^ circuitSteps p * 3 ^ circuitOdds rest * (3 ^ c.rise - 2 ^ c.rise) ≤
        2 ^ (B + 1) * 3 ^ circuitOdds (p ++ c :: rest) := by
      calc 2 ^ circuitSteps p * 3 ^ circuitOdds rest * (3 ^ c.rise - 2 ^ c.rise)
          ≤ 2 ^ circuitSteps p * 3 ^ circuitOdds rest * 3 ^ c.rise :=
            Nat.mul_le_mul_left _ hsub
        _ = 2 ^ circuitSteps p * 3 ^ (circuitOdds (p ++ c :: rest) - circuitOdds p) := by
            have e : circuitOdds (p ++ c :: rest) - circuitOdds p = circuitOdds rest + c.rise := by omega
            rw [e, pow_add]; ring
        _ ≤ 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ c :: rest) := hterm
    have hadd : (rest.length + 1) * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ c :: rest) =
        2 ^ (B + 1) * 3 ^ circuitOdds (p ++ c :: rest) +
        rest.length * 2 ^ (B + 1) * 3 ^ circuitOdds (p ++ c :: rest) := by ring
    rw [hadd]; linarith

/-- **Non-flat bounded-discrepancy `circuitOffset` bound (NO `FlatWord`, arbitrary rises & falls!).** -/
theorem nonflat_bounded_disc_circuitOffset_le {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hle : circuitOdds X' ≤ K)
    (hdisc : PrefixDiscrepancyLe24 K S B X') :
    circuitOffset X' ≤ X'.length * 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
  have h := circuitOffsetAcc_le_of_disc hK hup [] X' hle hdisc
  rw [circuitOffsetAcc_eq] at h
  simpa [circuitSteps] using h

private theorem length_le_circuitOdds_of_pos_rise {w : List Circuit}
    (hr : ∀ c ∈ w, 1 ≤ c.rise) : w.length ≤ circuitOdds w := by
  induction w with
  | nil => simp [circuitOdds]
  | cons c rest ih =>
    have h1 : 1 ≤ c.rise := hr c List.mem_cons_self
    have h2 := ih (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc'))
    simp only [List.length_cons, circuitOdds, List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-- **Sub-Pillar 1A — Non-flat bounded-discrepancy `|defectZ X'|` bound (ZERO `FlatWord`!).**
For ANY arbitrary circuit word `X'` with `1 ≤ c.rise` and upper discrepancy `≤ B`,
`|defectZ X'| ≤ (K(X') + 1) · 2^(B + 1) · 3^K(X')`. -/
theorem nonflat_bounded_disc_defectZ_bound {K S B : ℕ} {X' : List Circuit}
    (hK : 0 < K) (hup : 2 ^ S ≤ 2 * 3 ^ K) (hle : circuitOdds X' ≤ K)
    (hr : ∀ c ∈ X', 1 ≤ c.rise) (hdisc : PrefixDiscrepancyLe24 K S B X') :
    |defectZ X'| ≤ ((circuitOdds X' + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
  have hoff := nonflat_bounded_disc_circuitOffset_le hK hup hle hdisc
  have hlen := length_le_circuitOdds_of_pos_rise hr
  have hoff' : circuitOffset X' ≤ circuitOdds X' * 2 ^ (B + 1) * 3 ^ circuitOdds X' :=
    le_trans hoff (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen))
  have h2S : 2 ^ circuitSteps X' ≤ 2 ^ (B + 1) * 3 ^ circuitOdds X' := by
    have h := discrepancy_term_le_24b hK hup le_rfl hle (hdisc X' [] (List.append_nil X').symm)
    simpa only [Nat.sub_self, pow_zero, mul_one] using h
  rw [defectZ_eq_circuitOffset_sub_cutDenZ]
  unfold cutDenZ
  have hoffZ : (circuitOffset X' : ℤ) ≤
      (circuitOdds X' : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by exact_mod_cast hoff'
  have h2SZ : (2 : ℤ) ^ circuitSteps X' ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    exact_mod_cast h2S
  have h2B : (1 : ℤ) ≤ (2 : ℤ) ^ (B + 1) := by
    have : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow; exact_mod_cast this
  have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds X' := by positivity
  have h3le : (3 : ℤ) ^ circuitOdds X' ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' :=
    le_mul_of_one_le_left h3pos h2B
  have h0off : (0 : ℤ) ≤ circuitOffset X' := Int.natCast_nonneg _
  have h02 : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps X' := by positivity
  have hKx0 : (0 : ℤ) ≤ (circuitOdds X' : ℤ) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X' := by
    positivity
  rw [abs_le]
  push_cast
  constructor <;> nlinarith

private theorem circuitOdds_le_circuitSteps (w : List Circuit) :
    circuitOdds w ≤ circuitSteps w := by
  induction w with
  | nil => simp [circuitOdds, circuitSteps]
  | cons c rest ih =>
    simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **Sub-Pillar 1B Core — Sharp Universal Non-Flat `circuitOffset` Bound (ZERO flatness, ZERO
rise cap, ZERO fall cap, ZERO discrepancy cap!).**
For EVERY `X' : List Circuit` with `∀ c ∈ X', 1 ≤ c.fall`:
`2 · circuitOffset X' ≤ 2^(S(X') - K(X')) · 3^K(X')`. -/
theorem nonflat_unrestricted_circuitOffset_bound {X' : List Circuit}
    (hf : ∀ c ∈ X', 1 ≤ c.fall) :
    2 * circuitOffset X' ≤ 2 ^ (circuitSteps X' - circuitOdds X') * 3 ^ circuitOdds X' := by
  induction X' with
  | nil => simp [circuitOffset, circuitSteps, circuitOdds]
  | cons c rest ih =>
    have hc_fall : 1 ≤ c.fall := hf c List.mem_cons_self
    have ih' := ih (fun c' hc' => hf c' (List.mem_cons_of_mem _ hc'))
    have hKS_r : circuitOdds rest ≤ circuitSteps rest := circuitOdds_le_circuitSteps rest
    have hK_eq : circuitOdds (c :: rest) = c.rise + circuitOdds rest := by
      simp [circuitOdds]
    have hS_eq : circuitSteps (c :: rest) = c.rise + c.fall + circuitSteps rest := by
      simp [circuitSteps]
    have hdiff : circuitSteps (c :: rest) - circuitOdds (c :: rest) =
        c.fall + (circuitSteps rest - circuitOdds rest) := by omega
    have h2ge2 : 2 ≤ 2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
    have h23 : 2 ^ c.rise ≤ 3 ^ c.rise := Nat.pow_le_pow_left (by decide) c.rise
    simp only [circuitOffset]
    rw [hdiff, hK_eq, pow_add 3 c.rise]
    calc 2 * (3 ^ circuitOdds rest * (3 ^ c.rise - 2 ^ c.rise) +
            2 ^ (c.rise + c.fall) * circuitOffset rest)
        = 3 ^ circuitOdds rest * (2 * (3 ^ c.rise - 2 ^ c.rise)) +
            2 ^ (c.rise + c.fall) * (2 * circuitOffset rest) := by ring
      _ ≤ 3 ^ circuitOdds rest * (2 * (3 ^ c.rise - 2 ^ c.rise)) +
            2 ^ (c.rise + c.fall) * (2 ^ (circuitSteps rest - circuitOdds rest) * 3 ^ circuitOdds rest) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ih') _
      _ = 3 ^ circuitOdds rest * (2 * (3 ^ c.rise - 2 ^ c.rise) +
            2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) * 2 ^ c.rise) := by
          rw [pow_add 2 c.rise c.fall, pow_add 2 c.fall (circuitSteps rest - circuitOdds rest)]; ring
      _ ≤ 3 ^ circuitOdds rest * (2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) *
            (3 ^ c.rise - 2 ^ c.rise) +
            2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) * 2 ^ c.rise) := by
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2ge2) _)
      _ = 3 ^ circuitOdds rest * (2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) *
            ((3 ^ c.rise - 2 ^ c.rise) + 2 ^ c.rise)) := by ring
      _ = 2 ^ (c.fall + (circuitSteps rest - circuitOdds rest)) *
            (3 ^ c.rise * 3 ^ circuitOdds rest) := by rw [Nat.sub_add_cancel h23]; ring

/-- **Sub-Pillar 1B — Sharp Universal Non-Flat `|defectZ X'|` Bound (ZERO restrictions!).**
For EVERY `X' : List Circuit` with `∀ c ∈ X', 1 ≤ c.fall`:
`|defectZ X'| ≤ 2^(S(X') - K(X')) · 3^K(X')`. -/
theorem nonflat_unrestricted_defectZ_bound {X' : List Circuit}
    (hf : ∀ c ∈ X', 1 ≤ c.fall) :
    |defectZ X'| ≤ (2 : ℤ) ^ (circuitSteps X' - circuitOdds X') * (3 : ℤ) ^ circuitOdds X' := by
  cases X' with
  | nil => simp [defectZ, circuitFallSum, circuitSteps, circuitOdds]
  | cons c rest =>
    have hKS : circuitOdds (c :: rest) + 1 ≤ circuitSteps (c :: rest) := by
      have hc : 1 ≤ c.fall := hf c List.mem_cons_self
      have hr := circuitOdds_le_circuitSteps rest
      simp only [circuitOdds, circuitSteps, List.map_cons, List.sum_cons] at hr ⊢
      omega
    have hoff := nonflat_unrestricted_circuitOffset_bound hf
    have hoffZ : 2 * (circuitOffset (c :: rest) : ℤ) ≤
        (2 : ℤ) ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) *
          (3 : ℤ) ^ circuitOdds (c :: rest) := by exact_mod_cast hoff
    have h2S_le : (2 : ℤ) ^ circuitSteps (c :: rest) ≤
        (2 : ℤ) ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) *
          (3 : ℤ) ^ circuitOdds (c :: rest) := by
      have h1 : (2 : ℤ) ^ circuitSteps (c :: rest) =
          (2 : ℤ) ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) *
            (2 : ℤ) ^ circuitOdds (c :: rest) := by
        rw [← pow_add]; congr 1; omega
      rw [h1]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    have h2diff : (2 : ℤ) ≤ (2 : ℤ) ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) := by
      have : 2 ^ 1 ≤ 2 ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have h3pos : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds (c :: rest) := by positivity
    have h23 : 2 * (3 : ℤ) ^ circuitOdds (c :: rest) ≤
        (2 : ℤ) ^ (circuitSteps (c :: rest) - circuitOdds (c :: rest)) *
          (3 : ℤ) ^ circuitOdds (c :: rest) := mul_le_mul_of_nonneg_right h2diff h3pos
    rw [defectZ_eq_circuitOffset_sub_cutDenZ]
    unfold cutDenZ
    have h0off : (0 : ℤ) ≤ circuitOffset (c :: rest) := Int.natCast_nonneg _
    have h02 : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps (c :: rest) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- **Exact rational exponent conversion (`3^63 < 2^100`):** on ANY signature `(kx, sx)` with
`2^sx ≤ 4 · 3^kx` (automatic for every Christoffel prefix!),
`2^(sx - kx) · 3^kx ≤ 12 · 3^((137 · kx) / 100)`.
Since `137 / 100 = 1.370` is within `0.05%` of `log₃(9 / 2) = 2 - log₃ 2 ≈ 1.36907`, this
delivers up to **`72.99%`** unrestricted non-flat coverage. -/
theorem nonflat_unrestricted_exp_bound {kx sx : ℕ} (hks : kx ≤ sx)
    (h2sx : 2 ^ sx ≤ 4 * 3 ^ kx) :
    (2 : ℤ) ^ (sx - kx) * (3 : ℤ) ^ kx ≤ 12 * (3 : ℤ) ^ ((137 * kx) / 100) := by
  have hnat : 2 ^ (sx - kx) * 3 ^ kx ≤ 12 * 3 ^ ((137 * kx) / 100) := by
    have h363 : 3 ^ 63 ≤ 2 ^ 100 := by norm_num
    -- Show `(2^(sx - kx) * 3^kx)^100 ≤ (12 * 3^((137 * kx) / 100))^100`
    have hbase : 2 ^ kx * (2 ^ (sx - kx) * 3 ^ kx) ≤ 4 * (3 ^ kx * 3 ^ kx) := by
      have e : 2 ^ kx * (2 ^ (sx - kx) * 3 ^ kx) = 2 ^ sx * 3 ^ kx := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hks]
      rw [e]
      calc 2 ^ sx * 3 ^ kx ≤ (4 * 3 ^ kx) * 3 ^ kx := Nat.mul_le_mul_right _ h2sx
        _ = 4 * (3 ^ kx * 3 ^ kx) := by ring
    have hstep : (2 ^ kx) ^ 100 * (2 ^ (sx - kx) * 3 ^ kx) ^ 100 ≤
        (2 ^ kx) ^ 100 * (12 * 3 ^ ((137 * kx) / 100)) ^ 100 := by
      have hexp : 137 * kx ≤ 100 * ((137 * kx) / 100 + 1) := by omega
      have h43 : 4 ^ 100 * 3 ^ (137 * kx) ≤ (4 * 3 ^ ((137 * kx) / 100 + 1)) ^ 100 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm ((137 * kx) / 100 + 1) 100]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
      have h12 : 4 * 3 ^ ((137 * kx) / 100 + 1) = 12 * 3 ^ ((137 * kx) / 100) := by
        rw [pow_succ']; ring
      rw [h12] at h43
      calc (2 ^ kx) ^ 100 * (2 ^ (sx - kx) * 3 ^ kx) ^ 100
          = (2 ^ kx * (2 ^ (sx - kx) * 3 ^ kx)) ^ 100 := by rw [← mul_pow]
        _ ≤ (4 * (3 ^ kx * 3 ^ kx)) ^ 100 := Nat.pow_le_pow_left hbase 100
        _ = 4 ^ 100 * 3 ^ (63 * kx) * 3 ^ (137 * kx) := by
            rw [mul_pow, ← pow_add, ← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
        _ = (3 ^ 63) ^ kx * (4 ^ 100 * 3 ^ (137 * kx)) := by
            rw [← pow_mul]; ring
        _ ≤ (2 ^ 100) ^ kx * (12 * 3 ^ ((137 * kx) / 100)) ^ 100 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h363 kx) h43
        _ = (2 ^ kx) ^ 100 * (12 * 3 ^ ((137 * kx) / 100)) ^ 100 := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm 100 kx]
    have h100 := Nat.le_of_mul_le_mul_left hstep (by positivity)
    exact (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp h100
  exact_mod_cast hnat

/-- **Sharpness lower bound for `nonflat_unrestricted_circuitOffset_bound`:**
For EVERY `k ≥ 4` and `l ≥ 2`, the 2-circuit strictly non-flat word `w := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]`
has `¬ FlatWord w`, `circuitOdds w = k`, `circuitSteps w = k + l`, and
`2^l · (3^k - 3 · 2^(k - 1)) ≤ 3 · circuitOffset w`, showing `circuitOffset` genuinely reaches
`Θ(2^(S - K) · 3^K) = Θ((9 / 2)^K)` without discrepancy control. -/
theorem nonflat_extremal_lower_bound {k l : ℕ} (hk : 4 ≤ k) (hl : 2 ≤ l) :
    let w : List Circuit := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]
    ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = k ∧ circuitSteps w = k + l ∧
      2 ^ l * (3 ^ k - 3 * 2 ^ (k - 1)) ≤ 3 * circuitOffset w := by
  intro w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hfl
    have hmem2 : (⟨k - 1, 1⟩ : Circuit) ∈ w := List.mem_cons_of_mem _ List.mem_cons_self
    rcases hfl _ hmem2 with h1 | h2
    · have := congrArg Circuit.rise h1; dsimp at this; omega
    · have := congrArg Circuit.rise h2; dsimp at this; omega
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨by norm_num, by dsimp; omega⟩
    · rcases List.mem_singleton.mp hc' with rfl
      exact ⟨by dsimp; omega, by norm_num⟩
  · simp only [w, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [w, circuitSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [w, circuitOffset, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_zero, pow_zero, one_mul]
    have h1l : 1 + (l - 1) = l := by omega
    have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ']
    have h23 : 2 ^ (k - 1) ≤ 3 ^ (k - 1) := Nat.pow_le_pow_left (by decide) (k - 1)
    rw [h1l]
    have h3sub : 3 * (3 ^ (k - 1) - 2 ^ (k - 1)) = 3 ^ k - 3 * 2 ^ (k - 1) := by
      zify [h23, show 3 * 2 ^ (k - 1) ≤ 3 ^ k by omega]; linarith
    have he : 3 * (3 ^ (k - 1) * (3 ^ 1 - 2 ^ 1) + 2 ^ l * (3 ^ (k - 1) - 2 ^ (k - 1))) =
        3 ^ k + 2 ^ l * (3 * (3 ^ (k - 1) - 2 ^ (k - 1))) := by
      have : 3 ^ 1 - 2 ^ 1 = 1 := by decide
      rw [this]; linarith
    rw [he, h3sub]
    omega

end NonFlatAlgebra

/-! ## Section 3: General Non-Flat `redGen` / `redGenV` & Dual-Mode `SBState` Exclusions -/

section NonFlatSBDescent

/-- Reduced general `u`-form prefix residue after cancelling the universal factor `2` from
`redB u [] X X'` (works for ARBITRARY non-flat `X' : List Circuit`, NO `FlatWord X'`!):
`redGen u X X' = 3^(K(X) + K(u)) + 4 · D(u) · (defectZ X' - defectZ X)`. -/
def redGen (u X X' : List Circuit) : ℤ :=
  (3 : ℤ) ^ (circuitOdds X + circuitOdds u) +
    4 * cutDenZ u * (defectZ X' - defectZ X)

/-- Symmetric general `v`-form prefix residue derived from Wave 24A's
`standardFlatPair_det_v_exact` (NO `FlatWord X'`!):
`redGenV v X X' = -2^S(v) · 3^K(X) + 4 · D(v) · (defectZ X' - defectZ X)`. -/
def redGenV (v X X' : List Circuit) : ℤ :=
  -(2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X +
    4 * cutDenZ v * (defectZ X' - defectZ X)

/-- Exact factor-of-2 reduction `redB u [] X X' = 2 · redGen u X X'` (NO `FlatWord X'`!). -/
theorem redB_eq_two_mul_redGen {u X X' : List Circuit} (hKu : 1 ≤ circuitOdds u) :
    redB u [] X X' = 2 * redGen u X X' := by
  unfold redB redGen
  have hK0 : circuitOdds ([] : List Circuit) = 0 := rfl
  have hS0 : circuitSteps ([] : List Circuit) = 0 := rfl
  have h3 : (3 : ℤ) ^ (circuitOdds X + circuitOdds u) =
      3 * (3 : ℤ) ^ (circuitOdds X + circuitOdds u - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, circuitOdds X + circuitOdds u = m + 1 :=
      ⟨circuitOdds X + circuitOdds u - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ']
  rw [hK0, hS0, zero_add, zero_add, h3]
  ring

/-- **Exact non-flat `u`-form divisibility (ZERO `FlatWord X'`!):** every `g` dividing both
`D(u ++ v)` and `t · defectZ (X' ++ Mw)` divides `t · redGen u X X'`. -/
theorem prefix_redGen_dvd {u v X X' Mw : List Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ Mw)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (X' ++ Mw)) :
    g ∣ t * redGen u X X' := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hredB := (window_reduced_dvd (a := []) (X := X) (X' := X') (b := Mw) huv
    (by simpa using heq) hKX hSX hgD (by simpa using hgW)).1
  rw [redB_eq_two_mul_redGen hKu] at hredB
  have hcop : IsCoprime g ((2 : ℤ) ^ 1 * (3 : ℤ) ^ 0) :=
    IsCoprime.of_isCoprime_of_dvd_left
      (cutDenZ_coprime_smooth_24b (w := u ++ v) (by rw [odds_append]; omega)
        (by rw [steps_append]; omega) 1 0) hgD
  have hcop2 : IsCoprime g (2 : ℤ) := by simpa using hcop
  have hmul : g ∣ (t * redGen u X X') * 2 := by
    convert hredB using 1; ring
  exact hcop2.dvd_of_dvd_mul_right hmul

/-- **Exact non-flat symmetric `v`-form divisibility (ZERO `FlatWord X'`!):**
using Wave 24A's `standardFlatPair_det_v_exact`, every `g` dividing both `D(u ++ v)` and
`t · defectZ (X' ++ Mw)` divides `t · redGenV v X X'`. -/
theorem prefix_redGenV_dvd {u v X X' Mw : List Circuit} {g t : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ Mw)
    (hSX : circuitSteps X' = circuitSteps X)
    (hgD : g ∣ cutDenZ (u ++ v)) (hgW : g ∣ t * defectZ (X' ++ Mw)) :
    g ∣ t * redGenV v X X' := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  have hj : defectZ (X' ++ Mw) - defectZ (u ++ v) =
      (3 : ℤ) ^ circuitOdds Mw * (defectZ X' - defectZ X) := by
    rw [heq, defectZ_append X' Mw, defectZ_append X Mw, hSX]; ring
  have hdv := SmallQuotientAndSemiconvergentExclusions.standardFlatPair_det_v_exact huv
  have h2v : (2 : ℤ) ^ circuitSteps v = 4 * (2 : ℤ) ^ (circuitSteps v - 2) := by
    obtain ⟨s, hs⟩ : ∃ s, circuitSteps v = s + 2 := ⟨circuitSteps v - 2, by omega⟩
    rw [hs, Nat.add_sub_cancel, pow_add]; ring
  have h3K : (3 : ℤ) ^ circuitOdds (u ++ v) =
      (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ circuitOdds Mw := by
    rw [hKw, pow_add]
  have hex : (t * redGenV v X X') * (3 : ℤ) ^ circuitOdds Mw =
      4 * (t * defectZ (X' ++ Mw) * cutDenZ v - t * defectZ v * cutDenZ (u ++ v)) := by
    unfold redGenV
    have hid : defectZ (X' ++ Mw) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
        -(2 : ℤ) ^ (circuitSteps v - 2) * (3 : ℤ) ^ circuitOdds (u ++ v) +
          cutDenZ v * ((3 : ℤ) ^ circuitOdds Mw * (defectZ X' - defectZ X)) := by
      linear_combination cutDenZ v * hj + hdv
    have e1 : t * defectZ (X' ++ Mw) * cutDenZ v - t * defectZ v * cutDenZ (u ++ v) =
        t * (defectZ (X' ++ Mw) * cutDenZ v - defectZ v * cutDenZ (u ++ v)) := by ring
    rw [e1, hid, h3K]
    linear_combination -(t * (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ circuitOdds Mw) * h2v
  have hcop : IsCoprime g ((3 : ℤ) ^ circuitOdds Mw) :=
    IsCoprime.of_isCoprime_of_dvd_left
      (cutDenZ_coprime_three_24b (w := u ++ v) (by rw [odds_append]; omega)
        (by rw [steps_append]; omega) (circuitOdds Mw)) hgD
  have hdvd : g ∣ (t * redGenV v X X') * (3 : ℤ) ^ circuitOdds Mw := by
    rw [hex]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hgW _) (dvd_mul_of_dvd_right hgD _)) _
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- **Non-flat `u`-form entry into Wave 24A's exact `SBState` (`isL = true`, ZERO `FlatWord X'`!):**
Enters `SBState u v true (K(Mw) - 1) Meff d (d · Gw · (1 + 4 · A))`. -/
theorem sbState_init_nonflat_L {u v X X' Mw : List Circuit} {Meff : ℕ} {d Gw A : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ Mw)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw) (hMeff : Meff ≤ circuitOdds Mw - 1)
    (hd : 0 < d) (hGw : 0 ≤ Gw) (_hA : 0 ≤ A)
    (hDpos : 0 < cutDenZ (u ++ v))
    (hDu_le : |cutDenZ u| ≤ (3 : ℤ) ^ circuitOdds u)
    (hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ Gw * cutDenZ (u ++ v))
    (hBdD : |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff ≤ A * (3 : ℤ) ^ circuitOdds (u ++ v))
    (hcyc : cutDenZ (u ++ v) ∣ d * defectZ (X' ++ Mw)) :
    SBState u v true (circuitOdds Mw - 1) Meff d (d * Gw * (1 + 4 * A)) := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hKwM : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  obtain ⟨q, hq⟩ := prefix_redGen_dvd huv heq hKX hSX dvd_rfl hcyc
  have hq' : q * cutDenZ (u ++ v) = d * redGen u X X' := by linarith
  have hRsize : |redGen u X X'| * (3 : ℤ) ^ Meff ≤
      (1 + 4 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
    have habs : |redGen u X X'| ≤ (3 : ℤ) ^ (circuitOdds X + circuitOdds u) +
        4 * |cutDenZ u| * |defectZ X' - defectZ X| := by
      unfold redGen
      calc _ ≤ |(3 : ℤ) ^ (circuitOdds X + circuitOdds u)| +
            |4 * cutDenZ u * (defectZ X' - defectZ X)| := abs_add_le _ _
        _ = (3 : ℤ) ^ (circuitOdds X + circuitOdds u) +
            4 * |cutDenZ u| * |defectZ X' - defectZ X| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    have hterm1 : (3 : ℤ) ^ (circuitOdds X + circuitOdds u) * (3 : ℤ) ^ Meff ≤
        (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hterm2 : 4 * |cutDenZ u| * |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff ≤
        4 * A * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      have h1 : |cutDenZ u| * (|defectZ X' - defectZ X| * (3 : ℤ) ^ Meff) ≤
          (3 : ℤ) ^ circuitOdds u * (A * (3 : ℤ) ^ circuitOdds (u ++ v)) :=
        mul_le_mul hDu_le hBdD (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right habs (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
    linarith
  have hq_bound : |q| * (3 : ℤ) ^ Meff ≤ d * Gw * (1 + 4 * A) * (3 : ℤ) ^ circuitOdds u := by
    have h1 : |q| * cutDenZ (u ++ v) = d * |redGen u X X'| := by
      have := congrArg abs hq'
      rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_pos hd] at this
      exact this
    have h2 : |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (d * Gw * (1 + 4 * A) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      calc |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v)
          ≤ |q| * (3 : ℤ) ^ Meff * (Gw * cutDenZ (u ++ v)) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = Gw * ((|q| * cutDenZ (u ++ v)) * (3 : ℤ) ^ Meff) := by ring
        _ = d * Gw * (|redGen u X X'| * (3 : ℤ) ^ Meff) := by rw [h1]; ring
        _ ≤ d * Gw * ((1 + 4 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u) :=
            mul_le_mul_of_nonneg_left hRsize (by positivity)
        _ = (d * Gw * (1 + 4 * A) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
            ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hdvd_u : cutDenZ u ∣ q * cutDenZ v - 1 * d * (3 : ℤ) ^ circuitOdds X := by
    have hraw : cutDenZ u ∣ q * cutDenZ (u ++ v) - d * (3 : ℤ) ^ (circuitOdds X + circuitOdds u) := by
      refine ⟨4 * d * (defectZ X' - defectZ X), ?_⟩
      rw [hq']; unfold redGen; ring
    have hsub : q * cutDenZ (u ++ v) - d * (3 : ℤ) ^ (circuitOdds X + circuitOdds u) =
        cutDenZ u * (q * (2 : ℤ) ^ circuitSteps v) +
        (q * cutDenZ v - 1 * d * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds u := by
      rw [cutDenZ_append_L u v, pow_add]; ring
    rw [hsub] at hraw
    have hdvd_mul : cutDenZ u ∣
        (q * cutDenZ v - 1 * d * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds u :=
      (dvd_add_right (dvd_mul_right (cutDenZ u) _)).mp hraw
    exact (cutDenZ_coprime_three_24b (by omega) (by omega) (circuitOdds u)).dvd_of_dvd_mul_right hdvd_mul
  refine ⟨q, 1, Or.inl rfl, ?_⟩
  simp only [↓reduceIte]
  have heZ : ((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1) =
      (circuitOdds X : ℤ) := by omega
  have ha0 : (-((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1)).toNat = 0 := by
    rw [heZ]; omega
  have hb0 : ((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1).toNat =
      circuitOdds X := by
    rw [heZ]; exact Int.toNat_natCast _
  rw [ha0, hb0, pow_zero, mul_one]
  exact ⟨hdvd_u, hq_bound⟩

/-- **Non-flat symmetric `v`-form entry into Wave 24A's exact `SBState` (`isL = false`, ZERO `FlatWord X'`!):**
Enters `SBState u v false (K(Mw) - 1) Meff d (d · Gw · (2 + 4 · A))`, saving a top direction flip
whenever the top Stern–Brocot step is `.right` and enabling zero-flip unrestricted non-flat
exclusions at `q_15, q_21, q_21 + q_22, q_23`. -/
theorem sbState_init_nonflat_R {u v X X' Mw : List Circuit} {Meff : ℕ} {d Gw A : ℤ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ Mw)
    (hSX : circuitSteps X' = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw) (hMeff : Meff ≤ circuitOdds Mw - 1)
    (hd : 0 < d) (hGw : 0 ≤ Gw) (_hA : 0 ≤ A)
    (hDpos : 0 < cutDenZ (u ++ v))
    (hv_up : 2 ^ circuitSteps v ≤ 2 * 3 ^ circuitOdds v)
    (hgap : (3 : ℤ) ^ circuitOdds (u ++ v) ≤ Gw * cutDenZ (u ++ v))
    (hBdD : |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff ≤ A * (3 : ℤ) ^ circuitOdds (u ++ v))
    (hcyc : cutDenZ (u ++ v) ∣ d * defectZ (X' ++ Mw)) :
    SBState u v false (circuitOdds Mw - 1) Meff d (d * Gw * (2 + 4 * A)) := by
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : circuitOdds (u ++ v) = circuitOdds u + circuitOdds v := odds_append u v
  have hKwM : circuitOdds (u ++ v) = circuitOdds X + circuitOdds Mw := by rw [heq, odds_append]
  have hDv_le : |cutDenZ v| ≤ (3 : ℤ) ^ circuitOdds v := abs_cutDenZ_le_three_pow hv_up
  have h2v_le : (2 : ℤ) ^ circuitSteps v ≤ 2 * (3 : ℤ) ^ circuitOdds v := by exact_mod_cast hv_up
  obtain ⟨q, hq⟩ := prefix_redGenV_dvd huv heq hSX dvd_rfl hcyc
  have hq' : q * cutDenZ (u ++ v) = d * redGenV v X X' := by linarith
  have hRsize : |redGenV v X X'| * (3 : ℤ) ^ Meff ≤
      (2 + 4 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
    have habs : |redGenV v X X'| ≤ (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X +
        4 * |cutDenZ v| * |defectZ X' - defectZ X| := by
      unfold redGenV
      calc _ ≤ |-(2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X| +
            |4 * cutDenZ v * (defectZ X' - defectZ X)| := abs_add_le _ _
        _ = (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X +
            4 * |cutDenZ v| * |defectZ X' - defectZ X| := by
            rw [neg_mul, abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
    have hterm1 : (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ Meff ≤
        2 * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
      have h3le : (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ Meff ≤ (3 : ℤ) ^ circuitOdds (u ++ v) := by
        rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
      calc (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ Meff
          = (2 : ℤ) ^ circuitSteps v * ((3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ Meff) := by ring
        _ ≤ (2 * (3 : ℤ) ^ circuitOdds v) * (3 : ℤ) ^ circuitOdds (u ++ v) :=
            mul_le_mul h2v_le h3le (by positivity) (by positivity)
        _ = 2 * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by ring
    have hterm2 : 4 * |cutDenZ v| * |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff ≤
        4 * A * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v := by
      have h1 : |cutDenZ v| * (|defectZ X' - defectZ X| * (3 : ℤ) ^ Meff) ≤
          (3 : ℤ) ^ circuitOdds v * (A * (3 : ℤ) ^ circuitOdds (u ++ v)) :=
        mul_le_mul hDv_le hBdD (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right habs (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ Meff)
    linarith
  have hq_bound : |q| * (3 : ℤ) ^ Meff ≤ d * Gw * (2 + 4 * A) * (3 : ℤ) ^ circuitOdds v := by
    have h1 : |q| * cutDenZ (u ++ v) = d * |redGenV v X X'| := by
      have := congrArg abs hq'
      rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_pos hd] at this
      exact this
    have h2 : |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (d * Gw * (2 + 4 * A) * (3 : ℤ) ^ circuitOdds v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      calc |q| * (3 : ℤ) ^ Meff * (3 : ℤ) ^ circuitOdds (u ++ v)
          ≤ |q| * (3 : ℤ) ^ Meff * (Gw * cutDenZ (u ++ v)) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = Gw * ((|q| * cutDenZ (u ++ v)) * (3 : ℤ) ^ Meff) := by ring
        _ = d * Gw * (|redGenV v X X'| * (3 : ℤ) ^ Meff) := by rw [h1]; ring
        _ ≤ d * Gw * ((2 + 4 * A) * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds v) :=
            mul_le_mul_of_nonneg_left hRsize (by positivity)
        _ = (d * Gw * (2 + 4 * A) * (3 : ℤ) ^ circuitOdds v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
            ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hdvd_v : cutDenZ v ∣ q * cutDenZ u - (-1) * d * (3 : ℤ) ^ circuitOdds X := by
    have hraw : cutDenZ v ∣ q * cutDenZ (u ++ v) + d * (3 : ℤ) ^ (circuitOdds X + circuitOdds v) := by
      refine ⟨d * (4 * (defectZ X' - defectZ X) - (3 : ℤ) ^ circuitOdds X), ?_⟩
      have hDv : (2 : ℤ) ^ circuitSteps v = cutDenZ v + (3 : ℤ) ^ circuitOdds v := by
        unfold cutDenZ; ring
      rw [hq']; unfold redGenV; rw [hDv, pow_add]; ring
    have hsub : q * cutDenZ (u ++ v) + d * (3 : ℤ) ^ (circuitOdds X + circuitOdds v) =
        cutDenZ v * (q * (2 : ℤ) ^ circuitSteps u) +
        (q * cutDenZ u - (-1) * d * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds v := by
      rw [cutDenZ_append_R u v, pow_add]; ring
    rw [hsub] at hraw
    have hdvd_mul : cutDenZ v ∣
        (q * cutDenZ u - (-1) * d * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds v :=
      (dvd_add_right (dvd_mul_right (cutDenZ v) _)).mp hraw
    exact (cutDenZ_coprime_three_24b (by omega) (by omega) (circuitOdds v)).dvd_of_dvd_mul_right hdvd_mul
  refine ⟨q, -1, Or.inr rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have heZ : ((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1) =
      (circuitOdds X : ℤ) := by omega
  have ha0 : (-((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1)).toNat = 0 := by
    rw [heZ]; omega
  have hb0 : ((circuitOdds u + circuitOdds v : ℤ) - ((circuitOdds Mw - 1 : ℕ) : ℤ) - 1).toNat =
      circuitOdds X := by
    rw [heZ]; exact Int.toNat_natCast _
  rw [ha0, hb0, pow_zero, mul_one]
  exact ⟨hdvd_v, hq_bound⟩

/-- Helper closing an `SBState` at `(u₀, v₀)` in `a = 0` mode using T13's `82 · K + 1` gap bound. -/
private theorem sbState_t13_close_a0 {u₀ v₀ : List Circuit} {isL : Bool} {M Meff d_exp : ℕ} {C : ℤ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hmax0 : circuitOdds u₀ + circuitOdds v₀ ≤ 10 ^ 105)
    (hMle : M + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hMeff : Meff ≤ M)
    (ht0 : TightBounds u₀ v₀)
    (hsmall :
      let kmod : ℕ := if isL then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if isL then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ Meff ∧ (82 * (kmod : ℤ) + 1) * (C + 1) < (3 : ℤ) ^ d_exp)
    (hst : SBState u₀ v₀ isL M Meff 1 C) : False := by
  obtain ⟨hKu0', hSu0', hKv0', hSv0'⟩ := sp_counts_24b h0
  have hSu0_3 : 3 ≤ circuitSteps u₀ := by
    have := flat_signature_bijection (sp_flat_24b h0).1; omega
  have hgt_u0 : (1 : ℤ) < |cutDenZ u₀| := abs_two_pow_sub_three_pow_gt_one hSu0_3 hKu0
  have hgt_v0 : (1 : ℤ) < |cutDenZ v₀| := abs_two_pow_sub_three_pow_gt_one hSv0' hKv0
  have hgap_u0 : (3 : ℤ) ^ circuitOdds u₀ ≤ (82 * (circuitOdds u₀ : ℤ) + 1) * |cutDenZ u₀| :=
    two_sided_gap_bound_t13 (by omega) (by omega) (by omega)
  have hgap_v0 : (3 : ℤ) ^ circuitOdds v₀ ≤ (82 * (circuitOdds v₀ : ℤ) + 1) * |cutDenZ v₀| :=
    two_sided_gap_bound_t13 (by omega) (by omega) (by omega)
  have hsm_mul :
      let kmod : ℕ := if isL then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if isL then circuitOdds v₀ else circuitOdds u₀
      (82 * (kmod : ℤ) + 1) * (C + 1) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ Meff := by
    dsimp only at hsmall ⊢
    calc _ < (3 : ℤ) ^ d_exp * (3 : ℤ) ^ (if isL then circuitOdds v₀ else circuitOdds u₀) :=
          mul_lt_mul_of_pos_right hsmall.2 (by positivity)
      _ = (3 : ℤ) ^ ((if isL then circuitOdds v₀ else circuitOdds u₀) + d_exp) := by
          rw [← pow_add, Nat.add_comm]
      _ ≤ (3 : ℤ) ^ Meff := pow_le_pow_right₀ (by norm_num) hsmall.1
  apply sbState_contradiction_a0 (isL := isL) (C := C) (by omega) (by omega) (by omega) (by omega)
    hMle hMeff one_pos
    (G := 82 * ((if isL then circuitOdds u₀ else circuitOdds v₀ : ℕ) : ℤ) + 1) (by positivity)
  · cases isL <;> [exact abs_cutDenZ_le_three_pow ht0.1; exact abs_cutDenZ_le_three_pow ht0.2.1]
  · cases isL <;> [exact hgt_u0; exact hgt_v0]
  · cases isL <;> [exact hgap_v0; exact hgap_u0]
  · cases isL <;> exact hsm_mul
  · exact hst

/-- **Flagship 1 — T13-Compressed Flat `B = 1` Collatz Cycle Exclusion (`4.3×–7.1×` smaller fixed arc `M`!).** -/
theorem sb_descent_flat_B1_t13_a0_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {d_exp x : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hX' : FlatWord X') (hKX : circuitOdds X' = circuitOdds X)
    (hSX : circuitSteps X' = circuitSteps X) (hKX1 : 1 ≤ circuitOdds X)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) 1 X')
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ circuitOdds Mw ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_24b hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hgap : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound_t13 (S := circuitSteps (u ++ v)) (K := K)
      (by rw [steps_append]; omega) (by show 1 ≤ circuitOdds (u ++ v); rw [odds_append]; omega) hmax
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ K| = cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hdiscX := christoffel_prefix_disc_one_24b huv heq
  -- Bound `|W(X') - W(X)| ≤ K · 3^K(X)` via `nonflat_bounded_disc_circuitOffset_le` & `flat_defect_pos_sum`!
  -- Wait: on flat words, `6 * flatDefectWeight w = defectZ w = circuitOffset w - cutDenZ w ≤ circuitOffset w + 3^K(w)`.
  -- Actually even tighter: use `flat_defect_pos_sum` + `nonflat_bounded_disc_defectZ_bound`:
  -- Wait: `6 * flatDefectWeight w = defectZ w ≤ (K(w) + 1) * 4 * 3^K(w)` → `6 * W ≤ 4 * (K(w) + 1) * 3^K(w) ≤ 6 * K * 3^K(w)` whenever `K(w) + 1 ≤ K` (or `4 * (K + 1) ≤ 6 * K` for `K ≥ 2`!)!!
  have hW_bound : ∀ Z : List Circuit, FlatWord Z → circuitOdds Z ≤ K →
      PrefixDiscrepancyLe24 K (circuitSteps (u ++ v)) 1 Z →
      flatDefectWeight Z ≤ K * 3 ^ circuitOdds Z := by
    intro Z hZ hKZ hdiscZ
    have hrZ : ∀ c ∈ Z, 1 ≤ c.rise := fun c hc => by
      rcases hZ c hc with rfl | rfl <;> decide
    have hdef := nonflat_bounded_disc_defectZ_bound (K := K) (S := circuitSteps (u ++ v)) (B := 1)
      (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup hKZ hrZ hdiscZ
    have h6 : defectZ Z = 6 * (flatDefectWeight Z : ℤ) := flat_defect_pos_sum hZ
    rw [h6, abs_of_nonneg (by positivity)] at hdef
    have hK2 : 2 ≤ K := by show 2 ≤ circuitOdds (u ++ v); rw [odds_append]; omega
    have h6le : 6 * (flatDefectWeight Z : ℤ) ≤ 6 * ((K : ℤ) * (3 : ℤ) ^ circuitOdds Z) := by
      have h46 : 4 * ((circuitOdds Z + 1 : ℕ) : ℤ) ≤ 6 * (K : ℤ) := by push_cast; omega
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ circuitOdds Z := by positivity
      calc 6 * (flatDefectWeight Z : ℤ)
          ≤ ((circuitOdds Z + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (1 + 1) * (3 : ℤ) ^ circuitOdds Z := hdef
        _ = (4 * ((circuitOdds Z + 1 : ℕ) : ℤ)) * (3 : ℤ) ^ circuitOdds Z := by ring
        _ ≤ (6 * (K : ℤ)) * (3 : ℤ) ^ circuitOdds Z := mul_le_mul_of_nonneg_right h46 h3nn
        _ = 6 * ((K : ℤ) * (3 : ℤ) ^ circuitOdds Z) := by ring
    exact_mod_cast (by linarith : (flatDefectWeight Z : ℤ) ≤ (K : ℤ) * (3 : ℤ) ^ circuitOdds Z)
  have hWX' := hW_bound X' hX' (by omega) hdisc
  have hWX := hW_bound X hX (by omega) hdiscX
  rw [hKX] at hWX'
  have hBdW : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| * (3 : ℤ) ^ circuitOdds Mw ≤
      (K : ℤ) * (3 : ℤ) ^ K := by
    have hdiff : |(flatDefectWeight X' : ℤ) - (flatDefectWeight X : ℤ)| ≤
        (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by
      have ha : (flatDefectWeight X' : ℤ) ≤ (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by exact_mod_cast hWX'
      have hb : (flatDefectWeight X : ℤ) ≤ (K : ℤ) * (3 : ℤ) ^ circuitOdds X := by exact_mod_cast hWX
      have h0a : (0 : ℤ) ≤ flatDefectWeight X' := Int.natCast_nonneg _
      have h0b : (0 : ℤ) ≤ flatDefectWeight X := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((K : ℤ) * (3 : ℤ) ^ circuitOdds X) * (3 : ℤ) ^ circuitOdds Mw :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = (K : ℤ) * (3 : ℤ) ^ K := by rw [hKw, pow_add]; ring
  have hst0 := sbState_init huv heq hX' hSX hKX1 le_rfl one_pos (by positivity)
    (by positivity) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdW hcyc
  have hst : SBState u v true (circuitOdds Mw) (circuitOdds Mw) 1
      ((82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))) := by
    simpa only [one_mul] using hst0
  have hdesc := sbState_descend_t13_a0 p h0 hMle le_rfl one_pos hmax ht hst
  have hmax0 : circuitOdds u₀ + circuitOdds v₀ ≤ 10 ^ 105 := by
    have ⟨h1, h2⟩ := sbBuild_counts_ge_24b p u₀ v₀
    change circuitOdds u₀ ≤ circuitOdds u at h1
    change circuitOdds v₀ ≤ circuitOdds v at h2
    have : circuitOdds u + circuitOdds v = K := (odds_append u v).symm
    omega
  exact sbState_t13_close_a0 h0 hKu0 hKv0 hmax0 hMle le_rfl (tightBounds_descend_24b h0 p ht)
    hsmall hdesc

/-- **Flagship 2A — Non-Flat Bounded-Discrepancy `3n + d` / Collatz Exclusion (ALL `M`, ZERO `FlatWord X'`!).**
Excludes EVERY arbitrary non-flat circuit word `X' ++ Mw` (`k_i ≥ 1, l_i ≥ 1` unrestricted!)
of upper discrepancy `≤ B` (`1 ≤ B`) with ZERO upper bound on `K(Mw)`. -/
theorem sb_descent_nonflat_bounded_disc_no_dcycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {B d x : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw) (hB1 : 1 ≤ B)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) B X')
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hd : 0 < d) (hd_lt_u0 : (d : ℤ) < |cutDenZ u₀|) (hd_lt_v0 : (d : ℤ) < |cutDenZ v₀|)
    (hsmall_a0 :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (d : ℤ) * (82 * (K : ℤ) + 1) *
        (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit d
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      (82 * (kmod : ℤ) + 1) * (res.2 + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ (circuitOdds Mw - 1))
    (hsmall_apos :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (d : ℤ) * (82 * (K : ℤ) + 1) *
        (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit d
      let kmin : ℕ := min (circuitOdds u₀) (circuitOdds v₀)
      (82 * (kmin : ℤ) + 1) * (3 * res.2 + d) < (3 : ℤ) ^ kmin) :
    ¬ DPath d x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  have hcyc : cutDenZ (u ++ v) ∣ (d : ℤ) * defectZ (X' ++ Mw) := by
    rw [← hDeq]; exact dcycle_dvd_defectZ_24b hp
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hDpos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ; have : (3 : ℤ) ^ K < 2 ^ circuitSteps (u ++ v) := by exact_mod_cast hlt
    linarith
  have hgap : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound_t13 (S := circuitSteps (u ++ v)) (K := K)
      (by rw [steps_append]; omega) (by show 1 ≤ circuitOdds (u ++ v); rw [odds_append]; omega) hmax
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ K| = cutDenZ (u ++ v) := abs_of_pos hDpos
    rwa [habs] at h1
  have hvalX' : ValidWord X' := fun c hc => dpath_valid hp c (List.mem_append_left Mw hc)
  have hrX' : ∀ c ∈ X', 1 ≤ c.rise := fun c hc => (hvalX' c hc).1
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hrX : ∀ c ∈ X, 1 ≤ c.rise := fun c hc => by rcases hX c hc with rfl | rfl <;> decide
  have hdiscX : PrefixDiscrepancyLe24 K (circuitSteps (u ++ v)) B X := by
    intro q s hqs
    have h1 := christoffel_prefix_disc_one_24b huv heq q s hqs
    have hBK : 1 * K ≤ B * K := Nat.mul_le_mul_right K hB1
    have hKe : circuitOdds (u ++ v) = K := rfl
    rw [hKe] at h1
    omega
  have hDX' := nonflat_bounded_disc_defectZ_bound
    (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup (by omega) hrX' hdisc
  have hDX := nonflat_bounded_disc_defectZ_bound
    (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup (by omega) hrX hdiscX
  rw [hKX] at hDX'
  have hBdD : |defectZ X' - defectZ X| * (3 : ℤ) ^ (circuitOdds Mw - 1) ≤
      ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ K := by
    have hdiff : |defectZ X' - defectZ X| ≤
        (2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by
      have htri : |defectZ X' - defectZ X| ≤ |defectZ X'| + |defectZ X| := abs_sub _ _
      have h2K : 2 * ((circuitOdds X + 1 : ℕ) : ℤ) ≤ 2 * (K : ℤ) + 1 := by push_cast; omega
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by positivity
      calc |defectZ X' - defectZ X|
          ≤ |defectZ X'| + |defectZ X| := htri
        _ ≤ (2 * ((circuitOdds X + 1 : ℕ) : ℤ)) * ((2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) := by
            linarith
        _ ≤ (2 * (K : ℤ) + 1) * ((2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) :=
            mul_le_mul_of_nonneg_right h2K hpos
        _ = (2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by ring
    have h3le : (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ (circuitOdds Mw - 1) ≤ (3 : ℤ) ^ K := by
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
    calc |defectZ X' - defectZ X| * (3 : ℤ) ^ (circuitOdds Mw - 1)
        ≤ ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) *
            (3 : ℤ) ^ (circuitOdds Mw - 1) := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) *
            ((3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ (circuitOdds Mw - 1)) := by ring
      _ ≤ ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ K :=
          mul_le_mul_of_nonneg_left h3le (by positivity)
  cases initL
  · have hst := sbState_init_nonflat_R huv heq hSX hKM1 le_rfl (by exact_mod_cast hd) (by positivity)
      (by positivity) hDpos ht.2.1 hgap hBdD hcyc
    exact sbState_refute_t13_all_M p h0 (by exact_mod_cast hd) (by positivity) hmax
      hd_lt_u0 hd_lt_v0 hsmall_a0 hsmall_apos ht hst
  · have hst := sbState_init_nonflat_L huv heq hKX hSX hKM1 le_rfl (by exact_mod_cast hd) (by positivity)
      (by positivity) hDpos (abs_cutDenZ_le_three_pow ht.1) hgap hBdD hcyc
    exact sbState_refute_t13_all_M p h0 (by exact_mod_cast hd) (by positivity) hmax
      hd_lt_u0 hd_lt_v0 hsmall_a0 hsmall_apos ht hst

/-- **Flagship 2B — Sharp `a = 0` Non-Flat Bounded-Discrepancy Collatz Cycle Exclusion (ZERO `FlatWord X'`!).**
Supports dual-mode (`u`-form / `v`-form) T13 descent, achieving `M_nf = 143` (`99.925%`) at `q_13`
through `M_nf = 640` (`99.9999995%`) at `q_23` for ARBITRARY non-flat circuit words of upper
discrepancy `≤ B`. -/
theorem sb_descent_nonflat_bounded_disc_a0_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {B d_exp x : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw) (hB1 : 1 ≤ B)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) B X')
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (82 * (K : ℤ) + 1) *
        (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ circuitOdds Mw - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_24b hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hgap : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound_t13 (S := circuitSteps (u ++ v)) (K := K)
      (by rw [steps_append]; omega) (by show 1 ≤ circuitOdds (u ++ v); rw [odds_append]; omega) hmax
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ K| = cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  have hrX' : ∀ c ∈ X', 1 ≤ c.rise := fun c hc => (circuitPath_valid hp c (List.mem_append_left Mw hc)).1
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hrX : ∀ c ∈ X, 1 ≤ c.rise := fun c hc => by rcases hX c hc with rfl | rfl <;> decide
  have hdiscX : PrefixDiscrepancyLe24 K (circuitSteps (u ++ v)) B X := by
    intro q s hqs
    have h1 := christoffel_prefix_disc_one_24b huv heq q s hqs
    have hBK : 1 * K ≤ B * K := Nat.mul_le_mul_right K hB1
    have hKe : circuitOdds (u ++ v) = K := rfl
    rw [hKe] at h1
    omega
  have hDX' := nonflat_bounded_disc_defectZ_bound
    (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup (by omega) hrX' hdisc
  have hDX := nonflat_bounded_disc_defectZ_bound
    (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup (by omega) hrX hdiscX
  rw [hKX] at hDX'
  have hBdD : |defectZ X' - defectZ X| * (3 : ℤ) ^ (circuitOdds Mw - 1) ≤
      ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ K := by
    have hdiff : |defectZ X' - defectZ X| ≤
        (2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by
      have htri : |defectZ X' - defectZ X| ≤ |defectZ X'| + |defectZ X| := abs_sub _ _
      have h2K : 2 * ((circuitOdds X + 1 : ℕ) : ℤ) ≤ 2 * (K : ℤ) + 1 := by push_cast; omega
      have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by positivity
      calc |defectZ X' - defectZ X|
          ≤ |defectZ X'| + |defectZ X| := htri
        _ ≤ (2 * ((circuitOdds X + 1 : ℕ) : ℤ)) * ((2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) := by
            linarith
        _ ≤ (2 * (K : ℤ) + 1) * ((2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) :=
            mul_le_mul_of_nonneg_right h2K hpos
        _ = (2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X := by ring
    have h3le : (3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ (circuitOdds Mw - 1) ≤ (3 : ℤ) ^ K := by
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
    calc |defectZ X' - defectZ X| * (3 : ℤ) ^ (circuitOdds Mw - 1)
        ≤ ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1) * (3 : ℤ) ^ circuitOdds X) *
            (3 : ℤ) ^ (circuitOdds Mw - 1) := mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) *
            ((3 : ℤ) ^ circuitOdds X * (3 : ℤ) ^ (circuitOdds Mw - 1)) := by ring
      _ ≤ ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)) * (3 : ℤ) ^ K :=
          mul_le_mul_of_nonneg_left h3le (by positivity)
  have hmax0 : circuitOdds u₀ + circuitOdds v₀ ≤ 10 ^ 105 := by
    have ⟨h1, h2⟩ := sbBuild_counts_ge_24b p u₀ v₀
    change circuitOdds u₀ ≤ circuitOdds u at h1
    change circuitOdds v₀ ≤ circuitOdds v at h2
    have : circuitOdds u + circuitOdds v = K := (odds_append u v).symm
    omega
  have hMle' : (circuitOdds Mw - 1) + 1 ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  cases initL
  · have hst0 := sbState_init_nonflat_R huv heq hSX hKM1 le_rfl one_pos (by positivity)
      (by positivity) hDpos0 ht.2.1 hgap hBdD hcyc
    have hst : SBState u v false (circuitOdds Mw - 1) (circuitOdds Mw - 1) 1
        ((82 * (K : ℤ) + 1) * (2 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)))) := by
      simpa only [one_mul] using hst0
    have hdesc := sbState_descend_t13_a0 p h0 hMle' le_rfl one_pos hmax ht hst
    exact sbState_t13_close_a0 h0 hKu0 hKv0 hmax0 hMle' le_rfl (tightBounds_descend_24b h0 p ht)
      hsmall hdesc
  · have hst0 := sbState_init_nonflat_L huv heq hKX hSX hKM1 le_rfl one_pos (by positivity)
      (by positivity) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdD hcyc
    have hst : SBState u v true (circuitOdds Mw - 1) (circuitOdds Mw - 1) 1
        ((82 * (K : ℤ) + 1) * (1 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (B + 1)))) := by
      simpa only [one_mul] using hst0
    have hdesc := sbState_descend_t13_a0 p h0 hMle' le_rfl one_pos hmax ht hst
    exact sbState_t13_close_a0 h0 hKu0 hKv0 hmax0 hMle' le_rfl (tightBounds_descend_24b h0 p ht)
      hsmall hdesc

/-- **Flagship 3 — COMPLETELY UNRESTRICTED Arbitrary-Circuit-Word Collatz Cycle Exclusion
(ZERO `FlatWord`, ZERO rise cap, ZERO fall cap, ZERO discrepancy cap!).**
Excludes **100% of ALL arbitrary circuit words `X'`** matching the prefix signature `(K(X), S(X))`
up to **`60.8%–71.7%`** of `K` (within `1.3%` of the sharp `1 / (2 - log₃ 2) ≈ 73.04%` ceiling)! -/
theorem sb_descent_nonflat_unrestricted_a0_no_cycle (p : List Bool)
    {u₀ v₀ X X' Mw : List Circuit} {d_exp x : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hKX : circuitOdds X' = circuitOdds X) (hSX : circuitSteps X' = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀)
    (h137 : (137 * circuitOdds X) / 100 + 1 ≤
      circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 97 else 98
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - 1 - (137 * circuitOdds X) / 100 ∧
        (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (X' ++ Mw) x := by
  intro hp
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set Meff := K - 1 - (137 * circuitOdds X) / 100
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  obtain ⟨hKu, hSu, hKv, hSv⟩ := sp_counts_24b huv
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : circuitSteps (u ++ v) = circuitSteps X + circuitSteps Mw := by rw [heq, steps_append]
  have hne : X' ++ Mw ≠ [] := by
    intro hnil
    have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
    rw [odds_append, hKX] at this; omega
  have hDeq : cutDenZ (X' ++ Mw) = cutDenZ (u ++ v) := by
    unfold cutDenZ; rw [odds_append, steps_append, hKX, hSX, ← hKw, ← hSw]
  obtain ⟨hcyc0, hDpos0⟩ := cycle_dvd_defectZ_24b hp hne
  rw [hDeq] at hcyc0 hDpos0
  have hcyc : cutDenZ (u ++ v) ∣ (1 : ℤ) * defectZ (X' ++ Mw) := by simpa using hcyc0
  have ht : TightBounds u v := tightBounds_of_top huv hlt hup
  have hgap : (3 : ℤ) ^ K ≤ (82 * (K : ℤ) + 1) * cutDenZ (u ++ v) := by
    have h1 := two_sided_gap_bound_t13 (S := circuitSteps (u ++ v)) (K := K)
      (by rw [steps_append]; omega) (by show 1 ≤ circuitOdds (u ++ v); rw [odds_append]; omega) hmax
    have habs : |(2 : ℤ) ^ circuitSteps (u ++ v) - (3 : ℤ) ^ K| = cutDenZ (u ++ v) := abs_of_pos hDpos0
    rwa [habs] at h1
  -- Sharp universal bound on BOTH `X'` and `X` using ONLY `1 ≤ c.fall`!
  have hfX' : ∀ c ∈ X', 1 ≤ c.fall := fun c hc => (circuitPath_valid hp c (List.mem_append_left Mw hc)).2
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  have hX : FlatWord X := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).1
  have hfX : ∀ c ∈ X, 1 ≤ c.fall := fun c hc => by rcases hX c hc with rfl | rfl <;> decide
  have hDX' := nonflat_unrestricted_defectZ_bound hfX'
  have hDX := nonflat_unrestricted_defectZ_bound hfX
  rw [hKX, hSX] at hDX'
  have h2SX : 2 ^ circuitSteps X ≤ 4 * 3 ^ circuitOdds X := by
    have hdiscX := christoffel_prefix_disc_one_24b huv heq X [] (List.append_nil X).symm
    have h := discrepancy_term_le_24b
      (by show 0 < circuitOdds (u ++ v); rw [odds_append]; omega) hup le_rfl (by omega) hdiscX
    simpa only [Nat.sub_self, pow_zero, mul_one, show 2 ^ (1 + 1) = 4 by norm_num] using h
  have hexpX := nonflat_unrestricted_exp_bound (circuitOdds_le_circuitSteps X) h2SX
  have hBdD : |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff ≤ 24 * (3 : ℤ) ^ K := by
    have hdiff : |defectZ X' - defectZ X| ≤ 24 * (3 : ℤ) ^ ((137 * circuitOdds X) / 100) := by
      have htri : |defectZ X' - defectZ X| ≤ |defectZ X'| + |defectZ X| := abs_sub _ _
      linarith
    have h3le : (3 : ℤ) ^ ((137 * circuitOdds X) / 100) * (3 : ℤ) ^ Meff ≤ (3 : ℤ) ^ K := by
      rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); omega
    calc |defectZ X' - defectZ X| * (3 : ℤ) ^ Meff
        ≤ (24 * (3 : ℤ) ^ ((137 * circuitOdds X) / 100)) * (3 : ℤ) ^ Meff :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
      _ = 24 * ((3 : ℤ) ^ ((137 * circuitOdds X) / 100) * (3 : ℤ) ^ Meff) := by ring
      _ ≤ 24 * (3 : ℤ) ^ K := mul_le_mul_of_nonneg_left h3le (by norm_num)
  have hMeff_le : Meff ≤ circuitOdds Mw - 1 := by omega
  have hMle' : (circuitOdds Mw - 1) + 1 ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  have hmax0 : circuitOdds u₀ + circuitOdds v₀ ≤ 10 ^ 105 := by
    have ⟨h1, h2⟩ := sbBuild_counts_ge_24b p u₀ v₀
    change circuitOdds u₀ ≤ circuitOdds u at h1
    change circuitOdds v₀ ≤ circuitOdds v at h2
    have : circuitOdds u + circuitOdds v = K := (odds_append u v).symm
    omega
  cases initL
  · have hst0 := sbState_init_nonflat_R huv heq hSX hKM1 hMeff_le one_pos (by positivity)
      (by norm_num) hDpos0 ht.2.1 hgap hBdD hcyc
    have hst : SBState u v false (circuitOdds Mw - 1) Meff 1 ((82 * (K : ℤ) + 1) * 98) := by
      simpa only [one_mul, show (2 : ℤ) + 4 * 24 = 98 by norm_num] using hst0
    have hdesc := sbState_descend_t13_a0 p h0 hMle' hMeff_le one_pos hmax ht hst
    exact sbState_t13_close_a0 h0 hKu0 hKv0 hmax0 hMle' hMeff_le (tightBounds_descend_24b h0 p ht)
      hsmall hdesc
  · have hst0 := sbState_init_nonflat_L huv heq hKX hSX hKM1 hMeff_le one_pos (by positivity)
      (by norm_num) hDpos0 (abs_cutDenZ_le_three_pow ht.1) hgap hBdD hcyc
    have hst : SBState u v true (circuitOdds Mw - 1) Meff 1 ((82 * (K : ℤ) + 1) * 97) := by
      simpa only [one_mul, show (1 : ℤ) + 4 * 24 = 97 by norm_num] using hst0
    have hdesc := sbState_descend_t13_a0 p h0 hMle' hMeff_le one_pos hmax ht hst
    exact sbState_t13_close_a0 h0 hKu0 hKv0 hmax0 hMle' hMeff_le (tightBounds_descend_24b h0 p ht)
      hsmall hdesc

end NonFlatSBDescent

/-! ## Section 4: Arbitrary-Position Subword-Anchor Theorems & Frozen `Collatz.iter` Anchoring -/

section SubwordAnchorAndClasses

/-- **General non-flat rotation and power closure (NO `FlatWord` hypothesis!):**
If a nonempty valid circuit word `w` carries no closed `CircuitPath`, then neither does any power
`r ≥ 1` of any cyclic rotation `b' ++ a'` of `w`. -/
theorem no_cycle_rotation_power_closed_nonflat {w a' b' : List Circuit} {r x : ℕ}
    (hv : ValidWord w) (hne : w ≠ []) (hno : ∀ y : ℕ, ¬ CircuitPath y w y)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ CircuitPath x (wordPow (b' ++ a') r) x := by
  intro hp
  have hvr : ValidWord (b' ++ a') := by
    intro c hc
    rw [hrot] at hv
    rcases List.mem_append.mp hc with hb | ha
    · exact hv c (List.mem_append_right a' hb)
    · exact hv c (List.mem_append_left b' ha)
  have hner : b' ++ a' ≠ [] := by
    intro h
    obtain ⟨hb, ha⟩ := List.append_eq_nil_iff.mp h
    exact hne (by rw [hrot, ha, hb]; rfl)
  obtain ⟨-, -, y, hy⟩ := power_cycle_descends hr hvr hner hp
  obtain ⟨z, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hy
  exact hno z (hrot ▸ Collatz.Wave15D.circuitPath_rotate h1 h2)

/-- **Arbitrary-Position Subword-Anchor Theorem (Bounded Discrepancy, Non-Flat):**
ANY Collatz cycle word `w = A ++ Mw ++ B` containing the tiny `O(log K)`–`O(log² K)` Christoffel
subword `Mw` **ANYWHERE** inside its period (with `B`-discrepancy on the complementary arc `B ++ A`,
and arbitrary non-flat rises/falls!) carries NO Collatz cycle. -/
theorem nonflat_bounded_disc_subword_anywhere_no_cycle (p : List Bool)
    {u₀ v₀ X A Mw B_suf : List Circuit} {Bdisc d_exp x : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hKX : circuitOdds (B_suf ++ A) = circuitOdds X)
    (hSX : circuitSteps (B_suf ++ A) = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw) (hB1 : 1 ≤ Bdisc)
    (hdisc : PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) Bdisc (B_suf ++ A))
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (82 * (K : ℤ) + 1) *
        (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (Bdisc + 1)))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ circuitOdds Mw - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (A ++ Mw ++ B_suf) x := by
  intro hp
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y ((B_suf ++ A) ++ Mw) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  exact sb_descent_nonflat_bounded_disc_a0_no_cycle p initL h0 hKu0 hKv0 heq hKX hSX hKM1 hB1
    hdisc hmax hlt hup hMle hsmall hrot

/-- **Arbitrary-Position Subword-Anchor Theorem (COMPLETELY UNRESTRICTED Non-Flat Parity!):**
ANY Collatz cycle word `w = A ++ Mw ++ B` of signature `(K, S)` containing the Christoffel subword
`Mw` **ANYWHERE** inside its period — with **ZERO** flatness, **ZERO** rise/fall cap, and **ZERO**
discrepancy assumption on `A` and `B`! — carries NO Collatz cycle. -/
theorem nonflat_unrestricted_subword_anywhere_no_cycle (p : List Bool)
    {u₀ v₀ X A Mw B_suf : List Circuit} {d_exp x : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (heq : (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw)
    (hKX : circuitOdds (B_suf ++ A) = circuitOdds X)
    (hSX : circuitSteps (B_suf ++ A) = circuitSteps X)
    (hKM1 : 1 ≤ circuitOdds Mw)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀)
    (h137 : (137 * circuitOdds X) / 100 + 1 ≤
      circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 97 else 98
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - 1 - (137 * circuitOdds X) / 100 ∧
        (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) :
    ¬ CircuitPath x (A ++ Mw ++ B_suf) x := by
  intro hp
  obtain ⟨y, h1, h2⟩ := Collatz.Wave15D.circuitPath_split_append hp
  have hrot : CircuitPath y ((B_suf ++ A) ++ Mw) y := by
    have h := Collatz.Wave15D.circuitPath_rotate h1 h2
    rwa [← List.append_assoc] at h
  exact sb_descent_nonflat_unrestricted_a0_no_cycle p initL h0 hKu0 hKv0 heq hKX hSX hKM1
    hmax hlt hup hMle h137 hsmall hrot

/-- **Wave 24B Class 1 (`T13FlatB1Class`):** T13-compressed flat `B = 1` prefix rewrites
(`M = 141` at `q_13` through `M = 640` at `q_23`, `4.3×–7.1×` smaller than Wave 24A). -/
def T13FlatB1Class (w : List Circuit) : Prop :=
  ∃ (p : List Bool) (u₀ v₀ X X' Mw : List Circuit) (d_exp : ℕ),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
    3 ≤ circuitOdds u₀ ∧ 3 ≤ circuitOdds v₀ ∧
    (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw ∧
    FlatWord X' ∧ circuitOdds X' = circuitOdds X ∧ circuitSteps X' = circuitSteps X ∧
    1 ≤ circuitOdds X ∧
    PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) 1 X' ∧
    circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 ∧
    3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    circuitOdds Mw + 1 ≤ circuitOdds u₀ + circuitOdds v₀ ∧
    (let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
     let Cinit : ℤ := (82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))
     let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
       (circuitOdds v₀, circuitSteps v₀) true Cinit 1
     let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
     let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
     kmul + d_exp ≤ circuitOdds Mw ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) ∧
    w = X' ++ Mw

/-- **Wave 24B Class 2 (`NonFlatBoundedDiscClass`):** Arbitrary non-flat valid circuit words
`A ++ Mw ++ B_suf` containing an `O(log K)`–`O(log² K)` Christoffel subword `Mw` anywhere inside
their period, with `B`-discrepancy on `B_suf ++ A` (ZERO `FlatWord` assumption!). -/
def NonFlatBoundedDiscClass (w : List Circuit) : Prop :=
  ∃ (p : List Bool) (u₀ v₀ X A Mw B_suf : List Circuit) (Bdisc d_exp : ℕ) (initL : Bool),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
    3 ≤ circuitOdds u₀ ∧ 3 ≤ circuitOdds v₀ ∧
    (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw ∧
    ValidWord A ∧ ValidWord B_suf ∧
    circuitOdds (B_suf ++ A) = circuitOdds X ∧ circuitSteps (B_suf ++ A) = circuitSteps X ∧
    1 ≤ circuitOdds Mw ∧ 1 ≤ Bdisc ∧
    PrefixDiscrepancyLe24 (circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
      (circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)) Bdisc (B_suf ++ A) ∧
    circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 ∧
    3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀ ∧
    (let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
     let c0 : ℤ := if initL then 1 else 2
     let Cinit : ℤ := (82 * (K : ℤ) + 1) *
       (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (Bdisc + 1)))
     let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
       (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
     let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
     let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
     kmul + d_exp ≤ circuitOdds Mw - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) ∧
    w = A ++ Mw ++ B_suf

/-- **Wave 24B Class 3 (`NonFlatUnrestrictedClass`):** COMPLETELY UNRESTRICTED arbitrary valid
circuit words `A ++ Mw ++ B_suf` containing the Christoffel subword `Mw` anywhere inside their
period (ZERO flatness, ZERO rise cap, ZERO fall cap, ZERO discrepancy cap!). -/
def NonFlatUnrestrictedClass (w : List Circuit) : Prop :=
  ∃ (p : List Bool) (u₀ v₀ X A Mw B_suf : List Circuit) (d_exp : ℕ) (initL : Bool),
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ ∧
    3 ≤ circuitOdds u₀ ∧ 3 ≤ circuitOdds v₀ ∧
    (sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2 = X ++ Mw ∧
    ValidWord A ∧ ValidWord B_suf ∧
    circuitOdds (B_suf ++ A) = circuitOdds X ∧ circuitSteps (B_suf ++ A) = circuitSteps X ∧
    1 ≤ circuitOdds Mw ∧
    circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105 ∧
    3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀ ∧
    (137 * circuitOdds X) / 100 + 1 ≤
      circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
    (let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
     let c0 : ℤ := if initL then 97 else 98
     let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
     let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
       (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
     let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
     let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
     kmul + d_exp ≤ K - 1 - (137 * circuitOdds X) / 100 ∧
       (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp) ∧
    w = A ++ Mw ++ B_suf

theorem t13_flat_B1_class_no_cycle {w : List Circuit} {x : ℕ} (h : T13FlatB1Class w) :
    ¬ CircuitPath x w x := by
  rcases h with ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hX', hKX, hSX, hKX1, hdisc,
    hmax, hlt, hup, hMle, hsm, rfl⟩
  exact sb_descent_flat_B1_t13_a0_no_cycle p h0 hKu0 hKv0 heq hX' hKX hSX hKX1 hdisc hmax hlt hup
    hMle hsm

theorem nonflat_bounded_disc_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : NonFlatBoundedDiscClass w) : ¬ CircuitPath x w x := by
  rcases h with ⟨p, u₀, v₀, X, A, Mw, B_suf, Bdisc, d_exp, initL, h0, hKu0, hKv0, heq, -, -, hKX,
    hSX, hKM1, hB1, hdisc, hmax, hlt, hup, hMle, hsm, rfl⟩
  exact nonflat_bounded_disc_subword_anywhere_no_cycle p initL h0 hKu0 hKv0 heq hKX hSX hKM1 hB1
    hdisc hmax hlt hup hMle hsm

theorem nonflat_unrestricted_class_no_cycle {w : List Circuit} {x : ℕ}
    (h : NonFlatUnrestrictedClass w) : ¬ CircuitPath x w x := by
  rcases h with ⟨p, u₀, v₀, X, A, Mw, B_suf, d_exp, initL, h0, hKu0, hKv0, heq, -, -, hKX, hSX,
    hKM1, hmax, hlt, hup, hMle, h137, hsm, rfl⟩
  exact nonflat_unrestricted_subword_anywhere_no_cycle p initL h0 hKu0 hKv0 heq hKX hSX hKM1 hmax
    hlt hup hMle h137 hsm

/-- **Direct anchoring of ALL Wave 24B classes (including non-flat words, all cyclic rotations,
and all powers `r ≥ 1`) to frozen `Collatz.iter` (NO `FlatWord` assumption!).** -/
theorem wave24b_classes_anchored_to_frozen_iter {r x : ℕ} {w a' b' : List Circuit}
    (hcl : T13FlatB1Class w ∨ NonFlatBoundedDiscClass w ∨ NonFlatUnrestrictedClass w)
    (hrot : w = a' ++ b') (hr : 1 ≤ r) :
    ¬ (CircuitPath x (wordPow (b' ++ a') r) x ∧
        Collatz.iter (circuitTicks (wordPow (b' ++ a') r)) x = x) := by
  rintro ⟨hp, -⟩
  rcases hcl with h1 | h2 | h3
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => t13_flat_B1_class_no_cycle h1
    rcases h1 with ⟨p, u₀, v₀, X, X', Mw, -, h0, -, -, heq, hX', hKX, -, hKX1, -, -, -, -, -, -, rfl⟩
    have hflat : FlatWord ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
      Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b (sbBuild_standard p h0))
    have hMw : FlatWord Mw := (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
    have hv : ValidWord (X' ++ Mw) :=
      Collatz.Wave15D.flat_valid (Collatz.Wave15D.flat_append_iff.mpr ⟨hX', hMw⟩)
    have hne : X' ++ Mw ≠ [] := by
      intro hnil
      have : circuitOdds (X' ++ Mw) = 0 := by rw [hnil]; rfl
      rw [odds_append, hKX] at this; omega
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => nonflat_bounded_disc_class_no_cycle h2
    rcases h2 with ⟨p, u₀, v₀, X, A, Mw, B_suf, -, -, -, h0, -, -, heq, hVA, hVB, -, -, hKM1,
      -, -, -, -, -, -, -, rfl⟩
    have hflat : FlatWord ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
      Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b (sbBuild_standard p h0))
    have hVMw : ValidWord Mw :=
      Collatz.Wave15D.flat_valid (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
    have hv : ValidWord (A ++ Mw ++ B_suf) := by
      intro c hc
      rcases List.mem_append.mp hc with hAM | hB
      · rcases List.mem_append.mp hAM with hA | hM
        · exact hVA c hA
        · exact hVMw c hM
      · exact hVB c hB
    have hne : A ++ Mw ++ B_suf ≠ [] := by
      intro hnil
      have : circuitOdds (A ++ Mw ++ B_suf) = 0 := by rw [hnil]; rfl
      rw [odds_append, odds_append] at this; omega
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp
  · have hno : ∀ y : ℕ, ¬ CircuitPath y w y := fun _ => nonflat_unrestricted_class_no_cycle h3
    rcases h3 with ⟨p, u₀, v₀, X, A, Mw, B_suf, -, -, h0, -, -, heq, hVA, hVB, -, -, hKM1,
      -, -, -, -, -, -, rfl⟩
    have hflat : FlatWord ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) :=
      Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b (sbBuild_standard p h0))
    have hVMw : ValidWord Mw :=
      Collatz.Wave15D.flat_valid (Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)).2
    have hv : ValidWord (A ++ Mw ++ B_suf) := by
      intro c hc
      rcases List.mem_append.mp hc with hAM | hB
      · rcases List.mem_append.mp hAM with hA | hM
        · exact hVA c hA
        · exact hVMw c hM
      · exact hVB c hB
    have hne : A ++ Mw ++ B_suf ≠ [] := by
      intro hnil
      have : circuitOdds (A ++ Mw ++ B_suf) = 0 := by rw [hnil]; rfl
      rw [odds_append, odds_append] at this; omega
    exact no_cycle_rotation_power_closed_nonflat hv hne hno hrot hr hp

end SubwordAnchorAndClasses

/-! ## Section 5: Strictly Non-Flat Exponential Cardinality Constructions (`¬ FlatWord w`) -/

section NonFlatCardinality

private def expandBlocks24b (bs : List Bool) : List Circuit :=
  bs.flatMap fun b => if b then [⟨1, 1⟩, ⟨2, 1⟩] else [⟨2, 1⟩]

private theorem expandBlocks24b_countOneOne (bs : List Bool) :
    countOneOne (expandBlocks24b bs) = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · have hne : (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩ := by decide
      rw [show expandBlocks24b (false :: rest) = ⟨2, 1⟩ :: expandBlocks24b rest from rfl]
      rw [show List.count true (false :: rest) = List.count true rest by simp]
      rw [← ih]; simp [countOneOne, hne]
    · have hne : (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩ := by decide
      rw [show expandBlocks24b (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks24b rest from rfl]
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, ← ih]
      simp [countOneOne, hne]

private theorem standardPair_block_decomp_24b {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v) :
    (∃ bu, u = expandBlocks24b bu) ∧ (∃ bv, v = expandBlocks24b bv) := by
  induction h with
  | base => exact ⟨⟨[true], rfl⟩, ⟨[false], rfl⟩⟩
  | left _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu, rfl⟩, ⟨bu ++ bv, by simp [expandBlocks24b, List.flatMap_append]⟩⟩
  | right _ ih =>
    obtain ⟨⟨bu, rfl⟩, ⟨bv, rfl⟩⟩ := ih
    exact ⟨⟨bu ++ bv, by simp [expandBlocks24b, List.flatMap_append]⟩, ⟨bv, rfl⟩⟩

private theorem blocks_prefix_with_odds_24b (bs : List Bool) :
    ∀ n, n ≤ circuitOdds (expandBlocks24b bs) →
      ∃ b₁ b₂, bs = b₁ ++ b₂ ∧ circuitOdds (expandBlocks24b b₁) ≤ n ∧
        n ≤ circuitOdds (expandBlocks24b b₁) + 2 := by
  induction bs with
  | nil =>
    intro n hn
    exact ⟨[], [], rfl, Nat.zero_le _, by simp [expandBlocks24b, circuitOdds] at hn; omega⟩
  | cons b rest ih =>
    intro n hn
    by_cases h2 : n ≤ 2
    · exact ⟨[], b :: rest, rfl, Nat.zero_le _, h2⟩
    · cases b
      · have hK : circuitOdds (expandBlocks24b (false :: rest)) =
            2 + circuitOdds (expandBlocks24b rest) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks24b rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 2) (by omega)
        have hK1 : circuitOdds (expandBlocks24b (false :: b₁)) =
            2 + circuitOdds (expandBlocks24b b₁) := by
          change circuitOdds ([⟨2, 1⟩] ++ expandBlocks24b b₁) = _; rw [odds_append]; rfl
        exact ⟨false :: b₁, b₂, rfl, by omega, by omega⟩
      · have hK : circuitOdds (expandBlocks24b (true :: rest)) =
            3 + circuitOdds (expandBlocks24b rest) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest) = _; rw [odds_append]; rfl
        obtain ⟨b₁, b₂, rfl, h1, h3⟩ := ih (n - 3) (by omega)
        have hK1 : circuitOdds (expandBlocks24b (true :: b₁)) =
            3 + circuitOdds (expandBlocks24b b₁) := by
          change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b b₁) = _; rw [odds_append]; rfl
        exact ⟨true :: b₁, b₂, rfl, by omega, by omega⟩

private theorem flat_prefix_with_odds_24b {w : List Circuit} (hw : FlatWord w) :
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

private theorem prefix_counts_lower_bound_24b {u v X r : List Circuit} {q m : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) (heq : u ++ v = X ++ r) (hq : q ≤ circuitOdds X)
    (hα : m * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v)) :
    m ≤ countOneOne X := by
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  have hXb := Collatz.Wave15D.flat_append_iff.mp (heq ▸ hflat)
  have hsigX := flat_signature_bijection hXb.1
  have hsigw := flat_signature_bijection hflat
  obtain ⟨h0, -⟩ := christoffel_prefix_height huv heq
  unfold kdet at h0
  obtain ⟨hKu, -, -, -⟩ := sp_counts_24b huv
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
  have tA := mul_le_mul_of_nonneg_right hqX hA
  have hαz : (m : ℤ) * circuitOdds (u ++ v) + 3 * q * circuitOdds (u ++ v) ≤
      2 * q * circuitSteps (u ++ v) := by exact_mod_cast hα
  have eα : (countOneOne X : ℤ) * circuitOdds (u ++ v) =
      2 * (circuitSteps X * circuitOdds (u ++ v)) - 3 * (circuitOdds X * circuitOdds (u ++ v)) := by
    have : (countOneOne X : ℤ) = 2 * circuitSteps X - 3 * circuitOdds X := by linarith
    rw [this]; ring
  have rα : (m : ℤ) * circuitOdds (u ++ v) ≤ (countOneOne X : ℤ) * circuitOdds (u ++ v) := by
    rw [eα]; nlinarith
  exact_mod_cast le_of_mul_le_mul_right rα hKpos

/-! ### 5A. Flat Block-Flip Set (for T13-Compressed Flat `B = 1` Cardinality) -/

private def flatFlipSet24b : List Bool → Finset (List Circuit)
  | [] => {[]}
  | false :: rest => (flatFlipSet24b rest).image (fun w => ⟨2, 1⟩ :: w)
  | true :: rest =>
      (flatFlipSet24b rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
        (flatFlipSet24b rest).image (fun w => ⟨2, 1⟩ :: ⟨1, 1⟩ :: w)

private theorem flatFlipSet24b_card (bs : List Bool) :
    (flatFlipSet24b bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [flatFlipSet24b]
  | cons b rest ih =>
    cases b
    · simp only [flatFlipSet24b, List.count_cons]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp
    · simp only [flatFlipSet24b, List.count_cons, beq_self_eq_true, ↓reduceIte]
      have hdisj : Disjoint ((flatFlipSet24b rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((flatFlipSet24b rest).image (fun w => (⟨2, 1⟩ : Circuit) :: ⟨1, 1⟩ :: w)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        have hhd := (List.cons.inj h).1
        exact (by decide : (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩) hhd
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        ih, pow_succ]; ring

private theorem flatFlipSet24b_mem_facts (bs : List Bool) :
    ∀ w ∈ flatFlipSet24b bs,
      FlatWord w ∧ circuitOdds w = circuitOdds (expandBlocks24b bs) ∧
        circuitSteps w = circuitSteps (expandBlocks24b bs) := by
  induction bs with
  | nil =>
    intro w hw
    rw [flatFlipSet24b, Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl⟩
  | cons b rest ih =>
    intro w hw
    cases b
    · simp only [flatFlipSet24b, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hfl, hK, hS⟩ := ih w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact Or.inr rfl
        · exact hfl c h'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBlocks24b rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBlocks24b rest)
        rw [steps_append, steps_append, hS]
    · simp only [flatFlipSet24b, Finset.mem_union, Finset.mem_image] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl rfl
          · rcases List.mem_cons.mp hc' with rfl | h'
            · exact Or.inr rfl
            · exact hfl c h'
        · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [odds_append, odds_append, hK]
        · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [steps_append, steps_append, hS]
      · obtain ⟨hfl, hK, hS⟩ := ih w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr rfl
          · rcases List.mem_cons.mp hc' with rfl | h'
            · exact Or.inl rfl
            · exact hfl c h'
        · change circuitOdds ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨2, 1⟩, ⟨1, 1⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [steps_append, steps_append, hS]; rfl

private theorem flatFlipSet24b_disc_preserved {K S : ℕ} (h32 : 3 * K ≤ 2 * S) :
    ∀ (bs : List Bool) (a : List Circuit),
      (∀ p r, expandBlocks24b bs = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K) →
      ∀ w ∈ flatFlipSet24b bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K := by
  intro bs
  induction bs with
  | nil =>
    intro a hdisc w hw p r hpr
    rw [flatFlipSet24b, Finset.mem_singleton] at hw
    subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp; exact hdisc [] [] rfl
  | cons b rest ih =>
    intro a hdisc w hw p r hpr
    cases b
    · simp only [flatFlipSet24b, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBlocks24b (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBlocks24b rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * K ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBlocks24b (false :: rest) = ⟨2, 1⟩ :: expandBlocks24b rest from rfl, h₀]; rfl)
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
    · simp only [flatFlipSet24b, Finset.mem_union, Finset.mem_image] at hw
      have hstep : ∀ p₀ r₀, expandBlocks24b rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * K ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBlocks24b (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks24b rest from rfl, h₀]; rfl)
        have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀ =
            circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀ =
            circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
        rw [eS, eK]; exact h
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
      · cases p with
        | nil => exact hdisc [] (expandBlocks24b (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBlocks24b rest) (by simp [expandBlocks24b])
          | cons c₂ p₂ =>
            simp only [List.cons_append, List.cons.injEq] at hr₁
            obtain ⟨rfl, hr₂⟩ := hr₁
            have hres := ih (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₂ r hr₂
            have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₂ =
                circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
              rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, steps_append]; omega
            have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
              rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, odds_append]; omega
            rwa [eS, eK] at hres
      · cases p with
        | nil => exact hdisc [] (expandBlocks24b (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at hpr
          obtain ⟨rfl, hr₁⟩ := hpr
          cases p₁ with
          | nil =>
            have h0 := hdisc [] (expandBlocks24b (true :: rest)) rfl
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
              rw [steps_append, show (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) = [⟨2, 1⟩, ⟨1, 1⟩] ++ p₂ from rfl, steps_append]
              have : circuitSteps [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] =
                  circuitSteps [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] := rfl
              omega
            have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                circuitOdds a + circuitOdds (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) := by
              rw [odds_append, show (⟨2, 1⟩ :: ⟨1, 1⟩ :: p₂) = [⟨2, 1⟩, ⟨1, 1⟩] ++ p₂ from rfl, odds_append]
              have : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] =
                  circuitOdds [(⟨2, 1⟩ : Circuit), ⟨1, 1⟩] := rfl
              omega
            rwa [eS, eK] at hres

/-- **Exponential T13-compressed flat `B = 1` cardinality theorem (`≥ 2^m` words).** -/
theorem t13_flat_B1_class_large (p : List Bool) {u₀ v₀ : List Circuit} {Mmin d_exp m : ℕ}
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMmin : Mmin + 3 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMtop : Mmin + 3 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) true Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ Mmin ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      m * K + 3 * (K - Mmin - 2) * K ≤ 2 * (K - Mmin - 2) * S) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧
        circuitOdds w = circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        circuitSteps w = circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set S := circuitSteps (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  have hblk_uv : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p hblk
  obtain ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩⟩ := standardPair_block_decomp_24b hblk_uv
  have hexp : u ++ v = expandBlocks24b (bu ++ bv) := by
    rw [hbu, hbv]; simp [expandBlocks24b, List.flatMap_append]
  set n := K - Mmin
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := blocks_prefix_with_odds_24b (bu ++ bv) n (by rw [← hexp]; omega)
  set X := expandBlocks24b b₁
  set Mw := expandBlocks24b b₂
  have heq : u ++ v = X ++ Mw := by
    rw [hexp, hb]; simp [expandBlocks24b, List.flatMap_append, X, Mw]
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
  have hdiscX0 := christoffel_prefix_disc_one_24b huv heq
  have hm := prefix_counts_lower_bound_24b huv heq (by omega : n - 2 ≤ circuitOdds X) hα
  have hcard : 2 ^ m ≤ (flatFlipSet24b b₁).card := by
    rw [flatFlipSet24b_card, ← expandBlocks24b_countOneOne]
    exact Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨(flatFlipSet24b b₁).image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hflX', hKX', hSX'⟩ := flatFlipSet24b_mem_facts b₁ X' hX'mem
    have hdiscX' : PrefixDiscrepancyLe24 K S 1 X' := by
      intro pref rest hpr
      have h := flatFlipSet24b_disc_preserved h32 b₁ [] (by
        intro p₀ r₀ h₀
        have h1 := hdiscX0 p₀ r₀ h₀
        change (0 + circuitSteps p₀) * K ≤ (0 + circuitOdds p₀) * S + K
        linarith) X' hX'mem pref rest hpr
      change (0 + circuitSteps pref) * K ≤ (0 + circuitOdds pref) * S + K at h
      linarith
    have hsm' :
        let Cinit : ℤ := (82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))
        let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) true Cinit 1
        let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
        let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
        kmul + d_exp ≤ circuitOdds Mw ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp :=
      ⟨le_trans hsmall.1 hMge, hsmall.2⟩
    have hcl : T13FlatB1Class (X' ++ Mw) :=
      ⟨p, u₀, v₀, X, X', Mw, d_exp, h0, hKu0, hKv0, heq, hflX', hKX', hSX', hKX1, hdiscX',
        hmax, hlt, hup, hMle, hsm', rfl⟩
    exact ⟨hcl,
      by show circuitOdds (X' ++ Mw) = circuitOdds (u ++ v); rw [heq, odds_append, odds_append, hKX'],
      by show circuitSteps (X' ++ Mw) = circuitSteps (u ++ v); rw [heq, steps_append, steps_append, hSX'],
      fun x => t13_flat_B1_class_no_cycle hcl⟩

/-! ### 5B. Strictly Non-Flat `B = 1` Block-Substitution Family (`[⟨1,1⟩,⟨2,1⟩] ↦ [⟨3,2⟩]`) -/

/-- Strictly non-flat block-substitution family: replaces the first `true` block with the
non-flat circuit `⟨3, 2⟩` (rise `3`, fall `2`!), and independently chooses `[⟨1, 1⟩, ⟨2, 1⟩]` or
`[⟨3, 2⟩]` for every subsequent `true` block. Every word preserves `(K, S)` and `B = 1` upper
discrepancy while containing `⟨3, 2⟩` (hence `¬ FlatWord w`)! -/
def nonFlatBlockSet24b : Bool → List Bool → Finset (List Circuit)
  | _, [] => {[]}
  | seen, false :: rest => (nonFlatBlockSet24b seen rest).image (fun w => ⟨2, 1⟩ :: w)
  | false, true :: rest => (nonFlatBlockSet24b true rest).image (fun w => ⟨3, 2⟩ :: w)
  | true, true :: rest =>
      (nonFlatBlockSet24b true rest).image (fun w => ⟨1, 1⟩ :: ⟨2, 1⟩ :: w) ∪
        (nonFlatBlockSet24b true rest).image (fun w => ⟨3, 2⟩ :: w)

private theorem nonFlatBlockSet24b_card_true (bs : List Bool) :
    (nonFlatBlockSet24b true bs).card = 2 ^ bs.count true := by
  induction bs with
  | nil => simp [nonFlatBlockSet24b]
  | cons b rest ih =>
    cases b
    · simp only [nonFlatBlockSet24b, List.count_cons]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      simp
    · simp only [nonFlatBlockSet24b, List.count_cons, beq_self_eq_true, ↓reduceIte]
      have hdisj : Disjoint
          ((nonFlatBlockSet24b true rest).image (fun w => (⟨1, 1⟩ : Circuit) :: ⟨2, 1⟩ :: w))
          ((nonFlatBlockSet24b true rest).image (fun w => (⟨3, 2⟩ : Circuit) :: w)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact (by decide : (⟨3, 2⟩ : Circuit) ≠ ⟨1, 1⟩) (List.cons.inj h).1
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        ih, pow_succ]; ring

private theorem nonFlatBlockSet24b_card_false (bs : List Bool) (hpos : 1 ≤ bs.count true) :
    (nonFlatBlockSet24b false bs).card = 2 ^ (bs.count true - 1) := by
  induction bs with
  | nil => simp at hpos
  | cons b rest ih =>
    cases b
    · simp only [nonFlatBlockSet24b, List.count_cons] at hpos ⊢
      have hpos' : 1 ≤ rest.count true := by simpa using hpos
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      simpa using ih hpos'
    · simp only [nonFlatBlockSet24b, List.count_cons, beq_self_eq_true, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact nonFlatBlockSet24b_card_true rest

private theorem nonFlatBlockSet24b_mem_facts (seen : Bool) (bs : List Bool) :
    ∀ w ∈ nonFlatBlockSet24b seen bs,
      ValidWord w ∧ circuitOdds w = circuitOdds (expandBlocks24b bs) ∧
        circuitSteps w = circuitSteps (expandBlocks24b bs) ∧
        (seen = false → 1 ≤ bs.count true → (⟨3, 2⟩ : Circuit) ∈ w) := by
  induction bs generalizing seen with
  | nil =>
    intro w hw
    rw [nonFlatBlockSet24b, Finset.mem_singleton] at hw
    subst hw
    exact ⟨fun _ h => by simp at h, rfl, rfl, fun _ h => by simp at h⟩
  | cons b rest ih =>
    intro w hw
    cases b
    · simp only [nonFlatBlockSet24b, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      obtain ⟨hval, hK, hS, h32⟩ := ih seen w' hw'
      refine ⟨fun c hc => ?_, ?_, ?_, fun hse hc => ?_⟩
      · rcases List.mem_cons.mp hc with rfl | h'
        · exact ⟨by norm_num, by norm_num⟩
        · exact hval c h'
      · change circuitOdds ([⟨2, 1⟩] ++ w') = circuitOdds ([⟨2, 1⟩] ++ expandBlocks24b rest)
        rw [odds_append, odds_append, hK]
      · change circuitSteps ([⟨2, 1⟩] ++ w') = circuitSteps ([⟨2, 1⟩] ++ expandBlocks24b rest)
        rw [steps_append, steps_append, hS]
      · have hc' : 1 ≤ rest.count true := by simpa using hc
        exact List.mem_cons_of_mem _ (h32 hse hc')
    · cases seen
      · simp only [nonFlatBlockSet24b, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
        refine ⟨fun c hc => ?_, ?_, ?_, fun _ _ => List.mem_cons_self⟩
        · rcases List.mem_cons.mp hc with rfl | h'
          · exact ⟨by norm_num, by norm_num⟩
          · exact hval c h'
        · change circuitOdds ([⟨3, 2⟩] ++ w') = circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [odds_append, odds_append, hK]; rfl
        · change circuitSteps ([⟨3, 2⟩] ++ w') = circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
          rw [steps_append, steps_append, hS]; rfl
      · simp only [nonFlatBlockSet24b, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun hse _ => by cases hse⟩
          · rcases List.mem_cons.mp hc with rfl | hc'
            · exact ⟨by norm_num, by norm_num⟩
            · rcases List.mem_cons.mp hc' with rfl | h'
              · exact ⟨by norm_num, by norm_num⟩
              · exact hval c h'
          · change circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
                circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
            rw [odds_append, odds_append, hK]
          · change circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ w') =
                circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
            rw [steps_append, steps_append, hS]
        · obtain ⟨hval, hK, hS, -⟩ := ih true w' hw'
          refine ⟨fun c hc => ?_, ?_, ?_, fun hse _ => by cases hse⟩
          · rcases List.mem_cons.mp hc with rfl | h'
            · exact ⟨by norm_num, by norm_num⟩
            · exact hval c h'
          · change circuitOdds ([⟨3, 2⟩] ++ w') =
                circuitOdds ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
            rw [odds_append, odds_append, hK]; rfl
          · change circuitSteps ([⟨3, 2⟩] ++ w') =
                circuitSteps ([⟨1, 1⟩, ⟨2, 1⟩] ++ expandBlocks24b rest)
            rw [steps_append, steps_append, hS]; rfl

private theorem nonFlatBlockSet24b_disc_preserved {K S : ℕ} :
    ∀ bs (seen : Bool) (a : List Circuit),
      (∀ p r, expandBlocks24b bs = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K) →
      ∀ w ∈ nonFlatBlockSet24b seen bs, ∀ p r, w = p ++ r →
        (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K := by
  intro bs
  induction bs with
  | nil =>
    intro seen a hdisc w hw p r hpr
    rw [nonFlatBlockSet24b, Finset.mem_singleton] at hw
    subst hw
    have hp : p = [] := (List.append_eq_nil_iff.mp hpr.symm).1
    subst hp; exact hdisc [] [] rfl
  | cons b rest ih =>
    intro seen a hdisc w hw p r hpr
    cases b
    · simp only [nonFlatBlockSet24b, Finset.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases p with
      | nil => exact hdisc [] (expandBlocks24b (false :: rest)) rfl
      | cons c p' =>
        simp only [List.cons_append, List.cons.injEq] at hpr
        obtain ⟨rfl, hr'⟩ := hpr
        have hstep : ∀ p₀ r₀, expandBlocks24b rest = p₀ ++ r₀ →
            (circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀) * K ≤
              (circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
          intro p₀ r₀ h₀
          have h := hdisc (⟨2, 1⟩ :: p₀) r₀
            (by rw [show expandBlocks24b (false :: rest) = ⟨2, 1⟩ :: expandBlocks24b rest from rfl, h₀]; rfl)
          have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p₀ =
              circuitSteps a + circuitSteps (⟨2, 1⟩ :: p₀) := by
            rw [steps_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
          have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p₀ =
              circuitOdds a + circuitOdds (⟨2, 1⟩ :: p₀) := by
            rw [odds_append, show (⟨2, 1⟩ :: p₀) = [⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
          rw [eS, eK]; exact h
        have hres := ih seen (a ++ [⟨2, 1⟩]) hstep w' hw' p' r hr'
        have eS : circuitSteps (a ++ [⟨2, 1⟩]) + circuitSteps p' =
            circuitSteps a + circuitSteps (⟨2, 1⟩ :: p') := by
          rw [steps_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨2, 1⟩]) + circuitOdds p' =
            circuitOdds a + circuitOdds (⟨2, 1⟩ :: p') := by
          rw [odds_append, show (⟨2, 1⟩ :: p') = [⟨2, 1⟩] ++ p' from rfl, odds_append]; omega
        rwa [eS, eK] at hres
    · have hstep : ∀ p₀ r₀, expandBlocks24b rest = p₀ ++ r₀ →
          (circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀) * K ≤
            (circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀) * S + K := by
        intro p₀ r₀ h₀
        have h := hdisc (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) r₀
          (by rw [show expandBlocks24b (true :: rest) = ⟨1, 1⟩ :: ⟨2, 1⟩ :: expandBlocks24b rest from rfl, h₀]; rfl)
        have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₀ =
            circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, steps_append]; omega
        have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₀ =
            circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) := by
          rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₀) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₀ from rfl, odds_append]; omega
        rw [eS, eK]; exact h
      have hcase32 : ∀ w' ∈ nonFlatBlockSet24b true rest, (⟨3, 2⟩ : Circuit) :: w' = p ++ r →
          (circuitSteps a + circuitSteps p) * K ≤ (circuitOdds a + circuitOdds p) * S + K := by
        intro w' hw' h32eq
        cases p with
        | nil => exact hdisc [] (expandBlocks24b (true :: rest)) rfl
        | cons c₁ p₁ =>
          simp only [List.cons_append, List.cons.injEq] at h32eq
          obtain ⟨rfl, hr₁⟩ := h32eq
          have hres := ih true (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₁ r hr₁
          have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₁ =
              circuitSteps a + circuitSteps (⟨3, 2⟩ :: p₁) := by
            rw [steps_append, show (⟨3, 2⟩ :: p₁) = [⟨3, 2⟩] ++ p₁ from rfl, steps_append]
            have : circuitSteps [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = circuitSteps [(⟨3, 2⟩ : Circuit)] := rfl
            omega
          have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₁ =
              circuitOdds a + circuitOdds (⟨3, 2⟩ :: p₁) := by
            rw [odds_append, show (⟨3, 2⟩ :: p₁) = [⟨3, 2⟩] ++ p₁ from rfl, odds_append]
            have : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = circuitOdds [(⟨3, 2⟩ : Circuit)] := rfl
            omega
          rwa [eS, eK] at hres
      cases seen
      · simp only [nonFlatBlockSet24b, Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        exact hcase32 w' hw' hpr
      · simp only [nonFlatBlockSet24b, Finset.mem_union, Finset.mem_image] at hw
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · cases p with
          | nil => exact hdisc [] (expandBlocks24b (true :: rest)) rfl
          | cons c₁ p₁ =>
            simp only [List.cons_append, List.cons.injEq] at hpr
            obtain ⟨rfl, hr₁⟩ := hpr
            cases p₁ with
            | nil => exact hdisc [⟨1, 1⟩] (⟨2, 1⟩ :: expandBlocks24b rest) (by simp [expandBlocks24b])
            | cons c₂ p₂ =>
              simp only [List.cons_append, List.cons.injEq] at hr₁
              obtain ⟨rfl, hr₂⟩ := hr₁
              have hres := ih true (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) hstep w' hw' p₂ r hr₂
              have eS : circuitSteps (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitSteps p₂ =
                  circuitSteps a + circuitSteps (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
                rw [steps_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, steps_append]; omega
              have eK : circuitOdds (a ++ [⟨1, 1⟩, ⟨2, 1⟩]) + circuitOdds p₂ =
                  circuitOdds a + circuitOdds (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) := by
                rw [odds_append, show (⟨1, 1⟩ :: ⟨2, 1⟩ :: p₂) = [⟨1, 1⟩, ⟨2, 1⟩] ++ p₂ from rfl, odds_append]; omega
              rwa [eS, eK] at hres
        · exact hcase32 w' hw' hpr

/-- **Exponential strictly non-flat (`¬ FlatWord w`) `B = 1` cardinality theorem (`≥ 2^m` words).**
Every single word in `W` contains `⟨3, 2⟩` (`rise = 3, fall = 2`), hence explicitly proves
`¬ FlatWord w`, belongs to `NonFlatBoundedDiscClass w`, and carries no Collatz cycle. -/
theorem nonflat_bounded_disc_class_large (p : List Bool) {u₀ v₀ : List Circuit}
    {Mmin d_exp m : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMmin1 : 1 ≤ Mmin)
    (hMmin : Mmin + 3 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMtop : Mmin + 2 ≤ circuitOdds u₀ + circuitOdds v₀)
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (1 + 1)))
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ Mmin - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      (m + 1) * K + 3 * (K - Mmin - 2) * K ≤ 2 * (K - Mmin - 2) * S) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        circuitSteps w = circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set S := circuitSteps (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  have hblk_uv : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p hblk
  obtain ⟨⟨bu, hbu⟩, ⟨bv, hbv⟩⟩ := standardPair_block_decomp_24b hblk_uv
  have hexp : u ++ v = expandBlocks24b (bu ++ bv) := by
    rw [hbu, hbv]; simp [expandBlocks24b, List.flatMap_append]
  set n := K - Mmin
  obtain ⟨b₁, b₂, hb, h1, h2⟩ := blocks_prefix_with_odds_24b (bu ++ bv) n (by rw [← hexp]; omega)
  set X := expandBlocks24b b₁
  set Mw := expandBlocks24b b₂
  have heq : u ++ v = X ++ Mw := by
    rw [hexp, hb]; simp [expandBlocks24b, List.flatMap_append, X, Mw]
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hMge : Mmin ≤ circuitOdds Mw := by omega
  have hMle : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  have hdiscX0 := christoffel_prefix_disc_one_24b huv heq
  have hm := prefix_counts_lower_bound_24b huv heq (by omega : n - 2 ≤ circuitOdds X) hα
  have hcnt_eq : b₁.count true = countOneOne X := (expandBlocks24b_countOneOne b₁).symm
  have hcnt1 : 1 ≤ b₁.count true := by omega
  have hcard : 2 ^ m ≤ (nonFlatBlockSet24b false b₁).card := by
    rw [nonFlatBlockSet24b_card_false b₁ hcnt1, hcnt_eq]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨(nonFlatBlockSet24b false b₁).image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hvalX', hKX', hSX', hmem32⟩ := nonFlatBlockSet24b_mem_facts false b₁ X' hX'mem
    have hnf : ¬ FlatWord (X' ++ Mw) := by
      intro hfl
      have h32 : (⟨3, 2⟩ : Circuit) ∈ X' ++ Mw := List.mem_append_left Mw (hmem32 rfl hcnt1)
      rcases hfl _ h32 with h | h <;> cases h
    have hdiscX' : PrefixDiscrepancyLe24 K S 1 X' := by
      intro pref rest hpr
      have h := nonFlatBlockSet24b_disc_preserved b₁ false [] (by
        intro p₀ r₀ h₀
        have h1 := hdiscX0 p₀ r₀ h₀
        change (0 + circuitSteps p₀) * K ≤ (0 + circuitOdds p₀) * S + K
        linarith) X' hX'mem pref rest hpr
      change (0 + circuitSteps pref) * K ≤ (0 + circuitOdds pref) * S + K at h
      linarith
    have hsm' :
        let c0 : ℤ := if initL then 1 else 2
        let Cinit : ℤ := (82 * (K : ℤ) + 1) * (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (1 + 1)))
        let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
          (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
        let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
        let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
        kmul + d_exp ≤ circuitOdds Mw - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp :=
      ⟨by omega, hsmall.2⟩
    have hcl : NonFlatBoundedDiscClass (X' ++ Mw) :=
      ⟨p, u₀, v₀, X, X', Mw, [], 1, d_exp, initL, h0, hKu0, hKv0, heq, hvalX',
        (fun _ h => by simp at h), by simpa using hKX', by simpa using hSX', by omega, le_rfl,
        by simpa using hdiscX', hmax, hlt, hup, hMle, hsm', by simp⟩
    exact ⟨hnf, hcl,
      by show circuitOdds (X' ++ Mw) = circuitOdds (u ++ v); rw [heq, odds_append, odds_append, hKX'],
      by show circuitSteps (X' ++ Mw) = circuitSteps (u ++ v); rw [heq, steps_append, steps_append, hSX'],
      fun x => nonflat_bounded_disc_class_no_cycle hcl⟩

/-! ### 5C. Strictly Non-Flat Unrestricted Binary-Run-Length Family (`bitsToCircuits`) -/

/-- Decode a circuit word into its canonical binary parity vector (`k` ones followed by `l` zeros
per circuit). -/
def circuitsToBits : List Circuit → List Bool
  | [] => []
  | c :: cs => List.replicate c.rise true ++ List.replicate c.fall false ++ circuitsToBits cs

/-- Structural run-length encoder turning a binary parity vector into `List Circuit`. -/
def parseBits : Bool → ℕ → ℕ → List Bool → List Circuit
  | false, r, _, [] => if r = 0 then [] else [⟨r, 1⟩]
  | false, r, _, true :: rest => parseBits false (r + 1) 0 rest
  | false, r, _, false :: rest => parseBits true r 1 rest
  | true, r, f, [] => [⟨r, f⟩]
  | true, r, f, false :: rest => parseBits true r (f + 1) rest
  | true, r, f, true :: rest => ⟨r, f⟩ :: parseBits false 1 0 rest

private theorem circuitsToBits_count_true (cs : List Circuit) :
    (circuitsToBits cs).count true = circuitOdds cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [circuitsToBits, List.count_append, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, ih, circuitOdds, List.map_cons, List.sum_cons]
    have h0 : (if (false == true) = true then c.fall else 0) = 0 := ite_eq_right (by decide)
    omega

private theorem circuitsToBits_length (cs : List Circuit) :
    (circuitsToBits cs).length = circuitSteps cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [circuitsToBits, List.length_append, List.length_replicate, ih, circuitSteps,
      List.map_cons, List.sum_cons]

private theorem circuitsToBits_parseBits (bs : List Bool) :
    ∀ (inFall : Bool) (r f : ℕ),
      circuitsToBits (parseBits inFall r f (bs ++ [false])) =
        if inFall then List.replicate r true ++ List.replicate f false ++ bs ++ [false]
        else List.replicate r true ++ bs ++ [false] := by
  induction bs with
  | nil =>
    intro inFall r f
    cases inFall
    · simp [parseBits, circuitsToBits]
    · simp only [List.nil_append, parseBits, circuitsToBits, List.append_nil, ↓reduceIte]
      rw [List.replicate_succ', List.append_assoc]
  | cons b rest ih =>
    intro inFall r f
    cases inFall
    · cases b
      · simp only [List.cons_append, parseBits, Bool.false_eq_true, ↓reduceIte]
        rw [ih true r 1]
        simp [List.append_assoc]
      · simp only [List.cons_append, parseBits, Bool.false_eq_true, ↓reduceIte]
        rw [ih false (r + 1) 0]
        simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ', List.append_assoc,
          List.singleton_append]
    · cases b
      · simp only [List.cons_append, parseBits, ↓reduceIte]
        rw [ih true r (f + 1)]
        simp only [↓reduceIte, List.replicate_succ', List.append_assoc, List.singleton_append]
      · simp only [List.cons_append, parseBits, circuitsToBits, ↓reduceIte]
        rw [ih false 1 0]
        simp [List.append_assoc]

private theorem parseBits_valid (bs : List Bool) :
    ∀ (inFall : Bool) (r f : ℕ), 1 ≤ r → (inFall = true → 1 ≤ f) →
      ValidWord (parseBits inFall r f (bs ++ [false])) := by
  induction bs with
  | nil =>
    intro inFall r f hr hf c hc
    cases inFall
    · simp only [List.nil_append, parseBits, List.mem_singleton] at hc
      subst hc; exact ⟨by dsimp; omega, by norm_num⟩
    · simp only [List.nil_append, parseBits, List.mem_singleton] at hc
      subst hc; exact ⟨by dsimp; omega, by dsimp; omega⟩
  | cons b rest ih =>
    intro inFall r f hr hf
    cases inFall
    · cases b
      · exact ih true r 1 hr (fun _ => le_rfl)
      · exact ih false (r + 1) 0 (by omega) (fun h => by cases h)
    · cases b
      · exact ih true r (f + 1) hr (fun _ => by omega)
      · intro c hc
        simp only [List.cons_append, parseBits, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact ⟨hr, hf rfl⟩
        · exact ih false 1 0 le_rfl (fun h => by cases h) c hc'

private theorem parseBits_has_rise_ge3 (bs : List Bool) :
    ∀ (inFall : Bool) (r f : ℕ), 3 ≤ r →
      ∃ c ∈ parseBits inFall r f (bs ++ [false]), 3 ≤ c.rise := by
  induction bs with
  | nil =>
    intro inFall r f hr
    cases inFall
    · exact ⟨⟨r, 1⟩, by simp [parseBits], hr⟩
    · exact ⟨⟨r, f + 1⟩, by simp [parseBits], hr⟩
  | cons b rest ih =>
    intro inFall r f hr
    cases inFall
    · cases b
      · exact ih true r 1 hr
      · exact ih false (r + 1) 0 (by omega)
    · cases b
      · exact ih true r (f + 1) hr
      · exact ⟨⟨r, f⟩, by simp [parseBits], hr⟩

/-- **Exact cardinality of strictly non-flat (`rise ≥ 3`, hence `¬ FlatWord`) valid circuit words
of signature `(K_x, S_x)`:** `Nat.choose (S_x - 4) (K_x - 3)`! -/
theorem nonflat_words_with_signature_exact (kx sx : ℕ) (hk : 3 ≤ kx) (hks : kx + 1 ≤ sx) :
    ∃ W : Finset (List Circuit),
      W.card = Nat.choose (sx - 4) (kx - 3) ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = kx ∧ circuitSteps w = sx := by
  set n := sx - 4
  set r := kx - 3
  let enc : Finset ℕ → List Circuit := fun s =>
    parseBits false 3 0 ((List.range n).map (fun i => decide (i ∈ s)) ++ [false])
  have hinj : Set.InjOn enc (Finset.powersetCard r (Finset.range n) : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' := (Finset.mem_powersetCard.mp hs₁).1
    have hs₂' := (Finset.mem_powersetCard.mp hs₂).1
    have hbits := congrArg circuitsToBits heq
    simp only [enc, circuitsToBits_parseBits, Bool.false_eq_true, ↓reduceIte] at hbits
    have h1 := List.append_cancel_right hbits
    have h2 : (List.range n).map (fun i => decide (i ∈ s₁)) =
        (List.range n).map (fun i => decide (i ∈ s₂)) := List.append_cancel_left h1
    ext i
    by_cases hi : i < n
    · have hget := congrArg (fun l : List Bool => l[i]?) h2
      simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hget
      simpa using hget
    · constructor
      · intro h; exfalso; exact hi (Finset.mem_range.mp (hs₁' h))
      · intro h; exfalso; exact hi (Finset.mem_range.mp (hs₂' h))
  refine ⟨(Finset.powersetCard r (Finset.range n)).image enc, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard, Finset.card_range]
  · intro w hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    set bs := (List.range n).map (fun i => decide (i ∈ s))
    have hbits : circuitsToBits (enc s) = List.replicate 3 true ++ bs ++ [false] := by
      simpa [enc, bs] using circuitsToBits_parseBits bs false 3 0
    have hnf : ¬ FlatWord (enc s) := by
      intro hfl
      obtain ⟨c, hc, hge3⟩ := parseBits_has_rise_ge3 bs false 3 0 le_rfl
      rcases hfl c hc with h1 | h2
      · have := congrArg Circuit.rise h1; dsimp at this; omega
      · have := congrArg Circuit.rise h2; dsimp at this; omega
    have hval : ValidWord (enc s) := parseBits_valid bs false 3 0 (by norm_num) (fun h => by cases h)
    have hcount_bs : bs.count true = s.card := by
      have haux : ∀ k : ℕ, ((List.range k).map (fun i => decide (i ∈ s))).count true =
          (s.filter (· < k)).card := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.count_append, ih, List.map_singleton,
            List.count_singleton]
          by_cases hkmem : k ∈ s
          · have hfilt : s.filter (· < k + 1) = insert k (s.filter (· < k)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨hj, hlt⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hlt'
                · exact Or.inl rfl
                · exact Or.inr ⟨hj, hlt'⟩
              · rintro (rfl | ⟨hj, hlt⟩)
                · exact ⟨hkmem, Nat.lt_succ_self _⟩
                · exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
            rw [hfilt, Finset.card_insert_of_notMem (by simp)]
            simp [hkmem]
          · have hfilt : s.filter (· < k + 1) = s.filter (· < k) := by
              ext j; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hj, hlt⟩
                have hne : j ≠ k := fun h => hkmem (h ▸ hj)
                exact ⟨hj, by omega⟩
              · rintro ⟨hj, hlt⟩; exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
            rw [hfilt]; simp [hkmem]
      have hfilt_eq : s.filter (· < n) = s := by
        ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hj; exact Finset.mem_range.mp (hsub hj)
      rw [show bs = (List.range n).map (fun i => decide (i ∈ s)) from rfl, haux n, hfilt_eq]
    have hK : circuitOdds (enc s) = kx := by
      rw [← circuitsToBits_count_true, hbits]
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
        List.count_singleton, hcount_bs, hcard]
      have hf0 : (if (false == true) = true then 1 else 0) = 0 := by decide
      omega
    have hS : circuitSteps (enc s) = sx := by
      rw [← circuitsToBits_length, hbits]
      simp only [List.length_append, List.length_replicate, List.length_singleton, bs,
        List.length_map, List.length_range]
      omega
    exact ⟨hnf, hval, hK, hS⟩

/-- **Exponential COMPLETELY UNRESTRICTED non-flat cardinality theorem (`60.8%–71.7%` of `K`!):**
Every single word in `W` satisfies `¬ FlatWord w`, belongs to `NonFlatUnrestrictedClass w`
(ZERO flatness, ZERO rise/fall cap, ZERO discrepancy cap!), and carries no Collatz cycle. -/
theorem nonflat_unrestricted_class_large (p : List Bool) {u₀ v₀ : List Circuit}
    {n d_exp m : ℕ} (initL : Bool)
    (h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀)
    (hKu0 : 3 ≤ circuitOdds u₀) (hKv0 : 3 ≤ circuitOdds v₀)
    (hmax : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤ 10 ^ 105)
    (hlt : 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) <
      2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hup : 2 ^ circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ≤
      2 * 3 ^ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hn4 : 4 ≤ n) (hnle : n + 1 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hMle : circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) - n + 1 ≤
      circuitOdds u₀ + circuitOdds v₀)
    (h137 : (137 * n) / 100 + 1 ≤ circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2))
    (hsmall :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let c0 : ℤ := if initL then 97 else 98
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - 1 - (137 * n) / 100 ∧
        (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hm_k : m + 4 ≤ n)
    (hm_l :
      let K := circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      let S := circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2)
      (m + 1) * K ≤ (n - 1) * (S - K)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = circuitOdds ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        circuitSteps w = circuitSteps ((sbBuild p u₀ v₀).1 ++ (sbBuild p u₀ v₀).2) ∧
        ∀ x : ℕ, ¬ CircuitPath x w x := by
  set u := (sbBuild p u₀ v₀).1
  set v := (sbBuild p u₀ v₀).2
  set K := circuitOdds (u ++ v)
  set S := circuitSteps (u ++ v)
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := sbBuild_standard p h0
  have hflat : FlatWord (u ++ v) := Collatz.Wave15D.flat_append_iff.mpr (sp_flat_24b huv)
  obtain ⟨X, Mw, heq, hX1, hX2⟩ := flat_prefix_with_odds_24b hflat n (by omega)
  have hKw : K = circuitOdds X + circuitOdds Mw := by
    show circuitOdds (u ++ v) = _; rw [heq, odds_append]
  have hSw : S = circuitSteps X + circuitSteps Mw := by
    show circuitSteps (u ++ v) = _; rw [heq, steps_append]
  have hKX3 : 3 ≤ circuitOdds X := by omega
  have hKM1 : 1 ≤ circuitOdds Mw := by omega
  have hMle' : circuitOdds Mw ≤ circuitOdds u₀ + circuitOdds v₀ := by omega
  have h137_mono : (137 * circuitOdds X) / 100 ≤ (137 * n) / 100 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left 137 hX1)
  have h137' : (137 * circuitOdds X) / 100 + 1 ≤ K := by omega
  have hK_le_S : K ≤ S := circuitOdds_le_circuitSteps (u ++ v)
  have hKX_le_SX : circuitOdds X ≤ circuitSteps X := circuitOdds_le_circuitSteps X
  -- Lower bound `S(X) - K(X) ≥ m + 1` via `christoffel_prefix_height`!
  have hL_ge : m + 1 ≤ circuitSteps X - circuitOdds X := by
    have h0' := (christoffel_prefix_height huv heq).1
    unfold kdet at h0'
    have hmul : circuitOdds X * S ≤ circuitSteps X * K := by exact_mod_cast (by linarith :
      (circuitOdds X : ℤ) * S ≤ (circuitSteps X : ℤ) * K)
    have hKpos : 0 < K := by show 0 < circuitOdds (u ++ v); rw [odds_append]; have := (sp_counts_24b huv).1; omega
    have h1 : (m + 1) * K ≤ (circuitSteps X - circuitOdds X) * K := by
      have h2 : (n - 1) * (S - K) ≤ circuitOdds X * (S - K) :=
        Nat.mul_le_mul_right (S - K) (by omega)
      have h3 : circuitOdds X * (S - K) ≤ (circuitSteps X - circuitOdds X) * K := by
        zify [hK_le_S, hKX_le_SX]
        have hmulZ : (circuitOdds X : ℤ) * S ≤ (circuitSteps X : ℤ) * K := by exact_mod_cast hmul
        linarith
      exact le_trans hm_l (le_trans h2 h3)
    exact Nat.le_of_mul_le_mul_right h1 hKpos
  have hksX : circuitOdds X + 1 ≤ circuitSteps X := by omega
  obtain ⟨W₀, hcard0, hW₀⟩ := nonflat_words_with_signature_exact (circuitOdds X) (circuitSteps X)
    hKX3 hksX
  have hmin : m ≤ min (circuitSteps X - circuitOdds X - 1) (circuitOdds X - 3) :=
    le_min (by omega) (by omega)
  have hcard : 2 ^ m ≤ W₀.card := by
    rw [hcard0]
    have hadd : (circuitSteps X - circuitOdds X - 1) + (circuitOdds X - 3) = circuitSteps X - 4 := by
      omega
    rw [← hadd]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hmin)
      (Collatz.Wave16D.two_pow_min_le_choose _ _)
  have hsm' :
      let c0 : ℤ := if initL then 97 else 98
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
      let res := sbDescentBoundT13 p (circuitOdds u₀, circuitSteps u₀)
        (circuitOdds v₀, circuitSteps v₀) initL Cinit 1
      let kmod : ℕ := if res.1 then circuitOdds u₀ else circuitOdds v₀
      let kmul : ℕ := if res.1 then circuitOdds v₀ else circuitOdds u₀
      kmul + d_exp ≤ K - 1 - (137 * circuitOdds X) / 100 ∧
        (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp :=
    ⟨by omega, hsmall.2⟩
  refine ⟨W₀.image (fun X' => X' ++ Mw), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    exact hcard
  · intro w hw
    obtain ⟨X', hX'mem, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hnfX', hvalX', hKX', hSX'⟩ := hW₀ X' hX'mem
    have hnf : ¬ FlatWord (X' ++ Mw) := fun hfl =>
      hnfX' (Collatz.Wave15D.flat_append_iff.mp hfl).1
    have hcl : NonFlatUnrestrictedClass (X' ++ Mw) :=
      ⟨p, u₀, v₀, X, X', Mw, [], d_exp, initL, h0, hKu0, hKv0, heq, hvalX',
        (fun _ h => by simp at h), by simpa using hKX', by simpa using hSX', hKM1, hmax, hlt, hup,
        hMle', h137', hsm', by simp⟩
    exact ⟨hnf, hcl,
      by show circuitOdds (X' ++ Mw) = circuitOdds (u ++ v); rw [heq, odds_append, odds_append, hKX'],
      by show circuitSteps (X' ++ Mw) = circuitSteps (u ++ v); rw [heq, steps_append, steps_append, hSX'],
      fun x => nonflat_unrestricted_class_no_cycle hcl⟩

end NonFlatCardinality

/-! ## Section 6: Honest Wall & Mandatory Wave 17F Tests 8, 9, and 10 -/

section HonestWallAndTests8to10

/-- **Honest Wall (`wave24b_honest_wall`):** explicitly quantifies BOTH remaining structural walls:
1. **Unrestricted non-flat `1 / (2 - log₃ 2) ≈ 73.04%` ceiling:** For EVERY `k ≥ 4, l ≥ 2`,
   the strictly non-flat 2-circuit word `w := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]` has `¬ FlatWord w`,
   `circuitOdds w = k`, `circuitSteps w = k + l`, and `2^l · (3^k - 3 · 2^(k - 1)) ≤ 3 · circuitOffset w`.
   Thus `|defectZ X'|` genuinely reaches `Θ(2^(S - K) · 3^K) = Θ((9 / 2)^K) = Θ(3^((2 - log₃ 2) · K))`
   without discrepancy control, capping any `|defectZ|`-based unrestricted `SBState` exclusion at
   `K(X) / K ≤ 1 / (2 - log₃ 2) ≈ 73.04%`.
2. **`M = 0` Christoffel anchor impossibility:** Even with T13's exponent-1 factor `82 · K + 1`,
   for EVERY `G ≥ 1, C ≥ 1, d ≥ 1, kmul ≥ 1`, `¬ (G · (C + d) · 3^kmul < 3^0)`, so `M = 0`
   (100% whole-word with empty fixed arc) remains algebraically unreachable inside `SBState` alone. -/
theorem wave24b_honest_wall :
    (∀ k l : ℕ, 4 ≤ k → 2 ≤ l →
      let w : List Circuit := [⟨1, l - 1⟩, ⟨k - 1, 1⟩]
      ¬ FlatWord w ∧ ValidWord w ∧ circuitOdds w = k ∧ circuitSteps w = k + l ∧
        2 ^ l * (3 ^ k - 3 * 2 ^ (k - 1)) ≤ 3 * circuitOffset w) ∧
    (∀ G C d : ℤ, ∀ kmul : ℕ, 1 ≤ G → 1 ≤ C → 1 ≤ d → 1 ≤ kmul →
      ¬ (G * (C + d) * (3 : ℤ) ^ kmul < (3 : ℤ) ^ 0)) := by
  refine ⟨fun k l hk hl => nonflat_extremal_lower_bound hk hl, ?_⟩
  intro G C d kmul hG hC hd hkmul hlt
  have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ kmul := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := by norm_num
      _ ≤ (3 : ℤ) ^ kmul := pow_le_pow_right₀ (by norm_num) hkmul
  have h1 : (2 : ℤ) ≤ G * (C + d) := by nlinarith
  have h2 : (6 : ℤ) ≤ G * (C + d) * (3 : ℤ) ^ kmul := by nlinarith
  rw [pow_zero] at hlt
  linarith

private def rlTop24b (runs : List (Bool × ℕ)) : List Bool :=
  (runs.flatMap fun p => List.replicate p.2 p.1).reverse

private theorem sbBuild_anchor_data_24b (base_runs top_runs : List (Bool × ℕ))
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv : ℕ}
    (hbase : sbSigBuild (rlTop24b base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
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
      circuitOdds ((sbBuild (rlTop24b top_runs) u₀ v₀).1 ++
        (sbBuild (rlTop24b top_runs) u₀ v₀).2) = Ku + Kv ∧
      circuitSteps ((sbBuild (rlTop24b top_runs) u₀ v₀).1 ++
        (sbBuild (rlTop24b top_runs) u₀ v₀).2) = Su + Sv ∧
      3 ^ (Ku + Kv) < 2 ^ (Su + Sv) ∧
      2 ^ (Su + Sv) < 2 * 3 ^ (Ku + Kv) := by
  let uInit : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
  let vInit : List Circuit := [⟨2, 1⟩]
  let p0 := rlTop24b base_runs
  let u₀ := (sbBuild p0 uInit vInit).1
  let v₀ := (sbBuild p0 uInit vInit).2
  have h0 : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u₀ v₀ := sbBuild_standard p0 (StandardPair.right .base)
  have hblk : StandardPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨2, 1⟩] u₀ v₀ := sbBuild_standard p0 .base
  have hb := sbBuild_sig p0 uInit vInit
  have e1 : (circuitOdds uInit, circuitSteps uInit) = (3, 5) := rfl
  have e2 : (circuitOdds vInit, circuitSteps vInit) = (2, 3) := rfl
  rw [e1, e2, hbase] at hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨⟨hKu0, hSu0⟩, hKv0, hSv0⟩ := hb
  have ht := sbBuild_sig (rlTop24b top_runs) u₀ v₀
  rw [← hKu0, ← hSu0, ← hKv0, ← hSv0, htop] at ht
  simp only [Prod.mk.injEq] at ht
  obtain ⟨⟨hKu, hSu⟩, hKv, hSv⟩ := ht
  refine ⟨u₀, v₀, h0, hblk, hKu0.symm, hSu0.symm, hKv0.symm, hSv0.symm, ?_, ?_,
    sign_pos_of_enclosure_24b hpos, two_pow_lt_two_mul_three_pow_of_enclosure_24b hS1 hup⟩
  · rw [odds_append, ← hKu, ← hKv]
  · rw [steps_append, ← hSu, ← hSv]

private theorem t13_flat_witness_helper (base_runs top_runs : List (Bool × ℕ))
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv Mmin d_exp m : ℕ}
    (hbase : sbSigBuild (rlTop24b base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hKu0 : 3 ≤ Ku0) (hKv0 : 3 ≤ Kv0) (hS1 : 1 ≤ Su + Sv)
    (hmax : Ku + Kv ≤ 10 ^ 105)
    (hMmin : Mmin + 3 ≤ Ku + Kv) (hMtop : Mmin + 3 ≤ Ku0 + Kv0)
    (hsmall :
      let K := Ku + Kv
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * (1 + 8 * (K : ℤ))
      let res := sbDescentBoundT13 (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) true Cinit 1
      let kmod : ℕ := if res.1 then Ku0 else Kv0
      let kmul : ℕ := if res.1 then Kv0 else Ku0
      kmul + d_exp ≤ Mmin ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα : m * (Ku + Kv) + 3 * (Ku + Kv - Mmin - 2) * (Ku + Kv) ≤
      2 * (Ku + Kv - Mmin - 2) * (Su + Sv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u₀, v₀, h0, hblk, eKu0, eSu0, eKv0, eSv0, eK, eS, hlt, hup'⟩ :=
    sbBuild_anchor_data_24b base_runs top_runs hbase htop hpos hup hS1
  obtain ⟨W, hcard, hW⟩ := t13_flat_B1_class_large (rlTop24b top_runs) (Mmin := Mmin)
    (d_exp := d_exp) (m := m) h0 hblk (by rw [eKu0]; exact hKu0) (by rw [eKv0]; exact hKv0)
    (by rw [eK]; exact hmax) (by rw [eK, eS]; exact hlt) (by rw [eK, eS]; exact hup'.le)
    (by rw [eK]; exact hMmin) (by rw [eKu0, eKv0]; exact hMtop)
    (by rw [eK, eKu0, eSu0, eKv0, eSv0]; exact hsmall) (by rw [eK, eS]; exact hα)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hcl, hKw, hSw, hno⟩ := hW w hw
    exact ⟨hcl, hKw.trans eK, hSw.trans eS, by rw [hKw, hSw, eK, eS]; exact hlt, hno⟩⟩

private theorem nf_B1_witness_helper (base_runs top_runs : List (Bool × ℕ)) (initL : Bool)
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv Mmin d_exp m : ℕ}
    (hbase : sbSigBuild (rlTop24b base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hKu0 : 3 ≤ Ku0) (hKv0 : 3 ≤ Kv0) (hS1 : 1 ≤ Su + Sv)
    (hmax : Ku + Kv ≤ 10 ^ 105)
    (hMmin1 : 1 ≤ Mmin) (hMmin : Mmin + 3 ≤ Ku + Kv) (hMtop : Mmin + 2 ≤ Ku0 + Kv0)
    (hsmall :
      let K := Ku + Kv
      let c0 : ℤ := if initL then 1 else 2
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * (c0 + 4 * ((2 * (K : ℤ) + 1) * (2 : ℤ) ^ (1 + 1)))
      let res := sbDescentBoundT13 (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) initL Cinit 1
      let kmod : ℕ := if res.1 then Ku0 else Kv0
      let kmul : ℕ := if res.1 then Kv0 else Ku0
      kmul + d_exp ≤ Mmin - 1 ∧ (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hα : (m + 1) * (Ku + Kv) + 3 * (Ku + Kv - Mmin - 2) * (Ku + Kv) ≤
      2 * (Ku + Kv - Mmin - 2) * (Su + Sv)) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u₀, v₀, h0, hblk, eKu0, eSu0, eKv0, eSv0, eK, eS, hlt, hup'⟩ :=
    sbBuild_anchor_data_24b base_runs top_runs hbase htop hpos hup hS1
  obtain ⟨W, hcard, hW⟩ := nonflat_bounded_disc_class_large (rlTop24b top_runs) (Mmin := Mmin)
    (d_exp := d_exp) (m := m) initL h0 hblk (by rw [eKu0]; exact hKu0) (by rw [eKv0]; exact hKv0)
    (by rw [eK]; exact hmax) (by rw [eK, eS]; exact hlt) (by rw [eK, eS]; exact hup'.le)
    hMmin1 (by rw [eK]; exact hMmin) (by rw [eKu0, eKv0]; exact hMtop)
    (by rw [eK, eKu0, eSu0, eKv0, eSv0]; exact hsmall) (by rw [eK, eS]; exact hα)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hnf, hcl, hKw, hSw, hno⟩ := hW w hw
    exact ⟨hnf, hcl, hKw.trans eK, hSw.trans eS, by rw [hKw, hSw, eK, eS]; exact hlt, hno⟩⟩

private theorem nf_unres_witness_helper (base_runs top_runs : List (Bool × ℕ)) (initL : Bool)
    {Ku0 Su0 Kv0 Sv0 Ku Su Kv Sv n d_exp m : ℕ}
    (hbase : sbSigBuild (rlTop24b base_runs) (3, 5) (2, 3) = ((Ku0, Su0), (Kv0, Sv0)))
    (htop : sbSigBuild (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hup : (Su + Sv - 1) * 693147180559945309417232121459 <
      (Ku + Kv) * 1098612288668109691395245236922)
    (hKu0 : 3 ≤ Ku0) (hKv0 : 3 ≤ Kv0) (hS1 : 1 ≤ Su + Sv)
    (hmax : Ku + Kv ≤ 10 ^ 105)
    (hn4 : 4 ≤ n) (hnle : n + 1 ≤ Ku + Kv) (hMle : Ku + Kv - n + 1 ≤ Ku0 + Kv0)
    (h137 : (137 * n) / 100 + 1 ≤ Ku + Kv)
    (hsmall :
      let K := Ku + Kv
      let c0 : ℤ := if initL then 97 else 98
      let Cinit : ℤ := (82 * (K : ℤ) + 1) * c0
      let res := sbDescentBoundT13 (rlTop24b top_runs) (Ku0, Su0) (Kv0, Sv0) initL Cinit 1
      let kmod : ℕ := if res.1 then Ku0 else Kv0
      let kmul : ℕ := if res.1 then Kv0 else Ku0
      kmul + d_exp ≤ K - 1 - (137 * n) / 100 ∧
        (82 * (kmod : ℤ) + 1) * (res.2 + 1) < (3 : ℤ) ^ d_exp)
    (hm_k : m + 4 ≤ n)
    (hm_l : (m + 1) * (Ku + Kv) ≤ (n - 1) * (Su + Sv - (Ku + Kv))) :
    ∃ W : Finset (List Circuit), 2 ^ m ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = Ku + Kv ∧ circuitSteps w = Su + Sv ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x := by
  obtain ⟨u₀, v₀, h0, _, eKu0, eSu0, eKv0, eSv0, eK, eS, hlt, hup'⟩ :=
    sbBuild_anchor_data_24b base_runs top_runs hbase htop hpos hup hS1
  obtain ⟨W, hcard, hW⟩ := nonflat_unrestricted_class_large (rlTop24b top_runs) (n := n)
    (d_exp := d_exp) (m := m) initL h0 (by rw [eKu0]; exact hKu0) (by rw [eKv0]; exact hKv0)
    (by rw [eK]; exact hmax) (by rw [eK, eS]; exact hlt) (by rw [eK, eS]; exact hup'.le)
    hn4 (by rw [eK]; exact hnle) (by rw [eK, eKu0, eKv0]; exact hMle)
    (by rw [eK]; exact h137) (by rw [eK, eKu0, eSu0, eKv0, eSv0]; exact hsmall) hm_k
    (by rw [eK, eS]; exact hm_l)
  exact ⟨W, hcard, fun w hw => by
    obtain ⟨hnf, hcl, hKw, hSw, hno⟩ := hW w hw
    exact ⟨hnf, hcl, hKw.trans eK, hSw.trans eS, by rw [hKw, hSw, eK, eS]; exact hlt, hno⟩⟩

/-- **Wave 17F Tests 8 & 10a — T13 Exponent-1 Arc Compression (`4.3×–7.1×` smaller fixed arc `M` vs Wave 24A!):**
* `q_13`: `M = 729 → 141` (`5.17×` smaller, `≥ 2^32,352` words).
* `q_15`: `M = 960 → 178` (`5.39×` smaller, `≥ 2^1,831,977` words).
* `q_19`: `M = 1,865 → 264` (`7.06×` smaller, `≥ 2^67,557,611` words).
* `q_21`: `M = 2,211 → 312` (`7.09×` smaller, `≥ 2^1,119,265,118` words).
* `q_21 + q_22` (Eliahou unique `< q_23`): `M = 2,602 → 610` (`4.27×` smaller, `≥ 2^12,244,359,130` words).
* `q_23`: `M = 3,017 → 664` (`4.54×` smaller, `≥ 2^23,369,453,184` words). -/
theorem wave24b_t13_compression_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 32352 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1831977 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 10781274 ∧ circuitSteps w = 17087915 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 67557611 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 397573379 ∧ circuitSteps w = 630138897 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1119265118 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 6586818670 ∧ circuitSteps w = 10439860591 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 12244359130 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453184 ≤ W.card ∧
      ∀ w ∈ W, T13FlatB1Class w ∧ circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b8 : List (Bool × ℕ) := [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5)]
  let b9 : List (Bool × ℕ) := b8 ++ [(false, 2)]
  have hb8 : sbSigBuild (rlTop24b b8) (3, 5) (2, 3) = ((306, 485), (53, 84)) := by decide +kernel
  have hb9 : sbSigBuild (rlTop24b b9) (3, 5) (2, 3) = ((306, 485), (665, 1054)) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_13: M = 141 (vs 729 in 24A)
    exact t13_flat_witness_helper b8 [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1)]
      (Ku := 79335) (Su := 125743) (Kv := 111202) (Sv := 176251) (Mmin := 141) (d_exp := 88)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_15: M = 178 (vs 960 in 24A)
    exact t13_flat_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55)]
      (Ku := 190537) (Su := 301994) (Kv := 10590737) (Sv := 16785921) (Mmin := 178) (d_exp := 125)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_19: M = 264 (vs 1865 in 24A)
    exact t13_flat_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55),
        (true, 1), (false, 4), (true, 3), (false, 1)]
      (Ku := 171928773) (Su := 272500658) (Kv := 225644606) (Sv := 357638239)
      (Mmin := 264) (d_exp := 211)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_21: M = 312 (vs 2211 in 24A)
    exact t13_flat_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55),
        (true, 1), (false, 4), (true, 3), (false, 1), (true, 1), (false, 15)]
      (Ku := 397573379) (Su := 630138897) (Kv := 6189245291) (Sv := 9809721694)
      (Mmin := 312) (d_exp := 259)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_21 + q_22 (Eliahou unique < q_23): M = 610 (vs 2602 in 24A)
    exact t13_flat_witness_helper b9
      [(true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1),
        (false, 4), (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9)]
      (Ku := 6586818670) (Su := 10439860591) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 610) (d_exp := 304)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_23: M = 664 (vs 3017 in 24A)
    exact t13_flat_witness_helper b9
      [(true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1),
        (false, 4), (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9), (true, 1)]
      (Ku := 72057431991) (Su := 114208327604) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 664) (d_exp := 358)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- **Wave 17F Tests 8 & 10b — Strictly Non-Flat (`¬ FlatWord w`) Bounded-Discrepancy (`B = 1`)
Witnesses across Convergents & Eliahou Semiconvergents!**
Every single witness word in every family explicitly satisfies `¬ FlatWord w` (contains `⟨3, 2⟩`):
* `q_13`: `M_nf = 143` (`99.925%`), `≥ 2^32,351` strictly non-flat words.
* `q_15`: `M_nf = 180` (`99.9983%`), `≥ 2^1,831,976` strictly non-flat words.
* `q_19`: `M_nf = 266` (`99.99993%`), `≥ 2^67,557,610` strictly non-flat words.
* `q_21`: `M_nf = 315` (`99.999995%`), `≥ 2^1,119,265,117` strictly non-flat words.
* `q_21 + q_22` (Eliahou): `M_nf = 612` (`99.9999991%`), `≥ 2^12,244,359,129` strictly non-flat words.
* `q_23`: `M_nf = 640` (`99.9999995%`), `≥ 2^23,369,453,187` strictly non-flat words!
* `q_13 + q_11` (positive-cone): `M_nf = 144` (`99.947%`), `≥ 2^45,832` strictly non-flat words. -/
theorem wave24b_nonflat_bounded_disc_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 32351 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1831976 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 10781274 ∧ circuitSteps w = 17087915 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 67557610 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 397573379 ∧ circuitSteps w = 630138897 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 1119265117 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 6586818670 ∧ circuitSteps w = 10439860591 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 12244359129 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 23369453187 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 45832 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatBoundedDiscClass w ∧
        circuitOdds w = 269872 ∧ circuitSteps w = 427737 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b8 : List (Bool × ℕ) := [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5)]
  let b9 : List (Bool × ℕ) := b8 ++ [(false, 2)]
  have hb8 : sbSigBuild (rlTop24b b8) (3, 5) (2, 3) = ((306, 485), (53, 84)) := by decide +kernel
  have hb9 : sbSigBuild (rlTop24b b9) (3, 5) (2, 3) = ((306, 485), (665, 1054)) := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_13: M_nf = 143, initL = true
    exact nf_B1_witness_helper b8 [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1)] true
      (Ku := 79335) (Su := 125743) (Kv := 111202) (Sv := 176251) (Mmin := 143) (d_exp := 89)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_15: M_nf = 180, initL = true
    exact nf_B1_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55)] true
      (Ku := 190537) (Su := 301994) (Kv := 10590737) (Sv := 16785921) (Mmin := 180) (d_exp := 126)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_19: M_nf = 266, initL = true
    exact nf_B1_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55),
        (true, 1), (false, 4), (true, 3), (false, 1)] true
      (Ku := 171928773) (Su := 272500658) (Kv := 225644606) (Sv := 357638239)
      (Mmin := 266) (d_exp := 212)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_21: M_nf = 315, initL = true
    exact nf_B1_witness_helper b8
      [(false, 2), (true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55),
        (true, 1), (false, 4), (true, 3), (false, 1), (true, 1), (false, 15)] true
      (Ku := 397573379) (Su := 630138897) (Kv := 6189245291) (Sv := 9809721694)
      (Mmin := 315) (d_exp := 261)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_21 + q_22 (Eliahou): M_nf = 612, initL = true
    exact nf_B1_witness_helper b9
      [(true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1),
        (false, 4), (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9)] true
      (Ku := 6586818670) (Su := 10439860591) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 612) (d_exp := 305)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_23: M_nf = 640, initL = false (symmetric v-form saves top flip!)
    exact nf_B1_witness_helper b9
      [(true, 23), (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1),
        (false, 4), (true, 3), (false, 1), (true, 1), (false, 15), (true, 1), (false, 9), (true, 1)]
      false
      (Ku := 72057431991) (Su := 114208327604) (Kv := 65470613321) (Sv := 103768467013)
      (Mmin := 640) (d_exp := 333)
      hb9 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · -- q_13 + q_11 (positive-cone): M_nf = 144, initL = true
    exact nf_B1_witness_helper b8 [(false, 2), (true, 23), (false, 2), (true, 2), (false, 2)] true
      (Ku := 79335) (Su := 125743) (Kv := 190537) (Sv := 301994) (Mmin := 144) (d_exp := 90)
      hb8 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

/-- **Wave 17F Tests 8 & 10c — COMPLETELY UNRESTRICTED Arbitrary Non-Flat Parity Witnesses
(`60.8%–71.7%` of `K` — ZERO flatness, ZERO rise cap, ZERO fall cap, ZERO discrepancy cap!):**
* `q_13`: **`60.77%`** (`n = 115,791`), `≥ 2^67,730` strictly non-flat (`¬ FlatWord`) words!
* `q_15`: **`71.70%`** (`n = 7,730,433`), `≥ 2^4,522,010` strictly non-flat words!
* `q_19`: **`63.13%`** (`n = 250,990,873`), `≥ 2^146,820,246` strictly non-flat words!
* `q_21`: **`68.59%`** (`n = 4,517,697,252`), `≥ 2^2,642,683,479` strictly non-flat words!
* `q_21 + q_22` (Eliahou): **`66.32%`** (`n = 47,788,768,804`), **`≥ 2^27,954,637,703`** strictly non-flat words!
* `q_23`: **`69.50%`** (`n = 95,577,537,651`), **`≥ 2^55,909,275,434`** strictly non-flat words! -/
theorem wave24b_nonflat_unrestricted_witnesses :
    (∃ W : Finset (List Circuit), 2 ^ 67730 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 190537 ∧ circuitSteps w = 301994 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 4522010 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 10781274 ∧ circuitSteps w = 17087915 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 146820246 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 397573379 ∧ circuitSteps w = 630138897 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 2642683479 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 6586818670 ∧ circuitSteps w = 10439860591 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 27954637703 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 72057431991 ∧ circuitSteps w = 114208327604 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) ∧
    (∃ W : Finset (List Circuit), 2 ^ 55909275434 ≤ W.card ∧
      ∀ w ∈ W, ¬ FlatWord w ∧ NonFlatUnrestrictedClass w ∧
        circuitOdds w = 137528045312 ∧ circuitSteps w = 217976794617 ∧
        3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ ∀ x : ℕ, ¬ CircuitPath x w x) := by
  let b12 : List (Bool × ℕ) :=
    [(true, 1), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2),
      (true, 23), (false, 2), (true, 2)]
  let b15 : List (Bool × ℕ) := b12 ++ [(false, 1), (true, 1), (false, 55)]
  let b18 : List (Bool × ℕ) := b15 ++ [(true, 1), (false, 4), (true, 3)]
  let b21 : List (Bool × ℕ) := b18 ++ [(false, 1), (true, 1), (false, 15)]
  let b22 : List (Bool × ℕ) := b21 ++ [(true, 1), (false, 9)]
  have hb12 : sbSigBuild (rlTop24b b12) (3, 5) (2, 3) = ((79335, 125743), (31867, 50508)) := by
    decide +kernel
  have hb15 : sbSigBuild (rlTop24b b15) (3, 5) (2, 3) = ((190537, 301994), (10590737, 16785921)) := by
    decide +kernel
  have hb18 : sbSigBuild (rlTop24b b18) (3, 5) (2, 3) = ((171928773, 272500658), (53715833, 85137581)) := by
    decide +kernel
  have hb21 : sbSigBuild (rlTop24b b21) (3, 5) (2, 3) = ((397573379, 630138897), (6189245291, 9809721694)) := by
    decide +kernel
  have hb22 : sbSigBuild (rlTop24b b22) (3, 5) (2, 3) = ((6586818670, 10439860591), (65470613321, 103768467013)) := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_13: 60.77% (n = 115,791, d = 34, m = 67,730)
    exact nf_unres_witness_helper b12 [(false, 1)] true
      (Ku := 79335) (Su := 125743) (Kv := 111202) (Sv := 176251) (n := 115791) (d_exp := 34)
      hb12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_15: 71.70% (n = 7,730,433, d = 42, m = 4,522,010)
    exact nf_unres_witness_helper b15 [] false
      (Ku := 190537) (Su := 301994) (Kv := 10590737) (Sv := 16785921) (n := 7730433) (d_exp := 42)
      hb15 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_19: 63.13% (n = 250,990,873, d = 48, m = 146,820,246)
    exact nf_unres_witness_helper b18 [(false, 1)] true
      (Ku := 171928773) (Su := 272500658) (Kv := 225644606) (Sv := 357638239)
      (n := 250990873) (d_exp := 48)
      hb18 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_21: 68.59% (n = 4,517,697,252, d = 54, m = 2,642,683,479)
    exact nf_unres_witness_helper b21 [] false
      (Ku := 397573379) (Su := 630138897) (Kv := 6189245291) (Sv := 9809721694)
      (n := 4517697252) (d_exp := 54)
      hb21 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_21 + q_22 (Eliahou): 66.32% (n = 47,788,768,804, d = 58, m = 27,954,637,703)
    exact nf_unres_witness_helper b22 [] false
      (Ku := 6586818670) (Su := 10439860591) (Kv := 65470613321) (Sv := 103768467013)
      (n := 47788768804) (d_exp := 58)
      hb22 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)
  · -- q_23: 69.50% (n = 95,577,537,651, d = 59, m = 55,909,275,434)
    exact nf_unres_witness_helper b22 [(true, 1)] false
      (Ku := 72057431991) (Su := 114208327604) (Kv := 65470613321) (Sv := 103768467013)
      (n := 95577537651) (d_exp := 59)
      hb22 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
      (by norm_num) (by norm_num)

private theorem dfits_mk24b {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **Wave 17F Test 9a (Non-flat tail & `d = 1` deletion on `(17, 27)`):**
Deleting `M ≥ Mmin` and `d = 1` admits a certified coprime **strictly non-flat (`¬ FlatWord w`,
containing `⟨3, 2⟩`)** whole-word (`M = 0`) `3n + 5077565` cycle through `640,342,427` on the
`(17, 27)` straddling pair where `1 < |D(u)|` and `1 < |D(v)|`. -/
theorem wave24b_nonflat_tail_and_offset_deletion_witness :
    ∃ (u v X' : List Circuit),
      StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      ¬ FlatWord X' ∧ ValidWord X' ∧
      circuitOdds X' = circuitOdds (u ++ v) ∧ circuitSteps X' = circuitSteps (u ++ v) ∧
      DPath 5077565 640342427 X' 640342427 ∧ Nat.Coprime 640342427 5077565 ∧
      cutDenZ (u ++ v) ∣ (5077565 : ℤ) * redGen u (u ++ v) X' := by
  let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  let v : List Circuit := u ++ u ++ [⟨2, 1⟩]
  have huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v :=
    StandardPair.left (StandardPair.left (StandardPair.right (StandardPair.right .base)))
  let X' : List Circuit := [⟨3, 2⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨2, 1⟩]
  have hdp : DPath 5077565 640342427 X' 640342427 :=
    .cons (dfits_mk24b 543303727 80677499 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk24b 614390171 137095323 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.cons (dfits_mk24b 521406511 77433467 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
          (.cons (dfits_mk24b 589755803 131621019 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
            (.cons (dfits_mk24b 500621263 74354171 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
              (.cons (dfits_mk24b 566372399 126424707 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                (.cons (dfits_mk24b 640342427 142862491 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
                  (.nil 640342427)))))))
  have hnf : ¬ FlatWord X' := fun hfl => by
    rcases hfl ⟨3, 2⟩ List.mem_cons_self with h | h <;> cases h
  have hval : ValidWord X' := dpath_valid hdp
  have hK : circuitOdds X' = circuitOdds (u ++ v) := by decide
  have hS : circuitSteps X' = circuitSteps (u ++ v) := by decide
  have hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by decide
  have hDeq : cutDenZ X' = cutDenZ (u ++ v) := by unfold cutDenZ; rw [hK, hS]
  have hcyc : cutDenZ (u ++ v) ∣ (5077565 : ℤ) * defectZ (X' ++ []) := by
    rw [List.append_nil, ← hDeq]; exact dcycle_dvd_defectZ_24b hdp
  have hdvd := prefix_redGen_dvd huv (List.append_nil (u ++ v)).symm hK hS dvd_rfl hcyc
  exact ⟨u, v, X', huv, hlt, hnf, hval, hK, hS, hdp, by decide, hdvd⟩

/-- **Wave 17F Test 9b (Minimal strictly non-flat `3n + 13` countermodel on `(5, 8)`):**
`[⟨3, 2⟩, ⟨2, 1⟩]` realizes a coprime strictly non-flat `3n + 13` cycle through `331`. -/
theorem wave24b_nonflat_small_countermodel_witness :
    ∃ w : List Circuit, ¬ FlatWord w ∧ ValidWord w ∧
      circuitOdds w = 5 ∧ circuitSteps w = 8 ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      DPath 13 331 w 331 ∧ Nat.Coprime 331 13 := by
  let w : List Circuit := [⟨3, 2⟩, ⟨2, 1⟩]
  have hdp : DPath 13 331 w 331 :=
    .cons (dfits_mk24b 287 43 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk24b 331 75 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.nil 331))
  exact ⟨w, (fun hfl => by rcases hfl ⟨3, 2⟩ List.mem_cons_self with h | h <;> cases h),
    dpath_valid hdp, by decide, by decide, by decide, hdp, by decide⟩

/-- **Wave 17F Test 9c (Discrepancy-cap deletion):**
`[⟨1, 2⟩, ⟨4, 1⟩]` (`K = 5, S = 8`) is strictly non-flat, violates `PrefixDiscrepancyLe24 5 8 1`,
and realizes a certified coprime `3n + 13` cycle through `601`. -/
theorem wave24b_discrepancy_cap_deletion_witness :
    ∃ w : List Circuit, ¬ FlatWord w ∧ ValidWord w ∧
      circuitOdds w = 5 ∧ circuitSteps w = 8 ∧
      ¬ PrefixDiscrepancyLe24 5 8 1 w ∧
      DPath 13 601 w 601 ∧ Nat.Coprime 601 13 := by
  let w : List Circuit := [⟨1, 2⟩, ⟨4, 1⟩]
  have hdp : DPath 13 601 w 601 :=
    .cons (dfits_mk24b 227 307 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
      (.cons (dfits_mk24b 601 15 (by decide) (by decide) (by norm_num) (by norm_num) (by decide))
        (.nil 601))
  refine ⟨w, (fun hfl => by rcases hfl ⟨1, 2⟩ List.mem_cons_self with h | h <;> cases h),
    dpath_valid hdp, by decide, by decide, ?_, hdp, by decide⟩
  intro hdisc
  have h := hdisc [⟨1, 2⟩] [⟨4, 1⟩] rfl
  norm_num [circuitSteps, circuitOdds] at h

/-- **Wave 17F Test 9d (Positive-fall hypothesis deletion):**
Deleting `∀ c ∈ X', 1 ≤ c.fall` admits `[⟨1, 0⟩, ⟨1, 0⟩]`, where
`2 · circuitOffset = 10 > 9 = 2^(S - K) · 3^K`, violating `nonflat_unrestricted_circuitOffset_bound`. -/
theorem wave24b_positive_fall_deletion_witness :
    ∃ X' : List Circuit,
      2 ^ (circuitSteps X' - circuitOdds X') * 3 ^ circuitOdds X' < 2 * circuitOffset X' :=
  ⟨[⟨1, 0⟩, ⟨1, 0⟩], by decide⟩

end HonestWallAndTests8to10

end Collatz.Wave24.NonFlatSBDescentAndGeneralCycles

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound` -/

#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.two_sided_gap_bound_t13
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.three_pow_div_t13_mono
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sbState_descend_t13_a0
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sbState_refute_t13_all_M
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.circuitOffset_append
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.defectZ_eq_circuitOffset_sub_cutDenZ
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_bounded_disc_circuitOffset_le
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_bounded_disc_defectZ_bound
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_circuitOffset_bound
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_defectZ_bound
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_exp_bound
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_extremal_lower_bound
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.redB_eq_two_mul_redGen
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.prefix_redGen_dvd
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.prefix_redGenV_dvd
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sbState_init_nonflat_L
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sbState_init_nonflat_R
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sb_descent_flat_B1_t13_a0_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sb_descent_nonflat_bounded_disc_no_dcycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sb_descent_nonflat_bounded_disc_a0_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.sb_descent_nonflat_unrestricted_a0_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.no_cycle_rotation_power_closed_nonflat
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_bounded_disc_subword_anywhere_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_subword_anywhere_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.t13_flat_B1_class_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_bounded_disc_class_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_class_no_cycle
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_classes_anchored_to_frozen_iter
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.t13_flat_B1_class_large
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_bounded_disc_class_large
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_words_with_signature_exact
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.nonflat_unrestricted_class_large
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_honest_wall
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_t13_compression_witnesses
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_nonflat_bounded_disc_witnesses
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_nonflat_unrestricted_witnesses
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_nonflat_tail_and_offset_deletion_witness
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_nonflat_small_countermodel_witness
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_discrepancy_cap_deletion_witness
#print axioms Collatz.Wave24.NonFlatSBDescentAndGeneralCycles.wave24b_positive_fall_deletion_witness
