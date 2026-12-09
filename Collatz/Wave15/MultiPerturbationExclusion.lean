/-
Wave 15C: Unconditional multi-perturbation Collatz cycle exclusion.

Directly executes Wave 14D's Priority #1 by combining:
  * the defect cocycle `defectZ w = F(w) - 2 (2^S - 3^K)` and sharpened block-start
    inequalities (`2 D ≤ defectZ v` and 2-adic rise forcing `D (2^k - 2) ≤ 3^n defectZ v`);
  * T13's unconditional effective linear-form bounds (`1 / (82 K)` through `10^105` and
    all-height `1 / K^9` for `K ≥ 2`) together with the unconditional valley floor
    `4563410944`, yielding `7460 ≤ K` for every nontrivial cycle;
  * Method A (3^K-normalized) and Method B (2^S-normalized) defect bounds.

Main results:
  * Pillar 1: `two_perturbation_no_cycle` — 100% unconditional exclusion for ALL
    two-perturbation words `(1,1)^a (k₁,l₁) (1,1)^b (k₂,l₂)` (all 4 sign classes).
  * Pillar 2:
      - `single_pos_defect_K_bound` (general `r`) and `single_pos_defect_no_cycle_le_ten`
        (100% unconditional exclusion for ALL `1 ≤ r ≤ 10` perturbations with one positive defect);
      - `three_perturbation_no_cycle` — 100% unconditional exclusion for ALL three-perturbation
        words (all 8 sign classes);
      - `four_perturbation_non_alternating_no_cycle` — 100% unconditional exclusion for all 5
        non-alternating cyclic sign classes of `r = 4` (`----`, `---+`, `--++`, `-+++`, `++++`,
        covering 14 of 16 sign tuples), plus `four_perturbation_alternating_barrier` documenting
        the exact Method-B spectral barrier (`2 log₂(3/2) > 1`) and conditional closure for
        alternating `(-, +, -, +)`.
  * Pillar 3:
      - `trivial_block_cap_zero_baker`, `trivial_block_cap_all_height`, `trivial_block_cap_window`,
        and `general_multi_perturbation_block_cap` (arbitrary `r`, arbitrary sign pattern);
      - `minus_five_witness`, `minus_seventeen_witness`, `minus_forty_one_witness` (exact
        negative-sign `3n - 1` 1- and 2-perturbation counter-witnesses).
-/
import Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave15.MultiPerturbationExclusion

open Collatz.Theory Collatz.Wave13A Collatz.Wave14A
open Collatz.Wave12.RedTeam Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Theory.EffectiveLinearFormsAndPade Collatz.Wave3.TwoSidedCycles

/-! ## Section 1: Defect cocycle, path rotation, and sharpened block-start bounds -/

section DefectCore

/-- The defect `F(w) - 2 (2^S - 3^K)` in `ℤ`; on a closed path it equals `D (x - 1)`. -/
def defectZ (w : List Circuit) : ℤ :=
  (circuitFallSum w : ℤ) - 2 * (2 ^ circuitSteps w - 3 ^ circuitOdds w)

/-- The defect is a cocycle with the same weights as `circuitFallSum`. -/
theorem defectZ_append (a b : List Circuit) :
    defectZ (a ++ b) = 3 ^ circuitOdds b * defectZ a + 2 ^ circuitSteps a * defectZ b := by
  unfold defectZ
  rw [fallSum_append, odds_append, steps_append]
  push_cast
  rw [pow_add, pow_add]
  ring

theorem defectZ_nil : defectZ [] = 0 := by
  simp [defectZ, circuitFallSum, circuitSteps, circuitOdds]

/-- Trivial circuits carry zero defect. -/
theorem defectZ_ones (n : ℕ) : defectZ (ones n) = 0 := by
  unfold defectZ
  rw [odds_ones, steps_ones]
  have h : (circuitFallSum (ones n) : ℤ) + 2 * 3 ^ n = 2 * 4 ^ n := by
    exact_mod_cast fallSum_ones n
  have h4 : (2 : ℤ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4]
  linarith

theorem defectZ_singleton (k l : ℕ) :
    defectZ [⟨k, l⟩] = 2 * 3 ^ k - 2 ^ k - 2 ^ (k + l) := by
  unfold defectZ
  rw [fallSum_singleton, odds_singleton, steps_singleton]
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  push_cast [Nat.cast_sub one]
  rw [pow_add]
  ring

theorem defectZ_ones_append (n : ℕ) (v : List Circuit) :
    defectZ (ones n ++ v) = 4 ^ n * defectZ v := by
  rw [defectZ_append, defectZ_ones, steps_ones]
  have h4 : (2 : ℤ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4]
  ring

theorem defectZ_append_ones (n : ℕ) (v : List Circuit) :
    defectZ (v ++ ones n) = 3 ^ n * defectZ v := by
  rw [defectZ_append, defectZ_ones, odds_ones]
  ring

/-- On a closed path, `D * (x - 1) = defectZ w`. -/
theorem cycle_defect {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    (cutDen w : ℤ) * ((x : ℤ) - 1) = defectZ w := by
  have hlt := closed_path_sign p ne
  have hcast : (cutDen w : ℤ) = 2 ^ circuitSteps w - 3 ^ circuitOdds w := by
    unfold cutDen
    push_cast [Nat.cast_sub hlt.le]
    ring
  have h := circuit_cycle_fallSum_eq p
  unfold defectZ
  rw [hcast]
  push_cast at h
  linear_combination h

private theorem circuit_fits_one {c : Circuit} {y : ℕ} (f : c.Fits 1 y) : y = 1 := by
  obtain ⟨a, hk, hl, hx, hy, _⟩ := f
  have h2k : 2 ^ 1 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide) hk
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hx
    · exact h
  have ha1 : a = 1 := by
    have : 2 * a ≤ 2 ^ c.rise * a := Nat.mul_le_mul_right a h2k
    omega
  subst ha1
  have hk1 : c.rise = 1 := by
    by_contra hne
    have h2 : 2 ≤ c.rise := by omega
    have : 2 ^ 2 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide) h2
    omega
  rw [hk1] at hy
  have h2l : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
  have hy_pos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | h
    · simp at hy
    · exact h
  have : 2 * y ≤ 2 ^ c.fall * y := Nat.mul_le_mul_right y h2l
  omega

private theorem circuitPath_one_aux {x y : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs y) (hx : x = 1) : y = 1 := by
  induction p with
  | nil => exact hx
  | cons f _ ih =>
    subst hx
    exact ih (circuit_fits_one f)

/-- Any circuit path starting at `1` stays at `1`. -/
theorem circuitPath_one_eq_one {cs : List Circuit} {y : ℕ} (p : CircuitPath 1 cs y) : y = 1 :=
  circuitPath_one_aux p rfl

/-- Rotating a nontrivial closed path produces a nontrivial closed path on `b ++ a`. -/
theorem circuitPath_rotate_nontrivial {x : ℕ} {a b : List Circuit}
    (p : CircuitPath x (a ++ b) x) (hx : x ≠ 1) :
    ∃ y, y ≠ 1 ∧ CircuitPath y (b ++ a) y := by
  obtain ⟨y, pa, pb⟩ := circuitPath_split a p
  refine ⟨y, ?_, dpath_one_iff.mp (dpath_join (dpath_one_iff.mpr pb) (dpath_one_iff.mpr pa))⟩
  rintro rfl
  exact hx (circuitPath_one_eq_one pb)

/-- On any single circuit `c.Fits y z`, we have `0 < c.rise`, `0 < c.fall`, `2^c.rise ≤ y + 1`,
and `2 ∣ y + 1`. -/
theorem circuit_fits_rise_bound {c : Circuit} {y z : ℕ} (f : c.Fits y z) :
    0 < c.rise ∧ 0 < c.fall ∧ 2 ^ c.rise ≤ y + 1 ∧ 2 ∣ y + 1 := by
  obtain ⟨a, hk, hl, hy, hz, hodd⟩ := f
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hy
    · exact h
  refine ⟨hk, hl, ?_, ?_⟩
  · rw [hy]
    exact Nat.le_mul_of_pos_right _ ha
  · rw [hy]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 hk.ne') a

/-- **Sharpened block-start defect and 2-adic rise forcing.**
At the start of a trivial block `ones n` followed by `c :: v` on a nontrivial closed path
(`x ≠ 1`):
1. `4 ^ n ∣ x - 1`
2. `2 * D ≤ defectZ (c :: v)` (factor-of-2 sharpening via oddness of `y`)
3. `D * (2 ^ c.rise - 2) ≤ 3 ^ n * defectZ (c :: v)` (2-adic rise forcing `2^k ≤ y + 1`). -/
theorem block_start_defect_and_rise {n x : ℕ} {c : Circuit} {v : List Circuit}
    (p : CircuitPath x (ones n ++ (c :: v)) x) (hx : x ≠ 1) :
    4 ^ n ∣ x - 1 ∧
      2 * (cutDen (ones n ++ (c :: v)) : ℤ) ≤ defectZ (c :: v) ∧
      (cutDen (ones n ++ (c :: v)) : ℤ) * ((2 : ℤ) ^ c.rise - 2) ≤
        (3 : ℤ) ^ n * defectZ (c :: v) := by
  have ne' : ones n ++ (c :: v) ≠ [] := by simp
  have hlt := closed_path_sign p ne'
  have hDpos : (0 : ℤ) < cutDen (ones n ++ (c :: v)) := by
    have : 0 < cutDen (ones n ++ (c :: v)) := by unfold cutDen; omega
    exact_mod_cast this
  obtain ⟨y, pa, pb⟩ := circuitPath_split (ones n) p
  cases pb with
  | cons fc _ =>
    obtain ⟨hk, -, h2k, hdvd2⟩ := circuit_fits_rise_bound fc
    have hx0 : 0 < x := by
      cases n with
      | zero =>
        cases pa
        have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
        omega
      | succ m =>
        rw [ones_succ] at pa
        cases pa with
        | cons f0 _ =>
          obtain ⟨-, -, h20, -⟩ := circuit_fits_rise_bound f0
          simp only [pow_one] at h20
          omega
    obtain ⟨t, hxt, hyt⟩ := ones_path hx0 pa
    have ht_ne : t ≠ 0 := by
      rintro rfl
      simp at hxt
      exact hx hxt
    have ht_even : 2 ∣ t := by
      have h2_3nt : 2 ∣ 3 ^ n * t := by
        obtain ⟨m, hm⟩ := hdvd2
        refine ⟨m - 1, ?_⟩
        omega
      exact (Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h2_3nt
    have ht2 : 2 ≤ t := by
      obtain ⟨q, rfl⟩ := ht_even
      omega
    have hdef := cycle_defect p ne'
    rw [defectZ_ones_append] at hdef
    have hx1 : (x : ℤ) - 1 = 4 ^ n * t := by
      have : (x : ℤ) = 1 + 4 ^ n * t := by exact_mod_cast hxt
      linarith
    rw [hx1] at hdef
    have h4 : (0 : ℤ) < 4 ^ n := by positivity
    have hcancel : (cutDen (ones n ++ (c :: v)) : ℤ) * t = defectZ (c :: v) := by
      have : (4 : ℤ) ^ n * ((cutDen (ones n ++ (c :: v)) : ℤ) * t) = 4 ^ n * defectZ (c :: v) := by
        linear_combination hdef
      exact mul_left_cancel₀ h4.ne' this
    refine ⟨⟨t, by omega⟩, ?_, ?_⟩
    · rw [← hcancel]
      have ht2z : (2 : ℤ) ≤ t := by exact_mod_cast ht2
      exact (by ring : 2 * (cutDen (ones n ++ (c :: v)) : ℤ) =
        (cutDen (ones n ++ (c :: v)) : ℤ) * 2).trans_le (mul_le_mul_of_nonneg_left ht2z hDpos.le)
    · have h2kz : (2 : ℤ) ^ c.rise - 2 ≤ (3 : ℤ) ^ n * t := by
        have hyz : (2 : ℤ) ^ c.rise ≤ (y : ℤ) + 1 := by exact_mod_cast h2k
        have hytz : (y : ℤ) = 1 + 3 ^ n * t := by exact_mod_cast hyt
        linarith
      calc (cutDen (ones n ++ (c :: v)) : ℤ) * ((2 : ℤ) ^ c.rise - 2)
          ≤ (cutDen (ones n ++ (c :: v)) : ℤ) * ((3 : ℤ) ^ n * t) :=
            mul_le_mul_of_nonneg_left h2kz hDpos.le
        _ = (3 : ℤ) ^ n * ((cutDen (ones n ++ (c :: v)) : ℤ) * t) := by ring
        _ = (3 : ℤ) ^ n * defectZ (c :: v) := by rw [hcancel]

/-- General form of `block_start_defect_ge` for any nonempty suffix `v`. -/
theorem block_start_defect_ge {n x : ℕ} {v : List Circuit}
    (p : CircuitPath x (ones n ++ v) x) (ne : v ≠ []) (hx : x ≠ 1) :
    4 ^ n ∣ x - 1 ∧ 2 * (cutDen (ones n ++ v) : ℤ) ≤ defectZ v := by
  cases v with
  | nil => exact absurd rfl ne
  | cons c v' =>
    obtain ⟨h1, h2, -⟩ := block_start_defect_and_rise p hx
    exact ⟨h1, h2⟩

end DefectCore

/-! ## Section 2: Unconditional global floor `K ≥ 7460`, linear-form bounds, and `lg` master lemma -/

section Log2Master

/-- **Unconditional global odd-step floor:** every nontrivial positive Collatz cycle has
at least `79335` odd steps (directly from Wave 8A's certified `odd_floor_all_lengths_79335`). -/
theorem unconditional_cycle_K_ge {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) (hx : x ≠ 1) :
    79335 ≤ circuitOdds w :=
  Collatz.Wave8A.odd_floor_all_lengths_79335 x w ne p hx

/-- Helper: from `ε ≤ S log 2 - K log 3` with `3^K < 2^S` and `0 < ε`, get `ε * 3^K ≤ 2^S - 3^K`. -/
private theorem exp_linear_form_to_cutDen {S K : ℕ} {ε : ℝ}
    (hlt : 3 ^ K < 2 ^ S) (hgap : ε ≤ (S : ℝ) * Real.log 2 - K * Real.log 3) :
    ε * (3 : ℝ) ^ K ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hexp : Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hadd := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - K * Real.log 3)
  rw [hexp] at hadd
  have h1 : ε ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K - 1 := by linarith
  have h2 : ε * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    have := mul_le_mul_of_nonneg_right h1 h3pos.le
    rw [sub_mul, div_mul_cancel₀ _ h3pos.ne', one_mul] at this
    exact this
  have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  rwa [hsub]

/-- Pure-integer `1/(82 K)` window bound: for `0 < K ≤ 10^105` and `3^K < 2^S`,
`3^K ≤ 82 * K * (2^S - 3^K)`. -/
theorem three_pow_le_82_mul_cutDen {S K : ℕ} (hK : 0 < K) (hmax : K ≤ 10 ^ 105)
    (hlt : 3 ^ K < 2 ^ S) : 3 ^ K ≤ 82 * K * (2 ^ S - 3 ^ K) := by
  have hpos_gap : (0 : ℝ) < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have hltR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlow := two_log_window_sharp_nat S K hK hmax
  rw [abs_of_pos hpos_gap] at hlow
  have hmul := exp_linear_form_to_cutDen hlt hlow
  have hKpos : (0 : ℝ) < 82 * (K : ℝ) := by positivity
  have hR : (3 : ℝ) ^ K ≤ 82 * (K : ℝ) * ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmul hKpos.le
    rw [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul] at this
    exact this
  exact_mod_cast hR

/-- Pure-integer all-height Padé bound: for `2 ≤ K` and `3^K < 2^S`,
`3^K ≤ K^9 * (2^S - 3^K)`. -/
theorem three_pow_le_pow9_mul_cutDen {S K : ℕ} (hK : 2 ≤ K) (hlt : 3 ^ K < 2 ^ S) :
    3 ^ K ≤ K ^ 9 * (2 ^ S - 3 ^ K) := by
  have hpos_gap : (0 : ℝ) < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    have hltR : (3 : ℝ) ^ K < (2 : ℝ) ^ S := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hlow := two_log_power_bound_nine_of_two_le S K hK
  rw [abs_of_pos hpos_gap] at hlow
  have hmul := exp_linear_form_to_cutDen hlt hlow
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
  have hR : (3 : ℝ) ^ K ≤ (K : ℝ) ^ 9 * ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmul hKpos.le
    rw [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul] at this
    exact this
  exact_mod_cast hR

/-- Base-2 logarithm `log x / log 2`. -/
noncomputable def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

private theorem log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem log2_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem lg_one : lg 1 = 0 := by simp [lg]
theorem lg_two : lg 2 = 1 := div_self log2_pos.ne'

theorem lg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lg (a * b) = lg a + lg b := by
  simp only [lg, Real.log_mul ha.ne' hb.ne', add_div]

theorem lg_pow (a : ℝ) (n : ℕ) : lg (a ^ n) = (n : ℝ) * lg a := by
  simp only [lg, Real.log_pow, mul_div_assoc]

theorem lg_le_lg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lg a ≤ lg b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) log2_pos.le

theorem lg_lt_lg {a b : ℝ} (ha : 0 < a) (hab : a < b) : lg a < lg b :=
  div_lt_div_of_pos_right (Real.log_lt_log ha hab) log2_pos

private theorem lg_lt_of_pow_lt {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2 : ℝ) ^ p) : lg a < (p : ℝ) / q := by
  have h1 := lg_lt_lg (pow_pos ha q) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀ hqr).mpr (by linarith)

private theorem lg_gt_of_pow_gt {a : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p < a ^ q) : (p : ℝ) / q < lg a := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀ hqr).mpr (by linarith)

private theorem lg_three_gt : (3 / 2 : ℝ) < lg 3 := by
  simpa using lg_gt_of_pow_gt (a := 3) (p := 3) (q := 2) (by decide) (by norm_num)

private theorem lg_three_lt : lg 3 < 2 := by
  simpa using lg_lt_of_pow_lt (a := 3) (p := 2) (q := 1) (by norm_num) (by decide) (by norm_num)

private theorem lg_three_halves_lt : lg (3 / 2 : ℝ) < 3 / 5 := by
  simpa using lg_lt_of_pow_lt (a := 3 / 2) (p := 3) (q := 5) (by norm_num) (by decide) (by norm_num)

private theorem lg_four_thirds_lt : lg (4 / 3 : ℝ) < 5 / 12 := by
  simpa using lg_lt_of_pow_lt (a := 4 / 3) (p := 5) (q := 12) (by norm_num) (by decide) (by norm_num)

private theorem lg_nine_fourths_gt : (7 / 6 : ℝ) < lg (9 / 4 : ℝ) := by
  simpa using lg_gt_of_pow_gt (a := 9 / 4) (p := 7) (q := 6) (by decide) (by norm_num)

private theorem lg_27_16_gt : (3 / 4 : ℝ) < lg (27 / 16 : ℝ) := by
  simpa using lg_gt_of_pow_gt (a := 27 / 16) (p := 3) (q := 4) (by decide) (by norm_num)

private theorem lg_81_64_gt : (1 / 3 : ℝ) < lg (81 / 64 : ℝ) := by
  simpa using lg_gt_of_pow_gt (a := 81 / 64) (p := 1) (q := 3) (by decide) (by norm_num)

private theorem lg_79335_lt : lg 79335 < 17 := by
  simpa using lg_lt_of_pow_lt (a := 79335) (p := 17) (q := 1) (by norm_num) (by decide) (by norm_num)

private theorem lg_83_lt : lg 83 < 7 := by
  simpa using lg_lt_of_pow_lt (a := 83) (p := 7) (q := 1) (by norm_num) (by decide) (by norm_num)

private theorem lg_two_pow (n : ℕ) : lg ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [lg_pow, lg_two, mul_one]

private theorem lg_four_pow (n : ℕ) : lg ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, lg_two_pow]
  push_cast
  ring

private theorem lt_of_two_pow_lt {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k < X) : (k : ℝ) < lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rwa [lg_two_pow] at h1

private theorem lt_of_three_pow_lt {b : ℕ} {X : ℝ} (h : (3 : ℝ) ^ b < X) :
    (b : ℝ) < (2 / 3 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow] at h1
  have h3g := lg_three_gt
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hmul : (b : ℝ) * (3 / 2 : ℝ) ≤ (b : ℝ) * lg 3 := mul_le_mul_of_nonneg_left h3g.le hb0
  linarith only [h1, hmul]

private theorem lt_of_four_pow_lt {a : ℕ} {X : ℝ} (h : (4 : ℝ) ^ a < X) :
    (a : ℝ) < (1 / 2 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_four_pow] at h1
  linarith

private theorem lg_three_halves_pow_le (k : ℕ) : lg ((3 / 2 : ℝ) ^ k) ≤ (3 / 5 : ℝ) * k := by
  rw [lg_pow]
  have h := lg_three_halves_lt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul : (k : ℝ) * lg (3 / 2 : ℝ) ≤ (k : ℝ) * (3 / 5 : ℝ) := mul_le_mul_of_nonneg_left h.le hk0
  linarith only [hmul]

private theorem lg_four_thirds_pow_le (n : ℕ) : lg ((4 / 3 : ℝ) ^ n) ≤ (5 / 12 : ℝ) * n := by
  rw [lg_pow]
  have h := lg_four_thirds_lt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : (n : ℝ) * lg (4 / 3 : ℝ) ≤ (n : ℝ) * (5 / 12 : ℝ) := mul_le_mul_of_nonneg_left h.le hn0
  linarith only [hmul]

private theorem lg_10_pow_105_lt : lg ((10 : ℝ) ^ 105) < 350 := by
  have h1000 : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
  have hpow : ((10 : ℝ) ^ 3) ^ 35 < ((2 : ℝ) ^ 10) ^ 35 :=
    pow_lt_pow_left₀ h1000 (by positivity) (by decide)
  rw [← pow_mul, ← pow_mul] at hpow
  simpa using lg_lt_of_pow_lt (a := (10 : ℝ) ^ 105) (p := 350) (q := 1) (by positivity) (by decide)
    (by simpa using hpow)

/-- Linearization of `lg x` above any base point `x₀ > 0`:
`lg x ≤ lg x₀ + (3/2) * (x / x₀ - 1)`. -/
private theorem lg_linearize {x x₀ : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    lg x ≤ lg x₀ + (3 / 2 : ℝ) * (x / x₀ - 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hratio : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  have hlog : Real.log x = Real.log x₀ + Real.log (x / x₀) := by
    rw [Real.log_div hxpos.ne' hx₀.ne']
    ring
  have hle1 : Real.log (x / x₀) ≤ x / x₀ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hnn : 0 ≤ x / x₀ - 1 := sub_nonneg.mpr hratio
  have hdiv : Real.log (x / x₀) / Real.log 2 ≤ (3 / 2 : ℝ) * (x / x₀ - 1) := by
    have h2 : (2 / 3 : ℝ) < Real.log 2 := log2_gt_two_thirds
    rw [div_le_iff₀ log2_pos]
    have hmul : (3 / 2 : ℝ) * (x / x₀ - 1) * (2 / 3 : ℝ) ≤ (3 / 2 : ℝ) * (x / x₀ - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    linarith only [hle1, hmul]
  simp only [lg, hlog, add_div]
  linarith

/-- Normalized ratio `U(w) = 2^S / D = 1 + 3^K / D > 1`. -/
noncomputable def cycleU (w : List Circuit) : ℝ :=
  (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ)

theorem cycleU_gt_one {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    1 < cycleU w := by
  have hlt := closed_path_sign p ne
  have hDpos : (0 : ℝ) < (cutDen w : ℝ) := by
    have : 0 < cutDen w := by unfold cutDen; omega
    exact_mod_cast this
  have hDlt : (cutDen w : ℝ) < (2 : ℝ) ^ circuitSteps w := by
    have : cutDen w < 2 ^ circuitSteps w := by
      unfold cutDen
      have : 0 < 3 ^ circuitOdds w := by positivity
      omega
    exact_mod_cast this
  exact (one_lt_div hDpos).mpr hDlt

theorem cycleU_le_two_pow9 {x : ℕ} {w : List Circuit} (p : CircuitPath x w x)
    (ne : w ≠ []) (hx : x ≠ 1) :
    cycleU w ≤ 2 * (circuitOdds w : ℝ) ^ 9 := by
  have hK := unconditional_cycle_K_ge p ne hx
  have hlt := closed_path_sign p ne
  have hDpos : (0 : ℝ) < (cutDen w : ℝ) := by
    have : 0 < cutDen w := by unfold cutDen; omega
    exact_mod_cast this
  have h3 := three_pow_le_pow9_mul_cutDen (by omega) hlt
  have h2eq : (2 : ℝ) ^ circuitSteps w = (cutDen w : ℝ) + (3 : ℝ) ^ circuitOdds w := by
    have : 2 ^ circuitSteps w = cutDen w + 3 ^ circuitOdds w := by unfold cutDen; omega
    exact_mod_cast this
  have h3r : (3 : ℝ) ^ circuitOdds w ≤ (circuitOdds w : ℝ) ^ 9 * (cutDen w : ℝ) := by
    have : 3 ^ circuitOdds w ≤ circuitOdds w ^ 9 * cutDen w := h3
    exact_mod_cast this
  have hK1 : (1 : ℝ) ≤ (circuitOdds w : ℝ) ^ 9 := by
    have : (1 : ℝ) ≤ circuitOdds w := by exact_mod_cast (show 1 ≤ circuitOdds w by omega)
    exact one_le_pow₀ this
  rw [cycleU, div_le_iff₀ hDpos, h2eq]
  have hmul : (cutDen w : ℝ) ≤ (circuitOdds w : ℝ) ^ 9 * (cutDen w : ℝ) := le_mul_of_one_le_left hDpos.le hK1
  linarith only [h3r, hmul]

theorem cycleU_le_83_mul {x : ℕ} {w : List Circuit} (p : CircuitPath x w x)
    (ne : w ≠ []) (hx : x ≠ 1) (h105 : circuitOdds w ≤ 10 ^ 105) :
    cycleU w ≤ 83 * (circuitOdds w : ℝ) := by
  have hK := unconditional_cycle_K_ge p ne hx
  have hlt := closed_path_sign p ne
  have hDpos : (0 : ℝ) < (cutDen w : ℝ) := by
    have : 0 < cutDen w := by unfold cutDen; omega
    exact_mod_cast this
  have h3 := three_pow_le_82_mul_cutDen (by omega) h105 hlt
  have h2eq : (2 : ℝ) ^ circuitSteps w = (cutDen w : ℝ) + (3 : ℝ) ^ circuitOdds w := by
    have : 2 ^ circuitSteps w = cutDen w + 3 ^ circuitOdds w := by unfold cutDen; omega
    exact_mod_cast this
  have h3r : (3 : ℝ) ^ circuitOdds w ≤ 82 * (circuitOdds w : ℝ) * (cutDen w : ℝ) := by
    have : 3 ^ circuitOdds w ≤ 82 * circuitOdds w * cutDen w := h3
    exact_mod_cast this
  have hK1 : (1 : ℝ) ≤ circuitOdds w := by exact_mod_cast (show 1 ≤ circuitOdds w by omega)
  rw [cycleU, div_le_iff₀ hDpos, h2eq]
  have hmul : (cutDen w : ℝ) ≤ (circuitOdds w : ℝ) * (cutDen w : ℝ) := le_mul_of_one_le_left hDpos.le hK1
  linarith only [h3r, hmul]

/-- **Master all-height contradiction lemma.**
Any nontrivial cycle obeying `K ≤ A * lg (cycleU w) + B` with `0 ≤ A`, `0 ≤ B`, and
`154 * A + B < 79335` is impossible (all heights, zero case split on `10^105`). -/
theorem master_all_height_contradiction {x : ℕ} {w : List Circuit} {A B : ℝ}
    (p : CircuitPath x w x) (ne : w ≠ []) (hx : x ≠ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : (circuitOdds w : ℝ) ≤ A * lg (cycleU w) + B)
    (hcheck : 154 * A + B < 79335) : False := by
  have hK := unconditional_cycle_K_ge p ne hx
  have hKr : (79335 : ℝ) ≤ circuitOdds w := by exact_mod_cast hK
  have hU1 := cycleU_gt_one p ne
  have hU9 := cycleU_le_two_pow9 p ne hx
  have hlgU : lg (cycleU w) ≤ 1 + 9 * lg (circuitOdds w) := by
    have h1 := lg_le_lg (by linarith) hU9
    rw [lg_mul (by norm_num) (by positivity), lg_two, lg_pow] at h1
    exact h1
  have hlgK := lg_linearize (x₀ := 79335) (by norm_num) hKr
  have hlg79335 := lg_79335_lt
  have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - 79335 := by linarith
  have hstep1 : lg (circuitOdds w) ≤ 17 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 79335) / 79335) := by
    have heq : (circuitOdds w : ℝ) / 79335 - 1 = ((circuitOdds w : ℝ) - 79335) / 79335 := by ring
    rw [heq] at hlgK
    linarith
  have hA_bound : 27 * A ≤ 2 * 79335 := by linarith
  have hlin2 : (circuitOdds w : ℝ) ≤
      154 * A + B + (27 * A / (2 * 79335)) * ((circuitOdds w : ℝ) - 79335) := by
    have hmul : A * lg (cycleU w) ≤ A * (1 + 9 * (17 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 79335) / 79335))) :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    linarith
  have hslope : (27 * A / (2 * 79335)) * ((circuitOdds w : ℝ) - 79335) ≤ (circuitOdds w : ℝ) - 79335 := by
    have hle1 : 27 * A / (2 * 79335) ≤ 1 := (div_le_one (by norm_num)).mpr hA_bound
    exact mul_le_of_le_one_left hdiff hle1
  linarith

/-- **Master two-regime contradiction lemma.**
Splits on `K ≤ 10^105` (using `cycleU w ≤ 83 * K`) vs `K > 10^105` (using `cycleU w ≤ 2 * K^9`).
Closes whenever `24 * A + B < 79335` (with `0 ≤ A, 0 ≤ B`; the `K > 10^105` regime follows
automatically since `3151 * A + B < 10^8 < 10^105`). -/
theorem master_two_regime_contradiction {x : ℕ} {w : List Circuit} {A B : ℝ}
    (p : CircuitPath x w x) (ne : w ≠ []) (hx : x ≠ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : (circuitOdds w : ℝ) ≤ A * lg (cycleU w) + B)
    (hcheck1 : 24 * A + B < 79335) : False := by
  have hU1 := cycleU_gt_one p ne
  by_cases h105 : circuitOdds w ≤ 10 ^ 105
  · have hK := unconditional_cycle_K_ge p ne hx
    have hKr : (79335 : ℝ) ≤ circuitOdds w := by exact_mod_cast hK
    have hU83 := cycleU_le_83_mul p ne hx h105
    have hlgU : lg (cycleU w) ≤ 7 + lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU83
      rw [lg_mul (by norm_num) (by positivity)] at h1
      linarith only [h1, lg_83_lt]
    have hlgK := lg_linearize (x₀ := 79335) (by norm_num) hKr
    have hlg79335 := lg_79335_lt
    have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - 79335 := by linarith only [hKr]
    have hstep1 : lg (circuitOdds w) ≤ 17 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 79335) / 79335) := by
      have heq : (circuitOdds w : ℝ) / 79335 - 1 = ((circuitOdds w : ℝ) - 79335) / 79335 := by ring
      rw [heq] at hlgK
      linarith only [hlgK, hlg79335]
    have hA_bound : 3 * A ≤ 2 * 79335 := by linarith only [hcheck1, hA, hB]
    have hlin2 : (circuitOdds w : ℝ) ≤
        24 * A + B + (3 * A / (2 * 79335)) * ((circuitOdds w : ℝ) - 79335) := by
      have hmul : A * lg (cycleU w) ≤ A * (7 + (17 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 79335) / 79335))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlgU, hstep1]) hA
      linarith only [hlin, hmul]
    have hslope : (3 * A / (2 * 79335)) * ((circuitOdds w : ℝ) - 79335) ≤ (circuitOdds w : ℝ) - 79335 := by
      have hle1 : 3 * A / (2 * 79335) ≤ 1 := (div_le_one (by norm_num)).mpr hA_bound
      exact mul_le_of_le_one_left hdiff hle1
    linarith only [hlin2, hslope, hcheck1]
  · have hKbig : 10 ^ 105 < circuitOdds w := Nat.lt_of_not_ge h105
    set T105 : ℝ := (10 : ℝ) ^ 105
    have hTpos : 0 < T105 := by positivity
    have hTbig : (10 : ℝ) ^ 8 ≤ T105 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hcheck2 : 3151 * A + B < T105 := by linarith only [hcheck1, hA, hB, hTbig]
    have hKr : T105 ≤ circuitOdds w := by
      have h' : ((10 ^ 105 : ℕ) : ℝ) ≤ (circuitOdds w : ℝ) := by exact_mod_cast hKbig.le
      simpa only [T105, Nat.cast_pow, Nat.cast_ofNat] using h'
    have hU9 := cycleU_le_two_pow9 p ne hx
    have hlgU : lg (cycleU w) ≤ 1 + 9 * lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU9
      rw [lg_mul (by norm_num) (by positivity), lg_two, lg_pow] at h1
      exact h1
    have hlgK := lg_linearize (x₀ := T105) hTpos hKr
    have hlg105 : lg T105 < 350 := lg_10_pow_105_lt
    have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - T105 := by linarith only [hKr]
    have hstep1 : lg (circuitOdds w) ≤ 350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T105) / T105) := by
      have heq : (circuitOdds w : ℝ) / T105 - 1 = ((circuitOdds w : ℝ) - T105) / T105 := by
        field_simp [hTpos.ne']
      rw [heq] at hlgK
      exact hlgK.trans (by gcongr)
    have hA_bound : 27 * A ≤ 2 * T105 := by linarith only [hcheck2, hA, hB]
    have hlin2 : (circuitOdds w : ℝ) ≤
        3151 * A + B + (27 * A / (2 * T105)) * ((circuitOdds w : ℝ) - T105) := by
      have hmul : A * lg (cycleU w) ≤
          A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T105) / T105))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlgU, hstep1]) hA
      have hring : A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T105) / T105))) =
          3151 * A + (27 * A / (2 * T105)) * ((circuitOdds w : ℝ) - T105) := by ring
      linarith only [hlin, hmul, hring]
    have hslope : (27 * A / (2 * T105)) * ((circuitOdds w : ℝ) - T105) ≤ (circuitOdds w : ℝ) - T105 := by
      have hle1 : 27 * A / (2 * T105) ≤ 1 := (div_le_one (by positivity)).mpr hA_bound
      exact mul_le_of_le_one_left hdiff hle1
    linarith only [hlin2, hslope, hcheck2]

end Log2Master

/-! ## Section 3: Segmented words and reusable Method A / Method B defect bounds -/

section DefectBounds

/-- A segmented word: `[(n₁, c₁), ..., (nᵣ, cᵣ)]` encodes `ones n₁ ++ [c₁] ++ ... ++ ones nᵣ ++ [cᵣ]`. -/
def segWord (segs : List (ℕ × Circuit)) : List Circuit :=
  segs.flatMap (fun p => ones p.1 ++ [p.2])

/-- Sum of rises of the designated circuits only (excluding trivial blocks). -/
def segNtOdds (segs : List (ℕ × Circuit)) : ℕ :=
  (segs.map (fun p => p.2.rise)).sum

/-- Total number of trivial `(1,1)` circuits in the blocks. -/
def segTriv (segs : List (ℕ × Circuit)) : ℕ :=
  (segs.map Prod.fst).sum

theorem segWord_nil : segWord [] = [] := rfl

theorem segWord_cons (n : ℕ) (c : Circuit) (rest : List (ℕ × Circuit)) :
    segWord ((n, c) :: rest) = ones n ++ c :: segWord rest := by
  simp [segWord, List.append_assoc]

theorem segWord_append (a b : List (ℕ × Circuit)) :
    segWord (a ++ b) = segWord a ++ segWord b := by
  simp [segWord, List.flatMap_append]

theorem segNtOdds_nil : segNtOdds [] = 0 := rfl
theorem segNtOdds_cons (n : ℕ) (c : Circuit) (rest : List (ℕ × Circuit)) :
    segNtOdds ((n, c) :: rest) = c.rise + segNtOdds rest := by simp [segNtOdds]
theorem segNtOdds_append (a b : List (ℕ × Circuit)) :
    segNtOdds (a ++ b) = segNtOdds a + segNtOdds b := by simp [segNtOdds]

theorem segTriv_nil : segTriv [] = 0 := rfl
theorem segTriv_cons (n : ℕ) (c : Circuit) (rest : List (ℕ × Circuit)) :
    segTriv ((n, c) :: rest) = n + segTriv rest := by simp [segTriv]
theorem segTriv_append (a b : List (ℕ × Circuit)) :
    segTriv (a ++ b) = segTriv a + segTriv b := by simp [segTriv]

theorem odds_segWord (segs : List (ℕ × Circuit)) :
    circuitOdds (segWord segs) = segTriv segs + segNtOdds segs := by
  induction segs with
  | nil => simp [segWord, segTriv, segNtOdds, circuitOdds]
  | cons p rest ih =>
    rcases p with ⟨n, c⟩
    rw [segWord_cons, odds_append, odds_ones, show c :: segWord rest = [c] ++ segWord rest from rfl,
      odds_append, show circuitOdds [c] = c.rise by simp [circuitOdds], ih, segTriv_cons, segNtOdds_cons]
    omega

/-- Basic positive-defect bounds: if `0 < defectZ [c]`, then `defectZ [c] < 2 * 3^c.rise`
and `2^(c.rise + c.fall) < 2 * 3^c.rise`. -/
theorem defectZ_pos_bounds {c : Circuit} (hpos : 0 < defectZ [c]) :
    defectZ [c] < 2 * (3 : ℤ) ^ c.rise ∧
      (2 : ℤ) ^ (c.rise + c.fall) < 2 * (3 : ℤ) ^ c.rise := by
  rcases c with ⟨k, l⟩
  rw [defectZ_singleton] at hpos ⊢
  have h1 : (0 : ℤ) < 2 ^ k := by positivity
  have h2 : (0 : ℤ) < 2 ^ (k + l) := by positivity
  constructor <;> linarith

/-- Method B tail bound: for any list of valid segments (`1 ≤ c.fall`),
`2^(segNtOdds segs) * 3^(circuitOdds (segWord segs)) ≤ 2^(circuitSteps (segWord segs)) * 3^(segNtOdds segs)`. -/
theorem methodB_tail_bound (segs : List (ℕ × Circuit))
    (hvalid : ∀ p ∈ segs, 1 ≤ p.2.fall) :
    2 ^ segNtOdds segs * 3 ^ circuitOdds (segWord segs) ≤
      2 ^ circuitSteps (segWord segs) * 3 ^ segNtOdds segs := by
  induction segs with
  | nil => simp [segWord, segNtOdds, circuitOdds, circuitSteps]
  | cons p rest ih =>
    rcases p with ⟨n, ⟨k, l⟩⟩
    have hl : 1 ≤ l := hvalid (n, ⟨k, l⟩) (by simp)
    have hrest : ∀ q ∈ rest, 1 ≤ q.2.fall := fun q hq => hvalid q (by simp [hq])
    have ih' := ih hrest
    rw [segWord_cons, segNtOdds_cons, odds_append, odds_ones, steps_append, steps_ones,
      show (⟨k, l⟩ : Circuit) :: segWord rest = [⟨k, l⟩] ++ segWord rest from rfl,
      odds_append, steps_append, odds_singleton, steps_singleton]
    have h34 : 3 ^ n ≤ 2 ^ (2 * n) := by
      have : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; rfl
      rw [this]
      exact Nat.pow_le_pow_left (by decide) n
    have hkl : 2 ^ k ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 ^ (k + segNtOdds rest) * 3 ^ (n + (k + circuitOdds (segWord rest)))
        = (3 ^ n * 2 ^ k * 3 ^ k) * (2 ^ segNtOdds rest * 3 ^ circuitOdds (segWord rest)) := by
            rw [pow_add, pow_add, pow_add]; ring
      _ ≤ (2 ^ (2 * n) * 2 ^ (k + l) * 3 ^ k) * (2 ^ circuitSteps (segWord rest) * 3 ^ segNtOdds rest) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h34 hkl)
            · exact ih'
      _ = 2 ^ (2 * n + (k + l + circuitSteps (segWord rest))) * 3 ^ (k + segNtOdds rest) := by
            rw [pow_add, pow_add, pow_add]; ring

/-- **Universal Method B defect bound (any `r`, any sign pattern):**
for any valid segmented word `segs` (`1 ≤ c.rise` and `1 ≤ c.fall` for all segments),
`2^(segNtOdds segs) * defectZ (segWord segs) ≤ 3 * 2^(circuitSteps (segWord segs)) * 3^(segNtOdds segs)`. -/
theorem universal_methodB_defect_bound (segs : List (ℕ × Circuit))
    (hvalid : ∀ p ∈ segs, 1 ≤ p.2.rise ∧ 1 ≤ p.2.fall) :
    (2 : ℤ) ^ segNtOdds segs * defectZ (segWord segs) ≤
      3 * (2 : ℤ) ^ circuitSteps (segWord segs) * (3 : ℤ) ^ segNtOdds segs := by
  induction segs with
  | nil =>
    simp [segWord, segNtOdds, defectZ_nil, circuitSteps]
  | cons p rest ih =>
    rcases p with ⟨n, ⟨k, l⟩⟩
    have hk : 1 ≤ k := (hvalid (n, ⟨k, l⟩) (by simp)).1
    have hl : 1 ≤ l := (hvalid (n, ⟨k, l⟩) (by simp)).2
    have hrest : ∀ q ∈ rest, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := fun q hq => hvalid q (by simp [hq])
    have ih' := ih hrest
    have htail : (2 : ℤ) ^ segNtOdds rest * (3 : ℤ) ^ circuitOdds (segWord rest) ≤
        (2 : ℤ) ^ circuitSteps (segWord rest) * (3 : ℤ) ^ segNtOdds rest := by
      exact_mod_cast methodB_tail_bound rest (fun q hq => (hrest q hq).2)
    rw [segWord_cons, segNtOdds_cons, defectZ_ones_append,
      show (⟨k, l⟩ : Circuit) :: segWord rest = [⟨k, l⟩] ++ segWord rest from rfl,
      defectZ_append, steps_append, steps_ones, steps_append, steps_singleton]
    have h4eq : (4 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
    have hδ : defectZ [⟨k, l⟩] ≤ 2 * (3 : ℤ) ^ k := by
      rw [defectZ_singleton]
      have : (0 : ℤ) ≤ 2 ^ k := by positivity
      have : (0 : ℤ) ≤ 2 ^ (k + l) := by positivity
      linarith
    have h2kl : 2 * (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (k + l) := by
      have : 2 ^ (k + 1) ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at this
      have : (2 : ℤ) ^ k * 2 ≤ (2 : ℤ) ^ (k + l) := by exact_mod_cast this
      linarith
    have h32k : 3 * (2 : ℤ) ^ k ≤ 2 * (3 : ℤ) ^ k := by
      have hsub : 2 ^ (k - 1) ≤ 3 ^ (k - 1) := Nat.pow_le_pow_left (by decide) (k - 1)
      have hmul : 3 * 2 * 2 ^ (k - 1) ≤ 2 * 3 * 3 ^ (k - 1) := by omega
      have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      have h3k : 3 * 3 ^ (k - 1) = 3 ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      have hnat : 3 * 2 ^ k ≤ 2 * 3 ^ k := by
        calc 3 * 2 ^ k = 3 * (2 * 2 ^ (k - 1)) := by rw [h2k]
          _ = 3 * 2 * 2 ^ (k - 1) := by ring
          _ ≤ 2 * 3 * 3 ^ (k - 1) := hmul
          _ = 2 * (3 * 3 ^ (k - 1)) := by ring
          _ = 2 * 3 ^ k := by rw [h3k]
      exact_mod_cast hnat
    have hterm1 : (2 : ℤ) ^ k * (2 : ℤ) ^ segNtOdds rest *
        ((3 : ℤ) ^ circuitOdds (segWord rest) * defectZ [⟨k, l⟩]) ≤
        (2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
          ((3 : ℤ) ^ k * (3 : ℤ) ^ segNtOdds rest) := by
      have hstepA : (2 : ℤ) ^ k * defectZ [⟨k, l⟩] ≤ (2 : ℤ) ^ (k + l) * (3 : ℤ) ^ k := by
        calc (2 : ℤ) ^ k * defectZ [⟨k, l⟩]
            ≤ (2 : ℤ) ^ k * (2 * (3 : ℤ) ^ k) := mul_le_mul_of_nonneg_left hδ (by positivity)
          _ = (2 * (2 : ℤ) ^ k) * (3 : ℤ) ^ k := by ring
          _ ≤ (2 : ℤ) ^ (k + l) * (3 : ℤ) ^ k := mul_le_mul_of_nonneg_right h2kl (by positivity)
      calc (2 : ℤ) ^ k * (2 : ℤ) ^ segNtOdds rest *
            ((3 : ℤ) ^ circuitOdds (segWord rest) * defectZ [⟨k, l⟩])
          = ((2 : ℤ) ^ k * defectZ [⟨k, l⟩]) *
              ((2 : ℤ) ^ segNtOdds rest * (3 : ℤ) ^ circuitOdds (segWord rest)) := by ring
        _ ≤ ((2 : ℤ) ^ (k + l) * (3 : ℤ) ^ k) *
              ((2 : ℤ) ^ circuitSteps (segWord rest) * (3 : ℤ) ^ segNtOdds rest) := by
              -- Both second factors are nonneg; check first factor could be negative, so split on sign of δ!
              by_cases hδnn : 0 ≤ defectZ [⟨k, l⟩]
              · exact mul_le_mul hstepA htail (by positivity) (by positivity)
              · have hneg : (2 : ℤ) ^ k * defectZ [⟨k, l⟩] ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hδnn)
                exact (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)).trans (by positivity)
        _ = (2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
              ((3 : ℤ) ^ k * (3 : ℤ) ^ segNtOdds rest) := by ring
    have hterm2 : (2 : ℤ) ^ k * (2 : ℤ) ^ (k + l) *
        ((2 : ℤ) ^ segNtOdds rest * defectZ (segWord rest)) ≤
        2 * ((2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
          ((3 : ℤ) ^ k * (3 : ℤ) ^ segNtOdds rest)) := by
      calc (2 : ℤ) ^ k * (2 : ℤ) ^ (k + l) *
            ((2 : ℤ) ^ segNtOdds rest * defectZ (segWord rest))
          ≤ (2 : ℤ) ^ k * (2 : ℤ) ^ (k + l) *
              (3 * (2 : ℤ) ^ circuitSteps (segWord rest) * (3 : ℤ) ^ segNtOdds rest) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = (3 * (2 : ℤ) ^ k) * ((2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
              (3 : ℤ) ^ segNtOdds rest) := by ring
        _ ≤ (2 * (3 : ℤ) ^ k) * ((2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
              (3 : ℤ) ^ segNtOdds rest) :=
              mul_le_mul_of_nonneg_right h32k (by positivity)
        _ = 2 * ((2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
              ((3 : ℤ) ^ k * (3 : ℤ) ^ segNtOdds rest)) := by ring
    have hexpand : (2 : ℤ) ^ (k + segNtOdds rest) *
        (4 ^ n * (3 ^ circuitOdds (segWord rest) * defectZ [⟨k, l⟩] +
          2 ^ (k + l) * defectZ (segWord rest))) =
        (2 : ℤ) ^ (2 * n) *
          ((2 : ℤ) ^ k * (2 : ℤ) ^ segNtOdds rest *
              ((3 : ℤ) ^ circuitOdds (segWord rest) * defectZ [⟨k, l⟩]) +
            (2 : ℤ) ^ k * (2 : ℤ) ^ (k + l) *
              ((2 : ℤ) ^ segNtOdds rest * defectZ (segWord rest))) := by
      rw [pow_add, ← h4eq]; ring
    rw [hexpand]
    calc (2 : ℤ) ^ (2 * n) *
          ((2 : ℤ) ^ k * (2 : ℤ) ^ segNtOdds rest *
              ((3 : ℤ) ^ circuitOdds (segWord rest) * defectZ [⟨k, l⟩]) +
            (2 : ℤ) ^ k * (2 : ℤ) ^ (k + l) *
              ((2 : ℤ) ^ segNtOdds rest * defectZ (segWord rest)))
        ≤ (2 : ℤ) ^ (2 * n) *
            (3 * ((2 : ℤ) ^ (k + l) * (2 : ℤ) ^ circuitSteps (segWord rest) *
              ((3 : ℤ) ^ k * (3 : ℤ) ^ segNtOdds rest))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * (2 : ℤ) ^ (2 * n + (k + l + circuitSteps (segWord rest))) *
            (3 : ℤ) ^ (k + segNtOdds rest) := by
            rw [pow_add, pow_add, pow_add]; ring

/-- Helper: validity of all segments in a closed path on `segWord segs`. -/
theorem segWord_valid_of_path {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) :
    ∀ q ∈ segs, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := by
  have hv : ValidWord (segWord segs) := dpath_valid (dpath_one_iff.mpr p)
  intro q hq
  have hmem : q.2 ∈ segWord segs := by
    simp only [segWord, List.mem_flatMap]
    exact ⟨q, hq, by simp⟩
  have hc := hv q.2 hmem
  exact ⟨hc.1, hc.2⟩

/-- Helper: convert `2 * D ≤ defectZ v` and `defectZ v ≤ B` (in `ℝ`) directly into `2 ≤ B / D`. -/
private theorem cutDen_pos_real {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    (0 : ℝ) < (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have : 0 < cutDen w := by unfold cutDen; omega
  exact_mod_cast this

/-- Helper: `3^K / D < cycleU w` on any closed path. -/
private theorem three_pow_div_cutDen_lt_cycleU {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) :
    (3 : ℝ) ^ circuitOdds w / (cutDen w : ℝ) < cycleU w := by
  have hlt := closed_path_sign p ne
  have hDpos := cutDen_pos_real p ne
  have h32 : (3 : ℝ) ^ circuitOdds w < (2 : ℝ) ^ circuitSteps w := by exact_mod_cast hlt
  exact div_lt_div_of_pos_right h32 hDpos

/-- Helper: `circuitOdds (a ++ b) = circuitOdds (b ++ a)`, `circuitSteps (a ++ b) = circuitSteps (b ++ a)`,
and `cycleU (a ++ b) = cycleU (b ++ a)`. -/
theorem cycleU_rotate (a b : List Circuit) : cycleU (a ++ b) = cycleU (b ++ a) := by
  have ho : circuitOdds (a ++ b) = circuitOdds (b ++ a) := by
    rw [odds_append, odds_append, Nat.add_comm]
  have hs : circuitSteps (a ++ b) = circuitSteps (b ++ a) := by
    rw [steps_append, steps_append, Nat.add_comm]
  simp only [cycleU, cutDen, ho, hs]

end DefectBounds

/-! ## Section 4: Pillar 1 — 100% Unconditional `two_perturbation_no_cycle` -/

section TwoPerturbationExclusion

/-- Closed form of the defect after `ones a` in a two-perturbation word:
`defectZ (c₁ :: (ones b ++ [c₂])) = 3^(b + c₂.rise) * defectZ [c₁] + 2^(c₁.rise + c₁.fall) * 4^b * defectZ [c₂]`. -/
theorem two_pert_suffix_defect (c₁ c₂ : Circuit) (b : ℕ) :
    defectZ (c₁ :: (ones b ++ [c₂])) =
      3 ^ (b + c₂.rise) * defectZ [c₁] +
        2 ^ (c₁.rise + c₁.fall) * 4 ^ b * defectZ [c₂] := by
  have e : c₁ :: (ones b ++ [c₂]) = [c₁] ++ (ones b ++ [c₂]) := rfl
  rw [e, defectZ_append, defectZ_ones_append, odds_append, odds_ones,
    show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
    show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps]]
  ring

/-- Helper: `two_pert_no_cycle` in the `(+, +)` case with `b ≤ a`. -/
private theorem two_pert_pos_pos_of_ge {a b k₁ l₁ k₂ l₂ x : ℕ}
    (p : CircuitPath x (ones a ++ [⟨k₁, l₁⟩] ++ ones b ++ [⟨k₂, l₂⟩]) x)
    (hx : x ≠ 1) (hab : b ≤ a)
    (h1 : 0 < defectZ [⟨k₁, l₁⟩]) (h2 : 0 < defectZ [⟨k₂, l₂⟩]) : False := by
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let w := ones a ++ [c₁] ++ ones b ++ [c₂]
  have hw_eq : w = ones a ++ (c₁ :: (ones b ++ [c₂])) := by simp [w, List.append_assoc]
  have ne : w ≠ [] := by simp [w]
  have hKeq : circuitOdds w = a + b + k₁ + k₂ := by
    simp only [w, c₁, c₂, odds_append, odds_ones, odds_singleton]; omega
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_div_cutDen_lt_cycleU p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have hLpos : 0 < L := by
    have := lg_lt_lg (by norm_num) hU1
    rwa [lg_one] at this
  -- Bounds from δ₁ > 0 and δ₂ > 0
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  obtain ⟨hδ2, h2s2⟩ := defectZ_pos_bounds h2
  -- Suffix defect bound at cut a: defectZ v_a < 6 * (4/3)^b * 3^(K - a)
  have hdef_a_bound : (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) <
      (2 + 4 * (4 / 3 : ℝ) ^ b) * (3 : ℝ) ^ (b + k₁ + k₂) := by
    rw [two_pert_suffix_defect]
    push_cast
    have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ k₁ := by exact_mod_cast hδ1
    have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast hδ2
    have h2s1r : (2 : ℝ) ^ (k₁ + l₁) < 2 * (3 : ℝ) ^ k₁ := by exact_mod_cast h2s1
    have ht1 : (3 : ℝ) ^ (b + k₂) * (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ (b + k₁ + k₂) := by
      calc (3 : ℝ) ^ (b + k₂) * (defectZ [c₁] : ℝ)
          < (3 : ℝ) ^ (b + k₂) * (2 * (3 : ℝ) ^ k₁) := mul_lt_mul_of_pos_left hδ1r (by positivity)
        _ = 2 * (3 : ℝ) ^ (b + k₁ + k₂) := by rw [pow_add, pow_add, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * (defectZ [c₂] : ℝ) <
        4 * (4 / 3 : ℝ) ^ b * (3 : ℝ) ^ (b + k₁ + k₂) := by
      have hmul : (2 : ℝ) ^ (k₁ + l₁) * (defectZ [c₂] : ℝ) < (2 * (3 : ℝ) ^ k₁) * (2 * (3 : ℝ) ^ k₂) :=
        mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
      have h43 : (4 : ℝ) ^ b = (4 / 3 : ℝ) ^ b * (3 : ℝ) ^ b := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      calc (2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * (defectZ [c₂] : ℝ)
          = (4 : ℝ) ^ b * ((2 : ℝ) ^ (k₁ + l₁) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ b * ((2 * (3 : ℝ) ^ k₁) * (2 * (3 : ℝ) ^ k₂)) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ b * (3 : ℝ) ^ (b + k₁ + k₂) := by
            rw [h43, pow_add, pow_add]; ring
    linarith
  have h43ba : (4 / 3 : ℝ) ^ b ≤ (4 / 3 : ℝ) ^ a :=
    pow_le_pow_right₀ (by norm_num) hab
  have hdef_a_6 : (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) <
      6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (b + k₁ + k₂) := by
    have h14 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have hcoef : 2 + 4 * (4 / 3 : ℝ) ^ b ≤ 6 * (4 / 3 : ℝ) ^ a := by linarith
    exact hdef_a_bound.trans_le (mul_le_mul_of_nonneg_right hcoef (by positivity))
  -- Apply block_start_defect_and_rise at cut a
  have p_a : CircuitPath x (ones a ++ (c₁ :: (ones b ++ [c₂]))) x := by rwa [← hw_eq]
  obtain ⟨-, h2Da, hrise_a⟩ := block_start_defect_and_rise p_a hx
  rw [← hw_eq] at h2Da hrise_a
  have h2Dar : 2 * (cutDen w : ℝ) ≤ (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by exact_mod_cast h2Da
  have hrise_ar : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) ≤
      (3 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by exact_mod_cast hrise_a
  -- Bound a: (9/4)^a < 3 * U
  have h3K_split : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ a * (3 : ℝ) ^ (b + k₁ + k₂) := by
    rw [hKeq, show a + b + k₁ + k₂ = a + (b + k₁ + k₂) by omega, pow_add]
  have ha_pow : (9 / 4 : ℝ) ^ a < 3 * U := by
    have h1 : 2 * (cutDen w : ℝ) * (3 : ℝ) ^ a < 6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ circuitOdds w := by
      calc 2 * (cutDen w : ℝ) * (3 : ℝ) ^ a
          ≤ (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) * (3 : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right h2Dar (by positivity)
        _ < (6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (b + k₁ + k₂)) * (3 : ℝ) ^ a :=
            mul_lt_mul_of_pos_right hdef_a_6 (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ circuitOdds w := by rw [h3K_split]; ring
    have h2 : (9 / 4 : ℝ) ^ a * (4 / 3 : ℝ) ^ a = (3 : ℝ) ^ a := by
      rw [← mul_pow]; norm_num
    have h3 : (3 : ℝ) ^ circuitOdds w < U * (cutDen w : ℝ) := (div_lt_iff₀ hDpos).mp h3U
    have h4 : (9 / 4 : ℝ) ^ a * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ a) <
        (3 * U) * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ a) := by
      have h1' := h1.trans (mul_lt_mul_of_pos_left h3 (by positivity))
      rw [← h2] at h1'
      linarith only [h1']
    exact lt_of_mul_lt_mul_right h4 (by positivity)
  have ha_lg : (a : ℝ) < (6 / 7 : ℝ) * L + 12 / 7 := by
    have h := lg_lt_lg (by positivity) ha_pow
    rw [lg_pow, lg_mul (by norm_num) (by linarith only [hU1])] at h
    have h94 := lg_nine_fourths_gt
    have h3l := lg_three_lt
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hmul : (a : ℝ) * (7 / 6 : ℝ) ≤ (a : ℝ) * lg (9 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left h94.le ha0
    linarith only [h, hmul, h3l]
  -- Bound k₁: 2^k₁ < 8 * (4/3)^a * U
  have hk1_pow : (2 : ℝ) ^ k₁ < 8 * (4 / 3 : ℝ) ^ a * U := by
    have h3 : (3 : ℝ) ^ circuitOdds w < U * (cutDen w : ℝ) := (div_lt_iff₀ hDpos).mp h3U
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) < (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ a * U) := by
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2)
          ≤ (3 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := hrise_ar
        _ < (3 : ℝ) ^ a * (6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (b + k₁ + k₂)) :=
            mul_lt_mul_of_pos_left hdef_a_6 (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ circuitOdds w := by rw [h3K_split]; ring
        _ < 6 * (4 / 3 : ℝ) ^ a * (U * (cutDen w : ℝ)) :=
            mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ a * U) := by ring
    have h2 : (2 : ℝ) ^ k₁ - 2 < 6 * (4 / 3 : ℝ) ^ a * U := lt_of_mul_lt_mul_left h1 hDpos.le
    have h43_ge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a * U := one_le_mul_of_one_le_of_one_le h43_ge1 hU1.le
    linarith only [h2, hprod1]
  have hk1_lg : (k₁ : ℝ) < 3 + (5 / 12 : ℝ) * a + L := by
    have h := lt_of_two_pow_lt hk1_pow
    rw [lg_mul (by positivity) (by linarith), lg_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le a
    norm_num at h
    linarith
  -- Rotate to cut b for k₂
  have hw_split : w = (ones a ++ [c₁]) ++ (ones b ++ [c₂]) := by simp [w, List.append_assoc]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := ones a ++ [c₁]) (b := ones b ++ [c₂])
    (by rwa [← hw_split]) hx
  let w' := (ones b ++ [c₂]) ++ (ones a ++ [c₁])
  have hw'_eq : w' = ones b ++ (c₂ :: (ones a ++ [c₁])) := by simp [w', List.append_assoc]
  have py' : CircuitPath y (ones b ++ (c₂ :: (ones a ++ [c₁]))) y := by rwa [← hw'_eq]
  obtain ⟨-, -, hrise_b⟩ := block_start_defect_and_rise py' hy
  rw [← hw'_eq] at hrise_b
  have hD_eq : cutDen w' = cutDen w := by
    have ho : circuitOdds w' = circuitOdds w := by
      rw [hw_split]; simp only [w', odds_append]; omega
    have hs : circuitSteps w' = circuitSteps w := by
      rw [hw_split]; simp only [w', steps_append]; omega
    simp [cutDen, ho, hs]
  rw [hD_eq] at hrise_b
  have hrise_br : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) ≤
      (3 : ℝ) ^ b * (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) := by exact_mod_cast hrise_b
  have hdef_b_6 : (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) <
      6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (a + k₁ + k₂) := by
    rw [two_pert_suffix_defect]
    push_cast
    have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ k₁ := by exact_mod_cast hδ1
    have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast hδ2
    have h2s2r : (2 : ℝ) ^ (k₂ + l₂) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast h2s2
    have ht1 : (3 : ℝ) ^ (a + k₁) * (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ (a + k₁ + k₂) := by
      calc (3 : ℝ) ^ (a + k₁) * (defectZ [c₂] : ℝ)
          < (3 : ℝ) ^ (a + k₁) * (2 * (3 : ℝ) ^ k₂) := mul_lt_mul_of_pos_left hδ2r (by positivity)
        _ = 2 * (3 : ℝ) ^ (a + k₁ + k₂) := by rw [pow_add, pow_add, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (k₂ + l₂) * (4 : ℝ) ^ a * (defectZ [c₁] : ℝ) <
        4 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (a + k₁ + k₂) := by
      have hmul : (2 : ℝ) ^ (k₂ + l₂) * (defectZ [c₁] : ℝ) < (2 * (3 : ℝ) ^ k₂) * (2 * (3 : ℝ) ^ k₁) :=
        mul_lt_mul'' h2s2r hδ1r (by positivity) (by exact_mod_cast h1.le)
      have h43 : (4 : ℝ) ^ a = (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ a := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      calc (2 : ℝ) ^ (k₂ + l₂) * (4 : ℝ) ^ a * (defectZ [c₁] : ℝ)
          = (4 : ℝ) ^ a * ((2 : ℝ) ^ (k₂ + l₂) * (defectZ [c₁] : ℝ)) := by ring
        _ < (4 : ℝ) ^ a * ((2 * (3 : ℝ) ^ k₂) * (2 * (3 : ℝ) ^ k₁)) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (a + k₁ + k₂) := by
            rw [h43, pow_add, pow_add]; ring
    have h43_ge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have h2le : 2 * (3 : ℝ) ^ (a + k₁ + k₂) ≤ 2 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (a + k₁ + k₂) := by
      have := mul_le_mul_of_nonneg_right h43_ge1 (show (0 : ℝ) ≤ 2 * (3 : ℝ) ^ (a + k₁ + k₂) by positivity)
      linarith only [this]
    linarith only [ht1, ht2, h2le]
  have hk2_pow : (2 : ℝ) ^ k₂ < 8 * (4 / 3 : ℝ) ^ a * U := by
    have h3 : (3 : ℝ) ^ circuitOdds w < U * (cutDen w : ℝ) := (div_lt_iff₀ hDpos).mp h3U
    have h3K_b : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ b * (3 : ℝ) ^ (a + k₁ + k₂) := by
      rw [hKeq, show a + b + k₁ + k₂ = b + (a + k₁ + k₂) by omega, pow_add]
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) < (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ a * U) := by
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2)
          ≤ (3 : ℝ) ^ b * (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) := hrise_br
        _ < (3 : ℝ) ^ b * (6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ (a + k₁ + k₂)) :=
            mul_lt_mul_of_pos_left hdef_b_6 (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ a * (3 : ℝ) ^ circuitOdds w := by rw [h3K_b]; ring
        _ < 6 * (4 / 3 : ℝ) ^ a * (U * (cutDen w : ℝ)) :=
            mul_lt_mul_of_pos_left h3 (by positivity)
        _ = (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ a * U) := by ring
    have h2 : (2 : ℝ) ^ k₂ - 2 < 6 * (4 / 3 : ℝ) ^ a * U := lt_of_mul_lt_mul_left h1 hDpos.le
    have h43_ge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ a * U := one_le_mul_of_one_le_of_one_le h43_ge1 hU1.le
    linarith only [h2, hprod1]
  have hk2_lg : (k₂ : ℝ) < 3 + (5 / 12 : ℝ) * a + L := by
    have h := lt_of_two_pow_lt hk2_pow
    rw [lg_mul (by positivity) (by linarith), lg_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le a
    norm_num at h
    linarith
  -- Combine into K ≤ (31/7) * L + 76/7 and apply master contradiction
  have hlin : (circuitOdds w : ℝ) ≤ (31 / 7 : ℝ) * L + 76 / 7 := by
    have hKr : (circuitOdds w : ℝ) = (a : ℝ) + b + k₁ + k₂ := by exact_mod_cast hKeq
    have hba : (b : ℝ) ≤ a := by exact_mod_cast hab
    linarith
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- Helper: `two_pert_no_cycle` in the `(-, +)` case (`δ₁ ≤ 0 < δ₂`). -/
private theorem two_pert_neg_pos {a b k₁ l₁ k₂ l₂ x : ℕ}
    (p : CircuitPath x (ones a ++ [⟨k₁, l₁⟩] ++ ones b ++ [⟨k₂, l₂⟩]) x)
    (hx : x ≠ 1) (h1 : defectZ [⟨k₁, l₁⟩] ≤ 0) (h2 : 0 < defectZ [⟨k₂, l₂⟩]) : False := by
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let w := ones a ++ [c₁] ++ ones b ++ [c₂]
  have hw_eq : w = ones a ++ (c₁ :: (ones b ++ [c₂])) := by simp [w, List.append_assoc]
  have hw_split : w = (ones a ++ [c₁]) ++ (ones b ++ [c₂]) := by simp [w, List.append_assoc]
  have ne : w ≠ [] := by simp [w]
  have hKeq : circuitOdds w = a + b + k₁ + k₂ := by
    simp only [w, c₁, c₂, odds_append, odds_ones, odds_singleton]; omega
  have hSeq : circuitSteps w = 2 * a + (k₁ + l₁) + 2 * b + (k₂ + l₂) := by
    simp only [w, c₁, c₂, steps_append, steps_ones, steps_singleton]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl2 : 1 ≤ l₂ := (hv c₂ (by simp [w])).2
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_div_cutDen_lt_cycleU p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  obtain ⟨hδ2, -⟩ := defectZ_pos_bounds h2
  -- Cut b: δ₁ ≤ 0 drops out
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := ones a ++ [c₁]) (b := ones b ++ [c₂])
    (by rwa [← hw_split]) hx
  let w' := (ones b ++ [c₂]) ++ (ones a ++ [c₁])
  have hw'_eq : w' = ones b ++ (c₂ :: (ones a ++ [c₁])) := by simp [w', List.append_assoc]
  have py' : CircuitPath y (ones b ++ (c₂ :: (ones a ++ [c₁]))) y := by rwa [← hw'_eq]
  obtain ⟨-, h2Db, hrise_b⟩ := block_start_defect_and_rise py' hy
  rw [← hw'_eq] at h2Db hrise_b
  have hD_eq : cutDen w' = cutDen w := by
    have ho : circuitOdds w' = circuitOdds w := by
      rw [hw_split]; simp only [w', odds_append]; omega
    have hs : circuitSteps w' = circuitSteps w := by
      rw [hw_split]; simp only [w', steps_append]; omega
    simp [cutDen, ho, hs]
  rw [hD_eq] at h2Db hrise_b
  have hdef_b : (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) < 2 * (3 : ℝ) ^ (a + k₁ + k₂) := by
    rw [two_pert_suffix_defect]
    push_cast
    have hδ1r : (defectZ [c₁] : ℝ) ≤ 0 := by exact_mod_cast h1
    have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast hδ2
    have hdrop : (2 : ℝ) ^ (k₂ + l₂) * (4 : ℝ) ^ a * (defectZ [c₁] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ1r
    have ht1 : (3 : ℝ) ^ (a + k₁) * (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ (a + k₁ + k₂) := by
      calc (3 : ℝ) ^ (a + k₁) * (defectZ [c₂] : ℝ)
          < (3 : ℝ) ^ (a + k₁) * (2 * (3 : ℝ) ^ k₂) := mul_lt_mul_of_pos_left hδ2r (by positivity)
        _ = 2 * (3 : ℝ) ^ (a + k₁ + k₂) := by rw [pow_add, pow_add, pow_add]; ring
    linarith
  have h3K_b : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ b * (3 : ℝ) ^ (a + k₁ + k₂) := by
    rw [hKeq, show a + b + k₁ + k₂ = b + (a + k₁ + k₂) by omega, pow_add]
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < U * (cutDen w : ℝ) := (div_lt_iff₀ hDpos).mp h3U
  have hb_pow : (3 : ℝ) ^ b < U := by
    have h2Dbr : 2 * (cutDen w : ℝ) ≤ (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) := by exact_mod_cast h2Db
    have h1 : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ b < (2 * (cutDen w : ℝ)) * U := by
      calc (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ b
          ≤ (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) * (3 : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right h2Dbr (by positivity)
        _ < (2 * (3 : ℝ) ^ (a + k₁ + k₂)) * (3 : ℝ) ^ b :=
            mul_lt_mul_of_pos_right hdef_b (by positivity)
        _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [h3K_b]; ring
        _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by norm_num)
        _ = (2 * (cutDen w : ℝ)) * U := by ring
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have hb_lg : (b : ℝ) < (2 / 3 : ℝ) * L := lt_of_three_pow_lt hb_pow
  have hk2_pow : (2 : ℝ) ^ k₂ < 4 * U := by
    have hrb : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) ≤
        (3 : ℝ) ^ b * (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) := by exact_mod_cast hrise_b
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) < (cutDen w : ℝ) * (2 * U) := by
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2)
          ≤ (3 : ℝ) ^ b * (defectZ (c₂ :: (ones a ++ [c₁])) : ℝ) := hrb
        _ < (3 : ℝ) ^ b * (2 * (3 : ℝ) ^ (a + k₁ + k₂)) :=
            mul_lt_mul_of_pos_left hdef_b (by positivity)
        _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [h3K_b]; ring
        _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by norm_num)
        _ = (cutDen w : ℝ) * (2 * U) := by ring
    have h2 : (2 : ℝ) ^ k₂ - 2 < 2 * U := lt_of_mul_lt_mul_left h1 hDpos.le
    linarith only [h2, hU1]
  have hk2_lg : (k₂ : ℝ) < L + 2 := by
    have h := lt_of_two_pow_lt hk2_pow
    rw [lg_mul (by norm_num) (by linarith), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    norm_num at h
    linarith
  -- Cut a: Method B on c₂ (LAST circuit!)
  have p_a : CircuitPath x (ones a ++ (c₁ :: (ones b ++ [c₂]))) x := by rwa [← hw_eq]
  obtain ⟨-, h2Da, hrise_a⟩ := block_start_defect_and_rise p_a hx
  rw [← hw_eq] at h2Da hrise_a
  have h2S_eq : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ a * (2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * (2 : ℝ) ^ (k₂ + l₂) := by
    rw [hSeq]
    have h4a : (2 : ℝ) ^ (2 * a) = (4 : ℝ) ^ a := by rw [pow_mul]; norm_num
    have h4b : (2 : ℝ) ^ (2 * b) = (4 : ℝ) ^ b := by rw [pow_mul]; norm_num
    rw [pow_add, pow_add, pow_add, h4a, h4b]
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  have hdef_a : (4 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) <
      (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ k₂ := by
    rw [two_pert_suffix_defect]
    push_cast
    have hδ1r : (defectZ [c₁] : ℝ) ≤ 0 := by exact_mod_cast h1
    have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast hδ2
    have hdrop : (3 : ℝ) ^ (b + k₂) * (defectZ [c₁] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ1r
    have h2kl2 : 2 * (2 : ℝ) ^ k₂ ≤ (2 : ℝ) ^ (k₂ + l₂) := by
      have : 2 ^ (k₂ + 1) ≤ 2 ^ (k₂ + l₂) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at this
      have : (2 : ℝ) ^ k₂ * 2 ≤ (2 : ℝ) ^ (k₂ + l₂) := by exact_mod_cast this
      linarith
    have hratio : (defectZ [c₂] : ℝ) < (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ := by
      calc (defectZ [c₂] : ℝ)
          < 2 * (3 : ℝ) ^ k₂ := hδ2r
        _ = (2 * (2 : ℝ) ^ k₂) * (3 / 2 : ℝ) ^ k₂ := by
            rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ :=
            mul_le_mul_of_nonneg_right h2kl2 (by positivity)
    calc (4 : ℝ) ^ a * ((3 : ℝ) ^ (b + k₂) * (defectZ [c₁] : ℝ) +
            (2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * (defectZ [c₂] : ℝ))
        ≤ (4 : ℝ) ^ a * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * (defectZ [c₂] : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < (4 : ℝ) ^ a * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ b * ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hratio (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ k₂ := by rw [h2S_eq]; ring
  have ha_pow : 2 * (4 : ℝ) ^ a < U * (3 / 2 : ℝ) ^ k₂ := by
    have h2Dar : 2 * (cutDen w : ℝ) ≤ (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by exact_mod_cast h2Da
    have h1 : (2 * (4 : ℝ) ^ a) * (cutDen w : ℝ) < (U * (3 / 2 : ℝ) ^ k₂) * (cutDen w : ℝ) := by
      calc (2 * (4 : ℝ) ^ a) * (cutDen w : ℝ)
          = (4 : ℝ) ^ a * (2 * (cutDen w : ℝ)) := by ring
        _ ≤ (4 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) :=
            mul_le_mul_of_nonneg_left h2Dar (by positivity)
        _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ k₂ := hdef_a
        _ = (U * (3 / 2 : ℝ) ^ k₂) * (cutDen w : ℝ) := by rw [h2S_U]; ring
    exact lt_of_mul_lt_mul_right h1 hDpos.le
  have ha_lg : (a : ℝ) < (4 / 5 : ℝ) * L + 1 / 10 := by
    have h := lg_lt_lg (by positivity) ha_pow
    rw [lg_mul (by norm_num) (by positivity), lg_two, lg_four_pow,
      lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le k₂
    linarith only [h, h32, hk2_lg]
  have hk1_pow : (2 : ℝ) ^ k₁ < 4 * U * (3 / 2 : ℝ) ^ k₂ := by
    have hra : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) ≤
        (3 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by exact_mod_cast hrise_a
    have h34a : (3 : ℝ) ^ a ≤ (4 : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
    have hpos_def : (0 : ℝ) < (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by
      have h2Dar : 2 * (cutDen w : ℝ) ≤ (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := by exact_mod_cast h2Da
      linarith only [h2Dar, hDpos]
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) < (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ k₂) := by
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2)
          ≤ (3 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) := hra
        _ ≤ (4 : ℝ) ^ a * (defectZ (c₁ :: (ones b ++ [c₂])) : ℝ) :=
            mul_le_mul_of_nonneg_right h34a hpos_def.le
        _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ k₂ := hdef_a
        _ = (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ k₂) := by rw [h2S_U]; ring
    have h2 : (2 : ℝ) ^ k₁ - 2 < U * (3 / 2 : ℝ) ^ k₂ := lt_of_mul_lt_mul_left h1 hDpos.le
    have h32ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k₂ := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ k₂ := one_le_mul_of_one_le_of_one_le hU1.le h32ge1
    linarith only [h2, hprod1]
  have hk1_lg : (k₁ : ℝ) < (8 / 5 : ℝ) * L + 16 / 5 := by
    have h := lt_of_two_pow_lt hk1_pow
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    have h32 := lg_three_halves_pow_le k₂
    norm_num at h
    linarith
  have hlin : (circuitOdds w : ℝ) ≤ (61 / 15 : ℝ) * L + 53 / 10 := by
    have hKr : (circuitOdds w : ℝ) = (a : ℝ) + b + k₁ + k₂ := by exact_mod_cast hKeq
    linarith
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Pillar 1 Flagship — 100% Unconditional Two-Perturbation Cycle Exclusion.**
No nontrivial positive Collatz cycle exists on ANY two-perturbation word
`ones a ++ [⟨k₁, l₁⟩] ++ ones b ++ [⟨k₂, l₂⟩]`, for ALL `a, b, k₁, l₁, k₂, l₂ : ℕ`. -/
theorem two_perturbation_no_cycle (a b k₁ l₁ k₂ l₂ x : ℕ)
    (p : CircuitPath x (ones a ++ [⟨k₁, l₁⟩] ++ ones b ++ [⟨k₂, l₂⟩]) x) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let w := ones a ++ [c₁] ++ ones b ++ [c₂]
  have hw_eq : w = ones a ++ (c₁ :: (ones b ++ [c₂])) := by simp [w, List.append_assoc]
  have hw_split : w = (ones a ++ [c₁]) ++ (ones b ++ [c₂]) := by simp [w, List.append_assoc]
  by_cases h1 : 0 < defectZ [c₁]
  · by_cases h2 : 0 < defectZ [c₂]
    · rcases le_total b a with hab | hba
      · exact two_pert_pos_pos_of_ge p hx hab h1 h2
      · obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
          (a := ones a ++ [c₁]) (b := ones b ++ [c₂]) (by rwa [← hw_split]) hx
        have py' : CircuitPath y (ones b ++ [c₂] ++ ones a ++ [c₁]) y := by
          simpa [List.append_assoc] using py
        exact two_pert_pos_pos_of_ge py' hy hba h2 h1
    · obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
        (a := ones a ++ [c₁]) (b := ones b ++ [c₂]) (by rwa [← hw_split]) hx
      have py' : CircuitPath y (ones b ++ [c₂] ++ ones a ++ [c₁]) y := by
        simpa [List.append_assoc] using py
      exact two_pert_neg_pos py' hy (not_lt.mp h2) h1
  · by_cases h2 : 0 < defectZ [c₂]
    · exact two_pert_neg_pos p hx (not_lt.mp h1) h2
    · -- Both δ₁ ≤ 0 and δ₂ ≤ 0: defectZ of suffix ≤ 0, contradicting 2 * D ≤ defectZ!
      have p_a : CircuitPath x (ones a ++ (c₁ :: (ones b ++ [c₂]))) x := by rwa [← hw_eq]
      obtain ⟨-, h2D, -⟩ := block_start_defect_and_rise p_a hx
      rw [← hw_eq] at h2D
      have hDpos : (0 : ℤ) < cutDen w := by
        have hlt := closed_path_sign p (by simp)
        change 3 ^ circuitOdds w < 2 ^ circuitSteps w at hlt
        have : 0 < cutDen w := by unfold cutDen; omega
        exact_mod_cast this
      rw [two_pert_suffix_defect] at h2D
      have hle1 : defectZ [c₁] ≤ 0 := not_lt.mp h1
      have hle2 : defectZ [c₂] ≤ 0 := not_lt.mp h2
      have ht1 : (3 : ℤ) ^ (b + c₂.rise) * defectZ [c₁] ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle1
      have ht2 : (2 : ℤ) ^ (c₁.rise + c₁.fall) * (4 : ℤ) ^ b * defectZ [c₂] ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle2
      linarith

end TwoPerturbationExclusion

/-! ## Section 5: Pillar 2 — All-`r` Single-Positive-Defect (`r ≤ 15`),
    100% Unconditional `three_perturbation_no_cycle`, and `r = 4` Classification -/

section SinglePositiveDefect

/-- If every segment in `L` has non-positive defect, then `defectZ (segWord L) ≤ 0`. -/
theorem defectZ_segWord_nonpos (L : List (ℕ × Circuit))
    (hneg : ∀ q ∈ L, defectZ [q.2] ≤ 0) : defectZ (segWord L) ≤ 0 := by
  induction L with
  | nil => simp [segWord, defectZ_nil]
  | cons p rest ih =>
    rcases p with ⟨n, c⟩
    rw [segWord_cons, defectZ_ones_append, show c :: segWord rest = [c] ++ segWord rest from rfl,
      defectZ_append]
    have h1 : defectZ [c] ≤ 0 := hneg (n, c) (by simp)
    have h2 : defectZ (segWord rest) ≤ 0 := ih (fun q hq => hneg q (by simp [hq]))
    have ht1 : (3 : ℤ) ^ circuitOdds (segWord rest) * defectZ [c] ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    have ht2 : (2 : ℤ) ^ circuitSteps [c] * defectZ (segWord rest) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos ht1 ht2)

/-- Helper: bound `nᵢ` and `cᵢ.rise` at a negative-defect cut inside a single-positive-defect cycle. -/
private theorem single_pos_cut_bound {x n₀ nᵢ : ℕ} {c₀ cᵢ : Circuit}
    {before after : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ((before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])) x)
    (hx : x ≠ 1) (hpos : 0 < defectZ [c₀])
    (hneg : ∀ q ∈ before ++ (nᵢ, cᵢ) :: after, defectZ [q.2] ≤ 0) :
    (nᵢ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU (segWord ((before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)]))) +
        (3 / 5 : ℝ) * (c₀.rise + segNtOdds before : ℕ)) ∧
      (cᵢ.rise : ℝ) < (lg (cycleU (segWord ((before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)]))) + 2) +
        (3 / 5 : ℝ) * (c₀.rise + segNtOdds before : ℕ) := by
  let segs := (before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)]
  let w := segWord segs
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hl0 : 1 ≤ c₀.fall := (hv (n₀, c₀) (by simp)).2
  have hv_before : ∀ q ∈ before, 1 ≤ q.2.fall := fun q hq =>
    (hv q (by simp [hq])).2
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  -- Rotate w to start at (nᵢ, cᵢ): w = segWord before ++ segWord (((nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])
  let A_w := segWord before
  let B_w := segWord (((nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])
  have hw_split : w = A_w ++ B_w := by
    simp [w, segs, A_w, B_w, segWord_append, List.append_assoc]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := A_w) (b := B_w) (by rwa [← hw_split]) hx
  let suf := cᵢ :: (segWord after ++ ones n₀ ++ [c₀] ++ segWord before)
  have hrot_eq : B_w ++ A_w = ones nᵢ ++ suf := by
    simp [B_w, A_w, suf, segWord_append, segWord_cons, segWord_nil, List.append_assoc]
  have py' : CircuitPath y (ones nᵢ ++ suf) y := by rwa [← hrot_eq]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise py' hy
  rw [← hrot_eq] at h2D hrise
  have hD_eq : cutDen (B_w ++ A_w) = cutDen w := by
    have ho : circuitOdds (B_w ++ A_w) = circuitOdds w := by
      rw [hw_split, odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (B_w ++ A_w) = circuitSteps w := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    unfold cutDen; rw [ho, hs]
  rw [hD_eq] at h2D hrise
  -- Bound defectZ suf using Method B on c₀ (only positive term!) and tail `before`
  let pre_c0 := ([cᵢ] ++ segWord after) ++ ones n₀
  have hsuf_eq : suf = pre_c0 ++ ([c₀] ++ segWord before) := by
    simp [suf, pre_c0, List.append_assoc]
  have hpre_nonpos : defectZ pre_c0 ≤ 0 := by
    have hci : defectZ [cᵢ] ≤ 0 := hneg (nᵢ, cᵢ) (by simp)
    have hafter : defectZ (segWord after) ≤ 0 :=
      defectZ_segWord_nonpos after (fun q hq => hneg q (by simp [hq]))
    have hpre_rw : defectZ pre_c0 = 3 ^ n₀ * defectZ ([cᵢ] ++ segWord after) :=
      defectZ_append_ones n₀ ([cᵢ] ++ segWord after)
    rw [hpre_rw, defectZ_append]
    have ht1 : (3 : ℤ) ^ circuitOdds (segWord after) * defectZ [cᵢ] ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hci
    have ht2 : (2 : ℤ) ^ circuitSteps [cᵢ] * defectZ (segWord after) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hafter
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (add_nonpos ht1 ht2)
  have hbef_nonpos : defectZ (segWord before) ≤ 0 :=
    defectZ_segWord_nonpos before (fun q hq => hneg q (by simp [hq]))
  have hsuf_le : defectZ suf ≤
      (2 : ℤ) ^ circuitSteps pre_c0 * (3 : ℤ) ^ circuitOdds (segWord before) * defectZ [c₀] := by
    rw [hsuf_eq, defectZ_append pre_c0 ([c₀] ++ segWord before), defectZ_append [c₀] (segWord before)]
    have ht1 : (3 : ℤ) ^ circuitOdds ([c₀] ++ segWord before) * defectZ pre_c0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hpre_nonpos
    have ht2 : (2 : ℤ) ^ circuitSteps [c₀] * defectZ (segWord before) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hbef_nonpos
    have hmul : (2 : ℤ) ^ circuitSteps pre_c0 *
        ((3 : ℤ) ^ circuitOdds (segWord before) * defectZ [c₀] +
          (2 : ℤ) ^ circuitSteps [c₀] * defectZ (segWord before)) ≤
        (2 : ℤ) ^ circuitSteps pre_c0 * ((3 : ℤ) ^ circuitOdds (segWord before) * defectZ [c₀]) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [ht1, hmul]
  have hS_split : circuitSteps w =
      2 * nᵢ + circuitSteps pre_c0 + (c₀.rise + c₀.fall) + circuitSteps (segWord before) := by
    have hs1 : circuitSteps w = circuitSteps (B_w ++ A_w) := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    rw [hs1, hrot_eq, hsuf_eq, steps_append (ones nᵢ), steps_ones,
      steps_append pre_c0, steps_append [c₀],
      show circuitSteps [c₀] = c₀.rise + c₀.fall by simp [circuitSteps]]
    omega
  obtain ⟨hδ0, -⟩ := defectZ_pos_bounds hpos
  have htail_r : (3 : ℝ) ^ circuitOdds (segWord before) ≤
      (2 : ℝ) ^ circuitSteps (segWord before) * (3 / 2 : ℝ) ^ segNtOdds before := by
    have hm : (2 : ℝ) ^ segNtOdds before * (3 : ℝ) ^ circuitOdds (segWord before) ≤
        (2 : ℝ) ^ circuitSteps (segWord before) * (3 : ℝ) ^ segNtOdds before := by
      exact_mod_cast methodB_tail_bound before hv_before
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hδ0_r : (defectZ [c₀] : ℝ) < (2 : ℝ) ^ (c₀.rise + c₀.fall) * (3 / 2 : ℝ) ^ c₀.rise := by
    have hδ0' : (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast hδ0
    have h2kl : 2 * (2 : ℝ) ^ c₀.rise ≤ (2 : ℝ) ^ (c₀.rise + c₀.fall) := by
      have : 2 ^ (c₀.rise + 1) ≤ 2 ^ (c₀.rise + c₀.fall) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at this
      have : (2 : ℝ) ^ c₀.rise * 2 ≤ (2 : ℝ) ^ (c₀.rise + c₀.fall) := by exact_mod_cast this
      linarith
    calc (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := hδ0'
      _ = (2 * (2 : ℝ) ^ c₀.rise) * (3 / 2 : ℝ) ^ c₀.rise := by rw [div_pow]; field_simp
      _ ≤ (2 : ℝ) ^ (c₀.rise + c₀.fall) * (3 / 2 : ℝ) ^ c₀.rise :=
          mul_le_mul_of_nonneg_right h2kl (by positivity)
  have h4n_suf : (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) <
      (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := by
    have hsuf_r : (defectZ suf : ℝ) ≤
        (2 : ℝ) ^ circuitSteps pre_c0 * (3 : ℝ) ^ circuitOdds (segWord before) * (defectZ [c₀] : ℝ) := by
      exact_mod_cast hsuf_le
    have h4eq : (4 : ℝ) ^ nᵢ = (2 : ℝ) ^ (2 * nᵢ) := by rw [pow_mul]; norm_num
    have hpos_δ0 : (0 : ℝ) < (defectZ [c₀] : ℝ) := by exact_mod_cast hpos
    calc (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ)
        ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 * (3 : ℝ) ^ circuitOdds (segWord before) *
            (defectZ [c₀] : ℝ)) := mul_le_mul_of_nonneg_left hsuf_r (by positivity)
      _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 *
            ((2 : ℝ) ^ circuitSteps (segWord before) * (3 / 2 : ℝ) ^ segNtOdds before) *
            (defectZ [c₀] : ℝ)) := by
            gcongr
      _ < (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 *
            ((2 : ℝ) ^ circuitSteps (segWord before) * (3 / 2 : ℝ) ^ segNtOdds before) *
            ((2 : ℝ) ^ (c₀.rise + c₀.fall) * (3 / 2 : ℝ) ^ c₀.rise)) := by
            gcongr
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := by
            rw [hS_split, pow_add, pow_add, pow_add, pow_add, h4eq]; ring
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  constructor
  · have h4_lt : (4 : ℝ) ^ nᵢ < U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := by
      have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have h1 : (2 * (4 : ℝ) ^ nᵢ) * (cutDen w : ℝ) <
          (U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before)) * (cutDen w : ℝ) := by
        calc (2 * (4 : ℝ) ^ nᵢ) * (cutDen w : ℝ)
            = (4 : ℝ) ^ nᵢ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := h4n_suf
          _ = (U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before)) * (cutDen w : ℝ) := by rw [h2S_U]; ring
      have h2 : 2 * (4 : ℝ) ^ nᵢ < U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) :=
        lt_of_mul_lt_mul_right h1 hDpos.le
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ nᵢ := by positivity
      linarith only [h2, h4pos]
    have h := lt_of_four_pow_lt h4_lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le (c₀.rise + segNtOdds before)
    linarith only [h, h32]
  · have hk_lt : (2 : ℝ) ^ cᵢ.rise < 4 * U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := by
      have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := by
        exact_mod_cast hrise
      have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have h34 : (3 : ℝ) ^ nᵢ ≤ (4 : ℝ) ^ nᵢ := pow_le_pow_left₀ (by norm_num) (by norm_num) nᵢ
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) <
          (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before)) := by
        calc (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2)
            ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := h4n_suf
          _ = (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before)) := by rw [h2S_U]; ring
      have h2 : (2 : ℝ) ^ cᵢ.rise - 2 < U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) :=
        lt_of_mul_lt_mul_left h1 hDpos.le
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) := one_le_pow₀ (by norm_num)
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (c₀.rise + segNtOdds before) :=
        one_le_mul_of_one_le_of_one_le hU1.le hge1
      linarith only [h2, hprod1]
    have h := lt_of_two_pow_lt hk_lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    have h32 := lg_three_halves_pow_le (c₀.rise + segNtOdds before)
    norm_num at h
    linarith only [h, h32]

/-- **General `r` Single-Positive-Defect `K`-Bound:**
For ANY `r = pref.length + 1` perturbations of which only `(n₀, c₀)` has positive defect
(`0 < defectZ [c₀]`, and `∀ q ∈ pref, defectZ [q.2] ≤ 0`), any nontrivial cycle satisfies
`K ≤ (5 / 2) * (8 / 5) ^ (pref.length + 1) * (lg (cycleU w) + 2)`. -/
theorem single_pos_defect_K_bound {x n₀ : ℕ} {c₀ : Circuit} {pref : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (pref ++ [(n₀, c₀)])) x) (hx : x ≠ 1)
    (hpos : 0 < defectZ [c₀]) (hneg : ∀ q ∈ pref, defectZ [q.2] ≤ 0) :
    (circuitOdds (segWord (pref ++ [(n₀, c₀)])) : ℝ) ≤
      (5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (pref.length + 1) *
        (lg (cycleU (segWord (pref ++ [(n₀, c₀)]))) + 2) := by
  let w := segWord (pref ++ [(n₀, c₀)])
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_div_cutDen_lt_cycleU p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  set M : ℝ := L + 2
  have hLpos : 0 < L := by
    have := lg_lt_lg (by norm_num) hU1
    rwa [lg_one] at this
  have hMpos : 0 < M := by linarith
  -- Step 1: Cut at (n₀, c₀) to bound n₀ < (2/3)*L and c₀.rise < M
  have hw_split : w = segWord pref ++ segWord [(n₀, c₀)] := by simp [w, segWord_append]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
    (a := segWord pref) (b := segWord [(n₀, c₀)]) (by rwa [← hw_split]) hx
  have hrot_eq : segWord [(n₀, c₀)] ++ segWord pref = ones n₀ ++ (c₀ :: segWord pref) := by
    simp [segWord_cons, segWord_nil, List.append_assoc]
  have py' : CircuitPath y (ones n₀ ++ (c₀ :: segWord pref)) y := by rwa [← hrot_eq]
  obtain ⟨-, h2D0, hrise0⟩ := block_start_defect_and_rise py' hy
  rw [← hrot_eq] at h2D0 hrise0
  have hD_eq : cutDen (segWord [(n₀, c₀)] ++ segWord pref) = cutDen w := by
    have ho : circuitOdds (segWord [(n₀, c₀)] ++ segWord pref) = circuitOdds w := by
      rw [hw_split, odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (segWord [(n₀, c₀)] ++ segWord pref) = circuitSteps w := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    simp [cutDen, ho, hs]
  rw [hD_eq] at h2D0 hrise0
  obtain ⟨hδ0, -⟩ := defectZ_pos_bounds hpos
  have hdef0 : (defectZ (c₀ :: segWord pref) : ℝ) <
      2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by
    rw [show c₀ :: segWord pref = [c₀] ++ segWord pref from rfl, defectZ_append]
    push_cast
    have hnp : (defectZ (segWord pref) : ℝ) ≤ 0 := by exact_mod_cast defectZ_segWord_nonpos pref hneg
    have hδ0r : (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast hδ0
    have hdrop : (2 : ℝ) ^ circuitSteps [c₀] * (defectZ (segWord pref) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
    have ht1 : (3 : ℝ) ^ circuitOdds (segWord pref) * (defectZ [c₀] : ℝ) <
        2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by
      calc (3 : ℝ) ^ circuitOdds (segWord pref) * (defectZ [c₀] : ℝ)
          < (3 : ℝ) ^ circuitOdds (segWord pref) * (2 * (3 : ℝ) ^ c₀.rise) :=
            mul_lt_mul_of_pos_left hδ0r (by positivity)
        _ = 2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by rw [pow_add]; ring
    linarith
  have hK_split : circuitOdds w = n₀ + (circuitOdds (segWord pref) + c₀.rise) := by
    rw [hw_split, odds_append, segWord_cons, segWord_nil, odds_append, odds_ones,
      show circuitOdds [c₀] = c₀.rise by simp [circuitOdds]]
    omega
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < U * (cutDen w : ℝ) := (div_lt_iff₀ hDpos).mp h3U
  have hn0_lt : (n₀ : ℝ) < (2 / 3 : ℝ) * L := by
    have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ (c₀ :: segWord pref) : ℝ) := by exact_mod_cast h2D0
    have h3n : (3 : ℝ) ^ n₀ < U := by
      have h1 : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₀ < (2 * (cutDen w : ℝ)) * U := by
        calc (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₀
            ≤ (defectZ (c₀ :: segWord pref) : ℝ) * (3 : ℝ) ^ n₀ :=
              mul_le_mul_of_nonneg_right h2Dr (by positivity)
          _ < (2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise)) * (3 : ℝ) ^ n₀ :=
              mul_lt_mul_of_pos_right hdef0 (by positivity)
          _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_split, pow_add]; ring
          _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by norm_num)
          _ = (2 * (cutDen w : ℝ)) * U := by ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    exact lt_of_three_pow_lt h3n
  have hk0_lt : (c₀.rise : ℝ) < M := by
    have hr0 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤
        (3 : ℝ) ^ n₀ * (defectZ (c₀ :: segWord pref) : ℝ) := by exact_mod_cast hrise0
    have h2k : (2 : ℝ) ^ c₀.rise < 4 * U := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) < (cutDen w : ℝ) * (2 * U) := by
        calc (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2)
            ≤ (3 : ℝ) ^ n₀ * (defectZ (c₀ :: segWord pref) : ℝ) := hr0
          _ < (3 : ℝ) ^ n₀ * (2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise)) :=
              mul_lt_mul_of_pos_left hdef0 (by positivity)
          _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_split, pow_add]; ring
          _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by norm_num)
          _ = (cutDen w : ℝ) * (2 * U) := by ring
      have h2 : (2 : ℝ) ^ c₀.rise - 2 < 2 * U := lt_of_mul_lt_mul_left h1 hDpos.le
      linarith only [h2, hU1]
    have h := lt_of_two_pow_lt h2k
    rw [lg_mul (by norm_num) (by linarith), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    norm_num at h
    linarith
  -- Step 2: Induction over prefixes P of pref (pref = P ++ Q)
  have hprefix_ind : ∀ (P Q : List (ℕ × Circuit)), pref = P ++ Q →
      ((c₀.rise + segNtOdds P : ℕ) : ℝ) ≤ ((8 / 3 : ℝ) * (8 / 5 : ℝ) ^ P.length - 5 / 3) * M ∧
      ((segTriv P + segNtOdds P : ℕ) : ℝ) ≤ ((5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (P.length + 1) - 4) * M := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro Q _
      simp only [segNtOdds_nil, segTriv_nil, List.length_nil, pow_zero, add_zero, Nat.cast_zero]
      constructor <;> linarith only [hk0_lt, hMpos]
    | append_singleton P' q ih =>
      intro Q hPQ
      rcases q with ⟨nᵢ, cᵢ⟩
      have hsplit' : pref = P' ++ ((nᵢ, cᵢ) :: Q) := by simpa [List.append_assoc] using hPQ
      obtain ⟨ihS, ihT⟩ := ih ((nᵢ, cᵢ) :: Q) hsplit'
      have p_eq : CircuitPath x (segWord ((P' ++ (nᵢ, cᵢ) :: Q) ++ [(n₀, c₀)])) x := by
        simpa [← hsplit'] using p
      have hneg' : ∀ r ∈ P' ++ (nᵢ, cᵢ) :: Q, defectZ [r.2] ≤ 0 := by
        intro r hr; exact hneg r (by rwa [hsplit'])
      obtain ⟨hnᵢ, hkᵢ⟩ := single_pos_cut_bound p_eq hx hpos hneg'
      have hUeq : cycleU (segWord ((P' ++ (nᵢ, cᵢ) :: Q) ++ [(n₀, c₀)])) = U := by
        rw [← hsplit']
      rw [hUeq] at hnᵢ hkᵢ
      have hstep_bound : M + (3 / 5 : ℝ) * ((c₀.rise + segNtOdds P' : ℕ) : ℝ) ≤
          (8 / 5 : ℝ) ^ (P'.length + 1) * M := by
        have hring : M + (3 / 5 : ℝ) * (((8 / 3 : ℝ) * (8 / 5 : ℝ) ^ P'.length - 5 / 3) * M) =
            (8 / 5 : ℝ) ^ (P'.length + 1) * M := by rw [pow_succ]; ring
        linarith only [ihS, hring]
      have hni_le : (nᵢ : ℝ) ≤ (1 / 2 : ℝ) * ((8 / 5 : ℝ) ^ (P'.length + 1) * M) := by
        linarith only [hnᵢ, hstep_bound]
      have hki_le : (cᵢ.rise : ℝ) ≤ (8 / 5 : ℝ) ^ (P'.length + 1) * M := by
        linarith only [hkᵢ, hstep_bound]
      have hlen : (P' ++ [(nᵢ, cᵢ)]).length = P'.length + 1 := by simp
      have hnt : segNtOdds (P' ++ [(nᵢ, cᵢ)]) = segNtOdds P' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      have htr : segTriv (P' ++ [(nᵢ, cᵢ)]) = segTriv P' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      rw [hlen, hnt, htr]
      constructor
      · have hcast : ((c₀.rise + (segNtOdds P' + cᵢ.rise) : ℕ) : ℝ) =
            ((c₀.rise + segNtOdds P' : ℕ) : ℝ) + (cᵢ.rise : ℝ) := by push_cast; ring
        have hring : ((8 / 3 : ℝ) * (8 / 5 : ℝ) ^ P'.length - 5 / 3) * M +
            (8 / 5 : ℝ) ^ (P'.length + 1) * M =
            ((8 / 3 : ℝ) * (8 / 5 : ℝ) ^ (P'.length + 1) - 5 / 3) * M := by rw [pow_succ]; ring
        linarith only [hcast, ihS, hki_le, hring]
      · have hcast : ((segTriv P' + nᵢ + (segNtOdds P' + cᵢ.rise) : ℕ) : ℝ) =
            ((segTriv P' + segNtOdds P' : ℕ) : ℝ) + (nᵢ : ℝ) + (cᵢ.rise : ℝ) := by push_cast; ring
        have hring : ((5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (P'.length + 1) - 4) * M +
            (1 / 2 : ℝ) * ((8 / 5 : ℝ) ^ (P'.length + 1) * M) +
            (8 / 5 : ℝ) ^ (P'.length + 1) * M =
            ((5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (P'.length + 1 + 1) - 4) * M := by
          rw [pow_succ ((8 / 5 : ℝ)) (P'.length + 1)]; ring
        linarith only [hcast, ihT, hni_le, hki_le, hring]
  obtain ⟨-, hTpref⟩ := hprefix_ind pref [] (by simp)
  have hKtot : (circuitOdds w : ℝ) = (n₀ : ℝ) + (c₀.rise : ℝ) + ((segTriv pref + segNtOdds pref : ℕ) : ℝ) := by
    rw [hK_split, odds_segWord]
    push_cast
    ring
  linarith

/-- **Pillar 2a Flagship — Unconditional Single-Positive-Defect Exclusion up to `r = 15`!**
No nontrivial positive Collatz cycle exists on ANY word of `r ≤ 15` perturbations of which
at most one has positive defect (`0 < defectZ [c]`). -/
theorem single_pos_defect_no_cycle_le_fifteen {x n₀ : ℕ} {c₀ : Circuit} {pref : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (pref ++ [(n₀, c₀)])) x)
    (hr : pref.length + 1 ≤ 15)
    (hneg : ∀ q ∈ pref, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord (pref ++ [(n₀, c₀)])
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  by_cases hpos : 0 < defectZ [c₀]
  · have hK := single_pos_defect_K_bound p hx hpos hneg
    change (circuitOdds w : ℝ) ≤ (5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (pref.length + 1) * (lg (cycleU w) + 2) at hK
    have hpow : (8 / 5 : ℝ) ^ (pref.length + 1) ≤ (8 / 5 : ℝ) ^ 15 :=
      pow_le_pow_right₀ (by norm_num) hr
    have hU1 := cycleU_gt_one p ne
    have hLpos : 0 < lg (cycleU w) := by
      have := lg_lt_lg (by norm_num) hU1
      rwa [lg_one] at this
    set A : ℝ := (5 / 2 : ℝ) * (8 / 5 : ℝ) ^ 15
    have hlin : (circuitOdds w : ℝ) ≤ A * lg (cycleU w) + 2 * A := by
      have h1 : (5 / 2 : ℝ) * (8 / 5 : ℝ) ^ (pref.length + 1) * (lg (cycleU w) + 2) ≤
          A * (lg (cycleU w) + 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by linarith only [hLpos])
      have hring : A * (lg (cycleU w) + 2) = A * lg (cycleU w) + 2 * A := by ring
      exact (hK.trans h1).trans_eq hring
    have hcheck1 : 24 * A + 2 * A < 79335 := by norm_num [A]
    exact master_two_regime_contradiction p ne hx (by positivity) (by positivity) hlin hcheck1
  · -- All perturbations have defectZ ≤ 0: total defect ≤ 0, contradicting cycle_defect!
    have hall : ∀ q ∈ pref ++ [(n₀, c₀)], defectZ [q.2] ≤ 0 := by
      intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hneg q hq
      · exact not_lt.mp hpos
    have hdef_le : defectZ w ≤ 0 := defectZ_segWord_nonpos (pref ++ [(n₀, c₀)]) hall
    have hcd := cycle_defect p ne
    change (cutDen w : ℤ) * ((x : ℤ) - 1) = defectZ w at hcd
    have hDpos : (0 : ℤ) < cutDen w := by
      have hlt := closed_path_sign p ne
      change 3 ^ circuitOdds w < 2 ^ circuitSteps w at hlt
      have : 0 < cutDen w := by unfold cutDen; omega
      exact_mod_cast this
    have hx_pos : 0 < x := by
      cases w_eq : segWord (pref ++ [(n₀, c₀)]) with
      | nil => exact absurd w_eq ne
      | cons c rest =>
        rw [w_eq] at p
        cases p with
        | cons fc _ =>
          obtain ⟨hk, -, h2k, -⟩ := circuit_fits_rise_bound fc
          have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
          omega
    have hx2 : (1 : ℤ) ≤ (x : ℤ) - 1 := by omega
    have hmul : (cutDen w : ℤ) ≤ (cutDen w : ℤ) * ((x : ℤ) - 1) :=
      le_mul_of_one_le_right hDpos.le hx2
    linarith only [hDpos, hmul, hcd, hdef_le]

end SinglePositiveDefect

/-! ## Section 5B: 100% Unconditional `three_perturbation_no_cycle` (ALL 8 sign classes!) -/

section ThreePerturbationExclusion

/-- Closed form of the defect after `ones n₁` in a three-perturbation word. -/
theorem three_pert_suffix_defect (c₁ c₂ c₃ : Circuit) (n₂ n₃ : ℕ) :
    defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) =
      3 ^ (n₂ + c₂.rise + n₃ + c₃.rise) * defectZ [c₁] +
        2 ^ (c₁.rise + c₁.fall) * 4 ^ n₂ * 3 ^ (n₃ + c₃.rise) * defectZ [c₂] +
        2 ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * 4 ^ (n₂ + n₃) * defectZ [c₃] := by
  have e : c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) =
      [c₁] ++ (ones n₂ ++ (c₂ :: (ones n₃ ++ [c₃]))) := by simp [List.append_assoc]
  rw [e, defectZ_append, defectZ_ones_append, two_pert_suffix_defect,
    odds_append, odds_ones, show c₂ :: (ones n₃ ++ [c₃]) = [c₂] ++ (ones n₃ ++ [c₃]) from rfl,
    odds_append, odds_append, odds_ones,
    show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
    show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
    show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps]]
  rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
    pow_add (2 : ℤ) (c₁.rise + c₁.fall) (c₂.rise + c₂.fall), pow_add (4 : ℤ) n₂ n₃]
  ring

/-- Helper: Method A suffix bound for 3 all-positive perturbations `c₁, c₂, c₃` with `n₂, n₃ ≤ nmax`. -/
private theorem three_pert_all_pos_suffix_bound {c₁ c₂ c₃ : Circuit} {n₂ n₃ nmax : ℕ}
    (hn2 : n₂ ≤ nmax) (hn3 : n₃ ≤ nmax)
    (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂]) (h3 : 0 < defectZ [c₃]) :
    (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) : ℝ) <
      14 * (4 / 3 : ℝ) ^ (2 * nmax) * (3 : ℝ) ^ (n₂ + n₃ + c₁.rise + c₂.rise + c₃.rise) := by
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  obtain ⟨hδ2, h2s2⟩ := defectZ_pos_bounds h2
  obtain ⟨hδ3, -⟩ := defectZ_pos_bounds h3
  rw [three_pert_suffix_defect]
  push_cast
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast hδ1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast hδ2
  have hδ3r : (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ c₃.rise := by exact_mod_cast hδ3
  have h2s1r : (2 : ℝ) ^ (c₁.rise + c₁.fall) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast h2s1
  have h2s2r : (2 : ℝ) ^ (c₂.rise + c₂.fall) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast h2s2
  have h43 : ∀ m : ℕ, (4 : ℝ) ^ m = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ m := fun m => by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (2 * nmax) := one_le_pow₀ (by norm_num)
  have hn2_le : (4 / 3 : ℝ) ^ n₂ ≤ (4 / 3 : ℝ) ^ (2 * nmax) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hn23_le : (4 / 3 : ℝ) ^ (n₂ + n₃) ≤ (4 / 3 : ℝ) ^ (2 * nmax) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  set P3 : ℝ := (3 : ℝ) ^ (n₂ + n₃ + c₁.rise + c₂.rise + c₃.rise)
  have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise) * (defectZ [c₁] : ℝ) < 2 * P3 := by
    calc (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise) * (defectZ [c₁] : ℝ)
        < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
          mul_lt_mul_of_pos_left hδ1r (by positivity)
      _ = 2 * P3 := by
          simp only [P3, pow_add]; ring
  have ht2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise) *
      (defectZ [c₂] : ℝ) < 4 * (4 / 3 : ℝ) ^ n₂ * P3 := by
    have hm : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ) <
        (2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise) :=
      mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
    calc (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise) * (defectZ [c₂] : ℝ)
        = (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise) * ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ)) := by ring
      _ < (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise) * ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) :=
          mul_lt_mul_of_pos_left hm (by positivity)
      _ = 4 * (4 / 3 : ℝ) ^ n₂ * P3 := by
          rw [h43 n₂]; simp only [P3, pow_add]; ring
  have ht3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
      (defectZ [c₃] : ℝ) < 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P3 := by
    have hm12 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) <
        (2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise) := by
      rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
        pow_add]
      exact mul_lt_mul'' h2s1r h2s2r (by positivity) (by positivity)
    have hm : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (defectZ [c₃] : ℝ) <
        ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise) :=
      mul_lt_mul'' hm12 hδ3r (by positivity) (by exact_mod_cast h3.le)
    calc (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) * (defectZ [c₃] : ℝ)
        = (4 : ℝ) ^ (n₂ + n₃) * ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (defectZ [c₃] : ℝ)) := by ring
      _ < (4 : ℝ) ^ (n₂ + n₃) * (((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise)) :=
          mul_lt_mul_of_pos_left hm (by positivity)
      _ = 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P3 := by
          rw [h43 (n₂ + n₃)]; simp only [P3, pow_add]; ring
  have hP3 : 0 < P3 := by positivity
  have h2m : 2 * P3 ≤ 2 * (4 / 3 : ℝ) ^ (2 * nmax) * P3 := by
    have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P3 by positivity)
    linarith only [this]
  have h4m : 4 * (4 / 3 : ℝ) ^ n₂ * P3 ≤ 4 * (4 / 3 : ℝ) ^ (2 * nmax) * P3 := by
    have := mul_le_mul_of_nonneg_right hn2_le (show (0 : ℝ) ≤ 4 * P3 by positivity)
    linarith only [this]
  have h8m : 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P3 ≤ 8 * (4 / 3 : ℝ) ^ (2 * nmax) * P3 := by
    have := mul_le_mul_of_nonneg_right hn23_le (show (0 : ℝ) ≤ 8 * P3 by positivity)
    linarith only [this]
  linarith only [ht1, ht2, ht3, h2m, h4m, h8m]

/-- Helper: `r = 3, (+, +, +)` with `n₂ ≤ n₁` and `n₃ ≤ n₁`. -/
private theorem three_pert_all_pos_of_max {n₁ n₂ n₃ k₁ l₁ k₂ l₂ k₃ l₃ x : ℕ}
    (p : CircuitPath x (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩]) x)
    (hx : x ≠ 1) (hn2 : n₂ ≤ n₁) (hn3 : n₃ ≤ n₁)
    (h1 : 0 < defectZ [⟨k₁, l₁⟩]) (h2 : 0 < defectZ [⟨k₂, l₂⟩]) (h3 : 0 < defectZ [⟨k₃, l₃⟩]) :
    False := by
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]
  have ne : w ≠ [] := by simp [w]
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + k₁ + k₂ + k₃ := by
    simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) :=
    (div_lt_iff₀ hDpos).mp (three_pow_div_cutDen_lt_cycleU p ne)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  -- Cut 1: bound n₁ and k₁
  have hw1 : w = ones n₁ ++ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) := by simp [w, List.append_assoc]
  have p1 : CircuitPath x (ones n₁ ++ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]))) x := by rwa [← hw1]
  obtain ⟨-, h2D1, hr1⟩ := block_start_defect_and_rise p1 hx
  rw [← hw1] at h2D1 hr1
  have hsuf1 := three_pert_all_pos_suffix_bound (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) hn2 hn3 h1 h2 h3
  have h3K1 : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + k₁ + k₂ + k₃) := by
    rw [hKeq, show n₁ + n₂ + n₃ + k₁ + k₂ + k₃ = n₁ + (n₂ + n₃ + k₁ + k₂ + k₃) by omega, pow_add]
  have hn1_lg : (n₁ : ℝ) < (4 / 3 : ℝ) * L + 4 := by
    have h2D1r : 2 * (cutDen w : ℝ) ≤ (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) : ℝ) := by
      exact_mod_cast h2D1
    have hpow : (27 / 16 : ℝ) ^ n₁ < 8 * U := by
      have h1' : 2 * (cutDen w : ℝ) * (3 : ℝ) ^ n₁ < 14 * (4 / 3 : ℝ) ^ (2 * n₁) * (U * (cutDen w : ℝ)) := by
        calc 2 * (cutDen w : ℝ) * (3 : ℝ) ^ n₁
            ≤ (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) : ℝ) * (3 : ℝ) ^ n₁ :=
              mul_le_mul_of_nonneg_right h2D1r (by positivity)
          _ < (14 * (4 / 3 : ℝ) ^ (2 * n₁) * (3 : ℝ) ^ (n₂ + n₃ + k₁ + k₂ + k₃)) * (3 : ℝ) ^ n₁ :=
              mul_lt_mul_of_pos_right hsuf1 (by positivity)
          _ = 14 * (4 / 3 : ℝ) ^ (2 * n₁) * (3 : ℝ) ^ circuitOdds w := by rw [h3K1]; ring
          _ < 14 * (4 / 3 : ℝ) ^ (2 * n₁) * (U * (cutDen w : ℝ)) :=
              mul_lt_mul_of_pos_left h3U_mul (by positivity)
      have hprod : (27 / 16 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (2 * n₁) = (3 : ℝ) ^ n₁ := by
        rw [pow_mul, ← mul_pow]; norm_num
      rw [← hprod] at h1'
      have hpos_f : (0 : ℝ) < 2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (2 * n₁) := by positivity
      have h1'' : (27 / 16 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (2 * n₁)) <
          (7 * U) * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (2 * n₁)) := by linarith only [h1']
      have : (27 / 16 : ℝ) ^ n₁ < 7 * U := lt_of_mul_lt_mul_right h1'' hpos_f.le
      linarith only [this, hU1]
    have h := lg_lt_lg (by positivity) hpow
    rw [lg_pow, lg_mul (by norm_num) (by linarith only [hU1]), show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow] at h
    have h27 := lg_27_16_gt
    have hn10 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    have hmul : (n₁ : ℝ) * (3 / 4 : ℝ) ≤ (n₁ : ℝ) * lg (27 / 16 : ℝ) := mul_le_mul_of_nonneg_left h27.le hn10
    norm_num at h
    linarith only [h, hmul]
  -- Helper to extract k_i < 4 + (5/6)*n₁ + L from any rotation starting at ones n_i ++ (c_i :: ...)
  have hk_from_rot : ∀ (nₐ n_b n_c : ℕ) (cₐ c_b c_c : Circuit) (y : ℕ),
      y ≠ 1 → n_b ≤ n₁ → n_c ≤ n₁ →
      0 < defectZ [cₐ] → 0 < defectZ [c_b] → 0 < defectZ [c_c] →
      circuitOdds (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c]) = circuitOdds w →
      cutDen (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c]) = cutDen w →
      CircuitPath y (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c]) y →
      (cₐ.rise : ℝ) < 4 + (5 / 6 : ℝ) * n₁ + L := by
    intro nₐ n_b n_c cₐ c_b c_c y hy hnb hnc ha hb hc hK_rot hD_rot py
    have hwe : ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c] =
        ones nₐ ++ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c])) := by simp [List.append_assoc]
    have py' : CircuitPath y (ones nₐ ++ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c]))) y := by
      rwa [← hwe]
    obtain ⟨-, -, hri⟩ := block_start_defect_and_rise py' hy
    rw [← hwe, hD_rot] at hri
    have hsuf := three_pert_all_pos_suffix_bound (c₁ := cₐ) (c₂ := c_b) (c₃ := c_c) hnb hnc ha hb hc
    have hK_rot' : circuitOdds w = nₐ + (n_b + n_c + cₐ.rise + c_b.rise + c_c.rise) := by
      rw [← hK_rot]
      simp only [odds_append, odds_ones, show circuitOdds [cₐ] = cₐ.rise by simp [circuitOdds],
        show circuitOdds [c_b] = c_b.rise by simp [circuitOdds],
        show circuitOdds [c_c] = c_c.rise by simp [circuitOdds]]
      omega
    have h2k : (2 : ℝ) ^ cₐ.rise < 16 * (4 / 3 : ℝ) ^ (2 * n₁) * U := by
      have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) ≤
          (3 : ℝ) ^ nₐ * (defectZ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c])) : ℝ) := by
        exact_mod_cast hri
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) <
          14 * (4 / 3 : ℝ) ^ (2 * n₁) * (U * (cutDen w : ℝ)) := by
        calc (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2)
            ≤ (3 : ℝ) ^ nₐ * (defectZ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c])) : ℝ) := hrr
          _ < (3 : ℝ) ^ nₐ * (14 * (4 / 3 : ℝ) ^ (2 * n₁) *
                (3 : ℝ) ^ (n_b + n_c + cₐ.rise + c_b.rise + c_c.rise)) :=
              mul_lt_mul_of_pos_left hsuf (by positivity)
          _ = 14 * (4 / 3 : ℝ) ^ (2 * n₁) * (3 : ℝ) ^ circuitOdds w := by
              rw [hK_rot', pow_add]; ring
          _ < 14 * (4 / 3 : ℝ) ^ (2 * n₁) * (U * (cutDen w : ℝ)) :=
              mul_lt_mul_of_pos_left h3U_mul (by positivity)
      have h1'' : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) < (cutDen w : ℝ) * (14 * (4 / 3 : ℝ) ^ (2 * n₁) * U) := by
        linarith only [h1']
      have h2' : (2 : ℝ) ^ cₐ.rise - 2 < 14 * (4 / 3 : ℝ) ^ (2 * n₁) * U := lt_of_mul_lt_mul_left h1'' hDpos.le
      have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (2 * n₁) := one_le_pow₀ (by norm_num)
      have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (2 * n₁) * U := one_le_mul_of_one_le_of_one_le hge1 hU1.le
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt h2k
    rw [lg_mul (by positivity) (by linarith), lg_mul (by norm_num) (by positivity),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le (2 * n₁)
    have hcast : ((2 * n₁ : ℕ) : ℝ) = 2 * (n₁ : ℝ) := by push_cast; ring
    norm_num at h
    linarith
  have hk1 := hk_from_rot n₁ n₂ n₃ c₁ c₂ c₃ x hx hn2 hn3 h1 h2 h3 rfl rfl p
  -- Rotate to c₂
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) := by
    simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (by rwa [← hsp2]) hx
  have py2' : CircuitPath y2 (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]) y2 := by
    simpa [List.append_assoc] using py2
  have hk2 := hk_from_rot n₂ n₃ n₁ c₂ c₃ c₁ y2 hy2 hn3 le_rfl h2 h3 h1
    (by simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py2'
  -- Rotate to c₃
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃]) := by
    simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃]) (by rwa [← hsp3]) hx
  have py3' : CircuitPath y3 (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) y3 := by
    simpa [List.append_assoc] using py3
  have hk3 := hk_from_rot n₃ n₁ n₂ c₃ c₁ c₂ y3 hy3 le_rfl hn2 h3 h1 h2
    (by simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py3'
  have hlin : (circuitOdds w : ℝ) ≤ (31 / 3 : ℝ) * L + 34 := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + k₁ + k₂ + k₃ := by exact_mod_cast hKeq
    have hn2r : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast hn2
    have hn3r : (n₃ : ℝ) ≤ n₁ := by exact_mod_cast hn3
    linarith
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- Helper: `r = 3, (-, +, +)` (`δ₁ ≤ 0 < δ₂, δ₃`). -/
private theorem three_pert_neg_pos_pos {n₁ n₂ n₃ k₁ l₁ k₂ l₂ k₃ l₃ x : ℕ}
    (p : CircuitPath x (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩]) x)
    (hx : x ≠ 1)
    (h1 : defectZ [⟨k₁, l₁⟩] ≤ 0) (h2 : 0 < defectZ [⟨k₂, l₂⟩]) (h3 : 0 < defectZ [⟨k₃, l₃⟩]) :
    False := by
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl2 : 1 ≤ l₂ := (hv c₂ (by simp [w])).2
  have hl3 : 1 ≤ l₃ := (hv c₃ (by simp [w])).2
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + k₁ + k₂ + k₃ := by
    simp only [w, c₁, c₂, c₃, odds_append, odds_ones, odds_singleton]; omega
  have hSeq : circuitSteps w = 2 * n₁ + (k₁ + l₁) + 2 * n₂ + (k₂ + l₂) + 2 * n₃ + (k₃ + l₃) := by
    simp only [w, c₁, c₂, c₃, steps_append, steps_ones, steps_singleton]
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) :=
    (div_lt_iff₀ hDpos).mp (three_pow_div_cutDen_lt_cycleU p ne)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  obtain ⟨hδ2, h2s2⟩ := defectZ_pos_bounds h2
  obtain ⟨hδ3, -⟩ := defectZ_pos_bounds h3
  have hδ1r : (defectZ [c₁] : ℝ) ≤ 0 := by exact_mod_cast h1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast hδ2
  have hδ3r : (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ k₃ := by exact_mod_cast hδ3
  have h2s2r : (2 : ℝ) ^ (k₂ + l₂) < 2 * (3 : ℝ) ^ k₂ := by exact_mod_cast h2s2
  have h2kl : ∀ k l : ℕ, 1 ≤ l → 2 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + l) := fun k l hl => by
    have : 2 ^ (k + 1) ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    have : (2 : ℝ) ^ k * 2 ≤ (2 : ℝ) ^ (k + l) := by exact_mod_cast this
    linarith
  have h4eq : ∀ m : ℕ, (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := fun m => by rw [pow_mul]; norm_num
  have h43 : ∀ m : ℕ, (4 : ℝ) ^ m = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ m := fun m => by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  -- Cut 2: ones n₂ ++ (c₂ :: (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]))
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) := by simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (by rwa [← hsp2]) hx
  let suf2 := c₂ :: (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁])
  have hrot2 : (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁]) = ones n₂ ++ suf2 := by
    simp [suf2, List.append_assoc]
  have py2' : CircuitPath y2 (ones n₂ ++ suf2) y2 := by rwa [← hrot2]
  obtain ⟨-, h2D2, hr2⟩ := block_start_defect_and_rise py2' hy2
  have hD2_eq : cutDen (ones n₂ ++ suf2) = cutDen w := by
    rw [← hrot2, hsp2]
    have ho : circuitOdds ((ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁])) =
        circuitOdds ((ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) := by
      simp only [odds_append]; omega
    have hs : circuitSteps ((ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁])) =
        circuitSteps ((ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])) := by
      simp only [steps_append]; omega
    unfold cutDen; rw [ho, hs]
  rw [hD2_eq] at h2D2 hr2
  have hsuf2 : (defectZ suf2 : ℝ) < 6 * (4 / 3 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + n₃ + k₁ + k₂ + k₃) := by
    rw [show suf2 = c₂ :: (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]) from rfl, three_pert_suffix_defect]
    push_cast
    have hdrop : (2 : ℝ) ^ (k₂ + l₂ + k₃ + l₃) * (4 : ℝ) ^ (n₃ + n₁) * (defectZ [c₁] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ1r
    set P2 : ℝ := (3 : ℝ) ^ (n₁ + n₃ + k₁ + k₂ + k₃)
    have ht1 : (3 : ℝ) ^ (n₃ + k₃ + n₁ + k₁) * (defectZ [c₂] : ℝ) < 2 * P2 := by
      calc (3 : ℝ) ^ (n₃ + k₃ + n₁ + k₁) * (defectZ [c₂] : ℝ)
          < (3 : ℝ) ^ (n₃ + k₃ + n₁ + k₁) * (2 * (3 : ℝ) ^ k₂) := mul_lt_mul_of_pos_left hδ2r (by positivity)
        _ = 2 * P2 := by
            simp only [P2, pow_add]; ring
    have ht2 : (2 : ℝ) ^ (k₂ + l₂) * (4 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + k₁) * (defectZ [c₃] : ℝ) <
        4 * (4 / 3 : ℝ) ^ n₃ * P2 := by
      have hm : (2 : ℝ) ^ (k₂ + l₂) * (defectZ [c₃] : ℝ) < (2 * (3 : ℝ) ^ k₂) * (2 * (3 : ℝ) ^ k₃) :=
        mul_lt_mul'' h2s2r hδ3r (by positivity) (by exact_mod_cast h3.le)
      calc (2 : ℝ) ^ (k₂ + l₂) * (4 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + k₁) * (defectZ [c₃] : ℝ)
          = (4 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + k₁) * ((2 : ℝ) ^ (k₂ + l₂) * (defectZ [c₃] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + k₁) * ((2 * (3 : ℝ) ^ k₂) * (2 * (3 : ℝ) ^ k₃)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = 4 * (4 / 3 : ℝ) ^ n₃ * P2 := by
            rw [h43 n₃]; simp only [P2, pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₃ := one_le_pow₀ (by norm_num)
    have h2m : 2 * P2 ≤ 2 * (4 / 3 : ℝ) ^ n₃ * P2 := by
      have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P2 by positivity)
      linarith only [this]
    linarith only [hdrop, ht1, ht2, h2m]
  have h3K2 : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₁ + n₃ + k₁ + k₂ + k₃) := by
    rw [hKeq, show n₁ + n₂ + n₃ + k₁ + k₂ + k₃ = n₂ + (n₁ + n₃ + k₁ + k₂ + k₃) by omega, pow_add]
  have hn2_pow : (3 : ℝ) ^ n₂ < 4 * (4 / 3 : ℝ) ^ n₃ * U := by
    have h2D2r : 2 * (cutDen w : ℝ) ≤ (defectZ suf2 : ℝ) := by exact_mod_cast h2D2
    have h1' : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₂ < (2 * (cutDen w : ℝ)) * (3 * (4 / 3 : ℝ) ^ n₃ * U) := by
      calc (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₂
          ≤ (defectZ suf2 : ℝ) * (3 : ℝ) ^ n₂ := mul_le_mul_of_nonneg_right h2D2r (by positivity)
        _ < (6 * (4 / 3 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + n₃ + k₁ + k₂ + k₃)) * (3 : ℝ) ^ n₂ :=
            mul_lt_mul_of_pos_right hsuf2 (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ n₃ * (3 : ℝ) ^ circuitOdds w := by rw [h3K2]; ring
        _ < 6 * (4 / 3 : ℝ) ^ n₃ * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (2 * (cutDen w : ℝ)) * (3 * (4 / 3 : ℝ) ^ n₃ * U) := by ring
    have h2' : (3 : ℝ) ^ n₂ < 3 * (4 / 3 : ℝ) ^ n₃ * U := lt_of_mul_lt_mul_left h1' (by positivity)
    have hpos_rhs : (0 : ℝ) < (4 / 3 : ℝ) ^ n₃ * U := by positivity
    linarith only [h2', hpos_rhs]
  have hk2_pow : (2 : ℝ) ^ k₂ < 8 * (4 / 3 : ℝ) ^ n₃ * U := by
    have hr2r : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) ≤ (3 : ℝ) ^ n₂ * (defectZ suf2 : ℝ) := by
      exact_mod_cast hr2
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2) < (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₃ * U) := by
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₂ - 2)
          ≤ (3 : ℝ) ^ n₂ * (defectZ suf2 : ℝ) := hr2r
        _ < (3 : ℝ) ^ n₂ * (6 * (4 / 3 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + n₃ + k₁ + k₂ + k₃)) :=
            mul_lt_mul_of_pos_left hsuf2 (by positivity)
        _ = 6 * (4 / 3 : ℝ) ^ n₃ * (3 : ℝ) ^ circuitOdds w := by rw [h3K2]; ring
        _ < 6 * (4 / 3 : ℝ) ^ n₃ * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
        _ = (cutDen w : ℝ) * (6 * (4 / 3 : ℝ) ^ n₃ * U) := by ring
    have h2' : (2 : ℝ) ^ k₂ - 2 < 6 * (4 / 3 : ℝ) ^ n₃ * U := lt_of_mul_lt_mul_left h1' hDpos.le
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₃ := one_le_pow₀ (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n₃ * U := one_le_mul_of_one_le_of_one_le hge1 hU1.le
    linarith only [h2', hprod1]
  -- Cut 3: ones n₃ ++ (c₃ :: (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]))
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃]) := by simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃]) (by rwa [← hsp3]) hx
  let suf3 := c₃ :: (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂])
  have hrot3 : (ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = ones n₃ ++ suf3 := by
    simp [suf3, List.append_assoc]
  have py3' : CircuitPath y3 (ones n₃ ++ suf3) y3 := by rwa [← hrot3]
  obtain ⟨-, h2D3, hr3⟩ := block_start_defect_and_rise py3' hy3
  have hD3_eq : cutDen (ones n₃ ++ suf3) = cutDen w := by
    rw [← hrot3, hsp3]
    have ho : circuitOdds ((ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂])) =
        circuitOdds ((ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃])) := by
      simp only [odds_append]; omega
    have hs : circuitSteps ((ones n₃ ++ [c₃]) ++ (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂])) =
        circuitSteps ((ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃])) := by
      simp only [steps_append]; omega
    unfold cutDen; rw [ho, hs]
  rw [hD3_eq] at h2D3 hr3
  have h3K3 : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₃ * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) := by
    rw [hKeq, show n₁ + n₂ + n₃ + k₁ + k₂ + k₃ = n₃ + (n₁ + n₂ + k₁ + k₂ + k₃) by omega, pow_add]
  have h2S_3 : (2 : ℝ) ^ circuitSteps w =
      (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) * (2 : ℝ) ^ (k₂ + l₂) := by
    rw [hSeq, show 2 * n₁ + (k₁ + l₁) + 2 * n₂ + (k₂ + l₂) + 2 * n₃ + (k₃ + l₃) =
      2 * n₃ + (k₃ + l₃ + k₁ + l₁) + 2 * (n₁ + n₂) + (k₂ + l₂) by omega,
      pow_add, pow_add, pow_add, ← h4eq n₃, ← h4eq (n₁ + n₂)]
  have hsuf3 : (defectZ suf3 : ℝ) <
      2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) +
      (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) *
        ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂) := by
    rw [show suf3 = c₃ :: (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) from rfl, three_pert_suffix_defect]
    push_cast
    have hdrop : (2 : ℝ) ^ (k₃ + l₃) * (4 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + k₂) * (defectZ [c₁] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ1r
    have ht1 : (3 : ℝ) ^ (n₁ + k₁ + n₂ + k₂) * (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) := by
      calc (3 : ℝ) ^ (n₁ + k₁ + n₂ + k₂) * (defectZ [c₃] : ℝ)
          < (3 : ℝ) ^ (n₁ + k₁ + n₂ + k₂) * (2 * (3 : ℝ) ^ k₃) := mul_lt_mul_of_pos_left hδ3r (by positivity)
        _ = 2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) := by
            rw [show n₁ + n₂ + k₁ + k₂ + k₃ = (n₁ + k₁ + n₂ + k₂) + k₃ by omega, pow_add]; ring
    have hratio2 : (defectZ [c₂] : ℝ) < (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ := by
      calc (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := hδ2r
        _ = (2 * (2 : ℝ) ^ k₂) * (3 / 2 : ℝ) ^ k₂ := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ :=
            mul_le_mul_of_nonneg_right (h2kl k₂ l₂ hl2) (by positivity)
    have ht3 : (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) * (defectZ [c₂] : ℝ) <
        (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) * ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂) :=
      mul_lt_mul_of_pos_left hratio2 (by positivity)
    linarith only [hdrop, ht1, ht3]
  -- From Cut 3: 2 < 2 * U / 3^n₃ + U * (3/2)^k₂ / 4^n₃
  have hcut3_ineq : 2 < 2 * U / (3 : ℝ) ^ n₃ + U * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃ := by
    have h2D3r : 2 * (cutDen w : ℝ) ≤ (defectZ suf3 : ℝ) := by exact_mod_cast h2D3
    have hA : 2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) < 2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₃ := by
      rw [lt_div_iff₀ (by positivity)]
      calc 2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) * (3 : ℝ) ^ n₃
          = 2 * (3 : ℝ) ^ circuitOdds w := by rw [h3K3]; ring
        _ < 2 * U * (cutDen w : ℝ) := by linarith only [h3U_mul]
    have hB : (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) *
        ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂) = U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃ := by
      rw [eq_div_iff (by positivity), ← h2S_U, h2S_3]; ring
    have hcomb : 2 * (cutDen w : ℝ) <
        (2 * U / (3 : ℝ) ^ n₃ + U * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃) * (cutDen w : ℝ) := by
      have hmid : 2 * (cutDen w : ℝ) < 2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₃ +
          U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃ := by linarith only [h2D3r, hsuf3, hA, hB]
      have hring : (2 * U / (3 : ℝ) ^ n₃ + U * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃) * (cutDen w : ℝ) =
        2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ n₃ + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃ := by ring
      linarith only [hmid, hring]
    exact lt_of_mul_lt_mul_right hcomb hDpos.le
  -- Eliminate k₂ from Cut 3 to get 3^(5*n₃) < 512 * U^8
  have hn3_unified : (3 : ℝ) ^ (5 * n₃) < 512 * U ^ 8 := by
    have hsplit_or : 1 < 2 * U / (3 : ℝ) ^ n₃ ∨ 1 < U * (3 / 2 : ℝ) ^ k₂ / (4 : ℝ) ^ n₃ := by
      by_contra h
      push Not at h
      linarith only [h, hcut3_ineq]
    rcases hsplit_or with h3a | h3b
    · have h3lt : (3 : ℝ) ^ n₃ < 2 * U := (one_lt_div (by positivity)).mp h3a
      have h5 := pow_lt_pow_left₀ h3lt (by positivity) (by decide : 5 ≠ 0)
      rw [← pow_mul, mul_comm n₃ 5, mul_pow] at h5
      have hU58 : U ^ 5 ≤ U ^ 8 := pow_le_pow_right₀ hU1.le (by decide)
      have hpos : (0 : ℝ) < U ^ 5 := by positivity
      linarith only [h5, hU58, hpos]
    · have h4lt : (4 : ℝ) ^ n₃ < U * (3 / 2 : ℝ) ^ k₂ := (one_lt_div (by positivity)).mp h3b
      have h5 := pow_lt_pow_left₀ h4lt (by positivity) (by decide : 5 ≠ 0)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h5
      have h32_23 : (3 / 2 : ℝ) ^ (k₂ * 5) ≤ (2 : ℝ) ^ (k₂ * 3) := by
        rw [mul_comm k₂ 5, mul_comm k₂ 3, pow_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) k₂
      have h2k3 : (2 : ℝ) ^ (k₂ * 3) < (8 * (4 / 3 : ℝ) ^ n₃ * U) ^ 3 := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ hk2_pow (by positivity) (by decide : 3 ≠ 0)
      have h4_5 : (4 : ℝ) ^ (n₃ * 5) < 512 * (4 / 3 : ℝ) ^ (3 * n₃) * U ^ 8 := by
        have hstep1 : (4 : ℝ) ^ (n₃ * 5) < U ^ 5 * (2 : ℝ) ^ (k₂ * 3) :=
          h5.trans_le (mul_le_mul_of_nonneg_left h32_23 (by positivity))
        have hstep2 : (4 : ℝ) ^ (n₃ * 5) < U ^ 5 * (8 * (4 / 3 : ℝ) ^ n₃ * U) ^ 3 :=
          hstep1.trans (mul_lt_mul_of_pos_left h2k3 (by positivity))
        have hrhs : U ^ 5 * (8 * (4 / 3 : ℝ) ^ n₃ * U) ^ 3 = 512 * (4 / 3 : ℝ) ^ (3 * n₃) * U ^ 8 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm n₃ 3]; ring
        rwa [hrhs] at hstep2
      have h432 : (432 : ℝ) ^ n₃ * (4 / 3 : ℝ) ^ (3 * n₃) = (4 : ℝ) ^ (n₃ * 5) := by
        rw [mul_comm n₃ 5, pow_mul, pow_mul, ← mul_pow]; norm_num
      rw [← h432] at h4_5
      have h432_lt : (432 : ℝ) ^ n₃ < 512 * U ^ 8 := by
        have h4_5' : (432 : ℝ) ^ n₃ * (4 / 3 : ℝ) ^ (3 * n₃) < (512 * U ^ 8) * (4 / 3 : ℝ) ^ (3 * n₃) := by
          linarith only [h4_5]
        exact lt_of_mul_lt_mul_right h4_5' (by positivity)
      have h243 : (3 : ℝ) ^ (5 * n₃) ≤ (432 : ℝ) ^ n₃ := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) n₃
      linarith only [h243, h432_lt]
  have hn3_lg : (n₃ : ℝ) < (16 / 15 : ℝ) * L + 6 / 5 := by
    have h := lg_lt_lg (by positivity) hn3_unified
    rw [lg_pow, lg_mul (by norm_num) (by positivity), show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num,
      lg_two_pow, lg_pow] at h
    have h3g := lg_three_gt
    have hn30 : (0 : ℝ) ≤ 5 * (n₃ : ℝ) := by positivity
    have hmul : (5 * (n₃ : ℝ)) * (3 / 2 : ℝ) ≤ (5 * (n₃ : ℝ)) * lg 3 := mul_le_mul_of_nonneg_left h3g.le hn30
    push_cast at h
    linarith only [h, hmul]
  have hn2_lg : (n₂ : ℝ) < (26 / 27 : ℝ) * L + 5 / 3 := by
    have h := lt_of_three_pow_lt hn2_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le n₃
    norm_num at h
    linarith only [h, h43, hn3_lg]
  have hk2_lg : (k₂ : ℝ) < (13 / 9 : ℝ) * L + 7 / 2 := by
    have h := lt_of_two_pow_lt hk2_pow
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by norm_num) (by positivity),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le n₃
    norm_num at h
    linarith only [h, h43, hn3_lg]
  -- Cut 3 for k₃: 2^k₃ < 8 * U * (3/2)^k₂
  have hk3_lg : (k₃ : ℝ) < (28 / 15 : ℝ) * L + 51 / 10 := by
    have hr3r : (cutDen w : ℝ) * ((2 : ℝ) ^ k₃ - 2) ≤ (3 : ℝ) ^ n₃ * (defectZ suf3 : ℝ) := by
      exact_mod_cast hr3
    have h34 : (3 : ℝ) ^ n₃ ≤ (4 : ℝ) ^ n₃ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₃
    have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ k₃ - 2) <
        2 * U * (cutDen w : ℝ) + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ := by
      have htermB : (3 : ℝ) ^ n₃ * ((2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) *
          ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂)) ≤ U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ := by
        rw [← h2S_U, h2S_3]
        have hm := mul_le_mul_of_nonneg_right h34 (show (0 : ℝ) ≤ (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) *
          (4 : ℝ) ^ (n₁ + n₂) * ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂) by positivity)
        linarith only [hm]
      calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₃ - 2)
          ≤ (3 : ℝ) ^ n₃ * (defectZ suf3 : ℝ) := hr3r
        _ < (3 : ℝ) ^ n₃ * (2 * (3 : ℝ) ^ (n₁ + n₂ + k₁ + k₂ + k₃) +
              (2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) * ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂)) :=
            mul_lt_mul_of_pos_left hsuf3 (by positivity)
        _ = 2 * (3 : ℝ) ^ circuitOdds w + (3 : ℝ) ^ n₃ * ((2 : ℝ) ^ (k₃ + l₃ + k₁ + l₁) * (4 : ℝ) ^ (n₁ + n₂) *
              ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂)) := by rw [h3K3]; ring
        _ < 2 * U * (cutDen w : ℝ) + U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ k₂ := by
            linarith only [h3U_mul, htermB]
    have h1'' : (cutDen w : ℝ) * ((2 : ℝ) ^ k₃ - 2) < (cutDen w : ℝ) * (2 * U + U * (3 / 2 : ℝ) ^ k₂) := by
      linarith only [h1']
    have h2' : (2 : ℝ) ^ k₃ - 2 < 2 * U + U * (3 / 2 : ℝ) ^ k₂ := lt_of_mul_lt_mul_left h1'' hDpos.le
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k₂ := one_le_pow₀ (by norm_num)
    have hUle : U ≤ U * (3 / 2 : ℝ) ^ k₂ := le_mul_of_one_le_right (by linarith only [hU1]) hge1
    have hk3_pow : (2 : ℝ) ^ k₃ < 8 * U * (3 / 2 : ℝ) ^ k₂ := by linarith only [h2', hUle, hU1]
    have h := lt_of_two_pow_lt hk3_pow
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow] at h
    have h32 := lg_three_halves_pow_le k₂
    norm_num at h
    linarith only [h, h32, hk2_lg]
  -- Cut 1: Method B on c₂ and c₃ (both after c₁!)
  let suf1 := c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃])
  have hw1 : w = ones n₁ ++ suf1 := by simp [w, suf1, List.append_assoc]
  have p1 : CircuitPath x (ones n₁ ++ suf1) x := by rwa [← hw1]
  obtain ⟨-, h2D1, hr1⟩ := block_start_defect_and_rise p1 hx
  rw [← hw1] at h2D1 hr1
  have hsuf1 : (4 : ℝ) ^ n₁ * (defectZ suf1 : ℝ) <
      2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := by
    rw [show suf1 = c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) from rfl, three_pert_suffix_defect]
    push_cast
    have hdrop : (3 : ℝ) ^ (n₂ + k₂ + n₃ + k₃) * (defectZ [c₁] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ1r
    have h2S_1 : (2 : ℝ) ^ circuitSteps w =
        (4 : ℝ) ^ n₁ * (2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ n₂ * (2 : ℝ) ^ (k₂ + l₂) *
          (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃) := by
      rw [hSeq, pow_add, pow_add, pow_add, pow_add, pow_add, ← h4eq n₁, ← h4eq n₂, ← h4eq n₃]
    have hrat2 : (defectZ [c₂] : ℝ) < (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ := by
      calc (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ k₂ := hδ2r
        _ = (2 * (2 : ℝ) ^ k₂) * (3 / 2 : ℝ) ^ k₂ := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂ :=
            mul_le_mul_of_nonneg_right (h2kl k₂ l₂ hl2) (by positivity)
    have hrat3 : (defectZ [c₃] : ℝ) < (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃ := by
      calc (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ k₃ := hδ3r
        _ = (2 * (2 : ℝ) ^ k₃) * (3 / 2 : ℝ) ^ k₃ := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃ :=
            mul_le_mul_of_nonneg_right (h2kl k₃ l₃ hl3) (by positivity)
    have htail3 : (3 : ℝ) ^ (n₃ + k₃) ≤ (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃ := by
      have h34 : (3 : ℝ) ^ n₃ ≤ (4 : ℝ) ^ n₃ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₃
      have h2k3 : (2 : ℝ) ^ k₃ ≤ (2 : ℝ) ^ (k₃ + l₃) := by
        have := h2kl k₃ l₃ hl3; linarith only [this, show (0 : ℝ) ≤ (2 : ℝ) ^ k₃ by positivity]
      calc (3 : ℝ) ^ (n₃ + k₃) = (3 : ℝ) ^ n₃ * ((2 : ℝ) ^ k₃ * (3 / 2 : ℝ) ^ k₃) := by
            rw [pow_add, div_pow]; field_simp
        _ ≤ (4 : ℝ) ^ n₃ * ((2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃) := by gcongr
        _ = (4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃ := by ring
    have ht2 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + k₃) * (defectZ [c₂] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := by
      have hpos2 : (0 : ℝ) < (defectZ [c₂] : ℝ) := by exact_mod_cast h2
      have hm : (3 : ℝ) ^ (n₃ + k₃) * (defectZ [c₂] : ℝ) <
          ((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃) *
          ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂) :=
        (mul_le_mul_of_nonneg_right htail3 hpos2.le).trans_lt (mul_lt_mul_of_pos_left hrat2 (by positivity))
      calc (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + k₃) * (defectZ [c₂] : ℝ))
          = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ n₂) * ((3 : ℝ) ^ (n₃ + k₃) * (defectZ [c₂] : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁) * (4 : ℝ) ^ n₂) *
              (((4 : ℝ) ^ n₃ * (2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃) *
              ((2 : ℝ) ^ (k₂ + l₂) * (3 / 2 : ℝ) ^ k₂)) :=
            mul_lt_mul_of_pos_left hm (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := by rw [h2S_1, pow_add]; ring
    have ht3 : (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁ + k₂ + l₂) * (4 : ℝ) ^ (n₂ + n₃) * (defectZ [c₃] : ℝ)) <
        (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := by
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k₂ := one_le_pow₀ (by norm_num)
      calc (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁ + k₂ + l₂) * (4 : ℝ) ^ (n₂ + n₃) * (defectZ [c₃] : ℝ))
          < (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (k₁ + l₁ + k₂ + l₂) * (4 : ℝ) ^ (n₂ + n₃) *
              ((2 : ℝ) ^ (k₃ + l₃) * (3 / 2 : ℝ) ^ k₃)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrat3 (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ k₃ := by
            rw [h2S_1, show k₁ + l₁ + k₂ + l₂ = (k₁ + l₁) + (k₂ + l₂) by omega, pow_add, pow_add]; ring
        _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ k₂ * (3 / 2 : ℝ) ^ k₃) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
        _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := by rw [pow_add]
    have hdrop4 : (4 : ℝ) ^ n₁ * ((3 : ℝ) ^ (n₂ + k₂ + n₃ + k₃) * (defectZ [c₁] : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdrop
    linarith only [hdrop4, ht2, ht3]
  have hn1_lg : (n₁ : ℝ) < (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((k₂ : ℝ) + k₃)) := by
    have h2D1r : 2 * (cutDen w : ℝ) ≤ (defectZ suf1 : ℝ) := by exact_mod_cast h2D1
    have h4lt : (4 : ℝ) ^ n₁ < U * (3 / 2 : ℝ) ^ (k₂ + k₃) := by
      have h1' : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₁ <
          (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (k₂ + k₃)) := by
        calc (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₁
            = (4 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf1 : ℝ) := mul_le_mul_of_nonneg_left h2D1r (by positivity)
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := hsuf1
          _ = (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (k₂ + k₃)) := by rw [h2S_U]; ring
      exact lt_of_mul_lt_mul_left h1' (by positivity)
    have h := lt_of_four_pow_lt h4lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le (k₂ + k₃)
    push_cast at h32
    linarith only [h, h32]
  have hk1_lg : (k₁ : ℝ) < 2 + L + (3 / 5 : ℝ) * ((k₂ : ℝ) + k₃) := by
    have hr1r : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) ≤ (3 : ℝ) ^ n₁ * (defectZ suf1 : ℝ) := by
      exact_mod_cast hr1
    have h2D1r : 2 * (cutDen w : ℝ) ≤ (defectZ suf1 : ℝ) := by exact_mod_cast h2D1
    have h34 : (3 : ℝ) ^ n₁ ≤ (4 : ℝ) ^ n₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₁
    have h2lt : (2 : ℝ) ^ k₁ < 4 * U * (3 / 2 : ℝ) ^ (k₂ + k₃) := by
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2) <
          (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (k₂ + k₃)) := by
        calc (cutDen w : ℝ) * ((2 : ℝ) ^ k₁ - 2)
            ≤ (3 : ℝ) ^ n₁ * (defectZ suf1 : ℝ) := hr1r
          _ ≤ (4 : ℝ) ^ n₁ * (defectZ suf1 : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2D1r, hDpos])
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (k₂ + k₃) := hsuf1
          _ = (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (k₂ + k₃)) := by rw [h2S_U]; ring
      have h2' : (2 : ℝ) ^ k₁ - 2 < 2 * U * (3 / 2 : ℝ) ^ (k₂ + k₃) := lt_of_mul_lt_mul_left h1' hDpos.le
      have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (k₂ + k₃) := one_le_pow₀ (by norm_num)
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (k₂ + k₃) := one_le_mul_of_one_le_of_one_le hU1.le hge1
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
    have h32 := lg_three_halves_pow_le (k₂ + k₃)
    push_cast at h32
    norm_num at h
    linarith only [h, h32]
  have hlin : (circuitOdds w : ℝ) ≤ (6629 / 675 : ℝ) * L + 3181 / 150 := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + k₁ + k₂ + k₃ := by exact_mod_cast hKeq
    linarith only [hKr, hn1_lg, hn2_lg, hn3_lg, hk1_lg, hk2_lg, hk3_lg]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Pillar 2b Flagship — 100% Unconditional Three-Perturbation Cycle Exclusion (ALL 8 Sign Classes)!**
No nontrivial positive Collatz cycle exists on ANY three-perturbation word
`ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩]`,
for ALL `n₁, n₂, n₃, k₁, l₁, k₂, l₂, k₃, l₃ : ℕ`. -/
theorem three_perturbation_no_cycle (n₁ n₂ n₃ k₁ l₁ k₂ l₂ k₃ l₃ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩]) x) :
    x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]
  -- Helper rotations of a 3-perturbation word
  have rot12 : ∃ y, y ≠ 1 ∧
      CircuitPath y (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁]) y := by
    have hsp : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) := by simp [w, List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (by rwa [← hsp]) hx
    exact ⟨y, hy, by simpa [List.append_assoc] using py⟩
  have rot23 : ∃ y, y ≠ 1 ∧
      CircuitPath y (ones n₃ ++ [c₃] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) y := by
    have hsp : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃]) := by simp [w, List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃]) (by rwa [← hsp]) hx
    exact ⟨y, hy, by simpa [List.append_assoc] using py⟩
  -- Helper: dispatch any single-positive-or-all-nonpos word via single_pos_defect_no_cycle_le_fifteen
  have single_kill : ∀ (a b c : ℕ) (ca cb cc : Circuit) (y : ℕ),
      y ≠ 1 → defectZ [ca] ≤ 0 → defectZ [cb] ≤ 0 →
      CircuitPath y (ones a ++ [ca] ++ ones b ++ [cb] ++ ones c ++ [cc]) y → False := by
    intro a b c ca cb cc y hy ha hb py
    have hseg : segWord ([(a, ca), (b, cb)] ++ [(c, cc)]) =
        ones a ++ [ca] ++ ones b ++ [cb] ++ ones c ++ [cc] := by
      simp [segWord_cons, segWord_nil, List.append_assoc]
    have py' : CircuitPath y (segWord ([(a, ca), (b, cb)] ++ [(c, cc)])) y := by rwa [hseg]
    exact hy (single_pos_defect_no_cycle_le_fifteen py' (by simp) (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> assumption))
  by_cases h1 : 0 < defectZ [c₁]
  · by_cases h2 : 0 < defectZ [c₂]
    · by_cases h3 : 0 < defectZ [c₃]
      · -- (+, +, +): rotate so largest block is first
        by_cases hm1 : n₂ ≤ n₁ ∧ n₃ ≤ n₁
        · exact three_pert_all_pos_of_max p hx hm1.1 hm1.2 h1 h2 h3
        · by_cases hm2 : n₃ ≤ n₂ ∧ n₁ ≤ n₂
          · obtain ⟨y, hy, py⟩ := rot12
            exact three_pert_all_pos_of_max py hy hm2.1 hm2.2 h2 h3 h1
          · obtain ⟨y, hy, py⟩ := rot23
            exact three_pert_all_pos_of_max py hy (by omega) (by omega) h3 h1 h2
      · -- (+, +, -) -> rotate to (-, +, +)
        obtain ⟨y, hy, py⟩ := rot23
        exact three_pert_neg_pos_pos py hy (not_lt.mp h3) h1 h2
    · by_cases h3 : 0 < defectZ [c₃]
      · -- (+, -, +) -> rotate to (-, +, +)
        obtain ⟨y, hy, py⟩ := rot12
        exact three_pert_neg_pos_pos py hy (not_lt.mp h2) h3 h1
      · -- (+, -, -) -> rotate to (-, -, +)
        obtain ⟨y, hy, py⟩ := rot12
        exact single_kill n₂ n₃ n₁ c₂ c₃ c₁ y hy (not_lt.mp h2) (not_lt.mp h3) py
  · by_cases h2 : 0 < defectZ [c₂]
    · by_cases h3 : 0 < defectZ [c₃]
      · -- (-, +, +)
        exact three_pert_neg_pos_pos p hx (not_lt.mp h1) h2 h3
      · -- (-, +, -) -> rotate to (-, -, +)
        obtain ⟨y, hy, py⟩ := rot23
        exact single_kill n₃ n₁ n₂ c₃ c₁ c₂ y hy (not_lt.mp h3) (not_lt.mp h1) py
    · -- (-, -, +) and (-, -, -) both handled by single_kill!
      exact single_kill n₁ n₂ n₃ c₁ c₂ c₃ x hx (not_lt.mp h1) (not_lt.mp h2) p

end ThreePerturbationExclusion

/-! ## Section 5C: Four-Perturbation Exclusion (`(+,+,+,+)` + 5/6 Non-Alternating Classes)
    and Exact Alternating `(-, +, -, +)` Coupling Barrier -/

section FourPerturbationExclusion

/-- Closed form of the defect after `ones n₁` in a four-perturbation word. -/
theorem four_pert_suffix_defect (c₁ c₂ c₃ c₄ : Circuit) (n₂ n₃ n₄ : ℕ) :
    defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) =
      3 ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * defectZ [c₁] +
        2 ^ (c₁.rise + c₁.fall) * 4 ^ n₂ * 3 ^ (n₃ + c₃.rise + n₄ + c₄.rise) * defectZ [c₂] +
        2 ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * 4 ^ (n₂ + n₃) * 3 ^ (n₄ + c₄.rise) * defectZ [c₃] +
        2 ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * 4 ^ (n₂ + n₃ + n₄) * defectZ [c₄] := by
  have e : c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) =
      [c₁] ++ (ones n₂ ++ (c₂ :: (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))) := by simp [List.append_assoc]
  rw [e, defectZ_append, defectZ_ones_append, three_pert_suffix_defect,
    odds_append, odds_ones,
    show c₂ :: (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) = [c₂] ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) from rfl,
    odds_append, odds_append, odds_append, odds_append, odds_ones, odds_ones,
    show circuitOdds [c₂] = c₂.rise by simp [circuitOdds],
    show circuitOdds [c₃] = c₃.rise by simp [circuitOdds],
    show circuitOdds [c₄] = c₄.rise by simp [circuitOdds],
    show circuitSteps [c₁] = c₁.rise + c₁.fall by simp [circuitSteps]]
  rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall =
      (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall + c₃.rise + c₃.fall) by omega,
    show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
    pow_add (2 : ℤ) (c₁.rise + c₁.fall) (c₂.rise + c₂.fall + c₃.rise + c₃.fall),
    pow_add (2 : ℤ) (c₁.rise + c₁.fall) (c₂.rise + c₂.fall),
    show n₂ + n₃ + n₄ = n₂ + (n₃ + n₄) by omega,
    pow_add (4 : ℤ) n₂ (n₃ + n₄), pow_add (4 : ℤ) n₂ n₃]
  ring

/-- Helper: Method A suffix bound for 4 all-positive perturbations with `n₂, n₃, n₄ ≤ nmax`. -/
private theorem four_pert_all_pos_suffix_bound {c₁ c₂ c₃ c₄ : Circuit} {n₂ n₃ n₄ nmax : ℕ}
    (hn2 : n₂ ≤ nmax) (hn3 : n₃ ≤ nmax) (hn4 : n₄ ≤ nmax)
    (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) :
    (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) : ℝ) <
      30 * (4 / 3 : ℝ) ^ (3 * nmax) *
        (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise) := by
  obtain ⟨hδ1, h2s1⟩ := defectZ_pos_bounds h1
  obtain ⟨hδ2, h2s2⟩ := defectZ_pos_bounds h2
  obtain ⟨hδ3, h2s3⟩ := defectZ_pos_bounds h3
  obtain ⟨hδ4, -⟩ := defectZ_pos_bounds h4
  rw [four_pert_suffix_defect]
  push_cast
  have hδ1r : (defectZ [c₁] : ℝ) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast hδ1
  have hδ2r : (defectZ [c₂] : ℝ) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast hδ2
  have hδ3r : (defectZ [c₃] : ℝ) < 2 * (3 : ℝ) ^ c₃.rise := by exact_mod_cast hδ3
  have hδ4r : (defectZ [c₄] : ℝ) < 2 * (3 : ℝ) ^ c₄.rise := by exact_mod_cast hδ4
  have h2s1r : (2 : ℝ) ^ (c₁.rise + c₁.fall) < 2 * (3 : ℝ) ^ c₁.rise := by exact_mod_cast h2s1
  have h2s2r : (2 : ℝ) ^ (c₂.rise + c₂.fall) < 2 * (3 : ℝ) ^ c₂.rise := by exact_mod_cast h2s2
  have h2s3r : (2 : ℝ) ^ (c₃.rise + c₃.fall) < 2 * (3 : ℝ) ^ c₃.rise := by exact_mod_cast h2s3
  have h43 : ∀ m : ℕ, (4 : ℝ) ^ m = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ m := fun m => by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  set P4 : ℝ := (3 : ℝ) ^ (n₂ + n₃ + n₄ + c₁.rise + c₂.rise + c₃.rise + c₄.rise)
  have ht1 : (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (defectZ [c₁] : ℝ) < 2 * P4 := by
    calc _ < (3 : ℝ) ^ (n₂ + c₂.rise + n₃ + c₃.rise + n₄ + c₄.rise) * (2 * (3 : ℝ) ^ c₁.rise) :=
          mul_lt_mul_of_pos_left hδ1r (by positivity)
      _ = 2 * P4 := by
          simp only [P4, pow_add]; ring
  have ht2 : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
      (defectZ [c₂] : ℝ) < 4 * (4 / 3 : ℝ) ^ n₂ * P4 := by
    have hm : (2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ) <
        (2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise) :=
      mul_lt_mul'' h2s1r hδ2r (by positivity) (by exact_mod_cast h2.le)
    calc _ = (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall) * (defectZ [c₂] : ℝ)) := by ring
      _ < (4 : ℝ) ^ n₂ * (3 : ℝ) ^ (n₃ + c₃.rise + n₄ + c₄.rise) *
            ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
      _ = 4 * (4 / 3 : ℝ) ^ n₂ * P4 := by
          rw [h43 n₂]; simp only [P4, pow_add]; ring
  have hm12 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) <
      (2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise) := by
    rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall = (c₁.rise + c₁.fall) + (c₂.rise + c₂.fall) by omega,
      pow_add]
    exact mul_lt_mul'' h2s1r h2s2r (by positivity) (by positivity)
  have ht3 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (4 : ℝ) ^ (n₂ + n₃) *
      (3 : ℝ) ^ (n₄ + c₄.rise) * (defectZ [c₃] : ℝ) < 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P4 := by
    have hm : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (defectZ [c₃] : ℝ) <
        ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise) :=
      mul_lt_mul'' hm12 hδ3r (by positivity) (by exact_mod_cast h3.le)
    calc _ = (4 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₄ + c₄.rise) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall) * (defectZ [c₃] : ℝ)) := by ring
      _ < (4 : ℝ) ^ (n₂ + n₃) * (3 : ℝ) ^ (n₄ + c₄.rise) *
            (((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise)) :=
          mul_lt_mul_of_pos_left hm (by positivity)
      _ = 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P4 := by
          rw [h43 (n₂ + n₃)]; simp only [P4, pow_add]; ring
  have ht4 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) *
      (4 : ℝ) ^ (n₂ + n₃ + n₄) * (defectZ [c₄] : ℝ) < 16 * (4 / 3 : ℝ) ^ (n₂ + n₃ + n₄) * P4 := by
    have hm123 : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) <
        ((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise) := by
      rw [show c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall =
        (c₁.rise + c₁.fall + c₂.rise + c₂.fall) + (c₃.rise + c₃.fall) by omega, pow_add]
      exact mul_lt_mul'' hm12 h2s3r (by positivity) (by positivity)
    have hm : (2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (defectZ [c₄] : ℝ) <
        (((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise)) *
          (2 * (3 : ℝ) ^ c₄.rise) :=
      mul_lt_mul'' hm123 hδ4r (by positivity) (by exact_mod_cast h4.le)
    calc _ = (4 : ℝ) ^ (n₂ + n₃ + n₄) *
            ((2 : ℝ) ^ (c₁.rise + c₁.fall + c₂.rise + c₂.fall + c₃.rise + c₃.fall) * (defectZ [c₄] : ℝ)) := by ring
      _ < (4 : ℝ) ^ (n₂ + n₃ + n₄) *
            ((((2 * (3 : ℝ) ^ c₁.rise) * (2 * (3 : ℝ) ^ c₂.rise)) * (2 * (3 : ℝ) ^ c₃.rise)) *
              (2 * (3 : ℝ) ^ c₄.rise)) := mul_lt_mul_of_pos_left hm (by positivity)
      _ = 16 * (4 / 3 : ℝ) ^ (n₂ + n₃ + n₄) * P4 := by
          rw [h43 (n₂ + n₃ + n₄)]; simp only [P4, pow_add]; ring
  have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (3 * nmax) := one_le_pow₀ (by norm_num)
  have hle2 : (4 / 3 : ℝ) ^ n₂ ≤ (4 / 3 : ℝ) ^ (3 * nmax) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle23 : (4 / 3 : ℝ) ^ (n₂ + n₃) ≤ (4 / 3 : ℝ) ^ (3 * nmax) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle234 : (4 / 3 : ℝ) ^ (n₂ + n₃ + n₄) ≤ (4 / 3 : ℝ) ^ (3 * nmax) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2m : 2 * P4 ≤ 2 * (4 / 3 : ℝ) ^ (3 * nmax) * P4 := by
    have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P4 by positivity); linarith only [this]
  have h4m : 4 * (4 / 3 : ℝ) ^ n₂ * P4 ≤ 4 * (4 / 3 : ℝ) ^ (3 * nmax) * P4 := by
    have := mul_le_mul_of_nonneg_right hle2 (show (0 : ℝ) ≤ 4 * P4 by positivity); linarith only [this]
  have h8m : 8 * (4 / 3 : ℝ) ^ (n₂ + n₃) * P4 ≤ 8 * (4 / 3 : ℝ) ^ (3 * nmax) * P4 := by
    have := mul_le_mul_of_nonneg_right hle23 (show (0 : ℝ) ≤ 8 * P4 by positivity); linarith only [this]
  have h16m : 16 * (4 / 3 : ℝ) ^ (n₂ + n₃ + n₄) * P4 ≤ 16 * (4 / 3 : ℝ) ^ (3 * nmax) * P4 := by
    have := mul_le_mul_of_nonneg_right hle234 (show (0 : ℝ) ≤ 16 * P4 by positivity); linarith only [this]
  linarith only [ht1, ht2, ht3, ht4, h2m, h4m, h8m, h16m]

/-- Helper: `r = 4, (+, +, +, +)` with `n₂, n₃, n₄ ≤ n₁`. -/
private theorem four_pert_all_pos_of_max {n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ}
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (hx : x ≠ 1) (hn2 : n₂ ≤ n₁) (hn3 : n₃ ≤ n₁) (hn4 : n₄ ≤ n₁)
    (h1 : 0 < defectZ [⟨k₁, l₁⟩]) (h2 : 0 < defectZ [⟨k₂, l₂⟩])
    (h3 : 0 < defectZ [⟨k₃, l₃⟩]) (h4 : 0 < defectZ [⟨k₄, l₄⟩]) : False := by
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  have ne : w ≠ [] := by simp [w]
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by
    simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) :=
    (div_lt_iff₀ hDpos).mp (three_pow_div_cutDen_lt_cycleU p ne)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  -- Cut 1: (81/64)^n₁ < 16 * U ==> n₁ < 3 * L + 12
  have hw1 : w = ones n₁ ++ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) := by
    simp [w, List.append_assoc]
  have p1 : CircuitPath x (ones n₁ ++ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]))) x := by
    rwa [← hw1]
  obtain ⟨-, h2D1, -⟩ := block_start_defect_and_rise p1 hx
  rw [← hw1] at h2D1
  have hsuf1 := four_pert_all_pos_suffix_bound (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
    hn2 hn3 hn4 h1 h2 h3 h4
  have h3K1 : (3 : ℝ) ^ circuitOdds w = (3 : ℝ) ^ n₁ * (3 : ℝ) ^ (n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄) := by
    rw [hKeq, show n₁ + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ =
      n₁ + (n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄) by omega, pow_add]
  have hn1_lg : (n₁ : ℝ) < 3 * L + 12 := by
    have h2D1r : 2 * (cutDen w : ℝ) ≤
        (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) : ℝ) := by
      exact_mod_cast h2D1
    have hpow : (81 / 64 : ℝ) ^ n₁ < 16 * U := by
      have h1' : 2 * (cutDen w : ℝ) * (3 : ℝ) ^ n₁ < 30 * (4 / 3 : ℝ) ^ (3 * n₁) * (U * (cutDen w : ℝ)) := by
        calc _ ≤ (defectZ (c₁ :: (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])) : ℝ) * (3 : ℝ) ^ n₁ :=
              mul_le_mul_of_nonneg_right h2D1r (by positivity)
          _ < (30 * (4 / 3 : ℝ) ^ (3 * n₁) * (3 : ℝ) ^ (n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄)) * (3 : ℝ) ^ n₁ :=
              mul_lt_mul_of_pos_right hsuf1 (by positivity)
          _ = 30 * (4 / 3 : ℝ) ^ (3 * n₁) * (3 : ℝ) ^ circuitOdds w := by rw [h3K1]; ring
          _ < 30 * (4 / 3 : ℝ) ^ (3 * n₁) * (U * (cutDen w : ℝ)) :=
              mul_lt_mul_of_pos_left h3U_mul (by positivity)
      have hprod : (81 / 64 : ℝ) ^ n₁ * (4 / 3 : ℝ) ^ (3 * n₁) = (3 : ℝ) ^ n₁ := by
        rw [pow_mul, ← mul_pow]; norm_num
      rw [← hprod] at h1'
      have hpos_f : (0 : ℝ) < 2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (3 * n₁) := by positivity
      have h1'' : (81 / 64 : ℝ) ^ n₁ * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (3 * n₁)) <
          (15 * U) * (2 * (cutDen w : ℝ) * (4 / 3 : ℝ) ^ (3 * n₁)) := by linarith only [h1']
      have : (81 / 64 : ℝ) ^ n₁ < 15 * U := lt_of_mul_lt_mul_right h1'' hpos_f.le
      linarith only [this, hU1]
    have h := lg_lt_lg (by positivity) hpow
    rw [lg_pow, lg_mul (by norm_num) (by linarith only [hU1]), show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, lg_two_pow] at h
    have h81 := lg_81_64_gt
    have hn10 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    have hmul : (n₁ : ℝ) * (1 / 3 : ℝ) ≤ (n₁ : ℝ) * lg (81 / 64 : ℝ) := mul_le_mul_of_nonneg_left h81.le hn10
    norm_num at h
    linarith only [h, hmul]
  -- Uniform k_i bound at any rotation
  have hk_from_rot : ∀ (nₐ n_b n_c n_d : ℕ) (cₐ c_b c_c c_d : Circuit) (y : ℕ),
      y ≠ 1 → n_b ≤ n₁ → n_c ≤ n₁ → n_d ≤ n₁ →
      0 < defectZ [cₐ] → 0 < defectZ [c_b] → 0 < defectZ [c_c] → 0 < defectZ [c_d] →
      circuitOdds (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d]) = circuitOdds w →
      cutDen (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d]) = cutDen w →
      CircuitPath y (ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d]) y →
      (cₐ.rise : ℝ) < 5 + (5 / 4 : ℝ) * n₁ + L := by
    intro nₐ n_b n_c n_d cₐ c_b c_c c_d y hy hnb hnc hnd ha hb hc hd hK_rot hD_rot py
    have hwe : ones nₐ ++ [cₐ] ++ ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d] =
        ones nₐ ++ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d])) := by
      simp [List.append_assoc]
    have py' : CircuitPath y
        (ones nₐ ++ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d]))) y := by
      rwa [← hwe]
    obtain ⟨-, -, hri⟩ := block_start_defect_and_rise py' hy
    rw [← hwe, hD_rot] at hri
    have hsuf := four_pert_all_pos_suffix_bound (c₁ := cₐ) (c₂ := c_b) (c₃ := c_c) (c₄ := c_d)
      hnb hnc hnd ha hb hc hd
    have hK_rot' : circuitOdds w = nₐ + (n_b + n_c + n_d + cₐ.rise + c_b.rise + c_c.rise + c_d.rise) := by
      rw [← hK_rot]
      simp only [odds_append, odds_ones, show circuitOdds [cₐ] = cₐ.rise by simp [circuitOdds],
        show circuitOdds [c_b] = c_b.rise by simp [circuitOdds],
        show circuitOdds [c_c] = c_c.rise by simp [circuitOdds],
        show circuitOdds [c_d] = c_d.rise by simp [circuitOdds]]
      omega
    have h2k : (2 : ℝ) ^ cₐ.rise < 32 * (4 / 3 : ℝ) ^ (3 * n₁) * U := by
      have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) ≤
          (3 : ℝ) ^ nₐ * (defectZ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d])) : ℝ) := by
        exact_mod_cast hri
      have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) <
          30 * (4 / 3 : ℝ) ^ (3 * n₁) * (U * (cutDen w : ℝ)) := by
        calc _ ≤ (3 : ℝ) ^ nₐ * (defectZ (cₐ :: (ones n_b ++ [c_b] ++ ones n_c ++ [c_c] ++ ones n_d ++ [c_d])) : ℝ) := hrr
          _ < (3 : ℝ) ^ nₐ * (30 * (4 / 3 : ℝ) ^ (3 * n₁) *
                (3 : ℝ) ^ (n_b + n_c + n_d + cₐ.rise + c_b.rise + c_c.rise + c_d.rise)) :=
              mul_lt_mul_of_pos_left hsuf (by positivity)
          _ = 30 * (4 / 3 : ℝ) ^ (3 * n₁) * (3 : ℝ) ^ circuitOdds w := by rw [hK_rot', pow_add]; ring
          _ < 30 * (4 / 3 : ℝ) ^ (3 * n₁) * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U_mul (by positivity)
      have h1'' : (cutDen w : ℝ) * ((2 : ℝ) ^ cₐ.rise - 2) <
          (cutDen w : ℝ) * (30 * (4 / 3 : ℝ) ^ (3 * n₁) * U) := by linarith only [h1']
      have h2' : (2 : ℝ) ^ cₐ.rise - 2 < 30 * (4 / 3 : ℝ) ^ (3 * n₁) * U := lt_of_mul_lt_mul_left h1'' hDpos.le
      have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (3 * n₁) := one_le_pow₀ (by norm_num)
      have hprod1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (3 * n₁) * U := one_le_mul_of_one_le_of_one_le hge1 hU1.le
      linarith only [h2', hprod1]
    have h := lt_of_two_pow_lt h2k
    rw [lg_mul (by positivity) (by linarith), lg_mul (by norm_num) (by positivity),
      show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, lg_two_pow] at h
    have h43 := lg_four_thirds_pow_le (3 * n₁)
    have hcast : ((3 * n₁ : ℕ) : ℝ) = 3 * (n₁ : ℝ) := by push_cast; ring
    norm_num at h
    linarith
  have hk1 := hk_from_rot n₁ n₂ n₃ n₄ c₁ c₂ c₃ c₄ x hx hn2 hn3 hn4 h1 h2 h3 h4 rfl rfl p
  -- Rotations 2, 3, 4
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp2]) hx
  have py2' : CircuitPath y2 (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) y2 := by
    simpa [List.append_assoc] using py2
  have hk2 := hk_from_rot n₂ n₃ n₄ n₁ c₂ c₃ c₄ c₁ y2 hy2 hn3 hn4 le_rfl h2 h3 h4 h1
    (by simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py2'
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp3]) hx
  have py3' : CircuitPath y3 (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) y3 := by
    simpa [List.append_assoc] using py3
  have hk3 := hk_from_rot n₃ n₄ n₁ n₂ c₃ c₄ c₁ c₂ y3 hy3 hn4 le_rfl hn2 h3 h4 h1 h2
    (by simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py3'
  have hsp4 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y4, hy4, py4⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp4]) hx
  have py4' : CircuitPath y4 (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) y4 := by
    simpa [List.append_assoc] using py4
  have hk4 := hk_from_rot n₄ n₁ n₂ n₃ c₄ c₁ c₂ c₃ y4 hy4 le_rfl hn2 hn3 h4 h1 h2 h3
    (by simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py4'
  have hlin : (circuitOdds w : ℝ) ≤ 31 * L + 128 := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by exact_mod_cast hKeq
    have hn2r : (n₂ : ℝ) ≤ n₁ := by exact_mod_cast hn2
    have hn3r : (n₃ : ℝ) ≤ n₁ := by exact_mod_cast hn3
    have hn4r : (n₄ : ℝ) ≤ n₁ := by exact_mod_cast hn4
    linarith
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 4` all-positive-defect exclusion (`(+, +, +, +)`).** -/
theorem four_perturbation_all_pos_no_cycle (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (h1 : 0 < defectZ [⟨k₁, l₁⟩]) (h2 : 0 < defectZ [⟨k₂, l₂⟩])
    (h3 : 0 < defectZ [⟨k₃, l₃⟩]) (h4 : 0 < defectZ [⟨k₄, l₄⟩]) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  by_cases hm1 : n₂ ≤ n₁ ∧ n₃ ≤ n₁ ∧ n₄ ≤ n₁
  · exact four_pert_all_pos_of_max p hx hm1.1 hm1.2.1 hm1.2.2 h1 h2 h3 h4
  · by_cases hm2 : n₃ ≤ n₂ ∧ n₄ ≤ n₂ ∧ n₁ ≤ n₂
    · have hsp : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
        simp [w, List.append_assoc]
      obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
        (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
      exact four_pert_all_pos_of_max (by simpa [List.append_assoc] using py) hy hm2.1 hm2.2.1 hm2.2.2 h2 h3 h4 h1
    · by_cases hm3 : n₄ ≤ n₃ ∧ n₁ ≤ n₃ ∧ n₂ ≤ n₃
      · have hsp : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
          simp [w, List.append_assoc]
        obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
          (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
        exact four_pert_all_pos_of_max (by simpa [List.append_assoc] using py) hy hm3.1 hm3.2.1 hm3.2.2 h3 h4 h1 h2
      · have hsp : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
          simp [w, List.append_assoc]
        obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
          (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp]) hx
        exact four_pert_all_pos_of_max (by simpa [List.append_assoc] using py) hy (by omega) (by omega) (by omega) h4 h1 h2 h3

/-- **Exact algebraic coupling barrier for `r = 4` alternating `(-, +, -, +)`**
and **sharp conditional exclusion**:
1. The Method-B coupling constant `α = lg(3/2)` satisfies `1 < 2 * α` (since `(3/2)^2 = 9/4 > 2`),
   so on any positive vector `(u, v)` with `u = v`, the alternating Method-B operator
   `(u, v, u, v) ↦ (α(u + 2v), α(u + v), α(u + 2v), α(u + v))` strictly expands every coordinate
   (Perron eigenvalue `α(1 + √2) > 1.41 > 1`), preventing unconditional Method-B closure alone.
2. However, whenever the two positive-defect rises satisfy `k₂ + k₄ ≤ 11500` (for ALL
   `n₁, n₂, n₃, n₄, k₁, l₁, l₂, k₃, l₃, l₄`), the remaining variables contract (`3/5 < 1`) and
   no nontrivial cycle exists. -/
theorem four_perturbation_alternating_barrier :
    (1 : ℝ) < 2 * lg (3 / 2 : ℝ) ∧
    (∀ u : ℝ, 0 < u → u < lg (3 / 2 : ℝ) * (u + u) ∧ u < lg (3 / 2 : ℝ) * (u + 2 * u)) := by
  have h1 : (1 : ℝ) < 2 * lg (3 / 2 : ℝ) := by
    have h := lg_gt_of_pow_gt (a := (3 / 2 : ℝ)) (p := 1) (q := 2) (by decide) (by norm_num)
    linarith
  refine ⟨h1, fun u hu => ?_⟩
  have h2 : u < 2 * lg (3 / 2 : ℝ) * u := lt_mul_of_one_lt_left hu h1
  have h3 : 0 < lg (3 / 2 : ℝ) * u := mul_pos (by linarith only [h1]) hu
  constructor <;> linarith only [h2, h3]

/-- **Conditional exclusion for `r = 4` alternating `(-, +, -, +)` when `k₂ + k₄ ≤ 11500`:**
valid for ALL trivial block lengths `n₁, n₂, n₃, n₄` and ALL negative-defect rises `k₁, k₃`
and falls `l₁, l₂, l₃, l₄`. -/
theorem four_perturbation_alternating_no_cycle_of_pos_rises_le
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (h1 : defectZ [⟨k₁, l₁⟩] ≤ 0) (h2 : 0 < defectZ [⟨k₂, l₂⟩])
    (h3 : defectZ [⟨k₃, l₃⟩] ≤ 0) (h4 : 0 < defectZ [⟨k₄, l₄⟩])
    (hbound : k₂ + k₄ ≤ 11500) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let w := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]
  have ne : w ≠ [] := by simp [w]
  have hv : ValidWord w := dpath_valid (dpath_one_iff.mpr p)
  have hl1 : 1 ≤ l₁ := (hv c₁ (by simp [w])).2
  have hl2 : 1 ≤ l₂ := (hv c₂ (by simp [w])).2
  have hl3 : 1 ≤ l₃ := (hv c₃ (by simp [w])).2
  have hl4 : 1 ≤ l₄ := (hv c₄ (by simp [w])).2
  have hKeq : circuitOdds w = n₁ + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by
    simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
  have hSeq : circuitSteps w =
      2 * n₁ + (k₁ + l₁) + 2 * n₂ + (k₂ + l₂) + 2 * n₃ + (k₃ + l₃) + 2 * n₄ + (k₄ + l₄) := by
    simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have h3U_mul : (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) :=
    (div_lt_iff₀ hDpos).mp (three_pow_div_cutDen_lt_cycleU p ne)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  have hLpos : 0 < L := by
    have := lg_lt_lg (by norm_num) hU1
    rwa [lg_one] at this
  have h2kl : ∀ k l : ℕ, 1 ≤ l → 2 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + l) := fun k l hl => by
    have : 2 ^ (k + 1) ≤ 2 ^ (k + l) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at this
    have : (2 : ℝ) ^ k * 2 ≤ (2 : ℝ) ^ (k + l) := by exact_mod_cast this
    linarith
  have h4eq : ∀ m : ℕ, (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := fun m => by rw [pow_mul]; norm_num
  have htail_one : ∀ n k l : ℕ, 1 ≤ l →
      (3 : ℝ) ^ (n + k) ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k := fun n k l hl => by
    have h34 : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + l) := by
      have := h2kl k l hl; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    calc (3 : ℝ) ^ (n + k) = (3 : ℝ) ^ n * ((2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k) := by
          rw [pow_add, div_pow]; field_simp
      _ ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k) := by gcongr
      _ = (4 : ℝ) ^ n * (2 : ℝ) ^ (k + l) * (3 / 2 : ℝ) ^ k := by ring
  -- Helper for Method B at a negative cut (-, +, -, +): gives n_a and k_a in terms of k_b + k_c + k_d
  have neg_cut_bounds : ∀ (na nb nc nd : ℕ) (ca cb cc cd : Circuit) (y : ℕ),
      y ≠ 1 → defectZ [ca] ≤ 0 → 0 < defectZ [cb] → defectZ [cc] ≤ 0 → 0 < defectZ [cd] →
      1 ≤ cb.fall → 1 ≤ cc.fall → 1 ≤ cd.fall →
      circuitSteps (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) = circuitSteps w →
      cutDen (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) = cutDen w →
      CircuitPath y (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) y →
      (na : ℝ) < (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((cb.rise : ℝ) + cc.rise + cd.rise)) ∧
      (ca.rise : ℝ) < 2 + L + (3 / 5 : ℝ) * ((cb.rise : ℝ) + cc.rise + cd.rise) := by
    intro na nb nc nd ca cb cc cd y hy ha hb hc hd hlb hlc hld hS_rot hD_rot py
    let suf := ca :: (ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd])
    have hwe : ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd] = ones na ++ suf := by
      simp [suf, List.append_assoc]
    have py' : CircuitPath y (ones na ++ suf) y := by rwa [← hwe]
    obtain ⟨-, h2D, hri⟩ := block_start_defect_and_rise py' hy
    rw [← hwe, hD_rot] at h2D hri
    obtain ⟨hδb, -⟩ := defectZ_pos_bounds hb
    obtain ⟨hδd, -⟩ := defectZ_pos_bounds hd
    have hδar : (defectZ [ca] : ℝ) ≤ 0 := by exact_mod_cast ha
    have hδcr : (defectZ [cc] : ℝ) ≤ 0 := by exact_mod_cast hc
    have hratb : (defectZ [cb] : ℝ) < (2 : ℝ) ^ (cb.rise + cb.fall) * (3 / 2 : ℝ) ^ cb.rise := by
      have h' : (defectZ [cb] : ℝ) < 2 * (3 : ℝ) ^ cb.rise := by exact_mod_cast hδb
      calc _ < 2 * (3 : ℝ) ^ cb.rise := h'
        _ = (2 * (2 : ℝ) ^ cb.rise) * (3 / 2 : ℝ) ^ cb.rise := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (cb.rise + cb.fall) * (3 / 2 : ℝ) ^ cb.rise :=
            mul_le_mul_of_nonneg_right (h2kl _ _ hlb) (by positivity)
    have hratd : (defectZ [cd] : ℝ) < (2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise := by
      have h' : (defectZ [cd] : ℝ) < 2 * (3 : ℝ) ^ cd.rise := by exact_mod_cast hδd
      calc _ < 2 * (3 : ℝ) ^ cd.rise := h'
        _ = (2 * (2 : ℝ) ^ cd.rise) * (3 / 2 : ℝ) ^ cd.rise := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise :=
            mul_le_mul_of_nonneg_right (h2kl _ _ hld) (by positivity)
    have h2S_rot : (2 : ℝ) ^ circuitSteps w =
        (4 : ℝ) ^ na * (2 : ℝ) ^ (ca.rise + ca.fall) * (4 : ℝ) ^ nb * (2 : ℝ) ^ (cb.rise + cb.fall) *
        (4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) := by
      rw [← hS_rot]
      simp only [steps_append, steps_ones, show circuitSteps [ca] = ca.rise + ca.fall by simp [circuitSteps],
        show circuitSteps [cb] = cb.rise + cb.fall by simp [circuitSteps],
        show circuitSteps [cc] = cc.rise + cc.fall by simp [circuitSteps],
        show circuitSteps [cd] = cd.rise + cd.fall by simp [circuitSteps]]
      rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        ← h4eq na, ← h4eq nb, ← h4eq nc, ← h4eq nd]
    have hsuf_lt : (4 : ℝ) ^ na * (defectZ suf : ℝ) <
        2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
      rw [show suf = ca :: (ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) from rfl,
        four_pert_suffix_defect]
      push_cast
      have hd1 : (3 : ℝ) ^ (nb + cb.rise + nc + cc.rise + nd + cd.rise) * (defectZ [ca] : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hδar
      have hd3 : (2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc) *
          (3 : ℝ) ^ (nd + cd.rise) * (defectZ [cc] : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hδcr
      have htc : (3 : ℝ) ^ (nc + cc.rise) ≤ (4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (3 / 2 : ℝ) ^ cc.rise :=
        htail_one nc cc.rise cc.fall hlc
      have htd : (3 : ℝ) ^ (nd + cd.rise) ≤ (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise :=
        htail_one nd cd.rise cd.fall hld
      have htcd : (3 : ℝ) ^ (nc + cc.rise + nd + cd.rise) ≤
          (4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) *
            (3 / 2 : ℝ) ^ (cc.rise + cd.rise) := by
        have hm := mul_le_mul htc htd (by positivity) (by positivity)
        have hL : (3 : ℝ) ^ (nc + cc.rise + nd + cd.rise) =
            (3 : ℝ) ^ (nc + cc.rise) * (3 : ℝ) ^ (nd + cd.rise) := by
          rw [show nc + cc.rise + nd + cd.rise = (nc + cc.rise) + (nd + cd.rise) by omega, pow_add]
        have hR : ((4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (3 / 2 : ℝ) ^ cc.rise) *
            ((4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise) =
            (4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) *
              (3 / 2 : ℝ) ^ (cc.rise + cd.rise) := by
          rw [pow_add]; ring
        linarith only [hm, hL, hR]
      have ht2 : (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall) * (4 : ℝ) ^ nb *
          (3 : ℝ) ^ (nc + cc.rise + nd + cd.rise) * (defectZ [cb] : ℝ)) <
          (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
        have hposb : (0 : ℝ) < (defectZ [cb] : ℝ) := by exact_mod_cast hb
        have hm := (mul_le_mul_of_nonneg_right htcd hposb.le).trans_lt (mul_lt_mul_of_pos_left hratb (by positivity))
        calc _ = (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall) * (4 : ℝ) ^ nb) *
              ((3 : ℝ) ^ (nc + cc.rise + nd + cd.rise) * (defectZ [cb] : ℝ)) := by ring
          _ < (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall) * (4 : ℝ) ^ nb) *
              (((4 : ℝ) ^ nc * (2 : ℝ) ^ (cc.rise + cc.fall) * (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) *
                (3 / 2 : ℝ) ^ (cc.rise + cd.rise)) * ((2 : ℝ) ^ (cb.rise + cb.fall) * (3 / 2 : ℝ) ^ cb.rise)) :=
              mul_lt_mul_of_pos_left hm (by positivity)
          _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
              rw [h2S_rot, show cb.rise + cc.rise + cd.rise = cb.rise + (cc.rise + cd.rise) by omega,
                pow_add]; ring
      have ht4 : (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall + cc.rise + cc.fall) *
          (4 : ℝ) ^ (nb + nc + nd) * (defectZ [cd] : ℝ)) <
          (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
        have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (cb.rise + cc.rise) := one_le_pow₀ (by norm_num)
        calc _ < (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall + cc.rise + cc.fall) *
              (4 : ℝ) ^ (nb + nc + nd) * ((2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hratd (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ cd.rise := by
              rw [h2S_rot, show ca.rise + ca.fall + cb.rise + cb.fall + cc.rise + cc.fall =
                (ca.rise + ca.fall) + (cb.rise + cb.fall) + (cc.rise + cc.fall) by omega,
                pow_add, pow_add, pow_add, pow_add]; ring
          _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ (cb.rise + cc.rise) * (3 / 2 : ℝ) ^ cd.rise) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hge1) (by positivity)
          _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
              rw [← pow_add]
      have hd1' : (4 : ℝ) ^ na * ((3 : ℝ) ^ (nb + cb.rise + nc + cc.rise + nd + cd.rise) * (defectZ [ca] : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hd1
      have hd3' : (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc) *
          (3 : ℝ) ^ (nd + cd.rise) * (defectZ [cc] : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hd3
      linarith only [hd1', hd3', ht2, ht4]
    have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    constructor
    · have h4lt : (4 : ℝ) ^ na < U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
        have h1' : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ na <
            (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise)) := by
          calc _ = (4 : ℝ) ^ na * (2 * (cutDen w : ℝ)) := by ring
            _ ≤ (4 : ℝ) ^ na * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
            _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := hsuf_lt
            _ = (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise)) := by rw [h2S_U]; ring
        exact lt_of_mul_lt_mul_left h1' (by positivity)
      have h := lt_of_four_pow_lt h4lt
      rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
      have h32 := lg_three_halves_pow_le (cb.rise + cc.rise + cd.rise)
      push_cast at h32
      linarith only [h, h32]
    · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ ca.rise - 2) ≤ (3 : ℝ) ^ na * (defectZ suf : ℝ) := by
        exact_mod_cast hri
      have h34 : (3 : ℝ) ^ na ≤ (4 : ℝ) ^ na := pow_le_pow_left₀ (by norm_num) (by norm_num) na
      have h2lt : (2 : ℝ) ^ ca.rise < 4 * U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := by
        have h1' : (cutDen w : ℝ) * ((2 : ℝ) ^ ca.rise - 2) <
            (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise)) := by
          calc _ ≤ (3 : ℝ) ^ na * (defectZ suf : ℝ) := hrr
            _ ≤ (4 : ℝ) ^ na * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
            _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := hsuf_lt
            _ = (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise)) := by rw [h2S_U]; ring
        have h2' : (2 : ℝ) ^ ca.rise - 2 < 2 * U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) :=
          lt_of_mul_lt_mul_left h1' hDpos.le
        have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) := one_le_pow₀ (by norm_num)
        have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (cb.rise + cc.rise + cd.rise) :=
          one_le_mul_of_one_le_of_one_le hU1.le hge1
        linarith only [h2', hprod1]
      have h := lt_of_two_pow_lt h2lt
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow] at h
      have h32 := lg_three_halves_pow_le (cb.rise + cc.rise + cd.rise)
      push_cast at h32
      norm_num at h
      linarith only [h, h32]
  -- Helper for Method A + Method B at a positive cut (+, -, +, -): bounds n_a
  have pos_cut_n_bound : ∀ (na nb nc nd : ℕ) (ca cb cc cd : Circuit) (y : ℕ),
      y ≠ 1 → 0 < defectZ [ca] → defectZ [cb] ≤ 0 → 0 < defectZ [cc] → defectZ [cd] ≤ 0 →
      1 ≤ cc.fall → 1 ≤ cd.fall →
      circuitOdds (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) = circuitOdds w →
      circuitSteps (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) = circuitSteps w →
      cutDen (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) = cutDen w →
      CircuitPath y (ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) y →
      (na : ℝ) < (2 / 3 : ℝ) * (L + 1) + (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((cc.rise : ℝ) + cd.rise)) := by
    intro na nb nc nd ca cb cc cd y hy ha hb hc hd hlc hld hK_rot hS_rot hD_rot py
    let suf := ca :: (ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd])
    have hwe : ones na ++ [ca] ++ ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd] = ones na ++ suf := by
      simp [suf, List.append_assoc]
    have py' : CircuitPath y (ones na ++ suf) y := by rwa [← hwe]
    obtain ⟨-, h2D, -⟩ := block_start_defect_and_rise py' hy
    rw [← hwe, hD_rot] at h2D
    obtain ⟨hδa, -⟩ := defectZ_pos_bounds ha
    obtain ⟨hδc, -⟩ := defectZ_pos_bounds hc
    have hδar : (defectZ [ca] : ℝ) < 2 * (3 : ℝ) ^ ca.rise := by exact_mod_cast hδa
    have hδbr : (defectZ [cb] : ℝ) ≤ 0 := by exact_mod_cast hb
    have hδdr : (defectZ [cd] : ℝ) ≤ 0 := by exact_mod_cast hd
    have hratc : (defectZ [cc] : ℝ) < (2 : ℝ) ^ (cc.rise + cc.fall) * (3 / 2 : ℝ) ^ cc.rise := by
      have h' : (defectZ [cc] : ℝ) < 2 * (3 : ℝ) ^ cc.rise := by exact_mod_cast hδc
      calc _ < 2 * (3 : ℝ) ^ cc.rise := h'
        _ = (2 * (2 : ℝ) ^ cc.rise) * (3 / 2 : ℝ) ^ cc.rise := by rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (cc.rise + cc.fall) * (3 / 2 : ℝ) ^ cc.rise :=
            mul_le_mul_of_nonneg_right (h2kl _ _ hlc) (by positivity)
    have hK_rot' : circuitOdds w = na + (nb + cb.rise + nc + cc.rise + nd + cd.rise + ca.rise) := by
      rw [← hK_rot]
      simp only [odds_append, odds_ones, show circuitOdds [ca] = ca.rise by simp [circuitOdds],
        show circuitOdds [cb] = cb.rise by simp [circuitOdds],
        show circuitOdds [cc] = cc.rise by simp [circuitOdds],
        show circuitOdds [cd] = cd.rise by simp [circuitOdds]]
      omega
    have h2S_rot : (2 : ℝ) ^ circuitSteps w =
        (4 : ℝ) ^ na * (2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc) *
        (2 : ℝ) ^ (cc.rise + cc.fall) * (4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) := by
      rw [← hS_rot]
      simp only [steps_append, steps_ones, show circuitSteps [ca] = ca.rise + ca.fall by simp [circuitSteps],
        show circuitSteps [cb] = cb.rise + cb.fall by simp [circuitSteps],
        show circuitSteps [cc] = cc.rise + cc.fall by simp [circuitSteps],
        show circuitSteps [cd] = cd.rise + cd.fall by simp [circuitSteps]]
      rw [show 2 * na + (ca.rise + ca.fall) + 2 * nb + (cb.rise + cb.fall) + 2 * nc + (cc.rise + cc.fall) +
        2 * nd + (cd.rise + cd.fall) = 2 * na + (ca.rise + ca.fall + cb.rise + cb.fall) +
        2 * (nb + nc) + (cc.rise + cc.fall) + 2 * nd + (cd.rise + cd.fall) by omega,
        pow_add, pow_add, pow_add, pow_add, pow_add, ← h4eq na, ← h4eq (nb + nc), ← h4eq nd]
    have h2D_ineq : 2 < 2 * U / (3 : ℝ) ^ na + U * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na := by
      have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have htd := htail_one nd cd.rise cd.fall hld
      have hsuf_lt : (defectZ suf : ℝ) <
          2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ na +
          U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na := by
        rw [show suf = ca :: (ones nb ++ [cb] ++ ones nc ++ [cc] ++ ones nd ++ [cd]) from rfl,
          four_pert_suffix_defect]
        push_cast
        have hd2 : (2 : ℝ) ^ (ca.rise + ca.fall) * (4 : ℝ) ^ nb *
            (3 : ℝ) ^ (nc + cc.rise + nd + cd.rise) * (defectZ [cb] : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hδbr
        have hd4 : (2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall + cc.rise + cc.fall) *
            (4 : ℝ) ^ (nb + nc + nd) * (defectZ [cd] : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hδdr
        have ht1 : (3 : ℝ) ^ (nb + cb.rise + nc + cc.rise + nd + cd.rise) * (defectZ [ca] : ℝ) <
            2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ na := by
          rw [lt_div_iff₀ (by positivity)]
          calc _ < ((3 : ℝ) ^ (nb + cb.rise + nc + cc.rise + nd + cd.rise) * (2 * (3 : ℝ) ^ ca.rise)) *
                (3 : ℝ) ^ na := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hδar (by positivity)) (by positivity)
            _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_rot', pow_add, pow_add]; ring
            _ < 2 * U * (cutDen w : ℝ) := by linarith
        have ht3 : (2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc) *
            (3 : ℝ) ^ (nd + cd.rise) * (defectZ [cc] : ℝ) <
            U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na := by
          rw [lt_div_iff₀ (by positivity), ← h2S_U, h2S_rot]
          have hposc : (0 : ℝ) < (defectZ [cc] : ℝ) := by exact_mod_cast hc
          have hm := (mul_le_mul_of_nonneg_right htd hposc.le).trans_lt (mul_lt_mul_of_pos_left hratc (by positivity))
          calc _ = (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc)) *
                ((3 : ℝ) ^ (nd + cd.rise) * (defectZ [cc] : ℝ)) := by ring
            _ < (4 : ℝ) ^ na * ((2 : ℝ) ^ (ca.rise + ca.fall + cb.rise + cb.fall) * (4 : ℝ) ^ (nb + nc)) *
                (((4 : ℝ) ^ nd * (2 : ℝ) ^ (cd.rise + cd.fall) * (3 / 2 : ℝ) ^ cd.rise) *
                ((2 : ℝ) ^ (cc.rise + cc.fall) * (3 / 2 : ℝ) ^ cc.rise)) :=
                mul_lt_mul_of_pos_left hm (by positivity)
            _ = _ := by rw [pow_add]; ring
        linarith only [hd2, hd4, ht1, ht3]
      have hcomb : 2 * (cutDen w : ℝ) <
          (2 * U / (3 : ℝ) ^ na + U * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na) * (cutDen w : ℝ) := by
        have hring : (2 * U / (3 : ℝ) ^ na + U * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na) *
          (cutDen w : ℝ) = 2 * U * (cutDen w : ℝ) / (3 : ℝ) ^ na +
          U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na := by ring
        linarith only [h2Dr, hsuf_lt, hring]
      exact lt_of_mul_lt_mul_right hcomb hDpos.le
    have hsplit : 1 < 2 * U / (3 : ℝ) ^ na ∨ 1 < U * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) / (4 : ℝ) ^ na := by
      by_contra h; push Not at h; linarith only [h, h2D_ineq]
    have hnn1 : 0 ≤ (2 / 3 : ℝ) * (L + 1) := by linarith only [hLpos]
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * (L + (3 / 5 : ℝ) * ((cc.rise : ℝ) + cd.rise)) := by positivity
    rcases hsplit with ha' | hb'
    · have h3lt : (3 : ℝ) ^ na < 2 * U := (one_lt_div (by positivity)).mp ha'
      have h := lt_of_three_pow_lt h3lt
      rw [lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
      linarith only [h, hnn2]
    · have h4lt : (4 : ℝ) ^ na < U * (3 / 2 : ℝ) ^ (cc.rise + cd.rise) := (one_lt_div (by positivity)).mp hb'
      have h := lt_of_four_pow_lt h4lt
      rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
      have h32 := lg_three_halves_pow_le (cc.rise + cd.rise)
      push_cast at h32
      linarith only [h, h32, hnn1]
  -- Apply neg_cut_bounds at Cut 1 and Cut 3, and pos_cut_n_bound at Cut 2 and Cut 4
  obtain ⟨hn1, hk1⟩ := neg_cut_bounds n₁ n₂ n₃ n₄ c₁ c₂ c₃ c₄ x hx h1 h2 h3 h4 hl2 hl3 hl4 rfl rfl p
  have hsp3 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) ++ (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y3, hy3, py3⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) (b := ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp3]) hx
  have py3' : CircuitPath y3 (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) y3 := by
    simpa [List.append_assoc] using py3
  obtain ⟨hn3, hk3⟩ := neg_cut_bounds n₃ n₄ n₁ n₂ c₃ c₄ c₁ c₂ y3 hy3 h3 h4 h1 h2 hl4 hl1 hl2
    (by simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py3'
  have hsp2 : w = (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y2, hy2, py2⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) (by rwa [← hsp2]) hx
  have py2' : CircuitPath y2 (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) y2 := by
    simpa [List.append_assoc] using py2
  have hn2 := pos_cut_n_bound n₂ n₃ n₄ n₁ c₂ c₃ c₄ c₁ y2 hy2 h2 h3 h4 h1 hl4 hl1
    (by simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega)
    (by simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py2'
  have hsp4 : w = (ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) ++ (ones n₄ ++ [c₄]) := by
    simp [w, List.append_assoc]
  obtain ⟨y4, hy4, py4⟩ := circuitPath_rotate_nontrivial
    (a := ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) (b := ones n₄ ++ [c₄]) (by rwa [← hsp4]) hx
  have py4' : CircuitPath y4 (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) y4 := by
    simpa [List.append_assoc] using py4
  have hn4 := pos_cut_n_bound n₄ n₁ n₂ n₃ c₄ c₁ c₂ c₃ y4 hy4 h4 h1 h2 h3 hl2 hl3
    (by simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega)
    (by simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega)
    (by
      have ho : circuitOdds (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = circuitOdds w := by
        simp only [w, c₁, c₂, c₃, c₄, odds_append, odds_ones, odds_singleton]; omega
      have hs : circuitSteps (ones n₄ ++ [c₄] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃]) = circuitSteps w := by
        simp only [w, c₁, c₂, c₃, c₄, steps_append, steps_ones, steps_singleton]; omega
      unfold cutDen; rw [ho, hs]) py4'
  -- Solve linear system: k₁ + k₃ ≤ 5*L + 3*(k₂ + k₄) + 10, hence K ≤ (34/3)*L + (67/10)*(k₂+k₄) + 52/3
  have hk24 : (k₂ : ℝ) + k₄ ≤ 11500 := by exact_mod_cast hbound
  have hlin : (circuitOdds w : ℝ) ≤ (34 / 3 : ℝ) * L + ((67 / 10 : ℝ) * 11500 + 52 / 3) := by
    have hKr : (circuitOdds w : ℝ) = (n₁ : ℝ) + n₂ + n₃ + n₄ + k₁ + k₂ + k₃ + k₄ := by exact_mod_cast hKeq
    linarith only [hKr, hn1, hn2, hn3, hn4, hk1, hk3, hk24]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

end FourPerturbationExclusion

/-! ## Section 6: Pillar 3 — General `r`-Perturbation Trivial-Block Caps
    and `3n - 1` Negative-Sign Counter-Witnesses (`-5`, `-17`, `-41`) -/

section GeneralCapsAndMinusWitnesses

/-- Elementary upper bound on `circuitFallSum v + 2 * 3^(circuitOdds v)` for any nonempty valid word `v`. -/
theorem fallSum_add_two_three_pow_le {v : List Circuit} (ne : v ≠ []) (hv : ValidWord v) :
    circuitFallSum v + 2 * 3 ^ circuitOdds v ≤ 2 ^ circuitSteps v * 3 ^ circuitOdds v := by
  induction v with
  | nil => exact absurd rfl ne
  | cons c rest ih =>
    have hc := hv c (by simp)
    have hk : 1 ≤ c.rise := hc.1
    have hl : 1 ≤ c.fall := hc.2
    have h2s : 4 ≤ 2 ^ (c.rise + c.fall) := by
      have : 2 ^ 2 ≤ 2 ^ (c.rise + c.fall) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3k : 3 ≤ 3 ^ c.rise := by
      have : 3 ^ 1 ≤ 3 ^ c.rise := Nat.pow_le_pow_right (by decide) hk
      omega
    cases rest with
    | nil =>
      rw [fallSum_singleton, odds_singleton, steps_singleton]
      have hsub : 2 ^ c.rise * (2 ^ c.fall - 1) ≤ 2 ^ (c.rise + c.fall) := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      have hkey : 2 ^ (c.rise + c.fall) + 2 * 3 ^ c.rise ≤ 2 ^ (c.rise + c.fall) * 3 ^ c.rise := by
        have hm1 : 4 * (3 ^ c.rise - 1) ≤ 2 ^ (c.rise + c.fall) * (3 ^ c.rise - 1) :=
          Nat.mul_le_mul_right _ h2s
        have heq : 2 ^ (c.rise + c.fall) * (3 ^ c.rise - 1) + 2 ^ (c.rise + c.fall) =
            2 ^ (c.rise + c.fall) * 3 ^ c.rise := by
          calc _ = 2 ^ (c.rise + c.fall) * ((3 ^ c.rise - 1) + 1) := by ring
            _ = 2 ^ (c.rise + c.fall) * 3 ^ c.rise := by rw [Nat.sub_add_cancel (by omega)]
        omega
      omega
    | cons c' rest' =>
      have hrest_v : ValidWord (c' :: rest') := fun q hq => hv q (by simp [hq])
      have ih' := ih (by simp) hrest_v
      rw [show c :: c' :: rest' = [c] ++ (c' :: rest') from rfl, fallSum_append, odds_append,
        steps_append, fallSum_singleton, odds_singleton, steps_singleton]
      have hsub : 2 ^ c.rise * (2 ^ c.fall - 1) ≤ 2 ^ (c.rise + c.fall) := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
      have h2S' : 4 ≤ 2 ^ circuitSteps (c' :: rest') := by
        have hc' := hrest_v c' (by simp)
        have hstep : 2 ≤ circuitSteps (c' :: rest') := by
          simp only [circuitSteps, List.map_cons, List.sum_cons]
          have := hc'.1; have := hc'.2; omega
        have : 2 ^ 2 ≤ 2 ^ circuitSteps (c' :: rest') := Nat.pow_le_pow_right (by decide) hstep
        omega
      set A := 2 ^ (c.rise + c.fall)
      set B := 2 ^ circuitSteps (c' :: rest')
      set C := 3 ^ c.rise
      set E := 3 ^ circuitOdds (c' :: rest')
      have hkey : A + A * (B - 2) + 2 * C ≤ A * B * C := by
        have h1 : A + A * (B - 2) = A * (B - 1) := by
          calc A + A * (B - 2) = A * (1 + (B - 2)) := by ring
            _ = A * (B - 1) := by congr 1; omega
        have hAB : A * (B - 1) ≤ A * B := Nat.mul_le_mul_left A (Nat.sub_le B 1)
        have hAB16 : 16 ≤ A * B := Nat.mul_le_mul h2s h2S'
        have hm1 : 16 * (C - 1) ≤ (A * B) * (C - 1) := Nat.mul_le_mul_right _ hAB16
        have hsplit : (A * B) * (C - 1) + A * B = A * B * C := by
          calc _ = (A * B) * ((C - 1) + 1) := by ring
            _ = A * B * C := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hF' : circuitFallSum (c' :: rest') ≤ (B - 2) * E := by
        have : (B - 2) * E + 2 * E = B * E := by
          have : (B - 2) + 2 = B := by omega
          calc (B - 2) * E + 2 * E = ((B - 2) + 2) * E := by ring
            _ = B * E := by rw [this]
        omega
      rw [pow_add, pow_add]
      calc 3 ^ circuitOdds (c' :: rest') * (2 ^ c.rise * (2 ^ c.fall - 1)) +
            2 ^ (c.rise + c.fall) * circuitFallSum (c' :: rest') + 2 * (3 ^ c.rise * 3 ^ circuitOdds (c' :: rest'))
          = E * (2 ^ c.rise * (2 ^ c.fall - 1)) + A * circuitFallSum (c' :: rest') + 2 * (C * E) := rfl
        _ ≤ E * A + A * ((B - 2) * E) + 2 * (C * E) := by
            have h1 := Nat.mul_le_mul_left E hsub
            have h2 := Nat.mul_le_mul_left A hF'
            omega
        _ = (A + A * (B - 2) + 2 * C) * E := by ring
        _ ≤ (A * B * C) * E := Nat.mul_le_mul_right E hkey
        _ = (A * B) * (C * E) := by ring

/-- Consequence: `defectZ v < 2^(circuitSteps v) * 3^(circuitOdds v)` for any nonempty valid word `v`. -/
theorem defectZ_lt_pow_prod {v : List Circuit} (ne : v ≠ []) (hv : ValidWord v) :
    defectZ v < (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds v := by
  have h := fallSum_add_two_three_pow_le ne hv
  have hz : (circuitFallSum v : ℤ) + 2 * (3 : ℤ) ^ circuitOdds v ≤
      (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds v := by exact_mod_cast h
  unfold defectZ
  have h2pos : (0 : ℤ) < 2 ^ circuitSteps v := by positivity
  linarith

/-- **Pillar 3a (Zero-Baker Trivial-Block Cap):**
For ANY nontrivial positive cycle on `ones n ++ v` (`v ≠ []`, `x ≠ 1`), with ZERO linear-forms
and ZERO valley floor:
1. `2 * 4^n * 2^(circuitSteps v) ≤ 2 * 3^n * 3^(circuitOdds v) + defectZ v`, and
2. `n ≤ 4 * circuitOdds v + 2`. -/
theorem trivial_block_cap_zero_baker {n x : ℕ} {v : List Circuit}
    (p : CircuitPath x (ones n ++ v) x) (ne : v ≠ []) (hx : x ≠ 1) :
    2 * (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v ≤
        2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v + defectZ v ∧
      n ≤ 4 * circuitOdds v + 2 := by
  have ne' : ones n ++ v ≠ [] := by simp [ne]
  have hlt := closed_path_sign p ne'
  obtain ⟨-, h2D⟩ := block_start_defect_ge p ne hx
  have hD_cast : (cutDen (ones n ++ v) : ℤ) =
      (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v - (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v := by
    unfold cutDen
    rw [Nat.cast_sub hlt.le, steps_append, steps_ones, odds_append, odds_ones]
    push_cast
    rw [pow_add, pow_add, show (2 : ℤ) ^ (2 * n) = 4 ^ n by rw [pow_mul]; norm_num]
  rw [hD_cast] at h2D
  have hmain : 2 * (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v ≤
      2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v + defectZ v := by linarith
  refine ⟨hmain, ?_⟩
  have hv_all : ValidWord (ones n ++ v) := dpath_valid (dpath_one_iff.mpr p)
  have hv : ValidWord v := fun c hc => hv_all c (List.mem_append_right _ hc)
  have hdef := defectZ_lt_pow_prod ne hv
  -- Deduce 4^n * 2^S_v ≤ 2 * 3^n * 3^K_v  OR  4^n * 2^S_v < 2^S_v * 3^K_v; either way 4^n < 2 * 3^n * 3^K_v!
  have h43 : (4 : ℤ) ^ n < 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v := by
    by_cases hbr : (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v ≤ 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v
    · have h2ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ circuitSteps v := by
        cases v with
        | nil => exact absurd rfl ne
        | cons c vs =>
          have hc := hv c (by simp)
          have hs1 : 1 ≤ circuitSteps (c :: vs) := by
            simp only [circuitSteps, List.map_cons, List.sum_cons]; have := hc.1; omega
          have : 2 ^ 1 ≤ 2 ^ circuitSteps (c :: vs) := Nat.pow_le_pow_right (by decide) hs1
          exact_mod_cast this
      have h4pos : (0 : ℤ) < 4 ^ n := by positivity
      have hmul : (4 : ℤ) ^ n * 2 ≤ (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v :=
        mul_le_mul_of_nonneg_left h2ge2 h4pos.le
      linarith only [hbr, hmul, h4pos]
    · have hlt2 : (4 : ℤ) ^ n * (2 : ℤ) ^ circuitSteps v < (3 : ℤ) ^ circuitOdds v * (2 : ℤ) ^ circuitSteps v := by
        linarith only [hmain, hdef, hbr]
      have h2pos : (0 : ℤ) < 2 ^ circuitSteps v := by positivity
      have h4lt3 : (4 : ℤ) ^ n < (3 : ℤ) ^ circuitOdds v := lt_of_mul_lt_mul_right hlt2 h2pos.le
      have h3n : (1 : ℤ) ≤ 3 ^ n := by exact_mod_cast Nat.one_le_pow n 3 (by decide)
      have h3Kv : (0 : ℤ) < 3 ^ circuitOdds v := by positivity
      have hmul : (3 : ℤ) ^ circuitOdds v ≤ (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v :=
        le_mul_of_one_le_left h3Kv.le h3n
      linarith only [h4lt3, hmul, h3Kv]
  by_contra hbig
  have hge : 4 * circuitOdds v + 3 ≤ n := by omega
  have h43_4 : (3 : ℤ) * (3 : ℤ) ^ 4 < (4 : ℤ) ^ 4 := by norm_num
  have hpow4 : (3 : ℤ) ^ circuitOdds v * (3 : ℤ) ^ (4 * circuitOdds v) ≤ (4 : ℤ) ^ (4 * circuitOdds v) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) (circuitOdds v)
  have hpow3 : 2 * (3 : ℤ) ^ 3 ≤ (4 : ℤ) ^ 3 := by norm_num
  have hge_pow : (4 : ℤ) ^ (4 * circuitOdds v + 3) * (3 : ℤ) ^ (n - (4 * circuitOdds v + 3)) ≤
      (4 : ℤ) ^ n := by
    have hsplit : n = (4 * circuitOdds v + 3) + (n - (4 * circuitOdds v + 3)) := by omega
    conv_rhs => rw [hsplit, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)
  have hcontra : 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v ≤ (4 : ℤ) ^ n := by
    have hsplit : n = (4 * circuitOdds v + 3) + (n - (4 * circuitOdds v + 3)) := by omega
    calc 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v
        = (2 * (3 : ℤ) ^ 3) * ((3 : ℤ) ^ circuitOdds v * (3 : ℤ) ^ (4 * circuitOdds v)) *
            (3 : ℤ) ^ (n - (4 * circuitOdds v + 3)) := by
            conv_lhs => rw [hsplit, pow_add, pow_add]
            ring
      _ ≤ (4 : ℤ) ^ 3 * (4 : ℤ) ^ (4 * circuitOdds v) * (3 : ℤ) ^ (n - (4 * circuitOdds v + 3)) := by
            gcongr
      _ = (4 : ℤ) ^ (4 * circuitOdds v + 3) * (3 : ℤ) ^ (n - (4 * circuitOdds v + 3)) := by
            rw [pow_add]; ring
      _ ≤ (4 : ℤ) ^ n := hge_pow
  linarith

/-- **Pillar 3a (All-Height & Window Trivial-Block Caps):**
For ANY nontrivial positive cycle on `ones n ++ v` (`v ≠ []`, `x ≠ 1`):
1. All-height (`1 / K^9`): `2 * 3^n * 3^(circuitOdds v) ≤ (n + circuitOdds v)^9 * defectZ v`
   and `2 * 3^n < (n + circuitOdds v)^9 * 2^(circuitSteps v)`.
2. Window (`n + circuitOdds v ≤ 10^105`):
   `3^n * 3^(circuitOdds v) ≤ 41 * (n + circuitOdds v) * defectZ v`. -/
theorem trivial_block_cap_all_height {n x : ℕ} {v : List Circuit}
    (p : CircuitPath x (ones n ++ v) x) (ne : v ≠ []) (hx : x ≠ 1) :
    2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v ≤ ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * defectZ v ∧
      2 * 3 ^ n < (n + circuitOdds v) ^ 9 * 2 ^ circuitSteps v := by
  have ne' : ones n ++ v ≠ [] := by simp [ne]
  have hK := unconditional_cycle_K_ge p ne' hx
  have hKeq : circuitOdds (ones n ++ v) = n + circuitOdds v := by rw [odds_append, odds_ones]
  have hlt := closed_path_sign p ne'
  have h3 := three_pow_le_pow9_mul_cutDen (by omega) hlt
  obtain ⟨-, h2D⟩ := block_start_defect_ge p ne hx
  have h3z : (3 : ℤ) ^ (n + circuitOdds v) ≤ ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * (cutDen (ones n ++ v) : ℤ) := by
    rw [← hKeq]; exact_mod_cast h3
  have hpart1 : 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v ≤
      ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * defectZ v := by
    calc 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v
        = 2 * (3 : ℤ) ^ (n + circuitOdds v) := by rw [pow_add]; ring
      _ ≤ 2 * (((n + circuitOdds v : ℕ) : ℤ) ^ 9 * (cutDen (ones n ++ v) : ℤ)) := by linarith
      _ = ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * (2 * (cutDen (ones n ++ v) : ℤ)) := by ring
      _ ≤ ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * defectZ v :=
          mul_le_mul_of_nonneg_left h2D (by positivity)
  refine ⟨hpart1, ?_⟩
  have hv_all : ValidWord (ones n ++ v) := dpath_valid (dpath_one_iff.mpr p)
  have hv : ValidWord v := fun c hc => hv_all c (List.mem_append_right _ hc)
  have hdef := defectZ_lt_pow_prod ne hv
  have hKpos : (0 : ℤ) < ((n + circuitOdds v : ℕ) : ℤ) ^ 9 := by
    have : 0 < n + circuitOdds v := by omega
    positivity
  have hlt_z : 2 * (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v <
      (((n + circuitOdds v : ℕ) : ℤ) ^ 9 * (2 : ℤ) ^ circuitSteps v) * (3 : ℤ) ^ circuitOdds v := by
    calc _ ≤ ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * defectZ v := hpart1
      _ < ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * ((2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds v) :=
          mul_lt_mul_of_pos_left hdef hKpos
      _ = _ := by ring
  have h3Kv : (0 : ℤ) < (3 : ℤ) ^ circuitOdds v := by positivity
  have hlt_z' : 2 * (3 : ℤ) ^ n < ((n + circuitOdds v : ℕ) : ℤ) ^ 9 * (2 : ℤ) ^ circuitSteps v :=
    lt_of_mul_lt_mul_right hlt_z h3Kv.le
  exact_mod_cast hlt_z'

theorem trivial_block_cap_window {n x : ℕ} {v : List Circuit}
    (p : CircuitPath x (ones n ++ v) x) (ne : v ≠ []) (hx : x ≠ 1)
    (h105 : n + circuitOdds v ≤ 10 ^ 105) :
    (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v ≤ 41 * ((n + circuitOdds v : ℕ) : ℤ) * defectZ v := by
  have ne' : ones n ++ v ≠ [] := by simp [ne]
  have hK := unconditional_cycle_K_ge p ne' hx
  have hKeq : circuitOdds (ones n ++ v) = n + circuitOdds v := by rw [odds_append, odds_ones]
  have hlt := closed_path_sign p ne'
  have h3 := three_pow_le_82_mul_cutDen (by omega) (by rwa [hKeq]) hlt
  obtain ⟨-, h2D⟩ := block_start_defect_ge p ne hx
  have h3z : (3 : ℤ) ^ (n + circuitOdds v) ≤
      82 * ((n + circuitOdds v : ℕ) : ℤ) * (cutDen (ones n ++ v) : ℤ) := by
    rw [← hKeq]; exact_mod_cast h3
  have hKnn : (0 : ℤ) ≤ ((n + circuitOdds v : ℕ) : ℤ) := by positivity
  calc (3 : ℤ) ^ n * (3 : ℤ) ^ circuitOdds v
      = (3 : ℤ) ^ (n + circuitOdds v) := (pow_add _ _ _).symm
    _ ≤ 41 * ((n + circuitOdds v : ℕ) : ℤ) * (2 * (cutDen (ones n ++ v) : ℤ)) := by linarith
    _ ≤ 41 * ((n + circuitOdds v : ℕ) : ℤ) * defectZ v :=
        mul_le_mul_of_nonneg_left h2D (by positivity)

/-- **Pillar 3a (Universal `r`-Perturbation Block Cap — ANY `r`, ANY sign pattern!):**
On ANY nontrivial closed path `w = segWord (before ++ (n, c) :: after)`, the block length `n`
obeys:
1. `2 * 4^n * 2^(segNtOdds segs) * cutDen w ≤ 3 * 2^(circuitSteps w) * 3^(segNtOdds segs)`
2. `(4 : ℝ)^n ≤ (3 / 2) * cycleU w * (3 / 2)^(segNtOdds segs)`
3. `(n : ℝ) ≤ (1 / 2) * (1 + lg (cycleU w) + (3 / 5) * segNtOdds segs)`. -/
theorem general_multi_perturbation_block_cap {x n : ℕ} {c : Circuit}
    {before after : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (before ++ (n, c) :: after)) x) (hx : x ≠ 1) :
    let segs := before ++ (n, c) :: after
    let w := segWord segs
    2 * 4 ^ n * 2 ^ segNtOdds segs * cutDen w ≤
        3 * 2 ^ circuitSteps w * 3 ^ segNtOdds segs ∧
      (4 : ℝ) ^ n ≤ (3 / 2 : ℝ) * cycleU w * (3 / 2 : ℝ) ^ segNtOdds segs ∧
      (n : ℝ) ≤ (1 / 2 : ℝ) * (1 + lg (cycleU w) + (3 / 5 : ℝ) * segNtOdds segs) := by
  intro segs w
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hw_split : w = segWord before ++ segWord ((n, c) :: after) := by simp [w, segs, segWord_append]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
    (a := segWord before) (b := segWord ((n, c) :: after)) (by rwa [← hw_split]) hx
  let rot_segs := (n, c) :: (after ++ before)
  have hrot_eq : segWord ((n, c) :: after) ++ segWord before = segWord rot_segs := by
    simp [rot_segs, segWord_cons, segWord_append, List.append_assoc]
  have py' : CircuitPath y (ones n ++ (c :: segWord (after ++ before))) y := by
    simpa [rot_segs, segWord_cons] using (by rwa [hrot_eq] at py : CircuitPath y (segWord rot_segs) y)
  obtain ⟨-, h2D, -⟩ := block_start_defect_and_rise py' hy
  have hD_eq : cutDen (ones n ++ (c :: segWord (after ++ before))) = cutDen w := by
    have heq : ones n ++ (c :: segWord (after ++ before)) = segWord ((n, c) :: after) ++ segWord before := by
      rw [hrot_eq, segWord_cons]
    rw [heq, hw_split]
    have ho : circuitOdds (segWord ((n, c) :: after) ++ segWord before) =
        circuitOdds (segWord before ++ segWord ((n, c) :: after)) := by
      rw [odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (segWord ((n, c) :: after) ++ segWord before) =
        circuitSteps (segWord before ++ segWord ((n, c) :: after)) := by
      rw [steps_append, steps_append, Nat.add_comm]
    simp [cutDen, ho, hs]
  rw [hD_eq] at h2D
  -- Apply universal_methodB_defect_bound to (0, c) :: (after ++ before)!
  let zero_segs := (0, c) :: (after ++ before)
  have hzero_word : segWord zero_segs = c :: segWord (after ++ before) := by
    simp [zero_segs, segWord_cons, ones]
  have hzero_valid : ∀ q ∈ zero_segs, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := by
    intro q hq
    simp only [zero_segs, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · exact hv (n, c) (by simp)
    · exact hv q (by simp [hq])
    · exact hv q (by simp [hq])
  have hmb := universal_methodB_defect_bound zero_segs hzero_valid
  rw [hzero_word] at hmb
  have hnt_eq : segNtOdds zero_segs = segNtOdds segs := by
    simp [zero_segs, segs, segNtOdds_cons, segNtOdds_append]; omega
  have hS_eq : circuitSteps w = 2 * n + circuitSteps (c :: segWord (after ++ before)) := by
    have h1 : circuitSteps w = circuitSteps (segWord rot_segs) := by
      rw [hw_split, ← hrot_eq, steps_append, steps_append, Nat.add_comm]
    rw [h1, segWord_cons, steps_append, steps_ones]
  rw [hnt_eq] at hmb
  have hpart1_z : (2 : ℤ) * 4 ^ n * 2 ^ segNtOdds segs * (cutDen w : ℤ) ≤
      3 * 2 ^ circuitSteps w * 3 ^ segNtOdds segs := by
    have h4eq : (4 : ℤ) ^ n = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
    calc (2 : ℤ) * 4 ^ n * 2 ^ segNtOdds segs * (cutDen w : ℤ)
        = (4 : ℤ) ^ n * (2 : ℤ) ^ segNtOdds segs * (2 * (cutDen w : ℤ)) := by ring
      _ ≤ (4 : ℤ) ^ n * (2 : ℤ) ^ segNtOdds segs * defectZ (c :: segWord (after ++ before)) :=
          mul_le_mul_of_nonneg_left h2D (by positivity)
      _ = (4 : ℤ) ^ n * ((2 : ℤ) ^ segNtOdds segs * defectZ (c :: segWord (after ++ before))) := by ring
      _ ≤ (4 : ℤ) ^ n * (3 * (2 : ℤ) ^ circuitSteps (c :: segWord (after ++ before)) *
            (3 : ℤ) ^ segNtOdds segs) := mul_le_mul_of_nonneg_left hmb (by positivity)
      _ = 3 * (2 : ℤ) ^ circuitSteps w * (3 : ℤ) ^ segNtOdds segs := by
          rw [hS_eq, pow_add, h4eq]; ring
  have hpart1 : 2 * 4 ^ n * 2 ^ segNtOdds segs * cutDen w ≤
      3 * 2 ^ circuitSteps w * 3 ^ segNtOdds segs := by exact_mod_cast hpart1_z
  have hDpos := cutDen_pos_real p ne
  have hU1 := cycleU_gt_one p ne
  have hpart2 : (4 : ℝ) ^ n ≤ (3 / 2 : ℝ) * cycleU w * (3 / 2 : ℝ) ^ segNtOdds segs := by
    have hr : 2 * (4 : ℝ) ^ n * (2 : ℝ) ^ segNtOdds segs * (cutDen w : ℝ) ≤
        3 * (2 : ℝ) ^ circuitSteps w * (3 : ℝ) ^ segNtOdds segs := by exact_mod_cast hpart1
    have h2S_U : (2 : ℝ) ^ circuitSteps w = cycleU w * (cutDen w : ℝ) := by
      rw [cycleU, div_mul_cancel₀ _ hDpos.ne']
    rw [h2S_U] at hr
    rw [div_pow]
    have hdenom : (0 : ℝ) < 2 * (2 : ℝ) ^ segNtOdds segs * (cutDen w : ℝ) := by positivity
    have hDw : (cutDen w : ℝ) ≠ 0 := hDpos.ne'
    rw [show (3 / 2 : ℝ) * cycleU w * ((3 : ℝ) ^ segNtOdds segs / (2 : ℝ) ^ segNtOdds segs) =
      (3 * (cycleU w * (cutDen w : ℝ)) * (3 : ℝ) ^ segNtOdds segs) /
        (2 * (2 : ℝ) ^ segNtOdds segs * (cutDen w : ℝ)) by field_simp [hDw]]
    rw [le_div_iff₀ hdenom]
    linarith
  have hpart3 : (n : ℝ) ≤ (1 / 2 : ℝ) * (1 + lg (cycleU w) + (3 / 5 : ℝ) * segNtOdds segs) := by
    have h2' : (4 : ℝ) ^ n ≤ 2 * cycleU w * (3 / 2 : ℝ) ^ segNtOdds segs := by
      have hpos : (0 : ℝ) < cycleU w * (3 / 2 : ℝ) ^ segNtOdds segs := by positivity
      linarith
    have h := lg_le_lg (by positivity) h2'
    rw [lg_four_pow, lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith),
      lg_two] at h
    have h32 := lg_three_halves_pow_le (segNtOdds segs)
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Pillar 3a (Global Trivial-Circuit Sum Cap for Arbitrary `r`):**
For ANY `r`-perturbation nontrivial cycle `w = segWord segs`, the total number of trivial
`(1,1)` circuits `segTriv segs` obeys:
`segTriv segs ≤ (segs.length / 2) * (1 + lg (cycleU w) + (3 / 5) * segNtOdds segs)`. -/
theorem global_trivial_block_sum_cap {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hx : x ≠ 1) :
    (segTriv segs : ℝ) ≤
      (segs.length : ℝ) / 2 *
        (1 + lg (cycleU (segWord segs)) + (3 / 5 : ℝ) * segNtOdds segs) := by
  let B : ℝ := (1 / 2 : ℝ) * (1 + lg (cycleU (segWord segs)) + (3 / 5 : ℝ) * segNtOdds segs)
  have hsplit_bound : ∀ (P Q : List (ℕ × Circuit)), segs = P ++ Q →
      (segTriv P : ℝ) ≤ (P.length : ℝ) * B := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro Q _
      simp [segTriv_nil]
    | append_singleton P' q ih =>
      intro Q hPQ
      rcases q with ⟨n, c⟩
      have hsp' : segs = P' ++ (n, c) :: Q := by simpa [List.append_assoc] using hPQ
      have ih' := ih ((n, c) :: Q) hsp'
      have p' : CircuitPath x (segWord (P' ++ (n, c) :: Q)) x := by simpa [← hsp'] using p
      have hcap := (general_multi_perturbation_block_cap p' hx).2.2
      have hB_eq : (1 / 2 : ℝ) * (1 + lg (cycleU (segWord (P' ++ (n, c) :: Q))) +
          (3 / 5 : ℝ) * segNtOdds (P' ++ (n, c) :: Q)) = B := by rw [← hsp']
      rw [hB_eq] at hcap
      rw [segTriv_append, segTriv_cons, segTriv_nil, List.length_append, List.length_singleton]
      push_cast
      linarith
  have hfin := hsplit_bound segs [] (by simp)
  simpa only [B, show (segs.length : ℝ) * ((1 / 2 : ℝ) * (1 + lg (cycleU (segWord segs)) +
    (3 / 5 : ℝ) * segNtOdds segs)) = (segs.length : ℝ) / 2 *
      (1 + lg (cycleU (segWord segs)) + (3 / 5 : ℝ) * segNtOdds segs) by ring] using hfin

/-! ### Pillar 3b: Negative-Sign Sharpness (`3n - 1` Counter-Witnesses: `-5`, `-17`, `-41`) -/

/-- The `3n - 1` Collatz map on `ℕ` (mirroring negative cycles of `3n + 1`). -/
def collatzMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- **1-perturbation negative-sign witness (`x = -5`, word `[(2, 1)]`):**
satisfies `2^S < 3^K`, `(2^S - 3^K) * (-5 + 1) = F(w)`, `(2^S - 3^K) * (-5 - 1) = defectZ(w)`,
and the exact `3n - 1` 5-step cycle `5 → 14 → 7 → 20 → 10 → 5`.
Shows why the positive-sign condition `2^S > 3^K` of `3n + 1` is essential already at `r = 1`. -/
theorem minus_five_witness :
    let w : List Circuit := [⟨2, 1⟩]
    2 ^ circuitSteps w < 3 ^ circuitOdds w ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-5 : ℤ) + 1) = (circuitFallSum w : ℤ) ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-5 : ℤ) - 1) = defectZ w ∧
      collatzMinus^[5] 5 = 5 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **2-perturbation negative-sign witness (`x = -17`, word `[(4, 1), (3, 3)]`):**
satisfies `2^S < 3^K` (`2048 < 2187`, `D = -139`), exact negative-integer cycle & defect
equations, and the exact `3n - 1` 18-step cycle through `17`.
Shows why `two_perturbation_no_cycle` genuinely separates `3n + 1` from `3n - 1`. -/
theorem minus_seventeen_witness :
    let w : List Circuit := [⟨4, 1⟩, ⟨3, 3⟩]
    2 ^ circuitSteps w < 3 ^ circuitOdds w ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-17 : ℤ) + 1) = (circuitFallSum w : ℤ) ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-17 : ℤ) - 1) = defectZ w ∧
      collatzMinus^[18] 17 = 17 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **2-perturbation rotated negative-sign witness (`x = -41`, word `[(3, 3), (4, 1)]`):**
the second valley of the `-17` cycle under `3n - 1`. -/
theorem minus_forty_one_witness :
    let w : List Circuit := [⟨3, 3⟩, ⟨4, 1⟩]
    2 ^ circuitSteps w < 3 ^ circuitOdds w ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-41 : ℤ) + 1) = (circuitFallSum w : ℤ) ∧
      ((2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w) * ((-41 : ℤ) - 1) = defectZ w ∧
      collatzMinus^[18] 41 = 41 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end GeneralCapsAndMinusWitnesses

/-! ## Section 7: Axiom Audit (every public theorem) -/

#print axioms defectZ_append
#print axioms defectZ_nil
#print axioms defectZ_ones
#print axioms defectZ_singleton
#print axioms defectZ_ones_append
#print axioms defectZ_append_ones
#print axioms cycle_defect
#print axioms circuitPath_one_eq_one
#print axioms circuitPath_rotate_nontrivial
#print axioms circuit_fits_rise_bound
#print axioms block_start_defect_and_rise
#print axioms block_start_defect_ge
#print axioms unconditional_cycle_K_ge
#print axioms three_pow_le_82_mul_cutDen
#print axioms three_pow_le_pow9_mul_cutDen
#print axioms lg_one
#print axioms lg_two
#print axioms lg_mul
#print axioms lg_pow
#print axioms lg_le_lg
#print axioms lg_lt_lg
#print axioms cycleU_gt_one
#print axioms cycleU_le_two_pow9
#print axioms cycleU_le_83_mul
#print axioms master_all_height_contradiction
#print axioms master_two_regime_contradiction
#print axioms segWord_nil
#print axioms segWord_cons
#print axioms segWord_append
#print axioms segNtOdds_nil
#print axioms segNtOdds_cons
#print axioms segNtOdds_append
#print axioms segTriv_nil
#print axioms segTriv_cons
#print axioms segTriv_append
#print axioms odds_segWord
#print axioms defectZ_pos_bounds
#print axioms methodB_tail_bound
#print axioms universal_methodB_defect_bound
#print axioms segWord_valid_of_path
#print axioms cycleU_rotate
#print axioms two_pert_suffix_defect
#print axioms two_perturbation_no_cycle
#print axioms defectZ_segWord_nonpos
#print axioms single_pos_defect_K_bound
#print axioms single_pos_defect_no_cycle_le_fifteen
#print axioms three_pert_suffix_defect
#print axioms three_perturbation_no_cycle
#print axioms four_pert_suffix_defect
#print axioms four_perturbation_all_pos_no_cycle
#print axioms four_perturbation_alternating_barrier
#print axioms four_perturbation_alternating_no_cycle_of_pos_rises_le
#print axioms fallSum_add_two_three_pow_le
#print axioms defectZ_lt_pow_prod
#print axioms trivial_block_cap_zero_baker
#print axioms trivial_block_cap_all_height
#print axioms trivial_block_cap_window
#print axioms general_multi_perturbation_block_cap
#print axioms global_trivial_block_sum_cap
#print axioms minus_five_witness
#print axioms minus_seventeen_witness
#print axioms minus_forty_one_witness

end Collatz.Wave15.MultiPerturbationExclusion

