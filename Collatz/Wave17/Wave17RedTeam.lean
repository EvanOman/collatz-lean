/-
Wave 17F: adversarial red-team of Wave 17 (`17A`–`17E`) and the Wave 18 elimination filter.

No unsoundness was found in Wave 17: every flagship is kernel-checked against the frozen
`Collatz.step` / `Collatz.iter` with the standard axioms only.  The findings below are about
*reach*: which hypotheses can never be met, where each engine stops, and which results are
not specific to `3n + 1`.

Strike 1 — the 72-circuit exclusion (17B) and the raw floor `6,174,023,680` (17D).
  * `frozen_definitions_pinned`, `trivial_cycle_satisfies_flagship_hypotheses`,
    `flagship_hypotheses_nonvacuous`: zero drift from the frozen statement and non-vacuous
    hypotheses (the trivial cycle meets them at every length `1 ≤ m ≤ 72` and hits `x = 1`).
  * `raw_floor_frozen_form`, `conjecture_iff_above_floor`, `non_convergent_orbit_ge_floor`,
    `seventy_two_anchored_to_frozen_iter`, `frozen_short_period_reaches_one`: the two
    flagships restated purely in terms of `Collatz.iter`.
  * `logGap_q19_enclosure`, `logGap_q21_enclosure`, `tail_budget_table`,
    `corridor_shard_scaling_wall`: the next positive convergent
    `q_21 = (6,586,818,670, 10,439,860,591)` enters the corridor at `m = 74` (the 17D budget
    gate holds with tail `6` and fails with tail `7`), with a linear form `10.46×` smaller
    than that of `q_19`, hence a valley window more than ten times wider.

Strike 2 — the Raney engine (17C/17D) and the multi-swap corridor bounds (17C/17E).
  * `raney_logarithmic_r_ceiling`, `raney_r_ceiling_nat`,
    `raney_admissible_r_blind_to_flat_corridor`, `raney_ceiling_190537_exact`,
    `raney_ceiling_barina_exact`: the Raney criterion can only succeed for
    `r ≤ 2 log₂ (K₀ + 1) + 1`; the exact ceilings are `r = 17` at `K₀ = 190,537` and
    `r = 43` at `K₀ = 72,057,431,991`, and no admissible `r` reaches a flat corridor word.
  * `christoffel_neg_v_gap_lt`, `multi_swap_size_bounds_hold_unconditionally`,
    `christoffel_twoOne_lt_balance`, `band_flat_multi_swap_silent_on_convergents`,
    `multi_swap_unbalanced_v_hypotheses_unsatisfiable`,
    `one_swap_unbalanced_v_hypotheses_unsatisfiable`: on EVERY positive-sign Christoffel
    pair the size bounds of 17E hold strictly with the band and prefix hypotheses deleted,
    so the "unbalanced `v`" exclusions of 17C and 17E have unsatisfiable hypotheses.
  * `multi_swap_unbalanced_v_class_has_nonpositive_sign`,
    `one_swap_unbalanced_u_class_has_nonpositive_sign`: the "unbalanced" no-cycle theorems
    use the cycle hypothesis only through its sign; the classes they exclude contain no
    positive-sign word.
  * `convergent_pairs_are_silent`: the pairs at `q_5`, `q_13`, `q_19`, `q_21` are genuine
    members of the silent class.

Strike 3 — escaping orbits (17E Pillar 2) against the control maps `5n + 1` and `3n - 1`.
  * `ctlStep`, `ctlIter`, `CtlFits`, `CtlPath`, `ctlDefect`: the family `(d + 2) n + 1`
    (`d = 1` is frozen `Collatz.step`, `d = 3` is `5n + 1`), with `CtlFits.iter_eq`
    anchoring circuits to the map and `ctlFits_one_iff` identifying `d = 1` with `Circuit.Fits`.
  * `no_expanding_periodic_tail_ctl`, `unbounded_valleys_inf_pos_defect_ctl`,
    `unbounded_valleys_not_eventually_periodic_ctl`: the three structural theorems of 17E,
    proved once for every odd `d`; `escape_structure_from_generic` recovers the 17E
    statements at `d = 1`.
  * `five_n_plus_one_escape_analogs`, `three_n_plus_one_specific_ingredient`,
    `three_n_minus_one_expanding_periodic_tail`: the analogues hold verbatim for `5n + 1`,
    the only `3n + 1`-specific ingredient is the raw floor, and the 2-adic obstruction is
    false in form for `3n - 1`.

Imports only targeted, already-built modules.
-/

import Collatz.Wave17.MultiSwapCorridorAndEscapeDensity

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Collatz.Wave17F

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave12.RedTeam Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord StripSig StripFlat countOneOne countTwoOne flatDefectWeight
  flat_signature_bijection cutDenZ)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16D (trivial_word_path fixed_q_blind_to_flat_corridor segPosCount)
open Collatz.Wave8A (effectiveRiseBudget)
open Collatz.Wave17.GlobalSixPertAndStripSwaps
open Collatz.Wave17.SeventyTwoExcluded
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave17.MultiSwapCorridorAndEscapeDensity

/-! ## Strike 1 — the 72-circuit exclusion and the raw floor, against the frozen statement -/

section Strike1

private theorem iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold Collatz.step
    split <;> omega

/-- **Drift guard.** The objects used by the Wave 17 flagships are the frozen ones: the step
is `n / 2` or `3 n + 1`, iteration is by recursion on the step, and the conjecture is the
statement that every positive integer reaches `1`. -/
theorem frozen_definitions_pinned :
    (∀ n, Collatz.step n = if n % 2 = 0 then n / 2 else 3 * n + 1) ∧
    (∀ n, Collatz.iter 0 n = n) ∧
    (∀ k n, Collatz.iter (k + 1) n = Collatz.iter k (Collatz.step n)) ∧
    (Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, Collatz.iter k n = 1) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, Iff.rfl⟩

/-- **Non-vacuity of the 17B flagship.** `CircuitPath 1 [⟨1, 1⟩] 1` satisfies every hypothesis
of `seventy_two_circuits_excluded`, and the conclusion `x = 1` is attained; on the frozen
clock this is the cycle `1 → 4 → 2 → 1`. -/
theorem trivial_cycle_satisfies_flagship_hypotheses :
    CircuitPath 1 [⟨1, 1⟩] 1 ∧ ([⟨1, 1⟩] : List Circuit) ≠ [] ∧
      ([⟨1, 1⟩] : List Circuit).length ≤ 72 ∧ circuitTicks [⟨1, 1⟩] = 3 ∧
      Collatz.iter 3 1 = 1 := by
  refine ⟨trivial_word_path (fun c hc => List.mem_singleton.mp hc), by simp, by simp, rfl, ?_⟩
  decide

/-- **Non-vacuity at every length.** For each `1 ≤ m` (in particular each `m ≤ 72`) the
all-`(1, 1)` word of length `m` is a nonempty closed circuit path at `1`. -/
theorem flagship_hypotheses_nonvacuous (m : ℕ) (hm : 1 ≤ m) :
    ∃ cs : List Circuit, cs.length = m ∧ cs ≠ [] ∧ CircuitPath 1 cs 1 ∧
      Collatz.iter (circuitTicks cs) 1 = 1 := by
  have hp : CircuitPath 1 (List.replicate m (⟨1, 1⟩ : Circuit)) 1 :=
    trivial_word_path (fun c hc => List.eq_of_mem_replicate hc)
  refine ⟨List.replicate m ⟨1, 1⟩, List.length_replicate, ?_, hp, hp.iter_eq⟩
  intro h
  have := congrArg List.length h
  simp at this
  omega

/-- **The 17D raw floor in frozen form.** -/
theorem raw_floor_frozen_form :
    ∀ n : ℕ, 0 < n → n < 6174023680 → ∃ k : ℕ, Collatz.iter k n = 1 :=
  fun _ hn hlt => raw_floor_6174023680 hn hlt

/-- The frozen conjecture is equivalent to convergence above the certified floor. -/
theorem conjecture_iff_above_floor :
    Collatz.Conjecture ↔ ∀ n : ℕ, 6174023680 ≤ n → ∃ k : ℕ, Collatz.iter k n = 1 := by
  constructor
  · intro h n hn
    exact h n (by omega)
  · intro h n hn
    rcases Nat.lt_or_ge n 6174023680 with hlt | hge
    · exact raw_floor_frozen_form n hn hlt
    · exact h n hge

/-- Every positive orbit that never reaches `1` stays at or above the floor forever. -/
theorem non_convergent_orbit_ge_floor {n : ℕ} (hn : 0 < n)
    (hnon : ∀ k, Collatz.iter k n ≠ 1) : ∀ j, 6174023680 ≤ Collatz.iter j n := by
  intro j
  by_contra hlt
  obtain ⟨t, ht⟩ := raw_floor_frozen_form (Collatz.iter j n) (iter_pos hn j) (by omega)
  exact hnon (j + t) (by rw [iter_add, ht])

/-- Positive sign forces `19 K < 12 S` (because `2^19 < 3^12`). -/
theorem pos_sign_ratio {S K : ℕ} (h : 3 ^ K < 2 ^ S) : 19 * K < 12 * S := by
  by_contra hle
  have hle' : 12 * S ≤ 19 * K := by omega
  have h1 : (3 ^ K) ^ 12 < (2 ^ S) ^ 12 := Nat.pow_lt_pow_left h (by decide)
  have h2 : (2 : ℕ) ^ (12 * S) ≤ 2 ^ (19 * K) := Nat.pow_le_pow_right (by decide) hle'
  have h3 : ((2 : ℕ) ^ 19) ^ K ≤ (3 ^ 12) ^ K := Nat.pow_le_pow_left (by decide) K
  rw [← pow_mul, ← pow_mul] at h1
  rw [← pow_mul, ← pow_mul] at h3
  rw [Nat.mul_comm S 12] at h1
  rw [Nat.mul_comm K 12] at h1
  omega

/-- **Both Wave 17 flagships on the frozen clock.** A positive periodic point of
`Collatz.iter` either reaches `1`, or its orbit decomposes into at least `73` circuits with
at least `190,537` odd steps, has period at least `492,221`, and never drops below
`6,174,023,680`. -/
theorem seventy_two_anchored_to_frozen_iter {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hcyc : Collatz.iter p n = n) :
    (∃ k, Collatz.iter k n = 1) ∨
    (∃ i v cs, i < p ∧ v = Collatz.iter i n ∧ CircuitPath v cs v ∧ circuitTicks cs = p ∧
      73 ≤ cs.length ∧ 190537 ≤ circuitOdds cs ∧ 492221 ≤ p ∧
      ∀ j, 6174023680 ≤ Collatz.iter j n) := by
  by_cases h : ∃ k, Collatz.iter k n = 1
  · exact Or.inl h
  · right
    have hnon : ∀ k, Collatz.iter k n ≠ 1 := fun k hk => h ⟨k, hk⟩
    obtain ⟨i, v, cs, hi, hv, -, hpath, hticks, hlen⟩ :=
      collatz_no_nontrivial_cycle_le_72_circuits hn hp hcyc hnon
    have hne : cs ≠ [] := by
      intro e
      rw [e] at hlen
      simp at hlen
    have hv1 : v ≠ 1 := by
      rw [hv]
      exact hnon i
    have hK := unconditional_min_odds_ge_190537 hpath hne hv1
    have hsign := pos_sign_ratio (closed_path_sign hpath hne)
    have ht := circuitTicks_eq cs
    exact ⟨i, v, cs, hi, hv, hpath, hticks, hlen, hK, by omega,
      non_convergent_orbit_ge_floor hn hnon⟩

/-- Every positive periodic point with period below `492,221` reaches `1`. -/
theorem frozen_short_period_reaches_one {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hcyc : Collatz.iter p n = n) (hlt : p < 492221) : ∃ k, Collatz.iter k n = 1 := by
  rcases seventy_two_anchored_to_frozen_iter hn hp hcyc with h | ⟨_, _, _, _, _, _, _, _, _, h, _⟩
  · exact h
  · omega

/-- Thirty certified digits of `log 2` and `log 3`. -/
private theorem log23_enclosure_30 :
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

/-- The linear form of `q_19 = (397,573,379, 630,138,897)` lies in
`(59584, 59585) / 2^49`. -/
theorem logGap_q19_enclosure :
    (59584 : ℝ) < 2 ^ 49 * logGap 630138897 397573379 ∧
      2 ^ 49 * logGap 630138897 397573379 < (59585 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_30
  unfold logGap
  norm_num at h2lo h2hi h3lo h3hi ⊢
  constructor <;> linarith

/-- The linear form of `q_21 = (6,586,818,670, 10,439,860,591)` lies in
`(5698, 5699) / 2^49`: positive, and `10.46×` smaller than that of `q_19`. -/
theorem logGap_q21_enclosure :
    (5698 : ℝ) < 2 ^ 49 * logGap 10439860591 6586818670 ∧
      2 ^ 49 * logGap 10439860591 6586818670 < (5699 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_30
  unfold logGap
  norm_num at h2lo h2hi h3lo h3hi ⊢
  constructor <;> linarith

/-- A uniform valley floor `N` on a closed path satisfies `N · logGap < m`. -/
theorem uniform_valley_floor_lt_circuits_div_gap {x N : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v) :
    (N : ℝ) * logGap (circuitSteps cs) (circuitOdds cs) < cs.length := by
  have h := reciprocal_gap_le_of_floor p ne hN floor
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [lt_div_iff₀ hN'] at h
  linarith

/-- On a closed path with the exponents of `q_21`, a uniform valley floor `N` is only
constrained by `5698 N < 2^49 m`: at `m = 74` every floor up to `2^42` survives. -/
theorem q21_uniform_floor_bound {x N : ℕ} {cs : List Circuit}
    (p : CircuitPath x cs x) (ne : cs ≠ []) (hN : 0 < N)
    (floor : ∀ v ∈ circuitValleys x cs, N ≤ v)
    (hK : circuitOdds cs = 6586818670) (hS : circuitSteps cs = 10439860591) :
    N * 5698 < cs.length * 2 ^ 49 := by
  have h := uniform_valley_floor_lt_circuits_div_gap p ne hN floor
  rw [hK, hS] at h
  have hg := logGap_q21_enclosure.1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (N : ℝ) * 5698 < N * (2 ^ 49 * logGap 10439860591 6586818670) :=
    mul_lt_mul_of_pos_left hg hN'
  have h2 : (N : ℝ) * 5698 < (cs.length : ℝ) * 2 ^ 49 := by nlinarith
  exact_mod_cast h2

/-- The 17B/17D tail budgets `13200 + (384768080 + effectiveRiseBudget k 225089410)` for
`k = 4, …, 13` trailing circuits (`66, …, 75` circuits after the prefix). -/
theorem tail_budget_table :
    13200 + (384768080 + effectiveRiseBudget 4 225089410) = 2378084666 ∧
    13200 + (384768080 + effectiveRiseBudget 5 225089410) = 3727634698 ∧
    13200 + (384768080 + effectiveRiseBudget 6 225089410) = 5834167777 ∧
    13200 + (384768080 + effectiveRiseBudget 7 225089410) = 9122287163 ∧
    13200 + (384768080 + effectiveRiseBudget 8 225089410) = 14280333535 ∧
    13200 + (384768080 + effectiveRiseBudget 9 225089410) = 22331606205 ∧
    13200 + (384768080 + effectiveRiseBudget 10 225089410) = 34898959638 ∧
    13200 + (384768080 + effectiveRiseBudget 11 225089410) = 54613265638 ∧
    13200 + (384768080 + effectiveRiseBudget 12 225089410) = 85385624317 ∧
    13200 + (384768080 + effectiveRiseBudget 13 225089410) = 133418664960 := by
  decide +kernel

/-- **Corridor-shard scaling wall.**
1. The budget gate that confines a 73-circuit cycle to the single exponent pair `q_19`
   holds with six trailing circuits and FAILS with seven: at `m = 74` the pair `q_21`
   is no longer excluded by the rise budget.
2. `q_21` has positive sign, with linear form below `5699 / 2^49` against more than
   `59584 / 2^49` for `q_19`.
3. The reciprocal window therefore leaves a uniform valley floor of `2^42` open for `q_21`
   at `m = 74`, while for `q_19` at `m = 73` it already closes at `2^40`.
4. The `2^84` counting charge used for `q_19` has slack exactly `52` at `m = 73` and
   fails at `m = 74`. -/
theorem corridor_shard_scaling_wall :
    (13200 + (384768080 + effectiveRiseBudget 6 225089410) < 6586818670 ∧
      6586818670 ≤ 13200 + (384768080 + effectiveRiseBudget 7 225089410)) ∧
    (0 < logGap 10439860591 6586818670 ∧
      2 ^ 49 * logGap 10439860591 6586818670 < (5699 : ℝ) ∧
      (59584 : ℝ) < 2 ^ 49 * logGap 630138897 397573379) ∧
    ((2 : ℝ) ^ 42 * logGap 10439860591 6586818670 < 74 ∧
      (73 : ℝ) < 2 ^ 40 * logGap 630138897 397573379) ∧
    (73 * 84 + 61 * 6517495 + 52 = 397573379 ∧ 397573379 < 74 * 84 + 61 * 6517495) := by
  obtain ⟨a21, b21⟩ := logGap_q21_enclosure
  obtain ⟨a19, _⟩ := logGap_q19_enclosure
  refine ⟨by decide +kernel, ⟨?_, b21, a19⟩, ⟨?_, ?_⟩, by decide⟩
  · have : (0 : ℝ) < 2 ^ 49 * logGap 10439860591 6586818670 := by linarith
    exact (mul_pos_iff_of_pos_left (by positivity)).mp this
  · nlinarith
  · nlinarith

end Strike1

/-! ## Strike 2 — the Raney ceiling and the silence of the multi-swap corridor bounds -/

section Strike2

/-- On the diagonal `q = r` the self-damped Raney slope dominates `(65/41)^r - 1`. -/
theorem raneySD_A_diag_ge (r : ℕ) : (65 / 41 : ℝ) ^ r - 1 ≤ raneySD_A r r := by
  unfold raneySD_A
  have h1 : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  linarith

private theorem raneySD_A_diag_nonneg (r : ℕ) : 0 ≤ raneySD_A r r := by
  have := raneySD_A_diag_ge r
  have h1 : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  linarith

private theorem raneySD_B_diag_nonneg {r C : ℕ} (hC : 2 ≤ C) : 0 ≤ raneySD_B r r C := by
  have hA := raneySD_A_diag_nonneg r
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : 0 ≤ raneySD_A r r * ((C : ℝ) - 41 / 24) := mul_nonneg hA (by linarith)
  have h2 : (0 : ℝ) ≤ (6518 / 4345 * (41 / 24) - 2173 / 4345 : ℝ) * (r : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg r)
  unfold raneySD_B
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  linarith

/-- **The Raney criterion has a logarithmic ceiling.** The check `L · A(r, r) + B(r, r, C) < K₀`
used by `raney_all_sign_classes_no_cycle_le_17` (with `L ≥ 1`, `C ≥ 2`) can only succeed when
`(65/41)^r < K₀ + 1`, hence `2^r < (K₀ + 1)^2`: the largest excludable `r` is
`O(log K₀)`. -/
theorem raney_logarithmic_r_ceiling {K₀ L : ℝ} {r C : ℕ} (hL : 1 ≤ L) (hC : 2 ≤ C)
    (hadm : L * raneySD_A r r + raneySD_B r r C < K₀) :
    (65 / 41 : ℝ) ^ r < K₀ + 1 ∧ (2 : ℝ) ^ r < (K₀ + 1) ^ 2 := by
  have hA := raneySD_A_diag_ge r
  have hA0 := raneySD_A_diag_nonneg r
  have hB := raneySD_B_diag_nonneg (r := r) hC
  have hLA : raneySD_A r r ≤ L * raneySD_A r r := by nlinarith
  have h1 : (65 / 41 : ℝ) ^ r < K₀ + 1 := by linarith
  refine ⟨h1, ?_⟩
  have hpos : (0 : ℝ) < (65 / 41 : ℝ) ^ r := by positivity
  have he : ((65 / 41 : ℝ) ^ r) ^ 2 = ((65 / 41 : ℝ) ^ 2) ^ r := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : (2 : ℝ) ^ r ≤ ((65 / 41 : ℝ) ^ r) ^ 2 := by
    rw [he]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
  have h3 : ((65 / 41 : ℝ) ^ r) ^ 2 < (K₀ + 1) ^ 2 := pow_lt_pow_left₀ h1 hpos.le (by norm_num)
  linarith

/-- Natural-number form of the ceiling: `r ≤ 2 log₂ (K₀ + 1) + 1`. -/
theorem raney_r_ceiling_nat {K₀ r C : ℕ} {L : ℝ} (hL : 1 ≤ L) (hC : 2 ≤ C)
    (hadm : L * raneySD_A r r + raneySD_B r r C < (K₀ : ℝ)) :
    2 ^ r < (K₀ + 1) ^ 2 ∧ r ≤ 2 * Nat.log 2 (K₀ + 1) + 1 := by
  have h := (raney_logarithmic_r_ceiling hL hC hadm).2
  have hn : 2 ^ r < (K₀ + 1) ^ 2 := by exact_mod_cast h
  refine ⟨hn, ?_⟩
  have hlog : K₀ + 1 < 2 ^ (Nat.log 2 (K₀ + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h4 : (K₀ + 1) ^ 2 < (2 ^ (Nat.log 2 (K₀ + 1) + 1)) ^ 2 :=
    Nat.pow_lt_pow_left hlog (by decide)
  rw [← pow_mul] at h4
  have h5 : r < (Nat.log 2 (K₀ + 1) + 1) * 2 :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp (hn.trans h4)
  omega

private theorem poly_le_pow : ∀ r : ℕ, 10 ≤ r → (41 * r + 98) ^ 2 ≤ 289 * 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by ring
    rw [h2]
    nlinarith [ih, hr]

/-- Every `r` below the logarithmic ceiling satisfies `41 r + 81 < 17 K₀`. -/
theorem raney_ceiling_blind_inequality {K₀ r : ℕ} (hK₀ : 27 ≤ K₀)
    (h : 2 ^ r < (K₀ + 1) ^ 2) : 41 * r + 81 < 17 * K₀ := by
  by_contra hcon
  rcases Nat.lt_or_ge r 10 with hr | hr
  · omega
  · have key := poly_le_pow r hr
    have h1 : 17 * (K₀ + 1) ≤ 41 * r + 98 := by omega
    have h2 : (17 * (K₀ + 1)) ^ 2 ≤ (41 * r + 98) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (17 * (K₀ + 1)) ^ 2 = 289 * (K₀ + 1) ^ 2 := by ring
    omega

/-- **The Raney engine never reaches the flat corridor.** If the Raney criterion succeeds
at `(r, K₀)`, then every segmentation of every flat word below the upper strip edge with at
least `K₀` odd steps has MORE than `r` positive-defect segments — so the `r`-perturbation
exclusion says nothing about it. -/
theorem raney_admissible_r_blind_to_flat_corridor {K₀ r C : ℕ} {L : ℝ} (hK₀ : 27 ≤ K₀)
    (hL : 1 ≤ L) (hC : 2 ≤ C) (hadm : L * raneySD_A r r + raneySD_B r r C < (K₀ : ℝ))
    {w : List Circuit} (hw : FlatWord w)
    (hs : 3 * 2 ^ circuitSteps w ≤ 4 * 3 ^ circuitOdds w) (hK : K₀ ≤ circuitOdds w)
    {segs : List (ℕ × Circuit)} (h : segWord segs = w) :
    r < segPosCount segs ∧ r < segs.length := by
  have hb := raney_ceiling_blind_inequality hK₀ (raney_r_ceiling_nat hL hC hadm).1
  have hq := fixed_q_blind_to_flat_corridor r hw hs (by omega) h
  have hle : segPosCount segs ≤ segs.length := List.countP_le_length
  exact ⟨hq, hq.trans_le hle⟩

/-- The criterion is monotone in the slope constant `L` and the carry constant `C`. -/
theorem raney_criterion_mono {r : ℕ} {L L' : ℝ} {C C' : ℕ} (hL : L ≤ L') (hC : C ≤ C') :
    L * raneySD_A r r + raneySD_B r r C ≤ L' * raneySD_A r r + raneySD_B r r C' := by
  have hA := raneySD_A_diag_nonneg r
  have hC' : (C : ℝ) ≤ C' := by exact_mod_cast hC
  have h1 := mul_le_mul_of_nonneg_right hL hA
  have h2 := mul_le_mul_of_nonneg_left hC' hA
  unfold raneySD_B
  linarith

/-- The criterion is monotone along the diagonal `q = r`. -/
theorem raney_diag_criterion_mono {r r' : ℕ} {L : ℝ} {C : ℕ} (hr : r ≤ r') (hL : 0 ≤ L)
    (hC : 2 ≤ C) :
    L * raneySD_A r r + raneySD_B r r C ≤ L * raneySD_A r' r' + raneySD_B r' r' C := by
  have hA : raneySD_A r r ≤ raneySD_A r' r' := by
    unfold raneySD_A
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hp : (65 / 41 : ℝ) ^ r ≤ (65 / 41 : ℝ) ^ r' := pow_le_pow_right₀ (by norm_num) hr
    linarith
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hr' : (r : ℝ) ≤ r' := by exact_mod_cast hr
  have h1 := mul_le_mul_of_nonneg_left hA hL
  have h2 := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ (C : ℝ) - 41 / 24)
  unfold raneySD_B
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  linarith

/-- **Exact Raney ceiling at the unconditional floor `K₀ = 190,537`: `r = 17`.**
The criterion passes at `r = 17` with the constants of 17D (`L = 24`, `C = 6`) and fails at
`r = 18` for the smallest admissible constants (`2^23 < 83 · 190537 < 2^24` forces
`L ≥ 24`; `2^5 < 2 · 19 ≤ 2^6` forces `C ≥ 6`). -/
theorem raney_ceiling_190537_exact :
    24 * raneySD_A 17 17 + raneySD_B 17 17 6 < 190537 ∧
    (190537 : ℝ) < 24 * raneySD_A 18 18 + raneySD_B 18 18 6 ∧
    (2 ^ 23 < 83 * 190537 ∧ 83 * 190537 < 2 ^ 24) ∧
    (2 ^ 5 < 2 * (18 + 1) ∧ 2 * (18 + 1) ≤ 2 ^ 6) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold raneySD_B raneySD_A; norm_num
  · unfold raneySD_B raneySD_A; norm_num

/-- No choice of admissible constants rescues any `r ≥ 18` at `K₀ = 190,537`. -/
theorem raney_fails_above_17_at_190537 {r C : ℕ} {L : ℝ} (hr : 18 ≤ r) (hL : 24 ≤ L)
    (hC : 6 ≤ C) : (190537 : ℝ) < L * raneySD_A r r + raneySD_B r r C :=
  calc (190537 : ℝ) < 24 * raneySD_A 18 18 + raneySD_B 18 18 6 := raney_ceiling_190537_exact.2.1
    _ ≤ L * raneySD_A 18 18 + raneySD_B 18 18 C := raney_criterion_mono hL hC
    _ ≤ L * raneySD_A r r + raneySD_B r r C :=
        raney_diag_criterion_mono hr (by linarith) (by omega)

/-- **Exact Raney ceiling at the Barina-level floor `K₀ = 72,057,431,991`: `r = 43`.**
Even granting `RawFloor 71`, the criterion passes at `r = 43` and fails at `r = 44` for the
smallest admissible constants (`2^42 < 83 K₀ < 2^43` forces `L ≥ 43`;
`2^6 < 2 · 45 ≤ 2^7` forces `C ≥ 7`). -/
theorem raney_ceiling_barina_exact :
    43 * raneySD_A 43 43 + raneySD_B 43 43 7 < 72057431991 ∧
    (72057431991 : ℝ) < 43 * raneySD_A 44 44 + raneySD_B 44 44 7 ∧
    (2 ^ 42 < 83 * 72057431991 ∧ 83 * 72057431991 < 2 ^ 43) ∧
    (2 ^ 6 < 2 * (44 + 1) ∧ 2 * (44 + 1) ≤ 2 ^ 7) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · unfold raneySD_B raneySD_A; norm_num
  · unfold raneySD_B raneySD_A; norm_num

/-- No choice of admissible constants rescues any `r ≥ 44` at the Barina-level floor. -/
theorem raney_fails_above_43_at_barina {r C : ℕ} {L : ℝ} (hr : 44 ≤ r) (hL : 43 ≤ L)
    (hC : 7 ≤ C) : (72057431991 : ℝ) < L * raneySD_A r r + raneySD_B r r C :=
  calc (72057431991 : ℝ) < 43 * raneySD_A 44 44 + raneySD_B 44 44 7 :=
        raney_ceiling_barina_exact.2.1
    _ ≤ L * raneySD_A 44 44 + raneySD_B 44 44 C := raney_criterion_mono hL hC
    _ ≤ L * raneySD_A r r + raneySD_B r r C :=
        raney_diag_criterion_mono hr (by linarith) (by omega)

private theorem standardPair_counts_ge {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

private theorem standardPair_flatWord {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : FlatWord (u ++ v) := by
  induction h with
  | base =>
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Or.inl (List.mem_singleton.mp h1)
    · exact Or.inr (List.mem_singleton.mp h2)
  | left _ ih =>
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with h1 | h2 | h3
    · exact ih c (List.mem_append.mpr (Or.inl h1))
    · exact ih c (List.mem_append.mpr (Or.inl h2))
    · exact ih c (List.mem_append.mpr (Or.inr h3))
  | right _ ih =>
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (h1 | h2) | h3
    · exact ih c (List.mem_append.mpr (Or.inl h1))
    · exact ih c (List.mem_append.mpr (Or.inr h2))
    · exact ih c (List.mem_append.mpr (Or.inr h3))

/-- Unimodularity against the whole word: `S(u ++ v) · K(v) = K(u ++ v) · S(v) + 1`. -/
theorem christoffel_unimodular_word {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    circuitSteps (u ++ v) * circuitOdds v = circuitOdds (u ++ v) * circuitSteps v + 1 := by
  have h := standardFlatPair_unimodular huv
  rw [odds_append, steps_append, Nat.add_mul, Nat.add_mul, h]
  ring

/-- Bernoulli step: `S · K_v = K · S_v + 1` and `3^K < 2^S` force
`K · (3^{K_v} - 2^{S_v}) < 2^{S_v}`. -/
private theorem bernoulli_gap {K S Kv Sv : ℕ} (hKv : 0 < Kv) (huni : S * Kv = K * Sv + 1)
    (hlt : 3 ^ K < 2 ^ S) : (K : ℤ) * ((3 : ℤ) ^ Kv - 2 ^ Sv) < 2 ^ Sv := by
  have hpow : (3 ^ Kv) ^ K < 2 * (2 ^ Sv) ^ K := by
    calc (3 ^ Kv) ^ K = (3 ^ K) ^ Kv := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (2 ^ S) ^ Kv := Nat.pow_lt_pow_left hlt (by omega)
      _ = 2 ^ (K * Sv + 1) := by rw [← pow_mul, huni]
      _ = 2 * (2 ^ Sv) ^ K := by rw [pow_succ, ← pow_mul, Nat.mul_comm Sv K]; ring
  rcases le_or_gt ((3 : ℤ) ^ Kv) (2 ^ Sv) with hle | hgt
  · have hK0 : (0 : ℤ) ≤ K := Int.natCast_nonneg K
    have h1 : (K : ℤ) * ((3 : ℤ) ^ Kv - 2 ^ Sv) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
    have h2 : (0 : ℤ) < 2 ^ Sv := by positivity
    linarith
  · have hb : (0 : ℝ) < (2 : ℝ) ^ Sv := by positivity
    have hgtR : (2 : ℝ) ^ Sv < (3 : ℝ) ^ Kv := by exact_mod_cast hgt
    have ht0 : 0 ≤ ((3 : ℝ) ^ Kv - 2 ^ Sv) / 2 ^ Sv := div_nonneg (by linarith) hb.le
    have hbern := one_add_mul_le_pow
      (by linarith : (-2 : ℝ) ≤ ((3 : ℝ) ^ Kv - 2 ^ Sv) / 2 ^ Sv) K
    have h1t : 1 + ((3 : ℝ) ^ Kv - 2 ^ Sv) / 2 ^ Sv = (3 : ℝ) ^ Kv / 2 ^ Sv := by
      field_simp
      ring
    have hpowR : ((3 : ℝ) ^ Kv) ^ K < 2 * ((2 : ℝ) ^ Sv) ^ K := by exact_mod_cast hpow
    have hlt2 : (1 + ((3 : ℝ) ^ Kv - 2 ^ Sv) / 2 ^ Sv) ^ K < 2 := by
      rw [h1t, div_pow, div_lt_iff₀ (by positivity)]
      exact hpowR
    have hKt : (K : ℝ) * (((3 : ℝ) ^ Kv - 2 ^ Sv) / 2 ^ Sv) < 1 := by linarith
    have hfin : (K : ℝ) * ((3 : ℝ) ^ Kv - 2 ^ Sv) < 2 ^ Sv := by
      rw [← mul_div_assoc, div_lt_one hb] at hKt
      exact hKt
    exact_mod_cast hfin

/-- **The Christoffel gap is automatically small.** On EVERY positive-sign
`StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`, with `K = K(u ++ v)`:
`K · (3^{K(v)} - 2^{S(v)}) < 2^{S(v)}`.  No band, strip, prefix or cycle hypothesis. -/
theorem christoffel_neg_v_gap_lt {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    (circuitOdds (u ++ v) : ℤ) * ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) <
      2 ^ circuitSteps v := by
  obtain ⟨_, _, hKv, _⟩ := standardPair_counts_ge huv
  exact bernoulli_gap (by omega) (christoffel_unimodular_word huv) hlt_w

/-- A positive-sign flat word has `12 b < 5 K` (`b` its number of `(2, 1)` circuits). -/
theorem flat_twoOne_lt_of_pos_sign {w : List Circuit} (hw : FlatWord w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    12 * countTwoOne w < 5 * circuitOdds w := by
  obtain ⟨_, hK, hS, _⟩ := flat_signature_bijection hw
  have := pos_sign_ratio hlt
  omega

/-- **The 17E size bounds hold with the band and prefix hypotheses deleted.**
For every swap chain from a positive-sign Christoffel word `u ++ v` with `D_Z(v) < 0`, and
for EVERY `t` (in particular `t = steps.length`), the first conclusions of
`wide_band_multi_swap_neg_Dv_size_bound` and `strip_flat_multi_swap_neg_Dv_size_bound` hold
strictly — without `BandFlat`, `StripFlat` or `BandSwapPrefixes`. -/
theorem multi_swap_size_bounds_hold_unconditionally {u v w : List Circuit}
    {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) (t : ℕ) :
    (64 * (countTwoOne w : ℤ) - 36 * (t : ℤ)) *
        ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) < 27 * (2 : ℤ) ^ circuitSteps v ∧
    4 * (16 * (countTwoOne w : ℤ) - 8 * (t : ℤ)) *
        ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) < 27 * (2 : ℤ) ^ circuitSteps v := by
  obtain ⟨_, _, _, hb_eq, _⟩ := multi_swap_invariants hch
  have hb := flat_twoOne_lt_of_pos_sign (standardPair_flatWord huv) hlt_w
  have hgap := christoffel_neg_v_gap_lt huv hlt_w
  rw [hb_eq]
  have hD : (0 : ℤ) < (3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v := by
    have : (2 : ℤ) ^ circuitSteps v < (3 : ℤ) ^ circuitOdds v := by exact_mod_cast hlt_v
    linarith
  have hbZ : 12 * (countTwoOne (u ++ v) : ℤ) + 1 ≤ 5 * (circuitOdds (u ++ v) : ℤ) := by
    exact_mod_cast hb
  have h1 := mul_le_mul_of_nonneg_right hbZ hD.le
  have h2 : (0 : ℤ) ≤ (t : ℤ) * ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) :=
    mul_nonneg (Int.natCast_nonneg t) hD.le
  constructor <;> nlinarith

/-- **Every positive-sign Christoffel pair with `D_Z(v) < 0` is balanced.**
`K(u ++ v) < 82 K(v)` in the T13 range and `K(u ++ v) < K(v)^9` always; consequently
`64 b < 2214 K(v)` and `64 b < 27 K(v)^9` for `b = countTwoOne (u ++ v)`. -/
theorem christoffel_twoOne_lt_balance {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (circuitOdds v ≤ 10 ^ 105 → circuitOdds (u ++ v) < 82 * circuitOdds v) ∧
    circuitOdds (u ++ v) < (circuitOdds v) ^ 9 ∧
    (circuitOdds v ≤ 10 ^ 105 → 64 * countTwoOne (u ++ v) < 2214 * circuitOdds v) ∧
    64 * countTwoOne (u ++ v) < 27 * (circuitOdds v) ^ 9 := by
  obtain ⟨hKu, _, hKv, _⟩ := standardPair_counts_ge huv
  have hb := flat_twoOne_lt_of_pos_sign (standardPair_flatWord huv) hlt_w
  have hgap := christoffel_neg_v_gap_lt huv hlt_w
  have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
  have hKR : (0 : ℝ) < circuitOdds (u ++ v) := by exact_mod_cast hKpos
  have hbR : (0 : ℝ) < (2 : ℝ) ^ circuitSteps v := by positivity
  have haR : (0 : ℝ) < (3 : ℝ) ^ circuitOdds v := by positivity
  have hab : (2 : ℝ) ^ circuitSteps v < (3 : ℝ) ^ circuitOdds v := by exact_mod_cast hlt_v
  have hgapR : (circuitOdds (u ++ v) : ℝ) * ((3 : ℝ) ^ circuitOdds v - 2 ^ circuitSteps v) <
      2 ^ circuitSteps v := by exact_mod_cast hgap
  have hlog : Real.log ((3 : ℝ) ^ circuitOdds v / 2 ^ circuitSteps v) =
      circuitOdds v * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [Real.log_div haR.ne' hbR.ne', Real.log_pow, Real.log_pow]
  have hpos : 0 < (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [← hlog]
    exact Real.log_pos ((one_lt_div hbR).mpr hab)
  have hlt : (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 <
      1 / (circuitOdds (u ++ v) : ℝ) := by
    rw [← hlog]
    have h1 := Real.log_le_sub_one_of_pos (div_pos haR hbR)
    have h2 : (3 : ℝ) ^ circuitOdds v / 2 ^ circuitSteps v - 1 <
        1 / (circuitOdds (u ++ v) : ℝ) := by
      rw [div_sub_one hbR.ne', div_lt_div_iff₀ hbR hKR]
      linarith
    linarith
  have habs : |(circuitSteps v : ℝ) * Real.log 2 - circuitOdds v * Real.log 3| =
      circuitOdds v * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  have h105 : circuitOdds v ≤ 10 ^ 105 → circuitOdds (u ++ v) < 82 * circuitOdds v := by
    intro hmax
    have hT := two_log_window_sharp_nat (circuitSteps v) (circuitOdds v) (by omega) hmax
    rw [habs] at hT
    have h3 : 1 / (82 * (circuitOdds v : ℝ)) < 1 / (circuitOdds (u ++ v) : ℝ) :=
      lt_of_le_of_lt hT hlt
    have hKvR : (0 : ℝ) < circuitOdds v := by exact_mod_cast (by omega : 0 < circuitOdds v)
    have h4 : (circuitOdds (u ++ v) : ℝ) < 82 * circuitOdds v := by
      rwa [one_div_lt_one_div (by positivity) hKR] at h3
    exact_mod_cast h4
  have hpade : circuitOdds (u ++ v) < (circuitOdds v) ^ 9 := by
    have hT := two_log_power_bound_nine_of_two_le (circuitSteps v) (circuitOdds v) hKv
    rw [habs] at hT
    have h3 : 1 / (circuitOdds v : ℝ) ^ 9 < 1 / (circuitOdds (u ++ v) : ℝ) :=
      lt_of_le_of_lt hT hlt
    have hKvR : (0 : ℝ) < circuitOdds v := by exact_mod_cast (by omega : 0 < circuitOdds v)
    have h4 : (circuitOdds (u ++ v) : ℝ) < (circuitOdds v : ℝ) ^ 9 := by
      rwa [one_div_lt_one_div (by positivity) hKR] at h3
    exact_mod_cast h4
  refine ⟨h105, hpade, fun hmax => ?_, ?_⟩
  · have := h105 hmax
    omega
  · omega

/-- **Red-team flagship: the multi-swap `D_Z(v) < 0` bounds are silent on every
convergent-straddling Christoffel pair.**  A positive-sign pair with `D_Z(v) < 0` is exactly
a pair straddling `log₂ 3`.  On every such pair, for every swap chain `w` and every `t`:
all three conclusions of `wide_band_multi_swap_neg_Dv_size_bound` and of
`strip_flat_multi_swap_neg_Dv_size_bound` hold strictly and for free — the hypotheses
`BandFlat` / `StripFlat` and `BandSwapPrefixes` carry no information. -/
theorem band_flat_multi_swap_silent_on_convergents {u v w : List Circuit}
    {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) (t : ℕ) :
    ((64 * (countTwoOne w : ℤ) - 36 * (t : ℤ)) *
        ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) < 27 * (2 : ℤ) ^ circuitSteps v ∧
      4 * (16 * (countTwoOne w : ℤ) - 8 * (t : ℤ)) *
        ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) < 27 * (2 : ℤ) ^ circuitSteps v) ∧
    (circuitOdds v ≤ 10 ^ 105 → 64 * countTwoOne w < 2214 * circuitOdds v + 32 * t) ∧
    64 * countTwoOne w < 27 * (circuitOdds v) ^ 9 + 32 * t := by
  obtain ⟨_, _, _, hb_eq, _⟩ := multi_swap_invariants hch
  obtain ⟨_, _, h105, hpade⟩ := christoffel_twoOne_lt_balance huv hlt_w hlt_v
  refine ⟨multi_swap_size_bounds_hold_unconditionally huv hch hlt_w hlt_v t, fun hmax => ?_, ?_⟩
  · have := h105 hmax
    omega
  · omega

/-- **The "unbalanced `v`" hypothesis of `strip_flat_multi_swap_unbalanced_v_no_cycle` (17E)
is unsatisfiable on positive-sign pairs.** -/
theorem multi_swap_unbalanced_v_hypotheses_unsatisfiable {u v w : List Circuit}
    {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    ¬ ((circuitOdds v ≤ 10 ^ 105 ∧
        2214 * circuitOdds v + 32 * steps.length < 64 * countTwoOne w) ∨
      27 * (circuitOdds v) ^ 9 + 32 * steps.length < 64 * countTwoOne w) := by
  obtain ⟨_, h105, hpade⟩ :=
    band_flat_multi_swap_silent_on_convergents huv hch hlt_w hlt_v steps.length
  rintro (⟨hmax, h⟩ | h)
  · have := h105 hmax
    omega
  · omega

/-- Equivalently: every word in the class "excluded" by
`strip_flat_multi_swap_unbalanced_v_no_cycle` has NON-positive sign `2^S ≤ 3^K`, so it was
already excluded by the sign test `closed_path_sign` — with no strip, no prefix bound, no
linear form in logarithms and no cycle equation. -/
theorem multi_swap_unbalanced_v_class_has_nonpositive_sign {u v w : List Circuit}
    {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hunbal : (circuitOdds v ≤ 10 ^ 105 ∧
        2214 * circuitOdds v + 32 * steps.length < 64 * countTwoOne w) ∨
      27 * (circuitOdds v) ^ 9 + 32 * steps.length < 64 * countTwoOne w) :
    2 ^ circuitSteps w ≤ 3 ^ circuitOdds w := by
  obtain ⟨_, hK_eq, hS_eq, _, _⟩ := multi_swap_invariants hch
  by_contra hlt
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    rw [← hK_eq, ← hS_eq]
    omega
  exact multi_swap_unbalanced_v_hypotheses_unsatisfiable huv hch hlt_w hlt_v hunbal

/-- The same for the one-swap theorem `strip_flat_one_swap_unbalanced_v_no_cycle` (17C). -/
theorem one_swap_unbalanced_v_hypotheses_unsatisfiable {u v a b : List Circuit}
    {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    ¬ ((circuitOdds v ≤ 10 ^ 105 ∧
        2214 * circuitOdds v + 32 ≤ 64 * countTwoOne (a ++ [c₂, c₁] ++ b)) ∨
      27 * (circuitOdds v) ^ 9 + 32 ≤ 64 * countTwoOne (a ++ [c₂, c₁] ++ b)) := by
  have hcnt : countTwoOne (a ++ [c₂, c₁] ++ b) = countTwoOne (u ++ v) := by
    rw [heq]
    simp only [Collatz.Wave15D.countTwoOne_append]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨_, _, h105, hpade⟩ := christoffel_twoOne_lt_balance huv hlt_w hlt_v
  rw [hcnt]
  rintro (⟨hmax, h⟩ | h)
  · have := h105 hmax
    omega
  · omega

/-- **The symmetric `u`-side exclusion never uses the cycle equation either.** Every word in
the class "excluded" by `strip_flat_one_swap_unbalanced_u_no_cycle` (17E) has non-positive
sign: by 17E's own size bound (which has no cycle hypothesis) the class contains no
positive-sign word at all.  Unlike the `v` side, the strip hypothesis is needed here. -/
theorem one_swap_unbalanced_u_class_has_nonpositive_sign {u v a b : List Circuit}
    {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hunbal : (circuitOdds u ≤ 10 ^ 105 ∧
        82 * circuitOdds u * (32 * countTwoOne u + 27) + 24 ≤
          48 * countTwoOne (a ++ [c₂, c₁] ++ b)) ∨
      3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24 ≤
        48 * countTwoOne (a ++ [c₂, c₁] ++ b)) :
    2 ^ circuitSteps (u ++ v) ≤ 3 ^ circuitOdds (u ++ v) := by
  by_contra hlt
  obtain ⟨_, h105, hpade⟩ :=
    strip_flat_one_swap_pos_Du_size_bound huv heq hswap hsf (by omega)
  rcases hunbal with ⟨hmax, hle⟩ | hle
  · have := h105 hmax
    omega
  · omega

/-- Signatures `((K(u), S(u)), (K(v), S(v)))` along a Stern–Brocot path (`false` is
`(u, v) ↦ (u, u ++ v)`, `true` is `(u, v) ↦ (u ++ v, v)`). -/
def sbSig : List Bool → ℕ × ℕ → ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [], a, b => (a, b)
  | false :: p, a, b => sbSig p a (a.1 + b.1, a.2 + b.2)
  | true :: p, a, b => sbSig p (a.1 + b.1, a.2 + b.2) b

/-- The end of every Stern–Brocot path is a standard pair. -/
theorem sbPair_standard (p : List Bool) {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    StandardPair u₀ v₀ (Collatz.Wave16D.sbPair p u v).1 (Collatz.Wave16D.sbPair p u v).2 := by
  induction p generalizing u v with
  | nil => exact h
  | cons m p ih =>
    cases m
    · exact ih (.left h)
    · exact ih (.right h)

/-- `sbSig` computes the odd-step and step counts of both words of the pair. -/
theorem sbPair_sig (p : List Bool) (u v : List Circuit) :
    sbSig p (circuitOdds u, circuitSteps u) (circuitOdds v, circuitSteps v) =
      ((circuitOdds (Collatz.Wave16D.sbPair p u v).1,
          circuitSteps (Collatz.Wave16D.sbPair p u v).1),
        (circuitOdds (Collatz.Wave16D.sbPair p u v).2,
          circuitSteps (Collatz.Wave16D.sbPair p u v).2)) := by
  induction p generalizing u v with
  | nil => rfl
  | cons m p ih =>
    cases m
    · simp only [sbSig, Collatz.Wave16D.sbPair]
      rw [← ih u (u ++ v), odds_append, steps_append]
    · simp only [sbSig, Collatz.Wave16D.sbPair]
      rw [← ih (u ++ v) v, odds_append, steps_append]

private theorem sign_pos_of_enclosure {S K : ℕ}
    (h : K * 1098612288668109691395245236923 < S * 693147180559945309417232121458) :
    3 ^ K < 2 ^ S := by
  obtain ⟨h2lo, -, -, h3hi⟩ := log23_enclosure_30
  have hR : (K : ℝ) * 1098612288668109691395245236923 <
      S * 693147180559945309417232121458 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h3hi (Nat.cast_nonneg (α := ℝ) K)
  have h2 := mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg (α := ℝ) S)
  have h3 : (10 : ℝ) ^ 30 * ((K : ℝ) * Real.log 3) < (10 : ℝ) ^ 30 * (S * Real.log 2) := by
    linarith
  have h4 : (K : ℝ) * Real.log 3 < S * Real.log 2 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((3 : ℝ) ^ K) < Real.log ((2 : ℝ) ^ S) := by
    rw [Real.log_pow, Real.log_pow]
    exact h4
  have h6 : (3 : ℝ) ^ K < (2 : ℝ) ^ S :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

private theorem sign_neg_of_enclosure {S K : ℕ}
    (h : S * 693147180559945309417232121459 < K * 1098612288668109691395245236922) :
    2 ^ S < 3 ^ K := by
  obtain ⟨-, h2hi, h3lo, -⟩ := log23_enclosure_30
  have hR : (S : ℝ) * 693147180559945309417232121459 <
      K * 1098612288668109691395245236922 := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (α := ℝ) S)
  have h2 := mul_le_mul_of_nonneg_left h3lo (Nat.cast_nonneg (α := ℝ) K)
  have h3 : (10 : ℝ) ^ 30 * ((S : ℝ) * Real.log 2) < (10 : ℝ) ^ 30 * (K * Real.log 3) := by
    linarith
  have h4 : (S : ℝ) * Real.log 2 < K * Real.log 3 := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : Real.log ((2 : ℝ) ^ S) < Real.log ((3 : ℝ) ^ K) := by
    rw [Real.log_pow, Real.log_pow]
    exact h4
  have h6 : (2 : ℝ) ^ S < (3 : ℝ) ^ K :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp h5
  exact_mod_cast h6

/-- Run-length encoded Stern–Brocot path. -/
private def rlPath (l : List (Bool × ℕ)) : List Bool :=
  l.flatMap (fun q => List.replicate q.2 q.1)

private theorem convergent_pair_of_path (p : List Bool) {Ku Su Kv Sv : ℕ}
    (hsig : sbSig p (1, 2) (2, 3) = ((Ku, Su), (Kv, Sv)))
    (hpos : (Ku + Kv) * 1098612288668109691395245236923 <
      (Su + Sv) * 693147180559945309417232121458)
    (hneg : Sv * 693147180559945309417232121459 < Kv * 1098612288668109691395245236922) :
    ∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = Ku + Kv ∧ circuitSteps (u ++ v) = Su + Sv ∧
      circuitOdds v = Kv ∧ circuitSteps v = Sv ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v := by
  have h := sbPair_sig p [(⟨1, 1⟩ : Circuit)] [(⟨2, 1⟩ : Circuit)]
  have e1 : (circuitOdds [(⟨1, 1⟩ : Circuit)], circuitSteps [(⟨1, 1⟩ : Circuit)]) = (1, 2) := rfl
  have e2 : (circuitOdds [(⟨2, 1⟩ : Circuit)], circuitSteps [(⟨2, 1⟩ : Circuit)]) = (2, 3) := rfl
  rw [e1, e2, hsig] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hK : circuitOdds ((Collatz.Wave16D.sbPair p [⟨1, 1⟩] [⟨2, 1⟩]).1 ++
      (Collatz.Wave16D.sbPair p [⟨1, 1⟩] [⟨2, 1⟩]).2) = Ku + Kv := by
    rw [odds_append, ← h1, ← h3]
  have hS : circuitSteps ((Collatz.Wave16D.sbPair p [⟨1, 1⟩] [⟨2, 1⟩]).1 ++
      (Collatz.Wave16D.sbPair p [⟨1, 1⟩] [⟨2, 1⟩]).2) = Su + Sv := by
    rw [steps_append, ← h2, ← h4]
  refine ⟨_, _, sbPair_standard p .base, hK, hS, h3.symm, h4.symm, ?_, ?_⟩
  · rw [hK, hS]
    exact sign_pos_of_enclosure hpos
  · rw [← h3, ← h4]
    exact sign_neg_of_enclosure hneg

/-- **The silent class is exactly where the corridor lives.** The Christoffel pairs at the
convergents `q_5 = (41, 65)`, `q_13 = (190537, 301994)` (the unconditional odd-step floor),
`q_19 = (397573379, 630138897)` (the 73-circuit corridor) and
`q_21 = (6586818670, 10439860591)` (the 74-circuit corridor) are standard pairs with
positive-sign `u ++ v` and `D_Z(v) < 0` — so by `band_flat_multi_swap_silent_on_convergents`
every swap neighbour of each of them is untouched by the 17C/17E `v`-side bounds. -/
theorem convergent_pairs_are_silent :
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 29 + 12 ∧ circuitSteps (u ++ v) = 46 + 19 ∧
      circuitOdds v = 12 ∧ circuitSteps v = 19 ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 79335 + 111202 ∧ circuitSteps (u ++ v) = 125743 + 176251 ∧
      circuitOdds v = 111202 ∧ circuitSteps v = 176251 ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 171928773 + 225644606 ∧
      circuitSteps (u ++ v) = 272500658 + 357638239 ∧
      circuitOdds v = 225644606 ∧ circuitSteps v = 357638239 ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v) ∧
    (∃ u v : List Circuit, StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v ∧
      circuitOdds (u ++ v) = 397573379 + 6189245291 ∧
      circuitSteps (u ++ v) = 630138897 + 9809721694 ∧
      circuitOdds v = 6189245291 ∧ circuitSteps v = 9809721694 ∧
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) ∧
      2 ^ circuitSteps v < 3 ^ circuitOdds v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact convergent_pair_of_path (rlPath [(true, 2), (false, 2), (true, 2)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact convergent_pair_of_path
      (rlPath [(true, 2), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact convergent_pair_of_path
      (rlPath [(true, 2), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1)])
      (by decide +kernel) (by norm_num) (by norm_num)
  · exact convergent_pair_of_path
      (rlPath [(true, 2), (false, 2), (true, 3), (false, 1), (true, 5), (false, 2), (true, 23),
        (false, 2), (true, 2), (false, 1), (true, 1), (false, 55), (true, 1), (false, 4),
        (true, 3), (false, 1), (true, 1), (false, 15)])
      (by decide +kernel) (by norm_num) (by norm_num)

end Strike2

/-! ## Strike 3 — escaping orbits against the control maps `5n + 1` and `3n - 1` -/

section Strike3

/-- One step of the control map `n ↦ n / 2` or `(d + 2) n + 1`. -/
def ctlStep (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (d + 2) * n + 1

/-- Iteration of the control map. -/
def ctlIter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => ctlIter d k (ctlStep d n)

/-- At `d = 1` the control map is the frozen Collatz step. -/
theorem ctlStep_one (n : ℕ) : ctlStep 1 n = Collatz.step n := rfl

/-- At `d = 1` the control iteration is the frozen `Collatz.iter`. -/
theorem ctlIter_one (k n : ℕ) : ctlIter 1 k n = Collatz.iter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show ctlIter 1 k (ctlStep 1 n) = Collatz.iter k (Collatz.step n)
    rw [ctlStep_one]
    exact ih _

private theorem ctlIter_add (d a b n : ℕ) :
    ctlIter d (a + b) n = ctlIter d b (ctlIter d a n) := by
  induction a generalizing n with
  | zero => simp [ctlIter]
  | succ a ih => simpa [Nat.succ_add, ctlIter] using ih (ctlStep d n)

private theorem ctlIter_periodic {d p n : ℕ} (h : ctlIter d p n = n) (q s : ℕ) :
    ctlIter d (p * q + s) n = ctlIter d s n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) + s = p + (p * q + s) by ring, ctlIter_add, h, ih]

/-- A maximal odd run of length `rise` followed by a maximal even run of length `fall` of
the map `(d + 2) n + 1`, from the odd valley `x` to the odd valley `y`. -/
def CtlFits (d : ℕ) (c : Circuit) (x y : ℕ) : Prop :=
  ∃ a : ℕ, 0 < c.rise ∧ 0 < c.fall ∧ d * x + 1 = 2 ^ c.rise * a ∧
    d * (2 ^ c.fall * y) + 1 = (d + 2) ^ c.rise * a ∧ y % 2 = 1

/-- Consecutive circuits of the map `(d + 2) n + 1`. -/
inductive CtlPath (d : ℕ) : ℕ → List Circuit → ℕ → Prop
  | nil (n : ℕ) : CtlPath d n [] n
  | cons {x y z : ℕ} {c : Circuit} {cs : List Circuit} :
      CtlFits d c x y → CtlPath d y cs z → CtlPath d x (c :: cs) z

/-- At `d = 1` these are exactly the Collatz circuits. -/
theorem ctlFits_one_iff {c : Circuit} {x y : ℕ} : CtlFits 1 c x y ↔ c.Fits x y := by
  constructor
  · rintro ⟨a, h1, h2, h3, h4, h5⟩
    exact ⟨a, h1, h2, by simpa using h3, by simpa using h4, h5⟩
  · rintro ⟨a, h1, h2, h3, h4, h5⟩
    exact ⟨a, h1, h2, by simpa using h3, by simpa using h4, h5⟩

theorem ctlPath_one_iff {x y : ℕ} {cs : List Circuit} :
    CtlPath 1 x cs y ↔ CircuitPath x cs y := by
  constructor
  · intro h
    induction h with
    | nil n => exact .nil n
    | cons f _ ih => exact .cons (ctlFits_one_iff.mp f) ih
  · intro h
    induction h with
    | nil n => exact .nil n
    | cons f _ ih => exact .cons (ctlFits_one_iff.mpr f) ih

private theorem ctl_follow_rise {d : ℕ} (hd : d % 2 = 1) (k : ℕ) :
    ∀ a x u : ℕ, d * x + 1 = 2 ^ k * a → d * u + 1 = (d + 2) ^ k * a →
      ctlIter d (2 * k) x = u := by
  induction k with
  | zero =>
    intro a x u hx hu
    have hdpos : 0 < d := by omega
    have h : d * x = d * u := by
      simp only [pow_zero, one_mul] at hx hu
      omega
    exact Nat.eq_of_mul_eq_mul_left hdpos h
  | succ k ih =>
    intro a x u hx hu
    have hx2 : d * x + 1 = 2 * (2 ^ k * a) := by rw [hx, pow_succ]; ring
    have hxodd : x % 2 = 1 := by
      have hm := Nat.mul_mod d x 2
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · rw [hd, h] at hm
        omega
      · exact h
    have hpeak : ((d + 2) * x + 1) % 2 = 0 := by
      have hm := Nat.mul_mod (d + 2) x 2
      have hd2 : (d + 2) % 2 = 1 := by omega
      rw [hd2, hxodd] at hm
      omega
    have h2t : 2 * (((d + 2) * x + 1) / 2) = (d + 2) * x + 1 := by omega
    have e : d * (2 * (((d + 2) * x + 1) / 2)) + 2 = (d + 2) * (d * x + 1) := by
      rw [h2t]
      ring
    rw [hx2] at e
    have ht : d * (((d + 2) * x + 1) / 2) + 1 = 2 ^ k * ((d + 2) * a) := by
      have e2 : 2 * (d * (((d + 2) * x + 1) / 2) + 1) = 2 * (2 ^ k * ((d + 2) * a)) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide) e2
    have hu' : d * u + 1 = (d + 2) ^ k * ((d + 2) * a) := by rw [hu, pow_succ]; ring
    have hs1 : ctlStep d x = (d + 2) * x + 1 := by
      unfold ctlStep
      split
      · omega
      · rfl
    have hs2 : ctlStep d ((d + 2) * x + 1) = ((d + 2) * x + 1) / 2 := by
      unfold ctlStep
      split
      · rfl
      · omega
    rw [show 2 * (k + 1) = 2 + 2 * k by ring, ctlIter_add]
    show ctlIter d (2 * k) (ctlIter d 1 (ctlStep d x)) = u
    rw [hs1]
    show ctlIter d (2 * k) (ctlStep d ((d + 2) * x + 1)) = u
    rw [hs2]
    exact ih _ _ _ ht hu'

private theorem ctl_follow_fall (d l y : ℕ) : ctlIter d l (2 ^ l * y) = y := by
  induction l with
  | zero => simp [ctlIter]
  | succ l ih =>
    have heq : 2 ^ (l + 1) * y = 2 * (2 ^ l * y) := by rw [pow_succ]; ring
    have hs : ctlStep d (2 * (2 ^ l * y)) = 2 ^ l * y := by
      unfold ctlStep
      split
      · omega
      · omega
    show ctlIter d l (ctlStep d (2 ^ (l + 1) * y)) = y
    rw [heq, hs, ih]

/-- **Circuits are real orbit segments of the control map.** For odd `d`, a fitted circuit
is traversed by exactly `2 · rise + fall` steps of `(d + 2) n + 1`. -/
theorem CtlFits.iter_eq {d : ℕ} (hd : d % 2 = 1) {c : Circuit} {x y : ℕ}
    (h : CtlFits d c x y) : ctlIter d (2 * c.rise + c.fall) x = y := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  rw [ctlIter_add, ctl_follow_rise hd c.rise a x (2 ^ c.fall * y) hx hy, ctl_follow_fall]

theorem CtlPath.iter_eq {d : ℕ} (hd : d % 2 = 1) {x y : ℕ} {cs : List Circuit}
    (h : CtlPath d x cs y) : ctlIter d (circuitTicks cs) x = y := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    rw [circuitTicks, ctlIter_add, hf.iter_eq hd, ih]

/-- Offset of the affine recurrence on `ξ = d x + 1` along a circuit word; `M = d + 2`. -/
def ctlOffset (M : ℕ) : List Circuit → ℕ
  | [] => 0
  | c :: cs => M ^ circuitOdds cs * (2 ^ (c.rise + c.fall) - 2 ^ c.rise) +
      2 ^ (c.rise + c.fall) * ctlOffset M cs

/-- One circuit in the coordinate `ξ = d x + 1`:
`2^{k+l} (d y + 1) = (d + 2)^k (d x + 1) + (2^{k+l} - 2^k)`, with a NONNEGATIVE offset. -/
theorem CtlFits.affine {d : ℕ} {c : Circuit} {x y : ℕ} (h : CtlFits d c x y) :
    2 ^ (c.rise + c.fall) * (d * y + 1) =
      (d + 2) ^ c.rise * (d * x + 1) + (2 ^ (c.rise + c.fall) - 2 ^ c.rise) := by
  obtain ⟨a, _, _, hx, hy, _⟩ := h
  have hle : 2 ^ c.rise ≤ 2 ^ (c.rise + c.fall) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have e : 2 ^ (c.rise + c.fall) * (d * y + 1) + 2 ^ c.rise =
      (d + 2) ^ c.rise * (d * x + 1) + 2 ^ (c.rise + c.fall) := by
    calc 2 ^ (c.rise + c.fall) * (d * y + 1) + 2 ^ c.rise
        = 2 ^ c.rise * (d * (2 ^ c.fall * y) + 1) + 2 ^ (c.rise + c.fall) := by
          rw [pow_add]; ring
      _ = 2 ^ c.rise * ((d + 2) ^ c.rise * a) + 2 ^ (c.rise + c.fall) := by rw [hy]
      _ = (d + 2) ^ c.rise * (d * x + 1) + 2 ^ (c.rise + c.fall) := by rw [hx]; ring
  omega

private theorem odds_cons (c : Circuit) (cs : List Circuit) :
    circuitOdds (c :: cs) = c.rise + circuitOdds cs := by
  simp [circuitOdds]

private theorem steps_cons (c : Circuit) (cs : List Circuit) :
    circuitSteps (c :: cs) = c.rise + c.fall + circuitSteps cs := by
  simp [circuitSteps]

/-- The affine recurrence along a whole word:
`2^S (d y + 1) = (d + 2)^K (d x + 1) + ctlOffset (d + 2) w`. -/
theorem CtlPath.affine {d : ℕ} {x y : ℕ} {cs : List Circuit} (h : CtlPath d x cs y) :
    2 ^ circuitSteps cs * (d * y + 1) =
      (d + 2) ^ circuitOdds cs * (d * x + 1) + ctlOffset (d + 2) cs := by
  induction h with
  | nil => simp [circuitSteps, circuitOdds, ctlOffset]
  | @cons x y z c cs hf _ ih =>
    have he := hf.affine
    rw [steps_cons, odds_cons, ctlOffset]
    calc 2 ^ (c.rise + c.fall + circuitSteps cs) * (d * z + 1)
        = 2 ^ (c.rise + c.fall) * (2 ^ circuitSteps cs * (d * z + 1)) := by
          rw [pow_add]; ring
      _ = (d + 2) ^ circuitOdds cs * (2 ^ (c.rise + c.fall) * (d * y + 1)) +
            2 ^ (c.rise + c.fall) * ctlOffset (d + 2) cs := by rw [ih]; ring
      _ = _ := by rw [he, pow_add]; ring

private theorem odds_le_steps (w : List Circuit) : circuitOdds w ≤ circuitSteps w := by
  induction w with
  | nil => simp [circuitOdds, circuitSteps]
  | cons c cs ih => rw [odds_cons, steps_cons]; omega

private theorem CtlPath.steps_pos {d x y : ℕ} {w : List Circuit} (h : CtlPath d x w y)
    (hne : w ≠ []) : 0 < circuitSteps w := by
  cases h with
  | nil => exact absurd rfl hne
  | cons hf _ =>
    obtain ⟨_, hr, _, _, _, _⟩ := hf
    rw [steps_cons]
    omega

/-- 2-adic core: `2^S ξ_{r+1} = Q ξ_r + G` with `Q` odd, `2^S < Q`, `G ≥ 0` and `ξ_0 > 0`
has no solution in `ℕ`. -/
private theorem two_adic_master {S Q G : ℕ} (hS : 0 < S) (hQ : Q % 2 = 1) (hexp : 2 ^ S < Q)
    (ξ : ℕ → ℕ) (h0 : 0 < ξ 0) (hrec : ∀ r, 2 ^ S * ξ (r + 1) = Q * ξ r + G) : False := by
  obtain ⟨E, hEadd⟩ : ∃ E, E + 2 ^ S = Q := ⟨Q - 2 ^ S, Nat.sub_add_cancel hexp.le⟩
  have hEpos : 0 < E := by omega
  have hid : ∀ r, (2 ^ S) ^ r * (E * ξ r + G) = Q ^ r * (E * ξ 0 + G) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc (2 ^ S) ^ (r + 1) * (E * ξ (r + 1) + G)
          = (2 ^ S) ^ r * (E * (2 ^ S * ξ (r + 1)) + 2 ^ S * G) := by rw [pow_succ]; ring
        _ = (2 ^ S) ^ r * (E * (Q * ξ r + G) + 2 ^ S * G) := by rw [hrec r]
        _ = (2 ^ S) ^ r * (Q * (E * ξ r) + (E + 2 ^ S) * G) := by ring
        _ = Q * ((2 ^ S) ^ r * (E * ξ r + G)) := by rw [hEadd]; ring
        _ = Q ^ (r + 1) * (E * ξ 0 + G) := by rw [ih, pow_succ]; ring
  obtain ⟨M, hM⟩ : ∃ M, M = E * ξ 0 + G := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have := Nat.mul_pos hEpos h0
    omega
  have hcop2 : Nat.Coprime 2 Q :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hcop : Nat.Coprime ((2 ^ S) ^ (M + 1)) (Q ^ (M + 1)) :=
    Nat.Coprime.pow _ _ (Nat.Coprime.pow_left S hcop2)
  have hdvd : (2 ^ S) ^ (M + 1) ∣ M := by
    have h := hid (M + 1)
    rw [← hM] at h
    exact hcop.dvd_of_dvd_mul_left (Dvd.intro _ h)
  have hle := Nat.le_of_dvd hMpos hdvd
  have h2 : 2 ≤ 2 ^ S := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
  have hbig : M + 1 < (2 ^ S) ^ (M + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left h2 (M + 1))
  omega

/-- **Generic 2-adic impossibility of expanding periodic circuit tails.** For every odd `d`
(so for `3n + 1` AND for `5n + 1`), no sequence of naturals follows a circuit word `w` with
`2^{S(w)} < (d + 2)^{K(w)}` forever.  At `d = 1` this is
`no_orbit_with_expanding_periodic_circuit_tail` of 17E. -/
theorem no_expanding_periodic_tail_ctl {d : ℕ} (hd : d % 2 = 1) {w : List Circuit}
    (hexp : 2 ^ circuitSteps w < (d + 2) ^ circuitOdds w)
    (x : ℕ → ℕ) (hstep : ∀ r, CtlPath d (x r) w (x (r + 1))) : False := by
  have hS : 0 < circuitSteps w := by
    rcases Nat.eq_zero_or_pos (circuitSteps w) with h0 | h
    · have hK : circuitOdds w = 0 := by
        have := odds_le_steps w
        omega
      rw [h0, hK] at hexp
      simp at hexp
    · exact h
  have hQ : ((d + 2) ^ circuitOdds w) % 2 = 1 := by
    rw [Nat.pow_mod, show (d + 2) % 2 = 1 by omega]
    simp
  exact two_adic_master hS hQ hexp (fun r => d * x r + 1) (Nat.succ_pos _)
    (fun r => (hstep r).affine)

/-- Signed defect of one circuit of `(d + 2) n + 1`; at `d = 1` it is `defectZ [c]`. -/
def ctlDefect (d : ℕ) (c : Circuit) : ℤ :=
  ((d : ℤ) + 1) * ((d : ℤ) + 2) ^ c.rise - 2 ^ c.rise - (d : ℤ) * 2 ^ (c.rise + c.fall)

theorem ctlDefect_one (c : Circuit) : ctlDefect 1 c = defectZ [c] := by
  cases c with
  | mk k l =>
    rw [defectZ_singleton]
    unfold ctlDefect
    push_cast
    ring

/-- A circuit of non-positive defect never increases the valley (any odd multiplier). -/
theorem CtlFits.le_of_nonpos_defect {d : ℕ} {c : Circuit} {x y : ℕ} (h : CtlFits d c x y)
    (hdef : ctlDefect d c ≤ 0) : y ≤ x := by
  have haff := h.affine
  obtain ⟨a, hr, _, hx, _, _⟩ := h
  have hle : 2 ^ c.rise ≤ 2 ^ (c.rise + c.fall) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hdx : 1 ≤ d * x := by
    rcases Nat.eq_zero_or_pos (d * x) with h0 | hp
    · obtain ⟨k, hk⟩ : ∃ k, c.rise = k + 1 := ⟨c.rise - 1, by omega⟩
      have e : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
      rw [h0, hk, e] at hx
      omega
    · exact hp
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | hp
    · rw [h0] at hdx
      simp at hdx
    · exact hp
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | hp
    · rw [h0] at hdx
      simp at hdx
    · exact hp
  have hPB : 2 ^ c.rise < (d + 2) ^ c.rise := Nat.pow_lt_pow_left (by omega) (by omega)
  by_contra hgt
  have hyx : x + 1 ≤ y := by omega
  have haffZ : (2 : ℤ) ^ (c.rise + c.fall) * ((d : ℤ) * y + 1) =
      ((d : ℤ) + 2) ^ c.rise * ((d : ℤ) * x + 1) + ((2 : ℤ) ^ (c.rise + c.fall) - 2 ^ c.rise) := by
    have hcast : ((2 ^ (c.rise + c.fall) * (d * y + 1) : ℕ) : ℤ) =
        (((d + 2) ^ c.rise * (d * x + 1) + (2 ^ (c.rise + c.fall) - 2 ^ c.rise) : ℕ) : ℤ) := by
      rw [haff]
    push_cast [Nat.cast_sub hle] at hcast
    linarith
  have hPBZ : (2 : ℤ) ^ c.rise < ((d : ℤ) + 2) ^ c.rise := by exact_mod_cast hPB
  have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd1
  have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx1
  have hyxZ : (x : ℤ) + 1 ≤ y := by exact_mod_cast hyx
  unfold ctlDefect at hdef
  have hT : (0 : ℤ) < (2 : ℤ) ^ (c.rise + c.fall) := by positivity
  have hP : (0 : ℤ) < ((d : ℤ) + 2) ^ c.rise := by positivity
  have hTP : ((d : ℤ) + 2) ^ c.rise < (2 : ℤ) ^ (c.rise + c.fall) := by nlinarith
  have h1 : (2 : ℤ) ^ (c.rise + c.fall) * ((d : ℤ) * ((x : ℤ) + 1)) ≤
      (2 : ℤ) ^ (c.rise + c.fall) * ((d : ℤ) * y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyxZ (by linarith)) hT.le
  have h2 : (0 : ℤ) ≤ ((2 : ℤ) ^ (c.rise + c.fall) - ((d : ℤ) + 2) ^ c.rise) * ((d : ℤ) * x) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h3 : (0 : ℤ) < (d : ℤ) * ((d : ℤ) + 2) ^ c.rise := mul_pos (by linarith) hP
  nlinarith

private theorem max_prefix_bound (f : ℕ → ℕ) (m : ℕ) : ∃ B, ∀ j ≤ m, f j ≤ B := by
  induction m with
  | zero => exact ⟨f 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (f (m + 1)), fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact (hB j (by omega)).trans (le_max_left _ _)
    · rw [show j = m + 1 by omega]
      exact le_max_right _ _

/-- **Generic "infinitely many expanding circuits".** Along any infinite circuit sequence of
`(d + 2) n + 1` with unbounded valleys, circuits of positive defect occur infinitely often.
At `d = 1` this is `escaping_orbit_inf_pos_defect` of 17E. -/
theorem unbounded_valleys_inf_pos_defect_ctl {d : ℕ} (X : ℕ → ℕ) (c : ℕ → Circuit)
    (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1))) (hunb : ∀ B, ∃ N, B < X N) :
    ∀ N₀, ∃ N, N₀ ≤ N ∧ 0 < ctlDefect d (c N) := by
  intro N₀
  by_contra hno
  have hno' : ∀ N, N₀ ≤ N → ctlDefect d (c N) ≤ 0 :=
    fun N hN => not_lt.mp (fun h => hno ⟨N, hN, h⟩)
  have hmono : ∀ j, X (N₀ + j) ≤ X N₀ := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      exact ((hfit (N₀ + j)).le_of_nonpos_defect (hno' _ (by omega))).trans ih
  obtain ⟨B, hB⟩ := max_prefix_bound X N₀
  obtain ⟨N, hN⟩ := hunb (max B (X N₀))
  rcases Nat.lt_or_ge N N₀ with h | h
  · have := hB N h.le
    omega
  · have := hmono (N - N₀)
    rw [show N₀ + (N - N₀) = N by omega] at this
    omega

/-- The word of `L` consecutive circuits of a circuit sequence, starting at index `N`. -/
def seqWord (c : ℕ → Circuit) (N : ℕ) : ℕ → List Circuit
  | 0 => []
  | L + 1 => c N :: seqWord c (N + 1) L

theorem seqWord_path {d : ℕ} (X : ℕ → ℕ) (c : ℕ → Circuit)
    (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1))) (N L : ℕ) :
    CtlPath d (X N) (seqWord c N L) (X (N + L)) := by
  induction L generalizing N with
  | zero => exact .nil _
  | succ L ih =>
    have h := ih (N + 1)
    rw [show N + 1 + L = N + (L + 1) by omega] at h
    exact .cons (hfit N) h

/-- **Valley sequences are orbits.** For odd `d`, the `N`-th valley of a circuit sequence is
an iterate of the control map at the starting valley. -/
theorem valley_seq_is_orbit_ctl {d : ℕ} (hd : d % 2 = 1) (X : ℕ → ℕ) (c : ℕ → Circuit)
    (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1))) (N : ℕ) :
    ctlIter d (circuitTicks (seqWord c 0 N)) (X 0) = X N := by
  have h := (seqWord_path X c hfit 0 N).iter_eq hd
  rwa [Nat.zero_add] at h

private theorem seqWord_shift (c : ℕ → Circuit) {N₀ L : ℕ}
    (hper : ∀ N, N₀ ≤ N → c (N + L) = c N) (L' : ℕ) :
    ∀ N, N₀ ≤ N → seqWord c (N + L) L' = seqWord c N L' := by
  induction L' with
  | zero => intro N _; rfl
  | succ L' ih =>
    intro N hN
    show c (N + L) :: seqWord c (N + L + 1) L' = c N :: seqWord c (N + 1) L'
    rw [hper N hN, show N + L + 1 = N + 1 + L by omega, ih (N + 1) (by omega)]

private theorem seqWord_shift_mul (c : ℕ → Circuit) {N₀ L : ℕ}
    (hper : ∀ N, N₀ ≤ N → c (N + L) = c N) (L' N : ℕ) (hN : N₀ ≤ N) (r : ℕ) :
    seqWord c (N + r * L) L' = seqWord c N L' := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show N + (r + 1) * L = N + r * L + L by ring,
      seqWord_shift c hper L' (N + r * L) (by omega), ih]

/-- A sequence following a fixed nonempty word forever is bounded (contracting case) or
does not exist (expanding case). -/
theorem periodic_tail_bounded_ctl {d : ℕ} (hd : d % 2 = 1) {w : List Circuit} (hne : w ≠ [])
    (x : ℕ → ℕ) (hstep : ∀ r, CtlPath d (x r) w (x (r + 1))) : ∃ B, ∀ r, x r ≤ B := by
  rcases Nat.lt_or_ge (2 ^ circuitSteps w) ((d + 2) ^ circuitOdds w) with hexp | hcon
  · exact (no_expanding_periodic_tail_ctl hd hexp x hstep).elim
  · have hS := (hstep 0).steps_pos hne
    have hQ : ((d + 2) ^ circuitOdds w) % 2 = 1 := by
      rw [Nat.pow_mod, show (d + 2) % 2 = 1 by omega]
      simp
    have h2 : (2 ^ circuitSteps w) % 2 = 0 := by
      obtain ⟨s, hs⟩ : ∃ s, circuitSteps w = s + 1 := ⟨circuitSteps w - 1, by omega⟩
      rw [hs, pow_succ]
      omega
    have hlt : (d + 2) ^ circuitOdds w + 1 ≤ 2 ^ circuitSteps w := by omega
    obtain ⟨B, hB0, hBG⟩ : ∃ B, d * x 0 + 1 ≤ B ∧ ctlOffset (d + 2) w ≤ B :=
      ⟨max (d * x 0 + 1) (ctlOffset (d + 2) w), le_max_left _ _, le_max_right _ _⟩
    have hb : ∀ r, d * x r + 1 ≤ B := by
      intro r
      induction r with
      | zero => exact hB0
      | succ r ih =>
        have ha := (hstep r).affine
        by_contra hgt
        have hgt' : B + 1 ≤ d * x (r + 1) + 1 := by omega
        have h1 := Nat.mul_le_mul_left (2 ^ circuitSteps w) hgt'
        have h3 := Nat.mul_le_mul_left ((d + 2) ^ circuitOdds w) ih
        have h4 := Nat.mul_le_mul_right B hlt
        have h5 : 0 < 2 ^ circuitSteps w := by positivity
        nlinarith
    refine ⟨B, fun r => ?_⟩
    have h1 := Nat.le_mul_of_pos_left (x r) (by omega : 0 < d)
    have h2 := hb r
    omega

/-- **Generic boundedness of eventually periodic circuit sequences.** -/
theorem eventually_periodic_valleys_bounded_ctl {d : ℕ} (hd : d % 2 = 1) (X : ℕ → ℕ)
    (c : ℕ → Circuit) (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1))) {N₀ L : ℕ}
    (hL : 0 < L) (hper : ∀ N, N₀ ≤ N → c (N + L) = c N) : ∃ B, ∀ N, X N ≤ B := by
  have hj : ∀ j, ∃ B, ∀ r, X (N₀ + j + r * L) ≤ B := by
    intro j
    have hne : seqWord c (N₀ + j) L ≠ [] := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      simp [seqWord]
    apply periodic_tail_bounded_ctl hd hne (fun r => X (N₀ + j + r * L))
    intro r
    have h := seqWord_path X c hfit (N₀ + j + r * L) L
    rw [seqWord_shift_mul c hper L (N₀ + j) (by omega) r,
      show N₀ + j + r * L + L = N₀ + j + (r + 1) * L by ring] at h
    exact h
  choose Bf hBf using hj
  obtain ⟨B1, hB1⟩ := max_prefix_bound Bf L
  obtain ⟨B0, hB0⟩ := max_prefix_bound X N₀
  refine ⟨max B0 B1, fun N => ?_⟩
  rcases Nat.lt_or_ge N N₀ with h | h
  · exact (hB0 N h.le).trans (le_max_left _ _)
  · have hmd := Nat.mod_add_div (N - N₀) L
    have e : N₀ + (N - N₀) % L + (N - N₀) / L * L = N := by
      rw [Nat.mul_comm] at hmd
      omega
    have h1 := hBf ((N - N₀) % L) ((N - N₀) / L)
    rw [e] at h1
    exact (h1.trans (hB1 _ (Nat.mod_lt _ hL).le)).trans (le_max_right _ _)

/-- **Generic "an unbounded orbit is not eventually periodic".** At `d = 1` this is
`escaping_orbit_not_eventually_periodic` of 17E. -/
theorem unbounded_valleys_not_eventually_periodic_ctl {d : ℕ} (hd : d % 2 = 1) (X : ℕ → ℕ)
    (c : ℕ → Circuit) (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1)))
    (hunb : ∀ B, ∃ N, B < X N) {N₀ L : ℕ} (hL : 0 < L) :
    ¬ ∀ N, N₀ ≤ N → c (N + L) = c N := by
  intro hper
  obtain ⟨B, hB⟩ := eventually_periodic_valleys_bounded_ctl hd X c hfit hL hper
  obtain ⟨N, hN⟩ := hunb B
  have := hB N
  omega

/-- Unbounded valleys give an unbounded orbit of the control map. -/
theorem unbounded_valleys_escape_ctl {d : ℕ} (hd : d % 2 = 1) (X : ℕ → ℕ) (c : ℕ → Circuit)
    (hfit : ∀ N, CtlFits d (c N) (X N) (X (N + 1))) (hunb : ∀ B, ∃ N, B < X N) :
    ∀ B, ∃ k, B < ctlIter d k (X 0) := by
  intro B
  obtain ⟨N, hN⟩ := hunb B
  exact ⟨_, by rw [valley_seq_is_orbit_ctl hd X c hfit N]; exact hN⟩

/-- **The 17E escape structure is the `d = 1` instance of the generic theorems.** For an odd
escaping `n`, "infinitely many positive-defect circuits" and "not eventually periodic" follow
from the map-general theorems; the escape hypothesis enters only through the unboundedness
of the valleys (`escape_circuit_decomposition`). -/
theorem escape_structure_from_generic {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n) :
    (∀ N₀, ∃ N, N₀ ≤ N ∧ 0 < defectZ [orbitCircuit n N]) ∧
    (∀ N₀ L, 0 < L → ¬ ∀ N, N₀ ≤ N → orbitCircuit n (N + L) = orbitCircuit n N) := by
  have hodd : ∀ N, orbitValley n N % 2 = 1 := by
    intro N
    induction N with
    | zero => exact hn
    | succ N ih => exact (nextCircuit_fits ih).2.1
  have hfit : ∀ N, CtlFits 1 (orbitCircuit n N) (orbitValley n N) (orbitValley n (N + 1)) :=
    fun N => ctlFits_one_iff.mpr (nextCircuit_fits (hodd N)).1
  have hunb := (escape_circuit_decomposition hn hesc).2.2.2
  refine ⟨fun N₀ => ?_, fun N₀ L hL => ?_⟩
  · obtain ⟨N, hN, hpos⟩ :=
      unbounded_valleys_inf_pos_defect_ctl (orbitValley n) (orbitCircuit n) hfit hunb N₀
    exact ⟨N, hN, by rwa [ctlDefect_one] at hpos⟩
  · exact unbounded_valleys_not_eventually_periodic_ctl (by decide) (orbitValley n)
      (orbitCircuit n) hfit hunb hL

/-- The nontrivial `5n + 1` cycle through `13` (one circuit `(3, 4)`, ten steps, contracting
since `5^3 < 2^7`); it never reaches `1`. -/
theorem five_n_plus_one_cycle_13 :
    CtlFits 3 ⟨3, 4⟩ 13 13 ∧ ctlIter 3 10 13 = 13 ∧ (∀ t, ctlIter 3 t 13 ≠ 1) ∧
      5 ^ 3 < 2 ^ 7 := by
  have hc : ctlIter 3 10 13 = 13 := by decide
  have hsmall : ∀ s, s < 10 → ctlIter 3 s 13 ≠ 1 := by decide
  refine ⟨⟨5, by decide, by decide, by decide, by decide, by decide⟩, hc, fun t => ?_,
    by decide⟩
  rw [← Nat.div_add_mod t 10, ctlIter_periodic hc]
  exact hsmall _ (Nat.mod_lt _ (by decide))

/-- **`5n + 1` satisfies every structural escape theorem of 17E Pillar 2.**
1. No sequence follows an expanding circuit word (`2^S < 5^K`) forever.
2. Every infinite `5n + 1` circuit sequence with unbounded valleys has infinitely many
   positive-defect circuits, is not eventually periodic, and is an unbounded orbit of the
   map `5n + 1` itself.
3. Yet `5n + 1` has a nontrivial cycle at `13`: these theorems cannot separate `3n + 1`
   from a map with nontrivial cycles (and, conjecturally, divergent orbits). -/
theorem five_n_plus_one_escape_analogs :
    (∀ (w : List Circuit) (x : ℕ → ℕ), 2 ^ circuitSteps w < 5 ^ circuitOdds w →
      (∀ r, CtlPath 3 (x r) w (x (r + 1))) → False) ∧
    (∀ (X : ℕ → ℕ) (c : ℕ → Circuit), (∀ N, CtlFits 3 (c N) (X N) (X (N + 1))) →
      (∀ B, ∃ N, B < X N) →
      (∀ N₀, ∃ N, N₀ ≤ N ∧ 0 < ctlDefect 3 (c N)) ∧
      (∀ N₀ L, 0 < L → ¬ ∀ N, N₀ ≤ N → c (N + L) = c N) ∧
      (∀ B, ∃ k, B < ctlIter 3 k (X 0))) ∧
    (CtlFits 3 ⟨3, 4⟩ 13 13 ∧ ctlIter 3 10 13 = 13 ∧ ∀ t, ctlIter 3 t 13 ≠ 1) := by
  refine ⟨fun w x hexp hstep => ?_, fun X c hfit hunb => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact no_expanding_periodic_tail_ctl (d := 3) (by decide) hexp x hstep
  · exact unbounded_valleys_inf_pos_defect_ctl X c hfit hunb
  · exact fun N₀ L hL =>
      unbounded_valleys_not_eventually_periodic_ctl (by decide) X c hfit hunb hL
  · exact unbounded_valleys_escape_ctl (by decide) X c hfit hunb
  · exact ⟨five_n_plus_one_cycle_13.1, five_n_plus_one_cycle_13.2.1,
      five_n_plus_one_cycle_13.2.2.1⟩

/-- **The only `3n + 1`-specific ingredient of 17E Pillar 2 is the raw floor.**
The floor `raw_floor_6174023680` holds for `d = 1` and fails for `d = 3` already at `13`;
everything else in the escape analysis is the `d = 1` instance of a map-general theorem. -/
theorem three_n_plus_one_specific_ingredient :
    (∀ z, 0 < z → z < 6174023680 → ∃ t, ctlIter 1 t z = 1) ∧
    (∃ z, 0 < z ∧ z < 6174023680 ∧ ∀ t, ctlIter 3 t z ≠ 1) ∧
    (∀ n, (∀ B, ∃ k, B < ctlIter 1 k n) ↔ Escapes n) := by
  refine ⟨fun z hz hlt => ?_, ⟨13, by decide, by decide, five_n_plus_one_cycle_13.2.2.1⟩,
    fun n => ?_⟩
  · obtain ⟨t, ht⟩ := raw_floor_frozen_form z hz hlt
    exact ⟨t, by rw [ctlIter_one]; exact ht⟩
  · unfold Escapes
    simp only [ctlIter_one]

/-- One step of the sign-flipped control map `3n - 1`. -/
def stepMinus (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n - 1

/-- Iteration of `3n - 1`. -/
def iterMinus : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterMinus k (stepMinus n)

private theorem iterMinus_add (a b n : ℕ) :
    iterMinus (a + b) n = iterMinus b (iterMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterMinus]
  | succ a ih => simpa [Nat.succ_add, iterMinus] using ih (stepMinus n)

private theorem iterMinus_periodic {p n : ℕ} (h : iterMinus p n = n) (q s : ℕ) :
    iterMinus (p * q + s) n = iterMinus s n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) + s = p + (p * q + s) by ring, iterMinus_add, h, ih]

/-- **The 2-adic obstruction is false in form for `3n - 1`.** The cycles through `5`
(`K = 2`, `S = 3`) and `17` (`K = 7`, `S = 11`) of `3n - 1` are EXPANDING periodic circuit
tails (`2^3 < 3^2`, `2^11 < 3^7`) that never reach `1`.  In valley coordinates the cycle at
`5` is the constant positive solution of `2^3 x' + 5 = 3^2 x`: the offset has the opposite
sign, the invariant `E ξ + G` of `no_expanding_periodic_tail_ctl` becomes `E x - F`, and it
vanishes on the cycle.  So the obstruction passes the `3n - 1` control test only because of
the sign of the offset — not because of any property of orbits. -/
theorem three_n_minus_one_expanding_periodic_tail :
    (iterMinus 5 5 = 5 ∧ (∀ t, iterMinus t 5 ≠ 1) ∧ 2 ^ 3 < 3 ^ 2) ∧
    (iterMinus 18 17 = 17 ∧ (∀ t, iterMinus t 17 ≠ 1) ∧ 2 ^ 11 < 3 ^ 7) ∧
    (∃ x : ℕ → ℕ, (∀ r, 0 < x r) ∧ ∀ r, 2 ^ 3 * x (r + 1) + 5 = 3 ^ 2 * x r) := by
  have h5 : iterMinus 5 5 = 5 := by decide
  have h17 : iterMinus 18 17 = 17 := by decide
  have s5 : ∀ s, s < 5 → iterMinus s 5 ≠ 1 := by decide
  have s17 : ∀ s, s < 18 → iterMinus s 17 ≠ 1 := by decide
  refine ⟨⟨h5, fun t => ?_, by decide⟩, ⟨h17, fun t => ?_, by decide⟩,
    ⟨fun _ => 5, fun _ => by norm_num, fun _ => by norm_num⟩⟩
  · rw [← Nat.div_add_mod t 5, iterMinus_periodic h5]
    exact s5 _ (Nat.mod_lt _ (by decide))
  · rw [← Nat.div_add_mod t 18, iterMinus_periodic h17]
    exact s17 _ (Nat.mod_lt _ (by decide))

end Strike3

end Collatz.Wave17F

#print axioms Collatz.Wave17F.frozen_definitions_pinned
#print axioms Collatz.Wave17F.trivial_cycle_satisfies_flagship_hypotheses
#print axioms Collatz.Wave17F.flagship_hypotheses_nonvacuous
#print axioms Collatz.Wave17F.raw_floor_frozen_form
#print axioms Collatz.Wave17F.conjecture_iff_above_floor
#print axioms Collatz.Wave17F.non_convergent_orbit_ge_floor
#print axioms Collatz.Wave17F.pos_sign_ratio
#print axioms Collatz.Wave17F.seventy_two_anchored_to_frozen_iter
#print axioms Collatz.Wave17F.frozen_short_period_reaches_one
#print axioms Collatz.Wave17F.logGap_q19_enclosure
#print axioms Collatz.Wave17F.logGap_q21_enclosure
#print axioms Collatz.Wave17F.uniform_valley_floor_lt_circuits_div_gap
#print axioms Collatz.Wave17F.q21_uniform_floor_bound
#print axioms Collatz.Wave17F.tail_budget_table
#print axioms Collatz.Wave17F.corridor_shard_scaling_wall
#print axioms Collatz.Wave17F.raneySD_A_diag_ge
#print axioms Collatz.Wave17F.raney_logarithmic_r_ceiling
#print axioms Collatz.Wave17F.raney_r_ceiling_nat
#print axioms Collatz.Wave17F.raney_ceiling_blind_inequality
#print axioms Collatz.Wave17F.raney_admissible_r_blind_to_flat_corridor
#print axioms Collatz.Wave17F.raney_criterion_mono
#print axioms Collatz.Wave17F.raney_diag_criterion_mono
#print axioms Collatz.Wave17F.raney_ceiling_190537_exact
#print axioms Collatz.Wave17F.raney_fails_above_17_at_190537
#print axioms Collatz.Wave17F.raney_ceiling_barina_exact
#print axioms Collatz.Wave17F.raney_fails_above_43_at_barina
#print axioms Collatz.Wave17F.christoffel_unimodular_word
#print axioms Collatz.Wave17F.christoffel_neg_v_gap_lt
#print axioms Collatz.Wave17F.flat_twoOne_lt_of_pos_sign
#print axioms Collatz.Wave17F.multi_swap_size_bounds_hold_unconditionally
#print axioms Collatz.Wave17F.christoffel_twoOne_lt_balance
#print axioms Collatz.Wave17F.band_flat_multi_swap_silent_on_convergents
#print axioms Collatz.Wave17F.multi_swap_unbalanced_v_hypotheses_unsatisfiable
#print axioms Collatz.Wave17F.multi_swap_unbalanced_v_class_has_nonpositive_sign
#print axioms Collatz.Wave17F.one_swap_unbalanced_v_hypotheses_unsatisfiable
#print axioms Collatz.Wave17F.one_swap_unbalanced_u_class_has_nonpositive_sign
#print axioms Collatz.Wave17F.sbPair_standard
#print axioms Collatz.Wave17F.sbPair_sig
#print axioms Collatz.Wave17F.convergent_pairs_are_silent
#print axioms Collatz.Wave17F.ctlStep_one
#print axioms Collatz.Wave17F.ctlIter_one
#print axioms Collatz.Wave17F.ctlFits_one_iff
#print axioms Collatz.Wave17F.ctlPath_one_iff
#print axioms Collatz.Wave17F.CtlFits.iter_eq
#print axioms Collatz.Wave17F.CtlPath.iter_eq
#print axioms Collatz.Wave17F.CtlFits.affine
#print axioms Collatz.Wave17F.CtlPath.affine
#print axioms Collatz.Wave17F.no_expanding_periodic_tail_ctl
#print axioms Collatz.Wave17F.ctlDefect_one
#print axioms Collatz.Wave17F.CtlFits.le_of_nonpos_defect
#print axioms Collatz.Wave17F.unbounded_valleys_inf_pos_defect_ctl
#print axioms Collatz.Wave17F.seqWord_path
#print axioms Collatz.Wave17F.valley_seq_is_orbit_ctl
#print axioms Collatz.Wave17F.periodic_tail_bounded_ctl
#print axioms Collatz.Wave17F.eventually_periodic_valleys_bounded_ctl
#print axioms Collatz.Wave17F.unbounded_valleys_not_eventually_periodic_ctl
#print axioms Collatz.Wave17F.unbounded_valleys_escape_ctl
#print axioms Collatz.Wave17F.escape_structure_from_generic
#print axioms Collatz.Wave17F.five_n_plus_one_cycle_13
#print axioms Collatz.Wave17F.five_n_plus_one_escape_analogs
#print axioms Collatz.Wave17F.three_n_plus_one_specific_ingredient
#print axioms Collatz.Wave17F.three_n_minus_one_expanding_periodic_tail
