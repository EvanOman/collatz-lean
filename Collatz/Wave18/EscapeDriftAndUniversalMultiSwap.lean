import Collatz.Wave18.SeventyThreeCorridorAndDensity
import Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
import Collatz.Wave17.OddFloor190537AndSeventyThree
import Collatz.Wave16.ChristoffelCocycleAndFourPert
import Collatz.Wave15.FlatWordCorridorAndBoundedRise

/-!
# Wave 18C — `3n + 1` vs. `5n + 1` Escape-Drift Separation, Universal Smooth Multi-Swap Algebra, Bařina `2^71` Raney Cascade (`1 ≤ r ≤ 43`) & Bounded-Rise Tradeoffs

This module delivers three orthogonal mathematical advances (strictly targeted already-built
imports, zero monolithic `import Mathlib`, zero `sorry` / `admit` / `native_decide` / custom `axiom`):

## Pillar 1 — Genuine `3n + 1` vs. `5n + 1` Escape-Drift Separation (`log₂ 3 < 2 < log₂ 5`)
Proves genuinely `3n + 1`-specific escaping-orbit laws that strictly FAIL on the `5n + 1` control map:
- **`k_eq_one_circuit_strictly_decreases`:** On `3n + 1`, EVERY circuit with rise `k = 1` (for ANY
  fall `l ≥ 1`) satisfies `4 * y ≤ 3 * x + 1 < 4 * x` and hence `y < x` strictly for ALL `x ≥ 2`.
- **`escaping_3n1_no_bounded_rise_one`:** On EVERY odd escaping orbit of `3n + 1`, every
  non-decreasing valley pair requires an intervening rise `k_i ≥ 2`, NO escaping orbit can
  eventually use only `k_i = 1` circuits, and EVERY escaping orbit contains infinitely many rises
  `k_i ≥ 2`.
- **`escaping_3n1_high_rise_density_lower`:** Generalizes Wave 18A's cycle density obstructions to
  **escaping orbits** of `3n + 1`: on every odd escaping orbit, arbitrarily long subwords starting at
  any `N₀` simultaneously satisfy:
  - `10^10 * S < 15849625008 * K` (`S / K < 1.5849625008`),
  - `10^10 * m < 5849625008 * K` (`m / K < 0.5850`, average rise `K / m > 1.7095`),
  - `4150374992 * K < 10^10 * K_{≥ 2}` (`> 41.5037%` of ALL odd steps lie in rises `k_i ≥ 2`),
  - `17 * K ≤ 100 * trivCount w → 0 < riseExcessAboveTwo w` (`≥ 17%` `(1,1)` density forces rises
    `k_i ≥ 3`), and
  - the escaping-orbit defect-balance law `70951129 * m_neg + 170951129 * m_pos < 10^8 * K_pos + 12 * K`.
- **`five_n_plus_one_one_one_strictly_increases` & `five_n_plus_one_escape_drift_separation`:**
  Formalizes `5n + 1` (`fiveStep`, `fiveIter`, `FiveOneOneStep`), proving that `⟨1, 1⟩` steps satisfy
  `4 * y = 5 * x + 1 > 4 * x` (strictly INCREASING for ALL `x ≥ 1`!), and constructs explicit
  `⟨1, 1⟩`-only strictly increasing `5n + 1` chains `x_j = 2 * m * 4^(r - j) * 5^j - 1` of ARBITRARY
  length `r ≥ 1` (e.g., `7 → 9`, `127 → 159 → 199 → 249`) with `0%` rises `k_i ≥ 2` and `100%`
  `(1,1)` density, certifying sharp escape-drift separation between `3n + 1` and `5n + 1`.

## Pillar 2 — Universal Smooth Two-Circuit Multi-Swap (`t`-Swap) Algebra (`{c₁, c₂}`)
Generalizes Wave 17E's flat multi-swap algebra from `{(1,1), (2,1)}` to ARBITRARY two-circuit
alphabets `{c₁, c₂}` on top of Wave 16B's `StandardPair [c₁] [c₂] u v` and `cocycleDet`:
- **`standardPair_det_exact_exponents`:** Universal exact exponent identity
  `cocycleDet u v = 2^(S(v) - S(v₀)) * 3^(K(u) - K(u₀)) * cocycleDet u₀ v₀` for ANY `u₀, v₀`.
- **`universal_multi_swap_defectZ_jump`:** Exact `t`-swap cocycle jump
  `defectZ w = defectZ w₀ + cocycleDet [c₁] [c₂] * univSwapSum steps`.
- **`universal_multi_swap_exact_u_v_identities` & `universal_multi_swap_cycle_q_pinning`:** Exact
  universal `u`- and `v`-divisibility and `q_u, q_v` pinning identities for arbitrary `{c₁, c₂}`.
- **`universal_smooth_multi_swap_sunit_reduction`:** Automatic `{2, 3}`-cancelled divisibility
  `cutDen w₀ ∣ (cutDenZ v * univSwapSum steps + 2^{X_v} * 3^{Y_v})` and exact `q_u, q_v` pinning for
  EVERY `{2, 3}`-smooth alphabet (`oddCoprime3 |cocycleDet [c₁] [c₂]| = 1`).
- **`smooth_nonflat_alphabet_sign_obstructions`:** Complete all-word / all-multi-swap sign
  obstructions for `{(1,1), (1,2)}` (`Δ = 4`), `{(1,1), (2,2)}` (`Δ = 2`), `{(1,1), (1,3)}` (`Δ = 12`),
  and `{(2,1), (3,1)}` (`Δ = -36`), plus infinite non-mixed families.
- **`mixed_sign_smooth_32_42_multi_swap_obstruction`:** First all-`K` non-flat mixed-sign
  `{2, 3}`-smooth multi-swap obstruction on `{(3,2), (4,2)}` (`Δ = -648`, `cutDenZ = (+5, -17)`,
  `defectZ = (+14, +82)`), proving both `q_v`-pinning (`6174023679 * (3^{K(v)} - 2^{S(v)}) < 648 * q_v`)
  and an all-`K` Band-Strip `t`-swap size bound (`T13` + `Padé K^9`).
- **`mixed_sign_21_12_multi_swap_obstruction`:** Concrete mixed-sign multi-swap obstruction on
  `{(2,1), (1,2)}` (`Δ = 26 = 2 * 13`, mixed-sign in both `cutDenZ` and `defectZ`), proving
  `2`-cancelled `q_v`-pinning and exact 9-decimal alphabet ratio pinning (`8 * count(1,2) < count(2,1)`).

## Pillar 3 — Bařina `2^71` Raney Cascade (`1 ≤ r ≤ 43`, `> 17.59 Trillion` Sign Classes!) & Unconditional `K₀ = 190,537` Tradeoffs
- **`master_two_regime_contradiction_barina` & `raney_all_sign_classes_no_cycle_of_barina`:**
  Couples Wave 15D's `barina_min_odds_all_cycles` (`K ≥ 72,057,431,991` under `RawFloor 71`) with
  Wave 17D's `raney_self_damped_K_bound`, closing ALL `2^r` sign classes for EVERY **`1 ≤ r ≤ 43`**
  (**`17,592,186,044,414` sign classes — over 17.59 TRILLION!**).
- **`raney_fixed_q_caps_of_barina`:** Upgraded arbitrary-position fixed-`q` caps under `RawFloor 71`
  (`q ≤ 1 → r ≤ 686,181,561`, `q ≤ 2 → r ≤ 426,260,553`, `q ≤ 3 → r ≤ 270,088,774`,
  `q ≤ 4 → r ≤ 167,097,167`, `q ≤ 5 → r ≤ 105,586,215`).
- **`bounded_rise_no_cycle_unconditional_190537` & `max_rise_lower_bound_of_small_m`:**
  Upgrades Wave 15D's `79,335 ≤ B * m` to **`190,537 ≤ B * m`**, proves that `B = 2` cycles must
  have `m ≥ 95,269` AND `> 83.0074%` of all odd steps in rise-2 circuits, and proves exact
  unconditional `max_rise ≥ ⌈190,537 / m⌉` tradeoffs (`m ≤ 95,268 ⇒ max_rise ≥ 3`,
  `m ≤ 10,000 ⇒ max_rise ≥ 20`, `m ≤ 1,000 ⇒ max_rise ≥ 191`, `m ≤ 73 ⇒ max_rise ≥ 2,611`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave18.EscapeDriftAndUniversalMultiSwap

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave12.RedTeam Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord countOneOne countTwoOne cutDenZ cutDenZ_append RawFloor
  barina_min_odds_all_cycles odds_le_of_bounded_rise)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16D (posDefectCount segPosCount)
open Collatz.Wave17.GlobalSixPertAndStripSwaps
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
open Collatz.Wave18.SeventyThreeCorridorAndDensity

/-! ## Section 0: Shared Self-Contained Elementary Helpers -/

section SharedHelpers

/-- Certified 26-digit rational enclosure of `Real.log 2` and `Real.log 3` from
`Collatz.Theory.EffectiveLinearFormsAndPade.log_two_three_enclosure`. -/
private theorem log23_enclosure_18c :
    (69314718055994530941723212 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 2 ∧
    (10 : ℝ) ^ 26 * Real.log 2 ≤ (69314718055994530941723213 : ℝ) ∧
    (109861228866810969139524523 : ℝ) ≤ (10 : ℝ) ^ 26 * Real.log 3 ∧
    (10 : ℝ) ^ 26 * Real.log 3 ≤ (109861228866810969139524524 : ℝ) := by
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log_two_three_enclosure 29 34 25
  have c1 : 69314718055994530941723212000 ≤ log2Lo 29 34 25 := by decide +kernel
  have c2 : log2Hi 29 34 25 ≤ 69314718055994530941723213000 := by decide +kernel
  have c3 : 109861228866810969139524523000 ≤ log3Lo 29 34 25 := by decide +kernel
  have c4 : log3Hi 29 34 25 ≤ 109861228866810969139524524000 := by decide +kernel
  have r1 : (69314718055994530941723212000 : ℝ) ≤ log2Lo 29 34 25 := by exact_mod_cast c1
  have r2 : (log2Hi 29 34 25 : ℝ) ≤ 69314718055994530941723213000 := by exact_mod_cast c2
  have r3 : (109861228866810969139524523000 : ℝ) ≤ log3Lo 29 34 25 := by exact_mod_cast c3
  have r4 : (log3Hi 29 34 25 : ℝ) ≤ 109861228866810969139524524000 := by exact_mod_cast c4
  have h10 : (10 : ℝ) ^ 29 = 1000 * (10 : ℝ) ^ 26 := by norm_num
  rw [h10] at h2lo h2hi h3lo h3hi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem steps_eq_odds_add_falls_18c (w : List Circuit) :
    circuitSteps w = circuitOdds w + circuitFalls w := by
  induction w with
  | nil => simp [circuitSteps, circuitOdds, circuitFalls]
  | cons c rest ih =>
    simp only [circuitSteps, circuitOdds, circuitFalls, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem validWord_of_path_18c {x y : ℕ} {cs : List Circuit} (p : CircuitPath x cs y) :
    ValidWord cs := by
  induction p with
  | nil => intro c hc; cases hc
  | cons hf _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · obtain ⟨_, hk, hl, _, _, _⟩ := hf
      exact ⟨hk, hl⟩
    · exact ih c hmem

private theorem length_le_falls_18c {w : List Circuit} (hv : ValidWord w) :
    w.length ≤ circuitFalls w := by
  induction w with
  | nil => simp [circuitFalls]
  | cons c rest ih =>
    have hc := (hv c (by simp)).2
    have hr := ih (fun d hd => hv d (by simp [hd]))
    simp only [List.length_cons, circuitFalls, List.map_cons, List.sum_cons] at hr ⊢
    omega

private theorem odds_split_rise_one_18c {w : List Circuit} (hv : ValidWord w) :
    circuitOdds w = riseOneCount w + highRiseOdds w := by
  induction w with
  | nil => simp [circuitOdds, riseOneCount, highRiseOdds]
  | cons c rest ih =>
    have hc := (hv c (by simp)).1
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    simp only [circuitOdds, riseOneCount, highRiseOdds, List.map_cons, List.sum_cons,
      List.countP_cons, List.filter_cons] at hrest ⊢
    by_cases h1 : c.rise = 1
    · simp only [h1, decide_true, ↓reduceIte]
      have hd : decide (2 ≤ 1) = false := rfl
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hge2 : 2 ≤ c.rise := by omega
      simp only [h1, hge2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

private theorem odds_eq_two_len_sub_riseOne_add_excess_18c {w : List Circuit} (hv : ValidWord w) :
    circuitOdds w + riseOneCount w = 2 * w.length + riseExcessAboveTwo w := by
  induction w with
  | nil => simp [circuitOdds, riseOneCount, riseExcessAboveTwo]
  | cons c rest ih =>
    have hc := (hv c (by simp)).1
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    simp only [circuitOdds, riseOneCount, riseExcessAboveTwo, List.map_cons, List.sum_cons,
      List.countP_cons, List.length_cons] at hrest ⊢
    by_cases h1 : c.rise = 1
    · simp only [h1, decide_true, ↓reduceIte]; omega
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem triv_le_riseOne_18c (w : List Circuit) : trivCount w ≤ riseOneCount w := by
  unfold trivCount riseOneCount
  refine List.countP_mono_left fun c _ hc => ?_
  simp only [decide_eq_true_eq] at hc ⊢
  rw [hc]

private theorem nonpos_defect_circuit_log_surplus_18c {c : Circuit} (hl : 1 ≤ c.fall)
    (hd : defectZ [c] ≤ 0) :
    2 * Real.log 2 - Real.log 3 ≤
      ((c.rise + c.fall : ℕ) : ℝ) * Real.log 2 - (c.rise : ℝ) * Real.log 3 := by
  rw [defectZ_singleton] at hd
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ c.fall := by
    have : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
    exact_mod_cast this
  have h2k_pos : (0 : ℤ) ≤ (2 : ℤ) ^ c.rise := by positivity
  have h2kl : (2 : ℤ) * (2 : ℤ) ^ c.rise ≤ (2 : ℤ) ^ (c.rise + c.fall) := by
    rw [pow_add]
    have := mul_le_mul_of_nonneg_left h2l h2k_pos
    linarith
  have h43R : (4 : ℝ) * (3 : ℝ) ^ c.rise ≤ (3 : ℝ) * (2 : ℝ) ^ (c.rise + c.fall) := by
    exact_mod_cast (by linarith : (4 : ℤ) * (3 : ℤ) ^ c.rise ≤ (3 : ℤ) * (2 : ℤ) ^ (c.rise + c.fall))
  have hlog := Real.log_le_log (by positivity) h43R
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  rw [hlog4] at hlog
  push_cast at hlog ⊢
  linarith

private theorem word_defect_log_lower_18c {w : List Circuit} (hv : ValidWord w) :
    (nonposDefectCount w : ℝ) * (2 * Real.log 2 - Real.log 3) +
      (posDefectCount w : ℝ) * Real.log 2 -
      (posDefectOdds w : ℝ) * (Real.log 3 - Real.log 2) ≤
      (circuitSteps w : ℝ) * Real.log 2 - (circuitOdds w : ℝ) * Real.log 3 := by
  induction w with
  | nil =>
    simp [nonposDefectCount, posDefectCount, posDefectOdds, circuitSteps, circuitOdds]
  | cons c rest ih =>
    have hc := hv c (by simp)
    have hrest := ih (fun d hd => hv d (by simp [hd]))
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    simp only [nonposDefectCount, posDefectCount, posDefectOdds, circuitSteps, circuitOdds,
      List.countP_cons, List.filter_cons, List.map_cons, List.sum_cons] at hrest ⊢
    by_cases hpos : 0 < defectZ [c]
    · have hnot : ¬ defectZ [c] ≤ 0 := by omega
      simp only [hpos, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_zero]
      have hfl : (1 : ℝ) ≤ (c.fall : ℝ) := by exact_mod_cast hc.2
      nlinarith
    · have hle : defectZ [c] ≤ 0 := by omega
      simp only [hpos, hle, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, add_zero]
      have hsurp := nonpos_defect_circuit_log_surplus_18c hc.2 hle
      push_cast at hsurp
      linarith

private theorem orbitValley_odd_18c {n : ℕ} (hn : n % 2 = 1) : ∀ N, orbitValley n N % 2 = 1
  | 0 => hn
  | N + 1 => (nextCircuit_fits (orbitValley_odd_18c hn N)).2.1

private theorem orbitSubword_valid_and_len {n : ℕ} (hn : n % 2 = 1) (N₀ len : ℕ) :
    ValidWord (orbitSubword n N₀ len) ∧ (orbitSubword n N₀ len).length = len := by
  induction len with
  | zero => exact ⟨fun _ hc => (by cases hc), rfl⟩
  | succ len ih =>
    have hfit := (nextCircuit_fits (orbitValley_odd_18c hn (N₀ + len))).1
    obtain ⟨_, hk, hl, _, _, _⟩ := hfit
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [orbitSubword, List.mem_append, List.mem_singleton] at hc
      rcases hc with h1 | rfl
      · exact ih.1 c h1
      · exact ⟨hk, hl⟩
    · simp only [orbitSubword, List.length_append, List.length_singleton, ih.2]

private theorem max_prefix_bound_18c (f : ℕ → ℕ) : ∀ N, ∃ B, ∀ j ≤ N, f j ≤ B
  | 0 => ⟨f 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
  | N + 1 =>
    let ⟨B, hB⟩ := max_prefix_bound_18c f N
    ⟨max B (f (N + 1)), fun j hj => by
      rcases (by omega : j ≤ N ∨ j = N + 1) with hle | rfl
      · exact (hB j hle).trans (le_max_left _ _)
      · exact le_max_right _ _⟩

end SharedHelpers

/-! ## Section 1: Pillar 1 — Genuine `3n + 1` vs. `5n + 1` Escape-Drift Separation -/

section Pillar1EscapeDrift

/-- **Pillar 1.1 — Every Rise-1 Circuit on `3n + 1` Strictly Contracts (`4 y ≤ 3 x + 1 < 4 x`):**
For EVERY circuit `c` with `c.rise = 1` (and ANY `c.fall ≥ 1`) and EVERY `x ≥ 2`, `c.Fits x y`
implies `4 * y ≤ 3 * x + 1 < 4 * x` and hence `y < x` strictly. -/
theorem k_eq_one_circuit_strictly_decreases {c : Circuit} {x y : ℕ}
    (hf : c.Fits x y) (hk1 : c.rise = 1) (hx : 2 ≤ x) :
    4 * y ≤ 3 * x + 1 ∧ 3 * x + 1 < 4 * x ∧ y < x := by
  obtain ⟨a, _, hl, hxeq, hyeq, _⟩ := hf
  rw [hk1, pow_one] at hxeq hyeq
  have hstep : 2 ^ (c.fall + 1) * y = 3 * x + 1 := by
    have h2 : 2 ^ (c.fall + 1) * y = 2 * (2 ^ c.fall * y) := by rw [pow_succ]; ring
    have h3 : 2 * (2 ^ c.fall * y + 1) = 3 * (2 * a) := by rw [hyeq]; ring
    rw [← hxeq] at h3
    omega
  have hpow4 : 4 ≤ 2 ^ (c.fall + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (c.fall + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have h4y : 4 * y ≤ 3 * x + 1 := by
    calc 4 * y ≤ 2 ^ (c.fall + 1) * y := Nat.mul_le_mul_right y hpow4
      _ = 3 * x + 1 := hstep
  exact ⟨h4y, by omega, by omega⟩

/-- **Pillar 1.2 — No Escaping `3n + 1` Orbit Can Have Bounded Rise `1`:**
On EVERY odd escaping orbit `n` of `3n + 1`:
1. Between ANY two non-decreasing valleys `orbitValley n N₁ ≤ orbitValley n N₂` (`N₁ < N₂`), there
   MUST exist an index `j` (`N₁ ≤ j < N₂`) with rise `2 ≤ (orbitCircuit n j).rise`.
2. NO escaping orbit can eventually use only `k_i = 1` circuits.
3. EVERY escaping orbit contains infinitely many circuits with rise `k_i ≥ 2`. -/
theorem escaping_3n1_no_bounded_rise_one {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n) :
    (∀ N₁ N₂, N₁ < N₂ → orbitValley n N₁ ≤ orbitValley n N₂ →
      ∃ j, N₁ ≤ j ∧ j < N₂ ∧ 2 ≤ (orbitCircuit n j).rise) ∧
    (¬ ∃ N₀, ∀ j, N₀ ≤ j → (orbitCircuit n j).rise = 1) ∧
    (∀ N₀, ∃ j, N₀ ≤ j ∧ 2 ≤ (orbitCircuit n j).rise) := by
  have hfloor := (escape_circuit_decomposition hn hesc).2.2.1
  have hunbdd := (escape_circuit_decomposition hn hesc).2.2.2
  have hrec : ∀ N₁ N₂, N₁ < N₂ → orbitValley n N₁ ≤ orbitValley n N₂ →
      ∃ j, N₁ ≤ j ∧ j < N₂ ∧ 2 ≤ (orbitCircuit n j).rise := by
    intro N₁ N₂ hlt hle
    by_contra hnot
    push Not at hnot
    have hdec : ∀ d, 1 ≤ d → N₁ + d ≤ N₂ → orbitValley n (N₁ + d) < orbitValley n N₁ := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        intro hleN
        have hfit := (nextCircuit_fits (orbitValley_odd_18c hn (N₁ + d))).1
        have hk_pos : 0 < (nextCircuit (orbitValley n (N₁ + d))).rise := by
          obtain ⟨_, hk_p, _, _, _, _⟩ := hfit; exact hk_p
        have hk1 : (orbitCircuit n (N₁ + d)).rise = 1 := by
          have := hnot (N₁ + d) (by omega) (by omega)
          change (nextCircuit (orbitValley n (N₁ + d))).rise < 2 at this
          change (nextCircuit (orbitValley n (N₁ + d))).rise = 1
          omega
        have hge2 : 2 ≤ orbitValley n (N₁ + d) :=
          (by decide : 2 ≤ 6174023680).trans (hfloor (N₁ + d))
        have hstep_lt : orbitValley n (N₁ + d + 1) < orbitValley n (N₁ + d) :=
          (k_eq_one_circuit_strictly_decreases hfit hk1 hge2).2.2
        rcases (by omega : d = 0 ∨ 1 ≤ d) with rfl | hd1
        · simpa using hstep_lt
        · exact hstep_lt.trans (ih hd1 (by omega))
    have := hdec (N₂ - N₁) (by omega) (by omega)
    rw [show N₁ + (N₂ - N₁) = N₂ by omega] at this
    omega
  have hinf : ∀ N₀, ∃ j, N₀ ≤ j ∧ 2 ≤ (orbitCircuit n j).rise := by
    intro N₀
    obtain ⟨B₀, hB₀⟩ := max_prefix_bound_18c (orbitValley n) N₀
    obtain ⟨N₂, hN₂⟩ := hunbdd (max B₀ (orbitValley n N₀))
    have hgt : N₀ < N₂ := by
      by_contra hle
      have := hB₀ N₂ (Nat.le_of_not_lt hle)
      omega
    obtain ⟨j, hj1, _, hj2⟩ := hrec N₀ N₂ hgt (by omega)
    exact ⟨j, hj1, hj2⟩
  refine ⟨hrec, ?_, hinf⟩
  rintro ⟨N₀, hN₀⟩
  obtain ⟨j, hj, hge2⟩ := hinf N₀
  have := hN₀ j hj
  omega

/-- **Pillar 1.3 Flagship — Escaping-Orbit High-Rise & Defect-Balance Density Laws (`3n + 1`):**
Generalizes Wave 18A's `cycle_high_rise_density_lower`, `cycle_circuit_density_upper`,
`cycle_trivial_vs_high_rise_density`, and `cycle_pos_defect_rise_density_lower` to **ESCAPING ORBITS**:
on ANY odd escaping orbit `n` of `3n + 1`, for EVERY starting index `N₀` and EVERY minimum length
`M ≥ 1`, there exists `len ≥ M` such that the subword `w := orbitSubword n N₀ len` satisfies:
1. `10^10 * S < 15849625008 * K` (`S / K < 1.5849625008`),
2. `10^10 * m < 5849625008 * K` (`m / K < 0.5850`, average rise `K / m > 1.7095`),
3. **`4150374992 * K < 10^10 * highRiseOdds w`** (`> 41.5037%` of ALL odd steps lie in rises `k_i ≥ 2`!),
4. `10^10 * riseOneCount w < 1699250016 * K + 10^10 * riseExcessAboveTwo w`,
5. Whenever `17 * K ≤ 100 * trivCount w` (`≥ 17%` `(1,1)`-density on that growing prefix), it
   forces rises of height `k_i ≥ 3` (`0 < riseExcessAboveTwo w`), AND
6. `70951129 * nonposDefectCount w + 170951129 * posDefectCount w < 10^8 * posDefectOdds w + 12 * K`. -/
theorem escaping_3n1_high_rise_density_lower {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    (N₀ M : ℕ) (hM : 1 ≤ M) :
    ∃ len ≥ M,
      let w := orbitSubword n N₀ len
      10000000000 * circuitSteps w < 15849625008 * circuitOdds w ∧
      10000000000 * w.length < 5849625008 * circuitOdds w ∧
      4150374992 * circuitOdds w < 10000000000 * highRiseOdds w ∧
      10000000000 * riseOneCount w < 1699250016 * circuitOdds w + 10000000000 * riseExcessAboveTwo w ∧
      (17 * circuitOdds w ≤ 100 * trivCount w → 0 < riseExcessAboveTwo w) ∧
      70951129 * nonposDefectCount w + 170951129 * posDefectCount w <
        100000000 * posDefectOdds w + 12 * circuitOdds w := by
  obtain ⟨len, hlen, hgap, _⟩ := escaping_orbit_step_ratio_inf_often hn hesc N₀ M hM
  set w := orbitSubword n N₀ len
  have hval : ValidWord w := (orbitSubword_valid_and_len hn N₀ len).1
  have hlen_w : w.length = len := (orbitSubword_valid_and_len hn N₀ len).2
  have hKpos_nat : 0 < circuitOdds w := by
    have hle : w.length ≤ circuitOdds w := by
      have aux : ∀ ds : List Circuit, ValidWord ds → ds.length ≤ circuitOdds ds := by
        intro ds
        induction ds with
        | nil => intro _; simp [circuitOdds]
        | cons c rest ih =>
          intro hds
          have hc := (hds c (by simp)).1
          have hr := ih (fun d hd => hds d (by simp [hd]))
          change rest.length + 1 ≤ c.rise + circuitOdds rest
          omega
      exact aux w hval
    omega
  have hKpos : (0 : ℝ) < (circuitOdds w : ℝ) := by exact_mod_cast hKpos_nat
  obtain ⟨h2lo, h2hi, h3lo, h3hi⟩ := log23_enclosure_18c
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
  -- 1. `10^10 * S < 15849625008 * K`
  have hS_ub : 10000000000 * circuitSteps w < 15849625008 * circuitOdds w := by
    have hcoeff26 : (10000000000 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 3 +
        (10 : ℝ) ^ 26 * (2 / (43218165759 : ℝ))) <
        (15849625008 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 2) := by
      norm_num at h2lo h3hi ⊢; linarith
    have hcoeff : (10000000000 : ℝ) * (Real.log 3 + 2 / (43218165759 : ℝ)) <
        (15849625008 : ℝ) * Real.log 2 := by
      nlinarith
    have hS_mul : (circuitSteps w : ℝ) * Real.log 2 <
        (circuitOdds w : ℝ) * (Real.log 3 + 2 / (43218165759 : ℝ)) := by
      have : 2 * (circuitOdds w : ℝ) / (43218165759 : ℝ) =
          (circuitOdds w : ℝ) * (2 / (43218165759 : ℝ)) := by ring
      linarith
    have hln2_pos : (0 : ℝ) < Real.log 2 := by nlinarith
    have hR : (10000000000 : ℝ) * (circuitSteps w : ℝ) <
        (15849625008 : ℝ) * (circuitOdds w : ℝ) := by
      have h1 : (10000000000 : ℝ) * (circuitSteps w : ℝ) * Real.log 2 <
          (15849625008 : ℝ) * (circuitOdds w : ℝ) * Real.log 2 := by nlinarith
      exact lt_of_mul_lt_mul_right h1 hln2_pos.le
    exact_mod_cast hR
  -- 2. `10^10 * m < 5849625008 * K`
  have hS_split := steps_eq_odds_add_falls_18c w
  have hlen_le_F := length_le_falls_18c hval
  have hm_ub : 10000000000 * w.length < 5849625008 * circuitOdds w := by omega
  -- 3. `4150374992 * K < 10^10 * highRiseOdds w`
  have hsplit_r1 := odds_split_rise_one_18c hval
  have hr1_le : riseOneCount w ≤ w.length := List.countP_le_length
  have hhi_lb : 4150374992 * circuitOdds w < 10000000000 * highRiseOdds w := by omega
  -- 4 & 5. Excess rise & 17% forcing
  have hid_ex := odds_eq_two_len_sub_riseOne_add_excess_18c hval
  have hex : 10000000000 * riseOneCount w <
      1699250016 * circuitOdds w + 10000000000 * riseExcessAboveTwo w := by omega
  have htriv_le := triv_le_riseOne_18c w
  have h17 : 17 * circuitOdds w ≤ 100 * trivCount w → 0 < riseExcessAboveTwo w := by
    intro h; omega
  -- 6. Escaping-orbit defect-balance law
  have hdef_bal : 70951129 * nonposDefectCount w + 170951129 * posDefectCount w <
      100000000 * posDefectOdds w + 12 * circuitOdds w := by
    have hlow := word_defect_log_lower_18c hval
    have hlog32_pos : (0 : ℝ) < Real.log 3 - Real.log 2 := by nlinarith
    have hc1 : (70951129 : ℝ) * (Real.log 3 - Real.log 2) <
        (100000000 : ℝ) * (2 * Real.log 2 - Real.log 3) := by nlinarith
    have hc2 : (170951129 : ℝ) * (Real.log 3 - Real.log 2) <
        (100000000 : ℝ) * Real.log 2 := by nlinarith
    have hc3 : (100000000 : ℝ) * (2 / (43218165759 : ℝ)) <
        (12 : ℝ) * (Real.log 3 - Real.log 2) := by
      have : (100000000 : ℝ) * ((10 : ℝ) ^ 26 * (2 / (43218165759 : ℝ))) <
          (12 : ℝ) * ((10 : ℝ) ^ 26 * Real.log 3 - (10 : ℝ) ^ 26 * Real.log 2) := by
        norm_num at h2hi h3lo ⊢; linarith
      nlinarith
    have hmn : (0 : ℝ) ≤ (nonposDefectCount w : ℝ) := Nat.cast_nonneg _
    have hmp : (0 : ℝ) ≤ (posDefectCount w : ℝ) := Nat.cast_nonneg _
    have hR : ((70951129 * nonposDefectCount w + 170951129 * posDefectCount w : ℕ) : ℝ) <
        ((100000000 * posDefectOdds w + 12 * circuitOdds w : ℕ) : ℝ) := by
      push_cast
      have hmul : (100000000 : ℝ) * ((nonposDefectCount w : ℝ) * (2 * Real.log 2 - Real.log 3) +
          (posDefectCount w : ℝ) * Real.log 2) <
          (100000000 : ℝ) * ((posDefectOdds w : ℝ) * (Real.log 3 - Real.log 2) +
            (circuitOdds w : ℝ) * (2 / (43218165759 : ℝ))) := by
        have : 2 * (circuitOdds w : ℝ) / (43218165759 : ℝ) =
            (circuitOdds w : ℝ) * (2 / (43218165759 : ℝ)) := by ring
        nlinarith
      nlinarith
    exact_mod_cast hR
  exact ⟨len, hlen, hS_ub, hm_ub, hhi_lb, hex, h17, hdef_bal⟩

/-! ### Explicit `5n + 1` Control-Map Formalization & Witness Chains -/

/-- One Collatz-type step of the `5n + 1` control map: `n / 2` if even, `5n + 1` if odd. -/
def fiveStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 5 * n + 1

/-- `t`-fold iteration of `fiveStep`. -/
def fiveIter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => fiveIter t (fiveStep n)

private theorem fiveIter_add (a b n : ℕ) : fiveIter (a + b) n = fiveIter b (fiveIter a n) := by
  induction a generalizing n with
  | zero => simp [fiveIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (fiveStep n)

/-- A `⟨1, 1⟩` circuit step on the `5n + 1` map: odd `x ↦ 5x + 1 ↦ (5x + 1)/2 ↦ (5x + 1)/4 = y`
with `y` odd (`4 * y = 5 * x + 1`). -/
def FiveOneOneStep (x y : ℕ) : Prop :=
  x % 2 = 1 ∧ y % 2 = 1 ∧ 4 * y = 5 * x + 1

/-- **Pillar 1.4a — `⟨1, 1⟩` Circuits STRICTLY INCREASE on `5n + 1` (Exact Opposite of `3n + 1`!):**
Every `FiveOneOneStep x y` on `5n + 1` executes in 3 `fiveStep` ticks (`fiveIter 3 x = y`) and
satisfies `4 * y = 5 * x + 1 > 4 * x`, hence `x < y` strictly for ALL `x ≥ 1`! -/
theorem five_n_plus_one_one_one_strictly_increases {x y : ℕ} (h : FiveOneOneStep x y) :
    fiveIter 3 x = y ∧ 4 * y = 5 * x + 1 ∧ 4 * x < 4 * y ∧ x < y := by
  obtain ⟨hxodd, _, h4y⟩ := h
  have h1 : fiveStep x = 4 * y := by
    unfold fiveStep
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega
  have h2 : fiveStep (4 * y) = 2 * y := by
    unfold fiveStep
    have hev : (4 * y) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]
    omega
  have h3 : fiveStep (2 * y) = y := by
    unfold fiveStep
    have hev : (2 * y) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]
    omega
  have hiter3 : fiveIter 3 x = y := by
    simp only [fiveIter, h1, h2, h3]
  exact ⟨hiter3, h4y, by omega, by omega⟩

/-- Explicit `j`-th valley of the `r`-step `⟨1, 1⟩`-only `5n + 1` chain:
`fiveChainVal r m j = 2 * m * 4^(r - j) * 5^j - 1`. -/
def fiveChainVal (r m j : ℕ) : ℕ :=
  2 * m * 4 ^ (r - j) * 5 ^ j - 1

/-- **Pillar 1.4b Flagship — Sharp `3n + 1` vs. `5n + 1` Escape-Drift Separation Witness:**
For EVERY chain length `r ≥ 1` and EVERY multiplier `m ≥ 1`, the explicit `5n + 1` sequence
`x_j = 2 * m * 4^(r - j) * 5^j - 1` (`0 ≤ j ≤ r`) follows ONLY `⟨1, 1⟩` circuits (`w_r = ⟨1,1⟩^r`),
strictly INCREASING at every step (`x_0 < x_1 < ... < x_r`), with:
- `FiveOneOneStep (x_j) (x_{j+1})` and `fiveIter 3 (x_j) = x_{j+1}` for ALL `j < r`,
- `fiveIter (3 * r) (x_0) = x_r`, `x_0 < x_r`, and `4^r * (x_r + 1) = 5^r * (x_0 + 1)`,
- Concrete verified witnesses `7 → 9` (`r = 1`) and `127 → 159 → 199 → 249` (`r = 3`), AND
- The circuit word `w_r = List.replicate r ⟨1, 1⟩` has **`highRiseOdds w_r = 0`** (`0%` rises
  `k_i ≥ 2`), `w_r.length = circuitOdds w_r` (`100%` circuit density, violating `m / K < 0.5850`),
  AND `17 * circuitOdds w_r ≤ 100 * trivCount w_r ∧ riseExcessAboveTwo w_r = 0` (violating every
  single `3n + 1` escaping-orbit density law of `escaping_3n1_high_rise_density_lower`!). -/
theorem five_n_plus_one_escape_drift_separation :
    (∀ r m : ℕ, 1 ≤ r → 1 ≤ m →
      (∀ j, j < r →
        FiveOneOneStep (fiveChainVal r m j) (fiveChainVal r m (j + 1)) ∧
        fiveIter 3 (fiveChainVal r m j) = fiveChainVal r m (j + 1) ∧
        fiveChainVal r m j < fiveChainVal r m (j + 1)) ∧
      fiveIter (3 * r) (fiveChainVal r m 0) = fiveChainVal r m r ∧
      fiveChainVal r m 0 < fiveChainVal r m r ∧
      4 ^ r * (fiveChainVal r m r + 1) = 5 ^ r * (fiveChainVal r m 0 + 1) ∧
      let w := List.replicate r (⟨1, 1⟩ : Circuit)
      highRiseOdds w = 0 ∧
      ¬ (4150374992 * circuitOdds w < 10000000000 * highRiseOdds w) ∧
      ¬ (10000000000 * w.length < 5849625008 * circuitOdds w) ∧
      (17 * circuitOdds w ≤ 100 * trivCount w ∧ riseExcessAboveTwo w = 0)) ∧
    (FiveOneOneStep 7 9 ∧ fiveIter 3 7 = 9) ∧
    (FiveOneOneStep 127 159 ∧ FiveOneOneStep 159 199 ∧ FiveOneOneStep 199 249 ∧
      fiveIter 9 127 = 249) := by
  have hval_pos : ∀ r m j, 1 ≤ m → 1 ≤ 2 * m * 4 ^ (r - j) * 5 ^ j := by
    intro r m j hm
    have hpos : 0 < 2 * m * 4 ^ (r - j) * 5 ^ j := by positivity
    omega
  have hval_odd : ∀ r m j, 1 ≤ m → fiveChainVal r m j % 2 = 1 := by
    intro r m j hm
    unfold fiveChainVal
    have hge := hval_pos r m j hm
    have hev : (2 * m * 4 ^ (r - j) * 5 ^ j) % 2 = 0 := by
      have : 2 * m * 4 ^ (r - j) * 5 ^ j = 2 * (m * 4 ^ (r - j) * 5 ^ j) := by ring
      rw [this]; exact Nat.mul_mod_right 2 _
    omega
  have hstep_fn : ∀ r m j, 1 ≤ m → j < r →
      FiveOneOneStep (fiveChainVal r m j) (fiveChainVal r m (j + 1)) := by
    intro r m j hm hj
    refine ⟨hval_odd r m j hm, hval_odd r m (j + 1) hm, ?_⟩
    have hge0 := hval_pos r m j hm
    have hge1 := hval_pos r m (j + 1) hm
    have hsub : r - j = (r - (j + 1)) + 1 := by omega
    have halg : 4 * (2 * m * 4 ^ (r - (j + 1)) * 5 ^ (j + 1)) =
        5 * (2 * m * 4 ^ (r - j) * 5 ^ j) := by
      rw [hsub, pow_succ, pow_succ]; ring
    unfold fiveChainVal
    omega
  have hword_stats : ∀ r : ℕ,
      circuitOdds (List.replicate r (⟨1, 1⟩ : Circuit)) = r ∧
      highRiseOdds (List.replicate r (⟨1, 1⟩ : Circuit)) = 0 ∧
      trivCount (List.replicate r (⟨1, 1⟩ : Circuit)) = r ∧
      riseExcessAboveTwo (List.replicate r (⟨1, 1⟩ : Circuit)) = 0 := by
    intro r
    induction r with
    | zero => simp [circuitOdds, highRiseOdds, trivCount, riseExcessAboveTwo]
    | succ r ih =>
      obtain ⟨hK, hhi, htr, hex⟩ := ih
      simp only [List.replicate_succ, circuitOdds, highRiseOdds, trivCount, riseExcessAboveTwo,
        List.map_cons, List.sum_cons, List.filter_cons, List.countP_cons] at hK hhi htr hex ⊢
      have hd : decide (2 ≤ (1 : ℕ)) = false := rfl
      simp only [hd, decide_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hhi, by omega, by omega⟩
  refine ⟨?_, ⟨⟨by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
     ⟨by decide, by decide, by decide⟩, by decide⟩⟩
  intro r m hr hm
  have hsteps : ∀ j, j < r →
      FiveOneOneStep (fiveChainVal r m j) (fiveChainVal r m (j + 1)) ∧
      fiveIter 3 (fiveChainVal r m j) = fiveChainVal r m (j + 1) ∧
      fiveChainVal r m j < fiveChainVal r m (j + 1) := by
    intro j hj
    have hs := hstep_fn r m j hm hj
    have hinc := five_n_plus_one_one_one_strictly_increases hs
    exact ⟨hs, hinc.1, hinc.2.2.2⟩
  have hiter_k : ∀ k, k ≤ r → fiveIter (3 * k) (fiveChainVal r m 0) = fiveChainVal r m k := by
    intro k
    induction k with
    | zero => intro _; simp [fiveIter]
    | succ k ih =>
      intro hk
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, fiveIter_add, ih (by omega)]
      exact (hsteps k (by omega)).2.1
  have hlt_k : ∀ k, 1 ≤ k → k ≤ r → fiveChainVal r m 0 < fiveChainVal r m k := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkr
      have hs := (hsteps k (by omega)).2.2
      rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | hk'
      · exact hs
      · exact (ih hk' (by omega)).trans hs
  have hrel : 4 ^ r * (fiveChainVal r m r + 1) = 5 ^ r * (fiveChainVal r m 0 + 1) := by
    have hge0 := hval_pos r m 0 hm
    have hger := hval_pos r m r hm
    unfold fiveChainVal
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero] at hger ⊢
    rw [Nat.sub_add_cancel (by simpa using hger), Nat.sub_add_cancel (by simpa using hge0)]
    ring
  obtain ⟨hK, hhi, htr, hex⟩ := hword_stats r
  refine ⟨hsteps, hiter_k r le_rfl, hlt_k r hr le_rfl, hrel, hhi, ?_, ?_, ?_⟩
  · rw [hK, hhi]; omega
  · rw [hK, List.length_replicate]; omega
  · rw [hK, htr, hex]; exact ⟨by omega, rfl⟩

end Pillar1EscapeDrift

/-! ## Section 2: Pillar 2 — Universal Smooth Two-Circuit Multi-Swap (`t`-Swap) Algebra (`{c₁, c₂}`) -/

section Pillar2UniversalMultiSwap

/-- One adjacent swap record inside an arbitrary two-circuit word over `{c₁, c₂}`:
`dir = true` swaps `[c₁, c₂] ↦ [c₂, c₁]` (cocycle jump `+Δ`);
`dir = false` swaps `[c₂, c₁] ↦ [c₁, c₂]` (cocycle jump `-Δ`). -/
structure UnivSwapStep where
  pref : List Circuit
  suf : List Circuit
  dir : Bool

/-- Sign of a universal adjacent swap (`+1` for `c₁ c₂ ↦ c₂ c₁`, `-1` for `c₂ c₁ ↦ c₁ c₂`). -/
def UnivSwapStep.sgn (st : UnivSwapStep) : ℤ :=
  if st.dir then 1 else -1

/-- Single adjacent `c₁ c₂ ↔ c₂ c₁` swap transition `w ↦ w'` over arbitrary circuits `{c₁, c₂}`. -/
def IsUnivSwap (c₁ c₂ : Circuit) (w w' : List Circuit) (st : UnivSwapStep) : Prop :=
  (st.dir = true ∧ w = st.pref ++ [c₁, c₂] ++ st.suf ∧ w' = st.pref ++ [c₂, c₁] ++ st.suf) ∨
  (st.dir = false ∧ w = st.pref ++ [c₂, c₁] ++ st.suf ∧ w' = st.pref ++ [c₁, c₂] ++ st.suf)

/-- A finite sequential chain of `t = steps.length` adjacent `c₁ c₂ ↔ c₂ c₁` swaps `w₀ →* w`. -/
inductive UnivSwapChain (c₁ c₂ : Circuit) : List UnivSwapStep → List Circuit → List Circuit → Prop
  | nil (w : List Circuit) : UnivSwapChain c₁ c₂ [] w w
  | cons {st : UnivSwapStep} {rest : List UnivSwapStep} {w₀ w₁ w₂ : List Circuit} :
      IsUnivSwap c₁ c₂ w₀ w₁ st →
      UnivSwapChain c₁ c₂ rest w₁ w₂ →
      UnivSwapChain c₁ c₂ (st :: rest) w₀ w₂

/-- Universal linear cocycle swap sum `∑_{j=1}^t σ_j * 2^{S(pref_j)} * 3^{K(suf_j)}`. -/
def univSwapSum : List UnivSwapStep → ℤ
  | [] => 0
  | st :: rest => st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf + univSwapSum rest

/-- Predicate that every circuit of `w` belongs to the two-circuit alphabet `{c₁, c₂}`. -/
def TwoCircuitWord (c₁ c₂ : Circuit) (w : List Circuit) : Prop :=
  ∀ c ∈ w, c = c₁ ∨ c = c₂

/-- General prefix band condition `l_n / l_d ≤ 2^{S(a)} / 3^{K(a)} ≤ u_n / u_d` on any word `w`. -/
def BandWord (l_n l_d u_n u_d : ℕ) (w : List Circuit) : Prop :=
  ∀ a b, w = a ++ b → BandSig l_n l_d u_n u_d (circuitOdds a) (circuitSteps a)

/-- Upper prefix bound `u_d * 2^{S(pref)} ≤ u_n * 3^{K(pref)}` on every swap prefix in a chain. -/
def UnivBandSwapPrefixes (u_n u_d : ℕ) (steps : List UnivSwapStep) : Prop :=
  ∀ st ∈ steps, u_d * 2 ^ circuitSteps st.pref ≤ u_n * 3 ^ circuitOdds st.pref

/-- **Universal Exact-Exponent Christoffel Determinant Identity:**
For EVERY `StandardPair u₀ v₀ u v` over ANY two seed words `u₀, v₀`, the `{2, 3}`-smooth scaling
exponents are pinned EXACTLY by `X = S(v) - S(v₀)` and `Y = K(u) - K(u₀)`:
`cocycleDet u v = 2^(S(v) - S(v₀)) * 3^(K(u) - K(u₀)) * cocycleDet u₀ v₀`. -/
theorem standardPair_det_exact_exponents {u₀ v₀ u v : List Circuit}
    (h : StandardPair u₀ v₀ u v) :
    circuitSteps v₀ ≤ circuitSteps v ∧
    circuitOdds u₀ ≤ circuitOdds u ∧
    cocycleDet u v =
      (2 : ℤ) ^ (circuitSteps v - circuitSteps v₀) *
        (3 : ℤ) ^ (circuitOdds u - circuitOdds u₀) *
        cocycleDet u₀ v₀ := by
  induction h with
  | base =>
    exact ⟨le_rfl, le_rfl, by simp⟩
  | @left u v _ ih =>
    obtain ⟨hSv, hKu, hdet⟩ := ih
    refine ⟨by rw [steps_append]; omega, hKu, ?_⟩
    rw [cocycleDet_append_right, hdet, steps_append,
      show circuitSteps u + circuitSteps v - circuitSteps v₀ =
        circuitSteps u + (circuitSteps v - circuitSteps v₀) by omega,
      pow_add]
    ring
  | @right u v _ ih =>
    obtain ⟨hSv, hKu, hdet⟩ := ih
    refine ⟨hSv, by rw [odds_append]; omega, ?_⟩
    rw [cocycleDet_append_left, hdet, odds_append,
      show circuitOdds u + circuitOdds v - circuitOdds u₀ =
        circuitOdds v + (circuitOdds u - circuitOdds u₀) by omega,
      pow_add]
    ring

/-- **Universal Multi-Swap Invariants:**
Any chain of adjacent `c₁ c₂ ↔ c₂ c₁` swaps preserves `TwoCircuitWord c₁ c₂`, word length,
`circuitOdds`, `circuitSteps`, `cutDenZ`, and `cutDen`. -/
theorem universal_multi_swap_invariants {c₁ c₂ : Circuit} {steps : List UnivSwapStep}
    {w₀ w : List Circuit} (hch : UnivSwapChain c₁ c₂ steps w₀ w) :
    (TwoCircuitWord c₁ c₂ w₀ → TwoCircuitWord c₁ c₂ w) ∧
    w.length = w₀.length ∧
    circuitOdds w = circuitOdds w₀ ∧
    circuitSteps w = circuitSteps w₀ ∧
    cutDenZ w = cutDenZ w₀ ∧
    cutDen w = cutDen w₀ := by
  induction hch with
  | nil _ => exact ⟨id, rfl, rfl, rfl, rfl, rfl⟩
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    have htw1 : TwoCircuitWord c₁ c₂ w₀ → TwoCircuitWord c₁ c₂ w₁ := by
      intro htw c hc
      rcases hstep with ⟨_, hw₀, hw₁⟩ | ⟨_, hw₀, hw₁⟩
      · rw [hw₁] at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (ha | rfl | rfl) | hb
        · exact htw c (by rw [hw₀]; simp [ha])
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact htw c (by rw [hw₀]; simp [hb])
      · rw [hw₁] at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (ha | rfl | rfl) | hb
        · exact htw c (by rw [hw₀]; simp [ha])
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact htw c (by rw [hw₀]; simp [hb])
    have hlen : w₁.length = w₀.length := by
      rcases hstep with ⟨_, hw₀, hw₁⟩ | ⟨_, hw₀, hw₁⟩ <;> rw [hw₀, hw₁] <;> simp
    have hK : circuitOdds w₁ = circuitOdds w₀ := by
      rcases hstep with ⟨_, hw₀, hw₁⟩ | ⟨_, hw₀, hw₁⟩ <;>
        (rw [hw₀, hw₁]; simp only [odds_append]; simp [circuitOdds]; omega)
    have hS : circuitSteps w₁ = circuitSteps w₀ := by
      rcases hstep with ⟨_, hw₀, hw₁⟩ | ⟨_, hw₀, hw₁⟩ <;>
        (rw [hw₀, hw₁]; simp only [steps_append]; simp [circuitSteps]; omega)
    have hDZ : cutDenZ w₁ = cutDenZ w₀ := by unfold cutDenZ; rw [hK, hS]
    have hD : cutDen w₁ = cutDen w₀ := by unfold cutDen; rw [hK, hS]
    exact ⟨fun h => ih.1 (htw1 h), ih.2.1.trans hlen, ih.2.2.1.trans hK,
      ih.2.2.2.1.trans hS, ih.2.2.2.2.1.trans hDZ, ih.2.2.2.2.2.trans hD⟩

/-- **Pillar 2.1 Flagship — Universal Multi-Swap (`t`-Swap) Cocycle Jump Identity:**
For ANY two circuits `{c₁, c₂}` and ANY chain `steps` of `t` adjacent `c₁ c₂ ↔ c₂ c₁` swaps turning
`w₀` into `w`:
`defectZ w = defectZ w₀ + cocycleDet [c₁] [c₂] * univSwapSum steps`. -/
theorem universal_multi_swap_defectZ_jump {c₁ c₂ : Circuit} {steps : List UnivSwapStep}
    {w₀ w : List Circuit} (hch : UnivSwapChain c₁ c₂ steps w₀ w) :
    defectZ w = defectZ w₀ + cocycleDet [c₁] [c₂] * univSwapSum steps := by
  induction hch with
  | nil _ => simp [univSwapSum]
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    rcases hstep with ⟨hdir, hw₀, hw₁⟩ | ⟨hdir, hw₀, hw₁⟩
    · have hjump := defectZ_adjacent_swap st.pref st.suf c₁ c₂
      rw [← hw₀, ← hw₁] at hjump
      simp only [univSwapSum, UnivSwapStep.sgn, hdir, ↓reduceIte]
      linear_combination ih + hjump
    · have hjump := defectZ_adjacent_swap st.pref st.suf c₂ c₁
      rw [← hw₀, ← hw₁, cocycleDet_skew] at hjump
      simp only [univSwapSum, UnivSwapStep.sgn, hdir, Bool.false_eq_true, ↓reduceIte]
      linear_combination ih + hjump

/-- **Universal Exact `u`-Form & `v`-Form Multi-Swap Identities (Arbitrary `{c₁, c₂}`):**
For ANY `StandardPair [c₁] [c₂] u v` and ANY `t`-swap chain `UnivSwapChain c₁ c₂ steps (u ++ v) w`:
- `defectZ w * D_Z u - defectZ u * D_Z (u ++ v) = Δ * (D_Z u * swapSum - 2^{X_u} * 3^{Y_u})`
- `defectZ w * D_Z v - defectZ v * D_Z (u ++ v) = Δ * (D_Z v * swapSum + 2^{X_v} * 3^{Y_v})`
with exact exponents `X_u = S(u ++ v) - S([c₂])`, `Y_u = K(u) - K([c₁])`,
`X_v = S(v) - S([c₂])`, `Y_v = K(u ++ v) - K([c₁])`. -/
theorem universal_multi_swap_exact_u_v_identities {c₁ c₂ : Circuit} {u v w : List Circuit}
    {steps : List UnivSwapStep}
    (huv : StandardPair [c₁] [c₂] u v)
    (hch : UnivSwapChain c₁ c₂ steps (u ++ v) w) :
    let Δ := cocycleDet [c₁] [c₂]
    let X_u := circuitSteps (u ++ v) - circuitSteps [c₂]
    let Y_u := circuitOdds u - circuitOdds [c₁]
    let X_v := circuitSteps v - circuitSteps [c₂]
    let Y_v := circuitOdds (u ++ v) - circuitOdds [c₁]
    defectZ w * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
      Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) ∧
    defectZ w * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) := by
  have hjump := universal_multi_swap_defectZ_jump hch
  have hdu := (standardPair_det_exact_exponents (.left huv)).2.2
  have hdv := (standardPair_det_exact_exponents (.right huv)).2.2
  have hdu' : defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u =
      (2 : ℤ) ^ (circuitSteps (u ++ v) - circuitSteps [c₂]) *
        (3 : ℤ) ^ (circuitOdds u - circuitOdds [c₁]) * cocycleDet [c₁] [c₂] := hdu
  have hdv' : defectZ (u ++ v) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      (2 : ℤ) ^ (circuitSteps v - circuitSteps [c₂]) *
        (3 : ℤ) ^ (circuitOdds (u ++ v) - circuitOdds [c₁]) * cocycleDet [c₁] [c₂] := hdv
  exact ⟨by linear_combination cutDenZ u * hjump - hdu',
         by linear_combination cutDenZ v * hjump + hdv'⟩

private theorem standardPair_left_ne_nil {c₁ c₂ : Circuit} {u v : List Circuit}
    (h : StandardPair [c₁] [c₂] u v) : u ≠ [] := by
  induction h with
  | base => simp
  | left _ ih => exact ih
  | right _ ih => exact List.append_ne_nil_of_left_ne_nil ih _

/-- **Pillar 2.2 Flagship — Universal Multi-Swap Cycle Divisibility & `q`-Pinning (Arbitrary `{c₁, c₂}`):**
For ANY circuits `c₁, c₂`, ANY `StandardPair [c₁] [c₂] u v`, ANY `t`-swap chain
`UnivSwapChain c₁ c₂ steps (u ++ v) w`, and ANY cycle `CircuitPath x w x`:
1. `D_Z w₀ * ((x - 1) * D_Z u - defectZ u) = Δ * (D_Z u * swapSum - 2^{X_u} * 3^{Y_u})`
2. `D_Z w₀ * ((x - 1) * D_Z v - defectZ v) = Δ * (D_Z v * swapSum + 2^{X_v} * 3^{Y_v})`
3. `D_Z w₀ ∣ (Δ * (D_Z u * swapSum - 2^{X_u} * 3^{Y_u}))`
4. **`D_Z w₀ ∣ (Δ * (D_Z v * swapSum + 2^{X_v} * 3^{Y_v}))`**
5. Whenever `IsCoprime Δ (D_Z w₀)`, `Δ` cancels cleanly to yield exact integers `q_u, q_v` with
   `D_Z u * swapSum - 2^{X_u} * 3^{Y_u} = q_u * D_Z w₀`,
   `D_Z v * swapSum + 2^{X_v} * 3^{Y_v} = q_v * D_Z w₀`,
   `Δ * q_u = (x - 1) * D_Z u - defectZ u`, and `Δ * q_v = (x - 1) * D_Z v - defectZ v`! -/
theorem universal_multi_swap_cycle_q_pinning {c₁ c₂ : Circuit} {u v w : List Circuit}
    {steps : List UnivSwapStep} {x : ℕ}
    (huv : StandardPair [c₁] [c₂] u v)
    (hch : UnivSwapChain c₁ c₂ steps (u ++ v) w)
    (hp : CircuitPath x w x) :
    let D := cutDenZ (u ++ v)
    let Δ := cocycleDet [c₁] [c₂]
    let X_u := circuitSteps (u ++ v) - circuitSteps [c₂]
    let Y_u := circuitOdds u - circuitOdds [c₁]
    let X_v := circuitSteps v - circuitSteps [c₂]
    let Y_v := circuitOdds (u ++ v) - circuitOdds [c₁]
    D * (((x : ℤ) - 1) * cutDenZ u - defectZ u) =
      Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) ∧
    D * (((x : ℤ) - 1) * cutDenZ v - defectZ v) =
      Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) ∧
    D ∣ (Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u)) ∧
    D ∣ (Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v)) ∧
    (IsCoprime Δ D →
      ∃ q_u q_v : ℤ,
        cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u = q_u * D ∧
        cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v = q_v * D ∧
        Δ * q_u = ((x : ℤ) - 1) * cutDenZ u - defectZ u ∧
        Δ * q_v = ((x : ℤ) - 1) * cutDenZ v - defectZ v) := by
  intro D Δ X_u Y_u X_v Y_v
  have ⟨_, hlen_eq, hK_eq, hS_eq, hDZ_eq, _⟩ := universal_multi_swap_invariants hch
  have hne_uv : u ++ v ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (standardPair_left_ne_nil huv) _
  have hne_w : w ≠ [] := by
    intro hnil
    rw [hnil] at hlen_eq
    exact hne_uv (List.eq_nil_of_length_eq_zero hlen_eq.symm)
  have hlt_w := closed_path_sign hp hne_w
  have hD_pos : 0 < D := by
    unfold D cutDenZ
    rw [← hK_eq, ← hS_eq]
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt_w
    linarith
  have hdef_cyc : D * ((x : ℤ) - 1) = defectZ w := by
    have h1 := Collatz.Wave15D.defectZ_cycle hp
    change cutDenZ w * ((x : ℤ) - 1) = defectZ w at h1
    rwa [hDZ_eq] at h1
  obtain ⟨hid_u, hid_v⟩ := universal_multi_swap_exact_u_v_identities huv hch
  have heq_u : D * (((x : ℤ) - 1) * cutDenZ u - defectZ u) =
      Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) := by
    calc D * (((x : ℤ) - 1) * cutDenZ u - defectZ u)
        = (D * ((x : ℤ) - 1)) * cutDenZ u - defectZ u * D := by ring
      _ = defectZ w * cutDenZ u - defectZ u * D := by rw [hdef_cyc]
      _ = Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) := hid_u
  have heq_v : D * (((x : ℤ) - 1) * cutDenZ v - defectZ v) =
      Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) := by
    calc D * (((x : ℤ) - 1) * cutDenZ v - defectZ v)
        = (D * ((x : ℤ) - 1)) * cutDenZ v - defectZ v * D := by ring
      _ = defectZ w * cutDenZ v - defectZ v * D := by rw [hdef_cyc]
      _ = Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) := hid_v
  have hdvd_u : D ∣ Δ * (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) :=
    ⟨((x : ℤ) - 1) * cutDenZ u - defectZ u, heq_u.symm⟩
  have hdvd_v : D ∣ Δ * (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) :=
    ⟨((x : ℤ) - 1) * cutDenZ v - defectZ v, heq_v.symm⟩
  refine ⟨heq_u, heq_v, hdvd_u, hdvd_v, fun hcop => ?_⟩
  have hdvd_u' : D ∣ cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u :=
    hcop.symm.dvd_of_dvd_mul_left hdvd_u
  have hdvd_v' : D ∣ cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v :=
    hcop.symm.dvd_of_dvd_mul_left hdvd_v
  obtain ⟨qu, hqu⟩ := hdvd_u'
  obtain ⟨qv, hqv⟩ := hdvd_v'
  have hqu_pin : Δ * qu = ((x : ℤ) - 1) * cutDenZ u - defectZ u := by
    have hmul : D * (Δ * qu) = D * (((x : ℤ) - 1) * cutDenZ u - defectZ u) := by
      rw [heq_u, hqu]; ring
    exact mul_left_cancel₀ hD_pos.ne' hmul
  have hqv_pin : Δ * qv = ((x : ℤ) - 1) * cutDenZ v - defectZ v := by
    have hmul : D * (Δ * qv) = D * (((x : ℤ) - 1) * cutDenZ v - defectZ v) := by
      rw [heq_v, hqv]; ring
    exact mul_left_cancel₀ hD_pos.ne' hmul
  exact ⟨qu, qv, by rw [hqu]; ring, by rw [hqv]; ring, hqu_pin, hqv_pin⟩

/-- Helper: `cutDenZ w` is coprime to `2` and `3` whenever `0 < K(w)` and `0 < S(w)`. -/
private theorem isCoprime_two_three_cutDenZ {w : List Circuit}
    (hK : 0 < circuitOdds w) (hS : 0 < circuitSteps w) :
    IsCoprime (2 : ℤ) (cutDenZ w) ∧ IsCoprime (3 : ℤ) (cutDenZ w) := by
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h2 : IsCoprime (cutDenZ w) 2 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    have e : cutDenZ w = -(3 ^ circuitOdds w) + 2 * 2 ^ s := by
      unfold cutDenZ; rw [hs, pow_succ]; ring
    rw [e]; exact ((h23.pow_left (m := circuitOdds w)).neg_left).add_mul_left_left _
  have h3 : IsCoprime (cutDenZ w) 3 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have e : cutDenZ w = 2 ^ circuitSteps w + 3 * (-(3 ^ k)) := by
      unfold cutDenZ; rw [hk, pow_succ]; ring
    rw [e]; exact (h23.symm.pow_left (m := circuitSteps w)).add_mul_left_left _
  exact ⟨h2.symm, h3.symm⟩

private theorem isCoprime_of_oddCoprime3_eq_one {Δ D : ℤ}
    (hsmooth : oddCoprime3 Δ.natAbs = 1) (h2 : IsCoprime (2 : ℤ) D) (h3 : IsCoprime (3 : ℤ) D) :
    IsCoprime Δ D := by
  obtain ⟨a, b, hab⟩ := oddCoprime3_decomp Δ.natAbs
  rw [hsmooth, Nat.mul_one] at hab
  have habZ : (Δ.natAbs : ℤ) = (2 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast hab
  have hcop_abs : IsCoprime (Δ.natAbs : ℤ) D := by
    rw [habZ]; exact (h2.pow_left (m := a)).mul_left (h3.pow_left (m := b))
  rcases Int.natAbs_eq Δ with hpos | hneg
  · rwa [← hpos] at hcop_abs
  · rw [hneg]; exact hcop_abs.neg_left

/-- **Pillar 2.3a Flagship — Universal `{2, 3}`-Smooth Multi-Swap S-Unit Reduction:**
For EVERY `{2, 3}`-smooth two-circuit alphabet `{c₁, c₂}` (`oddCoprime3 |cocycleDet [c₁] [c₂]| = 1`),
ANY `StandardPair [c₁] [c₂] u v`, ANY `t`-swap chain `UnivSwapChain c₁ c₂ steps (u ++ v) w`, and
ANY positive cycle `CircuitPath x w x`, the determinant `Δ = cocycleDet [c₁] [c₂]` cancels
AUTOMATICALLY, yielding exact `{2, 3}`-cancelled divisibility AND exact `q_u, q_v` pinning:
- `(cutDen (u ++ v) : ℤ) ∣ (cutDenZ u * univSwapSum steps - 2^{X_u} * 3^{Y_u})`
- **`(cutDen (u ++ v) : ℤ) ∣ (cutDenZ v * univSwapSum steps + 2^{X_v} * 3^{Y_v})`**
- `∃ q_u q_v : ℤ`, `Δ * q_u = (x - 1) * cutDenZ u - defectZ u` ∧ `Δ * q_v = (x - 1) * cutDenZ v - defectZ v`. -/
theorem universal_smooth_multi_swap_sunit_reduction {c₁ c₂ : Circuit} {u v w : List Circuit}
    {steps : List UnivSwapStep} {x : ℕ}
    (hsmooth : oddCoprime3 (cocycleDet [c₁] [c₂]).natAbs = 1)
    (huv : StandardPair [c₁] [c₂] u v)
    (hch : UnivSwapChain c₁ c₂ steps (u ++ v) w)
    (hp : CircuitPath x w x) :
    let D : ℤ := (cutDen (u ++ v) : ℤ)
    let Δ := cocycleDet [c₁] [c₂]
    let X_u := circuitSteps (u ++ v) - circuitSteps [c₂]
    let Y_u := circuitOdds u - circuitOdds [c₁]
    let X_v := circuitSteps v - circuitSteps [c₂]
    let Y_v := circuitOdds (u ++ v) - circuitOdds [c₁]
    D ∣ (cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u) ∧
    D ∣ (cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v) ∧
    ∃ q_u q_v : ℤ,
      cutDenZ u * univSwapSum steps - (2 : ℤ) ^ X_u * 3 ^ Y_u = q_u * D ∧
      cutDenZ v * univSwapSum steps + (2 : ℤ) ^ X_v * 3 ^ Y_v = q_v * D ∧
      Δ * q_u = ((x : ℤ) - 1) * cutDenZ u - defectZ u ∧
      Δ * q_v = ((x : ℤ) - 1) * cutDenZ v - defectZ v := by
  have ⟨_, hlen_eq, hK_eq, hS_eq, _, _⟩ := universal_multi_swap_invariants hch
  have hne_uv : u ++ v ≠ [] :=
    List.append_ne_nil_of_left_ne_nil (standardPair_left_ne_nil huv) _
  have hne_w : w ≠ [] := by
    intro hnil; rw [hnil] at hlen_eq
    exact hne_uv (List.eq_nil_of_length_eq_zero hlen_eq.symm)
  have hlt_w := closed_path_sign hp hne_w
  have hlt_uv : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK_eq, ← hS_eq]
  have hD_eq : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt_uv.le]; push_cast; rfl
  have hKpos : 0 < circuitOdds (u ++ v) := by
    have ⟨hc1, _⟩ := hp.count_bounds
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne_w
    omega
  have hSpos : 0 < circuitSteps (u ++ v) := by
    have ⟨hc1, hc2⟩ := hp.count_bounds
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne_w
    omega
  obtain ⟨h2, h3⟩ := isCoprime_two_three_cutDenZ hKpos hSpos
  have hcop := isCoprime_of_oddCoprime3_eq_one hsmooth h2 h3
  have hpin := (universal_multi_swap_cycle_q_pinning huv hch hp).2.2.2.2 hcop
  obtain ⟨qu, qv, hqu, hqv, hpu, hpv⟩ := hpin
  rw [← hD_eq] at hqu hqv
  exact ⟨⟨qu, by rw [hqu]; ring⟩, ⟨qv, by rw [hqv]; ring⟩, qu, qv, hqu, hqv, hpu, hpv⟩

/-! ### Concrete Multi-Swap Sign & Size Obstructions on Smooth & Mixed-Sign Non-Flat Alphabets -/

/-- Helper: any word whose circuits all satisfy `defectZ [c] ≤ 0` has `defectZ w ≤ 0`. -/
private theorem defectZ_nonpos_of_all_nonpos {w : List Circuit}
    (h : ∀ c ∈ w, defectZ [c] ≤ 0) : defectZ w ≤ 0 := by
  induction w with
  | nil => decide
  | cons c rest ih =>
    have hc := h c (by simp)
    have hr := ih (fun d hd => h d (by simp [hd]))
    have hcons : c :: rest = [c] ++ rest := rfl
    rw [hcons, defectZ_append]
    have h1 : (3 : ℤ) ^ circuitOdds rest * defectZ [c] ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    have h2 : (2 : ℤ) ^ circuitSteps [c] * defectZ rest ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
    linarith

/-- Helper: any nonempty word whose circuits all satisfy `cutDenZ [c] < 0` has `cutDenZ w < 0`. -/
private theorem cutDenZ_neg_of_all_neg {w : List Circuit} (hne : w ≠ [])
    (h : ∀ c ∈ w, cutDenZ [c] < 0) : cutDenZ w < 0 := by
  induction w with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    have hc := h c (by simp)
    cases rest with
    | nil => exact hc
    | cons d rest' =>
      have hr := ih (by simp) (fun e he => h e (by simp [he]))
      have hcons : c :: d :: rest' = [c] ++ (d :: rest') := rfl
      rw [hcons, cutDenZ_append]
      have h1 : (3 : ℤ) ^ circuitOdds (d :: rest') * cutDenZ [c] < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hc
      have h2 : (2 : ℤ) ^ circuitSteps [c] * cutDenZ (d :: rest') < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hr
      linarith

/-- Any word over nonpositive-defect circuits carries NO nontrivial positive Collatz cycle (`x = 1`). -/
theorem nonpos_defect_word_no_nontrivial_cycle {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ [])
    (hnonpos : ∀ c ∈ w, defectZ [c] ≤ 0) : x = 1 := by
  have hlt := closed_path_sign hp hne
  have hDpos : 0 < cutDenZ w := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt
    linarith
  have hdef_le := defectZ_nonpos_of_all_nonpos hnonpos
  have hcyc : cutDenZ w * ((x : ℤ) - 1) = defectZ w := Collatz.Wave15D.defectZ_cycle hp
  have hx_ge1 : 1 ≤ x := by
    cases hw : w with
    | nil => exact absurd hw hne
    | cons c rest =>
      rw [hw] at hp
      cases hp with
      | cons hf _ =>
        obtain ⟨hk, _, h2k, _⟩ := circuit_fits_rise_bound hf
        have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
        omega
  have hx_le1 : (x : ℤ) ≤ 1 := by nlinarith
  omega

/-- Any nonempty word over strictly negative-`cutDenZ` circuits carries NO positive Collatz cycle. -/
theorem neg_cutDen_word_no_cycle {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ [])
    (hneg : ∀ c ∈ w, cutDenZ [c] < 0) : False := by
  have hlt := closed_path_sign hp hne
  have hDneg := cutDenZ_neg_of_all_neg hne hneg
  unfold cutDenZ at hDneg
  have : (3 : ℤ) ^ circuitOdds w < (2 : ℤ) ^ circuitSteps w := by exact_mod_cast hlt
  linarith

private theorem oddCoprime3_of_pow_18c (n a b : ℕ) (h : n = 2 ^ a * 3 ^ b) :
    oddCoprime3 n = 1 := by
  have h' : n = 2 ^ a * 3 ^ b * 1 := by omega
  rw [h', oddCoprime3_mul_two_three_pow, oddCoprime3_one]

/-- **Pillar 2.3b — Smooth Non-Flat Alphabet Determinants & All-Multi-Swap Sign Obstructions:**
Certifies the exact `{2, 3}`-smooth determinants AND proves complete all-word / all-multi-swap
exclusions on Wave 16B's non-flat smooth alphabets:
1. `{(1, 1), (1, 2)}` (`Δ = 4`, `oddCoprime3 = 1`): every word / `t`-swap has `x = 1`.
2. `{(1, 1), (2, 2)}` (`Δ = 2`, `oddCoprime3 = 1`): every word / `t`-swap has `x = 1`.
3. `{(1, 1), (1, 3)}` (`Δ = 12`, `oddCoprime3 = 1`): every word / `t`-swap has `x = 1`.
4. `{(2, 1), (3, 1)}` (`Δ = -36`, `oddCoprime3 = 1`): NO cycle exists on ANY nonempty word / `t`-swap! -/
theorem smooth_nonflat_alphabet_sign_obstructions :
    (cocycleDet [⟨1, 1⟩] [⟨1, 2⟩] = 4 ∧ oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨1, 2⟩]).natAbs = 1 ∧
      ∀ (w : List Circuit) (x : ℕ), TwoCircuitWord ⟨1, 1⟩ ⟨1, 2⟩ w → w ≠ [] →
        CircuitPath x w x → x = 1) ∧
    (cocycleDet [⟨1, 1⟩] [⟨2, 2⟩] = 2 ∧ oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 2⟩]).natAbs = 1 ∧
      ∀ (w : List Circuit) (x : ℕ), TwoCircuitWord ⟨1, 1⟩ ⟨2, 2⟩ w → w ≠ [] →
        CircuitPath x w x → x = 1) ∧
    (cocycleDet [⟨1, 1⟩] [⟨1, 3⟩] = 12 ∧ oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨1, 3⟩]).natAbs = 1 ∧
      ∀ (w : List Circuit) (x : ℕ), TwoCircuitWord ⟨1, 1⟩ ⟨1, 3⟩ w → w ≠ [] →
        CircuitPath x w x → x = 1) ∧
    (cocycleDet [⟨2, 1⟩] [⟨3, 1⟩] = -36 ∧ oddCoprime3 (cocycleDet [⟨2, 1⟩] [⟨3, 1⟩]).natAbs = 1 ∧
      ∀ (w : List Circuit) (x : ℕ), TwoCircuitWord ⟨2, 1⟩ ⟨3, 1⟩ w → w ≠ [] →
        CircuitPath x w x → False) := by
  refine ⟨⟨by decide, oddCoprime3_of_pow_18c _ 2 0 (by decide), ?_⟩,
          ⟨by decide, oddCoprime3_of_pow_18c _ 1 0 (by decide), ?_⟩,
          ⟨by decide, oddCoprime3_of_pow_18c _ 2 1 (by decide), ?_⟩,
          ⟨by decide, oddCoprime3_of_pow_18c _ 2 2 (by decide), ?_⟩⟩
  · intro w x htw hne hp
    exact nonpos_defect_word_no_nontrivial_cycle hp hne fun c hc => by
      rcases htw c hc with rfl | rfl <;> decide
  · intro w x htw hne hp
    exact nonpos_defect_word_no_nontrivial_cycle hp hne fun c hc => by
      rcases htw c hc with rfl | rfl <;> decide
  · intro w x htw hne hp
    exact nonpos_defect_word_no_nontrivial_cycle hp hne fun c hc => by
      rcases htw c hc with rfl | rfl <;> decide
  · intro w x htw hne hp
    exact neg_cutDen_word_no_cycle hp hne fun c hc => by
      rcases htw c hc with rfl | rfl <;> decide

/-! ### Flagship All-`K` Non-Flat Mixed-Sign Multi-Swap Obstructions on `{(3, 2), (4, 2)}` & `{(2, 1), (1, 2)}` -/

private theorem standardPair_twoCircuitWord {c₁ c₂ : Circuit} {u v : List Circuit}
    (h : StandardPair [c₁] [c₂] u v) :
    TwoCircuitWord c₁ c₂ u ∧ TwoCircuitWord c₁ c₂ v ∧ TwoCircuitWord c₁ c₂ (u ++ v) := by
  induction h with
  | base =>
    refine ⟨fun c hc => Or.inl (List.mem_singleton.mp hc),
            fun c hc => Or.inr (List.mem_singleton.mp hc), ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact Or.inl (List.mem_singleton.mp h1)
    · exact Or.inr (List.mem_singleton.mp h2)
  | left _ ih =>
    rcases ih with ⟨hu, hv, huv⟩
    refine ⟨hu, huv, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h1 | h2
    · exact hu c h1
    · exact huv c h2
  | right _ ih =>
    rcases ih with ⟨hu, hv, huv⟩
    refine ⟨huv, hv, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h1 | h2
    · exact huv c h1
    · exact hv c h2

private theorem defectZ_32_42_pos_and_band {l_n l_d u_n u_d : ℕ} {w : List Circuit}
    (htw : TwoCircuitWord ⟨3, 2⟩ ⟨4, 2⟩ w) (hb : BandWord l_n l_d u_n u_d w) :
    14 * (l_n : ℤ) * (w.length : ℤ) * (3 : ℤ) ^ circuitOdds w ≤ 27 * (l_d : ℤ) * defectZ w := by
  induction w using List.reverseRecOn with
  | nil =>
    have h0 : defectZ [] = 0 := by decide
    simp [h0]
  | append_singleton p c ih =>
    have htw_p : TwoCircuitWord ⟨3, 2⟩ ⟨4, 2⟩ p := fun d hd => htw d (by simp [hd])
    have hb_p : BandWord l_n l_d u_n u_d p := fun a b hab =>
      hb a (b ++ [c]) (by rw [hab, List.append_assoc])
    have hih := ih htw_p hb_p
    have hband_p := (hb p [c] rfl).1
    have hband_pZ : (l_n : ℤ) * (3 : ℤ) ^ circuitOdds p ≤ (l_d : ℤ) * (2 : ℤ) ^ circuitSteps p := by
      exact_mod_cast hband_p
    have hc : c = ⟨3, 2⟩ ∨ c = ⟨4, 2⟩ := htw c (by simp)
    rw [defectZ_append, odds_append, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rcases hc with rfl | rfl
    · have hK3 : circuitOdds [⟨3, 2⟩] = 3 := by decide
      have hd3 : defectZ [⟨3, 2⟩] = 14 := by decide
      rw [hK3, hd3, pow_add]
      have h33 : (3 : ℤ) ^ 3 = 27 := by norm_num
      rw [h33]
      nlinarith
    · have hK4 : circuitOdds [⟨4, 2⟩] = 4 := by decide
      have hd4 : defectZ [⟨4, 2⟩] = 82 := by decide
      rw [hK4, hd4, pow_add]
      have h34 : (3 : ℤ) ^ 4 = 81 := by norm_num
      rw [h34]
      have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ circuitSteps p := by positivity
      have hld_nn : (0 : ℤ) ≤ (l_d : ℤ) := Nat.cast_nonneg _
      nlinarith

private theorem defectZ_32_42_pos_of_ne {w : List Circuit}
    (htw : TwoCircuitWord ⟨3, 2⟩ ⟨4, 2⟩ w) (hne : w ≠ []) : 0 < defectZ w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    have hc : 0 < defectZ [c] := by rcases htw c (by simp) with rfl | rfl <;> decide
    cases rest with
    | nil => exact hc
    | cons d rest' =>
      have hr := ih (fun e he => htw e (by simp [he])) (by simp)
      have hcons : c :: d :: rest' = [c] ++ (d :: rest') := rfl
      rw [hcons, defectZ_append]
      have h1 : 0 < (3 : ℤ) ^ circuitOdds (d :: rest') * defectZ [c] :=
        mul_pos (by positivity) hc
      have h2 : 0 < (2 : ℤ) ^ circuitSteps [c] * defectZ (d :: rest') :=
        mul_pos (by positivity) hr
      linarith

private theorem univSwapSum_band_bound_32_42 {u_n u_d : ℕ} {steps : List UnivSwapStep}
    {w₀ w : List Circuit}
    (hch : UnivSwapChain ⟨3, 2⟩ ⟨4, 2⟩ steps w₀ w)
    (hpref : UnivBandSwapPrefixes u_n u_d steps) :
    2187 * (u_d : ℤ) * |univSwapSum steps| ≤
      (u_n : ℤ) * (steps.length : ℤ) * (3 : ℤ) ^ circuitOdds w₀ := by
  induction hch with
  | nil _ => simp [univSwapSum]
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    have hst_pref : u_d * 2 ^ circuitSteps st.pref ≤ u_n * 3 ^ circuitOdds st.pref :=
      hpref st (by simp)
    have hih := ih (fun s hs => hpref s (by simp [hs]))
    have hK_eq : circuitOdds w₁ = circuitOdds w₀ := by
      rcases hstep with ⟨_, hw₀, hw₁⟩ | ⟨_, hw₀, hw₁⟩ <;>
        (rw [hw₀, hw₁]; simp only [odds_append]; simp [circuitOdds])
    rw [hK_eq] at hih
    have hKab : circuitOdds st.pref + circuitOdds st.suf + 7 = circuitOdds w₀ := by
      rcases hstep with ⟨_, hw₀, _⟩ | ⟨_, hw₀, _⟩ <;>
        (rw [hw₀, odds_append, odds_append]; simp [circuitOdds]; omega)
    have hterm : 2187 * (u_d : ℤ) * |st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf| ≤
        (u_n : ℤ) * (3 : ℤ) ^ circuitOdds w₀ := by
      have habs_s : |st.sgn| = 1 := by unfold UnivSwapStep.sgn; split_ifs <;> norm_num
      have habs : |st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf| =
          (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf := by
        rw [abs_mul, abs_mul, habs_s, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      rw [habs]
      have h1 : (u_d : ℤ) * (2 : ℤ) ^ circuitSteps st.pref ≤
          (u_n : ℤ) * (3 : ℤ) ^ circuitOdds st.pref := by exact_mod_cast hst_pref
      have h2 : (3 : ℤ) ^ circuitOdds w₀ =
          (3 : ℤ) ^ circuitOdds st.pref * 3 ^ circuitOdds st.suf * 2187 := by
        rw [← hKab, pow_add, pow_add]; norm_num
      rw [h2]
      have h3s : (0 : ℤ) ≤ 3 ^ circuitOdds st.suf := by positivity
      nlinarith
    simp only [univSwapSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htri := abs_add_le
      (st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf) (univSwapSum rest)
    have hud_nn : (0 : ℤ) ≤ 2187 * (u_d : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htri hud_nn
    linarith

private theorem neg_side_exp_bound_18c {S K : ℕ} {ε : ℝ}
    (hlt : 2 ^ S < 3 ^ K) (hgap : ε ≤ (K : ℝ) * Real.log 3 - S * Real.log 2) :
    ε * (2 : ℝ) ^ S ≤ ((3 ^ K - 2 ^ S : ℕ) : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hexp : Real.exp ((K : ℝ) * Real.log 3 - S * Real.log 2) = (3 : ℝ) ^ K / (2 : ℝ) ^ S := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hadd := Real.add_one_le_exp ((K : ℝ) * Real.log 3 - S * Real.log 2)
  rw [hexp] at hadd
  have h1 : ε ≤ (3 : ℝ) ^ K / (2 : ℝ) ^ S - 1 := by linarith
  have h2 : ε * (2 : ℝ) ^ S ≤ (3 : ℝ) ^ K - (2 : ℝ) ^ S := by
    have := mul_le_mul_of_nonneg_right h1 h2pos.le
    rw [sub_mul, div_mul_cancel₀ _ h2pos.ne', one_mul] at this
    exact this
  have hsub : ((3 ^ K - 2 ^ S : ℕ) : ℝ) = (3 : ℝ) ^ K - (2 : ℝ) ^ S := by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl
  rwa [hsub]

/-- **Pillar 2.3c Flagship — First All-`K` Non-Flat Mixed-Sign `{2, 3}`-Smooth Multi-Swap Obstruction (`{(3, 2), (4, 2)}`):**
On the genuinely non-flat, mixed-sign, `{2, 3}`-smooth alphabet `{(3, 2), (4, 2)}`
(`Δ = -648 = -2^3 · 3^4`, `cutDenZ = (+5, -17)`, `defectZ = (+14, +82)`):
1. **Exact `{2, 3}`-smooth `q_v`-pinning & floor forcing:** On ANY nontrivial Collatz cycle
   `CircuitPath x w x` (`x ≠ 1`) on a `t`-swap chain from `StandardPair [⟨3,2⟩] [⟨4,2⟩] u v` with
   `cutDenZ v < 0`, there exists `q_v > 0` with
   `cutDenZ v * univSwapSum steps + 2^{S(v)-6} * 3^{K(w₀)-3} = q_v * cutDen (u ++ v)` AND
   `6174023679 * (3^{K(v)} - 2^{S(v)}) < 648 * q_v`!
2. **All-`K` Band-Strip `t`-Swap Size Bound (ZERO cycle hypothesis!):** For ANY `t`-swap chain
   landing in `BandWord l_n l_d u_n u_d w` (`0 < l_d, 0 < u_d`) with `UnivBandSwapPrefixes u_n u_d steps`,
   `3^{K(w₀)} < 2^{S(w₀)}`, and `2^{S(v)} < 3^{K(v)}`:
   - Pure integer inequality:
     `(112 * l_n * u_d * w.length - 64 * u_n * l_d * t) * (3^{K(v)} - 2^{S(v)}) ≤ 81 * l_d * u_d * 2^{S(v)}`,
   - Coupled with T13 (`K(v) ≤ 10^105`):
     `112 * l_n * u_d * w.length ≤ 6642 * l_d * u_d * K(v) + 64 * u_n * l_d * t`,
   - Coupled with Padé (ALL `K → ∞`!):
     `112 * l_n * u_d * w.length ≤ 81 * l_d * u_d * K(v)^9 + 64 * u_n * l_d * t`! -/
theorem mixed_sign_smooth_32_42_multi_swap_obstruction :
    (cocycleDet [⟨3, 2⟩] [⟨4, 2⟩] = -648 ∧
      oddCoprime3 (cocycleDet [⟨3, 2⟩] [⟨4, 2⟩]).natAbs = 1 ∧
      0 < cutDenZ [⟨3, 2⟩] ∧ cutDenZ [⟨4, 2⟩] < 0) ∧
    (∀ {u v w : List Circuit} {steps : List UnivSwapStep} {x : ℕ},
      StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v →
      UnivSwapChain ⟨3, 2⟩ ⟨4, 2⟩ steps (u ++ v) w →
      CircuitPath x w x → x ≠ 1 → cutDenZ v < 0 →
      ∃ q_v : ℤ,
        0 < q_v ∧
        cutDenZ v * univSwapSum steps +
          (2 : ℤ) ^ (circuitSteps v - 6) * 3 ^ (circuitOdds (u ++ v) - 3) =
            q_v * (cutDen (u ++ v) : ℤ) ∧
        6174023679 * ((3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v) < 648 * q_v) ∧
    (∀ {l_n l_d u_n u_d : ℕ}, 0 < l_d → 0 < u_d →
      ∀ {u v w : List Circuit} {steps : List UnivSwapStep},
      StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v →
      UnivSwapChain ⟨3, 2⟩ ⟨4, 2⟩ steps (u ++ v) w →
      BandWord l_n l_d u_n u_d w →
      UnivBandSwapPrefixes u_n u_d steps →
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) →
      2 ^ circuitSteps v < 3 ^ circuitOdds v →
      (112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
          64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) *
        ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) ≤
          81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v ∧
      (circuitOdds v ≤ 10 ^ 105 →
        112 * l_n * u_d * w.length ≤ 6642 * l_d * u_d * circuitOdds v + 64 * u_n * l_d * steps.length) ∧
      112 * l_n * u_d * w.length ≤ 81 * l_d * u_d * (circuitOdds v) ^ 9 + 64 * u_n * l_d * steps.length) := by
  have hdet : cocycleDet [⟨3, 2⟩] [⟨4, 2⟩] = -648 := by decide
  have hsm : oddCoprime3 (cocycleDet [⟨3, 2⟩] [⟨4, 2⟩]).natAbs = 1 :=
    oddCoprime3_of_pow_18c _ 3 4 (by decide)
  have hne_u_v : ∀ {u v : List Circuit}, StandardPair [⟨3, 2⟩] [⟨4, 2⟩] u v →
      u ≠ [] ∧ v ≠ [] ∧ 3 ≤ circuitOdds u ∧ 4 ≤ circuitOdds v ∧ 6 ≤ circuitSteps v := by
    intro u v h
    induction h with
    | base => exact ⟨by simp, by simp, by decide, by decide, by decide⟩
    | left _ ih =>
      obtain ⟨hu, hv, hKu, hKv, hSv⟩ := ih
      exact ⟨hu, List.append_ne_nil_of_left_ne_nil hu _, hKu, by rw [odds_append]; omega,
        by rw [steps_append]; omega⟩
    | right _ ih =>
      obtain ⟨hu, hv, hKu, hKv, hSv⟩ := ih
      exact ⟨List.append_ne_nil_of_left_ne_nil hu _, hv, by rw [odds_append]; omega, hKv, hSv⟩
  refine ⟨⟨hdet, hsm, by decide, by decide⟩, ?_, ?_⟩
  · -- Part 1: exact `q_v`-pinning + floor forcing
    intro u v w steps x huv hch hp hx hDv_neg
    obtain ⟨_, _, _, qv, _, hqv_eq, _, hpv⟩ :=
      universal_smooth_multi_swap_sunit_reduction hsm huv hch hp
    have ⟨_, hv_ne, _, _, _⟩ := hne_u_v huv
    have htw_v := (standardPair_twoCircuitWord huv).2.1
    have hdv_pos : 0 < defectZ v := defectZ_32_42_pos_of_ne htw_v hv_ne
    have hne_w : w ≠ [] := by
      have ⟨_, hlen_eq, _, _, _, _⟩ := universal_multi_swap_invariants hch
      intro hnil; rw [hnil] at hlen_eq
      have ⟨hu_ne, _, _, _, _⟩ := hne_u_v huv
      exact List.append_ne_nil_of_left_ne_nil hu_ne _ (List.eq_nil_of_length_eq_zero hlen_eq.symm)
    have hx_mem : x ∈ circuitValleys x w := by
      cases hw : w with
      | nil => exact absurd hw hne_w
      | cons c rest => simp [circuitValleys]
    have hx_floor : 6174023680 ≤ x := universal_min_valley_ge_6174023680 hp hne_w hx x hx_mem
    have hxZ : (6174023679 : ℤ) ≤ (x : ℤ) - 1 := by omega
    rw [hdet] at hpv
    have hDv_abs : -cutDenZ v = (3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v := by
      unfold cutDenZ; ring
    have h648 : 648 * qv = ((x : ℤ) - 1) * (-cutDenZ v) + defectZ v := by linarith
    have hneg_pos : 0 < -cutDenZ v := by linarith
    have hmul_le : 6174023679 * (-cutDenZ v) ≤ ((x : ℤ) - 1) * (-cutDenZ v) :=
      mul_le_mul_of_nonneg_right hxZ hneg_pos.le
    refine ⟨qv, by linarith, ?_, by rw [← hDv_abs]; linarith⟩
    simpa [circuitSteps, circuitOdds] using hqv_eq
  · -- Part 2: all-`K` Band-Strip `t`-swap size bound
    intro l_n l_d u_n u_d hld hud u v w steps huv hch hbw hpref hlt_w hlt_v
    have ⟨htw_imp, _, hK_eq, _, _, _⟩ := universal_multi_swap_invariants hch
    have htw_uv := (standardPair_twoCircuitWord huv).2.2
    have htw_v := (standardPair_twoCircuitWord huv).2.1
    have htw_w := htw_imp htw_uv
    have ⟨_, hv_ne, hKu3, hKv4, hSv6⟩ := hne_u_v huv
    have hdv_pos : 0 < defectZ v := defectZ_32_42_pos_of_ne htw_v hv_ne
    have hDw_pos : 0 < cutDenZ (u ++ v) := by
      unfold cutDenZ
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < (2 : ℤ) ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
      linarith
    have hDv_abs : -cutDenZ v = (3 : ℤ) ^ circuitOdds v - (2 : ℤ) ^ circuitSteps v := by
      unfold cutDenZ; ring
    have hDv_pos : 0 < -cutDenZ v := by
      rw [hDv_abs]
      have : (2 : ℤ) ^ circuitSteps v < (3 : ℤ) ^ circuitOdds v := by exact_mod_cast hlt_v
      linarith
    have hband_Z : 14 * (l_n : ℤ) * (w.length : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        27 * (l_d : ℤ) * defectZ w := by
      have h := defectZ_32_42_pos_and_band htw_w hbw
      rwa [hK_eq] at h
    have hid_v := (universal_multi_swap_exact_u_v_identities huv hch).2
    rw [hdet] at hid_v
    have hkey_Z : defectZ w * (-cutDenZ v) ≤
        648 * |univSwapSum steps| * (-cutDenZ v) +
          648 * (2 : ℤ) ^ (circuitSteps v - 6) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 3) := by
      have h1 : defectZ w * (-cutDenZ v) + defectZ v * cutDenZ (u ++ v) =
          648 * (-univSwapSum steps) * (-cutDenZ v) +
          648 * (2 : ℤ) ^ (circuitSteps v - 6) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 3) := by
        have hS6 : circuitSteps [⟨4, 2⟩] = 6 := by decide
        have hK3 : circuitOdds [⟨3, 2⟩] = 3 := by decide
        rw [hS6, hK3] at hid_v
        linear_combination -hid_v
      have hdvD : 0 ≤ defectZ v * cutDenZ (u ++ v) := mul_nonneg hdv_pos.le hDw_pos.le
      have habs : (-univSwapSum steps) * (-cutDenZ v) ≤ |univSwapSum steps| * (-cutDenZ v) :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) hDv_pos.le
      linarith
    have hswap_ub := univSwapSum_band_bound_32_42 hch hpref
    have h2Sv : (2 : ℤ) ^ circuitSteps v = 64 * (2 : ℤ) ^ (circuitSteps v - 6) := by
      have : circuitSteps v = 6 + (circuitSteps v - 6) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have h3Kw : (3 : ℤ) ^ circuitOdds (u ++ v) = 27 * (3 : ℤ) ^ (circuitOdds (u ++ v) - 3) := by
      have hKw3 : 3 ≤ circuitOdds (u ++ v) := by rw [odds_append]; omega
      have : circuitOdds (u ++ v) = 3 + (circuitOdds (u ++ v) - 3) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hmain_Z :
        ((112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
            64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) * (-cutDenZ v)) *
          (3 : ℤ) ^ circuitOdds (u ++ v) ≤
        (81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      have h1 : 112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) ≤
          216 * (l_d : ℤ) * (u_d : ℤ) * (defectZ w * (-cutDenZ v)) := by
        have hm := mul_le_mul_of_nonneg_right hband_Z (by positivity : (0 : ℤ) ≤ 8 * (u_d : ℤ) * (-cutDenZ v))
        linarith
      have h2 : 216 * (l_d : ℤ) * (u_d : ℤ) * (defectZ w * (-cutDenZ v)) ≤
          216 * (l_d : ℤ) * (u_d : ℤ) * (648 * |univSwapSum steps| * (-cutDenZ v) +
            648 * (2 : ℤ) ^ (circuitSteps v - 6) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 3)) :=
        mul_le_mul_of_nonneg_left hkey_Z (by positivity)
      have h3 : 216 * (l_d : ℤ) * (u_d : ℤ) * (648 * |univSwapSum steps| * (-cutDenZ v)) ≤
          64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) := by
        have hm := mul_le_mul_of_nonneg_right hswap_ub
          (by positivity : (0 : ℤ) ≤ 64 * (l_d : ℤ) * (-cutDenZ v))
        linarith
      have h4 : 216 * (l_d : ℤ) * (u_d : ℤ) *
          (648 * (2 : ℤ) ^ (circuitSteps v - 6) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 3)) =
          81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds (u ++ v) := by
        rw [h2Sv, h3Kw]; ring
      linarith
    have hmain_Z2 : (112 * (l_n : ℤ) * (u_d : ℤ) * (w.length : ℤ) -
        64 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) * (-cutDenZ v) ≤
        81 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v :=
      le_of_mul_le_mul_right hmain_Z (by positivity)
    rw [hDv_abs] at hmain_Z2
    have hgap_pos : (0 : ℝ) < (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
      have hltR : (2 : ℝ) ^ circuitSteps v < (3 : ℝ) ^ circuitOdds v := by exact_mod_cast hlt_v
      have hlog := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow, Real.log_pow] at hlog; linarith
    have habs_eq : |(circuitSteps v : ℝ) * Real.log 2 - (circuitOdds v : ℝ) * Real.log 3| =
        (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have hmain_R : (112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
        64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
        ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℝ) ≤
        81 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v := by
      have hsub : ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℤ) =
          (3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v := by
        rw [Nat.cast_sub hlt_v.le]; push_cast; rfl
      rw [← hsub] at hmain_Z2
      exact_mod_cast hmain_Z2
    refine ⟨hmain_Z2, ?_, ?_⟩
    · intro hKv_max
      by_cases hneg : 112 * l_n * u_d * w.length ≤ 64 * u_n * l_d * steps.length
      · omega
      · have hcoef_pos : (0 : ℝ) < 112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
          have hlt_n : 64 * u_n * l_d * steps.length < 112 * l_n * u_d * w.length := by omega
          have hlt_R : (64 * u_n * l_d * steps.length : ℝ) < (112 * l_n * u_d * w.length : ℝ) := by
            exact_mod_cast hlt_n
          linarith
        have hwin := two_log_window_sharp_nat (circuitSteps v) (circuitOdds v) (by omega) hKv_max
        rw [habs_eq] at hwin
        have hexp := neg_side_exp_bound_18c hlt_v hwin
        have hchain : (112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            ((1 / (82 * (circuitOdds v : ℝ))) * (2 : ℝ) ^ circuitSteps v) ≤
            81 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v :=
          (mul_le_mul_of_nonneg_left hexp hcoef_pos.le).trans hmain_R
        have hcancel : (112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (82 * (circuitOdds v : ℝ))) ≤ 81 * (l_d : ℝ) * (u_d : ℝ) := by
          have h1 : ((112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
              64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
              (1 / (82 * (circuitOdds v : ℝ)))) * (2 : ℝ) ^ circuitSteps v ≤
              (81 * (l_d : ℝ) * (u_d : ℝ)) * (2 : ℝ) ^ circuitSteps v := by linarith
          exact le_of_mul_le_mul_right h1 (by positivity)
        have hKvR : (0 : ℝ) < 82 * (circuitOdds v : ℝ) := by
          have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
          positivity
        have hfin : 112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) ≤
            6642 * (l_d : ℝ) * (u_d : ℝ) * (circuitOdds v : ℝ) +
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hcancel hKvR.le
          rw [mul_assoc, one_div_mul_cancel hKvR.ne', mul_one] at hm
          linarith
        exact_mod_cast hfin
    · by_cases hneg : 112 * l_n * u_d * w.length ≤ 64 * u_n * l_d * steps.length
      · omega
      · have hcoef_pos : (0 : ℝ) < 112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
          have hlt_n : 64 * u_n * l_d * steps.length < 112 * l_n * u_d * w.length := by omega
          have hlt_R : (64 * u_n * l_d * steps.length : ℝ) < (112 * l_n * u_d * w.length : ℝ) := by
            exact_mod_cast hlt_n
          linarith
        have hpade := two_log_power_bound_nine_of_two_le (circuitSteps v) (circuitOdds v) (by omega)
        rw [habs_eq] at hpade
        have hexp := neg_side_exp_bound_18c hlt_v hpade
        have hchain : (112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            ((1 / (circuitOdds v : ℝ) ^ 9) * (2 : ℝ) ^ circuitSteps v) ≤
            81 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v :=
          (mul_le_mul_of_nonneg_left hexp hcoef_pos.le).trans hmain_R
        have hcancel : (112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (circuitOdds v : ℝ) ^ 9) ≤ 81 * (l_d : ℝ) * (u_d : ℝ) := by
          have h1 : ((112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) -
              64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
              (1 / (circuitOdds v : ℝ) ^ 9)) * (2 : ℝ) ^ circuitSteps v ≤
              (81 * (l_d : ℝ) * (u_d : ℝ)) * (2 : ℝ) ^ circuitSteps v := by linarith
          exact le_of_mul_le_mul_right h1 (by positivity)
        have hKv9 : (0 : ℝ) < (circuitOdds v : ℝ) ^ 9 := by
          have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
          positivity
        have hfin : 112 * (l_n : ℝ) * (u_d : ℝ) * (w.length : ℝ) ≤
            81 * (l_d : ℝ) * (u_d : ℝ) * (circuitOdds v : ℝ) ^ 9 +
            64 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hcancel hKv9.le
          rw [mul_assoc, one_div_mul_cancel hKv9.ne', mul_one] at hm
          linarith
        exact_mod_cast hfin

/-- **Pillar 2.3d — Mixed-Sign Multi-Swap Obstruction on `{(2, 1), (1, 2)}` (`Δ = 26 = 2 · 13`):**
On `{(2, 1), (1, 2)}` (mixed-sign in BOTH `cutDenZ = (-1, +5)` AND `defectZ = (+6, -4)`!):
1. `cocycleDet [⟨2, 1⟩] [⟨1, 2⟩] = 26`, and on ANY nontrivial cycle `CircuitPath x w x` on a `t`-swap
   chain from `StandardPair [⟨2, 1⟩] [⟨1, 2⟩] u v`, the factor `2` cancels unconditionally:
   `(cutDen (u ++ v) : ℤ) ∣ 13 * (cutDenZ v * univSwapSum steps + 2^{S(v)-3} * 3^{K(w₀)-2})` and
   `(cutDen (u ++ v) : ℤ) ∣ 13 * (cutDenZ u * univSwapSum steps - 2^{S(w₀)-3} * 3^{K(u)-2})`.
2. Whenever `¬ (13 ∣ cutDen (u ++ v))` and `0 < cutDenZ v ∧ defectZ v ≤ 0` (e.g. `v = [⟨1, 2⟩]`),
   there exists `q_v > 0` with `26 * q_v = (x - 1) * cutDenZ v - defectZ v` and
   `6174023679 * cutDenZ v ≤ 26 * q_v`!
3. Every nontrivial cycle word `w` over `{(2, 1), (1, 2)}` has `8 * count(1,2) < count(2,1)`
   (`> 89.28%` of circuits must be `(2, 1)`) AND `95,269 ≤ w.length`! -/
theorem mixed_sign_21_12_multi_swap_obstruction :
    (cocycleDet [⟨2, 1⟩] [⟨1, 2⟩] = 26 ∧
      cutDenZ [⟨2, 1⟩] = -1 ∧ cutDenZ [⟨1, 2⟩] = 5 ∧
      defectZ [⟨2, 1⟩] = 6 ∧ defectZ [⟨1, 2⟩] = -4) ∧
    (∀ {u v w : List Circuit} {steps : List UnivSwapStep} {x : ℕ},
      StandardPair [⟨2, 1⟩] [⟨1, 2⟩] u v →
      UnivSwapChain ⟨2, 1⟩ ⟨1, 2⟩ steps (u ++ v) w →
      CircuitPath x w x → x ≠ 1 →
      let D : ℤ := (cutDen (u ++ v) : ℤ)
      D ∣ (13 * (cutDenZ v * univSwapSum steps +
        (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 2))) ∧
      D ∣ (13 * (cutDenZ u * univSwapSum steps -
        (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 2))) ∧
      (¬ (13 ∣ cutDen (u ++ v)) → 0 < cutDenZ v → defectZ v ≤ 0 →
        ∃ q_v : ℤ, 0 < q_v ∧
          cutDenZ v * univSwapSum steps +
            (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 2) = q_v * D ∧
          6174023679 * cutDenZ v ≤ 26 * q_v) ∧
      8 * w.countP (fun c => decide (c = (⟨1, 2⟩ : Circuit))) <
        w.countP (fun c => decide (c = (⟨2, 1⟩ : Circuit))) ∧
      95269 ≤ w.length) := by
  have hdet : cocycleDet [⟨2, 1⟩] [⟨1, 2⟩] = 26 := by decide
  refine ⟨⟨hdet, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro u v w steps x huv hch hp hx
  have ⟨htw_imp, hlen_eq, hK_eq, hS_eq, _, _⟩ := universal_multi_swap_invariants hch
  have htw_w : TwoCircuitWord ⟨2, 1⟩ ⟨1, 2⟩ w := htw_imp (standardPair_twoCircuitWord huv).2.2
  have hne_u : u ≠ [] := standardPair_left_ne_nil huv
  have hne_uv : u ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil hne_u _
  have hne_w : w ≠ [] := by
    intro hnil; rw [hnil] at hlen_eq
    exact hne_uv (List.eq_nil_of_length_eq_zero hlen_eq.symm)
  have hlt_w := closed_path_sign hp hne_w
  have hlt_uv : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK_eq, ← hS_eq]
  have hD_eq : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt_uv.le]; push_cast; rfl
  have hKpos : 0 < circuitOdds (u ++ v) := by
    have ⟨hc1, _⟩ := hp.count_bounds
    have hlp : 0 < w.length := List.length_pos_of_ne_nil hne_w
    omega
  have hSpos : 0 < circuitSteps (u ++ v) := by
    have ⟨hc1, hc2⟩ := hp.count_bounds
    have hlp : 0 < w.length := List.length_pos_of_ne_nil hne_w
    omega
  have h2 := (isCoprime_two_three_cutDenZ hKpos hSpos).1
  obtain ⟨_, _, hdvd_u, hdvd_v, hcop_pin⟩ := universal_multi_swap_cycle_q_pinning huv hch hp
  have hS3 : circuitSteps [⟨1, 2⟩] = 3 := by decide
  have hK2 : circuitOdds [⟨2, 1⟩] = 2 := by decide
  rw [hdet, hS3, hK2] at hdvd_u hdvd_v hcop_pin
  have h26 : (26 : ℤ) = 2 * 13 := by norm_num
  have hdvd_v' : (cutDen (u ++ v) : ℤ) ∣ 13 * (cutDenZ v * univSwapSum steps +
      (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 2)) := by
    rw [hD_eq]
    have : cutDenZ (u ++ v) ∣ 2 * (13 * (cutDenZ v * univSwapSum steps +
        (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 2))) := by
      simpa only [h26, mul_assoc] using hdvd_v
    exact h2.symm.dvd_of_dvd_mul_left this
  have hdvd_u' : (cutDen (u ++ v) : ℤ) ∣ 13 * (cutDenZ u * univSwapSum steps -
      (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 2)) := by
    rw [hD_eq]
    have : cutDenZ (u ++ v) ∣ 2 * (13 * (cutDenZ u * univSwapSum steps -
        (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 2))) := by
      simpa only [h26, mul_assoc] using hdvd_u
    exact h2.symm.dvd_of_dvd_mul_left this
  -- Alphabet counting on `{(2, 1), (1, 2)}`:
  have hcounts : ∀ ds : List Circuit, TwoCircuitWord ⟨2, 1⟩ ⟨1, 2⟩ ds →
      ds.length = ds.countP (fun c => decide (c = (⟨2, 1⟩ : Circuit))) +
        ds.countP (fun c => decide (c = (⟨1, 2⟩ : Circuit))) ∧
      circuitOdds ds = 2 * ds.countP (fun c => decide (c = (⟨2, 1⟩ : Circuit))) +
        ds.countP (fun c => decide (c = (⟨1, 2⟩ : Circuit))) ∧
      circuitSteps ds = 3 * ds.countP (fun c => decide (c = (⟨2, 1⟩ : Circuit))) +
        3 * ds.countP (fun c => decide (c = (⟨1, 2⟩ : Circuit))) := by
    intro ds
    induction ds with
    | nil => intro _; simp [circuitOdds, circuitSteps]
    | cons c rest ih =>
      intro hds
      have hr := ih (fun d hd => hds d (by simp [hd]))
      simp only [List.length_cons, List.countP_cons, circuitOdds, circuitSteps,
        List.map_cons, List.sum_cons] at hr ⊢
      rcases hds c (by simp) with rfl | rfl
      · have hne12 : ¬ ((⟨2, 1⟩ : Circuit) = ⟨1, 2⟩) := by decide
        simp only [decide_true, hne12, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩
      · have hne21 : ¬ ((⟨1, 2⟩ : Circuit) = ⟨2, 1⟩) := by decide
        simp only [decide_true, hne21, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩
  obtain ⟨hlen_c, hK_c, hS_c⟩ := hcounts w htw_w
  have hpin_r := (cycle_step_ratio_tight_pinning hp hne_w hx).2.1
  have hK_floor := unconditional_min_odds_ge_190537 hp hne_w hx
  refine ⟨hdvd_v', hdvd_u', ?_, by omega, by omega⟩
  intro hnd13 hDv_pos hdv_np
  have h13_prime : Nat.Prime 13 := by decide
  have hcop13_nat : Nat.Coprime 13 (cutDen (u ++ v)) :=
    (h13_prime.coprime_iff_not_dvd).mpr hnd13
  have hcop13 : IsCoprime (13 : ℤ) (cutDenZ (u ++ v)) := by
    rw [← hD_eq]; exact_mod_cast hcop13_nat.isCoprime
  have hcop26 : IsCoprime (26 : ℤ) (cutDenZ (u ++ v)) := by
    rw [h26]; exact h2.mul_left hcop13
  obtain ⟨_, qv, _, hqv_eq, _, hpv⟩ := hcop_pin hcop26
  have hx_mem : x ∈ circuitValleys x w := by
    cases hw : w with
    | nil => exact absurd hw hne_w
    | cons c rest => simp [circuitValleys]
  have hx_floor : 6174023680 ≤ x := universal_min_valley_ge_6174023680 hp hne_w hx x hx_mem
  have hxZ : (6174023679 : ℤ) ≤ (x : ℤ) - 1 := by omega
  have hmul : 6174023679 * cutDenZ v ≤ ((x : ℤ) - 1) * cutDenZ v :=
    mul_le_mul_of_nonneg_right hxZ hDv_pos.le
  rw [← hD_eq] at hqv_eq
  refine ⟨qv, by linarith, hqv_eq, by linarith⟩

end Pillar2UniversalMultiSwap

/-! ## Section 3: Pillar 3 — Bařina `2^71` Raney Cascade (`1 ≤ r ≤ 43`) & Unconditional `K₀ = 190,537` Tradeoffs -/

section Pillar3BarinaAndBoundedRise

private theorem lg_linearize_18c {x₀ x : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ x) :
    lg x ≤ lg x₀ + (3 / 2 : ℝ) * (x / x₀ - 1) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hle
  have hdiv : lg x = lg x₀ + Real.log (x / x₀) / Real.log 2 := by
    unfold lg
    rw [Real.log_div hxpos.ne' hx₀.ne']
    ring
  have hlog_le : Real.log (x / x₀) ≤ x / x₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hxpos hx₀)
  have hnn : 0 ≤ x / x₀ - 1 := by
    have : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hle
    linarith
  obtain ⟨h2lo, _, _, _⟩ := log23_enclosure_18c
  have hln2_ge : (2 / 3 : ℝ) < Real.log 2 := by
    have h10 : (0 : ℝ) < (10 : ℝ) ^ 26 := by positivity
    nlinarith
  have hinv_le : (1 : ℝ) / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hstep : Real.log (x / x₀) / Real.log 2 ≤ (3 / 2 : ℝ) * (x / x₀ - 1) := by
    calc Real.log (x / x₀) / Real.log 2
        = Real.log (x / x₀) * (1 / Real.log 2) := by ring
      _ ≤ (x / x₀ - 1) * (1 / Real.log 2) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ ≤ (x / x₀ - 1) * (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hinv_le hnn
      _ = (3 / 2 : ℝ) * (x / x₀ - 1) := by ring
  linarith

private theorem lg_83_mul_barina_lt_43 : lg (83 * 72057431991) < 43 := by
  have h : (83 * 72057431991 : ℝ) < (2 : ℝ) ^ 43 := by norm_num
  have hlg := lg_lt_lg (by norm_num) h
  rwa [lg_pow, lg_two, mul_one] at hlg

private theorem lg_10_pow_105_lt_350 : lg ((10 : ℝ) ^ 105) < 350 := by
  have h : (10 : ℝ) ^ 105 < (2 : ℝ) ^ 350 := by
    calc (10 : ℝ) ^ 105 = ((10 : ℝ) ^ 3) ^ 35 := by rw [← pow_mul]
      _ < ((2 : ℝ) ^ 10) ^ 35 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
      _ = (2 : ℝ) ^ 350 := by rw [← pow_mul]
  have hlg := lg_lt_lg (by positivity) h
  have h2 : lg ((2 : ℝ) ^ 350) = 350 := by rw [lg_pow, lg_two, mul_one]; norm_num
  linarith

private theorem raneySD_A_nonneg_18c (r q : ℕ) : 0 ≤ raneySD_A r q := by
  unfold raneySD_A
  have h1 : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((r - q : ℕ) : ℝ) * (65 / 41 : ℝ) ^ q := by positivity
  linarith

private theorem raneySD_B_nonneg_18c {r q C : ℕ} (hC : 2 ≤ C) : 0 ≤ raneySD_B r q C := by
  unfold raneySD_B
  have hA := raneySD_A_nonneg_18c r q
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : 0 ≤ raneySD_A r q * ((C : ℝ) - 41 / 24) := mul_nonneg hA (by linarith)
  have h2 : (0 : ℝ) ≤ (6518 / 4345 * (41 / 24) - 2173 / 4345 : ℝ) * (q : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (33 / 16 : ℝ) * ((r - q : ℕ) : ℝ) := by positivity
  linarith

private theorem raneySD_A_mono_r_18c {r₁ r₂ q : ℕ} (h : r₁ ≤ r₂) :
    raneySD_A r₁ q ≤ raneySD_A r₂ q := by
  unfold raneySD_A
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right h q
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  nlinarith

private theorem raneySD_B_mono_r_18c {r₁ r₂ q C : ℕ} (h : r₁ ≤ r₂) (hC : 2 ≤ C) :
    raneySD_B r₁ q C ≤ raneySD_B r₂ q C := by
  unfold raneySD_B
  have hA := raneySD_A_mono_r_18c (q := q) h
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right h q
  nlinarith

private theorem raneySD_A_step_q_18c {r q : ℕ} (hq : q + 1 ≤ r) :
    raneySD_A r q ≤ raneySD_A r (q + 1) := by
  unfold raneySD_A
  have hsub : ((r - q : ℕ) : ℝ) = ((r - (q + 1) : ℕ) : ℝ) + 1 := by
    have : r - q = r - (q + 1) + 1 := by omega
    exact_mod_cast this
  rw [hsub, pow_succ']
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  have hnn : (0 : ℝ) ≤ ((r - (q + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem raneySD_A_mono_q_18c {r q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r) :
    raneySD_A r q₁ ≤ raneySD_A r q₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step q hle ih => exact (ih (by omega)).trans (raneySD_A_step_q_18c (by omega))

private theorem raneySD_B_mono_q_18c {r q₁ q₂ C : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r)
    (hC : 2 ≤ C) : raneySD_B r q₁ C ≤ raneySD_B r q₂ C := by
  unfold raneySD_B
  have hA := raneySD_A_mono_q_18c h12 h2r
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hq : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast h12
  have hsub1 : ((r - q₁ : ℕ) : ℝ) = (r : ℝ) - q₁ := by rw [Nat.cast_sub (h12.trans h2r)]
  have hsub2 : ((r - q₂ : ℕ) : ℝ) = (r : ℝ) - q₂ := by rw [Nat.cast_sub h2r]
  rw [hsub1, hsub2]
  nlinarith

private theorem zero_pos_no_cycle_18c {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ []) (h0 : segPosCount segs = 0) :
    x = 1 := by
  have hall : ∀ s ∈ segs, defectZ [s.2] ≤ 0 := by
    unfold segPosCount at h0
    rw [List.countP_eq_zero] at h0
    intro s hs
    have := h0 s hs
    simp only [decide_eq_true_eq, not_lt] at this
    exact this
  have hne_w : segWord segs ≠ [] := by
    cases segs with
    | nil => exact absurd rfl hne
    | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
  have hword_np : ∀ c ∈ segWord segs, defectZ [c] ≤ 0 := by
    clear p hne h0 hne_w
    induction segs with
    | nil => intro c hc; simp [segWord] at hc
    | cons s rest ih =>
      rcases s with ⟨n, c₀⟩
      intro c hc
      rw [segWord_cons] at hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hones | rfl | hrest
      · have heq : c = ⟨1, 1⟩ := (List.mem_replicate.mp hones).2
        rw [heq]; decide
      · exact hall (n, c) (by simp)
      · exact ih (fun s' hs' => hall s' (by simp [hs'])) c hrest
  exact nonpos_defect_word_no_nontrivial_cycle p hne_w hword_np

/-- **Master Two-Regime Contradiction under Bařina `2^71` (`K₀ = 72,057,431,991`):**
Because `83 * 72,057,431,991 = 5,980,766,855,253 < 2^43`, any linear `lg (cycleU w)` bound with
`43 * A + B < 72,057,431,991` contradicts `RawFloor 71` across ALL `K → ∞`! -/
theorem master_two_regime_contradiction_barina (h71 : RawFloor 71)
    {x : ℕ} {w : List Circuit} {A B : ℝ}
    (p : CircuitPath x w x) (ne : w ≠ []) (hx : x ≠ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : (circuitOdds w : ℝ) ≤ A * lg (cycleU w) + B)
    (hcheck : 43 * A + B < 72057431991) : False := by
  have hU1 := cycleU_gt_one p ne
  by_cases h105 : circuitOdds w ≤ 10 ^ 105
  · have hK := barina_min_odds_all_cycles h71 p ne hx
    have hKr : (72057431991 : ℝ) ≤ circuitOdds w := by exact_mod_cast hK
    have hU83 := cycleU_le_83_mul p ne hx h105
    have hlgU : lg (cycleU w) ≤ lg 83 + lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU83
      rw [lg_mul (by norm_num) (by positivity)] at h1
      exact h1
    have hlgK := lg_linearize_18c (x₀ := 72057431991) (by norm_num) hKr
    have hlg83K : lg 83 + lg 72057431991 < 43 := by
      rw [← lg_mul (by norm_num) (by norm_num)]
      exact lg_83_mul_barina_lt_43
    have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - 72057431991 := by linarith only [hKr]
    have hstep1 : lg (cycleU w) ≤
        43 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 72057431991) / 72057431991) := by
      have heq : (circuitOdds w : ℝ) / 72057431991 - 1 =
          ((circuitOdds w : ℝ) - 72057431991) / 72057431991 := by ring
      rw [heq] at hlgK
      linarith only [hlgU, hlgK, hlg83K]
    have hA_bound : 3 * A ≤ 2 * 72057431991 := by linarith only [hcheck, hA, hB]
    have hlin2 : (circuitOdds w : ℝ) ≤
        43 * A + B + (3 * A / (2 * 72057431991)) * ((circuitOdds w : ℝ) - 72057431991) := by
      have hmul : A * lg (cycleU w) ≤
          A * (43 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - 72057431991) / 72057431991)) :=
        mul_le_mul_of_nonneg_left hstep1 hA
      linarith only [hlin, hmul]
    have hslope : (3 * A / (2 * 72057431991)) * ((circuitOdds w : ℝ) - 72057431991) ≤
        (circuitOdds w : ℝ) - 72057431991 := by
      have hle1 : 3 * A / (2 * 72057431991) ≤ 1 := (div_le_one (by norm_num)).mpr hA_bound
      exact mul_le_of_le_one_left hdiff hle1
    linarith only [hlin2, hslope, hcheck]
  · have hKbig : 10 ^ 105 < circuitOdds w := Nat.lt_of_not_ge h105
    have hU9 := cycleU_le_two_pow9 p ne hx
    have hlgU : lg (cycleU w) ≤ 1 + 9 * lg (circuitOdds w) := by
      have h1 := lg_le_lg (by linarith only [hU1]) hU9
      rw [lg_mul (by norm_num) (by positivity), lg_two, lg_pow] at h1
      exact h1
    set T : ℝ := (10 : ℝ) ^ 105
    have hTpos : 0 < T := by positivity
    have hKr : T ≤ circuitOdds w := by
      have h' : ((10 ^ 105 : ℕ) : ℝ) ≤ (circuitOdds w : ℝ) := by exact_mod_cast hKbig.le
      simpa only [T, Nat.cast_pow, Nat.cast_ofNat] using h'
    have hcheck2_13 : 3151 * A + B < (10 : ℝ) ^ 13 := by linarith only [hcheck, hA, hB]
    have hTbig : (10 : ℝ) ^ 13 ≤ T := pow_le_pow_right₀ (by norm_num) (by decide)
    have hcheck2 : 3151 * A + B < T := hcheck2_13.trans_le hTbig
    have hlgK := lg_linearize_18c hTpos hKr
    have hdiff : (0 : ℝ) ≤ (circuitOdds w : ℝ) - T := by linarith only [hKr]
    have hlgT : lg T < 350 := lg_10_pow_105_lt_350
    have hstep1 : lg (circuitOdds w) ≤ 350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T) := by
      have heq : (circuitOdds w : ℝ) / T - 1 = ((circuitOdds w : ℝ) - T) / T := by
        field_simp [hTpos.ne']
      rw [heq] at hlgK
      exact hlgK.trans (add_le_add hlgT.le le_rfl)
    have hA_bound : 27 * A ≤ 2 * T := by linarith only [hcheck2, hA, hB]
    have hlin2 : (circuitOdds w : ℝ) ≤
        3151 * A + B + (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) := by
      have hmul : A * lg (cycleU w) ≤
          A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlgU, hstep1]) hA
      have halg : A * (1 + 9 * (350 + (3 / 2 : ℝ) * (((circuitOdds w : ℝ) - T) / T))) =
          3151 * A + (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) := by ring
      linarith only [hlin, hmul, halg]
    have hslope : (27 * A / (2 * T)) * ((circuitOdds w : ℝ) - T) ≤ (circuitOdds w : ℝ) - T := by
      have hle1 : 27 * A / (2 * T) ≤ 1 := (div_le_one (by positivity)).mpr hA_bound
      exact mul_le_of_le_one_left hdiff hle1
    linarith only [hlin2, hslope, hcheck2]

/-- **Pillar 3.1 Flagship — Complete Bařina `2^71` Closure of ALL `2^r` Sign Classes for `1 ≤ r ≤ 43`!**
Under `RawFloor 71`, EVERY nontrivial Collatz cycle has AT LEAST **`44` nontrivial perturbations
(`r ≥ 44`)** — closing ALL **`17,592,186,044,414`** (`> 17.59 TRILLION`) sign classes across
`1 ≤ r ≤ 43` (`> 67,108,864×` Wave 17D's unconditional `r ≤ 17`!).
(Honest scope note, per Wave 16D: `R_71 = 43` grows logarithmically in `K_0 = 72.057B` and remains
`o(K_0)`, blind to linear-density corridors.) -/
theorem raney_all_sign_classes_no_cycle_of_barina (h71 : RawFloor 71)
    {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x)
    (hne : segs ≠ []) (hr : segs.length ≤ 43) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact zero_pos_no_cycle_18c p hne h0
  · by_contra hx
    have ne_w : segWord segs ≠ [] := by
      cases segs with
      | nil => exact absurd rfl hne
      | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
    have hq_le_r : segPosCount segs ≤ segs.length := List.countP_le_length
    have hC : 2 * (segPosCount segs + 1) ≤ 2 ^ 7 := by omega
    have hA_le : raneySD_A segs.length (segPosCount segs) ≤ raneySD_A 43 43 :=
      (raneySD_A_mono_q_18c hq_le_r le_rfl).trans
        ((raneySD_A_mono_r_18c hr).trans (raneySD_A_mono_q_18c hr le_rfl))
    have hB_le : raneySD_B segs.length (segPosCount segs) 7 ≤ raneySD_B 43 43 7 :=
      (raneySD_B_mono_q_18c hq_le_r le_rfl (by decide)).trans
        ((raneySD_B_mono_r_18c hr (by decide)).trans (raneySD_B_mono_q_18c hr le_rfl (by decide)))
    have h43 : 43 * raneySD_A 43 43 + raneySD_B 43 43 7 < 72057431991 := by
      unfold raneySD_B raneySD_A; norm_num
    have hlin := raney_self_damped_K_bound p hx hpos hC
    exact master_two_regime_contradiction_barina h71 p ne_w hx
      (raneySD_A_nonneg_18c _ _) (raneySD_B_nonneg_18c (by decide)) hlin (by linarith)

private theorem raney_le_q_barina (h71 : RawFloor 71) {x q rMax C : ℕ}
    {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ rMax) (hq : segPosCount segs ≤ q) (hqr : q ≤ rMax)
    (hC2 : 2 ≤ C) (hC : 2 * (q + 1) ≤ 2 ^ C)
    (hcap : 43 * raneySD_A rMax q + raneySD_B rMax q C < 72057431991) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact zero_pos_no_cycle_18c p hne h0
  · by_contra hx
    have ne_w : segWord segs ≠ [] := by
      cases segs with
      | nil => exact absurd rfl hne
      | cons q' _ => rcases q' with ⟨n, c⟩; simp [segWord_cons]
    have hC' : 2 * (segPosCount segs + 1) ≤ 2 ^ C := by omega
    have hA_le : raneySD_A segs.length (segPosCount segs) ≤ raneySD_A rMax q :=
      (raneySD_A_mono_r_18c hr).trans (raneySD_A_mono_q_18c hq hqr)
    have hB_le : raneySD_B segs.length (segPosCount segs) C ≤ raneySD_B rMax q C :=
      (raneySD_B_mono_r_18c hr hC2).trans (raneySD_B_mono_q_18c hq hqr hC2)
    have hlin := raney_self_damped_K_bound p hx hpos hC'
    exact master_two_regime_contradiction_barina h71 p ne_w hx
      (raneySD_A_nonneg_18c _ _) (raneySD_B_nonneg_18c hC2) hlin (by linarith)

/-- **Pillar 3.2 Flagship — Upgraded Arbitrary-Position Fixed-`q` Caps under Bařina `2^71`:**
Under `RawFloor 71`, using `raney_self_damped_K_bound` with `K₀ = 72,057,431,991`:
- `q ≤ 1`: `r ≤ 686,181,561` (`215,509×` Wave 17D's unconditional `3,184`),
- `q ≤ 2`: `r ≤ 426,260,553` (`217,924×` Wave 17D's `1,956`),
- `q ≤ 3`: `r ≤ 270,088,774` (`216,938×` Wave 17D's `1,245`),
- `q ≤ 4`: `r ≤ 167,097,167`,
- `q ≤ 5`: `r ≤ 105,586,215`. -/
theorem raney_fixed_q_caps_of_barina (h71 : RawFloor 71) :
    (∀ {x : ℕ} {segs : List (ℕ × Circuit)},
      CircuitPath x (segWord segs) x → segs ≠ [] →
      segs.length ≤ 686181561 → segPosCount segs ≤ 1 → x = 1) ∧
    (∀ {x : ℕ} {segs : List (ℕ × Circuit)},
      CircuitPath x (segWord segs) x → segs ≠ [] →
      segs.length ≤ 426260553 → segPosCount segs ≤ 2 → x = 1) ∧
    (∀ {x : ℕ} {segs : List (ℕ × Circuit)},
      CircuitPath x (segWord segs) x → segs ≠ [] →
      segs.length ≤ 270088774 → segPosCount segs ≤ 3 → x = 1) ∧
    (∀ {x : ℕ} {segs : List (ℕ × Circuit)},
      CircuitPath x (segWord segs) x → segs ≠ [] →
      segs.length ≤ 167097167 → segPosCount segs ≤ 4 → x = 1) ∧
    (∀ {x : ℕ} {segs : List (ℕ × Circuit)},
      CircuitPath x (segWord segs) x → segs ≠ [] →
      segs.length ≤ 105586215 → segPosCount segs ≤ 5 → x = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x segs p hne hr hq
    exact raney_le_q_barina h71 (C := 2) p hne hr hq (by decide) (by decide) (by decide)
      (by unfold raneySD_B raneySD_A; norm_num)
  · intro x segs p hne hr hq
    exact raney_le_q_barina h71 (C := 3) p hne hr hq (by decide) (by decide) (by decide)
      (by unfold raneySD_B raneySD_A; norm_num)
  · intro x segs p hne hr hq
    exact raney_le_q_barina h71 (C := 3) p hne hr hq (by decide) (by decide) (by decide)
      (by unfold raneySD_B raneySD_A; norm_num)
  · intro x segs p hne hr hq
    exact raney_le_q_barina h71 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
      (by unfold raneySD_B raneySD_A; norm_num)
  · intro x segs p hne hr hq
    exact raney_le_q_barina h71 (C := 4) p hne hr hq (by decide) (by decide) (by decide)
      (by unfold raneySD_B raneySD_A; norm_num)

/-- **Pillar 3.3 — Upgraded Unconditional `B`-Bounded-Rise Exclusion (`K₀ = 190,537`):**
1. Upgrades Wave 15D's `bounded_rise_no_cycle_unconditional` by `2.40×` to **`190,537 ≤ B * m`**.
2. For `B = 2` (`∀ c ∈ w, c.rise ≤ 2`), couples `K₀ = 190,537` with Wave 18A's
   `cycle_circuit_density_upper` to force:
   - `95,269 ≤ w.length`,
   - `4150374992 * K < 10^10 * (w.length - riseOneCount w)`, AND
   - **`8300749984 * K < 10^10 * highRiseOdds w`** (`> 83.0074%` of ALL odd steps lie in rise-2
     circuits — double the general `> 41.5037%` floor!). -/
theorem bounded_rise_no_cycle_unconditional_190537 {B x : ℕ} {w : List Circuit}
    (hB : ∀ c ∈ w, c.rise ≤ B) (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    190537 ≤ B * w.length ∧
    (B = 2 →
      95269 ≤ w.length ∧
      4150374992 * circuitOdds w < 10000000000 * (w.length - riseOneCount w) ∧
      8300749984 * circuitOdds w < 10000000000 * highRiseOdds w) := by
  have hmain : 190537 ≤ B * w.length :=
    (unconditional_min_odds_ge_190537 hp hne hx).trans (odds_le_of_bounded_rise hB)
  refine ⟨hmain, fun hB2 => ?_⟩
  subst hB2
  have hv := validWord_of_path_18c hp
  have hex0 : riseExcessAboveTwo w = 0 := by
    unfold riseExcessAboveTwo
    have aux : ∀ ds : List Circuit, (∀ c ∈ ds, c.rise ≤ 2) →
        (ds.map (fun c => c.rise - 2)).sum = 0 := by
      intro ds
      induction ds with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro hds
        have hc := hds c (by simp)
        have hr := ih (fun d hd => hds d (by simp [hd]))
        simp only [List.map_cons, List.sum_cons, hr, add_zero]
        omega
    exact aux w hB
  have hid := odds_eq_two_len_sub_riseOne_add_excess_18c hv
  have hsplit := odds_split_rise_one_18c hv
  have hlen_ub := cycle_circuit_density_upper hp hne hx
  have hr1_le : riseOneCount w ≤ w.length := List.countP_le_length
  rw [hex0, add_zero] at hid
  exact ⟨by omega, by omega, by omega⟩

/-- **Pillar 3.4 Flagship — Unconditional Maximum-Rise Tradeoffs (`K₀ = 190,537` + Wave 18A Density):**
For EVERY nontrivial positive Collatz cycle `CircuitPath x w x` (`w ≠ []`, `x ≠ 1`):
1. `∃ c ∈ w, 190537 ≤ c.rise * w.length` (`max_rise ≥ ⌈190,537 / m⌉` unconditionally!),
2. Coupled with Wave 18A's `cycle_high_rise_density_lower`:
   `4150374992 * circuitOdds w < 10000000000 * highRiseOdds w` and `∃ c ∈ w, 2 ≤ c.rise`,
3. Concrete unconditional milestones:
   - `m ≤ 95,268 → ∃ c ∈ w, 3 ≤ c.rise`,
   - `m ≤ 10,000 → ∃ c ∈ w, 20 ≤ c.rise`,
   - `m ≤ 1,000 → ∃ c ∈ w, 191 ≤ c.rise`,
   - `m ≤ 73 → ∃ c ∈ w, 2,611 ≤ c.rise`, AND
4. Under Bařina `RawFloor 71`: `∃ c ∈ w, 72057431991 ≤ c.rise * w.length`
   (e.g., `m ≤ 36,028,715,995 → ∃ c ∈ w, 3 ≤ c.rise`). -/
theorem max_rise_lower_bound_of_small_m {x : ℕ} {w : List Circuit}
    (hp : CircuitPath x w x) (hne : w ≠ []) (hx : x ≠ 1) :
    (∃ c ∈ w, 190537 ≤ c.rise * w.length) ∧
    (4150374992 * circuitOdds w < 10000000000 * highRiseOdds w ∧ ∃ c ∈ w, 2 ≤ c.rise) ∧
    (w.length ≤ 95268 → ∃ c ∈ w, 3 ≤ c.rise) ∧
    (w.length ≤ 10000 → ∃ c ∈ w, 20 ≤ c.rise) ∧
    (w.length ≤ 1000 → ∃ c ∈ w, 191 ≤ c.rise) ∧
    (w.length ≤ 73 → ∃ c ∈ w, 2611 ≤ c.rise) ∧
    (RawFloor 71 → ∃ c ∈ w, 72057431991 ≤ c.rise * w.length) := by
  have hex_max : ∀ (T : ℕ), T ≤ circuitOdds w → ∃ c ∈ w, T ≤ c.rise * w.length := by
    intro T hT
    by_contra hno
    push Not at hno
    have hsum : ∀ ds : List Circuit, ds ≠ [] → (∀ c ∈ ds, c.rise * w.length < T) →
        circuitOdds ds * w.length < T * ds.length := by
      intro ds
      induction ds with
      | nil => intro h; exact absurd rfl h
      | cons c rest ih =>
        intro _ hall
        have hc := hall c (by simp)
        have ho : circuitOdds (c :: rest) = c.rise + circuitOdds rest := rfl
        rw [ho, List.length_cons, Nat.add_mul, Nat.mul_succ]
        cases rest with
        | nil => simp [circuitOdds]; omega
        | cons _ _ =>
          have hr := ih (by simp) (fun d hd => hall d (by simp [hd]))
          omega
    have h1 := hsum w hne hno
    have h2 : T * w.length ≤ circuitOdds w * w.length := Nat.mul_le_mul_right w.length hT
    omega
  have h190 := hex_max 190537 (unconditional_min_odds_ge_190537 hp hne hx)
  have hhi := cycle_high_rise_density_lower hp hne hx
  have hex2 : ∃ c ∈ w, 2 ≤ c.rise := by
    by_contra hno
    push Not at hno
    have hB1 : ∀ c ∈ w, c.rise ≤ 1 := fun c hc => by have := hno c hc; omega
    have hlen_ub := cycle_circuit_density_upper hp hne hx
    have hle := odds_le_of_bounded_rise hB1
    rw [one_mul] at hle
    have hKpos : 0 < circuitOdds w := (List.length_pos_iff.mpr hne).trans_le hp.count_bounds.1
    omega
  have hcor : ∀ M B : ℕ, 190537 > (B - 1) * M → w.length ≤ M → ∃ c ∈ w, B ≤ c.rise := by
    intro M B hMB hM
    obtain ⟨c, hcm, hcmul⟩ := h190
    refine ⟨c, hcm, ?_⟩
    by_contra hlt
    have hle1 : c.rise ≤ B - 1 := by omega
    have hmul : c.rise * w.length ≤ (B - 1) * M := Nat.mul_le_mul hle1 hM
    omega
  refine ⟨h190, ⟨hhi, hex2⟩,
    hcor 95268 3 (by decide),
    hcor 10000 20 (by decide),
    hcor 1000 191 (by decide),
    hcor 73 2611 (by decide),
    fun h71 => hex_max 72057431991 (barina_min_odds_all_cycles h71 hp hne hx)⟩

end Pillar3BarinaAndBoundedRise

/-! ## Public Theorem Axiom Audit (EVERY Public Theorem) -/

#print axioms k_eq_one_circuit_strictly_decreases
#print axioms escaping_3n1_no_bounded_rise_one
#print axioms escaping_3n1_high_rise_density_lower
#print axioms five_n_plus_one_one_one_strictly_increases
#print axioms five_n_plus_one_escape_drift_separation
#print axioms standardPair_det_exact_exponents
#print axioms universal_multi_swap_invariants
#print axioms universal_multi_swap_defectZ_jump
#print axioms universal_multi_swap_exact_u_v_identities
#print axioms universal_multi_swap_cycle_q_pinning
#print axioms universal_smooth_multi_swap_sunit_reduction
#print axioms nonpos_defect_word_no_nontrivial_cycle
#print axioms neg_cutDen_word_no_cycle
#print axioms smooth_nonflat_alphabet_sign_obstructions
#print axioms mixed_sign_smooth_32_42_multi_swap_obstruction
#print axioms mixed_sign_21_12_multi_swap_obstruction
#print axioms master_two_regime_contradiction_barina
#print axioms raney_all_sign_classes_no_cycle_of_barina
#print axioms raney_fixed_q_caps_of_barina
#print axioms bounded_rise_no_cycle_unconditional_190537
#print axioms max_rise_lower_bound_of_small_m

end Collatz.Wave18.EscapeDriftAndUniversalMultiSwap
