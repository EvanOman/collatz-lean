/-
Wave 17A: Breaking Past `86`/`135` via Joint Additive-Constant & Warmup-5 Potential (`87` at `2^71`,
`136` at `2^100`, All Heights to `∞`), Exact 3-Circuit Overlapping Game & 2-Step Shift Analysis,
Complete `r = 6` Closure of All `47/64` Sign Classes (Including `++++++`), All-`r` Three- & Four-
Adjacent-Positive Exclusions (`r ≤ 260`, `r ≤ 62`), and All-`m` 1-Swap Almost-Christoffel Exclusions.

Builds directly on `Collatz.Theory.PrimeCancellationPadeAndPairWall`,
`Collatz.Wave16.AlternatingFourPertAndFloorTable`, and
`Collatz.Wave16.ChristoffelCocycleAndFourPert`.

Architecture:
* Section 1 (Pillar 1a — Tightened T17 Potential, Warmup-5 Budget, and Unbounded `87`/`136` Floors):
  - `delta_enclosure_seven` (`1.5849624 < δ < 1.5849626`), `potR17_step` (`λ₁₇ = 1.54136`, shift `67`),
  - `potR17_ge_lam_rise` (`λ₁₇ * r ≤ potR17 (r + c) c`, gaining `D / λ₁₇` across the full sum),
  - `potR17_le_lam_add` (`potR17 h c ≤ λ₁₇ * h + ε₁₇ A / L`),
  - `t17_budget`: 5-step warmup split yielding `K ≤ 16 h(x) + (2.124 h(x) + 14.18) · 1.54136^m`,
  - `t17_exact_82K_ceilings`: `81` circuits at `2^71` (was `80`) and `126` at `2^100` (was `125`),
  - `one_sided_window_101`: kernel-certified window closing `[2^101, 2^107)` for `m = 136`,
  - `t17_one_sided_floor_71` (`≤ 87` circuits for ALL `x ≥ 2^71` to `∞`, upgrading `86 → 87`),
  - `t17_one_sided_floor_100` (`≤ 136` circuits for ALL `x ≥ 2^100` to `∞`, upgrading `135 → 136`).
* Section 2 (Pillar 1b — Exact 3-Circuit Overlapping Game & 2-Step Composed Shift, T16 §5.3):
  - `t17_pair_factor_strictly_tighter`,
  - `three_circuit_overlap_game_tight` (3-circuit period-2 sharpness witness),
  - `two_circuit_composed_sunit_identity` and `two_step_composed_shift_vacuous`.
* Section 3 (Pillar 2 — `r = 6` Complete `47/64` Closure & All-`r` `q = 3, 4` Adjacent Exclusions):
  - `lg_three_halves_lt_ten_seventeenths` (`lg (3 / 2) < 10 / 17` via `3^17 < 2^27`),
  - `three_adj_pos_defect_K_bound` & `three_adj_pos_defect_no_cycle_le_260` (`+++---...---`, `r ≤ 260`),
  - `four_adj_pos_defect_K_bound` & `four_adj_pos_defect_no_cycle_le_62` (`++++---...---`, `r ≤ 62`),
  - `six_perturbation_all_pos_no_cycle` (`++++++`), `six_perturbation_three_pos_adj_no_cycle` (`+++---`),
    `six_perturbation_four_pos_adj_no_cycle` (`++++--`), `six_perturbation_two_one_neg1_no_cycle` (`++-+--`),
    `six_perturbation_two_one_neg2_no_cycle` (`++--+-`),
  - `six_perturbation_47_of_64_no_cycle` (ALL `47/64` closed sign classes of `r = 6`, 100% unconditional!).
* Section 4 (Pillar 3 — Universal Smooth-Pair 1-Swap Reductions, All-`m` Exclusions & `3n + d` Structure):
  - `one_swap_smooth_pair_sunit_reduction` (both `u`-form and dual `v`-form with `{2, 3}`-cancellation),
  - `one_swap_unit_det_sunit_reduction` (`cutDenZ u = ± 1` or `cutDenZ v = ± 1` ⇒ `d ∣ (2^p ± 3^q)` / `2^p 3^q ± 1`),
  - `one_swap_left_family_no_cycle` (`[(1,1),(2,1)]^{m+1} ++ [(2,1)]`, ALL `m ≥ 0`, zero floor, zero Baker),
  - `one_swap_right_family_no_cycle` (`[(1,1)] ++ [(1,1),(2,1)]^{m+1}`, ALL `m ≥ 0`, zero floor, zero Baker),
  - `one_swap_det47_family_no_cycle` (`[(1,1),(1,1),(2,1)]^{m+1} ++ [(1,1),(2,1)]`, ALL `m ≥ 0`, zero floor, zero Baker),
  - `one_swap_3n_plus_d_structure` (exact `d ∣ defectZ w₁ ↔ d ∣ E_red` characterization + certified `m = 1, 7` witnesses).
-/

import Collatz.Theory.PrimeCancellationPadeAndPairWall
import Collatz.Wave16.AlternatingFourPertAndFloorTable
import Collatz.Wave16.ChristoffelCocycleAndFourPert

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave17.ThreeCircuitWindowAndSixPert

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth
open Collatz.Wave13A Collatz.Wave13D Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.PadeSmoothSeparation
open Collatz.Theory.PrimeCancellationPadeAndPairWall
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (cutDenZ cutDenZ_append flatDefectWeight flat_defect_pos_sum StripFlat)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16.AlternatingFourPertAndFloorTable

open private edge_cost_bits cofactorBits_nonneg_of_fits from Collatz.Theory.PadeSmoothSeparation
open private edge_bits height_factor from Collatz.Wave5.UnconditionalCircuits

/-! ## Section 1: Pillar 1a — Tightened T17 Potential, Warmup-5 Budget, and Unbounded `87` / `136` Floors -/

section Pillar1a

/-- Seven-digit rational enclosure of `δ = log 3 / log 2` from Mathlib's 9-digit log bounds. -/
theorem delta_enclosure_seven :
    (15849624 / 10000000 : ℝ) < delta ∧ delta < 15849626 / 10000000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · exact (lt_div_iff₀ htwo).mpr (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9])
  · exact (div_lt_iff₀ htwo).mpr (by linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9])

/-- Tightened rational edge cost of one circuit:
`h(y) + 0.5849624 · cof + (fall - 1) ≤ 1.5849626 · h(x)`. -/
theorem edge_cost_rational17 {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    bitHeight y + 5849624 / 10000000 * cofactorBits a x + ((a.fall : ℝ) - 1) ≤
      15849626 / 10000000 * bitHeight x := by
  have e := edge_cost_bits f
  have hc := cofactorBits_nonneg_of_fits f
  have hx := bitHeight_nonneg_t16 x
  obtain ⟨lo, hi⟩ := delta_enclosure_seven
  nlinarith only [e, mul_nonneg (sub_nonneg.mpr (show (5849624 / 10000000 : ℝ) ≤ delta - 1 by
    linarith only [lo])) hc, mul_nonneg (sub_nonneg.mpr hi.le) hx]

/-- Tightened two-state potential `Φ₁₇(h, c)` with `D₁₇ = 1.5849626`, `ε₁₇ = 0.5849624`,
`λ₁₇ = 1.54136`, and `κ₁₇ = λ₁₇ / D₁₇ = 15413600 / 15849626`. -/
noncomputable def potR17 (h c : ℝ) : ℝ :=
  if h ≤ 2083 / 5 + 34 / 5 * c then
    15849626 / 10000000 * h - 5849624 / 10000000 * c
  else
    15413600 / 15849626 * (15849626 / 10000000 * h - 5849624 / 10000000 * c)

/-- **Tightened T17 potential step (shift `67`, base `1.54136`):**
Exploits the uncovered lower bound `u = D₁₇ h - ε₁₇ c > D₁₇ A` to cut T16's additive shift from
`69` to `67` while simultaneously tightening the per-circuit base from `1.5414` to `1.54136`. -/
theorem potR17_step {h c f h' c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hf : 1 ≤ f)
    (edge : h' + 5849624 / 10000000 * c + (f - 1) ≤ 15849626 / 10000000 * h)
    (win : h ≤ 2083 / 5 + 34 / 5 * f ∨ h ≤ 2083 / 5 + 34 / 5 * max c c') :
    potR17 h' c' + 67 ≤ 154136 / 100000 * (potR17 h c + 67) := by
  unfold potR17
  split_ifs with h1 h2 h2
  · -- cov → cov
    linarith
  · -- uncov → cov
    linarith
  · -- cov → uncov
    linarith
  · -- uncov → uncov
    rcases win with w | w
    · linarith
    · rcases le_total c c' with hcc | hcc
      · rw [max_eq_right hcc] at w; linarith
      · rw [max_eq_left hcc] at w; linarith

/-- **Tightened rise domination (`λ₁₇ * r ≤ potR17 (r + c) c`):**
Improves T16's `r ≤ potR (r + c) c` by the full factor `λ₁₇` (and saves `D / λ₁₇` across the
geometric sum of rises). -/
theorem potR17_ge_lam_rise {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    154136 / 100000 * r ≤ potR17 (r + c) c := by
  unfold potR17
  split_ifs <;> linarith

/-- **Universal `λ₁₇`-slope upper bound on `potR17`:**
For ALL `h` and `c ≥ 0`, `potR17 h c ≤ λ₁₇ * h + ε₁₇ * A / L`. -/
theorem potR17_le_lam_add {h c : ℝ} (hc : 0 ≤ c) :
    potR17 h c ≤ 154136 / 100000 * h + (5849624 / 10000000) * (2083 / 5) / (34 / 5) := by
  unfold potR17
  split_ifs with h1
  · rcases le_or_gt h (2083 / 5) with hle | hgt
    · linarith
    · linarith
  · linarith

/-- The T17 potential of a circuit at its starting valley. -/
noncomputable def pot17 (a : Circuit) (x : ℕ) : ℝ := potR17 (bitHeight x) (cofactorBits a x)

theorem pot17_step {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    pot17 b y + 67 ≤ 154136 / 100000 * (pot17 a x + 67) :=
  potR17_step (cofactorBits_nonneg_of_fits f) (cofactorBits_nonneg_of_fits g)
    (by exact_mod_cast f.choose_spec.2.1) (edge_cost_rational17 f) (circuit_window_frac f g)

theorem rise_le_pot17_div_lam {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    (a.rise : ℝ) ≤ pot17 a x / (154136 / 100000) := by
  rw [le_div_iff₀ (by norm_num)]
  unfold pot17
  rw [height_factor f, mul_comm]
  exact potR17_ge_lam_rise (Nat.cast_nonneg _) (cofactorBits_nonneg_of_fits f)

theorem pot17_nonneg {x y : ℕ} {a : Circuit} (f : a.Fits x y) : 0 ≤ pot17 a x := by
  have h := rise_le_pot17_div_lam f
  have hr : (0 : ℝ) ≤ a.rise := Nat.cast_nonneg _
  linarith

/-- **Tightened overlapping-window odd-step sum** starting at anchor circuit `a : x → y`
followed by `cs` (`y → z`): uses `rise_le_pot17_div_lam` directly at every step, gaining a full
factor `D / λ₁₇` over T16's `overlap_chain`. -/
theorem overlap_chain17 {cs : List Circuit} : ∀ {x y z : ℕ} {a : Circuit}, a.Fits x y →
    CircuitPath y cs z →
    (circuitOdds (a :: cs) : ℝ) ≤
      (pot17 a x + 67) / (154136 / 100000 * (54136 / 100000)) *
        ((154136 / 100000 : ℝ) ^ (a :: cs).length - 1) := by
  induction cs with
  | nil =>
    intro x y z a f p
    cases p
    have hr := rise_le_pot17_div_lam f
    have h0 := pot17_nonneg f
    simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_singleton, pow_one]
    have heq : (pot17 a x + 67) / (154136 / 100000 * (54136 / 100000)) *
        ((154136 / 100000 : ℝ) - 1) = (pot17 a x + 67) / (154136 / 100000) := by
      field_simp; ring
    rw [heq]
    linarith
  | cons b cs ih =>
    intro x y z a f p
    cases p with
    | cons g tail =>
      have hodds := ih g tail
      have step := pot17_step f g
      have hr := rise_le_pot17_div_lam f
      have h0 := pot17_nonneg f
      set P : ℝ := (154136 / 100000 : ℝ) ^ (b :: cs).length with hP
      have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
      have hpow : (154136 / 100000 : ℝ) ^ (a :: b :: cs).length = 154136 / 100000 * P := by
        rw [List.length_cons, pow_succ, mul_comm]
      have hsum : (circuitOdds (a :: b :: cs) : ℝ) = a.rise + circuitOdds (b :: cs) := by
        simp [circuitOdds]
      rw [hsum, hpow]
      have hstep' : (pot17 b y + 67) / (154136 / 100000 * (54136 / 100000)) * (P - 1) ≤
          (154136 / 100000 * (pot17 a x + 67)) / (154136 / 100000 * (54136 / 100000)) * (P - 1) := by
        have hPnn : 0 ≤ P - 1 := by linarith
        gcongr
      have hid : (pot17 a x + 67) / (154136 / 100000) +
          (154136 / 100000 * (pot17 a x + 67)) / (154136 / 100000 * (54136 / 100000)) * (P - 1) =
          (pot17 a x + 67) / (154136 / 100000 * (54136 / 100000)) * (154136 / 100000 * P - 1) := by
        field_simp; ring
      linarith

private theorem single_step_height17 {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    bitHeight y ≤ 15849626 / 10000000 * bitHeight x ∧ (a.rise : ℝ) ≤ bitHeight x := by
  have he := edge_cost_rational17 f
  have hc := cofactorBits_nonneg_of_fits f
  have hf : (1 : ℝ) ≤ a.fall := by exact_mod_cast f.choose_spec.2.1
  exact ⟨by linarith, (edge_bits f).1⟩

/-- **T17 Warmup-5 Odd-Step Budget:**
Splits the first 5 circuits into a zero-shift warmup phase (`∑_{j<5} rise_j ≤ 16 h(x)`,
`h_5 ≤ D₁₇^5 h(x)`) before switching into `overlap_chain17`, shrinking the additive constant from
T16's `85.02` down to `14.18` (a `6×` reduction!) and tightening the base to `1.54136`:
`K ≤ 16 h(x) + (2.124 h(x) + 14.18) · 1.54136^m`. -/
theorem t17_budget {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    (circuitOdds cs : ℝ) ≤
      16 * bitHeight x + (2124 * bitHeight x + 14180) / 1000 * (154136 / 100000 : ℝ) ^ cs.length := by
  have hx := bitHeight_nonneg_t16 x
  -- Peel up to 5 warmup circuits cleanly
  cases p with
  | nil =>
    simp only [circuitOdds, List.map_nil, List.sum_nil, Nat.cast_zero, List.length_nil, pow_zero, mul_one]
    positivity
  | @cons _ x1 _ c0 cs1 f0 p1 =>
    have ⟨h1, r0⟩ := single_step_height17 f0
    have h1nn := bitHeight_nonneg_t16 x1
    cases p1 with
    | nil =>
      simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.length_singleton, pow_one]
      linarith
    | @cons _ x2 _ c1 cs2 f1 p2 =>
      have ⟨h2, r1⟩ := single_step_height17 f1
      have h2nn := bitHeight_nonneg_t16 x2
      cases p2 with
      | nil =>
        simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.length_cons, List.length_nil]
        push_cast; norm_num; linarith
      | @cons _ x3 _ c2 cs3 f2 p3 =>
        have ⟨h3, r2⟩ := single_step_height17 f2
        have h3nn := bitHeight_nonneg_t16 x3
        cases p3 with
        | nil =>
          simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            List.length_cons, List.length_nil]
          push_cast; norm_num; linarith
        | @cons _ x4 _ c3 cs4 f3 p4 =>
          have ⟨h4, r3⟩ := single_step_height17 f3
          have h4nn := bitHeight_nonneg_t16 x4
          cases p4 with
          | nil =>
            simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.length_cons, List.length_nil]
            push_cast; norm_num; linarith
          | @cons _ x5 _ c4 cs5 f4 p5 =>
            have ⟨h5, r4⟩ := single_step_height17 f4
            have h5nn := bitHeight_nonneg_t16 x5
            have hwarm : (c0.rise : ℝ) + c1.rise + c2.rise + c3.rise + c4.rise ≤ 16 * bitHeight x := by
              linarith
            have hx5 : bitHeight x5 ≤ (15849626 / 10000000 : ℝ) ^ 5 * bitHeight x := by
              norm_num at *; linarith
            cases p5 with
            | nil =>
              simp only [circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                List.length_cons, List.length_nil]
              push_cast
              have hnn : (0 : ℝ) ≤ (2124 * bitHeight x + 14180) / 1000 * (154136 / 100000 : ℝ) ^ 5 := by
                positivity
              linarith
            | @cons _ x6 _ c5 cs6 f5 p6 =>
              have htail := overlap_chain17 f5 p6
              have hpot := potR17_le_lam_add (h := bitHeight x5) (cofactorBits_nonneg_of_fits f5)
              change pot17 c5 x5 ≤ _ at hpot
              have hsum : (circuitOdds (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: cs6) : ℝ) =
                  (c0.rise : ℝ) + c1.rise + c2.rise + c3.rise + c4.rise + circuitOdds (c5 :: cs6) := by
                simp only [circuitOdds, List.map_cons, List.sum_cons]; push_cast; ring
              have hlen : (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: cs6).length = (c5 :: cs6).length + 5 := by
                simp
              rw [hsum, hlen, pow_add]
              set Q : ℝ := (154136 / 100000 : ℝ) ^ (c5 :: cs6).length with hQ
              have hQpos : 0 < Q := by positivity
              have hpot_nn : 0 ≤ pot17 c5 x5 + 67 := by have := pot17_nonneg f5; linarith
              have htail_le : (circuitOdds (c5 :: cs6) : ℝ) ≤
                  (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) * Q := by
                have h1 : (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) * (Q - 1) ≤
                    (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) * Q := by
                  have hfac : 0 ≤ (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) := by positivity
                  linarith
                exact htail.trans h1
              have hcoef : (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) ≤
                  (2124 * bitHeight x + 14180) / 1000 * (154136 / 100000 : ℝ) ^ 5 := by
                norm_num at hx5 hpot ⊢
                linarith
              have hmul : (pot17 c5 x5 + 67) / (154136 / 100000 * (54136 / 100000)) * Q ≤
                  (2124 * bitHeight x + 14180) / 1000 * (Q * (154136 / 100000 : ℝ) ^ 5) := by
                have hm := mul_le_mul_of_nonneg_right hcoef hQpos.le
                linarith only [hm]
              linarith only [hwarm, htail_le, hmul]

/-- The T17 closing predicate `c * m * budget17(m, F) ≤ 2^F` cleared of denominators. -/
def closes17 (c m F : ℕ) : Bool :=
  decide (c * m * (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m) ≤
    2 ^ F * (1000 * 100000 ^ m))

/-- The T17 budget cutoff predicate `budget17(m, F) ≤ Kmax` cleared of denominators. -/
def budget17Le (m F Kmax : ℕ) : Bool :=
  decide (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m ≤
    Kmax * (1000 * 100000 ^ m))

theorem closes17_sound {c m F : ℕ} (h : closes17 c m F = true) :
    (c : ℝ) * m * (16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
      (154136 / 100000 : ℝ) ^ m) ≤ (2 : ℝ) ^ F := by
  have hn : c * m * (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m) ≤
      2 ^ F * (1000 * 100000 ^ m) := by simpa [closes17] using h
  have hr : (c : ℝ) * m * (16000 * ((F : ℝ) + 1) * 100000 ^ m +
      (2124 * ((F : ℝ) + 1) + 14180) * 154136 ^ m) ≤ (2 : ℝ) ^ F * (1000 * 100000 ^ m) := by
    exact_mod_cast hn
  have hden : (0 : ℝ) < 1000 * (100000 : ℝ) ^ m := by positivity
  rw [div_pow]
  have hrewrite : (c : ℝ) * m * (16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
      ((154136 : ℝ) ^ m / (100000 : ℝ) ^ m)) * (1000 * (100000 : ℝ) ^ m) =
      (c : ℝ) * m * (16000 * ((F : ℝ) + 1) * (100000 : ℝ) ^ m +
        (2124 * ((F : ℝ) + 1) + 14180) * (154136 : ℝ) ^ m) := by
    field_simp; ring
  nlinarith

theorem budget17Le_sound {m F Kmax : ℕ} (h : budget17Le m F Kmax = true) :
    16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
      (154136 / 100000 : ℝ) ^ m ≤ Kmax := by
  have hn : 16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m ≤
      Kmax * (1000 * 100000 ^ m) := by simpa [budget17Le] using h
  have hr : 16000 * ((F : ℝ) + 1) * (100000 : ℝ) ^ m +
      (2124 * ((F : ℝ) + 1) + 14180) * (154136 : ℝ) ^ m ≤ (Kmax : ℝ) * (1000 * (100000 : ℝ) ^ m) := by
    exact_mod_cast hn
  have hden : (0 : ℝ) < 1000 * (100000 : ℝ) ^ m := by positivity
  rw [div_pow]
  have hrewrite : (16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
      ((154136 : ℝ) ^ m / (100000 : ℝ) ^ m)) * (1000 * (100000 : ℝ) ^ m) =
      16000 * ((F : ℝ) + 1) * (100000 : ℝ) ^ m +
        (2124 * ((F : ℝ) + 1) + 14180) * (154136 : ℝ) ^ m := by
    field_simp; ring
  nlinarith

theorem shell_budget17_mono {x F m n : ℕ} (hi : x < 2 ^ (F + 1)) (hn : n ≤ m) :
    16 * bitHeight x + (2124 * bitHeight x + 14180) / 1000 * (154136 / 100000 : ℝ) ^ n ≤
      16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 * (154136 / 100000 : ℝ) ^ m := by
  have hbh := bitHeight_le_of_lt hi
  have hb0 := bitHeight_nonneg_t16 x
  have hp : (154136 / 100000 : ℝ) ^ n ≤ (154136 / 100000 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hn
  have hm := mul_le_mul (show (2124 * bitHeight x + 14180) / 1000 ≤
      (2124 * ((F : ℝ) + 1) + 14180) / 1000 by linarith) hp (by positivity) (by positivity)
  linarith

theorem closes17_succ {c m F : ℕ} (h : closes17 c m F = true) : closes17 c m (F + 1) = true := by
  simp only [closes17, decide_eq_true_eq] at h ⊢
  have h1 : 16000 * (F + 1 + 1) ≤ 2 * (16000 * (F + 1)) := by omega
  have h2 : 2124 * (F + 1 + 1) + 14180 ≤ 2 * (2124 * (F + 1) + 14180) := by omega
  have hsum : 16000 * (F + 1 + 1) * 100000 ^ m + (2124 * (F + 1 + 1) + 14180) * 154136 ^ m ≤
      2 * (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m) := by
    have ha := Nat.mul_le_mul_right (100000 ^ m) h1
    have hb := Nat.mul_le_mul_right (154136 ^ m) h2
    linarith
  calc c * m * (16000 * (F + 1 + 1) * 100000 ^ m + (2124 * (F + 1 + 1) + 14180) * 154136 ^ m)
      ≤ c * m * (2 * (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m)) :=
        Nat.mul_le_mul_left _ hsum
    _ = 2 * (c * m * (16000 * (F + 1) * 100000 ^ m + (2124 * (F + 1) + 14180) * 154136 ^ m)) := by ring
    _ ≤ 2 * (2 ^ F * (1000 * 100000 ^ m)) := Nat.mul_le_mul_left _ h
    _ = 2 ^ (F + 1) * (1000 * 100000 ^ m) := by ring

theorem closes17_mono {c m F F' : ℕ} (h : closes17 c m F = true) (hF : F ≤ F') :
    closes17 c m F' = true := by
  induction hF with
  | refl => exact h
  | step _ ih => exact closes17_succ ih

theorem budget17Le_anti {m F F' Kmax : ℕ} (h : budget17Le m F' Kmax = true) (hF : F ≤ F') :
    budget17Le m F Kmax = true := by
  simp only [budget17Le, decide_eq_true_eq] at h ⊢
  have h1 : 16000 * (F + 1) * 100000 ^ m ≤ 16000 * (F' + 1) * 100000 ^ m :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (2124 * (F + 1) + 14180) * 154136 ^ m ≤ (2124 * (F' + 1) + 14180) * 154136 ^ m :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Soundness of `closes17 82` on a dyadic shell `[2^F, 2^(F+1))`. -/
theorem t17_window_excludes_shell {m F x : ℕ} {cs : List Circuit}
    (hc : closes17 82 m F = true) (hb : budget17Le m F (10 ^ 105) = true)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v) (lo : 2 ^ F ≤ x) (hi : x < 2 ^ (F + 1)) :
    False := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hmono := shell_budget17_mono hi len
  have hbud := budget17Le_sound hb
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbud
  have hKbud := (t17_budget p).trans hmono
  have hKr : (circuitOdds cs : ℝ) ≤ 10 ^ 105 := hKbud.trans hbud
  have hK : circuitOdds cs ≤ 10 ^ 105 := by exact_mod_cast hKr
  have test := t13_sharp_valley_test p ne hx minv hK
  have testr : (x : ℝ) < 82 * cs.length * circuitOdds cs := by exact_mod_cast test
  have hcl := closes17_sound hc
  have lo' : (2 : ℝ) ^ F ≤ x := by exact_mod_cast lo
  have hlen : (cs.length : ℝ) ≤ m := by exact_mod_cast len
  have hKnn : (0 : ℝ) ≤ circuitOdds cs := Nat.cast_nonneg _
  have h82 : 82 * (cs.length : ℝ) * (circuitOdds cs : ℝ) ≤
      82 * (m : ℝ) * (16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
        (154136 / 100000 : ℝ) ^ m) :=
    mul_le_mul (by linarith) hKbud hKnn (by positivity)
  linarith

/-- **Upgraded `1/(82 K)` ceilings:** T17 closes `81` circuits at `2^71` (T16: `80`) and `126`
circuits at `2^100` (T16: `125`) using the `1/(82 K)` window alone. -/
theorem t17_exact_82K_ceilings :
    (closes17 82 81 71 = true ∧ closes17 82 82 71 = false) ∧
    (closes17 82 126 100 = true ∧ closes17 82 127 100 = false) := by
  decide +kernel

/-- **Kernel-certified one-sided window at `2^101` (`idx = 53, j = 2`):**
Every positive form `S log 2 - K log 3` with `0 < K < 11322003431549588082278945047`
satisfies `1 ≤ 12686397495170207228883199689 * (S log 2 - K log 3)`. -/
theorem one_sided_window_101 (S K : ℕ) (hK : 0 < K)
    (hKQ : K < 11322003431549588082278945047)
    (hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    1 ≤ (12686397495170207228883199689 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  have cert : oneSidedCheck 80 90 66 3864812267597295609689840565 2438425051595107335801557824
      4693379534815017050757210536 2961192793318160248825795741 2
      12686397495170207228883199689 = true := by decide +kernel
  have h := two_log_one_sided_window cert S K hK (by norm_num; exact hKQ) hpos
  rwa [Nat.cast_ofNat] at h

/-- Reusable one-sided window bridge for `t17_budget` over any dyadic range `F ∈ [Flo, Fhi]`. -/
private theorem t17_one_sided_bridge_excludes {m Flo Fhi Qlim R x : ℕ} {cs : List Circuit}
    (hwin : ∀ S K : ℕ, 0 < K → K < Qlim →
      0 < (S : ℝ) * Real.log 2 - K * Real.log 3 →
      1 ≤ (R : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hbud : 16000 * (Fhi + 1) * 100000 ^ m + (2124 * (Fhi + 1) + 14180) * 154136 ^ m <
      Qlim * (1000 * 100000 ^ m))
    (hmR : m * R ≤ 2 ^ Flo)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hFlo : 2 ^ Flo ≤ x) (hFhi : x < 2 ^ (Fhi + 1)) : False := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hFlo
  have hbudR : 16 * ((Fhi : ℝ) + 1) + (2124 * ((Fhi : ℝ) + 1) + 14180) / 1000 *
      (154136 / 100000 : ℝ) ^ m < Qlim := by
    have hn : 16000 * ((Fhi : ℝ) + 1) * (100000 : ℝ) ^ m +
        (2124 * ((Fhi : ℝ) + 1) + 14180) * (154136 : ℝ) ^ m <
        (Qlim : ℝ) * (1000 * (100000 : ℝ) ^ m) := by exact_mod_cast hbud
    have hden : (0 : ℝ) < 1000 * (100000 : ℝ) ^ m := by positivity
    rw [div_pow]
    have hrewrite : (16 * ((Fhi : ℝ) + 1) + (2124 * ((Fhi : ℝ) + 1) + 14180) / 1000 *
        ((154136 : ℝ) ^ m / (100000 : ℝ) ^ m)) * (1000 * (100000 : ℝ) ^ m) =
        16000 * ((Fhi : ℝ) + 1) * (100000 : ℝ) ^ m +
          (2124 * ((Fhi : ℝ) + 1) + 14180) * (154136 : ℝ) ^ m := by
      field_simp; ring
    nlinarith
  have hKr : (circuitOdds cs : ℝ) < Qlim :=
    ((t17_budget p).trans (shell_budget17_mono hFhi len)).trans_lt hbudR
  have hKQ : circuitOdds cs < Qlim := by exact_mod_cast hKr
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hx minv
  have hlen : 0 < cs.length := List.length_pos_of_ne_nil ne
  have hk : 0 < circuitOdds cs := lt_of_lt_of_le hlen p.count_bounds.1
  unfold logGap at pos high
  have win := hwin (circuitSteps cs) (circuitOdds cs) hk hKQ pos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  rw [lt_div_iff₀ hxR] at high
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hRpos : (0 : ℝ) < R := by
    by_contra hcon
    have hR0 : (R : ℝ) = 0 := le_antisymm (not_lt.mp hcon) hRn
    rw [hR0] at win; linarith
  have h2 : (x : ℝ) < R * (cs.length : ℝ) := by
    have hm := mul_lt_mul_of_pos_left high hRpos
    nlinarith only [win, hm, hxR]
  have h3 : (R : ℝ) * cs.length ≤ 2 ^ Flo := by
    have hmR' : (m : ℝ) * R ≤ 2 ^ Flo := by exact_mod_cast hmR
    have hlen' : (cs.length : ℝ) ≤ m := by exact_mod_cast len
    nlinarith only [hmR', mul_le_mul_of_nonneg_right hlen' hRn]
  have lo' : (2 : ℝ) ^ Flo ≤ x := by exact_mod_cast hFlo
  linarith only [h2, h3, lo']

private theorem pade17_poly_le_two_pow {m F0 e : ℕ} (hF0_12 : 12 ≤ F0)
    (he : e ≤ F0) (hbase : m * (19 * (F0 + 2)) ^ 9 ≤ 2 ^ (F0 - e)) :
    ∀ F : ℕ, F0 ≤ F → (m : ℝ) * (19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ F := by
  intro F hF
  induction hF with
  | refl =>
    have hnat : m * (19 * (F0 + 2)) ^ 9 * 2 ^ e ≤ 2 ^ F0 := by
      calc m * (19 * (F0 + 2)) ^ 9 * 2 ^ e
          ≤ 2 ^ (F0 - e) * 2 ^ e := Nat.mul_le_mul_right _ hbase
        _ = 2 ^ (F0 - e + e) := (pow_add 2 (F0 - e) e).symm
        _ = 2 ^ F0 := by rw [Nat.sub_add_cancel he]
    exact_mod_cast hnat
  | @step F hge ih =>
    have hF12 : (12 : ℝ) ≤ F := by exact_mod_cast (hF0_12.trans hge)
    have hratio : (19 * (((F + 1 : ℕ) : ℝ) + 2)) ^ 9 ≤ 2 * (19 * ((F : ℝ) + 2)) ^ 9 := by
      have h14 : 14 * (19 * (((F + 1 : ℕ) : ℝ) + 2)) ≤ 15 * (19 * ((F : ℝ) + 2)) := by
        push_cast; linarith
      have h14_9 : (14 * (19 * (((F + 1 : ℕ) : ℝ) + 2))) ^ 9 ≤ (15 * (19 * ((F : ℝ) + 2))) ^ 9 :=
        pow_le_pow_left₀ (by positivity) h14 9
      rw [mul_pow (14 : ℝ), mul_pow (15 : ℝ)] at h14_9
      have h159 : (15 : ℝ) ^ 9 ≤ 2 * (14 : ℝ) ^ 9 := by norm_num
      have hstep : (14 : ℝ) ^ 9 * (19 * (((F + 1 : ℕ) : ℝ) + 2)) ^ 9 ≤
          (14 : ℝ) ^ 9 * (2 * (19 * ((F : ℝ) + 2)) ^ 9) := by
        calc _ ≤ (15 : ℝ) ^ 9 * (19 * ((F : ℝ) + 2)) ^ 9 := h14_9
          _ ≤ (2 * (14 : ℝ) ^ 9) * (19 * ((F : ℝ) + 2)) ^ 9 :=
              mul_le_mul_of_nonneg_right h159 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_left hstep (by positivity)
    calc (m : ℝ) * (19 * (((F + 1 : ℕ) : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ e
        ≤ (m : ℝ) * (2 * (19 * ((F : ℝ) + 2)) ^ 9) * (2 : ℝ) ^ e := by gcongr
      _ = 2 * ((m : ℝ) * (19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ e) := by ring
      _ ≤ 2 * (2 : ℝ) ^ F := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (F + 1) := by rw [pow_succ']

private theorem t17_pade_tail_excludes {m F0 q x : ℕ} {cs : List Circuit}
    (hF0_12 : 12 ≤ F0) (h154 : (154136 / 100000 : ℝ) ^ m ≤ (2 : ℝ) ^ q)
    (he : 9 * q ≤ F0) (hbase : m * (19 * (F0 + 2)) ^ 9 ≤ 2 ^ (F0 - 9 * q))
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hx : 0 < x) (hF0 : F0 ≤ Nat.log 2 x) (hx1 : x ≠ 1) : False := by
  have hK79 := unconditional_cycle_K_ge p ne hx1
  have hK2 : 2 ≤ circuitOdds cs := by omega
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hx minv
  unfold logGap at pos high
  have hpade := two_log_power_bound_nine_of_two_le (circuitSteps cs) (circuitOdds cs) hK2
  rw [abs_of_pos pos] at hpade
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hKpos : (0 : ℝ) < (circuitOdds cs : ℝ) ^ 9 := by
    have : (0 : ℝ) < circuitOdds cs := by exact_mod_cast (show 0 < circuitOdds cs by omega)
    positivity
  have hx_lt : (x : ℝ) < (cs.length : ℝ) * (circuitOdds cs : ℝ) ^ 9 := by
    have h1 : (1 : ℝ) / (circuitOdds cs : ℝ) ^ 9 < (cs.length : ℝ) / x := hpade.trans_lt high
    rw [div_lt_div_iff₀ hKpos hxR, one_mul] at h1
    exact h1
  set F : ℕ := Nat.log 2 x
  have hF_ge : F0 ≤ F := hF0
  have hx_lo : (2 : ℝ) ^ F ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  have hx_hi : x < 2 ^ (F + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hK_bud : (circuitOdds cs : ℝ) ≤ (19 * ((F : ℝ) + 2)) * (2 : ℝ) ^ q := by
    have h1 := (t17_budget p).trans (shell_budget17_mono hx_hi len)
    have hlam1 : (1 : ℝ) ≤ (154136 / 100000 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hFnn : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    have h16 : 16 * ((F : ℝ) + 1) ≤ 16 * ((F : ℝ) + 1) * (154136 / 100000 : ℝ) ^ m :=
      le_mul_of_one_le_right (by positivity) hlam1
    have hcomb : 16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 *
        (154136 / 100000 : ℝ) ^ m ≤
        (19 * ((F : ℝ) + 2)) * (154136 / 100000 : ℝ) ^ m := by
      have hcoef : 16 * ((F : ℝ) + 1) + (2124 * ((F : ℝ) + 1) + 14180) / 1000 ≤
          19 * ((F : ℝ) + 2) := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ (154136 / 100000 : ℝ) ^ m by positivity)
      linarith
    exact (h1.trans hcomb).trans (mul_le_mul_of_nonneg_left h154 (by positivity))
  have hK_nn : (0 : ℝ) ≤ circuitOdds cs := Nat.cast_nonneg _
  have hK9 : (circuitOdds cs : ℝ) ^ 9 ≤ (19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ (9 * q) := by
    calc (circuitOdds cs : ℝ) ^ 9 ≤ ((19 * ((F : ℝ) + 2)) * (2 : ℝ) ^ q) ^ 9 :=
          pow_le_pow_left₀ hK_nn hK_bud 9
      _ = (19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ (9 * q) := by rw [mul_pow, ← pow_mul, mul_comm q 9]
  have hlenR : (cs.length : ℝ) ≤ m := by exact_mod_cast len
  have hchain : (x : ℝ) < (m : ℝ) * (19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ (9 * q) := by
    calc (x : ℝ) < (cs.length : ℝ) * (circuitOdds cs : ℝ) ^ 9 := hx_lt
      _ ≤ (m : ℝ) * ((19 * ((F : ℝ) + 2)) ^ 9 * (2 : ℝ) ^ (9 * q)) :=
          mul_le_mul hlenR hK9 (by positivity) (by positivity)
      _ = _ := by ring
  have htail := pade17_poly_le_two_pow hF0_12 he hbase F hF_ge
  linarith only [hx_lo, hchain, htail]

private theorem pow_154136_le_87 : (154136 / 100000 : ℝ) ^ 87 ≤ (2 : ℝ) ^ 55 := by
  have h8 : (154136 / 100000 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h7 : (154136 / 100000 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 5 := by norm_num
  calc (154136 / 100000 : ℝ) ^ 87 = ((154136 / 100000 : ℝ) ^ 8) ^ 10 * (154136 / 100000 : ℝ) ^ 7 := by
        rw [← pow_mul, ← pow_add]
    _ ≤ ((2 : ℝ) ^ 5) ^ 10 * (2 : ℝ) ^ 5 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h8 10) h7 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ 55 := by norm_num

private theorem pow_154136_le_136 : (154136 / 100000 : ℝ) ^ 136 ≤ (2 : ℝ) ^ 85 := by
  have h8 : (154136 / 100000 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 5 := by norm_num
  calc (154136 / 100000 : ℝ) ^ 136 = ((154136 / 100000 : ℝ) ^ 8) ^ 17 := by rw [← pow_mul]
    _ ≤ ((2 : ℝ) ^ 5) ^ 17 := pow_le_pow_left₀ (by positivity) h8 17
    _ = (2 : ℝ) ^ 85 := by norm_num

/-- **Pillar 1a Flagship — Unbounded Full-Floor Upgrade at `2^71` (`86 → 87` Circuits, ALL Heights to `∞`!):**
No nontrivial positive Collatz cycle with at most `87` circuits has its least valley `x ≥ 2^71`
(unconditionally across ALL `x ≥ 2^71`, requiring NO upper height cap!).
- Bridge `[2^71, 2^75)`: `one_sided_window_71` + `t17_budget`;
- Window `[2^75, 2^700)`: `closes17 82 87 75` + `closes17_mono` + `budget17Le 87 700 (10^105)`;
- Tail `[2^700, ∞)`: all-height Padé `two_log_power_bound_nine_of_two_le` + `t17_budget`. -/
theorem t17_one_sided_floor_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 87) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) : False := by
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ 71 := by positivity
    omega
  set F : ℕ := Nat.log 2 x
  have hF_lo : 2 ^ F ≤ x := Nat.pow_log_le_self 2 hx0
  have hF_hi : x < 2 ^ (F + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hF_ge71 : 71 ≤ F := Nat.le_log_of_pow_le (by decide) lo
  by_cases h75 : F < 75
  · have hlt75 : x < 2 ^ (74 + 1) := lt_of_lt_of_le hF_hi (Nat.pow_le_pow_right (by decide) (by omega))
    have hbud : 16000 * (74 + 1) * 100000 ^ 87 + (2124 * (74 + 1) + 14180) * 154136 ^ 87 <
        4640282259296926456 * (1000 * 100000 ^ 87) := by decide +kernel
    exact t17_one_sided_bridge_excludes one_sided_window_71 hbud (by norm_num) p ne len minv lo hlt75
  · by_cases h700 : F < 700
    · have hc : closes17 82 87 75 = true := by decide +kernel
      have hb : budget17Le 87 700 (10 ^ 105) = true := by decide +kernel
      exact t17_window_excludes_shell (closes17_mono hc (by omega)) (budget17Le_anti hb (by omega))
        p ne len minv hF_lo hF_hi
    · have hbase : 87 * (19 * (700 + 2)) ^ 9 ≤ 2 ^ (700 - 9 * 55) := by norm_num
      have hx1 : x ≠ 1 := by
        have : 2 ≤ 2 ^ 71 := by norm_num
        omega
      exact t17_pade_tail_excludes (by decide) pow_154136_le_87 (by decide) hbase p ne len minv
        (Nat.pos_of_ne_zero hx0) (by omega) hx1

/-- **Pillar 1a Flagship — Unbounded Full-Floor Upgrade at `2^100` (`135 → 136` Circuits, ALL Heights to `∞`!):**
No nontrivial positive Collatz cycle with at most `136` circuits has its least valley `x ≥ 2^100`
(unconditionally across ALL `x ≥ 2^100`, requiring NO upper height cap!).
- Shell `[2^100, 2^101)`: `one_sided_window_100` + `t17_budget`;
- Bridge `[2^101, 2^107)`: `one_sided_window_101` (`idx = 53, j = 2`) + `t17_budget`;
- Window `[2^107, 2^1000)`: `closes17 82 136 107` + `closes17_mono` + `budget17Le 136 1000 (10^105)`;
- Tail `[2^1000, ∞)`: all-height Padé `two_log_power_bound_nine_of_two_le` + `t17_budget`. -/
theorem t17_one_sided_floor_100 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 136) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 100 ≤ x) : False := by
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ 100 := by positivity
    omega
  set F : ℕ := Nat.log 2 x
  have hF_lo : 2 ^ F ≤ x := Nat.pow_log_le_self 2 hx0
  have hF_hi : x < 2 ^ (F + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hF_ge100 : 100 ≤ F := Nat.le_log_of_pow_le (by decide) lo
  by_cases h101 : F < 101
  · have hlt101 : x < 2 ^ (100 + 1) := lt_of_lt_of_le hF_hi (Nat.pow_le_pow_right (by decide) (by omega))
    have hbud : 16000 * (100 + 1) * 100000 ^ 136 + (2124 * (100 + 1) + 14180) * 154136 ^ 136 <
        8360810638231427833453149306 * (1000 * 100000 ^ 136) := by decide +kernel
    exact t17_one_sided_bridge_excludes one_sided_window_100 hbud (by norm_num) p ne len minv lo hlt101
  · by_cases h107 : F < 107
    · have hlo101 : 2 ^ 101 ≤ x := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hF_lo
      have hlt107 : x < 2 ^ (106 + 1) := lt_of_lt_of_le hF_hi (Nat.pow_le_pow_right (by decide) (by omega))
      have hbud : 16000 * (106 + 1) * 100000 ^ 136 + (2124 * (106 + 1) + 14180) * 154136 ^ 136 <
          11322003431549588082278945047 * (1000 * 100000 ^ 136) := by decide +kernel
      exact t17_one_sided_bridge_excludes one_sided_window_101 hbud (by norm_num) p ne len minv hlo101 hlt107
    · by_cases h1000 : F < 1000
      · have hc : closes17 82 136 107 = true := by decide +kernel
        have hb : budget17Le 136 1000 (10 ^ 105) = true := by decide +kernel
        exact t17_window_excludes_shell (closes17_mono hc (by omega)) (budget17Le_anti hb (by omega))
          p ne len minv hF_lo hF_hi
      · have hbase : 136 * (19 * (1000 + 2)) ^ 9 ≤ 2 ^ (1000 - 9 * 85) := by norm_num
        have hx1 : x ≠ 1 := by
          have : 2 ≤ 2 ^ 100 := by norm_num
          omega
        exact t17_pade_tail_excludes (by decide) pow_154136_le_136 (by decide) hbase p ne len minv
          (Nat.pos_of_ne_zero hx0) (by omega) hx1

end Pillar1a

/-! ## Section 2: Pillar 1b — Exact 3-Circuit Overlapping Game & 2-Step Composed Shift (T16 §5.3) -/

section Pillar1b

/-- T17's amortized pair factor `1.54136² = 2.3757906496` strictly tightens T16's `1.5414²`. -/
theorem t17_pair_factor_strictly_tighter :
    (154136 / 100000 : ℝ) ^ 2 < (15414 / 10000 : ℝ) ^ 2 ∧
    delta * (delta - (delta - 1) / (34 / 5)) ≤ (154136 / 100000 : ℝ) ^ 2 := by
  obtain ⟨lo, hi⟩ := delta_enclosure_seven
  have h2 : delta ^ 2 ≤ (15849626 / 10000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hi.le 2
  have e : delta * (delta - (delta - 1) / (34 / 5)) = delta ^ 2 * (29 / 34) + delta * (5 / 34) := by
    ring
  constructor
  · norm_num
  · rw [e]; norm_num at h2 ⊢; linarith

/-- **Exact 3-Circuit Overlapping Game Sharpness (T16 §5.3):**
Even when ALL THREE consecutive edge-cost equations `(h₀ → h₁ → h₂ → h₃)` and ALL THREE pairwise
moving-shift windows `((c₀, c₁), (c₁, c₂), (c₂, c₃))` are enforced simultaneously, from every
height `h₀ ≥ 416.6` the period-2 alternating sequence `(0, c₁, 0, c₃)` satisfies every constraint
while growing by `D₁₇ (D₁₇ - ε₁₇ / L)` across both `(h₀ → h₂)` AND `(h₁ → h₃)`.
Hence no 3-circuit potential on the pairwise moving-shift constraints alone can beat `√(D (D - ε/L))`. -/
theorem three_circuit_overlap_game_tight {h0 : ℝ} (hh0 : 2083 / 5 ≤ h0) :
    ∃ h1 c1 h2 h3 c3 : ℝ,
      0 ≤ c1 ∧ 0 ≤ c3 ∧
      h1 + 5849624 / 10000000 * 0 + (1 - 1) ≤ 15849626 / 10000000 * h0 ∧
      h2 + 5849624 / 10000000 * c1 + (1 - 1) ≤ 15849626 / 10000000 * h1 ∧
      h3 + 5849624 / 10000000 * 0 + (1 - 1) ≤ 15849626 / 10000000 * h2 ∧
      h0 ≤ 2083 / 5 + 34 / 5 * max 0 c1 ∧
      h1 ≤ 2083 / 5 + 34 / 5 * max c1 0 ∧
      h2 ≤ 2083 / 5 + 34 / 5 * max 0 c3 ∧
      15849626 / 10000000 * (15849626 / 10000000 - 5849624 / 10000000 / (34 / 5)) * h0 ≤ h2 ∧
      15849626 / 10000000 * (15849626 / 10000000 - 5849624 / 10000000 / (34 / 5)) * h1 ≤ h3 := by
  set D : ℝ := 15849626 / 10000000
  set E : ℝ := 5849624 / 10000000
  set A : ℝ := 2083 / 5
  set L : ℝ := 34 / 5
  set h1 : ℝ := D * h0
  set c1 : ℝ := (h1 - A) / L
  set h2 : ℝ := D * h1 - E * c1
  set h3 : ℝ := D * h2
  set c3 : ℝ := (h3 - A) / L
  have hh0' : (2083 / 5 : ℝ) ≤ h0 := hh0
  have hc1 : 0 ≤ c1 := by simp only [c1, h1, D, A, L]; linarith
  have hc3 : 0 ≤ c3 := by simp only [c3, h3, h2, c1, h1, D, E, A, L]; linarith
  refine ⟨h1, c1, h2, h3, c3, hc1, hc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h1, D]; linarith
  · simp only [h2, D, E]; linarith
  · simp only [h3, D]; linarith
  · rw [max_eq_right hc1]; simp only [c1, h1, D, A, L]; linarith
  · rw [max_eq_left hc1]; simp only [c1, h1, D, A, L]; linarith
  · rw [max_eq_right hc3]; simp only [c3, h3, h2, c1, h1, D, E, A, L]; linarith
  · simp only [h2, c1, h1, D, E, A, L]; linarith
  · simp only [h3, h2, c1, h1, D, E, A, L]; linarith

/-- **Exact 2-Circuit Composed S-Unit Identity:**
Eliminating the middle valley `y` across three consecutive fitting circuits `a : x → y`,
`b : y → z`, `c : z → w` produces the composed 2-step S-unit equation
`3^{k₁ + k₂} d₁ + (3^{k₂} (2^{l₁} - 1) + 2^{l₁ + k₂} (2^{l₂} - 1)) = 2^{l₁ + k₂ + l₂ + k₃} d₃`. -/
theorem two_circuit_composed_sunit_identity {x y z w : ℕ} {a b c : Circuit}
    (fa : a.Fits x y) (fb : b.Fits y z) (fc : c.Fits z w) :
    ∃ d1 d3 : ℕ, 0 < d1 ∧ 0 < d3 ∧
      x + 1 = 2 ^ a.rise * d1 ∧ z + 1 = 2 ^ c.rise * d3 ∧
      3 ^ (a.rise + b.rise) * d1 +
        (3 ^ b.rise * (2 ^ a.fall - 1) + 2 ^ (a.fall + b.rise) * (2 ^ b.fall - 1)) =
        2 ^ (a.fall + b.rise + b.fall + c.rise) * d3 := by
  obtain ⟨d1, -, hla, hx, hy, -⟩ := fa
  obtain ⟨d2, -, hlb, hy', hz, -⟩ := fb
  obtain ⟨d3, -, -, hz', -, -⟩ := fc
  have hd1 : 0 < d1 := Nat.pos_of_ne_zero (fun h => by simp [h] at hx)
  have hd3 : 0 < d3 := Nat.pos_of_ne_zero (fun h => by simp [h] at hz')
  have h1a : 1 ≤ 2 ^ a.fall := Nat.one_le_two_pow
  have h1b : 1 ≤ 2 ^ b.fall := Nat.one_le_two_pow
  have hstep1 : 3 ^ a.rise * d1 + (2 ^ a.fall - 1) = 2 ^ (a.fall + b.rise) * d2 := by
    have hmul : 2 ^ a.fall * (y + 1) = 2 ^ a.fall * y + 2 ^ a.fall := by ring
    have heq : 3 ^ a.rise * d1 + (2 ^ a.fall - 1) = 2 ^ a.fall * (y + 1) := by omega
    rw [heq, hy', pow_add, Nat.mul_assoc]
  have hstep2 : 3 ^ b.rise * d2 + (2 ^ b.fall - 1) = 2 ^ (b.fall + c.rise) * d3 := by
    have hmul : 2 ^ b.fall * (z + 1) = 2 ^ b.fall * z + 2 ^ b.fall := by ring
    have heq : 3 ^ b.rise * d2 + (2 ^ b.fall - 1) = 2 ^ b.fall * (z + 1) := by omega
    rw [heq, hz', pow_add, Nat.mul_assoc]
  refine ⟨d1, d3, hd1, hd3, hx, hz', ?_⟩
  calc 3 ^ (a.rise + b.rise) * d1 +
        (3 ^ b.rise * (2 ^ a.fall - 1) + 2 ^ (a.fall + b.rise) * (2 ^ b.fall - 1))
      = 3 ^ b.rise * (3 ^ a.rise * d1 + (2 ^ a.fall - 1)) +
          2 ^ (a.fall + b.rise) * (2 ^ b.fall - 1) := by rw [pow_add]; ring
    _ = 3 ^ b.rise * (2 ^ (a.fall + b.rise) * d2) +
          2 ^ (a.fall + b.rise) * (2 ^ b.fall - 1) := by rw [hstep1]
    _ = 2 ^ (a.fall + b.rise) * (3 ^ b.rise * d2 + (2 ^ b.fall - 1)) := by ring
    _ = 2 ^ (a.fall + b.rise) * (2 ^ (b.fall + c.rise) * d3) := by rw [hstep2]
    _ = 2 ^ (a.fall + b.rise + b.fall + c.rise) * d3 := by
          rw [← Nat.mul_assoc, ← pow_add, show a.fall + b.rise + (b.fall + c.rise) =
            a.fall + b.rise + b.fall + c.rise by omega]

/-- **Why Applying `μ = 6.8` to the Composed 2-Step Shift Is Asymptotically Vacuous:**
In `two_circuit_composed_sunit_identity`, the composed shift contains `3^{k₂} (2^{l₁} - 1) ≥ 3^{k₂}`
while the leading term is `3^{k₁ + k₂} d₁`. Along an extremal trajectory (`k₂ ≈ δ h₀`, `k₁ ≈ h₀`),
`log₂(3^{k₁ + k₂}) / log₂(3^{k₂}) ≈ (1 + δ) / δ < 2 < 6.8`, so ANY moving-shift exponent `μ ≥ 2`
holds automatically without forcing `cof(a)` or `cof(c)` to be large. -/
theorem two_step_composed_shift_vacuous :
    (1 + delta) / delta < 2 ∧ (2 : ℝ) < 34 / 5 := by
  obtain ⟨lo, _⟩ := delta_enclosure_seven
  constructor
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · norm_num

end Pillar1b

/-! ## Section 3: Pillar 2 — Complete `r = 6` Closure (`47/64` Including `++++++`) & All-`r` `q = 3, 4` Adjacent Exclusions -/

section Pillar2

private theorem lg_lt_of_pow_lt17 {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2 : ℝ) ^ p) : lg a < (p : ℝ) / q := by
  have h1 := lg_lt_lg (pow_pos ha q) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀ hqr).mpr (by linarith)

private theorem lg_gt_of_pow_gt17 {a : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p < a ^ q) : (p : ℝ) / q < lg a := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀ hqr).mpr (by linarith)

private theorem lg_three_gt17 : (3 / 2 : ℝ) < lg 3 := by
  simpa using lg_gt_of_pow_gt17 (a := 3) (p := 3) (q := 2) (by decide) (by norm_num)

private theorem lg_three_halves_lt17 : lg (3 / 2 : ℝ) < 3 / 5 := by
  simpa using lg_lt_of_pow_lt17 (a := 3 / 2) (p := 3) (q := 5) (by norm_num) (by decide) (by norm_num)

/-- Tighter rational upper bound `lg (3 / 2) < 10 / 17` (via `3^17 = 129140163 < 134217728 = 2^27`),
which breaks the `(5/3) * (3/5) = 1` resonance for `r = 6` all-positive `(+,+,+,+,+,+)`. -/
theorem lg_three_halves_lt_ten_seventeenths : lg (3 / 2 : ℝ) < 10 / 17 := by
  simpa using lg_lt_of_pow_lt17 (a := 3 / 2) (p := 10) (q := 17) (by norm_num) (by decide) (by norm_num)

private theorem lg_four_thirds_lt17 : lg (4 / 3 : ℝ) < 5 / 12 := by
  simpa using lg_lt_of_pow_lt17 (a := 4 / 3) (p := 5) (q := 12) (by norm_num) (by decide) (by norm_num)

private theorem lg_two_pow17 (n : ℕ) : lg ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [lg_pow, lg_two, mul_one]

private theorem lg_four_pow17 (n : ℕ) : lg ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, lg_two_pow17]; push_cast; ring

private theorem lt_of_two_pow_lt17 {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k < X) : (k : ℝ) < lg X := by
  have h1 := lg_lt_lg (by positivity) h; rwa [lg_two_pow17] at h1

private theorem lt_of_three_pow_lt17 {b : ℕ} {X : ℝ} (h : (3 : ℝ) ^ b < X) :
    (b : ℝ) < (2 / 3 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow] at h1
  have hmul : (b : ℝ) * (3 / 2 : ℝ) ≤ (b : ℝ) * lg 3 :=
    mul_le_mul_of_nonneg_left lg_three_gt17.le (Nat.cast_nonneg b)
  linarith only [h1, hmul]

private theorem lt_of_four_pow_lt17 {a : ℕ} {X : ℝ} (h : (4 : ℝ) ^ a < X) :
    (a : ℝ) < (1 / 2 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h; rw [lg_four_pow17] at h1; linarith

private theorem lg_three_halves_pow_le17 {α : ℝ} (hα : lg (3 / 2 : ℝ) ≤ α) (k : ℕ) :
    lg ((3 / 2 : ℝ) ^ k) ≤ α * k := by
  rw [lg_pow]
  have hmul : (k : ℝ) * lg (3 / 2 : ℝ) ≤ (k : ℝ) * α :=
    mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg k)
  linarith only [hmul]

private theorem lg_four_thirds_pow_le17 (n : ℕ) : lg ((4 / 3 : ℝ) ^ n) ≤ (5 / 12 : ℝ) * n := by
  rw [lg_pow]
  have hmul : (n : ℝ) * lg (4 / 3 : ℝ) ≤ (n : ℝ) * (5 / 12 : ℝ) :=
    mul_le_mul_of_nonneg_left lg_four_thirds_lt17.le (Nat.cast_nonneg n)
  linarith only [hmul]

private theorem cutDen_pos_real17 {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    (0 : ℝ) < (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have : 0 < cutDen w := by unfold cutDen; omega
  exact_mod_cast this

private theorem three_pow_lt_cycleU_mul_cutDen17 {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) :
    (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have hDpos := cutDen_pos_real17 p ne
  have h32 : (3 : ℝ) ^ circuitOdds w < (2 : ℝ) ^ circuitSteps w := by exact_mod_cast hlt
  have h2U : (2 : ℝ) ^ circuitSteps w = cycleU w * (cutDen w : ℝ) := by
    rw [cycleU, div_mul_cancel₀ _ hDpos.ne']
  linarith only [h32, h2U]

/-- Parameterized universal hybrid Mode A / Mode B+ split cut (works for BOTH `α = 3/5` and
`α = 10/17` via Wave 16C's public `methodA_pos_defect_bound` and `neg_aware_methodB_defect_bound`). -/
private theorem segWord_split_cut_param {α : ℝ} (hα : lg (3 / 2 : ℝ) ≤ α)
    {x n₀ : ℕ} {c₀ : Circuit} {A B : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (((n₀, c₀) :: A) ++ B)) x) (hx : x ≠ 1)
    (h0 : 0 < defectZ [c₀]) (hA : ∀ q ∈ A, 0 < defectZ [q.2]) :
    let w := segWord (((n₀, c₀) :: A) ++ B)
    let L := lg (cycleU w)
    ((n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∨
     (n₀ : ℝ) < (1 / 2 : ℝ) * (2 + L + α * (segPosOdds B : ℝ))) ∧
    ((c₀.rise : ℝ) < ((A.length : ℝ) + 4) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L ∨
     (c₀.rise : ℝ) < 4 + L + α * (segPosOdds B : ℝ)) := by
  let w := segWord (((n₀, c₀) :: A) ++ B)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change ((n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∨
    (n₀ : ℝ) < (1 / 2 : ℝ) * (2 + L + α * (segPosOdds B : ℝ))) ∧
    ((c₀.rise : ℝ) < ((A.length : ℝ) + 4) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L ∨
    (c₀.rise : ℝ) < 4 + L + α * (segPosOdds B : ℝ))
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hvB : ∀ q ∈ B, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := fun q hq => hv q (by simp [hq])
  have hDpos := cutDen_pos_real17 p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen17 p ne
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let prefA := c₀ :: segWord A
  let suf := prefA ++ segWord B
  have hw_eq : w = ones n₀ ++ suf := by
    simp [w, suf, prefA, segWord_append, segWord_cons, List.append_assoc]
  have hsuf_cons : suf = c₀ :: (segWord A ++ segWord B) := rfl
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise
    (by rwa [← hsuf_cons, ← hw_eq] : CircuitPath x (ones n₀ ++ (c₀ :: (segWord A ++ segWord B))) x) hx
  rw [← hsuf_cons, ← hw_eq] at h2D hrise
  have hdefA := methodA_pos_defect_bound h0 hA
  have hdefB := neg_aware_methodB_defect_bound hvB
  have hK_eq : circuitOdds w = n₀ + (circuitOdds prefA + circuitOdds (segWord B)) := by
    rw [hw_eq, odds_append, odds_ones, odds_append]
  have hS_eq : circuitSteps w = 2 * n₀ + (circuitSteps prefA + circuitSteps (segWord B)) := by
    rw [hw_eq, steps_append, steps_ones, steps_append]
  set QA : ℝ := (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * U
  set QB : ℝ := 3 * U * (3 / 2 : ℝ) ^ segPosOdds B
  have hQA_gt : 2 < QA := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (A.length + 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ A.length + 2)
    have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ segTriv A := one_le_pow₀ (by norm_num)
    have h41 : (4 : ℝ) ≤ (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A := by nlinarith only [h4, h1]
    nlinarith only [h41, hU1]
  have hTA : (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ)) < QA * (cutDen w : ℝ) := by
    calc _ < (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) *
            ((2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdefA (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds w := by
          rw [hK_eq, pow_add, pow_add]; ring
      _ < (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (U * (cutDen w : ℝ)) :=
          mul_lt_mul_of_pos_left h3U (by positivity)
      _ = QA * (cutDen w : ℝ) := by simp only [QA]; ring
  have hTB : (4 : ℝ) ^ n₀ * ((2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ)) ≤ QB * (cutDen w : ℝ) := by
    have h4eq : (4 : ℝ) ^ n₀ = (2 : ℝ) ^ (2 * n₀) := by rw [pow_mul]; norm_num
    calc _ ≤ (4 : ℝ) ^ n₀ * ((2 : ℝ) ^ circuitSteps prefA *
            (3 * (2 : ℝ) ^ circuitSteps (segWord B) * (3 / 2 : ℝ) ^ segPosOdds B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdefB (by positivity)) (by positivity)
      _ = 3 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ segPosOdds B := by
          rw [hS_eq, pow_add, pow_add, h4eq]; ring
      _ = QB * (cutDen w : ℝ) := by rw [h2S_U]; simp only [QB]; ring
  have hsuf_eq : (defectZ suf : ℝ) =
      (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ) +
        (2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ) := by
    exact_mod_cast defectZ_append prefA (segWord B)
  constructor
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have hA_div : (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ) < (QA / (3 : ℝ) ^ n₀) * (cutDen w : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; linarith only [hTA]
    have hB_div : (2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ) ≤ (QB / (4 : ℝ) ^ n₀) * (cutDen w : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith only [hTB]
    have hsum : 2 < QA / (3 : ℝ) ^ n₀ + QB / (4 : ℝ) ^ n₀ := by
      have hcomb : 2 * (cutDen w : ℝ) < (QA / (3 : ℝ) ^ n₀ + QB / (4 : ℝ) ^ n₀) * (cutDen w : ℝ) := by
        linarith only [h2Dr, hsuf_eq, hA_div, hB_div]
      exact lt_of_mul_lt_mul_right hcomb hDpos.le
    have hsplit : 1 < QA / (3 : ℝ) ^ n₀ ∨ 1 < QB / (4 : ℝ) ^ n₀ := by
      by_contra h; push Not at h; linarith only [h, hsum]
    rcases hsplit with ha | hb
    · left
      have h3lt : (3 : ℝ) ^ n₀ < QA := (one_lt_div (by positivity)).mp ha
      have h := lt_of_three_pow_lt17 h3lt
      simp only [QA] at h
      rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
        lg_two_pow17] at h
      have h43 := lg_four_thirds_pow_le17 (segTriv A)
      push_cast at h; linarith only [h, h43]
    · right
      have h4lt : (4 : ℝ) ^ n₀ < 4 * U * (3 / 2 : ℝ) ^ segPosOdds B := by
        have h' : (4 : ℝ) ^ n₀ < QB := (one_lt_div (by positivity)).mp hb
        have hp : (0 : ℝ) < U * (3 / 2 : ℝ) ^ segPosOdds B := by positivity
        simp only [QB] at h'; linarith only [h', hp]
      have h := lt_of_four_pow_lt17 h4lt
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow17] at h
      have h32 := lg_three_halves_pow_le17 hα (segPosOdds B)
      norm_num at h; linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h34 : (3 : ℝ) ^ n₀ ≤ (4 : ℝ) ^ n₀ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₀
    have hTB_3 : (3 : ℝ) ^ n₀ * ((2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ)) ≤ QB * (cutDen w : ℝ) := by
      by_cases hdn : 0 ≤ (defectZ (segWord B) : ℝ)
      · exact (mul_le_mul_of_nonneg_right h34 (by positivity)).trans hTB
      · have hle0 : (3 : ℝ) ^ n₀ * ((2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hdn))
        exact hle0.trans (by positivity)
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) < (cutDen w : ℝ) * (QA + QB) := by
      have hm : (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) =
          (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ)) +
            (3 : ℝ) ^ n₀ * ((2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ)) := by
        rw [hsuf_eq]; ring
      linarith only [hrr, hm, hTA, hTB_3]
    have h2 : (2 : ℝ) ^ c₀.rise < 2 + QA + QB := by
      have := lt_of_mul_lt_mul_left h1 hDpos.le; linarith only [this]
    rcases le_or_gt QA QB with hAB | hBA
    · right
      have h2k : (2 : ℝ) ^ c₀.rise < 16 * U * (3 / 2 : ℝ) ^ segPosOdds B := by
        have hp : (0 : ℝ) < U * (3 / 2 : ℝ) ^ segPosOdds B := by positivity
        have hlt : (2 : ℝ) ^ c₀.rise < 3 * QB := by linarith only [h2, hQA_gt, hAB]
        simp only [QB] at hlt; linarith only [hlt, hp]
      have h := lt_of_two_pow_lt17 h2k
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, lg_two_pow17] at h
      have h32 := lg_three_halves_pow_le17 hα (segPosOdds B)
      norm_num at h; linarith only [h, h32]
    · left
      have h2k : (2 : ℝ) ^ c₀.rise < (2 : ℝ) ^ (A.length + 4) * (4 / 3 : ℝ) ^ segTriv A * U := by
        have hlt : (2 : ℝ) ^ c₀.rise < 4 * QA := by linarith only [h2, hQA_gt, hBA]
        have heq : 4 * QA = (2 : ℝ) ^ (A.length + 4) * (4 / 3 : ℝ) ^ segTriv A * U := by
          simp only [QA, show A.length + 4 = (A.length + 2) + 2 by omega, pow_add]; ring
        linarith only [hlt, heq]
      have h := lt_of_two_pow_lt17 h2k
      rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
        lg_two_pow17] at h
      have h43 := lg_four_thirds_pow_le17 (segTriv A)
      push_cast at h; linarith only [h, h43]

/-- All-positive prefix with non-positive tail cut (`B` drops out completely!). -/
private theorem segWord_all_pos_prefix_cut17 {x n₀ : ℕ} {c₀ : Circuit} {A B : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (((n₀, c₀) :: A) ++ B)) x) (hx : x ≠ 1)
    (h0 : 0 < defectZ [c₀]) (hA : ∀ q ∈ A, 0 < defectZ [q.2])
    (hB : ∀ q ∈ B, defectZ [q.2] ≤ 0) :
    let w := segWord (((n₀, c₀) :: A) ++ B)
    let L := lg (cycleU w)
    (n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∧
    (c₀.rise : ℝ) < ((A.length : ℝ) + 3) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L := by
  let w := segWord (((n₀, c₀) :: A) ++ B)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change (n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∧
    (c₀.rise : ℝ) < ((A.length : ℝ) + 3) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  have hDpos := cutDen_pos_real17 p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen17 p ne
  let prefA := c₀ :: segWord A
  let suf := prefA ++ segWord B
  have hw_eq : w = ones n₀ ++ suf := by
    simp [w, suf, prefA, segWord_append, segWord_cons, List.append_assoc]
  have hsuf_cons : suf = c₀ :: (segWord A ++ segWord B) := rfl
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise
    (by rwa [← hsuf_cons, ← hw_eq] : CircuitPath x (ones n₀ ++ (c₀ :: (segWord A ++ segWord B))) x) hx
  rw [← hsuf_cons, ← hw_eq] at h2D hrise
  have hdefA := methodA_pos_defect_bound h0 hA
  have hBnp : (defectZ (segWord B) : ℝ) ≤ 0 := by exact_mod_cast defectZ_segWord_nonpos B hB
  have hK_eq : circuitOdds w = n₀ + (circuitOdds prefA + circuitOdds (segWord B)) := by
    rw [hw_eq, odds_append, odds_ones, odds_append]
  set QA : ℝ := (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * U
  have hQA_gt : 2 < QA := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (A.length + 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ A.length + 2)
    have h1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ segTriv A := one_le_pow₀ (by norm_num)
    have h41 : (4 : ℝ) ≤ (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A := by nlinarith only [h4, h1]
    nlinarith only [h41, hU1]
  have h3suf : (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) < QA * (cutDen w : ℝ) := by
    have hsuf_eq : (defectZ suf : ℝ) =
        (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ) +
          (2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ) := by
      exact_mod_cast defectZ_append prefA (segWord B)
    have hdrop : (2 : ℝ) ^ circuitSteps prefA * (defectZ (segWord B) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hBnp
    calc (3 : ℝ) ^ n₀ * (defectZ suf : ℝ)
        ≤ (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsuf_eq, hdrop]) (by positivity)
      _ < (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) *
            ((2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdefA (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds w := by
          rw [hK_eq, pow_add, pow_add]; ring
      _ < (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (U * (cutDen w : ℝ)) :=
          mul_lt_mul_of_pos_left h3U (by positivity)
      _ = QA * (cutDen w : ℝ) := by simp only [QA]; ring
  constructor
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have h3lt : (3 : ℝ) ^ n₀ < QA := by
      have h1 : (3 : ℝ) ^ n₀ * (cutDen w : ℝ) < QA * (cutDen w : ℝ) := by
        have hle : (3 : ℝ) ^ n₀ * (2 * (cutDen w : ℝ)) ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) :=
          mul_le_mul_of_nonneg_left h2Dr (by positivity)
        have hp : (0 : ℝ) < (3 : ℝ) ^ n₀ * (cutDen w : ℝ) := by positivity
        linarith only [hle, h3suf, hp]
      exact lt_of_mul_lt_mul_right h1 hDpos.le
    have h := lt_of_three_pow_lt17 h3lt
    simp only [QA] at h
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
      lg_two_pow17] at h
    have h43 := lg_four_thirds_pow_le17 (segTriv A)
    push_cast at h; linarith only [h, h43]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h2lt : (2 : ℝ) ^ c₀.rise < (2 : ℝ) ^ (A.length + 3) * (4 / 3 : ℝ) ^ segTriv A * U := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) < (cutDen w : ℝ) * QA := by linarith only [hrr, h3suf]
      have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
      have heq : 2 * QA = (2 : ℝ) ^ (A.length + 3) * (4 / 3 : ℝ) ^ segTriv A * U := by
        simp only [QA, show A.length + 3 = (A.length + 2) + 1 by omega, pow_add]; ring
      linarith only [h2, hQA_gt, heq]
    have h := lt_of_two_pow_lt17 h2lt
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
      lg_two_pow17] at h
    have h43 := lg_four_thirds_pow_le17 (segTriv A)
    push_cast at h; linarith only [h, h43]

/-- Negative-start Mode B+ cut (`c₀ ≤ 0`, arbitrary tail `B`). -/
private theorem segWord_neg_start_cut17 {x n₀ : ℕ} {c₀ : Circuit} {B : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ((n₀, c₀) :: B)) x) (hx : x ≠ 1) (h0 : defectZ [c₀] ≤ 0) :
    let w := segWord ((n₀, c₀) :: B)
    let L := lg (cycleU w)
    (n₀ : ℝ) < (1 / 2 : ℝ) * (1 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ)) ∧
    (c₀.rise : ℝ) < 3 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ) := by
  let w := segWord ((n₀, c₀) :: B)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change (n₀ : ℝ) < (1 / 2 : ℝ) * (1 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ)) ∧
    (c₀.rise : ℝ) < 3 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ)
  have ne : w ≠ [] := by simp [w, segWord_cons]
  have hv := segWord_valid_of_path p
  have hvB : ∀ q ∈ B, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := fun q hq => hv q (by simp [hq])
  have hDpos := cutDen_pos_real17 p ne
  have hU1 := cycleU_gt_one p ne
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let suf := c₀ :: segWord B
  have hw_eq : w = ones n₀ ++ suf := by simp [w, suf, segWord_cons]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise
    (by rwa [← hw_eq] : CircuitPath x (ones n₀ ++ suf) x) hx
  rw [← hw_eq] at h2D hrise
  have hdefB := neg_aware_methodB_defect_bound hvB
  have hS_eq : circuitSteps w = 2 * n₀ + ((c₀.rise + c₀.fall) + circuitSteps (segWord B)) := by
    rw [hw_eq, steps_append, steps_ones, show suf = [c₀] ++ segWord B from rfl, steps_append,
      show circuitSteps [c₀] = c₀.rise + c₀.fall by simp [circuitSteps]]
  have h4suf : (4 : ℝ) ^ n₀ * (defectZ suf : ℝ) ≤ 3 * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ segPosOdds B := by
    have hsuf_eq : (defectZ suf : ℝ) =
        (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ [c₀] : ℝ) +
          (2 : ℝ) ^ (c₀.rise + c₀.fall) * (defectZ (segWord B) : ℝ) := by
      have h := defectZ_append [c₀] (segWord B)
      rw [show circuitSteps [c₀] = c₀.rise + c₀.fall by simp [circuitSteps]] at h
      exact_mod_cast h
    have h0r : (defectZ [c₀] : ℝ) ≤ 0 := by exact_mod_cast h0
    have hdrop : (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ [c₀] : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0r
    have h4eq : (4 : ℝ) ^ n₀ = (2 : ℝ) ^ (2 * n₀) := by rw [pow_mul]; norm_num
    calc (4 : ℝ) ^ n₀ * (defectZ suf : ℝ)
        ≤ (4 : ℝ) ^ n₀ * ((2 : ℝ) ^ (c₀.rise + c₀.fall) * (defectZ (segWord B) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsuf_eq, hdrop]) (by positivity)
      _ ≤ (4 : ℝ) ^ n₀ * ((2 : ℝ) ^ (c₀.rise + c₀.fall) *
            (3 * (2 : ℝ) ^ circuitSteps (segWord B) * (3 / 2 : ℝ) ^ segPosOdds B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdefB (by positivity)) (by positivity)
      _ = 3 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ segPosOdds B := by
          rw [hS_eq, pow_add, pow_add, h4eq]; ring
      _ = 3 * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ segPosOdds B := by rw [h2S_U]; ring
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4lt : (4 : ℝ) ^ n₀ < 2 * U * (3 / 2 : ℝ) ^ segPosOdds B := by
      have h1 : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ n₀ ≤
          (2 * (cutDen w : ℝ)) * ((3 / 2 : ℝ) * U * (3 / 2 : ℝ) ^ segPosOdds B) := by
        calc _ = (4 : ℝ) ^ n₀ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ n₀ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ ≤ 3 * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ segPosOdds B := h4suf
          _ = _ := by ring
      have h2 := le_of_mul_le_mul_left h1 (by positivity)
      have hp : (0 : ℝ) < U * (3 / 2 : ℝ) ^ segPosOdds B := by positivity
      linarith only [h2, hp]
    have h := lt_of_four_pow_lt17 h4lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
    have h32 := lg_three_halves_pow_le17 lg_three_halves_lt17.le (segPosOdds B)
    linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h34 : (3 : ℝ) ^ n₀ ≤ (4 : ℝ) ^ n₀ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₀
    have h2lt : (2 : ℝ) ^ c₀.rise < 8 * U * (3 / 2 : ℝ) ^ segPosOdds B := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤
          (cutDen w : ℝ) * (3 * U * (3 / 2 : ℝ) ^ segPosOdds B) := by
        calc _ ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ n₀ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ ≤ 3 * U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ segPosOdds B := h4suf
          _ = _ := by ring
      have h2 := le_of_mul_le_mul_left h1 hDpos
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ segPosOdds B :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2, hprod1]
    have h := lt_of_two_pow_lt17 h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow17] at h
    have h32 := lg_three_halves_pow_le17 lg_three_halves_lt17.le (segPosOdds B)
    norm_num at h; linarith only [h, h32]

private theorem seg_rot17 {x : ℕ} {a b : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (a ++ b)) x) (hx : x ≠ 1) :
    ∃ y, y ≠ 1 ∧ CircuitPath y (segWord (b ++ a)) y ∧
      cycleU (segWord (b ++ a)) = cycleU (segWord (a ++ b)) := by
  have h1 : segWord (a ++ b) = segWord a ++ segWord b := segWord_append a b
  have h2 : segWord (b ++ a) = segWord b ++ segWord a := segWord_append b a
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := segWord a) (b := segWord b) (by rwa [← h1]) hx
  refine ⟨y, hy, by rwa [h2], ?_⟩
  rw [h1, h2, cycleU_rotate]

private theorem exists_max_ratio_4 (v0 v1 v2 v3 u0 u1 u2 u3 : ℝ)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) :
    ∃ M : ℝ, v0 ≤ M * u0 ∧ v1 ≤ M * u1 ∧ v2 ≤ M * u2 ∧ v3 ≤ M * u3 ∧
      (v0 = M * u0 ∨ v1 = M * u1 ∨ v2 = M * u2 ∨ v3 = M * u3) := by
  let r0 := v0 / u0; let r1 := v1 / u1; let r2 := v2 / u2; let r3 := v3 / u3
  let M := max (max r0 r1) (max r2 r3)
  have hle : ∀ (v u : ℝ), 0 < u → v / u ≤ M → v ≤ M * u := fun v u hu h => (div_le_iff₀ hu).mp h
  have heq : ∀ (v u : ℝ), 0 < u → v / u = M → v = M * u := fun v u hu h => by
    rw [← h, div_mul_cancel₀ _ hu.ne']
  refine ⟨M, hle _ _ hu0 (le_trans (le_max_left _ _) (le_max_left _ _)),
    hle _ _ hu1 (le_trans (le_max_right _ _) (le_max_left _ _)),
    hle _ _ hu2 (le_trans (le_max_left _ _) (le_max_right _ _)),
    hle _ _ hu3 (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  rcases max_choice (max r0 r1) (max r2 r3) with hm | hm
  · rcases max_choice r0 r1 with hm1 | hm1
    · left; exact heq _ _ hu0 (by linarith only [hm, hm1])
    · right; left; exact heq _ _ hu1 (by linarith only [hm, hm1])
  · rcases max_choice r2 r3 with hm1 | hm1
    · right; right; left; exact heq _ _ hu2 (by linarith only [hm, hm1])
    · right; right; right; exact heq _ _ hu3 (by linarith only [hm, hm1])

private theorem exists_max_ratio_6 (v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 : ℝ)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) (hu4 : 0 < u4) (hu5 : 0 < u5) :
    ∃ M : ℝ, v0 ≤ M * u0 ∧ v1 ≤ M * u1 ∧ v2 ≤ M * u2 ∧ v3 ≤ M * u3 ∧ v4 ≤ M * u4 ∧ v5 ≤ M * u5 ∧
      (v0 = M * u0 ∨ v1 = M * u1 ∨ v2 = M * u2 ∨ v3 = M * u3 ∨ v4 = M * u4 ∨ v5 = M * u5) := by
  let r0 := v0 / u0; let r1 := v1 / u1; let r2 := v2 / u2
  let r3 := v3 / u3; let r4 := v4 / u4; let r5 := v5 / u5
  let M := max (max (max r0 r1) r2) (max (max r3 r4) r5)
  have hle : ∀ (v u : ℝ), 0 < u → v / u ≤ M → v ≤ M * u := fun v u hu h => (div_le_iff₀ hu).mp h
  have heq : ∀ (v u : ℝ), 0 < u → v / u = M → v = M * u := fun v u hu h => by
    rw [← h, div_mul_cancel₀ _ hu.ne']
  refine ⟨M,
    hle _ _ hu0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)),
    hle _ _ hu1 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)),
    hle _ _ hu2 (le_trans (le_max_right _ _) (le_max_left _ _)),
    hle _ _ hu3 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)),
    hle _ _ hu4 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)),
    hle _ _ hu5 (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  rcases max_choice (max (max r0 r1) r2) (max (max r3 r4) r5) with hm | hm
  · rcases max_choice (max r0 r1) r2 with hm1 | hm1
    · rcases max_choice r0 r1 with hm2 | hm2
      · left; exact heq _ _ hu0 (by linarith only [hm, hm1, hm2])
      · right; left; exact heq _ _ hu1 (by linarith only [hm, hm1, hm2])
    · right; right; left; exact heq _ _ hu2 (by linarith only [hm, hm1])
  · rcases max_choice (max r3 r4) r5 with hm1 | hm1
    · rcases max_choice r3 r4 with hm2 | hm2
      · right; right; right; left; exact heq _ _ hu3 (by linarith only [hm, hm1, hm2])
      · right; right; right; right; left; exact heq _ _ hu4 (by linarith only [hm, hm1, hm2])
    · right; right; right; right; right; exact heq _ _ hu5 (by linarith only [hm, hm1])

private theorem exists_max_ratio_12
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 : ℝ)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) (hu4 : 0 < u4) (hu5 : 0 < u5)
    (hu6 : 0 < u6) (hu7 : 0 < u7) (hu8 : 0 < u8) (hu9 : 0 < u9) (hu10 : 0 < u10) (hu11 : 0 < u11) :
    ∃ M : ℝ,
      v0 ≤ M * u0 ∧ v1 ≤ M * u1 ∧ v2 ≤ M * u2 ∧ v3 ≤ M * u3 ∧ v4 ≤ M * u4 ∧ v5 ≤ M * u5 ∧
      v6 ≤ M * u6 ∧ v7 ≤ M * u7 ∧ v8 ≤ M * u8 ∧ v9 ≤ M * u9 ∧ v10 ≤ M * u10 ∧ v11 ≤ M * u11 ∧
      (v0 = M * u0 ∨ v1 = M * u1 ∨ v2 = M * u2 ∨ v3 = M * u3 ∨ v4 = M * u4 ∨ v5 = M * u5 ∨
       v6 = M * u6 ∨ v7 = M * u7 ∨ v8 = M * u8 ∨ v9 = M * u9 ∨ v10 = M * u10 ∨ v11 = M * u11) := by
  obtain ⟨M1, h0, h1, h2, h3, h4, h5, heq1⟩ :=
    exists_max_ratio_6 v0 v1 v2 v3 v4 v5 u0 u1 u2 u3 u4 u5 hu0 hu1 hu2 hu3 hu4 hu5
  obtain ⟨M2, h6, h7, h8, h9, h10, h11, heq2⟩ :=
    exists_max_ratio_6 v6 v7 v8 v9 v10 v11 u6 u7 u8 u9 u10 u11 hu6 hu7 hu8 hu9 hu10 hu11
  rcases le_total M1 M2 with h12 | h21
  · refine ⟨M2, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      h6, h7, h8, h9, h10, h11, ?_⟩
    rcases heq2 with h | h | h | h | h | h
    · right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; right; right; left; exact h
    · right; right; right; right; right; right; right; right; right; right; right; exact h
  · refine ⟨M1, h0, h1, h2, h3, h4, h5,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    rcases heq1 with h | h | h | h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; left; exact h

/-- Helper: sum `segTriv + segNtOdds` over a non-positive block `M` given a uniform bound `B` on
the sum of positive rises in the rest of the cycle. -/
private theorem nonpos_block_linear_sum {x : ℕ} {P M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (P ++ M)) x) (hx : x ≠ 1)
    (hM : ∀ q ∈ M, defectZ [q.2] ≤ 0) {Kpos : ℝ}
    (hKpos : (segPosOdds P : ℝ) ≤ Kpos) :
    ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      ((3 / 2 : ℝ) * lg (cycleU (segWord (P ++ M))) + 7 / 2 + (9 / 10 : ℝ) * Kpos) *
        (M.length : ℝ) := by
  let w := segWord (P ++ M)
  set L : ℝ := lg (cycleU w)
  have hrec : ∀ (M1 M2 : List (ℕ × Circuit)), M = M1 ++ M2 →
      ((segTriv M1 + segNtOdds M1 : ℕ) : ℝ) ≤
        ((3 / 2 : ℝ) * L + 7 / 2 + (9 / 10 : ℝ) * Kpos) * (M1.length : ℝ) := by
    intro M1
    induction M1 using List.reverseRecOn with
    | nil => intro _ _; simp [segTriv_nil, segNtOdds_nil]
    | append_singleton M1' q ih =>
      intro M2 hMM
      rcases q with ⟨nᵢ, cᵢ⟩
      have hsp : M = M1' ++ ((nᵢ, cᵢ) :: M2) := by simpa [List.append_assoc] using hMM
      have hih := ih ((nᵢ, cᵢ) :: M2) hsp
      have hci : defectZ [cᵢ] ≤ 0 := hM (nᵢ, cᵢ) (by rw [hsp]; simp)
      have p' : CircuitPath x (segWord ((P ++ M1') ++ ((nᵢ, cᵢ) :: M2))) x := by
        simpa [← hsp, List.append_assoc] using p
      obtain ⟨y, hy, py, hUy⟩ := seg_rot17 p' hx
      have hcut := segWord_neg_start_cut17 (B := M2 ++ (P ++ M1'))
        (by simpa [List.append_assoc] using py) hy hci
      have hUy' : cycleU (segWord ((nᵢ, cᵢ) :: (M2 ++ (P ++ M1')))) = cycleU w := by
        simpa [w, hsp, List.append_assoc] using hUy
      dsimp only at hcut
      rw [hUy'] at hcut
      have hM2_0 : segPosOdds M2 = 0 := segPosOdds_eq_zero_of_nonpos (fun r hr => hM r (by rw [hsp]; simp [hr]))
      have hM1'_0 : segPosOdds M1' = 0 := segPosOdds_eq_zero_of_nonpos (fun r hr => hM r (by rw [hsp]; simp [hr]))
      have hpos_eq : segPosOdds (M2 ++ (P ++ M1')) = segPosOdds P := by
        rw [segPosOdds_append, segPosOdds_append, hM2_0, hM1'_0]; omega
      rw [hpos_eq] at hcut
      have hlen : (M1' ++ [(nᵢ, cᵢ)]).length = M1'.length + 1 := by simp
      have htr : segTriv (M1' ++ [(nᵢ, cᵢ)]) = segTriv M1' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      have hnt : segNtOdds (M1' ++ [(nᵢ, cᵢ)]) = segNtOdds M1' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      rw [hlen, htr, hnt]
      push_cast at hih ⊢
      linarith only [hih, hcut.1, hcut.2, hKpos]
  exact hrec M [] (by simp)

/-- **All-`r` Three-Adjacent-Positive Linear `K`-Bound (`+++---...---`):**
Because `2^S`-dual negative-drop contraction isolates the 4 coupled core variables
`(n₁, n₂, k₀, k₁)` (`ρ = 55/84 < 1` with weights `[4, 7, 7, 7]`), every negative segment in `M`
adds only `O(L)` independently of `|M|`, giving a linear-in-`r` bound for ALL `r = |M| + 3`! -/
theorem three_adj_pos_defect_K_bound {x n₀ n₁ n₂ : ℕ} {c₀ c₁ c₂ : Circuit}
    {M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂)] ++ M)) x) (hx : x ≠ 1)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (hM : ∀ q ∈ M, defectZ [q.2] ≤ 0) :
    let w := segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂)] ++ M)
    (circuitOdds w : ℝ) ≤
      (2429 / 145 + 7788 / 725 * (M.length : ℝ)) * lg (cycleU w) +
        (7142 / 87 + 2831 / 58 * (M.length : ℝ)) := by
  let P : List (ℕ × Circuit) := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]
  let w := segWord (P ++ M)
  set L : ℝ := lg (cycleU w)
  have ne : w ≠ [] := by simp [w, P, segWord_cons]
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have hM0 : segPosOdds M = 0 := segPosOdds_eq_zero_of_nonpos hM
  -- Cut 0: all-positive prefix A = [1, 2], non-positive tail B = M
  have hc0 := segWord_all_pos_prefix_cut17 (A := [(n₁, c₁), (n₂, c₂)]) (B := M) p hx h0
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
    hM
  have hU0 : cycleU (segWord (((n₀, c₀) :: [(n₁, c₁), (n₂, c₂)]) ++ M)) = cycleU w := rfl
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    segTriv_cons, segTriv_nil, add_zero] at hc0 hU0
  rw [hU0] at hc0
  push_cast at hc0
  -- Cut 1: rotate by [(n₀, c₀)], split A = [2], B = M ++ [0]
  obtain ⟨y1, hy1, p1, hU1⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂)] ++ M) p hx
  have hc1 := segWord_split_cut_param lg_three_halves_lt17.le (A := [(n₂, c₂)]) (B := M ++ [(n₀, c₀)])
    (by simpa [List.append_assoc] using p1) hy1 h1 (by intro q hq; simp at hq; subst hq; exact h2)
  have hU1' : cycleU (segWord (((n₁, c₁) :: [(n₂, c₂)]) ++ (M ++ [(n₀, c₀)]))) = cycleU w := by
    simpa [w, P, List.append_assoc] using hU1
  simp only [List.length_cons, List.length_nil, segTriv_cons, segTriv_nil, segPosOdds_append,
    segPosOdds_cons, segPosOdds_nil, hM0, h0, ↓reduceIte, add_zero, zero_add, hU1'] at hc1
  push_cast at hc1
  -- Cut 2: rotate by [(n₀, c₀), (n₁, c₁)], split A = [], B = M ++ [0, 1]
  obtain ⟨y2, hy2, p2, hU2⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂)] ++ M) p hx
  have hc2 := segWord_split_cut_param lg_three_halves_lt17.le (A := []) (B := M ++ [(n₀, c₀), (n₁, c₁)])
    (by simpa [List.append_assoc] using p2) hy2 h2 (by simp)
  have hU2' : cycleU (segWord (((n₂, c₂) :: []) ++ (M ++ [(n₀, c₀), (n₁, c₁)]))) = cycleU w := by
    simpa [w, P, List.append_assoc] using hU2
  simp only [List.length_nil, segTriv_nil, segPosOdds_append, segPosOdds_cons, segPosOdds_nil,
    hM0, h0, h1, ↓reduceIte, add_zero, zero_add, hU2'] at hc2
  push_cast at hc2
  -- Solve 4-variable coupled core (n₁, n₂, k₀, k₁) with weights [4, 7, 7, 7]!
  obtain ⟨Mv, le1, le2, le3, le4, hmax⟩ :=
    exists_max_ratio_4 n₁ n₂ c₀.rise c₁.rise 4 7 7 7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_lt : Mv < (12 / 29 : ℝ) * L + 60 / 29 := by
    rcases hmax with h | h | h | h
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le2, le3, hLpos]
    · rcases hc2.1 with hc | hc <;> linarith only [h, hc, le3, le4, hLpos]
    · linarith only [h, hc0.2, le1, le2, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le2, le3, hLpos]
  have hk2 : (c₂.rise : ℝ) < 4 + L + (3 / 5 : ℝ) * ((c₀.rise : ℝ) + c₁.rise) := by
    rcases hc2.2 with h | h
    · have : (0 : ℝ) ≤ (c₀.rise : ℝ) + c₁.rise := by positivity
      linarith only [h, this]
    · exact h
  have hKpos_bound : (segPosOdds P : ℝ) ≤ (1489 / 145 : ℝ) * L + 1460 / 29 := by
    have hP_pos : segPosOdds P = c₀.rise + c₁.rise + c₂.rise := by
      simp [P, segPosOdds_cons, segPosOdds_nil, h0, h1, h2]; omega
    rw [hP_pos]; push_cast
    linarith only [le3, le4, hk2, hM_lt]
  have hMsum := nonpos_block_linear_sum p hx hM hKpos_bound
  change ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      ((3 / 2 : ℝ) * L + 7 / 2 + (9 / 10 : ℝ) * ((1489 / 145 : ℝ) * L + 1460 / 29)) * (M.length : ℝ) at hMsum
  have hKeq : (circuitOdds w : ℝ) =
      (n₀ : ℝ) + n₁ + n₂ + c₀.rise + c₁.rise + c₂.rise + ((segTriv M + segNtOdds M : ℕ) : ℝ) := by
    have hnat : circuitOdds w =
        n₀ + n₁ + n₂ + c₀.rise + c₁.rise + c₂.rise + (segTriv M + segNtOdds M) := by
      rw [show w = segWord (P ++ M) from rfl, odds_segWord]
      simp only [P, segTriv_append, segNtOdds_append, segTriv_cons, segTriv_nil,
        segNtOdds_cons, segNtOdds_nil]
      omega
    exact_mod_cast hnat
  have hMsum' : ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      (7788 / 725 * L + 2831 / 58) * (M.length : ℝ) := by
    have hcoef : (3 / 2 : ℝ) * L + 7 / 2 + (9 / 10 : ℝ) * ((1489 / 145 : ℝ) * L + 1460 / 29) =
        7788 / 725 * L + 2831 / 58 := by ring
    rwa [hcoef] at hMsum
  have hbase : (n₀ : ℝ) + n₁ + n₂ + c₀.rise + c₁.rise + c₂.rise ≤
      2429 / 145 * L + 7142 / 87 := by
    linarith only [hc0.1, le1, le2, le3, le4, hk2, hM_lt]
  linarith only [hKeq, hbase, hMsum']

/-- **Pillar 2 Flagship — Unconditional All-`r` Three-Adjacent-Positive Exclusion (`r ≤ 260`):**
No nontrivial positive Collatz cycle exists on ANY word `[(n₀, c₀), (n₁, c₁), (n₂, c₂)] ++ M`
with `r = |M| + 3 ≤ 260` where all segments in `M` have non-positive defect! -/
theorem three_adj_pos_defect_no_cycle_le_260 {x n₀ n₁ n₂ : ℕ} {c₀ c₁ c₂ : Circuit}
    {M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂)] ++ M)) x)
    (hr : M.length + 3 ≤ 260)
    (hM : ∀ q ∈ M, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂)] ++ M)
  have ne : w ≠ [] := by simp [w, segWord_cons]
  by_cases h0 : 0 < defectZ [c₀]
  · by_cases h1 : 0 < defectZ [c₁]
    · by_cases h2 : 0 < defectZ [c₂]
      · have hK := three_adj_pos_defect_K_bound p hx h0 h1 h2 hM
        have hLpos : 0 < lg (cycleU w) := by
          have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
        have hlen : (M.length : ℝ) ≤ 257 := by exact_mod_cast (show M.length ≤ 257 by omega)
        have hlin : (circuitOdds w : ℝ) ≤
            (2429 / 145 + 7788 / 725 * 257) * lg (cycleU w) + (7142 / 87 + 2831 / 58 * 257) := by
          have hm : (2429 / 145 + 7788 / 725 * (M.length : ℝ)) * lg (cycleU w) ≤
              (2429 / 145 + 7788 / 725 * 257) * lg (cycleU w) :=
            mul_le_mul_of_nonneg_right (by linarith) hLpos.le
          linarith only [hK, hm, hlen]
        exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)
      · -- c₂ ≤ 0: at most 2 positive defects!
        exact hx (two_pos_defect_no_cycle_le_512 (M₁ := []) (M₂ := (n₂, c₂) :: M)
          (by simpa [List.append_assoc] using p) (by simp; omega) (by simp)
          (by intro q hq; simp only [List.mem_cons] at hq; rcases hq with rfl | hq
              · exact not_lt.mp h2
              · exact hM q hq))
    · -- c₁ ≤ 0: at most 2 positive defects!
      exact hx (two_pos_defect_no_cycle_le_512 (M₁ := [(n₁, c₁)]) (M₂ := M)
        (by simpa [List.append_assoc] using p) (by simp; omega)
        (by intro q hq; simp at hq; subst hq; exact not_lt.mp h1) hM)
  · -- c₀ ≤ 0: rotate [(n₀, c₀)] to the end, leaving [(n₁, c₁), (n₂, c₂)] ++ (M ++ [(n₀, c₀)])
    obtain ⟨y, hy, py, -⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂)] ++ M) p hx
    exact hy (two_pos_defect_no_cycle_le_512 (M₁ := []) (M₂ := M ++ [(n₀, c₀)])
      (by simpa [List.append_assoc] using py) (by simp; omega) (by simp)
      (by intro q hq; simp only [List.mem_append, List.mem_singleton] at hq; rcases hq with hq | rfl
          · exact hM q hq
          · exact not_lt.mp h0))

/-- **All-`r` Four-Adjacent-Positive Linear `K`-Bound (`++++---...---`):**
The 6 coupled core variables `(n₁, n₂, n₃, k₀, k₁, k₂)` close with weights `[18, 21, 35, 35, 27, 42]`
(`ρ = 156/175 < 1`), so arbitrary negative blocks `M` scale linearly in `|M|`. -/
theorem four_adj_pos_defect_K_bound {x n₀ n₁ n₂ n₃ : ℕ} {c₀ c₁ c₂ c₃ : Circuit}
    {M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M)) x) (hx : x ≠ 1)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂]) (h3 : 0 < defectZ [c₃])
    (hM : ∀ q ∈ M, defectZ [q.2] ≤ 0) :
    let w := segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M)
    (circuitOdds w : ℝ) ≤
      (12013 / 162 + 44 * (M.length : ℝ)) * lg (cycleU w) +
        (71668 / 165 + 138689 / 550 * (M.length : ℝ)) := by
  let P : List (ℕ × Circuit) := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]
  let w := segWord (P ++ M)
  set L : ℝ := lg (cycleU w)
  have ne : w ≠ [] := by simp [w, P, segWord_cons]
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have hM0 : segPosOdds M = 0 := segPosOdds_eq_zero_of_nonpos hM
  -- Cut 0: all_pos_prefix A = [1, 2, 3], B = M
  have hc0 := segWord_all_pos_prefix_cut17 (A := [(n₁, c₁), (n₂, c₂), (n₃, c₃)]) (B := M) p hx h0
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption) hM
  have hU0 : cycleU (segWord (((n₀, c₀) :: [(n₁, c₁), (n₂, c₂), (n₃, c₃)]) ++ M)) = cycleU w := rfl
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    segTriv_cons, segTriv_nil, add_zero] at hc0 hU0
  rw [hU0] at hc0
  push_cast at hc0
  -- Cut 1: split A = [2, 3], B = M ++ [0]
  obtain ⟨y1, hy1, p1, hU1⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M) p hx
  have hc1 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := [(n₂, c₂), (n₃, c₃)]) (B := M ++ [(n₀, c₀)])
    (by simpa [List.append_assoc] using p1) hy1 h1
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
  have hU1' : cycleU (segWord (((n₁, c₁) :: [(n₂, c₂), (n₃, c₃)]) ++ (M ++ [(n₀, c₀)]))) = cycleU w := by
    simpa [w, P, List.append_assoc] using hU1
  simp only [List.length_cons, List.length_nil, segTriv_cons, segTriv_nil, segPosOdds_append,
    segPosOdds_cons, segPosOdds_nil, hM0, h0, ↓reduceIte, add_zero, zero_add, hU1'] at hc1
  push_cast at hc1
  -- Cut 2: split A = [3], B = M ++ [0, 1]
  obtain ⟨y2, hy2, p2, hU2⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃)] ++ M) p hx
  have hc2 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := [(n₃, c₃)]) (B := M ++ [(n₀, c₀), (n₁, c₁)])
    (by simpa [List.append_assoc] using p2) hy2 h2 (by intro q hq; simp at hq; subst hq; exact h3)
  have hU2' : cycleU (segWord (((n₂, c₂) :: [(n₃, c₃)]) ++ (M ++ [(n₀, c₀), (n₁, c₁)]))) = cycleU w := by
    simpa [w, P, List.append_assoc] using hU2
  simp only [List.length_cons, List.length_nil, segTriv_cons, segTriv_nil, segPosOdds_append,
    segPosOdds_cons, segPosOdds_nil, hM0, h0, h1, ↓reduceIte, add_zero, zero_add, hU2'] at hc2
  push_cast at hc2
  -- Cut 3: split A = [], B = M ++ [0, 1, 2]
  obtain ⟨y3, hy3, p3, hU3⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃)] ++ M) p hx
  have hc3 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := []) (B := M ++ [(n₀, c₀), (n₁, c₁), (n₂, c₂)])
    (by simpa [List.append_assoc] using p3) hy3 h3 (by simp)
  have hU3' : cycleU (segWord (((n₃, c₃) :: []) ++ (M ++ [(n₀, c₀), (n₁, c₁), (n₂, c₂)]))) = cycleU w := by
    simpa [w, P, List.append_assoc] using hU3
  simp only [List.length_nil, segTriv_nil, segPosOdds_append, segPosOdds_cons, segPosOdds_nil,
    hM0, h0, h1, h2, ↓reduceIte, add_zero, zero_add, hU3'] at hc3
  push_cast at hc3
  -- Solve 6-variable coupled core (n₁, n₂, n₃, k₀, k₁, k₂) with weights [18, 21, 35, 35, 27, 42]
  obtain ⟨Mv, le1, le2, le3, le4, le5, le6, hmax⟩ :=
    exists_max_ratio_6 n₁ n₂ n₃ c₀.rise c₁.rise c₂.rise 18 21 35 35 27 42
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM_lt : Mv < (5 / 18 : ℝ) * L + 18 / 11 := by
    rcases hmax with h | h | h | h | h | h
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le2, le3, le4, hLpos]
    · rcases hc2.1 with hc | hc <;> linarith only [h, hc, le3, le4, le5, hLpos]
    · rcases hc3.1 with hc | hc <;> linarith only [h, hc, le4, le5, le6, hLpos]
    · linarith only [h, hc0.2, le1, le2, le3, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le2, le3, le4, hLpos]
    · rcases hc2.2 with hc | hc <;> linarith only [h, hc, le3, le4, le5, hLpos]
  have hk3 : (c₃.rise : ℝ) < 4 + L + (3 / 5 : ℝ) * ((c₀.rise : ℝ) + c₁.rise + c₂.rise) := by
    rcases hc3.2 with h | h
    · have : (0 : ℝ) ≤ (c₀.rise : ℝ) + c₁.rise + c₂.rise := by positivity
      linarith only [h, this]
    · linarith only [h]
  have hKpos_bound : (segPosOdds P : ℝ) ≤ (425 / 9 : ℝ) * L + 15196 / 55 := by
    have hP_pos : segPosOdds P = c₀.rise + c₁.rise + c₂.rise + c₃.rise := by
      simp [P, segPosOdds_cons, segPosOdds_nil, h0, h1, h2, h3]; omega
    rw [hP_pos]; push_cast
    linarith only [le4, le5, le6, hk3, hM_lt]
  have hMsum := nonpos_block_linear_sum p hx hM hKpos_bound
  change ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      ((3 / 2 : ℝ) * L + 7 / 2 + (9 / 10 : ℝ) * ((425 / 9 : ℝ) * L + 15196 / 55)) * (M.length : ℝ) at hMsum
  have hKeq : (circuitOdds w : ℝ) =
      (n₀ : ℝ) + n₁ + n₂ + n₃ + c₀.rise + c₁.rise + c₂.rise + c₃.rise +
        ((segTriv M + segNtOdds M : ℕ) : ℝ) := by
    have hnat : circuitOdds w =
        n₀ + n₁ + n₂ + n₃ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + (segTriv M + segNtOdds M) := by
      rw [show w = segWord (P ++ M) from rfl, odds_segWord]
      simp only [P, segTriv_append, segNtOdds_append, segTriv_cons, segTriv_nil,
        segNtOdds_cons, segNtOdds_nil]
      omega
    exact_mod_cast hnat
  have hMsum' : ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      (44 * L + 138689 / 550) * (M.length : ℝ) := by
    have hcoef : (3 / 2 : ℝ) * L + 7 / 2 + (9 / 10 : ℝ) * ((425 / 9 : ℝ) * L + 15196 / 55) =
        44 * L + 138689 / 550 := by ring
    rwa [hcoef] at hMsum
  have hbase : (n₀ : ℝ) + n₁ + n₂ + n₃ + c₀.rise + c₁.rise + c₂.rise + c₃.rise ≤
      12013 / 162 * L + 71668 / 165 := by
    linarith only [hc0.1, le1, le2, le3, le4, le5, le6, hk3, hM_lt]
  linarith only [hKeq, hbase, hMsum']

/-- **Pillar 2 Flagship — Unconditional All-`r` Four-Adjacent-Positive Exclusion (`r ≤ 62`):**
No nontrivial positive Collatz cycle exists on ANY word `[(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M`
with `r = |M| + 4 ≤ 62` where `c₀, c₁, c₂, c₃` have positive defect and all segments in `M` have
non-positive defect! -/
theorem four_adj_pos_defect_no_cycle_le_62 {x n₀ n₁ n₂ n₃ : ℕ} {c₀ c₁ c₂ c₃ : Circuit}
    {M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M)) x)
    (hr : M.length + 4 ≤ 62)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂]) (h3 : 0 < defectZ [c₃])
    (hM : ∀ q ∈ M, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord ([(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)] ++ M)
  have ne : w ≠ [] := by simp [w, segWord_cons]
  have hK := four_adj_pos_defect_K_bound p hx h0 h1 h2 h3 hM
  have hLpos : 0 < lg (cycleU w) := by
    have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have hlen : (M.length : ℝ) ≤ 58 := by exact_mod_cast (show M.length ≤ 58 by omega)
  have hlin : (circuitOdds w : ℝ) ≤
      (12013 / 162 + 44 * 58) * lg (cycleU w) + (71668 / 165 + 138689 / 550 * 58) := by
    have hm : (12013 / 162 + 44 * (M.length : ℝ)) * lg (cycleU w) ≤
        (12013 / 162 + 44 * 58) * lg (cycleU w) :=
      mul_le_mul_of_nonneg_right (by linarith) hLpos.le
    linarith only [hK, hm, hlen]
  exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Pillar 2 Flagship — Unconditional `r = 6` All-Positive Exclusion (`(+, +, +, +, +, +)`):**
Breaks the `(5/3) * (3/5) = 1` resonance using `lg (3 / 2) < 10 / 17` (`3^17 < 2^27`),
with asymmetric split cuts (`|A| = 3` for `n_i`, `|A| = 4` for `k_i`) and symmetric weights
`u_n = 29, u_k = 49` (`ρ = 490/493 < 1`, `24 A + B = 51272 < 79335`)! -/
theorem six_perturbation_all_pos_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) (h5 : 0 < defectZ [c₅]) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have hcut : ∀ (a b c d e f : ℕ) (ca cb cc cd ce cf : Circuit) (y : ℕ),
      y ≠ 1 → CircuitPath y (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce), (f, cf)]) y →
      cycleU (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce), (f, cf)]) = cycleU w →
      0 < defectZ [ca] → 0 < defectZ [cb] → 0 < defectZ [cc] →
      0 < defectZ [cd] → 0 < defectZ [ce] → 0 < defectZ [cf] →
      ((a : ℝ) < (2 / 3 : ℝ) * (5 + (5 / 12 : ℝ) * ((b : ℝ) + c + d) + L) ∨
       (a : ℝ) < (1 / 2 : ℝ) * (2 + L + (10 / 17 : ℝ) * ((ce.rise : ℝ) + cf.rise))) ∧
      ((ca.rise : ℝ) < 8 + (5 / 12 : ℝ) * ((b : ℝ) + c + d + e) + L ∨
       (ca.rise : ℝ) < 4 + L + (10 / 17 : ℝ) * (cf.rise : ℝ)) := by
    intro a b c d e f ca cb cc cd ce cf y hy py hUy ha hb hc hd he hf
    have hspn := (segWord_split_cut_param lg_three_halves_lt_ten_seventeenths.le
      (A := [(b, cb), (c, cc), (d, cd)]) (B := [(e, ce), (f, cf)]) py hy ha (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption)).1
    have hspk := (segWord_split_cut_param lg_three_halves_lt_ten_seventeenths.le
      (A := [(b, cb), (c, cc), (d, cd), (e, ce)]) (B := [(f, cf)]) py hy ha (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption)).2
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons,
      segTriv_nil, segPosOdds_cons, segPosOdds_nil, he, hf, ↓reduceIte, add_zero, hUy] at hspn hspk
    push_cast at hspn hspk
    exact ⟨by rcases hspn with h | h <;> [left; right] <;> linarith only [h],
           by rcases hspk with h | h <;> [left; right] <;> linarith only [h]⟩
  obtain ⟨hn0, hk0⟩ := hcut n₀ n₁ n₂ n₃ n₄ n₅ c₀ c₁ c₂ c₃ c₄ c₅ x hx p rfl h0 h1 h2 h3 h4 h5
  obtain ⟨y1, hy1, p1, hU1⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  obtain ⟨hn1, hk1⟩ := hcut n₁ n₂ n₃ n₄ n₅ n₀ c₁ c₂ c₃ c₄ c₅ c₀ y1 hy1 p1 hU1 h1 h2 h3 h4 h5 h0
  obtain ⟨y2, hy2, p2, hU2⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  obtain ⟨hn2, hk2⟩ := hcut n₂ n₃ n₄ n₅ n₀ n₁ c₂ c₃ c₄ c₅ c₀ c₁ y2 hy2 p2 hU2 h2 h3 h4 h5 h0 h1
  obtain ⟨y3, hy3, p3, hU3⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  obtain ⟨hn3, hk3⟩ := hcut n₃ n₄ n₅ n₀ n₁ n₂ c₃ c₄ c₅ c₀ c₁ c₂ y3 hy3 p3 hU3 h3 h4 h5 h0 h1 h2
  obtain ⟨y4, hy4, p4, hU4⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄), (n₅, c₅)]) p hx
  obtain ⟨hn4, hk4⟩ := hcut n₄ n₅ n₀ n₁ n₂ n₃ c₄ c₅ c₀ c₁ c₂ c₃ y4 hy4 p4 hU4 h4 h5 h0 h1 h2 h3
  obtain ⟨y5, hy5, p5, hU5⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) (b := [(n₅, c₅)]) p hx
  obtain ⟨hn5, hk5⟩ := hcut n₅ n₀ n₁ n₂ n₃ n₄ c₅ c₀ c₁ c₂ c₃ c₄ y5 hy5 p5 hU5 h5 h0 h1 h2 h3 h4
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hmax⟩ :=
    exists_max_ratio_12 n₀ n₁ n₂ n₃ n₄ n₅ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise c₅.rise
      29 29 29 29 29 29 49 49 49 49 49 49
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (34 / 9 : ℝ) * L + 170 / 9 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h | h | h
    · rcases hn0 with hc | hc <;> linarith only [h, hc, le1, le2, le3, le10, le11, hLpos]
    · rcases hn1 with hc | hc <;> linarith only [h, hc, le2, le3, le4, le11, le6, hLpos]
    · rcases hn2 with hc | hc <;> linarith only [h, hc, le3, le4, le5, le6, le7, hLpos]
    · rcases hn3 with hc | hc <;> linarith only [h, hc, le4, le5, le0, le7, le8, hLpos]
    · rcases hn4 with hc | hc <;> linarith only [h, hc, le5, le0, le1, le8, le9, hLpos]
    · rcases hn5 with hc | hc <;> linarith only [h, hc, le0, le1, le2, le9, le10, hLpos]
    · rcases hk0 with hc | hc <;> linarith only [h, hc, le1, le2, le3, le4, le11, hLpos]
    · rcases hk1 with hc | hc <;> linarith only [h, hc, le2, le3, le4, le5, le6, hLpos]
    · rcases hk2 with hc | hc <;> linarith only [h, hc, le3, le4, le5, le0, le7, hLpos]
    · rcases hk3 with hc | hc <;> linarith only [h, hc, le4, le5, le0, le1, le8, hLpos]
    · rcases hk4 with hc | hc <;> linarith only [h, hc, le5, le0, le1, le2, le9, hLpos]
    · rcases hk5 with hc | hc <;> linarith only [h, hc, le0, le1, le2, le3, le10, hLpos]
  have hKeq : (circuitOdds w : ℝ) =
      (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
    have hnat : circuitOdds w =
        n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 1768 * L + 8840 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hM, hLpos]
  exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 6` Three-Adjacent-Positive Exclusion (`(+, +, +, -, -, -)`):**
Direct corollary of `three_adj_pos_defect_no_cycle_le_260`. -/
theorem six_perturbation_three_pos_adj_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x)
    (h3 : defectZ [c₃] ≤ 0) (h4 : defectZ [c₄] ≤ 0) (h5 : defectZ [c₅] ≤ 0) : x = 1 :=
  three_adj_pos_defect_no_cycle_le_260 (M := [(n₃, c₃), (n₄, c₄), (n₅, c₅)]) p (by simp) (by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption)

/-- **Unconditional `r = 6` Four-Adjacent-Positive Exclusion (`(+, +, +, +, -, -)`):**
Direct corollary of `four_adj_pos_defect_no_cycle_le_62`. -/
theorem six_perturbation_four_pos_adj_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂]) (h3 : 0 < defectZ [c₃])
    (h4 : defectZ [c₄] ≤ 0) (h5 : defectZ [c₅] ≤ 0) : x = 1 :=
  four_adj_pos_defect_no_cycle_le_62 (M := [(n₄, c₄), (n₅, c₅)]) p (by simp) h0 h1 h2 h3 (by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption)

/-- **Unconditional `r = 6` Split-Three-Positive Exclusion (`(+, +, -, +, -, -)`):**
Weights `u_n = [15, 25, 40, 25, 40, 40], u_k = [31, 49, 80, 49, 80, 80]` (`ρ = 49/50 < 1`). -/
theorem six_perturbation_two_one_neg1_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : defectZ [c₂] ≤ 0)
    (h3 : 0 < defectZ [c₃]) (h4 : defectZ [c₄] ≤ 0) (h5 : defectZ [c₅] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have h2n : ¬ (0 < defectZ [c₂]) := not_lt.mpr h2
  have h4n : ¬ (0 < defectZ [c₄]) := not_lt.mpr h4
  have h5n : ¬ (0 < defectZ [c₅]) := not_lt.mpr h5
  -- Cut 0: split A = [1], B = [2, 3, 4, 5]
  have hc0 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := [(n₁, c₁)]) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx h0
    (by intro q hq; simp at hq; subst hq; exact h1)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons,
    segTriv_nil, segPosOdds_cons, segPosOdds_nil, h2n, h3, h4n, h5n, ↓reduceIte, add_zero, zero_add] at hc0
  push_cast at hc0
  -- Cut 1: split A = [], B = [2, 3, 4, 5, 0]
  obtain ⟨y1, hy1, p1, hU1⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU1
  have hc1 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := []) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅), (n₀, c₀)]) p1 hy1 h1 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons,
    segPosOdds_nil, h0, h2n, h3, h4n, h5n, ↓reduceIte, add_zero, zero_add, hU1] at hc1
  push_cast at hc1
  -- Cut 2: neg_start B = [3, 4, 5, 0, 1]
  obtain ⟨y2, hy2, p2, hU2⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU2
  have hc2 := segWord_neg_start_cut17 (B := [(n₃, c₃), (n₄, c₄), (n₅, c₅), (n₀, c₀), (n₁, c₁)]) p2 hy2 h2
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h3, h4n, h5n, ↓reduceIte, add_zero, zero_add, hU2] at hc2
  push_cast at hc2
  -- Cut 3: split A = [], B = [4, 5, 0, 1, 2]
  obtain ⟨y3, hy3, p3, hU3⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU3
  have hc3 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := []) (B := [(n₄, c₄), (n₅, c₅), (n₀, c₀), (n₁, c₁), (n₂, c₂)]) p3 hy3 h3 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons,
    segPosOdds_nil, h0, h1, h2n, h4n, h5n, ↓reduceIte, add_zero, zero_add, hU3] at hc3
  push_cast at hc3
  -- Cut 4: neg_start B = [5, 0, 1, 2, 3]
  obtain ⟨y4, hy4, p4, hU4⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU4
  have hc4 := segWord_neg_start_cut17 (B := [(n₅, c₅), (n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) p4 hy4 h4
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2n, h3, h5n, ↓reduceIte, add_zero, zero_add, hU4] at hc4
  push_cast at hc4
  -- Cut 5: neg_start B = [0, 1, 2, 3, 4]
  obtain ⟨y5, hy5, p5, hU5⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) (b := [(n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU5
  have hc5 := segWord_neg_start_cut17 (B := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p5 hy5 h5
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2n, h3, h4n, ↓reduceIte, add_zero, zero_add, hU5] at hc5
  push_cast at hc5
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hmax⟩ :=
    exists_max_ratio_12 n₀ n₁ n₂ n₃ n₄ n₅ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise c₅.rise
      15 25 40 25 40 40 31 49 80 49 80 80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (20 / 9 : ℝ) * L + 20 / 3 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h | h | h
    · rcases hc0.1 with hc | hc <;> linarith only [h, hc, le1, le9, hLpos]
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le6, le9, hLpos]
    · linarith only [h, hc2.1, le6, le7, le9, hLpos]
    · rcases hc3.1 with hc | hc <;> linarith only [h, hc, le6, le7, hLpos]
    · linarith only [h, hc4.1, le6, le7, le9, hLpos]
    · linarith only [h, hc5.1, le6, le7, le9, hLpos]
    · rcases hc0.2 with hc | hc <;> linarith only [h, hc, le1, le9, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le6, le9, hLpos]
    · linarith only [h, hc2.2, le6, le7, le9, hLpos]
    · rcases hc3.2 with hc | hc <;> linarith only [h, hc, le6, le7, hLpos]
    · linarith only [h, hc4.2, le6, le7, le9, hLpos]
    · linarith only [h, hc5.2, le6, le7, le9, hLpos]
  have hKeq : (circuitOdds w : ℝ) =
      (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
    have hnat : circuitOdds w =
        n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 1232 * L + 3696 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hM, hLpos]
  exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 6` Mirror Split-Three-Positive Exclusion (`(+, +, -, -, +, -)`):**
Weights `u_n = [15, 25, 40, 40, 25, 40], u_k = [31, 49, 80, 80, 49, 80]` (`ρ = 49/50 < 1`). -/
theorem six_perturbation_two_one_neg2_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : defectZ [c₂] ≤ 0)
    (h3 : defectZ [c₃] ≤ 0) (h4 : 0 < defectZ [c₄]) (h5 : defectZ [c₅] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have h2n : ¬ (0 < defectZ [c₂]) := not_lt.mpr h2
  have h3n : ¬ (0 < defectZ [c₃]) := not_lt.mpr h3
  have h5n : ¬ (0 < defectZ [c₅]) := not_lt.mpr h5
  -- Cut 0: split A = [1], B = [2, 3, 4, 5]
  have hc0 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := [(n₁, c₁)]) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx h0
    (by intro q hq; simp at hq; subst hq; exact h1)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons,
    segTriv_nil, segPosOdds_cons, segPosOdds_nil, h2n, h3n, h4, h5n, ↓reduceIte, add_zero, zero_add] at hc0
  push_cast at hc0
  -- Cut 1: split A = [], B = [2, 3, 4, 5, 0]
  obtain ⟨y1, hy1, p1, hU1⟩ := seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU1
  have hc1 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := []) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅), (n₀, c₀)]) p1 hy1 h1 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons,
    segPosOdds_nil, h0, h2n, h3n, h4, h5n, ↓reduceIte, add_zero, zero_add, hU1] at hc1
  push_cast at hc1
  -- Cut 2: neg_start B = [3, 4, 5, 0, 1]
  obtain ⟨y2, hy2, p2, hU2⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU2
  have hc2 := segWord_neg_start_cut17 (B := [(n₃, c₃), (n₄, c₄), (n₅, c₅), (n₀, c₀), (n₁, c₁)]) p2 hy2 h2
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h3n, h4, h5n, ↓reduceIte, add_zero, zero_add, hU2] at hc2
  push_cast at hc2
  -- Cut 3: neg_start B = [4, 5, 0, 1, 2]
  obtain ⟨y3, hy3, p3, hU3⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU3
  have hc3 := segWord_neg_start_cut17 (B := [(n₄, c₄), (n₅, c₅), (n₀, c₀), (n₁, c₁), (n₂, c₂)]) p3 hy3 h3
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2n, h4, h5n, ↓reduceIte, add_zero, zero_add, hU3] at hc3
  push_cast at hc3
  -- Cut 4: split A = [], B = [5, 0, 1, 2, 3]
  obtain ⟨y4, hy4, p4, hU4⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄), (n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU4
  have hc4 := segWord_split_cut_param lg_three_halves_lt17.le
    (A := []) (B := [(n₅, c₅), (n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) p4 hy4 h4 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons,
    segPosOdds_nil, h0, h1, h2n, h3n, h5n, ↓reduceIte, add_zero, zero_add, hU4] at hc4
  push_cast at hc4
  -- Cut 5: neg_start B = [0, 1, 2, 3, 4]
  obtain ⟨y5, hy5, p5, hU5⟩ := seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) (b := [(n₅, c₅)]) p hx
  simp only [List.cons_append, List.nil_append] at hU5
  have hc5 := segWord_neg_start_cut17 (B := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p5 hy5 h5
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2n, h3n, h4, ↓reduceIte, add_zero, zero_add, hU5] at hc5
  push_cast at hc5
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hmax⟩ :=
    exists_max_ratio_12 n₀ n₁ n₂ n₃ n₄ n₅ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise c₅.rise
      15 25 40 40 25 40 31 49 80 80 49 80
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (20 / 9 : ℝ) * L + 20 / 3 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h | h | h
    · rcases hc0.1 with hc | hc <;> linarith only [h, hc, le1, le10, hLpos]
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le6, le10, hLpos]
    · linarith only [h, hc2.1, le6, le7, le10, hLpos]
    · linarith only [h, hc3.1, le6, le7, le10, hLpos]
    · rcases hc4.1 with hc | hc <;> linarith only [h, hc, le6, le7, hLpos]
    · linarith only [h, hc5.1, le6, le7, le10, hLpos]
    · rcases hc0.2 with hc | hc <;> linarith only [h, hc, le1, le10, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le6, le10, hLpos]
    · linarith only [h, hc2.2, le6, le7, le10, hLpos]
    · linarith only [h, hc3.2, le6, le7, le10, hLpos]
    · rcases hc4.2 with hc | hc <;> linarith only [h, hc, le6, le7, hLpos]
    · linarith only [h, hc5.2, le6, le7, le10, hLpos]
  have hKeq : (circuitOdds w : ℝ) =
      (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
    have hnat : circuitOdds w =
        n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise + c₅.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 1232 * L + 3696 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, le10, le11, hM, hLpos]
  exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- Boolean classifier for the 17/64 open spectral-barrier sign tuples of `r = 6`
(the 4 cyclic orbits `+-+-+-`, `+++-+-`, `++-++-`, `+++++-`). -/
def isSixPertOpenSign (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  let s : List Bool := [b0, b1, b2, b3, b4, b5]
  s == [true, false, true, false, true, false] ||
  s == [false, true, false, true, false, true] ||
  s == [true, true, true, false, true, false] ||
  s == [true, true, false, true, false, true] ||
  s == [true, false, true, false, true, true] ||
  s == [false, true, false, true, true, true] ||
  s == [true, false, true, true, true, false] ||
  s == [false, true, true, true, false, true] ||
  s == [true, true, false, true, true, false] ||
  s == [true, false, true, true, false, true] ||
  s == [false, true, true, false, true, true] ||
  s == [true, true, true, true, true, false] ||
  s == [true, true, true, true, false, true] ||
  s == [true, true, true, false, true, true] ||
  s == [true, true, false, true, true, true] ||
  s == [true, false, true, true, true, true] ||
  s == [false, true, true, true, true, true]

private def isSixPertBaseClosed (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  (b0 && b1 && b2 && b3 && b4 && b5) ||
  (b0 && b1 && b2 && b3 && !b4 && !b5) ||
  (!b3 && !b4 && !b5) ||
  (b0 && b1 && !b2 && b3 && !b4 && !b5) ||
  (b0 && b1 && !b2 && !b3 && b4 && !b5) ||
  (!b1 && !b2 && !b4 && !b5)

private theorem six_pert_closed_has_rot (b0 b1 b2 b3 b4 b5 : Bool)
    (h : isSixPertOpenSign b0 b1 b2 b3 b4 b5 = false) :
    isSixPertBaseClosed b0 b1 b2 b3 b4 b5 = true ∨
    isSixPertBaseClosed b1 b2 b3 b4 b5 b0 = true ∨
    isSixPertBaseClosed b2 b3 b4 b5 b0 b1 = true ∨
    isSixPertBaseClosed b3 b4 b5 b0 b1 b2 = true ∨
    isSixPertBaseClosed b4 b5 b0 b1 b2 b3 = true ∨
    isSixPertBaseClosed b5 b0 b1 b2 b3 b4 = true := by
  revert h; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private theorem six_pert_base_closed_no_cycle
    (a b c d e f : ℕ) (ca cb cc cd ce cf : Circuit) (y : ℕ)
    (hy : y ≠ 1)
    (py : CircuitPath y (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce), (f, cf)]) y)
    (hbase : isSixPertBaseClosed (decide (0 < defectZ [ca])) (decide (0 < defectZ [cb]))
      (decide (0 < defectZ [cc])) (decide (0 < defectZ [cd]))
      (decide (0 < defectZ [ce])) (decide (0 < defectZ [cf])) = true) : False := by
  simp only [isSixPertBaseClosed, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hbase
  rcases hbase with (((((⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ |
      ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩) |
      ⟨⟨h3, h4⟩, h5⟩) |
      ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩) |
      ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩) |
      ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩)
  · exact hy (six_perturbation_all_pos_no_cycle a b c d e f ca cb cc cd ce cf y py h0 h1 h2 h3 h4 h5)
  · exact hy (six_perturbation_four_pos_adj_no_cycle a b c d e f ca cb cc cd ce cf y py h0 h1 h2 h3 h4 h5)
  · exact hy (six_perturbation_three_pos_adj_no_cycle a b c d e f ca cb cc cd ce cf y py h3 h4 h5)
  · exact hy (six_perturbation_two_one_neg1_no_cycle a b c d e f ca cb cc cd ce cf y py h0 h1 h2 h3 h4 h5)
  · exact hy (six_perturbation_two_one_neg2_no_cycle a b c d e f ca cb cc cd ce cf y py h0 h1 h2 h3 h4 h5)
  · exact hy (two_pos_defect_no_cycle_le_512 (M₁ := [(b, cb), (c, cc)]) (M₂ := [(e, ce), (f, cf)])
      (by simpa [List.append_assoc] using py) (by simp)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption))

/-- **Pillar 2 Flagship — Complete Unconditional Closure of All `47 / 64` Sign Classes of `r = 6`:**
No nontrivial positive Collatz cycle exists on ANY 6-perturbation word whose defect-sign tuple
`(0 < defectZ [cᵢ])_{i=0}^5` is outside the 4 exact open spectral-barrier orbits
(`+-+-+-`, `+++-+-`, `++-++-`, `+++++-`; 17 tuples total) — unconditionally closing all `47 / 64`
reachable sign classes (including `++++++`)! -/
theorem six_perturbation_47_of_64_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ k₀ l₀ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ k₅ l₅ x : ℕ)
    (p : CircuitPath x
      (ones n₀ ++ [⟨k₀, l₀⟩] ++ ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++
        ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩] ++ ones n₅ ++ [⟨k₅, l₅⟩]) x)
    (hclosed : isSixPertOpenSign (decide (0 < defectZ [⟨k₀, l₀⟩])) (decide (0 < defectZ [⟨k₁, l₁⟩]))
      (decide (0 < defectZ [⟨k₂, l₂⟩])) (decide (0 < defectZ [⟨k₃, l₃⟩]))
      (decide (0 < defectZ [⟨k₄, l₄⟩])) (decide (0 < defectZ [⟨k₅, l₅⟩])) = false) : x = 1 := by
  by_contra hx
  let c₀ : Circuit := ⟨k₀, l₀⟩
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  let c₅ : Circuit := ⟨k₅, l₅⟩
  have hseg : segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)] =
      ones n₀ ++ [c₀] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++
        ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] ++ ones n₅ ++ [c₅] := by
    simp [segWord_cons, segWord_nil, List.append_assoc]
  have p0 : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) x := by
    rwa [hseg]
  have hrot := six_pert_closed_has_rot _ _ _ _ _ _ hclosed
  rcases hrot with h0 | h1 | h2 | h3 | h4 | h5
  · exact six_pert_base_closed_no_cycle n₀ n₁ n₂ n₃ n₄ n₅ c₀ c₁ c₂ c₃ c₄ c₅ x hx p0 h0
  · obtain ⟨y, hy, py, -⟩ :=
      seg_rot17 (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p0 hx
    exact six_pert_base_closed_no_cycle n₁ n₂ n₃ n₄ n₅ n₀ c₁ c₂ c₃ c₄ c₅ c₀ y hy py h1
  · obtain ⟨y, hy, py, -⟩ :=
      seg_rot17 (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₅, c₅)]) p0 hx
    exact six_pert_base_closed_no_cycle n₂ n₃ n₄ n₅ n₀ n₁ c₂ c₃ c₄ c₅ c₀ c₁ y hy py h2
  · obtain ⟨y, hy, py, -⟩ :=
      seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄), (n₅, c₅)]) p0 hx
    exact six_pert_base_closed_no_cycle n₃ n₄ n₅ n₀ n₁ n₂ c₃ c₄ c₅ c₀ c₁ c₂ y hy py h3
  · obtain ⟨y, hy, py, -⟩ :=
      seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄), (n₅, c₅)]) p0 hx
    exact six_pert_base_closed_no_cycle n₄ n₅ n₀ n₁ n₂ n₃ c₄ c₅ c₀ c₁ c₂ c₃ y hy py h4
  · obtain ⟨y, hy, py, -⟩ :=
      seg_rot17 (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) (b := [(n₅, c₅)]) p0 hx
    exact six_pert_base_closed_no_cycle n₅ n₀ n₁ n₂ n₃ n₄ c₅ c₀ c₁ c₂ c₃ c₄ y hy py h5

end Pillar2

/-! ## Section 4: Pillar 3 — Universal Smooth-Pair 1-Swap Reductions, All-`m` Exclusions & `3n + d` Structure -/

section Pillar3

private theorem cutDen_coprime_two_three17 {w : List Circuit}
    (hK : 0 < circuitOdds w) (hS : 0 < circuitSteps w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    Nat.Coprime (cutDen w) 2 ∧ Nat.Coprime (cutDen w) 3 := by
  have h2even : 2 ^ circuitSteps w % 2 = 0 := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : circuitSteps w ≠ 0)
    rw [hs, pow_succ]; omega
  have h3odd : 3 ^ circuitOdds w % 2 = 1 := by
    clear hlt hS hK h2even
    induction (circuitOdds w) with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h3div : 3 ^ circuitOdds w % 3 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : circuitOdds w ≠ 0)
    rw [hk, pow_succ]; omega
  have h2ndiv : 2 ^ circuitSteps w % 3 ≠ 0 := by
    clear hlt hS hK h2even h3odd h3div
    induction (circuitSteps w) with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  unfold cutDen
  constructor
  · rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
  · rw [Nat.Coprime, Nat.gcd_comm]
    exact (Nat.prime_three.coprime_iff_not_dvd).mpr (fun hdvd => (by omega : (2 ^ circuitSteps w - 3 ^ circuitOdds w) % 3 ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd))

private theorem isCoprime_int_of_coprime_pow23 {d : ℕ} (hd2 : Nat.Coprime d 2) (hd3 : Nat.Coprime d 3)
    {n : ℤ} (hsm : oddCoprime3 n.natAbs = 1) : IsCoprime (d : ℤ) n := by
  obtain ⟨a, b, hab⟩ := oddCoprime3_decomp n.natAbs
  rw [hsm, mul_one] at hab
  have hcop_nat : Nat.Coprime d n.natAbs := by
    rw [hab]; exact (hd2.pow_right a).mul_right (hd3.pow_right b)
  have hcop_abs : IsCoprime (d : ℤ) (n.natAbs : ℤ) := by exact_mod_cast hcop_nat.isCoprime
  rcases Int.natAbs_eq n with hp | hn
  · rwa [← hp] at hcop_abs
  · rw [hn]; exact hcop_abs.neg_right

private theorem dvd_cancel_pow23 {d p2 p3 : ℕ} {E : ℤ}
    (hd2 : Nat.Coprime d 2) (hd3 : Nat.Coprime d 3) :
    (d : ℤ) ∣ (2 : ℤ) ^ p2 * (3 : ℤ) ^ p3 * E ↔ (d : ℤ) ∣ E := by
  have hcop : IsCoprime (d : ℤ) ((2 : ℤ) ^ p2 * (3 : ℤ) ^ p3) := by
    have hnat : Nat.Coprime d (2 ^ p2 * 3 ^ p3) := (hd2.pow_right p2).mul_right (hd3.pow_right p3)
    exact_mod_cast hnat.isCoprime
  constructor
  · exact hcop.dvd_of_dvd_mul_left
  · exact fun h => dvd_mul_of_dvd_right h _

/-- **Universal Smooth-Pair 1-Swap S-Unit Reduction (`u`-Form, Arbitrary Divisor `d ∣ D`):**
For ANY smooth seed circuits `s₁, s₂` (`oddCoprime3 |cocycleDet [s₁] [s₂]| = 1`), ANY positive-sign
word `w₀ = u ++ v = a ++ [c₁, c₂] ++ b` with `cocycleDet u (u ++ v) = 2^{Xu} 3^{Yu} cocycleDet [s₁] [s₂]`,
ANY adjacent swap `w₁ = a ++ [c₂, c₁] ++ b` (`{c₁, c₂} = {s₁, s₂}`), and ANY divisor `d ∣ cutDen w₁`:
`(d : ℤ) ∣ defectZ w₁ ↔ (d : ℤ) ∣ (2^{S(a) - p₂} * 3^{K(b) - p₃} * cutDenZ u + sgn * 2^{Xu - p₂} * 3^{Yu - p₃})`
where `p₂ = min (S a) Xu, p₃ = min (K b) Yu`. -/
theorem one_swap_smooth_pair_u_reduction {s₁ s₂ c₁ c₂ : Circuit} {u v a b : List Circuit}
    (hsmooth : oddCoprime3 (cocycleDet [s₁] [s₂]).natAbs = 1)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = s₁ ∧ c₂ = s₂) ∨ (c₁ = s₂ ∧ c₂ = s₁))
    (hK : 0 < circuitOdds (u ++ v)) (hS : 0 < circuitSteps (u ++ v))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    {Xu Yu : ℕ}
    (hdet_u : cocycleDet u (u ++ v) = (2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂]) :
    let w₁ := a ++ [c₂, c₁] ++ b
    let sgn : ℤ := if c₁ = s₁ then -1 else 1
    let p2 := min (circuitSteps a) Xu
    let p3 := min (circuitOdds b) Yu
    cutDen w₁ = cutDen (u ++ v) ∧
      ∀ d : ℕ, d ∣ cutDen w₁ →
        ((d : ℤ) ∣ defectZ w₁ ↔
          (d : ℤ) ∣ ((2 : ℤ) ^ (circuitSteps a - p2) * 3 ^ (circuitOdds b - p3) * cutDenZ u +
            sgn * ((2 : ℤ) ^ (Xu - p2) * 3 ^ (Yu - p3)))) := by
  intro w₁ sgn p2 p3
  have hK_eq : circuitOdds w₁ = circuitOdds (u ++ v) := by
    rw [heq]; simp only [w₁, odds_append]; simp [circuitOdds]; omega
  have hS_eq : circuitSteps w₁ = circuitSteps (u ++ v) := by
    rw [heq]; simp only [w₁, steps_append]; simp [circuitSteps]; omega
  have hD_eq : cutDen w₁ = cutDen (u ++ v) := by unfold cutDen; rw [hK_eq, hS_eq]
  refine ⟨hD_eq, fun d hdD => ?_⟩
  rw [hD_eq] at hdD
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three17 hK hS hlt
  have hd2 : Nat.Coprime d 2 := hcop2.coprime_dvd_left hdD
  have hd3 : Nat.Coprime d 3 := hcop3.coprime_dvd_left hdD
  have hD_cast : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hdDZ : (d : ℤ) ∣ cutDenZ (u ++ v) := by rw [← hD_cast]; exact Int.ofNat_dvd.mpr hdD
  have hcop_Δ : IsCoprime (d : ℤ) (cocycleDet [s₁] [s₂]) := isCoprime_int_of_coprime_pow23 hd2 hd3 hsmooth
  have hcop_pow : IsCoprime (d : ℤ) ((2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂]) := by
    have h23 : IsCoprime (d : ℤ) ((2 : ℤ) ^ Xu * 3 ^ Yu) := by
      have hnat : Nat.Coprime d (2 ^ Xu * 3 ^ Yu) := (hd2.pow_right Xu).mul_right (hd3.pow_right Yu)
      exact_mod_cast hnat.isCoprime
    exact h23.mul_right hcop_Δ
  have hdet_u' : defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u =
      (2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂] := hdet_u
  have hcop_Du : IsCoprime (d : ℤ) (cutDenZ u) := by
    have hcop_nat : Nat.Coprime d (cutDenZ u).natAbs := by
      set g := Nat.gcd d (cutDenZ u).natAbs
      have hgd : g ∣ d := Nat.gcd_dvd_left _ _
      have hgDZ : (g : ℤ) ∣ cutDenZ (u ++ v) := dvd_trans (Int.ofNat_dvd.mpr hgd) hdDZ
      have hgDu : (g : ℤ) ∣ cutDenZ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hg_rhs : (g : ℤ) ∣ (2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂] := by
        rw [← hdet_u']; exact dvd_sub (dvd_mul_of_dvd_right hgDZ _) (dvd_mul_of_dvd_right hgDu _)
      have hg_cop : IsCoprime (g : ℤ) ((2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂]) :=
        hcop_pow.of_isCoprime_of_dvd_left (Int.ofNat_dvd.mpr hgd)
      have hg1 : (g : ℤ) ∣ 1 := by
        obtain ⟨x, y, hxy⟩ := hg_cop
        have : (g : ℤ) ∣ x * (g : ℤ) + y * ((2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂]) :=
          dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hg_rhs _)
        rwa [hxy] at this
      exact Int.ofNat_dvd.mp hg1 |> Nat.dvd_one.mp
    have hca : IsCoprime (d : ℤ) ((cutDenZ u).natAbs : ℤ) := by exact_mod_cast hcop_nat.isCoprime
    rcases Int.natAbs_eq (cutDenZ u) with hp | hn
    · rwa [← hp] at hca
    · rw [hn]; exact hca.neg_right
  have hjump := defectZ_adjacent_swap a b c₁ c₂
  rw [← heq] at hjump
  have hcd_swap : cocycleDet [c₁] [c₂] = (-sgn) * cocycleDet [s₁] [s₂] := by
    rcases hswap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp only [sgn, h1, ↓reduceIte]; ring
    · rw [h1, h2]
      by_cases hs : s₂ = s₁
      · rw [hs]; simp only [cocycleDet_self]; ring
      · simp only [sgn, h1, hs, ↓reduceIte]; rw [cocycleDet_skew]; ring
  rw [hcd_swap] at hjump
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hfac_u : (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
      sgn * ((2 : ℤ) ^ Xu * 3 ^ Yu) =
      (2 : ℤ) ^ p2 * 3 ^ p3 * ((2 : ℤ) ^ (circuitSteps a - p2) * 3 ^ (circuitOdds b - p3) * cutDenZ u +
        sgn * ((2 : ℤ) ^ (Xu - p2) * 3 ^ (Yu - p3))) := by
    have h2a : (2 : ℤ) ^ circuitSteps a = (2 : ℤ) ^ p2 * (2 : ℤ) ^ (circuitSteps a - p2) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have h2x : (2 : ℤ) ^ Xu = (2 : ℤ) ^ p2 * (2 : ℤ) ^ (Xu - p2) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    have h3b : (3 : ℤ) ^ circuitOdds b = (3 : ℤ) ^ p3 * (3 : ℤ) ^ (circuitOdds b - p3) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have h3y : (3 : ℤ) ^ Yu = (3 : ℤ) ^ p3 * (3 : ℤ) ^ (Yu - p3) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    rw [h2a, h2x, h3b, h3y]; ring
  have halg : defectZ w₁ * cutDenZ u =
      defectZ u * cutDenZ (u ++ v) -
      sgn * cocycleDet [s₁] [s₂] *
        ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + sgn * ((2 : ℤ) ^ Xu * 3 ^ Yu)) := by
    linear_combination cutDenZ u * hjump - hdet_u' +
      cocycleDet [s₁] [s₂] * ((2 : ℤ) ^ Xu * 3 ^ Yu) * hsgn2
  have hcop_sΔ : IsCoprime (d : ℤ) (sgn * cocycleDet [s₁] [s₂]) := by
    dsimp only [sgn]; split_ifs
    · simpa using hcop_Δ.neg_right
    · simpa using hcop_Δ
  refine Iff.trans ?_ (dvd_cancel_pow23 (p2 := p2) (p3 := p3) hd2 hd3)
  rw [← hfac_u]
  constructor
  · intro hd
    have h1 : (d : ℤ) ∣ defectZ w₁ * cutDenZ u := dvd_mul_of_dvd_left hd _
    rw [halg] at h1
    have h2 : (d : ℤ) ∣ sgn * cocycleDet [s₁] [s₂] *
        ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u + sgn * ((2 : ℤ) ^ Xu * 3 ^ Yu)) := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hdDZ (defectZ u)) h1
      simpa using hsub
    exact hcop_sΔ.dvd_of_dvd_mul_left h2
  · intro hd
    have h1 : (d : ℤ) ∣ defectZ w₁ * cutDenZ u := by
      rw [halg]
      exact dvd_sub (dvd_mul_of_dvd_right hdDZ _) (dvd_mul_of_dvd_right hd _)
    exact hcop_Du.dvd_of_dvd_mul_right h1

/-- **Universal Smooth-Pair 1-Swap S-Unit Reduction (Dual `v`-Form, Arbitrary Divisor `d ∣ D`):**
Dual to `one_swap_smooth_pair_u_reduction` using `cocycleDet (u ++ v) v = 2^{Xv} 3^{Yv} cocycleDet [s₁] [s₂]`. -/
theorem one_swap_smooth_pair_v_reduction {s₁ s₂ c₁ c₂ : Circuit} {u v a b : List Circuit}
    (hsmooth : oddCoprime3 (cocycleDet [s₁] [s₂]).natAbs = 1)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = s₁ ∧ c₂ = s₂) ∨ (c₁ = s₂ ∧ c₂ = s₁))
    (hK : 0 < circuitOdds (u ++ v)) (hS : 0 < circuitSteps (u ++ v))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    {Xv Yv : ℕ}
    (hdet_v : cocycleDet (u ++ v) v = (2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂]) :
    let w₁ := a ++ [c₂, c₁] ++ b
    let sgn : ℤ := if c₁ = s₁ then -1 else 1
    let q2 := min (circuitSteps a) Xv
    let q3 := min (circuitOdds b) Yv
    cutDen w₁ = cutDen (u ++ v) ∧
      ∀ d : ℕ, d ∣ cutDen w₁ →
        ((d : ℤ) ∣ defectZ w₁ ↔
          (d : ℤ) ∣ ((2 : ℤ) ^ (circuitSteps a - q2) * 3 ^ (circuitOdds b - q3) * cutDenZ v -
            sgn * ((2 : ℤ) ^ (Xv - q2) * 3 ^ (Yv - q3)))) := by
  intro w₁ sgn q2 q3
  have hK_eq : circuitOdds w₁ = circuitOdds (u ++ v) := by
    rw [heq]; simp only [w₁, odds_append]; simp [circuitOdds]; omega
  have hS_eq : circuitSteps w₁ = circuitSteps (u ++ v) := by
    rw [heq]; simp only [w₁, steps_append]; simp [circuitSteps]; omega
  have hD_eq : cutDen w₁ = cutDen (u ++ v) := by unfold cutDen; rw [hK_eq, hS_eq]
  refine ⟨hD_eq, fun d hdD => ?_⟩
  rw [hD_eq] at hdD
  obtain ⟨hcop2, hcop3⟩ := cutDen_coprime_two_three17 hK hS hlt
  have hd2 : Nat.Coprime d 2 := hcop2.coprime_dvd_left hdD
  have hd3 : Nat.Coprime d 3 := hcop3.coprime_dvd_left hdD
  have hD_cast : (cutDen (u ++ v) : ℤ) = cutDenZ (u ++ v) := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hdDZ : (d : ℤ) ∣ cutDenZ (u ++ v) := by rw [← hD_cast]; exact Int.ofNat_dvd.mpr hdD
  have hcop_Δ : IsCoprime (d : ℤ) (cocycleDet [s₁] [s₂]) := isCoprime_int_of_coprime_pow23 hd2 hd3 hsmooth
  have hcop_pow : IsCoprime (d : ℤ) ((2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂]) := by
    have h23 : IsCoprime (d : ℤ) ((2 : ℤ) ^ Xv * 3 ^ Yv) := by
      have hnat : Nat.Coprime d (2 ^ Xv * 3 ^ Yv) := (hd2.pow_right Xv).mul_right (hd3.pow_right Yv)
      exact_mod_cast hnat.isCoprime
    exact h23.mul_right hcop_Δ
  have hdet_v' : defectZ (u ++ v) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      (2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂] := hdet_v
  have hcop_Dv : IsCoprime (d : ℤ) (cutDenZ v) := by
    have hcop_nat : Nat.Coprime d (cutDenZ v).natAbs := by
      set g := Nat.gcd d (cutDenZ v).natAbs
      have hgd : g ∣ d := Nat.gcd_dvd_left _ _
      have hgDZ : (g : ℤ) ∣ cutDenZ (u ++ v) := dvd_trans (Int.ofNat_dvd.mpr hgd) hdDZ
      have hgDv : (g : ℤ) ∣ cutDenZ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hg_rhs : (g : ℤ) ∣ (2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂] := by
        rw [← hdet_v']; exact dvd_sub (dvd_mul_of_dvd_right hgDv _) (dvd_mul_of_dvd_right hgDZ _)
      have hg_cop : IsCoprime (g : ℤ) ((2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂]) :=
        hcop_pow.of_isCoprime_of_dvd_left (Int.ofNat_dvd.mpr hgd)
      have hg1 : (g : ℤ) ∣ 1 := by
        obtain ⟨x, y, hxy⟩ := hg_cop
        have : (g : ℤ) ∣ x * (g : ℤ) + y * ((2 : ℤ) ^ Xv * 3 ^ Yv * cocycleDet [s₁] [s₂]) :=
          dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hg_rhs _)
        rwa [hxy] at this
      exact Int.ofNat_dvd.mp hg1 |> Nat.dvd_one.mp
    have hca : IsCoprime (d : ℤ) ((cutDenZ v).natAbs : ℤ) := by exact_mod_cast hcop_nat.isCoprime
    rcases Int.natAbs_eq (cutDenZ v) with hp | hn
    · rwa [← hp] at hca
    · rw [hn]; exact hca.neg_right
  have hjump := defectZ_adjacent_swap a b c₁ c₂
  rw [← heq] at hjump
  have hcd_swap : cocycleDet [c₁] [c₂] = (-sgn) * cocycleDet [s₁] [s₂] := by
    rcases hswap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; simp only [sgn, h1, ↓reduceIte]; ring
    · rw [h1, h2]
      by_cases hs : s₂ = s₁
      · rw [hs]; simp only [cocycleDet_self]; ring
      · simp only [sgn, h1, hs, ↓reduceIte]; rw [cocycleDet_skew]; ring
  rw [hcd_swap] at hjump
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hfac_v : (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v -
      sgn * ((2 : ℤ) ^ Xv * 3 ^ Yv) =
      (2 : ℤ) ^ q2 * 3 ^ q3 * ((2 : ℤ) ^ (circuitSteps a - q2) * 3 ^ (circuitOdds b - q3) * cutDenZ v -
        sgn * ((2 : ℤ) ^ (Xv - q2) * 3 ^ (Yv - q3))) := by
    have h2a : (2 : ℤ) ^ circuitSteps a = (2 : ℤ) ^ q2 * (2 : ℤ) ^ (circuitSteps a - q2) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have h2x : (2 : ℤ) ^ Xv = (2 : ℤ) ^ q2 * (2 : ℤ) ^ (Xv - q2) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    have h3b : (3 : ℤ) ^ circuitOdds b = (3 : ℤ) ^ q3 * (3 : ℤ) ^ (circuitOdds b - q3) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_left _ _)]
    have h3y : (3 : ℤ) ^ Yv = (3 : ℤ) ^ q3 * (3 : ℤ) ^ (Yv - q3) := by
      rw [← pow_add, Nat.add_sub_of_le (min_le_right _ _)]
    rw [h2a, h2x, h3b, h3y]; ring
  have halg : defectZ w₁ * cutDenZ v =
      defectZ v * cutDenZ (u ++ v) -
      sgn * cocycleDet [s₁] [s₂] *
        ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v - sgn * ((2 : ℤ) ^ Xv * 3 ^ Yv)) := by
    linear_combination cutDenZ v * hjump + hdet_v' -
      cocycleDet [s₁] [s₂] * ((2 : ℤ) ^ Xv * 3 ^ Yv) * hsgn2
  have hcop_sΔ : IsCoprime (d : ℤ) (sgn * cocycleDet [s₁] [s₂]) := by
    dsimp only [sgn]; split_ifs
    · simpa using hcop_Δ.neg_right
    · simpa using hcop_Δ
  refine Iff.trans ?_ (dvd_cancel_pow23 (p2 := q2) (p3 := q3) hd2 hd3)
  rw [← hfac_v]
  constructor
  · intro hd
    have h1 : (d : ℤ) ∣ defectZ w₁ * cutDenZ v := dvd_mul_of_dvd_left hd _
    rw [halg] at h1
    have h2 : (d : ℤ) ∣ sgn * cocycleDet [s₁] [s₂] *
        ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v - sgn * ((2 : ℤ) ^ Xv * 3 ^ Yv)) := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hdDZ (defectZ v)) h1
      simpa using hsub
    exact hcop_sΔ.dvd_of_dvd_mul_left h2
  · intro hd
    have h1 : (d : ℤ) ∣ defectZ w₁ * cutDenZ v := by
      rw [halg]
      exact dvd_sub (dvd_mul_of_dvd_right hdDZ _) (dvd_mul_of_dvd_right hd _)
    exact hcop_Dv.dvd_of_dvd_mul_right h1

/-- **2-Term S-Unit Reduction When `|cutDenZ u| = 1`:**
Whenever `cutDenZ u = 1` or `cutDenZ u = -1` (e.g., `u = [⟨1, 1⟩]` or `u = [⟨2, 1⟩]`),
`(d : ℤ) ∣ defectZ w₁` reduces directly to a pure 2-term `{2, 3}` S-unit divisibility
`d ∣ (2^p ± 3^q)` or `d ∣ (2^p * 3^q ± 1)`! -/
theorem one_swap_unit_det_sunit_reduction {s₁ s₂ c₁ c₂ : Circuit} {u v a b : List Circuit}
    (hsmooth : oddCoprime3 (cocycleDet [s₁] [s₂]).natAbs = 1)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = s₁ ∧ c₂ = s₂) ∨ (c₁ = s₂ ∧ c₂ = s₁))
    (hK : 0 < circuitOdds (u ++ v)) (hS : 0 < circuitSteps (u ++ v))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    {Xu Yu : ℕ}
    (hdet_u : cocycleDet u (u ++ v) = (2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [s₁] [s₂])
    (_hunit : cutDenZ u = 1 ∨ cutDenZ u = -1) :
    let w₁ := a ++ [c₂, c₁] ++ b
    let sgn : ℤ := if c₁ = s₁ then -1 else 1
    let p2 := min (circuitSteps a) Xu
    let p3 := min (circuitOdds b) Yu
    ∀ d : ℕ, d ∣ cutDen w₁ →
      ((d : ℤ) ∣ defectZ w₁ ↔
        (d : ℤ) ∣ (cutDenZ u * ((2 : ℤ) ^ (circuitSteps a - p2) * 3 ^ (circuitOdds b - p3)) +
          sgn * ((2 : ℤ) ^ (Xu - p2) * 3 ^ (Yu - p3)))) := by
  intro w₁ sgn p2 p3 d hdD
  have ⟨_, hred⟩ := one_swap_smooth_pair_u_reduction hsmooth heq hswap hK hS hlt hdet_u
  have h1 := hred d hdD
  have hre : (2 : ℤ) ^ (circuitSteps a - p2) * 3 ^ (circuitOdds b - p3) * cutDenZ u +
      sgn * ((2 : ℤ) ^ (Xu - p2) * 3 ^ (Yu - p3)) =
      cutDenZ u * ((2 : ℤ) ^ (circuitSteps a - p2) * 3 ^ (circuitOdds b - p3)) +
      sgn * ((2 : ℤ) ^ (Xu - p2) * 3 ^ (Yu - p3)) := by ring
  dsimp only [w₁, sgn, p2, p3] at h1 hre ⊢
  rwa [hre] at h1

/-- Helper: if a prime `p ≥ 5` divides `q`, then `p * A ± 2^a * 3^b ≠ 0`! -/
private theorem prime_add_pow23_ne_zero {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (A : ℤ) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (a b : ℕ) :
    (p : ℤ) * A + sgn * ((2 : ℤ) ^ a * 3 ^ b) ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (2 : ℤ) ^ a * 3 ^ b := by
    rcases hsgn with rfl | rfl
    · refine ⟨-A, by linarith⟩
    · refine ⟨A, by linarith⟩
  have hdvd_nat : p ∣ 2 ^ a * 3 ^ b := by exact_mod_cast hdvd
  have hc2 : Nat.Coprime p 2 :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hc3 : Nat.Coprime p 3 :=
    (hp.coprime_iff_not_dvd).mpr (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  have hc : Nat.Coprime p (2 ^ a * 3 ^ b) := (hc2.pow_right a).mul_right (hc3.pow_right b)
  have hp1 : p ∣ 1 := hc.dvd_of_dvd_mul_left (by simpa using hdvd_nat)
  exact hp.ne_one (Nat.dvd_one.mp hp1)

private theorem not_dvd_of_ne_zero_of_abs_lt {D : ℕ} {E : ℤ}
    (hne : E ≠ 0) (hlt : |E| < (D : ℤ)) : ¬ ((D : ℤ) ∣ E) := by
  intro hdvd
  have hdvd_abs : (D : ℤ) ∣ |E| := by
    rcases abs_choice E with h | h
    · rwa [h]
    · rw [h]; exact dvd_neg.mpr hdvd
  have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
  linarith

/-- Helper: transfer cycle non-divisibility across arbitrary cyclic rotation and periodic power `r ≥ 1`. -/
private theorem no_cycle_of_cutDen_not_dvd_defectZ {w₁ w₁_rot : List Circuit} {a' b' : List Circuit}
    {r x : ℕ} (hr : 1 ≤ r) (hv : ValidWord w₁) (hne : w₁ ≠ [])
    (heq : w₁ = a' ++ b') (hrot : w₁_rot = b' ++ a')
    (hndvd : ¬ ((cutDen w₁ : ℤ) ∣ defectZ w₁))
    (hp : CircuitPath x (wordPow w₁_rot r) x) : False := by
  have hv_rot : ValidWord w₁_rot := by
    intro c hc; rw [hrot] at hc
    exact hv c (by rw [heq]; simp only [List.mem_append] at hc ⊢; exact hc.symm)
  have hne_rot : w₁_rot ≠ [] := by
    intro hnil; rw [hrot] at hnil
    obtain ⟨hb, ha⟩ := List.append_eq_nil_iff.mp hnil
    rw [ha, hb] at heq; exact hne heq
  obtain ⟨hlt_rot, hdvd_rot, -⟩ := power_cycle_descends hr hv_rot hne_rot hp
  have hK_eq : circuitOdds w₁ = circuitOdds w₁_rot := by
    rw [heq, hrot, odds_append, odds_append, Nat.add_comm]
  have hS_eq : circuitSteps w₁ = circuitSteps w₁_rot := by
    rw [heq, hrot, steps_append, steps_append, Nat.add_comm]
  have hlt : 3 ^ circuitOdds w₁ < 2 ^ circuitSteps w₁ := by rwa [hK_eq, hS_eq]
  have hD_eq : cutDen w₁_rot = cutDen w₁ := by unfold cutDen; rw [hK_eq, hS_eq]
  rw [hD_eq] at hdvd_rot
  have hKpos : 0 < circuitOdds w₁ := by
    cases hw : w₁ with
    | nil => exact absurd hw hne
    | cons c rest => have := (hv c (by rw [hw]; simp)).1; simp [circuitOdds]; omega
  have hSpos : 0 < circuitSteps w₁ := by
    cases hw : w₁ with
    | nil => exact absurd hw hne
    | cons c rest => have := (hv c (by rw [hw]; simp)).1; simp [circuitSteps]; omega
  obtain ⟨hcop2, _⟩ := cutDen_coprime_two_three17 hKpos hSpos hlt
  have hD_cast : (cutDen w₁ : ℤ) = cutDenZ w₁ := by
    unfold cutDen cutDenZ; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hrot_id := defectZ_rotate_identity a' b'
  rw [← heq, ← hrot, ← hD_cast] at hrot_id
  have hdvd_2 : (cutDen w₁ : ℤ) ∣ (2 : ℤ) ^ circuitSteps b' * defectZ w₁ := by
    rw [hrot_id]
    exact dvd_add (dvd_mul_of_dvd_right hdvd_rot _) (dvd_mul_right _ _)
  have hcop_2b : IsCoprime (cutDen w₁ : ℤ) ((2 : ℤ) ^ circuitSteps b') := by
    exact_mod_cast (hcop2.pow_right (circuitSteps b')).isCoprime
  exact hndvd (hcop_2b.dvd_of_dvd_mul_left hdvd_2)

private theorem wordPow_valid {u : List Circuit} (hv : ValidWord u) (m : ℕ) : ValidWord (wordPow u m) := by
  induction m with
  | zero => intro c hc; simp [wordPow] at hc
  | succ m ih =>
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hv c h1
    · exact ih c h2

private theorem valid_pair_11_21 : ValidWord [⟨1, 1⟩, ⟨2, 1⟩] := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem valid_triple_11_11_21 : ValidWord [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩] := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem cocycleDet_left_iter (u v : List Circuit) :
    ∀ m : ℕ, cocycleDet u (wordPow u m ++ v) = (2 : ℤ) ^ (m * circuitSteps u) * cocycleDet u v := by
  intro m
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    change cocycleDet u ((u ++ wordPow u m) ++ v) = _
    rw [List.append_assoc, cocycleDet_append_right, ih,
      show (m + 1) * circuitSteps u = circuitSteps u + m * circuitSteps u by ring, pow_add]
    ring

private theorem cocycleDet_right_iter (u v : List Circuit) :
    ∀ m : ℕ, cocycleDet (u ++ wordPow v m) v = (3 : ℤ) ^ (m * circuitOdds v) * cocycleDet u v := by
  intro m
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    have hpow : wordPow v (m + 1) = wordPow v m ++ v := by
      clear ih
      induction m with
      | zero => simp [wordPow]
      | succ m ih' => change v ++ wordPow v (m + 1) = (v ++ wordPow v m) ++ v; rw [ih', List.append_assoc]
    rw [hpow, ← List.append_assoc, cocycleDet_append_left, ih,
      show (m + 1) * circuitOdds v = circuitOdds v + m * circuitOdds v by ring, pow_add]
    ring

private theorem wordPow_succ_right (v : List Circuit) (m : ℕ) :
    wordPow v (m + 1) = wordPow v m ++ v := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    change v ++ wordPow v (m + 1) = (v ++ wordPow v m) ++ v
    rw [ih, List.append_assoc]

private theorem wordPow_last_two_ne_swap {c₁ c₂ : Circuit} (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    ∀ m : ℕ, ∀ a b : List Circuit,
      wordPow [⟨1, 1⟩, ⟨2, 1⟩] (m + 1) ++ [⟨2, 1⟩] = a ++ [c₁, c₂] ++ b → b ≠ [] := by
  intro m a b heq hnil
  subst hnil
  simp only [List.append_nil] at heq
  have hlast : (wordPow ([⟨1, 1⟩, ⟨2, 1⟩] : List Circuit) (m + 1) ++ ([⟨2, 1⟩] : List Circuit)).reverse =
      (a ++ [c₁, c₂]).reverse :=
    congrArg List.reverse heq
  rw [wordPow_succ_right] at hlast
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hlast
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hlast

private theorem pow_lt_of_step {a₀ b₀ da db : ℕ}
    (h0 : 3 ^ a₀ < 2 ^ b₀) (hstep : 3 ^ da ≤ 2 ^ db) (n : ℕ) :
    3 ^ (da * n + a₀) < 2 ^ (db * n + b₀) := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have h3 : 3 ^ (da * (k + 1) + a₀) = 3 ^ (da * k + a₀) * 3 ^ da := by
      rw [show da * (k + 1) + a₀ = (da * k + a₀) + da by ring, pow_add]
    have h2 : 2 ^ (db * (k + 1) + b₀) = 2 ^ (db * k + b₀) * 2 ^ db := by
      rw [show db * (k + 1) + b₀ = (db * k + b₀) + db by ring, pow_add]
    rw [h3, h2]
    calc 3 ^ (da * k + a₀) * 3 ^ da
        < 2 ^ (db * k + b₀) * 3 ^ da := Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ 2 ^ (db * k + b₀) * 2 ^ db := Nat.mul_le_mul_left _ hstep

private theorem mul_pow_le_of_step {C₁ C₂ a₀ b₀ da db : ℕ}
    (h0 : C₁ * 3 ^ a₀ ≤ C₂ * 2 ^ b₀) (hstep : 3 ^ da ≤ 2 ^ db) (n : ℕ) :
    C₁ * 3 ^ (da * n + a₀) ≤ C₂ * 2 ^ (db * n + b₀) := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have h3 : 3 ^ (da * (k + 1) + a₀) = 3 ^ (da * k + a₀) * 3 ^ da := by
      rw [show da * (k + 1) + a₀ = (da * k + a₀) + da by ring, pow_add]
    have h2 : 2 ^ (db * (k + 1) + b₀) = 2 ^ (db * k + b₀) * 2 ^ db := by
      rw [show db * (k + 1) + b₀ = (db * k + b₀) + db by ring, pow_add]
    rw [h3, h2]
    calc C₁ * (3 ^ (da * k + a₀) * 3 ^ da)
        = (C₁ * 3 ^ (da * k + a₀)) * 3 ^ da := by ring
      _ ≤ (C₂ * 2 ^ (db * k + b₀)) * 3 ^ da := Nat.mul_le_mul_right _ ih
      _ ≤ (C₂ * 2 ^ (db * k + b₀)) * 2 ^ db := Nat.mul_le_mul_left _ hstep
      _ = C₂ * (2 ^ (db * k + b₀) * 2 ^ db) := by ring

private theorem abs_add_pm_le {A B s : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : s = 1 ∨ s = -1) :
    |A + s * B| ≤ A + B := by
  rcases hs with rfl | rfl
  · simp [abs_of_nonneg (add_nonneg hA hB)]
  · calc |A + (-1) * B| ≤ |A| + |(-1) * B| := abs_add_le _ _
      _ = A + B := by rw [abs_of_nonneg hA, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hB]

private theorem circuitSteps_le_two_mul_odds_of_11_21 :
    ∀ l : List Circuit, (∀ c ∈ l, c = ⟨1, 1⟩ ∨ c = ⟨2, 1⟩) →
      circuitSteps l ≤ 2 * circuitOdds l
  | [], _ => by simp [circuitSteps, circuitOdds]
  | c :: rest, hmem => by
    have hc := hmem c (by simp)
    have hrest := circuitSteps_le_two_mul_odds_of_11_21 rest (fun c' hc' => hmem c' (by simp [hc']))
    simp only [circuitSteps, circuitOdds, List.map_cons, List.sum_cons] at hrest ⊢
    rcases hc with rfl | rfl <;> dsimp only <;> omega

private theorem oddCoprime3_det_11_21 :
    oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 1 := by
  have hval : (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 2 ^ 1 * 3 ^ 1 * 1 := by decide
  rw [hval, oddCoprime3_mul_two_three_pow, oddCoprime3_one]

private theorem valid_swap_word {w₀ a b : List Circuit} {c₁ c₂ : Circuit}
    (hv : ValidWord w₀) (heq : w₀ = a ++ [c₁, c₂] ++ b) : ValidWord (a ++ [c₂, c₁] ++ b) := by
  intro c hc
  apply hv c
  rw [heq]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

/-- **Pillar 3 Flagship — Family A All-`m` 1-Swap Almost-Christoffel Exclusion (ZERO Floor, ZERO Baker!):**
Let `w₀(m) = [(1,1),(2,1)]^{m+1} ++ [(2,1)]` (whose `m = 1` member is Wave 16B's `3n + 233` witness!).
For ALL `m ≥ 0`, EVERY adjacent swap `w₁ = a ++ [c₂, c₁] ++ b` of `w₀(m)` (`{c₁, c₂} = {(1,1),(2,1)}`),
EVERY cyclic rotation `w₁_rot` of `w₁`, and EVERY periodic power `r ≥ 1`,
NO positive Collatz (`3n + 1`) cycle exists on `wordPow w₁_rot r`! -/
theorem one_swap_left_family_no_cycle (m : ℕ) {a b a' b' : List Circuit} {c₁ c₂ : Circuit} {r x : ℕ}
    (hr : 1 ≤ r)
    (heq : wordPow [⟨1, 1⟩, ⟨2, 1⟩] (m + 1) ++ [⟨2, 1⟩] = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b')
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
  let v : List Circuit := wordPow u m ++ [⟨2, 1⟩]
  let w₁ : List Circuit := a ++ [c₂, c₁] ++ b
  have huv_eq : u ++ v = wordPow u (m + 1) ++ [⟨2, 1⟩] := by simp [v, wordPow, List.append_assoc]
  have heq' : u ++ v = a ++ [c₁, c₂] ++ b := huv_eq.trans heq
  have hv_w0 : ValidWord (u ++ v) := by
    rw [huv_eq]; intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · exact wordPow_valid valid_pair_11_21 (m + 1) c h1
    · simp at h2; subst h2; exact ⟨by decide, by decide⟩
  have hv_w1 : ValidWord w₁ := valid_swap_word hv_w0 heq'
  have hne_w1 : w₁ ≠ [] := by simp [w₁]
  have hK_uv : circuitOdds (u ++ v) = 3 * m + 5 := by
    rw [huv_eq, odds_append, odds_wordPow]
    simp only [u, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hS_uv : circuitSteps (u ++ v) = 5 * m + 8 := by
    rw [huv_eq, steps_append, steps_wordPow]
    simp only [u, circuitSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hlt_uv : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    rw [hK_uv, hS_uv]
    exact pow_lt_of_step (a₀ := 5) (b₀ := 8) (da := 3) (db := 5) (by norm_num) (by norm_num) m
  have hdet_u : cocycleDet u (u ++ v) = (2 : ℤ) ^ (5 * (m + 1)) * 3 ^ 2 * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by
    rw [huv_eq, cocycleDet_left_iter u [⟨2, 1⟩] (m + 1)]
    have hSu : circuitSteps u = 5 := by decide
    have hbase : cocycleDet u [⟨2, 1⟩] = (3 : ℤ) ^ 2 * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by decide
    rw [hSu, hbase]; ring
  have hsm : oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 1 := oddCoprime3_det_11_21
  obtain ⟨hD_eq, hred_all⟩ := one_swap_smooth_pair_u_reduction hsm heq' hswap (by omega) (by omega) hlt_uv hdet_u
  have hred := hred_all (cutDen w₁) (dvd_refl _)
  apply no_cycle_of_cutDen_not_dvd_defectZ hr hv_w1 hne_w1 hrot rfl _ hp
  rw [hred, hD_eq]
  -- Simplify reduced expression! Every real swap in w₀(m) has b ≠ [] and last(b) = (2,1), so Kb ≥ 2, Sa ≤ 5m + 3!
  have hb_ne : b ≠ [] := wordPow_last_two_ne_swap hswap m a b heq
  have hb_last : ∃ b_pre, b = b_pre ++ [⟨2, 1⟩] := by
    have hrev := congrArg List.reverse heq
    cases hbr : b.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hbr) hb_ne
    | cons last rest =>
      rw [List.reverse_append, List.reverse_append, hbr] at hrev
      have hlast_eq : last = ⟨2, 1⟩ := by simp [List.reverse_cons] at hrev; exact hrev.1.symm
      subst hlast_eq
      refine ⟨rest.reverse, ?_⟩
      have := congrArg List.reverse hbr
      simpa [List.reverse_cons] using this
  obtain ⟨b_pre, hb_eq⟩ := hb_last
  have hKb_ge2 : 2 ≤ circuitOdds b := by
    rw [hb_eq, odds_append]; simp [circuitOdds]
  have hswap_S : circuitSteps [c₁, c₂] = 5 := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hswap_K : circuitOdds [c₁, c₂] = 3 := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hSa_le : circuitSteps a ≤ 5 * m + 3 := by
    have hs := congrArg circuitSteps heq'
    rw [hS_uv, steps_append, steps_append, hswap_S] at hs; omega
  have hKb_le : circuitOdds b ≤ 3 * m + 2 := by
    have hk := congrArg circuitOdds heq'
    rw [hK_uv, odds_append, odds_append, hswap_K] at hk; omega
  have hDu : cutDenZ u = 5 := by decide
  have hp2 : min (circuitSteps a) (5 * (m + 1)) = circuitSteps a := min_eq_left (by omega)
  have hp3 : min (circuitOdds b) 2 = 2 := min_eq_right hKb_ge2
  simp only [hp2, hp3, Nat.sub_self, pow_zero, one_mul, mul_one, hDu]
  -- Case split m = 0 (finite check) vs m ≥ 1 (all-m size bound 0 < |E| < D!)
  cases m with
  | zero =>
    have hSa0 : circuitSteps a ≤ 3 := by omega
    have hKb0 : circuitOdds b = 2 := by omega
    have hD0 : cutDen (u ++ v) = 13 := by unfold cutDen; rw [hK_uv, hS_uv]; norm_num
    rw [hD0, hKb0]
    -- a must be [] (since every circuit has steps ≥ 2 and a ++ [c1,c2] ++ b has steps 8, steps b ≥ 3)
    have hSb_ge3 : 3 ≤ circuitSteps b := by rw [hb_eq, steps_append]; simp [circuitSteps]
    have hSa_zero : circuitSteps a = 0 := by
      have hs := congrArg circuitSteps heq'
      rw [hS_uv, steps_append, steps_append, hswap_S] at hs; omega
    rw [hSa_zero]
    split_ifs <;> norm_num
  | succ m' =>
    set sgn : ℤ := if c₁ = ⟨1, 1⟩ then -1 else 1
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    set E : ℤ := (3 : ℤ) ^ (circuitOdds b - 2) * 5 + sgn * (2 : ℤ) ^ (5 * (m' + 1 + 1) - circuitSteps a)
    have hE_ne : E ≠ 0 := by
      have hne := prime_add_pow23_ne_zero (p := 5) (by norm_num) (by norm_num) (by norm_num)
        ((3 : ℤ) ^ (circuitOdds b - 2)) sgn hsgn (5 * (m' + 1 + 1) - circuitSteps a) 0
      simpa [E, mul_comm] using hne
    -- Prove |E| < cutDen (u ++ v) using 8192 * |E| < 8192 * D!
    have hratio : 8192 * 3 ^ (3 * (m' + 1) + 5) ≤ 6561 * 2 ^ (5 * (m' + 1) + 8) := by
      have h := mul_pow_le_of_step (C₁ := 8192) (C₂ := 6561) (a₀ := 8) (b₀ := 13) (da := 3) (db := 5)
        (by norm_num) (by norm_num) m'
      rwa [show 3 * m' + 8 = 3 * (m' + 1) + 5 by omega,
           show 5 * m' + 13 = 5 * (m' + 1) + 8 by omega] at h
    have h3bound : 243 * 3 ^ (circuitOdds b - 2) ≤ 3 ^ (3 * (m' + 1) + 5) := by
      have h1 : 3 ^ (circuitOdds b - 2) ≤ 3 ^ (3 * (m' + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 243 * 3 ^ (circuitOdds b - 2) ≤ 243 * 3 ^ (3 * (m' + 1)) := Nat.mul_le_mul_left 243 h1
        _ = 3 ^ (3 * (m' + 1) + 5) := by rw [pow_add]; ring
    have h2bound : 8 * 2 ^ (5 * (m' + 1 + 1) - circuitSteps a) ≤ 2 ^ (5 * (m' + 1) + 8) := by
      have h1 : 2 ^ (5 * (m' + 1 + 1) - circuitSteps a) ≤ 2 ^ (5 * (m' + 1) + 5) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 8 * 2 ^ (5 * (m' + 1 + 1) - circuitSteps a) ≤ 8 * 2 ^ (5 * (m' + 1) + 5) := Nat.mul_le_mul_left 8 h1
        _ = 2 ^ (5 * (m' + 1) + 8) := by rw [show 5 * (m' + 1) + 8 = (5 * (m' + 1) + 5) + 3 by omega, pow_add]; ring
    have hE_lt : |E| < (cutDen (u ++ v) : ℤ) := by
      have habs : |E| ≤ (3 : ℤ) ^ (circuitOdds b - 2) * 5 + (2 : ℤ) ^ (5 * (m' + 1 + 1) - circuitSteps a) :=
        abs_add_pm_le (by positivity) (by positivity) hsgn
      have hD_Z : (cutDen (u ++ v) : ℤ) = (2 : ℤ) ^ (5 * (m' + 1) + 8) - 3 ^ (3 * (m' + 1) + 5) := by
        unfold cutDen; rw [hK_uv, hS_uv, Nat.cast_sub (by rw [← hK_uv, ← hS_uv]; exact hlt_uv.le)]; push_cast; rfl
      have hratioZ : (8192 : ℤ) * 3 ^ (3 * (m' + 1) + 5) ≤ 6561 * 2 ^ (5 * (m' + 1) + 8) := by exact_mod_cast hratio
      have h3Z : (243 : ℤ) * 3 ^ (circuitOdds b - 2) ≤ 3 ^ (3 * (m' + 1) + 5) := by exact_mod_cast h3bound
      have h2Z : (8 : ℤ) * 2 ^ (5 * (m' + 1 + 1) - circuitSteps a) ≤ 2 ^ (5 * (m' + 1) + 8) := by exact_mod_cast h2bound
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (5 * (m' + 1) + 8) := by positivity
      linarith
    exact not_dvd_of_ne_zero_of_abs_lt hE_ne hE_lt

private theorem familyB_first_two_ne_swap {c₁ c₂ : Circuit}
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    ∀ m : ℕ, ∀ a b : List Circuit,
      [⟨1, 1⟩] ++ wordPow [⟨1, 1⟩, ⟨2, 1⟩] (m + 1) = a ++ [c₁, c₂] ++ b → a ≠ [] := by
  intro m a b heq hnil
  subst hnil
  change [⟨1, 1⟩] ++ ([⟨1, 1⟩, ⟨2, 1⟩] ++ wordPow [⟨1, 1⟩, ⟨2, 1⟩] m) = [c₁, c₂] ++ b at heq
  simp only [List.cons_append, List.nil_append] at heq
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at heq

/-- **Pillar 3 Flagship — Family B All-`m` 1-Swap Almost-Christoffel Exclusion (Dual `v`-Form, ZERO Floor, ZERO Baker!):**
Let `w₀(m) = [(1,1)] ++ [(1,1),(2,1)]^{m+1}`. For ALL `m ≥ 0`, EVERY adjacent swap `w₁` of `w₀(m)`,
EVERY cyclic rotation, and EVERY periodic power `r ≥ 1`, NO positive Collatz cycle exists! -/
theorem one_swap_right_family_no_cycle (m : ℕ) {a b a' b' : List Circuit} {c₁ c₂ : Circuit} {r x : ℕ}
    (hr : 1 ≤ r)
    (heq : [⟨1, 1⟩] ++ wordPow [⟨1, 1⟩, ⟨2, 1⟩] (m + 1) = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b')
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  let v : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
  let u : List Circuit := [⟨1, 1⟩] ++ wordPow v m
  let w₁ : List Circuit := a ++ [c₂, c₁] ++ b
  have hpow_v : wordPow v (m + 1) = wordPow v m ++ v := by
    clear hp hrot hswap heq
    induction m with
    | zero => simp [wordPow]
    | succ m ih => change v ++ wordPow v (m + 1) = (v ++ wordPow v m) ++ v; rw [ih, List.append_assoc]
  have huv_eq : u ++ v = [⟨1, 1⟩] ++ wordPow v (m + 1) := by simp [u, hpow_v]
  have heq' : u ++ v = a ++ [c₁, c₂] ++ b := huv_eq.trans heq
  have hv_w0 : ValidWord (u ++ v) := by
    rw [huv_eq]; intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · simp at h1; subst h1; exact ⟨by decide, by decide⟩
    · exact wordPow_valid valid_pair_11_21 (m + 1) c h2
  have hv_w1 : ValidWord w₁ := valid_swap_word hv_w0 heq'
  have hne_w1 : w₁ ≠ [] := by simp [w₁]
  have hK_uv : circuitOdds (u ++ v) = 3 * m + 4 := by
    rw [huv_eq, odds_append, odds_wordPow]
    simp only [v, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hS_uv : circuitSteps (u ++ v) = 5 * m + 7 := by
    rw [huv_eq, steps_append, steps_wordPow]
    simp only [v, circuitSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hlt_uv : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    rw [hK_uv, hS_uv]
    exact pow_lt_of_step (a₀ := 4) (b₀ := 7) (da := 3) (db := 5) (by norm_num) (by norm_num) m
  have hdet_v : cocycleDet (u ++ v) v = (2 : ℤ) ^ 2 * 3 ^ (3 * (m + 1)) * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by
    rw [huv_eq, cocycleDet_right_iter [⟨1, 1⟩] v (m + 1)]
    have hKv : circuitOdds v = 3 := by decide
    have hbase : cocycleDet [⟨1, 1⟩] v = (2 : ℤ) ^ 2 * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by decide
    rw [hKv, hbase]; ring
  have hsm : oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 1 := oddCoprime3_det_11_21
  obtain ⟨hD_eq, hred_all⟩ := one_swap_smooth_pair_v_reduction hsm heq' hswap (by omega) (by omega) hlt_uv hdet_v
  have hred := hred_all (cutDen w₁) (dvd_refl _)
  apply no_cycle_of_cutDen_not_dvd_defectZ hr hv_w1 hne_w1 hrot rfl _ hp
  rw [hred, hD_eq]
  -- Every real swap has a ≠ [] with first element (1,1), so Sa ≥ 2 and Kb ≤ 3m + 1 < 3(m+1)!
  have ha_ne : a ≠ [] := familyB_first_two_ne_swap hswap m a b heq
  have hSa_ge2 : 2 ≤ circuitSteps a := by
    cases ha : a with
    | nil => exact absurd ha ha_ne
    | cons c rest =>
      have hc : c ∈ u ++ v := by rw [heq', ha]; simp
      have hvc := hv_w0 c hc
      simp only [circuitSteps, List.map_cons, List.sum_cons]; omega
  have hswap_S : circuitSteps [c₁, c₂] = 5 := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hswap_K : circuitOdds [c₁, c₂] = 3 := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hSa_le : circuitSteps a ≤ 5 * m + 2 := by
    have hs := congrArg circuitSteps heq'
    rw [hS_uv, steps_append, steps_append, hswap_S] at hs; omega
  have hKb_le : circuitOdds b ≤ 3 * m + 1 := by
    have hk := congrArg circuitOdds heq'
    rw [hK_uv, odds_append, odds_append, hswap_K] at hk
    have hKa_pos : 1 ≤ circuitOdds a := by
      cases ha : a with
      | nil => exact absurd ha ha_ne
      | cons c rest =>
        have hvc := hv_w0 c (by rw [heq', ha]; simp)
        simp only [circuitOdds, List.map_cons, List.sum_cons]; omega
    omega
  have hDv : cutDenZ v = 5 := by decide
  have hq2 : min (circuitSteps a) 2 = 2 := min_eq_right hSa_ge2
  have hq3 : min (circuitOdds b) (3 * (m + 1)) = circuitOdds b := min_eq_left (by omega)
  simp only [hq2, hq3, Nat.sub_self, pow_zero, one_mul, mul_one, hDv]
  set sgn : ℤ := if c₁ = ⟨1, 1⟩ then -1 else 1
  have hsgn : -sgn = 1 ∨ -sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  set E : ℤ := (2 : ℤ) ^ (circuitSteps a - 2) * 5 - sgn * (3 : ℤ) ^ (3 * (m + 1) - circuitOdds b)
  have hE_ne : E ≠ 0 := by
    have hne := prime_add_pow23_ne_zero (p := 5) (by norm_num) (by norm_num) (by norm_num)
      ((2 : ℤ) ^ (circuitSteps a - 2)) (-sgn) hsgn 0 (3 * (m + 1) - circuitOdds b)
    push_cast at hne
    have hre : (5 : ℤ) * (2 : ℤ) ^ (circuitSteps a - 2) + -sgn * (1 * 3 ^ (3 * (m + 1) - circuitOdds b)) = E := by
      dsimp only [E]; ring
    rwa [hre] at hne
  have hratio : 128 * 3 ^ (3 * m + 4) ≤ 81 * 2 ^ (5 * m + 7) :=
    mul_pow_le_of_step (C₁ := 128) (C₂ := 81) (a₀ := 4) (b₀ := 7) (da := 3) (db := 5)
      (by norm_num) (by norm_num) m
  have h2bound : 128 * 2 ^ (circuitSteps a - 2) ≤ 2 ^ (5 * m + 7) := by
    have h1 : 2 ^ (circuitSteps a - 2) ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 128 * 2 ^ (circuitSteps a - 2) ≤ 128 * 2 ^ (5 * m) := Nat.mul_le_mul_left 128 h1
      _ = 2 ^ (5 * m + 7) := by rw [pow_add]; ring
  have h3bound : 3 * 3 ^ (3 * (m + 1) - circuitOdds b) ≤ 3 ^ (3 * m + 4) := by
    have h1 : 3 ^ (3 * (m + 1) - circuitOdds b) ≤ 3 ^ (3 * m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 3 * 3 ^ (3 * (m + 1) - circuitOdds b) ≤ 3 * 3 ^ (3 * m + 3) := Nat.mul_le_mul_left 3 h1
      _ = 3 ^ (3 * m + 4) := by rw [show 3 * m + 4 = 1 + (3 * m + 3) by omega, pow_add]; ring
  have hE_lt : |E| < (cutDen (u ++ v) : ℤ) := by
    have habs : |E| ≤ (2 : ℤ) ^ (circuitSteps a - 2) * 5 + (3 : ℤ) ^ (3 * (m + 1) - circuitOdds b) := by
      have hE' : E = (2 : ℤ) ^ (circuitSteps a - 2) * 5 + (-sgn) * (3 : ℤ) ^ (3 * (m + 1) - circuitOdds b) := by
        dsimp only [E]; ring
      rw [hE']
      exact abs_add_pm_le (by positivity) (by positivity) hsgn
    have hD_Z : (cutDen (u ++ v) : ℤ) = (2 : ℤ) ^ (5 * m + 7) - 3 ^ (3 * m + 4) := by
      unfold cutDen; rw [hK_uv, hS_uv, Nat.cast_sub (by rw [← hK_uv, ← hS_uv]; exact hlt_uv.le)]; push_cast; rfl
    have hratioZ : (128 : ℤ) * 3 ^ (3 * m + 4) ≤ 81 * 2 ^ (5 * m + 7) := by exact_mod_cast hratio
    have h2Z : (128 : ℤ) * 2 ^ (circuitSteps a - 2) ≤ 2 ^ (5 * m + 7) := by exact_mod_cast h2bound
    have h3Z : (3 : ℤ) * 3 ^ (3 * (m + 1) - circuitOdds b) ≤ 3 ^ (3 * m + 4) := by exact_mod_cast h3bound
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ (5 * m + 7) := by positivity
    linarith
  exact not_dvd_of_ne_zero_of_abs_lt hE_ne hE_lt

/-- **Pillar 3 Flagship — Family C All-`m` 1-Swap Almost-Christoffel Exclusion (`cutDenZ u = 47`, ZERO Floor, ZERO Baker!):**
Let `w₀(m) = [(1,1),(1,1),(2,1)]^{m+1} ++ [(1,1),(2,1)]`. For ALL `m ≥ 0`, EVERY adjacent swap `w₁`
of `w₀(m)`, EVERY cyclic rotation, and EVERY periodic power `r ≥ 1`, NO positive Collatz cycle exists! -/
theorem one_swap_det47_family_no_cycle (m : ℕ) {a b a' b' : List Circuit} {c₁ c₂ : Circuit} {r x : ℕ}
    (hr : 1 ≤ r)
    (heq : wordPow [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩] (m + 1) ++ [⟨1, 1⟩, ⟨2, 1⟩] = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b')
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  let u : List Circuit := [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩]
  let v : List Circuit := wordPow u m ++ [⟨1, 1⟩, ⟨2, 1⟩]
  let w₁ : List Circuit := a ++ [c₂, c₁] ++ b
  have huv_eq : u ++ v = wordPow u (m + 1) ++ [⟨1, 1⟩, ⟨2, 1⟩] := by simp [v, wordPow, List.append_assoc]
  have heq' : u ++ v = a ++ [c₁, c₂] ++ b := huv_eq.trans heq
  have hv_w0 : ValidWord (u ++ v) := by
    rw [huv_eq]; intro c hc; rcases List.mem_append.mp hc with h1 | h2
    · exact wordPow_valid valid_triple_11_11_21 (m + 1) c h1
    · exact valid_pair_11_21 c h2
  have hv_w1 : ValidWord w₁ := valid_swap_word hv_w0 heq'
  have hne_w1 : w₁ ≠ [] := by simp [w₁]
  have hK_uv : circuitOdds (u ++ v) = 4 * m + 7 := by
    rw [huv_eq, odds_append, odds_wordPow]
    simp only [u, circuitOdds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hS_uv : circuitSteps (u ++ v) = 7 * m + 12 := by
    rw [huv_eq, steps_append, steps_wordPow]
    simp only [u, circuitSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hlt_uv : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by
    rw [hK_uv, hS_uv]
    exact pow_lt_of_step (a₀ := 7) (b₀ := 12) (da := 4) (db := 7) (by norm_num) (by norm_num) m
  have hdet_u : cocycleDet u (u ++ v) = (2 : ℤ) ^ (7 * m + 9) * 3 ^ 3 * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by
    rw [huv_eq, cocycleDet_left_iter u [⟨1, 1⟩, ⟨2, 1⟩] (m + 1)]
    have hSu : circuitSteps u = 7 := by decide
    have hbase : cocycleDet u [⟨1, 1⟩, ⟨2, 1⟩] = (2 : ℤ) ^ 2 * 3 ^ 3 * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] := by decide
    rw [hSu, hbase, show 7 * m + 9 = (m + 1) * 7 + 2 by omega, pow_add]; ring
  have hsm : oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 1 := oddCoprime3_det_11_21
  obtain ⟨hD_eq, hred_all⟩ := one_swap_smooth_pair_u_reduction hsm heq' hswap (by omega) (by omega) hlt_uv hdet_u
  have hred := hred_all (cutDen w₁) (dvd_refl _)
  apply no_cycle_of_cutDen_not_dvd_defectZ hr hv_w1 hne_w1 hrot rfl _ hp
  rw [hred, hD_eq]
  have hswap_S : circuitSteps [c₁, c₂] = 5 := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hswap_K : circuitOdds [c₁, c₂] = 3 := by rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hSa_le : circuitSteps a ≤ 7 * m + 7 := by
    have hs := congrArg circuitSteps heq'
    rw [hS_uv, steps_append, steps_append, hswap_S] at hs; omega
  have hKb_le : circuitOdds b ≤ 4 * m + 4 := by
    have hk := congrArg circuitOdds heq'
    rw [hK_uv, odds_append, odds_append, hswap_K] at hk; omega
  have hDu : cutDenZ u = 47 := by decide
  have hp2 : min (circuitSteps a) (7 * m + 9) = circuitSteps a := min_eq_left (by omega)
  simp only [hp2, Nat.sub_self, pow_zero, one_mul, hDu]
  set sgn : ℤ := if c₁ = ⟨1, 1⟩ then -1 else 1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
  set p3 := min (circuitOdds b) 3
  set E : ℤ := (3 : ℤ) ^ (circuitOdds b - p3) * 47 + sgn * ((2 : ℤ) ^ (7 * m + 9 - circuitSteps a) * 3 ^ (3 - p3))
  have hE_ne : E ≠ 0 := by
    have hne := prime_add_pow23_ne_zero (p := 47) (by norm_num) (by norm_num) (by norm_num)
      ((3 : ℤ) ^ (circuitOdds b - p3)) sgn hsgn (7 * m + 9 - circuitSteps a) (3 - p3)
    simpa [E, mul_comm] using hne
  have hratio : 4096 * 3 ^ (4 * m + 7) ≤ 2187 * 2 ^ (7 * m + 12) :=
    mul_pow_le_of_step (C₁ := 4096) (C₂ := 2187) (a₀ := 7) (b₀ := 12) (da := 4) (db := 7)
      (by norm_num) (by norm_num) m
  have hD_Z : (cutDen (u ++ v) : ℤ) = (2 : ℤ) ^ (7 * m + 12) - 3 ^ (4 * m + 7) := by
    unfold cutDen; rw [hK_uv, hS_uv, Nat.cast_sub (by rw [← hK_uv, ← hS_uv]; exact hlt_uv.le)]; push_cast; rfl
  have hratioZ : (4096 : ℤ) * 3 ^ (4 * m + 7) ≤ 2187 * 2 ^ (7 * m + 12) := by exact_mod_cast hratio
  have hE_lt : |E| < (cutDen (u ++ v) : ℤ) := by
    have habs : |E| ≤ (3 : ℤ) ^ (circuitOdds b - p3) * 47 +
        (2 : ℤ) ^ (7 * m + 9 - circuitSteps a) * 3 ^ (3 - p3) :=
      abs_add_pm_le (by positivity) (by positivity) hsgn
    by_cases hb3 : 3 ≤ circuitOdds b
    · have hp3_eq : p3 = 3 := min_eq_right hb3
      rw [hp3_eq] at habs
      have h3bound : 729 * 3 ^ (circuitOdds b - 3) ≤ 3 ^ (4 * m + 7) := by
        have h1 : 3 ^ (circuitOdds b - 3) ≤ 3 ^ (4 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 729 * 3 ^ (circuitOdds b - 3) ≤ 729 * 3 ^ (4 * m + 1) := Nat.mul_le_mul_left 729 h1
          _ = 3 ^ (4 * m + 7) := by rw [show 4 * m + 7 = (4 * m + 1) + 6 by omega, pow_add]; ring
      have h2bound : 8 * 2 ^ (7 * m + 9 - circuitSteps a) ≤ 2 ^ (7 * m + 12) := by
        have h1 : 2 ^ (7 * m + 9 - circuitSteps a) ≤ 2 ^ (7 * m + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 8 * 2 ^ (7 * m + 9 - circuitSteps a) ≤ 8 * 2 ^ (7 * m + 9) := Nat.mul_le_mul_left 8 h1
          _ = 2 ^ (7 * m + 12) := by rw [show 7 * m + 12 = (7 * m + 9) + 3 by omega, pow_add]; ring
      have h3Z : (729 : ℤ) * 3 ^ (circuitOdds b - 3) ≤ 3 ^ (4 * m + 7) := by exact_mod_cast h3bound
      have h2Z : (8 : ℤ) * 2 ^ (7 * m + 9 - circuitSteps a) ≤ 2 ^ (7 * m + 12) := by exact_mod_cast h2bound
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ (7 * m + 12) := by positivity
      simp only [Nat.sub_self, pow_zero, mul_one] at habs
      linarith
    · -- circuitOdds b < 3: then b has at most 1 circuit, so circuitSteps b ≤ 4 ⇒ circuitSteps a ≥ 7m + 3!
      have hb_mem : ∀ c ∈ b, c = ⟨1, 1⟩ ∨ c = ⟨2, 1⟩ := by
        intro c hc
        have hvc : c ∈ u ++ v := by rw [heq']; simp [hc]
        rw [huv_eq] at hvc
        rcases List.mem_append.mp hvc with h1 | h2
        · have hmem : ∀ n, c ∈ wordPow [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩] n → c = ⟨1, 1⟩ ∨ c = ⟨2, 1⟩ := by
            intro n; induction n with
            | zero => intro h; simp [wordPow] at h
            | succ n ih' =>
              intro h; rcases List.mem_append.mp h with ha | hb
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp
              · exact ih' hb
          exact hmem (m + 1) h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; exact h2
      have hb_len : circuitSteps b ≤ 2 * circuitOdds b := circuitSteps_le_two_mul_odds_of_11_21 b hb_mem
      have hSa_ge : 7 * m + 3 ≤ circuitSteps a := by
        have hs := congrArg circuitSteps heq'
        rw [hS_uv, steps_append, steps_append, hswap_S] at hs; omega
      have hp3_eq : p3 = circuitOdds b := min_eq_left (by omega)
      rw [hp3_eq, Nat.sub_self, pow_zero, one_mul] at habs
      have h2small : (2 : ℤ) ^ (7 * m + 9 - circuitSteps a) ≤ 64 := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 7 * m + 9 - circuitSteps a ≤ 6))
      have h3small : (3 : ℤ) ^ (3 - circuitOdds b) ≤ 27 := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (by omega : 3 - circuitOdds b ≤ 3))
      have hprod : (2 : ℤ) ^ (7 * m + 9 - circuitSteps a) * 3 ^ (3 - circuitOdds b) ≤ 1728 := by
        calc (2 : ℤ) ^ (7 * m + 9 - circuitSteps a) * 3 ^ (3 - circuitOdds b)
            ≤ 64 * 27 := mul_le_mul h2small h3small (by positivity) (by norm_num)
          _ = 1728 := by norm_num
      have h2ge : (4096 : ℤ) ≤ (2 : ℤ) ^ (7 * m + 12) := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 12 ≤ 7 * m + 12))
      linarith
  exact not_dvd_of_ne_zero_of_abs_lt hE_ne hE_lt

private theorem nat_gcd_eq_of_bezout {a b g a' b' : ℕ} {x y : ℤ}
    (ha : a = g * a') (hb : b = g * b') (hbez : x * (a' : ℤ) + y * (b' : ℤ) = 1) :
    Nat.gcd a b = g := by
  rw [ha, hb, Nat.gcd_mul_left]
  have hcop : Nat.gcd a' b' = 1 := by
    have h1 : (Nat.gcd a' b' : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a' b')) x)
        (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a' b')) y)
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
  rw [hcop, mul_one]

/-- **Exact `3n + d` 1-Swap Cycle Structure & Certified Divisor Witnesses:**
1. On ANY positive-sign 1-swap neighbor `w₁` of a Christoffel word `w₀ = u ++ v` over `{(1,1),(2,1)}`,
   every divisor `d ∣ cutDen w₁` yields a `3n + (cutDen w₁ / d)` cycle criterion
   `(d : ℤ) ∣ defectZ w₁ ↔ (d : ℤ) ∣ E_red` via `one_swap_smooth_pair_u_reduction`.
2. In Family A (`w₀(m) = [(1,1),(2,1)]^{m+1} ++ [(2,1)]`), although NO `3n + 1` cycle exists for
   ANY `m ≥ 0` (`one_swap_left_family_no_cycle`), genuine nontrivial divisors `d ∣ gcd(|E_red|, D)`
   appear at `m = 1` (`d = 7`, `D = 7 * 233`, carrying Wave 16B's `3n + 233` Strip-Flat cycle) and
   at `m = 7` (`d = 7` at `pos = 0` and `d = 17` at `pos = 3`, dividing `D = 2^43 - 3^26`)! -/
theorem one_swap_3n_plus_d_structure :
    (∀ {u v a b : List Circuit} {c₁ c₂ : Circuit} {Xu Yu d : ℕ},
      u ++ v = a ++ [c₁, c₂] ++ b →
      ((c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) →
      0 < circuitOdds (u ++ v) → 0 < circuitSteps (u ++ v) →
      3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) →
      cocycleDet u (u ++ v) = (2 : ℤ) ^ Xu * 3 ^ Yu * cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] →
      d ∣ cutDen (a ++ [c₂, c₁] ++ b) →
      ((d : ℤ) ∣ defectZ (a ++ [c₂, c₁] ++ b) ↔
        (d : ℤ) ∣ ((2 : ℤ) ^ (circuitSteps a - min (circuitSteps a) Xu) *
          3 ^ (circuitOdds b - min (circuitOdds b) Yu) * cutDenZ u +
          (if c₁ = ⟨1, 1⟩ then -1 else 1) *
            ((2 : ℤ) ^ (Xu - min (circuitSteps a) Xu) * 3 ^ (Yu - min (circuitOdds b) Yu))))) ∧
    -- Certified m = 1 (d = 7, 3n + 233) and m = 7 (d = 7 at pos = 0, d = 17 at pos = 3) divisor witnesses
    (Nat.gcd (5 * 3 ^ 3 - 2 ^ 10 : ℤ).natAbs (2 ^ 13 - 3 ^ 8) = 7 ∧
     2 ^ 13 - 3 ^ 8 = 7 * 233 ∧
     Nat.gcd (5 * 3 ^ 21 - 2 ^ 40 : ℤ).natAbs (2 ^ 43 - 3 ^ 26) = 7 ∧
     Nat.gcd (5 * 3 ^ 17 + 2 ^ 33 : ℤ).natAbs (2 ^ 43 - 3 ^ 26) = 17) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro u v a b c₁ c₂ Xu Yu d heq hswap hK hS hlt hdet hd
    have hsm : oddCoprime3 (cocycleDet [⟨1, 1⟩] [⟨2, 1⟩]).natAbs = 1 := oddCoprime3_det_11_21
    exact (one_swap_smooth_pair_u_reduction hsm heq hswap hK hS hlt hdet).2 d hd
  · exact nat_gcd_eq_of_bezout (a' := 127) (b' := 233) (x := -11) (y := 6)
      (by norm_num) (by norm_num) (by norm_num)
  · exact nat_gcd_eq_of_bezout (a' := 149601408823) (b' := 893461027697)
      (x := 117681399436) (y := -19704612291) (by norm_num) (by norm_num) (by norm_num)
  · exact nat_gcd_eq_of_bezout (a' := 543272671) (b' := 367895717287)
      (x := -165035360684) (y := 243708195) (by norm_num) (by norm_num) (by norm_num)

end Pillar3

end Collatz.Wave17.ThreeCircuitWindowAndSixPert

/-! ## Axiom audit: EVERY public theorem depends ONLY on `[propext, Classical.choice, Quot.sound]`. -/

#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.delta_enclosure_seven
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.edge_cost_rational17
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.potR17_step
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.potR17_ge_lam_rise
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.potR17_le_lam_add
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.pot17_step
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.rise_le_pot17_div_lam
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.pot17_nonneg
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.overlap_chain17
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_budget
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.closes17_sound
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.budget17Le_sound
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.shell_budget17_mono
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.closes17_succ
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.closes17_mono
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.budget17Le_anti
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_window_excludes_shell
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_exact_82K_ceilings
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_sided_window_101
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_one_sided_floor_71
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_one_sided_floor_100
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.t17_pair_factor_strictly_tighter
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.three_circuit_overlap_game_tight
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.two_circuit_composed_sunit_identity
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.two_step_composed_shift_vacuous
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.lg_three_halves_lt_ten_seventeenths
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.three_adj_pos_defect_K_bound
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.three_adj_pos_defect_no_cycle_le_260
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.four_adj_pos_defect_K_bound
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.four_adj_pos_defect_no_cycle_le_62
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_all_pos_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_three_pos_adj_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_four_pos_adj_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_two_one_neg1_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_two_one_neg2_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.six_perturbation_47_of_64_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_smooth_pair_u_reduction
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_smooth_pair_v_reduction
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_unit_det_sunit_reduction
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_left_family_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_right_family_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_det47_family_no_cycle
#print axioms Collatz.Wave17.ThreeCircuitWindowAndSixPert.one_swap_3n_plus_d_structure

