/-
Wave 16C: Smashing the `r = 4` Alternating Barrier (`four_perturbation_no_cycle`, All 16/16),
General `q ≤ 2` Positive-Defect Exclusions (`r ≤ 512`), Complete `r = 5` Exclusion (All 32/32),
Exact `r = 6` Spectral Barrier, and T16 Full-Floor Upgrades (`86` at `2^71`, `135` at `2^100`).

Builds directly on `Collatz.Wave16.ChristoffelCocycleAndFourPert` and
`Collatz.Theory.PrimeCancellationPadeAndPairWall`.

Architecture:
* Section 1 (Negative-Defect Contraction & Sign-Aware Method B+ Tail Bound):
  - `neg_defect_three_le_two`: `defectZ [c] ≤ 0 → 3 ^ c.rise ≤ 2 ^ (c.rise + c.fall)`,
  - `neg_segs_three_le_two`: all-nonpositive segment blocks obey `3 ^ K ≤ 2 ^ S` (factor `1`!),
  - `neg_aware_tail_bound`: `(3 : ℝ) ^ K ≤ (2 : ℝ) ^ S * (3 / 2) ^ segPosOdds segs`.
* Section 2 (Pillar 2 — Linear `q = 1` (`r ≤ 1292`) and General `q ≤ 2` (`r ≤ 512`) Exclusions):
  - `single_pos_defect_K_bound_linear` and `single_pos_defect_no_cycle_le_1292` (upgrading
    Wave 15C's exponential `(8/5)^r` bound / `r ≤ 15` to linear `O(r)` / `r ≤ 1292`),
  - `two_pos_defect_K_bound` (`K ≤ (6r - 9/2) lg(cycleU w) + (11r - 9)` for ANY `r ≥ 2`
    perturbations with `2` positive defects separated by arbitrary negative blocks),
  - `two_pos_defect_no_cycle_le_512` (unconditional closure for all `r ≤ 512` with `≤ 2`
    positive defects).
* Section 3 (Pillar 1 — Complete `r = 4` Exclusion, All 16/16 Sign Classes):
  - `four_perturbation_alternating_no_cycle` (`(-, +, -, +)` and `(+, -, +, -)`),
  - `four_perturbation_no_cycle` (ALL 16/16 sign classes of `r = 4`, 100% unconditional!).
* Section 4 (Pillar 2b — Complete `r = 5` Exclusion, All 32/32 Sign Classes, & `r = 6` Barrier):
  - Hybrid Mode A (`3^K`-side) + Mode B+ (`2^S`-dual negative-drop) with Collatz-Wielandt
    integer weight certificates for `(+,+,+,+,+)`, `(+,+,+,-,-)`, `(+,+,+,+,-)`, `(+,+,-,+,-)`,
  - `five_perturbation_no_cycle` (ALL 32/32 sign classes of `r = 5`, 100% unconditional!),
  - `six_perturbation_alternating_barrier`: exact `2 * lg (3 / 2) > 1` barrier at `r = 6`.
* Section 5 (Pillar 3 — T16 Full-Floor Upgrades `86` at `2^71` & `135` at `2^100`, All Heights):
  - `t16_one_sided_floor_71`: no cycle with `≤ 86` circuits has least valley `x ≥ 2^71`
    (all `x ≥ 2^71` to `∞`, upgrading T16's `t16_window_ceiling_71` from `80` to `86`),
  - `t16_one_sided_floor_100`: no cycle with `≤ 135` circuits has least valley `x ≥ 2^100`
    (all `x ≥ 2^100` to `∞`, upgrading T16's `t16_window_ceiling_100` from `125` to `135`).
-/

import Collatz.Wave16.ChristoffelCocycleAndFourPert
import Collatz.Theory.PrimeCancellationPadeAndPairWall

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave16.AlternatingFourPertAndFloorTable

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave13A Collatz.Wave14A Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Theory.PrimeCancellationPadeAndPairWall

/-! ## Section 1: Logarithm Helpers, Negative-Defect Contraction, and Sign-Aware Tail Bound -/

section ContractionCore

private theorem lg_lt_of_pow_lt' {a : ℝ} {p q : ℕ} (ha : 0 < a) (hq : 0 < q)
    (h : a ^ q < (2 : ℝ) ^ p) : lg a < (p : ℝ) / q := by
  have h1 := lg_lt_lg (pow_pos ha q) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀ hqr).mpr (by linarith)

private theorem lg_gt_of_pow_gt' {a : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2 : ℝ) ^ p < a ^ q) : (p : ℝ) / q < lg a := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀ hqr).mpr (by linarith)

private theorem lg_three_gt' : (3 / 2 : ℝ) < lg 3 := by
  simpa using lg_gt_of_pow_gt' (a := 3) (p := 3) (q := 2) (by decide) (by norm_num)

private theorem lg_three_halves_lt' : lg (3 / 2 : ℝ) < 3 / 5 := by
  simpa using lg_lt_of_pow_lt' (a := 3 / 2) (p := 3) (q := 5) (by norm_num) (by decide) (by norm_num)

private theorem lg_four_thirds_lt' : lg (4 / 3 : ℝ) < 5 / 12 := by
  simpa using lg_lt_of_pow_lt' (a := 4 / 3) (p := 5) (q := 12) (by norm_num) (by decide) (by norm_num)

private theorem lg_two_pow' (n : ℕ) : lg ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [lg_pow, lg_two, mul_one]

private theorem lg_four_pow' (n : ℕ) : lg ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, lg_two_pow']
  push_cast; ring

private theorem lt_of_two_pow_lt' {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k < X) : (k : ℝ) < lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rwa [lg_two_pow'] at h1

private theorem lt_of_three_pow_lt' {b : ℕ} {X : ℝ} (h : (3 : ℝ) ^ b < X) :
    (b : ℝ) < (2 / 3 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow] at h1
  have hmul : (b : ℝ) * (3 / 2 : ℝ) ≤ (b : ℝ) * lg 3 :=
    mul_le_mul_of_nonneg_left lg_three_gt'.le (Nat.cast_nonneg b)
  linarith only [h1, hmul]

private theorem lt_of_four_pow_lt' {a : ℕ} {X : ℝ} (h : (4 : ℝ) ^ a < X) :
    (a : ℝ) < (1 / 2 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_four_pow'] at h1
  linarith

private theorem lg_three_halves_pow_le' (k : ℕ) : lg ((3 / 2 : ℝ) ^ k) ≤ (3 / 5 : ℝ) * k := by
  rw [lg_pow]
  have hmul : (k : ℝ) * lg (3 / 2 : ℝ) ≤ (k : ℝ) * (3 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_left lg_three_halves_lt'.le (Nat.cast_nonneg k)
  linarith only [hmul]

private theorem lg_four_thirds_pow_le' (n : ℕ) : lg ((4 / 3 : ℝ) ^ n) ≤ (5 / 12 : ℝ) * n := by
  rw [lg_pow]
  have hmul : (n : ℝ) * lg (4 / 3 : ℝ) ≤ (n : ℝ) * (5 / 12 : ℝ) :=
    mul_le_mul_of_nonneg_left lg_four_thirds_lt'.le (Nat.cast_nonneg n)
  linarith only [hmul]

private theorem cutDen_pos_real' {x : ℕ} {w : List Circuit} (p : CircuitPath x w x) (ne : w ≠ []) :
    (0 : ℝ) < (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have : 0 < cutDen w := by unfold cutDen; omega
  exact_mod_cast this

private theorem three_pow_lt_cycleU_mul_cutDen' {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) :
    (3 : ℝ) ^ circuitOdds w < cycleU w * (cutDen w : ℝ) := by
  have hlt := closed_path_sign p ne
  have hDpos := cutDen_pos_real' p ne
  have h32 : (3 : ℝ) ^ circuitOdds w < (2 : ℝ) ^ circuitSteps w := by exact_mod_cast hlt
  have h2U : (2 : ℝ) ^ circuitSteps w = cycleU w * (cutDen w : ℝ) := by
    rw [cycleU, div_mul_cancel₀ _ hDpos.ne']
  linarith only [h32, h2U]

/-- Sum of rises strictly over positive-defect segments (`0 < defectZ [c]`). -/
def segPosOdds (segs : List (ℕ × Circuit)) : ℕ :=
  (segs.map (fun q => if 0 < defectZ [q.2] then q.2.rise else 0)).sum

theorem segPosOdds_nil : segPosOdds [] = 0 := rfl

theorem segPosOdds_cons (n : ℕ) (c : Circuit) (rest : List (ℕ × Circuit)) :
    segPosOdds ((n, c) :: rest) = (if 0 < defectZ [c] then c.rise else 0) + segPosOdds rest := by
  simp [segPosOdds]

theorem segPosOdds_append (a b : List (ℕ × Circuit)) :
    segPosOdds (a ++ b) = segPosOdds a + segPosOdds b := by
  simp [segPosOdds]

theorem segPosOdds_eq_zero_of_nonpos {segs : List (ℕ × Circuit)}
    (hneg : ∀ q ∈ segs, defectZ [q.2] ≤ 0) : segPosOdds segs = 0 := by
  induction segs with
  | nil => rfl
  | cons q rest ih =>
    have hq : ¬ (0 < defectZ [q.2]) := not_lt.mpr (hneg q (by simp))
    rw [segPosOdds_cons, ite_eq_right_iff.mpr (fun h => absurd h hq), zero_add]
    exact ih (fun r hr => hneg r (by simp [hr]))

/-- **Negative-Defect Contraction:** any circuit with non-positive defect obeys
`3 ^ c.rise ≤ 2 ^ (c.rise + c.fall)` (no `(3/2)` factor on the `2^S`-dual side!). -/
theorem neg_defect_three_le_two {c : Circuit} (hneg : defectZ [c] ≤ 0) :
    3 ^ c.rise ≤ 2 ^ (c.rise + c.fall) := by
  rcases c with ⟨k, l⟩
  rw [defectZ_singleton] at hneg
  have h23 : (2 : ℤ) ^ k ≤ (3 : ℤ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have hZ : (3 : ℤ) ^ k ≤ (2 : ℤ) ^ (k + l) := by linarith
  exact_mod_cast hZ

/-- **Negative-Block Contraction:** any list of non-positive-defect segments obeys
`3 ^ circuitOdds (segWord segs) ≤ 2 ^ circuitSteps (segWord segs)`. -/
theorem neg_segs_three_le_two {segs : List (ℕ × Circuit)}
    (hneg : ∀ q ∈ segs, defectZ [q.2] ≤ 0) :
    3 ^ circuitOdds (segWord segs) ≤ 2 ^ circuitSteps (segWord segs) := by
  induction segs with
  | nil => simp [segWord, circuitOdds, circuitSteps]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hc : 3 ^ c.rise ≤ 2 ^ (c.rise + c.fall) :=
      neg_defect_three_le_two (hneg (n, c) (by simp))
    have hrest := ih (fun r hr => hneg r (by simp [hr]))
    rw [segWord_cons, odds_append, odds_ones, steps_append, steps_ones,
      show c :: segWord rest = [c] ++ segWord rest from rfl,
      odds_append, steps_append,
      show circuitOdds [c] = c.rise by simp [circuitOdds],
      show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps],
      pow_add, pow_add, pow_add, pow_add]
    have h34 : 3 ^ n ≤ 2 ^ (2 * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) n
    exact Nat.mul_le_mul h34 (Nat.mul_le_mul hc hrest)

/-- **Sign-Aware Tail Bound (Mode B+):** for any list of valid segments (`1 ≤ c.fall`),
only positive-defect circuits contribute a `(3/2)^k` factor; all trivial blocks and
non-positive-defect circuits contract with factor `≤ 1`! -/
theorem neg_aware_tail_bound {segs : List (ℕ × Circuit)}
    (hvalid : ∀ q ∈ segs, 1 ≤ q.2.fall) :
    (3 : ℝ) ^ circuitOdds (segWord segs) ≤
      (2 : ℝ) ^ circuitSteps (segWord segs) * (3 / 2 : ℝ) ^ segPosOdds segs := by
  induction segs with
  | nil => simp [segWord, segPosOdds, circuitOdds, circuitSteps]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hl : 1 ≤ c.fall := hvalid (n, c) (by simp)
    have hrest := ih (fun r hr => hvalid r (by simp [hr]))
    rw [segWord_cons, segPosOdds_cons, odds_append, odds_ones, steps_append, steps_ones,
      show c :: segWord rest = [c] ++ segWord rest from rfl,
      odds_append, steps_append,
      show circuitOdds [c] = c.rise by simp [circuitOdds],
      show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps]]
    have h34 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      have : 3 ^ n ≤ 2 ^ (2 * n) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) n
      exact_mod_cast this
    have hc_bound : (3 : ℝ) ^ c.rise ≤
        (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ (if 0 < defectZ [c] then c.rise else 0) := by
      by_cases hpos : 0 < defectZ [c]
      · simp only [hpos, ↓reduceIte]
        have h2k : (2 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : c.rise ≤ c.rise + c.fall)
        calc (3 : ℝ) ^ c.rise = (2 : ℝ) ^ c.rise * (3 / 2 : ℝ) ^ c.rise := by
              rw [div_pow]; field_simp
          _ ≤ (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise :=
              mul_le_mul_of_nonneg_right h2k (by positivity)
      · simp only [hpos, ↓reduceIte, pow_zero, mul_one]
        exact_mod_cast neg_defect_three_le_two (not_lt.mp hpos)
    calc (3 : ℝ) ^ (n + (c.rise + circuitOdds (segWord rest)))
        = (3 : ℝ) ^ n * ((3 : ℝ) ^ c.rise * (3 : ℝ) ^ circuitOdds (segWord rest)) := by
            rw [pow_add, pow_add]
      _ ≤ (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (c.rise + c.fall) *
              (3 / 2 : ℝ) ^ (if 0 < defectZ [c] then c.rise else 0)) *
            ((2 : ℝ) ^ circuitSteps (segWord rest) * (3 / 2 : ℝ) ^ segPosOdds rest)) :=
          mul_le_mul h34 (mul_le_mul hc_bound hrest (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * n + (c.rise + c.fall + circuitSteps (segWord rest))) *
            (3 / 2 : ℝ) ^ ((if 0 < defectZ [c] then c.rise else 0) + segPosOdds rest) := by
            rw [pow_add (2 : ℝ) (2 * n), pow_add (2 : ℝ) (c.rise + c.fall),
              pow_add (3 / 2 : ℝ)]; ring

/-- Positive-defect dual ratio: if `0 < defectZ [c]` and `1 ≤ c.fall`, then
`defectZ [c] < 2^(c.rise + c.fall) * (3/2)^c.rise`. -/
theorem defect_pos_dual_ratio {c : Circuit} (hpos : 0 < defectZ [c]) (hl : 1 ≤ c.fall) :
    (defectZ [c] : ℝ) < (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise := by
  have hδ : (defectZ [c] : ℝ) < 2 * (3 : ℝ) ^ c.rise := by
    exact_mod_cast (defectZ_pos_bounds hpos).1
  have h2kl : 2 * (2 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) := by
    have : 2 ^ (c.rise + 1) ≤ 2 ^ (c.rise + c.fall) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    rw [pow_succ] at this
    have : (2 : ℝ) ^ c.rise * 2 ≤ (2 : ℝ) ^ (c.rise + c.fall) := by exact_mod_cast this
    linarith
  calc (defectZ [c] : ℝ) < 2 * (3 : ℝ) ^ c.rise := hδ
    _ = (2 * (2 : ℝ) ^ c.rise) * (3 / 2 : ℝ) ^ c.rise := by rw [div_pow]; field_simp
    _ ≤ (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise :=
        mul_le_mul_of_nonneg_right h2kl (by positivity)

/-- Helper: when every segment in `segs` has `defectZ ≤ 0`, no nontrivial cycle can exist. -/
private theorem all_nonpos_no_cycle {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hall : ∀ q ∈ segs, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  have ne : segWord segs ≠ [] := by
    cases segs with
    | nil => exact absurd rfl hne
    | cons q rest => rcases q with ⟨n, c⟩; simp [segWord_cons]
  have hdef_le : defectZ (segWord segs) ≤ 0 := defectZ_segWord_nonpos segs hall
  have hcd := cycle_defect p ne
  have hDpos : (0 : ℤ) < cutDen (segWord segs) := by
    have hlt := closed_path_sign p ne
    have : 0 < cutDen (segWord segs) := by unfold cutDen; omega
    exact_mod_cast this
  have hx_pos : 0 < x := by
    cases w_eq : segWord segs with
    | nil => exact absurd w_eq ne
    | cons c rest =>
      rw [w_eq] at p
      cases p with
      | cons fc _ =>
        obtain ⟨hk, -, h2k, -⟩ := circuit_fits_rise_bound fc
        have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
        omega
  have hx2 : (1 : ℤ) ≤ (x : ℤ) - 1 := by omega
  have hmul : (cutDen (segWord segs) : ℤ) ≤ (cutDen (segWord segs) : ℤ) * ((x : ℤ) - 1) :=
    le_mul_of_one_le_right hDpos.le hx2
  linarith only [hDpos, hmul, hcd, hdef_le]

end ContractionCore

/-! ## Section 2: Pillar 2 — Linear `q = 1` (`r ≤ 1292`) and General `q ≤ 2` (`r ≤ 512`) Exclusions -/

section OneAndTwoPositiveDefects

/-- Helper: bound `nᵢ` and `cᵢ.rise` at a negative cut inside a single-positive-defect word,
using `neg_segs_three_le_two` so the bound depends ONLY on `c₀.rise` (no exponential `(8/5)^r`!). -/
private theorem single_pos_neg_cut_linear {x n₀ nᵢ : ℕ} {c₀ cᵢ : Circuit}
    {before after : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ((before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])) x)
    (hx : x ≠ 1) (hpos : 0 < defectZ [c₀])
    (hneg : ∀ q ∈ before ++ (nᵢ, cᵢ) :: after, defectZ [q.2] ≤ 0) :
    let w := segWord ((before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])
    (nᵢ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * c₀.rise) ∧
      (cᵢ.rise : ℝ) < (lg (cycleU w) + 2) + (3 / 5 : ℝ) * c₀.rise := by
  let segs := (before ++ (nᵢ, cᵢ) :: after) ++ [(n₀, c₀)]
  let w := segWord segs
  change (nᵢ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * c₀.rise) ∧
    (cᵢ.rise : ℝ) < (lg (cycleU w) + 2) + (3 / 5 : ℝ) * c₀.rise
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hl0 : 1 ≤ c₀.fall := (hv (n₀, c₀) (by simp)).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  let A_w := segWord before
  let B_w := segWord (((nᵢ, cᵢ) :: after) ++ [(n₀, c₀)])
  have hw_split : w = A_w ++ B_w := by
    simp [w, segs, A_w, B_w, segWord, List.append_assoc]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := A_w) (b := B_w) (by rwa [← hw_split]) hx
  let suf := cᵢ :: (segWord after ++ ones n₀ ++ [c₀] ++ segWord before)
  have hrot_eq : B_w ++ A_w = ones nᵢ ++ suf := by
    simp [B_w, A_w, suf, segWord_append, segWord_cons, segWord_nil, List.append_assoc]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise (by rwa [← hrot_eq] : CircuitPath y (ones nᵢ ++ suf) y) hy
  rw [← hrot_eq] at h2D hrise
  have hD_eq : cutDen (B_w ++ A_w) = cutDen w := by
    have ho : circuitOdds (B_w ++ A_w) = circuitOdds w := by
      rw [hw_split, odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (B_w ++ A_w) = circuitSteps w := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    unfold cutDen; rw [ho, hs]
  rw [hD_eq] at h2D hrise
  let pre_c0 := ([cᵢ] ++ segWord after) ++ ones n₀
  have hsuf_eq : suf = pre_c0 ++ ([c₀] ++ segWord before) := by
    simp [suf, pre_c0, List.append_assoc]
  have hpre_nonpos : defectZ pre_c0 ≤ 0 := by
    have hci : defectZ [cᵢ] ≤ 0 := hneg (nᵢ, cᵢ) (by simp)
    have hafter : defectZ (segWord after) ≤ 0 :=
      defectZ_segWord_nonpos after (fun q hq => hneg q (by simp [hq]))
    rw [show pre_c0 = ([cᵢ] ++ segWord after) ++ ones n₀ from rfl,
      defectZ_append_ones, defectZ_append]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hci)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hafter))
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
  have htail_r : (3 : ℝ) ^ circuitOdds (segWord before) ≤ (2 : ℝ) ^ circuitSteps (segWord before) := by
    exact_mod_cast neg_segs_three_le_two (fun q hq => hneg q (by simp [hq]))
  have hδ0_r := defect_pos_dual_ratio hpos hl0
  have h4n_suf : (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) <
      (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₀.rise := by
    have hsuf_r : (defectZ suf : ℝ) ≤
        (2 : ℝ) ^ circuitSteps pre_c0 * (3 : ℝ) ^ circuitOdds (segWord before) * (defectZ [c₀] : ℝ) := by
      exact_mod_cast hsuf_le
    have h4eq : (4 : ℝ) ^ nᵢ = (2 : ℝ) ^ (2 * nᵢ) := by rw [pow_mul]; norm_num
    have hpos_δ0 : (0 : ℝ) < (defectZ [c₀] : ℝ) := by exact_mod_cast hpos
    calc (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ)
        ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 * (3 : ℝ) ^ circuitOdds (segWord before) *
            (defectZ [c₀] : ℝ)) := mul_le_mul_of_nonneg_left hsuf_r (by positivity)
      _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 * (2 : ℝ) ^ circuitSteps (segWord before) *
            (defectZ [c₀] : ℝ)) := by gcongr
      _ < (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps pre_c0 * (2 : ℝ) ^ circuitSteps (segWord before) *
            ((2 : ℝ) ^ (c₀.rise + c₀.fall) * (3 / 2 : ℝ) ^ c₀.rise)) := by gcongr
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₀.rise := by
            rw [hS_split, pow_add, pow_add, pow_add, h4eq]; ring
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4_lt : (4 : ℝ) ^ nᵢ < U * (3 / 2 : ℝ) ^ c₀.rise := by
      have h1 : (2 * (4 : ℝ) ^ nᵢ) * (cutDen w : ℝ) < (U * (3 / 2 : ℝ) ^ c₀.rise) * (cutDen w : ℝ) := by
        calc (2 * (4 : ℝ) ^ nᵢ) * (cutDen w : ℝ) = (4 : ℝ) ^ nᵢ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₀.rise := h4n_suf
          _ = (U * (3 / 2 : ℝ) ^ c₀.rise) * (cutDen w : ℝ) := by rw [h2S_U]; ring
      have h2 := lt_of_mul_lt_mul_right h1 hDpos.le
      have h4p : (0 : ℝ) < (4 : ℝ) ^ nᵢ := by positivity
      linarith only [h2, h4p]
    have h := lt_of_four_pow_lt' h4_lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le' c₀.rise
    linarith only [h, h32]
  · have hk_lt : (2 : ℝ) ^ cᵢ.rise < 4 * U * (3 / 2 : ℝ) ^ c₀.rise := by
      have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := by
        exact_mod_cast hrise
      have h34 : (3 : ℝ) ^ nᵢ ≤ (4 : ℝ) ^ nᵢ := pow_le_pow_left₀ (by norm_num) (by norm_num) nᵢ
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) <
          (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ c₀.rise) := by
        calc (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ c₀.rise := h4n_suf
          _ = (cutDen w : ℝ) * (U * (3 / 2 : ℝ) ^ c₀.rise) := by rw [h2S_U]; ring
      have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ c₀.rise :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2, hprod1]
    have h := lt_of_two_pow_lt' hk_lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' c₀.rise
    norm_num at h
    linarith only [h, h32]

/-- **Linear-in-`r` Single-Positive-Defect `K`-Bound (upgrading Wave 15C's `(8/5)^r`!):**
For ANY `r = pref.length + 1` perturbations with `0 < defectZ [c₀]` and `∀ q ∈ pref, defectZ [q.2] ≤ 0`,
`K ≤ (5/3 + (12/5) * pref.length) * lg (cycleU w) + (2 + (19/5) * pref.length)`. -/
theorem single_pos_defect_K_bound_linear {x n₀ : ℕ} {c₀ : Circuit} {pref : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (pref ++ [(n₀, c₀)])) x) (hx : x ≠ 1)
    (hpos : 0 < defectZ [c₀]) (hneg : ∀ q ∈ pref, defectZ [q.2] ≤ 0) :
    (circuitOdds (segWord (pref ++ [(n₀, c₀)])) : ℝ) ≤
      (5 / 3 + 12 / 5 * (pref.length : ℝ)) * lg (cycleU (segWord (pref ++ [(n₀, c₀)]))) +
        (2 + 19 / 5 * (pref.length : ℝ)) := by
  let w := segWord (pref ++ [(n₀, c₀)])
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen' p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  -- Step 1: Cut at (n₀, c₀)
  have hw_split : w = segWord pref ++ segWord [(n₀, c₀)] := by simp [w, segWord_append]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
    (a := segWord pref) (b := segWord [(n₀, c₀)]) (by rwa [← hw_split]) hx
  have hrot_eq : segWord [(n₀, c₀)] ++ segWord pref = ones n₀ ++ (c₀ :: segWord pref) := by
    simp [segWord_cons, segWord_nil, List.append_assoc]
  obtain ⟨-, h2D0, hrise0⟩ := block_start_defect_and_rise
    (by rwa [← hrot_eq] : CircuitPath y (ones n₀ ++ (c₀ :: segWord pref)) y) hy
  rw [← hrot_eq] at h2D0 hrise0
  have hD_eq : cutDen (segWord [(n₀, c₀)] ++ segWord pref) = cutDen w := by
    have ho : circuitOdds (segWord [(n₀, c₀)] ++ segWord pref) = circuitOdds w := by
      rw [hw_split, odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (segWord [(n₀, c₀)] ++ segWord pref) = circuitSteps w := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    unfold cutDen; rw [ho, hs]
  rw [hD_eq] at h2D0 hrise0
  have hdef0 : (defectZ (c₀ :: segWord pref) : ℝ) <
      2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by
    rw [show c₀ :: segWord pref = [c₀] ++ segWord pref from rfl, defectZ_append]
    push_cast
    have hnp : (defectZ (segWord pref) : ℝ) ≤ 0 := by exact_mod_cast defectZ_segWord_nonpos pref hneg
    have hδ0r : (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast (defectZ_pos_bounds hpos).1
    have hdrop : (2 : ℝ) ^ circuitSteps [c₀] * (defectZ (segWord pref) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
    have ht1 : (3 : ℝ) ^ circuitOdds (segWord pref) * (defectZ [c₀] : ℝ) <
        2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by
      calc _ < (3 : ℝ) ^ circuitOdds (segWord pref) * (2 * (3 : ℝ) ^ c₀.rise) :=
            mul_lt_mul_of_pos_left hδ0r (by positivity)
        _ = 2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise) := by rw [pow_add]; ring
    linarith
  have hK_split : circuitOdds w = n₀ + (circuitOdds (segWord pref) + c₀.rise) := by
    rw [hw_split, odds_append, segWord_cons, segWord_nil, odds_append, odds_ones,
      show circuitOdds [c₀] = c₀.rise by simp [circuitOdds]]; omega
  have hn0_lt : (n₀ : ℝ) < (2 / 3 : ℝ) * L := by
    have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ (c₀ :: segWord pref) : ℝ) := by exact_mod_cast h2D0
    have h3n : (3 : ℝ) ^ n₀ < U := by
      have h1 : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ n₀ < (2 * (cutDen w : ℝ)) * U := by
        calc _ ≤ (defectZ (c₀ :: segWord pref) : ℝ) * (3 : ℝ) ^ n₀ :=
              mul_le_mul_of_nonneg_right h2Dr (by positivity)
          _ < (2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise)) * (3 : ℝ) ^ n₀ :=
              mul_lt_mul_of_pos_right hdef0 (by positivity)
          _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_split, pow_add]; ring
          _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U (by norm_num)
          _ = (2 * (cutDen w : ℝ)) * U := by ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    exact lt_of_three_pow_lt' h3n
  have hk0_lt : (c₀.rise : ℝ) < L + 2 := by
    have hr0 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤
        (3 : ℝ) ^ n₀ * (defectZ (c₀ :: segWord pref) : ℝ) := by exact_mod_cast hrise0
    have h2k : (2 : ℝ) ^ c₀.rise < 4 * U := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) < (cutDen w : ℝ) * (2 * U) := by
        calc _ ≤ (3 : ℝ) ^ n₀ * (defectZ (c₀ :: segWord pref) : ℝ) := hr0
          _ < (3 : ℝ) ^ n₀ * (2 * (3 : ℝ) ^ (circuitOdds (segWord pref) + c₀.rise)) :=
              mul_lt_mul_of_pos_left hdef0 (by positivity)
          _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_split, pow_add]; ring
          _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U (by norm_num)
          _ = (cutDen w : ℝ) * (2 * U) := by ring
      have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
      linarith only [h2, hU1]
    have h := lt_of_two_pow_lt' h2k
    rw [lg_mul (by norm_num) (by linarith only [hU1]), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      lg_two_pow'] at h
    norm_num at h; linarith
  -- Step 2: Sum over all negative segments in pref (each contributes < (12/5)*L + 19/5)
  have hpref_sum : ∀ (P Q : List (ℕ × Circuit)), pref = P ++ Q →
      ((segTriv P + segNtOdds P : ℕ) : ℝ) ≤ (12 / 5 * L + 19 / 5) * (P.length : ℝ) := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _ _; simp [segTriv_nil, segNtOdds_nil]
    | append_singleton P' q ih =>
      intro Q hPQ
      rcases q with ⟨nᵢ, cᵢ⟩
      have hsplit' : pref = P' ++ ((nᵢ, cᵢ) :: Q) := by simpa [List.append_assoc] using hPQ
      have hih := ih ((nᵢ, cᵢ) :: Q) hsplit'
      have p_eq : CircuitPath x (segWord ((P' ++ (nᵢ, cᵢ) :: Q) ++ [(n₀, c₀)])) x := by
        simpa [← hsplit'] using p
      have hneg' : ∀ r ∈ P' ++ (nᵢ, cᵢ) :: Q, defectZ [r.2] ≤ 0 := fun r hr => hneg r (by rwa [hsplit'])
      obtain ⟨hnᵢ, hkᵢ⟩ := single_pos_neg_cut_linear p_eq hx hpos hneg'
      have hUeq : cycleU (segWord ((P' ++ (nᵢ, cᵢ) :: Q) ++ [(n₀, c₀)])) = U := by rw [← hsplit']
      rw [hUeq] at hnᵢ hkᵢ
      have hlen : (P' ++ [(nᵢ, cᵢ)]).length = P'.length + 1 := by simp
      have hnt : segNtOdds (P' ++ [(nᵢ, cᵢ)]) = segNtOdds P' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      have htr : segTriv (P' ++ [(nᵢ, cᵢ)]) = segTriv P' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      rw [hlen, hnt, htr]
      push_cast at hih ⊢
      linarith only [hih, hnᵢ, hkᵢ, hk0_lt]
  have hP := hpref_sum pref [] (by simp)
  have hKtot : (circuitOdds w : ℝ) = (n₀ : ℝ) + (c₀.rise : ℝ) + ((segTriv pref + segNtOdds pref : ℕ) : ℝ) := by
    rw [hK_split, odds_segWord]; push_cast; ring
  linarith only [hKtot, hn0_lt, hk0_lt, hP]

/-- **Upgraded Single-Positive-Defect Exclusion (`r ≤ 1292`!):**
86× improvement over Wave 15C's `single_pos_defect_no_cycle_le_fifteen`. -/
theorem single_pos_defect_no_cycle_le_1292 {x n₀ : ℕ} {c₀ : Circuit} {pref : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (pref ++ [(n₀, c₀)])) x)
    (hr : pref.length + 1 ≤ 1292)
    (hneg : ∀ q ∈ pref, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord (pref ++ [(n₀, c₀)])
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  by_cases hpos : 0 < defectZ [c₀]
  · have hK := single_pos_defect_K_bound_linear p hx hpos hneg
    have hU1 := cycleU_gt_one p ne
    have hLpos : 0 < lg (cycleU w) := by
      have := lg_lt_lg (by norm_num) hU1; rwa [lg_one] at this
    have hlen : (pref.length : ℝ) ≤ 1291 := by exact_mod_cast (show pref.length ≤ 1291 by omega)
    have hlin : (circuitOdds w : ℝ) ≤ (5 / 3 + 12 / 5 * 1291) * lg (cycleU w) + (2 + 19 / 5 * 1291) := by
      have h1 : (5 / 3 + 12 / 5 * (pref.length : ℝ)) * lg (cycleU w) ≤
          (5 / 3 + 12 / 5 * 1291) * lg (cycleU w) :=
        mul_le_mul_of_nonneg_right (by linarith) hLpos.le
      linarith only [hK, h1, hlen]
    exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)
  · exact hx (all_nonpos_no_cycle p (by simp) (by
      intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hneg q hq
      · exact not_lt.mp hpos))

/-- Helper: positive-cut bound for a two-positive-defect word
`[(n_A, c_A)] ++ M₁ ++ [(n_B, c_B)] ++ M₂` (`M₁, M₂` non-positive, `c_A, c_B` positive). -/
private theorem two_pos_cut_pos {x nA nB : ℕ} {cA cB : Circuit}
    {M₁ M₂ : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)) x)
    (hx : x ≠ 1) (hA : 0 < defectZ [cA]) (hB : 0 < defectZ [cB])
    (hM1 : ∀ q ∈ M₁, defectZ [q.2] ≤ 0) (hM2 : ∀ q ∈ M₂, defectZ [q.2] ≤ 0) :
    let w := segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)
    (cA.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * cB.rise ∧
      ((nA : ℝ) < (2 / 3 : ℝ) * (lg (cycleU w) + 1) ∨
       (nA : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * cB.rise)) := by
  let segs := [(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂
  let w := segWord segs
  change (cA.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * cB.rise ∧
    ((nA : ℝ) < (2 / 3 : ℝ) * (lg (cycleU w) + 1) ∨
     (nA : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * cB.rise))
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hkB : 1 ≤ cB.rise := (hv (nB, cB) (by simp)).1
  have hlB : 1 ≤ cB.fall := (hv (nB, cB) (by simp)).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen' p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  let tailA := segWord M₁ ++ ones nB ++ [cB] ++ segWord M₂
  let suf := cA :: tailA
  have hw_eq : w = ones nA ++ suf := by
    simp [w, segs, suf, tailA, segWord_append, segWord_cons, segWord_nil, List.append_assoc]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise (by rwa [← hw_eq] : CircuitPath x (ones nA ++ suf) x) hx
  rw [← hw_eq] at h2D hrise
  -- Expand defectZ suf: drop M₁ and M₂!
  let mid := segWord M₁ ++ ones nB
  have htailA : tailA = mid ++ ([cB] ++ segWord M₂) := by simp [tailA, mid, List.append_assoc]
  have hmid_np : defectZ mid ≤ 0 := by
    rw [show mid = segWord M₁ ++ ones nB from rfl, defectZ_append_ones]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (defectZ_segWord_nonpos M₁ hM1)
  have hM2_np : defectZ (segWord M₂) ≤ 0 := defectZ_segWord_nonpos M₂ hM2
  have hsuf_le : defectZ suf ≤
      (3 : ℤ) ^ circuitOdds tailA * defectZ [cA] +
        (2 : ℤ) ^ (cA.rise + cA.fall + circuitSteps mid) * (3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB] := by
    have e1 : suf = [cA] ++ tailA := rfl
    rw [e1, defectZ_append [cA] tailA, htailA, defectZ_append mid ([cB] ++ segWord M₂),
      defectZ_append [cB] (segWord M₂),
      show circuitSteps [cA] = cA.rise + cA.fall by simp [circuitSteps],
      pow_add (2 : ℤ) (cA.rise + cA.fall)]
    have h1 : (3 : ℤ) ^ circuitOdds ([cB] ++ segWord M₂) * defectZ mid ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmid_np
    have h2 : (2 : ℤ) ^ circuitSteps [cB] * defectZ (segWord M₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hM2_np
    have h3 : (2 : ℤ) ^ (cA.rise + cA.fall) *
        ((3 : ℤ) ^ circuitOdds ([cB] ++ segWord M₂) * defectZ mid +
          (2 : ℤ) ^ circuitSteps mid *
            ((3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB] +
              (2 : ℤ) ^ circuitSteps [cB] * defectZ (segWord M₂))) ≤
        (2 : ℤ) ^ (cA.rise + cA.fall) * ((2 : ℤ) ^ circuitSteps mid *
          ((3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB])) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm : (2 : ℤ) ^ circuitSteps mid *
          ((3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB] +
            (2 : ℤ) ^ circuitSteps [cB] * defectZ (segWord M₂)) ≤
          (2 : ℤ) ^ circuitSteps mid * ((3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB]) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith only [h1, hm]
    have hr : (2 : ℤ) ^ (cA.rise + cA.fall) * (2 : ℤ) ^ circuitSteps mid * (3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB] =
        (2 : ℤ) ^ (cA.rise + cA.fall) * ((2 : ℤ) ^ circuitSteps mid * ((3 : ℤ) ^ circuitOdds (segWord M₂) * defectZ [cB])) := by
      ring
    linarith only [h3, hr]
  -- Term 1 (3^K side) and Term 2 (2^S-dual negative-drop side)
  have hK_eq : circuitOdds w = nA + (circuitOdds tailA + cA.rise) := by
    rw [hw_eq, odds_append, odds_ones, show suf = [cA] ++ tailA from rfl, odds_append,
      show circuitOdds [cA] = cA.rise by simp [circuitOdds]]; omega
  have hS_eq : circuitSteps w = 2 * nA + (cA.rise + cA.fall + circuitSteps mid) +
      (cB.rise + cB.fall) + circuitSteps (segWord M₂) := by
    rw [hw_eq, steps_append, steps_ones, show suf = [cA] ++ tailA from rfl, steps_append,
      htailA, steps_append mid, steps_append [cB],
      show circuitSteps [cA] = cA.rise + cA.fall by simp [circuitSteps],
      show circuitSteps [cB] = cB.rise + cB.fall by simp [circuitSteps]]; omega
  have hT1 : (3 : ℝ) ^ nA * ((3 : ℝ) ^ circuitOdds tailA * (defectZ [cA] : ℝ)) <
      2 * U * (cutDen w : ℝ) := by
    have hδA : (defectZ [cA] : ℝ) < 2 * (3 : ℝ) ^ cA.rise := by exact_mod_cast (defectZ_pos_bounds hA).1
    calc _ < (3 : ℝ) ^ nA * ((3 : ℝ) ^ circuitOdds tailA * (2 * (3 : ℝ) ^ cA.rise)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδA (by positivity)) (by positivity)
      _ = 2 * (3 : ℝ) ^ circuitOdds w := by rw [hK_eq, pow_add, pow_add]; ring
      _ < 2 * (U * (cutDen w : ℝ)) := mul_lt_mul_of_pos_left h3U (by norm_num)
      _ = 2 * U * (cutDen w : ℝ) := by ring
  have hT2 : (4 : ℝ) ^ nA * ((2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) *
      (3 : ℝ) ^ circuitOdds (segWord M₂) * (defectZ [cB] : ℝ)) <
      U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ cB.rise := by
    have hM2_32 : (3 : ℝ) ^ circuitOdds (segWord M₂) ≤ (2 : ℝ) ^ circuitSteps (segWord M₂) := by
      exact_mod_cast neg_segs_three_le_two hM2
    have hδB := defect_pos_dual_ratio hB hlB
    have hpos_δB : (0 : ℝ) < (defectZ [cB] : ℝ) := by exact_mod_cast hB
    have h4eq : (4 : ℝ) ^ nA = (2 : ℝ) ^ (2 * nA) := by rw [pow_mul]; norm_num
    calc _ ≤ (4 : ℝ) ^ nA * ((2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) *
            (2 : ℝ) ^ circuitSteps (segWord M₂) * (defectZ [cB] : ℝ)) := by gcongr
      _ < (4 : ℝ) ^ nA * ((2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) *
            (2 : ℝ) ^ circuitSteps (segWord M₂) * ((2 : ℝ) ^ (cB.rise + cB.fall) * (3 / 2 : ℝ) ^ cB.rise)) := by gcongr
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ cB.rise := by
            rw [hS_eq, pow_add, pow_add, pow_add, h4eq]; ring
      _ = U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ cB.rise := by rw [h2S_U]
  have hsuf_r : (defectZ suf : ℝ) ≤
      (3 : ℝ) ^ circuitOdds tailA * (defectZ [cA] : ℝ) +
        (2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) * (3 : ℝ) ^ circuitOdds (segWord M₂) * (defectZ [cB] : ℝ) := by
    exact_mod_cast hsuf_le
  have h34 : (3 : ℝ) ^ nA ≤ (4 : ℝ) ^ nA := pow_le_pow_left₀ (by norm_num) (by norm_num) nA
  constructor
  · -- Rise bound: 2^{k_A} < 4 * U * (3/2)^{k_B}
    have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cA.rise - 2) ≤ (3 : ℝ) ^ nA * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have hT2_3 : (3 : ℝ) ^ nA * ((2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) *
        (3 : ℝ) ^ circuitOdds (segWord M₂) * (defectZ [cB] : ℝ)) <
        U * (cutDen w : ℝ) * (3 / 2 : ℝ) ^ cB.rise := by
      have hpos_δB : (0 : ℝ) < (defectZ [cB] : ℝ) := by exact_mod_cast hB
      exact (mul_le_mul_of_nonneg_right h34 (by positivity)).trans_lt hT2
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ cA.rise - 2) <
        (cutDen w : ℝ) * (2 * U + U * (3 / 2 : ℝ) ^ cB.rise) := by
      have hm := mul_le_mul_of_nonneg_left hsuf_r (show (0 : ℝ) ≤ (3 : ℝ) ^ nA by positivity)
      linarith only [hrr, hm, hT1, hT2_3]
    have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
    have h32ge : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ cB.rise := by
      calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (3 / 2 : ℝ) ^ cB.rise := pow_le_pow_right₀ (by norm_num) hkB
    have hU32 : (3 / 2 : ℝ) * U ≤ U * (3 / 2 : ℝ) ^ cB.rise := by
      have := mul_le_mul_of_nonneg_left h32ge (by linarith only [hU1] : (0 : ℝ) ≤ U)
      linarith only [this]
    have h2k : (2 : ℝ) ^ cA.rise < 4 * U * (3 / 2 : ℝ) ^ cB.rise := by
      linarith only [h2, hU1, hU32]
    have h := lt_of_two_pow_lt' h2k
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' cB.rise
    norm_num at h; linarith only [h, h32]
  · -- Block bound: 2 < 2*U/3^{n_A} + U*(3/2)^{k_B}/4^{n_A}
    have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have hA_div : (3 : ℝ) ^ circuitOdds tailA * (defectZ [cA] : ℝ) <
        (2 * U / (3 : ℝ) ^ nA) * (cutDen w : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith only [hT1]
    have hB_div : (2 : ℝ) ^ (cA.rise + cA.fall + circuitSteps mid) *
        (3 : ℝ) ^ circuitOdds (segWord M₂) * (defectZ [cB] : ℝ) <
        (U * (3 / 2 : ℝ) ^ cB.rise / (4 : ℝ) ^ nA) * (cutDen w : ℝ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith only [hT2]
    have hsum : 2 < 2 * U / (3 : ℝ) ^ nA + U * (3 / 2 : ℝ) ^ cB.rise / (4 : ℝ) ^ nA := by
      have hcomb : 2 * (cutDen w : ℝ) <
          (2 * U / (3 : ℝ) ^ nA + U * (3 / 2 : ℝ) ^ cB.rise / (4 : ℝ) ^ nA) * (cutDen w : ℝ) := by
        linarith only [h2Dr, hsuf_r, hA_div, hB_div]
      exact lt_of_mul_lt_mul_right hcomb hDpos.le
    have hsplit : 1 < 2 * U / (3 : ℝ) ^ nA ∨ 1 < U * (3 / 2 : ℝ) ^ cB.rise / (4 : ℝ) ^ nA := by
      by_contra h; push Not at h; linarith only [h, hsum]
    rcases hsplit with ha | hb
    · left
      have h3lt : (3 : ℝ) ^ nA < 2 * U := (one_lt_div (by positivity)).mp ha
      have h := lt_of_three_pow_lt' h3lt
      rw [lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
      linarith only [h]
    · right
      have h4lt : (4 : ℝ) ^ nA < U * (3 / 2 : ℝ) ^ cB.rise := (one_lt_div (by positivity)).mp hb
      have h := lt_of_four_pow_lt' h4lt
      rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
      have h32 := lg_three_halves_pow_le' cB.rise
      linarith only [h, h32]

/-- Helper: negative-cut bound inside a two-positive-defect word
`[(n_A, c_A)] ++ (P ++ [(nᵢ, cᵢ)] ++ Q) ++ [(n_B, c_B)] ++ M₂`:
ONLY `c_A` and `c_B` survive, and all negative blocks contract with factor `1`! -/
private theorem two_pos_cut_neg {x nA nB nᵢ : ℕ} {cA cB cᵢ : Circuit}
    {P Q M₂ : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(nA, cA)] ++ (P ++ (nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂)) x)
    (hx : x ≠ 1) (hA : 0 < defectZ [cA]) (hB : 0 < defectZ [cB])
    (hP : ∀ q ∈ P, defectZ [q.2] ≤ 0) (hci : defectZ [cᵢ] ≤ 0)
    (hQ : ∀ q ∈ Q, defectZ [q.2] ≤ 0) (hM2 : ∀ q ∈ M₂, defectZ [q.2] ≤ 0) :
    let w := segWord ([(nA, cA)] ++ (P ++ (nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂)
    (nᵢ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * ((cA.rise : ℝ) + cB.rise)) ∧
      (cᵢ.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * ((cA.rise : ℝ) + cB.rise) := by
  let segs := [(nA, cA)] ++ (P ++ (nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂
  let w := segWord segs
  change (nᵢ : ℝ) < (1 / 2 : ℝ) * (lg (cycleU w) + (3 / 5 : ℝ) * ((cA.rise : ℝ) + cB.rise)) ∧
    (cᵢ.rise : ℝ) < 2 + lg (cycleU w) + (3 / 5 : ℝ) * ((cA.rise : ℝ) + cB.rise)
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hlA : 1 ≤ cA.fall := (hv (nA, cA) (by simp)).2
  have hlB : 1 ≤ cB.fall := (hv (nB, cB) (by simp)).2
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  -- Rotate w to start at (nᵢ, cᵢ)
  let A_w := segWord ([(nA, cA)] ++ P)
  let B_w := segWord (((nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂)
  have hw_split : w = A_w ++ B_w := by
    simp [w, segs, A_w, B_w, segWord, List.append_assoc]
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := A_w) (b := B_w) (by rwa [← hw_split]) hx
  let preB := [cᵢ] ++ segWord Q ++ ones nB
  let midBA := segWord M₂ ++ ones nA
  let postA := segWord P
  let suf := cᵢ :: (segWord Q ++ ones nB ++ [cB] ++ segWord M₂ ++ ones nA ++ [cA] ++ segWord P)
  have hrot_eq : B_w ++ A_w = ones nᵢ ++ suf := by
    simp [B_w, A_w, suf, segWord_append, segWord_cons, segWord_nil, List.append_assoc]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise (by rwa [← hrot_eq] : CircuitPath y (ones nᵢ ++ suf) y) hy
  rw [← hrot_eq] at h2D hrise
  have hD_eq : cutDen (B_w ++ A_w) = cutDen w := by
    have ho : circuitOdds (B_w ++ A_w) = circuitOdds w := by
      rw [hw_split, odds_append, odds_append, Nat.add_comm]
    have hs : circuitSteps (B_w ++ A_w) = circuitSteps w := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    unfold cutDen; rw [ho, hs]
  rw [hD_eq] at h2D hrise
  -- Drop preB, midBA, postA (all non-positive defect!)
  have hsuf_eq : suf = preB ++ ([cB] ++ (midBA ++ ([cA] ++ postA))) := by
    simp [suf, preB, midBA, postA, List.append_assoc]
  have hpreB_np : defectZ preB ≤ 0 := by
    rw [show preB = ([cᵢ] ++ segWord Q) ++ ones nB from by simp [preB, List.append_assoc],
      defectZ_append_ones, defectZ_append]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hci)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (defectZ_segWord_nonpos Q hQ)))
  have hmidBA_np : defectZ midBA ≤ 0 := by
    rw [show midBA = segWord M₂ ++ ones nA from rfl, defectZ_append_ones]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (defectZ_segWord_nonpos M₂ hM2)
  have hpostA_np : defectZ postA ≤ 0 := defectZ_segWord_nonpos P hP
  let tailB := midBA ++ ([cA] ++ postA)
  have hsuf_le : defectZ suf ≤
      (2 : ℤ) ^ circuitSteps preB * (3 : ℤ) ^ circuitOdds tailB * defectZ [cB] +
      (2 : ℤ) ^ (circuitSteps preB + (cB.rise + cB.fall) + circuitSteps midBA) *
        (3 : ℤ) ^ circuitOdds postA * defectZ [cA] := by
    rw [hsuf_eq, defectZ_append preB ([cB] ++ tailB), defectZ_append [cB] tailB,
      show tailB = midBA ++ ([cA] ++ postA) from rfl,
      defectZ_append midBA ([cA] ++ postA), defectZ_append [cA] postA,
      show circuitSteps [cB] = cB.rise + cB.fall by simp [circuitSteps],
      pow_add (2 : ℤ) (circuitSteps preB + (cB.rise + cB.fall)),
      pow_add (2 : ℤ) (circuitSteps preB)]
    have h1 : (3 : ℤ) ^ circuitOdds ([cB] ++ (midBA ++ ([cA] ++ postA))) * defectZ preB ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hpreB_np
    have h2 : (3 : ℤ) ^ circuitOdds ([cA] ++ postA) * defectZ midBA ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmidBA_np
    have h3 : (2 : ℤ) ^ circuitSteps [cA] * defectZ postA ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hpostA_np
    have h_inner : (3 : ℤ) ^ circuitOdds ([cA] ++ postA) * defectZ midBA +
        (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA] +
          (2 : ℤ) ^ circuitSteps [cA] * defectZ postA) ≤
        (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA]) := by
      have hm : (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA] +
            (2 : ℤ) ^ circuitSteps [cA] * defectZ postA) ≤
          (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA]) :=
        mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity)
      linarith only [h2, hm]
    have h_mid : (2 : ℤ) ^ (cB.rise + cB.fall) *
        ((3 : ℤ) ^ circuitOdds ([cA] ++ postA) * defectZ midBA +
          (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA] +
            (2 : ℤ) ^ circuitSteps [cA] * defectZ postA)) ≤
        (2 : ℤ) ^ (cB.rise + cB.fall) * ((2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA])) :=
      mul_le_mul_of_nonneg_left h_inner (by positivity)
    have h_out : (2 : ℤ) ^ circuitSteps preB *
        ((3 : ℤ) ^ circuitOdds (midBA ++ ([cA] ++ postA)) * defectZ [cB] +
          (2 : ℤ) ^ (cB.rise + cB.fall) *
            ((3 : ℤ) ^ circuitOdds ([cA] ++ postA) * defectZ midBA +
              (2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA] +
                (2 : ℤ) ^ circuitSteps [cA] * defectZ postA))) ≤
        (2 : ℤ) ^ circuitSteps preB *
          ((3 : ℤ) ^ circuitOdds (midBA ++ ([cA] ++ postA)) * defectZ [cB] +
            (2 : ℤ) ^ (cB.rise + cB.fall) * ((2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA]))) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_mid]) (by positivity)
    have hr : (2 : ℤ) ^ circuitSteps preB *
        ((3 : ℤ) ^ circuitOdds (midBA ++ ([cA] ++ postA)) * defectZ [cB] +
          (2 : ℤ) ^ (cB.rise + cB.fall) * ((2 : ℤ) ^ circuitSteps midBA * ((3 : ℤ) ^ circuitOdds postA * defectZ [cA]))) =
        (2 : ℤ) ^ circuitSteps preB * (3 : ℤ) ^ circuitOdds (midBA ++ ([cA] ++ postA)) * defectZ [cB] +
          (2 : ℤ) ^ circuitSteps preB * (2 : ℤ) ^ (cB.rise + cB.fall) * (2 : ℤ) ^ circuitSteps midBA *
            (3 : ℤ) ^ circuitOdds postA * defectZ [cA] := by ring
    linarith only [h1, h_out, hr]
  -- Bound both terms in ℝ using neg_segs_three_le_two
  have hS_eq : circuitSteps w = 2 * nᵢ + circuitSteps preB + (cB.rise + cB.fall) +
      circuitSteps midBA + (cA.rise + cA.fall) + circuitSteps postA := by
    have hs1 : circuitSteps w = circuitSteps (B_w ++ A_w) := by
      rw [hw_split, steps_append, steps_append, Nat.add_comm]
    rw [hs1, hrot_eq, hsuf_eq, steps_append (ones nᵢ), steps_ones,
      steps_append preB, steps_append [cB], steps_append midBA, steps_append [cA],
      show circuitSteps [cB] = cB.rise + cB.fall by simp [circuitSteps],
      show circuitSteps [cA] = cA.rise + cA.fall by simp [circuitSteps]]; omega
  have htailB_bound : (3 : ℝ) ^ circuitOdds tailB ≤
      (2 : ℝ) ^ circuitSteps midBA * (2 : ℝ) ^ (cA.rise + cA.fall) * (2 : ℝ) ^ circuitSteps postA *
        (3 / 2 : ℝ) ^ cA.rise := by
    have hK_tailB : circuitOdds tailB = circuitOdds (segWord M₂) + nA + cA.rise + circuitOdds postA := by
      simp only [tailB, midBA, odds_append, odds_ones, show circuitOdds [cA] = cA.rise by simp [circuitOdds]]; omega
    have hS_midBA : circuitSteps midBA = circuitSteps (segWord M₂) + 2 * nA := by
      simp only [midBA, steps_append, steps_ones]
    have hM2_32 : (3 : ℝ) ^ circuitOdds (segWord M₂) ≤ (2 : ℝ) ^ circuitSteps (segWord M₂) := by
      exact_mod_cast neg_segs_three_le_two hM2
    have h34nA : (3 : ℝ) ^ nA ≤ (2 : ℝ) ^ (2 * nA) := by
      have : 3 ^ nA ≤ 2 ^ (2 * nA) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) nA
      exact_mod_cast this
    have hP_32 : (3 : ℝ) ^ circuitOdds postA ≤ (2 : ℝ) ^ circuitSteps postA := by
      exact_mod_cast neg_segs_three_le_two hP
    have hcA_32 : (3 : ℝ) ^ cA.rise ≤ (2 : ℝ) ^ (cA.rise + cA.fall) * (3 / 2 : ℝ) ^ cA.rise := by
      have h2k : (2 : ℝ) ^ cA.rise ≤ (2 : ℝ) ^ (cA.rise + cA.fall) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : cA.rise ≤ cA.rise + cA.fall)
      calc (3 : ℝ) ^ cA.rise = (2 : ℝ) ^ cA.rise * (3 / 2 : ℝ) ^ cA.rise := by rw [div_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2k (by positivity)
    rw [hK_tailB, hS_midBA, pow_add, pow_add, pow_add, pow_add]
    calc (3 : ℝ) ^ circuitOdds (segWord M₂) * (3 : ℝ) ^ nA * (3 : ℝ) ^ cA.rise * (3 : ℝ) ^ circuitOdds postA
        ≤ (2 : ℝ) ^ circuitSteps (segWord M₂) * (2 : ℝ) ^ (2 * nA) *
            ((2 : ℝ) ^ (cA.rise + cA.fall) * (3 / 2 : ℝ) ^ cA.rise) * (2 : ℝ) ^ circuitSteps postA := by
          gcongr
      _ = _ := by ring
  have hP_32 : (3 : ℝ) ^ circuitOdds postA ≤ (2 : ℝ) ^ circuitSteps postA := by
    exact_mod_cast neg_segs_three_le_two hP
  have hδA := defect_pos_dual_ratio hA hlA
  have hδB := defect_pos_dual_ratio hB hlB
  have h4eq : (4 : ℝ) ^ nᵢ = (2 : ℝ) ^ (2 * nᵢ) := by rw [pow_mul]; norm_num
  have hT_B : (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps preB * (3 : ℝ) ^ circuitOdds tailB * (defectZ [cB] : ℝ)) <
      (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
    have hpos_δB : (0 : ℝ) < (defectZ [cB] : ℝ) := by exact_mod_cast hB
    calc _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps preB *
            ((2 : ℝ) ^ circuitSteps midBA * (2 : ℝ) ^ (cA.rise + cA.fall) * (2 : ℝ) ^ circuitSteps postA *
              (3 / 2 : ℝ) ^ cA.rise) * (defectZ [cB] : ℝ)) := by gcongr
      _ < (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ circuitSteps preB *
            ((2 : ℝ) ^ circuitSteps midBA * (2 : ℝ) ^ (cA.rise + cA.fall) * (2 : ℝ) ^ circuitSteps postA *
              (3 / 2 : ℝ) ^ cA.rise) * ((2 : ℝ) ^ (cB.rise + cB.fall) * (3 / 2 : ℝ) ^ cB.rise)) := by gcongr
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
            rw [hS_eq, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, h4eq]; ring
  have hT_A : (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (circuitSteps preB + (cB.rise + cB.fall) + circuitSteps midBA) *
      (3 : ℝ) ^ circuitOdds postA * (defectZ [cA] : ℝ)) <
      (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
    have hpos_δA : (0 : ℝ) < (defectZ [cA] : ℝ) := by exact_mod_cast hA
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ cB.rise := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (circuitSteps preB + (cB.rise + cB.fall) + circuitSteps midBA) *
            (2 : ℝ) ^ circuitSteps postA * (defectZ [cA] : ℝ)) := by gcongr
      _ < (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (circuitSteps preB + (cB.rise + cB.fall) + circuitSteps midBA) *
            (2 : ℝ) ^ circuitSteps postA * ((2 : ℝ) ^ (cA.rise + cA.fall) * (3 / 2 : ℝ) ^ cA.rise)) := by gcongr
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ cA.rise := by
            rw [hS_eq, pow_add, pow_add, pow_add, pow_add, pow_add, h4eq]; ring
      _ ≤ (2 : ℝ) ^ circuitSteps w * ((3 / 2 : ℝ) ^ cA.rise * (3 / 2 : ℝ) ^ cB.rise) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hge1) (by positivity)
      _ = (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by rw [pow_add]
  have h4n_suf : (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) <
      2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
    have hsuf_r : (defectZ suf : ℝ) ≤
        (2 : ℝ) ^ circuitSteps preB * (3 : ℝ) ^ circuitOdds tailB * (defectZ [cB] : ℝ) +
        (2 : ℝ) ^ (circuitSteps preB + (cB.rise + cB.fall) + circuitSteps midBA) *
          (3 : ℝ) ^ circuitOdds postA * (defectZ [cA] : ℝ) := by exact_mod_cast hsuf_le
    have hm := mul_le_mul_of_nonneg_left hsuf_r (show (0 : ℝ) ≤ (4 : ℝ) ^ nᵢ by positivity)
    linarith only [hm, hT_B, hT_A]
  have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
  constructor
  · have h4lt : (4 : ℝ) ^ nᵢ < U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
      have h1 : (2 * (cutDen w : ℝ)) * (4 : ℝ) ^ nᵢ <
          (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise)) := by
        calc _ = (4 : ℝ) ^ nᵢ * (2 * (cutDen w : ℝ)) := by ring
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_left h2Dr (by positivity)
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := h4n_suf
          _ = (2 * (cutDen w : ℝ)) * (U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise)) := by rw [h2S_U]; ring
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have h := lt_of_four_pow_lt' h4lt
    rw [lg_mul (by linarith only [hU1]) (by positivity)] at h
    have h32 := lg_three_halves_pow_le' (cA.rise + cB.rise)
    push_cast at h32; linarith only [h, h32]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h34 : (3 : ℝ) ^ nᵢ ≤ (4 : ℝ) ^ nᵢ := pow_le_pow_left₀ (by norm_num) (by norm_num) nᵢ
    have h2lt : (2 : ℝ) ^ cᵢ.rise < 4 * U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) <
          (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise)) := by
        calc _ ≤ (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := hrr
          _ ≤ (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := mul_le_mul_of_nonneg_right h34 (by linarith only [h2Dr, hDpos])
          _ < 2 * (2 : ℝ) ^ circuitSteps w * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) := h4n_suf
          _ = (cutDen w : ℝ) * (2 * U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise)) := by rw [h2S_U]; ring
      have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
      have hprod1 : (1 : ℝ) ≤ U * (3 / 2 : ℝ) ^ (cA.rise + cB.rise) :=
        one_le_mul_of_one_le_of_one_le hU1.le (one_le_pow₀ (by norm_num))
      linarith only [h2, hprod1]
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (cA.rise + cB.rise)
    push_cast at h32; norm_num at h; linarith only [h, h32]

/-- **General `q = 2` Positive-Defect Linear `K`-Bound (All `r ≥ 2`!):**
For ANY word `segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)` with two positive-defect circuits
`cA, cB` and arbitrarily many (`r - 2`) non-positive-defect segments in `M₁, M₂`,
`K ≤ (6 * r - 9 / 2) * lg (cycleU w) + (11 * r - 9)` where `r = M₁.length + M₂.length + 2`.
Growth is strictly LINEAR in `r` (not exponential!) because `neg_segs_three_le_two` gives
contraction factor `1` on every negative block and `α = lg(3/2) < 3/5 < 1` on the two positive cuts! -/
theorem two_pos_defect_K_bound {x nA nB : ℕ} {cA cB : Circuit} {M₁ M₂ : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)) x)
    (hx : x ≠ 1) (hA : 0 < defectZ [cA]) (hB : 0 < defectZ [cB])
    (hM1 : ∀ q ∈ M₁, defectZ [q.2] ≤ 0) (hM2 : ∀ q ∈ M₂, defectZ [q.2] ≤ 0) :
    let w := segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)
    let r : ℝ := (M₁.length + M₂.length + 2 : ℕ)
    (circuitOdds w : ℝ) ≤ (6 * r - 9 / 2) * lg (cycleU w) + (11 * r - 9) := by
  let segs := [(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂
  let w := segWord segs
  change (circuitOdds w : ℝ) ≤
    (6 * ((M₁.length + M₂.length + 2 : ℕ) : ℝ) - 9 / 2) * lg (cycleU w) +
      (11 * ((M₁.length + M₂.length + 2 : ℕ) : ℝ) - 9)
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  have hU1 := cycleU_gt_one p ne
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) hU1; rwa [lg_one] at this
  -- Cut A
  obtain ⟨hkA, hnA_or⟩ := two_pos_cut_pos p hx hA hB hM1 hM2
  -- Rotate to Cut B: [(nB, cB)] ++ M₂ ++ [(nA, cA)] ++ M₁
  let seg1 := [(nA, cA)] ++ M₁
  let seg2 := [(nB, cB)] ++ M₂
  have hw_sp : w = segWord seg1 ++ segWord seg2 := by
    simp [w, segs, seg1, seg2, segWord, List.append_assoc]
  obtain ⟨yB, hyB, pyB⟩ := circuitPath_rotate_nontrivial
    (a := segWord seg1) (b := segWord seg2) (by rwa [← hw_sp]) hx
  have hrotB : segWord seg2 ++ segWord seg1 = segWord ([(nB, cB)] ++ M₂ ++ [(nA, cA)] ++ M₁) := by
    simp [seg1, seg2, segWord, List.append_assoc]
  have pyB' : CircuitPath yB (segWord ([(nB, cB)] ++ M₂ ++ [(nA, cA)] ++ M₁)) yB := by rwa [← hrotB]
  have hUB : cycleU (segWord ([(nB, cB)] ++ M₂ ++ [(nA, cA)] ++ M₁)) = U := by
    rw [← hrotB, cycleU_rotate, ← hw_sp]
  obtain ⟨hkB, hnB_or⟩ := two_pos_cut_pos pyB' hyB hB hA hM2 hM1
  rw [hUB] at hkB hnB_or
  -- Contraction: kA + kB < 5 L + 10, kA < (5/2) L + 5, kB < (5/2) L + 5
  have hk_sum : (cA.rise : ℝ) + cB.rise < 5 * L + 10 := by linarith only [hkA, hkB]
  have hkA_bd : (cA.rise : ℝ) < (5 / 2 : ℝ) * L + 5 := by linarith only [hkA, hkB]
  have hkB_bd : (cB.rise : ℝ) < (5 / 2 : ℝ) * L + 5 := by linarith only [hkA, hkB]
  have hnA_bd : (nA : ℝ) < (5 / 4 : ℝ) * L + 3 / 2 := by
    rcases hnA_or with h1 | h2
    · linarith only [h1, hLpos]
    · linarith only [h2, hkB_bd]
  have hnB_bd : (nB : ℝ) < (5 / 4 : ℝ) * L + 3 / 2 := by
    rcases hnB_or with h1 | h2
    · linarith only [h1, hLpos]
    · linarith only [h2, hkA_bd]
  -- Sum over all negative segments in M₁
  have hM1_sum : ∀ (P Q : List (ℕ × Circuit)), M₁ = P ++ Q →
      ((segTriv P + segNtOdds P : ℕ) : ℝ) ≤ (6 * L + 11) * (P.length : ℝ) := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _ _; simp [segTriv_nil, segNtOdds_nil]
    | append_singleton P' q ih =>
      intro Q hPQ
      rcases q with ⟨nᵢ, cᵢ⟩
      have hsp : M₁ = P' ++ (nᵢ, cᵢ) :: Q := by simpa [List.append_assoc] using hPQ
      have hih := ih ((nᵢ, cᵢ) :: Q) hsp
      have p_eq : CircuitPath x (segWord ([(nA, cA)] ++ (P' ++ (nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂)) x := by
        simpa [← hsp] using p
      obtain ⟨hnᵢ, hkᵢ⟩ := two_pos_cut_neg p_eq hx hA hB
        (fun r hr => hM1 r (by rw [hsp]; simp [hr]))
        (hM1 (nᵢ, cᵢ) (by rw [hsp]; simp))
        (fun r hr => hM1 r (by rw [hsp]; simp [hr])) hM2
      have hUeq : cycleU (segWord ([(nA, cA)] ++ (P' ++ (nᵢ, cᵢ) :: Q) ++ [(nB, cB)] ++ M₂)) = U := by
        rw [← hsp]
      rw [hUeq] at hnᵢ hkᵢ
      have hlen : (P' ++ [(nᵢ, cᵢ)]).length = P'.length + 1 := by simp
      have hnt : segNtOdds (P' ++ [(nᵢ, cᵢ)]) = segNtOdds P' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      have htr : segTriv (P' ++ [(nᵢ, cᵢ)]) = segTriv P' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      rw [hlen, hnt, htr]; push_cast at hih ⊢
      linarith only [hih, hnᵢ, hkᵢ, hk_sum]
  -- Sum over all negative segments in M₂ (by applying the same to pyB'!)
  have hM2_sum : ∀ (P Q : List (ℕ × Circuit)), M₂ = P ++ Q →
      ((segTriv P + segNtOdds P : ℕ) : ℝ) ≤ (6 * L + 11) * (P.length : ℝ) := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _ _; simp [segTriv_nil, segNtOdds_nil]
    | append_singleton P' q ih =>
      intro Q hPQ
      rcases q with ⟨nᵢ, cᵢ⟩
      have hsp : M₂ = P' ++ (nᵢ, cᵢ) :: Q := by simpa [List.append_assoc] using hPQ
      have p_eq : CircuitPath yB (segWord ([(nB, cB)] ++ (P' ++ (nᵢ, cᵢ) :: Q) ++ [(nA, cA)] ++ M₁)) yB := by
        simpa [← hsp] using pyB'
      have hih := ih ((nᵢ, cᵢ) :: Q) hsp
      obtain ⟨hnᵢ, hkᵢ⟩ := two_pos_cut_neg p_eq hyB hB hA
        (fun r hr => hM2 r (by rw [hsp]; simp [hr]))
        (hM2 (nᵢ, cᵢ) (by rw [hsp]; simp))
        (fun r hr => hM2 r (by rw [hsp]; simp [hr])) hM1
      have hUeq : cycleU (segWord ([(nB, cB)] ++ (P' ++ (nᵢ, cᵢ) :: Q) ++ [(nA, cA)] ++ M₁)) = U := by
        rw [← hsp, hUB]
      rw [hUeq] at hnᵢ hkᵢ
      have hlen : (P' ++ [(nᵢ, cᵢ)]).length = P'.length + 1 := by simp
      have hnt : segNtOdds (P' ++ [(nᵢ, cᵢ)]) = segNtOdds P' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      have htr : segTriv (P' ++ [(nᵢ, cᵢ)]) = segTriv P' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      rw [hlen, hnt, htr]; push_cast at hih ⊢
      linarith only [hih, hnᵢ, hkᵢ, hk_sum]
  have h1 := hM1_sum M₁ [] (by simp)
  have h2 := hM2_sum M₂ [] (by simp)
  have hKtot : (circuitOdds w : ℝ) = (nA : ℝ) + (cA.rise : ℝ) + (nB : ℝ) + (cB.rise : ℝ) +
      ((segTriv M₁ + segNtOdds M₁ : ℕ) : ℝ) + ((segTriv M₂ + segNtOdds M₂ : ℕ) : ℝ) := by
    have hnat : circuitOdds w = nA + cA.rise + nB + cB.rise +
        (segTriv M₁ + segNtOdds M₁) + (segTriv M₂ + segNtOdds M₂) := by
      simp only [w, segs, odds_segWord, segTriv_append, segNtOdds_append,
        segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  push_cast at hKtot h1 h2 ⊢
  linarith only [hKtot, hnA_bd, hnB_bd, hk_sum, h1, h2]

/-- **Pillar 2 Flagship — Unconditional Exclusion for ALL `r ≤ 512` Perturbations with `≤ 2` Positive Defects!**
No nontrivial positive Collatz cycle exists on ANY segmented word
`segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)` with `M₁.length + M₂.length + 2 ≤ 512`
and `∀ q ∈ M₁, defectZ [q.2] ≤ 0`, `∀ q ∈ M₂, defectZ [q.2] ≤ 0` (covering `0`, `1`, or `2`
positive defects in arbitrary positions, for ALL trivial block lengths and ALL rises/falls). -/
theorem two_pos_defect_no_cycle_le_512 {x nA nB : ℕ} {cA cB : Circuit} {M₁ M₂ : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂)) x)
    (hr : M₁.length + M₂.length + 2 ≤ 512)
    (hM1 : ∀ q ∈ M₁, defectZ [q.2] ≤ 0) (hM2 : ∀ q ∈ M₂, defectZ [q.2] ≤ 0) : x = 1 := by
  by_contra hx
  let segs := [(nA, cA)] ++ M₁ ++ [(nB, cB)] ++ M₂
  let w := segWord segs
  have ne : w ≠ [] := by simp [w, segs, segWord_append, segWord_cons]
  by_cases hA : 0 < defectZ [cA]
  · by_cases hB : 0 < defectZ [cB]
    · have hK := two_pos_defect_K_bound p hx hA hB hM1 hM2
      have hU1 := cycleU_gt_one p ne
      have hLpos : 0 < lg (cycleU w) := by
        have := lg_lt_lg (by norm_num) hU1; rwa [lg_one] at this
      have hrR : ((M₁.length + M₂.length + 2 : ℕ) : ℝ) ≤ 512 := by exact_mod_cast hr
      have hlin : (circuitOdds w : ℝ) ≤ (6 * 512 - 9 / 2) * lg (cycleU w) + (11 * 512 - 9) := by
        have h1 : (6 * ((M₁.length + M₂.length + 2 : ℕ) : ℝ) - 9 / 2) * lg (cycleU w) ≤
            (6 * 512 - 9 / 2) * lg (cycleU w) :=
          mul_le_mul_of_nonneg_right (by linarith) hLpos.le
        linarith only [hK, h1, hrR]
      exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)
    · -- Only cA > 0; rotate to put (nA, cA) at the end
      let pref := M₁ ++ [(nB, cB)] ++ M₂
      have hw_sp : w = segWord [(nA, cA)] ++ segWord pref := by
        simp [w, segs, pref, segWord, List.append_assoc]
      obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
        (a := segWord [(nA, cA)]) (b := segWord pref) (by rwa [← hw_sp]) hx
      have py' : CircuitPath y (segWord (pref ++ [(nA, cA)])) y := by
        simpa [segWord_append] using py
      have hneg_pref : ∀ q ∈ pref, defectZ [q.2] ≤ 0 := by
        intro q hq
        simp only [pref, List.mem_append, List.mem_singleton] at hq
        rcases hq with (h1 | rfl) | h2
        · exact hM1 q h1
        · exact not_lt.mp hB
        · exact hM2 q h2
      have hr1 : pref.length + 1 ≤ 1292 := by simp [pref]; omega
      exact hy (single_pos_defect_no_cycle_le_1292 py' hr1 hneg_pref)
  · by_cases hB : 0 < defectZ [cB]
    · -- Only cB > 0; rotate to put (nB, cB) at the end
      let pref := M₂ ++ [(nA, cA)] ++ M₁
      have hw_sp : w = segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)]) ++ segWord M₂ := by
        simp [w, segs, segWord_append]
      obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
        (a := segWord ([(nA, cA)] ++ M₁ ++ [(nB, cB)])) (b := segWord M₂) (by rwa [← hw_sp]) hx
      have py' : CircuitPath y (segWord (pref ++ [(nB, cB)])) y := by
        simpa [pref, segWord_append, List.append_assoc] using py
      have hneg_pref : ∀ q ∈ pref, defectZ [q.2] ≤ 0 := by
        intro q hq
        simp only [pref, List.mem_append, List.mem_singleton] at hq
        rcases hq with (h2 | rfl) | h1
        · exact hM2 q h2
        · exact not_lt.mp hA
        · exact hM1 q h1
      have hr1 : pref.length + 1 ≤ 1292 := by simp [pref]; omega
      exact hy (single_pos_defect_no_cycle_le_1292 py' hr1 hneg_pref)
    · exact hx (all_nonpos_no_cycle p (by simp) (by
        intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with ((rfl | h1) | rfl) | h2
        · exact not_lt.mp hA
        · exact hM1 q h1
        · exact not_lt.mp hB
        · exact hM2 q h2))

end OneAndTwoPositiveDefects

/-! ## Section 3: Pillar 1 — Smashing the `r = 4` Alternating Barrier (`four_perturbation_no_cycle`, All 16/16!) -/

section FourPerturbationComplete

/-- **Unconditional `r = 4` Alternating Exclusion (`(-, +, -, +)` and `(+, -, +, -)`):**
Closes the final 2 of 16 sign classes of `r = 4` that were blocked by Wave 15C's Method-B
Perron eigenvalue `1.412 > 1`, via `2^S`-dual negative-drop contraction (`α = lg(3/2) < 3/5 < 1`). -/
theorem four_perturbation_alternating_no_cycle
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x)
    (halt : (defectZ [⟨k₁, l₁⟩] ≤ 0 ∧ 0 < defectZ [⟨k₂, l₂⟩] ∧
              defectZ [⟨k₃, l₃⟩] ≤ 0 ∧ 0 < defectZ [⟨k₄, l₄⟩]) ∨
            (0 < defectZ [⟨k₁, l₁⟩] ∧ defectZ [⟨k₂, l₂⟩] ≤ 0 ∧
              0 < defectZ [⟨k₃, l₃⟩] ∧ defectZ [⟨k₄, l₄⟩] ≤ 0)) : x = 1 := by
  by_contra hx
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  rcases halt with ⟨h1, _, h3, _⟩ | ⟨_, h2, _, h4⟩
  · -- (-, +, -, +): rotate to (+, -, +, -)
    have hsp : ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] =
        (ones n₁ ++ [c₁]) ++ (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) := by
      simp [List.append_assoc]
    obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial
      (a := ones n₁ ++ [c₁]) (b := ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄])
      (by rwa [← hsp]) hx
    have hseg : segWord ([(n₂, c₂)] ++ [(n₃, c₃)] ++ [(n₄, c₄)] ++ [(n₁, c₁)]) =
        (ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄]) ++ (ones n₁ ++ [c₁]) := by
      simp [segWord_cons, segWord_nil, List.append_assoc]
    exact hy (two_pos_defect_no_cycle_le_512 (by rwa [hseg]) (by simp)
      (by intro q hq; simp at hq; subst hq; exact h3)
      (by intro q hq; simp at hq; subst hq; exact h1))
  · -- (+, -, +, -): already in canonical two_pos form!
    have hseg : segWord ([(n₁, c₁)] ++ [(n₂, c₂)] ++ [(n₃, c₃)] ++ [(n₄, c₄)]) =
        ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] := by
      simp [segWord_cons, segWord_nil, List.append_assoc]
    exact hx (two_pos_defect_no_cycle_le_512 (by rwa [hseg]) (by simp)
      (by intro q hq; simp at hq; subst hq; exact h2)
      (by intro q hq; simp at hq; subst hq; exact h4))

/-- **Pillar 1 Flagship — 100% Unconditional Exclusion of ALL 4-Perturbation Collatz Cycles (ALL 16/16 Sign Classes!):**
No nontrivial positive Collatz cycle exists on ANY four-perturbation word
`ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]`,
for ALL trivial block lengths `n₁, n₂, n₃, n₄ : ℕ` and ALL rises/falls `kᵢ, lᵢ : ℕ`! -/
theorem four_perturbation_no_cycle
    (n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x) :
    x = 1 := by
  by_cases h1 : defectZ [⟨k₁, l₁⟩] ≤ 0 ∧ 0 < defectZ [⟨k₂, l₂⟩] ∧
                defectZ [⟨k₃, l₃⟩] ≤ 0 ∧ 0 < defectZ [⟨k₄, l₄⟩]
  · exact four_perturbation_alternating_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p (Or.inl h1)
  · by_cases h2 : 0 < defectZ [⟨k₁, l₁⟩] ∧ defectZ [⟨k₂, l₂⟩] ≤ 0 ∧
                  0 < defectZ [⟨k₃, l₃⟩] ∧ defectZ [⟨k₄, l₄⟩] ≤ 0
    · exact four_perturbation_alternating_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p (Or.inr h2)
    · exact four_perturbation_non_alternating_no_cycle n₁ n₂ n₃ n₄ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x p h1 h2

end FourPerturbationComplete

/-! ## Section 4: Pillar 2b — Complete `r = 5` Exclusion (All 32/32 Sign Classes!) & Exact `r = 6` Barrier -/

section FivePerturbationComplete

/-- **Sign-Aware Universal Method B+ Defect Bound (arbitrary length `B`!):**
For ANY list of valid segments `B` (`1 ≤ c.rise ∧ 1 ≤ c.fall`),
`defectZ (segWord B) ≤ 3 * 2 ^ circuitSteps (segWord B) * (3 / 2) ^ segPosOdds B`.
Only positive-defect circuits contribute `(3 / 2) ^ k`; negative-defect circuits drop out
with factor `1`! -/
theorem neg_aware_methodB_defect_bound {B : List (ℕ × Circuit)}
    (hvalid : ∀ q ∈ B, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall) :
    (defectZ (segWord B) : ℝ) ≤
      3 * (2 : ℝ) ^ circuitSteps (segWord B) * (3 / 2 : ℝ) ^ segPosOdds B := by
  induction B with
  | nil => simp [segWord, defectZ_nil, circuitSteps, segPosOdds]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hk : 1 ≤ c.rise := (hvalid (n, c) (by simp)).1
    have hl : 1 ≤ c.fall := (hvalid (n, c) (by simp)).2
    have hrest_v : ∀ r ∈ rest, 1 ≤ r.2.rise ∧ 1 ≤ r.2.fall := fun r hr => hvalid r (by simp [hr])
    have ih' := ih hrest_v
    rw [segWord_cons, segPosOdds_cons, defectZ_ones_append,
      show c :: segWord rest = [c] ++ segWord rest from rfl, defectZ_append,
      steps_append, steps_ones, steps_append,
      show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps]]
    push_cast
    have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
    have hS : (2 : ℝ) ^ (2 * n + (c.rise + c.fall + circuitSteps (segWord rest))) =
        (4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) := by
      rw [pow_add, pow_add, h4eq]; ring
    rw [hS]
    by_cases hpos : 0 < defectZ [c]
    · simp only [hpos, ↓reduceIte, pow_add (3 / 2 : ℝ)]
      have htail := neg_aware_tail_bound (fun r hr => (hrest_v r hr).2)
      have hδ := defect_pos_dual_ratio hpos hl
      have hpos_δ : (0 : ℝ) < (defectZ [c] : ℝ) := by exact_mod_cast hpos
      have ht1 : (4 : ℝ) ^ n * ((3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ)) ≤
          (4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
            ((3 / 2 : ℝ) ^ c.rise * (3 / 2 : ℝ) ^ segPosOdds rest) := by
        have hm : (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) ≤
            ((2 : ℝ) ^ circuitSteps (segWord rest) * (3 / 2 : ℝ) ^ segPosOdds rest) *
              ((2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise) :=
          mul_le_mul htail hδ.le hpos_δ.le (by positivity)
        have hm' := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity)
        linarith only [hm']
      have h32k : (3 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ c.rise := by
        have h1 : (3 / 2 : ℝ) ^ 1 ≤ (3 / 2 : ℝ) ^ c.rise := pow_le_pow_right₀ (by norm_num) hk
        norm_num at h1; linarith
      have ht2 : (4 : ℝ) ^ n * ((2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ)) ≤
          2 * ((4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
            ((3 / 2 : ℝ) ^ c.rise * (3 / 2 : ℝ) ^ segPosOdds rest)) := by
        calc _ ≤ (4 : ℝ) ^ n * ((2 : ℝ) ^ (c.rise + c.fall) *
              (3 * (2 : ℝ) ^ circuitSteps (segWord rest) * (3 / 2 : ℝ) ^ segPosOdds rest)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih' (by positivity)) (by positivity)
          _ = 3 * ((4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
              (3 / 2 : ℝ) ^ segPosOdds rest) := by ring
          _ ≤ (2 * (3 / 2 : ℝ) ^ c.rise) * ((4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) *
              (2 : ℝ) ^ circuitSteps (segWord rest) * (3 / 2 : ℝ) ^ segPosOdds rest) :=
              mul_le_mul_of_nonneg_right h32k (by positivity)
          _ = _ := by ring
      linarith only [ht1, ht2]
    · simp only [hpos, ↓reduceIte, zero_add]
      have hnp : (defectZ [c] : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hpos
      have ht1 : (4 : ℝ) ^ n * ((3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp)
      have ht2 : (4 : ℝ) ^ n * ((2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ)) ≤
          3 * ((4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest)) *
            (3 / 2 : ℝ) ^ segPosOdds rest := by
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih' (show (0 : ℝ) ≤ (2 : ℝ) ^ (c.rise + c.fall) by positivity))
          (show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity)
        linarith only [hm]
      linarith only [ht1, ht2]

/-- Tight induction for `methodA_pos_defect_bound` with exact geometric constant `2^(|A|+2) - 2`. -/
private theorem methodA_pos_defect_bound_tight {c₀ : Circuit} {A : List (ℕ × Circuit)}
    (h0 : 0 < defectZ [c₀]) (hA : ∀ q ∈ A, 0 < defectZ [q.2]) :
    (defectZ (c₀ :: segWord A) : ℝ) <
      ((2 : ℝ) ^ (A.length + 2) - 2) * (4 / 3 : ℝ) ^ segTriv A *
        (3 : ℝ) ^ circuitOdds (c₀ :: segWord A) := by
  induction A generalizing c₀ with
  | nil =>
    simp only [segWord_nil, List.length_nil, zero_add, segTriv_nil, pow_zero, mul_one,
      show circuitOdds [c₀] = c₀.rise by simp [circuitOdds]]
    have hδ : (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast (defectZ_pos_bounds h0).1
    norm_num; exact hδ
  | cons q rest ih =>
    rcases q with ⟨n₁, c₁⟩
    have h1 : 0 < defectZ [c₁] := hA (n₁, c₁) (by simp)
    have hrest : ∀ r ∈ rest, 0 < defectZ [r.2] := fun r hr => hA r (by simp [hr])
    have ih' := ih h1 hrest
    rw [segWord_cons, show c₀ :: (ones n₁ ++ c₁ :: segWord rest) = [c₀] ++ (ones n₁ ++ (c₁ :: segWord rest)) from rfl,
      defectZ_append, defectZ_ones_append, odds_append, odds_append, odds_ones, odds_append, odds_ones,
      show circuitOdds [c₀] = c₀.rise by simp [circuitOdds],
      show circuitSteps [c₀] = c₀.rise + c₀.fall by simp [circuitSteps],
      List.length_cons, segTriv_cons]
    push_cast
    have hδ0 : (defectZ [c₀] : ℝ) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast (defectZ_pos_bounds h0).1
    have h2s0 : (2 : ℝ) ^ (c₀.rise + c₀.fall) < 2 * (3 : ℝ) ^ c₀.rise := by exact_mod_cast (defectZ_pos_bounds h0).2
    have h43 : (4 : ℝ) ^ n₁ = (4 / 3 : ℝ) ^ n₁ * (3 : ℝ) ^ n₁ := by
      rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have hge1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ (n₁ + segTriv rest) := one_le_pow₀ (by norm_num)
    set P : ℝ := (3 : ℝ) ^ (c₀.rise + (n₁ + circuitOdds (c₁ :: segWord rest)))
    have hP_eq : P = (3 : ℝ) ^ c₀.rise * (3 : ℝ) ^ n₁ * (3 : ℝ) ^ circuitOdds (c₁ :: segWord rest) := by
      simp only [P, pow_add]; ring
    have hcoef_pos : (0 : ℝ) < (2 : ℝ) ^ (rest.length + 2) - 2 := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ (rest.length + 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ rest.length + 2)
      linarith
    have ht1 : (3 : ℝ) ^ (n₁ + circuitOdds (c₁ :: segWord rest)) * (defectZ [c₀] : ℝ) <
        2 * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P := by
      calc _ < (3 : ℝ) ^ (n₁ + circuitOdds (c₁ :: segWord rest)) * (2 * (3 : ℝ) ^ c₀.rise) :=
            mul_lt_mul_of_pos_left hδ0 (by positivity)
        _ = 2 * P := by rw [hP_eq, pow_add]; ring
        _ ≤ 2 * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P := by
            have := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ 2 * P by positivity)
            linarith only [this]
    have ht2 : (2 : ℝ) ^ (c₀.rise + c₀.fall) * ((4 : ℝ) ^ n₁ * (defectZ (c₁ :: segWord rest) : ℝ)) <
        2 * ((2 : ℝ) ^ (rest.length + 2) - 2) * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P := by
      have hmul : (2 : ℝ) ^ (c₀.rise + c₀.fall) * (defectZ (c₁ :: segWord rest) : ℝ) <
          (2 * (3 : ℝ) ^ c₀.rise) * (((2 : ℝ) ^ (rest.length + 2) - 2) * (4 / 3 : ℝ) ^ segTriv rest *
            (3 : ℝ) ^ circuitOdds (c₁ :: segWord rest)) := by
        by_cases hdn : 0 ≤ (defectZ (c₁ :: segWord rest) : ℝ)
        · exact mul_lt_mul'' h2s0 ih' (by positivity) hdn
        · have hle0 : (2 : ℝ) ^ (c₀.rise + c₀.fall) * (defectZ (c₁ :: segWord rest) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hdn)
          exact hle0.trans_lt (by positivity)
      calc _ = (4 : ℝ) ^ n₁ * ((2 : ℝ) ^ (c₀.rise + c₀.fall) * (defectZ (c₁ :: segWord rest) : ℝ)) := by ring
        _ < (4 : ℝ) ^ n₁ * ((2 * (3 : ℝ) ^ c₀.rise) * (((2 : ℝ) ^ (rest.length + 2) - 2) *
              (4 / 3 : ℝ) ^ segTriv rest * (3 : ℝ) ^ circuitOdds (c₁ :: segWord rest))) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
        _ = 2 * ((2 : ℝ) ^ (rest.length + 2) - 2) * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P := by
            rw [h43, hP_eq, pow_add (4 / 3 : ℝ) n₁]; ring
    have hpow_step : (2 : ℝ) ^ (rest.length + 1 + 2) - 2 = 2 + 2 * ((2 : ℝ) ^ (rest.length + 2) - 2) := by
      rw [show rest.length + 1 + 2 = (rest.length + 2) + 1 by omega, pow_succ]; ring
    have hring : ((2 : ℝ) ^ (rest.length + 1 + 2) - 2) * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P =
        2 * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P +
          2 * ((2 : ℝ) ^ (rest.length + 2) - 2) * (4 / 3 : ℝ) ^ (n₁ + segTriv rest) * P := by
      rw [hpow_step]; ring
    linarith only [ht1, ht2, hring]

/-- **All-Positive Prefix Mode A Defect Bound:**
If `0 < defectZ [c₀]` and every segment in `A` has `0 < defectZ [q.2]`, then
`defectZ (c₀ :: segWord A) < 2^(A.length + 2) * (4/3)^(segTriv A) * 3^(circuitOdds (c₀ :: segWord A))`. -/
theorem methodA_pos_defect_bound {c₀ : Circuit} {A : List (ℕ × Circuit)}
    (h0 : 0 < defectZ [c₀]) (hA : ∀ q ∈ A, 0 < defectZ [q.2]) :
    (defectZ (c₀ :: segWord A) : ℝ) <
      (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A *
        (3 : ℝ) ^ circuitOdds (c₀ :: segWord A) := by
  have h := methodA_pos_defect_bound_tight h0 hA
  have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds (c₀ :: segWord A) := by positivity
  nlinarith only [h, hp]

/-- **Universal Hybrid Mode A / Mode B+ Split Cut:**
For ANY closed path on `segWord (((n₀, c₀) :: A) ++ B)` where `0 < defectZ [c₀]` and every segment
in `A` has `0 < defectZ [q.2]` (while `B` is completely arbitrary!), we have:
- `n₀ < (2/3) * ((A.length + 2) + (5/12) * segTriv A + L) ∨ n₀ < (1/2) * (2 + L + (3/5) * segPosOdds B)`,
- `c₀.rise < (A.length + 4) + (5/12) * segTriv A + L ∨ c₀.rise < 4 + L + (3/5) * segPosOdds B`. -/
private theorem segWord_split_cut {x n₀ : ℕ} {c₀ : Circuit} {A B : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (((n₀, c₀) :: A) ++ B)) x) (hx : x ≠ 1)
    (h0 : 0 < defectZ [c₀]) (hA : ∀ q ∈ A, 0 < defectZ [q.2]) :
    let w := segWord (((n₀, c₀) :: A) ++ B)
    let L := lg (cycleU w)
    ((n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∨
     (n₀ : ℝ) < (1 / 2 : ℝ) * (2 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ))) ∧
    ((c₀.rise : ℝ) < ((A.length : ℝ) + 4) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L ∨
     (c₀.rise : ℝ) < 4 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ)) := by
  let w := segWord (((n₀, c₀) :: A) ++ B)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change ((n₀ : ℝ) < (2 / 3 : ℝ) * (((A.length : ℝ) + 2) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L) ∨
    (n₀ : ℝ) < (1 / 2 : ℝ) * (2 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ))) ∧
    ((c₀.rise : ℝ) < ((A.length : ℝ) + 4) + (5 / 12 : ℝ) * (segTriv A : ℝ) + L ∨
    (c₀.rise : ℝ) < 4 + L + (3 / 5 : ℝ) * (segPosOdds B : ℝ))
  have ne : w ≠ [] := by simp [w, segWord_append, segWord_cons]
  have hv := segWord_valid_of_path p
  have hvB : ∀ q ∈ B, 1 ≤ q.2.rise ∧ 1 ≤ q.2.fall := fun q hq => hv q (by simp [hq])
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen' p ne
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
  have hdefA := methodA_pos_defect_bound_tight h0 hA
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
    have hsub : ((2 : ℝ) ^ (A.length + 2) - 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA <
        (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA := by
      have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA := by positivity
      nlinarith only [hpos]
    calc _ < (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) *
            ((2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hdefA.trans hsub) (by positivity)) (by positivity)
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
    have h := defectZ_append prefA (segWord B)
    exact_mod_cast h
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
      have h := lt_of_three_pow_lt' h3lt
      simp only [QA] at h
      rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
        lg_two_pow'] at h
      have h43 := lg_four_thirds_pow_le' (segTriv A)
      push_cast at h; linarith only [h, h43]
    · right
      have h4lt : (4 : ℝ) ^ n₀ < 4 * U * (3 / 2 : ℝ) ^ segPosOdds B := by
        have h' : (4 : ℝ) ^ n₀ < QB := (one_lt_div (by positivity)).mp hb
        have hp : (0 : ℝ) < U * (3 / 2 : ℝ) ^ segPosOdds B := by positivity
        simp only [QB] at h'; linarith only [h', hp]
      have h := lt_of_four_pow_lt' h4lt
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, lg_two_pow'] at h
      have h32 := lg_three_halves_pow_le' (segPosOdds B)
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
      have h := lt_of_two_pow_lt' h2k
      rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, lg_two_pow'] at h
      have h32 := lg_three_halves_pow_le' (segPosOdds B)
      norm_num at h; linarith only [h, h32]
    · left
      have h2k : (2 : ℝ) ^ c₀.rise < (2 : ℝ) ^ (A.length + 4) * (4 / 3 : ℝ) ^ segTriv A * U := by
        have hlt : (2 : ℝ) ^ c₀.rise < 4 * QA := by linarith only [h2, hQA_gt, hBA]
        have heq : 4 * QA = (2 : ℝ) ^ (A.length + 4) * (4 / 3 : ℝ) ^ segTriv A * U := by
          simp only [QA, show A.length + 4 = (A.length + 2) + 2 by omega, pow_add]; ring
        linarith only [hlt, heq]
      have h := lt_of_two_pow_lt' h2k
      rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
        lg_two_pow'] at h
      have h43 := lg_four_thirds_pow_le' (segTriv A)
      push_cast at h; linarith only [h, h43]

/-- **All-Positive Prefix with Non-Positive Tail Cut (`B` drops out completely!):** -/
private theorem segWord_all_pos_prefix_cut {x n₀ : ℕ} {c₀ : Circuit} {A B : List (ℕ × Circuit)}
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
  have hDpos := cutDen_pos_real' p ne
  have hU1 := cycleU_gt_one p ne
  have h3U := three_pow_lt_cycleU_mul_cutDen' p ne
  let prefA := c₀ :: segWord A
  let suf := prefA ++ segWord B
  have hw_eq : w = ones n₀ ++ suf := by
    simp [w, suf, prefA, segWord_append, segWord_cons, List.append_assoc]
  have hsuf_cons : suf = c₀ :: (segWord A ++ segWord B) := rfl
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise
    (by rwa [← hsuf_cons, ← hw_eq] : CircuitPath x (ones n₀ ++ (c₀ :: (segWord A ++ segWord B))) x) hx
  rw [← hsuf_cons, ← hw_eq] at h2D hrise
  have hdefA := methodA_pos_defect_bound_tight h0 hA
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
    have hsub : ((2 : ℝ) ^ (A.length + 2) - 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA <
        (2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA := by
      have hp : (0 : ℝ) < (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA := by positivity
      nlinarith only [hp]
    calc (3 : ℝ) ^ n₀ * (defectZ suf : ℝ)
        ≤ (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) * (defectZ prefA : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hsuf_eq, hdrop]) (by positivity)
      _ < (3 : ℝ) ^ n₀ * ((3 : ℝ) ^ circuitOdds (segWord B) *
            ((2 : ℝ) ^ (A.length + 2) * (4 / 3 : ℝ) ^ segTriv A * (3 : ℝ) ^ circuitOdds prefA)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hdefA.trans hsub) (by positivity)) (by positivity)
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
    have h := lt_of_three_pow_lt' h3lt
    simp only [QA] at h
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
      lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' (segTriv A)
    push_cast at h; linarith only [h, h43]
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) ≤ (3 : ℝ) ^ n₀ * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h2lt : (2 : ℝ) ^ c₀.rise < (2 : ℝ) ^ (A.length + 3) * (4 / 3 : ℝ) ^ segTriv A * U := by
      have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ c₀.rise - 2) < (cutDen w : ℝ) * QA := by linarith only [hrr, h3suf]
      have h2 := lt_of_mul_lt_mul_left h1 hDpos.le
      have heq : 2 * QA = (2 : ℝ) ^ (A.length + 3) * (4 / 3 : ℝ) ^ segTriv A * U := by
        simp only [QA, show A.length + 3 = (A.length + 2) + 1 by omega, pow_add]; ring
      linarith only [h2, hQA_gt, heq]
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by linarith only [hU1]), lg_mul (by positivity) (by positivity),
      lg_two_pow'] at h
    have h43 := lg_four_thirds_pow_le' (segTriv A)
    push_cast at h; linarith only [h, h43]

/-- **Negative-Start Mode B+ Cut (`c₀ ≤ 0`, arbitrary `B`):** -/
private theorem segWord_neg_start_cut {x n₀ : ℕ} {c₀ : Circuit} {B : List (ℕ × Circuit)}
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
  have hDpos := cutDen_pos_real' p ne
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
    have h := lt_of_four_pow_lt' h4lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]), lg_two] at h
    have h32 := lg_three_halves_pow_le' (segPosOdds B)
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
    have h := lt_of_two_pow_lt' h2lt
    rw [lg_mul (by positivity) (by positivity), lg_mul (by norm_num) (by linarith only [hU1]),
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, lg_two_pow'] at h
    have h32 := lg_three_halves_pow_le' (segPosOdds B)
    norm_num at h; linarith only [h, h32]

/-- Helper: cyclic rotation of a 5-segment word preserving `cycleU`. -/
private theorem seg5_rot {x : ℕ} {a b : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (a ++ b)) x) (hx : x ≠ 1) :
    ∃ y, y ≠ 1 ∧ CircuitPath y (segWord (b ++ a)) y ∧
      cycleU (segWord (b ++ a)) = cycleU (segWord (a ++ b)) := by
  have h1 : segWord (a ++ b) = segWord a ++ segWord b := segWord_append a b
  have h2 : segWord (b ++ a) = segWord b ++ segWord a := segWord_append b a
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := segWord a) (b := segWord b) (by rwa [← h1]) hx
  refine ⟨y, hy, by rwa [h2], ?_⟩
  rw [h1, h2, cycleU_rotate]

/-- Helper: extract the maximum ratio `M` among 10 non-negative reals divided by positive weights. -/
private theorem exists_max_ratio_10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℝ)
    (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℝ)
    (hu0 : 0 < u0) (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) (hu4 : 0 < u4)
    (hu5 : 0 < u5) (hu6 : 0 < u6) (hu7 : 0 < u7) (hu8 : 0 < u8) (hu9 : 0 < u9) :
    ∃ M : ℝ,
      v0 ≤ M * u0 ∧ v1 ≤ M * u1 ∧ v2 ≤ M * u2 ∧ v3 ≤ M * u3 ∧ v4 ≤ M * u4 ∧
      v5 ≤ M * u5 ∧ v6 ≤ M * u6 ∧ v7 ≤ M * u7 ∧ v8 ≤ M * u8 ∧ v9 ≤ M * u9 ∧
      (v0 = M * u0 ∨ v1 = M * u1 ∨ v2 = M * u2 ∨ v3 = M * u3 ∨ v4 = M * u4 ∨
       v5 = M * u5 ∨ v6 = M * u6 ∨ v7 = M * u7 ∨ v8 = M * u8 ∨ v9 = M * u9) := by
  let r0 := v0 / u0; let r1 := v1 / u1; let r2 := v2 / u2; let r3 := v3 / u3; let r4 := v4 / u4
  let r5 := v5 / u5; let r6 := v6 / u6; let r7 := v7 / u7; let r8 := v8 / u8; let r9 := v9 / u9
  let M := max (max (max (max r0 r1) (max r2 r3)) r4) (max (max (max r5 r6) (max r7 r8)) r9)
  have hle : ∀ (v u : ℝ), 0 < u → v / u ≤ M → v ≤ M * u := fun v u hu h => (div_le_iff₀ hu).mp h
  have heq : ∀ (v u : ℝ), 0 < u → v / u = M → v = M * u := fun v u hu h => by
    rw [← h, div_mul_cancel₀ _ hu.ne']
  have h0 : r0 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  have h1 : r1 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  have h2 : r2 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)
  have h3 : r3 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)
  have h4 : r4 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h5 : r5 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have h6 : r6 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)
  have h7 : r7 ≤ M := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have h8 : r8 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)
  have h9 : r9 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M, hle _ _ hu0 h0, hle _ _ hu1 h1, hle _ _ hu2 h2, hle _ _ hu3 h3, hle _ _ hu4 h4,
    hle _ _ hu5 h5, hle _ _ hu6 h6, hle _ _ hu7 h7, hle _ _ hu8 h8, hle _ _ hu9 h9, ?_⟩
  rcases max_choice (max (max (max r0 r1) (max r2 r3)) r4) (max (max (max r5 r6) (max r7 r8)) r9) with hm | hm
  · rcases max_choice (max (max r0 r1) (max r2 r3)) r4 with hm1 | hm1
    · rcases max_choice (max r0 r1) (max r2 r3) with hm2 | hm2
      · rcases max_choice r0 r1 with hm3 | hm3
        · left; exact heq _ _ hu0 (by linarith only [hm, hm1, hm2, hm3])
        · right; left; exact heq _ _ hu1 (by linarith only [hm, hm1, hm2, hm3])
      · rcases max_choice r2 r3 with hm3 | hm3
        · right; right; left; exact heq _ _ hu2 (by linarith only [hm, hm1, hm2, hm3])
        · right; right; right; left; exact heq _ _ hu3 (by linarith only [hm, hm1, hm2, hm3])
    · right; right; right; right; left; exact heq _ _ hu4 (by linarith only [hm, hm1])
  · rcases max_choice (max (max r5 r6) (max r7 r8)) r9 with hm1 | hm1
    · rcases max_choice (max r5 r6) (max r7 r8) with hm2 | hm2
      · rcases max_choice r5 r6 with hm3 | hm3
        · right; right; right; right; right; left; exact heq _ _ hu5 (by linarith only [hm, hm1, hm2, hm3])
        · right; right; right; right; right; right; left; exact heq _ _ hu6 (by linarith only [hm, hm1, hm2, hm3])
      · rcases max_choice r7 r8 with hm3 | hm3
        · right; right; right; right; right; right; right; left; exact heq _ _ hu7 (by linarith only [hm, hm1, hm2, hm3])
        · right; right; right; right; right; right; right; right; left; exact heq _ _ hu8 (by linarith only [hm, hm1, hm2, hm3])
    · right; right; right; right; right; right; right; right; right; exact heq _ _ hu9 (by linarith only [hm, hm1])

/-- **Unconditional `r = 5` All-Positive Exclusion (`(+, +, +, +, +)`):**
Breaks the Method-A barrier `(4/3)^4 > 3` via hybrid Mode A (first 4 circuits) + Mode B (last circuit),
with symmetric weights `u_n = 5, u_k = 7` (`K ≤ 80 L + 560`). -/
theorem five_perturbation_all_pos_no_cycle
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : 0 < defectZ [c₄]) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have hcut : ∀ (a b c d e : ℕ) (ca cb cc cd ce : Circuit) (y : ℕ),
      y ≠ 1 → CircuitPath y (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce)]) y →
      cycleU (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce)]) = cycleU w →
      0 < defectZ [ca] → 0 < defectZ [cb] → 0 < defectZ [cc] → 0 < defectZ [cd] → 0 < defectZ [ce] →
      ((a : ℝ) < (2 / 3 : ℝ) * (5 + (5 / 12 : ℝ) * ((b : ℝ) + c + d) + L) ∨
       (a : ℝ) < (1 / 2 : ℝ) * (2 + L + (3 / 5 : ℝ) * ce.rise)) ∧
      ((ca.rise : ℝ) < 7 + (5 / 12 : ℝ) * ((b : ℝ) + c + d) + L ∨
       (ca.rise : ℝ) < 4 + L + (3 / 5 : ℝ) * ce.rise) := by
    intro a b c d e ca cb cc cd ce y hy py hUy ha hb hc hd he
    have hsp := segWord_split_cut (A := [(b, cb), (c, cc), (d, cd)]) (B := [(e, ce)]) py hy ha (by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> assumption)
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons,
      segTriv_nil, segPosOdds_cons, segPosOdds_nil, he, ↓reduceIte, add_zero, hUy] at hsp
    push_cast at hsp
    exact ⟨by rcases hsp.1 with h | h <;> [left; right] <;> linarith only [h],
           by rcases hsp.2 with h | h <;> [left; right] <;> linarith only [h]⟩
  obtain ⟨hn0, hk0⟩ := hcut n₀ n₁ n₂ n₃ n₄ c₀ c₁ c₂ c₃ c₄ x hx p rfl h0 h1 h2 h3 h4
  obtain ⟨y1, hy1, p1, hU1⟩ := seg5_rot (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  obtain ⟨hn1, hk1⟩ := hcut n₁ n₂ n₃ n₄ n₀ c₁ c₂ c₃ c₄ c₀ y1 hy1 p1 hU1 h1 h2 h3 h4 h0
  obtain ⟨y2, hy2, p2, hU2⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  obtain ⟨hn2, hk2⟩ := hcut n₂ n₃ n₄ n₀ n₁ c₂ c₃ c₄ c₀ c₁ y2 hy2 p2 hU2 h2 h3 h4 h0 h1
  obtain ⟨y3, hy3, p3, hU3⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄)]) p hx
  obtain ⟨hn3, hk3⟩ := hcut n₃ n₄ n₀ n₁ n₂ c₃ c₄ c₀ c₁ c₂ y3 hy3 p3 hU3 h3 h4 h0 h1 h2
  obtain ⟨y4, hy4, p4, hU4⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄)]) p hx
  obtain ⟨hn4, hk4⟩ := hcut n₄ n₀ n₁ n₂ n₃ c₄ c₀ c₁ c₂ c₃ y4 hy4 p4 hU4 h4 h0 h1 h2 h3
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hmax⟩ :=
    exists_max_ratio_10 n₀ n₁ n₂ n₃ n₄ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise
      5 5 5 5 5 7 7 7 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (4 / 3 : ℝ) * L + 28 / 3 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h
    · rcases hn0 with hc | hc <;> linarith only [h, hc, le1, le2, le3, le9, hLpos]
    · rcases hn1 with hc | hc <;> linarith only [h, hc, le2, le3, le4, le5, hLpos]
    · rcases hn2 with hc | hc <;> linarith only [h, hc, le3, le4, le0, le6, hLpos]
    · rcases hn3 with hc | hc <;> linarith only [h, hc, le4, le0, le1, le7, hLpos]
    · rcases hn4 with hc | hc <;> linarith only [h, hc, le0, le1, le2, le8, hLpos]
    · rcases hk0 with hc | hc <;> linarith only [h, hc, le1, le2, le3, le9, hLpos]
    · rcases hk1 with hc | hc <;> linarith only [h, hc, le2, le3, le4, le5, hLpos]
    · rcases hk2 with hc | hc <;> linarith only [h, hc, le3, le4, le0, le6, hLpos]
    · rcases hk3 with hc | hc <;> linarith only [h, hc, le4, le0, le1, le7, hLpos]
    · rcases hk4 with hc | hc <;> linarith only [h, hc, le0, le1, le2, le8, hLpos]
  have hKeq : (circuitOdds w : ℝ) = (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
    have hnat : circuitOdds w = n₀ + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 80 * L + 560 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hM]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 5` Three-Adjacent-Positive Exclusion (`(+, +, +, -, -)`):**
Weights `u_n = [24, 20, 29, 43, 43], u_k = [31, 29, 47, 75, 75]` (`K ≤ 40 L + 200`). -/
theorem five_perturbation_three_pos_adj_no_cycle
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : defectZ [c₃] ≤ 0) (h4 : defectZ [c₄] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have h3n : ¬ (0 < defectZ [c₃]) := not_lt.mpr h3
  have h4n : ¬ (0 < defectZ [c₄]) := not_lt.mpr h4
  -- Cut 0: (+, +, +, -, -) -> all_pos_prefix (A = [1, 2], B = [3, 4])
  have hc0 := segWord_all_pos_prefix_cut (A := [(n₁, c₁), (n₂, c₂)]) (B := [(n₃, c₃), (n₄, c₄)]) p hx h0
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil, add_zero] at hc0
  push_cast at hc0
  -- Cut 1: (+, +, -, -, +) -> split (A = [2], B = [3, 4, 0])
  obtain ⟨y1, hy1, p1, hU1⟩ := seg5_rot (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU1
  have hc1 := segWord_split_cut (A := [(n₂, c₂)]) (B := [(n₃, c₃), (n₄, c₄), (n₀, c₀)]) p1 hy1 h1
    (by intro q hq; simp at hq; subst hq; exact h2)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil,
    segPosOdds_cons, segPosOdds_nil, h0, h3n, h4n, ↓reduceIte, add_zero, zero_add, hU1] at hc1
  push_cast at hc1
  -- Cut 2: (+, -, -, +, +) -> split (A = [], B = [3, 4, 0, 1])
  obtain ⟨y2, hy2, p2, hU2⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU2
  have hc2 := segWord_split_cut (A := []) (B := [(n₃, c₃), (n₄, c₄), (n₀, c₀), (n₁, c₁)]) p2 hy2 h2 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons, segPosOdds_nil,
    h0, h1, h3n, h4n, ↓reduceIte, add_zero, zero_add, hU2] at hc2
  push_cast at hc2
  -- Cut 3: (-, -, +, +, +) -> neg_start (B = [4, 0, 1, 2])
  obtain ⟨y3, hy3, p3, hU3⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU3
  have hc3 := segWord_neg_start_cut (B := [(n₄, c₄), (n₀, c₀), (n₁, c₁), (n₂, c₂)]) p3 hy3 h3
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2, h4n, ↓reduceIte, add_zero, zero_add, hU3] at hc3
  push_cast at hc3
  -- Cut 4: (-, +, +, +, -) -> neg_start (B = [0, 1, 2, 3])
  obtain ⟨y4, hy4, p4, hU4⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU4
  have hc4 := segWord_neg_start_cut (B := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) p4 hy4 h4
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2, h3n, ↓reduceIte, add_zero, hU4] at hc4
  push_cast at hc4
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hmax⟩ :=
    exists_max_ratio_10 n₀ n₁ n₂ n₃ n₄ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise
      24 20 29 43 43 31 29 47 75 75 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (5 / 52 : ℝ) * L + 60 / 127 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h
    · linarith only [h, hc0.1, le1, le2, hLpos]
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le2, le5, hLpos]
    · rcases hc2.1 with hc | hc <;> linarith only [h, hc, le5, le6, hLpos]
    · linarith only [h, hc3.1, le5, le6, le7, hLpos]
    · linarith only [h, hc4.1, le5, le6, le7, hLpos]
    · linarith only [h, hc0.2, le1, le2, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le2, le5, hLpos]
    · rcases hc2.2 with hc | hc <;> linarith only [h, hc, le5, le6, hLpos]
    · linarith only [h, hc3.2, le5, le6, le7, hLpos]
    · linarith only [h, hc4.2, le5, le6, le7, hLpos]
  have hKeq : (circuitOdds w : ℝ) = (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
    have hnat : circuitOdds w = n₀ + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 40 * L + 200 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hM]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 5` Four-Positive Exclusion (`(+, +, +, +, -)`):**
Weights `u_n = [24, 20, 23, 36, 56], u_k = [37, 28, 42, 68, 109]` (`K ≤ 148 L + 780`). -/
theorem five_perturbation_four_pos_no_cycle
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : 0 < defectZ [c₂])
    (h3 : 0 < defectZ [c₃]) (h4 : defectZ [c₄] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have h4n : ¬ (0 < defectZ [c₄]) := not_lt.mpr h4
  -- Cut 0: n₀ via split (A = [1, 2], B = [3, 4]), k₀ via all_pos_prefix (A = [1, 2, 3], B = [4])
  have hc0n := (segWord_split_cut (A := [(n₁, c₁), (n₂, c₂)]) (B := [(n₃, c₃), (n₄, c₄)]) p hx h0
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)).1
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil,
    segPosOdds_cons, segPosOdds_nil, h3, h4n, ↓reduceIte, add_zero] at hc0n
  push_cast at hc0n
  have hc0k := (segWord_all_pos_prefix_cut (A := [(n₁, c₁), (n₂, c₂), (n₃, c₃)]) (B := [(n₄, c₄)]) p hx h0
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
    (by intro q hq; simp at hq; subst hq; exact h4)).2
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil, add_zero] at hc0k
  push_cast at hc0k
  -- Cut 1: (+, +, +, -, +) -> split (A = [2, 3], B = [4, 0])
  obtain ⟨y1, hy1, p1, hU1⟩ := seg5_rot (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU1
  have hc1 := segWord_split_cut (A := [(n₂, c₂), (n₃, c₃)]) (B := [(n₄, c₄), (n₀, c₀)]) p1 hy1 h1
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> assumption)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil,
    segPosOdds_cons, segPosOdds_nil, h0, h4n, ↓reduceIte, add_zero, zero_add, hU1] at hc1
  push_cast at hc1
  -- Cut 2: (+, +, -, +, +) -> split (A = [3], B = [4, 0, 1])
  obtain ⟨y2, hy2, p2, hU2⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU2
  have hc2 := segWord_split_cut (A := [(n₃, c₃)]) (B := [(n₄, c₄), (n₀, c₀), (n₁, c₁)]) p2 hy2 h2
    (by intro q hq; simp at hq; subst hq; exact h3)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil,
    segPosOdds_cons, segPosOdds_nil, h0, h1, h4n, ↓reduceIte, add_zero, zero_add, hU2] at hc2
  push_cast at hc2
  -- Cut 3: (+, -, +, +, +) -> split (A = [], B = [4, 0, 1, 2])
  obtain ⟨y3, hy3, p3, hU3⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU3
  have hc3 := segWord_split_cut (A := []) (B := [(n₄, c₄), (n₀, c₀), (n₁, c₁), (n₂, c₂)]) p3 hy3 h3 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons, segPosOdds_nil,
    h0, h1, h2, h4n, ↓reduceIte, add_zero, zero_add, hU3] at hc3
  push_cast at hc3
  -- Cut 4: (-, +, +, +, +) -> neg_start (B = [0, 1, 2, 3])
  obtain ⟨y4, hy4, p4, hU4⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU4
  have hc4 := segWord_neg_start_cut (B := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) p4 hy4 h4
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2, h3, ↓reduceIte, add_zero, hU4] at hc4
  push_cast at hc4
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hmax⟩ :=
    exists_max_ratio_10 n₀ n₁ n₂ n₃ n₄ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise
      24 20 23 36 56 37 28 42 68 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (1 / 3 : ℝ) * L + 72 / 41 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h
    · rcases hc0n with hc | hc <;> linarith only [h, hc, le1, le2, le8, hLpos]
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le2, le3, le5, hLpos]
    · rcases hc2.1 with hc | hc <;> linarith only [h, hc, le3, le5, le6, hLpos]
    · rcases hc3.1 with hc | hc <;> linarith only [h, hc, le5, le6, le7, hLpos]
    · linarith only [h, hc4.1, le5, le6, le7, le8, hLpos]
    · linarith only [h, hc0k, le1, le2, le3, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le2, le3, le5, hLpos]
    · rcases hc2.2 with hc | hc <;> linarith only [h, hc, le3, le5, le6, hLpos]
    · rcases hc3.2 with hc | hc <;> linarith only [h, hc, le5, le6, le7, hLpos]
    · linarith only [h, hc4.2, le5, le6, le7, le8, hLpos]
  have hKeq : (circuitOdds w : ℝ) = (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
    have hnat : circuitOdds w = n₀ + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ 148 * L + 780 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hM, hLpos]
  exact master_all_height_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Unconditional `r = 5` Split-Three-Positive Exclusion (`(+, +, -, +, -)`):**
Closes the hardest `r = 5` class (`ρ = 243/245 < 1` with `α = 3/5`, `β = 5/12`, `lg 3 > 3/2`)
via weights `u_n = [10, 16, 25, 16, 25], u_k = [19, 31, 49, 31, 49]` (`K ≤ 678 L + 2710`). -/
theorem five_perturbation_two_one_pos_no_cycle
    (n₀ n₁ n₂ n₃ n₄ : ℕ) (c₀ c₁ c₂ c₃ c₄ : Circuit) (x : ℕ)
    (p : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) x)
    (h0 : 0 < defectZ [c₀]) (h1 : 0 < defectZ [c₁]) (h2 : defectZ [c₂] ≤ 0)
    (h3 : 0 < defectZ [c₃]) (h4 : defectZ [c₄] ≤ 0) : x = 1 := by
  by_contra hx
  let w := segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]
  have ne : w ≠ [] := by simp [w, segWord_cons]
  set L : ℝ := lg (cycleU w)
  have hLpos : 0 < L := by have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne); rwa [lg_one] at this
  have h2n : ¬ (0 < defectZ [c₂]) := not_lt.mpr h2
  have h4n : ¬ (0 < defectZ [c₄]) := not_lt.mpr h4
  -- Cut 0: (+, +, -, +, -) -> split (A = [1], B = [2, 3, 4])
  have hc0 := segWord_split_cut (A := [(n₁, c₁)]) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx h0
    (by intro q hq; simp at hq; subst hq; exact h1)
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, segTriv_cons, segTriv_nil,
    segPosOdds_cons, segPosOdds_nil, h2n, h3, h4n, ↓reduceIte, add_zero, zero_add] at hc0
  push_cast at hc0
  -- Cut 1: (+, -, +, -, +) -> split (A = [], B = [2, 3, 4, 0])
  obtain ⟨y1, hy1, p1, hU1⟩ := seg5_rot (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU1
  have hc1 := segWord_split_cut (A := []) (B := [(n₂, c₂), (n₃, c₃), (n₄, c₄), (n₀, c₀)]) p1 hy1 h1 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons, segPosOdds_nil,
    h0, h2n, h3, h4n, ↓reduceIte, add_zero, zero_add, hU1] at hc1
  push_cast at hc1
  -- Cut 2: (-, +, -, +, +) -> neg_start (B = [3, 4, 0, 1])
  obtain ⟨y2, hy2, p2, hU2⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU2
  have hc2 := segWord_neg_start_cut (B := [(n₃, c₃), (n₄, c₄), (n₀, c₀), (n₁, c₁)]) p2 hy2 h2
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h3, h4n, ↓reduceIte, add_zero, zero_add, hU2] at hc2
  push_cast at hc2
  -- Cut 3: (+, -, +, +, -) -> split (A = [], B = [4, 0, 1, 2])
  obtain ⟨y3, hy3, p3, hU3⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU3
  have hc3 := segWord_split_cut (A := []) (B := [(n₄, c₄), (n₀, c₀), (n₁, c₁), (n₂, c₂)]) p3 hy3 h3 (by simp)
  simp only [List.cons_append, List.nil_append, List.length_nil, segTriv_nil, segPosOdds_cons, segPosOdds_nil,
    h0, h1, h2n, h4n, ↓reduceIte, add_zero, zero_add, hU3] at hc3
  push_cast at hc3
  -- Cut 4: (-, +, +, -, +) -> neg_start (B = [0, 1, 2, 3])
  obtain ⟨y4, hy4, p4, hU4⟩ := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄)]) p hx
  simp only [List.cons_append, List.nil_append] at hU4
  have hc4 := segWord_neg_start_cut (B := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) p4 hy4 h4
  simp only [segPosOdds_cons, segPosOdds_nil, h0, h1, h2n, h3, ↓reduceIte, add_zero, zero_add, hU4] at hc4
  push_cast at hc4
  obtain ⟨M, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hmax⟩ :=
    exists_max_ratio_10 n₀ n₁ n₂ n₃ n₄ c₀.rise c₁.rise c₂.rise c₃.rise c₄.rise
      10 16 25 16 25 19 31 49 31 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM : M < (5 / 2 : ℝ) * L + 10 := by
    rcases hmax with h | h | h | h | h | h | h | h | h | h
    · rcases hc0.1 with hc | hc <;> linarith only [h, hc, le1, le8, hLpos]
    · rcases hc1.1 with hc | hc <;> linarith only [h, hc, le5, le8, hLpos]
    · linarith only [h, hc2.1, le5, le6, le8, hLpos]
    · rcases hc3.1 with hc | hc <;> linarith only [h, hc, le5, le6, hLpos]
    · linarith only [h, hc4.1, le5, le6, le8, hLpos]
    · rcases hc0.2 with hc | hc <;> linarith only [h, hc, le1, le8, hLpos]
    · rcases hc1.2 with hc | hc <;> linarith only [h, hc, le5, le8, hLpos]
    · linarith only [h, hc2.2, le5, le6, le8, hLpos]
    · rcases hc3.2 with hc | hc <;> linarith only [h, hc, le5, le6, hLpos]
    · linarith only [h, hc4.2, le5, le6, le8, hLpos]
  have hKeq : (circuitOdds w : ℝ) = (n₀ : ℝ) + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
    have hnat : circuitOdds w = n₀ + n₁ + n₂ + n₃ + n₄ + c₀.rise + c₁.rise + c₂.rise + c₃.rise + c₄.rise := by
      simp only [w, odds_segWord, segTriv_cons, segTriv_nil, segNtOdds_cons, segNtOdds_nil]; omega
    exact_mod_cast hnat
  have hlin : (circuitOdds w : ℝ) ≤ (1355 / 2 : ℝ) * L + 2710 := by
    linarith only [hKeq, le0, le1, le2, le3, le4, le5, le6, le7, le8, le9, hM]
  exact master_two_regime_contradiction p ne hx (by norm_num) (by norm_num) hlin (by norm_num)

/-- **Pillar 2b Flagship — 100% Unconditional Exclusion of ALL 5-Perturbation Collatz Cycles (ALL 32/32 Sign Classes!):**
No nontrivial positive Collatz cycle exists on ANY five-perturbation word
`ones n₀ ++ [⟨k₀, l₀⟩] ++ ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++ ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]`,
for ALL trivial block lengths `nᵢ` and ALL rises/falls `kᵢ, lᵢ`!
Dispatches all 16 tuples with `q ≤ 2` positive defects via `two_pos_defect_no_cycle_le_512` and
the remaining 4 cyclic classes (`+++++`, `+++--`, `++++-`, `++-+-`) via hybrid Mode A / Mode B+. -/
theorem five_perturbation_no_cycle
    (n₀ n₁ n₂ n₃ n₄ k₀ l₀ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ x : ℕ)
    (p : CircuitPath x
      (ones n₀ ++ [⟨k₀, l₀⟩] ++ ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++
        ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩]) x) : x = 1 := by
  by_contra hx
  let c₀ : Circuit := ⟨k₀, l₀⟩
  let c₁ : Circuit := ⟨k₁, l₁⟩
  let c₂ : Circuit := ⟨k₂, l₂⟩
  let c₃ : Circuit := ⟨k₃, l₃⟩
  let c₄ : Circuit := ⟨k₄, l₄⟩
  have hseg : segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)] =
      ones n₀ ++ [c₀] ++ ones n₁ ++ [c₁] ++ ones n₂ ++ [c₂] ++ ones n₃ ++ [c₃] ++ ones n₄ ++ [c₄] := by
    simp [segWord_cons, segWord_nil, List.append_assoc]
  have p0 : CircuitPath x (segWord [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) x := by rwa [hseg]
  -- Helper rotations
  have r1 := seg5_rot (a := [(n₀, c₀)]) (b := [(n₁, c₁), (n₂, c₂), (n₃, c₃), (n₄, c₄)]) p0 hx
  have r2 := seg5_rot (a := [(n₀, c₀), (n₁, c₁)]) (b := [(n₂, c₂), (n₃, c₃), (n₄, c₄)]) p0 hx
  have r3 := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂)]) (b := [(n₃, c₃), (n₄, c₄)]) p0 hx
  have r4 := seg5_rot (a := [(n₀, c₀), (n₁, c₁), (n₂, c₂), (n₃, c₃)]) (b := [(n₄, c₄)]) p0 hx
  -- Helper: kill any 5-seg word where positions 2, 3, 4 are non-positive (adjacent q ≤ 2)
  have kill_adj : ∀ (a b c d e : ℕ) (ca cb cc cd ce : Circuit) (y : ℕ),
      y ≠ 1 → defectZ [cc] ≤ 0 → defectZ [cd] ≤ 0 → defectZ [ce] ≤ 0 →
      CircuitPath y (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce)]) y → False := by
    intro a b c d e ca cb cc cd ce y hy hc hd he py
    exact hy (two_pos_defect_no_cycle_le_512 (M₁ := []) (M₂ := [(c, cc), (d, cd), (e, ce)])
      py (by simp) (by simp) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption))
  -- Helper: kill any 5-seg word where positions 1, 3, 4 are non-positive (split q ≤ 2)
  have kill_sep : ∀ (a b c d e : ℕ) (ca cb cc cd ce : Circuit) (y : ℕ),
      y ≠ 1 → defectZ [cb] ≤ 0 → defectZ [cd] ≤ 0 → defectZ [ce] ≤ 0 →
      CircuitPath y (segWord [(a, ca), (b, cb), (c, cc), (d, cd), (e, ce)]) y → False := by
    intro a b c d e ca cb cc cd ce y hy hb hd he py
    exact hy (two_pos_defect_no_cycle_le_512 (M₁ := [(b, cb)]) (M₂ := [(d, cd), (e, ce)])
      py (by simp) (by intro q hq; simp at hq; subst hq; exact hb) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> assumption))
  -- Exhaustive 32-way sign dispatch (each branch 1-2 lines!)
  by_cases h0 : 0 < defectZ [c₀] <;> by_cases h1 : 0 < defectZ [c₁] <;>
    by_cases h2 : 0 < defectZ [c₂] <;> by_cases h3 : 0 < defectZ [c₃] <;>
    by_cases h4 : 0 < defectZ [c₄]
  · -- +++++
    exact hx (five_perturbation_all_pos_no_cycle _ _ _ _ _ _ _ _ _ _ x p0 h0 h1 h2 h3 h4)
  · -- ++++-
    exact hx (five_perturbation_four_pos_no_cycle _ _ _ _ _ _ _ _ _ _ x p0 h0 h1 h2 h3 (not_lt.mp h4))
  · -- +++-+ -> r4 gives ++++-
    obtain ⟨y, hy, py, -⟩ := r4
    exact hy (five_perturbation_four_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h4 h0 h1 h2 (not_lt.mp h3))
  · -- +++--
    exact hx (five_perturbation_three_pos_adj_no_cycle _ _ _ _ _ _ _ _ _ _ x p0 h0 h1 h2 (not_lt.mp h3) (not_lt.mp h4))
  · -- ++-++ -> r3 gives ++++-
    obtain ⟨y, hy, py, -⟩ := r3
    exact hy (five_perturbation_four_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h3 h4 h0 h1 (not_lt.mp h2))
  · -- ++-+-
    exact hx (five_perturbation_two_one_pos_no_cycle _ _ _ _ _ _ _ _ _ _ x p0 h0 h1 (not_lt.mp h2) h3 (not_lt.mp h4))
  · -- ++--+ -> r4 gives +++--
    obtain ⟨y, hy, py, -⟩ := r4
    exact hy (five_perturbation_three_pos_adj_no_cycle _ _ _ _ _ _ _ _ _ _ y py h4 h0 h1 (not_lt.mp h2) (not_lt.mp h3))
  · -- ++---
    exact kill_adj _ _ _ _ _ _ _ _ _ _ x hx (not_lt.mp h2) (not_lt.mp h3) (not_lt.mp h4) p0
  · -- +-+++ -> r2 gives ++++-
    obtain ⟨y, hy, py, -⟩ := r2
    exact hy (five_perturbation_four_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h2 h3 h4 h0 (not_lt.mp h1))
  · -- +-++- -> r2 gives ++-+-
    obtain ⟨y, hy, py, -⟩ := r2
    exact hy (five_perturbation_two_one_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h2 h3 (not_lt.mp h4) h0 (not_lt.mp h1))
  · -- +-+-+ -> r4 gives ++-+-
    obtain ⟨y, hy, py, -⟩ := r4
    exact hy (five_perturbation_two_one_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h4 h0 (not_lt.mp h1) h2 (not_lt.mp h3))
  · -- +-+--
    exact kill_sep _ _ _ _ _ _ _ _ _ _ x hx (not_lt.mp h1) (not_lt.mp h3) (not_lt.mp h4) p0
  · -- +--++ -> r3 gives +++--
    obtain ⟨y, hy, py, -⟩ := r3
    exact hy (five_perturbation_three_pos_adj_no_cycle _ _ _ _ _ _ _ _ _ _ y py h3 h4 h0 (not_lt.mp h1) (not_lt.mp h2))
  · -- +--+- -> r3 gives +-+--
    obtain ⟨y, hy, py, -⟩ := r3
    exact kill_sep _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h4) (not_lt.mp h1) (not_lt.mp h2) py
  · -- +---+ -> r4 gives ++---
    obtain ⟨y, hy, py, -⟩ := r4
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3) py
  · -- +----
    exact kill_adj _ _ _ _ _ _ _ _ _ _ x hx (not_lt.mp h2) (not_lt.mp h3) (not_lt.mp h4) p0
  · -- -++++ -> r1 gives ++++-
    obtain ⟨y, hy, py, -⟩ := r1
    exact hy (five_perturbation_four_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h1 h2 h3 h4 (not_lt.mp h0))
  · -- -+++- -> r1 gives +++--
    obtain ⟨y, hy, py, -⟩ := r1
    exact hy (five_perturbation_three_pos_adj_no_cycle _ _ _ _ _ _ _ _ _ _ y py h1 h2 h3 (not_lt.mp h4) (not_lt.mp h0))
  · -- -++-+ -> r1 gives ++-+-
    obtain ⟨y, hy, py, -⟩ := r1
    exact hy (five_perturbation_two_one_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h1 h2 (not_lt.mp h3) h4 (not_lt.mp h0))
  · -- -++-- -> r1 gives ++---
    obtain ⟨y, hy, py, -⟩ := r1
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h3) (not_lt.mp h4) (not_lt.mp h0) py
  · -- -+-++ -> r3 gives ++-+-
    obtain ⟨y, hy, py, -⟩ := r3
    exact hy (five_perturbation_two_one_pos_no_cycle _ _ _ _ _ _ _ _ _ _ y py h3 h4 (not_lt.mp h0) h1 (not_lt.mp h2))
  · -- -+-+- -> r1 gives +-+--
    obtain ⟨y, hy, py, -⟩ := r1
    exact kill_sep _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h2) (not_lt.mp h4) (not_lt.mp h0) py
  · -- -+--+ -> r4 gives +-+--
    obtain ⟨y, hy, py, -⟩ := r4
    exact kill_sep _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h0) (not_lt.mp h2) (not_lt.mp h3) py
  · -- -+--- -> r1 gives +----
    obtain ⟨y, hy, py, -⟩ := r1
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h3) (not_lt.mp h4) (not_lt.mp h0) py
  · -- --+++ -> r2 gives +++--
    obtain ⟨y, hy, py, -⟩ := r2
    exact hy (five_perturbation_three_pos_adj_no_cycle _ _ _ _ _ _ _ _ _ _ y py h2 h3 h4 (not_lt.mp h0) (not_lt.mp h1))
  · -- --++- -> r2 gives ++---
    obtain ⟨y, hy, py, -⟩ := r2
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h4) (not_lt.mp h0) (not_lt.mp h1) py
  · -- --+-+ -> r2 gives +-+--
    obtain ⟨y, hy, py, -⟩ := r2
    exact kill_sep _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h3) (not_lt.mp h0) (not_lt.mp h1) py
  · -- --+-- -> r2 gives +----
    obtain ⟨y, hy, py, -⟩ := r2
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h4) (not_lt.mp h0) (not_lt.mp h1) py
  · -- ---++ -> r3 gives ++---
    obtain ⟨y, hy, py, -⟩ := r3
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h0) (not_lt.mp h1) (not_lt.mp h2) py
  · -- ---+- -> r3 gives +----
    obtain ⟨y, hy, py, -⟩ := r3
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h0) (not_lt.mp h1) (not_lt.mp h2) py
  · -- ----+ -> r4 gives +----
    obtain ⟨y, hy, py, -⟩ := r4
    exact kill_adj _ _ _ _ _ _ _ _ _ _ y hy (not_lt.mp h1) (not_lt.mp h2) (not_lt.mp h3) py
  · -- -----
    exact kill_adj _ _ _ _ _ _ _ _ _ _ x hx (not_lt.mp h2) (not_lt.mp h3) (not_lt.mp h4) p0

/-- **Exact First Spectral Barrier of Hybrid Mode A + Mode B+ (`r = 6`, `q = 3` Alternating `(-, +, -, +, -, +)`):**
While `2^S`-dual negative-drop contraction closes ALL 16/16 sign classes of `r = 4` and ALL 32/32
sign classes of `r = 5` (and 47/64 sign classes of `r = 6`), the first truly irreducible sign class
occurs at `r = 6` with three isolated positive defects `(-, +, -, +, -, +)`: each positive cut has
two other positive defects in its suffix, giving `k_i ≤ L + lg(3/2) * (k_j + k_l)` with exact Perron
eigenvalue `2 * lg(3 / 2) = lg(9 / 4) > 1`. -/
theorem six_perturbation_alternating_barrier : (1 : ℝ) < 2 * lg (3 / 2 : ℝ) := by
  have h1 : (2 : ℝ) ^ 1 < (3 / 2 : ℝ) ^ 2 := by norm_num
  have h2 := lg_gt_of_pow_gt' (a := (3 / 2 : ℝ)) (p := 1) (q := 2) (by decide) h1
  push_cast at h2; linarith

end FivePerturbationComplete

/-! ## Section 5: Pillar 3 — T16 Full-Floor Upgrades (`86` at `2^71`, `135` at `2^100`, Unbounded Height!) -/

section T16FullFloors

/-- Reusable one-sided window bridge: given a verified one-sided window
`1 ≤ R * (S log 2 - K log 3)` for `0 < K < Qlim`, closes EVERY dyadic shell `F ∈ [Flo, Fhi]`
at circuit count `≤ m` as soon as `budget16(m, Fhi) < Qlim` and `m * R ≤ 2^Flo`. -/
private theorem t16_one_sided_bridge_excludes {m Flo Fhi Qlim R x : ℕ} {cs : List Circuit}
    (hwin : ∀ S K : ℕ, 0 < K → K < Qlim →
      0 < (S : ℝ) * Real.log 2 - K * Real.log 3 →
      1 ≤ (R : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hbud : (1953 * (Fhi + 1) + 85020) * 15414 ^ m < Qlim * (1000 * 10000 ^ m))
    (hmR : m * R ≤ 2 ^ Flo)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hFlo : 2 ^ Flo ≤ x) (hFhi : x < 2 ^ (Fhi + 1)) : False := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hFlo
  have hbudR : (1953 * ((Fhi : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m < Qlim := by
    have hn : (1953 * ((Fhi : ℝ) + 1) + 85020) * 15414 ^ m < (Qlim : ℝ) * (1000 * 10000 ^ m) := by
      exact_mod_cast hbud
    rw [div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    exact hn
  have hKr : (circuitOdds cs : ℝ) < Qlim :=
    ((t16_budget p).trans (shell_budget_mono hFhi len)).trans_lt hbudR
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

/-- Inductive bound `m * (2 * (F + 45))^9 * 2^(9 * p) ≤ 2^F` for all `F ≥ F0`,
given the base check `m * (2 * (F0 + 45))^9 ≤ 2^(F0 - 9 * p)` with `9 * p ≤ F0`. -/
private theorem pade_poly_le_two_pow {m F0 e : ℕ}
    (he : e ≤ F0) (hbase : m * (2 * (F0 + 45)) ^ 9 ≤ 2 ^ (F0 - e)) :
    ∀ F : ℕ, F0 ≤ F → (m : ℝ) * (2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ F := by
  intro F hF
  induction hF with
  | refl =>
    have hnat : m * (2 * (F0 + 45)) ^ 9 * 2 ^ e ≤ 2 ^ F0 := by
      calc m * (2 * (F0 + 45)) ^ 9 * 2 ^ e
          ≤ 2 ^ (F0 - e) * 2 ^ e := Nat.mul_le_mul_right _ hbase
        _ = 2 ^ (F0 - e + e) := (pow_add 2 (F0 - e) e).symm
        _ = 2 ^ F0 := by rw [Nat.sub_add_cancel he]
    exact_mod_cast hnat
  | @step F hge ih =>
    have hratio : (2 * (((F + 1 : ℕ) : ℝ) + 45)) ^ 9 ≤ 2 * (2 * ((F : ℝ) + 45)) ^ 9 := by
      have h14 : 14 * (2 * (((F + 1 : ℕ) : ℝ) + 45)) ≤ 15 * (2 * ((F : ℝ) + 45)) := by
        push_cast; linarith
      have h14_9 : (14 * (2 * (((F + 1 : ℕ) : ℝ) + 45))) ^ 9 ≤ (15 * (2 * ((F : ℝ) + 45))) ^ 9 :=
        pow_le_pow_left₀ (by positivity) h14 9
      rw [mul_pow (14 : ℝ), mul_pow (15 : ℝ)] at h14_9
      have h159 : (15 : ℝ) ^ 9 ≤ 2 * (14 : ℝ) ^ 9 := by norm_num
      have hstep : (14 : ℝ) ^ 9 * (2 * (((F + 1 : ℕ) : ℝ) + 45)) ^ 9 ≤
          (14 : ℝ) ^ 9 * (2 * (2 * ((F : ℝ) + 45)) ^ 9) := by
        calc _ ≤ (15 : ℝ) ^ 9 * (2 * ((F : ℝ) + 45)) ^ 9 := h14_9
          _ ≤ (2 * (14 : ℝ) ^ 9) * (2 * ((F : ℝ) + 45)) ^ 9 :=
              mul_le_mul_of_nonneg_right h159 (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_left hstep (by positivity)
    calc (m : ℝ) * (2 * (((F + 1 : ℕ) : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ e
        ≤ (m : ℝ) * (2 * (2 * ((F : ℝ) + 45)) ^ 9) * (2 : ℝ) ^ e := by gcongr
      _ = 2 * ((m : ℝ) * (2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ e) := by ring
      _ ≤ 2 * (2 : ℝ) ^ F := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2 : ℝ) ^ (F + 1) := by rw [pow_succ']

/-- Reusable all-height Padé tail exclusion: closes EVERY shell `F ≥ F0` (all the way to `∞`!)
for `cs.length ≤ m`, using `two_log_power_bound_nine_of_two_le` + `t16_budget`. -/
private theorem t16_pade_tail_excludes {m F0 q x : ℕ} {cs : List Circuit}
    (h154 : (15414 / 10000 : ℝ) ^ m ≤ (2 : ℝ) ^ q)
    (he : 9 * q ≤ F0) (hbase : m * (2 * (F0 + 45)) ^ 9 ≤ 2 ^ (F0 - 9 * q))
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
  have hK_bud : (circuitOdds cs : ℝ) ≤ (2 * ((F : ℝ) + 45)) * (2 : ℝ) ^ q := by
    have h1 := (t16_budget p).trans (shell_budget_mono hx_hi len)
    have hpref : (1953 * ((F : ℝ) + 1) + 85020) / 1000 ≤ 2 * ((F : ℝ) + 45) := by linarith
    exact h1.trans (mul_le_mul hpref h154 (by positivity) (by positivity))
  have hK_nn : (0 : ℝ) ≤ circuitOdds cs := Nat.cast_nonneg _
  have hK9 : (circuitOdds cs : ℝ) ^ 9 ≤ (2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ (9 * q) := by
    calc (circuitOdds cs : ℝ) ^ 9 ≤ ((2 * ((F : ℝ) + 45)) * (2 : ℝ) ^ q) ^ 9 :=
          pow_le_pow_left₀ hK_nn hK_bud 9
      _ = (2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ (9 * q) := by rw [mul_pow, ← pow_mul, mul_comm q 9]
  have hlenR : (cs.length : ℝ) ≤ m := by exact_mod_cast len
  have hchain : (x : ℝ) < (m : ℝ) * (2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ (9 * q) := by
    calc (x : ℝ) < (cs.length : ℝ) * (circuitOdds cs : ℝ) ^ 9 := hx_lt
      _ ≤ (m : ℝ) * ((2 * ((F : ℝ) + 45)) ^ 9 * (2 : ℝ) ^ (9 * q)) :=
          mul_le_mul hlenR hK9 (by positivity) (by positivity)
      _ = _ := by ring
  have htail := pade_poly_le_two_pow he hbase F hF_ge
  linarith only [hx_lo, hchain, htail]

private theorem pow_15414_le_86 : (15414 / 10000 : ℝ) ^ 86 ≤ (2 : ℝ) ^ 54 := by
  have h8 : (15414 / 10000 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h6 : (15414 / 10000 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 4 := by norm_num
  calc (15414 / 10000 : ℝ) ^ 86 = ((15414 / 10000 : ℝ) ^ 8) ^ 10 * (15414 / 10000 : ℝ) ^ 6 := by
        rw [← pow_mul, ← pow_add]
    _ ≤ ((2 : ℝ) ^ 5) ^ 10 * (2 : ℝ) ^ 4 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h8 10) h6 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ 54 := by norm_num

private theorem pow_15414_le_135 : (15414 / 10000 : ℝ) ^ 135 ≤ (2 : ℝ) ^ 85 := by
  have h8 : (15414 / 10000 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h7 : (15414 / 10000 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 5 := by norm_num
  calc (15414 / 10000 : ℝ) ^ 135 = ((15414 / 10000 : ℝ) ^ 8) ^ 16 * (15414 / 10000 : ℝ) ^ 7 := by
        rw [← pow_mul, ← pow_add]
    _ ≤ ((2 : ℝ) ^ 5) ^ 16 * (2 : ℝ) ^ 5 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h8 16) h7 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ 85 := by norm_num

/-- **Pillar 3 Flagship — Full-Floor T16 Upgrade at `2^71` (`80 → 86` Circuits, ALL Heights to `∞`!):**
No nontrivial positive Collatz cycle with at most `86` circuits has its least valley `x ≥ 2^71`
(unconditionally across ALL `x ≥ 2^71`, requiring NO upper height cap `H ≤ 10^80`!).
- Bridge `[2^71, 2^75)`: `one_sided_window_71` + `t16_budget`;
- Window `[2^75, 2^700)`: `closes16 82 86 75` + `closes16_mono` + `budget16Le 86 700 (10^105)`;
- Tail `[2^700, ∞)`: all-height Padé `two_log_power_bound_nine_of_two_le` + `t16_budget`. -/
theorem t16_one_sided_floor_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 86) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) : False := by
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 71 := by positivity
    omega
  set F : ℕ := Nat.log 2 x
  have hF_lo : 2 ^ F ≤ x := Nat.pow_log_le_self 2 hx0
  have hF_hi : x < 2 ^ (F + 1) := Nat.lt_pow_succ_log_self (by decide) x
  by_cases h75 : F < 75
  · have hlt75 : x < 2 ^ 75 := hF_hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact t16_one_sided_bridge_excludes (m := 86) (Flo := 71) (Fhi := 74)
      (Qlim := 4640282259296926456) (R := 6592538796884170119)
      one_sided_window_71 (by decide +kernel) (by decide +kernel) p ne len minv lo hlt75
  · by_cases h700 : F < 700
    · have hc : closes16 82 86 75 = true := by decide +kernel
      have hb : budget16Le 86 700 (10 ^ 105) = true := by decide +kernel
      exact t16_window_excludes_shell (closes16_mono hc (by omega)) (budget16Le_anti hb (by omega))
        p ne len minv hF_lo hF_hi
    · have hxpos : 0 < x := by omega
      have hx1 : x ≠ 1 := by
        have hgt : 1 < 2 ^ 71 := by decide
        omega
      exact t16_pade_tail_excludes (m := 86) (F0 := 700) (q := 54)
        pow_15414_le_86 (by decide) (by decide +kernel) p ne len minv hxpos (by omega) hx1

/-- **Pillar 3 Flagship — Full-Floor T16 Upgrade at `2^100` (`125 → 135` Circuits, ALL Heights to `∞`!):**
No nontrivial positive Collatz cycle with at most `135` circuits has its least valley `x ≥ 2^100`
(unconditionally across ALL `x ≥ 2^100`, requiring NO upper height cap `H ≤ 10^80`!).
- Bridge `[2^100, 2^106)`: `one_sided_window_100` + `t16_budget`;
- Window `[2^106, 2^1000)`: `closes16 82 135 106` + `closes16_mono` + `budget16Le 135 1000 (10^105)`;
- Tail `[2^1000, ∞)`: all-height Padé `two_log_power_bound_nine_of_two_le` + `t16_budget`. -/
theorem t16_one_sided_floor_100 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 135) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 100 ≤ x) : False := by
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ 100 := by positivity
    omega
  set F : ℕ := Nat.log 2 x
  have hF_lo : 2 ^ F ≤ x := Nat.pow_log_le_self 2 hx0
  have hF_hi : x < 2 ^ (F + 1) := Nat.lt_pow_succ_log_self (by decide) x
  by_cases h106 : F < 106
  · have hlt106 : x < 2 ^ 106 := hF_hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact t16_one_sided_bridge_excludes (m := 135) (Flo := 100) (Fhi := 105)
      (Qlim := 8360810638231427833453149306) (R := 7473217968876085168632088020)
      one_sided_window_100 (by decide +kernel) (by decide +kernel) p ne len minv lo hlt106
  · by_cases h1000 : F < 1000
    · have hc : closes16 82 135 106 = true := by decide +kernel
      have hb : budget16Le 135 1000 (10 ^ 105) = true := by decide +kernel
      exact t16_window_excludes_shell (closes16_mono hc (by omega)) (budget16Le_anti hb (by omega))
        p ne len minv hF_lo hF_hi
    · have hxpos : 0 < x := by omega
      have hx1 : x ≠ 1 := by
        have hgt : 1 < 2 ^ 100 := by decide
        omega
      exact t16_pade_tail_excludes (m := 135) (F0 := 1000) (q := 85)
        pow_15414_le_135 (by decide) (by decide +kernel) p ne len minv hxpos (by omega) hx1

end T16FullFloors

/-! ## Axiom Audit — EVERY public theorem checked -/

#print axioms segPosOdds_nil
#print axioms segPosOdds_cons
#print axioms segPosOdds_append
#print axioms segPosOdds_eq_zero_of_nonpos
#print axioms neg_defect_three_le_two
#print axioms neg_segs_three_le_two
#print axioms neg_aware_tail_bound
#print axioms defect_pos_dual_ratio
#print axioms single_pos_defect_K_bound_linear
#print axioms single_pos_defect_no_cycle_le_1292
#print axioms two_pos_defect_K_bound
#print axioms two_pos_defect_no_cycle_le_512
#print axioms four_perturbation_alternating_no_cycle
#print axioms four_perturbation_no_cycle
#print axioms neg_aware_methodB_defect_bound
#print axioms methodA_pos_defect_bound
#print axioms five_perturbation_all_pos_no_cycle
#print axioms five_perturbation_three_pos_adj_no_cycle
#print axioms five_perturbation_four_pos_no_cycle
#print axioms five_perturbation_two_one_pos_no_cycle
#print axioms five_perturbation_no_cycle
#print axioms six_perturbation_alternating_barrier
#print axioms t16_one_sided_floor_71
#print axioms t16_one_sided_floor_100

end Collatz.Wave16.AlternatingFourPertAndFloorTable
