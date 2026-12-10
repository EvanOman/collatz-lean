import Collatz.Wave18.SeventyThreeExcluded
import Collatz.Wave18.EscapeDriftAndUniversalMultiSwap

/-!
# Wave 18D — Unconditional `m = 74` Pinning, Exact Exponential Decay of Escaping/Cycle Prefixes (`3n + 1` vs. `5n + 1`) & 2-Adic Valuation Density

This module delivers three orthogonal kernel-verified advances on top of Wave 18A, Wave 18B,
and Wave 18C (strictly targeted already-built imports, zero monolithic `import Mathlib`,
zero `sorry` / `admit` / `native_decide` / custom `axiom`, zero warnings):

## Pillar 1 — Unconditional Classification & Unique Pinning of `m = 74` Circuits (First Step Beyond `≥ 74`)
Building directly on Wave 18B (`min_nontrivial_cycle_circuits_ge_74`,
`corridor73_residual_6250M_to_45757M`), Wave 18A (`corridor73_floor_certificate`,
`minimal_valley_mod_twelve`), Wave 17D (`universal_min_valley_ge_6174023680`), and Wave 14/12's
sharp `to62 + step19 + step20 + open_overlap_rise_budget11` chain:
- **`exponent_pair_classification_6`:** Generalizes Wave 17D's lattice classification to
  `logGap S K < 6 * logGap 630138897 397573379` (`A ∈ {1, 2, 3, 4, 5}` below `q_21 = 6,586,818,670`).
- **`corridor73_full_6174M_to_45757M`:** Joins Wave 18A's `[6,174,023,680, 6,250,000,000)` and
  Wave 18B's `[6,250,000,000, 45,757,000,000)` certificates into a single unified
  `CorridorEmpty73 6174023680 45757000000`.
- **`seventy_four_exponents_pinned`:** Proves unconditionally that EVERY nontrivial 74-circuit
  Collatz cycle STILL pins uniquely to the SINGLE convergent
  **`(K, S) = (397,573,379, 630,138,897)`** (`q_20`):
  - Every `K ≥ q_21 = 6,586,818,670` is excluded unconditionally via `o38_69 = 4,540,413,818 < q_21`
    (`f38` + `High(2^49) ≥ 72` ⇒ `K > 4 * 10^10` ⇒ `o49_71 = 10,973,069,783` ⇒ `f49` ⇒ `finish74`);
  - All four higher multiples `A ∈ {2, 3, 4, 5}` have valley caps `≤ (2, 3, 4, 5, 6, 7, 11)`
    (`= allow73 2047`) and minimal valley `< 2^35 < 45,757,000,000`, so all four are killed
    simultaneously by `corridor73_full_6174M_to_45757M`!
- **`seventy_four_valley_profile`:** All 74 valleys `≥ 6,174,023,680`, and at most
  `(3, 4, 5, 6, 7, 8, 12)` valleys lie below `(2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84)`.
- **`seventy_four_low_valley` & `seventy_four_low_valley_tight`:** Every nontrivial 74-circuit cycle
  has a valley `< 2^36` and in fact strictly below **`57,196,000,000`** (cutting `11,523,476,736` =
  `18.42%` off `[6,174,023,680, 2^36)` before scanning begins).
- **`seventy_four_minimal_valley_window`**, **`seventy_four_of_valley_floor_57196M`**, and
  **`seventy_four_of_stubborn_cut`**: Clean reductions for the `m = 74` corridor and stubborn cut.

## Pillar 2 — Exact Exponential Chernoff Decay (`3n + 1` vs. `5n + 1` Quantitative `0` vs. `≥ 1/2` Separation)
In pure elementary exact arithmetic (zero measure theory):
- **`syracuse_prefix_residue_count`:** For any odd multiplier `c` (`3n + 1` and `5n + 1`) and any
  positive valuation pattern `pat = (a_1, ..., a_K)` with `S = ∑ a_i`, there is a UNIQUE odd
  residue class mod `2^{S + 1}` matching `pat` (exact cardinality `1` mod `2^{S+1}`, and exact
  cardinality `2^{M - S}`, i.e. fraction `2^{-S}`, mod `2^{M + 1}` for all `M ≥ S`).
- **`syracuse_short_sum_exact_binomial`:** Exact negative-binomial / coin-flip duality:
  `syrShortCount c K M = ∑_{S=K}^M C(S - 1, K - 1) 2^{M - S} = ∑_{j=K}^M C(M, j)`.
- **`syracuse_short_sum_chernoff_bound`:** Pure algebraic binomial Chernoff bound via `add_pow` at
  `t = 5/3` (`r = 3/4`) and `4^44 ≤ 19^17 * 3^10`: for `θ = 15849625008 / 10^10` (any `17 M ≤ 27 K`),
  `∑_{S=K}^M C(S - 1, K - 1) 2^{-S} ≤ (19 / 20)^K`.
- **`escaping_and_cycle_prefix_exp_decay` & `escaping_set_zero_upper_density`:** For every `K ≥ 1`,
  the fraction of odd residue classes mod `2^{⌊θ K⌋ + 1}` satisfying `syrValSum n K ≤ ⌊θ K⌋`
  (containing every minimal element of a nontrivial cycle and every escaping orbit at non-decreasing
  prefixes) is `≤ (19 / 20)^K`, decaying to `< ε` for every `ε > 0`.
- **`five_n_plus_one_no_chernoff_decay`:** Exact binomial symmetry on `5n + 1`: for EVERY `K ≥ 1`,
  the exact survival fraction for `syr5ValSum n K ≤ 2 K` is
  `1 / 2 + C(2 K, K) / 2^{2 K + 1} > 1 / 2` (and every surviving class obeys exponential growth
  `5^K * n < 4^K * syr5Iter K n`, hence `n < syr5Iter K n`), yielding a sharp **`0` vs. `≥ 1/2`**
  quantitative density separation between `3n + 1` and `5n + 1`.

## Pillar 3 — Exact 2-Adic Valuation (`v_2(3x + 1)`) Density & Mod-4 Laws on Escaping Orbits & Cycles
- **`syracuse_val_mod_four_iff`:** Links `twoVal (3 * x + 1)` directly to `x % 4` (`v_2 = 1 ↔ x % 4 = 3`,
  `v_2 ≥ 2 ↔ x % 4 = 1`) and to frozen `Collatz.iter`.
- **`syracuse_odd_step_valuation_identities`:** Along ANY `CircuitPath x w y` (`K = circuitOdds w`,
  `S = circuitSteps w`, `m = w.length`), proves `syrIter K x = y`, `syrValSum x K = S`,
  `#{i < K : x_i % 4 = 3} = K - m`, `#{i < K : x_i % 4 = 1} = m`, and every `syrIter i x` is an
  actual frozen `Collatz.iter t x` iterate.
- **`cycle_three_mod_four_density` & `escaping_orbit_three_mod_four_density`:** Deduces directly on
  frozen odd iterates of ANY nontrivial cycle and ANY escaping `3n + 1` orbit (on arbitrarily long
  prefixes of `K` odd iterates) that:
  - `∑_{i < K} v_2(3 x_i + 1) < (15849625008 / 10^10) * K`,
  - `#{i < K : x_i % 4 = 3} > (4150374992 / 10^10) * K` (`> 41.5037%`), AND
  - `#{i < K : x_i % 4 = 1} < (5849625008 / 10^10) * K` (`< 58.4963%`).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave18.SeventyFourPinningAndEscapeDecay

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave7.FiftyPlusCircuits Collatz.Wave8A Collatz.Wave9A Collatz.Wave12.RedTeam Collatz.Wave12A Collatz.Wave13A Collatz.Wave14A
open Collatz.Wave17.OddFloor190537AndSeventyThree
open Collatz.Wave17.MultiSwapCorridorAndEscapeDensity
open Collatz.Wave18.SeventyThreeCorridorAndDensity
open Collatz.Wave18.SeventyThreeExcluded
open Collatz.Wave18.EscapeDriftAndUniversalMultiSwap

local elab "p5% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave5.UnconditionalCircuits
      (`Collatz.Wave5A ++ n.getId.eraseMacroScopes))

/-! ## Section 1: Pillar 1 — Exact Classification & Unique Pinning of `m = 74` Circuits -/

section Pillar1SeventyFour

local elab "p7% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave7.FiftyPlusCircuits
      (`Collatz.Wave7.FiftyPlusCircuits ++ n.getId.eraseMacroScopes))
local elab "p8% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave8.SixtyPlusCircuits
      (`Collatz.Wave8A ++ n.getId.eraseMacroScopes))
local elab "p9% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave9.SimonsDeWegerAndCoupling
      (`Collatz.Wave9A ++ n.getId.eraseMacroScopes))
local elab "p13% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave13.GlobalCutCouplingAndSignAsymmetry
      (`Collatz.Wave13A ++ n.getId.eraseMacroScopes))
local elab "p14% " n:ident : term =>
  Lean.Meta.mkConstWithFreshMVarLevels
    (Lean.mkPrivateNameCore `Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo
      (`Collatz.Wave14A ++ n.getId.eraseMacroScopes))

local notation "Open₁₈" => (p5% OpenBudget)
local notation "High₁₈" => (p5% highCount)

/-- **Generalized Convergent Lattice Classification (`< 6 · logGap`):**
Below `6,586,818,670`, a positive `logGap S K < 6 · logGap 630138897 397573379` forces `(S, K)`
to be one of the first FIVE multiples (`1×, 2×, 3×, 4×, 5×`) of `(630138897, 397573379)`. -/
theorem exponent_pair_classification_6 {S K : ℕ} (hK : 0 < K) (hlt : K < 6586818670)
    (pos : 0 < logGap S K) (small : logGap S K < 6 * logGap 630138897 397573379) :
    (S = 630138897 ∧ K = 397573379) ∨ (S = 1260277794 ∧ K = 795146758) ∨
      (S = 1890416691 ∧ K = 1192720137) ∨ (S = 2520555588 ∧ K = 1590293516) ∨
      (S = 3150694485 ∧ K = 1987866895) := by
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = (S : ℤ) * 6189245291 - (K : ℤ) * 9809721694 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (K : ℤ) * 630138897 - (S : ℤ) * 397573379 := ⟨_, rfl⟩
  have hS : (S : ℤ) = A * 630138897 + B * 9809721694 := by rw [hA, hB]; ring
  have hK' : (K : ℤ) = A * 397573379 + B * 6189245291 := by rw [hA, hB]; ring
  have hSr : (S : ℝ) = (A : ℝ) * 630138897 + (B : ℝ) * 9809721694 := by exact_mod_cast hS
  have hKr : (K : ℝ) = (A : ℝ) * 397573379 + (B : ℝ) * 6189245291 := by exact_mod_cast hK'
  have gpos : 0 < (630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3 := by linarith only [l, u, a, b]
  have lpos : 0 < (6189245291 : ℝ) * Real.log 3 - 9809721694 * Real.log 2 := by linarith only [l, u, a, b]
  have key : logGap S K = (A : ℝ) * ((630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3) -
      (B : ℝ) * ((6189245291 : ℝ) * Real.log 3 - 9809721694 * Real.log 2) := by
    rw [logGap, hSr, hKr]; ring
  have gval : logGap 630138897 397573379 = (630138897 : ℝ) * Real.log 2 - 397573379 * Real.log 3 := by
    norm_num only [logGap, Nat.cast_ofNat]
  rw [gval] at small
  rw [key] at pos small
  have kpos : (0 : ℤ) < K := by exact_mod_cast hK
  have klt : (K : ℤ) < 6586818670 := by exact_mod_cast hlt
  rcases lt_trichotomy B 0 with hb | hb | hb
  · exfalso
    have hA16 : (16 : ℤ) ≤ A := by omega
    have h1 : (16 : ℝ) ≤ A := by exact_mod_cast hA16
    have h2 : (B : ℝ) ≤ 0 := by exact_mod_cast hb.le
    have t1 := mul_le_mul_of_nonneg_right h1 gpos.le
    have t2 := mul_nonneg (neg_nonneg.mpr h2) lpos.le
    linarith only [t1, t2, small, gpos]
  · subst hb
    simp only [Int.cast_zero, zero_mul, sub_zero] at pos small
    have hApos : (0 : ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp pos
    have hAlt : (A : ℝ) < 6 := lt_of_mul_lt_mul_right small gpos.le
    have i1 : (0 : ℤ) < A := by exact_mod_cast hApos
    have i2 : A < (6 : ℤ) := by exact_mod_cast hAlt
    clear hA hB hSr hKr key pos small
    simp only [zero_mul, add_zero] at hS hK'
    interval_cases A
    · left; constructor <;> omega
    · right; left; constructor <;> omega
    · right; right; left; constructor <;> omega
    · right; right; right; left; constructor <;> omega
    · right; right; right; right; constructor <;> omega
  · exfalso
    have h2 : (0 : ℝ) < B := by exact_mod_cast hb
    have t2 := mul_pos h2 lpos
    have hApos : (0 : ℝ) < A := (mul_pos_iff_of_pos_right gpos).mp (by linarith only [t2, pos])
    have i1 : (0 : ℤ) < A := by exact_mod_cast hApos
    omega

/-- **Unified Wave 18A + Wave 18B Corridor Certificate (`[6,174,023,680, 45,757,000,000)`):**
Joins `corridor73_floor_certificate` (`[6.174B, 6.250B)`) and `corridor73_residual_6250M_to_45757M`
(`[6.250B, 45.757B)`) into a single full-corridor emptiness theorem for `allow73 2047`
(caps `≤ (2, 3, 4, 5, 6, 7, 11)`). -/
theorem corridor73_full_6174M_to_45757M : CorridorEmpty73 6174023680 45757000000 := by
  intro n hlo hhi hodd hfut
  by_cases hmid : n < 6250000000
  · exact corridor73_floor_certificate n hlo hmid hodd hfut
  · exact corridor73_residual_6250M_to_45757M n (Nat.le_of_not_lt hmid) hhi hodd hfut

private theorem eightBands6B_18d (vs : List ℕ) (floor : ∀ v ∈ vs, 6000000000 ≤ v) :
    (vs.map (fun v : ℕ => 1 / (v : ℝ))).sum * 2 ^ 49 +
    61057 * (High₁₈ (2 ^ 34) vs : ℝ) + 16384 * (High₁₈ (2 ^ 35) vs : ℝ) + 8192 * (High₁₈ (2 ^ 36) vs : ℝ) +
    6144 * (High₁₈ (2 ^ 38) vs : ℝ) + 1920 * (High₁₈ (2 ^ 42) vs : ℝ) + 127 * (High₁₈ (2 ^ 49) vs : ℝ) +
    (1 / 2) * (High₁₈ (2 ^ 84) vs : ℝ) ≤ 93825 * (vs.length : ℝ) := by
  induction vs with
  | nil => simp [(p14% highNil14)]
  | cons v vs ih =>
    have tail := ih (fun z hz => floor z (List.mem_cons_of_mem _ hz))
    have base := floor v (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, (p14% highCons14)]
    by_cases g6 : 2 ^ 84 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have g4 : 2 ^ 42 ≤ v := by omega
      have g5 : 2 ^ 49 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 84) (by exact_mod_cast g6 : (2 : ℝ) ^ 84 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_left g5, ite_eq_left g6, Nat.cast_add, Nat.cast_one]
      linarith only [tail, step]
    by_cases g5 : 2 ^ 49 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have g4 : 2 ^ 42 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 49) (by exact_mod_cast g5 : (2 : ℝ) ^ 49 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_left g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g4 : 2 ^ 42 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have g3 : 2 ^ 38 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 42) (by exact_mod_cast g4 : (2 : ℝ) ^ 42 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_left g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g3 : 2 ^ 38 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have g2 : 2 ^ 36 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 38) (by exact_mod_cast g3 : (2 : ℝ) ^ 38 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_left g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g2 : 2 ^ 36 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have g1 : 2 ^ 35 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 36) (by exact_mod_cast g2 : (2 : ℝ) ^ 36 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_left g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g1 : 2 ^ 35 ≤ v
    · have g0 : 2 ^ 34 ≤ v := by omega
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 35) (by exact_mod_cast g1 : (2 : ℝ) ^ 35 ≤ v)
      simp only [ite_eq_left g0, ite_eq_left g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    by_cases g0 : 2 ^ 34 ≤ v
    · have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 34) (by exact_mod_cast g0 : (2 : ℝ) ^ 34 ≤ v)
      simp only [ite_eq_left g0, ite_eq_right g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
        ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      linarith only [tail, step]
    have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6000000000)
      (by exact_mod_cast base : (6000000000 : ℝ) ≤ v)
    simp only [ite_eq_right g0, ite_eq_right g1, ite_eq_right g2, ite_eq_right g3, ite_eq_right g4,
      ite_eq_right g5, ite_eq_right g6, Nat.cast_add, Nat.cast_zero]
    linarith only [tail, step]

/-- Sharp `OpenBudget 84` via Wave 13 `to62` + Wave 14 `step19`/`step20` + Wave 12 `T11`. -/
private theorem t69_sharp :
    Open₁₈ 84 69 (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 3 677824848))) := by
  intro x y cs p cap len
  exact (p13% to62) (m := 7) ((p14% step19) (m := 5) ((p14% step20) (m := 3) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm)))) p cap (by omega)

private theorem t71_sharp :
    Open₁₈ 84 71 (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 5 677824848))) := by
  intro x y cs p cap len
  exact (p13% to62) (m := 9) ((p14% step19) (m := 7) ((p14% step20) (m := 5) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm)))) p cap (by omega)

private theorem t74_sharp :
    Open₁₈ 84 74 (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 8 677824848))) := by
  intro x y cs p cap len
  exact (p13% to62) (m := 12) ((p14% step19) (m := 10) ((p14% step20) (m := 8) (fun pp sm sz =>
    open_overlap_rise_budget11 pp sz ((p5% bits_of_cap) sm)))) p cap (by omega)

/-- The `397,573,379 ≤ K` gate at size `74`, unlocked by our `6,000,000,000` universal floor. -/
private theorem gateway74 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (lo : 74 ≤ cs.length) (size : cs.length ≤ 74)
    (floor : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v) :
    397573379 ≤ circuitOdds cs := by
  have nx : x ≠ 1 := by
    have mem : x ∈ circuitValleys x cs := by cases cs <;> simp_all [circuitValleys]
    have xlow := floor x mem
    omega
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  have sz : (cs.length : ℝ) ≤ 74 := by exact_mod_cast size
  have five : ∀ j, Open₁₈ 36 (j + 55) (30602450 + effectiveRiseBudget j 17909000) :=
    fun j => (p8% strengthenedTail) (r := 5) (B := 36) (fun t h => (p8% prefix_five_84) t h) j
  have cheap : (p8% LinearArc) 36 55 1700000 :=
    (p8% extendLinear) (k := 51) (E := 820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 2) (by decide) (by decide +kernel)
  have cheap54 : (p8% LinearArc) 36 54 1000000 :=
    (p8% extendLinear) (k := 51) (E := 820000) (fun q low nz len => (p7% excursion36_51) q low nz len)
      ((p8% eight36) 1) (by decide) (by decide +kernel)
  have cheap57 : (p8% LinearArc) 36 57 1700000 :=
    (p8% extendLinear) (k := 55) (E := 1700000) cheap (five 2) le_rfl (by decide +kernel)
  have nine (j : ℕ) : Open₁₈ 36 (j + 57) (57002450 + effectiveRiseBudget j 33354000) := by
    intro u v ds q low len
    have cap := (p8% prefix_five_84) ((p8% from84) ((p8% prefix9) (m := j)
      (fun pp sm sz => open_overlap_rise_budget pp sz ((p5% bits_of_cap) sm))))
      (by omega) q low len
    omega
  have ar58 : (p8% LinearArc) 36 58 1700000 :=
    (p8% extendLinear) (k := 57) (E := 1700000) cheap57 (nine 1) le_rfl (by decide +kernel)
  have ar59 : (p8% LinearArc) 36 59 1750000 :=
    (p8% extendLinear) (k := 58) (E := 1700000) ar58 ((p8% tenTail) 0) (by decide) (by decide +kernel)
  have seed := odd_steps_through_one_hundred_one p ne nx (by omega)
  have one : 64497107 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 49) p ne (by omega)
      (by omega : cs.length * 36 + 49 * 219000 < _) (by omega) (by decide) (by decide)
      (fun q low nz len => (p7% excursion36_49) q low nz len)
    have high : (50 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut64497107) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  have two : 118212940 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 54) p ne (by omega)
      (by omega : cs.length * 36 + 54 * 1000000 < _) (by omega) (by decide) (by decide) cheap54
    have high : (55 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut118212940) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  have big : 171928773 ≤ circuitOdds cs := by
    by_contra! small
    have count := (p8% countCompleted) (B := 36) (h := 59) p ne (by omega)
      (by omega : cs.length * 36 + 59 * 1750000 < _) (by omega) (by decide) (by decide) ar59
    have high : (60 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast count
    have mix := (p5% reciprocal_by_count) (T := 2 ^ 36) (by decide) (by decide) floor
    rw [(p5% valley_len)] at mix
    apply small.not_ge
    apply (p7% cut171928773) hk pos
    apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
    norm_num only [Nat.reducePow] at high
    norm_num
    linarith only [high, sz]
  by_contra! small
  have hu := (p8% countCompleted) (B := 49) (h := 55) p ne (by omega)
    (by omega : cs.length * 49 + 55 * 3120000 < _) (by omega) (by decide) (by decide)
    (fun q l n b => (p8% linear49a) q l n b)
  have o62 : Open₁₈ 36 62 (13200 + 80618458) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t56) q l n) q l (by omega)
  have o63 : Open₁₈ 36 63 (13200 + 127780337) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p13% t57) q l n) q l (by omega)
  have o64 : Open₁₈ 36 64 (13200 + 133532421) := fun q l n =>
    (p13% viaPrefix13) (B := 36) (n := 6) (by decide) (by decide) (by decide)
      (fun q l n => (p9% compactRow6) q l n) (fun q l n => (p14% t58) q l n) q l (by omega)
  have ht := (p8% countCompletedCapped) (B := 36) (h := 64) (E := 2686344) p ne (by omega)
    (by omega : cs.length * 36 + 64 * 2686344 < _) ((p8% closedFalls) p ne (by omega)) (by decide) (by
      intro u v ds q low nz len
      by_cases s : ds.length ≤ 51
      · have old := (p7% excursion36_51) q low nz s; omega
      by_cases before : ds.length ≤ 62
      · have cost := o62 q low before; omega
      by_cases prev : ds.length ≤ 63
      · have cost := o63 q low prev; omega
      have cost := o64 q low len; omega)
  have med : (65 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast ht
  have top : (56 : ℝ) ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast hu
  have mix := (p7% twiceDiscounted) (T := 2 ^ 36) (U := 2 ^ 49) (by decide) (by decide) (by decide) _ floor
  rw [(p5% valley_len)] at mix
  apply small.not_ge
  apply (p7% cut397573379) hk pos
  apply (individual_reciprocal_gap p ne).trans_le (mix.trans ?_)
  norm_num only [Nat.reducePow] at med top
  norm_num
  linarith only [med, top, sz]

/-- General valley counting helper at size `74` (`397,573,379 ≤ K`). -/
private theorem count74_base {x B h E : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (long : h + 1 ≤ cs.length)
    (four : 397573379 ≤ circuitOdds cs) (floor : ∀ v ∈ circuitValleys x cs, 4 ≤ v)
    (b : B ≤ 49) (b34 : 34 ≤ B) (lo : 65 ≤ h) (hi : h ≤ 70) (elo : 5000000 ≤ E) (ehi : E ≤ 7000000)
    (pay : 384814047 ≤ h * E) (ep : h * E ≤ 397569000)
    (mid : Open₁₈ B (h - 2) (13200 + 224032247)) (pre : Open₁₈ B (h - 1) (13200 + 355091194))
    (top : Open₁₈ B h (13200 + 384768080)) (big : Open₁₈ B (h + 1) (13200 + 609857490)) :
    h + 1 ≤ High₁₈ (2 ^ B) (circuitValleys x cs) := by
  by_cases sm : 3 * circuitOdds cs ≤ 4 * 553000000
  · have charge : cs.length * B + h * E < circuitOdds cs := by
      have q := Nat.mul_le_mul size b; omega
    apply (p8% countCompletedCapped) (h := h) (E := E) p ne long charge
      ((p8% closedFallsAtFour) p ne floor sm) b
    intro u v ds q low nz len
    have rate := Nat.mul_le_mul_left ds.length elo
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases before : ds.length ≤ h - 2
    · have cost := mid q low before; omega
    by_cases prev : ds.length ≤ h - 1
    · have cost := pre q low prev
      have el : ds.length = h - 1 := by omega
      have e1 : (h - 1) * E + E = h * E := by
        obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
        simp [Nat.succ_mul]
      rw [el]; omega
    have cost := top q low len
    have el : ds.length = h := by omega
    rw [el]; omega
  · have charge : cs.length * B + h * 10000000 < circuitOdds cs := by
      have q := Nat.mul_le_mul size b; omega
    apply (p7% countHigh) (B := B) (h := h) (E := 10000000) p long charge
    intro u v ds q low nz len
    by_cases one : ds.length ≤ 1
    · have cost := (p5% tail_budget) B 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases before : ds.length ≤ h
    · have cost := top q low before; omega
    have cost := big q low len; omega

/-- Seven valley counts at `m = 74` (`397,573,379 ≤ K`): at least `71, 70, 69, 68, 67, 66, 62`
valleys lie at or above `2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84` (caps `≤ 3, 4, 5, 6, 7, 8, 12`). -/
private theorem counts74 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 74 ≤ cs.length) (size : cs.length ≤ 74) (four : 397573379 ≤ circuitOdds cs)
    (floor : ∀ v ∈ circuitValleys x cs, 4 ≤ v) :
    71 ≤ High₁₈ (2 ^ 34) (circuitValleys x cs) ∧ 70 ≤ High₁₈ (2 ^ 35) (circuitValleys x cs) ∧
    69 ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) ∧ 68 ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) ∧
    67 ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) ∧ 66 ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) ∧
    62 ≤ High₁₈ (2 ^ 84) (circuitValleys x cs) := by
  obtain ⟨m34, q34, t34, g34, _⟩ := (p14% budgets72) (B := 34) (n := 8) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow8) q l n)
  obtain ⟨m35, q35, t35, g35, _⟩ := (p14% budgets72) (B := 35) (n := 7) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow7) q l n)
  obtain ⟨m36, q36, t36', g36, _⟩ := (p14% budgets72) (B := 36) (n := 6) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow6) q l n)
  obtain ⟨m38, q38, t38, g38, _⟩ := (p14% budgets72) (B := 38) (n := 5) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow5) q l n)
  obtain ⟨m42, q42, t42, g42, _⟩ := (p14% budgets72) (B := 42) (n := 4) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow4) q l n)
  obtain ⟨m49, q49, t49, g49, _⟩ := (p14% budgets72) (B := 49) (n := 3) (by decide) (by decide) (by decide)
    (fun q l n => (p9% compactRow3) q l n)
  have c34 := count74_base (B := 34) (h := 70) (E := 5600000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m34 q l n) (fun q l n => q34 q l n) (fun q l n => t34 q l n) (fun q l n => g34 q l n)
  have c35 := count74_base (B := 35) (h := 69) (E := 5761000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m35 q l n) (fun q l n => q35 q l n) (fun q l n => t35 q l n) (fun q l n => g35 q l n)
  have c36 := count74_base (B := 36) (h := 68) (E := 5846000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m36 q l n) (fun q l n => q36 q l n) (fun q l n => t36' q l n) (fun q l n => g36 q l n)
  have c38 := count74_base (B := 38) (h := 67) (E := 5933000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m38 q l n) (fun q l n => q38 q l n) (fun q l n => t38 q l n) (fun q l n => g38 q l n)
  have c42 := count74_base (B := 42) (h := 66) (E := 6023000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m42 q l n) (fun q l n => q42 q l n) (fun q l n => t42 q l n) (fun q l n => g42 q l n)
  have c49 := count74_base (B := 49) (h := 65) (E := 6116000) p ne size (by omega) four floor
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun q l n => m49 q l n) (fun q l n => q49 q l n) (fun q l n => t49 q l n) (fun q l n => g49 q l n)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 61) (E := 6517490) p (by omega)
    (by omega : cs.length * 84 + 61 * 6517490 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      by_cases s60 : ds.length ≤ 60
      · have cost := (p13% t60) q low s60; omega
      by_cases s61 : ds.length ≤ 61
      · have cost := (p13% t61) q low s61; omega
      have cost := (p13% t62) q low len; omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Sharper valley counts at `m = 74` for the double convergent `(795146758, 1260277794)`:
gives `High ≥ (72, 71, 70, 69, 68, 67, 63)` = EXACT `allow73 2047` caps `(2, 3, 4, 5, 6, 7, 11)`! -/
private theorem counts74_double {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (lo : 74 ≤ cs.length) (size : cs.length ≤ 74)
    (hK2 : circuitOdds cs = 795146758) (hS2 : circuitSteps cs = 1260277794) :
    72 ≤ High₁₈ (2 ^ 34) (circuitValleys x cs) ∧ 71 ≤ High₁₈ (2 ^ 35) (circuitValleys x cs) ∧
    70 ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) ∧ 69 ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) ∧
    68 ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) ∧ 67 ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) ∧
    63 ≤ High₁₈ (2 ^ 84) (circuitValleys x cs) := by
  have hfalls : (p8% BoundedFalls) cs := by
    have hsplit : circuitSteps cs = circuitOdds cs + (cs.map Circuit.fall).sum :=
      (p14% steps_split) cs
    intro c hc
    have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := Circuit.fall) hc)
    omega
  have stepCap : ∀ (B n C : ℕ) (b : B ≤ 49) (hn3 : 3 ≤ n) (hn : n ≤ 8) (hc : C ≤ 3400)
      (pre : (p8% PrefixCap) B n C) (h : ℕ) (hh : h = n + 63) (hle : h + 1 ≤ cs.length),
      h + 1 ≤ High₁₈ (2 ^ B) (circuitValleys x cs) := by
    intro B n C b hn3 hn hc pre h hh hle
    obtain ⟨m60, _, _, g63, _⟩ := (p14% budgets72) b hn hc pre
    have hcharge : cs.length * B + h * 11100000 < circuitOdds cs := by
      have q1 := Nat.mul_le_mul size b; omega
    apply (p8% countCompletedCapped) (B := B) (h := h) (E := 11100000) p ne hle hcharge hfalls b
    intro u v ds q low nz len
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases s60 : ds.length ≤ n + 60
    · have cost := m60 q low s60; omega
    have cost := g63 q low (by omega)
    omega
  have c34 := stepCap 34 8 3400 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow8) q l n) 71 rfl (by omega)
  have c35 := stepCap 35 7 150 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow7) q l n) 70 rfl (by omega)
  have c36 := stepCap 36 6 135 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow6) q l n) 69 rfl (by omega)
  have c38 := stepCap 38 5 122 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow5) q l n) 68 rfl (by omega)
  have c42 := stepCap 42 4 108 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow4) q l n) 67 rfl (by omega)
  have c49 := stepCap 49 3 92 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow3) q l n) 66 rfl (by omega)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 62) (E := 12800000) p (by omega)
    (by omega : cs.length * 84 + 62 * 12800000 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      by_cases s60 : ds.length ≤ 60
      · have cost := (p13% t60) q low s60; omega
      have cost := (p13% t63) q low (by omega); omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Sharper valley counts at `m = 74` for `K ≥ 1,192,720,137` (`A = 3, 4, 5`):
ALSO gives `High ≥ (72, 71, 70, 69, 68, 67, 63)` = EXACT `allow73 2047` caps `(2, 3, 4, 5, 6, 7, 11)`! -/
private theorem counts74_triple {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (lo : 74 ≤ cs.length) (size : cs.length ≤ 74) (hK3 : 1192720137 ≤ circuitOdds cs) :
    72 ≤ High₁₈ (2 ^ 34) (circuitValleys x cs) ∧ 71 ≤ High₁₈ (2 ^ 35) (circuitValleys x cs) ∧
    70 ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) ∧ 69 ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) ∧
    68 ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) ∧ 67 ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) ∧
    63 ≤ High₁₈ (2 ^ 84) (circuitValleys x cs) := by
  have hcap64 : 13200 + (384768080 + effectiveRiseBudget 2 225089410) ≤ 66 * 16700000 := by
    decide +kernel
  have stepHigh : ∀ (B n C : ℕ) (b : B ≤ 49) (hn3 : 3 ≤ n) (hn : n ≤ 8) (hc : C ≤ 3400)
      (pre : (p8% PrefixCap) B n C) (h : ℕ) (hh : h = n + 63) (hle : h + 1 ≤ cs.length),
      h + 1 ≤ High₁₈ (2 ^ B) (circuitValleys x cs) := by
    intro B n C b hn3 hn hc pre h hh hle
    obtain ⟨_, _, _, g63, o64, _, _⟩ := (p14% budgets72) b hn hc pre
    have hcharge : cs.length * B + h * 16700000 < circuitOdds cs := by
      have q1 := Nat.mul_le_mul size b; omega
    apply (p7% countHigh) (B := B) (h := h) (E := 16700000) p hle hcharge
    intro u v ds q low nz len
    by_cases one : ds.length ≤ 1
    · have cost := (p5% tail_budget) B 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
      omega
    by_cases s : ds.length ≤ 54
    · have old := (p7% excursion49_54) q (low.trans_le (Nat.pow_le_pow_right (by decide) b)) nz s; omega
    by_cases s63 : ds.length ≤ n + 63
    · have cost := g63 q low s63; omega
    have cost := o64 q low (by omega)
    have hrate : 66 * 16700000 ≤ (ds.length - 1) * 16700000 := Nat.mul_le_mul_right 16700000 (by omega)
    omega
  have c34 := stepHigh 34 8 3400 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow8) q l n) 71 rfl (by omega)
  have c35 := stepHigh 35 7 150 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow7) q l n) 70 rfl (by omega)
  have c36 := stepHigh 36 6 135 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow6) q l n) 69 rfl (by omega)
  have c38 := stepHigh 38 5 122 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow5) q l n) 68 rfl (by omega)
  have c42 := stepHigh 42 4 108 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow4) q l n) 67 rfl (by omega)
  have c49 := stepHigh 49 3 92 (by decide) (by decide) (by decide) (by decide) (fun q l n => (p9% compactRow3) q l n) 66 rfl (by omega)
  have c84 := (p7% countHigh) (T := 2 ^ 84) (B := 84) (h := 62) (E := 19200000) p (by omega)
    (by omega : cs.length * 84 + 62 * 19200000 < _) (by
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · have cost := (p5% tail_budget) 84 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one
        omega
      by_cases s : ds.length ≤ 36
      · have cost := (p13% t36) q low s; omega
      have cost := (p13% t63) q low (by omega); omega)
  exact ⟨c34, c35, c36, c38, c42, c49, c84⟩

/-- Closing argument above a 49-bit floor at size `74` using `t74_sharp` (`40.89B < 10^12`). -/
private theorem finish74 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (floor : ∀ v ∈ circuitValleys x cs, 2 ^ 49 ≤ v) :
    False := by
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor).1
  obtain ⟨a, b, c, d⟩ := (p7% growthLogs)
  have high : 10 ^ 12 < circuitOdds cs := by
    apply linear_gap_cutoff (p := 1193652440098) (q := 753110839881) (by decide) hk pos
      ((p7% commonGap) p ne size (by decide) floor)
    · push_cast; linarith only [a, b, c, d]
    · norm_num; linarith only [a, b, c, d]
  have small :
      384768080 + (269686293 + (504220437 + effectiveRiseBudget11 8 677824848)) < 10 ^ 12 := by
    decide +kernel
  have f84 := (p5% floorOfBudget) p size (small.trans high) (fun q l n => t74_sharp q l n)
  have big : 13 * 10 ^ 21 < circuitOdds cs := by
    apply linear_gap_cutoff (p := 12261796429850908150604) (q := 7736332199829210068325)
      (by decide) hk pos ((p7% commonGap) p ne size (by decide) f84)
    · push_cast; linarith only [a, b, c, d]
    · norm_num; linarith only [a, b, c, d]
  have upper := ((t8_rotation_ceilings p ne).1 (by omega)).2
  omega

private theorem valleys_append_18d {x y : ℕ} {a : List Circuit} (b : List Circuit)
    (p : CircuitPath x a y) :
    circuitValleys x (a ++ b) = circuitValleys x a ++ circuitValleys y b := by
  induction p with
  | nil => rfl
  | cons f _ ih => simp only [List.cons_append, circuitValleys, f.next_eq, ih]

/-- Kills ALL higher multiples `A ∈ {2, 3, 4, 5}` at `m = 74` simultaneously via
`corridor73_full_6174M_to_45757M`: every `A ∈ {2, 3, 4, 5}` satisfies
`High ≥ (72, 71, 70, 69, 68, 67, 63)` (`allow73 2047` caps `(2, 3, 4, 5, 6, 7, 11)`),
forces a minimal valley `n ∈ [6,174,023,680, 2^35) ⊆ [6,174,023,680, 45,757,000,000)`,
and yields `Fut73 false n n (allow73 2047) 73`! -/
private theorem kill_multi_74 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (nx : x ≠ 1) (lo : 74 ≤ cs.length) (size : cs.length ≤ 74)
    (hgap2 : 2 * logGap 630138897 397573379 ≤ logGap (circuitSteps cs) (circuitOdds cs))
    (hcounts : 72 ≤ High₁₈ (2 ^ 34) (circuitValleys x cs) ∧
      71 ≤ High₁₈ (2 ^ 35) (circuitValleys x cs) ∧
      70 ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) ∧
      69 ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) ∧
      68 ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) ∧
      67 ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) ∧
      63 ≤ High₁₈ (2 ^ 84) (circuitValleys x cs)) : False := by
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := hcounts
  have floor := universal_min_valley_ge_6174023680 p ne nx
  have floor6B : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v :=
    fun v hv => (by decide : 6000000000 ≤ 6174023680).trans (floor v hv)
  have vl := (p5% valley_len) x cs
  have len74 : cs.length = 74 := by omega
  -- Minimal valley must be < 2^35 < 45,757,000,000 (else sum(1/v)*2^49 ≤ 75908 < 119169 ≤ 2*logGap*2^49)
  have hlow35 : ∃ v ∈ circuitValleys x cs, v < 2 ^ 35 := by
    by_contra! all35
    have e34 := (p14% highAll14) (fun v hv => (by decide : 2 ^ 34 ≤ 2 ^ 35).trans (all35 v hv))
    have e35 := (p14% highAll14) all35
    rw [vl] at e34 e35
    have h34 : (High₁₈ (2 ^ 34) (circuitValleys x cs) : ℝ) = 74 := by exact_mod_cast e34.trans len74
    have h35 : (High₁₈ (2 ^ 35) (circuitValleys x cs) : ℝ) = 74 := by exact_mod_cast e35.trans len74
    have r36 : (70 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast c36
    have r38 : (69 : ℝ) ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast c38
    have r42 : (68 : ℝ) ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast c42
    have r49 : (67 : ℝ) ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast c49
    have r84 : (63 : ℝ) ≤ High₁₈ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast c84
    have lr : (cs.length : ℝ) = 74 := by exact_mod_cast len74
    have mix := eightBands6B_18d _ floor6B
    rw [vl] at mix
    have gapSum := hgap2.trans_lt (individual_reciprocal_gap p ne)
    obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
    norm_num only [logGap, Nat.cast_ofNat] at gapSum
    norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix h34 h35 r36 r38 r42 r49 r84
    linarith only [mix, h34, h35, r36, r38, r42, r49, r84, lr, gapSum, l, u, a, b]
  classical
  have ex : ∃ v, v ∈ circuitValleys x cs := by
    cases cs with
    | nil => exact absurd rfl ne
    | cons _ _ => exact ⟨x, by simp [circuitValleys]⟩
  let n := Nat.find ex
  have hn_mem : n ∈ circuitValleys x cs := Nat.find_spec ex
  have hn_min : ∀ v ∈ circuitValleys x cs, n ≤ v := fun v hv => Nat.find_min' ex hv
  have hn_lo : 6174023680 ≤ n := floor n hn_mem
  obtain ⟨v0, hv0_mem, hv0_lt⟩ := hlow35
  have hn_hi : n < 45757000000 :=
    lt_trans (lt_of_le_of_lt (hn_min v0 hv0_mem) hv0_lt) (by decide : 2 ^ 35 < 45757000000)
  have hmod12 := minimal_valley_mod_twelve p ne nx hn_mem hn_min
  have hodd : n % 2 = 1 := by omega
  have hn3 : n % 3 ≠ 0 := by omega
  obtain ⟨a, b, rfl, ha, hb⟩ := (p5% rotateAt) p hn_mem
  have q := (p5% joinPath) hb ha
  have hval_perm : (circuitValleys n (b ++ a)).Perm (circuitValleys x (a ++ b)) := by
    rw [valleys_append_18d a hb, valleys_append_18d b ha]
    exact List.perm_append_comm
  have hmin_rot : ∀ v ∈ circuitValleys n (b ++ a), n ≤ v :=
    fun v hv => hn_min v (hval_perm.subset hv)
  have hlen_rot : 73 ≤ (b ++ a).length := by simp [Nat.add_comm] at len74 ⊢; omega
  have hcnt : ∀ i, i < 7 →
      (circuitValleys n (b ++ a)).countP (fun v => decide (v < Collatz.Wave16A.thr i)) ≤
        allow73 2047 i := by
    intro i hi
    rw [hval_perm.countP_eq]
    have e34 := (p14% high_add_countP) (2 ^ 34) (circuitValleys x (a ++ b))
    have e35 := (p14% high_add_countP) (2 ^ 35) (circuitValleys x (a ++ b))
    have e36 := (p14% high_add_countP) (2 ^ 36) (circuitValleys x (a ++ b))
    have e38 := (p14% high_add_countP) (2 ^ 38) (circuitValleys x (a ++ b))
    have e42 := (p14% high_add_countP) (2 ^ 42) (circuitValleys x (a ++ b))
    have e49 := (p14% high_add_countP) (2 ^ 49) (circuitValleys x (a ++ b))
    have e84 := (p14% high_add_countP) (2 ^ 84) (circuitValleys x (a ++ b))
    have ha0 : allow73 2047 0 = 2 := by decide
    have ha1 : allow73 2047 1 = 3 := by decide
    have ha2 : allow73 2047 2 = 4 := by decide
    have ha3 : allow73 2047 3 = 5 := by decide
    have ha4 : allow73 2047 4 = 6 := by decide
    have ha5 : allow73 2047 5 = 7 := by decide
    have ha6 : allow73 2047 6 = 11 := by decide
    interval_cases i
    · rw [ha0]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha1]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha2]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha3]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha4]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha5]; simp only [Collatz.Wave16A.thr]; omega
    · rw [ha6]; simp only [Collatz.Wave16A.thr]; omega
  have hFut : Fut73 false n n (allow73 2047) 73 :=
    ⟨n, ⟨0, by simp, hodd⟩, hn3, b ++ a, n, q, hlen_rot, hmin_rot, hcnt⟩
  exact corridor73_full_6174M_to_45757M n hn_lo hn_hi hodd hFut

/-- Core pinning of size-74 cycles above `6,174,023,680`. -/
private theorem pin74 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (nx : x ≠ 1) (lo : 74 ≤ cs.length) (size : cs.length ≤ 74) :
    circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897 := by
  have floor := universal_min_valley_ge_6174023680 p ne nx
  have floor6B : ∀ v ∈ circuitValleys x cs, 6000000000 ≤ v :=
    fun v hv => (by decide : 6000000000 ≤ 6174023680).trans (floor v hv)
  have four := gateway74 p ne lo size floor6B
  have floor4 : ∀ v ∈ circuitValleys x cs, 4 ≤ v :=
    fun v hv => (by decide : 4 ≤ 6000000000).trans (floor6B v hv)
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := counts74 p ne lo size four floor4
  have r34 : (71 : ℝ) ≤ High₁₈ (2 ^ 34) (circuitValleys x cs) := by exact_mod_cast c34
  have r35 : (70 : ℝ) ≤ High₁₈ (2 ^ 35) (circuitValleys x cs) := by exact_mod_cast c35
  have r36 : (69 : ℝ) ≤ High₁₈ (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast c36
  have r38 : (68 : ℝ) ≤ High₁₈ (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast c38
  have r42 : (67 : ℝ) ≤ High₁₈ (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast c42
  have r49 : (66 : ℝ) ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast c49
  have r84 : (62 : ℝ) ≤ High₁₈ (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast c84
  have sz : (cs.length : ℝ) ≤ 74 := by exact_mod_cast size
  have mix := eightBands6B_18d _ floor6B
  rw [(p5% valley_len)] at mix
  have hk := (List.length_pos_iff.mpr ne).trans_le p.count_bounds.1
  have pos := (circuit_log_gap p ne (by decide) floor6B).1
  have gapSum := individual_reciprocal_gap p ne
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  by_cases hbig : 6586818670 ≤ circuitOdds cs
  · exfalso
    -- Sharp T11 + step19 + step20: compactRow5 (B=38, n=5) + t69_sharp (5 + 69 = 74): 4.54B < 6.58B!
    have o38_69 : Open₁₈ 38 (5 + 69)
        (13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 3 677824848)))) :=
      (p13% viaPrefix13) (B := 38) (n := 5) (by decide) (by decide) (by decide)
        (fun q l n => (p9% compactRow5) q l n) t69_sharp
    have f38 := (p5% floorOfBudget) p (size.trans (by decide : 74 ≤ 5 + 69))
      (lt_of_lt_of_le
        (by decide +kernel :
          13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 3 677824848))) <
            6586818670) hbig)
      (fun q l n => o38_69 q l n)
    -- compactRow3 (B=49, n=3) + t63 / t69_sharp: h = 71 => 72 ≤ High (2^49) (at most 2 valleys < 2^49)!
    obtain ⟨_, _, _, o49_63, _, _, _⟩ := (p14% budgets72) (B := 49) (n := 3) (by decide) (by decide)
      (by decide) (fun q l n => (p9% compactRow3) q l n)
    have o49_69 : Open₁₈ 49 (3 + 69)
        (13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 3 677824848)))) :=
      (p13% viaPrefix13) (B := 49) (n := 3) (by decide) (by decide) (by decide)
        (fun q l n => (p9% compactRow3) q l n) t69_sharp
    have h49_72 : 72 ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) := by
      have hch : cs.length * 49 + 71 * 92000000 < circuitOdds cs := by omega
      apply (p7% countHigh) (B := 49) (h := 71) (E := 92000000) p (by omega) hch
      intro u v ds q low nz len
      by_cases one : ds.length ≤ 1
      · exact ((p5% tail_budget) 49 1 1 (fun i hi => by interval_cases i <;> decide +kernel) q low one).trans
          (Nat.le_add_right _ _)
      by_cases s : ds.length ≤ 54
      · exact ((p7% excursion49_54) q low nz s).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by decide : 3120000 ≤ 92000000)) _)
      by_cases s66 : ds.length ≤ 66
      · have cost := o49_63 q low (by omega)
        have hcap : 13200 + 609857490 ≤ 49 + 54 * 92000000 := by decide
        have hrate : 54 * 92000000 ≤ (ds.length - 1) * 92000000 := Nat.mul_le_mul_right 92000000 (by omega)
        exact cost.trans (hcap.trans (Nat.add_le_add_left hrate 49))
      have cost := o49_69 q low (by omega)
      have hcap :
          13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 3 677824848))) ≤
            49 + 66 * 92000000 := by decide +kernel
      have hrate : 66 * 92000000 ≤ (ds.length - 1) * 92000000 := Nat.mul_le_mul_right 92000000 (by omega)
      exact cost.trans (hcap.trans (Nat.add_le_add_left hrate 49))
    have r49_72 : (72 : ℝ) ≤ High₁₈ (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast h49_72
    have mix2 := (p5% reciprocal_by_count) (T := 2 ^ 49) (by decide) (by decide) f38
    rw [(p5% valley_len)] at mix2
    obtain ⟨a', b', c', d'⟩ := (p7% growthLogs)
    have high : 4 * 10 ^ 10 < circuitOdds cs := by
      apply linear_gap_cutoff (p := 103768467013) (q := 65470613321) (G := 4168 / 2 ^ 49) (by decide) hk pos
      · apply gapSum.trans_le (mix2.trans ?_)
        norm_num only [Nat.reducePow, Nat.cast_ofNat] at r49_72 ⊢
        linarith only [r49_72, sz]
      · push_cast; linarith only [a', b', c', d']
      · norm_num; linarith only [a', b', c', d']
    have o49_71 : Open₁₈ 49 (3 + 71)
        (13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 5 677824848)))) :=
      (p13% viaPrefix13) (B := 49) (n := 3) (by decide) (by decide) (by decide)
        (fun q l n => (p9% compactRow3) q l n) t71_sharp
    apply finish74 p ne size
    exact (p5% floorOfBudget) p (size.trans (by decide : 74 ≤ 3 + 71))
      (lt_trans
        (by decide +kernel :
          13200 + (384768080 + (269686293 + (504220437 + effectiveRiseBudget11 5 677824848))) <
            4 * 10 ^ 10) high)
      (fun q l n => o49_71 q l n)
  · have small : logGap (circuitSteps cs) (circuitOdds cs) < 6 * logGap 630138897 397573379 := by
      apply gapSum.trans_le
      norm_num only [logGap, Nat.cast_ofNat]
      norm_num only [Nat.reducePow, Nat.cast_ofNat] at mix r34 r35 r36 r38 r42 r49 r84
      linarith only [mix, r34, r35, r36, r38, r42, r49, r84, sz, l, u, a, b]
    have hgpos : 0 < logGap 630138897 397573379 := by
      norm_num only [logGap, Nat.cast_ofNat]; linarith only [l, u, a, b]
    rcases exponent_pair_classification_6 hk (by omega) pos small with
        ⟨hS, hK⟩ | ⟨hS, hK⟩ | ⟨hS, hK⟩ | ⟨hS, hK⟩ | ⟨hS, hK⟩
    · exact ⟨hK, hS⟩
    · exfalso
      have hg2 : 2 * logGap 630138897 397573379 ≤ logGap (circuitSteps cs) (circuitOdds cs) := by
        rw [hS, hK]; unfold logGap; push_cast; linarith
      exact kill_multi_74 p ne nx lo size hg2 (counts74_double p ne lo size hK hS)
    · exfalso
      have hg2 : 2 * logGap 630138897 397573379 ≤ logGap (circuitSteps cs) (circuitOdds cs) := by
        rw [hS, hK]; unfold logGap at hgpos ⊢; push_cast at hgpos ⊢; linarith
      exact kill_multi_74 p ne nx lo size hg2 (counts74_triple p lo size (by omega))
    · exfalso
      have hg2 : 2 * logGap 630138897 397573379 ≤ logGap (circuitSteps cs) (circuitOdds cs) := by
        rw [hS, hK]; unfold logGap at hgpos ⊢; push_cast at hgpos ⊢; linarith
      exact kill_multi_74 p ne nx lo size hg2 (counts74_triple p lo size (by omega))
    · exfalso
      have hg2 : 2 * logGap 630138897 397573379 ≤ logGap (circuitSteps cs) (circuitOdds cs) := by
        rw [hS, hK]; unfold logGap at hgpos ⊢; push_cast at hgpos ⊢; linarith
      exact kill_multi_74 p ne nx lo size hg2 (counts74_triple p lo size (by omega))

/-- **Pillar 1 Flagship — Exact Unconditional Exponent Pinning at `m = 74` Circuits:**
Every nontrivial positive closed Collatz circuit path with at most `74` maximal circuits has
EXACTLY `74` circuits, EXACTLY `397,573,379` odd steps, and EXACTLY `630,138,897` halvings!
Every other exponent pair `(K, S)` — including `A = 2, 3, 4, 5` (killed by Wave 18A+18B's
`CorridorEmpty73`) and ALL `K ≥ q_21 = 6,586,818,670` (killed via `step19 + step20 + T11`) —
is unconditionally excluded with zero external axioms! -/
theorem seventy_four_exponents_pinned {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (nx : x ≠ 1) :
    cs.length = 74 ∧ circuitOdds cs = 397573379 ∧ circuitSteps cs = 630138897 := by
  have lo : 74 ≤ cs.length := min_nontrivial_cycle_circuits_ge_74 p ne nx
  obtain ⟨hK, hS⟩ := pin74 p ne nx lo size
  exact ⟨by omega, hK, hS⟩

/-- **Pillar 1 Flagship — Exact Valley Profile of Any Surviving `74`-Circuit Cycle:**
All 74 valleys are at least `6,174,023,680`, and at most `3, 4, 5, 6, 7, 8, 12` of them lie below
`2^34, 2^35, 2^36, 2^38, 2^42, 2^49, 2^84`. -/
theorem seventy_four_valley_profile {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (nx : x ≠ 1) :
    (∀ v ∈ circuitValleys x cs, 6174023680 ≤ v) ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 34)) ≤ 3 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 35)) ≤ 4 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 36)) ≤ 5 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 38)) ≤ 6 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 42)) ≤ 7 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 49)) ≤ 8 ∧
    (circuitValleys x cs).countP (fun v => decide (v < 2 ^ 84)) ≤ 12 := by
  obtain ⟨len, hK, -⟩ := seventy_four_exponents_pinned p ne size nx
  have floor := universal_min_valley_ge_6174023680 p ne nx
  have floor4 : ∀ v ∈ circuitValleys x cs, 4 ≤ v :=
    fun v hv => (by decide : 4 ≤ 6174023680).trans (floor v hv)
  obtain ⟨c34, c35, c36, c38, c42, c49, c84⟩ := counts74 p ne (by omega) size (by omega) floor4
  have vl := (p5% valley_len) x cs
  have e34 := (p14% high_add_countP) (2 ^ 34) (circuitValleys x cs)
  have e35 := (p14% high_add_countP) (2 ^ 35) (circuitValleys x cs)
  have e36 := (p14% high_add_countP) (2 ^ 36) (circuitValleys x cs)
  have e38 := (p14% high_add_countP) (2 ^ 38) (circuitValleys x cs)
  have e42 := (p14% high_add_countP) (2 ^ 42) (circuitValleys x cs)
  have e49 := (p14% high_add_countP) (2 ^ 49) (circuitValleys x cs)
  have e84 := (p14% high_add_countP) (2 ^ 84) (circuitValleys x cs)
  refine ⟨floor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private def High18d (T : ℕ) (vs : List ℕ) : ℕ :=
  vs.countP (fun v => decide (T ≤ v))

private theorem high18d_add_low (T : ℕ) (vs : List ℕ) :
    High18d T vs + vs.countP (fun v => decide (v < T)) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [High18d, List.countP_cons, List.length_cons] at ih ⊢
    by_cases h : T ≤ v
    · have hnot : ¬ v < T := by omega
      simp only [h, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hlt : v < T := by omega
      simp only [h, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem sixBands57B (vs : List ℕ) (hfloor : ∀ v ∈ vs, 57196000000 ≤ v) :
    (vs.map (fun (v : ℕ) => (1 : ℝ) / (v : ℝ))).sum ≤
      (vs.length : ℝ) / 57196000000 -
      (High18d (2 ^ 36) vs : ℝ) * (1 / 57196000000 - 1 / 2 ^ 36) -
      (High18d (2 ^ 38) vs : ℝ) * (1 / 2 ^ 36 - 1 / 2 ^ 38) -
      (High18d (2 ^ 42) vs : ℝ) * (1 / 2 ^ 38 - 1 / 2 ^ 42) -
      (High18d (2 ^ 49) vs : ℝ) * (1 / 2 ^ 42 - 1 / 2 ^ 49) -
      (High18d (2 ^ 84) vs : ℝ) * (1 / 2 ^ 49 - 1 / 2 ^ 84) := by
  induction vs with
  | nil => simp [High18d]
  | cons v rest ih =>
    have hv : 57196000000 ≤ v := hfloor v (by simp)
    have hrest := ih (fun w hw => hfloor w (by simp [hw]))
    have hinv : ∀ T : ℕ, 0 < T → T ≤ v → (1 : ℝ) / (v : ℝ) ≤ 1 / (T : ℝ) := by
      intro T hT hTv
      exact one_div_le_one_div_of_le (by exact_mod_cast hT) (by exact_mod_cast hTv)
    have hstep :
        (1 : ℝ) / (v : ℝ) ≤
          1 / 57196000000 -
          (if 2 ^ 36 ≤ v then (1 : ℝ) else 0) * (1 / 57196000000 - 1 / 2 ^ 36) -
          (if 2 ^ 38 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 36 - 1 / 2 ^ 38) -
          (if 2 ^ 42 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 38 - 1 / 2 ^ 42) -
          (if 2 ^ 49 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 42 - 1 / 2 ^ 49) -
          (if 2 ^ 84 ≤ v then (1 : ℝ) else 0) * (1 / 2 ^ 49 - 1 / 2 ^ 84) := by
      by_cases h84 : 2 ^ 84 ≤ v
      · have h49 : 2 ^ 49 ≤ v := (by decide : 2 ^ 49 ≤ 2 ^ 84).trans h84
        have h42 : 2 ^ 42 ≤ v := (by decide : 2 ^ 42 ≤ 2 ^ 49).trans h49
        have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
        have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
        simp only [h84, h49, h42, h38, h36, ↓reduceIte]
        have := hinv (2 ^ 84) (by decide) h84; push_cast at this; linarith
      · by_cases h49 : 2 ^ 49 ≤ v
        · have h42 : 2 ^ 42 ≤ v := (by decide : 2 ^ 42 ≤ 2 ^ 49).trans h49
          have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
          have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
          simp only [h84, h49, h42, h38, h36, ↓reduceIte]
          have := hinv (2 ^ 49) (by decide) h49; push_cast at this; linarith
        · by_cases h42 : 2 ^ 42 ≤ v
          · have h38 : 2 ^ 38 ≤ v := (by decide : 2 ^ 38 ≤ 2 ^ 42).trans h42
            have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
            simp only [h84, h49, h42, h38, h36, ↓reduceIte]
            have := hinv (2 ^ 42) (by decide) h42; push_cast at this; linarith
          · by_cases h38 : 2 ^ 38 ≤ v
            · have h36 : 2 ^ 36 ≤ v := (by decide : 2 ^ 36 ≤ 2 ^ 38).trans h38
              simp only [h84, h49, h42, h38, h36, ↓reduceIte]
              have := hinv (2 ^ 38) (by decide) h38; push_cast at this; linarith
            · by_cases h36 : 2 ^ 36 ≤ v
              · simp only [h84, h49, h42, h38, h36, ↓reduceIte]
                have := hinv (2 ^ 36) (by decide) h36; push_cast at this; linarith
              · simp only [h84, h49, h42, h38, h36, ↓reduceIte]
                have := hinv 57196000000 (by decide) hv; push_cast at this; linarith
    have hcnt : ∀ T, (High18d T (v :: rest) : ℝ) =
        (High18d T rest : ℝ) + (if T ≤ v then 1 else 0) := by
      intro T; by_cases h : T ≤ v <;> simp [High18d, h]
    have hmap : ((v :: rest).map (fun (x : ℕ) => (1 : ℝ) / (x : ℝ))).sum =
        (1 : ℝ) / (v : ℝ) + (rest.map (fun (x : ℕ) => (1 : ℝ) / (x : ℝ))).sum := by simp
    have hlen : ((v :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
    rw [hmap, hlen, hcnt (2 ^ 36), hcnt (2 ^ 38), hcnt (2 ^ 42), hcnt (2 ^ 49), hcnt (2 ^ 84)]
    linarith

/-- **Pillar 1 Flagship — Tightened Reciprocal-Sum Ceiling for `m = 74` (`< 57,196,000,000`):**
Every nontrivial 74-circuit Collatz cycle has a valley strictly below **`57,196,000,000`**
(exact ceiling `57,195,728,682.65`, cutting `11,523,476,736` = `18.42%` off
`[6,174,023,680, 2^36)` before scanning begins!). -/
theorem seventy_four_low_valley_tight {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (nx : x ≠ 1) :
    ∃ v ∈ circuitValleys x cs, v < 57196000000 := by
  by_contra! all
  obtain ⟨len, hK, hS⟩ := seventy_four_exponents_pinned p ne size nx
  obtain ⟨-, -, -, c36, c38, c42, c49, c84⟩ := seventy_four_valley_profile p ne size nx
  have vl : (circuitValleys x cs).length = 74 := by rw [(p5% valley_len) x cs, len]
  have h36 : 69 ≤ High18d (2 ^ 36) (circuitValleys x cs) := by
    have := high18d_add_low (2 ^ 36) (circuitValleys x cs); omega
  have h38 : 68 ≤ High18d (2 ^ 38) (circuitValleys x cs) := by
    have := high18d_add_low (2 ^ 38) (circuitValleys x cs); omega
  have h42 : 67 ≤ High18d (2 ^ 42) (circuitValleys x cs) := by
    have := high18d_add_low (2 ^ 42) (circuitValleys x cs); omega
  have h49 : 66 ≤ High18d (2 ^ 49) (circuitValleys x cs) := by
    have := high18d_add_low (2 ^ 49) (circuitValleys x cs); omega
  have h84 : 62 ≤ High18d (2 ^ 84) (circuitValleys x cs) := by
    have := high18d_add_low (2 ^ 84) (circuitValleys x cs); omega
  have r36 : (69 : ℝ) ≤ High18d (2 ^ 36) (circuitValleys x cs) := by exact_mod_cast h36
  have r38 : (68 : ℝ) ≤ High18d (2 ^ 38) (circuitValleys x cs) := by exact_mod_cast h38
  have r42 : (67 : ℝ) ≤ High18d (2 ^ 42) (circuitValleys x cs) := by exact_mod_cast h42
  have r49 : (66 : ℝ) ≤ High18d (2 ^ 49) (circuitValleys x cs) := by exact_mod_cast h49
  have r84 : (62 : ℝ) ≤ High18d (2 ^ 84) (circuitValleys x cs) := by exact_mod_cast h84
  have mix := sixBands57B (circuitValleys x cs) all
  rw [vl] at mix
  have gapSum := (individual_reciprocal_gap p ne).trans_le mix
  obtain ⟨l, u, a, b⟩ := (p5% narrow_logs)
  rw [hS, hK] at gapSum
  norm_num only [logGap, Nat.reducePow, Nat.cast_ofNat] at gapSum r36 r38 r42 r49 r84
  linarith only [r36, r38, r42, r49, r84, gapSum, l, u, a, b]

/-- **Any surviving `74`-circuit cycle needs a valley below `2^36` (`68,719,476,736`).** -/
theorem seventy_four_low_valley {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (nx : x ≠ 1) :
    ∃ v ∈ circuitValleys x cs, v < 2 ^ 36 := by
  obtain ⟨v, hv, hlt⟩ := seventy_four_low_valley_tight p ne size nx
  exact ⟨v, hv, lt_trans hlt (by decide)⟩

/-- **Minimal Valley Window for `m = 74` (`[6,174,023,680, 57,196,000,000)` with Mod-12 Filter):** -/
theorem seventy_four_minimal_valley_window {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (size : cs.length ≤ 74) (nx : x ≠ 1) :
    ∃ n, n ∈ circuitValleys x cs ∧ (∀ v ∈ circuitValleys x cs, n ≤ v) ∧
      6174023680 ≤ n ∧ n < 57196000000 ∧ (n % 12 = 7 ∨ n % 12 = 11) := by
  have ex : ∃ v, v ∈ circuitValleys x cs := by
    cases cs with
    | nil => exact absurd rfl ne
    | cons _ _ => exact ⟨x, by simp [circuitValleys]⟩
  classical
  let n := Nat.find ex
  have mem : n ∈ circuitValleys x cs := Nat.find_spec ex
  have least : ∀ v ∈ circuitValleys x cs, n ≤ v := fun v hv => Nat.find_min' ex hv
  obtain ⟨floor, -⟩ := seventy_four_valley_profile p ne size nx
  obtain ⟨v, hv, vlt⟩ := seventy_four_low_valley_tight p ne size nx
  exact ⟨n, mem, least, floor n mem, lt_of_le_of_lt (least v hv) vlt,
    minimal_valley_mod_twelve p ne nx mem least⟩

/-- **`74` circuits from a `57,196,000,000` valley floor.** -/
theorem seventy_four_of_valley_floor_57196M
    (floor : ∀ {u : ℕ} {ds : List Circuit}, CircuitPath u ds u → ds ≠ [] → u ≠ 1 →
      ∀ v ∈ circuitValleys u ds, 57196000000 ≤ v)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 74) : x = 1 := by
  by_contra nx
  obtain ⟨v, hv, lt⟩ := seventy_four_low_valley_tight p ne size nx
  exact absurd (floor p ne nx v hv) (by omega)

/-- **`74` circuits from the single stubborn determinant `2^630138897 - 3^397573379`.** -/
theorem seventy_four_of_stubborn_cut
    (stub : ∀ w : List Circuit, ValidWord w → w.length = 74 → circuitOdds w = 397573379 →
      circuitSteps w = 630138897 →
      ¬ cutDen w ∣ Collatz.Wave11.ArchimedeanSignAndPadicBaker.circuitFallSum w)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (size : cs.length ≤ 74) : x = 1 := by
  by_contra nx
  obtain ⟨len, hK, hS⟩ := seventy_four_exponents_pinned p ne size nx
  have v : ValidWord cs := dpath_valid (Collatz.Wave12.RedTeam.dpath_one_iff.mpr p)
  exact stub cs v len hK hS
    ((circuit_cycle_iff_cut_dvd v ne (closed_path_sign p ne)).mp ⟨x, p⟩)

end Pillar1SeventyFour

/-! ## Section 2: Pillar 2 — Exact Exponential Chernoff Decay (`3n + 1` vs. `5n + 1` Separation) -/

section Pillar2ChernoffDecay

/-- Elementary exact 2-adic valuation `v_2(n)` on `ℕ` (`twoVal 0 = 0`). -/
def twoVal : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0

private theorem twoVal_zero : twoVal 0 = 0 := by unfold twoVal; rfl

private theorem twoVal_of_odd {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · set m := n / 2
      have hm_pos : 0 < m := by omega
      have hn_eq : n = 2 * m := by omega
      have htv : twoVal n = twoVal m + 1 := by rw [hn_eq]; exact twoVal_two_mul hm_pos
      have ⟨h1, h2⟩ := ih m (by omega) hm_pos
      have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
        rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
      refine ⟨?_, ?_⟩
      · rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq]
      · rwa [hdiv]
    · rw [twoVal_of_odd hodd, pow_zero, one_mul, Nat.div_one]
      exact ⟨rfl, hodd⟩

private theorem twoVal_unique {n a y : ℕ} (hy : y % 2 = 1) (heq : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simp [twoVal_of_odd hy]
    | succ k ih =>
      rw [pow_succ', mul_assoc, twoVal_two_mul (by positivity), ih]
  rw [← heq]
  exact ⟨hval a, Nat.mul_div_right y (by positivity)⟩

/-- Syracuse 2-adic valuation for odd-multiplier map `c n + 1`: `v_2(c x + 1)`. -/
def syrCVal (c x : ℕ) : ℕ := twoVal (c * x + 1)

/-- One Syracuse step for `c n + 1`: `(c x + 1) / 2^{v_2(c x + 1)}`. -/
def syrC (c x : ℕ) : ℕ := (c * x + 1) / 2 ^ syrCVal c x

/-- `K`-fold iteration of `syrC c`. -/
def syrCIter (c : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => syrCIter c k (syrC c x)

/-- Valuation vector `[v_2(c x_0 + 1), ..., v_2(c x_{K-1} + 1)]`. -/
def syrCValVec (c x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => syrCVal c x :: syrCValVec c (syrC c x) k

/-- Sum of the first `K` Syracuse 2-adic valuations for `c n + 1`. -/
def syrCValSum (c x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => syrCVal c x + syrCValSum c (syrC c x) k

/-- Standard `3n + 1` Syracuse valuation, step, iterate, vector, and valuation sum. -/
abbrev syrVal (x : ℕ) : ℕ := syrCVal 3 x
abbrev syr (x : ℕ) : ℕ := syrC 3 x
abbrev syrIter (k x : ℕ) : ℕ := syrCIter 3 k x
abbrev syrValVec (x k : ℕ) : List ℕ := syrCValVec 3 x k
abbrev syrValSum (x k : ℕ) : ℕ := syrCValSum 3 x k

/-- Control `5n + 1` Syracuse valuation, step, iterate, vector, and valuation sum. -/
abbrev syr5Val (x : ℕ) : ℕ := syrCVal 5 x
abbrev syr5 (x : ℕ) : ℕ := syrC 5 x
abbrev syr5Iter (k x : ℕ) : ℕ := syrCIter 5 k x
abbrev syr5ValVec (x k : ℕ) : List ℕ := syrCValVec 5 x k
abbrev syr5ValSum (x k : ℕ) : ℕ := syrCValSum 5 x k

/-- Count of odd residue classes `n = 2 j + 1 < 2^{M + 1}` (`j < 2^M`) with
`syrCValSum c n K ≤ M`. -/
def syrShortCount (c K M : ℕ) : ℕ :=
  ((Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) K ≤ M)).card

private theorem syrCValSum_eq_vec_sum (c x K : ℕ) :
    syrCValSum c x K = (syrCValVec c x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValSum, syrCValVec, ih]

private theorem syrCVal_pos {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    1 ≤ syrCVal c x := by
  have hev : (c * x + 1) % 2 = 0 := by
    have : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx]
    omega
  obtain ⟨m, hm⟩ : ∃ m, c * x + 1 = 2 * m := ⟨(c * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  unfold syrCVal
  rw [hm, twoVal_two_mul hm_pos]
  omega

private theorem syrC_spec {c x : ℕ} :
    2 ^ syrCVal c x * syrC c x = c * x + 1 ∧ (syrC c x) % 2 = 1 :=
  twoVal_spec (Nat.succ_pos (c * x))

private theorem syrCIter_odd {c x : ℕ} (hx : x % 2 = 1) : ∀ k, syrCIter c k x % 2 = 1
  | 0 => hx
  | k + 1 => syrCIter_odd syrC_spec.2 k

private theorem syrCValVec_length (c x K : ℕ) : (syrCValVec c x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrCValVec, ih]

private theorem syrCValVec_pos {c x : ℕ} (hc : c % 2 = 1) (hx : x % 2 = 1) (K : ℕ) :
    ∀ b ∈ syrCValVec c x K, 1 ≤ b := by
  induction K generalizing x with
  | zero => intro b hb; cases hb
  | succ k ih =>
    intro b hb
    simp only [syrCValVec, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact syrCVal_pos hc hx
    · exact ih syrC_spec.2 b hb'

private theorem syrCIter_add (c a b x : ℕ) :
    syrCIter c (a + b) x = syrCIter c b (syrCIter c a x) := by
  induction a generalizing x with
  | zero => simp [syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syrC c x)

private theorem syrIter_add (a b x : ℕ) :
    syrIter (a + b) x = syrIter b (syrIter a x) :=
  syrCIter_add 3 a b x

private theorem syrCValSum_add (c a b x : ℕ) :
    syrCValSum c x (a + b) = syrCValSum c x a + syrCValSum c (syrCIter c a x) b := by
  induction a generalizing x with
  | zero => simp [syrCValSum, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrCValSum, syrCIter, ih (syrC c x), Nat.add_assoc]

private theorem syrValSum_add (a b x : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrIter a x) b :=
  syrCValSum_add 3 a b x

private theorem add_mod_left_red (a b m : ℕ) : (a + b) % m = (a % m + b) % m := by
  rw [Nat.add_mod (a % m), Nat.mod_mod, ← Nat.add_mod]

/-- Elementary bijection `r ↦ (c * r) % 2^m` on `[0, 2^m)` for every odd `c`. -/
private theorem odd_mul_mod_pow2_unique {c : ℕ} (hc : c % 2 = 1) :
    ∀ m y : ℕ, y < 2 ^ m → ∃! r : ℕ, r < 2 ^ m ∧ (c * r) % 2 ^ m = y := by
  intro m
  induction m with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    exact ⟨0, ⟨by decide, by simp⟩, fun r ⟨hr, _⟩ => by simpa using hr⟩
  | succ m ih =>
    intro y hy
    have hm_pos : 0 < 2 ^ m := by positivity
    have hy0 : y % 2 ^ m < 2 ^ m := Nat.mod_lt y hm_pos
    obtain ⟨r0, ⟨hr0_lt, hr0_mod⟩, hr0_uniq⟩ := ih (y % 2 ^ m) hy0
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hmul_shift : (c * (r0 + 2 ^ m)) % 2 ^ (m + 1) = (c * r0 + 2 ^ m) % 2 ^ (m + 1) := by
      obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
      have h1 : c * (r0 + 2 ^ m) = c * r0 + 2 ^ m + 2 ^ (m + 1) * k := by
        rw [hpow, hk]; ring
      rw [h1, Nat.add_mul_mod_self_left]
    have hdiff_mod : (c * r0) % 2 ^ (m + 1) = y ∨ (c * (r0 + 2 ^ m)) % 2 ^ (m + 1) = y := by
      have hq1 : (c * r0) % 2 ^ (m + 1) % 2 ^ m = y % 2 ^ m := by
        rw [hpow, Nat.mod_mul_left_mod, hr0_mod]
      have hlt1 : (c * r0) % 2 ^ (m + 1) < 2 * 2 ^ m := by
        rw [← hpow]; exact Nat.mod_lt _ (by positivity)
      have hlt2 : y < 2 * 2 ^ m := by rwa [← hpow]
      have h1 := Nat.div_add_mod ((c * r0) % 2 ^ (m + 1)) (2 ^ m)
      have h2 := Nat.div_add_mod y (2 ^ m)
      have hd1 : (c * r0) % 2 ^ (m + 1) / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
      have hd2 : y / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
      by_cases heq : (c * r0) % 2 ^ (m + 1) = y
      · exact Or.inl heq
      · right
        rw [hmul_shift, add_mod_left_red]
        have hlt2_cases : ∀ t : ℕ, t < 2 → t = 0 ∨ t = 1 := by intro t ht; omega
        have hcases : (c * r0) % 2 ^ (m + 1) + 2 ^ m = y ∨
            (c * r0) % 2 ^ (m + 1) = y + 2 ^ m := by
          rcases hlt2_cases _ hd1 with q1 | q1 <;>
          rcases hlt2_cases _ hd2 with q2 | q2 <;>
          (rw [q1] at h1; rw [q2] at h2; simp at h1 h2; omega)
        rcases hcases with hsum | hsum
        · rw [hsum, Nat.mod_eq_of_lt hy]
        · rw [hsum, show y + 2 ^ m + 2 ^ m = y + 2 ^ (m + 1) * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    have huniq_step : ∀ r1 r2 : ℕ, r1 < 2 ^ (m + 1) → r2 < 2 ^ (m + 1) →
        (c * r1) % 2 ^ (m + 1) = y → (c * r2) % 2 ^ (m + 1) = y → r1 = r2 := by
      intro r1 r2 hr1 hr2 hm1 hm2
      have hmod1 : (c * (r1 % 2 ^ m)) % 2 ^ m = y % 2 ^ m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have := congrArg (· % 2 ^ m) hm1
        rwa [hpow, Nat.mod_mul_left_mod] at this
      have hmod2 : (c * (r2 % 2 ^ m)) % 2 ^ m = y % 2 ^ m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have := congrArg (· % 2 ^ m) hm2
        rwa [hpow, Nat.mod_mul_left_mod] at this
      have heq1 : r1 % 2 ^ m = r0 := hr0_uniq _ ⟨Nat.mod_lt _ hm_pos, hmod1⟩
      have heq2 : r2 % 2 ^ m = r0 := hr0_uniq _ ⟨Nat.mod_lt _ hm_pos, hmod2⟩
      have hd1 := Nat.div_add_mod r1 (2 ^ m)
      have hd2 := Nat.div_add_mod r2 (2 ^ m)
      have hq1 : r1 / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
      have hq2 : r2 / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
      have hlt2_cases : ∀ t : ℕ, t < 2 → t = 0 ∨ t = 1 := by intro t ht; omega
      have hcase1 : r1 = r0 ∨ r1 = r0 + 2 ^ m := by
        rcases hlt2_cases _ hq1 with q | q <;> (rw [q] at hd1; simp at hd1; omega)
      have hcase2 : r2 = r0 ∨ r2 = r0 + 2 ^ m := by
        rcases hlt2_cases _ hq2 with q | q <;> (rw [q] at hd2; simp at hd2; omega)
      have hne_mod : (c * r0) % 2 ^ (m + 1) ≠ (c * (r0 + 2 ^ m)) % 2 ^ (m + 1) := by
        rw [hmul_shift, add_mod_left_red]
        intro heq
        set z := (c * r0) % 2 ^ (m + 1)
        have hz : z < 2 ^ (m + 1) := Nat.mod_lt _ (by positivity)
        by_cases hlt : z + 2 ^ m < 2 ^ (m + 1)
        · rw [Nat.mod_eq_of_lt hlt] at heq; omega
        · have hsub : z + 2 ^ m = (z - 2 ^ m) + 2 ^ (m + 1) * 1 := by omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at heq
          omega
      rcases hcase1 with rfl | rfl <;> rcases hcase2 with rfl | rfl
      · rfl
      · exact absurd (hm1.trans hm2.symm) hne_mod
      · exact absurd (hm2.trans hm1.symm) hne_mod
      · rfl
    rcases hdiff_mod with h1 | h2
    · exact ⟨r0, ⟨by omega, h1⟩, fun r ⟨hr, hrm⟩ => huniq_step r r0 hr (by omega) hrm h1⟩
    · exact ⟨r0 + 2 ^ m, ⟨by omega, h2⟩, fun r ⟨hr, hrm⟩ => huniq_step r (r0 + 2 ^ m) hr (by omega) hrm h2⟩

private theorem odd_affine_mod_pow2_unique {c : ℕ} (hc : c % 2 = 1) (m y : ℕ) (hy : y < 2 ^ m) :
    ∃! r : ℕ, r < 2 ^ m ∧ (c * r + 1) % 2 ^ m = y := by
  have hm_pos : 0 < 2 ^ m := by positivity
  set y' := if y = 0 then 2 ^ m - 1 else y - 1
  have hy' : y' < 2 ^ m := by dsimp only [y']; split_ifs <;> omega
  obtain ⟨r, ⟨hr_lt, hr_mod⟩, hr_uniq⟩ := odd_mul_mod_pow2_unique hc m y' hy'
  have hiff : ∀ z : ℕ, (c * z + 1) % 2 ^ m = y ↔ (c * z) % 2 ^ m = y' := by
    intro z
    have hcz : (c * z) % 2 ^ m < 2 ^ m := Nat.mod_lt _ hm_pos
    rw [add_mod_left_red]
    constructor
    · intro h
      dsimp only [y']
      split_ifs with hy0
      · subst hy0
        have : (c * z) % 2 ^ m + 1 = 2 ^ m := by
          by_contra hne
          have hlt : (c * z) % 2 ^ m + 1 < 2 ^ m := by omega
          rw [Nat.mod_eq_of_lt hlt] at h; omega
        omega
      · have hlt : (c * z) % 2 ^ m + 1 < 2 ^ m := by
          by_contra hge
          have heq : (c * z) % 2 ^ m + 1 = 2 ^ m := by omega
          rw [heq, Nat.mod_self] at h; omega
        rw [Nat.mod_eq_of_lt hlt] at h; omega
    · intro h
      rw [h]
      dsimp only [y']
      split_ifs with hy0
      · subst hy0; rw [show 2 ^ m - 1 + 1 = 2 ^ m by omega, Nat.mod_self]
      · rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hy]
  refine ⟨r, ⟨hr_lt, (hiff r).mpr hr_mod⟩, fun z ⟨hz_lt, hz_mod⟩ => hr_uniq z ⟨hz_lt, (hiff z).mp hz_mod⟩⟩

/-- Unique residue class mod `2^{pat.sum + 1}` realizing a positive Syracuse valuation pattern. -/
private theorem syracuse_pattern_unique_residue {c : ℕ} (hc : c % 2 = 1) (pat : List ℕ)
    (hpos : ∀ a ∈ pat, 1 ≤ a) :
    ∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
      ∀ n : ℕ, n % 2 = 1 → (syrCValVec c n pat.length = pat ↔ n % 2 ^ (pat.sum + 1) = r) := by
  induction pat with
  | nil =>
    refine ⟨1, ⟨by decide, by decide, fun n hn => by simp [syrCValVec, hn]⟩, ?_⟩
    rintro r ⟨hr_lt, hr_odd, _⟩
    simp only [List.sum_nil, zero_add, pow_one] at hr_lt
    omega
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hrest : ∀ b ∈ rest, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    obtain ⟨r', ⟨hr'_lt, hr'_odd, hr'_iff⟩, _⟩ := ih hrest
    set S' := rest.sum
    set S := a + S'
    have hsum : (a :: rest).sum = S := rfl
    have htarget_lt : 2 ^ a * r' < 2 ^ (S + 1) := by
      rw [show S + 1 = a + (S' + 1) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hr'_lt (by positivity)
    obtain ⟨r, ⟨hr_lt, hr_mod⟩, hr_uniq⟩ := odd_affine_mod_pow2_unique hc (S + 1) (2 ^ a * r') htarget_lt
    have hr_odd : r % 2 = 1 := by
      have h2_dvd : 2 ∣ 2 ^ (S + 1) := ⟨2 ^ S, by rw [pow_succ']⟩
      have hmod2 : (c * r + 1) % 2 = (2 ^ a * r') % 2 := by
        have := congrArg (· % 2) hr_mod
        rwa [Nat.mod_mod_of_dvd _ h2_dvd] at this
      have hev : (2 ^ a * r') % 2 = 0 := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [hev] at hmod2
      have : (c * r) % 2 = 1 := by omega
      rw [Nat.mul_mod, hc] at this
      omega
    have hstep_iff : ∀ n : ℕ, n % 2 = 1 →
        (syrCValVec c n (a :: rest).length = a :: rest ↔ n % 2 ^ (S + 1) = r) := by
      intro n hn
      have hpow_split : 2 ^ (S + 1) = 2 ^ a * 2 ^ (S' + 1) := by
        rw [show S + 1 = a + (S' + 1) by omega, pow_add]
      have hvec : syrCValVec c n (a :: rest).length = a :: rest ↔
          syrCVal c n = a ∧ syrCValVec c (syrC c n) rest.length = rest := by
        simp [syrCValVec]
      rw [hvec, hr'_iff (syrC c n) syrC_spec.2]
      have hcong : (syrCVal c n = a ∧ syrC c n % 2 ^ (S' + 1) = r') ↔
          (c * n + 1) % 2 ^ (S + 1) = 2 ^ a * r' := by
        constructor
        · rintro ⟨hv, hm⟩
          have hspec := syrC_spec (c := c) (x := n)
          rw [hv] at hspec
          have hdiv := Nat.div_add_mod (syrC c n) (2 ^ (S' + 1))
          rw [hm] at hdiv
          have hcn : c * n + 1 = 2 ^ a * r' + 2 ^ (S + 1) * (syrC c n / 2 ^ (S' + 1)) := by
            calc c * n + 1 = 2 ^ a * syrC c n := hspec.1.symm
              _ = 2 ^ a * (2 ^ (S' + 1) * (syrC c n / 2 ^ (S' + 1)) + r') := by rw [hdiv]
              _ = 2 ^ a * r' + 2 ^ (S + 1) * (syrC c n / 2 ^ (S' + 1)) := by rw [hpow_split]; ring
          rw [hcn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htarget_lt]
        · intro hm
          have hdiv := Nat.div_add_mod (c * n + 1) (2 ^ (S + 1))
          rw [hm] at hdiv
          set q := (c * n + 1) / 2 ^ (S + 1)
          set y := 2 ^ (S' + 1) * q + r'
          have hy_odd : y % 2 = 1 := by
            dsimp only [y]
            have hev : (2 ^ (S' + 1) * q) % 2 = 0 := by
              rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
            omega
          have hfac : 2 ^ a * y = c * n + 1 := by
            dsimp only [y]; rw [← hdiv, hpow_split]; ring
          obtain ⟨hv, hdiv_y⟩ := twoVal_unique hy_odd hfac
          refine ⟨hv, ?_⟩
          change ((c * n + 1) / 2 ^ twoVal (c * n + 1)) % 2 ^ (S' + 1) = r'
          rw [hv, hdiv_y]
          dsimp only [y]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr'_lt]
      rw [hcong]
      constructor
      · intro hm
        have hmod_r : (c * (n % 2 ^ (S + 1)) + 1) % 2 ^ (S + 1) = 2 ^ a * r' := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; exact hm
        exact hr_uniq (n % 2 ^ (S + 1)) ⟨Nat.mod_lt _ (by positivity), hmod_r⟩
      · intro hnm
        calc (c * n + 1) % 2 ^ (S + 1)
            = ((c * n) % 2 ^ (S + 1) + 1 % 2 ^ (S + 1)) % 2 ^ (S + 1) := Nat.add_mod _ _ _
          _ = ((c % 2 ^ (S + 1) * (n % 2 ^ (S + 1))) % 2 ^ (S + 1) + 1 % 2 ^ (S + 1)) % 2 ^ (S + 1) := by
              rw [Nat.mul_mod]
          _ = ((c % 2 ^ (S + 1) * (r % 2 ^ (S + 1))) % 2 ^ (S + 1) + 1 % 2 ^ (S + 1)) % 2 ^ (S + 1) := by
              rw [hnm, Nat.mod_eq_of_lt hr_lt]
          _ = (c * r + 1) % 2 ^ (S + 1) := by rw [← Nat.mul_mod, ← Nat.add_mod]
          _ = 2 ^ a * r' := hr_mod
    refine ⟨r, ⟨hr_lt, hr_odd, hstep_iff⟩, ?_⟩
    rintro r2 ⟨hr2_lt, hr2_odd, hr2_iff⟩
    have h3 : syrCValVec c r2 (a :: rest).length = a :: rest :=
      (hr2_iff r2 hr2_odd).mpr (Nat.mod_eq_of_lt hr2_lt)
    have h4 : r2 % 2 ^ (S + 1) = r := (hstep_iff r2 hr2_odd).mp h3
    rw [hsum] at hr2_lt
    rwa [Nat.mod_eq_of_lt hr2_lt] at h4

/-- **Pillar 2.1 Flagship — Exact Syracuse Prefix Residue Count (`3n + 1` & `5n + 1`):**
For ANY odd multiplier `c` (`c % 2 = 1`, covering both `3n + 1` and `5n + 1`) and ANY positive
valuation pattern `pat = (a_1, ..., a_K)` (`∀ a ∈ pat, 1 ≤ a`) with `S = pat.sum`:
1. There is a UNIQUE odd residue `r < 2^{S + 1}` whose mod-`2^{S + 1}` class realizes `pat`.
2. Among the `2^S` odd integers in `[0, 2^{S + 1})`, EXACTLY **`1`** realizes `pat`.
3. For EVERY `M ≥ S`, among the `2^M` odd integers in `[0, 2^{M + 1})`, EXACTLY **`2^{M - S}`**
   realize `pat` (exact fraction `2^{-S}` of all odd classes mod `2^{M + 1}`)! -/
theorem syracuse_prefix_residue_count {c : ℕ} (hc : c % 2 = 1) (pat : List ℕ)
    (hpos : ∀ a ∈ pat, 1 ≤ a) :
    (∃! r : ℕ, r < 2 ^ (pat.sum + 1) ∧ r % 2 = 1 ∧
      ∀ n : ℕ, n % 2 = 1 → (syrCValVec c n pat.length = pat ↔ n % 2 ^ (pat.sum + 1) = r)) ∧
    ((Finset.range (2 ^ pat.sum)).filter
      (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card = 1 ∧
    (∀ M : ℕ, pat.sum ≤ M →
      ((Finset.range (2 ^ M)).filter
        (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card = 2 ^ (M - pat.sum)) := by
  have huniq := syracuse_pattern_unique_residue hc pat hpos
  obtain ⟨r, ⟨hr_lt, hr_odd, hr_iff⟩, _⟩ := huniq
  set S := pat.sum
  have hcard_gen : ∀ M : ℕ, S ≤ M →
      ((Finset.range (2 ^ M)).filter
        (fun j => syrCValVec c (2 * j + 1) pat.length = pat)).card = 2 ^ (M - S) := by
    intro M hSM
    set j0 := r / 2
    have hr_eq : r = 2 * j0 + 1 := by omega
    have hj0_lt : j0 < 2 ^ S := by
      rw [pow_succ'] at hr_lt; omega
    have hpow_S : 2 ^ (S + 1) = 2 * 2 ^ S := by rw [pow_succ']
    have hpow_M : 2 ^ M = 2 ^ S * 2 ^ (M - S) := by
      rw [← pow_add, Nat.add_sub_of_le hSM]
    have hfilt :
        (Finset.range (2 ^ M)).filter (fun j => syrCValVec c (2 * j + 1) pat.length = pat) =
        (Finset.range (2 ^ (M - S))).image (fun q => j0 + 2 ^ S * q) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj_lt, hvec⟩
        have hmod : (2 * j + 1) % 2 ^ (S + 1) = 2 * j0 + 1 := by
          rw [← hr_eq]; exact (hr_iff (2 * j + 1) (by omega)).mp hvec
        have hj_mod : j % 2 ^ S = j0 := by
          have h1 : (2 * j + 1) % (2 * 2 ^ S) = 2 * (j % 2 ^ S) + 1 := by
            have hd := Nat.div_add_mod j (2 ^ S)
            have hm := Nat.mod_lt j (by positivity : 0 < 2 ^ S)
            have : 2 * j + 1 = (2 * (j % 2 ^ S) + 1) + (2 * 2 ^ S) * (j / 2 ^ S) := by linarith
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hpow_S, h1] at hmod; omega
        refine ⟨j / 2 ^ S, ?_, ?_⟩
        · have : j < 2 ^ S * 2 ^ (M - S) := by rwa [← hpow_M]
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm]; exact this)
        · have hd := Nat.div_add_mod j (2 ^ S); omega
      · rintro ⟨q, hq_lt, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hpow_M]
          have : 2 ^ S * q + j0 < 2 ^ S * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
          have hle : 2 ^ S * (q + 1) ≤ 2 ^ S * 2 ^ (M - S) := Nat.mul_le_mul_left _ hq_lt
          omega
        · refine (hr_iff _ (by omega)).mpr ?_
          have h1 : 2 * (j0 + 2 ^ S * q) + 1 = r + 2 ^ (S + 1) * q := by
            rw [hr_eq, hpow_S]; ring
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    rw [hfilt, Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro q1 q2 heq
      dsimp only at heq
      have hposS : 0 < 2 ^ S := by positivity
      have : 2 ^ S * q1 = 2 ^ S * q2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hposS this
  refine ⟨syracuse_pattern_unique_residue hc pat hpos, ?_, hcard_gen⟩
  simpa using hcard_gen S le_rfl

/-- Single-step Syracuse counting recurrence:
`syrShortCount c (K + 1) M = ∑ a ∈ Finset.Icc 1 (M - K), syrShortCount c K (M - a)`. -/
private theorem syrShortCount_one {c M : ℕ} (hc : c % 2 = 1) (_hM : 1 ≤ M) :
    syrShortCount c 1 M = 2 ^ M - 1 := by
  unfold syrShortCount
  have h1 : (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) 1 ≤ M) =
      (Finset.range (2 ^ M)).filter (fun j => syrCVal c (2 * j + 1) ≤ M) := by
    ext j; simp [syrCValSum]
  rw [h1]
  have hpowM : 0 < 2 ^ M := by positivity
  -- Exactly one j < 2^M has `2^{M+1} ∣ c * (2*j + 1) + 1`, i.e., `(c * (2*j+1) + 1) % 2^{M+1} = 0`!
  obtain ⟨r, ⟨hr_lt, hr_mod⟩, hr_uniq⟩ :=
    odd_affine_mod_pow2_unique hc (M + 1) 0 (by positivity)
  have hr_odd : r % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, by rw [pow_succ']⟩
    have hm := congrArg (· % 2) hr_mod
    rw [Nat.mod_mod_of_dvd _ h2, Nat.zero_mod] at hm
    have : (c * r) % 2 = 1 := by omega
    rw [Nat.mul_mod, hc] at this; omega
  set jbad := r / 2
  have hjbad_lt : jbad < 2 ^ M := by rw [pow_succ'] at hr_lt; omega
  have hr_eq : 2 * jbad + 1 = r := by omega
  have hbad_iff : ∀ j < 2 ^ M, (¬ syrCVal c (2 * j + 1) ≤ M) ↔ j = jbad := by
    intro j hj
    have hlt2 : 2 * j + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
    constructor
    · intro hgt
      have hge : M + 1 ≤ syrCVal c (2 * j + 1) := by omega
      have hdvd : 2 ^ (M + 1) ∣ c * (2 * j + 1) + 1 := by
        have hspec := (syrC_spec (c := c) (x := 2 * j + 1)).1
        refine ⟨2 ^ (syrCVal c (2 * j + 1) - (M + 1)) * syrC c (2 * j + 1), ?_⟩
        rw [← hspec, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
      have hmod0 : (c * (2 * j + 1) + 1) % 2 ^ (M + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have heq := hr_uniq (2 * j + 1) ⟨hlt2, hmod0⟩
      omega
    · rintro rfl
      rw [hr_eq]
      have hdvd : 2 ^ (M + 1) ∣ c * r + 1 := Nat.dvd_of_mod_eq_zero hr_mod
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 0 < q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      have hval_ge : M + 1 ≤ syrCVal c r := by
        obtain ⟨h1, h2⟩ := twoVal_spec hq_pos
        have hfac : 2 ^ (M + 1 + twoVal q) * (q / 2 ^ twoVal q) = c * r + 1 := by
          rw [pow_add, mul_assoc, h1, ← hq]
        have hv := (twoVal_unique h2 hfac).1
        change M + 1 ≤ twoVal (c * r + 1)
        omega
      omega
  have herase :
      (Finset.range (2 ^ M)).filter (fun j => syrCVal c (2 * j + 1) ≤ M) =
      (Finset.range (2 ^ M)).erase jbad := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hj, hle⟩
      exact ⟨fun h => (hbad_iff j hj).mpr h hle, hj⟩
    · rintro ⟨hne, hj⟩
      refine ⟨hj, ?_⟩
      by_contra hgt
      exact hne ((hbad_iff j hj).mp hgt)
  rw [herase, Finset.card_erase_of_mem (Finset.mem_range.mpr hjbad_lt), Finset.card_range]

private theorem syrShortCount_succ {c K M : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K) (hKM : K + 1 ≤ M) :
    syrShortCount c (K + 1) M =
      ∑ a ∈ Finset.Icc 1 (M - K), syrShortCount c K (M - a) := by
  unfold syrShortCount
  -- Partition the filter by `a = syrCVal c (2 * j + 1)` in `Finset.Icc 1 (M - K)`!
  set Sset := (Finset.range (2 ^ M)).filter (fun j => syrCValSum c (2 * j + 1) (K + 1) ≤ M)
  have hmin_sum : ∀ x : ℕ, x % 2 = 1 → K ≤ syrCValSum c x K := by
    intro x hx
    clear hK hKM Sset
    induction K generalizing x with
    | zero => simp [syrCValSum]
    | succ k ih =>
      simp only [syrCValSum]
      have h1 := syrCVal_pos hc hx
      have h2 := ih (syrC c x) syrC_spec.2
      omega
  have hmaps : ∀ j ∈ Sset, syrCVal c (2 * j + 1) ∈ Finset.Icc 1 (M - K) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hsum⟩
    change syrCVal c (2 * j + 1) + syrCValSum c (syrC c (2 * j + 1)) K ≤ M at hsum
    have h1 : 1 ≤ syrCVal c (2 * j + 1) := syrCVal_pos hc (by omega)
    have h2 : K ≤ syrCValSum c (syrC c (2 * j + 1)) K := hmin_sum _ syrC_spec.2
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have ha_le : a ≤ M - K := (Finset.mem_Icc.mp ha).2
  set M' := M - a
  have hM_eq : a + M' = M := by omega
  have hbij : ∀ j' < 2 ^ M',
      ∃! j : ℕ, j < 2 ^ M ∧ syrCVal c (2 * j + 1) = a ∧
        (syrC c (2 * j + 1)) % 2 ^ (M' + 1) = 2 * j' + 1 := by
    intro j' hj'
    have ht_lt : 2 ^ a * (2 * j' + 1) < 2 ^ (M + 1) := by
      rw [show M + 1 = a + (M' + 1) by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by rw [pow_succ']; omega) (by positivity)
    obtain ⟨r, ⟨hr_lt, hr_mod⟩, hr_uniq⟩ := odd_affine_mod_pow2_unique hc (M + 1) (2 ^ a * (2 * j' + 1)) ht_lt
    have hr_odd : r % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, by rw [pow_succ']⟩
      have hm := congrArg (· % 2) hr_mod
      rw [Nat.mod_mod_of_dvd _ h2] at hm
      have hev : (2 ^ a * (2 * j' + 1)) % 2 = 0 := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [hev] at hm
      have : (c * r) % 2 = 1 := by omega
      rw [Nat.mul_mod, hc] at this; omega
    have hpow_split : 2 ^ (M + 1) = 2 ^ a * 2 ^ (M' + 1) := by
      rw [show M + 1 = a + (M' + 1) by omega, pow_add]
    have hiff : ∀ j < 2 ^ M,
        (syrCVal c (2 * j + 1) = a ∧ syrC c (2 * j + 1) % 2 ^ (M' + 1) = 2 * j' + 1) ↔
        2 * j + 1 = r := by
      intro j hj
      have hlt : 2 * j + 1 < 2 ^ (M + 1) := by rw [pow_succ']; omega
      constructor
      · rintro ⟨hv, hm⟩
        have hspec := syrC_spec (c := c) (x := 2 * j + 1)
        rw [hv] at hspec
        have hdiv := Nat.div_add_mod (syrC c (2 * j + 1)) (2 ^ (M' + 1))
        rw [hm] at hdiv
        have hcn : c * (2 * j + 1) + 1 =
            2 ^ a * (2 * j' + 1) + 2 ^ (M + 1) * (syrC c (2 * j + 1) / 2 ^ (M' + 1)) := by
          calc c * (2 * j + 1) + 1 = 2 ^ a * syrC c (2 * j + 1) := hspec.1.symm
            _ = 2 ^ a * (2 ^ (M' + 1) * (syrC c (2 * j + 1) / 2 ^ (M' + 1)) + (2 * j' + 1)) := by rw [hdiv]
            _ = 2 ^ a * (2 * j' + 1) + 2 ^ (M + 1) * (syrC c (2 * j + 1) / 2 ^ (M' + 1)) := by
                rw [hpow_split]; ring
        have hmod : (c * (2 * j + 1) + 1) % 2 ^ (M + 1) = 2 ^ a * (2 * j' + 1) := by
          rw [hcn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht_lt]
        exact hr_uniq (2 * j + 1) ⟨hlt, hmod⟩
      · intro heq
        rw [heq]
        have hdiv := Nat.div_add_mod (c * r + 1) (2 ^ (M + 1))
        rw [hr_mod] at hdiv
        set q := (c * r + 1) / 2 ^ (M + 1)
        set y := 2 ^ (M' + 1) * q + (2 * j' + 1)
        have hy_odd : y % 2 = 1 := by
          dsimp only [y]
          have : (2 ^ (M' + 1) * q) % 2 = 0 := by rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
          omega
        have hfac : 2 ^ a * y = c * r + 1 := by dsimp only [y]; rw [← hdiv, hpow_split]; ring
        obtain ⟨hv, hdiv_y⟩ := twoVal_unique hy_odd hfac
        refine ⟨hv, ?_⟩
        change ((c * r + 1) / 2 ^ twoVal (c * r + 1)) % 2 ^ (M' + 1) = 2 * j' + 1
        rw [hv, hdiv_y]
        dsimp only [y]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
    refine ⟨r / 2, ⟨by rw [pow_succ'] at hr_lt; omega, (hiff (r / 2) (by rw [pow_succ'] at hr_lt; omega)).mpr (by omega)⟩, ?_⟩
    rintro j ⟨hj_lt, h1, h2⟩
    have := (hiff j hj_lt).mp ⟨h1, h2⟩
    omega
  have hinv_sum : ∀ y1 y2 : ℕ, y1 % 2 = 1 → y2 % 2 = 1 →
      y1 % 2 ^ (M' + 1) = y2 % 2 ^ (M' + 1) →
      (syrCValSum c y1 K ≤ M' ↔ syrCValSum c y2 K ≤ M') := by
    have hdir : ∀ u v : ℕ, u % 2 = 1 → v % 2 = 1 →
        u % 2 ^ (M' + 1) = v % 2 ^ (M' + 1) →
        syrCValSum c u K ≤ M' → syrCValSum c v K ≤ M' := by
      intro u v hu hv hmod hle
      set pat := syrCValVec c u K
      have hlen : pat.length = K := syrCValVec_length c u K
      have hpos_pat : ∀ b ∈ pat, 1 ≤ b := syrCValVec_pos hc hu K
      have hsum_pat : pat.sum ≤ M' := by rwa [← syrCValSum_eq_vec_sum]
      obtain ⟨r, ⟨_, _, hr_iff⟩, _⟩ := syracuse_pattern_unique_residue hc pat hpos_pat
      have hdiv_pow : 2 ^ (pat.sum + 1) ∣ 2 ^ (M' + 1) :=
        Nat.pow_dvd_pow 2 (by omega)
      have hmod_small : u % 2 ^ (pat.sum + 1) = v % 2 ^ (pat.sum + 1) := by
        have := congrArg (· % 2 ^ (pat.sum + 1)) hmod
        rwa [Nat.mod_mod_of_dvd _ hdiv_pow, Nat.mod_mod_of_dvd _ hdiv_pow] at this
      have hu_r : u % 2 ^ (pat.sum + 1) = r := (hr_iff u hu).mp (by rw [hlen])
      have hv_pat : syrCValVec c v K = pat := by
        rw [← hlen]; exact (hr_iff v hv).mpr (hmod_small.symm.trans hu_r)
      rw [syrCValSum_eq_vec_sum, hv_pat]
      exact hsum_pat
    intro y1 y2 h1 h2 hm
    exact ⟨hdir y1 y2 h1 h2 hm, hdir y2 y1 h2 h1 hm.symm⟩
  refine Finset.card_bij (fun j _ => (syrC c (2 * j + 1) % 2 ^ (M' + 1)) / 2) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hval_a⟩
    rcases Finset.mem_filter.mp hjS with ⟨_, hsum_le⟩
    change syrCVal c (2 * j + 1) + syrCValSum c (syrC c (2 * j + 1)) K ≤ M at hsum_le
    simp only [Finset.mem_filter, Finset.mem_range]
    have hlt_mod : syrC c (2 * j + 1) % 2 ^ (M' + 1) < 2 ^ (M' + 1) := Nat.mod_lt _ (by positivity)
    have hodd_mod : (syrC c (2 * j + 1) % 2 ^ (M' + 1)) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (M' + 1) := ⟨2 ^ M', by rw [pow_succ']⟩
      rw [Nat.mod_mod_of_dvd _ h2]; exact syrC_spec.2
    refine ⟨by rw [pow_succ'] at hlt_mod; omega, ?_⟩
    have heq_odd : 2 * ((syrC c (2 * j + 1) % 2 ^ (M' + 1)) / 2) + 1 =
        syrC c (2 * j + 1) % 2 ^ (M' + 1) := by omega
    rw [heq_odd]
    have hmod_self : (syrC c (2 * j + 1) % 2 ^ (M' + 1)) % 2 ^ (M' + 1) =
        syrC c (2 * j + 1) % 2 ^ (M' + 1) := Nat.mod_mod _ _
    exact (hinv_sum _ _ syrC_spec.2 hodd_mod hmod_self.symm).mp (by omega)
  · intro j1 hj1 j2 hj2 heq
    rcases Finset.mem_filter.mp hj1 with ⟨hj1S, hj1a⟩
    rcases Finset.mem_filter.mp hj1S with ⟨hj1R, _⟩
    rcases Finset.mem_filter.mp hj2 with ⟨hj2S, hj2a⟩
    rcases Finset.mem_filter.mp hj2S with ⟨hj2R, _⟩
    have hodd1 : (syrC c (2 * j1 + 1) % 2 ^ (M' + 1)) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (M' + 1) := ⟨2 ^ M', by rw [pow_succ']⟩
      rw [Nat.mod_mod_of_dvd _ h2]; exact syrC_spec.2
    have hodd2 : (syrC c (2 * j2 + 1) % 2 ^ (M' + 1)) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (M' + 1) := ⟨2 ^ M', by rw [pow_succ']⟩
      rw [Nat.mod_mod_of_dvd _ h2]; exact syrC_spec.2
    set j' := (syrC c (2 * j1 + 1) % 2 ^ (M' + 1)) / 2
    have hj'_lt : j' < 2 ^ M' := by
      have : syrC c (2 * j1 + 1) % 2 ^ (M' + 1) < 2 ^ (M' + 1) := Nat.mod_lt _ (by positivity)
      rw [pow_succ'] at this; omega
    obtain ⟨j0, _, hj0_uniq⟩ := hbij j' hj'_lt
    have h1 := hj0_uniq j1 ⟨Finset.mem_range.mp hj1R, hj1a, by omega⟩
    have h2 := hj0_uniq j2 ⟨Finset.mem_range.mp hj2R, hj2a, by omega⟩
    exact h1.trans h2.symm
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_range] at hj'
    obtain ⟨j, ⟨hj_lt, hj_val, hj_mod⟩, _⟩ := hbij j' hj'.1
    refine ⟨j, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩, hj_val⟩
    change syrCVal c (2 * j + 1) + syrCValSum c (syrC c (2 * j + 1)) K ≤ M
    have hmod_eq : (2 * j' + 1) % 2 ^ (M' + 1) = syrC c (2 * j + 1) % 2 ^ (M' + 1) := by
      rw [hj_mod, Nat.mod_eq_of_lt (by rw [pow_succ']; omega)]
    have hle' : syrCValSum c (syrC c (2 * j + 1)) K ≤ M' :=
      (hinv_sum (2 * j' + 1) (syrC c (2 * j + 1)) (by omega) syrC_spec.2 hmod_eq).mp hj'.2
    omega

/-- Pure `ℕ` binomial tail identity matching `syrShortCount`:
`∑ j ∈ Icc K M, C(M, j)` satisfies the exact same recurrence as `syrShortCount`. -/
private theorem sum_choose_tail_eq_syrShortCount {c : ℕ} (hc : c % 2 = 1) :
    ∀ K M : ℕ, 1 ≤ K → K ≤ M →
      syrShortCount c K M = ∑ j ∈ Finset.Icc K M, Nat.choose M j := by
  intro K
  induction K with
  | zero => intro _ hK; omega
  | succ k ih =>
    intro M hk hKM
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [syrShortCount_one hc hKM]
      have htot := Nat.sum_range_choose M
      have hsplit : ∑ j ∈ Finset.range (M + 1), Nat.choose M j =
          Nat.choose M 0 + ∑ j ∈ Finset.Icc 1 M, Nat.choose M j := by
        rw [Finset.range_eq_Ico, show (0 : ℕ) = 0 from rfl]
        have hIcc : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := rfl
        rw [hIcc]
        have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (M + 1)) := by
          simp [Finset.mem_Ico]
        have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 (M + 1) = Finset.Ico 0 (M + 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      rw [Nat.choose_zero_right] at hsplit
      simp only [zero_add]
      omega
    · -- Inductive step `k + 1` with `k ≥ 1`:
      rw [syrShortCount_succ hc hk_pos hKM]
      have hrew : ∑ a ∈ Finset.Icc 1 (M - k), syrShortCount c k (M - a) =
          ∑ a ∈ Finset.Icc 1 (M - k), ∑ j ∈ Finset.Icc k (M - a), Nat.choose (M - a) j :=
        Finset.sum_congr rfl fun a ha =>
          ih (M - a) hk_pos (by have := Finset.mem_Icc.mp ha; omega)
      rw [hrew]
      -- Prove by induction on `d = M - (k + 1)` that `∑_{a=1}^{d+1} B(k, k+1+d-a) = B(k+1, k+1+d)`!
      have hrec : ∀ d : ℕ,
          ∑ a ∈ Finset.Icc 1 (d + 1), ∑ j ∈ Finset.Icc k (k + 1 + d - a), Nat.choose (k + 1 + d - a) j =
          ∑ j ∈ Finset.Icc (k + 1) (k + 1 + d), Nat.choose (k + 1 + d) j := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd =>
          set N := k + 1 + d
          have hIcc_split : Finset.Icc 1 (d + 2) = insert 1 (Finset.Icc 2 (d + 2)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_split, Finset.sum_insert (by simp)]
          have hshift :
              ∑ a ∈ Finset.Icc 2 (d + 2),
                ∑ j ∈ Finset.Icc k (k + 1 + (d + 1) - a), Nat.choose (k + 1 + (d + 1) - a) j =
              ∑ a ∈ Finset.Icc 1 (d + 1),
                ∑ j ∈ Finset.Icc k (k + 1 + d - a), Nat.choose (k + 1 + d - a) j := by
            refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
            · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
            · intro a1 ha1 a2 ha2 heq; simp only [Finset.mem_Icc] at ha1 ha2; omega
            · intro b hb; refine ⟨b + 1, ?_, by omega⟩
              simp only [Finset.mem_Icc] at hb ⊢; omega
            · intro a ha
              have h1 := Finset.mem_Icc.mp ha
              have heq : k + 1 + (d + 1) - a = k + 1 + d - (a - 1) := by omega
              rw [heq]
          rw [hshift, ihd, show k + 1 + (d + 1) - 1 = N by omega,
            show k + 1 + (d + 1) = N + 1 by omega]
          -- Now prove `B(k, N) + B(k + 1, N) = B(k + 1, N + 1)` by Pascal's rule!
          have hpascal :
              ∑ j ∈ Finset.Icc (k + 1) (N + 1), Nat.choose (N + 1) j =
              ∑ j ∈ Finset.Icc (k + 1) (N + 1), (Nat.choose N (j - 1) + Nat.choose N j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simpa [Nat.add_comm] using Nat.choose_succ_succ N j'
          rw [hpascal, Finset.sum_add_distrib]
          have hs1 : ∑ j ∈ Finset.Icc (k + 1) (N + 1), Nat.choose N (j - 1) =
              ∑ j ∈ Finset.Icc k N, Nat.choose N j := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
            · intro b hb; refine ⟨b + 1, ?_, by omega⟩
              simp only [Finset.mem_Icc] at hb ⊢; omega
            · intro j _; rfl
          have hs2 : ∑ j ∈ Finset.Icc (k + 1) (N + 1), Nat.choose N j =
              ∑ j ∈ Finset.Icc (k + 1) N, Nat.choose N j := by
            have hI : Finset.Icc (k + 1) (N + 1) = insert (N + 1) (Finset.Icc (k + 1) N) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega), zero_add]
          rw [hs1, hs2]
      have hd_eq : M = k + 1 + (M - (k + 1)) := by omega
      have hMk : M - k = (M - (k + 1)) + 1 := by omega
      have := hrec (M - (k + 1))
      rw [← hd_eq] at this
      rwa [hMk]

/-- Pure `ℕ` coin-flip / negative-binomial duality:
`∑_{S=K}^M C(S - 1, K - 1) * 2^{M - S} = ∑_{j=K}^M C(M, j)` for all `1 ≤ K ≤ M`. -/
private theorem neg_binom_eq_binom_tail {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∑ S ∈ Finset.Icc K M, Nat.choose (S - 1) (K - 1) * 2 ^ (M - S) =
      ∑ j ∈ Finset.Icc K M, Nat.choose M j := by
  have haux : ∀ d : ℕ,
      ∑ S ∈ Finset.Icc K (K + d), Nat.choose (S - 1) (K - 1) * 2 ^ (K + d - S) =
        ∑ j ∈ Finset.Icc K (K + d), Nat.choose (K + d) j := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      set N := K + d
      have hI : Finset.Icc K (N + 1) = insert (N + 1) (Finset.Icc K N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show K + (d + 1) = N + 1 by omega, hI, Finset.sum_insert (by simp),
        Nat.sub_self, pow_zero, mul_one, show N + 1 - 1 = N by omega]
      have hdouble :
          ∑ S ∈ Finset.Icc K N, Nat.choose (S - 1) (K - 1) * 2 ^ (N + 1 - S) =
          2 * ∑ S ∈ Finset.Icc K N, Nat.choose (S - 1) (K - 1) * 2 ^ (N - S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSN : S ≤ N := (Finset.mem_Icc.mp hS).2
        rw [show N + 1 - S = (N - S) + 1 by omega, pow_succ']; ring
      rw [hdouble, ih]
      -- Now prove `C(N, K - 1) + 2 * B(K, N) = B(K, N + 1)` by Pascal's rule!
      rw [← hI]
      have hpascal :
          ∑ j ∈ Finset.Icc K (N + 1), Nat.choose (N + 1) j =
          ∑ j ∈ Finset.Icc K (N + 1), (Nat.choose N (j - 1) + Nat.choose N j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simpa [Nat.add_comm] using Nat.choose_succ_succ N j'
      rw [hpascal, Finset.sum_add_distrib]
      have hs1 : ∑ j ∈ Finset.Icc K (N + 1), Nat.choose N (j - 1) =
          Nat.choose N (K - 1) + ∑ j ∈ Finset.Icc K N, Nat.choose N j := by
        have hI1 : Finset.Icc K (N + 1) = insert K (Finset.Icc (K + 1) (N + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
        · intro b hb; refine ⟨b + 1, ?_, by omega⟩
          simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro j _; rfl
      have hs2 : ∑ j ∈ Finset.Icc K (N + 1), Nat.choose N j =
          ∑ j ∈ Finset.Icc K N, Nat.choose N j := by
        rw [hI, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (by omega), zero_add]
      rw [hs1, hs2]; ring
  have hM : M = K + (M - K) := by omega
  simpa [← hM] using haux (M - K)

/-- **Pillar 2.2a — Exact Binomial Formula for Short Syracuse Prefixes (`3n + 1` & `5n + 1`):**
For ANY odd multiplier `c` (`c % 2 = 1`), ANY `K ≥ 1`, and ANY `M ≥ K`:
1. `syrShortCount c K M = ∑ j ∈ Icc K M, C(M, j)` (coin-flip tail),
2. `syrShortCount c K M = ∑ S ∈ Icc K M, C(S - 1, K - 1) * 2^{M - S}` (negative-binomial form),
3. `(syrShortCount c K M : ℝ) / 2^M = ∑ S ∈ Icc K M, C(S - 1, K - 1) / 2^S`! -/
theorem syracuse_short_sum_exact_binomial {c K M : ℕ} (hc : c % 2 = 1) (hK : 1 ≤ K) (hKM : K ≤ M) :
    syrShortCount c K M = ∑ j ∈ Finset.Icc K M, Nat.choose M j ∧
    syrShortCount c K M = ∑ S ∈ Finset.Icc K M, Nat.choose (S - 1) (K - 1) * 2 ^ (M - S) ∧
    (syrShortCount c K M : ℝ) / (2 : ℝ) ^ M =
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S := by
  have h1 := sum_choose_tail_eq_syrShortCount hc K M hK hKM
  have h2 := (neg_binom_eq_binom_tail hK hKM).trans h1.symm
  refine ⟨h1, h2.symm, ?_⟩
  rw [← h2, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSM : S ≤ M := (Finset.mem_Icc.mp hS).2
  push_cast
  have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ S * (2 : ℝ) ^ (M - S) := by
    rw [← pow_add, Nat.add_sub_of_le hSM]
  rw [hpow]
  have hpos : (2 : ℝ) ^ (M - S) ≠ 0 := by positivity
  field_simp [hpos]

/-- **Pillar 2.2b Flagship — Exact Algebraic Binomial Chernoff Bound (`≤ (19/20)^K`):**
Zero measure theory! Uses `add_pow` + `neg_binom_eq_binom_tail` at `t = 5/3` (`r = 3/4`) and
`4^44 ≤ 19^17 * 3^10`:
1. General parameter form: for ALL `K ≥ 1`, `M ≥ K`, and `t ≥ 1`:
   `∑_{S=K}^M C(S - 1, K - 1) / 2^S ≤ ((1 + t) / 2)^M / t^K`.
2. Sharp exponential decay for `θ = 15849625008 / 10^10` (in fact ANY `M` with
   `10^10 * M ≤ 15849625008 * K`, or even `17 * M ≤ 27 * K`):
   `∑_{S=K}^M C(S - 1, K - 1) / 2^S ≤ (19 / 20)^K`! -/
theorem syracuse_short_sum_chernoff_bound {K M : ℕ} (hK : 1 ≤ K) :
    (∀ t : ℝ, 1 ≤ t →
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ≤
        ((1 + t) / 2) ^ M / t ^ K) ∧
    (17 * M ≤ 27 * K →
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ≤
        (19 / 20 : ℝ) ^ K) ∧
    (10000000000 * M ≤ 15849625008 * K →
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ≤
        (19 / 20 : ℝ) ^ K) := by
  have hgen : ∀ t : ℝ, 1 ≤ t →
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ≤
        ((1 + t) / 2) ^ M / t ^ K := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := by linarith
    by_cases hKM : K ≤ M
    · have hid := (syracuse_short_sum_exact_binomial (c := 3) (by decide) hK hKM)
      rw [← hid.2.2, hid.1]
      have hmul :
          t ^ K * ((∑ j ∈ Finset.Icc K M, Nat.choose M j : ℕ) : ℝ) ≤ (1 + t) ^ M := by
        rw [Nat.cast_sum, Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.Icc K M, t ^ K * (Nat.choose M j : ℝ) ≤
            ∑ j ∈ Finset.Icc K M, t ^ j * (Nat.choose M j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : K ≤ j := (Finset.mem_Icc.mp hj).1
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hjK) (Nat.cast_nonneg _)
        have hsub : Finset.Icc K M ⊆ Finset.range (M + 1) := by
          intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
        have h2 : ∑ j ∈ Finset.Icc K M, t ^ j * (Nat.choose M j : ℝ) ≤
            ∑ j ∈ Finset.range (M + 1), t ^ j * (Nat.choose M j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hbin : (1 + t) ^ M = ∑ j ∈ Finset.range (M + 1), t ^ j * (Nat.choose M j : ℝ) := by
          rw [add_comm, add_pow]
          refine Finset.sum_congr rfl fun j _ => by simp
        linarith
      rw [div_pow, div_div, mul_comm ((2 : ℝ) ^ M) (t ^ K), ← div_div]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have htK_pos : (0 : ℝ) < t ^ K := by positivity
      rw [div_le_div_iff_of_pos_right h2pos, le_div_iff₀ htK_pos]
      linarith
    · have hempty : Finset.Icc K M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  have h17 : 17 * M ≤ 27 * K →
      ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S ≤
        (19 / 20 : ℝ) ^ K := by
    intro hM
    set sumR := ∑ S ∈ Finset.Icc K M, (Nat.choose (S - 1) (K - 1) : ℝ) / (2 : ℝ) ^ S
    have hsum_nn : 0 ≤ sumR := Finset.sum_nonneg fun _ _ => by positivity
    have h53 := hgen (5 / 3 : ℝ) (by norm_num)
    have hsimp : ((1 + (5 / 3 : ℝ)) / 2) ^ M / (5 / 3 : ℝ) ^ K =
        (4 / 3 : ℝ) ^ M * (3 / 5 : ℝ) ^ K := by
      rw [show (1 + (5 / 3 : ℝ)) / 2 = (4 / 3 : ℝ) by norm_num,
        div_eq_mul_inv, ← inv_pow, show (5 / 3 : ℝ)⁻¹ = (3 / 5 : ℝ) by norm_num]
    rw [hsimp] at h53
    have hpow17 : sumR ^ 17 ≤ ((19 / 20 : ℝ) ^ K) ^ 17 := by
      calc sumR ^ 17
          ≤ ((4 / 3 : ℝ) ^ M * (3 / 5 : ℝ) ^ K) ^ 17 := pow_le_pow_left₀ hsum_nn h53 17
        _ = (4 / 3 : ℝ) ^ (17 * M) * (3 / 5 : ℝ) ^ (17 * K) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm M 17, mul_comm K 17]
        _ ≤ (4 / 3 : ℝ) ^ (27 * K) * (3 / 5 : ℝ) ^ (17 * K) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) hM
        _ = ((4 / 3 : ℝ) ^ 27 * (3 / 5 : ℝ) ^ 17) ^ K := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ ((19 / 20 : ℝ) ^ 17) ^ K := by
            refine pow_le_pow_left₀ (by positivity) ?_ K
            norm_num
        _ = ((19 / 20 : ℝ) ^ K) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact le_of_pow_le_pow_left₀ (by decide : 17 ≠ 0) (by positivity) hpow17
  exact ⟨hgen, h17, fun h => h17 (by omega)⟩

/-- Elementary upper bound along `K` Syracuse steps staying `≥ X₀`:
`2^{syrValSum n K} * syrIter K n ≤ (3 + 1 / X₀)^K * n`. -/
private theorem syrIter_floor_growth_bound {X0 : ℕ} (hX0 : 1 ≤ X0) :
    ∀ K n : ℕ, (∀ i, i < K → X0 ≤ syrIter i n) →
      (2 : ℝ) ^ syrValSum n K * (syrIter K n : ℝ) ≤
        ((3 + (1 : ℝ) / (X0 : ℝ)) ^ K) * (n : ℝ) := by
  intro K
  induction K with
  | zero => intro n _; simp [syrValSum, syrCValSum, syrIter, syrCIter]
  | succ k ih =>
    intro n hfloor
    have hX0_pos : (0 : ℝ) < (X0 : ℝ) := by exact_mod_cast hX0
    have hn_ge : (X0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfloor 0 (by omega)
    have hstep1 : (2 : ℝ) ^ syrVal n * (syr n : ℝ) ≤ (3 + 1 / (X0 : ℝ)) * (n : ℝ) := by
      have hspec : (2 : ℝ) ^ syrVal n * (syr n : ℝ) = 3 * (n : ℝ) + 1 := by
        exact_mod_cast (syrC_spec (c := 3) (x := n)).1
      rw [hspec]
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (X0 : ℝ) := (one_le_div hX0_pos).mpr hn_ge
      have h2 : (3 + 1 / (X0 : ℝ)) * (n : ℝ) = 3 * (n : ℝ) + (n : ℝ) / (X0 : ℝ) := by ring
      linarith
    have htail := ih (syr n) (fun i hi => by
      have := hfloor (i + 1) (by omega)
      simpa [syrIter, syrCIter] using this)
    simp only [syrValSum, syrCValSum, syrIter, syrCIter, pow_add, pow_succ']
    calc (2 : ℝ) ^ syrVal n * (2 : ℝ) ^ syrValSum (syr n) k * (syrIter k (syr n) : ℝ)
        = (2 : ℝ) ^ syrVal n * ((2 : ℝ) ^ syrValSum (syr n) k * (syrIter k (syr n) : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ syrVal n * ((3 + 1 / (X0 : ℝ)) ^ k * (syr n : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (3 + 1 / (X0 : ℝ)) ^ k * ((2 : ℝ) ^ syrVal n * (syr n : ℝ)) := by ring
      _ ≤ (3 + 1 / (X0 : ℝ)) ^ k * ((3 + 1 / (X0 : ℝ)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (3 + 1 / (X0 : ℝ)) * (3 + 1 / (X0 : ℝ)) ^ k * (n : ℝ) := by ring

/-- Any non-decreasing `K`-step Syracuse prefix staying `≥ 6,174,023,680` satisfies
`10^10 * syrValSum n K < 15849625008 * K` (and hence `syrValSum n K ≤ ⌊θ K⌋`)! -/
private theorem syrValSum_le_theta_of_nondec {n K : ℕ} (hK : 1 ≤ K)
    (hfloor : ∀ i, i < K → 6174023680 ≤ syrIter i n)
    (hnondec : n ≤ syrIter K n) :
    10000000000 * syrValSum n K < 15849625008 * K := by
  have hbound := syrIter_floor_growth_bound (X0 := 6174023680) (by decide) K n hfloor
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 6174023680 ≤ n := hfloor 0 (by omega)
    exact_mod_cast (by omega : 0 < n)
  have hle_n : (2 : ℝ) ^ syrValSum n K * (n : ℝ) ≤
      (3 + 1 / (6174023680 : ℝ)) ^ K * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hnondec) (by positivity)).trans hbound
  have hpow : (2 : ℝ) ^ syrValSum n K ≤ (3 + 1 / (6174023680 : ℝ)) ^ K :=
    le_of_mul_le_mul_right hle_n hn_pos
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  -- Bound `log(3 + 1/6174023680) = log 3 + log(1 + 1/(3*6174023680)) < log 3 + 1/(3*6174023680)`
  have hlog3 : Real.log (3 + 1 / (6174023680 : ℝ)) < Real.log 3 + 1 / (3 * 6174023680 : ℝ) := by
    have hfac : 3 + 1 / (6174023680 : ℝ) = 3 * (1 + 1 / (3 * 6174023680 : ℝ)) := by ring
    rw [hfac, Real.log_mul (by norm_num) (by positivity)]
    have hlt := Real.log_lt_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 1 + 1 / (3 * 6174023680 : ℝ))
      (by norm_num : 1 + 1 / (3 * 6174023680 : ℝ) ≠ 1)
    linarith
  obtain ⟨hl2, _, _, hu3⟩ := (p5% narrow_logs)
  have hln2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hcoeff : (10000000000 : ℝ) * (Real.log 3 + 1 / (3 * 6174023680 : ℝ)) <
      (15849625008 : ℝ) * Real.log 2 := by
    norm_num at hl2 hu3 ⊢; linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1 : (10000000000 : ℝ) * (syrValSum n K : ℝ) * Real.log 2 <
      (15849625008 : ℝ) * (K : ℝ) * Real.log 2 := by
    have hlt1 : (K : ℝ) * Real.log (3 + 1 / (6174023680 : ℝ)) <
        (K : ℝ) * (Real.log 3 + 1 / (3 * 6174023680 : ℝ)) :=
      mul_lt_mul_of_pos_left hlog3 hKpos
    nlinarith
  have hR : (10000000000 : ℝ) * (syrValSum n K : ℝ) < (15849625008 : ℝ) * (K : ℝ) :=
    lt_of_mul_lt_mul_right h1 hln2_pos.le
  exact_mod_cast hR

/-- **Pillar 2.3 Flagship — Exact Exponential Decay of Non-Decreasing, Escaping & Cycle Prefixes:**
For EVERY `K ≥ 1`, letting `M := (15849625008 * K) / 10000000000` (modulus `2^{M + 1}`):
1. The exact fraction of odd residue classes mod `2^{M + 1}` satisfying `syrValSum n K ≤ M` is
   **`≤ (19 / 20)^K`**!
2. EVERY odd integer `n` whose first `K` Syracuse iterates stay `≥ 6,174,023,680` and satisfy
   `n ≤ syrIter K n` (covering every minimal element of a nontrivial Collatz cycle and every
   escaping orbit at non-decreasing prefixes!) obeys `syrValSum n K ≤ M`, AND its residue index
   `(n % 2^{M + 1}) / 2` lies inside that `≤ (19 / 20)^K`-density exceptional filter! -/
theorem escaping_and_cycle_prefix_exp_decay (K : ℕ) (hK : 1 ≤ K) :
    let M := (15849625008 * K) / 10000000000
    (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (19 / 20 : ℝ) ^ K ∧
    (∀ n : ℕ, n % 2 = 1 → (∀ i, i < K → 6174023680 ≤ syrIter i n) → n ≤ syrIter K n →
      syrValSum n K ≤ M ∧
      ((n % 2 ^ (M + 1)) / 2) ∈
        (Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M)) := by
  intro M
  have hKM : K ≤ M := by
    dsimp only [M]; omega
  have hM_ub : 10000000000 * M ≤ 15849625008 * K := by
    dsimp only [M]; omega
  have hdecay : (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (19 / 20 : ℝ) ^ K := by
    rw [(syracuse_short_sum_exact_binomial (c := 3) (by decide) hK hKM).2.2]
    exact (syracuse_short_sum_chernoff_bound hK).2.2 hM_ub
  refine ⟨hdecay, ?_⟩
  intro n hn hfloor hnondec
  have hlt := syrValSum_le_theta_of_nondec hK hfloor hnondec
  have hle : syrValSum n K ≤ M := by dsimp only [M]; omega
  refine ⟨hle, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  have hmod_lt : n % 2 ^ (M + 1) < 2 ^ (M + 1) := Nat.mod_lt n (by positivity)
  have hmod_odd : (n % 2 ^ (M + 1)) % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ (M + 1) := ⟨2 ^ M, by rw [pow_succ']⟩
    rwa [Nat.mod_mod_of_dvd _ h2]
  refine ⟨by rw [pow_succ'] at hmod_lt; omega, ?_⟩
  have hrep : 2 * ((n % 2 ^ (M + 1)) / 2) + 1 = n % 2 ^ (M + 1) := by omega
  rw [hrep]
  -- Residue invariance: `syrValVec n K` only depends on `n % 2^{S + 1}`, and `S ≤ M`!
  set pat := syrValVec n K
  have hlen : pat.length = K := syrCValVec_length 3 n K
  have hpos_pat : ∀ b ∈ pat, 1 ≤ b := syrCValVec_pos (by decide) hn K
  have hsum_pat : pat.sum ≤ M := by rwa [← syrCValSum_eq_vec_sum]
  obtain ⟨r, ⟨_, _, hr_iff⟩, _⟩ := syracuse_pattern_unique_residue (c := 3) (by decide) pat hpos_pat
  have hnr : n % 2 ^ (pat.sum + 1) = r := (hr_iff n hn).mp (by rw [hlen])
  have hdvd : 2 ^ (pat.sum + 1) ∣ 2 ^ (M + 1) := Nat.pow_dvd_pow 2 (by omega)
  have hmr : (n % 2 ^ (M + 1)) % 2 ^ (pat.sum + 1) = r := by
    rw [Nat.mod_mod_of_dvd _ hdvd, hnr]
  have hvec_m : syrValVec (n % 2 ^ (M + 1)) K = pat := by
    rw [← hlen]; exact (hr_iff _ hmod_odd).mpr hmr
  change syrCValSum 3 (n % 2 ^ (M + 1)) K ≤ M
  rw [syrCValSum_eq_vec_sum]
  change (syrValVec (n % 2 ^ (M + 1)) K).sum ≤ M
  rw [hvec_m]
  exact hsum_pat

/-- **Pillar 2.4 Flagship — Zero Upper Density of Non-Decreasing / Escaping / Cycle Residue Classes:**
For EVERY `ε > 0`, there exist `K ≥ 1` and modulus `2^{M + 1}` (`M = ⌊(15849625008/10^10) * K⌋`)
such that:
- the fraction of odd residue classes mod `2^{M + 1}` with `syrValSum n K ≤ M` is strictly `< ε`, AND
- EVERY odd integer `n` staying `≥ 6,174,023,680` that avoids dropping below `n` after `K` Syracuse
  steps (including all minimal elements of nontrivial cycles and all escaping orbits at
  non-decreasing `K`-prefixes) falls into that `< ε`-density residue set! -/
theorem escaping_set_zero_upper_density {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧
      let M := (15849625008 * K) / 10000000000
      (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M < ε ∧
      (∀ n : ℕ, n % 2 = 1 → (∀ i, i < K → 6174023680 ≤ syrIter i n) → n ≤ syrIter K n →
        ((n % 2 ^ (M + 1)) / 2) ∈
          (Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M)) := by
  -- Use elementary Bernoulli inequality `(20/19)^K = (1 + 1/19)^K ≥ 1 + K / 19`!
  obtain ⟨K0, hK0⟩ := exists_nat_gt (19 / ε)
  set K := K0 + 1
  have hK1 : 1 ≤ K := by omega
  have hbern : ∀ m : ℕ, (1 : ℝ) + (m : ℝ) / 19 ≤ (20 / 19 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have h1 : (20 / 19 : ℝ) = 1 + 1 / 19 := by norm_num
      have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      nlinarith
  have hpow_lt : (19 / 20 : ℝ) ^ K < ε := by
    have hK_gt : 19 / ε < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast (by omega : K0 ≤ K))
    have h1 : 1 / ε < (K : ℝ) / 19 := by
      have := (div_lt_iff₀ hε).mp hK_gt
      rw [div_lt_div_iff₀ hε (by norm_num : (0 : ℝ) < 19)]; linarith
    have h2 : 1 / ε < (20 / 19 : ℝ) ^ K := lt_of_lt_of_le (by linarith) (hbern K)
    have hinv : ((20 / 19 : ℝ) ^ K)⁻¹ = (19 / 20 : ℝ) ^ K := by
      rw [← inv_pow]; norm_num
    rw [← hinv]
    exact (inv_lt_comm₀ hε (by positivity)).mp (by simpa [one_div] using h2)
  obtain ⟨hdec, hmem⟩ := escaping_and_cycle_prefix_exp_decay K hK1
  exact ⟨K, hK1, lt_of_le_of_lt hdec hpow_lt, fun n hn hf hnd => (hmem n hn hf hnd).2⟩

/-- **Pillar 2.5 Flagship — Quantitative `0` vs. `≥ 1/2` Density Separation (`3n + 1` vs. `5n + 1`):**
1. For EVERY `K ≥ 1`, the exact fraction of odd residue classes mod `2^{2 K + 1}` whose first `K`
   Syracuse steps on `5n + 1` obey `syr5ValSum n K ≤ 2 * K` is
   **`1 / 2 + C(2 K, K) / 2^{2 K + 1} > 1 / 2`** (NEVER decays to `0`!).
2. For EVERY odd `n ≥ 1` with `syr5ValSum n K ≤ 2 * K`, `5n + 1` grows EXPONENTIALLY:
   `5 ^ K * n < 4 ^ K * syr5Iter K n` and hence **`n < syr5Iter K n` strictly**!
3. Direct quantitative contrast: for EVERY `ε > 0`, there exists `K ≥ 1` such that `3n + 1`'s
   non-decreasing/escaping prefix fraction is `< ε` (`≤ (19 / 20)^K`) while `5n + 1`'s
   exponentially-growing prefix fraction is strictly `> 1 / 2`! -/
theorem five_n_plus_one_no_chernoff_decay :
    (∀ K : ℕ, 1 ≤ K →
      (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) =
        (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ∧
      (1 / 2 : ℝ) < (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K)) ∧
    (∀ K n : ℕ, 1 ≤ K → 1 ≤ n → syr5ValSum n K ≤ 2 * K →
      5 ^ K * n < 4 ^ K * syr5Iter K n ∧ n < syr5Iter K n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧
      let M := (15849625008 * K) / 10000000000
      (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M < ε ∧
      (1 / 2 : ℝ) < (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K)) := by
  have h5_exact : ∀ K : ℕ, 1 ≤ K →
      (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) =
        (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) ∧
      (1 / 2 : ℝ) < (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) := by
    intro K hK
    have hbin := (syracuse_short_sum_exact_binomial (c := 5) (by decide) hK (by omega : K ≤ 2 * K)).1
    -- Prove `2 * ∑_{j=K}^{2K} C(2K, j) = 2^{2K} + C(2K, K)` via `Nat.choose_symm`!
    have hsym : ∑ j ∈ Finset.Icc 0 (K - 1), Nat.choose (2 * K) j =
        ∑ j ∈ Finset.Icc (K + 1) (2 * K), Nat.choose (2 * K) j := by
      refine Finset.sum_bij (fun j _ => 2 * K - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro b hb; refine ⟨2 * K - b, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hb ⊢; omega)
      · intro j hj
        have hle : j ≤ 2 * K := by have := (Finset.mem_Icc.mp hj).2; omega
        exact (Nat.choose_symm hle).symm
    have htot := Nat.sum_range_choose (2 * K)
    have hpart : ∑ j ∈ Finset.range (2 * K + 1), Nat.choose (2 * K) j =
        (∑ j ∈ Finset.Icc 0 (K - 1), Nat.choose (2 * K) j) +
        Nat.choose (2 * K) K +
        (∑ j ∈ Finset.Icc (K + 1) (2 * K), Nat.choose (2 * K) j) := by
      have h1 : Finset.range (2 * K + 1) =
          Finset.Icc 0 (K - 1) ∪ (insert K (Finset.Icc (K + 1) (2 * K))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert]; omega
      have hd1 : Disjoint (Finset.Icc 0 (K - 1)) (insert K (Finset.Icc (K + 1) (2 * K))) := by
        rw [Finset.disjoint_left]
        intro x hx; simp only [Finset.mem_Icc, Finset.mem_insert] at hx ⊢; omega
      rw [h1, Finset.sum_union hd1, Finset.sum_insert (by simp)]
      ring
    have htail_split : ∑ j ∈ Finset.Icc K (2 * K), Nat.choose (2 * K) j =
        Nat.choose (2 * K) K + ∑ j ∈ Finset.Icc (K + 1) (2 * K), Nat.choose (2 * K) j := by
      have hI : Finset.Icc K (2 * K) = insert K (Finset.Icc (K + 1) (2 * K)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
    have h2S : 2 * syrShortCount 5 K (2 * K) = 2 ^ (2 * K) + Nat.choose (2 * K) K := by
      rw [hbin]; omega
    have h2S_R : 2 * (syrShortCount 5 K (2 * K) : ℝ) =
        (2 : ℝ) ^ (2 * K) + (Nat.choose (2 * K) K : ℝ) := by exact_mod_cast h2S
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * K) := by positivity
    have heq : (syrShortCount 5 K (2 * K) : ℝ) / (2 : ℝ) ^ (2 * K) =
        (1 / 2 : ℝ) + (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) := by
      rw [pow_succ']
      field_simp [hpos2.ne']
      linarith
    have hch_pos : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : K ≤ 2 * K)
    refine ⟨heq, ?_⟩
    rw [heq]
    have : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) / (2 : ℝ) ^ (2 * K + 1) := by positivity
    linarith
  have h5_grow : ∀ K n : ℕ, 1 ≤ K → 1 ≤ n → syr5ValSum n K ≤ 2 * K →
      5 ^ K * n < 4 ^ K * syr5Iter K n ∧ n < syr5Iter K n := by
    have hstep_pow : ∀ K n : ℕ, 1 ≤ K → 1 ≤ n →
        5 ^ K * n < 2 ^ syr5ValSum n K * syr5Iter K n := by
      intro K
      induction K with
      | zero => intro _ hK _; omega
      | succ k ih =>
        intro n _ hn
        have h1 : 5 * n < 2 ^ syr5Val n * syr5 n := by
          have hs := (syrC_spec (c := 5) (x := n)).1
          change 2 ^ syr5Val n * syr5 n = 5 * n + 1 at hs
          omega
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa [syr5ValSum, syrCValSum, syr5Iter, syrCIter] using h1
        · have hy_pos : 1 ≤ syr5 n := by
            have hodd5 : syr5 n % 2 = 1 := (syrC_spec (c := 5) (x := n)).2
            omega
          have htail := ih (syr5 n) hk_pos hy_pos
          change 5 ^ (k + 1) * n <
            2 ^ (syr5Val n + syr5ValSum (syr5 n) k) * syr5Iter k (syr5 n)
          rw [pow_add 2, pow_succ' 5 k]
          have hmul1 : 5 ^ k * (5 * n) < 5 ^ k * (2 ^ syr5Val n * syr5 n) :=
            Nat.mul_lt_mul_of_pos_left h1 (by positivity)
          have hmul2 : 2 ^ syr5Val n * (5 ^ k * syr5 n) <
              2 ^ syr5Val n * (2 ^ syr5ValSum (syr5 n) k * syr5Iter k (syr5 n)) :=
            Nat.mul_lt_mul_of_pos_left htail (by positivity)
          calc 5 * 5 ^ k * n = 5 ^ k * (5 * n) := by ring
            _ < 5 ^ k * (2 ^ syr5Val n * syr5 n) := hmul1
            _ = 2 ^ syr5Val n * (5 ^ k * syr5 n) := by ring
            _ < 2 ^ syr5Val n * (2 ^ syr5ValSum (syr5 n) k * syr5Iter k (syr5 n)) := hmul2
            _ = 2 ^ syr5Val n * 2 ^ syr5ValSum (syr5 n) k * syr5Iter k (syr5 n) := by ring
    intro K n hK hn hsum
    have hlt := hstep_pow K n hK hn
    have h2le4 : 2 ^ syr5ValSum n K ≤ 4 ^ K := by
      have h1 : 2 ^ syr5ValSum n K ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) hsum
      have h2 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
      omega
    have hmul : 2 ^ syr5ValSum n K * syr5Iter K n ≤ 4 ^ K * syr5Iter K n :=
      Nat.mul_le_mul_right _ h2le4
    have h54 : 4 ^ K < 5 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4n : 4 ^ K * n < 5 ^ K * n := Nat.mul_lt_mul_of_pos_right h54 (by omega)
    have hlt_n : 4 ^ K * n < 4 ^ K * syr5Iter K n := lt_trans h4n (lt_of_lt_of_le hlt hmul)
    exact ⟨lt_of_lt_of_le hlt hmul, Nat.lt_of_mul_lt_mul_left hlt_n⟩
  refine ⟨h5_exact, h5_grow, ?_⟩
  intro ε hε
  obtain ⟨K, hK, hlt3, _⟩ := escaping_set_zero_upper_density hε
  exact ⟨K, hK, hlt3, (h5_exact K hK).2⟩

end Pillar2ChernoffDecay

/-! ## Section 3: Pillar 3 — Exact 2-Adic Valuation Density & Mod-4 Laws on Escaping Orbits & Cycles -/

section Pillar3ValuationDensity

/-- Count of indices `i < K` with `syrIter i x % 4 = 3` (equivalently `v_2(3 x_i + 1) = 1`). -/
def countMod4Three (x K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun i => syrIter i x % 4 = 3)).card

/-- Count of indices `i < K` with `syrIter i x % 4 = 1` (equivalently `v_2(3 x_i + 1) ≥ 2`). -/
def countMod4One (x K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun i => syrIter i x % 4 = 1)).card

/-- Count of indices `i < K` with `syrVal (syrIter i x) = 1`. -/
def countValOne (x K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun i => syrVal (syrIter i x) = 1)).card

/-- Count of indices `i < K` with `2 ≤ syrVal (syrIter i x)`. -/
def countValGeTwo (x K : ℕ) : ℕ :=
  ((Finset.range K).filter (fun i => 2 ≤ syrVal (syrIter i x))).card

private theorem iter_add_18d (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add]; exact ih (Collatz.step n)

private theorem iter_halve_18d (a y : ℕ) :
    Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    have hstep : Collatz.step (2 ^ (a + 1) * y) = 2 ^ a * y := by
      unfold Collatz.step
      have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    show Collatz.iter a (Collatz.step (2 ^ (a + 1) * y)) = y
    rw [hstep]
    exact ih

/-- **Pillar 3.1 — Elementary 2-Adic Valuation & Mod-4 Equivalence Anchored to `Collatz.iter`:**
For every odd integer `x` (`x % 2 = 1`):
- `1 ≤ syrVal x`, `2 ^ syrVal x * syr x = 3 * x + 1`, `syr x % 2 = 1`,
- `syrVal x = 1 ↔ x % 4 = 3` and `2 ≤ syrVal x ↔ x % 4 = 1`, AND
- `syr x = Collatz.iter (syrVal x + 1) x`! -/
theorem syracuse_val_mod_four_iff {x : ℕ} (hx : x % 2 = 1) :
    1 ≤ syrVal x ∧
    2 ^ syrVal x * syr x = 3 * x + 1 ∧
    syr x % 2 = 1 ∧
    (syrVal x = 1 ↔ x % 4 = 3) ∧
    (2 ≤ syrVal x ↔ x % 4 = 1) ∧
    syr x = Collatz.iter (syrVal x + 1) x := by
  have hv_pos : 1 ≤ syrVal x := syrCVal_pos (by decide) hx
  have hspec := syrC_spec (c := 3) (x := x)
  have h1_iff : syrVal x = 1 ↔ x % 4 = 3 := by
    constructor
    · intro hv1
      have h2y : 2 * syr x = 3 * x + 1 := by simpa [hv1] using hspec.1
      have hyodd : syr x % 2 = 1 := hspec.2
      omega
    · intro h3
      have hodd_half : ((3 * x + 1) / 2) % 2 = 1 := by omega
      have hfac : 2 ^ 1 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      exact (twoVal_unique hodd_half hfac).1
  have h2_iff : 2 ≤ syrVal x ↔ x % 4 = 1 := by
    constructor
    · intro h2
      have hne3 : x % 4 ≠ 3 := fun h3 => by have := h1_iff.mpr h3; omega
      omega
    · intro h1
      have hne1 : syrVal x ≠ 1 := fun hv => by have := h1_iff.mp hv; omega
      omega
  have hiter : syr x = Collatz.iter (syrVal x + 1) x := by
    rw [show syrVal x + 1 = 1 + syrVal x by omega, iter_add_18d]
    have hstep1 : Collatz.iter 1 x = 3 * x + 1 := by
      simp only [Collatz.iter, Collatz.step]
      have hne : x % 2 ≠ 0 := by omega
      simp [hne]
    rw [hstep1, ← hspec.1, iter_halve_18d]
  exact ⟨hv_pos, hspec.1, hspec.2, h1_iff, h2_iff, hiter⟩

private theorem syrIter_is_collatz_iter {x : ℕ} (hx : x % 2 = 1) :
    ∀ i : ℕ, ∃ t : ℕ, syrIter i x = Collatz.iter t x := by
  intro i
  induction i generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    have h1 := (syracuse_val_mod_four_iff hx).2.2.2.2.2
    obtain ⟨t, ht⟩ := ih syrC_spec.2
    refine ⟨syrVal x + 1 + t, ?_⟩
    rw [iter_add_18d, ← h1]
    exact ht

private theorem syrValSum_eq_finset_sum (x K : ℕ) :
    syrValSum x K = ∑ i ∈ Finset.range K, syrVal (syrIter i x) := by
  induction K generalizing x with
  | zero => simp [syrValSum, syrCValSum]
  | succ k ih =>
    simp only [syrValSum, syrCValSum, ih (syr x), Finset.sum_range_succ']
    simp [syrIter, syrCIter, Nat.add_comm]

private theorem count_range_add (P : ℕ → Prop) [DecidablePred P] (x a b : ℕ) :
    ((Finset.range (a + b)).filter (fun i => P (syrIter i x))).card =
      ((Finset.range a).filter (fun i => P (syrIter i x))).card +
      ((Finset.range b).filter (fun i => P (syrIter i (syrIter a x)))).card := by
  have hunion : (Finset.range (a + b)).filter (fun i => P (syrIter i x)) =
      ((Finset.range a).filter (fun i => P (syrIter i x))) ∪
      (((Finset.range b).filter (fun i => P (syrIter i (syrIter a x)))).image (fun j => a + j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hi, hp⟩
      by_cases hlt : i < a
      · exact Or.inl ⟨hlt, hp⟩
      · right
        refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
        have heq : a + (i - a) = i := by omega
        rwa [← syrIter_add, heq]
    · rintro (⟨hlt, hp⟩ | ⟨j, ⟨hj, hp⟩, rfl⟩)
      · exact ⟨by omega, hp⟩
      · refine ⟨by omega, ?_⟩
        rwa [syrIter_add]
  have hdisj : Disjoint
      ((Finset.range a).filter (fun i => P (syrIter i x)))
      (((Finset.range b).filter (fun i => P (syrIter i (syrIter a x)))).image (fun j => a + j)) := by
    rw [Finset.disjoint_left]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi ⊢
    rintro ⟨j, _, rfl⟩; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega)]

/-- Single-circuit Syracuse exact valuation & mod-4 identities. -/
private theorem single_circuit_syracuse_identities {x y : ℕ} {c : Circuit} (hf : c.Fits x y) :
    x % 2 = 1 ∧
    syrIter c.rise x = y ∧
    syrValSum x c.rise = c.rise + c.fall ∧
    countMod4Three x c.rise = c.rise - 1 ∧
    countMod4One x c.rise = 1 := by
  obtain ⟨a, hk, hl, hxeq, hyeq, hyodd⟩ := hf
  have ha_odd : a % 2 = 1 := by
    have h2ly : (2 ^ c.fall * y) % 2 = 0 := by
      obtain ⟨l', hl'⟩ : ∃ l', c.fall = l' + 1 := ⟨c.fall - 1, by omega⟩
      rw [hl', pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have h3a : (3 ^ c.rise * a) % 2 = 1 := by omega
    have h3odd : (3 ^ c.rise) % 2 = 1 := by
      induction c.rise with
      | zero => rfl
      | succ k ih => rw [pow_succ', Nat.mul_mod, ih]
    rw [Nat.mul_mod, h3odd] at h3a; omega
  have ha_pos : 1 ≤ a := by omega
  have hx_odd : x % 2 = 1 := by
    obtain ⟨k', hk'⟩ : ∃ k', c.rise = k' + 1 := ⟨c.rise - 1, by omega⟩
    rw [hk', pow_succ', mul_assoc] at hxeq
    have : (2 * (2 ^ k' * a)) % 2 = 0 := Nat.mul_mod_right 2 _
    omega
  -- Explicit formula for `syrIter i x` for `0 ≤ i < c.rise`!
  have htrace : ∀ i : ℕ, i < c.rise →
      syrIter i x = 2 ^ (c.rise - i) * 3 ^ i * a - 1 := by
    intro i
    induction i with
    | zero => intro _; simp [syrIter, syrCIter]; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hge1 : 1 ≤ 2 ^ (c.rise - i) * 3 ^ i * a := by
        have : 0 < 2 ^ (c.rise - i) * 3 ^ i * a := by positivity
        omega
      have hsplit : c.rise - i = (c.rise - (i + 1)) + 1 := by omega
      have hge2 : 1 ≤ c.rise - (i + 1) := by omega
      have hnext_pos : 1 ≤ 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by
        have : 0 < 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a := by positivity
        omega
      have hnext_odd : (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1) % 2 = 1 := by
        obtain ⟨d, hd⟩ : ∃ d, c.rise - (i + 1) = d + 1 := ⟨c.rise - (i + 1) - 1, by omega⟩
        have hev : (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a) % 2 = 0 := by
          rw [hd, pow_succ', mul_assoc, mul_assoc]; exact Nat.mul_mod_right 2 _
        omega
      have hfac : 2 ^ 1 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1) =
          3 * syrIter i x + 1 := by
        rw [hprev]
        have halg : 2 * (2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a) =
            3 * (2 ^ (c.rise - i) * 3 ^ i * a) := by
          rw [hsplit, pow_succ', pow_succ']; ring
        omega
      obtain ⟨hv1, hdiv⟩ := twoVal_unique hnext_odd hfac
      have hstep : syr (syrIter i x) = 2 ^ (c.rise - (i + 1)) * 3 ^ (i + 1) * a - 1 := by
        unfold syr syrC syrCVal; rw [hv1]; exact hdiv
      rw [syrIter_add, syrIter, syrCIter, syrCIter]
      exact hstep
  -- Last odd step `i = c.rise - 1`: `syrIter (c.rise - 1) x = 2 * 3^(c.rise - 1) * a - 1`
  have hlast_eq : syrIter (c.rise - 1) x = 2 * 3 ^ (c.rise - 1) * a - 1 := by
    have := htrace (c.rise - 1) (by omega)
    rwa [show c.rise - (c.rise - 1) = 1 by omega, pow_one] at this
  have hlast_3 : 3 * syrIter (c.rise - 1) x + 1 = 2 ^ (c.fall + 1) * y := by
    have hge : 1 ≤ 2 * 3 ^ (c.rise - 1) * a := by
      have : 0 < 2 * 3 ^ (c.rise - 1) * a := by positivity
      omega
    have h3 : 3 * (2 * 3 ^ (c.rise - 1) * a) = 2 * (3 ^ c.rise * a) := by
      have : c.rise = (c.rise - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
      ring
    have h2 : 2 ^ (c.fall + 1) * y = 2 * (2 ^ c.fall * y) := by rw [pow_succ']; ring
    rw [hlast_eq]; omega
  obtain ⟨hv_last, hdiv_last⟩ := twoVal_unique hyodd hlast_3.symm
  have hsyr_last : syr (syrIter (c.rise - 1) x) = y := by
    unfold syr syrC syrCVal; rw [hv_last]; exact hdiv_last
  have hsyr_end : syrIter c.rise x = y := by
    rw [show c.rise = (c.rise - 1) + 1 by omega, syrIter_add, syrIter, syrCIter, syrCIter]
    exact hsyr_last
  -- Mod-4 residue for every `i < c.rise`:
  have hmod4_lt : ∀ i, i < c.rise - 1 → syrIter i x % 4 = 3 ∧ syrVal (syrIter i x) = 1 := by
    intro i hi
    have hti := htrace i (by omega)
    have hge2 : 2 ≤ c.rise - i := by omega
    obtain ⟨d, hd⟩ : ∃ d, c.rise - i = d + 2 := ⟨c.rise - i - 2, by omega⟩
    have h4 : (2 ^ (c.rise - i) * 3 ^ i * a) % 4 = 0 := by
      have : 2 ^ (c.rise - i) * 3 ^ i * a = 4 * (2 ^ d * 3 ^ i * a) := by
        rw [hd, pow_add]; ring
      rw [this]; exact Nat.mul_mod_right 4 _
    have hge1 : 1 ≤ 2 ^ (c.rise - i) * 3 ^ i * a := by
      have : 0 < 2 ^ (c.rise - i) * 3 ^ i * a := by positivity
      omega
    have hm3 : syrIter i x % 4 = 3 := by rw [hti]; omega
    have hodd_i : syrIter i x % 2 = 1 := by omega
    exact ⟨hm3, (syracuse_val_mod_four_iff hodd_i).2.2.2.1.mpr hm3⟩
  have hmod4_last : syrIter (c.rise - 1) x % 4 = 1 := by
    have hodd_last : syrIter (c.rise - 1) x % 2 = 1 := syrCIter_odd hx_odd (c.rise - 1)
    exact (syracuse_val_mod_four_iff hodd_last).2.2.2.2.1.mp (by change 2 ≤ twoVal (3 * syrIter (c.rise - 1) x + 1); omega)
  -- Sum of valuations `syrValSum x c.rise = (c.rise - 1) * 1 + (c.fall + 1) = c.rise + c.fall`!
  have hsum_val : syrValSum x c.rise = c.rise + c.fall := by
    rw [syrValSum_eq_finset_sum, show c.rise = (c.rise - 1) + 1 by omega, Finset.sum_range_succ]
    have hpref : ∑ i ∈ Finset.range (c.rise - 1), syrVal (syrIter i x) = c.rise - 1 := by
      have heq : ∑ i ∈ Finset.range (c.rise - 1), syrVal (syrIter i x) =
          ∑ _i ∈ Finset.range (c.rise - 1), 1 :=
        Finset.sum_congr rfl fun i hi => (hmod4_lt i (Finset.mem_range.mp hi)).2
      rw [heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hpref]
    change (c.rise - 1) + twoVal (3 * syrIter (c.rise - 1) x + 1) = (c.rise - 1) + 1 + c.fall
    rw [hv_last]; omega
  -- Exact mod-4 counts:
  have hcnt3 : countMod4Three x c.rise = c.rise - 1 := by
    unfold countMod4Three
    have hfilt : (Finset.range c.rise).filter (fun i => syrIter i x % 4 = 3) =
        Finset.range (c.rise - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hm⟩
        by_contra hge
        have heq : i = c.rise - 1 := by omega
        rw [heq] at hm; omega
      · intro hi
        exact ⟨by omega, (hmod4_lt i hi).1⟩
    rw [hfilt, Finset.card_range]
  have hcnt1 : countMod4One x c.rise = 1 := by
    unfold countMod4One
    have hfilt : (Finset.range c.rise).filter (fun i => syrIter i x % 4 = 1) = {c.rise - 1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hm⟩
        by_contra hne
        have := (hmod4_lt i (by omega)).1
        omega
      · rintro rfl
        exact ⟨by omega, hmod4_last⟩
    rw [hfilt, Finset.card_singleton]
  exact ⟨hx_odd, hsyr_end, hsum_val, hcnt3, hcnt1⟩

/-- **Pillar 3.2 Flagship — Exact Syracuse 2-Adic Valuation & Mod-4 Identities on Any `CircuitPath`:**
Along ANY `CircuitPath x w y` with `K = circuitOdds w`, `S = circuitSteps w`, and `m = w.length`:
1. `syrIter K x = y`,
2. `syrValSum x K = S` (equivalently `∑ i ∈ Finset.range K, syrVal (syrIter i x) = S`),
3. `countMod4Three x K = K - m` AND `countValOne x K = K - m`,
4. `countMod4One x K = m` AND `countValGeTwo x K = m`,
5. `countMod4Three x K + countMod4One x K = K`, AND
6. When `w ≠ []`, EVERY odd iterate `syrIter i x` (`i ≤ K`) is an actual frozen `Collatz.iter t x`! -/
theorem syracuse_odd_step_valuation_identities {x y : ℕ} {w : List Circuit}
    (p : CircuitPath x w y) :
    syrIter (circuitOdds w) x = y ∧
    syrValSum x (circuitOdds w) = circuitSteps w ∧
    (∑ i ∈ Finset.range (circuitOdds w), syrVal (syrIter i x)) = circuitSteps w ∧
    countMod4Three x (circuitOdds w) = circuitOdds w - w.length ∧
    countMod4One x (circuitOdds w) = w.length ∧
    countValOne x (circuitOdds w) = circuitOdds w - w.length ∧
    countValGeTwo x (circuitOdds w) = w.length ∧
    countMod4Three x (circuitOdds w) + countMod4One x (circuitOdds w) = circuitOdds w ∧
    (w ≠ [] → ∀ i, i ≤ circuitOdds w → ∃ t : ℕ, syrIter i x = Collatz.iter t x) := by
  have hcore : ∀ {u v : ℕ} {ds : List Circuit}, CircuitPath u ds v →
      syrIter (circuitOdds ds) u = v ∧
      syrValSum u (circuitOdds ds) = circuitSteps ds ∧
      countMod4Three u (circuitOdds ds) = circuitOdds ds - ds.length ∧
      countMod4One u (circuitOdds ds) = ds.length ∧
      (ds ≠ [] → u % 2 = 1) := by
    intro u v ds q
    induction q with
    | nil _ =>
      exact ⟨rfl, rfl, by simp [countMod4Three, circuitOdds], by simp [countMod4One, circuitOdds],
        fun h => absurd rfl h⟩
    | @cons a b z c rest hf q' ih =>
      obtain ⟨ha_odd, hsyr1, hval1, hc3_1, hc1_1⟩ := single_circuit_syracuse_identities hf
      obtain ⟨hsyr2, hval2, hc3_2, hc1_2, _⟩ := ih
      have hK_eq : circuitOdds (c :: rest) = c.rise + circuitOdds rest := by
        simp [circuitOdds]
      have hS_eq : circuitSteps (c :: rest) = (c.rise + c.fall) + circuitSteps rest := by
        simp [circuitSteps]
      have hlen_le : rest.length ≤ circuitOdds rest := q'.count_bounds.1
      have hk1 : 1 ≤ c.rise := by obtain ⟨_, hk, _, _, _, _⟩ := hf; exact hk
      refine ⟨?_, ?_, ?_, ?_, fun _ => ha_odd⟩
      · rw [hK_eq, syrIter_add, hsyr1, hsyr2]
      · rw [hK_eq, syrValSum_add, hsyr1, hval1, hval2, hS_eq]
      · rw [hK_eq, countMod4Three, count_range_add (fun n => n % 4 = 3), hsyr1]
        change countMod4Three a c.rise + countMod4Three b (circuitOdds rest) =
          c.rise + circuitOdds rest - (rest.length + 1)
        rw [hc3_1, hc3_2]; omega
      · rw [hK_eq, countMod4One, count_range_add (fun n => n % 4 = 1), hsyr1]
        change countMod4One a c.rise + countMod4One b (circuitOdds rest) = rest.length + 1
        rw [hc1_1, hc1_2]; omega
  obtain ⟨hsyr, hval, hc3, hc1, hodd_fn⟩ := hcore p
  have hlen_le : w.length ≤ circuitOdds w := p.count_bounds.1
  have hval_eq_mod : w ≠ [] →
      countValOne x (circuitOdds w) = countMod4Three x (circuitOdds w) ∧
      countValGeTwo x (circuitOdds w) = countMod4One x (circuitOdds w) := by
    intro hne
    have hx_odd := hodd_fn hne
    constructor
    · unfold countValOne countMod4Three
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (syracuse_val_mod_four_iff (syrCIter_odd hx_odd i)).2.2.2.1.mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (syracuse_val_mod_four_iff (syrCIter_odd hx_odd i)).2.2.2.1.mpr h2⟩⟩
    · unfold countValGeTwo countMod4One
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (syracuse_val_mod_four_iff (syrCIter_odd hx_odd i)).2.2.2.2.1.mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, (syracuse_val_mod_four_iff (syrCIter_odd hx_odd i)).2.2.2.2.1.mpr h2⟩⟩
  have hvo : countValOne x (circuitOdds w) = circuitOdds w - w.length := by
    cases w with
    | nil => simp [countValOne, circuitOdds]
    | cons _ _ => rw [(hval_eq_mod (by simp)).1, hc3]
  have hvg : countValGeTwo x (circuitOdds w) = w.length := by
    cases w with
    | nil => simp [countValGeTwo, circuitOdds]
    | cons _ _ => rw [(hval_eq_mod (by simp)).2, hc1]
  refine ⟨hsyr, hval, by rwa [← syrValSum_eq_finset_sum], hc3, hc1, hvo, hvg, by omega, ?_⟩
  intro hne i _
  exact syrIter_is_collatz_iter (hodd_fn hne) i

/-- **Pillar 3.3a — Exact 2-Adic Valuation & `x_i % 4 = 3` Density on ALL Nontrivial Cycles:**
For EVERY nontrivial Collatz cycle `CircuitPath x cs x` (`cs ≠ []`, `x ≠ 1`), letting
`K := circuitOdds cs`:
- `syrIter K x = x`,
- `15849625007 * K < 10^10 * syrValSum x K < 15849625008 * K` (average `v_2` pinned to 9 decimals!),
- **`4150374992 * K < 10^10 * countMod4Three x K`** (`> 41.5037%` of all odd cycle iterates are
  `≡ 3 (mod 4)` with `v_2(3 x_i + 1) = 1`!), AND
- **`10^10 * countMod4One x K < 5849625008 * K`** (`< 58.4963%` are `≡ 1 (mod 4)` with `v_2 ≥ 2`!). -/
theorem cycle_three_mod_four_density {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (nx : x ≠ 1) :
    let K := circuitOdds cs
    syrIter K x = x ∧
    15849625007 * K < 10000000000 * syrValSum x K ∧
    10000000000 * syrValSum x K < 15849625008 * K ∧
    4150374992 * K < 10000000000 * countMod4Three x K ∧
    10000000000 * countMod4One x K < 5849625008 * K ∧
    countValOne x K = countMod4Three x K ∧
    countValGeTwo x K = countMod4One x K := by
  obtain ⟨hsyr, hval, _, hc3, hc1, hvo, hvg, _, _⟩ := syracuse_odd_step_valuation_identities p
  obtain ⟨hlo, hhi, _, _, _⟩ := cycle_step_ratio_tight_pinning p ne nx
  have hm_ub := cycle_circuit_density_upper p ne nx
  have hlen_le : cs.length ≤ circuitOdds cs := p.count_bounds.1
  exact ⟨hsyr, by rw [hval]; exact hlo, by rw [hval]; exact hhi,
    by rw [hc3]; omega, by rw [hc1]; exact hm_ub, by rw [hvo, hc3], by rw [hvg, hc1]⟩

private theorem orbitValley_odd_18d {n : ℕ} (hn : n % 2 = 1) : ∀ N, orbitValley n N % 2 = 1
  | 0 => hn
  | N + 1 => (nextCircuit_fits (orbitValley_odd_18d hn N)).2.1

private theorem circuitPath_append_18d {x y z : ℕ} {a b : List Circuit}
    (pa : CircuitPath x a y) (pb : CircuitPath y b z) : CircuitPath x (a ++ b) z := by
  induction pa with
  | nil _ => exact pb
  | cons hf _ ih => exact .cons hf (ih pb)

private theorem orbitSubword_path_18d {n : ℕ} (hn : n % 2 = 1) (N₀ len : ℕ) :
    CircuitPath (orbitValley n N₀) (orbitSubword n N₀ len) (orbitValley n (N₀ + len)) ∧
      (orbitSubword n N₀ len).length = len := by
  induction len with
  | zero => exact ⟨.nil _, rfl⟩
  | succ len ih =>
    have hfit := (nextCircuit_fits (orbitValley_odd_18d hn (N₀ + len))).1
    refine ⟨circuitPath_append_18d ih.1 (.cons hfit (.nil _)), ?_⟩
    simp [orbitSubword, ih.2]

/-- **Pillar 3.3b Flagship — Exact 2-Adic Valuation & `x_i % 4 = 3` Density on Escaping Orbits:**
On ANY odd escaping orbit `n` (`n % 2 = 1`, `Escapes n`), for EVERY starting circuit index `N₀`
and EVERY minimum odd-step length `M ≥ 1`, letting `x₀ := orbitValley n N₀`:
1. `x₀` is an actual frozen `Collatz.iter t₀ n` iterate, AND
2. There exists `K ≥ M` such that the first `K` Syracuse odd iterates starting at `x₀`
   (every one of which is an actual frozen `Collatz.iter` iterate of `n`!) satisfy:
   - **`10^10 * syrValSum x₀ K < 15849625008 * K`** (average `v_2(3 x_i + 1) < 1.5849625008`),
   - **`4150374992 * K < 10^10 * countMod4Three x₀ K`** (`> 41.5037%` are `≡ 3 (mod 4)`!),
   - **`10^10 * countMod4One x₀ K < 5849625008 * K`** (`< 58.4963%` are `≡ 1 (mod 4)`!),
   - `countValOne x₀ K = countMod4Three x₀ K` and `countValGeTwo x₀ K = countMod4One x₀ K`! -/
theorem escaping_orbit_three_mod_four_density {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    (N₀ M : ℕ) (hM : 1 ≤ M) :
    let x₀ := orbitValley n N₀
    (∃ t₀ : ℕ, x₀ = Collatz.iter t₀ n) ∧
    ∃ K : ℕ, M ≤ K ∧
      10000000000 * syrValSum x₀ K < 15849625008 * K ∧
      4150374992 * K < 10000000000 * countMod4Three x₀ K ∧
      10000000000 * countMod4One x₀ K < 5849625008 * K ∧
      countValOne x₀ K = countMod4Three x₀ K ∧
      countValGeTwo x₀ K = countMod4One x₀ K ∧
      (∀ i, i ≤ K → ∃ t : ℕ, syrIter i x₀ = Collatz.iter t n) := by
  intro x₀
  have hdecomp := escape_circuit_decomposition hn hesc
  have hx0_iter : ∃ t₀ : ℕ, x₀ = Collatz.iter t₀ n :=
    ⟨circuitTicks (orbitWord n N₀), (hdecomp.2.1 N₀).symm⟩
  obtain ⟨t₀, ht₀⟩ := hx0_iter
  refine ⟨⟨t₀, ht₀⟩, ?_⟩
  obtain ⟨len, hlen, hS_ub, hm_ub, _, _, _, _⟩ :=
    escaping_3n1_high_rise_density_lower hn hesc N₀ M hM
  set w := orbitSubword n N₀ len
  have hpath : CircuitPath x₀ w (orbitValley n (N₀ + len)) := (orbitSubword_path_18d hn N₀ len).1
  have hw_len : w.length = len := (orbitSubword_path_18d hn N₀ len).2
  have hne : w ≠ [] := by
    intro hnil; rw [hnil] at hw_len; simp at hw_len; omega
  obtain ⟨_, hval, _, hc3, hc1, hvo, hvg, _, hiter_fn⟩ :=
    syracuse_odd_step_valuation_identities hpath
  have hlen_le : w.length ≤ circuitOdds w := hpath.count_bounds.1
  refine ⟨circuitOdds w, by omega, by rw [hval]; exact hS_ub,
    by rw [hc3]; omega, by rw [hc1]; exact hm_ub, by rw [hvo, hc3], by rw [hvg, hc1], ?_⟩
  intro i hi
  obtain ⟨t, ht⟩ := hiter_fn hne i hi
  exact ⟨t₀ + t, by rw [iter_add_18d, ← ht₀]; exact ht⟩

end Pillar3ValuationDensity

end Collatz.Wave18.SeventyFourPinningAndEscapeDecay

/-! ## Public Theorem Axiom Audit (Every Public Theorem) -/

#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.exponent_pair_classification_6
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.corridor73_full_6174M_to_45757M
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_exponents_pinned
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_valley_profile
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_low_valley_tight
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_low_valley
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_minimal_valley_window
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_of_valley_floor_57196M
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.seventy_four_of_stubborn_cut
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syracuse_prefix_residue_count
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syracuse_short_sum_exact_binomial
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syracuse_short_sum_chernoff_bound
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.escaping_and_cycle_prefix_exp_decay
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.escaping_set_zero_upper_density
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.five_n_plus_one_no_chernoff_decay
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syracuse_val_mod_four_iff
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syracuse_odd_step_valuation_identities
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.cycle_three_mod_four_density
#print axioms Collatz.Wave18.SeventyFourPinningAndEscapeDecay.escaping_orbit_three_mod_four_density
