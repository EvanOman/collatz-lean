import Collatz.Wave14.Wave14RedTeam
import Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-!
# Theory Track T16: the pair-factor wall, overlapping moving-shift windows, and T15's threshold

Wave 14D showed that the pair factor of the circuit chain has to drop below `2.3958` before the
chain `window ∘ budget` closes one more circuit at the floor `2^71` than T13 (`2.4286`, `μ = 7`)
or T14 (`2.4261`, `μ = 6.8`), and below `2.1883` for 72 circuits.  In the disjoint-pair shape
`δ² - (δ - 1)/μ` of T13/T14 the first wall needs a moving-shift exponent `μ ≤ 5.03`
(`disjoint_shape_walls`); the prime-cancellation Padé survey of `scripts/theory_t16.py` finds no
row of the `(1 - z)^N` family with an exponent below about `5.2`, so that route stays closed.

This file breaks the wall by a different mechanism, with T14's exponent `μ = 6.8` unchanged.

* Section 1 (`potR_step`, `overlap_chain`, `t16_budget`): T14's moving-shift window holds at
  *every* consecutive pair of circuits, not only at disjoint pairs.  A two-state potential turns
  the overlapping windows into the per-circuit growth `1.5414`, i.e. the amortized pair factor
  `1.5414² = 2.37591396 < 2.3958`, and the odd-step budget becomes a geometric sum,
  `K ≤ (1.953 h + 85.02) · 1.5414^m`, instead of `m` times the largest height.
* Section 2 (`t16_exact_ceilings`, `t16_strictly_more_circuits`, `t16_dominates_t13_t14`,
  `t16_shell_71`, `t16_shell_100`, `t16_window_ceiling_71`, `t16_window_ceiling_100`): with the
  same window `1/(82 K)` as T13/T14 the chain closes exactly `80` circuits at `2^71` and `125` at
  `2^100` (T13/T14: `64` and `106`).  Of the `16` extra circuits at `2^71`, the base alone gives
  one and the geometric-sum prefactor alone gives fifteen (script, Section 4).
* Section 3 (`one_sided_best_approx`, `two_log_one_sided_window`, `t16_local_shell_71`,
  `t16_local_shell_100`, `t16_local_ceiling_witnesses`): the cycle form is positive, so only
  one-sided best approximations matter.  Kernel-certified one-sided windows give `86` circuits
  at `2^71` and `135` at `2^100`, and certified small forms show that the T16 budget cannot give
  `87` or `136` with any window.
* Section 4 (`t16_pair_factor`, `t16_game_rate_le`, `disjoint_shape_walls`,
  `overlap_shape_walls`, `overlap_game_tight`): the walls.  The second wall `2.1883` is *not*
  reached: in the T16 shape `δ (δ - (δ - 1)/μ)` it needs `μ ≤ 2.87`.
* Section 5 (`noSmallRelation_of_window`, `three_log_baker_of_window`,
  `three_log_baker_window_sharp`, `three_log_baker_window_large`, `t16_first_bit_length`): T15's
  three-logarithm bound with the non-degeneracy input taken from the exponent-one window.  The
  threshold `8192 · 450⁴⁰ · n¹²⁰ · H⁴¹` becomes `656 · 450⁸ · n²⁴ · H⁹` as long as the level
  `2 (450 n³ H)⁴` stays inside the window; the first admissible bit length for `H = 4` drops
  from `1740` to `295`.

Limits.  The pair factor is an amortized chain rate from the same Padé input, not a new
moving-shift exponent.  All circuit counts are per dyadic shell of the least valley and remain
below Wave 14A's conditional `116` at `2^71`.  The all-height two-logarithm exponent `8.89` of
T14 is not improved here.
-/

namespace Collatz.Theory.PrimeCancellationPadeAndPairWall

open Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave5A Collatz.Wave5AGrowth
open Collatz.Theory.PadeSmoothSeparation
open Collatz.Theory.SymmetricPadeAndThreeVarDet

open private edge_cost_bits cofactorBits_nonneg_of_fits from Collatz.Theory.PadeSmoothSeparation
open private edge_bits height_factor from Collatz.Wave5.UnconditionalCircuits
open private logb_of_product_frac from Collatz.Theory.SymmetricPadeAndThreeVarDet

/-! ## Section 1: overlapping moving-shift windows -/

section Overlap

/-- The two-state potential of the overlapping-window game at height `h` and cofactor `c`:
`D h - ε c` if the circuit is *covered* (`h ≤ 416.6 + 6.8 c`), and `κ (D h - ε c)` otherwise,
with `D = 1.584963`, `ε = 0.584962`, `κ = 1.5414 / D`. -/
noncomputable def potR (h c : ℝ) : ℝ :=
  if h ≤ 2083 / 5 + 34 / 5 * c then 1584963 / 1000000 * h - 584962 / 1000000 * c
  else 1541400 / 1584963 * (1584963 / 1000000 * h - 584962 / 1000000 * c)

/-- **The potential step.** Let a circuit at height `h` with cofactor `c` and fall `f` lead to
height `h'` with cofactor `c'`.  If the edge cost `h' + ε c + (f - 1) ≤ D h` holds and the
moving-shift window `h ≤ 416.6 + 6.8 max(f, c, c')` holds, then
`Φ' + 69 ≤ 1.5414 (Φ + 69)`. -/
theorem potR_step {h c f h' c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hf : 1 ≤ f)
    (edge : h' + 584962 / 1000000 * c + (f - 1) ≤ 1584963 / 1000000 * h)
    (win : h ≤ 2083 / 5 + 34 / 5 * f ∨ h ≤ 2083 / 5 + 34 / 5 * max c c') :
    potR h' c' + 69 ≤ 15414 / 10000 * (potR h c + 69) := by
  unfold potR
  split_ifs with h1 h2 h2
  · linarith
  · rcases win with w | w
    · linarith
    · rcases le_total c c' with hcc | hcc
      · rw [max_eq_right hcc] at w; linarith
      · rw [max_eq_left hcc] at w; linarith
  · linarith
  · rcases win with w | w
    · linarith
    · rcases le_total c c' with hcc | hcc
      · rw [max_eq_right hcc] at w; linarith
      · rw [max_eq_left hcc] at w; linarith

/-- The next height is controlled by the potential. -/
theorem potR_next {h c f h' : ℝ} (hh' : 0 ≤ h') (hf : 1 ≤ f)
    (edge : h' + 584962 / 1000000 * c + (f - 1) ≤ 1584963 / 1000000 * h) :
    h' ≤ 1584963 / 1541400 * potR h c := by
  unfold potR
  split_ifs <;> linarith

/-- The potential is at most `D h`. -/
theorem potR_le {h c : ℝ} (hc : 0 ≤ c) :
    potR h c ≤ 1584963 / 1000000 * h := by
  unfold potR
  split_ifs with h1
  · linarith
  · have h1' := not_le.mp h1
    linarith

/-- The potential dominates the rise `r = h - c` of the circuit. -/
theorem potR_ge_rise {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) : r ≤ potR (r + c) c := by
  unfold potR
  split_ifs <;> linarith

/-- Rational enclosure of `δ = log 3 / log 2` to six decimals. -/
theorem delta_enclosure_six : 1584962 / 1000000 < delta ∧ delta < 1584963 / 1000000 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · exact (lt_div_iff₀ htwo).mpr (by linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9])
  · exact (div_lt_iff₀ htwo).mpr (by linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9])

/-- Bit heights are non-negative. -/
theorem bitHeight_nonneg_t16 (v : ℕ) : 0 ≤ bitHeight v :=
  Real.logb_nonneg (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) v] : 1 ≤ (v : ℝ) + 1)

/-- The edge cost of one circuit with rational coefficients:
`h(y) + 0.584962 · cof + (fall - 1) ≤ 1.584963 · h(x)`. -/
theorem edge_cost_rational {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    bitHeight y + 584962 / 1000000 * cofactorBits a x + ((a.fall : ℝ) - 1) ≤
      1584963 / 1000000 * bitHeight x := by
  have e := edge_cost_bits f
  have hc := cofactorBits_nonneg_of_fits f
  have hx := bitHeight_nonneg_t16 x
  obtain ⟨lo, hi⟩ := delta_enclosure_six
  nlinarith only [e, mul_nonneg (sub_nonneg.mpr (show (584962 / 1000000 : ℝ) ≤ delta - 1 by
    linarith only [lo])) hc, mul_nonneg (sub_nonneg.mpr hi.le) hx]

/-- **The `6.8` moving-shift window of T14 at every consecutive pair of circuits.** For
circuits `a : x → y`, `b : y → z`, either `h(x) ≤ 416.6 + 6.8 · fall(a)` or
`h(x) ≤ 416.6 + 6.8 · max(cof(a), cof(b))`.  T14 uses this for disjoint pairs only. -/
theorem circuit_window_frac {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    bitHeight x ≤ (2083 / 5 : ℝ) + (34 / 5 : ℝ) * a.fall ∨
      bitHeight x ≤ (2083 / 5 : ℝ) + (34 / 5 : ℝ) * max (cofactorBits a x) (cofactorBits b y) := by
  refine circuitWindow_of_movingShift (by norm_num) ?_ f g
  intro t D k m d e ht hD _ _ hd he hT hV
  have h := moving_shift_effective_frac_up hd he hT hV
  rcases le_total (max d e) D with h₁ | h₁
  · rw [max_eq_left h₁] at h
    left
    have := logb_of_product_frac ht hD (by norm_num : 0 < 5) h
    norm_num at this ⊢
    exact this
  · rw [max_eq_right h₁] at h
    right
    rcases le_total d e with h₂ | h₂
    · rw [max_eq_right h₂] at h
      have := logb_of_product_frac ht he (by norm_num : 0 < 5) h
      norm_num at this ⊢
      exact this.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)))
    · rw [max_eq_left h₂] at h
      have := logb_of_product_frac ht hd (by norm_num : 0 < 5) h
      norm_num at this ⊢
      exact this.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)))

/-- The potential of a circuit at its starting valley. -/
noncomputable def pot (a : Circuit) (x : ℕ) : ℝ := potR (bitHeight x) (cofactorBits a x)

/-- **One step of the overlapping-window chain:** `Φ(b, y) + 69 ≤ 1.5414 (Φ(a, x) + 69)` for
consecutive circuits `a : x → y`, `b : y → z`. -/
theorem pot_step {x y z : ℕ} {a b : Circuit} (f : a.Fits x y) (g : b.Fits y z) :
    pot b y + 69 ≤ 15414 / 10000 * (pot a x + 69) :=
  potR_step (cofactorBits_nonneg_of_fits f) (cofactorBits_nonneg_of_fits g)
    (by exact_mod_cast f.choose_spec.2.1) (edge_cost_rational f) (circuit_window_frac f g)

/-- The height after a circuit is at most `(D / 1.5414) · Φ`. -/
theorem pot_next {x y : ℕ} {a : Circuit} (f : a.Fits x y) :
    bitHeight y ≤ 1584963 / 1541400 * pot a x :=
  potR_next (bitHeight_nonneg_t16 y) (by exact_mod_cast f.choose_spec.2.1) (edge_cost_rational f)

/-- The rise of a circuit is at most its potential. -/
theorem rise_le_pot {x y : ℕ} {a : Circuit} (f : a.Fits x y) : (a.rise : ℝ) ≤ pot a x := by
  unfold pot
  rw [height_factor f]
  exact potR_ge_rise (Nat.cast_nonneg _) (cofactorBits_nonneg_of_fits f)

/-- The potential is non-negative. -/
theorem pot_nonneg {x y : ℕ} {a : Circuit} (f : a.Fits x y) : 0 ≤ pot a x := by
  have h := (bitHeight_nonneg_t16 y).trans (pot_next f)
  linarith

/-- **The overlapping-window chain.** After a first circuit `a : x → y` and a path of circuits
`cs` from `y` to `z`, the final height is at most `(D / 1.5414)(Φ(a, x) + 69) · 1.5414^|cs|` and
the rises of `cs` sum to at most the corresponding geometric sum. -/
theorem overlap_chain {cs : List Circuit} : ∀ {x y z : ℕ} {a : Circuit}, a.Fits x y →
    CircuitPath y cs z →
    bitHeight z ≤ 1584963 / 1541400 * (pot a x + 69) * (15414 / 10000 : ℝ) ^ cs.length ∧
    (circuitOdds cs : ℝ) ≤ 1584963 / 1541400 * (pot a x + 69) *
      (((15414 / 10000 : ℝ) ^ cs.length - 1) / (5414 / 10000)) := by
  induction cs with
  | nil =>
    intro x y z a f p
    cases p
    have h := pot_next f
    simp only [List.length_nil, pow_zero, mul_one, circuitOdds, List.map_nil, List.sum_nil,
      Nat.cast_zero, sub_self, zero_div, mul_zero, le_refl, and_true]
    linarith
  | cons b cs ih =>
    intro x y z a f p
    cases p with
    | cons g tail =>
      obtain ⟨hz, hodds⟩ := ih g tail
      have step := pot_step f g
      have hy := pot_next f
      have h0 := pot_nonneg f
      have h0' := pot_nonneg g
      have hrise := (edge_bits g).1
      set P : ℝ := (15414 / 10000 : ℝ) ^ cs.length with hP
      have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
      have hpow : (15414 / 10000 : ℝ) ^ (b :: cs).length = 15414 / 10000 * P := by
        rw [List.length_cons, pow_succ, mul_comm]
      rw [hpow]
      constructor
      · calc bitHeight z ≤ 1584963 / 1541400 * (pot b y + 69) * P := hz
          _ ≤ 1584963 / 1541400 * (15414 / 10000 * (pot a x + 69)) * P := by gcongr
          _ = _ := by ring
      · have hsum : (circuitOdds (b :: cs) : ℝ) = b.rise + circuitOdds cs := by
          simp [circuitOdds]
        rw [hsum]
        have h1 : 1584963 / 1541400 * (pot b y + 69) * ((P - 1) / (5414 / 10000)) ≤
            1584963 / 1541400 * (15414 / 10000 * (pot a x + 69)) * ((P - 1) / (5414 / 10000)) := by
          have : 0 ≤ (P - 1) / (5414 / 10000) := div_nonneg (by linarith) (by norm_num)
          gcongr
        have h2 : (b.rise : ℝ) ≤ 1584963 / 1541400 * (pot a x + 69) := by linarith
        have e : 1584963 / 1541400 * (pot a x + 69) * ((15414 / 10000 * P - 1) / (5414 / 10000)) =
            1584963 / 1541400 * (pot a x + 69) +
              1584963 / 1541400 * (15414 / 10000 * (pot a x + 69)) *
                ((P - 1) / (5414 / 10000)) := by
          field_simp
          ring
        rw [e]
        linarith

/-- **T16 odd-step budget.** Along any circuit path from `x` with `m` circuits, the number of
odd steps is at most `(1.953 h(x) + 85.02) · 1.5414^m`.  T13 and T14 have
`41 m h(x) · 2.4286^(m/2)` and `44 m h(x) · 2.4261^(m/2)`. -/
theorem t16_budget {x z : ℕ} {cs : List Circuit} (p : CircuitPath x cs z) :
    (circuitOdds cs : ℝ) ≤
      (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ cs.length := by
  have hx := bitHeight_nonneg_t16 x
  cases p with
  | nil =>
    simp only [circuitOdds, List.map_nil, List.sum_nil, Nat.cast_zero, List.length_nil, pow_zero,
      mul_one]
    positivity
  | @cons _ y _ a cs f tail =>
    obtain ⟨-, hodds⟩ := overlap_chain f tail
    have hrise := rise_le_pot f
    have h0 := pot_nonneg f
    have hle : pot a x ≤ 1584963 / 1000000 * bitHeight x :=
      potR_le (cofactorBits_nonneg_of_fits f)
    set P : ℝ := (15414 / 10000 : ℝ) ^ cs.length with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hsum : (circuitOdds (a :: cs) : ℝ) = a.rise + circuitOdds cs := by
      simp [circuitOdds]
    have hpow : (15414 / 10000 : ℝ) ^ (a :: cs).length = 15414 / 10000 * P := by
      rw [List.length_cons, pow_succ, mul_comm]
    rw [hsum, hpow]
    set G : ℝ := 1584963 / 1541400 * (pot a x + 69) with hG
    have hG0 : 0 ≤ G := by rw [hG]; linarith
    have hGle : G ≤ 1584963 / 1541400 * (1584963 / 1000000 * bitHeight x + 69) := by
      rw [hG]; linarith
    have hxG : (a.rise : ℝ) ≤ G / (5414 / 10000) := by
      rw [le_div_iff₀ (by norm_num)]
      rw [hG]
      linarith only [hrise, h0]
    have e : G * ((P - 1) / (5414 / 10000)) = G / (5414 / 10000) * P - G / (5414 / 10000) := by
      field_simp
    have h3 : (a.rise : ℝ) + circuitOdds cs ≤ G / (5414 / 10000) * P := by
      rw [e] at hodds
      linarith
    have h4 : G / (5414 / 10000) ≤ (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    calc (a.rise : ℝ) + circuitOdds cs ≤ G / (5414 / 10000) * P := h3
      _ ≤ (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000) * P := by gcongr
      _ = _ := by ring

end Overlap

/-! ## Section 2: the T16 chain with the window `1/(82 K)` -/

section Chain

open Collatz.Wave13D Collatz.Wave14D Collatz.Theory.EffectiveLinearFormsAndPade

/-- **The T16 chain.** Window `1/(82 K)` composed with the overlapping-window budget
`K ≤ (1.953 h + 85.02) · 1.5414^m`. -/
theorem t16_window_chain {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (hx : 0 < x) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hcut : (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ cs.length ≤ 10 ^ 105) :
    (x : ℝ) < 82 * cs.length *
      ((1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ cs.length) := by
  have bud := t16_budget p
  have hKr : (circuitOdds cs : ℝ) ≤ 10 ^ 105 := bud.trans hcut
  have hK : circuitOdds cs ≤ 10 ^ 105 := by exact_mod_cast hKr
  have test := t13_sharp_valley_test p ne hx minv hK
  have testr : (x : ℝ) < 82 * cs.length * circuitOdds cs := by exact_mod_cast test
  exact testr.trans_le (mul_le_mul_of_nonneg_left bud (by positivity))

/-- The closing inequality `c m · (1.953 (F+1) + 85.02) · 1.5414^m ≤ 2^F` of the T16 chain at
the dyadic shell `[2^F, 2^(F+1))`, cleared of denominators. -/
def closes16 (c m F : ℕ) : Bool :=
  decide (c * m * (1953 * (F + 1) + 85020) * 15414 ^ m ≤ 2 ^ F * (1000 * 10000 ^ m))

/-- The budget `(1.953 (F+1) + 85.02) · 1.5414^m ≤ Kmax`. -/
def budget16Le (m F Kmax : ℕ) : Bool :=
  decide ((1953 * (F + 1) + 85020) * 15414 ^ m ≤ Kmax * (1000 * 10000 ^ m))

/-- Real form of `closes16`. -/
theorem closes16_sound {c m F : ℕ} (h : closes16 c m F = true) :
    (c : ℝ) * m * ((1953 * ((F : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m) ≤ 2 ^ F := by
  have hn : c * m * (1953 * (F + 1) + 85020) * 15414 ^ m ≤ 2 ^ F * (1000 * 10000 ^ m) := by
    simpa [closes16] using h
  have hr : (c : ℝ) * m * (1953 * ((F : ℝ) + 1) + 85020) * 15414 ^ m ≤
      2 ^ F * (1000 * 10000 ^ m) := by exact_mod_cast hn
  rw [div_pow, div_mul_div_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc (c : ℝ) * m * ((1953 * ((F : ℝ) + 1) + 85020) * 15414 ^ m)
      = (c : ℝ) * m * (1953 * ((F : ℝ) + 1) + 85020) * 15414 ^ m := by ring
    _ ≤ _ := hr

/-- Real form of `budget16Le`. -/
theorem budget16Le_sound {m F Kmax : ℕ} (h : budget16Le m F Kmax = true) :
    (1953 * ((F : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m ≤ Kmax := by
  have hn : (1953 * (F + 1) + 85020) * 15414 ^ m ≤ Kmax * (1000 * 10000 ^ m) := by
    simpa [budget16Le] using h
  have hr : (1953 * ((F : ℝ) + 1) + 85020) * 15414 ^ m ≤ (Kmax : ℝ) * (1000 * 10000 ^ m) := by
    exact_mod_cast hn
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
  exact hr

/-- The shell budget dominates the budget of every shorter path starting in the shell. -/
theorem shell_budget_mono {x F m n : ℕ} (hi : x < 2 ^ (F + 1)) (hn : n ≤ m) :
    (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ n ≤
      (1953 * ((F : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m := by
  have hbh := bitHeight_le_of_lt hi
  have hb0 := bitHeight_nonneg_t16 x
  have hp : (15414 / 10000 : ℝ) ^ n ≤ (15414 / 10000 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hn
  exact mul_le_mul (by linarith) hp (by positivity) (by positivity)

/-- **Soundness of the T16 closing predicate.** If the T16 chain closes `m` circuits at the
shell `F` with its budget inside the `10^105` window, no cycle with at most `m` circuits has its
least valley in `[2^F, 2^(F+1))`. -/
theorem t16_window_excludes_shell {m F x : ℕ} {cs : List Circuit}
    (hc : closes16 82 m F = true) (hb : budget16Le m F (10 ^ 105) = true)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v) (lo : 2 ^ F ≤ x) (hi : x < 2 ^ (F + 1)) :
    False := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hmono := shell_budget_mono hi len
  have hbud := budget16Le_sound hb
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbud
  have chain := t16_window_chain p ne hx minv (hmono.trans hbud)
  have hcl := closes16_sound hc
  push_cast at hcl
  have lo' : (2 : ℝ) ^ F ≤ x := by exact_mod_cast lo
  have hlen : (cs.length : ℝ) ≤ m := by exact_mod_cast len
  have h0 : (0 : ℝ) ≤ (1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ cs.length := by
    have := bitHeight_nonneg_t16 x
    positivity
  have h82 : 82 * (cs.length : ℝ) *
      ((1953 * bitHeight x + 85020) / 1000 * (15414 / 10000 : ℝ) ^ cs.length) ≤
      82 * (m : ℝ) * ((1953 * ((F : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m) :=
    mul_le_mul (by linarith) hmono h0 (by positivity)
  linarith

/-- **Exact ceilings of the T16 chain** with the same window `1/(82 K)` that T13 and T14 use:
exactly `80` circuits at the floor `2^71` and exactly `125` at `2^100`, all budgets inside the
`10^105` window. -/
theorem t16_exact_ceilings :
    (closes16 82 80 71 = true ∧ closes16 82 81 71 = false) ∧
    (closes16 82 125 100 = true ∧ closes16 82 126 100 = false) ∧
    budget16Le 81 71 (10 ^ 105) = true ∧ budget16Le 126 100 (10 ^ 105) = true := by
  decide +kernel

/-- **Strictly more circuits than T13 and T14.** At the floor `2^71` the T16 chain closes `80`
circuits where T13's and T14's chains stop at `64`; at `2^100` it closes `125` where they stop at
`106`. -/
theorem t16_strictly_more_circuits :
    (closes16 82 80 71 = true ∧ closesLin 82 64 71 = true ∧ closesLin 82 65 71 = false ∧
      closesLin14 82 64 71 = true ∧ closesLin14 82 65 71 = false) ∧
    (closes16 82 125 100 = true ∧ closesLin 82 106 100 = true ∧ closesLin 82 107 100 = false ∧
      closesLin14 82 106 100 = true ∧ closesLin14 82 107 100 = false) := by
  decide +kernel

/-- One block of floor exponents of the domination check. -/
private def domChunk (a n : ℕ) : Bool :=
  (List.range' a n).all (fun F => (List.range 301).all
    (fun m => (!closesLin 82 m F || closes16 82 m F) &&
      (!closesLin14 82 m F || closes16 82 m F)))

private theorem domChunk_a : domChunk 0 51 = true := by decide +kernel
private theorem domChunk_b : domChunk 51 50 = true := by decide +kernel
private theorem domChunk_c : domChunk 101 50 = true := by decide +kernel
private theorem domChunk_d : domChunk 151 50 = true := by decide +kernel

/-- **T16 never loses.** For every floor exponent `F ≤ 200` and every `m ≤ 300`, whatever the
T13 chain or the T14 chain closes, the T16 chain closes too. -/
theorem t16_dominates_t13_t14 {F m : ℕ} (hF : F ≤ 200) (hm : m ≤ 300)
    (h : closesLin 82 m F = true ∨ closesLin14 82 m F = true) : closes16 82 m F = true := by
  have key : ∀ a n, domChunk a n = true → a ≤ F → F < a + n →
      ((!closesLin 82 m F || closes16 82 m F) &&
        (!closesLin14 82 m F || closes16 82 m F)) = true := by
    intro a n hd h1 h2
    have h3 := List.all_eq_true.mp hd F (List.mem_range'_1.mpr ⟨h1, h2⟩)
    exact List.all_eq_true.mp h3 m (List.mem_range.mpr (by omega))
  have hall : ((!closesLin 82 m F || closes16 82 m F) &&
      (!closesLin14 82 m F || closes16 82 m F)) = true := by
    rcases (by omega : F < 51 ∨ (51 ≤ F ∧ F < 101) ∨ (101 ≤ F ∧ F < 151) ∨
      (151 ≤ F ∧ F < 201)) with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key 0 51 domChunk_a (by omega) (by omega)
    · exact key 51 50 domChunk_b h1 (by omega)
    · exact key 101 50 domChunk_c h1 (by omega)
    · exact key 151 50 domChunk_d h1 (by omega)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
  rcases h with h | h
  · rcases hall.1 with h' | h'
    · rw [h] at h'; cases h'
    · exact h'
  · rcases hall.2 with h' | h'
    · rw [h] at h'; cases h'
    · exact h'

/-- No cycle with at most `80` circuits has its least valley in `[2^71, 2^72)`. -/
theorem t16_shell_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (len : cs.length ≤ 80) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) (hi : x < 2 ^ 72) : False :=
  t16_window_excludes_shell (m := 80) (F := 71) (by decide +kernel) (by decide +kernel) p ne len
    minv lo hi

/-- No cycle with at most `125` circuits has its least valley in `[2^100, 2^101)`. -/
theorem t16_shell_100 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (len : cs.length ≤ 125) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 100 ≤ x) (hi : x < 2 ^ 101) : False :=
  t16_window_excludes_shell (m := 125) (F := 100) (by decide +kernel) (by decide +kernel) p ne len
    minv lo hi

/-- The closing inequality persists to the next shell. -/
theorem closes16_succ {c m F : ℕ} (h : closes16 c m F = true) : closes16 c m (F + 1) = true := by
  simp only [closes16, decide_eq_true_eq] at h ⊢
  have h1 : 1953 * (F + 1 + 1) + 85020 ≤ 2 * (1953 * (F + 1) + 85020) := by omega
  calc c * m * (1953 * (F + 1 + 1) + 85020) * 15414 ^ m
      ≤ c * m * (2 * (1953 * (F + 1) + 85020)) * 15414 ^ m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 2 * (c * m * (1953 * (F + 1) + 85020) * 15414 ^ m) := by ring
    _ ≤ 2 * (2 ^ F * (1000 * 10000 ^ m)) := Nat.mul_le_mul_left _ h
    _ = 2 ^ (F + 1) * (1000 * 10000 ^ m) := by ring

/-- The closing inequality persists to every higher shell. -/
theorem closes16_mono {c m F F' : ℕ} (h : closes16 c m F = true) (hF : F ≤ F') :
    closes16 c m F' = true := by
  induction hF with
  | refl => exact h
  | step _ ih => exact closes16_succ ih

/-- The budget condition persists to every lower shell. -/
theorem budget16Le_anti {m F F' Kmax : ℕ} (h : budget16Le m F' Kmax = true) (hF : F ≤ F') :
    budget16Le m F Kmax = true := by
  simp only [budget16Le, decide_eq_true_eq] at h ⊢
  exact le_trans (Nat.mul_le_mul_right _ (by omega)) h

/-- **The T16 ceiling above the floor `2^71`: 80 circuits.** No cycle with at most `80` circuits
has its least valley in `[2^71, 2^H)`, for any `H ≤ 10^80`.  T13's `t13_window_ceiling_71` has
`64` in the same statement. -/
theorem t16_window_ceiling_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 80) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) {H : ℕ} (hH : H ≤ 10 ^ 80) (hi : x < 2 ^ H) : False := by
  have hc : closes16 82 80 71 = true := by decide +kernel
  have hb : budget16Le 80 (10 ^ 80) (10 ^ 105) = true := by decide +kernel
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ 71 := by positivity
    omega
  have hF1 : 71 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) lo
  have hF2 : Nat.log 2 x < H := Nat.log_lt_of_lt_pow hx hi
  exact t16_window_excludes_shell (closes16_mono hc hF1) (budget16Le_anti hb (hF2.le.trans hH))
    p ne len minv (Nat.pow_log_le_self 2 hx) (Nat.lt_pow_succ_log_self (by decide) x)

/-- **The T16 ceiling above the floor `2^100`: 125 circuits.** No cycle with at most `125`
circuits has its least valley in `[2^100, 2^H)`, for any `H ≤ 10^80`. -/
theorem t16_window_ceiling_100 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x)
    (ne : cs ≠ []) (len : cs.length ≤ 125) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 100 ≤ x) {H : ℕ} (hH : H ≤ 10 ^ 80) (hi : x < 2 ^ H) : False := by
  have hc : closes16 82 125 100 = true := by decide +kernel
  have hb : budget16Le 125 (10 ^ 80) (10 ^ 105) = true := by decide +kernel
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ 100 := by positivity
    omega
  have hF1 : 100 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) lo
  have hF2 : Nat.log 2 x < H := Nat.log_lt_of_lt_pow hx hi
  exact t16_window_excludes_shell (closes16_mono hc hF1) (budget16Le_anti hb (hF2.le.trans hH))
    p ne len minv (Nat.pow_log_le_self 2 hx) (Nat.lt_pow_succ_log_self (by decide) x)

end Chain

/-! ## Section 3: one-sided continued-fraction windows -/

section OneSided

open Collatz.Theory.EffectiveLinearFormsAndPade

/-- **One-sided best approximation.**  Let `(P₁, Q₁)`, `(P₂, Q₂)` be adjacent with residuals
`l₁ = P₁ u - Q₁ v ≥ 0 ≥ l₂ = P₂ u - Q₂ v`.  Every *positive* form `S u - K v` with
`0 < K < Q₁ + (j + 1) Q₂` is at least `l₁ + j l₂`. -/
theorem one_sided_best_approx {u v : ℝ} {P1 Q1 P2 Q2 S K j : ℤ}
    (hdet : P1 * Q2 - P2 * Q1 = 1 ∨ P1 * Q2 - P2 * Q1 = -1)
    (hQ1 : 0 ≤ Q1) (hQ2 : 0 < Q2) (hK : 0 < K) (hKQ : K < Q1 + (j + 1) * Q2)
    (hl1 : 0 ≤ (P1 : ℝ) * u - Q1 * v) (hl2 : (P2 : ℝ) * u - Q2 * v ≤ 0)
    (hpos : 0 < (S : ℝ) * u - K * v) :
    ((P1 : ℝ) * u - Q1 * v) + j * ((P2 : ℝ) * u - Q2 * v) ≤ (S : ℝ) * u - K * v := by
  obtain ⟨a, b, hS, hKe⟩ : ∃ a b : ℤ, S = a * P1 + b * P2 ∧ K = a * Q1 + b * Q2 := by
    rcases hdet with h | h
    · exact ⟨S * Q2 - K * P2, K * P1 - S * Q1, by linear_combination (-S) * h,
        by linear_combination (-K) * h⟩
    · exact ⟨-(S * Q2 - K * P2), -(K * P1 - S * Q1), by linear_combination S * h,
        by linear_combination K * h⟩
  set l1 : ℝ := (P1 : ℝ) * u - Q1 * v with hl1d
  set l2 : ℝ := (P2 : ℝ) * u - Q2 * v with hl2d
  have hΛ : (S : ℝ) * u - K * v = a * l1 + b * l2 := by
    rw [hS, hKe, hl1d, hl2d]; push_cast; ring
  rw [hΛ] at hpos ⊢
  have ha : 1 ≤ a := by
    by_contra hcon
    have ha0 : a ≤ 0 := by omega
    have h1 : (a : ℝ) * l1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) hl1
    have hb : b ≤ -1 := by
      by_contra hb
      have hb0 : 0 ≤ b := by omega
      have : (b : ℝ) * l2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hb0) hl2
      linarith
    have e1 : a * Q1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hQ1
    have e2 : b * Q2 ≤ -1 * Q2 := mul_le_mul_of_nonneg_right hb hQ2.le
    linarith
  have hb : b ≤ j := by
    by_contra hcon
    have hb1 : j + 1 ≤ b := by omega
    have e1 : Q1 ≤ a * Q1 := le_mul_of_one_le_left hQ1 ha
    have e2 : (j + 1) * Q2 ≤ b * Q2 := mul_le_mul_of_nonneg_right hb1 hQ2.le
    linarith
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ j := by exact_mod_cast hb
  nlinarith only [mul_nonneg (sub_nonneg.mpr haR) hl1,
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hbR) hl2]

/-- Kernel certificate for a one-sided window: adjacency of `(P₁, Q₁)`, `(P₂, Q₂)`, the sign
`P₂ log 2 - Q₂ log 3 ≤ 0`, and `(P₁ + j P₂) log 2 - (Q₁ + j Q₂) log 3 ≥ 1 / R`, all read off the
`D`-digit enclosures of `log 2`, `log 3`. -/
def oneSidedCheck (D n1 n2 P1 Q1 P2 Q2 j R : ℕ) : Bool :=
  decide (P1 * Q2 = P2 * Q1 + 1 ∨ P1 * Q2 + 1 = P2 * Q1) && decide (0 < Q2) &&
    decide (P2 * log2Hi D n1 n2 ≤ Q2 * log3Lo D n1 n2) &&
    decide (10 ^ D ≤ R * ((P1 + j * P2) * log2Lo D n1 n2 - (Q1 + j * Q2) * log3Hi D n1 n2))

/-- **One-sided continued-fraction window.**  A successful kernel run of `oneSidedCheck` proves
`R · (S log 2 - K log 3) ≥ 1` for every positive form with `0 < K < Q₁ + (j + 1) Q₂`. -/
theorem two_log_one_sided_window {D n1 n2 P1 Q1 P2 Q2 j R : ℕ}
    (h : oneSidedCheck D n1 n2 P1 Q1 P2 Q2 j R = true) (S K : ℕ) (hK : 0 < K)
    (hKQ : K < Q1 + (j + 1) * Q2) (hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    1 ≤ (R : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  obtain ⟨u1, u2, v1, v2⟩ := log_two_three_enclosure D n1 n2
  simp only [oneSidedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hdet, hQ2⟩, hneg⟩, hlow⟩ := h
  have hT : (0 : ℝ) < (10 : ℝ) ^ D := by positivity
  set N : ℕ := (P1 + j * P2) * log2Lo D n1 n2 - (Q1 + j * Q2) * log3Hi D n1 n2 with hN
  have hNpos : 0 < N := by
    by_contra hcon
    have : N = 0 := by omega
    rw [this, Nat.mul_zero] at hlow
    exact absurd hlow (not_le.mpr (by positivity))
  have hRpos : 0 < R := by
    by_contra hcon
    have : R = 0 := by omega
    rw [this, Nat.zero_mul] at hlow
    exact absurd hlow (not_le.mpr (by positivity))
  have hle : (Q1 + j * Q2) * log3Hi D n1 n2 ≤ (P1 + j * P2) * log2Lo D n1 n2 := by omega
  have hNR : (N : ℝ) = ((P1 : ℝ) + j * P2) * log2Lo D n1 n2 - ((Q1 : ℝ) + j * Q2) * log3Hi D n1 n2 := by
    rw [hN, Nat.cast_sub hle]; push_cast; ring
  have hlowR : (10 : ℝ) ^ D ≤ R * N := by exact_mod_cast hlow
  have hnegR : (P2 : ℝ) * log2Hi D n1 n2 ≤ Q2 * log3Lo D n1 n2 := by exact_mod_cast hneg
  have hP2 : (0 : ℝ) ≤ P2 := Nat.cast_nonneg _
  have hQ2' : (0 : ℝ) ≤ Q2 := Nat.cast_nonneg _
  have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  -- the second residual is non-positive
  have hl2 : (P2 : ℝ) * Real.log 2 - Q2 * Real.log 3 ≤ 0 := by
    have h1 : (10 : ℝ) ^ D * ((P2 : ℝ) * Real.log 2 - Q2 * Real.log 3) ≤ 0 := by
      nlinarith only [mul_le_mul_of_nonneg_left u2 hP2, mul_le_mul_of_nonneg_left v1 hQ2', hnegR]
    by_contra hcon
    exact absurd h1 (not_le.mpr (mul_pos hT (not_le.mp hcon)))
  -- the combined residual is at least `N / 10^D`
  have hcomb : (N : ℝ) ≤ (10 : ℝ) ^ D *
      (((P1 : ℝ) * Real.log 2 - Q1 * Real.log 3) + j * ((P2 : ℝ) * Real.log 2 - Q2 * Real.log 3)) := by
    have hPP : (0 : ℝ) ≤ (P1 : ℝ) + j * P2 := by positivity
    have hQQ : (0 : ℝ) ≤ (Q1 : ℝ) + j * Q2 := by positivity
    rw [hNR]
    nlinarith only [mul_le_mul_of_nonneg_left u1 hPP, mul_le_mul_of_nonneg_left v2 hQQ]
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hcombpos : 0 < ((P1 : ℝ) * Real.log 2 - Q1 * Real.log 3) +
      j * ((P2 : ℝ) * Real.log 2 - Q2 * Real.log 3) := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hT.le (not_lt.mp hcon)
    linarith
  have hl1 : 0 ≤ (P1 : ℝ) * Real.log 2 - Q1 * Real.log 3 := by
    nlinarith only [hcombpos, mul_nonpos_of_nonneg_of_nonpos hjR hl2]
  have hdetZ : (P1 : ℤ) * Q2 - P2 * Q1 = 1 ∨ (P1 : ℤ) * Q2 - P2 * Q1 = -1 := by
    rcases hdet with hd | hd
    · left
      have : ((P1 * Q2 : ℕ) : ℤ) = ((P2 * Q1 + 1 : ℕ) : ℤ) := by rw [hd]
      push_cast at this
      linarith
    · right
      have : ((P1 * Q2 + 1 : ℕ) : ℤ) = ((P2 * Q1 : ℕ) : ℤ) := by rw [hd]
      push_cast at this
      linarith
  have hKQZ : (K : ℤ) < (Q1 : ℤ) + ((j : ℤ) + 1) * Q2 := by exact_mod_cast hKQ
  have key := one_sided_best_approx (u := Real.log 2) (v := Real.log 3) (S := (S : ℤ))
    (K := (K : ℤ)) (j := (j : ℤ)) hdetZ (by positivity) (by exact_mod_cast hQ2)
    (by exact_mod_cast hK) hKQZ (by simpa using hl1) (by simpa using hl2) (by simpa using hpos)
  have key' : ((P1 : ℝ) * Real.log 2 - Q1 * Real.log 3) +
      j * ((P2 : ℝ) * Real.log 2 - Q2 * Real.log 3) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    simpa using key
  have hRR : (0 : ℝ) < R := by exact_mod_cast hRpos
  have h3 : (10 : ℝ) ^ D ≤ (10 : ℝ) ^ D * ((R : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3)) := by
    calc (10 : ℝ) ^ D ≤ R * N := hlowR
      _ ≤ R * ((10 : ℝ) ^ D * (((P1 : ℝ) * Real.log 2 - Q1 * Real.log 3) +
          j * ((P2 : ℝ) * Real.log 2 - Q2 * Real.log 3))) :=
        mul_le_mul_of_nonneg_left hcomb hRR.le
      _ ≤ R * ((10 : ℝ) ^ D * ((S : ℝ) * Real.log 2 - K * Real.log 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key' hT.le) hRR.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left (by simpa using h3) hT

/-- Kernel certificate that `0 < P log 2 - Q log 3 < 1 / R`. -/
def smallFormCheck (D n1 n2 P Q R : ℕ) : Bool :=
  decide (Q * log3Hi D n1 n2 < P * log2Lo D n1 n2) &&
    decide (R * (P * log2Hi D n1 n2 - Q * log3Lo D n1 n2) < 10 ^ D)

/-- A successful kernel run of `smallFormCheck` proves `0 < P log 2 - Q log 3 < 1 / R`. -/
theorem small_form_of_check {D n1 n2 P Q R : ℕ} (h : smallFormCheck D n1 n2 P Q R = true) :
    0 < (P : ℝ) * Real.log 2 - Q * Real.log 3 ∧
      (R : ℝ) * ((P : ℝ) * Real.log 2 - Q * Real.log 3) < 1 := by
  obtain ⟨u1, u2, v1, v2⟩ := log_two_three_enclosure D n1 n2
  simp only [smallFormCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hposN, hupN⟩ := h
  have hT : (0 : ℝ) < (10 : ℝ) ^ D := by positivity
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hposR : (Q : ℝ) * log3Hi D n1 n2 < P * log2Lo D n1 n2 := by exact_mod_cast hposN
  have h1 : 0 < (10 : ℝ) ^ D * ((P : ℝ) * Real.log 2 - Q * Real.log 3) := by
    nlinarith only [mul_le_mul_of_nonneg_left u1 hP, mul_le_mul_of_nonneg_left v2 hQ, hposR]
  have hpos : 0 < (P : ℝ) * Real.log 2 - Q * Real.log 3 := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hT.le (not_lt.mp hcon)
    linarith
  refine ⟨hpos, ?_⟩
  have hsub : (P : ℝ) * log2Hi D n1 n2 - Q * log3Lo D n1 n2 ≤
      ((P * log2Hi D n1 n2 - Q * log3Lo D n1 n2 : ℕ) : ℝ) := by
    have : P * log2Hi D n1 n2 ≤ (P * log2Hi D n1 n2 - Q * log3Lo D n1 n2) + Q * log3Lo D n1 n2 := by
      omega
    have h' : ((P * log2Hi D n1 n2 : ℕ) : ℝ) ≤
        ((P * log2Hi D n1 n2 - Q * log3Lo D n1 n2 : ℕ) : ℝ) + ((Q * log3Lo D n1 n2 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hupR : (R : ℝ) * ((P * log2Hi D n1 n2 - Q * log3Lo D n1 n2 : ℕ) : ℝ) < (10 : ℝ) ^ D := by
    exact_mod_cast hupN
  have h2 : (10 : ℝ) ^ D * ((P : ℝ) * Real.log 2 - Q * Real.log 3) ≤
      (P : ℝ) * log2Hi D n1 n2 - Q * log3Lo D n1 n2 := by
    nlinarith only [mul_le_mul_of_nonneg_left u2 hP, mul_le_mul_of_nonneg_left v1 hQ]
  have h3 : (10 : ℝ) ^ D * ((R : ℝ) * ((P : ℝ) * Real.log 2 - Q * Real.log 3)) < (10 : ℝ) ^ D * 1 := by
    calc (10 : ℝ) ^ D * ((R : ℝ) * ((P : ℝ) * Real.log 2 - Q * Real.log 3))
        = R * ((10 : ℝ) ^ D * ((P : ℝ) * Real.log 2 - Q * Real.log 3)) := by ring
      _ ≤ R * ((P * log2Hi D n1 n2 - Q * log3Lo D n1 n2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans hsub) hR
      _ < (10 : ℝ) ^ D := hupR
      _ = _ := (mul_one _).symm
  exact lt_of_mul_lt_mul_left h3 hT.le

/-- The closing condition of a one-sided window at the dyadic shell `F`: the T16 budget stays
below `Q₁ + (j + 1) Q₂` and `m R ≤ 2^F`. -/
def closesLocal (Q1 Q2 j R m F : ℕ) : Bool :=
  decide ((1953 * (F + 1) + 85020) * 15414 ^ m < (Q1 + (j + 1) * Q2) * (1000 * 10000 ^ m)) &&
    decide (m * R ≤ 2 ^ F)

/-- **Soundness of the local closing predicate.** If a certified one-sided window closes `m`
circuits at the shell `F`, no cycle with at most `m` circuits has its least valley in
`[2^F, 2^(F+1))`. -/
theorem t16_local_excludes_shell {D n1 n2 P1 Q1 P2 Q2 j R m F x : ℕ} {cs : List Circuit}
    (cert : oneSidedCheck D n1 n2 P1 Q1 P2 Q2 j R = true)
    (hc : closesLocal Q1 Q2 j R m F = true)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length ≤ m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v) (lo : 2 ^ F ≤ x) (hi : x < 2 ^ (F + 1)) :
    False := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  simp only [closesLocal, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hbudN, hmR⟩ := hc
  have hbudR : (1953 * ((F : ℝ) + 1) + 85020) * 15414 ^ m <
      ((Q1 : ℝ) + ((j : ℝ) + 1) * Q2) * (1000 * 10000 ^ m) := by exact_mod_cast hbudN
  have hbud' : (1953 * ((F : ℝ) + 1) + 85020) / 1000 * (15414 / 10000 : ℝ) ^ m <
      (Q1 : ℝ) + ((j : ℝ) + 1) * Q2 := by
    rw [div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    exact hbudR
  have hKr : (circuitOdds cs : ℝ) < (Q1 : ℝ) + ((j : ℝ) + 1) * Q2 :=
    ((t16_budget p).trans (shell_budget_mono hi len)).trans_lt hbud'
  have hKQ : circuitOdds cs < Q1 + (j + 1) * Q2 := by exact_mod_cast hKr
  obtain ⟨pos, _, high⟩ := circuit_log_gap p ne hx minv
  have hlen : 0 < cs.length := List.length_pos_of_ne_nil ne
  have hk : 0 < circuitOdds cs := lt_of_lt_of_le hlen p.count_bounds.1
  unfold logGap at pos high
  have win := two_log_one_sided_window cert (circuitSteps cs) (circuitOdds cs) hk hKQ pos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  rw [lt_div_iff₀ hxR] at high
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h1 : (x : ℝ) ≤ R * (cs.length : ℝ) := by
    nlinarith only [win, high, hRn, hxR, mul_le_mul_of_nonneg_left high.le hRn]
  have h2 : (x : ℝ) < R * (cs.length : ℝ) := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have := mul_lt_mul_of_pos_left high (show (0 : ℝ) < R by
        by_contra hcon
        have hR0 : (R : ℝ) = 0 := le_antisymm (not_lt.mp hcon) hRn
        rw [hR0] at win
        linarith)
      nlinarith only [win, this, h, hxR]
  have h3 : (R : ℝ) * cs.length ≤ 2 ^ F := by
    have hmR' : (m : ℝ) * R ≤ 2 ^ F := by exact_mod_cast hmR
    have hlen' : (cs.length : ℝ) ≤ m := by exact_mod_cast len
    nlinarith only [hmR', mul_le_mul_of_nonneg_right hlen' hRn]
  have lo' : (2 : ℝ) ^ F ≤ x := by exact_mod_cast lo
  linarith

/-- A positive form `S log 2 - K log 3` below the cycle gap `m / 2^F` of `m` circuits at the
floor `2^F`. -/
def SmallGap (S K m F : ℕ) : Prop :=
  0 < (S : ℝ) * Real.log 2 - K * Real.log 3 ∧
    (S : ℝ) * Real.log 2 - K * Real.log 3 < m / 2 ^ F

/-- A certified small positive form shows that a count is out of reach of *every* window at a
shell: if `smallFormCheck` holds with `2^F ≤ m R`, then `0 < P log 2 - Q log 3 < m / 2^F`. -/
theorem small_form_witness {D n1 n2 P Q R m F : ℕ} (h : smallFormCheck D n1 n2 P Q R = true)
    (hR : 2 ^ F ≤ m * R) : SmallGap P Q m F := by
  obtain ⟨hpos, hlt⟩ := small_form_of_check h
  refine ⟨hpos, ?_⟩
  have hRr : (2 : ℝ) ^ F ≤ m * R := by exact_mod_cast hR
  have hm : (0 : ℝ) < m := by
    have h0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, Nat.zero_mul] at hR
        exact absurd hR (not_le.mpr (by positivity))
      · exact h0
    exact_mod_cast h0
  rw [lt_div_iff₀ (by positivity)]
  calc ((P : ℝ) * Real.log 2 - Q * Real.log 3) * 2 ^ F
      ≤ ((P : ℝ) * Real.log 2 - Q * Real.log 3) * (m * R) :=
        mul_le_mul_of_nonneg_left hRr hpos.le
    _ = m * (R * ((P : ℝ) * Real.log 2 - Q * Real.log 3)) := by ring
    _ < m * 1 := mul_lt_mul_of_pos_left hlt hm
    _ = m := mul_one _

/-- **One-sided window at the floor `2^71`.** Every positive form `S log 2 - K log 3` with
`0 < K < 4640282259296926456` (about `2^62.0`) is at least `1 / 6592538796884170119`
(about `2^-62.5`). -/
theorem one_sided_window_71 (S K : ℕ) (hK : 0 < K) (hKQ : K < 4640282259296926456)
    (hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    1 ≤ (6592538796884170119 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  have cert : oneSidedCheck 80 90 66 630118245525664765 397560349370386783
      6724555128221608268 4242721909926539673 0 6592538796884170119 = true := by decide +kernel
  have h := two_log_one_sided_window cert S K hK (by norm_num; exact hKQ) hpos
  rwa [Nat.cast_ofNat] at h

/-- **One-sided window at the floor `2^100`.** Every positive form `S log 2 - K log 3` with
`0 < K < 8360810638231427833453149306` (about `2^92.8`) is at least
`1 / 7473217968876085168632088020` (about `2^-92.6`). -/
theorem one_sided_window_100 (S K : ℕ) (hK : 0 < K) (hKQ : K < 8360810638231427833453149306)
    (hpos : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    1 ≤ (7473217968876085168632088020 : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  have cert : oneSidedCheck 80 90 66 3864812267597295609689840565 2438425051595107335801557824
      4693379534815017050757210536 2961192793318160248825795741 1
      7473217968876085168632088020 = true := by decide +kernel
  have h := two_log_one_sided_window cert S K hK (by norm_num; exact hKQ) hpos
  rwa [Nat.cast_ofNat] at h

/-- **`86` circuits at the floor `2^71`.** No cycle with at most `86` circuits has its least
valley in `[2^71, 2^72)`. -/
theorem t16_local_shell_71 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (len : cs.length ≤ 86) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 71 ≤ x) (hi : x < 2 ^ 72) : False :=
  t16_local_excludes_shell (D := 80) (n1 := 90) (n2 := 66) (P1 := 630118245525664765)
    (Q1 := 397560349370386783) (P2 := 6724555128221608268) (Q2 := 4242721909926539673) (j := 0)
    (R := 6592538796884170119) (m := 86) (F := 71) (by decide +kernel) (by decide +kernel)
    p ne len minv lo hi

/-- **`135` circuits at the floor `2^100`.** No cycle with at most `135` circuits has its least
valley in `[2^100, 2^101)`. -/
theorem t16_local_shell_100 {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (len : cs.length ≤ 135) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (lo : 2 ^ 100 ≤ x) (hi : x < 2 ^ 101) : False :=
  t16_local_excludes_shell (D := 80) (n1 := 90) (n2 := 66) (P1 := 3864812267597295609689840565)
    (Q1 := 2438425051595107335801557824) (P2 := 4693379534815017050757210536)
    (Q2 := 2961192793318160248825795741) (j := 1) (R := 7473217968876085168632088020)
    (m := 135) (F := 100) (by decide +kernel) (by decide +kernel) p ne len minv lo hi

/-- `K` is inside the T16 budget of `m` circuits started at bit height `F`:
`K ≤ (1.953 F + 85.02) · 1.5414^m`, cleared of denominators. -/
def insideBudget16 (K m F : ℕ) : Bool :=
  decide (K * (1000 * 10000 ^ m) ≤ (1953 * F + 85020) * 15414 ^ m)

/-- **The local chain stops at `86` and `135`.** There are honest positive forms inside the T16
budget that are smaller than the cycle gap: with `K = 4640282259296926456` (inside the budget of
`87` circuits at height `71`) one has `0 < S log 2 - K log 3 < 87 / 2^71`, and with
`K = 8360810638231427833453149306` (inside the budget of `136` circuits at height `100`) one has
`0 < S log 2 - K log 3 < 136 / 2^100`.  No lower bound for the linear form can therefore close
`87` circuits at `2^71` or `136` at `2^100` from the T16 budget alone. -/
theorem t16_local_ceiling_witnesses :
    (insideBudget16 4640282259296926456 87 71 = true ∧
      SmallGap 7354673373747273033 4640282259296926456 87 71) ∧
    (insideBudget16 8360810638231427833453149306 136 100 = true ∧
      SmallGap 13251571337227329711204261637 8360810638231427833453149306 136 100) := by
  have c1 : smallFormCheck 80 90 66 7354673373747273033 4640282259296926456
      27140037257871524217 = true := by decide +kernel
  have c2 : smallFormCheck 80 90 66 13251571337227329711204261637 8360810638231427833453149306
      9320960295795804422769876511 = true := by decide +kernel
  have b1 : insideBudget16 4640282259296926456 87 71 = true := by decide +kernel
  have b2 : insideBudget16 8360810638231427833453149306 136 100 = true := by decide +kernel
  exact ⟨⟨b1, small_form_witness c1 (by norm_num)⟩, ⟨b2, small_form_witness c2 (by norm_num)⟩⟩

end OneSided

/-! ## Section 4: the pair-factor walls -/

section Walls

/-- **The amortized pair factor of the T16 chain.** The chain grows by at most `1.5414` per
circuit, i.e. by `1.5414² = 2.37591396` per two circuits: below T13's `2.4286`, T14's `2.4261`
and Wave 14D's wall `2.3958`, and above the second wall `2.1883`. -/
theorem t16_pair_factor :
    (15414 / 10000 : ℝ) ^ 2 = 237591396 / 100000000 ∧
    (15414 / 10000 : ℝ) ^ 2 < 23958 / 10000 ∧ (23958 / 10000 : ℝ) < 24261 / 10000 ∧
    (24261 / 10000 : ℝ) < 24286 / 10000 ∧ (21883 / 10000 : ℝ) < (15414 / 10000) ^ 2 := by
  norm_num

/-- The rate of the overlapping-window game at the moving-shift exponent `μ = 6.8` is
`δ (δ - (δ - 1) / μ)`, and the Lean base `1.5414²` dominates it. -/
theorem t16_game_rate_le :
    delta * (delta - (delta - 1) / (34 / 5)) ≤ (15414 / 10000 : ℝ) ^ 2 := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have h2 : delta ^ 2 ≤ (1584963 / 1000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) d2.le 2
  have e : delta * (delta - (delta - 1) / (34 / 5)) = delta ^ 2 * (29 / 34) + delta * (5 / 34) := by
    ring
  rw [e]
  norm_num at h2 ⊢
  linarith

/-- The old disjoint-pair factor at `μ = 6.8` (T14) really is above the wall: the T16 gain comes
from the overlapping windows, not from a new exponent. -/
theorem t14_disjoint_pair_factor_gt_wall :
    (23958 / 10000 : ℝ) < delta ^ 2 - (delta - 1) / (34 / 5) := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have h2 : (1584962 / 1000000 : ℝ) ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (by norm_num) d1.le 2
  norm_num at h2 ⊢
  linarith

private theorem wall_aux {L g num : ℝ} (hL : 0 < L) (hg : 0 < g)
    (h : g ≤ num / L) : L ≤ num / g := by
  rw [le_div_iff₀ hL] at h
  rw [le_div_iff₀ hg]
  linarith

/-- **Walls in the old disjoint-pair shape `δ² - (δ - 1)/μ`.** Reaching `2.3958` needs a
moving-shift exponent `μ ≤ 5.03`; reaching `2.1883` needs `μ ≤ 1.81`. -/
theorem disjoint_shape_walls {μ : ℝ} (hμ : 0 < μ) :
    (delta ^ 2 - (delta - 1) / μ ≤ 23958 / 10000 → μ ≤ 503 / 100) ∧
    (delta ^ 2 - (delta - 1) / μ ≤ 21883 / 10000 → μ ≤ 181 / 100) := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have h2 : (1584962 / 1000000 : ℝ) ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (by norm_num) d1.le 2
  norm_num at h2
  have hmono : (delta - 1) / μ ≤ (584963 / 1000000) / μ :=
    div_le_div_of_nonneg_right (by linarith) hμ.le
  constructor
  · intro h
    have h3 := wall_aux (g := 116304 / 1000000) (num := 584963 / 1000000) hμ
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith
  · intro h
    have h3 := wall_aux (g := 323804 / 1000000) (num := 584963 / 1000000) hμ
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith

/-- **Walls in the T16 shape `δ (δ - (δ - 1)/μ)`.** The first wall `2.3958` is reached for every
`μ ≤ 7.97` (so already by T13's `μ = 7`), but it needs `μ ≤ 7.98`; the second wall `2.1883`
needs `μ ≤ 2.87`, far below every exponent found by the Padé survey (about `5.2`). -/
theorem overlap_shape_walls {μ : ℝ} (hμ : 0 < μ) :
    (797 / 100 ≥ μ → delta * (delta - (delta - 1) / μ) ≤ 23958 / 10000) ∧
    (delta * (delta - (delta - 1) / μ) ≤ 23958 / 10000 → μ ≤ 798 / 100) ∧
    (delta * (delta - (delta - 1) / μ) ≤ 21883 / 10000 → μ ≤ 287 / 100) := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have h2 : (1584962 / 1000000 : ℝ) ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (by norm_num) d1.le 2
  have h2' : delta ^ 2 ≤ (1584963 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) d2.le 2
  norm_num at h2 h2'
  have e : delta * (delta - (delta - 1) / μ) = delta ^ 2 - (delta ^ 2 - delta) / μ := by
    field_simp
  have hup : (delta ^ 2 - delta) / μ ≤ (927146 / 1000000) / μ :=
    div_le_div_of_nonneg_right (by linarith) hμ.le
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hlo : (927140 / 1000000) / (797 / 100) ≤ (delta ^ 2 - delta) / μ := by
      rw [div_le_div_iff₀ (by norm_num) hμ]
      nlinarith
    rw [e]
    norm_num at hlo ⊢
    linarith
  · intro h
    rw [e] at h
    have h3 := wall_aux (g := 116304 / 1000000) (num := 927146 / 1000000) hμ
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith
  · intro h
    rw [e] at h
    have h3 := wall_aux (g := 323804 / 1000000) (num := 927146 / 1000000) hμ
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith

/-- **The overlapping-window game is tight.** The constraint system used by `potR_step` (edge
costs and one moving-shift window per consecutive pair) admits, from every height `h ≥ 416.6`, a
two-circuit period with cofactors `0, c'` that grows by `D (D - ε/μ)` with `D = 1.584963`,
`ε = 0.584962`, `μ = 6.8`: no potential argument on these constraints alone can beat the rate of
`t16_game_rate_le`.  This is a statement about the constraint system, not about actual
trajectories. -/
theorem overlap_game_tight {h : ℝ} (hh : 2083 / 5 ≤ h) :
    ∃ h' c' h'' : ℝ, 0 ≤ c' ∧ 2083 / 5 ≤ h'' ∧
      h' + 584962 / 1000000 * 0 + (1 - 1) ≤ 1584963 / 1000000 * h ∧
      h'' + 584962 / 1000000 * c' + (1 - 1) ≤ 1584963 / 1000000 * h' ∧
      h ≤ 2083 / 5 + 34 / 5 * max 0 c' ∧ h' ≤ 2083 / 5 + 34 / 5 * max c' 0 ∧
      1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) * h ≤ h'' := by
  have hc : (0 : ℝ) ≤ (1584963 / 1000000 * h - 2083 / 5) / (34 / 5) := by
    apply div_nonneg _ (by norm_num)
    linarith
  refine ⟨1584963 / 1000000 * h, (1584963 / 1000000 * h - 2083 / 5) / (34 / 5),
    1584963 / 1000000 * (1584963 / 1000000 * h) -
      584962 / 1000000 * ((1584963 / 1000000 * h - 2083 / 5) / (34 / 5)), hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · rw [max_eq_right hc]
    linarith
  · rw [max_eq_left hc]
    linarith
  · linarith

end Walls

/-! ## Section 5: T15's threshold with the exponent-one window as non-degeneracy input -/

section ThreeLog

open Collatz.Theory.ThreeLogZeroEstimateAndBaker Collatz.Theory.EffectiveLinearFormsAndPade

open private mono_le arith_count arith_theta arith_budget form_facts real_budget from
  Collatz.Theory.ThreeLogZeroEstimateAndBaker

/-- An exponent-one two-logarithm window: `|S log 2 - K log 3| ≥ 1 / (c K)` for `1 ≤ K ≤ N`. -/
def TwoLogWindow (c N : ℕ) : Prop :=
  ∀ S K : ℤ, 1 ≤ K → K ≤ (N : ℤ) →
    1 / ((c : ℝ) * K) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3|

/-- T13's sharp window `1 / (82 K)` through `10^105`. -/
theorem twoLogWindow_sharp : TwoLogWindow 82 (10 ^ 105) := by
  intro S K hK hmax
  rw [Nat.cast_pow, Nat.cast_ofNat] at hmax
  have h := two_log_window_sharp S K hK hmax
  rw [Nat.cast_ofNat]
  exact h

/-- T13's large window `1 / (12000 K)` through `10^3500`. -/
theorem twoLogWindow_large : TwoLogWindow 12000 (10 ^ 3500) := by
  intro S K hK hmax
  rw [Nat.cast_pow, Nat.cast_ofNat] at hmax
  have h := two_log_window_large S K hK hmax
  rw [Nat.cast_ofNat]
  exact h

/-- Inside a window, every integer form `a log 2 - b log 3` with `a ≠ 0`, `|b| ≤ A` is at least
`1 / (c A)`: exponent one in the level `A`, where T15 used `1 / (4 A⁹)`. -/
theorem two_log_int_lower_of_window {c N A : ℕ} (hw : TwoLogWindow c N) (hc : 2 ≤ c)
    (hA : 1 ≤ A) (hAN : A ≤ N) {a b : ℤ} (ha : a ≠ 0) (hb : |b| ≤ A) :
    1 / ((c : ℝ) * A) ≤ |(a : ℝ) * Real.log 2 - b * Real.log 3| := by
  wlog hpos : 0 < a generalizing a b
  · have h := this (a := -a) (b := -b) (neg_ne_zero.mpr ha) (by simpa using hb) (by omega)
    rwa [show ((-a : ℤ) : ℝ) * Real.log 2 - ((-b : ℤ) : ℝ) * Real.log 3 =
      -((a : ℝ) * Real.log 2 - b * Real.log 3) by push_cast; ring, abs_neg] at h
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hsmall : 1 / ((c : ℝ) * A) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rcases le_or_gt b 0 with hb0 | hb0
  · have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hpos
    have hb0' : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
    have h4 : Real.log 2 ≤ (a : ℝ) * Real.log 2 - b * Real.log 3 := by nlinarith
    exact hsmall.trans (hl2.trans (h4.trans (le_abs_self _)))
  · have hbA : b ≤ A := (le_abs_self _).trans hb
    have h := hw a b (by omega) (hbA.trans (by exact_mod_cast hAN))
    have hbR : (b : ℝ) ≤ A := by exact_mod_cast hbA
    have hb1 : (0 : ℝ) < b := by exact_mod_cast hb0
    refine le_trans ?_ h
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbR (by positivity))

/-- **Non-degeneracy from a window.** If `|m log 2 - k log 3| < H + 1` and `m > c A² (H + 3)`
with the level `A` inside a window `1 / (c K)`, there is no integer relation `a k + b = c' m`
with `|a|, |b|, |c'| ≤ A`.  T15's `noSmallRelation_of_form_bounded` needs `m > 4 A¹⁰ (H + 3)`. -/
theorem noSmallRelation_of_window {c N k m A H : ℕ} (hw : TwoLogWindow c N) (hc : 2 ≤ c)
    (hA : 1 ≤ A) (hAN : A ≤ N) (hm : c * A ^ 2 * (H + 3) < m)
    (hform : |(m : ℝ) * Real.log 2 - k * Real.log 3| < H + 1) : NoSmallRelation k m A := by
  intro a b c' ha hb hc'' hrel
  by_contra hne
  have hmA : A < m := by
    have h1 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h2 : A ^ 2 ≤ c * A ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : c * A ^ 2 ≤ c * A ^ 2 * (H + 3) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul, zero_add] at hrel
    by_cases hc0 : c' = 0
    · subst hc0
      simp only [zero_mul] at hrel
      exact hne ⟨rfl, hrel, rfl⟩
    · have h1 : (1 : ℤ) ≤ |c'| := Int.one_le_abs hc0
      have h2 : |b| = |c'| * m := by rw [hrel, abs_mul, Nat.abs_cast]
      have h3 : (m : ℤ) ≤ |b| := by rw [h2]; nlinarith
      have h4 : (A : ℤ) < m := by exact_mod_cast hmA
      linarith
  · have h1 := two_log_int_lower_of_window hw hc hA hAN (b := c') ha0 hc''
    have hr : (a : ℝ) * k + b = c' * m := by exact_mod_cast hrel
    have hid : (m : ℝ) * ((a : ℝ) * Real.log 2 - c' * Real.log 3) =
        a * ((m : ℝ) * Real.log 2 - k * Real.log 3) - b * Real.log 3 := by
      linear_combination Real.log 3 * hr
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have haA : |(a : ℝ)| ≤ A := by exact_mod_cast ha
    have hbA : |(b : ℝ)| ≤ A := by exact_mod_cast hb
    have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h5 : (m : ℝ) * |(a : ℝ) * Real.log 2 - c' * Real.log 3| ≤ A * (H + 3) := by
      rw [← abs_of_nonneg hm0, ← abs_mul, hid]
      calc |(a : ℝ) * ((m : ℝ) * Real.log 2 - k * Real.log 3) - b * Real.log 3|
          ≤ |(a : ℝ) * ((m : ℝ) * Real.log 2 - k * Real.log 3)| + |(b : ℝ) * Real.log 3| :=
            abs_sub _ _
        _ = |(a : ℝ)| * |(m : ℝ) * Real.log 2 - k * Real.log 3| + |(b : ℝ)| * Real.log 3 := by
            rw [abs_mul, abs_mul, abs_of_nonneg h3']
        _ ≤ A * (H + 1) + A * 2 :=
            add_le_add (mul_le_mul haA hform.le (abs_nonneg _) hA0.le)
              (mul_le_mul hbA h3 h3' hA0.le)
        _ = A * (H + 3) := by ring
    have hcA : (0 : ℝ) < (c : ℝ) * A := by positivity
    have h6 : (m : ℝ) / ((c : ℝ) * A) ≤ A * (H + 3) := by
      refine le_trans ?_ h5
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h1 hm0
    rw [div_le_iff₀ hcA] at h6
    have h7 : (m : ℝ) ≤ ((c * A ^ 2 * (H + 3) : ℕ) : ℝ) := by
      push_cast
      linarith
    have h8 : m ≤ c * A ^ 2 * (H + 3) := by exact_mod_cast h7
    omega

private theorem thr_facts_window {c m n H K₀ L ρ : ℕ} (hc : 82 ≤ c) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hthr : 8 * c * 450 ^ 8 * n ^ 24 * H ^ 9 < m)
    (hK : K₀ = 7000000 * n ^ 7 * H ^ 3) (hL : L = 2 * n ^ 2) (hρ : ρ = 450 * n ^ 3 * H) :
    200 ≤ n ∧ 450 ≤ ρ ∧ 2 ≤ L ∧ 0 < K₀ ∧ L ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ m ∧ (3 * ρ ^ 2) ^ 4 ≤ m ∧
      K₀ * (K₀ * L) ≤ 2 ^ n ∧ 2 * L * ρ ^ 2 ≤ m ∧
      c * (2 * (ρ ^ 2) ^ 2) ^ 2 * (H + 3) < m ∧ 3 * (H + 1) ≤ m := by
  have hH1 : 1 ≤ H := by omega
  have hthr0 : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 < m := by
    refine lt_of_le_of_lt ?_ hthr
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero, Nat.lt_one_iff] at hmn
    omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hbase : ∀ a, a ≤ n → 656 * 450 ^ 8 * a ^ 24 * 4 ^ 9 ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 :=
    fun a ha => Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 24))
      (Nat.pow_le_pow_left hH 9)
  have hn97 : 97 ≤ n := by
    by_contra hcon
    have h1 : (2 : ℕ) ^ n ≤ 2 ^ 96 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ 96 ≤ 656 * 450 ^ 8 * 1 ^ 24 * 4 ^ 9 := by norm_num
    exact absurd (lt_of_le_of_lt ((h2.trans (hbase 1 hn1)).trans hthr0.le) hmn) (not_lt.mpr h1)
  have hn200 : 200 ≤ n := by
    by_contra hcon
    have h1 : (2 : ℕ) ^ n ≤ 2 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ 200 ≤ 656 * 450 ^ 8 * 97 ^ 24 * 4 ^ 9 := by norm_num
    exact absurd (lt_of_le_of_lt ((h2.trans (hbase 97 hn97)).trans hthr0.le) hmn) (not_lt.mpr h1)
  have hν_eq : ρ ^ 2 = 450 ^ 2 * n ^ 6 * H ^ 2 := by rw [hρ]; ring
  refine ⟨hn200, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ]
    calc 450 = 450 * 1 * 1 := by norm_num
      _ ≤ 450 * n ^ 3 * H := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hn1)) hH1
  · rw [hL]
    have := Nat.one_le_pow 2 n hn1
    omega
  · rw [hK]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  · rw [hL, hν_eq]
    calc 2 * n ^ 2 = 2 * n ^ 2 * H ^ 0 := by ring
      _ ≤ 450 ^ 2 * n ^ 6 * H ^ 2 := mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
  · have h1 : ρ ^ 2 ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      rw [hν_eq]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans hthr0.le
  · have h2 : (3 * ρ ^ 2) ^ 4 ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      rw [show (3 * ρ ^ 2) ^ 4 = 81 * 450 ^ 8 * n ^ 24 * H ^ 8 by rw [hρ]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans hthr0.le
  · have h1 : K₀ * (K₀ * L) ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      rw [show K₀ * (K₀ * L) = 2 * 7000000 ^ 2 * n ^ 16 * H ^ 6 by rw [hK, hL]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact (h1.trans hthr0.le).trans hmn.le
  · have h2 : 2 * L * ρ ^ 2 ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      rw [show 2 * L * ρ ^ 2 = 4 * 450 ^ 2 * n ^ 8 * H ^ 2 by rw [hL, hρ]; ring]
      exact mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    exact h2.trans hthr0.le
  · have h1 : c * (2 * (ρ ^ 2) ^ 2) ^ 2 * (H + 3) ≤ c * (2 * (ρ ^ 2) ^ 2) ^ 2 * (2 * H) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : c * (2 * (ρ ^ 2) ^ 2) ^ 2 * (2 * H) = 8 * c * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      rw [hρ]; ring
    exact lt_of_le_of_lt (h1.trans h2.le) hthr
  · have h2 : 6 * H ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := by
      calc 6 * H = 6 * n ^ 0 * H ^ 1 := by ring
        _ ≤ _ := mono_le hn1 hH1 (by norm_num) (by norm_num) (by norm_num)
    omega

/-- **T15's three-logarithm bound with a collapsed threshold.** Let `1 / (c K)` be a
two-logarithm window through `N` with `c ≥ 82`.  Let `d, e ≥ 1` be at most `2^H` with `H ≥ 4`,
let `m < 2^n` with the level `2 (450 n³ H)⁴ ≤ N` inside the window, and
`m > 8 c · 450⁸ · n²⁴ · H⁹`.  Then for every `k`
`|m log 2 + log e - k log 3 - log d| ≥ 2^(-42000000 n⁸ H³)`.
The conclusion is T15's; the threshold `8192 · 450⁴⁰ · n¹²⁰ · H⁴¹` is replaced by
`8 c · 450⁸ · n²⁴ · H⁹`. -/
theorem three_log_baker_of_window {c N d e k m n H : ℕ} (hw : TwoLogWindow c N) (hc : 82 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H)
    (hmn : m < 2 ^ n) (hlevel : 2 * (450 * n ^ 3 * H) ^ 4 ≤ N)
    (hthr : 8 * c * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
  rcases lt_or_ge |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| 1
    with hsmall | hbig
  swap
  · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hbig
  have hH1 : 1 ≤ H := by omega
  -- the parameters (T15's)
  obtain ⟨K₀', hK'⟩ : ∃ x : ℕ, x = 3500000 * n ^ 7 * H ^ 3 := ⟨_, rfl⟩
  obtain ⟨K₀, hK⟩ : ∃ x : ℕ, x = 7000000 * n ^ 7 * H ^ 3 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℕ, x = 2 * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ x : ℕ, x = 450 * n ^ 3 * H := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x : ℕ, x = 2 * n * K₀ := ⟨_, rfl⟩
  have hKK : K₀ = 2 * K₀' := by rw [hK, hK']; ring
  obtain ⟨hn200, hρ450, hL2, hK1, hLν, t4, t1', t2, t3', t5, t6⟩ :=
    thr_facts_window hc hH hmn hthr hK hL hρ
  have hn1 : 1 ≤ n := by omega
  have hρ1 : 1 ≤ ρ := by omega
  have hν4 : 4 ≤ ρ ^ 2 := by nlinarith
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℕ, x + 1 = ρ ^ 2 := ⟨ρ ^ 2 - 1, by omega⟩
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℕ, x + 2 = ρ ^ 2 + L := ⟨ρ ^ 2 + L - 2, by omega⟩
  obtain ⟨Rs, hRs⟩ : ∃ x : ℕ, x = R₁ + R₂ := ⟨_, rfl⟩
  have t1 : Rs ^ 4 ≤ 2 ^ n :=
    ((Nat.pow_le_pow_left (show Rs ≤ 3 * ρ ^ 2 by omega) 4).trans t1').trans hmn.le
  have t3 : 2 * L * R₂ ≤ m := (Nat.mul_le_mul_left _ (show R₂ ≤ ρ ^ 2 by omega)).trans t3'
  obtain ⟨hform, hkm, hlogsum⟩ := form_facts hd he hdH heH hH t6 hsmall
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  -- non-degeneracy from the window, and the zero estimate
  have hlev : 2 * (ρ ^ 2) ^ 2 ≤ N := by
    have e : 2 * (ρ ^ 2) ^ 2 = 2 * (450 * n ^ 3 * H) ^ 4 := by rw [hρ]; ring
    rw [e]
    exact hlevel
  have hND : NoSmallRelation k m (2 * (ρ ^ 2) ^ 2) :=
    noSmallRelation_of_window hw (by omega) (by nlinarith) hlev t5 hform
  have hz : ThreeLogZeroEstimate 3 ((e : ℚ) / d) 2 (-(k : ℤ)) 1 m K₀ K₀ L R₁ R₂ R₂ :=
    threeLogZeroEstimate_collatz (ν := ρ ^ 2) (Θ := 2 * ρ ^ 3 + 2 * ρ) hd he t4 (by omega)
      (by omega) (by omega) (arith_theta hρ1) hND (arith_count hn1 hH1 hK hL hρ)
  -- the analytic budget (T15's)
  have hRsR : (Rs : ℝ) = R₁ + R₂ := by rw [hRs]; push_cast; ring
  have hR₂R₁ : (R₂ : ℝ) ≤ R₁ := by
    have : R₂ ≤ R₁ := by omega
    exact_mod_cast this
  have hR₂0 : (0 : ℝ) ≤ R₂ := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hRad1 : (1 : ℝ) ≤ 8 * m * Rs := by
    have h2 : (1 : ℝ) ≤ Rs := by exact_mod_cast (show 1 ≤ Rs by omega)
    have h3 : (1 : ℝ) * 1 ≤ m * Rs := mul_le_mul hm1 h2 zero_le_one hmR.le
    linarith
  have hu : (R₁ : ℝ) * m + R₂ * k ≤ 1 / 8 * (8 * m * Rs) := by
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have h1 : (R₂ : ℝ) * k ≤ R₂ * m := mul_le_mul_of_nonneg_left hk' hR₂0
    rw [hRsR]
    linarith
  have hv : (R₂ : ℝ) * m + R₂ ≤ 1 / 8 * (8 * m * Rs) := by
    have h2 : (R₂ : ℝ) * 1 ≤ R₁ * m := mul_le_mul hR₂R₁ hm1 zero_le_one (hR₂0.trans hR₂R₁)
    rw [hRsR]
    linarith
  have hN0 : 0 < K₀ * (K₀ * L) := Nat.mul_pos hK1 (Nat.mul_pos hK1 (by omega))
  have hW2 : W ^ 2 = 2 * (K₀ * (K₀ * L)) := by rw [hW, hL]; ring
  have hlt : n + (1 + (5 * n + 12) * K₀' + 3 * (4 * L * H * Rs)) + H * R₂ * L < 2 * W - 6 := by
    rw [hW, hKK]
    exact arith_budget (ν := ρ ^ 2) hn200 hH1 hK' hL (by rw [hρ]) (by omega) (by omega)
  have hbudget := real_budget (d := d) (e := e) (R₂ := R₂) hdH hm0 hmn.le hlogsum hKK hN0 t2 t1
    hW2 hlt
  have hfin := three_log_collatz_of_zero_estimate (K₁ := K₀) (K₂ := K₀) (L := L) (R₁ := R₁)
    (R₂ := R₂) (R₃ := R₂) (W := W) (k := k) hd he hm0 (q := 1 / 8) (Rad := 8 * m * Rs)
    (by norm_num) (by norm_num) hRad1 hu hv hz hbudget
  have hLR : (0 : ℝ) < 2 * L * R₂ := by
    have h1 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h2 : (0 : ℝ) < R₂ := by exact_mod_cast (show 0 < R₂ by omega)
    positivity
  have hmge : (2 * L * R₂ : ℝ) ≤ m := by exact_mod_cast t3
  have h8 : (0 : ℝ) < (1 / 8) ^ W := by positivity
  have hres : (1 / 8 : ℝ) ^ W <
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| := by
    have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmge h8.le) hfin
    rw [mul_comm ((1 / 8 : ℝ) ^ W)] at h1
    exact lt_of_mul_lt_mul_left h1 hLR.le
  have hexpo : 42000000 * n ^ 8 * H ^ 3 = 3 * W := by rw [hW, hK]; ring
  rw [hexpo, pow_mul, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
  exact hres.le

/-- **Collapsed threshold, sharp window.** For levels `2 (450 n³ H)⁴ ≤ 10^105` (for `H = 4`:
every bit length `n ≤ 43633829`) T15's bound holds as soon as `m > 656 · 450⁸ · n²⁴ · H⁹`. -/
theorem three_log_baker_window_sharp {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : 2 * (450 * n ^ 3 * H) ^ 4 ≤ 10 ^ 105)
    (hthr : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_of_window twoLogWindow_sharp le_rfl hd he hdH heH hH hmn hlevel
    (lt_of_eq_of_lt (by ring) hthr)

/-- **Collapsed threshold, large window.** For levels `2 (450 n³ H)⁴ ≤ 10^3500` T15's bound
holds as soon as `m > 96000 · 450⁸ · n²⁴ · H⁹`. -/
theorem three_log_baker_window_large {d e k m n H : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdH : d ≤ 2 ^ H) (heH : e ≤ 2 ^ H) (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hlevel : 2 * (450 * n ^ 3 * H) ^ 4 ≤ 10 ^ 3500)
    (hthr : 96000 * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) ≤
      |(m : ℝ) * Real.log 2 + Real.log e - k * Real.log 3 - Real.log d| :=
  three_log_baker_of_window twoLogWindow_large (by norm_num) hd he hdH heH hH hmn hlevel
    (lt_of_eq_of_lt (by ring) hthr)

/-- **First admissible bit length, `H = 4`.** T15's threshold admits an `m < 2^n` only from
`n = 1740` on; the collapsed threshold admits one from `n = 295` on (and the level at `n = 295`
is inside the sharp window). -/
theorem t16_first_bit_length :
    ((∀ n < 295, 2 ^ n ≤ 656 * 450 ^ 8 * n ^ 24 * 4 ^ 9 + 1) ∧
      656 * 450 ^ 8 * 295 ^ 24 * 4 ^ 9 + 1 < 2 ^ 295 ∧
      2 * (450 * 295 ^ 3 * 4) ^ 4 ≤ 10 ^ 105) ∧
    ((∀ n < 1740, 2 ^ n ≤ 8192 * 450 ^ 40 * n ^ 120 * 4 ^ 41 + 1) ∧
      8192 * 450 ^ 40 * 1740 ^ 120 * 4 ^ 41 + 1 < 2 ^ 1740) := by
  decide +kernel

end ThreeLog

end Collatz.Theory.PrimeCancellationPadeAndPairWall

/-! ## Axiom audit: every public theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. -/

#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.potR_step
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.potR_next
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.potR_le
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.potR_ge_rise
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.delta_enclosure_six
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.bitHeight_nonneg_t16
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.edge_cost_rational
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.circuit_window_frac
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.pot_step
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.pot_next
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.rise_le_pot
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.pot_nonneg
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.overlap_chain
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_budget
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_window_chain
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.closes16_sound
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.budget16Le_sound
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.shell_budget_mono
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_window_excludes_shell
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_exact_ceilings
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_strictly_more_circuits
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_dominates_t13_t14
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_shell_71
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_shell_100
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.closes16_succ
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.closes16_mono
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.budget16Le_anti
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_window_ceiling_71
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_window_ceiling_100
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.one_sided_best_approx
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.two_log_one_sided_window
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.small_form_of_check
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_local_excludes_shell
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.small_form_witness
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.one_sided_window_71
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.one_sided_window_100
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_local_shell_71
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_local_shell_100
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_local_ceiling_witnesses
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_pair_factor
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_game_rate_le
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t14_disjoint_pair_factor_gt_wall
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.disjoint_shape_walls
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.overlap_shape_walls
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.overlap_game_tight
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.twoLogWindow_sharp
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.twoLogWindow_large
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.two_log_int_lower_of_window
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.noSmallRelation_of_window
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.three_log_baker_of_window
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.three_log_baker_window_sharp
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.three_log_baker_window_large
#print axioms Collatz.Theory.PrimeCancellationPadeAndPairWall.t16_first_bit_length
