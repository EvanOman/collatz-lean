import Collatz.Theory.CobhamTheorem
import Collatz.Theory.SymmetricPadeAndThreeVarDet
import Collatz.Wave13.Wave13RedTeam
import Collatz.Wave14.GlobalResidueObstructions
import Collatz.Wave14.ThreeCircuitCouplingAndSeventyTwo
import Collatz.Wave14.SignSensitiveBackwardTree

/-!
# Wave 14D (Red-Team): three strikes on Wave 14

## Strike 1 — the CRT quotient-gap filter (14H) and the single-perturbation mechanism (14A)

* `crt_filter_reach`, `crt_corridor_pass`: the below-`crtMinQ` test `F(σw) < crtMinQ · D` can
  fire only when `3^(K - k₀) < 5 D`; it is blind whenever `5 D ≤ 3^(K - k₀)`.
* `valley_mod_gap_iff_not_dvd`: for a valid positive-sign word, the full hypothesis of
  `no_cycle_of_valley_mod_gap` (below the minimum, or inside an open CRT lattice interval) is
  equivalent to `D ∤ F(w)`. The lattice excludes nothing beyond exact non-divisibility.
* `Strip`, `Flat`, `Primitive`, `flat_valid`, `flat_odds_le`, `fallSum_ge_of_prefix_ratio`,
  `flat_rotation_prefix`, `flat_rotation_quotient`, `flat_passes_crt_min`,
  `flat_exceeds_raw_floor`, `flat_exists`, `flat_primitive`: words over `{(1,1), (2,1)}` whose
  prefixes stay in the strip `8/9 < 2^S / 3^K ≤ 4/3` exist at every strip signature, are
  primitive, and satisfy `8 m D ≤ 9 F(σw)` at every rotation.
* `cutDen_mod_prime_eq_one`, `strip_congruence_points`, `crt_gap_filter_systematic_failure`,
  `crt_gap_filter_failure_census_primes`: for every `L`, `C`, `N` a primitive valid word with at
  least `N` circuits, `C D < 3^K`, `D ≡ 1 (mod p)` for every prime `p ≥ 5` with `(p-1) ∣ L`, and
  at every rotation `F(σw) > 4563410945 · D` and `F(σw) ≥ crtMinQ · D`.
* `defectZ`, `defectZ_append`, `defectZ_ones`, `defectZ_singleton`, `defectZ_ones_append`,
  `defectZ_append_ones`, `two_perturbation_defect`, `cycle_defect`, `block_start_defect_ge`,
  `two_perturbation_sign_dichotomy_breaks`: the defect `F - 2 D` is a cocycle vanishing on
  trivial blocks; with two perturbations of opposite defect sign the sign argument of
  `single_perturbation_no_cycle` no longer closes, while the size constraint at a block start
  survives.

## Strike 2 — automaticity (14G, Cobham) and backward-tree invariants (14B)

* `collatzInd_eq_true_iff`, `conjecture_iff_collatzInd`: `collatzInd` is the indicator of the
  frozen `Collatz.Conjecture` predicate, so `conjecture_iff_kAutomatic_unconditional` is about
  the frozen statement. `isKAutomatic_one`, `isKAutomatic_zero`: bases `0` and `1` are vacuous,
  and the theorem correctly requires `k ≥ 2`. `kAutomatic_iff_trivial_indicator`: an automaton
  for `Basin(1)` exists iff it is the positivity indicator.
* `counterexample_meets_every_progression`, `ultimatelyPeriodic_congr`,
  `periodic_classifier_cannot_separate_minus`,
  `periodic_classifier_cannot_separate_counterexample`,
  `symmetric_classifier_const_on_multiples`, `symmetric_classifier_cannot_separate_minus`,
  `minus_basin_separator_not_automatic`,
  `symmetric_classifier_cannot_separate_counterexample`, `collatzInd_multiples_automatic_iff`:
  no residue classifier, and no automatic classifier with one dilation symmetry, separates the
  `5`-basin of `3n - 1` from the `17`-basin, or a counterexample from `Basin(1)`, on any
  progression (of multiples, for the automatic case).
* `isKAutomatic_mod`, `scaled_root_tree_iff`, `rootInd`, `scaled_root_basin_automatic_iff`,
  `scaled_root_not_coalescing`, `three_n_plus_d_instances`: inside `3n + d` the root `d` has
  the `3n + 1` root tree and the same automaticity equivalence, in a system that does not
  coalesce.
* `graft`, `graft_of_ne`, `graft_fixed`, `le_two_pow_of_reaches_one`, `graft_root_tree_iff`,
  `finite_depth_root_tree_blind`, `positivity_block_is_label_dependent`: every invariant of the
  depth-`D` root tree is shared by a map with a foreign cycle above any bound.

## Strike 3 — the `6.8` moving shift and the three-logarithm route (T14)

* `t14_window_chain`, `closesLin14`, `budgetLe14`, `closesLin14_sound`, `budgetLe14_sound`,
  `t14_window_excludes_shell`, `t14_exact_ceilings`, `t14_no_gain_below_163`,
  `t14_first_gain_and_loss`, `t14_loss_floors`: the chain `1/(82 K)` ∘
  `K ≤ 44 m h (√2.4261)^m` closes 64 circuits at `2^71` and 106 at `2^100`, the T13 counts; it
  never beats T13 below `2^163` and loses one circuit at `2^36`, `2^44`, `2^61`, `2^84`, `2^99`.
* `schwarzExponent₂_le`, `three_log_budget_shape`, `three_log_bound_height_exponent`,
  `zeroEstimate_column_count`, `three_log_height_exponent_wall`,
  `three_log_height_exponent_wall_large`, `three_log_R₃_pos`,
  `three_log_no_gain_over_pair_wall`: the hypotheses of
  `three_log_collatz_of_zero_estimate` force `L ≥ 3`, `R₂ ≥ 5`, and a bound that decays like
  `d^(-R₂ L)` with `R₂ L ≥ 15` (`R₂ L ≥ 405` once the coefficient `k` is at least `100`), which
  is on the no-gain side of `matveev_shape_no_gain` (`κ ≥ 12`).
-/

set_option maxRecDepth 65536

namespace Collatz.Wave14D

section Strike1

open Collatz.Theory Collatz.Wave11.ArchimedeanSignAndPadicBaker
open Collatz.Wave12.RedTeam Collatz.Wave13A Collatz.Wave14A Collatz.Wave14H

/-! ## Strike 1a — the exact reach of the CRT quotient-gap filter -/

section FilterReach

/-- The first summand of the fall-sum: `3^(K - k₀) 2^k₀ ≤ F(w)`. -/
theorem fallSum_ge_first_term (c : Circuit) (rest : List Circuit) (hl : 0 < c.fall) :
    3 ^ circuitOdds rest * 2 ^ c.rise ≤ circuitFallSum (c :: rest) := by
  simp only [circuitFallSum]
  have h2 : 2 ^ 1 ≤ 2 ^ c.fall := Nat.pow_le_pow_right (by decide) hl
  have h1 : 1 ≤ 2 ^ c.fall - 1 := by omega
  calc 3 ^ circuitOdds rest * 2 ^ c.rise = 3 ^ circuitOdds rest * 2 ^ c.rise * 1 := by ring
    _ ≤ 3 ^ circuitOdds rest * 2 ^ c.rise * (2 ^ c.fall - 1) := Nat.mul_le_mul_left _ h1
    _ ≤ _ := Nat.le_add_right _ _

/-- The CRT minimum quotient never exceeds `5 · 2^k₀`. -/
theorem crtMinQ_le (k l : ℕ) : crtMinQ k l ≤ 5 * 2 ^ k := by
  unfold crtMinQ
  split_ifs <;> omega

/-- **Exact reach of Wave 14H's below-`crtMinQ` filter.** If the filter fires at a cut, then
`3^(K - k₀) < 5 (2^S - 3^K)`: the determinant is at least a fifth of `3^K / 3^k₀`. The filter
is therefore blind to every word with `5 · 3^k₀ · (2^S - 3^K) ≤ 3^K` at each cut. -/
theorem crt_filter_reach {c₀ : Circuit} {rest : List Circuit} {l : ℕ} (hl0 : 0 < c₀.fall)
    (h : circuitFallSum (c₀ :: rest) < crtMinQ c₀.rise l * cutDen (c₀ :: rest)) :
    3 ^ circuitOdds rest < 5 * cutDen (c₀ :: rest) := by
  have h1 := fallSum_ge_first_term c₀ rest hl0
  have h3 : circuitFallSum (c₀ :: rest) < 5 * 2 ^ c₀.rise * cutDen (c₀ :: rest) :=
    lt_of_lt_of_le h (Nat.mul_le_mul_right _ (crtMinQ_le c₀.rise l))
  have h4 : 3 ^ circuitOdds rest * 2 ^ c₀.rise < 5 * cutDen (c₀ :: rest) * 2 ^ c₀.rise := by
    calc 3 ^ circuitOdds rest * 2 ^ c₀.rise ≤ circuitFallSum (c₀ :: rest) := h1
      _ < 5 * 2 ^ c₀.rise * cutDen (c₀ :: rest) := h3
      _ = 5 * cutDen (c₀ :: rest) * 2 ^ c₀.rise := by ring
  exact Nat.lt_of_mul_lt_mul_right h4

/-- **The convergent-close corridor.** Whenever `5 (2^S - 3^K) ≤ 3^(K - k₀)` the below-`crtMinQ`
inequality fails at that cut, for every last fall. -/
theorem crt_corridor_pass {c₀ : Circuit} {rest : List Circuit} (l : ℕ) (hl0 : 0 < c₀.fall)
    (h : 5 * cutDen (c₀ :: rest) ≤ 3 ^ circuitOdds rest) :
    crtMinQ c₀.rise l * cutDen (c₀ :: rest) ≤ circuitFallSum (c₀ :: rest) := by
  by_contra hlt
  exact absurd (crt_filter_reach (l := l) hl0 (not_le.mp hlt)) (not_lt.mpr h)

/-- **The full CRT interval filter is the divisibility test.** For a valid positive-sign word
the hypothesis of `no_cycle_of_valley_mod_gap` (below `crtMinQ`, or strictly inside an open CRT
lattice interval) holds **iff** `2^S - 3^K ∤ F(w)`. The CRT lattice adds no exclusion beyond
exact non-divisibility. -/
theorem valley_mod_gap_iff_not_dvd {c₀ c_last : Circuit} {rest p : List Circuit}
    (hlast : c₀ :: rest = p ++ [c_last]) (v : ValidWord (c₀ :: rest))
    (hlt : 3 ^ circuitOdds (c₀ :: rest) < 2 ^ circuitSteps (c₀ :: rest)) :
    (circuitFallSum (c₀ :: rest) < crtMinQ c₀.rise c_last.fall * cutDen (c₀ :: rest) ∨
      ∃ t : ℕ,
        (crtMinQ c₀.rise c_last.fall + t * crtStep c₀.rise) * cutDen (c₀ :: rest) <
          circuitFallSum (c₀ :: rest) ∧
        circuitFallSum (c₀ :: rest) <
          (crtMinQ c₀.rise c_last.fall + (t + 1) * crtStep c₀.rise) * cutDen (c₀ :: rest)) ↔
      ¬ cutDen (c₀ :: rest) ∣ circuitFallSum (c₀ :: rest) := by
  constructor
  · intro hgap hdvd
    exact no_cycle_of_valley_mod_gap hlast hgap
      ((circuit_cycle_iff_cut_dvd v (by simp) hlt).mpr hdvd)
  · intro hnd
    set D := cutDen (c₀ :: rest) with hD
    set F := circuitFallSum (c₀ :: rest) with hF
    set q0 := crtMinQ c₀.rise c_last.fall with hq0
    set st := crtStep c₀.rise with hst
    have hDpos : 0 < D := by rw [hD]; unfold cutDen; omega
    have hstpos : 0 < st := by rw [hst]; unfold crtStep; positivity
    have hmod : 0 < F % D := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hdm := Nat.div_add_mod F D
    have hml := Nat.mod_lt F hDpos
    have hlo : (F / D) * D < F := by rw [Nat.mul_comm]; omega
    have hhi : F < (F / D + 1) * D := by rw [Nat.add_mul, Nat.mul_comm (F / D) D]; omega
    rcases Nat.lt_or_ge (F / D) q0 with hq | hq
    · left
      exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right D hq)
    · right
      refine ⟨(F / D - q0) / st, ?_, ?_⟩
      · refine lt_of_le_of_lt (Nat.mul_le_mul_right D ?_) hlo
        have := Nat.div_mul_le_self (F / D - q0) st
        omega
      · refine lt_of_lt_of_le hhi (Nat.mul_le_mul_right D ?_)
        have h1 := Nat.div_add_mod (F / D - q0) st
        have h2 := Nat.mod_lt (F / D - q0) hstpos
        have h3 : ((F / D - q0) / st + 1) * st = st * ((F / D - q0) / st) + st := by ring
        omega

end FilterReach

/-! ## Strike 1b — the flat family: every rotation passes the filter -/

section FlatFamily

/-- The strip `8/9 < 2^S / 3^K ≤ 4/3` around the line `S = K log₂ 3`. -/
def Strip (K S : ℕ) : Prop := 8 * 3 ^ K < 9 * 2 ^ S ∧ 3 * 2 ^ S ≤ 4 * 3 ^ K

/-- A flat word: circuits `(1,1)` and `(2,1)` only, with every prefix inside the strip. -/
def Flat (w : List Circuit) : Prop :=
  (∀ c ∈ w, c = (⟨1, 1⟩ : Circuit) ∨ c = (⟨2, 1⟩ : Circuit)) ∧
    ∀ a b, w = a ++ b → Strip (circuitOdds a) (circuitSteps a)

/-- A word that is not a proper power. -/
def Primitive (w : List Circuit) : Prop := ¬ ∃ u r, 2 ≤ r ∧ w = wordPow u r

theorem flat_valid {w : List Circuit} (h : Flat w) : ValidWord w := by
  intro c hc
  rcases h.1 c hc with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem flat_odds_le {w : List Circuit} (h : ∀ c ∈ w, c = (⟨1, 1⟩ : Circuit) ∨ c = (⟨2, 1⟩ : Circuit)) :
    circuitOdds w ≤ 2 * w.length := by
  induction w with
  | nil => simp [circuitOdds]
  | cons c w ih =>
    have hc := h c (by simp)
    have := ih (fun c' hc' => h c' (by simp [hc']))
    have ho : circuitOdds (c :: w) = c.rise + circuitOdds w := rfl
    rw [ho, List.length_cons]
    rcases hc with rfl | rfl <;> simp only <;> omega

/-- **Prefix ratios control the fall-sum.** If every circuit has rise at most two and every
prefix `a` has `2 · 3^K(a) ≤ 3 · 2^S(a)`, then `8 m 3^K ≤ 27 F(w)` with `m` the circuit count. -/
theorem fallSum_ge_of_prefix_ratio (w : List Circuit)
    (hc : ∀ c ∈ w, 0 < c.fall ∧ 0 < c.rise ∧ c.rise ≤ 2)
    (hp : ∀ a b, w = a ++ b → 2 * 3 ^ circuitOdds a ≤ 3 * 2 ^ circuitSteps a) :
    8 * w.length * 3 ^ circuitOdds w ≤ 27 * circuitFallSum w := by
  induction w using List.reverseRecOn with
  | nil => simp [circuitFallSum]
  | append_singleton p c ih =>
    have ih' := ih (fun c' hc' => hc c' (by simp [hc']))
      (fun a b hab => hp a (b ++ [c]) (by rw [hab, List.append_assoc]))
    obtain ⟨hl, hk0, hk2⟩ := hc c (by simp)
    have hpre := hp p [c] rfl
    obtain ⟨k, l⟩ := c
    simp only at hl hk0 hk2
    rw [fallSum_append, odds_append, fallSum_singleton, odds_singleton, List.length_append,
      List.length_singleton, pow_add]
    have h2l : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
    have hl1 : 1 ≤ 2 ^ l - 1 := by omega
    have hk : 8 * 3 ^ k ≤ 18 * 2 ^ k := by
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> norm_num
    set A := 3 ^ circuitOdds p
    set B := 2 ^ circuitSteps p
    set Fp := circuitFallSum p
    have e1 : 8 * A * 3 ^ k ≤ 27 * (B * (2 ^ k * (2 ^ l - 1))) := by
      calc 8 * A * 3 ^ k = A * (8 * 3 ^ k) := by ring
        _ ≤ A * (18 * 2 ^ k) := Nat.mul_le_mul_left _ hk
        _ = 9 * (2 * A) * 2 ^ k := by ring
        _ ≤ 9 * (3 * B) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpre)
        _ = 27 * (B * (2 ^ k * 1)) := by ring
        _ ≤ 27 * (B * (2 ^ k * (2 ^ l - 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl1))
    calc 8 * (p.length + 1) * (A * 3 ^ k)
        = 3 ^ k * (8 * p.length * A) + 8 * A * 3 ^ k := by ring
      _ ≤ 3 ^ k * (27 * Fp) + 27 * (B * (2 ^ k * (2 ^ l - 1))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih') e1
      _ = 27 * (3 ^ k * Fp + B * (2 ^ k * (2 ^ l - 1))) := by ring

private theorem ratio_cancel₁ {X Y U V : ℕ} (h1 : 8 * (X * Y) < 9 * (U * V))
    (h2 : 3 * U ≤ 4 * X) : 2 * Y ≤ 3 * V := by
  by_contra hcon
  have h3 : 3 * V < 2 * Y := not_le.mp hcon
  have h4 : 27 * (U * V) ≤ 18 * (U * Y) := by nlinarith
  have h5 : 18 * (U * Y) ≤ 24 * (X * Y) := by nlinarith
  omega

private theorem ratio_cancel₂ {X Y U V : ℕ} (h1 : X * Y < U * V)
    (h2 : 3 * U ≤ 4 * X) : 3 * Y < 4 * V := by
  by_contra hcon
  have h3 : 4 * V ≤ 3 * Y := not_lt.mp hcon
  have h4 : 3 * (U * V) ≤ 4 * (X * V) := by nlinarith
  have h5 : 4 * (X * V) ≤ 3 * (X * Y) := by nlinarith
  omega

/-- Every prefix of every rotation of a flat positive-sign word has ratio at least `2/3`. -/
theorem flat_rotation_prefix {a b : List Circuit} (h : Flat (a ++ b))
    (hlt : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b)) (p q : List Circuit)
    (hpq : b ++ a = p ++ q) : 2 * 3 ^ circuitOdds p ≤ 3 * 2 ^ circuitSteps p := by
  have hsa := (h.2 a b rfl).2
  rw [odds_append, steps_append, pow_add, pow_add] at hlt
  rcases List.append_eq_append_iff.mp hpq with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · -- `p = b ++ a'`, `a = a' ++ q`
    have hsa' := (h.2 a' (q ++ b) (by simp)).1
    have h3 : 3 * 3 ^ circuitOdds b < 4 * 2 ^ circuitSteps b :=
      ratio_cancel₂ hlt hsa
    rw [odds_append, steps_append, pow_add, pow_add]
    have hm := Nat.mul_lt_mul'' h3 hsa'
    have e1 : 3 * 3 ^ circuitOdds b * (8 * 3 ^ circuitOdds a') =
        24 * (3 ^ circuitOdds b * 3 ^ circuitOdds a') := by ring
    have e2 : 4 * 2 ^ circuitSteps b * (9 * 2 ^ circuitSteps a') =
        36 * (2 ^ circuitSteps b * 2 ^ circuitSteps a') := by ring
    omega
  · -- `b = p ++ c'`
    have hsp := (h.2 (a ++ p) c' (by simp)).1
    rw [odds_append, steps_append, pow_add, pow_add] at hsp
    exact ratio_cancel₁ hsp hsa

/-- **Flat words pass at every rotation.** For a flat word with `3^K < 2^S` and `m` circuits,
every rotation `σw` has `8 m (2^S - 3^K) ≤ 9 F(σw)`: the quotient `F(σw) / D`, which a cycle
would need to be `x + 1`, grows linearly in the circuit count at every cut. -/
theorem flat_rotation_quotient {a b : List Circuit} (h : Flat (a ++ b))
    (hlt : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b)) :
    8 * (a ++ b).length * cutDen (b ++ a) ≤ 9 * circuitFallSum (b ++ a) := by
  have hc : ∀ c ∈ b ++ a, 0 < c.fall ∧ 0 < c.rise ∧ c.rise ≤ 2 := by
    intro c hc
    have hc' : c ∈ a ++ b := by
      rcases List.mem_append.mp hc with h1 | h1 <;> simp [h1]
    rcases h.1 c hc' with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have key := fallSum_ge_of_prefix_ratio (b ++ a) hc (flat_rotation_prefix h hlt)
  have hstrip := (h.2 (a ++ b) [] (by simp)).2
  have hlen : (b ++ a).length = (a ++ b).length := by simp [Nat.add_comm]
  rw [circuitOdds_rotate, hlen] at key
  rw [cutDen_rotate]
  unfold cutDen
  have hD : 3 * (2 ^ circuitSteps (a ++ b) - 3 ^ circuitOdds (a ++ b)) ≤
      3 ^ circuitOdds (a ++ b) := by omega
  have : 8 * (a ++ b).length * (3 * (2 ^ circuitSteps (a ++ b) - 3 ^ circuitOdds (a ++ b))) ≤
      8 * (a ++ b).length * 3 ^ circuitOdds (a ++ b) := Nat.mul_le_mul_left _ hD
  nlinarith [this, key]

/-- With at least 23 circuits, every rotation of a flat word sits on or above the CRT minimum,
for every last fall: Wave 14H's below-`crtMinQ` filter never fires. -/
theorem flat_passes_crt_min {a b : List Circuit} (h : Flat (a ++ b))
    (hlt : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b)) (hm : 23 ≤ (a ++ b).length)
    {c₀ : Circuit} {rest : List Circuit} (hrot : b ++ a = c₀ :: rest) (l : ℕ) :
    crtMinQ c₀.rise l * cutDen (b ++ a) ≤ circuitFallSum (b ++ a) := by
  have key := flat_rotation_quotient h hlt
  have hc0 : c₀ ∈ a ++ b := by
    have : c₀ ∈ b ++ a := by rw [hrot]; simp
    rcases List.mem_append.mp this with h1 | h1 <;> simp [h1]
  have hq : crtMinQ c₀.rise l ≤ 20 := by
    have := crtMinQ_le c₀.rise l
    rcases h.1 c₀ hc0 with rfl | rfl <;> simp only at this ⊢ <;> omega
  have h1 : crtMinQ c₀.rise l * cutDen (b ++ a) ≤ 20 * cutDen (b ++ a) :=
    Nat.mul_le_mul_right _ hq
  have h2 : 8 * 23 * cutDen (b ++ a) ≤ 8 * (a ++ b).length * cutDen (b ++ a) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  omega

/-- With at least `5133837314` circuits, every rotation of a flat word has `F(σw) / D` above
the kernel raw floor `4563410945` of `fallSum_quotient_floor`. -/
theorem flat_exceeds_raw_floor {a b : List Circuit} (h : Flat (a ++ b))
    (hlt : 3 ^ circuitOdds (a ++ b) < 2 ^ circuitSteps (a ++ b))
    (hm : 5133837314 ≤ (a ++ b).length) :
    4563410945 * cutDen (b ++ a) < circuitFallSum (b ++ a) := by
  have key := flat_rotation_quotient h hlt
  have hDpos : 0 < cutDen (b ++ a) := by rw [cutDen_rotate]; unfold cutDen; omega
  have h2 : 8 * 5133837314 * cutDen (b ++ a) ≤ 8 * (a ++ b).length * cutDen (b ++ a) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  omega

/-- **Every point of the strip carries a flat word.** -/
theorem flat_exists : ∀ K S : ℕ, Strip K S →
    ∃ w : List Circuit, Flat w ∧ circuitOdds w = K ∧ circuitSteps w = S := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro S hS
    obtain ⟨h1, h2⟩ := hS
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have hS0 : S = 0 := by
        by_contra hne
        have : 2 ^ 1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hne)
        norm_num at h2
        omega
      subst hS0
      refine ⟨[], ⟨by simp, ?_⟩, rfl, rfl⟩
      intro a b hab
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons x xs => simp at hab
      subst ha
      exact ⟨by norm_num [circuitOdds, circuitSteps], by norm_num [circuitOdds, circuitSteps]⟩
    · -- append one circuit to a shorter flat word
      have extend : ∀ (c : Circuit) (w' : List Circuit),
          (c = (⟨1, 1⟩ : Circuit) ∨ c = (⟨2, 1⟩ : Circuit)) → Flat w' →
          circuitOdds w' + c.rise = K → circuitSteps w' + (c.rise + c.fall) = S →
          ∃ w : List Circuit, Flat w ∧ circuitOdds w = K ∧ circuitSteps w = S := by
        intro c w' hc hw' hKw hSw
        refine ⟨w' ++ [c], ⟨?_, ?_⟩, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_append.mp hc' with h | h
          · exact hw'.1 c' h
          · rw [List.mem_singleton.mp h]; exact hc
        · intro a b hab
          rcases List.append_eq_append_iff.mp hab with ⟨a', rfl, hb⟩ | ⟨c', rfl, -⟩
          · cases a' with
            | nil => simpa using hw'.2 w' [] (by simp)
            | cons x xs =>
              have hb' : c :: [] = x :: (xs ++ b) := hb
              obtain ⟨hxc, hnil⟩ := List.cons_eq_cons.mp hb'
              obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil.symm
              subst hxc
              rw [odds_append, steps_append]
              have ho : circuitOdds [c] = c.rise := by simp [circuitOdds]
              have hs : circuitSteps [c] = c.rise + c.fall := by simp [circuitSteps]
              rw [ho, hs, hKw, hSw]
              exact ⟨h1, h2⟩
          · exact hw'.2 a c' rfl
        · rw [odds_append]
          have ho : circuitOdds [c] = c.rise := by simp [circuitOdds]
          rw [ho, hKw]
        · rw [steps_append]
          have hs : circuitSteps [c] = c.rise + c.fall := by simp [circuitSteps]
          rw [hs, hSw]
      by_cases hcase : 27 * 2 ^ S ≤ 32 * 3 ^ K
      · -- predecessor through `(2, 1)`
        have hK2 : 2 ≤ K := by
          by_contra hne
          have hK1 : K = 1 := by omega
          subst hK1
          norm_num at h1 hcase
          have : S ≤ 1 := by
            by_contra hS
            have : 2 ^ 2 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          interval_cases S <;> omega
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
        have hS3 : 3 ≤ S := by
          by_contra hne
          have h9 : 9 * 3 ^ K' = 3 ^ (K' + 2) := by ring
          have hpos : 1 ≤ 3 ^ K' := Nat.one_le_pow _ _ (by decide)
          have : S ≤ 2 := by omega
          interval_cases S <;> omega
        obtain ⟨S', rfl⟩ : ∃ S', S = S' + 3 := ⟨S - 3, by omega⟩
        have e3 : 3 ^ (K' + 2) = 9 * 3 ^ K' := by ring
        have e2 : 2 ^ (S' + 3) = 8 * 2 ^ S' := by ring
        rw [e3, e2] at h1 h2 hcase
        obtain ⟨w', hw', hKw, hSw⟩ := ih K' (by omega) S' ⟨by omega, by omega⟩
        exact extend ⟨2, 1⟩ w' (Or.inr rfl) hw' (by simp [hKw]) (by simp [hSw])
      · -- predecessor through `(1, 1)`
        have hcase' : 32 * 3 ^ K < 27 * 2 ^ S := not_le.mp hcase
        obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        have hS2 : 2 ≤ S := by
          by_contra hne
          have e3 : 3 ^ (K' + 1) = 3 * 3 ^ K' := by ring
          have hpos : 1 ≤ 3 ^ K' := Nat.one_le_pow _ _ (by decide)
          have : S ≤ 1 := by omega
          interval_cases S <;> omega
        obtain ⟨S', rfl⟩ : ∃ S', S = S' + 2 := ⟨S - 2, by omega⟩
        have e3 : 3 ^ (K' + 1) = 3 * 3 ^ K' := by ring
        have e2 : 2 ^ (S' + 2) = 4 * 2 ^ S' := by ring
        rw [e3, e2] at h1 h2 hcase'
        obtain ⟨w', hw', hKw, hSw⟩ := ih K' (by omega) S' ⟨by omega, by omega⟩
        exact extend ⟨1, 1⟩ w' (Or.inl rfl) hw' (by simp [hKw]) (by simp [hSw])

/-- **Flat positive-sign words are primitive.** -/
theorem flat_primitive {w : List Circuit} (h : Flat w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) : Primitive w := by
  rintro ⟨u, r, hr, rfl⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  cases u with
  | nil =>
    have hnil : ∀ n, wordPow ([] : List Circuit) n = [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [wordPow, ih]
    rw [hnil] at hlt
    simp [circuitOdds, circuitSteps] at hlt
  | cons c u' =>
    -- the first circuit is `(1, 1)`
    have hw : wordPow (c :: u') (r' + 2) =
        (c :: u') ++ ((c :: u') ++ wordPow (c :: u') r') := rfl
    have hc1 : c = (⟨1, 1⟩ : Circuit) := by
      rcases h.1 c (by rw [hw]; simp) with hc | hc
      · exact hc
      · exfalso
        have hs := (h.2 [c] (u' ++ ((c :: u') ++ wordPow (c :: u') r')) (by rw [hw]; simp)).1
        rw [hc] at hs
        norm_num [circuitOdds, circuitSteps] at hs
    -- the prefix `u` is followed by `(1, 1)` again, so `2^S(u) ≤ 3^K(u)`
    have hs := (h.2 ((c :: u') ++ [c]) (u' ++ wordPow (c :: u') r') (by rw [hw]; simp)).2
    rw [odds_append, steps_append, hc1] at hs
    have ho : circuitOdds [(⟨1, 1⟩ : Circuit)] = 1 := by simp [circuitOdds]
    have hst : circuitSteps [(⟨1, 1⟩ : Circuit)] = 2 := by simp [circuitSteps]
    rw [ho, hst, pow_add, pow_add] at hs
    have hle : 2 ^ circuitSteps ((⟨1, 1⟩ : Circuit) :: u') ≤
        3 ^ circuitOdds ((⟨1, 1⟩ : Circuit) :: u') := by omega
    rw [odds_wordPow, steps_wordPow, hc1, pow_mul, pow_mul] at hlt
    exact absurd (Nat.pow_le_pow_left hle (r' + 2)) (not_le.mpr hlt)

end FlatFamily

/-! ## Strike 1c — convergent-close signatures that evade every small prime -/

section PrimeEvasion

open Collatz.Wave14.DilationInvariance Collatz.Theory.CobhamTheorem

/-- On the signatures `K = 1 + L i`, `S = 2 + L j`, every prime `p ≥ 5` with `(p - 1) ∣ L`
leaves `2^S - 3^K ≡ 1 (mod p)`: no such prime divides the determinant, so every "`p ∣ D` and
`p ∤ F`" obstruction of Wave 14H is silent. -/
theorem cutDen_mod_prime_eq_one {p L i j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hL : (p - 1) ∣ L)
    (hlt : 3 ^ (1 + L * i) < 2 ^ (2 + L * j)) :
    (2 ^ (2 + L * j) - 3 ^ (1 + L * i)) % p = 1 := by
  obtain ⟨e, rfl⟩ := hL
  have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have f2 : 2 ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient h2
    rwa [Nat.totient_prime hp] at this
  have f3 : 3 ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient h3
    rwa [Nat.totient_prime hp] at this
  have g2 : 2 ^ (2 + (p - 1) * e * j) ≡ 1 + 3 [MOD p] := by
    rw [pow_add, mul_assoc, pow_mul]
    have h : 2 ^ 2 * (2 ^ (p - 1)) ^ (e * j) ≡ 2 ^ 2 * 1 ^ (e * j) [MOD p] :=
      (Nat.ModEq.refl _).mul (f2.pow _)
    rw [one_pow, mul_one] at h
    exact h
  have g3 : 3 ^ (1 + (p - 1) * e * i) ≡ 3 [MOD p] := by
    rw [pow_add, mul_assoc, pow_mul]
    have h : 3 ^ 1 * (3 ^ (p - 1)) ^ (e * i) ≡ 3 ^ 1 * 1 ^ (e * i) [MOD p] :=
      (Nat.ModEq.refl _).mul (f3.pow _)
    rw [one_pow, mul_one] at h
    exact h
  have hsum : (2 ^ (2 + (p - 1) * e * j) - 3 ^ (1 + (p - 1) * e * i)) +
      3 ^ (1 + (p - 1) * e * i) = 2 ^ (2 + (p - 1) * e * j) := Nat.sub_add_cancel hlt.le
  have hmod : (2 ^ (2 + (p - 1) * e * j) - 3 ^ (1 + (p - 1) * e * i)) +
      3 ^ (1 + (p - 1) * e * i) ≡ 1 + 3 ^ (1 + (p - 1) * e * i) [MOD p] := by
    rw [hsum]
    exact g2.trans ((Nat.ModEq.refl 1).add g3.symm)
  have h1 : _ % p = 1 % p := Nat.ModEq.add_right_cancel' _ hmod
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Kronecker density on a congruence lattice.** For every modulus `L ≥ 1` and every
closeness `C ≥ 1` there are exponents `K = 1 + L i`, `S = 2 + L j` with
`3^K < 2^S` and `C · 2^S < (C + 1) · 3^K`, i.e. `0 < 2^S - 3^K < 3^K / C`. -/
theorem strip_congruence_points (L C : ℕ) (hL : 1 ≤ L) (hC : 1 ≤ C) :
    ∃ i j : ℕ, 3 ^ (1 + L * i) < 2 ^ (2 + L * j) ∧
      C * 2 ^ (2 + L * j) < (C + 1) * 3 ^ (1 + L * i) := by
  have hind : MultIndep (3 ^ L) (2 ^ L) := multIndep_pow multIndep_three_two hL hL
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hα : (0 : ℝ) < 4 * C / (3 * (C + 1)) := by positivity
  have hαβ : (4 * C / (3 * (C + 1)) : ℝ) < 4 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨i, j, -, -, hlo, hhi⟩ := kronecker_density_pow_ratio hind hα hαβ
  have hden : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) ^ j := by positivity
  rw [lt_div_iff₀ hden, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlo
  rw [div_lt_iff₀ hden] at hhi
  push_cast at hlo hhi
  rw [← pow_mul, ← pow_mul] at hlo hhi
  refine ⟨i, j, ?_, ?_⟩
  · have : (3 : ℝ) ^ (1 + L * i) < 2 ^ (2 + L * j) := by
      rw [pow_add, pow_add]
      linarith
    exact_mod_cast this
  · have : (C : ℝ) * 2 ^ (2 + L * j) < (C + 1) * 3 ^ (1 + L * i) := by
      rw [pow_add, pow_add]
      linarith
    exact_mod_cast this

/-- **Systematic failure of the zero-Baker CRT quotient-gap filter.** For every modulus
`L ≥ 1`, every closeness `C ≥ 3` and every size `N` there is a **primitive** valid word `w`
with at least `N` circuits on a convergent-close signature (`C (2^S - 3^K) < 3^K`) such that

* no prime `p ≥ 5` with `(p - 1) ∣ L` divides `2^S - 3^K` (so every small-prime
  obstruction "`p ∣ D`, `p ∤ F`" is silent at every rotation), and
* at **every** rotation `σw`: `F(σw) > 4563410945 · D`, and `F(σw) ≥ crtMinQ · D` for every
  last fall.

With `L = 7920` the first clause covers `p ∈ {5, 7, 11, 13, 17, 19, 23}` (and
`31, 37, 41, 61, 67, 73, 89, …`). -/
theorem crt_gap_filter_systematic_failure (L C N : ℕ) (hL : 1 ≤ L) (hC : 3 ≤ C) :
    ∃ w : List Circuit, N ≤ w.length ∧ ValidWord w ∧ Primitive w ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      C * cutDen w < 3 ^ circuitOdds w ∧
      (∀ p : ℕ, p.Prime → 5 ≤ p → (p - 1) ∣ L → cutDen w % p = 1) ∧
      ∀ a b : List Circuit, w = a ++ b →
        4563410945 * cutDen (b ++ a) < circuitFallSum (b ++ a) ∧
        (∀ p : ℕ, p.Prime → 5 ≤ p → (p - 1) ∣ L → ¬ p ∣ cutDen (b ++ a)) ∧
        ∀ (c₀ : Circuit) (rest : List Circuit) (l : ℕ), b ++ a = c₀ :: rest →
          crtMinQ c₀.rise l * cutDen (b ++ a) ≤ circuitFallSum (b ++ a) := by
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, N ≤ M ∧ 5133837314 ≤ M :=
    ⟨max N 5133837314, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C', hC1, hC2⟩ : ∃ C' : ℕ, C ≤ C' ∧ 3 ^ (2 * M) ≤ C' :=
    ⟨max C (3 ^ (2 * M)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨i, j, hlt, hclose⟩ := strip_congruence_points L C' hL (by omega)
  set K := 1 + L * i with hK
  set S := 2 + L * j with hS
  have hpos3 : 0 < 3 ^ K := by positivity
  have hstrip : Strip K S := by
    refine ⟨by omega, ?_⟩
    have h1 : 3 * (C' * 2 ^ S) < 3 * ((C' + 1) * 3 ^ K) := by omega
    nlinarith
  obtain ⟨w, hflat, hKw, hSw⟩ := flat_exists K S hstrip
  have hltw : 3 ^ circuitOdds w < 2 ^ circuitSteps w := by rw [hKw, hSw]; exact hlt
  have hDeq : cutDen w = 2 ^ S - 3 ^ K := by unfold cutDen; rw [hKw, hSw]
  have hCD : C' * cutDen w < 3 ^ K := by
    rw [hDeq, Nat.mul_sub]
    have : C' * 3 ^ K < C' * 2 ^ S := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have e : (C' + 1) * 3 ^ K = C' * 3 ^ K + 3 ^ K := by ring
    omega
  have hDpos : 0 < cutDen w := by rw [hDeq]; omega
  -- the word is long: `3^(2M) ≤ C' < 3^K` and `K ≤ 2 |w|`
  have hlen : M ≤ w.length := by
    have h1 : 3 ^ (2 * M) < 3 ^ K := by
      calc 3 ^ (2 * M) ≤ C' := hC2
        _ ≤ C' * cutDen w := Nat.le_mul_of_pos_right _ hDpos
        _ < 3 ^ K := hCD
    have h2 : 2 * M < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h1
    have h3 := flat_odds_le hflat.1
    omega
  have hprime : ∀ p : ℕ, p.Prime → 5 ≤ p → (p - 1) ∣ L → cutDen w % p = 1 := by
    intro p hp hp5 hpL
    rw [hDeq]
    exact cutDen_mod_prime_eq_one hp hp5 hpL hlt
  refine ⟨w, hM1.trans hlen, flat_valid hflat, flat_primitive hflat hltw, hltw, ?_, hprime, ?_⟩
  · rw [← hKw] at hCD
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hC1) hCD
  · rintro a b rfl
    refine ⟨flat_exceeds_raw_floor hflat hltw (hM2.trans hlen), ?_, ?_⟩
    · intro p hp hp5 hpL hdvd
      rw [cutDen_rotate] at hdvd
      have := hprime p hp hp5 hpL
      rw [Nat.mod_eq_zero_of_dvd hdvd] at this
      exact absurd this (by decide)
    · intro c₀ rest l hrot
      exact flat_passes_crt_min hflat hltw (by omega) hrot l

/-- The seven census primes of Wave 14H at once (`L = 7920 = lcm(4, 6, 10, 12, 16, 18, 22)`). -/
theorem crt_gap_filter_failure_census_primes (C N : ℕ) (hC : 3 ≤ C) :
    ∃ w : List Circuit, N ≤ w.length ∧ ValidWord w ∧ Primitive w ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ C * cutDen w < 3 ^ circuitOdds w ∧
      (∀ p ∈ [5, 7, 11, 13, 17, 19, 23], ¬ p ∣ cutDen w) ∧
      ∀ a b : List Circuit, w = a ++ b →
        4563410945 * cutDen (b ++ a) < circuitFallSum (b ++ a) ∧
        ∀ (c₀ : Circuit) (rest : List Circuit) (l : ℕ), b ++ a = c₀ :: rest →
          crtMinQ c₀.rise l * cutDen (b ++ a) ≤ circuitFallSum (b ++ a) := by
  obtain ⟨w, h1, h2, h3, h4, h5, h6, h7⟩ :=
    crt_gap_filter_systematic_failure 7920 C N (by decide) hC
  refine ⟨w, h1, h2, h3, h4, h5, ?_, fun a b hab => ⟨(h7 a b hab).1, (h7 a b hab).2.2⟩⟩
  intro p hp hdvd
  have hmem : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
    simpa using hp
  have key : cutDen w % p = 1 := by
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h6 _ (by norm_num) (by norm_num) (by decide)
  rw [Nat.mod_eq_zero_of_dvd hdvd] at key
  exact absurd key (by decide)

end PrimeEvasion

/-! ## Strike 1d — two perturbations against Wave 14A's defect mechanism -/

section TwoPerturbation

/-- The defect `F(w) - 2 (2^S - 3^K)` in `ℤ`; on a closed path it equals `D (x - 1)`. -/
def defectZ (w : List Circuit) : ℤ :=
  (circuitFallSum w : ℤ) - 2 * (2 ^ circuitSteps w - 3 ^ circuitOdds w)

/-- **The defect is a cocycle**, with the same weights as the fall-sum. -/
theorem defectZ_append (a b : List Circuit) :
    defectZ (a ++ b) = 3 ^ circuitOdds b * defectZ a + 2 ^ circuitSteps a * defectZ b := by
  unfold defectZ
  rw [fallSum_append, odds_append, steps_append]
  push_cast
  rw [pow_add, pow_add]
  ring

/-- Trivial circuits carry no defect. -/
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

/-- A trivial block in front multiplies the defect by `4^n`; behind, by `3^n`. Trivial
circuits never change the sign of the defect. -/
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

/-- **Closed form of the two-perturbation defect.** With `δᵢ = 2·3^kᵢ - 2^kᵢ - 2^(kᵢ+lᵢ)`:
`F - 2D = 4^a (3^(b + k₂) δ₁ + 2^(k₁ + l₁) 4^b δ₂)`. Wave 14A's one-perturbation defect has a
single sign; here the two summands can have opposite signs. -/
theorem two_perturbation_defect (a b k₁ l₁ k₂ l₂ : ℕ) :
    defectZ (ones a ++ (⟨k₁, l₁⟩ : Circuit) :: (ones b ++ [⟨k₂, l₂⟩])) =
      4 ^ a * (3 ^ (b + k₂) * (2 * 3 ^ k₁ - 2 ^ k₁ - 2 ^ (k₁ + l₁)) +
        2 ^ (k₁ + l₁) * 4 ^ b * (2 * 3 ^ k₂ - 2 ^ k₂ - 2 ^ (k₂ + l₂))) := by
  have e : (⟨k₁, l₁⟩ : Circuit) :: (ones b ++ [⟨k₂, l₂⟩]) =
      [(⟨k₁, l₁⟩ : Circuit)] ++ (ones b ++ [⟨k₂, l₂⟩]) := rfl
  rw [defectZ_ones_append, e, defectZ_append, defectZ_ones_append, defectZ_singleton,
    defectZ_singleton, odds_append, odds_ones, odds_singleton, steps_singleton]
  ring

/-- On a closed path the defect is `D (x - 1)`. -/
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

/-- **The mechanism that survives.** At the start of a block of `n` trivial circuits of a
nontrivial closed path, `4^n ∣ x - 1`, and the defect of the remaining word is at least the
full determinant: `2^S - 3^K ≤ F(v) - 2 D(v)`. This is the inequality behind Wave 14A's
positive-defect branch; it does not use the sign dichotomy. -/
theorem block_start_defect_ge {n x : ℕ} {v : List Circuit}
    (p : CircuitPath x (ones n ++ v) x) (ne : v ≠ []) (hx : x ≠ 1) :
    4 ^ n ∣ x - 1 ∧ (cutDen (ones n ++ v) : ℤ) ≤ defectZ v := by
  have ne' : ones n ++ v ≠ [] := by simp [ne]
  have hlt := closed_path_sign p ne'
  have hDpos : (0 : ℤ) < cutDen (ones n ++ v) := by
    have : 0 < cutDen (ones n ++ v) := by unfold cutDen; omega
    exact_mod_cast this
  obtain ⟨y, pa, pb⟩ := circuitPath_split (ones n) p
  have hx0 : 0 < x := by
    cases v with
    | nil => exact absurd rfl ne
    | cons c v' =>
      obtain ⟨z, pv, pc⟩ := circuitPath_split [c] (b := v') pb
      have hy : 0 < y := by
        obtain ⟨a₀, -, -, hya, -, -⟩ := circuitPath_singleton pv
        rcases Nat.eq_zero_or_pos a₀ with rfl | ha
        · simp at hya
        · have : 2 ^ 1 ≤ 2 ^ c.rise * a₀ := by
            have h1 : 0 < c.rise := (circuitPath_singleton pv).choose_spec.1
            calc 2 ^ 1 ≤ 2 ^ c.rise := Nat.pow_le_pow_right (by decide) h1
              _ ≤ 2 ^ c.rise * a₀ := Nat.le_mul_of_pos_right _ ha
          omega
      by_contra h0
      have hx00 : x = 0 := by omega
      subst hx00
      cases n with
      | zero =>
        cases pa
        omega
      | succ n =>
        rw [ones_succ] at pa
        cases pa with
        | cons f _ =>
          obtain ⟨a₀, -, -, hxa, -, -⟩ := f
          simp only [pow_one] at hxa
          omega
  obtain ⟨t, hxt, -⟩ := ones_path hx0 pa
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp at hxt; exact absurd hxt hx
    · exact ht
  have hdef := cycle_defect p ne'
  rw [defectZ_ones_append] at hdef
  have hx1 : ((x : ℤ) - 1) = 4 ^ n * t := by
    have : (x : ℤ) = 1 + 4 ^ n * t := by exact_mod_cast hxt
    linarith
  rw [hx1] at hdef
  have h4 : (0 : ℤ) < 4 ^ n := by positivity
  have hcancel : (cutDen (ones n ++ v) : ℤ) * t = defectZ v := by
    have : (4 : ℤ) ^ n * ((cutDen (ones n ++ v) : ℤ) * t) = 4 ^ n * defectZ v := by
      linear_combination hdef
    exact mul_left_cancel₀ h4.ne' this
  refine ⟨⟨t, by omega⟩, ?_⟩
  rw [← hcancel]
  have : (1 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- **The sign dichotomy breaks at two perturbations.** In the family
`(1,1) (1,2) (1,1)^b (3,1)` the two perturbations have defects of opposite sign (`-4` and
`+30`), the word has positive sign, and the defect is strictly positive at the start and at
both perturbation cuts, for every `b`. Wave 14A's trap `D < F < 2D` therefore never fires on
this family. -/
theorem two_perturbation_sign_dichotomy_breaks (b : ℕ) :
    defectZ [(⟨1, 2⟩ : Circuit)] < 0 ∧ 0 < defectZ [(⟨3, 1⟩ : Circuit)] ∧
      3 ^ circuitOdds (ones 1 ++ (⟨1, 2⟩ : Circuit) :: (ones b ++ [⟨3, 1⟩])) <
        2 ^ circuitSteps (ones 1 ++ (⟨1, 2⟩ : Circuit) :: (ones b ++ [⟨3, 1⟩])) ∧
      0 < defectZ (ones 1 ++ (⟨1, 2⟩ : Circuit) :: (ones b ++ [⟨3, 1⟩])) ∧
      0 < defectZ ((⟨1, 2⟩ : Circuit) :: (ones b ++ (⟨3, 1⟩ : Circuit) :: ones 1)) ∧
      0 < defectZ ((⟨3, 1⟩ : Circuit) :: (ones 1 ++ (⟨1, 2⟩ : Circuit) :: ones b)) := by
  have h34 : (3 : ℤ) ^ b ≤ 4 ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
  have h3 : (0 : ℤ) < 3 ^ b := by positivity
  refine ⟨by rw [defectZ_singleton]; norm_num, by rw [defectZ_singleton]; norm_num, ?_, ?_, ?_, ?_⟩
  · have e : (⟨1, 2⟩ : Circuit) :: (ones b ++ [⟨3, 1⟩]) =
        [(⟨1, 2⟩ : Circuit)] ++ (ones b ++ [⟨3, 1⟩]) := rfl
    rw [e]
    simp only [odds_append, steps_append, odds_ones, steps_ones, odds_singleton,
      steps_singleton]
    have h : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
    have e3 : 3 ^ (1 + (1 + (b + 3))) = 243 * 3 ^ b := by ring
    have e2 : 2 ^ (2 * 1 + (1 + 2 + (2 * b + (3 + 1)))) = 512 * 4 ^ b := by
      rw [show 2 * 1 + (1 + 2 + (2 * b + (3 + 1))) = 2 * b + 9 by ring, pow_add, pow_mul]
      norm_num
      ring
    rw [e3, e2]
    have : 0 < 3 ^ b := by positivity
    omega
  · rw [two_perturbation_defect]
    have e : (3 : ℤ) ^ (b + 3) = 27 * 3 ^ b := by ring
    rw [e]
    norm_num
    nlinarith
  · have e : (⟨1, 2⟩ : Circuit) :: (ones b ++ (⟨3, 1⟩ : Circuit) :: ones 1) =
        [(⟨1, 2⟩ : Circuit)] ++ (ones b ++ ([(⟨3, 1⟩ : Circuit)] ++ ones 1)) := rfl
    rw [e, defectZ_append, defectZ_ones_append, defectZ_append_ones, defectZ_singleton,
      defectZ_singleton, odds_append, odds_ones, odds_append, odds_ones, odds_singleton,
      steps_singleton]
    have e3 : (3 : ℤ) ^ (b + (3 + 1)) = 81 * 3 ^ b := by ring
    rw [e3]
    norm_num
    nlinarith
  · have e : (⟨3, 1⟩ : Circuit) :: (ones 1 ++ (⟨1, 2⟩ : Circuit) :: ones b) =
        [(⟨3, 1⟩ : Circuit)] ++ (ones 1 ++ ([(⟨1, 2⟩ : Circuit)] ++ ones b)) := rfl
    rw [e, defectZ_append, defectZ_ones_append, defectZ_append_ones, defectZ_singleton,
      defectZ_singleton, odds_append, odds_ones, odds_append, odds_ones, odds_singleton,
      steps_singleton]
    have e3 : (3 : ℤ) ^ (1 + (1 + b)) = 9 * 3 ^ b := by ring
    rw [e3]
    norm_num
    nlinarith

end TwoPerturbation

end Strike1

section Strike2

/-! ## Strike 2a — audit of the automaticity equivalence -/

section AutomaticityAudit

open Collatz.Wave14.DilationInvariance Collatz.Theory.CobhamTheorem
open Collatz.Wave12.RedTeam (stepD basinD stepD_iterate_mul basinD_root_iff basinD_gcd)
open Collatz.Wave12.SignSensitive (minusBasin)

/-- The indicator used by Wave 14G is the frozen predicate, verbatim. -/
theorem collatzInd_eq_true_iff (n : ℕ) :
    collatzInd n = true ↔ 0 < n ∧ ∃ k : ℕ, Collatz.iter k n = 1 := by
  simp only [collatzInd, decide_eq_true_eq]
  exact Iff.rfl

/-- **Definition match.** `Collatz.Conjecture` is exactly "`collatzInd` is true on the positive
integers"; nothing is lost between the frozen statement and the automaticity equivalence. -/
theorem conjecture_iff_collatzInd :
    Collatz.Conjecture ↔ ∀ n : ℕ, 0 < n → collatzInd n = true := by
  constructor
  · intro h n hn
    exact (collatzInd_eq_true_iff n).mpr ⟨hn, h n hn⟩
  · intro h n hn
    exact ((collatzInd_eq_true_iff n).mp (h n hn)).2

/-- **The base restriction `k ≥ 2` is sharp.** In base `1` every sequence has a one-element
kernel, so `IsKAutomatic 1 collatzInd` holds with no content. -/
theorem isKAutomatic_one {α : Type} (h : ℕ → α) : IsKAutomatic 1 h := by
  refine (Set.finite_singleton h).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  have hr0 : r = 0 := by simpa using hr
  subst hr0
  simp

/-- In base `0` as well. -/
theorem isKAutomatic_zero {α : Type} (h : ℕ → α) : IsKAutomatic 0 h := by
  refine (Set.finite_singleton h).subset ?_
  rintro _ ⟨a, r, hr, rfl⟩
  cases a with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ a => simp at hr

/-- **The equivalence is circular as a proof route.** For `k ≥ 2`, `collatzInd` is
`k`-automatic iff it is literally the indicator of the positive integers. An automaton for
`Basin(1)` exists only if it is the two-state automaton that already presupposes the
conjecture. -/
theorem kAutomatic_iff_trivial_indicator {k : ℕ} (hk : 2 ≤ k) :
    IsKAutomatic k collatzInd ↔ collatzInd = fun n : ℕ => decide (0 < n) := by
  constructor
  · intro hauto
    have hconj := (conjecture_iff_kAutomatic_unconditional hk).mpr hauto
    funext n
    by_cases hn : 0 < n
    · simp [hn, conjecture_iff_collatzInd.mp hconj n hn]
    · have h0 : n = 0 := by omega
      subst h0
      simp [collatzInd, collatzBasin1]
  · intro heq
    rw [heq]
    exact isKAutomatic_pos_indicator k (by omega)

/-! ## Strike 2b — no separation on arithmetic progressions -/

/-- **A counterexample cannot be separated from `Basin(1)` on any progression.** If the
conjecture fails, every residue class contains, above every bound, both a start that reaches
`1` and a start that never does. -/
theorem counterexample_meets_every_progression (hfail : ¬ Collatz.Conjecture) {M : ℕ}
    (hM : 0 < M) (c L : ℕ) :
    ∃ n n' : ℕ, L < n ∧ L < n' ∧ n ≡ c [MOD M] ∧ n' ≡ c [MOD M] ∧
      collatzInd n = true ∧ collatzInd n' = false := by
  obtain ⟨n, k, hgt, hmod, hk⟩ :=
    Collatz.Wave10.Irreducibility.backward_tree_meets_every_class (t := 1) (by norm_num)
      (by decide) hM c L
  obtain ⟨n', hgt', hmod', hbad⟩ := Collatz.Wave10.ShellDecay.bad_meets_every_class hfail hM c L
  refine ⟨n, n', hgt, hgt', hmod, hmod', ?_, ?_⟩
  · exact (collatzInd_eq_true_iff n).mpr ⟨by omega, k, hk⟩
  · have hb := (Collatz.Wave10.ShellDecay.bad_iff (n := n')).mp hbad
    cases hv : collatzInd n' with
    | false => rfl
    | true =>
      obtain ⟨-, k', hk'⟩ := (collatzInd_eq_true_iff n').mp hv
      exact absurd hk' (hb.2 k')

/-- An ultimately periodic sequence takes equal values at congruent large arguments. -/
theorem ultimatelyPeriodic_congr {α : Type} {g : ℕ → α} (hper : UltimatelyPeriodic g) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n n' : ℕ, N ≤ n → N ≤ n' → n ≡ n' [MOD P] → g n = g n' := by
  obtain ⟨N, P, hP, hstep⟩ := hper
  have hadd : ∀ (j n : ℕ), N ≤ n → g (n + j * P) = g n := by
    intro j
    induction j with
    | zero => intro n _; simp
    | succ j ih =>
      intro n hn
      have h1 := hstep (n + j * P) (by omega)
      have e : n + (j + 1) * P = n + j * P + P := by ring
      rw [e, h1, ih n hn]
  have hle : ∀ n n' : ℕ, N ≤ n → n ≤ n' → n ≡ n' [MOD P] → g n = g n' := by
    intro n n' hn hnn hmod
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hnn).mp hmod
    have e : n' = n + j * P := by rw [Nat.mul_comm]; omega
    rw [e, hadd j n hn]
  refine ⟨N, P, hP, fun n n' hn hn' hmod => ?_⟩
  rcases Nat.le_total n n' with h | h
  · exact hle n n' hn h hmod
  · exact (hle n' n hn' h hmod.symm).symm

/-- **Residue classifiers cannot separate the `5`-basin of `3n - 1` from the `17`-basin, on any
progression.** For every ultimately periodic `g` and every class `c mod M`, some element of the
`5`-basin and some element of the `17`-basin, both in that class and above any bound, receive
the same value. -/
theorem periodic_classifier_cannot_separate_minus {α : Type} {g : ℕ → α}
    (hper : UltimatelyPeriodic g) {M : ℕ} (hM : 0 < M) (c L : ℕ) :
    ∃ n n' : ℕ, L < n ∧ L < n' ∧ n ∈ minusBasin 5 ∧ n' ∈ minusBasin 17 ∧
      n ≡ c [MOD M] ∧ n' ≡ c [MOD M] ∧ g n = g n' := by
  obtain ⟨N, P, hP, hcongr⟩ := ultimatelyPeriodic_congr hper
  obtain ⟨n, hn, hb, hmod⟩ :=
    minusBasin_meets_every_class (a := 5) (by norm_num) (by norm_num) (Nat.mul_pos hM hP) c
      (max L N)
  obtain ⟨n', hn', hb', hmod'⟩ :=
    minusBasin_meets_every_class (a := 17) (by norm_num) (by norm_num) (Nat.mul_pos hM hP) c
      (max L N)
  have h1 : L < n := lt_of_le_of_lt (le_max_left _ _) hn
  have h2 : L < n' := lt_of_le_of_lt (le_max_left _ _) hn'
  have h3 : N ≤ n := (le_max_right L N).trans hn.le
  have h4 : N ≤ n' := (le_max_right L N).trans hn'.le
  refine ⟨n, n', h1, h2, hb, hb', hmod.of_mul_right P, hmod'.of_mul_right P, ?_⟩
  exact hcongr n n' h3 h4 ((hmod.trans hmod'.symm).of_mul_left M)

/-- The same for a hypothetical Collatz counterexample against `Basin(1)`. -/
theorem periodic_classifier_cannot_separate_counterexample {α : Type} {g : ℕ → α}
    (hper : UltimatelyPeriodic g) (hfail : ¬ Collatz.Conjecture) {M : ℕ} (hM : 0 < M)
    (c L : ℕ) :
    ∃ n n' : ℕ, L < n ∧ L < n' ∧ collatzInd n = true ∧ collatzInd n' = false ∧
      n ≡ c [MOD M] ∧ n' ≡ c [MOD M] ∧ g n = g n' := by
  obtain ⟨N, P, hP, hcongr⟩ := ultimatelyPeriodic_congr hper
  obtain ⟨n, n', hn, hn', hmod, hmod', ht, hf⟩ :=
    counterexample_meets_every_progression hfail (Nat.mul_pos hM hP) c (max L N)
  refine ⟨n, n', lt_of_le_of_lt (le_max_left _ _) hn, lt_of_le_of_lt (le_max_left _ _) hn',
    ht, hf, hmod.of_mul_right P, hmod'.of_mul_right P, ?_⟩
  exact hcongr n n' ((le_max_right L N).trans hn.le) ((le_max_right L N).trans hn'.le)
    ((hmod.trans hmod'.symm).of_mul_left M)

/-- **Finite-state classifiers with one dilation symmetry are constant on a progression of
multiples.** Let `g` be `k`-automatic with `g (p n) = g n`, for multiplicatively independent
`p, k`. Then for every `M₀ > 0` the classifier `g` is constant on a progression
`{M₀ (x₀ + j M)}` inside the multiples of `M₀`. Unconditional (Cobham is a theorem). -/
theorem symmetric_classifier_const_on_multiples {α : Type} {p k : ℕ} (hind : MultIndep p k)
    {g : ℕ → α} (hauto : IsKAutomatic k g) (hdil : ∀ n, g (p * n) = g n) {M₀ : ℕ}
    (_hM₀ : 0 < M₀) :
    ∃ x0 M : ℕ, 0 < M ∧ ∀ j : ℕ, g (M₀ * (x0 + j * M)) = g (M₀ * x0) := by
  have hk1 : 1 ≤ k := by have := hind.2.1; omega
  have hG : IsKAutomatic k (fun n => g (M₀ * n + 0)) := isKAutomatic_comp_affine hk1 M₀ 0 hauto
  have hGdil : ∀ n, (fun n => g (M₀ * n + 0)) (p * n) = (fun n => g (M₀ * n + 0)) n := by
    intro n
    simp only [Nat.add_zero]
    rw [show M₀ * (p * n) = p * (M₀ * n) by ring, hdil]
  obtain ⟨a, r, -, hper⟩ :=
    dilation_invariance_periodic_section_unrestricted hind (cobham_theorem_general p k) hG hGdil
  obtain ⟨x0, M, hM, hconst⟩ :=
    const_on_prog_of_ultimatelyPeriodic (h := fun n => g (M₀ * n + 0))
      (Nat.pow_pos (by omega : 0 < k)) hper
  exact ⟨x0, M, hM, fun j => by simpa using hconst j⟩

/-- **No symmetric finite-state classifier separates the `5`-basin of `3n - 1` from the
`17`-basin, even inside the multiples of any `M₀`.** -/
theorem symmetric_classifier_cannot_separate_minus {α : Type} {p k : ℕ}
    (hind : MultIndep p k) {g : ℕ → α} (hauto : IsKAutomatic k g)
    (hdil : ∀ n, g (p * n) = g n) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    ∃ n n' : ℕ, M₀ ∣ n ∧ M₀ ∣ n' ∧ n ∈ minusBasin 5 ∧ n' ∈ minusBasin 17 ∧ g n = g n' := by
  obtain ⟨x0, M, hM, hconst⟩ := symmetric_classifier_const_on_multiples hind hauto hdil hM₀
  have hMM : 0 < M₀ * M := Nat.mul_pos hM₀ hM
  have key : ∀ n : ℕ, M₀ * x0 < n → n ≡ M₀ * x0 [MOD M₀ * M] →
      M₀ ∣ n ∧ g n = g (M₀ * x0) := by
    intro n hgt hmod
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have e : n = M₀ * (x0 + j * M) := by
      have : n = M₀ * x0 + M₀ * M * j := by omega
      rw [this]; ring
    rw [e]
    exact ⟨Dvd.intro _ rfl, hconst j⟩
  obtain ⟨n, hn, hb, hmod⟩ :=
    minusBasin_meets_every_class (a := 5) (by norm_num) (by norm_num) hMM (M₀ * x0) (M₀ * x0)
  obtain ⟨n', hn', hb', hmod'⟩ :=
    minusBasin_meets_every_class (a := 17) (by norm_num) (by norm_num) hMM (M₀ * x0) (M₀ * x0)
  obtain ⟨d1, e1⟩ := key n hn hmod
  obtain ⟨d2, e2⟩ := key n' hn' hmod'
  exact ⟨n, n', d1, d2, hb, hb', e1.trans e2.symm⟩

/-- **No basin separator of `3n - 1` is automatic in a base independent of `2`.** A Boolean
function that is `true` on the `5`-basin, `false` on the `17`-basin and invariant under
doubling (as every union of basins is) is not `k`-automatic for any `k` multiplicatively
independent of `2`. In particular the indicator of the `5`-basin is not `k`-automatic for any
`k ≥ 2` that is not a power of two. Unconditional. -/
theorem minus_basin_separator_not_automatic {k : ℕ} (hind : MultIndep 2 k) {g : ℕ → Bool}
    (h5 : ∀ n ∈ minusBasin 5, g n = true) (h17 : ∀ n ∈ minusBasin 17, g n = false)
    (hdil : ∀ n, g (2 * n) = g n) : ¬ IsKAutomatic k g := by
  intro hauto
  obtain ⟨n, n', -, -, hn, hn', heq⟩ :=
    symmetric_classifier_cannot_separate_minus hind hauto hdil (M₀ := 1) Nat.one_pos
  rw [h5 n hn, h17 n' hn'] at heq
  exact absurd heq (by decide)

/-- **Nor a hypothetical Collatz counterexample from `Basin(1)`.** If the conjecture fails,
every `k`-automatic classifier with one dilation symmetry gives the same value to a start that
reaches `1` and a start that never does, both multiples of any prescribed `M₀`. -/
theorem symmetric_classifier_cannot_separate_counterexample {α : Type} {p k : ℕ}
    (hind : MultIndep p k) {g : ℕ → α} (hauto : IsKAutomatic k g)
    (hdil : ∀ n, g (p * n) = g n) (hfail : ¬ Collatz.Conjecture) {M₀ : ℕ} (hM₀ : 0 < M₀) :
    ∃ n n' : ℕ, M₀ ∣ n ∧ M₀ ∣ n' ∧ collatzInd n = true ∧ collatzInd n' = false ∧
      g n = g n' := by
  obtain ⟨x0, M, hM, hconst⟩ := symmetric_classifier_const_on_multiples hind hauto hdil hM₀
  have hMM : 0 < M₀ * M := Nat.mul_pos hM₀ hM
  have key : ∀ n : ℕ, M₀ * x0 < n → n ≡ M₀ * x0 [MOD M₀ * M] →
      M₀ ∣ n ∧ g n = g (M₀ * x0) := by
    intro n hgt hmod
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have e : n = M₀ * (x0 + j * M) := by
      have : n = M₀ * x0 + M₀ * M * j := by omega
      rw [this]; ring
    rw [e]
    exact ⟨Dvd.intro _ rfl, hconst j⟩
  obtain ⟨n, n', hn, hn', hmod, hmod', ht, hf⟩ :=
    counterexample_meets_every_progression hfail hMM (M₀ * x0) (M₀ * x0)
  obtain ⟨d1, e1⟩ := key n hn hmod
  obtain ⟨d2, e2⟩ := key n' hn' hmod'
  exact ⟨n, n', d1, d2, ht, hf, e1.trans e2.symm⟩

/-- **Exact recognition fails on every homogeneous progression.** For a base `k ≥ 2` that is
not a power of two and every `M₀ > 0`: the restriction `n ↦ collatzInd (M₀ n)` is
`k`-automatic iff the conjecture holds. -/
theorem collatzInd_multiples_automatic_iff {k M₀ : ℕ} (hk : 2 ≤ k)
    (hnotpow : ¬ ∃ m : ℕ, k = 2 ^ m) (hM₀ : 0 < M₀) :
    IsKAutomatic k (fun n => collatzInd (M₀ * n)) ↔ Collatz.Conjecture := by
  constructor
  · intro hauto
    have hind : MultIndep 2 k := (multIndep_two_iff hk).mpr hnotpow
    have hdil : ∀ n, (fun n => collatzInd (M₀ * n)) (2 * n) = (fun n => collatzInd (M₀ * n)) n := by
      intro n
      simp only
      rw [show M₀ * (2 * n) = 2 * (M₀ * n) by ring, collatzInd_two_mul]
    obtain ⟨a, r, -, hper⟩ :=
      dilation_invariance_periodic_section_unrestricted hind (cobham_theorem_general 2 k) hauto
        hdil
    obtain ⟨x0, M, hM, hconst⟩ :=
      const_on_prog_of_ultimatelyPeriodic (h := fun n => collatzInd (M₀ * n))
        (Nat.pow_pos (by omega : 0 < k)) hper
    refine conjecture_of_const_on_prog (x0 := M₀ * x0) (M := M₀ * M) (Nat.mul_pos hM₀ hM) ?_
    intro j
    have := hconst j
    rw [show M₀ * x0 + j * (M₀ * M) = M₀ * (x0 + j * M) by ring]
    exact this
  · intro hconj
    have h := isKAutomatic_comp_affine (by omega : 1 ≤ k) M₀ 0
      (isKAutomatic_collatzInd_of_conjecture (by omega : 1 ≤ k) hconj)
    simpa using h

/-! ## Strike 2c — the same automaticity statement inside `3n + d`, which has several cycles -/

private theorem iter_eq_iterate (k n : ℕ) : Collatz.iter k n = Collatz.step^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Collatz.iter, Function.iterate_succ_apply, ih]

/-- Residues modulo `d` form a `k`-automatic sequence. -/
theorem isKAutomatic_mod (k d : ℕ) (hd : 0 < d) : IsKAutomatic k (fun n : ℕ => n % d) := by
  refine (((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)).finite_toSet).image
    (fun q : ℕ × ℕ => fun n : ℕ => (q.1 * n + q.2) % d)).subset ?_
  rintro _ ⟨a, r, -, rfl⟩
  refine ⟨(k ^ a % d, r % d), ?_, ?_⟩
  · simp [Nat.mod_lt _ hd]
  · funext n
    simp [Nat.add_mod, Nat.mul_mod]

/-- **The root tree of `d` under `3n + d` is the root tree of `1` under `3n + 1`, scaled by
`d`, at every depth.** -/
theorem scaled_root_tree_iff {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (j n : ℕ) :
    (stepD d)^[j] n = d ↔ ∃ m : ℕ, n = d * m ∧ Collatz.step^[j] m = 1 := by
  have hd0 : 0 < d := by omega
  constructor
  · intro h
    have hg := Collatz.Wave12.RedTeam.stepD_iterate_gcd hd hd3 j n
    rw [h, Nat.gcd_self] at hg
    have hdvd : d ∣ n := by
      have := Nat.gcd_dvd_left n d
      rwa [← hg] at this
    obtain ⟨m, rfl⟩ := hdvd
    rw [stepD_iterate_mul hd] at h
    exact ⟨m, rfl, Nat.eq_of_mul_eq_mul_left hd0 (by simpa using h)⟩
  · rintro ⟨m, rfl, hm⟩
    rw [stepD_iterate_mul hd, hm, mul_one]

open scoped Classical in
/-- Indicator of the basin of the root `d` under `3n + d`. -/
noncomputable def rootInd (d n : ℕ) : Bool := decide (n ∈ basinD d d)

/-- **The same automaticity equivalence holds inside systems with several cycles.** For every
odd `d` prime to `3` (in particular `d = 5, 11, 13`) and every base `k ≥ 2`, the indicator of
the basin of the root `d` under `3n + d` is `k`-automatic iff `Collatz.Conjecture` holds. The
automaticity statement does not see whether the ambient system coalesces. -/
theorem scaled_root_basin_automatic_iff {d k : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d)
    (hk : 2 ≤ k) : IsKAutomatic k (rootInd d) ↔ Collatz.Conjecture := by
  have hd0 : 0 < d := by omega
  constructor
  · intro hauto
    have h := isKAutomatic_comp_affine (by omega : 1 ≤ k) d 0 hauto
    have heq : (fun n : ℕ => rootInd d (d * n + 0)) = collatzInd := by
      funext n
      unfold rootInd collatzInd
      rw [Nat.add_zero, decide_eq_decide, basinD_root_iff hd]
      show _ ↔ (0 < n ∧ ∃ k : ℕ, Collatz.iter k n = 1)
      simp only [iter_eq_iterate]
    rw [heq] at h
    exact (conjecture_iff_kAutomatic_unconditional hk).mpr h
  · intro hconj
    have heq : rootInd d = fun n : ℕ => decide ((decide (0 < n), n % d) = (true, 0)) := by
      funext n
      unfold rootInd
      rw [decide_eq_decide, Prod.mk.injEq, decide_eq_true_eq]
      constructor
      · intro hmem
        have hg := basinD_gcd hd hd3 hmem
        rw [Nat.gcd_self] at hg
        have hdvd : d ∣ n := by
          have := Nat.gcd_dvd_left n d
          rwa [hg] at this
        exact ⟨hmem.1, Nat.mod_eq_zero_of_dvd hdvd⟩
      · rintro ⟨hn, hmod⟩
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hm : 0 < m := Nat.pos_of_mul_pos_left hn
        obtain ⟨t, ht⟩ := hconj m hm
        exact (basinD_root_iff hd m).mpr ⟨hm, t, by rw [← iter_eq_iterate]; exact ht⟩
    rw [heq]
    exact isKAutomatic_comp_left (fun q : Bool × ℕ => decide (q = (true, 0)))
      (isKAutomatic_prod (isKAutomatic_pos_indicator k (by omega)) (isKAutomatic_mod k d hd0))

/-- **`3n + d` does not coalesce, with the same root tree.** For odd `d > 1` prime to `3`
(e.g. `d ∈ {5, 11, 13}`), the start `1` never reaches the root `d`. -/
theorem scaled_root_not_coalescing {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d) (hd1 : 1 < d) :
    1 ∉ basinD d d := by
  intro h
  have hg := basinD_gcd hd hd3 h
  rw [Nat.gcd_self, Nat.gcd_one_left] at hg
  omega

end AutomaticityAudit

/-! ## Strike 2d — finite-depth root-tree invariants are local -/

section TreeLocality

open Collatz.Wave14.SignSensitiveBackwardTree

/-- The frozen map with one fixed point grafted in at `c`. -/
def graft (c n : ℕ) : ℕ := if n = c then c else Collatz.step n

theorem graft_of_ne {c n : ℕ} (h : n ≠ c) : graft c n = Collatz.step n := by
  simp [graft, h]

theorem graft_fixed (c j : ℕ) : (graft c)^[j] c = c := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; simpa [graft] using ih

/-- A start that reaches `1` in `j` steps of the frozen map is at most `2^j`. -/
theorem le_two_pow_of_reaches_one : ∀ (j n : ℕ), Collatz.step^[j] n = 1 → n ≤ 2 ^ j := by
  intro j
  induction j with
  | zero => intro n h; simpa using h.le
  | succ j ih =>
    intro n h
    rw [Function.iterate_succ_apply] at h
    have h1 := ih _ h
    rw [pow_succ]
    unfold Collatz.step at h1
    split_ifs at h1 <;> omega

/-- **Grafting a cycle above `2^D` leaves the depth-`D` root tree untouched.** -/
theorem graft_root_tree_iff {D c : ℕ} (hc : 2 ^ D < c) :
    ∀ (j n : ℕ), j ≤ D → ((graft c)^[j] n = 1 ↔ Collatz.step^[j] n = 1) := by
  have hc1 : 1 < c := lt_of_le_of_lt (Nat.one_le_two_pow) hc
  intro j
  induction j with
  | zero => intro n _; rfl
  | succ j ih =>
    intro n hj
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases hn : n = c
    · subst hn
      constructor
      · intro h
        have : graft n n = n := by simp [graft]
        rw [this, graft_fixed] at h
        omega
      · intro h
        have hle := le_two_pow_of_reaches_one (j + 1) n (by rw [Function.iterate_succ_apply]; exact h)
        have : 2 ^ (j + 1) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hj
        omega
    · rw [graft_of_ne hn]
      exact ih _ (by omega)

/-- **Finite-depth root-tree invariants cannot force coalescence.** For every depth `D` and
every bound `B` there is a map `T` that agrees with the frozen map on `[0, B]`, has exactly the
same depth-`D` backward tree of `1` (hence the same value of every invariant computed from that
tree: branching, dead leaves, positivity blocks, first live child, residue coverage), and
carries a cycle above `max(B, 2^71)` that never reaches `1`. -/
theorem finite_depth_root_tree_blind (D B : ℕ) :
    ∃ (T : ℕ → ℕ) (c : ℕ), B < c ∧ 2 ^ 71 < c ∧ (∀ n, n ≠ c → T n = Collatz.step n) ∧
      (∀ j n : ℕ, j ≤ D → (T^[j] n = 1 ↔ Collatz.step^[j] n = 1)) ∧
      (∀ j : ℕ, T^[j] c = c) ∧ c ≠ 1 := by
  obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℕ, B < c ∧ 2 ^ 71 < c ∧ 2 ^ D < c :=
    ⟨max B (max (2 ^ 71) (2 ^ D)) + 1, by omega, by omega, by omega⟩
  refine ⟨graft c, c, h1, h2, fun n hn => graft_of_ne hn, graft_root_tree_iff h3,
    graft_fixed c, ?_⟩
  have : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

/-- **Wave 14B's positivity-block invariant reads the label of the root, not the tree.** For
every odd `d > 1` prime to `3`, the root `1` of `3n + d` has a positivity block
(`HasPositivityBlock d`), while the root `d` of the same map has none: every congruence-valid
backward slot `2^k (d a) ≡ d (mod 3)` at a node `d a` of its tree is positive. That second tree
is the `3n + 1` root tree (`scaled_root_tree_iff`), inside a map with other cycles. -/
theorem positivity_block_is_label_dependent {d : ℕ} (hd : d % 2 = 1) (hd3 : ¬ 3 ∣ d)
    (hd1 : 1 < d) :
    HasPositivityBlock (d : ℤ) ∧
      ∀ (a k : ℕ), 0 < a → 1 ≤ k → (d : ℤ) < 2 ^ k * ((d : ℤ) * a) := by
  refine ⟨?_, ?_⟩
  · have hne : ¬ ¬ HasPositivityBlock (d : ℤ) := by
      intro hno
      have h := (pos_odd_no_positivity_block_iff (d := (d : ℤ)) (by exact_mod_cast (by omega : 0 < d))
        (by omega) (by exact_mod_cast hd3)).mp hno
      have : d = 1 := by exact_mod_cast h
      omega
    exact not_not.mp hne
  · intro a k ha hk
    have h2 : (2 : ℤ) ≤ 2 ^ k := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hd0 : (0 : ℤ) < d := by exact_mod_cast (by omega : 0 < d)
    have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_le_mul h2 ha1 (by norm_num) (by positivity)]

open Collatz.Wave14.DilationInvariance in
/-- **The instances `d = 5, 11, 13`.** Each of `3n + 5`, `3n + 11`, `3n + 13` has a cycle
through `1` that is disjoint from the basin of its root `d`; the depth-`j` root tree of `d` is
the scaled `3n + 1` root tree for every `j`; the root-basin indicator is `k`-automatic iff
`Collatz.Conjecture`; and Wave 14B's positivity block is present at the root `1`. -/
theorem three_n_plus_d_instances {d : ℕ} (hd : d = 5 ∨ d = 11 ∨ d = 13) {k : ℕ} (hk : 2 ≤ k) :
    (∃ j : ℕ, 0 < j ∧ (Collatz.Wave12.RedTeam.stepD d)^[j] 1 = 1) ∧
    1 ∉ Collatz.Wave12.RedTeam.basinD d d ∧
    (∀ j n : ℕ, (Collatz.Wave12.RedTeam.stepD d)^[j] n = d ↔
      ∃ m : ℕ, n = d * m ∧ Collatz.step^[j] m = 1) ∧
    (IsKAutomatic k (rootInd d) ↔ Collatz.Conjecture) ∧
    HasPositivityBlock (d : ℤ) := by
  rcases hd with rfl | rfl | rfl
  · exact ⟨⟨4, by decide, by decide⟩, scaled_root_not_coalescing (by decide) (by decide) (by decide),
      scaled_root_tree_iff (by decide) (by decide),
      scaled_root_basin_automatic_iff (by decide) (by decide) hk,
      (positivity_block_is_label_dependent (d := 5) (by decide) (by decide) (by decide)).1⟩
  · exact ⟨⟨8, by decide, by decide⟩, scaled_root_not_coalescing (by decide) (by decide) (by decide),
      scaled_root_tree_iff (by decide) (by decide),
      scaled_root_basin_automatic_iff (by decide) (by decide) hk,
      (positivity_block_is_label_dependent (d := 11) (by decide) (by decide) (by decide)).1⟩
  · exact ⟨⟨5, by decide, by decide⟩, scaled_root_not_coalescing (by decide) (by decide) (by decide),
      scaled_root_tree_iff (by decide) (by decide),
      scaled_root_basin_automatic_iff (by decide) (by decide) hk,
      (positivity_block_is_label_dependent (d := 13) (by decide) (by decide) (by decide)).1⟩

end TreeLocality

end Strike2

section Strike3

open Collatz.Theory

/-! ## Strike 3a — what the `6.8` moving shift buys at a fixed floor -/

section T14Ceiling

open Collatz.Wave3.TwoSidedCycles Collatz.Wave5A Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.SymmetricPadeAndThreeVarDet Collatz.Wave13D

/-- **The T14 chain.** Window `1/(82 K)` composed with T14's budget
`K ≤ 44 m h (√2.4261)^m`. -/
theorem t14_window_chain {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (hx : 0 < x) (minv : ∀ v ∈ circuitValleys x cs, x ≤ v)
    (hcut : 44 * cs.length * bitHeight x * Real.sqrt (24261 / 10000) ^ cs.length ≤ 10 ^ 105) :
    (x : ℝ) < 82 * cs.length *
      (44 * cs.length * bitHeight x * Real.sqrt (24261 / 10000) ^ cs.length) := by
  have bud := multiCircuit_effective_frac p hx
  have hKr : (circuitOdds cs : ℝ) ≤ 10 ^ 105 := bud.trans hcut
  have hK : circuitOdds cs ≤ 10 ^ 105 := by exact_mod_cast hKr
  have test := t13_sharp_valley_test p ne hx minv hK
  have testr : (x : ℝ) < 82 * cs.length * circuitOdds cs := by exact_mod_cast test
  exact testr.trans_le (mul_le_mul_of_nonneg_left bud (by positivity))

/-- The closing inequality `c m · 44 m (F+1) (√2.4261)^m ≤ 2^F` of the T14 chain at the dyadic
shell `[2^F, 2^(F+1))`, squared and cleared of denominators. -/
def closesLin14 (c m F : ℕ) : Bool :=
  decide ((c * m * (44 * m * (F + 1))) ^ 2 * 24261 ^ m ≤ 4 ^ F * 10000 ^ m)

/-- The budget `44 m (F+1) (√2.4261)^m ≤ Kmax`. -/
def budgetLe14 (m F Kmax : ℕ) : Bool :=
  decide ((44 * m * (F + 1)) ^ 2 * 24261 ^ m ≤ Kmax ^ 2 * 10000 ^ m)

private theorem sqrt_form14 {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 * (24261 / 10000 : ℝ) ^ m ≤ b ^ 2) :
    a * Real.sqrt (24261 / 10000) ^ m ≤ b := by
  have hs : Real.sqrt (24261 / 10000) ^ 2 = 24261 / 10000 := Real.sq_sqrt (by norm_num)
  have h2 : (a * Real.sqrt (24261 / 10000) ^ m) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hs]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) hb (by norm_num)).mp h2

theorem closesLin14_sound {c m F : ℕ} (h : closesLin14 c m F = true) :
    (c : ℝ) * m * (44 * m * (F + 1) * Real.sqrt (24261 / 10000) ^ m) ≤ 2 ^ F := by
  have hn : (c * m * (44 * m * (F + 1))) ^ 2 * 24261 ^ m ≤ 4 ^ F * 10000 ^ m := by
    simpa [closesLin14] using h
  have hr : ((c : ℝ) * m * (44 * m * (F + 1))) ^ 2 * 24261 ^ m ≤ 4 ^ F * 10000 ^ m := by
    exact_mod_cast hn
  have h1 : ((c : ℝ) * m * (44 * m * (F + 1))) ^ 2 * (24261 / 10000) ^ m ≤ (2 ^ F) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have e : ((2 : ℝ) ^ F) ^ 2 = 4 ^ F := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [e]
    exact hr
  have := sqrt_form14 (by positivity) (by positivity) h1
  calc (c : ℝ) * m * (44 * m * (F + 1) * Real.sqrt (24261 / 10000) ^ m)
      = (c : ℝ) * m * (44 * m * (F + 1)) * Real.sqrt (24261 / 10000) ^ m := by ring
    _ ≤ 2 ^ F := this

theorem budgetLe14_sound {m F Kmax : ℕ} (h : budgetLe14 m F Kmax = true) :
    44 * (m : ℝ) * (F + 1) * Real.sqrt (24261 / 10000) ^ m ≤ Kmax := by
  have hn : (44 * m * (F + 1)) ^ 2 * 24261 ^ m ≤ Kmax ^ 2 * 10000 ^ m := by
    simpa [budgetLe14] using h
  have hr : (44 * (m : ℝ) * (F + 1)) ^ 2 * 24261 ^ m ≤ (Kmax : ℝ) ^ 2 * 10000 ^ m := by
    exact_mod_cast hn
  have h1 : (44 * (m : ℝ) * (F + 1)) ^ 2 * (24261 / 10000) ^ m ≤ (Kmax : ℝ) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hr
  exact sqrt_form14 (by positivity) (by positivity) h1

/-- **Soundness of the T14 closing predicate.** If the T14 chain closes at the shell `F` and
its budget is inside the `10^105` window, no cycle with `m` circuits has its least valley in
`[2^F, 2^(F+1))`. -/
theorem t14_window_excludes_shell {m F x : ℕ} {cs : List Circuit}
    (hc : closesLin14 82 m F = true) (hb : budgetLe14 m F (10 ^ 105) = true)
    (p : CircuitPath x cs x) (ne : cs ≠ []) (len : cs.length = m)
    (minv : ∀ v ∈ circuitValleys x cs, x ≤ v) (lo : 2 ^ F ≤ x) (hi : x < 2 ^ (F + 1)) :
    False := by
  subst len
  have hx : 0 < x := lt_of_lt_of_le (by positivity) lo
  have hbh := bitHeight_le_of_lt hi
  have hs : (0 : ℝ) ≤ Real.sqrt (24261 / 10000) ^ cs.length := by positivity
  have hmono : 44 * (cs.length : ℝ) * bitHeight x * Real.sqrt (24261 / 10000) ^ cs.length ≤
      44 * (cs.length : ℝ) * (F + 1) * Real.sqrt (24261 / 10000) ^ cs.length :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbh (by positivity)) hs
  have hbud := budgetLe14_sound hb
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbud
  have chain := t14_window_chain p ne hx minv (hmono.trans hbud)
  have hcl := closesLin14_sound hc
  push_cast at hcl
  have lo' : (2 : ℝ) ^ F ≤ x := by exact_mod_cast lo
  have h82 : 82 * (cs.length : ℝ) *
      (44 * cs.length * bitHeight x * Real.sqrt (24261 / 10000) ^ cs.length) ≤
      82 * (cs.length : ℝ) *
        (44 * cs.length * (F + 1) * Real.sqrt (24261 / 10000) ^ cs.length) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  linarith

/-- **Exact ceilings of the T14 chain: no circuit gained.** With T14's proved constants (window
`1/(82 K)`, budget `44 m h (√2.4261)^m`) the chain closes exactly `64` circuits at the floor
`2^71` and exactly `106` at `2^100` — the same counts as T13's chain
(`Wave13D.t13_exact_ceilings`), and inside the `10^105` window in both cases. -/
theorem t14_exact_ceilings :
    (closesLin14 82 64 71 = true ∧ closesLin14 82 65 71 = false) ∧
    (closesLin14 82 106 100 = true ∧ closesLin14 82 107 100 = false) ∧
    budgetLe14 65 71 (10 ^ 105) = true ∧ budgetLe14 107 100 (10 ^ 105) = true := by
  decide +kernel

/-- **T14 never beats T13 below the floor `2^163`.** For every floor exponent `F ≤ 162` and
every circuit count `m ≤ 260`, whatever the T14 chain closes the T13 chain closes too. -/
theorem t14_no_gain_below_163 :
    (List.range 163).all (fun F => (List.range 261).all
      (fun m => !closesLin14 82 m F || closesLin 82 m F)) = true := by
  decide +kernel

/-- **First gain and first loss.** The T14 chain first closes one more circuit than T13 at the
floor `2^163` (`201` against `200`); at the floor `2^36` it closes one circuit **fewer**
(`16` against `17`), because its prefactor is `44` instead of `41`. -/
theorem t14_first_gain_and_loss :
    (closesLin14 82 201 163 = true ∧ closesLin 82 201 163 = false ∧
      closesLin 82 200 163 = true) ∧
    (closesLin 82 17 36 = true ∧ closesLin14 82 17 36 = false ∧
      closesLin14 82 16 36 = true) := by
  decide +kernel

/-- **All floors below `2^163` where T14 closes fewer circuits than T13.** At the floors
`2^36`, `2^44`, `2^61`, `2^84` and `2^99` the T14 chain closes one circuit fewer
(`16/17`, `26/27`, `49/50`, `82/83`, `104/105`). -/
theorem t14_loss_floors :
    (closesLin 82 17 36 = true ∧ closesLin14 82 17 36 = false) ∧
    (closesLin 82 27 44 = true ∧ closesLin14 82 27 44 = false) ∧
    (closesLin 82 50 61 = true ∧ closesLin14 82 50 61 = false) ∧
    (closesLin 82 83 84 = true ∧ closesLin14 82 83 84 = false) ∧
    (closesLin 82 105 99 = true ∧ closesLin14 82 105 99 = false) := by
  decide +kernel

end T14Ceiling

/-! ## Strike 3b — the height exponent of T14's three-logarithm bound -/

section ThreeLogWall

open Collatz.Theory.SymmetricPadeAndThreeVarDet Collatz.Wave14A

/-- The Schwarz exponent is at most `n · min(W, ⌊√(2n)⌋)`: layers `T > √(2n)` contribute
nothing. -/
theorem schwarzExponent₂_le (n W : ℕ) :
    schwarzExponent₂ n W ≤ n * min W (Nat.sqrt (2 * n)) := by
  unfold schwarzExponent₂
  set s := Nat.sqrt (2 * n) with hs
  have hzero : ∀ T ∈ Finset.Icc 1 W, n - (T + 1).choose 2 ≠ 0 → T ≤ s := by
    intro T _ hne
    by_contra hT
    have hT' : s + 1 ≤ T := by omega
    have h1 : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
    have h2 : (s + 1) * (s + 1) ≤ T * T := Nat.mul_le_mul hT' hT'
    have h3 : (T + 1).choose 2 = (T + 1) * T / 2 := by
      rw [Nat.choose_two_right]; simp
    have h4 : n ≤ (T + 1) * T / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      nlinarith
    apply hne
    rw [h3]
    omega
  calc ∑ T ∈ Finset.Icc 1 W, (n - (T + 1).choose 2)
      = ∑ T ∈ (Finset.Icc 1 W).filter (fun T => T ≤ s), (n - (T + 1).choose 2) :=
        (Finset.sum_filter_of_ne hzero).symm
    _ ≤ ∑ _T ∈ (Finset.Icc 1 W).filter (fun T => T ≤ s), n :=
        Finset.sum_le_sum (fun T _ => Nat.sub_le _ _)
    _ = ((Finset.Icc 1 W).filter (fun T => T ≤ s)).card * n := by simp
    _ ≤ (Finset.Icc 1 (min W s)).card * n := by
        refine Nat.mul_le_mul_right _ (Finset.card_le_card ?_)
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_Icc] at hT ⊢
        exact ⟨hT.1.1, le_min hT.1.2 hT.2⟩
    _ = n * min W s := by rw [Nat.card_Icc]; simp [Nat.mul_comm]

/-- **Shape of the three-log budget.** The analytic budget of
`three_log_collatz_of_zero_estimate` forces
`q^min(W, ⌊√(2N)⌋) · Rad^(K₁+K₂) · exp(L log 3 · Rad / m) · d^(R₂ L) < 1`, `N = K₁ K₂ L`. -/
theorem three_log_budget_shape {K₁ K₂ L R₂ W m d e : ℕ} (hm : 0 < m)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    1 ≤ K₁ * (K₂ * L) ∧
    q ^ min W (Nat.sqrt (2 * (K₁ * (K₂ * L)))) *
      (Rad ^ (K₁ + K₂) * Real.exp (L * Real.log 3 * Rad / m) * (d : ℝ) ^ (R₂ * L)) < 1 := by
  set N := K₁ * (K₂ * L) with hN
  have hN1 : 1 ≤ N := by
    by_contra h0
    have h0' : N = 0 := by omega
    rw [h0'] at hbudget
    simp [schwarzExponent₂] at hbudget
  refine ⟨hN1, ?_⟩
  set s' := min W (Nat.sqrt (2 * N)) with hs'
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hRad0 : (0 : ℝ) ≤ Rad := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : (L : ℝ) * Real.log 3 * Rad / m ≤
      L * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * Rad / m := by
    apply div_le_div_of_nonneg_right _ hmr.le
    apply mul_le_mul_of_nonneg_right _ hRad0
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    linarith [abs_nonneg (Real.log ((e : ℝ) / d))]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  set A₀ := (L : ℝ) * Real.log 3 * Rad / m with hA₀
  set A := (L : ℝ) * (Real.log 3 + |Real.log ((e : ℝ) / d)|) * Rad / m with hAdef
  set X := q ^ s' * (Rad ^ (K₁ + K₂) * Real.exp A₀ * (d : ℝ) ^ (R₂ * L)) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h2 : (q ^ s') ^ N ≤ q ^ schwarzExponent₂ N W := by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one hq.le hq' ?_
    rw [Nat.mul_comm]
    exact schwarzExponent₂_le N W
  have h3 : (Rad ^ (K₁ + K₂) * Real.exp A₀) ^ N ≤ (2 * Rad ^ (K₁ + K₂) * Real.exp A) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have hexp : Real.exp A₀ ≤ Real.exp A := Real.exp_le_exp.mpr hA
    have hR : (0 : ℝ) ≤ Rad ^ (K₁ + K₂) := by positivity
    calc Rad ^ (K₁ + K₂) * Real.exp A₀ ≤ Rad ^ (K₁ + K₂) * Real.exp A :=
          mul_le_mul_of_nonneg_left hexp hR
      _ ≤ 2 * Rad ^ (K₁ + K₂) * Real.exp A := by
          have : 0 ≤ Rad ^ (K₁ + K₂) * Real.exp A := by positivity
          linarith
  have h4 : ((d : ℝ) ^ (R₂ * L)) ^ N = ((d : ℝ) ^ R₂) ^ (L * N) := by
    rw [← pow_mul, ← pow_mul, mul_assoc]
  have hXN : X ^ N ≤ (N.factorial : ℝ) * q ^ schwarzExponent₂ N W *
      (2 * Rad ^ (K₁ + K₂) * Real.exp A) ^ N * ((d : ℝ) ^ R₂) ^ (L * N) := by
    have e : X ^ N = 1 * (q ^ s') ^ N * (Rad ^ (K₁ + K₂) * Real.exp A₀) ^ N *
        ((d : ℝ) ^ (R₂ * L)) ^ N := by
      rw [hX]; ring
    rw [e, h4]
    have p1 : (0 : ℝ) ≤ (q ^ s') ^ N := by positivity
    have p2 : (0 : ℝ) ≤ (Rad ^ (K₁ + K₂) * Real.exp A₀) ^ N := by positivity
    have p3 : (0 : ℝ) ≤ ((d : ℝ) ^ R₂) ^ (L * N) := by positivity
    have p4 : (0 : ℝ) ≤ (N.factorial : ℝ) * q ^ schwarzExponent₂ N W := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul h1 h2 p1 (by positivity)) h3 p2 p4) p3
  by_contra hcon
  have hX1 : 1 ≤ X := not_lt.mp hcon
  have : (1 : ℝ) ≤ X ^ N := one_le_pow₀ hX1
  linarith [hXN.trans_lt hbudget]

/-- **The proved three-log bound decays like `d^(-R₂ L)`.** Under the hypotheses of
`three_log_collatz_of_zero_estimate` the quantity `q^W` that the theorem delivers satisfies
`q^W · d^(R₂ L) < 1`: the lower bound `q^W m / (2 L R₃)` is below `m / (2 L R₃ d^(R₂ L))`. The
exponent on the height `d` is exactly `κ = R₂ L`. -/
theorem three_log_bound_height_exponent {K₁ K₂ L R₂ W m d e : ℕ} (hd : 0 < d) (hm : 0 < m)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    q ^ W * (d : ℝ) ^ (R₂ * L) < 1 := by
  obtain ⟨-, hshape⟩ := three_log_budget_shape (e := e) hm hq hq' hRad hbudget
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : q ^ W ≤ q ^ min W (Nat.sqrt (2 * (K₁ * (K₂ * L)))) :=
    pow_le_pow_of_le_one hq.le hq' (min_le_left _ _)
  have hR : (1 : ℝ) ≤ Rad ^ (K₁ + K₂) := one_le_pow₀ hRad
  have hE : (1 : ℝ) ≤ Real.exp (L * Real.log 3 * Rad / m) := by
    apply Real.one_le_exp
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ (R₂ * L) := by positivity
  have hY : (d : ℝ) ^ (R₂ * L) ≤
      Rad ^ (K₁ + K₂) * Real.exp (L * Real.log 3 * Rad / m) * (d : ℝ) ^ (R₂ * L) := by
    have : (1 : ℝ) ≤ Rad ^ (K₁ + K₂) * Real.exp (L * Real.log 3 * Rad / m) := by nlinarith
    nlinarith
  calc q ^ W * (d : ℝ) ^ (R₂ * L)
      ≤ q ^ min W (Nat.sqrt (2 * (K₁ * (K₂ * L)))) *
          (Rad ^ (K₁ + K₂) * Real.exp (L * Real.log 3 * Rad / m) * (d : ℝ) ^ (R₂ * L)) :=
        mul_le_mul hpow hY hD (by positivity)
    _ < 1 := hshape

/-- **A zero estimate needs at least as many points as monomials.** -/
theorem zeroEstimate_column_count {α₁ α₂ α₃ : ℚ} {b₁ b₂ b₃ : ℤ} {K₁ K₂ L R₁ R₂ R₃ : ℕ}
    (hz : ThreeLogZeroEstimate α₁ α₂ α₃ b₁ b₂ b₃ K₁ K₂ L R₁ R₂ R₃) :
    K₁ * (K₂ * L) ≤ (R₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := by
  classical
  let A : Matrix (Fin (R₁ + 1) × Fin (R₂ + 1) × Fin (R₃ + 1)) (Fin K₁ × Fin K₂ × Fin L) ℚ :=
    Matrix.of fun c i => (((c.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₁) ^ (i.1 : ℕ) *
      (((c.2.1 : ℕ) : ℚ) * b₃ - (c.2.2 : ℕ) * b₂) ^ (i.2.1 : ℕ) *
      (α₁ ^ (c.1 : ℕ) * α₂ ^ (c.2.1 : ℕ) * α₃ ^ (c.2.2 : ℕ)) ^ (i.2.2 : ℕ)
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    refine hz g (fun r s t => ?_)
    have h := congrFun hg (r, s, t)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using h

private theorem wall_split {n s : ℕ} {q Rad E D : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hqRad : 1 ≤ q * Rad) (hRad : 1 ≤ Rad) (hE : 1 ≤ E) (hD : 1 ≤ D)
    (h : q ^ s * (Rad ^ n * E * D) < 1) : n < s ∧ q ^ s * E < 1 := by
  have hR0 : (0 : ℝ) ≤ Rad := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hRn0 : (0 : ℝ) ≤ Rad ^ n := pow_nonneg hR0 n
  have hR1 : (1 : ℝ) ≤ Rad ^ n := one_le_pow₀ hRad
  have hqs0 : (0 : ℝ) < q ^ s := pow_pos hq s
  have hRE : (0 : ℝ) ≤ Rad ^ n * E := mul_nonneg hRn0 hE0
  constructor
  · by_contra hle
    have hle' : s ≤ n := not_lt.mp hle
    have h1 : q ^ n ≤ q ^ s := pow_le_pow_of_le_one hq.le hq' hle'
    have h2 : (1 : ℝ) ≤ q ^ n * Rad ^ n := by
      rw [← mul_pow]
      exact one_le_pow₀ hqRad
    have h3 : q ^ n * Rad ^ n ≤ q ^ s * Rad ^ n := mul_le_mul_of_nonneg_right h1 hRn0
    have h4 : Rad ^ n ≤ Rad ^ n * E * D := by
      calc Rad ^ n = Rad ^ n * 1 * 1 := by ring
        _ ≤ Rad ^ n * E * D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hE hRn0) hD zero_le_one hRE
    have h5 : q ^ s * Rad ^ n ≤ q ^ s * (Rad ^ n * E * D) :=
      mul_le_mul_of_nonneg_left h4 hqs0.le
    linarith
  · have h4 : E ≤ Rad ^ n * E * D := by
      calc E = 1 * E * 1 := by ring
        _ ≤ Rad ^ n * E * D :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR1 hE0) hD zero_le_one hRE
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 hqs0.le) h

private theorem wall_split_k {n s k : ℕ} {q Rad E D : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hkR : (k : ℝ) ≤ q * Rad) (hqk : 1 ≤ q * k) (hRad : 1 ≤ Rad) (hE : 1 ≤ E) (hD : 1 ≤ D)
    (hns : n < s) (h : q ^ s * (Rad ^ n * E * D) < 1) : 2 * n < s := by
  by_contra hle
  have hle' : s - n ≤ n := by omega
  have hR0 : (0 : ℝ) ≤ Rad := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hRn0 : (0 : ℝ) ≤ Rad ^ n := pow_nonneg hR0 n
  have hqs0 : (0 : ℝ) < q ^ s := pow_pos hq s
  have hRE : (0 : ℝ) ≤ Rad ^ n * E := mul_nonneg hRn0 hE0
  have h4 : Rad ^ n ≤ Rad ^ n * E * D := by
    calc Rad ^ n = Rad ^ n * 1 * 1 := by ring
      _ ≤ Rad ^ n * E * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE hRn0) hD zero_le_one hRE
  have h5 : q ^ s * Rad ^ n ≤ q ^ s * (Rad ^ n * E * D) :=
    mul_le_mul_of_nonneg_left h4 hqs0.le
  have hsplit : q ^ s = q ^ (s - n) * q ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have h1 : q ^ n ≤ q ^ (s - n) := pow_le_pow_of_le_one hq.le hq' hle'
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2 : (k : ℝ) ^ n ≤ q ^ n * Rad ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hk0 hkR n
  have h3 : (1 : ℝ) ≤ q ^ n * (k : ℝ) ^ n := by
    rw [← mul_pow]
    exact one_le_pow₀ hqk
  have h6 : q ^ n * (k : ℝ) ^ n ≤ q ^ (s - n) * (q ^ n * Rad ^ n) :=
    mul_le_mul h1 h2 (pow_nonneg hk0 n) (pow_nonneg hq.le _)
  have h7 : q ^ (s - n) * (q ^ n * Rad ^ n) = q ^ s * Rad ^ n := by
    rw [hsplit]
    ring
  linarith

private theorem wall_L {K₁ K₂ L s : ℕ} (hsK : K₁ + K₂ < s)
    (hss : s * s ≤ 2 * (K₁ * (K₂ * L))) : 3 ≤ L := by
  by_contra hL
  have hL2 : L ≤ 2 := by omega
  have h1 : (K₁ + K₂ + 1) * (K₁ + K₂ + 1) ≤ s * s := Nat.mul_le_mul hsK hsK
  have h2 : K₁ * (K₂ * L) ≤ K₁ * (K₂ * 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL2)
  have h3 : (K₁ + K₂ + 1) * (K₁ + K₂ + 1) ≤ 2 * (K₁ * (K₂ * 2)) := by omega
  zify at h3
  have hK₁ : (0 : ℤ) ≤ (K₁ : ℤ) := Nat.cast_nonneg K₁
  have hK₂ : (0 : ℤ) ≤ (K₂ : ℤ) := Nat.cast_nonneg K₂
  nlinarith [sq_nonneg ((K₁ : ℤ) - K₂)]

private theorem wall_L9 {K₁ K₂ L s : ℕ} (hsK : 2 * (K₁ + K₂) < s)
    (hss : s * s ≤ 2 * (K₁ * (K₂ * L))) : 9 ≤ L := by
  by_contra hL
  have hL8 : L ≤ 8 := by omega
  have h1 : (2 * (K₁ + K₂) + 1) * (2 * (K₁ + K₂) + 1) ≤ s * s := Nat.mul_le_mul hsK hsK
  have h2 : K₁ * (K₂ * L) ≤ K₁ * (K₂ * 8) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL8)
  have h3 : (2 * (K₁ + K₂) + 1) * (2 * (K₁ + K₂) + 1) ≤ 2 * (K₁ * (K₂ * 8)) := by omega
  zify at h3
  have hK₁ : (0 : ℤ) ≤ (K₁ : ℤ) := Nat.cast_nonneg K₁
  have hK₂ : (0 : ℤ) ≤ (K₂ : ℤ) := Nat.cast_nonneg K₂
  nlinarith [sq_nonneg ((K₁ : ℤ) - K₂)]

private theorem log_three_mul_exp_one : (2984 / 1000 : ℝ) < Real.log 3 * Real.exp 1 := by
  have he : (27182 / 10000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hl3 : (10986 / 10000 : ℝ) < Real.log 3 := by
    have := Real.log_three_gt_d9
    linarith
  calc (2984 / 1000 : ℝ) < 10986 / 10000 * (27182 / 10000) := by norm_num
    _ < Real.log 3 * Real.exp 1 := mul_lt_mul'' hl3 he (by norm_num) (by norm_num)

/-- The exponential factor of the budget: `L log 3 (R₁ + R₃/2) < s · q log(1/q)`. -/
private theorem wall_log {L R₁ R₃ s k m : ℕ} (hm : 0 < m) (hkm : m ≤ 2 * k)
    {q Rad : ℝ} (hq : 0 < q) (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad)
    (hexp : q ^ s * Real.exp (L * Real.log 3 * Rad / m) < 1) :
    (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) < s * (q * (-Real.log q)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hqs0 : (0 : ℝ) < q ^ s := pow_pos hq s
  have hlogE : (s : ℝ) * Real.log q + L * Real.log 3 * Rad / m < 0 := by
    have h := Real.log_neg (mul_pos hqs0 (Real.exp_pos _)) hexp
    rw [Real.log_mul hqs0.ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h
    exact h
  have hR3 : (0 : ℝ) ≤ (R₃ : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hB : ((R₁ : ℝ) + R₃ / 2) * m ≤ q * Rad := by
    have hk2 : (m : ℝ) ≤ 2 * k := by exact_mod_cast hkm
    have := mul_le_mul_of_nonneg_left hk2 hR3
    linarith
  have hLl : (0 : ℝ) ≤ (L : ℝ) * Real.log 3 := mul_nonneg hL0 hlog3.le
  have h2 : (L : ℝ) * Real.log 3 * Rad / m < s * (-Real.log q) := by linarith
  have h3 : (L : ℝ) * Real.log 3 * Rad < s * (-Real.log q) * m := by
    rwa [div_lt_iff₀ hmr] at h2
  have h4 := mul_le_mul_of_nonneg_left hB hLl
  have h6 := mul_lt_mul_of_pos_left h3 hq
  have h5 : (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) * m < s * (q * (-Real.log q)) * m := by
    calc (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) * m
        = L * Real.log 3 * (((R₁ : ℝ) + R₃ / 2) * m) := by ring
      _ ≤ L * Real.log 3 * (q * Rad) := h4
      _ = q * (L * Real.log 3 * Rad) := by ring
      _ < q * (s * (-Real.log q) * m) := h6
      _ = s * (q * (-Real.log q)) * m := by ring
  exact lt_of_mul_lt_mul_right h5 hmr.le

/-- General case: `q log(1/q) ≤ 1/e`. -/
private theorem wall_real {L R₁ R₃ s k m : ℕ} (hm : 0 < m) (hkm : m ≤ 2 * k)
    {q Rad : ℝ} (hq : 0 < q) (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad)
    (hexp : q ^ s * Real.exp (L * Real.log 3 * Rad / m) < 1) :
    1492 * (L * (2 * R₁ + R₃)) < 1000 * s := by
  have hlog := wall_log hm hkm hq hu hexp
  have hqe : (0 : ℝ) < q * Real.exp 1 := mul_pos hq (Real.exp_pos 1)
  have hlogq : -Real.log q ≤ 1 / (q * Real.exp 1) := by
    have hpos : (0 : ℝ) < 1 / (q * Real.exp 1) := one_div_pos.mpr hqe
    have h := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv, Real.log_mul hq.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    rw [one_div]
    linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (R₁ : ℝ) + R₃ / 2 := by positivity
  have h1 : q * (-Real.log q) ≤ (Real.exp 1)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hlogq hq.le
    have e : q * (1 / (q * Real.exp 1)) = (Real.exp 1)⁻¹ := by
      rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    rw [e] at h
    exact h
  have h2 : (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) < s * (Real.exp 1)⁻¹ :=
    lt_of_lt_of_le hlog (mul_le_mul_of_nonneg_left h1 hs0)
  have h5 : (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) * Real.exp 1 < s := by
    have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
    rwa [mul_assoc (s : ℝ), inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one] at h
  have hLB : (0 : ℝ) ≤ (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) := mul_nonneg hL0 hB0
  have h6 : (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) * (2984 / 1000) ≤
      L * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) * Real.exp 1 := by
    have := mul_le_mul_of_nonneg_left log_three_mul_exp_one.le hLB
    calc (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) * (2984 / 1000)
        ≤ L * ((R₁ : ℝ) + R₃ / 2) * (Real.log 3 * Real.exp 1) := this
      _ = L * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) * Real.exp 1 := by ring
  have h7 : (1492 * ((L : ℝ) * (2 * R₁ + R₃)) : ℝ) < 1000 * s := by
    have e : (1492 * ((L : ℝ) * (2 * R₁ + R₃)) : ℝ) =
        1000 * (L * ((R₁ : ℝ) + R₃ / 2) * (2984 / 1000)) := by ring
    linarith
  exact_mod_cast h7

/-- Small `q`: if `q k < 1` with `k ≥ 100` then `q log(1/q) ≤ 0.0629`. -/
private theorem wall_real_small {L R₁ R₃ s k m : ℕ} (hm : 0 < m) (hkm : m ≤ 2 * k)
    (hk : 100 ≤ k) {q Rad : ℝ} (hq : 0 < q) (hqk : q * k < 1)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad)
    (hexp : q ^ s * Real.exp (L * Real.log 3 * Rad / m) < 1) :
    5493 * (L * (2 * R₁ + R₃)) < 629 * s := by
  have hlog := wall_log hm hkm hq hu hexp
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he : (27182 / 10000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hl3lo : (10986 / 10000 : ℝ) < Real.log 3 := by
    have := Real.log_three_gt_d9
    linarith
  have hl3hi : Real.log 3 < 10987 / 10000 := by
    have := Real.log_three_lt_d9
    linarith
  have hq100 : q ≤ 1 / 100 := by
    have hk' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left hk' hq.le
    linarith
  have hqe : (0 : ℝ) < Real.exp 1 * q := mul_pos (Real.exp_pos 1) hq
  have h9 : (0 : ℝ) < 3 ^ 2 * (Real.exp 1 * q) := by positivity
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr h9)
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hqe.ne', Real.log_pow,
    Real.log_mul (Real.exp_pos 1).ne' hq.ne', Real.log_exp] at h
  have h1 : -Real.log q ≤ (3 ^ 2 * (Real.exp 1 * q))⁻¹ + 2 * Real.log 3 := by
    push_cast at h
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hq.le
  have h3 : q * (3 ^ 2 * (Real.exp 1 * q))⁻¹ ≤ 409 / 10000 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h9 (by norm_num)]
    have := mul_le_mul_of_nonneg_right he.le hq.le
    linarith
  have h4 : q * Real.log 3 ≤ 1 / 100 * (10987 / 10000) :=
    mul_le_mul hq100 hl3hi.le hlog3.le (by norm_num)
  have h6 : q * (-Real.log q) ≤ 629 / 10000 := by
    rw [mul_add] at h2
    linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (R₁ : ℝ) + R₃ / 2 := by positivity
  have hLB : (0 : ℝ) ≤ (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) := mul_nonneg hL0 hB0
  have h7 : (L : ℝ) * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) < s * (629 / 10000) :=
    lt_of_lt_of_le hlog (mul_le_mul_of_nonneg_left h6 hs0)
  have h8 : (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) * (10986 / 10000) ≤
      L * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) := by
    have := mul_le_mul_of_nonneg_left hl3lo.le hLB
    calc (L : ℝ) * ((R₁ : ℝ) + R₃ / 2) * (10986 / 10000)
        ≤ L * ((R₁ : ℝ) + R₃ / 2) * Real.log 3 := this
      _ = L * Real.log 3 * ((R₁ : ℝ) + R₃ / 2) := by ring
  have h10 : (5493 * ((L : ℝ) * (2 * R₁ + R₃)) : ℝ) < 629 * s := by
    have e : (5493 * ((L : ℝ) * (2 * R₁ + R₃)) : ℝ) =
        10000 * (L * ((R₁ : ℝ) + R₃ / 2) * (10986 / 10000)) := by ring
    linarith
  exact_mod_cast h10

/-- Column count against the exponential constraint: `c L T < e s`, `s² ≤ 2N`,
`N ≤ (R₁+1)(R₂+1)(R₃+1)` and `4 e² r ≤ (c L₀)²` force `R₂ ≥ r`. -/
private theorem wall_nat {L L₀ R₁ R₂ R₃ s N c e r : ℕ} (hL : L₀ ≤ L) (hR₃ : 1 ≤ R₃)
    (hnat : c * (L * (2 * R₁ + R₃)) < e * s) (hss : s * s ≤ 2 * N)
    (hcol : N ≤ (R₁ + 1) * ((R₂ + 1) * (R₃ + 1)))
    (hbig : 4 * (e * e) * r ≤ (c * L₀) * (c * L₀)) : r ≤ R₂ := by
  by_contra hcon
  have hR : R₂ + 1 ≤ r := by omega
  have hTT : (R₁ + 1) * (R₃ + 1) ≤ 2 * ((2 * R₁ + R₃) * (2 * R₁ + R₃)) := by
    nlinarith [Nat.mul_le_mul_left R₁ hR₃, Nat.mul_le_mul_left R₃ hR₃, Nat.zero_le (R₁ * R₁)]
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * R₁ + R₃ := ⟨_, rfl⟩
  rw [← hT] at hnat hTT
  have hN : N ≤ r * (2 * (T * T)) :=
    calc N ≤ (R₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := hcol
      _ = (R₂ + 1) * ((R₁ + 1) * (R₃ + 1)) := by ring
      _ ≤ (R₂ + 1) * (2 * (T * T)) := Nat.mul_le_mul_left _ hTT
      _ ≤ r * (2 * (T * T)) := Nat.mul_le_mul_right _ hR
  have h1 : c * (L₀ * T) ≤ c * (L * T) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
  have h2 : c * (L₀ * T) < e * s := lt_of_le_of_lt h1 hnat
  have h3 : (c * (L₀ * T)) * (c * (L₀ * T)) < (e * s) * (e * s) := Nat.mul_lt_mul'' h2 h2
  have h4 : (e * s) * (e * s) ≤ (c * L₀) * (c * L₀) * (T * T) := by
    calc (e * s) * (e * s) = (e * e) * (s * s) := by ring
      _ ≤ (e * e) * (2 * (r * (2 * (T * T)))) :=
          Nat.mul_le_mul_left _ (hss.trans (Nat.mul_le_mul_left _ hN))
      _ = 4 * (e * e) * r * (T * T) := by ring
      _ ≤ (c * L₀) * (c * L₀) * (T * T) := Nat.mul_le_mul_right _ hbig
  have h5 : (c * (L₀ * T)) * (c * (L₀ * T)) = (c * L₀) * (c * L₀) * (T * T) := by ring
  omega

/-- What the budget and the zero estimate give before any optimisation. -/
private theorem wall_core {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hR₃ : 1 ≤ R₃)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    q ^ Nat.sqrt (2 * (K₁ * (K₂ * L))) * (Rad ^ (K₁ + K₂) *
        Real.exp (L * Real.log 3 * Rad / m) * (d : ℝ) ^ (R₂ * L)) < 1 ∧
      1 ≤ q * Rad ∧ (k : ℝ) ≤ q * Rad ∧ 1 ≤ Real.exp (L * Real.log 3 * Rad / m) ∧
      (1 : ℝ) ≤ (d : ℝ) ^ (R₂ * L) ∧
      K₁ * (K₂ * L) ≤ (R₁ + 1) * ((R₂ + 1) * (R₃ + 1)) := by
  obtain ⟨-, hshape⟩ := three_log_budget_shape (e := e) hm hq hq' hRad hbudget
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hRad0 : (0 : ℝ) ≤ Rad := by linarith
  have hE1 : (1 : ℝ) ≤ Real.exp (L * Real.log 3 * Rad / m) := by
    apply Real.one_le_exp
    positivity
  have h1 : (1 : ℝ) ≤ (R₃ : ℝ) := by exact_mod_cast hR₃
  have hqRad : 1 ≤ q * Rad := by
    have h0 : (0 : ℝ) ≤ (R₂ : ℝ) * m := by positivity
    linarith
  have hkR : (k : ℝ) ≤ q * Rad := by
    have h0 : (0 : ℝ) ≤ (R₁ : ℝ) * m := by positivity
    have h2 : (k : ℝ) ≤ (R₃ : ℝ) * k := le_mul_of_one_le_left (Nat.cast_nonneg k) h1
    linarith
  have hqs : q ^ Nat.sqrt (2 * (K₁ * (K₂ * L))) ≤
      q ^ min W (Nat.sqrt (2 * (K₁ * (K₂ * L)))) :=
    pow_le_pow_of_le_one hq.le hq' (min_le_right _ _)
  exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hqs (by positivity)) hshape, hqRad, hkR,
    hE1, one_le_pow₀ hd1, zeroEstimate_column_count hz⟩

/-- **The height-exponent wall of the three-log route.** Under the hypotheses of
`three_log_collatz_of_zero_estimate` (zero estimate included), with `R₃ ≥ 1` (otherwise the
conclusion is void) and `m ≤ 2k` (true for every Collatz exponent pair), the parameters
satisfy `L ≥ 3`, `R₂ ≥ 5`, hence `κ = R₂ L ≥ 15`. -/
theorem three_log_height_exponent_wall {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hR₃ : 1 ≤ R₃) (hkm : m ≤ 2 * k)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    3 ≤ L ∧ 5 ≤ R₂ ∧ 15 ≤ R₂ * L := by
  obtain ⟨hmain, hqRad, -, hE1, hD1, hcol⟩ :=
    wall_core hd hm hR₃ hq hq' hRad hu hv hz hbudget
  obtain ⟨hsK, hexp⟩ := wall_split hq hq' hqRad hRad hE1 hD1 hmain
  have hL3 : 3 ≤ L := wall_L hsK (Nat.sqrt_le _)
  have hnat := wall_real hm hkm hq hu hexp
  have hR₂ : 5 ≤ R₂ :=
    wall_nat (L₀ := 3) hL3 hR₃ hnat (Nat.sqrt_le _) hcol (by norm_num)
  refine ⟨hL3, hR₂, ?_⟩
  calc 15 = 5 * 3 := rfl
    _ ≤ R₂ * L := Nat.mul_le_mul hR₂ hL3

/-- **The wall at Collatz scale.** If moreover the coefficient `k` (the number of odd steps) is
at least `100`, the height exponent satisfies `κ = R₂ L ≥ 405`. Either `q ≥ 1/k`, and then the
polynomial factor `Rad^(K₁+K₂)` forces `L ≥ 9` and `R₂ ≥ 45`; or `q < 1/k`, and then the
exponential factor forces `R₂ ≥ 171`. A gain over the pair wall needs `κ < 11.1`. -/
theorem three_log_height_exponent_wall_large {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hR₃ : 1 ≤ R₃) (hkm : m ≤ 2 * k) (hk : 100 ≤ k)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    405 ≤ R₂ * L := by
  obtain ⟨hmain, hqRad, hkR, hE1, hD1, hcol⟩ :=
    wall_core hd hm hR₃ hq hq' hRad hu hv hz hbudget
  obtain ⟨hsK, hexp⟩ := wall_split hq hq' hqRad hRad hE1 hD1 hmain
  have hL3 : 3 ≤ L := wall_L hsK (Nat.sqrt_le _)
  rcases le_or_gt 1 (q * k) with hqk | hqk
  · have hsK2 := wall_split_k hq hq' hkR hqk hRad hE1 hD1 hsK hmain
    have hL9 : 9 ≤ L := wall_L9 hsK2 (Nat.sqrt_le _)
    have hnat := wall_real hm hkm hq hu hexp
    have hR₂ : 45 ≤ R₂ :=
      wall_nat (L₀ := 9) hL9 hR₃ hnat (Nat.sqrt_le _) hcol (by norm_num)
    calc 405 = 45 * 9 := rfl
      _ ≤ R₂ * L := Nat.mul_le_mul hR₂ hL9
  · have hnat := wall_real_small hm hkm hk hq hqk hu hexp
    have hR₂ : 171 ≤ R₂ :=
      wall_nat (L₀ := 3) hL3 hR₃ hnat (Nat.sqrt_le _) hcol (by norm_num)
    calc 405 ≤ 171 * 3 := by norm_num
      _ ≤ R₂ * L := Nat.mul_le_mul hR₂ hL3

/-- **`R₃ ≥ 1` is forced.** With `R₃ = 0` the conclusion of
`three_log_collatz_of_zero_estimate` reads `q^W m < 0`, so its hypotheses cannot hold. The
assumption `1 ≤ R₃` of the wall theorems is therefore no restriction. -/
theorem three_log_R₃_pos {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    1 ≤ R₃ := by
  by_contra h0
  have h0' : R₃ = 0 := by omega
  subst h0'
  have h := three_log_collatz_of_zero_estimate hd he hm hq hq' hRad hu hv hz hbudget
  rw [Nat.cast_zero, mul_zero, zero_mul] at h
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  linarith [mul_pos (pow_pos hq W) hmr]

/-- **The three-log route cannot beat the pair wall.** Even with `ThreeLogZeroEstimate`
proved, the bound of `three_log_collatz_of_zero_estimate` is a height power `d^(-κ)` with
`κ = R₂ L ≥ 15`, and Wave 14A's trade-off then yields a two-circuit growth factor of at least
`2.4286` — T13's pair factor, the wall of `matveev_shape_no_gain`. A gain needs `κ < 11.1`. -/
theorem three_log_no_gain_over_pair_wall {K₁ K₂ L R₁ R₂ R₃ W k m d e : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hR₃ : 1 ≤ R₃) (hkm : m ≤ 2 * k)
    {q Rad : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hRad : 1 ≤ Rad)
    (hu : (R₁ : ℝ) * m + R₃ * k ≤ q * Rad) (hv : (R₂ : ℝ) * m + R₃ ≤ q * Rad)
    (hz : ThreeLogZeroEstimate 3 (e / d) 2 (-(k : ℤ)) 1 m K₁ K₂ L R₁ R₂ R₃)
    (hbudget : ((K₁ * (K₂ * L)).factorial : ℝ) * q ^ schwarzExponent₂ (K₁ * (K₂ * L)) W *
        (2 * Rad ^ (K₁ + K₂) *
          Real.exp (L * (Real.log 3 + |Real.log (e / d)|) * Rad / m)) ^ (K₁ * (K₂ * L)) *
        ((d : ℝ) ^ R₂) ^ (L * (K₁ * (K₂ * L))) < 1) :
    q ^ W * (d : ℝ) ^ (R₂ * L) < 1 ∧
      (24286 / 10000 : ℝ) ≤ (1 + (Real.logb 2 3 - 1)) *
        (1 + (Real.logb 2 3 - 1) - (Real.logb 2 3 - 1) / ((R₂ : ℝ) * L)) := by
  obtain ⟨-, -, h15⟩ := three_log_height_exponent_wall hd hm hR₃ hkm hq hq' hRad hu hv hz hbudget
  refine ⟨three_log_bound_height_exponent (e := e) hd hm hq hq' hRad hbudget, ?_⟩
  apply matveev_shape_no_gain
  have : (15 : ℝ) ≤ (R₂ : ℝ) * L := by exact_mod_cast h15
  linarith

end ThreeLogWall

end Strike3

end Collatz.Wave14D

#print axioms Collatz.Wave14D.fallSum_ge_first_term
#print axioms Collatz.Wave14D.crtMinQ_le
#print axioms Collatz.Wave14D.crt_filter_reach
#print axioms Collatz.Wave14D.crt_corridor_pass
#print axioms Collatz.Wave14D.valley_mod_gap_iff_not_dvd
#print axioms Collatz.Wave14D.flat_valid
#print axioms Collatz.Wave14D.flat_odds_le
#print axioms Collatz.Wave14D.fallSum_ge_of_prefix_ratio
#print axioms Collatz.Wave14D.flat_rotation_prefix
#print axioms Collatz.Wave14D.flat_rotation_quotient
#print axioms Collatz.Wave14D.flat_passes_crt_min
#print axioms Collatz.Wave14D.flat_exceeds_raw_floor
#print axioms Collatz.Wave14D.flat_exists
#print axioms Collatz.Wave14D.flat_primitive
#print axioms Collatz.Wave14D.cutDen_mod_prime_eq_one
#print axioms Collatz.Wave14D.strip_congruence_points
#print axioms Collatz.Wave14D.crt_gap_filter_systematic_failure
#print axioms Collatz.Wave14D.crt_gap_filter_failure_census_primes
#print axioms Collatz.Wave14D.defectZ_append
#print axioms Collatz.Wave14D.defectZ_ones
#print axioms Collatz.Wave14D.defectZ_singleton
#print axioms Collatz.Wave14D.defectZ_ones_append
#print axioms Collatz.Wave14D.defectZ_append_ones
#print axioms Collatz.Wave14D.two_perturbation_defect
#print axioms Collatz.Wave14D.cycle_defect
#print axioms Collatz.Wave14D.block_start_defect_ge
#print axioms Collatz.Wave14D.two_perturbation_sign_dichotomy_breaks
#print axioms Collatz.Wave14D.collatzInd_eq_true_iff
#print axioms Collatz.Wave14D.conjecture_iff_collatzInd
#print axioms Collatz.Wave14D.isKAutomatic_one
#print axioms Collatz.Wave14D.isKAutomatic_zero
#print axioms Collatz.Wave14D.kAutomatic_iff_trivial_indicator
#print axioms Collatz.Wave14D.counterexample_meets_every_progression
#print axioms Collatz.Wave14D.ultimatelyPeriodic_congr
#print axioms Collatz.Wave14D.periodic_classifier_cannot_separate_minus
#print axioms Collatz.Wave14D.periodic_classifier_cannot_separate_counterexample
#print axioms Collatz.Wave14D.symmetric_classifier_const_on_multiples
#print axioms Collatz.Wave14D.symmetric_classifier_cannot_separate_minus
#print axioms Collatz.Wave14D.minus_basin_separator_not_automatic
#print axioms Collatz.Wave14D.symmetric_classifier_cannot_separate_counterexample
#print axioms Collatz.Wave14D.collatzInd_multiples_automatic_iff
#print axioms Collatz.Wave14D.isKAutomatic_mod
#print axioms Collatz.Wave14D.scaled_root_tree_iff
#print axioms Collatz.Wave14D.scaled_root_basin_automatic_iff
#print axioms Collatz.Wave14D.scaled_root_not_coalescing
#print axioms Collatz.Wave14D.graft_of_ne
#print axioms Collatz.Wave14D.graft_fixed
#print axioms Collatz.Wave14D.le_two_pow_of_reaches_one
#print axioms Collatz.Wave14D.graft_root_tree_iff
#print axioms Collatz.Wave14D.finite_depth_root_tree_blind
#print axioms Collatz.Wave14D.positivity_block_is_label_dependent
#print axioms Collatz.Wave14D.three_n_plus_d_instances
#print axioms Collatz.Wave14D.t14_window_chain
#print axioms Collatz.Wave14D.closesLin14_sound
#print axioms Collatz.Wave14D.budgetLe14_sound
#print axioms Collatz.Wave14D.t14_window_excludes_shell
#print axioms Collatz.Wave14D.t14_exact_ceilings
#print axioms Collatz.Wave14D.t14_no_gain_below_163
#print axioms Collatz.Wave14D.t14_first_gain_and_loss
#print axioms Collatz.Wave14D.t14_loss_floors
#print axioms Collatz.Wave14D.schwarzExponent₂_le
#print axioms Collatz.Wave14D.three_log_budget_shape
#print axioms Collatz.Wave14D.three_log_bound_height_exponent
#print axioms Collatz.Wave14D.zeroEstimate_column_count
#print axioms Collatz.Wave14D.three_log_height_exponent_wall
#print axioms Collatz.Wave14D.three_log_height_exponent_wall_large
#print axioms Collatz.Wave14D.three_log_R₃_pos
#print axioms Collatz.Wave14D.three_log_no_gain_over_pair_wall
