import Collatz.Wave16.AlternatingFourPertAndFloorTable
import Collatz.Wave15.ConvergentCloseCorridor

/-!
# Wave 16D (Red-Team): four strikes on Wave 15, Wave 16 and Theory T15/T16

No theorem of the seven audited modules was found unsound.  Everything below is about *reach*:
which words the new engines can see, where their contraction arguments stop, and how far the
linear-forms chains are from the conditional `116` circuits at the floor `2^71`.

## Strike 1 — multi-perturbation exclusions (15C, 16B, 16C)

* `nontrivCount`, `posDefectCount`, `segPosCount`, `segments_ge_nontrivCount`,
  `segPosCount_eq_posDefectCount`: in every segmentation `segWord segs = w` the number of
  segments is at least the number of non-`(1,1)` circuits of `w`, and the number of
  positive-defect segments is exactly the number of positive-defect circuits of `w`.
* `flat_nontrivCount`, `flat_posDefectCount`, `flat_strip_twoOne_linear`,
  `flat_strip_oneOne_linear`: on a flat word over `{(1,1), (2,1)}` both counts equal
  `b = 2K - S`, and on the corridor `2^S ≤ (4/3) 3^K` one has `17 K ≤ 41 b + 81`.
* `fixed_r_blind_to_flat_corridor`, `fixed_q_blind_to_flat_corridor`,
  `fixed_r_q_blind_corridor_family`: no segmentation with a bounded number of segments, or a
  bounded number of positive-defect segments, exists for corridor flat words of large `K`, at any
  rotation; such words exist for every size.
* `all_twoOne_segments`, `alternating_word_segments`: the same linear growth on `(2,1)^n` and on
  `((1,2)(2,1))^n`.
* `separated_pos_defect_barrier`, `separated_pos_defect_contracts_two`: the per-cut dual system
  `k_i ≤ c + lg(3/2) Σ_{j ≠ i} k_j` is bounded for `q = 2` positives and unbounded for every
  `q ≥ 3`.  This is a statement about that inequality system, as are the two "barrier" theorems of
  15C and 16C; the first of those was overcome one wave later.
* `linear_r_caps_exact`: the caps `1292` and `512` are exactly the solutions of
  `24 A + B < 79335`.
* `alternating_four_cycle_3n_plus_199`, `alternating_six_cycle_3n_plus_5063`,
  `one_positive_four_cycle_3n_plus_439`, `four_cycle_3n_plus_29`, `five_cycle_3n_plus_5`, `open_class_six_cycle_3n_plus_47`,
  `segmented_word_cycle_at_cutDen`: every segmented positive-sign word is a cycle of
  `3n + D(w)`, and small maps `3n + d` carry genuine cycles with `r = 4, 5, 6` nontrivial
  circuits, including the strictly alternating patterns.  The exclusions of 16C are therefore
  statements about `d = 1`.

## Strike 2 — Christoffel cocycle algebra (15D, 16B)

* `sbPair`, `sbMult`, `sbMult_injective`, `christoffel_unique_of_signature`,
  `christoffel_flat_unique`, `christoffel_orbit_card_le`, `flat_words_with_signature`,
  `two_pow_min_le_choose`, `christoffel_exponentially_sparse`: one Christoffel word per
  signature, at most `a + b` rotations, against `choose (a + b) b ≥ 2^min(a, b)` flat words.
* `cocycleDet_wordPow_right`, `insert_block_mod_invariant`, `neutral_power_block`,
  `neutral_block_exists`, `common_factor_pumping`, `one_swap_pumped_family`: inserting a
  block that is neutral modulo `M` changes neither `D` nor the defect modulo `M`; neutral blocks
  exist for every modulus prime to `6 D(u)`.
* `one_swap_common_factor_family_seven`, `one_swap_common_factor_family_thirteen`,
  `one_swap_common_factor_family_five`: three infinite families of flat words, each one adjacent
  swap away from a Christoffel word, with `p ∣ D` and `p ∣ W` for `p = 7, 13, 5`.  These
  words have positive sign and unbounded `K`, but they leave the strip `StripSig`: the families
  refute coprimality one swap away from Christoffel words, not the corridor frontier itself.
* `one_swap_sunit_three_term`: the one-swap congruence of 16B is an equivalence with a sum of
  exactly three `{2,3}`-monomials, each a unit modulo `D`; as an integer equation it has five
  terms and a free cofactor.

## Strike 3 — overlapping windows (T16) and three logarithms (T15/T16)

* `overlapOrbit`, `overlap_game_orbit`, `small_gap_witness_from_87`,
  `overlap_ceiling_below_116`: the constraint system of `potR_step` has an orbit from height
  `71` whose single rises exceed a certified small positive form; no budget derived from that
  system closes `91` or more circuits at `2^71`, with any two-logarithm window.  (The script
  computes the exact ceiling of this game: `87`.  T16 proves `86`.)
* `everyOrbit`, `every_circuit_game_orbit`, `three_circuit_ceiling_below_116`: the same for
  the strongest max-type window (every circuit covered by its own cofactor, which implies every
  window over three or more circuits), at `μ = 6.8` (from `98` on) and at `μ = 5.44` (from
  `101` on); exact ceilings from the script: `93` and `96`.
* `overlap_shape_wall_116`, `every_circuit_shape_wall_116`, `t16_chain_shape_base_for_116`:
  the walls for `116` as conditions on `μ` and on the chain base.
* `t16_floor_71_dominated_by_14A`: under the raw floor `2^71`, Wave 14A already excludes `116`
  circuits; T16's `86` adds nothing there.
* `t16_three_log_bit_loss_wall`, `t16_three_log_beats_t14_at_295`,
  `t16_three_log_gap_to_floor`: every admissible instance of `three_log_baker_window_sharp` has
  `n ≥ 295` and exponent above `2^96`; it beats T14's `2^-400 X^-6` there and is silent at every
  floor `2^F` with `F ≤ 2^96`.

## Strike 4 — statement anchoring

* `flagships_follow_from_conjecture`, `frozen_cycle_reduction`, `trivial_word_path`,
  `multi_perturbation_hypothesis_satisfiable`: the conclusions `x = 1` of the cycle flagships
  are consequences of the frozen `Collatz.Conjecture`, their union over all words is the
  no-nontrivial-cycle half of it, and their hypotheses are satisfied at `x = 1`.
-/

set_option maxRecDepth 65536

namespace Collatz.Wave16D

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16.AlternatingFourPertAndFloorTable
open Collatz.Theory.PrimeCancellationPadeAndPairWall
open Collatz.Wave15D (FlatWord StripSig StripFlat countOneOne countTwoOne flatDefectWeight
  cutDenZ cutDenZ_append IsChristoffelFlat StandardFlatPair)

/-! ## Strike 1: fixed-`r` and fixed-`q` exclusions against positive-density words -/

section Strike1

/-- Number of circuits of `w` different from the trivial circuit `(1, 1)`. -/
def nontrivCount (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (c ≠ (⟨1, 1⟩ : Circuit)))

/-- Number of circuits of `w` whose single-circuit defect is positive. -/
def posDefectCount (w : List Circuit) : ℕ :=
  w.countP (fun c => decide (0 < defectZ [c]))

/-- Number of segments whose designated circuit has positive defect. -/
def segPosCount (segs : List (ℕ × Circuit)) : ℕ :=
  segs.countP (fun q => decide (0 < defectZ [q.2]))

theorem defectZ_one_one : defectZ [(⟨1, 1⟩ : Circuit)] = 0 := by
  rw [defectZ_singleton]; norm_num

theorem defectZ_two_one : defectZ [(⟨2, 1⟩ : Circuit)] = 6 := by
  rw [defectZ_singleton]; norm_num

theorem defectZ_one_two : defectZ [(⟨1, 2⟩ : Circuit)] = -4 := by
  rw [defectZ_singleton]; norm_num

theorem nontrivCount_append (a b : List Circuit) :
    nontrivCount (a ++ b) = nontrivCount a + nontrivCount b := by
  simp [nontrivCount, List.countP_append]

theorem posDefectCount_append (a b : List Circuit) :
    posDefectCount (a ++ b) = posDefectCount a + posDefectCount b := by
  simp [posDefectCount, List.countP_append]

theorem nontrivCount_ones (n : ℕ) : nontrivCount (ones n) = 0 := by
  unfold nontrivCount ones
  rw [List.countP_eq_zero]
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  simp

theorem posDefectCount_ones (n : ℕ) : posDefectCount (ones n) = 0 := by
  unfold posDefectCount ones
  rw [List.countP_eq_zero]
  intro c hc
  rw [List.eq_of_mem_replicate hc, defectZ_one_one]
  simp

/-- **Segments dominate nontrivial circuits.** In `segWord segs` only the designated circuits
can be nontrivial. -/
theorem nontrivCount_segWord_le (segs : List (ℕ × Circuit)) :
    nontrivCount (segWord segs) ≤ segs.length := by
  induction segs with
  | nil => simp [segWord_nil, nontrivCount]
  | cons q rest ih =>
    obtain ⟨n, c⟩ := q
    rw [segWord_cons, nontrivCount_append, nontrivCount_ones, List.length_cons]
    have h1 : nontrivCount (c :: segWord rest) ≤ 1 + nontrivCount (segWord rest) := by
      unfold nontrivCount
      rw [List.countP_cons]
      split_ifs <;> omega
    omega

/-- **Positive-defect segments are exactly the positive-defect circuits.** -/
theorem posDefectCount_segWord (segs : List (ℕ × Circuit)) :
    posDefectCount (segWord segs) = segPosCount segs := by
  induction segs with
  | nil => simp [segWord_nil, posDefectCount, segPosCount]
  | cons q rest ih =>
    obtain ⟨n, c⟩ := q
    rw [segWord_cons, posDefectCount_append, posDefectCount_ones]
    unfold posDefectCount segPosCount at *
    rw [List.countP_cons, List.countP_cons, ih]
    simp

theorem segments_ge_nontrivCount {segs : List (ℕ × Circuit)} {w : List Circuit}
    (h : segWord segs = w) : nontrivCount w ≤ segs.length :=
  h ▸ nontrivCount_segWord_le segs

theorem segPosCount_eq_posDefectCount {segs : List (ℕ × Circuit)} {w : List Circuit}
    (h : segWord segs = w) : segPosCount segs = posDefectCount w :=
  h ▸ (posDefectCount_segWord segs).symm

/-- On a flat word the nontrivial circuits are exactly the `(2, 1)` circuits. -/
theorem flat_nontrivCount {w : List Circuit} (hw : FlatWord w) :
    nontrivCount w = countTwoOne w := by
  induction w with
  | nil => simp [nontrivCount, countTwoOne]
  | cons c rest ih =>
    have hrest := ih (fun c' hc' => hw c' (by simp [hc']))
    unfold nontrivCount countTwoOne at *
    rw [List.countP_cons, List.countP_cons, hrest]
    rcases hw c (by simp) with rfl | rfl <;> simp

/-- On a flat word the positive-defect circuits are exactly the `(2, 1)` circuits. -/
theorem flat_posDefectCount {w : List Circuit} (hw : FlatWord w) :
    posDefectCount w = countTwoOne w := by
  induction w with
  | nil => simp [posDefectCount, countTwoOne]
  | cons c rest ih =>
    have hrest := ih (fun c' hc' => hw c' (by simp [hc']))
    unfold posDefectCount countTwoOne at *
    rw [List.countP_cons, List.countP_cons, hrest]
    rcases hw c (by simp) with rfl | rfl
    · rw [defectZ_one_one]; simp
    · rw [defectZ_two_one]; simp

private theorem strip_steps_le {K S : ℕ} (h : 3 * 2 ^ S ≤ 4 * 3 ^ K) : 41 * S ≤ 65 * K + 81 := by
  by_contra hcon
  have hS : 65 * K + 82 ≤ 41 * S := by omega
  have h1 : (3 * 2 ^ S) ^ 41 ≤ (4 * 3 ^ K) ^ 41 := Nat.pow_le_pow_left h 41
  have h2 : (3 ^ K) ^ 41 ≤ (2 ^ K) ^ 65 := by
    rw [← pow_mul, ← pow_mul, mul_comm K 41, mul_comm K 65, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) K
  have h3 : 2 ^ (65 * K + 82) ≤ 2 ^ (41 * S) := Nat.pow_le_pow_right (by norm_num) hS
  have e1 : (3 * 2 ^ S) ^ 41 = 3 ^ 41 * 2 ^ (41 * S) := by
    rw [mul_pow, ← pow_mul, mul_comm S 41]
  have e2 : (4 * 3 ^ K) ^ 41 = 2 ^ 82 * (3 ^ K) ^ 41 := by
    rw [mul_pow]; norm_num
  have e3 : 2 ^ (65 * K + 82) = 2 ^ 82 * (2 ^ K) ^ 65 := by
    rw [pow_add, ← pow_mul, mul_comm K 65, mul_comm]
  have h4 : 3 ^ 41 * 2 ^ (41 * S) ≤ 1 * 2 ^ (41 * S) := by
    calc 3 ^ 41 * 2 ^ (41 * S) = (3 * 2 ^ S) ^ 41 := e1.symm
      _ ≤ (4 * 3 ^ K) ^ 41 := h1
      _ = 2 ^ 82 * (3 ^ K) ^ 41 := e2
      _ ≤ 2 ^ 82 * (2 ^ K) ^ 65 := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (65 * K + 82) := e3.symm
      _ ≤ 2 ^ (41 * S) := h3
      _ = 1 * 2 ^ (41 * S) := (one_mul _).symm
  have h5 := Nat.le_of_mul_le_mul_right h4 (by positivity)
  norm_num at h5

private theorem strip_steps_ge {K S : ℕ} (h : 8 * 3 ^ K < 9 * 2 ^ S) : 19 * K ≤ 12 * S + 2 := by
  by_contra hcon
  have hS : 12 * S + 3 ≤ 19 * K := by omega
  have h1 : (8 * 3 ^ K) ^ 12 < (9 * 2 ^ S) ^ 12 := Nat.pow_lt_pow_left h (by norm_num)
  have h2 : (2 ^ K) ^ 19 ≤ (3 ^ K) ^ 12 := by
    rw [← pow_mul, ← pow_mul, mul_comm K 19, mul_comm K 12, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) K
  have h3 : 2 ^ (12 * S + 3) ≤ 2 ^ (19 * K) := Nat.pow_le_pow_right (by norm_num) hS
  have e1 : (8 * 3 ^ K) ^ 12 = 2 ^ 36 * (3 ^ K) ^ 12 := by
    rw [mul_pow]; norm_num
  have e2 : (9 * 2 ^ S) ^ 12 = 9 ^ 12 * 2 ^ (12 * S) := by
    rw [mul_pow, ← pow_mul, mul_comm S 12]
  have e3 : 2 ^ (19 * K) = (2 ^ K) ^ 19 := by rw [← pow_mul, mul_comm]
  have e4 : 2 ^ 36 * 2 ^ (12 * S + 3) = 2 ^ 39 * 2 ^ (12 * S) := by
    rw [pow_add]; ring
  have h4 : 2 ^ 39 * 2 ^ (12 * S) < 9 ^ 12 * 2 ^ (12 * S) := by
    calc 2 ^ 39 * 2 ^ (12 * S) = 2 ^ 36 * 2 ^ (12 * S + 3) := e4.symm
      _ ≤ 2 ^ 36 * 2 ^ (19 * K) := Nat.mul_le_mul_left _ h3
      _ = 2 ^ 36 * (2 ^ K) ^ 19 := by rw [e3]
      _ ≤ 2 ^ 36 * (3 ^ K) ^ 12 := Nat.mul_le_mul_left _ h2
      _ = (8 * 3 ^ K) ^ 12 := e1.symm
      _ < (9 * 2 ^ S) ^ 12 := h1
      _ = 9 ^ 12 * 2 ^ (12 * S) := e2
  have h5 := Nat.lt_of_mul_lt_mul_right h4
  norm_num at h5

/-- **Linear density of `(2, 1)` circuits on the corridor.** A flat word with
`2^S ≤ (4/3) 3^K` has `b ≥ (17 K - 81) / 41`, i.e. `b ≥ 0.4146 K - 2`. -/
theorem flat_strip_twoOne_linear {w : List Circuit} (hw : FlatWord w)
    (hs : 3 * 2 ^ circuitSteps w ≤ 4 * 3 ^ circuitOdds w) :
    17 * circuitOdds w ≤ 41 * countTwoOne w + 81 := by
  obtain ⟨_, hK, hS, _⟩ := Collatz.Wave15D.flat_signature_bijection hw
  have h := strip_steps_le hs
  omega

/-- **Linear density of `(1, 1)` circuits on the corridor.** A flat word with
`(8/9) 3^K < 2^S` has `a ≥ (K - 2) / 6`. -/
theorem flat_strip_oneOne_linear {w : List Circuit} (hw : FlatWord w)
    (hs : 8 * 3 ^ circuitOdds w < 9 * 2 ^ circuitSteps w) :
    circuitOdds w ≤ 6 * countOneOne w + 2 := by
  obtain ⟨_, hK, hS, _⟩ := Collatz.Wave15D.flat_signature_bijection hw
  have h := strip_steps_ge hs
  omega

/-- **No fixed-`r` exclusion reaches the flat corridor.** A flat word with `2^S ≤ (4/3) 3^K`
and `17 K > 41 r + 81` has no segmentation with at most `r` segments.  The hypotheses depend
only on the letters and on `(K, S)`, so the same holds for every rotation of the word. -/
theorem fixed_r_blind_to_flat_corridor (r : ℕ) {w : List Circuit} (hw : FlatWord w)
    (hs : 3 * 2 ^ circuitSteps w ≤ 4 * 3 ^ circuitOdds w)
    (hK : 41 * r + 81 < 17 * circuitOdds w)
    {segs : List (ℕ × Circuit)} (h : segWord segs = w) : r < segs.length := by
  have h1 := segments_ge_nontrivCount h
  rw [flat_nontrivCount hw] at h1
  have h2 := flat_strip_twoOne_linear hw hs
  omega

/-- **No fixed-`q` exclusion reaches the flat corridor.** Under the same hypotheses every
segmentation has more than `q` positive-defect segments. -/
theorem fixed_q_blind_to_flat_corridor (q : ℕ) {w : List Circuit} (hw : FlatWord w)
    (hs : 3 * 2 ^ circuitSteps w ≤ 4 * 3 ^ circuitOdds w)
    (hK : 41 * q + 81 < 17 * circuitOdds w)
    {segs : List (ℕ × Circuit)} (h : segWord segs = w) : q < segPosCount segs := by
  rw [segPosCount_eq_posDefectCount h, flat_posDefectCount hw]
  have h2 := flat_strip_twoOne_linear hw hs
  omega

private theorem stripFlat_of_flat {w : List Circuit} (h : Collatz.Wave14D.Flat w) :
    StripFlat w := h

/-- **The blind family is infinite.** For every `r`, `q`, `N` there is a strip-flat word of
positive sign with at least `N` odd steps such that every segmentation of every rotation has
more than `r` segments and more than `q` positive-defect segments. -/
theorem fixed_r_q_blind_corridor_family (r q N : ℕ) :
    ∃ w : List Circuit, StripFlat w ∧ 3 ^ circuitOdds w < 2 ^ circuitSteps w ∧
      N ≤ circuitOdds w ∧
      ∀ a b : List Circuit, w = a ++ b → ∀ segs : List (ℕ × Circuit), segWord segs = b ++ a →
        r < segs.length ∧ q < segPosCount segs := by
  obtain ⟨i, j, hlo, hhi⟩ :=
    Collatz.Wave14D.strip_congruence_points (41 * (r + q + N) + 81) 3 (by omega) (by norm_num)
  set L := 41 * (r + q + N) + 81 with hL
  have hstrip : Collatz.Wave14D.Strip (1 + L * i) (2 + L * j) := by
    refine ⟨by omega, by omega⟩
  obtain ⟨w, hflat, hK, hS⟩ := Collatz.Wave14D.flat_exists _ _ hstrip
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exfalso
      simp only [Nat.mul_zero, Nat.add_zero, pow_one] at hlo hhi
      have h4 : 2 ^ 2 ≤ 2 ^ (2 + L * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact hpos
  have hKbig : L ≤ circuitOdds w := by
    rw [hK]
    have : L * 1 ≤ L * i := Nat.mul_le_mul_left L hi
    omega
  have hsf := stripFlat_of_flat hflat
  refine ⟨w, hsf, by rw [hK, hS]; exact hlo, by omega, ?_⟩
  intro a b hab segs hseg
  have hfw : FlatWord (b ++ a) := Collatz.Wave15D.flat_rotate (hab ▸ hsf.1)
  have hKr : circuitOdds (b ++ a) = circuitOdds w := by
    rw [hab, odds_append, odds_append]; omega
  have hSr : circuitSteps (b ++ a) = circuitSteps w := by
    rw [hab, steps_append, steps_append]; omega
  have hs : 3 * 2 ^ circuitSteps (b ++ a) ≤ 4 * 3 ^ circuitOdds (b ++ a) := by
    rw [hKr, hSr, hK, hS]; omega
  exact ⟨fixed_r_blind_to_flat_corridor r hfw hs (by rw [hKr]; omega) hseg,
    fixed_q_blind_to_flat_corridor q hfw hs (by rw [hKr]; omega) hseg⟩

/-- On the all-`(2, 1)` word (the word of the `3n - 1` cycle through `5`, repeated) every
segmentation has `n = K / 2` segments, all of positive defect. -/
theorem all_twoOne_segments (n : ℕ) {segs : List (ℕ × Circuit)}
    (h : segWord segs = List.replicate n (⟨2, 1⟩ : Circuit)) :
    n ≤ segs.length ∧ n ≤ segPosCount segs ∧
      circuitOdds (List.replicate n (⟨2, 1⟩ : Circuit)) = 2 * n := by
  have hflat : FlatWord (List.replicate n (⟨2, 1⟩ : Circuit)) := fun c hc =>
    Or.inr (List.eq_of_mem_replicate hc)
  have hcount : countTwoOne (List.replicate n (⟨2, 1⟩ : Circuit)) = n := by
    simp [countTwoOne, List.countP_replicate]
  have h1 := segments_ge_nontrivCount h
  rw [flat_nontrivCount hflat, hcount] at h1
  have h2 := segPosCount_eq_posDefectCount h
  rw [flat_posDefectCount hflat, hcount] at h2
  refine ⟨h1, by omega, ?_⟩
  induction n with
  | zero => simp [circuitOdds]
  | succ n _ => simp [circuitOdds, List.replicate_succ, List.sum_replicate]; ring

/-- On the alternating word `((1, 2)(2, 1))^n` (positive sign, `K = 3 n`) every segmentation
has at least `2 n` segments, exactly `n` of them of positive defect. -/
theorem alternating_word_segments (n : ℕ) {segs : List (ℕ × Circuit)}
    (h : segWord segs = wordPow [⟨1, 2⟩, ⟨2, 1⟩] n) :
    2 * n ≤ segs.length ∧ segPosCount segs = n ∧
      circuitOdds (wordPow [⟨1, 2⟩, ⟨2, 1⟩] n) = 3 * n := by
  have hnt : ∀ m : ℕ, nontrivCount (wordPow [⟨1, 2⟩, ⟨2, 1⟩] m) = 2 * m := by
    intro m
    induction m with
    | zero => simp [wordPow, nontrivCount]
    | succ m ih =>
      rw [wordPow, nontrivCount_append, ih]
      have : nontrivCount [(⟨1, 2⟩ : Circuit), ⟨2, 1⟩] = 2 := by decide
      omega
  have hpd : ∀ m : ℕ, posDefectCount (wordPow [⟨1, 2⟩, ⟨2, 1⟩] m) = m := by
    intro m
    induction m with
    | zero => simp [wordPow, posDefectCount]
    | succ m ih =>
      rw [wordPow, posDefectCount_append, ih]
      have : posDefectCount [(⟨1, 2⟩ : Circuit), ⟨2, 1⟩] = 1 := by
        unfold posDefectCount
        rw [List.countP_cons, List.countP_cons, defectZ_one_two, defectZ_two_one]
        simp
      omega
  have h1 := segments_ge_nontrivCount h
  rw [hnt] at h1
  have h2 := segPosCount_eq_posDefectCount h
  rw [hpd] at h2
  refine ⟨h1, h2, ?_⟩
  rw [odds_wordPow]
  simp [circuitOdds]

/-- **Exact threshold of the per-cut dual contraction.** With `q ≥ 3` mutually separated
positive defects the system `k_i ≤ c + lg(3/2) Σ_{j ≠ i} k_j` has the constant vector `T` as a
solution for every `T ≥ 0`: its row sum `(q - 1) lg(3/2)` exceeds one.  This is a property of the
inequality system used by the per-cut argument, not of circuit words. -/
theorem separated_pos_defect_barrier {q : ℕ} (hq : 3 ≤ q) :
    1 < ((q : ℝ) - 1) * lg (3 / 2 : ℝ) ∧
      ∀ c T : ℝ, 0 ≤ c → 0 ≤ T → T ≤ c + lg (3 / 2 : ℝ) * (((q : ℝ) - 1) * T) := by
  have h6 := six_perturbation_alternating_barrier
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlg : 0 < lg (3 / 2 : ℝ) := by linarith
  have h1 : 1 < ((q : ℝ) - 1) * lg (3 / 2 : ℝ) := by nlinarith
  refine ⟨h1, fun c T hc hT => ?_⟩
  have : T * 1 ≤ T * (((q : ℝ) - 1) * lg (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1.le hT
  nlinarith

/-- With two positive defects the same system is bounded: the coupling `3/5 > lg(3/2)` used by
16C gives `x + y ≤ 5 c`. -/
theorem separated_pos_defect_contracts_two {c x y : ℝ} (hx : x ≤ c + 3 / 5 * y)
    (hy : y ≤ c + 3 / 5 * x) : x + y ≤ 5 * c := by
  linarith

/-- **The linear caps are exact.** `24 A + B < 79335` with the 16C coefficients holds exactly
for `r ≤ 1292` (one positive defect) and `r ≤ 512` (two positive defects); both caps are fixed
multiples of the odd-step floor `79335`. -/
theorem linear_r_caps_exact (r : ℕ) :
    (24 * (5 / 3 + 12 / 5 * ((r : ℝ) - 1)) + (2 + 19 / 5 * ((r : ℝ) - 1)) < 79335 ↔ r ≤ 1292) ∧
    (24 * (6 * (r : ℝ) - 9 / 2) + (11 * (r : ℝ) - 9) < 79335 ↔ r ≤ 512) := by
  constructor
  · constructor
    · intro h
      by_contra hcon
      have : (1293 : ℝ) ≤ r := by exact_mod_cast (by omega : 1293 ≤ r)
      linarith
    · intro h
      have : (r : ℝ) ≤ 1292 := by exact_mod_cast h
      linarith
  · constructor
    · intro h
      by_contra hcon
      have : (513 : ℝ) ≤ r := by exact_mod_cast (by omega : 513 ≤ r)
      linarith
    · intro h
      have : (r : ℝ) ≤ 512 := by exact_mod_cast h
      linarith

/-- Every segmented word of positive sign is a genuine cycle of `3n + D(w)`: no sign pattern,
no number of perturbations and no block lengths are excluded for the family `3n + d`. -/
theorem segmented_word_cycle_at_cutDen {segs : List (ℕ × Circuit)}
    (hv : ValidWord (segWord segs)) (ne : segs ≠ [])
    (hlt : 3 ^ circuitOdds (segWord segs) < 2 ^ circuitSteps (segWord segs)) :
    ∃ x, DPath (cutDen (segWord segs)) x (segWord segs) x := by
  refine word_cycle_at_cutDen hv ?_ hlt
  obtain ⟨⟨n, c⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [segWord_cons]
  simp

private theorem dfits_mk {d : ℕ} {c : Circuit} {x : ℕ} (y a : ℕ) (hr : 0 < c.rise)
    (hf : 0 < c.fall) (hx : x + d = 2 ^ c.rise * a) (hy : 2 ^ c.fall * y + d = 3 ^ c.rise * a)
    (hodd : y % 2 = 1) : DFits d c x y := ⟨a, hr, hf, hx, hy, hodd⟩

/-- **`3n + 199` has a strictly alternating `r = 4` cycle** `139 → 77 → 211 → 13 → 139` on
`(1,2)(2,1)(1,5)(2,1)` with defect signs `(-, +, -, +)`: the statement of
`four_perturbation_no_cycle` fails verbatim for `d = 199`. -/
theorem alternating_four_cycle_3n_plus_199 :
    DPath 199 139 (ones 0 ++ [⟨1, 2⟩] ++ ones 0 ++ [⟨2, 1⟩] ++ ones 0 ++ [⟨1, 5⟩] ++ ones 0 ++
      [⟨2, 1⟩]) 139 ∧ 139 ≠ 199 ∧
    defectZ [(⟨1, 2⟩ : Circuit)] ≤ 0 ∧ 0 < defectZ [(⟨2, 1⟩ : Circuit)] ∧
    defectZ [(⟨1, 5⟩ : Circuit)] ≤ 0 := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · exact .cons (dfits_mk 77 169 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 211 69 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 13 205 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 139 53 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.nil 139))))
  · rw [defectZ_one_two]; norm_num
  · rw [defectZ_two_one]; norm_num
  · rw [defectZ_singleton]; norm_num

/-- **`3n + 5063` has a strictly alternating `r = 6` cycle** through `13601` on
`(3,3)(4,1)(2,2)(2,1)(1,2)(2,1)`, defect signs `(-, +, -, +, -, +)`: the pattern at which the
per-cut contraction of 16C stops is realised by a genuine cycle of a `3n + d` map. -/
theorem alternating_six_cycle_3n_plus_5063 :
    DPath 5063 13601 [⟨3, 3⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩] 13601 ∧
    defectZ [(⟨3, 3⟩ : Circuit)] ≤ 0 ∧ 0 < defectZ [(⟨4, 1⟩ : Circuit)] ∧
    defectZ [(⟨2, 2⟩ : Circuit)] ≤ 0 ∧ 0 < defectZ [(⟨2, 1⟩ : Circuit)] ∧
    defectZ [(⟨1, 2⟩ : Circuit)] ≤ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .cons (dfits_mk 7241 2333 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 28613 769 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 17677 8419 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 23051 5685 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.cons (dfits_mk 9277 14057 (by decide) (by decide) (by norm_num) (by norm_num)
                (by decide))
              (.cons (dfits_mk 13601 3585 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.nil 13601))))))
  all_goals (rw [defectZ_singleton]; norm_num)

/-- **`3n + 29` has an `r = 4` cycle** `11 → 53 → 47 → 71 → 49 → 11` on
`(3,1)(1,1)(2,1)(2,2)(1,3)` (signs `+ + - -`). -/
theorem four_cycle_3n_plus_29 :
    DPath 29 11 (ones 0 ++ [⟨3, 1⟩] ++ ones 1 ++ [⟨2, 1⟩] ++ ones 0 ++ [⟨2, 2⟩] ++ ones 0 ++
      [⟨1, 3⟩]) 11 ∧ 11 ≠ 29 := by
  refine ⟨?_, by decide⟩
  exact .cons (dfits_mk 53 5 (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide))
    (.cons (dfits_mk 47 41 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 71 19 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 49 25 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 11 39 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.nil 11)))))

/-- **`3n + 5` has an `r = 5` cycle** through `187` on `(6,1)(3,1)(2,1)(1,2)(1,1)(4,4)`
(signs `+ + + - -`): the statement of `five_perturbation_no_cycle` fails verbatim for `d = 5`. -/
theorem five_cycle_3n_plus_5 :
    DPath 5 187 (ones 0 ++ [⟨6, 1⟩] ++ ones 0 ++ [⟨3, 1⟩] ++ ones 0 ++ [⟨2, 1⟩] ++ ones 0 ++
      [⟨1, 2⟩] ++ ones 1 ++ [⟨4, 4⟩]) 187 ∧ 187 ≠ 5 := by
  refine ⟨?_, by decide⟩
  exact .cons (dfits_mk 1091 3 (by decide) (by decide) (by norm_num) (by norm_num)
      (by decide))
    (.cons (dfits_mk 1847 137 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 2081 463 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 781 1043 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 587 393 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.cons (dfits_mk 187 37 (by decide) (by decide) (by norm_num) (by norm_num)
                (by decide))
              (.nil 187))))))

/-- **`3n + 47` has an `r = 6` cycle** through `25` on
`(3,2)(5,1)(2,1)(2,2)(1,1)(2,1)(1,4)` with signs `+ + + - + -`, one of the four cyclic classes
that 16C leaves open at `r = 6`. -/
theorem open_class_six_cycle_3n_plus_47 :
    DPath 47 25 [⟨3, 2⟩, ⟨5, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 4⟩] 25 ∧
    0 < defectZ [(⟨3, 2⟩ : Circuit)] ∧ 0 < defectZ [(⟨5, 1⟩ : Circuit)] ∧
    0 < defectZ [(⟨2, 1⟩ : Circuit)] ∧ defectZ [(⟨2, 2⟩ : Circuit)] ≤ 0 ∧
    defectZ [(⟨1, 4⟩ : Circuit)] ≤ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .cons (dfits_mk 49 9 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 341 3 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 413 97 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 247 115 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.cons (dfits_mk 197 147 (by decide) (by decide) (by norm_num) (by norm_num)
                (by decide))
              (.cons (dfits_mk 251 61 (by decide) (by decide) (by norm_num) (by norm_num)
                  (by decide))
                (.cons (dfits_mk 25 149 (by decide) (by decide) (by norm_num) (by norm_num)
                    (by decide))
                  (.nil 25)))))))
  all_goals (rw [defectZ_singleton]; norm_num)

/-- **`3n + 439` has an `r = 4` cycle with a single positive defect** `149 → 221 → 523 → 251 →
149` on `(2,2)(2,1)(1,2)(1,2)`, defect signs `(-, +, -, -)`: the statement of
`single_pos_defect_no_cycle_le_1292` fails verbatim for `d = 439`, already at `r = 4`. -/
theorem one_positive_four_cycle_3n_plus_439 :
    DPath 439 149 (ones 0 ++ [⟨2, 2⟩] ++ ones 0 ++ [⟨2, 1⟩] ++ ones 0 ++ [⟨1, 2⟩] ++ ones 0 ++
      [⟨1, 2⟩]) 149 ∧ 149 ≠ 439 ∧
    defectZ [(⟨2, 2⟩ : Circuit)] ≤ 0 ∧ 0 < defectZ [(⟨2, 1⟩ : Circuit)] ∧
    defectZ [(⟨1, 2⟩ : Circuit)] ≤ 0 := by
  refine ⟨?_, by decide, ?_, ?_, ?_⟩
  · exact .cons (dfits_mk 221 147 (by decide) (by decide) (by norm_num) (by norm_num)
        (by decide))
      (.cons (dfits_mk 523 165 (by decide) (by decide) (by norm_num) (by norm_num)
          (by decide))
        (.cons (dfits_mk 251 481 (by decide) (by decide) (by norm_num) (by norm_num)
            (by decide))
          (.cons (dfits_mk 149 345 (by decide) (by decide) (by norm_num) (by norm_num)
              (by decide))
            (.nil 149))))
  · rw [defectZ_singleton]; norm_num
  · rw [defectZ_two_one]; norm_num
  · rw [defectZ_one_two]; norm_num

end Strike1

/-! ## Strike 2: Christoffel words are one word per signature; common factors pump -/

section Strike2

/-- The pair reached from the seeds `(u, v)` along a Stern–Brocot path, root first:
`false` is the move `(u, v) ↦ (u, u ++ v)` and `true` is `(u, v) ↦ (u ++ v, v)`. -/
def sbPair : List Bool → List Circuit → List Circuit → List Circuit × List Circuit
  | [], u, v => (u, v)
  | false :: p, u, v => sbPair p u (u ++ v)
  | true :: p, u, v => sbPair p (u ++ v) v

/-- Multiplicities of the two seeds in the word `u ++ v` at the end of a path. -/
def sbMult : List Bool → ℕ × ℕ
  | [] => (1, 1)
  | false :: p => ((sbMult p).1 + (sbMult p).2, (sbMult p).2)
  | true :: p => ((sbMult p).1, (sbMult p).1 + (sbMult p).2)

theorem sbPair_snoc_false (p : List Bool) (u v : List Circuit) :
    sbPair (p ++ [false]) u v = ((sbPair p u v).1, (sbPair p u v).1 ++ (sbPair p u v).2) := by
  induction p generalizing u v with
  | nil => rfl
  | cons m p ih => cases m <;> simp only [List.cons_append, sbPair, ih]

theorem sbPair_snoc_true (p : List Bool) (u v : List Circuit) :
    sbPair (p ++ [true]) u v = ((sbPair p u v).1 ++ (sbPair p u v).2, (sbPair p u v).2) := by
  induction p generalizing u v with
  | nil => rfl
  | cons m p ih => cases m <;> simp only [List.cons_append, sbPair, ih]

/-- Every standard pair is the end of a Stern–Brocot path. -/
theorem standardPair_exists_path {u₀ v₀ u v : List Circuit} (h : StandardPair u₀ v₀ u v) :
    ∃ p : List Bool, sbPair p u₀ v₀ = (u, v) := by
  induction h with
  | base => exact ⟨[], rfl⟩
  | left _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ [false], by rw [sbPair_snoc_false, hp]⟩
  | right _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ [true], by rw [sbPair_snoc_true, hp]⟩

theorem sbPair_odds (p : List Bool) (u v : List Circuit) :
    circuitOdds ((sbPair p u v).1 ++ (sbPair p u v).2) =
      (sbMult p).1 * circuitOdds u + (sbMult p).2 * circuitOdds v := by
  induction p generalizing u v with
  | nil => simp [sbPair, sbMult, odds_append]
  | cons m p ih =>
    cases m
    · simp only [sbPair, sbMult, ih, odds_append]; ring
    · simp only [sbPair, sbMult, ih, odds_append]; ring

theorem sbPair_steps (p : List Bool) (u v : List Circuit) :
    circuitSteps ((sbPair p u v).1 ++ (sbPair p u v).2) =
      (sbMult p).1 * circuitSteps u + (sbMult p).2 * circuitSteps v := by
  induction p generalizing u v with
  | nil => simp [sbPair, sbMult, steps_append]
  | cons m p ih =>
    cases m
    · simp only [sbPair, sbMult, ih, steps_append]; ring
    · simp only [sbPair, sbMult, ih, steps_append]; ring

theorem sbMult_pos (p : List Bool) : 1 ≤ (sbMult p).1 ∧ 1 ≤ (sbMult p).2 := by
  induction p with
  | nil => exact ⟨le_refl _, le_refl _⟩
  | cons m p ih => cases m <;> simp only [sbMult] <;> omega

/-- **Euclid on the Stern–Brocot tree:** the multiplicity pair determines the path. -/
theorem sbMult_injective : ∀ p q : List Bool, sbMult p = sbMult q → p = q := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons m q =>
      have hq := sbMult_pos q
      cases m <;> simp only [sbMult, Prod.mk.injEq] at h <;> omega
  | cons m p ih =>
    intro q h
    have hp := sbMult_pos p
    cases q with
    | nil => cases m <;> simp only [sbMult, Prod.mk.injEq] at h <;> omega
    | cons m' q =>
      have hq := sbMult_pos q
      cases m <;> cases m' <;> simp only [sbMult, Prod.mk.injEq] at h
      · have h' : sbMult p = sbMult q := Prod.ext (by omega) (by omega)
        rw [ih q h']
      · omega
      · omega
      · have h' : sbMult p = sbMult q := Prod.ext (by omega) (by omega)
        rw [ih q h']

/-- **One Christoffel word per signature.**  Over any two seeds whose signatures `(K, S)` are
linearly independent, two Christoffel words with the same `(K, S)` are equal. -/
theorem christoffel_unique_of_signature {u₀ v₀ w w' : List Circuit}
    (hdet : circuitOdds u₀ * circuitSteps v₀ ≠ circuitOdds v₀ * circuitSteps u₀)
    (hw : IsChristoffelWord u₀ v₀ w) (hw' : IsChristoffelWord u₀ v₀ w')
    (hK : circuitOdds w = circuitOdds w') (hS : circuitSteps w = circuitSteps w') : w = w' := by
  obtain ⟨u, v, huv, rfl⟩ := hw
  obtain ⟨u', v', huv', rfl⟩ := hw'
  obtain ⟨p, hp⟩ := standardPair_exists_path huv
  obtain ⟨q, hq⟩ := standardPair_exists_path huv'
  have e1 : u ++ v = (sbPair p u₀ v₀).1 ++ (sbPair p u₀ v₀).2 := by rw [hp]
  have e2 : u' ++ v' = (sbPair q u₀ v₀).1 ++ (sbPair q u₀ v₀).2 := by rw [hq]
  rw [e1, e2] at hK hS ⊢
  rw [sbPair_odds, sbPair_odds] at hK
  rw [sbPair_steps, sbPair_steps] at hS
  have hdetZ : ((circuitOdds u₀ : ℤ) * circuitSteps v₀ - circuitOdds v₀ * circuitSteps u₀) ≠ 0 := by
    intro h
    exact hdet (by exact_mod_cast sub_eq_zero.mp h)
  have hKz : ((sbMult p).1 : ℤ) * circuitOdds u₀ + (sbMult p).2 * circuitOdds v₀ =
      (sbMult q).1 * circuitOdds u₀ + (sbMult q).2 * circuitOdds v₀ := by exact_mod_cast hK
  have hSz : ((sbMult p).1 : ℤ) * circuitSteps u₀ + (sbMult p).2 * circuitSteps v₀ =
      (sbMult q).1 * circuitSteps u₀ + (sbMult q).2 * circuitSteps v₀ := by exact_mod_cast hS
  have h1 : (((sbMult p).1 : ℤ) - (sbMult q).1) *
      ((circuitOdds u₀ : ℤ) * circuitSteps v₀ - circuitOdds v₀ * circuitSteps u₀) = 0 := by
    linear_combination (circuitSteps v₀ : ℤ) * hKz - (circuitOdds v₀ : ℤ) * hSz
  have h2 : (((sbMult p).2 : ℤ) - (sbMult q).2) *
      ((circuitOdds u₀ : ℤ) * circuitSteps v₀ - circuitOdds v₀ * circuitSteps u₀) = 0 := by
    linear_combination (circuitOdds u₀ : ℤ) * hSz - (circuitSteps u₀ : ℤ) * hKz
  have h1' := (mul_eq_zero.mp h1).resolve_right hdetZ
  have h2' := (mul_eq_zero.mp h2).resolve_right hdetZ
  have hpq : p = q := sbMult_injective p q
    (Prod.ext (by exact_mod_cast sub_eq_zero.mp h1') (by exact_mod_cast sub_eq_zero.mp h2'))
  rw [hpq]

theorem standardFlatPair_standardPair {u v : List Circuit} (h : StandardFlatPair u v) :
    StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v := by
  induction h with
  | base => exact .base
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- **One Christoffel flat word per signature `(K, S)`.** -/
theorem christoffel_flat_unique {w w' : List Circuit}
    (hw : IsChristoffelFlat w) (hw' : IsChristoffelFlat w')
    (hK : circuitOdds w = circuitOdds w') (hS : circuitSteps w = circuitSteps w') : w = w' := by
  obtain ⟨u, v, huv, rfl⟩ := hw
  obtain ⟨u', v', huv', rfl⟩ := hw'
  exact christoffel_unique_of_signature (u₀ := [⟨1, 1⟩]) (v₀ := [⟨2, 1⟩]) (by decide)
    ⟨u, v, standardFlatPair_standardPair huv, rfl⟩
    ⟨u', v', standardFlatPair_standardPair huv', rfl⟩ hK hS

/-- **A Christoffel orbit is small.**  Any finite set of words, each a rotation of a
Christoffel flat word of signature `(K, S)`, has at most `S - K` elements (the common length
`a + b`). -/
theorem christoffel_orbit_card_le (K S : ℕ) (T : Finset (List Circuit))
    (hT : ∀ t ∈ T, ∃ x y, IsChristoffelFlat (x ++ y) ∧ circuitOdds (x ++ y) = K ∧
      circuitSteps (x ++ y) = S ∧ t = y ++ x) : T.card ≤ S - K := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨x₀, y₀, hc₀, hK₀, hS₀, -⟩ := hT t₀ ht₀
  set w := x₀ ++ y₀ with hw
  have hflat : FlatWord w := by
    obtain ⟨u, v, huv, huv'⟩ := hc₀
    rw [huv']
    exact Collatz.Wave15D.flat_append_iff.mpr
      ⟨(Collatz.Wave15D.standardFlatPair_props huv).1,
        (Collatz.Wave15D.standardFlatPair_props huv).2.1⟩
  have hlen : w.length = S - K := by
    rw [(Collatz.Wave15D.flat_signature_bijection hflat).2.2.2.1, hK₀, hS₀]
  have hsub : T ⊆ (Finset.range w.length).image (fun i => w.rotate i) := by
    intro t ht
    obtain ⟨x, y, hc, hK, hS, rfl⟩ := hT t ht
    have hxy : x ++ y = w := christoffel_flat_unique hc hc₀ (hK.trans hK₀.symm) (hS.trans hS₀.symm)
    have hpos : 0 < w.length := by
      obtain ⟨u, v, huv, huv'⟩ := hc₀
      have := (Collatz.Wave15D.standardFlatPair_props huv).2.2.1
      have h2 := (Collatz.Wave15D.flat_signature_bijection hflat).1
      rw [huv', Collatz.Wave15D.countOneOne_append] at h2
      rw [huv']
      omega
    rw [Finset.mem_image]
    refine ⟨x.length % w.length, Finset.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
    rw [List.rotate_mod, ← hxy, List.rotate_append_length_eq]
  calc T.card ≤ ((Finset.range w.length).image (fun i => w.rotate i)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range w.length).card := Finset.card_image_le
    _ = S - K := by rw [Finset.card_range, hlen]

/-- The flat word with `(2, 1)` exactly at the positions of `s`. -/
def flatWordOf {n : ℕ} (s : Finset (Fin n)) : List Circuit :=
  List.ofFn (fun i : Fin n => if i ∈ s then (⟨2, 1⟩ : Circuit) else ⟨1, 1⟩)

theorem flatWordOf_flat {n : ℕ} (s : Finset (Fin n)) : FlatWord (flatWordOf s) := by
  intro c hc
  unfold flatWordOf at hc
  rw [List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  by_cases h : i ∈ s
  · right; simp [h]
  · left; simp [h]

theorem flatWordOf_injective {n : ℕ} : Function.Injective (flatWordOf (n := n)) := by
  intro s t h
  unfold flatWordOf at h
  have hf := List.ofFn_injective h
  ext i
  have hi := congrFun hf i
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [h1, h2] at hi ⊢

theorem flatWordOf_odds {n : ℕ} (s : Finset (Fin n)) :
    circuitOdds (flatWordOf s) = n + s.card := by
  unfold flatWordOf circuitOdds
  rw [List.map_ofFn, List.sum_ofFn]
  have : ∀ i : Fin n, ((Circuit.rise ∘ fun i : Fin n =>
      if i ∈ s then (⟨2, 1⟩ : Circuit) else ⟨1, 1⟩) i) = 1 + if i ∈ s then 1 else 0 := by
    intro i
    by_cases h : i ∈ s <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
  simp

theorem flatWordOf_steps {n : ℕ} (s : Finset (Fin n)) :
    circuitSteps (flatWordOf s) = 2 * n + s.card := by
  unfold flatWordOf circuitSteps
  rw [List.map_ofFn, List.sum_ofFn]
  have : ∀ i : Fin n, (((fun c : Circuit => c.rise + c.fall) ∘ fun i : Fin n =>
      if i ∈ s then (⟨2, 1⟩ : Circuit) else ⟨1, 1⟩) i) = 2 + if i ∈ s then 1 else 0 := by
    intro i
    by_cases h : i ∈ s <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
  simp [mul_comm]

/-- **All flat words of a signature.**  There are `choose (a + b) b` distinct flat words with
`a` circuits `(1, 1)` and `b` circuits `(2, 1)`, i.e. with `(K, S) = (a + 2 b, 2 a + 3 b)`. -/
theorem flat_words_with_signature (a b : ℕ) :
    ∃ W : Finset (List Circuit), W.card = Nat.choose (a + b) b ∧
      ∀ w ∈ W, FlatWord w ∧ circuitOdds w = a + 2 * b ∧ circuitSteps w = 2 * a + 3 * b := by
  refine ⟨((Finset.univ : Finset (Fin (a + b))).powersetCard b).image flatWordOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ flatWordOf_injective, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hc : s.card = b := (Finset.mem_powersetCard.mp hs).2
    refine ⟨flatWordOf_flat s, ?_, ?_⟩
    · rw [flatWordOf_odds, hc]; omega
    · rw [flatWordOf_steps, hc]; omega

private theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.centralBinom m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h2 : (m + 1) * (2 * Nat.centralBinom m) ≤ (m + 1) * Nat.centralBinom (m + 1) := by
      rw [h]
      nlinarith [Nat.zero_le (Nat.centralBinom m), Nat.zero_le m,
        Nat.zero_le (m * Nat.centralBinom m)]
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos m)
    calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      _ ≤ 2 * Nat.centralBinom m := by omega
      _ ≤ _ := h3

/-- `choose (a + b) b` is exponential in `min a b`. -/
theorem two_pow_min_le_choose (a b : ℕ) : 2 ^ min a b ≤ Nat.choose (a + b) b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, ← Nat.choose_symm_add]
    calc 2 ^ a ≤ Nat.centralBinom a := two_pow_le_centralBinom a
      _ = Nat.choose (a + a) a := by rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      _ ≤ Nat.choose (a + b) a := Nat.choose_le_choose a (by omega)
  · rw [min_eq_right h]
    calc 2 ^ b ≤ Nat.centralBinom b := two_pow_le_centralBinom b
      _ = Nat.choose (b + b) b := by rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      _ ≤ Nat.choose (a + b) b := Nat.choose_le_choose b (by omega)

/-- **Christoffel words are exponentially sparse among flat words.**  For every `(a, b)` there
is a set of `choose (a + b) b ≥ 2^min(a, b)` flat words of signature
`(K, S) = (a + 2 b, 2 a + 3 b)` in which every subfamily of rotations of Christoffel flat words
has at most `a + b` members. -/
theorem christoffel_exponentially_sparse (a b : ℕ) :
    ∃ W : Finset (List Circuit),
      (∀ w ∈ W, FlatWord w ∧ circuitOdds w = a + 2 * b ∧ circuitSteps w = 2 * a + 3 * b) ∧
      W.card = Nat.choose (a + b) b ∧ 2 ^ min a b ≤ W.card ∧
      ∀ T : Finset (List Circuit), T ⊆ W →
        (∀ t ∈ T, ∃ x y, IsChristoffelFlat (x ++ y) ∧ t = y ++ x) → T.card ≤ a + b := by
  obtain ⟨W, hcard, hW⟩ := flat_words_with_signature a b
  refine ⟨W, hW, hcard, by rw [hcard]; exact two_pow_min_le_choose a b, ?_⟩
  intro T hTW hT
  have h := christoffel_orbit_card_le (a + 2 * b) (2 * a + 3 * b) T (by
    intro t ht
    obtain ⟨x, y, hc, rfl⟩ := hT t ht
    obtain ⟨-, hK, hS⟩ := hW _ (hTW ht)
    refine ⟨x, y, hc, ?_, ?_, rfl⟩
    · rw [odds_append] at hK ⊢; omega
    · rw [steps_append] at hS ⊢; omega)
  omega

/-! ### Pumping: neutral blocks, and infinite one-swap families with a common factor -/

theorem wordPow_add (u : List Circuit) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [wordPow, ih, List.append_assoc]

/-- A word and each of its powers have proportional `(defect, D)` vectors. -/
theorem cocycleDet_wordPow_right (u : List Circuit) (n : ℕ) :
    cocycleDet u (wordPow u n) = 0 := by
  induction n with
  | zero =>
    simp [wordPow, cocycleDet, defectZ, cutDenZ, circuitFallSum, circuitOdds, circuitSteps]
  | succ n ih => rw [wordPow, cocycleDet_append_right, ih, mul_zero]

/-- **Insertion lemma.**  A block `X` with `2^S(X) ≡ 1`, `3^K(X) ≡ 1` and `defectZ X ≡ 0`
modulo `M` can be inserted anywhere without changing the defect or `D` modulo `M`. -/
theorem insert_block_mod_invariant {M : ℤ} {X : List Circuit} (a c : List Circuit)
    (h2 : M ∣ 2 ^ circuitSteps X - 1) (h3 : M ∣ 3 ^ circuitOdds X - 1) (hd : M ∣ defectZ X) :
    M ∣ defectZ (a ++ X ++ c) - defectZ (a ++ c) ∧
      M ∣ cutDenZ (a ++ X ++ c) - cutDenZ (a ++ c) := by
  constructor
  · have e : defectZ (a ++ X ++ c) - defectZ (a ++ c) =
        (3 ^ circuitOdds X - 1) * (3 ^ circuitOdds c * defectZ a) +
          defectZ X * (3 ^ circuitOdds c * 2 ^ circuitSteps a) +
          (2 ^ circuitSteps X - 1) * (2 ^ circuitSteps a * defectZ c) := by
      rw [defectZ_append (a ++ X) c, defectZ_append a X, defectZ_append a c, steps_append,
        pow_add]
      ring
    rw [e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_left hd _))
      (dvd_mul_of_dvd_left h2 _)
  · have e : cutDenZ (a ++ X ++ c) - cutDenZ (a ++ c) =
        (2 ^ circuitSteps X - 1) * (2 ^ circuitSteps a * 2 ^ circuitSteps c) -
          (3 ^ circuitOdds X - 1) * (3 ^ circuitOdds a * 3 ^ circuitOdds c) := by
      unfold cutDenZ
      simp only [odds_append, steps_append, pow_add]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h3 _)

/-- If `M` is prime to `D(u)` and divides `D(u^n)`, then it divides the defect of `u^n`. -/
theorem neutral_power_block {M : ℤ} {u : List Circuit} (n : ℕ)
    (hcop : IsCoprime M (cutDenZ u)) (h : M ∣ cutDenZ (wordPow u n)) :
    M ∣ defectZ (wordPow u n) := by
  have h0 := cocycleDet_wordPow_right u n
  unfold cocycleDet at h0
  have h1 : M ∣ defectZ (wordPow u n) * cutDenZ u := by
    have e : defectZ (wordPow u n) * cutDenZ u = defectZ u * cutDenZ (wordPow u n) := by
      linarith
    rw [e]
    exact dvd_mul_of_dvd_right h _
  exact hcop.dvd_of_dvd_mul_right h1

private theorem int_dvd_pow_sub_one {M x : ℕ} (hx : Nat.Coprime x M) (k : ℕ) :
    (M : ℤ) ∣ (x : ℤ) ^ (Nat.totient M * k) - 1 := by
  have h1 : x ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hx
  have h2 : (x ^ Nat.totient M) ^ k ≡ 1 ^ k [MOD M] := h1.pow k
  rw [one_pow, ← pow_mul] at h2
  have h3 := Nat.modEq_iff_dvd.mp h2.symm
  push_cast at h3
  exact h3

/-- **Neutral blocks exist for every modulus prime to `6 D(u)`:** the powers `u^(φ(M) t)`. -/
theorem neutral_block_exists {M : ℕ} (hM2 : Nat.Coprime 2 M) (hM3 : Nat.Coprime 3 M)
    (u : List Circuit) (hcop : IsCoprime (M : ℤ) (cutDenZ u)) (t : ℕ) :
    (M : ℤ) ∣ 2 ^ circuitSteps (wordPow u (Nat.totient M * t)) - 1 ∧
      (M : ℤ) ∣ 3 ^ circuitOdds (wordPow u (Nat.totient M * t)) - 1 ∧
      (M : ℤ) ∣ defectZ (wordPow u (Nat.totient M * t)) := by
  have h2 : (M : ℤ) ∣ 2 ^ circuitSteps (wordPow u (Nat.totient M * t)) - 1 := by
    rw [steps_wordPow, show circuitSteps u * (Nat.totient M * t) =
      Nat.totient M * (circuitSteps u * t) by ring]
    exact_mod_cast int_dvd_pow_sub_one hM2 (circuitSteps u * t)
  have h3 : (M : ℤ) ∣ 3 ^ circuitOdds (wordPow u (Nat.totient M * t)) - 1 := by
    rw [odds_wordPow, show circuitOdds u * (Nat.totient M * t) =
      Nat.totient M * (circuitOdds u * t) by ring]
    exact_mod_cast int_dvd_pow_sub_one hM3 (circuitOdds u * t)
  refine ⟨h2, h3, neutral_power_block _ hcop ?_⟩
  have e : cutDenZ (wordPow u (Nat.totient M * t)) =
      (2 ^ circuitSteps (wordPow u (Nat.totient M * t)) - 1) -
        (3 ^ circuitOdds (wordPow u (Nat.totient M * t)) - 1) := by
    unfold cutDenZ; ring
  rw [e]
  exact dvd_sub h2 h3

/-- **Common factors pump.**  If `M` (prime to `6 D(u)`) divides both `D(w₀)` and the defect of
`w₀`, it divides both for every `u^(φ(M) t) ++ w₀`. -/
theorem common_factor_pumping {M : ℕ} (hM2 : Nat.Coprime 2 M) (hM3 : Nat.Coprime 3 M)
    {u w₀ : List Circuit} (hcop : IsCoprime (M : ℤ) (cutDenZ u))
    (hD : (M : ℤ) ∣ cutDenZ w₀) (hW : (M : ℤ) ∣ defectZ w₀) (t : ℕ) :
    (M : ℤ) ∣ cutDenZ (wordPow u (Nat.totient M * t) ++ w₀) ∧
      (M : ℤ) ∣ defectZ (wordPow u (Nat.totient M * t) ++ w₀) := by
  obtain ⟨h2, h3, hd⟩ := neutral_block_exists hM2 hM3 u hcop t
  have h := insert_block_mod_invariant (M := (M : ℤ)) [] w₀ h2 h3 hd
  simp only [List.nil_append] at h
  constructor
  · have := dvd_add h.2 hD
    simpa using this
  · have := dvd_add h.1 hW
    simpa using this

private theorem cutDen_cast {w : List Circuit} (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) :
    (cutDen w : ℤ) = cutDenZ w := by
  unfold cutDen cutDenZ
  rw [Nat.cast_sub hlt.le]
  push_cast
  rfl

private theorem flat_wordPow {u : List Circuit} (hu : FlatWord u) (n : ℕ) :
    FlatWord (wordPow u n) := by
  induction n with
  | zero => intro c hc; simp [wordPow] at hc
  | succ n ih => rw [wordPow]; exact Collatz.Wave15D.flat_append_iff.mpr ⟨hu, ih⟩

private theorem standardFlatPair_wordPow {u v : List Circuit} (huv : StandardFlatPair u v)
    (n : ℕ) : StandardFlatPair u (wordPow u n ++ v) := by
  induction n with
  | zero => simpa [wordPow] using huv
  | succ n ih =>
    have h := StandardFlatPair.left ih
    rw [wordPow, List.append_assoc]
    exact h

private theorem pumped_sign {u base : List Circuit}
    (hupos : 3 ^ circuitOdds u < 2 ^ circuitSteps u)
    (hpos : 3 ^ circuitOdds base < 2 ^ circuitSteps base) (n : ℕ) :
    3 ^ circuitOdds (wordPow u n ++ base) < 2 ^ circuitSteps (wordPow u n ++ base) := by
  have h1 : 3 ^ (circuitOdds u * n) ≤ 2 ^ (circuitSteps u * n) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hupos.le n
  rw [odds_append, steps_append, pow_add, pow_add, odds_wordPow, steps_wordPow]
  exact Nat.mul_lt_mul_of_le_of_lt h1 hpos (by positivity)

private theorem flat_of_check {w : List Circuit}
    (h : w.all (fun c => decide (c = (⟨1, 1⟩ : Circuit)) || decide (c = (⟨2, 1⟩ : Circuit))) =
      true) : FlatWord w := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

/-- **Pumped one-swap families.**  Let `base` be a flat word with the signature of the
Christoffel word `base' = u^(m+1) ++ v`, and let a prime `p ∉ {2, 3}`, prime to `D(u)`, divide
both `D(base)` and the flat weight of `base`.  Then for every `t` the word
`u^((p-1) t) ++ base` is flat, positive, not Christoffel, has the same `D` as the Christoffel
word `u^((p-1) t) ++ base'`, and `p` divides both its `D` and its weight. -/
theorem one_swap_pumped_family {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {u v base base' : List Circuit} (m : ℕ)
    (huv : StandardFlatPair u v) (hbase' : base' = wordPow u (m + 1) ++ v)
    (hflat : FlatWord base)
    (hK : circuitOdds base = circuitOdds base') (hS : circuitSteps base = circuitSteps base')
    (hupos : 3 ^ circuitOdds u < 2 ^ circuitSteps u)
    (hpos : 3 ^ circuitOdds base < 2 ^ circuitSteps base)
    (hcop : IsCoprime (p : ℤ) (cutDenZ u))
    (hD : p ∣ cutDen base) (hW : p ∣ flatDefectWeight base) (t : ℕ) :
    IsChristoffelFlat (wordPow u ((p - 1) * t) ++ base') ∧
      FlatWord (wordPow u ((p - 1) * t) ++ base) ∧
      ¬ IsChristoffelFlat (wordPow u ((p - 1) * t) ++ base) ∧
      3 ^ circuitOdds (wordPow u ((p - 1) * t) ++ base) <
        2 ^ circuitSteps (wordPow u ((p - 1) * t) ++ base) ∧
      circuitOdds (wordPow u ((p - 1) * t) ++ base) =
        circuitOdds u * ((p - 1) * t) + circuitOdds base ∧
      cutDen (wordPow u ((p - 1) * t) ++ base) = cutDen (wordPow u ((p - 1) * t) ++ base') ∧
      p ∣ cutDen (wordPow u ((p - 1) * t) ++ base) ∧
      p ∣ flatDefectWeight (wordPow u ((p - 1) * t) ++ base) := by
  obtain ⟨n, hn⟩ : ∃ n, n = (p - 1) * t := ⟨_, rfl⟩
  rw [← hn]
  have hu : FlatWord u := (Collatz.Wave15D.standardFlatPair_props huv).1
  have hflatw : FlatWord (wordPow u n ++ base) :=
    Collatz.Wave15D.flat_append_iff.mpr ⟨flat_wordPow hu n, hflat⟩
  have hsign : 3 ^ circuitOdds (wordPow u n ++ base) < 2 ^ circuitSteps (wordPow u n ++ base) :=
    pumped_sign hupos hpos n
  have hM2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hM3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)
  have hWd : defectZ base = 6 * (flatDefectWeight base : ℤ) :=
    Collatz.Wave15D.flat_defect_pos_sum hflat
  have hWdw : defectZ (wordPow u n ++ base) = 6 * (flatDefectWeight (wordPow u n ++ base) : ℤ) :=
    Collatz.Wave15D.flat_defect_pos_sum hflatw
  have hpump := common_factor_pumping hM2 hM3 (u := u) (w₀ := base) hcop
    (by rw [← cutDen_cast hpos]; exact Int.natCast_dvd_natCast.mpr hD)
    (by rw [hWd]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hW) 6) t
  rw [Nat.totient_prime hp, ← hn] at hpump
  have hDw : p ∣ cutDen (wordPow u n ++ base) := by
    have := hpump.1
    rw [← cutDen_cast hsign] at this
    exact Int.natCast_dvd_natCast.mp this
  have hWw : p ∣ flatDefectWeight (wordPow u n ++ base) := by
    have h6 := hpump.2
    rw [hWdw] at h6
    have h6' : p ∣ 6 * flatDefectWeight (wordPow u n ++ base) := by exact_mod_cast h6
    rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
    · exfalso
      rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from h) with h' | h'
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
    · exact h
  refine ⟨?_, hflatw, ?_, hsign, ?_, ?_, hDw, hWw⟩
  · refine ⟨u, wordPow u (n + m) ++ v, standardFlatPair_wordPow huv (n + m), ?_⟩
    rw [hbase', ← List.append_assoc, ← wordPow_add]
    show wordPow u (n + m + 1) ++ v = _
    rw [wordPow, List.append_assoc]
  · intro hc
    have hcop' := Collatz.Wave15D.christoffel_coprime_weight_cutDen hc hsign
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hWw hDw
      rwa [Nat.Coprime.gcd_eq_one hcop'] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  · rw [odds_append, odds_wordPow]
  · unfold cutDen
    rw [odds_append, odds_append, steps_append, steps_append, hK, hS]

/-- **`p = 7`: an infinite one-swap family.**  For every `t`, the flat word
`((1,1)(2,1))^(6t) (1,1) · (1,1)(2,1) · (2,1)(2,1)` with `K = 18 t + 8` is one adjacent swap
away from a Christoffel word, has the same `D`, and `7` divides both `D` and the flat weight. -/
theorem one_swap_common_factor_family_seven (t : ℕ) :
    let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
    let a : List Circuit := wordPow u (6 * t) ++ [⟨1, 1⟩]
    let b : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩]
    let w₀ : List Circuit := a ++ [⟨2, 1⟩, ⟨1, 1⟩] ++ b
    let w : List Circuit := a ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ b
    IsChristoffelFlat w₀ ∧ FlatWord w ∧ ¬ IsChristoffelFlat w ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ circuitOdds w = 18 * t + 8 ∧
      cutDen w = cutDen w₀ ∧ 7 ∣ cutDen w ∧ 7 ∣ flatDefectWeight w := by
  intro u a b w₀ w
  have hsp : StandardFlatPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] := .left (.right .base)
  have hcop : IsCoprime ((7 : ℕ) : ℤ) (cutDenZ [⟨1, 1⟩, ⟨2, 1⟩]) := by
    have h5 : cutDenZ [⟨1, 1⟩, ⟨2, 1⟩] = 5 := by decide
    rw [h5]
    exact ⟨-2, 3, by norm_num⟩
  have h := one_swap_pumped_family (p := 7) (by norm_num) (by decide) (by decide)
    (base := [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩])
    (base' := [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) 0
    hsp rfl (flat_of_check (by decide)) (by decide) (by decide) (by decide) (by decide)
    hcop (by decide) (by decide) t
  rw [show (7 : ℕ) - 1 = 6 from rfl] at h
  have e0 : w₀ = wordPow [⟨1, 1⟩, ⟨2, 1⟩] (6 * t) ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] := by
    simp only [w₀, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  have e1 : w = wordPow [⟨1, 1⟩, ⟨2, 1⟩] (6 * t) ++
      [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] := by
    simp only [w, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  rw [e0, e1]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8⟩
  rw [h5]
  have k1 : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = 3 := rfl
  have k2 : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] = 8 := rfl
  rw [k1, k2]
  omega

/-- **`p = 13`: an infinite one-swap family** with `K = 36 t + 41`, obtained from the
Christoffel word `((1,1)(2,1))^(12 t + 12) (1,1)(2,1)(2,1)` by one adjacent swap. -/
theorem one_swap_common_factor_family_thirteen (t : ℕ) :
    let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩]
    let a : List Circuit := wordPow u (12 * t) ++ wordPow u 8 ++ [⟨1, 1⟩]
    let b : List Circuit := [⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    let w₀ : List Circuit := a ++ [⟨2, 1⟩, ⟨1, 1⟩] ++ b
    let w : List Circuit := a ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ b
    IsChristoffelFlat w₀ ∧ FlatWord w ∧ ¬ IsChristoffelFlat w ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ circuitOdds w = 36 * t + 41 ∧
      cutDen w = cutDen w₀ ∧ 13 ∣ cutDen w ∧ 13 ∣ flatDefectWeight w := by
  intro u a b w₀ w
  have hsp : StandardFlatPair [⟨1, 1⟩, ⟨2, 1⟩] [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] := .left (.right .base)
  have hcop : IsCoprime ((13 : ℕ) : ℤ) (cutDenZ [⟨1, 1⟩, ⟨2, 1⟩]) := by
    have h5 : cutDenZ [⟨1, 1⟩, ⟨2, 1⟩] = 5 := by decide
    rw [h5]
    exact ⟨2, -5, by norm_num⟩
  have h := one_swap_pumped_family (p := 13) (by norm_num) (by decide) (by decide)
    (base := wordPow [⟨1, 1⟩, ⟨2, 1⟩] 8 ++
      [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩])
    (base' := wordPow [⟨1, 1⟩, ⟨2, 1⟩] 8 ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) 11
    hsp rfl (flat_of_check (by decide)) (by decide) (by decide) (by decide) (by decide)
    hcop (by decide) (by decide) t
  rw [show (13 : ℕ) - 1 = 12 from rfl] at h
  have e0 : w₀ = wordPow [⟨1, 1⟩, ⟨2, 1⟩] (12 * t) ++ (wordPow [⟨1, 1⟩, ⟨2, 1⟩] 8 ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩,
        ⟨2, 1⟩]) := by
    simp only [w₀, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  have e1 : w = wordPow [⟨1, 1⟩, ⟨2, 1⟩] (12 * t) ++ (wordPow [⟨1, 1⟩, ⟨2, 1⟩] 8 ++
      [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩,
        ⟨2, 1⟩]) := by
    simp only [w, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  rw [e0, e1]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8⟩
  rw [h5]
  have k1 : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] = 3 := rfl
  have k2 : circuitOdds (wordPow [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩] 8 ++
      [⟨1, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩,
        ⟨2, 1⟩]) = 41 := by decide
  rw [k1, k2]
  omega

/-- **`p = 5`: an infinite one-swap family** with `K = 20 t + 17`, obtained from the
Christoffel word `((1,1)(2,1)(2,1))^(4 t + 2) (1,1)(2,1)(2,1)(2,1)` by one adjacent swap. -/
theorem one_swap_common_factor_family_five (t : ℕ) :
    let u : List Circuit := [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    let a : List Circuit := wordPow u (4 * t) ++ wordPow u 1 ++ [⟨1, 1⟩, ⟨2, 1⟩]
    let b : List Circuit := [⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]
    let w₀ : List Circuit := a ++ [⟨2, 1⟩, ⟨1, 1⟩] ++ b
    let w : List Circuit := a ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ b
    IsChristoffelFlat w₀ ∧ FlatWord w ∧ ¬ IsChristoffelFlat w ∧
      3 ^ circuitOdds w < 2 ^ circuitSteps w ∧ circuitOdds w = 20 * t + 17 ∧
      cutDen w = cutDen w₀ ∧ 5 ∣ cutDen w ∧ 5 ∣ flatDefectWeight w := by
  intro u a b w₀ w
  have hsp : StandardFlatPair [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] :=
    .left (.right (.right .base))
  have hcop : IsCoprime ((5 : ℕ) : ℤ) (cutDenZ [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) := by
    have h13 : cutDenZ [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] = 13 := by decide
    rw [h13]
    exact ⟨-5, 2, by norm_num⟩
  have h := one_swap_pumped_family (p := 5) (by norm_num) (by decide) (by decide)
    (base := wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] 1 ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩])
    (base' := wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] 1 ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) 1
    hsp rfl (flat_of_check (by decide)) (by decide) (by decide) (by decide) (by decide)
    hcop (by decide) (by decide) t
  rw [show (5 : ℕ) - 1 = 4 from rfl] at h
  have e0 : w₀ = wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] (4 * t) ++
      (wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] 1 ++
        [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) := by
    simp only [w₀, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  have e1 : w = wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] (4 * t) ++
      (wordPow [⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩] 1 ++
        [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) := by
    simp only [w, a, b, u, List.append_assoc, List.cons_append, List.nil_append]
  rw [e0, e1]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8⟩
  rw [h5]
  have k1 : circuitOdds [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩] = 5 := rfl
  have k2 : circuitOdds (wordPow [(⟨1, 1⟩ : Circuit), ⟨2, 1⟩, ⟨2, 1⟩] 1 ++
      [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨2, 1⟩]) = 17 := by decide
  rw [k1, k2]
  omega

/-! ### The one-swap congruence has exactly three `{2,3}`-monomials -/

private theorem cutDenZ_coprime_smooth {K S : ℕ} (hK : 0 < K) (hS : 0 < S) (i j : ℕ) :
    IsCoprime ((2 : ℤ) ^ S - 3 ^ K) (2 ^ i * 3 ^ j) := by
  have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have h2 : IsCoprime ((2 : ℤ) ^ S - 3 ^ K) 2 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    have e : (2 : ℤ) ^ (s + 1) - 3 ^ K = -(3 ^ K) + 2 * 2 ^ s := by ring
    rw [e]
    exact ((h23.pow_left (m := K)).neg_left).add_mul_left_left _
  have h3 : IsCoprime ((2 : ℤ) ^ S - 3 ^ K) 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    have e : (2 : ℤ) ^ S - 3 ^ (k + 1) = 2 ^ S + 3 * (-(3 ^ k)) := by ring
    rw [e]
    exact (h23.symm.pow_left (m := S)).add_mul_left_left _
  exact (h2.pow_right).mul_right (h3.pow_right)

/-- **Exact term count of the one-swap congruence (16B).**  For a one-swap neighbour `w₁` of a
positive-sign Christoffel flat word `u ++ v = a ++ [c₁, c₂] ++ b`, the cycle condition
`D ∣ defectZ w₁` is equivalent to the vanishing modulo `D` of a sum of exactly three
`{2,3}`-monomials with coefficients `+1, -1, ±1`, each a unit modulo `D`; as an equation over
`ℤ` it is a five-term `S`-unit equation `m₁ - m₂ ± m₃ = q (2^S - 3^K)` whose cofactor `q` is
free.  (A two-term relation would be impossible; a three-term one is not.) -/
theorem one_swap_sunit_three_term {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    ∃ X Y : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((cutDen (a ++ [c₂, c₁] ++ b) : ℤ) ∣ defectZ (a ++ [c₂, c₁] ++ b) ↔
        ∃ q : ℤ,
          (2 : ℤ) ^ (circuitSteps a + circuitSteps u) * 3 ^ circuitOdds b -
              2 ^ circuitSteps a * 3 ^ (circuitOdds b + circuitOdds u) + ε * (2 ^ X * 3 ^ Y) =
            q * (2 ^ circuitSteps (u ++ v) - 3 ^ circuitOdds (u ++ v))) ∧
      IsCoprime (cutDen (a ++ [c₂, c₁] ++ b) : ℤ)
        (2 ^ (circuitSteps a + circuitSteps u) * 3 ^ circuitOdds b) ∧
      IsCoprime (cutDen (a ++ [c₂, c₁] ++ b) : ℤ)
        (2 ^ circuitSteps a * 3 ^ (circuitOdds b + circuitOdds u)) ∧
      IsCoprime (cutDen (a ++ [c₂, c₁] ++ b) : ℤ) (2 ^ X * 3 ^ Y) := by
  obtain ⟨hD, X, Y, hiff⟩ := one_swap_christoffel_sunit_congruence huv heq hswap hlt
  have hmid : 0 < circuitOdds [c₁, c₂] ∧ 0 < circuitSteps [c₁, c₂] := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by decide⟩
  have hKpos : 0 < circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append]; omega
  have hSpos : 0 < circuitSteps (u ++ v) := by
    rw [heq, steps_append, steps_append]; omega
  have hcast : (cutDen (a ++ [c₂, c₁] ++ b) : ℤ) =
      (2 : ℤ) ^ circuitSteps (u ++ v) - 3 ^ circuitOdds (u ++ v) := by
    rw [hD]
    unfold cutDen
    rw [Nat.cast_sub hlt.le]
    push_cast
    rfl
  refine ⟨X, Y, if c₁ = ⟨1, 1⟩ then -1 else 1, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs
    · right; rfl
    · left; rfl
  · rw [hiff, hcast, dvd_iff_exists_eq_mul_left]
    have e : (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
        (if c₁ = ⟨1, 1⟩ then -1 else 1) * ((2 : ℤ) ^ X * 3 ^ Y) =
        (2 : ℤ) ^ (circuitSteps a + circuitSteps u) * 3 ^ circuitOdds b -
          2 ^ circuitSteps a * 3 ^ (circuitOdds b + circuitOdds u) +
          (if c₁ = ⟨1, 1⟩ then -1 else 1) * (2 ^ X * 3 ^ Y) := by
      unfold cutDenZ
      ring
    rw [e]
  · rw [hcast]; exact cutDenZ_coprime_smooth hKpos hSpos _ _
  · rw [hcast]; exact cutDenZ_coprime_smooth hKpos hSpos _ _
  · rw [hcast]; exact cutDenZ_coprime_smooth hKpos hSpos _ _

end Strike2

/-! ## Strike 3: overlapping windows (T16) and three logarithms (T15/T16) -/

section Strike3

open Collatz.Theory.EffectiveLinearFormsAndPade

/-- Heights at the even circuits of the extremal two-circuit period of the overlapping-window
game of `potR_step` (`D = 1.584963`, `ε = 0.584962`, window `416.6 + 6.8 c`): the even circuit
has cofactor `0`, the odd one pays the least cofactor allowed by the two windows it serves. -/
noncomputable def overlapOrbit (h₀ : ℝ) : ℕ → ℝ
  | 0 => h₀
  | j + 1 => 1584963 / 1000000 * (1584963 / 1000000 * overlapOrbit h₀ j) -
      584962 / 1000000 *
        max 0 ((1584963 / 1000000 * overlapOrbit h₀ j - 2083 / 5) / (34 / 5))

/-- The cofactor paid by the odd circuit of period `j`. -/
noncomputable def overlapCofactor (h₀ : ℝ) (j : ℕ) : ℝ :=
  max 0 ((1584963 / 1000000 * overlapOrbit h₀ j - 2083 / 5) / (34 / 5))

private theorem overlap_step {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ max 0 ((1584963 / 1000000 * x - 2083 / 5) / (34 / 5)) ∧
      1584963 / 1000000 * x ≤
        2083 / 5 + 34 / 5 * max 0 ((1584963 / 1000000 * x - 2083 / 5) / (34 / 5)) ∧
      1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) * x ≤
        1584963 / 1000000 * (1584963 / 1000000 * x) -
          584962 / 1000000 * max 0 ((1584963 / 1000000 * x - 2083 / 5) / (34 / 5)) := by
  rcases le_total ((1584963 / 1000000 * x - 2083 / 5) / (34 / 5)) 0 with h | h
  · rw [max_eq_left h]
    have h' : 1584963 / 1000000 * x - 2083 / 5 ≤ 0 := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 34 / 5)).mp h
      linarith
    exact ⟨le_refl _, by linarith, by linarith⟩
  · rw [max_eq_right h]
    exact ⟨h, by linarith, by linarith⟩

private theorem overlap_step' (h₀ : ℝ) (j : ℕ) (hg : 0 ≤ overlapOrbit h₀ j) :
    0 ≤ overlapCofactor h₀ j ∧
      1584963 / 1000000 * overlapOrbit h₀ j ≤ 2083 / 5 + 34 / 5 * overlapCofactor h₀ j ∧
      1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) *
        overlapOrbit h₀ j ≤ overlapOrbit h₀ (j + 1) ∧
      overlapOrbit h₀ (j + 1) = 1584963 / 1000000 * (1584963 / 1000000 * overlapOrbit h₀ j) -
        584962 / 1000000 * overlapCofactor h₀ j :=
  ⟨(overlap_step hg).1, (overlap_step hg).2.1, (overlap_step hg).2.2, rfl⟩

private theorem overlapOrbit_nonneg {h₀ : ℝ} (h0 : 0 ≤ h₀) (j : ℕ) : 0 ≤ overlapOrbit h₀ j := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h1 := (overlap_step' h₀ j ih).2.2.1
    have h2 : 0 ≤ 1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) *
        overlapOrbit h₀ j := mul_nonneg (by norm_num) ih
    linarith

/-- **A global orbit of the overlapping-window game.**  From every height `h₀ ≥ 0` the
constraint system of `potR_step` (cofactors `≥ 0`, falls `1`, both edge costs, and the
moving-shift window of each of the two consecutive pairs) is satisfied by an orbit that grows by
`D (D - ε/μ)` per two circuits and whose even circuits have rise equal to their height.  This is
a statement about the constraint system, not about actual trajectories. -/
theorem overlap_game_orbit {h₀ : ℝ} (h0 : 0 ≤ h₀) (j : ℕ) :
    0 ≤ overlapOrbit h₀ j ∧ 0 ≤ overlapCofactor h₀ j ∧
      1584963 / 1000000 * overlapOrbit h₀ j + 584962 / 1000000 * 0 + (1 - 1) ≤
        1584963 / 1000000 * overlapOrbit h₀ j ∧
      overlapOrbit h₀ (j + 1) + 584962 / 1000000 * overlapCofactor h₀ j + (1 - 1) ≤
        1584963 / 1000000 * (1584963 / 1000000 * overlapOrbit h₀ j) ∧
      overlapOrbit h₀ j ≤ 2083 / 5 + 34 / 5 * max 0 (overlapCofactor h₀ j) ∧
      1584963 / 1000000 * overlapOrbit h₀ j ≤
        2083 / 5 + 34 / 5 * max (overlapCofactor h₀ j) 0 ∧
      1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) *
        overlapOrbit h₀ j ≤ overlapOrbit h₀ (j + 1) ∧
      (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ j * h₀ ≤
        overlapOrbit h₀ j := by
  have hg := overlapOrbit_nonneg h0 j
  obtain ⟨hc, hw, hgrow, hnext⟩ := overlap_step' h₀ j hg
  refine ⟨hg, hc, by linarith, by linarith, ?_, ?_, hgrow, ?_⟩
  · rw [max_eq_right hc]
    have : 0 ≤ 584963 / 1000000 * overlapOrbit h₀ j := mul_nonneg (by norm_num) hg
    linarith
  · rw [max_eq_left hc]
    exact hw
  · clear hc hw hgrow hnext hg
    induction j with
    | zero => simp [overlapOrbit]
    | succ j ih =>
      have hg := overlapOrbit_nonneg h0 j
      have hgrow := (overlap_step' h₀ j hg).2.2.1
      calc (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ (j + 1) * h₀
          = 1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) *
              ((1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ j *
                h₀) := by ring
        _ ≤ 1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) *
              overlapOrbit h₀ j := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ _ := hgrow

/-- **The form side of the ceiling.**  `S log 2 - K log 3` with
`(S, K) = (7354673373747273033, 4640282259296926456)` is positive and below the cycle gap
`m / 2^71` for every `m ≥ 87`: beyond `86` circuits, no two-logarithm window excludes
`K = 4640282259296926456` at the floor `2^71`. -/
theorem small_gap_witness_from_87 {m : ℕ} (hm : 87 ≤ m) :
    SmallGap 7354673373747273033 4640282259296926456 m 71 := by
  have cert : smallFormCheck 80 90 66 7354673373747273033 4640282259296926456
      27140037257871524217 = true := by decide +kernel
  refine small_form_witness cert ?_
  calc 2 ^ 71 ≤ 87 * 27140037257871524217 := by norm_num
    _ ≤ m * 27140037257871524217 := Nat.mul_le_mul_right _ hm

/-- **The overlapping-window ceiling is below `116`.**  For every `m ≥ 91`, the game orbit
started at height `71` has, among its first `m` circuits, a single circuit of rise at least
`K_w = 4640282259296926456`, and `K_w` carries a positive form below the cycle gap `m / 2^71`.
Hence no argument that uses only the constraints of `potR_step` and a two-logarithm window can
exclude `m ≥ 91` circuits at the floor `2^71`, however the potential and the window are chosen.
(The exact value of this game ceiling, computed by the script, is `87`; T16 proves `86`.) -/
theorem overlap_ceiling_below_116 (m : ℕ) (hm : 91 ≤ m) :
    (4640282259296926456 : ℝ) ≤ overlapOrbit 71 ((m - 1) / 2) ∧
      SmallGap 7354673373747273033 4640282259296926456 m 71 := by
  refine ⟨?_, small_gap_witness_from_87 (by omega)⟩
  have hj : 45 ≤ (m - 1) / 2 := by omega
  have h1 := (overlap_game_orbit (h₀ := 71) (by norm_num) ((m - 1) / 2)).2.2.2.2.2.2.2
  have h2 : (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) : ℝ) ^ 45 ≤
      (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ ((m - 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) hj
  have h3 : (4640282259296926456 : ℝ) ≤
      (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ 45 * 71 := by
    norm_num
  calc (4640282259296926456 : ℝ)
      ≤ (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^ 45 * 71 := h3
    _ ≤ (1584963 / 1000000 * (1584963 / 1000000 - 584962 / 1000000 / (34 / 5))) ^
          ((m - 1) / 2) * 71 := mul_le_mul_of_nonneg_right h2 (by norm_num)
    _ ≤ _ := h1

/-- Heights of the orbit in which *every* circuit is covered by its own cofactor
(`h ≤ 416.6 + μ c`): the strongest window of max type, whatever its width. -/
noncomputable def everyOrbit (μ h₀ : ℝ) : ℕ → ℝ
  | 0 => h₀
  | j + 1 => 1584963 / 1000000 * everyOrbit μ h₀ j -
      584962 / 1000000 * max 0 ((everyOrbit μ h₀ j - 2083 / 5) / μ)

/-- The cofactor paid by circuit `j` of `everyOrbit`. -/
noncomputable def everyCofactor (μ h₀ : ℝ) (j : ℕ) : ℝ :=
  max 0 ((everyOrbit μ h₀ j - 2083 / 5) / μ)

private theorem every_step {μ x : ℝ} (hμ : 1 ≤ μ) (hx : 0 ≤ x) :
    0 ≤ max 0 ((x - 2083 / 5) / μ) ∧ max 0 ((x - 2083 / 5) / μ) ≤ x ∧
      x ≤ 2083 / 5 + μ * max 0 ((x - 2083 / 5) / μ) ∧
      (1584963 / 1000000 - 584962 / 1000000 / μ) * x ≤
        1584963 / 1000000 * x - 584962 / 1000000 * max 0 ((x - 2083 / 5) / μ) ∧
      (1 - 1 / μ) * x ≤ x - max 0 ((x - 2083 / 5) / μ) := by
  have hμ0 : 0 < μ := by linarith
  have hxμ : 0 ≤ x / μ := div_nonneg hx hμ0.le
  have hxμ' : x / μ ≤ x := div_le_self hx hμ
  have hA : 0 ≤ (2083 / 5 : ℝ) / μ := by positivity
  have e1 : (x - 2083 / 5) / μ = x / μ - 2083 / 5 / μ := sub_div _ _ _
  have e2 : (1584963 / 1000000 - 584962 / 1000000 / μ) * x =
      1584963 / 1000000 * x - 584962 / 1000000 * (x / μ) := by ring
  have e3 : (1 - 1 / μ) * x = x - x / μ := by ring
  rw [e2, e3]
  rcases le_total ((x - 2083 / 5) / μ) 0 with h | h
  · rw [max_eq_left h]
    have h' : x - 2083 / 5 ≤ 0 := by
      have := (div_le_iff₀ hμ0).mp h
      linarith
    exact ⟨le_refl _, hx, by linarith, by linarith, by linarith⟩
  · rw [max_eq_right h]
    have hmul : μ * ((x - 2083 / 5) / μ) = x - 2083 / 5 := by field_simp
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [hmul]; linarith
    · rw [e1]; linarith
    · rw [e1]; linarith

private theorem everyOrbit_ge_pow {μ h₀ : ℝ} (hμ : 1 ≤ μ) (h0 : 0 ≤ h₀) (j : ℕ) :
    0 ≤ everyOrbit μ h₀ j ∧
      (1584963 / 1000000 - 584962 / 1000000 / μ) ^ j * h₀ ≤ everyOrbit μ h₀ j := by
  have hρ : (0 : ℝ) ≤ 1584963 / 1000000 - 584962 / 1000000 / μ := by
    have : (584962 / 1000000 : ℝ) / μ ≤ 584962 / 1000000 := div_le_self (by norm_num) hμ
    linarith
  induction j with
  | zero => exact ⟨h0, by simp [everyOrbit]⟩
  | succ j ih =>
    have hgrow : (1584963 / 1000000 - 584962 / 1000000 / μ) * everyOrbit μ h₀ j ≤
        everyOrbit μ h₀ (j + 1) := (every_step hμ ih.1).2.2.2.1
    refine ⟨le_trans (mul_nonneg hρ ih.1) hgrow, ?_⟩
    calc (1584963 / 1000000 - 584962 / 1000000 / μ) ^ (j + 1) * h₀
        = (1584963 / 1000000 - 584962 / 1000000 / μ) *
            ((1584963 / 1000000 - 584962 / 1000000 / μ) ^ j * h₀) := by ring
      _ ≤ (1584963 / 1000000 - 584962 / 1000000 / μ) * everyOrbit μ h₀ j :=
          mul_le_mul_of_nonneg_left ih.2 hρ
      _ ≤ _ := hgrow

/-- **The every-circuit orbit.**  For every exponent `μ ≥ 1` and every start `h₀ ≥ 0` there is
an orbit with falls `1` in which every circuit satisfies its own window `h ≤ 416.6 + μ c` with
`0 ≤ c ≤ h` (hence every window of the form `h ≤ 416.6 + μ max(c, c', c'', …)`), all edge costs
hold, the height grows by `D - ε/μ` per circuit and the rise `h - c` of circuit `j` is at least
`(1 - 1/μ) (D - ε/μ)^j h₀`. -/
theorem every_circuit_game_orbit {μ h₀ : ℝ} (hμ : 1 ≤ μ) (h0 : 0 ≤ h₀) (j : ℕ) :
    0 ≤ everyCofactor μ h₀ j ∧ everyCofactor μ h₀ j ≤ everyOrbit μ h₀ j ∧
      everyOrbit μ h₀ j ≤ 2083 / 5 + μ * everyCofactor μ h₀ j ∧
      (∀ c' c'' : ℝ, everyOrbit μ h₀ j ≤
        2083 / 5 + μ * max (everyCofactor μ h₀ j) (max c' c'')) ∧
      everyOrbit μ h₀ (j + 1) + 584962 / 1000000 * everyCofactor μ h₀ j + (1 - 1) ≤
        1584963 / 1000000 * everyOrbit μ h₀ j ∧
      (1584963 / 1000000 - 584962 / 1000000 / μ) * everyOrbit μ h₀ j ≤
        everyOrbit μ h₀ (j + 1) ∧
      (1 - 1 / μ) * ((1584963 / 1000000 - 584962 / 1000000 / μ) ^ j * h₀) ≤
        everyOrbit μ h₀ j - everyCofactor μ h₀ j := by
  obtain ⟨hg, hpow⟩ := everyOrbit_ge_pow hμ h0 j
  have hs : 0 ≤ everyCofactor μ h₀ j ∧ everyCofactor μ h₀ j ≤ everyOrbit μ h₀ j ∧
      everyOrbit μ h₀ j ≤ 2083 / 5 + μ * everyCofactor μ h₀ j ∧
      (1584963 / 1000000 - 584962 / 1000000 / μ) * everyOrbit μ h₀ j ≤
        everyOrbit μ h₀ (j + 1) ∧
      (1 - 1 / μ) * everyOrbit μ h₀ j ≤ everyOrbit μ h₀ j - everyCofactor μ h₀ j :=
    every_step hμ hg
  obtain ⟨hc, hcle, hw, hgrow, hrise⟩ := hs
  have hnext : everyOrbit μ h₀ (j + 1) = 1584963 / 1000000 * everyOrbit μ h₀ j -
      584962 / 1000000 * everyCofactor μ h₀ j := rfl
  have hμ0 : 0 < μ := by linarith
  have h1μ : (0 : ℝ) ≤ 1 - 1 / μ := by
    have : (1 : ℝ) / μ ≤ 1 := div_le_self zero_le_one hμ
    linarith
  refine ⟨hc, hcle, hw, ?_, by linarith, hgrow, ?_⟩
  · intro c' c''
    have : μ * everyCofactor μ h₀ j ≤ μ * max (everyCofactor μ h₀ j) (max c' c'') :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hμ0.le
    linarith
  · exact le_trans (mul_le_mul_of_nonneg_left hpow h1μ) hrise

/-- **Three-circuit (and wider) windows stay below `116`.**  Even if every circuit is covered
by its own cofactor — which implies every max-type window over three or more consecutive
circuits — the orbit from height `71` has a single circuit of rise `≥ K_w` among the first `m`
circuits as soon as `m ≥ 98` at the exponent `μ = 6.8` of T16, and as soon as `m ≥ 101` at
`μ = 5.44` (a `20%` better exponent).  (Exact game ceilings from the script: `93` and `96`.) -/
theorem three_circuit_ceiling_below_116 :
    (∀ m : ℕ, 98 ≤ m →
      (4640282259296926456 : ℝ) ≤
          everyOrbit (34 / 5) 71 (m - 1) - everyCofactor (34 / 5) 71 (m - 1) ∧
        SmallGap 7354673373747273033 4640282259296926456 m 71) ∧
    (∀ m : ℕ, 101 ≤ m →
      (4640282259296926456 : ℝ) ≤
          everyOrbit (136 / 25) 71 (m - 1) - everyCofactor (136 / 25) 71 (m - 1) ∧
        SmallGap 7354673373747273033 4640282259296926456 m 71) := by
  constructor
  · intro m hm
    refine ⟨?_, small_gap_witness_from_87 (by omega)⟩
    have h1 := (every_circuit_game_orbit (μ := 34 / 5) (h₀ := 71) (by norm_num) (by norm_num)
      (m - 1)).2.2.2.2.2.2
    have h2 : (1584963 / 1000000 - 584962 / 1000000 / (34 / 5) : ℝ) ^ 97 ≤
        (1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (4640282259296926456 : ℝ) ≤ (1 - 1 / (34 / 5)) *
        ((1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) ^ 97 * 71) := by norm_num
    calc (4640282259296926456 : ℝ)
        ≤ (1 - 1 / (34 / 5)) *
            ((1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) ^ 97 * 71) := h3
      _ ≤ (1 - 1 / (34 / 5)) *
            ((1584963 / 1000000 - 584962 / 1000000 / (34 / 5)) ^ (m - 1) * 71) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by norm_num)) (by norm_num)
      _ ≤ _ := h1
  · intro m hm
    refine ⟨?_, small_gap_witness_from_87 (by omega)⟩
    have h1 := (every_circuit_game_orbit (μ := 136 / 25) (h₀ := 71) (by norm_num) (by norm_num)
      (m - 1)).2.2.2.2.2.2
    have h2 : (1584963 / 1000000 - 584962 / 1000000 / (136 / 25) : ℝ) ^ 100 ≤
        (1584963 / 1000000 - 584962 / 1000000 / (136 / 25)) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (4640282259296926456 : ℝ) ≤ (1 - 1 / (136 / 25)) *
        ((1584963 / 1000000 - 584962 / 1000000 / (136 / 25)) ^ 100 * 71) := by norm_num
    calc (4640282259296926456 : ℝ)
        ≤ (1 - 1 / (136 / 25)) *
            ((1584963 / 1000000 - 584962 / 1000000 / (136 / 25)) ^ 100 * 71) := h3
      _ ≤ (1 - 1 / (136 / 25)) *
            ((1584963 / 1000000 - 584962 / 1000000 / (136 / 25)) ^ (m - 1) * 71) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by norm_num)) (by norm_num)
      _ ≤ _ := h1

private theorem wall_aux' {L g num : ℝ} (hL : 0 < L) (hg : 0 < g) (h : g ≤ num / L) :
    L ≤ num / g := by
  rw [le_div_iff₀ hL] at h
  rw [le_div_iff₀ hg]
  linarith

/-- **The `116` wall in the pairwise shape `δ (δ - (δ - 1)/μ)`.**  Wave 14D's wall for `116`
circuits at `2^71` is a pair factor `≤ 1.5925`.  In the T16 shape this needs `μ ≤ 1.01`, and
for every `μ ≥ 2` the pair factor stays above `2.04`. -/
theorem overlap_shape_wall_116 {μ : ℝ} (hμ : 0 < μ) :
    (delta * (delta - (delta - 1) / μ) ≤ 15925 / 10000 → μ ≤ 101 / 100) ∧
    (2 ≤ μ → 204 / 100 < delta * (delta - (delta - 1) / μ)) := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have h2 : (1584962 / 1000000 : ℝ) ^ 2 ≤ delta ^ 2 := pow_le_pow_left₀ (by norm_num) d1.le 2
  have h2' : delta ^ 2 ≤ (1584963 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) d2.le 2
  norm_num at h2 h2'
  have e : delta * (delta - (delta - 1) / μ) = delta ^ 2 - (delta ^ 2 - delta) / μ := by
    field_simp
  have hup : (delta ^ 2 - delta) / μ ≤ (927146 / 1000000) / μ :=
    div_le_div_of_nonneg_right (by linarith) hμ.le
  constructor
  · intro h
    rw [e] at h
    have h3 := wall_aux' (g := 919604 / 1000000) (num := 927146 / 1000000) hμ
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith
  · intro h
    rw [e]
    have h4 : (927146 / 1000000 : ℝ) / μ ≤ 927146 / 1000000 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
    norm_num at h4 ⊢
    linarith

/-- **The `116` wall when every circuit pays**, shape `(δ - (δ - 1)/μ)²` per two circuits:
`1.5925` needs `μ ≤ 1.82`, while the factor is above `2.2467` at `μ = 6.8` and above `2.1828`
at `μ = 5.44`. -/
theorem every_circuit_shape_wall_116 {μ : ℝ} (hμ : 1 ≤ μ) :
    ((delta - (delta - 1) / μ) ^ 2 ≤ 15925 / 10000 → μ ≤ 182 / 100) ∧
    22467 / 10000 < (delta - (delta - 1) / (34 / 5)) ^ 2 ∧
    21828 / 10000 < (delta - (delta - 1) / (136 / 25)) ^ 2 := by
  obtain ⟨d1, d2⟩ := delta_enclosure_six
  have hμ0 : 0 < μ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hρ : delta - (delta - 1) / μ ≤ 1262 / 1000 := by
      by_contra hc
      have hc' : (1262 / 1000 : ℝ) < delta - (delta - 1) / μ := not_le.mp hc
      have := pow_lt_pow_left₀ hc' (by norm_num) (n := 2) (by norm_num)
      norm_num at this
      linarith
    have hup : (delta - 1) / μ ≤ (584963 / 1000000) / μ :=
      div_le_div_of_nonneg_right (by linarith) hμ0.le
    have h3 := wall_aux' (g := 322962 / 1000000) (num := 584963 / 1000000) hμ0
      (by norm_num) (by linarith)
    norm_num at h3 ⊢
    linarith
  · have hlo : (1498938 / 1000000 : ℝ) < delta - (delta - 1) / (34 / 5) := by linarith
    have := pow_lt_pow_left₀ hlo (by norm_num) (n := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  · have hlo : (1477432 / 1000000 : ℝ) < delta - (delta - 1) / (136 / 25) := by linarith
    have := pow_lt_pow_left₀ hlo (by norm_num) (n := 2) (by norm_num)
    norm_num at this ⊢
    linarith

/-- **What the T16 chain shape would need for `116`.**  With the window constant `82` and the
budget `(1.953 (F + 1) + 85.02) b^m` of T16, the closing inequality at `m = 116`, `F = 71`
holds for the per-circuit base `b = 1.3479` and fails for `b = 1.3480`; T16 has `b = 1.5414`.
In pair factors: `1.8169` against `2.3759`. -/
theorem t16_chain_shape_base_for_116 :
    82 * 116 * (1953 * 72 + 85020) * 13479 ^ 116 ≤ 2 ^ 71 * (1000 * 10000 ^ 116) ∧
    ¬ (82 * 116 * (1953 * 72 + 85020) * 13480 ^ 116 ≤ 2 ^ 71 * (1000 * 10000 ^ 116)) ∧
    13479 ^ 2 < 18169 * 10000 ∧ 23759 * 10000 < 15414 ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **At the conditional floor `2^71`, T16's `86` is dominated by Wave 14A.**  Under raw
convergence below `2^71`, no cycle with at most `116` circuits has a valley `x ≥ 2^71` (indeed
none exists at all); `t16_one_sided_floor_71` excludes at most `86` there.  The content of T16
at this floor is that its `86` needs no convergence hypothesis. -/
theorem t16_floor_71_dominated_by_14A
    (raw : ∀ {z : ℕ}, 0 < z → z < 2 ^ 71 → ∃ t, iter t z = 1)
    {x : ℕ} {cs : List Circuit} (p : CircuitPath x cs x) (ne : cs ≠ [])
    (len : cs.length ≤ 116) (lo : 2 ^ 71 ≤ x) : False := by
  have h1 : x = 1 := hundred_sixteen_of_raw_two_pow_71 raw p ne len
  rw [h1] at lo
  norm_num at lo

/-- **The three-logarithm bit-loss wall.**  Every admissible instance of
`three_log_baker_window_sharp` (`4 ≤ H`, `m < 2^n`, `656 · 450⁸ n²⁴ H⁹ < m`) has `n ≥ 295`,
exponent `42000000 n⁸ H³ > 2^96` and `m > 2^294`: the bound is never better than
`|Λ| ≥ 2^(-2^96)`. -/
theorem t16_three_log_bit_loss_wall {m n H : ℕ} (hH : 4 ≤ H) (hmn : m < 2 ^ n)
    (hthr : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    295 ≤ n ∧ 2 ^ 96 < 42000000 * n ^ 8 * H ^ 3 ∧ 2 ^ 294 < m := by
  have hn : 295 ≤ n := by
    by_contra hlt
    have h1 := t16_first_bit_length.1.1 n (by omega)
    have h2 : 656 * 450 ^ 8 * n ^ 24 * 4 ^ 9 ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 9)
    omega
  refine ⟨hn, ?_, ?_⟩
  · have h8 : 295 ^ 8 ≤ n ^ 8 := Nat.pow_le_pow_left hn 8
    have h3 : 4 ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hH 3
    calc 2 ^ 96 < 42000000 * 295 ^ 8 * 4 ^ 3 := by norm_num
      _ ≤ 42000000 * n ^ 8 * H ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h8) h3
  · have h24 : 295 ^ 24 ≤ n ^ 24 := Nat.pow_le_pow_left hn 24
    have h9 : 4 ^ 9 ≤ H ^ 9 := Nat.pow_le_pow_left hH 9
    calc 2 ^ 294 < 656 * 450 ^ 8 * 295 ^ 24 * 4 ^ 9 := by decide +kernel
      _ ≤ 656 * 450 ^ 8 * n ^ 24 * H ^ 9 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h24) h9
      _ < m := hthr

/-- **Where it applies, the three-logarithm bound beats T14's.**  For every instance above the
collapsed threshold, T16's `|Λ| ≥ 2^(-42000000 n⁸ H³)` is at least as strong as the bound
`|Λ|⁷ ≥ 1 / (2^400 X⁶)`, `X = max(3^k d, 2^m e)`, of `inhomogeneous_three_log_two_sided`; at
the first admissible point `(n, H) = (295, 4)` the exponents are about `2^97` against
`2^294.6`. -/
theorem t16_three_log_beats_t14_at_295 {d e k m n H : ℕ} (he : 0 < e)
    (hthr : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 < m) :
    1 / (2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6) ≤
        ((1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3)) ^ 7 ∧
      7 * (42000000 * 295 ^ 8 * 4 ^ 3) < 400 + 6 * (656 * 450 ^ 8 * 295 ^ 24 * 4 ^ 9) := by
  refine ⟨?_, by norm_num⟩
  have h8 : n ^ 8 ≤ n ^ 24 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Nat.pow_le_pow_right hn (by norm_num)
  have h3 : H ^ 3 ≤ H ^ 9 := by
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · simp
    · exact Nat.pow_le_pow_right hH (by norm_num)
  have hE : 42000000 * n ^ 8 * H ^ 3 * 7 ≤ 400 + 6 * m := by
    have h4 : n ^ 8 * H ^ 3 ≤ n ^ 24 * H ^ 9 := Nat.mul_le_mul h8 h3
    have h5 : 656 * 450 ^ 8 * n ^ 24 * H ^ 9 = 656 * 450 ^ 8 * (n ^ 24 * H ^ 9) := by ring
    have h6 : 42000000 * n ^ 8 * H ^ 3 * 7 = 294000000 * (n ^ 8 * H ^ 3) := by ring
    have h7 : 294000000 * (n ^ 8 * H ^ 3) ≤ 656 * 450 ^ 8 * (n ^ 24 * H ^ 9) :=
      Nat.mul_le_mul (by norm_num) h4
    omega
  have hX : (2 : ℝ) ^ m ≤ ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) := by
    have h1 : 2 ^ m ≤ max (3 ^ k * d) (2 ^ m * e) :=
      le_trans (Nat.le_mul_of_pos_right _ he) (le_max_right _ _)
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3 * 7) ≤
      2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6 := by
    calc (2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3 * 7) ≤ 2 ^ (400 + 6 * m) :=
          pow_le_pow_right₀ (by norm_num) hE
      _ = 2 ^ 400 * ((2 : ℝ) ^ m) ^ 6 := by rw [pow_add, ← pow_mul, mul_comm 6 m]
      _ ≤ 2 ^ 400 * ((max (3 ^ k * d) (2 ^ m * e) : ℕ) : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX 6) (by positivity)
  rw [← pow_mul, one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- **The gap to the Collatz floor.**  For every admissible instance (`n ≥ 295`, `H ≥ 4`) and
every floor `2^F` with `F ≤ 2^96`, the three-logarithm lower bound is below `1 / 2^F`, hence
below every cycle gap `m / 2^F` with `m ≥ 1`: it cannot contradict any cycle at any floor that
a computation will reach. -/
theorem t16_three_log_gap_to_floor {n H F m : ℕ} (hn : 295 ≤ n) (hH : 4 ≤ H)
    (hF : F ≤ 2 ^ 96) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) < (m : ℝ) / 2 ^ F := by
  have hE : F < 42000000 * n ^ 8 * H ^ 3 := by
    have h8 : 295 ^ 8 ≤ n ^ 8 := Nat.pow_le_pow_left hn 8
    have h3 : 4 ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hH 3
    calc F ≤ 2 ^ 96 := hF
      _ < 42000000 * 295 ^ 8 * 4 ^ 3 := by norm_num
      _ ≤ 42000000 * n ^ 8 * H ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h8) h3
  have h1 : (1 / 2 : ℝ) ^ (42000000 * n ^ 8 * H ^ 3) < 1 / 2 ^ F := by
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) hE)
  have h2 : (1 : ℝ) / 2 ^ F ≤ (m : ℝ) / 2 ^ F :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  exact lt_of_lt_of_le h1 h2

end Strike3

/-! ## Strike 4: anchoring to the frozen statement -/

section Strike4

/-- **No drift, direction 1.**  The conclusion `x = 1` of every cycle flagship of the audited
modules is a consequence of the frozen `Collatz.Conjecture`: the valleys of a closed circuit
path are positive integers whose `Collatz.iter` orbit is periodic. -/
theorem flagships_follow_from_conjecture (h : Collatz.Conjecture) {x : ℕ} {w : List Circuit}
    (p : CircuitPath x w x) (ne : w ≠ []) : x = 1 := by
  cases w with
  | nil => exact absurd rfl ne
  | cons c cs =>
    have hx : 0 < x := by
      cases p with
      | cons hf _ =>
        obtain ⟨a, hr, -, hxa, -⟩ := hf
        have h2 : 2 ∣ x + 1 := by
          rw [hxa]
          exact Dvd.dvd.mul_right (dvd_pow_self 2 hr.ne') a
        omega
    obtain ⟨t, ht⟩ := h x hx
    exact Collatz.Wave15B.circuitPath_reaches_one_eq_one p ne (by simp [circuitValleys]) ht

/-- **No drift, direction 2.**  The union of the flagship conclusions over all words is exactly
the no-nontrivial-cycle half of the frozen statement: if every closed circuit path sits at
`x = 1`, then every periodic point of `Collatz.iter` reaches `1`. -/
theorem frozen_cycle_reduction
    (h : ∀ (x : ℕ) (w : List Circuit), CircuitPath x w x → w ≠ [] → x = 1)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hret : Collatz.iter p n = n) :
    ∃ i, Collatz.iter i n = 1 := by
  obtain ⟨i, v, c, cs, -, hv, -, -, hpath, -⟩ := periodic_circuit_decomposition hn hp hret
  exact ⟨i, by rw [← hv]; exact h v (c :: cs) hpath (by simp)⟩

/-- The trivial cycle is a closed path on every all-`(1, 1)` word. -/
theorem trivial_word_path {w : List Circuit} (h : ∀ c ∈ w, c = (⟨1, 1⟩ : Circuit)) :
    CircuitPath 1 w 1 := by
  induction w with
  | nil => exact .nil 1
  | cons c cs ih =>
    have hc : c = ⟨1, 1⟩ := h c (by simp)
    subst hc
    exact .cons ⟨1, by decide, by decide, by norm_num, by norm_num, by decide⟩
      (ih (fun c' hc' => h c' (by simp [hc'])))

/-- **Non-vacuity.**  The hypotheses of the multi-perturbation flagships
(`four_perturbation_no_cycle`, `five_perturbation_no_cycle`, the linear `q ≤ 2` theorems) are
satisfied, at `x = 1`, for every choice of block lengths: the theorems are not vacuous and
their conclusion `x = 1` is attained. -/
theorem multi_perturbation_hypothesis_satisfiable (n₁ n₂ n₃ n₄ : ℕ) :
    CircuitPath 1 (ones n₁ ++ [⟨1, 1⟩] ++ ones n₂ ++ [⟨1, 1⟩] ++ ones n₃ ++ [⟨1, 1⟩] ++
      ones n₄ ++ [⟨1, 1⟩]) 1 := by
  apply trivial_word_path
  intro c hc
  simp only [List.mem_append, List.mem_singleton, ones, List.mem_replicate] at hc
  tauto

end Strike4

end Collatz.Wave16D

/-! ## Axiom audit: every public theorem -/

#print axioms Collatz.Wave16D.defectZ_one_one
#print axioms Collatz.Wave16D.defectZ_two_one
#print axioms Collatz.Wave16D.defectZ_one_two
#print axioms Collatz.Wave16D.nontrivCount_append
#print axioms Collatz.Wave16D.posDefectCount_append
#print axioms Collatz.Wave16D.nontrivCount_ones
#print axioms Collatz.Wave16D.posDefectCount_ones
#print axioms Collatz.Wave16D.nontrivCount_segWord_le
#print axioms Collatz.Wave16D.posDefectCount_segWord
#print axioms Collatz.Wave16D.segments_ge_nontrivCount
#print axioms Collatz.Wave16D.segPosCount_eq_posDefectCount
#print axioms Collatz.Wave16D.flat_nontrivCount
#print axioms Collatz.Wave16D.flat_posDefectCount
#print axioms Collatz.Wave16D.flat_strip_twoOne_linear
#print axioms Collatz.Wave16D.flat_strip_oneOne_linear
#print axioms Collatz.Wave16D.fixed_r_blind_to_flat_corridor
#print axioms Collatz.Wave16D.fixed_q_blind_to_flat_corridor
#print axioms Collatz.Wave16D.fixed_r_q_blind_corridor_family
#print axioms Collatz.Wave16D.all_twoOne_segments
#print axioms Collatz.Wave16D.alternating_word_segments
#print axioms Collatz.Wave16D.separated_pos_defect_barrier
#print axioms Collatz.Wave16D.separated_pos_defect_contracts_two
#print axioms Collatz.Wave16D.linear_r_caps_exact
#print axioms Collatz.Wave16D.segmented_word_cycle_at_cutDen
#print axioms Collatz.Wave16D.alternating_four_cycle_3n_plus_199
#print axioms Collatz.Wave16D.alternating_six_cycle_3n_plus_5063
#print axioms Collatz.Wave16D.four_cycle_3n_plus_29
#print axioms Collatz.Wave16D.five_cycle_3n_plus_5
#print axioms Collatz.Wave16D.open_class_six_cycle_3n_plus_47
#print axioms Collatz.Wave16D.one_positive_four_cycle_3n_plus_439
#print axioms Collatz.Wave16D.sbPair_snoc_false
#print axioms Collatz.Wave16D.sbPair_snoc_true
#print axioms Collatz.Wave16D.standardPair_exists_path
#print axioms Collatz.Wave16D.sbPair_odds
#print axioms Collatz.Wave16D.sbPair_steps
#print axioms Collatz.Wave16D.sbMult_pos
#print axioms Collatz.Wave16D.sbMult_injective
#print axioms Collatz.Wave16D.christoffel_unique_of_signature
#print axioms Collatz.Wave16D.standardFlatPair_standardPair
#print axioms Collatz.Wave16D.christoffel_flat_unique
#print axioms Collatz.Wave16D.christoffel_orbit_card_le
#print axioms Collatz.Wave16D.flatWordOf_flat
#print axioms Collatz.Wave16D.flatWordOf_injective
#print axioms Collatz.Wave16D.flatWordOf_odds
#print axioms Collatz.Wave16D.flatWordOf_steps
#print axioms Collatz.Wave16D.flat_words_with_signature
#print axioms Collatz.Wave16D.two_pow_min_le_choose
#print axioms Collatz.Wave16D.christoffel_exponentially_sparse
#print axioms Collatz.Wave16D.wordPow_add
#print axioms Collatz.Wave16D.cocycleDet_wordPow_right
#print axioms Collatz.Wave16D.insert_block_mod_invariant
#print axioms Collatz.Wave16D.neutral_power_block
#print axioms Collatz.Wave16D.neutral_block_exists
#print axioms Collatz.Wave16D.common_factor_pumping
#print axioms Collatz.Wave16D.one_swap_pumped_family
#print axioms Collatz.Wave16D.one_swap_common_factor_family_seven
#print axioms Collatz.Wave16D.one_swap_common_factor_family_thirteen
#print axioms Collatz.Wave16D.one_swap_common_factor_family_five
#print axioms Collatz.Wave16D.one_swap_sunit_three_term
#print axioms Collatz.Wave16D.overlap_game_orbit
#print axioms Collatz.Wave16D.small_gap_witness_from_87
#print axioms Collatz.Wave16D.overlap_ceiling_below_116
#print axioms Collatz.Wave16D.every_circuit_game_orbit
#print axioms Collatz.Wave16D.three_circuit_ceiling_below_116
#print axioms Collatz.Wave16D.overlap_shape_wall_116
#print axioms Collatz.Wave16D.every_circuit_shape_wall_116
#print axioms Collatz.Wave16D.t16_chain_shape_base_for_116
#print axioms Collatz.Wave16D.t16_floor_71_dominated_by_14A
#print axioms Collatz.Wave16D.t16_three_log_bit_loss_wall
#print axioms Collatz.Wave16D.t16_three_log_beats_t14_at_295
#print axioms Collatz.Wave16D.t16_three_log_gap_to_floor
#print axioms Collatz.Wave16D.flagships_follow_from_conjecture
#print axioms Collatz.Wave16D.frozen_cycle_reduction
#print axioms Collatz.Wave16D.trivial_word_path
#print axioms Collatz.Wave16D.multi_perturbation_hypothesis_satisfiable
