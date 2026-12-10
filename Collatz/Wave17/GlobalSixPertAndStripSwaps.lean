/-
Wave 17C: Global `d = 1` Coupling via Raney's Lemma + Global Cycle Balance (`2^S > 3^K`)
Closing ALL `2^r` Sign Classes for Every `1 ≤ r ≤ 15` (Including ALL `64/64` of `r = 6`
and All Arbitrary-Position `q ≤ 8` Caps), Exact `d = 1` Failure Certificates on Wave 16D
Countermodels, and Size-Based Closure & Exact `q`-Pinning of Strip 1-Swap Christoffel Neighbours.

Directly executes Wave 16D's Top Priorities #1 and #2 while satisfying all quantitative
acceptance tests of Wave 16D.

Builds directly on `Collatz.Wave17.ThreeCircuitWindowAndSixPert` and
`Collatz.Wave16.Wave16RedTeam` (zero monolithic `import Mathlib`).

Architecture:
* Section 1 (Pillar 1a — Raney Cyclic Prefix-Sum Lemma & Shifted-Block Global Balance):
  - `raney_cyclic_min_prefix`, `raney_rotated_suffix_sum_le`,
  - `shifted_blocks_defectZ_lt`, `posBlock_shifted_defect_lt`, `segWord_nonpos_cut_posFactor`.
* Section 2 (Pillar 1b — Universal Global-Balance `K`-Bound, Complete `r ≤ 15` Closure,
  Complete `r = 6` `64/64` Closure, Arbitrary-Position `q ≤ 8` Caps & `d = 1` Failure Audit):
  - `raney_multi_perturbation_K_bound`, `raney_multi_perturbation_no_cycle`,
  - `raney_all_sign_classes_no_cycle_le_15` (ALL `2^r` sign classes for EVERY `1 ≤ r ≤ 15`!),
  - `six_perturbation_no_cycle` (ALL `64/64` sign classes of `r = 6`, 100% unconditional!),
  - `single_pos_defect_no_cycle_le_1326`, `two_pos_defect_no_cycle_le_815`,
    `three_pos_defect_no_cycle_le_519`, `four_pos_defect_no_cycle_le_318`,
    `five_pos_defect_no_cycle_le_203`, `six_pos_defect_no_cycle_le_130`,
    `seven_pos_defect_no_cycle_le_84`, `eight_pos_defect_no_cycle_le_54`,
  - `countermodel_3n_plus_5063_d1_entry_points`, `countermodel_3n_plus_47_d1_entry_points`.
* Section 3 (Pillar 2 — Exact `(X, Y)` Invariants, Size-Based Closure of Strip 1-Swap &
  `k`-Swap Flat Words, Exact `q`-Pinning & All-`K` `StripFlat` Obstruction):
  - `standardFlatPair_unimodular`, `standardFlatPair_det_u_exact`, `standardFlatPair_det_v_exact`,
  - `one_swap_exact_u_v_identities`,
  - `flat_word_not_dvd_defectZ_le_79334`, `flat_word_not_dvd_defectZ_of_barina`,
  - `strip_one_swap_no_cycle_le_79334`, `strip_one_swap_no_cycle_of_barina`,
  - `one_swap_cycle_q_pinning`,
  - `strip_flat_one_swap_neg_Dv_size_bound`, `strip_flat_one_swap_unbalanced_v_no_cycle`.
-/

import Collatz.Wave17.ThreeCircuitWindowAndSixPert
import Collatz.Wave16.Wave16RedTeam

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave17.GlobalSixPertAndStripSwaps

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave11.ArchimedeanSignAndPadicBaker Collatz.Wave12.RedTeam
open Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Theory.PrimeCancellationPadeAndPairWall
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord StripSig StripFlat countOneOne countTwoOne flatDefectWeight
  flat_defect_pos_sum cutDenZ cutDenZ_append strip_flat_defect_band RawFloor
  flat_word_no_cycle_unconditional_le_79334 flat_word_no_cycle_of_barina)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16.AlternatingFourPertAndFloorTable
open Collatz.Wave16D (segPosCount)
open Collatz.Wave17.ThreeCircuitWindowAndSixPert

/-! ## Section 1: Pillar 1a — Raney Cyclic Prefix-Sum Lemma & Shifted-Block Global Balance -/

section RaneyAndBlocks

/-- Sharp rational bounds on `lg 3` and `lg (3 / 2)` from `2^84 < 3^53` and `3^41 < 2^65`. -/
private theorem lg_three_gt_84_53 : (84 / 53 : ℝ) < lg 3 := by
  have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
  have h1 := lg_lt_lg (by positivity) hpow
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  norm_num at h1; linarith

private theorem lg_three_halves_lt_24_41 : lg (3 / 2 : ℝ) < 24 / 41 := by
  have hpow : (3 / 2 : ℝ) ^ 41 < (2 : ℝ) ^ 24 := by norm_num
  have h1 := lg_lt_lg (by positivity) hpow
  rw [lg_pow, lg_pow, lg_two, mul_one] at h1
  norm_num at h1; linarith

private theorem lg_one_half : lg (1 / 2 : ℝ) = -1 := by
  have h := lg_mul (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  norm_num [lg_one, lg_two] at h; linarith

private theorem lg_two_pow_c (n : ℕ) : lg ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [lg_pow, lg_two, mul_one]

private theorem lg_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lg (a / b) = lg a - lg b := by
  have h := lg_mul (a := a / b) (b := b) (div_pos ha hb) hb
  rw [div_mul_cancel₀ _ hb.ne'] at h
  linarith

private theorem lt_of_two_pow_lt_c {k : ℕ} {X : ℝ} (h : (2 : ℝ) ^ k < X) : (k : ℝ) < lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rwa [lg_two_pow_c] at h1

private theorem lt_of_three_pow_lt_84_53 {n : ℕ} {X : ℝ} (h : (3 : ℝ) ^ n < X) :
    (n : ℝ) < (53 / 84 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [lg_pow] at h1
  have hmul : (n : ℝ) * (84 / 53 : ℝ) ≤ (n : ℝ) * lg 3 :=
    mul_le_mul_of_nonneg_left lg_three_gt_84_53.le (Nat.cast_nonneg n)
  linarith

private theorem lt_of_four_pow_lt_c {n : ℕ} {X : ℝ} (h : (4 : ℝ) ^ n < X) :
    (n : ℝ) < (1 / 2 : ℝ) * lg X := by
  have h1 := lg_lt_lg (by positivity) h
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, lg_two_pow_c] at h1
  push_cast at h1; linarith

private theorem two_rpow_lg {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (lg x) = x := by
  unfold lg
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_div_cancel₀ _ h2.ne', Real.exp_log hx]

private theorem two_rpow_mono {a b : ℝ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hab

private theorem lg_two_rpow (a : ℝ) : lg ((2 : ℝ) ^ a) = a := by
  unfold lg
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  field_simp [h2.ne']

/-- Helper: every nonempty list `ys : List ℝ` admits a proper prefix `p` (`ys = p ++ s`, `s ≠ []`)
of minimum sum among all proper prefixes of `ys`. -/
private theorem exists_min_proper_prefix :
    ∀ ys : List ℝ, ys ≠ [] →
      ∃ p s : List ℝ, ys = p ++ s ∧ s ≠ [] ∧
        ∀ p' s' : List ℝ, ys = p' ++ s' → s' ≠ [] → p.sum ≤ p'.sum := by
  intro ys
  induction ys with
  | nil => intro h; exact absurd rfl h
  | cons y rest ih =>
    intro _
    cases rest with
    | nil =>
      refine ⟨[], [y], rfl, by simp, ?_⟩
      intro p' s' heq hs'
      cases p' with
      | nil => simp
      | cons a p'' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨-, hnil⟩
        have hsnil : s' = [] := (List.append_eq_nil_iff.mp hnil.symm).2
        exact absurd hsnil hs'
    | cons y2 rest2 =>
      obtain ⟨p1, s1, heq1, hs1, hmin1⟩ := ih (by simp)
      rcases le_total 0 (y + p1.sum) with h0 | h1
      · refine ⟨[], y :: y2 :: rest2, rfl, by simp, ?_⟩
        intro p' s' heq hs'
        cases p' with
        | nil => simp
        | cons a p'' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          have hp1 := hmin1 p'' s' htail hs'
          simp only [List.sum_nil, List.sum_cons]
          linarith
      · refine ⟨y :: p1, s1, by simp [heq1], hs1, ?_⟩
        intro p' s' heq hs'
        cases p' with
        | nil =>
          simp only [List.sum_cons, List.sum_nil]
          exact h1
        | cons a p'' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          have hp1 := hmin1 p'' s' htail hs'
          simp only [List.sum_cons]
          linarith

/-- **Raney Cyclic Prefix-Sum Lemma:**
Every nonempty real list `ys` with `ys.sum ≤ 0` has a cyclic rotation `s ++ p` (`ys = p ++ s`,
`s ≠ []`) such that EVERY suffix of `s ++ p` has sum `≤ 0`. -/
theorem raney_cyclic_min_prefix {ys : List ℝ} (hne : ys ≠ []) (hsum : ys.sum ≤ 0) :
    ∃ p s : List ℝ, ys = p ++ s ∧ s ≠ [] ∧
      ∀ u t : List ℝ, s ++ p = u ++ t → t.sum ≤ 0 := by
  obtain ⟨p, s, heq, hs, hmin⟩ := exists_min_proper_prefix ys hne
  refine ⟨p, s, heq, hs, ?_⟩
  have hsum_sp : (s ++ p).sum ≤ 0 := by
    rw [List.sum_append, add_comm, ← List.sum_append, ← heq]; exact hsum
  intro u t hut
  rcases List.append_eq_append_iff.mp hut with ⟨p1, hu_eq, hp_eq⟩ | ⟨s2, hs_eq, ht_eq⟩
  · have hpp1 : p.sum ≤ p1.sum :=
      hmin p1 (t ++ s) (by rw [heq, hp_eq, List.append_assoc]) (by simp [hs])
    rw [hp_eq, List.sum_append] at hpp1
    linarith
  · cases s2 with
    | nil =>
      have hp0 : p.sum ≤ 0 := by
        simpa using hmin [] ys (by simp) hne
      simpa [ht_eq] using hp0
    | cons a s2' =>
      have hpu : p.sum ≤ (p ++ u).sum :=
        hmin (p ++ u) (a :: s2') (by rw [heq, hs_eq, List.append_assoc]) (by simp)
      rw [List.sum_append] at hpu
      have htsum : u.sum + t.sum = (s ++ p).sum := by rw [← List.sum_append, ← hut]
      linarith

private theorem sum_le_sum_max_zero : ∀ xs : List ℝ, xs.sum ≤ (xs.map (fun z => max 0 z)).sum
  | [] => by simp
  | x :: xs => by
    simp only [List.sum_cons, List.map_cons]
    have h1 : x ≤ max 0 x := le_max_right 0 x
    have h2 := sum_le_sum_max_zero xs
    linarith

/-- **Rotated Raney Suffix Bound:**
If every suffix of `ys' = pref ++ suf` has sum `≤ 0`, then EVERY suffix `t` of the cyclic rotation
`suf ++ pref` satisfies `t.sum ≤ (pref.map (max 0)).sum`. -/
theorem raney_rotated_suffix_sum_le {pref suf : List ℝ}
    (hran : ∀ u t : List ℝ, pref ++ suf = u ++ t → t.sum ≤ 0)
    {u t : List ℝ} (hut : suf ++ pref = u ++ t) :
    t.sum ≤ (pref.map (fun z => max 0 z)).sum := by
  rcases List.append_eq_append_iff.mp hut with ⟨p1, _, hp_eq⟩ | ⟨s2, hs_eq, ht_eq⟩
  · have ht := sum_le_sum_max_zero t
    have hp1_nn : 0 ≤ (p1.map (fun z => max 0 z)).sum := by
      apply List.sum_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨z, _, rfl⟩
      exact le_max_left 0 z
    rw [hp_eq, List.map_append, List.sum_append]
    linarith
  · have hs2 : s2.sum ≤ 0 := hran (pref ++ u) s2 (by rw [hs_eq, List.append_assoc])
    have hp := sum_le_sum_max_zero pref
    rw [ht_eq, List.sum_append]
    linarith

/-- A positive-defect segment followed by a (possibly empty) run of non-positive-defect segments. -/
structure PosBlock where
  triv : ℕ
  pos : Circuit
  negTail : List (ℕ × Circuit)

/-- Expand a `PosBlock` back to its list of `(n, c)` segments. -/
def PosBlock.toSegs (b : PosBlock) : List (ℕ × Circuit) :=
  (b.triv, b.pos) :: b.negTail

/-- Expand a list of `PosBlock`s to its flat list of segments. -/
def blocksToSegs (bs : List PosBlock) : List (ℕ × Circuit) :=
  bs.flatMap PosBlock.toSegs

/-- Validity predicate for a positive-block decomposition: head is positive-defect, tail is non-positive. -/
def BlocksValid (bs : List PosBlock) : Prop :=
  ∀ b ∈ bs, 0 < defectZ [b.pos] ∧ ∀ s ∈ b.negTail, defectZ [s.2] ≤ 0

private theorem blocksToSegs_nil : blocksToSegs [] = [] := rfl

private theorem blocksToSegs_cons (b : PosBlock) (bs : List PosBlock) :
    blocksToSegs (b :: bs) = b.toSegs ++ blocksToSegs bs := rfl

private theorem blocksToSegs_append (a b : List PosBlock) :
    blocksToSegs (a ++ b) = blocksToSegs a ++ blocksToSegs b := by
  simp [blocksToSegs, List.flatMap_append]

private theorem blocksToSegs_posCount {bs : List PosBlock} (hv : BlocksValid bs) :
    segPosCount (blocksToSegs bs) = bs.length := by
  induction bs with
  | nil => simp [blocksToSegs, segPosCount]
  | cons b rest ih =>
    have hb := hv b (by simp)
    have hrest := ih (fun x hx => hv x (by simp [hx]))
    have hneg0 : segPosCount b.negTail = 0 := by
      unfold segPosCount
      rw [List.countP_eq_zero]
      intro s hs
      have hle := hb.2 s hs
      simp only [decide_eq_true_eq, not_lt]
      exact hle
    rw [blocksToSegs_cons]
    unfold segPosCount at hneg0 ⊢
    unfold PosBlock.toSegs
    rw [List.countP_append, List.countP_cons, hneg0]
    dsimp only
    simp only [hb.1, decide_true, ↓reduceIte, List.length_cons]
    have hrest' : (blocksToSegs rest).countP (fun q => decide (0 < defectZ [q.2])) = rest.length := hrest
    omega

/-- Clean rotation: split at the first positive segment. -/
private theorem exists_first_pos_split :
    ∀ segs : List (ℕ × Circuit), 0 < segPosCount segs →
      ∃ A : List (ℕ × Circuit), ∃ n c rest,
        segs = A ++ ((n, c) :: rest) ∧ 0 < defectZ [c] := by
  intro segs
  induction segs with
  | nil => intro h; simp [segPosCount] at h
  | cons q rest ih =>
    intro hpos
    rcases q with ⟨n, c⟩
    by_cases hc : 0 < defectZ [c]
    · exact ⟨[], n, c, rest, rfl, hc⟩
    · have hrest : 0 < segPosCount rest := by
        unfold segPosCount at hpos ⊢
        rw [List.countP_cons] at hpos
        simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hpos
        exact hpos
      obtain ⟨A, n', c', rest', heq, hc'⟩ := ih hrest
      exact ⟨(n, c) :: A, n', c', rest', by simp [heq], hc'⟩

/-- Split a list into its maximal non-positive prefix and the remaining tail (either `[]` or starting with `0 < defectZ`). -/
private theorem split_nonpos_prefix :
    ∀ segs : List (ℕ × Circuit),
      ∃ N rest : List (ℕ × Circuit), segs = N ++ rest ∧
        (∀ s ∈ N, defectZ [s.2] ≤ 0) ∧
        (rest = [] ∨ ∃ n c tail, rest = (n, c) :: tail ∧ 0 < defectZ [c]) := by
  intro segs
  induction segs with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    by_cases hc : 0 < defectZ [c]
    · exact ⟨[], (n, c) :: rest, rfl, by simp, Or.inr ⟨n, c, rest, rfl, hc⟩⟩
    · obtain ⟨N, rest', heq, hN, htail⟩ := ih
      refine ⟨(n, c) :: N, rest', by simp [heq], ?_, htail⟩
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact not_lt.mp hc
      · exact hN s hs

/-- Partition any segment list starting with a positive-defect segment into valid `PosBlock`s. -/
private theorem partition_into_posBlocks :
    ∀ k : ℕ, ∀ n c rest, rest.length ≤ k → 0 < defectZ [c] →
      ∃ bs : List PosBlock, bs ≠ [] ∧ BlocksValid bs ∧
        blocksToSegs bs = (n, c) :: rest := by
  intro k
  induction k with
  | zero =>
    intro n c rest hlen hc
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[⟨n, c, []⟩], by simp,
      fun b hb => by simp at hb; subst hb; exact ⟨hc, by simp⟩,
      by simp [blocksToSegs, PosBlock.toSegs]⟩
  | succ k ih =>
    intro n c rest hlen hc
    obtain ⟨N, rest', hsplit, hN, htail⟩ := split_nonpos_prefix rest
    rcases htail with rfl | ⟨n', c', tail', rfl, hc'⟩
    · refine ⟨[⟨n, c, N⟩], by simp,
        fun b hb => by simp at hb; subst hb; exact ⟨hc, hN⟩, ?_⟩
      simp [blocksToSegs, PosBlock.toSegs, hsplit]
    · have hlt : tail'.length ≤ k := by
        have hlen' : rest.length = N.length + (tail'.length + 1) := by
          rw [hsplit, List.length_append, List.length_cons]
        omega
      obtain ⟨bs, _, hbv, hbs_eq⟩ := ih n' c' tail' hlt hc'
      refine ⟨⟨n, c, N⟩ :: bs, by simp, ?_, ?_⟩
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ⟨hc, hN⟩
        · exact hbv b hb
      · rw [blocksToSegs_cons, hbs_eq]
        simp [PosBlock.toSegs, hsplit]

/-- Given a nonempty list of `PosBlock`s `bs`, construct the parallel list of shifted block words
`G_i = [b_i.pos] ++ segWord b_i.negTail ++ ones b_{i+1}.triv` (cyclically wrapping to `b_0.triv`). -/
def shiftedWordsAux (firstTriv : ℕ) : List PosBlock → List (List Circuit)
  | [] => []
  | [b] => [[b.pos] ++ segWord b.negTail ++ ones firstTriv]
  | b₁ :: b₂ :: rest =>
    ([b₁.pos] ++ segWord b₁.negTail ++ ones b₂.triv) :: shiftedWordsAux firstTriv (b₂ :: rest)

/-- The cyclic list of shifted block words for a nonempty list of positive blocks. -/
def shiftedWords : List PosBlock → List (List Circuit)
  | [] => []
  | b :: rest => shiftedWordsAux b.triv (b :: rest)

private theorem shiftedWordsAux_length (t : ℕ) (bs : List PosBlock) :
    (shiftedWordsAux t bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases rest with
    | nil => rfl
    | cons b2 rest2 => simp only [shiftedWordsAux, List.length_cons] at ih ⊢; omega

private theorem shiftedWords_length (bs : List PosBlock) :
    (shiftedWords bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b rest => exact shiftedWordsAux_length b.triv (b :: rest)

private theorem shiftedWordsAux_flatten (t : ℕ) (b : PosBlock) (rest : List PosBlock) :
    (shiftedWordsAux t (b :: rest)).flatten =
      [b.pos] ++ segWord b.negTail ++ segWord (blocksToSegs rest) ++ ones t := by
  induction rest generalizing b with
  | nil =>
    simp [shiftedWordsAux, blocksToSegs, segWord_nil]
  | cons b2 rest2 ih =>
    simp only [shiftedWordsAux, List.flatten_cons, ih b2, blocksToSegs_cons, PosBlock.toSegs,
      segWord_append, segWord_cons, List.append_assoc]
    rfl

/-- Key identity: `ones b₀.triv ++ (shiftedWords (b₀ :: rest)).flatten` equals
`segWord (blocksToSegs (b₀ :: rest)) ++ ones b₀.triv`, so
`3^{b₀.triv} * defectZ suf = defectZ (shiftedWords (b₀ :: rest)).flatten`! -/
private theorem shiftedWords_flatten_eq (b₀ : PosBlock) (rest : List PosBlock) :
    (shiftedWords (b₀ :: rest)).flatten =
      ([b₀.pos] ++ segWord b₀.negTail ++ segWord (blocksToSegs rest)) ++ ones b₀.triv :=
  shiftedWordsAux_flatten b₀.triv b₀ rest

private theorem shiftedWordsAux_append (t : ℕ) (a : List PosBlock) (b : PosBlock) (rest : List PosBlock) :
    shiftedWordsAux t (a ++ (b :: rest)) =
      shiftedWordsAux b.triv a ++ shiftedWordsAux t (b :: rest) := by
  induction a with
  | nil => simp [shiftedWordsAux]
  | cons a1 a_rest ih =>
    cases a_rest with
    | nil =>
      simp only [List.singleton_append, shiftedWordsAux, List.singleton_append]
    | cons a2 a_rest2 =>
      simp only [List.cons_append, shiftedWordsAux] at ih ⊢
      rw [ih]

/-- Rotating a list of positive blocks `a ++ b` to `b ++ a` performs the EXACT same rotation
on `shiftedWords`! -/
private theorem shiftedWords_rotate (a b : List PosBlock) (ha : a ≠ []) (hb : b ≠ []) :
    ∃ G1 G2 : List (List Circuit),
      G1.length = a.length ∧ G2.length = b.length ∧
      shiftedWords (a ++ b) = G1 ++ G2 ∧
      shiftedWords (b ++ a) = G2 ++ G1 := by
  cases a with
  | nil => exact absurd rfl ha
  | cons a0 a_rest =>
    cases b with
    | nil => exact absurd rfl hb
    | cons b0 b_rest =>
      refine ⟨shiftedWordsAux b0.triv (a0 :: a_rest), shiftedWordsAux a0.triv (b0 :: b_rest),
        shiftedWordsAux_length _ _, shiftedWordsAux_length _ _, ?_, ?_⟩
      · change shiftedWordsAux a0.triv ((a0 :: a_rest) ++ (b0 :: b_rest)) = _
        exact shiftedWordsAux_append a0.triv (a0 :: a_rest) b0 b_rest
      · change shiftedWordsAux b0.triv ((b0 :: b_rest) ++ (a0 :: a_rest)) = _
        exact shiftedWordsAux_append b0.triv (b0 :: b_rest) a0 a_rest

/-- Helper: `circuitOdds` and `circuitSteps` of `Gs.flatten`. -/
private theorem odds_flatten : ∀ Gs : List (List Circuit),
    circuitOdds Gs.flatten = (Gs.map circuitOdds).sum
  | [] => by simp [circuitOdds]
  | G :: rest => by simp [List.flatten_cons, odds_append, odds_flatten rest]

private theorem steps_flatten : ∀ Gs : List (List Circuit),
    circuitSteps Gs.flatten = (Gs.map circuitSteps).sum
  | [] => by simp [circuitSteps]
  | G :: rest => by simp [List.flatten_cons, steps_append, steps_flatten rest]

/-- **Shifted-Block Global-Balance Defect Bound:**
If every block `G ∈ Gs` obeys `defectZ G < 2 * 3^{K(G)}` and every nonempty suffix `T` of `Gs`
obeys `3^{K(T.flatten)} ≤ 2^{S(T.flatten)} * M`, then
`(defectZ Gs.flatten : ℝ) < 2 * Gs.length * 2^{S(Gs.flatten)} * M`. -/
theorem shifted_blocks_defectZ_lt {Gs : List (List Circuit)} (hne : Gs ≠ [])
    {M : ℝ} (_hM : 0 ≤ M)
    (hblk : ∀ G ∈ Gs, (defectZ G : ℝ) < 2 * (3 : ℝ) ^ circuitOdds G)
    (hsuf : ∀ U T : List (List Circuit), Gs = U ++ T → T ≠ [] →
      (3 : ℝ) ^ circuitOdds T.flatten ≤ (2 : ℝ) ^ circuitSteps T.flatten * M) :
    (defectZ Gs.flatten : ℝ) <
      2 * (Gs.length : ℝ) * (2 : ℝ) ^ circuitSteps Gs.flatten * M := by
  induction Gs with
  | nil => exact absurd rfl hne
  | cons G rest ih =>
    have hG := hblk G (by simp)
    have hself := hsuf [] (G :: rest) rfl (by simp)
    rw [List.flatten_cons] at hself ⊢
    have hdef : (defectZ (G ++ rest.flatten) : ℝ) =
        (3 : ℝ) ^ circuitOdds rest.flatten * (defectZ G : ℝ) +
          (2 : ℝ) ^ circuitSteps G * (defectZ rest.flatten : ℝ) := by
      exact_mod_cast defectZ_append G rest.flatten
    have hterm1 : (3 : ℝ) ^ circuitOdds rest.flatten * (defectZ G : ℝ) <
        2 * (2 : ℝ) ^ circuitSteps (G ++ rest.flatten) * M := by
      calc (3 : ℝ) ^ circuitOdds rest.flatten * (defectZ G : ℝ)
          < (3 : ℝ) ^ circuitOdds rest.flatten * (2 * (3 : ℝ) ^ circuitOdds G) :=
            mul_lt_mul_of_pos_left hG (by positivity)
        _ = 2 * (3 : ℝ) ^ circuitOdds (G ++ rest.flatten) := by
            rw [odds_append, pow_add]; ring
        _ ≤ 2 * ((2 : ℝ) ^ circuitSteps (G ++ rest.flatten) * M) :=
            mul_le_mul_of_nonneg_left hself (by norm_num)
        _ = 2 * (2 : ℝ) ^ circuitSteps (G ++ rest.flatten) * M := by ring
    cases rest with
    | nil =>
      simp only [List.flatten_nil, defectZ_nil, Int.cast_zero, mul_zero, add_zero,
        List.length_singleton, Nat.cast_one, mul_one] at hdef hterm1 ⊢
      linarith
    | cons G2 rest2 =>
      have hih := ih (by simp)
        (fun X hX => hblk X (by simp [hX]))
        (fun U T hUT hTne => hsuf (G :: U) T (by simp [hUT]) hTne)
      have hterm2 : (2 : ℝ) ^ circuitSteps G * (defectZ (G2 :: rest2).flatten : ℝ) <
          2 * ((G2 :: rest2).length : ℝ) * (2 : ℝ) ^ circuitSteps (G ++ (G2 :: rest2).flatten) * M := by
        calc (2 : ℝ) ^ circuitSteps G * (defectZ (G2 :: rest2).flatten : ℝ)
            < (2 : ℝ) ^ circuitSteps G *
                (2 * ((G2 :: rest2).length : ℝ) * (2 : ℝ) ^ circuitSteps (G2 :: rest2).flatten * M) :=
              mul_lt_mul_of_pos_left hih (by positivity)
          _ = 2 * ((G2 :: rest2).length : ℝ) * (2 : ℝ) ^ circuitSteps (G ++ (G2 :: rest2).flatten) * M := by
              rw [steps_append, pow_add]; ring
      rw [hdef, List.length_cons]
      push_cast
      linarith

/-- **Single Shifted-Block Defect & Ratio Bounds:**
For any shifted block `G = [c] ++ segWord N ++ ones m` with `0 < defectZ [c]`, `1 ≤ c.fall`,
and `N` all non-positive:
1. `(defectZ G : ℝ) < 2 * 3^{K(G)}`;
2. `(3 : ℝ)^{K(G)} ≤ (2 : ℝ)^{S(G)} * ((1 / 2) * (3 / 2)^{c.rise})`. -/
theorem posBlock_shifted_defect_lt {c : Circuit} {N : List (ℕ × Circuit)} {m : ℕ}
    (hc : 0 < defectZ [c]) (hl : 1 ≤ c.fall) (hN : ∀ s ∈ N, defectZ [s.2] ≤ 0) :
    let G := [c] ++ segWord N ++ ones m
    (defectZ G : ℝ) < 2 * (3 : ℝ) ^ circuitOdds G ∧
      (3 : ℝ) ^ circuitOdds G ≤
        (2 : ℝ) ^ circuitSteps G * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) := by
  intro G
  have hc_lt : (defectZ [c] : ℝ) < 2 * (3 : ℝ) ^ c.rise := by
    exact_mod_cast (defectZ_pos_bounds hc).1
  have hN_np : (defectZ (segWord N) : ℝ) ≤ 0 := by
    exact_mod_cast defectZ_segWord_nonpos N hN
  have hN_32 : (3 : ℝ) ^ circuitOdds (segWord N) ≤ (2 : ℝ) ^ circuitSteps (segWord N) := by
    exact_mod_cast neg_segs_three_le_two hN
  have hm_34 : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m) := by
    have : 3 ^ m ≤ 2 ^ (2 * m) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 4) m
    exact_mod_cast this
  constructor
  · have hdef : (defectZ G : ℝ) =
        (3 : ℝ) ^ m * ((3 : ℝ) ^ circuitOdds (segWord N) * (defectZ [c] : ℝ) +
          (2 : ℝ) ^ circuitSteps [c] * (defectZ (segWord N) : ℝ)) := by
      have h1 := defectZ_append_ones m ([c] ++ segWord N)
      have h2 := defectZ_append [c] (segWord N)
      rw [h2] at h1
      exact_mod_cast h1
    have hdrop : (2 : ℝ) ^ circuitSteps [c] * (defectZ (segWord N) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hN_np
    have hK : circuitOdds G = c.rise + circuitOdds (segWord N) + m := by
      dsimp only [G]
      rw [odds_append, odds_append, odds_ones, show circuitOdds [c] = c.rise by simp [circuitOdds]]
    rw [hdef, hK, pow_add, pow_add]
    have hstep : (3 : ℝ) ^ circuitOdds (segWord N) * (defectZ [c] : ℝ) +
        (2 : ℝ) ^ circuitSteps [c] * (defectZ (segWord N) : ℝ) <
        (3 : ℝ) ^ circuitOdds (segWord N) * (2 * (3 : ℝ) ^ c.rise) := by
      have hm := mul_lt_mul_of_pos_left hc_lt (by positivity : (0 : ℝ) < (3 : ℝ) ^ circuitOdds (segWord N))
      linarith
    have hmul := mul_lt_mul_of_pos_left hstep (by positivity : (0 : ℝ) < (3 : ℝ) ^ m)
    linarith
  · have hK : circuitOdds G = c.rise + circuitOdds (segWord N) + m := by
      dsimp only [G]
      rw [odds_append, odds_append, odds_ones, show circuitOdds [c] = c.rise by simp [circuitOdds]]
    have hS : circuitSteps G = (c.rise + c.fall) + circuitSteps (segWord N) + 2 * m := by
      dsimp only [G]
      rw [steps_append, steps_append, steps_ones,
        show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps]]
    have hc_ratio : (3 : ℝ) ^ c.rise ≤
        (2 : ℝ) ^ (c.rise + c.fall) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) := by
      have h2l : (2 : ℝ) * (2 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) := by
        have hnat : 2 ^ (c.rise + 1) ≤ 2 ^ (c.rise + c.fall) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        rw [pow_succ] at hnat
        have hr : (2 : ℝ) ^ c.rise * 2 ≤ (2 : ℝ) ^ (c.rise + c.fall) := by exact_mod_cast hnat
        linarith
      calc (3 : ℝ) ^ c.rise
          = (2 * (2 : ℝ) ^ c.rise) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) := by
              rw [div_pow]; field_simp
        _ ≤ (2 : ℝ) ^ (c.rise + c.fall) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) :=
            mul_le_mul_of_nonneg_right h2l (by positivity)
    rw [hK, hS, pow_add, pow_add, pow_add, pow_add]
    calc (3 : ℝ) ^ c.rise * (3 : ℝ) ^ circuitOdds (segWord N) * (3 : ℝ) ^ m
        ≤ ((2 : ℝ) ^ (c.rise + c.fall) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise)) *
            (2 : ℝ) ^ circuitSteps (segWord N) * (2 : ℝ) ^ (2 * m) := by
          gcongr
      _ = (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord N) * (2 : ℝ) ^ (2 * m) *
            ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) := by ring

/-- Positive-defect multiplicative factor keeping the `/ 2` from `1 ≤ c.fall`. -/
noncomputable def segPosFactor : List (ℕ × Circuit) → ℝ
  | [] => 1
  | (_, c) :: rest =>
    (if 0 < defectZ [c] then (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise else 1) * segPosFactor rest

private theorem pos_rise_ge_two {c : Circuit} (hc : 0 < defectZ [c]) (hl : 1 ≤ c.fall) :
    2 ≤ c.rise := by
  rcases c with ⟨k, l⟩
  simp only at hl ⊢
  rw [defectZ_singleton] at hc
  by_contra hlt
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · simp at hc
    have : (1 : ℤ) ≤ 2 ^ l := by exact_mod_cast Nat.one_le_two_pow
    linarith
  · have h2l : (4 : ℤ) ≤ 2 ^ (1 + l) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ 1 + l)
    norm_num at hc
    linarith

private theorem pos_factor_ge_one {c : Circuit} (hc : 0 < defectZ [c]) (hl : 1 ≤ c.fall) :
    (1 : ℝ) ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise := by
  have hk2 := pos_rise_ge_two hc hl
  have hpow : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ c.rise := pow_le_pow_right₀ (by norm_num) hk2
  linarith [show (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 = 9 / 8 by norm_num]

private theorem segPosFactor_ge_one {segs : List (ℕ × Circuit)}
    (hv : ∀ q ∈ segs, 1 ≤ q.2.fall) : 1 ≤ segPosFactor segs := by
  induction segs with
  | nil => simp [segPosFactor]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hrest := ih (fun r hr => hv r (by simp [hr]))
    simp only [segPosFactor]
    split_ifs with hc
    · exact one_le_mul_of_one_le_of_one_le (pos_factor_ge_one hc (hv (n, c) (by simp))) hrest
    · simpa using hrest

private theorem segPosFactor_append (a b : List (ℕ × Circuit)) :
    segPosFactor (a ++ b) = segPosFactor a * segPosFactor b := by
  induction a with
  | nil => simp [segPosFactor]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    simp [segPosFactor, ih, mul_assoc]

private theorem segPosFactor_nonpos {segs : List (ℕ × Circuit)}
    (hN : ∀ q ∈ segs, defectZ [q.2] ≤ 0) : segPosFactor segs = 1 := by
  induction segs with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hnc : ¬ 0 < defectZ [c] := not_lt.mpr (hN (n, c) (by simp))
    simp [segPosFactor, hnc, ih (fun r hr => hN r (by simp [hr]))]

private theorem segPosFactor_tail_bound {segs : List (ℕ × Circuit)}
    (hv : ∀ q ∈ segs, 1 ≤ q.2.fall) :
    (3 : ℝ) ^ circuitOdds (segWord segs) ≤
      (2 : ℝ) ^ circuitSteps (segWord segs) * segPosFactor segs := by
  induction segs with
  | nil => simp [segWord, segPosFactor, circuitOdds, circuitSteps]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hl : 1 ≤ c.fall := hv (n, c) (by simp)
    have hrest := ih (fun r hr => hv r (by simp [hr]))
    have h34 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) := by
      have : 3 ^ n ≤ 2 ^ (2 * n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) n
      exact_mod_cast this
    have hc_b : (3 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) *
        (if 0 < defectZ [c] then (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise else 1) := by
      split_ifs with hpos
      · have h2l : (2 : ℝ) * (2 : ℝ) ^ c.rise ≤ (2 : ℝ) ^ (c.rise + c.fall) := by
          have : 2 ^ (c.rise + 1) ≤ 2 ^ (c.rise + c.fall) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ] at this
          have hr : (2 : ℝ) ^ c.rise * 2 ≤ (2 : ℝ) ^ (c.rise + c.fall) := by exact_mod_cast this
          linarith
        calc (3 : ℝ) ^ c.rise
            = (2 * (2 : ℝ) ^ c.rise) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) := by
                rw [div_pow]; field_simp
          _ ≤ (2 : ℝ) ^ (c.rise + c.fall) * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise) :=
              mul_le_mul_of_nonneg_right h2l (by positivity)
      · rw [mul_one]; exact_mod_cast neg_defect_three_le_two (not_lt.mp hpos)
    rw [segWord_cons, odds_append, odds_ones, steps_append, steps_ones,
      show c :: segWord rest = [c] ++ segWord rest from rfl, odds_append, steps_append,
      show circuitOdds [c] = c.rise by simp [circuitOdds],
      show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps], segPosFactor]
    rw [pow_add, pow_add, pow_add, pow_add]
    have hf_nn : 0 ≤ (if 0 < defectZ [c] then (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise else 1) := by
      split_ifs <;> positivity
    have hrf_nn : 0 ≤ segPosFactor rest := (segPosFactor_ge_one (fun r hr => hv r (by simp [hr]))).trans_lt' (by norm_num) |>.le
    calc (3 : ℝ) ^ n * ((3 : ℝ) ^ c.rise * (3 : ℝ) ^ circuitOdds (segWord rest))
        ≤ (2 : ℝ) ^ (2 * n) * (((2 : ℝ) ^ (c.rise + c.fall) *
              (if 0 < defectZ [c] then (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise else 1)) *
            ((2 : ℝ) ^ circuitSteps (segWord rest) * segPosFactor rest)) := by
          gcongr
      _ = (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest)) *
            ((if 0 < defectZ [c] then (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise else 1) * segPosFactor rest) := by
          ring

/-- **Sharp Sign-Aware `segPosFactor` Defect Bound (for Non-Positive Cuts):**
For any valid segment list `segs`,
`(defectZ (segWord segs) : ℝ) ≤ 2 * (segPosCount segs : ℝ) * 2^{S(segWord segs)} * segPosFactor segs`,
and strict `<` holds whenever `0 < segPosCount segs`. -/
theorem segWord_nonpos_cut_posFactor {segs : List (ℕ × Circuit)}
    (hv : ∀ q ∈ segs, 1 ≤ q.2.fall) :
    (defectZ (segWord segs) : ℝ) ≤
      2 * (segPosCount segs : ℝ) * (2 : ℝ) ^ circuitSteps (segWord segs) * segPosFactor segs := by
  induction segs with
  | nil => simp [segWord, segPosCount, defectZ_nil]
  | cons q rest ih =>
    rcases q with ⟨n, c⟩
    have hl : 1 ≤ c.fall := hv (n, c) (by simp)
    have hv_rest : ∀ r ∈ rest, 1 ≤ r.2.fall := fun r hr => hv r (by simp [hr])
    have hih := ih hv_rest
    have htail := segPosFactor_tail_bound hv_rest
    have hfac_rest := segPosFactor_ge_one hv_rest
    have hdef : (defectZ (segWord ((n, c) :: rest)) : ℝ) =
        (4 : ℝ) ^ n * ((3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) +
          (2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ)) := by
      have h1 : segWord ((n, c) :: rest) = ones n ++ ([c] ++ segWord rest) := by
        simp [segWord_cons]
      rw [h1, defectZ_ones_append, defectZ_append]
      rw [show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps]]
      exact_mod_cast rfl
    have hS : (2 : ℝ) ^ circuitSteps (segWord ((n, c) :: rest)) =
        (4 : ℝ) ^ n * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) := by
      rw [segWord_cons, steps_append, steps_ones, show c :: segWord rest = [c] ++ segWord rest from rfl,
        steps_append, show circuitSteps [c] = c.rise + c.fall by simp [circuitSteps],
        pow_add, pow_add, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num]
      ring
    rw [hdef, hS, segPosFactor]
    unfold segPosCount at hih ⊢
    rw [List.countP_cons]
    by_cases hpos : 0 < defectZ [c]
    · simp only [hpos, ↓reduceIte, decide_true]
      have hpf := pos_factor_ge_one hpos hl
      have hc_lt : (defectZ [c] : ℝ) < (2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise :=
        defect_pos_dual_ratio hpos hl
      have ht1 : (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) ≤
          2 * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
            ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest) := by
        calc (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ)
            ≤ ((2 : ℝ) ^ circuitSteps (segWord rest) * segPosFactor rest) *
                ((2 : ℝ) ^ (c.rise + c.fall) * (3 / 2 : ℝ) ^ c.rise) := by
              have hdef_pos : (0 : ℝ) ≤ defectZ [c] := by exact_mod_cast hpos.le
              exact mul_le_mul htail hc_lt.le hdef_pos (by positivity)
          _ = 2 * (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
                ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest) := by ring
      have ht2 : (2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ) ≤
          2 * (rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) *
            (2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest) *
            ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest) := by
        have hscale : 2 * (rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) *
            (2 : ℝ) ^ circuitSteps (segWord rest) * segPosFactor rest ≤
            2 * (rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) *
            (2 : ℝ) ^ circuitSteps (segWord rest) *
            ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest) := by
          have hnn : (0 : ℝ) ≤ 2 * (rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) *
              (2 : ℝ) ^ circuitSteps (segWord rest) := by positivity
          have hm : segPosFactor rest ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest := by
            nlinarith
          exact mul_le_mul_of_nonneg_left hm hnn
        have hstep := mul_le_mul_of_nonneg_left (hih.trans hscale) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c.rise + c.fall))
        linarith
      push_cast
      have hcomb : (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) +
          (2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ) ≤
          2 * ((rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) + 1) *
            ((2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest)) *
            ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ c.rise * segPosFactor rest) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
      linarith
    · simp only [hpos, ↓reduceIte, decide_false, Bool.false_eq_true, one_mul]
      have hnp : (defectZ [c] : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hpos
      have ht1 : (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
      have ht2 := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (c.rise + c.fall))
      have hcomb : (3 : ℝ) ^ circuitOdds (segWord rest) * (defectZ [c] : ℝ) +
          (2 : ℝ) ^ (c.rise + c.fall) * (defectZ (segWord rest) : ℝ) ≤
          2 * (rest.countP (fun q => decide (0 < defectZ [q.2])) : ℝ) *
            ((2 : ℝ) ^ (c.rise + c.fall) * (2 : ℝ) ^ circuitSteps (segWord rest)) *
            segPosFactor rest := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
      simp only [Nat.add_zero]
      linarith

end RaneyAndBlocks

/-! ## Section 2: Pillar 1b — Universal Global-Balance `K`-Bound, Complete `r ≤ 15` Closure & `d = 1` Audit -/

section GlobalCouplingExclusion

/-- Exact Raney geometric-series slope `A(r, q)`. -/
noncomputable def raneyA (r q : ℕ) : ℝ :=
  (137 / 84 : ℝ) * (41 / 24) * ((65 / 41 : ℝ) ^ q - 1) +
    (3 / 2 : ℝ) * ((r - q : ℕ) : ℝ) * (65 / 41 : ℝ) ^ q

/-- Exact Raney geometric-series intercept `B(r, q, C)` for any `C` with `2 * (q + 1) ≤ 2^C`. -/
noncomputable def raneyB (r q C : ℕ) : ℝ :=
  raneyA r q * ((C : ℝ) - 41 / 24) +
    (4345 / 2016 : ℝ) * (q : ℝ) + (33 / 16 : ℝ) * ((r - q : ℕ) : ℝ)

private theorem raneyA_nonneg (r q : ℕ) : 0 ≤ raneyA r q := by
  unfold raneyA
  have h1 : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have h2 : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((r - q : ℕ) : ℝ) * (65 / 41 : ℝ) ^ q := by positivity
  linarith

private theorem raneyB_nonneg {r q C : ℕ} (hC : 2 ≤ C) : 0 ≤ raneyB r q C := by
  unfold raneyB
  have hA := raneyA_nonneg r q
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : 0 ≤ raneyA r q * ((C : ℝ) - 41 / 24) := mul_nonneg hA (by linarith)
  have h2 : (0 : ℝ) ≤ (4345 / 2016 : ℝ) * (q : ℝ) + (33 / 16 : ℝ) * ((r - q : ℕ) : ℝ) := by positivity
  linarith

/-- Helper: recurrence value `S_j = (65/41)^j * (L + C - 41/24) + 41/24`. -/
private noncomputable def raneyS (L : ℝ) (C j : ℕ) : ℝ :=
  (65 / 41 : ℝ) ^ j * (L + (C : ℝ) - 41 / 24) + 41 / 24

private theorem raneyS_zero (L : ℝ) (C : ℕ) : raneyS L C 0 = L + (C : ℝ) := by
  simp [raneyS]

private theorem raneyS_succ (L : ℝ) (C j : ℕ) :
    raneyS L C (j + 1) = (65 / 41 : ℝ) * raneyS L C j - 1 := by
  unfold raneyS
  rw [pow_succ']
  ring

private theorem raneyS_step_diff (L : ℝ) (C j : ℕ) :
    raneyS L C (j + 1) - raneyS L C j = (24 / 41 : ℝ) * raneyS L C j - 1 := by
  rw [raneyS_succ]; ring

private theorem raneyS_pos_diff {L : ℝ} {C : ℕ} (hL : 0 < L) (hC : 2 ≤ C) (j : ℕ) :
    0 < (24 / 41 : ℝ) * raneyS L C j - 1 := by
  unfold raneyS
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hpow : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < L + (C : ℝ) - 41 / 24 := by linarith
  have hge : (1 : ℝ) * (L + (C : ℝ) - 41 / 24) ≤ (65 / 41 : ℝ) ^ j * (L + (C : ℝ) - 41 / 24) :=
    mul_le_mul_of_nonneg_right hpow hpos.le
  linarith

private theorem sum_raneyS (L : ℝ) (C q : ℕ) :
    ((List.range q).map (raneyS L C)).sum =
      (41 / 24 : ℝ) * ((65 / 41 : ℝ) ^ q - 1) * (L + (C : ℝ) - 41 / 24) + (41 / 24 : ℝ) * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
    unfold raneyS
    rw [pow_succ']
    push_cast
    ring

private theorem blocksToSegs_segWord_eq_of_rot {x : ℕ} {a b : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (a ++ b)) x) (hx : x ≠ 1) :
    ∃ y, y ≠ 1 ∧ CircuitPath y (segWord (b ++ a)) y ∧
      cycleU (segWord (b ++ a)) = cycleU (segWord (a ++ b)) ∧
      circuitOdds (segWord (b ++ a)) = circuitOdds (segWord (a ++ b)) := by
  have h1 : segWord (a ++ b) = segWord a ++ segWord b := segWord_append a b
  have h2 : segWord (b ++ a) = segWord b ++ segWord a := segWord_append b a
  obtain ⟨y, hy, py⟩ := circuitPath_rotate_nontrivial (a := segWord a) (b := segWord b) (by rwa [← h1]) hx
  refine ⟨y, hy, by rwa [h2], ?_, ?_⟩
  · rw [h1, h2, cycleU_rotate]
  · rw [h1, h2, odds_append, odds_append, Nat.add_comm]

/-- Helper: log-ratio of a circuit word `lg (3^K / 2^S)`. -/
private noncomputable def wordLogRatio (G : List Circuit) : ℝ :=
  lg ((3 : ℝ) ^ circuitOdds G / (2 : ℝ) ^ circuitSteps G)

private theorem wordLogRatio_sum_eq_flatten : ∀ Gs : List (List Circuit),
    (Gs.map wordLogRatio).sum = wordLogRatio Gs.flatten
  | [] => by simp [wordLogRatio, circuitOdds, circuitSteps, lg_one]
  | G :: rest => by
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, wordLogRatio_sum_eq_flatten rest]
    unfold wordLogRatio
    rw [odds_append, steps_append, pow_add, pow_add,
      ← lg_mul (by positivity) (by positivity), mul_div_mul_comm]

private theorem two_rpow_wordLogRatio_sum (Gs : List (List Circuit)) :
    (3 : ℝ) ^ circuitOdds Gs.flatten =
      (2 : ℝ) ^ circuitSteps Gs.flatten * (2 : ℝ) ^ (Gs.map wordLogRatio).sum := by
  rw [wordLogRatio_sum_eq_flatten, wordLogRatio, two_rpow_lg (by positivity)]
  field_simp

/-- Helper: relate `shiftedWords` entries back to their `PosBlock`s. -/
private theorem shiftedWordsAux_mem_spec (t : ℕ) :
    ∀ bs : List PosBlock, BlocksValid bs →
      (∀ q ∈ blocksToSegs bs, 1 ≤ q.2.fall) →
      ∀ G ∈ shiftedWordsAux t bs,
        (defectZ G : ℝ) < 2 * (3 : ℝ) ^ circuitOdds G ∧
        ∃ b ∈ bs, wordLogRatio G ≤ (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 := by
  intro bs
  induction bs with
  | nil => intro _ _ G hG; simp [shiftedWordsAux] at hG
  | cons b rest ih =>
    intro hbv hvf G hG
    have hb := hbv b (by simp)
    have hlb : 1 ≤ b.pos.fall := hvf (b.triv, b.pos) (by simp [blocksToSegs, PosBlock.toSegs])
    cases rest with
    | nil =>
      simp only [shiftedWordsAux, List.mem_singleton] at hG
      subst hG
      obtain ⟨hdef, hrat⟩ := posBlock_shifted_defect_lt (m := t) hb.1 hlb hb.2
      refine ⟨hdef, b, by simp, ?_⟩
      unfold wordLogRatio
      have hdiv : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones t) /
          (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones t) ≤
          (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hlg := lg_le_lg (by positivity) hdiv
      rw [lg_mul (by norm_num) (by positivity), lg_one_half, lg_pow] at hlg
      have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
        mul_le_mul_of_nonneg_left lg_three_halves_lt_24_41.le (Nat.cast_nonneg _)
      linarith
    | cons b2 rest2 =>
      simp only [shiftedWordsAux, List.mem_cons] at hG
      rcases hG with rfl | hG
      · obtain ⟨hdef, hrat⟩ := posBlock_shifted_defect_lt (m := b2.triv) hb.1 hlb hb.2
        refine ⟨hdef, b, by simp, ?_⟩
        unfold wordLogRatio
        have hdiv : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones b2.triv) /
            (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones b2.triv) ≤
            (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hlg := lg_le_lg (by positivity) hdiv
        rw [lg_mul (by norm_num) (by positivity), lg_one_half, lg_pow] at hlg
        have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
          mul_le_mul_of_nonneg_left lg_three_halves_lt_24_41.le (Nat.cast_nonneg _)
        linarith
      · have hih := ih (fun x hx => hbv x (by simp [hx]))
          (fun q hq => hvf q (by rw [blocksToSegs_cons]; simp [hq])) G hG
        exact ⟨hih.1, let ⟨x, hx, hwr⟩ := hih.2; ⟨x, by simp [hx], hwr⟩⟩

/-- Exact head-element log-ratio bound for `shiftedWordsAux`. -/
private theorem shiftedWordsAux_head_logRatio (t : ℕ) (b : PosBlock) (rest : List PosBlock)
    (hb : 0 < defectZ [b.pos] ∧ ∀ s ∈ b.negTail, defectZ [s.2] ≤ 0) (hlb : 1 ≤ b.pos.fall) :
    ∃ G0 Gs_tail, shiftedWordsAux t (b :: rest) = G0 :: Gs_tail ∧
      wordLogRatio G0 ≤ (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 := by
  cases rest with
  | nil =>
    refine ⟨[b.pos] ++ segWord b.negTail ++ ones t, [], rfl, ?_⟩
    obtain ⟨_, hrat⟩ := posBlock_shifted_defect_lt (m := t) hb.1 hlb hb.2
    unfold wordLogRatio
    have hdiv : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones t) /
        (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones t) ≤
        (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlg := lg_le_lg (by positivity) hdiv
    rw [lg_mul (by norm_num) (by positivity), lg_one_half, lg_pow] at hlg
    have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
      mul_le_mul_of_nonneg_left lg_three_halves_lt_24_41.le (Nat.cast_nonneg _)
    linarith
  | cons b2 rest2 =>
    refine ⟨[b.pos] ++ segWord b.negTail ++ ones b2.triv, shiftedWordsAux t (b2 :: rest2), rfl, ?_⟩
    obtain ⟨_, hrat⟩ := posBlock_shifted_defect_lt (m := b2.triv) hb.1 hlb hb.2
    unfold wordLogRatio
    have hdiv : (3 : ℝ) ^ circuitOdds ([b.pos] ++ segWord b.negTail ++ ones b2.triv) /
        (2 : ℝ) ^ circuitSteps ([b.pos] ++ segWord b.negTail ++ ones b2.triv) ≤
        (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlg := lg_le_lg (by positivity) hdiv
    rw [lg_mul (by norm_num) (by positivity), lg_one_half, lg_pow] at hlg
    have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
      mul_le_mul_of_nonneg_left lg_three_halves_lt_24_41.le (Nat.cast_nonneg _)
    linarith

/-- Single positive-block cut bound given a log-ratio ceiling `M_log ≥ 0` on all nonempty suffixes
of `shiftedWords (b₀ :: rest)`. -/
private theorem posBlock_cut_of_suffix_bound {x : ℕ} {b₀ : PosBlock} {rest : List PosBlock}
    (p : CircuitPath x (segWord (blocksToSegs (b₀ :: rest))) x) (hx : x ≠ 1)
    (hbv : BlocksValid (b₀ :: rest))
    {C : ℕ} (hC : 2 * ((b₀ :: rest).length + 1) ≤ 2 ^ C)
    {M_log : ℝ} (hMnn : 0 ≤ M_log)
    (hsuf : ∀ U T : List (List Circuit), shiftedWords (b₀ :: rest) = U ++ T → T ≠ [] →
      (T.map wordLogRatio).sum ≤ M_log) :
    let w := segWord (blocksToSegs (b₀ :: rest))
    let L := lg (cycleU w)
    (b₀.pos.rise : ℝ) < L + (C : ℝ) + M_log ∧
      (b₀.triv : ℝ) < (53 / 84 : ℝ) * (L + (C : ℝ) + M_log - 1) := by
  let bs := b₀ :: rest
  let w := segWord (blocksToSegs bs)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change (b₀.pos.rise : ℝ) < L + (C : ℝ) + M_log ∧
    (b₀.triv : ℝ) < (53 / 84 : ℝ) * (L + (C : ℝ) + M_log - 1)
  have ne : w ≠ [] := by simp [w, bs, blocksToSegs, PosBlock.toSegs, segWord_cons]
  have hlt_sign := closed_path_sign p ne
  have hDpos : (0 : ℝ) < (cutDen w : ℝ) := by
    have hlt_w : 3 ^ circuitOdds w < 2 ^ circuitSteps w := hlt_sign
    have : 0 < cutDen w := by unfold cutDen; omega
    exact_mod_cast this
  have hU1 := cycleU_gt_one p ne
  have h2S_U : (2 : ℝ) ^ circuitSteps w = U * (cutDen w : ℝ) := by
    rw [show U = (2 : ℝ) ^ circuitSteps w / (cutDen w : ℝ) from rfl, div_mul_cancel₀ _ hDpos.ne']
  have hv := segWord_valid_of_path p
  have hvf : ∀ q ∈ blocksToSegs bs, 1 ≤ q.2.fall := fun q hq => (hv q hq).2
  let suf := b₀.pos :: (segWord b₀.negTail ++ segWord (blocksToSegs rest))
  have hw_eq : w = ones b₀.triv ++ suf := by
    simp [w, bs, suf, blocksToSegs_cons, PosBlock.toSegs, segWord_append, segWord_cons]
  obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise
    (by rwa [← hw_eq] : CircuitPath x (ones b₀.triv ++ suf) x) hx
  rw [← hw_eq] at h2D hrise
  have hGs_flat := shiftedWords_flatten_eq b₀ rest
  have hGs_eq_suf : (shiftedWords bs).flatten = suf ++ ones b₀.triv := by
    simpa [bs, suf, List.append_assoc] using hGs_flat
  have hS_Gs : circuitSteps (shiftedWords bs).flatten = circuitSteps w := by
    rw [hGs_eq_suf, hw_eq, steps_append, steps_append, Nat.add_comm]
  have hdef_3 : (3 : ℝ) ^ b₀.triv * (defectZ suf : ℝ) = (defectZ (shiftedWords bs).flatten : ℝ) := by
    rw [hGs_eq_suf, defectZ_append_ones]; push_cast; rfl
  have hMval_pos : (0 : ℝ) < (2 : ℝ) ^ M_log := Real.rpow_pos_of_pos (by norm_num) M_log
  have hMval_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M_log := by
    simpa using two_rpow_mono hMnn
  have hGs_ne : shiftedWords bs ≠ [] := by
    intro hnil
    have := shiftedWords_length bs
    rw [hnil] at this; simp [bs] at this
  have hGs_len : (shiftedWords bs).length = bs.length := shiftedWords_length bs
  have hGs_def : (defectZ (shiftedWords bs).flatten : ℝ) <
      2 * (bs.length : ℝ) * (2 : ℝ) ^ circuitSteps w * (2 : ℝ) ^ M_log := by
    rw [← hGs_len, ← hS_Gs]
    refine shifted_blocks_defectZ_lt hGs_ne hMval_pos.le ?_ ?_
    · intro G hG
      exact (shiftedWordsAux_mem_spec b₀.triv bs hbv hvf G hG).1
    · intro U' T hUT hTne
      rw [two_rpow_wordLogRatio_sum T]
      exact mul_le_mul_of_nonneg_left (two_rpow_mono (hsuf U' T hUT hTne)) (by positivity)
  rw [← hdef_3, h2S_U] at hGs_def
  have hC1 : 1 ≤ C := by
    by_contra h0
    have hC0 : C = 0 := by omega
    subst hC0; simp at hC; omega
  have hC_bs : 2 * (bs.length + 1) ≤ 2 ^ C := hC
  have hq2C : (2 : ℝ) * ((bs.length : ℝ) + 1) ≤ (2 : ℝ) ^ C := by exact_mod_cast hC_bs
  have hq2C1 : (bs.length : ℝ) < (2 : ℝ) ^ (C - 1) := by
    have hnat : bs.length + 1 ≤ 2 ^ (C - 1) := by
      have h2pow : 2 * 2 ^ (C - 1) = 2 ^ C := by
        rw [← pow_succ', Nat.sub_add_cancel hC1]
      omega
    have hr : (bs.length : ℝ) + 1 ≤ (2 : ℝ) ^ (C - 1) := by exact_mod_cast hnat
    linarith
  constructor
  · have hrr : (cutDen w : ℝ) * ((2 : ℝ) ^ b₀.pos.rise - 2) ≤ (3 : ℝ) ^ b₀.triv * (defectZ suf : ℝ) := by
      exact_mod_cast hrise
    have h1 : (cutDen w : ℝ) * ((2 : ℝ) ^ b₀.pos.rise - 2) <
        (cutDen w : ℝ) * (2 * (bs.length : ℝ) * U * (2 : ℝ) ^ M_log) := by linarith
    have h2 : (2 : ℝ) ^ b₀.pos.rise < 2 + 2 * (bs.length : ℝ) * U * (2 : ℝ) ^ M_log := by
      have := lt_of_mul_lt_mul_left h1 hDpos.le; linarith
    have hUM : (1 : ℝ) < U * (2 : ℝ) ^ M_log := by nlinarith
    have h2lt : (2 : ℝ) ^ b₀.pos.rise < (2 : ℝ) ^ C * U * (2 : ℝ) ^ M_log := by
      have hstep : 2 + 2 * (bs.length : ℝ) * U * (2 : ℝ) ^ M_log <
          2 * ((bs.length : ℝ) + 1) * (U * (2 : ℝ) ^ M_log) := by nlinarith
      have hstep2 : 2 * ((bs.length : ℝ) + 1) * (U * (2 : ℝ) ^ M_log) ≤
          (2 : ℝ) ^ C * (U * (2 : ℝ) ^ M_log) :=
        mul_le_mul_of_nonneg_right hq2C (by positivity)
      linarith
    have hlg := lt_of_two_pow_lt_c h2lt
    rw [lg_mul (by positivity) hMval_pos, lg_mul (by positivity) (by linarith only [hU1]),
      lg_two_pow_c, lg_two_rpow] at hlg
    linarith
  · have h2Dr : 2 * (cutDen w : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
    have h3lt : (3 : ℝ) ^ b₀.triv < (2 : ℝ) ^ (C - 1) * U * (2 : ℝ) ^ M_log := by
      have hmul : (2 * (cutDen w : ℝ)) * (3 : ℝ) ^ b₀.triv <
          (2 * (cutDen w : ℝ)) * ((bs.length : ℝ) * U * (2 : ℝ) ^ M_log) := by
        have hle := mul_le_mul_of_nonneg_left h2Dr (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ b₀.triv)
        linarith
      have hlt' := lt_of_mul_lt_mul_left hmul (by positivity)
      have hlt2 : (bs.length : ℝ) * (U * (2 : ℝ) ^ M_log) <
          (2 : ℝ) ^ (C - 1) * (U * (2 : ℝ) ^ M_log) :=
        mul_lt_mul_of_pos_right hq2C1 (by positivity)
      linarith
    have hlg := lt_of_three_pow_lt_84_53 h3lt
    rw [lg_mul (by positivity) hMval_pos, lg_mul (by positivity) (by linarith only [hU1]),
      lg_two_pow_c, lg_two_rpow] at hlg
    have hCm1 : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by
      rw [Nat.cast_sub hC1]; simp
    rw [hCm1] at hlg
    linarith

/-- Helper: induction across a Raney-rotated block list `bs = pref ++ suf` bounding each positive
block's `(rise, triv)` and cumulative `max 0 (wordLogRatio)` sum by `raneyS L C j`! -/
private theorem raney_blocks_inductive_bound {x : ℕ} {bs : List PosBlock}
    (p : CircuitPath x (segWord (blocksToSegs bs)) x) (hx : x ≠ 1)
    (hbv : BlocksValid bs) (hne : bs ≠ [])
    {C : ℕ} (hC : 2 * (bs.length + 1) ≤ 2 ^ C)
    (hran : ∀ u t : List ℝ, (shiftedWords bs).map wordLogRatio = u ++ t → t.sum ≤ 0) :
    let w := segWord (blocksToSegs bs)
    let L := lg (cycleU w)
    ∀ pref suf : List PosBlock, bs = pref ++ suf →
      (((pref.map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum) ≤
          (137 / 84 : ℝ) * ((List.range pref.length).map (raneyS L C)).sum -
            (53 / 84 : ℝ) * (pref.length : ℝ)) ∧
      (((((shiftedWords bs).take pref.length).map (fun G => max 0 (wordLogRatio G))).sum) ≤
          raneyS L C pref.length - (L + (C : ℝ))) ∧
      (∀ b ∈ pref, (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 ≤
          raneyS L C (pref.length) - (L + (C : ℝ))) ∧
      (((pref.map (fun b => (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1)).sum) ≤
          raneyS L C pref.length - (L + (C : ℝ))) := by
  let w := segWord (blocksToSegs bs)
  set L : ℝ := lg (cycleU w)
  have ne_w : w ≠ [] := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons b _ => simp [w, blocksToSegs, PosBlock.toSegs, segWord_cons]
  have hLpos : 0 < L := by
    have := lg_lt_lg (by norm_num) (cycleU_gt_one p ne_w); rwa [lg_one] at this
  have hC2 : 2 ≤ C := by
    have hlen1 : 1 ≤ bs.length := List.length_pos_of_ne_nil hne
    by_contra hlt
    have : C = 0 ∨ C = 1 := by omega
    rcases this with rfl | rfl
    · have : 2 ^ 0 = 1 := rfl; omega
    · have : 2 ^ 1 = 2 := rfl; omega
  have hv_all := segWord_valid_of_path p
  dsimp only
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
    intro suf _
    simp [raneyS_zero]
  | append_singleton pref0 b ih =>
    intro suf hbs_eq
    have hsplit : bs = pref0 ++ (b :: suf) := by simpa [List.append_assoc] using hbs_eq
    obtain ⟨hsum0, hmax0, _, hposSum0⟩ := ih (b :: suf) hsplit
    -- Rotate bs to start at b: (b :: suf) ++ pref0
    have hrot_segs : blocksToSegs bs = blocksToSegs pref0 ++ blocksToSegs (b :: suf) := by
      rw [hsplit, blocksToSegs_append]
    obtain ⟨y, hy, py, hUy, -⟩ := blocksToSegs_segWord_eq_of_rot (by rwa [hrot_segs] at p) hx
    have py' : CircuitPath y (segWord (blocksToSegs ((b :: suf) ++ pref0))) y := by
      rwa [blocksToSegs_append]
    have hUy' : cycleU (segWord (blocksToSegs ((b :: suf) ++ pref0))) = cycleU w := by
      rw [blocksToSegs_append]; simpa [w, hrot_segs] using hUy
    -- Check suffix bound on shiftedWords ((b :: suf) ++ pref0)!
    set M_log : ℝ := raneyS L C pref0.length - (L + (C : ℝ)) with hMlog_def
    have hMlog_nn : 0 ≤ M_log := by
      have h0 : 0 ≤ (((shiftedWords bs).take pref0.length).map (fun G => max 0 (wordLogRatio G))).sum := by
        apply List.sum_nonneg
        intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact le_max_left 0 _
      linarith
    have hGs_rot_suf : ∀ U T : List (List Circuit),
        shiftedWords ((b :: suf) ++ pref0) = U ++ T → T ≠ [] →
        (T.map wordLogRatio).sum ≤ M_log := by
      cases pref0 with
      | nil =>
        intro U T hUT _
        have hbs_eq' : bs = b :: suf := by simpa using hsplit
        simp only [List.append_nil] at hUT
        have hle := hran (U.map wordLogRatio) (T.map wordLogRatio)
          (by rw [hbs_eq', hUT, List.map_append])
        simpa [hMlog_def, raneyS_zero] using hle
      | cons p0 p_rest =>
        obtain ⟨G1, G2, hG1len, hG2len, hG_ab, hG_ba⟩ :=
          shiftedWords_rotate (p0 :: p_rest) (b :: suf) (by simp) (by simp)
        rw [← hsplit] at hG_ab
        have htake : (shiftedWords bs).take (p0 :: p_rest).length = G1 := by
          rw [hG_ab, List.take_left' hG1len]
        intro U T hUT _
        rw [hG_ba] at hUT
        have hmap_ab : (shiftedWords bs).map wordLogRatio =
            G1.map wordLogRatio ++ G2.map wordLogRatio := by rw [hG_ab, List.map_append]
        have hmap_ba : G2.map wordLogRatio ++ G1.map wordLogRatio =
            U.map wordLogRatio ++ T.map wordLogRatio := by rw [← List.map_append, hUT, List.map_append]
        have hran' : ∀ u t : List ℝ, G1.map wordLogRatio ++ G2.map wordLogRatio = u ++ t → t.sum ≤ 0 := by
          intro u t hut; exact hran u t (by rw [hmap_ab, hut])
        have hbound := raney_rotated_suffix_sum_le hran' hmap_ba
        rw [List.map_map] at hbound
        have hcomp : (fun x => max 0 x) ∘ wordLogRatio = (fun G => max 0 (wordLogRatio G)) := rfl
        rw [hcomp, ← htake] at hbound
        exact hbound.trans hmax0
    -- Apply posBlock_cut_of_suffix_bound at block b!
    have hbv_rot : BlocksValid ((b :: suf) ++ pref0) := by
      intro x hx'
      exact hbv x (by rw [hsplit]; simp only [List.mem_append] at hx' ⊢; exact hx'.symm)
    have hlen_rot : ((b :: suf) ++ pref0).length = bs.length := by
      rw [hsplit, List.length_append, List.length_append, Nat.add_comm]
    have hcut := posBlock_cut_of_suffix_bound (b₀ := b) (rest := suf ++ pref0)
      (by simpa [List.append_assoc] using py') hy
      (by simpa [List.append_assoc] using hbv_rot)
      (by simpa [List.append_assoc, ← hlen_rot] using hC)
      hMlog_nn
      (by simpa [List.append_assoc] using hGs_rot_suf)
    have hUeq : cycleU (segWord (blocksToSegs (b :: (suf ++ pref0)))) = cycleU w := by
      simpa [List.append_assoc] using hUy'
    dsimp only at hcut
    rw [hUeq] at hcut
    have hS_eq : L + (C : ℝ) + M_log = raneyS L C pref0.length := by simp [hMlog_def]
    rw [hS_eq] at hcut
    have hkb : (b.pos.rise : ℝ) < raneyS L C pref0.length := hcut.1
    have hnb : (b.triv : ℝ) < (53 / 84 : ℝ) * (raneyS L C pref0.length - 1) := hcut.2
    -- Also bound the log-ratio of the (pref0.length)-th element of shiftedWords bs!
    have hstep_pos : 0 < (24 / 41 : ℝ) * raneyS L C pref0.length - 1 :=
      raneyS_pos_diff hLpos hC2 pref0.length
    have htake_succ : ∃ Gb, (shiftedWords bs).take (pref0 ++ [b]).length =
        (shiftedWords bs).take pref0.length ++ [Gb] ∧
        wordLogRatio Gb ≤ (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 := by
      have hhb := hbv b (by rw [hsplit]; simp)
      have hlb : 1 ≤ b.pos.fall :=
        (hv_all (b.triv, b.pos) (by rw [hrot_segs]; simp [blocksToSegs, PosBlock.toSegs])).2
      cases pref0 with
      | nil =>
        have hbs_eq' : bs = b :: suf := by simpa using hsplit
        obtain ⟨G0, Gs_tail, hG0, hlr0⟩ :=
          shiftedWordsAux_head_logRatio b.triv b suf hhb hlb
        refine ⟨G0, ?_, hlr0⟩
        simp [hbs_eq', shiftedWords, hG0]
      | cons p0 p_rest =>
        obtain ⟨G1, G2, hG1len, _, hG_ab, _⟩ :=
          shiftedWords_rotate (p0 :: p_rest) (b :: suf) (by simp) (by simp)
        rw [← hsplit] at hG_ab
        -- G2 = shiftedWordsAux p0.triv (b :: suf)
        have hG2_eq : ∃ G0 Gs_tail, G2 = G0 :: Gs_tail ∧
            wordLogRatio G0 ≤ (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1 := by
          -- Wait: we only know G1 ++ G2 = shiftedWords bs and G1.length = (p0::p_rest).length,
          -- let's directly use shiftedWordsAux_append on bs = (p0::p_rest) ++ (b::suf)!
          have hsh : shiftedWords bs =
              shiftedWordsAux b.triv (p0 :: p_rest) ++ shiftedWordsAux p0.triv (b :: suf) := by
            rw [hsplit]; exact shiftedWordsAux_append p0.triv (p0 :: p_rest) b suf
          obtain ⟨G0, Gs_tail, hG0, hlr0⟩ :=
            shiftedWordsAux_head_logRatio p0.triv b suf hhb hlb
          have hG2' : G2 = G0 :: Gs_tail := by
            have hlen_a : G1.length = (shiftedWordsAux b.triv (p0 :: p_rest)).length := by
              rw [shiftedWordsAux_length, hG1len]
            have heq := List.append_inj (hG_ab.symm.trans hsh) hlen_a
            rw [heq.2, hG0]
          exact ⟨G0, Gs_tail, hG2', hlr0⟩
        obtain ⟨G0, Gs_tail, hG2, hlr0⟩ := hG2_eq
        refine ⟨G0, ?_, hlr0⟩
        have h1 : (G1 ++ G0 :: Gs_tail).take (G1.length + 1) = G1 ++ [G0] := by
          rw [show G1 ++ G0 :: Gs_tail = (G1 ++ [G0]) ++ Gs_tail by simp, List.take_left' (by simp)]
        have h2 : (G1 ++ G0 :: Gs_tail).take G1.length = G1 := List.take_left' rfl
        rw [List.length_append, List.length_singleton, hG_ab, hG2, ← hG1len, h1, h2]
    obtain ⟨Gb, htake_eq, hGb_lr⟩ := htake_succ
    have hmax_Gb : max 0 (wordLogRatio Gb) ≤ (24 / 41 : ℝ) * raneyS L C pref0.length - 1 := by
      exact max_le hstep_pos.le (by linarith)
    have hdiff_eq := raneyS_step_diff L C pref0.length
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.length_append, List.length_singleton, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      push_cast
      linarith
    · rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.length_append, List.length_singleton]
      linarith
    · intro x hx'
      rw [List.length_append, List.length_singleton]
      simp only [List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx0 | rfl
      · have hprev := (ih (b :: suf) hsplit).2.2.1 x hx0
        linarith
      · have hnn_prev : 0 ≤ raneyS L C pref0.length - (L + (C : ℝ)) := hMlog_nn
        linarith
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.length_append, List.length_singleton]
      linarith

/-- Helper: bound every non-positive segment `(n_s, c_s)` of `segs` using `segPosFactor`. -/
private theorem nonpos_seg_bound_of_posFactor {x : ℕ} {P M : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord (P ++ M)) x) (hx : x ≠ 1)
    (hM : ∀ s ∈ M, defectZ [s.2] ≤ 0)
    {C : ℕ} (hC : 2 * (segPosCount P + 1) ≤ 2 ^ C)
    (hPpos : 0 < segPosCount P)
    {E_log : ℝ} (hEnn : 0 ≤ E_log)
    (hE : lg (segPosFactor P) ≤ E_log) :
    let w := segWord (P ++ M)
    let L := lg (cycleU w)
    ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
      ((3 / 2 : ℝ) * (L + (C : ℝ) + E_log) - 1 / 2) * (M.length : ℝ) := by
  let w := segWord (P ++ M)
  set U : ℝ := cycleU w
  set L : ℝ := lg U
  change ((segTriv M + segNtOdds M : ℕ) : ℝ) ≤
    ((3 / 2 : ℝ) * (L + (C : ℝ) + E_log) - 1 / 2) * (M.length : ℝ)
  have hMpos0 : segPosCount M = 0 := by
    unfold segPosCount; rw [List.countP_eq_zero]
    intro s hs; simp only [decide_eq_true_eq, not_lt]; exact hM s hs
  have hMfac : segPosFactor M = 1 := segPosFactor_nonpos hM
  have hC1 : 1 ≤ C := by
    by_contra h0; have hC0 : C = 0 := by omega
    subst hC0; norm_num at hC; omega
  have hrec : ∀ (M1 M2 : List (ℕ × Circuit)), M = M1 ++ M2 →
      ((segTriv M1 + segNtOdds M1 : ℕ) : ℝ) ≤
        ((3 / 2 : ℝ) * (L + (C : ℝ) + E_log) - 1 / 2) * (M1.length : ℝ) := by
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
      obtain ⟨y, hy, py, hUy, -⟩ := blocksToSegs_segWord_eq_of_rot p' hx
      let B := M2 ++ (P ++ M1')
      have pyB : CircuitPath y (segWord ((nᵢ, cᵢ) :: B)) y := by
        simpa [B, List.append_assoc] using py
      have hUB : cycleU (segWord ((nᵢ, cᵢ) :: B)) = U := by
        simpa [U, w, B, hsp, List.append_assoc] using hUy
      have neB : segWord ((nᵢ, cᵢ) :: B) ≠ [] := by simp [segWord_cons]
      have hDpos : (0 : ℝ) < (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) := by
        have := closed_path_sign pyB neB
        have : 0 < cutDen (segWord ((nᵢ, cᵢ) :: B)) := by unfold cutDen; omega
        exact_mod_cast this
      have hU1 : (1 : ℝ) < U := by rw [← hUB]; exact cycleU_gt_one pyB neB
      have h2S_U : (2 : ℝ) ^ circuitSteps (segWord ((nᵢ, cᵢ) :: B)) =
          U * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) := by
        rw [← hUB, cycleU, div_mul_cancel₀ _ hDpos.ne']
      have hvB : ∀ s ∈ B, 1 ≤ s.2.fall := fun s hs => (segWord_valid_of_path pyB s (by simp [hs])).2
      have hB_posCount : segPosCount B = segPosCount P := by
        have hM1'0 : segPosCount M1' = 0 := by
          unfold segPosCount; rw [List.countP_eq_zero]
          intro s hs; simp only [decide_eq_true_eq, not_lt]; exact hM s (by rw [hsp]; simp [hs])
        have hM20 : segPosCount M2 = 0 := by
          unfold segPosCount; rw [List.countP_eq_zero]
          intro s hs; simp only [decide_eq_true_eq, not_lt]; exact hM s (by rw [hsp]; simp [hs])
        simp only [B, segPosCount, List.countP_append] at hM1'0 hM20 ⊢
        omega
      have hB_fac : segPosFactor B = segPosFactor P := by
        have h1 : segPosFactor M1' = 1 := segPosFactor_nonpos (fun s hs => hM s (by rw [hsp]; simp [hs]))
        have h2 : segPosFactor M2 = 1 := segPosFactor_nonpos (fun s hs => hM s (by rw [hsp]; simp [hs]))
        simp [B, segPosFactor_append, h1, h2]
      have hfac_ge1 : (1 : ℝ) ≤ segPosFactor P := by
        rw [← hB_fac]; exact segPosFactor_ge_one hvB
      have hfac_le_E : segPosFactor P ≤ (2 : ℝ) ^ E_log := by
        rw [← two_rpow_lg (x := segPosFactor P) (by linarith only [hfac_ge1])]
        exact two_rpow_mono hE
      have hdefB := segWord_nonpos_cut_posFactor hvB
      rw [hB_posCount, hB_fac] at hdefB
      let suf := cᵢ :: segWord B
      have hrot_eq : segWord ((nᵢ, cᵢ) :: B) = ones nᵢ ++ suf := by simp [suf, segWord_cons]
      obtain ⟨-, h2D, hrise⟩ := block_start_defect_and_rise (by rwa [← hrot_eq] : CircuitPath y (ones nᵢ ++ suf) y) hy
      rw [← hrot_eq] at h2D hrise
      have h4suf : (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ) ≤
          2 * (segPosCount P : ℝ) * U * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) * (2 : ℝ) ^ E_log := by
        have hsuf_eq : (defectZ suf : ℝ) =
            (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ [cᵢ] : ℝ) +
              (2 : ℝ) ^ (cᵢ.rise + cᵢ.fall) * (defectZ (segWord B) : ℝ) := by
          have h := defectZ_append [cᵢ] (segWord B)
          rw [show circuitSteps [cᵢ] = cᵢ.rise + cᵢ.fall by simp [circuitSteps]] at h
          exact_mod_cast h
        have hdrop : (3 : ℝ) ^ circuitOdds (segWord B) * (defectZ [cᵢ] : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast hci)
        have hS_eq : circuitSteps (segWord ((nᵢ, cᵢ) :: B)) =
            2 * nᵢ + (cᵢ.rise + cᵢ.fall + circuitSteps (segWord B)) := by
          rw [hrot_eq, steps_append, steps_ones, show suf = [cᵢ] ++ segWord B from rfl,
            steps_append, show circuitSteps [cᵢ] = cᵢ.rise + cᵢ.fall by simp [circuitSteps]]
        have h4eq : (4 : ℝ) ^ nᵢ = (2 : ℝ) ^ (2 * nᵢ) := by rw [pow_mul]; norm_num
        calc (4 : ℝ) ^ nᵢ * (defectZ suf : ℝ)
            ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (cᵢ.rise + cᵢ.fall) * (defectZ (segWord B) : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (cᵢ.rise + cᵢ.fall) *
                (2 * (segPosCount P : ℝ) * (2 : ℝ) ^ circuitSteps (segWord B) * segPosFactor P)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdefB (by positivity)) (by positivity)
          _ ≤ (4 : ℝ) ^ nᵢ * ((2 : ℝ) ^ (cᵢ.rise + cᵢ.fall) *
                (2 * (segPosCount P : ℝ) * (2 : ℝ) ^ circuitSteps (segWord B) * (2 : ℝ) ^ E_log)) := by
              gcongr
          _ = 2 * (segPosCount P : ℝ) * (2 : ℝ) ^ circuitSteps (segWord ((nᵢ, cᵢ) :: B)) * (2 : ℝ) ^ E_log := by
              rw [hS_eq, pow_add, pow_add, h4eq]; ring
          _ = 2 * (segPosCount P : ℝ) * U * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) * (2 : ℝ) ^ E_log := by
              rw [h2S_U]; ring
      have h2Dr : 2 * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) ≤ (defectZ suf : ℝ) := by exact_mod_cast h2D
      have hEpos : (0 : ℝ) < (2 : ℝ) ^ E_log := Real.rpow_pos_of_pos (by norm_num) E_log
      have hEge1 : (1 : ℝ) ≤ (2 : ℝ) ^ E_log := by simpa using two_rpow_mono hEnn
      have hq2C : (2 : ℝ) * ((segPosCount P : ℝ) + 1) ≤ (2 : ℝ) ^ C := by exact_mod_cast hC
      have hq2C1 : (segPosCount P : ℝ) < (2 : ℝ) ^ (C - 1) := by
        have hnat : segPosCount P + 1 ≤ 2 ^ (C - 1) := by
          have : 2 * 2 ^ (C - 1) = 2 ^ C := by rw [← pow_succ', Nat.sub_add_cancel hC1]
          omega
        have hr : (segPosCount P : ℝ) + 1 ≤ (2 : ℝ) ^ (C - 1) := by exact_mod_cast hnat
        linarith
      have hn_lt : (nᵢ : ℝ) < (1 / 2 : ℝ) * (L + (C : ℝ) + E_log - 1) := by
        have h4lt : (4 : ℝ) ^ nᵢ < (2 : ℝ) ^ (C - 1) * U * (2 : ℝ) ^ E_log := by
          have h1 : (2 * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ)) * (4 : ℝ) ^ nᵢ ≤
              (2 * (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ)) *
                ((segPosCount P : ℝ) * U * (2 : ℝ) ^ E_log) := by
            have hle := mul_le_mul_of_nonneg_left h2Dr (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ nᵢ)
            linarith
          have h2 := le_of_mul_le_mul_left h1 (by positivity)
          have h3 : (segPosCount P : ℝ) * (U * (2 : ℝ) ^ E_log) <
              (2 : ℝ) ^ (C - 1) * (U * (2 : ℝ) ^ E_log) :=
            mul_lt_mul_of_pos_right hq2C1 (by positivity)
          linarith
        have hlg := lt_of_four_pow_lt_c h4lt
        rw [lg_mul (by positivity) hEpos, lg_mul (by positivity) (by linarith only [hU1]),
          lg_two_pow_c, lg_two_rpow] at hlg
        have hCm1 : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by rw [Nat.cast_sub hC1]; simp
        rw [hCm1] at hlg
        linarith
      have hk_lt : (cᵢ.rise : ℝ) < L + (C : ℝ) + E_log := by
        have hrr : (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤
            (3 : ℝ) ^ nᵢ * (defectZ suf : ℝ) := by exact_mod_cast hrise
        have h34 : (3 : ℝ) ^ nᵢ ≤ (4 : ℝ) ^ nᵢ := pow_le_pow_left₀ (by norm_num) (by norm_num) nᵢ
        have h1 : (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) * ((2 : ℝ) ^ cᵢ.rise - 2) ≤
            (cutDen (segWord ((nᵢ, cᵢ) :: B)) : ℝ) *
              (2 * (segPosCount P : ℝ) * U * (2 : ℝ) ^ E_log) := by
          have hdef_nn : (0 : ℝ) ≤ (defectZ suf : ℝ) := by linarith only [h2Dr, hDpos]
          have hle := mul_le_mul_of_nonneg_right h34 hdef_nn
          linarith
        have h2 : (2 : ℝ) ^ cᵢ.rise - 2 ≤ 2 * (segPosCount P : ℝ) * U * (2 : ℝ) ^ E_log :=
          le_of_mul_le_mul_left h1 hDpos
        have hUM : (1 : ℝ) < U * (2 : ℝ) ^ E_log := by nlinarith
        have h2lt : (2 : ℝ) ^ cᵢ.rise < (2 : ℝ) ^ C * U * (2 : ℝ) ^ E_log := by
          have hstep : 2 + 2 * (segPosCount P : ℝ) * U * (2 : ℝ) ^ E_log <
              2 * ((segPosCount P : ℝ) + 1) * (U * (2 : ℝ) ^ E_log) := by nlinarith
          have hstep2 : 2 * ((segPosCount P : ℝ) + 1) * (U * (2 : ℝ) ^ E_log) ≤
              (2 : ℝ) ^ C * (U * (2 : ℝ) ^ E_log) :=
            mul_le_mul_of_nonneg_right hq2C (by positivity)
          linarith
        have hlg := lt_of_two_pow_lt_c h2lt
        rw [lg_mul (by positivity) hEpos, lg_mul (by positivity) (by linarith only [hU1]),
          lg_two_pow_c, lg_two_rpow] at hlg
        linarith
      have hlen : (M1' ++ [(nᵢ, cᵢ)]).length = M1'.length + 1 := by simp
      have htr : segTriv (M1' ++ [(nᵢ, cᵢ)]) = segTriv M1' + nᵢ := by
        simp [segTriv_append, segTriv_cons, segTriv_nil]
      have hnt : segNtOdds (M1' ++ [(nᵢ, cᵢ)]) = segNtOdds M1' + cᵢ.rise := by
        simp [segNtOdds_append, segNtOdds_cons, segNtOdds_nil]
      rw [hlen, htr, hnt]
      push_cast at hih ⊢
      linarith
  exact hrec M [] (by simp)

/-- Helper: sum `lg (segPosFactor (blocksToSegs bs))` equals sum of `(lg (3/2) * k - 1)` over `bs`. -/
private theorem lg_segPosFactor_blocksToSegs {bs : List PosBlock} (hbv : BlocksValid bs) :
    lg (segPosFactor (blocksToSegs bs)) ≤
      (bs.map (fun b => (24 / 41 : ℝ) * (b.pos.rise : ℝ) - 1)).sum := by
  induction bs with
  | nil => simp [blocksToSegs, segPosFactor, lg_one]
  | cons b rest ih =>
    have hb := hbv b (by simp)
    have hrest := ih (fun x hx => hbv x (by simp [hx]))
    have hneg : segPosFactor b.negTail = 1 := segPosFactor_nonpos hb.2
    rw [blocksToSegs_cons, segPosFactor_append]
    have hblk_fac : segPosFactor b.toSegs = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ b.pos.rise := by
      simp [PosBlock.toSegs, segPosFactor, hb.1, hneg]
    rw [hblk_fac]
    have hpos_rest : 0 < segPosFactor (blocksToSegs rest) := by
      -- Every factor in segPosFactor is > 0!
      clear ih hrest hneg hblk_fac
      induction (blocksToSegs rest) with
      | nil => simp [segPosFactor]
      | cons s ss ihs =>
        rcases s with ⟨_, c⟩
        simp only [segPosFactor]
        split_ifs <;> positivity
    rw [lg_mul (by positivity) hpos_rest, lg_mul (by norm_num) (by positivity),
      lg_one_half, lg_pow]
    have h32 : (b.pos.rise : ℝ) * lg (3 / 2 : ℝ) ≤ (b.pos.rise : ℝ) * (24 / 41 : ℝ) :=
      mul_le_mul_of_nonneg_left lg_three_halves_lt_24_41.le (Nat.cast_nonneg _)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Helper: sum of `(segTriv + segNtOdds)` over all `b.negTail` across `bs`. -/
private theorem blocksToSegs_split_odds (bs : List PosBlock) :
    (circuitOdds (segWord (blocksToSegs bs)) : ℝ) =
      (bs.map (fun b => (b.pos.rise : ℝ) + (b.triv : ℝ))).sum +
        (bs.map (fun b => ((segTriv b.negTail + segNtOdds b.negTail : ℕ) : ℝ))).sum ∧
    (blocksToSegs bs).length = bs.length + (bs.map (fun b => b.negTail.length)).sum := by
  induction bs with
  | nil => simp [blocksToSegs, segWord, circuitOdds]
  | cons b rest ih =>
    constructor
    · rw [blocksToSegs_cons, segWord_append, odds_append, odds_segWord]
      have h1 : segTriv b.toSegs + segNtOdds b.toSegs =
          b.pos.rise + b.triv + (segTriv b.negTail + segNtOdds b.negTail) := by
        simp [PosBlock.toSegs, segTriv_cons, segNtOdds_cons]; omega
      rw [h1]
      push_cast at ih ⊢
      simp only [List.map_cons, List.sum_cons]
      linarith [ih.1]
    · rw [blocksToSegs_cons, List.length_append, ih.2]
      simp only [PosBlock.toSegs, List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- **Pillar 1 Universal Flagship — Raney + Global-Balance `K`-Bound (ARBITRARY `r, q ≥ 1`, ARBITRARY Positions!):**
For ANY nontrivial Collatz cycle on ANY segmented word `w = segWord segs` with `r = segs.length`,
`q = segPosCount segs ≥ 1`, and ANY integer `C` with `2 * (q + 1) ≤ 2 ^ C`:
`(circuitOdds w : ℝ) ≤ raneyA r q * lg (cycleU w) + raneyB r q C`. -/
theorem raney_multi_perturbation_K_bound {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hx : x ≠ 1)
    (hpos : 0 < segPosCount segs) {C : ℕ} (hC : 2 * (segPosCount segs + 1) ≤ 2 ^ C) :
    (circuitOdds (segWord segs) : ℝ) ≤
      raneyA segs.length (segPosCount segs) * lg (cycleU (segWord segs)) +
        raneyB segs.length (segPosCount segs) C := by
  -- Step 1: Rotate segs so it starts with a positive-defect segment, then partition into PosBlocks
  obtain ⟨A0, n0, c0, rest0, hseg_eq, hc0⟩ := exists_first_pos_split segs hpos
  obtain ⟨y0, hy0, py0, hUy0, hKy0⟩ :=
    blocksToSegs_segWord_eq_of_rot (a := A0) (b := (n0, c0) :: rest0) (by rwa [← hseg_eq]) hx
  have hlen_rot0 : (((n0, c0) :: rest0) ++ A0).length = segs.length := by
    rw [hseg_eq, List.length_append, List.length_append, Nat.add_comm]
  have hq_rot0 : segPosCount (((n0, c0) :: rest0) ++ A0) = segPosCount segs := by
    rw [hseg_eq]; unfold segPosCount; rw [List.countP_append, List.countP_append, Nat.add_comm]
  obtain ⟨bs0, hbs0_ne, hbv0, hbs0_eq⟩ :=
    partition_into_posBlocks (rest0 ++ A0).length n0 c0 (rest0 ++ A0) le_rfl hc0
  have py_bs0 : CircuitPath y0 (segWord (blocksToSegs bs0)) y0 := by
    simpa [hbs0_eq, List.cons_append] using py0
  have hU_bs0 : cycleU (segWord (blocksToSegs bs0)) = cycleU (segWord segs) := by
    simpa [hbs0_eq, hseg_eq, List.cons_append] using hUy0
  have hK_bs0 : circuitOdds (segWord (blocksToSegs bs0)) = circuitOdds (segWord segs) := by
    simpa [hbs0_eq, hseg_eq, List.cons_append] using hKy0
  have hlen_bs0 : (blocksToSegs bs0).length = segs.length := by
    rw [hbs0_eq, ← hlen_rot0]; simp
  have hq_bs0 : bs0.length = segPosCount segs := by
    rw [← blocksToSegs_posCount hbv0, hbs0_eq, ← hq_rot0]; simp
  -- Step 2: Apply Raney's Lemma to `(shiftedWords bs0).map wordLogRatio` using global balance `3^K < 2^S`!
  set Gs0 := shiftedWords bs0
  have hGs0_len : Gs0.length = bs0.length := shiftedWords_length bs0
  have hGs0_ne : Gs0 ≠ [] := by intro h; rw [h] at hGs0_len; exact hbs0_ne (List.eq_nil_of_length_eq_zero hGs0_len.symm)
  have hys0_sum : (Gs0.map wordLogRatio).sum ≤ 0 := by
    rw [wordLogRatio_sum_eq_flatten]
    unfold wordLogRatio
    have hne_w0 : segWord (blocksToSegs bs0) ≠ [] := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b _ => simp [blocksToSegs, PosBlock.toSegs, segWord_cons]
    have hsign := closed_path_sign py_bs0 hne_w0
    have hK_gs : circuitOdds Gs0.flatten = circuitOdds (segWord (blocksToSegs bs0)) := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b rest =>
        simp only [Gs0, shiftedWords_flatten_eq, blocksToSegs_cons, PosBlock.toSegs,
          segWord_append, segWord_cons, show b.pos :: segWord b.negTail = [b.pos] ++ segWord b.negTail from rfl,
          odds_append, odds_ones, List.append_assoc]
        omega
    have hS_gs : circuitSteps Gs0.flatten = circuitSteps (segWord (blocksToSegs bs0)) := by
      cases bs0 with
      | nil => exact absurd rfl hbs0_ne
      | cons b rest =>
        simp only [Gs0, shiftedWords_flatten_eq, blocksToSegs_cons, PosBlock.toSegs,
          segWord_append, segWord_cons, show b.pos :: segWord b.negTail = [b.pos] ++ segWord b.negTail from rfl,
          steps_append, steps_ones, List.append_assoc]
        omega
    rw [hK_gs, hS_gs]
    have hltR : (3 : ℝ) ^ circuitOdds (segWord (blocksToSegs bs0)) /
        (2 : ℝ) ^ circuitSteps (segWord (blocksToSegs bs0)) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast hsign)
    have hlg := lg_lt_lg (by positivity) hltR
    rw [lg_one] at hlg; exact hlg.le
  obtain ⟨yp, ys, hy_eq, hys_ne, hran⟩ :=
    raney_cyclic_min_prefix (ys := Gs0.map wordLogRatio) (by simp [hGs0_ne]) hys0_sum
  -- Split bs0 at yp.length into b_p ++ b_s so that bs = b_s ++ b_p is Raney-rotated!
  set k := yp.length
  set b_p := bs0.take k
  set b_s := bs0.drop k
  have hbs0_split : bs0 = b_p ++ b_s := (List.take_append_drop k bs0).symm
  have hbp_len : b_p.length = k := by
    have hk_le : k ≤ bs0.length := by
      have := congrArg List.length hy_eq
      rw [List.length_map, List.length_append, hGs0_len] at this
      omega
    exact List.length_take_of_le hk_le
  have hbs_ne : b_s ≠ [] := by
    have hlt : k < bs0.length := by
      have := congrArg List.length hy_eq
      rw [List.length_map, List.length_append, hGs0_len] at this
      have : 0 < ys.length := List.length_pos_of_ne_nil hys_ne
      omega
    intro hnil
    have hld : b_s.length = bs0.length - k := List.length_drop
    rw [hnil] at hld; simp at hld; omega
  set bs := b_s ++ b_p
  have hbs_ne' : bs ≠ [] := by simp [bs, hbs_ne]
  have hbv : BlocksValid bs := fun b hb =>
    hbv0 b (by rw [hbs0_split]; simp only [bs, List.mem_append] at hb ⊢; exact hb.symm)
  have hrot_segs1 : blocksToSegs bs0 = blocksToSegs b_p ++ blocksToSegs b_s := by
    rw [hbs0_split, blocksToSegs_append]
  obtain ⟨y, hy, py, hUy, hKy⟩ := blocksToSegs_segWord_eq_of_rot (by rwa [hrot_segs1] at py_bs0) hy0
  have py_bs : CircuitPath y (segWord (blocksToSegs bs)) y := by
    simpa [bs, blocksToSegs_append] using py
  have hU_bs : cycleU (segWord (blocksToSegs bs)) = cycleU (segWord segs) := by
    rw [← hU_bs0]; simpa [bs, blocksToSegs_append, ← hrot_segs1] using hUy
  have hK_bs : circuitOdds (segWord (blocksToSegs bs)) = circuitOdds (segWord segs) := by
    rw [← hK_bs0]; simpa [bs, blocksToSegs_append, ← hrot_segs1] using hKy
  have hlen_bs : (blocksToSegs bs).length = segs.length := by
    rw [← hlen_bs0, hrot_segs1, blocksToSegs_append, List.length_append, List.length_append, Nat.add_comm]
  have hq_bs : bs.length = segPosCount segs := by
    rw [← hq_bs0, hbs0_split, List.length_append, List.length_append, Nat.add_comm]
  -- Transfer Raney property to `(shiftedWords bs).map wordLogRatio`!
  have hran_bs : ∀ u t : List ℝ, (shiftedWords bs).map wordLogRatio = u ++ t → t.sum ≤ 0 := by
    cases hb_p : b_p with
    | nil =>
      have hk0 : k = 0 := by rw [← hbp_len, hb_p]; rfl
      have hyp : yp = [] := List.eq_nil_of_length_eq_zero hk0
      have hys_eq : ys = Gs0.map wordLogRatio := by simpa [hyp] using hy_eq.symm
      have hbs_eq : bs = bs0 := by simp [bs, b_s, hb_p, hk0]
      intro u t hut
      exact hran u t (by rw [hyp, List.append_nil, hys_eq]; simpa [hbs_eq, Gs0] using hut)
    | cons p0 p_rest =>
      obtain ⟨G1, G2, hG1len, _, hG_ab, hG_ba⟩ :=
        shiftedWords_rotate (p0 :: p_rest) b_s (by simp) hbs_ne
      have hG_ab' : Gs0 = G1 ++ G2 := by simpa [Gs0, hbs0_split, hb_p] using hG_ab
      have hmap_eq : G1.map wordLogRatio ++ G2.map wordLogRatio = yp ++ ys := by
        rw [← List.map_append, ← hG_ab', hy_eq]
      have hlen_m : (G1.map wordLogRatio).length = yp.length := by
        rw [List.length_map, hG1len, ← hb_p, hbp_len]
      have ⟨h1eq, h2eq⟩ := List.append_inj hmap_eq hlen_m
      have hrot_map : (shiftedWords bs).map wordLogRatio = ys ++ yp := by
        have hba' : shiftedWords bs = G2 ++ G1 := by simpa [bs, hb_p] using hG_ba
        rw [hba', List.map_append, h1eq, h2eq]
      intro u t hut
      rw [hrot_map] at hut
      exact hran u t hut
  -- Step 3: Run `raney_blocks_inductive_bound` over the FULL list `bs = bs ++ []`!
  set L : ℝ := lg (cycleU (segWord segs))
  obtain ⟨hpos_sum, _, _, hpos_excess⟩ :=
    raney_blocks_inductive_bound py_bs hy hbv hbs_ne' (by rwa [hq_bs]) hran_bs bs [] (by simp)
  rw [hU_bs] at hpos_sum hpos_excess
  -- Step 4: Bound ALL negative segments across all `b.negTail` in `bs`!
  set E_log : ℝ := raneyS L C bs.length - (L + (C : ℝ))
  have hEnn : 0 ≤ E_log := by
    have hLpos : 0 < L := by
      have hne_s : segWord segs ≠ [] := by
        rw [hseg_eq]; simp [segWord_append, segWord_cons]
      have := lg_lt_lg (by norm_num) (cycleU_gt_one p hne_s); rwa [lg_one] at this
    have hC2 : 2 ≤ C := by
      by_contra hlt; have : C = 0 ∨ C = 1 := by omega
      rcases this with rfl | rfl <;> simp at hC <;> omega
    -- raneyS L C n >= raneyS L C 0 = L + C for all n!
    have hge : L + (C : ℝ) ≤ raneyS L C bs.length := by
      unfold raneyS
      have hpow : (1 : ℝ) ≤ (65 / 41 : ℝ) ^ bs.length := one_le_pow₀ (by norm_num)
      have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC2
      have hp : 0 < L + (C : ℝ) - 41 / 24 := by linarith
      nlinarith
    linarith
  have hneg_all :
      (bs.map (fun b => ((segTriv b.negTail + segNtOdds b.negTail : ℕ) : ℝ))).sum ≤
        ((3 / 2 : ℝ) * raneyS L C bs.length - 1 / 2) *
          (((bs.map (fun b => b.negTail.length)).sum : ℕ) : ℝ) := by
    have hrec_neg : ∀ bs1 bs2 : List PosBlock, bs = bs1 ++ bs2 →
        (bs1.map (fun b => ((segTriv b.negTail + segNtOdds b.negTail : ℕ) : ℝ))).sum ≤
          ((3 / 2 : ℝ) * raneyS L C bs.length - 1 / 2) *
            (((bs1.map (fun b => b.negTail.length)).sum : ℕ) : ℝ) := by
      intro bs1
      induction bs1 using List.reverseRecOn with
      | nil => intro _ _; simp
      | append_singleton bs1' b ih =>
        intro bs2 hbs_sp
        have hsp : bs = bs1' ++ (b :: bs2) := by simpa [List.append_assoc] using hbs_sp
        have hih := ih (b :: bs2) hsp
        -- Isolate b.negTail at the end of a rotation:
        -- segs_rot = (blocksToSegs bs2 ++ blocksToSegs bs1' ++ [(b.triv, b.pos)]) ++ b.negTail
        let P_b := blocksToSegs bs2 ++ blocksToSegs bs1' ++ [(b.triv, b.pos)]
        have hrot_b2 : blocksToSegs bs =
            (blocksToSegs bs1' ++ [(b.triv, b.pos)] ++ b.negTail) ++ blocksToSegs bs2 := by
          rw [hsp, blocksToSegs_append, blocksToSegs_cons, PosBlock.toSegs]
          simp [List.append_assoc]
        obtain ⟨y1, hy1, py1, hUy1, -⟩ :=
          blocksToSegs_segWord_eq_of_rot (by rwa [hrot_b2] at py_bs) hy
        have py_Pb : CircuitPath y1 (segWord (P_b ++ b.negTail)) y1 := by
          simpa [P_b, List.append_assoc] using py1
        have hU_Pb : cycleU (segWord (P_b ++ b.negTail)) = cycleU (segWord segs) := by
          rw [← hU_bs]
          have h1 : cycleU (segWord (P_b ++ b.negTail)) =
              cycleU (segWord ((blocksToSegs bs1' ++ [(b.triv, b.pos)] ++ b.negTail) ++ blocksToSegs bs2)) := by
            simpa [P_b, List.append_assoc] using hUy1
          rwa [← hrot_b2] at h1
        have hP_posCount : segPosCount P_b = bs.length := by
          have h1 : segPosCount (P_b ++ b.negTail) = segPosCount (blocksToSegs bs) := by
            rw [hrot_b2]; unfold segPosCount
            simp only [P_b, List.countP_append]; omega
          have hb_neg0 : segPosCount b.negTail = 0 := by
            unfold segPosCount; rw [List.countP_eq_zero]
            intro s hs; simp only [decide_eq_true_eq, not_lt]
            exact (hbv b (by rw [hsp]; simp)).2 s hs
          have h2 : segPosCount (P_b ++ b.negTail) = segPosCount P_b := by
            unfold segPosCount at hb_neg0 ⊢; rw [List.countP_append, hb_neg0, Nat.add_zero]
          rw [← h2, h1, blocksToSegs_posCount hbv]
        have hP_fac : segPosFactor P_b = segPosFactor (blocksToSegs bs) := by
          have hb_neg1 : segPosFactor b.negTail = 1 :=
            segPosFactor_nonpos (hbv b (by rw [hsp]; simp)).2
          have h1 : segPosFactor (blocksToSegs bs) =
              segPosFactor (blocksToSegs bs1') * segPosFactor [(b.triv, b.pos)] *
                segPosFactor b.negTail * segPosFactor (blocksToSegs bs2) := by
            rw [hrot_b2, segPosFactor_append, segPosFactor_append, segPosFactor_append]
          have h2 : segPosFactor P_b =
              segPosFactor (blocksToSegs bs2) * segPosFactor (blocksToSegs bs1') *
                segPosFactor [(b.triv, b.pos)] := by
            simp only [P_b, segPosFactor_append]
          rw [h1, h2, hb_neg1]; ring
        have hE_Pb : lg (segPosFactor P_b) ≤ E_log := by
          rw [hP_fac]
          exact (lg_segPosFactor_blocksToSegs hbv).trans hpos_excess
        have hnb := nonpos_seg_bound_of_posFactor py_Pb hy1
          (hbv b (by rw [hsp]; simp)).2
          (by rw [hP_posCount, hq_bs]; exact hC)
          (by rw [hP_posCount]; exact List.length_pos_of_ne_nil hbs_ne')
          hEnn hE_Pb
        dsimp only at hnb
        rw [hU_Pb] at hnb
        have hSE : L + (C : ℝ) + E_log = raneyS L C bs.length := by simp [E_log]
        rw [hSE] at hnb
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Nat.cast_add (m := (bs1'.map (fun b => b.negTail.length)).sum)]
        linarith
    exact hrec_neg bs [] (by simp)
  -- Step 5: Combine positive sum + negative sum and match closed-form `raneyA` & `raneyB`!
  obtain ⟨hKsplit, hLensplit⟩ := blocksToSegs_split_odds bs
  rw [hK_bs] at hKsplit
  rw [hlen_bs] at hLensplit
  have hneg_len : (bs.map (fun b => b.negTail.length)).sum = segs.length - segPosCount segs := by
    omega
  rw [hneg_len, hq_bs] at hneg_all
  rw [hq_bs, sum_raneyS] at hpos_sum
  have htotal : (circuitOdds (segWord segs) : ℝ) ≤
      (137 / 84 : ℝ) * ((41 / 24 : ℝ) * ((65 / 41 : ℝ) ^ segPosCount segs - 1) * (L + (C : ℝ) - 41 / 24) +
        (41 / 24 : ℝ) * (segPosCount segs : ℝ)) -
      (53 / 84 : ℝ) * (segPosCount segs : ℝ) +
      ((3 / 2 : ℝ) * raneyS L C (segPosCount segs) - 1 / 2) *
        ((segs.length - segPosCount segs : ℕ) : ℝ) := by
    linarith
  have hcf :
      (137 / 84 : ℝ) * ((41 / 24 : ℝ) * ((65 / 41 : ℝ) ^ segPosCount segs - 1) * (L + (C : ℝ) - 41 / 24) +
        (41 / 24 : ℝ) * (segPosCount segs : ℝ)) -
      (53 / 84 : ℝ) * (segPosCount segs : ℝ) +
      ((3 / 2 : ℝ) * raneyS L C (segPosCount segs) - 1 / 2) *
        ((segs.length - segPosCount segs : ℕ) : ℝ) =
      raneyA segs.length (segPosCount segs) * L + raneyB segs.length (segPosCount segs) C := by
    unfold raneyB raneyA raneyS
    ring
  linarith

/-- **Master Global-Balance Exclusion Criterion:**
If `1 ≤ q = segPosCount segs`, `2 * (q + 1) ≤ 2^C`, and `24 * raneyA r q + raneyB r q C < 79335`,
then NO nontrivial Collatz cycle exists on `segWord segs`! -/
theorem raney_multi_perturbation_no_cycle {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x)
    (hpos : 0 < segPosCount segs) {C : ℕ} (hC : 2 * (segPosCount segs + 1) ≤ 2 ^ C)
    (hcap : 24 * raneyA segs.length (segPosCount segs) + raneyB segs.length (segPosCount segs) C < 79335) :
    x = 1 := by
  by_contra hx
  have hne_s : segs ≠ [] := by intro h; subst h; simp [segPosCount] at hpos
  have ne_w : segWord segs ≠ [] := by
    cases segs with
    | nil => exact absurd rfl hne_s
    | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
  have hC2 : 2 ≤ C := by
    by_contra hlt; have : C = 0 ∨ C = 1 := by omega
    rcases this with rfl | rfl <;> simp at hC <;> omega
  have hlin := raney_multi_perturbation_K_bound p hx hpos hC
  exact master_two_regime_contradiction p ne_w hx
    (raneyA_nonneg _ _) (raneyB_nonneg hC2) hlin hcap

/-- Helper: `all_nonpos_no_cycle` directly for `segPosCount segs = 0`. -/
private theorem zero_pos_no_cycle {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ []) (h0 : segPosCount segs = 0) :
    x = 1 := by
  by_contra hx
  have hall : ∀ q ∈ segs, defectZ [q.2] ≤ 0 := by
    intro q hq
    have hmem := (List.countP_eq_zero.mp h0) q hq
    simp only [decide_eq_true_eq, not_lt] at hmem
    exact hmem
  have ne_w : segWord segs ≠ [] := by
    cases segs with
    | nil => exact absurd rfl hne
    | cons q _ => rcases q with ⟨n, c⟩; simp [segWord_cons]
  have hdef_le : defectZ (segWord segs) ≤ 0 := defectZ_segWord_nonpos segs hall
  have hcd := cycle_defect p ne_w
  have hDpos : (0 : ℤ) < cutDen (segWord segs) := by
    have hlt := closed_path_sign p ne_w
    have : 0 < cutDen (segWord segs) := by unfold cutDen; omega
    exact_mod_cast this
  have hx_pos : 0 < x := by
    cases w_eq : segWord segs with
    | nil => exact absurd w_eq ne_w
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
  linarith

/-- Monotonicity of `raneyA r q` and `raneyB r q C` in `r` and in `q ≤ r`. -/
private theorem raneyA_mono_r {r₁ r₂ q : ℕ} (h : r₁ ≤ r₂) : raneyA r₁ q ≤ raneyA r₂ q := by
  unfold raneyA
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right h q
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  nlinarith

private theorem raneyB_mono_r {r₁ r₂ q C : ℕ} (h : r₁ ≤ r₂) (hC : 2 ≤ C) :
    raneyB r₁ q C ≤ raneyB r₂ q C := by
  unfold raneyB
  have hA := raneyA_mono_r (q := q) h
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hsub : ((r₁ - q : ℕ) : ℝ) ≤ ((r₂ - q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right h q
  nlinarith

private theorem raneyA_step_q {r q : ℕ} (hq : q + 1 ≤ r) : raneyA r q ≤ raneyA r (q + 1) := by
  unfold raneyA
  have hsub : ((r - q : ℕ) : ℝ) = ((r - (q + 1) : ℕ) : ℝ) + 1 := by
    have : r - q = r - (q + 1) + 1 := by omega
    exact_mod_cast this
  rw [hsub, pow_succ']
  have hpow : (0 : ℝ) ≤ (65 / 41 : ℝ) ^ q := by positivity
  have hnn : (0 : ℝ) ≤ ((r - (q + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem raneyA_mono_q {r q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r) :
    raneyA r q₁ ≤ raneyA r q₂ := by
  induction h12 with
  | refl => exact le_rfl
  | @step q hle ih =>
    exact (ih (by omega)).trans (raneyA_step_q (by omega))

private theorem raneyB_mono_q {r q₁ q₂ C : ℕ} (h12 : q₁ ≤ q₂) (h2r : q₂ ≤ r) (hC : 2 ≤ C) :
    raneyB r q₁ C ≤ raneyB r q₂ C := by
  unfold raneyB
  have hA := raneyA_mono_q h12 h2r
  have hCr : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hq : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast h12
  have hsub1 : ((r - q₁ : ℕ) : ℝ) = (r : ℝ) - q₁ := by
    rw [Nat.cast_sub (h12.trans h2r)]
  have hsub2 : ((r - q₂ : ℕ) : ℝ) = (r : ℝ) - q₂ := by
    rw [Nat.cast_sub h2r]
  rw [hsub1, hsub2]
  nlinarith

private theorem segPosCount_le_length (segs : List (ℕ × Circuit)) :
    segPosCount segs ≤ segs.length :=
  List.countP_le_length

/-- **Pillar 1 Flagship — Complete Unconditional Closure of ALL `2^r` Sign Classes for EVERY `1 ≤ r ≤ 15`!**
Every nontrivial Collatz cycle has AT LEAST `16` nontrivial perturbations (`r ≥ 16`) — unconditionally
closing ALL `65,534` sign classes across `1 ≤ r ≤ 15` (including ALL `64/64` of `r = 6`,
ALL `128/128` of `r = 7`, ..., ALL `32,768/32,768` of `r = 15`) in ONE uniform proof! -/
theorem raney_all_sign_classes_no_cycle_le_15 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x)
    (hne : segs ≠ []) (hr : segs.length ≤ 15) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact zero_pos_no_cycle p hne h0
  · have hq_le_r : segPosCount segs ≤ segs.length := segPosCount_le_length segs
    have hC : 2 * (segPosCount segs + 1) ≤ 2 ^ 5 := by omega
    have hA_le : raneyA segs.length (segPosCount segs) ≤ raneyA 15 15 :=
      (raneyA_mono_q hq_le_r le_rfl).trans
        ((raneyA_mono_r hr).trans (raneyA_mono_q hr le_rfl))
    have hB_le : raneyB segs.length (segPosCount segs) 5 ≤ raneyB 15 15 5 :=
      (raneyB_mono_q hq_le_r le_rfl (by decide)).trans
        ((raneyB_mono_r hr (by decide)).trans (raneyB_mono_q hr le_rfl (by decide)))
    have h15 : 24 * raneyA 15 15 + raneyB 15 15 5 < 79335 := by
      unfold raneyB raneyA; norm_num
    exact raney_multi_perturbation_no_cycle p hpos hC (by linarith)

/-- **Pillar 1 Flagship — Complete `r = 6` Exclusion (ALL `64/64` Sign Classes, 100% Unconditional!):**
Closes all 4 previously open `r = 6` cyclic orbits (`+-+-+-`, `+++-+-`, `++-++-`, `+++++-`)
alongside Wave 17A's `47/64`, leaving ZERO open sign classes at `r = 6`. -/
theorem six_perturbation_no_cycle
    (n₀ n₁ n₂ n₃ n₄ n₅ k₀ l₀ k₁ l₁ k₂ l₂ k₃ l₃ k₄ l₄ k₅ l₅ x : ℕ)
    (p : CircuitPath x
      (ones n₀ ++ [⟨k₀, l₀⟩] ++ ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++
        ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩] ++ ones n₅ ++ [⟨k₅, l₅⟩]) x) :
    x = 1 := by
  let segs : List (ℕ × Circuit) :=
    [(n₀, ⟨k₀, l₀⟩), (n₁, ⟨k₁, l₁⟩), (n₂, ⟨k₂, l₂⟩), (n₃, ⟨k₃, l₃⟩), (n₄, ⟨k₄, l₄⟩), (n₅, ⟨k₅, l₅⟩)]
  have hseg : segWord segs =
      ones n₀ ++ [⟨k₀, l₀⟩] ++ ones n₁ ++ [⟨k₁, l₁⟩] ++ ones n₂ ++ [⟨k₂, l₂⟩] ++
        ones n₃ ++ [⟨k₃, l₃⟩] ++ ones n₄ ++ [⟨k₄, l₄⟩] ++ ones n₅ ++ [⟨k₅, l₅⟩] := by
    simp [segs, segWord_cons, segWord_nil, List.append_assoc]
  exact raney_all_sign_classes_no_cycle_le_15 (by rwa [hseg]) (by simp [segs]) (by simp [segs])

/-- Helper for fixed-`q` arbitrary-position exclusions: handles all `segPosCount segs ≤ q`. -/
private theorem raney_le_q_no_cycle {x q rMax C : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ rMax) (hq : segPosCount segs ≤ q) (hqr : q ≤ rMax)
    (hC2 : 2 ≤ C) (hC : 2 * (q + 1) ≤ 2 ^ C)
    (hcap : 24 * raneyA rMax q + raneyB rMax q C < 79335) : x = 1 := by
  rcases Nat.eq_zero_or_pos (segPosCount segs) with h0 | hpos
  · exact zero_pos_no_cycle p hne h0
  · have hC' : 2 * (segPosCount segs + 1) ≤ 2 ^ C := by omega
    have hA_le : raneyA segs.length (segPosCount segs) ≤ raneyA rMax q :=
      (raneyA_mono_r hr).trans (raneyA_mono_q hq hqr)
    have hB_le : raneyB segs.length (segPosCount segs) C ≤ raneyB rMax q C :=
      (raneyB_mono_r hr hC2).trans (raneyB_mono_q hq hqr hC2)
    exact raney_multi_perturbation_no_cycle p hpos hC' (by linarith)

/-- **Upgraded `q ≤ 1` Exclusion (`r ≤ 1326`, up from Wave 16C's `1292`):** -/
theorem single_pos_defect_no_cycle_le_1326 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 1326) (hq : segPosCount segs ≤ 1) : x = 1 :=
  raney_le_q_no_cycle (C := 2) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Upgraded Arbitrary-Position `q ≤ 2` Exclusion (`r ≤ 815`, up from Wave 16C's `512`):** -/
theorem two_pos_defect_no_cycle_le_815 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 815) (hq : segPosCount segs ≤ 2) : x = 1 :=
  raney_le_q_no_cycle (C := 3) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Pillar 1 Flagship — Arbitrary-Position `q ≤ 3` Exclusion (`r ≤ 519`, Separated OR Adjacent!):**
Directly overcomes Wave 16D's `separated_pos_defect_barrier` AND doubles Wave 17A's
adjacent-only `three_adj_pos_defect_no_cycle_le_260`! -/
theorem three_pos_defect_no_cycle_le_519 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 519) (hq : segPosCount segs ≤ 3) : x = 1 :=
  raney_le_q_no_cycle (C := 3) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Arbitrary-Position `q ≤ 4` Exclusion (`r ≤ 318`, `5.1×` Wave 17A's adjacent-only `62`):** -/
theorem four_pos_defect_no_cycle_le_318 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 318) (hq : segPosCount segs ≤ 4) : x = 1 :=
  raney_le_q_no_cycle (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Arbitrary-Position `q ≤ 5` Exclusion (`r ≤ 203`):** -/
theorem five_pos_defect_no_cycle_le_203 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 203) (hq : segPosCount segs ≤ 5) : x = 1 :=
  raney_le_q_no_cycle (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Arbitrary-Position `q ≤ 6` Exclusion (`r ≤ 130`):** -/
theorem six_pos_defect_no_cycle_le_130 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 130) (hq : segPosCount segs ≤ 6) : x = 1 :=
  raney_le_q_no_cycle (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Arbitrary-Position `q ≤ 7` Exclusion (`r ≤ 84`):** -/
theorem seven_pos_defect_no_cycle_le_84 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 84) (hq : segPosCount segs ≤ 7) : x = 1 :=
  raney_le_q_no_cycle (C := 4) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Arbitrary-Position `q ≤ 8` Exclusion (`r ≤ 54`):** -/
theorem eight_pos_defect_no_cycle_le_54 {x : ℕ} {segs : List (ℕ × Circuit)}
    (p : CircuitPath x (segWord segs) x) (hne : segs ≠ [])
    (hr : segs.length ≤ 54) (hq : segPosCount segs ≤ 8) : x = 1 :=
  raney_le_q_no_cycle (C := 5) p hne hr hq (by decide) (by decide) (by decide)
    (by unfold raneyB raneyA; norm_num)

/-- **Wave 16D Acceptance Test #2 Certificate (`3n + 5063` at `13601`, `(-, +, -, +, -, +)`):**
Certifies BOTH explicit `d = 1` entry points where `six_perturbation_no_cycle` breaks on
Wave 16D's real `3n + 5063` strictly alternating `r = 6` cycle:
1. Entry Point 1 (`block_start_defect_and_rise` at cut 0): `defectZ w < 2 * cutDen w` AND
   `(3 : ℤ)^0 * defectZ w < cutDen w * (2^3 - 2)`!
2. Entry Point 2 (`unconditional_cycle_K_ge`): `circuitOdds w = 14 < 79335`! -/
theorem countermodel_3n_plus_5063_d1_entry_points :
    let w : List Circuit := [⟨3, 3⟩, ⟨4, 1⟩, ⟨2, 2⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩]
    DPath 5063 13601 w 13601 ∧
      circuitOdds w = 14 ∧ circuitOdds w < 79335 ∧
      defectZ w < 2 * (cutDen w : ℤ) ∧
      (3 : ℤ) ^ 0 * defectZ w < (cutDen w : ℤ) * ((2 : ℤ) ^ 3 - 2) := by
  refine ⟨Collatz.Wave16D.alternating_six_cycle_3n_plus_5063.1, by decide, by decide, ?_, ?_⟩
  · decide
  · decide

/-- **Wave 16D Acceptance Test #2 Certificate (`3n + 47` at `25`, `(+, +, +, -, +, -)`):**
Certifies BOTH explicit `d = 1` entry points on Wave 16D's real `3n + 47` open-class `r = 6` cycle:
1. Entry Point 1 (`block_start_defect_and_rise` at cut 0): `defectZ w < 0 < 2 * cutDen w` AND
   `(3 : ℤ)^0 * defectZ w < cutDen w * (2^3 - 2)`!
2. Entry Point 2 (`unconditional_cycle_K_ge`): `circuitOdds w = 16 < 79335`! -/
theorem countermodel_3n_plus_47_d1_entry_points :
    let w : List Circuit := [⟨3, 2⟩, ⟨5, 1⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 4⟩]
    DPath 47 25 w 25 ∧
      circuitOdds w = 16 ∧ circuitOdds w < 79335 ∧
      defectZ w < 2 * (cutDen w : ℤ) ∧
      (3 : ℤ) ^ 0 * defectZ w < (cutDen w : ℤ) * ((2 : ℤ) ^ 3 - 2) := by
  refine ⟨Collatz.Wave16D.open_class_six_cycle_3n_plus_47.1, by decide, by decide, ?_, ?_⟩
  · decide
  · decide

end GlobalCouplingExclusion

/-! ## Section 3: Pillar 2 — Exact `(X, Y)` Invariants, Size-Based Closure & `q`-Pinning of Strip 1-Swaps -/

section StripOneSwapClosure

/-- **Unimodular Stern–Brocot Determinant on Flat Pairs:**
Every `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` satisfies `S(u) * K(v) = K(u) * S(v) + 1`. -/
theorem standardFlatPair_unimodular {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    circuitSteps u * circuitOdds v = circuitOdds u * circuitSteps v + 1 := by
  induction h with
  | base => decide
  | @left u v _ ih =>
    rw [odds_append, steps_append]; linarith
  | @right u v _ ih =>
    rw [odds_append, steps_append]; linarith

/-- Helper: minimum `odds` and `steps` along any `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`. -/
private theorem standardFlatPair_counts_ge {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih =>
    rw [odds_append, steps_append]; omega
  | @right u v _ ih =>
    rw [odds_append, steps_append]; omega

/-- **Exact Closed-Form Determinant on `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`:**
`cocycleDet u v = -6 * 2^(S(v) - 3) * 3^(K(u) - 1)`. -/
private theorem standardFlatPair_det_pair_exact {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    cocycleDet u v = -6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds u - 1) := by
  induction h with
  | base => decide
  | @left u v huv ih =>
    have ⟨_, _, _, hSv⟩ := standardFlatPair_counts_ge huv
    rw [cocycleDet_append_right, ih, steps_append,
      show circuitSteps u + circuitSteps v - 3 = circuitSteps u + (circuitSteps v - 3) by omega,
      pow_add]
    ring
  | @right u v huv ih =>
    have ⟨hKu, _, _, _⟩ := standardFlatPair_counts_ge huv
    rw [cocycleDet_append_left, ih, odds_append,
      show circuitOdds u + circuitOdds v - 1 = (circuitOdds u - 1) + circuitOdds v by omega,
      pow_add]
    ring

/-- **Exact `(X, Y)` Invariant (`u`-Form):**
For EVERY `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`,
`cocycleDet u (u ++ v) = -6 * 2^(S(u ++ v) - 3) * 3^(K(u) - 1)`. -/
theorem standardFlatPair_det_u_exact {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    cocycleDet u (u ++ v) =
      -6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * (3 : ℤ) ^ (circuitOdds u - 1) := by
  have ⟨_, _, _, hSv⟩ := standardFlatPair_counts_ge h
  rw [cocycleDet_append_right, standardFlatPair_det_pair_exact h, steps_append,
    show circuitSteps u + circuitSteps v - 3 = circuitSteps u + (circuitSteps v - 3) by omega,
    pow_add]
  ring

/-- **Exact `(X, Y)` Invariant (`v`-Form):**
For EVERY `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`,
`cocycleDet (u ++ v) v = -6 * 2^(S(v) - 3) * 3^(K(u ++ v) - 1)`. -/
theorem standardFlatPair_det_v_exact {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    cocycleDet (u ++ v) v =
      -6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) := by
  have ⟨hKu, _, _, _⟩ := standardFlatPair_counts_ge h
  rw [cocycleDet_append_left, standardFlatPair_det_pair_exact h, odds_append,
    show circuitOdds u + circuitOdds v - 1 = (circuitOdds u - 1) + circuitOdds v by omega,
    pow_add]
  ring

/-- **Exact `u`-Form and `v`-Form Integer Identities for ANY 1-Swap Christoffel Neighbour:**
Links `defectZ w₁ * cutDenZ u - defectZ u * cutDenZ w₀` and
`defectZ w₁ * cutDenZ v - defectZ v * cutDenZ w₀` directly to the explicit three-term S-unit
expressions with exact exponents `(S(w₀) - 3, K(u) - 1)` and `(S(v) - 3, K(w₀) - 1)`. -/
theorem one_swap_exact_u_v_identities {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    let w₁ := a ++ [c₂, c₁] ++ b
    let sgn : ℤ := if c₁ = ⟨1, 1⟩ then -1 else 1
    defectZ w₁ * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
      6 * sgn * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
        sgn * ((2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1))) ∧
    defectZ w₁ * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      6 * sgn * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v -
        sgn * ((2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1))) := by
  intro w₁ sgn
  have hjump := defectZ_adjacent_swap a b c₁ c₂
  rw [← heq] at hjump
  have hdet12 : cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] = -6 := by decide
  have hcd_swap : cocycleDet [c₁] [c₂] = 6 * sgn := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [sgn, ↓reduceIte, hdet12]; ring
    · simp only [sgn, show (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩ by decide, ↓reduceIte]
      rw [cocycleDet_skew, hdet12]; ring
  rw [hcd_swap] at hjump
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hdu : defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u =
      -6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * (3 : ℤ) ^ (circuitOdds u - 1) :=
    standardFlatPair_det_u_exact huv
  have hdv : defectZ (u ++ v) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      -6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) :=
    standardFlatPair_det_v_exact huv
  constructor
  · linear_combination cutDenZ u * hjump - hdu -
      6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * (3 : ℤ) ^ (circuitOdds u - 1) * hsgn2
  · linear_combination cutDenZ v * hjump + hdv +
      6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) * hsgn2

private theorem flat_defectZ_eq {w : List Circuit} (hw : FlatWord w) :
    defectZ w = 6 * (flatDefectWeight w : ℤ) :=
  flat_defect_pos_sum hw

/-- Helper: on any positive-sign flat word with `1 ≤ countTwoOne w`, `D ∣ defectZ w` implies a
nontrivial positive Collatz cycle `CircuitPath x w x` with `x ≠ 1`. -/
private theorem flat_cycle_of_cutDen_dvd_defectZ {w : List Circuit}
    (hw : FlatWord w) (hb : 1 ≤ countTwoOne w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w)
    (hdvd : (cutDen w : ℤ) ∣ defectZ w) :
    w ≠ [] ∧ ∃ x, x ≠ 1 ∧ CircuitPath x w x := by
  have hne : w ≠ [] := by
    intro hnil; subst hnil; simp [countTwoOne] at hb
  have hv : ValidWord w := Collatz.Wave15D.flat_valid hw
  have hDcast : (cutDen w : ℤ) = (2 : ℤ) ^ circuitSteps w - 3 ^ circuitOdds w := by
    unfold cutDen; rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hF_eq : (circuitFallSum w : ℤ) = defectZ w + 2 * (cutDen w : ℤ) := by
    unfold defectZ; rw [hDcast]; ring
  have hdvd_FZ : (cutDen w : ℤ) ∣ (circuitFallSum w : ℤ) := by
    rw [hF_eq]; exact dvd_add hdvd (dvd_mul_left _ _)
  have hdvd_F : cutDen w ∣ circuitFallSum w := Int.ofNat_dvd.mp hdvd_FZ
  obtain ⟨x, hp⟩ := (circuit_cycle_iff_cut_dvd hv hne hlt).mpr hdvd_F
  refine ⟨hne, x, ?_, hp⟩
  intro hx1
  subst hx1
  have hW0 : flatDefectWeight w = 0 := by
    have hdef := cycle_defect hp hne
    rw [flat_defectZ_eq hw] at hdef
    norm_num at hdef
    omega
  -- If flatDefectWeight w = 0 on a FlatWord, then countTwoOne w = 0!
  have hb0 : countTwoOne w = 0 := by
    clear hb hne hv hDcast hF_eq hdvd_FZ hdvd_F hp hlt hdvd
    induction w with
    | nil => rfl
    | cons c rest ih =>
      have hrest_f : FlatWord rest := fun c' hc' => hw c' (by simp [hc'])
      rcases hw c (by simp) with rfl | rfl
      · have hW : flatDefectWeight (⟨1, 1⟩ :: rest) = 4 * flatDefectWeight rest := by
          simp [flatDefectWeight]
        rw [hW] at hW0
        have hW0' : flatDefectWeight rest = 0 := by omega
        have hct := ih hrest_f hW0'
        unfold countTwoOne at hct ⊢
        rw [List.countP_cons]; simp [hct]
      · have hW : flatDefectWeight (⟨2, 1⟩ :: rest) =
            3 ^ circuitOdds rest + 8 * flatDefectWeight rest := by
          simp [flatDefectWeight]
        rw [hW] at hW0
        have : 0 < 3 ^ circuitOdds rest := by positivity
        omega
  omega

/-- **Pillar 2 Flagship — Unconditional Size-Based Closure of ALL Flat Words with `K ≤ 79,334`:**
Closes ALL 283 strip 1-swap Christoffel neighbours with `K ≤ 80` (including ALL 18 with
`gcd(D, W) > 1`!), ALL 364 exact 2-swap strip neighbours with `K ≤ 40`, AND EVERY `k`-swap flat
word with `1 ≤ countTwoOne w` and `K ≤ 79,334` — by pure structural size (`K ≥ 79,335`),
WITHOUT evaluating `F mod D` word by word! -/
theorem flat_word_not_dvd_defectZ_le_79334 {w : List Circuit}
    (hw : FlatWord w) (hb : 1 ≤ countTwoOne w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) (hK : circuitOdds w ≤ 79334) :
    ¬ ((cutDen w : ℤ) ∣ defectZ w) ∧ ¬ (cutDen w ∣ flatDefectWeight w) := by
  have h1 : ¬ ((cutDen w : ℤ) ∣ defectZ w) := by
    intro hdvd
    obtain ⟨hne, x, hx1, hp⟩ := flat_cycle_of_cutDen_dvd_defectZ hw hb hlt hdvd
    have hmin := (flat_word_no_cycle_unconditional_le_79334 hw hp hne hx1).1
    omega
  refine ⟨h1, fun hW => h1 ?_⟩
  rw [flat_defectZ_eq hw]
  exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hW) 6

/-- **Bařina `2^71` Size-Based Closure of ALL Flat Words with `K ≤ 72,057,431,990`:**
Under `RawFloor 71`, NO positive-sign flat word (1-swap, 2-swap, or arbitrary!) with
`1 ≤ countTwoOne w` and `K ≤ 72,057,431,990` satisfies `cutDen w ∣ defectZ w` or
`cutDen w ∣ flatDefectWeight w`. -/
theorem flat_word_not_dvd_defectZ_of_barina (h71 : RawFloor 71) {w : List Circuit}
    (hw : FlatWord w) (hb : 1 ≤ countTwoOne w)
    (hlt : 3 ^ circuitOdds w < 2 ^ circuitSteps w) (hK : circuitOdds w ≤ 72057431990) :
    ¬ ((cutDen w : ℤ) ∣ defectZ w) ∧ ¬ (cutDen w ∣ flatDefectWeight w) := by
  have h1 : ¬ ((cutDen w : ℤ) ∣ defectZ w) := by
    intro hdvd
    obtain ⟨hne, x, hx1, hp⟩ := flat_cycle_of_cutDen_dvd_defectZ hw hb hlt hdvd
    have hmin := (flat_word_no_cycle_of_barina h71 hw hp hne hx1).1
    omega
  refine ⟨h1, fun hW => h1 ?_⟩
  rw [flat_defectZ_eq hw]
  exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hW) 6

private theorem flatWord_of_standardPair {u v : List Circuit}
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

private theorem flatWord_of_one_swap {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩)) :
    FlatWord (a ++ [c₂, c₁] ++ b) ∧ 1 ≤ countTwoOne (a ++ [c₂, c₁] ++ b) ∧
      circuitOdds (a ++ [c₂, c₁] ++ b) = circuitOdds (u ++ v) ∧
      circuitSteps (a ++ [c₂, c₁] ++ b) = circuitSteps (u ++ v) := by
  have hfw0 := flatWord_of_standardPair huv
  rw [heq] at hfw0
  have hfw1 : FlatWord (a ++ [c₂, c₁] ++ b) := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (ha | rfl | rfl) | hb
    · exact hfw0 c (by simp [ha])
    · rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact hfw0 c (by simp [hb])
  have hb1 : 1 ≤ countTwoOne (a ++ [c₂, c₁] ++ b) := by
    unfold countTwoOne
    rw [List.countP_append, List.countP_append, List.countP_cons, List.countP_cons, List.countP_nil]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  have hK : circuitOdds (a ++ [c₂, c₁] ++ b) = circuitOdds (u ++ v) := by
    rw [heq]; simp only [odds_append]; simp [circuitOdds]; omega
  have hS : circuitSteps (a ++ [c₂, c₁] ++ b) = circuitSteps (u ++ v) := by
    rw [heq]; simp only [steps_append]; simp [circuitSteps]; omega
  exact ⟨hfw1, hb1, hK, hS⟩

/-- **Unconditional Strip 1-Swap Christoffel Exclusion (`K ≤ 79,334`, Including All Rotations & Powers):**
Directly closes ALL 283 strip 1-swap neighbours with `K ≤ 80` (all 18 with `gcd(D, W) > 1` included!)
and ALL 1-swap Christoffel flat neighbours with `K ≤ 79,334` — zero `F mod D` word evaluation! -/
theorem strip_one_swap_no_cycle_le_79334 {u v a b a' b' : List Circuit} {c₁ c₂ : Circuit}
    {r x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hK : circuitOdds (u ++ v) ≤ 79334)
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b') (hr : 1 ≤ r)
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  obtain ⟨hfw1, hb1, hK1, _⟩ := flatWord_of_one_swap huv heq hswap
  have hfw_rot : FlatWord (b' ++ a') := Collatz.Wave15D.flat_rotate (hrot ▸ hfw1)
  have hv_rot : ValidWord (b' ++ a') := Collatz.Wave15D.flat_valid hfw_rot
  have hne_rot : b' ++ a' ≠ [] := by
    intro hnil
    have : circuitOdds (b' ++ a') = 0 := by rw [hnil]; rfl
    have hK_eq : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    have ⟨hKu, _, hKv, _⟩ := standardFlatPair_counts_ge huv
    rw [hK_eq, odds_append] at this; omega
  obtain ⟨hlt_rot, hdvd_rot, -⟩ := power_cycle_descends hr hv_rot hne_rot hp
  have hb_rot : 1 ≤ countTwoOne (b' ++ a') := by
    have : countTwoOne (b' ++ a') = countTwoOne (a ++ [c₂, c₁] ++ b) := by
      rw [hrot, Collatz.Wave15D.countTwoOne_append, Collatz.Wave15D.countTwoOne_append, Nat.add_comm]
    omega
  have hK_rot : circuitOdds (b' ++ a') ≤ 79334 := by
    have : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    omega
  exact (flat_word_not_dvd_defectZ_le_79334 hfw_rot hb_rot hlt_rot hK_rot).1 hdvd_rot

/-- **Bařina `2^71` Strip 1-Swap Christoffel Exclusion (`K ≤ 72,057,431,990`):** -/
theorem strip_one_swap_no_cycle_of_barina (h71 : RawFloor 71)
    {u v a b a' b' : List Circuit} {c₁ c₂ : Circuit}
    {r x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hK : circuitOdds (u ++ v) ≤ 72057431990)
    (hrot : a ++ [c₂, c₁] ++ b = a' ++ b') (hr : 1 ≤ r)
    (hp : CircuitPath x (wordPow (b' ++ a') r) x) : False := by
  obtain ⟨hfw1, hb1, hK1, _⟩ := flatWord_of_one_swap huv heq hswap
  have hfw_rot : FlatWord (b' ++ a') := Collatz.Wave15D.flat_rotate (hrot ▸ hfw1)
  have hv_rot : ValidWord (b' ++ a') := Collatz.Wave15D.flat_valid hfw_rot
  have hne_rot : b' ++ a' ≠ [] := by
    intro hnil
    have : circuitOdds (b' ++ a') = 0 := by rw [hnil]; rfl
    have hK_eq : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    have ⟨hKu, _, hKv, _⟩ := standardFlatPair_counts_ge huv
    rw [hK_eq, odds_append] at this; omega
  obtain ⟨hlt_rot, hdvd_rot, -⟩ := power_cycle_descends hr hv_rot hne_rot hp
  have hb_rot : 1 ≤ countTwoOne (b' ++ a') := by
    have : countTwoOne (b' ++ a') = countTwoOne (a ++ [c₂, c₁] ++ b) := by
      rw [hrot, Collatz.Wave15D.countTwoOne_append, Collatz.Wave15D.countTwoOne_append, Nat.add_comm]
    omega
  have hK_rot : circuitOdds (b' ++ a') ≤ 72057431990 := by
    have : circuitOdds (b' ++ a') = circuitOdds (u ++ v) := by
      rw [← hK1, hrot, odds_append, odds_append, Nat.add_comm]
    omega
  exact (flat_word_not_dvd_defectZ_of_barina h71 hfw_rot hb_rot hlt_rot hK_rot).1 hdvd_rot

private theorem mem_two_one_right_of_standardPair {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : (⟨2, 1⟩ : Circuit) ∈ v := by
  induction h with
  | base => simp
  | left _ ih => exact List.mem_append.mpr (Or.inr ih)
  | right _ ih => exact ih

private theorem flatDefectWeight_pos_of_mem_two_one {v : List Circuit}
    (hfv : FlatWord v) (hmem : (⟨2, 1⟩ : Circuit) ∈ v) : 0 < flatDefectWeight v := by
  induction v with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [flatDefectWeight]
    · rcases hfv c (by simp) with rfl | rfl
      · simp [flatDefectWeight]; exact ih (fun c' hc' => hfv c' (by simp [hc'])) hrest
      · simp [flatDefectWeight]

/-- **Exact `q`-Pinning on `one_swap_sunit_three_term`:**
On ANY closed Collatz cycle `CircuitPath x w₁ x` on a 1-swap Christoffel neighbour `w₁`,
the cofactor `q` in the `u`-form (and `q_v` in the dual `v`-form) is NOT free — it is
EXACTLY pinned by the cycle valley `x`:
  `6 * sgn * q = (x - 1) * cutDenZ u - defectZ u`,
  `6 * sgn * q_v = (x - 1) * cutDenZ v - defectZ v`.
Moreover, whenever `cutDenZ v < 0`, `q_v ≠ 0` and `6 * |q_v| ≥ (x - 1) * |cutDenZ v|`. -/
theorem one_swap_cycle_q_pinning {u v a b : List Circuit} {c₁ c₂ : Circuit} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hp : CircuitPath x (a ++ [c₂, c₁] ++ b) x) :
    let sgn : ℤ := if c₁ = ⟨1, 1⟩ then -1 else 1
    let D : ℤ := cutDenZ (u ++ v)
    ∃ q q_v : ℤ,
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
        sgn * ((2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) = q * D ∧
      (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v -
        sgn * ((2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1)) = q_v * D ∧
      6 * sgn * q = ((x : ℤ) - 1) * cutDenZ u - defectZ u ∧
      6 * sgn * q_v = ((x : ℤ) - 1) * cutDenZ v - defectZ v ∧
      (cutDenZ v < 0 → q_v ≠ 0 ∧ ((x : ℤ) - 1) * (-cutDenZ v) ≤ 6 * |q_v|) := by
  intro sgn D
  let w₁ := a ++ [c₂, c₁] ++ b
  obtain ⟨hfw1, hb1, hK1, hS1⟩ := flatWord_of_one_swap huv heq hswap
  have hne : w₁ ≠ [] := by simp [w₁]
  have hlt1 := closed_path_sign hp hne
  have hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK1, ← hS1]
  have hDpos : (0 : ℤ) < D := by
    unfold D cutDenZ; exact_mod_cast (show 0 < (2 : ℤ) ^ circuitSteps (u ++ v) - 3 ^ circuitOdds (u ++ v) by
      have : (3 : ℤ) ^ circuitOdds (u ++ v) < (2 : ℤ) ^ circuitSteps (u ++ v) := by exact_mod_cast hlt
      linarith)
  have hDcast : (cutDen w₁ : ℤ) = D := by
    unfold cutDen D cutDenZ
    rw [hK1, hS1, Nat.cast_sub hlt.le]; push_cast; rfl
  have hdef_cyc := cycle_defect hp hne
  rw [hDcast] at hdef_cyc
  obtain ⟨hid_u, hid_v⟩ := one_swap_exact_u_v_identities huv heq hswap
  have hfw_u_v := Collatz.Wave15D.flat_append_iff.mp (flatWord_of_standardPair huv)
  have hdef_u_6 : 6 ∣ defectZ u := by rw [flat_defectZ_eq hfw_u_v.1]; exact dvd_mul_right _ _
  have hdef_v_6 : 6 ∣ defectZ v := by rw [flat_defectZ_eq hfw_u_v.2]; exact dvd_mul_right _ _
  have hx_ge1_nat : 1 ≤ x := by
    cases hw_eq : (a ++ [c₂, c₁] ++ b) with
    | nil => exact absurd hw_eq hne
    | cons c rest =>
      rw [hw_eq] at hp
      cases hp with
      | cons fc _ =>
        obtain ⟨hk, -, h2k, -⟩ := circuit_fits_rise_bound fc
        have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
        omega
  have hdef1_6 : 6 ∣ defectZ w₁ := by rw [flat_defectZ_eq hfw1]; exact dvd_mul_right _ _
  have hcop6 : IsCoprime (6 : ℤ) D := by
    have hKpos : 0 < circuitOdds (u ++ v) := by
      have ⟨hKu, _, _, _⟩ := standardFlatPair_counts_ge huv; rw [odds_append]; omega
    have hSpos : 0 < circuitSteps (u ++ v) := by
      have ⟨_, hSu, _, _⟩ := standardFlatPair_counts_ge huv; rw [steps_append]; omega
    have hcop23 : IsCoprime D (2 ^ 1 * 3 ^ 1) := by
      -- D = 2^S - 3^K is odd and coprime to 3
      have h23 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
      have h2 : IsCoprime D 2 := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hSpos.ne'
        have e : D = -(3 ^ circuitOdds (u ++ v)) + 2 * 2 ^ s := by
          unfold D cutDenZ; rw [hs, pow_succ]; ring
        rw [e]; exact ((h23.pow_left (m := circuitOdds (u ++ v))).neg_left).add_mul_left_left _
      have h3 : IsCoprime D 3 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
        have e : D = 2 ^ circuitSteps (u ++ v) + 3 * (-(3 ^ k)) := by
          unfold D cutDenZ; rw [hk, pow_succ]; ring
        rw [e]; exact (h23.symm.pow_left (m := circuitSteps (u ++ v))).add_mul_left_left _
      simpa using h2.mul_right h3
    have : IsCoprime D 6 := by simpa using hcop23
    exact this.symm
  have hx6 : (6 : ℤ) ∣ (x : ℤ) - 1 := by
    have : (6 : ℤ) ∣ D * ((x : ℤ) - 1) := by rw [hdef_cyc]; exact hdef1_6
    exact hcop6.dvd_of_dvd_mul_left this
  obtain ⟨qu, hqu⟩ : 6 ∣ ((x : ℤ) - 1) * cutDenZ u - defectZ u :=
    dvd_sub (dvd_mul_of_dvd_left hx6 _) hdef_u_6
  obtain ⟨qv, hqv⟩ : 6 ∣ ((x : ℤ) - 1) * cutDenZ v - defectZ v :=
    dvd_sub (dvd_mul_of_dvd_left hx6 _) hdef_v_6
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  refine ⟨sgn * qu, sgn * qv, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : 6 * sgn * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
        sgn * ((2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1))) =
        6 * sgn * (sgn * qu * D) := by
      calc _ = defectZ w₁ * cutDenZ u - defectZ u * D := hid_u.symm
        _ = D * ((x : ℤ) - 1) * cutDenZ u - defectZ u * D := by rw [← hdef_cyc]
        _ = D * (((x : ℤ) - 1) * cutDenZ u - defectZ u) := by ring
        _ = D * (6 * qu) := by rw [hqu]
        _ = 6 * (sgn * sgn) * qu * D := by rw [hsgn2]; ring
        _ = 6 * sgn * (sgn * qu * D) := by ring
    have h6s : (6 * sgn : ℤ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    exact mul_left_cancel₀ h6s hmul
  · have hmul : 6 * sgn * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ v -
        sgn * ((2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1))) =
        6 * sgn * (sgn * qv * D) := by
      calc _ = defectZ w₁ * cutDenZ v - defectZ v * D := hid_v.symm
        _ = D * ((x : ℤ) - 1) * cutDenZ v - defectZ v * D := by rw [← hdef_cyc]
        _ = D * (((x : ℤ) - 1) * cutDenZ v - defectZ v) := by ring
        _ = D * (6 * qv) := by rw [hqv]
        _ = 6 * (sgn * sgn) * qv * D := by rw [hsgn2]; ring
        _ = 6 * sgn * (sgn * qv * D) := by ring
    have h6s : (6 * sgn : ℤ) ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    exact mul_left_cancel₀ h6s hmul
  · calc 6 * sgn * (sgn * qu) = 6 * (sgn * sgn) * qu := by ring
      _ = 6 * qu := by rw [hsgn2]; ring
      _ = ((x : ℤ) - 1) * cutDenZ u - defectZ u := hqu.symm
  · calc 6 * sgn * (sgn * qv) = 6 * (sgn * sgn) * qv := by ring
      _ = 6 * qv := by rw [hsgn2]; ring
      _ = ((x : ℤ) - 1) * cutDenZ v - defectZ v := hqv.symm
  · intro hDv_neg
    -- v contains (2, 1), so defectZ v >= 6 > 0!
    have hv_def_pos : 0 < defectZ v := by
      have h21_v : (⟨2, 1⟩ : Circuit) ∈ v := mem_two_one_right_of_standardPair huv
      rw [flat_defectZ_eq hfw_u_v.2]
      have hW_pos : 0 < flatDefectWeight v := flatDefectWeight_pos_of_mem_two_one hfw_u_v.2 h21_v
      omega
    have hx_ge1 : (1 : ℤ) ≤ (x : ℤ) := by omega
    have hqv_neg : 6 * qv < 0 := by
      have hmul_np : ((x : ℤ) - 1) * cutDenZ v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hDv_neg.le
      linarith
    have habs_s : |sgn * qv| = |qv| := by
      rw [abs_mul]; dsimp only [sgn]; split_ifs <;> simp
    have h6abs : 6 * |sgn * qv| = ((x : ℤ) - 1) * (-cutDenZ v) + defectZ v := by
      rw [habs_s, abs_of_neg (by omega : qv < 0)]; linarith
    refine ⟨?_, by linarith⟩
    intro h0
    rw [h0] at h6abs; simp at h6abs
    have hmul_nn : 0 ≤ ((x : ℤ) - 1) * (-cutDenZ v) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Helper: negative-side linear-form bound `3^K - 2^S ≥ 2^S * (K log 3 - S log 2)` when `2^S < 3^K`. -/
private theorem neg_side_exp_bound {S K : ℕ} {ε : ℝ}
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

/-- **Pillar 2 Flagship — ALL-`K` `StripFlat` 1-Swap Size Obstruction (`cutDenZ v < 0`):**
On ANY `StripFlat` 1-swap neighbour `w₁ = a ++ [c₂, c₁] ++ b` of ANY Christoffel flat word
`w₀ = u ++ v = a ++ [c₁, c₂] ++ b` with `3^{K(w₀)} < 2^{S(w₀)}` and `2^{S(v)} < 3^{K(v)}`:
1. Pure integer bound (ZERO cycle hypothesis, ALL `K` to `∞`!):
   `4 * (16 * countTwoOne w₁ - 8) * (3^{K(v)} - 2^{S(v)}) < 27 * 2^{S(v)}`.
2. Coupled with T13's `1/(82 K_v)` window (`K(v) ≤ 10^105`):
   `64 * countTwoOne w₁ < 2214 * circuitOdds v + 32` (`K(v) > 0.0119 K`!).
3. Coupled with all-height Padé `1 / K_v^9` (ALL `K` to `∞`!):
   `64 * countTwoOne w₁ < 27 * (circuitOdds v)^9 + 32`. -/
theorem strip_flat_one_swap_neg_Dv_size_bound {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    let w₁ := a ++ [c₂, c₁] ++ b
    4 * (16 * countTwoOne w₁ - 8) * (3 ^ circuitOdds v - 2 ^ circuitSteps v) <
        27 * 2 ^ circuitSteps v ∧
      (circuitOdds v ≤ 10 ^ 105 → 64 * countTwoOne w₁ < 2214 * circuitOdds v + 32) ∧
      64 * countTwoOne w₁ < 27 * (circuitOdds v) ^ 9 + 32 := by
  intro w₁
  obtain ⟨hfw1, hb1, hK1, hS1⟩ := flatWord_of_one_swap huv heq hswap
  have ⟨_, _, hKv2, hSv3⟩ := standardFlatPair_counts_ge huv
  have ⟨hKu1, _, _, _⟩ := standardFlatPair_counts_ge huv
  -- 1. Pure integer bound from `one_swap_exact_u_v_identities` + `strip_flat_defect_band`!
  obtain ⟨_, hid_v⟩ := one_swap_exact_u_v_identities huv heq hswap
  have hfw_v := (Collatz.Wave15D.flat_append_iff.mp (flatWord_of_standardPair huv)).2
  have hdv_nn : 0 ≤ defectZ v := by rw [flat_defectZ_eq hfw_v]; positivity
  have hDw_pos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ; have : (3 : ℤ) ^ circuitOdds (u ++ v) < (2 : ℤ) ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
    linarith
  have hDv_abs : -cutDenZ v = ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℤ) := by
    unfold cutDenZ; rw [Nat.cast_sub hlt_v.le]; push_cast; ring
  have hDv_pos : 0 < -cutDenZ v := by
    rw [hDv_abs]; exact_mod_cast (show 0 < 3 ^ circuitOdds v - 2 ^ circuitSteps v by omega)
  have hdw1_eq : defectZ w₁ = 6 * (flatDefectWeight w₁ : ℤ) := flat_defectZ_eq hfw1
  have hband := (strip_flat_defect_band hsf).1 hb1
  rw [hK1] at hband
  have hbandZ : (16 : ℤ) * (countTwoOne w₁ : ℤ) * 3 ^ circuitOdds (u ++ v) < 27 * defectZ w₁ := by
    rw [hdw1_eq]; exact_mod_cast hband
  -- Prefix `a` of `w₁` satisfies `StripSig`: `3 * 2^{S(a)} ≤ 4 * 3^{K(a)}`!
  have ha_strip : 3 * 2 ^ circuitSteps a ≤ 4 * 3 ^ circuitOdds a :=
    (hsf.2 a ([c₂, c₁] ++ b) (by simp)).2
  have hKab : circuitOdds a + circuitOdds b + 3 = circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [circuitOdds] <;> omega
  have hSaKb : 3 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * 27 ≤
      4 * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have h1 : 3 * (2 : ℤ) ^ circuitSteps a ≤ 4 * (3 : ℤ) ^ circuitOdds a := by exact_mod_cast ha_strip
    have h2 : (3 : ℤ) ^ circuitOdds (u ++ v) =
        (3 : ℤ) ^ circuitOdds a * 3 ^ circuitOdds b * 27 := by
      rw [← hKab, pow_add, pow_add]; norm_num
    rw [h2]
    have h3b : (0 : ℤ) ≤ 3 ^ circuitOdds b := by positivity
    nlinarith
  -- From hid_v: defectZ w₁ * (-cutDenZ v) + defectZ v * cutDenZ (u ++ v)
  --           = 6 * sgn * 2^Sa * 3^Kb * (-cutDenZ v) + 6 * 2^(Sv - 3) * 3^(K - 1)
  have hsgn_le : ∀ s : ℤ, (s = -1 ∨ s = 1) →
      s * ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v)) ≤
        (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v) := by
    intro s hs; rcases hs with rfl | rfl
    · have : 0 ≤ (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v) := by positivity
      linarith
    · linarith
  have hsgn_cases : (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = -1 ∨
      (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = 1 := by split_ifs <;> simp
  have hsgn2 : (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) * (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = 1 := by
    split_ifs <;> norm_num
  have hkey_Z : defectZ w₁ * (-cutDenZ v) ≤
      6 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v) +
        6 * (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1) := by
    have h1 : defectZ w₁ * (-cutDenZ v) + defectZ v * cutDenZ (u ++ v) =
        6 * (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) *
          ((2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v)) +
        6 * (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1) := by
      linear_combination -hid_v +
        6 * (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1) * hsgn2
    have hdvD : 0 ≤ defectZ v * cutDenZ (u ++ v) := mul_nonneg hdv_nn hDw_pos.le
    have hs_ub := hsgn_le _ hsgn_cases
    linarith
  -- Multiply by 27 * 4 = 108 to clear all denominators cleanly in ℤ!
  have h2Sv : (2 : ℤ) ^ circuitSteps v = 8 * (2 : ℤ) ^ (circuitSteps v - 3) := by
    have : circuitSteps v = 3 + (circuitSteps v - 3) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have h3Kw : (3 : ℤ) ^ circuitOdds (u ++ v) = 3 * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) := by
    have hKw1 : 1 ≤ circuitOdds (u ++ v) := by rw [odds_append]; omega
    have : circuitOdds (u ++ v) = 1 + (circuitOdds (u ++ v) - 1) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have hmain_Z :
      (4 * (16 * (countTwoOne w₁ : ℤ) - 8) * (-cutDenZ v)) * (3 : ℤ) ^ circuitOdds (u ++ v) <
        (27 * (2 : ℤ) ^ circuitSteps v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have hmul_band : 16 * (countTwoOne w₁ : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) <
        27 * (defectZ w₁ * (-cutDenZ v)) := by
      have := mul_lt_mul_of_pos_right hbandZ hDv_pos
      linarith
    have hmul_key := mul_le_mul_of_nonneg_left hkey_Z (by norm_num : (0 : ℤ) ≤ 27)
    have hmul_Sa : 27 * (6 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * (-cutDenZ v)) ≤
        8 * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) := by
      have := mul_le_mul_of_nonneg_right hSaKb hDv_pos.le
      linarith
    have hterm_v : 4 * (27 * (6 * (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1))) =
        27 * (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      rw [h2Sv, h3Kw]; ring
    linarith
  have hmain_Z2 : 4 * (16 * (countTwoOne w₁ : ℤ) - 8) * (-cutDenZ v) < 27 * (2 : ℤ) ^ circuitSteps v :=
    lt_of_mul_lt_mul_right hmain_Z (by positivity)
  have h8_le : 8 ≤ 16 * countTwoOne w₁ := by
    have : 1 ≤ countTwoOne w₁ := hb1
    omega
  have hmain_nat : 4 * (16 * countTwoOne w₁ - 8) * (3 ^ circuitOdds v - 2 ^ circuitSteps v) <
      27 * 2 ^ circuitSteps v := by
    rw [hDv_abs] at hmain_Z2
    have hsub : ((16 * countTwoOne w₁ - 8 : ℕ) : ℤ) = 16 * (countTwoOne w₁ : ℤ) - 8 := by
      rw [Nat.cast_sub h8_le]; push_cast; rfl
    rw [← hsub] at hmain_Z2
    exact_mod_cast hmain_Z2
  have hmain_R : (4 * (16 * (countTwoOne w₁ : ℝ) - 8)) * ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℝ) <
      27 * (2 : ℝ) ^ circuitSteps v := by
    have hsub : ((16 * countTwoOne w₁ - 8 : ℕ) : ℝ) = 16 * (countTwoOne w₁ : ℝ) - 8 := by
      rw [Nat.cast_sub h8_le]; push_cast; rfl
    have hr : (4 * ((16 * countTwoOne w₁ - 8 : ℕ) : ℝ)) *
        ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℝ) < 27 * (2 : ℝ) ^ circuitSteps v := by
      exact_mod_cast hmain_nat
    rwa [hsub] at hr
  have hgap_pos : (0 : ℝ) < (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
    have hltR : (2 : ℝ) ^ circuitSteps v < (3 : ℝ) ^ circuitOdds v := by exact_mod_cast hlt_v
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have habs_eq : |(circuitSteps v : ℝ) * Real.log 2 - (circuitOdds v : ℝ) * Real.log 3| =
      (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [abs_of_neg (by linarith)]; ring
  refine ⟨hmain_nat, ?_, ?_⟩
  · -- 2. T13 1/(82 K_v) window (`K_v ≤ 10^105`)
    intro hKv_max
    have hwin := two_log_window_sharp_nat (circuitSteps v) (circuitOdds v) (by omega) hKv_max
    rw [habs_eq] at hwin
    have hexp := neg_side_exp_bound hlt_v hwin
    have hcoef_pos : (0 : ℝ) < 4 * (16 * (countTwoOne w₁ : ℝ) - 8) := by
      have : (1 : ℝ) ≤ countTwoOne w₁ := by exact_mod_cast hb1
      linarith
    have hchain : (4 * (16 * (countTwoOne w₁ : ℝ) - 8)) *
        ((1 / (82 * (circuitOdds v : ℝ))) * (2 : ℝ) ^ circuitSteps v) <
        27 * (2 : ℝ) ^ circuitSteps v :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
    have hcancel : (4 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (82 * (circuitOdds v : ℝ))) < 27 := by
      have h1 : ((4 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (82 * (circuitOdds v : ℝ)))) *
          (2 : ℝ) ^ circuitSteps v < 27 * (2 : ℝ) ^ circuitSteps v := by linarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hKvR : (0 : ℝ) < 82 * (circuitOdds v : ℝ) := by
      have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
      positivity
    have hfin : 64 * (countTwoOne w₁ : ℝ) < 2214 * (circuitOdds v : ℝ) + 32 := by
      have hm := mul_lt_mul_of_pos_right hcancel hKvR
      rw [mul_assoc, one_div_mul_cancel hKvR.ne', mul_one] at hm
      linarith
    exact_mod_cast hfin
  · -- 3. All-height Padé `1 / K_v^9` (ALL `K_v ≥ 2` to `∞`!)
    have hpade := two_log_power_bound_nine_of_two_le (circuitSteps v) (circuitOdds v) hKv2
    rw [habs_eq] at hpade
    have hexp := neg_side_exp_bound hlt_v hpade
    have hcoef_pos : (0 : ℝ) < 4 * (16 * (countTwoOne w₁ : ℝ) - 8) := by
      have : (1 : ℝ) ≤ countTwoOne w₁ := by exact_mod_cast hb1
      linarith
    have hchain : (4 * (16 * (countTwoOne w₁ : ℝ) - 8)) *
        ((1 / (circuitOdds v : ℝ) ^ 9) * (2 : ℝ) ^ circuitSteps v) <
        27 * (2 : ℝ) ^ circuitSteps v :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
    have hcancel : (4 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (circuitOdds v : ℝ) ^ 9) < 27 := by
      have h1 : ((4 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (circuitOdds v : ℝ) ^ 9)) *
          (2 : ℝ) ^ circuitSteps v < 27 * (2 : ℝ) ^ circuitSteps v := by linarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hKv9 : (0 : ℝ) < (circuitOdds v : ℝ) ^ 9 := by
      have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
      positivity
    have hfin : 64 * (countTwoOne w₁ : ℝ) < 27 * (circuitOdds v : ℝ) ^ 9 + 32 := by
      have hm := mul_lt_mul_of_pos_right hcancel hKv9
      rw [mul_assoc, one_div_mul_cancel hKv9.ne', mul_one] at hm
      linarith
    exact_mod_cast hfin

/-- **All-`K` Exclusion of Unbalanced `StripFlat` 1-Swap Christoffel Neighbours (`cutDenZ v < 0`):**
For ALL `K` (including `K > 79,334` and `K > 72,057,431,990` to `∞`!), NO `StripFlat` 1-swap
neighbour `w₁` of a positive-sign Christoffel flat word `u ++ v` with `2^{S(v)} < 3^{K(v)}`
can carry a Collatz cycle (in fact `w₁` cannot even be `StripFlat`!) whenever either:
- `K(v) ≤ 10^105` and `2214 * K(v) + 32 ≤ 64 * countTwoOne w₁` (`K(v) ≲ 0.0119 K`), OR
- `27 * K(v)^9 + 32 ≤ 64 * countTwoOne w₁` (for ALL `K` to `∞`!). -/
theorem strip_flat_one_swap_unbalanced_v_no_cycle {u v a b : List Circuit} {c₁ c₂ : Circuit}
    {x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hunbal : (circuitOdds v ≤ 10 ^ 105 ∧ 2214 * circuitOdds v + 32 ≤ 64 * countTwoOne (a ++ [c₂, c₁] ++ b)) ∨
      27 * (circuitOdds v) ^ 9 + 32 ≤ 64 * countTwoOne (a ++ [c₂, c₁] ++ b))
    (hp : CircuitPath x (a ++ [c₂, c₁] ++ b) x) : False := by
  obtain ⟨_, _, hK1, hS1⟩ := flatWord_of_one_swap huv heq hswap
  have hlt1 := closed_path_sign hp (by simp)
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK1, ← hS1]
  obtain ⟨_, h105, hpade⟩ := strip_flat_one_swap_neg_Dv_size_bound huv heq hswap hsf hlt_w hlt_v
  rcases hunbal with ⟨hmax, hle⟩ | hle
  · have := h105 hmax; omega
  · omega

end StripOneSwapClosure

end Collatz.Wave17.GlobalSixPertAndStripSwaps

/-! ## Proof-Audit Axiom Verification (Every Public Theorem) -/

#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.raney_cyclic_min_prefix
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.raney_rotated_suffix_sum_le
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.shifted_blocks_defectZ_lt
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.posBlock_shifted_defect_lt
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.segWord_nonpos_cut_posFactor
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.raney_multi_perturbation_K_bound
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.raney_multi_perturbation_no_cycle
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.raney_all_sign_classes_no_cycle_le_15
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.six_perturbation_no_cycle
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.single_pos_defect_no_cycle_le_1326
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.two_pos_defect_no_cycle_le_815
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.three_pos_defect_no_cycle_le_519
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.four_pos_defect_no_cycle_le_318
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.five_pos_defect_no_cycle_le_203
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.six_pos_defect_no_cycle_le_130
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.seven_pos_defect_no_cycle_le_84
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.eight_pos_defect_no_cycle_le_54
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.countermodel_3n_plus_5063_d1_entry_points
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.countermodel_3n_plus_47_d1_entry_points
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.standardFlatPair_unimodular
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.standardFlatPair_det_u_exact
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.standardFlatPair_det_v_exact
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.one_swap_exact_u_v_identities
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.flat_word_not_dvd_defectZ_le_79334
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.flat_word_not_dvd_defectZ_of_barina
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.strip_one_swap_no_cycle_le_79334
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.strip_one_swap_no_cycle_of_barina
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.one_swap_cycle_q_pinning
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.strip_flat_one_swap_neg_Dv_size_bound
#print axioms Collatz.Wave17.GlobalSixPertAndStripSwaps.strip_flat_one_swap_unbalanced_v_no_cycle
