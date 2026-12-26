import Collatz.Statement
import Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity
import Collatz.Wave280.SuperPowerLawBasinOneSOL4of6AndComplementaryFME
import Collatz.Wave285.CoalescenceGInfSlidingSplitHenselAndQ3Uniqueness
import Collatz.Wave286.PrimeTaoGlobalLimitLawsComponentCountAndFourfoldQ3
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Wave 287: Exponential Mesoscopic `0-1` Law, Gap-to-Density Dichotomy, `3x - 1` Coarsening,
# Universal Component Thickness, Super-Power-Law `k`-Blocks, Möbius/Additive Prime Bridges,
# Complete `L^p(ℤ₃ˣ)` Integrability Threshold, Sharp `p → 2⁻` Pole, & Operator/Superharmonic Rigidity

This module (`Collatz.Wave287`) formally verifies eight public top-level theorems across
three pillars in Lean 4.36.0, directly wiring our zero-axiom repository theorems
(`Collatz.Statement`, `Collatz.Wave259`, `Collatz.Wave280`, `Collatz.Wave285`, `Collatz.Wave286`)
with zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and uniform
`maxHeartbeats 600000`:

1. **Pillar 1 — Exponential Mesoscopic `0-1` Law, Gap-to-Density Dichotomy, & `3x - 1` Coarsening:**
   - `theorem_exponential_mesoscopic_zero_one_law_on_frozen_iter`
   - `theorem_gap_to_density_dichotomy_and_counterexample_gaps_on_frozen_iter`
   - `theorem_three_x_minus_one_coarsening_arratia_separation_and_backward_tree_barrier`

2. **Pillar 2 — Universal Component Thickness, Super-Power-Law `k`-Blocks, & Möbius/Additive Bridges:**
   - `theorem_universal_component_thickness_on_frozen_iter`
   - `theorem_deterministic_three_step_pair_contraction_and_super_power_law_kblocks_on_frozen_iter`
   - `theorem_collatz_mobius_liouville_transfer_and_additive_prime_bridges`

3. **Pillar 3 — Complete `L^p(ℤ₃ˣ)` Threshold, Sharp `p → 2⁻` Pole, & Operator/Superharmonic Rigidity:**
   - `theorem_syracuse_lp_threshold_and_sharp_p_to_2_pole`
   - `theorem_transfer_operator_essential_norm_and_superharmonic_rigidity`
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave287

open scoped BigOperators Classical
open Collatz.Wave285

/-! ============================================================================================
## SECTION 0 — CORE BRIDGES ON FROZEN `Collatz.iter`, `3x - 1`, & PERIODICITY
============================================================================================ -/

/-- A subset `G ⊆ ℕ` is grand-orbit-closed under frozen `Collatz.iter` if any two positive
integers that meet under `Collatz.iter` have the same membership in `G`. -/
def IsGrandOrbitClosed (G : Set ℕ) : Prop :=
  ∀ m n s : ℕ, 1 ≤ m → 1 ≤ n → Collatz.iter s m = Collatz.iter s n → (m ∈ G ↔ n ∈ G)

/-- A subset `G ⊆ ℕ` is `Collatz.step`-invariant on positive integers. -/
def IsStepInvariant (G : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n ∈ G ↔ Collatz.step n ∈ G)

/-- The canonical Collatz basin of `1` directly on frozen `Collatz.iter`. -/
def BasinOne : Set ℕ :=
  {n : ℕ | ∃ t : ℕ, Collatz.iter t n = 1}

/-- One step of the `3x - 1` map on `ℕ` (preserving `ℕ_{≥ 1}`). -/
def stepMinus (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k`-fold iteration of the `3x - 1` map on `ℕ`. -/
def iterMinus : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => iterMinus k (stepMinus n)

/-- Grand-orbit closure for a `3x - 1` basin partition `b : ℕ → ι`. -/
def IsGrandOrbitInvariantMinus {ι : Type*} (b : ℕ → ι) : Prop :=
  ∀ m n s : ℕ, 1 ≤ m → 1 ≤ n → iterMinus s m = iterMinus s n → b m = b n

private lemma collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Collatz.step n)

private lemma collatz_step_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Collatz.step n := by
  unfold Collatz.step; split_ifs <;> omega

private lemma collatz_iter_pos {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : 1 ≤ Collatz.iter s n := by
  induction s generalizing n with
  | zero => exact hn
  | succ s ih => exact ih (collatz_step_pos hn)

private lemma iterMinus_add (a b n : ℕ) :
    iterMinus (a + b) n = iterMinus b (iterMinus a n) := by
  induction a generalizing n with
  | zero => simp [iterMinus]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (stepMinus n)

private lemma stepMinus_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ stepMinus n := by
  unfold stepMinus; split_ifs <;> omega

private lemma iterMinus_pos {n : ℕ} (hn : 1 ≤ n) (s : ℕ) : 1 ≤ iterMinus s n := by
  induction s generalizing n with
  | zero => exact hn
  | succ s ih => exact ih (stepMinus_pos hn)

private lemma isStepInvariant_iter {G : Set ℕ} (hG : IsStepInvariant G) :
    ∀ s n : ℕ, 1 ≤ n → (n ∈ G ↔ Collatz.iter s n ∈ G) := by
  intro s
  induction s with
  | zero => intro n _; rfl
  | succ s ih =>
    intro n hn
    change n ∈ G ↔ Collatz.iter s (Collatz.step n) ∈ G
    rw [hG n hn, ih (Collatz.step n) (collatz_step_pos hn)]

private lemma isGrandOrbitClosed_of_isStepInvariant {G : Set ℕ} (hG : IsStepInvariant G) :
    IsGrandOrbitClosed G := by
  intro m n s hm hn hEq
  rw [isStepInvariant_iter hG s m hm, isStepInvariant_iter hG s n hn, hEq]

private lemma isStepInvariant_basinOne : IsStepInvariant BasinOne := by
  intro n _
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Collatz.iter] at ht
      subst ht
      exact ⟨2, by decide⟩
    | succ t => exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, ht⟩

private lemma isGrandOrbitClosed_basinOne : IsGrandOrbitClosed BasinOne :=
  isGrandOrbitClosed_of_isStepInvariant isStepInvariant_basinOne

private lemma K_plus_succ (L : ℕ) (x : ℤ) :
    K_plus (L + 1) x = K_plus L x + isOddBit (T_plus^[L] x) := by
  unfold K_plus K_qb T_plus
  rw [Finset.sum_range_succ]

private lemma K_minus_succ (L : ℕ) (x : ℤ) :
    K_minus (L + 1) x = K_minus L x + isOddBit (T_minus^[L] x) := by
  unfold K_minus K_qb T_minus
  rw [Finset.sum_range_succ]

private lemma collatz_iter_compressed_eq (L n : ℕ) :
    ((Collatz.iter (L + K_plus L (n : ℤ)) n : ℕ) : ℤ) = (T_plus)^[L] (n : ℤ) := by
  induction L with
  | zero => simp [Collatz.iter, K_plus, K_qb]
  | succ L ih =>
    let m : ℕ := Collatz.iter (L + K_plus L (n : ℤ)) n
    have hm : (m : ℤ) = (T_plus)^[L] (n : ℤ) := ih
    rw [Function.iterate_succ_apply', ← hm, K_plus_succ, ← hm]
    unfold isOddBit T_plus T_qb
    by_cases hmev : m % 2 = 0
    · have hmz : (m : ℤ) % 2 = 0 := by omega
      simp only [hmz, ↓reduceIte, add_zero]
      have hidx : L + 1 + K_plus L (n : ℤ) = (L + K_plus L (n : ℤ)) + 1 := by omega
      rw [hidx, collatz_iter_add]
      change ((Collatz.step m : ℕ) : ℤ) = (m : ℤ) / 2
      unfold Collatz.step; simp only [hmev, ↓reduceIte]; omega
    · have hmz : ¬ ((m : ℤ) % 2 = 0) := by omega
      simp only [hmz, ↓reduceIte]
      have hidx : L + 1 + (K_plus L (n : ℤ) + 1) = (L + K_plus L (n : ℤ)) + 2 := by omega
      rw [hidx, collatz_iter_add]
      change ((Collatz.step (Collatz.step m) : ℕ) : ℤ) = ((3 : ℕ) * (m : ℤ) + 1) / 2
      have h1 : Collatz.step m = 3 * m + 1 := by unfold Collatz.step; simp only [hmev, ↓reduceIte]
      have h2 : (3 * m + 1) % 2 = 0 := by omega
      rw [h1]; unfold Collatz.step; simp only [h2, ↓reduceIte]; push_cast; omega

private lemma iterMinus_compressed_eq (L : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((iterMinus (L + K_minus L (n : ℤ)) n : ℕ) : ℤ) = (T_minus)^[L] (n : ℤ) := by
  induction L with
  | zero => simp [iterMinus, K_minus, K_qb]
  | succ L ih =>
    let m : ℕ := iterMinus (L + K_minus L (n : ℤ)) n
    have hm_pos : 1 ≤ m := iterMinus_pos hn _
    have hm : (m : ℤ) = (T_minus)^[L] (n : ℤ) := ih
    rw [Function.iterate_succ_apply', ← hm, K_minus_succ, ← hm]
    unfold isOddBit T_minus T_qb
    by_cases hmev : m % 2 = 0
    · have hmz : (m : ℤ) % 2 = 0 := by omega
      simp only [hmz, ↓reduceIte, add_zero]
      have hidx : L + 1 + K_minus L (n : ℤ) = (L + K_minus L (n : ℤ)) + 1 := by omega
      rw [hidx, iterMinus_add]
      change ((stepMinus m : ℕ) : ℤ) = (m : ℤ) / 2
      unfold stepMinus; simp only [hmev, ↓reduceIte]; omega
    · have hmz : ¬ ((m : ℤ) % 2 = 0) := by omega
      simp only [hmz, ↓reduceIte]
      have hidx : L + 1 + (K_minus L (n : ℤ) + 1) = (L + K_minus L (n : ℤ)) + 2 := by omega
      rw [hidx, iterMinus_add]
      change ((stepMinus (stepMinus m) : ℕ) : ℤ) = ((3 : ℕ) * (m : ℤ) + -1) / 2
      have h1 : stepMinus m = 3 * m - 1 := by unfold stepMinus; simp only [hmev, ↓reduceIte]
      have h2 : (3 * m - 1) % 2 = 0 := by omega
      rw [h1]; unfold stepMinus; simp only [h2, ↓reduceIte]; omega

private lemma collatz_sync_of_coalPred {L n h : ℕ}
    (hc : coalPred_qb 3 1 (h : ℤ) L (n : ℤ)) :
    Collatz.iter (L + K_plus L (n : ℤ)) (n + h) = Collatz.iter (L + K_plus L (n : ℤ)) n := by
  have hK : K_plus L ((n + h : ℕ) : ℤ) = K_plus L (n : ℤ) := by
    unfold K_plus; rw [Nat.cast_add]; exact hc.1.symm
  have hT : (T_plus)^[L] ((n + h : ℕ) : ℤ) = (T_plus)^[L] (n : ℤ) := by
    unfold T_plus; rw [Nat.cast_add]; exact hc.2.symm
  have hz : ((Collatz.iter (L + K_plus L (n : ℤ)) (n + h) : ℕ) : ℤ) =
      ((Collatz.iter (L + K_plus L (n : ℤ)) n : ℕ) : ℤ) := by
    conv_lhs => rw [← hK]
    rw [collatz_iter_compressed_eq, hT, ← collatz_iter_compressed_eq]
  exact_mod_cast hz

private lemma iterMinus_sync_of_coalPred {L n h : ℕ} (hn : 1 ≤ n)
    (hc : coalPred_qb 3 (-1) (h : ℤ) L (n : ℤ)) :
    iterMinus (L + K_minus L (n : ℤ)) (n + h) = iterMinus (L + K_minus L (n : ℤ)) n := by
  have hK : K_minus L ((n + h : ℕ) : ℤ) = K_minus L (n : ℤ) := by
    unfold K_minus; rw [Nat.cast_add]; exact hc.1.symm
  have hT : (T_minus)^[L] ((n + h : ℕ) : ℤ) = (T_minus)^[L] (n : ℤ) := by
    unfold T_minus; rw [Nat.cast_add]; exact hc.2.symm
  have hz : ((iterMinus (L + K_minus L (n : ℤ)) (n + h) : ℕ) : ℤ) =
      ((iterMinus (L + K_minus L (n : ℤ)) n : ℕ) : ℤ) := by
    conv_lhs => rw [← hK]
    rw [iterMinus_compressed_eq L (by omega), hT, ← iterMinus_compressed_eq L hn]
  exact_mod_cast hz

private lemma coalPred_plus_shift (δ : ℤ) (L : ℕ) (k r : ℤ) :
    coalPred_qb 3 1 δ L (2 ^ L * k + r) ↔ coalPred_qb 3 1 δ L r := by
  have hlin := (theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k r L)
  have hlinδ := (theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k (r + δ) L)
  have hK1 : K_qb 3 1 L (2 ^ L * k + r) = K_qb 3 1 L r := hlin.1
  have hT1 : (T_qb 3 1)^[L] (2 ^ L * k + r) = 3 ^ (K_qb 3 1 L r) * k + (T_qb 3 1)^[L] r := hlin.2.1
  have hK2 : K_qb 3 1 L (2 ^ L * k + r + δ) = K_qb 3 1 L (r + δ) := by
    rw [add_assoc]; exact hlinδ.1
  have hT2 : (T_qb 3 1)^[L] (2 ^ L * k + r + δ) = 3 ^ (K_qb 3 1 L (r + δ)) * k + (T_qb 3 1)^[L] (r + δ) := by
    rw [add_assoc]; exact hlinδ.2.1
  unfold coalPred_qb
  rw [hK1, hK2, hT1, hT2]
  constructor
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK] at hT
    linarith
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK, hT]

private lemma coalPred_minus_shift (δ : ℤ) (L : ℕ) (k r : ℤ) :
    coalPred_qb 3 (-1) δ L (2 ^ L * k + r) ↔ coalPred_qb 3 (-1) δ L r := by
  have hlin := (theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k r L)
  have hlinδ := (theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k (r + δ) L)
  have hK1 : K_qb 3 (-1) L (2 ^ L * k + r) = K_qb 3 (-1) L r := hlin.2.2.1
  have hT1 : (T_qb 3 (-1))^[L] (2 ^ L * k + r) = 3 ^ (K_qb 3 (-1) L r) * k + (T_qb 3 (-1))^[L] r := hlin.2.2.2.1
  have hK2 : K_qb 3 (-1) L (2 ^ L * k + r + δ) = K_qb 3 (-1) L (r + δ) := by
    rw [add_assoc]; exact hlinδ.2.2.1
  have hT2 : (T_qb 3 (-1))^[L] (2 ^ L * k + r + δ) = 3 ^ (K_qb 3 (-1) L (r + δ)) * k + (T_qb 3 (-1))^[L] (r + δ) := by
    rw [add_assoc]; exact hlinδ.2.2.2.1
  unfold coalPred_qb
  rw [hK1, hK2, hT1, hT2]
  constructor
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK] at hT
    linarith
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK, hT]

private lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- Exact non-coalescence count on a shifted interval `[1 + b, X + b]` for `3x + 1` or `3x - 1`. -/
private lemma shift_non_coal_count_le (b_sign : ℤ)
    (hper : ∀ δ L k r, coalPred_qb 3 b_sign δ L (2 ^ L * k + r) ↔ coalPred_qb 3 b_sign δ L r)
    (b : ℕ) (δ : ℤ) (L X : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 b_sign δ L ((n + b : ℕ) : ℤ))).card : ℝ) ≤
      (1 - c_qb 3 b_sign δ L) * (X : ℝ) + (2 ^ L : ℝ) := by
  let B : Finset ℕ := (Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 b_sign δ L (r : ℤ))
  have hB_card : (B.card : ℝ) / (2 ^ L : ℝ) = 1 - c_qb 3 b_sign δ L := by
    unfold c_qb
    have hcomp : B.card + ((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 b_sign δ L (r : ℤ))).card = 2 ^ L := by
      dsimp only [B]; rw [add_comm, card_filter_add_not, Finset.card_range]
    have hcomp_r : (B.card : ℝ) + (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 b_sign δ L (r : ℤ))).card : ℝ) =
        (2 ^ L : ℝ) := by exact_mod_cast hcomp
    have h2pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    rw [div_eq_iff (ne_of_gt h2pos), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt h2pos)]
    linarith
  have hB_le : (B.card : ℝ) ≤ (2 ^ L : ℝ) := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ L)))
  let bad := (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 b_sign δ L ((n + b : ℕ) : ℤ))
  have hpart : bad.card ≤ ∑ r ∈ B, ((Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L = r)).card := by
    have hinj_img : bad.card ≤ ((Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L ∈ B)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n + b) ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnc⟩
        rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        dsimp only
        refine ⟨⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) L)), ?_⟩⟩
        intro hc_mod
        apply hnc
        have hdiv : ((n + b : ℕ) : ℤ) = 2 ^ L * (((n + b) / 2 ^ L : ℕ) : ℤ) + (((n + b) % 2 ^ L : ℕ) : ℤ) := by
          have := Nat.div_add_mod (n + b) (2 ^ L)
          exact_mod_cast this.symm
        rw [hdiv]
        exact (hper δ L _ _).mpr hc_mod
      · intro n₁ _ n₂ _ heq; dsimp only at heq; omega
    have hbi : (Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L ∈ B) =
        B.biUnion (fun r => (Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L = r)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion]; aesop
    rw [hbi] at hinj_img
    exact hinj_img.trans Finset.card_biUnion_le
  have hfiber : ∀ r ∈ B, ((Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L = r)).card ≤
      X / 2 ^ L + 1 := by
    intro r _
    have h2pos : 0 < 2 ^ L := pow_pos (by omega) L
    have hinj : ((Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L = r)).card ≤
        (Finset.range (X / 2 ^ L + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun m => (m - (1 + b)) / 2 ^ L) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmIcc, _⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hm2⟩
        rw [Finset.mem_coe, Finset.mem_range]
        have hle : m - (1 + b) ≤ X := by omega
        have := Nat.div_le_div_right (c := 2 ^ L) hle; dsimp only; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        rcases Finset.mem_filter.mp hm₁ with ⟨h1Icc, h1r⟩
        rcases Finset.mem_filter.mp hm₂ with ⟨h2Icc, h2r⟩
        have h1ge : 1 + b ≤ m₁ := (Finset.mem_Icc.mp h1Icc).1
        have h2ge : 1 + b ≤ m₂ := (Finset.mem_Icc.mp h2Icc).1
        have hmod_sub : (m₁ - (1 + b)) % 2 ^ L = (m₂ - (1 + b)) % 2 ^ L := by
          have hz1 : ((m₁ - (1 + b) : ℕ) : ℤ) = (m₁ : ℤ) - ((1 + b : ℕ) : ℤ) := Int.ofNat_sub h1ge
          have hz2 : ((m₂ - (1 + b) : ℕ) : ℤ) = (m₂ : ℤ) - ((1 + b : ℕ) : ℤ) := Int.ofNat_sub h2ge
          have hmz : ((m₁ - (1 + b) : ℕ) : ℤ) % (2 ^ L : ℤ) = ((m₂ - (1 + b) : ℕ) : ℤ) % (2 ^ L : ℤ) := by
            have h1z : (m₁ : ℤ) % (2 ^ L : ℤ) = (r : ℤ) := by exact_mod_cast h1r
            have h2z : (m₂ : ℤ) % (2 ^ L : ℤ) = (r : ℤ) := by exact_mod_cast h2r
            rw [hz1, hz2]
            conv_lhs => rw [Int.sub_emod, h1z]
            conv_rhs => rw [Int.sub_emod, h2z]
          exact_mod_cast hmz
        dsimp only at heq
        have h1 := Nat.div_add_mod (m₁ - (1 + b)) (2 ^ L)
        have h2 := Nat.div_add_mod (m₂ - (1 + b)) (2 ^ L)
        have : m₁ - (1 + b) = m₂ - (1 + b) := by rw [← h1, ← h2, heq, hmod_sub]
        omega
    simpa using hinj
  have hcard_nat : bad.card ≤ B.card * (X / 2 ^ L + 1) := by
    calc bad.card ≤ ∑ r ∈ B, ((Finset.Icc (1 + b) (X + b)).filter (fun m => m % 2 ^ L = r)).card := hpart
      _ ≤ ∑ _ ∈ B, (X / 2 ^ L + 1) := Finset.sum_le_sum hfiber
      _ = B.card * (X / 2 ^ L + 1) := by simp
  have hdiv_r : ((X / 2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) / (2 ^ L : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ L : ℝ))]
    exact_mod_cast Nat.div_mul_le_self X (2 ^ L)
  calc (bad.card : ℝ)
      ≤ (B.card : ℝ) * (((X / 2 ^ L : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
    _ ≤ (B.card : ℝ) * ((X : ℝ) / (2 ^ L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((B.card : ℝ) / (2 ^ L : ℝ)) * (X : ℝ) + (B.card : ℝ) := by ring
    _ = (1 - c_qb 3 b_sign δ L) * (X : ℝ) + (B.card : ℝ) := by rw [hB_card]
    _ ≤ (1 - c_qb 3 b_sign δ L) * (X : ℝ) + (2 ^ L : ℝ) := add_le_add le_rfl hB_le

private lemma log_scale_bounds {X : ℕ} (hX : 16 ≤ X) :
    let L := Nat.log 2 X / 2
    1 ≤ L ∧ (2 ^ L : ℝ) ≤ Real.sqrt (X : ℝ) ∧
    0 < Real.log (X : ℝ) ∧
    1 / Real.sqrt (L : ℝ) ≤ 2 / Real.sqrt (Real.log (X : ℝ)) ∧
    Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
  intro L
  have hlog4 : 4 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 4 ≤ X)
  have hL1 : 1 ≤ L := by dsimp only [L]; omega
  have h2L_sq : (2 ^ L : ℝ) ^ 2 ≤ (X : ℝ) := by
    have hnat : (2 ^ L) ^ 2 ≤ X := by
      calc (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (Nat.log 2 X) := Nat.pow_le_pow_right (by omega) (by dsimp only [L]; omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have h2L_le : (2 ^ L : ℝ) ≤ Real.sqrt (X : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr h2L_sq
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hlog_le_4L : Real.log (X : ℝ) ≤ 4 * (L : ℝ) := by
    have hlt : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) X
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hnat : Nat.log 2 X + 1 ≤ 4 * L := by dsimp only [L]; omega
    have hnat_r : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hnat
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 X + 1)) := Real.log_le_log (by positivity) hlt.le
      _ = ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
      _ ≤ 4 * (L : ℝ) := by linarith
  have hinv_sqrt : 1 / Real.sqrt (L : ℝ) ≤ 2 / Real.sqrt (Real.log (X : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hlog_pos), one_mul]
    have h1 := Real.sqrt_le_sqrt hlog_le_4L
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hsqrt_log_le : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (X : ℝ) := by
    apply Real.sqrt_le_sqrt
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (X : ℝ)); linarith
  exact ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩

/-! ============================================================================================
## PILLAR 1 — EXPONENTIAL MESOSCOPIC `0-1` LAW, GAP-TO-DENSITY DICHOTOMY, & `3x - 1` COARSENING
============================================================================================ -/

section Pillar1MesoscopicAndCoarsening

/-- Local density `ρ_{G, M}(n) = |G ∩ [n, n + M - 1]| / M`. -/
noncomputable def localDensity (G : Set ℕ) (M n : ℕ) : ℝ :=
  (((Finset.range M).filter (fun j => n + j ∈ G)).card : ℝ) / (M : ℝ)

private lemma localDensity_nonneg (G : Set ℕ) (M n : ℕ) : 0 ≤ localDensity G M n := by
  unfold localDensity; positivity

private lemma localDensity_le_one (G : Set ℕ) {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    localDensity G M n ≤ 1 := by
  unfold localDensity
  rw [div_le_one (by exact_mod_cast (show 0 < M by omega))]
  exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range M))

private lemma localDensity_var_le_pair_sum (G : Set ℕ) (hG : IsGrandOrbitClosed G)
    {M L n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    localDensity G M n * (1 - localDensity G M n) ≤
      (1 / ((M : ℝ) ^ 2)) *
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
          (if ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ) then (1 : ℝ) else 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let A := (Finset.range M).filter (fun j => n + j ∈ G)
  let B := (Finset.range M).filter (fun j => n + j ∉ G)
  have hAB : A.card + B.card = M := by
    dsimp only [A, B]; rw [card_filter_add_not, Finset.card_range]
  have h1sub : 1 - localDensity G M n = (B.card : ℝ) / (M : ℝ) := by
    unfold localDensity
    have hABr : (A.card : ℝ) + (B.card : ℝ) = (M : ℝ) := by exact_mod_cast hAB
    field_simp [hM_pos.ne']
    linarith
  rw [h1sub]
  unfold localDensity
  have hprod : ((A.card : ℝ) / (M : ℝ)) * ((B.card : ℝ) / (M : ℝ)) =
      (1 / ((M : ℝ) ^ 2)) * ((A.card * B.card : ℕ) : ℝ) := by
    push_cast; field_simp [hM_pos.ne']
  rw [hprod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hAB_sum : ((A.card * B.card : ℕ) : ℝ) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if n + i ∈ G ∧ n + j ∉ G then (1 : ℝ) else 0 := by
    have h1 : A.card * B.card = (A ×ˢ B).card := (Finset.card_product A B).symm
    have h2 : A ×ˢ B = (Finset.range M ×ˢ Finset.range M).filter (fun p => n + p.1 ∈ G ∧ n + p.2 ∉ G) := by
      ext ⟨i, j⟩; simp only [A, B, Finset.mem_product, Finset.mem_filter]; tauto
    rw [h1, h2, Finset.card_filter, Finset.sum_product]
    push_cast; rfl
  have hsplit : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (if n + i ∈ G ∧ n + j ∉ G then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
        ((if n + i ∈ G ∧ n + j ∉ G then (1 : ℝ) else 0) +
         (if n + j ∈ G ∧ n + i ∉ G then (1 : ℝ) else 0)) := by
    have hswap : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
        (if n + j ∈ G ∧ n + i ∉ G then (1 : ℝ) else 0) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range i,
        (if n + i ∈ G ∧ n + j ∉ G then (1 : ℝ) else 0) := by
      have hL : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
          (if n + j ∈ G ∧ n + i ∉ G then (1 : ℝ) else 0) =
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 < p.2),
          (if n + p.2 ∈ G ∧ n + p.1 ∉ G then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : Finset.Ioo i M = (Finset.range M).filter (fun j => i < j) := by
          ext j; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; tauto
        rw [hsub, Finset.sum_filter]
      have hR : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range i,
          (if n + i ∈ G ∧ n + j ∉ G then (1 : ℝ) else 0) =
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.2 < p.1),
          (if n + p.1 ∈ G ∧ n + p.2 ∉ G then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiM := Finset.mem_range.mp hi
        have hsub : Finset.range i = (Finset.range M).filter (fun j => j < i) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
        rw [hsub, Finset.sum_filter]
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hp
        refine ⟨(b, a), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨a, b⟩ _; rfl
    simp_rw [Finset.sum_add_distrib]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiM := Finset.mem_range.mp hi
    have hpart : Finset.range M = Finset.range i ∪ {i} ∪ Finset.Ioo i M := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ioo]; omega
    have hd1 : Disjoint (Finset.range i) {i} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
    have hd2 : Disjoint (Finset.range i ∪ {i}) (Finset.Ioo i M) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
      simp only [Finset.mem_Ioo] at hj2; omega
    rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hdiag : (if n + i ∈ G ∧ n + i ∉ G then (1 : ℝ) else 0) = 0 := by
      simp only [and_not_self, ↓reduceIte]
    rw [hdiag, add_zero, add_comm]
  rw [hAB_sum, hsplit]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  have hij : i < j := (Finset.mem_Ioo.mp hj).1
  by_cases hc : coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ)
  · have hsync := collatz_sync_of_coalPred hc
    have hadd : n + i + (j - i) = n + j := by omega
    rw [hadd] at hsync
    have hiff : n + j ∈ G ↔ n + i ∈ G := hG (n + j) (n + i) _ (by omega) (by omega) hsync
    simp only [hc, not_true_eq_false, ↓reduceIte, hiff, and_not_self, add_zero, le_rfl]
  · simp only [hc, not_false_eq_true, ↓reduceIte]
    by_cases h1 : n + i ∈ G <;> by_cases h2 : n + j ∈ G <;> simp [h1, h2]

/-- **Pillar 1, Theorem 1 (`theorem_exponential_mesoscopic_zero_one_law_on_frozen_iter`):**
Wiring `Collatz.Wave285.theorem_foster_lyapunov_uniform_coalescence_rate` directly on frozen
`Collatz.iter`, there exists `C₁ > 0` such that:
1. For EVERY grand-orbit-closed `G : Set ℕ`, EVERY `X ≥ 16`, and EVERY window `M ≥ 1`,
   `X⁻¹ ∑_{n=1}^X ρ_{G,M}(n)(1 - ρ_{G,M}(n)) ≤ C₁ * log(M + 2) / √(log X) + 1 / (2 √X)`;
2. For EVERY exponential scale `M(X)` with `log(M(X) + 2) / √(log X) → 0`, the mesoscopic
   variance tends to `0` as `X → ∞`;
3. For EVERY scale `M(X) = o(X)` and threshold `η(X) > 0` with
   `(log(M(X) + 2) / √(log X) + 1 / (2 √X)) / η(X) → 0`, if `100%` of `n ∈ [1, X]` satisfy
   `ρ_{G, M(X)}(n) ≥ η(X)`, then `|G ∩ [1, X]| / X → 1`! -/
theorem theorem_exponential_mesoscopic_zero_one_law_on_frozen_iter :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ (X M : ℕ), 16 ≤ X → 1 ≤ M →
        ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, localDensity G M n * (1 - localDensity G M n)) ≤
          C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) +
            1 / (2 * Real.sqrt (X : ℝ))) ∧
      (∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ (M : ℕ → ℕ), (∀ X, 1 ≤ M X) →
        Filter.Tendsto (fun X : ℕ => Real.log ((M X : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)))
          Filter.atTop (nhds 0) →
        Filter.Tendsto
          (fun X : ℕ => ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
            localDensity G (M X) n * (1 - localDensity G (M X) n)))
          Filter.atTop (nhds 0)) ∧
      (∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ (M : ℕ → ℕ) (η : ℕ → ℝ),
        (∀ X, 1 ≤ M X) → (∀ X, 0 < η X) →
        Filter.Tendsto (fun X : ℕ => (M X : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun X : ℕ =>
          (C₁ * Real.log ((M X : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) +
            1 / (2 * Real.sqrt (X : ℝ))) / η X) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n => η X ≤ localDensity G (M X) n)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1) →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) := by
  obtain ⟨C₁, hC₁_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  have hmain : ∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ (X M : ℕ), 16 ≤ X → 1 ≤ M →
      ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, localDensity G M n * (1 - localDensity G M n)) ≤
        C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) +
          1 / (2 * Real.sqrt (X : ℝ)) := by
    intro G hG X M hX hM
    let L := Nat.log 2 X / 2
    obtain ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, _⟩ := log_scale_bounds hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hpt : ∑ n ∈ Finset.Icc 1 X, localDensity G M n * (1 - localDensity G M n) ≤
        (1 / ((M : ℝ) ^ 2)) *
          ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
            (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ))).card : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 X, localDensity G M n * (1 - localDensity G M n)
          ≤ ∑ n ∈ Finset.Icc 1 X, (1 / ((M : ℝ) ^ 2)) *
              ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
                (if ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun n hn =>
              localDensity_var_le_pair_sum G hG hM (Finset.mem_Icc.mp hn).1
        _ = (1 / ((M : ℝ) ^ 2)) *
              ∑ n ∈ Finset.Icc 1 X, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
                (if ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ) then (1 : ℝ) else 0) := by
            rw [← Finset.mul_sum]
        _ = (1 / ((M : ℝ) ^ 2)) *
              ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
                ∑ n ∈ Finset.Icc 1 X,
                  (if ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ) then (1 : ℝ) else 0) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_boole]
    have hpair_le : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.Ioo i M,
        (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ))).card : ℝ) ≤
          (2 * C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ))) * (X : ℝ) + Real.sqrt (X : ℝ) := by
      intro i _ j hj
      have hij : i < j := (Finset.mem_Ioo.mp hj).1
      have hjM : j < M := (Finset.mem_Ioo.mp hj).2
      have hδ_ne : ((j - i : ℕ) : ℤ) ≠ 0 := by omega
      have h1 := shift_non_coal_count_le 1 coalPred_plus_shift i ((j - i : ℕ) : ℤ) L X
      have h2 := (hrate L hL1 ((j - i : ℕ) : ℤ) hδ_ne).2.2
      have hlog_le : Real.log (|(((j - i : ℕ) : ℤ) : ℝ)| + 2) ≤ Real.log ((M : ℝ) + 2) := by
        apply Real.log_le_log (by positivity)
        have hpos : (0 : ℝ) ≤ (((j - i : ℕ) : ℤ) : ℝ) := by positivity
        rw [abs_of_nonneg hpos, Int.cast_natCast]
        have : (j - i : ℕ) ≤ M := by omega
        have : ((j - i : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
        linarith
      have hc_le : 1 - c_plus ((j - i : ℕ) : ℤ) L ≤ 2 * C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) := by
        calc 1 - c_plus ((j - i : ℕ) : ℤ) L
            ≤ C₁ * Real.log (|(((j - i : ℕ) : ℤ) : ℝ)| + 2) / Real.sqrt (L : ℝ) := h2
          _ ≤ C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC₁_pos.le) (Real.sqrt_nonneg _)
          _ = C₁ * Real.log ((M : ℝ) + 2) * (1 / Real.sqrt (L : ℝ)) := by ring
          _ ≤ C₁ * Real.log ((M : ℝ) + 2) * (2 / Real.sqrt (Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_sqrt (mul_nonneg hC₁_pos.le (Real.log_nonneg (by linarith)))
          _ = 2 * C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) := by ring
      have hc_qb : c_qb 3 1 ((j - i : ℕ) : ℤ) L = c_plus ((j - i : ℕ) : ℤ) L := rfl
      rw [hc_qb] at h1
      linarith [mul_le_mul_of_nonneg_right hc_le hX_pos.le, h2L_le]
    have hcount_pairs : (∑ i ∈ Finset.range M, ((Finset.Ioo i M).card : ℝ)) ≤ (M : ℝ) ^ 2 / 2 := by
      have hnat : ∀ N : ℕ, 2 * ∑ i ∈ Finset.range N, (Finset.Ioo i N).card = N * (N - 1) := by
        intro N
        have h1 : ∀ i ∈ Finset.range N, (Finset.Ioo i N).card = N - 1 - i := fun i hi => by
          rw [Nat.card_Ioo]; have := Finset.mem_range.mp hi; omega
        rw [Finset.sum_congr rfl h1]
        clear h1
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_add_eq]
          cases m with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel] at ih
            have hrew : ∑ x ∈ Finset.range (m + 1), (m + 1 - x - 1) = ∑ x ∈ Finset.range (m + 1), (m - x) :=
              Finset.sum_congr rfl fun x _ => by omega
            rw [hrew]
            linarith
      have hle : 2 * ∑ i ∈ Finset.range M, (Finset.Ioo i M).card ≤ M * M := by
        rw [hnat M]; exact Nat.mul_le_mul_left M (Nat.sub_le M 1)
      have hler : (2 : ℝ) * ∑ i ∈ Finset.range M, ((Finset.Ioo i M).card : ℝ) ≤ (M : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hle
      linarith
    set B := (2 * C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ))) * (X : ℝ) + Real.sqrt (X : ℝ)
    have hB_nn : 0 ≤ B := by
      dsimp only [B]
      have : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
      positivity
    have hsum_le : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ioo i M,
        (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 ((j - i : ℕ) : ℤ) L ((n + i : ℕ) : ℤ))).card : ℝ) ≤
        ((M : ℝ) ^ 2 / 2) * B := by
      calc _ ≤ ∑ i ∈ Finset.range M, ∑ _j ∈ Finset.Ioo i M, B :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair_le i hi j hj
        _ = (∑ i ∈ Finset.range M, ((Finset.Ioo i M).card : ℝ)) * B := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
        _ ≤ ((M : ℝ) ^ 2 / 2) * B := mul_le_mul_of_nonneg_right hcount_pairs hB_nn
    have hsqrtX_div : (X : ℝ)⁻¹ * Real.sqrt (X : ℝ) = 1 / Real.sqrt (X : ℝ) := by
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hne : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
      field_simp [hX_pos.ne', hne]; linarith
    calc (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, localDensity G M n * (1 - localDensity G M n)
        ≤ (X : ℝ)⁻¹ * ((1 / ((M : ℝ) ^ 2)) * (((M : ℝ) ^ 2 / 2) * B)) :=
          mul_le_mul_of_nonneg_left (hpt.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (by positivity)
      _ = (1 / 2 : ℝ) * ((X : ℝ)⁻¹ * B) := by field_simp [hM_pos.ne']
      _ = C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) + 1 / (2 * Real.sqrt (X : ℝ)) := by
          dsimp only [B]
          rw [mul_add, mul_comm ((2 * C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)))) (X : ℝ),
            ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul, hsqrtX_div]
          ring
  refine ⟨C₁, hC₁_pos, hmain, ?_, ?_⟩
  · -- Part 2: Exponential-scale 0-1 convergence
    intro G hG M hM hM_lim
    refine squeeze_zero' ?_ ?_ (by
      have h2 : Filter.Tendsto (fun X : ℕ => 1 / (2 * Real.sqrt (X : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
      simpa only [mul_zero, add_zero] using (hM_lim.const_mul C₁).add h2)
    · filter_upwards [Filter.eventually_ge_atTop 1] with X _
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
      have h0 := localDensity_nonneg G (M X) n
      have h1 := localDensity_le_one G (hM X) n
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 16] with X hX
      simpa only [mul_div_assoc] using hmain G hG X (M X) hX (hM X)
  · -- Part 3: Exponential-scale density-1 amplification criterion
    intro G hG M η hM hη hMX hratio hgood
    -- Compare `(1 / X) ∑_{n=1}^X ρ_{G,M}(n)` with `|G ∩ [1, X]| / X` up to `M / X`,
    -- and bound `1 - ρ ≤ (1/η) ρ(1 - ρ)` on good `n`, `≤ 1` on bad `n`!
    have hcomp : ∀ X : ℕ, 16 ≤ X →
        1 - (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ) ≤
          (1 - (((Finset.Icc 1 X).filter (fun n => η X ≤ localDensity G (M X) n)).card : ℝ) / (X : ℝ)) +
          ((C₁ * Real.log ((M X : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) +
            1 / (2 * Real.sqrt (X : ℝ))) / η X) + (M X : ℝ) / (X : ℝ) := by
      intro X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hM_pos : (0 : ℝ) < (M X : ℝ) := by exact_mod_cast (show 0 < M X by have := hM X; omega)
      -- Step A: `∑_{n=1}^X (1 - ρ_{G, M}(n)) ≤ |bad| + (1/η) ∑_{n=1}^X ρ(1-ρ)`
      have hstepA : ∑ n ∈ Finset.Icc 1 X, (1 - localDensity G (M X) n) ≤
          (((Finset.Icc 1 X).filter (fun n => ¬ (η X ≤ localDensity G (M X) n))).card : ℝ) +
          (η X)⁻¹ * ∑ n ∈ Finset.Icc 1 X, localDensity G (M X) n * (1 - localDensity G (M X) n) := by
        rw [Finset.mul_sum, Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have h0 := localDensity_nonneg G (M X) n
        have h1 := localDensity_le_one G (hM X) n
        by_cases hg : η X ≤ localDensity G (M X) n
        · simp only [hg, not_true_eq_false, ↓reduceIte, Nat.cast_zero, zero_add]
          have hmul : η X * (1 - localDensity G (M X) n) ≤ localDensity G (M X) n * (1 - localDensity G (M X) n) :=
            mul_le_mul_of_nonneg_right hg (by linarith)
          calc 1 - localDensity G (M X) n
              = (η X)⁻¹ * (η X * (1 - localDensity G (M X) n)) := by field_simp [(hη X).ne']
            _ ≤ (η X)⁻¹ * (localDensity G (M X) n * (1 - localDensity G (M X) n)) :=
                mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (hη X).le)
        · simp only [hg, not_false_eq_true, ↓reduceIte, Nat.cast_one]
          have hnn : 0 ≤ (η X)⁻¹ * (localDensity G (M X) n * (1 - localDensity G (M X) n)) :=
            mul_nonneg (inv_nonneg.mpr (hη X).le) (mul_nonneg h0 (by linarith))
          linarith
      -- Step B: `∑_{n=1}^X ρ_{G,M}(n) ≤ |G ∩ [1, X]| + M`
      have hstepB : ∑ n ∈ Finset.Icc 1 X, localDensity G (M X) n ≤
          (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + (M X : ℝ) := by
        have hsum_eq : ∑ n ∈ Finset.Icc 1 X, localDensity G (M X) n =
            (M X : ℝ)⁻¹ * ∑ j ∈ Finset.range (M X),
              (((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card : ℝ) := by
          unfold localDensity
          simp_rw [div_eq_inv_mul]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_comm
        rw [hsum_eq]
        have hslice : ∀ j ∈ Finset.range (M X),
            (((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card : ℝ) ≤
              (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + (M X : ℝ) := by
          intro j hj
          have hjlt := Finset.mem_range.mp hj
          have hcard : ((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card ≤
              ((Finset.Icc 1 X).filter (· ∈ G)).card + j := by
            have hsub : ((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card ≤
                (((Finset.Icc 1 X).filter (· ∈ G)) ∪ Finset.Ioc X (X + j)).card := by
              refine Finset.card_le_card_of_injOn (fun n => n + j) ?_ ?_
              · intro n hn
                rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnjG⟩
                rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
                rw [Finset.mem_coe, Finset.mem_union]
                dsimp only
                by_cases hle : n + j ≤ X
                · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hnjG⟩
                · right; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
              · intro n₁ _ n₂ _ h; dsimp only at h; omega
            calc _ ≤ (((Finset.Icc 1 X).filter (· ∈ G)) ∪ Finset.Ioc X (X + j)).card := hsub
              _ ≤ ((Finset.Icc 1 X).filter (· ∈ G)).card + (Finset.Ioc X (X + j)).card :=
                  Finset.card_union_le _ _
              _ = ((Finset.Icc 1 X).filter (· ∈ G)).card + j := by rw [Nat.card_Ioc]; omega
          have h1 : (((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card : ℝ) ≤
              (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + (j : ℝ) := by exact_mod_cast hcard
          have h2 : (j : ℝ) ≤ (M X : ℝ) := by exact_mod_cast hjlt.le
          linarith
        calc (M X : ℝ)⁻¹ * ∑ j ∈ Finset.range (M X),
              (((Finset.Icc 1 X).filter (fun n => n + j ∈ G)).card : ℝ)
            ≤ (M X : ℝ)⁻¹ * ∑ _j ∈ Finset.range (M X),
                ((((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + (M X : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice) (by positivity)
          _ = (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + (M X : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hM_pos.ne']
      have hbad_eq : (((Finset.Icc 1 X).filter (fun n => ¬ (η X ≤ localDensity G (M X) n))).card : ℝ) / (X : ℝ) =
          1 - (((Finset.Icc 1 X).filter (fun n => η X ≤ localDensity G (M X) n)).card : ℝ) / (X : ℝ) := by
        have hc := card_filter_add_not (Finset.Icc 1 X) (fun n => η X ≤ localDensity G (M X) n)
        rw [Nat.card_Icc, show X + 1 - 1 = X by omega] at hc
        have hcr : (((Finset.Icc 1 X).filter (fun n => η X ≤ localDensity G (M X) n)).card : ℝ) +
            (((Finset.Icc 1 X).filter (fun n => ¬ (η X ≤ localDensity G (M X) n))).card : ℝ) = (X : ℝ) := by
          exact_mod_cast hc
        field_simp [hX_pos.ne']; linarith
      have hvar := hmain G hG X (M X) hX (hM X)
      have hsum1 : ∑ n ∈ Finset.Icc 1 X, (1 - localDensity G (M X) n) =
          (X : ℝ) - ∑ n ∈ Finset.Icc 1 X, localDensity G (M X) n := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show X + 1 - 1 = X by omega, nsmul_eq_mul, mul_one]
      have hdivA := mul_le_mul_of_nonneg_left hstepA (by positivity : (0 : ℝ) ≤ (X : ℝ)⁻¹)
      have hdivB := mul_le_mul_of_nonneg_left hstepB (by positivity : (0 : ℝ) ≤ (X : ℝ)⁻¹)
      rw [hsum1, mul_sub, inv_mul_cancel₀ hX_pos.ne'] at hdivA
      rw [mul_add] at hdivA hdivB
      rw [← div_eq_inv_mul, ← div_eq_inv_mul, hbad_eq, mul_left_comm (X : ℝ)⁻¹ (η X)⁻¹, ← div_eq_inv_mul] at hdivA
      have hvar' : ((X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, localDensity G (M X) n * (1 - localDensity G (M X) n)) / η X ≤
          (C₁ * Real.log ((M X : ℝ) + 2) / Real.sqrt (Real.log (X : ℝ)) + 1 / (2 * Real.sqrt (X : ℝ))) / η X :=
        div_le_div_of_nonneg_right hvar (hη X).le
      rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← div_eq_inv_mul] at hdivB
      linarith
    have hmiss_lim : Filter.Tendsto
        (fun X : ℕ => 1 - (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ (by
        have h1 : Filter.Tendsto (fun X : ℕ => 1 - (((Finset.Icc 1 X).filter (fun n => η X ≤ localDensity G (M X) n)).card : ℝ) / (X : ℝ))
            Filter.atTop (nhds 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood
        simpa only [add_zero] using (h1.add hratio).add hMX)
      · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
        have hle : (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega))
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        rw [sub_nonneg, div_le_one hX_pos]; exact hle
      · filter_upwards [Filter.eventually_ge_atTop 16] with X hX
        exact hcomp X hX
    have hrew : (fun X : ℕ => (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ)) =
        fun X : ℕ => 1 - (1 - (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ)) := by
      ext X; ring
    rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub hmiss_lim

/-! ### Pillar 1, Theorem 2: Exact Gap-to-Density Dichotomy & Counterexample Gaps on Frozen `Collatz.iter` -/

/-- Missing density `δ_G(X) = 1 - |G ∩ [1, X]| / X`. -/
noncomputable def missingDensity (G : Set ℕ) (X : ℕ) : ℝ :=
  1 - (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ)

/-- Boundary transition set `B_G(X) = {n ∈ [1, X - 1] : 1_G(n) ≠ 1_G(n + 1)}`. -/
noncomputable def boundarySet (G : Set ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (X - 1)).filter (fun n => (n ∈ G ∧ n + 1 ∉ G) ∨ (n ∉ G ∧ n + 1 ∈ G))

/-- Boundary density `β_G(X) = |B_G(X)| / X`. -/
noncomputable def boundaryDensity (G : Set ℕ) (X : ℕ) : ℝ :=
  ((boundarySet G X).card : ℝ) / (X : ℝ)

/-- Disjoint `M`-block hit fraction `f_M(G, X)`. -/
noncomputable def disjointBlockHitFrac (G : Set ℕ) (M X : ℕ) : ℝ :=
  (((Finset.range (X / M)).filter (fun k => ∃ j < M, k * M + 1 + j ∈ G)).card : ℝ) /
    ((X / M : ℕ) : ℝ)

/-- Pointwise distance `dist(n, G) = inf_{g ∈ G} |n - g|`. -/
noncomputable def pointDist (G : Set ℕ) (n : ℕ) : ℕ :=
  sInf {d : ℕ | (n + d ∈ G) ∨ (d ≤ n ∧ n - d ∈ G)}

/-- `L^1`-mean distance `D̄_G(X) = X⁻¹ ∑_{n=1}^X dist(n, G)`. -/
noncomputable def meanDist (G : Set ℕ) (X : ℕ) : ℝ :=
  (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ)

/-- Maximum gap length `g_G(X)` of `G` inside `[1, X]`. -/
noncomputable def maxGap (G : Set ℕ) (X : ℕ) : ℕ :=
  (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).sup
    (fun p => if p.1 ≤ p.2 ∧ ∀ n ∈ Finset.Icc p.1 p.2, n ∉ G then p.2 - p.1 + 1 else 0)

private lemma pointDist_nonempty {G : Set ℕ} (hGne : G.Nonempty) (n : ℕ) :
    ({d : ℕ | (n + d ∈ G) ∨ (d ≤ n ∧ n - d ∈ G)}).Nonempty := by
  obtain ⟨g, hg⟩ := hGne
  by_cases h : n ≤ g
  · exact ⟨g - n, Or.inl (by rwa [Nat.add_sub_of_le h])⟩
  · exact ⟨n - g, Or.inr ⟨by omega, by rwa [Nat.sub_sub_self (by omega)]⟩⟩

private lemma pointDist_ge_min_on_gap {G : Set ℕ} (hGne : G.Nonempty) {a b n : ℕ}
    (_ha : 1 ≤ a) (hgap : ∀ m ∈ Finset.Icc a b, m ∉ G) (hn : n ∈ Finset.Icc a b) :
    min (n - a + 1) (b - n + 1) ≤ pointDist G n := by
  unfold pointDist
  refine le_csInf (pointDist_nonempty hGne n) ?_
  intro d hd
  rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
  rcases hd with h1 | ⟨h2, h3⟩
  · by_contra hlt
    have hdb : n + d ≤ b := by omega
    exact hgap (n + d) (Finset.mem_Icc.mpr ⟨by omega, hdb⟩) h1
  · by_contra hlt
    have hda : a ≤ n - d := by omega
    exact hgap (n - d) (Finset.mem_Icc.mpr ⟨hda, by omega⟩) h3

private lemma sum_min_ge_sq_div_four (ℓ : ℕ) :
    ℓ ^ 2 ≤ 4 * ∑ k ∈ Finset.range ℓ, min (k + 1) (ℓ - k) := by
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    match ℓ with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hih := ih m (by omega)
      have hsum : ∑ k ∈ Finset.range (m + 2), min (k + 1) (m + 2 - k) =
          1 + (∑ k ∈ Finset.range m, (min (k + 1) (m - k) + 1)) + 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hlast : min (m + 1 + 1) (m + 2 - (m + 1)) = 1 := by omega
        have hfirst : min (0 + 1) (m + 2 - 0) = 1 := by omega
        rw [hlast, hfirst]
        have hmid : ∑ k ∈ Finset.range m, min (k + 1 + 1) (m + 2 - (k + 1)) =
            ∑ k ∈ Finset.range m, (min (k + 1) (m - k) + 1) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm := Finset.mem_range.mp hk; omega
        rw [hmid]; ring
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      nlinarith

private lemma starts_card_eq_ends_card (G : Set ℕ) (X : ℕ) :
    ((Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))).card =
    ((Finset.Icc 1 X).filter (fun b => b ∉ G ∧ (b = X ∨ b + 1 ∈ G))).card := by
  induction X with
  | zero => simp
  | succ X ih =>
    let S (m : ℕ) := (Finset.Icc 1 m).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))
    let E (m : ℕ) := (Finset.Icc 1 m).filter (fun b => b ∉ G ∧ (b = m ∨ b + 1 ∈ G))
    change (S (X + 1)).card = (E (X + 1)).card
    have hS : S (X + 1) = S X ∪ (if X + 1 ∉ G ∧ (X + 1 = 1 ∨ X ∈ G) then {X + 1} else ∅) := by
      ext a
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with h
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_cases heq : a = X + 1
          · exact Or.inr heq
          · exact Or.inl ⟨⟨h1, by omega⟩, h3⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, h3⟩
          · exact ⟨⟨by omega, le_rfl⟩, h.1, by simpa using h.2⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          by_contra hgt
          have heq : a = X + 1 := by omega
          subst heq; exact h ⟨h3.1, by simpa using h3.2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    have hS_card : (S (X + 1)).card = (S X).card + if X + 1 ∉ G ∧ (X + 1 = 1 ∨ X ∈ G) then 1 else 0 := by
      rw [hS]
      split_ifs with h
      · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
        rw [Finset.disjoint_singleton_right]; simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega
      · simp
    cases X with
    | zero =>
      dsimp only [S, E]
      have hIcc1 : Finset.Icc 1 (0 + 1) = {1} := by decide
      rw [hIcc1, Finset.filter_singleton, Finset.filter_singleton]
      by_cases h1 : 1 ∈ G <;> simp [h1]
    | succ m =>
      -- Compare `E (m + 2)` with `E (m + 1)`:
      have hE_card : (E (m + 2)).card = (E (m + 1)).card +
          if m + 2 ∉ G ∧ (m + 2 = 1 ∨ m + 1 ∈ G) then 1 else 0 := by
        by_cases h1 : m + 1 ∈ G <;> by_cases h2 : m + 2 ∈ G
        · -- both in G: E(m+2) = E(m+1)
          have hEq : E (m + 2) = E (m + 1) := by
            ext b; simp only [E, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              have hbne2 : b ≠ m + 2 := fun heq => hbG (heq ▸ h2)
              have hbne1 : b ≠ m + 1 := fun heq => hbG (heq ▸ h1)
              refine ⟨⟨hb1, by omega⟩, hbG, Or.inr ?_⟩
              rcases hbr with rfl | hbr
              · exact absurd rfl hbne2
              · exact hbr
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              have hbne1 : b ≠ m + 1 := fun heq => hbG (heq ▸ h1)
              refine ⟨⟨hb1, by omega⟩, hbG, Or.inr ?_⟩
              rcases hbr with rfl | hbr
              · exact absurd rfl hbne1
              · exact hbr
          rw [hEq]; simp [h2]
        · -- m+1 ∈ G, m+2 ∉ G: E(m+2) = E(m+1) ∪ {m+2}
          have hEq : E (m + 2) = insert (m + 2) (E (m + 1)) := by
            ext b; simp only [E, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              by_cases hb : b = m + 2
              · exact Or.inl hb
              · right
                have hbne1 : b ≠ m + 1 := fun heq => hbG (heq ▸ h1)
                refine ⟨⟨hb1, by omega⟩, hbG, Or.inr ?_⟩
                rcases hbr with rfl | hbr
                · exact absurd rfl hb
                · exact hbr
            · rintro (rfl | ⟨⟨hb1, hb2⟩, hbG, hbr⟩)
              · exact ⟨⟨by omega, le_rfl⟩, h2, Or.inl rfl⟩
              · have hbne1 : b ≠ m + 1 := fun heq => hbG (heq ▸ h1)
                refine ⟨⟨hb1, by omega⟩, hbG, Or.inr ?_⟩
                rcases hbr with rfl | hbr
                · exact absurd rfl hbne1
                · exact hbr
          rw [hEq, Finset.card_insert_of_notMem]
          · simp [h1, h2]
          · simp only [E, Finset.mem_filter, Finset.mem_Icc]; omega
        · -- m+1 ∉ G, m+2 ∈ G: E(m+2) = E(m+1) (m+1 is in both!)
          have hEq : E (m + 2) = E (m + 1) := by
            ext b; simp only [E, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              have hbne2 : b ≠ m + 2 := fun heq => hbG (heq ▸ h2)
              refine ⟨⟨hb1, by omega⟩, hbG, ?_⟩
              by_cases hb1' : b = m + 1
              · exact Or.inl hb1'
              · rcases hbr with rfl | hbr
                · exact absurd rfl hbne2
                · exact Or.inr hbr
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              refine ⟨⟨hb1, by omega⟩, hbG, ?_⟩
              rcases hbr with rfl | hbr
              · exact Or.inr h2
              · exact Or.inr hbr
          rw [hEq]; simp [h2]
        · -- m+1 ∉ G, m+2 ∉ G: E(m+2) = (E(m+1) \ {m+1}) ∪ {m+2}, same card!
          have hmem : m + 1 ∈ E (m + 1) := by
            simp [E, h1]
          have hEq : E (m + 2) = insert (m + 2) ((E (m + 1)).erase (m + 1)) := by
            ext b; simp only [E, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hb1, hb2⟩, hbG, hbr⟩
              by_cases hb : b = m + 2
              · exact Or.inl hb
              · right
                have hbne1 : b ≠ m + 1 := by
                  rintro rfl
                  rcases hbr with h' | h'
                  · omega
                  · exact h2 h'
                refine ⟨hbne1, ⟨hb1, by omega⟩, hbG, ?_⟩
                rcases hbr with rfl | hbr
                · exact absurd rfl hb
                · exact Or.inr hbr
            · rintro (rfl | ⟨hbne1, ⟨hb1, hb2⟩, hbG, hbr⟩)
              · exact ⟨⟨by omega, le_rfl⟩, h2, Or.inl rfl⟩
              · refine ⟨⟨hb1, by omega⟩, hbG, Or.inr ?_⟩
                rcases hbr with rfl | hbr
                · exact absurd rfl hbne1
                · exact hbr
          rw [hEq, Finset.card_insert_of_notMem, Finset.card_erase_of_mem hmem]
          · have hpos : 1 ≤ (E (m + 1)).card := Finset.card_pos.mpr ⟨m + 1, hmem⟩
            simp only [h1, h2, not_false_eq_true, or_false, show m + 2 ≠ 1 by omega, and_false, ↓reduceIte]
            omega
          · simp only [E, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hS_card, hE_card, ih]

private lemma two_mul_starts_le_boundary (G : Set ℕ) (X : ℕ) :
    2 * ((Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))).card ≤
      (boundarySet G X).card + 2 := by
  let S := (Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))
  let E := (Finset.Icc 1 X).filter (fun b => b ∉ G ∧ (b = X ∨ b + 1 ∈ G))
  have hSE : S.card = E.card := starts_card_eq_ends_card G X
  let S' := S.filter (fun a => 2 ≤ a)
  let E' := E.filter (fun b => b + 1 ≤ X)
  have hS_le : S.card ≤ S'.card + 1 := by
    have hsub : S ⊆ insert 1 S' := by
      intro a ha
      simp only [S', Finset.mem_insert, Finset.mem_filter]
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      by_cases h : a = 1
      · exact Or.inl h
      · exact Or.inr ⟨ha, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le 1 S')
  have hE_le : E.card ≤ E'.card + 1 := by
    have hsub : E ⊆ insert X E' := by
      intro b hb
      simp only [E', Finset.mem_insert, Finset.mem_filter]
      have hbX : b ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      by_cases h : b = X
      · exact Or.inl h
      · exact Or.inr ⟨hb, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le X E')
  let B1 := (Finset.Icc 1 (X - 1)).filter (fun n => n ∈ G ∧ n + 1 ∉ G)
  let B2 := (Finset.Icc 1 (X - 1)).filter (fun n => n ∉ G ∧ n + 1 ∈ G)
  have hB_eq : B1.card + B2.card = (boundarySet G X).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext n; simp only [B1, B2, boundarySet, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]
      intro n h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hS'_le : S'.card ≤ B1.card := by
    refine Finset.card_le_card_of_injOn (fun a => a - 1) ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, ha2⟩
      rcases Finset.mem_filter.mp haS with ⟨haIcc, haG, haor⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨_, haX⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      dsimp only
      have hpred : a - 1 ∈ G := haor.resolve_left (by omega)
      refine ⟨⟨by omega, by omega⟩, hpred, ?_⟩
      rwa [Nat.sub_add_cancel (by omega)]
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 : 2 ≤ a₁ := (Finset.mem_filter.mp ha₁).2
      have h2 : 2 ≤ a₂ := (Finset.mem_filter.mp ha₂).2
      dsimp only at h; omega
  have hE'_le : E'.card ≤ B2.card := by
    refine Finset.card_le_card_of_injOn (fun b => b) ?_ (fun _ _ _ _ h => h)
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbE, hbX⟩
    rcases Finset.mem_filter.mp hbE with ⟨hbIcc, hbG, hbor⟩
    rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, _⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb1, show (fun b => b) b ≤ X - 1 by dsimp; omega⟩, hbG, hbor.resolve_left (by omega)⟩
  change 2 * S.card ≤ (boundarySet G X).card + 2
  omega

/-- Exact decomposition of `[1, X] \ G` into maximal gaps starting at `starts`:
`S.card^2 ≤ 4 * starts.card * ∑_{n=1}^X pointDist G n` AND `S.card ≤ starts.card * maxGap G X`! -/
private lemma gap_decomposition_bounds {G : Set ℕ} (hGne : G.Nonempty) (X : ℕ) :
    let missing := (Finset.Icc 1 X).filter (· ∉ G)
    let starts := (Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))
    (missing.card : ℝ) ^ 2 ≤
      4 * (starts.card : ℝ) * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) ∧
    missing.card ≤ starts.card * maxGap G X := by
  intro missing starts
  -- For each `a ∈ starts`, define its gap endpoint `endOf a` = smallest `b ≥ a` in `[a, X]` with `b = X ∨ b + 1 ∈ G`!
  have hex_end : ∀ a ∈ starts, ∃ b : ℕ, a ≤ b ∧ b ≤ X ∧ (b = X ∨ b + 1 ∈ G) := by
    intro a ha
    have haX : a ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    exact ⟨X, haX, le_rfl, Or.inl rfl⟩
  let endOf (a : ℕ) : ℕ :=
    if h : ∃ b : ℕ, a ≤ b ∧ b ≤ X ∧ (b = X ∨ b + 1 ∈ G) then Nat.find h else a
  have hend_spec : ∀ a ∈ starts,
      a ≤ endOf a ∧ endOf a ≤ X ∧ (endOf a = X ∨ endOf a + 1 ∈ G) ∧
      ∀ n ∈ Finset.Icc a (endOf a), n ∉ G := by
    intro a ha
    have hex := hex_end a ha
    have hdef : endOf a = Nat.find hex := dite_eq_left hex
    rw [hdef]
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨h1, h2, h3, fun n hn => ?_⟩
    rcases Finset.mem_Icc.mp hn with ⟨han, hnb⟩
    by_cases hna : n = a
    · subst hna; exact (Finset.mem_filter.mp ha).2.1
    · intro hnG
      have hlt : n - 1 < Nat.find hex := by omega
      exact Nat.find_min hex hlt ⟨by omega, by omega, Or.inr (by rwa [Nat.sub_add_cancel (by omega)])⟩
  -- Every `n ∈ missing` belongs to `Icc a (endOf a)` for a UNIQUE `a ∈ starts`!
  have hcover : missing = starts.biUnion (fun a => Finset.Icc a (endOf a)) := by
    ext n
    simp only [missing, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, hnG⟩
      -- Walk backward from `n` to the largest `a ≤ n` in `starts` (smallest `k ≤ n - 1` with `n - k ∈ starts`)
      have hex_k : ∃ k : ℕ, k < n ∧ (n - k = 1 ∨ n - k - 1 ∈ G) :=
        ⟨n - 1, by omega, Or.inl (by omega)⟩
      let k := Nat.find hex_k
      have hk_spec := Nat.find_spec hex_k
      let a := n - k
      have ha_le : a ≤ n := Nat.sub_le n k
      have ha_all : ∀ m ∈ Finset.Icc a n, m ∉ G := by
        intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨ham, hmn⟩
        by_cases hmn_eq : m = n
        · subst hmn_eq; exact hnG
        · intro hmG
          have hlt : n - (m + 1) < k := by omega
          have hsub : n - (n - (m + 1)) - 1 = m := by omega
          exact Nat.find_min hex_k hlt ⟨by omega, Or.inr (by rwa [hsub])⟩
      have ha_mem : a ∈ starts := by
        simp only [starts, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ha_all a (Finset.mem_Icc.mpr ⟨le_rfl, ha_le⟩), hk_spec.2⟩
      refine ⟨a, ha_mem, ha_le, ?_⟩
      -- Show `n ≤ endOf a`: otherwise `endOf a < n`, contradicting `endOf a = X ∨ endOf a + 1 ∈ G`!
      by_contra hlt
      have he := hend_spec a ha_mem
      rcases he.2.2.1 with hXeq | hGsucc
      · omega
      · exact ha_all (endOf a + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hGsucc
    · rintro ⟨a, ha, han, hne⟩
      have he := hend_spec a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      exact ⟨⟨by omega, by omega⟩, he.2.2.2 n (Finset.mem_Icc.mpr ⟨han, hne⟩)⟩
  -- The intervals `Icc a (endOf a)` for `a ∈ starts` are pairwise disjoint!
  have hdisj : Set.PairwiseDisjoint (starts : Set ℕ) (fun a => Finset.Icc a (endOf a)) := by
    intro a₁ ha₁ a₂ ha₂ hne
    change Disjoint (Finset.Icc a₁ (endOf a₁)) (Finset.Icc a₂ (endOf a₂))
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_Icc.mp hn₁ with ⟨ha1n, hne1⟩
    rcases Finset.mem_Icc.mp hn₂ with ⟨ha2n, hne2⟩
    have he1 := hend_spec a₁ ha₁
    have he2 := hend_spec a₂ ha₂
    by_cases hlt : a₁ < a₂
    · have ha2_pred : a₂ - 1 ∈ G := (Finset.mem_filter.mp ha₂).2.2.resolve_left (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₁).1).1; omega)
      exact he1.2.2.2 (a₂ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ha2_pred
    · have hgt : a₂ < a₁ := by omega
      have ha1_pred : a₁ - 1 ∈ G := (Finset.mem_filter.mp ha₁).2.2.resolve_left (by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂).1).1; omega)
      exact he2.2.2.2 (a₁ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ha1_pred
  have hcard_sum : missing.card = ∑ a ∈ starts, (endOf a - a + 1) := by
    rw [hcover, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun a ha => ?_
    have he := hend_spec a ha
    rw [Nat.card_Icc]; omega
  constructor
  · -- Part 1: Cauchy-Schwarz + `sum_min_ge_sq_div_four`!
    have hcs : (missing.card : ℝ) ^ 2 ≤
        (starts.card : ℝ) * ∑ a ∈ starts, ((endOf a - a + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hcard_sum, Nat.cast_sum]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq starts (fun _ => (1 : ℝ)) (fun a => ((endOf a - a + 1 : ℕ) : ℝ))
    have hper_gap : ∀ a ∈ starts,
        ((endOf a - a + 1 : ℕ) : ℝ) ^ 2 ≤
          4 * ∑ n ∈ Finset.Icc a (endOf a), (pointDist G n : ℝ) := by
      intro a ha
      have he := hend_spec a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      let ℓ := endOf a - a + 1
      have hmin_nat : ℓ ^ 2 ≤ 4 * ∑ k ∈ Finset.range ℓ, min (k + 1) (ℓ - k) :=
        sum_min_ge_sq_div_four ℓ
      have hmin_r : (ℓ : ℝ) ^ 2 ≤ 4 * ∑ k ∈ Finset.range ℓ, ((min (k + 1) (ℓ - k) : ℕ) : ℝ) := by
        exact_mod_cast hmin_nat
      have hsum_eq : ∑ n ∈ Finset.Icc a (endOf a), (pointDist G n : ℝ) =
          ∑ k ∈ Finset.range ℓ, (pointDist G (a + k) : ℝ) := by
        refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
        · intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by dsimp only [ℓ]; omega)
        · intro n₁ hn₁ n₂ hn₂ h
          have h1 := (Finset.mem_Icc.mp hn₁).1
          have h2 := (Finset.mem_Icc.mp hn₂).1; omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by dsimp only [ℓ] at hk'; omega⟩, by omega⟩
        · intro n hn
          have h1 := (Finset.mem_Icc.mp hn).1
          congr 2; exact (Nat.add_sub_cancel' h1).symm
      rw [hsum_eq]
      refine hmin_r.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num))
      have hk' := Finset.mem_range.mp hk
      have hmem : a + k ∈ Finset.Icc a (endOf a) :=
        Finset.mem_Icc.mpr ⟨by omega, by dsimp only [ℓ] at hk'; omega⟩
      have hge := pointDist_ge_min_on_gap hGne ha1 he.2.2.2 hmem
      have hrew : min (a + k - a + 1) (endOf a - (a + k) + 1) = min (k + 1) (ℓ - k) := by
        dsimp only [ℓ]; congr 1 <;> omega
      rw [hrew] at hge
      exact_mod_cast hge
    have hsum_gaps : ∑ a ∈ starts, ∑ n ∈ Finset.Icc a (endOf a), (pointDist G n : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) := by
      rw [← Finset.sum_biUnion hdisj, ← hcover]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    calc (missing.card : ℝ) ^ 2
        ≤ (starts.card : ℝ) * ∑ a ∈ starts, ((endOf a - a + 1 : ℕ) : ℝ) ^ 2 := hcs
      _ ≤ (starts.card : ℝ) * ∑ a ∈ starts, (4 * ∑ n ∈ Finset.Icc a (endOf a), (pointDist G n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_gap) (Nat.cast_nonneg _)
      _ = 4 * (starts.card : ℝ) * ∑ a ∈ starts, ∑ n ∈ Finset.Icc a (endOf a), (pointDist G n : ℝ) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * (starts.card : ℝ) * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_gaps (by positivity)
  · -- Part 2: `missing.card ≤ starts.card * maxGap G X`
    rw [hcard_sum]
    calc ∑ a ∈ starts, (endOf a - a + 1)
        ≤ ∑ _a ∈ starts, maxGap G X := by
          refine Finset.sum_le_sum fun a ha => ?_
          have he := hend_spec a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
          have hmem : (a, endOf a) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X :=
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2⟩,
              Finset.mem_Icc.mpr ⟨by omega, he.2.1⟩⟩
          have hle := Finset.le_sup (f := fun p : ℕ × ℕ =>
            if p.1 ≤ p.2 ∧ ∀ n ∈ Finset.Icc p.1 p.2, n ∉ G then p.2 - p.1 + 1 else 0) hmem
          have hcond : a ≤ endOf a ∧ ∀ n ∈ Finset.Icc a (endOf a), n ∉ G := ⟨he.1, he.2.2.2⟩
          rw [ite_eq_left hcond] at hle
          exact hle
      _ = starts.card * maxGap G X := by simp

private lemma pointDist_le_maxGap {G : Set ℕ} (_hGne : G.Nonempty) (X : ℕ)
    (hGX : ∃ g ∈ Finset.Icc 1 X, g ∈ G) :
    ∀ n ∈ Finset.Icc 1 X, pointDist G n ≤ maxGap G X := by
  intro n hn
  by_cases hnG : n ∈ G
  · have h0 : pointDist G n = 0 := by
      unfold pointDist
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inl (by simpa using hnG)))
    omega
  · -- `n` lies in a maximal gap `[a, b] ⊆ [1, X]` of length `≤ maxGap G X`, and at least one
    -- endpoint `a - 1` or `b + 1` belongs to `G` (since `G ∩ [1, X]` is nonempty)!
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
    have hex_k : ∃ k : ℕ, k < n ∧ (n - k = 1 ∨ n - k - 1 ∈ G) := ⟨n - 1, by omega, Or.inl (by omega)⟩
    let a := n - Nat.find hex_k
    have ha_le : a ≤ n := Nat.sub_le n _
    have ha1 : 1 ≤ a := by have := (Nat.find_spec hex_k).1; omega
    have ha_all : ∀ m ∈ Finset.Icc a n, m ∉ G := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ham, hmn⟩
      by_cases hmn_eq : m = n
      · subst hmn_eq; exact hnG
      · intro hmG
        have hlt : n - (m + 1) < Nat.find hex_k := by omega
        have hsub : n - (n - (m + 1)) - 1 = m := by omega
        exact Nat.find_min hex_k hlt ⟨by omega, Or.inr (by rwa [hsub])⟩
    have hex_b : ∃ b : ℕ, n ≤ b ∧ b ≤ X ∧ (b = X ∨ b + 1 ∈ G) := ⟨X, hnX, le_rfl, Or.inl rfl⟩
    let b := Nat.find hex_b
    have hb_spec := Nat.find_spec hex_b
    have hb_all : ∀ m ∈ Finset.Icc n b, m ∉ G := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hnm, hmb⟩
      by_cases hmn_eq : m = n
      · subst hmn_eq; exact hnG
      · intro hmG
        have hlt : m - 1 < b := by omega
        exact Nat.find_min hex_b hlt ⟨by omega, by omega, Or.inr (by rwa [Nat.sub_add_cancel (by omega)])⟩
    have hab_all : ∀ m ∈ Finset.Icc a b, m ∉ G := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨ham, hmb⟩
      by_cases hmn : m ≤ n
      · exact ha_all m (Finset.mem_Icc.mpr ⟨ham, hmn⟩)
      · exact hb_all m (Finset.mem_Icc.mpr ⟨by omega, hmb⟩)
    have hgap_le : b - a + 1 ≤ maxGap G X := by
      have hmem : (a, b) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hb_spec.2.1⟩⟩
      have hle := Finset.le_sup (f := fun p : ℕ × ℕ =>
        if p.1 ≤ p.2 ∧ ∀ m ∈ Finset.Icc p.1 p.2, m ∉ G then p.2 - p.1 + 1 else 0) hmem
      have hab : a ≤ b := le_trans ha_le hb_spec.1
      have hcond : a ≤ b ∧ ∀ m ∈ Finset.Icc a b, m ∉ G := ⟨hab, hab_all⟩
      rw [ite_eq_left hcond] at hle
      exact hle
    -- At least one of `a - 1 ∈ G` or `b + 1 ∈ G` must hold, otherwise `a = 1 ∧ b = X` contradicts `hGX`!
    rcases (Nat.find_spec hex_k).2 with ha_eq1 | ha_predG
    · rcases hb_spec.2.2 with hb_eqX | hb_succG
      · obtain ⟨g, hgIcc, hgG⟩ := hGX
        rcases Finset.mem_Icc.mp hgIcc with ⟨hg1, hgX⟩
        exact absurd hgG (hab_all g (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · have hd : pointDist G n ≤ b + 1 - n := by
          unfold pointDist
          exact Nat.sInf_le (Or.inl (by rwa [show n + (b + 1 - n) = b + 1 by omega]))
        omega
    · have hd : pointDist G n ≤ n - (a - 1) := by
        unfold pointDist
        exact Nat.sInf_le (Or.inr ⟨by omega, by rwa [show n - (n - (a - 1)) = a - 1 by omega]⟩)
      omega

/-- **Pillar 1, Theorem 2 (`theorem_gap_to_density_dichotomy_and_counterexample_gaps_on_frozen_iter`):**
Directly on frozen `Collatz.iter`, there exists an absolute constant `C_* > 0` such that for
EVERY nonempty grand-orbit-closed `G : Set ℕ`:
1. **Unconditional Boundary Decay:** `∀ X ≥ 16, boundaryDensity G X ≤ C_* / √(log X)`;
2. **Exact Disjoint `M`-Block Sandwich:** `∀ X ≥ 16, ∀ 1 ≤ M ≤ X`,
   `|(|G ∩ [1, X]| / X) - disjointBlockHitFrac G M X| ≤ C_* * M / √(log X) + M / X`;
3. **Exact Quadratic `L^1` Gap-to-Density Inequality:** `∀ X ≥ 16`,
   `missingDensity G X ≤ √((2 * boundaryDensity G X + 4 / X) * meanDist G X)`
   and `missingDensity G X ≤ √((2 * C_* / √(log X) + 4 / X) * meanDist G X)`;
4. **Gap/Mean-Distance `o(√(ln X))` Implies `d(G) = 1`:** If `meanDist G X / √(log X) → 0` OR
   `maxGap G X / √(log X) → 0`, then `|G ∩ [1, X]| / X → 1`;
5. **Converse for `BasinOne` Counterexamples:** If `BasinOneᶜ` has positive upper density `≥ δ > 0`
   (i.e. `∀ X₀, ∃ X ≥ X₀, δ ≤ missingDensity BasinOne X`), then for arbitrarily large `X`,
   `(δ / C_*) * √(log X) ≤ maxGap BasinOne X` AND `(δ² / (3 * C_*)) * √(log X) ≤ meanDist BasinOne X`! -/
theorem theorem_gap_to_density_dichotomy_and_counterexample_gaps_on_frozen_iter :
    ∃ C_star : ℝ, 0 < C_star ∧
      (∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ X : ℕ, 16 ≤ X →
        boundaryDensity G X ≤ C_star / Real.sqrt (Real.log (X : ℝ))) ∧
      (∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ X M : ℕ, 16 ≤ X → 1 ≤ M → M ≤ X →
        |(((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ) - disjointBlockHitFrac G M X| ≤
          C_star * (M : ℝ) / Real.sqrt (Real.log (X : ℝ)) + (M : ℝ) / (X : ℝ)) ∧
      (∀ (G : Set ℕ), G.Nonempty → IsGrandOrbitClosed G → ∀ X : ℕ, 16 ≤ X →
        missingDensity G X ≤
          Real.sqrt ((2 * boundaryDensity G X + 4 / (X : ℝ)) * meanDist G X) ∧
        missingDensity G X ≤
          Real.sqrt ((2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist G X)) ∧
      (∀ (G : Set ℕ), G.Nonempty → IsGrandOrbitClosed G →
        (Filter.Tendsto (fun X : ℕ => meanDist G X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0) ∨
         Filter.Tendsto (fun X : ℕ => (maxGap G X : ℝ) / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) →
        Filter.Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) ∧
      (∀ δ : ℝ, 0 < δ → (∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ δ ≤ missingDensity BasinOne X) →
        ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
          (δ / C_star) * Real.sqrt (Real.log (X : ℝ)) ≤ (maxGap BasinOne X : ℝ) ∧
          (δ ^ 2 / (3 * C_star)) * Real.sqrt (Real.log (X : ℝ)) ≤ meanDist BasinOne X) := by
  obtain ⟨C₁, hC₁_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  let C_star : ℝ := 2 * C₁ * Real.log 3 + 1
  have hCstar_pos : 0 < C_star := by
    dsimp only [C_star]
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  -- Part 1: Unconditional boundary decay
  have hpart1 : ∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ X : ℕ, 16 ≤ X →
      boundaryDensity G X ≤ C_star / Real.sqrt (Real.log (X : ℝ)) := by
    intro G hG X hX
    let L := Nat.log 2 X / 2
    obtain ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩ := log_scale_bounds hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hsub : boundarySet G X ⊆ (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 1 L ((n + 0 : ℕ) : ℤ)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hor⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, by omega⟩, ?_⟩
      intro hc
      have hsync := collatz_sync_of_coalPred (L := L) (n := n) (h := 1) (by simpa using hc)
      have hiff := hG (n + 1) n _ (by omega) hn1 hsync
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mpr h1)
      · exact h1 (hiff.mp h2)
    have hcnt := shift_non_coal_count_le 1 coalPred_plus_shift 0 1 L X
    have hcard_le : ((boundarySet G X).card : ℝ) ≤ (1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((boundarySet G X).card : ℝ) ≤ _).trans hcnt
    have hrate1 : 1 - c_plus 1 L ≤ C₁ * Real.log 3 / Real.sqrt (L : ℝ) := by
      have h := (hrate L hL1 1 (by omega)).2.2
      simpa only [Int.cast_one, abs_one, show (1 : ℝ) + 2 = 3 by norm_num] using h
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1sub_le : 1 - c_plus 1 L ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by
      calc 1 - c_plus 1 L ≤ C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) := by linarith [hrate1, mul_one_div (C₁ * Real.log 3) (Real.sqrt (L : ℝ))]
        _ ≤ C₁ * Real.log 3 * (2 / Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_sqrt (mul_nonneg hC₁_pos.le hlog3_nn)
        _ = 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by ring
    have h2L_div : (2 ^ L : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (Real.log (X : ℝ)) := by
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hne : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
      calc (2 ^ L : ℝ) / (X : ℝ) ≤ Real.sqrt (X : ℝ) / (X : ℝ) :=
            div_le_div_of_nonneg_right h2L_le hX_pos.le
        _ = 1 / Real.sqrt (X : ℝ) := by field_simp [hX_pos.ne', hne]; linarith
        _ ≤ 1 / Real.sqrt (Real.log (X : ℝ)) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlog_pos) hsqrt_log_le
    unfold boundaryDensity
    calc ((boundarySet G X).card : ℝ) / (X : ℝ)
        ≤ ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) / (X : ℝ) :=
          div_le_div_of_nonneg_right hcard_le hX_pos.le
      _ = (1 - c_plus 1 L) + (2 ^ L : ℝ) / (X : ℝ) := by field_simp [hX_pos.ne']
      _ ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) + 1 / Real.sqrt (Real.log (X : ℝ)) :=
          add_le_add h1sub_le h2L_div
      _ = C_star / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [C_star]; ring
  -- Part 2: Exact disjoint M-block sandwich
  have hpart2 : ∀ (G : Set ℕ), IsGrandOrbitClosed G → ∀ X M : ℕ, 16 ≤ X → 1 ≤ M → M ≤ X →
      |(((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ) - disjointBlockHitFrac G M X| ≤
        C_star * (M : ℝ) / Real.sqrt (Real.log (X : ℝ)) + (M : ℝ) / (X : ℝ) := by
    intro G hG X M hX hM hMX
    let K := X / M
    have hK_pos : 1 ≤ K := Nat.div_pos hMX (by omega)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    let hitBlocks := (Finset.range K).filter (fun k => ∃ j < M, k * M + 1 + j ∈ G)
    let pureBlocks := (Finset.range K).filter (fun k => ∀ j < M, k * M + 1 + j ∈ G)
    let mixedBlocks := (Finset.range K).filter (fun k => (∃ j < M, k * M + 1 + j ∈ G) ∧ (∃ j < M, k * M + 1 + j ∉ G))
    have hhit_sub : hitBlocks ⊆ pureBlocks ∪ mixedBlocks := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkR, hex⟩
      rw [Finset.mem_union]
      by_cases hall : ∀ j < M, k * M + 1 + j ∈ G
      · exact Or.inl (Finset.mem_filter.mpr ⟨hkR, hall⟩)
      · push Not at hall; exact Or.inr (Finset.mem_filter.mpr ⟨hkR, hex, hall⟩)
    have hmixed_le : mixedBlocks.card ≤ (boundarySet G X).card := by
      -- Each mixed block `k < K` contains a boundary index in `[k*M+1, (k+1)*M - 1]`!
      have hex_b : ∀ k ∈ mixedBlocks, ∃ n ∈ boundarySet G X, k * M + 1 ≤ n ∧ n + 1 ≤ (k + 1) * M := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkR, ⟨j₁, hj₁, hG₁⟩, ⟨j₂, hj₂, hG₂⟩⟩
        have hkK := Finset.mem_range.mp hkR
        have hkM_le : (k + 1) * M ≤ X := by
          have : (k + 1) * M ≤ K * M := Nat.mul_le_mul_right M (by omega)
          exact this.trans (Nat.div_mul_le_self X M)
        by_contra hall
        push Not at hall
        have hconst : ∀ j < M, (k * M + 1 + j ∈ G ↔ k * M + 1 ∈ G) := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hnb := hall (k * M + 1 + j)
            have hne : ¬ ((k * M + 1 + j ∈ G ∧ k * M + 1 + j + 1 ∉ G) ∨ (k * M + 1 + j ∉ G ∧ k * M + 1 + j + 1 ∈ G)) := by
              intro hbd
              have hlt : k * M + 1 + j + 1 ≤ (k + 1) * M := by nlinarith
              have hmem : k * M + 1 + j ∈ boundarySet G X := by
                simp only [boundarySet, Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨by omega, by omega⟩, hbd⟩
              have := hnb hmem (by omega)
              omega
            have hiff : k * M + 1 + (j + 1) ∈ G ↔ k * M + 1 + j ∈ G := by
              have : k * M + 1 + (j + 1) = k * M + 1 + j + 1 := by omega
              rw [this]; tauto
            exact hiff.trans hprev
        exact hG₂ ((hconst j₂ hj₂).mpr ((hconst j₁ hj₁).mp hG₁))
      let pick (k : ℕ) : ℕ :=
        if h : k ∈ mixedBlocks then Classical.choose (hex_b k h) else 0
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro k hk
        have hk' : k ∈ mixedBlocks := hk
        dsimp only [pick]; rw [dite_eq_left hk']
        exact (Classical.choose_spec (hex_b k hk')).1
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk₁' : k₁ ∈ mixedBlocks := hk₁
        have hk₂' : k₂ ∈ mixedBlocks := hk₂
        dsimp only [pick] at heq
        rw [dite_eq_left hk₁', dite_eq_left hk₂'] at heq
        have h1 := (Classical.choose_spec (hex_b k₁ hk₁')).2
        have h2 := (Classical.choose_spec (hex_b k₂ hk₂')).2
        rw [heq] at h1
        by_contra hne
        have hlt_or : k₁ + 1 ≤ k₂ ∨ k₂ + 1 ≤ k₁ := by omega
        rcases hlt_or with h | h
        · have : (k₁ + 1) * M ≤ k₂ * M := Nat.mul_le_mul_right M h
          omega
        · have : (k₂ + 1) * M ≤ k₁ * M := Nat.mul_le_mul_right M h
          omega
    -- Lower bound: `M * pureBlocks.card ≤ |G ∩ [1, X]|`
    have hlow_nat : pureBlocks.card * M ≤ ((Finset.Icc 1 X).filter (· ∈ G)).card := by
      have hcard : (pureBlocks ×ˢ Finset.range M).card ≤ ((Finset.Icc 1 X).filter (· ∈ G)).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1 * M + 1 + p.2) ?_ ?_
        · intro ⟨k, j⟩ hkj
          rcases Finset.mem_product.mp hkj with ⟨hk, hj⟩
          rcases Finset.mem_filter.mp hk with ⟨hkR, hall⟩
          have hkK := Finset.mem_range.mp hkR
          have hjM := Finset.mem_range.mp hj
          have hkM_le : (k + 1) * M ≤ X := (Nat.mul_le_mul_right M (by omega : k + 1 ≤ K)).trans (Nat.div_mul_le_self X M)
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          dsimp only
          exact ⟨⟨by omega, by nlinarith⟩, hall j hjM⟩
        · intro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ heq
          have hj₁ := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
          have hj₂ := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
          dsimp only at heq
          have hq : k₁ = k₂ := by
            by_contra hne
            rcases (show k₁ + 1 ≤ k₂ ∨ k₂ + 1 ≤ k₁ by omega) with h | h
            · have := Nat.mul_le_mul_right M h; nlinarith
            · have := Nat.mul_le_mul_right M h; nlinarith
          subst hq
          exact Prod.ext rfl (by omega)
      simpa [Finset.card_product] using hcard
    -- Upper bound: `|G ∩ [1, X]| ≤ hitBlocks.card * M + (X - K * M)`
    have hup_nat : ((Finset.Icc 1 X).filter (· ∈ G)).card ≤ hitBlocks.card * M + (X - K * M) := by
      have hsub : (Finset.Icc 1 X).filter (· ∈ G) ⊆
          (hitBlocks.biUnion (fun k => Finset.Icc (k * M + 1) ((k + 1) * M))) ∪ Finset.Ioc (K * M) X := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnG⟩
        rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
        rw [Finset.mem_union]
        by_cases hle : n ≤ K * M
        · left
          let k := (n - 1) / M
          let j := (n - 1) % M
          have hjM : j < M := Nat.mod_lt _ (by omega)
          have hnj : k * M + 1 + j = n := by
            have := Nat.div_add_mod (n - 1) M; dsimp only [k, j]; rw [mul_comm] at this; omega
          have hkK : k < K := by
            have : k * M < K * M := by nlinarith
            exact (Nat.mul_lt_mul_right (by omega : 0 < M)).mp this
          rw [Finset.mem_biUnion]
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, j, hjM, by rwa [hnj]⟩,
            Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩⟩
        · right; exact Finset.mem_Ioc.mpr ⟨by omega, hnX⟩
      calc ((Finset.Icc 1 X).filter (· ∈ G)).card
          ≤ ((hitBlocks.biUnion (fun k => Finset.Icc (k * M + 1) ((k + 1) * M))) ∪ Finset.Ioc (K * M) X).card :=
            Finset.card_le_card hsub
        _ ≤ (hitBlocks.biUnion (fun k => Finset.Icc (k * M + 1) ((k + 1) * M))).card + (Finset.Ioc (K * M) X).card :=
            Finset.card_union_le _ _
        _ ≤ (∑ _k ∈ hitBlocks, M) + (X - K * M) := by
            rw [Nat.card_Ioc]
            refine Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_)) _
            rw [Nat.card_Icc]
            have : (k + 1) * M = k * M + M := by ring
            omega
        _ = hitBlocks.card * M + (X - K * M) := by simp
    have hrem : X - K * M < M := by
      have := Nat.div_add_mod X M
      have hmod := Nat.mod_lt X (by omega : 0 < M)
      dsimp only [K]; rw [mul_comm] at this; omega
    have hKM_le : (K : ℝ) * (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X M
    have hKM_ge : (X : ℝ) - (M : ℝ) ≤ (K : ℝ) * (M : ℝ) := by
      have : X ≤ K * M + M := by omega
      have : (X : ℝ) ≤ (K : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast this
      linarith
    have hf_le1 : disjointBlockHitFrac G M X ≤ 1 := by
      unfold disjointBlockHitFrac
      rw [div_le_one hK_pos_r]
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range K))
    have hf_nn : 0 ≤ disjointBlockHitFrac G M X := by unfold disjointBlockHitFrac; positivity
    have hbd := hpart1 G hG X hX
    have hhit_le_pure : (hitBlocks.card : ℝ) ≤ (pureBlocks.card : ℝ) + ((boundarySet G X).card : ℝ) := by
      have h1 : hitBlocks.card ≤ pureBlocks.card + mixedBlocks.card :=
        (Finset.card_le_card hhit_sub).trans (Finset.card_union_le _ _)
      exact_mod_cast (h1.trans (Nat.add_le_add_left hmixed_le _))
    rw [abs_le]
    constructor
    · -- Lower bound: `f_M - |G ∩ [1, X]|/X ≤ C_* M / √(log X) + M / X`
      have hlow_r : (pureBlocks.card : ℝ) * (M : ℝ) ≤ (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) := by
        exact_mod_cast hlow_nat
      have h1 : disjointBlockHitFrac G M X * ((K : ℝ) * (M : ℝ)) = (hitBlocks.card : ℝ) * (M : ℝ) := by
        unfold disjointBlockHitFrac
        have hK_ne : ((X / M : ℕ) : ℝ) ≠ 0 := hK_pos_r.ne'
        dsimp only [hitBlocks, K]
        field_simp [hK_ne]
      have h2 : disjointBlockHitFrac G M X * ((X : ℝ) - (M : ℝ)) ≤ (hitBlocks.card : ℝ) * (M : ℝ) :=
        (mul_le_mul_of_nonneg_left hKM_ge hf_nn).trans_eq h1
      have h3 : (hitBlocks.card : ℝ) * (M : ℝ) ≤ (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + ((boundarySet G X).card : ℝ) * (M : ℝ) := by
        nlinarith [hhit_le_pure, hlow_r]
      have h4 : disjointBlockHitFrac G M X * (X : ℝ) - (M : ℝ) ≤
          (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) + ((boundarySet G X).card : ℝ) * (M : ℝ) := by
        nlinarith [hf_le1, h2, h3]
      have hdiv := div_le_div_of_nonneg_right h4 hX_pos.le
      have hbd_mul : (((boundarySet G X).card : ℝ) * (M : ℝ)) / (X : ℝ) ≤
          C_star * (M : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
        rw [show (((boundarySet G X).card : ℝ) * (M : ℝ)) / (X : ℝ) = boundaryDensity G X * (M : ℝ) by
          unfold boundaryDensity; ring]
        calc boundaryDensity G X * (M : ℝ)
            ≤ (C_star / Real.sqrt (Real.log (X : ℝ))) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right hbd hM_pos.le
          _ = C_star * (M : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by ring
      rw [sub_div, add_div, mul_div_cancel_right₀ _ hX_pos.ne'] at hdiv
      linarith
    · -- Upper bound: `|G ∩ [1, X]|/X - f_M ≤ M / X ≤ C_* M / √(log X) + M / X`
      have hup_r : (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) ≤ (hitBlocks.card : ℝ) * (M : ℝ) + (M : ℝ) := by
        have : ((Finset.Icc 1 X).filter (· ∈ G)).card ≤ hitBlocks.card * M + M :=
          hup_nat.trans (Nat.add_le_add_left hrem.le _)
        exact_mod_cast this
      have h1 : (hitBlocks.card : ℝ) * (M : ℝ) ≤ disjointBlockHitFrac G M X * (X : ℝ) := by
        have : (hitBlocks.card : ℝ) * (M : ℝ) = disjointBlockHitFrac G M X * ((K : ℝ) * (M : ℝ)) := by
          unfold disjointBlockHitFrac
          have hK_ne : ((X / M : ℕ) : ℝ) ≠ 0 := hK_pos_r.ne'
          dsimp only [hitBlocks, K]
          field_simp [hK_ne]
        rw [this]; exact mul_le_mul_of_nonneg_left hKM_le hf_nn
      have hdiv : (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ) ≤
          disjointBlockHitFrac G M X + (M : ℝ) / (X : ℝ) := by
        calc (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ)
            ≤ (disjointBlockHitFrac G M X * (X : ℝ) + (M : ℝ)) / (X : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hX_pos.le
          _ = disjointBlockHitFrac G M X + (M : ℝ) / (X : ℝ) := by
              rw [add_div, mul_div_cancel_right₀ _ hX_pos.ne']
      have hnn : 0 ≤ C_star * (M : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      linarith
  -- Part 3: Exact quadratic L^1 inequality
  have hpart3 : ∀ (G : Set ℕ), G.Nonempty → IsGrandOrbitClosed G → ∀ X : ℕ, 16 ≤ X →
      missingDensity G X ≤
        Real.sqrt ((2 * boundaryDensity G X + 4 / (X : ℝ)) * meanDist G X) ∧
      missingDensity G X ≤
        Real.sqrt ((2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist G X) := by
    intro G hGne hG X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hgd := (gap_decomposition_bounds hGne X).1
    have h2s : (2 : ℝ) * (((Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))).card : ℝ) ≤
        ((boundarySet G X).card : ℝ) + 2 := by exact_mod_cast two_mul_starts_le_boundary G X
    have hmiss_eq : (((Finset.Icc 1 X).filter (· ∉ G)).card : ℝ) / (X : ℝ) = missingDensity G X := by
      unfold missingDensity
      have hc := card_filter_add_not (Finset.Icc 1 X) (· ∈ G)
      rw [Nat.card_Icc, show X + 1 - 1 = X by omega] at hc
      have hcr : (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) +
          (((Finset.Icc 1 X).filter (· ∉ G)).card : ℝ) = (X : ℝ) := by exact_mod_cast hc
      field_simp [hX_pos.ne']; linarith
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hsq_le : (missingDensity G X) ^ 2 ≤ (2 * boundaryDensity G X + 4 / (X : ℝ)) * meanDist G X := by
      rw [← hmiss_eq, div_pow]
      unfold boundaryDensity meanDist
      have hnum : (((Finset.Icc 1 X).filter (· ∉ G)).card : ℝ) ^ 2 ≤
          (2 * ((boundarySet G X).card : ℝ) + 4) * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) := by
        calc (((Finset.Icc 1 X).filter (· ∉ G)).card : ℝ) ^ 2
            ≤ (2 * (2 * (((Finset.Icc 1 X).filter (fun a => a ∉ G ∧ (a = 1 ∨ a - 1 ∈ G))).card : ℝ))) *
                ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) := by linarith [hgd]
          _ ≤ (2 * (((boundarySet G X).card : ℝ) + 2)) * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hsum_nn
          _ = (2 * ((boundarySet G X).card : ℝ) + 4) * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ) := by ring
      have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg (X : ℝ))
      refine hdiv.trans_eq ?_
      field_simp [hX_pos.ne']
    have h1 : missingDensity G X ≤ Real.sqrt ((2 * boundaryDensity G X + 4 / (X : ℝ)) * meanDist G X) :=
      Real.le_sqrt_of_sq_le hsq_le
    have hbd := hpart1 G hG X hX
    have hmd_nn : 0 ≤ meanDist G X := by unfold meanDist; exact mul_nonneg (by positivity) hsum_nn
    have h2 : missingDensity G X ≤
        Real.sqrt ((2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist G X) := by
      refine h1.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hmd_nn))
      have h2bd := mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (C_star / Real.sqrt (Real.log (X : ℝ))) = 2 * C_star / Real.sqrt (Real.log (X : ℝ)) by ring]
    exact ⟨h1, h2⟩
  -- Part 4: `meanDist / √(log X) → 0` or `maxGap / √(log X) → 0` implies `d(G) = 1`
  have hpart4 : ∀ (G : Set ℕ), G.Nonempty → IsGrandOrbitClosed G →
      (Filter.Tendsto (fun X : ℕ => meanDist G X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0) ∨
       Filter.Tendsto (fun X : ℕ => (maxGap G X : ℝ) / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) := by
    intro G hGne hG hor
    -- Show `meanDist G X / √(log X) → 0` in both cases!
    have hmd_lim : Filter.Tendsto (fun X : ℕ => meanDist G X / Real.sqrt (Real.log (X : ℝ)))
        Filter.atTop (nhds 0) := by
      rcases hor with hmd | hgap
      · exact hmd
      · -- Note `G` contains some element `g₀`; if `g₀ = 0`, wait: `G.Nonempty` might only have `0 ∈ G`?
        -- Even if `0 ∈ G`, `∀ n ∈ [1, X], pointDist G n ≤ maxGap G X` if `∃ g ∈ [1, X], g ∈ G`;
        -- if `G ∩ [1, X] = ∅`, then `maxGap G X = X`, contradicting `maxGap G X / √(log X) → 0`!
        have hGX_ev : ∀ᶠ X : ℕ in Filter.atTop, ∃ g ∈ Finset.Icc 1 X, g ∈ G := by
          have hlim_inf : Filter.Tendsto (fun X : ℕ => (X : ℝ) / Real.sqrt (Real.log (X : ℝ)))
              Filter.atTop Filter.atTop := by
            refine Filter.tendsto_atTop_mono' Filter.atTop ?_
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
            filter_upwards [Filter.eventually_ge_atTop 16] with X hX
            obtain ⟨_, _, hlog_pos, _, hsqrt_log_le⟩ := log_scale_bounds hX
            have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
            calc Real.sqrt (X : ℝ) * Real.sqrt (Real.log (X : ℝ))
                ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_log_le (Real.sqrt_nonneg _)
              _ = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
          have h1 := (Filter.tendsto_atTop.mp hlim_inf) 2
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hgap) 1 one_pos
          filter_upwards [h1, Filter.eventually_ge_atTop N₂, Filter.eventually_ge_atTop 16] with X hX1 hX2_ge hX16
          have hX2 := hN₂ X hX2_ge
          by_contra hnone
          push Not at hnone
          have hmg : maxGap G X = X := by
            apply le_antisymm
            · refine Finset.sup_le fun p hp => ?_
              split_ifs with h
              · rcases Finset.mem_Icc.mp (Finset.mem_product.mp hp).1 with ⟨h1, _⟩
                rcases Finset.mem_Icc.mp (Finset.mem_product.mp hp).2 with ⟨_, h2⟩
                omega
              · exact Nat.zero_le X
            · have hmem : (1, X) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X :=
                Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
              have hle := Finset.le_sup (f := fun p : ℕ × ℕ =>
                if p.1 ≤ p.2 ∧ ∀ m ∈ Finset.Icc p.1 p.2, m ∉ G then p.2 - p.1 + 1 else 0) hmem
              have hcond : 1 ≤ X ∧ ∀ m ∈ Finset.Icc 1 X, m ∉ G := ⟨by omega, hnone⟩
              rw [ite_eq_left hcond] at hle
              change X - 1 + 1 ≤ maxGap G X at hle
              omega
          rw [hmg, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hX2
          linarith
        refine squeeze_zero' ?_ ?_ hgap
        · filter_upwards [Filter.eventually_ge_atTop 16] with X _
          unfold meanDist
          exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
        · filter_upwards [hGX_ev, Filter.eventually_ge_atTop 16] with X hGX hX
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          unfold meanDist
          have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
          calc (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X, (pointDist G n : ℝ)
              ≤ (X : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 X, (maxGap G X : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => by exact_mod_cast pointDist_le_maxGap hGne X hGX n hn) (by positivity)
            _ = (maxGap G X : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, show X + 1 - 1 = X by omega, nsmul_eq_mul, inv_mul_cancel_left₀ hX_pos.ne']
    have hmiss_lim : Filter.Tendsto (fun X : ℕ => missingDensity G X) Filter.atTop (nhds 0) := by
      have hrhs_lim : Filter.Tendsto (fun X : ℕ =>
          Real.sqrt ((2 * C_star + 4) * (meanDist G X / Real.sqrt (Real.log (X : ℝ)))))
          Filter.atTop (nhds 0) := by
        have hmul0 : Filter.Tendsto (fun X : ℕ => (2 * C_star + 4) * (meanDist G X / Real.sqrt (Real.log (X : ℝ))))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using hmd_lim.const_mul (2 * C_star + 4)
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul0
      refine squeeze_zero' ?_ ?_ hrhs_lim
      · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
        unfold missingDensity
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hle : (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega))
        rw [sub_nonneg, div_le_one hX_pos]; exact hle
      · filter_upwards [Filter.eventually_ge_atTop 16] with X hX
        refine (hpart3 G hGne hG X hX).2.trans (Real.sqrt_le_sqrt ?_)
        obtain ⟨_, _, hlog_pos, _, hsqrt_log_le⟩ := log_scale_bounds hX
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hmd_nn : 0 ≤ meanDist G X := by
          unfold meanDist; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        have h4_le : 4 / (X : ℝ) ≤ 4 / Real.sqrt (Real.log (X : ℝ)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlog_pos) ?_
          have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
          have h1 : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
            have := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (X : ℝ) ^ 2 by nlinarith)
            rwa [Real.sqrt_sq hX_pos.le] at this
          exact hsqrt_log_le.trans h1
        have hsum : 2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ) ≤
            (2 * C_star + 4) / Real.sqrt (Real.log (X : ℝ)) := by
          linarith [show (2 * C_star + 4) / Real.sqrt (Real.log (X : ℝ)) =
            2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / Real.sqrt (Real.log (X : ℝ)) by ring]
        calc (2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist G X
            ≤ ((2 * C_star + 4) / Real.sqrt (Real.log (X : ℝ))) * meanDist G X :=
              mul_le_mul_of_nonneg_right hsum hmd_nn
          _ = (2 * C_star + 4) * (meanDist G X / Real.sqrt (Real.log (X : ℝ))) := by ring
    have hrew : (fun X : ℕ => (((Finset.Icc 1 X).filter (· ∈ G)).card : ℝ) / (X : ℝ)) =
        fun X : ℕ => 1 - missingDensity G X := by ext X; unfold missingDensity; ring
    rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub hmiss_lim
  -- Part 5: Converse for BasinOne counterexamples
  have hpart5 : ∀ δ : ℝ, 0 < δ → (∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ δ ≤ missingDensity BasinOne X) →
      ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        (δ / C_star) * Real.sqrt (Real.log (X : ℝ)) ≤ (maxGap BasinOne X : ℝ) ∧
        (δ ^ 2 / (3 * C_star)) * Real.sqrt (Real.log (X : ℝ)) ≤ meanDist BasinOne X := by
    intro δ hδ hfreq X₀
    -- Pick `X₁ ≥ max X₀ 16` so `4 / X ≤ C_star / √(log X)` (since `√(log X) / X → 0` and `C_star ≥ 1`)!
    have hlim0 : Filter.Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ)) / (X : ℝ)) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨16, fun X _ => by positivity⟩)
        (Filter.eventually_atTop.mpr ⟨16, fun X hX => ?_⟩)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      obtain ⟨_, _, _, _, hsqrt_log_le⟩ := log_scale_bounds hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
      have hne : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
      calc Real.sqrt (Real.log (X : ℝ)) / (X : ℝ)
          ≤ Real.sqrt (X : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right hsqrt_log_le hX_pos.le
        _ = 1 / Real.sqrt (X : ℝ) := by field_simp [hX_pos.ne', hne]; linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim0) (C_star / 4) (by positivity)
    obtain ⟨X, hX_ge, hX_miss⟩ := hfreq (max (max X₀ 16) N₁)
    have hX16 : 16 ≤ X := le_trans (le_trans (le_max_right X₀ 16) (le_max_left _ N₁)) hX_ge
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    obtain ⟨_, _, hlog_pos, _, _⟩ := log_scale_bounds hX16
    have hsqrt_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hsmall : Real.sqrt (Real.log (X : ℝ)) / (X : ℝ) ≤ C_star / 4 := by
      have hd := hN₁ X (le_trans (le_max_right _ N₁) hX_ge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd.le
    have h4X_le : 4 / (X : ℝ) ≤ C_star / Real.sqrt (Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ hX_pos hsqrt_pos]
      have := (div_le_div_iff₀ hX_pos (by norm_num : (0 : ℝ) < 4)).mp hsmall
      linarith
    have hBne : BasinOne.Nonempty := ⟨1, 0, rfl⟩
    refine ⟨X, le_trans (le_trans (le_max_left X₀ 16) (le_max_left _ N₁)) hX_ge, ?_, ?_⟩
    · -- Lower bound on `maxGap BasinOne X`
      have hmg := (gap_decomposition_bounds hBne X).2
      have h2s : (2 : ℝ) * (((Finset.Icc 1 X).filter (fun a => a ∉ BasinOne ∧ (a = 1 ∨ a - 1 ∈ BasinOne))).card : ℝ) ≤
          ((boundarySet BasinOne X).card : ℝ) + 2 := by exact_mod_cast two_mul_starts_le_boundary BasinOne X
      have hbd := hpart1 BasinOne isGrandOrbitClosed_basinOne X hX16
      have hstarts_le : (((Finset.Icc 1 X).filter (fun a => a ∉ BasinOne ∧ (a = 1 ∨ a - 1 ∈ BasinOne))).card : ℝ) ≤
          C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
        have h1 : ((boundarySet BasinOne X).card : ℝ) ≤ C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
          unfold boundaryDensity at hbd
          have := (div_le_iff₀ hX_pos).mp hbd
          linarith [show C_star / Real.sqrt (Real.log (X : ℝ)) * (X : ℝ) = C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) by ring]
        have h2 : (2 : ℝ) ≤ C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by
          have := (div_le_iff₀ hX_pos).mp h4X_le
          linarith [show C_star / Real.sqrt (Real.log (X : ℝ)) * (X : ℝ) = C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) by ring]
        linarith
      have hmiss_card : δ * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (· ∉ BasinOne)).card : ℝ) := by
        unfold missingDensity at hX_miss
        have hc := card_filter_add_not (Finset.Icc 1 X) (· ∈ BasinOne)
        rw [Nat.card_Icc, show X + 1 - 1 = X by omega] at hc
        have hcr : (((Finset.Icc 1 X).filter (· ∈ BasinOne)).card : ℝ) +
            (((Finset.Icc 1 X).filter (· ∉ BasinOne)).card : ℝ) = (X : ℝ) := by exact_mod_cast hc
        have := mul_le_mul_of_nonneg_right hX_miss hX_pos.le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hX_pos.ne'] at this
        linarith
      have hm_r : (((Finset.Icc 1 X).filter (· ∉ BasinOne)).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun a => a ∉ BasinOne ∧ (a = 1 ∨ a - 1 ∈ BasinOne))).card : ℝ) * (maxGap BasinOne X : ℝ) := by
        exact_mod_cast hmg
      have hchain : δ * (X : ℝ) ≤ (C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))) * (maxGap BasinOne X : ℝ) :=
        hmiss_card.trans (hm_r.trans (mul_le_mul_of_nonneg_right hstarts_le (Nat.cast_nonneg _)))
      have hpos_f : 0 < C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      have hdiv := (div_le_iff₀ hpos_f).mpr (by linarith : δ * (X : ℝ) ≤ (maxGap BasinOne X : ℝ) * (C_star * (X : ℝ) / Real.sqrt (Real.log (X : ℝ))))
      refine (le_of_eq ?_).trans hdiv
      field_simp [hCstar_pos.ne', hX_pos.ne', hsqrt_pos.ne']
    · -- Lower bound on `meanDist BasinOne X`
      have hq := (hpart3 BasinOne hBne isGrandOrbitClosed_basinOne X hX16).2
      have hmd_nn : 0 ≤ meanDist BasinOne X := by
        unfold meanDist; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hsq : δ ^ 2 ≤ (2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist BasinOne X := by
        have hle : δ ≤ Real.sqrt ((2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist BasinOne X) :=
          hX_miss.trans hq
        have h1 := pow_le_pow_left₀ hδ.le hle 2
        rwa [Real.sq_sqrt (mul_nonneg (by positivity) hmd_nn)] at h1
      have h3C : (2 * C_star / Real.sqrt (Real.log (X : ℝ)) + 4 / (X : ℝ)) * meanDist BasinOne X ≤
          (3 * C_star / Real.sqrt (Real.log (X : ℝ))) * meanDist BasinOne X := by
        refine mul_le_mul_of_nonneg_right ?_ hmd_nn
        linarith [show 3 * C_star / Real.sqrt (Real.log (X : ℝ)) =
          2 * C_star / Real.sqrt (Real.log (X : ℝ)) + C_star / Real.sqrt (Real.log (X : ℝ)) by ring]
      have hfin : δ ^ 2 ≤ (3 * C_star / Real.sqrt (Real.log (X : ℝ))) * meanDist BasinOne X := hsq.trans h3C
      have hpos3 : 0 < 3 * C_star / Real.sqrt (Real.log (X : ℝ)) := by positivity
      have hdiv := (div_le_iff₀ hpos3).mpr (by linarith : δ ^ 2 ≤ meanDist BasinOne X * (3 * C_star / Real.sqrt (Real.log (X : ℝ))))
      refine (le_of_eq ?_).trans hdiv
      field_simp [hCstar_pos.ne', hsqrt_pos.ne']
  exact ⟨C_star, hCstar_pos, hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-! ### Pillar 1, Theorem 3: `3x - 1` Coarsening, Non-Planar Arratia Separation, & Depth-`D` Backward-Tree Barrier -/

/-- Horizon-`L` synchronous equivalence on `ℤ` under compressed `T_plus`. -/
def syncEq (L : ℕ) (x y : ℤ) : Prop :=
  K_plus L x = K_plus L y ∧ T_plus^[L] x = T_plus^[L] y

/-- Maximum synchronous equivalence-class size inside `[r, r + M - 1]` at horizon `L`. -/
noncomputable def maxSyncClusterSize (L M r : ℕ) : ℕ :=
  (Finset.range M).sup (fun i => ((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card)

/-- Depth-`D` backward tree of `1` under compressed `T_plus`. -/
def backwardTree (D : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ t ≤ D, T_plus^[t] (n : ℤ) = 1}

/-- Horizon-`L` value-coalescence closure of `S` inside `[1, X]`. -/
def syncValClosure (L X : ℕ) (S : Set ℕ) : Set ℕ :=
  {n : ℕ | n ∈ Finset.Icc 1 X ∧ ∃ s ∈ S, s ∈ Finset.Icc 1 X ∧ T_plus^[L] (n : ℤ) = T_plus^[L] (s : ℤ)}

private lemma T_plus_iter_one_mem (m : ℕ) : T_plus^[m] 1 = 1 ∨ T_plus^[m] 1 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h1 | h2
    · rw [h1]; right; decide
    · rw [h2]; left; decide

private lemma syncEq_shift_mod (L : ℕ) (k : ℤ) (x y : ℤ) :
    syncEq L (2 ^ L * k + x) (2 ^ L * k + y) ↔ syncEq L x y := by
  have hx := theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k x L
  have hy := theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0 k y L
  unfold syncEq
  rw [hx.1, hx.2.1, hy.1, hy.2.1]
  constructor
  · rintro ⟨hK, hT⟩
    refine ⟨hK, ?_⟩
    rw [hK] at hT; linarith
  · rintro ⟨hK, hT⟩
    exact ⟨hK, by rw [hK, hT]⟩

private lemma card_filter_shift_range (L i : ℕ) (P : ℤ → Prop) [DecidablePred P]
    (hper : ∀ k r : ℤ, P (2 ^ L * k + r) ↔ P r) :
    ((Finset.range (2 ^ L)).filter (fun r : ℕ => P ((r + i : ℕ) : ℤ))).card =
    ((Finset.range (2 ^ L)).filter (fun r : ℕ => P (r : ℤ))).card := by
  have h2pos : 0 < 2 ^ L := pow_pos (by omega) L
  refine Finset.card_bij (fun r _ => (r + i) % 2 ^ L) ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hP⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2pos), ?_⟩
    have hdiv : ((r + i : ℕ) : ℤ) = 2 ^ L * (((r + i) / 2 ^ L : ℕ) : ℤ) + (((r + i) % 2 ^ L : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (r + i) (2 ^ L)).symm
    rw [hdiv] at hP
    exact (hper _ _).mp hP
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod : (r₁ + i) % 2 ^ L = (r₂ + i) % 2 ^ L := heq
    have hme : r₁ + i ≡ r₂ + i [MOD 2 ^ L] := hmod
    have hme' := Nat.ModEq.add_right_cancel' i hme
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hme'
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsR, hPs⟩
    have hs_lt := Finset.mem_range.mp hsR
    let r := (s + 2 ^ L - i % 2 ^ L) % 2 ^ L
    have hr_lt : r < 2 ^ L := Nat.mod_lt _ h2pos
    have hri_mod : (r + i) % 2 ^ L = s := by
      have hi_lt : i % 2 ^ L < 2 ^ L := Nat.mod_lt _ h2pos
      have h1 : (r + i) % 2 ^ L = ((s + 2 ^ L - i % 2 ^ L) + i % 2 ^ L) % 2 ^ L := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (s + 2 ^ L - i % 2 ^ L) (i % 2 ^ L), Nat.mod_mod]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, hri_mod⟩
    have hdiv : ((r + i : ℕ) : ℤ) = 2 ^ L * (((r + i) / 2 ^ L : ℕ) : ℤ) + (s : ℤ) := by
      rw [← hri_mod]; exact_mod_cast (Nat.div_add_mod (r + i) (2 ^ L)).symm
    rw [hdiv]
    exact (hper _ _).mpr hPs

/-- **Pillar 1, Theorem 3 (`theorem_three_x_minus_one_coarsening_arratia_separation_and_backward_tree_barrier`):**
1. **Unconditional `3x - 1` Boundary Decay:** There exists `C_* > 0` such that for EVERY
   `iterMinus`-grand-orbit-invariant basin partition `b : ℕ → ι` and EVERY `X ≥ 16`,
   `B_-(X) = |{n ∈ [1, X - 1] : b n ≠ b (n + 1)}| / X ≤ C_* / √(log X) → 0`;
2. **Rigorous Separation from 1D Planar Arratia:** There exists `C₁ > 0` such that for EVERY
   horizon `L ≥ 1` and window `M ≥ 1`:
   - Contiguous synchronous runs satisfy `E[N_runs([r, r+M], L)] = 1 + M * (1 - c_+^{(1)}(L)) ∈ [1 + M/√(2(L+1)), 1 + C₁ (log 3) M / √L]`,
   - Non-planar giant-cluster fraction satisfies `E[|C_max([r, r+M-1], L)| / M] ≥ 1 - C₁ log(M + 2) / √L`
     (in particular, at `M = L`, `E[|C_max| / L] ≥ 1 - C₁ log(L + 2) / √L → 1`, strictly separating
     Collatz from 1D planar Arratia's `O(L^{-1/2} log L) → 0`!);
3. **Exact Zero-Amplification Barrier for Depth-`D` Backward Trees:** For EVERY `X ≥ 1`, `L ≥ 1`,
   and `D ≥ L + 1`, `syncValClosure L X (backwardTree D) = {n ∈ [1, X] | n ∈ backwardTree D}`
   (exact amplification factor `= 1`)! -/
theorem theorem_three_x_minus_one_coarsening_arratia_separation_and_backward_tree_barrier :
    (∃ C_star : ℝ, 0 < C_star ∧
      ∀ {ι : Type*} (b : ℕ → ι), IsGrandOrbitInvariantMinus b →
        (∀ X : ℕ, 16 ≤ X →
          (((Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1))).card : ℝ) / (X : ℝ) ≤
            C_star / Real.sqrt (Real.log (X : ℝ))) ∧
        Filter.Tendsto
          (fun X : ℕ => (((Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1))).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 0)) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧
      (∀ L M : ℕ, 1 ≤ L → 1 ≤ M →
        (1 + (M : ℝ) / Real.sqrt (2 * ((L : ℝ) + 1)) ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
            (1 + ∑ j ∈ Finset.range M, if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0)) ∧
        (((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
            (1 + ∑ j ∈ Finset.range M, if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) ≤
          1 + C₁ * Real.log 3 * (M : ℝ) / Real.sqrt (L : ℝ)) ∧
        1 - C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (maxSyncClusterSize L M r : ℝ) / (M : ℝ)) ∧
      Filter.Tendsto
        (fun L : ℕ => ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (maxSyncClusterSize L L r : ℝ) / (L : ℝ))
        Filter.atTop (nhds 1)) ∧
    (∀ X L D : ℕ, 1 ≤ X → 1 ≤ L → L + 1 ≤ D →
      syncValClosure L X (backwardTree D) = {n : ℕ | n ∈ Finset.Icc 1 X ∧ n ∈ backwardTree D}) := by
  obtain ⟨C₁, hC₁_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Unconditional 3x - 1 boundary decay
    let C_star : ℝ := 2 * C₁ * Real.log 3 + 1
    have hCstar_pos : 0 < C_star := by
      dsimp only [C_star]; have : 0 < Real.log 3 := Real.log_pos (by norm_num); positivity
    refine ⟨C_star, hCstar_pos, fun {ι} b hb => ?_⟩
    have hbound : ∀ X : ℕ, 16 ≤ X →
        (((Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1))).card : ℝ) / (X : ℝ) ≤
          C_star / Real.sqrt (Real.log (X : ℝ)) := by
      intro X hX
      let L := Nat.log 2 X / 2
      obtain ⟨hL1, h2L_le, hlog_pos, hinv_sqrt, hsqrt_log_le⟩ := log_scale_bounds hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hsub : (Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1)) ⊆
          (Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 (-1) 1 L ((n + 0 : ℕ) : ℤ)) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hne⟩
        rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, by omega⟩, ?_⟩
        intro hc
        have hsync := iterMinus_sync_of_coalPred (L := L) (n := n) (h := 1) hn1 (by simpa using hc)
        exact hne (hb (n + 1) n _ (by omega) hn1 hsync).symm
      have hcnt := shift_non_coal_count_le (-1) coalPred_minus_shift 0 1 L X
      have hcm : c_qb 3 (-1) 1 L = c_plus 1 L := by
        have := (hrate L hL1 1 (by omega)).2.1
        unfold c_minus at this; linarith
      rw [hcm] at hcnt
      have hcard_le : (((Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1))).card : ℝ) ≤
          (1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans hcnt
      have hrate1 : 1 - c_plus 1 L ≤ C₁ * Real.log 3 / Real.sqrt (L : ℝ) := by
        have h := (hrate L hL1 1 (by omega)).2.2
        simpa only [Int.cast_one, abs_one, show (1 : ℝ) + 2 = 3 by norm_num] using h
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h1sub_le : 1 - c_plus 1 L ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by
        calc 1 - c_plus 1 L ≤ C₁ * Real.log 3 * (1 / Real.sqrt (L : ℝ)) := by
              linarith [hrate1, mul_one_div (C₁ * Real.log 3) (Real.sqrt (L : ℝ))]
          _ ≤ C₁ * Real.log 3 * (2 / Real.sqrt (Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_sqrt (mul_nonneg hC₁_pos.le hlog3_nn)
          _ = 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) := by ring
      have h2L_div : (2 ^ L : ℝ) / (X : ℝ) ≤ 1 / Real.sqrt (Real.log (X : ℝ)) := by
        have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        have hne : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
        calc (2 ^ L : ℝ) / (X : ℝ) ≤ Real.sqrt (X : ℝ) / (X : ℝ) :=
              div_le_div_of_nonneg_right h2L_le hX_pos.le
          _ = 1 / Real.sqrt (X : ℝ) := by field_simp [hX_pos.ne', hne]; linarith
          _ ≤ 1 / Real.sqrt (Real.log (X : ℝ)) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlog_pos) hsqrt_log_le
      calc (((Finset.Icc 1 (X - 1)).filter (fun n => b n ≠ b (n + 1))).card : ℝ) / (X : ℝ)
          ≤ ((1 - c_plus 1 L) * (X : ℝ) + (2 ^ L : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hX_pos.le
        _ = (1 - c_plus 1 L) + (2 ^ L : ℝ) / (X : ℝ) := by field_simp [hX_pos.ne']
        _ ≤ 2 * C₁ * Real.log 3 / Real.sqrt (Real.log (X : ℝ)) + 1 / Real.sqrt (Real.log (X : ℝ)) :=
            add_le_add h1sub_le h2L_div
        _ = C_star / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [C_star]; ring
    refine ⟨hbound, squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨16, hbound⟩) ?_⟩
    exact tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · -- Part 2: Contiguous runs + non-planar giant-cluster separation from 1D Arratia
    have hL_M : ∀ L M : ℕ, 1 ≤ L → 1 ≤ M →
        (1 + (M : ℝ) / Real.sqrt (2 * ((L : ℝ) + 1)) ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
            (1 + ∑ j ∈ Finset.range M, if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0)) ∧
        (((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
            (1 + ∑ j ∈ Finset.range M, if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) ≤
          1 + C₁ * Real.log 3 * (M : ℝ) / Real.sqrt (L : ℝ)) ∧
        1 - C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (maxSyncClusterSize L M r : ℝ) / (M : ℝ) := by
      intro L M hL hM
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      -- Exact shift-averaged non-coalescence identity for any `i, j`:
      have hshift_nc : ∀ (i d : ℕ),
          ((2 : ℝ) ^ L)⁻¹ * (((Finset.range (2 ^ L)).filter (fun r : ℕ =>
              ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + i + d : ℕ) : ℤ))).card : ℝ) =
            1 - c_plus (d : ℤ) L := by
        intro i d
        have heq_pred : ∀ x : ℤ, ¬ syncEq L x (x + (d : ℤ)) ↔ ¬ coalPred_qb 3 1 (d : ℤ) L x := by
          intro x; rfl
        have hcard := card_filter_shift_range L i (fun x => ¬ coalPred_qb 3 1 (d : ℤ) L x)
          (fun k r => not_congr (coalPred_plus_shift (d : ℤ) L k r))
        have hrew : (Finset.range (2 ^ L)).filter (fun r : ℕ =>
              ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + i + d : ℕ) : ℤ)) =
            (Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) L ((r + i : ℕ) : ℤ)) := by
          ext r; simp only [Finset.mem_filter, Nat.cast_add]; rfl
        rw [hrew, hcard]
        have hcomp : ((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 (d : ℤ) L (r : ℤ))).card +
            ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) L (r : ℤ))).card = 2 ^ L := by
          rw [card_filter_add_not, Finset.card_range]
        have hcomp_r : (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 (d : ℤ) L (r : ℤ))).card : ℝ) +
            (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 (d : ℤ) L (r : ℤ))).card : ℝ) = (2 : ℝ) ^ L := by
          exact_mod_cast hcomp
        unfold c_plus c_qb
        field_simp [h2L_pos.ne']; linarith
      -- Exact contiguous-run expectation = `1 + M * (1 - c_plus 1 L)`
      have hruns_eq : ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
            (1 + ∑ j ∈ Finset.range M, if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) =
          1 + (M : ℝ) * (1 - c_plus 1 L) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          mul_add, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ h2L_pos.ne', Finset.sum_comm, Finset.mul_sum]
        congr 1
        have hterm : ∀ j ∈ Finset.range M,
            ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L),
              (if ¬ syncEq L ((r + j : ℕ) : ℤ) ((r + j + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) =
            1 - c_plus 1 L := fun j _ => by
          rw [Finset.sum_boole]; exact hshift_nc j 1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hr1 := hrate L hL 1 (by omega)
      have hlog3 : Real.log (|(1 : ℝ)| + 2) = Real.log 3 := by norm_num
      have hruns_lb : 1 + (M : ℝ) / Real.sqrt (2 * ((L : ℝ) + 1)) ≤ 1 + (M : ℝ) * (1 - c_plus 1 L) := by
        have := mul_le_mul_of_nonneg_left hr1.1 hM_pos.le
        linarith [show (M : ℝ) * (1 / Real.sqrt (2 * ((L : ℝ) + 1))) = (M : ℝ) / Real.sqrt (2 * ((L : ℝ) + 1)) by ring]
      have hruns_ub : 1 + (M : ℝ) * (1 - c_plus 1 L) ≤ 1 + C₁ * Real.log 3 * (M : ℝ) / Real.sqrt (L : ℝ) := by
        have h := hr1.2.2
        simp only [Int.cast_one, hlog3] at h
        have := mul_le_mul_of_nonneg_left h hM_pos.le
        linarith [show (M : ℝ) * (C₁ * Real.log 3 / Real.sqrt (L : ℝ)) = C₁ * Real.log 3 * (M : ℝ) / Real.sqrt (L : ℝ) by ring]
      -- Giant-cluster lower bound: `maxSyncClusterSize L M r / M ≥ 1 - (1/M^2) ∑_{i,j < M} 1[¬ syncEq(r+i, r+j)]`
      have hgiant_pt : ∀ r : ℕ,
          1 - (1 / ((M : ℝ) ^ 2)) * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              (if ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ) then (1 : ℝ) else 0) ≤
            (maxSyncClusterSize L M r : ℝ) / (M : ℝ) := by
        intro r
        have havg : (1 / ((M : ℝ) ^ 2)) * ∑ i ∈ Finset.range M,
              (((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) ≤
            (maxSyncClusterSize L M r : ℝ) / (M : ℝ) := by
          have h1 : ∑ i ∈ Finset.range M,
              (((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) ≤
              (M : ℝ) * (maxSyncClusterSize L M r : ℝ) := by
            calc _ ≤ ∑ _i ∈ Finset.range M, (maxSyncClusterSize L M r : ℝ) := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  exact_mod_cast Finset.le_sup (f := fun i =>
                    ((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card) hi
              _ = (M : ℝ) * (maxSyncClusterSize L M r : ℝ) := by simp
          calc _ ≤ (1 / ((M : ℝ) ^ 2)) * ((M : ℝ) * (maxSyncClusterSize L M r : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (maxSyncClusterSize L M r : ℝ) / (M : ℝ) := by field_simp [hM_pos.ne']
        refine (le_of_eq ?_).trans havg
        have hcomp_i : ∀ i ∈ Finset.range M,
            (((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) =
            (M : ℝ) - ∑ j ∈ Finset.range M, (if ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ) then (1 : ℝ) else 0) := by
          intro i _
          rw [Finset.sum_boole]
          have hc := card_filter_add_not (Finset.range M) (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))
          rw [Finset.card_range] at hc
          have hcr : (((Finset.range M).filter (fun j => syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) +
              (((Finset.range M).filter (fun j => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) = (M : ℝ) := by
            exact_mod_cast hc
          linarith
        rw [Finset.sum_congr rfl hcomp_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hM_pos.ne']
      have hgiant_avg : 1 - C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
          ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (maxSyncClusterSize L M r : ℝ) / (M : ℝ) := by
        have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.range (2 ^ L)) => hgiant_pt r
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ L)⁻¹)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          mul_sub, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ h2L_pos.ne', ← Finset.mul_sum,
          mul_left_comm ((2 : ℝ) ^ L)⁻¹ (1 / (M : ℝ) ^ 2)] at hmul
        refine (sub_le_sub_left ?_ 1).trans hmul
        rw [Finset.sum_comm]
        have hswap : ∑ i ∈ Finset.range M, ∑ r ∈ Finset.range (2 ^ L),
              ∑ j ∈ Finset.range M, (if ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ) then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              (((Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_boole _ _
        rw [hswap, Finset.mul_sum]
        have hterm_le : ∀ i ∈ Finset.range M,
            ((2 : ℝ) ^ L)⁻¹ * ∑ j ∈ Finset.range M,
              (((Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ) ≤
            (M : ℝ) * (C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
          intro i hi
          rw [Finset.mul_sum]
          calc _ ≤ ∑ _j ∈ Finset.range M, (C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hiM := Finset.mem_range.mp hi
                have hjM := Finset.mem_range.mp hj
                by_cases hij : i = j
                · subst hij
                  have hemp : (Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + i : ℕ) : ℤ)) = ∅ := by
                    ext r; simp [syncEq]
                  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
                  have : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith)
                  positivity
                · have hsymm : ∀ r : ℕ, (¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ)) ↔
                      (¬ syncEq L ((r + min i j : ℕ) : ℤ) ((r + min i j + (max i j - min i j) : ℕ) : ℤ)) := by
                    intro r
                    by_cases hlt : i ≤ j
                    · rw [min_eq_left hlt, max_eq_right hlt, show r + i + (j - i) = r + j by omega]
                    · rw [min_eq_right (le_of_not_ge hlt), max_eq_left (le_of_not_ge hlt),
                        show r + j + (i - j) = r + i by omega]
                      exact not_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
                  have hfilt : (Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ)) =
                      (Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + min i j : ℕ) : ℤ) ((r + min i j + (max i j - min i j) : ℕ) : ℤ)) := by
                    ext r; simp only [Finset.mem_filter, hsymm]
                  rw [hfilt, hshift_nc (min i j) (max i j - min i j)]
                  have hd_ne : ((max i j - min i j : ℕ) : ℤ) ≠ 0 := by omega
                  have hr := (hrate L hL ((max i j - min i j : ℕ) : ℤ) hd_ne).2.2
                  refine hr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁_pos.le) (Real.sqrt_nonneg _))
                  apply Real.log_le_log (by positivity)
                  have hnn : (0 : ℝ) ≤ (((max i j - min i j : ℕ) : ℤ) : ℝ) := by positivity
                  rw [abs_of_nonneg hnn, Int.cast_natCast]
                  have : (max i j - min i j : ℕ) ≤ M := by omega
                  have : ((max i j - min i j : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
                  linarith
            _ = (M : ℝ) * (C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ)) := by simp
        calc (1 / (M : ℝ) ^ 2) * ∑ i ∈ Finset.range M,
              ((2 : ℝ) ^ L)⁻¹ * ∑ j ∈ Finset.range M,
                (((Finset.range (2 ^ L)).filter (fun r => ¬ syncEq L ((r + i : ℕ) : ℤ) ((r + j : ℕ) : ℤ))).card : ℝ)
            ≤ (1 / (M : ℝ) ^ 2) * ∑ _i ∈ Finset.range M, ((M : ℝ) * (C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
          _ = C₁ * Real.log ((M : ℝ) + 2) / Real.sqrt (L : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hM_pos.ne']
      rw [hruns_eq]
      exact ⟨hruns_lb, hruns_ub, hgiant_avg⟩
    refine ⟨C₁, hC₁_pos, hL_M, ?_⟩
    -- At `M = L`: `E[|C_max| / L] → 1`!
    have hlog_div_sqrt : Filter.Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 2) / Real.sqrt (L : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 := h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun L _ => by
        have : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) L])
        positivity⟩) (Filter.eventually_atTop.mpr ⟨2, fun L hL => ?_⟩)
        (by simpa only [mul_zero] using h2.const_mul (Real.sqrt 2))
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hle2L : (L : ℝ) + 2 ≤ 2 * (L : ℝ) := by
        have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hsqrt_le : Real.sqrt ((L : ℝ) + 2) ≤ Real.sqrt 2 * Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hle2L
      have hlog_nn : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith)
      change Real.log ((L : ℝ) + 2) / Real.sqrt (L : ℝ) ≤
        Real.sqrt 2 * (Real.log ((L : ℝ) + 2) / ((L : ℝ) + 2) ^ (1 / 2 : ℝ))
      rw [← Real.sqrt_eq_rpow]
      rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr (by linarith))]
      nlinarith
    have hlow : Filter.Tendsto (fun L : ℕ => 1 - C₁ * Real.log ((L : ℝ) + 2) / Real.sqrt (L : ℝ))
        Filter.atTop (nhds 1) := by
      have := (hlog_div_sqrt.const_mul C₁)
      simpa only [mul_zero, sub_zero, mul_div_assoc] using tendsto_const_nhds.sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      exact (hL_M L L hL hL).2.2
    · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      calc ((2 : ℝ) ^ L)⁻¹ * ∑ r ∈ Finset.range (2 ^ L), (maxSyncClusterSize L L r : ℝ) / (L : ℝ)
          ≤ ((2 : ℝ) ^ L)⁻¹ * ∑ _r ∈ Finset.range (2 ^ L), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
            rw [div_le_one hL_pos]
            have hle : maxSyncClusterSize L L r ≤ L := Finset.sup_le fun i _ =>
              (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
            exact_mod_cast hle
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ h2L_pos.ne']
  · -- Part 3: Exact zero-amplification barrier for depth-D backward trees (D ≥ L + 1)
    intro X L D hX hL hD
    ext n
    simp only [syncValClosure, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnIcc, s, hsB, _, hTeq⟩
      refine ⟨hnIcc, (Finset.mem_Icc.mp hnIcc).1, ?_⟩
      rcases hsB with ⟨_, t, htD, hts⟩
      by_cases hLt : L ≤ t
      · refine ⟨t, htD, ?_⟩
        have hcomp : t = (t - L) + L := by omega
        rw [hcomp, Function.iterate_add_apply, hTeq, ← Function.iterate_add_apply, ← hcomp, hts]
      · have hcomp : L = (L - t) + t := by omega
        have h12 : T_plus^[L] (n : ℤ) = 1 ∨ T_plus^[L] (n : ℤ) = 2 := by
          rw [hTeq, hcomp, Function.iterate_add_apply, hts]
          exact T_plus_iter_one_mem (L - t)
        rcases h12 with h1 | h2
        · exact ⟨L, by omega, h1⟩
        · refine ⟨L + 1, hD, ?_⟩
          rw [Function.iterate_succ_apply', h2]; decide
    · rintro ⟨hnIcc, hnB⟩
      exact ⟨hnIcc, n, hnB, hnIcc, rfl⟩

end Pillar1MesoscopicAndCoarsening

/-! ============================================================================================
## PILLAR 2 — UNIVERSAL COMPONENT THICKNESS, SUPER-POWER-LAW `k`-BLOCKS, & MÖBIUS/ADDITIVE BRIDGES
============================================================================================ -/

section Pillar2ThicknessMobiusAndPrimes

private lemma T_plus_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ T_plus x := by
  unfold T_plus T_qb; split_ifs <;> omega

private lemma T_plus_iter_nonneg (L : ℕ) {x : ℤ} (hx : 0 ≤ x) : 0 ≤ T_plus^[L] x := by
  induction L with
  | zero => exact hx
  | succ L ih => rw [Function.iterate_succ_apply']; exact T_plus_nonneg ih

private lemma exists_coalescing_kblock_cylinder (k : ℕ) (hk : 1 ≤ k) :
    ∃ L' K' r₁ y₁ : ℕ, 1 ≤ L' ∧ 1 ≤ K' ∧ r₁ < 2 ^ L' ∧ ¬ (3 ∣ y₁) ∧
      ∀ q j : ℕ, j < k →
        Collatz.iter (L' + K') (2 ^ L' * q + r₁ + j) = 3 ^ K' * q + y₁ := by
  obtain ⟨C₁, hC₁_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let L : ℕ := Nat.ceil ((2 * C₁ * Real.log 3 * (k : ℝ)) ^ 2) + 1
  have hL1 : 1 ≤ L := by omega
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  -- Union bound over `j < k - 1` of `{r < 2^L | ¬ coalPred_qb 3 1 1 L (r + j)}`
  let badSet := (Finset.range (k - 1)).biUnion
    (fun j => (Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L ((r + j : ℕ) : ℤ)))
  have hbad_lt : (badSet.card : ℝ) < (2 : ℝ) ^ L := by
    have hcard_le : badSet.card ≤ ∑ j ∈ Finset.range (k - 1),
        ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L ((r + j : ℕ) : ℤ))).card :=
      Finset.card_biUnion_le
    have hshift : ∀ j ∈ Finset.range (k - 1),
        ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L ((r + j : ℕ) : ℤ))).card =
        ((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L (r : ℤ))).card := fun j _ =>
      card_filter_shift_range L j (fun x => ¬ coalPred_qb 3 1 1 L x)
        (fun m r => not_congr (coalPred_plus_shift 1 L m r))
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, smul_eq_mul] at hcard_le
    have hnc_eq : (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L (r : ℤ))).card : ℝ) =
        (1 - c_plus 1 L) * (2 : ℝ) ^ L := by
      have hcomp := card_filter_add_not (Finset.range (2 ^ L)) (fun r : ℕ => coalPred_qb 3 1 1 L (r : ℤ))
      rw [Finset.card_range] at hcomp
      have hcr : (((Finset.range (2 ^ L)).filter (fun r : ℕ => coalPred_qb 3 1 1 L (r : ℤ))).card : ℝ) +
          (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L (r : ℤ))).card : ℝ) = (2 : ℝ) ^ L := by
        exact_mod_cast hcomp
      unfold c_plus c_qb
      field_simp [h2L_pos.ne']; linarith
    have hr1 : 1 - c_plus 1 L ≤ C₁ * Real.log 3 / Real.sqrt (L : ℝ) := by
      have h := (hrate L hL1 1 (by omega)).2.2
      simpa only [Int.cast_one, abs_one, show (1 : ℝ) + 2 = 3 by norm_num] using h
    have hsqrt_gt : 2 * C₁ * Real.log 3 * (k : ℝ) < Real.sqrt (L : ℝ) := by
      have h1 : (2 * C₁ * Real.log 3 * (k : ℝ)) ^ 2 < (L : ℝ) := by
        have hceil := Nat.le_ceil ((2 * C₁ * Real.log 3 * (k : ℝ)) ^ 2)
        dsimp only [L]; push_cast; linarith
      exact (Real.lt_sqrt (by positivity)).mpr h1
    have hprod_lt : ((k - 1 : ℕ) : ℝ) * (1 - c_plus 1 L) < 1 := by
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
      calc ((k - 1 : ℕ) : ℝ) * (1 - c_plus 1 L)
          ≤ (k : ℝ) * (C₁ * Real.log 3 / Real.sqrt (L : ℝ)) :=
            mul_le_mul hk1_le hr1 (by
              have : c_plus 1 L ≤ 1 := by
                unfold c_plus c_qb
                rw [div_le_one h2L_pos]
                exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range (2 ^ L)))
              linarith) (Nat.cast_nonneg k)
        _ = (C₁ * Real.log 3 * (k : ℝ)) / Real.sqrt (L : ℝ) := by ring
        _ < 1 := by
            rw [div_lt_one hsqrt_pos]
            have : 0 < C₁ * Real.log 3 * (k : ℝ) := by
              have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
              positivity
            linarith
    calc (badSet.card : ℝ)
        ≤ ((k - 1 : ℕ) : ℝ) * (((Finset.range (2 ^ L)).filter (fun r : ℕ => ¬ coalPred_qb 3 1 1 L (r : ℤ))).card : ℝ) := by
          exact_mod_cast hcard_le
      _ = (((k - 1 : ℕ) : ℝ) * (1 - c_plus 1 L)) * (2 : ℝ) ^ L := by rw [hnc_eq]; ring
      _ < 1 * (2 : ℝ) ^ L := mul_lt_mul_of_pos_right hprod_lt h2L_pos
      _ = (2 : ℝ) ^ L := one_mul _
  have hbad_lt_nat : badSet.card < (Finset.range (2 ^ L)).card := by
    rw [Finset.card_range]; exact_mod_cast hbad_lt
  have hdiff_ne : ((Finset.range (2 ^ L)) \ badSet).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range (2 ^ L) ⊆ badSet := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hbad_lt_nat)
  obtain ⟨r₀, hr₀_mem⟩ := hdiff_ne
  rcases Finset.mem_sdiff.mp hr₀_mem with ⟨hr₀_lt, hr₀_nbad⟩
  rw [Finset.mem_range] at hr₀_lt
  have hpair_all : ∀ j < k - 1, coalPred_qb 3 1 1 L ((r₀ + j : ℕ) : ℤ) := by
    intro j hj
    by_contra hnc
    apply hr₀_nbad
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀_lt, hnc⟩⟩
  have hblock_eq : ∀ j < k,
      K_plus L ((r₀ + j : ℕ) : ℤ) = K_plus L (r₀ : ℤ) ∧
      T_plus^[L] ((r₀ + j : ℕ) : ℤ) = T_plus^[L] (r₀ : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hp := hpair_all j (by omega)
      have hih := ih (by omega)
      have hcast : ((r₀ + (j + 1) : ℕ) : ℤ) = ((r₀ + j : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      exact ⟨hp.1.symm.trans hih.1, hp.2.symm.trans hih.2⟩
  -- Step 2: Force `3 ∤ y₁` in 1 extra compressed step!
  let K : ℕ := K_plus L (r₀ : ℤ)
  have hy₀_nn : 0 ≤ T_plus^[L] (r₀ : ℤ) := T_plus_iter_nonneg L (Nat.cast_nonneg r₀)
  let y₀ : ℕ := (T_plus^[L] (r₀ : ℤ)).toNat
  have hy₀_eq : (y₀ : ℤ) = T_plus^[L] (r₀ : ℤ) := Int.toNat_of_nonneg hy₀_nn
  let ε : ℕ := if y₀ % 2 = 0 then 1 else 0
  have hε_le : ε ≤ 1 := by dsimp only [ε]; split_ifs <;> omega
  have h3K_odd : (3 ^ K) % 2 = 1 := by
    have : Odd (3 ^ K) := Odd.pow ⟨1, rfl⟩
    exact Nat.odd_iff.mp this
  have hz₀_odd : (3 ^ K * ε + y₀) % 2 = 1 := by
    dsimp only [ε]; split_ifs with h
    · rw [mul_one, Nat.add_mod, h3K_odd, h]
    · rw [mul_zero, zero_add]; omega
  let z₀ : ℕ := 3 ^ K * ε + y₀
  let L' : ℕ := L + 1
  let K' : ℕ := K + 1
  let r₁ : ℕ := r₀ + 2 ^ L * ε
  let y₁ : ℕ := (3 * z₀ + 1) / 2
  have h2y₁ : 2 * y₁ = 3 * z₀ + 1 := by dsimp only [y₁]; omega
  have hndvd : ¬ (3 ∣ y₁) := by
    rintro ⟨c, hc⟩; omega
  have hr₁_lt : r₁ < 2 ^ L' := by
    have h2L : 2 ^ L' = 2 ^ L + 2 ^ L := by dsimp only [L']; rw [pow_succ']; ring
    have hε_le : ε ≤ 1 := by dsimp only [ε]; split_ifs <;> omega
    have hmul_le : 2 ^ L * ε ≤ 2 ^ L := by
      calc 2 ^ L * ε ≤ 2 ^ L * 1 := Nat.mul_le_mul_left _ hε_le
        _ = 2 ^ L := mul_one _
    dsimp only [r₁]
    linarith only [hr₀_lt, h2L, hmul_le]
  refine ⟨L', K', r₁, y₁, by omega, by omega, hr₁_lt, hndvd, fun q j hj => ?_⟩
  have hdecomp : ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) =
      2 ^ L * ((2 * q + ε : ℕ) : ℤ) + ((r₀ + j : ℕ) : ℤ) := by
    dsimp only [L', r₁]; rw [pow_succ]; push_cast; ring
  have hlin := theorem_previsible_lazy_ssrw_and_exact_sign_involution.1 0
    ((2 * q + ε : ℕ) : ℤ) ((r₀ + j : ℕ) : ℤ) L
  have hK_L : K_plus L ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) = K := by
    rw [hdecomp, hlin.1, (hblock_eq j hj).1]
  have hT_L : T_plus^[L] ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) =
      ((2 * (3 ^ K * q) + z₀ : ℕ) : ℤ) := by
    rw [hdecomp, hlin.2.1, (hblock_eq j hj).1, (hblock_eq j hj).2, ← hy₀_eq]
    dsimp only [K, z₀]; push_cast; ring
  have hodd_L : (T_plus^[L] ((2 ^ L' * q + r₁ + j : ℕ) : ℤ)) % 2 ≠ 0 := by
    rw [hT_L]
    have : (2 * (3 ^ K * q) + z₀) % 2 = 1 := by omega
    omega
  have hK_L' : K_plus L' ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) = K' := by
    change K_plus (L + 1) ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) = K + 1
    rw [K_plus_succ, hK_L]
    unfold isOddBit; rw [ite_eq_right hodd_L]
  have hT_L' : T_plus^[L'] ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) = ((3 ^ K' * q + y₁ : ℕ) : ℤ) := by
    change T_plus^[L + 1] ((2 ^ L' * q + r₁ + j : ℕ) : ℤ) = ((3 ^ (K + 1) * q + y₁ : ℕ) : ℤ)
    rw [Function.iterate_succ_apply', hT_L]
    unfold T_plus T_qb
    have hmod2 : ¬ (((2 * (3 ^ K * q) + z₀ : ℕ) : ℤ) % 2 = 0) := by omega
    rw [ite_eq_right hmod2]
    have hnat_eq : 3 * (2 * (3 ^ K * q) + z₀) + 1 = 2 * (3 ^ (K + 1) * q + y₁) := by
      rw [pow_succ]; linarith [h2y₁]
    have hz_eq : (3 : ℤ) * ((2 * (3 ^ K * q) + z₀ : ℕ) : ℤ) + 1 =
        2 * ((3 ^ (K + 1) * q + y₁ : ℕ) : ℤ) := by exact_mod_cast hnat_eq
    omega
  have hcol := collatz_iter_compressed_eq L' (2 ^ L' * q + r₁ + j)
  rw [hK_L', hT_L'] at hcol
  exact_mod_cast hcol

private lemma strip_twos_in_grand_orbit {G : Set ℕ} (hG : IsStepInvariant G) :
    ∀ x : ℕ, 1 ≤ x → x ∈ G → ∃ y : ℕ, 1 ≤ y ∧ y % 2 = 1 ∧ y ∈ G := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx hxG
    by_cases hev : x % 2 = 0
    · have hstep : Collatz.step x = x / 2 := by unfold Collatz.step; simp [hev]
      have hx2G : x / 2 ∈ G := by rw [← hstep]; exact (hG x hx).mp hxG
      exact ih (x / 2) (by omega) (by omega) hx2G
    · exact ⟨x, hx, by omega, hxG⟩

private lemma mul_two_pow_mem_of_stepInvariant {G : Set ℕ} (hG : IsStepInvariant G)
    {z : ℕ} (hz : 1 ≤ z) (hzG : z ∈ G) (m : ℕ) : 2 ^ m * z ∈ G := by
  induction m with
  | zero => simpa using hzG
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ (m + 1) * z := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hstep : Collatz.step (2 ^ (m + 1) * z) = 2 ^ m * z := by
      unfold Collatz.step
      have hev : (2 ^ (m + 1) * z) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    exact (hG _ hpos).mpr (by rwa [hstep])

private lemma exists_two_pow_mul_modEq_three_pow {K z y : ℕ} (hK : 1 ≤ K)
    (hz : ¬ (3 ∣ z)) (hy : ¬ (3 ∣ y)) :
    ∃ m₀ < 2 * 3 ^ (K - 1), 2 ^ m₀ * z ≡ y [MOD 3 ^ K] := by
  obtain ⟨a, ha_lt, ha_mod⟩ :=
    Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.two_pow_surj_mod_pow
      Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.isPrimRoot2Prime_three K hK z hz
  obtain ⟨b, hb_lt, hb_mod⟩ :=
    Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.two_pow_surj_mod_pow
      Collatz.Wave22.MonksAPSufficiencyAndInverseSemigroup.isPrimRoot2Prime_three K hK y hy
  let φ := 2 * 3 ^ (K - 1)
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hφ_eq : Nat.totient (3 ^ K) = φ := by
    rw [Nat.totient_prime_pow Nat.prime_three hK]; dsimp only [φ]; ring
  have hcop : Nat.Coprime 2 (3 ^ K) := Nat.Coprime.pow_right K (by decide)
  have heuler : 2 ^ φ ≡ 1 [MOD 3 ^ K] := by
    rw [← hφ_eq]; exact Nat.ModEq.pow_totient hcop
  let m₀ := (b + (φ - a)) % φ
  have hm₀_lt : m₀ < φ := Nat.mod_lt _ hφ_pos
  have hdiv : b + (φ - a) = φ * ((b + (φ - a)) / φ) + m₀ := (Nat.div_add_mod _ φ).symm
  have h2m₀ : 2 ^ m₀ ≡ 2 ^ (b + (φ - a)) [MOD 3 ^ K] := by
    rw [hdiv, pow_add, pow_mul]
    have hpow : (2 ^ φ) ^ ((b + (φ - a)) / φ) ≡ 1 [MOD 3 ^ K] := by
      simpa using heuler.pow ((b + (φ - a)) / φ)
    calc 2 ^ m₀ = 1 * 2 ^ m₀ := (one_mul _).symm
      _ ≡ (2 ^ φ) ^ ((b + (φ - a)) / φ) * 2 ^ m₀ [MOD 3 ^ K] := hpow.symm.mul_right _
  have hchain : 2 ^ m₀ * z ≡ y [MOD 3 ^ K] := by
    calc 2 ^ m₀ * z ≡ 2 ^ (b + (φ - a)) * 2 ^ a [MOD 3 ^ K] := h2m₀.mul ha_mod.symm
      _ = 2 ^ (b + φ) := by rw [← pow_add]; congr 1; omega
      _ = 2 ^ b * 2 ^ φ := pow_add 2 b φ
      _ ≡ 2 ^ b * 1 [MOD 3 ^ K] := heuler.mul_left (2 ^ b)
      _ = 2 ^ b := mul_one _
      _ ≡ y [MOD 3 ^ K] := hb_mod
  exact ⟨m₀, hm₀_lt, hchain⟩

/-- **Pillar 2, Theorem 4 (`theorem_universal_component_thickness_on_frozen_iter`):**
Directly on frozen `Collatz.iter`, EVERY nonempty `Collatz.step`-invariant grand orbit `G : Set ℕ`
(whether `BasinOne`, a hypothetical nontrivial cycle, or a hypothetical divergent orbit) is **THICK**:
1. For every `k ≥ 1`, there exists an explicit coalescing `k`-block cylinder `(L', K', r₁, y₁)`
   with `3 ∤ y₁` such that `Collatz.iter (L' + K') (2^L' * q + r₁ + j) = 3^K' * q + y₁` for all `q, j < k`;
2. For every `k ≥ 1` and every `N : ℕ`, there exists `n ≥ N` with `[n, n + 1, ..., n + k - 1] ⊆ G`! -/
theorem theorem_universal_component_thickness_on_frozen_iter :
    (∀ k : ℕ, 1 ≤ k →
      ∃ L' K' r₁ y₁ : ℕ, 1 ≤ L' ∧ 1 ≤ K' ∧ r₁ < 2 ^ L' ∧ ¬ (3 ∣ y₁) ∧
        ∀ q j : ℕ, j < k →
          Collatz.iter (L' + K') (2 ^ L' * q + r₁ + j) = 3 ^ K' * q + y₁) ∧
    (∀ (G : Set ℕ), (∃ x : ℕ, 1 ≤ x ∧ x ∈ G) → IsStepInvariant G →
      ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ j < k, n + j ∈ G) := by
  refine ⟨exists_coalescing_kblock_cylinder, ?_⟩
  intro G ⟨x₀, hx₀, hx₀G⟩ hG k hk N
  obtain ⟨L', K', r₁, y₁, hL', hK', _, hndvd_y₁, hcyl⟩ := exists_coalescing_kblock_cylinder k hk
  obtain ⟨x₁, hx₁, hx₁_odd, hx₁G⟩ := strip_twos_in_grand_orbit hG x₀ hx₀ hx₀G
  let z : ℕ := 3 * x₁ + 1
  have hz_pos : 1 ≤ z := by omega
  have hzG : z ∈ G := by
    have hstep : Collatz.step x₁ = z := by unfold Collatz.step; simp [show x₁ % 2 ≠ 0 by omega]; rfl
    rw [← hstep]; exact (hG x₁ hx₁).mp hx₁G
  have hndvd_z : ¬ (3 ∣ z) := by rintro ⟨c, hc⟩; omega
  obtain ⟨m₀, _, hm₀_mod⟩ := exists_two_pow_mul_modEq_three_pow hK' hndvd_z hndvd_y₁
  let φ := 2 * 3 ^ (K' - 1)
  have hφ_pos : 1 ≤ φ := by dsimp only [φ]; have : 1 ≤ 3 ^ (K' - 1) := Nat.one_le_pow _ _ (by omega); omega
  have hcop : Nat.Coprime 2 (3 ^ K') := Nat.Coprime.pow_right K' (by decide)
  have heuler : 2 ^ φ ≡ 1 [MOD 3 ^ K'] := by
    have hφ_eq : Nat.totient (3 ^ K') = φ := by rw [Nat.totient_prime_pow Nat.prime_three hK']; dsimp only [φ]; ring
    rw [← hφ_eq]; exact Nat.ModEq.pow_totient hcop
  -- Pick `t` large enough so `2^(m₀ + t * φ) * z ≥ y₁ + 3^K' * N`!
  let t : ℕ := y₁ + 3 ^ K' * N
  let m : ℕ := m₀ + t * φ
  have hm_ge : y₁ + 3 ^ K' * N ≤ 2 ^ m * z := by
    have hlt : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : t ≤ m := by dsimp only [m]; nlinarith
    have h2 : 2 ^ m ≤ 2 ^ m * z := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hm_mod : 2 ^ m * z ≡ y₁ [MOD 3 ^ K'] := by
    dsimp only [m]
    rw [pow_add, mul_comm t φ, pow_mul, mul_comm (2 ^ m₀), mul_assoc]
    have hpow : (2 ^ φ) ^ t ≡ 1 [MOD 3 ^ K'] := by simpa using heuler.pow t
    calc (2 ^ φ) ^ t * (2 ^ m₀ * z) ≡ 1 * y₁ [MOD 3 ^ K'] := hpow.mul hm₀_mod
      _ = y₁ := one_mul y₁
  have hdvd : 3 ^ K' ∣ (2 ^ m * z - y₁) := by
    have hle : y₁ ≤ 2 ^ m * z := by omega
    exact (Nat.modEq_iff_dvd' hle).mp hm_mod.symm
  obtain ⟨q, hq_eq⟩ := hdvd
  have hq_ge : N ≤ q := by
    have h3pos : 0 < 3 ^ K' := pow_pos (by omega) K'
    have : 3 ^ K' * N ≤ 3 ^ K' * q := by omega
    exact Nat.le_of_mul_le_mul_left this h3pos
  let n : ℕ := 2 ^ L' * q + r₁
  have hn_ge : N ≤ n := by
    have h2pos : 1 ≤ 2 ^ L' := Nat.one_le_pow _ _ (by omega)
    dsimp only [n]; nlinarith
  refine ⟨n, hn_ge, fun j hj => ?_⟩
  have hiter : Collatz.iter (L' + K') (n + j) = 2 ^ m * z := by
    dsimp only [n]
    rw [hcyl q j hj]
    omega
  have hmem : 2 ^ m * z ∈ G := mul_two_pow_mem_of_stepInvariant hG hz_pos hzG m
  have hpos_nj : 1 ≤ n + j := by
    by_cases hN0 : N = 0
    · -- Even if `N = 0`, wait: `n + j = 0` could only happen if `q = 0, r₁ = 0, j = 0`, in which case `3^K' * 0 + y₁ = y₁ ≥ 1` so `iter (L'+K') 0 = 0 ≠ y₁`!
      by_contra h0
      have hnj0 : n + j = 0 := by omega
      have hiter0 : ∀ s : ℕ, Collatz.iter s 0 = 0 := fun s => by
        induction s with
        | zero => rfl
        | succ s ih => change Collatz.iter s (Collatz.step 0) = 0; rw [show Collatz.step 0 = 0 by decide]; exact ih
      rw [hnj0, hiter0] at hiter
      have h2m_pos : 1 ≤ 2 ^ m * z := by
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
      omega
    · omega
  exact (isStepInvariant_iter hG (L' + K') (n + j) hpos_nj).mpr (hiter.symm ▸ hmem)

/-! ### Pillar 2, Theorem 5: Deterministic 1-Step/3-Step Pair Contraction & Super-Power-Law `k`-Blocks in `BasinOne` -/

private lemma exists_mod8_witness (K₀ : ℕ) (a : ℤ) (target : ℤ) :
    ∃ q₀ : ℕ, q₀ < 8 ∧ (3 ^ K₀ * (q₀ : ℤ) + a) % 8 = target % 8 := by
  have h3_odd : Odd ((3 : ℤ) ^ K₀) := Odd.pow ⟨1, rfl⟩
  -- For any odd `u : ℤ`, `u * u ≡ 1 (mod 8)`!
  have hsq : ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ K₀) % 8 = 1 := by
    obtain ⟨m, hm⟩ := h3_odd
    have hcalc : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by ring
    have hev : 2 ∣ m * (m + 1) := by
      rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (m + 1), by rw [hr]; ring⟩
      · exact ⟨m * (r + 1), by rw [hr]; ring⟩
    obtain ⟨w, hw⟩ := hev
    rw [hm, hcalc, hw]
    omega
  let q₀ : ℕ := (((3 : ℤ) ^ K₀ * (target - a)) % 8).toNat
  have hmod_nn : 0 ≤ ((3 : ℤ) ^ K₀ * (target - a)) % 8 := Int.emod_nonneg _ (by decide)
  have hmod_lt : ((3 : ℤ) ^ K₀ * (target - a)) % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
  have hq₀_eq : (q₀ : ℤ) = ((3 : ℤ) ^ K₀ * (target - a)) % 8 := Int.toNat_of_nonneg hmod_nn
  refine ⟨q₀, by omega, ?_⟩
  have hme1 : (q₀ : ℤ) ≡ (3 : ℤ) ^ K₀ * (target - a) [ZMOD 8] := by
    rw [hq₀_eq]; exact Int.mod_modEq _ 8
  have hme2 : (3 : ℤ) ^ K₀ * (q₀ : ℤ) ≡ ((3 : ℤ) ^ K₀ * (3 : ℤ) ^ K₀) * (target - a) [ZMOD 8] := by
    rw [mul_assoc]; exact hme1.mul_left _
  have hsq_me : (3 : ℤ) ^ K₀ * (3 : ℤ) ^ K₀ ≡ 1 [ZMOD 8] := hsq
  have hme3 : (3 : ℤ) ^ K₀ * (q₀ : ℤ) + a ≡ 1 * (target - a) + a [ZMOD 8] :=
    (hme2.trans (hsq_me.mul_right (target - a))).add_right a
  rw [one_mul, sub_add_cancel] at hme3
  exact hme3

private lemma three_step_gadget_1 (t m : ℤ) :
    K_plus 3 (8 * t + 4) = 1 ∧ T_plus^[3] (8 * t + 4) = 3 * t + 2 ∧
    K_plus 3 (8 * t + 4 + (8 * m + 1)) = 1 ∧ T_plus^[3] (8 * t + 4 + (8 * m + 1)) = 3 * t + 3 * m + 2 := by
  have hA1 : T_plus (8 * t + 4) = 4 * t + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA2 : T_plus (4 * t + 2) = 2 * t + 1 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA3 : T_plus (2 * t + 1) = 3 * t + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB1 : T_plus (8 * t + 4 + (8 * m + 1)) = 12 * t + 12 * m + 8 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB2 : T_plus (12 * t + 12 * m + 8) = 6 * t + 6 * m + 4 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB3 : T_plus (6 * t + 6 * m + 4) = 3 * t + 3 * m + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 4) + isOddBit (T_plus (8 * t + 4)) + isOddBit (T_plus (T_plus (8 * t + 4))) = 1
    rw [hA1, hA2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 4))) = 3 * t + 2; rw [hA1, hA2, hA3]
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 4 + (8 * m + 1)) + isOddBit (T_plus (8 * t + 4 + (8 * m + 1))) +
      isOddBit (T_plus (T_plus (8 * t + 4 + (8 * m + 1)))) = 1
    rw [hB1, hB2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 4 + (8 * m + 1)))) = 3 * t + 3 * m + 2; rw [hB1, hB2, hB3]

private lemma three_step_gadget_3 (t m : ℤ) :
    K_plus 3 (8 * t + 2) = 1 ∧ T_plus^[3] (8 * t + 2) = 3 * t + 1 ∧
    K_plus 3 (8 * t + 2 + (8 * m + 3)) = 1 ∧ T_plus^[3] (8 * t + 2 + (8 * m + 3)) = 3 * t + 3 * m + 2 := by
  have hA1 : T_plus (8 * t + 2) = 4 * t + 1 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA2 : T_plus (4 * t + 1) = 6 * t + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA3 : T_plus (6 * t + 2) = 3 * t + 1 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB1 : T_plus (8 * t + 2 + (8 * m + 3)) = 12 * t + 12 * m + 8 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB2 : T_plus (12 * t + 12 * m + 8) = 6 * t + 6 * m + 4 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB3 : T_plus (6 * t + 6 * m + 4) = 3 * t + 3 * m + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 2) + isOddBit (T_plus (8 * t + 2)) + isOddBit (T_plus (T_plus (8 * t + 2))) = 1
    rw [hA1, hA2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 2))) = 3 * t + 1; rw [hA1, hA2, hA3]
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 2 + (8 * m + 3)) + isOddBit (T_plus (8 * t + 2 + (8 * m + 3))) +
      isOddBit (T_plus (T_plus (8 * t + 2 + (8 * m + 3)))) = 1
    rw [hB1, hB2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 2 + (8 * m + 3)))) = 3 * t + 3 * m + 2; rw [hB1, hB2, hB3]

private lemma three_step_gadget_5 (t m : ℤ) :
    K_plus 3 (8 * t + 5) = 1 ∧ T_plus^[3] (8 * t + 5) = 3 * t + 2 ∧
    K_plus 3 (8 * t + 5 + (8 * m + 5)) = 1 ∧ T_plus^[3] (8 * t + 5 + (8 * m + 5)) = 3 * t + 3 * m + 4 := by
  have hA1 : T_plus (8 * t + 5) = 12 * t + 8 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA2 : T_plus (12 * t + 8) = 6 * t + 4 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA3 : T_plus (6 * t + 4) = 3 * t + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB1 : T_plus (8 * t + 5 + (8 * m + 5)) = 4 * t + 4 * m + 5 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB2 : T_plus (4 * t + 4 * m + 5) = 6 * t + 6 * m + 8 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB3 : T_plus (6 * t + 6 * m + 8) = 3 * t + 3 * m + 4 := by unfold T_plus T_qb; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 5) + isOddBit (T_plus (8 * t + 5)) + isOddBit (T_plus (T_plus (8 * t + 5))) = 1
    rw [hA1, hA2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 5))) = 3 * t + 2; rw [hA1, hA2, hA3]
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 5 + (8 * m + 5)) + isOddBit (T_plus (8 * t + 5 + (8 * m + 5))) +
      isOddBit (T_plus (T_plus (8 * t + 5 + (8 * m + 5)))) = 1
    rw [hB1, hB2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 5 + (8 * m + 5)))) = 3 * t + 3 * m + 4; rw [hB1, hB2, hB3]

private lemma three_step_gadget_7 (t m : ℤ) :
    K_plus 3 (8 * t + 5) = 1 ∧ T_plus^[3] (8 * t + 5) = 3 * t + 2 ∧
    K_plus 3 (8 * t + 5 + (8 * m + 7)) = 1 ∧ T_plus^[3] (8 * t + 5 + (8 * m + 7)) = 3 * t + 3 * m + 5 := by
  have hA1 : T_plus (8 * t + 5) = 12 * t + 8 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA2 : T_plus (12 * t + 8) = 6 * t + 4 := by unfold T_plus T_qb; split_ifs <;> omega
  have hA3 : T_plus (6 * t + 4) = 3 * t + 2 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB1 : T_plus (8 * t + 5 + (8 * m + 7)) = 4 * t + 4 * m + 6 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB2 : T_plus (4 * t + 4 * m + 6) = 2 * t + 2 * m + 3 := by unfold T_plus T_qb; split_ifs <;> omega
  have hB3 : T_plus (2 * t + 2 * m + 3) = 3 * t + 3 * m + 5 := by unfold T_plus T_qb; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 5) + isOddBit (T_plus (8 * t + 5)) + isOddBit (T_plus (T_plus (8 * t + 5))) = 1
    rw [hA1, hA2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 5))) = 3 * t + 2; rw [hA1, hA2, hA3]
  · unfold K_plus K_qb; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero,
      Function.iterate_one, id_eq, zero_add]
    change isOddBit (8 * t + 5 + (8 * m + 7)) + isOddBit (T_plus (8 * t + 5 + (8 * m + 7))) +
      isOddBit (T_plus (T_plus (8 * t + 5 + (8 * m + 7)))) = 1
    rw [hB1, hB2]; unfold isOddBit; split_ifs <;> omega
  · change T_plus (T_plus (T_plus (8 * t + 5 + (8 * m + 7)))) = 3 * t + 3 * m + 5; rw [hB1, hB2, hB3]

private lemma K_plus_add (L₁ L₂ : ℕ) (x : ℤ) :
    K_plus (L₁ + L₂) x = K_plus L₁ x + K_plus L₂ (T_plus^[L₁] x) := by
  induction L₂ with
  | zero => simp [K_plus, K_qb]
  | succ L₂ ih =>
    rw [← Nat.add_assoc, K_plus_succ, ih, K_plus_succ, add_assoc]
    congr 2
    rw [← Function.iterate_add_apply, add_comm L₂ L₁]

/-- Exact deterministic 1-step / 3-step gap contraction with the `5 * Δ - 3` potential invariant! -/
private lemma deterministic_pair_contraction_aux :
    ∀ Δ : ℕ, 1 ≤ Δ → ∀ (K₀ : ℕ) (a : ℤ),
      ∃ L K r₀ : ℕ, 3 ≤ L ∧ 1 ≤ K ∧
        (∀ q : ℕ,
          K_plus L (3 ^ K₀ * ((2 ^ L * q + r₀ : ℕ) : ℤ) + a) = K ∧
          K_plus L (3 ^ K₀ * ((2 ^ L * q + r₀ : ℕ) : ℤ) + (a + (Δ : ℤ))) = K ∧
          T_plus^[L] (3 ^ K₀ * ((2 ^ L * q + r₀ : ℕ) : ℤ) + a) =
            T_plus^[L] (3 ^ K₀ * ((2 ^ L * q + r₀ : ℕ) : ℤ) + (a + (Δ : ℤ)))) ∧
        (8 / 3 : ℝ) ^ (((L - 3 : ℕ) : ℝ) / 3) ≤ (5 * (Δ : ℝ) - 3) / 2 ∧
        (8 / 3 : ℝ) ^ (K - 1 : ℕ) ≤ (5 * (Δ : ℝ) - 3) / 2 := by
  intro Δ
  induction Δ using Nat.strong_induction_on with
  | ind Δ ih =>
    intro hΔ K₀ a
    by_cases hΔ1 : Δ = 1
    · subst hΔ1
      obtain ⟨q₀, _, hmod⟩ := exists_mod8_witness K₀ a 4
      refine ⟨3, 1, q₀, le_rfl, le_rfl, fun q => ?_, by norm_num, by norm_num⟩
      have hdiv : 3 ^ K₀ * (q₀ : ℤ) + a = 8 * ((3 ^ K₀ * (q₀ : ℤ) + a) / 8) + 4 := by omega
      let t : ℤ := 3 ^ K₀ * (q : ℤ) + (3 ^ K₀ * (q₀ : ℤ) + a) / 8
      have hx : 3 ^ K₀ * ((2 ^ 3 * q + q₀ : ℕ) : ℤ) + a = 8 * t + 4 := by
        dsimp only [t]; push_cast; linarith
      have hy : 3 ^ K₀ * ((2 ^ 3 * q + q₀ : ℕ) : ℤ) + (a + (1 : ℕ)) = 8 * t + 4 + (8 * 0 + 1) := by
        push_cast; linarith
      have hg := three_step_gadget_1 t 0
      rw [hx, hy]
      exact ⟨hg.1, hg.2.2.1, by rw [hg.2.1, hg.2.2.2]; ring⟩
    · by_cases hev : Δ % 2 = 0
      · -- Even gap `Δ = 2 * d`: 1-step halving `(L_+ = 1, K_+ = 0)`!
        let d := Δ / 2
        have hd1 : 1 ≤ d := by omega
        have hd_lt : d < Δ := by omega
        have h3K_odd : Odd ((3 : ℤ) ^ K₀) := Odd.pow ⟨1, rfl⟩
        let q₀ : ℕ := if a % 2 = 0 then 0 else 1
        have hmod2 : (3 ^ K₀ * (q₀ : ℤ) + a) % 2 = 0 := by
          obtain ⟨u, hu⟩ := h3K_odd
          dsimp only [q₀]; split_ifs <;> (push_cast; rw [hu]; omega)
        let a' : ℤ := (3 ^ K₀ * (q₀ : ℤ) + a) / 2
        obtain ⟨L₂, K₂, r₂, hL₂, hK₂, hspec₂, hLbound₂, hKbound₂⟩ := ih d hd_lt hd1 K₀ a'
        refine ⟨1 + L₂, K₂, 2 * r₂ + q₀, by omega, hK₂, fun q => ?_, ?_, ?_⟩
        · have hx_eq : 3 ^ K₀ * ((2 ^ (1 + L₂) * q + (2 * r₂ + q₀) : ℕ) : ℤ) + a =
              2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + a') := by
            have h2a' : 2 * a' = 3 ^ K₀ * (q₀ : ℤ) + a := by dsimp only [a']; omega
            rw [pow_add, pow_one]; push_cast; linarith
          have hy_eq : 3 ^ K₀ * ((2 ^ (1 + L₂) * q + (2 * r₂ + q₀) : ℕ) : ℤ) + (a + (Δ : ℤ)) =
              2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + (a' + (d : ℤ))) := by
            have hΔd : (Δ : ℤ) = 2 * (d : ℤ) := by omega
            linarith [hx_eq, hΔd]
          have hT1x : T_plus (2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + a')) =
              3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + a' := by
            unfold T_plus T_qb; split_ifs <;> omega
          have hT1y : T_plus (2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + (a' + (d : ℤ)))) =
              3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + (a' + (d : ℤ)) := by
            unfold T_plus T_qb; split_ifs <;> omega
          have hK1x : K_plus 1 (2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + a')) = 0 := by
            unfold K_plus K_qb isOddBit; simp
          have hK1y : K_plus 1 (2 * (3 ^ K₀ * ((2 ^ L₂ * q + r₂ : ℕ) : ℤ) + (a' + (d : ℤ)))) = 0 := by
            unfold K_plus K_qb isOddBit; simp
          rw [hx_eq, hy_eq, K_plus_add 1 L₂, K_plus_add 1 L₂, hK1x, hK1y, zero_add, zero_add,
            Function.iterate_one, hT1x, hT1y, add_comm 1 L₂, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one, hT1x, hT1y]
          exact hspec₂ q
        · have hexp : (((1 + L₂ - 3 : ℕ) : ℝ) / 3) = (((L₂ - 3 : ℕ) : ℝ) / 3) + (1 / 3 : ℝ) := by
            have hnat : 1 + L₂ - 3 = (L₂ - 3) + 1 := by omega
            rw [hnat, Nat.cast_add, Nat.cast_one]; ring
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 8 / 3)]
          have h83_le : (8 / 3 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
            have h1 : ((8 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 8 / 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            by_contra hgt; push Not at hgt
            have h2 := pow_lt_pow_left₀ hgt (by norm_num) (by decide : 3 ≠ 0)
            linarith
          have hd_r : (Δ : ℝ) = 2 * (d : ℝ) := by exact_mod_cast (show Δ = 2 * d by omega)
          have h5d_nn : 0 ≤ (5 * (d : ℝ) - 3) / 2 := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            linarith
          calc (8 / 3 : ℝ) ^ (((L₂ - 3 : ℕ) : ℝ) / 3) * (8 / 3 : ℝ) ^ (1 / 3 : ℝ)
              ≤ ((5 * (d : ℝ) - 3) / 2) * 2 := mul_le_mul hLbound₂ h83_le (by positivity) h5d_nn
            _ ≤ (5 * (Δ : ℝ) - 3) / 2 := by linarith
        · have hd_r : (Δ : ℝ) = 2 * (d : ℝ) := by exact_mod_cast (show Δ = 2 * d by omega)
          linarith [hKbound₂]
      · -- Odd gap `Δ ≥ 3`: 4-case mod-8 gadget `(L_+ = 3, K_+ = 1)`!
        have hstep_odd : ∃ (c : ℤ) (Δ' : ℕ) (a' : ℤ) (q₀ : ℕ),
            1 ≤ Δ' ∧ Δ' < Δ ∧ 8 * (5 * (Δ' : ℝ) - 3) ≤ 3 * (5 * (Δ : ℝ) - 3) ∧
            ∀ q : ℕ,
              K_plus 3 (3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a) = 1 ∧
              K_plus 3 (3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ))) = 1 ∧
              T_plus^[3] (3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a) = 3 ^ (K₀ + 1) * (q : ℤ) + a' ∧
              T_plus^[3] (3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ))) =
                3 ^ (K₀ + 1) * (q : ℤ) + (a' + (Δ' : ℤ)) := by
          let m := Δ / 8
          have hrem_cases : Δ % 8 = 1 ∨ Δ % 8 = 3 ∨ Δ % 8 = 5 ∨ Δ % 8 = 7 := by omega
          rcases hrem_cases with h1 | h3 | h5 | h7
          · obtain ⟨q₀, _, hmod⟩ := exists_mod8_witness K₀ a 4
            let s := (3 ^ K₀ * (q₀ : ℤ) + a) / 8
            have hdiv : 3 ^ K₀ * (q₀ : ℤ) + a = 8 * s + 4 := by dsimp only [s]; omega
            refine ⟨4, 3 * m, 3 * s + 2, q₀, by omega, by omega, ?_, fun q => ?_⟩
            · have hΔm : (Δ : ℝ) = 8 * (m : ℝ) + 1 := by exact_mod_cast (show Δ = 8 * m + 1 by omega)
              push_cast; linarith
            · let t : ℤ := 3 ^ K₀ * (q : ℤ) + s
              have hx : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a = 8 * t + 4 := by dsimp only [t]; push_cast; linarith
              have hy : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ)) = 8 * t + 4 + (8 * (m : ℤ) + 1) := by
                have : (Δ : ℤ) = 8 * (m : ℤ) + 1 := by omega
                linarith [hx]
              have hg := three_step_gadget_1 t (m : ℤ)
              rw [hx, hy]
              refine ⟨hg.1, hg.2.2.1, ?_, ?_⟩
              · rw [hg.2.1, pow_succ']; dsimp only [t]; ring
              · rw [hg.2.2.2, pow_succ']; dsimp only [t]; push_cast; ring
          · obtain ⟨q₀, _, hmod⟩ := exists_mod8_witness K₀ a 2
            let s := (3 ^ K₀ * (q₀ : ℤ) + a) / 8
            have hdiv : 3 ^ K₀ * (q₀ : ℤ) + a = 8 * s + 2 := by dsimp only [s]; omega
            refine ⟨2, 3 * m + 1, 3 * s + 1, q₀, by omega, by omega, ?_, fun q => ?_⟩
            · have hΔm : (Δ : ℝ) = 8 * (m : ℝ) + 3 := by exact_mod_cast (show Δ = 8 * m + 3 by omega)
              push_cast; linarith
            · let t : ℤ := 3 ^ K₀ * (q : ℤ) + s
              have hx : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a = 8 * t + 2 := by dsimp only [t]; push_cast; linarith
              have hy : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ)) = 8 * t + 2 + (8 * (m : ℤ) + 3) := by
                have : (Δ : ℤ) = 8 * (m : ℤ) + 3 := by omega
                linarith [hx]
              have hg := three_step_gadget_3 t (m : ℤ)
              rw [hx, hy]
              refine ⟨hg.1, hg.2.2.1, ?_, ?_⟩
              · rw [hg.2.1, pow_succ']; dsimp only [t]; ring
              · rw [hg.2.2.2, pow_succ']; dsimp only [t]; push_cast; ring
          · obtain ⟨q₀, _, hmod⟩ := exists_mod8_witness K₀ a 5
            let s := (3 ^ K₀ * (q₀ : ℤ) + a) / 8
            have hdiv : 3 ^ K₀ * (q₀ : ℤ) + a = 8 * s + 5 := by dsimp only [s]; omega
            refine ⟨5, 3 * m + 2, 3 * s + 2, q₀, by omega, by omega, ?_, fun q => ?_⟩
            · have hΔm : (Δ : ℝ) = 8 * (m : ℝ) + 5 := by exact_mod_cast (show Δ = 8 * m + 5 by omega)
              push_cast; linarith
            · let t : ℤ := 3 ^ K₀ * (q : ℤ) + s
              have hx : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a = 8 * t + 5 := by dsimp only [t]; push_cast; linarith
              have hy : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ)) = 8 * t + 5 + (8 * (m : ℤ) + 5) := by
                have : (Δ : ℤ) = 8 * (m : ℤ) + 5 := by omega
                linarith [hx]
              have hg := three_step_gadget_5 t (m : ℤ)
              rw [hx, hy]
              refine ⟨hg.1, hg.2.2.1, ?_, ?_⟩
              · rw [hg.2.1, pow_succ']; dsimp only [t]; ring
              · rw [hg.2.2.2, pow_succ']; dsimp only [t]; push_cast; ring
          · obtain ⟨q₀, _, hmod⟩ := exists_mod8_witness K₀ a 5
            let s := (3 ^ K₀ * (q₀ : ℤ) + a) / 8
            have hdiv : 3 ^ K₀ * (q₀ : ℤ) + a = 8 * s + 5 := by dsimp only [s]; omega
            refine ⟨5, 3 * m + 3, 3 * s + 2, q₀, by omega, by omega, ?_, fun q => ?_⟩
            · have hΔm : (Δ : ℝ) = 8 * (m : ℝ) + 7 := by exact_mod_cast (show Δ = 8 * m + 7 by omega)
              push_cast; linarith
            · let t : ℤ := 3 ^ K₀ * (q : ℤ) + s
              have hx : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + a = 8 * t + 5 := by dsimp only [t]; push_cast; linarith
              have hy : 3 ^ K₀ * ((8 * q + q₀ : ℕ) : ℤ) + (a + (Δ : ℤ)) = 8 * t + 5 + (8 * (m : ℤ) + 7) := by
                have : (Δ : ℤ) = 8 * (m : ℤ) + 7 := by omega
                linarith [hx]
              have hg := three_step_gadget_7 t (m : ℤ)
              rw [hx, hy]
              refine ⟨hg.1, hg.2.2.1, ?_, ?_⟩
              · rw [hg.2.1, pow_succ']; dsimp only [t]; ring
              · rw [hg.2.2.2, pow_succ']; dsimp only [t]; push_cast; ring
        obtain ⟨_, Δ', a', q₀, hΔ'1, hΔ'_lt, hpot, h3⟩ := hstep_odd
        obtain ⟨L₂, K₂, r₂, hL₂, hK₂, hspec₂, hLbound₂, hKbound₂⟩ := ih Δ' hΔ'_lt hΔ'1 (K₀ + 1) a'
        refine ⟨3 + L₂, 1 + K₂, 8 * r₂ + q₀, by omega, by omega, fun q => ?_, ?_, ?_⟩
        · have hidx : 2 ^ (3 + L₂) * q + (8 * r₂ + q₀) = 8 * (2 ^ L₂ * q + r₂) + q₀ := by
            rw [pow_add]; ring
          rw [hidx]
          have h3q := h3 (2 ^ L₂ * q + r₂)
          have hs2 := hspec₂ q
          rw [K_plus_add 3 L₂, K_plus_add 3 L₂, h3q.1, h3q.2.1, h3q.2.2.1, h3q.2.2.2,
            add_comm 3 L₂, Function.iterate_add_apply, Function.iterate_add_apply, h3q.2.2.1, h3q.2.2.2]
          exact ⟨by rw [hs2.1], by rw [hs2.2.1], hs2.2.2⟩
        · have hexp : (((3 + L₂ - 3 : ℕ) : ℝ) / 3) = (((L₂ - 3 : ℕ) : ℝ) / 3) + 1 := by
            have hnat : 3 + L₂ - 3 = (L₂ - 3) + 3 := by omega
            rw [hnat, Nat.cast_add]; ring
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 8 / 3), Real.rpow_one]
          have := mul_le_mul_of_nonneg_right hLbound₂ (by norm_num : (0 : ℝ) ≤ 8 / 3)
          linarith
        · have hsub : 1 + K₂ - 1 = (K₂ - 1) + 1 := by omega
          rw [hsub, pow_succ]
          have := mul_le_mul_of_nonneg_right hKbound₂ (by norm_num : (0 : ℝ) ≤ 8 / 3)
          linarith

/-- Strip all factors of `2` from `n : ℕ`. -/
def oddPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else n / 2 ^ (n.factorization 2)

private lemma oddPart_spec {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n.factorization 2) * oddPart n = n ∧ 1 ≤ oddPart n ∧ oddPart n % 2 = 1 := by
  have hdvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ n.factorization 2 * oddPart n = n := by
    unfold oddPart; rw [ite_eq_right (by omega : n ≠ 0)]; exact Nat.mul_div_cancel' hdvd
  have hndvd : ¬ (2 ∣ oddPart n) := by
    intro h2
    have hpow : 2 ^ (n.factorization 2 + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [← hmul]
      exact mul_dvd_mul_left _ h2
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : n ≠ 0)).mp hpow
    omega
  refine ⟨hmul, ?_, by omega⟩
  by_contra h0
  have : oddPart n = 0 := by omega
  rw [this, mul_zero] at hmul; omega

private lemma oddPart_mem_basinOne {n : ℕ} (hn : 1 ≤ n) (hnB : n ∈ BasinOne) :
    oddPart n ∈ BasinOne := by
  obtain ⟨hmul, hpos, _⟩ := oddPart_spec hn
  have hiter : ∀ k : ℕ, Collatz.iter k (2 ^ k * oddPart n) = oddPart n := by
    intro k
    induction k with
    | zero => simp [Collatz.iter]
    | succ k ih =>
      change Collatz.iter k (Collatz.step (2 ^ (k + 1) * oddPart n)) = oddPart n
      have hstep : Collatz.step (2 ^ (k + 1) * oddPart n) = 2 ^ k * oddPart n := by
        unfold Collatz.step
        have hev : (2 ^ (k + 1) * oddPart n) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        simp only [hev, ↓reduceIte]
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      rw [hstep]; exact ih
  have h := (isStepInvariant_iter isStepInvariant_basinOne (n.factorization 2) n hn).mp hnB
  have hrew : Collatz.iter (n.factorization 2) n = oddPart n := by
    conv_lhs => arg 2; rw [← hmul]
    exact hiter (n.factorization 2)
  rwa [hrew] at h

/-- **Pillar 2, Theorem 5 (`theorem_deterministic_three_step_pair_contraction_and_super_power_law_kblocks_on_frozen_iter`):**
1. **Exact Deterministic 1-Step / 3-Step Pair Contraction (`Wave 286C Thm 3B(2)`):** For EVERY
   shift `δ ≥ 1`, there exists an explicit coalescing cylinder `(L, K, r₀)` with `K = K_plus L r₀`,
   `Collatz.iter (L + K) (2^L * q + r₀ + δ) = Collatz.iter (L + K) (2^L * q + r₀)` (`∀ q : ℕ`),
   `L ≤ 3 * log δ / log(8/3) + 6`, and `K ≤ log δ / log(8/3) + 2`!
2. **Super-Power-Law `k`-Blocks in `BasinOne` Directly on Frozen `Collatz.iter` (`Wave 286C Thm 3B(3)`):**
   Wiring `Collatz.Wave280.theorem_unconditional_super_power_law_basin_one_on_frozen_iter`, for
   EVERY `k ≥ 1` and EVERY `B > 0`, there exist `C_{k,B} > 0` and `X₀ ≥ 16` such that for ALL `X ≥ X₀`:
   `X^(1 - C_{k,B} / (log (log X))^B) ≤ #{n ∈ [1, X] : [n, ..., n + k - 1] ⊆ BasinOne}`! -/
theorem theorem_deterministic_three_step_pair_contraction_and_super_power_law_kblocks_on_frozen_iter :
    (∀ δ : ℕ, 1 ≤ δ →
      ∃ L K r₀ : ℕ, K = K_plus L (r₀ : ℤ) ∧ coalPred_qb 3 1 (δ : ℤ) L (r₀ : ℤ) ∧
        (∀ q : ℕ, Collatz.iter (L + K) (2 ^ L * q + r₀ + δ) = Collatz.iter (L + K) (2 ^ L * q + r₀)) ∧
        (L : ℝ) ≤ 3 * Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ) + 6 ∧
        (K : ℝ) ≤ Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ) + 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 0 < B →
      ∃ C_kB : ℝ, 0 < C_kB ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X →
          (X : ℝ) ^ (1 - C_kB / (Real.log (Real.log (X : ℝ))) ^ B) ≤
            (((Finset.Icc 1 X).filter (fun n => ∀ j < k, n + j ∈ BasinOne)).card : ℝ)) := by
  constructor
  · -- Part 1: Exact deterministic 1-step / 3-step pair contraction
    intro δ hδ
    obtain ⟨L, K, r₀, hL3, hK1, hspec, hLbd, hKbd⟩ := deterministic_pair_contraction_aux δ hδ 0 0
    have h0 := hspec 0
    simp only [pow_zero, one_mul, mul_zero, zero_add, add_zero] at h0
    have hlog83_pos : 0 < Real.log (8 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (show 0 < δ by omega)
    have h5δ_le : (5 * (δ : ℝ) - 3) / 2 ≤ (8 / 3 : ℝ) * (δ : ℝ) := by linarith
    have hL_log : (L : ℝ) ≤ 3 * Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ) + 6 := by
      have h1 : (8 / 3 : ℝ) ^ (((L - 3 : ℕ) : ℝ) / 3) ≤ (8 / 3 : ℝ) * (δ : ℝ) := hLbd.trans h5δ_le
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) h1
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 8 / 3),
        Real.log_mul (by norm_num : (8 / 3 : ℝ) ≠ 0) hδ_pos.ne'] at h2
      have hdiv : ((L - 3 : ℕ) : ℝ) / 3 ≤ (Real.log (8 / 3 : ℝ) + Real.log (δ : ℝ)) / Real.log (8 / 3 : ℝ) :=
        (le_div_iff₀ hlog83_pos).mpr h2
      rw [add_div, div_self hlog83_pos.ne'] at hdiv
      have hLsub : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := Nat.cast_sub hL3
      have h3eq : 3 * (Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ)) = 3 * Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ) := by ring
      linarith
    have hK_log : (K : ℝ) ≤ Real.log (δ : ℝ) / Real.log (8 / 3 : ℝ) + 2 := by
      have h1 : (8 / 3 : ℝ) ^ (K - 1 : ℕ) ≤ (8 / 3 : ℝ) * (δ : ℝ) := hKbd.trans h5δ_le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_mul (by norm_num : (8 / 3 : ℝ) ≠ 0) hδ_pos.ne'] at h2
      have hdiv : ((K - 1 : ℕ) : ℝ) ≤ (Real.log (8 / 3 : ℝ) + Real.log (δ : ℝ)) / Real.log (8 / 3 : ℝ) :=
        (le_div_iff₀ hlog83_pos).mpr h2
      rw [add_div, div_self hlog83_pos.ne'] at hdiv
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := Nat.cast_sub hK1
      linarith
    refine ⟨L, K, r₀, h0.1.symm, ⟨h0.1.trans h0.2.1.symm, h0.2.2⟩, fun q => ?_, hL_log, hK_log⟩
    have hq := hspec q
    simp only [pow_zero, one_mul, zero_add, add_zero] at hq
    have hcol1 := collatz_iter_compressed_eq L (2 ^ L * q + r₀)
    have hcol2 := collatz_iter_compressed_eq L (2 ^ L * q + r₀ + δ)
    rw [hq.1] at hcol1
    have hcast : ((2 ^ L * q + r₀ + δ : ℕ) : ℤ) = ((2 ^ L * q + r₀ : ℕ) : ℤ) + (δ : ℤ) := by push_cast; ring
    have hK2 : K_plus L ((2 ^ L * q + r₀ + δ : ℕ) : ℤ) = K := by rw [hcast]; exact hq.2.1
    have hT2 : T_plus^[L] ((2 ^ L * q + r₀ + δ : ℕ) : ℤ) = T_plus^[L] ((2 ^ L * q + r₀ : ℕ) : ℤ) := by
      rw [hcast]; exact hq.2.2.symm
    rw [hK2, hT2, ← hcol1] at hcol2
    exact_mod_cast hcol2
  · -- Part 2: Super-power-law k-blocks in BasinOne directly on frozen Collatz.iter!
    intro k hk B hB
    obtain ⟨L', K', r₁, y₁, hL', hK', hr₁_lt, hndvd_y₁, hcyl⟩ := exists_coalescing_kblock_cylinder k hk
    obtain ⟨C_B1, hCB1_pos, X₁, hX₁16, hW280⟩ :=
      Collatz.Wave280.theorem_unconditional_super_power_law_basin_one_on_frozen_iter (B + 1) (by positivity)
    let φ : ℕ := 2 * 3 ^ (K' - 1)
    have hφ_pos : 1 ≤ φ := by dsimp only [φ]; have : 1 ≤ 3 ^ (K' - 1) := Nat.one_le_pow _ _ (by omega); omega
    let C_k : ℕ := 2 ^ φ
    let A_k : ℕ := 2 ^ L' * C_k + 2 ^ L' + 1
    have hAk_pos : 1 ≤ A_k := by dsimp only [A_k]; omega
    -- Choose `X₀` large enough that `Y/3 = (X / A_k) / 3 ≥ max X₁ (y₁ + 16)` and all `O(1)`/`log X` losses
    -- are strictly absorbed into `X^(1 - C_{k,B} / (log (log X))^B)`!
    let C_kB : ℝ := C_B1 + 1
    have hCkB_pos : 0 < C_kB := by positivity
    -- Step 1: Pure combinatorial lower bound for any `X ≥ 3 * A_k * (y₁ + 2)`:
    have hcomb : ∀ X : ℕ, 3 * A_k * (y₁ + 2) ≤ X →
        let Y := X / A_k
        ((((Finset.Icc 1 ((Y - 1) / 3)).filter (· ∈ BasinOne)).card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) - (y₁ : ℝ)) /
            (φ : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun n => ∀ j < k, n + j ∈ BasinOne)).card : ℝ) := by
      intro X hX Y
      have hY_ge : 3 * (y₁ + 2) ≤ Y := by
        dsimp only [Y]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < A_k)).mpr (by nlinarith)
      let S_raw := (Finset.Icc 1 ((Y - 1) / 3)).filter (· ∈ BasinOne)
      let S_m := (Finset.Icc 1 Y).filter (fun m => m ∈ BasinOne ∧ ¬ (3 ∣ m))
      let S_m_hi := S_m.filter (fun m => y₁ ≤ m)
      let S_kblk := (Finset.Icc 1 X).filter (fun n => ∀ j < k, n + j ∈ BasinOne)
      -- Map 1: `x ∈ S_raw ↦ 3 * oddPart x + 1 ∈ S_m` (at most `Nat.log 2 Y + 2`-to-1!)
      have hmap1 : S_raw.card ≤ S_m.card * (Nat.log 2 Y + 2) := by
        have hfiber_le : ∀ m ∈ S_m,
            (S_raw.filter (fun x => 3 * oddPart x + 1 = m)).card ≤ Nat.log 2 Y + 2 := by
          intro m _
          have hinj : (S_raw.filter (fun x => 3 * oddPart x + 1 = m)).card ≤ (Finset.range (Nat.log 2 Y + 2)).card := by
            refine Finset.card_le_card_of_injOn (fun x => x.factorization 2) ?_ ?_
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxR, _⟩
              rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hxR).1 with ⟨hx1, hxY⟩
              rw [Finset.mem_coe, Finset.mem_range]
              dsimp only
              have hdvd : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
              have hpow_le : 2 ^ x.factorization 2 ≤ Y := (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
              have hlog_le : x.factorization 2 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by omega) hpow_le
              omega
            · intro x₁ hx₁ x₂ hx₂ heq
              rcases Finset.mem_filter.mp hx₁ with ⟨hx1R, hm1⟩
              rcases Finset.mem_filter.mp hx₂ with ⟨hx2R, hm2⟩
              have h1 := (oddPart_spec (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1R).1).1).1
              have h2 := (oddPart_spec (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2R).1).1).1
              dsimp only at heq
              have hop : oddPart x₁ = oddPart x₂ := by omega
              rw [← h1, ← h2, heq, hop]
          simpa using hinj
        have hmaps : ∀ x ∈ S_raw, 3 * oddPart x + 1 ∈ S_m := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxB⟩
          rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hxY⟩
          obtain ⟨hmul, hop_pos, hop_odd⟩ := oddPart_spec hx1
          have hop_le : oddPart x ≤ x := by
            have : 1 ≤ 2 ^ x.factorization 2 := Nat.one_le_pow _ _ (by omega)
            nlinarith
          have hopB : oddPart x ∈ BasinOne := oddPart_mem_basinOne hx1 hxB
          have hstep : Collatz.step (oddPart x) = 3 * oddPart x + 1 := by
            unfold Collatz.step; simp [show oddPart x % 2 ≠ 0 by omega]
          have hmB : 3 * oddPart x + 1 ∈ BasinOne := by
            rw [← hstep]; exact (isStepInvariant_basinOne (oddPart x) hop_pos).mp hopB
          have h3_le : 3 * oddPart x + 1 ≤ Y := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h3_le⟩, hmB, ?_⟩
          rintro ⟨c, hc⟩; omega
        have hpart : S_raw = S_m.biUnion (fun m => S_raw.filter (fun x => 3 * oddPart x + 1 = m)) := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hx; exact ⟨3 * oddPart x + 1, hmaps x hx, hx, rfl⟩
          · rintro ⟨_, _, hx, _⟩; exact hx
        calc S_raw.card
            ≤ ∑ m ∈ S_m, (S_raw.filter (fun x => 3 * oddPart x + 1 = m)).card := by
              conv_lhs => rw [hpart]
              exact Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ S_m, (Nat.log 2 Y + 2) := Finset.sum_le_sum hfiber_le
          _ = S_m.card * (Nat.log 2 Y + 2) := by simp
      -- Drop at most `y₁` elements `< y₁`: `S_m.card ≤ S_m_hi.card + y₁`
      have hdrop : S_m.card ≤ S_m_hi.card + y₁ := by
        have hsub : S_m ⊆ S_m_hi ∪ Finset.range y₁ := by
          intro m hm
          rw [Finset.mem_union]
          by_cases h : y₁ ≤ m
          · exact Or.inl (Finset.mem_filter.mpr ⟨hm, h⟩)
          · exact Or.inr (Finset.mem_range.mpr (by omega))
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_range]))
      -- Map 2: `m ∈ S_m_hi ↦ n(m) ∈ S_kblk` (at most `φ`-to-1!)
      let eOf (m : ℕ) : ℕ :=
        if h : ¬ (3 ∣ m) then Classical.choose (exists_two_pow_mul_modEq_three_pow hK' h hndvd_y₁) else 0
      have heOf_spec : ∀ m, ¬ (3 ∣ m) → eOf m < φ ∧ 2 ^ (eOf m) * m ≡ y₁ [MOD 3 ^ K'] := fun m hm => by
        dsimp only [eOf]; rw [dite_eq_left hm]
        exact Classical.choose_spec (exists_two_pow_mul_modEq_three_pow hK' hm hndvd_y₁)
      let nOf (m : ℕ) : ℕ := 2 ^ L' * ((2 ^ (eOf m) * m - y₁) / 3 ^ K') + r₁
      have hmap2_in : ∀ m ∈ S_m_hi, nOf m ∈ S_kblk := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmS, hmy₁⟩
        rcases Finset.mem_filter.mp hmS with ⟨hmIcc, hmB, hm3⟩
        rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmY⟩
        obtain ⟨he_lt, he_mod⟩ := heOf_spec m hm3
        have h2e_le : 2 ^ eOf m ≤ C_k := Nat.pow_le_pow_right (by omega) he_lt.le
        have hz_ge : y₁ ≤ 2 ^ eOf m * m := by
          have : 1 ≤ 2 ^ eOf m := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have hdvd : 3 ^ K' ∣ (2 ^ eOf m * m - y₁) :=
          (Nat.modEq_iff_dvd' hz_ge).mp he_mod.symm
        let q := (2 ^ eOf m * m - y₁) / 3 ^ K'
        have hq_mul : 3 ^ K' * q + y₁ = 2 ^ eOf m * m := by
          have := Nat.mul_div_cancel' hdvd; dsimp only [q]; omega
        have hq_le : q ≤ C_k * Y := by
          have h1 : q ≤ 2 ^ eOf m * m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
          have h2 : 2 ^ eOf m * m ≤ C_k * Y := Nat.mul_le_mul h2e_le hmY
          exact h1.trans h2
        have hn_pos : 1 ≤ nOf m := by
          by_contra h0
          have hn0 : nOf m = 0 := by omega
          have hiter0 : ∀ s : ℕ, Collatz.iter s 0 = 0 := fun s => by
            induction s with
            | zero => rfl
            | succ s ih => change Collatz.iter s (Collatz.step 0) = 0; rw [show Collatz.step 0 = 0 by decide]; exact ih
          have hc0 := hcyl q 0 (by omega)
          have heq0 : 2 ^ L' * q + r₁ + 0 = nOf m := by dsimp only [nOf, q]; omega
          rw [heq0, hn0, hiter0, hq_mul] at hc0
          have h2pos : 1 ≤ 2 ^ eOf m := Nat.one_le_pow _ _ (by omega)
          nlinarith
        have hn_le : nOf m ≤ X := by
          have h1 : nOf m ≤ 2 ^ L' * (C_k * Y) + 2 ^ L' := by
            change 2 ^ L' * q + r₁ ≤ 2 ^ L' * (C_k * Y) + 2 ^ L'
            have := Nat.mul_le_mul_left (2 ^ L') hq_le
            omega
          have h2 : 2 ^ L' * (C_k * Y) + 2 ^ L' ≤ A_k * Y := by
            dsimp only [A_k]
            have hY1 : 1 ≤ Y := by omega
            nlinarith
          exact h1.trans (h2.trans (Nat.div_mul_le_self X A_k |> fun h => by rwa [mul_comm] at h))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩, fun j hj => ?_⟩
        have hiter : Collatz.iter (L' + K') (nOf m + j) = 2 ^ eOf m * m := by
          dsimp only [nOf]
          have hq' : 2 ^ L' * q + r₁ + j = 2 ^ L' * ((2 ^ eOf m * m - y₁) / 3 ^ K') + r₁ + j := rfl
          rw [← hq', hcyl q j hj, hq_mul]
        have hmem : 2 ^ eOf m * m ∈ BasinOne :=
          mul_two_pow_mem_of_stepInvariant isStepInvariant_basinOne hm1 hmB (eOf m)
        exact (isStepInvariant_iter isStepInvariant_basinOne (L' + K') (nOf m + j) (by omega)).mpr (hiter.symm ▸ hmem)
      have hmap2 : S_m_hi.card ≤ S_kblk.card * φ := by
        have hfiber_le : ∀ n ∈ S_kblk, (S_m_hi.filter (fun m => nOf m = n)).card ≤ φ := by
          intro n _
          have hinj : (S_m_hi.filter (fun m => nOf m = n)).card ≤ (Finset.range φ).card := by
            refine Finset.card_le_card_of_injOn eOf ?_ ?_
            · intro m hm
              have hm3 : ¬ (3 ∣ m) := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.2
              rw [Finset.mem_coe, Finset.mem_range]
              exact (heOf_spec m hm3).1
            · intro m₁ hm₁ m₂ hm₂ heq
              rcases Finset.mem_filter.mp hm₁ with ⟨hm1_hi, hn1⟩
              rcases Finset.mem_filter.mp hm₂ with ⟨hm2_hi, hn2⟩
              rcases Finset.mem_filter.mp hm1_hi with ⟨hm1_S, hmy1⟩
              rcases Finset.mem_filter.mp hm2_hi with ⟨hm2_S, hmy2⟩
              have hm1_3 : ¬ (3 ∣ m₁) := (Finset.mem_filter.mp hm1_S).2.2
              have hm2_3 : ¬ (3 ∣ m₂) := (Finset.mem_filter.mp hm2_S).2.2
              have hm1_pos : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1_S).1).1
              have hm2_pos : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2_S).1).1
              have hq_eq : (2 ^ eOf m₁ * m₁ - y₁) / 3 ^ K' = (2 ^ eOf m₂ * m₂ - y₁) / 3 ^ K' := by
                have h2pos : 0 < 2 ^ L' := pow_pos (by omega) L'
                have hne : nOf m₁ = nOf m₂ := hn1.trans hn2.symm
                dsimp only [nOf] at hne
                exact Nat.eq_of_mul_eq_mul_left h2pos (by omega)
              have hdvd1 : 3 ^ K' ∣ (2 ^ eOf m₁ * m₁ - y₁) := by
                have h1 : y₁ ≤ 2 ^ eOf m₁ * m₁ := by
                  have : 1 ≤ 2 ^ eOf m₁ := Nat.one_le_pow _ _ (by omega); nlinarith
                exact (Nat.modEq_iff_dvd' h1).mp (heOf_spec m₁ hm1_3).2.symm
              have hdvd2 : 3 ^ K' ∣ (2 ^ eOf m₂ * m₂ - y₁) := by
                have h2 : y₁ ≤ 2 ^ eOf m₂ * m₂ := by
                  have : 1 ≤ 2 ^ eOf m₂ := Nat.one_le_pow _ _ (by omega); nlinarith
                exact (Nat.modEq_iff_dvd' h2).mp (heOf_spec m₂ hm2_3).2.symm
              have hsub_eq : 2 ^ eOf m₁ * m₁ - y₁ = 2 ^ eOf m₂ * m₂ - y₁ := by
                rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, hq_eq]
              have h1 : y₁ ≤ 2 ^ eOf m₁ * m₁ := by have : 1 ≤ 2 ^ eOf m₁ := Nat.one_le_pow _ _ (by omega); nlinarith
              have h2 : y₁ ≤ 2 ^ eOf m₂ * m₂ := by have : 1 ≤ 2 ^ eOf m₂ := Nat.one_le_pow _ _ (by omega); nlinarith
              have hmul_eq : 2 ^ eOf m₁ * m₁ = 2 ^ eOf m₂ * m₂ := by omega
              rw [heq] at hmul_eq
              exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hmul_eq
          simpa using hinj
        have hpart : S_m_hi = S_kblk.biUnion (fun n => S_m_hi.filter (fun m => nOf m = n)) := by
          ext m; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hm; exact ⟨nOf m, hmap2_in m hm, hm, rfl⟩
          · rintro ⟨_, _, hm, _⟩; exact hm
        calc S_m_hi.card
            ≤ ∑ n ∈ S_kblk, (S_m_hi.filter (fun m => nOf m = n)).card := by
              conv_lhs => rw [hpart]
              exact Finset.card_biUnion_le
          _ ≤ ∑ _n ∈ S_kblk, φ := Finset.sum_le_sum hfiber_le
          _ = S_kblk.card * φ := by simp
      have hlog_pos : (0 : ℝ) < ((Nat.log 2 Y + 2 : ℕ) : ℝ) := by positivity
      have hφ_pos_r : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast (show 0 < φ by omega)
      have h1 : (S_raw.card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) ≤ (S_m.card : ℝ) := by
        rw [div_le_iff₀ hlog_pos]; exact_mod_cast hmap1
      have h2 : (S_m.card : ℝ) - (y₁ : ℝ) ≤ (S_m_hi.card : ℝ) := by
        have : (S_m.card : ℝ) ≤ (S_m_hi.card : ℝ) + (y₁ : ℝ) := by exact_mod_cast hdrop
        linarith
      have h3 : (S_m_hi.card : ℝ) / (φ : ℝ) ≤ (S_kblk.card : ℝ) := by
        rw [div_le_iff₀ hφ_pos_r]; exact_mod_cast hmap2
      calc ((S_raw.card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) - (y₁ : ℝ)) / (φ : ℝ)
          ≤ (S_m_hi.card : ℝ) / (φ : ℝ) := div_le_div_of_nonneg_right (by linarith) hφ_pos_r.le
        _ ≤ (S_kblk.card : ℝ) := h3
    -- Step 2: Asymptotic absorption into `X^(1 - C_{k,B} / (log (log X))^B)`!
    have hlog_inf : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hll_inf : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hlog_inf
    have hY3_inf : Filter.Tendsto (fun X : ℕ => (((X / A_k) - 1) / 3 : ℕ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨A_k * (3 * M + 1), fun X hX => ?_⟩
      have h1 : 3 * M + 1 ≤ X / A_k := (Nat.le_div_iff_mul_le (by omega : 0 < A_k)).mpr (by nlinarith)
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 3)).mpr (by omega)
    -- Show `log(4 * A_k) + log(2 * φ * (log X / log 2 + 2))` divided by `log X / (log log X)^B` tends to `0`,
    -- and `2^(B+1) * C_B1 / log (log X)` tends to `0`!
    let K_const : ℝ := Real.log (4 * (A_k : ℝ)) + Real.log (2 * (φ : ℝ)) + Real.log (1 / Real.log 2 + 2)
    have hlim_ll_div : Filter.Tendsto (fun X : ℕ =>
        (Real.log (Real.log (X : ℝ))) ^ (B + 1) / Real.log (X : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ => u ^ (B + 1) * Real.exp (-u)) Filter.atTop (nhds 0) := by
        have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B + 1) 1 (by norm_num)
        simpa only [neg_one_mul] using this
      refine (h1.comp hll_inf).congr' ?_
      filter_upwards [hlog_inf.eventually_gt_atTop 1] with X hX
      dsimp only [Function.comp_def]
      rw [Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
    have hlim_c1 : Filter.Tendsto (fun X : ℕ =>
        (2 : ℝ) ^ (B + 1) * C_B1 / Real.log (Real.log (X : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hll_inf
    have hlim_c2 : Filter.Tendsto (fun X : ℕ =>
        (|K_const| + 2) * ((Real.log (Real.log (X : ℝ))) ^ (B + 1) / Real.log (X : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hlim_ll_div.const_mul (|K_const| + 2)
    have hlim_small : Filter.Tendsto (fun X : ℕ =>
        (2 : ℝ) ^ (B + 1) * C_B1 / Real.log (Real.log (X : ℝ)) +
        (|K_const| + 2) * ((Real.log (Real.log (X : ℝ))) ^ (B + 1) / Real.log (X : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hlim_c1.add hlim_c2
    have hlim_y1 : Filter.Tendsto (fun X : ℕ =>
        (2 * (y₁ : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2 + 2) / ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
      have hlog_sqrt : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hinv_sqrt : Filter.Tendsto (fun X : ℕ => (2 : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
      have hsum : Filter.Tendsto (fun X : ℕ =>
          (1 / Real.log 2) * (Real.log (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) + 2 / (X : ℝ) ^ (1 / 2 : ℝ))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero, add_zero] using (hlog_sqrt.const_mul (1 / Real.log 2)).add hinv_sqrt
      have hscaled : Filter.Tendsto (fun X : ℕ =>
          (2 * (y₁ : ℝ) + 1) * (4 * (A_k : ℝ)) ^ (1 / 2 : ℝ) *
            ((1 / Real.log 2) * (Real.log (X : ℝ) / (X : ℝ) ^ (1 / 2 : ℝ)) + 2 / (X : ℝ) ^ (1 / 2 : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hsum.const_mul ((2 * (y₁ : ℝ) + 1) * (4 * (A_k : ℝ)) ^ (1 / 2 : ℝ))
      refine hscaled.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have h4Ak_pos : (0 : ℝ) < 4 * (A_k : ℝ) := by positivity
      rw [Real.div_rpow hX_pos.le h4Ak_pos.le]
      field_simp [hX_pos.ne', (Real.rpow_pos_of_pos hX_pos (1 / 2)).ne', (Real.rpow_pos_of_pos h4Ak_pos (1 / 2)).ne']
    -- Combine all eventually-conditions into a single `X₀ ≥ 16`!
    have hev : ∀ᶠ X : ℕ in Filter.atTop,
        16 ≤ X ∧ 3 * A_k * (y₁ + 2) ≤ X ∧ 20 * A_k ≤ X ∧ X₁ ≤ ((X / A_k) - 1) / 3 ∧
        4 * (A_k : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧
        10 ≤ Real.log (X : ℝ) ∧ 2 ≤ Real.log (Real.log (X : ℝ)) ∧
        (2 : ℝ) ^ (B + 1) * C_B1 / Real.log (Real.log (X : ℝ)) +
          (|K_const| + 2) * ((Real.log (Real.log (X : ℝ))) ^ (B + 1) / Real.log (X : ℝ)) ≤ 1 ∧
        (2 * (y₁ : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2 + 2) / ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ)) ≤ 1 ∧
        C_B1 / (Real.log (Real.log (X : ℝ)) / 2) ^ (B + 1) ≤ 1 / 2 := by
      have h1 : ∀ᶠ X : ℕ in Filter.atTop, 4 * (A_k : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
      have h2 : ∀ᶠ X : ℕ in Filter.atTop, C_B1 / (Real.log (Real.log (X : ℝ)) / 2) ^ (B + 1) ≤ 1 / 2 := by
        have ht : Filter.Tendsto (fun X : ℕ => C_B1 / (Real.log (Real.log (X : ℝ)) / 2) ^ (B + 1))
            Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by positivity : 0 < B + 1)).comp (hll_inf.atTop_div_const (by norm_num)))
        exact (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num) |> fun ⟨N, hN⟩ =>
          Filter.eventually_atTop.mpr ⟨N, fun X hX => by
            have hd := hN X hX; rw [Real.dist_eq, sub_zero] at hd; linarith [(abs_le.mp hd.le).2]⟩
      have h3 : ∀ᶠ X : ℕ in Filter.atTop,
          (2 : ℝ) ^ (B + 1) * C_B1 / Real.log (Real.log (X : ℝ)) +
            (|K_const| + 2) * ((Real.log (Real.log (X : ℝ))) ^ (B + 1) / Real.log (X : ℝ)) ≤ 1 := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_small) 1 one_pos
        exact Filter.eventually_atTop.mpr ⟨N, fun X hX => by
          have hd := hN X hX; rw [Real.dist_eq, sub_zero] at hd; linarith [(abs_le.mp hd.le).2]⟩
      have h4 : ∀ᶠ X : ℕ in Filter.atTop,
          (2 * (y₁ : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2 + 2) / ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ)) ≤ 1 := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_y1) 1 one_pos
        exact Filter.eventually_atTop.mpr ⟨N, fun X hX => by
          have hd := hN X hX; rw [Real.dist_eq, sub_zero] at hd; linarith [(abs_le.mp hd.le).2]⟩
      filter_upwards [Filter.eventually_ge_atTop 16, Filter.eventually_ge_atTop (3 * A_k * (y₁ + 2)),
        Filter.eventually_ge_atTop (20 * A_k), hY3_inf.eventually_ge_atTop X₁,
        h1, hlog_inf.eventually_ge_atTop 10, hll_inf.eventually_ge_atTop 2, h3, h4, h2] with
        X c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨C_kB, hCkB_pos, max 16 X₀, le_max_left _ _, fun X hX => ?_⟩
    obtain ⟨hX16, hX_comb, hX20, hY3_X1, hX_sqrt, hlogX10, hllX2, hsmall, hy1_sm, hhalf⟩ :=
      hX₀ X (le_trans (le_max_right _ _) hX)
    let Y := X / A_k
    let Y₃ := (Y - 1) / 3
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := by linarith
    have hY3_ge : (X : ℝ) / (4 * (A_k : ℝ)) ≤ (Y₃ : ℝ) := by
      have hY_ge : X < A_k * Y + A_k := by
        have := Nat.div_add_mod X A_k
        have := Nat.mod_lt X (by omega : 0 < A_k)
        dsimp only [Y]; omega
      have hY3_nat : Y - 1 < 3 * Y₃ + 3 := by
        have := Nat.div_add_mod (Y - 1) 3
        have := Nat.mod_lt (Y - 1) (by omega : 0 < 3)
        dsimp only [Y₃]; omega
      have hY20 : 20 ≤ Y := (Nat.le_div_iff_mul_le (by omega : 0 < A_k)).mpr (by nlinarith)
      have hY3_6 : 6 ≤ Y₃ := by dsimp only [Y₃]; omega
      have hmul : X ≤ 4 * A_k * Y₃ := by
        have hY_lt : Y < 3 * Y₃ + 4 := by omega
        have h1 : A_k * Y ≤ A_k * (3 * Y₃ + 3) := Nat.mul_le_mul_left A_k (by omega)
        nlinarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (A_k : ℝ))]
      have : X ≤ Y₃ * (4 * A_k) := by linarith
      exact_mod_cast this
    have hY3_le_X : (Y₃ : ℝ) ≤ (X : ℝ) := by
      have : Y₃ ≤ X := ((Nat.div_le_self (Y - 1) 3).trans (Nat.sub_le Y 1)).trans (Nat.div_le_self X A_k)
      exact_mod_cast this
    have hY3_pos : (0 : ℝ) < (Y₃ : ℝ) := lt_of_lt_of_le (by positivity) hY3_ge
    have hlogY3_ge : Real.log (X : ℝ) - Real.log (4 * (A_k : ℝ)) ≤ Real.log (Y₃ : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) / (4 * (A_k : ℝ))) hY3_ge
      rwa [Real.log_div hX_pos.ne' (by positivity)] at h1
    have hlogY3_half : Real.log (X : ℝ) / 2 ≤ Real.log (Y₃ : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 4 * (A_k : ℝ)) hX_sqrt
      rw [Real.log_rpow hX_pos] at h1
      linarith
    have hlogY3_pos : 0 < Real.log (Y₃ : ℝ) := by linarith
    have hllY3_ge : Real.log (Real.log (X : ℝ)) / 2 ≤ Real.log (Real.log (Y₃ : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < Real.log (X : ℝ) / 2) hlogY3_half
      rw [Real.log_div hlogX_pos.ne' (by norm_num)] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hllY3_pos : 0 < Real.log (Real.log (Y₃ : ℝ)) := by linarith
    have hlogY3_le : Real.log (Y₃ : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hY3_pos hY3_le_X
    -- Apply Wave 280A on `Y₃`!
    have hw := hW280 Y₃ hY3_X1
    set αY := C_B1 / (Real.log (Real.log (Y₃ : ℝ))) ^ (B + 1)
    have hαY_le : αY ≤ C_B1 / (Real.log (Real.log (X : ℝ)) / 2) ^ (B + 1) := by
      dsimp only [αY]
      exact div_le_div_of_nonneg_left hCB1_pos.le (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hllY3_ge (by positivity))
    have hαY_half : αY ≤ 1 / 2 := hαY_le.trans hhalf
    have hlog2Y_le : ((Nat.log 2 Y + 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
      have hY_le : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X A_k
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (2 : ℝ) ^ (Nat.log 2 Y) ≤ (X : ℝ) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by
          have : 3 * (y₁ + 2) ≤ Y := (Nat.le_div_iff_mul_le (by omega : 0 < A_k)).mpr (by nlinarith)
          omega) : (2 : ℝ) ^ (Nat.log 2 Y) ≤ (Y : ℝ)).trans hY_le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have h3 : (Nat.log 2 Y : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr h2
      push_cast; linarith
    -- Show `y₁ ≤ (1/2) * Y₃^(1 - αY) / (Nat.log 2 Y + 2)`!
    have hy1_half : (y₁ : ℝ) ≤ (1 / 2 : ℝ) * ((Y₃ : ℝ) ^ (1 - αY) / ((Nat.log 2 Y + 2 : ℕ) : ℝ)) := by
      have hY3_ge1 : (1 : ℝ) ≤ (Y₃ : ℝ) := by exact_mod_cast (show 1 ≤ Y₃ by omega)
      have hpow_ge : ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ) ≤ (Y₃ : ℝ) ^ (1 - αY) := by
        calc ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ)
            ≤ (Y₃ : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hY3_ge (by norm_num)
          _ ≤ (Y₃ : ℝ) ^ (1 - αY) := Real.rpow_le_rpow_of_exponent_le hY3_ge1 (by linarith)
      have hlog2Y_pos : (0 : ℝ) < ((Nat.log 2 Y + 2 : ℕ) : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < Real.log (X : ℝ) / Real.log 2 + 2 := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
      have hdiv_le : ((Nat.log 2 Y + 2 : ℕ) : ℝ) / (Y₃ : ℝ) ^ (1 - αY) ≤
          (Real.log (X : ℝ) / Real.log 2 + 2) / ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ) :=
        div_le_div₀ hden_pos.le hlog2Y_le (Real.rpow_pos_of_pos (by positivity) _) hpow_ge
      have hmul_le : (2 * (y₁ : ℝ)) * (((Nat.log 2 Y + 2 : ℕ) : ℝ) / (Y₃ : ℝ) ^ (1 - αY)) ≤ 1 := by
        calc (2 * (y₁ : ℝ)) * (((Nat.log 2 Y + 2 : ℕ) : ℝ) / (Y₃ : ℝ) ^ (1 - αY))
            ≤ (2 * (y₁ : ℝ) + 1) * ((Real.log (X : ℝ) / Real.log 2 + 2) / ((X : ℝ) / (4 * (A_k : ℝ))) ^ (1 / 2 : ℝ)) :=
              mul_le_mul (by linarith) hdiv_le (by positivity) (by positivity)
          _ ≤ 1 := hy1_sm
      have hpow_pos : 0 < (Y₃ : ℝ) ^ (1 - αY) := Real.rpow_pos_of_pos hY3_pos _
      rw [show (1 / 2 : ℝ) * ((Y₃ : ℝ) ^ (1 - αY) / ((Nat.log 2 Y + 2 : ℕ) : ℝ)) =
        (Y₃ : ℝ) ^ (1 - αY) / (2 * ((Nat.log 2 Y + 2 : ℕ) : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      have hmul2 := mul_le_mul_of_nonneg_right hmul_le hpow_pos.le
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ hpow_pos.ne'] at hmul2
      linarith
    -- Combine with `hcomb`!
    have hcomb_X := hcomb X hX_comb
    have hφ_pos_r : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast (show 0 < φ by omega)
    have hlog2Y_pos : (0 : ℝ) < ((Nat.log 2 Y + 2 : ℕ) : ℝ) := by positivity
    have hlower : (Y₃ : ℝ) ^ (1 - αY) / (2 * (φ : ℝ) * (Real.log (X : ℝ) / Real.log 2 + 2)) ≤
        (((Finset.Icc 1 X).filter (fun n => ∀ j < k, n + j ∈ BasinOne)).card : ℝ) := by
      have h1 : (Y₃ : ℝ) ^ (1 - αY) / (2 * (φ : ℝ) * ((Nat.log 2 Y + 2 : ℕ) : ℝ)) ≤
          (((Finset.Icc 1 Y₃).filter (· ∈ BasinOne)).card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) / (φ : ℝ) -
            (y₁ : ℝ) / (φ : ℝ) := by
        have hstep : (Y₃ : ℝ) ^ (1 - αY) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) - (y₁ : ℝ) ≤
            (((Finset.Icc 1 Y₃).filter (· ∈ BasinOne)).card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) - (y₁ : ℝ) :=
          sub_le_sub_right (div_le_div_of_nonneg_right hw hlog2Y_pos.le) _
        have hdiv := div_le_div_of_nonneg_right (show (1 / 2 : ℝ) * ((Y₃ : ℝ) ^ (1 - αY) / ((Nat.log 2 Y + 2 : ℕ) : ℝ)) ≤
            (((Finset.Icc 1 Y₃).filter (· ∈ BasinOne)).card : ℝ) / ((Nat.log 2 Y + 2 : ℕ) : ℝ) - (y₁ : ℝ) by linarith) hφ_pos_r.le
        rw [sub_div] at hdiv
        exact (le_of_eq (by ring)).trans hdiv
      have h2 : (Y₃ : ℝ) ^ (1 - αY) / (2 * (φ : ℝ) * (Real.log (X : ℝ) / Real.log 2 + 2)) ≤
          (Y₃ : ℝ) ^ (1 - αY) / (2 * (φ : ℝ) * ((Nat.log 2 Y + 2 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hY3_pos.le _) (by positivity)
          (mul_le_mul_of_nonneg_left hlog2Y_le (by positivity))
      rw [← sub_div] at h1
      exact (h2.trans h1).trans hcomb_X
    -- Finally compare exponents via `Real.exp_le_exp`!
    refine (le_trans ?_ hlower)
    have hden_pos : 0 < 2 * (φ : ℝ) * (Real.log (X : ℝ) / Real.log 2 + 2) := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
    have hLHS_pos : 0 < (X : ℝ) ^ (1 - C_kB / (Real.log (Real.log (X : ℝ))) ^ B) :=
      Real.rpow_pos_of_pos hX_pos _
    have hRHS_pos : 0 < (Y₃ : ℝ) ^ (1 - αY) / (2 * (φ : ℝ) * (Real.log (X : ℝ) / Real.log 2 + 2)) :=
      div_pos (Real.rpow_pos_of_pos hY3_pos _) hden_pos
    rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_rpow hX_pos, Real.log_div (Real.rpow_pos_of_pos hY3_pos _).ne' hden_pos.ne',
      Real.log_rpow hY3_pos]
    have hlog_den : Real.log (2 * (φ : ℝ) * (Real.log (X : ℝ) / Real.log 2 + 2)) ≤
        Real.log (2 * (φ : ℝ)) + Real.log (1 / Real.log 2 + 2) + Real.log (Real.log (X : ℝ)) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle_prod : Real.log (X : ℝ) / Real.log 2 + 2 ≤ (1 / Real.log 2 + 2) * Real.log (X : ℝ) := by
        have : 2 ≤ 2 * Real.log (X : ℝ) := by linarith
        linarith [show (1 / Real.log 2 + 2) * Real.log (X : ℝ) = Real.log (X : ℝ) / Real.log 2 + 2 * Real.log (X : ℝ) by ring]
      rw [Real.log_mul (by positivity) (by positivity)]
      have h1 := Real.log_le_log (by positivity) hle_prod
      rw [Real.log_mul (by positivity) hlogX_pos.ne'] at h1
      linarith
    -- Abstract `Lx` and `llx` cleanly so arithmetic tactics run in <5k heartbeats!
    set Lx : ℝ := Real.log (X : ℝ)
    set llx : ℝ := Real.log Lx
    have hll_B1 : llx ^ (B + 1) = llx ^ B * llx := by
      rw [Real.rpow_add hllX_pos, Real.rpow_one]
    have hαY_bound : αY ≤ (2 : ℝ) ^ (B + 1) * C_B1 / llx ^ (B + 1) := by
      refine hαY_le.trans (le_of_eq ?_)
      rw [Real.div_rpow hllX_pos.le (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : llx ^ (B + 1) ≠ 0 := (Real.rpow_pos_of_pos hllX_pos (B + 1)).ne'
      have h2 : (2 : ℝ) ^ (B + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (B + 1)).ne'
      field_simp [h1, h2]
    have hαY_mul : αY * Real.log (Y₃ : ℝ) ≤
        ((2 : ℝ) ^ (B + 1) * C_B1 / llx) * (Lx / llx ^ B) := by
      calc αY * Real.log (Y₃ : ℝ)
          ≤ ((2 : ℝ) ^ (B + 1) * C_B1 / llx ^ (B + 1)) * Lx :=
            mul_le_mul hαY_bound hlogY3_le hlogY3_pos.le (by positivity)
        _ = ((2 : ℝ) ^ (B + 1) * C_B1 / llx) * (Lx / llx ^ B) := by
            rw [hll_B1]; ring
    have hconst_mul : Real.log (4 * (A_k : ℝ)) + Real.log (2 * (φ : ℝ)) +
        Real.log (1 / Real.log 2 + 2) + llx ≤
        ((|K_const| + 2) * (llx ^ (B + 1) / Lx)) * (Lx / llx ^ B) := by
      have h1 : Real.log (4 * (A_k : ℝ)) + Real.log (2 * (φ : ℝ)) + Real.log (1 / Real.log 2 + 2) ≤ |K_const| :=
        le_abs_self K_const
      have h2 : ((|K_const| + 2) * (llx ^ (B + 1) / Lx)) * (Lx / llx ^ B) = (|K_const| + 2) * llx := by
        rw [hll_B1]
        have hBne : llx ^ B ≠ 0 := (Real.rpow_pos_of_pos hllX_pos B).ne'
        field_simp [hlogX_pos.ne', hBne]
      rw [h2]
      have h3 : |K_const| ≤ |K_const| * llx := by
        have hka : 0 ≤ |K_const| := abs_nonneg K_const
        have h1ll : (1 : ℝ) ≤ llx := by linarith only [hllX2]
        have := mul_le_mul_of_nonneg_left h1ll hka
        rwa [mul_one] at this
      linarith only [h1, h3, hllX2]
    have htot : αY * Real.log (Y₃ : ℝ) + Real.log (4 * (A_k : ℝ)) +
        Real.log (2 * (φ : ℝ) * (Lx / Real.log 2 + 2)) ≤ C_kB * (Lx / llx ^ B) := by
      have hratio_nn : 0 ≤ Lx / llx ^ B := div_nonneg hlogX_pos.le (Real.rpow_nonneg hllX_pos.le _)
      have hsum_le : αY * Real.log (Y₃ : ℝ) +
          (Real.log (4 * (A_k : ℝ)) + Real.log (2 * (φ : ℝ)) + Real.log (1 / Real.log 2 + 2) + llx) ≤
          1 * (Lx / llx ^ B) := by
        have hadd := add_le_add hαY_mul hconst_mul
        rw [← add_mul] at hadd
        exact hadd.trans (mul_le_mul_of_nonneg_right hsmall hratio_nn)
      have hCkB_ge1 : (1 : ℝ) ≤ C_kB := by change (1 : ℝ) ≤ C_B1 + 1; linarith only [hCB1_pos]
      have hmul_ge := mul_le_mul_of_nonneg_right hCkB_ge1 hratio_nn
      linarith only [hlog_den, hsum_le, hmul_ge]
    have hLHS_exp : (1 - C_kB / llx ^ B) * Lx = Lx - C_kB * (Lx / llx ^ B) := by ring
    have hRHS_exp : (1 - αY) * Real.log (Y₃ : ℝ) = Real.log (Y₃ : ℝ) - αY * Real.log (Y₃ : ℝ) := by ring
    linarith only [hlogY3_ge, htot, hLHS_exp, hRHS_exp]

/-! ### Pillar 2, Theorem 6: Exact Möbius-to-Liouville Transfer, 2D Selberg Singular Series,
### Coalescence-to-Chowla Reduction, & Collatz Vinogradov/Goldbach Bridges -/

/-- Exact Liouville function `λ(n) = (-1)^{Ω(n)}` for `n ≥ 1`, `0` at `n = 0`. -/
def liouville (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ n.primeFactorsList.length

/-- 2D Selberg local weight `g*_{M}(r) = ∏_{p ∣ r} (if p ∣ M then 1/(p-1) else 2/(p-2))`. -/
noncomputable def selberg2DWeight (M r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)

/-- 2D Selberg sum `G_M(D) = ∑_{r ≤ D, μ²(r)=1, (r,6)=1} g*_M(r)`. -/
noncomputable def selbergG2D (M D : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 D).filter (fun r => Squarefree r ∧ Nat.Coprime r 6), selberg2DWeight M r

/-- Tao-good primes for cutoff `f` directly on frozen `Collatz.iter`. -/
def goodPrime (f : ℕ → ℝ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ t : ℕ, (Collatz.iter t p : ℝ) ≤ f p

/-- Prime counting function `π(X)` on `[1, X]`. -/
noncomputable def primeCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter Nat.Prime).card

/-- Total Goldbach representation count `r₂(M) = #{p < M : p, M - p prime}`. -/
noncomputable def r2Total (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p < M ∧ Nat.Prime (M - p))).card

/-- Tao-good Goldbach representation count `r₂^{good}(M)`. -/
noncomputable def r2Good (f : ℕ → ℝ) (M : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun p => goodPrime f p ∧ p < M ∧ goodPrime f (M - p))).card

/-- Total Vinogradov 3-prime count `r₃(N) = #{(p₁, p₂) : p₁, p₂, N - p₁ - p₂ prime}`. -/
noncomputable def r3Total (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 < N ∧ Nat.Prime (N - pq.1 - pq.2))).card

/-- Tao-good Vinogradov 3-prime count `r₃^{good}(N)`. -/
noncomputable def r3Good (f : ℕ → ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun pq => goodPrime f pq.1 ∧ goodPrime f pq.2 ∧ pq.1 + pq.2 < N ∧ goodPrime f (N - pq.1 - pq.2))).card

private lemma liouville_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouville (a * b) = liouville a * liouville b := by
  unfold liouville
  simp only [ha, hb, mul_ne_zero ha hb, ↓reduceIte]
  rw [← pow_add, ← List.length_append]
  congr 1
  exact (Nat.perm_primeFactorsList_mul ha hb).length_eq

private lemma liouville_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    liouville (p ^ k) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => unfold liouville; simp
  | succ k ih =>
    rw [pow_succ', liouville_mul hp.ne_zero (pow_ne_zero k hp.ne_zero), ih, pow_succ']
    congr 1
    unfold liouville
    simp only [hp.ne_zero, ↓reduceIte, Nat.primeFactorsList_prime hp, List.length_singleton, pow_one]

private lemma sum_moebius_sq_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    ∑ d ∈ (Nat.divisors (p ^ k)).filter (fun d => d ^ 2 ∣ p ^ k),
      (ArithmeticFunction.moebius (p ^ k / d ^ 2) : ℤ) = (-1 : ℤ) ^ k := by
  have hset : (Nat.divisors (p ^ k)).filter (fun d => d ^ 2 ∣ p ^ k) =
      (Finset.range (k / 2 + 1)).image (fun j => p ^ j) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hd, _⟩, hsq⟩
      rw [Nat.dvd_prime_pow hp] at hd
      rcases hd with ⟨j, _, rfl⟩
      rw [← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hsq
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero k hp.ne_zero⟩, ?_⟩
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
  rw [hset, Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective hp.two_le h)]
  rw [Finset.sum_eq_single (k / 2)]
  · have hdiv : p ^ k / (p ^ (k / 2)) ^ 2 = p ^ (k % 2) := by
      rw [← pow_mul, Nat.pow_div (by omega) hp.pos]
      congr 1; omega
    rw [hdiv]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hmod : (m + m) % 2 = 0 := by omega
      rw [hmod, pow_zero, ArithmeticFunction.moebius_apply_one,
        show m + m = 2 * m by ring, pow_mul]
      norm_num
    · have hmod : (2 * m + 1) % 2 = 1 := by omega
      rw [hmod, pow_one, ArithmeticFunction.moebius_apply_prime hp, pow_succ, pow_mul]
      norm_num
  · intro j hj hne
    have hj_lt : j < k / 2 := by have := Finset.mem_range.mp hj; omega
    have hdiv : p ^ k / (p ^ j) ^ 2 = p ^ (k - 2 * j) := by
      rw [← pow_mul, Nat.pow_div (by omega) hp.pos]; congr 1; omega
    rw [hdiv]
    have hnsq : ¬ Squarefree (p ^ (k - 2 * j)) := by
      intro hsq
      have h2 : p * p ∣ p ^ (k - 2 * j) := by
        rw [← sq]; exact Nat.pow_dvd_pow p (by omega)
      exact hp.not_isUnit (hsq p h2)
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma liouville_eq_sum_moebius_sq :
    ∀ m : ℕ, 1 ≤ m →
      liouville m =
        ∑ d ∈ (Nat.divisors m).filter (fun d => d ^ 2 ∣ m),
          (ArithmeticFunction.moebius (m / d ^ 2) : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; unfold liouville; simp [Finset.filter_singleton]
    · let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hm1
      let k := m.factorization p
      have hk1 : 1 ≤ k := by
        have h1 : p ^ 1 ∣ m := by simpa using Nat.minFac_dvd m
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp h1
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let r := m / p ^ k
      have hm_eq : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
        rw [hr0, mul_zero] at hm_eq; omega
      have hr_lt : r < m := by
        have h2 : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
        nlinarith
      have hndvd_r : ¬ (p ∣ r) := by
        intro hpr
        have hpow : p ^ (k + 1) ∣ m := by rw [pow_succ, ← hm_eq]; exact mul_dvd_mul_left _ hpr
        have := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hpow
        omega
      have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hndvd_r).pow_left k
      rw [← hm_eq, liouville_mul (pow_ne_zero k hp.ne_zero) (by omega),
        liouville_prime_pow hp k, ih r hr_lt hr_pos, ← sum_moebius_sq_prime_pow hp k]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun (ab : ℕ × ℕ) _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
      · intro ⟨d₁, d₂⟩ hd
        rcases Finset.mem_product.mp hd with ⟨hd₁, hd₂⟩
        rcases Finset.mem_filter.mp hd₁ with ⟨hd₁_div, hd₁_sq⟩
        rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_div, hd₂_sq⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd₁_div)
          (Nat.dvd_of_mem_divisors hd₂_div), by omega⟩, ?_⟩
        rw [mul_pow]; exact mul_dvd_mul hd₁_sq hd₂_sq
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        rcases Finset.mem_product.mp h₁ with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp h₂ with ⟨ha₂, hb₂⟩
        have hda₁ : a₁ ∣ p ^ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₁).1
        have hda₂ : a₂ ∣ p ^ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₂).1
        have hdb₁ : b₁ ∣ r := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₁).1
        have hdb₂ : b₂ ∣ r := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₂).1
        have hcop1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left hda₁).coprime_dvd_right hdb₂
        have hcop2 : Nat.Coprime a₂ b₁ := (hcop.coprime_dvd_left hda₂).coprime_dvd_right hdb₁
        have ha1_dvd : a₁ ∣ a₂ := hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁)
        have ha2_dvd : a₂ ∣ a₁ := hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂)
        have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha1_dvd ha2_dvd
        have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos hda₁ (pow_pos hp.pos k)
        exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left ha_pos (ha_eq ▸ heq))
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sq⟩
        let d₁ := Nat.gcd d (p ^ k)
        let d₂ := Nat.gcd d r
        have hd_eq : d₁ * d₂ = d := by
          have hd_dvd : d ∣ p ^ k * r := Nat.dvd_of_mem_divisors hd_div
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (mul_pos (pow_pos hp.pos k) (by omega))
          have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left _ hd_pos
          have hcop12 : Nat.Coprime d₁ d₂ :=
            (hcop.coprime_dvd_left (Nat.gcd_dvd_right d (p ^ k))).coprime_dvd_right (Nat.gcd_dvd_right d r)
          have hdvd1 : d₁ * d₂ ∣ d :=
            hcop12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          have hq_dvd_r : d / d₁ ∣ r := by
            have hcop_q : Nat.Coprime (d / d₁) (p ^ k / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
            have hmul_dvd : d₁ * (d / d₁) ∣ d₁ * ((p ^ k / d₁) * r) := by
              rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d (p ^ k)), ← mul_assoc,
                Nat.mul_div_cancel' (Nat.gcd_dvd_right d (p ^ k))]
              exact hd_dvd
            have h1 : d / d₁ ∣ (p ^ k / d₁) * r := (mul_dvd_mul_iff_left hd₁_pos.ne').mp hmul_dvd
            exact hcop_q.dvd_of_dvd_mul_left h1
          have hq_dvd_d₂ : d / d₁ ∣ d₂ := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d (p ^ k))) hq_dvd_r
          have hdvd2 : d ∣ d₁ * d₂ := by
            rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left d (p ^ k))]
            exact mul_dvd_mul_left d₁ hq_dvd_d₂
          exact Nat.dvd_antisymm hdvd1 hdvd2
        have hd₁_sq : d₁ ^ 2 ∣ p ^ k := by
          have hcop_sq : Nat.Coprime (d₁ ^ 2) r := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d (p ^ k))).pow_left 2
          have h1 : d₁ ^ 2 ∣ p ^ k * r := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d (p ^ k)) 2).trans hd_sq
          exact hcop_sq.dvd_of_dvd_mul_right h1
        have hd₂_sq : d₂ ^ 2 ∣ r := by
          have hcop_sq : Nat.Coprime (d₂ ^ 2) (p ^ k) :=
            (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d r)).pow_left 2
          have h1 : d₂ ^ 2 ∣ p ^ k * r := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d r) 2).trans hd_sq
          exact hcop_sq.dvd_of_dvd_mul_left h1
        refine ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.gcd_dvd_right d (p ^ k), pow_ne_zero k hp.ne_zero⟩, hd₁_sq⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d r, by omega⟩, hd₂_sq⟩⟩, hd_eq⟩
      · intro ⟨d₁, d₂⟩ hd
        rcases Finset.mem_product.mp hd with ⟨hd₁, hd₂⟩
        have hd₁_sq : d₁ ^ 2 ∣ p ^ k := (Finset.mem_filter.mp hd₁).2
        have hd₂_sq : d₂ ^ 2 ∣ r := (Finset.mem_filter.mp hd₂).2
        have hdiv_eq : p ^ k * r / (d₁ * d₂) ^ 2 = (p ^ k / d₁ ^ 2) * (r / d₂ ^ 2) := by
          rw [mul_pow, Nat.mul_div_mul_comm hd₁_sq hd₂_sq]
        have hcop_q : Nat.Coprime (p ^ k / d₁ ^ 2) (r / d₂ ^ 2) :=
          (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_sq)).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂_sq)
        rw [hdiv_eq]
        exact (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q).symm

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pr : Nat.Prime a := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs_ne : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs_pr p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hs_ne, ha_pr.primeFactors, ih hs_pr]
    ext x; simp

private lemma selbergG2D_lower_bound (M D : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Squarefree n ∧ Nat.Coprime n 6),
        (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ≤
      selbergG2D M D *
        ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  let R := (Finset.Icc 1 D).filter (fun r => Squarefree r ∧ Nat.Coprime r 6)
  let P := M.primeFactors.filter (fun p => 5 ≤ p)
  have hP_ge5 : ∀ p ∈ P, 5 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2
  have hprod_eq : ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      ∑ S ∈ P.powerset, ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) := by
    have hrew : ∀ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + (1 : ℝ) / ((p : ℝ) - 2) := fun p hp => by
      have hp5 : 5 ≤ p := hP_ge5 p hp
      have hne : (p : ℝ) - 2 ≠ 0 := by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        linarith
      field_simp [hne]; ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  unfold selbergG2D
  change _ ≤ (∑ r ∈ R, selberg2DWeight M r) * ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  rw [hprod_eq, Finset.sum_mul_sum]
  -- Every term in `R ×ˢ P.powerset` is nonneg!
  have hterm_nn : ∀ rs ∈ R ×ˢ P.powerset,
      0 ≤ selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) := by
    intro ⟨r, S⟩ hrs
    rcases Finset.mem_product.mp hrs with ⟨hr, hS⟩
    have hr6 : Nat.Coprime r 6 := (Finset.mem_filter.mp hr).2.2
    refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (Finset.prod_nonneg fun p hp => ?_)
    · have hp5 : 5 ≤ p := by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hnot2 : ¬ (2 ∣ p) := fun h2 => by
          have : 2 ∣ Nat.gcd r 6 := Nat.dvd_gcd (h2.trans hp_dvd) (by decide)
          rw [hr6.gcd_eq_one] at this; omega
        have hnot3 : ¬ (3 ∣ p) := fun h3 => by
          have : 3 ∣ Nat.gcd r 6 := Nat.dvd_gcd (h3.trans hp_dvd) (by decide)
          rw [hr6.gcd_eq_one] at this; omega
        have h2 := hp_pr.two_le
        have : p ≠ 2 := by rintro rfl; exact hnot2 (dvd_refl 2)
        have : p ≠ 3 := by rintro rfl; exact hnot3 (dvd_refl 3)
        have : p ≠ 4 := by rintro rfl; exact hnot2 (by decide)
        omega
      have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      split_ifs <;> exact div_nonneg (by positivity) (by linarith)
    · have hp5 : 5 ≤ p := hP_ge5 p (Finset.mem_powerset.mp hS hp)
      have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      exact div_nonneg (by norm_num) (by linarith)
  -- For each `n ∈ R`, collect all `(r, S) ∈ R ×ˢ P.powerset` with `r.primeFactors ∪ S = n.primeFactors`!
  let fiber (n : ℕ) : Finset (ℕ × Finset ℕ) :=
    (R ×ˢ P.powerset).filter (fun rs => rs.1.primeFactors ∪ rs.2 = n.primeFactors)
  have hdisj : Set.PairwiseDisjoint (R : Set ℕ) fiber := by
    intro n₁ hn₁ n₂ hn₂ hne
    change Disjoint (fiber n₁) (fiber n₂)
    rw [Finset.disjoint_left]
    intro rs h1 h2
    have hpf : n₁.primeFactors = n₂.primeFactors :=
      ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
    have hsq1 : Squarefree n₁ := (Finset.mem_filter.mp hn₁).2.1
    have hsq2 : Squarefree n₂ := (Finset.mem_filter.mp hn₂).2.1
    have h1eq : ∏ p ∈ n₁.primeFactors, p = n₁ := Nat.prod_primeFactors_of_squarefree hsq1
    have h2eq : ∏ p ∈ n₂.primeFactors, p = n₂ := Nat.prod_primeFactors_of_squarefree hsq2
    exact hne (h1eq.symm.trans ((congr_arg (fun s => ∏ p ∈ s, p) hpf).trans h2eq))
  have hsub : R.biUnion fiber ⊆ R ×ˢ P.powerset := by
    intro rs hrs
    rcases Finset.mem_biUnion.mp hrs with ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  -- For each `n ∈ R`, prove `2^(ω(n)) / n ≤ ∑ rs ∈ fiber n, ...`!
  have hfiber_ge : ∀ n ∈ R,
      (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ≤
        ∑ rs ∈ fiber n, selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnsq, hn6⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnD⟩
    have hn_ge5 : ∀ p ∈ n.primeFactors, 5 ≤ p := fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hnot2 : ¬ (2 ∣ p) := fun h2 => by
        have : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd (h2.trans hp_dvd) (by decide)
        rw [hn6.gcd_eq_one] at this; omega
      have hnot3 : ¬ (3 ∣ p) := fun h3 => by
        have : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd (h3.trans hp_dvd) (by decide)
        rw [hn6.gcd_eq_one] at this; omega
      have h2 := hp_pr.two_le
      have : p ≠ 2 := by rintro rfl; exact hnot2 (dvd_refl 2)
      have : p ≠ 3 := by rintro rfl; exact hnot3 (dvd_refl 3)
      have : p ≠ 4 := by rintro rfl; exact hnot2 (by decide)
      omega
    -- Step 1: `2^(ω(n)) / n ≤ ∏ p ∈ n.primeFactors, 2 / (p - 2)`
    have hprod_ge : (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ≤
        ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
      have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
        have hnat := Nat.prod_primeFactors_of_squarefree hnsq
        conv_lhs => rw [← hnat]
        rw [Nat.cast_prod]
      rw [hn_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
      have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn_ge5 p hp
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    let nP := n.primeFactors.filter (fun p => p ∣ M)
    let nQ := n.primeFactors.filter (fun p => ¬ (p ∣ M))
    have hdisj_PQ : Disjoint nP nQ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion_PQ : nP ∪ nQ = n.primeFactors := by
      ext p; simp only [nP, nQ, Finset.mem_union, Finset.mem_filter]; tauto
    have hprod_split : ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) =
        (∏ p ∈ nQ, (2 : ℝ) / ((p : ℝ) - 2)) *
        ∑ S ∈ nP.powerset,
          ((∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) *
           (∏ p ∈ nP \ S, (1 : ℝ) / ((p : ℝ) - 1)) *
           ∑ B ∈ S.powerset, ∏ p ∈ B, (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [← hunion_PQ, Finset.prod_union hdisj_PQ, mul_comm]
      congr 1
      have hrew_p : ∀ p ∈ nP, (2 : ℝ) / ((p : ℝ) - 2) =
          ((1 : ℝ) / ((p : ℝ) - 2)) * (1 + (1 : ℝ) / ((p : ℝ) - 1)) + (1 : ℝ) / ((p : ℝ) - 1) := fun p hp => by
        have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hn_ge5 p (Finset.mem_filter.mp hp).1
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      rw [Finset.prod_congr rfl hrew_p, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_one_add]
      ring
    -- Rewrite the double sum over `(S, B)` with `S ⊆ nP, B ⊆ S` as a sum over `fiber n`!
    have hsum_eq_fiber :
        (∏ p ∈ nQ, (2 : ℝ) / ((p : ℝ) - 2)) *
        ∑ S ∈ nP.powerset,
          ((∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) *
           (∏ p ∈ nP \ S, (1 : ℝ) / ((p : ℝ) - 1)) *
           ∑ B ∈ S.powerset, ∏ p ∈ B, (1 : ℝ) / ((p : ℝ) - 1)) ≤
        ∑ rs ∈ fiber n, selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) := by
      -- Pull outer factors inside and map `(S, B) ↦ (∏ p ∈ nQ ∪ (nP \ S) ∪ B, p, S) ∈ fiber n`!
      let SB := nP.powerset.sigma (fun S => S.powerset)
      have hlhs_sigma : (∏ p ∈ nQ, (2 : ℝ) / ((p : ℝ) - 2)) *
          ∑ S ∈ nP.powerset,
            ((∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)) *
             (∏ p ∈ nP \ S, (1 : ℝ) / ((p : ℝ) - 1)) *
             ∑ B ∈ S.powerset, ∏ p ∈ B, (1 : ℝ) / ((p : ℝ) - 1)) =
          ∑ x ∈ SB,
            selberg2DWeight M (∏ p ∈ (nQ ∪ (nP \ x.1) ∪ x.2), p) *
              ∏ p ∈ x.1, (1 : ℝ) / ((p : ℝ) - 2) := by
        rw [Finset.mul_sum, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSnP : S ⊆ nP := Finset.mem_powerset.mp hS
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBS : B ⊆ S := Finset.mem_powerset.mp hB
        let A := nQ ∪ (nP \ S) ∪ B
        have hA_pr : ∀ p ∈ A, Nat.Prime p := fun p hp => by
          have : p ∈ n.primeFactors := by
            simp only [A, Finset.mem_union, Finset.mem_sdiff] at hp
            rcases hp with (h1 | ⟨h2, _⟩) | h3
            · exact (Finset.mem_filter.mp h1).1
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp (hSnP (hBS h3))).1
          exact Nat.prime_of_mem_primeFactors this
        have hpfA : (∏ p ∈ A, p).primeFactors = A := primeFactors_prod_primes A hA_pr
        have hd1 : Disjoint nQ (nP \ S) := hdisj_PQ.symm.mono_right Finset.sdiff_subset
        have hd2 : Disjoint (nQ ∪ (nP \ S)) B := by
          rw [Finset.disjoint_union_left]
          refine ⟨hdisj_PQ.symm.mono_right (hBS.trans hSnP), Finset.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
          exact (Finset.mem_sdiff.mp hp1).2 (hBS hp2)
        unfold selberg2DWeight
        rw [hpfA]
        change _ = (∏ p ∈ nQ ∪ (nP \ S) ∪ B, _) * _
        rw [Finset.prod_union hd2, Finset.prod_union hd1]
        have hQ : ∏ p ∈ nQ, (if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) =
            ∏ p ∈ nQ, (2 : ℝ) / ((p : ℝ) - 2) :=
          Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2
        have hNS : ∏ p ∈ nP \ S, (if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) =
            ∏ p ∈ nP \ S, (1 : ℝ) / ((p : ℝ) - 1) :=
          Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hBp : ∏ p ∈ B, (if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) =
            ∏ p ∈ B, (1 : ℝ) / ((p : ℝ) - 1) :=
          Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp (hSnP (hBS hp))).2
        rw [hQ, hNS, hBp]; ring
      rw [hlhs_sigma]
      -- The map `x ↦ (∏ p ∈ nQ ∪ (nP \ x.1) ∪ x.2, p, x.1)` is injective from `SB` into `fiber n`!
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := SB.image (fun x => (∏ p ∈ (nQ ∪ (nP \ x.1) ∪ x.2), p, x.1)))
        (t := fiber n) ?_ (fun rs hrs _ => hterm_nn rs (Finset.mem_filter.mp hrs).1))
      · rw [Finset.sum_image]
        intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨hS1, hB1⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨hS2, hB2⟩
        have hSeq : x₁.1 = x₂.1 := (Prod.mk.inj heq).2
        have hAeq_prod : ∏ p ∈ (nQ ∪ (nP \ x₁.1) ∪ x₁.2), p = ∏ p ∈ (nQ ∪ (nP \ x₂.1) ∪ x₂.2), p :=
          (Prod.mk.inj heq).1
        have hpr1 : ∀ p ∈ nQ ∪ (nP \ x₁.1) ∪ x₁.2, Nat.Prime p := fun p hp => by
          simp only [Finset.mem_union, Finset.mem_sdiff] at hp
          rcases hp with (h1 | ⟨h2, _⟩) | h3
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hS1 (Finset.mem_powerset.mp hB1 h3))).1
        have hpr2 : ∀ p ∈ nQ ∪ (nP \ x₂.1) ∪ x₂.2, Nat.Prime p := fun p hp => by
          simp only [Finset.mem_union, Finset.mem_sdiff] at hp
          rcases hp with (h1 | ⟨h2, _⟩) | h3
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h1).1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hS2 (Finset.mem_powerset.mp hB2 h3))).1
        have hAeq : nQ ∪ (nP \ x₁.1) ∪ x₁.2 = nQ ∪ (nP \ x₂.1) ∪ x₂.2 := by
          rw [← primeFactors_prod_primes _ hpr1, ← primeFactors_prod_primes _ hpr2, hAeq_prod]
        have hBeq : x₁.2 = x₂.2 := by
          ext p
          have hmem_iff := Finset.ext_iff.mp hAeq p
          simp only [Finset.mem_union, Finset.mem_sdiff, hSeq] at hmem_iff
          constructor
          · intro hp
            have hpS : p ∈ x₂.1 := hSeq ▸ Finset.mem_powerset.mp hB1 hp
            have hpP : p ∈ nP := Finset.mem_powerset.mp hS2 hpS
            have hnotQ : p ∉ nQ := Finset.disjoint_left.mp hdisj_PQ hpP
            rcases hmem_iff.mp (Or.inr hp) with (hQ | ⟨_, hnotS⟩) | hB
            · exact absurd hQ hnotQ
            · exact absurd hpS hnotS
            · exact hB
          · intro hp
            have hpS : p ∈ x₂.1 := Finset.mem_powerset.mp hB2 hp
            have hpP : p ∈ nP := Finset.mem_powerset.mp hS2 hpS
            have hnotQ : p ∉ nQ := Finset.disjoint_left.mp hdisj_PQ hpP
            rcases hmem_iff.mpr (Or.inr hp) with (hQ | ⟨_, hnotS⟩) | hB
            · exact absurd hQ hnotQ
            · exact absurd hpS hnotS
            · exact hB
        exact Sigma.ext hSeq (heq_of_eq hBeq)
      · intro rs hrs
        rcases Finset.mem_image.mp hrs with ⟨⟨S, B⟩, hSB, rfl⟩
        rcases Finset.mem_sigma.mp hSB with ⟨hS, hB⟩
        have hSnP : S ⊆ nP := Finset.mem_powerset.mp hS
        have hBS : B ⊆ S := Finset.mem_powerset.mp hB
        let A := nQ ∪ (nP \ S) ∪ B
        have hA_sub : A ⊆ n.primeFactors := by
          intro p hp
          simp only [A, Finset.mem_union, Finset.mem_sdiff] at hp
          rcases hp with (h1 | ⟨h2, _⟩) | h3
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp (hSnP (hBS h3))).1
        have hA_pr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hA_sub hp)
        have hr_dvd : (∏ p ∈ A, p) ∣ n := by
          rw [← Nat.prod_primeFactors_of_squarefree hnsq]
          exact Finset.prod_dvd_prod_of_subset A n.primeFactors id hA_sub
        have hr_pos : 1 ≤ ∏ p ∈ A, p := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
        have hr_le : ∏ p ∈ A, p ≤ D := (Nat.le_of_dvd (by omega) hr_dvd).trans hnD
        have hr_sq : Squarefree (∏ p ∈ A, p) := hnsq.squarefree_of_dvd hr_dvd
        have hr_cop : Nat.Coprime (∏ p ∈ A, p) 6 := hn6.coprime_dvd_left hr_dvd
        have hS_P : S ⊆ P := fun p hp => by
          have hpP := hSnP hp
          rcases Finset.mem_filter.mp hpP with ⟨hp_n, hp_M⟩
          have hp_pr := Nat.prime_of_mem_primeFactors hp_n
          have hM_ne : M ≠ 0 := by omega
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hp_M, hM_ne⟩, hn_ge5 p hp_n⟩
        have hunion_eq : (∏ p ∈ A, p).primeFactors ∪ S = n.primeFactors := by
          rw [primeFactors_prod_primes A hA_pr]
          ext p
          simp only [A, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (((h1 | ⟨h2, _⟩) | h3) | h4)
            · exact (Finset.mem_filter.mp h1).1
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp (hSnP (hBS h3))).1
            · exact (Finset.mem_filter.mp (hSnP h4)).1
          · intro hp
            rw [← hunion_PQ, Finset.mem_union] at hp
            rcases hp with hpP | hpQ
            · by_cases hpS : p ∈ S
              · exact Or.inr hpS
              · exact Or.inl (Or.inl (Or.inr ⟨hpP, hpS⟩))
            · exact Or.inl (Or.inl (Or.inl hpQ))
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq, hr_cop⟩,
          Finset.mem_powerset.mpr hS_P⟩, hunion_eq⟩
    exact hprod_ge.trans (hprod_split.trans_le hsum_eq_fiber)
  calc ∑ n ∈ R, (2 : ℝ) ^ n.primeFactors.card / (n : ℝ)
      ≤ ∑ n ∈ R, ∑ rs ∈ fiber n, selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) :=
        Finset.sum_le_sum hfiber_ge
    _ = ∑ rs ∈ R.biUnion fiber, selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ rs ∈ R ×ˢ P.powerset, selberg2DWeight M rs.1 * ∏ p ∈ rs.2, (1 : ℝ) / ((p : ℝ) - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun rs hrs _ => hterm_nn rs hrs)
    _ = ∑ i ∈ R, ∑ j ∈ P.powerset, selberg2DWeight M i * ∏ p ∈ j, (1 : ℝ) / ((p : ℝ) - 2) :=
        Finset.sum_product _ _ _

/-- **Pillar 2, Theorem 6 (`theorem_collatz_mobius_liouville_transfer_and_additive_prime_bridges`):**
1. **Exact Möbius-to-Liouville Transfer & Odd-`d` `v₂`-Split:**
   For EVERY `m ≥ 1`, `λ(m) = ∑_{d² ∣ m} μ(m / d²)`, and for EVERY `X ≥ 1` and `F : ℕ → ℝ`,
   `∑_{n=1}^X λ(n) F(n) = ∑_{v=0}^{⌊log₂ X⌋} (-1)^v ∑_{d odd, 2^v d² ≤ X} ∑_{r odd ≤ X/(2^v d²)} μ(r) F(2^v d² r)`;
2. **Exact 2D Selberg Singular-Series Identity & Uniform Lower Bound:**
   `(1 + 1/(p-1))(1 + 1/(p-2)) = 1 + 2/(p-2)` AND for all `M ≥ 1, D ≥ 1`,
   `∑_{n ≤ D, μ²(n)=1, (n,6)=1} 2^{ω(n)}/n ≤ G_M(D) * ∏_{p ∣ M, p ≥ 5} (p - 1)/(p - 2)`;
3. **Coalescence-to-Chowla Reduction on `Collatz.iter`:**
   For EVERY shift `h ≥ 1`, `L₀ ≥ 1`, `X ≥ 1`, and every `±1`-valued `T_plus^[L₀]`-observable `F`:
   `|X⁻¹ ∑_{n=1}^X μ(n)μ(n+h) F(n) F(n+h) - X⁻¹ ∑_{n=1}^X μ(n)μ(n+h)| ≤ 2 * (C₁ log(h+2)/√L₀ + 2^{L₀}/X)`;
4. **Unconditional Collatz Exceptional-Set Goldbach & Vinogradov Three-Primes Reductions** cleanly
   wired to `Collatz.Wave286.theorem_tao_full_arbitrarily_slow_conjecture_for_100pct_of_primes_on_frozen_iter`:
   - For EVERY `f → +∞`, `(∑_{M=1}^X (r₂(M) - r₂^{good}(M))) / π(X)² → 0` and for every `ε > 0`,
     `|{M ∈ [1, X] : r₂(M) - r₂^{good}(M) > ε π(X)²/X}| / X → 0`;
   - For EVERY `f → +∞` and `N : ℕ`, `r₃(N) - r₃^{good}(N) ≤ 3 ∑_{p ≤ N bad} r₂(N - p)`, and under
     any `L²`-on-primes bound `∑_{p ≤ N} r₂(N-p)² ≤ C_s π(N) (N / (log N)²)²`, we have
     `(r₃(N) - r₃^{good}(N)) / (π(N) * N / (log N)²) → 0`! -/
theorem theorem_collatz_mobius_liouville_transfer_and_additive_prime_bridges :
    ((∀ m : ℕ, 1 ≤ m →
        liouville m = ∑ d ∈ (Nat.divisors m).filter (fun d => d ^ 2 ∣ m),
          (ArithmeticFunction.moebius (m / d ^ 2) : ℤ)) ∧
      (∀ (X : ℕ) (F : ℕ → ℝ), 1 ≤ X →
        ∑ n ∈ Finset.Icc 1 X, (liouville n : ℝ) * F n =
          ∑ v ∈ Finset.range (Nat.log 2 X + 1), (-1 : ℝ) ^ v *
            ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ 2 ^ v * d ^ 2 ≤ X),
              ∑ r ∈ (Finset.Icc 1 (X / (2 ^ v * d ^ 2))).filter Odd,
                (ArithmeticFunction.moebius r : ℝ) * F (2 ^ v * d ^ 2 * r))) ∧
    ((∀ p : ℝ, p ≠ 1 → p ≠ 2 → (1 + 1 / (p - 1)) * (1 + 1 / (p - 2)) = 1 + 2 / (p - 2)) ∧
      (∀ M D : ℕ, 1 ≤ M →
        ∑ n ∈ (Finset.Icc 1 D).filter (fun n => Squarefree n ∧ Nat.Coprime n 6),
            (2 : ℝ) ^ n.primeFactors.card / (n : ℝ) ≤
          selbergG2D M D *
            ∏ p ∈ M.primeFactors.filter (fun p => 5 ≤ p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (h L₀ X : ℕ) (F : ℕ → ℝ), 1 ≤ h → 1 ≤ L₀ → 1 ≤ X →
        (∀ n : ℕ, F n = 1 ∨ F n = -1) →
        (∀ a b : ℕ, T_plus^[L₀] (a : ℤ) = T_plus^[L₀] (b : ℤ) → F a = F b) →
        |(X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h)) -
          (X : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 X,
              ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))| ≤
          2 * (C₁ * Real.log ((h : ℝ) + 2) / Real.sqrt (L₀ : ℝ) + (2 ^ L₀ : ℝ) / (X : ℝ))) ∧
    (∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop Filter.atTop →
      Filter.Tendsto (fun X : ℕ =>
          (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) / ((primeCount X : ℝ) ^ 2))
        Filter.atTop (nhds 0) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (fun M =>
              ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ)) < ((r2Total M - r2Good f M : ℕ) : ℝ))).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 0)) ∧
      (∀ N : ℕ, r3Total N - r3Good f N ≤
          3 * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ ¬ goodPrime f p), r2Total (N - p)) ∧
      (∀ C_s : ℝ, 0 < C_s →
        (∀ N : ℕ, 3 ≤ N →
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((r2Total (N - p) : ℕ) : ℝ) ^ 2 ≤
            C_s * (primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2) →
        Filter.Tendsto (fun N : ℕ =>
            ((r3Total N - r3Good f N : ℕ) : ℝ) /
              ((primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)))
          Filter.atTop (nhds 0))) := by
  refine ⟨⟨liouville_eq_sum_moebius_sq, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Part 1B: Exact odd-d v_2-split identity for `∑_{n=1}^X λ(n) F(n)`!
    intro X F hX
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        (liouville n : ℝ) * F n =
          ∑ d ∈ (Nat.divisors (oddPart n)).filter (fun d => d ^ 2 ∣ oddPart n),
            (-1 : ℝ) ^ n.factorization 2 * (ArithmeticFunction.moebius (oddPart n / d ^ 2) : ℝ) * F n := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      obtain ⟨hmul, hop_pos, _⟩ := oddPart_spec hn1
      have hliou : liouville n = (-1 : ℤ) ^ n.factorization 2 * liouville (oddPart n) := by
        conv_lhs => rw [← hmul]
        rw [liouville_mul (pow_ne_zero _ (by decide)) (by omega), liouville_prime_pow Nat.prime_two]
      rw [hliou, liouville_eq_sum_moebius_sq (oddPart n) hop_pos]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hpt]
    let LHS_idx := (Finset.Icc 1 X).sigma (fun n => (Nat.divisors (oddPart n)).filter (fun d => d ^ 2 ∣ oddPart n))
    let RHS_idx := (Finset.range (Nat.log 2 X + 1)).sigma fun v =>
      ((Finset.Icc 1 X).filter (fun d => Odd d ∧ 2 ^ v * d ^ 2 ≤ X)).sigma fun d =>
        (Finset.Icc 1 (X / (2 ^ v * d ^ 2))).filter Odd
    have hLHS_eq : ∑ x ∈ Finset.Icc 1 X,
        ∑ d ∈ (Nat.divisors (oddPart x)).filter (fun d => d ^ 2 ∣ oddPart x),
          (-1 : ℝ) ^ x.factorization 2 * (ArithmeticFunction.moebius (oddPart x / d ^ 2) : ℝ) * F x =
        ∑ nd ∈ LHS_idx,
          (-1 : ℝ) ^ nd.1.factorization 2 * (ArithmeticFunction.moebius (oddPart nd.1 / nd.2 ^ 2) : ℝ) * F nd.1 := by
      rw [Finset.sum_sigma]
    have hRHS_eq : ∑ v ∈ Finset.range (Nat.log 2 X + 1), (-1 : ℝ) ^ v *
        ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Odd d ∧ 2 ^ v * d ^ 2 ≤ X),
          ∑ r ∈ (Finset.Icc 1 (X / (2 ^ v * d ^ 2))).filter Odd,
            (ArithmeticFunction.moebius r : ℝ) * F (2 ^ v * d ^ 2 * r) =
        ∑ x ∈ RHS_idx,
          (-1 : ℝ) ^ x.1 * (ArithmeticFunction.moebius x.2.2 : ℝ) * F (2 ^ x.1 * x.2.1 ^ 2 * x.2.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hLHS_eq, hRHS_eq]
    refine Finset.sum_bij (fun (nd : Σ _ : ℕ, ℕ) _ => ⟨nd.1.factorization 2, ⟨nd.2, oddPart nd.1 / nd.2 ^ 2⟩⟩)
      ?_ ?_ ?_ ?_
    · intro nd hnd
      rcases nd with ⟨n, d⟩
      rcases Finset.mem_sigma.mp hnd with ⟨hnIcc, hdF⟩
      dsimp only at hnIcc hdF ⊢
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      rcases Finset.mem_filter.mp hdF with ⟨hd_div, hd_sq⟩
      obtain ⟨hmul, hop_pos, hop_odd⟩ := oddPart_spec hn1
      have hv_le : n.factorization 2 ≤ Nat.log 2 X :=
        Nat.le_log_of_pow_le (by omega) ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)).trans hnX)
      have hd_dvd : d ∣ oddPart n := Nat.dvd_of_mem_divisors hd_div
      have hd_odd : Odd d := by
        have : ¬ (2 ∣ d) := fun h2 => by
          have := h2.trans hd_dvd; omega
        exact Nat.odd_iff.mpr (by omega)
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hop_pos
      have h2vd2_le : 2 ^ n.factorization 2 * d ^ 2 ≤ X := by
        have h1 : d ^ 2 ≤ oddPart n := Nat.le_of_dvd hop_pos hd_sq
        have h2 : 2 ^ n.factorization 2 * d ^ 2 ≤ 2 ^ n.factorization 2 * oddPart n := Nat.mul_le_mul_left _ h1
        omega
      have hd_leX : d ≤ X := (Nat.le_of_dvd hop_pos hd_dvd).trans (by
        have : 1 ≤ 2 ^ n.factorization 2 := Nat.one_le_pow _ _ (by omega); nlinarith)
      let r := oddPart n / d ^ 2
      have hr_mul : d ^ 2 * r = oddPart n := Nat.mul_div_cancel' hd_sq
      have hr_pos : 1 ≤ r := by
        by_contra h0; have hr0 : r = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
        rw [hr0, mul_zero] at hr_mul; omega
      have hr_odd : Odd r := by
        have : ¬ (2 ∣ r) := fun h2 => by
          have : 2 ∣ oddPart n := hr_mul ▸ dvd_mul_of_dvd_right h2 _
          omega
        exact Nat.odd_iff.mpr (by omega)
      have hr_le : r ≤ X / (2 ^ n.factorization 2 * d ^ 2) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have : r * (2 ^ n.factorization 2 * d ^ 2) = 2 ^ n.factorization 2 * (d ^ 2 * r) := by ring
        rw [this, hr_mul, hmul]; exact hnX
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_leX⟩, hd_odd, h2vd2_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_odd⟩⟩⟩
    · intro nd₁ h₁ nd₂ h₂ heq
      rcases nd₁ with ⟨n₁, d₁⟩
      rcases nd₂ with ⟨n₂, d₂⟩
      rcases Finset.mem_sigma.mp h₁ with ⟨hn1Icc, hd1F⟩
      rcases Finset.mem_sigma.mp h₂ with ⟨hn2Icc, hd2F⟩
      dsimp only at hn1Icc hd1F hn2Icc hd2F heq
      have hn1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn1Icc).1
      have hn2 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn2Icc).1
      have hv_eq : n₁.factorization 2 = n₂.factorization 2 := congr_arg Sigma.fst heq
      have htail : (⟨d₁, oddPart n₁ / d₁ ^ 2⟩ : Σ _ : ℕ, ℕ) = ⟨d₂, oddPart n₂ / d₂ ^ 2⟩ := by
        simpa [hv_eq] using (Sigma.ext_iff.mp heq).2
      have hd_eq : d₁ = d₂ := congr_arg Sigma.fst htail
      have hr_eq : oddPart n₁ / d₁ ^ 2 = oddPart n₂ / d₂ ^ 2 := by
        simpa [hd_eq] using (Sigma.ext_iff.mp htail).2
      have hop1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd1F).2
      have hop2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd2F).2
      have hop_eq : oddPart n₁ = oddPart n₂ := by rw [← hop1, ← hop2, hr_eq, hd_eq]
      have hn_eq : n₁ = n₂ := by
        rw [← (oddPart_spec hn1).1, ← (oddPart_spec hn2).1, hv_eq, hop_eq]
      exact Sigma.ext hn_eq (heq_of_eq hd_eq)
    · intro vdr hx
      rcases vdr with ⟨v, ⟨d, r⟩⟩
      rcases Finset.mem_sigma.mp hx with ⟨_, h2⟩
      dsimp only at h2
      rcases Finset.mem_sigma.mp h2 with ⟨hdF, hrF⟩
      dsimp only at hdF hrF
      rcases Finset.mem_filter.mp hdF with ⟨hdIcc, hd_odd, h2vd2_le⟩
      rcases Finset.mem_filter.mp hrF with ⟨hrIcc, hr_odd⟩
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
      have hr_le : r ≤ X / (2 ^ v * d ^ 2) := (Finset.mem_Icc.mp hrIcc).2
      let m := d ^ 2 * r
      let n := 2 ^ v * m
      have hm_odd : Odd m := (hd_odd.pow).mul hr_odd
      have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
      have hn_pos : 1 ≤ n := by have : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by omega); dsimp only [n]; nlinarith
      have hn_le : n ≤ X := by
        have h1 := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ v * d ^ 2)).mp hr_le
        dsimp only [n, m]; linarith
      have hv_eq : n.factorization 2 = v := by
        dsimp only [n]
        rw [Nat.factorization_mul (pow_ne_zero v (by decide)) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 => by obtain ⟨k, hk⟩ := hm_odd; omega), add_zero]
      have hop_eq : oddPart n = m := by
        have hspec := (oddPart_spec hn_pos).1
        rw [hv_eq] at hspec
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) v) hspec
      have hr_div : oddPart n / d ^ 2 = r := by
        rw [hop_eq]; dsimp only [m]; exact Nat.mul_div_cancel_left r (by positivity)
      refine ⟨⟨n, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hop_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self d (by decide)) r,
          by rw [hop_eq]; omega⟩, by rw [hop_eq]; exact dvd_mul_right (d ^ 2) r⟩⟩, ?_⟩
      exact Sigma.ext hv_eq (heq_of_eq (Sigma.ext rfl (heq_of_eq hr_div)))
    · intro ⟨n, d⟩ hnd
      rcases Finset.mem_sigma.mp hnd with ⟨hnIcc, hdF⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have h1 := (oddPart_spec hn1).1
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hdF).2
      have heq : 2 ^ n.factorization 2 * d ^ 2 * (oddPart n / d ^ 2) = n := by
        rw [mul_assoc, h2, h1]
      dsimp only
      rw [heq]
  · -- Part 2A: Exact 2D Selberg identity
    intro p hp1 hp2
    have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have h2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
    field_simp [h1, h2]; ring
  · -- Part 2B: Uniform 2D Selberg lower bound
    intro M D hM
    exact selbergG2D_lower_bound M D hM
  · -- Part 3: Coalescence-to-Chowla reduction on `Collatz.iter`
    obtain ⟨C₁, hC₁_pos, hrate⟩ := theorem_foster_lyapunov_uniform_coalescence_rate
    refine ⟨C₁, hC₁_pos, fun h L₀ X F hh hL₀ hX hFpm hFobs => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hX_pos)]
    have hpt : ∀ n ∈ Finset.Icc 1 X,
        |((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h)) -
          ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))| ≤
          if ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ) then (2 : ℝ) else 0 := by
      intro n _
      by_cases hc : coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ)
      · simp only [hc, not_true_eq_false, ↓reduceIte]
        have hTeq : T_plus^[L₀] ((n + h : ℕ) : ℤ) = T_plus^[L₀] (n : ℤ) := by
          have := hc.2; simp only [add_zero, Nat.cast_add] at this ⊢; exact this.symm
        have hFeq : F (n + h) = F n := hFobs (n + h) n hTeq
        have hFsq : F n * F (n + h) = 1 := by
          rw [hFeq]; rcases hFpm n with h1 | h1 <;> rw [h1] <;> norm_num
        rw [hFsq, mul_one, sub_self, abs_zero]
      · simp only [hc, not_false_eq_true, ↓reduceIte]
        have hμ_le : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k => by
          by_cases hsq : Squarefree k
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
            simp
        have hF_abs : ∀ k : ℕ, |F k| = 1 := fun k => by
          rcases hFpm k with h1 | h1 <;> rw [h1] <;> norm_num
        have h1 : |((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h))| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_mul, hF_abs n, hF_abs (n + h), mul_one, mul_one]
          nlinarith [hμ_le n, hμ_le (n + h), abs_nonneg (ArithmeticFunction.moebius n : ℝ),
            abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
        have h2 : |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hμ_le n, hμ_le (n + h), abs_nonneg (ArithmeticFunction.moebius n : ℝ),
            abs_nonneg (ArithmeticFunction.moebius (n + h) : ℝ)]
        calc |((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h)) -
                ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))|
            ≤ |((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h))| +
              |(ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
    have hsum_le : |∑ n ∈ Finset.Icc 1 X,
          (((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h)) -
            ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)))| ≤
        2 * (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ))).card : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Icc 1 X,
              |((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)) * (F n * F (n + h)) -
                ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X, (if ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ) then (2 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = 2 * (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ))).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcnt := shift_non_coal_count_le 1 coalPred_plus_shift 0 (h : ℤ) L₀ X
    have hrate_h := (hrate L₀ hL₀ (h : ℤ) (by omega)).2.2
    have hlog_eq : Real.log (|((h : ℤ) : ℝ)| + 2) = Real.log ((h : ℝ) + 2) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)]
    rw [hlog_eq] at hrate_h
    have hcb : c_qb 3 1 (h : ℤ) L₀ = c_plus (h : ℤ) L₀ := rfl
    rw [hcb] at hcnt
    have hmul_cnt : (X : ℝ)⁻¹ * (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ))).card : ℝ) ≤
        C₁ * Real.log ((h : ℝ) + 2) / Real.sqrt (L₀ : ℝ) + (2 ^ L₀ : ℝ) / (X : ℝ) := by
      calc _ ≤ (X : ℝ)⁻¹ * ((1 - c_plus (h : ℤ) L₀) * (X : ℝ) + (2 ^ L₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hcnt (inv_nonneg.mpr hX_pos.le)
        _ = (1 - c_plus (h : ℤ) L₀) + (2 ^ L₀ : ℝ) / (X : ℝ) := by
            rw [mul_add, mul_comm (1 - c_plus (h : ℤ) L₀) (X : ℝ), ← mul_assoc, inv_mul_cancel₀ hX_pos.ne', one_mul,
              ← div_eq_inv_mul]
        _ ≤ C₁ * Real.log ((h : ℝ) + 2) / Real.sqrt (L₀ : ℝ) + (2 ^ L₀ : ℝ) / (X : ℝ) :=
            add_le_add hrate_h le_rfl
    calc (X : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 X, _|
        ≤ (X : ℝ)⁻¹ * (2 * (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ))).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hX_pos.le)
      _ = 2 * ((X : ℝ)⁻¹ * (((Finset.Icc 1 X).filter (fun n => ¬ coalPred_qb 3 1 (h : ℤ) L₀ ((n + 0 : ℕ) : ℤ))).card : ℝ)) := by ring
      _ ≤ 2 * (C₁ * Real.log ((h : ℝ) + 2) / Real.sqrt (L₀ : ℝ) + (2 ^ L₀ : ℝ) / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_cnt (by norm_num)
  · -- Part 4: Unconditional Collatz Goldbach & Vinogradov 3-Primes reductions wired to Wave 286!
    intro f hf
    have hW286 := Collatz.Wave286.theorem_tao_full_arbitrarily_slow_conjecture_for_100pct_of_primes_on_frozen_iter f hf
    -- Bad prime fraction `|E_f(X)| / π(X) → 0`!
    let badPrimes (X : ℕ) := (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ¬ goodPrime f p)
    have hbad_lim : Filter.Tendsto (fun X : ℕ => ((badPrimes X).card : ℝ) / (primeCount X : ℝ))
        Filter.atTop (nhds 0) := by
      have hrew : ∀ X : ℕ, 2 ≤ X →
          ((badPrimes X).card : ℝ) / (primeCount X : ℝ) =
            1 - ((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ∃ t : ℕ, (Collatz.iter t p : ℝ) ≤ f p)).card : ℝ) /
              (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ)) := by
        intro X hX
        have hpi_pos : (0 : ℝ) < (primeCount X : ℝ) := by
          have h2 : 2 ∈ (Finset.Icc 1 X).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, Nat.prime_two⟩
          exact_mod_cast Finset.card_pos.mpr ⟨2, h2⟩
        have hsum_card : ((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ∃ t : ℕ, (Collatz.iter t p : ℝ) ≤ f p)).card +
            (badPrimes X).card = primeCount X := by
          rw [← Finset.card_union_of_disjoint]
          · unfold primeCount badPrimes goodPrime
            congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          · rw [Finset.disjoint_left]
            intro p h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
        have hsum_r : ((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ∃ t : ℕ, (Collatz.iter t p : ℝ) ≤ f p)).card : ℝ)) +
            ((badPrimes X).card : ℝ) = (primeCount X : ℝ) := by exact_mod_cast hsum_card
        unfold primeCount at hpi_pos hsum_r ⊢
        field_simp [hpi_pos.ne']; linarith
      have h1sub : Filter.Tendsto (fun X : ℕ =>
          1 - ((((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ∃ t : ℕ, (Collatz.iter t p : ℝ) ≤ f p)).card : ℝ) /
            (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ))) Filter.atTop (nhds 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hW286
      exact h1sub.congr' (Filter.eventually_atTop.mpr ⟨2, fun X hX => (hrew X hX).symm⟩)
    -- Double-counting bound for bad Goldbach representations: `∑_{M=1}^X (r2Total M - r2Good f M) ≤ 2 * |E_f(X)| * π(X)`!
    have hr2_le : ∀ M : ℕ, r2Good f M ≤ r2Total M := fun M =>
      Finset.card_le_card fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpI, h1, h2, h3⟩
        exact Finset.mem_filter.mpr ⟨hpI, h1.1, h2, h3.1⟩
    have hgold_sum : ∀ X : ℕ,
        ∑ M ∈ Finset.Icc 1 X, (r2Total M - r2Good f M) ≤ 2 * (badPrimes X).card * primeCount X := by
      intro X
      -- For each `M ∈ [1, X]`, `r2Total M - r2Good f M = #{p ∈ [1, M] : p, M-p prime, p < M, ¬(good p ∧ good (M-p))}`
      -- `≤ #{p ∈ badPrimes X : p < M ∧ Prime (M-p)} + #{p ≤ M : Prime p ∧ M-p ∈ badPrimes X}`!
      have hperM : ∀ M ∈ Finset.Icc 1 X,
          r2Total M - r2Good f M ≤
            ((badPrimes X).filter (fun p => p < M ∧ Nat.Prime (M - p))).card +
            (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p < M ∧ M - p ∈ badPrimes X)).card := by
        intro M hM
        have hMX : M ≤ X := (Finset.mem_Icc.mp hM).2
        let T := (Finset.Icc 1 M).filter (fun p => Nat.Prime p ∧ p < M ∧ Nat.Prime (M - p))
        let Gset := (Finset.Icc 1 M).filter (fun p => goodPrime f p ∧ p < M ∧ goodPrime f (M - p))
        have hGsub : Gset ⊆ T := fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpI, h1, h2, h3⟩
          exact Finset.mem_filter.mpr ⟨hpI, h1.1, h2, h3.1⟩
        have hsdiff : T.card - Gset.card = (T \ Gset).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hGsub]
        change T.card - Gset.card ≤ _
        rw [hsdiff]
        have hsub : T \ Gset ⊆
            ((badPrimes X).filter (fun p => p < M ∧ Nat.Prime (M - p))) ∪
            (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p < M ∧ M - p ∈ badPrimes X)) := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpT, hpNG⟩
          rcases Finset.mem_filter.mp hpT with ⟨hpIcc, hpPr, hpM, hqPr⟩
          rcases Finset.mem_Icc.mp hpIcc with ⟨hp1, _⟩
          rw [Finset.mem_union]
          by_cases hgp : goodPrime f p
          · right
            have hngq : ¬ goodPrime f (M - p) := fun hgq => hpNG (Finset.mem_filter.mpr ⟨hpIcc, hgp, hpM, hgq⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by omega⟩, hpPr⟩,
              hpM, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hqPr, hngq⟩⟩
          · left
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by omega⟩, hpPr, hgp⟩,
              hpM, hqPr⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : ∑ M ∈ Finset.Icc 1 X, ((badPrimes X).filter (fun p => p < M ∧ Nat.Prime (M - p))).card ≤
          (badPrimes X).card * primeCount X := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ p ∈ badPrimes X, ∑ M ∈ Finset.Icc 1 X, (if p < M ∧ Nat.Prime (M - p) then 1 else 0)
            ≤ ∑ _p ∈ badPrimes X, primeCount X := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [← Finset.card_filter]
              refine Finset.card_le_card_of_injOn (fun M => M - p) ?_ ?_
              · intro M hM
                rcases Finset.mem_filter.mp hM with ⟨hMIcc, hpM, hPr⟩
                rcases Finset.mem_Icc.mp hMIcc with ⟨_, hMX⟩
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hPr⟩)
              · intro M₁ hM₁ M₂ hM₂ heq
                have h1 := (Finset.mem_filter.mp hM₁).2.1
                have h2 := (Finset.mem_filter.mp hM₂).2.1
                dsimp only at heq; omega
          _ = (badPrimes X).card * primeCount X := by simp
      have h2 : ∑ M ∈ Finset.Icc 1 X,
            (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p < M ∧ M - p ∈ badPrimes X)).card ≤
          primeCount X * (badPrimes X).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              ∑ M ∈ Finset.Icc 1 X, (if p < M ∧ M - p ∈ badPrimes X then 1 else 0)
            ≤ ∑ _p ∈ (Finset.Icc 1 X).filter Nat.Prime, (badPrimes X).card := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [← Finset.card_filter]
              refine Finset.card_le_card_of_injOn (fun M => M - p) ?_ ?_
              · intro M hM; exact (Finset.mem_filter.mp hM).2.2
              · intro M₁ hM₁ M₂ hM₂ heq
                have h1 := (Finset.mem_filter.mp hM₁).2.1
                have h2 := (Finset.mem_filter.mp hM₂).2.1
                dsimp only at heq; omega
          _ = primeCount X * (badPrimes X).card := by simp [primeCount]
      calc ∑ M ∈ Finset.Icc 1 X, (r2Total M - r2Good f M)
          ≤ ∑ M ∈ Finset.Icc 1 X,
              (((badPrimes X).filter (fun p => p < M ∧ Nat.Prime (M - p))).card +
               (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p < M ∧ M - p ∈ badPrimes X)).card) :=
            Finset.sum_le_sum hperM
        _ = (∑ M ∈ Finset.Icc 1 X, ((badPrimes X).filter (fun p => p < M ∧ Nat.Prime (M - p))).card) +
            (∑ M ∈ Finset.Icc 1 X, (((Finset.Icc 1 X).filter Nat.Prime).filter (fun p => p < M ∧ M - p ∈ badPrimes X)).card) :=
            Finset.sum_add_distrib
        _ ≤ (badPrimes X).card * primeCount X + primeCount X * (badPrimes X).card := Nat.add_le_add h1 h2
        _ = 2 * (badPrimes X).card * primeCount X := by ring
    have hgold_lim : Filter.Tendsto (fun X : ℕ =>
        (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) / ((primeCount X : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
        (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
        (by simpa only [mul_zero] using hbad_lim.const_mul 2)
      have hpi_pos : (0 : ℝ) < (primeCount X : ℝ) := by
        have h2 : 2 ∈ (Finset.Icc 1 X).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, Nat.prime_two⟩
        exact_mod_cast Finset.card_pos.mpr ⟨2, h2⟩
      have hsum_r : ∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ) ≤
          2 * ((badPrimes X).card : ℝ) * (primeCount X : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hgold_sum X
      calc (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) / ((primeCount X : ℝ) ^ 2)
          ≤ (2 * ((badPrimes X).card : ℝ) * (primeCount X : ℝ)) / ((primeCount X : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hsum_r (sq_nonneg _)
        _ = 2 * (((badPrimes X).card : ℝ) / (primeCount X : ℝ)) := by field_simp [hpi_pos.ne']
    -- Markov inequality for exceptional even/integer Goldbach set!
    have hmarkov : ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (fun M =>
              ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ)) < ((r2Total M - r2Good f M : ℕ) : ℝ))).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 0) := by
      intro ε hε
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
        (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
        (by simpa only [zero_div] using hgold_lim.div_const ε)
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hpi_pos : (0 : ℝ) < (primeCount X : ℝ) := by
        have h2 : 2 ∈ (Finset.Icc 1 X).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hX⟩, Nat.prime_two⟩
        exact_mod_cast Finset.card_pos.mpr ⟨2, h2⟩
      let Eset := (Finset.Icc 1 X).filter (fun M =>
        ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ)) < ((r2Total M - r2Good f M : ℕ) : ℝ))
      have hmk : (Eset.card : ℝ) * (ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ))) ≤
          ∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ) := by
        calc (Eset.card : ℝ) * (ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ)))
            = ∑ _M ∈ Eset, (ε * (((primeCount X : ℝ) ^ 2) / (X : ℝ))) := by simp
          _ ≤ ∑ M ∈ Eset, ((r2Total M - r2Good f M : ℕ) : ℝ) :=
              Finset.sum_le_sum fun M hM => (Finset.mem_filter.mp hM).2.le
          _ ≤ ∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      have hpos : 0 < ε * ((primeCount X : ℝ) ^ 2) := by positivity
      rw [div_le_div_iff₀ hX_pos hε]
      have h1 : (Eset.card : ℝ) * ε * ((primeCount X : ℝ) ^ 2) ≤
          (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) * (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hmk hX_pos.le
        have hrew : (Eset.card : ℝ) * (ε * ((primeCount X : ℝ) ^ 2 / (X : ℝ))) * (X : ℝ) =
            (Eset.card : ℝ) * ε * ((primeCount X : ℝ) ^ 2) := by field_simp [hX_pos.ne']
        linarith
      have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (primeCount X : ℝ))
      have hL : (Eset.card : ℝ) * ε * (primeCount X : ℝ) ^ 2 / (primeCount X : ℝ) ^ 2 = (Eset.card : ℝ) * ε := by
        field_simp [hpi_pos.ne']
      have hR : (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) * (X : ℝ) / (primeCount X : ℝ) ^ 2 =
          (∑ M ∈ Finset.Icc 1 X, ((r2Total M - r2Good f M : ℕ) : ℝ)) / (primeCount X : ℝ) ^ 2 * (X : ℝ) := by ring
      linarith
    -- Vinogradov 3-prime symmetry bound: `r3Total N - r3Good f N ≤ 3 * ∑_{p ∈ badPrimes N} r2Total (N - p)`!
    have hr3_symm : ∀ N : ℕ, r3Total N - r3Good f N ≤
        3 * ∑ p ∈ badPrimes N, r2Total (N - p) := by
      intro N
      let T3 := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 < N ∧ Nat.Prime (N - pq.1 - pq.2))
      let G3 := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun pq => goodPrime f pq.1 ∧ goodPrime f pq.2 ∧ pq.1 + pq.2 < N ∧ goodPrime f (N - pq.1 - pq.2))
      have hG3sub : G3 ⊆ T3 := fun pq hpq => by
        rcases Finset.mem_filter.mp hpq with ⟨hI, h1, h2, h3, h4⟩
        exact Finset.mem_filter.mpr ⟨hI, h1.1, h2.1, h3, h4.1⟩
      change T3.card - G3.card ≤ _
      have hsdiff3 : (T3 \ G3).card = T3.card - G3.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG3sub]
      rw [← hsdiff3]
      let B1 := T3.filter (fun pq => ¬ goodPrime f pq.1)
      let B2 := T3.filter (fun pq => ¬ goodPrime f pq.2)
      let B3 := T3.filter (fun pq => ¬ goodPrime f (N - pq.1 - pq.2))
      have hsub : T3 \ G3 ⊆ B1 ∪ B2 ∪ B3 := by
        intro pq hpq
        rcases Finset.mem_sdiff.mp hpq with ⟨hT, hNG⟩
        rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
        simp only [B1, B2, B3, Finset.mem_union, Finset.mem_filter]
        by_cases hg1 : goodPrime f pq.1
        · by_cases hg2 : goodPrime f pq.2
          · right
            exact ⟨hT, fun hg3 => hNG (Finset.mem_filter.mpr ⟨hIcc, hg1, hg2, hlt, hg3⟩)⟩
          · exact Or.inl (Or.inr ⟨hT, hg2⟩)
        · exact Or.inl (Or.inl ⟨hT, hg1⟩)
      have hB1_le : B1.card ≤ ∑ p ∈ badPrimes N, r2Total (N - p) := by
        have hpart : B1 ⊆ (badPrimes N).biUnion (fun p =>
            ((Finset.Icc 1 (N - p)).filter (fun q => Nat.Prime q ∧ q < N - p ∧ Nat.Prime (N - p - q))).image (fun q => (p, q))) := by
          intro ⟨p, q⟩ hpq
          rcases Finset.mem_filter.mp hpq with ⟨hT, hng1⟩
          rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
          rcases Finset.mem_product.mp hIcc with ⟨hpIcc, hqIcc⟩
          refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpIcc, h1, hng1⟩,
            Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hqIcc).1, by omega⟩,
              h2, by omega, h3⟩, rfl⟩⟩
        calc B1.card
            ≤ ∑ p ∈ badPrimes N,
                (((Finset.Icc 1 (N - p)).filter (fun q => Nat.Prime q ∧ q < N - p ∧ Nat.Prime (N - p - q))).image (fun q => (p, q))).card :=
              (Finset.card_le_card hpart).trans Finset.card_biUnion_le
          _ ≤ ∑ p ∈ badPrimes N, r2Total (N - p) :=
              Finset.sum_le_sum fun p _ => Finset.card_image_le
      have hB2_eq : B2.card = B1.card := by
        refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
        · intro ⟨p, q⟩ h
          rcases Finset.mem_filter.mp h with ⟨hT, hng⟩
          rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
          rcases Finset.mem_product.mp hIcc with ⟨hp, hq⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩,
            h2, h1, by omega, by rwa [show N - q - p = N - p - q by omega]⟩, hng⟩
        · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨p, q⟩ h
          rcases Finset.mem_filter.mp h with ⟨hT, hng⟩
          rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
          rcases Finset.mem_product.mp hIcc with ⟨hp, hq⟩
          exact ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩,
            h2, h1, by omega, by rwa [show N - q - p = N - p - q by omega]⟩, hng⟩, rfl⟩
      have hB3_eq : B3.card = B1.card := by
        refine Finset.card_bij (fun pq _ => (N - pq.1 - pq.2, pq.2)) ?_ ?_ ?_
        · intro ⟨p, q⟩ h
          rcases Finset.mem_filter.mp h with ⟨hT, hng⟩
          rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
          rcases Finset.mem_product.mp hIcc with ⟨hp, hq⟩
          have hp1 := (Finset.mem_Icc.mp hp).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq⟩,
            h3, h2, by omega, by rwa [show N - (N - p - q) - q = p by omega]⟩, hng⟩
        · intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ h
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1 with ⟨_, _, _, hlt1, _⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1 with ⟨_, _, _, hlt2, _⟩
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨hsub, hq⟩
          exact Prod.ext (by omega) hq
        · intro ⟨p, q⟩ h
          rcases Finset.mem_filter.mp h with ⟨hT, hng⟩
          rcases Finset.mem_filter.mp hT with ⟨hIcc, h1, h2, hlt, h3⟩
          rcases Finset.mem_product.mp hIcc with ⟨hp, hq⟩
          have hp1 := (Finset.mem_Icc.mp hp).1
          refine ⟨(N - p - q, q), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq⟩,
            h3, h2, by omega, by rwa [show N - (N - p - q) - q = p by omega]⟩,
            by rwa [show N - (N - p - q) - q = p by omega]⟩, ?_⟩
          exact Prod.ext (by omega) rfl
      have hu : (T3 \ G3).card ≤ B1.card + B2.card + B3.card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    -- Cauchy-Schwarz Vinogradov 3-Primes convergence!
    refine ⟨hgold_lim, hmarkov, hr3_symm, ?_⟩
    intro C_s hCs hL2
    have hsqrt_lim : Filter.Tendsto (fun N : ℕ =>
        3 * Real.sqrt C_s * Real.sqrt (((badPrimes N).card : ℝ) / (primeCount N : ℝ)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun N : ℕ => Real.sqrt (((badPrimes N).card : ℝ) / (primeCount N : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hbad_lim
      simpa only [mul_zero] using h0.const_mul (3 * Real.sqrt C_s)
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨3, fun _ _ => by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨3, fun N hN => ?_⟩) hsqrt_lim
    have hpi_pos : (0 : ℝ) < (primeCount N : ℝ) := by
      have h2 : 2 ∈ (Finset.Icc 1 N).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
      exact_mod_cast Finset.card_pos.mpr ⟨2, h2⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hden_pos : 0 < (primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by positivity
    have hcs : (∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ)) ^ 2 ≤
        ((badPrimes N).card : ℝ) * ∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (badPrimes N) (fun _ => (1 : ℝ)) (fun p => ((r2Total (N - p) : ℕ) : ℝ))
    have hsub_sq : ∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((r2Total (N - p) : ℕ) : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hI, h1, _⟩
        exact Finset.mem_filter.mpr ⟨hI, h1⟩) (fun _ _ _ => sq_nonneg _)
    have hsq_le : (∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ)) ^ 2 ≤
        ((badPrimes N).card : ℝ) * (C_s * (primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsub_sq.trans (hL2 N hN)) (Nat.cast_nonneg _))
    have hsqrt_le : ∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ) ≤
        Real.sqrt C_s * Real.sqrt (((badPrimes N).card : ℝ) / (primeCount N : ℝ)) *
          ((primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := by
      have h1 := Real.le_sqrt_of_sq_le hsq_le
      refine h1.trans (le_of_eq ?_)
      have hrew : ((badPrimes N).card : ℝ) * (C_s * (primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ 2) =
          (C_s * (((badPrimes N).card : ℝ) / (primeCount N : ℝ))) *
            ((primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) ^ 2 := by
        field_simp [hpi_pos.ne']
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul hCs.le, Real.sqrt_sq hden_pos.le]
    have h3r : ((r3Total N - r3Good f N : ℕ) : ℝ) ≤
        3 * ∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ) := by
      have := hr3_symm N
      rw [← Nat.cast_sum]
      exact_mod_cast this
    rw [div_le_iff₀ hden_pos]
    calc ((r3Total N - r3Good f N : ℕ) : ℝ)
        ≤ 3 * ∑ p ∈ badPrimes N, ((r2Total (N - p) : ℕ) : ℝ) := h3r
      _ ≤ 3 * (Real.sqrt C_s * Real.sqrt (((badPrimes N).card : ℝ) / (primeCount N : ℝ)) *
            ((primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = 3 * Real.sqrt C_s * Real.sqrt (((badPrimes N).card : ℝ) / (primeCount N : ℝ)) *
            ((primeCount N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := by ring

end Pillar2ThicknessMobiusAndPrimes

/-! ============================================================================================
## PILLAR 3 — COMPLETE `L^p(ℤ₃ˣ)` INTEGRABILITY THRESHOLD, SHARP `p → 2⁻` POLE,
## & TRANSFER-OPERATOR ESSENTIAL NORM / SUPERHARMONIC RIGIDITY
============================================================================================ -/

section Pillar3SyracuseLpAndRigidity

open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave252.UniversalBiasedFourierAndReloadBarrier
open Collatz.Wave253.NonL2BoundaryAndBoundedWraparoundDecay
open Collatz.Wave256.DivergentCantorConcentrationAndTSFCConcavity
open Collatz.Wave259.UnconditionalLinearL2AndSubPowerNatDensity

/-- Contraction multiplier `θ(p) = 3^(p - 1) / (2^p - 1)` (`< 1` on `(1, 2)`, `= 1` at `p = 2`). -/
noncomputable def thetaRate (p : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)

/-- `k`-step subadditive cross-term blow-up rate `γ(p) = 3^(p - 2) / (2^(p - 1) - 1)` (`> 1` on `(1, 2)`). -/
noncomputable def gammaRate (p : ℝ) : ℝ :=
  (3 : ℝ) ^ (p - 2) / ((2 : ℝ) ^ (p - 1) - 1)

/-- Normalized `L^p(ℤ₃ˣ)` `p`-th power `‖ρ̃_q‖_{L^p(ℤ₃ˣ)}^p = (2 / 3)^(p - 1) * ‖ρ_q‖_{L^p(ℤ₃)}^p`. -/
noncomputable def syrLpUnitPow (q : ℕ) (p : ℝ) : ℝ :=
  (2 / 3 : ℝ) ^ (p - 1) * syrLpPow 3 q p

/-- Limiting `L^p(ℤ₃)` `p`-th power `‖ρ_∞‖_p^p = sup_q ‖ρ_q‖_p^p` (monotone limit on `[1, 2)`). -/
noncomputable def syrLpLimitPow (p : ℝ) : ℝ :=
  ⨆ q : ℕ, syrLpPow 3 q p

/-- Limiting `L^p(ℤ₃ˣ)` `p`-th power `‖ρ̃_∞‖_{L^p(ℤ₃ˣ)}^p = (2 / 3)^(p - 1) * ‖ρ_∞‖_p^p`. -/
noncomputable def syrLpUnitLimitPow (p : ℝ) : ℝ :=
  (2 / 3 : ℝ) ^ (p - 1) * syrLpLimitPow p

/-- Discrete Syracuse transfer operator `ℒ` on level-`m` cylinders `ZMod (3 ^ m) → ℝ`. -/
noncomputable def syrTransferOp (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) : ℝ :=
  (3 : ℝ) * ∑' a : ℕ, (1 / 2 : ℝ) ^ (a + 1) *
    ∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0

/-- Weighted Syracuse transfer operator `ℒ_β` on level-`m` cylinders `ZMod (3 ^ m) → ℝ`. -/
noncomputable def syrWeightedOp (β : ℝ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) : ℝ :=
  ∑' a : ℕ, ((3 : ℝ) * (1 / 2 : ℝ) ^ (a + 1)) ^ β *
    ∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0

/-- Haar-normalized `L^p` norm `p`-th power of `f : ZMod (3 ^ m) → ℝ`. -/
noncomputable def cylLpPow (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (p : ℝ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), |f z| ^ p

/-- Explicit `φ₂`-chain spike function supported on `z_j = (4^(j + 1) - 1) / 3` (`0 ≤ j < K`)
at cylinder level `m`, with exact `L¹` norm `1`. -/
noncomputable def phi2ChainSpike (m K : ℕ) (z : ZMod (3 ^ m)) : ℝ :=
  if ∃ j < K, (((4 ^ (j + 1) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = z then
    (3 : ℝ) ^ m / (K : ℝ)
  else 0

private lemma odd_three_pow (m : ℕ) : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩

private lemma invTwo_eq_two_inv (m : ℕ) :
    invTwo (3 ^ m) = (2 : ZMod (3 ^ m))⁻¹ := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hcop : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right m (by decide)
  have h1 : (2 : ZMod (3 ^ m)) * invTwo (3 ^ m) = 1 := two_mul_invTwo (odd_three_pow m)
  have h2 : (2 : ZMod (3 ^ m))⁻¹ * 2 = 1 :=
    ZMod.inv_mul_of_unit 2 ((ZMod.isUnit_iff_coprime 2 (3 ^ m)).mpr hcop)
  calc invTwo (3 ^ m)
      = ((2 : ZMod (3 ^ m))⁻¹ * 2) * invTwo (3 ^ m) := by rw [h2, one_mul]
    _ = (2 : ZMod (3 ^ m))⁻¹ * ((2 : ZMod (3 ^ m)) * invTwo (3 ^ m)) := by ring
    _ = (2 : ZMod (3 ^ m))⁻¹ := by rw [h1, mul_one]

/-- Exact word-by-word match between `Wave285.syrRho 3 m` and `3^m * Wave259.syrDistBiased 3 (1/2) m`! -/
private lemma syrRho_eq_three_pow_mul_syrDistBiased (m : ℕ) (z : ZMod (3 ^ m)) :
    syrRho 3 m z = (3 : ℝ) ^ m * syrDistBiased 3 (1 / 2) m z := by
  unfold syrRho syrDistBiased
  congr 1
  let e : (Fin m → ℕ) ≃ (Fin m → ℕ+) :=
    { toFun := fun a i => ⟨a i + 1, Nat.succ_pos _⟩
      invFun := fun u i => (u i : ℕ) - 1
      left_inv := fun a => funext fun i => by simp
      right_inv := fun u => funext fun i => Subtype.ext (Nat.sub_add_cancel (u i).pos) }
  rw [← e.tsum_eq]
  refine tsum_congr fun a => ?_
  have hS : wordTotalSum (e a) = syrTotalSum a := rfl
  have hpref : ∀ j : Fin m, wordPrefixSum (e a) (j.val + 1) = syrPartSum a j := fun j => by
    unfold wordPrefixSum syrPartSum
    rw [← Finset.sum_filter]
    congr 1
  have hres : wordResidue 3 (3 ^ m) (e a) = syrBeta 3 m a := by
    unfold wordResidue wordNum syrBeta
    rw [invTwo_eq_two_inv m, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc]
    congr 1
    have hle : syrPartSum a j ≤ syrTotalSum a := by
      rw [← hS, ← hpref j]; exact wordPrefixSum_le_total (e a) (j.val + 1)
    rw [hS, hpref j]
    have hsplit : syrTotalSum a = (syrTotalSum a - syrPartSum a j) + syrPartSum a j := (Nat.sub_add_cancel hle).symm
    conv_lhs => rhs; rw [hsplit, pow_add]
    rw [← mul_assoc, ← mul_pow]
    have h2inv : (2 : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m))⁻¹ = 1 := by
      rw [← invTwo_eq_two_inv m]; exact two_mul_invTwo (odd_three_pow m)
    rw [h2inv, one_pow, one_mul]
  have hw : wBiased (1 / 2) (e a) = syrWordWeight a := by
    unfold wBiased syrWordWeight
    rw [Finset.prod_pow_eq_pow_sum, hS]
    have hge : m ≤ syrTotalSum a := by
      rw [← hS]; exact wordTotalSum_ge_len (e a)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, Nat.add_sub_cancel' hge]; rfl
  rw [hres, hw]

private lemma syrRho_nonneg (m : ℕ) (z : ZMod (3 ^ m)) : 0 ≤ syrRho 3 m z := by
  rw [syrRho_eq_three_pow_mul_syrDistBiased]
  exact mul_nonneg (by positivity) (syrDistBiased_nonneg 3 (by norm_num) (by norm_num) m z)

private lemma syrLpPow_eq_univ_three (m : ℕ) (p : ℝ) :
    syrLpPow 3 m p = ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), (syrRho 3 m z) ^ p := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  unfold syrLpPow
  congr 1
  refine Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod (3 ^ m))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp hr₁
    have h2 := Finset.mem_range.mp hr₂
    have hv := congr_arg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

private lemma syrLpPow_two_eq_syrL2Sq (m : ℕ) :
    syrLpPow 3 m 2 = syrL2Sq 3 (1 / 2) m := by
  rw [syrLpPow_eq_univ_three]
  unfold syrL2Sq
  simp_rw [syrRho_eq_three_pow_mul_syrDistBiased, Real.rpow_two, mul_pow, ← Finset.mul_sum]
  have h3pos : (3 : ℝ) ^ m ≠ 0 := by positivity
  push_cast
  field_simp [h3pos]

private lemma syrLpPow_one_eq_one (m : ℕ) :
    syrLpPow 3 m 1 = 1 := by
  rw [syrLpPow_eq_univ_three]
  simp_rw [Real.rpow_one, syrRho_eq_three_pow_mul_syrDistBiased, ← Finset.mul_sum]
  rw [sum_syrDistBiased_eq_one 3 (by norm_num) (by norm_num) m, mul_one, inv_mul_cancel₀ (by positivity)]

private lemma syrLpPow_nonneg (m : ℕ) (p : ℝ) : 0 ≤ syrLpPow 3 m p := by
  rw [syrLpPow_eq_univ_three]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (syrRho_nonneg m z) p)

/-- Martingale monotonicity: `q ↦ syrLpPow 3 q p` is nondecreasing for every `p ≥ 1`! -/
private lemma syrLpPow_mono_step (m : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    syrLpPow 3 m p ≤ syrLpPow 3 (m + 1) p := by
  rw [syrLpPow_eq_univ_three m p, syrLpPow_eq_univ_three (m + 1) p]
  let π : ZMod (3 ^ (m + 1)) →+* ZMod (3 ^ m) := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m))
  have hfib_card : ∀ y : ZMod (3 ^ m), ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => π x = y)).card = 3 := by
    intro y
    have hbij : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => π x = y)).card = (Finset.range 3).card := by
      refine Finset.card_bij (fun x _ => x.val / 3 ^ m) ?_ ?_ ?_
      · intro x _
        have hlt : x.val < 3 ^ m * 3 := by simpa only [pow_succ] using ZMod.val_lt x
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))
      · intro x₁ hx₁ x₂ hx₂ heq
        have hy₁ : π x₁ = y := (Finset.mem_filter.mp hx₁).2
        have hy₂ : π x₂ = y := (Finset.mem_filter.mp hx₂).2
        have hmod : x₁.val % 3 ^ m = x₂.val % 3 ^ m := by
          have h1 : (π x₁).val = x₁.val % 3 ^ m := by
            have := ZMod.val_natCast (n := 3 ^ m) x₁.val
            rw [← this]; congr 1; exact ((map_natCast π x₁.val).symm.trans (by rw [ZMod.natCast_zmod_val])).symm
          have h2 : (π x₂).val = x₂.val % 3 ^ m := by
            have := ZMod.val_natCast (n := 3 ^ m) x₂.val
            rw [← this]; congr 1; exact ((map_natCast π x₂.val).symm.trans (by rw [ZMod.natCast_zmod_val])).symm
          rw [← h1, ← h2, hy₁, hy₂]
        apply ZMod.val_injective
        have e1 := Nat.div_add_mod x₁.val (3 ^ m)
        have e2 := Nat.div_add_mod x₂.val (3 ^ m)
        rw [← e1, ← e2, heq, hmod]
      · intro j hj
        have hj3 := Finset.mem_range.mp hj
        let x : ZMod (3 ^ (m + 1)) := ((j * 3 ^ m + y.val : ℕ) : ZMod (3 ^ (m + 1)))
        have hx_lt : j * 3 ^ m + y.val < 3 ^ (m + 1) := by
          have := ZMod.val_lt y; rw [pow_succ]; nlinarith
        have hx_val : x.val = j * 3 ^ m + y.val := by
          dsimp only [x]; rw [ZMod.val_natCast_of_lt hx_lt]
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [x, π]
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        · rw [hx_val, mul_comm, Nat.mul_add_div (pow_pos (by omega) m), Nat.div_eq_of_lt (ZMod.val_lt y), add_zero]
    rwa [Finset.card_range] at hbij
  have hfib_sum : ∀ y : ZMod (3 ^ m),
      syrRho 3 m y = (1 / 3 : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => π x = y), syrRho 3 (m + 1) x := by
    intro y
    simp_rw [syrRho_eq_three_pow_mul_syrDistBiased]
    rw [← Finset.mul_sum]
    have hsf := sum_fiber_syrDistBiased (q := 3) (ρ := 1 / 2) (by decide : Odd 3) (by norm_num) (by norm_num) (Nat.le_succ m) y
    rw [← Finset.sum_filter] at hsf
    change (3 : ℝ) ^ m * syrDistBiased 3 (1 / 2) m y =
      1 / 3 * ((3 : ℝ) ^ (m + 1) * ∑ x ∈ Finset.univ.filter (fun x => projHom 3 (Nat.le_succ m) x = y), syrDistBiased 3 (1 / 2) (m + 1) x)
    rw [hsf, pow_succ]
    ring
  have hjensen : ∀ y : ZMod (3 ^ m),
      (syrRho 3 m y) ^ p ≤
        (1 / 3 : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => π x = y), (syrRho 3 (m + 1) x) ^ p := by
    intro y
    rw [hfib_sum y]
    let S := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun x => π x = y)
    have hcard : (S.card : ℝ) = 3 := by exact_mod_cast hfib_card y
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) := convexOn_rpow hp
    have hsum_w : ∑ _x ∈ S, (1 / 3 : ℝ) = 1 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
    have hle := hconv.map_sum_le (t := S) (w := fun _ => (1 / 3 : ℝ)) (p := fun x => syrRho 3 (m + 1) x)
      (fun _ _ => by norm_num) hsum_w (fun x _ => Set.mem_Ici.mpr (syrRho_nonneg (m + 1) x))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hle
    exact hle
  have hpart : ∑ y : ZMod (3 ^ m),
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => π x = y), (syrRho 3 (m + 1) x) ^ p =
      ∑ x : ZMod (3 ^ (m + 1)), (syrRho 3 (m + 1) x) ^ p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _)]
  calc ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m), (syrRho 3 m y) ^ p
      ≤ ((3 : ℝ) ^ m)⁻¹ * ∑ y : ZMod (3 ^ m),
          ((1 / 3 : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => π x = y), (syrRho 3 (m + 1) x) ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hjensen y) (by positivity)
    _ = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ x : ZMod (3 ^ (m + 1)), (syrRho 3 (m + 1) x) ^ p := by
        have h3 : ((3 : ℝ) ^ m)⁻¹ * (1 / 3 : ℝ) = ((3 : ℝ) ^ (m + 1))⁻¹ := by rw [pow_succ, mul_inv]; ring
        rw [← Finset.mul_sum, hpart, ← mul_assoc, h3]

private lemma syrLpPow_mono {p : ℝ} (hp : 1 ≤ p) : Monotone (fun q => syrLpPow 3 q p) :=
  monotone_nat_of_le_succ fun m => syrLpPow_mono_step m hp

/-- Exact preimage map `syrPre3 m x = (2 * x.val - 1) / 3 : ZMod (3^m)` for `x ≡ 2 (mod 3)`. -/
def syrPre3 (m : ℕ) (x : ZMod (3 ^ (m + 1))) : ZMod (3 ^ m) :=
  (((2 * x.val - 1) / 3 : ℕ) : ZMod (3 ^ m))

private lemma syrStepMap_one_iff (m : ℕ) (z : ZMod (3 ^ m)) (x : ZMod (3 ^ (m + 1))) :
    syrStepMap 3 m ⟨1, by decide⟩ z = x ↔ x.val % 3 = 2 ∧ syrPre3 m x = z := by
  have : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
  have hstep : syrStepMap 3 m ⟨1, by decide⟩ z = x ↔ (1 : ZMod (3 ^ (m + 1))) + 3 * (z.val : ZMod (3 ^ (m + 1))) = 2 * x := by
    unfold syrStepMap
    simp only [PNat.mk_coe, pow_one, Nat.cast_ofNat]
    constructor
    · intro h
      rw [← h, ← mul_assoc, two_mul_invTwo (odd_three_pow (m + 1)), one_mul]
    · intro h
      rw [h, ← mul_assoc, invTwo_mul_two (odd_three_pow (m + 1)), one_mul]
  rw [hstep]
  have h13_lt : 1 + 3 * z.val < 3 ^ (m + 1) := by have := ZMod.val_lt z; rw [pow_succ']; omega
  constructor
  · intro h
    have hval : (2 * x).val = 1 + 3 * z.val := by
      rw [← h]
      have hcast : (1 : ZMod (3 ^ (m + 1))) + 3 * (z.val : ZMod (3 ^ (m + 1))) =
          ((1 + 3 * z.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt h13_lt]
    have h2x_val : (2 * x).val = (2 * x.val) % 3 ^ (m + 1) := by
      have hcast : (2 : ZMod (3 ^ (m + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
    have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
    have hmod3 : (2 * x.val) % 3 = 1 := by
      have := Nat.mod_mod_of_dvd (2 * x.val) h3dvd
      rw [← h2x_val, hval] at this; omega
    have hx_mod3 : x.val % 3 = 2 := by omega
    refine ⟨hx_mod3, ?_⟩
    -- Either `2 * x.val < 3^(m+1)` (so `2 * x.val = 1 + 3 * z.val`) or `2 * x.val = 3^(m+1) + 1 + 3 * z.val`!
    have hx_lt : x.val < 3 ^ (m + 1) := ZMod.val_lt x
    unfold syrPre3
    by_cases hlt : 2 * x.val < 3 ^ (m + 1)
    · rw [Nat.mod_eq_of_lt hlt] at h2x_val
      have heq : (2 * x.val - 1) / 3 = z.val := by omega
      rw [heq, ZMod.natCast_zmod_val]
    · have hmod_sub : (2 * x.val) % 3 ^ (m + 1) = 2 * x.val - 3 ^ (m + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod_sub] at h2x_val
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have hdiv_eq : (2 * x.val - 1) / 3 = 3 ^ m + z.val := by omega
      rw [hdiv_eq, Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  · rintro ⟨hx_mod3, hz_eq⟩
    have hx_lt : x.val < 3 ^ (m + 1) := ZMod.val_lt x
    have hx_ge2 : 2 ≤ x.val := by omega
    have h2x_eq : 1 + 3 * ((2 * x.val - 1) / 3) = 2 * x.val := by omega
    have hcast : ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) = 2 * x := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast, ← h2x_eq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    have hmod_z : ((2 * x.val - 1) / 3) % 3 ^ m = z.val := by
      have := congr_arg ZMod.val hz_eq
      unfold syrPre3 at this
      rwa [ZMod.val_natCast] at this
    have h3mul : (3 : ZMod (3 ^ (m + 1))) * (((2 * x.val - 1) / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
        (3 : ZMod (3 ^ (m + 1))) * (z.val : ZMod (3 ^ (m + 1))) := by
      have hdiv := Nat.div_add_mod ((2 * x.val - 1) / 3) (3 ^ m)
      rw [hmod_z] at hdiv
      conv_lhs => rw [← hdiv, Nat.cast_add, Nat.cast_mul]
      have h3m : (3 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        have h1 : (3 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
            ((3 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [h1, ← pow_succ', ZMod.natCast_self]
      rw [mul_add, ← mul_assoc, h3m, zero_mul, zero_add]
    exact h3mul.symm

/-- Exact 1-step cyclic equation for `syrRho 3 (m + 1)` on `ZMod (3 ^ (m + 1))`! -/
private lemma syrRho_cyclic_eq (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    syrRho 3 (m + 1) x =
      (1 / 2 : ℝ) * syrRho 3 (m + 1) (2 * x) +
        if x.val % 3 = 2 then (3 / 2 : ℝ) * syrRho 3 m (syrPre3 m x) else 0 := by
  have hstep_shift : ∀ a : ℕ, stepPushBiased 3 (1 / 2) m (a + 1) x = stepPushBiased 3 (1 / 2) m a (2 * x) := by
    intro a
    unfold stepPushBiased
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : syrStepMap 3 m ⟨a + 1 + 1, Nat.succ_pos _⟩ z = x ↔
        syrStepMap 3 m ⟨a + 1, Nat.succ_pos _⟩ z = 2 * x := by
      unfold syrStepMap
      simp only [PNat.mk_coe, pow_succ']
      constructor
      · intro h
        rw [← h, ← mul_assoc, ← mul_assoc, two_mul_invTwo (odd_three_pow (m + 1)), one_mul]
      · intro h
        rw [mul_assoc, h, ← mul_assoc, invTwo_mul_two (odd_three_pow (m + 1)), one_mul]
    by_cases h : syrStepMap 3 m ⟨a + 1, Nat.succ_pos _⟩ z = 2 * x
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  have hstep0 : stepPushBiased 3 (1 / 2) m 0 x =
      if x.val % 3 = 2 then syrDistBiased 3 (1 / 2) m (syrPre3 m x) else 0 := by
    unfold stepPushBiased
    by_cases hx2 : x.val % 3 = 2
    · rw [ite_eq_left hx2]
      rw [Finset.sum_eq_single (syrPre3 m x)]
      · rw [ite_eq_left ((syrStepMap_one_iff m (syrPre3 m x) x).mpr ⟨hx2, rfl⟩)]
      · intro z _ hne
        rw [ite_eq_right (fun h => hne ((syrStepMap_one_iff m z x).mp h).2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hx2]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [ite_eq_right (fun h => hx2 ((syrStepMap_one_iff m z x).mp h).1)]
  have hs_sum : Summable (fun a : ℕ => geomBiased (1 / 2) a * stepPushBiased 3 (1 / 2) m a x) := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (geomBiased_nonneg (by norm_num) (by norm_num) a)
        (stepPushBiased_nonneg 3 (by norm_num) (by norm_num) m a x))
      (fun a => mul_le_of_le_one_right (geomBiased_nonneg (by norm_num) (by norm_num) a)
        (stepPushBiased_le_one 3 (by norm_num) (by norm_num) m a x)) ?_
    have hrew : (fun a : ℕ => geomBiased (1 / 2) a) = fun a => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ a := by
      ext a; unfold geomBiased; norm_num
    change Summable (fun a : ℕ => geomBiased (1 / 2) a)
    rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hdist : syrDistBiased 3 (1 / 2) (m + 1) x =
      (1 / 2 : ℝ) * syrDistBiased 3 (1 / 2) (m + 1) (2 * x) +
        (1 / 2 : ℝ) * (if x.val % 3 = 2 then syrDistBiased 3 (1 / 2) m (syrPre3 m x) else 0) := by
    rw [syrDistBiased_succ_eq_tsum (by decide : Odd 3) (by norm_num) (by norm_num) m x,
      hs_sum.tsum_eq_zero_add, hstep0, add_comm]
    have hg0 : geomBiased (1 / 2) 0 = 1 / 2 := by unfold geomBiased; norm_num
    have hg_succ : ∀ a : ℕ, geomBiased (1 / 2) (a + 1) = (1 / 2 : ℝ) * geomBiased (1 / 2) a := fun a => by
      unfold geomBiased; rw [pow_succ']; ring
    simp_rw [hg0, hg_succ, mul_assoc, hstep_shift, tsum_mul_left]
    rw [← syrDistBiased_succ_eq_tsum (by decide : Odd 3) (by norm_num) (by norm_num) m (2 * x)]
  rw [syrRho_eq_three_pow_mul_syrDistBiased, hdist, mul_add]
  congr 1
  · rw [syrRho_eq_three_pow_mul_syrDistBiased]; ring
  · split_ifs
    · rw [syrRho_eq_three_pow_mul_syrDistBiased, pow_succ]; ring
    · ring

private lemma zmod_mul2_mod3 (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    (2 * x).val % 3 = (2 * x.val) % 3 := by
  have hcast : (2 : ZMod (3 ^ (m + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private lemma syrRho_mod3_zero (m : ℕ) (x : ZMod (3 ^ (m + 1))) (hx : x.val % 3 = 0) :
    syrRho 3 (m + 1) x = 0 := by
  -- Iterating `syrRho x = (1/2) syrRho (2x)` around the finite cycle of `2^k * x` gives `syrRho x ≤ (1/2)^k * max` → `0`!
  have hstep : ∀ y : ZMod (3 ^ (m + 1)), y.val % 3 = 0 →
      syrRho 3 (m + 1) y = (1 / 2 : ℝ) * syrRho 3 (m + 1) (2 * y) := by
    intro y hy
    have h := syrRho_cyclic_eq m y
    rw [ite_eq_right (by omega : ¬ y.val % 3 = 2), add_zero] at h
    exact h
  have hiter : ∀ k : ℕ, syrRho 3 (m + 1) x = (1 / 2 : ℝ) ^ k * syrRho 3 (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ k * x) ∧
      ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 0 := by
    intro k
    induction k with
    | zero => simp [hx]
    | succ k ih =>
      have h1 := hstep ((2 : ZMod (3 ^ (m + 1))) ^ k * x) ih.2
      have h2 : (2 * ((2 : ZMod (3 ^ (m + 1))) ^ k * x)).val % 3 = 0 := by
        rw [zmod_mul2_mod3]; omega
      rw [← mul_assoc, ← pow_succ'] at h1 h2
      refine ⟨?_, h2⟩
      have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
      rw [ih.1, h1, ← mul_assoc, hpow]
  -- Take `k = Nat.totient (3 ^ (m + 1)) ≥ 1` so `2^k = 1` in `ZMod (3^(m+1))`!
  let k := Nat.totient (3 ^ (m + 1))
  have hk1 : 1 ≤ k := by
    dsimp only [k]; rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
    simp only [Nat.add_sub_cancel]
    have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega); omega
  have h2k : (2 : ZMod (3 ^ (m + 1))) ^ k = 1 := by
    have hcop : Nat.Coprime 2 (3 ^ (m + 1)) := Nat.Coprime.pow_right (m + 1) (by decide)
    have hmod := Nat.ModEq.pow_totient hcop
    have : ((2 ^ k : ℕ) : ZMod (3 ^ (m + 1))) = ((1 : ℕ) : ZMod (3 ^ (m + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using this
  have heq := (hiter k).1
  rw [h2k, one_mul] at heq
  have hlt : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  nlinarith [syrRho_nonneg (m + 1) x]

/-- Residue-class `2 (mod 3)` `L^p` energy `B_m(p) = 3^(-m) ∑_{z ≡ 2 mod 3} ρ_m(z)^p`. -/
noncomputable def syrB (m : ℕ) (p : ℝ) : ℝ :=
  ((3 : ℝ) ^ m)⁻¹ * ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun z => z.val % 3 = 2),
    (syrRho 3 m z) ^ p

private lemma syrLpPow_eq_one_add_rpow_mul_syrB (m : ℕ) {p : ℝ} (hp : 0 < p) :
    syrLpPow 3 (m + 1) p = (1 + (2 : ℝ) ^ (-p)) * syrB (m + 1) p := by
  rw [syrLpPow_eq_univ_three]
  let S0 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 0)
  let S1 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 1)
  let S2 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2)
  have hpart : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))) = S0 ∪ S1 ∪ S2 := by
    ext z; simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; omega
  have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
  have hS0 : ∑ z ∈ S0, (syrRho 3 (m + 1) z) ^ p = 0 :=
    Finset.sum_eq_zero fun z hz => by
      rw [syrRho_mod3_zero m z (Finset.mem_filter.mp hz).2, Real.zero_rpow hp.ne']
  have hS1 : ∑ z ∈ S1, (syrRho 3 (m + 1) z) ^ p = (2 : ℝ) ^ (-p) * ∑ z ∈ S2, (syrRho 3 (m + 1) z) ^ p := by
    have hpt : ∀ z ∈ S1, (syrRho 3 (m + 1) z) ^ p = (2 : ℝ) ^ (-p) * (syrRho 3 (m + 1) (2 * z)) ^ p := by
      intro z hz
      have hz1 := (Finset.mem_filter.mp hz).2
      have hcyc := syrRho_cyclic_eq m z
      rw [ite_eq_right (by omega : ¬ z.val % 3 = 2), add_zero] at hcyc
      rw [hcyc, Real.mul_rpow (by norm_num) (syrRho_nonneg (m + 1) (2 * z)),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun z _ => (2 : ZMod (3 ^ (m + 1))) * z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      have hz1 := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [zmod_mul2_mod3]; omega⟩
    · intro z₁ _ z₂ _ heq
      have h := congr_arg (fun w => invTwo (3 ^ (m + 1)) * w) heq
      rwa [← mul_assoc, ← mul_assoc, invTwo_mul_two (odd_three_pow (m + 1)), one_mul, one_mul] at h
    · intro w hw
      have hw2 := (Finset.mem_filter.mp hw).2
      let z := invTwo (3 ^ (m + 1)) * w
      have h2z : 2 * z = w := by dsimp only [z]; rw [← mul_assoc, two_mul_invTwo (odd_three_pow (m + 1)), one_mul]
      have hz1 : z.val % 3 = 1 := by
        have := zmod_mul2_mod3 m z; rw [h2z] at this; omega
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩, h2z⟩
  rw [hpart, Finset.sum_union hd012, Finset.sum_union hd01, hS0, zero_add, hS1]
  unfold syrB; ring

/-- Exact 2-term cyclic equation on `z ≡ 2 (mod 3)`:
`ρ_{m+1}(z) = (1/4) ρ_{m+1}(4 z) + (3/2) ρ_m(syrPre3 m z)`! -/
private lemma syrRho_mod3_two_eq (m : ℕ) (z : ZMod (3 ^ (m + 1))) (hz : z.val % 3 = 2) :
    syrRho 3 (m + 1) z = (1 / 4 : ℝ) * syrRho 3 (m + 1) (4 * z) + (3 / 2 : ℝ) * syrRho 3 m (syrPre3 m z) := by
  have h1 := syrRho_cyclic_eq m z
  rw [ite_eq_left hz] at h1
  have h2z_mod : (2 * z).val % 3 = 1 := by rw [zmod_mul2_mod3]; omega
  have h2 := syrRho_cyclic_eq m (2 * z)
  rw [ite_eq_right (by omega : ¬ (2 * z).val % 3 = 2), add_zero] at h2
  rw [h1, h2]
  have h4 : (2 : ZMod (3 ^ (m + 1))) * (2 * z) = 4 * z := by ring
  rw [h4]; ring

/-- Elementary subadditive inequality for `p ∈ (1, 2]` and `a, b ≥ 0`:
`(a + b)^p ≤ a^p + b^p + a * b^(p - 1) + b * a^(p - 1)`! -/
private lemma rpow_add_le_subadd_cross {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (a + b) ^ p ≤ a ^ p + b ^ p + a * b ^ (p - 1) + b * a ^ (p - 1) := by
  have hsub : (a + b) ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) :=
    Real.rpow_add_le_add_rpow ha hb (by linarith) (by linarith)
  have h1 : (a + b) ^ p = (a + b) * (a + b) ^ (p - 1) := by
    by_cases hab : a + b = 0
    · rw [hab, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_one_add' (by linarith) (by linarith), show 1 + (p - 1) = p by ring]
  have ha_p : a * a ^ (p - 1) = a ^ p := by
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_one_add' ha (by linarith), show 1 + (p - 1) = p by ring]
  have hb_p : b * b ^ (p - 1) = b ^ p := by
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_one_add' hb (by linarith), show 1 + (p - 1) = p by ring]
  calc (a + b) ^ p = (a + b) * (a + b) ^ (p - 1) := h1
    _ ≤ (a + b) * (a ^ (p - 1) + b ^ (p - 1)) := mul_le_mul_of_nonneg_left hsub (by linarith)
    _ = a * a ^ (p - 1) + b * b ^ (p - 1) + a * b ^ (p - 1) + b * a ^ (p - 1) := by ring
    _ = a ^ p + b ^ p + a * b ^ (p - 1) + b * a ^ (p - 1) := by rw [ha_p, hb_p]

/-- Bijection of `z ↦ 4 * z` on `S₂ = {z : ZMod (3^(m+1)) | z.val % 3 = 2}` and `z ↦ syrPre3 m z` onto `ZMod (3^m)`. -/
private lemma sum_S2_mul4 (m : ℕ) (g : ZMod (3 ^ (m + 1)) → ℝ) :
    ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2), g (4 * z) =
    ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2), g z := by
  refine Finset.sum_bij (fun z _ => (4 : ZMod (3 ^ (m + 1))) * z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have hz2 := (Finset.mem_filter.mp hz).2
    have h4 : (4 : ZMod (3 ^ (m + 1))) * z = 2 * (2 * z) := by ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := zmod_mul2_mod3 m (2 * z)
    have h2 := zmod_mul2_mod3 m z
    rw [← h4] at h1
    omega
  · intro z₁ _ z₂ _ heq
    have h4 : ∀ w : ZMod (3 ^ (m + 1)), (invTwo (3 ^ (m + 1))) ^ 2 * (4 * w) = w := fun w => by
      have h := invTwo_mul_two (odd_three_pow (m + 1))
      calc invTwo (3 ^ (m + 1)) ^ 2 * (4 * w)
          = (invTwo (3 ^ (m + 1)) * 2) * ((invTwo (3 ^ (m + 1)) * 2) * w) := by ring
        _ = w := by rw [h, one_mul, one_mul]
    rw [← h4 z₁, ← h4 z₂, heq]
  · intro w hw
    have hw2 := (Finset.mem_filter.mp hw).2
    let z := invTwo (3 ^ (m + 1)) ^ 2 * w
    have h4z : (4 : ZMod (3 ^ (m + 1))) * z = w := by
      dsimp only [z]
      have h := two_mul_invTwo (odd_three_pow (m + 1))
      calc (4 : ZMod (3 ^ (m + 1))) * (invTwo (3 ^ (m + 1)) ^ 2 * w)
          = (2 * invTwo (3 ^ (m + 1))) * ((2 * invTwo (3 ^ (m + 1))) * w) := by ring
        _ = w := by rw [h, one_mul, one_mul]
    have hz2 : z.val % 3 = 2 := by
      have h4 : (4 : ZMod (3 ^ (m + 1))) * z = 2 * (2 * z) := by ring
      have h1 := zmod_mul2_mod3 m (2 * z)
      have h2 := zmod_mul2_mod3 m z
      rw [← h4, h4z] at h1
      omega
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩, h4z⟩

private lemma sum_S2_syrPre3 (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2), g (syrPre3 m z) =
    ∑ y : ZMod (3 ^ m), g y := by
  refine Finset.sum_bij (fun z _ => syrPre3 m z) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := (syrStepMap_one_iff m (syrPre3 m z₁) z₁).mpr ⟨(Finset.mem_filter.mp hz₁).2, rfl⟩
    have h2 := (syrStepMap_one_iff m (syrPre3 m z₂) z₂).mpr ⟨(Finset.mem_filter.mp hz₂).2, rfl⟩
    rw [← h1, ← h2, heq]
  · intro y _
    let x := syrStepMap 3 m ⟨1, by decide⟩ y
    have hspec := (syrStepMap_one_iff m y x).mp rfl
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩, hspec.2⟩

/-- Exact `p = 2` cross-term identity AND `1 < p < 2` subadditive contraction inequality! -/
private lemma syrLpPow_subadditive_contraction (m : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    let K_p : ℝ :=
      (1 + (2 : ℝ) ^ (-p)) * ((4 : ℝ) ^ p / ((4 : ℝ) ^ p - 1)) *
        ((3 / 8 : ℝ) ^ (p - 1)) * ((1 / 6 : ℝ) ^ (2 - p) + (1 / 2 : ℝ) ^ (2 - p))
    syrLpPow 3 (m + 1) p ≤
      thetaRate p * syrLpPow 3 m p + K_p * (pairExcess 3 2 (m + 1)) ^ (p - 1) := by
  intro K_p
  let S2 := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun z => z.val % 3 = 2)
  let u (z : ZMod (3 ^ (m + 1))) : ℝ := (1 / 4 : ℝ) * syrRho 3 (m + 1) (4 * z)
  let v (z : ZMod (3 ^ (m + 1))) : ℝ := (3 / 2 : ℝ) * syrRho 3 m (syrPre3 m z)
  have hu_nn : ∀ z, 0 ≤ u z := fun z => mul_nonneg (by norm_num) (syrRho_nonneg (m + 1) (4 * z))
  have hv_nn : ∀ z, 0 ≤ v z := fun z => mul_nonneg (by norm_num) (syrRho_nonneg m (syrPre3 m z))
  -- Exact averages of `u`, `v`, `u^p`, `v^p`, and `u * v` over `S2`:
  have hu_p : ∀ r : ℝ, 0 < r →
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, (u z) ^ r = (4 : ℝ) ^ (-r) * syrB (m + 1) r := by
    intro r _
    have hpt : ∀ z ∈ S2, (u z) ^ r = (4 : ℝ) ^ (-r) * (syrRho 3 (m + 1) (4 * z)) ^ r := fun z _ => by
      dsimp only [u]
      rw [Real.mul_rpow (by norm_num) (syrRho_nonneg (m + 1) (4 * z)),
        one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    dsimp only [S2]
    rw [sum_S2_mul4 m (fun w => (syrRho 3 (m + 1) w) ^ r)]
    unfold syrB; ring
  have hv_p : ∀ r : ℝ, 0 < r →
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, (v z) ^ r =
        ((3 : ℝ) ^ (r - 1) / (2 : ℝ) ^ r) * syrLpPow 3 m r := by
    intro r _
    have hpt : ∀ z ∈ S2, (v z) ^ r = ((3 : ℝ) / 2) ^ r * (syrRho 3 m (syrPre3 m z)) ^ r := fun z _ => by
      dsimp only [v]; exact Real.mul_rpow (by norm_num) (syrRho_nonneg m _)
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    dsimp only [S2]
    rw [sum_S2_syrPre3 m (fun w => (syrRho 3 m w) ^ r), syrLpPow_eq_univ_three m r,
      Real.div_rpow (by norm_num) (by norm_num), pow_succ, mul_inv,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    ring
  have hu1 : ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, u z = 1 / 6 := by
    have h1 := hu_p 1 one_pos
    simp only [Real.rpow_one, Real.rpow_neg_one] at h1
    have hB1 : syrB (m + 1) 1 = 2 / 3 := by
      have h := syrLpPow_eq_one_add_rpow_mul_syrB m one_pos
      rw [syrLpPow_one_eq_one, Real.rpow_neg_one] at h; linarith
    rw [h1, hB1]; norm_num
  have hv1 : ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, v z = 1 / 2 := by
    have h1 := hv_p 1 one_pos
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, syrLpPow_one_eq_one] at h1
    linarith
  -- Exact `p = 2` cross-term identity: `3^(-(m+1)) ∑_{S2} u * v = (3 / 8) * pairExcess 3 2 (m + 1)`!
  have huv_eq : ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, u z * v z = (3 / 8 : ℝ) * pairExcess 3 2 (m + 1) := by
    have hsq : ∑ z ∈ S2, (syrRho 3 (m + 1) z) ^ (2 : ℝ) =
        ∑ z ∈ S2, (u z) ^ (2 : ℝ) + ∑ z ∈ S2, (v z) ^ (2 : ℝ) + 2 * ∑ z ∈ S2, u z * v z := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [syrRho_mod3_two_eq m z (Finset.mem_filter.mp hz).2, Real.rpow_two, Real.rpow_two, Real.rpow_two]
      ring
    have hB2_eq : syrB (m + 1) 2 = (1 / 16 : ℝ) * syrB (m + 1) 2 + (3 / 4 : ℝ) * syrLpPow 3 m 2 +
        2 * (((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, u z * v z) := by
      have hB2_lhs : syrB (m + 1) 2 = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, (syrRho 3 (m + 1) z) ^ (2 : ℝ) := rfl
      have h4 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      have h32 : (3 : ℝ) ^ ((2 : ℝ) - 1) / (2 : ℝ) ^ (2 : ℝ) = 3 / 4 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]; norm_num
      conv_lhs => rw [hB2_lhs, hsq, mul_add, mul_add, hu_p 2 (by norm_num), hv_p 2 (by norm_num), h4, h32]
      ring
    have hL2_B2 : syrLpPow 3 (m + 1) 2 = (5 / 4 : ℝ) * syrB (m + 1) 2 := by
      rw [syrLpPow_eq_one_add_rpow_mul_syrB m (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num
    have hrec : syrLpPow 3 (m + 1) 2 = syrLpPow 3 m 2 + pairExcess 3 2 (m + 1) := by
      rw [syrLpPow_two_eq_syrL2Sq, syrLpPow_two_eq_syrL2Sq]
      have h := theorem_pair_corr_recursion (by decide : Odd 3) le_rfl (by norm_num : (1 : ℝ) < 2) m
      have hα : pairAlpha 3 2 = 1 := by unfold pairAlpha; norm_num
      rw [hα, one_mul] at h; exact h
    linarith
  -- Hölder bounds on `∑_{S2} u * v^(p - 1)` and `∑_{S2} v * u^(p - 1)`!
  have hholder : ∀ (a b : ZMod (3 ^ (m + 1)) → ℝ), (∀ z, 0 ≤ a z) → (∀ z, 0 ≤ b z) →
      ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, a z * (b z) ^ (p - 1) ≤
        (((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, a z * b z) ^ (p - 1) *
          (((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, a z) ^ (2 - p) := by
    intro a b ha hb
    have hconj : Real.HolderConjugate (1 / (p - 1)) (1 / (2 - p)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
      simp only [one_div, inv_inv]; ring
    have hpt : ∀ z ∈ S2, a z * (b z) ^ (p - 1) = (a z * b z) ^ (p - 1) * (a z) ^ (2 - p) := fun z _ => by
      rw [Real.mul_rpow (ha z) (hb z), mul_comm ((a z) ^ (p - 1)), mul_assoc,
        ← Real.rpow_add' (ha z) (by linarith), show p - 1 + (2 - p) = 1 by ring, Real.rpow_one, mul_comm]
    have hhi := Real.inner_le_Lp_mul_Lq S2 (fun z => (a z * b z) ^ (p - 1)) (fun z => (a z) ^ (2 - p)) hconj
    have hsimp1 : ∀ z ∈ S2, |(a z * b z) ^ (p - 1)| ^ (1 / (p - 1)) = a z * b z := fun z _ => by
      rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (ha z) (hb z)) _),
        ← Real.rpow_mul (mul_nonneg (ha z) (hb z)), mul_one_div_cancel (by linarith), Real.rpow_one]
    have hsimp2 : ∀ z ∈ S2, |(a z) ^ (2 - p)| ^ (1 / (2 - p)) = a z := fun z _ => by
      rw [abs_of_nonneg (Real.rpow_nonneg (ha z) _),
        ← Real.rpow_mul (ha z), mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [Finset.sum_congr rfl hpt]
    have hraw : ∑ z ∈ S2, (a z * b z) ^ (p - 1) * (a z) ^ (2 - p) ≤
        (∑ z ∈ S2, a z * b z) ^ (p - 1) * (∑ z ∈ S2, a z) ^ (2 - p) := by
      rw [Finset.sum_congr rfl hsimp1, Finset.sum_congr rfl hsimp2] at hhi
      simpa only [one_div, inv_inv] using hhi
    have h3inv : ((3 : ℝ) ^ (m + 1))⁻¹ = ((3 : ℝ) ^ (m + 1))⁻¹ ^ (p - 1) * ((3 : ℝ) ^ (m + 1))⁻¹ ^ (2 - p) := by
      rw [← Real.rpow_add (by positivity), show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
    calc ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, (a z * b z) ^ (p - 1) * (a z) ^ (2 - p)
        ≤ ((3 : ℝ) ^ (m + 1))⁻¹ * ((∑ z ∈ S2, a z * b z) ^ (p - 1) * (∑ z ∈ S2, a z) ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left hraw (by positivity)
      _ = (((3 : ℝ) ^ (m + 1))⁻¹ ^ (p - 1) * (∑ z ∈ S2, a z * b z) ^ (p - 1)) *
          (((3 : ℝ) ^ (m + 1))⁻¹ ^ (2 - p) * (∑ z ∈ S2, a z) ^ (2 - p)) := by
            conv_lhs => rw [h3inv]
            ring
      _ = _ := by
          rw [← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (ha z) (hb z)),
            ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun z _ => ha z)]
  have huv_p1 := hholder u v hu_nn hv_nn
  rw [huv_eq, hu1] at huv_p1
  have hvu_p1 := hholder v u hv_nn hu_nn
  have hcomm : ∑ z ∈ S2, v z * u z = ∑ z ∈ S2, u z * v z := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm, huv_eq, hv1] at hvu_p1
  -- Apply `rpow_add_le_subadd_cross` pointwise on `S2`!
  have hB_step : syrB (m + 1) p ≤ (4 : ℝ) ^ (-p) * syrB (m + 1) p +
      ((3 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow 3 m p +
      ((3 / 8 : ℝ) * pairExcess 3 2 (m + 1)) ^ (p - 1) * ((1 / 6 : ℝ) ^ (2 - p) + (1 / 2 : ℝ) ^ (2 - p)) := by
    have hsum : ∑ z ∈ S2, (syrRho 3 (m + 1) z) ^ p ≤
        ∑ z ∈ S2, (u z) ^ p + ∑ z ∈ S2, (v z) ^ p +
          ∑ z ∈ S2, u z * (v z) ^ (p - 1) + ∑ z ∈ S2, v z * (u z) ^ (p - 1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [syrRho_mod3_two_eq m z (Finset.mem_filter.mp hz).2]
      exact rpow_add_le_subadd_cross (hu_nn z) (hv_nn z) hp1 hp2.le
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (m + 1))⁻¹)
    rw [mul_add, mul_add, mul_add, hu_p p (by linarith), hv_p p (by linarith)] at hmul
    have hB_def : syrB (m + 1) p = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ z ∈ S2, (syrRho 3 (m + 1) z) ^ p := rfl
    rw [← hB_def] at hmul
    linarith [hmul, huv_p1, hvu_p1]
  -- Move `4^(-p) * syrB (m + 1) p` to LHS and multiply by `(1 + 2^(-p)) / (1 - 4^(-p))`!
  have h4p_gt1 : (1 : ℝ) < (4 : ℝ) ^ p := by
    calc (1 : ℝ) < (4 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := by
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le
  have h4p_eq : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h1m4 : 1 - (4 : ℝ) ^ (-p) = ((4 : ℝ) ^ p - 1) / (4 : ℝ) ^ p := by
    rw [Real.rpow_neg (by norm_num)]; field_simp [show (4 : ℝ) ^ p ≠ 0 by positivity]
  have hB_div : syrB (m + 1) p ≤ ((4 : ℝ) ^ p / ((4 : ℝ) ^ p - 1)) *
      (((3 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow 3 m p +
        ((3 / 8 : ℝ) * pairExcess 3 2 (m + 1)) ^ (p - 1) * ((1 / 6 : ℝ) ^ (2 - p) + (1 / 2 : ℝ) ^ (2 - p))) := by
    have hpos : 0 < 1 - (4 : ℝ) ^ (-p) := by rw [h1m4]; exact div_pos (by linarith) (by positivity)
    have h1 : (1 - (4 : ℝ) ^ (-p)) * syrB (m + 1) p ≤
        ((3 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) * syrLpPow 3 m p +
          ((3 / 8 : ℝ) * pairExcess 3 2 (m + 1)) ^ (p - 1) * ((1 / 6 : ℝ) ^ (2 - p) + (1 / 2 : ℝ) ^ (2 - p)) := by
      linarith
    have h2 := (le_div_iff₀' hpos).mpr h1
    refine h2.trans (le_of_eq ?_)
    rw [h1m4, div_div_eq_mul_div, mul_comm]; ring
  rw [syrLpPow_eq_one_add_rpow_mul_syrB m (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hB_div (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-p))
  refine hmul.trans (le_of_eq ?_)
  have hcoeff_theta : (1 + (2 : ℝ) ^ (-p)) * ((4 : ℝ) ^ p / ((4 : ℝ) ^ p - 1)) * ((3 : ℝ) ^ (p - 1) / (2 : ℝ) ^ p) =
      thetaRate p := by
    unfold thetaRate
    rw [Real.rpow_neg (by norm_num), h4p_eq]
    set t : ℝ := (2 : ℝ) ^ p
    have ht0 : t ≠ 0 := by positivity
    have ht1 : t - 1 ≠ 0 := by linarith
    have ht2 : t ^ 2 - 1 ≠ 0 := by nlinarith
    rw [show t * t - 1 = t ^ 2 - 1 by ring]
    field_simp [ht0, ht1, ht2]
    ring
  have hEx_nn : 0 ≤ pairExcess 3 2 (m + 1) := pairExcess_nonneg 3 (by norm_num) (m + 1)
  rw [Real.mul_rpow (by norm_num) hEx_nn]
  dsimp only [K_p]
  rw [← hcoeff_theta]
  ring

private lemma affine_contraction_le' {a : ℕ → ℝ} {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hC0 : 0 ≤ C)
    (hstep : ∀ n : ℕ, a (n + 1) ≤ θ * a n + C) (m k : ℕ) :
    a (m + k) ≤ θ ^ k * a m + C / (1 - θ) := by
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    have : 0 ≤ C / (1 - θ) := div_nonneg hC0 (by linarith)
    linarith
  | succ k ih =>
    rw [← Nat.add_assoc]
    have h1 := hstep (m + k)
    have h2 := mul_le_mul_of_nonneg_left ih hθ0
    have h3 : θ * (C / (1 - θ)) + C = C / (1 - θ) := by field_simp [show 1 - θ ≠ 0 by linarith]; ring
    rw [pow_succ']
    linarith

/-- Exact derivative of `θ(p)` at `p = 2`: `θ'(2) = log(27 / 16) / 3`! -/
private lemma hasDerivAt_thetaRate_two :
    HasDerivAt thetaRate (Real.log (27 / 16 : ℝ) / 3) 2 := by
  have hnum : HasDerivAt (fun p : ℝ => (3 : ℝ) ^ (p - 1)) (3 * Real.log 3) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => p - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
    have h2 := HasDerivAt.const_rpow (a := (3 : ℝ)) (by norm_num) h1
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, mul_comm] using h2
  have hden : HasDerivAt (fun p : ℝ => (2 : ℝ) ^ p - 1) (4 * Real.log 2) 2 := by
    have h1 := (HasDerivAt.const_rpow (a := (2 : ℝ)) (by norm_num) (hasDerivAt_id 2)).sub_const 1
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm] using h1
  have hq := hnum.div hden (by norm_num : (2 : ℝ) ^ (2 : ℝ) - 1 ≠ 0)
  have hval : ((3 * Real.log 3) * ((2 : ℝ) ^ (2 : ℝ) - 1) - (3 : ℝ) ^ ((2 : ℝ) - 1) * (4 * Real.log 2)) /
      ((2 : ℝ) ^ (2 : ℝ) - 1) ^ 2 = Real.log (27 / 16 : ℝ) / 3 := by
    have hlog27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; ring
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    rw [Real.log_div (by norm_num) (by norm_num), hlog27, hlog16]
    norm_num; ring
  rw [hval] at hq
  exact hq

/-- **Pillar 3, Theorem 7 (`theorem_syracuse_lp_threshold_and_sharp_p_to_2_pole`):**
Wiring `Collatz.Wave259` (`theorem_unconditional_pairExcess_bddAbove` &
`theorem_unconditional_Km_linear_asymptotic`) and `Collatz.Wave285`
(`theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup` &
`theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp`):
1. **Complete `L^p(ℤ₃ˣ)` & `L^p(ℤ₃)` Integrability Threshold:**
   - For EVERY `p ∈ [1, 2)`: `syrLpPow 3 q p` and `syrLpUnitPow q p` are uniformly bounded above
     and converge monotonically to their finite limits `syrLpLimitPow p` and `syrLpUnitLimitPow p`;
   - For EVERY `p ≥ 2`: BOTH `syrLpPow 3 q p → +∞` and `syrLpUnitPow q p → +∞`!
2. **Sharp Two-Sided `p → 2⁻` Pole:** With `E_∞ > 0` the unconditional `L²` slope of `Wave 259`:
   `E_∞ / (e * log(3/2)) ≤ liminf_{p → 2⁻} (2 - p) * ‖ρ_∞‖_p^p ≤ limsup_{p → 2⁻} (2 - p) * ‖ρ_∞‖_p^p ≤ 3 * E_∞ / log(27/16)`! -/
theorem theorem_syracuse_lp_threshold_and_sharp_p_to_2_pole :
    (∀ p : ℝ, 1 ≤ p → p < 2 →
      BddAbove (Set.range (fun q : ℕ => syrLpPow 3 q p)) ∧
      BddAbove (Set.range (fun q : ℕ => syrLpUnitPow q p)) ∧
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop (nhds (syrLpLimitPow p)) ∧
      Filter.Tendsto (fun q : ℕ => syrLpUnitPow q p) Filter.atTop (nhds (syrLpUnitLimitPow p))) ∧
    (∀ p : ℝ, 2 ≤ p →
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun q : ℕ => syrLpUnitPow q p) Filter.atTop Filter.atTop) ∧
    (∃ E_inf : ℝ, 0 < E_inf ∧
      Filter.Tendsto (pairExcess 3 2) Filter.atTop (nhds E_inf) ∧
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q 2 / (q : ℝ)) Filter.atTop (nhds E_inf) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℝ in nhdsWithin 2 (Set.Iio 2),
        E_inf / (Real.exp 1 * Real.log (3 / 2 : ℝ)) - ε ≤ (2 - p) * syrLpLimitPow p ∧
        (2 - p) * syrLpLimitPow p ≤ 3 * E_inf / Real.log (27 / 16 : ℝ) + ε)) := by
  obtain ⟨E_sup, hEsup_nn, hEsup_bdd, _⟩ := theorem_unconditional_pairExcess_bddAbove
  obtain ⟨E_inf, C_inf, hEinf_pos, hKm_asymp, hE_lim, hKm_div⟩ := theorem_unconditional_Km_linear_asymptotic
  have hθ_lt : ∀ p : ℝ, 1 < p → p < 2 → thetaRate p < 1 :=
    theorem_q_equals_3_uniqueness_for_qadic_syracuse_lp.2.2
  have hθ_nn : ∀ p : ℝ, 1 < p → 0 ≤ thetaRate p := fun p hp => by
    unfold thetaRate
    have h2p : (1 : ℝ) < (2 : ℝ) ^ p :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le)
    exact div_nonneg (by positivity) (by linarith)
  let Kp (p : ℝ) : ℝ :=
    (1 + (2 : ℝ) ^ (-p)) * ((4 : ℝ) ^ p / ((4 : ℝ) ^ p - 1)) *
      ((3 / 8 : ℝ) ^ (p - 1)) * ((1 / 6 : ℝ) ^ (2 - p) + (1 / 2 : ℝ) ^ (2 - p))
  have hKp_nn : ∀ p : ℝ, 1 < p → 0 ≤ Kp p := fun p hp => by
    dsimp only [Kp]
    have h4p : (1 : ℝ) < (4 : ℝ) ^ p :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < (4 : ℝ) ^ (1 : ℝ)) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le)
    have h1 : 0 ≤ (4 : ℝ) ^ p / ((4 : ℝ) ^ p - 1) := div_nonneg (by positivity) (by linarith)
    positivity
  -- Exact bound `syrLpLimitPow p ≤ Kp p * E_inf^(p - 1) / (1 - thetaRate p)` for every `p ∈ (1, 2)`!
  have hbdd_and_lim : ∀ p : ℝ, 1 < p → p < 2 →
      BddAbove (Set.range (fun q : ℕ => syrLpPow 3 q p)) ∧
      syrLpLimitPow p ≤ Kp p * E_inf ^ (p - 1) / (1 - thetaRate p) := by
    intro p hp1 hp2
    have hθ0 := hθ_nn p hp1
    have hθ1 := hθ_lt p hp1 hp2
    have hstep_sup : ∀ m : ℕ, syrLpPow 3 (m + 1) p ≤ thetaRate p * syrLpPow 3 m p + Kp p * E_sup ^ (p - 1) := fun m => by
      have hsub := syrLpPow_subadditive_contraction m hp1 hp2
      have hEx_le := hEsup_bdd (m + 1) (Nat.succ_pos m)
      have hpow_le : (pairExcess 3 2 (m + 1)) ^ (p - 1) ≤ E_sup ^ (p - 1) :=
        Real.rpow_le_rpow (pairExcess_nonneg 3 (by norm_num) (m + 1)) hEx_le (by linarith)
      exact hsub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le (hKp_nn p hp1)))
    have hC_nn : 0 ≤ Kp p * E_sup ^ (p - 1) := mul_nonneg (hKp_nn p hp1) (Real.rpow_nonneg hEsup_nn _)
    have hbdd : BddAbove (Set.range (fun q : ℕ => syrLpPow 3 q p)) := by
      refine ⟨syrLpPow 3 0 p + Kp p * E_sup ^ (p - 1) / (1 - thetaRate p), ?_⟩
      rintro _ ⟨q, rfl⟩
      have h1 := affine_contraction_le' (a := fun q => syrLpPow 3 q p) hθ0 hθ1 hC_nn hstep_sup 0 q
      simp only [Nat.zero_add] at h1
      have hpow_le1 : thetaRate p ^ q ≤ 1 := pow_le_one₀ hθ0 hθ1.le
      have h0_nn : 0 ≤ syrLpPow 3 0 p := syrLpPow_nonneg 0 p
      dsimp only
      nlinarith
    refine ⟨hbdd, ?_⟩
    -- For every `δ > 0`, show `syrLpLimitPow p ≤ Kp p * (E_inf + δ)^(p - 1) / (1 - thetaRate p)`, then let `δ → 0⁺`!
    have hfor_δ : ∀ δ : ℝ, 0 < δ → syrLpLimitPow p ≤ Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p) := by
      intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hE_lim) δ hδ
      have hstep_N : ∀ k : ℕ, syrLpPow 3 (N + k + 1) p ≤
          thetaRate p * syrLpPow 3 (N + k) p + Kp p * (E_inf + δ) ^ (p - 1) := fun k => by
        have hsub := syrLpPow_subadditive_contraction (N + k) hp1 hp2
        have hdist := hN (N + k + 1) (by omega)
        rw [Real.dist_eq] at hdist
        have hEx_le : pairExcess 3 2 (N + k + 1) ≤ E_inf + δ := by linarith [(abs_lt.mp hdist).2]
        have hpow_le : (pairExcess 3 2 (N + k + 1)) ^ (p - 1) ≤ (E_inf + δ) ^ (p - 1) :=
          Real.rpow_le_rpow (pairExcess_nonneg 3 (by norm_num) _) hEx_le (by linarith)
        exact hsub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le (hKp_nn p hp1)))
      have hiter_N : ∀ k : ℕ, syrLpPow 3 (N + k) p ≤
          thetaRate p ^ k * syrLpPow 3 N p + Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p) := fun k => by
        simpa only [Nat.zero_add, Nat.add_zero] using
          affine_contraction_le' (a := fun k => syrLpPow 3 (N + k) p) hθ0 hθ1
            (mul_nonneg (hKp_nn p hp1) (Real.rpow_nonneg (by linarith) _)) hstep_N 0 k
      have htend_sup : Filter.Tendsto (fun k : ℕ => syrLpPow 3 (N + k) p) Filter.atTop (nhds (syrLpLimitPow p)) := by
        have ht := tendsto_atTop_ciSup (syrLpPow_mono hp1.le) hbdd
        exact ht.comp ((Filter.tendsto_add_atTop_nat N).congr fun k => Nat.add_comm k N)
      have htend_rhs : Filter.Tendsto (fun k : ℕ =>
          thetaRate p ^ k * syrLpPow 3 N p + Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p))
          Filter.atTop (nhds (Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p))) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (syrLpPow 3 N p)
        simpa only [zero_mul, zero_add] using h0.add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto htend_sup htend_rhs (Filter.Eventually.of_forall hiter_N)
    -- Pass `δ → 0⁺` by continuity of `δ ↦ Kp p * (E_inf + δ)^(p - 1) / (1 - thetaRate p)`!
    have hcont : Filter.Tendsto (fun δ : ℝ => Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Kp p * E_inf ^ (p - 1) / (1 - thetaRate p))) := by
      have h1 : ContinuousAt (fun δ : ℝ => Kp p * (E_inf + δ) ^ (p - 1) / (1 - thetaRate p)) 0 := by
        refine ContinuousAt.div_const ?_ _
        refine ContinuousAt.mul continuousAt_const ?_
        exact ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by linarith))
      simpa only [add_zero] using h1.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun δ hδ => hfor_δ δ hδ)
  -- Part 1: `p ∈ [1, 2)` boundedness and convergence!
  have hpart1 : ∀ p : ℝ, 1 ≤ p → p < 2 →
      BddAbove (Set.range (fun q : ℕ => syrLpPow 3 q p)) ∧
      BddAbove (Set.range (fun q : ℕ => syrLpUnitPow q p)) ∧
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop (nhds (syrLpLimitPow p)) ∧
      Filter.Tendsto (fun q : ℕ => syrLpUnitPow q p) Filter.atTop (nhds (syrLpUnitLimitPow p)) := by
    intro p hp1 hp2
    have hbdd : BddAbove (Set.range (fun q : ℕ => syrLpPow 3 q p)) := by
      rcases eq_or_lt_of_le hp1 with rfl | hp1'
      · refine ⟨1, ?_⟩; rintro _ ⟨q, rfl⟩; dsimp only; rw [syrLpPow_one_eq_one]
      · exact (hbdd_and_lim p hp1' hp2).1
    have htend : Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop (nhds (syrLpLimitPow p)) :=
      tendsto_atTop_ciSup (syrLpPow_mono hp1) hbdd
    have hbdd_u : BddAbove (Set.range (fun q : ℕ => syrLpUnitPow q p)) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨(2 / 3 : ℝ) ^ (p - 1) * M, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨q, rfl⟩) (by positivity)
    have htend_u : Filter.Tendsto (fun q : ℕ => syrLpUnitPow q p) Filter.atTop (nhds (syrLpUnitLimitPow p)) :=
      htend.const_mul ((2 / 3 : ℝ) ^ (p - 1))
    exact ⟨hbdd, hbdd_u, htend, htend_u⟩
  -- Part 2: `p ≥ 2` divergence!
  have hpart2 : ∀ p : ℝ, 2 ≤ p →
      Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun q : ℕ => syrLpUnitPow q p) Filter.atTop Filter.atTop := by
    intro p hp2
    have hdiv : Filter.Tendsto (fun q : ℕ => syrLpPow 3 q p) Filter.atTop Filter.atTop := by
      rcases eq_or_lt_of_le hp2 with rfl | hp2'
      · -- At `p = 2`: `syrLpPow 3 q 2 = syrL2Sq 3 (1/2) q = q * (syrL2Sq / q) → +∞`!
        have hrew : (fun q : ℕ => syrLpPow 3 q 2) = fun q => syrL2Sq 3 (1 / 2) q := funext syrLpPow_two_eq_syrL2Sq
        rw [hrew]
        have hprod : Filter.Tendsto (fun q : ℕ => (q : ℝ) * (syrL2Sq 3 (1 / 2) q / (q : ℝ)))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_pos hEinf_pos tendsto_natCast_atTop_atTop hKm_div
        refine hprod.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with q hq
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        exact mul_div_cancel₀ _ hqpos.ne'
      · exact (theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup.2.2 p hp2').2
    exact ⟨hdiv, hdiv.const_mul_atTop (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) _)⟩
  -- Part 3: Sharp two-sided `p → 2⁻` pole!
  refine ⟨hpart1, hpart2, E_inf, hEinf_pos, hE_lim, ?_, ?_⟩
  · simpa only [syrLpPow_two_eq_syrL2Sq] using hKm_div
  · intro ε hε
    -- Upper pole: `(2 - p) * syrLpLimitPow p ≤ (2 - p) * Kp p * E_inf^(p - 1) / (1 - thetaRate p) → 3 * E_inf / log(27/16)`!
    have hlim_upper : Filter.Tendsto (fun p : ℝ => (2 - p) * (Kp p * E_inf ^ (p - 1) / (1 - thetaRate p)))
        (nhdsWithin 2 (Set.Iio 2)) (nhds (3 * E_inf / Real.log (27 / 16 : ℝ))) := by
      -- Slope `(1 - thetaRate p) / (2 - p) → log(27 / 16) / 3` from `hasDerivAt_thetaRate_two`!
      have hslope : Filter.Tendsto (fun p : ℝ => (1 - thetaRate p) / (2 - p))
          (nhdsWithin 2 (Set.Iio 2)) (nhds (Real.log (27 / 16 : ℝ) / 3)) := by
        have hth2 : thetaRate 2 = 1 := by unfold thetaRate; norm_num
        have hd := (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_thetaRate_two).mono_left
          (nhdsWithin_mono 2 fun p hp => Set.mem_compl_singleton_iff.mpr (ne_of_lt (Set.mem_Iio.mp hp)))
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp_lt : p < 2 := Set.mem_Iio.mp hp
        have hne : p - 2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hp_lt)
        simp only [slope, vsub_eq_sub, smul_eq_mul, hth2]
        field_simp [hne, show 2 - p ≠ 0 by linarith]
        ring
      have hKp_lim : Filter.Tendsto Kp (nhdsWithin 2 (Set.Iio 2)) (nhds 1) := by
        have hc : ContinuousAt Kp 2 := by
          dsimp only [Kp]
          refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) ?_
          · exact continuousAt_const.add
              ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuousAt_neg)
          · exact ((Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).comp continuousAt_id).div
              (((Real.continuousAt_const_rpow (by norm_num : (4 : ℝ) ≠ 0)).comp continuousAt_id).sub continuousAt_const)
              (by show (4 : ℝ) ^ (2 : ℝ) - 1 ≠ 0; rw [Real.rpow_two]; norm_num)
          · exact (Real.continuousAt_const_rpow (by norm_num : (3 / 8 : ℝ) ≠ 0)).comp
              (continuousAt_id.sub continuousAt_const)
          · exact ((Real.continuousAt_const_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)).comp
                (continuousAt_const.sub continuousAt_id)).add
              ((Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).comp
                (continuousAt_const.sub continuousAt_id))
        have hKp2 : Kp 2 = 1 := by
          dsimp only [Kp]
          rw [Real.rpow_neg (by norm_num), Real.rpow_two, Real.rpow_two,
            show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sub_self, Real.rpow_zero, Real.rpow_zero]
          norm_num
        have ht : Filter.Tendsto Kp (nhdsWithin 2 (Set.Iio 2)) (nhds (Kp 2)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hKp2] at ht
      have hE_p_lim : Filter.Tendsto (fun p : ℝ => E_inf ^ (p - 1)) (nhdsWithin 2 (Set.Iio 2)) (nhds E_inf) := by
        have hc : ContinuousAt (fun p : ℝ => E_inf ^ (p - 1)) 2 :=
          (Real.continuousAt_const_rpow hEinf_pos.ne').comp (continuousAt_id.sub continuousAt_const)
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlog2716_pos : 0 < Real.log (27 / 16 : ℝ) := Real.log_pos (by norm_num)
      have hq := (hKp_lim.mul hE_p_lim).div hslope (by positivity : Real.log (27 / 16 : ℝ) / 3 ≠ 0)
      have hval : 1 * E_inf / (Real.log (27 / 16 : ℝ) / 3) = 3 * E_inf / Real.log (27 / 16 : ℝ) := by ring
      rw [hval] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hne : 2 - p ≠ 0 := by linarith [Set.mem_Iio.mp hp]
      dsimp only [Pi.div_apply]
      field_simp [hne]
    -- Lower pole: take `q(p) = max 1 ⌊1 / ((2 - p) * log(3/2))⌋` and use Wave 285 `L^∞` upper bound!
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    let qOf (p : ℝ) : ℕ := max 1 (Nat.floor (1 / ((2 - p) * Real.log (3 / 2 : ℝ))))
    have hq_inf : Filter.Tendsto qOf (nhdsWithin 2 (Set.Iio 2)) Filter.atTop := by
      have h1 : Filter.Tendsto (fun p : ℝ => (2 - p) * Real.log (3 / 2 : ℝ))
          (nhdsWithin 2 (Set.Iio 2)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun p : ℝ => (2 - p) * Real.log (3 / 2 : ℝ)) 2 :=
            (continuousAt_const.sub continuousAt_id).mul continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact Set.mem_Ioi.mpr (mul_pos (by linarith [Set.mem_Iio.mp hp]) hlog32_pos)
      have h2 : Filter.Tendsto (fun p : ℝ => 1 / ((2 - p) * Real.log (3 / 2 : ℝ)))
          (nhdsWithin 2 (Set.Iio 2)) Filter.atTop := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [h2.eventually_ge_atTop (M : ℝ)] with p hp
      exact le_trans (Nat.le_floor hp) (le_max_right 1 _)
    -- Key pointwise lower bound for `p ∈ (1, 2)` and `q ≥ 1`:
    -- `syrLpPow 3 q 2 ≤ syrLpLimitPow p * (6 * q * (3/2)^q)^(2 - p)`!
    have hlower_pt : ∀ (p : ℝ) (q : ℕ), 1 < p → p < 2 → 1 ≤ q →
        syrLpPow 3 q 2 ≤ syrLpLimitPow p * (6 * (q : ℝ) * (3 / 2 : ℝ) ^ q) ^ (2 - p) := by
      intro p q hp1 hp2 hq1
      have hlinf := (theorem_syracuse_density_linf_sandwich_and_p_ge_2_blowup.1 q hq1).2
      have h1 : syrLpPow 3 q 2 ≤ syrLpPow 3 q p * (6 * (q : ℝ) * (3 / 2 : ℝ) ^ q) ^ (2 - p) := by
        rw [syrLpPow_eq_univ_three q 2, syrLpPow_eq_univ_three q p, mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
        have hnn : 0 ≤ syrRho 3 q z := syrRho_nonneg q z
        have hsplit : (syrRho 3 q z) ^ (2 : ℝ) = (syrRho 3 q z) ^ p * (syrRho 3 q z) ^ (2 - p) := by
          rw [← Real.rpow_add' hnn (by norm_num), show p + (2 - p) = 2 by ring]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn (hlinf z) (by linarith)) (Real.rpow_nonneg hnn p)
      have hle_sup : syrLpPow 3 q p ≤ syrLpLimitPow p :=
        le_ciSup (hbdd_and_lim p hp1 hp2).1 q
      exact h1.trans (mul_le_mul_of_nonneg_right hle_sup (Real.rpow_nonneg (by positivity) _))
    -- Show `(2 - p) * syrLpPow 3 (qOf p) 2 / (6 * qOf p * (3/2)^(qOf p))^(2 - p) → E_inf / (e * log(3/2))`!
    have hlim_lower : Filter.Tendsto (fun p : ℝ =>
        (2 - p) * syrLpPow 3 (qOf p) 2 / (6 * (qOf p : ℝ) * (3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p))
        (nhdsWithin 2 (Set.Iio 2)) (nhds (E_inf / (Real.exp 1 * Real.log (3 / 2 : ℝ)))) := by
      -- Factor into: `(syrLpPow 3 (qOf p) 2 / qOf p) * ((2 - p) * qOf p) / ((6 * qOf p)^(2 - p) * (3/2)^(qOf p * (2 - p)))`!
      have hfac1 : Filter.Tendsto (fun p : ℝ => syrLpPow 3 (qOf p) 2 / (qOf p : ℝ))
          (nhdsWithin 2 (Set.Iio 2)) (nhds E_inf) := by
        have h1 : Filter.Tendsto (fun q : ℕ => syrLpPow 3 q 2 / (q : ℝ)) Filter.atTop (nhds E_inf) := by
          simpa only [syrLpPow_two_eq_syrL2Sq] using hKm_div
        exact h1.comp hq_inf
      have hfac2 : Filter.Tendsto (fun p : ℝ => (2 - p) * (qOf p : ℝ))
          (nhdsWithin 2 (Set.Iio 2)) (nhds (1 / Real.log (3 / 2 : ℝ))) := by
        have hlow : Filter.Tendsto (fun p : ℝ => 1 / Real.log (3 / 2 : ℝ) - (2 - p))
            (nhdsWithin 2 (Set.Iio 2)) (nhds (1 / Real.log (3 / 2 : ℝ))) := by
          have hc : ContinuousAt (fun p : ℝ => 1 / Real.log (3 / 2 : ℝ) - (2 - p)) 2 :=
            continuousAt_const.sub (continuousAt_const.sub continuousAt_id)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards [self_mem_nhdsWithin, hq_inf.eventually_ge_atTop 2] with p hp hq2
          have hp2 : 0 < 2 - p := by linarith [Set.mem_Iio.mp hp]
          have hfl_ge : 1 / ((2 - p) * Real.log (3 / 2 : ℝ)) - 1 ≤ (qOf p : ℝ) := by
            have h1 := Nat.lt_floor_add_one (1 / ((2 - p) * Real.log (3 / 2 : ℝ)))
            have h2 : (Nat.floor (1 / ((2 - p) * Real.log (3 / 2 : ℝ))) : ℝ) ≤ (qOf p : ℝ) := by
              exact_mod_cast le_max_right 1 _
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfl_ge hp2.le
          refine (le_of_eq ?_).trans hmul
          field_simp [hp2.ne', hlog32_pos.ne']
        · filter_upwards [self_mem_nhdsWithin, hq_inf.eventually_ge_atTop 2] with p hp hq2
          have hp2 : 0 < 2 - p := by linarith [Set.mem_Iio.mp hp]
          have hfl_eq : qOf p = Nat.floor (1 / ((2 - p) * Real.log (3 / 2 : ℝ))) := by
            dsimp only [qOf] at hq2 ⊢; omega
          have hq_le : (qOf p : ℝ) ≤ 1 / ((2 - p) * Real.log (3 / 2 : ℝ)) := by
            rw [hfl_eq]; exact Nat.floor_le (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hq_le hp2.le
          refine hmul.trans (le_of_eq ?_)
          field_simp [hp2.ne', hlog32_pos.ne']
      have hfac3 : Filter.Tendsto (fun p : ℝ => (6 * (qOf p : ℝ)) ^ (2 - p))
          (nhdsWithin 2 (Set.Iio 2)) (nhds 1) := by
        -- `(2 - p) * log(6 * qOf p) = ((2 - p) * qOf p) * (log(6 * qOf p) / qOf p) → (1/log(3/2)) * 0 = 0`!
        have hlog_div : Filter.Tendsto (fun q : ℕ => Real.log (6 * (q : ℝ)) / (q : ℝ)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
            simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
          have h2 := h1.comp (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop)
          have h3 : Filter.Tendsto (fun q : ℕ => 6 * (Real.log (6 * (q : ℝ)) / (6 * (q : ℝ))))
              Filter.atTop (nhds 0) := by
            simpa only [mul_zero, Function.comp_def] using h2.const_mul 6
          refine h3.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with q hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
          field_simp [hq_pos.ne']
        have hexp0 : Filter.Tendsto (fun p : ℝ => (2 - p) * Real.log (6 * (qOf p : ℝ)))
            (nhdsWithin 2 (Set.Iio 2)) (nhds 0) := by
          have hprod := hfac2.mul (hlog_div.comp hq_inf)
          rw [mul_zero] at hprod
          refine hprod.congr' ?_
          filter_upwards [hq_inf.eventually_ge_atTop 1] with p hq1
          have hq_pos : (0 : ℝ) < (qOf p : ℝ) := by exact_mod_cast (show 0 < qOf p by omega)
          dsimp only [Function.comp_def]; field_simp [hq_pos.ne']
        have hexp1 : Filter.Tendsto (fun p : ℝ => Real.exp ((2 - p) * Real.log (6 * (qOf p : ℝ))))
            (nhdsWithin 2 (Set.Iio 2)) (nhds 1) := by
          simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hexp0
        refine hexp1.congr' ?_
        filter_upwards [hq_inf.eventually_ge_atTop 1] with p hq1
        have h6q_pos : (0 : ℝ) < 6 * (qOf p : ℝ) := by
          have : (0 : ℝ) < (qOf p : ℝ) := by exact_mod_cast (show 0 < qOf p by omega)
          positivity
        rw [Real.rpow_def_of_pos h6q_pos, mul_comm]
      have hfac4 : Filter.Tendsto (fun p : ℝ => ((3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p))
          (nhdsWithin 2 (Set.Iio 2)) (nhds (Real.exp 1)) := by
        have harg : Filter.Tendsto (fun p : ℝ => ((2 - p) * (qOf p : ℝ)) * Real.log (3 / 2 : ℝ))
            (nhdsWithin 2 (Set.Iio 2)) (nhds 1) := by
          have h := hfac2.mul_const (Real.log (3 / 2 : ℝ))
          rwa [one_div_mul_cancel hlog32_pos.ne'] at h
        have hexp := (Real.continuous_exp.tendsto 1).comp harg
        refine hexp.congr' ?_
        filter_upwards [Filter.Eventually.of_forall fun _ => trivial] with p _
        dsimp only [Function.comp_def]
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (qOf p)), Real.log_pow]
        congr 1; ring
      have hcomb := (hfac1.mul hfac2).div (hfac3.mul hfac4) (by positivity)
      have hlim_eq : E_inf * (1 / Real.log (3 / 2 : ℝ)) / (1 * Real.exp 1) =
          E_inf / (Real.exp 1 * Real.log (3 / 2 : ℝ)) := by ring
      rw [hlim_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hq_inf.eventually_ge_atTop 1] with p hq1
      have hq_pos : (0 : ℝ) < (qOf p : ℝ) := by exact_mod_cast (show 0 < qOf p by omega)
      dsimp only [Pi.div_apply]
      have hsplit : (6 * (qOf p : ℝ) * (3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p) =
          (6 * (qOf p : ℝ)) ^ (2 - p) * ((3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p) :=
        Real.mul_rpow (by positivity) (by positivity)
      rw [hsplit]
      field_simp [hq_pos.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 6 * (qOf p : ℝ)) (2 - p)).ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (qOf p)) (2 - p)).ne']
    -- Combine upper and lower limits in `nhdsWithin 2 (Set.Iio 2)`!
    have hIoo : ∀ᶠ p : ℝ in nhdsWithin 2 (Set.Iio 2), 1 < p ∧ p < 2 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with p h1 h2
      exact ⟨h1, h2⟩
    have hup_ev := (Metric.tendsto_nhds.mp hlim_upper) ε hε
    have hlo_ev := (Metric.tendsto_nhds.mp hlim_lower) ε hε
    filter_upwards [hIoo, hup_ev, hlo_ev] with p ⟨hp1, hp2⟩ hup hlo
    rw [Real.dist_eq] at hup hlo
    have h2p_pos : 0 < 2 - p := by linarith
    constructor
    · have h1 := hlower_pt p (qOf p) hp1 hp2 (le_max_left 1 _)
      have hden_pos : 0 < (6 * (qOf p : ℝ) * (3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p) :=
        Real.rpow_pos_of_pos (by
          have : (1 : ℝ) ≤ (qOf p : ℝ) := by exact_mod_cast le_max_left 1 (Nat.floor (1 / ((2 - p) * Real.log (3 / 2 : ℝ))))
          positivity) _
      have h2 : (2 - p) * syrLpPow 3 (qOf p) 2 / (6 * (qOf p : ℝ) * (3 / 2 : ℝ) ^ (qOf p)) ^ (2 - p) ≤
          (2 - p) * syrLpLimitPow p := by
        rw [div_le_iff₀ hden_pos]
        have := mul_le_mul_of_nonneg_left h1 h2p_pos.le
        linarith
      linarith [(abs_lt.mp hlo).1]
    · have h1 := (hbdd_and_lim p hp1 hp2).2
      have h2 := mul_le_mul_of_nonneg_left h1 h2p_pos.le
      linarith [(abs_lt.mp hup).2]

/-! ### Pillar 3, Theorem 8: Transfer-Operator Essential Norm, `k`-Step Blow-Up Rate `γ(p) > 1`, & Superharmonic Rigidity -/

private lemma syrWeightedOp_integral_scaling (β : ℝ) (hβ : 0 < β) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), syrWeightedOp β m f y =
      ((3 : ℝ) ^ (β - 1) / ((2 : ℝ) ^ β - 1)) * (((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z) := by
  have h2β_gt1 : (1 : ℝ) < (2 : ℝ) ^ β := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ β := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hβ
  let r : ℝ := (1 / 2 : ℝ) ^ β
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]; rw [one_div, Real.inv_rpow (by norm_num)]
    exact inv_lt_one_of_one_lt₀ h2β_gt1
  have hcoeff : ∀ a : ℕ, ((3 : ℝ) * (1 / 2 : ℝ) ^ (a + 1)) ^ β = (3 : ℝ) ^ β * r * r ^ a := fun a => by
    dsimp only [r]
    rw [Real.mul_rpow (by norm_num) (by positivity), pow_succ', Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast ((1 / 2 : ℝ)) a, ← Real.rpow_mul (by norm_num), mul_comm (a : ℝ) β,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    ring
  have hbound_inner : ∀ y : ZMod (3 ^ (m + 1)), ∃ M : ℝ, 0 ≤ M ∧
      ∀ a : ℕ, |∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0| ≤ M := by
    intro y
    refine ⟨∑ z : ZMod (3 ^ m), |f z|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a => ?_⟩
    calc |∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0|
        ≤ ∑ z : ZMod (3 ^ m), |if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : ZMod (3 ^ m), |f z| := Finset.sum_le_sum fun z _ => by split_ifs <;> simp
  have hsum_y : ∀ y : ZMod (3 ^ (m + 1)),
      Summable (fun a : ℕ => ((3 : ℝ) * (1 / 2 : ℝ) ^ (a + 1)) ^ β *
        ∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0) := by
    intro y
    obtain ⟨M, hM0, hM⟩ := hbound_inner y
    refine Summable.of_norm_bounded (g := fun a : ℕ => ((3 : ℝ) ^ β * r * M) * r ^ a)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _) fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, hcoeff a, abs_of_nonneg (by positivity)]
    calc (3 : ℝ) ^ β * r * r ^ a * |∑ z : ZMod (3 ^ m), _|
        ≤ (3 : ℝ) ^ β * r * r ^ a * M := mul_le_mul_of_nonneg_left (hM a) (by positivity)
      _ = (3 : ℝ) ^ β * r * M * r ^ a := by ring
  unfold syrWeightedOp
  rw [← Summable.tsum_finsetSum (fun y _ => hsum_y y)]
  have hinner : ∀ a : ℕ,
      ∑ y : ZMod (3 ^ (m + 1)), ((3 : ℝ) * (1 / 2 : ℝ) ^ (a + 1)) ^ β *
        (∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = y then f z else 0) =
      ((3 : ℝ) * (1 / 2 : ℝ) ^ (a + 1)) ^ β * ∑ z : ZMod (3 ^ m), f z := by
    intro a
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => by simp
  simp_rw [hinner, hcoeff]
  have hrew : (fun a : ℕ => (3 : ℝ) ^ β * r * r ^ a * ∑ z : ZMod (3 ^ m), f z) =
      fun a => ((3 : ℝ) ^ β * r * ∑ z : ZMod (3 ^ m), f z) * r ^ a := by ext a; ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hr_frac : r / (1 - r) = 1 / ((2 : ℝ) ^ β - 1) := by
    dsimp only [r]; rw [one_div, Real.inv_rpow (by norm_num)]
    have h2ne : (2 : ℝ) ^ β ≠ 0 := by positivity
    have h2m1 : (2 : ℝ) ^ β - 1 ≠ 0 := by linarith
    field_simp [h2ne, h2m1]
  have h3β : (3 : ℝ) ^ β / 3 = (3 : ℝ) ^ (β - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  rw [pow_succ, mul_inv]
  calc ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ)⁻¹ * ((3 : ℝ) ^ β * r * (∑ z : ZMod (3 ^ m), f z) * (1 - r)⁻¹)
      = ((3 : ℝ) ^ β / 3) * (r / (1 - r)) * (((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z) := by ring
    _ = ((3 : ℝ) ^ (β - 1) / ((2 : ℝ) ^ β - 1)) * (((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z) := by
        rw [h3β, hr_frac]; ring

private lemma syrTransferOp_eq_weighted_one (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    syrTransferOp m f y = syrWeightedOp 1 m f y := by
  unfold syrTransferOp syrWeightedOp
  rw [← tsum_mul_left]
  refine tsum_congr fun a => by rw [Real.rpow_one]; ring

private lemma syrTransferOp_integral_preserve (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), syrTransferOp m f y =
      ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z := by
  simp_rw [syrTransferOp_eq_weighted_one]
  rw [syrWeightedOp_integral_scaling 1 one_pos m f]
  norm_num

private lemma syrTransferOp_syrRho (m : ℕ) :
    syrTransferOp m (syrRho 3 m) = syrRho 3 (m + 1) := by
  ext y
  unfold syrTransferOp
  have hpow : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := pow_succ' 3 m
  rw [syrRho_eq_three_pow_mul_syrDistBiased (m + 1) y,
    syrDistBiased_succ_eq_tsum (by decide : Odd 3) (by norm_num) (by norm_num) m y,
    hpow, mul_assoc]
  have htsum : (3 : ℝ) ^ m * ∑' a : ℕ, geomBiased (1 / 2) a * stepPushBiased 3 (1 / 2) m a y =
      ∑' a : ℕ, (3 : ℝ) ^ m * (geomBiased (1 / 2) a * stepPushBiased 3 (1 / 2) m a y) :=
    tsum_mul_left.symm
  rw [htsum]
  congr 1
  refine tsum_congr fun a => ?_
  unfold geomBiased stepPushBiased
  have h1 : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a + 1) := by
    rw [pow_succ']; norm_num
  rw [h1, mul_left_comm ((3 : ℝ) ^ m)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · exact syrRho_eq_three_pow_mul_syrDistBiased m z
  · simp

private lemma gammaRate_gt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    1 < gammaRate p := by
  unfold gammaRate
  have hu0 : 0 < p - 1 := by linarith
  have hu1 : p - 1 < 1 := by linarith
  have h2u : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ < (2 : ℝ) ^ (p - 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu0
  rw [one_lt_div (by linarith)]
  -- Show `g(u) = 3^(u - 1) + 1 - 2^u > 0` on `(0, 1)` since `g(1) = 0` and `g'(u) < 0` everywhere on `[0, 1]`!
  let g : ℝ → ℝ := fun u => (3 : ℝ) ^ (u - 1) + 1 - (2 : ℝ) ^ u
  have hg1 : g 1 = 0 := by dsimp only [g]; norm_num
  have hderiv : ∀ u : ℝ, HasDerivAt g ((3 : ℝ) ^ (u - 1) * Real.log 3 - (2 : ℝ) ^ u * Real.log 2) u := fun u => by
    have h1 : HasDerivAt (fun x : ℝ => (3 : ℝ) ^ (x - 1)) ((3 : ℝ) ^ (u - 1) * Real.log 3) u := by
      simpa [mul_comm] using HasDerivAt.const_rpow (a := (3 : ℝ)) (by norm_num) ((hasDerivAt_id u).sub_const 1)
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) ^ x) ((2 : ℝ) ^ u * Real.log 2) u := by
      simpa [mul_comm] using HasDerivAt.const_rpow (a := (2 : ℝ)) (by norm_num) (hasDerivAt_id u)
    exact (h1.add_const 1).sub h2
  have hderiv_neg : ∀ u ∈ Set.Icc (0 : ℝ) 1, (3 : ℝ) ^ (u - 1) * Real.log 3 - (2 : ℝ) ^ u * Real.log 2 < 0 := by
    intro u ⟨hu0', hu1'⟩
    have h32_le : (3 / 2 : ℝ) ^ u ≤ 3 / 2 := by
      calc (3 / 2 : ℝ) ^ u ≤ (3 / 2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu1'
        _ = 3 / 2 := Real.rpow_one _
    have hlog_lt : Real.log 3 / 2 < Real.log 2 := by
      have h3lt4 : (3 : ℝ) < 4 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) h3lt4
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    have h3u : (3 : ℝ) ^ (u - 1) = (1 / 3 : ℝ) * (2 : ℝ) ^ u * (3 / 2 : ℝ) ^ u := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num)]
      have h2ne : (2 : ℝ) ^ u ≠ 0 := by positivity
      field_simp [h2ne]
    rw [h3u]
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ u * Real.log 3 ≤ Real.log 3 / 2 := by
      have := mul_le_mul_of_nonneg_right h32_le hlog3_pos.le
      linarith
    nlinarith
  have hanti : StrictAntiOn g (Set.Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hderiv u).deriv]
        exact hderiv_neg u ⟨hu.1.le, hu.2.le⟩)
  have hgt : g 1 < g (p - 1) := hanti ⟨hu0.le, hu1.le⟩ ⟨by norm_num, le_rfl⟩ hu1
  rw [hg1] at hgt
  dsimp only [g] at hgt
  rw [show p - 1 - 1 = p - 2 by ring] at hgt
  linarith

/-- Exact `φ₂`-chain spike essential-norm lower bound `‖ℒ f_{m,K}‖_p^p / ‖f_{m,K}‖_p^p ≥ ((2^p + 1)/3) * (1/K) ∑_{u=1}^K (1 - 4^(-u))^p`! -/
private lemma phi2ChainSpike_bounds {p : ℝ} (hp1 : 1 < p) {m K : ℕ} (hK : 1 ≤ K) (hm : 4 ^ K < 3 ^ m) :
    cylLpPow m (phi2ChainSpike m K) 1 = 1 ∧
    cylLpPow m (phi2ChainSpike m K) p = ((3 : ℝ) ^ m / (K : ℝ)) ^ (p - 1) ∧
    ((2 : ℝ) ^ p + 1) / 3 * ((K : ℝ)⁻¹ * ∑ u ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (u + 1)) ^ p) *
        cylLpPow m (phi2ChainSpike m K) p ≤
      cylLpPow (m + 1) (syrTransferOp m (phi2ChainSpike m K)) p := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let zNat (j : ℕ) : ℕ := (4 ^ (j + 1) - 1) / 3
  have hzNat_eq : ∀ j : ℕ, 3 * zNat j + 1 = 4 ^ (j + 1) := fun j => by
    have hdvd : 3 ∣ 4 ^ (j + 1) - 1 := by
      have hmod : 4 ^ (j + 1) % 3 = 1 := by
        have h1 : 4 ≡ 1 [MOD 3] := by decide
        have h2 := h1.pow (j + 1)
        rw [Nat.ModEq, one_pow] at h2
        exact h2
      omega
    have hge1 : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp only [zNat]; omega
  have hzNat_lt : ∀ j < K, zNat j < 3 ^ m := fun j hj => by
    have h4le : 4 ^ (j + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have := hzNat_eq j
    omega
  have hzNat_inj : ∀ j₁ < K, ∀ j₂ < K,
      ((zNat j₁ : ℕ) : ZMod (3 ^ m)) = ((zNat j₂ : ℕ) : ZMod (3 ^ m)) → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hzNat_lt j₁ hj₁), ZMod.val_natCast_of_lt (hzNat_lt j₂ hj₂)] at hv
    have h4eq : 4 ^ (j₁ + 1) = 4 ^ (j₂ + 1) := by rw [← hzNat_eq j₁, ← hzNat_eq j₂, hv]
    have := Nat.pow_right_injective (by omega : 2 ≤ 4) h4eq
    omega
  -- Exact norm of `phi2ChainSpike m K` for ANY `r > 0`:
  have hnorm_r : ∀ r : ℝ, 0 < r →
      cylLpPow m (phi2ChainSpike m K) r = ((3 : ℝ) ^ m / (K : ℝ)) ^ (r - 1) := by
    intro r hr
    unfold cylLpPow phi2ChainSpike
    let S := (Finset.range K).image (fun j => ((zNat j : ℕ) : ZMod (3 ^ m)))
    have hcardS : S.card = K := by
      rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h => hzNat_inj j₁ (Finset.mem_range.mp hj₁) j₂ (Finset.mem_range.mp hj₂) h),
        Finset.card_range]
    have hsupp : ∀ z : ZMod (3 ^ m),
        |(if ∃ j < K, ((zNat j : ℕ) : ZMod (3 ^ m)) = z then (3 : ℝ) ^ m / (K : ℝ) else 0)| ^ r =
        if z ∈ S then ((3 : ℝ) ^ m / (K : ℝ)) ^ r else 0 := by
      intro z
      have hiff : (∃ j < K, ((zNat j : ℕ) : ZMod (3 ^ m)) = z) ↔ z ∈ S := by
        simp only [S, Finset.mem_image, Finset.mem_range]
      by_cases hz : z ∈ S
      · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz, abs_of_nonneg (by positivity)]
      · rw [ite_eq_right (fun h => hz (hiff.mp h)), ite_eq_right hz, abs_zero, Real.zero_rpow hr.ne']
    change ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m),
      |(if ∃ j < K, ((zNat j : ℕ) : ZMod (3 ^ m)) = z then (3 : ℝ) ^ m / (K : ℝ) else 0)| ^ r = _
    simp_rw [hsupp, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcardS]
    have h3K_pos : (0 : ℝ) < (3 : ℝ) ^ m / (K : ℝ) := by positivity
    rw [Real.rpow_sub h3K_pos, Real.rpow_one]
    field_simp [hK_pos.ne', show (3 : ℝ) ^ m ≠ 0 by positivity]
  refine ⟨by rw [hnorm_r 1 one_pos, sub_self, Real.rpow_zero], hnorm_r p (by linarith), ?_⟩
  -- Lower bound on `cylLpPow (m + 1) (syrTransferOp m (phi2ChainSpike m K)) p`:
  -- Evaluate at the `2 * K` distinct targets `y_{s, r} = 2^(2s + 2 - r) : ZMod (3^(m+1))` (`s < K`, `r ∈ {1, 2}`)!
  let yNat (sr : ℕ × ℕ) : ℕ := 2 ^ (2 * sr.1 + sr.2)
  have hyNat_lt : ∀ sr ∈ Finset.range K ×ˢ Finset.range 2, yNat sr < 3 ^ (m + 1) := by
    intro ⟨s, b⟩ hsb
    rcases Finset.mem_product.mp hsb with ⟨hs, hb⟩
    have hsK := Finset.mem_range.mp hs
    have hb2 := Finset.mem_range.mp hb
    have h1 : 2 ^ (2 * s + b) ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
    have h3 : 4 ^ K < 3 ^ (m + 1) := hm.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m))
    dsimp only [yNat]; omega
  have hyNat_inj : Set.InjOn (fun sr : ℕ × ℕ => ((yNat sr : ℕ) : ZMod (3 ^ (m + 1))))
      (Finset.range K ×ˢ Finset.range 2 : Finset (ℕ × ℕ)) := by
    intro ⟨s₁, b₁⟩ h₁ ⟨s₂, b₂⟩ h₂ heq
    have hv := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hyNat_lt _ h₁), ZMod.val_natCast_of_lt (hyNat_lt _ h₂)] at hv
    have hexp := Nat.pow_right_injective (by omega : 2 ≤ 2) hv
    have hb₁ := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
    have hb₂ := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
    exact Prod.ext (by omega) (by omega)
  -- Key collision identity: for `s ≤ j < K` and `b ∈ {0, 1}`, let `a := 2 * (j - s) + (2 - b) - 1`,
  -- then `syrStepMap 3 m ⟨a + 1, _⟩ (zNat j) = yNat (s, b)`!
  have hhit : ∀ (s b j : ℕ), s ≤ j → j < K → (hb2 : b < 2) →
      syrStepMap 3 m ⟨2 * (j - s) + (2 - b), by omega⟩ ((zNat j : ℕ) : ZMod (3 ^ m)) =
        ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro s b j hsj hjK hb2
    unfold syrStepMap
    simp only [PNat.mk_coe, Nat.cast_ofNat]
    rw [ZMod.val_natCast_of_lt (hzNat_lt j hjK)]
    have h13 : (1 : ZMod (3 ^ (m + 1))) + 3 * (zNat j : ZMod (3 ^ (m + 1))) =
        ((2 ^ (2 * j + 2) : ℕ) : ZMod (3 ^ (m + 1))) := by
      have hnat : 1 + 3 * zNat j = 2 ^ (2 * j + 2) := by
        have := hzNat_eq j
        have h42 : 4 ^ (j + 1) = 2 ^ (2 * j + 2) := by
          calc 4 ^ (j + 1) = (2 ^ 2) ^ (j + 1) := by norm_num
            _ = 2 ^ (2 * (j + 1)) := by rw [← pow_mul]
            _ = 2 ^ (2 * j + 2) := by ring_nf
        omega
      have hcast : ((1 + 3 * zNat j : ℕ) : ZMod (3 ^ (m + 1))) =
          ((2 ^ (2 * j + 2) : ℕ) : ZMod (3 ^ (m + 1))) := congr_arg Nat.cast hnat
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hcast
    rw [h13]
    have hexp : 2 * j + 2 = (2 * (j - s) + (2 - b)) + (2 * s + b) := by omega
    have h2pow : ((2 ^ (2 * j + 2) : ℕ) : ZMod (3 ^ (m + 1))) =
        (2 : ZMod (3 ^ (m + 1))) ^ (2 * (j - s) + (2 - b)) * ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) := by
      dsimp only [yNat]
      rw [hexp, pow_add 2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2pow, ← mul_assoc, ← mul_pow, invTwo_mul_two (odd_three_pow (m + 1)), one_pow, one_mul]
  -- Pointwise lower bound on `syrTransferOp m (phi2ChainSpike m K) (yNat (s, b))`!
  have hpt_lb : ∀ sr ∈ Finset.range K ×ˢ Finset.range 2,
      ((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - sr.2)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - sr.1)) ≤
        syrTransferOp m (phi2ChainSpike m K) ((yNat sr : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro ⟨s, b⟩ hsb
    rcases Finset.mem_product.mp hsb with ⟨hs, hb⟩
    have hsK := Finset.mem_range.mp hs
    have hb2 := Finset.mem_range.mp hb
    have hnn_f : ∀ z : ZMod (3 ^ m), 0 ≤ phi2ChainSpike m K z := fun z => by
      unfold phi2ChainSpike; split_ifs <;> positivity
    have hsum_a : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) *
        ∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) then
          phi2ChainSpike m K z else 0) := by
      refine Summable.of_nonneg_of_le (fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => by split_ifs <;> [exact hnn_f z; exact le_rfl]))
        (fun a => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by split_ifs <;> [exact le_rfl; exact hnn_f z]) (by positivity)) ?_
      have hrew : (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1) * ∑ z : ZMod (3 ^ m), phi2ChainSpike m K z) =
          fun a => ((1 / 2 : ℝ) * ∑ z : ZMod (3 ^ m), phi2ChainSpike m K z) * (1 / 2 : ℝ) ^ a := by
        ext a; rw [pow_succ']; ring
      rw [hrew]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    let idxFin : Finset ℕ := (Finset.range (K - s)).image (fun t => 2 * t + (2 - b) - 1)
    have htsum_ge := hsum_a.sum_le_tsum idxFin (fun a _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => by split_ifs <;> [exact hnn_f z; exact le_rfl]))
    have hidx_sum : ∑ t ∈ Finset.range (K - s),
        (1 / 2 : ℝ) ^ (2 * t + (2 - b)) * ((3 : ℝ) ^ m / (K : ℝ)) ≤
      ∑ a ∈ idxFin, (1 / 2 : ℝ) ^ (a + 1) *
        ∑ z : ZMod (3 ^ m), if syrStepMap 3 m ⟨a + 1, Nat.succ_pos a⟩ z = ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) then
          phi2ChainSpike m K z else 0 := by
      rw [Finset.sum_image (fun t₁ _ t₂ _ h => by omega)]
      refine Finset.sum_le_sum fun t ht => ?_
      have htK := Finset.mem_range.mp ht
      have ha_eq : 2 * t + (2 - b) - 1 + 1 = 2 * t + (2 - b) := by omega
      conv_lhs => rw [← ha_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let z := ((zNat (s + t) : ℕ) : ZMod (3 ^ m))
      have h1 := Finset.single_le_sum (f := fun w : ZMod (3 ^ m) =>
          if syrStepMap 3 m ⟨2 * t + (2 - b) - 1 + 1, Nat.succ_pos _⟩ w = ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) then
            phi2ChainSpike m K w else 0)
        (fun w _ => by split_ifs <;> [exact hnn_f w; exact le_rfl]) (Finset.mem_univ z)
      have hstep_eq : syrStepMap 3 m ⟨2 * t + (2 - b) - 1 + 1, Nat.succ_pos _⟩ z =
          ((yNat (s, b) : ℕ) : ZMod (3 ^ (m + 1))) := by
        have hpnat : (⟨2 * t + (2 - b) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨2 * ((s + t) - s) + (2 - b), by omega⟩ :=
          Subtype.ext (by dsimp only; omega)
        rw [hpnat]; exact hhit s b (s + t) (by omega) (by omega) hb2
      rw [ite_eq_left hstep_eq] at h1
      have hphi : phi2ChainSpike m K z = (3 : ℝ) ^ m / (K : ℝ) := by
        unfold phi2ChainSpike; exact ite_eq_left ⟨s + t, by omega, rfl⟩
      rw [hphi] at h1
      exact h1
    -- Sum geometric series `∑_{t=0}^{K-s-1} (1/4)^t = (4/3) * (1 - (1/4)^(K - s))`!
    have hgeom : ∑ t ∈ Finset.range (K - s), (1 / 2 : ℝ) ^ (2 * t + (2 - b)) * ((3 : ℝ) ^ m / (K : ℝ)) =
        ((3 : ℝ) ^ m / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - b)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s)) := by
      have hterm : ∀ t : ℕ, (1 / 2 : ℝ) ^ (2 * t + (2 - b)) * ((3 : ℝ) ^ m / (K : ℝ)) =
          ((3 : ℝ) ^ m / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - b)) * (1 / 4 : ℝ) ^ t := fun t => by
        rw [pow_add, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]; ring
      simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      ring
    unfold syrTransferOp
    calc ((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - b)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s))
        = 3 * (((3 : ℝ) ^ m / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - b)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s))) := by
          rw [pow_succ']; ring
      _ = 3 * ∑ t ∈ Finset.range (K - s), (1 / 2 : ℝ) ^ (2 * t + (2 - b)) * ((3 : ℝ) ^ m / (K : ℝ)) := by rw [hgeom]
      _ ≤ 3 * ∑ a ∈ idxFin, _ := mul_le_mul_of_nonneg_left hidx_sum (by norm_num)
      _ ≤ 3 * ∑' a : ℕ, _ := mul_le_mul_of_nonneg_left htsum_ge (by norm_num)
  -- Sum the `p`-th powers over the `2 * K` distinct targets `yNat sr`!
  unfold cylLpPow
  let T := (Finset.range K ×ˢ Finset.range 2).image (fun sr => ((yNat sr : ℕ) : ZMod (3 ^ (m + 1))))
  have hT_le : ∑ y ∈ T, |syrTransferOp m (phi2ChainSpike m K) y| ^ p ≤
      ∑ y : ZMod (3 ^ (m + 1)), |syrTransferOp m (phi2ChainSpike m K) y| ^ p :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p
  have hT_eq : ∑ y ∈ T, |syrTransferOp m (phi2ChainSpike m K) y| ^ p =
      ∑ sr ∈ Finset.range K ×ˢ Finset.range 2, |syrTransferOp m (phi2ChainSpike m K) ((yNat sr : ℕ) : ZMod (3 ^ (m + 1)))| ^ p :=
    Finset.sum_image hyNat_inj
  have hsum_ge : ∑ sr ∈ Finset.range K ×ˢ Finset.range 2,
      (((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - sr.2)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - sr.1))) ^ p ≤
    ∑ y : ZMod (3 ^ (m + 1)), |syrTransferOp m (phi2ChainSpike m K) y| ^ p := by
    refine (Finset.sum_le_sum fun sr hsr => ?_).trans (hT_eq.symm.trans_le hT_le)
    have hlb := hpt_lb sr hsr
    have hnn_lb : 0 ≤ ((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - sr.2)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - sr.1)) := by
      have h14 : (1 / 4 : ℝ) ^ (K - sr.1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : 0 ≤ 1 - (1 / 4 : ℝ) ^ (K - sr.1) := by linarith
      positivity
    exact Real.rpow_le_rpow hnn_lb (hlb.trans (le_abs_self _)) (by linarith)
  -- Evaluate the factored double sum over `s < K` and `b ∈ {0, 1}`!
  have hfact : ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ sr ∈ Finset.range K ×ˢ Finset.range 2,
      (((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - sr.2)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - sr.1))) ^ p =
    ((2 : ℝ) ^ p + 1) / 3 * ((K : ℝ)⁻¹ * ∑ u ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (u + 1)) ^ p) *
      ((3 : ℝ) ^ m / (K : ℝ)) ^ (p - 1) := by
    rw [Finset.sum_product]
    have hinner : ∀ s ∈ Finset.range K,
        ∑ b ∈ Finset.range 2,
          (((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - b)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s))) ^ p =
        ((3 : ℝ) ^ (m + 1) / (K : ℝ)) ^ p * ((4 / 3 : ℝ) ^ p * ((1 / 4 : ℝ) ^ p + (1 / 2 : ℝ) ^ p)) *
          (1 - (1 / 4 : ℝ) ^ (K - s)) ^ p := by
      intro s _
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hnn1 : 0 ≤ 1 - (1 / 4 : ℝ) ^ (K - s) := by
        have : (1 / 4 : ℝ) ^ (K - s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
      have h0 : ((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - 0)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s)) =
          (((3 : ℝ) ^ (m + 1) / (K : ℝ)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s))) * (1 / 4 : ℝ) := by norm_num; ring
      have h1 : ((3 : ℝ) ^ (m + 1) / (K : ℝ)) * ((1 / 2 : ℝ) ^ (2 - 1)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s)) =
          (((3 : ℝ) ^ (m + 1) / (K : ℝ)) * (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K - s))) * (1 / 2 : ℝ) := by norm_num; ring
      rw [h0, h1,
        Real.mul_rpow (mul_nonneg (by positivity) hnn1) (by norm_num),
        Real.mul_rpow (mul_nonneg (by positivity) hnn1) (by norm_num),
        Real.mul_rpow (by positivity) hnn1,
        Real.mul_rpow (by positivity) (by norm_num)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    -- Reindex `s ↦ u = K - 1 - s` so `K - s = u + 1`!
    have hreidx : ∑ s ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (K - s)) ^ p =
        ∑ u ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (u + 1)) ^ p := by
      refine Finset.sum_bij (fun s _ => K - 1 - s)
        (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h => by have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂; omega)
        (fun u hu => ⟨K - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), by have := Finset.mem_range.mp hu; omega⟩)
        (fun s hs => by
          have hsub : K - s = K - 1 - s + 1 := by have := Finset.mem_range.mp hs; omega
          rw [hsub])
    rw [hreidx]
    -- Simplify the scalar factor `3^(-(m+1)) * (3^(m+1)/K)^p * (4/3)^p * ((1/4)^p + (1/2)^p)`!
    have h43 : (4 / 3 : ℝ) ^ p * ((1 / 4 : ℝ) ^ p + (1 / 2 : ℝ) ^ p) = ((2 : ℝ) ^ p + 1) / (3 : ℝ) ^ p := by
      rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
      have h1 : (4 / 3 : ℝ) * (1 / 4 : ℝ) = 1 / 3 := by norm_num
      have h2 : (4 / 3 : ℝ) * (1 / 2 : ℝ) = 2 / 3 := by norm_num
      rw [h1, h2, Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow]
      ring
    rw [h43]
    have h3m1 : ((3 : ℝ) ^ (m + 1) / (K : ℝ)) ^ p = (3 : ℝ) ^ p * ((3 : ℝ) ^ m / (K : ℝ)) ^ p := by
      rw [pow_succ', mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    have h3K_sub : ((3 : ℝ) ^ m / (K : ℝ)) ^ p = ((3 : ℝ) ^ m / (K : ℝ)) * ((3 : ℝ) ^ m / (K : ℝ)) ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by linarith), show 1 + (p - 1) = p by ring]
    rw [h3m1, h3K_sub, pow_succ', mul_inv]
    have h3p_ne : (3 : ℝ) ^ p ≠ 0 := by positivity
    have h3m_ne : (3 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h3p_ne, h3m_ne, hK_pos.ne']
  have hnorm_p := hnorm_r p (by linarith)
  unfold cylLpPow at hnorm_p
  rw [hnorm_p]
  calc _ = ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ sr ∈ Finset.range K ×ˢ Finset.range 2, _ := hfact.symm
    _ ≤ ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), |syrTransferOp m (phi2ChainSpike m K) y| ^ p :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- **Pillar 3, Theorem 8 (`theorem_transfer_operator_essential_norm_and_superharmonic_rigidity`):**
1. **Transfer Operator Essential Norm `≥ ((2^p + 1) / 3)^(1 / p) > 1` for EVERY `p > 1`:**
   `syrTransferOp` preserves Haar integrals and pushes `ρ_m ↦ ρ_{m+1}`; for every `p > 1`,
   `1 < ((2^p + 1) / 3)^(1 / p)`, and the explicit `φ₂`-chain spike sequence `phi2ChainSpike m K`
   has `L¹` norm `= 1`, `L^p` norm `→ +∞` as `m → ∞`, and `L^p` amplification ratio
   `≥ (((2^p + 1) / 3) * (1/K) ∑_{u=1}^K (1 - 4^(-u))^p)^(1 / p) → ((2^p + 1) / 3)^(1 / p) > 1`!
2. **`k`-Step Subadditive Blow-Up Rate `γ(p) = 3^(p - 2) / (2^(p - 1) - 1) > 1` & Slack Floor:**
   For every `p ∈ (1, 2)`: `1 < gammaRate p`, the weighted transfer operator `syrWeightedOp (p - 1)`
   scales `L¹` integrals by exact factor `gammaRate p > 1` per step (`gammaRate p ^ k → +∞`),
   and every `k`-step subadditive bound `‖ρ_{q+k}‖_p^p ≤ θ(p)^k ‖ρ_q‖_p^p + C_pk` forces
   `1 - θ(p)^k ≤ C_pk / ‖ρ_q‖_p^p`!
3. **Exact Superharmonic Potential Rigidity:**
   - **Cylinder-Level:** Any `W : ZMod (3^m) → ℝ` with `ℒ W ≤ W ∘ π` pointwise satisfies `ℒ W = W ∘ π` identically!
   - **Measure-Theoretic `L¹` Rigidity:** On ANY measure space `(Ω, μ)`, for ANY integral-preserving
     operator `ℒ` (`∫ ℒ W ∂μ = ∫ W ∂μ`), if `W, ℒ W ∈ L¹(μ)` and `ℒ W ≤ᵐ[μ] W`, then `ℒ W =ᵐ[μ] W`! -/
theorem theorem_transfer_operator_essential_norm_and_superharmonic_rigidity :
    ((∀ m : ℕ, syrTransferOp m (syrRho 3 m) = syrRho 3 (m + 1)) ∧
      (∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), syrTransferOp m f y =
          ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z) ∧
      (∀ p : ℝ, 1 < p →
        1 < (((2 : ℝ) ^ p + 1) / 3) ^ (1 / p) ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧
          ∀ m : ℕ, 4 ^ K < 3 ^ m →
            cylLpPow m (phi2ChainSpike m K) 1 = 1 ∧
            cylLpPow m (phi2ChainSpike m K) p = ((3 : ℝ) ^ m / (K : ℝ)) ^ (p - 1) ∧
            (((2 : ℝ) ^ p + 1) / 3) ^ (1 / p) - ε ≤
              (cylLpPow (m + 1) (syrTransferOp m (phi2ChainSpike m K)) p) ^ (1 / p) /
                (cylLpPow m (phi2ChainSpike m K) p) ^ (1 / p)))) ∧
    ((∀ p : ℝ, 1 < p → p < 2 →
        1 < gammaRate p ∧
        (∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
          ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), syrWeightedOp (p - 1) m f y =
            gammaRate p * (((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), f z)) ∧
        Filter.Tendsto (fun k : ℕ => gammaRate p ^ k) Filter.atTop Filter.atTop) ∧
      (∀ (q k : ℕ) (p C_pk : ℝ), 1 < p → p ≤ 2 →
        syrLpPow 3 (q + k) p ≤ thetaRate p ^ k * syrLpPow 3 q p + C_pk →
        0 < syrLpPow 3 q p →
        1 - thetaRate p ^ k ≤ C_pk / syrLpPow 3 q p)) ∧
    ((∀ (m : ℕ) (W : ZMod (3 ^ m) → ℝ),
        (∀ y : ZMod (3 ^ (m + 1)),
          syrTransferOp m W y ≤ W (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) y)) →
        ∀ y : ZMod (3 ^ (m + 1)),
          syrTransferOp m W y = W (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m)) y)) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (L : (Ω → ℝ) → (Ω → ℝ)) (W : Ω → ℝ),
        MeasureTheory.Integrable W μ → MeasureTheory.Integrable (L W) μ →
        (∫ ω, L W ω ∂μ = ∫ ω, W ω ∂μ) →
        (L W ≤ᵐ[μ] W) →
        (L W =ᵐ[μ] W))) := by
  refine ⟨⟨syrTransferOp_syrRho, syrTransferOp_integral_preserve, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- Part 1C: Essential norm `> 1` via `phi2ChainSpike`!
    intro p hp1
    have h2p_gt2 : (2 : ℝ) < (2 : ℝ) ^ p := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ < (2 : ℝ) ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp1
    have hbase_gt1 : (1 : ℝ) < ((2 : ℝ) ^ p + 1) / 3 := by linarith
    have hroot_gt1 : (1 : ℝ) < (((2 : ℝ) ^ p + 1) / 3) ^ (1 / p) := by
      calc (1 : ℝ) = (((2 : ℝ) ^ p + 1) / 3) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ < (((2 : ℝ) ^ p + 1) / 3) ^ (1 / p) := Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 (by positivity)
    refine ⟨hroot_gt1, fun ε hε => ?_⟩
    -- Cesàro average `(1/K) ∑_{u < K} (1 - 4^(-(u+1)))^p → 1` as `K → ∞`!
    -- Elementary bound: `(1 - 4^(-(u+1)))^p ≥ 1 - p * 4^(-(u+1))` by Bernoulli's inequality (`p ≥ 1`),
    -- Wait: `(1 - x)^p ≥ 1 - p * x` on `[0, 1]` is convexity of `t ↦ t^p` at `t = 1`!
    -- Even simpler: for `t ∈ [0, 1]`, `1 - t^p ≤ p * (1 - t)` (Wait: by MVT on `[t, 1]`, `1 - t^p = p * c^(p-1) * (1 - t) ≤ p * (1 - t)`!),
    -- so `(1/K) ∑_{u < K} (1 - 4^(-(u+1)))^p ≥ 1 - (p / K) * ∑_{u < K} 4^(-(u+1)) ≥ 1 - p / (3 * K) → 1`!
    have hbern : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - p * x ≤ (1 - x) ^ p := by
      intro x hx0 hx1
      by_cases hx0' : x = 0
      · subst hx0'; norm_num
      · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
        have hlt : 1 - x < 1 := by linarith
        have hmvt := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p) (fun t => p * t ^ (p - 1)) hlt
          (fun t ht => (Real.continuousAt_rpow_const t p (Or.inr (by linarith))).continuousWithinAt)
          (fun t ht => Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1])))
        obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := hmvt
        have hc_le1 : c ^ (p - 1) ≤ 1 := by
          calc c ^ (p - 1) ≤ (1 : ℝ) ^ (p - 1) := Real.rpow_le_rpow (by linarith) hc2.le (by linarith)
            _ = 1 := Real.one_rpow _
        have h1 : (1 - (1 - x) ^ p) / x = p * c ^ (p - 1) := by
          rw [Real.one_rpow, show 1 - (1 - x) = x by ring] at hslope
          exact hslope.symm
        have h2 : 1 - (1 - x) ^ p = p * c ^ (p - 1) * x := (div_eq_iff hx0').mp h1
        have h3 : p * c ^ (p - 1) * x ≤ p * x := by
          have := mul_le_mul_of_nonneg_left hc_le1 (by linarith : 0 ≤ p)
          have := mul_le_mul_of_nonneg_right this hx0
          linarith
        linarith
    have hcesaro : Filter.Tendsto (fun K : ℕ =>
        (((2 : ℝ) ^ p + 1) / 3 * (1 - p / (3 * (K : ℝ)))) ^ (1 / p))
        Filter.atTop (nhds ((((2 : ℝ) ^ p + 1) / 3) ^ (1 / p))) := by
      have harg : Filter.Tendsto (fun K : ℕ => ((2 : ℝ) ^ p + 1) / 3 * (1 - p / (3 * (K : ℝ))))
          Filter.atTop (nhds (((2 : ℝ) ^ p + 1) / 3)) := by
        have h0 : Filter.Tendsto (fun K : ℕ => p / (3 * (K : ℝ))) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        have h1 : Filter.Tendsto (fun K : ℕ => 1 - p / (3 * (K : ℝ))) Filter.atTop (nhds 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        simpa only [mul_one] using h1.const_mul (((2 : ℝ) ^ p + 1) / 3)
      exact (Real.continuousAt_rpow_const _ (1 / p) (Or.inl (by linarith))).tendsto.comp harg
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hcesaro) ε hε
    let K := max 1 (max K₀ (Nat.ceil p + 1))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKK0 : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hKp : p ≤ (K : ℝ) := by
      have h1 : Nat.ceil p ≤ K := le_trans (le_trans (Nat.le_succ _) (le_max_right K₀ _)) (le_max_right 1 _)
      exact (Nat.le_ceil p).trans (by exact_mod_cast h1)
    refine ⟨K, hK1, fun m hm => ?_⟩
    obtain ⟨hL1, hLp, hamp⟩ := phi2ChainSpike_bounds hp1 hK1 hm
    refine ⟨hL1, hLp, ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hLp_pos : 0 < cylLpPow m (phi2ChainSpike m K) p := by
      rw [hLp]; exact Real.rpow_pos_of_pos (by positivity) _
    have havg_ge : 1 - p / (3 * (K : ℝ)) ≤ (K : ℝ)⁻¹ * ∑ u ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (u + 1)) ^ p := by
      have hsum_bern : ∑ u ∈ Finset.range K, (1 - p * (1 / 4 : ℝ) ^ (u + 1)) ≤
          ∑ u ∈ Finset.range K, (1 - (1 / 4 : ℝ) ^ (u + 1)) ^ p :=
        Finset.sum_le_sum fun u _ => hbern ((1 / 4 : ℝ) ^ (u + 1)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hgeom_le : ∑ u ∈ Finset.range K, (1 / 4 : ℝ) ^ (u + 1) ≤ 1 / 3 := by
        have hrew : ∀ u : ℕ, (1 / 4 : ℝ) ^ (u + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ u := fun u => by rw [pow_succ']
        simp_rw [hrew, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
        have h14 : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1)) = (1 - (1 / 4 : ℝ) ^ K) / 3 := by ring
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum_bern
      have hmul := mul_le_mul_of_nonneg_left hsum_bern (inv_nonneg.mpr hK_pos.le)
      rw [mul_sub, inv_mul_cancel₀ hK_pos.ne'] at hmul
      have h1 : (K : ℝ)⁻¹ * (p * ∑ u ∈ Finset.range K, (1 / 4 : ℝ) ^ (u + 1)) ≤ p / (3 * (K : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hgeom_le (by positivity : 0 ≤ (K : ℝ)⁻¹ * p)
        refine (le_of_eq (by ring)).trans (this.trans (le_of_eq (by ring)))
      linarith
    have hnn_lhs : 0 ≤ ((2 : ℝ) ^ p + 1) / 3 * (1 - p / (3 * (K : ℝ))) := by
      have : p / (3 * (K : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact mul_nonneg (by linarith) (by linarith)
    have hdiv_ge : ((2 : ℝ) ^ p + 1) / 3 * (1 - p / (3 * (K : ℝ))) ≤
        cylLpPow (m + 1) (syrTransferOp m (phi2ChainSpike m K)) p / cylLpPow m (phi2ChainSpike m K) p := by
      rw [le_div_iff₀ hLp_pos]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left havg_ge (by linarith)) hLp_pos.le).trans hamp
    have hrpow_ge := Real.rpow_le_rpow hnn_lhs hdiv_ge (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [Real.div_rpow (by
      unfold cylLpPow; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p))
      hLp_pos.le] at hrpow_ge
    have hd := hK₀ K hKK0
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  · -- Part 2A: `gammaRate p > 1`, weighted-operator integral scaling, and `gammaRate p ^ k → +∞`!
    intro p hp1 hp2
    have hγ := gammaRate_gt_one hp1 hp2
    refine ⟨hγ, fun m f => ?_, tendsto_pow_atTop_atTop_of_one_lt hγ⟩
    have h := syrWeightedOp_integral_scaling (p - 1) (by linarith) m f
    rwa [show p - 1 - 1 = p - 2 by ring] at h
  · -- Part 2B: `k`-step subadditive slack floor!
    intro q k p C_pk hp1 _ hsub hpos
    have hmono : syrLpPow 3 q p ≤ syrLpPow 3 (q + k) p := syrLpPow_mono hp1.le (Nat.le_add_right q k)
    have h1 : (1 - thetaRate p ^ k) * syrLpPow 3 q p ≤ C_pk := by linarith
    exact (le_div_iff₀ hpos).mpr h1
  · -- Part 3A: Cylinder-level superharmonic rigidity on `ZMod (3^m)`!
    intro m W hW_le
    let π := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m))
    have hsum_pull : ((3 : ℝ) ^ (m + 1))⁻¹ * ∑ y : ZMod (3 ^ (m + 1)), W (π y) =
        ((3 : ℝ) ^ m)⁻¹ * ∑ z : ZMod (3 ^ m), W z := by
      have hfib : ∀ z : ZMod (3 ^ m),
          ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => π y = z)).card = 3 := by
        intro z
        have hbij : ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun y => π y = z)).card = (Finset.range 3).card := by
          refine Finset.card_bij (fun x _ => x.val / 3 ^ m) ?_ ?_ ?_
          · intro x _
            have hlt : x.val < 3 ^ m * 3 := by simpa only [pow_succ] using ZMod.val_lt x
            exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))
          · intro x₁ hx₁ x₂ hx₂ heq
            have hy₁ : π x₁ = z := (Finset.mem_filter.mp hx₁).2
            have hy₂ : π x₂ = z := (Finset.mem_filter.mp hx₂).2
            have hmod : x₁.val % 3 ^ m = x₂.val % 3 ^ m := by
              have h1 : (π x₁).val = x₁.val % 3 ^ m := by
                have := ZMod.val_natCast (n := 3 ^ m) x₁.val
                rw [← this]; congr 1; exact ((map_natCast π x₁.val).symm.trans (by rw [ZMod.natCast_zmod_val])).symm
              have h2 : (π x₂).val = x₂.val % 3 ^ m := by
                have := ZMod.val_natCast (n := 3 ^ m) x₂.val
                rw [← this]; congr 1; exact ((map_natCast π x₂.val).symm.trans (by rw [ZMod.natCast_zmod_val])).symm
              rw [← h1, ← h2, hy₁, hy₂]
            apply ZMod.val_injective
            have e1 := Nat.div_add_mod x₁.val (3 ^ m)
            have e2 := Nat.div_add_mod x₂.val (3 ^ m)
            rw [← e1, ← e2, heq, hmod]
          · intro j hj
            have hj3 := Finset.mem_range.mp hj
            let x : ZMod (3 ^ (m + 1)) := ((j * 3 ^ m + z.val : ℕ) : ZMod (3 ^ (m + 1)))
            have hx_lt : j * 3 ^ m + z.val < 3 ^ (m + 1) := by
              have := ZMod.val_lt z; rw [pow_succ]; nlinarith
            have hx_val : x.val = j * 3 ^ m + z.val := by
              dsimp only [x]; rw [ZMod.val_natCast_of_lt hx_lt]
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only [x, π]
              rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
            · rw [hx_val, mul_comm, Nat.mul_add_div (pow_pos (by omega) m), Nat.div_eq_of_lt (ZMod.val_lt z), add_zero]
        rwa [Finset.card_range] at hbij
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _)]
      have hterm : ∀ z : ZMod (3 ^ m),
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (m + 1)) => π y = z), W (π y) = 3 * W z := fun z => by
        rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2],
          Finset.sum_const, hfib z, nsmul_eq_mul]; norm_num
      simp_rw [hterm, ← Finset.mul_sum, pow_succ, mul_inv]; ring
    have hsum_zero : ∑ y : ZMod (3 ^ (m + 1)), (W (π y) - syrTransferOp m W y) = 0 := by
      have heq := (syrTransferOp_integral_preserve m W).trans hsum_pull.symm
      have hsum_eq : ∑ y : ZMod (3 ^ (m + 1)), syrTransferOp m W y = ∑ y : ZMod (3 ^ (m + 1)), W (π y) :=
        mul_left_cancel₀ (by positivity : ((3 : ℝ) ^ (m + 1))⁻¹ ≠ 0) heq
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sub_nonneg.mpr (hW_le y))).mp hsum_zero
    intro y
    linarith [hall_zero y (Finset.mem_univ y)]
  · -- Part 3B: Measure-theoretic `L¹` superharmonic rigidity (`ℒ W ≤ᵐ W` ∧ `∫ ℒ W = ∫ W` ⟹ `ℒ W =ᵐ W`)!
    intro Ω _ μ L W hW_int hLW_int hint_eq hle
    have hdiff_int : MeasureTheory.Integrable (fun ω => W ω - L W ω) μ := hW_int.sub hLW_int
    have hdiff_nn : 0 ≤ᵐ[μ] (fun ω => W ω - L W ω) := hle.mono fun ω hω => sub_nonneg.mpr hω
    have hdiff_int0 : ∫ ω, (W ω - L W ω) ∂μ = 0 := by
      rw [MeasureTheory.integral_sub hW_int hLW_int, hint_eq, sub_self]
    have hdiff_ae0 : (fun ω => W ω - L W ω) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_int0
    exact hdiff_ae0.mono fun ω hω => by dsimp only [Pi.zero_apply] at hω; linarith

end Pillar3SyracuseLpAndRigidity

end Collatz.Wave287

/-! ============================================================================================
## EOF AXIOM AUDIT — ALL 8 PUBLIC TOP-LEVEL THEOREMS
============================================================================================ -/

#print axioms Collatz.Wave287.theorem_exponential_mesoscopic_zero_one_law_on_frozen_iter
#print axioms Collatz.Wave287.theorem_gap_to_density_dichotomy_and_counterexample_gaps_on_frozen_iter
#print axioms Collatz.Wave287.theorem_three_x_minus_one_coarsening_arratia_separation_and_backward_tree_barrier
#print axioms Collatz.Wave287.theorem_universal_component_thickness_on_frozen_iter
#print axioms Collatz.Wave287.theorem_deterministic_three_step_pair_contraction_and_super_power_law_kblocks_on_frozen_iter
#print axioms Collatz.Wave287.theorem_collatz_mobius_liouville_transfer_and_additive_prime_bridges
#print axioms Collatz.Wave287.theorem_syracuse_lp_threshold_and_sharp_p_to_2_pole
#print axioms Collatz.Wave287.theorem_transfer_operator_essential_norm_and_superharmonic_rigidity
