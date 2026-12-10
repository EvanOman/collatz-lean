/-
Wave 17E: Multi-Swap (`t`-Swap) All-`K` Flat-Corridor Obstructions (Symmetric `D_Z(u) > 0`
+ `D_Z(v) < 0` + General `BandFlat`) and Escaping/Divergent Orbit Structural, Contraction,
2-Adic Aperiodicity & Quantitative Density Obstructions Anchored to Frozen `Collatz.iter`.

Directly addresses two frontiers highlighted by Wave 16D:
1. Pillar 1 — Symmetric `D_Z(u) > 0` & Multi-Swap (`t`-Swap) All-`K` Corridor Obstructions:
   - Automatic `D_Z(u) > 0` on every positive-sign `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`
     (`standardFlatPair_pos_Du`).
   - General `BandFlat` defect band (`bandFlat_defect_band`) generalizing `StripFlat`.
   - Symmetric `D_Z(u) > 0` size obstruction (`strip_flat_one_swap_pos_Du_size_bound`,
     `strip_flat_one_swap_unbalanced_u_no_cycle`, `strip_flat_one_swap_both_sides_balanced`).
   - Exact arbitrary `t`-swap cocycle jump (`multi_swap_defectZ_jump`), exact `u`/`v` identities
     (`multi_swap_exact_u_v_identities`), and exact `t`-swap `q`-pinning
     (`multi_swap_cycle_q_pinning`).
   - All-`K` `t`-swap `D_Z(v) < 0` obstructions on general `BandFlat`, `StripFlat`, and the
     exponentially populated `[8/9, 3/2]` corridor (`band_flat_multi_swap_neg_Dv_size_bound`,
     `strip_flat_multi_swap_neg_Dv_size_bound`, `strip_flat_multi_swap_unbalanced_v_no_cycle`,
     `wide_band_multi_swap_neg_Dv_size_bound`), plus `disjoint_swaps_give_exponential_family`.
2. Pillar 2 — Escaping / Divergent Orbit Obstructions Anchored to Frozen `Collatz.iter`:
   - Exact equivalence `conjecture_iff_no_nontrivial_cycle_and_no_escape` to `Collatz.Conjecture`.
   - Universal iterate floor `escaping_orbit_all_iterates_ge_6174023680` from Wave 17D.
   - Deterministic infinite circuit decomposition (`nextCircuit_fits`, `escape_circuit_decomposition`)
     with unbounded valleys all `≥ 6,174,023,680`.
   - Strict contraction of every non-positive-defect circuit (`nonpos_defect_circuit_strictly_decreases`),
     forcing positive-defect circuits between records and infinitely many positive-defect circuits
     (`escaping_orbit_record_requires_pos_defect`, `escaping_orbit_inf_pos_defect`,
     `escaping_orbit_inf_nontriv`).
   - Elementary 2-adic impossibility of expanding periodic circuit tails
     (`no_orbit_with_expanding_periodic_circuit_tail`) and complete aperiodicity of escaping orbits
     (`escaping_orbit_not_eventually_periodic`).
   - Quantitative step-ratio and asymptotic `(2,1)`-density bounds on escaping and properly
     divergent orbits (`escaping_orbit_step_ratio_inf_often`,
     `escaping_flat_orbit_twoOne_density`, `divergent_orbit_step_ratio_liminf`), plus explicit
     control-map separation (`control_map_separation_wave17e`).

Imports ONLY targeted already-built modules (no monolithic `import Mathlib`).
-/

import Collatz.Wave17.OddFloor190537AndSeventyThree
import Collatz.Wave17.GlobalSixPertAndStripSwaps

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave17.MultiSwapCorridorAndEscapeDensity

open Collatz Collatz.Theory Collatz.Wave3.TwoSidedCycles Collatz.Wave4.CycleArcStability
open Collatz.Wave12.RedTeam Collatz.Wave13A Collatz.Wave14A
open Collatz.Theory.EffectiveLinearFormsAndPade
open Collatz.Wave15.MultiPerturbationExclusion
open Collatz.Wave15D (FlatWord StripSig StripFlat countOneOne countTwoOne flatDefectWeight
  flat_defect_pos_sum cutDenZ cutDenZ_append strip_flat_defect_band)
open Collatz.Wave16.ChristoffelCocycleAndFourPert
open Collatz.Wave16D (flagships_follow_from_conjecture frozen_cycle_reduction)
open Collatz.Wave17.GlobalSixPertAndStripSwaps
open Collatz.Wave17.OddFloor190537AndSeventyThree

private theorem flat_defectZ_eq_e {w : List Circuit} (hw : FlatWord w) :
    defectZ w = 6 * (flatDefectWeight w : ℤ) :=
  flat_defect_pos_sum hw

/-! ## Section 1: Pillar 1a — Automatic `D_Z(u) > 0`, General `BandFlat`, & Symmetric `u`-Obstruction -/

section Pillar1SymmetricDu

/-- General rational strip signature `l_n / l_d ≤ 2^S / 3^K ≤ u_n / u_d`. -/
def BandSig (l_n l_d u_n u_d K S : ℕ) : Prop :=
  l_n * 3 ^ K ≤ l_d * 2 ^ S ∧ u_d * 2 ^ S ≤ u_n * 3 ^ K

/-- A flat word whose every prefix stays inside `BandSig l_n l_d u_n u_d`. -/
def BandFlat (l_n l_d u_n u_d : ℕ) (w : List Circuit) : Prop :=
  FlatWord w ∧ ∀ a b, w = a ++ b → BandSig l_n l_d u_n u_d (circuitOdds a) (circuitSteps a)

/-- Helper: minimum `odds` and `steps` along any `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`. -/
private theorem standardPair_counts_ge {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) :
    1 ≤ circuitOdds u ∧ 2 ≤ circuitSteps u ∧ 2 ≤ circuitOdds v ∧ 3 ≤ circuitSteps v := by
  induction h with
  | base => exact ⟨by decide, by decide, by decide, by decide⟩
  | @left u v _ ih => rw [odds_append, steps_append]; omega
  | @right u v _ ih => rw [odds_append, steps_append]; omega

/-- Helper: `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` produces a `FlatWord (u ++ v)`. -/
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

/-- **Automatic `D_Z(u) > 0` on Every Positive-Sign Christoffel Flat Pair:**
From `standardFlatPair_unimodular` (`S(u) K(v) = K(u) S(v) + 1`) alone, ANY positive-sign
`StandardPair [⟨1,1⟩] [⟨2,1⟩] u v` (`3^{K(u ++ v)} < 2^{S(u ++ v)}`) AUTOMATICALLY satisfies
`3^{K(u)} < 2^{S(u)}` (`0 < cutDenZ u`) — zero extra sign hypothesis needed. -/
theorem standardFlatPair_pos_Du {u v : List Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    3 ^ circuitOdds u < 2 ^ circuitSteps u ∧ 0 < cutDenZ u := by
  have huni := standardFlatPair_unimodular huv
  have ⟨hKu, _, hKv, _⟩ := standardPair_counts_ge huv
  have hS_lt : circuitOdds u * circuitSteps (u ++ v) < circuitSteps u * circuitOdds (u ++ v) := by
    rw [odds_append, steps_append]; nlinarith
  have hpow_lt : (3 ^ circuitOdds u) ^ circuitOdds (u ++ v) <
      (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by
    calc (3 ^ circuitOdds u) ^ circuitOdds (u ++ v)
        = (3 ^ circuitOdds (u ++ v)) ^ circuitOdds u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (2 ^ circuitSteps (u ++ v)) ^ circuitOdds u := Nat.pow_lt_pow_left hlt (by omega)
      _ = 2 ^ (circuitOdds u * circuitSteps (u ++ v)) := by rw [← pow_mul, Nat.mul_comm]
      _ < 2 ^ (circuitSteps u * circuitOdds (u ++ v)) := Nat.pow_lt_pow_right (by decide) hS_lt
      _ = (2 ^ circuitSteps u) ^ circuitOdds (u ++ v) := by rw [pow_mul]
  have hlt_u : 3 ^ circuitOdds u < 2 ^ circuitSteps u := by
    by_contra hge
    have hle : 2 ^ circuitSteps u ≤ 3 ^ circuitOdds u := Nat.le_of_not_lt hge
    have := Nat.pow_le_pow_left hle (circuitOdds (u ++ v))
    omega
  refine ⟨hlt_u, ?_⟩
  unfold cutDenZ
  have hZ : (3 : ℤ) ^ circuitOdds u < (2 : ℤ) ^ circuitSteps u := by exact_mod_cast hlt_u
  linarith

/-- Every `StripFlat` word is a `BandFlat 8 9 4 3` word. -/
theorem bandFlat_of_stripFlat {w : List Circuit} (hw : StripFlat w) :
    BandFlat 8 9 4 3 w :=
  ⟨hw.1, fun a b hab => ⟨(hw.2 a b hab).1.le, (hw.2 a b hab).2⟩⟩

/-- **General `BandFlat` Defect Band:**
On any flat word whose prefixes satisfy `l_n / l_d ≤ 2^S / 3^K ≤ u_n / u_d`:
- `2 * l_n * countTwoOne w * 3^{K(w)} ≤ 3 * l_d * (6 * flatDefectWeight w)`
- `3 * u_d * (6 * flatDefectWeight w) ≤ 2 * u_n * countTwoOne w * 3^{K(w)}`
(generalizing `strip_flat_defect_band` to arbitrary strip widths). -/
theorem bandFlat_defect_band {l_n l_d u_n u_d : ℕ} {w : List Circuit}
    (hw : BandFlat l_n l_d u_n u_d w) :
    2 * l_n * countTwoOne w * 3 ^ circuitOdds w ≤ 3 * l_d * (6 * flatDefectWeight w) ∧
    3 * u_d * (6 * flatDefectWeight w) ≤ 2 * u_n * countTwoOne w * 3 ^ circuitOdds w := by
  have main : ∀ w : List Circuit, BandFlat l_n l_d u_n u_d w →
      l_n * countTwoOne w * 3 ^ circuitOdds w ≤ 9 * l_d * flatDefectWeight w ∧
      9 * u_d * flatDefectWeight w ≤ u_n * countTwoOne w * 3 ^ circuitOdds w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      simp [countTwoOne, flatDefectWeight]
    | append_singleton p c ih =>
      intro hpc
      have hp : BandFlat l_n l_d u_n u_d p :=
        ⟨(Collatz.Wave15D.flat_append_iff.mp hpc.1).1,
         fun a b hab => hpc.2 a (b ++ [c]) (by rw [hab, List.append_assoc])⟩
      have hih := ih hp
      have hband_p := hpc.2 p [c] rfl
      have hc : c = ⟨1, 1⟩ ∨ c = ⟨2, 1⟩ := hpc.1 c (by simp)
      rw [Collatz.Wave15D.flatDefectWeight_append, odds_append, Collatz.Wave15D.countTwoOne_append]
      rcases hc with rfl | rfl
      · have hW1 : flatDefectWeight [⟨1, 1⟩] = 0 := by simp [flatDefectWeight]
        have hK1 : circuitOdds [⟨1, 1⟩] = 1 := by simp [circuitOdds]
        have hb1 : countTwoOne [⟨1, 1⟩] = 0 := by decide
        rw [hW1, hK1, hb1, pow_add, pow_one]
        simp only [Nat.mul_zero, Nat.add_zero]
        exact ⟨by nlinarith [hih.1], by nlinarith [hih.2]⟩
      · have hW2 : flatDefectWeight [⟨2, 1⟩] = 1 := by simp [flatDefectWeight, circuitOdds]
        have hK2 : circuitOdds [⟨2, 1⟩] = 2 := by simp [circuitOdds]
        have hb2 : countTwoOne [⟨2, 1⟩] = 1 := by decide
        rw [hW2, hK2, hb2, pow_add]
        simp only [Nat.mul_one]
        have h32 : (3 : ℕ) ^ 2 = 9 := by decide
        rw [h32]
        exact ⟨by nlinarith [hih.1, hband_p.1], by nlinarith [hih.2, hband_p.2]⟩
  obtain ⟨h1, h2⟩ := main w hw
  exact ⟨by linarith, by linarith⟩

/-- Helper: positive-side linear-form bound `2^S - 3^K ≥ ε * 3^K` when `3^K < 2^S`. -/
private theorem pos_side_exp_bound {S K : ℕ} {ε : ℝ}
    (hlt : 3 ^ K < 2 ^ S) (hgap : ε ≤ (S : ℝ) * Real.log 2 - K * Real.log 3) :
    ε * (3 : ℝ) ^ K ≤ ((2 ^ S - 3 ^ K : ℕ) : ℝ) := by
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hexp : Real.exp ((S : ℝ) * Real.log 2 - K * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hadd := Real.add_one_le_exp ((S : ℝ) * Real.log 2 - K * Real.log 3)
  rw [hexp] at hadd
  have h1 : ε ≤ (2 : ℝ) ^ S / (3 : ℝ) ^ K - 1 := by linarith
  have h2 : ε * (3 : ℝ) ^ K ≤ (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    have := mul_le_mul_of_nonneg_right h1 h3pos.le
    rw [sub_mul, div_mul_cancel₀ _ h3pos.ne', one_mul] at this
    exact this
  have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl
  rwa [hsub]

/-- Helper: negative-side linear-form bound `3^K - 2^S ≥ ε * 2^S` when `2^S < 3^K`. -/
private theorem neg_side_exp_bound_e {S K : ℕ} {ε : ℝ}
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

/-- Helper: if `w₁ = a ++ [c₂, c₁] ++ b` is `StripFlat` and `w₀ = a ++ [c₁, c₂] ++ b` with
`{c₁, c₂} = {(1,1), (2,1)}`, then EVERY prefix `p` of `w₀` obeys `9 * 2^{S(p)} ≤ 16 * 3^{K(p)}`. -/
private theorem one_swap_prefix_upper_bound {a b p q : List Circuit} {c₁ c₂ : Circuit}
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hpq : a ++ [c₁, c₂] ++ b = p ++ q) :
    9 * 2 ^ circuitSteps p ≤ 16 * 3 ^ circuitOdds p := by
  have h1 : a ++ ([c₁, c₂] ++ b) = p ++ q := by simpa [List.append_assoc] using hpq
  rcases List.append_eq_append_iff.mp h1 with ⟨r, hp_eq, htail⟩ | ⟨r, ha_eq, _⟩
  · cases r with
    | nil =>
      simp only [List.append_nil] at hp_eq
      subst hp_eq
      have hsp := (hsf.2 p ([c₂, c₁] ++ b) (by simp)).2
      omega
    | cons x r1 =>
      simp only [List.cons_append, List.cons.injEq] at htail
      rcases htail with ⟨rfl, htail1⟩
      cases r1 with
      | nil =>
        -- `p = a ++ [c₁]`!
        rw [hp_eq, odds_append, steps_append]
        have ha_sp := (hsf.2 a ([c₂, c₁] ++ b) (by simp)).2
        rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hK : circuitOdds [⟨1, 1⟩] = 1 := by simp [circuitOdds]
          have hS : circuitSteps [⟨1, 1⟩] = 2 := by simp [circuitSteps]
          rw [hK, hS, pow_add, pow_add]; norm_num; omega
        · have hK : circuitOdds [⟨2, 1⟩] = 2 := by simp [circuitOdds]
          have hS : circuitSteps [⟨2, 1⟩] = 3 := by simp [circuitSteps]
          rw [hK, hS, pow_add, pow_add]; norm_num; omega
      | cons y r2 =>
        simp only [List.cons_append, List.cons.injEq] at htail1
        rcases htail1 with ⟨rfl, hb_eq⟩
        -- `p = a ++ [c₁, c₂] ++ r2`, compare with prefix `p' = a ++ [c₂, c₁] ++ r2` of `w₁`!
        let p' := a ++ [c₂, c₁] ++ r2
        have hsp' := (hsf.2 p' q (by simp [p', hb_eq, List.append_assoc])).2
        have hK_eq : circuitOdds p = circuitOdds p' := by
          rw [hp_eq]; simp only [p', odds_append]; simp [circuitOdds]; omega
        have hS_eq : circuitSteps p = circuitSteps p' := by
          rw [hp_eq]; simp only [p', steps_append]; simp [circuitSteps]; omega
        rw [hK_eq, hS_eq]; omega
  · -- `a = p ++ r`, so `p` is a prefix of `a`, hence a prefix of `a ++ [c₂, c₁] ++ b`!
    have hsp := (hsf.2 p (r ++ [c₂, c₁] ++ b) (by rw [ha_eq]; simp [List.append_assoc])).2
    omega

/-- **Pillar 1a Flagship — Symmetric `D_Z(u) > 0` Size Obstruction on `StripFlat` 1-Swaps:**
For ANY `StripFlat` 1-swap neighbour `w₁ = a ++ [c₂, c₁] ++ b` of ANY positive-sign Christoffel
flat word `w₀ = u ++ v = a ++ [c₁, c₂] ++ b` (`3^{K(w₀)} < 2^{S(w₀)}`) — ZERO extra sign
hypothesis on `u` (since `D_Z(u) > 0` is automatic!) and ZERO cycle hypothesis:
1. Pure integer bound:
   `3 * (16 * countTwoOne w₁ - 8) * (2^{S(u)} - 3^{K(u)}) < (32 * countTwoOne u + 27) * 3^{K(u)}`.
2. Coupled with T13's `1/(82 K_u)` window (`K(u) ≤ 10^105`):
   `48 * countTwoOne w₁ < 82 * circuitOdds u * (32 * countTwoOne u + 27) + 24`.
3. Coupled with all-height Padé `1 / K_u^9` (ALL `K` to `∞`!):
   `48 * countTwoOne w₁ < 3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24`. -/
theorem strip_flat_one_swap_pos_Du_size_bound {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v)) :
    let w₁ := a ++ [c₂, c₁] ++ b
    3 * (16 * countTwoOne w₁ - 8) * (2 ^ circuitSteps u - 3 ^ circuitOdds u) <
        (32 * countTwoOne u + 27) * 3 ^ circuitOdds u ∧
      (circuitOdds u ≤ 10 ^ 105 →
        48 * countTwoOne w₁ < 82 * circuitOdds u * (32 * countTwoOne u + 27) + 24) ∧
      48 * countTwoOne w₁ < 3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24 := by
  intro w₁
  have ⟨hlt_u, hDu_pos⟩ := standardFlatPair_pos_Du huv hlt_w
  have ⟨hKu1, hSu2, _, _⟩ := standardPair_counts_ge huv
  have hfw0 := standardPair_flatWord huv
  have hfw_u := (Collatz.Wave15D.flat_append_iff.mp hfw0).1
  have hfw1 : FlatWord w₁ := hsf.1
  have hb1 : 1 ≤ countTwoOne w₁ := by
    unfold countTwoOne
    rw [List.countP_append, List.countP_append, List.countP_cons, List.countP_cons, List.countP_nil]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  have hK1 : circuitOdds w₁ = circuitOdds (u ++ v) := by
    rw [heq]; simp only [w₁, odds_append]; simp [circuitOdds]; omega
  have hS1 : circuitSteps w₁ = circuitSteps (u ++ v) := by
    rw [heq]; simp only [w₁, steps_append]; simp [circuitSteps]; omega
  -- Upper bound on `u`: every prefix of `u` obeys `9 * 2^S ≤ 16 * 3^K`, so `BandFlat 0 1 16 9 u`!
  have hu_band : BandFlat 0 1 16 9 u := by
    refine ⟨hfw_u, fun p q hpq => ⟨by simp, ?_⟩⟩
    exact one_swap_prefix_upper_bound hswap hsf (by rw [← heq, hpq, List.append_assoc])
  have hdu_ub_nat : 27 * (6 * flatDefectWeight u) ≤ 32 * countTwoOne u * 3 ^ circuitOdds u :=
    (bandFlat_defect_band hu_band).2
  have hdu_ub : 27 * defectZ u ≤ 32 * (countTwoOne u : ℤ) * 3 ^ circuitOdds u := by
    rw [flat_defectZ_eq_e hfw_u]; exact_mod_cast hdu_ub_nat
  -- Strip upper bound on `w₁` (hence on `u ++ v`): `3 * 2^S ≤ 4 * 3^K`, so `3 * cutDenZ (u ++ v) ≤ 3^K`!
  have hw_strip : 3 * 2 ^ circuitSteps (u ++ v) ≤ 4 * 3 ^ circuitOdds (u ++ v) := by
    have := (hsf.2 w₁ [] (by simp [w₁])).2
    rwa [hK1, hS1] at this
  have hDw_ub : 3 * cutDenZ (u ++ v) ≤ (3 : ℤ) ^ circuitOdds (u ++ v) := by
    unfold cutDenZ
    have : 3 * (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 4 * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      exact_mod_cast hw_strip
    linarith
  have hDw_pos : 0 < cutDenZ (u ++ v) := by
    unfold cutDenZ
    have : (3 : ℤ) ^ circuitOdds (u ++ v) < (2 : ℤ) ^ circuitSteps (u ++ v) := by exact_mod_cast hlt_w
    linarith
  have hdu_nn : 0 ≤ defectZ u := by rw [flat_defectZ_eq_e hfw_u]; positivity
  -- Lower bound on `defectZ w₁` from `strip_flat_defect_band`:
  have hbandZ : (16 : ℤ) * (countTwoOne w₁ : ℤ) * 3 ^ circuitOdds (u ++ v) < 27 * defectZ w₁ := by
    have h := (strip_flat_defect_band hsf).1 hb1
    rw [hK1] at h
    rw [flat_defectZ_eq_e hfw1]; exact_mod_cast h
  -- Prefix `a` of `w₁` obeys `3 * 2^{S(a)} ≤ 4 * 3^{K(a)}`:
  have ha_strip : 3 * 2 ^ circuitSteps a ≤ 4 * 3 ^ circuitOdds a :=
    (hsf.2 a ([c₂, c₁] ++ b) (by simp)).2
  have hKab : circuitOdds a + circuitOdds b + 3 = circuitOdds (u ++ v) := by
    rw [heq, odds_append, odds_append]
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [circuitOdds] <;> omega
  have hSaKb : 3 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * 27 ≤
      4 * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have h1 : 3 * (2 : ℤ) ^ circuitSteps a ≤ 4 * (3 : ℤ) ^ circuitOdds a := by exact_mod_cast ha_strip
    have h2 : (3 : ℤ) ^ circuitOdds (u ++ v) = (3 : ℤ) ^ circuitOdds a * 3 ^ circuitOdds b * 27 := by
      rw [← hKab, pow_add, pow_add]; norm_num
    rw [h2]
    have h3b : (0 : ℤ) ≤ 3 ^ circuitOdds b := by positivity
    nlinarith
  -- From `one_swap_exact_u_v_identities` (`u`-form):
  obtain ⟨hid_u, _⟩ := one_swap_exact_u_v_identities huv heq hswap
  have hsgn_cases : (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = -1 ∨
      (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = 1 := by split_ifs <;> simp
  have hsgn2 : (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) * (if c₁ = ⟨1, 1⟩ then (-1 : ℤ) else 1) = 1 := by
    split_ifs <;> norm_num
  have hkey_Z : defectZ w₁ * cutDenZ u - defectZ u * cutDenZ (u ++ v) ≤
      6 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u +
        6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) := by
    have hnn : 0 ≤ (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u := by positivity
    rcases hsgn_cases with hs | hs
    · rw [hs] at hid_u; linarith
    · rw [hs] at hid_u; linarith
  -- Clear denominators cleanly in ℤ:
  have h2Sw : (2 : ℤ) ^ circuitSteps (u ++ v) = 8 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) := by
    have ⟨_, hSu, _, hSv⟩ := standardPair_counts_ge huv
    have hSw3 : 3 ≤ circuitSteps (u ++ v) := by rw [steps_append]; omega
    have : circuitSteps (u ++ v) = 3 + (circuitSteps (u ++ v) - 3) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have h3Ku : (3 : ℤ) ^ circuitOdds u = 3 * (3 : ℤ) ^ (circuitOdds u - 1) := by
    have : circuitOdds u = 1 + (circuitOdds u - 1) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have h2Sw_ub : 3 * (2 : ℤ) ^ circuitSteps (u ++ v) ≤ 4 * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    exact_mod_cast hw_strip
  have hterm_u : 12 * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) ≤
      4 * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
    have heq1 : 12 * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) =
        3 * (2 : ℤ) ^ circuitSteps (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      rw [h2Sw, h3Ku]; ring
    rw [heq1]
    exact mul_le_mul_of_nonneg_right h2Sw_ub (by positivity)
  have hduDw : 81 * (defectZ u * cutDenZ (u ++ v)) ≤
      32 * (countTwoOne u : ℤ) * (3 : ℤ) ^ circuitOdds u * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have hmul := mul_le_mul hdu_ub hDw_ub (by positivity) (by positivity)
    linarith
  have hmain_Z :
      (3 * (16 * (countTwoOne w₁ : ℤ) - 8) * cutDenZ u) * (3 : ℤ) ^ circuitOdds (u ++ v) <
        ((32 * (countTwoOne u : ℤ) + 27) * (3 : ℤ) ^ circuitOdds u) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have hmul_band : 48 * (countTwoOne w₁ : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * cutDenZ u <
        81 * (defectZ w₁ * cutDenZ u) := by
      have := mul_lt_mul_of_pos_right hbandZ hDu_pos
      linarith
    have hmul_key := mul_le_mul_of_nonneg_left hkey_Z (by norm_num : (0 : ℤ) ≤ 81)
    have hmul_Sa : 81 * (6 * (2 : ℤ) ^ circuitSteps a * 3 ^ circuitOdds b * cutDenZ u) ≤
        24 * (3 : ℤ) ^ circuitOdds (u ++ v) * cutDenZ u := by
      have := mul_le_mul_of_nonneg_right hSaKb hDu_pos.le
      linarith
    have hmul_tu : 81 * (6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) ≤
        27 * (3 : ℤ) ^ circuitOdds (u ++ v) * (3 : ℤ) ^ circuitOdds u := by
      linarith
    linarith
  have hmain_Z2 : 3 * (16 * (countTwoOne w₁ : ℤ) - 8) * cutDenZ u <
      (32 * (countTwoOne u : ℤ) + 27) * (3 : ℤ) ^ circuitOdds u :=
    lt_of_mul_lt_mul_right hmain_Z (by positivity)
  have hDu_nat : cutDenZ u = ((2 ^ circuitSteps u - 3 ^ circuitOdds u : ℕ) : ℤ) := by
    unfold cutDenZ; rw [Nat.cast_sub hlt_u.le]; push_cast; rfl
  have h8_le : 8 ≤ 16 * countTwoOne w₁ := by omega
  have hmain_nat : 3 * (16 * countTwoOne w₁ - 8) * (2 ^ circuitSteps u - 3 ^ circuitOdds u) <
      (32 * countTwoOne u + 27) * 3 ^ circuitOdds u := by
    rw [hDu_nat] at hmain_Z2
    have hsub : ((16 * countTwoOne w₁ - 8 : ℕ) : ℤ) = 16 * (countTwoOne w₁ : ℤ) - 8 := by
      rw [Nat.cast_sub h8_le]; push_cast; rfl
    rw [← hsub] at hmain_Z2
    exact_mod_cast hmain_Z2
  have hmain_R : (3 * (16 * (countTwoOne w₁ : ℝ) - 8)) *
      ((2 ^ circuitSteps u - 3 ^ circuitOdds u : ℕ) : ℝ) <
      (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u := by
    have hsub : ((16 * countTwoOne w₁ - 8 : ℕ) : ℝ) = 16 * (countTwoOne w₁ : ℝ) - 8 := by
      rw [Nat.cast_sub h8_le]; push_cast; rfl
    have hr : (3 * ((16 * countTwoOne w₁ - 8 : ℕ) : ℝ)) *
        ((2 ^ circuitSteps u - 3 ^ circuitOdds u : ℕ) : ℝ) <
        (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u := by
      exact_mod_cast hmain_nat
    rwa [hsub] at hr
  have hgap_pos : (0 : ℝ) < (circuitSteps u : ℝ) * Real.log 2 - circuitOdds u * Real.log 3 := by
    have hltR : (3 : ℝ) ^ circuitOdds u < (2 : ℝ) ^ circuitSteps u := by exact_mod_cast hlt_u
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have habs_eq : |(circuitSteps u : ℝ) * Real.log 2 - (circuitOdds u : ℝ) * Real.log 3| =
      (circuitSteps u : ℝ) * Real.log 2 - circuitOdds u * Real.log 3 := abs_of_pos hgap_pos
  have hcoef_pos : (0 : ℝ) < 3 * (16 * (countTwoOne w₁ : ℝ) - 8) := by
    have : (1 : ℝ) ≤ countTwoOne w₁ := by exact_mod_cast hb1
    linarith
  refine ⟨hmain_nat, ?_, ?_⟩
  · -- T13 `1 / (82 K_u)` window (`K_u ≤ 10^105`):
    intro hKu_max
    have hwin := two_log_window_sharp_nat (circuitSteps u) (circuitOdds u) (by omega) hKu_max
    rw [habs_eq] at hwin
    have hexp := pos_side_exp_bound hlt_u hwin
    have hchain : (3 * (16 * (countTwoOne w₁ : ℝ) - 8)) *
        ((1 / (82 * (circuitOdds u : ℝ))) * (3 : ℝ) ^ circuitOdds u) <
        (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
    have hcancel : (3 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (82 * (circuitOdds u : ℝ))) <
        32 * (countTwoOne u : ℝ) + 27 := by
      have h1 : ((3 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (82 * (circuitOdds u : ℝ)))) *
          (3 : ℝ) ^ circuitOdds u < (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u := by
        linarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hKuR : (0 : ℝ) < 82 * (circuitOdds u : ℝ) := by
      have : (0 : ℝ) < circuitOdds u := by exact_mod_cast (show 0 < circuitOdds u by omega)
      positivity
    have hfin : 48 * (countTwoOne w₁ : ℝ) <
        82 * (circuitOdds u : ℝ) * (32 * (countTwoOne u : ℝ) + 27) + 24 := by
      have hm := mul_lt_mul_of_pos_right hcancel hKuR
      rw [mul_assoc, one_div_mul_cancel hKuR.ne', mul_one] at hm
      linarith
    exact_mod_cast hfin
  · -- All-height Padé `1 / K_u^9` for `K_u ≥ 2`, plus direct `K_u = 1` check:
    rcases (by omega : circuitOdds u = 1 ∨ 2 ≤ circuitOdds u) with hKu_eq1 | hKu2
    · -- When `K_u = 1`: `2^S_u - 3^1 ≥ 1` and `3^1 = 3`, so directly from `hmain_nat`!
      have h1 : 1 ≤ 2 ^ circuitSteps u - 3 ^ circuitOdds u := by omega
      have hle : 3 * (16 * countTwoOne w₁ - 8) ≤
          3 * (16 * countTwoOne w₁ - 8) * (2 ^ circuitSteps u - 3 ^ circuitOdds u) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hlt3 : 3 * (16 * countTwoOne w₁ - 8) < (32 * countTwoOne u + 27) * 3 := by
        have h31 : 3 ^ circuitOdds u = 3 := by rw [hKu_eq1]; decide
        have := lt_of_le_of_lt hle hmain_nat
        rwa [h31] at this
      rw [hKu_eq1]; simp only [one_pow, mul_one]; omega
    · have hpade := two_log_power_bound_nine_of_two_le (circuitSteps u) (circuitOdds u) hKu2
      rw [habs_eq] at hpade
      have hexp := pos_side_exp_bound hlt_u hpade
      have hchain : (3 * (16 * (countTwoOne w₁ : ℝ) - 8)) *
          ((1 / (circuitOdds u : ℝ) ^ 9) * (3 : ℝ) ^ circuitOdds u) <
          (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
      have hcancel : (3 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (circuitOdds u : ℝ) ^ 9) <
          32 * (countTwoOne u : ℝ) + 27 := by
        have h1 : ((3 * (16 * (countTwoOne w₁ : ℝ) - 8)) * (1 / (circuitOdds u : ℝ) ^ 9)) *
            (3 : ℝ) ^ circuitOdds u < (32 * (countTwoOne u : ℝ) + 27) * (3 : ℝ) ^ circuitOdds u := by
          linarith
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hKu9 : (0 : ℝ) < (circuitOdds u : ℝ) ^ 9 := by
        have : (0 : ℝ) < circuitOdds u := by exact_mod_cast (show 0 < circuitOdds u by omega)
        positivity
      have hfin : 48 * (countTwoOne w₁ : ℝ) <
          (32 * (countTwoOne u : ℝ) + 27) * (circuitOdds u : ℝ) ^ 9 + 24 := by
        have hm := mul_lt_mul_of_pos_right hcancel hKu9
        rw [mul_assoc, one_div_mul_cancel hKu9.ne', mul_one] at hm
        linarith
      have hnat : 48 * countTwoOne w₁ < (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24 := by
        exact_mod_cast hfin
      have h3le : (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 ≤
          3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 := by
        have : (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 * 1 ≤
            (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 * 3 :=
          Nat.mul_le_mul_left _ (by decide)
        linarith
      omega

/-- **All-`K` Exclusion of Unbalanced-`u` `StripFlat` 1-Swap Christoffel Neighbours (`D_Z(u) > 0`):**
Symmetric to Wave 17C's `strip_flat_one_swap_unbalanced_v_no_cycle`, with ZERO sign hypothesis
needed on `u`! -/
theorem strip_flat_one_swap_unbalanced_u_no_cycle {u v a b : List Circuit} {c₁ c₂ : Circuit}
    {x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hunbal : (circuitOdds u ≤ 10 ^ 105 ∧
        82 * circuitOdds u * (32 * countTwoOne u + 27) + 24 ≤ 48 * countTwoOne (a ++ [c₂, c₁] ++ b)) ∨
      3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24 ≤ 48 * countTwoOne (a ++ [c₂, c₁] ++ b))
    (hp : CircuitPath x (a ++ [c₂, c₁] ++ b) x) : False := by
  have hK1 : circuitOdds (a ++ [c₂, c₁] ++ b) = circuitOdds (u ++ v) := by
    rw [heq]; simp only [odds_append]; simp [circuitOdds]; omega
  have hS1 : circuitSteps (a ++ [c₂, c₁] ++ b) = circuitSteps (u ++ v) := by
    rw [heq]; simp only [steps_append]; simp [circuitSteps]; omega
  have hlt1 := closed_path_sign hp (by simp)
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK1, ← hS1]
  obtain ⟨_, h105, hpade⟩ := strip_flat_one_swap_pos_Du_size_bound huv heq hswap hsf hlt_w
  rcases hunbal with ⟨hmax, hle⟩ | hle
  · have := h105 hmax; omega
  · omega

/-- **Simultaneous Two-Sided Balance Forcing (`D_Z(u) > 0` AND `D_Z(v) < 0`):**
On ANY `StripFlat` 1-swap neighbour of a positive-sign Christoffel flat word `u ++ v` with
`2^{S(v)} < 3^{K(v)}`, BOTH `K(u)` AND `K(v)` are simultaneously bounded below in terms of
`b = countTwoOne w₁` — unconditionally excluding BOTH unbalanced regimes (tiny `K(u)` OR tiny
`K(v)`) for ALL `K → ∞`. -/
theorem strip_flat_one_swap_both_sides_balanced {u v a b : List Circuit} {c₁ c₂ : Circuit}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (heq : u ++ v = a ++ [c₁, c₂] ++ b)
    (hswap : (c₁ = ⟨1, 1⟩ ∧ c₂ = ⟨2, 1⟩) ∨ (c₁ = ⟨2, 1⟩ ∧ c₂ = ⟨1, 1⟩))
    (hsf : StripFlat (a ++ [c₂, c₁] ++ b))
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    let w₁ := a ++ [c₂, c₁] ++ b
    (circuitOdds u ≤ 10 ^ 105 →
      48 * countTwoOne w₁ < 82 * circuitOdds u * (32 * countTwoOne u + 27) + 24) ∧
    (circuitOdds v ≤ 10 ^ 105 →
      64 * countTwoOne w₁ < 2214 * circuitOdds v + 32) ∧
    48 * countTwoOne w₁ < 3 * (32 * countTwoOne u + 27) * (circuitOdds u) ^ 9 + 24 ∧
    64 * countTwoOne w₁ < 27 * (circuitOdds v) ^ 9 + 32 := by
  obtain ⟨_, hu105, huP⟩ := strip_flat_one_swap_pos_Du_size_bound huv heq hswap hsf hlt_w
  obtain ⟨_, hv105, hvP⟩ := strip_flat_one_swap_neg_Dv_size_bound huv heq hswap hsf hlt_w hlt_v
  exact ⟨hu105, hv105, huP, hvP⟩

end Pillar1SymmetricDu

/-! ## Section 2: Pillar 1b — Multi-Swap (`t`-Swap) Cocycle Identity, `q`-Pinning & All-`K` Obstructions -/

section Pillar1MultiSwap

/-- One adjacent `(1,1) ↔ (2,1)` swap record inside a flat word. -/
structure FlatSwapStep where
  pref : List Circuit
  suf : List Circuit
  c₁ : Circuit
  c₂ : Circuit

/-- Sign of a flat adjacent swap: `-1` for `(1,1)(2,1) → (2,1)(1,1)`, `+1` for `(2,1)(1,1) → (1,1)(2,1)`. -/
def FlatSwapStep.sgn (st : FlatSwapStep) : ℤ :=
  if st.c₁ = ⟨1, 1⟩ then -1 else 1

/-- Single adjacent `(1,1) ↔ (2,1)` swap transition `w ↦ w'`. -/
def IsFlatSwap (w w' : List Circuit) (st : FlatSwapStep) : Prop :=
  w = st.pref ++ [st.c₁, st.c₂] ++ st.suf ∧
  w' = st.pref ++ [st.c₂, st.c₁] ++ st.suf ∧
  ((st.c₁ = ⟨1, 1⟩ ∧ st.c₂ = ⟨2, 1⟩) ∨ (st.c₁ = ⟨2, 1⟩ ∧ st.c₂ = ⟨1, 1⟩))

/-- A finite sequential chain of `t = steps.length` adjacent flat swaps `w₀ →* w`. -/
inductive FlatSwapChain : List FlatSwapStep → List Circuit → List Circuit → Prop
  | nil (w : List Circuit) : FlatSwapChain [] w w
  | cons {st : FlatSwapStep} {rest : List FlatSwapStep} {w₀ w₁ w₂ : List Circuit} :
      IsFlatSwap w₀ w₁ st → FlatSwapChain rest w₁ w₂ → FlatSwapChain (st :: rest) w₀ w₂

/-- Linear cocycle swap sum `∑_{j=1}^t σ_j * 2^{S(a_j)} * 3^{K(b_j)}`. -/
def swapSum : List FlatSwapStep → ℤ
  | [] => 0
  | st :: rest => st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf + swapSum rest

/-- Upper prefix bound `u_d * 2^{S(pref)} ≤ u_n * 3^{K(pref)}` on every swap prefix in a chain. -/
def BandSwapPrefixes (u_n u_d : ℕ) (steps : List FlatSwapStep) : Prop :=
  ∀ st ∈ steps, u_d * 2 ^ circuitSteps st.pref ≤ u_n * 3 ^ circuitOdds st.pref

/-- **Multi-Swap Invariants:**
Any `t`-swap chain preserves `FlatWord`, `circuitOdds`, `circuitSteps`, `countTwoOne`, and `cutDenZ`. -/
theorem multi_swap_invariants {steps : List FlatSwapStep} {w₀ w : List Circuit}
    (hch : FlatSwapChain steps w₀ w) :
    (FlatWord w₀ → FlatWord w) ∧
    circuitOdds w = circuitOdds w₀ ∧
    circuitSteps w = circuitSteps w₀ ∧
    countTwoOne w = countTwoOne w₀ ∧
    cutDenZ w = cutDenZ w₀ := by
  induction hch with
  | nil _ => exact ⟨id, rfl, rfl, rfl, rfl⟩
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    rcases hstep with ⟨hw₀, hw₁, hsw⟩
    have hfw1 : FlatWord w₀ → FlatWord w₁ := by
      intro hfw c hc
      rw [hw₁] at hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (ha | rfl | rfl) | hb
      · exact hfw c (by rw [hw₀]; simp [ha])
      · rcases hsw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
      · rcases hsw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
      · exact hfw c (by rw [hw₀]; simp [hb])
    have hK : circuitOdds w₁ = circuitOdds w₀ := by
      rw [hw₀, hw₁]; simp only [odds_append]; simp [circuitOdds]; omega
    have hS : circuitSteps w₁ = circuitSteps w₀ := by
      rw [hw₀, hw₁]; simp only [steps_append]; simp [circuitSteps]; omega
    have hb : countTwoOne w₁ = countTwoOne w₀ := by
      rw [hw₀, hw₁]; unfold countTwoOne
      simp only [List.countP_append, List.countP_cons, List.countP_nil]; omega
    have hD : cutDenZ w₁ = cutDenZ w₀ := by unfold cutDenZ; rw [hK, hS]
    exact ⟨fun h => ih.1 (hfw1 h), ih.2.1.trans hK, ih.2.2.1.trans hS,
      ih.2.2.2.1.trans hb, ih.2.2.2.2.trans hD⟩

/-- **Exact Multi-Swap (`t`-Swap) Cocycle Jump Identity:**
For ANY chain `steps` of `t` adjacent `(1,1) ↔ (2,1)` swaps taking `w₀` to `w`:
`defectZ w = defectZ w₀ + 6 * swapSum steps`. -/
theorem multi_swap_defectZ_jump {steps : List FlatSwapStep} {w₀ w : List Circuit}
    (hch : FlatSwapChain steps w₀ w) :
    defectZ w = defectZ w₀ + 6 * swapSum steps := by
  induction hch with
  | nil _ => simp [swapSum]
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    rcases hstep with ⟨hw₀, hw₁, hsw⟩
    have hjump := defectZ_adjacent_swap st.pref st.suf st.c₁ st.c₂
    rw [← hw₀, ← hw₁] at hjump
    have hdet12 : cocycleDet [⟨1, 1⟩] [⟨2, 1⟩] = -6 := by decide
    have hcd : cocycleDet [st.c₁] [st.c₂] = 6 * st.sgn := by
      rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [FlatSwapStep.sgn, h1, h2, ↓reduceIte, hdet12]; ring
      · simp only [FlatSwapStep.sgn, h1, h2, show (⟨2, 1⟩ : Circuit) ≠ ⟨1, 1⟩ by decide, ↓reduceIte]
        rw [cocycleDet_skew, hdet12]; ring
    rw [hcd] at hjump
    simp only [swapSum]
    linarith

/-- **Exact `u`-Form & `v`-Form Identities for Arbitrary `t`-Swap Christoffel Perturbations:**
Generalizes `one_swap_exact_u_v_identities` to ANY `FlatSwapChain steps (u ++ v) w`. -/
theorem multi_swap_exact_u_v_identities {u v w : List Circuit} {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w) :
    defectZ w * cutDenZ u - defectZ u * cutDenZ (u ++ v) =
      6 * (swapSum steps * cutDenZ u +
        (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) ∧
    defectZ w * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      6 * (swapSum steps * cutDenZ v -
        (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1)) := by
  have hjump := multi_swap_defectZ_jump hch
  have hdu : defectZ u * cutDenZ (u ++ v) - defectZ (u ++ v) * cutDenZ u =
      -6 * (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * (3 : ℤ) ^ (circuitOdds u - 1) :=
    standardFlatPair_det_u_exact huv
  have hdv : defectZ (u ++ v) * cutDenZ v - defectZ v * cutDenZ (u ++ v) =
      -6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) :=
    standardFlatPair_det_v_exact huv
  exact ⟨by linear_combination cutDenZ u * hjump - hdu,
         by linear_combination cutDenZ v * hjump + hdv⟩

/-- Helper: `⟨2, 1⟩ ∈ v` for every `StandardPair [⟨1,1⟩] [⟨2,1⟩] u v`. -/
private theorem mem_two_one_right_sp {u v : List Circuit}
    (h : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v) : (⟨2, 1⟩ : Circuit) ∈ v := by
  induction h with
  | base => simp
  | left _ ih => exact List.mem_append.mpr (Or.inr ih)
  | right _ ih => exact ih

private theorem flatDefectWeight_pos_of_mem {v : List Circuit}
    (hfv : FlatWord v) (hmem : (⟨2, 1⟩ : Circuit) ∈ v) : 0 < flatDefectWeight v := by
  induction v with
  | nil => simp at hmem
  | cons c rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [flatDefectWeight]
    · rcases hfv c (by simp) with rfl | rfl
      · simp [flatDefectWeight]; exact ih (fun c' hc' => hfv c' (by simp [hc'])) hrest
      · simp [flatDefectWeight]

/-- **Pillar 1b Flagship — Exact Multi-Swap (`t`-Swap) Cycle `q`-Pinning:**
Generalizes `one_swap_cycle_q_pinning` to ANY `t`-swap perturbation `w` of `w₀ = u ++ v`!
If `w` carries a Collatz cycle `CircuitPath x w x` with `D = cutDenZ (u ++ v)`:
1. `D ∣ (swapSum steps * cutDenZ u + 2^{S(w₀)-3} * 3^{K(u)-1})` with exact quotient `q_u`
   pinned by `6 * q_u = (x - 1) * cutDenZ u - defectZ u`.
2. `D ∣ (swapSum steps * cutDenZ v - 2^{S(v)-3} * 3^{K(w₀)-1})` with exact quotient `q_v`
   pinned by `6 * q_v = (x - 1) * cutDenZ v - defectZ v`.
3. Whenever `cutDenZ v < 0`, `q_v ≠ 0` and `(x - 1) * (-cutDenZ v) ≤ 6 * |q_v|`.
4. Whenever `defectZ u < (x - 1) * cutDenZ u`, `0 < q_u` (so `q_u ≠ 0`). -/
theorem multi_swap_cycle_q_pinning {u v w : List Circuit} {steps : List FlatSwapStep} {x : ℕ}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hp : CircuitPath x w x) :
    let D : ℤ := cutDenZ (u ++ v)
    ∃ q_u q_v : ℤ,
      swapSum steps * cutDenZ u +
        (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1) = q_u * D ∧
      swapSum steps * cutDenZ v -
        (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1) = q_v * D ∧
      6 * q_u = ((x : ℤ) - 1) * cutDenZ u - defectZ u ∧
      6 * q_v = ((x : ℤ) - 1) * cutDenZ v - defectZ v ∧
      (cutDenZ v < 0 → q_v ≠ 0 ∧ ((x : ℤ) - 1) * (-cutDenZ v) ≤ 6 * |q_v|) ∧
      (defectZ u < ((x : ℤ) - 1) * cutDenZ u → 0 < q_u) := by
  intro D
  have ⟨hfw_imp, hK_eq, hS_eq, _, _⟩ := multi_swap_invariants hch
  have hfw0 := standardPair_flatWord huv
  have hfw := hfw_imp hfw0
  have hfw_u_v := Collatz.Wave15D.flat_append_iff.mp hfw0
  have ⟨hKu, hSu, _, _⟩ := standardPair_counts_ge huv
  have hne : w ≠ [] := by
    intro hnil; rw [hnil] at hK_eq
    have : circuitOdds (u ++ v) = 0 := hK_eq.symm
    rw [odds_append] at this; omega
  have hlt1 := closed_path_sign hp hne
  have hlt : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK_eq, ← hS_eq]
  have hDcast : (cutDen w : ℤ) = D := by
    unfold cutDen D cutDenZ
    rw [hK_eq, hS_eq, Nat.cast_sub hlt.le]; push_cast; rfl
  have hdef_cyc := cycle_defect hp hne
  rw [hDcast] at hdef_cyc
  obtain ⟨hid_u, hid_v⟩ := multi_swap_exact_u_v_identities huv hch
  have hdef_u_6 : 6 ∣ defectZ u := by rw [flat_defectZ_eq_e hfw_u_v.1]; exact dvd_mul_right _ _
  have hdef_v_6 : 6 ∣ defectZ v := by rw [flat_defectZ_eq_e hfw_u_v.2]; exact dvd_mul_right _ _
  have hdef_w_6 : 6 ∣ defectZ w := by rw [flat_defectZ_eq_e hfw]; exact dvd_mul_right _ _
  have hx_ge1_nat : 1 ≤ x := by
    cases hw_eq : w with
    | nil => exact absurd hw_eq hne
    | cons c rest =>
      rw [hw_eq] at hp
      cases hp with
      | cons fc _ =>
        obtain ⟨hk, -, h2k, -⟩ := circuit_fits_rise_bound fc
        have : 2 ≤ x + 1 := (Nat.pow_le_pow_right (by decide) hk).trans h2k
        omega
  have hcop6 : IsCoprime (6 : ℤ) D := by
    have hKpos : 0 < circuitOdds (u ++ v) := by rw [odds_append]; omega
    have hSpos : 0 < circuitSteps (u ++ v) := by rw [steps_append]; omega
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
    have : IsCoprime D 6 := by simpa using h2.mul_right h3
    exact this.symm
  have hx6 : (6 : ℤ) ∣ (x : ℤ) - 1 := by
    have : (6 : ℤ) ∣ D * ((x : ℤ) - 1) := by rw [hdef_cyc]; exact hdef_w_6
    exact hcop6.dvd_of_dvd_mul_left this
  obtain ⟨qu, hqu⟩ : 6 ∣ ((x : ℤ) - 1) * cutDenZ u - defectZ u :=
    dvd_sub (dvd_mul_of_dvd_left hx6 _) hdef_u_6
  obtain ⟨qv, hqv⟩ : 6 ∣ ((x : ℤ) - 1) * cutDenZ v - defectZ v :=
    dvd_sub (dvd_mul_of_dvd_left hx6 _) hdef_v_6
  refine ⟨qu, qv, ?_, ?_, hqu.symm, hqv.symm, ?_, ?_⟩
  · have hmul : 6 * (swapSum steps * cutDenZ u +
        (2 : ℤ) ^ (circuitSteps (u ++ v) - 3) * 3 ^ (circuitOdds u - 1)) = 6 * (qu * D) := by
      calc _ = defectZ w * cutDenZ u - defectZ u * D := hid_u.symm
        _ = D * ((x : ℤ) - 1) * cutDenZ u - defectZ u * D := by rw [← hdef_cyc]
        _ = D * (((x : ℤ) - 1) * cutDenZ u - defectZ u) := by ring
        _ = D * (6 * qu) := by rw [hqu]
        _ = 6 * (qu * D) := by ring
    exact mul_left_cancel₀ (by norm_num) hmul
  · have hmul : 6 * (swapSum steps * cutDenZ v -
        (2 : ℤ) ^ (circuitSteps v - 3) * 3 ^ (circuitOdds (u ++ v) - 1)) = 6 * (qv * D) := by
      calc _ = defectZ w * cutDenZ v - defectZ v * D := hid_v.symm
        _ = D * ((x : ℤ) - 1) * cutDenZ v - defectZ v * D := by rw [← hdef_cyc]
        _ = D * (((x : ℤ) - 1) * cutDenZ v - defectZ v) := by ring
        _ = D * (6 * qv) := by rw [hqv]
        _ = 6 * (qv * D) := by ring
    exact mul_left_cancel₀ (by norm_num) hmul
  · intro hDv_neg
    have hv_def_pos : 0 < defectZ v := by
      rw [flat_defectZ_eq_e hfw_u_v.2]
      have := flatDefectWeight_pos_of_mem hfw_u_v.2 (mem_two_one_right_sp huv)
      omega
    have hx_ge1 : (1 : ℤ) ≤ (x : ℤ) := by omega
    have hqv_neg : 6 * qv < 0 := by
      have hmul_np : ((x : ℤ) - 1) * cutDenZ v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hDv_neg.le
      linarith
    have h6abs : 6 * |qv| = ((x : ℤ) - 1) * (-cutDenZ v) + defectZ v := by
      rw [abs_of_neg (by omega : qv < 0)]; linarith
    refine ⟨by omega, by linarith⟩
  · intro hlt_u; omega

/-- Helper: bound `|swapSum steps|` under `BandSwapPrefixes u_n u_d steps`! -/
private theorem swapSum_band_bound {u_n u_d : ℕ} {steps : List FlatSwapStep} {w₀ w : List Circuit}
    (hch : FlatSwapChain steps w₀ w) (hpref : BandSwapPrefixes u_n u_d steps) :
    27 * (u_d : ℤ) * |swapSum steps| ≤ (u_n : ℤ) * (steps.length : ℤ) * (3 : ℤ) ^ circuitOdds w₀ := by
  induction hch with
  | nil _ => simp [swapSum]
  | @cons st rest w₀ w₁ w₂ hstep hrest ih =>
    have hst_pref : u_d * 2 ^ circuitSteps st.pref ≤ u_n * 3 ^ circuitOdds st.pref :=
      hpref st (by simp)
    have hih := ih (fun s hs => hpref s (by simp [hs]))
    have hK_eq : circuitOdds w₁ = circuitOdds w₀ := by
      rcases hstep with ⟨hw₀, hw₁, _⟩
      rw [hw₀, hw₁]; simp only [odds_append]; simp [circuitOdds]; omega
    rw [hK_eq] at hih
    have hKab : circuitOdds st.pref + circuitOdds st.suf + 3 = circuitOdds w₀ := by
      rcases hstep with ⟨hw₀, _, hsw⟩
      rw [hw₀, odds_append, odds_append]
      rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp [circuitOdds] <;> omega
    have hterm : 27 * (u_d : ℤ) * |st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf| ≤
        (u_n : ℤ) * (3 : ℤ) ^ circuitOdds w₀ := by
      have habs_s : |st.sgn| = 1 := by unfold FlatSwapStep.sgn; split_ifs <;> norm_num
      have habs : |st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf| =
          (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf := by
        rw [abs_mul, abs_mul, habs_s, one_mul,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      rw [habs]
      have h1 : (u_d : ℤ) * (2 : ℤ) ^ circuitSteps st.pref ≤ (u_n : ℤ) * (3 : ℤ) ^ circuitOdds st.pref := by
        exact_mod_cast hst_pref
      have h2 : (3 : ℤ) ^ circuitOdds w₀ = (3 : ℤ) ^ circuitOdds st.pref * 3 ^ circuitOdds st.suf * 27 := by
        rw [← hKab, pow_add, pow_add]; norm_num
      rw [h2]
      have h3s : (0 : ℤ) ≤ 3 ^ circuitOdds st.suf := by positivity
      nlinarith
    simp only [swapSum, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htri := abs_add_le (st.sgn * (2 : ℤ) ^ circuitSteps st.pref * 3 ^ circuitOdds st.suf) (swapSum rest)
    have hud_nn : (0 : ℤ) ≤ 27 * (u_d : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left htri hud_nn
    linarith

/-- **Pillar 1b Flagship — General `BandFlat` Multi-Swap (`t`-Swap) All-`K` Obstruction (`D_Z(v) < 0`):**
For ANY `t`-swap chain `FlatSwapChain steps (u ++ v) w` (`t = steps.length`) landing in
`BandFlat l_n l_d u_n u_d w` (`0 < l_d`, `0 < u_d`) with `BandSwapPrefixes u_n u_d steps`,
`3^{K(u ++ v)} < 2^{S(u ++ v)}`, and `2^{S(v)} < 3^{K(v)}`:
1. Exact integer inequality (ALL `K` to `∞`, ZERO cycle hypothesis):
   `(24 * l_n * u_d * b - 8 * u_n * l_d * t) * (3^{K(v)} - 2^{S(v)}) ≤ 9 * l_d * u_d * 2^{S(v)}`.
2. Coupled with T13 (`K(v) ≤ 10^105`):
   `24 * l_n * u_d * b ≤ 738 * l_d * u_d * K(v) + 8 * u_n * l_d * t`.
3. Coupled with Padé (`ALL K → ∞`):
   `24 * l_n * u_d * b ≤ 9 * l_d * u_d * K(v)^9 + 8 * u_n * l_d * t`.
Remarkably, the swap count `t` enters ADDITIVELY (`+ 8 u_n l_d t`), not multiplicatively! -/
theorem band_flat_multi_swap_neg_Dv_size_bound {l_n l_d u_n u_d : ℕ}
    (hld : 0 < l_d) (hud : 0 < u_d)
    {u v w : List Circuit} {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hbf : BandFlat l_n l_d u_n u_d w)
    (hpref : BandSwapPrefixes u_n u_d steps)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (24 * (l_n : ℤ) * (u_d : ℤ) * (countTwoOne w : ℤ) -
        8 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) *
      ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) ≤
        9 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v ∧
    (circuitOdds v ≤ 10 ^ 105 →
      24 * l_n * u_d * countTwoOne w ≤ 738 * l_d * u_d * circuitOdds v + 8 * u_n * l_d * steps.length) ∧
    24 * l_n * u_d * countTwoOne w ≤ 9 * l_d * u_d * (circuitOdds v) ^ 9 + 8 * u_n * l_d * steps.length := by
  have ⟨_, hK_eq, _, _, _⟩ := multi_swap_invariants hch
  have ⟨hKu1, _, hKv2, hSv3⟩ := standardPair_counts_ge huv
  have hfw0 := standardPair_flatWord huv
  have hfw_v := (Collatz.Wave15D.flat_append_iff.mp hfw0).2
  have hdv_nn : 0 ≤ defectZ v := by rw [flat_defectZ_eq_e hfw_v]; positivity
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
  -- Lower bound on `defectZ w` from `bandFlat_defect_band`:
  have hband_Z : 2 * (l_n : ℤ) * (countTwoOne w : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      3 * (l_d : ℤ) * defectZ w := by
    have h := (bandFlat_defect_band hbf).1
    rw [hK_eq] at h
    rw [flat_defectZ_eq_e hbf.1]; exact_mod_cast h
  -- Exact `v`-identity from `multi_swap_exact_u_v_identities`:
  obtain ⟨_, hid_v⟩ := multi_swap_exact_u_v_identities huv hch
  have hkey_Z : defectZ w * (-cutDenZ v) ≤
      6 * |swapSum steps| * (-cutDenZ v) +
        6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) := by
    have h1 : defectZ w * (-cutDenZ v) + defectZ v * cutDenZ (u ++ v) =
        6 * swapSum steps * (-cutDenZ v) +
        6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) := by
      linear_combination -hid_v
    have hdvD : 0 ≤ defectZ v * cutDenZ (u ++ v) := mul_nonneg hdv_nn hDw_pos.le
    have habs : swapSum steps * (-cutDenZ v) ≤ |swapSum steps| * (-cutDenZ v) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hDv_pos.le
    linarith
  have hswap_ub := swapSum_band_bound hch hpref
  have h2Sv : (2 : ℤ) ^ circuitSteps v = 8 * (2 : ℤ) ^ (circuitSteps v - 3) := by
    have : circuitSteps v = 3 + (circuitSteps v - 3) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have h3Kw : (3 : ℤ) ^ circuitOdds (u ++ v) = 3 * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1) := by
    have hKw1 : 1 ≤ circuitOdds (u ++ v) := by rw [odds_append]; omega
    have : circuitOdds (u ++ v) = 1 + (circuitOdds (u ++ v) - 1) := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  -- Multiply by `36 * l_d * u_d`:
  have hmain_Z :
      ((24 * (l_n : ℤ) * (u_d : ℤ) * (countTwoOne w : ℤ) -
          8 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) * (-cutDenZ v)) *
        (3 : ℤ) ^ circuitOdds (u ++ v) ≤
      (9 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v) * (3 : ℤ) ^ circuitOdds (u ++ v) := by
    have h1 : 24 * (l_n : ℤ) * (u_d : ℤ) * (countTwoOne w : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) ≤
        36 * (l_d : ℤ) * (u_d : ℤ) * (defectZ w * (-cutDenZ v)) := by
      have hm := mul_le_mul_of_nonneg_right hband_Z (by positivity : (0 : ℤ) ≤ 12 * (u_d : ℤ) * (-cutDenZ v))
      linarith
    have h2 : 36 * (l_d : ℤ) * (u_d : ℤ) * (defectZ w * (-cutDenZ v)) ≤
        36 * (l_d : ℤ) * (u_d : ℤ) * (6 * |swapSum steps| * (-cutDenZ v) +
          6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1)) :=
      mul_le_mul_of_nonneg_left hkey_Z (by positivity)
    have h3 : 36 * (l_d : ℤ) * (u_d : ℤ) * (6 * |swapSum steps| * (-cutDenZ v)) ≤
        8 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ) * (3 : ℤ) ^ circuitOdds (u ++ v) * (-cutDenZ v) := by
      have hm := mul_le_mul_of_nonneg_right hswap_ub (by positivity : (0 : ℤ) ≤ 8 * (l_d : ℤ) * (-cutDenZ v))
      linarith
    have h4 : 36 * (l_d : ℤ) * (u_d : ℤ) *
        (6 * (2 : ℤ) ^ (circuitSteps v - 3) * (3 : ℤ) ^ (circuitOdds (u ++ v) - 1)) =
        9 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v * (3 : ℤ) ^ circuitOdds (u ++ v) := by
      rw [h2Sv, h3Kw]; ring
    linarith
  have hmain_Z2 : (24 * (l_n : ℤ) * (u_d : ℤ) * (countTwoOne w : ℤ) -
      8 * (u_n : ℤ) * (l_d : ℤ) * (steps.length : ℤ)) * (-cutDenZ v) ≤
      9 * (l_d : ℤ) * (u_d : ℤ) * (2 : ℤ) ^ circuitSteps v :=
    le_of_mul_le_mul_right hmain_Z (by positivity)
  rw [hDv_abs] at hmain_Z2
  have hgap_pos : (0 : ℝ) < (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
    have hltR : (2 : ℝ) ^ circuitSteps v < (3 : ℝ) ^ circuitOdds v := by exact_mod_cast hlt_v
    have hlog := Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have habs_eq : |(circuitSteps v : ℝ) * Real.log 2 - (circuitOdds v : ℝ) * Real.log 3| =
      (circuitOdds v : ℝ) * Real.log 3 - circuitSteps v * Real.log 2 := by
    rw [abs_of_neg (by linarith)]; ring
  have hmain_R : (24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
      8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
      ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℝ) ≤
      9 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v := by
    have hsub : ((3 ^ circuitOdds v - 2 ^ circuitSteps v : ℕ) : ℤ) =
        (3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v := by
      rw [Nat.cast_sub hlt_v.le]; push_cast; rfl
    rw [← hsub] at hmain_Z2
    exact_mod_cast hmain_Z2
  refine ⟨hmain_Z2, ?_, ?_⟩
  · intro hKv_max
    by_cases hneg : 24 * l_n * u_d * countTwoOne w ≤ 8 * u_n * l_d * steps.length
    · omega
    · have hcoef_pos : (0 : ℝ) < 24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
          8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
        have hlt_n : 8 * u_n * l_d * steps.length < 24 * l_n * u_d * countTwoOne w := by omega
        have hlt_R : (8 * u_n * l_d * steps.length : ℝ) < (24 * l_n * u_d * countTwoOne w : ℝ) := by
          exact_mod_cast hlt_n
        linarith
      have hwin := two_log_window_sharp_nat (circuitSteps v) (circuitOdds v) (by omega) hKv_max
      rw [habs_eq] at hwin
      have hexp := neg_side_exp_bound_e hlt_v hwin
      have hchain : (24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            ((1 / (82 * (circuitOdds v : ℝ))) * (2 : ℝ) ^ circuitSteps v) ≤
            9 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v :=
        le_trans (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
      have hcancel : (24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (82 * (circuitOdds v : ℝ))) ≤ 9 * (l_d : ℝ) * (u_d : ℝ) := by
        have h1 : ((24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (82 * (circuitOdds v : ℝ)))) * (2 : ℝ) ^ circuitSteps v ≤
            (9 * (l_d : ℝ) * (u_d : ℝ)) * (2 : ℝ) ^ circuitSteps v := by linarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      have hKvR : (0 : ℝ) < 82 * (circuitOdds v : ℝ) := by
        have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
        positivity
      have hfin : 24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) ≤
          738 * (l_d : ℝ) * (u_d : ℝ) * (circuitOdds v : ℝ) +
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hcancel hKvR.le
        rw [mul_assoc, one_div_mul_cancel hKvR.ne', mul_one] at hm
        linarith
      exact_mod_cast hfin
  · by_cases hneg : 24 * l_n * u_d * countTwoOne w ≤ 8 * u_n * l_d * steps.length
    · omega
    · have hcoef_pos : (0 : ℝ) < 24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
          8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
        have hlt_n : 8 * u_n * l_d * steps.length < 24 * l_n * u_d * countTwoOne w := by omega
        have hlt_R : (8 * u_n * l_d * steps.length : ℝ) < (24 * l_n * u_d * countTwoOne w : ℝ) := by
          exact_mod_cast hlt_n
        linarith
      have hpade := two_log_power_bound_nine_of_two_le (circuitSteps v) (circuitOdds v) hKv2
      rw [habs_eq] at hpade
      have hexp := neg_side_exp_bound_e hlt_v hpade
      have hchain : (24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            ((1 / (circuitOdds v : ℝ) ^ 9) * (2 : ℝ) ^ circuitSteps v) ≤
            9 * (l_d : ℝ) * (u_d : ℝ) * (2 : ℝ) ^ circuitSteps v :=
        le_trans (mul_le_mul_of_nonneg_left hexp hcoef_pos.le) hmain_R
      have hcancel : (24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (circuitOdds v : ℝ) ^ 9) ≤ 9 * (l_d : ℝ) * (u_d : ℝ) := by
        have h1 : ((24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) -
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ)) *
            (1 / (circuitOdds v : ℝ) ^ 9)) * (2 : ℝ) ^ circuitSteps v ≤
            (9 * (l_d : ℝ) * (u_d : ℝ)) * (2 : ℝ) ^ circuitSteps v := by linarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      have hKv9 : (0 : ℝ) < (circuitOdds v : ℝ) ^ 9 := by
        have : (0 : ℝ) < circuitOdds v := by exact_mod_cast (show 0 < circuitOdds v by omega)
        positivity
      have hfin : 24 * (l_n : ℝ) * (u_d : ℝ) * (countTwoOne w : ℝ) ≤
          9 * (l_d : ℝ) * (u_d : ℝ) * (circuitOdds v : ℝ) ^ 9 +
            8 * (u_n : ℝ) * (l_d : ℝ) * (steps.length : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hcancel hKv9.le
        rw [mul_assoc, one_div_mul_cancel hKv9.ne', mul_one] at hm
        linarith
      exact_mod_cast hfin

/-- **Specialization to `StripFlat` (`l_n/l_d = 8/9, u_n/u_d = 4/3`) — Exact `t`-Swap Size Bound:**
Generalizes Wave 17C's `strip_flat_one_swap_neg_Dv_size_bound` to arbitrary `t = steps.length`:
- `4 * (16 b - 8 t) * (3^{K(v)} - 2^{S(v)}) ≤ 27 * 2^{S(v)}`
- `K(v) ≤ 10^{105} → 64 b ≤ 2214 K(v) + 32 t`
- ALL `K → ∞`: `64 b ≤ 27 K(v)^9 + 32 t`. -/
theorem strip_flat_multi_swap_neg_Dv_size_bound {u v w : List Circuit} {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hsf : StripFlat w)
    (hpref : BandSwapPrefixes 4 3 steps)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    4 * (16 * (countTwoOne w : ℤ) - 8 * (steps.length : ℤ)) *
      ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) ≤ 27 * (2 : ℤ) ^ circuitSteps v ∧
    (circuitOdds v ≤ 10 ^ 105 → 64 * countTwoOne w ≤ 2214 * circuitOdds v + 32 * steps.length) ∧
    64 * countTwoOne w ≤ 27 * (circuitOdds v) ^ 9 + 32 * steps.length := by
  obtain ⟨h1, h2, h3⟩ := band_flat_multi_swap_neg_Dv_size_bound (l_n := 8) (l_d := 9) (u_n := 4) (u_d := 3)
    (by decide) (by decide) huv hch (bandFlat_of_stripFlat hsf) hpref hlt_w hlt_v
  push_cast at h1
  refine ⟨by linarith, fun hmax => ?_, by omega⟩
  have := h2 hmax; omega

/-- **All-`K` Exclusion of Unbalanced `StripFlat` `t`-Swap Perturbations (`D_Z(v) < 0`):** -/
theorem strip_flat_multi_swap_unbalanced_v_no_cycle {u v w : List Circuit} {steps : List FlatSwapStep}
    {x : ℕ} (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hsf : StripFlat w)
    (hpref : BandSwapPrefixes 4 3 steps)
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v)
    (hunbal : (circuitOdds v ≤ 10 ^ 105 ∧
        2214 * circuitOdds v + 32 * steps.length < 64 * countTwoOne w) ∨
      27 * (circuitOdds v) ^ 9 + 32 * steps.length < 64 * countTwoOne w)
    (hp : CircuitPath x w x) : False := by
  have ⟨_, hK_eq, hS_eq, _, _⟩ := multi_swap_invariants hch
  have ⟨hKu, _, _, _⟩ := standardPair_counts_ge huv
  have hne : w ≠ [] := by
    intro hnil; rw [hnil] at hK_eq
    have : circuitOdds (u ++ v) = 0 := hK_eq.symm
    rw [odds_append] at this; omega
  have hlt1 := closed_path_sign hp hne
  have hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v) := by rwa [← hK_eq, ← hS_eq]
  obtain ⟨_, h105, hpade⟩ := strip_flat_multi_swap_neg_Dv_size_bound huv hch hsf hpref hlt_w hlt_v
  rcases hunbal with ⟨hmax, hlt⟩ | hlt
  · have := h105 hmax; omega
  · omega

/-- **Specialization to `[8/9, 3/2]` (`BandFlat 8 9 3 2`) — The Exponentially Populated Corridor (`2^a` Words):**
Every positive-sign Christoffel flat word along `log₂ 3` and ALL `2^a` (`log₂/m → 0.2905`) of its
disjoint `(1,1)(2,1)` swap neighbours lie inside `BandFlat 8 9 3 2`, where `t`-swap chains obey:
- `(64 b - 36 t) * (3^{K(v)} - 2^{S(v)}) ≤ 27 * 2^{S(v)}`
- `K(v) ≤ 10^{105} → 64 b ≤ 2214 K(v) + 36 t`
- ALL `K → ∞`: `64 b ≤ 27 K(v)^9 + 36 t`. -/
theorem wide_band_multi_swap_neg_Dv_size_bound {u v w : List Circuit} {steps : List FlatSwapStep}
    (huv : StandardPair [⟨1, 1⟩] [⟨2, 1⟩] u v)
    (hch : FlatSwapChain steps (u ++ v) w)
    (hbf : BandFlat 8 9 3 2 w)
    (hpref : BandSwapPrefixes 3 2 steps)
    (hlt_w : 3 ^ circuitOdds (u ++ v) < 2 ^ circuitSteps (u ++ v))
    (hlt_v : 2 ^ circuitSteps v < 3 ^ circuitOdds v) :
    (64 * (countTwoOne w : ℤ) - 36 * (steps.length : ℤ)) *
      ((3 : ℤ) ^ circuitOdds v - 2 ^ circuitSteps v) ≤ 27 * (2 : ℤ) ^ circuitSteps v ∧
    (circuitOdds v ≤ 10 ^ 105 → 64 * countTwoOne w ≤ 2214 * circuitOdds v + 36 * steps.length) ∧
    64 * countTwoOne w ≤ 27 * (circuitOdds v) ^ 9 + 36 * steps.length := by
  obtain ⟨h1, h2, h3⟩ := band_flat_multi_swap_neg_Dv_size_bound (l_n := 8) (l_d := 9) (u_n := 3) (u_d := 2)
    (by decide) (by decide) huv hch hbf hpref hlt_w hlt_v
  push_cast at h1
  refine ⟨by linarith, fun hmax => ?_, by omega⟩
  have := h2 hmax; omega

/-- Build a word with `r` disjoint swappable `(1,1)(2,1)` blocks interleaved with arbitrary
flat spacers `gaps : List (List Circuit)`, controlled by a `Vector Bool r` / `List Bool` mask! -/
def disjointSwapWord : List (List Circuit) → List Bool → List Circuit
  | [], _ => []
  | [g], _ => g
  | g :: gs, [] => g ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ disjointSwapWord gs []
  | g :: gs, b :: bs =>
      g ++ (if b then [⟨2, 1⟩, ⟨1, 1⟩] else [⟨1, 1⟩, ⟨2, 1⟩]) ++ disjointSwapWord gs bs

private theorem flatSwapChain_append_left {steps : List FlatSwapStep} {p w₀ w : List Circuit}
    (hch : FlatSwapChain steps w₀ w) :
    ∃ steps' : List FlatSwapStep, steps'.length = steps.length ∧
      FlatSwapChain steps' (p ++ w₀) (p ++ w) := by
  induction hch with
  | nil _ => exact ⟨[], rfl, .nil _⟩
  | @cons st rest w₀ w₁ w₂ hstep _ ih =>
    rcases hstep with ⟨hw₀, hw₁, hsw⟩
    obtain ⟨rest', hlen, hch'⟩ := ih
    let st' : FlatSwapStep := ⟨p ++ st.pref, st.suf, st.c₁, st.c₂⟩
    have hstep' : IsFlatSwap (p ++ w₀) (p ++ w₁) st' :=
      ⟨by rw [hw₀]; simp [st', List.append_assoc],
       by rw [hw₁]; simp [st', List.append_assoc], hsw⟩
    exact ⟨st' :: rest', by simp [hlen], .cons hstep' hch'⟩

/-- **Exponential Disjoint-Swap Family (Wave 16D Sparsity Test #3 Bridge):**
Given ANY decomposition `gaps` of a word into `r` disjoint `(1,1)(2,1)` blocks (i.e. `gaps.length = r + 1`):
1. Every Boolean mask `bs : Fin r → Bool` produces a word reachable from the base word
   (`bs = false`) by a `FlatSwapChain` of length `≤ r` (hence identical `(K, S, b)`).
2. Distinct Boolean masks produce DISTINCT words — yielding `2^r` distinct flat words! -/
theorem disjoint_swaps_give_exponential_family (gaps : List (List Circuit)) (r : ℕ)
    (hlen : gaps.length = r + 1) :
    (∀ bs : List Bool, bs.length = r →
      ∃ steps : List FlatSwapStep, steps.length ≤ r ∧
        FlatSwapChain steps (disjointSwapWord gaps (List.replicate r false))
          (disjointSwapWord gaps bs)) ∧
    (∀ bs₁ bs₂ : List Bool, bs₁.length = r → bs₂.length = r →
      disjointSwapWord gaps bs₁ = disjointSwapWord gaps bs₂ → bs₁ = bs₂) := by
  induction r generalizing gaps with
  | zero =>
    cases gaps with
    | nil => simp at hlen
    | cons g gs =>
      have hnil : gs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hnil
      refine ⟨fun bs hbs => ?_, fun bs₁ bs₂ h1 h2 _ => ?_⟩
      · have : bs = [] := List.eq_nil_of_length_eq_zero hbs
        subst this; exact ⟨[], le_rfl, .nil _⟩
      · rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | succ r ih =>
    cases gaps with
    | nil => simp at hlen
    | cons g gs =>
      cases gs with
      | nil => simp at hlen
      | cons g2 gs2 =>
        have hlen' : (g2 :: gs2).length = r + 1 := by simp at hlen ⊢; omega
        obtain ⟨ih_chain, ih_inj⟩ := ih (g2 :: gs2) hlen'
        constructor
        · intro bs hbs
          cases bs with
          | nil => simp at hbs
          | cons b bs' =>
            have hbs' : bs'.length = r := by simp at hbs; omega
            obtain ⟨steps_tail, hlen_t, hch_t⟩ := ih_chain bs' hbs'
            simp only [List.replicate_succ, disjointSwapWord, Bool.false_eq_true, ↓reduceIte]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨steps', hlen', hch'⟩ :=
                flatSwapChain_append_left (p := g ++ [⟨1, 1⟩, ⟨2, 1⟩]) hch_t
              refine ⟨steps', by omega, ?_⟩
              simpa [List.append_assoc] using hch'
            · simp only [↓reduceIte]
              obtain ⟨steps', hlen', hch'⟩ :=
                flatSwapChain_append_left (p := g ++ [⟨2, 1⟩, ⟨1, 1⟩]) hch_t
              let st0 : FlatSwapStep :=
                ⟨g, disjointSwapWord (g2 :: gs2) (List.replicate r false), ⟨1, 1⟩, ⟨2, 1⟩⟩
              have hstep0 : IsFlatSwap
                  (g ++ [⟨1, 1⟩, ⟨2, 1⟩] ++ disjointSwapWord (g2 :: gs2) (List.replicate r false))
                  (g ++ [⟨2, 1⟩, ⟨1, 1⟩] ++ disjointSwapWord (g2 :: gs2) (List.replicate r false)) st0 :=
                ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              refine ⟨st0 :: steps', by simp; omega, .cons hstep0 ?_⟩
              simpa [List.append_assoc] using hch'
        · intro bs₁ bs₂ h1 h2 heq
          cases bs₁ with
          | nil => simp at h1
          | cons b₁ t₁ =>
            cases bs₂ with
            | nil => simp at h2
            | cons b₂ t₂ =>
              simp only [disjointSwapWord, List.append_assoc] at heq
              have hcancel := List.append_cancel_left heq
              have hb_eq : b₁ = b₂ := by
                cases b₁ <;> cases b₂ <;> simp at hcancel ⊢
              subst hb_eq
              have htail_eq : disjointSwapWord (g2 :: gs2) t₁ = disjointSwapWord (g2 :: gs2) t₂ := by
                cases b₁ <;> simp at hcancel <;> exact hcancel
              have ht_eq := ih_inj t₁ t₂ (by simp at h1; omega) (by simp at h2; omega) htail_eq
              rw [ht_eq]

end Pillar1MultiSwap

/-! ## Section 3: Pillar 2a — Frozen `Collatz.Conjecture` Dichotomy, `≥ 6.174B` Floor, & Circuit Decomposition -/

section Pillar2EscapeCore

/-- An orbit escapes (is unbounded) under frozen `Collatz.iter`. -/
def Escapes (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < Collatz.iter k n

private theorem iter_add_e (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => simpa [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

private theorem iter_pos_e {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < Collatz.iter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold Collatz.step
    split <;> omega

private theorem iter_one_le_four (k : ℕ) : Collatz.iter k 1 ≤ 4 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
    · decide
    · decide
    · decide
    · have h3 : Collatz.iter 3 1 = 1 := by decide
      rw [show k = 3 + (k - 3) by omega, iter_add_e, h3]
      exact ih (k - 3) (by omega)

private theorem max_prefix_bound (f : ℕ → ℕ) (m : ℕ) : ∃ B : ℕ, ∀ j ≤ m, f j ≤ B := by
  induction m with
  | zero =>
    refine ⟨f 0, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact le_rfl
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (f (m + 1)), fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact le_max_right _ _
    · exact (hB j (by omega)).trans (le_max_left _ _)

/-- Any orbit that reaches `1` is bounded, hence does NOT escape. -/
theorem reaches_one_not_escapes {n : ℕ} (h : ∃ k, Collatz.iter k n = 1) : ¬ Escapes n := by
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨B₀, hB₀⟩ := max_prefix_bound (fun j => Collatz.iter j n) k₀
  intro hesc
  obtain ⟨k, hk⟩ := hesc (max B₀ 4)
  by_cases hle : k ≤ k₀
  · have := hB₀ k hle; omega
  · have hstep : Collatz.iter k n = Collatz.iter (k - k₀) 1 := by
      conv_lhs => rw [show k = k₀ + (k - k₀) by omega]
      rw [iter_add_e, hk₀]
    have := iter_one_le_four (k - k₀)
    omega

/-- **Exact Dichotomy Anchored to Frozen `Collatz.Conjecture`:**
`Collatz.Conjecture` holds if and only if:
1. Every closed circuit path sits at `x = 1` (no nontrivial cycle), AND
2. No positive integer escapes (`∀ n > 0, ¬ Escapes n`). -/
theorem conjecture_iff_no_nontrivial_cycle_and_no_escape :
    Collatz.Conjecture ↔
      (∀ (x : ℕ) (w : List Circuit), CircuitPath x w x → w ≠ [] → x = 1) ∧
      (∀ n : ℕ, 0 < n → ¬ Escapes n) := by
  constructor
  · intro hconj
    exact ⟨fun _ _ hp hne => flagships_follow_from_conjecture hconj hp hne,
           fun n hn => reaches_one_not_escapes (hconj n hn)⟩
  · rintro ⟨hnocyc, hnoesc⟩ n hn
    have hbdd : ∃ B, ∀ k, Collatz.iter k n ≤ B := by
      by_contra hnot
      apply hnoesc n hn
      intro B
      by_contra hall
      push Not at hall
      exact hnot ⟨B, hall⟩
    obtain ⟨B, hB⟩ := hbdd
    -- Pigeonhole on `f : Fin (B + 2) → Fin (B + 1)`!
    let f : Fin (B + 2) → Fin (B + 1) :=
      fun k => ⟨Collatz.iter k.val n, Nat.lt_succ_of_le (hB k.val)⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard
      omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hfij, hne⟩ := hnotinj
    have hval_eq : Collatz.iter i.val n = Collatz.iter j.val n := congrArg Fin.val hfij
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    have hex_per : ∃ a p, 0 < p ∧ Collatz.iter p (Collatz.iter a n) = Collatz.iter a n := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · refine ⟨i.val, j.val - i.val, by omega, ?_⟩
        rw [← iter_add_e, show i.val + (j.val - i.val) = j.val by omega, hval_eq]
      · refine ⟨j.val, i.val - j.val, by omega, ?_⟩
        rw [← iter_add_e, show j.val + (i.val - j.val) = i.val by omega, hval_eq]
    obtain ⟨a, p, hp, hret⟩ := hex_per
    obtain ⟨t, ht⟩ := frozen_cycle_reduction hnocyc (iter_pos_e hn a) hp hret
    exact ⟨a + t, by rw [iter_add_e, ht]⟩

/-- **Pillar 2a Flagship — Universal `≥ 6,174,023,680` Iterate Floor on Every Escaping Orbit:**
Every single iterate `Collatz.iter k n` of ANY escaping orbit satisfies `6,174,023,680 ≤ iter k n`
(bridging Wave 17D's `raw_floor_6174023680` directly to frozen `Collatz.iter`). -/
theorem escaping_orbit_all_iterates_ge_6174023680 {n : ℕ} (hn : 0 < n) (hesc : Escapes n) :
    ∀ k : ℕ, 6174023680 ≤ Collatz.iter k n := by
  intro k
  by_contra hlt
  have hcap : Collatz.iter k n < 6174023680 := Nat.lt_of_not_le hlt
  obtain ⟨t, ht⟩ := raw_floor_6174023680 (iter_pos_e hn k) hcap
  exact reaches_one_not_escapes ⟨k + t, by rw [iter_add_e, ht]⟩ hesc

/-- Helper: strip all factors of 2 from a positive natural number. -/
private def stripTwosE (n : ℕ) : ℕ × ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then
    let p := stripTwosE (n / 2)
    (p.1 + 1, p.2)
  else (0, n)
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem stripTwosE_spec (n : ℕ) (hn : 0 < n) :
    2 ^ (stripTwosE n).1 * (stripTwosE n).2 = n ∧ (stripTwosE n).2 % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [stripTwosE]
    split
    · rename_i he
      have hhalf : 0 < n / 2 := by omega
      obtain ⟨hm, ho⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide)) hhalf
      dsimp only
      refine ⟨?_, ho⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, hm]; omega
    · simp only [Nat.pow_zero, Nat.one_mul, true_and]; omega

/-- Deterministic next maximal circuit starting from an odd natural number `x`. -/
def nextCircuit (x : ℕ) : Circuit :=
  let (k, a) := stripTwosE (x + 1)
  let (l, _) := stripTwosE (3 ^ k * a - 1)
  ⟨k, l⟩

/-- Deterministic next valley after one maximal circuit from `x`. -/
def circuitStep (x : ℕ) : ℕ :=
  (nextCircuit x).next x

/-- `N`-th valley along the infinite circuit decomposition starting from odd `n`. -/
def orbitValley (n : ℕ) : ℕ → ℕ
  | 0 => n
  | N + 1 => circuitStep (orbitValley n N)

/-- `N`-th circuit along the infinite circuit decomposition starting from odd `n`. -/
def orbitCircuit (n : ℕ) (N : ℕ) : Circuit :=
  nextCircuit (orbitValley n N)

/-- Prefix word of the first `N` circuits starting from odd `n`. -/
def orbitWord (n : ℕ) : ℕ → List Circuit
  | 0 => []
  | N + 1 => orbitWord n N ++ [orbitCircuit n N]

/-- Subword of `len` circuits starting at circuit index `N₀`. -/
def orbitSubword (n : ℕ) (N₀ : ℕ) : ℕ → List Circuit
  | 0 => []
  | len + 1 => orbitSubword n N₀ len ++ [orbitCircuit n (N₀ + len)]

/-- **Deterministic Next-Circuit Fit & Uniqueness:**
For every odd `x`, `nextCircuit x` fits `x ↦ circuitStep x`, `circuitStep x` is odd,
and any other fitting circuit `c.Fits x y` equals `(nextCircuit x, circuitStep x)`. -/
theorem nextCircuit_fits {x : ℕ} (hx : x % 2 = 1) :
    (nextCircuit x).Fits x (circuitStep x) ∧ circuitStep x % 2 = 1 ∧
      ∀ c y, c.Fits x y → c = nextCircuit x ∧ y = circuitStep x := by
  have h1 := stripTwosE_spec (x + 1) (by omega)
  set k := (stripTwosE (x + 1)).1
  set a := (stripTwosE (x + 1)).2
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero, one_mul] at h1
    omega
  have ha_pos : 0 < a := by omega
  have h3k_odd : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; simp
  have h3ka_odd : (3 ^ k * a) % 2 = 1 := by rw [Nat.mul_mod, h3k_odd, h1.2]
  have h3ka_ge3 : 3 ≤ 3 ^ k * a := by
    have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
    nlinarith
  have h2 := stripTwosE_spec (3 ^ k * a - 1) (by omega)
  set l := (stripTwosE (3 ^ k * a - 1)).1
  set y := (stripTwosE (3 ^ k * a - 1)).2
  have hl_pos : 0 < l := by
    by_contra hl0
    have h0 : l = 0 := by omega
    rw [h0, pow_zero, one_mul] at h2
    omega
  have hfits_y : (nextCircuit x).Fits x y := by
    refine ⟨a, hk_pos, hl_pos, h1.1.symm, ?_, h2.2⟩
    change 2 ^ l * y + 1 = 3 ^ k * a
    omega
  have hy_eq : y = circuitStep x := hfits_y.next_eq.symm
  rw [hy_eq] at hfits_y
  refine ⟨hfits_y, hy_eq ▸ h2.2, ?_⟩
  intro c y' hfc
  have hnext_c := hfc.next_eq
  obtain ⟨a', hkr', hlr', hx', hy', hy'odd⟩ := hfc
  -- By uniqueness of 2-adic valuation on `x + 1 = 2^k * a = 2^{c.rise} * a'`:
  have ha'_odd : a' % 2 = 1 := by
    have h3r : 3 ^ c.rise % 2 = 1 := by rw [Nat.pow_mod]; simp
    have h2l : 2 ^ c.fall % 2 = 0 := by
      obtain ⟨l0, hl0⟩ := Nat.exists_eq_succ_of_ne_zero hlr'.ne'
      rw [hl0, pow_succ]; omega
    have hm := congrArg (· % 2) hy'
    rw [Nat.add_mod, Nat.mul_mod, h2l, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
      Nat.mul_mod, h3r] at hm
    omega
  have hk_eq : c.rise = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : 2 ^ c.rise * a' = 2 ^ c.rise * (2 ^ (k - c.rise) * a) := by
        rw [← Nat.mul_assoc, ← pow_add, show c.rise + (k - c.rise) = k by omega, h1.1, hx']
      have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
      have h2d : 2 ^ (k - c.rise) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - c.rise ≠ 0)
        rw [hd, pow_succ]; omega
      have := congrArg (· % 2) hc
      rw [Nat.mul_mod, h2d] at this; omega
    · have heq : 2 ^ k * a = 2 ^ k * (2 ^ (c.rise - k) * a') := by
        rw [← Nat.mul_assoc, ← pow_add, show k + (c.rise - k) = c.rise by omega, ← hx', h1.1]
      have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
      have h2d : 2 ^ (c.rise - k) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.rise - k ≠ 0)
        rw [hd, pow_succ]; omega
      have := congrArg (· % 2) hc
      rw [Nat.mul_mod, h2d] at this; omega
  have ha_eq : a' = a := by
    have heq : 2 ^ k * a' = 2 ^ k * a := by rw [← hk_eq, ← hx', hk_eq, h1.1]
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
  have hl_eq : c.fall = l := by
    have h2ly : 2 ^ c.fall * y' = 2 ^ l * y := by
      rw [h2.1]; rw [hk_eq, ha_eq] at hy'; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : 2 ^ c.fall * y' = 2 ^ c.fall * (2 ^ (l - c.fall) * y) := by
        rw [← Nat.mul_assoc, ← pow_add, show c.fall + (l - c.fall) = l by omega, h2ly]
      have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
      have h2d : 2 ^ (l - c.fall) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l - c.fall ≠ 0)
        rw [hd, pow_succ]; omega
      have := congrArg (· % 2) hc
      rw [Nat.mul_mod, h2d] at this; omega
    · have heq : 2 ^ l * y = 2 ^ l * (2 ^ (c.fall - l) * y') := by
        rw [← Nat.mul_assoc, ← pow_add, show l + (c.fall - l) = c.fall by omega, ← h2ly]
      have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) heq
      have h2d : 2 ^ (c.fall - l) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.fall - l ≠ 0)
        rw [hd, pow_succ]; omega
      have := congrArg (· % 2) hc
      rw [Nat.mul_mod, h2d] at this; omega
  have hc_eq : c = nextCircuit x := by
    cases c; simp only [nextCircuit, Circuit.mk.injEq] at hk_eq hl_eq ⊢; exact ⟨hk_eq, hl_eq⟩
  subst hc_eq
  exact ⟨rfl, hnext_c.symm⟩

private theorem orbitValley_odd {n : ℕ} (hn : n % 2 = 1) (N : ℕ) :
    orbitValley n N % 2 = 1 := by
  induction N with
  | zero => exact hn
  | succ N ih => exact (nextCircuit_fits ih).2.1

private theorem circuitPath_append_e {x y z : ℕ} {w₁ w₂ : List Circuit}
    (h₁ : CircuitPath x w₁ y) (h₂ : CircuitPath y w₂ z) :
    CircuitPath x (w₁ ++ w₂) z := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hc _ ih => exact .cons hc (ih h₂)

private theorem orbitSubword_path {n : ℕ} (hn : n % 2 = 1) (N₀ len : ℕ) :
    CircuitPath (orbitValley n N₀) (orbitSubword n N₀ len) (orbitValley n (N₀ + len)) ∧
    (orbitSubword n N₀ len).length = len := by
  induction len with
  | zero => exact ⟨.nil _, rfl⟩
  | succ len ih =>
    have hfit := (nextCircuit_fits (orbitValley_odd hn (N₀ + len))).1
    have hpath1 : CircuitPath (orbitValley n (N₀ + len)) [orbitCircuit n (N₀ + len)]
        (orbitValley n (N₀ + len + 1)) := .cons hfit (.nil _)
    refine ⟨circuitPath_append_e ih.1 hpath1, ?_⟩
    simp [orbitSubword, ih.2]

private theorem orbitWord_eq_subword (n N : ℕ) : orbitWord n N = orbitSubword n 0 N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [orbitWord, orbitSubword, ih]

private theorem circuitTicks_append_e (w₁ w₂ : List Circuit) :
    circuitTicks (w₁ ++ w₂) = circuitTicks w₁ + circuitTicks w₂ := by
  induction w₁ with
  | nil => simp [circuitTicks]
  | cons c rest ih => simp [circuitTicks, ih]; omega

/-- Helper: every iterate `Collatz.iter j x` during a single circuit `c.Fits x y` (`j ≤ 2*k + l`)
is bounded by `3 * (x + 1) ^ 3 + 1`! -/
private theorem iter_le_during_circuit {c : Circuit} {x y : ℕ} (hf : c.Fits x y) :
    ∀ j ≤ 2 * c.rise + c.fall, Collatz.iter j x ≤ 3 * (x + 1) ^ 3 + 1 := by
  have hbound := hf.boundaries
  obtain ⟨a, hk, hl, hxa, hya, _⟩ := hf
  -- Step 1: rise bound `∀ i ≤ 2*k`, `iter i x ≤ 3 * 3^k * a`
  have hrise_bound : ∀ r a' u : ℕ, 0 < a' → u + 1 = 2 ^ r * a' →
      ∀ j ≤ 2 * r, Collatz.iter j u ≤ 3 * (3 ^ r * a') := by
    intro r
    induction r with
    | zero =>
      intro a' u _ hu j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [Collatz.iter, pow_zero, one_mul] at hu ⊢; omega
    | succ r ih =>
      intro a' u ha' hu j hj
      have hu_dbl : u + 1 = 2 * (2 ^ r * a') := by rw [hu, pow_succ]; ring
      have hu_odd : u % 2 = 1 := by omega
      have hstep1 : Collatz.step u = 3 * u + 1 := by
        unfold Collatz.step; simp [show u % 2 ≠ 0 by omega]
      have hstep2 : Collatz.iter 2 u = (3 * u + 1) / 2 := by
        change Collatz.step (Collatz.step u) = (3 * u + 1) / 2
        rw [hstep1]
        unfold Collatz.step
        simp [show (3 * u + 1) % 2 = 0 by omega]
      have hu2 : (3 * u + 1) / 2 + 1 = 2 ^ r * (3 * a') := by
        have h3 : 2 ^ r * (3 * a') = 3 * (2 ^ r * a') := by ring
        omega
      have hle_u : u ≤ 3 ^ (r + 1) * a' := by
        have h23 : 2 ^ (r + 1) ≤ 3 ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
        nlinarith
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj2
      · simp only [Collatz.iter]; omega
      · simp only [Collatz.iter, hstep1]
        have h31 : 3 * u + 1 ≤ 3 * (3 ^ (r + 1) * a') := by
          have : u + 1 ≤ 3 ^ (r + 1) * a' := by
            have h23 : 2 ^ (r + 1) ≤ 3 ^ (r + 1) := Nat.pow_le_pow_left (by decide) (r + 1)
            nlinarith
          omega
        exact h31
      · rw [show j = 2 + (j - 2) by omega, iter_add_e, hstep2]
        have hih := ih (3 * a') ((3 * u + 1) / 2) (by omega) hu2 (j - 2) (by omega)
        calc Collatz.iter (j - 2) ((3 * u + 1) / 2)
            ≤ 3 * (3 ^ r * (3 * a')) := hih
          _ = 3 * (3 ^ (r + 1) * a') := by rw [pow_succ]; ring
  -- Step 2: fall bound `∀ j ≤ l`, `iter j (2^l * y) ≤ 2^l * y`
  have hfall_bound : ∀ l' z : ℕ, ∀ j ≤ l', Collatz.iter j (2 ^ l' * z) ≤ 2 ^ l' * z := by
    intro l'
    induction l' with
    | zero =>
      intro z j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Collatz.iter]
    | succ l' ih =>
      intro z j hj
      cases j with
      | zero => simp [Collatz.iter]
      | succ j =>
        have hdbl : 2 ^ (l' + 1) * z = 2 * (2 ^ l' * z) := by rw [pow_succ]; ring
        have hdiv : Collatz.step (2 ^ (l' + 1) * z) = 2 ^ l' * z := by
          rw [hdbl]; unfold Collatz.step; simp
        rw [Collatz.iter, hdiv]
        have hih := ih z j (by omega)
        rw [hdbl]; omega
  -- Step 3: `3^k * a ≤ (x + 1)^3` since `3^k ≤ 4^k = (2^k)^2 ≤ (x + 1)^2` and `a ≤ x + 1`!
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hxa
    simp at hxa
  have h2k_le : 2 ^ c.rise ≤ x + 1 := by
    rw [hxa]; exact Nat.le_mul_of_pos_right _ ha_pos
  have ha_le : a ≤ x + 1 := by
    rw [hxa]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have h3k_le : 3 ^ c.rise ≤ (x + 1) ^ 2 := by
    calc 3 ^ c.rise ≤ 4 ^ c.rise := Nat.pow_le_pow_left (by decide) c.rise
      _ = (2 ^ c.rise) ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
      _ ≤ (x + 1) ^ 2 := Nat.pow_le_pow_left h2k_le 2
  have h3ka_le : 3 ^ c.rise * a ≤ (x + 1) ^ 3 := by
    calc 3 ^ c.rise * a ≤ (x + 1) ^ 2 * (x + 1) := Nat.mul_le_mul h3k_le ha_le
      _ = (x + 1) ^ 3 := by ring
  intro j hj
  by_cases hj1 : j ≤ 2 * c.rise
  · have := hrise_bound c.rise a x ha_pos hxa j hj1
    omega
  · obtain ⟨_, _, _, hpeak, _, _, _⟩ := hbound
    rw [show j = 2 * c.rise + (j - 2 * c.rise) by omega, iter_add_e, hpeak]
    have hfb := hfall_bound c.fall y (j - 2 * c.rise) (by omega)
    omega

/-- **Pillar 2a Flagship — Exact Infinite Circuit-Path Decomposition of Escaping Orbits:**
Every odd escaping integer `n` (`n % 2 = 1`, `Escapes n`) generates an infinite circuit path
`orbitWord n N` visiting valleys `orbitValley n N` such that:
1. `CircuitPath n (orbitWord n N) (orbitValley n N)` for every `N`;
2. `Collatz.iter (circuitTicks (orbitWord n N)) n = orbitValley n N` for every `N`;
3. `6,174,023,680 ≤ orbitValley n N` for every `N`;
4. The valleys themselves are unbounded (`∀ B, ∃ N, B < orbitValley n N`). -/
theorem escape_circuit_decomposition {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n) :
    (∀ N, CircuitPath n (orbitWord n N) (orbitValley n N)) ∧
    (∀ N, Collatz.iter (circuitTicks (orbitWord n N)) n = orbitValley n N) ∧
    (∀ N, 6174023680 ≤ orbitValley n N) ∧
    (∀ B, ∃ N, B < orbitValley n N) := by
  have hpath : ∀ N, CircuitPath n (orbitWord n N) (orbitValley n N) := by
    intro N
    rw [orbitWord_eq_subword]
    have h := (orbitSubword_path hn 0 N).1
    simpa [orbitValley] using h
  have hiter : ∀ N, Collatz.iter (circuitTicks (orbitWord n N)) n = orbitValley n N :=
    fun N => (hpath N).iter_eq
  have hfloor : ∀ N, 6174023680 ≤ orbitValley n N := fun N => by
    rw [← hiter N]
    exact escaping_orbit_all_iterates_ge_6174023680 (by omega) hesc _
  have hunbdd : ∀ B, ∃ N, B < orbitValley n N := by
    intro B
    by_contra hnot
    push Not at hnot
    -- If every valley ≤ B, then every `Collatz.iter k n ≤ 3 * (B + 1)^3 + 1`, contradicting `Escapes n`!
    obtain ⟨k, hk⟩ := hesc (3 * (B + 1) ^ 3 + 1)
    -- Every `k` falls inside `[circuitTicks (orbitWord n N), circuitTicks (orbitWord n (N + 1))]`!
    have hticks_ge : ∀ N, N ≤ circuitTicks (orbitWord n N) := by
      intro N
      induction N with
      | zero => simp [orbitWord, circuitTicks]
      | succ N ih =>
        rw [orbitWord, circuitTicks_append_e]
        have hfit := (nextCircuit_fits (orbitValley_odd hn N)).1
        obtain ⟨_, hr, hf, _, _, _⟩ := hfit
        change N + 1 ≤ circuitTicks (orbitWord n N) +
          (2 * (nextCircuit (orbitValley n N)).rise + (nextCircuit (orbitValley n N)).fall + 0)
        omega
    -- Find largest `N` with `circuitTicks (orbitWord n N) ≤ k`:
    have hex : ∃ N, circuitTicks (orbitWord n N) ≤ k ∧ k < circuitTicks (orbitWord n (N + 1)) := by
      have hfind : ∀ M : ℕ, k < circuitTicks (orbitWord n M) →
          ∃ N, circuitTicks (orbitWord n N) ≤ k ∧ k < circuitTicks (orbitWord n (N + 1)) := by
        intro M
        induction M with
        | zero => simp [orbitWord, circuitTicks]
        | succ M ih =>
          intro hlt
          by_cases hle : circuitTicks (orbitWord n M) ≤ k
          · exact ⟨M, hle, hlt⟩
          · exact ih (Nat.lt_of_not_le hle)
      exact hfind (k + 1) (by have := hticks_ge (k + 1); omega)
    obtain ⟨N, hle, hlt⟩ := hex
    have hfit := (nextCircuit_fits (orbitValley_odd hn N)).1
    have hstep_len : circuitTicks (orbitWord n (N + 1)) =
        circuitTicks (orbitWord n N) + (2 * (orbitCircuit n N).rise + (orbitCircuit n N).fall) := by
      rw [orbitWord, circuitTicks_append_e]; simp [circuitTicks]
    have hj_le : k - circuitTicks (orbitWord n N) ≤
        2 * (orbitCircuit n N).rise + (orbitCircuit n N).fall := by omega
    have hval_le : Collatz.iter k n ≤ 3 * (orbitValley n N + 1) ^ 3 + 1 := by
      rw [show k = circuitTicks (orbitWord n N) + (k - circuitTicks (orbitWord n N)) by omega,
        iter_add_e, hiter N]
      exact iter_le_during_circuit hfit _ hj_le
    have hB_le : orbitValley n N ≤ B := hnot N
    have hpow_le : (orbitValley n N + 1) ^ 3 ≤ (B + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    omega
  exact ⟨hpath, hiter, hfloor, hunbdd⟩

end Pillar2EscapeCore

/-! ## Section 4: Pillar 2b — Strict Contraction, 2-Adic Aperiodicity, Quantitative Density & Control-Map Separation -/

section Pillar2Obstructions

/-- **Strict Contraction of Every Non-Positive-Defect Circuit:**
For EVERY circuit `c` with `defectZ [c] ≤ 0` and EVERY valley `x ≥ 2` with `c.Fits x y`,
the next valley satisfies `y < x` STRICTLY! -/
theorem nonpos_defect_circuit_strictly_decreases {c : Circuit} {x y : ℕ}
    (hf : c.Fits x y) (hdef : defectZ [c] ≤ 0) (hx : 2 ≤ x) : y < x := by
  have haff := hf.affine
  obtain ⟨_, hk, _, _, _, _⟩ := hf
  have hdz : defectZ [c] = 2 * (3 : ℤ) ^ c.rise - (2 : ℤ) ^ c.rise - (2 : ℤ) ^ (c.rise + c.fall) := by
    rw [defectZ_singleton]
  have h2kl : 2 * (3 : ℤ) ^ c.rise - (2 : ℤ) ^ c.rise ≤ (2 : ℤ) ^ (c.rise + c.fall) := by linarith
  have h3_gt_2 : (2 : ℤ) ^ c.rise < (3 : ℤ) ^ c.rise := by
    exact_mod_cast Nat.pow_lt_pow_left (by decide : 2 < 3) hk.ne'
  have haffZ : (2 : ℤ) ^ (c.rise + c.fall) * (y : ℤ) =
      (3 : ℤ) ^ c.rise * (x : ℤ) + ((3 : ℤ) ^ c.rise - (2 : ℤ) ^ c.rise) := by
    have hle : 2 ^ c.rise ≤ 3 ^ c.rise := Nat.pow_le_pow_left (by decide) c.rise
    have h1 : ((2 ^ (c.rise + c.fall) * y : ℕ) : ℤ) =
        ((3 ^ c.rise * x + (3 ^ c.rise - 2 ^ c.rise) : ℕ) : ℤ) := by exact_mod_cast haff
    push_cast [Nat.cast_sub hle] at h1
    exact h1
  have hltZ : (2 : ℤ) ^ (c.rise + c.fall) * (y : ℤ) < (2 : ℤ) ^ (c.rise + c.fall) * (x : ℤ) := by
    have hdiff_ge : (3 : ℤ) ^ c.rise - (2 : ℤ) ^ c.rise ≤ (2 : ℤ) ^ (c.rise + c.fall) - (3 : ℤ) ^ c.rise := by
      linarith
    have hxZ : (2 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
    nlinarith
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (c.rise + c.fall) := by positivity
  have hyxZ : (y : ℤ) < (x : ℤ) := lt_of_mul_lt_mul_left hltZ h2pos.le
  exact_mod_cast hyxZ

/-- **Record Highs Require a Positive-Defect Circuit:**
On ANY odd escaping orbit `n`, between ANY two indices `N₁ < N₂` with
`orbitValley n N₁ ≤ orbitValley n N₂`, there MUST exist `j` (`N₁ ≤ j < N₂`) with
`0 < defectZ [orbitCircuit n j]`. -/
theorem escaping_orbit_record_requires_pos_defect {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    {N₁ N₂ : ℕ} (hlt : N₁ < N₂) (hle : orbitValley n N₁ ≤ orbitValley n N₂) :
    ∃ j, N₁ ≤ j ∧ j < N₂ ∧ 0 < defectZ [orbitCircuit n j] := by
  by_contra hnot
  push Not at hnot
  have hfloor := (escape_circuit_decomposition hn hesc).2.2.1
  -- Show by induction on `d = N₂ - N₁ ≥ 1` that `orbitValley n (N₁ + d) < orbitValley n N₁`:
  have hdec : ∀ d, 1 ≤ d → N₁ + d ≤ N₂ → orbitValley n (N₁ + d) < orbitValley n N₁ := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      intro hleN
      have hfit := (nextCircuit_fits (orbitValley_odd hn (N₁ + d))).1
      have hge2 : 2 ≤ orbitValley n (N₁ + d) := (by decide : 2 ≤ 6174023680).trans (hfloor (N₁ + d))
      have hstep_lt : orbitValley n (N₁ + d + 1) < orbitValley n (N₁ + d) :=
        nonpos_defect_circuit_strictly_decreases hfit (hnot (N₁ + d) (by omega) (by omega)) hge2
      rcases (by omega : d = 0 ∨ 1 ≤ d) with rfl | hd1
      · simpa using hstep_lt
      · exact hstep_lt.trans (ih hd1 (by omega))
  have := hdec (N₂ - N₁) (by omega) (by omega)
  rw [show N₁ + (N₂ - N₁) = N₂ by omega] at this
  omega

/-- **Pillar 2b Flagship — Infinitely Many Positive-Defect Circuits on Every Escaping Orbit:** -/
theorem escaping_orbit_inf_pos_defect {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n) :
    ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ 0 < defectZ [orbitCircuit n N] := by
  intro N₀
  have hunbdd := (escape_circuit_decomposition hn hesc).2.2.2
  obtain ⟨B₀, hB₀⟩ := max_prefix_bound (orbitValley n) N₀
  obtain ⟨N₂, hN₂⟩ := hunbdd (max B₀ (orbitValley n N₀))
  have hgt : N₀ < N₂ := by
    by_contra hle
    have := hB₀ N₂ (Nat.le_of_not_lt hle)
    omega
  obtain ⟨j, hj1, _, hjpos⟩ := escaping_orbit_record_requires_pos_defect hn hesc hgt (by omega)
  exact ⟨j, hj1, hjpos⟩

/-- **Infinitely Many Nontrivial Circuits (`c ≠ (1,1)`) on Every Escaping Orbit:** -/
theorem escaping_orbit_inf_nontriv {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n) :
    ∀ N₀ : ℕ, ∃ N, N₀ ≤ N ∧ orbitCircuit n N ≠ ⟨1, 1⟩ := by
  intro N₀
  obtain ⟨N, hN, hpos⟩ := escaping_orbit_inf_pos_defect hn hesc N₀
  refine ⟨N, hN, ?_⟩
  intro heq
  rw [heq] at hpos
  have h0 : defectZ [⟨1, 1⟩] = 0 := by decide
  omega

/-- Helper: `0 < circuitOffset w` for every valid nonempty circuit word `w` along a `CircuitPath`. -/
private theorem circuitOffset_pos_of_path {x y : ℕ} {w : List Circuit}
    (hp : CircuitPath x w y) (hne : w ≠ []) : 0 < circuitOffset w := by
  cases hp with
  | nil _ => exact absurd rfl hne
  | @cons x y z c rest hf _ =>
    obtain ⟨_, hk, _, _, _, _⟩ := hf
    simp only [circuitOffset]
    have h32 : 2 ^ c.rise < 3 ^ c.rise := Nat.pow_lt_pow_left (by decide : 2 < 3) hk.ne'
    have h3p : 0 < 3 ^ circuitOdds rest := by positivity
    have : 0 < 3 ^ circuitOdds rest * (3 ^ c.rise - 2 ^ c.rise) := Nat.mul_pos h3p (by omega)
    omega

/-- **Pillar 2b Flagship — Elementary 2-Adic Impossibility of Expanding Periodic Circuit Tails:**
NO positive integer sequence (escaping or not!) can follow a periodic circuit word `w ≠ []`
with `2^{S(w)} < 3^{K(w)}` forever: the exact identity `(2^S)^r (E x_r + F) = (3^K)^r (E x_0 + F)`
forces `2^{r S} ∣ (E x_0 + F)` for ALL `r : ℕ`, contradicting `0 < E x_0 + F`! -/
theorem no_orbit_with_expanding_periodic_circuit_tail {w : List Circuit} (hne : w ≠ [])
    (hexp : 2 ^ circuitSteps w < 3 ^ circuitOdds w)
    (x : ℕ → ℕ) (hstep : ∀ r, CircuitPath (x r) w (x (r + 1))) : False := by
  set S := circuitSteps w
  set K := circuitOdds w
  set F := circuitOffset w
  set E := 3 ^ K - 2 ^ S
  have hF_pos : 0 < F := circuitOffset_pos_of_path (hstep 0) hne
  have hS_pos : 0 < S := by
    have ⟨h1, h2⟩ := (hstep 0).count_bounds
    have hlen : 0 < w.length := List.length_pos_of_ne_nil hne
    omega
  have hE_add : E + 2 ^ S = 3 ^ K := Nat.sub_add_cancel hexp.le
  -- One-step identity: `2^S * (E * x (r + 1) + F) = 3^K * (E * x r + F)`!
  have hstep_id : ∀ r, 2 ^ S * (E * x (r + 1) + F) = 3 ^ K * (E * x r + F) := by
    intro r
    have haff : 2 ^ S * x (r + 1) = 3 ^ K * x r + F := (hstep r).affine
    calc 2 ^ S * (E * x (r + 1) + F)
        = E * (2 ^ S * x (r + 1)) + 2 ^ S * F := by ring
      _ = E * (3 ^ K * x r + F) + 2 ^ S * F := by rw [haff]
      _ = 3 ^ K * (E * x r) + (E + 2 ^ S) * F := by ring
      _ = 3 ^ K * (E * x r) + 3 ^ K * F := by rw [hE_add]
      _ = 3 ^ K * (E * x r + F) := by ring
  -- Induction on `r`: `2^(r * S) * (E * x r + F) = 3^(r * K) * (E * x 0 + F)`!
  have hind : ∀ r, 2 ^ (r * S) * (E * x r + F) = 3 ^ (r * K) * (E * x 0 + F) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc 2 ^ ((r + 1) * S) * (E * x (r + 1) + F)
          = 2 ^ (r * S) * (2 ^ S * (E * x (r + 1) + F)) := by
            rw [Nat.add_mul, one_mul, pow_add, mul_assoc]
        _ = 2 ^ (r * S) * (3 ^ K * (E * x r + F)) := by rw [hstep_id r]
        _ = 3 ^ K * (2 ^ (r * S) * (E * x r + F)) := by ring
        _ = 3 ^ K * (3 ^ (r * K) * (E * x 0 + F)) := by rw [ih]
        _ = 3 ^ ((r + 1) * K) * (E * x 0 + F) := by
            rw [Nat.add_mul, one_mul, pow_add]; ring
  -- Pick `r = E * x 0 + F + 1`: `2^(r * S) ∣ (E * x 0 + F)` yet `E * x 0 + F < 2^(r * S)`!
  set M := E * x 0 + F
  have hM_pos : 0 < M := by omega
  set r := M + 1
  have hcop : Nat.Coprime (2 ^ (r * S)) (3 ^ (r * K)) :=
    (by decide : Nat.Coprime 2 3).pow (r * S) (r * K)
  have hdvd : 2 ^ (r * S) ∣ M :=
    hcop.dvd_of_dvd_mul_left ⟨E * x r + F, (hind r).symm⟩
  have hle_M : 2 ^ (r * S) ≤ M := Nat.le_of_dvd hM_pos hdvd
  have hlt_pow : M < 2 ^ (r * S) := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 2 ^ (r * S) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right r hS_pos)
    omega
  omega

/-- **Pillar 2b Flagship — Complete Aperiodicity of Escaping Orbits:**
NO escaping odd orbit can follow an eventually periodic circuit sequence `w^∞` for ANY nonempty
word `w ≠ []` — covering BOTH contracting (`3^K < 2^S`, via bounded convergence to `F/D`) AND
expanding (`2^S < 3^K`, via 2-adic valuation blowup)! -/
theorem escaping_orbit_not_eventually_periodic {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    {N₀ : ℕ} {w : List Circuit} (hne : w ≠ [])
    (hper : ∀ r, orbitSubword n (N₀ + r * w.length) w.length = w) : False := by
  have hstep : ∀ r, CircuitPath (orbitValley n (N₀ + r * w.length)) w
      (orbitValley n (N₀ + (r + 1) * w.length)) := by
    intro r
    have h := (orbitSubword_path hn (N₀ + r * w.length) w.length).1
    rw [hper r, show N₀ + r * w.length + w.length = N₀ + (r + 1) * w.length by ring] at h
    exact h
  have hK_pos : 0 < circuitOdds w := by
    have ⟨h1, _⟩ := (hstep 0).count_bounds
    have := List.length_pos_of_ne_nil hne; omega
  have hne_pow : 2 ^ circuitSteps w ≠ 3 ^ circuitOdds w := by
    intro heq
    have h3 : 3 ∣ 3 ^ circuitOdds w := dvd_pow_self 3 hK_pos.ne'
    rw [← heq] at h3
    have hcop : Nat.Coprime 3 (2 ^ circuitSteps w) :=
      (by decide : Nat.Coprime 3 2).pow_right (circuitSteps w)
    have h1 : 3 ∣ 1 := by
      have hd := Nat.dvd_gcd (dvd_refl 3) h3
      rwa [hcop.gcd_eq_one] at hd
    omega
  rcases lt_or_gt_of_ne hne_pow with hexp | hcon
  · -- Expanding case `2^S < 3^K`: impossible 2-adically!
    exact no_orbit_with_expanding_periodic_circuit_tail hne hexp
      (fun r => orbitValley n (N₀ + r * w.length)) hstep
  · -- Contracting case `3^K < 2^S`: `x_r` is bounded by `max x_0 (F + 1)`, hence hits a cycle!
    set S := circuitSteps w
    set K := circuitOdds w
    set F := circuitOffset w
    set D := 2 ^ S - 3 ^ K
    have hD_pos : 0 < D := by omega
    have hD_add : 3 ^ K + D = 2 ^ S := Nat.add_sub_of_le hcon.le
    let x := fun r => orbitValley n (N₀ + r * w.length)
    have hxr_le : ∀ r, x r ≤ max (x 0) F := by
      intro r
      induction r with
      | zero => exact le_max_left _ _
      | succ r ih =>
        have haff : 2 ^ S * x (r + 1) = 3 ^ K * x r + F := (hstep r).affine
        have h1 : 3 ^ K * x r + F ≤ 2 ^ S * max (x 0) F := by
          have hxr_m : x r ≤ max (x 0) F := ih
          have hF_m : F ≤ max (x 0) F := le_max_right _ _
          have hDF : F ≤ D * max (x 0) F := by
            calc F ≤ 1 * max (x 0) F := by omega
              _ ≤ D * max (x 0) F := Nat.mul_le_mul_right _ hD_pos
          calc 3 ^ K * x r + F
              ≤ 3 ^ K * max (x 0) F + D * max (x 0) F :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hxr_m) hDF
            _ = (3 ^ K + D) * max (x 0) F := by ring
            _ = 2 ^ S * max (x 0) F := by rw [hD_add]
        have h2pos : 0 < 2 ^ S := by positivity
        nlinarith
    -- Since `x r ≤ B` for all `r`, pigeonhole gives `r₁ < r₂` with `x r₁ = x r₂`!
    set B := max (x 0) F
    let f : Fin (B + 2) → Fin (B + 1) := fun r => ⟨x r.val, Nat.lt_succ_of_le (hxr_le r.val)⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard; omega
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hfij, hne_ij⟩ := hnotinj
    have hxeq : x i.val = x j.val := congrArg Fin.val hfij
    have hne_v : i.val ≠ j.val := fun h => hne_ij (Fin.ext h)
    -- Obtain `r₁ < r₂` with `x r₁ = x r₂`, hence `iter` is periodic from `x r₁`, contradicting `Escapes n`!
    have hex_cyc : ∃ r₁ r₂, r₁ < r₂ ∧ x r₁ = x r₂ := by
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · exact ⟨i.val, j.val, hlt, hxeq⟩
      · exact ⟨j.val, i.val, hgt, hxeq.symm⟩
    obtain ⟨r₁, r₂, hrlt, hreq⟩ := hex_cyc
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hne
    set N₁ := N₀ + r₁ * w.length
    set d := (r₂ - r₁) * w.length
    have hd_pos : 0 < d := Nat.mul_pos (by omega) hlen_pos
    have hreq' : orbitValley n (N₀ + r₂ * w.length) = orbitValley n N₁ := hreq.symm
    have hpath_d : CircuitPath (orbitValley n N₁) (orbitSubword n N₁ d) (orbitValley n N₁) := by
      have h := (orbitSubword_path hn N₁ d).1
      have hidx : N₁ + d = N₀ + r₂ * w.length := by
        dsimp only [N₁, d]
        have : r₁ * w.length + (r₂ - r₁) * w.length = r₂ * w.length := by
          rw [← Nat.add_mul, show r₁ + (r₂ - r₁) = r₂ by omega]
        omega
      rw [hidx, hreq'] at h
      exact h
    have ht_pos : 0 < circuitTicks (orbitSubword n N₁ d) := by
      have hsub_ne : orbitSubword n N₁ d ≠ [] := by
        intro hnil
        have := (orbitSubword_path hn N₁ d).2
        rw [hnil] at this; simp at this; omega
      cases hsw : orbitSubword n N₁ d with
      | nil => exact absurd hsw hsub_ne
      | cons c rest =>
        rw [hsw] at hpath_d
        cases hpath_d with
        | cons hf _ =>
          obtain ⟨_, hr, _, _, _, _⟩ := hf
          simp only [circuitTicks]; omega
    -- `orbitValley n N₁` is periodic under `Collatz.iter` with period `P = circuitTicks ... > 0`!
    set T₁ := circuitTicks (orbitWord n N₁)
    set P := circuitTicks (orbitSubword n N₁ d)
    have hv1_eq : Collatz.iter T₁ n = orbitValley n N₁ :=
      (escape_circuit_decomposition hn hesc).2.1 N₁
    have hper_v1 : Collatz.iter P (orbitValley n N₁) = orbitValley n N₁ := hpath_d.iter_eq
    have hper_mod : ∀ t, Collatz.iter t (orbitValley n N₁) =
        Collatz.iter (t % P) (orbitValley n N₁) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases hlt : t < P
        · rw [Nat.mod_eq_of_lt hlt]
        · have hge : P ≤ t := Nat.le_of_not_lt hlt
          have hmod : t % P = (t - P) % P := Nat.mod_eq_sub_mod hge
          rw [hmod]
          conv_lhs => rw [show t = P + (t - P) by omega]
          rw [iter_add_e, hper_v1]
          exact ih (t - P) (by omega)
    -- Therefore EVERY `Collatz.iter k n` is bounded, contradicting `Escapes n`!
    obtain ⟨B₁, hB₁⟩ := max_prefix_bound (fun j => Collatz.iter j n) (T₁ + P)
    obtain ⟨k, hk⟩ := hesc B₁
    by_cases hle : k ≤ T₁
    · have := hB₁ k (by omega); omega
    · have heq_k : Collatz.iter k n = Collatz.iter (T₁ + (k - T₁) % P) n := by
        conv_lhs => rw [show k = T₁ + (k - T₁) by omega]
        rw [iter_add_e, hv1_eq, hper_mod (k - T₁), ← hv1_eq, ← iter_add_e]
      have hmod_lt : (k - T₁) % P < P := Nat.mod_lt _ ht_pos
      have := hB₁ (T₁ + (k - T₁) % P) (by omega)
      omega

/-- Helper: self-contained open-path `2 / (7 X - 1)` log-gap inequality (exact match with Wave 17D). -/
private theorem two_sevenths_aux_e : ∀ k : ℕ, 1 ≤ k →
    8 * (3 : ℤ) ^ k - 9 * (2 : ℤ) ^ k ≤ 2 * (k : ℤ) * (3 : ℤ) ^ k := by
  intro k hk
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
  · norm_num
  · norm_num
  · norm_num
  · have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ k := by positivity
    have h2 : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
    have hk4z : (8 : ℤ) ≤ 2 * (k : ℤ) := by omega
    have hmul : 8 * (3 : ℤ) ^ k ≤ (2 * (k : ℤ)) * (3 : ℤ) ^ k :=
      mul_le_mul_of_nonneg_right hk4z h3
    linarith

private theorem single_step_two_sevenths_e {X x y : ℕ} {c : Circuit}
    (hX : 1 ≤ X) (hf : c.Fits x y) (hx : X ≤ x) :
    ((c.rise + c.fall : ℕ) : ℝ) * Real.log 2 - (c.rise : ℝ) * Real.log 3 +
      Real.log (7 * (y : ℝ) - 1) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (c.rise : ℝ)) / (7 * (X : ℝ) - 1) := by
  obtain ⟨a, hk, hl, hxeq, hyeq, hodd⟩ := hf
  have hy1 : 1 ≤ y := by omega
  have hx1 : 1 ≤ x := hX.trans hx
  have h7x : (0 : ℝ) < 7 * (x : ℝ) - 1 := by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    linarith
  have h7y : (0 : ℝ) < 7 * (y : ℝ) - 1 := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy1
    linarith
  have h7X : (0 : ℝ) < 7 * (X : ℝ) - 1 := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have h7le : 7 * (X : ℝ) - 1 ≤ 7 * (x : ℝ) - 1 := by
    have : (X : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have hidN : 2 ^ (c.rise + c.fall) * y + 2 ^ c.rise = 3 ^ c.rise * x + 3 ^ c.rise := by
    calc 2 ^ (c.rise + c.fall) * y + 2 ^ c.rise
        = 2 ^ c.rise * (2 ^ c.fall * y + 1) := by rw [pow_add]; ring
      _ = 2 ^ c.rise * (3 ^ c.rise * a) := by rw [hyeq]
      _ = 3 ^ c.rise * (2 ^ c.rise * a) := by ring
      _ = 3 ^ c.rise * (x + 1) := by rw [← hxeq]
      _ = 3 ^ c.rise * x + 3 ^ c.rise := by ring
  have hidZ : (2 : ℤ) ^ (c.rise + c.fall) * (7 * (y : ℤ) - 1) =
      (3 : ℤ) ^ c.rise * (7 * (x : ℤ) - 1) +
        (8 * (3 : ℤ) ^ c.rise - (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise) := by
    have hZ : (2 : ℤ) ^ (c.rise + c.fall) * (y : ℤ) + (2 : ℤ) ^ c.rise =
        (3 : ℤ) ^ c.rise * (x : ℤ) + (3 : ℤ) ^ c.rise := by exact_mod_cast hidN
    have hpow : (2 : ℤ) ^ (c.rise + c.fall) = (2 : ℤ) ^ c.rise * (2 : ℤ) ^ c.fall := pow_add 2 _ _
    linarith
  have h2l : (2 : ℤ) ≤ (2 : ℤ) ^ c.fall := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hl
  have hdefZ : 8 * (3 : ℤ) ^ c.rise - (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise ≤
      2 * (c.rise : ℤ) * (3 : ℤ) ^ c.rise := by
    have hsub : (9 : ℤ) * (2 : ℤ) ^ c.rise ≤ (7 + (2 : ℤ) ^ c.fall) * (2 : ℤ) ^ c.rise :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [two_sevenths_aux_e c.rise hk]
  have hmulR : (2 : ℝ) ^ (c.rise + c.fall) * (7 * (y : ℝ) - 1) ≤
      (3 : ℝ) ^ c.rise * (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) := by
    exact_mod_cast (by linarith : (2 : ℤ) ^ (c.rise + c.fall) * (7 * (y : ℤ) - 1) ≤
      (3 : ℤ) ^ c.rise * (7 * (x : ℤ) - 1 + 2 * (c.rise : ℤ)))
  have hlog := Real.log_le_log (by positivity) hmulR
  rw [Real.log_mul (by positivity) h7y.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  have hratio : Real.log (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := by
    rw [← Real.log_div (by positivity) h7x.ne']
    have hdiv : (7 * (x : ℝ) - 1 + 2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) =
        1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := by field_simp
    rw [hdiv]
    have hkpos : (0 : ℝ) < 2 * (c.rise : ℝ) := by
      have : (1 : ℝ) ≤ c.rise := by exact_mod_cast hk
      linarith
    have hpos : (0 : ℝ) < (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) := div_pos hkpos h7x
    have hlt := Real.log_lt_sub_one_of_pos
      (by linarith : (0 : ℝ) < 1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1))
      (by linarith : 1 + (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) ≠ 1)
    linarith
  have hmono : (2 * (c.rise : ℝ)) / (7 * (x : ℝ) - 1) ≤ (2 * (c.rise : ℝ)) / (7 * (X : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by positivity) h7X h7le
  push_cast at hlog ⊢
  linarith

private theorem openPath_two_sevenths_e {X x y : ℕ} {cs : List Circuit}
    (hX : 1 ≤ X) (p : CircuitPath x cs y) (ne : cs ≠ [])
    (hfloor : ∀ v ∈ circuitValleys x cs, X ≤ v) :
    (circuitSteps cs : ℝ) * Real.log 2 - (circuitOdds cs : ℝ) * Real.log 3 +
      Real.log (7 * (y : ℝ) - 1) - Real.log (7 * (x : ℝ) - 1) <
      (2 * (circuitOdds cs : ℝ)) / (7 * (X : ℝ) - 1) := by
  induction p with
  | nil => exact absurd rfl ne
  | @cons x y z c rest hf p' ih =>
    have hv : circuitValleys x (c :: rest) = x :: circuitValleys y rest := by
      simp [circuitValleys, hf.next_eq]
    rw [hv] at hfloor
    have hstep := single_step_two_sevenths_e hX hf (hfloor x (by simp))
    cases rest with
    | nil =>
      cases p'
      simp only [circuitSteps, circuitOdds, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact hstep
    | cons c2 rest2 =>
      have htail := ih (by simp) (fun v hv' => hfloor v (by simp [hv']))
      push_cast at hstep
      simp only [circuitSteps, circuitOdds, List.map_cons, List.sum_cons, Nat.cast_add] at htail ⊢
      have hdiv : 2 * ((c.rise : ℝ) + ((c2.rise : ℝ) + ((rest2.map Circuit.rise).sum : ℝ))) /
          (7 * (X : ℝ) - 1) =
          2 * (c.rise : ℝ) / (7 * (X : ℝ) - 1) +
          2 * ((c2.rise : ℝ) + ((rest2.map Circuit.rise).sum : ℝ)) / (7 * (X : ℝ) - 1) := by ring
      linarith

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at hlog

/-- Helper: every valley in `circuitValleys (orbitValley n N₀) (orbitSubword n N₀ len)` is an
actual `orbitValley n j` for some `j` with `N₀ ≤ j < N₀ + len`. -/
private theorem mem_valleys_orbitSubword {n : ℕ} (hn : n % 2 = 1) (N₀ len : ℕ) :
    ∀ v ∈ circuitValleys (orbitValley n N₀) (orbitSubword n N₀ len),
      ∃ j, N₀ ≤ j ∧ j < N₀ + len ∧ v = orbitValley n j := by
  have haux : ∀ (x : ℕ) (w₁ w₂ : List Circuit) (y : ℕ), CircuitPath x w₁ y →
      circuitValleys x (w₁ ++ w₂) = circuitValleys x w₁ ++ circuitValleys y w₂ := by
    intro x w₁ w₂ y hp
    induction hp with
    | nil _ => simp [circuitValleys]
    | @cons x y z c rest hc _ ih =>
      simp only [List.cons_append, circuitValleys, hc.next_eq, ih]
  induction len with
  | zero => simp [orbitSubword, circuitValleys]
  | succ len ih =>
    intro v hv
    rw [orbitSubword, haux _ _ _ _ (orbitSubword_path hn N₀ len).1, List.mem_append] at hv
    rcases hv with h1 | h2
    · obtain ⟨j, hj1, hj2, rfl⟩ := ih v h1
      exact ⟨j, hj1, by omega, rfl⟩
    · simp only [circuitValleys, List.mem_singleton] at h2
      exact ⟨N₀ + len, by omega, by omega, h2⟩

/-- **Pillar 2b Flagship — Quantitative Step-Ratio Bound Infinitely Often on Every Escaping Orbit:**
For ANY odd escaping orbit `n`, ANY starting circuit index `N₀`, and ANY minimum length `M ≥ 1`,
there exists a subword `w = orbitSubword n N₀ len` of length `len ≥ M` satisfying:
1. `(circuitSteps w : ℝ) * log 2 - (circuitOdds w : ℝ) * log 3 < (2 * circuitOdds w) / 43218165759`,
2. `(circuitSteps w : ℝ) / (circuitOdds w : ℝ) < log 3 / log 2 + 1 / 10^10`. -/
theorem escaping_orbit_step_ratio_inf_often {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    (N₀ M : ℕ) (hM : 1 ≤ M) :
    ∃ len ≥ M,
      let w := orbitSubword n N₀ len
      (circuitSteps w : ℝ) * Real.log 2 - (circuitOdds w : ℝ) * Real.log 3 <
        (2 * (circuitOdds w : ℝ)) / 43218165759 ∧
      (circuitSteps w : ℝ) / (circuitOdds w : ℝ) < Real.log 3 / Real.log 2 + 1 / (10 : ℝ) ^ 10 := by
  have ⟨_, _, hfloor, hunbdd⟩ := escape_circuit_decomposition hn hesc
  obtain ⟨B₀, hB₀⟩ := max_prefix_bound (orbitValley n) (N₀ + M)
  obtain ⟨N₂, hN₂⟩ := hunbdd (max B₀ (orbitValley n N₀))
  have hgt : N₀ + M < N₂ := by
    by_contra hle
    have := hB₀ N₂ (Nat.le_of_not_lt hle)
    omega
  set len := N₂ - N₀
  have hlen_ge : M ≤ len := by omega
  have hpath := (orbitSubword_path hn N₀ len).1
  rw [show N₀ + len = N₂ by omega] at hpath
  have hne : orbitSubword n N₀ len ≠ [] := by
    intro hnil
    have := (orbitSubword_path hn N₀ len).2
    rw [hnil] at this; simp at this; omega
  have hval_floor : ∀ v ∈ circuitValleys (orbitValley n N₀) (orbitSubword n N₀ len),
      6174023680 ≤ v := by
    intro v hv
    obtain ⟨j, _, _, rfl⟩ := mem_valleys_orbitSubword hn N₀ len v hv
    exact hfloor j
  have hgap := openPath_two_sevenths_e (X := 6174023680) (by decide) hpath hne hval_floor
  have h7x_pos : (0 : ℝ) < 7 * (orbitValley n N₀ : ℝ) - 1 := by
    have : (6174023680 : ℝ) ≤ orbitValley n N₀ := by exact_mod_cast hfloor N₀
    linarith
  have hxy_le : 7 * (orbitValley n N₀ : ℝ) - 1 ≤ 7 * (orbitValley n N₂ : ℝ) - 1 := by
    have : (orbitValley n N₀ : ℝ) ≤ orbitValley n N₂ := by exact_mod_cast (by omega : orbitValley n N₀ ≤ orbitValley n N₂)
    linarith
  have hlog_ge : 0 ≤ Real.log (7 * (orbitValley n N₂ : ℝ) - 1) -
      Real.log (7 * (orbitValley n N₀ : ℝ) - 1) :=
    sub_nonneg.mpr (Real.log_le_log h7x_pos hxy_le)
  have hnum_eq : (7 * ((6174023680 : ℕ) : ℝ) - 1) = 43218165759 := by norm_num
  rw [hnum_eq] at hgap
  have h1 : (circuitSteps (orbitSubword n N₀ len) : ℝ) * Real.log 2 -
      (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 3 <
      (2 * (circuitOdds (orbitSubword n N₀ len) : ℝ)) / 43218165759 := by linarith
  refine ⟨len, hlen_ge, h1, ?_⟩
  have hK_pos_nat : 0 < circuitOdds (orbitSubword n N₀ len) := by
    have ⟨hc1, _⟩ := hpath.count_bounds
    have hlen_w := (orbitSubword_path hn N₀ len).2
    omega
  have hK_pos : (0 : ℝ) < circuitOdds (orbitSubword n N₀ len) := by exact_mod_cast hK_pos_nat
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  have hkl_pos : (0 : ℝ) < (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2 :=
    mul_pos hK_pos hlog2_pos
  have hdiv : ((circuitSteps (orbitSubword n N₀ len) : ℝ) * Real.log 2 -
      (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 3) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) <
      ((2 * (circuitOdds (orbitSubword n N₀ len) : ℝ)) / 43218165759) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) :=
    div_lt_div_of_pos_right h1 hkl_pos
  have hlhs : ((circuitSteps (orbitSubword n N₀ len) : ℝ) * Real.log 2 -
      (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 3) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) =
      (circuitSteps (orbitSubword n N₀ len) : ℝ) / (circuitOdds (orbitSubword n N₀ len) : ℝ) -
      Real.log 3 / Real.log 2 := by
    field_simp [hK_pos.ne', hlog2_pos.ne']
  have hrhs : ((2 * (circuitOdds (orbitSubword n N₀ len) : ℝ)) / 43218165759) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) =
      2 / (43218165759 * Real.log 2) := by
    field_simp [hK_pos.ne', hlog2_pos.ne']
  rw [hlhs, hrhs] at hdiv
  have hsmall : 2 / (43218165759 * Real.log 2) < 1 / (10 : ℝ) ^ 10 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := log_two_gt_half
    linarith
  linarith

/-- **Pillar 2b Flagship — Asymptotic `(2,1)`-Density Lower Bound on Eventually Flat Escaping Orbits:**
On ANY odd escaping orbit `n` that is eventually flat (`∀ i ≥ N₀, orbitCircuit n i ∈ {(1,1),(2,1)}`),
for EVERY `M ≥ 1` there exists `len ≥ M` such that `w = orbitSubword n N₀ len` satisfies:
- `415 * K(w) < 1000 * countTwoOne w` (odd-step density `b / K > 0.415 > 41 / 100`), AND
- `709 * w.length < 1000 * countTwoOne w` (circuit density `b / m > 0.709`). -/
theorem escaping_flat_orbit_twoOne_density {n : ℕ} (hn : n % 2 = 1) (hesc : Escapes n)
    {N₀ : ℕ} (hflat : ∀ i, N₀ ≤ i → orbitCircuit n i = ⟨1, 1⟩ ∨ orbitCircuit n i = ⟨2, 1⟩)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ len ≥ M,
      let w := orbitSubword n N₀ len
      415 * circuitOdds w < 1000 * countTwoOne w ∧
      709 * w.length < 1000 * countTwoOne w := by
  obtain ⟨len, hlen, hgap, _⟩ := escaping_orbit_step_ratio_inf_often hn hesc N₀ M hM
  set w := orbitSubword n N₀ len
  have hfw : FlatWord w := by
    have hmem : ∀ l c, c ∈ orbitSubword n N₀ l → ∃ i, N₀ ≤ i ∧ c = orbitCircuit n i := by
      intro l
      induction l with
      | zero => simp [orbitSubword]
      | succ l ih =>
        intro c hc
        simp only [orbitSubword, List.mem_append, List.mem_singleton] at hc
        rcases hc with h1 | rfl
        · exact ih c h1
        · exact ⟨N₀ + l, by omega, rfl⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := hmem len c hc
    exact hflat i hi
  have hbij := Collatz.Wave15D.flat_signature_bijection hfw
  -- `K = a + 2b`, `S = 2a + 3b`, `m = a + b`, so `b = 2K - S` and `m = S - K`!
  have hK_pos : 0 < circuitOdds w := by
    have hlen_w : w.length = len := (orbitSubword_path hn N₀ len).2
    have hpath := (orbitSubword_path hn N₀ len).1
    have ⟨hc1, _⟩ := hpath.count_bounds
    change w.length ≤ circuitOdds w at hc1
    omega
  have hKR : (0 : ℝ) < circuitOdds w := by exact_mod_cast hK_pos
  -- Rational bound `S / K < 1585 / 1000` (from `3^200 * 10001 < 2^317 * 10000`):
  have h2_317_nat : 3 ^ 200 * 10001 < 2 ^ 317 * 10000 := by decide +kernel
  have h2_317 : (3 : ℝ) ^ 200 * 10001 < (2 : ℝ) ^ 317 * 10000 := by exact_mod_cast h2_317_nat
  have hlog_317 : (200 : ℝ) * Real.log 3 + 1 / 10001 < 317 * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) h2_317
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h10001 : (1 / 10001 : ℝ) < Real.log 10001 - Real.log 10000 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (-(1 / 10001 : ℝ)) ≠ 0)
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 10000 / 10001)
        (by norm_num; linarith : (10000 / 10001 : ℝ) < Real.exp (-(1 / 10001 : ℝ)))
      rw [Real.log_exp] at hlog
      have hinv : Real.log (10001 / 10000 : ℝ) = -Real.log (10000 / 10001 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hS_lt_1585 : 1000 * circuitSteps w < 1585 * circuitOdds w := by
    have hstep1 : 200 * ((circuitSteps w : ℝ) * Real.log 2 - (circuitOdds w : ℝ) * Real.log 3) <
        (400 / 43218165759 : ℝ) * (circuitOdds w : ℝ) := by linarith
    have hstep2 : (400 / 43218165759 : ℝ) < 1 / 10001 := by norm_num
    have hstep3 : 200 * (circuitSteps w : ℝ) * Real.log 2 <
        (200 * Real.log 3 + 1 / 10001) * (circuitOdds w : ℝ) := by nlinarith
    have hstep4 : 200 * (circuitSteps w : ℝ) * Real.log 2 <
        317 * Real.log 2 * (circuitOdds w : ℝ) := by nlinarith
    have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
    have hstep5 : 200 * (circuitSteps w : ℝ) < 317 * (circuitOdds w : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith : 200 * (circuitSteps w : ℝ) * Real.log 2 <
        317 * (circuitOdds w : ℝ) * Real.log 2) hlog2_pos.le
    have hnat : 200 * circuitSteps w < 317 * circuitOdds w := by exact_mod_cast hstep5
    omega
  refine ⟨len, hlen, ?_, ?_⟩
  · change 415 * circuitOdds w < 1000 * countTwoOne w; omega
  · change 709 * w.length < 1000 * countTwoOne w; omega

/-- **Properly Divergent Orbits (`liminf = ∞`) Have `liminf S/K ≤ log₂ 3` Arbitrarily Tightly:**
For EVERY odd orbit with `∀ B, ∃ N₀, ∀ N ≥ N₀, B ≤ orbitValley n N`, EVERY `ε > 0`, and EVERY
`M ≥ 1`, there exist `N₀` and `len ≥ M` such that
`(circuitSteps (orbitSubword n N₀ len) : ℝ) / (circuitOdds (orbitSubword n N₀ len) : ℝ) < log 3 / log 2 + ε`. -/
theorem divergent_orbit_step_ratio_liminf {n : ℕ} (hn : n % 2 = 1)
    (hdiv : ∀ B, ∃ N₀, ∀ N, N₀ ≤ N → B ≤ orbitValley n N)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) (hM : 1 ≤ M) :
    ∃ N₀ len, M ≤ len ∧
      let w := orbitSubword n N₀ len
      (circuitSteps w : ℝ) / (circuitOdds w : ℝ) < Real.log 3 / Real.log 2 + ε := by
  -- Pick `X : ℕ` large enough that `2 / ((7 * X - 1) * (1/2)) < ε`, i.e. `4 / ε < 7 * X - 1`!
  obtain ⟨X, hX⟩ := exists_nat_gt (max (1 : ℝ) (4 / ε + 1))
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) < X := lt_of_le_of_lt (le_max_left _ _) hX
    exact_mod_cast this.le
  obtain ⟨N₀, hN₀⟩ := hdiv X
  -- Since `hdiv` implies `orbitValley n` is unbounded, find `N₂ > N₀ + M` with `orbitValley n N₂ > orbitValley n N₀`:
  obtain ⟨B₀, hB₀⟩ := max_prefix_bound (orbitValley n) (N₀ + M)
  obtain ⟨N₁, hN₁⟩ := hdiv (max B₀ (orbitValley n N₀) + 1)
  set N₂ := max N₁ (N₀ + M + 1)
  have hgt : N₀ + M < N₂ := by omega
  have hval_ge : orbitValley n N₀ ≤ orbitValley n N₂ := by
    have := hN₁ N₂ (le_max_left _ _); omega
  set len := N₂ - N₀
  have hlen_ge : M ≤ len := by omega
  have hpath := (orbitSubword_path hn N₀ len).1
  rw [show N₀ + len = N₂ by omega] at hpath
  have hne : orbitSubword n N₀ len ≠ [] := by
    intro hnil
    have := (orbitSubword_path hn N₀ len).2
    rw [hnil] at this; simp at this; omega
  have hval_floor : ∀ v ∈ circuitValleys (orbitValley n N₀) (orbitSubword n N₀ len), X ≤ v := by
    intro v hv
    obtain ⟨j, hj1, _, rfl⟩ := mem_valleys_orbitSubword hn N₀ len v hv
    exact hN₀ j hj1
  have hgap := openPath_two_sevenths_e hX1 hpath hne hval_floor
  have h7x_pos : (0 : ℝ) < 7 * (orbitValley n N₀ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ orbitValley n N₀ := by exact_mod_cast hX1.trans (hN₀ N₀ le_rfl)
    linarith
  have hxy_le : 7 * (orbitValley n N₀ : ℝ) - 1 ≤ 7 * (orbitValley n N₂ : ℝ) - 1 := by
    have : (orbitValley n N₀ : ℝ) ≤ orbitValley n N₂ := by exact_mod_cast hval_ge
    linarith
  have hlog_ge : 0 ≤ Real.log (7 * (orbitValley n N₂ : ℝ) - 1) -
      Real.log (7 * (orbitValley n N₀ : ℝ) - 1) :=
    sub_nonneg.mpr (Real.log_le_log h7x_pos hxy_le)
  have h1 : (circuitSteps (orbitSubword n N₀ len) : ℝ) * Real.log 2 -
      (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 3 <
      (2 * (circuitOdds (orbitSubword n N₀ len) : ℝ)) / (7 * (X : ℝ) - 1) := by linarith
  have hK_pos_nat : 0 < circuitOdds (orbitSubword n N₀ len) := by
    have ⟨hc1, _⟩ := hpath.count_bounds
    have hlen_w := (orbitSubword_path hn N₀ len).2
    omega
  have hK_pos : (0 : ℝ) < circuitOdds (orbitSubword n N₀ len) := by exact_mod_cast hK_pos_nat
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  have hkl_pos : (0 : ℝ) < (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2 :=
    mul_pos hK_pos hlog2_pos
  have hdiv' := div_lt_div_of_pos_right h1 hkl_pos
  have hlhs : ((circuitSteps (orbitSubword n N₀ len) : ℝ) * Real.log 2 -
      (circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 3) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) =
      (circuitSteps (orbitSubword n N₀ len) : ℝ) / (circuitOdds (orbitSubword n N₀ len) : ℝ) -
      Real.log 3 / Real.log 2 := by
    field_simp [hK_pos.ne', hlog2_pos.ne']
  have h7X_pos : (0 : ℝ) < 7 * (X : ℝ) - 1 := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    linarith
  have hrhs : ((2 * (circuitOdds (orbitSubword n N₀ len) : ℝ)) / (7 * (X : ℝ) - 1)) /
      ((circuitOdds (orbitSubword n N₀ len) : ℝ) * Real.log 2) =
      2 / ((7 * (X : ℝ) - 1) * Real.log 2) := by
    field_simp [hK_pos.ne', hlog2_pos.ne', h7X_pos.ne']
  rw [hlhs, hrhs] at hdiv'
  have hsmall : 2 / ((7 * (X : ℝ) - 1) * Real.log 2) < ε := by
    rw [div_lt_iff₀ (mul_pos h7X_pos hlog2_pos)]
    have hX_eps : 4 / ε + 1 < (X : ℝ) := lt_of_le_of_lt (le_max_right _ _) hX
    have h4 : 4 < ε * ((X : ℝ) - 1) := by
      have hm := mul_lt_mul_of_pos_left (by linarith : 4 / ε < (X : ℝ) - 1) hε
      rwa [mul_div_cancel₀ _ hε.ne'] at hm
    have h2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
    nlinarith
  exact ⟨N₀, len, hlen_ge, by linarith⟩

/-- **Honest Control-Map Separation Certificate (Wave 16D Test #2):**
Separates `3n + 1`-specific Pillar 2 results from map-general 2-adic obstructions:
1. `nonpos_defect_circuit_strictly_decreases` uses `d = 1`: on `3n + 9`, `DPath 9 1 [⟨1,1⟩] 3`
   has `defectZ [⟨1,1⟩] = 0 ≤ 0` yet strictly INCREASES `1 < 3`!
2. `escaping_orbit_all_iterates_ge_6174023680` is `3n + 1`-specific: `3n + 5` has a nontrivial
   cycle at `23 < 6,174,023,680` (`plus5_two_circuit_cycle`).
3. By contrast, the 2-adic expanding-tail obstruction (`no_orbit_with_expanding_periodic_circuit_tail`)
   is map-general: it holds identically on `5n + 1` (e.g., `2^3 * x_{r+1} = 5^2 * x_r + 1` has
   no `ℕ`-valued solution because `gcd(2^3, 5^2) = 1`!). -/
theorem control_map_separation_wave17e :
    (DPath 9 1 [⟨1, 1⟩] 3 ∧ defectZ [⟨1, 1⟩] = 0 ∧ 1 < 3) ∧
    (DPath 5 23 [⟨2, 1⟩, ⟨1, 1⟩] 23 ∧ 23 < 6174023680) ∧
    (∀ x : ℕ → ℕ, (∀ r, 2 ^ 3 * x (r + 1) = 5 ^ 2 * x r + 1) → False) := by
  refine ⟨⟨.cons ⟨5, by decide, by decide, by norm_num, by norm_num, by decide⟩ (.nil 3),
           by decide, by decide⟩,
         ⟨plus5_two_circuit_cycle, by decide⟩, ?_⟩
  intro x hstep
  have hid : ∀ r, 8 ^ r * (17 * x r + 1) = 25 ^ r * (17 * x 0 + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hs := hstep r
      calc 8 ^ (r + 1) * (17 * x (r + 1) + 1)
          = 8 ^ r * (17 * (2 ^ 3 * x (r + 1)) + 8) := by rw [pow_succ]; ring
        _ = 8 ^ r * (17 * (5 ^ 2 * x r + 1) + 8) := by rw [hs]
        _ = 25 * (8 ^ r * (17 * x r + 1)) := by ring
        _ = 25 * (25 ^ r * (17 * x 0 + 1)) := by rw [ih]
        _ = 25 ^ (r + 1) * (17 * x 0 + 1) := by rw [pow_succ]; ring
  set M := 17 * x 0 + 1
  have hM_pos : 0 < M := by omega
  set r := M + 1
  have hcop : Nat.Coprime (8 ^ r) (25 ^ r) := (by decide : Nat.Coprime 8 25).pow r r
  have hdvd : 8 ^ r ∣ M := hcop.dvd_of_dvd_mul_left ⟨17 * x r + 1, (hid r).symm⟩
  have hle : 8 ^ r ≤ M := Nat.le_of_dvd hM_pos hdvd
  have hlt : M < 8 ^ r := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by decide) r
    omega
  omega

end Pillar2Obstructions

end Collatz.Wave17.MultiSwapCorridorAndEscapeDensity

/-! ## Axiom Audit — Every Public Theorem -/

#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.standardFlatPair_pos_Du
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.bandFlat_of_stripFlat
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.bandFlat_defect_band
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.strip_flat_one_swap_pos_Du_size_bound
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.strip_flat_one_swap_unbalanced_u_no_cycle
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.strip_flat_one_swap_both_sides_balanced
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.multi_swap_invariants
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.multi_swap_defectZ_jump
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.multi_swap_exact_u_v_identities
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.multi_swap_cycle_q_pinning
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.band_flat_multi_swap_neg_Dv_size_bound
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.strip_flat_multi_swap_neg_Dv_size_bound
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.strip_flat_multi_swap_unbalanced_v_no_cycle
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.wide_band_multi_swap_neg_Dv_size_bound
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.disjoint_swaps_give_exponential_family
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.reaches_one_not_escapes
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.conjecture_iff_no_nontrivial_cycle_and_no_escape
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_all_iterates_ge_6174023680
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.nextCircuit_fits
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escape_circuit_decomposition
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.nonpos_defect_circuit_strictly_decreases
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_record_requires_pos_defect
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_inf_pos_defect
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_inf_nontriv
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.no_orbit_with_expanding_periodic_circuit_tail
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_not_eventually_periodic
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_orbit_step_ratio_inf_often
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.escaping_flat_orbit_twoOne_density
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.divergent_orbit_step_ratio_liminf
#print axioms Collatz.Wave17.MultiSwapCorridorAndEscapeDensity.control_map_separation_wave17e
