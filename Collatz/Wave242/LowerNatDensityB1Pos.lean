import Collatz.Wave242.NaturalDensityCliffCollapse

/-!
# Module 6: Crown-Jewel Theorems — Positive Lower Natural Density of `B₁`
# and Single-Subsequence Natural-Density Equivalences for `Collatz.Conjecture`
# and `NoDivergentOrbits`

Combines Module 3 (`Collatz.Wave241.LogDensityBridge`) and Module 5
(`NaturalDensityCliffCollapse`) to establish, purely from `(h_tao : TaoProp114)`
fully kernel-verified with zero custom axioms:
1. `theorem_lower_nat_density_B1_odd_pos`: `\underline{d}_{\mathrm{nat}}(\mathcal{B}_1 \cap \mathbb{O}) > 0`
2. `theorem_lower_nat_density_B1_pos`:
   `∃ c₀ > 0, ∀ X ≥ 1, c₀ * X ≤ #(\mathcal{B}_1 \cap [1, X])`
3. `theorem_collatz_iff_lower_nat_density_exc_zero`:
   `Collatz.Conjecture ↔ LowerNatDensityZeroOdd (fun n => ¬ ReachesOne n)`
4. `theorem_collatz_iff_upper_nat_density_one`:
   `Collatz.Conjecture ↔ \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1`
5. `theorem_no_divergence_iff_lower_nat_density_zero`:
   `NoDivergentOrbits ↔ \underline{d}_{\mathrm{nat}}(\mathcal{D} \cap \mathbb{O}) = 0`
-/

namespace Syracuse3Adic

open scoped BigOperators
open Classical
open Collatz.Theory

/-! ## Section 1: Downward-Forward-Invariance of `ReachesOne`, `¬ ReachesOne`, and `Divergent` -/

theorem downwardForwardInvariant_reachesOne : DownwardForwardInvariant ReachesOne := by
  intro n k hodd hreach _
  exact (reachesOne_syrIter_iff hodd k).mp hreach

theorem downwardForwardInvariant_not_reachesOne :
    DownwardForwardInvariant (fun n => ¬ ReachesOne n) := by
  intro n k hodd hnot _ hreach
  exact hnot ((reachesOne_syrIter_iff hodd k).mpr hreach)

theorem downwardForwardInvariant_divergent : DownwardForwardInvariant Divergent := by
  intro n k _ hdiv _ B
  obtain ⟨K, hK⟩ := hdiv B
  refine ⟨K, fun j hj => ?_⟩
  have h1 := hK (k + j) (by omega)
  rwa [syrIter_add] at h1

/-! ## Section 2: Positive Lower Natural Density of the Collatz Basin `B₁` -/

/-- **Positive Lower Natural Density of `B₁ ∩ 𝕆`:**
Assuming `TaoProp114`, there exists `c₀ > 0` such that for every `X ≥ 1`,
`#((B₁ ∩ 𝕆) ∩ [1, X]) ≥ c₀ * X`. -/
theorem theorem_lower_nat_density_B1_odd_pos (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 1 ≤ X →
      c₀ * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => Odd n ∧ ReachesOne n)).card : ℝ) := by
  have hnot_log : ¬ LowerLogDensityZeroOdd ReachesOne := by
    intro hzero
    obtain ⟨c, hc, X₀, hlower⟩ := theorem_3A_lower_log_density_B1_pos h_tao
    obtain ⟨X, hX_ge, hX_le⟩ := hzero (c / 2) (half_pos hc) (max X₀ 2)
    have hX_X₀ : X₀ ≤ X := (le_max_left X₀ 2).trans hX_ge
    have hX_2 : 2 ≤ X := (le_max_right X₀ 2).trans hX_ge
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hge := hlower X hX_X₀
    nlinarith
  have hnot_nat : ¬ LowerNatDensityZeroOdd ReachesOne := by
    intro hnat
    exact hnot_log
      ((theorem_natural_density_cliff_collapse h_tao ReachesOne
        downwardForwardInvariant_reachesOne).mp hnat)
  unfold LowerNatDensityZeroOdd at hnot_nat
  push Not at hnot_nat
  obtain ⟨c₁, hc₁, X₀, hge⟩ := hnot_nat
  set c₀ : ℝ := min c₁ ((max X₀ 1 : ℕ) : ℝ)⁻¹
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < max X₀ 1)))
  refine ⟨c₀, hc₀_pos, fun X hX => ?_⟩
  by_cases hbig : X₀ ≤ X
  · have h1 : c₀ * (X : ℝ) ≤ c₁ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg X)
    exact h1.trans (hge X hbig).le
  · have h1mem : 1 ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ ReachesOne n) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hX⟩, by decide, ⟨0, rfl⟩⟩
    have hcard_ge1 : (1 : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => Odd n ∧ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1mem⟩
    have hX_le_max : (X : ℝ) ≤ ((max X₀ 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ max X₀ 1)
    have hmax_pos : (0 : ℝ) < ((max X₀ 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max X₀ 1)
    have hmul : ((max X₀ 1 : ℕ) : ℝ)⁻¹ * (X : ℝ) ≤ 1 := by
      calc ((max X₀ 1 : ℕ) : ℝ)⁻¹ * (X : ℝ)
          ≤ ((max X₀ 1 : ℕ) : ℝ)⁻¹ * ((max X₀ 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hX_le_max (by positivity)
        _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
    have hc₀_le : c₀ * (X : ℝ) ≤ ((max X₀ 1 : ℕ) : ℝ)⁻¹ * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg X)
    exact (hc₀_le.trans hmul).trans hcard_ge1

/-- **Crown-Jewel Theorem 1 (Positive Lower Natural Density of the Collatz Basin `B₁`):**
Assuming `TaoProp114`, there exists `c₀ > 0` such that for **every** integer `X ≥ 1`,
`#(B₁ ∩ [1, X]) ≥ c₀ * X` (i.e. `\underline{d}_{\mathrm{nat}}(\mathcal{B}_1) > 0`). -/
theorem theorem_lower_nat_density_B1_pos (h_tao : TaoProp114) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 1 ≤ X →
      c₀ * (X : ℝ) ≤ (((Finset.Icc 1 X).filter ReachesOne).card : ℝ) := by
  obtain ⟨c₀, hc₀, hodd⟩ := theorem_lower_nat_density_B1_odd_pos h_tao
  refine ⟨c₀, hc₀, fun X hX => (hodd X hX).trans ?_⟩
  have hsub : (Finset.Icc 1 X).filter (fun n => Odd n ∧ ReachesOne n) ⊆
      (Finset.Icc 1 X).filter ReachesOne := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-! ## Section 3: Single-Subsequence Natural-Density Equivalences for Collatz & Half 1 -/

/-- Exact equivalence between `Collatz.Conjecture` and zero lower natural density of
odd counterexamples (`\underline{d}_{\mathrm{nat}}(\mathbb{O} \setminus \mathcal{B}_1) = 0`). -/
theorem theorem_collatz_iff_lower_nat_density_exc_zero (h_tao : TaoProp114) :
    Collatz.Conjecture ↔ LowerNatDensityZeroOdd (fun n => ¬ ReachesOne n) := by
  rw [theorem_zero_density_counterexample_impossibility h_tao]
  rw [theorem_natural_density_cliff_collapse h_tao (fun n => ¬ ReachesOne n)
    downwardForwardInvariant_not_reachesOne]
  unfold LowerLogDensityZeroOdd
  constructor
  · intro hlt ε hε M
    obtain ⟨X, hX, h⟩ := hlt ε hε M
    refine ⟨X, hX, ?_⟩
    convert h.le using 1
    congr 1; ext n; simp
  · intro hle c hc M
    obtain ⟨X, hX, h⟩ := hle (c / 2) (half_pos hc) (max M 2)
    have hX_M : M ≤ X := (le_max_left M 2).trans hX
    have hX_2 : 2 ≤ X := (le_max_right M 2).trans hX
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have h' : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n), (1 : ℝ) / (n : ℝ) ≤
        c / 2 * Real.log (X : ℝ) := by
      convert h using 1
      congr 1; ext n; simp
    refine ⟨X, hX_M, ?_⟩
    nlinarith

/-- **Crown-Jewel Theorem 2 (Single-Subsequence Equivalence `Collatz.Conjecture ↔ \overline{d}_{\mathrm{nat}}(\mathcal{B}_1) = 1`):**
Assuming `TaoProp114`, the Collatz Conjecture holds if and only if there exists a sequence of
scales `X_k → ∞` along which `#(B₁ ∩ [1, X_k]) / X_k → 1`. -/
theorem theorem_collatz_iff_upper_nat_density_one (h_tao : TaoProp114) :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (1 - ε) * (X : ℝ) ≤ (((Finset.Icc 1 X).filter ReachesOne).card : ℝ) := by
  constructor
  · intro hconj ε hε M
    refine ⟨max M 1, le_max_left M 1, ?_⟩
    have hfull : (Finset.Icc 1 (max M 1)).filter ReachesOne = Finset.Icc 1 (max M 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
      intro hx
      exact hconj x (by omega)
    rw [hfull, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    have hX_pos : (0 : ℝ) < ((max M 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < max M 1)
    nlinarith
  · intro hupper
    rw [theorem_collatz_iff_lower_nat_density_exc_zero h_tao]
    intro ε hε M
    obtain ⟨X, hX, hcard⟩ := hupper ε hε M
    refine ⟨X, hX, ?_⟩
    have hdisj : Disjoint ((Finset.Icc 1 X).filter ReachesOne)
        ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    have hunion : (Finset.Icc 1 X).filter ReachesOne ∪
        (Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n) = Finset.Icc 1 X := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hpart : ((Finset.Icc 1 X).filter ReachesOne).card +
        ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card = X := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Icc]
      omega
    have hsub : (Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n) ⊆
        (Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    have hle_not : (((Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hpart_real : (((Finset.Icc 1 X).filter ReachesOne).card : ℝ) +
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne n)).card : ℝ) = (X : ℝ) := by
      exact_mod_cast hpart
    have hbound : (((Finset.Icc 1 X).filter (fun n => Odd n ∧ ¬ ReachesOne n)).card : ℝ) ≤
        ε * (X : ℝ) := by linarith
    convert hbound using 2
    congr 1; ext n; simp

/-- **Crown-Jewel Theorem 3 (Half 1 Equivalence `NoDivergentOrbits ↔ \underline{d}_{\mathrm{nat}}(\mathcal{D} \cap \mathbb{O}) = 0`):**
Assuming `TaoProp114`, there are no divergent Syracuse orbits if and only if the set of odd
divergent integers has lower natural density `0`. -/
theorem theorem_no_divergence_iff_lower_nat_density_zero (h_tao : TaoProp114) :
    NoDivergentOrbits ↔
      ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
        (((Finset.Icc 1 X).filter (fun n => Odd n ∧ Divergent n)).card : ℝ) ≤ ε * (X : ℝ) := by
  change NoDivergentOrbits ↔ LowerNatDensityZeroOdd Divergent
  rw [theorem_natural_density_cliff_collapse h_tao Divergent downwardForwardInvariant_divergent]
  rw [theorem_no_divergent_orbits_iff_zero_log_density h_tao]
  unfold LowerLogDensityZeroOdd
  constructor
  · intro hlt ε hε M
    obtain ⟨X, hX, h⟩ := hlt ε hε M
    exact ⟨X, hX, h.le⟩
  · intro hle c hc M
    obtain ⟨X, hX, h⟩ := hle (c / 2) (half_pos hc) (max M 2)
    have hX_M : M ≤ X := (le_max_left M 2).trans hX
    have hX_2 : 2 ≤ X := (le_max_right M 2).trans hX
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    refine ⟨X, hX_M, ?_⟩
    nlinarith

end Syracuse3Adic

#print axioms Syracuse3Adic.downwardForwardInvariant_reachesOne
#print axioms Syracuse3Adic.downwardForwardInvariant_not_reachesOne
#print axioms Syracuse3Adic.downwardForwardInvariant_divergent
#print axioms Syracuse3Adic.theorem_lower_nat_density_B1_odd_pos
#print axioms Syracuse3Adic.theorem_lower_nat_density_B1_pos
#print axioms Syracuse3Adic.theorem_collatz_iff_lower_nat_density_exc_zero
#print axioms Syracuse3Adic.theorem_collatz_iff_upper_nat_density_one
#print axioms Syracuse3Adic.theorem_no_divergence_iff_lower_nat_density_zero
