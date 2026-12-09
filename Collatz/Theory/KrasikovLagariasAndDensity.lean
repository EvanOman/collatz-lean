import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic
import Collatz.Statement

/-!
# Natural and logarithmic densities, and retarded counting inequalities

The density API concerns sets of positive integers through a natural cutoff. The abstract
growth theorems propagate a discounted row certificate on a natural grid or in real time.
A modulo-27 certificate then gives an unconditional lower bound for the number of positive
integers whose ordinary Collatz orbit reaches one.
-/

open Filter Finset

namespace Collatz.Theory

/-! ## Natural density -/

/-- Number of positive members of `S` up to and including `X`. -/
noncomputable def countingFn (S : Set ℕ) (X : ℕ) : ℕ := by
  classical exact ((Ioc 0 X).filter (· ∈ S)).card

/-- The proportion of `[1,X]` occupied by `S`, with value zero at `X = 0`. -/
noncomputable def naturalDensityRatio (S : Set ℕ) (X : ℕ) : ℝ := (countingFn S X : ℝ) / X

noncomputable def lowerNaturalDensity (S : Set ℕ) : ℝ := liminf (naturalDensityRatio S) atTop

noncomputable def upperNaturalDensity (S : Set ℕ) : ℝ := limsup (naturalDensityRatio S) atTop

def HasNaturalDensity (S : Set ℕ) (d : ℝ) : Prop := Tendsto (naturalDensityRatio S) atTop (nhds d)

theorem countingFn_le (S : Set ℕ) (X : ℕ) : countingFn S X ≤ X := by
  classical simpa [countingFn] using card_filter_le (Ioc 0 X) (· ∈ S)

theorem countingFn_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) :
    countingFn S X ≤ countingFn T X := by
  classical exact card_le_card (fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, h (mem_filter.1 hx).2⟩)

theorem naturalDensityRatio_nonneg (S : Set ℕ) (X : ℕ) : 0 ≤ naturalDensityRatio S X := by
  unfold naturalDensityRatio
  positivity

theorem naturalDensityRatio_le_one (S : Set ℕ) (X : ℕ) : naturalDensityRatio S X ≤ 1 := by
  rcases X.eq_zero_or_pos with rfl | hX
  · simp [naturalDensityRatio]
  · exact (div_le_one (by exact_mod_cast hX)).2 (by exact_mod_cast countingFn_le S X)

private theorem ratio_bddAbove (S : Set ℕ) : atTop.IsBoundedUnder (· ≤ ·) (naturalDensityRatio S) :=
  isBoundedUnder_of_eventually_le (.of_forall (naturalDensityRatio_le_one S))

private theorem ratio_bddBelow (S : Set ℕ) : atTop.IsBoundedUnder (· ≥ ·) (naturalDensityRatio S) :=
  isBoundedUnder_of_eventually_ge (.of_forall (naturalDensityRatio_nonneg S))

theorem lowerNaturalDensity_nonneg (S : Set ℕ) : 0 ≤ lowerNaturalDensity S :=
  le_liminf_of_le (ratio_bddAbove S).isCoboundedUnder_ge (.of_forall (naturalDensityRatio_nonneg S))

theorem upperNaturalDensity_le_one (S : Set ℕ) : upperNaturalDensity S ≤ 1 :=
  limsup_le_of_le (ratio_bddBelow S).isCoboundedUnder_le (.of_forall (naturalDensityRatio_le_one S))

theorem lowerNaturalDensity_le_upperNaturalDensity (S : Set ℕ) :
    lowerNaturalDensity S ≤ upperNaturalDensity S := liminf_le_limsup (ratio_bddAbove S) (ratio_bddBelow S)

theorem naturalDensityRatio_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) :
    naturalDensityRatio S X ≤ naturalDensityRatio T X :=
  div_le_div_of_nonneg_right (by exact_mod_cast countingFn_mono h X) (by positivity)

theorem lowerNaturalDensity_mono {S T : Set ℕ} (h : S ⊆ T) :
    lowerNaturalDensity S ≤ lowerNaturalDensity T :=
  liminf_le_liminf (.of_forall (naturalDensityRatio_mono h)) (ratio_bddBelow S)
    (ratio_bddAbove T).isCoboundedUnder_ge

theorem upperNaturalDensity_mono {S T : Set ℕ} (h : S ⊆ T) :
    upperNaturalDensity S ≤ upperNaturalDensity T :=
  limsup_le_limsup (.of_forall (naturalDensityRatio_mono h)) (ratio_bddBelow S).isCoboundedUnder_le
    (ratio_bddAbove T)

theorem HasNaturalDensity.lower_eq {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) :
    lowerNaturalDensity S = d := h.liminf_eq

theorem HasNaturalDensity.upper_eq {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) :
    upperNaturalDensity S = d := h.limsup_eq

theorem countingFn_add_compl (S : Set ℕ) (X : ℕ) :
    countingFn S X + countingFn Sᶜ X = X := by
  classical simpa [countingFn] using (Ioc 0 X).card_filter_add_card_filter_not (· ∈ S)

private theorem ratio_compl (S : Set ℕ) : naturalDensityRatio Sᶜ =ᶠ[atTop] (fun X => 1 - naturalDensityRatio S X) := by
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hh : (countingFn S X : ℝ) + countingFn Sᶜ X = X := by exact_mod_cast countingFn_add_compl S X
  unfold naturalDensityRatio
  field_simp [show (X : ℝ) ≠ 0 by positivity]
  linarith

theorem HasNaturalDensity.compl {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) :
    HasNaturalDensity Sᶜ (1 - d) :=
  (tendsto_const_nhds.sub h).congr' (ratio_compl S).symm

theorem lowerNaturalDensity_add_upperNaturalDensity_compl (S : Set ℕ) :
    lowerNaturalDensity S + upperNaturalDensity Sᶜ = 1 := by
  unfold lowerNaturalDensity upperNaturalDensity
  rw [limsup_congr (ratio_compl S), limsup_const_sub atTop _ 1 (ratio_bddAbove S).isCoboundedUnder_ge
    (ratio_bddBelow S)]
  ring

theorem disjoint_positive_lower_density_prevents_upper_one {A B : Set ℕ} (hab : Disjoint A B)
    (hB : 0 < lowerNaturalDensity B) :
    upperNaturalDensity A ≤ 1 - lowerNaturalDensity B ∧ 1 - lowerNaturalDensity B < 1 := by
  have hu := upperNaturalDensity_mono (show A ⊆ Bᶜ from fun _ ha hb => Set.disjoint_left.1 hab ha hb)
  have hc := lowerNaturalDensity_add_upperNaturalDensity_compl B
  constructor <;> linarith

theorem countingFn_union_of_disjoint {A B : Set ℕ} (hab : Disjoint A B) (X : ℕ) :
    countingFn (A ∪ B) X = countingFn A X + countingFn B X := by
  classical
  unfold countingFn
  simp only [Set.mem_union, ← filter_union_right]
  apply card_union_of_disjoint
  exact disjoint_filter.2 fun _ _ ha hb => Set.disjoint_left.1 hab ha hb

private theorem ratio_union_disjoint {A B : Set ℕ} (hab : Disjoint A B) :
    naturalDensityRatio (A ∪ B) = naturalDensityRatio A + naturalDensityRatio B := by
  funext X
  simp [naturalDensityRatio, countingFn_union_of_disjoint hab, add_div]

theorem HasNaturalDensity.disjoint_union {A B : Set ℕ} {a b : ℝ}
    (hA : HasNaturalDensity A a) (hB : HasNaturalDensity B b) (hab : Disjoint A B) :
    HasNaturalDensity (A ∪ B) (a + b) := by
  unfold HasNaturalDensity
  rw [ratio_union_disjoint hab]
  exact hA.add hB

theorem disjoint_lower_density_add_le {A B : Set ℕ} (hab : Disjoint A B) :
    lowerNaturalDensity A + lowerNaturalDensity B ≤ lowerNaturalDensity (A ∪ B) := by
  unfold lowerNaturalDensity
  rw [ratio_union_disjoint hab]
  exact le_liminf_add (ratio_bddBelow A) (ratio_bddAbove A) (ratio_bddBelow B)
    (ratio_bddAbove B).isCoboundedUnder_ge

theorem HasNaturalDensity.of_finset (F : Finset ℕ) : HasNaturalDensity (F : Set ℕ) 0 := by
  classical
  apply squeeze_zero (naturalDensityRatio_nonneg _)
    (g := fun X : ℕ => (F.card : ℝ) / X) _ (tendsto_const_div_atTop_nhds_zero_nat _)
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : countingFn (F : Set ℕ) X ≤ F.card := by
    unfold countingFn
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx
    exact hx.2
  exact_mod_cast hc

theorem upperNaturalDensity_union_le (A B : Set ℕ) :
    upperNaturalDensity (A ∪ B) ≤ upperNaturalDensity A + upperNaturalDensity B := by
  classical
  have h : ∀ X, naturalDensityRatio (A ∪ B) X ≤ (naturalDensityRatio A + naturalDensityRatio B) X := by
    intro X
    simp only [Pi.add_apply, naturalDensityRatio, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcard : countingFn (A ∪ B) X ≤ countingFn A X + countingFn B X := by
      unfold countingFn
      simp only [Set.mem_union, ← filter_union_right]
      exact card_union_le _ _
    exact_mod_cast hcard
  exact (limsup_le_limsup (.of_forall h) (ratio_bddBelow _).isCoboundedUnder_le
    (isBoundedUnder_le_add (ratio_bddAbove A) (ratio_bddAbove B))).trans
    (limsup_add_le (ratio_bddBelow A) (ratio_bddAbove A) (ratio_bddBelow B).isCoboundedUnder_le
      (ratio_bddAbove B))

theorem upperNaturalDensity_union_finset (S : Set ℕ) (F : Finset ℕ) :
    upperNaturalDensity (S ∪ (F : Set ℕ)) = upperNaturalDensity S := by
  apply le_antisymm _ (upperNaturalDensity_mono Set.subset_union_left)
  simpa [(HasNaturalDensity.of_finset F).upper_eq] using upperNaturalDensity_union_le S F

theorem lowerNaturalDensity_diff_finset (S : Set ℕ) (F : Finset ℕ) :
    lowerNaturalDensity (S \ (F : Set ℕ)) = lowerNaturalDensity S := by
  have h := lowerNaturalDensity_add_upperNaturalDensity_compl (S \ (F : Set ℕ))
  rw [Set.compl_sdiff, Set.union_comm (F : Set ℕ), upperNaturalDensity_union_finset] at h
  linarith [lowerNaturalDensity_add_upperNaturalDensity_compl S]

theorem upperNaturalDensity_diff_finset (S : Set ℕ) (F : Finset ℕ) :
    upperNaturalDensity (S \ (F : Set ℕ)) = upperNaturalDensity S := by
  apply le_antisymm (upperNaturalDensity_mono Set.sdiff_subset) _
  rw [← upperNaturalDensity_union_finset (S \ (F : Set ℕ)) F]
  apply upperNaturalDensity_mono
  intro x hx
  by_cases hf : x ∈ F
  · exact Or.inr hf
  · exact Or.inl ⟨hx, hf⟩

theorem lowerNaturalDensity_union_finset (S : Set ℕ) (F : Finset ℕ) :
    lowerNaturalDensity (S ∪ (F : Set ℕ)) = lowerNaturalDensity S := by
  have h := lowerNaturalDensity_add_upperNaturalDensity_compl (S ∪ (F : Set ℕ))
  have he : (S ∪ (F : Set ℕ))ᶜ = Sᶜ \ (F : Set ℕ) := by ext x; simp
  rw [he, upperNaturalDensity_diff_finset] at h
  linarith [lowerNaturalDensity_add_upperNaturalDensity_compl S]

private theorem arithProg_count_error (m r X : ℕ) (hm : 0 < m) :
    (X : ℝ) / m - 1 ≤ countingFn {n | n ≡ r [MOD m]} X ∧
      (countingFn {n | n ≡ r [MOD m]} X : ℝ) ≤ (X : ℝ) / m + 1 := by
  classical
  let u : ℚ := ((X : ℚ) - r) / m
  let v : ℚ := (0 - (r : ℚ)) / m
  have hvu : v ≤ u := by dsimp [v,u]; gcongr; positivity
  have hc : (countingFn {n | n ≡ r [MOD m]} X : ℤ) = ⌊u⌋ - ⌊v⌋ := by
    rw [← max_eq_left (sub_nonneg.2 (Int.floor_mono hvu))]
    simpa [countingFn, u, v] using Nat.Ioc_filter_modEq_card 0 X hm r
  have hc' : (countingFn {n | n ≡ r [MOD m]} X : ℚ) = ⌊u⌋ - (⌊v⌋ : ℚ) := by exact_mod_cast hc
  have huv : u - v = (X : ℚ) / m := by dsimp [u,v]; ring
  have hl : (X : ℚ) / m - 1 ≤ countingFn {n | n ≡ r [MOD m]} X := by
    linarith [Int.lt_floor_add_one u, Int.floor_le v]
  have hh : (countingFn {n | n ≡ r [MOD m]} X : ℚ) ≤ (X : ℚ) / m + 1 := by
    linarith [Int.floor_le u, Int.lt_floor_add_one v]
  rify at hl hh
  exact ⟨hl, hh⟩

/-- Every residue class has density `1 / m`, including when the representative exceeds `m`. -/
theorem hasNaturalDensity_arithProg (m r : ℕ) (hm : 0 < m) :
    HasNaturalDensity {n | n ≡ r [MOD m]} (1 / (m : ℝ)) := by
  have hz := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hd : Tendsto (fun _ : ℕ => 1 / (m : ℝ)) atTop (nhds (1 / (m : ℝ))) := tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hd.sub hz) (by simpa using hd.add hz)
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have h := (arithProg_count_error m r X hm).1
    unfold naturalDensityRatio
    rw [le_div_iff₀ (by exact_mod_cast hX)]
    convert h using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have h := (arithProg_count_error m r X hm).2
    unfold naturalDensityRatio
    rw [div_le_iff₀ (by exact_mod_cast hX)]
    convert h using 1
    field_simp

/-! ## Logarithmic density and Abel summation -/

/-- The harmonic weight of the positive elements of `S` through `X`. -/
noncomputable def logSum (S : Set ℕ) (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Ioc 0 X).filter (· ∈ S), (n : ℝ)⁻¹

/-- The logarithmic density ratio, with Lean's total division at the initial indices. -/
noncomputable def logDensityRatio (S : Set ℕ) (X : ℕ) : ℝ :=
  logSum S X / Real.log X

noncomputable def lowerLogDensity (S : Set ℕ) : ℝ := liminf (logDensityRatio S) atTop

noncomputable def upperLogDensity (S : Set ℕ) : ℝ := limsup (logDensityRatio S) atTop

/-- Existence of the logarithmic density as a limit. -/
def HasLogDensity (S : Set ℕ) (d : ℝ) : Prop := Tendsto (logDensityRatio S) atTop (nhds d)

/-- The discrete Abel transform written with positive kernel and boundary at `X + 1`. -/
private noncomputable def abelWeight (u : ℕ → ℝ) (X : ℕ) : ℝ :=
  u X / (X + 1) + ∑ k ∈ range X, u (k + 1) * ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹)

private theorem abelWeight_succ (u : ℕ → ℝ) (n : ℕ) :
    abelWeight u (n + 1) = abelWeight u n + (u (n + 1) - u n) / (n + 1) := by
  simp only [abelWeight, sum_range_succ, Nat.cast_add_one]
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
  ring

private theorem logSum_eq_abelWeight (S : Set ℕ) (X : ℕ) :
    logSum S X = abelWeight (fun n ↦ (countingFn S n : ℝ)) X := by
  classical
  induction X with
  | zero => simp [logSum, countingFn, abelWeight]
  | succ n ih =>
    rw [abelWeight_succ, ← ih]
    simp only [logSum, countingFn, ← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n)]
    by_cases hn : n + 1 ∈ S <;> simp [filter_insert, hn, div_eq_mul_inv, add_comm]

/-- Finite Abel summation relating logarithmic weights to ordinary counts, valid also at zero. -/
theorem logSum_eq_abel (S : Set ℕ) (X : ℕ) :
    logSum S X = (countingFn S X : ℝ) / (X + 1) +
      ∑ k ∈ range X, (countingFn S (k + 1) : ℝ) * ((k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹) :=
  logSum_eq_abelWeight S X

private theorem abelWeight_mono {u v : ℕ → ℝ} (h : ∀ n, u n ≤ v n) (X : ℕ) :
    abelWeight u X ≤ abelWeight v X := by
  unfold abelWeight
  refine add_le_add (div_le_div_of_nonneg_right (h _) (by positivity)) (sum_le_sum ?_)
  intro i _
  exact mul_le_mul_of_nonneg_right (h _) (sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith)))

private theorem abelWeight_affine (d C : ℝ) (n : ℕ) :
    abelWeight (fun k ↦ d * k - C) n = d * (harmonic n : ℝ) - C := by
  induction n with
  | zero => simp [abelWeight]
  | succ n ih =>
    rw [abelWeight_succ, ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- A uniform affine count estimate transfers to harmonic weights with the same additive error. -/
theorem logSum_ge_of_countingFn_ge (S : Set ℕ) {d C : ℝ}
    (h : ∀ k : ℕ, d * k - C ≤ countingFn S k) (n : ℕ) :
    d * (harmonic n : ℝ) - C ≤ logSum S n := by
  rw [logSum_eq_abelWeight, ← abelWeight_affine]
  exact abelWeight_mono h n

private theorem logSum_nonneg (S : Set ℕ) (n : ℕ) : 0 ≤ logSum S n := by
  classical
  exact sum_nonneg fun _ _ ↦ by positivity

private theorem logSum_le_harmonic (S : Set ℕ) (n : ℕ) : logSum S n ≤ harmonic n := by
  classical
  have hI : Ioc 0 n = Icc 1 n := by ext k; simp; omega
  simp only [logSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, hI]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ ↦ by positivity)

private theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem logRatio_eventually_nonneg (S : Set ℕ) :
    ∀ᶠ n in atTop, 0 ≤ logDensityRatio S n := by
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  exact div_nonneg (logSum_nonneg S n) hn.le

private theorem logRatio_bddAbove (S : Set ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (logDensityRatio S) := by
  apply isBoundedUnder_of_eventually_le (a := 2)
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 1] with n hn
  apply (div_le_iff₀ (by linarith : 0 < Real.log (n : ℝ))).2
  linarith [logSum_le_harmonic S n, harmonic_le_one_add_log n]

private theorem logRatio_bddBelow (S : Set ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (logDensityRatio S) :=
  isBoundedUnder_of_eventually_ge (logRatio_eventually_nonneg S)

/-- Lower natural density is at most lower logarithmic density. -/
theorem lowerNaturalDensity_le_lowerLogDensity (S : Set ℕ) :
    lowerNaturalDensity S ≤ lowerLogDensity S := by
  have hlog := tendsto_log_nat_atTop.eventually_gt_atTop 1
  apply (le_liminf_iff (logRatio_bddAbove S).isCoboundedUnder_ge (logRatio_bddBelow S)).2
  intro b hb
  by_cases hb₀ : b < 0
  · exact (logRatio_eventually_nonneg S).mono fun n hn ↦ hb₀.trans_le hn
  obtain ⟨d, hbd, hd⟩ := _root_.exists_between hb
  have hd₀ : 0 ≤ d := by linarith
  have hnat : ∀ᶠ n in atTop, 0 ≤ naturalDensityRatio S n :=
    .of_forall fun n ↦ by unfold naturalDensityRatio; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_lt_of_lt_liminf hd (isBoundedUnder_of_eventually_ge hnat))
  let C : ℝ := d * N
  have hcount (n : ℕ) : d * n - C ≤ countingFn S n := by
    by_cases hn : N ≤ n ∧ 0 < n
    · have hdn := (lt_div_iff₀ (Nat.cast_pos.mpr hn.2)).1 (hN n hn.1)
      have : 0 ≤ C := mul_nonneg hd₀ (Nat.cast_nonneg _)
      linarith
    · have hle : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle hd₀)).trans (Nat.cast_nonneg _)
  have hc : Tendsto (fun n : ℕ ↦ d - C / Real.log n) atTop (nhds d) := by
    simpa using (tendsto_log_nat_atTop.const_div_atTop C).const_sub d
  filter_upwards [hc.eventually_const_lt hbd, hlog, eventually_gt_atTop (0 : ℕ)] with n hn hl hn₀
  have hle : Real.log (n : ℝ) ≤ (harmonic n : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr hn₀) (by exact_mod_cast Nat.le_succ n)).trans
      (log_add_one_le_harmonic n)
  apply hn.trans_le
  apply (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).2
  rw [sub_mul, div_mul_cancel₀ _ (by linarith)]
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hle hd₀) _).trans
    (logSum_ge_of_countingFn_ge S hcount n)

theorem logSum_add_compl (S : Set ℕ) (n : ℕ) :
    logSum S n + logSum Sᶜ n = harmonic n := by
  classical
  have hI : Ioc 0 n = Icc 1 n := by ext k; simp; omega
  simp only [logSum, Set.mem_compl_iff, sum_filter_add_sum_filter_not, hI,
    harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private theorem logRatio_add_compl_tendsto (S : Set ℕ) :
    Tendsto (logDensityRatio S + logDensityRatio Sᶜ) atTop (nhds 1) := by
  have heq (n : ℕ) : (logDensityRatio S + logDensityRatio Sᶜ) n =
      (harmonic n : ℝ) / Real.log n := by
    simp only [Pi.add_apply, logDensityRatio, ← add_div, logSum_add_compl]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (1 : ℝ))
    (h := fun n : ℕ ↦ 1 / Real.log n + 1) tendsto_const_nhds
    (by simpa using (tendsto_log_nat_atTop.const_div_atTop 1).add_const 1)
  · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
      with n hlog hn
    rw [heq, le_div_iff₀ hlog, one_mul]
    exact (Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.le_succ n)).trans
      (log_add_one_le_harmonic n)
  · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hlog
    rw [heq, div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne', one_mul]
    exact harmonic_le_one_add_log n

/-- Complementary upper and lower logarithmic densities sum to one. -/
theorem upperLogDensity_add_lowerLogDensity_compl (S : Set ℕ) :
    upperLogDensity S + lowerLogDensity Sᶜ = 1 := by
  have h := logRatio_add_compl_tendsto S
  exact le_antisymm ((le_limsup_add (logRatio_bddAbove S) (logRatio_bddBelow S).isCoboundedUnder_le
    (logRatio_bddAbove Sᶜ) (logRatio_bddBelow Sᶜ)).trans_eq h.limsup_eq)
    (h.liminf_eq.symm.trans_le (liminf_add_le (logRatio_bddBelow S) (logRatio_bddAbove S)
      (logRatio_bddBelow Sᶜ) (logRatio_bddAbove Sᶜ).isCoboundedUnder_ge))

theorem upperLogDensity_le_upperNaturalDensity (S : Set ℕ) :
    upperLogDensity S ≤ upperNaturalDensity S := by
  have hn := lowerNaturalDensity_add_upperNaturalDensity_compl Sᶜ
  rw [compl_compl] at hn
  linarith [upperLogDensity_add_lowerLogDensity_compl S, lowerNaturalDensity_le_lowerLogDensity Sᶜ]

theorem HasNaturalDensity.hasLogDensity {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) :
    HasLogDensity S d :=
  tendsto_of_le_liminf_of_limsup_le (h.lower_eq.symm.trans_le (lowerNaturalDensity_le_lowerLogDensity S))
    ((upperLogDensity_le_upperNaturalDensity S).trans_eq h.upper_eq) (logRatio_bddAbove S) (logRatio_bddBelow S)

/-! ## Propagation in retarded systems -/

private theorem exists_pos_uniform_floor {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  classical
  let s : Finset ℝ := insert 1 (univ.image f)
  have hs : s.Nonempty := ⟨1, mem_insert_self ..⟩
  refine ⟨s.min' hs, ?_, fun i => min'_le s (f i) (mem_insert_of_mem (mem_image_of_mem f (mem_univ i)))⟩
  have hm := min'_mem s hs
  rcases mem_insert.mp hm with h | h
  · rw [h]
    norm_num
  · obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact hi ▸ hf i

/-- Propagation from a normalized initial floor. The state space may be infinite:
only the outgoing edge set at each state needs to be finite. -/
theorem retarded_system_bound_of_floor {ι ε : Type*}
    (edges : ι → Finset ε) (dst : ι → ε → ι) (delay : ι → ε → ℕ)
    (A : ι → ε → ℝ) (w : ι → ℝ) (φ : ι → ℕ → ℝ) (base : ℝ) (D : ℕ)
    (hbase_gt : 1 < base) (_hw : ∀ i, 0 < w i)
    (hd : ∀ i e, e ∈ edges i → 0 < delay i e ∧ delay i e ≤ D)
    (hA : ∀ i e, e ∈ edges i → 0 ≤ A i e)
    (hcert : ∀ i, w i ≤ ∑ e ∈ edges i, A i e * w (dst i e) / base ^ delay i e)
    (c : ℝ) (hc : 0 < c)
    (hfloor : ∀ i n, n ≤ D → c * w i * base ^ n ≤ φ i n)
    (hrec : ∀ i n, D < n →
      ∑ e ∈ edges i, A i e * φ (dst i e) (n - delay i e) ≤ φ i n) :
    ∀ i n, c * w i * base ^ n ≤ φ i n := by
  have hb : 0 < base := lt_trans zero_lt_one hbase_gt
  intro i n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hn : n ≤ D
    · exact hfloor i n hn
    · calc
        c * w i * base ^ n = (c * base ^ n) * w i := by ring
        _ ≤ (c * base ^ n) * ∑ e ∈ edges i, A i e * w (dst i e) / base ^ delay i e :=
          mul_le_mul_of_nonneg_left (hcert i) (by positivity)
        _ = ∑ e ∈ edges i, (c * base ^ n) * (A i e * w (dst i e) / base ^ delay i e) :=
          mul_sum ..
        _ ≤ ∑ e ∈ edges i, A i e * φ (dst i e) (n - delay i e) := by
          apply sum_le_sum
          intro e he
          obtain ⟨hpos, hle⟩ := hd i e he
          have hp : base ^ n = base ^ (n - delay i e) * base ^ delay i e := by
            rw [← pow_add, Nat.sub_add_cancel (by omega : delay i e ≤ n)]
          calc
            _ = A i e * (c * w (dst i e) * base ^ (n - delay i e)) := by
              rw [hp]
              field_simp [hb.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih _ (by omega) (dst i e)) (hA i e he)
        _ ≤ φ i n := hrec i n (by omega)

/-- A finite retarded system on a natural-number grid grows exponentially whenever its
discounted transition rows dominate a strictly positive weight vector. Distinct edges can
have the same destination. The initial values only need to be positive on the finite base
interval, and the recurrence only starts strictly above that interval. -/
theorem retarded_system_exp_lower_bound {ι ε : Type*} [Fintype ι]
    (edges : ι → Finset ε) (dst : ι → ε → ι) (delay : ι → ε → ℕ)
    (A : ι → ε → ℝ) (w : ι → ℝ) (φ : ι → ℕ → ℝ) (base : ℝ) (D : ℕ)
    (hbase_gt : 1 < base) (hw : ∀ i, 0 < w i)
    (hd : ∀ i e, e ∈ edges i → 0 < delay i e ∧ delay i e ≤ D)
    (hA : ∀ i e, e ∈ edges i → 0 ≤ A i e)
    (hcert : ∀ i, w i ≤ ∑ e ∈ edges i, A i e * w (dst i e) / base ^ delay i e)
    (hbase : ∀ i n, n ≤ D → 0 < φ i n)
    (hrec : ∀ i n, D < n →
      ∑ e ∈ edges i, A i e * φ (dst i e) (n - delay i e) ≤ φ i n) :
    ∃ c : ℝ, 0 < c ∧ ∀ i n, c * w i * base ^ n ≤ φ i n := by
  have hb : 0 < base := lt_trans zero_lt_one hbase_gt
  let f (p : ι × Fin (D + 1)) := φ p.1 p.2 / (w p.1 * base ^ (p.2 : ℕ))
  obtain ⟨c, hc, hf⟩ := exists_pos_uniform_floor f fun p =>
    div_pos (hbase _ _ (by have := p.2.isLt; omega)) (mul_pos (hw _) (pow_pos hb _))
  refine ⟨c, hc, retarded_system_bound_of_floor edges dst delay A w φ base D hbase_gt hw hd hA
    hcert c hc (fun i n hn => ?_) hrec⟩
  have h := hf (i, ⟨n, by omega⟩)
  exact (mul_assoc c (w i) (base ^ n)) ▸
    (le_div_iff₀ (mul_pos (hw i) (pow_pos hb n))).mp h

/-- Continuous-time version allowing genuine real delays (for instance logarithms of
rational scale factors). Finite branching and finitely many states supply a positive
minimum delay. Positivity at time zero and monotonicity supply the initial floor. -/
theorem retarded_system_real_exp_lower_bound {ι ε : Type*} [Fintype ι]
    (edges : ι → Finset ε) (dst : ι → ε → ι) (delay A : ι → ε → ℝ)
    (w : ι → ℝ) (φ : ι → ℝ → ℝ) (base D : ℝ)
    (hbase_gt : 1 < base) (hD : 0 ≤ D) (hw : ∀ i, 0 < w i)
    (hd : ∀ i e, e ∈ edges i → 0 < delay i e ∧ delay i e ≤ D)
    (hA : ∀ i e, e ∈ edges i → 0 ≤ A i e)
    (hcert : ∀ i, w i ≤ ∑ e ∈ edges i, A i e * w (dst i e) / base ^ delay i e)
    (hzero : ∀ i, 0 < φ i 0) (hmono : ∀ i, Monotone (φ i))
    (hrec : ∀ i y, D < y →
      ∑ e ∈ edges i, A i e * φ (dst i e) (y - delay i e) ≤ φ i y) :
    ∃ c : ℝ, 0 < c ∧ ∀ i y, 0 ≤ y → c * w i * base ^ y ≤ φ i y := by
  classical
  have hb : 0 < base := lt_trans zero_lt_one hbase_gt
  obtain ⟨δ, hδ, hδmin⟩ := exists_pos_uniform_floor
    (fun p : (i : ι) × {e // e ∈ edges i} => delay p.1 p.2)
    (fun p => (hd _ _ p.2.property).1)
  obtain ⟨c, hc, hcmin⟩ := exists_pos_uniform_floor
    (fun i => φ i 0 / (w i * base ^ D))
    (fun i => div_pos (hzero i) (mul_pos (hw _) (Real.rpow_pos_of_pos hb _)))
  have hfloor (i : ι) (y : ℝ) (hy : 0 ≤ y) (hyD : y ≤ D) :
      c * w i * base ^ y ≤ φ i y := calc
    _ ≤ c * w i * base ^ D := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase_gt.le hyD) (mul_pos hc (hw i)).le
    _ = c * (w i * base ^ D) := mul_assoc ..
    _ ≤ φ i 0 := (le_div_iff₀ (mul_pos (hw i) (Real.rpow_pos_of_pos hb D))).mp (hcmin i)
    _ ≤ φ i y := hmono i hy
  have hblocks (n : ℕ) : ∀ i y, 0 ≤ y → y ≤ D + (n : ℝ) * δ →
      c * w i * base ^ y ≤ φ i y := by
    induction n with
    | zero => simpa using hfloor
    | succ n ih =>
      intro i y hy hymax
      by_cases hyD : y ≤ D
      · exact hfloor i y hy hyD
      · push_cast at hymax
        calc
          c * w i * base ^ y = (c * base ^ y) * w i := by ring
          _ ≤ (c * base ^ y) * ∑ e ∈ edges i, A i e * w (dst i e) / base ^ delay i e :=
            mul_le_mul_of_nonneg_left (hcert i) (mul_pos hc (Real.rpow_pos_of_pos hb y)).le
          _ = ∑ e ∈ edges i, (c * base ^ y) * (A i e * w (dst i e) / base ^ delay i e) :=
            mul_sum ..
          _ ≤ ∑ e ∈ edges i, A i e * φ (dst i e) (y - delay i e) := by
            apply sum_le_sum
            intro e he
            have hdle := (hd i e he).2
            have hdlo : δ ≤ delay i e := hδmin ⟨i, ⟨e, he⟩⟩
            have hp : base ^ y = base ^ (y - delay i e) * base ^ delay i e := by
              rw [← Real.rpow_add hb, sub_add_cancel]
            calc
              _ = A i e * (c * w (dst i e) * base ^ (y - delay i e)) := by
                rw [hp]
                field_simp [(Real.rpow_pos_of_pos hb (delay i e)).ne']
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (ih (dst i e) _ (by linarith) (by linarith)) (hA i e he)
          _ ≤ φ i y := hrec i y (lt_of_not_ge hyD)
  refine ⟨c, hc, fun i y hy => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (y / δ)
  exact hblocks n i y hy (by linarith [(div_lt_iff₀ hδ).mp hn])

/-! ## Disjoint subtrees of the ordinary Collatz predecessor set -/

/-- Positive integers at most `x` whose ordinary Collatz orbit visits `a`. -/
noncomputable def predecessorCount (a x : ℕ) : ℕ :=
  countingFn {n | ∃ k, Collatz.iter k n = a} x

/-- A deterministic subsequence of the ordinary Collatz trajectory, grouped by residue mod four. -/
def klParent (n : ℕ) : ℕ :=
  if n % 4 = 0 then n / 4 else if n % 2 = 0 then (3 * (n / 2) + 1) / 2 else (3 * n + 1) / 2

/-- A vertex never revisited at a strictly positive time. -/
def klAcyclic (a : ℕ) : Prop := ∀ k : ℕ, (klParent^[k + 1]) a ≠ a

theorem klAcyclic_five : klAcyclic 5 := by
  intro k
  cases k with
  | zero => decide
  | succ k =>
    change (klParent^[k]) 2 ≠ 5
    rw [Function.iterate_fixed (f := klParent) (x := 2) rfl]
    decide

theorem klAcyclic_child {a b : ℕ} (ha : klAcyclic a) (hp : klParent b = a) :
    klAcyclic b := by
  intro k hk
  apply ha k
  rw [← hp, ← Function.iterate_succ_apply, Function.iterate_succ_apply' klParent (k + 1), hk]

/-- Finite backward tree, truncated by the absolute height of the starting integer. -/
noncomputable def klTree (a : ℕ) (X : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 ⌊X⌋₊).filter (fun n ↦ ∃ k : ℕ, (klParent^[k]) n = a)

private theorem mem_klTree {a n : ℕ} {X : ℝ} :
    n ∈ klTree a X ↔ (0 < n ∧ n ≤ ⌊X⌋₊) ∧ ∃ k : ℕ, (klParent^[k]) n = a := by
  classical simp [klTree]

theorem klTree_self {a : ℕ} {X : ℝ} (ha : 0 < a) (hx : (a : ℝ) ≤ X) :
    a ∈ klTree a X :=
  mem_klTree.2 ⟨⟨ha, Nat.le_floor hx⟩, 0, rfl⟩

theorem klTree_mono_child {a b : ℕ} {X Y : ℝ} (hp : klParent b = a) (hXY : X ≤ Y) :
    klTree b X ⊆ klTree a Y := by
  intro n hn
  obtain ⟨⟨hn₀, hnX⟩, k, hk⟩ := mem_klTree.1 hn
  exact mem_klTree.2 ⟨⟨hn₀, hnX.trans (Nat.floor_mono hXY)⟩, k + 1, by
    rw [Function.iterate_succ_apply', hk, hp]⟩

private theorem klTime_unique {a n i j : ℕ} (ha : klAcyclic a)
    (hi : (klParent^[i]) n = a) (hj : (klParent^[j]) n = a) : i = j := by
  have noLater {k l : ℕ} (hkl : k < l) (hk : (klParent^[k]) n = a)
      (hl : (klParent^[l]) n = a) : False := by
    apply ha (l - k - 1)
    rw [← hk, ← Function.iterate_add_apply, show l - k - 1 + 1 + k = l by omega, hl, hk]
  rcases lt_trichotomy i j with h | h | h
  · exact (noLater h hi hj).elim
  · exact h
  · exact (noLater h hj hi).elim

theorem klTree_disjoint {a b c : ℕ} {X Y : ℝ} (ha : klAcyclic a)
    (hb : klParent b = a) (hc : klParent c = a) (hne : b ≠ c) :
    Disjoint (klTree b X) (klTree c Y) := by
  refine Finset.disjoint_left.2 fun _ hn hm ↦ ?_
  obtain ⟨_, k, hk⟩ := mem_klTree.1 hn
  obtain ⟨_, j, hj⟩ := mem_klTree.1 hm
  have heq := klTime_unique ha
    ((Function.iterate_succ_apply' klParent k _).trans ((congrArg klParent hk).trans hb))
    ((Function.iterate_succ_apply' klParent j _).trans ((congrArg klParent hj).trans hc))
  exact hne (hk.symm.trans ((Nat.succ.inj heq) ▸ hj))

private theorem klParent_reachable (n : ℕ) : ∃ k, Collatz.iter k n = klParent n := by
  by_cases h₄ : n % 4 = 0
  · refine ⟨2, ?_⟩
    have h₂ : n % 2 = 0 := by omega
    have hh : n / 2 % 2 = 0 := by omega
    simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, hh, Nat.div_div_eq_div_mul]
  · by_cases h₂ : n % 2 = 0
    · refine ⟨3, ?_⟩
      have hh : n / 2 % 2 ≠ 0 := by omega
      have h₃ : (3 * (n / 2) + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, hh, h₃]
    · refine ⟨2, ?_⟩
      have h₃ : (3 * n + 1) % 2 = 0 := by omega
      simp [Collatz.iter, Collatz.step, klParent, h₄, h₂, h₃]

private theorem klIter_add (k l n : ℕ) :
    Collatz.iter (k + l) n = Collatz.iter k (Collatz.iter l n) := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih => exact ih (Collatz.step n)

private theorem klIter_reachable (k n : ℕ) : ∃ j, Collatz.iter j n = (klParent^[k]) n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := klParent_reachable n
    obtain ⟨j, hj⟩ := ih (klParent n)
    exact ⟨j + l, by rw [klIter_add, hl, hj, Function.iterate_succ_apply]⟩

theorem klTree_five_le_predecessorCount {X : ℝ} {x : ℕ} (h : X ≤ (x : ℝ)) :
    (klTree 5 X).card ≤ predecessorCount 1 x := by
  classical
  unfold predecessorCount countingFn
  apply Finset.card_le_card
  intro n hn
  obtain ⟨⟨hn₀, hnX⟩, k, hk⟩ := mem_klTree.1 hn
  obtain ⟨j, hj⟩ := klIter_reachable k n
  refine mem_filter.2 ⟨mem_Ioc.2 ⟨hn₀, hnX.trans (Nat.floor_le_of_le h)⟩, ?_⟩
  exact ⟨5 + j, by rw [klIter_add, hj, hk]; decide⟩

/-! ## Rational certificate modulo 27 -/

/-- The second inverse branch, normalized back to residue 2 modulo 3. -/
private def klSideNode (a : ℕ) : ℕ :=
  if a % 9 = 2 then 2 * ((2 * a - 1) / 3) else (2 * a - 1) / 3

private def klDelay (a : ℕ) : ℕ := if a % 9 = 2 then 6 else 1

private def klWeightNat (a : ℕ) : ℕ :=
  match a % 27 with
  | 2 => 2462 | 5 => 1023 | 8 => 1450 | 11 => 2078 | 14 => 1182
  | 17 => 2565 | 20 => 2130 | 23 => 1000 | 26 => 1872 | _ => 1

/-- Certified weights on the nine classes congruent to two modulo three, taken modulo 27.
Other residue classes get the default weight one. -/
noncomputable def klResidueWeight (a : ℕ) : ℝ := klWeightNat a

private theorem klWeight_pos (a : ℕ) : 0 < klResidueWeight a := by
  unfold klResidueWeight klWeightNat
  split <;> norm_num

private theorem klWeight_le (a : ℕ) : klResidueWeight a ≤ 3000 := by
  unfold klResidueWeight klWeightNat
  split <;> norm_num

/-- One further ternary digit determines the residue of the divided branch. -/
private theorem klSideNode_mod (a : ℕ) (ha : a % 3 = 2) :
    klSideNode a % 27 = klSideNode (a % 81) % 27 := by
  have h : a % 81 % 9 = a % 9 := by omega
  simp only [klSideNode, h]
  split <;> omega

private theorem klWeight_mod (a b : ℕ) (h : a % 27 = b % 27) : klWeightNat a = klWeightNat b := by
  unfold klWeightNat
  rw [h]

private theorem klCertificate (a : ℕ) (ha : a % 3 = 2) :
    klResidueWeight a ≤ klResidueWeight (4 * a) / (41 / 40 : ℝ) ^ 29 +
      (if a % 9 = 5 then 0 else klResidueWeight (klSideNode a) / (41 / 40 : ℝ) ^ (klDelay a)) := by
  have table : ∀ z : Fin 81, z.val % 3 = 2 →
      (klWeightNat z : ℚ) ≤ klWeightNat (4 * z.val) / (41 / 40 : ℚ) ^ 29 +
        (if z.val % 9 = 5 then 0 else (klWeightNat (klSideNode z) : ℚ) /
          (41 / 40 : ℚ) ^ (klDelay z)) := by decide +kernel
  let z : Fin 81 := ⟨a % 81, Nat.mod_lt _ (by decide)⟩
  have h9 : z.val % 9 = a % 9 := by dsimp [z]; omega
  have hw : klWeightNat z = klWeightNat a := klWeight_mod _ _ (by dsimp [z]; omega)
  have hb : klWeightNat (4 * z.val) = klWeightNat (4 * a) := klWeight_mod _ _ (by dsimp [z]; omega)
  have hs : klWeightNat (klSideNode z) = klWeightNat (klSideNode a) :=
    klWeight_mod _ _ (klSideNode_mod a ha).symm
  have hd : klDelay z = klDelay a := by simp only [klDelay, h9]
  have ht := table z (by dsimp [z]; omega)
  rw [hw, hb, h9, hs, hd] at ht
  unfold klResidueWeight
  by_cases hk : a % 9 = 5 <;> simp only [hk, ite_true, ite_false] at ht ⊢ <;> rify at ht <;> exact ht

private theorem klParent_four (a : ℕ) : klParent (4 * a) = a := by
  simp [klParent]

private theorem klSide_spec {a : ℕ} (ha : a % 3 = 2) (h : a % 9 ≠ 5) :
    (klSideNode a) % 3 = 2 ∧ klParent (klSideNode a) = a ∧ 4 * a ≠ klSideNode a := by
  unfold klSideNode klParent
  split <;> split_ifs <;> omega

/-! ## Growth of the certified predecessor tree -/

/-- Working above a nonperiodic vertex keeps sibling subtrees disjoint at every depth. -/
private abbrev KLState := {a : ℕ // a % 3 = 2 ∧ klAcyclic a}

private def klEdges (s : KLState) : Finset Bool :=
  if s.val % 9 = 5 then {false} else {false, true}

private def klDest (s : KLState) (side : Bool) : KLState :=
  if side then
    if h : s.val % 9 = 5 then s else
      ⟨klSideNode s.val, (klSide_spec s.property.1 h).1,
        klAcyclic_child s.property.2 (klSide_spec s.property.1 h).2.1⟩
  else
    ⟨4 * s.val, by have := s.property.1; omega, klAcyclic_child s.property.2 (klParent_four _)⟩

private def klGridDelay (s : KLState) (side : Bool) : ℕ :=
  if side then klDelay s.val else 29

private noncomputable def klCutoff (a n : ℕ) : ℝ := a * (21 / 20 : ℝ)^n

private noncomputable def klPopulation (s : KLState) (n : ℕ) : ℝ :=
  (klTree s.val (klCutoff s.val n)).card

/-- A local bound on a child's relative height composes with the remaining grid budget. -/
private theorem klCutoff_le {a b d n : ℕ} (hd : d ≤ n)
    (h : (b : ℝ) ≤ a * (21 / 20 : ℝ)^d) :
    klCutoff b (n - d) ≤ klCutoff a n := by
  unfold klCutoff
  calc
    _ ≤ ((a : ℝ) * (21/20 : ℝ)^d) * (21/20 : ℝ)^(n-d) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd]

private theorem klSide_height (a : ℕ) :
    (klSideNode a : ℝ) ≤ a * (21/20 : ℝ)^(klDelay a) := by
  unfold klSideNode klDelay
  by_cases h : a % 9 = 2
  · simp only [h, ite_true]
    have hnat : 3 * (2 * ((2 * a - 1) / 3)) ≤ 4 * a := by omega
    have hr : (3 : ℝ) * (↑(2 * ((2 * a - 1) / 3)) : ℝ) ≤ 4 * a := by exact_mod_cast hnat
    push_cast at hr
    norm_num
    linarith [show (0 : ℝ) ≤ a by positivity]
  · simp only [h, ite_false, pow_one]
    have hnat : (2 * a - 1) / 3 ≤ a := by omega
    have hr : (↑((2*a-1)/3) : ℝ) ≤ a := by exact_mod_cast hnat
    linarith [show (0 : ℝ) ≤ a by positivity]

private theorem klPopulation_rec (s : KLState) (n : ℕ) (hn : 29 < n) :
    (∑ e ∈ klEdges s, (1 : ℝ) * klPopulation (klDest s e) (n - klGridDelay s e)) ≤
      klPopulation s n := by
  let a := s.val
  have hm : klTree (4*a) (klCutoff (4*a) (n-29)) ⊆ klTree a (klCutoff a n) := by
    apply klTree_mono_child (klParent_four a)
    apply klCutoff_le (d := 29) hn.le
    push_cast
    have h : (4 : ℝ) ≤ (21/20 : ℝ)^29 := by norm_num
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ a by positivity) (sub_nonneg.mpr h)]
  by_cases h : s.val % 9 = 5
  · simpa [klEdges, klGridDelay, klDest, klPopulation, h, a] using
      (show ((klTree (4*a) (klCutoff (4*a) (n-29))).card : ℝ) ≤
        (klTree a (klCutoff a n)).card by exact_mod_cast Finset.card_le_card hm)
  · obtain ⟨_, hparent, hne⟩ := klSide_spec s.property.1 h
    have hs : klTree (klSideNode a) (klCutoff (klSideNode a) (n-klDelay a)) ⊆
        klTree a (klCutoff a n) := by
      apply klTree_mono_child hparent
      exact klCutoff_le (d := klDelay a) (by unfold klDelay; split <;> omega) (klSide_height a)
    have hu := Finset.card_le_card (Finset.union_subset hm hs)
    rw [Finset.card_union_of_disjoint (klTree_disjoint s.property.2 (klParent_four a) hparent hne)] at hu
    simp [klEdges, klGridDelay, klDest, klPopulation, h]
    exact_mod_cast hu

/-- The modulo-27 certificate applies at every nonperiodic root in residue two modulo three.
The cutoff is relative to that root, and the constant is uniform in both the root and time. -/
theorem klTree_weighted_lower_bound (a n : ℕ) (ha : a % 3 = 2) (hfree : klAcyclic a) :
    (1 / 10000 : ℝ) * klResidueWeight a * (41 / 40 : ℝ) ^ n ≤
      ((klTree a ((a : ℝ) * (21 / 20 : ℝ) ^ n)).card : ℝ) := by
  have hcert (s : KLState) :
      klResidueWeight s.val ≤ ∑ e ∈ klEdges s, (1 : ℝ) * klResidueWeight (klDest s e).val /
        (41/40 : ℝ) ^ klGridDelay s e := by
    by_cases h : s.val % 9 = 5 <;>
      simpa [klEdges, klGridDelay, klDest, h] using klCertificate s.val s.property.1
  have hfloor (s : KLState) (j : ℕ) (hj : j ≤ 29) :
      (1 / 10000 : ℝ) * klResidueWeight s.val * (41/40 : ℝ)^j ≤ klPopulation s j := by
    have hp : (41/40 : ℝ)^j ≤ (41/40 : ℝ)^29 :=
      pow_le_pow_right₀ (by norm_num) hj
    have hcut : (s.val : ℝ) ≤ klCutoff s.val j := by
      unfold klCutoff
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have hm := klTree_self (a := s.val) (by have := s.property.1; omega) hcut
    have hone : (1 : ℝ) ≤ klPopulation s j := by
      unfold klPopulation
      exact_mod_cast Finset.card_pos.mpr ⟨s.val, hm⟩
    apply le_trans _ hone
    calc
      _ ≤ (1/10000 : ℝ) * 3000 * (41/40 : ℝ)^29 :=
        mul_le_mul (by gcongr; exact klWeight_le _) hp (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  exact retarded_system_bound_of_floor klEdges klDest klGridDelay
    (fun _ _ ↦ (1 : ℝ)) (fun s ↦ klResidueWeight s.val) klPopulation (41/40) 29
    (by norm_num) (fun s ↦ klWeight_pos s.val)
    (by intro s e _; cases e <;> simp [klGridDelay, klDelay]; split <;> decide)
    (by intros; norm_num) hcert (1/10000) (by norm_num) hfloor klPopulation_rec ⟨a, ha, hfree⟩ n

private theorem klFiveGrid (n : ℕ) :
    (1023 / 10000 : ℝ) * (41 / 40 : ℝ) ^ n ≤ ((klTree 5 (5 * (21 / 20 : ℝ) ^ n)).card : ℝ) := by
  have h := klTree_weighted_lower_bound 5 n (by decide) klAcyclic_five
  norm_num [klResidueWeight, klWeightNat] at h
  exact h

/-! ## Interpolation to all positive cutoffs -/

/-- Exponent from the geometric scale ratio and the certified branching factor. -/
noncomputable def klExponent : ℝ := Real.logb (21 / 20) (41 / 40)

theorem one_half_lt_klExponent : (1 / 2 : ℝ) < klExponent := by
  unfold klExponent
  apply (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).2
  rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Unconditional power-law lower bound for positive integers that reach one under
the standard (unaccelerated) Collatz map, at every positive cutoff. -/
theorem predecessorCount_one_explicit_lower_bound (x : ℕ) (hx : 1 ≤ x) :
    (1 / 25 : ℝ) * (x : ℝ) ^ klExponent ≤ predecessorCount 1 x := by
  let q : ℝ := 21 / 20
  let p : ℝ := 41 / 40
  have hq : 1 < q := by norm_num [q]
  have hp : 0 < p := by norm_num [p]
  have hγ : 0 ≤ klExponent := by linarith [one_half_lt_klExponent]
  have hqγ : q ^ klExponent = p := Real.rpow_logb (by norm_num [q]) hq.ne' hp
  have hscale : (1 / 25 : ℝ) * (5 * q) ^ klExponent ≤ 1023 / 10000 := by
    calc
      _ ≤ (1 / 25 : ℝ) * (q ^ (35 : ℕ)) ^ klExponent := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow (by norm_num [q]) (by norm_num [q]) hγ
      _ = (1 / 25 : ℝ) * p ^ (35 : ℕ) := by rw [← Real.rpow_pow_comm (by norm_num [q]), hqγ]
      _ ≤ _ := by norm_num [p]
  by_cases hbig : 5 ≤ x
  · have hbig' : (5 : ℝ) ≤ x := by exact_mod_cast hbig
    obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ x / 5 by linarith) hq
    have hlow : 5 * q ^ n ≤ (x : ℝ) := by linarith
    have hhigh : (x : ℝ) ≤ (5 * q) * q ^ n := by
      rw [pow_succ] at hhi
      calc
        _ ≤ (q ^ n * q) * 5 := ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hhi).le
        _ = _ := by ring
    calc
      (1 / 25 : ℝ) * (x : ℝ) ^ klExponent ≤ (1 / 25 : ℝ) * (((5 * q) * q ^ n) ^ klExponent) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg x) hhigh hγ) (by norm_num)
      _ = (1 / 25 : ℝ) * ((5 * q) ^ klExponent * p ^ n) := by
        rw [Real.mul_rpow (by norm_num [q]) (by positivity), ← Real.rpow_pow_comm (by norm_num [q]),
          hqγ]
      _ ≤ (1023 / 10000 : ℝ) * p ^ n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ ((klTree 5 (5 * q ^ n)).card : ℝ) := klFiveGrid n
      _ ≤ predecessorCount 1 x := by exact_mod_cast klTree_five_le_predecessorCount hlow
  · have hsmall : (x : ℝ) ≤ 5 * q := by
      have hx' : (x : ℝ) < 5 := by exact_mod_cast lt_of_not_ge hbig
      exact hx'.le.trans (by norm_num [q])
    have hone : 1 ≤ predecessorCount 1 x := by
      classical
      unfold predecessorCount countingFn
      apply Finset.card_pos.mpr
      exact ⟨1, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_one, hx⟩, ⟨0, rfl⟩⟩⟩
    calc
      (1 / 25 : ℝ) * (x : ℝ) ^ klExponent ≤ (1 / 25 : ℝ) * ((5 * q) ^ klExponent) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg x) hsmall hγ) (by norm_num)
      _ ≤ 1023 / 10000 := hscale
      _ ≤ 1 := by norm_num
      _ ≤ predecessorCount 1 x := by exact_mod_cast hone

theorem predecessorCount_one_power_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 1 ≤ x → c * (x : ℝ) ^ klExponent ≤ predecessorCount 1 x :=
  ⟨1 / 25, by norm_num, predecessorCount_one_explicit_lower_bound⟩

end Collatz.Theory

#print axioms Collatz.Theory.countingFn_le
#print axioms Collatz.Theory.countingFn_mono
#print axioms Collatz.Theory.naturalDensityRatio_nonneg
#print axioms Collatz.Theory.naturalDensityRatio_le_one
#print axioms Collatz.Theory.lowerNaturalDensity_nonneg
#print axioms Collatz.Theory.upperNaturalDensity_le_one
#print axioms Collatz.Theory.lowerNaturalDensity_le_upperNaturalDensity
#print axioms Collatz.Theory.naturalDensityRatio_mono
#print axioms Collatz.Theory.lowerNaturalDensity_mono
#print axioms Collatz.Theory.upperNaturalDensity_mono
#print axioms Collatz.Theory.HasNaturalDensity.lower_eq
#print axioms Collatz.Theory.HasNaturalDensity.upper_eq
#print axioms Collatz.Theory.countingFn_add_compl
#print axioms Collatz.Theory.HasNaturalDensity.compl
#print axioms Collatz.Theory.lowerNaturalDensity_add_upperNaturalDensity_compl
#print axioms Collatz.Theory.disjoint_positive_lower_density_prevents_upper_one
#print axioms Collatz.Theory.countingFn_union_of_disjoint
#print axioms Collatz.Theory.HasNaturalDensity.disjoint_union
#print axioms Collatz.Theory.disjoint_lower_density_add_le
#print axioms Collatz.Theory.HasNaturalDensity.of_finset
#print axioms Collatz.Theory.upperNaturalDensity_union_le
#print axioms Collatz.Theory.upperNaturalDensity_union_finset
#print axioms Collatz.Theory.lowerNaturalDensity_diff_finset
#print axioms Collatz.Theory.upperNaturalDensity_diff_finset
#print axioms Collatz.Theory.lowerNaturalDensity_union_finset
#print axioms Collatz.Theory.hasNaturalDensity_arithProg
#print axioms Collatz.Theory.logSum_eq_abel
#print axioms Collatz.Theory.logSum_ge_of_countingFn_ge
#print axioms Collatz.Theory.lowerNaturalDensity_le_lowerLogDensity
#print axioms Collatz.Theory.logSum_add_compl
#print axioms Collatz.Theory.upperLogDensity_add_lowerLogDensity_compl
#print axioms Collatz.Theory.upperLogDensity_le_upperNaturalDensity
#print axioms Collatz.Theory.HasNaturalDensity.hasLogDensity
#print axioms Collatz.Theory.retarded_system_bound_of_floor
#print axioms Collatz.Theory.retarded_system_exp_lower_bound
#print axioms Collatz.Theory.retarded_system_real_exp_lower_bound
#print axioms Collatz.Theory.klAcyclic_five
#print axioms Collatz.Theory.klAcyclic_child
#print axioms Collatz.Theory.klTree_self
#print axioms Collatz.Theory.klTree_mono_child
#print axioms Collatz.Theory.klTree_disjoint
#print axioms Collatz.Theory.klTree_five_le_predecessorCount
#print axioms Collatz.Theory.klTree_weighted_lower_bound
#print axioms Collatz.Theory.one_half_lt_klExponent
#print axioms Collatz.Theory.predecessorCount_one_explicit_lower_bound
#print axioms Collatz.Theory.predecessorCount_one_power_lower_bound
