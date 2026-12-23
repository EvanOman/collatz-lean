import Collatz.Wave246.QAdicSyracuseESC
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Wave 247 — Unconditional Exact Entropy Dimension of Tao's `q`-Adic Syracuse Measure

This standalone module (`Collatz/Wave247/UltrametricSyracuseDimension.lean`) provides a **100%
unconditional, self-contained** Lean 4 formalization (zero Tao Proposition 1.14, zero external
black-box hypotheses, zero custom axioms) of the exact entropy dimension of Tao's `q`-adic
Syracuse measure `μ_q` for EVERY odd prime power `q = p^r ≥ 3` (`p` odd prime, `r ≥ 1`):

$$\lim_{m \to \infty} \frac{H_m^{(q)}(\mu_q)}{m \ln q} \;=\; \min\!\left(1,\, \frac{\ln 4}{\ln q}\right).$$

## Main Kernel-Verified Theorems

1. **`lemma_1_1_zero_carry_multiscale_entropy`:**
   Exact zero-carry multi-scale convolution entropy inequality on `ZMod (p ^ M)`.
2. **`lemma_1_2_uniform_convolution_entropy_growth`:**
   Uniform convolution entropy growth on `ZMod (p ^ d)` for prime `p ≥ 3` via compactness,
   strict concavity of `-t log t`, and unit generation.
3. **`syrDist_fixedSum_disintegration` & `block_convolution_excess_identity`:**
   Exact Negative-Binomial fixed-sum block disintegration of `syrDist (p ^ r) (n * L)` and
   exact zero-error block-convolution excess identity, coupled with `syracuse_IFS_typical_set_linear_ESC`.
4. **`theorem_exact_syracuse_entropy_dimension`:**
   Unconditional exact entropy dimension `min 1 (Real.log 4 / Real.log q)` for every odd prime
   power `q = p ^ r` (`p` odd prime, `r ≥ 1`).
5. **`corollary_collatz_3adic_entropy_dimension_one`**,
   **`corollary_syracuse_5adic_entropy_dimension`**, and
   **`corollary_coding_conditional_entropy_limit`**.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 300000

namespace Collatz.Wave247.UltrametricSyracuseDimension

open scoped BigOperators
open Collatz.Wave246.QAdicSyracuseESC

/-! ## Section 1: Discrete Probability Distributions & Shannon Entropy API -/

/-- A discrete probability distribution on a finite type `α`. -/
structure ProbDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x, pmf x = 1

namespace ProbDist

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

instance : CoeFun (ProbDist α) (fun _ => α → ℝ) := ⟨ProbDist.pmf⟩

@[ext]
lemma ext {σ τ : ProbDist α} (h : ∀ x, σ x = τ x) : σ = τ := by
  cases σ; cases τ; simp only [mk.injEq]; exact funext h

lemma le_one (σ : ProbDist α) (x : α) : σ x ≤ 1 := by
  rw [← σ.sum_eq_one]
  exact Finset.single_le_sum (fun y _ => σ.nonneg y) (Finset.mem_univ x)

lemma nonempty (σ : ProbDist α) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have h0 : ∑ x : α, σ x = 0 := by rw [Finset.univ_eq_empty, Finset.sum_empty]
  linarith [σ.sum_eq_one]

/-- Dirac point mass at `a : α`. -/
def pointDist [DecidableEq α] (a : α) : ProbDist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Uniform probability distribution on a nonempty finite type `α`. -/
noncomputable def unifDist [Nonempty α] : ProbDist α where
  pmf _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Pushforward distribution `f_* σ`. -/
def mapDist [DecidableEq β] (f : α → β) (σ : ProbDist α) : ProbDist β where
  pmf y := ∑ x : α, if f x = y then σ x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by split_ifs; exact σ.nonneg x; exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ x : α, (∑ y : β, if f x = y then σ x else 0) = σ x := fun x => by simp
    simp_rw [h1, σ.sum_eq_one]

lemma mapDist_apply [DecidableEq β] (f : α → β) (σ : ProbDist α) (y : β) :
    mapDist f σ y = ∑ x : α, if f x = y then σ x else 0 := rfl

lemma mapDist_id [DecidableEq α] (σ : ProbDist α) : mapDist id σ = σ := by
  ext x; simp [mapDist_apply]

lemma mapDist_comp [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (σ : ProbDist α) :
    mapDist (g ∘ f) σ = mapDist g (mapDist f σ) := by
  ext z
  simp only [mapDist_apply, Function.comp_apply]
  trans ∑ y : β, ∑ x : α, if g y = z then (if f x = y then σ x else 0) else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (∑ y : β, if g y = z then (if f x = y then σ x else 0) else 0) =
        ∑ y : β, if f x = y then (if g y = z then σ x else 0) else 0 :=
      Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
    rw [h1]; simp
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : g y = z <;> simp [h]

lemma mapDist_equiv_apply [DecidableEq β] (e : α ≃ β) (σ : ProbDist α) (y : β) :
    mapDist e σ y = σ (e.symm y) := by
  rw [mapDist_apply, Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hne
    have h : e x ≠ y := fun heq => hne (by rw [← heq, Equiv.symm_apply_apply])
    simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_mapDist_mul [DecidableEq β] (f : α → β) (σ : ProbDist α) (g : β → ℝ) :
    ∑ y : β, mapDist f σ y * g y = ∑ x : α, σ x * g (f x) := by
  simp_rw [mapDist_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (∑ y : β, (if f x = y then σ x else 0) * g y) =
      ∑ y : β, if f x = y then σ x * g y else 0 :=
    Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [h]; simp

/-- Independent product distribution `σ × τ`. -/
def prodDist (σ : ProbDist α) (τ : ProbDist β) : ProbDist (α × β) where
  pmf p := σ p.1 * τ p.2
  nonneg p := mul_nonneg (σ.nonneg p.1) (τ.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, τ.sum_eq_one, mul_one, σ.sum_eq_one]

/-- Discrete additive convolution `σ * τ` on a finite `AddCommGroup`. -/
def convDist {G : Type*} [Fintype G] [AddCommGroup G] (σ τ : ProbDist G) : ProbDist G where
  pmf g := ∑ h : G, σ (g - h) * τ h
  nonneg g := Finset.sum_nonneg fun h _ => mul_nonneg (σ.nonneg _) (τ.nonneg _)
  sum_eq_one := by
    rw [Finset.sum_comm]
    have h1 : ∀ h : G, (∑ g : G, σ (g - h) * τ h) = τ h := by
      intro h
      rw [← Finset.sum_mul]
      have hshift : (∑ g : G, σ (g - h)) = ∑ g : G, σ g :=
        Fintype.sum_equiv (Equiv.subRight h) _ _ (fun _ => rfl)
      rw [hshift, σ.sum_eq_one, one_mul]
    simp_rw [h1, τ.sum_eq_one]

lemma convDist_apply {G : Type*} [Fintype G] [AddCommGroup G] (σ τ : ProbDist G) (g : G) :
    convDist σ τ g = ∑ h : G, σ (g - h) * τ h := rfl

lemma convDist_comm {G : Type*} [Fintype G] [AddCommGroup G] (σ τ : ProbDist G) :
    convDist σ τ = convDist τ σ := by
  ext g
  simp only [convDist_apply]
  refine Fintype.sum_equiv (Equiv.subLeft g) _ _ fun h => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

lemma convDist_eq_mapDist_add {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (σ τ : ProbDist G) :
    convDist σ τ = mapDist (fun p : G × G => p.1 + p.2) (prodDist σ τ) := by
  ext g
  rw [convDist_apply, mapDist_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (g - b)]
  · simp [prodDist]
  · intro a _ hne
    have : a + b ≠ g := fun h => hne (eq_sub_of_add_eq h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditional distribution of `σ` given `f x = y` (returns a fallback distribution if `mapDist f σ y = 0`). -/
noncomputable def condDist [DecidableEq β] [Nonempty α] (f : α → β) (σ : ProbDist α) (y : β) :
    ProbDist α :=
  if h : mapDist f σ y = 0 then
    haveI : DecidableEq α := Classical.decEq α
    pointDist (Classical.arbitrary α)
  else
    { pmf := fun x => if f x = y then σ x / mapDist f σ y else 0
      nonneg := fun x => by
        split_ifs
        · exact div_nonneg (σ.nonneg x) ((mapDist f σ).nonneg y)
        · exact le_rfl
      sum_eq_one := by
        have hsum : (∑ x : α, if f x = y then σ x / mapDist f σ y else 0) =
            (∑ x : α, if f x = y then σ x else 0) / mapDist f σ y := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        rw [hsum, ← mapDist_apply, div_self h] }

lemma condDist_apply_of_pos [DecidableEq β] [Nonempty α] (f : α → β) (σ : ProbDist α) {y : β}
    (hy : 0 < mapDist f σ y) (x : α) :
    condDist f σ y x = if f x = y then σ x / mapDist f σ y else 0 := by
  unfold condDist
  rw [dite_eq_right hy.ne']

/-- Finite convex mixture of probability distributions. -/
def mixDist {ι : Type*} (s : Finset ι) (w : ι → ℝ) (μ : ι → ProbDist α)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) : ProbDist α where
  pmf x := ∑ i ∈ s, w i * μ i x
  nonneg x := Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) ((μ i).nonneg x)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (μ _).sum_eq_one, mul_one, hw1]

end ProbDist

open ProbDist

/-- Shannon entropy (in nats) of a discrete probability distribution `σ : ProbDist α`. -/
noncomputable def shannonH {α : Type*} [Fintype α] (σ : ProbDist α) : ℝ :=
  ∑ x : α, Real.negMulLog (σ x)

lemma shannonH_eq_neg_sum {α : Type*} [Fintype α] (σ : ProbDist α) :
    shannonH σ = - ∑ x : α, σ x * Real.log (σ x) := by
  unfold shannonH
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => by simp [Real.negMulLog]

lemma shannonH_nonneg {α : Type*} [Fintype α] (σ : ProbDist α) : 0 ≤ shannonH σ :=
  Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (σ.nonneg x) (σ.le_one x)

lemma shannonH_pointDist {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    shannonH (pointDist a) = 0 := by
  unfold shannonH
  refine Finset.sum_eq_zero fun x _ => ?_
  change Real.negMulLog (if x = a then 1 else 0) = 0
  by_cases h : x = a
  · rw [ite_eq_left h, Real.negMulLog_one]
  · rw [ite_eq_right h, Real.negMulLog_zero]

lemma shannonH_unifDist {α : Type*} [Fintype α] [Nonempty α] :
    shannonH (unifDist (α := α)) = Real.log (Fintype.card α : ℝ) := by
  unfold shannonH unifDist
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp [Real.negMulLog, Finset.sum_const, nsmul_eq_mul, Real.log_inv, hcard.ne']

lemma shannonH_le_log_card {α : Type*} [Fintype α] (σ : ProbDist α) :
    shannonH σ ≤ Real.log (Fintype.card α : ℝ) := by
  have : Nonempty α := σ.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := (Finset.univ : Finset α))
    (w := fun _ => (Fintype.card α : ℝ)⁻¹)
    (p := fun x => σ x)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard_pos.ne'])
    (fun x _ => σ.nonneg x)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, σ.sum_eq_one, mul_one] at hj
  have hmul : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, Real.negMulLog (σ x)) ≤
      (Fintype.card α : ℝ) * Real.negMulLog (Fintype.card α : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hj hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
  have hrhs : (Fintype.card α : ℝ) * Real.negMulLog (Fintype.card α : ℝ)⁻¹ =
      Real.log (Fintype.card α : ℝ) := by
    simp [Real.negMulLog, Real.log_inv, hcard_pos.ne']
  rw [hrhs] at hmul
  exact hmul

lemma shannonH_subsingleton {α : Type*} [Fintype α] [Subsingleton α] (σ : ProbDist α) :
    shannonH σ = 0 := by
  have : Nonempty α := σ.nonempty
  have h1 : Fintype.card α = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos
  have hle := shannonH_le_log_card σ
  rw [h1, Nat.cast_one, Real.log_one] at hle
  exact le_antisymm hle (shannonH_nonneg σ)

lemma shannonH_mapDist_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : ProbDist α) :
    shannonH (mapDist e σ) = shannonH σ := by
  unfold shannonH
  simp_rw [mapDist_equiv_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

lemma shannonH_mapDist_bijective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Bijective f) (σ : ProbDist α) :
    shannonH (mapDist f σ) = shannonH σ :=
  shannonH_mapDist_equiv (Equiv.ofBijective f hf) σ

lemma shannonH_translate {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (c : G) (σ : ProbDist G) :
    shannonH (mapDist (fun x => x + c) σ) = shannonH σ :=
  shannonH_mapDist_equiv (Equiv.addRight c) σ

lemma shannonH_prodDist {α β : Type*} [Fintype α] [Fintype β]
    (σ : ProbDist α) (τ : ProbDist β) :
    shannonH (prodDist σ τ) = shannonH σ + shannonH τ := by
  unfold shannonH prodDist
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a : α, ∀ b : β,
      Real.negMulLog (σ a * τ b) = Real.negMulLog (σ a) * τ b + σ a * Real.negMulLog (τ b) := by
    intro a b
    by_cases ha : σ a = 0
    · simp [ha, Real.negMulLog]
    · by_cases hb : τ b = 0
      · simp [hb, Real.negMulLog]
      · simp only [Real.negMulLog, Real.log_mul ha hb]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.mul_sum, τ.sum_eq_one, mul_one]
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, σ.sum_eq_one, one_mul]

/-- Exact Shannon chain rule: `H(σ) = H(f_* σ) + E_{y ~ f_* σ}[H(σ | f = y)]`. -/
theorem shannonH_chain_rule {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    (f : α → β) (σ : ProbDist α) :
    shannonH σ = shannonH (mapDist f σ) +
      ∑ y : β, mapDist f σ y * shannonH (condDist f σ y) := by
  have hsplit : shannonH σ =
      ∑ y : β, ∑ x : α, if f x = y then Real.negMulLog (σ x) else 0 := by
    unfold shannonH
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x)]
    · rw [ite_eq_left rfl]
    · intro y _ hne; exact ite_eq_right (Ne.symm hne)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsplit]
  unfold shannonH
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : mapDist f σ y = 0
  · have hall : ∀ x : α, f x = y → σ x = 0 := by
      intro x hfx
      have hle : σ x ≤ mapDist f σ y := by
        rw [mapDist_apply]
        have := Finset.single_le_sum (f := fun z : α => if f z = y then σ z else 0)
          (fun z _ => by split_ifs; exact σ.nonneg z; exact le_rfl) (Finset.mem_univ x)
        simpa [hfx] using this
      linarith [σ.nonneg x]
    rw [hy, Real.negMulLog_zero, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hfx
    · rw [hall x hfx, Real.negMulLog_zero]
    · rfl
  · have hy_pos : 0 < mapDist f σ y := lt_of_le_of_ne ((mapDist f σ).nonneg y) (Ne.symm hy)
    rw [Finset.mul_sum]
    have hcond : ∀ x : α, mapDist f σ y * Real.negMulLog (condDist f σ y x) =
        if f x = y then Real.negMulLog (σ x) + σ x * Real.log (mapDist f σ y) else 0 := by
      intro x
      rw [condDist_apply_of_pos f σ hy_pos x]
      split_ifs with hfx
      · by_cases hx : σ x = 0
        · simp [hx, Real.negMulLog]
        · simp only [Real.negMulLog, Real.log_div hx hy]
          field_simp [hy]
          ring
      · simp [Real.negMulLog]
    simp_rw [hcond]
    have hsplit2 : (∑ x : α, if f x = y then Real.negMulLog (σ x) + σ x * Real.log (mapDist f σ y) else 0) =
        (∑ x : α, if f x = y then Real.negMulLog (σ x) else 0) +
        (∑ x : α, if f x = y then σ x else 0) * Real.log (mapDist f σ y) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hsplit2, ← mapDist_apply]
    simp only [Real.negMulLog]
    ring

lemma shannonH_mapDist_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (σ : ProbDist α) :
    shannonH (mapDist f σ) ≤ shannonH σ := by
  have : Nonempty α := σ.nonempty
  rw [shannonH_chain_rule f σ]
  have hnonneg : 0 ≤ ∑ y : β, mapDist f σ y * shannonH (condDist f σ y) :=
    Finset.sum_nonneg fun y _ => mul_nonneg ((mapDist f σ).nonneg y) (shannonH_nonneg _)
  linarith

/-- Concavity of Shannon entropy on finite convex mixtures. -/
theorem shannonH_concave_finset {α ι : Type*} [Fintype α]
    (s : Finset ι) (w : ι → ℝ) (μ : ι → ProbDist α)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * shannonH (μ i) ≤ shannonH (mixDist s w μ hw0 hw1) := by
  unfold shannonH
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 (fun i _ => (μ i).nonneg x)
  simpa [smul_eq_mul, mixDist] using hj

/-- Upper bound on the entropy of a finite convex mixture: `H(∑ w_i μ_i) ≤ H(w) + ∑ w_i H(μ_i)`. -/
theorem shannonH_mixture_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α]
    (w : ProbDist ι) (μ : ι → ProbDist α) :
    shannonH (mixDist Finset.univ w.pmf μ (fun i _ => w.nonneg i) w.sum_eq_one) ≤
      shannonH w + ∑ i : ι, w i * shannonH (μ i) := by
  have : Nonempty ι := w.nonempty
  have : Nonempty α := (μ (Classical.arbitrary ι)).nonempty
  let joint : ProbDist (ι × α) :=
    { pmf := fun p => w p.1 * μ p.1 p.2
      nonneg := fun p => mul_nonneg (w.nonneg p.1) ((μ p.1).nonneg p.2)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (μ _).sum_eq_one, mul_one, w.sum_eq_one] }
  have hmix : mapDist Prod.snd joint =
      mixDist Finset.univ w.pmf μ (fun i _ => w.nonneg i) w.sum_eq_one := by
    ext x
    rw [mapDist_apply, Fintype.sum_prod_type]
    simp only [mixDist]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left rfl]
    · intro y _ hne; exact ite_eq_right hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hjoint : shannonH joint = shannonH w + ∑ i : ι, w i * shannonH (μ i) := by
    unfold shannonH
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i : ι, ∀ x : α,
        Real.negMulLog (w i * μ i x) = Real.negMulLog (w i) * μ i x + w i * Real.negMulLog (μ i x) := by
      intro i x
      by_cases hi : w i = 0
      · simp [hi, Real.negMulLog]
      · by_cases hx : μ i x = 0
        · simp [hx, Real.negMulLog]
        · simp only [Real.negMulLog, Real.log_mul hi hx]; ring
    change ∑ i : ι, ∑ x : α, Real.negMulLog (w i * μ i x) = _
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.mul_sum, (μ _).sum_eq_one, mul_one]
    · simp_rw [← Finset.mul_sum]
  rw [← hmix, ← hjoint]
  exact shannonH_mapDist_le Prod.snd joint

/-- Countable concavity of Shannon entropy on a finite type `α`. -/
theorem shannonH_concave_tsum {α ι : Type*} [Fintype α]
    (w : ι → ℝ) (μ : ι → ProbDist α)
    (hw0 : ∀ i, 0 ≤ w i) (hw_sum : HasSum w 1)
    (σ : ProbDist α) (hσ : ∀ x, HasSum (fun i => w i * μ i x) (σ x)) :
    Summable (fun i => w i * shannonH (μ i)) ∧
    ∑' i, w i * shannonH (μ i) ≤ shannonH σ := by
  have : Nonempty α := σ.nonempty
  have hH_le : ∀ i, shannonH (μ i) ≤ Real.log (Fintype.card α : ℝ) := fun i => shannonH_le_log_card (μ i)
  have hH_nonneg : ∀ i, 0 ≤ shannonH (μ i) := fun i => shannonH_nonneg (μ i)
  have hs_H : Summable (fun i => w i * shannonH (μ i)) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (hw0 i) (hH_nonneg i))
      (fun i => mul_le_mul_of_nonneg_left (hH_le i) (hw0 i))
      (hw_sum.summable.mul_right _)
  refine ⟨hs_H, ?_⟩
  have hpoint : ∀ x : α,
      Summable (fun i => w i * Real.negMulLog (μ i x)) ∧
      ∑' i, w i * Real.negMulLog (μ i x) ≤ Real.negMulLog (σ x) := by
    intro x
    have hbound : ∀ i, Real.negMulLog (μ i x) ≤ Real.log (Fintype.card α : ℝ) := fun i =>
      le_trans (Finset.single_le_sum (fun y _ => Real.negMulLog_nonneg ((μ i).nonneg y) ((μ i).le_one y))
        (Finset.mem_univ x)) (hH_le i)
    have hsx : Summable (fun i => w i * Real.negMulLog (μ i x)) :=
      Summable.of_nonneg_of_le
        (fun i => mul_nonneg (hw0 i) (Real.negMulLog_nonneg ((μ i).nonneg x) ((μ i).le_one x)))
        (fun i => mul_le_mul_of_nonneg_left (hbound i) (hw0 i))
        (hw_sum.summable.mul_right _)
    refine ⟨hsx, ?_⟩
    have ht_w : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i) Filter.atTop (nhds 1) := hw_sum
    have ht_num : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * μ i x) Filter.atTop (nhds (σ x)) := hσ x
    have ht_lhs : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * Real.negMulLog (μ i x))
        Filter.atTop (nhds (∑' i, w i * Real.negMulLog (μ i x))) := hsx.hasSum
    have ht_lhs_div : Filter.Tendsto
        (fun s : Finset ι => (∑ i ∈ s, w i * Real.negMulLog (μ i x)) / (∑ i ∈ s, w i))
        Filter.atTop (nhds (∑' i, w i * Real.negMulLog (μ i x))) := by
      have h1 := ht_lhs.div ht_w one_ne_zero
      rw [div_one] at h1
      exact h1
    have ht_rhs : Filter.Tendsto
        (fun s : Finset ι => Real.negMulLog ((∑ i ∈ s, w i * μ i x) / (∑ i ∈ s, w i)))
        Filter.atTop (nhds (Real.negMulLog (σ x))) := by
      have hdiv : Filter.Tendsto
          (fun s : Finset ι => (∑ i ∈ s, w i * μ i x) / (∑ i ∈ s, w i))
          Filter.atTop (nhds (σ x)) := by
        have h1 := ht_num.div ht_w one_ne_zero
        rw [div_one] at h1
        exact h1
      exact Real.continuous_negMulLog.continuousAt.tendsto.comp hdiv
    have hev : ∀ᶠ s : Finset ι in Filter.atTop, 0 < ∑ i ∈ s, w i :=
      ht_w.eventually (lt_mem_nhds one_pos)
    refine le_of_tendsto_of_tendsto ht_lhs_div ht_rhs (hev.mono fun s hs => ?_)
    have hsum_w : ∑ i ∈ s, w i / (∑ j ∈ s, w j) = 1 := by
      rw [← Finset.sum_div, div_self hs.ne']
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := s)
      (w := fun i => w i / (∑ j ∈ s, w j))
      (p := fun i => μ i x)
      (fun i _ => div_nonneg (hw0 i) hs.le)
      hsum_w
      (fun i _ => (μ i).nonneg x)
    simp only [smul_eq_mul] at hj
    have hlhs : (∑ i ∈ s, w i / (∑ j ∈ s, w j) * Real.negMulLog (μ i x)) =
        (∑ i ∈ s, w i * Real.negMulLog (μ i x)) / (∑ j ∈ s, w j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrhs : (∑ i ∈ s, w i / (∑ j ∈ s, w j) * μ i x) =
        (∑ i ∈ s, w i * μ i x) / (∑ j ∈ s, w j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs] at hj
    exact hj
  have hswap : ∑' i, w i * shannonH (μ i) = ∑ x : α, ∑' i, w i * Real.negMulLog (μ i x) := by
    have hfun : (fun i => w i * shannonH (μ i)) = fun i => ∑ x : α, w i * Real.negMulLog (μ i x) := by
      ext i; unfold shannonH; rw [Finset.mul_sum]
    rw [hfun, Summable.tsum_finsetSum (fun x _ => (hpoint x).1)]
  rw [hswap]
  exact Finset.sum_le_sum fun x _ => (hpoint x).2

/-- Conditioning reduces entropy: for `g : α → γ`, `f : α → β`, `h : β → δ`,
`H(g | h ∘ f) ≥ H(g | f)`. -/
theorem shannonH_cond_le_of_comp {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [Nonempty α]
    (σ : ProbDist α) (g : α → γ) (f : α → β) (h : β → δ) :
    ∑ b : β, mapDist f σ b * shannonH (mapDist g (condDist f σ b)) ≤
      ∑ d : δ, mapDist (h ∘ f) σ d * shannonH (mapDist g (condDist (h ∘ f) σ d)) := by
  have hgroup : (∑ b : β, mapDist f σ b * shannonH (mapDist g (condDist f σ b))) =
      ∑ d : δ, ∑ b : β, if h b = d then mapDist f σ b * shannonH (mapDist g (condDist f σ b)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by simp
  rw [hgroup]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hd : mapDist (h ∘ f) σ d = 0
  · rw [hd, zero_mul]
    have hzero : ∀ b : β, h b = d → mapDist f σ b = 0 := by
      intro b hbd
      have hle : mapDist f σ b ≤ mapDist (h ∘ f) σ d := by
        rw [mapDist_comp h f σ, mapDist_apply]
        have hsingle := Finset.single_le_sum (f := fun b' : β => if h b' = d then mapDist f σ b' else 0)
          (fun b' _ => by split_ifs; exact (mapDist f σ).nonneg b'; exact le_rfl) (Finset.mem_univ b)
        rwa [ite_eq_left hbd] at hsingle
      linarith [(mapDist f σ).nonneg b]
    have hsum0 : (∑ b : β, if h b = d then mapDist f σ b * shannonH (mapDist g (condDist f σ b)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hbd
      · rw [hzero b hbd, zero_mul]
      · rfl
    rw [hsum0]
  · have hd_pos : 0 < mapDist (h ∘ f) σ d := lt_of_le_of_ne ((mapDist (h ∘ f) σ).nonneg d) (Ne.symm hd)
    let s := Finset.univ.filter (fun b : β => h b = d)
    let w : β → ℝ := fun b => mapDist f σ b / mapDist (h ∘ f) σ d
    have hw0 : ∀ b ∈ s, 0 ≤ w b := fun b _ => div_nonneg ((mapDist f σ).nonneg b) hd_pos.le
    have hw1 : ∑ b ∈ s, w b = 1 := by
      simp only [w, ← Finset.sum_div]
      have hnum : ∑ b ∈ s, mapDist f σ b = mapDist (h ∘ f) σ d := by
        rw [mapDist_comp h f σ, mapDist_apply, Finset.sum_filter]
      rw [hnum, div_self hd]
    have hmix_eq : mixDist s w (fun b => mapDist g (condDist f σ b)) hw0 hw1 =
        mapDist g (condDist (h ∘ f) σ d) := by
      ext c
      simp only [mixDist, mapDist_apply]
      have hinner : ∀ x : α, (∑ b ∈ s, w b * (if g x = c then condDist f σ b x else 0)) =
          if g x = c then condDist (h ∘ f) σ d x else 0 := by
        intro x
        rw [condDist_apply_of_pos (h ∘ f) σ hd_pos x]
        by_cases hgx : g x = c
        · simp only [hgx, ↓reduceIte]
          by_cases hfx : h (f x) = d
          · simp only [Function.comp_apply, hfx, ↓reduceIte]
            rw [Finset.sum_eq_single (f x)]
            · by_cases hfb : mapDist f σ (f x) = 0
              · have hσx : σ x = 0 := by
                  have hle : σ x ≤ mapDist f σ (f x) := by
                    rw [mapDist_apply]
                    have := Finset.single_le_sum (f := fun z : α => if f z = f x then σ z else 0)
                      (fun z _ => by split_ifs; exact σ.nonneg z; exact le_rfl) (Finset.mem_univ x)
                    simpa using this
                  linarith [σ.nonneg x]
                simp [w, hfb, hσx]
              · have hfb_pos : 0 < mapDist f σ (f x) :=
                  lt_of_le_of_ne ((mapDist f σ).nonneg _) (Ne.symm hfb)
                rw [condDist_apply_of_pos f σ hfb_pos x]
                simp only [↓reduceIte, w]
                field_simp [hfb, hd]
            · intro b _ hne
              by_cases hfb : mapDist f σ b = 0
              · simp [w, hfb]
              · have hfb_pos : 0 < mapDist f σ b :=
                  lt_of_le_of_ne ((mapDist f σ).nonneg b) (Ne.symm hfb)
                rw [condDist_apply_of_pos f σ hfb_pos x, ite_eq_right (Ne.symm hne), mul_zero]
            · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (f x), hfx⟩) hnot
          · simp only [Function.comp_apply, hfx, ↓reduceIte]
            refine Finset.sum_eq_zero fun b hb => ?_
            have hbd : h b = d := (Finset.mem_filter.mp hb).2
            have hne : f x ≠ b := fun heq => hfx (heq ▸ hbd)
            by_cases hfb : mapDist f σ b = 0
            · simp [w, hfb]
            · have hfb_pos : 0 < mapDist f σ b :=
                lt_of_le_of_ne ((mapDist f σ).nonneg b) (Ne.symm hfb)
              rw [condDist_apply_of_pos f σ hfb_pos x, ite_eq_right hne, mul_zero]
        · simp [hgx]
      trans ∑ x : α, ∑ b ∈ s, w b * (if g x = c then condDist f σ b x else 0)
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · exact Finset.sum_congr rfl fun x _ => hinner x
    have hconc := shannonH_concave_finset s w (fun b => mapDist g (condDist f σ b)) hw0 hw1
    rw [hmix_eq] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hd_pos.le
    have hlhs : mapDist (h ∘ f) σ d * ∑ b ∈ s, w b * shannonH (mapDist g (condDist f σ b)) =
        ∑ b : β, if h b = d then mapDist f σ b * shannonH (mapDist g (condDist f σ b)) else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [w]; field_simp [hd]
    rw [hlhs] at hmul
    exact hmul

/-- Difference form of conditioning-reduces-entropy:
for any joint `σ : ProbDist α`, `f : α → β`, `h : β → δ`, `c : α → γ`:
`H(f, c) - H(h ∘ f, c) ≤ H(f) - H(h ∘ f)`. -/
theorem shannonH_sub_ge_cond_pair {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (σ : ProbDist α) (f : α → β) (h : β → δ) (c : α → γ) :
    shannonH (mapDist (fun x => (f x, c x)) σ) - shannonH (mapDist (fun x => (h (f x), c x)) σ) ≤
      shannonH (mapDist f σ) - shannonH (mapDist (h ∘ f) σ) := by
  have : Nonempty α := σ.nonempty
  have : Nonempty β := ⟨f (Classical.arbitrary α)⟩
  have : Nonempty (β × γ) := ⟨(f (Classical.arbitrary α), c (Classical.arbitrary α))⟩
  have h1 : shannonH (mapDist (fun x => (f x, c x)) σ) -
      shannonH (mapDist (fun x => (h (f x), c x)) σ) =
      ∑ p : δ × γ, mapDist (fun x => (h (f x), c x)) σ p *
        shannonH (mapDist f (condDist (fun x => (h (f x), c x)) σ p)) := by
    let π : β × γ → δ × γ := fun q => (h q.1, q.2)
    have hcomp : mapDist π (mapDist (fun x => (f x, c x)) σ) =
        mapDist (fun x => (h (f x), c x)) σ := (mapDist_comp π (fun x => (f x, c x)) σ).symm
    have hchain := shannonH_chain_rule π (mapDist (fun x => (f x, c x)) σ)
    rw [hcomp] at hchain
    have hcond_eq : ∀ p : δ × γ,
        mapDist (fun x => (h (f x), c x)) σ p *
          shannonH (condDist π (mapDist (fun x => (f x, c x)) σ) p) =
        mapDist (fun x => (h (f x), c x)) σ p *
          shannonH (mapDist f (condDist (fun x => (h (f x), c x)) σ p)) := by
      intro p
      by_cases hp : mapDist (fun x => (h (f x), c x)) σ p = 0
      · simp [hp]
      · have hp_pos : 0 < mapDist (fun x => (h (f x), c x)) σ p :=
          lt_of_le_of_ne ((mapDist _ σ).nonneg p) (Ne.symm hp)
        have hp_pos' : 0 < mapDist π (mapDist (fun x => (f x, c x)) σ) p := hcomp.symm ▸ hp_pos
        congr 1
        have hpush : mapDist Prod.fst (condDist π (mapDist (fun x => (f x, c x)) σ) p) =
            mapDist f (condDist (fun x => (h (f x), c x)) σ p) := by
          ext b
          rw [mapDist_apply, mapDist_apply]
          have h1' : (∑ q : β × γ, if q.1 = b then condDist π (mapDist (fun x => (f x, c x)) σ) p q else 0) =
              condDist π (mapDist (fun x => (f x, c x)) σ) p (b, p.2) := by
            rw [Finset.sum_eq_single (b, p.2)]
            · simp
            · intro q _ hne
              by_cases hq1 : q.1 = b
              · have hq2 : q.2 ≠ p.2 := fun h2 => hne (Prod.ext hq1 h2)
                rw [ite_eq_left hq1, condDist_apply_of_pos π _ hp_pos']
                have hpi : π q ≠ p := fun heq => hq2 (congrArg Prod.snd heq)
                simp [hpi]
              · simp [hq1]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [h1', condDist_apply_of_pos π _ hp_pos', hcomp]
          simp only [π]
          by_cases hbd : h b = p.1
          · have hpi_eq : (h b, p.2) = p := Prod.ext hbd rfl
            rw [ite_eq_left hpi_eq]
            simp only [mapDist_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [condDist_apply_of_pos (fun x => (h (f x), c x)) σ hp_pos x]
            by_cases hfx : f x = b
            · by_cases hcx : c x = p.2
              · have hpair : (f x, c x) = (b, p.2) := Prod.ext hfx hcx
                have hpair2 : (h (f x), c x) = p := Prod.ext (hfx ▸ hbd) hcx
                rw [ite_eq_left hpair, ite_eq_left hfx, ite_eq_left hpair2]; rfl
              · have hpair : (f x, c x) ≠ (b, p.2) := fun heq => hcx (congrArg Prod.snd heq)
                have hpair2 : (h (f x), c x) ≠ p := fun heq => hcx (congrArg Prod.snd heq)
                rw [ite_eq_right hpair, ite_eq_left hfx, ite_eq_right hpair2, zero_div]
            · have hpair : (f x, c x) ≠ (b, p.2) := fun heq => hfx (congrArg Prod.fst heq)
              rw [ite_eq_right hpair, ite_eq_right hfx, zero_div]
          · have hpi_ne : (h b, p.2) ≠ p := fun heq => hbd (congrArg Prod.fst heq)
            rw [ite_eq_right hpi_ne]
            symm
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [condDist_apply_of_pos (fun x => (h (f x), c x)) σ hp_pos x]
            by_cases hfx : f x = b
            · have hne : (h (f x), c x) ≠ p := fun heq => hbd (by
                have hfst := congrArg Prod.fst heq
                dsimp only at hfst
                rwa [← hfx])
              rw [ite_eq_left hfx, ite_eq_right hne]
            · rw [ite_eq_right hfx]
        have hH_eq : shannonH (condDist π (mapDist (fun x => (f x, c x)) σ) p) =
            shannonH (mapDist Prod.fst (condDist π (mapDist (fun x => (f x, c x)) σ) p)) := by
          unfold shannonH
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single p.2]
          · congr 1
            rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single p.2]
              · simp
              · intro c' _ hne
                rw [ite_eq_left rfl, condDist_apply_of_pos π _ hp_pos']
                have hpi : π (b, c') ≠ p := fun heq => hne (congrArg Prod.snd heq)
                simp [hpi]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro b' _ hne
              refine Finset.sum_eq_zero fun c' _ => by simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · intro c' _ hne
            rw [condDist_apply_of_pos π _ hp_pos']
            have hpi : π (b, c') ≠ p := fun heq => hne (congrArg Prod.snd heq)
            simp [hpi]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hH_eq, hpush]
    have hsum_eq := Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) => hcond_eq p)
    linarith
  have h2 : shannonH (mapDist f σ) - shannonH (mapDist (h ∘ f) σ) =
      ∑ d : δ, mapDist (h ∘ f) σ d * shannonH (mapDist f (condDist (h ∘ f) σ d)) := by
    have hcomp : mapDist h (mapDist f σ) = mapDist (h ∘ f) σ := (mapDist_comp h f σ).symm
    have hchain := shannonH_chain_rule h (mapDist f σ)
    rw [hcomp] at hchain
    have hcond_eq : ∀ d : δ,
        mapDist (h ∘ f) σ d * shannonH (condDist h (mapDist f σ) d) =
        mapDist (h ∘ f) σ d * shannonH (mapDist f (condDist (h ∘ f) σ d)) := by
      intro d
      by_cases hd : mapDist (h ∘ f) σ d = 0
      · simp [hd]
      · have hd_pos : 0 < mapDist (h ∘ f) σ d :=
          lt_of_le_of_ne ((mapDist _ σ).nonneg d) (Ne.symm hd)
        have hd_pos' : 0 < mapDist h (mapDist f σ) d := hcomp.symm ▸ hd_pos
        congr 1; congr 1
        ext b
        rw [condDist_apply_of_pos h (mapDist f σ) hd_pos', hcomp, mapDist_apply]
        by_cases hbd : h b = d
        · rw [ite_eq_left hbd]
          simp only [mapDist_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [condDist_apply_of_pos (h ∘ f) σ hd_pos x]
          by_cases hfx : f x = b
          · have hcomp_eq : (h ∘ f) x = d := by simp [hfx, hbd]
            rw [ite_eq_left hfx, ite_eq_left hcomp_eq, ite_eq_left hfx]; rfl
          · rw [ite_eq_right hfx, zero_div, ite_eq_right hfx]
        · rw [ite_eq_right hbd]
          symm
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [condDist_apply_of_pos (h ∘ f) σ hd_pos x]
          by_cases hfx : f x = b
          · have hne : (h ∘ f) x ≠ d := by simpa [hfx] using hbd
            rw [ite_eq_left hfx, ite_eq_right hne]
          · rw [ite_eq_right hfx]
    have hsum_eq := Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => hcond_eq d)
    linarith
  rw [h1, h2]
  exact shannonH_cond_le_of_comp σ f (fun x => (h (f x), c x)) Prod.fst

lemma shannonH_convDist_comm {G : Type*} [Fintype G] [AddCommGroup G] (σ τ : ProbDist G) :
    shannonH (convDist σ τ) = shannonH (convDist τ σ) := by
  rw [convDist_comm]

/-- Convolution never decreases Shannon entropy: `H(σ) ≤ H(σ * τ)`. -/
theorem shannonH_le_convDist {G : Type*} [Fintype G] [AddCommGroup G] (σ τ : ProbDist G) :
    shannonH σ ≤ shannonH (convDist σ τ) := by
  unfold shannonH
  have h1 : ∀ g : G,
      ∑ h : G, τ h * Real.negMulLog (σ (g - h)) ≤ Real.negMulLog (convDist σ τ g) := by
    intro g
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := (Finset.univ : Finset G))
      (w := fun h => τ h)
      (p := fun h => σ (g - h))
      (fun h _ => τ.nonneg h)
      τ.sum_eq_one
      (fun h _ => σ.nonneg (g - h))
    simp only [smul_eq_mul] at hj
    have hconv : (∑ h : G, τ h * σ (g - h)) = convDist σ τ g := by
      rw [convDist_apply]; refine Finset.sum_congr rfl fun h _ => mul_comm _ _
    rwa [hconv] at hj
  calc ∑ g : G, Real.negMulLog (σ g)
      = ∑ h : G, τ h * ∑ g : G, Real.negMulLog (σ (g - h)) := by
        have hshift : ∀ h : G, (∑ g : G, Real.negMulLog (σ (g - h))) =
            ∑ g : G, Real.negMulLog (σ g) := fun h =>
          Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ => rfl
        simp_rw [hshift, ← Finset.sum_mul, τ.sum_eq_one, one_mul]
    _ = ∑ g : G, ∑ h : G, τ h * Real.negMulLog (σ (g - h)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ g : G, Real.negMulLog (convDist σ τ g) := Finset.sum_le_sum fun g _ => h1 g

/-! ## Section 2: Base-`p` Digit Blocks on `ZMod (p ^ M)` & Lemma 1.1 -/

/-- Ring homomorphism projection `ZMod (p ^ b) →+* ZMod (p ^ a)` for `a ≤ b`. -/
def projHom (p : ℕ) {a b : ℕ} (h : a ≤ b) : ZMod (p ^ b) →+* ZMod (p ^ a) :=
  ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ a))

/-- Projection of a probability distribution from `ZMod (p ^ b)` to `ZMod (p ^ a)`. -/
def projDist (p : ℕ) [NeZero p] {a b : ℕ} (h : a ≤ b)
    (σ : ProbDist (ZMod (p ^ b))) : ProbDist (ZMod (p ^ a)) :=
  mapDist (projHom p h) σ

lemma projHom_comp (p : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : ZMod (p ^ c)) :
    projHom p hab (projHom p hbc x) = projHom p (le_trans hab hbc) x := by
  unfold projHom
  have h : (ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))).comp
      (ZMod.castHom (Nat.pow_dvd_pow p hbc) (ZMod (p ^ b))) =
      ZMod.castHom (Nat.pow_dvd_pow p (le_trans hab hbc)) (ZMod (p ^ a)) :=
    ZMod.castHom_comp _ _
  exact RingHom.congr_fun h x

lemma projDist_comp (p : ℕ) [NeZero p] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (σ : ProbDist (ZMod (p ^ c))) :
    projDist p hab (projDist p hbc σ) = projDist p (le_trans hab hbc) σ := by
  unfold projDist
  rw [← mapDist_comp]
  congr 1; ext x; exact projHom_comp p hab hbc x

lemma projDist_id (p : ℕ) [NeZero p] {a : ℕ} (σ : ProbDist (ZMod (p ^ a))) :
    projDist p le_rfl σ = σ := by
  unfold projDist projHom
  have hid : (ZMod.castHom (dvd_refl (p ^ a)) (ZMod (p ^ a))) = RingHom.id _ := ZMod.castHom_self
  rw [hid]
  exact mapDist_id σ

lemma projHom_val {p a b : ℕ} [NeZero p] (h : a ≤ b) (x : ZMod (p ^ b)) :
    (projHom p h x).val = x.val % p ^ a := by
  have hcast : projHom p h x = (x.val : ZMod (p ^ a)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast (projHom p h) x.val
  rw [hcast, ZMod.val_natCast]

/-- Base-`p` digit block `[j, j + d)` of `x : ZMod (p ^ M)` as an element of `ZMod (p ^ d)`. -/
def digitBlock (p M j d : ℕ) (x : ZMod (p ^ M)) : ZMod (p ^ d) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ d))

/-- Coarse-to-fine carry bit `c_j(a, b) = (a.val + b.val) / p^j ∈ {0, 1}` on `ZMod (p ^ j)`. -/
def blockCarry (p j : ℕ) (a b : ZMod (p ^ j)) : ℕ :=
  (a.val + b.val) / p ^ j

lemma digitBlock_natCast_eq {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M) (n : ℕ) :
    digitBlock p M j d (n : ZMod (p ^ M)) = ((n / p ^ j : ℕ) : ZMod (p ^ d)) := by
  unfold digitBlock
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [ZMod.val_natCast]
  have hdiv : n = (n / p ^ M) * p ^ M + n % p ^ M := (Nat.div_add_mod' n (p ^ M)).symm
  have hM : p ^ M = p ^ j * p ^ (M - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hq : n / p ^ j = (n / p ^ M) * p ^ (M - j) + (n % p ^ M) / p ^ j := by
    have h1 : n = p ^ j * ((n / p ^ M) * p ^ (M - j)) + n % p ^ M := by
      calc n = (n / p ^ M) * p ^ M + n % p ^ M := hdiv
        _ = (n / p ^ M) * (p ^ j * p ^ (M - j)) + n % p ^ M := by rw [hM]
        _ = p ^ j * ((n / p ^ M) * p ^ (M - j)) + n % p ^ M := by ring
    conv_lhs => rw [h1]
    exact Nat.mul_add_div (pow_pos hp j) _ _
  rw [hq]
  have hdvd : p ^ d ∣ p ^ (M - j) := Nat.pow_dvd_pow p (by omega)
  have hzero : ((p ^ (M - j) : ℕ) : ZMod (p ^ d)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_add, Nat.cast_mul, hzero, mul_zero, zero_add]

/-- Exact coarse-to-fine carry identity for base-`p` digit blocks on `ZMod (p ^ M)`. -/
theorem digitBlock_add {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M) (a b : ZMod (p ^ M)) :
    digitBlock p M j d (a + b) =
      digitBlock p M j d a + digitBlock p M j d b +
      ((blockCarry p j (projHom p (by omega) a) (projHom p (by omega) b) : ℕ) : ZMod (p ^ d)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod (p ^ M)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hab, digitBlock_natCast_eq hjd (a.val + b.val)]
  have hpj_pos : 0 < p ^ j := pow_pos hp j
  have ha_split : a.val = a.val % p ^ j + p ^ j * (a.val / p ^ j) := (Nat.mod_add_div a.val (p ^ j)).symm
  have hb_split : b.val = b.val % p ^ j + p ^ j * (b.val / p ^ j) := (Nat.mod_add_div b.val (p ^ j)).symm
  have hsum : a.val + b.val = (a.val % p ^ j + b.val % p ^ j) + p ^ j * (a.val / p ^ j + b.val / p ^ j) := by
    linarith
  have hdiv : (a.val + b.val) / p ^ j =
      (a.val / p ^ j) + (b.val / p ^ j) + (a.val % p ^ j + b.val % p ^ j) / p ^ j := by
    rw [hsum, Nat.add_mul_div_left _ _ hpj_pos]
    omega
  rw [hdiv]
  push_cast
  unfold digitBlock blockCarry
  rw [projHom_val (by omega : j ≤ M) a, projHom_val (by omega : j ≤ M) b]

/-- `digitBlock` depends only on the projection modulo `p ^ (j + d)`. -/
lemma digitBlock_projHom {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M) (x : ZMod (p ^ M)) :
    digitBlock p (j + d) j d (projHom p hjd x) = digitBlock p M j d x := by
  have hx : projHom p hjd x = (x.val : ZMod (p ^ (j + d))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact map_natCast (projHom p hjd) x.val
  rw [hx, digitBlock_natCast_eq le_rfl x.val]
  rfl

/-- Exact bijection `ZMod (p ^ (j + d)) ≃ ZMod (p ^ j) × ZMod (p ^ d)`. -/
def projBlockEquiv (p j d : ℕ) [NeZero p] :
    ZMod (p ^ (j + d)) ≃ ZMod (p ^ j) × ZMod (p ^ d) where
  toFun x := (projHom p (Nat.le_add_right j d) x, digitBlock p (j + d) j d x)
  invFun q := ((q.1.val + p ^ j * q.2.val : ℕ) : ZMod (p ^ (j + d)))
  left_inv x := by
    dsimp only
    rw [projHom_val (Nat.le_add_right j d) x]
    unfold digitBlock
    rw [ZMod.val_natCast]
    have hxlt : x.val < p ^ j * p ^ d := by rw [← pow_add]; exact ZMod.val_lt x
    have hdiv_lt : x.val / p ^ j < p ^ d := Nat.div_lt_of_lt_mul (by linarith)
    rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv q := by
    dsimp only
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hq1 : q.1.val < p ^ j := ZMod.val_lt q.1
    have hq2 : q.2.val < p ^ d := ZMod.val_lt q.2
    have hlt : q.1.val + p ^ j * q.2.val < p ^ (j + d) := by
      rw [pow_add]
      have h1 : q.2.val + 1 ≤ p ^ d := hq2
      nlinarith [pow_pos hp j]
    ext
    · dsimp only
      apply ZMod.val_injective
      rw [projHom_val (Nat.le_add_right j d), ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq1]
    · dsimp only
      unfold digitBlock
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (pow_pos hp j),
          Nat.div_eq_of_lt hq1, zero_add, ZMod.natCast_zmod_val]

/-- Conditional digit-block law `σ^{a, j}` on `ZMod (p ^ d)` given `x ≡ a (mod p ^ j)`. -/
noncomputable def blockCondDist {p M : ℕ} [NeZero p] {j d : ℕ} (hjd : j + d ≤ M)
    (σ : ProbDist (ZMod (p ^ M))) (a : ZMod (p ^ j)) : ProbDist (ZMod (p ^ d)) :=
  mapDist (digitBlock p M j d) (condDist (projHom p (by omega : j ≤ M)) σ a)

/-- Exact chain rule for base-`p` digit blocks:
`H(π_{j+d} σ) - H(π_j σ) = E_{a ~ π_j σ}[H(σ^{a, j})]`. -/
theorem shannonH_projDist_sub {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M)
    (σ : ProbDist (ZMod (p ^ M))) :
    shannonH (projDist p hjd σ) - shannonH (projDist p (by omega : j ≤ M) σ) =
      ∑ a : ZMod (p ^ j), projDist p (by omega : j ≤ M) σ a *
        shannonH (blockCondDist hjd σ a) := by
  have hchain := shannonH_chain_rule (projHom p (Nat.le_add_right j d)) (projDist p hjd σ)
  have hcomp : mapDist (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) =
      projDist p (by omega : j ≤ M) σ := projDist_comp p (Nat.le_add_right j d) hjd σ
  rw [hcomp] at hchain
  suffices hcond : ∀ a : ZMod (p ^ j),
      projDist p (by omega : j ≤ M) σ a *
        shannonH (condDist (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) a) =
      projDist p (by omega : j ≤ M) σ a * shannonH (blockCondDist hjd σ a) by
    linarith [Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hcond a]
  intro a
  by_cases ha : projDist p (by omega : j ≤ M) σ a = 0
  · simp [ha]
  · have ha_pos : 0 < projDist p (by omega : j ≤ M) σ a :=
      lt_of_le_of_ne ((projDist p (by omega) σ).nonneg a) (Ne.symm ha)
    congr 1
    let μ := condDist (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) a
    have hpush : mapDist (digitBlock p (j + d) j d) μ = blockCondDist hjd σ a := by
      ext b
      unfold blockCondDist
      rw [mapDist_apply, mapDist_apply]
      have h1 : ∀ y : ZMod (p ^ (j + d)),
          μ y = if projHom p (Nat.le_add_right j d) y = a then
            projDist p hjd σ y / projDist p (by omega : j ≤ M) σ a else 0 := fun y => by
        dsimp only [μ]
        rw [condDist_apply_of_pos (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) (by rwa [hcomp]) y, hcomp]
      simp_rw [h1]
      trans ∑ y : ZMod (p ^ (j + d)), ∑ x : ZMod (p ^ M),
        if digitBlock p (j + d) j d y = b then
          (if projHom p (Nat.le_add_right j d) y = a then
            (if projHom p hjd x = y then σ x / projDist p (by omega : j ≤ M) σ a else 0)
          else 0)
        else 0
      · refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hdb : digitBlock p (j + d) j d y = b
        · simp only [hdb, ↓reduceIte]
          by_cases hpa : projHom p (Nat.le_add_right j d) y = a
          · simp only [hpa, ↓reduceIte, projDist, mapDist_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          · simp [hpa]
        · simp [hdb]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (projHom p hjd x)]
        · rw [digitBlock_projHom hjd x, projHom_comp p (Nat.le_add_right j d) hjd x,
              condDist_apply_of_pos (projHom p (by omega : j ≤ M)) σ ha_pos x]
          simp only [↓reduceIte]
          split_ifs <;> rfl
        · intro y _ hne
          have hne' : projHom p hjd x ≠ y := Ne.symm hne
          by_cases h1' : digitBlock p (j + d) j d y = b
          · by_cases h2' : projHom p (Nat.le_add_right j d) y = a
            · rw [ite_eq_left h1', ite_eq_left h2', ite_eq_right hne']
            · rw [ite_eq_left h1', ite_eq_right h2']
          · rw [ite_eq_right h1']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [← hpush, ← shannonH_mapDist_equiv (projBlockEquiv p j d) μ]
    unfold shannonH
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [mapDist_equiv_apply, mapDist_apply]
      let y0 := (projBlockEquiv p j d).symm (a, b)
      rw [Finset.sum_eq_single y0]
      · have hdb : digitBlock p (j + d) j d y0 = b :=
          congrArg Prod.snd ((projBlockEquiv p j d).apply_symm_apply (a, b))
        rw [ite_eq_left hdb]
      · intro y _ hne
        by_cases hdb : digitBlock p (j + d) j d y = b
        · rw [ite_eq_left hdb]
          have hpa : projHom p (Nat.le_add_right j d) y ≠ a := by
            intro hpa
            apply hne
            apply (projBlockEquiv p j d).injective
            rw [(projBlockEquiv p j d).apply_symm_apply]
            exact Prod.ext hpa hdb
          dsimp only [μ]
          rw [condDist_apply_of_pos (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) (by rwa [hcomp]) y,
              ite_eq_right hpa]
        · simp [hdb]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro a' _ hne
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [mapDist_equiv_apply]
      dsimp only [μ]
      rw [condDist_apply_of_pos (projHom p (Nat.le_add_right j d)) (projDist p hjd σ) (by rwa [hcomp])]
      have hpa : projHom p (Nat.le_add_right j d) ((projBlockEquiv p j d).symm (a', b)) = a' :=
        congrArg Prod.fst ((projBlockEquiv p j d).apply_symm_apply (a', b))
      rw [hpa, ite_eq_right hne, Real.negMulLog_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma shannonH_projDist_le_add {p M a b : ℕ} [NeZero p] (hab : a ≤ b) (hbM : b ≤ M)
    (σ : ProbDist (ZMod (p ^ M))) :
    shannonH (projDist p hbM σ) - shannonH (projDist p (le_trans hab hbM) σ) ≤
      ((b - a : ℕ) : ℝ) * Real.log (p : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  rw [Nat.add_sub_cancel_left, shannonH_projDist_sub hbM σ]
  have hle : ∀ x : ZMod (p ^ a),
      projDist p (by omega : a ≤ M) σ x * shannonH (blockCondDist hbM σ x) ≤
      projDist p (by omega : a ≤ M) σ x * ((d : ℝ) * Real.log (p : ℝ)) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ ((projDist p (by omega) σ).nonneg x)
    have hcard := shannonH_le_log_card (blockCondDist hbM σ x)
    rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hcard
    exact hcard
  calc ∑ x : ZMod (p ^ a), projDist p (by omega : a ≤ M) σ x * shannonH (blockCondDist hbM σ x)
      ≤ ∑ x : ZMod (p ^ a), projDist p (by omega : a ≤ M) σ x * ((d : ℝ) * Real.log (p : ℝ)) :=
        Finset.sum_le_sum fun x _ => hle x
    _ = (d : ℝ) * Real.log (p : ℝ) := by
        rw [← Finset.sum_mul, (projDist p (by omega) σ).sum_eq_one, one_mul]

/-- Unit-scaling invariance of conditional block entropy on `ZMod (p ^ M)`. -/
theorem shannonH_blockCondDist_unit_scale {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M)
    (u : (ZMod (p ^ M))ˣ) (σ : ProbDist (ZMod (p ^ M))) (a : ZMod (p ^ j)) :
    shannonH (blockCondDist hjd (mapDist (fun x => (u : ZMod (p ^ M)) * x) σ)
      (projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) * a)) =
      shannonH (blockCondDist hjd σ a) := by
  let u_jd : (ZMod (p ^ (j + d)))ˣ := Units.map (projHom p hjd).toMonoidHom u
  let u_j : (ZMod (p ^ j))ˣ := Units.map (projHom p (by omega : j ≤ M)).toMonoidHom u
  have huj_val : (u_j : ZMod (p ^ j)) = projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) := rfl
  let e_a : ZMod (p ^ d) ≃ ZMod (p ^ d) :=
    { toFun := fun b =>
        digitBlock p (j + d) j d ((u_jd : ZMod (p ^ (j + d))) * (projBlockEquiv p j d).symm (a, b))
      invFun := fun b' =>
        digitBlock p (j + d) j d (((u_jd⁻¹ : (ZMod (p ^ (j + d)))ˣ) : ZMod (p ^ (j + d))) *
          (projBlockEquiv p j d).symm ((u_j : ZMod (p ^ j)) * a, b'))
      left_inv := fun b => by
        dsimp only
        set z := (u_jd : ZMod (p ^ (j + d))) * (projBlockEquiv p j d).symm (a, b)
        have hproj : projHom p (Nat.le_add_right j d) z = (u_j : ZMod (p ^ j)) * a := by
          dsimp only [z, u_jd, u_j]
          rw [map_mul]
          simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
          rw [projHom_comp p (Nat.le_add_right j d) hjd]
          have hfst : projHom p (Nat.le_add_right j d) ((projBlockEquiv p j d).symm (a, b)) = a :=
            congrArg Prod.fst ((projBlockEquiv p j d).apply_symm_apply (a, b))
          rw [hfst]
        have hrec : (projBlockEquiv p j d).symm ((u_j : ZMod (p ^ j)) * a,
            digitBlock p (j + d) j d z) = z := by
          rw [← hproj]
          exact (projBlockEquiv p j d).symm_apply_apply z
        rw [hrec]
        dsimp only [z]
        rw [← mul_assoc, Units.inv_mul, one_mul]
        exact congrArg Prod.snd ((projBlockEquiv p j d).apply_symm_apply (a, b))
      right_inv := fun b' => by
        dsimp only
        set z' := ((u_jd⁻¹ : (ZMod (p ^ (j + d)))ˣ) : ZMod (p ^ (j + d))) *
          (projBlockEquiv p j d).symm ((u_j : ZMod (p ^ j)) * a, b')
        have hproj : projHom p (Nat.le_add_right j d) z' = a := by
          dsimp only [z']
          rw [map_mul]
          have hfst : projHom p (Nat.le_add_right j d)
              ((projBlockEquiv p j d).symm ((u_j : ZMod (p ^ j)) * a, b')) =
              (u_j : ZMod (p ^ j)) * a :=
            congrArg Prod.fst ((projBlockEquiv p j d).apply_symm_apply _)
          rw [hfst, huj_val]
          have hinv : projHom p (Nat.le_add_right j d)
              (((u_jd⁻¹ : (ZMod (p ^ (j + d)))ˣ) : ZMod (p ^ (j + d)))) *
              projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) = 1 := by
            have h1 := congrArg (projHom p (Nat.le_add_right j d)) (Units.inv_mul u_jd)
            rw [map_mul, map_one] at h1
            have h2 : projHom p (Nat.le_add_right j d) (u_jd : ZMod (p ^ (j + d))) =
                projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) :=
              projHom_comp p (Nat.le_add_right j d) hjd (u : ZMod (p ^ M))
            rwa [h2] at h1
          rw [← mul_assoc, hinv, one_mul]
        have hrec : (projBlockEquiv p j d).symm (a, digitBlock p (j + d) j d z') = z' := by
          rw [← hproj]
          exact (projBlockEquiv p j d).symm_apply_apply z'
        rw [hrec]
        dsimp only [z']
        rw [← mul_assoc, Units.mul_inv, one_mul]
        exact congrArg Prod.snd ((projBlockEquiv p j d).apply_symm_apply _) }
  let σu := mapDist (fun x => (u : ZMod (p ^ M)) * x) σ
  have hmarg : projDist p (by omega : j ≤ M) σu ((u_j : ZMod (p ^ j)) * a) =
      projDist p (by omega : j ≤ M) σ a := by
    have hmul_eq : projDist p (by omega : j ≤ M) σu =
        mapDist (fun y => (u_j : ZMod (p ^ j)) * y) (projDist p (by omega : j ≤ M) σ) := by
      dsimp only [σu, projDist]
      rw [← mapDist_comp, ← mapDist_comp]
      congr 1; ext x; simp [Function.comp_apply, map_mul, u_j]
    rw [hmul_eq]
    exact (mapDist_equiv_apply (Units.mulLeft u_j) (projDist p (by omega : j ≤ M) σ) ((u_j : ZMod (p ^ j)) * a)).trans
      (by simp)
  by_cases ha : projDist p (by omega : j ≤ M) σ a = 0
  · have hau : projDist p (by omega : j ≤ M) σu ((u_j : ZMod (p ^ j)) * a) = 0 := hmarg.trans ha
    unfold blockCondDist condDist
    rw [show projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) * a = (u_j : ZMod (p ^ j)) * a from rfl,
        dite_eq_left (show mapDist (projHom p (by omega)) σu ((u_j : ZMod (p ^ j)) * a) = 0 from hau),
        dite_eq_left (show mapDist (projHom p (by omega)) σ a = 0 from ha)]
  · have ha_pos : 0 < projDist p (by omega : j ≤ M) σ a :=
      lt_of_le_of_ne ((projDist p (by omega) σ).nonneg a) (Ne.symm ha)
    have hau_pos : 0 < projDist p (by omega : j ≤ M) σu ((u_j : ZMod (p ^ j)) * a) := hmarg.symm ▸ ha_pos
    have hdist_eq : blockCondDist hjd σu ((u_j : ZMod (p ^ j)) * a) =
        mapDist e_a (blockCondDist hjd σ a) := by
      ext b'
      rw [mapDist_equiv_apply]
      unfold blockCondDist
      rw [mapDist_apply, mapDist_apply]
      refine Fintype.sum_equiv (Units.mulLeft u).symm _ _ fun y => ?_
      set x := ((u⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * y
      have hsymm_eq : (Units.mulLeft u).symm y = x := rfl
      rw [hsymm_eq]
      have hy : y = (u : ZMod (p ^ M)) * x := by simp [x, ← mul_assoc]
      rw [condDist_apply_of_pos (projHom p (by omega)) σu hau_pos y,
          condDist_apply_of_pos (projHom p (by omega)) σ ha_pos x]
      have hσu : σu y = σ x := by
        dsimp only [σu]
        have := mapDist_equiv_apply (Units.mulLeft u) σ y
        simpa [x] using this
      have hproj_iff : projHom p (by omega : j ≤ M) y = (u_j : ZMod (p ^ j)) * a ↔
          projHom p (by omega : j ≤ M) x = a := by
        rw [hy, map_mul, ← huj_val]
        exact ⟨fun h => by
          have h1 := congrArg (fun t => ((u_j⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * t) h
          rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at h1,
          fun h => by rw [h]⟩
      by_cases hpx : projHom p (by omega : j ≤ M) x = a
      · have hpy : projHom p (by omega : j ≤ M) y = (u_j : ZMod (p ^ j)) * a := hproj_iff.mpr hpx
        have hdb_iff : digitBlock p M j d y = b' ↔ digitBlock p M j d x = e_a.symm b' := by
          have hdb_y : digitBlock p M j d y = e_a (digitBlock p M j d x) := by
            rw [← digitBlock_projHom hjd y, hy, map_mul]
            have hx_eq : projHom p hjd x = (projBlockEquiv p j d).symm (a, digitBlock p M j d x) := by
              rw [← digitBlock_projHom hjd x, ← hpx, ← projHom_comp p (Nat.le_add_right j d) hjd x]
              exact ((projBlockEquiv p j d).symm_apply_apply _).symm
            rw [hx_eq]; rfl
          rw [hdb_y]
          exact ⟨fun h => by rw [← h, e_a.symm_apply_apply], fun h => by rw [h, e_a.apply_symm_apply]⟩
        simp only [hpy, hpx, ↓reduceIte, hσu]
        by_cases hdb : digitBlock p M j d x = e_a.symm b'
        · rw [ite_eq_left (hdb_iff.mpr hdb), ite_eq_left hdb]
          change σ x / projDist p (by omega : j ≤ M) σu ((u_j : ZMod (p ^ j)) * a) =
            σ x / projDist p (by omega : j ≤ M) σ a
          rw [hmarg]
        · rw [ite_eq_right (mt hdb_iff.mp hdb), ite_eq_right hdb]
      · have hpy : projHom p (by omega : j ≤ M) y ≠ (u_j : ZMod (p ^ j)) * a := mt hproj_iff.mp hpx
        simp [hpy, hpx]
    rw [show projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) * a = (u_j : ZMod (p ^ j)) * a from rfl,
        hdist_eq, shannonH_mapDist_equiv]

/-- Single-block zero-carry convolution entropy inequality on `ZMod (p ^ M)`:
for any `j + d ≤ M` and any `σ, τ : ProbDist (ZMod (p ^ M))`,
`(H(π_{j+d}(σ * τ)) - H(π_j(σ * τ))) - (H(π_{j+d}(σ)) - H(π_j(σ))) ≥
  E_{a ~ π_j σ, b ~ π_j τ}[H(σ^{a, j} * τ^{b, j}) - H(σ^{a, j})] ≥ 0`. -/
theorem single_block_conv_entropy_ineq {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M)
    (σ τ : ProbDist (ZMod (p ^ M))) :
    (∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
      projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
        (shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) -
         shannonH (blockCondDist hjd σ a))) ≤
    (shannonH (projDist p hjd (convDist σ τ)) - shannonH (projDist p (by omega : j ≤ M) (convDist σ τ))) -
    (shannonH (projDist p hjd σ) - shannonH (projDist p (by omega : j ≤ M) σ)) ∧
    0 ≤ ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
      projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
        (shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) -
         shannonH (blockCondDist hjd σ a)) := by
  have hnonneg : 0 ≤ ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
      projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
        (shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) -
         shannonH (blockCondDist hjd σ a)) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg ((projDist p (by omega) σ).nonneg a) ((projDist p (by omega) τ).nonneg b)) ?_
    linarith [shannonH_le_convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)]
  refine ⟨?_, hnonneg⟩
  rw [shannonH_projDist_sub hjd (convDist σ τ), shannonH_projDist_sub hjd σ]
  have hσ_expand : (∑ a : ZMod (p ^ j), projDist p (by omega : j ≤ M) σ a * shannonH (blockCondDist hjd σ a)) =
      ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
        projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
          shannonH (blockCondDist hjd σ a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (∑ b : ZMod (p ^ j), projDist p (by omega : j ≤ M) σ a *
        projDist p (by omega : j ≤ M) τ b * shannonH (blockCondDist hjd σ a)) =
        (∑ b : ZMod (p ^ j), projDist p (by omega : j ≤ M) τ b) *
          (projDist p (by omega : j ≤ M) σ a * shannonH (blockCondDist hjd σ a)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, (projDist p (by omega) τ).sum_eq_one, one_mul]
  suffices hmain :
      ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
        projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
          shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) ≤
      ∑ c : ZMod (p ^ j), projDist p (by omega : j ≤ M) (convDist σ τ) c *
        shannonH (blockCondDist hjd (convDist σ τ) c) by
    rw [hσ_expand]
    have hsub : (∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
          projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
            (shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) -
             shannonH (blockCondDist hjd σ a))) =
        (∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
          projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
            shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b))) -
        (∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
          projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
            shannonH (blockCondDist hjd σ a)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  let f : ZMod (p ^ M) × ZMod (p ^ M) → ZMod (p ^ j) × ZMod (p ^ j) :=
    fun q => (projHom p (by omega : j ≤ M) q.1, projHom p (by omega : j ≤ M) q.2)
  let h : ZMod (p ^ j) × ZMod (p ^ j) → ZMod (p ^ j) := fun ab => ab.1 + ab.2
  let g : ZMod (p ^ M) × ZMod (p ^ M) → ZMod (p ^ d) := fun q => digitBlock p M j d (q.1 + q.2)
  have hineq := shannonH_cond_le_of_comp (prodDist σ τ) g f h
  have hmap_f : mapDist f (prodDist σ τ) =
      prodDist (projDist p (by omega : j ≤ M) σ) (projDist p (by omega : j ≤ M) τ) := by
    ext ⟨a, b⟩
    rw [mapDist_apply, Fintype.sum_prod_type]
    simp only [prodDist, projDist, mapDist_apply, f, Prod.mk.injEq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by
      by_cases hx : projHom p (by omega : j ≤ M) x = a <;>
      by_cases hy : projHom p (by omega : j ≤ M) y = b <;>
      simp [hx, hy]
  have hlhs_eq : (∑ ab : ZMod (p ^ j) × ZMod (p ^ j),
        mapDist f (prodDist σ τ) ab * shannonH (mapDist g (condDist f (prodDist σ τ) ab))) =
      ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
        projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
          shannonH (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hmap_f]
    change projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b * _ = _
    by_cases ha : projDist p (by omega : j ≤ M) σ a = 0
    · simp [ha]
    · by_cases hb : projDist p (by omega : j ≤ M) τ b = 0
      · simp [hb]
      · have ha_pos : 0 < projDist p (by omega : j ≤ M) σ a :=
          lt_of_le_of_ne ((projDist p (by omega) σ).nonneg a) (Ne.symm ha)
        have hb_pos : 0 < projDist p (by omega : j ≤ M) τ b :=
          lt_of_le_of_ne ((projDist p (by omega) τ).nonneg b) (Ne.symm hb)
        have hab_pos : 0 < mapDist f (prodDist σ τ) (a, b) := by
          rw [hmap_f]; exact mul_pos ha_pos hb_pos
        congr 1
        have hcond_prod : condDist f (prodDist σ τ) (a, b) =
            prodDist (condDist (projHom p (by omega : j ≤ M)) σ a)
                     (condDist (projHom p (by omega : j ≤ M)) τ b) := by
          ext ⟨x, y⟩
          rw [condDist_apply_of_pos f (prodDist σ τ) hab_pos (x, y), hmap_f]
          simp only [prodDist, f, Prod.mk.injEq]
          rw [condDist_apply_of_pos (projHom p (by omega)) σ ha_pos x,
              condDist_apply_of_pos (projHom p (by omega)) τ hb_pos y]
          by_cases hx : projHom p (by omega : j ≤ M) x = a
          · by_cases hy : projHom p (by omega : j ≤ M) y = b
            · simp only [hx, hy, and_self, ↓reduceIte]
              have ha' : (mapDist (projHom p (by omega : j ≤ M)) σ) a ≠ 0 := ha
              have hb' : (mapDist (projHom p (by omega : j ≤ M)) τ) b ≠ 0 := hb
              change σ x * τ y / (mapDist (projHom p (by omega : j ≤ M)) σ a *
                mapDist (projHom p (by omega : j ≤ M)) τ b) = _
              field_simp [ha', hb']
            · simp [hx, hy]
          · simp [hx]
        let c : ZMod (p ^ d) := (blockCarry p j a b : ZMod (p ^ d))
        have hpush_g : mapDist g (condDist f (prodDist σ τ) (a, b)) =
            mapDist (fun z => z + c) (convDist (blockCondDist hjd σ a) (blockCondDist hjd τ b)) := by
          rw [hcond_prod, convDist_eq_mapDist_add]
          have hprod_map : prodDist (blockCondDist hjd σ a) (blockCondDist hjd τ b) =
              mapDist (fun q : ZMod (p ^ M) × ZMod (p ^ M) => (digitBlock p M j d q.1, digitBlock p M j d q.2))
                (prodDist (condDist (projHom p (by omega : j ≤ M)) σ a)
                          (condDist (projHom p (by omega : j ≤ M)) τ b)) := by
            ext ⟨u, v⟩
            rw [mapDist_apply, Fintype.sum_prod_type]
            simp only [prodDist, blockCondDist, mapDist_apply, Prod.mk.injEq]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by
              by_cases hx : digitBlock p M j d x = u <;>
              by_cases hy : digitBlock p M j d y = v <;>
              simp [hx, hy]
          rw [hprod_map, ← mapDist_comp, ← mapDist_comp]
          ext z
          rw [mapDist_apply, mapDist_apply]
          refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
          dsimp only [g, Function.comp_apply, prodDist]
          by_cases hx : projHom p (by omega : j ≤ M) x = a
          · by_cases hy : projHom p (by omega : j ≤ M) y = b
            · have hdb : digitBlock p M j d (x + y) = digitBlock p M j d x + digitBlock p M j d y + c := by
                rw [digitBlock_add hjd x y, hx, hy]
              simp only [hdb]
            · rw [condDist_apply_of_pos (projHom p (by omega)) τ hb_pos y, ite_eq_right hy, mul_zero]
              simp
          · rw [condDist_apply_of_pos (projHom p (by omega)) σ ha_pos x, ite_eq_right hx, zero_mul]
            simp
        rw [hpush_g, shannonH_translate]
  have hrhs_eq : (∑ c : ZMod (p ^ j),
        mapDist (h ∘ f) (prodDist σ τ) c * shannonH (mapDist g (condDist (h ∘ f) (prodDist σ τ) c))) =
      ∑ c : ZMod (p ^ j), projDist p (by omega : j ≤ M) (convDist σ τ) c *
        shannonH (blockCondDist hjd (convDist σ τ) c) := by
    have hhf : h ∘ f = (projHom p (by omega : j ≤ M)) ∘ (fun q : ZMod (p ^ M) × ZMod (p ^ M) => q.1 + q.2) := by
      ext ⟨x, y⟩; simp [h, f, map_add]
    have hmap_hf : mapDist (h ∘ f) (prodDist σ τ) = projDist p (by omega : j ≤ M) (convDist σ τ) := by
      rw [hhf, mapDist_comp, ← convDist_eq_mapDist_add]; rfl
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmap_hf]
    by_cases hc : projDist p (by omega : j ≤ M) (convDist σ τ) c = 0
    · simp [hc]
    · have hc_pos : 0 < projDist p (by omega : j ≤ M) (convDist σ τ) c :=
        lt_of_le_of_ne ((projDist p (by omega) (convDist σ τ)).nonneg c) (Ne.symm hc)
      congr 1; congr 1
      ext z
      unfold blockCondDist
      rw [mapDist_apply, mapDist_apply]
      have hadd_cond : mapDist (fun q : ZMod (p ^ M) × ZMod (p ^ M) => q.1 + q.2)
          (condDist (h ∘ f) (prodDist σ τ) c) =
          condDist (projHom p (by omega : j ≤ M)) (convDist σ τ) c := by
        ext w
        rw [mapDist_apply, condDist_apply_of_pos (projHom p (by omega)) (convDist σ τ) hc_pos w]
        conv_rhs => rw [convDist_eq_mapDist_add, mapDist_apply]
        by_cases hwc : projHom p (by omega : j ≤ M) w = c
        · simp only [hwc, ↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [condDist_apply_of_pos (h ∘ f) (prodDist σ τ) (by rwa [hmap_hf]) q, hmap_hf, hhf]
          simp only [Function.comp_apply]
          by_cases hqw : q.1 + q.2 = w
          · have hproj_q : projHom p (by omega : j ≤ M) (q.1 + q.2) = c := by rwa [hqw]
            rw [ite_eq_left hqw, ite_eq_left hproj_q, ite_eq_left hqw]
            congr 1
            rw [← convDist_eq_mapDist_add]; rfl
          · rw [ite_eq_right hqw, ite_eq_right hqw, zero_div]
        · simp only [hwc, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [condDist_apply_of_pos (h ∘ f) (prodDist σ τ) (by rwa [hmap_hf]) q, hhf]
          simp only [Function.comp_apply]
          by_cases hqw : q.1 + q.2 = w
          · have hproj_q : projHom p (by omega : j ≤ M) (q.1 + q.2) ≠ c := by rwa [hqw]
            rw [ite_eq_left hqw, ite_eq_right hproj_q]
          · rw [ite_eq_right hqw]
      have hg_eq : mapDist g (condDist (h ∘ f) (prodDist σ τ) c) =
          mapDist (digitBlock p M j d) (condDist (projHom p (by omega : j ≤ M)) (convDist σ τ) c) := by
        rw [← hadd_cond, ← mapDist_comp]; rfl
      exact congrArg (fun μ : ProbDist (ZMod (p ^ d)) => μ z) hg_eq
  rw [← hlhs_eq, ← hrhs_eq]
  exact hineq

/-- **Lemma 1.1 (`lemma_1_1_zero_carry_multiscale_entropy`):**
For every prime `p ≥ 3`, every `M ≥ d ≥ 1`, and any `σ, τ : ProbDist (ZMod (p ^ M))`:
`H_M^{(p)}(σ * τ) - H_M^{(p)}(σ) ≥ (1 / d) ∑_{j=0}^{M-d} E_{a~σ, b~τ}[H(σ^{a,j} * τ^{b,j}) - H(σ^{a,j})] ≥ 0`. -/
theorem lemma_1_1_zero_carry_multiscale_entropy
    {p M d : ℕ} [NeZero p] (_hp : Nat.Prime p) (_hp3 : 3 ≤ p) (hd : 1 ≤ d) (hdM : d ≤ M)
    (σ τ : ProbDist (ZMod (p ^ M))) :
    let avgGain : ℝ :=
      (1 / (d : ℝ)) * ∑ j : Fin (M - d + 1),
        ∑ a : ZMod (p ^ j.1), ∑ b : ZMod (p ^ j.1),
          projDist p (by omega : j.1 ≤ M) σ a * projDist p (by omega : j.1 ≤ M) τ b *
            (shannonH (convDist (blockCondDist (by omega : j.1 + d ≤ M) σ a)
                                (blockCondDist (by omega : j.1 + d ≤ M) τ b)) -
             shannonH (blockCondDist (by omega : j.1 + d ≤ M) σ a))
    avgGain ≤ shannonH (convDist σ τ) - shannonH σ ∧ 0 ≤ avgGain := by
  let F : (k : ℕ) → k ≤ M → ℝ := fun k hk =>
    shannonH (projDist p hk (convDist σ τ)) - shannonH (projDist p hk σ)
  have hF0 : F 0 (Nat.zero_le M) = 0 := by
    dsimp only [F]
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    rw [shannonH_subsingleton, shannonH_subsingleton, sub_self]
  have hFM : F M le_rfl = shannonH (convDist σ τ) - shannonH σ := by
    dsimp only [F]; rw [projDist_id, projDist_id]
  have hF_mono : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M), F a (le_trans hab hb) ≤ F b hb := by
    intro a b hab hb
    obtain ⟨w, rfl⟩ : ∃ w, b = a + w := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
    have hsb := single_block_conv_entropy_ineq hb σ τ
    dsimp only [F]
    linarith [hsb.1, hsb.2]
  let g : (j : ℕ) → j + d ≤ M → ℝ := fun j hj =>
    ∑ a : ZMod (p ^ j), ∑ b : ZMod (p ^ j),
      projDist p (by omega : j ≤ M) σ a * projDist p (by omega : j ≤ M) τ b *
        (shannonH (convDist (blockCondDist hj σ a) (blockCondDist hj τ b)) -
         shannonH (blockCondDist hj σ a))
  have hg_nonneg : ∀ (j : ℕ) (hj : j + d ≤ M), 0 ≤ g j hj :=
    fun j hj => (single_block_conv_entropy_ineq hj σ τ).2
  have hg_le : ∀ (j : ℕ) (hj : j + d ≤ M), g j hj ≤ F (j + d) hj - F j (by omega) := by
    intro j hj
    have h1 := (single_block_conv_entropy_ineq hj σ τ).1
    dsimp only [g, F]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_nonneg : 0 ≤ (1 / (d : ℝ)) * ∑ j : Fin (M - d + 1), g j.1 (by omega) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hg_nonneg j.1 (by omega))
  refine ⟨?_, havg_nonneg⟩
  have hphase : ∀ ρ : Fin d,
      (∑ t ∈ Finset.range ((M - ρ.1) / d),
        if h : ρ.1 + t * d + d ≤ M then g (ρ.1 + t * d) h else 0) ≤ F M le_rfl := by
    intro ρ
    set R := (M - ρ.1) / d
    have hbound : ∀ t ≤ R, ρ.1 + t * d ≤ M := by
      intro t ht
      have h1 : t * d ≤ R * d := Nat.mul_le_mul_right d ht
      have h2 : R * d ≤ M - ρ.1 := Nat.div_mul_le_self (M - ρ.1) d
      have h3 : ρ.1 ≤ M := by omega
      omega
    have hρM : ρ.1 ≤ M := by omega
    have htele : ∀ n : ℕ, (hn : n ≤ R) →
        (∑ t ∈ Finset.range n, if h : ρ.1 + t * d + d ≤ M then g (ρ.1 + t * d) h else 0) ≤
          F (ρ.1 + n * d) (hbound n hn) - F ρ.1 hρM := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ]
        have hstep_le : ρ.1 + n * d + d ≤ M := by
          have := hbound (n + 1) hn
          rw [Nat.add_mul, one_mul] at this; omega
        rw [dite_eq_left hstep_le]
        have hih := ih (Nat.le_of_succ_le hn)
        have h1 := hg_le (ρ.1 + n * d) hstep_le
        have heq : ρ.1 + (n + 1) * d = ρ.1 + n * d + d := by ring
        have hFeq : F (ρ.1 + (n + 1) * d) (hbound (n + 1) hn) = F (ρ.1 + n * d + d) hstep_le := by
          congr 1
        rw [hFeq]
        linarith
    have hR := htele R le_rfl
    have htop : F (ρ.1 + R * d) (hbound R le_rfl) ≤ F M le_rfl := hF_mono (hbound R le_rfl) le_rfl
    have hbot : 0 ≤ F ρ.1 hρM := by
      rw [← hF0]; exact hF_mono (Nat.zero_le _) hρM
    linarith
  have hsum_phase :
      (∑ j : Fin (M - d + 1), g j.1 (by omega)) =
      ∑ ρ : Fin d, ∑ t ∈ Finset.range ((M - ρ.1) / d),
        if h : ρ.1 + t * d + d ≤ M then g (ρ.1 + t * d) h else 0 := by
    have hsig : (∑ ρ : Fin d, ∑ t ∈ Finset.range ((M - ρ.1) / d),
          if h : ρ.1 + t * d + d ≤ M then g (ρ.1 + t * d) h else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin d)).sigma (fun ρ => Finset.range ((M - ρ.1) / d)),
          if h : p.1.1 + p.2 * d + d ≤ M then g (p.1.1 + p.2 * d) h else 0 := by
      rw [Finset.sum_sigma]
    rw [hsig]
    refine Finset.sum_bij (fun j _ => ⟨⟨j.1 % d, Nat.mod_lt j.1 (by omega)⟩, j.1 / d⟩) ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
      have hdm : d * (j.1 / d) + j.1 % d = j.1 := Nat.div_add_mod j.1 d
      have hdm' : (j.1 / d) * d + j.1 % d = j.1 := by linarith
      have hj : j.1 + d ≤ M := by omega
      have hmod_le : j.1 % d ≤ j.1 := Nat.mod_le j.1 d
      have hle : (j.1 / d + 1) * d ≤ M - j.1 % d := by
        rw [Nat.add_mul, one_mul]; omega
      exact (Nat.lt_div_iff_mul_lt (by omega : 0 < d)).mpr (by rw [Nat.add_mul, one_mul] at hle; omega)
    · intro j₁ _ j₂ _ heq
      have h1 : j₁.1 % d = j₂.1 % d := congrArg (fun p : Σ _ : Fin d, ℕ => p.1.1) heq
      have h2 : j₁.1 / d = j₂.1 / d := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hdm1 : d * (j₁.1 / d) + j₁.1 % d = j₁.1 := Nat.div_add_mod j₁.1 d
      have hdm2 : d * (j₂.1 / d) + j₂.1 % d = j₂.1 := Nat.div_add_mod j₂.1 d
      rw [h1, h2] at hdm1
      exact Fin.ext (by omega)
    · intro ⟨ρ, t⟩ hp'
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hp'
      have ht : (t + 1) * d ≤ M - ρ.1 := by
        have hlt : t + 1 ≤ (M - ρ.1) / d := hp'
        exact le_trans (Nat.mul_le_mul_right d hlt) (Nat.div_mul_le_self (M - ρ.1) d)
      have hltM : ρ.1 + t * d < M - d + 1 := by
        have h1 : ρ.1 ≤ M := by omega
        rw [Nat.add_mul, one_mul] at ht; omega
      refine ⟨⟨ρ.1 + t * d, hltM⟩, Finset.mem_univ _, ?_⟩
      have hmod : (ρ.1 + t * d) % d = ρ.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ρ.2]
      have hdiv : (ρ.1 + t * d) / d = t := by
        rw [Nat.add_mul_div_right _ _ (by omega : 0 < d), Nat.div_eq_of_lt ρ.2, zero_add]
      exact Sigma.ext (Fin.ext hmod) (heq_of_eq hdiv)
    · intro j _
      have heq : j.1 % d + (j.1 / d) * d = j.1 := by linarith [Nat.div_add_mod j.1 d]
      have hle : j.1 % d + (j.1 / d) * d + d ≤ M := by omega
      rw [dite_eq_left hle]
      congr 1
      exact heq.symm
  have htot : (∑ j : Fin (M - d + 1), g j.1 (by omega)) ≤ (d : ℝ) * F M le_rfl := by
    rw [hsum_phase]
    calc ∑ ρ : Fin d, ∑ t ∈ Finset.range ((M - ρ.1) / d),
          (if h : ρ.1 + t * d + d ≤ M then g (ρ.1 + t * d) h else 0)
        ≤ ∑ _ρ : Fin d, F M le_rfl := Finset.sum_le_sum fun ρ _ => hphase ρ
      _ = (d : ℝ) * F M le_rfl := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← hFM, one_div, inv_mul_le_iff₀ hd_pos]
  exact htot

/-! ## Section 3: Compactness & Strict Concavity Uniform Growth (Lemma 1.2) -/

/-- Strict Jensen inequality for `Real.negMulLog`: if two positively weighted points differ,
the inequality is strict. -/
private lemma strict_jensen_negMulLog {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w p : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s)
    (hw₁ : 0 < w i₁) (hw₂ : 0 < w i₂) (hne : p i₁ ≠ p i₂) :
    ∑ i ∈ s, w i * Real.negMulLog (p i) < Real.negMulLog (∑ i ∈ s, w i * p i) := by
  have hi_ne : i₁ ≠ i₂ := fun h => hne (congrArg p h)
  set u := w i₁ + w i₂
  have hu_pos : 0 < u := by linarith
  set a := w i₁ / u
  set b := w i₂ / u
  have ha_pos : 0 < a := div_pos hw₁ hu_pos
  have hb_pos : 0 < b := div_pos hw₂ hu_pos
  have hab : a + b = 1 := by dsimp only [a, b, u]; field_simp [hu_pos.ne']
  set m := a * p i₁ + b * p i₂
  have hm_nonneg : 0 ≤ m := by positivity [hp0 i₁ hi₁, hp0 i₂ hi₂]
  have hstrict := Real.strictConcaveOn_negMulLog.2 (hp0 i₁ hi₁) (hp0 i₂ hi₂) hne ha_pos hb_pos hab
  simp only [smul_eq_mul] at hstrict
  have h2pt : w i₁ * Real.negMulLog (p i₁) + w i₂ * Real.negMulLog (p i₂) < u * Real.negMulLog m := by
    have hmul := mul_lt_mul_of_pos_left hstrict hu_pos
    have hlhs : u * (a * Real.negMulLog (p i₁) + b * Real.negMulLog (p i₂)) =
        w i₁ * Real.negMulLog (p i₁) + w i₂ * Real.negMulLog (p i₂) := by
      dsimp only [a, b]; field_simp [hu_pos.ne']
    linarith
  have hum : u * m = w i₁ * p i₁ + w i₂ * p i₂ := by
    dsimp only [m, a, b]; field_simp [hu_pos.ne']
  let s' := (s.erase i₁).erase i₂
  have hi₁_not : i₁ ∉ s' := by simp [s']
  have hi₂_mem : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hi_ne.symm, hi₂⟩
  have hsplit : ∀ f : ι → ℝ, ∑ i ∈ s, f i = f i₁ + f i₂ + ∑ i ∈ s', f i := by
    intro f
    have h1 := Finset.add_sum_erase s f hi₁
    have h2 := Finset.add_sum_erase (s.erase i₁) f hi₂_mem
    dsimp only [s']; linarith
  let w' : ι → ℝ := fun i => if i = i₁ then u else w i
  let p' : ι → ℝ := fun i => if i = i₁ then m else p i
  have hw'0 : ∀ i ∈ insert i₁ s', 0 ≤ w' i := by
    intro i hi
    by_cases h : i = i₁
    · simp [w', h, hu_pos.le]
    · have hi' : i ∈ s' := (Finset.mem_insert.mp hi).resolve_left h
      have his : i ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi')
      simp [w', h, hw0 i his]
  have hp'0 : ∀ i ∈ insert i₁ s', 0 ≤ p' i := by
    intro i hi
    by_cases h : i = i₁
    · simp [p', h, hm_nonneg]
    · have hi' : i ∈ s' := (Finset.mem_insert.mp hi).resolve_left h
      have his : i ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi')
      simp [p', h, hp0 i his]
  have hw'1 : ∑ i ∈ insert i₁ s', w' i = 1 := by
    rw [Finset.sum_insert hi₁_not]
    simp only [w', ↓reduceIte]
    have hrest : ∑ i ∈ s', (if i = i₁ then u else w i) = ∑ i ∈ s', w i :=
      Finset.sum_congr rfl fun i hi => ite_eq_right fun heq => hi₁_not (by rwa [← heq])
    rw [hrest]
    linarith [hsplit w]
  have hp'sum : ∑ i ∈ insert i₁ s', w' i * p' i = ∑ i ∈ s, w i * p i := by
    rw [Finset.sum_insert hi₁_not]
    simp only [w', p', ↓reduceIte]
    have hrest : ∑ i ∈ s', (if i = i₁ then u else w i) * (if i = i₁ then m else p i) =
        ∑ i ∈ s', w i * p i :=
      Finset.sum_congr rfl fun i hi => by
        have hne1 : i ≠ i₁ := fun heq => hi₁_not (heq ▸ hi)
        simp [hne1]
    rw [hrest, hum, hsplit (fun i => w i * p i)]
  have hj := Real.concaveOn_negMulLog.le_map_sum hw'0 hw'1 hp'0
  simp only [smul_eq_mul] at hj
  rw [hp'sum, Finset.sum_insert hi₁_not] at hj
  simp only [w', p', ↓reduceIte] at hj
  have hrestH : ∑ i ∈ s', (if i = i₁ then u else w i) * Real.negMulLog (if i = i₁ then m else p i) =
      ∑ i ∈ s', w i * Real.negMulLog (p i) :=
    Finset.sum_congr rfl fun i hi => by
      have hne1 : i ≠ i₁ := fun heq => hi₁_not (heq ▸ hi)
      simp [hne1]
  rw [hrestH] at hj
  rw [hsplit (fun i => w i * Real.negMulLog (p i))]
  linarith

/-- Pointwise strict positivity of convolution entropy gain on `K_{p, d}(ε)` for prime `p`. -/
private lemma lemma_1_2_pointwise_pos {p d : ℕ} [NeZero p] (hp : Nat.Prime p) (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (α β : ProbDist (ZMod (p ^ d)))
    (hα : shannonH α ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ))
    (hβ : ε * Real.log (p : ℝ) ≤ shannonH (projDist p hd β)) :
    0 < shannonH (convDist α β) - shannonH α := by
  have hge := shannonH_le_convDist α β
  by_contra hnot
  have heq : shannonH (convDist α β) = shannonH α := by linarith
  -- Equality forces `α (g - h₁) = α (g - h₂)` for all `g` and all `h₁, h₂ ∈ supp(β)`
  have hinv : ∀ g h₁ h₂ : ZMod (p ^ d), 0 < β h₁ → 0 < β h₂ → α (g - h₁) = α (g - h₂) := by
    intro g h₁ h₂ hh₁ hh₂
    by_contra hne
    have hstrict_g : ∑ h : ZMod (p ^ d), β h * Real.negMulLog (α (g - h)) <
        Real.negMulLog (convDist α β g) := by
      have hconv : (∑ h : ZMod (p ^ d), β h * α (g - h)) = convDist α β g := by
        rw [convDist_apply]; refine Finset.sum_congr rfl fun h _ => mul_comm _ _
      rw [← hconv]
      exact strict_jensen_negMulLog Finset.univ β.pmf (fun h => α (g - h))
        (fun h _ => β.nonneg h) β.sum_eq_one (fun h _ => α.nonneg _)
        (Finset.mem_univ h₁) (Finset.mem_univ h₂) hh₁ hh₂ hne
    have hle_all : ∀ g' : ZMod (p ^ d),
        ∑ h : ZMod (p ^ d), β h * Real.negMulLog (α (g' - h)) ≤ Real.negMulLog (convDist α β g') := by
      intro g'
      have hj := Real.concaveOn_negMulLog.le_map_sum
        (t := Finset.univ) (w := β.pmf) (p := fun h => α (g' - h))
        (fun h _ => β.nonneg h) β.sum_eq_one (fun h _ => α.nonneg _)
      simp only [smul_eq_mul] at hj
      have hconv : (∑ h : ZMod (p ^ d), β h * α (g' - h)) = convDist α β g' := by
        rw [convDist_apply]; refine Finset.sum_congr rfl fun h _ => mul_comm _ _
      rwa [hconv] at hj
    have hlt_sum : ∑ g' : ZMod (p ^ d), ∑ h : ZMod (p ^ d), β h * Real.negMulLog (α (g' - h)) <
        shannonH (convDist α β) :=
      Finset.sum_lt_sum (fun g' _ => hle_all g') ⟨g, Finset.mem_univ g, hstrict_g⟩
    have hlhs_eq : (∑ g' : ZMod (p ^ d), ∑ h : ZMod (p ^ d), β h * Real.negMulLog (α (g' - h))) =
        shannonH α := by
      rw [Finset.sum_comm]
      have hshift : ∀ h : ZMod (p ^ d),
          (∑ g' : ZMod (p ^ d), β h * Real.negMulLog (α (g' - h))) = β h * shannonH α := by
        intro h
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ => rfl
      simp_rw [hshift, ← Finset.sum_mul, β.sum_eq_one, one_mul]
    linarith
  -- Since `H(proj_1 β) ≥ ε * log p > 0`, `proj_1 β` is not a point mass
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hHβ_pos : 0 < shannonH (projDist p hd β) := lt_of_lt_of_le (mul_pos hε0 hlogp_pos) hβ
  have hex_two : ∃ h₁ h₂ : ZMod (p ^ d), 0 < β h₁ ∧ 0 < β h₂ ∧
      projHom p hd h₁ ≠ projHom p hd h₂ := by
    by_contra hno
    push Not at hno
    have hex1 : ∃ h₁ : ZMod (p ^ d), 0 < β h₁ := by
      by_contra h0
      push Not at h0
      have hall0 : ∀ h : ZMod (p ^ d), β h = 0 := fun h => le_antisymm (h0 h) (β.nonneg h)
      have hsum0 : ∑ h : ZMod (p ^ d), β h = 0 := Finset.sum_eq_zero fun h _ => hall0 h
      linarith [β.sum_eq_one]
    obtain ⟨h₁, hh₁⟩ := hex1
    have hpt : projDist p hd β = pointDist (projHom p hd h₁) := by
      ext c
      rw [projDist, mapDist_apply]
      by_cases hc : c = projHom p hd h₁
      · subst hc
        simp only [pointDist, ↓reduceIte]
        rw [← β.sum_eq_one]
        refine Finset.sum_congr rfl fun h _ => ?_
        by_cases hbh : β h = 0
        · simp [hbh]
        · have hh_pos : 0 < β h := lt_of_le_of_ne (β.nonneg h) (Ne.symm hbh)
          have heq_c : projHom p hd h = projHom p hd h₁ := (hno h₁ h hh₁ hh_pos).symm
          simp [heq_c]
      · simp only [pointDist, hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun h _ => ?_
        by_cases hbh : β h = 0
        · simp [hbh]
        · have hh_pos : 0 < β h := lt_of_le_of_ne (β.nonneg h) (Ne.symm hbh)
          have heq_c : projHom p hd h = projHom p hd h₁ := (hno h₁ h hh₁ hh_pos).symm
          have hne_c : projHom p hd h ≠ c := fun h' => hc (h'.symm.trans heq_c)
          simp [hne_c]
    rw [hpt, shannonH_pointDist] at hHβ_pos
    exact lt_irrefl 0 hHβ_pos
  obtain ⟨h₁, h₂, hh₁, hh₂, hproj_ne⟩ := hex_two
  -- `u := h₁ - h₂` is a unit in `ZMod (p ^ d)` since `p` is prime and `u ≢ 0 (mod p)`
  set u : ZMod (p ^ d) := h₁ - h₂
  have hu_modp : projHom p hd u ≠ 0 := by
    intro h0
    dsimp only [u] at h0
    rw [map_sub, sub_eq_zero] at h0
    exact hproj_ne h0
  have hu_ndvd : ¬ p ∣ u.val := by
    intro hdvd
    apply hu_modp
    have hcast : projHom p hd u = (u.val : ZMod (p ^ 1)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val u]
      exact map_natCast (projHom p hd) u.val
    rw [hcast, ZMod.natCast_eq_zero_iff, pow_one]
    exact hdvd
  have hu_cop : Nat.Coprime u.val (p ^ d) :=
    ((hp.coprime_iff_not_dvd.mpr hu_ndvd).symm).pow_right d
  have hu_unit : IsUnit u := by
    rw [← ZMod.natCast_zmod_val u]
    exact (ZMod.isUnit_iff_coprime u.val (p ^ d)).mpr hu_cop
  -- `α` is `u`-translation invariant
  have hstep : ∀ x : ZMod (p ^ d), α (x + u) = α x := by
    intro x
    have h1 := hinv (x + h₁) h₂ h₁ hh₂ hh₁
    have heq1 : (x + h₁) - h₂ = x + u := by dsimp only [u]; abel
    have heq2 : (x + h₁) - h₁ = x := by abel
    rwa [heq1, heq2] at h1
  have hnat : ∀ n : ℕ, α ((n : ZMod (p ^ d)) * u) = α 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hstep, ih]
  obtain ⟨u_unit, hu_eq⟩ := hu_unit
  have hconst : ∀ y : ZMod (p ^ d), α y = α 0 := by
    intro y
    set v : ZMod (p ^ d) := ((u_unit⁻¹ : (ZMod (p ^ d))ˣ) : ZMod (p ^ d)) * y
    have hvy : (v.val : ZMod (p ^ d)) * u = y := by
      rw [ZMod.natCast_zmod_val, ← hu_eq]
      dsimp only [v]
      rw [mul_comm _ y, mul_assoc, Units.inv_mul, mul_one]
    rw [← hvy]
    exact hnat v.val
  have hα_unif : α = unifDist := by
    ext y
    have hsum : (Fintype.card (ZMod (p ^ d)) : ℝ) * α 0 = 1 := by
      have h1 : ∑ x : ZMod (p ^ d), α x = (Fintype.card (ZMod (p ^ d)) : ℝ) * α 0 := by
        simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [α.sum_eq_one]
    have hcard : (Fintype.card (ZMod (p ^ d)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hconst y]
    change α 0 = (Fintype.card (ZMod (p ^ d)) : ℝ)⁻¹
    exact eq_inv_of_mul_eq_one_right (by linarith)
  rw [hα_unif, shannonH_unifDist, ZMod.card, Nat.cast_pow, Real.log_pow] at hα
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ε * ((d : ℝ) * Real.log (p : ℝ)) := mul_pos hε0 (mul_pos hd_pos hlogp_pos)
  have hlin : (1 - ε) * (d : ℝ) * Real.log (p : ℝ) = (d : ℝ) * Real.log (p : ℝ) - ε * ((d : ℝ) * Real.log (p : ℝ)) := by ring
  linarith

/-- **Lemma 1.2 (`lemma_1_2_uniform_convolution_entropy_growth`):**
For every prime `p ≥ 3`, every `d ≥ 1`, and every `ε ∈ (0, 1)`, there exists `κ > 0` such that
for ALL `α, β : ProbDist (ZMod (p ^ d))` with `shannonH α ≤ (1 - ε) * d * Real.log p` and
`shannonH (projDist p hd β) ≥ ε * Real.log p`, we have `κ ≤ shannonH (convDist α β) - shannonH α`. -/
theorem lemma_1_2_uniform_convolution_entropy_growth
    {p d : ℕ} [NeZero p] (hp : Nat.Prime p) (_hp3 : 3 ≤ p) (hd : 1 ≤ d)
    {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ α β : ProbDist (ZMod (p ^ d)),
        shannonH α ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ) →
        ε * Real.log (p : ℝ) ≤ shannonH (projDist p hd β) →
        κ ≤ shannonH (convDist α β) - shannonH α := by
  let rawH : (ZMod (p ^ d) → ℝ) → ℝ := fun f => ∑ x : ZMod (p ^ d), Real.negMulLog (f x)
  let rawProj : (ZMod (p ^ d) → ℝ) → (ZMod (p ^ 1) → ℝ) :=
    fun f y => ∑ x : ZMod (p ^ d), if projHom p hd x = y then f x else 0
  let rawH1 : (ZMod (p ^ d) → ℝ) → ℝ := fun f => ∑ y : ZMod (p ^ 1), Real.negMulLog (rawProj f y)
  let rawConv : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) → (ZMod (p ^ d) → ℝ) :=
    fun fg g => ∑ h : ZMod (p ^ d), fg.1 (g - h) * fg.2 h
  let Δ : Set (ZMod (p ^ d) → ℝ) := {f | (∀ x, 0 ≤ f x) ∧ ∑ x : ZMod (p ^ d), f x = 1}
  let K : Set ((ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ)) :=
    {fg | fg.1 ∈ Δ ∧ fg.2 ∈ Δ ∧
          rawH fg.1 ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ) ∧
          ε * Real.log (p : ℝ) ≤ rawH1 fg.2}
  let Φ : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) → ℝ := fun fg => rawH (rawConv fg) - rawH fg.1
  have hsum_cont : ∀ {ι X : Type} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x => ∑ i ∈ s, f i x) := by
    intro ι X _ s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : X => (0 : ℝ))
    | insert a s ha ih =>
      have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hcont_rawH : Continuous rawH :=
    hsum_cont Finset.univ (fun x (f : ZMod (p ^ d) → ℝ) => Real.negMulLog (f x)) fun x _ =>
      Real.continuous_negMulLog.comp (continuous_apply x)
  have hcont_rawProj : ∀ y : ZMod (p ^ 1), Continuous (fun f : ZMod (p ^ d) → ℝ => rawProj f y) := fun y =>
    hsum_cont Finset.univ (fun x (f : ZMod (p ^ d) → ℝ) => if projHom p hd x = y then f x else 0) fun x _ => by
      by_cases h : projHom p hd x = y
      · simp only [h, ↓reduceIte]; exact continuous_apply x
      · simp only [h, ↓reduceIte]; exact continuous_const
  have hcont_rawH1 : Continuous rawH1 :=
    hsum_cont Finset.univ (fun y (f : ZMod (p ^ d) → ℝ) => Real.negMulLog (rawProj f y)) fun y _ =>
      Real.continuous_negMulLog.comp (hcont_rawProj y)
  have hcont_rawConv : Continuous rawConv :=
    continuous_pi fun g => hsum_cont Finset.univ
      (fun h (fg : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ)) => fg.1 (g - h) * fg.2 h) fun h _ =>
      ((continuous_apply (g - h)).comp continuous_fst).mul ((continuous_apply h).comp continuous_snd)
  have hcont_Φ : Continuous Φ := (hcont_rawH.comp hcont_rawConv).sub (hcont_rawH.comp continuous_fst)
  have hΔ_compact : IsCompact Δ := by
    let cube : Set (ZMod (p ^ d) → ℝ) := Set.univ.pi fun _ : ZMod (p ^ d) => Set.Icc (0 : ℝ) 1
    have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Δ ⊆ cube := by
      intro f ⟨h0, h1⟩ x _
      refine ⟨h0 x, ?_⟩
      rw [← h1]
      exact Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {f : ZMod (p ^ d) → ℝ | ∀ x : ZMod (p ^ d), 0 ≤ f x} := by
        have : {f : ZMod (p ^ d) → ℝ | ∀ x : ZMod (p ^ d), 0 ≤ f x} =
            ⋂ x : ZMod (p ^ d), {f : ZMod (p ^ d) → ℝ | 0 ≤ f x} := by
          ext f; simp
        rw [this]
        exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
      have h2 : IsClosed {f : ZMod (p ^ d) → ℝ | ∑ x : ZMod (p ^ d), f x = 1} :=
        isClosed_eq (hsum_cont Finset.univ (fun x (f : ZMod (p ^ d) → ℝ) => f x) fun x _ => continuous_apply x) continuous_const
      exact h1.inter h2
    exact hcube.of_isClosed_subset hclosed hsub
  have hK_compact : IsCompact K := by
    have hprod : IsCompact (Δ ×ˢ Δ) := hΔ_compact.prod hΔ_compact
    have hclosed : IsClosed K := by
      have h1 : IsClosed (Δ ×ˢ Δ) := hprod.isClosed
      have h2 : IsClosed {fg : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) |
          rawH fg.1 ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ)} :=
        isClosed_le (hcont_rawH.comp continuous_fst) continuous_const
      have h3 : IsClosed {fg : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) |
          ε * Real.log (p : ℝ) ≤ rawH1 fg.2} :=
        isClosed_le continuous_const (hcont_rawH1.comp continuous_snd)
      have hK_eq : K = (Δ ×ˢ Δ) ∩
          ({fg : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) |
              rawH fg.1 ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ)} ∩
           {fg : (ZMod (p ^ d) → ℝ) × (ZMod (p ^ d) → ℝ) |
              ε * Real.log (p : ℝ) ≤ rawH1 fg.2}) := by
        ext ⟨f, g⟩
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [hK_eq]
      exact h1.inter (h2.inter h3)
    exact hprod.of_isClosed_subset hclosed (fun fg hfg => ⟨hfg.1, hfg.2.1⟩)
  have hrawH : ∀ σ : ProbDist (ZMod (p ^ d)), rawH σ.pmf = shannonH σ := fun _ => rfl
  have hrawH1 : ∀ σ : ProbDist (ZMod (p ^ d)), rawH1 σ.pmf = shannonH (projDist p hd σ) := fun _ => rfl
  have hΦ : ∀ α β : ProbDist (ZMod (p ^ d)), Φ (α.pmf, β.pmf) = shannonH (convDist α β) - shannonH α :=
    fun _ _ => rfl
  by_cases hne : K.Nonempty
  · obtain ⟨fg₀, hfg₀_mem, hfg₀_min⟩ := hK_compact.exists_isMinOn hne hcont_Φ.continuousOn
    let α₀ : ProbDist (ZMod (p ^ d)) := ⟨fg₀.1, hfg₀_mem.1.1, hfg₀_mem.1.2⟩
    let β₀ : ProbDist (ZMod (p ^ d)) := ⟨fg₀.2, hfg₀_mem.2.1.1, hfg₀_mem.2.1.2⟩
    have hα₀ : shannonH α₀ ≤ (1 - ε) * (d : ℝ) * Real.log (p : ℝ) := hrawH α₀ ▸ hfg₀_mem.2.2.1
    have hβ₀ : ε * Real.log (p : ℝ) ≤ shannonH (projDist p hd β₀) := hrawH1 β₀ ▸ hfg₀_mem.2.2.2
    have hpos : 0 < Φ fg₀ := by
      have h1 := lemma_1_2_pointwise_pos hp hd hε0 α₀ β₀ hα₀ hβ₀
      rwa [← hΦ α₀ β₀] at h1
    refine ⟨Φ fg₀, hpos, fun α β hα hβ => ?_⟩
    rw [← hΦ α β]
    exact hfg₀_min ⟨⟨α.nonneg, α.sum_eq_one⟩, ⟨β.nonneg, β.sum_eq_one⟩,
      (hrawH α).symm ▸ hα, (hrawH1 β).symm ▸ hβ⟩
  · refine ⟨1, one_pos, fun α β hα hβ => ?_⟩
    exfalso
    exact hne ⟨(α.pmf, β.pmf), ⟨α.nonneg, α.sum_eq_one⟩, ⟨β.nonneg, β.sum_eq_one⟩,
      (hrawH α).symm ▸ hα, (hrawH1 β).symm ▸ hβ⟩

/-! ## Section 4A: Exact Level-`m` `q`-Adic Syracuse Distribution `syrDist`, MGF, Tail Bound, & `ΔH` Monotonicity -/

/-- Explicit modular inverse of `2` modulo any odd `N`: `((N + 1) / 2 : ZMod N)`. -/
def invTwo (N : ℕ) : ZMod N := (((N + 1) / 2 : ℕ) : ZMod N)

lemma two_mul_invTwo {N : ℕ} (hN : Odd N) : (2 : ZMod N) * invTwo N = 1 := by
  have h : 2 * ((N + 1) / 2) = N + 1 := by obtain ⟨k, rfl⟩ := hN; omega
  have hcast := congrArg (fun n : ℕ => (n : ZMod N)) h
  push_cast at hcast
  simpa [invTwo, ZMod.natCast_self] using hcast

lemma invTwo_mul_two {N : ℕ} (hN : Odd N) : invTwo N * (2 : ZMod N) = 1 := by
  rw [mul_comm]; exact two_mul_invTwo hN

lemma pow_two_mul_pow_invTwo {N : ℕ} (hN : Odd N) (k : ℕ) :
    (2 : ZMod N) ^ k * (invTwo N) ^ k = 1 := by
  rw [← mul_pow, two_mul_invTwo hN, one_pow]

lemma pow_invTwo_mul_pow_two {N : ℕ} (hN : Odd N) (k : ℕ) :
    (invTwo N) ^ k * (2 : ZMod N) ^ k = 1 := by
  rw [mul_comm]; exact pow_two_mul_pow_invTwo hN k

lemma isUnit_invTwo {N : ℕ} (hN : Odd N) : IsUnit (invTwo N) :=
  ⟨⟨invTwo N, 2, invTwo_mul_two hN, two_mul_invTwo hN⟩, rfl⟩

lemma isUnit_pow_invTwo {N : ℕ} (hN : Odd N) (k : ℕ) : IsUnit ((invTwo N) ^ k) :=
  (isUnit_invTwo hN).pow k

lemma castHom_invTwo {M N : ℕ} (hdvd : M ∣ N) (hM : Odd M) (hN : Odd N) :
    ZMod.castHom hdvd (ZMod M) (invTwo N) = invTwo M := by
  have h1 := congrArg (ZMod.castHom hdvd (ZMod M)) (two_mul_invTwo hN)
  simp only [map_mul, map_ofNat, map_one] at h1
  have h2 := congrArg (fun z => invTwo M * z) h1
  rwa [← mul_assoc, invTwo_mul_two hM, one_mul, mul_one] at h2

/-- Exact `ZMod N` residue `N(q, u) * 2^{-S(u)} mod N` of `wordEndpoint q u`. -/
def wordResidue (q N : ℕ) {m : ℕ} (u : Fin m → ℕ+) : ZMod N :=
  (wordNum q u : ZMod N) * (invTwo N) ^ (wordTotalSum u)

lemma wordResidue_eq_iff {q N m : ℕ} (hN : Odd N) (u : Fin m → ℕ+) (x : ZMod N) :
    wordResidue q N u = x ↔ (wordNum q u : ZMod N) = (2 : ZMod N) ^ (wordTotalSum u) * x := by
  constructor
  · intro h
    rw [← h, wordResidue]
    calc (wordNum q u : ZMod N)
        = (wordNum q u : ZMod N) * ((2 : ZMod N) ^ wordTotalSum u * (invTwo N) ^ wordTotalSum u) := by
            rw [pow_two_mul_pow_invTwo hN, mul_one]
      _ = (2 : ZMod N) ^ wordTotalSum u * ((wordNum q u : ZMod N) * (invTwo N) ^ wordTotalSum u) := by ring
  · intro h
    unfold wordResidue
    rw [h]
    calc (2 : ZMod N) ^ wordTotalSum u * x * (invTwo N) ^ wordTotalSum u
        = ((2 : ZMod N) ^ wordTotalSum u * (invTwo N) ^ wordTotalSum u) * x := by ring
      _ = x := by rw [pow_two_mul_pow_invTwo hN, one_mul]

lemma castHom_wordResidue {q M N m : ℕ} (hdvd : M ∣ N) (hM : Odd M) (hN : Odd N) (u : Fin m → ℕ+) :
    ZMod.castHom hdvd (ZMod M) (wordResidue q N u) = wordResidue q M u := by
  unfold wordResidue
  rw [map_mul, map_natCast, map_pow, castHom_invTwo hdvd hM hN]

lemma wordResidue_eq_iff_dvd_wordDiffInt {q N m : ℕ} (hN : Odd N) (u v : Fin m → ℕ+) :
    wordResidue q N u = wordResidue q N v ↔ (N : ℤ) ∣ wordDiffInt q u v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold wordDiffInt
  set Smax := max (wordTotalSum u) (wordTotalSum v)
  have hu_le : wordTotalSum u ≤ Smax := le_max_left _ _
  have hv_le : wordTotalSum v ≤ Smax := le_max_right _ _
  push_cast
  rw [sub_eq_zero]
  constructor
  · intro h
    have hmul : (2 : ZMod N) ^ Smax * wordResidue q N u = (2 : ZMod N) ^ Smax * wordResidue q N v := by
      rw [h]
    have hrew : ∀ (w : Fin m → ℕ+), wordTotalSum w ≤ Smax →
        (2 : ZMod N) ^ Smax * wordResidue q N w =
          (2 : ZMod N) ^ (Smax - wordTotalSum w) * (wordNum q w : ZMod N) := by
      intro w hw
      unfold wordResidue
      have hpow : (2 : ZMod N) ^ Smax = (2 : ZMod N) ^ (Smax - wordTotalSum w) * (2 : ZMod N) ^ wordTotalSum w := by
        rw [← pow_add, Nat.sub_add_cancel hw]
      rw [hpow]
      calc (2 : ZMod N) ^ (Smax - wordTotalSum w) * (2 : ZMod N) ^ wordTotalSum w *
            ((wordNum q w : ZMod N) * (invTwo N) ^ wordTotalSum w)
          = (2 : ZMod N) ^ (Smax - wordTotalSum w) * (wordNum q w : ZMod N) *
            ((2 : ZMod N) ^ wordTotalSum w * (invTwo N) ^ wordTotalSum w) := by ring
        _ = (2 : ZMod N) ^ (Smax - wordTotalSum w) * (wordNum q w : ZMod N) := by
            rw [pow_two_mul_pow_invTwo hN, mul_one]
    rw [hrew u hu_le, hrew v hv_le] at hmul
    exact hmul
  · intro h
    have hmul := congrArg (fun z : ZMod N => (invTwo N) ^ Smax * z) h
    have hrew : ∀ (w : Fin m → ℕ+), wordTotalSum w ≤ Smax →
        (invTwo N) ^ Smax * ((2 : ZMod N) ^ (Smax - wordTotalSum w) * (wordNum q w : ZMod N)) =
          wordResidue q N w := by
      intro w hw
      unfold wordResidue
      have hpow : (invTwo N) ^ Smax = (invTwo N) ^ (Smax - wordTotalSum w) * (invTwo N) ^ wordTotalSum w := by
        rw [← pow_add, Nat.sub_add_cancel hw]
      rw [hpow]
      calc (invTwo N) ^ (Smax - wordTotalSum w) * (invTwo N) ^ wordTotalSum w *
            ((2 : ZMod N) ^ (Smax - wordTotalSum w) * (wordNum q w : ZMod N))
          = ((invTwo N) ^ (Smax - wordTotalSum w) * (2 : ZMod N) ^ (Smax - wordTotalSum w)) *
            ((wordNum q w : ZMod N) * (invTwo N) ^ wordTotalSum w) := by ring
        _ = (wordNum q w : ZMod N) * (invTwo N) ^ wordTotalSum w := by
            rw [pow_invTwo_mul_pow_two hN, one_mul]
    rw [hrew u hu_le, hrew v hv_le] at hmul
    exact hmul

lemma wordTotalSum_append {a b : ℕ} (u : Fin a → ℕ+) (v : Fin b → ℕ+) :
    wordTotalSum (Fin.append u v) = wordTotalSum u + wordTotalSum v := by
  unfold wordTotalSum
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma wordPrefixSum_append_left {a b : ℕ} (u : Fin a → ℕ+) (v : Fin b → ℕ+) (i : Fin a) :
    wordPrefixSum (Fin.append u v) (i.1 + 1) = wordPrefixSum u (i.1 + 1) := by
  unfold wordPrefixSum
  rw [Fin.sum_univ_add]
  have hright : ∑ j : Fin b, (if (Fin.natAdd a j).1 < i.1 + 1 then ((Fin.append u v (Fin.natAdd a j) : ℕ+) : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : ¬ (Fin.natAdd a j).1 < i.1 + 1 := by simp only [Fin.val_natAdd]; omega
    exact ite_eq_right hnot
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_left]

lemma wordPrefixSum_append_right {a b : ℕ} (u : Fin a → ℕ+) (v : Fin b → ℕ+) (j : Fin b) :
    wordPrefixSum (Fin.append u v) (a + j.1 + 1) = wordTotalSum u + wordPrefixSum v (j.1 + 1) := by
  unfold wordPrefixSum wordTotalSum
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (Fin.castAdd b i).1 < a + j.1 + 1 := by simp only [Fin.val_castAdd]; omega
    rw [ite_eq_left hlt, Fin.append_left]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have happ : Fin.append u v (Fin.natAdd a k) = v k := Fin.append_right u v k
    rw [happ]
    simp only [Fin.val_natAdd]
    have hiff : a + k.1 < a + j.1 + 1 ↔ k.1 < j.1 + 1 := by omega
    by_cases h : k.1 < j.1 + 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

lemma wordNum_append (q : ℕ) {a b : ℕ} (u : Fin a → ℕ+) (v : Fin b → ℕ+) :
    wordNum q (Fin.append u v) = 2 ^ wordTotalSum v * wordNum q u + q ^ a * wordNum q v := by
  unfold wordNum
  rw [Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_castAdd, wordTotalSum_append, wordPrefixSum_append_left]
    have hle : wordPrefixSum u (i.1 + 1) ≤ wordTotalSum u := wordPrefixSum_le_total u (i.1 + 1)
    have hsub : wordTotalSum u + wordTotalSum v - wordPrefixSum u (i.1 + 1) =
        (wordTotalSum u - wordPrefixSum u (i.1 + 1)) + wordTotalSum v := by omega
    rw [hsub, pow_add]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_natAdd, wordTotalSum_append, wordPrefixSum_append_right]
    have hsub : wordTotalSum u + wordTotalSum v - (wordTotalSum u + wordPrefixSum v (j.1 + 1)) =
        wordTotalSum v - wordPrefixSum v (j.1 + 1) := by omega
    rw [hsub, pow_add]; ring

lemma wordResidue_append {q N a b : ℕ} (hN : Odd N) (u : Fin a → ℕ+) (v : Fin b → ℕ+) :
    wordResidue q N (Fin.append u v) =
      wordResidue q N u + (q : ZMod N) ^ a * (invTwo N) ^ wordTotalSum u * wordResidue q N v := by
  unfold wordResidue
  rw [wordNum_append, wordTotalSum_append]
  push_cast
  rw [pow_add]
  calc ((2 : ZMod N) ^ wordTotalSum v * (wordNum q u : ZMod N) + (q : ZMod N) ^ a * (wordNum q v : ZMod N)) *
        ((invTwo N) ^ wordTotalSum u * (invTwo N) ^ wordTotalSum v)
      = ((2 : ZMod N) ^ wordTotalSum v * (invTwo N) ^ wordTotalSum v) *
          ((wordNum q u : ZMod N) * (invTwo N) ^ wordTotalSum u) +
        (q : ZMod N) ^ a * (invTwo N) ^ wordTotalSum u *
          ((wordNum q v : ZMod N) * (invTwo N) ^ wordTotalSum v) := by ring
    _ = (wordNum q u : ZMod N) * (invTwo N) ^ wordTotalSum u +
        (q : ZMod N) ^ a * (invTwo N) ^ wordTotalSum u *
          ((wordNum q v : ZMod N) * (invTwo N) ^ wordTotalSum v) := by
        rw [pow_two_mul_pow_invTwo hN, one_mul]

lemma tail_cons_pnat {m : ℕ} (b : ℕ+) (u : Fin m → ℕ+) :
    Fin.tail (Fin.cons b u : Fin (m + 1) → ℕ+) = u := by
  ext i; rfl

lemma wordResidue_cons {q N m : ℕ} (hN : Odd N) (b : ℕ+) (u : Fin m → ℕ+) :
    wordResidue q N (Fin.cons b u) =
      (invTwo N) ^ (b : ℕ) * (1 + (q : ZMod N) * wordResidue q N u) := by
  unfold wordResidue
  have htail : Fin.tail (Fin.cons b u : Fin (m + 1) → ℕ+) = u := tail_cons_pnat b u
  have hS : wordTotalSum (Fin.cons b u) = (b : ℕ) + wordTotalSum u := by
    rw [wordTotalSum_cons, Fin.cons_zero, htail]
  have hnum : wordNum q (Fin.cons b u) = 2 ^ wordTotalSum u + q * wordNum q u := by
    rw [wordNum_cons, htail]
  rw [hnum, hS]
  push_cast
  rw [pow_add]
  calc ((2 : ZMod N) ^ wordTotalSum u + (q : ZMod N) * (wordNum q u : ZMod N)) *
        ((invTwo N) ^ (b : ℕ) * (invTwo N) ^ wordTotalSum u)
      = (invTwo N) ^ (b : ℕ) *
        (((2 : ZMod N) ^ wordTotalSum u * (invTwo N) ^ wordTotalSum u) +
         (q : ZMod N) * ((wordNum q u : ZMod N) * (invTwo N) ^ wordTotalSum u)) := by ring
    _ = (invTwo N) ^ (b : ℕ) * (1 + (q : ZMod N) * ((wordNum q u : ZMod N) * (invTwo N) ^ wordTotalSum u)) := by
        rw [pow_two_mul_pow_invTwo hN]

lemma wordTotalSum_cast {m n : ℕ} (h : m = n) (u : Fin m → ℕ+) :
    wordTotalSum (u ∘ Fin.cast h.symm) = wordTotalSum u := by
  subst h; rfl

lemma wordNum_cast (q : ℕ) {m n : ℕ} (h : m = n) (u : Fin m → ℕ+) :
    wordNum q (u ∘ Fin.cast h.symm) = wordNum q u := by
  subst h; rfl

lemma wordResidue_cast (q N : ℕ) {m n : ℕ} (h : m = n) (u : Fin m → ℕ+) :
    wordResidue q N (u ∘ Fin.cast h.symm) = wordResidue q N u := by
  subst h; rfl

lemma wordResidue_append_proj {q a b : ℕ} (hq : Odd q) (u : Fin a → ℕ+) (v : Fin b → ℕ+) :
    projHom q (Nat.le_add_right a b) (wordResidue q (q ^ (a + b)) (Fin.append u v)) =
      wordResidue q (q ^ a) u := by
  have hqa : Odd (q ^ a) := hq.pow
  have hqab : Odd (q ^ (a + b)) := hq.pow
  rw [projHom, castHom_wordResidue (Nat.pow_dvd_pow q (Nat.le_add_right a b)) hqa hqab,
      wordResidue_append hqa]
  have hq0 : (q : ZMod (q ^ a)) ^ a = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hq0, zero_mul, zero_mul, add_zero]

/-- Product Geometric(1/2) weight `2^{-S_m(u)}` on positive words `u : Fin m → ℕ+`. -/
noncomputable def pnatWordWeight {m : ℕ} (u : Fin m → ℕ+) : ℝ :=
  (2 : ℝ)⁻¹ ^ (wordTotalSum u)

/-- Single-letter Geometric(1/2) weight `2^{-b}` on `b : ℕ+`. -/
noncomputable def pnatGeomWeight (b : ℕ+) : ℝ :=
  (2 : ℝ)⁻¹ ^ (b : ℕ)

lemma pnatGeomWeight_nonneg (b : ℕ+) : 0 ≤ pnatGeomWeight b := by unfold pnatGeomWeight; positivity

lemma pnatWordWeight_nonneg {m : ℕ} (u : Fin m → ℕ+) : 0 ≤ pnatWordWeight u := by
  unfold pnatWordWeight; positivity

/-- Equivalence `ℕ ≃ ℕ+` (`n ↦ n + 1`). -/
def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun b := (b : ℕ) - 1
  left_inv n := by simp
  right_inv b := by apply PNat.eq; exact Nat.sub_add_cancel b.pos

lemma natEquivPNat_val (n : ℕ) : ((natEquivPNat n : ℕ+) : ℕ) = n + 1 := rfl

/-- Non-dependent `Fin.cons` equivalence `ℕ+ × (Fin m → ℕ+) ≃ (Fin (m + 1) → ℕ+)`. -/
def wordConsEquiv (m : ℕ) : ℕ+ × (Fin m → ℕ+) ≃ (Fin (m + 1) → ℕ+) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := Prod.ext (by simp) (by ext i; simp [Fin.tail])
  right_inv w := by
    ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i

lemma summable_pnatGeomWeight_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun b : ℕ+ => pnatGeomWeight b * t ^ (b : ℕ)) := by
  rw [← natEquivPNat.summable_iff]
  have hrew : ((fun b : ℕ+ => pnatGeomWeight b * t ^ (b : ℕ)) ∘ natEquivPNat) =
      fun n : ℕ => (t / 2) * (t / 2) ^ n := by
    ext n
    simp only [Function.comp_apply, pnatGeomWeight, natEquivPNat_val, pow_succ']
    ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _

lemma tsum_pnatGeomWeight_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    ∑' b : ℕ+, pnatGeomWeight b * t ^ (b : ℕ) = t / (2 - t) := by
  rw [← natEquivPNat.tsum_eq]
  have hrew : (fun n : ℕ => pnatGeomWeight (natEquivPNat n) * t ^ ((natEquivPNat n : ℕ))) =
      fun n : ℕ => (t / 2) * (t / 2) ^ n := by
    ext n
    simp only [pnatGeomWeight, natEquivPNat_val, pow_succ']
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  have hne : (2 : ℝ) - t ≠ 0 := by linarith
  field_simp

lemma summable_pnatGeomWeight : Summable pnatGeomWeight := by
  simpa using summable_pnatGeomWeight_mul_pow (t := 1) (by norm_num) (by norm_num)

lemma tsum_pnatGeomWeight : ∑' b : ℕ+, pnatGeomWeight b = 1 := by
  have h := tsum_pnatGeomWeight_mul_pow (t := 1) (by norm_num) (by norm_num)
  norm_num at h; exact h

private theorem summable_prod_mul {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

lemma summable_pnatWordWeight_mul_pow {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    Summable (fun u : Fin m → ℕ+ => pnatWordWeight u * t ^ wordTotalSum u) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    rw [← (wordConsEquiv m).summable_iff]
    have hfun : ((fun u => pnatWordWeight u * t ^ wordTotalSum u) ∘ ⇑(wordConsEquiv m)) =
        fun p : ℕ+ × (Fin m → ℕ+) =>
          (pnatGeomWeight p.1 * t ^ (p.1 : ℕ)) * (pnatWordWeight p.2 * t ^ wordTotalSum p.2) := by
      ext ⟨b, u⟩
      show pnatWordWeight (Fin.cons b u) * t ^ wordTotalSum (Fin.cons b u) = _
      have hS : wordTotalSum (Fin.cons b u) = (b : ℕ) + wordTotalSum u := by
        rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]
      simp only [pnatWordWeight, pnatGeomWeight, hS, pow_add]; ring
    rw [hfun]
    exact summable_prod_mul
      (fun b => pnatGeomWeight b * t ^ (b : ℕ))
      (fun u => pnatWordWeight u * t ^ wordTotalSum u)
      (summable_pnatGeomWeight_mul_pow ht0 ht2) ih
      (fun b => mul_nonneg (pnatGeomWeight_nonneg b) (pow_nonneg ht0 _))
      (fun u => mul_nonneg (pnatWordWeight_nonneg u) (pow_nonneg ht0 _))

/-- Exact MGF for `wordTotalSum` under `Geom(1/2)^m`: `E[t^{S_m(u)}] = (t / (2 - t))^m`. -/
theorem pnatWordWeight_mgf {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    ∑' u : Fin m → ℕ+, pnatWordWeight u * t ^ wordTotalSum u = (t / (2 - t)) ^ m := by
  induction m with
  | zero =>
    rw [tsum_fintype]
    simp [pnatWordWeight, wordTotalSum]
  | succ m ih =>
    rw [← (wordConsEquiv m).tsum_eq]
    have hfun : (fun p : ℕ+ × (Fin m → ℕ+) =>
          pnatWordWeight (wordConsEquiv m p) * t ^ wordTotalSum (wordConsEquiv m p)) =
        fun p => (pnatGeomWeight p.1 * t ^ (p.1 : ℕ)) * (pnatWordWeight p.2 * t ^ wordTotalSum p.2) := by
      ext ⟨b, u⟩
      show pnatWordWeight (Fin.cons b u) * t ^ wordTotalSum (Fin.cons b u) = _
      have hS : wordTotalSum (Fin.cons b u) = (b : ℕ) + wordTotalSum u := by
        rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]
      simp only [pnatWordWeight, pnatGeomWeight, hS, pow_add]; ring
    have hprod : Summable (fun p : ℕ+ × (Fin m → ℕ+) =>
        (pnatGeomWeight p.1 * t ^ (p.1 : ℕ)) * (pnatWordWeight p.2 * t ^ wordTotalSum p.2)) :=
      summable_prod_mul
        (fun b => pnatGeomWeight b * t ^ (b : ℕ))
        (fun u => pnatWordWeight u * t ^ wordTotalSum u)
        (summable_pnatGeomWeight_mul_pow ht0 ht2)
        (summable_pnatWordWeight_mul_pow ht0 ht2)
        (fun b => mul_nonneg (pnatGeomWeight_nonneg b) (pow_nonneg ht0 _))
        (fun u => mul_nonneg (pnatWordWeight_nonneg u) (pow_nonneg ht0 _))
    rw [hfun, ← (summable_pnatGeomWeight_mul_pow ht0 ht2).tsum_mul_tsum
      (summable_pnatWordWeight_mul_pow ht0 ht2) hprod,
      tsum_pnatGeomWeight_mul_pow ht0 ht2, ih, pow_succ']

lemma summable_pnatWordWeight (m : ℕ) : Summable (pnatWordWeight (m := m)) := by
  simpa using summable_pnatWordWeight_mul_pow (m := m) (t := 1) (by norm_num) (by norm_num)

lemma tsum_pnatWordWeight (m : ℕ) : ∑' u : Fin m → ℕ+, pnatWordWeight u = 1 := by
  have h := pnatWordWeight_mgf (m := m) (t := 1) (by norm_num) (by norm_num)
  norm_num at h; exact h

lemma summable_pnatWordWeight_ite (m : ℕ) (P : (Fin m → ℕ+) → Prop) [DecidablePred P] :
    Summable (fun u : Fin m → ℕ+ => if P u then pnatWordWeight u else 0) :=
  Summable.of_nonneg_of_le
    (fun u => by split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl)
    (fun u => by split_ifs; exact le_rfl; exact pnatWordWeight_nonneg u)
    (summable_pnatWordWeight m)

/-- Elementary Bernoulli upper bound `n ≤ 20 * (21 / 20)^n` for all `n : ℕ`. -/
lemma nat_le_twenty_mul_pow (n : ℕ) : (n : ℝ) ≤ 20 * (21 / 20 : ℝ) ^ n := by
  have h := one_add_mul_le_pow (a := (1 / 20 : ℝ)) (by norm_num) n
  have h21 : (1 : ℝ) + 1 / 20 = 21 / 20 := by norm_num
  rw [h21] at h
  linarith

lemma summable_pnatGeomWeight_mul_val :
    Summable (fun b : ℕ+ => pnatGeomWeight b * (b : ℝ)) := by
  refine Summable.of_nonneg_of_le
    (fun b => mul_nonneg (pnatGeomWeight_nonneg b) (Nat.cast_nonneg _))
    (fun b => ?_)
    ((summable_pnatGeomWeight_mul_pow (t := 21 / 20) (by norm_num) (by norm_num)).mul_left 20)
  have h := nat_le_twenty_mul_pow (b : ℕ)
  have h0 := pnatGeomWeight_nonneg b
  nlinarith

lemma tsum_pnatGeomWeight_mul_val :
    ∑' b : ℕ+, pnatGeomWeight b * (b : ℝ) = 2 := by
  rw [← natEquivPNat.tsum_eq]
  have hs : Summable (fun n : ℕ => pnatGeomWeight (natEquivPNat n) * ((natEquivPNat n : ℕ) : ℝ)) :=
    natEquivPNat.summable_iff.mpr summable_pnatGeomWeight_mul_val
  have hterm : (fun n : ℕ => pnatGeomWeight (natEquivPNat n) * ((natEquivPNat n : ℕ) : ℝ)) =
      fun n : ℕ => ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    ext n
    simp only [pnatGeomWeight, natEquivPNat_val, Nat.cast_add, Nat.cast_one]
    ring
  rw [hterm] at hs ⊢
  set S := ∑' n : ℕ, ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1)
  have hsplit := hs.tsum_eq_zero_add
  have hshift : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1 + 1) =
      (2 : ℝ)⁻¹ * (S + ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have hgeom : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
      have h1 : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
        ext n; rw [pow_succ']
      rw [h1]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← hs.tsum_add hgeom, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    rw [pow_succ]
    ring
  have hgeom_val : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    have h1 : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) = fun n => (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n := by
      ext n; rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  have hS : S = (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ * (S + 1) := by
    have := hsplit
    rw [hshift, hgeom_val] at this
    simpa [S] using this
  linarith

lemma summable_pnatWordWeight_mul_sum (m : ℕ) :
    Summable (fun u : Fin m → ℕ+ => pnatWordWeight u * (wordTotalSum u : ℝ)) := by
  refine Summable.of_nonneg_of_le
    (fun u => mul_nonneg (pnatWordWeight_nonneg u) (Nat.cast_nonneg _))
    (fun u => ?_)
    ((summable_pnatWordWeight_mul_pow (m := m) (t := 21 / 20) (by norm_num) (by norm_num)).mul_left 20)
  have h := nat_le_twenty_mul_pow (wordTotalSum u)
  have h0 := pnatWordWeight_nonneg u
  calc pnatWordWeight u * (wordTotalSum u : ℝ)
      ≤ pnatWordWeight u * (20 * (21 / 20 : ℝ) ^ wordTotalSum u) := mul_le_mul_of_nonneg_left h h0
    _ = 20 * (pnatWordWeight u * (21 / 20 : ℝ) ^ wordTotalSum u) := by ring

lemma tsum_pnatWordWeight_mul_sum (m : ℕ) :
    ∑' u : Fin m → ℕ+, pnatWordWeight u * (wordTotalSum u : ℝ) = 2 * (m : ℝ) := by
  induction m with
  | zero =>
    rw [tsum_fintype]; simp [wordTotalSum]
  | succ m ih =>
    rw [← (wordConsEquiv m).tsum_eq]
    have hfun : (fun p : ℕ+ × (Fin m → ℕ+) =>
          pnatWordWeight (wordConsEquiv m p) * (wordTotalSum (wordConsEquiv m p) : ℝ)) =
        fun p => (pnatGeomWeight p.1 * (p.1 : ℝ)) * pnatWordWeight p.2 +
                 pnatGeomWeight p.1 * (pnatWordWeight p.2 * (wordTotalSum p.2 : ℝ)) := by
      ext ⟨b, u⟩
      show pnatWordWeight (Fin.cons b u) * (wordTotalSum (Fin.cons b u) : ℝ) = _
      have hS : wordTotalSum (Fin.cons b u) = (b : ℕ) + wordTotalSum u := by
        rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]
      simp only [pnatWordWeight, pnatGeomWeight, hS, Nat.cast_add, pow_add]; ring
    have hs1 : Summable (fun p : ℕ+ × (Fin m → ℕ+) =>
        (pnatGeomWeight p.1 * (p.1 : ℝ)) * pnatWordWeight p.2) :=
      summable_prod_mul (fun b => pnatGeomWeight b * (b : ℝ)) (pnatWordWeight (m := m))
        summable_pnatGeomWeight_mul_val (summable_pnatWordWeight m)
        (fun b => mul_nonneg (pnatGeomWeight_nonneg b) (Nat.cast_nonneg _)) pnatWordWeight_nonneg
    have hs2 : Summable (fun p : ℕ+ × (Fin m → ℕ+) =>
        pnatGeomWeight p.1 * (pnatWordWeight p.2 * (wordTotalSum p.2 : ℝ))) :=
      summable_prod_mul pnatGeomWeight (fun u => pnatWordWeight u * (wordTotalSum u : ℝ))
        summable_pnatGeomWeight (summable_pnatWordWeight_mul_sum m)
        pnatGeomWeight_nonneg (fun u => mul_nonneg (pnatWordWeight_nonneg u) (Nat.cast_nonneg _))
    rw [hfun, hs1.tsum_add hs2,
        ← summable_pnatGeomWeight_mul_val.tsum_mul_tsum (summable_pnatWordWeight m) hs1,
        ← summable_pnatGeomWeight.tsum_mul_tsum (summable_pnatWordWeight_mul_sum m) hs2,
        tsum_pnatGeomWeight_mul_val, tsum_pnatWordWeight, tsum_pnatGeomWeight, ih]
    push_cast; ring

/-- Exponential `63 / 64` tail bound for `E[1_{S_m(u) > 3 m} * S_m(u)]`:
uses `a = 21/20, b = 4/3, a * b = 7/5 < 2` and `(7/3) / (4/3)^3 = 63 / 64 < 1`. -/
theorem tsum_pnatWordWeight_tail_sum_le (m : ℕ) :
    ∑' u : Fin m → ℕ+, (if 3 * m < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0) ≤
      20 * (63 / 64 : ℝ) ^ m := by
  have hs_mgf := summable_pnatWordWeight_mul_pow (m := m) (t := 7 / 5) (by norm_num) (by norm_num)
  have hs_rhs : Summable (fun u : Fin m → ℕ+ =>
      (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹) * (pnatWordWeight u * (7 / 5 : ℝ) ^ wordTotalSum u)) :=
    hs_mgf.mul_left _
  have hle_pt : ∀ u : Fin m → ℕ+,
      (if 3 * m < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0) ≤
      (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹) * (pnatWordWeight u * (7 / 5 : ℝ) ^ wordTotalSum u) := by
    intro u
    by_cases h : 3 * m < wordTotalSum u
    · rw [ite_eq_left h]
      have h1 : (wordTotalSum u : ℝ) ≤ 20 * (21 / 20 : ℝ) ^ wordTotalSum u :=
        nat_le_twenty_mul_pow (wordTotalSum u)
      have h2 : (4 / 3 : ℝ) ^ (3 * m) ≤ (4 / 3 : ℝ) ^ wordTotalSum u :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (1 : ℝ) ≤ ((4 / 3 : ℝ) ^ (3 * m))⁻¹ * (4 / 3 : ℝ) ^ wordTotalSum u := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact h2
      have hprod : (21 / 20 : ℝ) ^ wordTotalSum u * (4 / 3 : ℝ) ^ wordTotalSum u =
          (7 / 5 : ℝ) ^ wordTotalSum u := by
        rw [← mul_pow]; norm_num
      have h4 : (wordTotalSum u : ℝ) ≤
          20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹ * (7 / 5 : ℝ) ^ wordTotalSum u := by
        calc (wordTotalSum u : ℝ)
            ≤ 20 * (21 / 20 : ℝ) ^ wordTotalSum u := h1
          _ = (20 * (21 / 20 : ℝ) ^ wordTotalSum u) * 1 := (mul_one _).symm
          _ ≤ (20 * (21 / 20 : ℝ) ^ wordTotalSum u) * (((4 / 3 : ℝ) ^ (3 * m))⁻¹ * (4 / 3 : ℝ) ^ wordTotalSum u) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹ * ((21 / 20 : ℝ) ^ wordTotalSum u * (4 / 3 : ℝ) ^ wordTotalSum u) := by ring
          _ = 20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹ * (7 / 5 : ℝ) ^ wordTotalSum u := by rw [hprod]
      calc pnatWordWeight u * (wordTotalSum u : ℝ)
          ≤ pnatWordWeight u * (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹ * (7 / 5 : ℝ) ^ wordTotalSum u) :=
            mul_le_mul_of_nonneg_left h4 (pnatWordWeight_nonneg u)
        _ = (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹) * (pnatWordWeight u * (7 / 5 : ℝ) ^ wordTotalSum u) := by ring
    · rw [ite_eq_right h]
      exact mul_nonneg (by positivity) (mul_nonneg (pnatWordWeight_nonneg u) (by positivity))
  have hs_lhs : Summable (fun u : Fin m → ℕ+ =>
      if 3 * m < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun u => by split_ifs; exact mul_nonneg (pnatWordWeight_nonneg u) (Nat.cast_nonneg _); exact le_rfl)
      hle_pt hs_rhs
  calc ∑' u : Fin m → ℕ+, (if 3 * m < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0)
      ≤ ∑' u : Fin m → ℕ+, (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹) * (pnatWordWeight u * (7 / 5 : ℝ) ^ wordTotalSum u) :=
        hs_lhs.tsum_le_tsum hle_pt hs_rhs
    _ = (20 * ((4 / 3 : ℝ) ^ (3 * m))⁻¹) * ((7 / 5 : ℝ) / (2 - 7 / 5)) ^ m := by
        rw [tsum_mul_left, pnatWordWeight_mgf (by norm_num) (by norm_num)]
    _ = 20 * (63 / 64 : ℝ) ^ m := by
        rw [mul_assoc, pow_mul, ← inv_pow, ← mul_pow]
        congr 1; congr 1; norm_num

/-- **Exact level-`m` `q`-adic Syracuse distribution `syrDist q m` on `ZMod (q ^ m)`:**
pushforward of `Geom(1/2)^m` under `wordResidue q (q ^ m)`. -/
noncomputable def syrDist (q m : ℕ) [NeZero q] : ProbDist (ZMod (q ^ m)) where
  pmf y := ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0
  nonneg y := tsum_nonneg fun u => by split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl
  sum_eq_one := by
    have hswap : (∑ y : ZMod (q ^ m), ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0) =
        ∑' u : Fin m → ℕ+, ∑ y : ZMod (q ^ m), if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0 :=
      (Summable.tsum_finsetSum (fun y _ => summable_pnatWordWeight_ite m _)).symm
    rw [hswap]
    have hpart : ∀ u : Fin m → ℕ+,
        (∑ y : ZMod (q ^ m), if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0) = pnatWordWeight u := by
      intro u
      rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
      · rw [ite_eq_left rfl]
      · intro y _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hpart, tsum_pnatWordWeight]

lemma syrDist_apply (q m : ℕ) [NeZero q] (y : ZMod (q ^ m)) :
    syrDist q m y = ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0 := rfl

/-- Projective consistency of `syrDist`: projecting `syrDist q n` to `ZMod (q ^ m)` gives `syrDist q m`. -/
theorem projDist_syrDist {q m n : ℕ} [NeZero q] (hq : Odd q) (hmn : m ≤ n) :
    projDist q hmn (syrDist q n) = syrDist q m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_cancel' hmn).symm⟩
  ext y
  rw [projDist, mapDist_apply, syrDist_apply]
  simp_rw [syrDist_apply]
  have hswap : (∑ x : ZMod (q ^ (m + k)),
        if projHom q hmn x = y then
          ∑' w : Fin (m + k) → ℕ+, if wordResidue q (q ^ (m + k)) w = x then pnatWordWeight w else 0
        else 0) =
      ∑' w : Fin (m + k) → ℕ+, ∑ x : ZMod (q ^ (m + k)),
        if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then pnatWordWeight w else 0)
        else 0 := by
    have hite : ∀ x : ZMod (q ^ (m + k)),
        (if projHom q hmn x = y then
          ∑' w : Fin (m + k) → ℕ+, if wordResidue q (q ^ (m + k)) w = x then pnatWordWeight w else 0
        else 0) =
        ∑' w : Fin (m + k) → ℕ+, if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then pnatWordWeight w else 0)
        else 0 := fun x => by by_cases h : projHom q hmn x = y <;> simp [h]
    simp_rw [hite]
    refine (Summable.tsum_finsetSum fun x _ => ?_).symm
    by_cases h : projHom q hmn x = y
    · simp only [h, ↓reduceIte]; exact summable_pnatWordWeight_ite (m + k) _
    · simp only [h, ↓reduceIte]; exact summable_zero
  rw [hswap]
  have hinner : ∀ w : Fin (m + k) → ℕ+,
      (∑ x : ZMod (q ^ (m + k)),
        if projHom q hmn x = y then
          (if wordResidue q (q ^ (m + k)) w = x then pnatWordWeight w else 0)
        else 0) =
      if projHom q hmn (wordResidue q (q ^ (m + k)) w) = y then pnatWordWeight w else 0 := by
    intro w
    rw [Finset.sum_eq_single (wordResidue q (q ^ (m + k)) w)]
    · by_cases h : projHom q hmn (wordResidue q (q ^ (m + k)) w) = y <;> simp [h]
    · intro x _ hne
      by_cases h : projHom q hmn x = y
      · rw [ite_eq_left h, ite_eq_right (Ne.symm hne)]
      · rw [ite_eq_right h]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hinner]
  let e : (Fin m → ℕ+) × (Fin k → ℕ+) ≃ (Fin (m + k) → ℕ+) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun j => w (Fin.natAdd m j))
      left_inv := fun ⟨u, v⟩ => Prod.ext (by ext i; simp [Fin.append_left]) (by ext j; simp [Fin.append_right])
      right_inv := fun w => by
        ext i; refine Fin.addCases (fun a => by simp [Fin.append_left]) (fun b => by simp [Fin.append_right]) i }
  rw [← e.tsum_eq]
  have hfun : (fun p : (Fin m → ℕ+) × (Fin k → ℕ+) =>
        if projHom q hmn (wordResidue q (q ^ (m + k)) (e p)) = y then pnatWordWeight (e p) else 0) =
      fun p => (if wordResidue q (q ^ m) p.1 = y then pnatWordWeight p.1 else 0) * pnatWordWeight p.2 := by
    ext ⟨u, v⟩
    change (if projHom q hmn (wordResidue q (q ^ (m + k)) (Fin.append u v)) = y then
      pnatWordWeight (Fin.append u v) else 0) = _
    rw [wordResidue_append_proj hq u v]
    have hw : pnatWordWeight (Fin.append u v) = pnatWordWeight u * pnatWordWeight v := by
      simp [pnatWordWeight, wordTotalSum_append, pow_add]
    rw [hw]
    split_ifs <;> ring
  let fu : (Fin m → ℕ+) → ℝ := fun u => if wordResidue q (q ^ m) u = y then pnatWordWeight u else 0
  have hfu_sum : Summable fu := summable_pnatWordWeight_ite m (fun u => wordResidue q (q ^ m) u = y)
  have hprod : Summable (fun p : (Fin m → ℕ+) × (Fin k → ℕ+) => fu p.1 * pnatWordWeight p.2) :=
    summable_prod_mul fu (pnatWordWeight (m := k)) hfu_sum (summable_pnatWordWeight k)
      (fun u => by dsimp only [fu]; split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl)
      pnatWordWeight_nonneg
  have hfun' : (fun p : (Fin m → ℕ+) × (Fin k → ℕ+) =>
        if projHom q hmn (wordResidue q (q ^ (m + k)) (e p)) = y then pnatWordWeight (e p) else 0) =
      fun p => fu p.1 * pnatWordWeight p.2 := hfun
  rw [hfun', ← hfu_sum.tsum_mul_tsum (summable_pnatWordWeight k) hprod,
      tsum_pnatWordWeight, mul_one]

/-- Exact 1-step entropy increment `ΔH q m := H_m^{(q)}(μ_q) - H_{m-1}^{(q)}(μ_q)`. -/
noncomputable def ΔH (q m : ℕ) [NeZero q] : ℝ :=
  shannonH (syrDist q m) - shannonH (syrDist q (m - 1))

/-- Single-step Syracuse affine map `y ↦ 2^{-b} (1 + q y)` on `ZMod (q ^ (m + 1))` (a bijection on `ZMod (q^m)` fibers). -/
def syrStepMap (q m : ℕ) (b : ℕ+) (y : ZMod (q ^ m)) : ZMod (q ^ (m + 1)) :=
  (invTwo (q ^ (m + 1))) ^ (b : ℕ) * (1 + (q : ZMod (q ^ (m + 1))) * (y.val : ZMod (q ^ (m + 1))))

lemma syrStepMap_wordResidue {q m : ℕ} [NeZero q] (hq : Odd q) (b : ℕ+) (u : Fin m → ℕ+) :
    syrStepMap q m b (wordResidue q (q ^ m) u) = wordResidue q (q ^ (m + 1)) (Fin.cons b u) := by
  have hqm : Odd (q ^ m) := hq.pow
  have hqm1 : Odd (q ^ (m + 1)) := hq.pow
  rw [wordResidue_cons hqm1 b u]
  unfold syrStepMap
  congr 1; congr 1
  have hproj : projHom q (Nat.le_succ m) (wordResidue q (q ^ (m + 1)) u) = wordResidue q (q ^ m) u :=
    castHom_wordResidue (Nat.pow_dvd_pow q (Nat.le_succ m)) hqm hqm1 u
  have hval : (wordResidue q (q ^ m) u).val = (wordResidue q (q ^ (m + 1)) u).val % q ^ m := by
    rw [← hproj]
    exact projHom_val (Nat.le_succ m) (wordResidue q (q ^ (m + 1)) u)
  set z := wordResidue q (q ^ (m + 1)) u
  have hdiv : z.val = (z.val / q ^ m) * q ^ m + z.val % q ^ m := (Nat.div_add_mod' z.val (q ^ m)).symm
  have hcast : (z.val : ZMod (q ^ (m + 1))) = z := ZMod.natCast_zmod_val z
  rw [← hcast, hval]
  conv_rhs => rw [hdiv]
  push_cast
  have hqpow : (q : ZMod (q ^ (m + 1))) * ((q : ZMod (q ^ (m + 1))) ^ m) = 0 := by
    rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
  calc (q : ZMod (q ^ (m + 1))) * ((z.val % q ^ m : ℕ) : ZMod (q ^ (m + 1)))
      = ((z.val / q ^ m : ℕ) : ZMod (q ^ (m + 1))) * ((q : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m) +
        (q : ZMod (q ^ (m + 1))) * ((z.val % q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by rw [hqpow, mul_zero, zero_add]
    _ = (q : ZMod (q ^ (m + 1))) * (((z.val / q ^ m : ℕ) : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m +
        ((z.val % q ^ m : ℕ) : ZMod (q ^ (m + 1)))) := by ring

lemma syrStepMap_injective {q m : ℕ} [NeZero q] (hq : Odd q) (b : ℕ+) :
    Function.Injective (syrStepMap q m b) := by
  intro y₁ y₂ h
  have hqm1 : Odd (q ^ (m + 1)) := hq.pow
  unfold syrStepMap at h
  have h1 := congrArg (fun z : ZMod (q ^ (m + 1)) => (2 : ZMod (q ^ (m + 1))) ^ (b : ℕ) * z) h
  rw [← mul_assoc, ← mul_assoc, pow_two_mul_pow_invTwo hqm1, one_mul, one_mul] at h1
  have h2 : (q : ZMod (q ^ (m + 1))) * (y₁.val : ZMod (q ^ (m + 1))) =
      (q : ZMod (q ^ (m + 1))) * (y₂.val : ZMod (q ^ (m + 1))) := add_left_cancel h1
  have h3 : ((q * y₁.val : ℕ) : ZMod (q ^ (m + 1))) = ((q * y₂.val : ℕ) : ZMod (q ^ (m + 1))) := by
    push_cast; exact h2
  have hq_pos : 0 < q := hq.pos
  have hlt1 : q * y₁.val < q ^ (m + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₁) hq_pos
  have hlt2 : q * y₂.val < q ^ (m + 1) := by
    rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₂) hq_pos
  have hval := congrArg ZMod.val h3
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact ZMod.val_injective (q ^ m) (Nat.eq_of_mul_eq_mul_left hq_pos hval)

/-- Entropy is invariant under injective pushforwards. -/
lemma shannonH_mapDist_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (σ : ProbDist α) :
    shannonH (mapDist f σ) = shannonH σ := by
  unfold shannonH
  have hsplit : ∑ y : β, Real.negMulLog (mapDist f σ y) =
      ∑ y ∈ Finset.univ.image f, Real.negMulLog (mapDist f σ y) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hzero : mapDist f σ y = 0 := by
      rw [mapDist_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : f x ≠ y := fun heq => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, heq⟩)
      exact ite_eq_right hne
    rw [hzero, Real.negMulLog_zero]
  rw [hsplit, Finset.sum_image (fun a _ b _ h => hf h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [mapDist_apply, Finset.sum_eq_single x]
  · rw [ite_eq_left rfl]
  · intro x' _ hne; exact ite_eq_right fun h => hne (hf h)
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Exact 1-step renewal mixture for `syrDist q (m + 1)`:
`syrDist q (m + 1) = ∑'_{b : ℕ+} 2^{-b} • (syrStepMap q m b)_* (syrDist q m)`. -/
theorem syrDist_succ_eq_tsum {q m : ℕ} [NeZero q] (hq : Odd q) (y : ZMod (q ^ (m + 1))) :
    syrDist q (m + 1) y =
      ∑' b : ℕ+, pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y := by
  rw [syrDist_apply]
  rw [← (wordConsEquiv m).tsum_eq]
  have hs_prod : Summable (fun p : ℕ+ × (Fin m → ℕ+) =>
      if wordResidue q (q ^ (m + 1)) (wordConsEquiv m p) = y then pnatWordWeight (wordConsEquiv m p) else 0) := by
    change Summable ((fun u : Fin (m + 1) → ℕ+ =>
      if wordResidue q (q ^ (m + 1)) u = y then pnatWordWeight u else 0) ∘ wordConsEquiv m)
    exact (wordConsEquiv m).summable_iff.mpr (summable_pnatWordWeight_ite (m + 1) _)
  rw [hs_prod.tsum_prod]
  refine tsum_congr fun b => ?_
  have hrew : ∀ u : Fin m → ℕ+,
      (if wordResidue q (q ^ (m + 1)) (Fin.cons b u) = y then pnatWordWeight (Fin.cons b u) else 0) =
      pnatGeomWeight b * (if syrStepMap q m b (wordResidue q (q ^ m) u) = y then pnatWordWeight u else 0) := by
    intro u
    rw [syrStepMap_wordResidue hq b u]
    have hw : pnatWordWeight (Fin.cons b u) = pnatGeomWeight b * pnatWordWeight u := by
      have hS : wordTotalSum (Fin.cons b u) = (b : ℕ) + wordTotalSum u := by
        rw [wordTotalSum_cons, Fin.cons_zero, tail_cons_pnat]
      simp [pnatWordWeight, pnatGeomWeight, hS, pow_add]
    rw [hw]; split_ifs <;> ring
  change ∑' u : Fin m → ℕ+, (if wordResidue q (q ^ (m + 1)) (Fin.cons b u) = y then
      pnatWordWeight (Fin.cons b u) else 0) = _
  simp_rw [hrew, tsum_mul_left]
  congr 1
  rw [mapDist_apply]
  have hswap : (∑ z : ZMod (q ^ m),
        if syrStepMap q m b z = y then
          ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = z then pnatWordWeight u else 0
        else 0) =
      ∑' u : Fin m → ℕ+, ∑ z : ZMod (q ^ m),
        if syrStepMap q m b z = y then
          (if wordResidue q (q ^ m) u = z then pnatWordWeight u else 0)
        else 0 := by
    have h1 : ∀ z : ZMod (q ^ m),
        (if syrStepMap q m b z = y then
          ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = z then pnatWordWeight u else 0
        else 0) =
        ∑' u : Fin m → ℕ+, if syrStepMap q m b z = y then
          (if wordResidue q (q ^ m) u = z then pnatWordWeight u else 0)
        else 0 := fun z => by by_cases h : syrStepMap q m b z = y <;> simp [h]
    simp_rw [h1]
    refine (Summable.tsum_finsetSum fun z _ => ?_).symm
    by_cases h : syrStepMap q m b z = y
    · simp only [h, ↓reduceIte]; exact summable_pnatWordWeight_ite m _
    · simp only [h, ↓reduceIte]; exact summable_zero
  change _ = ∑ z : ZMod (q ^ m),
    if syrStepMap q m b z = y then
      ∑' u : Fin m → ℕ+, if wordResidue q (q ^ m) u = z then pnatWordWeight u else 0
    else 0
  rw [hswap]
  refine tsum_congr fun u => ?_
  rw [Finset.sum_eq_single (wordResidue q (q ^ m) u)]
  · by_cases h : syrStepMap q m b (wordResidue q (q ^ m) u) = y <;> simp [h]
  · intro z _ hne
    by_cases h : syrStepMap q m b z = y
    · rw [ite_eq_left h, ite_eq_right (Ne.symm hne)]
    · rw [ite_eq_right h]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma projHom_syrStepMap {q m : ℕ} [NeZero q] (hq : Odd q) (b : ℕ+) (y : ZMod (q ^ (m + 1))) :
    projHom q (Nat.le_succ (m + 1)) (syrStepMap q (m + 1) b y) =
      syrStepMap q m b (projHom q (Nat.le_succ m) y) := by
  unfold syrStepMap
  have h1 : Odd (q ^ (m + 1)) := hq.pow
  have h2 : Odd (q ^ (m + 2)) := hq.pow
  rw [map_mul, map_pow, projHom, castHom_invTwo (Nat.pow_dvd_pow q (Nat.le_succ (m + 1))) h1 h2,
      map_add, map_one, map_mul, map_natCast, map_natCast]
  congr 1; congr 1
  have hval : (projHom q (Nat.le_succ m) y).val = y.val % q ^ m := projHom_val (Nat.le_succ m) y
  rw [hval]
  have hdiv : y.val = (y.val / q ^ m) * q ^ m + y.val % q ^ m := (Nat.div_add_mod' y.val (q ^ m)).symm
  conv_lhs => rw [hdiv]
  push_cast
  have hqpow : (q : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m = 0 := by
    rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]
  calc (q : ZMod (q ^ (m + 1))) * (((y.val / q ^ m : ℕ) : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m +
        ((y.val % q ^ m : ℕ) : ZMod (q ^ (m + 1))))
      = ((y.val / q ^ m : ℕ) : ZMod (q ^ (m + 1))) * ((q : ZMod (q ^ (m + 1))) * (q : ZMod (q ^ (m + 1))) ^ m) +
        (q : ZMod (q ^ (m + 1))) * ((y.val % q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by ring
    _ = (q : ZMod (q ^ (m + 1))) * ((y.val % q ^ m : ℕ) : ZMod (q ^ (m + 1))) := by rw [hqpow, mul_zero, zero_add]

/-- Finite-truncation sum of `pnatGeomWeight` on `1..B`: `∑_{k < B} 2^{-(k+1)} = 1 - 2^{-B}`. -/
lemma sum_range_invTwo_pow (B : ℕ) :
    ∑ k ∈ Finset.range B, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Truncated Geometric(1/2) distribution on `Fin (B + 1)`. -/
noncomputable def truncGeomDist (B : ℕ) : ProbDist (Fin (B + 1)) where
  pmf k := if k.1 < B then (2 : ℝ)⁻¹ ^ (k.1 + 1) else (2 : ℝ)⁻¹ ^ B
  nonneg k := by split_ifs <;> positivity
  sum_eq_one := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl]
    rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ (k + 1)) B, sum_range_invTwo_pow]
    ring

/-- Truncated Syracuse renewal components on `Fin (B + 1)`: exact `syrStepMap` pushforwards for
`b = 1..B` plus normalized tail `b > B`. -/
noncomputable def truncSyrComp (q m B : ℕ) [NeZero q] (_hq : Odd q) (k : Fin (B + 1)) :
    ProbDist (ZMod (q ^ (m + 1))) :=
  if hk : k.1 < B then
    mapDist (syrStepMap q m ⟨k.1 + 1, Nat.succ_pos _⟩) (syrDist q m)
  else
    { pmf := fun y => (2 : ℝ) ^ B *
        ∑' b : ℕ+, if B < (b : ℕ) then pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y else 0
      nonneg := fun y => mul_nonneg (by positivity) (tsum_nonneg fun b => by
        split_ifs
        · exact mul_nonneg (pnatGeomWeight_nonneg b) ((mapDist _ _).nonneg y)
        · exact le_rfl)
      sum_eq_one := by
        rw [← Finset.mul_sum]
        have hs : ∀ y : ZMod (q ^ (m + 1)),
            Summable (fun b : ℕ+ => if B < (b : ℕ) then
              pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y else 0) := fun y =>
          Summable.of_nonneg_of_le
            (fun b => by split_ifs; exact mul_nonneg (pnatGeomWeight_nonneg b) ((mapDist _ _).nonneg y); exact le_rfl)
            (fun b => by
              split_ifs
              · exact mul_le_of_le_one_right (pnatGeomWeight_nonneg b) ((mapDist _ _).le_one y)
              · exact pnatGeomWeight_nonneg b)
            summable_pnatGeomWeight
        rw [(Summable.tsum_finsetSum fun y _ => hs y).symm]
        have hinner : ∀ b : ℕ+,
            (∑ y : ZMod (q ^ (m + 1)), if B < (b : ℕ) then
              pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y else 0) =
            if B < (b : ℕ) then pnatGeomWeight b else 0 := by
          intro b
          by_cases h : B < (b : ℕ)
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, (mapDist _ _).sum_eq_one, mul_one]
          · simp [h]
        simp_rw [hinner]
        -- `∑' b, if B < b then 2^{-b} = 2^{-B}`
        have htail : ∑' b : ℕ+, (if B < (b : ℕ) then pnatGeomWeight b else 0) = (2 : ℝ)⁻¹ ^ B := by
          let sB : Finset ℕ+ := (Finset.range B).map natEquivPNat.toEmbedding
          have hfin : ∑ b ∈ sB, pnatGeomWeight b = 1 - (2 : ℝ)⁻¹ ^ B := by
            rw [Finset.sum_map]
            simp only [Equiv.toEmbedding_apply, pnatGeomWeight, natEquivPNat_val]
            exact sum_range_invTwo_pow B
          have hmem : ∀ b : ℕ+, b ∉ sB ↔ B < (b : ℕ) := by
            intro b
            simp only [sB, Finset.mem_map, Finset.mem_range, Equiv.toEmbedding_apply]
            constructor
            · intro hnot; by_contra hle; apply hnot
              exact ⟨(b : ℕ) - 1, by have := b.pos; omega, PNat.eq (Nat.sub_add_cancel b.pos)⟩
            · rintro hgt ⟨k, hk, heq⟩
              have hval : k + 1 = (b : ℕ) := congrArg PNat.val heq
              omega
          have hsplit : (∑' b : ℕ+, pnatGeomWeight b) =
              (∑ b ∈ sB, pnatGeomWeight b) +
              ∑' b : ℕ+, (if B < (b : ℕ) then pnatGeomWeight b else 0) := by
            have h1 := summable_pnatGeomWeight.sum_add_tsum_compl (s := sB)
            rw [← h1]
            congr 1
            have hcompl : (∑' x : ↑(sBᶜ : Set ℕ+), pnatGeomWeight x) =
                ∑' b : ℕ+, if b ∉ sB then pnatGeomWeight b else 0 := by
              simpa [Set.indicator] using tsum_subtype (sBᶜ : Set ℕ+) pnatGeomWeight
            rw [hcompl]
            refine tsum_congr fun b => ?_
            by_cases hb : b ∉ sB
            · rw [ite_eq_left hb, ite_eq_left ((hmem b).mp hb)]
            · rw [ite_eq_right hb, ite_eq_right (mt (hmem b).mpr hb)]
          linarith [tsum_pnatGeomWeight]
        rw [htail, ← mul_pow]; norm_num }

lemma syrDist_succ_eq_truncMix (q m B : ℕ) [NeZero q] (hq : Odd q) :
    syrDist q (m + 1) =
      mixDist Finset.univ (truncGeomDist B).pmf (truncSyrComp q m B hq)
        (fun k _ => (truncGeomDist B).nonneg k) (truncGeomDist B).sum_eq_one := by
  ext y
  rw [syrDist_succ_eq_tsum hq y]
  simp only [mixDist]
  rw [Fin.sum_univ_castSucc]
  simp only [truncGeomDist, truncSyrComp, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, ↓reduceDIte,
    Fin.val_last, lt_irrefl]
  have hcancel : (2 : ℝ)⁻¹ ^ B * ((2 : ℝ) ^ B *
      ∑' b : ℕ+, if B < (b : ℕ) then pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y else 0) =
      ∑' b : ℕ+, if B < (b : ℕ) then pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y else 0 := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hcancel]
  let f : ℕ+ → ℝ := fun b => pnatGeomWeight b * mapDist (syrStepMap q m b) (syrDist q m) y
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le
      (fun b => mul_nonneg (pnatGeomWeight_nonneg b) ((mapDist _ _).nonneg y))
      (fun b => mul_le_of_le_one_right (pnatGeomWeight_nonneg b) ((mapDist _ _).le_one y))
      summable_pnatGeomWeight
  let sB : Finset ℕ+ := (Finset.range B).map natEquivPNat.toEmbedding
  have hmem : ∀ b : ℕ+, b ∉ sB ↔ B < (b : ℕ) := by
    intro b
    simp only [sB, Finset.mem_map, Finset.mem_range, Equiv.toEmbedding_apply]
    constructor
    · intro hnot; by_contra hle; apply hnot
      exact ⟨(b : ℕ) - 1, by have := b.pos; omega, PNat.eq (Nat.sub_add_cancel b.pos)⟩
    · rintro hgt ⟨k, hk, heq⟩
      have hval : k + 1 = (b : ℕ) := congrArg PNat.val heq
      omega
  rw [← hf_sum.sum_add_tsum_compl (s := sB)]
  congr 1
  · rw [Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    rfl
  · have hcompl : (∑' x : ↑(sBᶜ : Set ℕ+), f x) = ∑' b : ℕ+, if b ∉ sB then f b else 0 := by
      simpa [Set.indicator] using tsum_subtype (sBᶜ : Set ℕ+) f
    rw [hcompl]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∉ sB
    · rw [ite_eq_left hb, ite_eq_left ((hmem b).mp hb)]
    · rw [ite_eq_right hb, ite_eq_right (mt (hmem b).mpr hb)]

/-- Exact finite-truncation entropy of `Geom(1/2)` truncated at `B ≥ 1`:
`∑_{k=0}^{B-1} (k+1) 2^{-(k+1)} + B * 2^{-B} = 2 - 2^{1 - B} ≤ 2`. -/
lemma truncated_geom_entropy_sum (B : ℕ) (hB : 1 ≤ B) :
    (∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) +
      (B : ℝ) * (2 : ℝ)⁻¹ ^ B = 2 - (2 : ℝ)⁻¹ ^ (B - 1) := by
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) + (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]; ring
    have hpow2 : (2 : ℝ)⁻¹ ^ (k - 1) = 2 * (2 : ℝ)⁻¹ ^ k := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    rw [Nat.add_sub_cancel]
    push_cast at ih ⊢
    have h3 : ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) + ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) =
        ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by rw [← mul_add, hpow]
    linarith [ih, hpow2, h3]

lemma shannonH_truncGeomDist_le (B : ℕ) (hB : 1 ≤ B) :
    shannonH (truncGeomDist B) ≤ Real.log 4 := by
  unfold shannonH
  rw [Fin.sum_univ_castSucc]
  simp only [truncGeomDist, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl]
  have hneg : ∀ k : ℕ, Real.negMulLog ((2 : ℝ)⁻¹ ^ k) = (k : ℝ) * (2 : ℝ)⁻¹ ^ k * Real.log 2 := by
    intro k
    simp only [Real.negMulLog, Real.log_pow, Real.log_inv]
    ring
  simp_rw [hneg]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) * Real.log 2) B,
      ← Finset.sum_mul, ← add_mul, truncated_geom_entropy_sum B hB]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (B - 1) := by positivity
  rw [hlog4]
  nlinarith

/-- 1-step increment upper bound by `Real.log q`. -/
theorem ΔH_le_log_q {q m : ℕ} [NeZero q] (hq : Odd q) (hm : 1 ≤ m) :
    ΔH q m ≤ Real.log (q : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change shannonH (syrDist q (k + 1)) - shannonH (syrDist q k) ≤ Real.log (q : ℝ)
  have hproj : projDist q (Nat.le_succ k) (syrDist q (k + 1)) = syrDist q k :=
    projDist_syrDist hq (Nat.le_succ k)
  rw [← hproj]
  have h := shannonH_projDist_le_add (p := q) (M := k + 1) (a := k) (b := k + 1)
    (Nat.le_succ k) le_rfl (syrDist q (k + 1))
  rw [projDist_id, Nat.add_sub_cancel_left, Nat.cast_one, one_mul] at h
  exact h

/-- 1-step increment upper bound by `Real.log 4`. -/
theorem ΔH_le_log_four {q m : ℕ} [NeZero q] (hq : Odd q) (hm : 1 ≤ m) :
    ΔH q m ≤ Real.log 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change shannonH (syrDist q (k + 1)) - shannonH (syrDist q k) ≤ Real.log 4
  have hbound : ∀ B : ℕ, 1 ≤ B →
      shannonH (syrDist q (k + 1)) - shannonH (syrDist q k) ≤
        Real.log 4 + (2 : ℝ)⁻¹ ^ B * (((k + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
    intro B hB
    rw [syrDist_succ_eq_truncMix q k B hq]
    have hmix := shannonH_mixture_le (truncGeomDist B) (truncSyrComp q k B hq)
    have hsum_comp : ∑ i : Fin (B + 1), truncGeomDist B i * shannonH (truncSyrComp q k B hq i) ≤
        (1 - (2 : ℝ)⁻¹ ^ B) * shannonH (syrDist q k) +
        (2 : ℝ)⁻¹ ^ B * (((k + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      simp only [truncGeomDist, truncSyrComp, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, ↓reduceDIte,
        Fin.val_last, lt_irrefl]
      have hhead : ∑ i : Fin B, (2 : ℝ)⁻¹ ^ (i.1 + 1) *
            shannonH (mapDist (syrStepMap q k ⟨i.1 + 1, Nat.succ_pos _⟩) (syrDist q k)) =
          (1 - (2 : ℝ)⁻¹ ^ B) * shannonH (syrDist q k) := by
        have hinj : ∀ i : Fin B,
            shannonH (mapDist (syrStepMap q k ⟨i.1 + 1, Nat.succ_pos _⟩) (syrDist q k)) =
              shannonH (syrDist q k) := fun i =>
          shannonH_mapDist_injective (syrStepMap_injective hq _) (syrDist q k)
        simp_rw [hinj, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ)⁻¹ ^ (j + 1)) B,
          sum_range_invTwo_pow]
      rw [hhead]
      have htail_le : shannonH (truncSyrComp q k B hq (Fin.last B)) ≤ ((k + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
        have hc := shannonH_le_log_card (truncSyrComp q k B hq (Fin.last B))
        rw [ZMod.card, Nat.cast_pow, Real.log_pow] at hc; exact hc
      have hmul := mul_le_mul_of_nonneg_left htail_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B)
      simpa [truncSyrComp] using hmul
    have h1 := shannonH_truncGeomDist_le B hB
    have hH_nonneg : 0 ≤ shannonH (syrDist q k) := shannonH_nonneg _
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ B := by positivity
    nlinarith
  have htend : Filter.Tendsto
      (fun B : ℕ => Real.log 4 + (2 : ℝ)⁻¹ ^ B * (((k + 1 : ℕ) : ℝ) * Real.log (q : ℝ)))
      Filter.atTop (nhds (Real.log 4)) := by
    have h0 : Filter.Tendsto (fun B : ℕ => (2 : ℝ)⁻¹ ^ B) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.add (h0.mul_const (((k + 1 : ℕ) : ℝ) * Real.log (q : ℝ)))
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun B hB => hbound B hB⟩)

/-- Exact monotonicity of 1-step entropy increments `ΔH q m ≤ ΔH q (m + 1)` (`m ≥ 1`). -/
theorem ΔH_mono {q m : ℕ} [NeZero q] (hq : Odd q) (hm : 1 ≤ m) :
    ΔH q m ≤ ΔH q (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  change shannonH (syrDist q (k + 1)) - shannonH (syrDist q k) ≤
    shannonH (syrDist q (k + 2)) - shannonH (syrDist q (k + 1))
  have hbound : ∀ B : ℕ, 1 ≤ B →
      (1 - (2 : ℝ)⁻¹ ^ B) * (shannonH (syrDist q (k + 1)) - shannonH (syrDist q k)) ≤
        shannonH (syrDist q (k + 2)) - shannonH (syrDist q (k + 1)) := by
    intro B _hB
    let w := truncGeomDist B
    let μ := truncSyrComp q (k + 1) B hq
    let joint : ProbDist (Fin (B + 1) × ZMod (q ^ (k + 2))) :=
      { pmf := fun p => w p.1 * μ p.1 p.2
        nonneg := fun p => mul_nonneg (w.nonneg p.1) ((μ p.1).nonneg p.2)
        sum_eq_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (μ _).sum_eq_one, mul_one, w.sum_eq_one] }
    have hsnd : mapDist Prod.snd joint = syrDist q (k + 2) := by
      rw [syrDist_succ_eq_truncMix q (k + 1) B hq]
      ext x
      rw [mapDist_apply, Fintype.sum_prod_type]
      simp only [mixDist]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_left rfl]
      · intro y _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hcomp_proj : mapDist (projHom q (Nat.le_succ (k + 1)) ∘ Prod.snd) joint = syrDist q (k + 1) := by
      rw [mapDist_comp, hsnd]
      exact projDist_syrDist hq (Nat.le_succ (k + 1))
    -- Apply `shannonH_sub_ge_cond_pair` with `f := Prod.snd`, `h := projHom`, `c := Prod.fst`
    have hineq := shannonH_sub_ge_cond_pair joint Prod.snd (projHom q (Nat.le_succ (k + 1))) Prod.fst
    rw [hsnd, hcomp_proj] at hineq
    -- Compute `shannonH (mapDist (fun p => (p.2, p.1)) joint) = shannonH w + ∑ i, w i * shannonH (μ i)`
    have hswap_e : mapDist (fun p : Fin (B + 1) × ZMod (q ^ (k + 2)) => (p.2, p.1)) joint =
        mapDist (Equiv.prodComm (Fin (B + 1)) (ZMod (q ^ (k + 2)))) joint := rfl
    have hH_top : shannonH (mapDist (fun p => (p.2, p.1)) joint) =
        shannonH w + ∑ i : Fin (B + 1), w i * shannonH (μ i) := by
      rw [hswap_e, shannonH_mapDist_equiv]
      unfold shannonH
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i : Fin (B + 1), ∀ x : ZMod (q ^ (k + 2)),
          Real.negMulLog (w i * μ i x) = Real.negMulLog (w i) * μ i x + w i * Real.negMulLog (μ i x) := by
        intro i x
        by_cases hi : w i = 0
        · simp [hi, Real.negMulLog]
        · by_cases hx : μ i x = 0
          · simp [hx, Real.negMulLog]
          · simp only [Real.negMulLog, Real.log_mul hi hx]; ring
      change ∑ i : Fin (B + 1), ∑ x : ZMod (q ^ (k + 2)), Real.negMulLog (w i * μ i x) = _
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · simp_rw [← Finset.mul_sum, (μ _).sum_eq_one, mul_one]
      · simp_rw [← Finset.mul_sum]
    have hH_bot : shannonH (mapDist (fun p => (projHom q (Nat.le_succ (k + 1)) p.2, p.1)) joint) =
        shannonH w + ∑ i : Fin (B + 1), w i * shannonH (projDist q (Nat.le_succ (k + 1)) (μ i)) := by
      let joint_bot : ProbDist (Fin (B + 1) × ZMod (q ^ (k + 1))) :=
        { pmf := fun p => w p.1 * projDist q (Nat.le_succ (k + 1)) (μ p.1) p.2
          nonneg := fun p => mul_nonneg (w.nonneg p.1) ((projDist q _ (μ p.1)).nonneg p.2)
          sum_eq_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, (projDist q _ (μ _)).sum_eq_one, mul_one, w.sum_eq_one] }
      have hmap_bot : mapDist (fun p => (projHom q (Nat.le_succ (k + 1)) p.2, p.1)) joint =
          mapDist (Equiv.prodComm (Fin (B + 1)) (ZMod (q ^ (k + 1)))) joint_bot := by
        ext ⟨z, i⟩
        rw [mapDist_equiv_apply, mapDist_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · change (∑ x : ZMod (q ^ (k + 2)), if (projHom q (Nat.le_succ (k + 1)) x, i) = (z, i) then
              w i * μ i x else 0) = w i * projDist q (Nat.le_succ (k + 1)) (μ i) z
          rw [projDist, mapDist_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases h : projHom q (Nat.le_succ (k + 1)) x = z <;> simp [h]
        · intro i' _ hne
          refine Finset.sum_eq_zero fun x _ => ?_
          have hpne : (projHom q (Nat.le_succ (k + 1)) x, i') ≠ (z, i) := fun h => hne (congrArg Prod.snd h)
          exact ite_eq_right hpne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hmap_bot, shannonH_mapDist_equiv]
      unfold shannonH
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i : Fin (B + 1), ∀ z : ZMod (q ^ (k + 1)),
          Real.negMulLog (w i * projDist q (Nat.le_succ (k + 1)) (μ i) z) =
            Real.negMulLog (w i) * projDist q (Nat.le_succ (k + 1)) (μ i) z +
            w i * Real.negMulLog (projDist q (Nat.le_succ (k + 1)) (μ i) z) := by
        intro i z
        by_cases hi : w i = 0
        · simp [hi, Real.negMulLog]
        · by_cases hz : projDist q (Nat.le_succ (k + 1)) (μ i) z = 0
          · simp [hz, Real.negMulLog]
          · simp only [Real.negMulLog, Real.log_mul hi hz]; ring
      change ∑ i : Fin (B + 1), ∑ z : ZMod (q ^ (k + 1)),
          Real.negMulLog (w i * projDist q (Nat.le_succ (k + 1)) (μ i) z) = _
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · simp_rw [← Finset.mul_sum, (projDist q _ (μ _)).sum_eq_one, mul_one]
      · simp_rw [← Finset.mul_sum]
    rw [hH_top, hH_bot] at hineq
    have hdiff_eq : (shannonH w + ∑ i : Fin (B + 1), w i * shannonH (μ i)) -
        (shannonH w + ∑ i : Fin (B + 1), w i * shannonH (projDist q (Nat.le_succ (k + 1)) (μ i))) =
        ∑ i : Fin (B + 1), w i * (shannonH (μ i) - shannonH (projDist q (Nat.le_succ (k + 1)) (μ i))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff_eq, Fin.sum_univ_castSucc] at hineq
    have htail_nonneg : 0 ≤ w (Fin.last B) *
        (shannonH (μ (Fin.last B)) - shannonH (projDist q (Nat.le_succ (k + 1)) (μ (Fin.last B)))) := by
      have hle : shannonH (projDist q (Nat.le_succ (k + 1)) (μ (Fin.last B))) ≤ shannonH (μ (Fin.last B)) :=
        shannonH_mapDist_le (projHom q (Nat.le_succ (k + 1))) (μ (Fin.last B))
      exact mul_nonneg (w.nonneg _) (by linarith)
    have hhead : ∑ i : Fin B, w i.castSucc *
          (shannonH (μ i.castSucc) - shannonH (projDist q (Nat.le_succ (k + 1)) (μ i.castSucc))) =
        (1 - (2 : ℝ)⁻¹ ^ B) * (shannonH (syrDist q (k + 1)) - shannonH (syrDist q k)) := by
      have hterm_i : ∀ i : Fin B,
          shannonH (μ i.castSucc) - shannonH (projDist q (Nat.le_succ (k + 1)) (μ i.castSucc)) =
            shannonH (syrDist q (k + 1)) - shannonH (syrDist q k) := by
        intro i
        have hμi : μ i.castSucc = mapDist (syrStepMap q (k + 1) ⟨i.1 + 1, Nat.succ_pos _⟩) (syrDist q (k + 1)) := by
          simp [μ, truncSyrComp]
        have h1 : shannonH (μ i.castSucc) = shannonH (syrDist q (k + 1)) := by
          rw [hμi]; exact shannonH_mapDist_injective (syrStepMap_injective hq _) _
        have hproj_i : projDist q (Nat.le_succ (k + 1)) (μ i.castSucc) =
            mapDist (syrStepMap q k ⟨i.1 + 1, Nat.succ_pos _⟩) (syrDist q k) := by
          rw [hμi, projDist, ← mapDist_comp]
          have hfun : (projHom q (Nat.le_succ (k + 1)) ∘ syrStepMap q (k + 1) ⟨i.1 + 1, Nat.succ_pos _⟩) =
              (syrStepMap q k ⟨i.1 + 1, Nat.succ_pos _⟩) ∘ (projHom q (Nat.le_succ k)) := by
            ext y; exact projHom_syrStepMap hq ⟨i.1 + 1, Nat.succ_pos _⟩ y
          rw [hfun, mapDist_comp]
          change mapDist _ (projDist q (Nat.le_succ k) (syrDist q (k + 1))) = _
          rw [projDist_syrDist hq (Nat.le_succ k)]
        have h2 : shannonH (projDist q (Nat.le_succ (k + 1)) (μ i.castSucc)) = shannonH (syrDist q k) := by
          rw [hproj_i]; exact shannonH_mapDist_injective (syrStepMap_injective hq _) _
        rw [h1, h2]
      simp_rw [hterm_i, ← Finset.sum_mul]
      congr 1
      change ∑ i : Fin B, (if i.1 < B then (2 : ℝ)⁻¹ ^ (i.1 + 1) else (2 : ℝ)⁻¹ ^ B) = 1 - (2 : ℝ)⁻¹ ^ B
      simp only [Fin.is_lt, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ)⁻¹ ^ (j + 1)) B, sum_range_invTwo_pow]
    linarith
  have htend : Filter.Tendsto
      (fun B : ℕ => (1 - (2 : ℝ)⁻¹ ^ B) * (shannonH (syrDist q (k + 1)) - shannonH (syrDist q k)))
      Filter.atTop (nhds (shannonH (syrDist q (k + 1)) - shannonH (syrDist q k))) := by
    have h0 : Filter.Tendsto (fun B : ℕ => (2 : ℝ)⁻¹ ^ B) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const
      (shannonH (syrDist q (k + 1)) - shannonH (syrDist q k))
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun B hB => hbound B hB⟩)

/-- General Cesàro convergence lemma for any sequence with monotone bounded increments. -/
theorem monotone_diff_cesaro {H : ℕ → ℝ} (hH0 : H 0 = 0)
    (hmono : Monotone fun m : ℕ => H (m + 1) - H m)
    {B : ℝ} (hB : ∀ m : ℕ, H (m + 1) - H m ≤ B) :
    let L := ⨆ m : ℕ, (H (m + 1) - H m)
    (∀ m : ℕ, H (m + 1) - H m ≤ L) ∧
    Filter.Tendsto (fun m : ℕ => H (m + 1) - H m) Filter.atTop (nhds L) ∧
    Filter.Tendsto (fun m : ℕ => H m / (m : ℝ)) Filter.atTop (nhds L) := by
  set Δ : ℕ → ℝ := fun m => H (m + 1) - H m
  set L : ℝ := ⨆ m : ℕ, Δ m
  have hbdd : BddAbove (Set.range Δ) := ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩
  have hleL : ∀ m : ℕ, Δ m ≤ L := fun m => le_ciSup hbdd m
  have htend_Δ : Filter.Tendsto Δ Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  refine ⟨hleL, htend_Δ, ?_⟩
  have hH_sum : ∀ m : ℕ, H m = ∑ i ∈ Finset.range m, Δ i := by
    intro m
    induction m with
    | zero => simp [hH0]
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; dsimp only [Δ]; ring
  have hH_le : ∀ m : ℕ, H m ≤ (m : ℝ) * L := by
    intro m
    rw [hH_sum m]
    calc ∑ i ∈ Finset.range m, Δ i
        ≤ ∑ _i ∈ Finset.range m, L := Finset.sum_le_sum fun i _ => hleL i
      _ = (m : ℝ) * L := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_Δ) (ε / 2) (by linarith)
  have hΔK : L - ε / 2 < Δ K := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  -- For `m > K`, `H m = H K + ∑_{i = K}^{m - 1} Δ i ≥ H K + (m - K) * Δ K`
  have hH_ge : ∀ m : ℕ, K ≤ m → H K + ((m - K : ℕ) : ℝ) * Δ K ≤ H m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hΔ : Δ K ≤ Δ m := hmono hm
      have hsub : ((m + 1 - K : ℕ) : ℝ) = ((m - K : ℕ) : ℝ) + 1 := by
        rw [Nat.sub_add_comm hm]; push_cast; rfl
      rw [hsub]
      dsimp only [Δ] at hΔ ⊢
      linarith
  -- Choose `N` large enough that `|(H K - K * Δ K) / m| < ε / 2` for all `m ≥ N`
  set C := |H K - (K : ℝ) * Δ K|
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (K + 1) N0, fun m hm => ?_⟩
  have hmK : K < m := lt_of_lt_of_le (Nat.lt_succ_self K) (le_trans (le_max_left _ _) hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmN0 : N0 ≤ m := le_trans (le_max_right _ _) hm
  have hupper : H m / (m : ℝ) ≤ L := by
    rw [div_le_iff₀ hm_pos]; linarith [hH_le m]
  have hlower : L - ε < H m / (m : ℝ) := by
    have hge := hH_ge m hmK.le
    rw [Nat.cast_sub hmK.le] at hge
    have hC_div : C / (m : ℝ) < ε / 2 := by
      have hm_gt : 2 * C / ε < (m : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hmN0)
      rw [div_lt_iff₀ hm_pos]
      have hmul := (div_lt_iff₀ hε).mp hm_gt
      linarith
    have h1 : -C ≤ H K - (K : ℝ) * Δ K := neg_abs_le _
    have h2 : (m : ℝ) * Δ K - C ≤ H m := by linarith
    have h3 : Δ K - C / (m : ℝ) ≤ H m / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, sub_mul, div_mul_cancel₀ _ hm_pos.ne']
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ## Section 4B: Fixed-Sum Block Disintegration, `fiberDist`, `avgFiberH`, `(1.6)`, `(1.7)`, & Typical-Set `ESC` -/

/-- Hockey-stick binomial identity: `∑_{k < m + 1} (a + k).choose a = (a + m + 1).choose (a + 1)`. -/
lemma sum_range_add_choose (a m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (a + k).choose a = (a + m + 1).choose (a + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (a + m + 1) a, add_comm]

/-- Finite set `𝒢_{L, S} = { u : Fin L → ℕ+ | S_L(u) = S }` of fixed-sum length-`L` positive words. -/
def fixedSumBlock (L S : ℕ) : Finset (Fin L → ℕ+) :=
  let emb : (Fin L → Fin S) ↪ (Fin L → ℕ+) :=
    ⟨fun f i => ⟨(f i).1 + 1, Nat.succ_pos _⟩, fun f g h => by
      ext i
      have hi := congrFun h i
      have hval : (f i).1 + 1 = (g i).1 + 1 := congrArg PNat.val hi
      omega⟩
  ((Finset.univ : Finset (Fin L → Fin S)).map emb).filter (fun u => wordTotalSum u = S)

lemma mem_fixedSumBlock {L S : ℕ} {u : Fin L → ℕ+} :
    u ∈ fixedSumBlock L S ↔ wordTotalSum u = S := by
  unfold fixedSumBlock
  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro hS
    refine ⟨?_, hS⟩
    have hlt : ∀ i : Fin L, (u i : ℕ) - 1 < S := by
      intro i
      have hle : (u i : ℕ) ≤ wordTotalSum u :=
        Finset.single_le_sum (f := fun j : Fin L => (u j : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hpos := (u i).pos
      omega
    refine ⟨fun i => ⟨(u i : ℕ) - 1, hlt i⟩, ?_⟩
    funext i
    exact PNat.eq (Nat.sub_add_cancel (u i).pos)

/-- Exact cardinality `|𝒢_{L, S}| = (S - 1).choose (L - 1)` for `1 ≤ L ≤ S`. -/
theorem card_fixedSumBlock : ∀ {L S : ℕ}, 1 ≤ L → L ≤ S →
    (fixedSumBlock L S).card = (S - 1).choose (L - 1)
  | 0, _, hL, _ => by omega
  | 1, S, _, hLS => by
    let c : Fin 1 → ℕ+ := fun _ => ⟨S, by omega⟩
    have hsing : fixedSumBlock 1 S = {c} := by
      ext u
      rw [mem_fixedSumBlock, Finset.mem_singleton]
      constructor
      · intro hS
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        have hu : wordTotalSum u = (u 0 : ℕ) := by simp [wordTotalSum]
        rw [hu] at hS
        exact PNat.eq hS
      · intro hu; subst hu; simp [c, wordTotalSum]
    rw [hsing, Finset.card_singleton]
    simp
  | L + 2, S, _, hLS => by
    set m := S - (L + 2)
    have hS_eq : S = (L + 2) + m := by omega
    -- Partition `fixedSumBlock (L + 2) S` by the last letter `b = u (Fin.last (L + 1)) ∈ [1, m + 1]`
    have hpart : (fixedSumBlock (L + 2) S).card =
        ∑ k ∈ Finset.range (m + 1), (fixedSumBlock (L + 1) (S - (m + 1 - k))).card := by
      let sig := (Finset.range (m + 1)).sigma fun k => fixedSumBlock (L + 1) (S - (m + 1 - k))
      have hcard_sig : sig.card = ∑ k ∈ Finset.range (m + 1), (fixedSumBlock (L + 1) (S - (m + 1 - k))).card :=
        Finset.card_sigma _ _
      rw [← hcard_sig]
      refine Finset.card_bij
        (fun u _ => ⟨m + 1 - (u (Fin.last (L + 1)) : ℕ), Fin.init u⟩) ?_ ?_ ?_
      · intro u hu
        have hSu : wordTotalSum u = S := mem_fixedSumBlock.mp hu
        have hinit_ge : L + 1 ≤ wordTotalSum (Fin.init u) := wordTotalSum_ge_len (Fin.init u)
        have hlast_pos : 1 ≤ (u (Fin.last (L + 1)) : ℕ) := (u (Fin.last (L + 1))).pos
        have hsucc := wordTotalSum_succ u
        have hlast_le : (u (Fin.last (L + 1)) : ℕ) ≤ m + 1 := by omega
        simp only [sig, Finset.mem_sigma, Finset.mem_range, mem_fixedSumBlock]
        exact ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have hSu₁ : wordTotalSum u₁ = S := mem_fixedSumBlock.mp hu₁
        have hSu₂ : wordTotalSum u₂ = S := mem_fixedSumBlock.mp hu₂
        have hinit1 : L + 1 ≤ wordTotalSum (Fin.init u₁) := wordTotalSum_ge_len _
        have hinit2 : L + 1 ≤ wordTotalSum (Fin.init u₂) := wordTotalSum_ge_len _
        have hsucc1 := wordTotalSum_succ u₁
        have hsucc2 := wordTotalSum_succ u₂
        have hfst : m + 1 - (u₁ (Fin.last (L + 1)) : ℕ) = m + 1 - (u₂ (Fin.last (L + 1)) : ℕ) :=
          congrArg Sigma.fst heq
        have hsnd : Fin.init u₁ = Fin.init u₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hlast : u₁ (Fin.last (L + 1)) = u₂ (Fin.last (L + 1)) := PNat.eq (by omega)
        funext i
        refine Fin.lastCases hlast (fun j => congrFun hsnd j) i
      · intro ⟨k, v⟩ hkv
        simp only [sig, Finset.mem_sigma, Finset.mem_range, mem_fixedSumBlock] at hkv
        let b : ℕ+ := ⟨m + 1 - k, by omega⟩
        let u : Fin (L + 2) → ℕ+ := Fin.snoc v b
        have hSu : wordTotalSum u = S := by
          have hs := wordTotalSum_succ u
          have hi : Fin.init u = v := by ext j; simp [u, Fin.init]
          have hl : u (Fin.last (L + 1)) = b := by simp [u]
          have hb_val : (b : ℕ) = m + 1 - k := rfl
          rw [hi, hl, hb_val, hkv.2] at hs
          omega
        refine ⟨u, mem_fixedSumBlock.mpr hSu, ?_⟩
        have hl : u (Fin.last (L + 1)) = b := by simp [u]
        have hi : Fin.init u = v := by ext j; simp [u, Fin.init]
        have hb_val : (b : ℕ) = m + 1 - k := rfl
        have hfst : m + 1 - (u (Fin.last (L + 1)) : ℕ) = k := by rw [hl, hb_val]; omega
        exact Sigma.ext hfst (heq_of_eq hi)
    rw [hpart]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (fixedSumBlock (L + 1) (S - (m + 1 - k))).card = (L + k).choose L := by
      intro k hk
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      rw [card_fixedSumBlock (by omega) (by omega)]
      congr 1; omega
    rw [Finset.sum_congr rfl hterm, sum_range_add_choose L m]
    congr 1; omega

lemma fixedSumBlock_nonempty {L S : ℕ} (hL : 1 ≤ L) (hLS : L ≤ S) :
    (fixedSumBlock L S).Nonempty := by
  rw [← Finset.card_pos, card_fixedSumBlock hL hLS]
  exact Nat.choose_pos (by omega)

/-- Product of fixed-sum block fibers for an `n`-tuple of block sums `Svec : Fin n → ℕ`. -/
abbrev FixedSumTuple (L n : ℕ) (Svec : Fin n → ℕ) :=
  (j : Fin n) → { u : Fin L → ℕ+ // u ∈ fixedSumBlock L (Svec j) }

lemma card_fixedSumTuple {L n : ℕ} (hL : 1 ≤ L) (Svec : Fin n → ℕ) (hS : ∀ j, L ≤ Svec j) :
    Fintype.card (FixedSumTuple L n Svec) = ∏ j : Fin n, (Svec j - 1).choose (L - 1) := by
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.card_coe, card_fixedSumBlock hL (hS j)]

lemma fixedSumTuple_nonempty {L n : ℕ} (hL : 1 ≤ L) (Svec : Fin n → ℕ) (hS : ∀ j, L ≤ Svec j) :
    Nonempty (FixedSumTuple L n Svec) :=
  ⟨fun j => ⟨(fixedSumBlock_nonempty hL (hS j)).choose, (fixedSumBlock_nonempty hL (hS j)).choose_spec⟩⟩

/-- Concatenate `n` blocks of length `L` into a single word of length `n * L`. -/
def concatBlocks {n L : ℕ} (hL : 1 ≤ L) (U : Fin n → Fin L → ℕ+) : Fin (n * L) → ℕ+ :=
  fun k => U ⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩ ⟨k.1 % L, Nat.mod_lt k.1 (by omega)⟩

/-- Split a word of length `n * L` into `n` blocks of length `L`. -/
def splitBlocks {n L : ℕ} (_hL : 1 ≤ L) (u : Fin (n * L) → ℕ+) : Fin n → Fin L → ℕ+ :=
  fun j i => u ⟨j.1 * L + i.1, by
    have h1 : j.1 + 1 ≤ n := j.2
    have h2 : (j.1 + 1) * L ≤ n * L := Nat.mul_le_mul_right L h1
    rw [Nat.add_mul, one_mul] at h2
    have h3 : i.1 < L := i.2
    omega⟩

/-- Exact equivalence `(Fin n → Fin L → ℕ+) ≃ (Fin (n * L) → ℕ+)`. -/
def blockEquiv (n L : ℕ) (hL : 1 ≤ L) : (Fin n → Fin L → ℕ+) ≃ (Fin (n * L) → ℕ+) where
  toFun := concatBlocks hL
  invFun := splitBlocks hL
  left_inv U := by
    ext j i
    dsimp only [concatBlocks, splitBlocks]
    congr 1
    · exact Fin.ext (by rw [Fin.val_mk, mul_comm j.1 L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt i.2, add_zero])
    · exact Fin.ext (by rw [Fin.val_mk, mul_comm j.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])
  right_inv u := by
    ext k
    dsimp only [concatBlocks, splitBlocks]
    congr 1
    exact Fin.ext (by rw [Fin.val_mk]; linarith [Nat.div_add_mod k.1 L])

lemma wordTotalSum_concatBlocks {n L : ℕ} (hL : 1 ≤ L) (U : Fin n → Fin L → ℕ+) :
    wordTotalSum (concatBlocks hL U) = ∑ j : Fin n, wordTotalSum (U j) := by
  unfold wordTotalSum
  let e : Fin n × Fin L ≃ Fin (n * L) :=
    { toFun := fun p => ⟨p.1.1 * L + p.2.1, by
        have h1 : (p.1.1 + 1) * L ≤ n * L := Nat.mul_le_mul_right L p.1.2
        rw [Nat.add_mul, one_mul] at h1; omega⟩
      invFun := fun k => (⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩,
                          ⟨k.1 % L, Nat.mod_lt k.1 (by omega)⟩)
      left_inv := fun ⟨j, i⟩ => by
        dsimp only
        exact Prod.ext
          (Fin.ext (by change (j.1 * L + i.1) / L = j.1; rw [mul_comm j.1 L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt i.2, add_zero]))
          (Fin.ext (by change (j.1 * L + i.1) % L = i.1; rw [mul_comm j.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]))
      right_inv := fun k => by
        dsimp only
        exact Fin.ext (by change k.1 / L * L + k.1 % L = k.1; linarith [Nat.div_add_mod k.1 L]) }
  trans ∑ p : Fin n × Fin L, (U p.1 p.2 : ℕ)
  · exact (Fintype.sum_equiv e (fun p => (U p.1 p.2 : ℕ)) (fun k => (concatBlocks hL U k : ℕ)) fun ⟨j, i⟩ => by
      dsimp only [e, concatBlocks]
      congr 1
      have h1 : (⟨(j.1 * L + i.1) / L, Nat.div_lt_of_lt_mul (by
          have := Nat.mul_le_mul_right L j.2; rw [Nat.succ_mul] at this; nlinarith [i.2])⟩ : Fin n) = j :=
        Fin.ext (by change (j.1 * L + i.1) / L = j.1; rw [mul_comm j.1 L, Nat.mul_add_div (by omega : 0 < L), Nat.div_eq_of_lt i.2, add_zero])
      have h2 : (⟨(j.1 * L + i.1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
        Fin.ext (by change (j.1 * L + i.1) % L = i.1; rw [mul_comm j.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2])
      exact congrArg (fun a => U a _) h1.symm |>.trans (congrArg (U _) h2.symm)).symm
  · exact Fintype.sum_prod_type fun p : Fin n × Fin L => (U p.1 p.2 : ℕ)

lemma concatBlocks_append {a b L : ℕ} (hL : 1 ≤ L)
    (U₁ : Fin a → Fin L → ℕ+) (U₂ : Fin b → Fin L → ℕ+) :
    concatBlocks hL (Fin.append U₁ U₂) =
      (Fin.append (concatBlocks hL U₁) (concatBlocks hL U₂)) ∘ Fin.cast (Nat.add_mul a b L) := by
  ext k
  dsimp only [Function.comp_apply, concatBlocks, Fin.cast]
  by_cases hlt : k.1 < a * L
  · have hdiv_lt : k.1 / L < a := Nat.div_lt_of_lt_mul (by linarith)
    have hidx : (⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩ : Fin (a + b)) =
        Fin.castAdd b ⟨k.1 / L, hdiv_lt⟩ := Fin.ext rfl
    have hk_eq : (⟨k.1, by rw [← Nat.add_mul]; exact k.2⟩ : Fin (a * L + b * L)) =
        Fin.castAdd (b * L) ⟨k.1, hlt⟩ := Fin.ext rfl
    rw [hidx, Fin.append_left, hk_eq, Fin.append_left]; rfl
  · have hge : a * L ≤ k.1 := Nat.le_of_not_lt hlt
    have hdiv_ge : a ≤ k.1 / L := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hge
    have hdiv_lt : k.1 / L - a < b := by
      have : k.1 / L < a + b := Nat.div_lt_of_lt_mul (by linarith [k.2])
      omega
    have hidx : (⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩ : Fin (a + b)) =
        Fin.natAdd a ⟨k.1 / L - a, hdiv_lt⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
    have hsub_lt : k.1 - a * L < b * L := by
      have hk : k.1 < a * L + b * L := by rw [← Nat.add_mul]; exact k.2
      omega
    have hk_eq : (⟨k.1, by rw [← Nat.add_mul]; exact k.2⟩ : Fin (a * L + b * L)) =
        Fin.natAdd (a * L) ⟨k.1 - a * L, hsub_lt⟩ := Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hidx, Fin.append_right, hk_eq, Fin.append_right]
    dsimp only [concatBlocks]
    congr 1
    · exact Fin.ext (by
        change k.1 / L - a = (k.1 - a * L) / L
        have h1 : k.1 = L * a + (k.1 - a * L) := by rw [mul_comm L a]; omega
        have h2 : k.1 / L = a + (k.1 - a * L) / L := by
          calc k.1 / L = (L * a + (k.1 - a * L)) / L := congrArg (· / L) h1
            _ = a + (k.1 - a * L) / L := Nat.mul_add_div (by omega : 0 < L) a (k.1 - a * L)
        omega)
    · exact Fin.ext (by
        change k.1 % L = (k.1 - a * L) % L
        have h1 : k.1 = L * a + (k.1 - a * L) := by rw [mul_comm L a]; omega
        calc k.1 % L = (L * a + (k.1 - a * L)) % L := congrArg (· % L) h1
          _ = (k.1 - a * L) % L := Nat.mul_add_mod L a (k.1 - a * L))

lemma wordResidue_concatBlocks_append {q N a b L : ℕ} (hN : Odd N) (hL : 1 ≤ L)
    (U₁ : Fin a → Fin L → ℕ+) (U₂ : Fin b → Fin L → ℕ+) :
    wordResidue q N (concatBlocks hL (Fin.append U₁ U₂)) =
      wordResidue q N (concatBlocks hL U₁) +
      (q : ZMod N) ^ (a * L) * (invTwo N) ^ (∑ j : Fin a, wordTotalSum (U₁ j)) *
        wordResidue q N (concatBlocks hL U₂) := by
  rw [concatBlocks_append hL U₁ U₂, wordResidue_cast q N (Nat.add_mul a b L).symm,
      wordResidue_append hN, wordTotalSum_concatBlocks hL U₁]

/-- Single-block Negative Binomial(L, 1/2) weight `P(S_L = S) = binom(S - 1, L - 1) * 2^{-S}`. -/
noncomputable def negBin1 (L S : ℕ) : ℝ :=
  if L ≤ S then ((S - 1).choose (L - 1) : ℝ) * (2 : ℝ)⁻¹ ^ S else 0

/-- Product Negative Binomial weight `∏_{j < n} P(S_L = Svec j)` on `Fin n → ℕ`. -/
noncomputable def negBinWeight (L n : ℕ) (Svec : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, negBin1 L (Svec j)

lemma negBin1_nonneg (L S : ℕ) : 0 ≤ negBin1 L S := by
  unfold negBin1; split_ifs <;> positivity

lemma negBinWeight_nonneg (L n : ℕ) (Svec : Fin n → ℕ) : 0 ≤ negBinWeight L n Svec :=
  Finset.prod_nonneg fun j _ => negBin1_nonneg L (Svec j)

/-- Exact fiber-summation identity for any nonneg function of `wordTotalSum` on `Fin L → ℕ+`. -/
lemma tsum_negBin1_mul_eq {L : ℕ} (hL : 1 ≤ L) (f : ℕ → ℝ) (_hf0 : ∀ S, 0 ≤ f S)
    (hsum : Summable (fun u : Fin L → ℕ+ => pnatWordWeight u * f (wordTotalSum u))) :
    Summable (fun S : ℕ => negBin1 L S * f S) ∧
    ∑' S : ℕ, negBin1 L S * f S = ∑' u : Fin L → ℕ+, pnatWordWeight u * f (wordTotalSum u) := by
  -- Biject `Fin L → ℕ+` with `Σ S : ℕ, { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S }`
  let e : (Σ S : ℕ, { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S }) ≃ (Fin L → ℕ+) :=
    { toFun := fun p => p.2.1
      invFun := fun u => ⟨wordTotalSum u, ⟨u, mem_fixedSumBlock.mpr rfl⟩⟩
      left_inv := fun ⟨S, ⟨u, hu⟩⟩ => by
        have hSu : wordTotalSum u = S := mem_fixedSumBlock.mp hu
        subst hSu; rfl
      right_inv := fun _ => rfl }
  have hs_sig : Summable (fun p : Σ S : ℕ, { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S } =>
      pnatWordWeight p.2.1 * f (wordTotalSum p.2.1)) :=
    e.summable_iff.mpr hsum
  have hfiber : ∀ S : ℕ,
      (∑' x : { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S },
        pnatWordWeight x.1 * f (wordTotalSum x.1)) = negBin1 L S * f S := by
    intro S
    rw [tsum_fintype]
    by_cases hLS : L ≤ S
    · have hterm : ∀ x : { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S },
          pnatWordWeight x.1 * f (wordTotalSum x.1) = (2 : ℝ)⁻¹ ^ S * f S := fun ⟨u, hu⟩ => by
        have hSu : wordTotalSum u = S := mem_fixedSumBlock.mp hu
        simp [pnatWordWeight, hSu]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_fixedSumBlock hL hLS, nsmul_eq_mul, negBin1, ite_eq_left hLS]
      ring
    · have hempty : IsEmpty { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S } :=
        ⟨fun ⟨u, hu⟩ => hLS (by have := wordTotalSum_ge_len u; have := mem_fixedSumBlock.mp hu; omega)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, negBin1, ite_eq_right hLS, zero_mul]
  have hs_S : Summable (fun S : ℕ => negBin1 L S * f S) := by
    have h1 := hs_sig.sigma
    have hfun : (fun S : ℕ => ∑' x : { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S },
        pnatWordWeight x.1 * f (wordTotalSum x.1)) = fun S => negBin1 L S * f S :=
      funext hfiber
    rwa [hfun] at h1
  refine ⟨hs_S, ?_⟩
  rw [← e.tsum_eq]
  change ∑' S : ℕ, negBin1 L S * f S =
    ∑' p : (Σ S : ℕ, { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S }),
      pnatWordWeight p.2.1 * f (wordTotalSum p.2.1)
  rw [hs_sig.tsum_sigma' (fun S => (hasSum_fintype _).summable)]
  exact (tsum_congr hfiber).symm

lemma summable_negBin1 {L : ℕ} (hL : 1 ≤ L) : Summable (negBin1 L) := by
  have h := (tsum_negBin1_mul_eq hL (fun _ => 1) (fun _ => zero_le_one)
    (by simpa using summable_pnatWordWeight L)).1
  simpa using h

lemma tsum_negBin1 {L : ℕ} (hL : 1 ≤ L) : ∑' S : ℕ, negBin1 L S = 1 := by
  have h := (tsum_negBin1_mul_eq hL (fun _ => 1) (fun _ => zero_le_one)
    (by simpa using summable_pnatWordWeight L)).2
  simpa [tsum_pnatWordWeight] using h

lemma negBinWeight_cons (L n : ℕ) (S₀ : ℕ) (Srest : Fin n → ℕ) :
    negBinWeight L (n + 1) (Fin.cons S₀ Srest) = negBin1 L S₀ * negBinWeight L n Srest := by
  unfold negBinWeight
  rw [Fin.prod_univ_succ]
  rfl

lemma negBinWeight_append (L a b : ℕ) (S₁ : Fin a → ℕ) (S₂ : Fin b → ℕ) :
    negBinWeight L (a + b) (Fin.append S₁ S₂) = negBinWeight L a S₁ * negBinWeight L b S₂ := by
  unfold negBinWeight
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- Non-dependent `Fin.cons` equivalence `ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ)`. -/
def natConsEquiv (n : ℕ) : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := Prod.ext (by simp) (by ext i; rfl)
  right_inv w := by ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i

/-- Non-dependent `Fin.append` equivalence `(Fin a → ℕ) × (Fin b → ℕ) ≃ (Fin (a + b) → ℕ)`. -/
def natAppendEquiv (a b : ℕ) : (Fin a → ℕ) × (Fin b → ℕ) ≃ (Fin (a + b) → ℕ) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  left_inv p := Prod.ext (by ext i; simp [Fin.append_left]) (by ext j; simp [Fin.append_right])
  right_inv w := by
    ext k; refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k

lemma summable_negBinWeight {L : ℕ} (hL : 1 ≤ L) : ∀ n : ℕ, Summable (negBinWeight L n)
  | 0 => (hasSum_fintype _).summable
  | n + 1 => by
    rw [← (natConsEquiv n).summable_iff]
    have hfun : (negBinWeight L (n + 1) ∘ ⇑(natConsEquiv n)) =
        fun p : ℕ × (Fin n → ℕ) => negBin1 L p.1 * negBinWeight L n p.2 := by
      ext ⟨S₀, Srest⟩; exact negBinWeight_cons L n S₀ Srest
    rw [hfun]
    exact summable_prod_mul (negBin1 L) (negBinWeight L n) (summable_negBin1 hL)
      (summable_negBinWeight hL n) (negBin1_nonneg L) (negBinWeight_nonneg L n)

lemma tsum_negBinWeight {L : ℕ} (hL : 1 ≤ L) : ∀ n : ℕ, ∑' Svec : Fin n → ℕ, negBinWeight L n Svec = 1
  | 0 => by rw [tsum_fintype]; simp [negBinWeight]
  | n + 1 => by
    rw [← (natConsEquiv n).tsum_eq]
    have hfun : (fun p : ℕ × (Fin n → ℕ) => negBinWeight L (n + 1) (natConsEquiv n p)) =
        fun p => negBin1 L p.1 * negBinWeight L n p.2 := by
      ext ⟨S₀, Srest⟩; exact negBinWeight_cons L n S₀ Srest
    have hprod := summable_prod_mul (negBin1 L) (negBinWeight L n) (summable_negBin1 hL)
      (summable_negBinWeight hL n) (negBin1_nonneg L) (negBinWeight_nonneg L n)
    rw [hfun, ← (summable_negBin1 hL).tsum_mul_tsum (summable_negBinWeight hL n) hprod,
        tsum_negBin1 hL, tsum_negBinWeight hL n, one_mul]

/-- Exact disintegration of `pnatWordWeight` sums over `Fin (n * L) → ℕ+` into fixed-sum block tuples. -/
theorem tsum_pnatWordWeight_disintegrate {L n : ℕ} (hL : 1 ≤ L)
    (F : (Fin (n * L) → ℕ+) → ℝ) (_hF0 : ∀ u, 0 ≤ F u)
    (hF_sum : Summable (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u)) :
    Summable (fun Svec : Fin n → ℕ =>
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) ∧
    (∑' Svec : Fin n → ℕ,
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) =
      ∑' u : Fin (n * L) → ℕ+, pnatWordWeight u * F u := by
  have hsig_eq : ∀ (S1 S2 : Fin n → ℕ) (U1 : FixedSumTuple L n S1) (U2 : FixedSumTuple L n S2),
      S1 = S2 → (∀ j, (U1 j).1 = (U2 j).1) →
      (⟨S1, U1⟩ : Σ S : Fin n → ℕ, FixedSumTuple L n S) = ⟨S2, U2⟩ := by
    rintro S1 _ U1 U2 rfl h
    congr 1
    funext j
    exact Subtype.ext (h j)
  let e1 : (Σ Svec : Fin n → ℕ, FixedSumTuple L n Svec) ≃ (Fin n → Fin L → ℕ+) :=
    { toFun := fun p j => (p.2 j).1
      invFun := fun U => ⟨fun j => wordTotalSum (U j), fun j => ⟨U j, mem_fixedSumBlock.mpr rfl⟩⟩
      left_inv := fun ⟨Svec, U⟩ =>
        hsig_eq _ Svec _ U (funext fun j => mem_fixedSumBlock.mp (U j).2) (fun _ => rfl)
      right_inv := fun _ => rfl }
  let e := e1.trans (blockEquiv n L hL)
  have hs_sig : Summable (fun p : Σ Svec : Fin n → ℕ, FixedSumTuple L n Svec =>
      pnatWordWeight (e p) * F (e p)) := by
    change Summable ((fun u => pnatWordWeight u * F u) ∘ ⇑e)
    exact e.summable_iff.mpr hF_sum
  have hfiber : ∀ Svec : Fin n → ℕ,
      (∑' U : FixedSumTuple L n Svec,
        pnatWordWeight (e ⟨Svec, U⟩) * F (e ⟨Svec, U⟩)) =
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0 := by
    intro Svec
    change (∑' U : FixedSumTuple L n Svec,
      pnatWordWeight (concatBlocks hL fun j => (U j).1) * F (concatBlocks hL fun j => (U j).1)) = _
    rw [tsum_fintype]
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [ite_eq_left hS]
      have hw : ∀ U : FixedSumTuple L n Svec,
          pnatWordWeight (concatBlocks hL fun j => (U j).1) = (2 : ℝ)⁻¹ ^ (∑ j : Fin n, Svec j) := by
        intro U
        unfold pnatWordWeight
        rw [wordTotalSum_concatBlocks hL]
        congr 1
        refine Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (U j).2
      simp_rw [hw, ← Finset.mul_sum]
      have hnb : negBinWeight L n Svec =
          (Fintype.card (FixedSumTuple L n Svec) : ℝ) * (2 : ℝ)⁻¹ ^ (∑ j : Fin n, Svec j) := by
        unfold negBinWeight negBin1
        have h1 : ∀ j : Fin n, (if L ≤ Svec j then ((Svec j - 1).choose (L - 1) : ℝ) * (2 : ℝ)⁻¹ ^ Svec j else 0) =
            ((Svec j - 1).choose (L - 1) : ℝ) * (2 : ℝ)⁻¹ ^ Svec j := fun j => ite_eq_left (hS j)
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, card_fixedSumTuple hL Svec hS, Nat.cast_prod]
      have hcard_ne : (Fintype.card (FixedSumTuple L n Svec) : ℝ) ≠ 0 := by
        have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hnb]
      field_simp [hcard_ne]
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS
      obtain ⟨j₀, hj₀⟩ := hS
      have hempty : IsEmpty (FixedSumTuple L n Svec) :=
        ⟨fun U => by
          have h1 := wordTotalSum_ge_len (U j₀).1
          have h2 := mem_fixedSumBlock.mp (U j₀).2
          omega⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
  have hs_S : Summable (fun Svec : Fin n → ℕ =>
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) := by
    have h1 := hs_sig.sigma
    have hfun : (fun Svec : Fin n → ℕ => ∑' U : FixedSumTuple L n Svec, pnatWordWeight (e ⟨Svec, U⟩) * F (e ⟨Svec, U⟩)) =
        fun Svec => negBinWeight L n Svec *
          if ∀ j : Fin n, L ≤ Svec j then
            (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
              ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
          else 0 := funext hfiber
    rwa [hfun] at h1
  refine ⟨hs_S, ?_⟩
  rw [← e.tsum_eq, hs_sig.tsum_sigma' (fun Svec => (hasSum_fintype _).summable)]
  exact (tsum_congr hfiber).symm

/-- General fixed-sum fiber distribution on `ZMod (p ^ M)` for `n` blocks of length `L`. -/
noncomputable def fiberDistMod (p r L n M : ℕ) [NeZero p] (hL : 1 ≤ L)
    (Svec : Fin n → ℕ) : ProbDist (ZMod (p ^ M)) :=
  if hS : ∀ j : Fin n, L ≤ Svec j then
    have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
    mapDist (fun U : FixedSumTuple L n Svec =>
      wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun j => (U j).1)) unifDist
  else
    pointDist 0

/-- Exact level-`n * L` fixed-sum block fiber distribution `fiberDist p r L n Svec : ProbDist (ZMod (p ^ (r * n * L)))`. -/
noncomputable def fiberDist (p r L n : ℕ) [NeZero p] (hL : 1 ≤ L)
    (Svec : Fin n → ℕ) : ProbDist (ZMod (p ^ (r * n * L))) :=
  fiberDistMod p r L n (r * n * L) hL Svec

lemma projDist_fiberDistMod {p r L n M₁ M₂ : ℕ} [NeZero p] (hp : Odd p) (hL : 1 ≤ L)
    (hM : M₁ ≤ M₂) (Svec : Fin n → ℕ) :
    projDist p hM (fiberDistMod p r L n M₂ hL Svec) = fiberDistMod p r L n M₁ hL Svec := by
  unfold fiberDistMod
  by_cases hS : ∀ j : Fin n, L ≤ Svec j
  · rw [dite_eq_left hS, dite_eq_left hS]
    have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
    unfold projDist
    rw [← mapDist_comp]
    congr 1; ext U
    exact castHom_wordResidue (Nat.pow_dvd_pow p hM) hp.pow hp.pow _
  · rw [dite_eq_right hS, dite_eq_right hS]
    ext y
    rw [projDist, mapDist_apply]
    rw [Finset.sum_eq_single (0 : ZMod (p ^ M₂))]
    · simp only [pointDist, map_zero, ↓reduceIte]
      by_cases hy : y = 0
      · simp [hy]
      · rw [ite_eq_right (Ne.symm hy), ite_eq_right hy]
    · intro x _ hne; simp [pointDist, hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma fiberDistMod_append_proj {p r L a b M : ℕ} [NeZero p] (hp : Odd p) (hL : 1 ≤ L)
    (hM : M ≤ a * (r * L)) (S₁ : Fin a → ℕ) (S₂ : Fin b → ℕ)
    (hS₁ : ∀ j : Fin a, L ≤ S₁ j) (hS₂ : ∀ j : Fin b, L ≤ S₂ j) :
    fiberDistMod p r L (a + b) M hL (Fin.append S₁ S₂) = fiberDistMod p r L a M hL S₁ := by
  have hS12 : ∀ j : Fin (a + b), L ≤ Fin.append S₁ S₂ j := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hS₁ i)
                 (fun i => by rw [Fin.append_right]; exact hS₂ i) j
  unfold fiberDistMod
  rw [dite_eq_left hS12, dite_eq_left hS₁]
  have : Nonempty (FixedSumTuple L a S₁) := fixedSumTuple_nonempty hL S₁ hS₁
  have : Nonempty (FixedSumTuple L b S₂) := fixedSumTuple_nonempty hL S₂ hS₂
  have : Nonempty (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) := fixedSumTuple_nonempty hL _ hS12
  -- Biject `FixedSumTuple L (a + b) (Fin.append S₁ S₂) ≃ FixedSumTuple L a S₁ × FixedSumTuple L b S₂`
  let e : FixedSumTuple L a S₁ × FixedSumTuple L b S₂ ≃ FixedSumTuple L (a + b) (Fin.append S₁ S₂) :=
    { toFun := fun ⟨U₁, U₂⟩ j => Fin.addCases
        (fun i => ⟨(U₁ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_left]; exact mem_fixedSumBlock.mp (U₁ i).2)⟩)
        (fun i => ⟨(U₂ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_right]; exact mem_fixedSumBlock.mp (U₂ i).2)⟩) j
      invFun := fun U =>
        (fun i => ⟨(U (Fin.castAdd b i)).1, mem_fixedSumBlock.mpr
            ((mem_fixedSumBlock.mp (U (Fin.castAdd b i)).2).trans (Fin.append_left S₁ S₂ i))⟩,
         fun i => ⟨(U (Fin.natAdd a i)).1, mem_fixedSumBlock.mpr
            ((mem_fixedSumBlock.mp (U (Fin.natAdd a i)).2).trans (Fin.append_right S₁ S₂ i))⟩)
      left_inv := fun ⟨U₁, U₂⟩ => Prod.ext
        (by ext i; simp [Fin.addCases_left])
        (by ext i; simp [Fin.addCases_right])
      right_inv := fun U => by
        funext j
        refine Fin.addCases (fun i => by simp [Fin.addCases_left]) (fun i => by simp [Fin.addCases_right]) j }
  have hunif_e : mapDist e (prodDist (unifDist (α := FixedSumTuple L a S₁))
      (unifDist (α := FixedSumTuple L b S₂))) = unifDist := by
    ext U
    rw [mapDist_equiv_apply]
    change (Fintype.card (FixedSumTuple L a S₁) : ℝ)⁻¹ * (Fintype.card (FixedSumTuple L b S₂) : ℝ)⁻¹ =
      (Fintype.card (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) : ℝ)⁻¹
    rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
  dsimp only
  rw [← hunif_e, ← mapDist_comp]
  have hconst : ∀ p_pair : FixedSumTuple L a S₁ × FixedSumTuple L b S₂,
      wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun j => (e p_pair j).1) =
        wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (p_pair.1 i).1) := by
    rintro ⟨U₁, U₂⟩
    have hfun : (fun j : Fin (a + b) => (e (U₁, U₂) j).1) =
        Fin.append (fun i => (U₁ i).1) (fun i => (U₂ i).1) := by
      ext j
      refine Fin.addCases
        (fun i => by simp [e, Fin.addCases_left, Fin.append_left])
        (fun i => by simp [e, Fin.addCases_right, Fin.append_right]) j
    rw [hfun, wordResidue_concatBlocks_append hp.pow hL]
    have hqpow : ((p ^ r : ℕ) : ZMod (p ^ M)) ^ (a * L) = 0 := by
      rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      have hexp : M ≤ r * (a * L) := by linarith
      exact Nat.pow_dvd_pow p hexp
    rw [hqpow, zero_mul, zero_mul, add_zero]
  have hcomp_fst : (fun p_pair : FixedSumTuple L a S₁ × FixedSumTuple L b S₂ =>
        wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun j => (e p_pair j).1)) =
      (fun U₁ : FixedSumTuple L a S₁ => wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (U₁ i).1)) ∘
        Prod.fst := funext hconst
  rw [show ((fun U : FixedSumTuple L (a + b) (Fin.append S₁ S₂) =>
        wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun j => (U j).1)) ∘ ⇑e) =
      (fun U₁ : FixedSumTuple L a S₁ => wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (U₁ i).1)) ∘
        Prod.fst from hcomp_fst, mapDist_comp]
  congr 1
  ext U₁
  rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single U₁]
  · simp only [prodDist, unifDist, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (FixedSumTuple L b S₂) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  · intro U₁' _ hne; refine Finset.sum_eq_zero fun U₂ _ => ite_eq_right hne
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Ring isomorphism `ZMod a ≃+* ZMod b` from a proof `a = b`. -/
def zmodRingEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h; exact RingEquiv.refl _

lemma zmodRingEquivOfEq_wordResidue {q a b m : ℕ} (h : a = b) (u : Fin m → ℕ+) :
    zmodRingEquivOfEq h (wordResidue q a u) = wordResidue q b u := by
  subst h; rfl

/-- Ring isomorphism `ZMod ((p ^ r) ^ (n * L)) ≃+* ZMod (p ^ (r * n * L))`. -/
def zmodPowMulEquiv (p r n L : ℕ) : ZMod ((p ^ r) ^ (n * L)) ≃+* ZMod (p ^ (r * n * L)) :=
  zmodRingEquivOfEq (by rw [← pow_mul, mul_assoc])

/-- **Exact Fixed-Sum Block Disintegration of `syrDist (p ^ r) (n * L)`:**
`mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L)) = ∑' Svec, negBinWeight L n Svec • fiberDist p r L n Svec`. -/
theorem syrDist_fixedSum_disintegration {p r L n : ℕ} [NeZero p] (_hp : Odd p) (hL : 1 ≤ L)
    (y : ZMod (p ^ (r * n * L))) :
    HasSum (fun Svec : Fin n → ℕ => negBinWeight L n Svec * fiberDist p r L n hL Svec y)
      (mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L)) y) := by
  have hcast_res : ∀ u : Fin (n * L) → ℕ+,
      zmodPowMulEquiv p r n L (wordResidue (p ^ r) ((p ^ r) ^ (n * L)) u) =
        wordResidue (p ^ r) (p ^ (r * n * L)) u := fun u =>
    zmodRingEquivOfEq_wordResidue _ u
  have hmap_val : mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L)) y =
      ∑' u : Fin (n * L) → ℕ+, if wordResidue (p ^ r) (p ^ (r * n * L)) u = y then pnatWordWeight u else 0 := by
    change mapDist (zmodPowMulEquiv p r n L).toEquiv (syrDist (p ^ r) (n * L)) y = _
    rw [mapDist_equiv_apply, syrDist_apply]
    refine tsum_congr fun u => ?_
    have hiff : wordResidue (p ^ r) ((p ^ r) ^ (n * L)) u = (zmodPowMulEquiv p r n L).toEquiv.symm y ↔
        wordResidue (p ^ r) (p ^ (r * n * L)) u = y := by
      rw [← hcast_res u]
      exact ⟨fun h => by rw [h]; exact (zmodPowMulEquiv p r n L).apply_symm_apply y,
             fun h => by rw [← h]; exact ((zmodPowMulEquiv p r n L).symm_apply_apply _).symm⟩
    by_cases h : wordResidue (p ^ r) (p ^ (r * n * L)) u = y
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  let F : (Fin (n * L) → ℕ+) → ℝ := fun u => if wordResidue (p ^ r) (p ^ (r * n * L)) u = y then 1 else 0
  have hF0 : ∀ u, 0 ≤ F u := fun u => by dsimp only [F]; split_ifs <;> norm_num
  have hF_sum : Summable (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) := by
    have heq : (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) =
        fun u => if wordResidue (p ^ r) (p ^ (r * n * L)) u = y then pnatWordWeight u else 0 := by
      ext u; dsimp only [F]; split_ifs <;> ring
    rw [heq]; exact summable_pnatWordWeight_ite (n * L) _
  have hdis := tsum_pnatWordWeight_disintegrate hL F hF0 hF_sum
  have hmatch : ∀ Svec : Fin n → ℕ,
      negBinWeight L n Svec * fiberDist p r L n hL Svec y =
      negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0 := by
    intro Svec
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [ite_eq_left hS]
      congr 1
      unfold fiberDist fiberDistMod
      rw [dite_eq_left hS, mapDist_apply]
      have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only [unifDist, F]
      split_ifs <;> ring
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS
      obtain ⟨j₀, hj₀⟩ := hS
      have hnb0 : negBinWeight L n Svec = 0 := by
        unfold negBinWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      rw [hnb0, zero_mul]
  have hfun_eq : (fun Svec : Fin n → ℕ => negBinWeight L n Svec * fiberDist p r L n hL Svec y) =
      fun Svec => negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0 := funext hmatch
  rw [hfun_eq]
  have htsum_eq : ∑' Svec : Fin n → ℕ, (negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) = mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L)) y := by
    rw [hdis.2, hmap_val]
    refine tsum_congr fun u => ?_
    dsimp only [F]; split_ifs <;> ring
  rw [← htsum_eq]
  exact hdis.1.hasSum

/-- Average fixed-sum block fiber entropy `H̄_M^{(L)} = E_{Svec}[H_M^{(p)}(μ_q^{Svec})]` at any
base-`p` digit precision `M : ℕ`. -/
noncomputable def avgFiberH (p r L M : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  ∑' Svec : Fin M → ℕ, negBinWeight L M Svec * shannonH (fiberDistMod p r L M M hL Svec)

/-- Average 1-block fiber entropy increment `ΔH̄_{t+1}^{(L)} = H̄_{(t+1)w}^{(L)} - H̄_{tw}^{(L)}`. -/
noncomputable def avgFiberInc (p r L t : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  avgFiberH p r L ((t + 1) * (r * L)) hL - avgFiberH p r L (t * (r * L)) hL

lemma summable_negBinWeight_mul_bounded {L n : ℕ} (hL : 1 ≤ L) (f : (Fin n → ℕ) → ℝ)
    (C : ℝ) (hf0 : ∀ Svec, 0 ≤ f Svec) (hfC : ∀ Svec, f Svec ≤ C) :
    Summable (fun Svec : Fin n → ℕ => negBinWeight L n Svec * f Svec) :=
  Summable.of_nonneg_of_le
    (fun Svec => mul_nonneg (negBinWeight_nonneg L n Svec) (hf0 Svec))
    (fun Svec => mul_le_mul_of_nonneg_left (hfC Svec) (negBinWeight_nonneg L n Svec))
    ((summable_negBinWeight hL n).mul_right C)

/-- `avgFiberH p r L M` can be computed using ANY block count `n` with `M ≤ n * (r * L)`. -/
theorem avgFiberH_eq_of_le {p r L M n : ℕ} [NeZero p] (hp : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (hM : M ≤ n * (r * L)) :
    avgFiberH p r L M hL =
      ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (fiberDistMod p r L n M hL Svec) := by
  have h1 : ∀ a b : ℕ, M ≤ a * (r * L) →
      (∑' Svec : Fin (a + b) → ℕ, negBinWeight L (a + b) Svec * shannonH (fiberDistMod p r L (a + b) M hL Svec)) =
      ∑' Svec : Fin a → ℕ, negBinWeight L a Svec * shannonH (fiberDistMod p r L a M hL Svec) := by
    intro a b ha
    rw [← (natAppendEquiv a b).tsum_eq]
    have hfun : (fun q : (Fin a → ℕ) × (Fin b → ℕ) =>
          negBinWeight L (a + b) (natAppendEquiv a b q) *
            shannonH (fiberDistMod p r L (a + b) M hL (natAppendEquiv a b q))) =
        fun q => (negBinWeight L a q.1 * shannonH (fiberDistMod p r L a M hL q.1)) *
          negBinWeight L b q.2 := by
      ext ⟨S₁, S₂⟩
      change negBinWeight L (a + b) (Fin.append S₁ S₂) *
          shannonH (fiberDistMod p r L (a + b) M hL (Fin.append S₁ S₂)) = _
      rw [negBinWeight_append]
      by_cases hS₁ : ∀ j : Fin a, L ≤ S₁ j
      · by_cases hS₂ : ∀ j : Fin b, L ≤ S₂ j
        · rw [fiberDistMod_append_proj hp hL ha S₁ S₂ hS₁ hS₂]; ring
        · push Not at hS₂; obtain ⟨j₀, hj₀⟩ := hS₂
          have h0 : negBinWeight L b S₂ = 0 := by
            unfold negBinWeight
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            unfold negBin1; exact ite_eq_right (by omega)
          simp [h0]
      · push Not at hS₁; obtain ⟨j₀, hj₀⟩ := hS₁
        have h0 : negBinWeight L a S₁ = 0 := by
          unfold negBinWeight
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [h0]
    have hs1 : Summable (fun S₁ : Fin a → ℕ => negBinWeight L a S₁ * shannonH (fiberDistMod p r L a M hL S₁)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ M)) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hprod := summable_prod_mul
      (fun S₁ : Fin a → ℕ => negBinWeight L a S₁ * shannonH (fiberDistMod p r L a M hL S₁))
      (negBinWeight L b) hs1 (summable_negBinWeight hL b)
      (fun S₁ => mul_nonneg (negBinWeight_nonneg L a S₁) (shannonH_nonneg _))
      (negBinWeight_nonneg L b)
    rw [hfun, ← hs1.tsum_mul_tsum (summable_negBinWeight hL b) hprod, tsum_negBinWeight hL b, mul_one]
  have hM_le_M : M ≤ M * (r * L) := Nat.le_mul_of_pos_right M (Nat.mul_pos hr hL)
  have hle_eq : ∀ {a b : ℕ} (hab : a ≤ b), M ≤ a * (r * L) →
      (∑' Svec : Fin b → ℕ, negBinWeight L b Svec * shannonH (fiberDistMod p r L b M hL Svec)) =
      ∑' Svec : Fin a → ℕ, negBinWeight L a Svec * shannonH (fiberDistMod p r L a M hL Svec) := by
    intro a b hab ha
    obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
    exact h1 a k ha
  unfold avgFiberH
  calc ∑' Svec : Fin M → ℕ, negBinWeight L M Svec * shannonH (fiberDistMod p r L M M hL Svec)
      = ∑' Svec : Fin (max M n) → ℕ, negBinWeight L (max M n) Svec * shannonH (fiberDistMod p r L (max M n) M hL Svec) :=
        (hle_eq (le_max_left M n) hM_le_M).symm
    _ = ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (fiberDistMod p r L n M hL Svec) :=
        hle_eq (le_max_right M n) hM

/-- Concavity bound: `avgFiberH p r L (n * (r * L)) ≤ shannonH (syrDist (p ^ r) (n * L))`. -/
theorem avgFiberH_le_shannonH_syrDist {p r L n : ℕ} [NeZero p] (hp : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    avgFiberH p r L (n * (r * L)) hL ≤ shannonH (syrDist (p ^ r) (n * L)) := by
  have heq_mul : n * (r * L) = r * n * L := by ring
  rw [avgFiberH_eq_of_le hp hr hL le_rfl]
  have hconc := shannonH_concave_tsum (negBinWeight L n) (fiberDist p r L n hL)
    (negBinWeight_nonneg L n)
    (by rw [← tsum_negBinWeight hL n]; exact (summable_negBinWeight hL n).hasSum)
    (mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L)))
    (fun y => syrDist_fixedSum_disintegration hp hL y)
  have hcast : ∀ Svec : Fin n → ℕ,
      shannonH (fiberDistMod p r L n (n * (r * L)) hL Svec) =
        shannonH (fiberDist p r L n hL Svec) := by
    intro Svec
    let e : ZMod (p ^ (n * (r * L))) ≃+* ZMod (p ^ (r * n * L)) :=
      zmodRingEquivOfEq (congrArg (p ^ ·) heq_mul)
    rw [← shannonH_mapDist_equiv e.toEquiv]
    congr 1
    unfold fiberDist fiberDistMod
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [dite_eq_left hS, dite_eq_left hS]; dsimp only
      rw [← mapDist_comp]
      congr 1; ext U
      exact zmodRingEquivOfEq_wordResidue (congrArg (p ^ ·) heq_mul) _
    · rw [dite_eq_right hS, dite_eq_right hS]
      ext y; rw [mapDist_equiv_apply]
      have h0 : e.symm y = 0 ↔ y = 0 := ⟨fun h => by rw [← e.apply_symm_apply y, h, map_zero],
        fun h => by rw [h, map_zero]⟩
      change (if e.symm y = 0 then (1 : ℝ) else 0) = if y = 0 then 1 else 0
      by_cases hy : y = 0
      · rw [ite_eq_left (h0.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt h0.mp hy), ite_eq_right hy]
  simp_rw [hcast]
  calc ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * shannonH (fiberDist p r L n hL Svec)
      ≤ shannonH (mapDist (zmodPowMulEquiv p r n L) (syrDist (p ^ r) (n * L))) := hconc.2
    _ = shannonH (syrDist (p ^ r) (n * L)) := shannonH_mapDist_equiv (zmodPowMulEquiv p r n L).toEquiv _

lemma avgFiberH_zero (p r L : ℕ) [NeZero p] (hL : 1 ≤ L) :
    avgFiberH p r L 0 hL = 0 := by
  unfold avgFiberH
  rw [tsum_fintype]
  refine Finset.sum_eq_zero fun Svec _ => ?_
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  rw [shannonH_subsingleton, mul_zero]

lemma avgFiberH_sub_le {p r L a b : ℕ} [NeZero p] (hp : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (hab : a ≤ b) :
    avgFiberH p r L b hL - avgFiberH p r L a hL ≤ ((b - a : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hb_le : b ≤ b * (r * L) := Nat.le_mul_of_pos_right b (Nat.mul_pos hr hL)
  have ha_le : a ≤ b * (r * L) := le_trans hab hb_le
  rw [avgFiberH_eq_of_le hp hr hL hb_le, avgFiberH_eq_of_le hp hr hL ha_le]
  have hs_b := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin b → ℕ => shannonH (fiberDistMod p r L b b hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ b)) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_a := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin b → ℕ => shannonH (fiberDistMod p r L b a hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ a)) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  rw [← hs_b.tsum_sub hs_a]
  have hle : ∀ Svec : Fin b → ℕ,
      negBinWeight L b Svec * shannonH (fiberDistMod p r L b b hL Svec) -
        negBinWeight L b Svec * shannonH (fiberDistMod p r L b a hL Svec) ≤
      negBinWeight L b Svec * (((b - a : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    intro Svec
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (negBinWeight_nonneg L b Svec)
    have hproj : projDist p hab (fiberDistMod p r L b b hL Svec) = fiberDistMod p r L b a hL Svec :=
      projDist_fiberDistMod hp hL hab Svec
    rw [← hproj]
    have h1 := shannonH_projDist_le_add (p := p) hab le_rfl (fiberDistMod p r L b b hL Svec)
    rwa [projDist_id] at h1
  calc ∑' Svec : Fin b → ℕ,
        (negBinWeight L b Svec * shannonH (fiberDistMod p r L b b hL Svec) -
         negBinWeight L b Svec * shannonH (fiberDistMod p r L b a hL Svec))
      ≤ ∑' Svec : Fin b → ℕ, negBinWeight L b Svec * (((b - a : ℕ) : ℝ) * Real.log (p : ℝ)) :=
        (hs_b.sub hs_a).tsum_le_tsum hle ((summable_negBinWeight hL b).mul_right _)
    _ = ((b - a : ℕ) : ℝ) * Real.log (p : ℝ) := by
        rw [tsum_mul_right, tsum_negBinWeight hL b, one_mul]

/-- Exact monotonicity of average 1-block fiber increments `avgFiberInc p r L t ≤ avgFiberInc p r L (t + 1)`. -/
theorem avgFiberInc_mono {p r L t : ℕ} [NeZero p] (hp : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    avgFiberInc p r L t hL ≤ avgFiberInc p r L (t + 1) hL := by
  set w := r * L
  unfold avgFiberInc
  conv_rhs =>
    rw [avgFiberH_eq_of_le hp hr hL (show (t + 2) * w ≤ (t + 2) * w from le_rfl),
        avgFiberH_eq_of_le hp hr hL (show (t + 1) * w ≤ (t + 2) * w from Nat.mul_le_mul_right w (by omega))]
  conv_lhs =>
    rw [avgFiberH_eq_of_le hp hr hL (show (t + 1) * w ≤ (t + 1) * w from le_rfl),
        avgFiberH_eq_of_le hp hr hL (show t * w ≤ (t + 1) * w from Nat.mul_le_mul_right w (by omega))]
  have hs_t2 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 2) → ℕ => shannonH (fiberDistMod p r L (t + 2) ((t + 2) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 2) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t1' := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 2) → ℕ => shannonH (fiberDistMod p r L (t + 2) ((t + 1) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 1) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t1 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 1) → ℕ => shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ ((t + 1) * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_t0 := summable_negBinWeight_mul_bounded hL
    (fun Svec : Fin (t + 1) → ℕ => shannonH (fiberDistMod p r L (t + 1) (t * w) hL Svec))
    (Real.log (Fintype.card (ZMod (p ^ (t * w))) : ℝ))
    (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  rw [← hs_t2.tsum_sub hs_t1', ← hs_t1.tsum_sub hs_t0]
  -- Peel off the first coordinate `S₀` via `natConsEquiv (t + 1)`
  rw [← (natConsEquiv (t + 1)).tsum_eq]
  -- Pointwise inequality for every `(S₀, Srest)`
  have hpt : ∀ (S₀ : ℕ) (Srest : Fin (t + 1) → ℕ), L ≤ S₀ → (∀ j, L ≤ Srest j) →
      shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest) -
        shannonH (fiberDistMod p r L (t + 1) (t * w) hL Srest) ≤
      shannonH (fiberDistMod p r L (t + 2) ((t + 2) * w) hL (Fin.cons S₀ Srest)) -
        shannonH (fiberDistMod p r L (t + 2) ((t + 1) * w) hL (Fin.cons S₀ Srest)) := by
    intro S₀ Srest hS₀ hSrest
    have hSall : ∀ j : Fin (t + 2), L ≤ (Fin.cons S₀ Srest : Fin (t + 2) → ℕ) j := fun j =>
      Fin.cases hS₀ (fun i => hSrest i) j
    have : Nonempty { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S₀ } :=
      ⟨⟨(fixedSumBlock_nonempty hL hS₀).choose, (fixedSumBlock_nonempty hL hS₀).choose_spec⟩⟩
    have : Nonempty (FixedSumTuple L (t + 1) Srest) := fixedSumTuple_nonempty hL Srest hSrest
    have : Nonempty (FixedSumTuple L (t + 2) (Fin.cons S₀ Srest)) := fixedSumTuple_nonempty hL _ hSall
    let B0 := { u : Fin L → ℕ+ // u ∈ fixedSumBlock L S₀ }
    let T1 := FixedSumTuple L (t + 1) Srest
    let e : B0 × T1 ≃ FixedSumTuple L (t + 2) (Fin.cons S₀ Srest) :=
      { toFun := fun ⟨u₀, U⟩ j => Fin.cases ⟨u₀.1, by simp [u₀.2]⟩ (fun i => ⟨(U i).1, by simp [(U i).2]⟩) j
        invFun := fun W =>
          (⟨(W 0).1, by have := (W 0).2; simpa using this⟩,
           fun i => ⟨(W i.succ).1, by have := (W i.succ).2; simpa using this⟩)
        left_inv := fun ⟨u₀, U⟩ => Prod.ext (by ext i; rfl) (by ext j i; rfl)
        right_inv := fun W => by funext j; refine Fin.cases rfl (fun i => rfl) j }
    let σ_prod : ProbDist (B0 × T1) := prodDist unifDist unifDist
    let fZ : B0 × T1 → ZMod (p ^ ((t + 2) * w)) :=
      fun p_pair => wordResidue (p ^ r) (p ^ ((t + 2) * w)) (concatBlocks hL fun j => (e p_pair j).1)
    let hproj : ZMod (p ^ ((t + 2) * w)) → ZMod (p ^ ((t + 1) * w)) :=
      projHom p (Nat.mul_le_mul_right w (by omega))
    have hmap_Z : mapDist fZ σ_prod = fiberDistMod p r L (t + 2) ((t + 2) * w) hL (Fin.cons S₀ Srest) := by
      unfold fiberDistMod
      rw [dite_eq_left hSall]; dsimp only
      have hunif : mapDist e σ_prod = unifDist := by
        ext W; rw [mapDist_equiv_apply]
        change (Fintype.card B0 : ℝ)⁻¹ * (Fintype.card T1 : ℝ)⁻¹ =
          (Fintype.card (FixedSumTuple L (t + 2) (Fin.cons S₀ Srest)) : ℝ)⁻¹
        rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
      rw [← hunif, ← mapDist_comp]; rfl
    have hmap_hZ : mapDist (hproj ∘ fZ) σ_prod = fiberDistMod p r L (t + 2) ((t + 1) * w) hL (Fin.cons S₀ Srest) := by
      rw [mapDist_comp, hmap_Z]
      exact projDist_fiberDistMod hp hL (Nat.mul_le_mul_right w (by omega)) _
    have hineq := shannonH_sub_ge_cond_pair σ_prod fZ hproj Prod.fst
    rw [hmap_Z, hmap_hZ] at hineq
    -- Now express `(fZ (u₀, U), u₀)` as an injective image of `(Y_top U, u₀)`!
    let Y_top : T1 → ZMod (p ^ ((t + 1) * w)) :=
      fun U => wordResidue (p ^ r) (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (U j).1)
    let Y_bot : T1 → ZMod (p ^ (t * w)) :=
      fun U => wordResidue (p ^ r) (p ^ (t * w)) (concatBlocks hL fun j => (U j).1)
    -- Algebraic formula: for any `M = k * w + w`, `fZ` lifts `(u₀, Y)` injectively
    have hcons_eq : ∀ (u₀ : B0) (U : T1) (m : ℕ),
        wordResidue (p ^ r) (p ^ ((m + 1) * w)) (concatBlocks hL fun j => (e (u₀, U) j).1) =
          wordResidue (p ^ r) (p ^ ((m + 1) * w)) u₀.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
            ((wordResidue (p ^ r) (p ^ (m * w)) (concatBlocks hL fun j => (U j).1)).val : ZMod (p ^ ((m + 1) * w))) := by
      intro u₀ U m
      -- Rewrite `Fin.cons` as `Fin.append` of length `1` and length `t + 1`
      let U0 : Fin 1 → Fin L → ℕ+ := fun _ => u₀.1
      have hfun_app : (fun j : Fin (t + 2) => (e (u₀, U) j).1) =
          (Fin.append U0 (fun j => (U j).1)) ∘ Fin.cast (by omega : t + 2 = 1 + (t + 1)) := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · have h0 : Fin.cast (by omega : t + 2 = 1 + (t + 1)) (0 : Fin (t + 2)) = Fin.castAdd (t + 1) (0 : Fin 1) :=
            Fin.ext rfl
          simp only [Function.comp_apply, h0, Fin.append_left, U0]
          rfl
        · have hcast : Fin.cast (by omega : t + 2 = 1 + (t + 1)) i.succ = Fin.natAdd 1 i :=
            Fin.ext (by simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega)
          simp only [Function.comp_apply, hcast, Fin.append_right]
          rfl
      have hconcat_cast : concatBlocks hL (fun j : Fin (t + 2) => (e (u₀, U) j).1) =
          (concatBlocks hL (Fin.append U0 (fun j => (U j).1))) ∘ Fin.cast (by ring : (t + 2) * L = (1 + (t + 1)) * L) := by
        funext k
        simp only [Function.comp_apply, concatBlocks]
        have h1 := congrFun hfun_app ⟨k.1 / L, Nat.div_lt_of_lt_mul (by linarith [k.2, mul_comm (t + 2) L])⟩
        simp only [Function.comp_apply] at h1
        rw [h1]
        exact congrArg (fun a => Fin.append U0 (fun j => (U j).1) a ⟨k.1 % L, Nat.mod_lt _ (by omega)⟩)
          (Fin.ext rfl)
      rw [hconcat_cast, wordResidue_cast (p ^ r) (p ^ ((m + 1) * w)) (by ring : (1 + (t + 1)) * L = (t + 2) * L),
          wordResidue_concatBlocks_append hp.pow hL]
      have hU0_concat : concatBlocks hL U0 = u₀.1 ∘ Fin.cast (one_mul L) := by
        funext k
        simp only [Function.comp_apply, concatBlocks, U0]
        exact congrArg u₀.1 (Fin.ext (by change k.1 % L = k.1; exact Nat.mod_eq_of_lt (by simpa using k.2)))
      have hU0_res : wordResidue (p ^ r) (p ^ ((m + 1) * w)) (concatBlocks hL U0) =
          wordResidue (p ^ r) (p ^ ((m + 1) * w)) u₀.1 := by
        rw [hU0_concat, wordResidue_cast (p ^ r) (p ^ ((m + 1) * w)) (one_mul L).symm]
      have hU0_sum : (∑ j : Fin 1, wordTotalSum (U0 j)) = S₀ := by
        simp [U0, mem_fixedSumBlock.mp u₀.2]
      have hpow_q : ((p ^ r : ℕ) : ZMod (p ^ ((m + 1) * w))) ^ (1 * L) = (p : ZMod (p ^ ((m + 1) * w))) ^ w := by
        rw [one_mul, Nat.cast_pow, ← pow_mul]
      rw [hU0_res, hU0_sum, hpow_q]
      congr 1
      -- Show `p^w * z = p^w * (proj_{m*w} z).val` in `ZMod (p^((m+1)*w))`
      set z := wordResidue (p ^ r) (p ^ ((m + 1) * w)) (concatBlocks hL fun j => (U j).1)
      have hproj_z : projHom p (Nat.mul_le_mul_right w (Nat.le_succ m)) z =
          wordResidue (p ^ r) (p ^ (m * w)) (concatBlocks hL fun j => (U j).1) :=
        castHom_wordResidue (Nat.pow_dvd_pow p (Nat.mul_le_mul_right w (Nat.le_succ m))) hp.pow hp.pow _
      have hval_z : (wordResidue (p ^ r) (p ^ (m * w)) (concatBlocks hL fun j => (U j).1)).val = z.val % p ^ (m * w) := by
        rw [← hproj_z]; exact projHom_val (Nat.mul_le_mul_right w (Nat.le_succ m)) z
      rw [hval_z]
      have hdiv : z.val = (z.val / p ^ (m * w)) * p ^ (m * w) + z.val % p ^ (m * w) :=
        (Nat.div_add_mod' z.val (p ^ (m * w))).symm
      have hz_eq : (z.val : ZMod (p ^ ((m + 1) * w))) = z := ZMod.natCast_zmod_val z
      have hpw_kill : (p : ZMod (p ^ ((m + 1) * w))) ^ w * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w) = 0 := by
        rw [← pow_add, show w + m * w = (m + 1) * w by ring, ← Nat.cast_pow, ZMod.natCast_self]
      conv_lhs => rw [← hz_eq, hdiv]
      push_cast
      calc (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
            (((z.val / p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w) +
             ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))))
          = ((z.val / p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
              ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (p : ZMod (p ^ ((m + 1) * w))) ^ (m * w)) +
            (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
              ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) := by ring
        _ = (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
              ((z.val % p ^ (m * w) : ℕ) : ZMod (p ^ ((m + 1) * w))) := by rw [hpw_kill, mul_zero, zero_add]
    -- Helper: the lift map `(y, u₀) ↦ (x₀(u₀) + p^w * 2^{-S₀} * y.val, u₀)` is injective
    have hlift_inj : ∀ m : ℕ,
        Function.Injective (fun q : ZMod (p ^ (m * w)) × B0 =>
          (wordResidue (p ^ r) (p ^ ((m + 1) * w)) q.2.1 +
            (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ *
              (q.1.val : ZMod (p ^ ((m + 1) * w))), q.2)) := by
      intro m ⟨y₁, u₁⟩ ⟨y₂, u₂⟩ h
      have hu : u₁ = u₂ := congrArg Prod.snd h
      subst hu
      have hfst : wordResidue (p ^ r) (p ^ ((m + 1) * w)) u₁.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ * (y₁.val : ZMod (p ^ ((m + 1) * w))) =
          wordResidue (p ^ r) (p ^ ((m + 1) * w)) u₁.1 +
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ * (y₂.val : ZMod (p ^ ((m + 1) * w))) :=
        congrArg Prod.fst h
      have h1 := add_left_cancel hfst
      have h2 := congrArg (fun z : ZMod (p ^ ((m + 1) * w)) => (2 : ZMod (p ^ ((m + 1) * w))) ^ S₀ * z) h1
      have h3 : (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y₁.val : ZMod (p ^ ((m + 1) * w))) =
          (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y₂.val : ZMod (p ^ ((m + 1) * w))) := by
        have hrew : ∀ y : ZMod (p ^ (m * w)),
            (2 : ZMod (p ^ ((m + 1) * w))) ^ S₀ *
              ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ * (y.val : ZMod (p ^ ((m + 1) * w)))) =
            (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w))) := fun y => by
          calc (2 : ZMod (p ^ ((m + 1) * w))) ^ S₀ *
                ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (invTwo (p ^ ((m + 1) * w))) ^ S₀ * (y.val : ZMod (p ^ ((m + 1) * w))))
              = ((2 : ZMod (p ^ ((m + 1) * w))) ^ S₀ * (invTwo (p ^ ((m + 1) * w))) ^ S₀) *
                ((p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w)))) := by ring
            _ = (p : ZMod (p ^ ((m + 1) * w))) ^ w * (y.val : ZMod (p ^ ((m + 1) * w))) := by
                rw [pow_two_mul_pow_invTwo hp.pow, one_mul]
        rwa [hrew y₁, hrew y₂] at h2
      have h4 : ((p ^ w * y₁.val : ℕ) : ZMod (p ^ ((m + 1) * w))) =
          ((p ^ w * y₂.val : ℕ) : ZMod (p ^ ((m + 1) * w))) := by push_cast; exact h3
      have hp_pos : 0 < p := hp.pos
      have hpow_eq : p ^ ((m + 1) * w) = p ^ w * p ^ (m * w) := by
        rw [← pow_add]; congr 1; ring
      have hlt1 : p ^ w * y₁.val < p ^ ((m + 1) * w) := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₁) (pow_pos hp_pos w)
      have hlt2 : p ^ w * y₂.val < p ^ ((m + 1) * w) := by
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₂) (pow_pos hp_pos w)
      have hval := congrArg ZMod.val h4
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      exact Prod.ext (ZMod.val_injective (p ^ (m * w)) (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos w) hval)) rfl
    -- Compute `shannonH (mapDist (fun q => (fZ q, q.1)) σ_prod)`
    have hH_top : shannonH (mapDist (fun q : B0 × T1 => (fZ q, q.1)) σ_prod) =
        shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest) + shannonH (unifDist (α := B0)) := by
      let φ : ZMod (p ^ ((t + 1) * w)) × B0 → ZMod (p ^ ((t + 2) * w)) × B0 :=
        fun q => (wordResidue (p ^ r) (p ^ ((t + 2) * w)) q.2.1 +
          (p : ZMod (p ^ ((t + 2) * w))) ^ w * (invTwo (p ^ ((t + 2) * w))) ^ S₀ *
            (q.1.val : ZMod (p ^ ((t + 2) * w))), q.2)
      have hcomp : (fun q : B0 × T1 => (fZ q, q.1)) = φ ∘ (fun q : B0 × T1 => (Y_top q.2, q.1)) := by
        funext ⟨u₀, U⟩; exact Prod.ext (hcons_eq u₀ U (t + 1)) rfl
      rw [hcomp, mapDist_comp, shannonH_mapDist_injective (hlift_inj (t + 1))]
      have hprod_eq : mapDist (fun q : B0 × T1 => (Y_top q.2, q.1)) σ_prod =
          prodDist (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest) (unifDist (α := B0)) := by
        ext ⟨y, u₀⟩
        rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
        · unfold fiberDistMod
          rw [dite_eq_left hSrest]
          simp only [prodDist, mapDist_apply, Prod.mk.injEq, and_true, σ_prod, Y_top]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => by
            by_cases h : wordResidue (p ^ r) (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (U j).1) = y <;>
            simp [h, mul_comm]
        · intro u₀' _ hne
          refine Finset.sum_eq_zero fun U _ => ite_eq_right fun heq => hne (congrArg Prod.snd heq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hprod_eq, shannonH_prodDist]
    have hH_bot : shannonH (mapDist (fun q : B0 × T1 => (hproj (fZ q), q.1)) σ_prod) =
        shannonH (fiberDistMod p r L (t + 1) (t * w) hL Srest) + shannonH (unifDist (α := B0)) := by
      let φ : ZMod (p ^ (t * w)) × B0 → ZMod (p ^ ((t + 1) * w)) × B0 :=
        fun q => (wordResidue (p ^ r) (p ^ ((t + 1) * w)) q.2.1 +
          (p : ZMod (p ^ ((t + 1) * w))) ^ w * (invTwo (p ^ ((t + 1) * w))) ^ S₀ *
            (q.1.val : ZMod (p ^ ((t + 1) * w))), q.2)
      have hcomp : (fun q : B0 × T1 => (hproj (fZ q), q.1)) = φ ∘ (fun q : B0 × T1 => (Y_bot q.2, q.1)) := by
        funext ⟨u₀, U⟩
        have hf : hproj (fZ (u₀, U)) =
            wordResidue (p ^ r) (p ^ ((t + 1) * w)) (concatBlocks hL fun j => (e (u₀, U) j).1) :=
          castHom_wordResidue (Nat.pow_dvd_pow p (Nat.mul_le_mul_right w (by omega))) hp.pow hp.pow _
        exact Prod.ext (hf.trans (hcons_eq u₀ U t)) rfl
      rw [hcomp, mapDist_comp, shannonH_mapDist_injective (hlift_inj t)]
      have hprod_eq : mapDist (fun q : B0 × T1 => (Y_bot q.2, q.1)) σ_prod =
          prodDist (fiberDistMod p r L (t + 1) (t * w) hL Srest) (unifDist (α := B0)) := by
        ext ⟨y, u₀⟩
        rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
        · unfold fiberDistMod
          rw [dite_eq_left hSrest]
          simp only [prodDist, mapDist_apply, Prod.mk.injEq, and_true, σ_prod, Y_bot]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun U _ => by
            by_cases h : wordResidue (p ^ r) (p ^ (t * w)) (concatBlocks hL fun j => (U j).1) = y <;>
            simp [h, mul_comm]
        · intro u₀' _ hne
          refine Finset.sum_eq_zero fun U _ => ite_eq_right fun heq => hne (congrArg Prod.snd heq)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hprod_eq, shannonH_prodDist]
    linarith
  -- Integrate `hpt` over `(S₀, Srest)`
  have hle_prod : ∀ q : ℕ × (Fin (t + 1) → ℕ),
      negBin1 L q.1 * (negBinWeight L (t + 1) q.2 * shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL q.2) -
        negBinWeight L (t + 1) q.2 * shannonH (fiberDistMod p r L (t + 1) (t * w) hL q.2)) ≤
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q) * shannonH (fiberDistMod p r L (t + 2) ((t + 2) * w) hL (natConsEquiv (t + 1) q)) -
        negBinWeight L (t + 2) (natConsEquiv (t + 1) q) * shannonH (fiberDistMod p r L (t + 2) ((t + 1) * w) hL (natConsEquiv (t + 1) q)) := by
    rintro ⟨S₀, Srest⟩
    have hcons_id : natConsEquiv (t + 1) (S₀, Srest) = Fin.cons S₀ Srest := rfl
    rw [hcons_id, negBinWeight_cons]
    by_cases hS₀ : L ≤ S₀
    · by_cases hSrest : ∀ j : Fin (t + 1), L ≤ Srest j
      · have h1 := hpt S₀ Srest hS₀ hSrest
        have hnb : 0 ≤ negBin1 L S₀ * negBinWeight L (t + 1) Srest :=
          mul_nonneg (negBin1_nonneg L S₀) (negBinWeight_nonneg L (t + 1) Srest)
        have hmul := mul_le_mul_of_nonneg_left h1 hnb
        linarith
      · push Not at hSrest; obtain ⟨j₀, hj₀⟩ := hSrest
        have h0 : negBinWeight L (t + 1) Srest = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [h0]
    · have h0 : negBin1 L S₀ = 0 := by unfold negBin1; exact ite_eq_right hS₀
      simp [h0]
  let g_rest : (Fin (t + 1) → ℕ) → ℝ := fun Srest =>
    negBinWeight L (t + 1) Srest * shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest) -
      negBinWeight L (t + 1) Srest * shannonH (fiberDistMod p r L (t + 1) (t * w) hL Srest)
  have hnonneg : ∀ Srest : Fin (t + 1) → ℕ, 0 ≤ g_rest Srest := by
    intro Srest
    dsimp only [g_rest]
    rw [← mul_sub]
    refine mul_nonneg (negBinWeight_nonneg L (t + 1) Srest) ?_
    have hproj := projDist_fiberDistMod (r := r) hp hL (Nat.mul_le_mul_right w (Nat.le_succ t)) Srest
    rw [← hproj]
    have hle : shannonH (projDist p (Nat.mul_le_mul_right w (Nat.le_succ t))
        (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest)) ≤
        shannonH (fiberDistMod p r L (t + 1) ((t + 1) * w) hL Srest) :=
      shannonH_mapDist_le _ _
    linarith
  have hs_g : Summable g_rest := hs_t1.sub hs_t0
  have hs_lhs : Summable (fun q : ℕ × (Fin (t + 1) → ℕ) => negBin1 L q.1 * g_rest q.2) :=
    summable_prod_mul (negBin1 L) g_rest (summable_negBin1 hL) hs_g (negBin1_nonneg L) hnonneg
  have hs_rhs : Summable (fun q : ℕ × (Fin (t + 1) → ℕ) =>
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q) *
        shannonH (fiberDistMod p r L (t + 2) ((t + 2) * w) hL (natConsEquiv (t + 1) q)) -
      negBinWeight L (t + 2) (natConsEquiv (t + 1) q) *
        shannonH (fiberDistMod p r L (t + 2) ((t + 1) * w) hL (natConsEquiv (t + 1) q))) := by
    change Summable ((fun Svec : Fin (t + 2) → ℕ =>
      negBinWeight L (t + 2) Svec * shannonH (fiberDistMod p r L (t + 2) ((t + 2) * w) hL Svec) -
      negBinWeight L (t + 2) Svec * shannonH (fiberDistMod p r L (t + 2) ((t + 1) * w) hL Svec)) ∘
        ⇑(natConsEquiv (t + 1)))
    exact (natConsEquiv (t + 1)).summable_iff.mpr (hs_t2.sub hs_t1')
  have hprod_val : ∑' q : ℕ × (Fin (t + 1) → ℕ), negBin1 L q.1 * g_rest q.2 = ∑' Srest : Fin (t + 1) → ℕ, g_rest Srest := by
    rw [← (summable_negBin1 hL).tsum_mul_tsum hs_g hs_lhs, tsum_negBin1 hL, one_mul]
  change ∑' Srest : Fin (t + 1) → ℕ, g_rest Srest ≤ _
  rw [← hprod_val]
  exact hs_lhs.tsum_le_tsum hle_prod hs_rhs

/-- Asymptotic block fiber entropy rate `h_L := (⨆ t, avgFiberInc p r L t) / (r * L * Real.log p)`. -/
noncomputable def fiberEntropyRate (p r L : ℕ) [NeZero p] (hL : 1 ≤ L) : ℝ :=
  (⨆ t : ℕ, avgFiberInc p r L t hL) / (((r * L : ℕ) : ℝ) * Real.log (p : ℝ))

/-- Exact properties of `fiberEntropyRate p r L`: convergence, block ceiling, and `(1.6)`. -/
theorem fiberEntropyRate_props {p r L : ℕ} [NeZero p] (hp : Nat.Prime p) (hp_odd : Odd p)
    (hr : 1 ≤ r) (hL : 1 ≤ L) :
    let w := r * L
    let h_L := fiberEntropyRate p r L hL
    (0 ≤ h_L ∧ h_L ≤ 1) ∧
    (∀ t : ℕ, avgFiberInc p r L t hL ≤ h_L * ((w : ℝ) * Real.log (p : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ => avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) ∧
    (∀ j : ℕ, avgFiberH p r L (j + 2 * w) hL - avgFiberH p r L j hL ≤
      (1 + h_L) * ((w : ℝ) * Real.log (p : ℝ))) := by
  set w := r * L
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hwlog_pos : 0 < (w : ℝ) * Real.log (p : ℝ) := mul_pos (Nat.cast_pos.mpr hw_pos) hlogp_pos
  have hmono : Monotone fun t : ℕ => avgFiberH p r L ((t + 1) * w) hL - avgFiberH p r L (t * w) hL :=
    monotone_nat_of_le_succ fun t => avgFiberInc_mono hp_odd hr hL
  have hbdd : ∀ t : ℕ, avgFiberH p r L ((t + 1) * w) hL - avgFiberH p r L (t * w) hL ≤ (w : ℝ) * Real.log (p : ℝ) := by
    intro t
    have h1 := avgFiberH_sub_le (p := p) (r := r) (L := L) hp_odd hr hL (Nat.mul_le_mul_right w (Nat.le_succ t))
    have hsub : (t + 1) * w - t * w = w := by rw [Nat.add_mul, one_mul]; omega
    rwa [hsub] at h1
  have hces := monotone_diff_cesaro (H := fun n => avgFiberH p r L (n * w) hL)
    (by simp [avgFiberH_zero]) hmono hbdd
  set supInc := ⨆ t : ℕ, (avgFiberH p r L ((t + 1) * w) hL - avgFiberH p r L (t * w) hL)
  have hL_eq : fiberEntropyRate p r L hL = supInc / ((w : ℝ) * Real.log (p : ℝ)) := rfl
  have hsup_nonneg : 0 ≤ supInc := by
    have h0 : 0 ≤ avgFiberH p r L (1 * w) hL - avgFiberH p r L (0 * w) hL := by
      rw [zero_mul, avgFiberH_zero, sub_zero]
      unfold avgFiberH
      exact tsum_nonneg fun Svec => mul_nonneg (negBinWeight_nonneg L _ Svec) (shannonH_nonneg _)
    exact le_trans h0 (hces.1 0)
  have hsup_le : supInc ≤ (w : ℝ) * Real.log (p : ℝ) := by
    refine ciSup_le hbdd
  have h01 : 0 ≤ fiberEntropyRate p r L hL ∧ fiberEntropyRate p r L hL ≤ 1 := by
    rw [hL_eq]
    exact ⟨div_nonneg hsup_nonneg hwlog_pos.le, (div_le_one hwlog_pos).mpr hsup_le⟩
  have hinc_le : ∀ t : ℕ, avgFiberInc p r L t hL ≤ fiberEntropyRate p r L hL * ((w : ℝ) * Real.log (p : ℝ)) := by
    intro t
    rw [hL_eq, div_mul_cancel₀ _ hwlog_pos.ne']
    exact hces.1 t
  have htend : Filter.Tendsto
      (fun n : ℕ => avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds (fiberEntropyRate p r L hL)) := by
    have h1 := hces.2.2.div_const ((w : ℝ) * Real.log (p : ℝ))
    have hfun : (fun n : ℕ => avgFiberH p r L (n * w) hL / (n : ℝ) / ((w : ℝ) * Real.log (p : ℝ))) =
        fun n : ℕ => avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ))) := by
      ext n; rw [div_div]
    rwa [hfun] at h1
  have h16 : ∀ j : ℕ, avgFiberH p r L (j + 2 * w) hL - avgFiberH p r L j hL ≤
      (1 + fiberEntropyRate p r L hL) * ((w : ℝ) * Real.log (p : ℝ)) := by
    intro j
    set t := (j + w - 1) / w
    have hjt : j ≤ t * w := by
      have hdiv := Nat.div_add_mod (j + w - 1) w
      have hmod := Nat.mod_lt (j + w - 1) hw_pos
      rw [mul_comm w t] at hdiv
      omega
    have ht2 : (t + 1) * w ≤ j + 2 * w := by
      have h1 : t * w ≤ j + w - 1 := Nat.div_mul_le_self (j + w - 1) w
      rw [Nat.add_mul, one_mul]
      omega
    have htop := avgFiberH_sub_le (p := p) (r := r) (L := L) hp_odd hr hL ht2
    have hbot := avgFiberH_sub_le (p := p) (r := r) (L := L) hp_odd hr hL hjt
    have hmid := hinc_le t
    have hlen : ((j + 2 * w - (t + 1) * w : ℕ) : ℝ) + ((t * w - j : ℕ) : ℝ) = (w : ℝ) := by
      have hnat : (j + 2 * w - (t + 1) * w) + (t * w - j) = w := by
        rw [Nat.add_mul, one_mul] at ht2 ⊢; omega
      exact_mod_cast hnat
    unfold avgFiberInc at hmid
    have hsum_top_bot :
        ((j + 2 * w - (t + 1) * w : ℕ) : ℝ) * Real.log (p : ℝ) + ((t * w - j : ℕ) : ℝ) * Real.log (p : ℝ) =
          (w : ℝ) * Real.log (p : ℝ) := by
      rw [← add_mul, hlen]
    linarith
  exact ⟨h01, hinc_le, htend, h16⟩

/-- **Exact Block-Convolution Excess Identity `(1.7)`** (pointwise in `(S_pre, S_suf)`):
for any `n, k : ℕ` (`w = r * L`, `M = k * w`), writing `ν = fiberDistMod ... n ((n+k)*w) S_pre`,
`σ = (M_{2^{-T_n}})_* fiberDistMod ... k M S_suf`, `τ x = blockCondDist ν (n*w) M x`:
`H(fiberDistMod (n+k) ((n+k)*w) (S_pre ++ S_suf)) - H(fiberDistMod n (n*w) S_pre) - H(fiberDistMod k M S_suf)
  = ∑ x, fiberDistMod n (n*w) S_pre x * (H(σ * τ x) - H(σ))`. -/
theorem block_convolution_excess_pointwise {p r L n k : ℕ} [NeZero p] (hp : Odd p) (hL : 1 ≤ L)
    (S_pre : Fin n → ℕ) (S_suf : Fin k → ℕ)
    (hpre : ∀ j : Fin n, L ≤ S_pre j) (hsuf : ∀ j : Fin k, L ≤ S_suf j) :
    let w := r * L
    let M := k * w
    let T_n := ∑ j : Fin n, S_pre j
    let ν := fiberDistMod p r L n ((n + k) * w) hL S_pre
    let σ := mapDist (fun z : ZMod (p ^ M) => (invTwo (p ^ M)) ^ T_n * z) (fiberDistMod p r L k M hL S_suf)
    shannonH (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) -
      shannonH (fiberDistMod p r L n (n * w) hL S_pre) -
      shannonH (fiberDistMod p r L k M hL S_suf) =
    ∑ x : ZMod (p ^ (n * w)), fiberDistMod p r L n (n * w) hL S_pre x *
      (shannonH (convDist σ (blockCondDist (by rw [Nat.add_mul] : n * w + M ≤ (n + k) * w) ν x)) -
       shannonH σ) := by
  dsimp only
  set w := r * L
  set M := k * w
  set T_n := ∑ j : Fin n, S_pre j
  set ν := fiberDistMod p r L n ((n + k) * w) hL S_pre
  set σ := mapDist (fun z : ZMod (p ^ M) => (invTwo (p ^ M)) ^ T_n * z) (fiberDistMod p r L k M hL S_suf)
  have hadd_w : n * w + M = (n + k) * w := by dsimp only [M]; ring
  have hS12 : ∀ j : Fin (n + k), L ≤ Fin.append S_pre S_suf j := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hpre i)
                 (fun i => by rw [Fin.append_right]; exact hsuf i) j
  have : Nonempty (FixedSumTuple L n S_pre) := fixedSumTuple_nonempty hL S_pre hpre
  have : Nonempty (FixedSumTuple L k S_suf) := fixedSumTuple_nonempty hL S_suf hsuf
  have : Nonempty (FixedSumTuple L (n + k) (Fin.append S_pre S_suf)) := fixedSumTuple_nonempty hL _ hS12
  -- Unit scaling preserves entropy of `σ`
  have hHσ : shannonH σ = shannonH (fiberDistMod p r L k M hL S_suf) := by
    obtain ⟨u_unit, hu⟩ := isUnit_pow_invTwo (N := p ^ M) hp.pow T_n
    have hfun : (fun z : ZMod (p ^ M) => (invTwo (p ^ M)) ^ T_n * z) = fun z => (u_unit : ZMod (p ^ M)) * z := by
      ext z; rw [hu]
    dsimp only [σ]
    rw [hfun]
    exact shannonH_mapDist_equiv (Units.mulLeft u_unit) _
  -- Projecting `fiberDistMod (n + k) ((n+k)*w)` to `n * w` gives `fiberDistMod n (n * w)`
  have hproj_Z : projDist p (by omega : n * w ≤ (n + k) * w)
      (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) =
      fiberDistMod p r L n (n * w) hL S_pre := by
    rw [projDist_fiberDistMod hp hL, fiberDistMod_append_proj hp hL le_rfl S_pre S_suf hpre hsuf]
  have hproj_ν : projDist p (by omega : n * w ≤ (n + k) * w) ν = fiberDistMod p r L n (n * w) hL S_pre :=
    projDist_fiberDistMod hp hL _ _
  -- Apply `shannonH_projDist_sub` to `Z` at `(j := n * w, d := M)`
  have hchain := shannonH_projDist_sub (p := p) (M := (n + k) * w) (j := n * w) (d := M) (by omega)
    (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf))
  have hH_top_eq : shannonH (projDist p (by omega : n * w + M ≤ (n + k) * w)
      (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf))) =
      shannonH (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) := by
    have hbij : Function.Bijective (projHom p (by omega : n * w + M ≤ (n + k) * w)) := by
      have heq_f : (projHom p (by omega : n * w + M ≤ (n + k) * w) : ZMod (p ^ ((n + k) * w)) → ZMod (p ^ (n * w + M))) =
          zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm) := by
        ext x
        have h1 : projHom p (by omega : n * w + M ≤ (n + k) * w) x = (x.val : ZMod (p ^ (n * w + M))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast _ x.val
        have h2 : zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm) x = (x.val : ZMod (p ^ (n * w + M))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast _ x.val
        rw [h1, h2]
      rw [heq_f]
      exact (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm)).bijective
    exact shannonH_mapDist_bijective hbij _
  rw [hH_top_eq, hproj_Z] at hchain
  -- Subtract `shannonH σ = ∑ x, fiberDistMod n (n * w) S_pre x * shannonH σ`
  have hsub_σ : (∑ x : ZMod (p ^ (n * w)), fiberDistMod p r L n (n * w) hL S_pre x *
        (shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x)) - shannonH σ)) =
      (∑ x : ZMod (p ^ (n * w)), fiberDistMod p r L n (n * w) hL S_pre x *
        shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x))) -
      shannonH σ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (fiberDistMod p r L n (n * w) hL S_pre).sum_eq_one, one_mul]
  rw [hsub_σ, ← hHσ]
  suffices hcond_eq : ∀ x : ZMod (p ^ (n * w)),
      fiberDistMod p r L n (n * w) hL S_pre x *
        shannonH (blockCondDist (by omega : n * w + M ≤ (n + k) * w)
          (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x) =
      fiberDistMod p r L n (n * w) hL S_pre x *
        shannonH (convDist σ (blockCondDist (by omega : n * w + M ≤ (n + k) * w) ν x)) by
    linarith [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hcond_eq x]
  intro x
  by_cases hx : fiberDistMod p r L n (n * w) hL S_pre x = 0
  · simp [hx]
  · have hx_pos : 0 < fiberDistMod p r L n (n * w) hL S_pre x :=
      lt_of_le_of_ne ((fiberDistMod p r L n (n * w) hL S_pre).nonneg x) (Ne.symm hx)
    congr 1; congr 1
    -- Show `blockCondDist Z x = convDist σ (blockCondDist ν x)`!
    -- Express `Z` as pushforward of `prodDist ν σ` under `(X, W̃) ↦ X + p^(n*w) * W̃.val`!
    let addShift : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M) → ZMod (p ^ ((n + k) * w)) :=
      fun q => q.1 + (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (q.2.val : ZMod (p ^ ((n + k) * w)))
    have hZ_eq : fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf) =
        mapDist addShift (prodDist ν σ) := by
      -- Biject `FixedSumTuple (n + k) ≃ FixedSumTuple n × FixedSumTuple k`
      let e : FixedSumTuple L n S_pre × FixedSumTuple L k S_suf ≃
          FixedSumTuple L (n + k) (Fin.append S_pre S_suf) :=
        { toFun := fun ⟨U₁, U₂⟩ j => Fin.addCases
            (fun i => ⟨(U₁ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_left]; exact mem_fixedSumBlock.mp (U₁ i).2)⟩)
            (fun i => ⟨(U₂ i).1, mem_fixedSumBlock.mpr (by rw [Fin.append_right]; exact mem_fixedSumBlock.mp (U₂ i).2)⟩) j
          invFun := fun U =>
            (fun i => ⟨(U (Fin.castAdd k i)).1, mem_fixedSumBlock.mpr
                ((mem_fixedSumBlock.mp (U (Fin.castAdd k i)).2).trans (Fin.append_left S_pre S_suf i))⟩,
             fun i => ⟨(U (Fin.natAdd n i)).1, mem_fixedSumBlock.mpr
                ((mem_fixedSumBlock.mp (U (Fin.natAdd n i)).2).trans (Fin.append_right S_pre S_suf i))⟩)
          left_inv := fun ⟨U₁, U₂⟩ => Prod.ext
            (by ext i; simp [Fin.addCases_left]) (by ext i; simp [Fin.addCases_right])
          right_inv := fun U => by
            funext j; refine Fin.addCases (fun i => by simp [Fin.addCases_left])
              (fun i => by simp [Fin.addCases_right]) j }
      have hprod_dist : prodDist ν σ =
          mapDist (fun p_pair : FixedSumTuple L n S_pre × FixedSumTuple L k S_suf =>
            (wordResidue (p ^ r) (p ^ ((n + k) * w)) (concatBlocks hL fun i => (p_pair.1 i).1),
             (invTwo (p ^ M)) ^ T_n * wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (p_pair.2 i).1)))
            (prodDist unifDist unifDist) := by
        ext ⟨a, b⟩
        rw [mapDist_apply, Fintype.sum_prod_type]
        dsimp only [prodDist, ν, σ, fiberDistMod]
        rw [dite_eq_left hpre, dite_eq_left hsuf]
        rw [← mapDist_comp, mapDist_apply, mapDist_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U₂ _ => by
          by_cases h1 : wordResidue (p ^ r) (p ^ ((n + k) * w)) (concatBlocks hL fun i => (U₁ i).1) = a <;>
          by_cases h2 : (invTwo (p ^ M)) ^ T_n * wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (U₂ i).1) = b <;>
          simp [h1, h2]
      rw [hprod_dist, ← mapDist_comp]
      have hunif_e : mapDist e (prodDist (unifDist (α := FixedSumTuple L n S_pre))
          (unifDist (α := FixedSumTuple L k S_suf))) = unifDist := by
        ext U; rw [mapDist_equiv_apply]
        change (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ * (Fintype.card (FixedSumTuple L k S_suf) : ℝ)⁻¹ =
          (Fintype.card (FixedSumTuple L (n + k) (Fin.append S_pre S_suf)) : ℝ)⁻¹
        rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
      unfold fiberDistMod
      rw [dite_eq_left hS12]; dsimp only
      rw [← hunif_e, ← mapDist_comp]
      congr 1; ext ⟨U₁, U₂⟩
      simp only [Function.comp_apply, addShift]
      have hfun : (fun j : Fin (n + k) => (e (U₁, U₂) j).1) =
          Fin.append (fun i => (U₁ i).1) (fun i => (U₂ i).1) := by
        ext j
        refine Fin.addCases
          (fun i => by simp [e, Fin.addCases_left, Fin.append_left])
          (fun i => by simp [e, Fin.addCases_right, Fin.append_right]) j
      rw [hfun, wordResidue_concatBlocks_append hp.pow hL]
      have hTn : (∑ i : Fin n, wordTotalSum (U₁ i).1) = T_n :=
        Finset.sum_congr rfl fun i _ => mem_fixedSumBlock.mp (U₁ i).2
      have hqpow : ((p ^ r : ℕ) : ZMod (p ^ ((n + k) * w))) ^ (n * L) =
          (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) := by
        rw [Nat.cast_pow, ← pow_mul]; congr 1; dsimp only [w]; ring
      rw [hTn, hqpow, mul_assoc]
      congr 1
      -- Show `p^(n*w) * y = p^(n*w) * (proj_M y).val` in `ZMod (p^((n+k)*w))`
      set y := (invTwo (p ^ ((n + k) * w))) ^ T_n * wordResidue (p ^ r) (p ^ ((n + k) * w)) (concatBlocks hL fun i => (U₂ i).1)
      have hproj_y : projHom p (by omega : M ≤ (n + k) * w) y =
          (invTwo (p ^ M)) ^ T_n * wordResidue (p ^ r) (p ^ M) (concatBlocks hL fun i => (U₂ i).1) := by
        dsimp only [y, projHom]
        rw [map_mul, map_pow, castHom_invTwo (Nat.pow_dvd_pow p (by omega)) hp.pow hp.pow,
            castHom_wordResidue (Nat.pow_dvd_pow p (by omega)) hp.pow hp.pow]
      rw [← hproj_y, projHom_val (by omega : M ≤ (n + k) * w) y]
      have hdiv : y.val = (y.val / p ^ M) * p ^ M + y.val % p ^ M := (Nat.div_add_mod' y.val (p ^ M)).symm
      have hy_eq : (y.val : ZMod (p ^ ((n + k) * w))) = y := ZMod.natCast_zmod_val y
      have hkill : (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (p : ZMod (p ^ ((n + k) * w))) ^ M = 0 := by
        rw [← pow_add, hadd_w, ← Nat.cast_pow, ZMod.natCast_self]
      conv_lhs => rw [← hy_eq, hdiv]
      push_cast
      calc (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) *
            (((y.val / p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) * (p : ZMod (p ^ ((n + k) * w))) ^ M +
             ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))))
          = ((y.val / p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) *
              ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (p : ZMod (p ^ ((n + k) * w))) ^ M) +
            (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) := by ring
        _ = (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * ((y.val % p ^ M : ℕ) : ZMod (p ^ ((n + k) * w))) := by
            rw [hkill, mul_zero, zero_add]
    -- Zero-carry properties of `addShift`:
    have hproj_add : ∀ (a : ZMod (p ^ ((n + k) * w))) (b : ZMod (p ^ M)),
        projHom p (by omega : n * w ≤ (n + k) * w) (addShift (a, b)) =
          projHom p (by omega : n * w ≤ (n + k) * w) a := by
      intro a b
      dsimp only [addShift]
      rw [map_add, map_mul, map_pow, map_natCast]
      have h0 : (p : ZMod (p ^ (n * w))) ^ (n * w) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul, add_zero]
    have hdb_add : ∀ (a : ZMod (p ^ ((n + k) * w))) (b : ZMod (p ^ M)),
        digitBlock p ((n + k) * w) (n * w) M (addShift (a, b)) =
          digitBlock p ((n + k) * w) (n * w) M a + b := by
      intro a b
      have h1 := digitBlock_add (p := p) (M := (n + k) * w) (j := n * w) (d := M) (by omega)
        a ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w))))
      have hproj_b : projHom p (by omega : n * w ≤ (n + k) * w)
          ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = 0 := by
        rw [map_mul, map_pow, map_natCast]
        have h0 : (p : ZMod (p ^ (n * w))) ^ (n * w) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [h0, zero_mul]
      have hcarry0 : blockCarry p (n * w) (projHom p (by omega : n * w ≤ (n + k) * w) a) 0 = 0 := by
        unfold blockCarry
        rw [ZMod.val_zero, add_zero]
        exact Nat.div_eq_of_lt (ZMod.val_lt _)
      have hdb_b : digitBlock p ((n + k) * w) (n * w) M
          ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = b := by
        have hnat : ((p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) =
            ((p ^ (n * w) * b.val : ℕ) : ZMod (p ^ ((n + k) * w))) := by push_cast; rfl
        rw [hnat, digitBlock_natCast_eq (by omega : n * w + M ≤ (n + k) * w),
            Nat.mul_div_cancel_left b.val (pow_pos hp.pos (n * w)), ZMod.natCast_zmod_val]
      change digitBlock p ((n + k) * w) (n * w) M
        (a + (p : ZMod (p ^ ((n + k) * w))) ^ (n * w) * (b.val : ZMod (p ^ ((n + k) * w)))) = _
      rw [h1, hproj_b, hcarry0, Nat.cast_zero, add_zero, hdb_b]
    -- Now verify equality of PMFs at every `z : ZMod (p ^ M)`
    ext z
    rw [convDist_comm, convDist_apply]
    unfold blockCondDist
    rw [mapDist_apply]
    have hx_posZ : 0 < mapDist (projHom p (by omega : n * w ≤ (n + k) * w))
        (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x := by
      change 0 < projDist p (by omega) _ x; rwa [hproj_Z]
    have hx_posν : 0 < mapDist (projHom p (by omega : n * w ≤ (n + k) * w)) ν x := by
      change 0 < projDist p (by omega) ν x; rwa [hproj_ν]
    have hZ_pmf : ∀ w_el : ZMod (p ^ ((n + k) * w)),
        condDist (projHom p (by omega : n * w ≤ (n + k) * w))
          (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x w_el =
        if projHom p (by omega : n * w ≤ (n + k) * w) w_el = x then
          (∑ q : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
            if addShift q = w_el then ν q.1 * σ q.2 else 0) / fiberDistMod p r L n (n * w) hL S_pre x
        else 0 := by
      intro w_el
      rw [condDist_apply_of_pos _ _ hx_posZ w_el]
      have hdenom : mapDist (projHom p (by omega : n * w ≤ (n + k) * w))
          (fiberDistMod p r L (n + k) ((n + k) * w) hL (Fin.append S_pre S_suf)) x =
          fiberDistMod p r L n (n * w) hL S_pre x := congrArg (fun μ => μ x) hproj_Z
      rw [hdenom, hZ_eq, mapDist_apply]
      rfl
    simp_rw [hZ_pmf]
    -- Swap sums to evaluate over `(a, b)`
    trans ∑ q : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
      if digitBlock p ((n + k) * w) (n * w) M (addShift q) = z ∧
         projHom p (by omega : n * w ≤ (n + k) * w) (addShift q) = x then
        (ν q.1 * σ q.2) / fiberDistMod p r L n (n * w) hL S_pre x
      else 0
    · trans ∑ w_el : ZMod (p ^ ((n + k) * w)), ∑ q : ZMod (p ^ ((n + k) * w)) × ZMod (p ^ M),
        if digitBlock p ((n + k) * w) (n * w) M w_el = z then
          (if projHom p (by omega : n * w ≤ (n + k) * w) w_el = x then
            (if addShift q = w_el then (ν q.1 * σ q.2) / fiberDistMod p r L n (n * w) hL S_pre x else 0)
          else 0)
        else 0
      · refine Finset.sum_congr rfl fun w_el _ => ?_
        by_cases h1 : digitBlock p ((n + k) * w) (n * w) M w_el = z
        · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) w_el = x
          · simp only [h1, h2, ↓reduceIte, Finset.sum_div]
            refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
          · simp [h1, h2]
        · simp [h1]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (addShift q)]
        · by_cases h1 : digitBlock p ((n + k) * w) (n * w) M (addShift q) = z <;>
          by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) (addShift q) = x <;>
          simp [h1, h2]
        · intro w_el _ hne
          have hne' : addShift q ≠ w_el := Ne.symm hne
          by_cases h1 : digitBlock p ((n + k) * w) (n * w) M w_el = z
          · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) w_el = x
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne']
            · rw [ite_eq_left h1, ite_eq_right h2]
          · rw [ite_eq_right h1]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mapDist_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hproj_add a b, hdb_add a b, condDist_apply_of_pos _ _ hx_posν a]
      have hdenom : mapDist (projHom p (by omega : n * w ≤ (n + k) * w)) ν x =
          fiberDistMod p r L n (n * w) hL S_pre x := congrArg (fun μ => μ x) hproj_ν
      rw [hdenom]
      have hiff : digitBlock p ((n + k) * w) (n * w) M a + b = z ↔
          digitBlock p ((n + k) * w) (n * w) M a = z - b :=
        ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
      by_cases h1 : digitBlock p ((n + k) * w) (n * w) M a = z - b
      · by_cases h2 : projHom p (by omega : n * w ≤ (n + k) * w) a = x
        · rw [ite_eq_left ⟨hiff.mpr h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
        · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, zero_mul]
      · rw [ite_eq_right (fun h => h1 (hiff.mp h.1)), ite_eq_right h1, zero_mul]

/-- **Typical-Set `ESC` Entropy Supply (via `Collatz.Wave246.QAdicSyracuseESC`):**
For every odd prime `p`, `r ≥ 1`, `L ≥ 1`, `n ≥ 1`, `k ≥ ⌈2 * log_{p^r}(2) * n⌉ + 1`, and
every `S_pre : Fin n → ℕ` with `∀ j, L ≤ S_pre j` and `∑ j, S_pre j ≤ 3 * (n * L)`,
all atoms of `ν = fiberDistMod p r L n ((n + k) * (r * L)) S_pre` are pairwise distinct,
giving `shannonH ν = ∑ j, Real.log ((S_pre j - 1).choose (L - 1))` identically! -/
theorem typical_set_ESC_nu_entropy {p r L n k : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hk : 2 * Real.logb ((p ^ r : ℕ) : ℝ) 2 * (n : ℝ) ≤ (k : ℝ))
    (S_pre : Fin n → ℕ) (hpre : ∀ j : Fin n, L ≤ S_pre j)
    (hT : ∑ j : Fin n, S_pre j ≤ 3 * (n * L)) :
    shannonH (fiberDistMod p r L n ((n + k) * (r * L)) hL S_pre) =
      ∑ j : Fin n, Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) := by
  have : Nonempty (FixedSumTuple L n S_pre) := fixedSumTuple_nonempty hL S_pre hpre
  unfold fiberDistMod
  rw [dite_eq_left hpre]
  -- Prove injectivity of `U ↦ wordResidue (p ^ r) (p ^ ((n + k) * (r * L))) (concatBlocks hL U)`
  have hinj : Function.Injective (fun U : FixedSumTuple L n S_pre =>
      wordResidue (p ^ r) (p ^ ((n + k) * (r * L))) (concatBlocks hL fun j => (U j).1)) := by
    intro U V hEq
    by_contra hne
    set u := concatBlocks hL fun j => (U j).1
    set v := concatBlocks hL fun j => (V j).1
    have huv : u ≠ v := by
      intro heq
      apply hne
      have h1 : (fun j : Fin n => (U j).1) = fun j : Fin n => (V j).1 :=
        (blockEquiv n L hL).injective heq
      funext j
      exact Subtype.ext (congrFun h1 j)
    have hq_ge : 3 ≤ p ^ r := by
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        obtain ⟨t, ht⟩ := hp_odd
        omega
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
    have hq_odd : p ^ r % 2 = 1 := Nat.odd_iff.mp hp_odd.pow
    have hpow_eq : p ^ ((n + k) * (r * L)) = (p ^ r) ^ ((n + k) * L) := by
      rw [← pow_mul]; congr 1; ring
    have hdvd : (((p ^ r : ℕ) : ℤ) ^ ((n + k) * L)) ∣ wordDiffInt (p ^ r) u v := by
      have h1 := (wordResidue_eq_iff_dvd_wordDiffInt hp_odd.pow u v).mp hEq
      rwa [hpow_eq, Nat.cast_pow] at h1
    have hu_sum : (wordTotalSum u : ℝ) ≤ (2 + 1) * ((n * L : ℕ) : ℝ) := by
      have hSu : wordTotalSum u = ∑ j : Fin n, S_pre j := by
        dsimp only [u]; rw [wordTotalSum_concatBlocks hL]
        exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (U j).2
      rw [hSu]
      have : ((∑ j : Fin n, S_pre j : ℕ) : ℝ) ≤ ((3 * (n * L) : ℕ) : ℝ) := Nat.cast_le.mpr hT
      push_cast at this ⊢; linarith
    have hv_sum : (wordTotalSum v : ℝ) ≤ (2 + 1) * ((n * L : ℕ) : ℝ) := by
      have hSv : wordTotalSum v = ∑ j : Fin n, S_pre j := by
        dsimp only [v]; rw [wordTotalSum_concatBlocks hL]
        exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (V j).2
      rw [hSv]
      have : ((∑ j : Fin n, S_pre j : ℕ) : ℝ) ≤ ((3 * (n * L) : ℕ) : ℝ) := Nat.cast_le.mpr hT
      push_cast at this ⊢; linarith
    have hESC := (syracuse_IFS_typical_set_linear_ESC hq_ge hq_odd (Nat.mul_pos hn hL)
      (ε := (1 : ℝ)) zero_le_one huv hu_sum hv_sum hdvd).2
    push_cast at hESC
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hmul_k : 2 * Real.logb ((p : ℝ) ^ r) 2 * (n : ℝ) * (L : ℝ) ≤ (k : ℝ) * (L : ℝ) := by
      have hk' : 2 * Real.logb ((p : ℝ) ^ r) 2 * (n : ℝ) ≤ (k : ℝ) := by
        simpa [Nat.cast_pow] using hk
      exact mul_le_mul_of_nonneg_right hk' hL_pos.le
    linarith
  rw [shannonH_mapDist_injective hinj, shannonH_unifDist, card_fixedSumTuple hL S_pre hpre,
      Nat.cast_prod, Real.log_prod]
  intro j _
  have hSj : L ≤ S_pre j := hpre j
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'

/-- Expected log-cardinality of a fixed-sum block `R̄_L := E[log binom(S_L - 1, L - 1)]`. -/
noncomputable def avgLogChoose (L : ℕ) : ℝ :=
  ∑' S : ℕ, negBin1 L S * (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0)

lemma summable_negBin1_mul_val {L : ℕ} (hL : 1 ≤ L) :
    Summable (fun S : ℕ => negBin1 L S * (S : ℝ)) :=
  (tsum_negBin1_mul_eq hL (fun S => (S : ℝ)) (fun S => Nat.cast_nonneg S)
    (summable_pnatWordWeight_mul_sum L)).1

lemma tsum_negBin1_mul_val {L : ℕ} (hL : 1 ≤ L) :
    ∑' S : ℕ, negBin1 L S * (S : ℝ) = 2 * (L : ℝ) := by
  rw [(tsum_negBin1_mul_eq hL (fun S => (S : ℝ)) (fun S => Nat.cast_nonneg S)
    (summable_pnatWordWeight_mul_sum L)).2, tsum_pnatWordWeight_mul_sum]

lemma summable_avgLogChoose {L : ℕ} (hL : 1 ≤ L) :
    Summable (fun S : ℕ => negBin1 L S * (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0)) := by
  refine Summable.of_nonneg_of_le
    (fun S => mul_nonneg (negBin1_nonneg L S) (by
      split_ifs with h
      · exact Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega))
      · exact le_rfl))
    (fun S => ?_)
    ((summable_negBin1_mul_val hL).mul_right (Real.log 2))
  have hle : (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0) ≤ (S : ℝ) * Real.log 2 := by
    split_ifs with h
    · have hch : (S - 1).choose (L - 1) ≤ 2 ^ S := by
        have h1 : (S - 1).choose (L - 1) ≤ ∑ k ∈ Finset.range ((S - 1) + 1), (S - 1).choose k :=
          Finset.single_le_sum (f := fun k => (S - 1).choose k) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        rw [Nat.sum_range_choose] at h1
        exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
      have hchR : (((S - 1).choose (L - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hch
      calc Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ)
          ≤ Real.log ((2 : ℝ) ^ S) := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega)) hchR
        _ = (S : ℝ) * Real.log 2 := Real.log_pow 2 S
    · exact mul_nonneg (Nat.cast_nonneg S) (Real.log_nonneg (by norm_num))
  have := mul_le_mul_of_nonneg_left hle (negBin1_nonneg L S)
  linarith

/-- Elementary lower bound on `avgLogChoose L` (Step 4, zero Stirling / zero Gaussian max-entropy!):
`L * Real.log 4 - Real.log (3 * L + 2) - 20 * Real.log 2 ≤ avgLogChoose L`. -/
theorem avgLogChoose_ge {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2 ≤ avgLogChoose L := by
  -- Term-by-term identity: `p_L(S) * log c + negMulLog(p_L(S)) = p_L(S) * S * log 2`
  have hident : ∀ S : ℕ,
      negBin1 L S * (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0) +
        Real.negMulLog (negBin1 L S) =
      negBin1 L S * (S : ℝ) * Real.log 2 := by
    intro S
    by_cases hLS : L ≤ S
    · rw [ite_eq_left hLS]
      have hc_pos : (0 : ℝ) < (((S - 1).choose (L - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h2_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ S := by positivity
      have hnb : negBin1 L S = (((S - 1).choose (L - 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ S := by
        unfold negBin1; exact ite_eq_left hLS
      simp only [Real.negMulLog]
      conv_lhs => rw [hnb]
      rw [Real.log_mul hc_pos.ne' h2_pos.ne', Real.log_pow, Real.log_inv]
      rw [← hnb]; ring
    · have h0 : negBin1 L S = 0 := by unfold negBin1; exact ite_eq_right hLS
      simp [h0]
  have hs_rhs : Summable (fun S : ℕ => negBin1 L S * (S : ℝ) * Real.log 2) :=
    (summable_negBin1_mul_val hL).mul_right (Real.log 2)
  have hs_H : Summable (fun S : ℕ => Real.negMulLog (negBin1 L S)) := by
    have hfun : (fun S : ℕ => Real.negMulLog (negBin1 L S)) =
        fun S => negBin1 L S * (S : ℝ) * Real.log 2 -
          negBin1 L S * (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0) := by
      ext S; linarith [hident S]
    rw [hfun]; exact hs_rhs.sub (summable_avgLogChoose hL)
  have hsum_eq : avgLogChoose L + ∑' S : ℕ, Real.negMulLog (negBin1 L S) = (L : ℝ) * Real.log 4 := by
    unfold avgLogChoose
    rw [← (summable_avgLogChoose hL).tsum_add hs_H]
    simp_rw [hident, tsum_mul_right, tsum_negBin1_mul_val hL]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]; norm_num
    rw [hlog4]; ring
  -- Split `∑' S, negMulLog (negBin1 L S)` into `S < 3 * L + 1` and `3 * L < S`
  have hsplit := hs_H.sum_add_tsum_compl (s := Finset.range (3 * L + 1))
  -- 1. Finite part `≤ Real.log (3 * L + 2)` via a `ProbDist (Fin (3 * L + 2))`
  have hfin_le : ∑ S ∈ Finset.range (3 * L + 1), Real.negMulLog (negBin1 L S) ≤
      Real.log ((3 * L + 2 : ℕ) : ℝ) := by
    have hsum_le1 : ∑ S ∈ Finset.range (3 * L + 1), negBin1 L S ≤ 1 := by
      rw [← tsum_negBin1 hL]
      exact (summable_negBin1 hL).sum_le_tsum (Finset.range (3 * L + 1)) (fun S _ => negBin1_nonneg L S)
    let μ : ProbDist (Fin (3 * L + 2)) :=
      { pmf := fun i => if i.1 < 3 * L + 1 then negBin1 L i.1 else 1 - ∑ S ∈ Finset.range (3 * L + 1), negBin1 L S
        nonneg := fun i => by
          split_ifs
          · exact negBin1_nonneg L i.1
          · linarith
        sum_eq_one := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl]
          rw [Fin.sum_univ_eq_sum_range (fun S => negBin1 L S) (3 * L + 1)]
          ring }
    have hcard := shannonH_le_log_card μ
    rw [Fintype.card_fin] at hcard
    have hμ_ge : ∑ S ∈ Finset.range (3 * L + 1), Real.negMulLog (negBin1 L S) ≤ shannonH μ := by
      unfold shannonH
      rw [Fin.sum_univ_castSucc]
      simp only [μ, Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_irrefl]
      rw [Fin.sum_univ_eq_sum_range (fun S => Real.negMulLog (negBin1 L S)) (3 * L + 1)]
      have hlast_nn : 0 ≤ Real.negMulLog (1 - ∑ S ∈ Finset.range (3 * L + 1), negBin1 L S) :=
        Real.negMulLog_nonneg (by linarith) (by linarith [Finset.sum_nonneg fun S (_ : S ∈ Finset.range (3 * L + 1)) => negBin1_nonneg L S])
      linarith
    exact le_trans hμ_ge hcard
  -- 2. Tail part `≤ 20 * Real.log 2` via `tsum_pnatWordWeight_tail_sum_le L`
  have htail_le : ∑' x : ↑((Finset.range (3 * L + 1) : Set ℕ)ᶜ), Real.negMulLog (negBin1 L x) ≤
      20 * Real.log 2 := by
    have hcompl : (∑' x : ↑((Finset.range (3 * L + 1) : Set ℕ)ᶜ), Real.negMulLog (negBin1 L x)) =
        ∑' S : ℕ, if 3 * L < S then Real.negMulLog (negBin1 L S) else 0 := by
      have h1 : (∑' x : ↑((Finset.range (3 * L + 1) : Set ℕ)ᶜ), Real.negMulLog (negBin1 L x)) =
          ∑' S : ℕ, if S ∉ Finset.range (3 * L + 1) then Real.negMulLog (negBin1 L S) else 0 := by
        simpa [Set.indicator] using tsum_subtype ((Finset.range (3 * L + 1) : Set ℕ)ᶜ) (fun S => Real.negMulLog (negBin1 L S))
      rw [h1]
      refine tsum_congr fun S => ?_
      have hiff : S ∉ Finset.range (3 * L + 1) ↔ 3 * L < S := by simp
      by_cases h : 3 * L < S
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    rw [hcompl]
    have hpt : ∀ S : ℕ, (if 3 * L < S then Real.negMulLog (negBin1 L S) else 0) ≤
        (if 3 * L < S then negBin1 L S * (S : ℝ) else 0) * Real.log 2 := by
      intro S
      by_cases h : 3 * L < S
      · simp only [h, ↓reduceIte]
        have hLS : L ≤ S := by omega
        have hlog_nn : 0 ≤ Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega))
        have h0 := mul_nonneg (negBin1_nonneg L S) hlog_nn
        have hi := hident S
        rw [ite_eq_left hLS] at hi
        linarith
      · simp only [h, ↓reduceIte, zero_mul, le_rfl]
    have htail_nb : Summable (fun S : ℕ => if 3 * L < S then negBin1 L S * (S : ℝ) else 0) ∧
        (∑' S : ℕ, if 3 * L < S then negBin1 L S * (S : ℝ) else 0) ≤ 20 * (63 / 64 : ℝ) ^ L := by
      have h1 := tsum_negBin1_mul_eq hL (fun S => if 3 * L < S then (S : ℝ) else 0)
        (fun S => by split_ifs; exact Nat.cast_nonneg S; exact le_rfl)
        (Summable.of_nonneg_of_le
          (fun u => mul_nonneg (pnatWordWeight_nonneg u) (by split_ifs; exact Nat.cast_nonneg _; exact le_rfl))
          (fun u => by
            split_ifs
            · exact le_rfl
            · rw [mul_zero]; exact mul_nonneg (pnatWordWeight_nonneg u) (Nat.cast_nonneg _))
          (summable_pnatWordWeight_mul_sum L))
      have hrew1 : (fun S : ℕ => negBin1 L S * (if 3 * L < S then (S : ℝ) else 0)) =
          fun S => if 3 * L < S then negBin1 L S * (S : ℝ) else 0 := by
        ext S; split_ifs <;> ring
      have hrew2 : (fun u : Fin L → ℕ+ => pnatWordWeight u * (if 3 * L < wordTotalSum u then (wordTotalSum u : ℝ) else 0)) =
          fun u => if 3 * L < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0 := by
        ext u; split_ifs <;> ring
      rw [hrew1, hrew2] at h1
      exact ⟨h1.1, h1.2.le.trans (tsum_pnatWordWeight_tail_sum_le L)⟩
    have hs_tailH : Summable (fun S : ℕ => if 3 * L < S then Real.negMulLog (negBin1 L S) else 0) :=
      Summable.of_nonneg_of_le
        (fun S => by
          split_ifs
          · refine Real.negMulLog_nonneg (negBin1_nonneg L S) ?_
            rw [← tsum_negBin1 hL]
            exact (summable_negBin1 hL).le_tsum S (fun T _ => negBin1_nonneg L T)
          · exact le_rfl)
        hpt (htail_nb.1.mul_right (Real.log 2))
    have h63 : (63 / 64 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc ∑' S : ℕ, (if 3 * L < S then Real.negMulLog (negBin1 L S) else 0)
        ≤ ∑' S : ℕ, (if 3 * L < S then negBin1 L S * (S : ℝ) else 0) * Real.log 2 :=
          hs_tailH.tsum_le_tsum hpt (htail_nb.1.mul_right (Real.log 2))
      _ = (∑' S : ℕ, if 3 * L < S then negBin1 L S * (S : ℝ) else 0) * Real.log 2 := tsum_mul_right
      _ ≤ (20 * (63 / 64 : ℝ) ^ L) * Real.log 2 := mul_le_mul_of_nonneg_right htail_nb.2 hlog2
      _ ≤ 20 * Real.log 2 := by nlinarith
  linarith

/-! ## Section 5: Unconditional Exact Entropy Dimension Theorem 1A & Headline Corollaries -/

/-- Projecting a conditional length-`d` digit block to length `1` recovers the conditional length-`1` digit block. -/
lemma projDist_blockCondDist {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M) (hd1 : 1 ≤ d)
    (τ : ProbDist (ZMod (p ^ M))) (b : ZMod (p ^ j)) :
    projDist p hd1 (blockCondDist hjd τ b) = blockCondDist (by omega : j + 1 ≤ M) τ b := by
  unfold projDist blockCondDist
  rw [← mapDist_comp]
  congr 1
  ext x
  simp only [Function.comp_apply, digitBlock, projHom]
  exact map_natCast (ZMod.castHom (Nat.pow_dvd_pow p hd1) (ZMod (p ^ 1))) (x.val / p ^ j)

/-- Unit-scaling invariance of any expectation `E_{a ~ π_j σ}[f(H(σ^{a, j}))]`. -/
lemma sum_blockCondDist_unit_scale {p M j d : ℕ} [NeZero p] (hjd : j + d ≤ M)
    (u : (ZMod (p ^ M))ˣ) (σ : ProbDist (ZMod (p ^ M))) (f : ℝ → ℝ) :
    ∑ a : ZMod (p ^ j),
        projDist p (by omega : j ≤ M) (mapDist (fun x => (u : ZMod (p ^ M)) * x) σ) a *
          f (shannonH (blockCondDist hjd (mapDist (fun x => (u : ZMod (p ^ M)) * x) σ) a)) =
      ∑ a : ZMod (p ^ j), projDist p (by omega : j ≤ M) σ a * f (shannonH (blockCondDist hjd σ a)) := by
  let u_j : (ZMod (p ^ j))ˣ := Units.map (projHom p (by omega : j ≤ M)).toMonoidHom u
  have hu_j : (u_j : ZMod (p ^ j)) = projHom p (by omega : j ≤ M) (u : ZMod (p ^ M)) := rfl
  have hproj_scale : projDist p (by omega : j ≤ M) (mapDist (fun x => (u : ZMod (p ^ M)) * x) σ) =
      mapDist (Units.mulLeft u_j) (projDist p (by omega : j ≤ M) σ) := by
    unfold projDist
    rw [← mapDist_comp, ← mapDist_comp]
    congr 1; ext x
    simp only [Function.comp_apply, Units.mulLeft_apply, map_mul, hu_j]
  symm
  refine Fintype.sum_equiv (Units.mulLeft u_j) _ _ fun a => ?_
  rw [hproj_scale, mapDist_equiv_apply, Equiv.symm_apply_apply, Units.mulLeft_apply, hu_j,
      shannonH_blockCondDist_unit_scale hjd u σ a]

/-- Expected sum of `log binom(S_j - 1, L - 1)` over `n` independent blocks equals `n * avgLogChoose L`. -/
lemma tsum_negBinWeight_sum_log_choose {L : ℕ} (hL : 1 ≤ L) :
    ∀ n : ℕ,
      Summable (fun Svec : Fin n → ℕ => negBinWeight L n Svec *
        ∑ j : Fin n, if L ≤ Svec j then Real.log (((Svec j - 1).choose (L - 1) : ℕ) : ℝ) else 0) ∧
      (∑' Svec : Fin n → ℕ, negBinWeight L n Svec *
        ∑ j : Fin n, if L ≤ Svec j then Real.log (((Svec j - 1).choose (L - 1) : ℕ) : ℝ) else 0) =
        (n : ℝ) * avgLogChoose L
  | 0 => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]; simp
  | n + 1 => by
    obtain ⟨ih_s, ih_eq⟩ := tsum_negBinWeight_sum_log_choose hL n
    let g1 : ℕ → ℝ := fun S => negBin1 L S * (if L ≤ S then Real.log (((S - 1).choose (L - 1) : ℕ) : ℝ) else 0)
    let g2 : (Fin n → ℕ) → ℝ := fun Srest => negBinWeight L n Srest *
      ∑ j : Fin n, if L ≤ Srest j then Real.log (((Srest j - 1).choose (L - 1) : ℕ) : ℝ) else 0
    have hg1_nn : ∀ S, 0 ≤ g1 S := fun S => mul_nonneg (negBin1_nonneg L S) (by
      split_ifs with h
      · exact Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega))
      · exact le_rfl)
    have hg2_nn : ∀ Srest, 0 ≤ g2 Srest := fun Srest => mul_nonneg (negBinWeight_nonneg L n Srest)
      (Finset.sum_nonneg fun j _ => by
        split_ifs with h
        · exact Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega))
        · exact le_rfl)
    have hs1 : Summable (fun q : ℕ × (Fin n → ℕ) => g1 q.1 * negBinWeight L n q.2) :=
      summable_prod_mul g1 (negBinWeight L n) (summable_avgLogChoose hL) (summable_negBinWeight hL n)
        hg1_nn (negBinWeight_nonneg L n)
    have hs2 : Summable (fun q : ℕ × (Fin n → ℕ) => negBin1 L q.1 * g2 q.2) :=
      summable_prod_mul (negBin1 L) g2 (summable_negBin1 hL) ih_s (negBin1_nonneg L) hg2_nn
    have hrew : (fun Svec : Fin (n + 1) → ℕ => negBinWeight L (n + 1) Svec *
          ∑ j : Fin (n + 1), if L ≤ Svec j then Real.log (((Svec j - 1).choose (L - 1) : ℕ) : ℝ) else 0) ∘
          ⇑(natConsEquiv n) =
        fun q : ℕ × (Fin n → ℕ) => g1 q.1 * negBinWeight L n q.2 + negBin1 L q.1 * g2 q.2 := by
      ext ⟨S₀, Srest⟩
      simp only [Function.comp_apply, natConsEquiv, Equiv.coe_fn_mk]
      rw [negBinWeight_cons, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, g1, g2]
      ring
    have hs_all : Summable (fun Svec : Fin (n + 1) → ℕ => negBinWeight L (n + 1) Svec *
        ∑ j : Fin (n + 1), if L ≤ Svec j then Real.log (((Svec j - 1).choose (L - 1) : ℕ) : ℝ) else 0) := by
      rw [← (natConsEquiv n).summable_iff, hrew]
      exact hs1.add hs2
    refine ⟨hs_all, ?_⟩
    rw [← (natConsEquiv n).tsum_eq]
    have hfun : (fun q : ℕ × (Fin n → ℕ) => negBinWeight L (n + 1) (natConsEquiv n q) *
          ∑ j : Fin (n + 1), if L ≤ natConsEquiv n q j then Real.log (((natConsEquiv n q j - 1).choose (L - 1) : ℕ) : ℝ) else 0) =
        fun q => g1 q.1 * negBinWeight L n q.2 + negBin1 L q.1 * g2 q.2 := hrew
    rw [hfun, hs1.tsum_add hs2,
        ← (summable_avgLogChoose hL).tsum_mul_tsum (summable_negBinWeight hL n) hs1,
        ← (summable_negBin1 hL).tsum_mul_tsum ih_s hs2,
        tsum_negBinWeight hL n, tsum_negBin1 hL, ih_eq]
    change avgLogChoose L * 1 + 1 * ((n : ℝ) * avgLogChoose L) = _
    push_cast; ring

/-- Exponentially decaying tail bound for block sum tuples with `∑ j, Svec j > 3 * (n * L)`. -/
lemma tsum_negBinWeight_tail_sum_le {L n : ℕ} (hL : 1 ≤ L) :
    Summable (fun Svec : Fin n → ℕ =>
      if 3 * (n * L) < ∑ j : Fin n, Svec j then
        negBinWeight L n Svec * ((∑ j : Fin n, Svec j : ℕ) : ℝ)
      else 0) ∧
    (∑' Svec : Fin n → ℕ,
      if 3 * (n * L) < ∑ j : Fin n, Svec j then
        negBinWeight L n Svec * ((∑ j : Fin n, Svec j : ℕ) : ℝ)
      else 0) ≤ 20 * (63 / 64 : ℝ) ^ (n * L) := by
  let F : (Fin (n * L) → ℕ+) → ℝ := fun u =>
    if 3 * (n * L) < wordTotalSum u then (wordTotalSum u : ℝ) else 0
  have hF0 : ∀ u, 0 ≤ F u := fun u => by dsimp only [F]; split_ifs; exact Nat.cast_nonneg _; exact le_rfl
  have hF_sum : Summable (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (pnatWordWeight_nonneg u) (hF0 u))
      (fun u => by
        dsimp only [F]; split_ifs
        · exact le_rfl
        · rw [mul_zero]; exact mul_nonneg (pnatWordWeight_nonneg u) (Nat.cast_nonneg _))
      (summable_pnatWordWeight_mul_sum (n * L))
  have hdis := tsum_pnatWordWeight_disintegrate hL F hF0 hF_sum
  have hrew : (fun Svec : Fin n → ℕ => negBinWeight L n Svec *
        if ∀ j : Fin n, L ≤ Svec j then
          (Fintype.card (FixedSumTuple L n Svec) : ℝ)⁻¹ *
            ∑ U : FixedSumTuple L n Svec, F (concatBlocks hL fun j => (U j).1)
        else 0) =
      fun Svec : Fin n → ℕ =>
        if 3 * (n * L) < ∑ j : Fin n, Svec j then
          negBinWeight L n Svec * ((∑ j : Fin n, Svec j : ℕ) : ℝ)
        else 0 := by
    ext Svec
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [ite_eq_left hS]
      have hU_val : ∀ U : FixedSumTuple L n Svec,
          F (concatBlocks hL fun j => (U j).1) =
            if 3 * (n * L) < ∑ j : Fin n, Svec j then ((∑ j : Fin n, Svec j : ℕ) : ℝ) else 0 := by
        intro U
        dsimp only [F]
        have htot : wordTotalSum (concatBlocks hL fun j => (U j).1) = ∑ j : Fin n, Svec j := by
          rw [wordTotalSum_concatBlocks hL]
          exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (U j).2
        rw [htot]
      simp_rw [hU_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_ne : (Fintype.card (FixedSumTuple L n Svec) : ℝ) ≠ 0 := by
        have : Nonempty (FixedSumTuple L n Svec) := fixedSumTuple_nonempty hL Svec hS
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hcard_ne]
      split_ifs <;> ring
    · rw [ite_eq_right hS, mul_zero]
      push Not at hS; obtain ⟨j₀, hj₀⟩ := hS
      have h0 : negBinWeight L n Svec = 0 := by
        unfold negBinWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      simp [h0]
  rw [hrew] at hdis
  refine ⟨hdis.1, ?_⟩
  rw [hdis.2]
  have hrew2 : (fun u : Fin (n * L) → ℕ+ => pnatWordWeight u * F u) =
      fun u => if 3 * (n * L) < wordTotalSum u then pnatWordWeight u * (wordTotalSum u : ℝ) else 0 := by
    ext u; dsimp only [F]; split_ifs <;> ring
  rw [hrew2]
  exact tsum_pnatWordWeight_tail_sum_le (n * L)

/-- Average `ESC` entropy supply in the tail `[n * w, (n + k) * w)` of the prefix blocks. -/
theorem esc_avg_tail_entropy_lower_bound {p r L n k : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hk : 2 * Real.logb ((p ^ r : ℕ) : ℝ) 2 * (n : ℝ) ≤ (k : ℝ)) :
    let w := r * L
    Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
      (shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) -
       shannonH (fiberDistMod p r L n (n * w) hL S_pre))) ∧
    (n : ℝ) * avgLogChoose L - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - avgFiberH p r L (n * w) hL ≤
      ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre)) := by
  dsimp only
  set w := r * L
  have hs_top : Summable (fun S_pre : Fin n → ℕ =>
      negBinWeight L n S_pre * shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre)) :=
    summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ ((n + k) * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_bot : Summable (fun S_pre : Fin n → ℕ =>
      negBinWeight L n S_pre * shannonH (fiberDistMod p r L n (n * w) hL S_pre)) :=
    summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
      (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
  have hs_diff : Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
      (shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) -
       shannonH (fiberDistMod p r L n (n * w) hL S_pre))) := by
    simpa only [mul_sub] using hs_top.sub hs_bot
  refine ⟨hs_diff, ?_⟩
  have htsum_diff : (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre))) =
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre * shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre)) -
      avgFiberH p r L (n * w) hL := by
    simp_rw [mul_sub]
    rw [hs_top.tsum_sub hs_bot, avgFiberH_eq_of_le hp_odd hr hL le_rfl]
  rw [htsum_diff]
  have hlog := tsum_negBinWeight_sum_log_choose hL n
  have htail := tsum_negBinWeight_tail_sum_le (n := n) hL
  have hpt : ∀ S_pre : Fin n → ℕ,
      negBinWeight L n S_pre * (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) -
        (if 3 * (n * L) < ∑ j : Fin n, S_pre j then
          negBinWeight L n S_pre * ((∑ j : Fin n, S_pre j : ℕ) : ℝ) else 0) * Real.log 2 ≤
      negBinWeight L n S_pre * shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) := by
    intro S_pre
    by_cases hS : ∀ j : Fin n, L ≤ S_pre j
    · by_cases hT : ∑ j : Fin n, S_pre j ≤ 3 * (n * L)
      · have hnot : ¬ (3 * (n * L) < ∑ j : Fin n, S_pre j) := by omega
        rw [ite_eq_right hnot, zero_mul, sub_zero]
        have hesc := typical_set_ESC_nu_entropy hp hp_odd hr hL hn hk S_pre hS hT
        rw [hesc]
        have hsum_eq : (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) =
            ∑ j : Fin n, Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun j _ => ite_eq_left (hS j)
        rw [hsum_eq]
      · have hgt : 3 * (n * L) < ∑ j : Fin n, S_pre j := by omega
        rw [ite_eq_left hgt]
        have hbound_log : (∑ j : Fin n, if L ≤ S_pre j then Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) else 0) ≤
            ((∑ j : Fin n, S_pre j : ℕ) : ℝ) * Real.log 2 := by
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [ite_eq_left (hS j)]
          have hch : (S_pre j - 1).choose (L - 1) ≤ 2 ^ (S_pre j) := by
            have h1 : (S_pre j - 1).choose (L - 1) ≤ ∑ i ∈ Finset.range ((S_pre j - 1) + 1), (S_pre j - 1).choose i :=
              Finset.single_le_sum (f := fun i => (S_pre j - 1).choose i) (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by have := hS j; omega))
            rw [Nat.sum_range_choose] at h1
            exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
          have hchR : (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (S_pre j) := by exact_mod_cast hch
          calc Real.log (((S_pre j - 1).choose (L - 1) : ℕ) : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (S_pre j)) := Real.log_le_log (by exact_mod_cast Nat.choose_pos (by have := hS j; omega)) hchR
            _ = (S_pre j : ℝ) * Real.log 2 := Real.log_pow 2 (S_pre j)
        have h1 := mul_le_mul_of_nonneg_left hbound_log (negBinWeight_nonneg L n S_pre)
        have h2 : 0 ≤ negBinWeight L n S_pre * shannonH (fiberDistMod p r L n ((n + k) * w) hL S_pre) :=
          mul_nonneg (negBinWeight_nonneg L n S_pre) (shannonH_nonneg _)
        linarith
    · push Not at hS; obtain ⟨j₀, hj₀⟩ := hS
      have h0 : negBinWeight L n S_pre = 0 := by
        unfold negBinWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      simp [h0]
  have hsum_le := (hlog.1.sub (htail.1.mul_right (Real.log 2))).tsum_le_tsum hpt hs_top
  rw [hlog.1.tsum_sub (htail.1.mul_right (Real.log 2)), hlog.2, tsum_mul_right] at hsum_le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htail_mul : (∑' S_pre : Fin n → ℕ, if 3 * (n * L) < ∑ j : Fin n, S_pre j then
        negBinWeight L n S_pre * ((∑ j : Fin n, S_pre j : ℕ) : ℝ) else 0) * Real.log 2 ≤
      20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) := by
    have := mul_le_mul_of_nonneg_right htail.2 hlog2
    linarith
  linarith

/-- Standalone finite-`n` lower bound for Step 3 (extracted for modular, fast typechecking). -/
private theorem fiberEntropyRate_step_lb {p r L n k_n : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hk2 : 2 ≤ k_n)
    {ε κ : ℝ} (hε0 : 0 < ε) (hε_le_h : ε ≤ (1 - fiberEntropyRate p r L hL) / 4)
    (hκ_pos : 0 < κ)
    (hκ : ∀ α β : ProbDist (ZMod (p ^ (2 * (r * L)))),
      shannonH α ≤ (1 - ε) * ((2 * (r * L) : ℕ) : ℝ) * Real.log (p : ℝ) →
      ε * Real.log (p : ℝ) ≤ shannonH (projDist p (by have := Nat.mul_pos hr hL; omega : 1 ≤ 2 * (r * L)) β) →
      κ ≤ shannonH (convDist α β) - shannonH α) :
    let w := r * L
    let M := k_n * w
    let h_L := fiberEntropyRate p r L hL
    let E_τ := ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
      (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
       shannonH (fiberDistMod p r L n (n * w) hL S_pre))
    (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        (E_τ / ((M : ℝ) * Real.log (p : ℝ)) - ((2 * w : ℕ) : ℝ) / (M : ℝ) - ε) ≤
      (avgFiberH p r L ((n + k_n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL) / (M : ℝ) := by
  dsimp only
  set w := r * L
  set M := k_n * w
  set h_L := fiberEntropyRate p r L hL
  have hp3 : 3 ≤ p := by have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hd_le_M : 2 * w ≤ M := Nat.mul_le_mul_right w hk2
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdw_pos : (0 : ℝ) < ((2 * w : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdw_log_pos : (0 : ℝ) < ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) := mul_pos hdw_pos hlogp_pos
  have hadd_M_eq : n * w + M = (n + k_n) * w := by dsimp only [M]; ring
  have hadd_M : n * w + M ≤ (n + k_n) * w := hadd_M_eq.le
  have h16 := (fiberEntropyRate_props hp hp_odd hr hL).2.2.2
  have h1_sub_h : 0 ≤ (1 - h_L) / 4 := by linarith
  -- Define `P j` and `Q j` for `j : Fin (M - 2 * w + 1)`
  let I_σ : (j : Fin (M - 2 * w + 1)) → (Fin k_n → ℕ) → ZMod (p ^ j.1) → ℝ := fun j S_suf a =>
    if shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) (fiberDistMod p r L k_n M hL S_suf) a) ≤
      (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) then 1 else 0
  let p_suf : (j : Fin (M - 2 * w + 1)) → (Fin k_n → ℕ) → ℝ := fun j S_suf =>
    ∑ a : ZMod (p ^ j.1),
      projDist p (by omega : j.1 ≤ M) (fiberDistMod p r L k_n M hL S_suf) a * I_σ j S_suf a
  let P : Fin (M - 2 * w + 1) → ℝ := fun j =>
    ∑' S_suf : Fin k_n → ℕ, negBinWeight L k_n S_suf * p_suf j S_suf
  let I_τ : (j : Fin (M - 2 * w + 1)) → (Fin n → ℕ) → ZMod (p ^ (n * w)) → ZMod (p ^ j.1) → ℝ :=
    fun j S_pre x b =>
      if ε * Real.log (p : ℝ) ≤
        shannonH (projDist p (by omega : 1 ≤ 2 * w)
          (blockCondDist (by omega : j.1 + 2 * w ≤ M)
            (blockCondDist hadd_M (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) x) b))
      then 1 else 0
  let q_pre : (j : Fin (M - 2 * w + 1)) → (Fin n → ℕ) → ℝ := fun j S_pre =>
    ∑ x : ZMod (p ^ (n * w)), fiberDistMod p r L n (n * w) hL S_pre x *
      ∑ b : ZMod (p ^ j.1),
        projDist p (by omega : j.1 ≤ M)
          (blockCondDist hadd_M (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b
  let Q : Fin (M - 2 * w + 1) → ℝ := fun j =>
    ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre * q_pre j S_pre
  have hp_suf_bounds : ∀ j S_suf, 0 ≤ p_suf j S_suf ∧ p_suf j S_suf ≤ 1 := fun j S_suf => by
    constructor
    · refine Finset.sum_nonneg fun a _ => mul_nonneg ((projDist _ _ _).nonneg a) (by dsimp only [I_σ]; split_ifs <;> norm_num)
    · calc p_suf j S_suf
          ≤ ∑ a : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) (fiberDistMod p r L k_n M hL S_suf) a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by dsimp only [I_σ]; split_ifs <;> norm_num) ((projDist _ _ _).nonneg a)
        _ = 1 := by simp [(projDist _ _ _).sum_eq_one]
  have hq_pre_bounds : ∀ j S_pre, 0 ≤ q_pre j S_pre ∧ q_pre j S_pre ≤ 1 := fun j S_pre => by
    have hinner : ∀ x, 0 ≤ (∑ b : ZMod (p ^ j.1),
          projDist p (by omega : j.1 ≤ M)
            (blockCondDist hadd_M (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b) ∧
        (∑ b : ZMod (p ^ j.1),
          projDist p (by omega : j.1 ≤ M)
            (blockCondDist hadd_M (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) x) b * I_τ j S_pre x b) ≤ 1 := fun x => by
      constructor
      · refine Finset.sum_nonneg fun b _ => mul_nonneg ((projDist _ _ _).nonneg b) (by dsimp only [I_τ]; split_ifs <;> norm_num)
      · calc _ ≤ ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) _ b * 1 :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by dsimp only [I_τ]; split_ifs <;> norm_num) ((projDist _ _ _).nonneg b)
          _ = 1 := by simp [(projDist _ _ _).sum_eq_one]
    constructor
    · refine Finset.sum_nonneg fun x _ => mul_nonneg ((fiberDistMod _ _ _ _ _ _ _).nonneg x) (hinner x).1
    · calc q_pre j S_pre
          ≤ ∑ x : ZMod (p ^ (n * w)), fiberDistMod p r L n (n * w) hL S_pre x * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x).2 ((fiberDistMod _ _ _ _ _ _ _).nonneg x)
        _ = 1 := by simp [(fiberDistMod _ _ _ _ _ _ _).sum_eq_one]
  have hs_P : ∀ j, Summable (fun S_suf : Fin k_n → ℕ => negBinWeight L k_n S_suf * p_suf j S_suf) := fun j =>
    summable_negBinWeight_mul_bounded hL _ 1 (fun S => (hp_suf_bounds j S).1) (fun S => (hp_suf_bounds j S).2)
  have hs_Q : ∀ j, Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre * q_pre j S_pre) := fun j =>
    summable_negBinWeight_mul_bounded hL _ 1 (fun S => (hq_pre_bounds j S).1) (fun S => (hq_pre_bounds j S).2)
  have hQ_nn : ∀ j, 0 ≤ Q j := fun j => tsum_nonneg fun S_pre => mul_nonneg (negBinWeight_nonneg L n S_pre) (hq_pre_bounds j S_pre).1
  -- Step A: Pointwise + integrated `(1.7)` + Lemma 1.1 + Lemma 1.2 + unit-scaling invariance
  have hstepA : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j ≤
      avgFiberH p r L ((n + k_n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL := by
    have hs_nk : Summable (fun Svec : Fin (n + k_n) → ℕ =>
        negBinWeight L (n + k_n) Svec * shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL Svec)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ ((n + k_n) * w))) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_n : Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre * shannonH (fiberDistMod p r L n (n * w) hL S_pre)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_k : Summable (fun S_suf : Fin k_n → ℕ =>
        negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n M hL S_suf)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ M)) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    let lhs_pt : (Fin n → ℕ) × (Fin k_n → ℕ) → ℝ := fun q =>
      (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
        (negBinWeight L n q.1 * q_pre j q.1) * (negBinWeight L k_n q.2 * p_suf j q.2)
    let rhs_pt : (Fin n → ℕ) × (Fin k_n → ℕ) → ℝ := fun q =>
      negBinWeight L n q.1 * negBinWeight L k_n q.2 *
        (shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL (Fin.append q.1 q.2)) -
         shannonH (fiberDistMod p r L n (n * w) hL q.1) -
         shannonH (fiberDistMod p r L k_n M hL q.2))
    have hs_pair_j : ∀ j : Fin (M - 2 * w + 1),
        Summable (fun q : (Fin n → ℕ) × (Fin k_n → ℕ) =>
          (negBinWeight L n q.1 * q_pre j q.1) * (negBinWeight L k_n q.2 * p_suf j q.2)) := fun j =>
      summable_prod_mul
        (fun S_pre => negBinWeight L n S_pre * q_pre j S_pre)
        (fun S_suf => negBinWeight L k_n S_suf * p_suf j S_suf)
        (hs_Q j) (hs_P j)
        (fun S => mul_nonneg (negBinWeight_nonneg L n S) (hq_pre_bounds j S).1)
        (fun S => mul_nonneg (negBinWeight_nonneg L k_n S) (hp_suf_bounds j S).1)
    have hs_lhs : Summable lhs_pt :=
      (summable_sum fun j _ => hs_pair_j j).mul_left (κ / ((2 * w : ℕ) : ℝ))
    have htsum_lhs : ∑' q, lhs_pt q = (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j := by
      dsimp only [lhs_pt]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => hs_pair_j j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hs_Q j).tsum_mul_tsum (hs_P j) (hs_pair_j j), mul_comm]
    have hs_rhs1 : Summable (fun q : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        negBinWeight L n q.1 * negBinWeight L k_n q.2 *
          shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL (Fin.append q.1 q.2))) := by
      have hfun : (fun q : (Fin n → ℕ) × (Fin k_n → ℕ) =>
            negBinWeight L n q.1 * negBinWeight L k_n q.2 *
              shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL (Fin.append q.1 q.2))) =
          (fun Svec : Fin (n + k_n) → ℕ =>
            negBinWeight L (n + k_n) Svec * shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL Svec)) ∘
            ⇑(natAppendEquiv n k_n) := by
        ext ⟨S_pre, S_suf⟩
        simp only [Function.comp_apply, natAppendEquiv, Equiv.coe_fn_mk, negBinWeight_append]
      rw [hfun]; exact (natAppendEquiv n k_n).summable_iff.mpr hs_nk
    have hs_rhs2 : Summable (fun q : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        (negBinWeight L n q.1 * shannonH (fiberDistMod p r L n (n * w) hL q.1)) * negBinWeight L k_n q.2) :=
      summable_prod_mul
        (fun S_pre => negBinWeight L n S_pre * shannonH (fiberDistMod p r L n (n * w) hL S_pre))
        (negBinWeight L k_n) hs_n (summable_negBinWeight hL k_n)
        (fun S => mul_nonneg (negBinWeight_nonneg L n S) (shannonH_nonneg _)) (negBinWeight_nonneg L k_n)
    have hs_rhs3 : Summable (fun q : (Fin n → ℕ) × (Fin k_n → ℕ) =>
        negBinWeight L n q.1 * (negBinWeight L k_n q.2 * shannonH (fiberDistMod p r L k_n M hL q.2))) :=
      summable_prod_mul
        (negBinWeight L n)
        (fun S_suf => negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n M hL S_suf))
        (summable_negBinWeight hL n) hs_k
        (negBinWeight_nonneg L n) (fun S => mul_nonneg (negBinWeight_nonneg L k_n S) (shannonH_nonneg _))
    have hrhs_rew : rhs_pt = fun q =>
        (negBinWeight L n q.1 * negBinWeight L k_n q.2 *
          shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL (Fin.append q.1 q.2))) -
        ((negBinWeight L n q.1 * shannonH (fiberDistMod p r L n (n * w) hL q.1)) * negBinWeight L k_n q.2) -
        (negBinWeight L n q.1 * (negBinWeight L k_n q.2 * shannonH (fiberDistMod p r L k_n M hL q.2))) := by
      ext q; dsimp only [rhs_pt]; ring
    have hs_rhs : Summable rhs_pt := by rw [hrhs_rew]; exact (hs_rhs1.sub hs_rhs2).sub hs_rhs3
    have htsum_rhs : ∑' q, rhs_pt q =
        avgFiberH p r L ((n + k_n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL := by
      rw [hrhs_rew, (hs_rhs1.sub hs_rhs2).tsum_sub hs_rhs3, hs_rhs1.tsum_sub hs_rhs2]
      have h1 : (∑' q : (Fin n → ℕ) × (Fin k_n → ℕ),
            negBinWeight L n q.1 * negBinWeight L k_n q.2 *
              shannonH (fiberDistMod p r L (n + k_n) ((n + k_n) * w) hL (Fin.append q.1 q.2))) =
          avgFiberH p r L ((n + k_n) * w) hL := by
        rw [avgFiberH_eq_of_le (n := n + k_n) hp_odd hr hL le_rfl, ← (natAppendEquiv n k_n).tsum_eq]
        refine tsum_congr fun ⟨S_pre, S_suf⟩ => ?_
        simp only [natAppendEquiv, Equiv.coe_fn_mk, negBinWeight_append]
        rfl
      have h2 : (∑' q : (Fin n → ℕ) × (Fin k_n → ℕ),
            (negBinWeight L n q.1 * shannonH (fiberDistMod p r L n (n * w) hL q.1)) * negBinWeight L k_n q.2) =
          avgFiberH p r L (n * w) hL := by
        rw [← hs_n.tsum_mul_tsum (summable_negBinWeight hL k_n) hs_rhs2,
            tsum_negBinWeight hL k_n, mul_one, avgFiberH_eq_of_le (n := n) hp_odd hr hL le_rfl]
      have h3 : (∑' q : (Fin n → ℕ) × (Fin k_n → ℕ),
            negBinWeight L n q.1 * (negBinWeight L k_n q.2 * shannonH (fiberDistMod p r L k_n M hL q.2))) =
          avgFiberH p r L M hL := by
        rw [← (summable_negBinWeight hL n).tsum_mul_tsum hs_k hs_rhs3,
            tsum_negBinWeight hL n, one_mul, avgFiberH_eq_of_le (n := k_n) hp_odd hr hL le_rfl]
      rw [h1, h2, h3]
    have hpt_le : ∀ q : (Fin n → ℕ) × (Fin k_n → ℕ), lhs_pt q ≤ rhs_pt q := by
      rintro ⟨S_pre, S_suf⟩
      by_cases hpre : ∀ j : Fin n, L ≤ S_pre j
      · by_cases hsuf : ∀ j : Fin k_n, L ≤ S_suf j
        · dsimp only [lhs_pt, rhs_pt]
          have h17 := block_convolution_excess_pointwise (p := p) (r := r) (L := L) (n := n) (k := k_n)
            hp_odd hL S_pre S_suf hpre hsuf
          dsimp only at h17
          rw [h17]
          set T_n := ∑ j : Fin n, S_pre j
          set ν := fiberDistMod p r L n ((n + k_n) * w) hL S_pre
          set ν_0 := fiberDistMod p r L n (n * w) hL S_pre
          set σ_0 := fiberDistMod p r L k_n M hL S_suf
          set σ := mapDist (fun z : ZMod (p ^ M) => (invTwo (p ^ M)) ^ T_n * z) σ_0
          obtain ⟨u_unit, hu_unit⟩ := isUnit_pow_invTwo (N := p ^ M) hp_odd.pow T_n
          have hσ_u : σ = mapDist (fun z : ZMod (p ^ M) => (u_unit : ZMod (p ^ M)) * z) σ_0 := by
            dsimp only [σ]; congr 1; ext z; rw [hu_unit]
          have hlhs_fac : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
                (negBinWeight L n S_pre * q_pre j S_pre) * (negBinWeight L k_n S_suf * p_suf j S_suf) =
              negBinWeight L n S_pre * negBinWeight L k_n S_suf *
                ((κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), p_suf j S_suf * q_pre j S_pre) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hlhs_fac]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (negBinWeight_nonneg L n S_pre) (negBinWeight_nonneg L k_n S_suf))
          have hswap_x : (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), p_suf j S_suf * q_pre j S_pre =
              ∑ x : ZMod (p ^ (n * w)), ν_0 x *
                ((κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1),
                  p_suf j S_suf *
                    ∑ b : ZMod (p ^ j.1),
                      projDist p (by omega : j.1 ≤ M) (blockCondDist hadd_M ν x) b * I_τ j S_pre x b) := by
            dsimp only [q_pre, ν_0, ν]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hswap_x]
          refine Finset.sum_le_sum fun x _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (ν_0.nonneg x)
          set τ_x := blockCondDist hadd_M ν x
          have h11 := (lemma_1_1_zero_carry_multiscale_entropy hp hp3 (by omega : 1 ≤ 2 * w) hd_le_M σ τ_x).1
          refine le_trans ?_ h11
          have hrew_κ : (κ / ((2 * w : ℕ) : ℝ)) * (∑ j : Fin (M - 2 * w + 1),
                p_suf j S_suf * ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b) =
              (1 / ((2 * w : ℕ) : ℝ)) * (κ * ∑ j : Fin (M - 2 * w + 1),
                p_suf j S_suf * ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b) := by ring
          rw [hrew_κ]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hdw_pos.le)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          let f_ind : ℝ → ℝ := fun t => if t ≤ (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) then 1 else 0
          have hp_eq : p_suf j S_suf = ∑ a : ZMod (p ^ j.1),
              projDist p (by omega : j.1 ≤ M) σ a * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) := by
            rw [hσ_u, sum_blockCondDist_unit_scale (by omega : j.1 + 2 * w ≤ M) u_unit σ_0 f_ind]
          rw [hp_eq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          have hprob_nn : 0 ≤ projDist p (by omega : j.1 ≤ M) σ a * projDist p (by omega : j.1 ≤ M) τ_x b :=
            mul_nonneg ((projDist _ _ _).nonneg a) ((projDist _ _ _).nonneg b)
          have hrew_ab : κ * (projDist p (by omega : j.1 ≤ M) σ a * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) *
              (projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b)) =
              projDist p (by omega : j.1 ≤ M) σ a * projDist p (by omega : j.1 ≤ M) τ_x b *
                (κ * f_ind (shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)) * I_τ j S_pre x b) := by ring
          rw [hrew_ab]
          refine mul_le_mul_of_nonneg_left ?_ hprob_nn
          dsimp only [f_ind, I_τ, τ_x]
          by_cases hA : shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a) ≤
              (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)
          · by_cases hB : ε * Real.log (p : ℝ) ≤
              shannonH (projDist p (by omega : 1 ≤ 2 * w)
                (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b))
            · rw [ite_eq_left hA, ite_eq_left hB, mul_one, mul_one]
              exact hκ _ _ hA hB
            · rw [ite_eq_left hA, ite_eq_right hB, mul_zero]
              linarith [shannonH_le_convDist (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)
                (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b)]
          · rw [ite_eq_right hA, mul_zero, zero_mul]
            linarith [shannonH_le_convDist (blockCondDist (by omega : j.1 + 2 * w ≤ M) σ a)
              (blockCondDist (by omega : j.1 + 2 * w ≤ M) (blockCondDist hadd_M ν x) b)]
        · push Not at hsuf; obtain ⟨j₀, hj₀⟩ := hsuf
          have h0 : negBinWeight L k_n S_suf = 0 := by
            unfold negBinWeight
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            unfold negBin1; exact ite_eq_right (by omega)
          simp [lhs_pt, rhs_pt, h0]
      · push Not at hpre; obtain ⟨j₀, hj₀⟩ := hpre
        have h0 : negBinWeight L n S_pre = 0 := by
          unfold negBinWeight
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [lhs_pt, rhs_pt, h0]
    rw [← htsum_lhs, ← htsum_rhs]
    exact hs_lhs.tsum_le_tsum hpt_le hs_rhs
  -- Step B: Uniform lower bound `P j ≥ (1 - h_L) / 4` for all `j : Fin (M - 2 * w + 1)`
  have hstepB : ∀ j : Fin (M - 2 * w + 1), (1 - h_L) / 4 ≤ P j := by
    intro j
    have hp_markov : ∀ S_suf : Fin k_n → ℕ,
        1 - ε - (shannonH (fiberDistMod p r L k_n (j.1 + 2 * w) hL S_suf) -
                 shannonH (fiberDistMod p r L k_n j.1 hL S_suf)) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
          p_suf j S_suf := by
      intro S_suf
      set μ := fiberDistMod p r L k_n M hL S_suf
      have hsub := shannonH_projDist_sub (p := p) (M := M) (j := j.1) (d := 2 * w) (by omega) μ
      rw [projDist_fiberDistMod (r := r) hp_odd hL, projDist_fiberDistMod (r := r) hp_odd hL] at hsub
      rw [hsub, Finset.sum_div]
      have h1_sum : (1 - ε : ℝ) = ∑ a : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) μ a * (1 - ε) := by
        rw [← Finset.sum_mul, (projDist p (by omega : j.1 ≤ M) μ).sum_eq_one, one_mul]
      rw [h1_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_div_assoc, ← projDist_fiberDistMod (r := r) hp_odd hL (by omega : j.1 ≤ M) S_suf, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ ((projDist p (by omega : j.1 ≤ M) μ).nonneg a)
      dsimp only [I_σ]
      by_cases hA : shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) ≤
          (1 - ε) * ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)
      · rw [ite_eq_left hA]
        have hnn : 0 ≤ shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          div_nonneg (shannonH_nonneg _) hdw_log_pos.le
        linarith
      · rw [ite_eq_right hA]
        push Not at hA
        have hgt : 1 - ε < shannonH (blockCondDist (by omega : j.1 + 2 * w ≤ M) μ a) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by
          rw [lt_div_iff₀ hdw_log_pos]; linarith
        linarith
    have hs_top_j : Summable (fun S_suf : Fin k_n → ℕ =>
        negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n (j.1 + 2 * w) hL S_suf)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ (j.1 + 2 * w))) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_bot_j : Summable (fun S_suf : Fin k_n → ℕ =>
        negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n j.1 hL S_suf)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ j.1)) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_lb : Summable (fun S_suf : Fin k_n → ℕ =>
        negBinWeight L k_n S_suf * (1 - ε) -
          (negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n (j.1 + 2 * w) hL S_suf) -
           negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n j.1 hL S_suf)) /
          (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))) :=
      ((summable_negBinWeight hL k_n).mul_right (1 - ε)).sub ((hs_top_j.sub hs_bot_j).div_const _)
    have htsum_ge := hs_lb.tsum_le_tsum (fun S_suf => by
      have hm := mul_le_mul_of_nonneg_left (hp_markov S_suf) (negBinWeight_nonneg L k_n S_suf)
      have heq : negBinWeight L k_n S_suf * (1 - ε -
            (shannonH (fiberDistMod p r L k_n (j.1 + 2 * w) hL S_suf) -
             shannonH (fiberDistMod p r L k_n j.1 hL S_suf)) / (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))) =
          negBinWeight L k_n S_suf * (1 - ε) -
            (negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n (j.1 + 2 * w) hL S_suf) -
             negBinWeight L k_n S_suf * shannonH (fiberDistMod p r L k_n j.1 hL S_suf)) /
            (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by ring
      linarith) (hs_P j)
    rw [((summable_negBinWeight hL k_n).mul_right (1 - ε)).tsum_sub ((hs_top_j.sub hs_bot_j).div_const _),
        tsum_mul_right, tsum_negBinWeight hL k_n, one_mul, tsum_div_const, hs_top_j.tsum_sub hs_bot_j,
        ← avgFiberH_eq_of_le (n := k_n) hp_odd hr hL (by omega : j.1 + 2 * w ≤ k_n * w),
        ← avgFiberH_eq_of_le (n := k_n) hp_odd hr hL (by omega : j.1 ≤ k_n * w)] at htsum_ge
    have h16j := h16 j.1
    have hdiv_le : (avgFiberH p r L (j.1 + 2 * w) hL - avgFiberH p r L j.1 hL) /
        (((2 * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ (1 + h_L) / 2 := by
      rw [div_le_iff₀ hdw_log_pos]
      have h2w : ((2 * w : ℕ) : ℝ) = 2 * (w : ℝ) := by push_cast; ring
      rw [h2w]
      linarith
    linarith
  -- Step C: Lower bound `∑ j, Q j ≥ E_τ / log p - 2 * w - M * ε`
  have hstepC :
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
        ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε ≤
      ∑ j : Fin (M - 2 * w + 1), Q j := by
    have hq_sum_lb : ∀ S_pre : Fin n → ℕ,
        (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε ≤
        ∑ j : Fin (M - 2 * w + 1), q_pre j S_pre := by
      intro S_pre
      set ν := fiberDistMod p r L n ((n + k_n) * w) hL S_pre
      set ν_0 := fiberDistMod p r L n (n * w) hL S_pre
      have hproj_ν : projDist p (by omega : n * w ≤ (n + k_n) * w) ν = ν_0 :=
        projDist_fiberDistMod (r := r) hp_odd hL _ _
      have hchain_ν := shannonH_projDist_sub (p := p) (M := (n + k_n) * w) (j := n * w) (d := M) hadd_M ν
      have htop_ν : shannonH (projDist p hadd_M ν) = shannonH ν := by
        have hbij : Function.Bijective (projHom p hadd_M) := by
          have heq_f : (projHom p hadd_M : ZMod (p ^ ((n + k_n) * w)) → ZMod (p ^ (n * w + M))) =
              zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm) := by
            ext y
            have h1 : projHom p hadd_M y = (y.val : ZMod (p ^ (n * w + M))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
            have h2 : zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm) y = (y.val : ZMod (p ^ (n * w + M))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
            rw [h1, h2]
          rw [heq_f]; exact (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_M_eq.symm)).bijective
        exact shannonH_mapDist_bijective hbij ν
      rw [htop_ν, hproj_ν] at hchain_ν
      dsimp only [q_pre]
      rw [Finset.sum_comm, hchain_ν, Finset.sum_div]
      have hconst_sum : ((2 * w : ℕ) : ℝ) + (M : ℝ) * ε =
          ∑ x : ZMod (p ^ (n * w)), ν_0 x * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) := by
        rw [← Finset.sum_mul, ν_0.sum_eq_one, one_mul]
      have hlhs_rew : (∑ x : ZMod (p ^ (n * w)), ν_0 x * shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ)) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε =
          ∑ x : ZMod (p ^ (n * w)), ν_0 x *
            (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) := by
        have h1 : (∑ x : ZMod (p ^ (n * w)), ν_0 x * shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ)) -
            (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) =
            ∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε)) := by
          conv_lhs => rw [hconst_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : (∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε))) =
            ∑ x : ZMod (p ^ (n * w)), ν_0 x *
              (shannonH (blockCondDist hadd_M ν x) / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) :=
          Finset.sum_congr rfl fun x _ => by ring
        linarith
      rw [hlhs_rew]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (ν_0.nonneg x)
      set τ_x := blockCondDist hadd_M ν x
      have hj_lb : ∀ j : Fin (M - 2 * w + 1),
          (shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) / Real.log (p : ℝ) - ε ≤
            ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b := by
        intro j
        rw [shannonH_projDist_sub (by omega : j.1 + 1 ≤ M) τ_x, Finset.sum_div]
        have hε_sum : ε = ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * ε := by
          rw [← Finset.sum_mul, (projDist p (by omega : j.1 ≤ M) τ_x).sum_eq_one, one_mul]
        rw [hε_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [mul_div_assoc, ← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ((projDist p (by omega : j.1 ≤ M) τ_x).nonneg b)
        dsimp only [I_τ]
        rw [projDist_blockCondDist (by omega : j.1 + 2 * w ≤ M) (by omega : 1 ≤ 2 * w)]
        by_cases hB : ε * Real.log (p : ℝ) ≤ shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b)
        · rw [ite_eq_left hB]
          have hcard : shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b) ≤ Real.log (p : ℝ) := by
            simpa [ZMod.card] using shannonH_le_log_card (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b)
          have hle1 : shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b) / Real.log (p : ℝ) ≤ 1 :=
            (div_le_one hlogp_pos).mpr hcard
          linarith
        · rw [ite_eq_right hB]
          push Not at hB
          have hlt_ε : shannonH (blockCondDist (by omega : j.1 + 1 ≤ M) τ_x b) / Real.log (p : ℝ) < ε :=
            (div_lt_iff₀ hlogp_pos).mpr hB
          linarith
      have htele : ∑ j : Fin (M - 2 * w + 1),
            (shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) =
          shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) := by
        let f : ℕ → ℝ := fun m => if h : m ≤ M then shannonH (projDist p h τ_x) else 0
        have hterm : ∀ j : Fin (M - 2 * w + 1),
            shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x) =
              f (j.1 + 1) - f j.1 := fun j => by
          dsimp only [f]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        simp_rw [hterm]
        rw [Fin.sum_univ_eq_sum_range (fun m => f (m + 1) - f m) (M - 2 * w + 1),
            Finset.sum_range_sub f (M - 2 * w + 1)]
        have hf0 : f 0 = 0 := by
          dsimp only [f]; rw [dite_eq_left (Nat.zero_le M)]
          have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
          exact shannonH_subsingleton _
        rw [hf0, sub_zero]
        dsimp only [f]
        rw [dite_eq_left (by omega : M - 2 * w + 1 ≤ M)]
      have htop_loss : shannonH τ_x - shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) ≤
          ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ) := by
        have h1 := shannonH_projDist_le_add (p := p) (M := M) (a := M - 2 * w + 1) (b := M) (by omega) le_rfl τ_x
        rw [projDist_id] at h1
        have hsub_le : ((M - (M - 2 * w + 1) : ℕ) : ℝ) ≤ ((2 * w : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M - (M - 2 * w + 1) ≤ 2 * w)
        linarith [mul_le_mul_of_nonneg_right hsub_le hlogp_pos.le]
      have hcount_le : ((M - 2 * w + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : M - 2 * w + 1 ≤ M)
      calc shannonH τ_x / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε
          ≤ shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) / Real.log (p : ℝ) -
              ((M - 2 * w + 1 : ℕ) : ℝ) * ε := by
            have hdiv_loss : shannonH τ_x / Real.log (p : ℝ) - ((2 * w : ℕ) : ℝ) ≤
                shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) / Real.log (p : ℝ) := by
              have hdiv1 := (div_le_iff₀ hlogp_pos).mpr (by linarith [htop_loss] :
                shannonH τ_x - shannonH (projDist p (by omega : M - 2 * w + 1 ≤ M) τ_x) ≤ ((2 * w : ℕ) : ℝ) * Real.log (p : ℝ))
              rw [sub_div] at hdiv1; linarith
            nlinarith [hcount_le, hε0]
        _ = ∑ j : Fin (M - 2 * w + 1),
              ((shannonH (projDist p (by omega : j.1 + 1 ≤ M) τ_x) - shannonH (projDist p (by omega : j.1 ≤ M) τ_x)) / Real.log (p : ℝ) - ε) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, htele, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin (M - 2 * w + 1), ∑ b : ZMod (p ^ j.1), projDist p (by omega : j.1 ≤ M) τ_x b * I_τ j S_pre x b :=
            Finset.sum_le_sum fun j _ => hj_lb j
    have hs_top_pre : Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre * shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ ((n + k_n) * w))) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hs_bot_pre : Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre * shannonH (fiberDistMod p r L n (n * w) hL S_pre)) :=
      summable_negBinWeight_mul_bounded hL _ (Real.log (Fintype.card (ZMod (p ^ (n * w))) : ℝ))
        (fun _ => shannonH_nonneg _) (fun _ => shannonH_le_log_card _)
    have hESC_s : Summable (fun S_pre : Fin n → ℕ => negBinWeight L n S_pre *
        (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre))) := by
      simpa only [mul_sub] using hs_top_pre.sub hs_bot_pre
    have hs_lhs_Q : Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre *
          (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
           shannonH (fiberDistMod p r L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
        negBinWeight L n S_pre * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε)) :=
      (hESC_s.div_const (Real.log (p : ℝ))).sub ((summable_negBinWeight hL n).mul_right _)
    have hs_rhs_Q : Summable (fun S_pre : Fin n → ℕ => ∑ j : Fin (M - 2 * w + 1), negBinWeight L n S_pre * q_pre j S_pre) :=
      summable_sum fun j _ => hs_Q j
    have htsum_Q := hs_lhs_Q.tsum_le_tsum (fun S_pre => by
      have hm := mul_le_mul_of_nonneg_left (hq_sum_lb S_pre) (negBinWeight_nonneg L n S_pre)
      rw [Finset.mul_sum] at hm
      have heq : negBinWeight L n S_pre *
            ((shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
              shannonH (fiberDistMod p r L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
              ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) =
          negBinWeight L n S_pre *
            (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
             shannonH (fiberDistMod p r L n (n * w) hL S_pre)) / Real.log (p : ℝ) -
          negBinWeight L n S_pre * (((2 * w : ℕ) : ℝ) + (M : ℝ) * ε) := by ring
      linarith) hs_rhs_Q
    rw [Summable.tsum_finsetSum (fun j _ => hs_Q j),
        (hESC_s.div_const (Real.log (p : ℝ))).tsum_sub ((summable_negBinWeight hL n).mul_right _),
        tsum_div_const, tsum_mul_right, tsum_negBinWeight hL n, one_mul] at htsum_Q
    linarith
  have hPQ_ge : ((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j ≤ ∑ j : Fin (M - 2 * w + 1), P j * Q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hstepB j) (hQ_nn j)
  have hcomb1 : (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
             shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) ≤
      avgFiberH p r L ((n + k_n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL := by
    have hcoef : 0 ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) :=
      mul_nonneg (div_nonneg hκ_pos.le hdw_pos.le) h1_sub_h
    calc (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * _
        ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j :=
          mul_le_mul_of_nonneg_left hstepC hcoef
      _ = (κ / ((2 * w : ℕ) : ℝ)) * (((1 - h_L) / 4) * ∑ j : Fin (M - 2 * w + 1), Q j) := by ring
      _ ≤ (κ / ((2 * w : ℕ) : ℝ)) * ∑ j : Fin (M - 2 * w + 1), P j * Q j :=
          mul_le_mul_of_nonneg_left hPQ_ge (div_nonneg hκ_pos.le hdw_pos.le)
      _ ≤ avgFiberH p r L ((n + k_n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL := hstepA
  have hdivM := div_le_div_of_nonneg_right hcomb1 hM_pos.le
  have hlhs_div : (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
             shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / Real.log (p : ℝ) -
          ((2 * w : ℕ) : ℝ) - (M : ℝ) * ε) / (M : ℝ) =
      (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
        ((∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
            (shannonH (fiberDistMod p r L n ((n + k_n) * w) hL S_pre) -
             shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / ((M : ℝ) * Real.log (p : ℝ)) -
          ((2 * w : ℕ) : ℝ) / (M : ℝ) - ε) := by
    field_simp [hM_pos.ne', hlogp_pos.ne']
  linarith

/-- **Wave 246D Step 3 (Unconditional Fixed-`L` Fiber Entropy Rate Lower Bound):**
For every odd prime `p`, every `r ≥ 1`, and every `L ≥ 1`:
`min 1 (avgLogChoose L / (r * L * Real.log p)) ≤ fiberEntropyRate p r L`. -/
theorem fiberEntropyRate_ge_min {p r L : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    min 1 (avgLogChoose L / (((r * L : ℕ) : ℝ) * Real.log (p : ℝ))) ≤
      fiberEntropyRate p r L hL := by
  set w := r * L
  set h_L := fiberEntropyRate p r L hL
  set R_bar := avgLogChoose L
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hprops := fiberEntropyRate_props hp hp_odd hr hL
  have hh0 : 0 ≤ h_L := hprops.1.1
  have htend_f : Filter.Tendsto
      (fun m : ℕ => avgFiberH p r L (m * w) hL / ((m : ℝ) * ((w : ℝ) * Real.log (p : ℝ))))
      Filter.atTop (nhds h_L) := hprops.2.2.1
  by_contra hlt
  push Not at hlt
  have hh_lt1 : h_L < 1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh_ltR : h_L < R_bar / ((w : ℝ) * Real.log (p : ℝ)) := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpr_gt1 : (1 : ℝ) < ((p ^ r : ℕ) : ℝ) := by
    have h3 : 3 ≤ p ^ r := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hr)
    exact_mod_cast (by omega : 1 < p ^ r)
  set α_q : ℝ := 2 * Real.logb ((p ^ r : ℕ) : ℝ) 2
  have hα_pos : 0 < α_q := by
    dsimp only [α_q]
    have hlb : 0 < Real.logb ((p ^ r : ℕ) : ℝ) 2 := Real.logb_pos hpr_gt1 (by norm_num)
    linarith
  set δ_0 : ℝ := (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L) / α_q
  have hδ_pos : 0 < δ_0 := div_pos (by linarith) hα_pos
  set ε : ℝ := min ((1 - h_L) / 4) (δ_0 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_h : ε ≤ (1 - h_L) / 4 := min_le_left _ _
  have hε_le_δ : ε ≤ δ_0 / 4 := min_le_right _ _
  obtain ⟨κ, hκ_pos, hκ⟩ := lemma_1_2_uniform_convolution_entropy_growth
    (p := p) (d := 2 * w) hp hp3 (by omega : 1 ≤ 2 * w) hε0 hε1
  let k : ℕ → ℕ := fun n => Nat.ceil (α_q * (n : ℝ)) + 2
  have hk_ge2 : ∀ n : ℕ, 2 ≤ k n := fun n => Nat.le_add_left 2 _
  have hk_ge_α : ∀ n : ℕ, α_q * (n : ℝ) ≤ (k n : ℝ) := fun n => by
    dsimp only [k]; push_cast
    linarith [Nat.le_ceil (α_q * (n : ℝ))]
  have hk_le_α : ∀ n : ℕ, (k n : ℝ) ≤ α_q * (n : ℝ) + 3 := fun n => by
    dsimp only [k]; push_cast
    have hnn : 0 ≤ α_q * (n : ℝ) := mul_nonneg hα_pos.le (Nat.cast_nonneg n)
    have hlt1 := Nat.ceil_lt_add_one hnn
    linarith
  have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / α_q)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (b : ℝ) ≤ (k n : ℝ) := by
      have h2 : (b : ℝ) / α_q < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have h3 := (div_lt_iff₀ hα_pos).mp h2
      linarith [hk_ge_α n]
    exact Nat.cast_le.mp h1
  have hnk_atTop : Filter.Tendsto (fun n => n + k n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; exact ⟨b, fun n hn => by omega⟩
  have htend_k_div_n : Filter.Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds α_q) := by
    have h0 : Filter.Tendsto (fun n : ℕ => α_q + 3 / (n : ℝ)) Filter.atTop (nhds (α_q + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos]; exact hk_ge_α n⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
        exact hk_le_α n⟩)
  have htend_n_div_k : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (k n : ℝ)) Filter.atTop (nhds (α_q⁻¹)) := by
    have hinv := htend_k_div_n.inv₀ hα_pos.ne'
    have hfun : (fun n : ℕ => ((k n : ℝ) / (n : ℝ))⁻¹) = fun n : ℕ => (n : ℝ) / (k n : ℝ) := by
      ext n; rw [inv_div]
    rwa [hfun] at hinv
  have hmain_lb : ∀ n : ℕ, 1 ≤ n →
      let M := k n * w
      let E_τ := ∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
        (shannonH (fiberDistMod p r L n ((n + k n) * w) hL S_pre) -
         shannonH (fiberDistMod p r L n (n * w) hL S_pre))
      (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
          (E_τ / ((M : ℝ) * Real.log (p : ℝ)) - ((2 * w : ℕ) : ℝ) / (M : ℝ) - ε) ≤
        (avgFiberH p r L ((n + k n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L M hL) / (M : ℝ) :=
    fun n _ => fiberEntropyRate_step_lb hp hp_odd hr hL (hk_ge2 n) hε0 hε_le_h hκ_pos hκ
  -- Step D: Take `n → ∞`! LHS has strictly positive limit `≥ c > 0`, while RHS tends to `0`!
  let rhsSeq : ℕ → ℝ := fun n =>
    (avgFiberH p r L ((n + k n) * w) hL - avgFiberH p r L (n * w) hL - avgFiberH p r L (k n * w) hL) /
      ((k n * w : ℕ) : ℝ)
  have htend_rhs : Filter.Tendsto rhsSeq Filter.atTop (nhds 0) := by
    let f : ℕ → ℝ := fun m => avgFiberH p r L (m * w) hL / ((m : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))
    have hf_nk : Filter.Tendsto (fun n => f (n + k n)) Filter.atTop (nhds h_L) := htend_f.comp hnk_atTop
    have hf_k : Filter.Tendsto (fun n => f (k n)) Filter.atTop (nhds h_L) := htend_f.comp hk_atTop
    have htend_expr : Filter.Tendsto
        (fun n : ℕ => (((n : ℝ) / (k n : ℝ) + 1) * f (n + k n) - ((n : ℝ) / (k n : ℝ)) * f n - f (k n)) * Real.log (p : ℝ))
        Filter.atTop (nhds (((α_q⁻¹ + 1) * h_L - α_q⁻¹ * h_L - h_L) * Real.log (p : ℝ))) :=
      (((htend_n_div_k.add tendsto_const_nhds).mul hf_nk).sub (htend_n_div_k.mul htend_f)).sub hf_k
        |>.mul_const (Real.log (p : ℝ))
    have hzero_lim : ((α_q⁻¹ + 1) * h_L - α_q⁻¹ * h_L - h_L) * Real.log (p : ℝ) = 0 := by ring
    rw [hzero_lim] at htend_expr
    refine htend_expr.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_ge2 n; omega)
    have hnk_ne : ((n + k n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
    dsimp only [rhsSeq, f]
    push_cast
    field_simp [hn_ne, hk_ne, hnk_ne, hw_ne, hlogp_pos.ne']
  -- Meanwhile, our lower bound converges to `(κ / (2 * w)) * ((1 - h_L) / 4) * (δ_0 - ε) > 0`!
  let lbSeq : ℕ → ℝ := fun n =>
    (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) *
      (((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε)
  have htend_lb : Filter.Tendsto lbSeq Filter.atTop
      (nhds ((κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * (δ_0 - ε))) := by
    have ht1 : Filter.Tendsto
        (fun n : ℕ => ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))))
        Filter.atTop (nhds (α_q⁻¹ * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L))) :=
      htend_n_div_k.mul (tendsto_const_nhds.sub htend_f)
    have hδ_eq : α_q⁻¹ * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) - h_L) = δ_0 := by
      dsimp only [δ_0]; ring
    rw [hδ_eq] at ht1
    have ht2 : Filter.Tendsto
        (fun n : ℕ => 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)))
        Filter.atTop (nhds 0) := by
      have hpow0 : Filter.Tendsto (fun n : ℕ => (63 / 64 : ℝ) ^ (n * L)) Filter.atTop (nhds 0) := by
        have hbase : Filter.Tendsto (fun m : ℕ => (63 / 64 : ℝ) ^ m) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        refine hbase.comp ?_
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hL)⟩
      have hnum : Filter.Tendsto (fun n : ℕ => 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L)) Filter.atTop (nhds 0) := by
        simpa using hpow0.const_mul (20 * Real.log 2)
      have hden : Filter.Tendsto (fun n : ℕ => (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ))) Filter.atTop Filter.atTop := by
        have hkw : Filter.Tendsto (fun n : ℕ => ((k n * w : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun n : ℕ => k n * w) Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hk_atTop) b
            exact ⟨N, fun n hn => le_trans (hN n hn) (Nat.le_mul_of_pos_right _ hw_pos)⟩
          exact tendsto_natCast_atTop_atTop.comp h1
        exact hkw.atTop_mul_const hlogp_pos
      exact hnum.div_atTop hden
    have ht3 : Filter.Tendsto (fun n : ℕ => ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have hkw : Filter.Tendsto (fun n : ℕ => ((k n * w : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun n : ℕ => k n * w) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hk_atTop) b
          exact ⟨N, fun n hn => le_trans (hN n hn) (Nat.le_mul_of_pos_right _ hw_pos)⟩
        exact tendsto_natCast_atTop_atTop.comp h1
      exact tendsto_const_nhds.div_atTop hkw
    have hall := (((ht1.sub ht2).sub ht3).sub (tendsto_const_nhds (x := ε))).const_mul ((κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4))
    simpa only [sub_zero] using hall
  have hle_ev : ∀ᶠ n in Filter.atTop, lbSeq n ≤ rhsSeq n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have h1 := hmain_lb n hn
    dsimp only at h1
    have hESC := (esc_avg_tail_entropy_lower_bound hp hp_odd hr hL hn (hk_ge_α n)).2
    have hM_pos : (0 : ℝ) < ((k n * w : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by have := hk_ge2 n; omega) hw_pos)
    have hMlog_pos : (0 : ℝ) < ((k n * w : ℕ) : ℝ) * Real.log (p : ℝ) := mul_pos hM_pos hlogp_pos
    have hdiv_ESC : ((n : ℝ) * R_bar - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - avgFiberH p r L (n * w) hL) /
        (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
          (shannonH (fiberDistMod p r L n ((n + k n) * w) hL S_pre) -
           shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) :=
      div_le_div_of_nonneg_right hESC hMlog_pos.le
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk_ge2 n; omega)
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
    have hrew_ESC : ((n : ℝ) * R_bar - 20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) - avgFiberH p r L (n * w) hL) /
        (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) =
        ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      push_cast; field_simp [hn_ne, hk_ne, hw_ne, hlogp_pos.ne']; ring
    have hcoef_nn : 0 ≤ (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) :=
      mul_nonneg (div_nonneg hκ_pos.le (Nat.cast_nonneg _)) (by linarith)
    have hstep := mul_le_mul_of_nonneg_left (by linarith [hdiv_ESC, hrew_ESC] :
      ((n : ℝ) / (k n : ℝ)) * (R_bar / ((w : ℝ) * Real.log (p : ℝ)) -
          avgFiberH p r L (n * w) hL / ((n : ℝ) * ((w : ℝ) * Real.log (p : ℝ)))) -
        20 * Real.log 2 * (63 / 64 : ℝ) ^ (n * L) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε ≤
      (∑' S_pre : Fin n → ℕ, negBinWeight L n S_pre *
          (shannonH (fiberDistMod p r L n ((n + k n) * w) hL S_pre) -
           shannonH (fiberDistMod p r L n (n * w) hL S_pre))) / (((k n * w : ℕ) : ℝ) * Real.log (p : ℝ)) -
        ((2 * w : ℕ) : ℝ) / ((k n * w : ℕ) : ℝ) - ε) hcoef_nn
    exact le_trans hstep h1
  have hlim_le := le_of_tendsto_of_tendsto htend_lb htend_rhs hle_ev
  have hlim_pos : 0 < (κ / ((2 * w : ℕ) : ℝ)) * ((1 - h_L) / 4) * (δ_0 - ε) := by
    have h1 : 0 < κ / ((2 * w : ℕ) : ℝ) := div_pos hκ_pos (Nat.cast_pos.mpr (by omega))
    have h2 : 0 < (1 - h_L) / 4 := by linarith
    have h3 : 0 < δ_0 - ε := by linarith
    exact mul_pos (mul_pos h1 h2) h3
  linarith

/-- Elementary `log (3 * L + 2) / L → 0` via `log t = 2 * log (√t) ≤ 2 * √t`. -/
lemma tendsto_log_three_mul_add_two_div :
    Filter.Tendsto (fun L : ℕ => Real.log ((3 * L + 2 : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt_div : Filter.Tendsto (fun L : ℕ => 2 * Real.sqrt ((3 * L + 2 : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun L : ℕ => 2 * Real.sqrt (3 / (L : ℝ) + 2 / ((L : ℝ) ^ 2))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℕ => 3 / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun L : ℕ => 2 / ((L : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
        have h2a : Filter.Tendsto (fun L : ℕ => 2 / (L : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h2b : Filter.Tendsto (fun L : ℕ => 1 / (L : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hm := h2a.mul h2b
        rw [mul_zero] at hm
        exact hm.congr fun L => by ring
      have h3 : Filter.Tendsto (fun L : ℕ => Real.sqrt (3 / (L : ℝ) + 2 / ((L : ℝ) ^ 2))) Filter.atTop (nhds (Real.sqrt (0 + 0))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (h1.add h2)
      simpa using h3.const_mul 2
    refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have heq : (3 / (L : ℝ) + 2 / (L : ℝ) ^ 2) = ((3 * L + 2 : ℕ) : ℝ) / (L : ℝ) ^ 2 := by
      push_cast; field_simp [hL_pos.ne']
    rw [heq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hL_pos.le]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_div
    (Filter.eventually_atTop.mpr ⟨1, fun L hL =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * L + 2))) (Nat.cast_nonneg L)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine div_le_div_of_nonneg_right ?_ hL_pos.le
  set t : ℝ := ((3 * L + 2 : ℕ) : ℝ)
  have ht_pos : 0 < t := Nat.cast_pos.mpr (by omega)
  have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt ht_pos.le, Real.log_pow]
    norm_num
  rw [hlog_sq]
  have hle : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
  linarith

/-- **Core Unconditional Increment Limit:** For every odd prime `p` and every `r ≥ 1` (`q := p ^ r`),
the supremum of the 1-step increments `ΔH q (m + 1)` equals `min (Real.log q) (Real.log 4)`. -/
theorem syrDist_increment_sup_eq {p r : ℕ} [NeZero (p ^ r)]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) :
    (⨆ m : ℕ, (shannonH (syrDist (p ^ r) (m + 1)) - shannonH (syrDist (p ^ r) m))) =
      min (Real.log ((p ^ r : ℕ) : ℝ)) (Real.log 4) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set q := p ^ r
  have hq_odd : Odd q := hp_odd.pow
  have hq_gt1 : 1 < q := by
    have h2 := hp.one_lt
    calc 1 < p := h2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_gt1)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq_eq : Real.log (q : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
    dsimp only [q]; rw [Nat.cast_pow, Real.log_pow]
  have hH0 : shannonH (syrDist q 0) = 0 := by
    have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    exact shannonH_subsingleton _
  have hmono : Monotone fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) :=
    monotone_nat_of_le_succ fun m => ΔH_mono hq_odd (Nat.succ_pos m)
  have hbdd : ∀ m : ℕ, shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) ≤
      min (Real.log (q : ℝ)) (Real.log 4) := fun m =>
    le_min (ΔH_le_log_q hq_odd (Nat.succ_pos m)) (ΔH_le_log_four hq_odd (Nat.succ_pos m))
  have hces := monotone_diff_cesaro hH0 hmono hbdd
  set L_inf := ⨆ m : ℕ, (shannonH (syrDist q (m + 1)) - shannonH (syrDist q m))
  have hupper : L_inf ≤ min (Real.log (q : ℝ)) (Real.log 4) := ciSup_le hbdd
  -- For EVERY `L ≥ 1`, `min 1 (avgLogChoose L / (L * log q)) ≤ fiberEntropyRate p r L ≤ L_inf / log q`
  have hL_le : ∀ L : ℕ, 1 ≤ L →
      min 1 (((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) / ((L : ℝ) * Real.log (q : ℝ))) ≤
        L_inf / Real.log (q : ℝ) := by
    intro L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hdenom_eq : (((r * L : ℕ) : ℝ) * Real.log (p : ℝ)) = (L : ℝ) * Real.log (q : ℝ) := by
      rw [Nat.cast_mul, hlogq_eq]; ring
    have h1 : min 1 (((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) / ((L : ℝ) * Real.log (q : ℝ))) ≤
        fiberEntropyRate p r L hL := by
      refine le_trans ?_ (fiberEntropyRate_ge_min hp hp_odd hr hL)
      rw [hdenom_eq]
      exact min_le_min_left 1 (div_le_div_of_nonneg_right (avgLogChoose_ge hL) (mul_pos hL_pos hlogq_pos).le)
    -- Show `fiberEntropyRate p r L hL ≤ L_inf / Real.log q` by comparing limits along `m = n * L`!
    have h2 : fiberEntropyRate p r L hL ≤ L_inf / Real.log (q : ℝ) := by
      have ht_fib := (fiberEntropyRate_props hp hp_odd hr hL).2.2.1
      have ht_syr_sub : Filter.Tendsto (fun n : ℕ => shannonH (syrDist q (n * L)) / ((n * L : ℕ) : ℝ))
          Filter.atTop (nhds L_inf) := by
        refine hces.2.2.comp ?_
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hL)⟩
      have ht_syr := ht_syr_sub.div_const (Real.log (q : ℝ))
      refine le_of_tendsto_of_tendsto ht_fib ht_syr (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have hconc := avgFiberH_le_shannonH_syrDist (p := p) (r := r) (L := L) (n := n) hp_odd hr hL
      have hden_eq : (n : ℝ) * (((r * L : ℕ) : ℝ) * Real.log (p : ℝ)) = ((n * L : ℕ) : ℝ) * Real.log (q : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hlogq_eq]; ring
      dsimp only
      rw [hden_eq, div_div]
      exact div_le_div_of_nonneg_right hconc (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hn hL)) hlogq_pos).le
    exact le_trans h1 h2
  -- Take `L → ∞` in `hL_le`!
  have htend_rhs_L : Filter.Tendsto
      (fun L : ℕ => min 1 (((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) / ((L : ℝ) * Real.log (q : ℝ))))
      Filter.atTop (nhds (min 1 (Real.log 4 / Real.log (q : ℝ)))) := by
    have ht_inner : Filter.Tendsto
        (fun L : ℕ => (Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) / (L : ℝ) - 20 * Real.log 2 / (L : ℝ)) / Real.log (q : ℝ))
        Filter.atTop (nhds (Real.log 4 / Real.log (q : ℝ))) := by
      have h20 : Filter.Tendsto (fun L : ℕ => 20 * Real.log 2 / (L : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := ((tendsto_const_nhds (x := Real.log 4)).sub tendsto_log_three_mul_add_two_div).sub h20
      simpa only [sub_zero] using hsub.div_const (Real.log (q : ℝ))
    have ht_eq : Filter.Tendsto
        (fun L : ℕ => ((L : ℝ) * Real.log 4 - Real.log ((3 * L + 2 : ℕ) : ℝ) - 20 * Real.log 2) / ((L : ℝ) * Real.log (q : ℝ)))
        Filter.atTop (nhds (Real.log 4 / Real.log (q : ℝ))) := by
      refine ht_inner.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hL_ne, hlogq_pos.ne']
    exact tendsto_const_nhds.min ht_eq
  have hlower_div : min 1 (Real.log 4 / Real.log (q : ℝ)) ≤ L_inf / Real.log (q : ℝ) :=
    le_of_tendsto htend_rhs_L (Filter.eventually_atTop.mpr ⟨1, hL_le⟩)
  have hlower : min (Real.log (q : ℝ)) (Real.log 4) ≤ L_inf := by
    have hmul := mul_le_mul_of_nonneg_right hlower_div hlogq_pos.le
    rw [div_mul_cancel₀ _ hlogq_pos.ne', min_mul_of_nonneg _ _ hlogq_pos.le,
        one_mul, div_mul_cancel₀ _ hlogq_pos.ne'] at hmul
    exact hmul
  exact le_antisymm hupper hlower

/-- **LANDMARK UNCONDITIONAL THEOREM 1A (`theorem_exact_syracuse_entropy_dimension`):**
For EVERY odd prime `p` (`Nat.Prime p`, `Odd p`) and EVERY `r ≥ 1` (`q := p ^ r`),
the exact entropy dimension of Tao's `q`-adic Syracuse measure `μ_q` equals
`min 1 (Real.log 4 / Real.log q)` — **100% UNCONDITIONALLY (ZERO Tao Prop. 1.14, ZERO custom axioms!)**. -/
theorem theorem_exact_syracuse_entropy_dimension {p r : ℕ} [NeZero (p ^ r)]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist (p ^ r) m) / ((m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)))
      Filter.atTop
      (nhds (min 1 (Real.log 4 / Real.log ((p ^ r : ℕ) : ℝ)))) := by
  set q := p ^ r
  have hq_odd : Odd q := hp_odd.pow
  have hq_gt1 : 1 < q := by
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq_gt1)
  have hH0 : shannonH (syrDist q 0) = 0 := by
    have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    exact shannonH_subsingleton _
  have hmono : Monotone fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) :=
    monotone_nat_of_le_succ fun m => ΔH_mono hq_odd (Nat.succ_pos m)
  have hbdd : ∀ m : ℕ, shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) ≤
      min (Real.log (q : ℝ)) (Real.log 4) := fun m =>
    le_min (ΔH_le_log_q hq_odd (Nat.succ_pos m)) (ΔH_le_log_four hq_odd (Nat.succ_pos m))
  have hces : Filter.Tendsto (fun m : ℕ => shannonH (syrDist q m) / (m : ℝ)) Filter.atTop
      (nhds (⨆ m : ℕ, (shannonH (syrDist q (m + 1)) - shannonH (syrDist q m)))) :=
    (monotone_diff_cesaro hH0 hmono hbdd).2.2
  rw [syrDist_increment_sup_eq hp hp_odd hr] at hces
  have hdiv := hces.div_const (Real.log (q : ℝ))
  have hlim : min (Real.log (q : ℝ)) (Real.log 4) / Real.log (q : ℝ) = min 1 (Real.log 4 / Real.log (q : ℝ)) := by
    rw [div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hlogq_pos.le),
        mul_inv_cancel₀ hlogq_pos.ne', ← div_eq_mul_inv]
  rw [hlim] at hdiv
  have hfun : (fun m : ℕ => shannonH (syrDist q m) / (m : ℝ) / Real.log (q : ℝ)) =
      fun m => shannonH (syrDist q m) / ((m : ℝ) * Real.log (q : ℝ)) := by
    ext m; rw [div_div]
  rwa [hfun] at hdiv

/-- **Headline Corollary 1 (`corollary_collatz_3adic_entropy_dimension_one`):**
At `q = 3` (classic Collatz `3`-adic Syracuse measure `μ_3`),
`lim_{m → ∞} H_m^{(3)}(μ_3) / (m * log 3) = 1` — **100% UNCONDITIONALLY WITH ZERO TAO PROP. 1.14!** -/
theorem corollary_collatz_3adic_entropy_dimension_one :
    Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist 3 m) / ((m : ℝ) * Real.log 3))
      Filter.atTop (nhds 1) := by
  have h := theorem_exact_syracuse_entropy_dimension (p := 3) (r := 1)
    (by decide : Nat.Prime 3) ⟨1, by decide⟩ le_rfl
  have hmin : min (1 : ℝ) (Real.log 4 / Real.log 3) = 1 := by
    refine min_eq_left ?_
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [one_le_div hlog3]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlim : min (1 : ℝ) (Real.log 4 / Real.log ((3 ^ 1 : ℕ) : ℝ)) = 1 := by
    simpa only [pow_one, Nat.cast_ofNat] using hmin
  rw [hlim] at h
  exact h.congr fun m => by rfl

/-- **Headline Corollary 2 (`corollary_syracuse_5adic_entropy_dimension`):**
At `q = 5`, `lim_{m → ∞} H_m^{(5)}(μ_5) / (m * log 5) = log 4 / log 5`. -/
theorem corollary_syracuse_5adic_entropy_dimension :
    Filter.Tendsto
      (fun m : ℕ => shannonH (syrDist 5 m) / ((m : ℝ) * Real.log 5))
      Filter.atTop (nhds (Real.log 4 / Real.log 5)) := by
  have h := theorem_exact_syracuse_entropy_dimension (p := 5) (r := 1)
    (by decide : Nat.Prime 5) ⟨2, by decide⟩ le_rfl
  have hmin : min (1 : ℝ) (Real.log 4 / Real.log 5) = Real.log 4 / Real.log 5 := by
    refine min_eq_right ?_
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    rw [div_le_one hlog5]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlim : min (1 : ℝ) (Real.log 4 / Real.log ((5 ^ 1 : ℕ) : ℝ)) = Real.log 4 / Real.log 5 := by
    simpa only [pow_one, Nat.cast_ofNat] using hmin
  rw [hlim] at h
  exact h.congr fun m => by rfl

/-- **Headline Corollary 3 (`corollary_coding_conditional_entropy_limit`):**
For EVERY odd prime power `q = p ^ r` (`Nat.Prime p`, `Odd p`, `1 ≤ r`):
1. The 1-step increment `ΔH q m` is monotonically non-decreasing for `m ≥ 1`.
2. `ΔH q m → min (Real.log q) (Real.log 4)` as `m → ∞`.
3. The coding conditional entropy `H(Q_0 | P_m) := Real.log 4 - ΔH q m` converges to **`0`**
   for EVERY odd prime power `q = p ^ r ≥ 5`, and to **`Real.log (4 / 3)`** at `q = 3`! -/
theorem corollary_coding_conditional_entropy_limit {p r : ℕ} [NeZero (p ^ r)]
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) :
    (∀ m : ℕ, 1 ≤ m → ΔH (p ^ r) m ≤ ΔH (p ^ r) (m + 1)) ∧
    Filter.Tendsto (fun m : ℕ => ΔH (p ^ r) m) Filter.atTop
      (nhds (min (Real.log ((p ^ r : ℕ) : ℝ)) (Real.log 4))) ∧
    (5 ≤ p ^ r →
      Filter.Tendsto (fun m : ℕ => Real.log 4 - ΔH (p ^ r) m) Filter.atTop (nhds 0)) ∧
    (p ^ r = 3 →
      Filter.Tendsto (fun m : ℕ => Real.log 4 - ΔH (p ^ r) m) Filter.atTop (nhds (Real.log (4 / 3)))) := by
  set q := p ^ r
  have hq_odd : Odd q := hp_odd.pow
  have hH0 : shannonH (syrDist q 0) = 0 := by
    have : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
    exact shannonH_subsingleton _
  have hmono_all : ∀ m : ℕ, 1 ≤ m → ΔH q m ≤ ΔH q (m + 1) := fun m hm => ΔH_mono hq_odd hm
  have hmono : Monotone fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) :=
    monotone_nat_of_le_succ fun m => ΔH_mono hq_odd (Nat.succ_pos m)
  have hbdd : ∀ m : ℕ, shannonH (syrDist q (m + 1)) - shannonH (syrDist q m) ≤
      min (Real.log (q : ℝ)) (Real.log 4) := fun m =>
    le_min (ΔH_le_log_q hq_odd (Nat.succ_pos m)) (ΔH_le_log_four hq_odd (Nat.succ_pos m))
  have htend_succ : Filter.Tendsto (fun m : ℕ => ΔH q (m + 1)) Filter.atTop
      (nhds (min (Real.log (q : ℝ)) (Real.log 4))) := by
    have h : Filter.Tendsto (fun m : ℕ => shannonH (syrDist q (m + 1)) - shannonH (syrDist q m)) Filter.atTop
        (nhds (⨆ m : ℕ, (shannonH (syrDist q (m + 1)) - shannonH (syrDist q m)))) :=
      (monotone_diff_cesaro hH0 hmono hbdd).2.1
    rw [syrDist_increment_sup_eq hp hp_odd hr] at h
    exact h
  have htend_Δ : Filter.Tendsto (fun m : ℕ => ΔH q m) Filter.atTop
      (nhds (min (Real.log (q : ℝ)) (Real.log 4))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp htend_succ
  refine ⟨hmono_all, htend_Δ, ?_, ?_⟩
  · intro hq5
    have hmin : min (Real.log (q : ℝ)) (Real.log 4) = Real.log 4 :=
      min_eq_right (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ q)))
    have hsub := tendsto_const_nhds (x := Real.log 4) |>.sub htend_Δ
    simpa only [hmin, sub_self] using hsub
  · intro hq3
    have hmin : min (Real.log (q : ℝ)) (Real.log 4) = Real.log 3 := by
      dsimp only [q]; rw [hq3]
      exact min_eq_left (Real.log_le_log (by norm_num) (by norm_num))
    have hsub := tendsto_const_nhds (x := Real.log 4) |>.sub htend_Δ
    rw [hmin, ← Real.log_div (by norm_num) (by norm_num)] at hsub
    exact hsub

end Collatz.Wave247.UltrametricSyracuseDimension

-- Axiom audit on ALL public headline theorems (must be strictly `[propext, Classical.choice, Quot.sound]`)
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.lemma_1_1_zero_carry_multiscale_entropy
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.lemma_1_2_uniform_convolution_entropy_growth
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.syrDist_fixedSum_disintegration
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.avgFiberInc_mono
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.block_convolution_excess_pointwise
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.typical_set_ESC_nu_entropy
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.theorem_exact_syracuse_entropy_dimension
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.corollary_collatz_3adic_entropy_dimension_one
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.corollary_syracuse_5adic_entropy_dimension
#print axioms Collatz.Wave247.UltrametricSyracuseDimension.corollary_coding_conditional_entropy_limit
