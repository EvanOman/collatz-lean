import Collatz.Wave248.AllOddQSyracuseDimension
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Wave 249 — Unconditional Zero-Exception Exact `L^k`-Dimension for ALL Odd `q ≥ 3`

This standalone module (`AllOddQSyracuseLkDimension.lean`) establishes the **100% unconditional,
completely self-contained** (zero Tao Proposition 1.14, zero external black-box theorems, zero
custom axioms) exact `L^k`-dimension of Tao's `q`-adic Syracuse measure `μ_q` for **every real
`k > 1`** and **every odd integer `q ≥ 3`** (prime, prime power, **and composite** — zero
exceptions):

$$\lim_{m \to \infty} \frac{-\log Z_m^{(q)}(k)}{(k - 1)\, m\, \log q}
  \;=\; \min\!\left(1,\; \frac{\log(2^k - 1)}{(k - 1)\, \log q}\right).$$

## Architecture

1. **Section 1 — Self-Contained Additive Combinatorics Engine on Finite Abelian Groups:**
   - `lemma_unit_step_saturation`: `p^d`-fold sumset saturation on `ZMod (p ^ d)` (`Nat.Prime p`).
   - `lemma_ruzsa_triangle` & `lemma_petridis_ruzsa`: Ruzsa triangle inequality and Petridis–Ruzsa
     iterated sumset bound `|(k + 1) H - H| ≤ C₀ ^ (k + 2) * |H|`.
   - `theorem_asymmetric_bsg_plunnecke`: Asymmetric Balog–Szemerédi–Gowers + `k`-fold
     Plünnecke–Ruzsa theorem independent of `|A| / |B|`.
2. **Section 2 — Uniform Scale-`j` Young Ceiling, Fekete Submultiplicativity, & Bottom-Up
   Regularization:**
   - `lemma_uniform_scale_j_young_ceiling`: Exact uniform scale-`j` Young ceiling on unit-rotated
     prime-projected fixed-sum fibers and on `syrDist` / `projSyrDist`.
   - `lemma_proj_momentZ_submultiplicative`, `lemma_momentZ_submultiplicative`,
     `lemma_projPhi_submultiplicative`: Exact submultiplicativity, Fekete limit existence, and
     universal lower bounds `momentZ q m k ≥ max (q ^ (-(k - 1) * m)) ((2 ^ k - 1) ^ (-m))`.
   - `lemma_bottom_up_regularization_backward_induction`: Exact bottom-up `d`-block regularization
     with exact child-count pruning and 4-line backward induction.
3. **Section 3 — Headline Zero-Exception All-Odd-`q` `L^k`-Dimension Theorems & Corollaries:**
   - `theorem_proj_syracuse_Lk_dimension`: Exact `L^k`-dimension of `projSyrDist q p r m` for every
     odd `q = u * p ^ r ≥ 3` (`Nat.Coprime u p`, `Nat.Prime p`, `Odd p`, `1 ≤ r`) and `k > 1`.
   - `theorem_exact_syracuse_Lk_dimension_all_odd`: Exact `L^k`-dimension of `syrDist q m` for
     every odd `q ≥ 3` and every real `k > 1`.
   - `corollary_collatz_3adic_D2_eq_one`, `corollary_collatz_3adic_D3`,
     `corollary_syracuse_5adic_D2`, `corollary_syracuse_15adic_D2`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

namespace Collatz.Wave249.AllOddQSyracuseLkDimension

open scoped BigOperators Pointwise
open Collatz.Wave246.QAdicSyracuseESC
open Collatz.Wave247.UltrametricSyracuseDimension
open Collatz.Wave247.UltrametricSyracuseDimension.ProbDist
open Collatz.Wave248.AllOddQSyracuseDimension

/-! ## Preliminaries: `L^k` Partition Function, `ℓ^k` Norm, & Finite Hölder/Minkowski API -/

/-- `L^k` partition sum `∑ x, σ(x) ^ k` of a discrete probability distribution `σ`. -/
noncomputable def lkSum {α : Type*} [Fintype α] (k : ℝ) (σ : ProbDist α) : ℝ :=
  ∑ x : α, (σ x) ^ k

/-- `ℓ^k` norm `(∑ x, σ(x) ^ k) ^ (1 / k)` of a discrete probability distribution `σ`. -/
noncomputable def lkNorm {α : Type*} [Fintype α] (k : ℝ) (σ : ProbDist α) : ℝ :=
  (lkSum k σ) ^ (1 / k)

/-- `L^k` partition function of Tao's `q`-adic Syracuse measure modulo `q ^ m`. -/
noncomputable def momentZ (q m : ℕ) [NeZero q] (k : ℝ) : ℝ :=
  ∑ x : ZMod (q ^ m), ((syrDist q m).pmf x) ^ k

/-- `L^k` partition function of the prime-projected Syracuse measure modulo `(p ^ r) ^ m`. -/
noncomputable def projMomentZ (q p r m : ℕ) [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) (k : ℝ) : ℝ :=
  ∑ x : ZMod ((p ^ r) ^ m), ((projSyrDist q p r m hdiv).pmf x) ^ k

lemma momentZ_eq_lkSum (q m : ℕ) [NeZero q] (k : ℝ) :
    momentZ q m k = lkSum k (syrDist q m) := rfl

lemma projMomentZ_eq_lkSum (q p r m : ℕ) [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) (k : ℝ) :
    projMomentZ q p r m hdiv k = lkSum k (projSyrDist q p r m hdiv) := rfl

lemma lkSum_nonneg {α : Type*} [Fintype α] (k : ℝ) (σ : ProbDist α) :
    0 ≤ lkSum k σ :=
  Finset.sum_nonneg fun x _ => Real.rpow_nonneg (σ.nonneg x) k

lemma lkNorm_nonneg {α : Type*} [Fintype α] (k : ℝ) (σ : ProbDist α) :
    0 ≤ lkNorm k σ :=
  Real.rpow_nonneg (lkSum_nonneg k σ) (1 / k)

lemma lkSum_le_one {α : Type*} [Fintype α] {k : ℝ} (hk : 1 ≤ k) (σ : ProbDist α) :
    lkSum k σ ≤ 1 := by
  calc lkSum k σ = ∑ x : α, (σ x) ^ k := rfl
    _ ≤ (∑ x : α, σ x) ^ k := sum_rpow_le_rpow_sum Finset.univ (fun x => σ x) (fun x _ => σ.nonneg x) hk
    _ = 1 ^ k := by rw [σ.sum_eq_one]
    _ = 1 := Real.one_rpow k

lemma lkNorm_le_one {α : Type*} [Fintype α] {k : ℝ} (hk : 1 ≤ k) (σ : ProbDist α) :
    lkNorm k σ ≤ 1 := by
  unfold lkNorm
  exact Real.rpow_le_one (lkSum_nonneg k σ) (lkSum_le_one hk σ) (by positivity)

lemma lkSum_mapDist_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (k : ℝ) (σ : ProbDist α) :
    lkSum k (mapDist e σ) = lkSum k σ := by
  unfold lkSum
  simp_rw [mapDist_equiv_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

lemma lkNorm_mapDist_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (k : ℝ) (σ : ProbDist α) :
    lkNorm k (mapDist e σ) = lkNorm k σ := by
  unfold lkNorm; rw [lkSum_mapDist_equiv]

lemma lkSum_le_lkSum_mapDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {k : ℝ} (hk : 1 ≤ k) (σ : ProbDist α) :
    lkSum k σ ≤ lkSum k (mapDist f σ) := by
  unfold lkSum
  have hsplit : ∑ x : α, (σ x) ^ k =
      ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), (σ x) ^ k := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hsplit]
  refine Finset.sum_le_sum fun y _ => ?_
  have hle := sum_rpow_le_rpow_sum
    (Finset.univ.filter (fun x : α => f x = y)) (fun x => σ x) (fun x _ => σ.nonneg x) hk
  have hpmf : ∑ x ∈ Finset.univ.filter (fun x : α => f x = y), σ x = mapDist f σ y := by
    rw [Finset.sum_filter]; rfl
  rwa [hpmf] at hle

lemma lkNorm_le_lkNorm_mapDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {k : ℝ} (hk : 1 ≤ k) (σ : ProbDist α) :
    lkNorm k σ ≤ lkNorm k (mapDist f σ) :=
  Real.rpow_le_rpow (lkSum_nonneg k σ) (lkSum_le_lkSum_mapDist f hk σ) (by positivity)

lemma holderConjugate_of_one_lt {k : ℝ} (hk : 1 < k) :
    k.HolderConjugate (k / (k - 1)) := by
  refine Real.holderConjugate_iff.mpr ⟨hk, ?_⟩
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  field_simp [hk0, hk1]
  ring

lemma rpow_sum_mul_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (ha0 : ∀ i ∈ s, 0 ≤ a i)
    {k : ℝ} (hk : 1 < k) :
    (∑ i ∈ s, w i * a i) ^ k ≤ ∑ i ∈ s, w i * (a i) ^ k := by
  have hk0 : 0 < k := by linarith
  have hq : k.HolderConjugate (k / (k - 1)) := holderConjugate_of_one_lt hk
  have h1 : ∀ i ∈ s, w i * a i = ((w i) ^ (1 / k) * a i) * ((w i) ^ ((k - 1) / k)) := by
    intro i hi
    have hwi : 0 ≤ w i := hw0 i hi
    by_cases hwz : w i = 0
    · rw [hwz, zero_mul, Real.zero_rpow (by positivity), zero_mul, zero_mul]
    · have hwp : 0 < w i := lt_of_le_of_ne hwi (Ne.symm hwz)
      calc w i * a i = (w i) ^ ((1 / k) + ((k - 1) / k)) * a i := by
            have hexp : 1 / k + (k - 1) / k = 1 := by field_simp [hk0.ne']; ring
            rw [hexp, Real.rpow_one]
        _ = ((w i) ^ (1 / k) * (w i) ^ ((k - 1) / k)) * a i := by rw [Real.rpow_add hwp]
        _ = ((w i) ^ (1 / k) * a i) * (w i) ^ ((k - 1) / k) := by ring
  have hsum_eq : ∑ i ∈ s, w i * a i = ∑ i ∈ s, ((w i) ^ (1 / k) * a i) * (w i) ^ ((k - 1) / k) :=
    Finset.sum_congr rfl h1
  have hhold := Real.inner_le_Lp_mul_Lq s (fun i => (w i) ^ (1 / k) * a i)
    (fun i => (w i) ^ ((k - 1) / k)) hq
  rw [← hsum_eq] at hhold
  have hleft_eq : ∑ i ∈ s, |(w i) ^ (1 / k) * a i| ^ k = ∑ i ∈ s, w i * (a i) ^ k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hnn : 0 ≤ (w i) ^ (1 / k) * a i := mul_nonneg (Real.rpow_nonneg (hw0 i hi) _) (ha0 i hi)
    rw [abs_of_nonneg hnn, Real.mul_rpow (Real.rpow_nonneg (hw0 i hi) _) (ha0 i hi),
        ← Real.rpow_mul (hw0 i hi), one_div_mul_cancel hk0.ne', Real.rpow_one]
  have hright_eq : ∑ i ∈ s, |(w i) ^ ((k - 1) / k)| ^ (k / (k - 1)) = 1 := by
    trans ∑ i ∈ s, w i
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hnn : 0 ≤ (w i) ^ ((k - 1) / k) := Real.rpow_nonneg (hw0 i hi) _
      rw [abs_of_nonneg hnn, ← Real.rpow_mul (hw0 i hi)]
      have hexp : (k - 1) / k * (k / (k - 1)) = 1 := by
        have hk1 : k - 1 ≠ 0 := by linarith
        field_simp [hk0.ne', hk1]
      rw [hexp, Real.rpow_one]
    · exact hw1
  rw [hleft_eq, hright_eq, Real.one_rpow, mul_one] at hhold
  have hsum_nn : 0 ≤ ∑ i ∈ s, w i * a i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (ha0 i hi)
  have hpow := Real.rpow_le_rpow hsum_nn hhold hk0.le
  rwa [← Real.rpow_mul (Finset.sum_nonneg fun i hi => mul_nonneg (hw0 i hi) (Real.rpow_nonneg (ha0 i hi) k)),
      one_div_mul_cancel hk0.ne', Real.rpow_one] at hpow

lemma lkSum_ge_card_inv_rpow {α : Type*} [Fintype α] {k : ℝ} (hk : 1 < k) (σ : ProbDist α) :
    ((Fintype.card α : ℝ) ^ (-(k - 1))) ≤ lkSum k σ := by
  have : Nonempty α := σ.nonempty
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle := rpow_sum_mul_le (Finset.univ : Finset α)
    (fun _ => (Fintype.card α : ℝ)⁻¹) (fun x => σ x)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard.ne'])
    (fun x _ => σ.nonneg x) hk
  rw [← Finset.mul_sum, ← Finset.mul_sum, σ.sum_eq_one, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hcard.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] at hmul
  have hlhs : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ)⁻¹) ^ k =
      (Fintype.card α : ℝ) ^ (-(k - 1)) := by
    rw [Real.inv_rpow hcard.le, ← Real.rpow_neg hcard.le]
    have h1 : (Fintype.card α : ℝ) = (Fintype.card α : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => arg 1; rw [h1]
    rw [← Real.rpow_add hcard]
    congr 1; ring
  rw [← hlhs]
  exact hmul

lemma lkSum_pos {α : Type*} [Fintype α] {k : ℝ} (hk : 1 < k) (σ : ProbDist α) :
    0 < lkSum k σ := by
  have : Nonempty α := σ.nonempty
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hcard _) (lkSum_ge_card_inv_rpow hk σ)

lemma lkNorm_pos {α : Type*} [Fintype α] {k : ℝ} (hk : 1 < k) (σ : ProbDist α) :
    0 < lkNorm k σ :=
  Real.rpow_pos_of_pos (lkSum_pos hk σ) _

lemma lkNorm_rpow_k {α : Type*} [Fintype α] {k : ℝ} (hk : 1 < k) (σ : ProbDist α) :
    (lkNorm k σ) ^ k = lkSum k σ := by
  unfold lkNorm
  rw [← Real.rpow_mul (lkSum_nonneg k σ), one_div_mul_cancel (by linarith), Real.rpow_one]

/-- Finite Minkowski inequality for nonnegative functions on a `Finset`. -/
lemma lp_sum_le_sum_lp {ι α : Type*} (s : Finset ι) (t : Finset α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t, 0 ≤ f i x) {k : ℝ} (hk : 1 ≤ k) :
    (∑ x ∈ t, (∑ i ∈ s, f i x) ^ k) ^ (1 / k) ≤
      ∑ i ∈ s, (∑ x ∈ t, (f i x) ^ k) ^ (1 / k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hk0 : 0 < k := by linarith
    have hinv : (1 / k : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_empty, Real.zero_rpow hk0.ne', Finset.sum_const_zero]
    rw [Real.zero_rpow hinv]
  | @insert a s ha ih =>
    have hf_a : ∀ x ∈ t, 0 ≤ f a x := fun x hx => hf a (Finset.mem_insert_self a s) x hx
    have hf_s : ∀ i ∈ s, ∀ x ∈ t, 0 ≤ f i x := fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx
    have hsum_nn : ∀ x ∈ t, 0 ≤ ∑ i ∈ s, f i x := fun x hx =>
      Finset.sum_nonneg fun i hi => hf_s i hi x hx
    have h2 := Real.Lp_add_le t (fun x => f a x) (fun x => ∑ i ∈ s, f i x) hk
    have hlhs : ∑ x ∈ t, |f a x + ∑ i ∈ s, f i x| ^ k =
        ∑ x ∈ t, (∑ i ∈ insert a s, f i x) ^ k := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_insert ha, abs_of_nonneg (add_nonneg (hf_a x hx) (hsum_nn x hx))]
    have hrhs1 : ∑ x ∈ t, |f a x| ^ k = ∑ x ∈ t, (f a x) ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [abs_of_nonneg (hf_a x hx)]
    have hrhs2 : ∑ x ∈ t, |∑ i ∈ s, f i x| ^ k = ∑ x ∈ t, (∑ i ∈ s, f i x) ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [abs_of_nonneg (hsum_nn x hx)]
    rw [hlhs, hrhs1, hrhs2] at h2
    rw [Finset.sum_insert ha]
    exact le_trans h2 (add_le_add_right (ih hf_s) _)

/-- Young's convolution inequality for `lkSum` (`1 < k`): `lkSum k (convDist σ τ) ≤ lkSum k τ`. -/
lemma lkSum_convDist_le_right {G : Type*} [Fintype G] [AddCommGroup G]
    {k : ℝ} (hk : 1 < k) (σ τ : ProbDist G) :
    lkSum k (convDist σ τ) ≤ lkSum k τ := by
  unfold lkSum
  have hpt : ∀ g : G, (convDist σ τ g) ^ k ≤ ∑ h : G, σ h * (τ (g - h)) ^ k := by
    intro g
    have hcomm : convDist σ τ g = ∑ h : G, σ h * τ (g - h) := by
      rw [convDist_comm, convDist_apply]
      refine Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [hcomm]
    exact rpow_sum_mul_le Finset.univ (fun h => σ h) (fun h => τ (g - h))
      (fun h _ => σ.nonneg h) σ.sum_eq_one (fun h _ => τ.nonneg _) hk
  calc ∑ g : G, (convDist σ τ g) ^ k
      ≤ ∑ g : G, ∑ h : G, σ h * (τ (g - h)) ^ k := Finset.sum_le_sum fun g _ => hpt g
    _ = ∑ h : G, σ h * ∑ g : G, (τ (g - h)) ^ k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ h : G, σ h * ∑ g : G, (τ g) ^ k := by
        refine Finset.sum_congr rfl fun h _ => congrArg (σ h * ·) ?_
        exact Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ => rfl
    _ = ∑ g : G, (τ g) ^ k := by rw [← Finset.sum_mul, σ.sum_eq_one, one_mul]

lemma lkSum_convDist_le_left {G : Type*} [Fintype G] [AddCommGroup G]
    {k : ℝ} (hk : 1 < k) (σ τ : ProbDist G) :
    lkSum k (convDist σ τ) ≤ lkSum k σ := by
  rw [convDist_comm]; exact lkSum_convDist_le_right hk τ σ

lemma lkNorm_convDist_le_left {G : Type*} [Fintype G] [AddCommGroup G]
    {k : ℝ} (hk : 1 < k) (σ τ : ProbDist G) :
    lkNorm k (convDist σ τ) ≤ lkNorm k σ :=
  Real.rpow_le_rpow (lkSum_nonneg k _) (lkSum_convDist_le_left hk σ τ) (by positivity)

lemma lkNorm_convDist_le_right {G : Type*} [Fintype G] [AddCommGroup G]
    {k : ℝ} (hk : 1 < k) (σ τ : ProbDist G) :
    lkNorm k (convDist σ τ) ≤ lkNorm k τ :=
  Real.rpow_le_rpow (lkSum_nonneg k _) (lkSum_convDist_le_right hk σ τ) (by positivity)

/-- `ℓ^k` Young inequality for arbitrary nonnegative real functions convolved with a `ProbDist`. -/
lemma lp_conv_probDist_le {G : Type*} [Fintype G] [AddCommGroup G]
    {k : ℝ} (hk : 1 < k) (τ : ProbDist G) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ g : G, (∑ h : G, τ h * f (g - h)) ^ k) ^ (1 / k) ≤
      (∑ g : G, (f g) ^ k) ^ (1 / k) := by
  have hk0 : 0 < k := by linarith
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun g _ => Real.rpow_nonneg
    (Finset.sum_nonneg fun h _ => mul_nonneg (τ.nonneg h) (hf _)) k) ?_ (by positivity)
  calc ∑ g : G, (∑ h : G, τ h * f (g - h)) ^ k
      ≤ ∑ g : G, ∑ h : G, τ h * (f (g - h)) ^ k := Finset.sum_le_sum fun g _ =>
        rpow_sum_mul_le Finset.univ (fun h => τ h) (fun h => f (g - h))
          (fun h _ => τ.nonneg h) τ.sum_eq_one (fun h _ => hf _) hk
    _ = ∑ h : G, τ h * ∑ g : G, (f (g - h)) ^ k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ h : G, τ h * ∑ g : G, (f g) ^ k := by
        refine Finset.sum_congr rfl fun h _ => congrArg (τ h * ·) ?_
        exact Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ => rfl
    _ = ∑ g : G, (f g) ^ k := by rw [← Finset.sum_mul, τ.sum_eq_one, one_mul]

/-! ## Section 1: Self-Contained Additive Combinatorics Engine on Finite Abelian Groups -/

/-- `k`-fold iterated Minkowski sumset `H + H + ⋯ + H` (`k` summands) in an additive group. -/
def sumsetPow {G : Type*} [AddCommGroup G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | k + 1, H => sumsetPow k H + H

@[simp] lemma sumsetPow_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (H : Finset G) :
    sumsetPow 0 H = {0} := rfl

lemma sumsetPow_succ {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (H : Finset G) :
    sumsetPow (k + 1) H = sumsetPow k H + H := rfl

lemma sumsetPow_one {G : Type*} [AddCommGroup G] [DecidableEq G] (H : Finset G) :
    sumsetPow 1 H = H := by
  ext x; simp [sumsetPow, Finset.mem_add]

lemma sumsetPow_nonempty {G : Type*} [AddCommGroup G] [DecidableEq G] {H : Finset G}
    (hH : H.Nonempty) : ∀ k : ℕ, (sumsetPow k H).Nonempty
  | 0 => Finset.singleton_nonempty 0
  | k + 1 => (sumsetPow_nonempty hH k).add hH

lemma sumsetPow_mono {G : Type*} [AddCommGroup G] [DecidableEq G] {H₁ H₂ : Finset G}
    (hsub : H₁ ⊆ H₂) : ∀ k : ℕ, sumsetPow k H₁ ⊆ sumsetPow k H₂
  | 0 => Finset.Subset.refl _
  | k + 1 => Finset.add_subset_add (sumsetPow_mono hsub k) hsub

lemma mem_sumsetPow_of_fun {G : Type*} [AddCommGroup G] [DecidableEq G] {H : Finset G} :
    ∀ {k : ℕ} (f : Fin k → G), (∀ i, f i ∈ H) → (∑ i : Fin k, f i) ∈ sumsetPow k H
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Fin.sum_univ_castSucc, sumsetPow_succ]
    exact Finset.add_mem_add (mem_sumsetPow_of_fun (fun i => f i.castSucc) (fun i => hf _)) (hf _)

lemma exists_fun_of_mem_sumsetPow {G : Type*} [AddCommGroup G] [DecidableEq G] {H : Finset G} :
    ∀ {k : ℕ} {x : G}, x ∈ sumsetPow k H → ∃ f : Fin k → G, (∀ i, f i ∈ H) ∧ ∑ i : Fin k, f i = x
  | 0, x, hx => by
    rw [sumsetPow_zero, Finset.mem_singleton] at hx
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hx]⟩
  | k + 1, x, hx => by
    rw [sumsetPow_succ, Finset.mem_add] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨f, hf, hsum⟩ := exists_fun_of_mem_sumsetPow ha
    refine ⟨Fin.snoc f b, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hb
      · simpa using hf j
    · rw [Fin.sum_univ_castSucc]
      simp [hsum]

lemma finset_add_singleton_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (c : G) : (A + {c}).card = A.card := by
  have h : A + {c} = A.image (· + c) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, _, rfl, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, c, rfl, rfl⟩
  rw [h, Finset.card_image_of_injective _ (add_left_injective c)]

lemma finset_neg_card {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (-A).card = A.card := by
  have h : -A = A.image (fun x => -x) := by
    ext x; simp
    exact ⟨fun hx => ⟨-x, hx, neg_neg x⟩, fun ⟨a, ha, hEq⟩ => by rw [← hEq, neg_neg]; exact ha⟩
  rw [h, Finset.card_image_of_injective _ neg_injective]

lemma finset_sub_comm_card {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    (A - B).card = (B - A).card := by
  have h : -(A - B) = B - A := by
    ext x
    simp only [Finset.mem_neg, Finset.mem_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, a, ha, by abel⟩
    · rintro ⟨b, hb, a, ha, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
  rw [← h, finset_neg_card]

lemma finset_add_comm_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (B : Finset G) (C : Finset G) :
    A + (B - C) = (A + B) - C := by
  ext x
  simp only [Finset.mem_add, Finset.mem_sub]
  constructor
  · rintro ⟨a, ha, d, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, by abel⟩
  · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b - c, ⟨b, hb, c, hc, rfl⟩, by abel⟩

/-- **Lemma 1.1 (`lemma_unit_step_saturation`):**
On `ZMod (p ^ d)` (`Nat.Prime p`, `1 ≤ d`, `j < d`), for any nonempty `S₀` and any `p ^ d` subsets
`B i` with `|(B i) mod p ^ (j + 1)| ≥ 2` and `(B i) mod p ^ j` a singleton, the sumset
`S₀ + ∑ i, B i` contains a translate of `S₀ + p ^ j (ZMod (p ^ d))`, which has exact cardinality
`|(S₀) mod p ^ j| * p ^ (d - j)`. -/
theorem lemma_unit_step_saturation {p d j : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hj : j < d)
    (S₀ : Finset (ZMod (p ^ d))) (_hS₀ : S₀.Nonempty)
    (B : Fin (p ^ d) → Finset (ZMod (p ^ d)))
    (hB_sing : ∀ i : Fin (p ^ d), ((B i).image (projHom p hj.le)).card = 1)
    (hB_split : ∀ i : Fin (p ^ d), 2 ≤ ((B i).image (projHom p (Nat.succ_le_of_lt hj))).card) :
    let Hj : Finset (ZMod (p ^ d)) := Finset.univ.filter (fun x => projHom p hj.le x = 0)
    ∃ shift : ZMod (p ^ d),
      (S₀ + Hj) + {shift} ⊆ S₀ + (Finset.univ.sum B) ∧
      (S₀ + Hj).card = (S₀.image (projHom p hj.le)).card * p ^ (d - j) := by
  have hp_pos : 0 < p := hp.pos
  set Hj : Finset (ZMod (p ^ d)) := Finset.univ.filter (fun x => projHom p hj.le x = 0)
  have hHj_mem : ∀ x : ZMod (p ^ d), x ∈ Hj ↔ projHom p hj.le x = 0 := by
    intro x; simp [Hj]
  -- Every `B i` contains `u i, v i` with `v i - u i ∈ Hj` and `v i - u i ∉ ker (mod p^(j+1))`
  have hpick : ∀ i : Fin (p ^ d), ∃ u ∈ B i, ∃ v ∈ B i,
      projHom p hj.le (v - u) = 0 ∧ projHom p (Nat.succ_le_of_lt hj) (v - u) ≠ 0 := by
    intro i
    have h2 := hB_split i
    obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((B i).image (projHom p (Nat.succ_le_of_lt hj))).card)
    rw [Finset.mem_image] at hy₁ hy₂
    rcases hy₁ with ⟨u, hu, rfl⟩
    rcases hy₂ with ⟨v, hv, rfl⟩
    have h1 := Finset.card_eq_one.mp (hB_sing i)
    rcases h1 with ⟨c, hc⟩
    have hu_eq : projHom p hj.le u = c := by
      have : projHom p hj.le u ∈ (B i).image (projHom p hj.le) := Finset.mem_image_of_mem _ hu
      rwa [hc, Finset.mem_singleton] at this
    have hv_eq : projHom p hj.le v = c := by
      have : projHom p hj.le v ∈ (B i).image (projHom p hj.le) := Finset.mem_image_of_mem _ hv
      rwa [hc, Finset.mem_singleton] at this
    refine ⟨u, hu, v, hv, ?_, ?_⟩
    · rw [map_sub, hv_eq, hu_eq, sub_self]
    · rw [map_sub]; exact sub_ne_zero.mpr (Ne.symm hyne)
  choose u hu_mem v hv_mem hdiff_j hdiff_j1 using hpick
  let diff : Fin (p ^ d) → ZMod (p ^ d) := fun i => v i - u i
  -- Each `diff i` generates the entire subgroup `Hj`
  have hgen : ∀ (i : Fin (p ^ d)) (z : ZMod (p ^ d)), z ∈ Hj → ∃ m : ℕ, (m : ZMod (p ^ d)) * diff i = z := by
    intro i z hz
    rw [hHj_mem] at hz
    have h_dvd_d : p ^ j ∣ (diff i).val := by
      have h0 : projHom p hj.le (diff i) = 0 := hdiff_j i
      have hval := congrArg ZMod.val h0
      rw [projHom_val, ZMod.val_zero] at hval
      exact Nat.dvd_of_mod_eq_zero hval
    have h_ndvd_d : ¬ p ^ (j + 1) ∣ (diff i).val := by
      intro hdvd
      apply hdiff_j1 i
      have hval : (projHom p (Nat.succ_le_of_lt hj) (diff i)).val = 0 := by
        rw [projHom_val]; exact Nat.mod_eq_zero_of_dvd hdvd
      exact ZMod.val_injective _ (by rwa [ZMod.val_zero])
    obtain ⟨c, hc⟩ := h_dvd_d
    have hpc : ¬ p ∣ c := by
      intro hdiv_c
      obtain ⟨c', rfl⟩ := hdiv_c
      apply h_ndvd_d
      exact ⟨c', by rw [hc, pow_succ]; ring⟩
    have hcop : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hpc).symm
    obtain ⟨c_unit, hc_unit⟩ := isUnit_natCast_zmod_pow (M := d) hcop
    have h_dvd_z : p ^ j ∣ z.val := by
      have hval := congrArg ZMod.val hz
      rw [projHom_val, ZMod.val_zero] at hval
      exact Nat.dvd_of_mod_eq_zero hval
    obtain ⟨a, ha⟩ := h_dvd_z
    let m_el : ZMod (p ^ d) := (a : ZMod (p ^ d)) * (c_unit⁻¹ : (ZMod (p ^ d))ˣ)
    refine ⟨m_el.val, ?_⟩
    rw [ZMod.natCast_zmod_val]
    have hdiff_eq : diff i = ((p ^ j : ℕ) : ZMod (p ^ d)) * (c : ZMod (p ^ d)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (diff i), hc, Nat.cast_mul]
    have hz_eq : z = ((p ^ j : ℕ) : ZMod (p ^ d)) * (a : ZMod (p ^ d)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z, ha, Nat.cast_mul]
    rw [hdiff_eq, hz_eq]
    dsimp only [m_el]
    rw [← hc_unit]
    calc (a : ZMod (p ^ d)) * (↑c_unit⁻¹ : ZMod (p ^ d)) * (((p ^ j : ℕ) : ZMod (p ^ d)) * (c_unit : ZMod (p ^ d)))
        = ((p ^ j : ℕ) : ZMod (p ^ d)) * (a : ZMod (p ^ d)) * ((↑c_unit⁻¹ : ZMod (p ^ d)) * (c_unit : ZMod (p ^ d))) := by ring
      _ = ((p ^ j : ℕ) : ZMod (p ^ d)) * (a : ZMod (p ^ d)) := by rw [Units.inv_mul, mul_one]
  -- Exact cardinality of each coset `x + Hj` is `p ^ (d - j)`
  have hHj_card : Hj.card = p ^ (d - j) := by
    let e : ZMod (p ^ (d - j)) → ZMod (p ^ d) := fun y => ((p ^ j * y.val : ℕ) : ZMod (p ^ d))
    have hinj : Function.Injective e := by
      intro y₁ y₂ hEq
      have hpow : p ^ d = p ^ j * p ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
      have hlt1 : p ^ j * y₁.val < p ^ d := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₁) (pow_pos hp_pos j)
      have hlt2 : p ^ j * y₂.val < p ^ d := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y₂) (pow_pos hp_pos j)
      have hval := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos j) hval)
    have himg : Finset.univ.image e = Hj := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hHj_mem]
      constructor
      · rintro ⟨y, rfl⟩
        have hval : (projHom p hj.le (e y)).val = 0 := by
          dsimp only [e]
          rw [projHom_val, ZMod.val_natCast]
          have hpow : p ^ d = p ^ j * p ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
          have hlt : p ^ j * y.val < p ^ d := by rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) (pow_pos hp_pos j)
          rw [Nat.mod_eq_of_lt hlt, Nat.mul_mod_right]
        exact ZMod.val_injective _ (by rwa [ZMod.val_zero])
      · intro hz
        have h_dvd : p ^ j ∣ z.val := by
          have hval := congrArg ZMod.val hz
          rw [projHom_val, ZMod.val_zero] at hval
          exact Nat.dvd_of_mod_eq_zero hval
        obtain ⟨a, ha⟩ := h_dvd
        have hpow : p ^ d = p ^ j * p ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
        have ha_lt : a < p ^ (d - j) := by
          have hz_lt : z.val < p ^ d := ZMod.val_lt z
          rw [ha, hpow] at hz_lt
          exact Nat.lt_of_mul_lt_mul_left hz_lt
        refine ⟨(a : ZMod (p ^ (d - j))), ?_⟩
        dsimp only [e]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, ← ha, ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  -- Define shifted partial sumsets `T n` for `n ≤ p ^ d`
  let T : ∀ n : ℕ, n ≤ p ^ d → Finset (ZMod (p ^ d)) := fun n _ =>
    Nat.rec S₀ (fun k acc =>
      if hk : k < p ^ d then acc ∪ (acc + {diff ⟨k, hk⟩}) else acc) n
  have hT_zero : T 0 (Nat.zero_le _) = S₀ := rfl
  have hT_step : ∀ (k : ℕ) (hk : k < p ^ d),
      T (k + 1) hk = T k hk.le ∪ (T k hk.le + {diff ⟨k, hk⟩}) := by
    intro k hk; dsimp only [T]; simp [hk]
  -- On every coset `C = {x} + Hj` (`x ∈ S₀`), `|(T n) ∩ C| ≥ min (p^(d-j)) (1 + n)`
  have hT_grow : ∀ (x : ZMod (p ^ d)), x ∈ S₀ →
      ∀ (n : ℕ) (hn : n ≤ p ^ d),
        min (p ^ (d - j)) (1 + n) ≤ (T n hn ∩ ({x} + Hj)).card := by
    intro x hx n
    induction n with
    | zero =>
      intro hn
      have hx_mem : x ∈ T 0 hn ∩ ({x} + Hj) := by
        rw [Finset.mem_inter, hT_zero]
        refine ⟨hx, Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self x, 0, ?_, add_zero x⟩⟩
        rw [hHj_mem, map_zero]
      have h1 : 1 ≤ (T 0 hn ∩ ({x} + Hj)).card := Finset.card_pos.mpr ⟨x, hx_mem⟩
      exact le_trans (min_le_right _ _) h1
    | succ k ih =>
      intro hk_le
      have hk : k < p ^ d := hk_le
      set C := ({x} + Hj : Finset (ZMod (p ^ d)))
      have hC_card : C.card = p ^ (d - j) := by
        dsimp only [C]; rw [add_comm, finset_add_singleton_card, hHj_card]
      have hsub : T k hk.le ∩ C ⊆ T (k + 1) hk_le ∩ C := by
        rw [hT_step k hk]
        exact Finset.inter_subset_inter_right Finset.subset_union_left
      by_cases hfull : (T k hk.le ∩ C).card = p ^ (d - j)
      · exact le_trans (min_le_left _ _) (hfull ▸ Finset.card_le_card hsub)
      · -- Not full: `T k ∩ C` cannot be invariant under `+ diff ⟨k, hk⟩`
        have hlt_C : (T k hk.le ∩ C).card < C.card := by
          rw [hC_card]
          exact lt_of_le_of_ne (by rw [← hC_card]; exact Finset.card_le_card Finset.inter_subset_right) hfull
        have hnot_inv : ¬ ((T k hk.le ∩ C) + {diff ⟨k, hk⟩} ⊆ T k hk.le ∩ C) := by
          intro hinv
          -- Since `x ∈ T k ∩ C`, invariance implies `x + m • diff ⟨k, hk⟩ ∈ T k ∩ C` for all `m`
          have hx_in : x ∈ T k hk.le ∩ C := by
            have hmono : ∀ t (ht : t ≤ p ^ d), S₀ ⊆ T t ht := by
              intro t
              induction t with
              | zero => intro _; rw [hT_zero]
              | succ m ihm =>
                intro hm
                rw [hT_step m hm]
                exact Finset.Subset.trans (ihm (Nat.le_of_succ_le hm)) Finset.subset_union_left
            rw [Finset.mem_inter]
            exact ⟨hmono k hk.le hx, Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self x, 0,
              by rw [hHj_mem, map_zero], add_zero x⟩⟩
          have hiter : ∀ m : ℕ, x + (m : ZMod (p ^ d)) * diff ⟨k, hk⟩ ∈ T k hk.le ∩ C := by
            intro m
            induction m with
            | zero => simpa using hx_in
            | succ m ihm =>
              have hmem : (x + (m : ZMod (p ^ d)) * diff ⟨k, hk⟩) + diff ⟨k, hk⟩ ∈
                  (T k hk.le ∩ C) + {diff ⟨k, hk⟩} :=
                Finset.mem_add.mpr ⟨_, ihm, diff ⟨k, hk⟩, Finset.mem_singleton_self _, rfl⟩
              have hEq : x + ((m + 1 : ℕ) : ZMod (p ^ d)) * diff ⟨k, hk⟩ =
                  (x + (m : ZMod (p ^ d)) * diff ⟨k, hk⟩) + diff ⟨k, hk⟩ := by push_cast; ring
              rw [hEq]; exact hinv hmem
          have hC_sub : C ⊆ T k hk.le ∩ C := by
            intro y hy
            rw [Finset.mem_add] at hy
            rcases hy with ⟨x', hx', h, hh, rfl⟩
            rw [Finset.mem_singleton] at hx'; subst hx'
            obtain ⟨m, hm⟩ := hgen ⟨k, hk⟩ h hh
            rw [← hm]; exact hiter m
          exact absurd (Finset.card_le_card hC_sub) (not_le_of_gt hlt_C)
        rw [Finset.not_subset] at hnot_inv
        obtain ⟨y, hy_shift, hy_not⟩ := hnot_inv
        rw [Finset.mem_add] at hy_shift
        rcases hy_shift with ⟨a, ha, d', hd', rfl⟩
        rw [Finset.mem_singleton] at hd'; subst hd'
        have ha_T : a ∈ T k hk.le := (Finset.mem_inter.mp ha).1
        have ha_C : a ∈ C := (Finset.mem_inter.mp ha).2
        have hy_C : a + diff ⟨k, hk⟩ ∈ C := by
          rw [Finset.mem_add] at ha_C ⊢
          rcases ha_C with ⟨x', hx', h, hh, rfl⟩
          refine ⟨x', hx', h + diff ⟨k, hk⟩, ?_, by abel⟩
          rw [hHj_mem] at hh ⊢
          rw [map_add, hh, hdiff_j ⟨k, hk⟩, add_zero]
        have hy_T1 : a + diff ⟨k, hk⟩ ∈ T (k + 1) hk_le ∩ C := by
          rw [Finset.mem_inter, hT_step k hk]
          exact ⟨Finset.mem_union_right _ (Finset.mem_add.mpr ⟨a, ha_T, diff ⟨k, hk⟩, Finset.mem_singleton_self _, rfl⟩), hy_C⟩
        have hssub : T k hk.le ∩ C ⊂ T (k + 1) hk_le ∩ C :=
          Finset.ssubset_iff_of_subset hsub |>.mpr ⟨a + diff ⟨k, hk⟩, hy_T1, hy_not⟩
        have hlt_card : (T k hk.le ∩ C).card + 1 ≤ (T (k + 1) hk_le ∩ C).card :=
          Finset.card_lt_card hssub
        have hih := ih hk.le
        have hmin_lt : min (p ^ (d - j)) (1 + k) < p ^ (d - j) :=
          lt_of_le_of_lt hih (by rwa [← hC_card])
        have h1k_le : 1 + k ≤ (T k hk.le ∩ C).card := by
          have : min (p ^ (d - j)) (1 + k) = 1 + k := min_eq_right (by omega)
          rwa [this] at hih
        exact le_trans (min_le_right _ _) (by omega)
  -- At `n = p ^ d`, `S₀ + Hj ⊆ T (p ^ d)`
  have hcover : S₀ + Hj ⊆ T (p ^ d) le_rfl := by
    intro y hy
    rw [Finset.mem_add] at hy
    rcases hy with ⟨x, hx, h, hh, rfl⟩
    have hcard_ge := hT_grow x hx (p ^ d) le_rfl
    have hpow_le : p ^ (d - j) ≤ 1 + p ^ d :=
      le_trans (Nat.pow_le_pow_right hp_pos (Nat.sub_le d j)) (Nat.le_add_left _ _)
    rw [min_eq_left hpow_le] at hcard_ge
    have hC_card : ({x} + Hj : Finset (ZMod (p ^ d))).card = p ^ (d - j) := by
      rw [add_comm, finset_add_singleton_card, hHj_card]
    have heq : T (p ^ d) le_rfl ∩ ({x} + Hj) = {x} + Hj :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hC_card]; exact hcard_ge)
    have hmem : x + h ∈ {x} + Hj := Finset.mem_add.mpr ⟨x, Finset.mem_singleton_self x, h, hh, rfl⟩
    rw [← heq, Finset.mem_inter] at hmem
    exact hmem.1
  -- Relate `T (p ^ d) + {∑ u}` to `S₀ + ∑ B`
  have hT_sub : ∀ (n : ℕ) (hn : n ≤ p ^ d),
      T n hn + {∑ i : Fin (p ^ d), if i.1 < n then u i else 0} ⊆
        S₀ + (Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < n)).sum B := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [hT_zero]
      intro z hz
      simp only [Finset.mem_add, Finset.mem_singleton] at hz
      rcases hz with ⟨a, ha, _, rfl, rfl⟩
      have h0 : (∑ i : Fin (p ^ d), if i.1 < 0 then u i else 0) = 0 := by simp
      rw [h0, add_zero]
      have hf0 : Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < 0) = ∅ := by ext i; simp
      rw [hf0, Finset.sum_empty, add_zero]
      exact ha
    | succ k ih =>
      intro hk_le
      have hk : k < p ^ d := hk_le
      set idx : Fin (p ^ d) := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < k) := by simp [idx]
      have hsum_u : (∑ i : Fin (p ^ d), if i.1 < k + 1 then u i else 0) =
          (∑ i : Fin (p ^ d), if i.1 < k then u i else 0) + u idx := by
        have h1 : ∀ i : Fin (p ^ d), (if i.1 < k + 1 then u i else 0) =
            (if i.1 < k then u i else 0) + (if i = idx then u idx else 0) := by
          intro i
          by_cases hlt : i.1 < k
          · have hne : i ≠ idx := by intro heq; rw [heq] at hlt; exact lt_irrefl k hlt
            have hlt1 : i.1 < k + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = idx
            · subst heq; simp [idx]
            · have hlt1 : ¬ i.1 < k + 1 := by
                intro h; apply heq; exact Fin.ext (by dsimp [idx]; omega)
              simp [hlt, hlt1, heq]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hfilt, Finset.sum_insert hnotmem, hT_step k hk, hsum_u]
      intro z hz
      rw [Finset.mem_add] at hz
      rcases hz with ⟨a, ha, s, hs, rfl⟩
      rw [Finset.mem_singleton] at hs; subst hs
      have hIH := ih hk.le
      rw [Finset.mem_union] at ha
      rcases ha with ha0 | ha1
      · have hmem1 : a + ∑ i : Fin (p ^ d), (if i.1 < k then u i else 0) ∈
            S₀ + (Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < k)).sum B :=
          hIH (Finset.mem_add.mpr ⟨a, ha0, _, Finset.mem_singleton_self _, rfl⟩)
        have hEq : a + ((∑ i : Fin (p ^ d), if i.1 < k then u i else 0) + u idx) =
            (a + ∑ i : Fin (p ^ d), if i.1 < k then u i else 0) + u idx := by abel
        rw [hEq, add_comm (B idx), ← add_assoc]
        exact Finset.add_mem_add hmem1 (hu_mem idx)
      · rw [Finset.mem_add] at ha1
        rcases ha1 with ⟨a0, ha0, dd, hdd, rfl⟩
        rw [Finset.mem_singleton] at hdd; subst hdd
        have hmem1 : a0 + ∑ i : Fin (p ^ d), (if i.1 < k then u i else 0) ∈
            S₀ + (Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < k)).sum B :=
          hIH (Finset.mem_add.mpr ⟨a0, ha0, _, Finset.mem_singleton_self _, rfl⟩)
        have hEq : a0 + diff idx + ((∑ i : Fin (p ^ d), if i.1 < k then u i else 0) + u idx) =
            (a0 + ∑ i : Fin (p ^ d), if i.1 < k then u i else 0) + v idx := by
          dsimp only [diff]; abel
        rw [hEq, add_comm (B idx), ← add_assoc]
        exact Finset.add_mem_add hmem1 (hv_mem idx)
  -- Exact cardinality of `S₀ + Hj`
  have hcard_S0Hj : (S₀ + Hj).card = (S₀.image (projHom p hj.le)).card * p ^ (d - j) := by
    have hpre : S₀ + Hj = Finset.univ.filter (fun z : ZMod (p ^ d) => projHom p hj.le z ∈ S₀.image (projHom p hj.le)) := by
      ext z
      simp only [Finset.mem_add, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hHj_mem]
      constructor
      · rintro ⟨x, hx, h, hh, rfl⟩
        exact ⟨x, hx, by rw [map_add, hh, add_zero]⟩
      · rintro ⟨x, hx, hEq⟩
        exact ⟨x, hx, z - x, by rw [map_sub, hEq, sub_self], add_sub_cancel x z⟩
    rw [hpre]
    have hfiber : ∀ y ∈ S₀.image (projHom p hj.le),
        (Finset.univ.filter (fun z : ZMod (p ^ d) => projHom p hj.le z = y)).card = p ^ (d - j) := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, _, rfl⟩
      have hcoset : Finset.univ.filter (fun z : ZMod (p ^ d) => projHom p hj.le z = projHom p hj.le x) = {x} + Hj := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_add, Finset.mem_singleton, hHj_mem]
        constructor
        · intro hz; exact ⟨x, rfl, z - x, by rw [map_sub, hz, sub_self], add_sub_cancel x z⟩
        · rintro ⟨_, rfl, h, hh, rfl⟩; rw [map_add, hh, add_zero]
      rw [hcoset, add_comm, finset_add_singleton_card, hHj_card]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := projHom p hj.le)
      (s := Finset.univ.filter (fun z : ZMod (p ^ d) => projHom p hj.le z ∈ S₀.image (projHom p hj.le)))
      (t := S₀.image (projHom p hj.le))
      (fun z hz => (Finset.mem_filter.mp hz).2)
    rw [hpart]
    have hcongr : ∀ y ∈ S₀.image (projHom p hj.le),
        (Finset.filter (fun z => projHom p hj.le z = y)
          (Finset.univ.filter (fun z => projHom p hj.le z ∈ S₀.image (projHom p hj.le)))).card = p ^ (d - j) := by
      intro y hy
      have heq : Finset.filter (fun z => projHom p hj.le z = y)
          (Finset.univ.filter (fun z => projHom p hj.le z ∈ S₀.image (projHom p hj.le))) =
          Finset.univ.filter (fun z => projHom p hj.le z = y) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
      rw [heq]; exact hfiber y hy
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  refine ⟨∑ i : Fin (p ^ d), u i, ?_, hcard_S0Hj⟩
  have h1 := hT_sub (p ^ d) le_rfl
  have hsum_all : (∑ i : Fin (p ^ d), if i.1 < p ^ d then u i else 0) = ∑ i : Fin (p ^ d), u i :=
    Finset.sum_congr rfl fun i _ => ite_eq_left i.2
  have hfilt_all : Finset.univ.filter (fun i : Fin (p ^ d) => i.1 < p ^ d) = Finset.univ := by
    ext i; simp
  rw [hsum_all, hfilt_all] at h1
  exact Finset.Subset.trans (Finset.add_subset_add_right hcover) h1

/-- **Ruzsa's Triangle Inequality (`lemma_ruzsa_triangle`):**
For any finite subsets `X, Y, Z` of a finite abelian group `G`,
`X.card * (Y - Z).card ≤ (X - Y).card * (X - Z).card`. -/
theorem lemma_ruzsa_triangle {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y Z : Finset G) :
    X.card * (Y - Z).card ≤ (X - Y).card * (X - Z).card := by
  classical
  have hwit : ∀ d : G, d ∈ Y - Z → ∃ p : G × G, p.1 ∈ Y ∧ p.2 ∈ Z ∧ p.1 - p.2 = d := by
    intro d hd
    rcases Finset.mem_sub.mp hd with ⟨y, hy, z, hz, rfl⟩
    exact ⟨(y, z), hy, hz, rfl⟩
  let pick : G → G × G := fun d =>
    if hd : d ∈ Y - Z then (hwit d hd).choose else (0, 0)
  have hpick_spec : ∀ d ∈ Y - Z, (pick d).1 ∈ Y ∧ (pick d).2 ∈ Z ∧ (pick d).1 - (pick d).2 = d := by
    intro d hd
    dsimp only [pick]
    rw [dite_eq_left hd]
    exact (hwit d hd).choose_spec
  let φ : G × G → G × G := fun q => (q.1 - (pick q.2).1, q.1 - (pick q.2).2)
  have hmaps : Set.MapsTo φ (X ×ˢ (Y - Z) : Finset (G × G)) ((X - Y) ×ˢ (X - Z) : Finset (G × G)) := by
    rintro ⟨x, d⟩ hxd
    simp only [Finset.mem_coe, Finset.mem_product] at hxd ⊢
    obtain ⟨hy, hz, _⟩ := hpick_spec d hxd.2
    exact ⟨Finset.sub_mem_sub hxd.1 hy, Finset.sub_mem_sub hxd.1 hz⟩
  have hinj : Set.InjOn φ (X ×ˢ (Y - Z) : Finset (G × G)) := by
    rintro ⟨x₁, d₁⟩ h1 ⟨x₂, d₂⟩ h2 hEq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hEq1 : x₁ - (pick d₁).1 = x₂ - (pick d₂).1 := congrArg Prod.fst hEq
    have hEq2 : x₁ - (pick d₁).2 = x₂ - (pick d₂).2 := congrArg Prod.snd hEq
    have hd₁ := (hpick_spec d₁ h1.2).2.2
    have hd₂ := (hpick_spec d₂ h2.2).2.2
    have hd : d₁ = d₂ := by
      calc d₁ = (pick d₁).1 - (pick d₁).2 := hd₁.symm
        _ = (x₁ - (pick d₁).2) - (x₁ - (pick d₁).1) := by abel
        _ = (x₂ - (pick d₂).2) - (x₂ - (pick d₂).1) := by rw [hEq1, hEq2]
        _ = (pick d₂).1 - (pick d₂).2 := by abel
        _ = d₂ := hd₂
    subst hd
    have hx : x₁ = x₂ := sub_left_injective hEq1
    exact Prod.ext hx rfl
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  simpa [Finset.card_product] using hcard

/-- **Petridis's Core Inductive Lemma:**
If nonempty `Y ⊆ H` minimizes `(Y - H).card / Y.card`, then for every finite `C ⊆ G`,
`|(Y - H) + C| * |Y| ≤ |Y - H| * |Y + C|`. -/
private lemma petridis_step {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H Y : Finset G) (hY : Y.Nonempty) (hYH : Y ⊆ H)
    (hmin : ∀ Z : Finset G, Z.Nonempty → Z ⊆ H →
      ((Y - H).card : ℝ) / (Y.card : ℝ) ≤ ((Z - H).card : ℝ) / (Z.card : ℝ)) :
    ∀ C : Finset G, (((Y - H) + C).card : ℝ) ≤ (((Y - H).card : ℝ) / (Y.card : ℝ)) * ((Y + C).card : ℝ) := by
  set C₁ : ℝ := ((Y - H).card : ℝ) / (Y.card : ℝ)
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hC1_mul : C₁ * (Y.card : ℝ) = ((Y - H).card : ℝ) := div_mul_cancel₀ _ hY_pos.ne'
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C' hc ih =>
    have hYC_union : Y + insert c C' = (Y + C') ∪ (Y + {c}) := by
      ext x; simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, a, ha | ha, rfl⟩
        · exact Or.inr ⟨y, hy, c, rfl, by rw [ha]⟩
        · exact Or.inl ⟨y, hy, a, ha, rfl⟩
      · rintro (⟨y, hy, a, ha, rfl⟩ | ⟨y, hy, a, ha, rfl⟩)
        · exact ⟨y, hy, a, Or.inr ha, rfl⟩
        · exact ⟨y, hy, c, Or.inl rfl, by rw [ha]⟩
    have hYHC_union : (Y - H) + insert c C' = ((Y - H) + C') ∪ ((Y - H) + {c}) := by
      ext x; simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, a, ha | ha, rfl⟩
        · exact Or.inr ⟨y, hy, c, rfl, by rw [ha]⟩
        · exact Or.inl ⟨y, hy, a, ha, rfl⟩
      · rintro (⟨y, hy, a, ha, rfl⟩ | ⟨y, hy, a, ha, rfl⟩)
        · exact ⟨y, hy, a, Or.inr ha, rfl⟩
        · exact ⟨y, hy, c, Or.inl rfl, by rw [ha]⟩
    set Z : Finset G := Y.filter (fun y => y + c ∈ Y + C')
    have hZ_sub_Y : Z ⊆ Y := Finset.filter_subset _ _
    have hZ_inter : (Y + C') ∩ (Y + {c}) = Z + {c} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_add, Finset.mem_singleton, Finset.mem_filter, Z]
      constructor
      · rintro ⟨hx1, y, hy, a, ha, rfl⟩
        rw [ha] at hx1 ⊢
        exact ⟨y, ⟨hy, hx1⟩, c, rfl, rfl⟩
      · rintro ⟨y, ⟨hy, hyc⟩, a, ha, rfl⟩
        rw [ha]
        exact ⟨hyc, y, hy, c, rfl, rfl⟩
    have hcard_YC : ((Y + insert c C').card : ℝ) + (Z.card : ℝ) =
        ((Y + C').card : ℝ) + (Y.card : ℝ) := by
      have hnat := Finset.card_union_add_card_inter (Y + C') (Y + {c})
      rw [← hYC_union, hZ_inter, finset_add_singleton_card, finset_add_singleton_card] at hnat
      exact_mod_cast hnat
    have hZH_inter : (Z - H) + {c} ⊆ ((Y - H) + C') ∩ ((Y - H) + {c}) := by
      intro x hx
      rw [Finset.mem_add] at hx
      rcases hx with ⟨d, hd, c1, hc1, rfl⟩
      rw [Finset.mem_singleton] at hc1; rw [hc1]
      rw [Finset.mem_sub] at hd
      rcases hd with ⟨z, hz, h, hh, rfl⟩
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_inter]
      refine ⟨?_, Finset.mem_add.mpr ⟨z - h, Finset.sub_mem_sub hz.1 hh, c, Finset.mem_singleton_self c, rfl⟩⟩
      rcases Finset.mem_add.mp hz.2 with ⟨y', hy', c', hc'', hEq⟩
      exact Finset.mem_add.mpr ⟨y' - h, Finset.sub_mem_sub hy' hh, c', hc'', by
        calc y' - h + c' = (y' + c') - h := by abel
          _ = (z + c) - h := by rw [hEq]
          _ = z - h + c := by abel⟩
    have hcard_YHC : (((Y - H) + insert c C').card : ℝ) + ((Z - H).card : ℝ) ≤
        (((Y - H) + C').card : ℝ) + ((Y - H).card : ℝ) := by
      have hnat := Finset.card_union_add_card_inter ((Y - H) + C') ((Y - H) + {c})
      rw [← hYHC_union, finset_add_singleton_card] at hnat
      have hle := Finset.card_le_card hZH_inter
      rw [finset_add_singleton_card] at hle
      have hle_nat : ((Y - H) + insert c C').card + (Z - H).card ≤ ((Y - H) + C').card + (Y - H).card := by omega
      exact_mod_cast hle_nat
    have hZ_bound : C₁ * (Z.card : ℝ) ≤ ((Z - H).card : ℝ) := by
      by_cases hZe : Z.Nonempty
      · have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZe.card_pos
        have hm := hmin Z hZe (Finset.Subset.trans hZ_sub_Y hYH)
        exact (le_div_iff₀ hZ_pos).mp hm
      · rw [Finset.not_nonempty_iff_eq_empty] at hZe
        simp [hZe]
    nlinarith

/-- **Lemma 1.2 (`lemma_petridis_ruzsa`):**
For any finite nonempty `H` in an abelian group `G` with `|(H - H)| ≤ C₀ * |H|`,
for every integer `k ≥ 1`, `|(sumsetPow (k + 1) H - H)| ≤ C₀ ^ (k + 2) * |H|`. -/
theorem lemma_petridis_ruzsa {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : Finset G) (hH : H.Nonempty) {C₀ : ℝ}
    (hC₀ : ((H - H).card : ℝ) ≤ C₀ * (H.card : ℝ)) (k : ℕ) :
    ((sumsetPow (k + 1) H - H).card : ℝ) ≤ C₀ ^ (k + 2) * (H.card : ℝ) := by
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hC₀_nn : 0 ≤ C₀ := by
    have hnn : (0 : ℝ) ≤ ((H - H).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  let nonEmptySubs : Finset (Finset G) := H.powerset.filter (fun Z => Z.Nonempty)
  have hne_subs : nonEmptySubs.Nonempty := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hH⟩⟩
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image nonEmptySubs
    (fun Z => ((Z - H).card : ℝ) / (Z.card : ℝ)) hne_subs
  rw [Finset.mem_filter, Finset.mem_powerset] at hY_mem
  obtain ⟨hYH, hY⟩ := hY_mem
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  set C₁ : ℝ := ((Y - H).card : ℝ) / (Y.card : ℝ)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₁_le : C₁ ≤ C₀ := by
    have hle_H := hY_min H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hH⟩)
    exact le_trans hle_H ((div_le_iff₀ hH_pos).mpr hC₀)
  have hmin_prop : ∀ Z : Finset G, Z.Nonempty → Z ⊆ H → C₁ ≤ ((Z - H).card : ℝ) / (Z.card : ℝ) := by
    intro Z hZ hZH
    exact hY_min Z (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZH, hZ⟩)
  -- Inductive bound `|Y - sumsetPow r H| ≤ C₁ ^ r * |Y|`
  have hind : ∀ r : ℕ, ((Y - sumsetPow r H).card : ℝ) ≤ C₁ ^ r * (Y.card : ℝ) := by
    intro r
    induction r with
    | zero =>
      have h0 : Y - sumsetPow 0 H = Y := by
        ext x; simp
      rw [h0, pow_zero, one_mul]
    | succ r ihr =>
      have heq : Y - sumsetPow (r + 1) H = (Y - H) + (- sumsetPow r H) := by
        ext x
        simp only [sumsetPow_succ, Finset.mem_sub, Finset.mem_add, Finset.mem_neg]
        constructor
        · rintro ⟨y, hy, w, ⟨s, hs, h, hh, rfl⟩, rfl⟩
          exact ⟨y - h, ⟨y, hy, h, hh, rfl⟩, -s, ⟨s, hs, rfl⟩, by abel⟩
        · rintro ⟨d, ⟨y, hy, h, hh, rfl⟩, t, ⟨s, hs, rfl⟩, rfl⟩
          exact ⟨y, hy, s + h, ⟨s, hs, h, hh, rfl⟩, by abel⟩
      have heq2 : Y + (- sumsetPow r H) = Y - sumsetPow r H := by
        ext x
        simp only [Finset.mem_add, Finset.mem_neg, Finset.mem_sub]
        constructor
        · rintro ⟨y, hy, t, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨y, hy, s, hs, by abel⟩
        · rintro ⟨y, hy, s, hs, rfl⟩; exact ⟨y, hy, -s, ⟨s, hs, rfl⟩, by abel⟩
      rw [heq]
      calc (((Y - H) + (- sumsetPow r H)).card : ℝ)
          ≤ C₁ * ((Y + (- sumsetPow r H)).card : ℝ) := petridis_step H Y hY hYH hmin_prop (- sumsetPow r H)
        _ = C₁ * ((Y - sumsetPow r H).card : ℝ) := by rw [heq2]
        _ ≤ C₁ * (C₁ ^ r * (Y.card : ℝ)) := mul_le_mul_of_nonneg_left ihr hC₁_nn
        _ = C₁ ^ (r + 1) * (Y.card : ℝ) := by rw [pow_succ']; ring
  -- Apply Ruzsa triangle inequality to `(Y, H, sumsetPow (k + 1) H)`
  have hruz : (Y.card : ℝ) * ((H - sumsetPow (k + 1) H).card : ℝ) ≤
      ((Y - H).card : ℝ) * ((Y - sumsetPow (k + 1) H).card : ℝ) := by
    exact_mod_cast lemma_ruzsa_triangle Y H (sumsetPow (k + 1) H)
  rw [finset_sub_comm_card H (sumsetPow (k + 1) H)] at hruz
  have hYH_eq : ((Y - H).card : ℝ) = C₁ * (Y.card : ℝ) := (div_mul_cancel₀ _ hY_pos.ne').symm
  have h1 : (Y.card : ℝ) * ((sumsetPow (k + 1) H - H).card : ℝ) ≤
      (C₁ * (Y.card : ℝ)) * (C₁ ^ (k + 1) * (Y.card : ℝ)) := by
    calc (Y.card : ℝ) * ((sumsetPow (k + 1) H - H).card : ℝ)
        ≤ ((Y - H).card : ℝ) * ((Y - sumsetPow (k + 1) H).card : ℝ) := hruz
      _ = (C₁ * (Y.card : ℝ)) * ((Y - sumsetPow (k + 1) H).card : ℝ) := by rw [hYH_eq]
      _ ≤ (C₁ * (Y.card : ℝ)) * (C₁ ^ (k + 1) * (Y.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hind (k + 1)) (mul_nonneg hC₁_nn hY_pos.le)
  have h2 : ((sumsetPow (k + 1) H - H).card : ℝ) ≤ C₁ ^ (k + 2) * (Y.card : ℝ) := by
    have hrew : (C₁ * (Y.card : ℝ)) * (C₁ ^ (k + 1) * (Y.card : ℝ)) =
        (Y.card : ℝ) * (C₁ ^ (k + 2) * (Y.card : ℝ)) := by rw [pow_succ']; ring
    rw [hrew] at h1
    exact le_of_mul_le_mul_left h1 hY_pos
  have hY_le_H : (Y.card : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hYH)
  calc ((sumsetPow (k + 1) H - H).card : ℝ)
      ≤ C₁ ^ (k + 2) * (Y.card : ℝ) := h2
    _ ≤ C₀ ^ (k + 2) * (H.card : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ hC₁_nn hC₁_le (k + 2)) hY_le_H hY_pos.le (pow_nonneg hC₀_nn _)

/-- Representation count `(1_A * 1_B)(z) = #{(a, b) ∈ A × B | a + b = z}`. -/
def repCount {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (z : G) : ℕ :=
  (A.filter (fun a => z - a ∈ B)).card

/-- Additive energy `E(A, B) = ∑ z, ((1_A * 1_B)(z)) ^ 2`. -/
noncomputable def addEnergy {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : ℝ :=
  ∑ z : G, ((repCount A B z : ℝ)) ^ 2

lemma repCount_le_card_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (z : G) : repCount A B z ≤ B.card := by
  unfold repCount
  refine Finset.card_le_card_of_injOn (fun a => z - a) ?_ ?_
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a₁ _ a₂ _ hEq; exact sub_right_injective hEq

lemma sum_repCount {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : ∑ z : G, repCount A B z = A.card * B.card := by
  unfold repCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ a ∈ A, (∑ z : G, if z - a ∈ B then 1 else 0) = B.card := by
    intro a _
    have hshift : (∑ z : G, if z - a ∈ B then 1 else 0) = ∑ z : G, if z ∈ B then 1 else 0 :=
      Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl
    rw [hshift, ← Finset.card_filter]
    have : Finset.univ.filter (fun z : G => z ∈ B) = B := by ext z; simp
    rw [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]

/-- One step of Dependent Random Choice in the bipartite graph `{(v, u) ∈ V × U | v + u ∈ S}`. -/
private lemma bsg_drc_step {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (S V U : Finset G) (hV : V.Nonempty) (hU : U.Nonempty)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hE : δ * (V.card : ℝ) * (U.card : ℝ) ≤ ∑ v ∈ V, ((U.filter (fun u => v + u ∈ S)).card : ℝ)) :
    let Uhi := U.filter (fun u => (δ / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u ∈ S)).card : ℝ))
    let good : G → G → Prop := fun u₁ u₂ =>
      (δ ^ 2 / 32) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card : ℝ)
    ∃ H : Finset G, H ⊆ Uhi ∧ H.Nonempty ∧
      (δ / 3) * (U.card : ℝ) ≤ (H.card : ℝ) ∧
      ((((H ×ˢ H).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) ≤ (1 / 4 : ℝ) * (H.card : ℝ) ^ 2 := by
  classical
  dsimp only
  set Uhi := U.filter (fun u => (δ / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u ∈ S)).card : ℝ))
  let good : G → G → Prop := fun u₁ u₂ =>
    (δ ^ 2 / 32) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card : ℝ)
  let W : G → Finset G := fun v => Uhi.filter (fun u => v + u ∈ S)
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  -- Count edges from `Uhi`
  have hswap : ∀ (U' : Finset G),
      ∑ v ∈ V, ((U'.filter (fun u => v + u ∈ S)).card : ℝ) =
      ∑ u ∈ U', ((V.filter (fun v => v + u ∈ S)).card : ℝ) := by
    intro U'
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  have hE_hi : (δ / 2) * (V.card : ℝ) * (U.card : ℝ) ≤ ∑ v ∈ V, ((W v).card : ℝ) := by
    rw [hswap Uhi]
    rw [hswap U] at hE
    have hsplit : ∑ u ∈ U, ((V.filter (fun v => v + u ∈ S)).card : ℝ) =
        ∑ u ∈ Uhi, ((V.filter (fun v => v + u ∈ S)).card : ℝ) +
        ∑ u ∈ U.filter (fun u => ¬ ((δ / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u ∈ S)).card : ℝ))),
          ((V.filter (fun v => v + u ∈ S)).card : ℝ) := by
      exact (Finset.sum_filter_add_sum_filter_not U _ _).symm
    have hlo : ∑ u ∈ U.filter (fun u => ¬ ((δ / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u ∈ S)).card : ℝ))),
        ((V.filter (fun v => v + u ∈ S)).card : ℝ) ≤ (δ / 2) * (V.card : ℝ) * (U.card : ℝ) := by
      calc _ ≤ ∑ _u ∈ U.filter (fun u => ¬ ((δ / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u ∈ S)).card : ℝ))),
              ((δ / 2) * (V.card : ℝ)) := Finset.sum_le_sum fun u hu => le_of_not_ge (Finset.mem_filter.mp hu).2
        _ = ((U.filter _).card : ℝ) * ((δ / 2) * (V.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U.card : ℝ) * ((δ / 2) * (V.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ = (δ / 2) * (V.card : ℝ) * (U.card : ℝ) := by ring
    linarith
  -- Cauchy-Schwarz: `∑_v |W v|^2 ≥ (δ^2 / 4) |V| |U|^2`
  have hCS : (δ ^ 2 / 4) * (V.card : ℝ) * (U.card : ℝ) ^ 2 ≤ ∑ v ∈ V, ((W v).card : ℝ) ^ 2 := by
    have h1 : (∑ v ∈ V, ((W v).card : ℝ)) ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, ((W v).card : ℝ) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) (fun v => ((W v).card : ℝ))
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs
    have h2 : ((δ / 2) * (V.card : ℝ) * (U.card : ℝ)) ^ 2 ≤ (∑ v ∈ V, ((W v).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_hi 2
    have h3 : (V.card : ℝ) * ((δ ^ 2 / 4) * (V.card : ℝ) * (U.card : ℝ) ^ 2) ≤
        (V.card : ℝ) * ∑ v ∈ V, ((W v).card : ℝ) ^ 2 := by
      have hrew : ((δ / 2) * (V.card : ℝ) * (U.card : ℝ)) ^ 2 =
          (V.card : ℝ) * ((δ ^ 2 / 4) * (V.card : ℝ) * (U.card : ℝ) ^ 2) := by ring
      rw [← hrew]; exact le_trans h2 h1
    exact le_of_mul_le_mul_left h3 hV_pos
  -- Count bad pairs summed over `v ∈ V`
  let Xbad : G → ℝ := fun v => (((W v ×ˢ W v).filter (fun p => ¬ good p.1 p.2)).card : ℝ)
  have hbad_sum : ∑ v ∈ V, Xbad v ≤ (δ ^ 2 / 32) * (V.card : ℝ) * (U.card : ℝ) ^ 2 := by
    have hswap_bad : ∑ v ∈ V, Xbad v =
        ∑ p ∈ (Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2),
          ((V.filter (fun v => v + p.1 ∈ S ∧ v + p.2 ∈ S)).card : ℝ) := by
      dsimp only [Xbad, W]
      have hl : ∀ v ∈ V, ((((Uhi.filter (fun u => v + u ∈ S) ×ˢ Uhi.filter (fun u => v + u ∈ S)).filter
            (fun p => ¬ good p.1 p.2)).card : ℝ)) =
          ∑ p ∈ (Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2),
            if v + p.1 ∈ S ∧ v + p.2 ∈ S then (1 : ℝ) else 0 := by
        intro v _
        rw [Finset.card_filter]
        have hfilt : (Uhi.filter (fun u => v + u ∈ S) ×ˢ Uhi.filter (fun u => v + u ∈ S)) =
            (Uhi ×ˢ Uhi).filter (fun p => v + p.1 ∈ S ∧ v + p.2 ∈ S) := by
          ext ⟨u₁, u₂⟩; simp [and_assoc, and_left_comm, and_comm]
        rw [hfilt, Finset.sum_filter, Nat.cast_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : v + p.1 ∈ S ∧ v + p.2 ∈ S <;> by_cases h2 : ¬ good p.1 p.2 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hl, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hswap_bad]
    calc ∑ p ∈ (Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2),
            ((V.filter (fun v => v + p.1 ∈ S ∧ v + p.2 ∈ S)).card : ℝ)
        ≤ ∑ _p ∈ (Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2), ((δ ^ 2 / 32) * (V.card : ℝ)) :=
          Finset.sum_le_sum fun p hp => le_of_not_ge (Finset.mem_filter.mp hp).2
      _ = ((((Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) * ((δ ^ 2 / 32) * (V.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((U.card : ℝ) ^ 2) * ((δ ^ 2 / 32) * (V.card : ℝ)) := by
          have hc1 : ((Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2)).card ≤ U.card * U.card := by
            calc _ ≤ (Uhi ×ˢ Uhi).card := Finset.card_filter_le _ _
              _ = Uhi.card * Uhi.card := Finset.card_product _ _
              _ ≤ U.card * U.card := Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
          have hc1R : ((((Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) ≤ (U.card : ℝ) ^ 2 := by
            have hcast : ((((Uhi ×ˢ Uhi).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) ≤ ((U.card * U.card : ℕ) : ℝ) :=
              Nat.cast_le.mpr hc1
            rw [Nat.cast_mul, ← sq] at hcast
            exact hcast
          exact mul_le_mul_of_nonneg_right hc1R (by positivity)
      _ = (δ ^ 2 / 32) * (V.card : ℝ) * (U.card : ℝ) ^ 2 := by ring
  -- Average over `v ∈ V` to find a deterministic `v_* ∈ V`
  have hcomb : (V.card : ℝ) * ((δ ^ 2 / 8) * (U.card : ℝ) ^ 2) ≤
      ∑ v ∈ V, (((W v).card : ℝ) ^ 2 - 4 * Xbad v) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hex : ∃ v ∈ V, (δ ^ 2 / 8) * (U.card : ℝ) ^ 2 ≤ ((W v).card : ℝ) ^ 2 - 4 * Xbad v := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v ∈ V, (((W v).card : ℝ) ^ 2 - 4 * Xbad v) <
        ∑ _v ∈ V, ((δ ^ 2 / 8) * (U.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hV hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨v, _, hv⟩ := hex
  have hXnn : 0 ≤ Xbad v := Nat.cast_nonneg _
  have hWsq : (δ ^ 2 / 8) * (U.card : ℝ) ^ 2 ≤ ((W v).card : ℝ) ^ 2 := by linarith
  have hWne : (W v).Nonempty := by
    by_contra hWe
    rw [Finset.not_nonempty_iff_eq_empty] at hWe
    rw [hWe, Finset.card_empty, Nat.cast_zero, zero_pow (by decide)] at hWsq
    have hpos : 0 < (δ ^ 2 / 8) * (U.card : ℝ) ^ 2 := by positivity
    linarith
  have hWge : (δ / 3) * (U.card : ℝ) ≤ ((W v).card : ℝ) := by
    have hsq1 : ((δ / 3) * (U.card : ℝ)) ^ 2 ≤ ((W v).card : ℝ) ^ 2 := by
      have : ((δ / 3) * (U.card : ℝ)) ^ 2 = (δ ^ 2 / 9) * (U.card : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg δ, sq_nonneg (U.card : ℝ)]
    nlinarith [show (0 : ℝ) ≤ (δ / 3) * (U.card : ℝ) by positivity,
               show (0 : ℝ) ≤ ((W v).card : ℝ) by positivity]
  have hbad_le : Xbad v ≤ (1 / 4 : ℝ) * ((W v).card : ℝ) ^ 2 := by
    have hpos : 0 ≤ (δ ^ 2 / 8) * (U.card : ℝ) ^ 2 := by positivity
    linarith
  exact ⟨W v, Finset.filter_subset _ _, hWne, hWge, hbad_le⟩

/-- Case 1 extraction in Asymmetric BSG: if `|U_next| ≤ γ * |Ht|` and at most `1/4` of pairs in
`Ht × Ht` are bad, then `H ⊆ Ht` has `|H| ≥ (1/4) |Ht|` and `|H - H| ≤ 12 * γ^2 * |H|`. -/
private lemma bsg_case1_doubling {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Ht : Finset G) (hHt_ne : Ht.Nonempty) (good : G → G → Prop) [DecidableRel good]
    {γ : ℝ} (_hγ0 : 0 ≤ γ)
    (hbad : ((((Ht ×ˢ Ht).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) ≤ (1 / 4 : ℝ) * (Ht.card : ℝ) ^ 2)
    (hsmall : ((((Ht ×ˢ Ht).filter (fun p => good p.1 p.2)).image (fun p => p.1 - p.2)).card : ℝ) ≤ γ * (Ht.card : ℝ)) :
    ∃ H : Finset G, H ⊆ Ht ∧ H.Nonempty ∧
      (1 / 4 : ℝ) * (Ht.card : ℝ) ≤ (H.card : ℝ) ∧
      ((H - H).card : ℝ) ≤ 12 * γ ^ 2 * (H.card : ℝ) := by
  classical
  set U_next : Finset G := ((Ht ×ˢ Ht).filter (fun p => good p.1 p.2)).image (fun p => p.1 - p.2)
  set H : Finset G := Ht.filter (fun u =>
    (2 / 3 : ℝ) * (Ht.card : ℝ) ≤ ((Ht.filter (fun u' => good u u')).card : ℝ))
  have hHt_pos : (0 : ℝ) < (Ht.card : ℝ) := Nat.cast_pos.mpr hHt_ne.card_pos
  have hH_lb_Ht : (1 / 4 : ℝ) * (Ht.card : ℝ) ≤ (H.card : ℝ) := by
    set Hc := Ht.filter (fun u => ¬ ((2 / 3 : ℝ) * (Ht.card : ℝ) ≤ ((Ht.filter (fun u' => good u u')).card : ℝ)))
    have hsum_c : (1 / 3 : ℝ) * (Ht.card : ℝ) * (Hc.card : ℝ) ≤
        ((((Ht ×ˢ Ht).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) := by
      have h1 : ∀ u ∈ Hc, (1 / 3 : ℝ) * (Ht.card : ℝ) ≤ ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) := by
        intro u hu
        have hlt : ((Ht.filter (fun u' => good u u')).card : ℝ) < (2 / 3 : ℝ) * (Ht.card : ℝ) :=
          lt_of_not_ge (Finset.mem_filter.mp hu).2
        have htot : (Ht.filter (fun u' => good u u')).card + (Ht.filter (fun u' => ¬ good u u')).card = Ht.card :=
          Finset.card_filter_add_card_filter_not _
        have htotR : ((Ht.filter (fun u' => good u u')).card : ℝ) + ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) = (Ht.card : ℝ) := by
          exact_mod_cast htot
        linarith
      have h2 : (1 / 3 : ℝ) * (Ht.card : ℝ) * (Hc.card : ℝ) ≤
          ∑ u ∈ Hc, ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum h1
      have h3 : ∑ u ∈ Hc, ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) ≤
          ∑ u ∈ Ht, ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      have h4 : ∑ u ∈ Ht, ((Ht.filter (fun u' => ¬ good u u')).card : ℝ) =
          ((((Ht ×ˢ Ht).filter (fun p => ¬ good p.1 p.2)).card : ℝ)) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_product']
      linarith
    have hHc_le : (Hc.card : ℝ) ≤ (3 / 4 : ℝ) * (Ht.card : ℝ) := by
      have hle : (1 / 3 : ℝ) * (Ht.card : ℝ) * (Hc.card : ℝ) ≤ (1 / 4 : ℝ) * (Ht.card : ℝ) ^ 2 :=
        le_trans hsum_c hbad
      nlinarith
    have htot : (H.card : ℝ) + (Hc.card : ℝ) = (Ht.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := Ht)
        (fun u => (2 / 3 : ℝ) * (Ht.card : ℝ) ≤ ((Ht.filter (fun u' => good u u')).card : ℝ))
    linarith
  have hH_ne : H.Nonempty := by
    by_contra hHe
    rw [Finset.not_nonempty_iff_eq_empty] at hHe
    rw [hHe, Finset.card_empty, Nat.cast_zero] at hH_lb_Ht
    linarith
  have hHH_le : ((H - H).card : ℝ) ≤ 12 * γ ^ 2 * (H.card : ℝ) := by
    have hwit : ∀ d : G, d ∈ H - H → ∃ p : G × G, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 - p.2 = d := by
      intro d hd
      rcases Finset.mem_sub.mp hd with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      exact ⟨(u₁, u₂), hu₁, hu₂, rfl⟩
    let pick : G → G × G := fun d => if hd : d ∈ H - H then (hwit d hd).choose else (0, 0)
    have hpick : ∀ d ∈ H - H, (pick d).1 ∈ H ∧ (pick d).2 ∈ H ∧ (pick d).1 - (pick d).2 = d := by
      intro d hd; dsimp only [pick]; rw [dite_eq_left hd]; exact (hwit d hd).choose_spec
    let Gpair : G → Finset G := fun d =>
      Ht.filter (fun w => good (pick d).1 w ∧ good (pick d).2 w)
    have hGpair_lb : ∀ d ∈ H - H, (1 / 3 : ℝ) * (Ht.card : ℝ) ≤ ((Gpair d).card : ℝ) := by
      intro d hd
      obtain ⟨h1, h2, _⟩ := hpick d hd
      have h1c := (Finset.mem_filter.mp h1).2
      have h2c := (Finset.mem_filter.mp h2).2
      set S1 := Ht.filter (fun w => good (pick d).1 w)
      set S2 := Ht.filter (fun w => good (pick d).2 w)
      have hinter : S1 ∩ S2 = Gpair d := by
        ext w; simp only [Finset.mem_inter, Finset.mem_filter, S1, S2, Gpair]
        exact ⟨fun ⟨⟨hw, g1⟩, ⟨_, g2⟩⟩ => ⟨hw, g1, g2⟩, fun ⟨hw, g1, g2⟩ => ⟨⟨hw, g1⟩, ⟨hw, g2⟩⟩⟩
      have hunion : (S1 ∪ S2).card ≤ Ht.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hinc := Finset.card_union_add_card_inter S1 S2
      rw [hinter] at hinc
      have hnat : S1.card + S2.card ≤ Ht.card + (Gpair d).card := by omega
      have hR : (S1.card : ℝ) + (S2.card : ℝ) ≤ (Ht.card : ℝ) + ((Gpair d).card : ℝ) := by exact_mod_cast hnat
      linarith
    set Pairs := (H - H).sigma Gpair
    let ψ : (Σ _ : G, G) → G × G := fun q => ((pick q.1).1 - q.2, (pick q.1).2 - q.2)
    have hmaps : Set.MapsTo ψ (Pairs : Finset (Σ _ : G, G)) (U_next ×ˢ U_next : Finset (G × G)) := by
      intro ⟨d, w⟩ hdw
      simp only [Finset.mem_coe, Finset.mem_sigma, Pairs] at hdw
      obtain ⟨hd, hw⟩ := hdw
      obtain ⟨h1, h2, _⟩ := hpick d hd
      have h1Ht : (pick d).1 ∈ Ht := (Finset.mem_filter.mp h1).1
      have h2Ht : (pick d).2 ∈ Ht := (Finset.mem_filter.mp h2).1
      rw [Finset.mem_filter] at hw
      simp only [Finset.mem_coe, Finset.mem_product, ψ, U_next]
      refine ⟨Finset.mem_image.mpr ⟨((pick d).1, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1Ht, hw.1⟩, hw.2.1⟩, rfl⟩,
        Finset.mem_image.mpr ⟨((pick d).2, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2Ht, hw.1⟩, hw.2.2⟩, rfl⟩⟩
    have hinj : Set.InjOn ψ (Pairs : Finset (Σ _ : G, G)) := by
      rintro ⟨d₁, w₁⟩ h1 ⟨d₂, w₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_sigma, Pairs] at h1 h2
      have hEq1 : (pick d₁).1 - w₁ = (pick d₂).1 - w₂ := congrArg Prod.fst hEq
      have hEq2 : (pick d₁).2 - w₁ = (pick d₂).2 - w₂ := congrArg Prod.snd hEq
      have hd₁ := (hpick d₁ h1.1).2.2
      have hd₂ := (hpick d₂ h2.1).2.2
      have hd : d₁ = d₂ := by
        calc d₁ = (pick d₁).1 - (pick d₁).2 := hd₁.symm
          _ = ((pick d₁).1 - w₁) - ((pick d₁).2 - w₁) := by abel
          _ = ((pick d₂).1 - w₂) - ((pick d₂).2 - w₂) := by rw [hEq1, hEq2]
          _ = (pick d₂).1 - (pick d₂).2 := by abel
          _ = d₂ := hd₂
      subst hd
      have hw : w₁ = w₂ := sub_right_injective hEq1
      subst hw; rfl
    have hcard_le : (Pairs.card : ℝ) ≤ (U_next.card : ℝ) ^ 2 := by
      have h := Finset.card_le_card_of_injOn ψ hmaps hinj
      rw [Finset.card_product] at h
      rw [sq]; exact_mod_cast h
    have hPairs_lb : ((H - H).card : ℝ) * ((1 / 3 : ℝ) * (Ht.card : ℝ)) ≤ (Pairs.card : ℝ) := by
      have hsc : Pairs.card = ∑ d ∈ H - H, (Gpair d).card := Finset.card_sigma (H - H) Gpair
      rw [hsc, Nat.cast_sum]
      calc ((H - H).card : ℝ) * ((1 / 3 : ℝ) * (Ht.card : ℝ))
          = ∑ _d ∈ H - H, ((1 / 3 : ℝ) * (Ht.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ H - H, ((Gpair d).card : ℝ) := Finset.sum_le_sum hGpair_lb
    have hUnext_sq : (U_next.card : ℝ) ^ 2 ≤ γ ^ 2 * (Ht.card : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall 2
      linarith [show (γ * (Ht.card : ℝ)) ^ 2 = γ ^ 2 * (Ht.card : ℝ) ^ 2 by ring]
    have hcomb_hh : ((H - H).card : ℝ) * ((1 / 3 : ℝ) * (Ht.card : ℝ)) ≤ γ ^ 2 * (Ht.card : ℝ) ^ 2 :=
      le_trans hPairs_lb (le_trans hcard_le hUnext_sq)
    have hcomb_div : ((H - H).card : ℝ) ≤ 3 * γ ^ 2 * (Ht.card : ℝ) := by
      have hmul : ((H - H).card : ℝ) * (Ht.card : ℝ) ≤ (3 * γ ^ 2 * (Ht.card : ℝ)) * (Ht.card : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right hmul hHt_pos
    nlinarith [sq_nonneg γ]
  exact ⟨H, Finset.filter_subset _ _, hH_ne, hH_lb_Ht, hHH_le⟩

/-- **Lemma 1.3 (`theorem_asymmetric_bsg_plunnecke`):**
Self-contained Asymmetric Balog–Szemerédi–Gowers + `k`-fold Plünnecke–Ruzsa theorem on any finite
abelian group `G`, completely independent of `|A| / |B|`. -/
theorem theorem_asymmetric_bsg_plunnecke {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {K : ℝ} (hK : 1 ≤ K)
    (hE : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ addEnergy A B)
    (m k_sum : ℕ) (hm : 1 ≤ m)
    (hB_large : (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (B.card : ℝ)) :
    let γ : ℝ := (Fintype.card G : ℝ) ^ ((1 : ℝ) / (m : ℝ))
    let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
    ∃ (A' H : Finset G),
      A' ⊆ A ∧ A'.Nonempty ∧ H.Nonempty ∧
      (δ_last / (16 * K ^ 2)) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((δ_last / 12) ^ m) * (B.card : ℝ) ≤ (H.card : ℝ) ∧
      ((A' + sumsetPow k_sum H).card : ℝ) ≤
        (128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (k_sum + 2) * γ ^ (2 * k_sum + 4) * (A'.card : ℝ) := by
  classical
  dsimp only
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hA.choose⟩)
  have hN_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨hA.choose⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set γ : ℝ := (Fintype.card G : ℝ) ^ ((1 : ℝ) / (m : ℝ))
  have hγ_ge1 : 1 ≤ γ := Real.one_le_rpow hN_ge1 (by positivity)
  have hγ_pow : γ ^ m = (Fintype.card G : ℝ) := by
    dsimp only [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hK_pos : 0 < K := by linarith
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  -- Step 0: Popular sums `S`
  set S : Finset G := Finset.univ.filter (fun z : G => (B.card : ℝ) / (2 * K) ≤ (repCount A B z : ℝ))
  have hS_energy : (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤
      ∑ z ∈ S, ((repCount A B z : ℝ)) ^ 2 := by
    have hsplit : addEnergy A B =
        ∑ z ∈ S, ((repCount A B z : ℝ)) ^ 2 +
        ∑ z ∈ Finset.univ.filter (fun z : G => ¬ ((B.card : ℝ) / (2 * K) ≤ (repCount A B z : ℝ))),
          ((repCount A B z : ℝ)) ^ 2 := (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hnotS : ∑ z ∈ Finset.univ.filter (fun z : G => ¬ ((B.card : ℝ) / (2 * K) ≤ (repCount A B z : ℝ))),
        ((repCount A B z : ℝ)) ^ 2 ≤ (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
      calc _ ≤ ∑ z ∈ Finset.univ.filter (fun z : G => ¬ ((B.card : ℝ) / (2 * K) ≤ (repCount A B z : ℝ))),
              ((B.card : ℝ) / (2 * K)) * (repCount A B z : ℝ) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hlt : (repCount A B z : ℝ) ≤ (B.card : ℝ) / (2 * K) := le_of_not_ge (Finset.mem_filter.mp hz).2
            rw [sq]; exact mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg _)
        _ = ((B.card : ℝ) / (2 * K)) * ∑ z ∈ Finset.univ.filter _, (repCount A B z : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((B.card : ℝ) / (2 * K)) * ∑ z : G, (repCount A B z : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _) (by positivity)
        _ = ((B.card : ℝ) / (2 * K)) * ((A.card : ℝ) * (B.card : ℝ)) := by
            have hs : ∑ z : G, (repCount A B z : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
              exact_mod_cast sum_repCount A B
            rw [hs]
        _ = (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 := by ring
    have hinv : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ 2 = 2 * ((1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2) := by
      field_simp [hK_pos.ne']
    linarith
  have hS_edges : (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ≤ ∑ z ∈ S, (repCount A B z : ℝ) := by
    have h1 : ∑ z ∈ S, ((repCount A B z : ℝ)) ^ 2 ≤ (B.card : ℝ) * ∑ z ∈ S, (repCount A B z : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (repCount_le_card_right A B z)) (Nat.cast_nonneg _)
    have h2 : (B.card : ℝ) * ((1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ)) ≤
        (B.card : ℝ) * ∑ z ∈ S, (repCount A B z : ℝ) := by linarith [show (B.card : ℝ) * ((1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ)) = (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 by ring]
    exact le_of_mul_le_mul_left h2 hB_pos
  have hS_lb : (A.card : ℝ) / (2 * K) ≤ (S.card : ℝ) := by
    have h1 : ∑ z ∈ S, ((repCount A B z : ℝ)) ^ 2 ≤ (S.card : ℝ) * (B.card : ℝ) ^ 2 := by
      calc _ ≤ ∑ _z ∈ S, (B.card : ℝ) ^ 2 := Finset.sum_le_sum fun z _ =>
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (repCount_le_card_right A B z)) 2
        _ = (S.card : ℝ) * (B.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ((A.card : ℝ) / (2 * K)) * (B.card : ℝ) ^ 2 ≤ (S.card : ℝ) * (B.card : ℝ) ^ 2 := by
      linarith [show ((A.card : ℝ) / (2 * K)) * (B.card : ℝ) ^ 2 = (1 / (2 * K)) * (A.card : ℝ) * (B.card : ℝ) ^ 2 by ring]
    exact le_of_mul_le_mul_right h2 (sq_pos_of_pos hB_pos)
  have hS_ub : (S.card : ℝ) ≤ 2 * K * (A.card : ℝ) := by
    have h1 : (S.card : ℝ) * ((B.card : ℝ) / (2 * K)) ≤ ∑ z ∈ S, (repCount A B z : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
    have h2 : ∑ z ∈ S, (repCount A B z : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      have hs : ∑ z : G, (repCount A B z : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
        exact_mod_cast sum_repCount A B
      rw [← hs]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have h3 : (S.card : ℝ) * ((B.card : ℝ) / (2 * K)) ≤ (2 * K * (A.card : ℝ)) * ((B.card : ℝ) / (2 * K)) := by
      have hr : (2 * K * (A.card : ℝ)) * ((B.card : ℝ) / (2 * K)) = (A.card : ℝ) * (B.card : ℝ) := by
        field_simp [hK_pos.ne']
      linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hS_ne : S.Nonempty := by
    by_contra hSe
    rw [Finset.not_nonempty_iff_eq_empty] at hSe
    rw [hSe, Finset.card_empty, Nat.cast_zero] at hS_lb
    have : 0 < (A.card : ℝ) / (2 * K) := by positivity
    linarith
  -- Density schedule `δ t = ((128 * K) ^ (2 ^ (t + 1) - 1))⁻¹`
  let δ : ℕ → ℝ := fun t => ((128 * K) ^ (2 ^ (t + 1) - 1))⁻¹
  have hδ_pos : ∀ t, 0 < δ t := fun t => by dsimp only [δ]; positivity
  have hδ_le1 : ∀ t, δ t ≤ 1 := fun t => by
    dsimp only [δ]
    refine inv_le_one_of_one_le₀ ?_
    exact one_le_pow₀ (by linarith)
  have hδ_anti : ∀ {t₁ t₂}, t₁ ≤ t₂ → δ t₂ ≤ δ t₁ := fun {t₁ t₂} hle => by
    dsimp only [δ]
    refine inv_anti₀ (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hle 1)) 1)
  have hδ_step : ∀ t, δ (t + 1) ≤ (δ t) ^ 2 / (64 * K) := by
    intro t
    dsimp only [δ]
    have hexp : 2 ^ (t + 1 + 1) - 1 = 2 * (2 ^ (t + 1) - 1) + 1 := by
      have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [hexp, pow_succ, inv_pow, div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hpow2 : (128 * K) ^ (2 * (2 ^ (t + 1) - 1)) = ((128 * K) ^ (2 ^ (t + 1) - 1)) ^ 2 := by
      rw [← pow_mul, mul_comm 2]
    rw [hpow2]
    nlinarith [pow_pos (show (0 : ℝ) < 128 * K by linarith) (2 * (2 ^ (t + 1) - 1)),
               sq_pos_of_pos (pow_pos (show (0 : ℝ) < 128 * K by linarith) (2 ^ (t + 1) - 1))]
  -- Helper: either we stop at some `t < m` with good `H`, or we reach step `t` with huge `U_t`
  let StopTarget : Prop :=
    ∃ (t : ℕ) (V H : Finset G), t < m ∧ (t = 0 ∧ V = A ∨ 1 ≤ t ∧ V = S) ∧ H.Nonempty ∧
      ((δ (m - 1) / 12) ^ m) * (B.card : ℝ) ≤ (H.card : ℝ) ∧
      ((H - H).card : ℝ) ≤ 12 * γ ^ 2 * (H.card : ℝ) ∧
      ∀ h ∈ H, (δ t / 2) * (V.card : ℝ) ≤ ((V.filter (fun v => v + h ∈ S)).card : ℝ)
  have hiter : ∀ t : ℕ, t ≤ m →
      StopTarget ∨
      ∃ (V U : Finset G), (t = 0 ∧ V = A ∨ 1 ≤ t ∧ V = S) ∧ V.Nonempty ∧ U.Nonempty ∧
        (t = 0 ∧ (B.card : ℝ) ≤ (U.card : ℝ) ∨
         1 ≤ t ∧ ((δ (m - 1) / 3) ^ t) * γ ^ t * (B.card : ℝ) < (U.card : ℝ)) ∧
        δ t * (V.card : ℝ) * (U.card : ℝ) ≤ ∑ v ∈ V, ((U.filter (fun u => v + u ∈ S)).card : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      refine ⟨A, B, Or.inl ⟨rfl, rfl⟩, hA, hB, Or.inl ⟨rfl, le_rfl⟩, ?_⟩
      have hsum : ∑ a ∈ A, ((B.filter (fun b => a + b ∈ S)).card : ℝ) = ∑ z ∈ S, (repCount A B z : ℝ) := by
        have h1 : ∀ a ∈ A, ((B.filter (fun b => a + b ∈ S)).card : ℝ) =
            ∑ z ∈ S, if z - a ∈ B then (1 : ℝ) else 0 := by
          intro a _
          have hcard_eq : (B.filter (fun b => a + b ∈ S)).card = (S.filter (fun z => z - a ∈ B)).card := by
            have himg : (B.filter (fun b => a + b ∈ S)).image (fun b => a + b) = S.filter (fun z => z - a ∈ B) := by
              ext z
              simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨b, ⟨hb, hab⟩, rfl⟩; exact ⟨hab, by simpa [add_sub_cancel_left] using hb⟩
              · rintro ⟨hzS, hza⟩; exact ⟨z - a, ⟨hza, by rwa [add_sub_cancel]⟩, add_sub_cancel a z⟩
            rw [← himg, Finset.card_image_of_injective _ (add_right_injective a)]
          rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold repCount
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hsum]
      have hδ0 : δ 0 ≤ 1 / (2 * K) := by
        dsimp only [δ]
        have : 2 ^ (0 + 1) - 1 = 1 := by decide
        rw [this, pow_one, one_div]
        exact inv_anti₀ (by linarith) (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ0 hA_pos.le) hB_pos.le) hS_edges
    | succ t ih =>
      intro ht1
      have ht_lt : t < m := ht1
      rcases ih (Nat.le_of_succ_le ht1) with hstop | ⟨V, U, hV_case, hV_ne, hU_ne, hU_lb_disj, hE_t⟩
      · exact Or.inl hstop
      · have hU_lb : ((δ (m - 1) / 3) ^ t) * γ ^ t * (B.card : ℝ) ≤ (U.card : ℝ) := by
          rcases hU_lb_disj with ⟨rfl, hle⟩ | ⟨_, hlt⟩
          · simpa using hle
          · exact hlt.le
        -- Apply DRC step
        obtain ⟨Ht, hHt_sub, hHt_ne, hHt_lb, hHt_bad⟩ := bsg_drc_step S V U hV_ne hU_ne (hδ_pos t) hE_t
        let good : G → G → Prop := fun u₁ u₂ =>
          (δ t ^ 2 / 32) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card : ℝ)
        set U_next : Finset G := ((Ht ×ˢ Ht).filter (fun p => good p.1 p.2)).image (fun p => p.1 - p.2)
        have hδ_ge : δ (m - 1) ≤ δ t := hδ_anti (by omega)
        by_cases hcase1 : (U_next.card : ℝ) ≤ γ * (Ht.card : ℝ)
        · -- Case 1: Stop!
          left
          obtain ⟨H, hH_sub, hH_ne, hH_lb_Ht, hHH_le⟩ :=
            bsg_case1_doubling Ht hHt_ne good (by linarith) hHt_bad hcase1
          have hH_lb_B : ((δ (m - 1) / 12) ^ m) * (B.card : ℝ) ≤ (H.card : ℝ) := by
            have h1 : (δ t / 12) * (U.card : ℝ) ≤ (H.card : ℝ) := by linarith
            have h2 : (δ (m - 1) / 12) * (((δ (m - 1) / 3) ^ t) * (B.card : ℝ)) ≤ (H.card : ℝ) := by
              have hγt : 1 ≤ γ ^ t := one_le_pow₀ hγ_ge1
              have hU2 : ((δ (m - 1) / 3) ^ t) * (B.card : ℝ) ≤ (U.card : ℝ) := by
                calc ((δ (m - 1) / 3) ^ t) * (B.card : ℝ)
                    = ((δ (m - 1) / 3) ^ t) * 1 * (B.card : ℝ) := by ring
                  _ ≤ ((δ (m - 1) / 3) ^ t) * γ ^ t * (B.card : ℝ) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγt (by positivity)) hB_pos.le
                  _ ≤ (U.card : ℝ) := hU_lb
              calc (δ (m - 1) / 12) * (((δ (m - 1) / 3) ^ t) * (B.card : ℝ))
                  ≤ (δ t / 12) * (U.card : ℝ) :=
                    mul_le_mul (by linarith) hU2 (by positivity) (by positivity)
                _ ≤ (H.card : ℝ) := h1
            have h3 : (δ (m - 1) / 12) ^ m ≤ (δ (m - 1) / 12) * (δ (m - 1) / 3) ^ t := by
              have hle1 : δ (m - 1) / 12 ≤ 1 := by have := hδ_le1 (m - 1); linarith
              calc (δ (m - 1) / 12) ^ m
                  ≤ (δ (m - 1) / 12) ^ (t + 1) := pow_le_pow_of_le_one (by positivity) hle1 (by omega)
                _ = (δ (m - 1) / 12) * (δ (m - 1) / 12) ^ t := by rw [pow_succ']
                _ ≤ (δ (m - 1) / 12) * (δ (m - 1) / 3) ^ t :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hδ_pos (m - 1)]) t) (by positivity)
            exact le_trans (mul_le_mul_of_nonneg_right h3 hB_pos.le) (by linarith)
          refine ⟨t, V, H, ht_lt, hV_case, hH_ne, hH_lb_B, hHH_le, ?_⟩
          intro h hh
          have hh_hi := hHt_sub (hH_sub hh)
          exact (Finset.mem_filter.mp hh_hi).2
        · -- Case 2: Continue to `t + 1`!
          right
          have hUnext_gt : γ * (Ht.card : ℝ) < (U_next.card : ℝ) := lt_of_not_ge hcase1
          have hUnext_ne : U_next.Nonempty := by
            by_contra hUe
            rw [Finset.not_nonempty_iff_eq_empty] at hUe
            rw [hUe, Finset.card_empty, Nat.cast_zero] at hUnext_gt
            have : 0 < γ * (Ht.card : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hHt_ne.card_pos)
            linarith
          have hUnext_lb : ((δ (m - 1) / 3) ^ (t + 1)) * γ ^ (t + 1) * (B.card : ℝ) < (U_next.card : ℝ) := by
            have h1 : γ * ((δ t / 3) * (U.card : ℝ)) < (U_next.card : ℝ) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hHt_lb (by linarith)) hUnext_gt
            have h2 : γ * ((δ (m - 1) / 3) * (((δ (m - 1) / 3) ^ t) * γ ^ t * (B.card : ℝ))) < (U_next.card : ℝ) := by
              calc _ ≤ γ * ((δ t / 3) * (U.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hU_lb (by positivity) (by positivity)) (by linarith)
                _ < (U_next.card : ℝ) := h1
            have hrew : ((δ (m - 1) / 3) ^ (t + 1)) * γ ^ (t + 1) * (B.card : ℝ) =
                γ * ((δ (m - 1) / 3) * (((δ (m - 1) / 3) ^ t) * γ ^ t * (B.card : ℝ))) := by
              rw [pow_succ', pow_succ']; ring
            linarith
          -- Edge density on `(S, U_next)`
          have hE_next : δ (t + 1) * (S.card : ℝ) * (U_next.card : ℝ) ≤
              ∑ s ∈ S, ((U_next.filter (fun d => s + d ∈ S)).card : ℝ) := by
            have hswap : ∑ s ∈ S, ((U_next.filter (fun d => s + d ∈ S)).card : ℝ) =
                ∑ d ∈ U_next, ((S.filter (fun s => s + d ∈ S)).card : ℝ) := by
              simp_rw [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
            rw [hswap]
            have hdeg : ∀ d ∈ U_next, δ (t + 1) * (S.card : ℝ) ≤ ((S.filter (fun s => s + d ∈ S)).card : ℝ) := by
              intro d hd
              rw [Finset.mem_image] at hd
              rcases hd with ⟨⟨u₁, u₂⟩, hgood, rfl⟩
              have hg : (δ t ^ 2 / 32) * (V.card : ℝ) ≤ ((V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card : ℝ) :=
                (Finset.mem_filter.mp hgood).2
              have hcard_map : (V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card ≤
                  (S.filter (fun s => s + (u₁ - u₂) ∈ S)).card := by
                refine Finset.card_le_card_of_injOn (fun v => v + u₂) ?_ ?_
                · intro v hv
                  rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
                  refine ⟨hv.2.2, ?_⟩
                  have hEq : v + u₂ + (u₁ - u₂) = v + u₁ := by abel
                  rw [hEq]; exact hv.2.1
                · intro v₁ _ v₂ _ hEq; exact add_left_injective u₂ hEq
              have hV_over_S : (S.card : ℝ) / (2 * K) ≤ (V.card : ℝ) := by
                rcases hV_case with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
                · exact div_le_self (Nat.cast_nonneg _) (by linarith)
              calc δ (t + 1) * (S.card : ℝ)
                  ≤ ((δ t) ^ 2 / (64 * K)) * (S.card : ℝ) :=
                    mul_le_mul_of_nonneg_right (hδ_step t) (Nat.cast_nonneg _)
                _ = (δ t ^ 2 / 32) * ((S.card : ℝ) / (2 * K)) := by ring
                _ ≤ (δ t ^ 2 / 32) * (V.card : ℝ) := mul_le_mul_of_nonneg_left hV_over_S (by positivity)
                _ ≤ ((V.filter (fun v => v + u₁ ∈ S ∧ v + u₂ ∈ S)).card : ℝ) := hg
                _ ≤ ((S.filter (fun s => s + (u₁ - u₂) ∈ S)).card : ℝ) := Nat.cast_le.mpr hcard_map
            calc δ (t + 1) * (S.card : ℝ) * (U_next.card : ℝ)
                = ∑ _d ∈ U_next, (δ (t + 1) * (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ ∑ d ∈ U_next, ((S.filter (fun s => s + d ∈ S)).card : ℝ) := Finset.sum_le_sum hdeg
          exact ⟨S, U_next, Or.inr ⟨Nat.succ_pos t, rfl⟩, hS_ne, hUnext_ne, Or.inr ⟨Nat.succ_pos t, hUnext_lb⟩, hE_next⟩
  -- At `t = m`, Case 2 contradicts `|U_m| ≤ |G|`!
  have hstop : StopTarget := by
    rcases hiter m le_rfl with hs | ⟨V, U, _, _, _, hUm_disj, _⟩
    · exact hs
    · exfalso
      rcases hUm_disj with ⟨hm0, _⟩ | ⟨_, hUm_lt⟩
      · omega
      · have hδ_m : δ (m - 1) = ((128 * K) ^ (2 ^ m - 1))⁻¹ := by
          dsimp only [δ]; rw [Nat.sub_add_cancel hm]
        have hcancel : ((δ (m - 1) / 3) ^ m) * ((3 * (128 * K) ^ (2 ^ m - 1)) ^ m) = 1 := by
          rw [← mul_pow, hδ_m]
          have hne : (128 * K) ^ (2 ^ m - 1) ≠ 0 := by positivity
          have h1 : (((128 * K) ^ (2 ^ m - 1))⁻¹ / 3) * (3 * (128 * K) ^ (2 ^ m - 1)) = 1 := by
            field_simp [hne]
          rw [h1, one_pow]
        have hN_lt : (Fintype.card G : ℝ) < (U.card : ℝ) := by
          calc (Fintype.card G : ℝ)
              = 1 * γ ^ m := by rw [hγ_pow, one_mul]
            _ = (((δ (m - 1) / 3) ^ m) * ((3 * (128 * K) ^ (2 ^ m - 1)) ^ m)) * γ ^ m := by rw [hcancel]
            _ = ((δ (m - 1) / 3) ^ m) * γ ^ m * ((3 * (128 * K) ^ (2 ^ m - 1)) ^ m) := by ring
            _ ≤ ((δ (m - 1) / 3) ^ m) * γ ^ m * (B.card : ℝ) :=
                mul_le_mul_of_nonneg_left hB_large (by positivity)
            _ < (U.card : ℝ) := hUm_lt
        have hU_le : (U.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Finset.card_le_univ U
        linarith
  -- Extract `V'_t`, apply Ruzsa covering + Petridis–Ruzsa, then pull back to `A' ⊆ A`
  obtain ⟨t, V, H, ht_lt, hV_case, hH_ne, hH_lb_B, hHH_le, hH_deg⟩ := hstop
  have hδt_ge : δ (m - 1) ≤ δ t := hδ_anti (by omega)
  have hV_ne : V.Nonempty := by
    rcases hV_case with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hA
    · exact hS_ne
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH_ne.card_pos
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_ne.card_pos
  set V' : Finset G := V.filter (fun v => (δ t / 4) * (H.card : ℝ) ≤ ((H.filter (fun h => v + h ∈ S)).card : ℝ))
  have hV'_lb : (δ t / 4) * (V.card : ℝ) ≤ (V'.card : ℝ) := by
    have hsum_edges : (δ t / 2) * (V.card : ℝ) * (H.card : ℝ) ≤
        ∑ v ∈ V, ((H.filter (fun h => v + h ∈ S)).card : ℝ) := by
      have hswap : ∑ v ∈ V, ((H.filter (fun h => v + h ∈ S)).card : ℝ) =
          ∑ h ∈ H, ((V.filter (fun v => v + h ∈ S)).card : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum]; rw [Finset.sum_comm]
      rw [hswap]
      calc (δ t / 2) * (V.card : ℝ) * (H.card : ℝ)
          = ∑ _h ∈ H, ((δ t / 2) * (V.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ h ∈ H, ((V.filter (fun v => v + h ∈ S)).card : ℝ) := Finset.sum_le_sum hH_deg
    have hsplit := (Finset.sum_filter_add_sum_filter_not V
      (fun v => (δ t / 4) * (H.card : ℝ) ≤ ((H.filter (fun h => v + h ∈ S)).card : ℝ))
      (fun v => ((H.filter (fun h => v + h ∈ S)).card : ℝ))).symm
    have hlo : ∑ v ∈ V.filter (fun v => ¬ ((δ t / 4) * (H.card : ℝ) ≤ ((H.filter (fun h => v + h ∈ S)).card : ℝ))),
        ((H.filter (fun h => v + h ∈ S)).card : ℝ) ≤ (δ t / 4) * (V.card : ℝ) * (H.card : ℝ) := by
      calc _ ≤ ∑ _v ∈ V.filter _, ((δ t / 4) * (H.card : ℝ)) :=
              Finset.sum_le_sum fun v hv => le_of_not_ge (Finset.mem_filter.mp hv).2
        _ = ((V.filter _).card : ℝ) * ((δ t / 4) * (H.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (V.card : ℝ) * ((δ t / 4) * (H.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ = (δ t / 4) * (V.card : ℝ) * (H.card : ℝ) := by ring
    have hhi : ∑ v ∈ V', ((H.filter (fun h => v + h ∈ S)).card : ℝ) ≤ (V'.card : ℝ) * (H.card : ℝ) := by
      calc _ ≤ ∑ _v ∈ V', (H.card : ℝ) := Finset.sum_le_sum fun v _ => Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ = (V'.card : ℝ) * (H.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : ((δ t / 4) * (V.card : ℝ)) * (H.card : ℝ) ≤ (V'.card : ℝ) * (H.card : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hH_pos
  -- Ruzsa covering: maximal `X ⊆ V'` with pairwise disjoint translates `{x} + H`
  let disjPred : Finset G → Prop := fun X =>
    ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Disjoint ({x₁} + H) ({x₂} + H)
  let validX : Finset (Finset G) := V'.powerset.filter disjPred
  have hvalid_ne : validX.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [disjPred]⟩⟩
  obtain ⟨X, hX_mem, hX_max⟩ := Finset.exists_max_image validX Finset.card hvalid_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hX_mem
  obtain ⟨hXV', hX_disj⟩ := hX_mem
  have hV'_cover : V' ⊆ X + (H - H) := by
    intro v hv
    have hex_hit : ∃ x ∈ X, ¬ Disjoint ({v} + H) ({x} + H) := by
      by_cases hvX : v ∈ X
      · refine ⟨v, hvX, ?_⟩
        rw [Finset.not_disjoint_iff]
        obtain ⟨h₀, hh₀⟩ := hH_ne
        exact ⟨v + h₀, Finset.mem_add.mpr ⟨v, Finset.mem_singleton_self v, h₀, hh₀, rfl⟩,
          Finset.mem_add.mpr ⟨v, Finset.mem_singleton_self v, h₀, hh₀, rfl⟩⟩
      · by_contra hno
        push Not at hno
        have hins_sub : insert v X ⊆ V' := Finset.insert_subset_iff.mpr ⟨hv, hXV'⟩
        have hins_disj : disjPred (insert v X) := by
          intro x₁ hx₁ x₂ hx₂ hne
          rw [Finset.mem_insert] at hx₁ hx₂
          rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
          · exact absurd rfl hne
          · exact hno x₂ hx₂
          · exact (hno x₁ hx₁).symm
          · exact hX_disj x₁ hx₁ x₂ hx₂ hne
        have hins_mem : insert v X ∈ validX :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_disj⟩
        have hle := hX_max (insert v X) hins_mem
        rw [Finset.card_insert_of_notMem hvX] at hle
        omega
    obtain ⟨x, hxX, hndisj⟩ := hex_hit
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨w, hw1, hw2⟩ := hndisj
    rcases Finset.mem_add.mp hw1 with ⟨v', hv', h₁, hh₁, hEq1⟩
    rcases Finset.mem_add.mp hw2 with ⟨x', hx', h₂, hh₂, hEq2⟩
    rw [Finset.mem_singleton] at hv' hx'
    rw [hv'] at hEq1; rw [hx'] at hEq2
    refine Finset.mem_add.mpr ⟨x, hxX, h₂ - h₁, Finset.sub_mem_sub hh₂ hh₁, ?_⟩
    calc x + (h₂ - h₁) = (x + h₂) - h₁ := by abel
      _ = (v + h₁) - h₁ := by rw [hEq2, ← hEq1]
      _ = v := by abel
  have hX_ub : (X.card : ℝ) * ((δ t / 4) * (H.card : ℝ)) ≤ (S.card : ℝ) := by
    have hdisj_inter : (X : Set G).PairwiseDisjoint (fun x => ({x} + H) ∩ S) := by
      intro x₁ hx₁ x₂ hx₂ hne
      exact Finset.disjoint_iff_inter_eq_empty.mpr (by
        have hd := hX_disj x₁ hx₁ x₂ hx₂ hne
        rw [Finset.disjoint_iff_inter_eq_empty] at hd
        ext w; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        have : w ∈ ({x₁} + H) ∩ ({x₂} + H) := Finset.mem_inter.mpr ⟨h1, h2⟩
        rw [hd] at this; exact Finset.notMem_empty w this)
    have hbi_sub : X.biUnion (fun x => ({x} + H) ∩ S) ⊆ S := by
      intro w hw; rw [Finset.mem_biUnion] at hw; rcases hw with ⟨_, _, hwS⟩; exact (Finset.mem_inter.mp hwS).2
    have hcard_bi : (∑ x ∈ X, (({x} + H) ∩ S).card) ≤ S.card := by
      rw [← Finset.card_biUnion hdisj_inter]; exact Finset.card_le_card hbi_sub
    have hcard_each : ∀ x ∈ X, (δ t / 4) * (H.card : ℝ) ≤ ((({x} + H) ∩ S).card : ℝ) := by
      intro x hx
      have hxV' := (Finset.mem_filter.mp (hXV' hx)).2
      have hcard_eq : (H.filter (fun h => x + h ∈ S)).card = (({x} + H) ∩ S).card := by
        have himg : (H.filter (fun h => x + h ∈ S)).image (fun h => x + h) = ({x} + H) ∩ S := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter, Finset.mem_add, Finset.mem_singleton]
          constructor
          · rintro ⟨h, ⟨hh, hxh⟩, rfl⟩; exact ⟨⟨x, rfl, h, hh, rfl⟩, hxh⟩
          · rintro ⟨⟨_, rfl, h, hh, rfl⟩, hwS⟩; exact ⟨h, ⟨hh, hwS⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (add_right_injective x)]
      rwa [← hcard_eq]
    calc (X.card : ℝ) * ((δ t / 4) * (H.card : ℝ))
        = ∑ _x ∈ X, ((δ t / 4) * (H.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, ((({x} + H) ∩ S).card : ℝ) := Finset.sum_le_sum hcard_each
      _ ≤ (S.card : ℝ) := by exact_mod_cast hcard_bi
  -- Bound `|V' + sumsetPow k_sum H|` via `lemma_petridis_ruzsa`
  have hV'_sum_ub : ((V' + sumsetPow k_sum H).card : ℝ) ≤
      (4 / δ t) * (12 * γ ^ 2) ^ (k_sum + 2) * (S.card : ℝ) := by
    have hsub : V' + sumsetPow k_sum H ⊆ X + (sumsetPow (k_sum + 1) H - H) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨v, hv, w, hw, rfl⟩
      rcases Finset.mem_add.mp (hV'_cover hv) with ⟨x, hx, d, hd, rfl⟩
      rcases Finset.mem_sub.mp hd with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      refine Finset.mem_add.mpr ⟨x, hx, (w + h₁) - h₂, ?_, by abel⟩
      exact Finset.sub_mem_sub (by rw [sumsetPow_succ]; exact Finset.add_mem_add hw hh₁) hh₂
    have hcard1 : ((V' + sumsetPow k_sum H).card : ℝ) ≤
        (X.card : ℝ) * ((sumsetPow (k_sum + 1) H - H).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_add_le)
    have hpet := lemma_petridis_ruzsa H hH_ne hHH_le k_sum
    have hX_le : (X.card : ℝ) * (H.card : ℝ) ≤ (4 / δ t) * (S.card : ℝ) := by
      have h1 : (δ t / 4) * ((X.card : ℝ) * (H.card : ℝ)) ≤ (S.card : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 / δ t by positivity)
      have hcancel : (4 / δ t) * (δ t / 4) = 1 := by field_simp [(hδ_pos t).ne']
      rwa [← mul_assoc, hcancel, one_mul] at h2
    calc ((V' + sumsetPow k_sum H).card : ℝ)
        ≤ (X.card : ℝ) * ((sumsetPow (k_sum + 1) H - H).card : ℝ) := hcard1
      _ ≤ (X.card : ℝ) * ((12 * γ ^ 2) ^ (k_sum + 2) * (H.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpet (Nat.cast_nonneg _)
      _ = (12 * γ ^ 2) ^ (k_sum + 2) * ((X.card : ℝ) * (H.card : ℝ)) := by ring
      _ ≤ (12 * γ ^ 2) ^ (k_sum + 2) * ((4 / δ t) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_le (by positivity)
      _ = (4 / δ t) * (12 * γ ^ 2) ^ (k_sum + 2) * (S.card : ℝ) := by ring
  -- Extract `A' ⊆ A` in both cases `t = 0` (`V = A`) and `t ≥ 1` (`V = S`)
  have hA'_exists : ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
      (δ t / (16 * K ^ 2)) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' + sumsetPow k_sum H).card : ℝ) ≤ ((V' + sumsetPow k_sum H).card : ℝ) := by
    rcases hV_case with ⟨_, hVA⟩ | ⟨_, hVS⟩
    · subst hVA
      refine ⟨V', Finset.filter_subset _ _, ?_, ?_, le_rfl⟩
      · by_contra hVe
        rw [Finset.not_nonempty_iff_eq_empty] at hVe
        rw [hVe, Finset.card_empty, Nat.cast_zero] at hV'_lb
        have : 0 < (δ t / 4) * (V.card : ℝ) := by positivity
        linarith
      · have h1 : δ t / (16 * K ^ 2) ≤ δ t / 4 := by
          refine div_le_div_of_nonneg_left (hδ_pos t).le (by norm_num) ?_
          nlinarith
        exact le_trans (mul_le_mul_of_nonneg_right h1 hA_pos.le) hV'_lb
    · -- `V = S`: average over `b ∈ B` to find `b_*`
      subst hVS
      have hV'_lb_A : (δ t / (8 * K)) * (A.card : ℝ) ≤ (V'.card : ℝ) := by
        calc (δ t / (8 * K)) * (A.card : ℝ)
            = (δ t / 4) * ((A.card : ℝ) / (2 * K)) := by ring
          _ ≤ (δ t / 4) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_lb (by positivity)
          _ ≤ (V'.card : ℝ) := hV'_lb
      have hsum_b : (V'.card : ℝ) * ((B.card : ℝ) / (2 * K)) ≤
          ∑ b ∈ B, ((A.filter (fun a => a + b ∈ V')).card : ℝ) := by
        have hswap : ∑ b ∈ B, ((A.filter (fun a => a + b ∈ V')).card : ℝ) =
            ∑ s ∈ V', (repCount A B s : ℝ) := by
          have h1 : ∀ s ∈ V', (repCount A B s : ℝ) = ∑ b ∈ B, if s - b ∈ A then (1 : ℝ) else 0 := by
            intro s _
            unfold repCount
            have hcard_eq : (A.filter (fun a => s - a ∈ B)).card = (B.filter (fun b => s - b ∈ A)).card := by
              have himg : (A.filter (fun a => s - a ∈ B)).image (fun a => s - a) = B.filter (fun b => s - b ∈ A) := by
                ext b
                simp only [Finset.mem_image, Finset.mem_filter]
                constructor
                · rintro ⟨a, ⟨ha, hsa⟩, rfl⟩; exact ⟨hsa, by simpa [sub_sub_cancel] using ha⟩
                · rintro ⟨hb, hsb⟩; exact ⟨s - b, ⟨hsb, by simpa [sub_sub_cancel] using hb⟩, sub_sub_cancel s b⟩
              rw [← himg, Finset.card_image_of_injective _ (sub_right_injective)]
            rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcard_eq : (A.filter (fun a => a + b ∈ V')).card = (V'.filter (fun s => s - b ∈ A)).card := by
            have himg : (A.filter (fun a => a + b ∈ V')).image (fun a => a + b) = V'.filter (fun s => s - b ∈ A) := by
              ext s
              simp only [Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨a, ⟨ha, hab⟩, rfl⟩; exact ⟨hab, by simpa [add_sub_cancel_right] using ha⟩
              · rintro ⟨hs, hsb⟩; exact ⟨s - b, ⟨hsb, by rwa [sub_add_cancel]⟩, sub_add_cancel s b⟩
            rw [← himg, Finset.card_image_of_injective _ (add_left_injective b)]
          rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
        rw [hswap]
        calc (V'.card : ℝ) * ((B.card : ℝ) / (2 * K))
            = ∑ _s ∈ V', ((B.card : ℝ) / (2 * K)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ V', (repCount A B s : ℝ) := Finset.sum_le_sum fun s hs =>
              (Finset.mem_filter.mp (Finset.filter_subset _ _ hs)).2
      have hex_b : ∃ b ∈ B, (V'.card : ℝ) / (2 * K) ≤ ((A.filter (fun a => a + b ∈ V')).card : ℝ) := by
        by_contra hall
        push Not at hall
        have hlt := Finset.sum_lt_sum_of_nonempty hB hall
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        have hrew : (B.card : ℝ) * ((V'.card : ℝ) / (2 * K)) = (V'.card : ℝ) * ((B.card : ℝ) / (2 * K)) := by ring
        linarith
      obtain ⟨b₀, _, hb₀⟩ := hex_b
      set A' := A.filter (fun a => a + b₀ ∈ V')
      have hA'_lb : (δ t / (16 * K ^ 2)) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
        calc (δ t / (16 * K ^ 2)) * (A.card : ℝ)
            = ((δ t / (8 * K)) * (A.card : ℝ)) / (2 * K) := by ring
          _ ≤ (V'.card : ℝ) / (2 * K) := div_le_div_of_nonneg_right hV'_lb_A (by linarith)
          _ ≤ (A'.card : ℝ) := hb₀
      have hA'_ne : A'.Nonempty := by
        by_contra hAe
        rw [Finset.not_nonempty_iff_eq_empty] at hAe
        rw [hAe, Finset.card_empty, Nat.cast_zero] at hA'_lb
        have : 0 < (δ t / (16 * K ^ 2)) * (A.card : ℝ) := by positivity
        linarith
      have hA'_shift : (A' + sumsetPow k_sum H) + {b₀} ⊆ V' + sumsetPow k_sum H := by
        intro z hz
        rcases Finset.mem_add.mp hz with ⟨w, hw, b', hb', rfl⟩
        rw [Finset.mem_singleton] at hb'; rw [hb']
        rcases Finset.mem_add.mp hw with ⟨a, ha, u, hu, rfl⟩
        have haV' : a + b₀ ∈ V' := (Finset.mem_filter.mp ha).2
        refine Finset.mem_add.mpr ⟨a + b₀, haV', u, hu, by abel⟩
      have hA'_sum : ((A' + sumsetPow k_sum H).card : ℝ) ≤ ((V' + sumsetPow k_sum H).card : ℝ) := by
        have h1 := Finset.card_le_card hA'_shift
        rw [finset_add_singleton_card] at h1
        exact_mod_cast h1
      exact ⟨A', Finset.filter_subset _ _, hA'_ne, hA'_lb, hA'_sum⟩
  obtain ⟨A', hA'A, hA'_ne, hA'_lb, hA'_sum⟩ := hA'_exists
  have hδ_m_eq : δ (m - 1) = ((128 * K) ^ (2 ^ m - 1))⁻¹ := by
    dsimp only [δ]; rw [Nat.sub_add_cancel hm]
  refine ⟨A', H, hA'A, hA'_ne, hH_ne, ?_, ?_, ?_⟩
  · rw [← hδ_m_eq]
    calc (δ (m - 1) / (16 * K ^ 2)) * (A.card : ℝ)
        ≤ (δ t / (16 * K ^ 2)) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδt_ge (by positivity)) hA_pos.le
      _ ≤ (A'.card : ℝ) := hA'_lb
  · rwa [← hδ_m_eq]
  · rw [← hδ_m_eq]
    have hS_le_A' : (S.card : ℝ) ≤ (32 * K ^ 3 / δ t) * (A'.card : ℝ) := by
      have h1 : (A.card : ℝ) ≤ (16 * K ^ 2 / δ t) * (A'.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hA'_lb (show (0 : ℝ) ≤ 16 * K ^ 2 / δ t by positivity)
        have hcancel : (16 * K ^ 2 / δ t) * (δ t / (16 * K ^ 2)) = 1 := by
          field_simp [(hδ_pos t).ne', hK_pos.ne']
        rwa [← mul_assoc, hcancel, one_mul] at hmul
      calc (S.card : ℝ) ≤ 2 * K * (A.card : ℝ) := hS_ub
        _ ≤ 2 * K * ((16 * K ^ 2 / δ t) * (A'.card : ℝ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (32 * K ^ 3 / δ t) * (A'.card : ℝ) := by ring
    have hpow_rew : (12 * γ ^ 2) ^ (k_sum + 2) = (12 : ℝ) ^ (k_sum + 2) * γ ^ (2 * k_sum + 4) := by
      rw [mul_pow, ← pow_mul, show 2 * (k_sum + 2) = 2 * k_sum + 4 by ring]
    have hδsq_le : 128 * K ^ 3 / (δ t) ^ 2 ≤ 128 * K ^ 3 / (δ (m - 1)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (hδ_pos (m - 1)))
        (pow_le_pow_left₀ (hδ_pos (m - 1)).le hδt_ge 2)
    calc ((A' + sumsetPow k_sum H).card : ℝ)
        ≤ ((V' + sumsetPow k_sum H).card : ℝ) := hA'_sum
      _ ≤ (4 / δ t) * (12 * γ ^ 2) ^ (k_sum + 2) * (S.card : ℝ) := hV'_sum_ub
      _ ≤ (4 / δ t) * (12 * γ ^ 2) ^ (k_sum + 2) * ((32 * K ^ 3 / δ t) * (A'.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_le_A' (by positivity)
      _ = (128 * K ^ 3 / (δ t) ^ 2) * ((12 : ℝ) ^ (k_sum + 2) * γ ^ (2 * k_sum + 4)) * (A'.card : ℝ) := by
          rw [hpow_rew]; ring
      _ ≤ (128 * K ^ 3 / (δ (m - 1)) ^ 2) * ((12 : ℝ) ^ (k_sum + 2) * γ ^ (2 * k_sum + 4)) * (A'.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδsq_le (by positivity)) (Nat.cast_nonneg _)
      _ = (128 * K ^ 3 / (δ (m - 1)) ^ 2) * (12 : ℝ) ^ (k_sum + 2) * γ ^ (2 * k_sum + 4) * (A'.card : ℝ) := by ring

/-! ## Section 2: Uniform Scale-`j` Young Ceiling, Fekete Submultiplicativity, & Bottom-Up Regularization -/

/-- Helper arithmetic lemma for block-level inequalities `s * d + j ≤ R * d`. -/
private lemma add_mul_le_mul_of_lt {s d j R : ℕ} (hs : s < R) (hj : j ≤ d) :
    s * d + j ≤ R * d := by
  calc s * d + j ≤ s * d + d := Nat.add_le_add_left hj (s * d)
    _ = (s + 1) * d := by ring
    _ ≤ R * d := Nat.mul_le_mul_right d hs

/-- Product of `rpow`s over a `Finset` of nonnegative reals. -/
private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Countable Minkowski inequality on a finite target `α` for nonnegative summable functions. -/
lemma lp_tsum_le_tsum_lp {ι α : Type*} [Fintype α] (f : ι → α → ℝ)
    (hf0 : ∀ i x, 0 ≤ f i x) {k : ℝ} (hk : 1 ≤ k)
    (hsum_x : ∀ x : α, Summable (fun i => f i x))
    (hsum_lp : Summable (fun i => (∑ x : α, (f i x) ^ k) ^ (1 / k))) :
    (∑ x : α, (∑' i : ι, f i x) ^ k) ^ (1 / k) ≤
      ∑' i : ι, (∑ x : α, (f i x) ^ k) ^ (1 / k) := by
  classical
  have hk0 : 0 < k := by linarith
  have ht_x : ∀ x : α, Filter.Tendsto (fun s : Finset ι => (∑ i ∈ s, f i x) ^ k)
      Filter.atTop (nhds ((∑' i : ι, f i x) ^ k)) := fun x =>
    (Real.continuous_rpow_const hk0.le).continuousAt.tendsto.comp (hsum_x x).hasSum
  have ht_sum : Filter.Tendsto (fun s : Finset ι => ∑ x : α, (∑ i ∈ s, f i x) ^ k)
      Filter.atTop (nhds (∑ x : α, (∑' i : ι, f i x) ^ k)) := by
    have hgen : ∀ (u : Finset α), Filter.Tendsto (fun s : Finset ι => ∑ x ∈ u, (∑ i ∈ s, f i x) ^ k)
        Filter.atTop (nhds (∑ x ∈ u, (∑' i : ι, f i x) ^ k)) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ht_x a).add ih
    exact hgen Finset.univ
  have ht_lhs : Filter.Tendsto (fun s : Finset ι => (∑ x : α, (∑ i ∈ s, f i x) ^ k) ^ (1 / k))
      Filter.atTop (nhds ((∑ x : α, (∑' i : ι, f i x) ^ k) ^ (1 / k))) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / k)).continuousAt.tendsto.comp ht_sum
  have ht_rhs : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, (∑ x : α, (f i x) ^ k) ^ (1 / k))
      Filter.atTop (nhds (∑' i : ι, (∑ x : α, (f i x) ^ k) ^ (1 / k))) :=
    hsum_lp.hasSum
  exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Filter.Eventually.of_forall fun s =>
    lp_sum_le_sum_lp s Finset.univ f (fun i _ x _ => hf0 i x) hk)

/-- Exact conditional fiber decomposition of `lkSum` across `j` and `d` base-`p` digits. -/
lemma lkSum_projDist_eq_sum_blockCondDist {p M j d : ℕ} [NeZero p]
    (hjd : j + d ≤ M) {k : ℝ} (hk : 1 < k) (σ : ProbDist (ZMod (p ^ M))) :
    lkSum k (projDist p hjd σ) =
      ∑ z : ZMod (p ^ j), (projDist p (le_trans (Nat.le_add_right j d) hjd) σ z) ^ k *
        lkSum k (blockCondDist hjd σ z) := by
  have hk0 : 0 < k := by linarith
  have hreidx : lkSum k (projDist p hjd σ) =
      ∑ q : ZMod (p ^ j) × ZMod (p ^ d),
        (projDist p hjd σ ((projBlockEquiv p j d).symm q)) ^ k := by
    unfold lkSum
    exact (Fintype.sum_equiv (projBlockEquiv p j d).symm _ _ fun _ => rfl).symm
  rw [hreidx, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [lkSum, Finset.mul_sum]
  by_cases hz : projDist p (le_trans (Nat.le_add_right j d) hjd) σ z = 0
  · have hzero : ∀ w : ZMod (p ^ d), projDist p hjd σ ((projBlockEquiv p j d).symm (z, w)) = 0 := by
      intro w
      have hle : projDist p hjd σ ((projBlockEquiv p j d).symm (z, w)) ≤
          projDist p (le_trans (Nat.le_add_right j d) hjd) σ z := by
        have hcomp : projDist p (Nat.le_add_right j d) (projDist p hjd σ) =
            projDist p (le_trans (Nat.le_add_right j d) hjd) σ := projDist_comp p _ _ σ
        rw [← hcomp, projDist, mapDist_apply]
        have hproj_z : projHom p (Nat.le_add_right j d) ((projBlockEquiv p j d).symm (z, w)) = z := by
          have := (projBlockEquiv p j d).apply_symm_apply (z, w)
          exact congrArg Prod.fst this
        calc projDist p hjd σ ((projBlockEquiv p j d).symm (z, w))
            = (if projHom p (Nat.le_add_right j d) ((projBlockEquiv p j d).symm (z, w)) = z then
                projDist p hjd σ ((projBlockEquiv p j d).symm (z, w)) else 0) := by simp [hproj_z]
          _ ≤ ∑ x : ZMod (p ^ (j + d)),
                if projHom p (Nat.le_add_right j d) x = z then projDist p hjd σ x else 0 :=
              Finset.single_le_sum
                (f := fun x : ZMod (p ^ (j + d)) => if projHom p (Nat.le_add_right j d) x = z then projDist p hjd σ x else 0)
                (fun x _ => by by_cases h : projHom p (Nat.le_add_right j d) x = z <;> simp [h, (projDist p hjd σ).nonneg x])
                (Finset.mem_univ _)
      linarith [(projDist p hjd σ).nonneg ((projBlockEquiv p j d).symm (z, w))]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hzero w, hz, Real.zero_rpow hk0.ne', zero_mul]
  · have hz_pos : 0 < projDist p (le_trans (Nat.le_add_right j d) hjd) σ z :=
      lt_of_le_of_ne ((projDist p _ σ).nonneg z) (Ne.symm hz)
    refine Finset.sum_congr rfl fun w _ => ?_
    have hprod_eq : projDist p hjd σ ((projBlockEquiv p j d).symm (z, w)) =
        projDist p (le_trans (Nat.le_add_right j d) hjd) σ z * blockCondDist hjd σ z w := by
      unfold blockCondDist
      rw [mapDist_apply, Finset.mul_sum]
      have hterm : ∀ x : ZMod (p ^ M),
          projDist p (le_trans (Nat.le_add_right j d) hjd) σ z *
            (if digitBlock p M j d x = w then condDist (projHom p (le_trans (Nat.le_add_right j d) hjd)) σ z x else 0) =
          if projHom p hjd x = (projBlockEquiv p j d).symm (z, w) then σ x else 0 := by
        intro x
        rw [condDist_apply_of_pos _ _ hz_pos x]
        have hiff : (digitBlock p M j d x = w ∧ projHom p (le_trans (Nat.le_add_right j d) hjd) x = z) ↔
            projHom p hjd x = (projBlockEquiv p j d).symm (z, w) := by
          rw [Equiv.eq_symm_apply]
          have hpair : projBlockEquiv p j d (projHom p hjd x) =
              (projHom p (le_trans (Nat.le_add_right j d) hjd) x, digitBlock p M j d x) := by
            ext
            · change projHom p (Nat.le_add_right j d) (projHom p hjd x) = _
              exact projHom_comp p _ _ x
            · change digitBlock p (j + d) j d (projHom p hjd x) = _
              exact digitBlock_projHom hjd x
          rw [hpair, Prod.mk.injEq, and_comm]
        by_cases h1 : digitBlock p M j d x = w
        · by_cases h2 : projHom p (le_trans (Nat.le_add_right j d) hjd) x = z
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
            exact mul_div_cancel₀ _ hz
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (mt hiff.mpr fun h => h2 h.2), mul_zero]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr fun h => h1 h.1), mul_zero]
      simp_rw [hterm]
      rfl
    rw [hprod_eq, Real.mul_rpow ((projDist p _ σ).nonneg z) ((blockCondDist hjd σ z).nonneg w)]

/-- Exact `addShift` factorization of `projFiberDistMod` at any block split `a + b` with arbitrary
unit scaling `lam : (ZMod (p ^ M))ˣ`. -/
lemma projFiberDistMod_unit_split {q u p r L a b M : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Odd p) (hL : 1 ≤ L)
    (hM_ge : a * (r * L) ≤ M)
    (S₁ : Fin a → ℕ) (S₂ : Fin b → ℕ)
    (hS₁ : ∀ j : Fin a, L ≤ S₁ j) (hS₂ : ∀ j : Fin b, L ≤ S₂ j)
    (lam : (ZMod (p ^ M))ˣ) :
    let w := r * L
    let m_a := a * w
    let M_rem := M - m_a
    let T_a := ∑ j : Fin a, S₁ j
    let lam_rem : ZMod (p ^ M_rem) := projHom p (Nat.sub_le M m_a) (lam : ZMod (p ^ M))
    let ν_pre := mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x)
      (projFiberDistMod q p L a M hL S₁)
    let σ_suf := mapDist (fun y : ZMod (p ^ M_rem) =>
      lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) * y)
      (projFiberDistMod q p L b M_rem hL S₂)
    let addShift : ZMod (p ^ M) × ZMod (p ^ M_rem) → ZMod (p ^ M) :=
      fun qp => qp.1 + (p : ZMod (p ^ M)) ^ m_a * (qp.2.val : ZMod (p ^ M))
    mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x)
      (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) =
      mapDist addShift (prodDist ν_pre σ_suf) := by
  dsimp only
  set w := r * L
  set m_a := a * w
  set M_rem := M - m_a
  set T_a := ∑ j : Fin a, S₁ j
  set lam_rem : ZMod (p ^ M_rem) := projHom p (Nat.sub_le M m_a) (lam : ZMod (p ^ M))
  have hadd_M : m_a + M_rem = M := Nat.add_sub_of_le hM_ge
  have hS12 : ∀ j : Fin (a + b), L ≤ Fin.append S₁ S₂ j := fun j =>
    Fin.addCases (fun i => by rw [Fin.append_left]; exact hS₁ i)
                 (fun i => by rw [Fin.append_right]; exact hS₂ i) j
  have : Nonempty (FixedSumTuple L a S₁) := fixedSumTuple_nonempty hL S₁ hS₁
  have : Nonempty (FixedSumTuple L b S₂) := fixedSumTuple_nonempty hL S₂ hS₂
  have : Nonempty (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) := fixedSumTuple_nonempty hL _ hS12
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
        (by ext i; simp [Fin.addCases_left]) (by ext i; simp [Fin.addCases_right])
      right_inv := fun U => by
        funext j; refine Fin.addCases (fun i => by simp [Fin.addCases_left])
          (fun i => by simp [Fin.addCases_right]) j }
  have hprod_dist : prodDist
      (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L a M hL S₁))
      (mapDist (fun y : ZMod (p ^ M_rem) => lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) * y)
        (projFiberDistMod q p L b M_rem hL S₂)) =
      mapDist (fun qp : FixedSumTuple L a S₁ × FixedSumTuple L b S₂ =>
        ((lam : ZMod (p ^ M)) * wordResidue q (p ^ M) (concatBlocks hL fun i => (qp.1 i).1),
         lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) *
           wordResidue q (p ^ M_rem) (concatBlocks hL fun i => (qp.2 i).1)))
        (prodDist unifDist unifDist) := by
    ext ⟨x, y⟩
    rw [mapDist_apply, Fintype.sum_prod_type]
    simp only [prodDist, projFiberDistMod, dite_eq_left hS₁, dite_eq_left hS₂, ← mapDist_comp, mapDist_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun U₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U₂ _ => by
      by_cases h1 : (lam : ZMod (p ^ M)) * wordResidue q (p ^ M) (concatBlocks hL fun i => (U₁ i).1) = x <;>
      by_cases h2 : lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) *
        wordResidue q (p ^ M_rem) (concatBlocks hL fun i => (U₂ i).1) = y <;>
      simp [h1, h2]
  rw [hprod_dist, ← mapDist_comp]
  have hunif_e : mapDist e (prodDist (unifDist (α := FixedSumTuple L a S₁))
      (unifDist (α := FixedSumTuple L b S₂))) = unifDist := by
    ext U; rw [mapDist_equiv_apply]
    change (Fintype.card (FixedSumTuple L a S₁) : ℝ)⁻¹ * (Fintype.card (FixedSumTuple L b S₂) : ℝ)⁻¹ =
      (Fintype.card (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) : ℝ)⁻¹
    rw [← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr e]
  unfold projFiberDistMod
  rw [dite_eq_left hS12, ← mapDist_comp, ← hunif_e, ← mapDist_comp]
  congr 1; ext ⟨U₁, U₂⟩
  simp only [Function.comp_apply]
  have hfun : (fun j : Fin (a + b) => (e (U₁, U₂) j).1) =
      Fin.append (fun i => (U₁ i).1) (fun i => (U₂ i).1) := by
    ext j
    refine Fin.addCases
      (fun i => by simp [e, Fin.addCases_left, Fin.append_left])
      (fun i => by simp [e, Fin.addCases_right, Fin.append_right]) j
  rw [hfun, wordResidue_concatBlocks_append hp.pow hL, mul_add]
  congr 1
  have hTa : (∑ i : Fin a, wordTotalSum (U₁ i).1) = T_a :=
    Finset.sum_congr rfl fun i _ => mem_fixedSumBlock.mp (U₁ i).2
  have hqpow : (q : ZMod (p ^ M)) ^ (a * L) =
      (p : ZMod (p ^ M)) ^ m_a * (u : ZMod (p ^ M)) ^ (a * L) := by
    have hexp : r * (a * L) = m_a := by dsimp only [m_a, w]; ring
    rw [hq, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, hexp]; ring
  rw [hTa, hqpow]
  set y : ZMod (p ^ M) := (lam : ZMod (p ^ M)) *
    ((u : ZMod (p ^ M)) ^ (a * L) * (invTwo (p ^ M)) ^ T_a) *
    wordResidue q (p ^ M) (concatBlocks hL fun i => (U₂ i).1)
  have hrew : (lam : ZMod (p ^ M)) *
      ((p : ZMod (p ^ M)) ^ m_a * (u : ZMod (p ^ M)) ^ (a * L) *
        (invTwo (p ^ M)) ^ T_a * wordResidue q (p ^ M) (concatBlocks hL fun i => (U₂ i).1)) =
      (p : ZMod (p ^ M)) ^ m_a * y := by dsimp only [y]; ring
  rw [hrew]
  have hproj_y : projHom p (Nat.sub_le M m_a) y =
      lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) *
        wordResidue q (p ^ M_rem) (concatBlocks hL fun i => (U₂ i).1) := by
    dsimp only [y, lam_rem, projHom]
    rw [map_mul, map_mul, map_mul, map_pow, map_natCast, map_pow,
        castHom_invTwo (Nat.pow_dvd_pow p (Nat.sub_le M m_a)) hp.pow hp.pow,
        castHom_wordResidue (Nat.pow_dvd_pow p (Nat.sub_le M m_a)) hp.pow hp.pow]
  rw [← hproj_y, projHom_val (Nat.sub_le M m_a) y]
  have hdiv_y : y.val = (y.val / p ^ M_rem) * p ^ M_rem + y.val % p ^ M_rem := (Nat.div_add_mod' y.val (p ^ M_rem)).symm
  have hy_eq : (y.val : ZMod (p ^ M)) = y := ZMod.natCast_zmod_val y
  have hkill : (p : ZMod (p ^ M)) ^ m_a * (p : ZMod (p ^ M)) ^ M_rem = 0 := by
    rw [← pow_add, hadd_M, ← Nat.cast_pow, ZMod.natCast_self]
  conv_lhs => rw [← hy_eq, hdiv_y]
  push_cast
  calc (p : ZMod (p ^ M)) ^ m_a *
        (((y.val / p ^ M_rem : ℕ) : ZMod (p ^ M)) * (p : ZMod (p ^ M)) ^ M_rem +
         ((y.val % p ^ M_rem : ℕ) : ZMod (p ^ M)))
      = ((y.val / p ^ M_rem : ℕ) : ZMod (p ^ M)) *
          ((p : ZMod (p ^ M)) ^ m_a * (p : ZMod (p ^ M)) ^ M_rem) +
        (p : ZMod (p ^ M)) ^ m_a * ((y.val % p ^ M_rem : ℕ) : ZMod (p ^ M)) := by ring
    _ = (p : ZMod (p ^ M)) ^ m_a * ((y.val % p ^ M_rem : ℕ) : ZMod (p ^ M)) := by rw [hkill, mul_zero, zero_add]

/-- Block conditional distribution of an `addShift` pushforward `mapDist (a + p^m_a * b) (ν × σ)` at
width `j ≤ M - m_a` equals `convDist (projDist p _ σ) (blockCondDist _ ν z)`. -/
lemma blockCondDist_addShift_eq_convDist {p M m_a j : ℕ} [NeZero p] (hp_pos : 0 < p)
    (hjm : m_a + j ≤ M)
    (ν : ProbDist (ZMod (p ^ M))) (σ : ProbDist (ZMod (p ^ (M - m_a))))
    {z : ZMod (p ^ m_a)}
    (hz : 0 < projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z) :
    let addShift : ZMod (p ^ M) × ZMod (p ^ (M - m_a)) → ZMod (p ^ M) :=
      fun qp => qp.1 + (p : ZMod (p ^ M)) ^ m_a * (qp.2.val : ZMod (p ^ M))
    blockCondDist hjm (mapDist addShift (prodDist ν σ)) z =
      convDist (projDist p (by omega : j ≤ M - m_a) σ) (blockCondDist hjm ν z) := by
  dsimp only
  let M_rem := M - m_a
  let addShift : ZMod (p ^ M) × ZMod (p ^ M_rem) → ZMod (p ^ M) :=
    fun qp => qp.1 + (p : ZMod (p ^ M)) ^ m_a * (qp.2.val : ZMod (p ^ M))
  have hproj_add : ∀ (a : ZMod (p ^ M)) (b : ZMod (p ^ M_rem)),
      projHom p (le_trans (Nat.le_add_right m_a j) hjm) (addShift (a, b)) =
        projHom p (le_trans (Nat.le_add_right m_a j) hjm) a := by
    intro a b; dsimp only [addShift]; rw [map_add, map_mul, map_pow, map_natCast]
    have h0 : (p : ZMod (p ^ m_a)) ^ m_a = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_mul, add_zero]
  have hdb_add : ∀ (a : ZMod (p ^ M)) (b : ZMod (p ^ M_rem)),
      digitBlock p M m_a j (addShift (a, b)) =
        digitBlock p M m_a j a + projHom p (by omega : j ≤ M_rem) b := by
    intro a b
    have h1 := digitBlock_add (p := p) (M := M) (j := m_a) (d := j) hjm
      a ((p : ZMod (p ^ M)) ^ m_a * (b.val : ZMod (p ^ M)))
    have hproj_b : projHom p (le_trans (Nat.le_add_right m_a j) hjm)
        ((p : ZMod (p ^ M)) ^ m_a * (b.val : ZMod (p ^ M))) = 0 := by
      rw [map_mul, map_pow, map_natCast]
      have h0 : (p : ZMod (p ^ m_a)) ^ m_a = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [h0, zero_mul]
    have hcarry0 : blockCarry p m_a (projHom p (le_trans (Nat.le_add_right m_a j) hjm) a) 0 = 0 := by
      unfold blockCarry; rw [ZMod.val_zero, add_zero]; exact Nat.div_eq_of_lt (ZMod.val_lt _)
    have hdb_b : digitBlock p M m_a j ((p : ZMod (p ^ M)) ^ m_a * (b.val : ZMod (p ^ M))) =
        projHom p (by omega : j ≤ M_rem) b := by
      have hnat : ((p : ZMod (p ^ M)) ^ m_a * (b.val : ZMod (p ^ M))) =
          ((p ^ m_a * b.val : ℕ) : ZMod (p ^ M)) := by push_cast; rfl
      rw [hnat, digitBlock_natCast_eq hjm, Nat.mul_div_cancel_left b.val (pow_pos hp_pos m_a)]
      conv_rhs => rw [← ZMod.natCast_zmod_val b, map_natCast]
    change digitBlock p M m_a j (a + (p : ZMod (p ^ M)) ^ m_a * (b.val : ZMod (p ^ M))) = _
    rw [h1, hproj_b, hcarry0, Nat.cast_zero, add_zero, hdb_b]
  have hproj_dist : projDist p (le_trans (Nat.le_add_right m_a j) hjm) (mapDist addShift (prodDist ν σ)) =
      projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν := by
    unfold projDist
    rw [← mapDist_comp]
    have hcomp : (projHom p (le_trans (Nat.le_add_right m_a j) hjm) ∘ addShift) =
        projHom p (le_trans (Nat.le_add_right m_a j) hjm) ∘ Prod.fst := by
      ext ⟨a, b⟩; exact hproj_add a b
    rw [hcomp, mapDist_comp]
    congr 1; ext a
    rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · dsimp only [prodDist]
      simp only [↓reduceIte]
      rw [← Finset.mul_sum, σ.sum_eq_one, mul_one]
    · intro y _ hne; exact Finset.sum_eq_zero fun b _ => ite_eq_right hne
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hz_add : 0 < mapDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm))
      (mapDist addShift (prodDist ν σ)) z := by
    change 0 < projDist p _ _ z; rwa [hproj_dist]
  ext w
  rw [convDist_comm, convDist_apply]
  unfold blockCondDist
  rw [mapDist_apply]
  have hcond_eq : ∀ y : ZMod (p ^ M),
      condDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) (mapDist addShift (prodDist ν σ)) z y =
      if projHom p (le_trans (Nat.le_add_right m_a j) hjm) y = z then
        (∑ qp : ZMod (p ^ M) × ZMod (p ^ M_rem), if addShift qp = y then ν qp.1 * σ qp.2 else 0) /
          projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z
      else 0 := by
    intro y
    rw [condDist_apply_of_pos _ _ hz_add y]
    have hden : mapDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) (mapDist addShift (prodDist ν σ)) z =
        projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z := congrArg (fun μ => μ z) hproj_dist
    rw [hden, mapDist_apply]; rfl
  have hsum_cond : (∑ y : ZMod (p ^ M),
      if digitBlock p M m_a j y = w then
        condDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) (mapDist addShift (prodDist ν σ)) z y else 0) =
      ∑ y : ZMod (p ^ M),
      if digitBlock p M m_a j y = w then
        (if projHom p (le_trans (Nat.le_add_right m_a j) hjm) y = z then
          (∑ qp : ZMod (p ^ M) × ZMod (p ^ M_rem), if addShift qp = y then ν qp.1 * σ qp.2 else 0) /
            projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z
        else 0)
      else 0 :=
    Finset.sum_congr rfl fun y _ => by rw [hcond_eq y]
  rw [hsum_cond]
  trans ∑ qp : ZMod (p ^ M) × ZMod (p ^ M_rem),
    if digitBlock p M m_a j (addShift qp) = w ∧
       projHom p (le_trans (Nat.le_add_right m_a j) hjm) (addShift qp) = z then
      (ν qp.1 * σ qp.2) / projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z
    else 0
  · trans ∑ y : ZMod (p ^ M), ∑ qp : ZMod (p ^ M) × ZMod (p ^ M_rem),
      if digitBlock p M m_a j y = w then
        (if projHom p (le_trans (Nat.le_add_right m_a j) hjm) y = z then
          (if addShift qp = y then (ν qp.1 * σ qp.2) / projDist p (le_trans (Nat.le_add_right m_a j) hjm) ν z else 0)
        else 0)
      else 0
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : digitBlock p M m_a j y = w
      · by_cases h2 : projHom p (le_trans (Nat.le_add_right m_a j) hjm) y = z
        · simp only [h1, h2, ↓reduceIte, Finset.sum_div]
          refine Finset.sum_congr rfl fun qp _ => by split_ifs <;> simp
        · simp [h1, h2]
      · simp [h1]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qp _ => ?_
      rw [Finset.sum_eq_single (addShift qp)]
      · by_cases h1 : digitBlock p M m_a j (addShift qp) = w <;>
        by_cases h2 : projHom p (le_trans (Nat.le_add_right m_a j) hjm) (addShift qp) = z <;>
        simp [h1, h2]
      · intro y _ hne
        have hne' : addShift qp ≠ y := Ne.symm hne
        by_cases h1 : digitBlock p M m_a j y = w
        · by_cases h2 : projHom p (le_trans (Nat.le_add_right m_a j) hjm) y = z
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne']
          · rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    -- Re-index `b : ZMod (p^M_rem)` by `b_bar = projHom b : ZMod (p^j)`
    trans ∑ b_bar : ZMod (p ^ j),
      (∑ a : ZMod (p ^ M), if digitBlock p M m_a j a = w - b_bar then
          condDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) ν z a else 0) *
      (∑ b : ZMod (p ^ M_rem), if projHom p (by omega : j ≤ M_rem) b = b_bar then σ b else 0)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      trans ∑ b : ZMod (p ^ M_rem), ∑ a : ZMod (p ^ M), ∑ b_bar : ZMod (p ^ j),
        (if digitBlock p M m_a j a = w - b_bar then condDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) ν z a else 0) *
        (if projHom p (by omega : j ≤ M_rem) b = b_bar then σ b else 0)
      · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (projHom p (by omega : j ≤ M_rem) b)]
        · rw [ite_eq_left rfl, hproj_add a b, hdb_add a b, condDist_apply_of_pos _ _ hz a]
          have hiff : digitBlock p M m_a j a + projHom p (by omega : j ≤ M_rem) b = w ↔
              digitBlock p M m_a j a = w - projHom p (by omega : j ≤ M_rem) b :=
            ⟨fun h => eq_sub_of_add_eq h, fun h => by rw [h, sub_add_cancel]⟩
          by_cases h1 : digitBlock p M m_a j a = w - projHom p (by omega : j ≤ M_rem) b
          · by_cases h2 : projHom p (le_trans (Nat.le_add_right m_a j) hjm) a = z
            · rw [ite_eq_left ⟨hiff.mpr h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; unfold projDist; ring
            · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, zero_mul]
          · rw [ite_eq_right (fun h => h1 (hiff.mp h.1)), ite_eq_right h1, zero_mul]
        · intro b_bar _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_comm]
        trans ∑ a : ZMod (p ^ M), ∑ b_bar : ZMod (p ^ j), ∑ b : ZMod (p ^ M_rem),
          (if digitBlock p M m_a j a = w - b_bar then condDist (projHom p (le_trans (Nat.le_add_right m_a j) hjm)) ν z a else 0) *
          (if projHom p (by omega : j ≤ M_rem) b = b_bar then σ b else 0)
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · exact Finset.sum_comm
    · rfl

/-- **Lemma 1.4a (`lemma_uniform_scale_j_young_ceiling`):**
Exact Uniform Scale-`j` Young Ceiling `(1.4)` on ANY unit-rotated prime-projected fixed-sum fiber
`σ̃ = mapDist (lam * ·) (projFiberDistMod q p L (R * ℓ) M hL Svec)`: for every `s < R`, every
`j ≤ d = ℓ * (r * L)`, and every `z : ZMod (p ^ (s * d))`,
`lkSum k (blockCondDist ... σ̃ z) ≤ lkSum k (projFiberDistMod q p L ℓ j hL S_block_s)`. -/
theorem lemma_uniform_scale_j_young_ceiling {q u p r L R ℓ s j : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hL : 1 ≤ L) (hs : s < R) (hj : j ≤ ℓ * (r * L))
    {k : ℝ} (hk : 1 < k)
    (Svec : Fin (R * ℓ) → ℕ) (hS : ∀ i : Fin (R * ℓ), L ≤ Svec i)
    (lam : (ZMod (p ^ (R * (ℓ * (r * L)))))ˣ)
    (z : ZMod (p ^ (s * (ℓ * (r * L)))))
    (hz : 0 < projDist p (Nat.mul_le_mul_right (ℓ * (r * L)) hs.le)
      (mapDist (fun x => (lam : ZMod (p ^ (R * (ℓ * (r * L))))) * x)
        (projFiberDistMod q p L (R * ℓ) (R * (ℓ * (r * L))) hL Svec)) z) :
    let d := ℓ * (r * L)
    let M := R * d
    let σ_tilde := mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x)
      (projFiberDistMod q p L (R * ℓ) M hL Svec)
    let S_block : Fin ℓ → ℕ := fun i => Svec ⟨s * ℓ + i.1, by nlinarith [i.2]⟩
    lkSum k (blockCondDist (add_mul_le_mul_of_lt hs hj) σ_tilde z) ≤
      lkSum k (projFiberDistMod q p L ℓ j hL S_block) := by
  dsimp only
  let w := r * L
  let d := ℓ * w
  let M := R * d
  have hsd_j_le : s * d + j ≤ M := add_mul_le_mul_of_lt hs hj
  set a := s * ℓ
  set b := (R - s) * ℓ
  have hab : a + b = R * ℓ := by dsimp only [a, b]; rw [← add_mul, Nat.add_sub_of_le hs.le]
  let S₁ : Fin a → ℕ := fun i => Svec ⟨i.1, by have := i.2; dsimp only [a] at this; exact lt_of_lt_of_le this (Nat.mul_le_mul_right ℓ hs.le)⟩
  let S₂ : Fin b → ℕ := fun i => Svec ⟨a + i.1, by have := i.2; omega⟩
  have hS₁ : ∀ i : Fin a, L ≤ S₁ i := fun i => hS _
  have hS₂ : ∀ i : Fin b, L ≤ S₂ i := fun i => hS _
  -- Reindex `projFiberDistMod` from `R * ℓ` to `a + b`
  have hreidx_dist : projFiberDistMod q p L (R * ℓ) M hL Svec =
      projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂) := by
    have hS12 : ∀ i : Fin (a + b), L ≤ Fin.append S₁ S₂ i := fun i =>
      Fin.addCases (fun t => by rw [Fin.append_left]; exact hS₁ t)
                   (fun t => by rw [Fin.append_right]; exact hS₂ t) i
    unfold projFiberDistMod
    rw [dite_eq_left hS, dite_eq_left hS12]
    have : Nonempty (FixedSumTuple L (R * ℓ) Svec) := fixedSumTuple_nonempty hL Svec hS
    have : Nonempty (FixedSumTuple L (a + b) (Fin.append S₁ S₂)) := fixedSumTuple_nonempty hL _ hS12
    have hseq : ∀ i : Fin (a + b), Fin.append S₁ S₂ i = Svec (Fin.cast hab i) := fun i =>
      Fin.addCases
        (fun t => by rw [Fin.append_left]; dsimp only [S₁]; congr 1)
        (fun t => by rw [Fin.append_right]; dsimp only [S₂]; congr 1) i
    let eT : FixedSumTuple L (a + b) (Fin.append S₁ S₂) ≃ FixedSumTuple L (R * ℓ) Svec :=
      { toFun := fun U idx => ⟨(U (Fin.cast hab.symm idx)).1, mem_fixedSumBlock.mpr (by
          have h1 := mem_fixedSumBlock.mp (U (Fin.cast hab.symm idx)).2
          exact h1.trans (by simpa using hseq (Fin.cast hab.symm idx)))⟩
        invFun := fun U idx => ⟨(U (Fin.cast hab idx)).1, mem_fixedSumBlock.mpr (by
          rw [hseq]; exact mem_fixedSumBlock.mp (U (Fin.cast hab idx)).2)⟩
        left_inv := fun U => by ext i t; rfl
        right_inv := fun U => by ext idx t; rfl }
    have hunif : mapDist eT unifDist = unifDist := by
      ext U; rw [mapDist_equiv_apply]
      change (Fintype.card _ : ℝ)⁻¹ = (Fintype.card _ : ℝ)⁻¹
      rw [Fintype.card_congr eT]
    dsimp only
    rw [← hunif, ← mapDist_comp]
    congr 1; ext U
    simp only [Function.comp_apply]
    have hconcat : concatBlocks hL (fun idx => (eT U idx).1) =
        (concatBlocks hL fun i => (U i).1) ∘ Fin.cast (congrArg (· * L) hab.symm) := by
      funext idx; simp [concatBlocks, eT]
    rw [hconcat, wordResidue_cast q (p ^ M) (congrArg (· * L) hab)]
  have hma_eq : a * w = s * d := by dsimp only [a, d, w]; ring
  have hM_ge : a * w ≤ M := by rw [hma_eq]; exact Nat.mul_le_mul_right d hs.le
  have haw_j_le : a * w + j ≤ M := by rw [hma_eq]; exact hsd_j_le
  have hsplit := projFiberDistMod_unit_split hq hp_odd hL hM_ge S₁ S₂ hS₁ hS₂ lam
  let M_rem := M - a * w
  let T_a := ∑ j : Fin a, S₁ j
  let lam_rem : ZMod (p ^ M_rem) := projHom p (Nat.sub_le M (a * w)) (lam : ZMod (p ^ M))
  let ν_pre := mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L a M hL S₁)
  let σ_suf := mapDist (fun y : ZMod (p ^ M_rem) =>
    lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) * y)
    (projFiberDistMod q p L b M_rem hL S₂)
  have hconv : blockCondDist haw_j_le
      (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (R * ℓ) M hL Svec))
      (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm) z) =
      convDist (projDist p (by omega : j ≤ M_rem) σ_suf)
        (blockCondDist haw_j_le ν_pre
          (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm) z)) := by
    rw [hreidx_dist, hsplit]
    have hz_ν : 0 < projDist p (le_trans (Nat.le_add_right (a * w) j) haw_j_le) ν_pre
        (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm) z) := by
      have hproj_same : projDist p (le_trans (Nat.le_add_right (a * w) j) haw_j_le)
          (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂))) =
          projDist p (le_trans (Nat.le_add_right (a * w) j) haw_j_le) ν_pre := by
        rw [hsplit]
        unfold projDist
        rw [← mapDist_comp]
        have hcomp : (projHom p (le_trans (Nat.le_add_right (a * w) j) haw_j_le) ∘
            (fun qp : ZMod (p ^ M) × ZMod (p ^ M_rem) => qp.1 + (p : ZMod (p ^ M)) ^ (a * w) * (qp.2.val : ZMod (p ^ M)))) =
            projHom p (le_trans (Nat.le_add_right (a * w) j) haw_j_le) ∘ Prod.fst := by
          ext ⟨x, y⟩; simp only [Function.comp_apply, map_add, map_mul, map_pow, map_natCast]
          have h0 : (p : ZMod (p ^ (a * w))) ^ (a * w) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
          rw [h0, zero_mul, add_zero]
        rw [hcomp, mapDist_comp]
        congr 1; ext x
        rw [mapDist_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · dsimp only [prodDist]; simp only [↓reduceIte]; rw [← Finset.mul_sum, σ_suf.sum_eq_one, mul_one]
        · intro x' _ hne; refine Finset.sum_eq_zero fun y _ => ite_eq_right hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [← hproj_same, ← hreidx_dist]
      have hcast : projDist p (le_trans (Nat.le_add_right (a * w) j) haw_j_le)
          (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (R * ℓ) M hL Svec)) =
          mapDist (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm))
            (projDist p (Nat.mul_le_mul_right d hs.le)
              (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (R * ℓ) M hL Svec))) := by
        simp only [projDist, ← mapDist_comp]
        refine congrArg (fun f : ZMod (p ^ M) → ZMod (p ^ (a * w)) =>
          mapDist f (projFiberDistMod q p L (R * ℓ) M hL Svec)) (funext fun x => ?_)
        change projHom p _ ((lam : ZMod (p ^ M)) * x) =
          zmodRingEquivOfEq _ (projHom p _ ((lam : ZMod (p ^ M)) * x))
        set y := (lam : ZMod (p ^ M)) * x
        have h1 : projHom p (le_trans (Nat.le_add_right (a * w) j) haw_j_le) y =
            (y.val : ZMod (p ^ (a * w))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
        have h2 : projHom p (Nat.mul_le_mul_right d hs.le) y = (y.val : ZMod (p ^ (s * d))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y]; exact map_natCast _ y.val
        rw [h1, h2, map_natCast]
      rw [hcast]
      change 0 < mapDist (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm)).toEquiv _ _
      rw [mapDist_equiv_apply]
      simpa using hz
    exact blockCondDist_addShift_eq_convDist hp.pos haw_j_le ν_pre σ_suf hz_ν
  -- Match `blockCondDist` at `s * d` with `a * w`
  have hblock_eq : blockCondDist (add_mul_le_mul_of_lt hs hj)
      (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (R * ℓ) M hL Svec)) z =
      blockCondDist haw_j_le
      (mapDist (fun x : ZMod (p ^ M) => (lam : ZMod (p ^ M)) * x) (projFiberDistMod q p L (R * ℓ) M hL Svec))
      (zmodRingEquivOfEq (congrArg (p ^ ·) hma_eq.symm) z) := by
    have hsubst : ∀ {m₁ m₂ : ℕ} (heq : m₁ = m₂) (h1 : m₁ + j ≤ M) (h2 : m₂ + j ≤ M)
        (μ : ProbDist (ZMod (p ^ M))) (z₀ : ZMod (p ^ m₁)),
        blockCondDist h1 μ z₀ = blockCondDist h2 μ (zmodRingEquivOfEq (congrArg (p ^ ·) heq) z₀) := by
      rintro m₁ _ rfl h1 h2 μ z₀
      have hz0 : zmodRingEquivOfEq (congrArg (p ^ ·) (rfl : m₁ = m₁)) z₀ = z₀ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z₀, map_natCast, ZMod.natCast_zmod_val]
      rw [hz0]
    exact hsubst hma_eq.symm _ _ _ z
  rw [hblock_eq, hconv]
  -- Apply Young's convolution inequality
  refine le_trans (lkSum_convDist_le_left hk _ _) ?_
  -- `projDist p (j ≤ M_rem) σ_suf` is a unit scaling of `projFiberDistMod q p L b j hL S₂`
  have hj_Mrem : j ≤ M_rem := by dsimp only [M_rem]; omega
  have hunit_all : IsUnit (projHom p hj_Mrem
      (lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a))) := by
    have hlam_unit : IsUnit (projHom p hj_Mrem lam_rem) := by
      have hcomp : projHom p hj_Mrem lam_rem =
          projHom p (le_trans hj_Mrem (Nat.sub_le M (a * w))) (lam : ZMod (p ^ M)) :=
        projHom_comp p _ _ _
      rw [hcomp]
      exact lam.isUnit.map _
    have hu2_unit : IsUnit (projHom p hj_Mrem
        ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a)) :=
      (isUnit_u_pow_mul_invTwo_pow (M := M_rem) hp_odd hcop).map _
    rw [map_mul]
    exact hlam_unit.mul hu2_unit
  obtain ⟨u_j, hu_j⟩ := hunit_all
  have hproj_σ : projDist p hj_Mrem σ_suf =
      mapDist (Units.mulLeft u_j) (projFiberDistMod q p L b j hL S₂) := by
    unfold projDist
    dsimp only [σ_suf]
    rw [← mapDist_comp]
    have hcomm : (projHom p hj_Mrem ∘
        fun y : ZMod (p ^ M_rem) => lam_rem * ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ T_a) * y) =
        (Units.mulLeft u_j) ∘ projHom p hj_Mrem := by
      ext y; simp only [Function.comp_apply, map_mul, Units.mulLeft_apply, hu_j]
    rw [hcomm, mapDist_comp]
    congr 1
    exact projDist_projFiberDistMod hp_odd hL _ S₂
  rw [hproj_σ, lkSum_mapDist_equiv (Units.mulLeft u_j)]
  -- Truncate `b = (R - s) * ℓ` blocks to the first `ℓ` blocks since `j ≤ ℓ * (r * L)`
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  have hb_split : ℓ + (R - s - 1) * ℓ = b := by
    dsimp only [b]
    have h1 : 1 ≤ R - s := by omega
    calc ℓ + (R - s - 1) * ℓ = (1 + (R - s - 1)) * ℓ := by ring
      _ = (R - s) * ℓ := by rw [Nat.add_sub_cancel' h1]
  let S_blk : Fin ℓ → ℕ := fun i => Svec ⟨s * ℓ + i.1, by nlinarith [i.2]⟩
  let S_rem : Fin ((R - s - 1) * ℓ) → ℕ := fun i => Svec ⟨a + ℓ + i.1, by
    have hi : i.1 < (R - s - 1) * ℓ := i.2
    have h1 : a + ℓ + (R - s - 1) * ℓ = R * ℓ := by rw [add_assoc, hb_split, hab]
    omega⟩
  have hS_blk : ∀ i : Fin ℓ, L ≤ S_blk i := fun i => hS _
  have hS_rem : ∀ i : Fin ((R - s - 1) * ℓ), L ≤ S_rem i := fun i => hS _
  have hS2_eq : projFiberDistMod q p L b j hL S₂ = projFiberDistMod q p L ℓ j hL S_blk := by
    have h1 : projFiberDistMod q p L b j hL S₂ =
        projFiberDistMod q p L (ℓ + (R - s - 1) * ℓ) j hL (Fin.append S_blk S_rem) := by
      have hSbr : ∀ i : Fin (ℓ + (R - s - 1) * ℓ), L ≤ Fin.append S_blk S_rem i := fun i =>
        Fin.addCases (fun t => by rw [Fin.append_left]; exact hS_blk t)
                     (fun t => by rw [Fin.append_right]; exact hS_rem t) i
      unfold projFiberDistMod
      rw [dite_eq_left hS₂, dite_eq_left hSbr]
      have : Nonempty (FixedSumTuple L b S₂) := fixedSumTuple_nonempty hL S₂ hS₂
      have : Nonempty (FixedSumTuple L (ℓ + (R - s - 1) * ℓ) (Fin.append S_blk S_rem)) := fixedSumTuple_nonempty hL _ hSbr
      have hseq : ∀ i : Fin (ℓ + (R - s - 1) * ℓ), Fin.append S_blk S_rem i = S₂ (Fin.cast hb_split i) := fun i =>
        Fin.addCases
          (fun t => by rw [Fin.append_left]; dsimp only [S_blk, S₂, a]; congr 1)
          (fun t => by
            rw [Fin.append_right]
            dsimp only [S_rem, S₂]
            congr 1; ext; dsimp; omega) i
      let eT : FixedSumTuple L (ℓ + (R - s - 1) * ℓ) (Fin.append S_blk S_rem) ≃ FixedSumTuple L b S₂ :=
        { toFun := fun U idx => ⟨(U (Fin.cast hb_split.symm idx)).1, mem_fixedSumBlock.mpr (by
            have h := mem_fixedSumBlock.mp (U (Fin.cast hb_split.symm idx)).2
            exact h.trans (by simpa using hseq (Fin.cast hb_split.symm idx)))⟩
          invFun := fun U idx => ⟨(U (Fin.cast hb_split idx)).1, mem_fixedSumBlock.mpr (by
            rw [hseq]; exact mem_fixedSumBlock.mp (U (Fin.cast hb_split idx)).2)⟩
          left_inv := fun U => by ext i t; rfl
          right_inv := fun U => by ext i t; rfl }
      have hunif : mapDist eT unifDist = unifDist := by
        ext U; rw [mapDist_equiv_apply]
        change (Fintype.card _ : ℝ)⁻¹ = (Fintype.card _ : ℝ)⁻¹
        rw [Fintype.card_congr eT]
      dsimp only
      rw [← hunif, ← mapDist_comp]
      congr 1; ext U
      simp only [Function.comp_apply]
      have hconcat : concatBlocks hL (fun idx => (eT U idx).1) =
          (concatBlocks hL fun i => (U i).1) ∘ Fin.cast (congrArg (· * L) hb_split.symm) := by
        funext idx; simp [concatBlocks, eT]
      rw [hconcat, wordResidue_cast q (p ^ j) (congrArg (· * L) hb_split)]
    rw [h1, projFiberDistMod_append_proj hp_odd hdiv hL hj S_blk S_rem hS_blk hS_rem]
  rw [hS2_eq]

/-- Minkowski fixed-sum block functional `Φ_n^{(L)}(k) = E_{Svec}[‖projFiberDistMod q p L n (n*r*L) Svec‖_k]`. -/
noncomputable def projPhi (q p r L n : ℕ) [NeZero p] (hL : 1 ≤ L) (k : ℝ) : ℝ :=
  ∑' Svec : Fin n → ℕ, negBinWeight L n Svec *
    lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec)

lemma summable_projPhi_term (q p r L n : ℕ) [NeZero p] (hL : 1 ≤ L) {k : ℝ} (hk : 1 ≤ k) :
    Summable (fun Svec : Fin n → ℕ => negBinWeight L n Svec *
      lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec)) :=
  summable_negBinWeight_mul_bounded hL _ 1 (fun _ => lkNorm_nonneg k _) (fun _ => lkNorm_le_one hk _)

lemma projPhi_pos (q p r L n : ℕ) [NeZero p] (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) :
    0 < projPhi q p r L n hL k := by
  have hk0 : 0 < k := by linarith
  have hcard : (0 : ℝ) < (Fintype.card (ZMod (p ^ (n * (r * L)))) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set lb : ℝ := ((Fintype.card (ZMod (p ^ (n * (r * L)))) : ℝ) ^ (-(k - 1))) ^ (1 / k)
  have hlb_pos : 0 < lb := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hcard _) _
  have hle : ∀ Svec : Fin n → ℕ, negBinWeight L n Svec * lb ≤
      negBinWeight L n Svec * lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec) := fun Svec =>
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.rpow_nonneg hcard.le _) (lkSum_ge_card_inv_rpow hk _) (by positivity))
      (negBinWeight_nonneg L n Svec)
  have hsum_le := ((summable_negBinWeight hL n).mul_right lb).tsum_le_tsum hle (summable_projPhi_term q p r L n hL hk.le)
  rw [tsum_mul_right, tsum_negBinWeight hL n, one_mul] at hsum_le
  exact lt_of_lt_of_le hlb_pos hsum_le

lemma projPhi_le_one (q p r L n : ℕ) [NeZero p] (hL : 1 ≤ L) {k : ℝ} (hk : 1 ≤ k) :
    projPhi q p r L n hL k ≤ 1 := by
  have hle : ∀ Svec : Fin n → ℕ, negBinWeight L n Svec * lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec) ≤
      negBinWeight L n Svec * 1 := fun Svec =>
    mul_le_mul_of_nonneg_left (lkNorm_le_one hk _) (negBinWeight_nonneg L n Svec)
  have hsum_le := (summable_projPhi_term q p r L n hL hk).tsum_le_tsum hle ((summable_negBinWeight hL n).mul_right 1)
  rwa [tsum_mul_right, tsum_negBinWeight hL n, mul_one] at hsum_le

lemma projPhi_ge_pow_neg (q p r L n : ℕ) [NeZero p] (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) :
    ((p : ℝ) ^ (n * (r * L))) ^ (-(k - 1) / k) ≤ projPhi q p r L n hL k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hcard : (Fintype.card (ZMod (p ^ (n * (r * L)))) : ℝ) = (p : ℝ) ^ (n * (r * L)) := by
    rw [ZMod.card, Nat.cast_pow]
  set lb : ℝ := ((p : ℝ) ^ (n * (r * L))) ^ (-(k - 1) / k)
  have hle : ∀ Svec : Fin n → ℕ, negBinWeight L n Svec * lb ≤
      negBinWeight L n Svec * lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec) := by
    intro Svec
    refine mul_le_mul_of_nonneg_left ?_ (negBinWeight_nonneg L n Svec)
    have h1 := lkSum_ge_card_inv_rpow hk (projFiberDistMod q p L n (n * (r * L)) hL Svec)
    rw [hcard] at h1
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hp_pos.le _) _) h1 (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [← Real.rpow_mul (pow_nonneg hp_pos.le _), mul_one_div] at h2
    exact h2
  have hsum_le := ((summable_negBinWeight hL n).mul_right lb).tsum_le_tsum hle (summable_projPhi_term q p r L n hL hk.le)
  rwa [tsum_mul_right, tsum_negBinWeight hL n, one_mul] at hsum_le

set_option maxHeartbeats 1200000 in
/-- Exact pointwise submultiplicativity of fixed-sum fibers under concatenation `a + b`. -/
lemma projFiberDistMod_lkSum_submultiplicative {q u p r L a b : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k)
    (S₁ : Fin a → ℕ) (S₂ : Fin b → ℕ)
    (hS₁ : ∀ j : Fin a, L ≤ S₁ j) (hS₂ : ∀ j : Fin b, L ≤ S₂ j) :
    lkSum k (projFiberDistMod q p L (a + b) ((a + b) * (r * L)) hL (Fin.append S₁ S₂)) ≤
      lkSum k (projFiberDistMod q p L a (a * (r * L)) hL S₁) *
      lkSum k (projFiberDistMod q p L b (b * (r * L)) hL S₂) := by
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  let w := r * L
  let M := (a + b) * w
  have hadd_w : a * w + b * w = M := by dsimp only [M]; ring
  have hsplit := projFiberDistMod_unit_split hq hp_odd hL (by omega : a * w ≤ M) S₁ S₂ hS₁ hS₂ (1 : (ZMod (p ^ M))ˣ)
  have hmap1 : mapDist (fun x : ZMod (p ^ M) => ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * x)
      (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) =
      projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂) := by
    have : (fun x : ZMod (p ^ M) => ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * x) = id := by ext x; simp
    rw [this, mapDist_id]
  rw [hmap1] at hsplit
  have hdecomp := lkSum_projDist_eq_sum_blockCondDist (p := p) (M := M) (j := a * w) (d := b * w)
    (Nat.le_of_eq hadd_w) hk (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂))
  have htop_eq : lkSum k (projDist p (Nat.le_of_eq hadd_w) (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂))) =
      lkSum k (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) := by
    have hbij : projDist p (Nat.le_of_eq hadd_w) (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) =
        mapDist (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm)) (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) := by
      unfold projDist; congr 1; ext x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val
      conv_rhs => rw [← ZMod.natCast_zmod_val x]; exact map_natCast _ x.val
    rw [hbij]
    exact lkSum_mapDist_equiv (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_w.symm)).toEquiv k _
  rw [htop_eq] at hdecomp
  rw [hdecomp]
  have hproj_bot : projDist p (le_trans (Nat.le_add_right (a * w) (b * w)) (Nat.le_of_eq hadd_w))
      (projFiberDistMod q p L (a + b) M hL (Fin.append S₁ S₂)) =
      projFiberDistMod q p L a (a * w) hL S₁ := by
    rw [projDist_projFiberDistMod hp_odd hL, projFiberDistMod_append_proj hp_odd hdiv hL le_rfl S₁ S₂ hS₁ hS₂]
  rw [hproj_bot, lkSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : projFiberDistMod q p L a (a * w) hL S₁ z = 0
  · rw [hz, Real.zero_rpow (by linarith), zero_mul, zero_mul]
  · have hz_pos : 0 < projFiberDistMod q p L a (a * w) hL S₁ z :=
      lt_of_le_of_ne ((projFiberDistMod q p L a (a * w) hL S₁).nonneg z) (Ne.symm hz)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hz_pos.le k)
    rw [hsplit]
    have hν_eq : mapDist (fun x : ZMod (p ^ M) => ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * x)
        (projFiberDistMod q p L a M hL S₁) = projFiberDistMod q p L a M hL S₁ := by
      have : (fun x : ZMod (p ^ M) => ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * x) = id := by ext x; simp
      rw [this, mapDist_id]
    have hz_ν : 0 < projDist p (le_trans (Nat.le_add_right (a * w) (b * w)) (Nat.le_of_eq hadd_w))
        (mapDist (fun x : ZMod (p ^ M) => ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) * x)
          (projFiberDistMod q p L a M hL S₁)) z := by
      rwa [hν_eq, projDist_projFiberDistMod hp_odd hL]
    rw [blockCondDist_addShift_eq_convDist hp.pos (Nat.le_of_eq hadd_w) _ _ hz_ν]
    refine le_trans (lkSum_convDist_le_left hk _ _) ?_
    set M_rem := M - a * w
    have hMrem : M_rem = b * w := by dsimp only [M_rem]; omega
    obtain ⟨u_b, hu_b⟩ := isUnit_u_pow_mul_invTwo_pow (M := b * w) (a := a * L) (b := ∑ j : Fin a, S₁ j) hp_odd hcop
    have hproj_suf : projDist p (by omega : b * w ≤ M_rem)
        (mapDist (fun y : ZMod (p ^ M_rem) =>
          projHom p (Nat.sub_le M (a * w)) ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) *
            ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ (∑ j : Fin a, S₁ j)) * y)
          (projFiberDistMod q p L b M_rem hL S₂)) =
        mapDist (Units.mulLeft u_b) (projFiberDistMod q p L b (b * w) hL S₂) := by
      unfold projDist
      rw [← mapDist_comp]
      have hcomm : (projHom p (by omega : b * w ≤ M_rem) ∘ fun y : ZMod (p ^ M_rem) =>
          projHom p (Nat.sub_le M (a * w)) ((1 : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) *
            ((u : ZMod (p ^ M_rem)) ^ (a * L) * (invTwo (p ^ M_rem)) ^ (∑ j : Fin a, S₁ j)) * y) =
          (Units.mulLeft u_b) ∘ projHom p (by omega : b * w ≤ M_rem) := by
        ext y
        simp only [Function.comp_apply, map_mul, Units.mulLeft_apply, Units.val_one, map_one, one_mul,
          map_pow, map_natCast]
        have hinv_c : projHom p (by omega : b * w ≤ M_rem) (invTwo (p ^ M_rem)) = invTwo (p ^ (b * w)) := by
          unfold projHom; exact castHom_invTwo (Nat.pow_dvd_pow p (by omega)) hp_odd.pow hp_odd.pow
        rw [hinv_c, ← hu_b]
      rw [hcomm, mapDist_comp]
      congr 1
      exact projDist_projFiberDistMod hp_odd hL _ S₂
    rw [hproj_suf, lkSum_mapDist_equiv (Units.mulLeft u_b)]

private lemma summable_prod_mul {ι ι' : Type*} (f : ι → ℝ) (g : ι' → ℝ)
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) :=
  Summable.mul_of_nonneg hf hg hf0 hg0

/-- **Lemma 1.4b (`lemma_projPhi_submultiplicative`):**
Exact submultiplicativity of `projPhi q p r L n hL k` for all `n₁, n₂ : ℕ`. -/
theorem lemma_projPhi_submultiplicative {q u p r L : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) (n₁ n₂ : ℕ) :
    projPhi q p r L (n₁ + n₂) hL k ≤ projPhi q p r L n₁ hL k * projPhi q p r L n₂ hL k := by
  unfold projPhi
  rw [← (natAppendEquiv n₁ n₂).tsum_eq]
  dsimp only [natAppendEquiv, Equiv.coe_fn_mk]
  let f1 : (Fin n₁ → ℕ) → ℝ := fun S => negBinWeight L n₁ S * lkNorm k (projFiberDistMod q p L n₁ (n₁ * (r * L)) hL S)
  let f2 : (Fin n₂ → ℕ) → ℝ := fun S => negBinWeight L n₂ S * lkNorm k (projFiberDistMod q p L n₂ (n₂ * (r * L)) hL S)
  have hs1 : Summable f1 := summable_projPhi_term q p r L n₁ hL hk.le
  have hs2 : Summable f2 := summable_projPhi_term q p r L n₂ hL hk.le
  have hprod : Summable (fun qp : (Fin n₁ → ℕ) × (Fin n₂ → ℕ) => f1 qp.1 * f2 qp.2) :=
    summable_prod_mul f1 f2 hs1 hs2
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ S) (lkNorm_nonneg k _))
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ S) (lkNorm_nonneg k _))
  have hs_lhs : Summable (fun qp : (Fin n₁ → ℕ) × (Fin n₂ → ℕ) =>
      negBinWeight L (n₁ + n₂) (Fin.append qp.1 qp.2) *
        lkNorm k (projFiberDistMod q p L (n₁ + n₂) ((n₁ + n₂) * (r * L)) hL (Fin.append qp.1 qp.2))) :=
    (natAppendEquiv n₁ n₂).summable_iff.mpr (summable_projPhi_term q p r L (n₁ + n₂) hL hk.le)
  change ∑' qp : (Fin n₁ → ℕ) × (Fin n₂ → ℕ), _ ≤ (∑' S, f1 S) * (∑' S, f2 S)
  rw [hs1.tsum_mul_tsum hs2 hprod]
  refine hs_lhs.tsum_le_tsum (fun ⟨S₁, S₂⟩ => ?_) hprod
  dsimp only [f1, f2]
  rw [negBinWeight_append]
  by_cases hS₁ : ∀ j : Fin n₁, L ≤ S₁ j
  · by_cases hS₂ : ∀ j : Fin n₂, L ≤ S₂ j
    · have hsub := projFiberDistMod_lkSum_submultiplicative hq hp hp_odd hcop hL hk S₁ S₂ hS₁ hS₂
      have hnorm : lkNorm k (projFiberDistMod q p L (n₁ + n₂) ((n₁ + n₂) * (r * L)) hL (Fin.append S₁ S₂)) ≤
          lkNorm k (projFiberDistMod q p L n₁ (n₁ * (r * L)) hL S₁) *
          lkNorm k (projFiberDistMod q p L n₂ (n₂ * (r * L)) hL S₂) := by
        unfold lkNorm
        rw [← Real.mul_rpow (lkSum_nonneg k _) (lkSum_nonneg k _)]
        exact Real.rpow_le_rpow (lkSum_nonneg k _) hsub (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (negBinWeight_nonneg L n₁ S₁) (negBinWeight_nonneg L n₂ S₂))
      exact hmul.trans_eq (by ring)
    · push Not at hS₂; obtain ⟨j₀, hj₀⟩ := hS₂
      have h0 : negBinWeight L n₂ S₂ = 0 := by
        unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      simp [h0]
  · push Not at hS₁; obtain ⟨j₀, hj₀⟩ := hS₁
    have h0 : negBinWeight L n₁ S₁ = 0 := by
      unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      unfold negBin1; exact ite_eq_right (by omega)
    simp [h0]

/-- Minkowski lower bound relating `projMomentZ` at depth `n * L` to `projPhi`. -/
lemma projMomentZ_rpow_le_projPhi {q p r L n : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hdiv : p ^ r ∣ q) (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) :
    (projMomentZ q p r (n * L) hdiv k) ^ (1 / k) ≤ projPhi q p r L n hL k := by
  have heq_mul : n * (r * L) = r * n * L := by ring
  let e1 : ZMod ((p ^ r) ^ (n * L)) ≃+* ZMod (p ^ (r * n * L)) := zmodPowMulEquiv p r n L
  let e2 : ZMod (p ^ (n * (r * L))) ≃+* ZMod (p ^ (r * n * L)) :=
    zmodRingEquivOfEq (congrArg (p ^ ·) heq_mul)
  have hLhs : (projMomentZ q p r (n * L) hdiv k) ^ (1 / k) =
      lkNorm k (mapDist e1 (projSyrDist q p r (n * L) hdiv)) := by
    change lkNorm k (projSyrDist q p r (n * L) hdiv) = _
    exact (lkNorm_mapDist_equiv e1.toEquiv k _).symm
  rw [hLhs]
  have hcast_norm : ∀ Svec : Fin n → ℕ,
      lkNorm k (projFiberDistMod q p L n (n * (r * L)) hL Svec) =
      lkNorm k (projFiberDistMod q p L n (r * n * L) hL Svec) := by
    intro Svec
    rw [← lkNorm_mapDist_equiv e2.toEquiv]
    congr 1
    unfold projFiberDistMod
    by_cases hS : ∀ j : Fin n, L ≤ Svec j
    · rw [dite_eq_left hS, dite_eq_left hS]; dsimp only
      rw [← mapDist_comp]; congr 1; ext U
      exact zmodRingEquivOfEq_wordResidue (congrArg (p ^ ·) heq_mul) _
    · rw [dite_eq_right hS, dite_eq_right hS]
      ext y; rw [mapDist_equiv_apply]
      have h0 : e2.symm y = 0 ↔ y = 0 := ⟨fun h => by rw [← e2.apply_symm_apply y, h, map_zero],
        fun h => by rw [h, map_zero]⟩
      change (if e2.symm y = 0 then (1 : ℝ) else 0) = if y = 0 then 1 else 0
      by_cases hy : y = 0
      · rw [ite_eq_left (h0.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt h0.mp hy), ite_eq_right hy]
  unfold projPhi
  simp_rw [hcast_norm]
  let f : (Fin n → ℕ) → ZMod (p ^ (r * n * L)) → ℝ := fun Svec y =>
    negBinWeight L n Svec * projFiberDistMod q p L n (r * n * L) hL Svec y
  have hf0 : ∀ Svec y, 0 ≤ f Svec y := fun Svec y =>
    mul_nonneg (negBinWeight_nonneg L n Svec) ((projFiberDistMod q p L n (r * n * L) hL Svec).nonneg y)
  have hsum_y : ∀ y : ZMod (p ^ (r * n * L)), HasSum (fun Svec => f Svec y)
      (mapDist e1 (projSyrDist q p r (n * L) hdiv) y) := fun y =>
    projSyrDist_fixedSum_disintegration hq_odd hdiv hL y
  have hnorm_term : ∀ Svec : Fin n → ℕ,
      (∑ y : ZMod (p ^ (r * n * L)), (f Svec y) ^ k) ^ (1 / k) =
        negBinWeight L n Svec * lkNorm k (projFiberDistMod q p L n (r * n * L) hL Svec) := by
    intro Svec
    dsimp only [f]
    have hmul : ∀ y : ZMod (p ^ (r * n * L)),
        (negBinWeight L n Svec * projFiberDistMod q p L n (r * n * L) hL Svec y) ^ k =
        (negBinWeight L n Svec) ^ k * (projFiberDistMod q p L n (r * n * L) hL Svec y) ^ k := fun y =>
      Real.mul_rpow (negBinWeight_nonneg L n Svec) ((projFiberDistMod q p L n (r * n * L) hL Svec).nonneg y)
    simp_rw [hmul, ← Finset.mul_sum]
    change ((negBinWeight L n Svec) ^ k * lkSum k (projFiberDistMod q p L n (r * n * L) hL Svec)) ^ (1 / k) = _
    rw [Real.mul_rpow (Real.rpow_nonneg (negBinWeight_nonneg L n Svec) k) (lkSum_nonneg k _),
        ← Real.rpow_mul (negBinWeight_nonneg L n Svec), mul_one_div_cancel (by linarith), Real.rpow_one]
    rfl
  have hsum_lp : Summable (fun Svec : Fin n → ℕ => (∑ y : ZMod (p ^ (r * n * L)), (f Svec y) ^ k) ^ (1 / k)) := by
    simp_rw [hnorm_term]
    exact summable_negBinWeight_mul_bounded hL _ 1 (fun _ => lkNorm_nonneg k _) (fun _ => lkNorm_le_one hk.le _)
  have hmink := lp_tsum_le_tsum_lp f hf0 hk.le (fun y => (hsum_y y).summable) hsum_lp
  simp_rw [hnorm_term] at hmink
  have heq_tsum : ∀ y : ZMod (p ^ (r * n * L)), (∑' Svec, f Svec y) = mapDist e1 (projSyrDist q p r (n * L) hdiv) y :=
    fun y => (hsum_y y).tsum_eq
  simp_rw [heq_tsum] at hmink
  exact hmink

/-- Exact submultiplicativity of `momentZ q (a + b) k ≤ momentZ q a k * momentZ q b k` for EVERY
odd integer `q ≥ 1` and `k > 1`. -/
theorem lemma_momentZ_submultiplicative {q : ℕ} [NeZero q] (hq_odd : Odd q)
    {k : ℝ} (hk : 1 < k) (a b : ℕ) :
    momentZ q (a + b) k ≤ momentZ q a k * momentZ q b k := by
  have hk0 : 0 < k := by linarith
  have hq_pos : 0 < q := NeZero.pos q
  -- Reindex `ZMod (q ^ (a + b))` by `(z, w) : ZMod (q ^ a) × ZMod (q ^ b)` via `projBlockEquiv q a b`
  have hreidx : momentZ q (a + b) k =
      ∑ z : ZMod (q ^ a), ∑ w : ZMod (q ^ b),
        (syrDist q (a + b) ((projBlockEquiv q a b).symm (z, w))) ^ k := by
    rw [momentZ_eq_lkSum, lkSum]
    trans ∑ qp : ZMod (q ^ a) × ZMod (q ^ b), (syrDist q (a + b) ((projBlockEquiv q a b).symm qp)) ^ k
    · exact (Fintype.sum_equiv (projBlockEquiv q a b).symm _ _ fun _ => rfl).symm
    · exact Fintype.sum_prod_type _
  rw [hreidx, momentZ_eq_lkSum, lkSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  -- Express `syrDist q (a + b) (z, w)` as a `tsum` over prefix words `u : Fin a → ℕ+`
  let f : (Fin a → ℕ+) → ZMod (q ^ b) → ℝ := fun u w =>
    if wordResidue q (q ^ a) u = z then
      pnatWordWeight u * syrDist q b ((2 : ZMod (q ^ b)) ^ (wordTotalSum u) *
        (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u)))
    else 0
  have hf0 : ∀ u w, 0 ≤ f u w := fun u w => by
    dsimp only [f]; split_ifs
    · exact mul_nonneg (pnatWordWeight_nonneg u) ((syrDist q b).nonneg _)
    · exact le_rfl
  have hhas : ∀ w : ZMod (q ^ b), HasSum (fun u => f u w)
      (syrDist q (a + b) ((projBlockEquiv q a b).symm (z, w))) := by
    intro w
    set x := (projBlockEquiv q a b).symm (z, w)
    have hx_pair : projBlockEquiv q a b x = (z, w) := (projBlockEquiv q a b).apply_symm_apply (z, w)
    have hx_proj : projHom q (Nat.le_add_right a b) x = z := congrArg Prod.fst hx_pair
    have hx_db : digitBlock q (a + b) a b x = w := congrArg Prod.snd hx_pair
    -- Decompose `u_full : Fin (a + b) → ℕ+` into `(u, v)` via `Fin.append`
    let eApp : (Fin a → ℕ+) × (Fin b → ℕ+) ≃ (Fin (a + b) → ℕ+) :=
      { toFun := fun ⟨u, v⟩ => Fin.append u v
        invFun := fun uv => (fun i => uv (Fin.castAdd b i), fun j => uv (Fin.natAdd a j))
        left_inv := fun ⟨u, v⟩ => Prod.ext (by ext i; simp [Fin.append_left]) (by ext j; simp [Fin.append_right])
        right_inv := fun uv => by funext i; refine Fin.addCases (fun t => by simp) (fun t => by simp) i }
    have hsum_full : Summable (fun uv : Fin (a + b) → ℕ+ =>
        if wordResidue q (q ^ (a + b)) uv = x then pnatWordWeight uv else 0) :=
      summable_pnatWordWeight_ite (a + b) _
    have hsum_prod : Summable (fun p_uv : (Fin a → ℕ+) × (Fin b → ℕ+) =>
        if wordResidue q (q ^ (a + b)) (Fin.append p_uv.1 p_uv.2) = x then
          pnatWordWeight p_uv.1 * pnatWordWeight p_uv.2 else 0) := by
      have h1 := eApp.summable_iff.mpr hsum_full
      refine h1.congr fun ⟨u, v⟩ => ?_
      dsimp only [eApp, Equiv.coe_fn_mk, Function.comp_apply]
      have hw : pnatWordWeight (Fin.append u v) = pnatWordWeight u * pnatWordWeight v := by
        unfold pnatWordWeight; rw [wordTotalSum_append, pow_add]
      rw [hw]
    have hiff_uv : ∀ (u : Fin a → ℕ+) (v : Fin b → ℕ+),
        wordResidue q (q ^ (a + b)) (Fin.append u v) = x ↔
        (wordResidue q (q ^ a) u = z ∧
         wordResidue q (q ^ b) v = (2 : ZMod (q ^ b)) ^ (wordTotalSum u) *
           (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u))) := by
      intro u v
      rw [← (projBlockEquiv q a b).apply_eq_iff_eq, hx_pair, Prod.mk.injEq]
      have hres_app := wordResidue_append (q := q) (N := q ^ (a + b)) hq_odd.pow u v
      have hproj_lhs : projHom q (Nat.le_add_right a b) (wordResidue q (q ^ (a + b)) (Fin.append u v)) =
          wordResidue q (q ^ a) u :=
        wordResidue_append_proj hq_odd u v
      have hdb_lhs : digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) (Fin.append u v)) =
          digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u) +
            (invTwo (q ^ b)) ^ (wordTotalSum u) * wordResidue q (q ^ b) v := by
        rw [hres_app, mul_assoc]
        have h1 := digitBlock_add (p := q) (M := a + b) (j := a) (d := b) le_rfl
          (wordResidue q (q ^ (a + b)) u)
          ((q : ZMod (q ^ (a + b))) ^ a * ((invTwo (q ^ (a + b))) ^ (wordTotalSum u) * wordResidue q (q ^ (a + b)) v))
        have hproj0 : projHom q (Nat.le_add_right a b)
            ((q : ZMod (q ^ (a + b))) ^ a * ((invTwo (q ^ (a + b))) ^ (wordTotalSum u) * wordResidue q (q ^ (a + b)) v)) = 0 := by
          rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
        have hcarry0 : blockCarry q a (projHom q (Nat.le_add_right a b) (wordResidue q (q ^ (a + b)) u)) 0 = 0 := by
          unfold blockCarry; rw [ZMod.val_zero, add_zero]; exact Nat.div_eq_of_lt (ZMod.val_lt _)
        set y := (invTwo (q ^ (a + b))) ^ (wordTotalSum u) * wordResidue q (q ^ (a + b)) v
        have hdb_y : digitBlock q (a + b) a b ((q : ZMod (q ^ (a + b))) ^ a * y) =
            (invTwo (q ^ b)) ^ (wordTotalSum u) * wordResidue q (q ^ b) v := by
          have hproj_y : projHom q (Nat.le_add_left b a) y =
              (invTwo (q ^ b)) ^ (wordTotalSum u) * wordResidue q (q ^ b) v := by
            dsimp only [y, projHom]
            rw [map_mul, map_pow, castHom_invTwo (Nat.pow_dvd_pow q (Nat.le_add_left b a)) hq_odd.pow hq_odd.pow,
                castHom_wordResidue (Nat.pow_dvd_pow q (Nat.le_add_left b a)) hq_odd.pow hq_odd.pow]
          rw [← hproj_y]
          have hdiv_y : y.val = (y.val / q ^ b) * q ^ b + y.val % q ^ b := (Nat.div_add_mod' y.val (q ^ b)).symm
          have hy_eq : (y.val : ZMod (q ^ (a + b))) = y := ZMod.natCast_zmod_val y
          have hkill : (q : ZMod (q ^ (a + b))) ^ a * (q : ZMod (q ^ (a + b))) ^ b = 0 := by
            rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
          have hprod_eq : (q : ZMod (q ^ (a + b))) ^ a * y = ((q ^ a * (y.val % q ^ b) : ℕ) : ZMod (q ^ (a + b))) := by
            conv_lhs => rw [← hy_eq, hdiv_y]
            push_cast
            calc (q : ZMod (q ^ (a + b))) ^ a *
                  (((y.val / q ^ b : ℕ) : ZMod (q ^ (a + b))) * (q : ZMod (q ^ (a + b))) ^ b +
                   ((y.val % q ^ b : ℕ) : ZMod (q ^ (a + b))))
                = ((y.val / q ^ b : ℕ) : ZMod (q ^ (a + b))) *
                    ((q : ZMod (q ^ (a + b))) ^ a * (q : ZMod (q ^ (a + b))) ^ b) +
                  (q : ZMod (q ^ (a + b))) ^ a * ((y.val % q ^ b : ℕ) : ZMod (q ^ (a + b))) := by ring
              _ = (q : ZMod (q ^ (a + b))) ^ a * ((y.val % q ^ b : ℕ) : ZMod (q ^ (a + b))) := by
                  rw [hkill, mul_zero, zero_add]
          rw [hprod_eq, digitBlock_natCast_eq le_rfl, Nat.mul_div_cancel_left _ (pow_pos hq_pos a),
              ← projHom_val (Nat.le_add_left b a) y, ZMod.natCast_zmod_val]
        rw [h1, hproj0, hcarry0, Nat.cast_zero, add_zero, hdb_y]
      change (projHom q (Nat.le_add_right a b) (wordResidue q (q ^ (a + b)) (Fin.append u v)) = z ∧
              digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) (Fin.append u v)) = w) ↔ _
      rw [hproj_lhs, hdb_lhs]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        have hsub : (invTwo (q ^ b)) ^ (wordTotalSum u) * wordResidue q (q ^ b) v =
            w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u) := eq_sub_of_add_eq' h
        rw [← hsub, ← mul_assoc, pow_two_mul_pow_invTwo hq_odd.pow, one_mul]
      · intro h
        rw [h, ← mul_assoc, pow_invTwo_mul_pow_two hq_odd.pow, one_mul, add_sub_cancel]
    have hinner : ∀ u : Fin a → ℕ+,
        (∑' v : Fin b → ℕ+, if wordResidue q (q ^ (a + b)) (Fin.append u v) = x then
            pnatWordWeight u * pnatWordWeight v else 0) = f u w := by
      intro u
      simp_rw [hiff_uv]
      dsimp only [f]
      by_cases hu : wordResidue q (q ^ a) u = z
      · rw [ite_eq_left hu, syrDist_apply, ← tsum_mul_left]
        refine tsum_congr fun v => by simp [hu]
      · rw [ite_eq_right hu]
        simp [hu]
    have htsum_eq : ∑' u : Fin a → ℕ+, f u w = syrDist q (a + b) x := by
      simp_rw [← hinner]
      have hsum_v : ∀ u : Fin a → ℕ+, Summable (fun v : Fin b → ℕ+ =>
          if wordResidue q (q ^ (a + b)) (Fin.append u v) = x then pnatWordWeight u * pnatWordWeight v else 0) := by
        intro u
        refine Summable.of_nonneg_of_le (fun v => by split_ifs; exact mul_nonneg (pnatWordWeight_nonneg u) (pnatWordWeight_nonneg v); exact le_rfl)
          (fun v => by split_ifs; exact le_rfl; exact mul_nonneg (pnatWordWeight_nonneg u) (pnatWordWeight_nonneg v))
          ((summable_pnatWordWeight b).mul_left (pnatWordWeight u))
      rw [← hsum_prod.tsum_prod' hsum_v, syrDist_apply, ← eApp.tsum_eq]
      refine tsum_congr fun ⟨u, v⟩ => ?_
      dsimp only [eApp, Equiv.coe_fn_mk, Function.comp_apply]
      have hw : pnatWordWeight (Fin.append u v) = pnatWordWeight u * pnatWordWeight v := by
        unfold pnatWordWeight; rw [wordTotalSum_append, pow_add]
      rw [hw]
    rw [← htsum_eq]
    have hs_f : Summable (fun u : Fin a → ℕ+ => f u w) := by
      refine Summable.of_nonneg_of_le (fun u => hf0 u w) (fun u => ?_) (summable_pnatWordWeight a)
      dsimp only [f]; split_ifs
      · exact mul_le_of_le_one_right (pnatWordWeight_nonneg u) ((syrDist q b).le_one _)
      · exact pnatWordWeight_nonneg u
    exact hs_f.hasSum
  have hnorm_u : ∀ u : Fin a → ℕ+,
      (∑ w : ZMod (q ^ b), (f u w) ^ k) ^ (1 / k) =
        (if wordResidue q (q ^ a) u = z then pnatWordWeight u else 0) * (momentZ q b k) ^ (1 / k) := by
    intro u
    dsimp only [f]
    by_cases hu : wordResidue q (q ^ a) u = z
    · simp_rw [ite_eq_left hu]
      have hbij : Function.Bijective (fun w : ZMod (q ^ b) =>
          (2 : ZMod (q ^ b)) ^ (wordTotalSum u) * (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u))) := by
        let inv_fn : ZMod (q ^ b) → ZMod (q ^ b) := fun y =>
          (invTwo (q ^ b)) ^ (wordTotalSum u) * y + digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u)
        refine Function.bijective_iff_has_inverse.mpr ⟨inv_fn, ?_, ?_⟩
        · intro w; dsimp only [inv_fn]
          rw [← mul_assoc, pow_invTwo_mul_pow_two hq_odd.pow, one_mul, sub_add_cancel]
        · intro y; dsimp only [inv_fn]
          rw [add_sub_cancel_right, ← mul_assoc, pow_two_mul_pow_invTwo hq_odd.pow, one_mul]
      have hsum_shift : ∑ w : ZMod (q ^ b),
          (syrDist q b ((2 : ZMod (q ^ b)) ^ (wordTotalSum u) *
            (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u)))) ^ k = momentZ q b k :=
        Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl
      have hmul : ∀ w : ZMod (q ^ b),
          (pnatWordWeight u * syrDist q b ((2 : ZMod (q ^ b)) ^ (wordTotalSum u) *
            (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u)))) ^ k =
          (pnatWordWeight u) ^ k * (syrDist q b ((2 : ZMod (q ^ b)) ^ (wordTotalSum u) *
            (w - digitBlock q (a + b) a b (wordResidue q (q ^ (a + b)) u)))) ^ k := fun w =>
        Real.mul_rpow (pnatWordWeight_nonneg u) ((syrDist q b).nonneg _)
      simp_rw [hmul, ← Finset.mul_sum, hsum_shift]
      rw [momentZ_eq_lkSum, Real.mul_rpow (Real.rpow_nonneg (pnatWordWeight_nonneg u) k) (lkSum_nonneg k (syrDist q b)),
          ← Real.rpow_mul (pnatWordWeight_nonneg u), mul_one_div_cancel hk0.ne', Real.rpow_one]
    · simp_rw [ite_eq_right hu]
      rw [zero_mul]
      simp only [Real.zero_rpow hk0.ne', Finset.sum_const_zero]
      rw [Real.zero_rpow (by positivity)]
  have hsum_lp : Summable (fun u : Fin a → ℕ+ => (∑ w : ZMod (q ^ b), (f u w) ^ k) ^ (1 / k)) := by
    simp_rw [hnorm_u]
    exact (summable_pnatWordWeight_ite a _).mul_right _
  have hmink := lp_tsum_le_tsum_lp f hf0 hk.le (fun w => (hhas w).summable) hsum_lp
  simp_rw [hnorm_u, tsum_mul_right, ← syrDist_apply] at hmink
  have heq_tsum : ∀ w : ZMod (q ^ b), ∑' u, f u w = syrDist q (a + b) ((projBlockEquiv q a b).symm (z, w)) :=
    fun w => (hhas w).tsum_eq
  simp_rw [heq_tsum] at hmink
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun w _ => Real.rpow_nonneg ((syrDist q (a + b)).nonneg _) k) _)
    hmink hk0.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun w _ => Real.rpow_nonneg ((syrDist q (a + b)).nonneg _) k),
      one_div_mul_cancel hk0.ne', Real.rpow_one] at hpow
  rw [momentZ_eq_lkSum] at hpow ⊢
  rw [Real.mul_rpow ((syrDist q a).nonneg z) (Real.rpow_nonneg (lkSum_nonneg k (syrDist q b)) _),
      ← Real.rpow_mul (lkSum_nonneg k (syrDist q b)), one_div_mul_cancel hk0.ne', Real.rpow_one] at hpow
  exact hpow

/-- Exact submultiplicativity of `projMomentZ q p r (a + b) hdiv k ≤ projMomentZ q p r a * projMomentZ q p r b`
for EVERY odd `q = u * p ^ r`, `Nat.Coprime u p`, `Odd p`, `k > 1`. -/
theorem lemma_proj_momentZ_submultiplicative {q u p r : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) (a b : ℕ) :
    projMomentZ q p r (a + b) hdiv k ≤ projMomentZ q p r a hdiv k * projMomentZ q p r b hdiv k := by
  have hk0 : 0 < k := by linarith
  have hpr_odd : Odd (p ^ r) := hp_odd.pow
  have hpr_pos : 0 < p ^ r := pow_pos (NeZero.pos p) r
  have : NeZero (p ^ r) := ⟨hpr_pos.ne'⟩
  have hreidx : projMomentZ q p r (a + b) hdiv k =
      ∑ z : ZMod ((p ^ r) ^ a), ∑ w : ZMod ((p ^ r) ^ b),
        (projSyrDist q p r (a + b) hdiv ((projBlockEquiv (p ^ r) a b).symm (z, w))) ^ k := by
    rw [projMomentZ_eq_lkSum, lkSum]
    trans ∑ qp : ZMod ((p ^ r) ^ a) × ZMod ((p ^ r) ^ b),
      (projSyrDist q p r (a + b) hdiv ((projBlockEquiv (p ^ r) a b).symm qp)) ^ k
    · exact (Fintype.sum_equiv (projBlockEquiv (p ^ r) a b).symm _ _ fun _ => rfl).symm
    · exact Fintype.sum_prod_type _
  rw [hreidx, projMomentZ_eq_lkSum, lkSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have hu_unit : IsUnit ((u : ZMod ((p ^ r) ^ b)) ^ a) := by
    have hcop_pr : Nat.Coprime u ((p ^ r) ^ b) := by
      rw [← pow_mul]; exact hcop.pow_right (r * b)
    exact ((ZMod.isUnit_iff_coprime u ((p ^ r) ^ b)).mpr hcop_pr).pow a
  obtain ⟨ua_unit, hua_unit⟩ := hu_unit
  let f : (Fin a → ℕ+) → ZMod ((p ^ r) ^ b) → ℝ := fun u_w w =>
    if wordResidue q ((p ^ r) ^ a) u_w = z then
      pnatWordWeight u_w * projSyrDist q p r b hdiv
        ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
          (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)))
    else 0
  have hf0 : ∀ u_w w, 0 ≤ f u_w w := fun u_w w => by
    dsimp only [f]; split_ifs
    · exact mul_nonneg (pnatWordWeight_nonneg u_w) ((projSyrDist q p r b hdiv).nonneg _)
    · exact le_rfl
  have hhas : ∀ w : ZMod ((p ^ r) ^ b), HasSum (fun u_w => f u_w w)
      (projSyrDist q p r (a + b) hdiv ((projBlockEquiv (p ^ r) a b).symm (z, w))) := by
    intro w
    set x := (projBlockEquiv (p ^ r) a b).symm (z, w)
    have hx_pair : projBlockEquiv (p ^ r) a b x = (z, w) := (projBlockEquiv (p ^ r) a b).apply_symm_apply (z, w)
    let eApp : (Fin a → ℕ+) × (Fin b → ℕ+) ≃ (Fin (a + b) → ℕ+) :=
      { toFun := fun ⟨u_w, v_w⟩ => Fin.append u_w v_w
        invFun := fun uv => (fun i => uv (Fin.castAdd b i), fun j => uv (Fin.natAdd a j))
        left_inv := fun ⟨u_w, v_w⟩ => Prod.ext (by ext i; simp [Fin.append_left]) (by ext j; simp [Fin.append_right])
        right_inv := fun uv => by funext i; refine Fin.addCases (fun t => by simp) (fun t => by simp) i }
    have hsum_prod : Summable (fun p_uv : (Fin a → ℕ+) × (Fin b → ℕ+) =>
        if wordResidue q ((p ^ r) ^ (a + b)) (Fin.append p_uv.1 p_uv.2) = x then
          pnatWordWeight p_uv.1 * pnatWordWeight p_uv.2 else 0) := by
      have h1 := eApp.summable_iff.mpr (summable_pnatWordWeight_ite (a + b)
        (fun uv => wordResidue q ((p ^ r) ^ (a + b)) uv = x))
      refine h1.congr fun ⟨u_w, v_w⟩ => ?_
      dsimp only [eApp, Equiv.coe_fn_mk, Function.comp_apply]
      have hw : pnatWordWeight (Fin.append u_w v_w) = pnatWordWeight u_w * pnatWordWeight v_w := by
        unfold pnatWordWeight; rw [wordTotalSum_append, pow_add]
      rw [hw]
    have hiff_uv : ∀ (u_w : Fin a → ℕ+) (v_w : Fin b → ℕ+),
        wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w) = x ↔
        (wordResidue q ((p ^ r) ^ a) u_w = z ∧
         wordResidue q ((p ^ r) ^ b) v_w =
           (↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
             (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w))) := by
      intro u_w v_w
      rw [← (projBlockEquiv (p ^ r) a b).apply_eq_iff_eq, hx_pair, Prod.mk.injEq]
      have hres_app := wordResidue_append (q := q) (N := (p ^ r) ^ (a + b)) hpr_odd.pow u_w v_w
      have hproj_lhs : projHom (p ^ r) (Nat.le_add_right a b) (wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w)) =
          wordResidue q ((p ^ r) ^ a) u_w := by
        unfold projHom
        rw [castHom_wordResidue (Nat.pow_dvd_pow (p ^ r) (Nat.le_add_right a b)) hpr_odd.pow hpr_odd.pow,
            wordResidue_append hpr_odd.pow]
        have hq0 : (q : ZMod ((p ^ r) ^ a)) ^ a = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact pow_dvd_pow_of_dvd hdiv a
        rw [hq0, zero_mul, zero_mul, add_zero]
      have hdb_lhs : digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w)) =
          digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w) +
            (ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
              wordResidue q ((p ^ r) ^ b) v_w) := by
        rw [hres_app]
        have hqpow : (q : ZMod ((p ^ r) ^ (a + b))) ^ a =
            ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * (u : ZMod ((p ^ r) ^ (a + b))) ^ a := by
          rw [hq, Nat.cast_mul, mul_pow]; ring
        rw [hqpow, mul_assoc, mul_assoc]
        set y := (u : ZMod ((p ^ r) ^ (a + b))) ^ a *
          ((invTwo ((p ^ r) ^ (a + b))) ^ (wordTotalSum u_w) * wordResidue q ((p ^ r) ^ (a + b)) v_w)
        have h1 := digitBlock_add (p := p ^ r) (M := a + b) (j := a) (d := b) le_rfl
          (wordResidue q ((p ^ r) ^ (a + b)) u_w) (((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * y)
        have hproj0 : projHom (p ^ r) (Nat.le_add_right a b)
            (((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * y) = 0 := by
          rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
        have hcarry0 : blockCarry (p ^ r) a (projHom (p ^ r) (Nat.le_add_right a b) (wordResidue q ((p ^ r) ^ (a + b)) u_w)) 0 = 0 := by
          unfold blockCarry; rw [ZMod.val_zero, add_zero]; exact Nat.div_eq_of_lt (ZMod.val_lt _)
        have hdb_y : digitBlock (p ^ r) (a + b) a b (((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * y) =
            (ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * wordResidue q ((p ^ r) ^ b) v_w) := by
          have hproj_y : projHom (p ^ r) (Nat.le_add_left b a) y =
              (ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * wordResidue q ((p ^ r) ^ b) v_w) := by
            dsimp only [y, projHom]
            rw [map_mul, map_pow, map_natCast, hua_unit, map_mul, map_pow,
                castHom_invTwo (Nat.pow_dvd_pow (p ^ r) (Nat.le_add_left b a)) hpr_odd.pow hpr_odd.pow,
                castHom_wordResidue (Nat.pow_dvd_pow (p ^ r) (Nat.le_add_left b a)) hpr_odd.pow hpr_odd.pow]
          rw [← hproj_y]
          have hdiv_y : y.val = (y.val / (p ^ r) ^ b) * (p ^ r) ^ b + y.val % (p ^ r) ^ b :=
            (Nat.div_add_mod' y.val ((p ^ r) ^ b)).symm
          have hy_eq : (y.val : ZMod ((p ^ r) ^ (a + b))) = y := ZMod.natCast_zmod_val y
          have hkill : ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ b = 0 := by
            rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_self]
          have hprod_eq : ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * y =
              (((p ^ r) ^ a * (y.val % (p ^ r) ^ b) : ℕ) : ZMod ((p ^ r) ^ (a + b))) := by
            conv_lhs => rw [← hy_eq, hdiv_y]
            have h1 : (((y.val / (p ^ r) ^ b) * (p ^ r) ^ b + y.val % (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) =
                ((y.val / (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) * ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ b +
                ((y.val % (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
            rw [h1]
            have h2 : ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a *
                  (((y.val / (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) * ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ b +
                   ((y.val % (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b)))) =
                ((y.val / (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) *
                    (((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ b) +
                  ((p ^ r : ℕ) : ZMod ((p ^ r) ^ (a + b))) ^ a * ((y.val % (p ^ r) ^ b : ℕ) : ZMod ((p ^ r) ^ (a + b))) := by ring
            rw [h2, hkill, mul_zero, zero_add, Nat.cast_mul, Nat.cast_pow]
            simp [Nat.cast_pow]
          rw [hprod_eq, digitBlock_natCast_eq le_rfl, Nat.mul_div_cancel_left _ (pow_pos hpr_pos a),
              ← projHom_val (Nat.le_add_left b a) y, ZMod.natCast_zmod_val]
        rw [h1, hproj0, hcarry0, Nat.cast_zero, add_zero, hdb_y]
      change (projHom (p ^ r) (Nat.le_add_right a b) (wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w)) = z ∧
              digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w)) = w) ↔ _
      rw [hproj_lhs, hdb_lhs]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        have hsub : (ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
            wordResidue q ((p ^ r) ^ b) v_w) =
            w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w) := eq_sub_of_add_eq' h
        rw [← hsub]
        calc wordResidue q ((p ^ r) ^ b) v_w
            = (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * (invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
                wordResidue q ((p ^ r) ^ b) v_w := by rw [pow_two_mul_pow_invTwo hpr_odd.pow, one_mul]
          _ = ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (ua_unit : ZMod ((p ^ r) ^ b))) *
                ((2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * (invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
                wordResidue q ((p ^ r) ^ b) v_w) := by rw [Units.inv_mul, one_mul]
          _ = (↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
                ((ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
                wordResidue q ((p ^ r) ^ b) v_w)) := by ring
      · intro h
        rw [h]
        have hcancel : (ua_unit : ZMod ((p ^ r) ^ b)) * ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
            ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
              (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)))) =
            w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w) := by
          calc _ = ((ua_unit : ZMod ((p ^ r) ^ b)) * (↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b))) *
                  ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w)) *
                  (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)) := by ring
            _ = w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w) := by
                rw [Units.mul_inv, pow_invTwo_mul_pow_two hpr_odd.pow, one_mul, one_mul]
        rw [hcancel, add_sub_cancel]
    have hinner : ∀ u_w : Fin a → ℕ+,
        (∑' v_w : Fin b → ℕ+, if wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w) = x then
            pnatWordWeight u_w * pnatWordWeight v_w else 0) = f u_w w := by
      intro u_w
      simp_rw [hiff_uv]
      dsimp only [f]
      by_cases hu : wordResidue q ((p ^ r) ^ a) u_w = z
      · rw [ite_eq_left hu, projSyrDist_apply hq_odd hdiv, ← tsum_mul_left]
        refine tsum_congr fun v_w => by simp [hu]
      · rw [ite_eq_right hu]; simp [hu]
    have htsum_eq : ∑' u_w : Fin a → ℕ+, f u_w w = projSyrDist q p r (a + b) hdiv x := by
      simp_rw [← hinner]
      have hsum_v : ∀ u_w : Fin a → ℕ+, Summable (fun v_w : Fin b → ℕ+ =>
          if wordResidue q ((p ^ r) ^ (a + b)) (Fin.append u_w v_w) = x then pnatWordWeight u_w * pnatWordWeight v_w else 0) := by
        intro u_w
        refine Summable.of_nonneg_of_le (fun v_w => by split_ifs; exact mul_nonneg (pnatWordWeight_nonneg u_w) (pnatWordWeight_nonneg v_w); exact le_rfl)
          (fun v_w => by split_ifs; exact le_rfl; exact mul_nonneg (pnatWordWeight_nonneg u_w) (pnatWordWeight_nonneg v_w))
          ((summable_pnatWordWeight b).mul_left (pnatWordWeight u_w))
      rw [← hsum_prod.tsum_prod' hsum_v, projSyrDist_apply hq_odd hdiv, ← eApp.tsum_eq]
      refine tsum_congr fun ⟨u_w, v_w⟩ => ?_
      dsimp only [eApp, Equiv.coe_fn_mk, Function.comp_apply]
      have hw : pnatWordWeight (Fin.append u_w v_w) = pnatWordWeight u_w * pnatWordWeight v_w := by
        unfold pnatWordWeight; rw [wordTotalSum_append, pow_add]
      rw [hw]
    rw [← htsum_eq]
    have hs_f : Summable (fun u_w : Fin a → ℕ+ => f u_w w) := by
      refine Summable.of_nonneg_of_le (fun u_w => hf0 u_w w) (fun u_w => ?_) (summable_pnatWordWeight a)
      dsimp only [f]; split_ifs
      · exact mul_le_of_le_one_right (pnatWordWeight_nonneg u_w) ((projSyrDist q p r b hdiv).le_one _)
      · exact pnatWordWeight_nonneg u_w
    exact hs_f.hasSum
  have hnorm_u : ∀ u_w : Fin a → ℕ+,
      (∑ w : ZMod ((p ^ r) ^ b), (f u_w w) ^ k) ^ (1 / k) =
        (if wordResidue q ((p ^ r) ^ a) u_w = z then pnatWordWeight u_w else 0) *
          (projMomentZ q p r b hdiv k) ^ (1 / k) := by
    intro u_w
    dsimp only [f]
    by_cases hu : wordResidue q ((p ^ r) ^ a) u_w = z
    · simp_rw [ite_eq_left hu]
      have hbij : Function.Bijective (fun w : ZMod ((p ^ r) ^ b) =>
          (↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
            (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w))) := by
        let inv_fn : ZMod ((p ^ r) ^ b) → ZMod ((p ^ r) ^ b) := fun y =>
          (ua_unit : ZMod ((p ^ r) ^ b)) * (invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * y +
            digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)
        refine Function.bijective_iff_has_inverse.mpr ⟨inv_fn, ?_, ?_⟩
        · intro w; dsimp only [inv_fn]
          have h1 : (ua_unit : ZMod ((p ^ r) ^ b)) * (invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
              ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
                (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w))) =
              w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w) := by
            calc _ = ((ua_unit : ZMod ((p ^ r) ^ b)) * (↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b))) *
                    ((invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w)) *
                    (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)) := by ring
              _ = _ := by rw [Units.mul_inv, pow_invTwo_mul_pow_two hpr_odd.pow, one_mul, one_mul]
          rw [h1, sub_add_cancel]
        · intro y; dsimp only [inv_fn]
          rw [add_sub_cancel_right]
          calc _ = ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (ua_unit : ZMod ((p ^ r) ^ b))) *
                  ((2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) * (invTwo ((p ^ r) ^ b)) ^ (wordTotalSum u_w)) * y := by ring
            _ = y := by rw [Units.inv_mul, pow_two_mul_pow_invTwo hpr_odd.pow, one_mul, one_mul]
      have hsum_shift : ∑ w : ZMod ((p ^ r) ^ b),
          (projSyrDist q p r b hdiv ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
            (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)))) ^ k =
          projMomentZ q p r b hdiv k :=
        Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ => rfl
      have hmul : ∀ w : ZMod ((p ^ r) ^ b),
          (pnatWordWeight u_w * projSyrDist q p r b hdiv
            ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
              (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)))) ^ k =
          (pnatWordWeight u_w) ^ k * (projSyrDist q p r b hdiv
            ((↑ua_unit⁻¹ : ZMod ((p ^ r) ^ b)) * (2 : ZMod ((p ^ r) ^ b)) ^ (wordTotalSum u_w) *
              (w - digitBlock (p ^ r) (a + b) a b (wordResidue q ((p ^ r) ^ (a + b)) u_w)))) ^ k := fun w =>
        Real.mul_rpow (pnatWordWeight_nonneg u_w) ((projSyrDist q p r b hdiv).nonneg _)
      simp_rw [hmul, ← Finset.mul_sum, hsum_shift]
      rw [projMomentZ_eq_lkSum,
          Real.mul_rpow (Real.rpow_nonneg (pnatWordWeight_nonneg u_w) k) (lkSum_nonneg k (projSyrDist q p r b hdiv)),
          ← Real.rpow_mul (pnatWordWeight_nonneg u_w), mul_one_div_cancel hk0.ne', Real.rpow_one]
    · simp_rw [ite_eq_right hu]
      rw [zero_mul]
      simp only [Real.zero_rpow hk0.ne', Finset.sum_const_zero]
      rw [Real.zero_rpow (by positivity)]
  have hsum_lp : Summable (fun u_w : Fin a → ℕ+ => (∑ w : ZMod ((p ^ r) ^ b), (f u_w w) ^ k) ^ (1 / k)) := by
    simp_rw [hnorm_u]
    exact (summable_pnatWordWeight_ite a _).mul_right _
  have hmink := lp_tsum_le_tsum_lp f hf0 hk.le (fun w => (hhas w).summable) hsum_lp
  simp_rw [hnorm_u, tsum_mul_right, ← projSyrDist_apply hq_odd hdiv] at hmink
  have heq_tsum : ∀ w : ZMod ((p ^ r) ^ b), ∑' u_w, f u_w w =
      projSyrDist q p r (a + b) hdiv ((projBlockEquiv (p ^ r) a b).symm (z, w)) :=
    fun w => (hhas w).tsum_eq
  simp_rw [heq_tsum] at hmink
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun w _ => Real.rpow_nonneg ((projSyrDist q p r (a + b) hdiv).nonneg _) k) _)
    hmink hk0.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun w _ => Real.rpow_nonneg ((projSyrDist q p r (a + b) hdiv).nonneg _) k),
      one_div_mul_cancel hk0.ne', Real.rpow_one] at hpow
  rw [projMomentZ_eq_lkSum] at hpow ⊢
  rw [Real.mul_rpow ((projSyrDist q p r a hdiv).nonneg z) (Real.rpow_nonneg (lkSum_nonneg k (projSyrDist q p r b hdiv)) _),
      ← Real.rpow_mul (lkSum_nonneg k (projSyrDist q p r b hdiv)), one_div_mul_cancel hk0.ne', Real.rpow_one] at hpow
  exact hpow

/-- Universal lower bound `momentZ q m k ≥ max ((q^m) ^ (-(k - 1))) (((2^k - 1)^m)⁻¹)`. -/
lemma momentZ_ge_max {q m : ℕ} [NeZero q] {k : ℝ} (hk : 1 < k) :
    max (((q : ℝ) ^ m) ^ (-(k - 1))) ((((2 : ℝ) ^ k - 1) ^ m)⁻¹) ≤ momentZ q m k := by
  have hk0 : 0 < k := by linarith
  refine max_le ?_ ?_
  · have h := lkSum_ge_card_inv_rpow hk (syrDist q m)
    rwa [ZMod.card, Nat.cast_pow] at h
  · -- Superadditivity `∑_{u} (pnatWordWeight u)^k ≤ momentZ q m k`
    have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk0
    have h2k_gt2 : (2 : ℝ) < (2 : ℝ) ^ k := by
      simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk
    set t : ℝ := (2 : ℝ) ^ (1 - k)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      dsimp only [t]
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : 1 - k < 0)
    have ht2 : t < 2 := by linarith
    have hrpow_w : ∀ u : Fin m → ℕ+, (pnatWordWeight u) ^ k = pnatWordWeight u * t ^ (wordTotalSum u) := by
      intro u
      unfold pnatWordWeight
      dsimp only [t]
      have h2inv : (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      rw [h2inv, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - k)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hsum_val : ∑' u : Fin m → ℕ+, (pnatWordWeight u) ^ k = (((2 : ℝ) ^ k - 1) ^ m)⁻¹ := by
      simp_rw [hrpow_w]
      rw [pnatWordWeight_mgf ht0 ht2]
      have hfrac : t / (2 - t) = ((2 : ℝ) ^ k - 1)⁻¹ := by
        dsimp only [t]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := (by linarith)
        have h2k1_ne : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
        have h21k : (2 : ℝ) ^ (1 - k) = 2 / (2 : ℝ) ^ k := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [h21k]
        field_simp [h2k_ne, h2k1_ne]
      rw [hfrac, inv_pow]
    rw [← hsum_val]
    have hsum_all : Summable (fun u : Fin m → ℕ+ => (pnatWordWeight u) ^ k) := by
      simp_rw [hrpow_w]; exact summable_pnatWordWeight_mul_pow ht0 ht2
    -- Compare via finite partial sums
    have hfin : ∀ F : Finset (Fin m → ℕ+), ∑ u ∈ F, (pnatWordWeight u) ^ k ≤ momentZ q m k := by
      intro F
      have hsplit : ∑ u ∈ F, (pnatWordWeight u) ^ k =
          ∑ x : ZMod (q ^ m), ∑ u ∈ F.filter (fun u => wordResidue q (q ^ m) u = x), (pnatWordWeight u) ^ k := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [hsplit, momentZ]
      refine Finset.sum_le_sum fun x _ => ?_
      refine le_trans (sum_rpow_le_rpow_sum _ (fun u => pnatWordWeight u) (fun u _ => pnatWordWeight_nonneg u) hk.le) ?_
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun u _ => pnatWordWeight_nonneg u) ?_ hk0.le
      rw [Finset.sum_filter, syrDist_apply]
      exact (summable_pnatWordWeight_ite m (fun u => wordResidue q (q ^ m) u = x)).sum_le_tsum F
        (fun u _ => by split_ifs; exact pnatWordWeight_nonneg u; exact le_rfl)
    exact le_of_tendsto hsum_all.hasSum (Filter.Eventually.of_forall hfin)

/-- Universal lower bound on `projMomentZ q p r m hdiv k` (`k > 1`). -/
lemma projMomentZ_ge_max {q p r m : ℕ} [NeZero q] [NeZero p]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) :
    max ((((p ^ r : ℕ) : ℝ) ^ m) ^ (-(k - 1))) ((((2 : ℝ) ^ k - 1) ^ m)⁻¹) ≤ projMomentZ q p r m hdiv k := by
  refine max_le ?_ ?_
  · have h := lkSum_ge_card_inv_rpow hk (projSyrDist q p r m hdiv)
    rwa [ZMod.card, Nat.cast_pow] at h
  · by_cases hm0 : m = 0
    · subst hm0
      have : Subsingleton (ZMod ((p ^ r) ^ 0)) := by rw [pow_zero]; infer_instance
      have h1 : projMomentZ q p r 0 hdiv k = 1 := by
        rw [projMomentZ_eq_lkSum]
        have hle := lkSum_le_one hk.le (projSyrDist q p r 0 hdiv)
        have hge := lkSum_ge_card_inv_rpow hk (projSyrDist q p r 0 hdiv)
        have hcard1 : Fintype.card (ZMod ((p ^ r) ^ 0)) = 1 := by simp
        rw [hcard1, Nat.cast_one, Real.one_rpow] at hge
        linarith
      simp [h1]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      exact le_trans (le_trans (le_max_right _ _) (momentZ_ge_max hk))
        (corollary_Lk_prime_projection_inequality hq_odd hq3 hdiv hm1 hk)

/-! ### Section 2.2: Exact Bottom-Up `d`-Block Regularization & 4-Line Backward Induction -/

/-- Children of `y : ZMod (p ^ a)` inside `X ⊆ ZMod (p ^ M)` at level `b` (`a ≤ b ≤ M`). -/
def childrenAt (p M : ℕ) [NeZero p] {a b : ℕ} (hab : a ≤ b) (hbM : b ≤ M)
    (X : Finset (ZMod (p ^ M))) (y : ZMod (p ^ a)) : Finset (ZMod (p ^ b)) :=
  (X.image (projHom p hbM)).filter (fun w => projHom p hab w = y)

lemma card_childrenAt_le_pow {p M a b : ℕ} [NeZero p] (hp_pos : 0 < p)
    (hab : a ≤ b) (hbM : b ≤ M) (X : Finset (ZMod (p ^ M))) (y : ZMod (p ^ a)) :
    (childrenAt p M hab hbM X y).card ≤ p ^ (b - a) := by
  unfold childrenAt
  refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) ?_
  let e : ZMod (p ^ (b - a)) → ZMod (p ^ b) := fun t =>
    ((y.val + p ^ a * t.val : ℕ) : ZMod (p ^ b))
  have hsub : Finset.univ.filter (fun w : ZMod (p ^ b) => projHom p hab w = y) ⊆ Finset.univ.image e := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hmod : w.val % p ^ a = y.val := by
      have := congrArg ZMod.val hw.2
      rwa [projHom_val] at this
    have hdiv : w.val = y.val + p ^ a * (w.val / p ^ a) := by
      have := Nat.mod_add_div w.val (p ^ a); omega
    have hpow : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    have hq_lt : w.val / p ^ a < p ^ (b - a) := by
      have hlt : w.val < p ^ a * p ^ (b - a) := by rw [← hpow]; exact ZMod.val_lt w
      exact (Nat.div_lt_iff_lt_mul (pow_pos hp_pos a)).mpr (by rw [mul_comm]; exact hlt)
    refine Finset.mem_image.mpr ⟨((w.val / p ^ a : ℕ) : ZMod (p ^ (b - a))), Finset.mem_univ _, ?_⟩
    dsimp only [e]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, ← hdiv, ZMod.natCast_zmod_val]
  calc (Finset.univ.filter (fun w : ZMod (p ^ b) => projHom p hab w = y)).card
      ≤ (Finset.univ.image e).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod (p ^ (b - a)))).card := Finset.card_image_le
    _ = p ^ (b - a) := by rw [Finset.card_univ, ZMod.card]

lemma childrenAt_nonempty_iff {p M a b : ℕ} [NeZero p]
    (hab : a ≤ b) (hbM : b ≤ M) (X : Finset (ZMod (p ^ M))) (y : ZMod (p ^ a)) :
    (childrenAt p M hab hbM X y).Nonempty ↔ y ∈ X.image (projHom p (le_trans hab hbM)) := by
  unfold childrenAt
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, (projHom_comp p hab hbM x).symm.trans hy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨projHom p hbM x, ⟨x, hx, rfl⟩, projHom_comp p hab hbM x⟩

lemma childrenAt_filter_above {p M a b c : ℕ} [NeZero p]
    (hca : c ≤ a) (hab : a ≤ b) (hbM : b ≤ M)
    (X : Finset (ZMod (p ^ M))) (P : ZMod (p ^ c) → Prop) [DecidablePred P]
    {y : ZMod (p ^ a)} (hy : P (projHom p hca y)) :
    childrenAt p M hab hbM (X.filter (fun x => P (projHom p (le_trans hca (le_trans hab hbM)) x))) y =
      childrenAt p M hab hbM X y := by
  ext w
  simp only [childrenAt, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, ⟨hx, _⟩, rfl⟩, hw⟩; exact ⟨⟨x, hx, rfl⟩, hw⟩
  · rintro ⟨⟨x, hx, rfl⟩, hw⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, hw⟩
    have hcomp : projHom p (le_trans hca (le_trans hab hbM)) x = projHom p hca y := by
      rw [← hw, projHom_comp p hab hbM x, projHom_comp p hca (le_trans hab hbM) x]
    rwa [hcomp]

/-- First branching offset `j_s(y) ∈ {0, ..., d}` of a node `y : ZMod (p ^ (s * d))` in `H`. -/
def firstBranch (p M s d : ℕ) [NeZero p] (hd : 1 ≤ d) (hs : (s + 1) * d ≤ M)
    (H : Finset (ZMod (p ^ M))) (y : ZMod (p ^ (s * d))) : ℕ :=
  let S := (Finset.range d).filter (fun j =>
    2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (min j (d - 1) + 1))
      (le_trans (Nat.add_le_add_left (by omega : min j (d - 1) + 1 ≤ d) (s * d))
        (by rw [add_mul, one_mul] at hs; exact hs)) H y).card)
  if h : S.Nonempty then S.min' h else d

lemma firstBranch_le {p M s d : ℕ} [NeZero p] (hd : 1 ≤ d) (hs : (s + 1) * d ≤ M)
    (H : Finset (ZMod (p ^ M))) (y : ZMod (p ^ (s * d))) :
    firstBranch p M s d hd hs H y ≤ d := by
  dsimp only [firstBranch]
  split_ifs with h
  · exact le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  · exact le_rfl

lemma firstBranch_congr {p M s d : ℕ} [NeZero p] (hd : 1 ≤ d) (hs1 hs2 : (s + 1) * d ≤ M)
    (H₁ H₂ : Finset (ZMod (p ^ M))) (y : ZMod (p ^ (s * d)))
    (hch : ∀ {b_lvl : ℕ} (h1 : s * d ≤ b_lvl) (h2 : b_lvl ≤ M),
      childrenAt p M h1 h2 H₁ y = childrenAt p M h1 h2 H₂ y) :
    firstBranch p M s d hd hs1 H₁ y = firstBranch p M s d hd hs2 H₂ y := by
  dsimp only [firstBranch]
  have hS : (Finset.range d).filter (fun j =>
      2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (min j (d - 1) + 1))
        (le_trans (Nat.add_le_add_left (by omega : min j (d - 1) + 1 ≤ d) (s * d))
          (by rw [add_mul, one_mul] at hs1; exact hs1)) H₁ y).card) =
      (Finset.range d).filter (fun j =>
      2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (min j (d - 1) + 1))
        (le_trans (Nat.add_le_add_left (by omega : min j (d - 1) + 1 ≤ d) (s * d))
          (by rw [add_mul, one_mul] at hs2; exact hs2)) H₂ y).card) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ => ?_
    rw [hch]
  simp only [hS]

lemma childrenAt_card_congr_right {p M a b₁ b₂ : ℕ} [NeZero p]
    (hEq : b₁ = b₂) (h1 : a ≤ b₁) (h2 : b₁ ≤ M) (h1' : a ≤ b₂) (h2' : b₂ ≤ M)
    (X : Finset (ZMod (p ^ M))) (y : ZMod (p ^ a)) :
    (childrenAt p M h1 h2 X y).card = (childrenAt p M h1' h2' X y).card := by
  subst hEq; rfl

lemma firstBranch_spec {p M s d : ℕ} [NeZero p] (hd : 1 ≤ d) (hs : (s + 1) * d ≤ M)
    (H : Finset (ZMod (p ^ M))) {y : ZMod (p ^ (s * d))}
    (hy : y ∈ H.image (projHom p (le_trans (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs)))
    {j : ℕ} (hj_eq : firstBranch p M s d hd hs H y = j) :
    (childrenAt p M (by omega : s * d ≤ s * d + j)
      (by have hj_le : j ≤ d := hj_eq ▸ firstBranch_le hd hs H y; rw [add_mul, one_mul] at hs; omega) H y).card = 1 ∧
    (∀ hj : j < d,
      2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (j + 1))
        (by rw [add_mul, one_mul] at hs; omega) H y).card) := by
  have hj_le : j ≤ d := hj_eq ▸ firstBranch_le hd hs H y
  set S := (Finset.range d).filter (fun j' =>
    2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (min j' (d - 1) + 1))
      (le_trans (Nat.add_le_add_left (by omega : min j' (d - 1) + 1 ≤ d) (s * d))
        (by rw [add_mul, one_mul] at hs; exact hs)) H y).card)
  have h1_le : 1 ≤ (childrenAt p M (by omega : s * d ≤ s * d + j)
      (by rw [add_mul, one_mul] at hs; omega) H y).card := by
    rw [Finset.one_le_card, childrenAt_nonempty_iff]
    exact hy
  have h_le_1 : (childrenAt p M (by omega : s * d ≤ s * d + j)
      (by rw [add_mul, one_mul] at hs; omega) H y).card ≤ 1 := by
    by_cases hj0 : j = 0
    · have hsub : childrenAt p M (by omega : s * d ≤ s * d + j)
          (by rw [add_mul, one_mul] at hs; omega) H y ⊆
          {zmodRingEquivOfEq (congrArg (p ^ ·) (by omega : s * d = s * d + j)) y} := by
        intro w hw
        rw [childrenAt, Finset.mem_filter] at hw
        rw [Finset.mem_singleton]
        have hEq : zmodRingEquivOfEq (congrArg (p ^ ·) (by omega : s * d = s * d + j))
            (projHom p (by omega : s * d ≤ s * d + j) w) = w := by
          conv_lhs => rw [← ZMod.natCast_zmod_val w, map_natCast, map_natCast, ZMod.natCast_zmod_val]
        rw [← hEq, hw.2]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · set j' := j - 1
      have hj'_lt : j' < d := by omega
      have hj'_eq : j = j' + 1 := by omega
      have hmin_j' : min j' (d - 1) = j' := Nat.min_eq_left (by omega)
      have hnot : j' ∉ S := by
        have hdef : (if h : S.Nonempty then S.min' h else d) = j := hj_eq
        split_ifs at hdef with hS
        · intro hmem
          have hmin := Finset.min'_le S j' hmem
          omega
        · intro hmem; exact hS ⟨j', hmem⟩
      have hlt2 : ¬ (2 ≤ (childrenAt p M (by omega : s * d ≤ s * d + (min j' (d - 1) + 1))
          (le_trans (by rw [add_mul, one_mul]; omega) hs) H y).card) := by
        intro h2; apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'_lt, h2⟩
      have hcard_same := childrenAt_card_congr_right (p := p) (M := M) (a := s * d)
        (show s * d + j = s * d + (min j' (d - 1) + 1) by omega)
        (by omega) (by rw [add_mul, one_mul] at hs; omega)
        (by omega) (by rw [add_mul, one_mul] at hs; omega) H y
      omega
  refine ⟨by omega, fun hj => ?_⟩
  have hS_ne : S.Nonempty := by
    by_contra hSe
    have hdef : (if h : S.Nonempty then S.min' h else d) = j := hj_eq
    rw [dite_eq_right hSe] at hdef
    omega
  have hj_mem : j ∈ S := by
    have hdef : (if h : S.Nonempty then S.min' h else d) = j := hj_eq
    rw [dite_eq_left hS_ne] at hdef
    rw [← hdef]; exact Finset.min'_mem S hS_ne
  have h2 := (Finset.mem_filter.mp hj_mem).2
  have hcard_same := childrenAt_card_congr_right (p := p) (M := M) (a := s * d)
    (show s * d + (min j (d - 1) + 1) = s * d + (j + 1) by omega)
    (by omega) (by rw [add_mul, one_mul] at hs; omega)
    (by omega) (by rw [add_mul, one_mul] at hs; omega) H y
  rwa [hcard_same] at h2

/-- **Step 1 of Lemma 1.5 (`regularize_H_bottom_up`):**
Bottom-up `d`-block regularization of `H ⊆ ZMod (p ^ (R * d))`. -/
private lemma regularize_H_bottom_up {p d R : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hd : 1 ≤ d)
    (H : Finset (ZMod (p ^ (R * d)))) (hH : H.Nonempty) :
    let B_d := Nat.log 2 (p ^ d) + 1
    let L_d := (d + 1) * B_d
    ∃ (H'' : Finset (ZMod (p ^ (R * d)))) (j : Fin R → ℕ),
      H'' ⊆ H ∧ H''.Nonempty ∧
      (∀ s : Fin R, j s ≤ d) ∧
      H.card ≤ (2 * L_d) ^ R * p ^ (∑ s : Fin R, (d - j s)) ∧
      (∀ (s : Fin R) (hj_s : j s ≤ d) (y : ZMod (p ^ (s.1 * d))),
        y ∈ H''.image (projHom p (Nat.mul_le_mul_right d s.2.le)) →
        (childrenAt p (R * d) (by omega : s.1 * d ≤ s.1 * d + j s)
          (add_mul_le_mul_of_lt s.2 hj_s) H'' y).card = 1 ∧
        (∀ hj : j s < d,
          2 ≤ (childrenAt p (R * d) (by omega : s.1 * d ≤ s.1 * d + (j s + 1))
            (add_mul_le_mul_of_lt s.2 hj) H'' y).card)) := by
  classical
  dsimp only
  let M := R * d
  set B_d := Nat.log 2 (p ^ d) + 1
  set L_d := (d + 1) * B_d
  have hp_pos : 0 < p := hp.pos
  -- Induct on `t ≤ R`, regularizing blocks `s ∈ [R - t, R)`
  have hind : ∀ t : ℕ, t ≤ R →
      ∃ (Ht : Finset (ZMod (p ^ M))) (j_fn : ℕ → ℕ) (K_fn : ℕ → ℕ),
        Ht ⊆ H ∧ Ht.Nonempty ∧
        H.card ≤ L_d ^ t * Ht.card ∧
        (∀ s, R - t ≤ s → s < R →
          j_fn s ≤ d ∧ 1 ≤ K_fn s ∧
          ∀ (hs_le : (s + 1) * d ≤ M) (y : ZMod (p ^ (s * d))),
            y ∈ Ht.image (projHom p (le_trans (by rw [add_mul, one_mul]; omega) hs_le)) →
            firstBranch p M s d hd hs_le Ht y = j_fn s ∧
            K_fn s ≤ (childrenAt p M (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs_le Ht y).card ∧
            (childrenAt p M (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs_le Ht y).card < 2 * K_fn s) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨H, fun _ => 0, fun _ => 1, Finset.Subset.refl _, hH, by simp, fun s h1 h2 => by omega⟩
    | succ t ih =>
      intro ht1
      obtain ⟨Ht, j_fn, K_fn, hHt_sub, hHt_ne, hHt_card, hHt_reg⟩ := ih (Nat.le_of_succ_le ht1)
      set s₀ := R - (t + 1)
      have hs₀_lt : s₀ < R := by omega
      have hs₀_le : (s₀ + 1) * d ≤ M := by dsimp only [M]; nlinarith
      have hs₀_d : s₀ * d ≤ M := le_trans (by rw [add_mul, one_mul]; omega) hs₀_le
      -- Bucket each `x ∈ Ht` by `(firstBranch (proj x), Nat.log 2 |childrenAt (proj x)|)` in `Fin (d + 1) × Fin B_d`
      let bucketOf : ZMod (p ^ (s₀ * d)) → Fin (d + 1) × Fin B_d := fun y =>
        let jb := firstBranch p M s₀ d hd hs₀_le Ht y
        let cb := (childrenAt p M (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs₀_le Ht y).card
        (⟨jb, Nat.lt_succ_of_le (firstBranch_le hd hs₀_le Ht y)⟩,
         ⟨Nat.log 2 cb, by
           have hcb_le : cb ≤ p ^ d := by
             have h1 := card_childrenAt_le_pow hp_pos (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs₀_le Ht y
             have hsub : (s₀ + 1) * d - s₀ * d = d := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
             rwa [hsub] at h1
           have hlog_le : Nat.log 2 cb ≤ Nat.log 2 (p ^ d) := Nat.log_mono_right hcb_le
           omega⟩)
      let slice : Fin (d + 1) × Fin B_d → Finset (ZMod (p ^ M)) := fun b =>
        Ht.filter (fun x => bucketOf (projHom p hs₀_d x) = b)
      have hcard_sum : Ht.card = ∑ b : Fin (d + 1) × Fin B_d, (slice b).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun x => bucketOf (projHom p hs₀_d x)) (s := Ht) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have huniv_ne : (Finset.univ : Finset (Fin (d + 1) × Fin B_d)).Nonempty :=
        ⟨(⟨0, Nat.succ_pos d⟩, ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
      obtain ⟨b_star, _, hb_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1) × Fin B_d))
        (fun b => (slice b).card) huniv_ne
      set Hnext := slice b_star
      have hcard_le_Ld : Ht.card ≤ L_d * Hnext.card := by
        calc Ht.card = ∑ b : Fin (d + 1) × Fin B_d, (slice b).card := hcard_sum
          _ ≤ ∑ _b : Fin (d + 1) × Fin B_d, Hnext.card := Finset.sum_le_sum fun b _ => hb_max b (Finset.mem_univ b)
          _ = L_d * Hnext.card := by simp [Finset.sum_const, Fintype.card_prod, L_d]
      have hHnext_ne : Hnext.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hE; rw [hE, Finset.card_empty, mul_zero] at hcard_le_Ld
        exact absurd hcard_le_Ld (not_le_of_gt hHt_ne.card_pos)
      have hHnext_sub : Hnext ⊆ Ht := Finset.filter_subset _ _
      let j_new : ℕ → ℕ := fun s => if s = s₀ then b_star.1.1 else j_fn s
      let K_new : ℕ → ℕ := fun s => if s = s₀ then 2 ^ b_star.2.1 else K_fn s
      refine ⟨Hnext, j_new, K_new, Finset.Subset.trans hHnext_sub hHt_sub, hHnext_ne, ?_, ?_⟩
      · calc H.card ≤ L_d ^ t * Ht.card := hHt_card
          _ ≤ L_d ^ t * (L_d * Hnext.card) := Nat.mul_le_mul_left _ hcard_le_Ld
          _ = L_d ^ (t + 1) * Hnext.card := by rw [pow_succ]; ring
      · intro s hs_lo hs_hi
        by_cases hs_eq : s = s₀
        · subst hs_eq
          refine ⟨by simp [j_new, Nat.le_of_lt_succ b_star.1.2], by simp [K_new, Nat.one_le_two_pow], fun hs_le' y hy => ?_⟩
          have hy_b : bucketOf y = b_star := by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          have hch_same : ∀ {b_lvl : ℕ} (h1 : s₀ * d ≤ b_lvl) (h2 : b_lvl ≤ M),
              childrenAt p M h1 h2 Hnext y = childrenAt p M h1 h2 Ht y := fun {b_lvl} h1 h2 =>
            childrenAt_filter_above le_rfl h1 h2 Ht (fun z => bucketOf z = b_star) (by
              have : projHom p le_rfl y = y := by
                conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_zmod_val]
              rwa [this])
          have hfb_eq : firstBranch p M s₀ d hd hs_le' Hnext y = firstBranch p M s₀ d hd hs₀_le Ht y :=
            firstBranch_congr hd hs_le' hs₀_le Hnext Ht y hch_same
          have hj_eq : firstBranch p M s₀ d hd hs_le' Hnext y = b_star.1.1 := by
            rw [hfb_eq]
            exact congrArg (fun q : Fin (d + 1) × Fin B_d => q.1.1) hy_b
          have hcb_pos : (childrenAt p M (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs₀_le Ht y).card ≠ 0 := by
            rw [← Nat.pos_iff_ne_zero, Finset.card_pos, childrenAt_nonempty_iff]
            exact Finset.image_subset_image hHnext_sub hy
          have hlog_eq : Nat.log 2 (childrenAt p M (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs₀_le Ht y).card = b_star.2.1 :=
            congrArg (fun q : Fin (d + 1) × Fin B_d => q.2.1) hy_b
          have hch_eq := hch_same (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs_le'
          refine ⟨by simp [j_new, hj_eq], ?_, ?_⟩
          · simp only [K_new, ↓reduceIte]
            rw [hch_eq, ← hlog_eq]
            exact Nat.pow_log_le_self 2 hcb_pos
          · simp only [K_new, ↓reduceIte]
            rw [hch_eq, ← hlog_eq]
            have hlt_pow := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
              (childrenAt p M (by rw [add_mul, one_mul]; omega : s₀ * d ≤ (s₀ + 1) * d) hs₀_le Ht y).card
            rw [pow_succ] at hlt_pow
            linarith
        · have hs_gt : R - t ≤ s := by omega
          obtain ⟨hj_le', hK_pos', hreg'⟩ := hHt_reg s hs_gt hs_hi
          refine ⟨by simp [j_new, hs_eq, hj_le'], by simp [K_new, hs_eq, hK_pos'], fun hs_le' y hy => ?_⟩
          have hy_Ht : y ∈ Ht.image (projHom p (le_trans (by rw [add_mul, one_mul]; omega) hs_le')) :=
            Finset.image_subset_image hHnext_sub hy
          have hy_b : bucketOf (projHom p (by nlinarith : s₀ * d ≤ s * d) y) = b_star := by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rw [projHom_comp]
            exact (Finset.mem_filter.mp hx).2
          have hch_same : ∀ {b_lvl : ℕ} (h1 : s * d ≤ b_lvl) (h2 : b_lvl ≤ M),
              childrenAt p M h1 h2 Hnext y = childrenAt p M h1 h2 Ht y := fun {b_lvl} h1 h2 =>
            childrenAt_filter_above (by nlinarith : s₀ * d ≤ s * d) h1 h2 Ht (fun z => bucketOf z = b_star) hy_b
          have hfb_eq : firstBranch p M s d hd hs_le' Hnext y = firstBranch p M s d hd hs_le' Ht y :=
            firstBranch_congr hd hs_le' hs_le' Hnext Ht y hch_same
          obtain ⟨h1, h2, h3⟩ := hreg' hs_le' y hy_Ht
          rw [hch_same]
          refine ⟨by simp [j_new, hs_eq, hfb_eq, h1], by simp [K_new, hs_eq, h2], by simp [K_new, hs_eq, h3]⟩
  -- Specialize `t = R`
  obtain ⟨H'', j_fn, K_fn, hH''_sub, hH''_ne, hH''_card, hH''_reg⟩ := hind R le_rfl
  rw [Nat.sub_self] at hH''_reg
  let j : Fin R → ℕ := fun s => j_fn s.1
  -- Upper bound `|H''| ≤ 2 ^ R * p ^ (∑ (d - j s))` by induction on levels `0 .. R`
  have hH''_ub : ∀ s : ℕ, (hs : s ≤ R) →
      (H''.image (projHom p (by dsimp only [M]; nlinarith : s * d ≤ M))).card ≤
        2 ^ s * p ^ (∑ i : Fin R, if i.1 < s then d - j i else 0) := by
    intro s
    induction s with
    | zero =>
      intro _
      have h0 : (∑ i : Fin R, if i.1 < 0 then d - j i else 0) = 0 := by simp
      rw [h0, pow_zero, pow_zero, mul_one]
      have : (H''.image (projHom p (by simp : 0 * d ≤ M))).card ≤ Fintype.card (ZMod (p ^ (0 * d))) :=
        Finset.card_le_univ _
      simpa using this
    | succ s ih =>
      intro hs1
      have hs_lt : s < R := hs1
      have hs_le : (s + 1) * d ≤ M := by dsimp only [M]; nlinarith
      obtain ⟨hj_le, _, hreg_s⟩ := hH''_reg s (Nat.zero_le s) hs_lt
      -- Every node at `s * d` has `< 2 * K_fn s ≤ 2 * p ^ (d - j_fn s)` children at `(s + 1) * d`
      have hchild_ub : ∀ y ∈ H''.image (projHom p (by dsimp only [M]; nlinarith : s * d ≤ M)),
          (childrenAt p M (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs_le H'' y).card ≤
            2 * p ^ (d - j_fn s) := by
        intro y hy
        obtain ⟨hfb, hK_le, hlt_2K⟩ := hreg_s hs_le y hy
        have hspec := firstBranch_spec hd hs_le H'' hy hfb
        -- `childrenAt` at `s * d + j_fn s` has card 1, so `childrenAt` at `(s + 1) * d` lies in 1 fiber of size `p ^ (d - j_fn s)`
        have h1_ch := hspec.1
        obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp h1_ch
        have hsub_w0 : childrenAt p M (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs_le H'' y ⊆
            childrenAt p M (by rw [add_mul, one_mul]; omega : s * d + j_fn s ≤ (s + 1) * d) hs_le H'' w₀ := by
          intro v hv
          rw [childrenAt, Finset.mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hv_mem : projHom p (by rw [add_mul, one_mul]; omega : s * d + j_fn s ≤ (s + 1) * d) v ∈
              childrenAt p M (by omega : s * d ≤ s * d + j_fn s) (by rw [add_mul, one_mul] at hs_le; omega) H'' y := by
            rw [childrenAt, Finset.mem_filter]
            rcases Finset.mem_image.mp hv.1 with ⟨x, hx, rfl⟩
            refine ⟨Finset.mem_image.mpr ⟨x, hx, (projHom_comp p _ _ x).symm⟩, ?_⟩
            rw [projHom_comp p _ _ x, projHom_comp p _ _ x]; rw [← projHom_comp p _ _ x]; exact hv.2
          rwa [hw₀, Finset.mem_singleton] at hv_mem
        have hch_le_pow : (childrenAt p M (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) hs_le H'' y).card ≤
            p ^ (d - j_fn s) := by
          have h2 := le_trans (Finset.card_le_card hsub_w0) (card_childrenAt_le_pow hp_pos _ hs_le H'' w₀)
          have hsub_exp : (s + 1) * d - (s * d + j_fn s) = d - j_fn s := by rw [add_mul, one_mul]; omega
          rwa [hsub_exp] at h2
        omega
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d))
        (s := H''.image (projHom p hs_le))
        (t := H''.image (projHom p (by dsimp only [M]; nlinarith : s * d ≤ M)))
        (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, (projHom_comp p _ _ x).symm⟩)
      have hstep : (H''.image (projHom p hs_le)).card ≤
          (H''.image (projHom p (by dsimp only [M]; nlinarith : s * d ≤ M))).card * (2 * p ^ (d - j_fn s)) := by
        rw [hfib]
        calc ∑ y ∈ H''.image _, (Finset.filter (fun v => projHom p _ v = y) (H''.image (projHom p hs_le))).card
            ≤ ∑ _y ∈ H''.image _, (2 * p ^ (d - j_fn s)) := Finset.sum_le_sum hchild_ub
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have hsum_step : (∑ i : Fin R, if i.1 < s + 1 then d - j i else 0) =
          (∑ i : Fin R, if i.1 < s then d - j i else 0) + (d - j_fn s) := by
        set idx : Fin R := ⟨s, hs_lt⟩
        have h1 : ∀ i : Fin R, (if i.1 < s + 1 then d - j i else 0) =
            (if i.1 < s then d - j i else 0) + (if i = idx then d - j_fn s else 0) := by
          intro i
          by_cases hlt : i.1 < s
          · have hne : i ≠ idx := by intro heq; rw [heq] at hlt; exact lt_irrefl s hlt
            have hlt1 : i.1 < s + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = idx
            · subst heq; simp [idx, j]
            · have hlt1 : ¬ i.1 < s + 1 := by intro h; apply heq; exact Fin.ext (by dsimp [idx]; omega)
              simp [hlt, hlt1, heq]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [pow_succ 2 s, hsum_step, pow_add]
      calc (H''.image (projHom p hs_le)).card
          ≤ (H''.image _).card * (2 * p ^ (d - j_fn s)) := hstep
        _ ≤ (2 ^ s * p ^ (∑ i : Fin R, if i.1 < s then d - j i else 0)) * (2 * p ^ (d - j_fn s)) :=
            Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hs1))
        _ = 2 ^ s * 2 * (p ^ (∑ i : Fin R, if i.1 < s then d - j i else 0) * p ^ (d - j_fn s)) := by ring
  have hH''_tot : H''.card ≤ 2 ^ R * p ^ (∑ s : Fin R, (d - j s)) := by
    have h1 := hH''_ub R le_rfl
    have hsum_all : (∑ i : Fin R, if i.1 < R then d - j i else 0) = ∑ s : Fin R, (d - j s) :=
      Finset.sum_congr rfl fun i _ => ite_eq_left i.2
    have himg_eq : (H''.image (projHom p le_rfl)).card = H''.card := by
      have hid : (projHom p (le_rfl : M ≤ M) : ZMod (p ^ M) → ZMod (p ^ M)) = id := by
        ext x; change projHom p le_rfl x = x
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_zmod_val]
      rw [hid, Finset.image_id]
    rwa [hsum_all, himg_eq] at h1
  refine ⟨H'', j, hH''_sub, hH''_ne, fun s => (hH''_reg s.1 (Nat.zero_le _) s.2).1, ?_, ?_⟩
  · calc H.card ≤ L_d ^ R * H''.card := hH''_card
      _ ≤ L_d ^ R * (2 ^ R * p ^ (∑ s : Fin R, (d - j s))) := Nat.mul_le_mul_left _ hH''_tot
      _ = (2 * ((d + 1) * (Nat.log 2 (p ^ d) + 1))) ^ R * p ^ (∑ s : Fin R, (d - j s)) := by
          rw [← mul_assoc, ← mul_pow, mul_comm L_d 2]
  · intro s _hj_s y hy
    have hs_le : (s.1 + 1) * d ≤ M := Nat.mul_le_mul_right d s.2
    have hfb := ((hH''_reg s.1 (Nat.zero_le _) s.2).2.2 hs_le y hy).1
    exact firstBranch_spec hd hs_le H'' hy hfb

/-- One exact-count bottom-up pruning step at a pair of levels `a ≤ b ≤ M` where every node at
level `b` already has identical subtree size `T_b` inside `X`. -/
private lemma exact_prune_one_level {p M a b T_b : ℕ} [NeZero p]
    (hp_pos : 0 < p) (hab : a ≤ b) (hbM : b ≤ M) (_hba_le : b - a ≤ M)
    (X : Finset (ZMod (p ^ M))) (hX : X.Nonempty)
    (hsub_size : ∀ w ∈ X.image (projHom p hbM), (X.filter (fun x => projHom p hbM x = w)).card = T_b)
    (d_cap : ℕ) (hba_cap : b - a ≤ d_cap) :
    let B_cap := Nat.log 2 (p ^ d_cap) + 1
    ∃ (X' : Finset (ZMod (p ^ M))) (N_step : ℕ),
      X' ⊆ X ∧ X'.Nonempty ∧ 1 ≤ N_step ∧
      X.card ≤ (2 * B_cap) * X'.card ∧
      (∀ w ∈ X'.image (projHom p hbM), (X'.filter (fun x => projHom p hbM x = w)).card = T_b) ∧
      (∀ z ∈ X'.image (projHom p (le_trans hab hbM)),
        (childrenAt p M hab hbM X' z).card = N_step ∧
        (X'.filter (fun x => projHom p (le_trans hab hbM) x = z)).card = N_step * T_b) ∧
      (∀ x ∈ X', ∀ y ∈ X, projHom p hbM y = projHom p hbM x → y ∈ X') := by
  classical
  dsimp only
  set B_cap := Nat.log 2 (p ^ d_cap) + 1
  have haM : a ≤ M := le_trans hab hbM
  -- Bucket each `z` at level `a` by `Nat.log 2 |childrenAt hab hbM X z| ∈ Fin B_cap`
  let logOf : ZMod (p ^ a) → Fin B_cap := fun z =>
    ⟨Nat.log 2 (childrenAt p M hab hbM X z).card, by
      have h1 := card_childrenAt_le_pow hp_pos hab hbM X z
      have h2 : p ^ (b - a) ≤ p ^ d_cap := Nat.pow_le_pow_right hp_pos hba_cap
      have h3 : Nat.log 2 (childrenAt p M hab hbM X z).card ≤ Nat.log 2 (p ^ d_cap) :=
        Nat.log_mono_right (le_trans h1 h2)
      omega⟩
  let slice : Fin B_cap → Finset (ZMod (p ^ M)) := fun idx =>
    X.filter (fun x => logOf (projHom p haM x) = idx)
  have hsum : X.card = ∑ idx : Fin B_cap, (slice idx).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun x => logOf (projHom p haM x)) (s := X) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have huniv_ne : (Finset.univ : Finset (Fin B_cap)).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  obtain ⟨idx_star, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin B_cap)) (fun i => (slice i).card) huniv_ne
  set X_mid := slice idx_star
  have hX_le_mid : X.card ≤ B_cap * X_mid.card := by
    calc X.card = ∑ i : Fin B_cap, (slice i).card := hsum
      _ ≤ ∑ _i : Fin B_cap, X_mid.card := Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
      _ = B_cap * X_mid.card := by simp [Finset.sum_const, B_cap]
  set N_step : ℕ := 2 ^ idx_star.1
  have hN_pos : 1 ≤ N_step := Nat.one_le_two_pow
  -- Every `z ∈ X_mid mod p^a` has `N_step ≤ |childrenAt X_mid z| < 2 * N_step`
  have hmid_ch_eq : ∀ z ∈ X_mid.image (projHom p haM),
      childrenAt p M hab hbM X_mid z = childrenAt p M hab hbM X z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact childrenAt_filter_above le_rfl hab hbM X (fun u => logOf u = idx_star) (by
      have h1 : projHom p le_rfl (projHom p haM x) = projHom p haM x := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (projHom p haM x), map_natCast, ZMod.natCast_zmod_val]
      rw [h1]; exact (Finset.mem_filter.mp hx).2)
  have hmid_ch_range : ∀ z ∈ X_mid.image (projHom p haM),
      N_step ≤ (childrenAt p M hab hbM X_mid z).card ∧
      (childrenAt p M hab hbM X_mid z).card < 2 * N_step := by
    intro z hz
    rw [hmid_ch_eq z hz]
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hlog : Nat.log 2 (childrenAt p M hab hbM X (projHom p haM x)).card = idx_star.1 :=
      congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hpos : (childrenAt p M hab hbM X (projHom p haM x)).card ≠ 0 := by
      rw [← Nat.pos_iff_ne_zero, Finset.card_pos, childrenAt_nonempty_iff]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
    refine ⟨?_, ?_⟩
    · dsimp only [N_step]; rw [← hlog]; exact Nat.pow_log_le_self 2 hpos
    · dsimp only [N_step]; rw [← hlog, mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
  -- Prune each `z ∈ X_mid mod p^a` down to a subset `keep z ⊆ childrenAt X_mid z` of EXACT card `N_step`
  have hpick : ∀ z : ZMod (p ^ a),
      ∃ S_z : Finset (ZMod (p ^ b)), S_z ⊆ childrenAt p M hab hbM X_mid z ∧
        (z ∈ X_mid.image (projHom p haM) → S_z.card = N_step) := by
    intro z
    by_cases hz : z ∈ X_mid.image (projHom p haM)
    · obtain ⟨S_z, hsub, hcard⟩ := Finset.exists_subset_card_eq (hmid_ch_range z hz).1
      exact ⟨S_z, hsub, fun _ => hcard⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hz⟩
  choose keep hkeep_sub hkeep_card using hpick
  set X' := X_mid.filter (fun x => projHom p hbM x ∈ keep (projHom p haM x))
  have hX'_sub_mid : X' ⊆ X_mid := Finset.filter_subset _ _
  have hX'_sub_X : X' ⊆ X := Finset.Subset.trans hX'_sub_mid (Finset.filter_subset _ _)
  -- Subtrees at level `b` are untouched (every `y ∈ X` sharing `projHom hbM` with `x ∈ X'` survives!)
  have hwhole_b : ∀ x ∈ X', ∀ y ∈ X, projHom p hbM y = projHom p hbM x → y ∈ X' := by
    intro x hx y hy hEq
    have hx_mid : x ∈ X_mid := (Finset.mem_filter.mp hx).1
    have hx_keep : projHom p hbM x ∈ keep (projHom p haM x) := (Finset.mem_filter.mp hx).2
    have ha_eq : projHom p haM y = projHom p haM x := by
      rw [← projHom_comp p hab hbM y, hEq, projHom_comp p hab hbM x]
    have hy_mid : y ∈ X_mid := Finset.mem_filter.mpr ⟨hy, by rw [ha_eq]; exact (Finset.mem_filter.mp hx_mid).2⟩
    exact Finset.mem_filter.mpr ⟨hy_mid, by rw [hEq, ha_eq]; exact hx_keep⟩
  have hsub_size' : ∀ w ∈ X'.image (projHom p hbM), (X'.filter (fun x => projHom p hbM x = w)).card = T_b := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x₀, hx₀, rfl⟩
    have heq : X'.filter (fun x => projHom p hbM x = projHom p hbM x₀) =
        X.filter (fun x => projHom p hbM x = projHom p hbM x₀) := by
      ext y; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hy', h⟩ => ⟨hX'_sub_X hy', h⟩, fun ⟨hy, h⟩ => ⟨hwhole_b x₀ hx₀ y hy h, h⟩⟩
    rw [heq]; exact hsub_size _ (Finset.mem_image_of_mem _ (hX'_sub_X hx₀))
  have himg_a_eq : X'.image (projHom p haM) = X_mid.image (projHom p haM) := by
    ext z
    constructor
    · exact fun hz => Finset.image_subset_image hX'_sub_mid hz
    · intro hz
      have hne : (keep z).Nonempty := Finset.card_pos.mp (by rw [hkeep_card z hz]; omega)
      obtain ⟨w, hw⟩ := hne
      have hw_ch := hkeep_sub z hw
      rw [childrenAt, Finset.mem_filter] at hw_ch
      rcases Finset.mem_image.mp hw_ch.1 with ⟨x, hx_mid, rfl⟩
      have hx_a : projHom p haM x = z := (projHom_comp p hab hbM x).symm.trans hw_ch.2
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_mid, by rwa [hx_a]⟩, hx_a⟩
  have hch_X' : ∀ z ∈ X'.image (projHom p haM), childrenAt p M hab hbM X' z = keep z := by
    intro z hz
    ext w
    simp only [childrenAt, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx', rfl⟩, hwz⟩
      have hxa : projHom p haM x = z := (projHom_comp p hab hbM x).symm.trans hwz
      rw [← hxa]; exact (Finset.mem_filter.mp hx').2
    · intro hw
      have hw_ch := hkeep_sub z hw
      rw [childrenAt, Finset.mem_filter] at hw_ch
      rcases Finset.mem_image.mp hw_ch.1 with ⟨x, hx_mid, rfl⟩
      have hxa : projHom p haM x = z := (projHom_comp p hab hbM x).symm.trans hw_ch.2
      exact ⟨⟨x, Finset.mem_filter.mpr ⟨hx_mid, by rwa [hxa]⟩, rfl⟩, hw_ch.2⟩
  -- Count `X_mid` vs `X'` via exact subtree size `T_b`
  have hcard_mid_eq : ∀ z ∈ X_mid.image (projHom p haM),
      (X_mid.filter (fun x => projHom p haM x = z)).card = (childrenAt p M hab hbM X_mid z).card * T_b := by
    intro z hz
    have hfib := Finset.card_eq_sum_card_fiberwise (f := projHom p hbM)
      (s := X_mid.filter (fun x => projHom p haM x = z))
      (t := childrenAt p M hab hbM X_mid z)
      (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx.1, (projHom_comp p hab hbM x).trans hx.2⟩))
    rw [hfib]
    have hterm : ∀ w ∈ childrenAt p M hab hbM X_mid z,
        ((X_mid.filter (fun x => projHom p haM x = z)).filter (fun x => projHom p hbM x = w)).card = T_b := by
      intro w hw
      rw [childrenAt, Finset.mem_filter] at hw
      rcases Finset.mem_image.mp hw.1 with ⟨x₀, hx₀, rfl⟩
      have heq : (X_mid.filter (fun x => projHom p haM x = z)).filter (fun x => projHom p hbM x = projHom p hbM x₀) =
          X.filter (fun x => projHom p hbM x = projHom p hbM x₀) := by
        ext y; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hy_mid, _⟩, h⟩; exact ⟨(Finset.mem_filter.mp hy_mid).1, h⟩
        · rintro ⟨hy, h⟩
          have ha_y : projHom p haM y = projHom p haM x₀ := by
            rw [← projHom_comp p hab hbM y, h, projHom_comp p hab hbM x₀]
          have ha_x0 : projHom p haM x₀ = z := (projHom_comp p hab hbM x₀).symm.trans hw.2
          have hy_mid : y ∈ X_mid := Finset.mem_filter.mpr ⟨hy, by rw [ha_y]; exact (Finset.mem_filter.mp hx₀).2⟩
          exact ⟨⟨hy_mid, ha_y.trans ha_x0⟩, h⟩
      rw [heq]; exact hsub_size _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx₀).1)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcard_X'_z : ∀ z ∈ X'.image (projHom p haM),
      (X'.filter (fun x => projHom p haM x = z)).card = N_step * T_b := by
    intro z hz
    have hfib := Finset.card_eq_sum_card_fiberwise (f := projHom p hbM)
      (s := X'.filter (fun x => projHom p haM x = z))
      (t := childrenAt p M hab hbM X' z)
      (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx.1, (projHom_comp p hab hbM x).trans hx.2⟩))
    rw [hfib]
    have hterm : ∀ w ∈ childrenAt p M hab hbM X' z,
        ((X'.filter (fun x => projHom p haM x = z)).filter (fun x => projHom p hbM x = w)).card = T_b := by
      intro w hw
      rw [childrenAt, Finset.mem_filter] at hw
      have heq : (X'.filter (fun x => projHom p haM x = z)).filter (fun x => projHom p hbM x = w) =
          X'.filter (fun x => projHom p hbM x = w) := by
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hy, _⟩, h⟩ => ⟨hy, h⟩,
               fun ⟨hy, h⟩ => ⟨⟨hy, by rw [← projHom_comp p hab hbM y, h, hw.2]⟩, h⟩⟩
      rw [heq]; exact hsub_size' w hw.1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hch_X' z hz, hkeep_card z (himg_a_eq ▸ hz)]
  have hmid_le_2X' : X_mid.card ≤ 2 * X'.card := by
    have hf1 := Finset.card_eq_sum_card_fiberwise (f := projHom p haM) (s := X_mid) (t := X_mid.image (projHom p haM))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    have hf2 := Finset.card_eq_sum_card_fiberwise (f := projHom p haM) (s := X') (t := X'.image (projHom p haM))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [hf1, hf2, himg_a_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [hcard_mid_eq z hz, hcard_X'_z z (himg_a_eq.symm ▸ hz)]
    have hlt := (hmid_ch_range z hz).2
    calc (childrenAt p M hab hbM X_mid z).card * T_b
        ≤ (2 * N_step) * T_b := Nat.mul_le_mul_right T_b hlt.le
      _ = 2 * (N_step * T_b) := by ring
  have hX'_card_le : X.card ≤ (2 * B_cap) * X'.card := by
    calc X.card ≤ B_cap * X_mid.card := hX_le_mid
      _ ≤ B_cap * (2 * X'.card) := Nat.mul_le_mul_left _ hmid_le_2X'
      _ = (2 * B_cap) * X'.card := by ring
  have hX'_ne : X'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE; rw [hE, Finset.card_empty, mul_zero] at hX'_card_le
    exact absurd hX'_card_le (not_le_of_gt hX.card_pos)
  refine ⟨X', N_step, hX'_sub_X, hX'_ne, hN_pos, hX'_card_le, hsub_size', ?_, hwhole_b⟩
  intro z hz
  exact ⟨by rw [hch_X' z hz, hkeep_card z (himg_a_eq ▸ hz)], hcard_X'_z z hz⟩

/-- **Step 2 of Lemma 1.5 (`regularize_A_exact_bottom_up`):**
Exact-count bottom-up regularization with exact child-count pruning on `A' ⊆ ZMod (p ^ (R * d))`. -/
private lemma regularize_A_exact_bottom_up {p d R : ℕ} [NeZero p]
    (hp : Nat.Prime p) (_hd : 1 ≤ d)
    (j : Fin R → ℕ) (hj : ∀ s : Fin R, j s ≤ d)
    (A' : Finset (ZMod (p ^ (R * d)))) (hA' : A'.Nonempty) :
    let B_d := Nat.log 2 (p ^ d) + 1
    let L'_d := B_d * B_d
    ∃ (A'' : Finset (ZMod (p ^ (R * d)))) (N_bot N_top : Fin R → ℕ),
      A'' ⊆ A' ∧ A''.Nonempty ∧
      (∀ s : Fin R, 1 ≤ N_bot s ∧ 1 ≤ N_top s) ∧
      A'.card ≤ (4 * L'_d) ^ R * A''.card ∧
      A''.card = ∏ s : Fin R, (N_bot s * N_top s) ∧
      (∀ (s : Fin R),
        (∀ z ∈ A''.image (projHom p (Nat.mul_le_mul_right d s.2.le)),
          (childrenAt p (R * d) (by omega : s.1 * d ≤ s.1 * d + j s)
            (add_mul_le_mul_of_lt s.2 (hj s)) A'' z).card = N_bot s) ∧
        (∀ w ∈ A''.image (projHom p (add_mul_le_mul_of_lt s.2 (hj s))),
          (childrenAt p (R * d) (by have := hj s; rw [add_mul, one_mul]; omega : s.1 * d + j s ≤ (s.1 + 1) * d)
            (Nat.mul_le_mul_right d s.2) A'' w).card = N_top s)) := by
  classical
  dsimp only
  let M := R * d
  set B_d := Nat.log 2 (p ^ d) + 1
  set L'_d := B_d * B_d
  have hp_pos : 0 < p := hp.pos
  -- Induct on `t ≤ R`, regularizing blocks `s ∈ [R - t, R)` with exact subtree size `T_t` at `(R - t) * d`
  have hind : ∀ t : ℕ, t ≤ R →
      ∃ (At : Finset (ZMod (p ^ M))) (Nb Nt : ℕ → ℕ) (T_t : ℕ),
        At ⊆ A' ∧ At.Nonempty ∧
        A'.card ≤ (4 * L'_d) ^ t * At.card ∧
        T_t = ∏ s : Fin R, (if R - t ≤ s.1 then Nb s.1 * Nt s.1 else 1) ∧
        (∀ w ∈ At.image (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R t))),
          (At.filter (fun x => projHom p (Nat.mul_le_mul_right d (Nat.sub_le R t)) x = w)).card = T_t) ∧
        (∀ s : Fin R, R - t ≤ s.1 →
          1 ≤ Nb s.1 ∧ 1 ≤ Nt s.1 ∧
          (∀ z ∈ At.image (projHom p (Nat.mul_le_mul_right d s.2.le)),
            (childrenAt p M (by omega : s.1 * d ≤ s.1 * d + j s)
              (add_mul_le_mul_of_lt s.2 (hj s)) At z).card = Nb s.1) ∧
          (∀ w ∈ At.image (projHom p (add_mul_le_mul_of_lt s.2 (hj s))),
            (childrenAt p M (by have := hj s; rw [add_mul, one_mul]; omega : s.1 * d + j s ≤ (s.1 + 1) * d)
              (Nat.mul_le_mul_right d s.2) At w).card = Nt s.1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨A', fun _ => 1, fun _ => 1, 1, Finset.Subset.refl _, hA', by simp, by simp, ?_, fun s hs => by omega⟩
      intro w hw
      have hsub0 : (R - 0) * d = M := by simp [M]
      have hid : ∀ x : ZMod (p ^ M), projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) x =
          zmodRingEquivOfEq (congrArg (p ^ ·) hsub0.symm) x := by
        intro x
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
      rcases Finset.mem_image.mp hw with ⟨x₀, hx₀, rfl⟩
      have heq : A'.filter (fun x => projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) x =
          projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) x₀) = {x₀} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, hid]
        exact ⟨fun ⟨_, h⟩ => (zmodRingEquivOfEq _).injective h, fun h => by subst h; exact ⟨hx₀, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    | succ t ih =>
      intro ht1
      obtain ⟨At, Nb, Nt, T_t, hAt_sub, hAt_ne, hAt_card, hT_eq, hsub_t, hreg_t⟩ := ih (Nat.le_of_succ_le ht1)
      set s₀_nat := R - (t + 1)
      have hs₀_lt : s₀_nat < R := by omega
      set s₀ : Fin R := ⟨s₀_nat, hs₀_lt⟩
      have hsucc_eq : s₀_nat + 1 = R - t := by omega
      have ha_le_mid : s₀_nat * d ≤ s₀_nat * d + j s₀ := Nat.le_add_right _ _
      have hmid_le_b : s₀_nat * d + j s₀ ≤ (R - t) * d := by
        have := hj s₀; rw [← hsucc_eq, add_mul, one_mul]; omega
      have hb_le_M : (R - t) * d ≤ M := Nat.mul_le_mul_right d (Nat.sub_le R t)
      -- Substep 2a: prune top half `s₀ * d + j s₀ → (R - t) * d`
      obtain ⟨Amid, N_top0, hAmid_sub, hAmid_ne, hNt0_pos, hAt_le_mid, hsub_mid_b, hmid_ch_top, hwhole_b⟩ :=
        exact_prune_one_level hp_pos hmid_le_b hb_le_M (by omega) At hAt_ne hsub_t d
          (by have := hj s₀; rw [← hsucc_eq, add_mul, one_mul]; omega)
      -- Substep 2b: prune bottom half `s₀ * d → s₀ * d + j s₀`
      obtain ⟨Anext, N_bot0, hAnext_sub, hAnext_ne, hNb0_pos, hAmid_le_next, hsub_next_mid, hnext_ch_bot, hwhole_mid⟩ :=
        exact_prune_one_level hp_pos ha_le_mid (le_trans hmid_le_b hb_le_M)
          (by have h1 : s₀_nat * d + j s₀ - s₀_nat * d ≤ d := by have := hj s₀; omega
              exact le_trans h1 (Nat.le_mul_of_pos_left d (by omega)))
          Amid hAmid_ne (fun w hw => (hmid_ch_top w hw).2) d (by have := hj s₀; omega)
      -- Whole-subtree invariance: any `y ∈ At` matching `x ∈ Anext` at `(R - t) * d` lies in `Anext`!
      have hwhole_all : ∀ x ∈ Anext, ∀ y ∈ At, projHom p hb_le_M y = projHom p hb_le_M x → y ∈ Anext := by
        intro x hx y hy hEq
        have hy_mid : y ∈ Amid := hwhole_b x (hAnext_sub hx) y hy hEq
        have hEq_mid : projHom p (le_trans hmid_le_b hb_le_M) y = projHom p (le_trans hmid_le_b hb_le_M) x := by
          rw [← projHom_comp p hmid_le_b hb_le_M y, hEq, projHom_comp p hmid_le_b hb_le_M x]
        exact hwhole_mid x hx y hy_mid hEq_mid
      -- Preserve `childrenAt` at any level `a' ≥ s₀ * d + j s₀` (from `Amid`) and `a' ≥ (R - t) * d` (from `At`)
      have hch_preserve_mid : ∀ {a' b' : ℕ} (ha_ge : s₀_nat * d + j s₀ ≤ a') (hab' : a' ≤ b') (hb'M : b' ≤ M)
          (w : ZMod (p ^ a')), w ∈ Anext.image (projHom p (le_trans hab' hb'M)) →
          childrenAt p M hab' hb'M Anext w = childrenAt p M hab' hb'M Amid w := by
        intro a' b' ha_ge hab' hb'M w hw
        rcases Finset.mem_image.mp hw with ⟨x₀, hx₀, rfl⟩
        ext v
        simp only [childrenAt, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨⟨x, hAnext_sub hx, rfl⟩, hv⟩
        · rintro ⟨⟨y, hy, rfl⟩, hv⟩
          have hEq_mid : projHom p (le_trans hmid_le_b hb_le_M) y = projHom p (le_trans hmid_le_b hb_le_M) x₀ := by
            have h1 : projHom p (le_trans hab' hb'M) y = projHom p (le_trans hab' hb'M) x₀ :=
              (projHom_comp p hab' hb'M y).symm.trans hv
            rw [← projHom_comp p ha_ge (le_trans hab' hb'M) y, h1, projHom_comp p ha_ge (le_trans hab' hb'M) x₀]
          exact ⟨⟨y, hwhole_mid x₀ hx₀ y hy hEq_mid, rfl⟩, hv⟩
      have hch_preserve_At : ∀ {a' b' : ℕ} (ha_ge : (R - t) * d ≤ a') (hab' : a' ≤ b') (hb'M : b' ≤ M)
          (w : ZMod (p ^ a')), w ∈ Anext.image (projHom p (le_trans hab' hb'M)) →
          childrenAt p M hab' hb'M Anext w = childrenAt p M hab' hb'M At w := by
        intro a' b' ha_ge hab' hb'M w hw
        rcases Finset.mem_image.mp hw with ⟨x₀, hx₀, rfl⟩
        ext v
        simp only [childrenAt, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨⟨x, hAmid_sub (hAnext_sub hx), rfl⟩, hv⟩
        · rintro ⟨⟨y, hy, rfl⟩, hv⟩
          have hEq_b : projHom p hb_le_M y = projHom p hb_le_M x₀ := by
            have h1 : projHom p (le_trans hab' hb'M) y = projHom p (le_trans hab' hb'M) x₀ :=
              (projHom_comp p hab' hb'M y).symm.trans hv
            rw [← projHom_comp p ha_ge (le_trans hab' hb'M) y, h1, projHom_comp p ha_ge (le_trans hab' hb'M) x₀]
          exact ⟨⟨y, hwhole_all x₀ hx₀ y hy hEq_b, rfl⟩, hv⟩
      let Nb' : ℕ → ℕ := fun s => if s = s₀_nat then N_bot0 else Nb s
      let Nt' : ℕ → ℕ := fun s => if s = s₀_nat then N_top0 else Nt s
      refine ⟨Anext, Nb', Nt', N_bot0 * (N_top0 * T_t),
        Finset.Subset.trans hAnext_sub (Finset.Subset.trans hAmid_sub hAt_sub), hAnext_ne, ?_, ?_, ?_, ?_⟩
      · calc A'.card ≤ (4 * L'_d) ^ t * At.card := hAt_card
          _ ≤ (4 * L'_d) ^ t * ((2 * B_d) * Amid.card) := Nat.mul_le_mul_left _ hAt_le_mid
          _ ≤ (4 * L'_d) ^ t * ((2 * B_d) * ((2 * B_d) * Anext.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAmid_le_next)
          _ = (4 * L'_d) ^ (t + 1) * Anext.card := by dsimp only [L'_d]; rw [pow_succ]; ring
      · have hprod_step : (∏ s : Fin R, if s₀_nat ≤ s.1 then Nb' s.1 * Nt' s.1 else 1) =
            (N_bot0 * N_top0) * ∏ s : Fin R, if R - t ≤ s.1 then Nb s.1 * Nt s.1 else 1 := by
          have hsplit : ∀ s : Fin R, (if s₀_nat ≤ s.1 then Nb' s.1 * Nt' s.1 else 1) =
              (if s = s₀ then N_bot0 * N_top0 else 1) * (if R - t ≤ s.1 then Nb s.1 * Nt s.1 else 1) := by
            intro s
            by_cases heq : s = s₀
            · subst heq
              have hnot : ¬ (R - t ≤ s₀_nat) := by omega
              simp [s₀, Nb', Nt', hnot]
            · have hne : s.1 ≠ s₀_nat := fun h => heq (Fin.ext h)
              have hiff : s₀_nat ≤ s.1 ↔ R - t ≤ s.1 := by omega
              by_cases hle : R - t ≤ s.1
              · simp [heq, hne, hle, hiff.mpr hle, Nb', Nt']
              · simp [heq, hle, mt hiff.mp hle]
          simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        rw [hprod_step, ← hT_eq]; ring
      · intro w hw; exact (hnext_ch_bot w hw).2
      · intro s hs_lo
        by_cases heq : s = s₀
        · subst heq
          refine ⟨by dsimp [Nb']; rw [ite_eq_left rfl]; exact hNb0_pos,
                  by dsimp [Nt']; rw [ite_eq_left rfl]; exact hNt0_pos, ?_, ?_⟩
          · intro z hz; simpa [Nb', s₀] using (hnext_ch_bot z hz).1
          · intro w hw
            have hw_mid : w ∈ Amid.image (projHom p (le_trans hmid_le_b hb_le_M)) :=
              Finset.image_subset_image hAnext_sub hw
            have hch_eq := hch_preserve_mid le_rfl hmid_le_b hb_le_M w hw
            have hcard_cast := childrenAt_card_congr_right (p := p) (M := M) (a := s₀_nat * d + j s₀)
              (congrArg (· * d) hsucc_eq)
              (by have := hj s₀; rw [add_mul, one_mul]; omega : s₀_nat * d + j s₀ ≤ (s₀_nat + 1) * d)
              (Nat.mul_le_mul_right d s₀.2) hmid_le_b hb_le_M Anext w
            rw [hcard_cast, hch_eq]
            dsimp [Nt']; rw [ite_eq_left rfl]
            exact (hmid_ch_top w hw_mid).1
        · have hs_gt : R - t ≤ s.1 := by have : s.1 ≠ s₀_nat := fun h => heq (Fin.ext h); omega
          have hne : s.1 ≠ s₀_nat := by omega
          obtain ⟨hNb_pos, hNt_pos, hbot_t, htop_t⟩ := hreg_t s hs_gt
          refine ⟨by simp [Nb', hne, hNb_pos], by simp [Nt', hne, hNt_pos], ?_, ?_⟩
          · intro z hz
            have hch_eq := hch_preserve_At (Nat.mul_le_mul_right d hs_gt)
              (by omega : s.1 * d ≤ s.1 * d + j s)
              (add_mul_le_mul_of_lt s.2 (hj s)) z hz
            rw [hch_eq]; simp only [Nb', hne, ↓reduceIte]
            exact hbot_t z (Finset.image_subset_image (Finset.Subset.trans hAnext_sub hAmid_sub) hz)
          · intro w hw
            have hch_eq := hch_preserve_At (le_trans (Nat.mul_le_mul_right d hs_gt) (Nat.le_add_right _ _))
              (by have := hj s; rw [add_mul, one_mul]; omega : s.1 * d + j s ≤ (s.1 + 1) * d)
              (Nat.mul_le_mul_right d s.2) w hw
            rw [hch_eq]; simp only [Nt', hne, ↓reduceIte]
            exact htop_t w (Finset.image_subset_image (Finset.Subset.trans hAnext_sub hAmid_sub) hw)
  -- Specialize `t = R`
  obtain ⟨A'', Nb, Nt, T_R, hA''_sub, hA''_ne, hA''_card, hT_R, hsub_0, hreg_all⟩ := hind R le_rfl
  have hA''_eq_T : A''.card = T_R := by
    have : Subsingleton (ZMod (p ^ ((R - R) * d))) := by rw [Nat.sub_self, zero_mul, pow_zero]; infer_instance
    have h0_mem : (0 : ZMod (p ^ ((R - R) * d))) ∈ A''.image (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R R))) := by
      obtain ⟨x, hx⟩ := hA''_ne
      have : projHom p (Nat.mul_le_mul_right d (Nat.sub_le R R)) x = 0 := Subsingleton.elim _ _
      exact Finset.mem_image.mpr ⟨x, hx, this⟩
    have hfilt : A''.filter (fun x => projHom p (Nat.mul_le_mul_right d (Nat.sub_le R R)) x = 0) = A'' := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact Subsingleton.elim _ _
    have h1 := hsub_0 0 h0_mem
    rwa [hfilt] at h1
  refine ⟨A'', fun s => Nb s.1, fun s => Nt s.1, hA''_sub, hA''_ne,
    fun s => ⟨(hreg_all s (by omega)).1, (hreg_all s (by omega)).2.1⟩,
    hA''_card, ?_, fun s => ⟨(hreg_all s (by omega)).2.2.1, (hreg_all s (by omega)).2.2.2⟩⟩
  rw [hA''_eq_T, hT_R]
  refine Finset.prod_congr rfl fun s _ => by simp

/-- **Lemma 1.5 (`lemma_bottom_up_regularization_backward_induction`):**
Exact bottom-up `d`-block regularization + Unit-Step Saturation + 4-line backward induction on any
probability distribution `σ` on `ZMod (p ^ (R * d))` obeying a scale-`j` Young ceiling `Z_bound`. -/
theorem lemma_bottom_up_regularization_backward_induction {p d R : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hd : 1 ≤ d) {k : ℝ} (hk : 1 < k)
    (σ : ProbDist (ZMod (p ^ (R * d))))
    (Z_bound : Fin R → ℕ → ℝ)
    (hZ_pos : ∀ (s : Fin R) (j : ℕ), j ≤ d → 0 < Z_bound s j)
    (hZ_ceil : ∀ (s : Fin R) (j : ℕ) (hj : j ≤ d) (z : ZMod (p ^ (s.1 * d))),
      0 < projDist p (Nat.mul_le_mul_right d s.2.le) σ z →
      lkSum k (blockCondDist (add_mul_le_mul_of_lt s.2 hj) σ z) ≤ Z_bound s j)
    (A' H : Finset (ZMod (p ^ (R * d)))) (hA' : A'.Nonempty) (hH : H.Nonempty)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hA'_lb : ∀ a ∈ A', (1 / 2 : ℝ) * lam ≤ σ a) :
    let B_d := Nat.log 2 (p ^ d) + 1
    let L_d := (d + 1) * B_d
    let L'_d := B_d * B_d
    ∃ (j : Fin R → ℕ) (A'' : Finset (ZMod (p ^ (R * d)))),
      (∀ s : Fin R, j s ≤ d) ∧
      A'' ⊆ A' ∧ A''.Nonempty ∧
      (H.card : ℝ) ≤ ((2 * L_d : ℕ) : ℝ) ^ R * (p : ℝ) ^ (∑ s : Fin R, (d - j s)) ∧
      (A'.card : ℝ) ≤ ((4 * L'_d : ℕ) : ℝ) ^ R * (A''.card : ℝ) ∧
      lam * (A''.card : ℝ) ^ (1 / k) ≤
        2 * ((((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow (p ^ d) H).card : ℝ) / (A'.card : ℝ)) ^ ((k - 1) / k)) *
        ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ))) := by
  classical
  dsimp only
  let M := R * d
  set B_d := Nat.log 2 (p ^ d) + 1
  set L_d := (d + 1) * B_d
  set L'_d := B_d * B_d
  have hp_pos : 0 < p := hp.pos
  have hk0 : 0 < k := by linarith
  -- Step 1: Bottom-up regularization of `H`
  obtain ⟨H'', j, hH''_sub, hH''_ne, hj_le, hH_card_ub, hH''_branch⟩ :=
    regularize_H_bottom_up hp hd H hH
  -- Step 2: Exact-count bottom-up regularization of `A'`
  obtain ⟨A'', N_bot, N_top, hA''_sub, hA''_ne, hN_pos, hA'_card_ub, hA''_prod, hA''_branch⟩ :=
    regularize_A_exact_bottom_up hp hd j hj_le A' hA'
  -- Step 3: Carry-free Unit-Step Saturation lower bound on `|A'' + sumsetPow (p ^ d) H''|`
  set k_sum := p ^ d
  set W := A'' + sumsetPow k_sum H''
  have hW_ne : W.Nonempty := hA''_ne.add (sumsetPow_nonempty hH''_ne k_sum)
  have hW_level_lb : ∀ s : ℕ, (hs : s ≤ R) →
      (∏ i : Fin R, if i.1 < s then N_bot i * p ^ (d - j i) else 1) ≤
        (W.image (projHom p (by dsimp only [M]; nlinarith : s * d ≤ M))).card := by
    intro s
    induction s with
    | zero =>
      intro _
      have h1 : (∏ i : Fin R, if i.1 < 0 then N_bot i * p ^ (d - j i) else 1) = 1 := by simp
      rw [h1, Finset.one_le_card]
      exact hW_ne.image _
    | succ s ih =>
      intro hs1
      have hs_lt : s < R := hs1
      set sF : Fin R := ⟨s, hs_lt⟩
      have hs_le : (s + 1) * d ≤ M := by dsimp only [M]; nlinarith
      have hsd_le : s * d ≤ M := by dsimp only [M]; nlinarith
      -- Every `z ∈ W mod p^(s*d)` has `≥ N_bot sF * p^(d - j sF)` lifts in `W mod p^((s+1)*d)`
      have hlift_lb : ∀ z ∈ W.image (projHom p hsd_le),
          N_bot sF * p ^ (d - j sF) ≤
            (Finset.filter (fun v => projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) v = z)
              (W.image (projHom p hs_le))).card := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w₀, hw₀_W, rfl⟩
        rcases Finset.mem_add.mp hw₀_W with ⟨x₀, hx₀_A, u₀, hu₀_H, rfl⟩
        obtain ⟨y₀, hy₀_H, hy₀_sum⟩ := exists_fun_of_mem_sumsetPow hu₀_H
        -- Define carry-free shifted digit-block subsets `S₀, B_i ⊆ ZMod (p ^ d)`
        let liftMap : ZMod (p ^ d) → ZMod (p ^ ((s + 1) * d)) := fun δ =>
          ((p ^ (s * d) * δ.val : ℕ) : ZMod (p ^ ((s + 1) * d)))
        have hlift_inj : Function.Injective liftMap := by
          intro δ₁ δ₂ hEq
          have hpow : p ^ ((s + 1) * d) = p ^ (s * d) * p ^ d := by rw [← pow_add]; congr 1; ring
          have hlt1 : p ^ (s * d) * δ₁.val < p ^ ((s + 1) * d) := by
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt δ₁) (pow_pos hp_pos _)
          have hlt2 : p ^ (s * d) * δ₂.val < p ^ ((s + 1) * d) := by
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt δ₂) (pow_pos hp_pos _)
          have hval := congrArg ZMod.val hEq
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
          exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos _) hval)
        have hlift_add : ∀ δ₁ δ₂ : ZMod (p ^ d), liftMap (δ₁ + δ₂) = liftMap δ₁ + liftMap δ₂ := by
          intro δ₁ δ₂
          dsimp only [liftMap]
          have h1 : (δ₁ + δ₂).val = (δ₁.val + δ₂.val) % p ^ d := ZMod.val_add δ₁ δ₂
          have hdiv : δ₁.val + δ₂.val = ((δ₁.val + δ₂.val) / p ^ d) * p ^ d + (δ₁.val + δ₂.val) % p ^ d :=
            (Nat.div_add_mod' _ _).symm
          have hpow : p ^ ((s + 1) * d) = p ^ (s * d) * p ^ d := by rw [← pow_add]; congr 1; ring
          have hkill : ((p ^ (s * d) : ℕ) : ZMod (p ^ ((s + 1) * d))) * ((p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) = 0 := by
            rw [← Nat.cast_mul, ← hpow, ZMod.natCast_self]
          rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
          have hsum_cast : ((δ₁.val + δ₂.val : ℕ) : ZMod (p ^ ((s + 1) * d))) =
              (((δ₁.val + δ₂.val) / p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) * ((p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) +
              (((δ₁.val + δ₂.val) % p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) := by
            conv_lhs => rw [hdiv, Nat.cast_add, Nat.cast_mul]
          have h2 : ((p ^ (s * d) : ℕ) : ZMod (p ^ ((s + 1) * d))) * ((δ₁.val + δ₂.val : ℕ) : ZMod (p ^ ((s + 1) * d))) =
              ((p ^ (s * d) : ℕ) : ZMod (p ^ ((s + 1) * d))) * (((δ₁.val + δ₂.val) % p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) := by
            rw [hsum_cast]
            calc _ = (((δ₁.val + δ₂.val) / p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) *
                    (((p ^ (s * d) : ℕ) : ZMod (p ^ ((s + 1) * d))) * ((p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d)))) +
                  ((p ^ (s * d) : ℕ) : ZMod (p ^ ((s + 1) * d))) * (((δ₁.val + δ₂.val) % p ^ d : ℕ) : ZMod (p ^ ((s + 1) * d))) := by ring
              _ = _ := by rw [hkill, mul_zero, zero_add]
          rw [← h2, Nat.cast_add, mul_add]
        have hlift_proj : ∀ δ : ZMod (p ^ d),
            projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) (liftMap δ) = 0 := by
          intro δ; dsimp only [liftMap]; rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        have hlift_diff : ∀ (a b : ZMod (p ^ M)),
            projHom p hsd_le a = projHom p hsd_le b →
            ∃ δ : ZMod (p ^ d), projHom p hs_le a - projHom p hs_le b = liftMap δ := by
          intro a b hEq
          set Δ := projHom p hs_le a - projHom p hs_le b
          have hΔ0 : projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) Δ = 0 := by
            dsimp only [Δ]; rw [map_sub, projHom_comp, projHom_comp, hEq, sub_self]
          have hdvd : p ^ (s * d) ∣ Δ.val := by
            have hval := congrArg ZMod.val hΔ0
            rw [projHom_val, ZMod.val_zero] at hval
            exact Nat.dvd_of_mod_eq_zero hval
          obtain ⟨q_d, hq_d⟩ := hdvd
          have hpow : p ^ ((s + 1) * d) = p ^ (s * d) * p ^ d := by rw [← pow_add]; congr 1; ring
          have hq_lt : q_d < p ^ d := by
            have hlt : Δ.val < p ^ (s * d) * p ^ d := by rw [← hpow]; exact ZMod.val_lt Δ
            rw [hq_d] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
          refine ⟨(q_d : ZMod (p ^ d)), ?_⟩
          dsimp only [liftMap]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt, ← hq_d, ZMod.natCast_zmod_val]
        -- Extract `δ(a, b) := digitBlock (a - b)` cleanly via `hlift_diff`
        have hlift_proj_mid : ∀ {m : ℕ} (hm : m ≤ d) (δ : ZMod (p ^ d)),
            projHom p (by rw [add_mul, one_mul]; omega : s * d + m ≤ (s + 1) * d) (liftMap δ) =
              ((p ^ (s * d) * (projHom p hm δ).val : ℕ) : ZMod (p ^ (s * d + m))) := by
          intro m hm δ
          dsimp only [liftMap]
          rw [map_natCast, projHom_val hm δ, Nat.cast_mul, Nat.cast_mul]
          have hdiv : δ.val = (δ.val / p ^ m) * p ^ m + δ.val % p ^ m := (Nat.div_add_mod' δ.val (p ^ m)).symm
          have hkill : ((p ^ (s * d) : ℕ) : ZMod (p ^ (s * d + m))) * ((p ^ m : ℕ) : ZMod (p ^ (s * d + m))) = 0 := by
            rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_self]
          have hsum_cast : (δ.val : ZMod (p ^ (s * d + m))) =
              ((δ.val / p ^ m : ℕ) : ZMod (p ^ (s * d + m))) * ((p ^ m : ℕ) : ZMod (p ^ (s * d + m))) +
              ((δ.val % p ^ m : ℕ) : ZMod (p ^ (s * d + m))) := by
            conv_lhs => rw [hdiv, Nat.cast_add, Nat.cast_mul]
          rw [hsum_cast]
          calc _ = ((δ.val / p ^ m : ℕ) : ZMod (p ^ (s * d + m))) *
                  (((p ^ (s * d) : ℕ) : ZMod (p ^ (s * d + m))) * ((p ^ m : ℕ) : ZMod (p ^ (s * d + m)))) +
                ((p ^ (s * d) : ℕ) : ZMod (p ^ (s * d + m))) * ((δ.val % p ^ m : ℕ) : ZMod (p ^ (s * d + m))) := by ring
            _ = _ := by rw [hkill, mul_zero, zero_add]
        -- For any `X ⊆ ZMod (p^M)` and `x₀ ∈ X`, define `diffSet X x₀ : Finset (ZMod (p^d))`
        let diffSet : Finset (ZMod (p ^ M)) → ZMod (p ^ M) → Finset (ZMod (p ^ d)) := fun X a₀ =>
          Finset.univ.filter (fun δ : ZMod (p ^ d) =>
            ∃ a ∈ X, projHom p hs_le a = projHom p hs_le a₀ + liftMap δ)
        have hdiffSet_proj_card : ∀ (X : Finset (ZMod (p ^ M))) (a₀ : ZMod (p ^ M)) {m : ℕ} (hm : m ≤ d),
            ((diffSet X a₀).image (projHom p hm)).card =
              (childrenAt p M (by omega : s * d ≤ s * d + m) (by rw [add_mul, one_mul] at hs_le; omega) X (projHom p hsd_le a₀)).card := by
          intro X a₀ m hm
          let ψ : ZMod (p ^ m) → ZMod (p ^ (s * d + m)) := fun δ_m =>
            projHom p (by rw [add_mul, one_mul] at hs_le; omega : s * d + m ≤ M) a₀ +
              ((p ^ (s * d) * δ_m.val : ℕ) : ZMod (p ^ (s * d + m)))
          have hψ_inj : Function.Injective ψ := by
            intro u₁ u₂ hEq
            have h1 : ((p ^ (s * d) * u₁.val : ℕ) : ZMod (p ^ (s * d + m))) =
                ((p ^ (s * d) * u₂.val : ℕ) : ZMod (p ^ (s * d + m))) := add_left_cancel hEq
            have hpow : p ^ (s * d + m) = p ^ (s * d) * p ^ m := pow_add p (s * d) m
            have hlt1 : p ^ (s * d) * u₁.val < p ^ (s * d + m) := by
              rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₁) (pow_pos hp_pos _)
            have hlt2 : p ^ (s * d) * u₂.val < p ^ (s * d + m) := by
              rw [hpow]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt u₂) (pow_pos hp_pos _)
            have hval := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
            exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos _) hval)
          have himg : ((diffSet X a₀).image (projHom p hm)).image ψ =
              childrenAt p M (by omega : s * d ≤ s * d + m) (by rw [add_mul, one_mul] at hs_le; omega) X (projHom p hsd_le a₀) := by
            ext v
            simp only [Finset.mem_image, diffSet, Finset.mem_filter, Finset.mem_univ, true_and, childrenAt]
            constructor
            · rintro ⟨δ_m, ⟨δ, ⟨a, ha, hEq_a⟩, rfl⟩, rfl⟩
              have hv_eq : ψ (projHom p hm δ) = projHom p (by rw [add_mul, one_mul] at hs_le; omega : s * d + m ≤ M) a := by
                have h := congrArg (projHom p (by rw [add_mul, one_mul]; omega : s * d + m ≤ (s + 1) * d)) hEq_a
                rw [projHom_comp, map_add, projHom_comp, hlift_proj_mid hm δ] at h
                exact h.symm
              rw [hv_eq]
              refine ⟨⟨a, ha, rfl⟩, ?_⟩
              have h0 := congrArg (projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d)) hEq_a
              rw [projHom_comp, map_add, projHom_comp, hlift_proj δ, add_zero] at h0
              rw [projHom_comp, h0]
            · rintro ⟨⟨a, ha, rfl⟩, hva⟩
              have ha_eq : projHom p hsd_le a = projHom p hsd_le a₀ := (projHom_comp p _ _ a).symm.trans hva
              obtain ⟨δ, hδ⟩ := hlift_diff a a₀ ha_eq
              have hEq_a : projHom p hs_le a = projHom p hs_le a₀ + liftMap δ := eq_add_of_sub_eq' hδ
              refine ⟨projHom p hm δ, ⟨δ, ⟨a, ha, hEq_a⟩, rfl⟩, ?_⟩
              have h := congrArg (projHom p (by rw [add_mul, one_mul]; omega : s * d + m ≤ (s + 1) * d)) hEq_a
              rw [projHom_comp, map_add, projHom_comp, hlift_proj_mid hm δ] at h
              exact h.symm
          rw [← Finset.card_image_of_injective _ hψ_inj, himg]
        set S₀ := diffSet A'' x₀
        let B_f : Fin k_sum → Finset (ZMod (p ^ d)) := fun i => diffSet H'' (y₀ i)
        have hS₀_ne : S₀.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ⟨x₀, hx₀_A, by simp [liftMap]⟩⟩⟩
        have hB_ne : ∀ i : Fin k_sum, (B_f i).Nonempty := fun i =>
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ⟨y₀ i, hy₀_H i, by simp [liftMap]⟩⟩⟩
        -- Map `S₀ + ∑ B_f` injectively into the lifts of `z` in `W mod p^((s+1)*d)`!
        let base_v : ZMod (p ^ ((s + 1) * d)) := projHom p hs_le (x₀ + u₀)
        have hsum_lifts : (S₀ + Finset.univ.sum B_f).image (fun δ => base_v + liftMap δ) ⊆
            Finset.filter (fun v => projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) v = projHom p hsd_le (x₀ + u₀))
              (W.image (projHom p hs_le)) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨δ, hδ_sum, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · -- Show `base_v + liftMap δ ∈ W.image (projHom hs_le)`
            rcases Finset.mem_add.mp hδ_sum with ⟨δ_a, hδ_a, δ_b, hδ_b, rfl⟩
            obtain ⟨a, ha_A, ha_eq⟩ := (Finset.mem_filter.mp hδ_a).2
            -- Extract tuple `δ_i ∈ B_f i` summing to `δ_b`
            have hdecomp_sum : ∀ (I : Finset (Fin k_sum)) (t : ZMod (p ^ d)),
                t ∈ I.sum B_f → ∃ g : Fin k_sum → ZMod (p ^ d), (∀ i ∈ I, g i ∈ B_f i) ∧ I.sum g = t := by
              intro I
              induction I using Finset.induction_on with
              | empty =>
                intro t ht; simp only [Finset.sum_empty] at ht
                have ht0 : t = 0 := Finset.mem_singleton.mp ht
                exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [ht0]⟩
              | @insert i I hi ih_I =>
                intro t ht
                rw [Finset.sum_insert hi, Finset.mem_add] at ht
                rcases ht with ⟨t1, ht1, t2, ht2, rfl⟩
                obtain ⟨g, hg, hgs⟩ := ih_I t2 ht2
                refine ⟨Function.update g i t1, ?_, ?_⟩
                · intro r hr
                  rw [Finset.mem_insert] at hr
                  rcases hr with rfl | hr
                  · simpa using ht1
                  · have hne : r ≠ i := fun h => hi (h ▸ hr)
                    simpa [Function.update, hne] using hg r hr
                · rw [Finset.sum_insert hi, Function.update_self]
                  congr 1
                  refine (Finset.sum_congr rfl fun r hr => ?_).trans hgs
                  have hne : r ≠ i := fun h => hi (h ▸ hr)
                  simp [Function.update, hne]
            obtain ⟨δ_vec, hδ_vec_mem, hδ_vec_sum⟩ := hdecomp_sum Finset.univ δ_b hδ_b
            have hpick_y : ∀ i : Fin k_sum, ∃ b ∈ H'', projHom p hs_le b = projHom p hs_le (y₀ i) + liftMap (δ_vec i) :=
              fun i => (Finset.mem_filter.mp (hδ_vec_mem i (Finset.mem_univ i))).2
            choose b_vec hb_H hb_eq using hpick_y
            have hsum_mem : a + ∑ i : Fin k_sum, b_vec i ∈ W :=
              Finset.add_mem_add ha_A (mem_sumsetPow_of_fun b_vec hb_H)
            refine Finset.mem_image.mpr ⟨a + ∑ i : Fin k_sum, b_vec i, hsum_mem, ?_⟩
            have hlift_finset : ∀ (I : Finset (Fin k_sum)) (f : Fin k_sum → ZMod (p ^ d)),
                liftMap (∑ i ∈ I, f i) = ∑ i ∈ I, liftMap (f i) := by
              intro I f
              induction I using Finset.induction_on with
              | empty => simp [liftMap]
              | @insert i I hi ih_I => rw [Finset.sum_insert hi, Finset.sum_insert hi, hlift_add, ih_I]
            rw [map_add, map_sum, ha_eq]
            simp_rw [hb_eq, Finset.sum_add_distrib, ← map_sum, hy₀_sum, ← hlift_finset, hδ_vec_sum, hlift_add]
            dsimp only [base_v]; rw [map_add]; abel
          · dsimp only [base_v]; rw [map_add, projHom_comp, hlift_proj δ, add_zero]
        have hcard_ge : (S₀ + Finset.univ.sum B_f).card ≤
            (Finset.filter (fun v => projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d) v = projHom p hsd_le (x₀ + u₀))
              (W.image (projHom p hs_le))).card := by
          have hinj_v : Function.Injective (fun δ : ZMod (p ^ d) => base_v + liftMap δ) :=
            (add_right_injective base_v).comp hlift_inj
          rw [← Finset.card_image_of_injective _ hinj_v]
          exact Finset.card_le_card hsum_lifts
        -- Apply `lemma_unit_step_saturation` if `j sF < d`, or trivial lower bound if `j sF = d`!
        by_cases hj_lt : j sF < d
        · have hB_sing : ∀ i : Fin k_sum, ((B_f i).image (projHom p hj_lt.le)).card = 1 := by
            intro i
            rw [hdiffSet_proj_card H'' (y₀ i) hj_lt.le]
            exact (hH''_branch sF (hj_le sF) (projHom p hsd_le (y₀ i)) (Finset.mem_image_of_mem _ (hy₀_H i))).1
          have hB_split : ∀ i : Fin k_sum, 2 ≤ ((B_f i).image (projHom p (Nat.succ_le_of_lt hj_lt))).card := by
            intro i
            rw [hdiffSet_proj_card H'' (y₀ i) (Nat.succ_le_of_lt hj_lt)]
            exact (hH''_branch sF (hj_le sF) (projHom p hsd_le (y₀ i)) (Finset.mem_image_of_mem _ (hy₀_H i))).2 hj_lt
          obtain ⟨shift, hsat_sub, hsat_card⟩ :=
            lemma_unit_step_saturation hp hj_lt S₀ hS₀_ne B_f hB_sing hB_split
          have hS0_img : (S₀.image (projHom p hj_lt.le)).card = N_bot sF := by
            rw [hdiffSet_proj_card A'' x₀ hj_lt.le]
            exact (hA''_branch sF).1 (projHom p hsd_le x₀) (Finset.mem_image_of_mem _ hx₀_A)
          have hcard_sat : N_bot sF * p ^ (d - j sF) ≤ (S₀ + Finset.univ.sum B_f).card := by
            rw [← hS0_img, ← hsat_card, ← finset_add_singleton_card _ shift]
            exact Finset.card_le_card hsat_sub
          exact le_trans hcard_sat hcard_ge
        · have hj_eq : j sF = d := by have := hj_le sF; omega
          rw [hj_eq, Nat.sub_self, pow_zero, mul_one]
          have hS0_card : S₀.card = N_bot sF := by
            have h1 := hdiffSet_proj_card A'' x₀ le_rfl
            have hid : (projHom p (le_rfl : d ≤ d) : ZMod (p ^ d) → ZMod (p ^ d)) = id := by
              ext v; change projHom p le_rfl v = v
              conv_lhs => rw [← ZMod.natCast_zmod_val v, map_natCast, ZMod.natCast_zmod_val]
            rw [hid, Finset.image_id] at h1
            rw [h1]
            have h2 := (hA''_branch sF).1 (projHom p hsd_le x₀) (Finset.mem_image_of_mem _ hx₀_A)
            rw [← h2]
            exact childrenAt_card_congr_right (congrArg (s * d + ·) hj_eq.symm) _ _ _ _ A'' _
          have hsum_ne : (Finset.univ.sum B_f).Nonempty := by
            have hne_I : ∀ (I : Finset (Fin k_sum)), (I.sum B_f).Nonempty := by
              intro I; induction I using Finset.induction_on with
              | empty => exact ⟨0, by simp⟩
              | @insert i I hi ih_I => rw [Finset.sum_insert hi]; exact (hB_ne i).add ih_I
            exact hne_I Finset.univ
          obtain ⟨t₀, ht₀⟩ := hsum_ne
          have hsub_t0 : S₀ + {t₀} ⊆ S₀ + Finset.univ.sum B_f :=
            Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr ht₀)
          have hle1 : N_bot sF ≤ (S₀ + Finset.univ.sum B_f).card := by
            rw [← hS0_card, ← finset_add_singleton_card S₀ t₀]
            exact Finset.card_le_card hsub_t0
          exact le_trans hle1 hcard_ge
      -- Multiply across fibers using `Finset.card_eq_sum_card_fiberwise`
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := projHom p (by rw [add_mul, one_mul]; omega : s * d ≤ (s + 1) * d))
        (s := W.image (projHom p hs_le))
        (t := W.image (projHom p hsd_le))
        (fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact Finset.mem_image.mpr ⟨x, hx, (projHom_comp p _ _ x).symm⟩)
      have hprod_step : (∏ i : Fin R, if i.1 < s + 1 then N_bot i * p ^ (d - j i) else 1) =
          (∏ i : Fin R, if i.1 < s then N_bot i * p ^ (d - j i) else 1) * (N_bot sF * p ^ (d - j sF)) := by
        have h1 : ∀ i : Fin R, (if i.1 < s + 1 then N_bot i * p ^ (d - j i) else 1) =
            (if i.1 < s then N_bot i * p ^ (d - j i) else 1) * (if i = sF then N_bot sF * p ^ (d - j sF) else 1) := by
          intro i
          by_cases hlt : i.1 < s
          · have hne : i ≠ sF := by intro heq; rw [heq] at hlt; exact lt_irrefl s hlt
            have hlt1 : i.1 < s + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = sF
            · subst heq; simp [sF]
            · have hlt1 : ¬ i.1 < s + 1 := by intro h; apply heq; exact Fin.ext (by dsimp [sF]; omega)
              simp [hlt, hlt1, heq]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp
      rw [hprod_step, hfib]
      calc (∏ i : Fin R, if i.1 < s then N_bot i * p ^ (d - j i) else 1) * (N_bot sF * p ^ (d - j sF))
          ≤ (W.image (projHom p hsd_le)).card * (N_bot sF * p ^ (d - j sF)) :=
            Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hs1))
        _ = ∑ _z ∈ W.image (projHom p hsd_le), (N_bot sF * p ^ (d - j sF)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ W.image (projHom p hsd_le), _ := Finset.sum_le_sum hlift_lb
  have hW_lb : ∏ s : Fin R, (N_bot s * p ^ (d - j s)) ≤ W.card := by
    have h1 := hW_level_lb R le_rfl
    have hprod_all : (∏ i : Fin R, if i.1 < R then N_bot i * p ^ (d - j i) else 1) =
        ∏ s : Fin R, (N_bot s * p ^ (d - j s)) := Finset.prod_congr rfl fun i _ => ite_eq_left i.2
    have himg_eq : (W.image (projHom p le_rfl)).card = W.card := by
      have hid : (projHom p (le_rfl : M ≤ M) : ZMod (p ^ M) → ZMod (p ^ M)) = id := by
        ext v; change projHom p le_rfl v = v
        conv_lhs => rw [← ZMod.natCast_zmod_val v, map_natCast, ZMod.natCast_zmod_val]
      rw [hid, Finset.image_id]
    rwa [hprod_all, himg_eq] at h1
  -- Step 4: 4-line backward induction on `σ`!
  let c : ℕ → ℝ := fun s =>
    ((1 / 2 : ℝ) * lam) * ∏ i : Fin R,
      if s ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else 1
  have hc_pos : ∀ s, 0 < c s := fun s => by
    dsimp only [c]
    refine mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
    split_ifs
    · have hNb : (0 : ℝ) < (N_bot i : ℝ) := Nat.cast_pos.mpr (hN_pos i).1
      have hNt : (0 : ℝ) < (N_top i : ℝ) := Nat.cast_pos.mpr (hN_pos i).2
      have hZ := hZ_pos i (j i) (hj_le i)
      positivity
    · norm_num
  have hback : ∀ t : ℕ, (ht : t ≤ R) →
      ∀ z ∈ A''.image (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R t))),
        c (R - t) ≤ projDist p (Nat.mul_le_mul_right d (Nat.sub_le R t)) σ z := by
    intro t
    induction t with
    | zero =>
      intro _ z hz
      have hcR : c (R - 0) = (1 / 2 : ℝ) * lam := by
        dsimp only [c]; rw [Nat.sub_zero]
        have h1 : ∀ i : Fin R, (if R ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else (1 : ℝ)) = 1 :=
          fun i => ite_eq_right (not_le_of_gt i.2)
        rw [Finset.prod_eq_one (fun i _ => h1 i), mul_one]
      rw [hcR]
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      have hsub0 : (R - 0) * d = M := by simp [M]
      have hproj_eq : projDist p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) σ
          (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) a) = σ a := by
        have hbij : (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0)) : ZMod (p ^ M) → ZMod (p ^ ((R - 0) * d))) =
            (zmodRingEquivOfEq (congrArg (p ^ ·) hsub0.symm) : ZMod (p ^ M) → ZMod (p ^ ((R - 0) * d))) := by
          ext x
          conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
          conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        change mapDist (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R 0))) σ _ = σ a
        rw [hbij]
        change mapDist (zmodRingEquivOfEq (congrArg (p ^ ·) hsub0.symm)).toEquiv σ _ = σ a
        rw [mapDist_equiv_apply]; simp
      rw [hproj_eq]
      exact hA'_lb a (hA''_sub ha)
    | succ t ih =>
      intro ht1 z hz
      let s_nat := R - (t + 1)
      have hs_lt : s_nat < R := by omega
      set sF : Fin R := ⟨s_nat, hs_lt⟩
      have hsucc_eq : s_nat + 1 = R - t := by omega
      have hs1_le : (s_nat + 1) * d ≤ M := Nat.mul_le_mul_right d hs_lt
      have hmid_le : s_nat * d + j sF ≤ M := add_mul_le_mul_of_lt hs_lt (hj_le sF)
      have hsd_le : s_nat * d ≤ M := Nat.mul_le_mul_right d hs_lt.le
      -- Lower bound on `projDist σ w` for every `w ∈ childrenAt (s_nat*d) (s_nat*d + j sF) A'' z`
      have hw_lb : ∀ w ∈ childrenAt p M (by omega : s_nat * d ≤ s_nat * d + j sF) hmid_le A'' z,
          (N_top sF : ℝ) * c (s_nat + 1) ≤ projDist p hmid_le σ w := by
        intro w hw
        have hw_img : w ∈ A''.image (projHom p hmid_le) := (Finset.mem_filter.mp hw).1
        set Ch_top := childrenAt p M (by have := hj_le sF; rw [add_mul, one_mul]; omega : s_nat * d + j sF ≤ (s_nat + 1) * d) hs1_le A'' w
        have hCh_card : Ch_top.card = N_top sF := (hA''_branch sF).2 w hw_img
        have hproj_sum : projDist p hmid_le σ w =
            ∑ y : ZMod (p ^ ((s_nat + 1) * d)),
              if projHom p (by have := hj_le sF; rw [add_mul, one_mul]; omega : s_nat * d + j sF ≤ (s_nat + 1) * d) y = w then
                projDist p hs1_le σ y else 0 := by
          have hcomp : projDist p (by have := hj_le sF; rw [add_mul, one_mul]; omega : s_nat * d + j sF ≤ (s_nat + 1) * d)
              (projDist p hs1_le σ) = projDist p hmid_le σ := projDist_comp p _ _ σ
          rw [← hcomp]; rfl
        rw [hproj_sum, ← Finset.sum_filter]
        have hsub_ch : Ch_top ⊆ Finset.univ.filter (fun y : ZMod (p ^ ((s_nat + 1) * d)) =>
            projHom p (by have := hj_le sF; rw [add_mul, one_mul]; omega : s_nat * d + j sF ≤ (s_nat + 1) * d) y = w) := by
          intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
        have hy_lb : ∀ y ∈ Ch_top, c (s_nat + 1) ≤ projDist p hs1_le σ y := by
          intro y hy
          have hy_img : y ∈ A''.image (projHom p hs1_le) := (Finset.mem_filter.mp hy).1
          let e_lvl : ZMod (p ^ ((s_nat + 1) * d)) ≃+* ZMod (p ^ ((R - t) * d)) :=
            zmodRingEquivOfEq (congrArg (p ^ ·) (congrArg (· * d) hsucc_eq))
          have hcast_img : e_lvl y ∈ A''.image (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R t))) := by
            rcases Finset.mem_image.mp hy_img with ⟨x, hx, rfl⟩
            refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
            change projHom p _ x = e_lvl (projHom p _ x)
            conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
            conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
          have hcast_pmf : projDist p hs1_le σ y =
              projDist p (Nat.mul_le_mul_right d (Nat.sub_le R t)) σ (e_lvl y) := by
            have h1 : projDist p (Nat.mul_le_mul_right d (Nat.sub_le R t)) σ =
                mapDist e_lvl.toEquiv (projDist p hs1_le σ) := by
              unfold projDist; rw [← mapDist_comp]; congr 1; ext x
              change projHom p _ x = e_lvl (projHom p _ x)
              conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
              conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
            rw [h1, mapDist_equiv_apply]; simp
          rw [hcast_pmf]
          have hih := ih (Nat.le_of_succ_le ht1) (e_lvl y) hcast_img
          rw [congrArg c hsucc_eq]
          exact hih
        calc (N_top sF : ℝ) * c (s_nat + 1)
            = ∑ _y ∈ Ch_top, c (s_nat + 1) := by rw [Finset.sum_const, nsmul_eq_mul, hCh_card]
          _ ≤ ∑ y ∈ Ch_top, projDist p hs1_le σ y := Finset.sum_le_sum hy_lb
          _ ≤ ∑ y ∈ Finset.univ.filter _, projDist p hs1_le σ y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_ch fun y _ _ => (projDist p hs1_le σ).nonneg y
      -- Sum `k`-th powers over `Ch_bot := childrenAt (s_nat*d) (s_nat*d + j sF) A'' z` and apply `hZ_ceil`
      set Ch_bot := childrenAt p M (by omega : s_nat * d ≤ s_nat * d + j sF) hmid_le A'' z
      have hCh_bot_card : Ch_bot.card = N_bot sF := (hA''_branch sF).1 z hz
      have hNb_pos : (0 : ℝ) < (N_bot sF : ℝ) := Nat.cast_pos.mpr (hN_pos sF).1
      have hNt_pos : (0 : ℝ) < (N_top sF : ℝ) := Nat.cast_pos.mpr (hN_pos sF).2
      have hZ_s_pos : 0 < Z_bound sF (j sF) := hZ_pos sF (j sF) (hj_le sF)
      have hz_pos : 0 < projDist p hsd_le σ z := by
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by rw [hCh_bot_card]; exact (hN_pos sF).1)
        have hcomp : projDist p (by omega : s_nat * d ≤ s_nat * d + j sF) (projDist p hmid_le σ) = projDist p hsd_le σ :=
          projDist_comp p _ _ σ
        rw [← hcomp, projDist, mapDist_apply]
        have hle : projDist p hmid_le σ w₀ ≤ ∑ w : ZMod (p ^ (s_nat * d + j sF)),
            if projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z then projDist p hmid_le σ w else 0 := by
          have hwz : projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w₀ = z := (Finset.mem_filter.mp hw₀).2
          calc projDist p hmid_le σ w₀
              = (if projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w₀ = z then projDist p hmid_le σ w₀ else 0) := by simp [hwz]
            _ ≤ ∑ w : ZMod (p ^ (s_nat * d + j sF)),
                  if projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z then projDist p hmid_le σ w else 0 :=
                Finset.single_le_sum
                  (f := fun w : ZMod (p ^ (s_nat * d + j sF)) =>
                    if projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z then projDist p hmid_le σ w else 0)
                  (fun w _ => by by_cases h : projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z <;> simp [h, (projDist p hmid_le σ).nonneg w])
                  (Finset.mem_univ w₀)
        exact lt_of_lt_of_le (mul_pos hNt_pos (hc_pos (s_nat + 1))) (le_trans (hw_lb w₀ hw₀) hle)
      -- Fiber sum identity: `∑_{w → z} (projDist σ w)^k = (projDist σ z)^k * lkSum k (blockCondDist σ z)`
      have hfib_k : ∑ w ∈ Finset.univ.filter (fun w : ZMod (p ^ (s_nat * d + j sF)) =>
            projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z), (projDist p hmid_le σ w) ^ k =
          (projDist p hsd_le σ z) ^ k * lkSum k (blockCondDist hmid_le σ z) := by
        have hbij : (Finset.univ.filter (fun w : ZMod (p ^ (s_nat * d + j sF)) =>
            projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z)) =
            Finset.univ.image (fun d_el : ZMod (p ^ j sF) => (projBlockEquiv p (s_nat * d) (j sF)).symm (z, d_el)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw
            refine ⟨(projBlockEquiv p (s_nat * d) (j sF) w).2, ?_⟩
            have hfst : (projBlockEquiv p (s_nat * d) (j sF) w).1 = z := hw
            rw [← hfst, Equiv.symm_apply_apply]
          · rintro ⟨d_el, rfl⟩
            exact congrArg Prod.fst ((projBlockEquiv p (s_nat * d) (j sF)).apply_symm_apply (z, d_el))
        rw [hbij, Finset.sum_image (fun a _ b _ h => congrArg Prod.snd ((projBlockEquiv p _ _).symm.injective h))]
        rw [lkSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_el _ => ?_
        have hpmf : projDist p hmid_le σ ((projBlockEquiv p (s_nat * d) (j sF)).symm (z, d_el)) =
            projDist p hsd_le σ z * blockCondDist hmid_le σ z d_el := by
          unfold blockCondDist
          rw [mapDist_apply, Finset.mul_sum]
          have hterm : ∀ x : ZMod (p ^ M),
              projDist p hsd_le σ z *
                (if digitBlock p M (s_nat * d) (j sF) x = d_el then condDist (projHom p hsd_le) σ z x else 0) =
              if projHom p hmid_le x = (projBlockEquiv p (s_nat * d) (j sF)).symm (z, d_el) then σ x else 0 := by
            intro x
            rw [condDist_apply_of_pos _ _ hz_pos x]
            have hiff : (digitBlock p M (s_nat * d) (j sF) x = d_el ∧ projHom p hsd_le x = z) ↔
                projHom p hmid_le x = (projBlockEquiv p (s_nat * d) (j sF)).symm (z, d_el) := by
              rw [Equiv.eq_symm_apply]
              have hpair : projBlockEquiv p (s_nat * d) (j sF) (projHom p hmid_le x) =
                  (projHom p hsd_le x, digitBlock p M (s_nat * d) (j sF) x) := by
                ext
                · exact projHom_comp p _ _ x
                · exact digitBlock_projHom hmid_le x
              rw [hpair, Prod.mk.injEq, and_comm]
            by_cases h1 : digitBlock p M (s_nat * d) (j sF) x = d_el
            · by_cases h2 : projHom p hsd_le x = z
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
                exact mul_div_cancel₀ _ hz_pos.ne'
              · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (mt hiff.mpr fun h => h2 h.2), mul_zero]
            · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr fun h => h1 h.1), mul_zero]
          simp_rw [hterm]; rfl
        rw [hpmf, Real.mul_rpow hz_pos.le ((blockCondDist hmid_le σ z).nonneg d_el)]
      have hsub_bot : Ch_bot ⊆ Finset.univ.filter (fun w : ZMod (p ^ (s_nat * d + j sF)) =>
          projHom p (by omega : s_nat * d ≤ s_nat * d + j sF) w = z) := by
        intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
      have hcs1_pos : 0 < c (s_nat + 1) := hc_pos (s_nat + 1)
      have hpow_lb : (N_bot sF : ℝ) * ((N_top sF : ℝ) * c (s_nat + 1)) ^ k ≤
          (projDist p hsd_le σ z) ^ k * Z_bound sF (j sF) := by
        calc (N_bot sF : ℝ) * ((N_top sF : ℝ) * c (s_nat + 1)) ^ k
            = ∑ _w ∈ Ch_bot, ((N_top sF : ℝ) * c (s_nat + 1)) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, hCh_bot_card]
          _ ≤ ∑ w ∈ Ch_bot, (projDist p hmid_le σ w) ^ k := Finset.sum_le_sum fun w hw =>
              Real.rpow_le_rpow (mul_nonneg hNt_pos.le hcs1_pos.le) (hw_lb w hw) hk0.le
          _ ≤ ∑ w ∈ Finset.univ.filter _, (projDist p hmid_le σ w) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_bot fun w _ _ => Real.rpow_nonneg ((projDist p hmid_le σ).nonneg w) k
          _ = (projDist p hsd_le σ z) ^ k * lkSum k (blockCondDist hmid_le σ z) := hfib_k
          _ ≤ (projDist p hsd_le σ z) ^ k * Z_bound sF (j sF) :=
              mul_le_mul_of_nonneg_left (hZ_ceil sF (j sF) (hj_le sF) z hz_pos) (Real.rpow_nonneg hz_pos.le k)
      have hc_step : c s_nat = (N_bot sF : ℝ) ^ (1 / k) * (N_top sF : ℝ) * (Z_bound sF (j sF)) ^ (-(1 / k)) * c (s_nat + 1) := by
        dsimp only [c]
        have hprod_step : (∏ i : Fin R, if s_nat ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else 1) =
            ((N_bot sF : ℝ) ^ (1 / k) * (N_top sF : ℝ) * (Z_bound sF (j sF)) ^ (-(1 / k))) *
            ∏ i : Fin R, if s_nat + 1 ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else 1 := by
          have h1 : ∀ i : Fin R, (if s_nat ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else 1) =
              (if i = sF then ((N_bot sF : ℝ) ^ (1 / k) * (N_top sF : ℝ) * (Z_bound sF (j sF)) ^ (-(1 / k))) else 1) *
              (if s_nat + 1 ≤ i.1 then ((N_bot i : ℝ) ^ (1 / k) * (N_top i : ℝ) * (Z_bound i (j i)) ^ (-(1 / k))) else 1) := by
            intro i
            by_cases heq : i = sF
            · subst heq; simp [sF]
            · have hne : i.1 ≠ s_nat := fun h => heq (Fin.ext h)
              have hiff : s_nat ≤ i.1 ↔ s_nat + 1 ≤ i.1 := by omega
              by_cases hle : s_nat + 1 ≤ i.1
              · simp [heq, hle, hiff.mpr hle]
              · simp [heq, hle, mt hiff.mp hle]
          simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq']
          simp
        rw [hprod_step]; ring
      rw [hc_step]
      have hdiv_Z : (N_bot sF : ℝ) * ((N_top sF : ℝ) * c (s_nat + 1)) ^ k * (Z_bound sF (j sF))⁻¹ ≤
          (projDist p hsd_le σ z) ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hpow_lb (inv_nonneg.mpr hZ_s_pos.le)
        rw [mul_assoc ((projDist p hsd_le σ z) ^ k), mul_inv_cancel₀ hZ_s_pos.ne', mul_one] at h1
        exact h1
      have hntc_nn : 0 ≤ (N_top sF : ℝ) * c (s_nat + 1) := mul_nonneg hNt_pos.le hcs1_pos.le
      have hprod_nn : 0 ≤ (N_bot sF : ℝ) * ((N_top sF : ℝ) * c (s_nat + 1)) ^ k :=
        mul_nonneg hNb_pos.le (Real.rpow_nonneg hntc_nn k)
      have hrpow := Real.rpow_le_rpow (mul_nonneg hprod_nn (inv_nonneg.mpr hZ_s_pos.le)) hdiv_Z (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [← Real.rpow_mul hz_pos.le, mul_one_div_cancel hk0.ne', Real.rpow_one,
          Real.mul_rpow hprod_nn (inv_nonneg.mpr hZ_s_pos.le),
          Real.mul_rpow hNb_pos.le (Real.rpow_nonneg hntc_nn k),
          ← Real.rpow_mul hntc_nn, mul_one_div_cancel hk0.ne', Real.rpow_one,
          Real.inv_rpow hZ_s_pos.le, ← Real.rpow_neg hZ_s_pos.le] at hrpow
      linarith
  -- Specialize `hback` at `t = R` (`c 0 ≤ 1`) and unroll to `(1.5)`!
  have hc0_le1 : c 0 ≤ 1 := by
    have h0_mem : (0 : ZMod (p ^ ((R - R) * d))) ∈ A''.image (projHom p (Nat.mul_le_mul_right d (Nat.sub_le R R))) := by
      obtain ⟨x, hx⟩ := hA''_ne
      have : projHom p (Nat.mul_le_mul_right d (Nat.sub_le R R)) x = 0 := by
        have : Subsingleton (ZMod (p ^ ((R - R) * d))) := by rw [Nat.sub_self, zero_mul, pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      exact Finset.mem_image.mpr ⟨x, hx, this⟩
    have h1 := hback R le_rfl 0 h0_mem
    have hle1 : projDist p (Nat.mul_le_mul_right d (Nat.sub_le R R)) σ 0 ≤ 1 := (projDist p _ σ).le_one 0
    have hc_eq : c (R - R) = c 0 := by rw [Nat.sub_self]
    linarith
  have hA''_pos : (0 : ℝ) < (A''.card : ℝ) := Nat.cast_pos.mpr hA''_ne.card_pos
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'.card_pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  -- Algebraic unrolling of `c 0 ≤ 1` + Step 3
  have hc0_eq : c 0 = ((1 / 2 : ℝ) * lam) *
      ∏ s : Fin R, ((N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) * (Z_bound s (j s)) ^ (-(1 / k))) := by
    dsimp only [c]; refine congrArg _ (Finset.prod_congr rfl fun s _ => by simp)
  have hprod_A'' : (A''.card : ℝ) = (∏ s : Fin R, (N_bot s : ℝ)) * (∏ s : Fin R, (N_top s : ℝ)) := by
    rw [hA''_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => Nat.cast_mul _ _
  have hNtop_inv_bound : ∏ s : Fin R, ((N_top s : ℝ)⁻¹) ≤
      (((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow k_sum H).card : ℝ) / (A'.card : ℝ)) *
        ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ))) := by
    have hW_sub : W ⊆ A' + sumsetPow k_sum H := Finset.add_subset_add hA''_sub (sumsetPow_mono hH''_sub k_sum)
    have hW_le_AH : (W.card : ℝ) ≤ ((A' + sumsetPow k_sum H).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hW_sub)
    have hW_lb_R : (∏ s : Fin R, (N_bot s : ℝ)) * (∏ s : Fin R, ((p : ℝ) ^ (d - j s))) ≤ (W.card : ℝ) := by
      have hcast : ((∏ s : Fin R, (N_bot s * p ^ (d - j s)) : ℕ) : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr hW_lb
      rw [Nat.cast_prod] at hcast
      refine le_trans (le_of_eq ?_) hcast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => by rw [Nat.cast_mul, Nat.cast_pow]
    have hA''_inv : (A''.card : ℝ)⁻¹ ≤ ((4 * L'_d : ℕ) : ℝ) ^ R / (A'.card : ℝ) := by
      have h1 : (A'.card : ℝ) ≤ ((4 * L'_d : ℕ) : ℝ) ^ R * (A''.card : ℝ) := by exact_mod_cast hA'_card_ub
      rw [le_div_iff₀ hA'_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hA''_pos.le)
      rw [mul_comm (((4 * L'_d : ℕ) : ℝ) ^ R), ← mul_assoc, inv_mul_cancel₀ hA''_pos.ne', one_mul] at h2
      exact h2
    have hprod_Nbot_eq : ∏ s : Fin R, ((N_top s : ℝ)⁻¹) = (∏ s : Fin R, (N_bot s : ℝ)) * (A''.card : ℝ)⁻¹ := by
      rw [hprod_A'', mul_inv, Finset.prod_inv_distrib]
      have hNb_ne : (∏ s : Fin R, (N_bot s : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun s _ => Nat.cast_pos.mpr (hN_pos s).1).ne'
      field_simp [hNb_ne]
    have hprod_p_cancel : (∏ s : Fin R, ((p : ℝ) ^ (d - j s))) * (∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ)))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun s _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add hp_posR, add_neg_cancel, Real.rpow_zero]
    have hNb_le : ∏ s : Fin R, (N_bot s : ℝ) ≤ (W.card : ℝ) * ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right hW_lb_R
        (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin R))) fun s _ =>
          Real.rpow_nonneg hp_posR.le (-((d - j s : ℕ) : ℝ)))
      rwa [mul_assoc, hprod_p_cancel, mul_one] at h1
    rw [hprod_Nbot_eq]
    calc (∏ s : Fin R, (N_bot s : ℝ)) * (A''.card : ℝ)⁻¹
        ≤ ((W.card : ℝ) * ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ)))) * (((4 * L'_d : ℕ) : ℝ) ^ R / (A'.card : ℝ)) :=
          mul_le_mul hNb_le hA''_inv (inv_nonneg.mpr hA''_pos.le) (by positivity)
      _ ≤ (((A' + sumsetPow k_sum H).card : ℝ) * ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ)))) * (((4 * L'_d : ℕ) : ℝ) ^ R / (A'.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW_le_AH (Finset.prod_nonneg fun s _ => Real.rpow_nonneg hp_posR.le _)) (by positivity)
      _ = (((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow k_sum H).card : ℝ) / (A'.card : ℝ)) *
            ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ))) := by ring
  refine ⟨j, A'', hj_le, hA''_sub, hA''_ne, ?_, ?_, ?_⟩
  · have hcast : (H.card : ℝ) ≤ (((2 * L_d) ^ R * p ^ (∑ s : Fin R, (d - j s)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hH_card_ub
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hcast
  · have hcast : (A'.card : ℝ) ≤ (((4 * L'_d) ^ R * A''.card : ℕ) : ℝ) := Nat.cast_le.mpr hA'_card_ub
    rwa [Nat.cast_mul, Nat.cast_pow] at hcast
  · -- Final 4-line rearrangement from `c 0 ≤ 1` and `hNtop_inv_bound`
    have hA''_rpow : (A''.card : ℝ) ^ (1 / k) =
        (∏ s : Fin R, (N_bot s : ℝ) ^ (1 / k)) * (∏ s : Fin R, (N_top s : ℝ) ^ (1 / k)) := by
      rw [hprod_A'', Real.mul_rpow (Finset.prod_nonneg fun s _ => Nat.cast_nonneg _)
            (Finset.prod_nonneg fun s _ => Nat.cast_nonneg _),
          finset_prod_rpow _ _ (fun s _ => Nat.cast_nonneg _),
          finset_prod_rpow _ _ (fun s _ => Nat.cast_nonneg _)]
    have hfactor : lam * (A''.card : ℝ) ^ (1 / k) =
        (2 * c 0) * (∏ s : Fin R, ((N_top s : ℝ)⁻¹)) ^ ((k - 1) / k) *
          ∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k) := by
      rw [hA''_rpow, hc0_eq, finset_prod_rpow _ _ (fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hprod_all : (∏ s : Fin R, ((N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) * (Z_bound s (j s)) ^ (-(1 / k)))) *
            (∏ s : Fin R, ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k)) *
            (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k)) =
          (∏ s : Fin R, (N_bot s : ℝ) ^ (1 / k)) * (∏ s : Fin R, (N_top s : ℝ) ^ (1 / k)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => ?_
        have hNt : (0 : ℝ) < (N_top s : ℝ) := Nat.cast_pos.mpr (hN_pos s).2
        have hZ := hZ_pos s (j s) (hj_le s)
        have hZ_cancel : (Z_bound s (j s)) ^ (-(1 / k)) * (Z_bound s (j s)) ^ (1 / k) = 1 := by
          rw [← Real.rpow_add hZ, neg_add_cancel, Real.rpow_zero]
        have hNt_cancel : (N_top s : ℝ) * ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k) = (N_top s : ℝ) ^ (1 / k) := by
          rw [Real.inv_rpow hNt.le, ← Real.rpow_neg hNt.le]
          conv_lhs => arg 1; rw [← Real.rpow_one (N_top s : ℝ)]
          rw [← Real.rpow_add hNt]
          congr 1; field_simp [hk0.ne']; ring
        calc (N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) * (Z_bound s (j s)) ^ (-(1 / k)) *
              ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k) * (Z_bound s (j s)) ^ (1 / k)
            = (N_bot s : ℝ) ^ (1 / k) * ((N_top s : ℝ) * ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k)) *
                ((Z_bound s (j s)) ^ (-(1 / k)) * (Z_bound s (j s)) ^ (1 / k)) := by ring
          _ = (N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) ^ (1 / k) := by rw [hNt_cancel, hZ_cancel, mul_one]
      calc lam * ((∏ s : Fin R, (N_bot s : ℝ) ^ (1 / k)) * (∏ s : Fin R, (N_top s : ℝ) ^ (1 / k)))
          = lam * ((∏ s : Fin R, ((N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) * (Z_bound s (j s)) ^ (-(1 / k)))) *
              (∏ s : Fin R, ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k)) *
              (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k))) := by rw [hprod_all]
        _ = (2 * ((1 / 2 : ℝ) * lam * ∏ s : Fin R, ((N_bot s : ℝ) ^ (1 / k) * (N_top s : ℝ) * (Z_bound s (j s)) ^ (-(1 / k))))) *
              (∏ s : Fin R, ((N_top s : ℝ)⁻¹) ^ ((k - 1) / k)) *
              (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k)) := by ring
    have hrpow_Ntop := Real.rpow_le_rpow
      (Finset.prod_nonneg fun s _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      hNtop_inv_bound (show (0 : ℝ) ≤ (k - 1) / k by exact div_nonneg (by linarith) hk0.le)
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun s _ => Real.rpow_nonneg hp_posR.le _),
        finset_prod_rpow _ _ (fun s _ => Real.rpow_nonneg hp_posR.le _)] at hrpow_Ntop
    have hp_rpow : ∏ s : Fin R, ((p : ℝ) ^ (-((d - j s : ℕ) : ℝ))) ^ ((k - 1) / k) =
        ∏ s : Fin R, (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← Real.rpow_mul hp_posR.le]; congr 1; ring
    rw [hp_rpow] at hrpow_Ntop
    rw [hfactor]
    calc (2 * c 0) * (∏ s : Fin R, ((N_top s : ℝ)⁻¹)) ^ ((k - 1) / k) * (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k))
        ≤ 2 * (∏ s : Fin R, ((N_top s : ℝ)⁻¹)) ^ ((k - 1) / k) * (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k)) := by
          have h2c : 2 * c 0 ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c (by positivity))
            (Finset.prod_nonneg fun s _ => Real.rpow_nonneg (hZ_pos s (j s) (hj_le s)).le _)
      _ ≤ 2 * ((((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow k_sum H).card : ℝ) / (A'.card : ℝ)) ^ ((k - 1) / k) *
            ∏ s : Fin R, (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ))) *
            (∏ s : Fin R, (Z_bound s (j s)) ^ (1 / k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_Ntop (by norm_num))
            (Finset.prod_nonneg fun s _ => Real.rpow_nonneg (hZ_pos s (j s) (hj_le s)).le _)
      _ = 2 * ((((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow k_sum H).card : ℝ) / (A'.card : ℝ)) ^ ((k - 1) / k)) *
            ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ))) := by
          rw [Finset.prod_mul_distrib]; ring

/-! ## Section 3: Zero-Exception All-Odd-`q` Exact `L^k`-Dimension Crown Jewels & Corollaries -/

/-! ### Subsection 3.1: Fekete Limits for `projMomentZ` and `projPhi` -/

/-- Exact Fekete `L^k`-dimension rate `τ_k` of `projSyrDist q p r m hdiv`. -/
noncomputable def projLkDim {q u p r : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) : ℝ :=
  let hsub : Submultiplicative (fun m : ℕ => projMomentZ q p r m hdiv k) :=
    fun a b => lemma_proj_momentZ_submultiplicative hq hq_odd hp_odd hcop hdiv hk a b
  (-Real.log hsub.lim) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))

/-- Exact Fekete fixed-`L` Minkowski rate `φ_k^{(L)}` of `projPhi q p r L n hL k`. -/
noncomputable def projPhiRate {q u p r L : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) : ℝ :=
  let hsub : Submultiplicative (fun n : ℕ => projPhi q p r L n hL k) :=
    fun a b => lemma_projPhi_submultiplicative hq hp hp_odd hcop hL hk a b
  (-k * Real.log hsub.lim) / ((k - 1) * (L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ))

private lemma projMomentZ_nonneg (q p r m : ℕ) [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) (k : ℝ) :
    0 ≤ projMomentZ q p r m hdiv k := by
  rw [projMomentZ_eq_lkSum]; exact lkSum_nonneg k _

private lemma projMomentZ_le_one {q p r m : ℕ} [NeZero q] [NeZero p] (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) :
    projMomentZ q p r m hdiv k ≤ 1 := by
  rw [projMomentZ_eq_lkSum]; exact lkSum_le_one hk.le _

private lemma projLkDim_props {q u p r : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hr : 1 ≤ r) (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) :
    let τ := projLkDim hq hq_odd hp_odd hcop hdiv hk
    0 ≤ τ ∧
    τ ≤ min 1 (Real.log (2 ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))) ∧
    Filter.Tendsto
      (fun m : ℕ => -Real.log (projMomentZ q p r m hdiv k) /
        ((k - 1) * (m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)))
      Filter.atTop (nhds τ) := by
  dsimp only
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hpr3 : 3 ≤ p ^ r :=
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hu1 : 1 ≤ u := by
    by_contra hu0; have : u = 0 := by omega
    rw [this, zero_mul] at hq; rw [hq] at hq_odd; exact absurd hq_odd (by decide)
  have hq3 : 3 ≤ q := by rw [hq]; exact le_trans hpr3 (Nat.le_mul_of_pos_left _ hu1)
  have hpr_gt1 : 1 < p ^ r := by omega
  have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hpr_gt1)
  have h2k_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ k := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  let hsub : Submultiplicative (fun m : ℕ => projMomentZ q p r m hdiv k) :=
    fun a b => lemma_proj_momentZ_submultiplicative hq hq_odd hp_odd hcop hdiv hk a b
  have htend_rpow : Filter.Tendsto (fun m : ℕ => (projMomentZ q p r m hdiv k) ^ (m : ℝ)⁻¹)
      Filter.atTop (nhds hsub.lim) :=
    hsub.tendsto_lim (fun m => projMomentZ_nonneg q p r m hdiv k)
  have hle1 : ∀ᶠ m : ℕ in Filter.atTop, (projMomentZ q p r m hdiv k) ^ (m : ℝ)⁻¹ ≤ 1 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    exact Real.rpow_le_one (projMomentZ_nonneg q p r m hdiv k) (projMomentZ_le_one hdiv hk) (by positivity)
  have hge_pr : ∀ᶠ m : ℕ in Filter.atTop,
      ((p ^ r : ℕ) : ℝ) ^ (-(k - 1)) ≤ (projMomentZ q p r m hdiv k) ^ (m : ℝ)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 := le_trans (le_max_left _ _) (projMomentZ_ge_max (m := m) hq_odd hq3 hdiv hk)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hpr_pos.le m) _) h1 (inv_nonneg.mpr hm_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpr_pos.le, ← Real.rpow_mul hpr_pos.le] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; field_simp [hm_pos.ne']
  have hge_2k : ∀ᶠ m : ℕ in Filter.atTop,
      (2 ^ k - 1) ^ (-1 : ℝ) ≤ (projMomentZ q p r m hdiv k) ^ (m : ℝ)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 := le_trans (le_max_right _ _) (projMomentZ_ge_max (m := m) hq_odd hq3 hdiv hk)
    have h2 := Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg h2k_pos.le m)) h1 (inv_nonneg.mpr hm_pos.le)
    rw [Real.inv_rpow (pow_nonneg h2k_pos.le m), ← Real.rpow_neg (pow_nonneg h2k_pos.le m),
        ← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; field_simp [hm_pos.ne']
  have hlim_le1 : hsub.lim ≤ 1 := le_of_tendsto htend_rpow hle1
  have hlim_ge_pr : ((p ^ r : ℕ) : ℝ) ^ (-(k - 1)) ≤ hsub.lim := ge_of_tendsto htend_rpow hge_pr
  have hlim_ge_2k : (2 ^ k - 1) ^ (-1 : ℝ) ≤ hsub.lim := ge_of_tendsto htend_rpow hge_2k
  have hlim_pos : 0 < hsub.lim := lt_of_lt_of_le (Real.rpow_pos_of_pos hpr_pos _) hlim_ge_pr
  have hdenom_pos : 0 < (k - 1) * Real.log ((p ^ r : ℕ) : ℝ) := mul_pos (by linarith) hlogpr_pos
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ (-Real.log hsub.lim) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))
    have hlog_le0 : Real.log hsub.lim ≤ 0 := Real.log_nonpos hlim_pos.le hlim_le1
    exact div_nonneg (by linarith) hdenom_pos.le
  · change (-Real.log hsub.lim) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)) ≤ _
    refine le_min ?_ ?_
    · rw [div_le_one hdenom_pos]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpr_pos _) hlim_ge_pr
      rw [Real.log_rpow hpr_pos] at hlog
      linarith
    · rw [div_le_div_iff_of_pos_right hdenom_pos]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos h2k_pos _) hlim_ge_2k
      rw [Real.log_rpow h2k_pos] at hlog
      linarith
  · have htend_log : Filter.Tendsto
        (fun m : ℕ => -Real.log ((projMomentZ q p r m hdiv k) ^ (m : ℝ)⁻¹) /
          ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)))
        Filter.atTop (nhds (-Real.log hsub.lim / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)))) :=
      (((Real.continuousAt_log hlim_pos.ne').tendsto.comp htend_rpow).neg).div_const _
    refine htend_log.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hZ_pos : 0 < projMomentZ q p r m hdiv k :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (pow_pos hpr_pos m) _) (le_trans (le_max_left _ _) (projMomentZ_ge_max (m := m) hq_odd hq3 hdiv hk))
    rw [Real.log_rpow hZ_pos]
    field_simp [hm_pos.ne', (show k - 1 ≠ 0 by linarith), hlogpr_pos.ne']

private lemma projPhiRate_props {q u p r L : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q) (hp : Nat.Prime p) (hp_odd : Odd p)
    (hcop : Nat.Coprime u p) (hr : 1 ≤ r) (hdiv : p ^ r ∣ q) (hL : 1 ≤ L)
    {k : ℝ} (hk : 1 < k) :
    let φ := projPhiRate hq hp hp_odd hcop hL hk
    0 ≤ φ ∧
    φ ≤ projLkDim hq hq_odd hp_odd hcop hdiv hk ∧
    (∀ n : ℕ, 1 ≤ n →
      (p : ℝ) ^ (-φ * ((k - 1) / k) * ((n * (r * L) : ℕ) : ℝ)) ≤ projPhi q p r L n hL k) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      projPhi q p r L n hL k ≤ C * (p : ℝ) ^ (-(φ - ε) * ((k - 1) / k) * ((n * (r * L) : ℕ) : ℝ))) := by
  dsimp only
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hpr_gt1 : 1 < p ^ r :=
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hpr_gt1)
  have hlogpr_eq : Real.log ((p ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let hsub_P : Submultiplicative (fun n : ℕ => projPhi q p r L n hL k) :=
    fun a b => lemma_projPhi_submultiplicative hq hp hp_odd hcop hL hk a b
  let hsub_Z : Submultiplicative (fun m : ℕ => projMomentZ q p r m hdiv k) :=
    fun a b => lemma_proj_momentZ_submultiplicative hq hq_odd hp_odd hcop hdiv hk a b
  have htend_P : Filter.Tendsto (fun n : ℕ => (projPhi q p r L n hL k) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds hsub_P.lim) :=
    hsub_P.tendsto_lim (fun n => (projPhi_pos q p r L n hL hk).le)
  have hP_le1 : hsub_P.lim ≤ 1 := le_of_tendsto htend_P (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
    Real.rpow_le_one (projPhi_pos q p r L n hL hk).le (projPhi_le_one q p r L n hL hk.le) (by positivity)⟩)
  have hP_ge_pow : (p : ℝ) ^ (-(k - 1) / k * ((r * L : ℕ) : ℝ)) ≤ hsub_P.lim := by
    refine ge_of_tendsto htend_P (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := projPhi_ge_pow_neg q p r L n hL hk
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hp_pos.le _) _) h1 (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1; push_cast; field_simp [hn_pos.ne']
  have hPlim_pos : 0 < hsub_P.lim := lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hP_ge_pow
  have hPlim_eq_rpow : hsub_P.lim =
      (p : ℝ) ^ (-projPhiRate hq hp hp_odd hcop hL hk * ((k - 1) / k) * ((r * L : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hp_pos]
    have hexp : Real.log (p : ℝ) * (-projPhiRate hq hp hp_odd hcop hL hk * ((k - 1) / k) * ((r * L : ℕ) : ℝ)) =
        Real.log hsub_P.lim := by
      unfold projPhiRate; dsimp only
      rw [hlogpr_eq, Nat.cast_mul]
      field_simp [hk0.ne', hk1.ne', hL_pos.ne', hlogp_pos.ne', (show (r : ℝ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0))]
    rw [hexp, Real.exp_log hPlim_pos]
  have hφ_nn : 0 ≤ projPhiRate hq hp hp_odd hcop hL hk := by
    unfold projPhiRate; dsimp only
    have hlog_le0 : Real.log hsub_P.lim ≤ 0 := Real.log_nonpos hPlim_pos.le hP_le1
    have hnum : 0 ≤ -k * Real.log hsub_P.lim := by nlinarith
    have hden : 0 < (k - 1) * (L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ) := mul_pos (mul_pos hk1 hL_pos) hlogpr_pos
    exact div_nonneg hnum hden.le
  have hφ_le_τ : projPhiRate hq hp hp_odd hcop hL hk ≤ projLkDim hq hq_odd hp_odd hcop hdiv hk := by
    -- Compare `(projMomentZ (n*L))^(1/(n*L))` vs `(projPhi n)^(1/n)` via `projMomentZ_rpow_le_projPhi`
    have htend_Z := hsub_Z.tendsto_lim (fun m => projMomentZ_nonneg q p r m hdiv k)
    have hmulL : Filter.Tendsto (fun n : ℕ => n * L) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_right n hL)⟩
    have htend_ZL : Filter.Tendsto (fun n : ℕ => ((projMomentZ q p r (n * L) hdiv k) ^ ((n * L : ℕ) : ℝ)⁻¹) ^ ((L : ℝ) / k))
        Filter.atTop (nhds (hsub_Z.lim ^ ((L : ℝ) / k))) :=
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (L : ℝ) / k)).continuousAt.tendsto.comp (htend_Z.comp hmulL)
    have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
        ((projMomentZ q p r (n * L) hdiv k) ^ ((n * L : ℕ) : ℝ)⁻¹) ^ ((L : ℝ) / k) ≤
          (projPhi q p r L n hL k) ^ (n : ℝ)⁻¹ := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 := projMomentZ_rpow_le_projPhi (q := q) (p := p) (r := r) (L := L) (n := n) hq_odd hdiv hL hk
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (projMomentZ_nonneg q p r (n * L) hdiv k) _) h1 (inv_nonneg.mpr hn_pos.le)
      rw [← Real.rpow_mul (projMomentZ_nonneg q p r (n * L) hdiv k)] at h2 ⊢
      refine le_trans (le_of_eq ?_) h2
      congr 1; push_cast; field_simp [hn_pos.ne', hL_pos.ne', hk0.ne']
    have hZ_lim_le : hsub_Z.lim ^ ((L : ℝ) / k) ≤ hsub_P.lim :=
      le_of_tendsto_of_tendsto htend_ZL htend_P hle_ev
    have hZlim_pos : 0 < hsub_Z.lim := by
      have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
      have hpr3 : 3 ≤ p ^ r :=
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
      have hu1 : 1 ≤ u := by
        by_contra hu0; have : u = 0 := by omega
        rw [this, zero_mul] at hq; rw [hq] at hq_odd; exact absurd hq_odd (by decide)
      have hq3 : 3 ≤ q := by rw [hq]; exact le_trans hpr3 (Nat.le_mul_of_pos_left _ hu1)
      have hge : ((p ^ r : ℕ) : ℝ) ^ (-(k - 1)) ≤ hsub_Z.lim :=
        ge_of_tendsto htend_Z (Filter.eventually_atTop.mpr ⟨1, fun m hm => by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have h1 := le_trans (le_max_left _ _) (projMomentZ_ge_max (m := m) hq_odd hq3 hdiv hk)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hpr_pos.le m) _) h1 (inv_nonneg.mpr hm_pos.le)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpr_pos.le, ← Real.rpow_mul hpr_pos.le] at h2
        refine le_trans (le_of_eq ?_) h2; congr 1; field_simp [hm_pos.ne']⟩)
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hpr_pos _) hge
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hZlim_pos _) hZ_lim_le
    rw [Real.log_rpow hZlim_pos] at hlog
    unfold projPhiRate projLkDim; dsimp only
    have hden1 : 0 < (k - 1) * (L : ℝ) * Real.log ((p ^ r : ℕ) : ℝ) := mul_pos (mul_pos hk1 hL_pos) hlogpr_pos
    have hden2 : 0 < (k - 1) * Real.log ((p ^ r : ℕ) : ℝ) := mul_pos hk1 hlogpr_pos
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul : -k * Real.log hsub_P.lim ≤ -(L : ℝ) * Real.log hsub_Z.lim := by
      have := mul_le_mul_of_nonneg_left hlog hk0.le
      rw [← mul_assoc, mul_div_cancel₀ _ hk0.ne'] at this
      linarith
    have hpos_f : 0 ≤ (k - 1) * Real.log ((p ^ r : ℕ) : ℝ) := hden2.le
    have hstep := mul_le_mul_of_nonneg_right hmul hpos_f
    linarith
  refine ⟨hφ_nn, hφ_le_τ, ?_, ?_⟩
  · intro n hn
    have hn_ne : n ≠ 0 := by omega
    have hlim_le := hsub_P.lim_le_rpow (fun m => (projPhi_pos q p r L m hL hk).le) hn_ne
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow := Real.rpow_le_rpow hPlim_pos.le hlim_le hn_pos.le
    rw [← Real.rpow_mul (projPhi_pos q p r L n hL hk).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
    rw [hPlim_eq_rpow, ← Real.rpow_mul hp_pos.le] at hpow
    refine le_trans (le_of_eq ?_) hpow
    congr 1; push_cast; ring
  · intro ε hε
    set target : ℝ := (p : ℝ) ^ (-(projPhiRate hq hp hp_odd hcop hL hk - ε) * ((k - 1) / k) * ((r * L : ℕ) : ℝ))
    have hlt : hsub_P.lim < target := by
      rw [hPlim_eq_rpow]
      refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) ?_
      have hrL_pos : (0 : ℝ) < ((r * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hr hL)
      have hk_ratio : 0 < (k - 1) / k := div_pos hk1 hk0
      have hprod_pos : 0 < ((k - 1) / k) * ((r * L : ℕ) : ℝ) := mul_pos hk_ratio hrL_pos
      nlinarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_P.eventually (gt_mem_nhds hlt))
    set C : ℝ := (p : ℝ) ^ (projPhiRate hq hp hp_odd hcop hL hk * ((k - 1) / k) * ((N * (r * L) : ℕ) : ℝ))
    have hC_ge1 : 1 ≤ C := Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) (by positivity)
    refine ⟨C, hC_ge1, fun n => ?_⟩
    by_cases hn : N ≤ n
    · by_cases hn0 : n = 0
      · subst hn0; simp only [Nat.zero_mul, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
        exact le_trans (projPhi_le_one q p r L 0 hL hk.le) hC_ge1
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have h1 := (hN n hn).le
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (projPhi_pos q p r L n hL hk).le _) h1 hn_pos.le
        rw [← Real.rpow_mul (projPhi_pos q p r L n hL hk).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at h2
        dsimp only [target] at h2
        rw [← Real.rpow_mul hp_pos.le] at h2
        have h2' : projPhi q p r L n hL k ≤
            (p : ℝ) ^ (-(projPhiRate hq hp hp_odd hcop hL hk - ε) * ((k - 1) / k) * ((n * (r * L) : ℕ) : ℝ)) := by
          refine le_trans h2 (le_of_eq ?_)
          congr 1; push_cast; ring
        exact le_trans h2' (le_mul_of_one_le_left (Real.rpow_nonneg hp_pos.le _) hC_ge1)
    · have hn_le : n ≤ N := by omega
      have h1 : projPhi q p r L n hL k ≤ 1 := projPhi_le_one q p r L n hL hk.le
      have hprod_ge1 : 1 ≤ C * (p : ℝ) ^ (-(projPhiRate hq hp hp_odd hcop hL hk - ε) * ((k - 1) / k) * ((n * (r * L) : ℕ) : ℝ)) := by
        dsimp only [C]
        rw [← Real.rpow_add hp_pos]
        refine Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) ?_
        have hn_le_R : ((n * (r * L) : ℕ) : ℝ) ≤ ((N * (r * L) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_right (r * L) hn_le)
        have h1' : 0 ≤ projPhiRate hq hp hp_odd hcop hL hk * ((k - 1) / k) := mul_nonneg hφ_nn (div_nonneg hk1.le hk0.le)
        have h2' : 0 ≤ ε * ((k - 1) / k) * ((n * (r * L) : ℕ) : ℝ) := by positivity
        nlinarith
      exact le_trans h1 hprod_ge1

/-! ### Subsection 3.2: Elementary Hölder Bound on `M_Lk L k` (Zero Stirling!) -/

/-- Exact 1-block `L^k` binomial weight functional `M_{L, k} = E[N(S)^{-(k-1)/k}]`. -/
noncomputable def M_Lk (L : ℕ) (k : ℝ) : ℝ :=
  ∑' S : ℕ, negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)

private lemma tsum_negBin1_mul_pow {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2) :
    Summable (fun S : ℕ => negBin1 L S * x ^ S) ∧
    ∑' S : ℕ, negBin1 L S * x ^ S = (x / (2 - x)) ^ L := by
  have hs := summable_pnatWordWeight_mul_pow (m := L) hx0 hx2
  have hmgf := pnatWordWeight_mgf (m := L) hx0 hx2
  have heq := tsum_negBin1_mul_eq hL (fun S => x ^ S) (fun S => pow_nonneg hx0 S) hs
  exact ⟨heq.1, heq.2.trans hmgf⟩

private lemma summable_M_Lk_term (L : ℕ) (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) :
    Summable (fun S : ℕ => negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)) := by
  refine Summable.of_nonneg_of_le (fun S => mul_nonneg (negBin1_nonneg L S) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun S => ?_) (summable_negBin1 hL)
  by_cases hLS : L ≤ S
  · have hch_ge1 : (1 : ℝ) ≤ (((S - 1).choose (L - 1) : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.choose_pos (by omega))
    have hrpow_le1 : (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hch_ge1 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    exact mul_le_of_le_one_right (negBin1_nonneg L S) hrpow_le1
  · unfold negBin1; rw [ite_eq_right hLS, zero_mul]

private lemma M_Lk_pos (L : ℕ) (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) : 0 < M_Lk L k := by
  have hle := (summable_M_Lk_term L hL hk).le_tsum L (fun S _ =>
    mul_nonneg (negBin1_nonneg L S) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hL_pos : 0 < negBin1 L L * (((L - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) := by
    rw [Nat.choose_self, Nat.cast_one, Real.one_rpow, mul_one]
    unfold negBin1; rw [ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, one_mul]
    positivity
  exact lt_of_lt_of_le hL_pos hle

private lemma M_Lk_le_holder (L : ℕ) (hL : 1 ≤ L) {k t : ℝ} (hk : 1 < k)
    (ht1 : 1 < t) (ht2k : t < (2 : ℝ) ^ k) :
    M_Lk L k ≤ ((t / ((2 : ℝ) ^ k - t)) ^ (1 / k)) ^ L *
      (1 - t ^ (-(1 / (k - 1)))) ^ (-((k - 1) / k)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have ht0 : 0 < t := by linarith
  have h2kt_pos : 0 < (2 : ℝ) ^ k - t := by linarith
  set x : ℝ := t * (2 : ℝ) ^ (1 - k)
  have hx0 : 0 < x := mul_pos ht0 (Real.rpow_pos_of_pos (by norm_num) _)
  have hx2 : x < 2 := by
    dsimp only [x]
    have hmul : t * (2 : ℝ) ^ (1 - k) < (2 : ℝ) ^ k * (2 : ℝ) ^ (1 - k) :=
      mul_lt_mul_of_pos_right ht2k (Real.rpow_pos_of_pos (by norm_num) _)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show k + (1 - k) = 1 by ring, Real.rpow_one] at hmul
    exact hmul
  have hx_ratio : x / (2 - x) = t / ((2 : ℝ) ^ k - t) := by
    dsimp only [x]
    have h2k1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : (t * (2 : ℝ) ^ (1 - k)) * (2 : ℝ) ^ (k - 1) = t := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (1 - k) + (k - 1) = 0 by ring,
          Real.rpow_zero, mul_one]
    have h2 : (2 - t * (2 : ℝ) ^ (1 - k)) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k - t := by
      rw [sub_mul, h1]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 1 + (k - 1) = k by ring]
    rw [div_eq_div_iff (by linarith) h2kt_pos.ne']
    have := congrArg (· * (2 : ℝ) ^ (k - 1)) (rfl : t = t)
    nlinarith [h1, h2]
  have hmgf := tsum_negBin1_mul_pow hL hx0.le hx2
  rw [hx_ratio] at hmgf
  set r_geo : ℝ := t ^ (-(1 / (k - 1)))
  have hr_pos : 0 < r_geo := Real.rpow_pos_of_pos ht0 _
  have hr_lt1 : r_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by rw [neg_lt_zero]; positivity)
  have hgeo_sum : Summable (fun S : ℕ => r_geo ^ S) := summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hgeo_val : ∑' S : ℕ, r_geo ^ S = (1 - r_geo)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt1
  have hconj : Real.HolderConjugate k (k / (k - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hk, ?_⟩
    field_simp [hk0.ne', hk1.ne']; ring
  -- Bound every finite partial sum using `Real.inner_le_Lp_mul_Lq`
  have hfin : ∀ s : Finset ℕ,
      ∑ S ∈ s, negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) ≤
        ((t / ((2 : ℝ) ^ k - t)) ^ (1 / k)) ^ L * (1 - r_geo) ^ (-((k - 1) / k)) := by
    intro s
    let f : ℕ → ℝ := fun S => (negBin1 L S * x ^ S) ^ (1 / k)
    let g : ℕ → ℝ := fun S => (r_geo ^ S) ^ ((k - 1) / k)
    have hpt : ∀ S : ℕ,
        negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) ≤ f S * g S := by
      intro S
      by_cases hLS : L ≤ S
      · have hch_pos : (0 : ℝ) < (((S - 1).choose (L - 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hnb : negBin1 L S = (((S - 1).choose (L - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(S : ℝ)) := by
          unfold negBin1; rw [ite_eq_left hLS, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
        have h1 : f S = (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (1 / k) *
            (2 : ℝ) ^ (-(S : ℝ)) * t ^ ((S : ℝ) / k) := by
          dsimp only [f, x]
          rw [hnb, mul_pow, mul_assoc]
          have h2_pow : (2 : ℝ) ^ (-(S : ℝ)) * (t ^ S * ((2 : ℝ) ^ (1 - k)) ^ S) =
              t ^ S * (2 : ℝ) ^ (-k * (S : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - k)) S, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            calc (2 : ℝ) ^ (-(S : ℝ)) * (t ^ S * (2 : ℝ) ^ ((1 - k) * (S : ℝ)))
                = t ^ S * ((2 : ℝ) ^ (-(S : ℝ)) * (2 : ℝ) ^ ((1 - k) * (S : ℝ))) := by ring
              _ = t ^ S * (2 : ℝ) ^ (-(S : ℝ) + (1 - k) * (S : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
              _ = t ^ S * (2 : ℝ) ^ (-k * (S : ℝ)) := by congr 2; ring
          rw [h2_pow, Real.mul_rpow hch_pos.le (mul_nonneg (pow_nonneg ht0.le S) (Real.rpow_nonneg (by norm_num) _)),
              Real.mul_rpow (pow_nonneg ht0.le S) (Real.rpow_nonneg (by norm_num) _),
              ← Real.rpow_natCast t S, ← Real.rpow_mul ht0.le,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hexp1 : (S : ℝ) * (1 / k) = (S : ℝ) / k := by ring
          have hexp2 : -k * (S : ℝ) * (1 / k) = -(S : ℝ) := by field_simp [hk0.ne']
          rw [hexp1, hexp2]; ring
        have h2 : g S = t ^ (-(S : ℝ) / k) := by
          dsimp only [g, r_geo]
          rw [← Real.rpow_natCast _ S, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
          congr 1; field_simp [hk0.ne', hk1.ne']
        have hprod_eq : f S * g S = (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (1 / k) * (2 : ℝ) ^ (-(S : ℝ)) := by
          rw [h1, h2, mul_assoc, ← Real.rpow_add ht0]
          have h0 : (S : ℝ) / k + -(S : ℝ) / k = 0 := by ring
          rw [h0, Real.rpow_zero, mul_one]
        rw [hprod_eq, hnb, mul_right_comm]
        have hch_eq : (((S - 1).choose (L - 1) : ℕ) : ℝ) * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) =
            (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (1 / k) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (((S - 1).choose (L - 1) : ℕ) : ℝ)]
          rw [← Real.rpow_add hch_pos]
          congr 1; field_simp [hk0.ne']; ring
        rw [hch_eq]
      · unfold negBin1; rw [ite_eq_right hLS, zero_mul]
        exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0.le S)) _)
          (Real.rpow_nonneg (pow_nonneg hr_pos.le S) _)
    have hhold := Real.inner_le_Lp_mul_Lq s f g hconj
    have hf_abs : ∀ S, |f S| = f S := fun S =>
      abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0.le S)) _)
    have hg_abs : ∀ S, |g S| = g S := fun S =>
      abs_of_nonneg (Real.rpow_nonneg (pow_nonneg hr_pos.le S) _)
    simp_rw [hf_abs, hg_abs] at hhold
    have hf_pow : ∑ S ∈ s, (f S) ^ k = ∑ S ∈ s, negBin1 L S * x ^ S := by
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [f]
      rw [← Real.rpow_mul (mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0.le S)), one_div_mul_cancel hk0.ne', Real.rpow_one]
    have hg_pow : ∑ S ∈ s, (g S) ^ (k / (k - 1)) = ∑ S ∈ s, r_geo ^ S := by
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [g]
      rw [← Real.rpow_mul (pow_nonneg hr_pos.le S)]
      have h1 : (k - 1) / k * (k / (k - 1)) = 1 := by field_simp [hk0.ne', hk1.ne']
      rw [h1, Real.rpow_one]
    have hsum_f_le : ∑ S ∈ s, negBin1 L S * x ^ S ≤ (t / ((2 : ℝ) ^ k - t)) ^ L := by
      rw [← hmgf.2]
      exact hmgf.1.sum_le_tsum s (fun S _ => mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0.le S))
    have hsum_g_le : ∑ S ∈ s, r_geo ^ S ≤ (1 - r_geo)⁻¹ := by
      rw [← hgeo_val]
      exact hgeo_sum.sum_le_tsum s (fun S _ => pow_nonneg hr_pos.le S)
    have h1 := calc ∑ S ∈ s, negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)
        ≤ ∑ S ∈ s, f S * g S := Finset.sum_le_sum fun S _ => hpt S
      _ ≤ (∑ S ∈ s, (f S) ^ k) ^ (1 / k) * (∑ S ∈ s, (g S) ^ (k / (k - 1))) ^ (1 / (k / (k - 1))) := hhold
      _ = (∑ S ∈ s, negBin1 L S * x ^ S) ^ (1 / k) * (∑ S ∈ s, r_geo ^ S) ^ ((k - 1) / k) := by
            rw [hf_pow, hg_pow, one_div_div]
      _ ≤ ((t / ((2 : ℝ) ^ k - t)) ^ L) ^ (1 / k) * ((1 - r_geo)⁻¹) ^ ((k - 1) / k) :=
            mul_le_mul
              (Real.rpow_le_rpow (Finset.sum_nonneg fun S _ => mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0.le S)) hsum_f_le (by positivity))
              (Real.rpow_le_rpow (Finset.sum_nonneg fun S _ => pow_nonneg hr_pos.le S) hsum_g_le (by positivity))
              (Real.rpow_nonneg (Finset.sum_nonneg fun S _ => pow_nonneg hr_pos.le S) _)
              (Real.rpow_nonneg (pow_nonneg (div_nonneg ht0.le h2kt_pos.le) L) _)
    refine le_trans h1 (le_of_eq ?_)
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ht0.le h2kt_pos.le), mul_comm (L : ℝ),
          Real.rpow_mul (div_nonneg ht0.le h2kt_pos.le), Real.rpow_natCast]
    · rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  exact (summable_M_Lk_term L hL hk).tsum_le_of_sum_le hfin

private lemma exists_L_M_Lk_rate_gt {k ε : ℝ} (hk : 1 < k) (hε : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧
      Real.log ((2 : ℝ) ^ k - 1) / (k - 1) - ε < -k * Real.log (M_Lk L k) / ((k - 1) * (L : ℝ)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := Real.one_lt_rpow (by norm_num) hk0
  have h2k_sub1_pos : 0 < (2 : ℝ) ^ k - 1 := by linarith
  -- Choose `t ∈ (1, 2^k)` close to `1` by continuity at `t = 1`
  have hcont : ContinuousAt (fun t : ℝ => (Real.log ((2 : ℝ) ^ k - t) - Real.log t) / (k - 1)) 1 := by
    have h1 : ContinuousAt (fun t : ℝ => Real.log ((2 : ℝ) ^ k - t)) 1 :=
      (Real.continuousAt_log h2k_sub1_pos.ne').comp (continuousAt_const.sub continuousAt_id)
    have h2 : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    exact (h1.sub h2).div_const (k - 1)
  have hval1 : (Real.log ((2 : ℝ) ^ k - 1) - Real.log 1) / (k - 1) = Real.log ((2 : ℝ) ^ k - 1) / (k - 1) := by
    rw [Real.log_one, sub_zero]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  set t : ℝ := 1 + min (δ / 2) (((2 : ℝ) ^ k - 1) / 2)
  have ht1 : 1 < t := by dsimp only [t]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < ((2 : ℝ) ^ k - 1) / 2)]
  have ht2k : t < (2 : ℝ) ^ k := by
    dsimp only [t]; linarith [min_le_right (δ / 2) (((2 : ℝ) ^ k - 1) / 2)]
  have ht_close : Real.log ((2 : ℝ) ^ k - 1) / (k - 1) - ε / 2 <
      (Real.log ((2 : ℝ) ^ k - t) - Real.log t) / (k - 1) := by
    have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      dsimp only [t]; linarith [min_le_left (δ / 2) (((2 : ℝ) ^ k - 1) / 2)]
    have hb := hδ_ball hdist
    rw [hval1, Real.dist_eq, abs_lt] at hb
    linarith
  set r_geo : ℝ := t ^ (-(1 / (k - 1)))
  have hr_pos : 0 < r_geo := Real.rpow_pos_of_pos (by linarith) _
  have hr_lt1 : r_geo < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by rw [neg_lt_zero]; positivity)
  have h1r_pos : 0 < 1 - r_geo := by linarith
  have hlog_1r : Real.log (1 - r_geo) < 0 := Real.log_neg h1r_pos (by linarith)
  obtain ⟨L0, hL0⟩ := exists_nat_gt (-Real.log (1 - r_geo) / (ε / 2))
  set L : ℕ := max L0 1
  have hL : 1 ≤ L := le_max_right L0 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨L, hL, ?_⟩
  have hM_le := M_Lk_le_holder L hL hk ht1 ht2k
  have hM_pos := M_Lk_pos L hL hk
  have hlog_M := Real.log_le_log hM_pos hM_le
  have h2kt_pos : 0 < (2 : ℝ) ^ k - t := by linarith
  have hrat_pos : 0 < t / ((2 : ℝ) ^ k - t) := div_pos (by linarith) h2kt_pos
  rw [Real.log_mul (pow_pos (Real.rpow_pos_of_pos hrat_pos _) L).ne' (Real.rpow_pos_of_pos h1r_pos _).ne',
      Real.log_pow, Real.log_rpow hrat_pos, Real.log_rpow h1r_pos, Real.log_div (by linarith) h2kt_pos.ne'] at hlog_M
  have hL_gt : -Real.log (1 - r_geo) / (L : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hL_pos]
    have h1 : -Real.log (1 - r_geo) / (ε / 2) < (L : ℝ) :=
      lt_of_lt_of_le hL0 (Nat.cast_le.mpr (le_max_left L0 1))
    have h2 := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp h1
    linarith
  have hden_pos : 0 < (k - 1) * (L : ℝ) := mul_pos hk1 hL_pos
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hlog_M (by linarith : -k ≤ 0)) hden_pos.le
  have hrhs_eq : -k * ((L : ℝ) * (1 / k * (Real.log t - Real.log ((2 : ℝ) ^ k - t))) +
        -((k - 1) / k) * Real.log (1 - r_geo)) / ((k - 1) * (L : ℝ)) =
      (Real.log ((2 : ℝ) ^ k - t) - Real.log t) / (k - 1) - (-Real.log (1 - r_geo) / (L : ℝ)) := by
    field_simp [hk0.ne', hk1.ne', hL_pos.ne']; ring
  rw [hrhs_eq] at hdiv
  linarith

/-! ### Subsection 3.3: Exponential Markov Tail on `E_n^c` -/

private lemma tsum_negBinWeight_mul_pow {L : ℕ} (hL : 1 ≤ L) : ∀ n : ℕ, ∀ {x : ℝ}, 0 ≤ x → x < 2 →
    Summable (fun Svec : Fin n → ℕ => negBinWeight L n Svec * x ^ (∑ j : Fin n, Svec j)) ∧
    ∑' Svec : Fin n → ℕ, negBinWeight L n Svec * x ^ (∑ j : Fin n, Svec j) = (x / (2 - x)) ^ (n * L)
  | 0, x, _, _ => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]; simp [negBinWeight]
  | n + 1, x, hx0, hx2 => by
      have ih := tsum_negBinWeight_mul_pow hL n hx0 hx2
      have h1 := tsum_negBin1_mul_pow hL hx0 hx2
      let g1 : ℕ → ℝ := fun S => negBin1 L S * x ^ S
      let g2 : (Fin n → ℕ) → ℝ := fun S => negBinWeight L n S * x ^ (∑ j : Fin n, S j)
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => g1 p.1 * g2 p.2) :=
        summable_prod_mul g1 g2 h1.1 ih.1
          (fun S => mul_nonneg (negBin1_nonneg L S) (pow_nonneg hx0 S))
          (fun S => mul_nonneg (negBinWeight_nonneg L n S) (pow_nonneg hx0 _))
      have hcomp : (fun Svec : Fin (n + 1) → ℕ => negBinWeight L (n + 1) Svec * x ^ (∑ j : Fin (n + 1), Svec j)) ∘
          ⇑(natConsEquiv n) = fun p : ℕ × (Fin n → ℕ) => g1 p.1 * g2 p.2 := by
        ext ⟨S₀, Srest⟩
        simp only [Function.comp_apply, natConsEquiv, Equiv.coe_fn_mk, negBinWeight_cons, Fin.sum_univ_succ,
          Fin.cons_zero, Fin.cons_succ, pow_add, g1, g2]
        ring
      have hs : Summable (fun Svec : Fin (n + 1) → ℕ => negBinWeight L (n + 1) Svec * x ^ (∑ j : Fin (n + 1), Svec j)) := by
        rw [← (natConsEquiv n).summable_iff, hcomp]; exact hprod
      refine ⟨hs, ?_⟩
      rw [← (natConsEquiv n).tsum_eq]
      change ∑' p : ℕ × (Fin n → ℕ),
        ((fun Svec : Fin (n + 1) → ℕ => negBinWeight L (n + 1) Svec * x ^ (∑ j : Fin (n + 1), Svec j)) ∘
          ⇑(natConsEquiv n)) p = _
      rw [hcomp, ← h1.1.tsum_mul_tsum ih.1 hprod, h1.2, ih.2, ← pow_add]
      congr 1; ring

private lemma exists_C_typ_markov_tail {p r : ℕ} (hp : Nat.Prime p) (_hr : 1 ≤ r) :
    ∃ C_typ : ℕ, 3 ≤ C_typ ∧ ∀ (L n : ℕ), 1 ≤ L →
      ∑' Svec : Fin n → ℕ, (if C_typ * (n * L) < ∑ j : Fin n, Svec j then negBinWeight L n Svec else 0) ≤
        ((p ^ r : ℕ) : ℝ) ^ (-2 * ((n * L : ℕ) : ℝ)) := by
  have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos r)
  have htend : Filter.Tendsto (fun C : ℕ => (3 : ℝ) * (2 / 3 : ℝ) ^ C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul 3
  obtain ⟨C0, hC0⟩ := (Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hpr_pos (-2 : ℝ)))))
  set C_typ : ℕ := max C0 3
  have hC_ge3 : 3 ≤ C_typ := le_max_right C0 3
  have hC_bound : (3 : ℝ) * (2 / 3 : ℝ) ^ C_typ ≤ ((p ^ r : ℕ) : ℝ) ^ (-2 : ℝ) := (hC0 C_typ (le_max_left C0 3)).le
  refine ⟨C_typ, hC_ge3, fun L n hL => ?_⟩
  have hmgf := tsum_negBinWeight_mul_pow hL n (x := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h32 : (3 / 2 : ℝ) / (2 - 3 / 2) = 3 := by norm_num
  rw [h32] at hmgf
  have hs_ind : Summable (fun Svec : Fin n → ℕ =>
      if C_typ * (n * L) < ∑ j : Fin n, Svec j then negBinWeight L n Svec else 0) :=
    Summable.of_nonneg_of_le
      (fun S => by split_ifs; exact negBinWeight_nonneg L n S; exact le_rfl)
      (fun S => by split_ifs; exact le_rfl; exact negBinWeight_nonneg L n S)
      (summable_negBinWeight hL n)
  have hpt : ∀ Svec : Fin n → ℕ,
      (if C_typ * (n * L) < ∑ j : Fin n, Svec j then negBinWeight L n Svec else 0) ≤
        ((2 / 3 : ℝ) ^ (C_typ * (n * L))) * (negBinWeight L n Svec * (3 / 2 : ℝ) ^ (∑ j : Fin n, Svec j)) := by
    intro Svec
    by_cases hgt : C_typ * (n * L) < ∑ j : Fin n, Svec j
    · rw [ite_eq_left hgt]
      have hpow_ge : (3 / 2 : ℝ) ^ (C_typ * (n * L)) ≤ (3 / 2 : ℝ) ^ (∑ j : Fin n, Svec j) :=
        pow_le_pow_right₀ (by norm_num) hgt.le
      have h1 : (1 : ℝ) ≤ (2 / 3 : ℝ) ^ (C_typ * (n * L)) * (3 / 2 : ℝ) ^ (∑ j : Fin n, Svec j) := by
        have hc : (2 / 3 : ℝ) ^ (C_typ * (n * L)) * (3 / 2 : ℝ) ^ (C_typ * (n * L)) = 1 := by
          rw [← mul_pow]; norm_num
        linarith [mul_le_mul_of_nonneg_left hpow_ge (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (C_typ * (n * L)))]
      have hm := mul_le_mul_of_nonneg_left h1 (negBinWeight_nonneg L n Svec)
      linarith
    · rw [ite_eq_right hgt]
      exact mul_nonneg (by positivity) (mul_nonneg (negBinWeight_nonneg L n Svec) (by positivity))
  have hsum_le := hs_ind.tsum_le_tsum hpt (hmgf.1.mul_left _)
  rw [tsum_mul_left, hmgf.2] at hsum_le
  have hpow_eq : (2 / 3 : ℝ) ^ (C_typ * (n * L)) * (3 : ℝ) ^ (n * L) = ((3 : ℝ) * (2 / 3 : ℝ) ^ C_typ) ^ (n * L) := by
    rw [pow_mul, mul_comm, ← mul_pow]
  rw [hpow_eq] at hsum_le
  refine le_trans hsum_le ?_
  have hpow_le := pow_le_pow_left₀ (by positivity) hC_bound (n * L)
  have hrhs_eq : (((p ^ r : ℕ) : ℝ) ^ (-2 : ℝ)) ^ (n * L) = ((p ^ r : ℕ) : ℝ) ^ (-2 * ((n * L : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpr_pos.le]
  exact le_trans hpow_le hrhs_eq.le

/-! ### Subsection 3.4: Generalized Typical-Set `p`-Adic `ESC` & Uniform Fiber Decomposition -/

private lemma proj_generalized_ESC_injective {q u p r L n k_esc C_typ : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (_hC : 3 ≤ C_typ)
    (hk_esc : Real.logb ((p ^ r : ℕ) : ℝ) ((2 ^ (C_typ - 1) * u : ℕ) : ℝ) * (n : ℝ) ≤ (k_esc : ℝ))
    (S_pre : Fin n → ℕ) (_hpre : ∀ j : Fin n, L ≤ S_pre j)
    (hT : ∑ j : Fin n, S_pre j ≤ C_typ * (n * L)) :
    Function.Injective (fun U : FixedSumTuple L n S_pre =>
      wordResidue q (p ^ ((n + k_esc) * (r * L))) (concatBlocks hL fun j => (U j).1)) := by
  have hp3 : 3 ≤ p := by have h2 := hp.two_le; obtain ⟨t, ht⟩ := hp_odd; omega
  have hpr3 : 3 ≤ p ^ r :=
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hu1 : 1 ≤ u := by
    by_contra hu0; have : u = 0 := by omega
    rw [this, zero_mul] at hq; rw [hq] at hq_odd; exact absurd hq_odd (by decide)
  have hq3 : 3 ≤ q := by rw [hq]; exact le_trans hpr3 (Nat.le_mul_of_pos_left _ hu1)
  have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  intro U V hEq
  by_contra hne
  set uw := concatBlocks hL fun j => (U j).1
  set vw := concatBlocks hL fun j => (V j).1
  have huv : uw ≠ vw := by
    intro heq; apply hne
    have h1 : (fun j : Fin n => (U j).1) = fun j : Fin n => (V j).1 := (blockEquiv n L hL).injective heq
    funext j; exact Subtype.ext (congrFun h1 j)
  have hESC := syracuse_IFS_exact_qadic_ESC hq3 hq_mod2 (Nat.mul_pos hn hL) huv
  set M_diff := wordDiffInt q uw vw
  set Smax := max (wordTotalSum uw) (wordTotalSum vw)
  have hM_pos : 0 < M_diff.natAbs := hESC.2.1
  have hM_ub : M_diff.natAbs < q ^ (n * L) * 2 ^ (Smax - n * L) := by
    have h1 : 1 ≤ q - 2 := by omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left M_diff.natAbs h1) hESC.2.2.2.1
  have hdvdZ : ((p ^ ((n + k_esc) * (r * L)) : ℕ) : ℤ) ∣ M_diff :=
    (wordResidue_eq_iff_dvd_wordDiffInt hp_odd.pow uw vw).mp hEq
  have hdvdN : p ^ ((n + k_esc) * (r * L)) ∣ M_diff.natAbs := Int.ofNat_dvd_left.mp hdvdZ
  have hle_M : p ^ ((n + k_esc) * (r * L)) ≤ M_diff.natAbs := Nat.le_of_dvd hM_pos hdvdN
  have hSu : wordTotalSum uw = ∑ j : Fin n, S_pre j := by
    dsimp only [uw]; rw [wordTotalSum_concatBlocks hL]
    exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (U j).2
  have hSv : wordTotalSum vw = ∑ j : Fin n, S_pre j := by
    dsimp only [vw]; rw [wordTotalSum_concatBlocks hL]
    exact Finset.sum_congr rfl fun j _ => mem_fixedSumBlock.mp (V j).2
  have hSmax_le : Smax - n * L ≤ (C_typ - 1) * (n * L) := by
    dsimp only [Smax]; rw [hSu, hSv, max_self]
    have hsub : C_typ * (n * L) - n * L = (C_typ - 1) * (n * L) := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hq_exp : q ^ (n * L) * 2 ^ (Smax - n * L) ≤
      p ^ (n * (r * L)) * (2 ^ (C_typ - 1) * u) ^ (n * L) := by
    have h2pow : 2 ^ ((C_typ - 1) * (n * L)) = (2 ^ (C_typ - 1)) ^ (n * L) := pow_mul 2 (C_typ - 1) (n * L)
    have hexp : r * (n * L) = n * (r * L) := by ring
    calc q ^ (n * L) * 2 ^ (Smax - n * L)
        ≤ q ^ (n * L) * 2 ^ ((C_typ - 1) * (n * L)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hSmax_le)
      _ = (u * p ^ r) ^ (n * L) * (2 ^ (C_typ - 1)) ^ (n * L) := by rw [hq, h2pow]
      _ = p ^ (n * (r * L)) * (2 ^ (C_typ - 1) * u) ^ (n * L) := by
          rw [mul_pow, ← pow_mul, hexp, mul_pow]; ring
  have hlt_all : p ^ (n * (r * L)) * p ^ (k_esc * (r * L)) <
      p ^ (n * (r * L)) * (2 ^ (C_typ - 1) * u) ^ (n * L) := by
    have hadd_p : p ^ ((n + k_esc) * (r * L)) = p ^ (n * (r * L)) * p ^ (k_esc * (r * L)) := by
      rw [← pow_add]; congr 1; ring
    rw [← hadd_p]
    exact lt_of_le_of_lt hle_M (lt_of_lt_of_le hM_ub hq_exp)
  have hlt_k : p ^ (k_esc * (r * L)) < (2 ^ (C_typ - 1) * u) ^ (n * L) :=
    Nat.lt_of_mul_lt_mul_left hlt_all
  have hlt_powL : ((p ^ r) ^ k_esc) ^ L < ((2 ^ (C_typ - 1) * u) ^ n) ^ L := by
    have h1 : p ^ (k_esc * (r * L)) = ((p ^ r) ^ k_esc) ^ L := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have h2 : (2 ^ (C_typ - 1) * u) ^ (n * L) = ((2 ^ (C_typ - 1) * u) ^ n) ^ L := by rw [← pow_mul]
    rwa [h1, h2] at hlt_k
  have hlt_kn : (p ^ r) ^ k_esc < (2 ^ (C_typ - 1) * u) ^ n := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (Nat.pow_le_pow_left hge L) hlt_powL
  have hltR : (((p ^ r : ℕ) : ℝ) ^ k_esc) < (((2 ^ (C_typ - 1) * u : ℕ) : ℝ) ^ n) := by exact_mod_cast hlt_kn
  have hpr_gt1 : (1 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p ^ r)
  have hlog := Real.logb_lt_logb hpr_gt1 (by positivity) hltR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hpr_gt1, mul_one] at hlog
  linarith

/-- Under `p`-adic `ESC` injectivity, every positive-mass `blockCondDist` fiber of `ν` at `x` is
uniform on a nonempty `Finset B_x ⊆ ZMod (p ^ M)` with exact size `B_x.card = N(S_pre) * ν_0 x`. -/
private lemma proj_ESC_fiber_uniform {q u p r L n k_esc C_typ : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hC : 3 ≤ C_typ)
    (hk_esc : Real.logb ((p ^ r : ℕ) : ℝ) ((2 ^ (C_typ - 1) * u : ℕ) : ℝ) * (n : ℝ) ≤ (k_esc : ℝ))
    (S_pre : Fin n → ℕ) (hpre : ∀ j : Fin n, L ≤ S_pre j)
    (hT : ∑ j : Fin n, S_pre j ≤ C_typ * (n * L))
    (x : ZMod (p ^ (n * (r * L))))
    (hx : 0 < projFiberDistMod q p L n (n * (r * L)) hL S_pre x) :
    let w := r * L
    let M := k_esc * w
    let hadd : n * w + M ≤ (n + k_esc) * w := by rw [add_mul]
    let ν := projFiberDistMod q p L n ((n + k_esc) * w) hL S_pre
    let N_pre : ℕ := ∏ j : Fin n, (S_pre j - 1).choose (L - 1)
    ∃ B_x : Finset (ZMod (p ^ M)),
      B_x.Nonempty ∧
      projFiberDistMod q p L n (n * w) hL S_pre x = (B_x.card : ℝ) / (N_pre : ℝ) ∧
      ∀ y : ZMod (p ^ M),
        blockCondDist hadd ν x y = if y ∈ B_x then (B_x.card : ℝ)⁻¹ else 0 := by
  classical
  dsimp only
  let w := r * L
  let M := k_esc * w
  have hadd_eq : n * w + M = (n + k_esc) * w := by dsimp only [M]; ring
  have hadd : n * w + M ≤ (n + k_esc) * w := Nat.le_of_eq hadd_eq
  have : Nonempty (FixedSumTuple L n S_pre) := fixedSumTuple_nonempty hL S_pre hpre
  have hinj := proj_generalized_ESC_injective hq hq_odd hp hp_odd hr hL hn hC hk_esc S_pre hpre hT
  let f_top : FixedSumTuple L n S_pre → ZMod (p ^ ((n + k_esc) * w)) :=
    fun U => wordResidue q (p ^ ((n + k_esc) * w)) (concatBlocks hL fun j => (U j).1)
  let f_bot : FixedSumTuple L n S_pre → ZMod (p ^ (n * w)) :=
    fun U => wordResidue q (p ^ (n * w)) (concatBlocks hL fun j => (U j).1)
  have hf_proj : ∀ U, projHom p (by omega : n * w ≤ (n + k_esc) * w) (f_top U) = f_bot U := fun U =>
    castHom_wordResidue (Nat.pow_dvd_pow p (by omega)) hp_odd.pow hp_odd.pow _
  let fibU : Finset (FixedSumTuple L n S_pre) := Finset.univ.filter (fun U => f_bot U = x)
  let B_x : Finset (ZMod (p ^ M)) := fibU.image (fun U => digitBlock p ((n + k_esc) * w) (n * w) M (f_top U))
  have hdb_inj : Set.InjOn (fun U => digitBlock p ((n + k_esc) * w) (n * w) M (f_top U)) (fibU : Set (FixedSumTuple L n S_pre)) := by
    intro U hU V hV hEq
    have hUx : f_bot U = x := (Finset.mem_filter.mp hU).2
    have hVx : f_bot V = x := (Finset.mem_filter.mp hV).2
    apply hinj
    have hpair : projBlockEquiv p (n * w) M (projHom p hadd (f_top U)) =
        projBlockEquiv p (n * w) M (projHom p hadd (f_top V)) := by
      ext
      · change projHom p (Nat.le_add_right (n * w) M) (projHom p hadd (f_top U)) =
          projHom p (Nat.le_add_right (n * w) M) (projHom p hadd (f_top V))
        rw [projHom_comp, projHom_comp, hf_proj U, hf_proj V, hUx, hVx]
      · change digitBlock p (n * w + M) (n * w) M (projHom p hadd (f_top U)) =
          digitBlock p (n * w + M) (n * w) M (projHom p hadd (f_top V))
        rw [digitBlock_projHom hadd (f_top U), digitBlock_projHom hadd (f_top V)]
        exact hEq
    have hproj_eq := (projBlockEquiv p (n * w) M).injective hpair
    have hbij : (projHom p hadd : ZMod (p ^ ((n + k_esc) * w)) → ZMod (p ^ (n * w + M))) =
        (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_eq.symm) : ZMod (p ^ ((n + k_esc) * w)) → ZMod (p ^ (n * w + M))) := by
      ext z
      conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    rw [hbij] at hproj_eq
    exact (zmodRingEquivOfEq (congrArg (p ^ ·) hadd_eq.symm)).injective hproj_eq
  have hBx_card : B_x.card = fibU.card := Finset.card_image_of_injOn hdb_inj
  have hN_eq : Fintype.card (FixedSumTuple L n S_pre) = ∏ j : Fin n, (S_pre j - 1).choose (L - 1) :=
    card_fixedSumTuple hL S_pre hpre
  have hν0_eq : projFiberDistMod q p L n (n * w) hL S_pre x = (fibU.card : ℝ) / (Fintype.card (FixedSumTuple L n S_pre) : ℝ) := by
    unfold projFiberDistMod
    rw [dite_eq_left hpre]; dsimp only
    rw [mapDist_apply, ← Finset.sum_filter]
    change ∑ _U ∈ fibU, (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ = _
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hfib_pos : 0 < fibU.card := by
    by_contra h0; have : fibU.card = 0 := by omega
    rw [hν0_eq, this, Nat.cast_zero, zero_div] at hx
    exact lt_irrefl 0 hx
  have hBx_ne : B_x.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨B_x, hBx_ne, by rw [hν0_eq, hBx_card, hN_eq], fun y => ?_⟩
  let ν := projFiberDistMod q p L n ((n + k_esc) * w) hL S_pre
  have hproj_ν : projDist p (le_trans (Nat.le_add_right (n * w) M) hadd) ν =
      projFiberDistMod q p L n (n * w) hL S_pre :=
    projDist_projFiberDistMod hp_odd hL _ S_pre
  have hx_ν : 0 < mapDist (projHom p (le_trans (Nat.le_add_right (n * w) M) hadd)) ν x := by
    change 0 < projDist p _ ν x; rwa [hproj_ν]
  unfold blockCondDist
  rw [mapDist_apply]
  have hcond_sum : (∑ z : ZMod (p ^ ((n + k_esc) * w)),
      if digitBlock p ((n + k_esc) * w) (n * w) M z = y then
        condDist (projHom p (le_trans (Nat.le_add_right (n * w) M) hadd)) ν x z else 0) =
      (∑ z : ZMod (p ^ ((n + k_esc) * w)),
        if digitBlock p ((n + k_esc) * w) (n * w) M z = y ∧
           projHom p (le_trans (Nat.le_add_right (n * w) M) hadd) z = x then ν z else 0) /
        projFiberDistMod q p L n (n * w) hL S_pre x := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [condDist_apply_of_pos _ _ hx_ν z]
    have hden : mapDist (projHom p (le_trans (Nat.le_add_right (n * w) M) hadd)) ν x =
        projFiberDistMod q p L n (n * w) hL S_pre x := congrArg (fun μ => μ x) hproj_ν
    rw [hden]
    by_cases h1 : digitBlock p ((n + k_esc) * w) (n * w) M z = y <;>
    by_cases h2 : projHom p (le_trans (Nat.le_add_right (n * w) M) hadd) z = x <;>
    simp [h1, h2]
  rw [hcond_sum]
  have hnum_eq : (∑ z : ZMod (p ^ ((n + k_esc) * w)),
      if digitBlock p ((n + k_esc) * w) (n * w) M z = y ∧
         projHom p (le_trans (Nat.le_add_right (n * w) M) hadd) z = x then ν z else 0) =
      if y ∈ B_x then (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ else 0 := by
    have hν_val : ∀ z : ZMod (p ^ ((n + k_esc) * w)),
        ν z = ∑ U : FixedSumTuple L n S_pre,
          if f_top U = z then (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ else 0 := by
      intro z; dsimp only [ν]; unfold projFiberDistMod; rw [dite_eq_left hpre]; dsimp only
      rw [mapDist_apply]; rfl
    simp_rw [hν_val]
    have hswap : (∑ z : ZMod (p ^ ((n + k_esc) * w)),
        if digitBlock p ((n + k_esc) * w) (n * w) M z = y ∧
           projHom p (le_trans (Nat.le_add_right (n * w) M) hadd) z = x then
          ∑ U : FixedSumTuple L n S_pre, if f_top U = z then (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ else 0
        else 0) =
        ∑ U : FixedSumTuple L n S_pre,
          if digitBlock p ((n + k_esc) * w) (n * w) M (f_top U) = y ∧ f_bot U = x then
            (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ else 0 := by
      trans ∑ z : ZMod (p ^ ((n + k_esc) * w)), ∑ U : FixedSumTuple L n S_pre,
        if digitBlock p ((n + k_esc) * w) (n * w) M z = y ∧
           projHom p (le_trans (Nat.le_add_right (n * w) M) hadd) z = x then
          (if f_top U = z then (Fintype.card (FixedSumTuple L n S_pre) : ℝ)⁻¹ else 0) else 0
      · refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_eq_single (f_top U)]
        · rw [hf_proj U, ite_eq_left rfl]
        · intro z _ hne; split_ifs with h1 h2
          · exact absurd h2 (Ne.symm hne)
          · rfl
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hswap]
    by_cases hy : y ∈ B_x
    · rw [ite_eq_left hy]
      rcases Finset.mem_image.mp hy with ⟨U₀, hU₀, hU₀_eq⟩
      rw [Finset.sum_eq_single U₀]
      · exact ite_eq_left ⟨hU₀_eq, (Finset.mem_filter.mp hU₀).2⟩
      · intro U _ hne
        refine ite_eq_right fun ⟨h1, h2⟩ => hne ?_
        exact hdb_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ U, h2⟩) hU₀ (h1.trans hU₀_eq.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun U _ => ite_eq_right fun ⟨h1, h2⟩ => hy ?_
      exact Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, h2⟩, h1⟩
  rw [hnum_eq, hν0_eq, ← hBx_card]
  have hN_ne : (Fintype.card (FixedSumTuple L n S_pre) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have hB_ne : (B_x.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBx_ne.card_pos.ne'
  by_cases hy : y ∈ B_x
  · rw [ite_eq_left hy, ite_eq_left hy]
    field_simp [hN_ne, hB_ne]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_div]

/-! ### Subsection 3.5: Deterministic Case B Engine (Dyadic Bucketing + Energy + BSG + Lemma 1.5) -/

/-- Exact dyadic partition identity for `y ∈ [0, 1]`. -/
private lemma dyadic_partition_sum (L : ℕ) {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (if y ≤ (2 : ℝ) ^ (-(L : ℤ)) then y else 0) +
      ∑ i : Fin L, (if (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(i.1 : ℤ)) then y else 0) = y := by
  induction L with
  | zero => simp [hy1]
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : (if y ≤ (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) then y else 0) +
        (if (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(L : ℤ)) then y else 0) =
        if y ≤ (2 : ℝ) ^ (-(L : ℤ)) then y else 0 := by
      have hmono : (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(L : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      by_cases h1 : y ≤ (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ))
      · have h2 : y ≤ (2 : ℝ) ^ (-(L : ℤ)) := le_trans h1 hmono
        have hnot : ¬ ((2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(L : ℤ))) := fun h => not_lt_of_ge h1 h.1
        rw [ite_eq_left h1, ite_eq_right hnot, ite_eq_left h2, add_zero]
      · by_cases h2 : y ≤ (2 : ℝ) ^ (-(L : ℤ))
        · have hgt : (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y := lt_of_not_ge h1
          rw [ite_eq_right h1, ite_eq_left ⟨hgt, h2⟩, ite_eq_left h2, zero_add]
        · have hnot : ¬ ((2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(L : ℤ))) := fun h => h2 h.2
          rw [ite_eq_right h1, ite_eq_right hnot, ite_eq_right h2, add_zero]
    have hrew : (if y ≤ (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) then y else 0) +
          ((∑ x : Fin L, if (2 : ℝ) ^ (-((x.1 + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(x.1 : ℤ)) then y else 0) +
           (if (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(L : ℤ)) then y else 0)) =
        ((if y ≤ (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) then y else 0) +
         (if (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(L : ℤ)) then y else 0)) +
        ∑ x : Fin L, if (2 : ℝ) ^ (-((x.1 + 1 : ℕ) : ℤ)) < y ∧ y ≤ (2 : ℝ) ^ (-(x.1 : ℤ)) then y else 0 := by ring
    simpa only [Fin.val_castSucc, Fin.val_last] using (hrew.trans (by rw [hsplit, ih]))

/-- Unified `L^k → L^2` additive energy extraction on any finite abelian group (handles BOTH `k ≥ 2` and `1 < k < 2`!). -/
private lemma energy_of_repCount_rpow {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    {k η : ℝ} (hk : 1 < k) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hsum : η * (A.card : ℝ) * (B.card : ℝ) ^ k ≤ ∑ z : G, ((repCount A B z : ℝ)) ^ k) :
    η ^ (max 1 (1 / (k - 1))) * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ addEnergy A B := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hk1 : 0 < k - 1 := by linarith
  by_cases hk2 : 2 ≤ k
  · have hle_e : η ^ (max 1 (1 / (k - 1))) ≤ η := by
      conv_rhs => rw [← Real.rpow_one η]
      exact Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (le_max_left 1 _)
    have hupper : ∑ z : G, ((repCount A B z : ℝ)) ^ k ≤ addEnergy A B * (B.card : ℝ) ^ (k - 2) := by
      rw [addEnergy, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hr0 : repCount A B z = 0
      · rw [hr0, Nat.cast_zero, Real.zero_rpow (by linarith), sq, zero_mul, zero_mul]
      · have hr_pos : (0 : ℝ) < (repCount A B z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have hsplit : ((repCount A B z : ℝ)) ^ k = ((repCount A B z : ℝ)) ^ 2 * ((repCount A B z : ℝ)) ^ (k - 2) := by
          rw [← Real.rpow_two, ← Real.rpow_add hr_pos]; congr 1; ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Real.rpow_le_rpow hr_pos.le (Nat.cast_le.mpr (repCount_le_card_right A B z)) (by linarith)
    have hB_split : (B.card : ℝ) ^ k = (B.card : ℝ) ^ 2 * (B.card : ℝ) ^ (k - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_add hB_pos]; congr 1; ring
    rw [hB_split] at hsum
    have hcomb : (η * (A.card : ℝ) * (B.card : ℝ) ^ 2) * (B.card : ℝ) ^ (k - 2) ≤
        addEnergy A B * (B.card : ℝ) ^ (k - 2) := by linarith [le_trans hsum hupper]
    have hE := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hB_pos (k - 2))
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_e hA_pos.le) (sq_nonneg _)) hE
  · push Not at hk2
    have hle_e : η ^ (max 1 (1 / (k - 1))) ≤ η ^ (1 / (k - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (le_max_right 1 _)
    have hconj : Real.HolderConjugate (1 / (2 - k)) (1 / (k - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · rw [one_lt_div (by linarith)]; linarith
      · rw [one_div, one_div, inv_inv, inv_inv]; ring
    let f : G → ℝ := fun z => ((repCount A B z : ℝ)) ^ (2 - k)
    let g : G → ℝ := fun z => (((repCount A B z : ℝ)) ^ 2) ^ (k - 1)
    have hfg : ∀ z : G, ((repCount A B z : ℝ)) ^ k = f z * g z := fun z => by
      by_cases hr0 : repCount A B z = 0
      · dsimp only [f, g]
        rw [hr0, Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
      · have hr_pos : (0 : ℝ) < (repCount A B z : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        dsimp only [f, g]
        rw [← Real.rpow_two, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; ring
    have hhold := Real.inner_le_Lp_mul_Lq Finset.univ f g hconj
    have hf_abs : ∀ z : G, |f z| = f z := fun z => abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hg_abs : ∀ z : G, |g z| = g z := fun z => abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
    simp_rw [hf_abs, hg_abs] at hhold
    have hf_sum : ∑ z : G, (f z) ^ (1 / (2 - k)) = (A.card : ℝ) * (B.card : ℝ) := by
      have h1 : ∀ z : G, (f z) ^ (1 / (2 - k)) = (repCount A B z : ℝ) := fun z => by
        dsimp only [f]
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by linarith : 2 - k ≠ 0), Real.rpow_one]
      simp_rw [h1]
      exact_mod_cast sum_repCount A B
    have hg_sum : ∑ z : G, (g z) ^ (1 / (k - 1)) = addEnergy A B := by
      have h1 : ∀ z : G, (g z) ^ (1 / (k - 1)) = ((repCount A B z : ℝ)) ^ 2 := fun z => by
        dsimp only [g]
        rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hk1.ne', Real.rpow_one]
      simp_rw [h1]; rfl
    simp_rw [hfg] at hsum
    rw [hf_sum, hg_sum, one_div_one_div, one_div_one_div] at hhold
    have hcomb := le_trans hsum hhold
    have hAB_pos : 0 < ((A.card : ℝ) * (B.card : ℝ)) ^ (2 - k) := Real.rpow_pos_of_pos (mul_pos hA_pos hB_pos) _
    have hdiv := div_le_div_of_nonneg_right hcomb hAB_pos.le
    rw [mul_div_cancel_left₀ _ hAB_pos.ne'] at hdiv
    have hlhs_eq : η * (A.card : ℝ) * (B.card : ℝ) ^ k / ((A.card : ℝ) * (B.card : ℝ)) ^ (2 - k) =
        η * ((A.card : ℝ) * (B.card : ℝ) ^ 2) ^ (k - 1) := by
      rw [Real.mul_rpow hA_pos.le hB_pos.le, Real.mul_rpow hA_pos.le (sq_nonneg _),
          ← Real.rpow_two (B.card : ℝ), ← Real.rpow_mul hB_pos.le]
      rw [div_eq_iff (mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)).ne']
      calc η * (A.card : ℝ) * (B.card : ℝ) ^ k
          = η * ((A.card : ℝ) ^ (k - 1) * (A.card : ℝ) ^ (2 - k)) *
              ((B.card : ℝ) ^ (2 * (k - 1)) * (B.card : ℝ) ^ (2 - k)) := by
            rw [← Real.rpow_add hA_pos, ← Real.rpow_add hB_pos]
            have h1 : k - 1 + (2 - k) = 1 := by ring
            have h2 : 2 * (k - 1) + (2 - k) = k := by ring
            rw [h1, h2, Real.rpow_one]
        _ = η * ((A.card : ℝ) ^ (k - 1) * (B.card : ℝ) ^ (2 * (k - 1))) *
              ((A.card : ℝ) ^ (2 - k) * (B.card : ℝ) ^ (2 - k)) := by ring
    rw [hlhs_eq] at hdiv
    have hE_nn : 0 ≤ addEnergy A B := Finset.sum_nonneg fun z _ => sq_nonneg _
    have hrpow := Real.rpow_le_rpow (mul_nonneg hη0.le (Real.rpow_nonneg (mul_nonneg hA_pos.le (sq_nonneg _)) _))
      hdiv (by positivity : (0 : ℝ) ≤ 1 / (k - 1))
    rw [Real.mul_rpow hη0.le (Real.rpow_nonneg (mul_nonneg hA_pos.le (sq_nonneg _)) _),
        ← Real.rpow_mul (mul_nonneg hA_pos.le (sq_nonneg _)), mul_one_div_cancel hk1.ne', Real.rpow_one,
        ← Real.rpow_mul hE_nn, mul_one_div_cancel hk1.ne', Real.rpow_one] at hrpow
    have hstep := mul_le_mul_of_nonneg_right hle_e (mul_nonneg hA_pos.le (sq_nonneg (B.card : ℝ)))
    linarith

/-- **Deterministic Case B Engine (`lemma_caseB_deterministic_bound`):**
Given a uniform distribution `τ` on `B ⊆ ZMod (p ^ (R * d))` and ANY distribution `σ` satisfying
a Uniform Scale-`j` Young Ceiling `Z_bound`, if `lkNorm k (convDist σ τ) > p ^ (-δ M / k) * lkNorm k σ`,
then `σ` obeys a completely `B`-independent `lkNorm` ceiling controlled by `Z_bound` at a scale
vector `j : Fin R → ℕ` whose total drop `∑ (d - j s)` is forced large by `|B|`. -/
private lemma lemma_caseB_deterministic_bound {p d R m : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hd : 1 ≤ d) (hR : 1 ≤ R) (hm : 1 ≤ m)
    {k δ : ℝ} (hk : 1 < k) (hδ0 : 0 < δ) (hδ_le_k : δ ≤ k)
    (σ : ProbDist (ZMod (p ^ (R * d))))
    (Z_bound : Fin R → ℕ → ℝ)
    (hZ_pos : ∀ (s : Fin R) (j : ℕ), j ≤ d → 0 < Z_bound s j)
    (hZ_ceil : ∀ (s : Fin R) (j : ℕ) (hj : j ≤ d) (z : ZMod (p ^ (s.1 * d))),
      0 < projDist p (Nat.mul_le_mul_right d s.2.le) σ z →
      lkSum k (blockCondDist (add_mul_le_mul_of_lt s.2 hj) σ z) ≤ Z_bound s j)
    (B : Finset (ZMod (p ^ (R * d)))) (hB : B.Nonempty)
    (τ : ProbDist (ZMod (p ^ (R * d))))
    (hτ : ∀ y : ZMod (p ^ (R * d)), τ y = if y ∈ B then (B.card : ℝ)⁻¹ else 0)
    (hCaseB : (p : ℝ) ^ (-δ * ((R * d : ℕ) : ℝ) / k) * lkNorm k σ < lkNorm k (convDist σ τ))
    (hB_large :
      let M := R * d
      let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
      let e_k : ℝ := max 1 (1 / (k - 1))
      let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
      (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (B.card : ℝ)) :
    let M := R * d
    let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
    let e_k : ℝ := max 1 (1 / (k - 1))
    let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
    let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
    let B_d := Nat.log 2 (p ^ d) + 1
    let L_d := (d + 1) * B_d
    let L'_d := B_d * B_d
    ∃ j : Fin R → ℕ,
      (∀ s : Fin R, j s ≤ d) ∧
      ((δ_last / 12) ^ m) * (B.card : ℝ) ≤ ((2 * L_d : ℕ) : ℝ) ^ R * (p : ℝ) ^ (∑ s : Fin R, (d - j s)) ∧
      lkNorm k σ ≤
        (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
        ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
        ((4 * L'_d : ℕ) : ℝ) ^ R *
        (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
          ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k)) *
        ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ))) := by
  classical
  dsimp only
  let M := R * d
  have hM_pos : 0 < M := Nat.mul_pos hR hd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  let L_dyad : ℕ := 4 * M * (Nat.log 2 p + 1) + 2
  have hL_dyad_pos : 0 < L_dyad := by dsimp only [L_dyad]; omega
  -- Step 1: Dyadic bucketing of `σ`
  let A_b : Fin L_dyad → Finset (ZMod (p ^ M)) := fun i =>
    Finset.univ.filter (fun x => (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℤ)) < σ x ∧ σ x ≤ (2 : ℝ) ^ (-(i.1 : ℤ)))
  let σ_b : Fin L_dyad → ZMod (p ^ M) → ℝ := fun i x => if x ∈ A_b i then σ x else 0
  let σ_tail : ZMod (p ^ M) → ℝ := fun x => if σ x ≤ (2 : ℝ) ^ (-(L_dyad : ℤ)) then σ x else 0
  have hconv_split : ∀ z : ZMod (p ^ M),
      convDist σ τ z =
        (∑ y : ZMod (p ^ M), σ_tail (z - y) * τ y) +
        ∑ i : Fin L_dyad, (∑ y : ZMod (p ^ M), σ_b i (z - y) * τ y) := by
    intro z
    rw [convDist_apply, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← add_mul]
    congr 1
    have hdp := dyadic_partition_sum L_dyad (σ.nonneg (z - y)) (σ.le_one (z - y))
    refine hdp.symm.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [σ_b, A_b]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Minkowski inequality across tail + `L_dyad` dyadic buckets
  let term_tail : ZMod (p ^ M) → ℝ := fun z => ∑ y : ZMod (p ^ M), σ_tail (z - y) * τ y
  let term_b : Fin L_dyad → ZMod (p ^ M) → ℝ := fun i z => ∑ y : ZMod (p ^ M), σ_b i (z - y) * τ y
  have hterm_tail_nn : ∀ z, 0 ≤ term_tail z := fun z =>
    Finset.sum_nonneg fun y _ => mul_nonneg (by dsimp only [σ_tail]; split_ifs; exact σ.nonneg _; exact le_rfl) (τ.nonneg y)
  have hterm_b_nn : ∀ i z, 0 ≤ term_b i z := fun i z =>
    Finset.sum_nonneg fun y _ => mul_nonneg (by dsimp only [σ_b]; split_ifs; exact σ.nonneg _; exact le_rfl) (τ.nonneg y)
  have hmink_tot : lkNorm k (convDist σ τ) ≤
      (∑ z : ZMod (p ^ M), (term_tail z) ^ k) ^ (1 / k) +
      ∑ i : Fin L_dyad, (∑ z : ZMod (p ^ M), (term_b i z) ^ k) ^ (1 / k) := by
    let g_all : Option (Fin L_dyad) → ZMod (p ^ M) → ℝ
      | none => term_tail
      | some i => term_b i
    have hsum_all : ∀ z : ZMod (p ^ M), convDist σ τ z = ∑ o : Option (Fin L_dyad), g_all o z := fun z => by
      rw [Fintype.sum_option]; exact hconv_split z
    have hmink := lp_sum_le_sum_lp (Finset.univ : Finset (Option (Fin L_dyad))) Finset.univ g_all
      (fun o _ z _ => by cases o with | none => exact hterm_tail_nn z | some i => exact hterm_b_nn i z) hk.le
    rw [Fintype.sum_option] at hmink
    have hlhs : lkNorm k (convDist σ τ) = (∑ z : ZMod (p ^ M), (∑ o : Option (Fin L_dyad), g_all o z) ^ k) ^ (1 / k) := by
      unfold lkNorm lkSum; congr 1; exact Finset.sum_congr rfl fun z _ => by rw [hsum_all z]
    rw [hlhs]; exact hmink
  -- Step 2: Kill the tail using `2 ^ (-L_dyad) ≤ (1/4) * p ^ (-4 M)`
  have htail_le : (∑ z : ZMod (p ^ M), (term_tail z) ^ k) ^ (1 / k) ≤
      (1 / 2 : ℝ) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ := by
    have h2_pow : (4 : ℝ) * (p : ℝ) ^ (4 * M) ≤ (2 : ℝ) ^ L_dyad := by
      have hp_lt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have hpow : p ^ (4 * M) ≤ (2 ^ (Nat.log 2 p + 1)) ^ (4 * M) := Nat.pow_le_pow_left hp_lt.le (4 * M)
      rw [← pow_mul, mul_comm (Nat.log 2 p + 1) (4 * M)] at hpow
      have hnat : 4 * p ^ (4 * M) ≤ 2 ^ L_dyad := by
        dsimp only [L_dyad]; rw [pow_add]; norm_num; linarith
      exact_mod_cast hnat
    have h2_inv : (2 : ℝ) ^ (-(L_dyad : ℤ)) ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ))) := by
      rw [zpow_neg, zpow_natCast, Real.rpow_neg hp_pos.le, show (4 : ℝ) * (M : ℝ) = ((4 * M : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have h1 : (2 : ℝ) ^ L_dyad ≠ 0 := by positivity
      have h2 : (p : ℝ) ^ (4 * M) ≠ 0 := by positivity
      rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    have hpt_tail : ∀ z : ZMod (p ^ M), term_tail z ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ))) := fun z => by
      calc term_tail z ≤ ∑ y : ZMod (p ^ M), (2 : ℝ) ^ (-(L_dyad : ℤ)) * τ y := by
            refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (τ.nonneg y)
            dsimp only [σ_tail]; split_ifs with h
            · exact h
            · positivity
        _ = (2 : ℝ) ^ (-(L_dyad : ℤ)) := by rw [← Finset.mul_sum, τ.sum_eq_one, mul_one]
        _ ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ))) := h2_inv
    have hnorm_tail : (∑ z : ZMod (p ^ M), (term_tail z) ^ k) ^ (1 / k) ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(3 * (M : ℝ))) := by
      have hsum : ∑ z : ZMod (p ^ M), (term_tail z) ^ k ≤
          ((p : ℝ) ^ M) * ((1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ)))) ^ k := by
        calc _ ≤ ∑ _z : ZMod (p ^ M), ((1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ)))) ^ k :=
              Finset.sum_le_sum fun z _ => Real.rpow_le_rpow (hterm_tail_nn z) (hpt_tail z) hk0.le
          _ = (Fintype.card (ZMod (p ^ M)) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ((p : ℝ) ^ M) * _ := by rw [ZMod.card, Nat.cast_pow]
      have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hterm_tail_nn z) k)
        hsum (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [Real.mul_rpow (pow_nonneg hp_pos.le M) (Real.rpow_nonneg (by positivity) k),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * (p : ℝ) ^ (-(4 * (M : ℝ)))),
          mul_one_div_cancel hk0.ne', Real.rpow_one, ← Real.rpow_natCast (p : ℝ) M,
          ← Real.rpow_mul hp_pos.le] at hr
      refine le_trans hr ?_
      have hexp_le : (p : ℝ) ^ ((M : ℝ) * (1 / k)) * (p : ℝ) ^ (-(4 * (M : ℝ))) ≤ (p : ℝ) ^ (-(3 * (M : ℝ))) := by
        rw [← Real.rpow_add hp_pos]
        refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
        have hMk : (M : ℝ) * (1 / k) ≤ (M : ℝ) := by
          rw [mul_one_div]; exact div_le_self (Nat.cast_nonneg M) hk.le
        linarith
      linarith [mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hσ_lb : (p : ℝ) ^ (-(M : ℝ)) ≤ lkNorm k σ := by
      have hcard : (Fintype.card (ZMod (p ^ M)) : ℝ) = (p : ℝ) ^ M := by rw [ZMod.card, Nat.cast_pow]
      have h1 := lkSum_ge_card_inv_rpow hk σ
      rw [hcard] at h1
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pow_nonneg hp_pos.le M) _) h1 (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [← Real.rpow_natCast (p : ℝ) M, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le] at h2
      refine le_trans ?_ h2
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
      have hrat : (k - 1) / k ≤ 1 := (div_le_one hk0).mpr (by linarith)
      have hmul : (M : ℝ) * ((k - 1) / k) ≤ (M : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg M) hrat
      have : (M : ℝ) * -(k - 1) * (1 / k) = -((M : ℝ) * ((k - 1) / k)) := by ring
      linarith
    have hδ_lb : (p : ℝ) ^ (-(M : ℝ)) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) := by
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
      have h1 : δ / k ≤ 1 := (div_le_one hk0).mpr hδ_le_k
      have h2 : (δ / k) * (M : ℝ) ≤ (M : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg M) h1
      have : -δ * (M : ℝ) / k = -((δ / k) * (M : ℝ)) := by ring
      linarith
    have hprod_lb : (p : ℝ) ^ (-(2 * (M : ℝ))) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ := by
      have h1 := mul_le_mul hδ_lb hσ_lb (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hp_pos.le _)
      rw [← Real.rpow_add hp_pos] at h1
      refine le_trans (le_of_eq ?_) h1; congr 1; ring
    have hp3_le2 : (p : ℝ) ^ (-(3 * (M : ℝ))) ≤ (p : ℝ) ^ (-(2 * (M : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [Nat.cast_nonneg (α := ℝ) M])
    linarith [Real.rpow_pos_of_pos hp_pos (-(2 * (M : ℝ)))]
  -- Step 3: Pigeonhole winning dyadic bucket `i₀ : Fin L_dyad`
  have hsum_gt : (1 / 2 : ℝ) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ <
      ∑ i : Fin L_dyad, (∑ z : ZMod (p ^ M), (term_b i z) ^ k) ^ (1 / k) := by linarith
  have huniv_ne : (Finset.univ : Finset (Fin L_dyad)).Nonempty := ⟨⟨0, hL_dyad_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L_dyad))
    (fun i => (∑ z : ZMod (p ^ M), (term_b i z) ^ k) ^ (1 / k)) huniv_ne
  have hwin : (1 / (2 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ <
      (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) := by
    have hsum_le : ∑ i : Fin L_dyad, (∑ z : ZMod (p ^ M), (term_b i z) ^ k) ^ (1 / k) ≤
        (L_dyad : ℝ) * (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) := by
      calc _ ≤ ∑ _i : Fin L_dyad, (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) :=
            Finset.sum_le_sum fun i _ => hi₀_max i (Finset.mem_univ i)
        _ = (L_dyad : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL_R : (0 : ℝ) < (L_dyad : ℝ) := Nat.cast_pos.mpr hL_dyad_pos
    have h1 := lt_of_lt_of_le hsum_gt hsum_le
    have h2 := (div_lt_iff₀ hL_R).mpr (by linarith : (1 / 2 : ℝ) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ <
      (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) * (L_dyad : ℝ))
    refine lt_of_eq_of_lt ?_ h2; ring
  -- Step 4: Set `A := A_b i₀`, `lam := 2 ^ (-i₀)` and extract BOTH `lkNorm k σ` bound AND additive energy!
  let A : Finset (ZMod (p ^ M)) := A_b i₀
  let lam : ℝ := (2 : ℝ) ^ (-(i₀.1 : ℤ))
  have hlam_pos : 0 < lam := zpow_pos (by norm_num) _
  have hA_bounds : ∀ a ∈ A, (1 / 2 : ℝ) * lam ≤ σ a ∧ σ a ≤ lam := by
    intro a ha
    have h1 := (Finset.mem_filter.mp ha).2
    have hhalf : (1 / 2 : ℝ) * lam = (2 : ℝ) ^ (-((i₀.1 + 1 : ℕ) : ℤ)) := by
      dsimp only [lam]
      have : (-((i₀.1 + 1 : ℕ) : ℤ)) = (-(i₀.1 : ℤ)) + (-1 : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    exact ⟨by linarith [h1.1], h1.2⟩
  have hterm_le_rep : ∀ z : ZMod (p ^ M),
      term_b i₀ z ≤ lam * (B.card : ℝ)⁻¹ * (repCount A B z : ℝ) := by
    intro z
    have hB_count : ∑ y : ZMod (p ^ M), (if z - y ∈ A ∧ y ∈ B then (1 : ℝ) else 0) = (repCount A B z : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      unfold repCount
      let e : { y : ZMod (p ^ M) // y ∈ Finset.univ.filter (fun y => z - y ∈ A ∧ y ∈ B) } ≃
          { a : ZMod (p ^ M) // a ∈ A.filter (fun a => z - a ∈ B) } :=
        { toFun := fun y => ⟨z - y.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp y.2).2.1, by rw [sub_sub_cancel]; exact (Finset.mem_filter.mp y.2).2.2⟩⟩
          invFun := fun a => ⟨z - a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by rw [sub_sub_cancel]; exact (Finset.mem_filter.mp a.2).1, (Finset.mem_filter.mp a.2).2⟩⟩⟩
          left_inv := fun y => Subtype.ext (sub_sub_cancel z y.1)
          right_inv := fun a => Subtype.ext (sub_sub_cancel z a.1) }
      simpa only [Fintype.card_coe] using Fintype.card_congr e
    calc term_b i₀ z = ∑ y : ZMod (p ^ M), σ_b i₀ (z - y) * τ y := rfl
      _ ≤ ∑ y : ZMod (p ^ M), (lam * (B.card : ℝ)⁻¹) * (if z - y ∈ A ∧ y ∈ B then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun y _ => ?_
            dsimp only [σ_b]; rw [hτ y]
            by_cases h1 : z - y ∈ A
            · by_cases h2 : y ∈ B
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one]
                exact mul_le_mul_of_nonneg_right (hA_bounds _ h1).2 (inv_nonneg.mpr (Nat.cast_nonneg _))
              · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h : z - y ∈ A ∧ y ∈ B => h2 h.2), mul_zero, mul_zero]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h : z - y ∈ A ∧ y ∈ B => h1 h.1), mul_zero]
      _ = lam * (B.card : ℝ)⁻¹ * (repCount A B z : ℝ) := by rw [← Finset.mul_sum, hB_count]
  have hnorm_le_rep : (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) ≤
      lam * (B.card : ℝ)⁻¹ * (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k) := by
    have hsum_le : ∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k ≤
        (lam * (B.card : ℝ)⁻¹) ^ k * ∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Real.mul_rpow (mul_nonneg hlam_pos.le (inv_nonneg.mpr (Nat.cast_nonneg _))) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (hterm_b_nn i₀ z) (hterm_le_rep z) hk0.le
    have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hterm_b_nn i₀ z) k)
      hsum_le (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) k) (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (Nat.cast_nonneg _) k),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ lam * (B.card : ℝ)⁻¹), mul_one_div_cancel hk0.ne', Real.rpow_one] at hr
    exact hr
  have hnorm_le_A : (∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k) ^ (1 / k) ≤ lam * (A.card : ℝ) ^ (1 / k) := by
    have hsum_k : ∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k ≤ lam ^ k * (A.card : ℝ) := by
      have hpt_z : ∀ z : ZMod (p ^ M), (term_b i₀ z) ^ k ≤ ∑ y : ZMod (p ^ M), τ y * (σ_b i₀ (z - y)) ^ k := fun z => by
        have h1 := rpow_sum_mul_le Finset.univ (fun y => τ y) (fun y => σ_b i₀ (z - y))
          (fun y _ => τ.nonneg y) τ.sum_eq_one
          (fun y _ => by dsimp only [σ_b]; split_ifs; exact σ.nonneg _; exact le_rfl) hk
        have hcomm : term_b i₀ z = ∑ y : ZMod (p ^ M), τ y * σ_b i₀ (z - y) :=
          Finset.sum_congr rfl fun y _ => mul_comm _ _
        rwa [← hcomm] at h1
      calc ∑ z : ZMod (p ^ M), (term_b i₀ z) ^ k
          ≤ ∑ z : ZMod (p ^ M), ∑ y : ZMod (p ^ M), τ y * (σ_b i₀ (z - y)) ^ k := Finset.sum_le_sum fun z _ => hpt_z z
        _ = ∑ y : ZMod (p ^ M), τ y * ∑ z : ZMod (p ^ M), (σ_b i₀ (z - y)) ^ k := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ y : ZMod (p ^ M), τ y * ∑ x : ZMod (p ^ M), (σ_b i₀ x) ^ k := by
              refine Finset.sum_congr rfl fun y _ => congrArg (τ y * ·) ?_
              exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl
        _ = ∑ x : ZMod (p ^ M), (σ_b i₀ x) ^ k := by rw [← Finset.sum_mul, τ.sum_eq_one, one_mul]
        _ = ∑ x ∈ A, (σ x) ^ k := by
              trans ∑ x : ZMod (p ^ M), if x ∈ A then (σ x) ^ k else 0
              · refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [σ_b]; by_cases h : x ∈ A_b i₀ <;> simp [h, Real.zero_rpow hk0.ne', A]
              · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ ≤ ∑ _x ∈ A, lam ^ k := Finset.sum_le_sum fun x hx =>
              Real.rpow_le_rpow (σ.nonneg x) (hA_bounds x hx).2 hk0.le
        _ = lam ^ k * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hterm_b_nn i₀ z) k)
      hsum_k (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [Real.mul_rpow (Real.rpow_nonneg hlam_pos.le k) (Nat.cast_nonneg _),
        ← Real.rpow_mul hlam_pos.le, mul_one_div_cancel hk0.ne', Real.rpow_one] at hr
    exact hr
  have hσ_pos : 0 < lkNorm k σ := by
    have h1 := lkSum_ge_card_inv_rpow hk σ
    have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (p ^ M)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hcard_pos _) h1) _
  have hA_ne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have h0 : lam * (A.card : ℝ) ^ (1 / k) = 0 := by rw [hAe, Finset.card_empty, Nat.cast_zero, Real.zero_rpow (by positivity), mul_zero]
    have hpos : 0 < (1 / (2 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ := by positivity
    linarith [lt_of_lt_of_le hwin hnorm_le_A]
  have hσ_le_A : lkNorm k σ ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * (lam * (A.card : ℝ) ^ (1 / k)) := by
    have h1 := (lt_of_lt_of_le hwin hnorm_le_A).le
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k))
    have hcancel : (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
        ((1 / (2 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ) = lkNorm k σ := by
      have hp_c : (p : ℝ) ^ (δ * (M : ℝ) / k) * (p : ℝ) ^ (-δ * (M : ℝ) / k) = 1 := by
        rw [← Real.rpow_add hp_pos, show δ * (M : ℝ) / k + -δ * (M : ℝ) / k = 0 by ring, Real.rpow_zero]
      have hL_ne : (2 * (L_dyad : ℝ)) ≠ 0 := by positivity
      calc _ = ((2 * (L_dyad : ℝ)) * (1 / (2 * (L_dyad : ℝ)))) *
                ((p : ℝ) ^ (δ * (M : ℝ) / k) * (p : ℝ) ^ (-δ * (M : ℝ) / k)) * lkNorm k σ := by ring
        _ = lkNorm k σ := by rw [mul_one_div_cancel hL_ne, hp_c, one_mul, one_mul]
    rwa [hcancel] at hmul
  have hA_le_2σ : lam * (A.card : ℝ) ^ (1 / k) ≤ 2 * lkNorm k σ := by
    have h1 : ((1 / 2 : ℝ) * lam) ^ k * (A.card : ℝ) ≤ lkSum k σ := by
      calc ((1 / 2 : ℝ) * lam) ^ k * (A.card : ℝ)
          = ∑ _a ∈ A, ((1 / 2 : ℝ) * lam) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ A, (σ a) ^ k := Finset.sum_le_sum fun a ha =>
              Real.rpow_le_rpow (by positivity) (hA_bounds a ha).1 hk0.le
        _ ≤ ∑ a : ZMod (p ^ M), (σ a) ^ k :=
              Finset.sum_le_univ_sum_of_nonneg fun a => Real.rpow_nonneg (σ.nonneg a) k
    have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) k) (Nat.cast_nonneg _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * lam), mul_one_div_cancel hk0.ne', Real.rpow_one] at hr
    change ((1 / 2 : ℝ) * lam) * (A.card : ℝ) ^ (1 / k) ≤ lkNorm k σ at hr
    linarith
  -- Step 5: Extract additive energy `addEnergy A B ≥ K⁻¹ |A| |B|^2`
  let η : ℝ := ((4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k)) ^ (-k)
  have hbase_ge1 : 1 ≤ (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) := by
    have h4L : (1 : ℝ) ≤ 4 * (L_dyad : ℝ) := by
      have : (1 : ℝ) ≤ (L_dyad : ℝ) := by exact_mod_cast hL_dyad_pos
      linarith
    exact one_le_mul_of_one_le_of_one_le h4L (Real.one_le_rpow hp_ge1 (by positivity))
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1 (by linarith)
  have hrep_lb : η * (A.card : ℝ) * (B.card : ℝ) ^ k ≤ ∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k := by
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have h1 : (1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * (lam * (A.card : ℝ) ^ (1 / k)) ≤
        lam * (B.card : ℝ)⁻¹ * (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k) := by
      have ha : (1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * (lam * (A.card : ℝ) ^ (1 / k)) ≤
          (1 / (2 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ := by
        have hm := mul_le_mul_of_nonneg_left hA_le_2σ (by positivity : (0 : ℝ) ≤ (1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k))
        linarith [show (1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * (2 * lkNorm k σ) =
            (1 / (2 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ by ring]
      exact le_trans ha (le_trans hwin.le hnorm_le_rep)
    have h2 : (1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * (A.card : ℝ) ^ (1 / k) * (B.card : ℝ) ≤
        (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hB_pos.le
      have hc1 : lam * (B.card : ℝ)⁻¹ * (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k) * (B.card : ℝ) =
          lam * (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k) := by
        rw [mul_right_comm, mul_assoc lam, inv_mul_cancel₀ hB_pos.ne', mul_one]
      rw [hc1] at hmul
      exact le_of_mul_le_mul_left (by linarith : lam * ((1 / (4 * (L_dyad : ℝ))) * (p : ℝ) ^ (-δ * (M : ℝ) / k) * (A.card : ℝ) ^ (1 / k) * (B.card : ℝ)) ≤
        lam * (∑ z : ZMod (p ^ M), ((repCount A B z : ℝ)) ^ k) ^ (1 / k)) hlam_pos
    have hr := Real.rpow_le_rpow (by positivity) h2 hk0.le
    rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (Nat.cast_nonneg _) k),
        one_div_mul_cancel hk0.ne', Real.rpow_one] at hr
    refine le_trans (le_of_eq ?_) hr
    rw [Real.mul_rpow (by positivity) hB_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hk0.ne', Real.rpow_one]
    congr 2
    dsimp only [η]
    rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith), mul_inv,
        ← Real.rpow_neg hp_pos.le, one_div]
    congr 2; ring
  let e_k : ℝ := max 1 (1 / (k - 1))
  let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
  have hK_eq : K⁻¹ = η ^ e_k := by
    have hK_pow : ((4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k)) ^ (k * e_k) = K := by
      dsimp only [K]
      rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * (L_dyad : ℝ)) (Real.rpow_nonneg hp_pos.le _),
          ← Real.rpow_mul hp_pos.le]
      congr 2; field_simp [hk0.ne']
    rw [← hK_pow, ← Real.rpow_neg (by linarith)]
    dsimp only [η]
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k))]
    congr 1; ring
  have hK_ge1 : 1 ≤ K := by
    have h1 : K⁻¹ ≤ 1 := by rw [hK_eq]; exact Real.rpow_le_one hη0.le hη1 (le_trans zero_le_one (le_max_left 1 _))
    have hK0 : 0 < K := by positivity
    rwa [inv_le_one₀ hK0] at h1
  have hE : K⁻¹ * (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ addEnergy A B := by
    rw [hK_eq]; exact energy_of_repCount_rpow A B hA_ne hB hk hη0 hη1 hrep_lb
  -- Step 6: Invoke `theorem_asymmetric_bsg_plunnecke` at `k_sum = p ^ d`
  obtain ⟨A', H, hA'_sub, hA'_ne, hH_ne, hA'_lb, hH_lb, hAH_ub⟩ :=
    theorem_asymmetric_bsg_plunnecke A B hA_ne hB hK_ge1 hE m (p ^ d) hm hB_large
  -- Step 7: Invoke `lemma_bottom_up_regularization_backward_induction`
  obtain ⟨j, A'', hj_le, hA''_sub, hA''_ne, hH_ub, hA'_ub, hback_ub⟩ :=
    lemma_bottom_up_regularization_backward_induction hp hd hk σ Z_bound hZ_pos hZ_ceil A' H hA'_ne hH_ne hlam_pos
      (fun a ha => (hA_bounds a (hA'_sub ha)).1)
  refine ⟨j, hj_le, le_trans hH_lb hH_ub, ?_⟩
  -- Step 8: Combine `hσ_le_A`, `hA'_lb`, `hA'_ub`, `hAH_ub`, `hback_ub`!
  let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
  let B_d := Nat.log 2 (p ^ d) + 1
  let L'_d := B_d * B_d
  have hδ_last_pos : 0 < δ_last := by dsimp only [δ_last]; positivity
  have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'_ne.card_pos
  have hA_le_A'' : (A.card : ℝ) ≤ (16 * K ^ 2 / δ_last) * ((4 * L'_d : ℕ) : ℝ) ^ R * (A''.card : ℝ) := by
    have h1 : (A.card : ℝ) ≤ (16 * K ^ 2 / δ_last) * (A'.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hA'_lb (by positivity : (0 : ℝ) ≤ 16 * K ^ 2 / δ_last)
      have hc : (16 * K ^ 2 / δ_last) * (δ_last / (16 * K ^ 2)) = 1 := by
        field_simp [hδ_last_pos.ne', (show K ≠ 0 by linarith)]
      rw [← mul_assoc, hc, one_mul] at hm
      exact hm
    calc (A.card : ℝ) ≤ (16 * K ^ 2 / δ_last) * (A'.card : ℝ) := h1
      _ ≤ (16 * K ^ 2 / δ_last) * (((4 * L'_d : ℕ) : ℝ) ^ R * (A''.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hA'_ub (by positivity)
      _ = (16 * K ^ 2 / δ_last) * ((4 * L'_d : ℕ) : ℝ) ^ R * (A''.card : ℝ) := by ring
  have hA_rpow : (A.card : ℝ) ^ (1 / k) ≤
      (16 * K ^ 2 / δ_last) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) * (A''.card : ℝ) ^ (1 / k) := by
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_A'' (by positivity : (0 : ℝ) ≤ 1 / k)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
        Real.mul_rpow (by positivity) (by positivity)] at hr
    exact hr
  have hγ_eq : (Fintype.card (ZMod (p ^ M)) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) = (p : ℝ) ^ ((M : ℝ) / (m : ℝ)) := by
    rw [ZMod.card, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have hAH_div : ((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow (p ^ d) H).card : ℝ) / (A'.card : ℝ) ≤
      ((4 * L'_d : ℕ) : ℝ) ^ R * ((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
        ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) := by
    rw [hγ_eq] at hAH_ub
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (div_le_iff₀ hA'_pos).mpr hAH_ub
  have hAH_rpow : (((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow (p ^ d) H).card : ℝ) / (A'.card : ℝ)) ^ ((k - 1) / k) ≤
      (((4 * L'_d : ℕ) : ℝ) ^ R) ^ ((k - 1) / k) *
      (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
        ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k)) := by
    have hr := Real.rpow_le_rpow (by positivity) hAH_div (div_nonneg hk1.le hk0.le)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hr
    exact hr
  have hL'_merge : (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ ((k - 1) / k) =
      ((4 * L'_d : ℕ) : ℝ) ^ R := by
    have hL'_pos : (0 : ℝ) < ((4 * L'_d : ℕ) : ℝ) ^ R := by
      have : 0 < 4 * L'_d := by dsimp only [L'_d, B_d]; positivity
      positivity
    rw [← Real.rpow_add hL'_pos, show (1 / k) + (k - 1) / k = 1 by field_simp [hk0.ne']; ring, Real.rpow_one]
  calc lkNorm k σ
      ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * (lam * (A.card : ℝ) ^ (1 / k)) := hσ_le_A
    _ ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          (lam * ((16 * K ^ 2 / δ_last) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) * (A''.card : ℝ) ^ (1 / k))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_rpow hlam_pos.le) (by positivity)
    _ = (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          (16 * K ^ 2 / δ_last) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) *
          (lam * (A''.card : ℝ) ^ (1 / k)) := by ring
    _ ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          (16 * K ^ 2 / δ_last) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) *
          (2 * ((((4 * L'_d : ℕ) : ℝ) ^ R * ((A' + sumsetPow (p ^ d) H).card : ℝ) / (A'.card : ℝ)) ^ ((k - 1) / k)) *
            ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hback_ub (by positivity)
    _ ≤ (2 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          (16 * K ^ 2 / δ_last) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) *
          (2 * ((((4 * L'_d : ℕ) : ℝ) ^ R) ^ ((k - 1) / k) *
            (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
              ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k))) *
            ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAH_rpow (by norm_num))
            (Finset.prod_nonneg fun s _ => mul_nonneg (Real.rpow_nonneg (hZ_pos s (j s) (hj_le s)).le _)
              (Real.rpow_nonneg hp_pos.le _))) (by positivity)
    _ = (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
          ((((4 * L'_d : ℕ) : ℝ) ^ R) ^ (1 / k) * (((4 * L'_d : ℕ) : ℝ) ^ R) ^ ((k - 1) / k)) *
          (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
            ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k)) *
          ∏ s : Fin R, ((Z_bound s (j s)) ^ (1 / k) * (p : ℝ) ^ (-((k - 1) / k) * ((d - j s : ℕ) : ℝ))) := by ring
    _ = _ := by rw [hL'_merge]

/-! ### Subsection 3.6: Independent-Block Union Bound & Prime-Projected Exact `L^k`-Dimension -/

private lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, add_zero, Real.zero_rpow hθ0.ne', add_zero]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have ha_le : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hb_le : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have ha_r : a / (a + b) ≤ (a / (a + b)) ^ θ := by
      by_cases ha0 : a = 0
      · rw [ha0, zero_div, Real.zero_rpow hθ0.ne']
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        conv_lhs => rw [← Real.rpow_one (a / (a + b))]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab_pos) ha_le hθ1
    have hb_r : b / (a + b) ≤ (b / (a + b)) ^ θ := by
      by_cases hb0 : b = 0
      · rw [hb0, zero_div, Real.zero_rpow hθ0.ne']
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        conv_lhs => rw [← Real.rpow_one (b / (a + b))]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab_pos) hb_le hθ1
    have hsum1 : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
      have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab_pos.ne']
      linarith
    rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div] at hsum1
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hab_pos θ)).mp hsum1
    linarith

private lemma exists_rpow_ge_quad {b c A B : ℝ} (hb : 1 < b) (hc : 0 < c) (_hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * (n : ℝ) ^ 2 + B ≤ b ^ (c * (n : ℝ)) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  set lam := c * Real.log b
  have hlam : 0 < lam := mul_pos hc hlogb
  obtain ⟨N0, hN0⟩ := exists_nat_gt (6 * (A + B + 1) / lam ^ 3)
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N0 1) hn
  have hn_gt : 6 * (A + B + 1) / lam ^ 3 < (n : ℝ) :=
    lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn))
  have hlin : A * (n : ℝ) ^ 2 + B ≤ (lam * (n : ℝ)) ^ 3 / 6 := by
    have h1 : 6 * (A + B + 1) < lam ^ 3 * (n : ℝ) := by
      have := (div_lt_iff₀ (pow_pos hlam 3)).mp hn_gt; linarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : A * (n : ℝ) ^ 2 + B ≤ (A + B + 1) * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have h3 : (A + B + 1) * (n : ℝ) ^ 2 ≤ (lam ^ 3 * (n : ℝ) / 6) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h4 : (lam ^ 3 * (n : ℝ) / 6) * (n : ℝ) ^ 2 = (lam * (n : ℝ)) ^ 3 / 6 := by ring
    linarith
  have hexp : (lam * (n : ℝ)) ^ 3 / 6 ≤ Real.exp (lam * (n : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg n)) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have h0 : 0 ≤ lam * (n : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg n)
    nlinarith [sq_nonneg (lam * (n : ℝ))]
  have hpow_eq : b ^ (c * (n : ℝ)) = Real.exp (lam * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1; dsimp only [lam]; ring
  rw [hpow_eq]; exact le_trans hlin hexp

private lemma tsum_negBinWeight_M_Lk_pow (L : ℕ) (hL : 1 ≤ L) {k : ℝ} (hk : 1 < k) :
    ∀ n : ℕ,
      Summable (fun S_pre : Fin n → ℕ =>
        negBinWeight L n S_pre * ((∏ j : Fin n, (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)) ∧
      ∑' S_pre : Fin n → ℕ,
        negBinWeight L n S_pre * ((∏ j : Fin n, (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k) =
        (M_Lk L k) ^ n
  | 0 => by
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]; simp [negBinWeight]
  | n + 1 => by
      have ih := tsum_negBinWeight_M_Lk_pow L hL hk n
      have h1 := summable_M_Lk_term L hL hk
      let g1 : ℕ → ℝ := fun S => negBin1 L S * (((S - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)
      let g2 : (Fin n → ℕ) → ℝ := fun S =>
        negBinWeight L n S * ((∏ j : Fin n, (S j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)
      have hprod : Summable (fun p : ℕ × (Fin n → ℕ) => g1 p.1 * g2 p.2) :=
        summable_prod_mul g1 g2 h1 ih.1
          (fun S => mul_nonneg (negBin1_nonneg L S) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (fun S => mul_nonneg (negBinWeight_nonneg L n S) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hcomp : (fun S_pre : Fin (n + 1) → ℕ =>
            negBinWeight L (n + 1) S_pre * ((∏ j : Fin (n + 1), (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)) ∘
            ⇑(natConsEquiv n) = fun p : ℕ × (Fin n → ℕ) => g1 p.1 * g2 p.2 := by
        ext ⟨S₀, Srest⟩
        simp only [Function.comp_apply, natConsEquiv, Equiv.coe_fn_mk, negBinWeight_cons, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, Nat.cast_mul, g1, g2]
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
      have hs : Summable (fun S_pre : Fin (n + 1) → ℕ =>
          negBinWeight L (n + 1) S_pre * ((∏ j : Fin (n + 1), (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)) := by
        rw [← (natConsEquiv n).summable_iff, hcomp]; exact hprod
      refine ⟨hs, ?_⟩
      rw [← (natConsEquiv n).tsum_eq]
      change ∑' p : ℕ × (Fin n → ℕ),
        ((fun S_pre : Fin (n + 1) → ℕ =>
          negBinWeight L (n + 1) S_pre * ((∏ j : Fin (n + 1), (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)) ∘
          ⇑(natConsEquiv n)) p = _
      rw [hcomp, ← h1.tsum_mul_tsum ih.1 hprod, ih.2, pow_succ']; rfl

private lemma tsum_negBinWeight_prod_blocks {L ℓ : ℕ} (hL : 1 ≤ L) :
    ∀ (R : ℕ) (g : Fin R → (Fin ℓ → ℕ) → ℝ) (C : ℝ),
      (∀ s S, 0 ≤ g s S) → (∀ s S, g s S ≤ C) →
      Summable (fun Svec : Fin (R * ℓ) → ℕ =>
        negBinWeight L (R * ℓ) Svec * ∏ s : Fin R, g s (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩)) ∧
      ∑' Svec : Fin (R * ℓ) → ℕ,
        negBinWeight L (R * ℓ) Svec * ∏ s : Fin R, g s (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩) =
        ∏ s : Fin R, ∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk * g s S_blk
  | 0, _, _, _, _ => by
      let e0 : (Fin (0 * ℓ) → ℕ) ≃ (Fin 0 → ℕ) :=
        Equiv.arrowCongr (finCongr (Nat.zero_mul ℓ)) (Equiv.refl ℕ)
      have : Fintype (Fin (0 * ℓ) → ℕ) := Fintype.ofEquiv (Fin 0 → ℕ) e0.symm
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype, Finset.prod_eq_one (fun s _ => Fin.elim0 s)]
      rw [Fintype.sum_equiv e0 _ (fun _ : Fin 0 → ℕ => (1 : ℝ)) fun Svec => by
        rw [Finset.prod_eq_one (fun s _ => Fin.elim0 s), mul_one]; unfold negBinWeight
        have : IsEmpty (Fin (0 * ℓ)) := by rw [Nat.zero_mul]; infer_instance
        exact Finset.prod_eq_one fun i _ => isEmptyElim i]
      simp
  | R + 1, g, C, hg0, hgC => by
      have ih := tsum_negBinWeight_prod_blocks hL R (fun s => g s.castSucc) C
        (fun s S => hg0 s.castSucc S) (fun s S => hgC s.castSucc S)
      have hlast : Summable (fun S_blk : Fin ℓ → ℕ => negBinWeight L ℓ S_blk * g (Fin.last R) S_blk) :=
        summable_negBinWeight_mul_bounded hL _ C (hg0 (Fin.last R)) (hgC (Fin.last R))
      let f1 : (Fin (R * ℓ) → ℕ) → ℝ := fun Svec =>
        negBinWeight L (R * ℓ) Svec * ∏ s : Fin R, g s.castSucc (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩)
      let f2 : (Fin ℓ → ℕ) → ℝ := fun S_blk => negBinWeight L ℓ S_blk * g (Fin.last R) S_blk
      have hprod : Summable (fun p : (Fin (R * ℓ) → ℕ) × (Fin ℓ → ℕ) => f1 p.1 * f2 p.2) :=
        summable_prod_mul f1 f2 ih.1 hlast
          (fun S => mul_nonneg (negBinWeight_nonneg _ _ S) (Finset.prod_nonneg fun s _ => hg0 _ _))
          (fun S => mul_nonneg (negBinWeight_nonneg _ _ S) (hg0 _ _))
      have heq_len : R * ℓ + ℓ = (R + 1) * ℓ := by ring
      let eSplit : (Fin (R * ℓ) → ℕ) × (Fin ℓ → ℕ) ≃ (Fin ((R + 1) * ℓ) → ℕ) :=
        (natAppendEquiv (R * ℓ) ℓ).trans (Equiv.arrowCongr (finCongr heq_len) (Equiv.refl ℕ))
      have hcomp : (fun Svec : Fin ((R + 1) * ℓ) → ℕ =>
            negBinWeight L ((R + 1) * ℓ) Svec *
              ∏ s : Fin (R + 1), g s (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩)) ∘ ⇑eSplit =
          fun p : (Fin (R * ℓ) → ℕ) × (Fin ℓ → ℕ) => f1 p.1 * f2 p.2 := by
        ext ⟨S₁, S₂⟩
        simp only [Function.comp_apply, eSplit, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
          natAppendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, f1, f2]
        have hnb : negBinWeight L ((R + 1) * ℓ) (((finCongr heq_len).arrowCongr (Equiv.refl ℕ)) (Fin.append S₁ S₂)) =
            negBinWeight L (R * ℓ) S₁ * negBinWeight L ℓ S₂ := by
          rw [← negBinWeight_append]
          unfold negBinWeight
          exact Fintype.prod_equiv (finCongr heq_len).symm _ _ fun _ => rfl
        have hblk_cast : ∀ s : Fin R,
            (fun i : Fin ℓ => Fin.append S₁ S₂ ((finCongr heq_len).symm ⟨s.castSucc.1 * ℓ + i.1, by nlinarith [s.castSucc.2, i.2]⟩)) =
            fun i : Fin ℓ => S₁ ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩ := fun s => by
          funext i
          have hlt : s.1 * ℓ + i.1 < R * ℓ := by nlinarith [s.2, i.2]
          have hidx : (finCongr heq_len).symm ⟨s.castSucc.1 * ℓ + i.1, by nlinarith [s.castSucc.2, i.2]⟩ =
              Fin.castAdd ℓ ⟨s.1 * ℓ + i.1, hlt⟩ := Fin.ext rfl
          rw [hidx, Fin.append_left]
        have hblk_last :
            (fun i : Fin ℓ => Fin.append S₁ S₂ ((finCongr heq_len).symm ⟨(Fin.last R).1 * ℓ + i.1, by nlinarith [(Fin.last R).2, i.2]⟩)) =
            S₂ := by
          funext i
          have hidx : (finCongr heq_len).symm ⟨(Fin.last R).1 * ℓ + i.1, by nlinarith [(Fin.last R).2, i.2]⟩ =
              Fin.natAdd (R * ℓ) i := Fin.ext rfl
          rw [hidx, Fin.append_right]
        rw [hnb, hblk_last]
        have hp_eq : (∏ s : Fin R, g s.castSucc (fun i => Fin.append S₁ S₂ ((finCongr heq_len).symm ⟨s.castSucc.1 * ℓ + i.1, by nlinarith [s.castSucc.2, i.2]⟩))) =
            ∏ s : Fin R, g s.castSucc (fun i => S₁ ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩) :=
          Finset.prod_congr rfl fun s _ => by rw [hblk_cast s]
        rw [hp_eq]; ring
      have hs : Summable (fun Svec : Fin ((R + 1) * ℓ) → ℕ =>
          negBinWeight L ((R + 1) * ℓ) Svec * ∏ s : Fin (R + 1), g s (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩)) := by
        rw [← eSplit.summable_iff, hcomp]; exact hprod
      refine ⟨hs, ?_⟩
      rw [← eSplit.tsum_eq]
      change ∑' p : (Fin (R * ℓ) → ℕ) × (Fin ℓ → ℕ),
        ((fun Svec : Fin ((R + 1) * ℓ) → ℕ =>
          negBinWeight L ((R + 1) * ℓ) Svec * ∏ s : Fin (R + 1), g s (fun i => Svec ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩)) ∘ ⇑eSplit) p = _
      rw [hcomp, ← ih.1.tsum_mul_tsum hlast hprod, ih.2, Fin.prod_univ_castSucc]

private lemma tsum_negBinWeight_lkNorm_trunc_le_projPhi {q p r L ℓ j : ℕ} [NeZero p]
    (hp_odd : Odd p) (hdiv : p ^ r ∣ q) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (hj : j ≤ ℓ * (r * L)) {k : ℝ} (hk : 1 < k) :
    ∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ j hL S_blk) ≤
      projPhi q p r L (j / (r * L)) hL k := by
  let w := r * L
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  let a := j / w
  have haw_le_j : a * w ≤ j := Nat.div_mul_le_self j w
  have ha_le_ℓ : a ≤ ℓ := Nat.le_of_mul_le_mul_right (le_trans haw_le_j hj) hw_pos
  have hab : a + (ℓ - a) = ℓ := Nat.add_sub_of_le ha_le_ℓ
  have hhs1 := summable_negBinWeight_mul_bounded hL
    (fun S_blk : Fin ℓ → ℕ => lkNorm k (projFiberDistMod q p L ℓ j hL S_blk)) 1
    (fun _ => lkNorm_nonneg k _) (fun _ => lkNorm_le_one hk.le _)
  have hhs2 := summable_negBinWeight_mul_bounded hL
    (fun S_blk : Fin ℓ → ℕ => lkNorm k (projFiberDistMod q p L ℓ (a * w) hL S_blk)) 1
    (fun _ => lkNorm_nonneg k _) (fun _ => lkNorm_le_one hk.le _)
  have hmono : ∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ j hL S_blk) ≤
      ∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ (a * w) hL S_blk) := by
    refine hhs1.tsum_le_tsum (fun S_blk => mul_le_mul_of_nonneg_left ?_ (negBinWeight_nonneg L ℓ S_blk)) hhs2
    rw [← projDist_projFiberDistMod (q := q) hp_odd hL haw_le_j S_blk]
    exact lkNorm_le_lkNorm_mapDist (projHom p haw_le_j) hk.le _
  refine le_trans hmono ?_
  let eSplit : (Fin a → ℕ) × (Fin (ℓ - a) → ℕ) ≃ (Fin ℓ → ℕ) :=
    (natAppendEquiv a (ℓ - a)).trans (Equiv.arrowCongr (finCongr hab) (Equiv.refl ℕ))
  rw [← eSplit.tsum_eq]
  let f1 : (Fin a → ℕ) → ℝ := fun S₁ => negBinWeight L a S₁ * lkNorm k (projFiberDistMod q p L a (a * w) hL S₁)
  let f2 : (Fin (ℓ - a) → ℕ) → ℝ := fun S₂ => negBinWeight L (ℓ - a) S₂
  have hs1 : Summable f1 := summable_projPhi_term q p r L a hL hk.le
  have hs2 : Summable f2 := summable_negBinWeight hL (ℓ - a)
  have hprod : Summable (fun qp : (Fin a → ℕ) × (Fin (ℓ - a) → ℕ) => f1 qp.1 * f2 qp.2) :=
    summable_prod_mul f1 f2 hs1 hs2
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ S) (lkNorm_nonneg k _))
      (fun S => negBinWeight_nonneg _ _ S)
  have hcomp : (fun S_blk : Fin ℓ → ℕ => negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ (a * w) hL S_blk)) ∘
      ⇑eSplit = fun qp : (Fin a → ℕ) × (Fin (ℓ - a) → ℕ) => f1 qp.1 * f2 qp.2 := by
    ext ⟨S₁, S₂⟩
    simp only [Function.comp_apply, eSplit, Equiv.trans_apply, natAppendEquiv, Equiv.coe_fn_mk, f1, f2]
    have hfun : (((finCongr hab).arrowCongr (Equiv.refl ℕ)) (Fin.append S₁ S₂)) =
        fun x => Fin.append S₁ S₂ ((finCongr hab).symm x) := rfl
    rw [hfun]
    have hnb : negBinWeight L ℓ (fun x => Fin.append S₁ S₂ ((finCongr hab).symm x)) =
        negBinWeight L a S₁ * negBinWeight L (ℓ - a) S₂ := by
      rw [← negBinWeight_append]; unfold negBinWeight
      exact Fintype.prod_equiv (finCongr hab).symm _ _ fun _ => rfl
    rw [hnb]
    by_cases hS₁ : ∀ i : Fin a, L ≤ S₁ i
    · by_cases hS₂ : ∀ i : Fin (ℓ - a), L ≤ S₂ i
      · have hS12 : ∀ i : Fin (a + (ℓ - a)), L ≤ Fin.append S₁ S₂ i := fun i =>
          Fin.addCases (fun t => by rw [Fin.append_left]; exact hS₁ t)
                       (fun t => by rw [Fin.append_right]; exact hS₂ t) i
        have hScast : ∀ i : Fin ℓ, L ≤ Fin.append S₁ S₂ ((finCongr hab).symm i) := fun i => hS12 _
        have hdist_eq : projFiberDistMod q p L ℓ (a * w) hL (fun x => Fin.append S₁ S₂ ((finCongr hab).symm x)) =
            projFiberDistMod q p L (a + (ℓ - a)) (a * w) hL (Fin.append S₁ S₂) := by
          unfold projFiberDistMod; rw [dite_eq_left hScast, dite_eq_left hS12]; dsimp only
          have : Nonempty (FixedSumTuple L ℓ (fun x => Fin.append S₁ S₂ ((finCongr hab).symm x))) :=
            fixedSumTuple_nonempty hL _ hScast
          have : Nonempty (FixedSumTuple L (a + (ℓ - a)) (Fin.append S₁ S₂)) := fixedSumTuple_nonempty hL _ hS12
          let eT : FixedSumTuple L (a + (ℓ - a)) (Fin.append S₁ S₂) ≃
              FixedSumTuple L ℓ (fun x => Fin.append S₁ S₂ ((finCongr hab).symm x)) :=
            { toFun := fun U idx => U ((finCongr hab).symm idx)
              invFun := fun U idx => ⟨(U (finCongr hab idx)).1, mem_fixedSumBlock.mpr (by
                have h := mem_fixedSumBlock.mp (U (finCongr hab idx)).2
                simpa using h)⟩
              left_inv := fun U => by
                funext i; apply Subtype.ext; dsimp only; rw [Equiv.symm_apply_apply]
              right_inv := fun U => by
                funext idx; apply Subtype.ext; dsimp only; rw [Equiv.apply_symm_apply] }
          have hunif : mapDist eT unifDist = unifDist := by
            ext U; rw [mapDist_equiv_apply]
            change (Fintype.card _ : ℝ)⁻¹ = (Fintype.card _ : ℝ)⁻¹
            rw [Fintype.card_congr eT]
          rw [← hunif, ← mapDist_comp]
          refine congrArg (fun f => mapDist f unifDist) (funext fun U => ?_)
          simp only [Function.comp_apply]
          have hconcat : concatBlocks hL (fun idx => (eT U idx).1) =
              (concatBlocks hL fun i => (U i).1) ∘ Fin.cast (congrArg (· * L) hab.symm) := by
            funext idx
            change (U ((finCongr hab).symm ⟨idx.1 / L, _⟩)).1 ⟨idx.1 % L, _⟩ =
              (U ⟨(Fin.cast (congrArg (· * L) hab.symm) idx).1 / L, _⟩).1 ⟨(Fin.cast (congrArg (· * L) hab.symm) idx).1 % L, _⟩
            have h1 : (finCongr hab).symm ⟨idx.1 / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.2 (mul_comm _ _))⟩ =
                ⟨(Fin.cast (congrArg (· * L) hab.symm) idx).1 / L,
                  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (Fin.cast (congrArg (· * L) hab.symm) idx).2 (mul_comm _ _))⟩ := by
              ext; rfl
            rw [h1]; rfl
          rw [hconcat, wordResidue_cast q (p ^ (a * w)) (congrArg (· * L) hab)]
        rw [hdist_eq, projFiberDistMod_append_proj hp_odd hdiv hL le_rfl S₁ S₂ hS₁ hS₂]; ring
      · push Not at hS₂; obtain ⟨j₀, hj₀⟩ := hS₂
        have h0 : negBinWeight L (ℓ - a) S₂ = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        simp [h0]
    · push Not at hS₁; obtain ⟨j₀, hj₀⟩ := hS₁
      have h0 : negBinWeight L a S₁ = 0 := by
        unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      simp [h0]
  change ∑' qp : (Fin a → ℕ) × (Fin (ℓ - a) → ℕ),
    ((fun S_blk : Fin ℓ → ℕ => negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ (a * w) hL S_blk)) ∘ ⇑eSplit) qp ≤ _
  rw [hcomp, ← hs1.tsum_mul_tsum hs2 hprod, tsum_negBinWeight hL (ℓ - a), mul_one]
  exact le_rfl

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

set_option maxHeartbeats 1200000 in
/-- One-step 4-piece decomposition of `projPhi q p r L (n + R * ℓ) hL k` combining:
(0) `E_n^c` Markov tail, (1) small fibers via `M_Lk^n`, (2) Case A `p^(-δ M / k)` contraction, and
(3) Case B `x`-independent block union bound via `lemma_caseB_deterministic_bound`. -/
private lemma projPhi_step_decomposition {q u p r L n R ℓ m C_typ : ℕ} [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p)
    (hr : 1 ≤ r) (hL : 1 ≤ L) (hn : 1 ≤ n) (hR : 1 ≤ R) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hC : 3 ≤ C_typ)
    {k δ α₀ α₁ : ℝ} (hk : 1 < k) (hδ0 : 0 < δ) (hδ_le_k : δ ≤ k) (_hα₀ : 0 < α₀) (_hα₁ : 0 < α₁)
    (hk_esc : Real.logb ((p ^ r : ℕ) : ℝ) ((2 ^ (C_typ - 1) * u : ℕ) : ℝ) * (n : ℝ) ≤ ((R * ℓ : ℕ) : ℝ))
    (hB_large_M :
      let d := ℓ * (r * L)
      let M := R * d
      let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
      let e_k : ℝ := max 1 (1 / (k - 1))
      let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
      (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (p : ℝ) ^ (α₀ * (M : ℝ)))
    (hH_force :
      let d := ℓ * (r * L)
      let M := R * d
      let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
      let e_k : ℝ := max 1 (1 / (k - 1))
      let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
      let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
      let B_d := Nat.log 2 (p ^ d) + 1
      let L_d := (d + 1) * B_d
      ((2 * L_d : ℕ) : ℝ) ^ R * (p : ℝ) ^ (α₁ * (M : ℝ)) ≤ ((δ_last / 12) ^ m) * (p : ℝ) ^ (α₀ * (M : ℝ))) :
    let w := r * L
    let d := ℓ * w
    let M := R * d
    let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
    let e_k : ℝ := max 1 (1 / (k - 1))
    let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
    let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
    let B_d := Nat.log 2 (p ^ d) + 1
    let L'_d := B_d * B_d
    let C_B : ℝ :=
      (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
      ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
      ((4 * L'_d : ℕ) : ℝ) ^ R *
      (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
        ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k))
    let J_good : Finset (Fin R → Fin (d + 1)) :=
      Finset.univ.filter (fun j => α₁ * (M : ℝ) ≤ ((∑ s : Fin R, (d - (j s).1) : ℕ) : ℝ))
    projPhi q p r L (n + R * ℓ) hL k ≤
      (∑' S_pre : Fin n → ℕ, if C_typ * (n * L) < ∑ j : Fin n, S_pre j then negBinWeight L n S_pre else 0) *
        projPhi q p r L (R * ℓ) hL k +
      (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (M_Lk L k) ^ n * projPhi q p r L (R * ℓ) hL k +
      (p : ℝ) ^ (-δ * (M : ℝ) / k) * projPhi q p r L n hL k * projPhi q p r L (R * ℓ) hL k +
      C_B * projPhi q p r L n hL k *
        ∑ j ∈ J_good, ∏ s : Fin R,
          (projPhi q p r L ((j s).1 / w) hL k *
            (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
  classical
  dsimp only
  have hdiv : p ^ r ∣ q := ⟨u, by rw [hq, mul_comm]⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  let w := r * L
  let d := ℓ * w
  let k_esc := R * ℓ
  let M := R * d
  have hd1 : 1 ≤ d := Nat.mul_pos hℓ (Nat.mul_pos hr hL)
  have hM_eq : k_esc * w = M := by dsimp only [k_esc, M, d]; ring
  have htot_eq : (n + k_esc) * w = n * w + M := by rw [add_mul, hM_eq]
  let L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
  let e_k : ℝ := max 1 (1 / (k - 1))
  let K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
  let δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
  let B_d := Nat.log 2 (p ^ d) + 1
  let L_d := (d + 1) * B_d
  let L'_d := B_d * B_d
  let C_B : ℝ :=
    (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
    ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
    ((4 * L'_d : ℕ) : ℝ) ^ R *
    (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
      ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k))
  have hCB_nn : 0 ≤ C_B := by dsimp only [C_B, δ_last, K]; positivity
  let J_good : Finset (Fin R → Fin (d + 1)) :=
    Finset.univ.filter (fun j => α₁ * (M : ℝ) ≤ ((∑ s : Fin R, (d - (j s).1) : ℕ) : ℝ))
  -- Define the 4 product-form bounding functions on `(S_pre, S_suf)`
  let g_tail : (Fin n → ℕ) → ℝ := fun S_pre =>
    if C_typ * (n * L) < ∑ j : Fin n, S_pre j then negBinWeight L n S_pre else 0
  let g_small : (Fin n → ℕ) → ℝ := fun S_pre =>
    negBinWeight L n S_pre * ((∏ j : Fin n, (S_pre j - 1).choose (L - 1) : ℕ) : ℝ) ^ (-(k - 1) / k)
  let g_pre_phi : (Fin n → ℕ) → ℝ := fun S_pre =>
    negBinWeight L n S_pre * lkNorm k (projFiberDistMod q p L n (n * w) hL S_pre)
  let g_suf_phi : (Fin k_esc → ℕ) → ℝ := fun S_suf =>
    negBinWeight L k_esc S_suf * lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf)
  let blkIdx : Fin R → Fin ℓ → Fin (R * ℓ) := fun s i => ⟨s.1 * ℓ + i.1, by nlinarith [s.2, i.2]⟩
  let g_suf_B : (Fin (R * ℓ) → ℕ) → ℝ := fun S_suf =>
    negBinWeight L (R * ℓ) S_suf *
      ∑ j ∈ J_good, ∏ s : Fin R,
        (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
          (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))
  -- Pointwise 4-piece inequality for every `(S_pre, S_suf)`
  have hpt : ∀ (S_pre : Fin n → ℕ) (S_suf : Fin k_esc → ℕ),
      negBinWeight L (n + k_esc) (Fin.append S_pre S_suf) *
        lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
      g_tail S_pre * g_suf_phi S_suf +
      (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (g_small S_pre * g_suf_phi S_suf) +
      (p : ℝ) ^ (-δ * (M : ℝ) / k) * (g_pre_phi S_pre * g_suf_phi S_suf) +
      C_B * (g_pre_phi S_pre * g_suf_B S_suf) := by
    intro S_pre S_suf
    have hg0_nn : 0 ≤ g_tail S_pre * g_suf_phi S_suf :=
      mul_nonneg (by dsimp only [g_tail]; split_ifs; exact negBinWeight_nonneg _ _ _; exact le_rfl)
        (mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
    have hg1_nn : 0 ≤ (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (g_small S_pre * g_suf_phi S_suf) :=
      mul_nonneg (Real.rpow_nonneg hp_pos.le _)
        (mul_nonneg (mul_nonneg (negBinWeight_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _)))
    have hg2_nn : 0 ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * (g_pre_phi S_pre * g_suf_phi S_suf) :=
      mul_nonneg (Real.rpow_nonneg hp_pos.le _)
        (mul_nonneg (mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
          (mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _)))
    have hg3_nn : 0 ≤ C_B * (g_pre_phi S_pre * g_suf_B S_suf) :=
      mul_nonneg hCB_nn (mul_nonneg (mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
        (mul_nonneg (negBinWeight_nonneg _ _ _) (Finset.sum_nonneg fun j _ =>
          Finset.prod_nonneg fun s _ => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))))
    rw [negBinWeight_append]
    by_cases hS_pre : ∀ j : Fin n, L ≤ S_pre j
    · by_cases hS_suf : ∀ j : Fin k_esc, L ≤ S_suf j
      · by_cases htail : C_typ * (n * L) < ∑ j : Fin n, S_pre j
        · -- Piece 0 (`S_pre ∉ E_n`): submultiplicativity + `lkNorm ≤ 1`
          have hsub := projFiberDistMod_lkSum_submultiplicative hq hp hp_odd hcop hL hk S_pre S_suf hS_pre hS_suf
          have hnorm : lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
              lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
            have h1 : lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
                lkNorm k (projFiberDistMod q p L n (n * w) hL S_pre) *
                lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
              unfold lkNorm; rw [← Real.mul_rpow (lkSum_nonneg k _) (lkSum_nonneg k _)]
              exact Real.rpow_le_rpow (lkSum_nonneg k _) hsub (by positivity)
            exact le_trans h1 (mul_le_of_le_one_left (lkNorm_nonneg k _) (lkNorm_le_one hk.le _))
          have h0 : negBinWeight L n S_pre * negBinWeight L k_esc S_suf *
              lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
              g_tail S_pre * g_suf_phi S_suf := by
            dsimp only [g_tail, g_suf_phi]; rw [ite_eq_left htail]
            have hm := mul_le_mul_of_nonneg_left hnorm
              (mul_nonneg (negBinWeight_nonneg L n S_pre) (negBinWeight_nonneg L k_esc S_suf))
            exact hm.trans_eq (by ring)
          linarith
        · -- `S_pre ∈ E_n`: split `lkSum` over `x : ZMod (p ^ (n * w))` via `projFiberDistMod_unit_split`
          push Not at htail
          have hsplit := projFiberDistMod_unit_split hq hp_odd hL (by omega : n * w ≤ (n + k_esc) * w)
            S_pre S_suf hS_pre hS_suf (1 : (ZMod (p ^ ((n + k_esc) * w)))ˣ)
          have hmap1_all : ∀ μ : ProbDist (ZMod (p ^ ((n + k_esc) * w))),
              mapDist (fun x => ((1 : (ZMod (p ^ ((n + k_esc) * w)))ˣ) : ZMod (p ^ ((n + k_esc) * w))) * x) μ = μ := fun μ => by
            have : (fun x : ZMod (p ^ ((n + k_esc) * w)) => ((1 : (ZMod (p ^ ((n + k_esc) * w)))ˣ) : ZMod (p ^ ((n + k_esc) * w))) * x) = id := by
              ext x; simp
            rw [this, mapDist_id]
          rw [hmap1_all, hmap1_all] at hsplit
          let M_rem := (n + k_esc) * w - n * w
          have hMrem_eq : M_rem = M := by dsimp only [M_rem]; omega
          let T_pre := ∑ j : Fin n, S_pre j
          obtain ⟨u_rot_M, hu_rot_M⟩ := isUnit_u_pow_mul_invTwo_pow (M := M) (a := n * L) (b := T_pre) hp_odd hcop
          let σ_raw : ProbDist (ZMod (p ^ M)) := projFiberDistMod q p L k_esc M hL S_suf
          let σ_tilde : ProbDist (ZMod (p ^ M)) := mapDist (fun y : ZMod (p ^ M) => (u_rot_M : ZMod (p ^ M)) * y) σ_raw
          have hσ_norm_eq : lkNorm k σ_tilde = lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
            have : Nonempty (FixedSumTuple L k_esc S_suf) := fixedSumTuple_nonempty hL S_suf hS_suf
            have h1 : lkNorm k σ_tilde = lkNorm k σ_raw := lkNorm_mapDist_equiv (Units.mulLeft u_rot_M) k σ_raw
            rw [h1]
            let eM : ZMod (p ^ M) ≃+* ZMod (p ^ (k_esc * w)) := zmodRingEquivOfEq (congrArg (p ^ ·) hM_eq.symm)
            rw [← lkNorm_mapDist_equiv eM.toEquiv]
            congr 1; dsimp only [σ_raw]; unfold projFiberDistMod; rw [dite_eq_left hS_suf, dite_eq_left hS_suf]; dsimp only
            rw [← mapDist_comp]; refine congrArg (fun f => mapDist f unifDist) (funext fun U => ?_)
            exact zmodRingEquivOfEq_wordResidue (congrArg (p ^ ·) hM_eq.symm) _
          have hσ_sum_eq : lkSum k σ_tilde = lkSum k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
            have : Nonempty (FixedSumTuple L k_esc S_suf) := fixedSumTuple_nonempty hL S_suf hS_suf
            have h1 : lkSum k σ_tilde = lkSum k σ_raw := lkSum_mapDist_equiv (Units.mulLeft u_rot_M) k σ_raw
            rw [h1]
            let eM : ZMod (p ^ M) ≃+* ZMod (p ^ (k_esc * w)) := zmodRingEquivOfEq (congrArg (p ^ ·) hM_eq.symm)
            rw [← lkSum_mapDist_equiv eM.toEquiv]
            congr 1; dsimp only [σ_raw]; unfold projFiberDistMod; rw [dite_eq_left hS_suf, dite_eq_left hS_suf]; dsimp only
            rw [← mapDist_comp]; refine congrArg (fun f => mapDist f unifDist) (funext fun U => ?_)
            exact zmodRingEquivOfEq_wordResidue (congrArg (p ^ ·) hM_eq.symm) _
          let ν := projFiberDistMod q p L n ((n + k_esc) * w) hL S_pre
          let ν_0 := projFiberDistMod q p L n (n * w) hL S_pre
          have hadd_le : n * w + M ≤ (n + k_esc) * w := Nat.le_of_eq htot_eq.symm
          have hdecomp : lkSum k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) =
              ∑ x : ZMod (p ^ (n * w)), (ν_0 x) ^ k *
                (if 0 < ν_0 x then lkSum k (convDist σ_tilde (blockCondDist hadd_le ν x)) else 0) := by
            have h1 := lkSum_projDist_eq_sum_blockCondDist hadd_le hk
              (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf))
            have htop : lkSum k (projDist p hadd_le (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf))) =
                lkSum k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) := by
              let eT : ZMod (p ^ ((n + k_esc) * w)) ≃+* ZMod (p ^ (n * w + M)) := zmodRingEquivOfEq (congrArg (p ^ ·) htot_eq)
              have hbij : projDist p hadd_le (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) =
                  mapDist eT (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) := by
                unfold projDist; refine congrArg (fun f => mapDist f _) (funext fun y => ?_)
                conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
                conv_rhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
              rw [hbij]; exact lkSum_mapDist_equiv eT.toEquiv k _
            have hbot : projDist p (le_trans (Nat.le_add_right (n * w) M) hadd_le)
                (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) = ν_0 := by
              rw [projDist_projFiberDistMod hp_odd hL, projFiberDistMod_append_proj hp_odd hdiv hL le_rfl S_pre S_suf hS_pre hS_suf]
            rw [htop, hbot] at h1; rw [h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : 0 < ν_0 x
            · rw [ite_eq_left hx]; congr 1
              rw [hsplit]
              have hx_ν : 0 < projDist p (le_trans (Nat.le_add_right (n * w) M) hadd_le) ν x := by
                rwa [projDist_projFiberDistMod hp_odd hL]
              rw [blockCondDist_addShift_eq_convDist hp.pos hadd_le _ _ hx_ν]
              congr 1
              -- Identify the projected rotated suffix with `σ_tilde`
              unfold projDist; rw [← mapDist_comp]
              have hcomm : (projHom p (by omega : M ≤ M_rem) ∘ fun y : ZMod (p ^ M_rem) =>
                  projHom p (Nat.sub_le ((n + k_esc) * w) (n * w)) ((1 : (ZMod (p ^ ((n + k_esc) * w)))ˣ) : ZMod (p ^ ((n + k_esc) * w))) *
                    ((u : ZMod (p ^ M_rem)) ^ (n * L) * (invTwo (p ^ M_rem)) ^ T_pre) * y) =
                  (fun y : ZMod (p ^ M) => (u_rot_M : ZMod (p ^ M)) * y) ∘ projHom p (by omega : M ≤ M_rem) := by
                ext y
                simp only [Function.comp_apply, map_mul, Units.val_one, map_one, one_mul, map_pow, map_natCast]
                have hinv_c : projHom p (by omega : M ≤ M_rem) (invTwo (p ^ M_rem)) = invTwo (p ^ M) := by
                  unfold projHom; exact castHom_invTwo (Nat.pow_dvd_pow p (by omega)) hp_odd.pow hp_odd.pow
                rw [hinv_c, ← hu_rot_M]
              rw [hcomm, mapDist_comp]
              dsimp only [σ_tilde, σ_raw]
              congr 1
              change mapDist (fun y : ZMod (p ^ M) => (u_rot_M : ZMod (p ^ M)) * y)
                  (projDist p (by omega : M ≤ M_rem) (projFiberDistMod q p L k_esc M_rem hL S_suf)) =
                mapDist (fun y : ZMod (p ^ M) => (u_rot_M : ZMod (p ^ M)) * y)
                  (projFiberDistMod q p L k_esc M hL S_suf)
              congr 1
              exact projDist_projFiberDistMod hp_odd hL _ S_suf
            · have hx0 : ν_0 x = 0 := le_antisymm (not_lt.mp hx) (ν_0.nonneg x)
              rw [ite_eq_right hx, hx0, Real.zero_rpow hk0.ne', zero_mul, zero_mul]
          -- Define the 3 disjoint fiber buckets for `x` with `ν_0 x > 0`
          let N_pre : ℕ := ∏ j : Fin n, (S_pre j - 1).choose (L - 1)
          have hN_pre_pos : 0 < N_pre := Finset.prod_pos fun j _ => Nat.choose_pos (by have := hS_pre j; omega)
          have hfib_unif : ∀ (x : ZMod (p ^ (n * w))) (hx : 0 < ν_0 x),
              ∃ B_x : Finset (ZMod (p ^ M)),
                B_x.Nonempty ∧
                ν_0 x = (B_x.card : ℝ) / (N_pre : ℝ) ∧
                ∀ y : ZMod (p ^ M), blockCondDist hadd_le ν x y = if y ∈ B_x then (B_x.card : ℝ)⁻¹ else 0 := by
            intro x hx
            obtain ⟨B_x, hBx_ne, hBx_ν, hBx_τ⟩ := proj_ESC_fiber_uniform hq hq_odd hp hp_odd hr hL hn hC hk_esc S_pre hS_pre htail x hx
            let eM : ZMod (p ^ (k_esc * w)) ≃+* ZMod (p ^ M) := zmodRingEquivOfEq (congrArg (p ^ ·) hM_eq)
            refine ⟨B_x.image eM, hBx_ne.image _, ?_, fun y => ?_⟩
            · rw [Finset.card_image_of_injective _ eM.injective]; exact hBx_ν
            · have hcard_img : (B_x.image eM).card = B_x.card := Finset.card_image_of_injective _ eM.injective
              rw [hcard_img]
              have hmem : y ∈ B_x.image eM ↔ eM.symm y ∈ B_x := by
                constructor
                · rintro h; rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩; simpa using ha
                · intro h; exact Finset.mem_image.mpr ⟨eM.symm y, h, by simp⟩
              have hblock_cast : blockCondDist hadd_le ν x y =
                  blockCondDist (by rw [add_mul] : n * w + k_esc * w ≤ (n + k_esc) * w) ν x (eM.symm y) := by
                have hgen : ∀ {M₁ M₂ : ℕ} (heq : M₁ = M₂) (h1 : n * w + M₁ ≤ (n + k_esc) * w)
                    (h2 : n * w + M₂ ≤ (n + k_esc) * w) (z : ZMod (p ^ M₂)),
                    blockCondDist h2 ν x z =
                      blockCondDist h1 ν x ((zmodRingEquivOfEq (congrArg (p ^ ·) heq)).symm z) := by
                  rintro M₁ _ rfl h1 h2 z; simp [zmodRingEquivOfEq]
                exact hgen hM_eq _ hadd_le y
              rw [hblock_cast, hBx_τ (eM.symm y)]
              by_cases hy : y ∈ B_x.image eM
              · rw [ite_eq_left hy, ite_eq_left (hmem.mp hy)]
              · rw [ite_eq_right hy, ite_eq_right (mt hmem.mpr hy)]
          let isSmall : ZMod (p ^ (n * w)) → Prop := fun x =>
            0 < ν_0 x ∧ ν_0 x * (N_pre : ℝ) ≤ (p : ℝ) ^ (α₀ * (M : ℝ))
          let isCaseA : ZMod (p ^ (n * w)) → Prop := fun x =>
            0 < ν_0 x ∧ (p : ℝ) ^ (α₀ * (M : ℝ)) < ν_0 x * (N_pre : ℝ) ∧
              lkNorm k (convDist σ_tilde (blockCondDist hadd_le ν x)) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ_tilde
          let isCaseB : ZMod (p ^ (n * w)) → Prop := fun x =>
            0 < ν_0 x ∧ (p : ℝ) ^ (α₀ * (M : ℝ)) < ν_0 x * (N_pre : ℝ) ∧
              (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ_tilde < lkNorm k (convDist σ_tilde (blockCondDist hadd_le ν x))
          let S_small : ℝ := ∑ x : ZMod (p ^ (n * w)),
            if isSmall x then (ν_0 x) ^ k * lkSum k (convDist σ_tilde (blockCondDist hadd_le ν x)) else 0
          let S_A : ℝ := ∑ x : ZMod (p ^ (n * w)),
            if isCaseA x then (ν_0 x) ^ k * lkSum k (convDist σ_tilde (blockCondDist hadd_le ν x)) else 0
          let S_B : ℝ := ∑ x : ZMod (p ^ (n * w)),
            if isCaseB x then (ν_0 x) ^ k * lkSum k (convDist σ_tilde (blockCondDist hadd_le ν x)) else 0
          have hS_small_nn : 0 ≤ S_small := Finset.sum_nonneg fun x _ => by
            split_ifs; exact mul_nonneg (Real.rpow_nonneg (ν_0.nonneg x) k) (lkSum_nonneg k _); exact le_rfl
          have hS_A_nn : 0 ≤ S_A := Finset.sum_nonneg fun x _ => by
            split_ifs; exact mul_nonneg (Real.rpow_nonneg (ν_0.nonneg x) k) (lkSum_nonneg k _); exact le_rfl
          have hS_B_nn : 0 ≤ S_B := Finset.sum_nonneg fun x _ => by
            split_ifs; exact mul_nonneg (Real.rpow_nonneg (ν_0.nonneg x) k) (lkSum_nonneg k _); exact le_rfl
          have hsum_le_3 : lkSum k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
              S_small + S_A + S_B := by
            rw [hdecomp]
            dsimp only [S_small, S_A, S_B]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : 0 < ν_0 x
            · rw [ite_eq_left hx]
              by_cases hs : ν_0 x * (N_pre : ℝ) ≤ (p : ℝ) ^ (α₀ * (M : ℝ))
              · have h1 : isSmall x := ⟨hx, hs⟩
                have h2 : ¬ isCaseA x := fun h => not_lt_of_ge hs h.2.1
                have h3 : ¬ isCaseB x := fun h => not_lt_of_ge hs h.2.1
                rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
              · push Not at hs
                by_cases hA : lkNorm k (convDist σ_tilde (blockCondDist hadd_le ν x)) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k σ_tilde
                · have h1 : ¬ isSmall x := fun h => not_lt_of_ge h.2 hs
                  have h2 : isCaseA x := ⟨hx, hs, hA⟩
                  have h3 : ¬ isCaseB x := fun h => not_lt_of_ge hA h.2.2
                  rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero]
                · push Not at hA
                  have h1 : ¬ isSmall x := fun h => not_lt_of_ge h.2 hs
                  have h2 : ¬ isCaseA x := fun h => not_lt_of_ge h.2.2 hA
                  have h3 : isCaseB x := ⟨hx, hs, hA⟩
                  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add]
            · have h1 : ¬ isSmall x := fun h => hx h.1
              have h2 : ¬ isCaseA x := fun h => hx h.1
              have h3 : ¬ isCaseB x := fun h => hx h.1
              rw [ite_eq_right hx, mul_zero, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero]
          have hnorm_split : lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
              S_small ^ (1 / k) + S_A ^ (1 / k) + S_B ^ (1 / k) := by
            have hθ0 : 0 < (1 / k : ℝ) := by positivity
            have hθ1 : (1 / k : ℝ) ≤ 1 := by rw [div_le_one hk0]; exact hk.le
            calc lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf))
                ≤ (S_small + S_A + S_B) ^ (1 / k) := Real.rpow_le_rpow (lkSum_nonneg k _) hsum_le_3 hθ0.le
              _ ≤ (S_small + S_A) ^ (1 / k) + S_B ^ (1 / k) :=
                  rpow_add_le_add_rpow (add_nonneg hS_small_nn hS_A_nn) hS_B_nn hθ0 hθ1
              _ ≤ S_small ^ (1 / k) + S_A ^ (1 / k) + S_B ^ (1 / k) := by
                  linarith [rpow_add_le_add_rpow hS_small_nn hS_A_nn hθ0 hθ1]
          -- Bound Piece 1: `S_small ^ (1 / k)`
          have hP1 : S_small ^ (1 / k) ≤ (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) *
              (N_pre : ℝ) ^ (-(k - 1) / k) * lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
            have hS1 : S_small ≤ ((p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ)) ^ (k - 1) * lkSum k σ_tilde := by
              have hN_posR : (0 : ℝ) < (N_pre : ℝ) := Nat.cast_pos.mpr hN_pre_pos
              calc S_small ≤ ∑ x : ZMod (p ^ (n * w)),
                      ν_0 x * ((p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ)) ^ (k - 1) * lkSum k σ_tilde := by
                    refine Finset.sum_le_sum fun x _ => ?_
                    by_cases hs : isSmall x
                    · rw [ite_eq_left hs]
                      have hν_le : ν_0 x ≤ (p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ) := (le_div_iff₀ hN_posR).mpr hs.2
                      have hpow : (ν_0 x) ^ k ≤ ν_0 x * ((p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ)) ^ (k - 1) := by
                        have hsp : (ν_0 x) ^ k = ν_0 x * (ν_0 x) ^ (k - 1) := by
                          conv_rhs => arg 1; rw [← Real.rpow_one (ν_0 x)]
                          rw [← Real.rpow_add hs.1]; congr 1; ring
                        rw [hsp]
                        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hν_le hk1.le) hs.1.le
                      exact mul_le_mul hpow (lkSum_convDist_le_left hk _ _) (lkSum_nonneg k _)
                        (mul_nonneg hs.1.le (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hp_pos.le _) hN_posR.le) _))
                    · rw [ite_eq_right hs]
                      exact mul_nonneg (mul_nonneg (ν_0.nonneg x) (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hp_pos.le _) hN_posR.le) _))
                        (lkSum_nonneg k _)
                _ = ((∑ x : ZMod (p ^ (n * w)), ν_0 x) * ((p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ)) ^ (k - 1)) * lkSum k σ_tilde := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]
                _ = ((p : ℝ) ^ (α₀ * (M : ℝ)) / (N_pre : ℝ)) ^ (k - 1) * lkSum k σ_tilde := by rw [ν_0.sum_eq_one, one_mul]
            have hr := Real.rpow_le_rpow hS_small_nn hS1 (by positivity : (0 : ℝ) ≤ 1 / k)
            have hN_posR : (0 : ℝ) < (N_pre : ℝ) := Nat.cast_pos.mpr hN_pre_pos
            rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hp_pos.le _) hN_posR.le) _) (lkSum_nonneg k _),
                ← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hp_pos.le _) hN_posR.le),
                Real.div_rpow (Real.rpow_nonneg hp_pos.le _) hN_posR.le,
                ← Real.rpow_mul hp_pos.le] at hr
            change S_small ^ (1 / k) ≤ _ * lkNorm k σ_tilde at hr
            rw [hσ_norm_eq] at hr
            refine le_trans hr (le_of_eq ?_)
            rw [div_eq_mul_inv, ← Real.rpow_neg hN_posR.le]
            congr 1; congr 1
            · congr 1; ring
            · congr 1; ring
          -- Bound Piece 2: `S_A ^ (1 / k)`
          have hP2 : S_A ^ (1 / k) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k ν_0 *
              lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) := by
            have hS2 : S_A ≤ (p : ℝ) ^ (-δ * (M : ℝ)) * lkSum k ν_0 * lkSum k σ_tilde := by
              calc S_A ≤ ∑ x : ZMod (p ^ (n * w)), (ν_0 x) ^ k * ((p : ℝ) ^ (-δ * (M : ℝ)) * lkSum k σ_tilde) := by
                    refine Finset.sum_le_sum fun x _ => ?_
                    by_cases hA : isCaseA x
                    · rw [ite_eq_left hA]
                      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (ν_0.nonneg x) k)
                      have hr := Real.rpow_le_rpow (lkNorm_nonneg k _) hA.2.2 hk0.le
                      unfold lkNorm at hr
                      rw [← Real.rpow_mul (lkSum_nonneg k _), one_div_mul_cancel hk0.ne', Real.rpow_one,
                          Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg (lkSum_nonneg k _) _),
                          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul (lkSum_nonneg k _),
                          one_div_mul_cancel hk0.ne', Real.rpow_one,
                          show -δ * (M : ℝ) / k * k = -δ * (M : ℝ) by field_simp [hk0.ne']] at hr
                      exact hr
                    · rw [ite_eq_right hA]
                      exact mul_nonneg (Real.rpow_nonneg (ν_0.nonneg x) k) (mul_nonneg (Real.rpow_nonneg hp_pos.le _) (lkSum_nonneg k _))
                _ = (p : ℝ) ^ (-δ * (M : ℝ)) * lkSum k ν_0 * lkSum k σ_tilde := by rw [← Finset.sum_mul]; unfold lkSum; ring
            have hr := Real.rpow_le_rpow hS_A_nn hS2 (by positivity : (0 : ℝ) ≤ 1 / k)
            rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hp_pos.le _) (lkSum_nonneg k _)) (lkSum_nonneg k _),
                Real.mul_rpow (Real.rpow_nonneg hp_pos.le _) (lkSum_nonneg k _),
                ← Real.rpow_mul hp_pos.le, show -δ * (M : ℝ) * (1 / k) = -δ * (M : ℝ) / k by ring] at hr
            change S_A ^ (1 / k) ≤ (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k ν_0 * lkNorm k σ_tilde at hr
            rwa [hσ_norm_eq] at hr
          -- Bound Piece 3: `S_B ^ (1 / k)` via `lemma_caseB_deterministic_bound`!
          have hP3 : S_B ^ (1 / k) ≤ C_B * lkNorm k ν_0 *
              ∑ j ∈ J_good, ∏ s : Fin R,
                (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
                  (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
            by_cases hexB : ∃ x₀ : ZMod (p ^ (n * w)), isCaseB x₀
            · obtain ⟨x₀, hx₀⟩ := hexB
              have hSB_triv : S_B ^ (1 / k) ≤ lkNorm k ν_0 * lkNorm k σ_tilde := by
                have h1 : S_B ≤ lkSum k ν_0 * lkSum k σ_tilde := by
                  calc S_B ≤ ∑ x : ZMod (p ^ (n * w)), (ν_0 x) ^ k * lkSum k σ_tilde := by
                        refine Finset.sum_le_sum fun x _ => ?_
                        by_cases hB : isCaseB x
                        · rw [ite_eq_left hB]
                          exact mul_le_mul_of_nonneg_left (lkSum_convDist_le_left hk _ _) (Real.rpow_nonneg (ν_0.nonneg x) k)
                        · rw [ite_eq_right hB]
                          exact mul_nonneg (Real.rpow_nonneg (ν_0.nonneg x) k) (lkSum_nonneg k _)
                    _ = lkSum k ν_0 * lkSum k σ_tilde := by rw [← Finset.sum_mul]; rfl
                have hr := Real.rpow_le_rpow hS_B_nn h1 (by positivity : (0 : ℝ) ≤ 1 / k)
                rw [Real.mul_rpow (lkSum_nonneg k _) (lkSum_nonneg k _)] at hr; exact hr
              -- Apply `lemma_caseB_deterministic_bound` at `x₀`!
              obtain ⟨B₀, hB₀_ne, hB₀_ν, hB₀_τ⟩ := hfib_unif x₀ hx₀.1
              have hB₀_card_gt : (p : ℝ) ^ (α₀ * (M : ℝ)) < (B₀.card : ℝ) := by
                have hN_ne : (N_pre : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pre_pos.ne'
                have hEq : ν_0 x₀ * (N_pre : ℝ) = (B₀.card : ℝ) := by rw [hB₀_ν, div_mul_cancel₀ _ hN_ne]
                linarith [hx₀.2.1]
              have hB₀_large : (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (B₀.card : ℝ) :=
                le_trans hB_large_M hB₀_card_gt.le
              let Z_bound : Fin R → ℕ → ℝ := fun s j_val =>
                lkSum k (projFiberDistMod q p L ℓ j_val hL (fun i => S_suf (blkIdx s i)))
              have hZ_pos : ∀ (s : Fin R) (j_val : ℕ), j_val ≤ d → 0 < Z_bound s j_val := fun s j_val _ => by
                dsimp only [Z_bound]
                have h1 := lkSum_ge_card_inv_rpow hk (projFiberDistMod q p L ℓ j_val hL (fun i => S_suf (blkIdx s i)))
                have hc : (0 : ℝ) < (Fintype.card (ZMod (p ^ j_val)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
                exact lt_of_lt_of_le (Real.rpow_pos_of_pos hc _) h1
              have hZ_ceil : ∀ (s : Fin R) (j_val : ℕ) (hj : j_val ≤ d) (z : ZMod (p ^ (s.1 * d))),
                  0 < projDist p (Nat.mul_le_mul_right d s.2.le) σ_tilde z →
                  lkSum k (blockCondDist (add_mul_le_mul_of_lt s.2 hj) σ_tilde z) ≤ Z_bound s j_val := by
                intro s j_val hj z hz
                exact lemma_uniform_scale_j_young_ceiling hq hp hp_odd hcop hL s.2 hj hk S_suf hS_suf u_rot_M z hz
              obtain ⟨j_vec, hj_le, hH_lb_j, hσ_ub_j⟩ :=
                lemma_caseB_deterministic_bound hp hd1 hR hm hk hδ0 hδ_le_k σ_tilde Z_bound hZ_pos hZ_ceil
                  B₀ hB₀_ne (blockCondDist hadd_le ν x₀) hB₀_τ hx₀.2.2 hB₀_large
              let j_fin : Fin R → Fin (d + 1) := fun s => ⟨j_vec s, Nat.lt_succ_of_le (hj_le s)⟩
              have hj_in_good : j_fin ∈ J_good := by
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                have hchain : ((2 * L_d : ℕ) : ℝ) ^ R * (p : ℝ) ^ (α₁ * (M : ℝ)) ≤
                    ((2 * L_d : ℕ) : ℝ) ^ R * (p : ℝ) ^ (∑ s : Fin R, (d - j_vec s)) :=
                  le_trans hH_force (le_trans (mul_le_mul_of_nonneg_left hB₀_card_gt.le (by positivity)) hH_lb_j)
                have h2L_pos : (0 : ℝ) < ((2 * L_d : ℕ) : ℝ) ^ R := by
                  have : 0 < 2 * L_d := by dsimp only [L_d, B_d]; positivity
                  positivity
                have hpow_le := le_of_mul_le_mul_left hchain h2L_pos
                rw [← Real.rpow_natCast] at hpow_le
                exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.one_lt)).mp hpow_le
              have hσ_le_sum : lkNorm k σ_tilde ≤ C_B * ∑ j ∈ J_good, ∏ s : Fin R,
                  (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
                    (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
                let fJ : (Fin R → Fin (d + 1)) → ℝ := fun j => ∏ s : Fin R,
                  (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
                    (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))
                have heq_f : ∏ s : Fin R, ((Z_bound s (j_vec s)) ^ (1 / k) *
                      (p : ℝ) ^ (-((k - 1) / k) * ((d - j_vec s : ℕ) : ℝ))) = fJ j_fin :=
                  Finset.prod_congr rfl fun s _ => rfl
                rw [heq_f] at hσ_ub_j
                refine le_trans hσ_ub_j (mul_le_mul_of_nonneg_left ?_ hCB_nn)
                exact Finset.single_le_sum (f := fJ)
                  (fun j _ => Finset.prod_nonneg fun s _ => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))
                  hj_in_good
              calc S_B ^ (1 / k) ≤ lkNorm k ν_0 * lkNorm k σ_tilde := hSB_triv
                _ ≤ lkNorm k ν_0 * (C_B * ∑ j ∈ J_good, _) := mul_le_mul_of_nonneg_left hσ_le_sum (lkNorm_nonneg k _)
                _ = C_B * lkNorm k ν_0 * ∑ j ∈ J_good, _ := by ring
            · push Not at hexB
              have hSB0 : S_B = 0 := Finset.sum_eq_zero fun x _ => ite_eq_right (hexB x)
              rw [hSB0, Real.zero_rpow (by positivity)]
              exact mul_nonneg (mul_nonneg hCB_nn (lkNorm_nonneg k _))
                (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun s _ =>
                  mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))
          -- Combine `hnorm_split`, `hP1`, `hP2`, `hP3`!
          have htot_norm : lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append S_pre S_suf)) ≤
              (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (N_pre : ℝ) ^ (-(k - 1) / k) *
                lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) +
              (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k ν_0 *
                lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) +
              C_B * lkNorm k ν_0 *
                ∑ j ∈ J_good, ∏ s : Fin R,
                  (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
                    (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by linarith
          have hmul := mul_le_mul_of_nonneg_left htot_norm
            (mul_nonneg (negBinWeight_nonneg L n S_pre) (negBinWeight_nonneg L k_esc S_suf))
          have hrhs_eq : negBinWeight L n S_pre * negBinWeight L k_esc S_suf *
              ((p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (N_pre : ℝ) ^ (-(k - 1) / k) *
                  lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) +
                (p : ℝ) ^ (-δ * (M : ℝ) / k) * lkNorm k ν_0 *
                  lkNorm k (projFiberDistMod q p L k_esc (k_esc * w) hL S_suf) +
                C_B * lkNorm k ν_0 *
                  ∑ j ∈ J_good, ∏ s : Fin R,
                    (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
                      (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))) =
              (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (g_small S_pre * g_suf_phi S_suf) +
              (p : ℝ) ^ (-δ * (M : ℝ) / k) * (g_pre_phi S_pre * g_suf_phi S_suf) +
              C_B * (g_pre_phi S_pre * g_suf_B S_suf) := by
            dsimp only [g_small, g_pre_phi, g_suf_phi, g_suf_B, N_pre, ν_0]; ring
          linarith
      · push Not at hS_suf; obtain ⟨j₀, hj₀⟩ := hS_suf
        have h0 : negBinWeight L k_esc S_suf = 0 := by
          unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          unfold negBin1; exact ite_eq_right (by omega)
        rw [h0, mul_zero, zero_mul]; linarith
    · push Not at hS_pre; obtain ⟨j₀, hj₀⟩ := hS_pre
      have h0 : negBinWeight L n S_pre = 0 := by
        unfold negBinWeight; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        unfold negBin1; exact ite_eq_right (by omega)
      rw [h0, zero_mul, zero_mul]; linarith
  -- Sum the pointwise inequality over `(S_pre, S_suf)` via `natAppendEquiv`!
  have hs_tail : Summable g_tail :=
    Summable.of_nonneg_of_le (fun S => by dsimp only [g_tail]; split_ifs; exact negBinWeight_nonneg _ _ _; exact le_rfl)
      (fun S => by dsimp only [g_tail]; split_ifs; exact le_rfl; exact negBinWeight_nonneg _ _ _) (summable_negBinWeight hL n)
  have hs_small : Summable g_small := (tsum_negBinWeight_M_Lk_pow L hL hk n).1
  have hs_pre_phi : Summable g_pre_phi := summable_projPhi_term q p r L n hL hk.le
  have hs_suf_phi : Summable g_suf_phi := summable_projPhi_term q p r L k_esc hL hk.le
  have hs_suf_B : Summable g_suf_B := by
    refine summable_negBinWeight_mul_bounded hL _ (J_good.card : ℝ)
      (fun S => Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun s _ =>
        mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))
      (fun S => ?_)
    calc ∑ j ∈ J_good, ∏ s : Fin R, (lkNorm k _ * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))
        ≤ ∑ _j ∈ J_good, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            refine le_trans (finset_prod_le_prod_of_nonneg (g := fun _ : Fin R => (1 : ℝ))
              (fun s _ => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _)) fun s _ => ?_) (by simp)
            have hrp : (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hk1.le hk0.le)) (Nat.cast_nonneg _))
            exact le_trans (mul_le_of_le_one_right (lkNorm_nonneg k _) hrp) (lkNorm_le_one hk.le _)
      _ = (J_good.card : ℝ) := by simp
  have hp0 : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) => g_tail qp.1 * g_suf_phi qp.2) :=
    summable_prod_mul g_tail g_suf_phi hs_tail hs_suf_phi
      (fun S => by dsimp only [g_tail]; split_ifs; exact negBinWeight_nonneg _ _ _; exact le_rfl)
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
  have hp1 : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) => g_small qp.1 * g_suf_phi qp.2) :=
    summable_prod_mul g_small g_suf_phi hs_small hs_suf_phi
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
  have hp2 : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) => g_pre_phi qp.1 * g_suf_phi qp.2) :=
    summable_prod_mul g_pre_phi g_suf_phi hs_pre_phi hs_suf_phi
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
  have hp3 : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) => g_pre_phi qp.1 * g_suf_B qp.2) :=
    summable_prod_mul g_pre_phi g_suf_B hs_pre_phi hs_suf_B
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (lkNorm_nonneg k _))
      (fun S => mul_nonneg (negBinWeight_nonneg _ _ _) (Finset.sum_nonneg fun j _ =>
        Finset.prod_nonneg fun s _ => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _)))
  have hs_rhs : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) =>
      g_tail qp.1 * g_suf_phi qp.2 +
      (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (g_small qp.1 * g_suf_phi qp.2) +
      (p : ℝ) ^ (-δ * (M : ℝ) / k) * (g_pre_phi qp.1 * g_suf_phi qp.2) +
      C_B * (g_pre_phi qp.1 * g_suf_B qp.2)) :=
    ((hp0.add (hp1.mul_left _)).add (hp2.mul_left _)).add (hp3.mul_left _)
  have hs_lhs : Summable (fun qp : (Fin n → ℕ) × (Fin k_esc → ℕ) =>
      negBinWeight L (n + k_esc) (Fin.append qp.1 qp.2) *
        lkNorm k (projFiberDistMod q p L (n + k_esc) ((n + k_esc) * w) hL (Fin.append qp.1 qp.2))) :=
    (natAppendEquiv n k_esc).summable_iff.mpr (summable_projPhi_term q p r L (n + k_esc) hL hk.le)
  have htsum_le : projPhi q p r L (n + k_esc) hL k ≤
      (∑' S_pre, g_tail S_pre) * (∑' S_suf, g_suf_phi S_suf) +
      (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * ((∑' S_pre, g_small S_pre) * (∑' S_suf, g_suf_phi S_suf)) +
      (p : ℝ) ^ (-δ * (M : ℝ) / k) * ((∑' S_pre, g_pre_phi S_pre) * (∑' S_suf, g_suf_phi S_suf)) +
      C_B * ((∑' S_pre, g_pre_phi S_pre) * (∑' S_suf, g_suf_B S_suf)) := by
    unfold projPhi
    rw [← (natAppendEquiv n k_esc).tsum_eq]
    dsimp only [natAppendEquiv, Equiv.coe_fn_mk]
    refine le_trans (hs_lhs.tsum_le_tsum (fun ⟨S_pre, S_suf⟩ => hpt S_pre S_suf) hs_rhs) ?_
    rw [((hp0.add (hp1.mul_left _)).add (hp2.mul_left _)).tsum_add (hp3.mul_left _),
        (hp0.add (hp1.mul_left _)).tsum_add (hp2.mul_left _),
        hp0.tsum_add (hp1.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left,
        ← hs_tail.tsum_mul_tsum hs_suf_phi hp0,
        ← hs_small.tsum_mul_tsum hs_suf_phi hp1,
        ← hs_pre_phi.tsum_mul_tsum hs_suf_phi hp2,
        ← hs_pre_phi.tsum_mul_tsum hs_suf_B hp3]
  -- Evaluate `∑' S_suf, g_suf_B S_suf` via `tsum_negBinWeight_prod_blocks` + `tsum_negBinWeight_lkNorm_trunc_le_projPhi`!
  have hB_tsum_le : (∑' S_suf : Fin k_esc → ℕ, g_suf_B S_suf) ≤
      ∑ j ∈ J_good, ∏ s : Fin R,
        (projPhi q p r L ((j s).1 / w) hL k *
          (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
    have hswap : (∑' S_suf : Fin (R * ℓ) → ℕ, g_suf_B S_suf) =
        ∑ j ∈ J_good, ∑' S_suf : Fin (R * ℓ) → ℕ, negBinWeight L (R * ℓ) S_suf *
          ∏ s : Fin R, (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
            (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
      have hterm : ∀ S_suf : Fin (R * ℓ) → ℕ, g_suf_B S_suf =
          ∑ j ∈ J_good, negBinWeight L (R * ℓ) S_suf *
            ∏ s : Fin R, (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL (fun i => S_suf (blkIdx s i))) *
              (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := fun S_suf => by
        dsimp only [g_suf_B]; rw [Finset.mul_sum]
      simp_rw [hterm]
      exact Summable.tsum_finsetSum fun j _ =>
        (tsum_negBinWeight_prod_blocks hL R
          (fun s S_blk => lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL S_blk) *
            (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) 1
          (fun s S_blk => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))
          (fun s S_blk => by
            have hrp : (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hk1.le hk0.le)) (Nat.cast_nonneg _))
            exact le_trans (mul_le_of_le_one_right (lkNorm_nonneg k _) hrp) (lkNorm_le_one hk.le _))).1
    rw [hswap]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpb := (tsum_negBinWeight_prod_blocks hL R
      (fun s S_blk => lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL S_blk) *
        (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) 1
      (fun s S_blk => mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))
      (fun s S_blk => by
        have hrp : (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hk1.le hk0.le)) (Nat.cast_nonneg _))
        exact le_trans (mul_le_of_le_one_right (lkNorm_nonneg k _) hrp) (lkNorm_le_one hk.le _))).2
    rw [hpb]
    refine finset_prod_le_prod_of_nonneg (fun s _ => tsum_nonneg fun S_blk =>
      mul_nonneg (negBinWeight_nonneg _ _ _) (mul_nonneg (lkNorm_nonneg k _) (Real.rpow_nonneg hp_pos.le _))) fun s _ => ?_
    have hpull : (∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk *
        (lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL S_blk) *
          (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))) =
        (∑' S_blk : Fin ℓ → ℕ, negBinWeight L ℓ S_blk * lkNorm k (projFiberDistMod q p L ℓ (j s).1 hL S_blk)) *
          (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) := by
      simp_rw [← mul_assoc]; exact tsum_mul_right
    rw [hpull]
    exact mul_le_mul_of_nonneg_right
      (tsum_negBinWeight_lkNorm_trunc_le_projPhi hp_odd hdiv hr hL (Nat.le_of_lt_succ (j s).2) hk)
      (Real.rpow_nonneg hp_pos.le _)
  have hM_eq_tsum : (∑' S_pre : Fin n → ℕ, g_small S_pre) = (M_Lk L k) ^ n :=
    (tsum_negBinWeight_M_Lk_pow L hL hk n).2
  rw [hM_eq_tsum] at htsum_le
  have hpre_eq : (∑' S_pre : Fin n → ℕ, g_pre_phi S_pre) = projPhi q p r L n hL k := rfl
  have hsuf_eq : (∑' S_suf : Fin k_esc → ℕ, g_suf_phi S_suf) = projPhi q p r L k_esc hL k := rfl
  rw [hpre_eq, hsuf_eq] at htsum_le
  refine le_trans htsum_le ?_
  have hB_mul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB_tsum_le (projPhi_pos q p r L n hL hk).le) hCB_nn
  linarith

set_option maxHeartbeats 2400000 in
/-- **Prime-Projected Exact `L^k`-Dimension Theorem (`theorem_proj_syracuse_Lk_dimension`):**
For EVERY odd `q ≥ 3`, EVERY exact prime-power divisor `p ^ r ‖ q` (`q = u * p ^ r`,
`Nat.Coprime u p`, `Nat.Prime p`, `Odd p`, `1 ≤ r`), and EVERY real `k > 1`:
`lim_{m → ∞} -Real.log (projMomentZ q p r m hdiv k) / ((k - 1) * m * Real.log (p ^ r)) = min 1 (Real.log (2 ^ k - 1) / ((k - 1) * Real.log (p ^ r)))`. -/
theorem theorem_proj_syracuse_Lk_dimension {q u p r : ℕ} [NeZero q] [NeZero p]
    (hq : q = u * p ^ r) (hq_odd : Odd q)
    (hp : Nat.Prime p) (hp_odd : Odd p) (hcop : Nat.Coprime u p) (hr : 1 ≤ r)
    (hdiv : p ^ r ∣ q) {k : ℝ} (hk : 1 < k) :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (projMomentZ q p r m hdiv k) /
        ((k - 1) * (m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ)))
      Filter.atTop
      (nhds (min 1 (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))))) := by
  have hprops := projLkDim_props hq hq_odd hp hp_odd hcop hr hdiv hk
  set τ := projLkDim hq hq_odd hp_odd hcop hdiv hk
  set D := min (1 : ℝ) (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)))
  suffices hτ_eq : τ = D by rw [← hτ_eq]; exact hprops.2.2
  refine le_antisymm hprops.2.1 ?_
  by_contra hlt
  push Not at hlt
  -- Contradiction setup: `τ < 1` AND `τ < log(2^k - 1) / ((k - 1) * log(p^r))`!
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hpr_gt1 : 1 < p ^ r :=
    calc 1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hpr_gt1)
  have hlogpr_eq : Real.log ((p ^ r : ℕ) : ℝ) = (r : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hu1 : 1 ≤ u := by
    by_contra hu0; have : u = 0 := by omega
    rw [this, zero_mul] at hq; rw [hq] at hq_odd; exact absurd hq_odd (by decide)
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk_rat : 0 < (k - 1) / k := div_pos hk1 hk0
  have hgap1 : 0 < 1 - τ := by linarith [lt_of_lt_of_le hlt (min_le_left _ _)]
  set gap2 : ℝ := Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)) - τ
  have hgap2 : 0 < gap2 := by dsimp only [gap2]; linarith [lt_of_lt_of_le hlt (min_le_right _ _)]
  -- Parameter 1: `C_typ ≥ 3` for exponential Markov tail on `E_n^c`
  obtain ⟨C_typ, hC_ge3, hmarkov⟩ := exists_C_typ_markov_tail hp hr
  set α_q : ℝ := Real.logb ((p ^ r : ℕ) : ℝ) ((2 ^ (C_typ - 1) * u : ℕ) : ℝ)
  have hαq_pos : 0 < α_q := by
    dsimp only [α_q]
    refine Real.logb_pos (by exact_mod_cast hpr_gt1) ?_
    have h4 : 4 ≤ 2 ^ (C_typ - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (C_typ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast (by nlinarith : 1 < 2 ^ (C_typ - 1) * u)
  -- Parameter 2: `L ≥ 1` via Hölder bound on `M_Lk L k`
  obtain ⟨L, hL, hL_rate⟩ := exists_L_M_Lk_rate_gt hk (mul_pos (by linarith : 0 < gap2 / 2) hlogpr_pos)
  set w := r * L
  have hw_pos : 0 < w := Nat.mul_pos hr hL
  set φ := projPhiRate hq hp hp_odd hcop hL hk
  have hφ_props := projPhiRate_props hq hq_odd hp hp_odd hcop hr hdiv hL hk
  have hφ_nn : 0 ≤ φ := hφ_props.1
  have hφ_le_τ : φ ≤ τ := hφ_props.2.1
  have h1_sub_φ : 0 < 1 - φ := by linarith
  -- Bound `M_Lk L k ≤ p ^ (-(τ + gap2 / 2) * ((k - 1) / k) * w)`
  have hM_Lk_ub : M_Lk L k ≤ (p : ℝ) ^ (-(τ + gap2 / 2) * ((k - 1) / k) * (w : ℝ)) := by
    have hM_pos := M_Lk_pos L hL hk
    rw [Real.rpow_def_of_pos hp_pos, ← Real.log_le_iff_le_exp hM_pos]
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have h1 := mul_lt_mul_of_pos_right hL_rate (mul_pos (mul_pos hk1 hL_pos) (inv_pos.mpr hk0))
    have hden_ne : (k - 1) * (L : ℝ) ≠ 0 := (mul_pos hk1 hL_pos).ne'
    have h2 : -Real.log (M_Lk L k) > (Real.log ((2 : ℝ) ^ k - 1) / (k - 1) - gap2 / 2 * Real.log ((p ^ r : ℕ) : ℝ)) *
        (((k - 1) * (L : ℝ)) / k) := by
      have hrhs : -k * Real.log (M_Lk L k) / ((k - 1) * (L : ℝ)) * ((k - 1) * (L : ℝ) * k⁻¹) = -Real.log (M_Lk L k) := by
        field_simp [hk0.ne', hk1.ne', hL_pos.ne']
      rw [hrhs] at h1
      have hlhs : ((k - 1) * (L : ℝ)) * k⁻¹ = ((k - 1) * (L : ℝ)) / k := div_eq_mul_inv _ _
      rwa [hlhs] at h1
    have h3 : (Real.log ((2 : ℝ) ^ k - 1) / (k - 1) - gap2 / 2 * Real.log ((p ^ r : ℕ) : ℝ)) * (((k - 1) * (L : ℝ)) / k) =
        (τ + gap2 / 2) * ((k - 1) / k) * (w : ℝ) * Real.log (p : ℝ) := by
      dsimp only [gap2, w]; rw [Nat.cast_mul, hlogpr_eq]
      field_simp [hk0.ne', hk1.ne', hlogp_pos.ne', (show (r : ℝ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0))]
      ring
    linarith
  -- Parameter 3: `α₀`, `α₁`, and the `ℓ, m, δ`-independent Case B saving `S_gain`!
  set α₀ : ℝ := min (1 / 2) (gap2 / (8 * (α_q + 1)))
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (div_pos hgap2 (by linarith))
  set α₁ : ℝ := α₀ / 2
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; linarith
  set S_gain : ℝ := (1 - φ) * ((k - 1) / k) * α₁
  have hS_gain_pos : 0 < S_gain := mul_pos (mul_pos h1_sub_φ hk_rat) hα₁_pos
  -- Parameter 4: `ε_φ` and uniform constant `C_φ ≥ 1`
  set ε_φ : ℝ := S_gain / (8 * ((k - 1) / k))
  have hε_φ_pos : 0 < ε_φ := div_pos hS_gain_pos (by positivity)
  obtain ⟨C_φ, hC_φ_ge1, hC_φ_ub⟩ := hφ_props.2.2.2 ε_φ hε_φ_pos
  -- Parameter 5: block length `ℓ ≥ 1` (`d = ℓ * w`) killing `(d + 1) * C_φ * p ^ w`, `2 * L_d`, `4 * L'_d`
  have hlog2_pow : ∀ d_v : ℕ, Nat.log 2 (p ^ d_v) ≤ d_v * (Nat.log 2 p + 1) := fun d_v => by
    have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    have hpow : p ^ d_v ≤ (2 ^ (Nat.log 2 p + 1)) ^ d_v := Nat.pow_le_pow_left hlt.le d_v
    rw [← pow_mul, mul_comm (Nat.log 2 p + 1) d_v] at hpow
    have h1 := Nat.log_mono_right (b := 2) hpow
    rwa [Nat.log_pow (by decide : 1 < 2)] at h1
  set c_p : ℝ := ((Nat.log 2 p + 2 : ℕ) : ℝ)
  obtain ⟨N_d1, hN_d1⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < S_gain / 8 by linarith)
    (by positivity : 0 ≤ C_φ * (p : ℝ) ^ w) (by positivity : 0 ≤ C_φ * (p : ℝ) ^ w)
  obtain ⟨N_d2, hN_d2⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < α₀ / 4 by linarith)
    (by positivity : 0 ≤ 8 * c_p) (by positivity : 0 ≤ 8 * c_p)
  obtain ⟨N_d3, hN_d3⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < S_gain / 8 by linarith)
    (by positivity : 0 ≤ 16 * c_p ^ 2) (by positivity : 0 ≤ 16 * c_p ^ 2)
  set ℓ : ℕ := max 1 (max N_d1 (max N_d2 N_d3))
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  set d : ℕ := ℓ * w
  have hd1 : 1 ≤ d := Nat.mul_pos hℓ hw_pos
  have hd_ge_ℓ : ℓ ≤ d := Nat.le_mul_of_pos_right ℓ hw_pos
  have hB_d_le : ((Nat.log 2 (p ^ d) + 1 : ℕ) : ℝ) ≤ c_p * (d : ℝ) := by
    have h1 : Nat.log 2 (p ^ d) + 1 ≤ d * (Nat.log 2 p + 1) + d := by
      have := hlog2_pow d; omega
    have h2 : d * (Nat.log 2 p + 1) + d = (Nat.log 2 p + 2) * d := by ring
    rw [h2] at h1
    dsimp only [c_p]
    exact_mod_cast h1
  have hd_bound1 : ((d + 1 : ℕ) : ℝ) * (C_φ * (p : ℝ) ^ w) ≤ (p : ℝ) ^ ((S_gain / 8) * (d : ℝ)) := by
    have hd_ge : N_d1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_ge_ℓ
    have h1 := hN_d1 d hd_ge
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h2 : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by push_cast; nlinarith
    have h3 : ((d + 1 : ℕ) : ℝ) * (C_φ * (p : ℝ) ^ w) ≤ (C_φ * (p : ℝ) ^ w) * (d : ℝ) ^ 2 + C_φ * (p : ℝ) ^ w := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ C_φ * (p : ℝ) ^ w); linarith
    exact le_trans h3 h1
  have hd_bound2 : ((2 * ((d + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ≤ (p : ℝ) ^ ((α₀ / 4) * (d : ℝ)) := by
    have hd_ge : N_d2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd_ge_ℓ
    have h1 := hN_d2 d hd_ge
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h2 : ((2 * ((d + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ≤ 8 * c_p * (d : ℝ) ^ 2 + 8 * c_p := by
      push_cast
      have h3 : ((d : ℝ) + 1) * ((Nat.log 2 (p ^ d) : ℝ) + 1) ≤ (2 * (d : ℝ)) * (c_p * (d : ℝ)) := by
        have hBd : ((Nat.log 2 (p ^ d) : ℝ) + 1) ≤ c_p * (d : ℝ) := by exact_mod_cast hB_d_le
        exact mul_le_mul (by linarith) hBd (by positivity) (by positivity)
      nlinarith [sq_nonneg (d : ℝ), (show (0 : ℝ) ≤ c_p by positivity)]
    exact le_trans h2 h1
  have hd_bound3 : ((4 * ((Nat.log 2 (p ^ d) + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ≤ (p : ℝ) ^ ((S_gain / 8) * (d : ℝ)) := by
    have hd_ge : N_d3 ≤ d := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd_ge_ℓ
    have h1 := hN_d3 d hd_ge
    have h2 : ((4 * ((Nat.log 2 (p ^ d) + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ≤ 16 * c_p ^ 2 * (d : ℝ) ^ 2 + 16 * c_p ^ 2 := by
      push_cast
      have hBd : ((Nat.log 2 (p ^ d) : ℝ) + 1) ≤ c_p * (d : ℝ) := by exact_mod_cast hB_d_le
      have hsq : ((Nat.log 2 (p ^ d) : ℝ) + 1) * ((Nat.log 2 (p ^ d) : ℝ) + 1) ≤ (c_p * (d : ℝ)) * (c_p * (d : ℝ)) :=
        mul_le_mul hBd hBd (by positivity) (by positivity)
      nlinarith [sq_nonneg (c_p * (d : ℝ))]
    exact le_trans h2 h1
  -- Parameter 6: `m ≥ 1` killing `γ ^ (2 * p ^ d + 4)` in BSG
  obtain ⟨m0, hm0⟩ := exists_nat_gt (((2 * p ^ d + 4 : ℕ) : ℝ) / (S_gain / 8))
  set m : ℕ := max m0 1
  have hm : 1 ≤ m := le_max_right m0 1
  have hm_bound : ((2 * p ^ d + 4 : ℕ) : ℝ) / (m : ℝ) ≤ S_gain / 8 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hm_pos]
    have h1 : ((2 * p ^ d + 4 : ℕ) : ℝ) / (S_gain / 8) < (m : ℝ) := lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_left m0 1))
    have h2 := (div_lt_iff₀ (show 0 < S_gain / 8 by linarith)).mp h1
    linarith
  -- Parameter 7: `δ ∈ (0, k]` killing ALL `K`-powers in BSG + Case B!
  set e_k : ℝ := max 1 (1 / (k - 1))
  have hek_ge1 : 1 ≤ e_k := le_max_left 1 _
  set exp_H : ℝ := ((m * (2 ^ m - 1) : ℕ) : ℝ) + 1
  set exp_B : ℝ := ((2 * (2 ^ m - 1) + 3 : ℕ) : ℝ) + (((2 ^ m - 1) + 2 : ℕ) : ℝ) + 1
  have hexpH_pos : 0 < exp_H := by positivity
  have hexpB_pos : 0 < exp_B := by positivity
  set δ : ℝ := min (k / 2) (min (α₀ / (8 * e_k * exp_H)) (S_gain / (16 * e_k * exp_B)))
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (div_pos hα₀_pos (by positivity)) (div_pos hS_gain_pos (by positivity)))
  have hδ_le_k : δ ≤ k := le_trans (min_le_left _ _) (by linarith)
  have hδ_H : δ * e_k * exp_H ≤ α₀ / 8 := by
    have h1 : δ ≤ α₀ / (8 * e_k * exp_H) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * e_k * exp_H)).mp h1
    linarith
  have hδ_B : δ * e_k * exp_B ≤ S_gain / 16 := by
    have h1 : δ ≤ S_gain / (16 * e_k * exp_B) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * e_k * exp_B)).mp h1
    linarith
  -- Parameter 8: `η > 0` for the upper bound `projPhi m ≤ C_η * p ^ (-(φ - η) * ((k-1)/k) * m * w)`
  set η_cap : ℝ := min (1 / (4 * (α_q + 2)))
    (min (gap2 / (8 * (α_q + 2)))
      (min (δ * α_q / (4 * k * ((k - 1) / k) * (α_q + 2)))
           (S_gain * α_q / (16 * ((k - 1) / k) * (α_q + 2)))))
  have hη_pos : 0 < η_cap :=
    lt_min (div_pos one_pos (by linarith))
      (lt_min (div_pos hgap2 (by linarith))
        (lt_min (div_pos (mul_pos hδ0 hαq_pos) (by positivity))
                (div_pos (mul_pos hS_gain_pos hαq_pos) (by positivity))))
  obtain ⟨C_η, hC_η_ge1, hC_η_ub⟩ := hφ_props.2.2.2 η_cap hη_pos
  -- Choose `n` sufficiently large and derive `projPhi (n + R * ℓ) ≤ (1 / 2) * projPhi (n + R * ℓ)`!
  -- First get polynomial-vs-exponential threshold `M_0` for `L_dyad` and constants
  set c_dyad : ℝ := min (α₀ / (16 * k * e_k * exp_H)) (S_gain / (32 * k * e_k * exp_B))
  have hc_dyad_pos : 0 < c_dyad := lt_min (div_pos hα₀_pos (by positivity)) (div_pos hS_gain_pos (by positivity))
  obtain ⟨M_dyad0, hM_dyad0⟩ := exists_rpow_ge_quad hp_gt1 hc_dyad_pos
    (by positivity : 0 ≤ 16 * ((Nat.log 2 p + 1 : ℕ) : ℝ)) (by norm_num : (0 : ℝ) ≤ 8)
  -- Constant factor thresholds for `hB_large_M`, `hH_force`, and the 4 pieces!
  set C_const_H : ℝ := (12 * (128 : ℝ) ^ (2 ^ m - 1)) ^ m
  set C_const_B : ℝ := 4 * (16 * (128 : ℝ) ^ (2 ^ m - 1)) * ((128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)))
  have hCH_ge1 : 1 ≤ C_const_H := by
    dsimp only [C_const_H]
    exact one_le_pow₀ (by have : (1 : ℝ) ≤ (128 : ℝ) ^ (2 ^ m - 1) := one_le_pow₀ (by norm_num); linarith)
  have hCB_ge1 : 1 ≤ C_const_B := by
    dsimp only [C_const_B]
    have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ (2 ^ m - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (128 : ℝ) ^ (2 * (2 ^ m - 1)) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (12 : ℝ) ^ (p ^ d + 2) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ 128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2) := by nlinarith
    nlinarith
  obtain ⟨M_cH, hM_cH⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < α₀ / 16 by linarith)
    (by norm_num : (0 : ℝ) ≤ 0) (by linarith : 0 ≤ C_const_H)
  obtain ⟨M_cB, hM_cB⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < S_gain / 16 by linarith)
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 8 * C_η ^ 2 * C_const_B)
  obtain ⟨N_p0, hN_p0⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < (1 / 2 : ℝ) * (w : ℝ) by positivity)
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 8 * C_η)
  obtain ⟨N_p1, hN_p1⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < (gap2 / 8) * ((k - 1) / k) * (w : ℝ) by positivity)
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 8 * C_η)
  obtain ⟨N_p2, hN_p2⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < (δ * α_q / (2 * k)) * (w : ℝ) by positivity)
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 8 * C_η ^ 2)
  obtain ⟨N_p3, hN_p3⟩ := exists_rpow_ge_quad hp_gt1 (show 0 < (S_gain * α_q / 8) * (w : ℝ) by positivity)
    (by norm_num : (0 : ℝ) ≤ 0) (by positivity : 0 ≤ 8 * C_η ^ 2 * C_const_B)
  -- Pick `n` so that `R = Nat.ceil (α_q * n / ℓ) + 1` satisfies `R * ℓ ≤ (α_q + 1) * n` AND `M ≥ max M_dyad0 (max M_cH M_cB)`
  obtain ⟨N_ratio, hN_ratio⟩ := exists_nat_gt (2 * (ℓ : ℝ))
  obtain ⟨N_M, hN_M⟩ := exists_nat_gt ((max M_dyad0 (max M_cH M_cB) : ℝ) / (α_q * (w : ℝ)))
  set n : ℕ := max 1 (max N_p0 (max N_p1 (max N_p2 (max N_p3 (max N_ratio N_M)))))
  have hn : 1 ≤ n := le_max_left _ _
  set R : ℕ := Nat.ceil (α_q * (n : ℝ) / (ℓ : ℝ)) + 1
  have hR : 1 ≤ R := Nat.le_add_left 1 _
  set k_esc : ℕ := R * ℓ
  set M : ℕ := R * d
  have hM_eq : k_esc * w = M := by dsimp only [k_esc, M, d]; ring
  have hk_esc : α_q * (n : ℝ) ≤ (k_esc : ℝ) := by
    dsimp only [k_esc, R]; push_cast
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have h1 := Nat.le_ceil (α_q * (n : ℝ) / (ℓ : ℝ))
    have h2 := (div_le_iff₀ hℓ_pos).mp h1
    linarith
  have hk_esc_ub : (k_esc : ℝ) ≤ (α_q + 1) * (n : ℝ) := by
    dsimp only [k_esc, R]; push_cast
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hαq_pos.le (Nat.cast_nonneg n)) hℓ_pos.le)
    have h2 : ((Nat.ceil (α_q * (n : ℝ) / (ℓ : ℝ)) : ℝ) + 1) * (ℓ : ℝ) ≤ α_q * (n : ℝ) + 2 * (ℓ : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_right h1.le hℓ_pos.le
      rw [add_mul, div_mul_cancel₀ _ hℓ_pos.ne'] at h3
      linarith
    have hn_gt : 2 * (ℓ : ℝ) < (n : ℝ) := lt_of_lt_of_le hN_ratio
      (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    linarith
  have hM_ge_all : max M_dyad0 (max M_cH M_cB) ≤ M := by
    have hn_M : ((max M_dyad0 (max M_cH M_cB) : ℝ) / (α_q * (w : ℝ))) < (n : ℝ) := lt_of_lt_of_le hN_M
      (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))))
    have h1 : ((max M_dyad0 (max M_cH M_cB) : ℕ) : ℝ) < α_q * (w : ℝ) * (n : ℝ) := by
      rw [Nat.cast_max, Nat.cast_max]
      have := (div_lt_iff₀ (mul_pos hαq_pos (Nat.cast_pos.mpr hw_pos))).mp hn_M; linarith
    have h2 : α_q * (w : ℝ) * (n : ℝ) ≤ (M : ℝ) := by
      rw [← hM_eq, Nat.cast_mul k_esc w]
      have h3 := mul_le_mul_of_nonneg_right hk_esc (Nat.cast_nonneg (α := ℝ) w)
      have heq : α_q * (w : ℝ) * (n : ℝ) = α_q * (n : ℝ) * (w : ℝ) := by ring
      rw [heq]; exact h3
    exact Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le h1 h2))
  -- Verify `L_dyad`, `K`, `hB_large_M`, `hH_force`, and `C_B` bounds at `(n, R, M)`!
  set L_dyad := 4 * M * (Nat.log 2 p + 1) + 2
  set K : ℝ := (4 * (L_dyad : ℝ)) ^ (k * e_k) * (p : ℝ) ^ (δ * e_k * (M : ℝ))
  set δ_last : ℝ := ((128 * K) ^ (2 ^ m - 1))⁻¹
  have h4L_le : (4 * (L_dyad : ℝ)) ≤ (p : ℝ) ^ (c_dyad * (M : ℝ)) := by
    have h1 := hM_dyad0 M (le_trans (le_max_left _ _) hM_ge_all)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mul_pos hR hd1)
    have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hM1
    have h2 : 4 * (L_dyad : ℝ) ≤ 16 * ((Nat.log 2 p + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 + 8 := by
      have hm := mul_le_mul_of_nonneg_left hM2 (by positivity : (0 : ℝ) ≤ 16 * ((Nat.log 2 p + 1 : ℕ) : ℝ))
      have heq : 4 * (L_dyad : ℝ) = 16 * ((Nat.log 2 p + 1 : ℕ) : ℝ) * (M : ℝ) + 8 := by
        dsimp only [L_dyad]; push_cast; ring
      linarith
    exact le_trans h2 h1
  have hK_le : K ≤ (p : ℝ) ^ ((k * e_k * c_dyad + δ * e_k) * (M : ℝ)) := by
    dsimp only [K]
    have h1 := Real.rpow_le_rpow (by positivity) h4L_le (by positivity : 0 ≤ k * e_k)
    rw [← Real.rpow_mul hp_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le (δ * e_k * (M : ℝ)))
    rw [← Real.rpow_add hp_pos] at h2
    refine le_trans h2 (le_of_eq ?_); congr 1; ring
  have hK_ge1 : 1 ≤ K := by
    dsimp only [K]
    have hL1 : (1 : ℝ) ≤ 4 * (L_dyad : ℝ) := by
      have h0 : 2 ≤ L_dyad := by dsimp only [L_dyad]; omega
      have h0R : (2 : ℝ) ≤ (L_dyad : ℝ) := by exact_mod_cast h0
      linarith
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL1 (by positivity))
      (Real.one_le_rpow hp_gt1.le (by positivity))
  have hCH_le : C_const_H ≤ (p : ℝ) ^ ((α₀ / 16) * (M : ℝ)) := by
    have h1 := hM_cH M (le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hM_ge_all))
    simpa using h1
  have hH_loss_le : (12 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (p : ℝ) ^ ((α₀ / 4) * (M : ℝ)) := by
    have hsplit : (12 * (128 * K) ^ (2 ^ m - 1)) ^ m = C_const_H * K ^ (m * (2 ^ m - 1)) := by
      dsimp only [C_const_H]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) m]; ring
    rw [hsplit]
    have hK_pow : K ^ (m * (2 ^ m - 1)) ≤ (p : ℝ) ^ ((k * e_k * c_dyad + δ * e_k) * ((m * (2 ^ m - 1) : ℕ) : ℝ) * (M : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by linarith) hK_le (m * (2 ^ m - 1))
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
      refine le_trans h1 (le_of_eq ?_); congr 1; ring
    have hprod := mul_le_mul hCH_le hK_pow (by positivity) (Real.rpow_nonneg hp_pos.le _)
    rw [← Real.rpow_add hp_pos] at hprod
    refine le_trans hprod (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_)
    have hle_expH : ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ exp_H := by dsimp only [exp_H]; linarith
    have hc1 : k * e_k * c_dyad * ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ α₀ / 16 := by
      have hcd : c_dyad ≤ α₀ / (16 * k * e_k * exp_H) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 16 * k * e_k * exp_H)).mp hcd
      have h3 : k * e_k * c_dyad * ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ k * e_k * c_dyad * exp_H :=
        mul_le_mul_of_nonneg_left hle_expH (by positivity)
      linarith
    have hc2 : δ * e_k * ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ α₀ / 8 := by
      have h3 : δ * e_k * ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ δ * e_k * exp_H :=
        mul_le_mul_of_nonneg_left hle_expH (by positivity)
      linarith
    have htot_c : α₀ / 16 + (k * e_k * c_dyad + δ * e_k) * ((m * (2 ^ m - 1) : ℕ) : ℝ) ≤ α₀ / 4 := by
      have heq : (k * e_k * c_dyad + δ * e_k) * ((m * (2 ^ m - 1) : ℕ) : ℝ) =
          k * e_k * c_dyad * ((m * (2 ^ m - 1) : ℕ) : ℝ) + δ * e_k * ((m * (2 ^ m - 1) : ℕ) : ℝ) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right htot_c (Nat.cast_nonneg (α := ℝ) M)
    linarith [show (α₀ / 16 + (k * e_k * c_dyad + δ * e_k) * ((m * (2 ^ m - 1) : ℕ) : ℝ)) * (M : ℝ) =
        α₀ / 16 * (M : ℝ) + (k * e_k * c_dyad + δ * e_k) * ((m * (2 ^ m - 1) : ℕ) : ℝ) * (M : ℝ) by ring]
  have hB_large_M : (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (p : ℝ) ^ (α₀ * (M : ℝ)) := by
    have h1 : (3 * (128 * K) ^ (2 ^ m - 1)) ^ m ≤ (12 * (128 * K) ^ (2 ^ m - 1)) ^ m :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) _)) m
    exact le_trans h1 (le_trans hH_loss_le (Real.rpow_le_rpow_of_exponent_le hp_gt1.le
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg (α := ℝ) M))))
  have hH_force : ((2 * ((d + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ^ R * (p : ℝ) ^ (α₁ * (M : ℝ)) ≤
      ((δ_last / 12) ^ m) * (p : ℝ) ^ (α₀ * (M : ℝ)) := by
    have hL2_pow : ((2 * ((d + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ^ R ≤ (p : ℝ) ^ ((α₀ / 4) * (M : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_bound2 R
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
      refine le_trans h1 (le_of_eq ?_); dsimp only [M]; push_cast; congr 1; ring
    have hinv_H : (p : ℝ) ^ (-(α₀ / 4) * (M : ℝ)) ≤ (δ_last / 12) ^ m := by
      have heq : ((δ_last / 12) ^ m) = ((12 * (128 * K) ^ (2 ^ m - 1)) ^ m)⁻¹ := by
        dsimp only [δ_last]
        rw [div_eq_mul_inv, mul_pow, inv_pow, inv_pow, mul_pow 12 ((128 * K) ^ (2 ^ m - 1)) m, mul_inv]; ring
      rw [heq, neg_mul, Real.rpow_neg hp_pos.le]
      exact inv_anti₀ (by positivity) hH_loss_le
    have h1 := mul_le_mul_of_nonneg_right hL2_pow (Real.rpow_nonneg hp_pos.le (α₁ * (M : ℝ)))
    have h2 := mul_le_mul_of_nonneg_right hinv_H (Real.rpow_nonneg hp_pos.le (α₀ * (M : ℝ)))
    rw [← Real.rpow_add hp_pos] at h1 h2
    refine le_trans h1 (le_trans ?_ h2)
    refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
    have hsum_eq : α₀ / 4 * (M : ℝ) + α₁ * (M : ℝ) = -(α₀ / 4) * (M : ℝ) + α₀ * (M : ℝ) := by dsimp only [α₁]; ring
    exact hsum_eq.le
  -- Apply `projPhi_step_decomposition`!
  have hdecomp := projPhi_step_decomposition hq hq_odd hp hp_odd hcop hr hL hn hR hℓ hm hC_ge3 hk hδ0 hδ_le_k hα₀_pos hα₁_pos
    hk_esc hB_large_M hH_force
  dsimp only at hdecomp
  -- Lower bound on `projPhi (n + k_esc)`!
  have hPhi_lb : (p : ℝ) ^ (-φ * ((k - 1) / k) * (((n + k_esc) * w : ℕ) : ℝ)) ≤ projPhi q p r L (n + k_esc) hL k :=
    hφ_props.2.2.1 (n + k_esc) (by omega)
  have hPhi_pos : 0 < projPhi q p r L (n + k_esc) hL k := projPhi_pos q p r L (n + k_esc) hL hk
  have hPhi_n_ub : projPhi q p r L n hL k ≤ C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) :=
    hC_η_ub n
  have hPhi_k_ub : projPhi q p r L k_esc hL k ≤ C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)) :=
    hC_η_ub k_esc
  -- Show each of the 4 pieces is `≤ (1 / 8) * projPhi (n + k_esc)`!
  have hPiece0 : (∑' S_pre : Fin n → ℕ, if C_typ * (n * L) < ∑ j : Fin n, S_pre j then negBinWeight L n S_pre else 0) *
      projPhi q p r L k_esc hL k ≤ (1 / 8 : ℝ) * projPhi q p r L (n + k_esc) hL k := by
    have htail_p : (∑' S_pre : Fin n → ℕ, if C_typ * (n * L) < ∑ j : Fin n, S_pre j then negBinWeight L n S_pre else 0) ≤
        (p : ℝ) ^ (-2 * ((n * w : ℕ) : ℝ)) := by
      have h1 := hmarkov L n hL
      refine le_trans h1 (le_of_eq ?_)
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hp_pos.le]
      congr 1; dsimp only [w]; push_cast; ring
    have hprod := mul_le_mul htail_p hPhi_k_ub (projPhi_pos _ _ _ _ _ _ hk).le (Real.rpow_nonneg hp_pos.le _)
    refine le_trans hprod (le_trans ?_ (mul_le_mul_of_nonneg_left hPhi_lb (by norm_num)))
    have h8C : 8 * C_η ≤ (p : ℝ) ^ ((1 / 2 : ℝ) * (w : ℝ) * (n : ℝ)) := by
      have h1 := hN_p0 n (le_trans (le_max_left _ _) (le_max_right _ _))
      simpa [mul_assoc] using h1
    have h8C' : C_η ≤ (1 / 8 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) * ((n * w : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h8C (by norm_num : (0 : ℝ) ≤ 1 / 8)
      refine le_trans (by linarith) (le_trans h1 (le_of_eq ?_))
      congr 2; push_cast; ring
    calc (p : ℝ) ^ (-2 * ((n * w : ℕ) : ℝ)) * (C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)))
        ≤ (p : ℝ) ^ (-2 * ((n * w : ℕ) : ℝ)) * (((1 / 8 : ℝ) * (p : ℝ) ^ ((1 / 2 : ℝ) * ((n * w : ℕ) : ℝ))) *
            (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8C' (Real.rpow_nonneg hp_pos.le _)) (Real.rpow_nonneg hp_pos.le _)
      _ = (1 / 8 : ℝ) * (p : ℝ) ^ (-2 * ((n * w : ℕ) : ℝ) + (1 / 2 : ℝ) * ((n * w : ℕ) : ℝ) +
            -(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_add hp_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (p : ℝ) ^ (-φ * ((k - 1) / k) * (((n + k_esc) * w : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by norm_num)
          have hη1 : η_cap * (α_q + 1) ≤ 1 / 4 := by
            have h1 : η_cap ≤ 1 / (4 * (α_q + 2)) := min_le_left _ _
            have h2 := (le_div_iff₀ (by linarith : 0 < 4 * (α_q + 2))).mp h1
            have h3 : η_cap * (α_q + 1) ≤ η_cap * (α_q + 2) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
            linarith
          have hφ_le1 : φ * ((k - 1) / k) ≤ 1 :=
            le_trans (mul_le_of_le_one_right hφ_nn ((div_le_one hk0).mpr (by linarith))) (by linarith)
          have hη_k : η_cap * ((k - 1) / k) * (k_esc : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
            have h1 : (k - 1) / k ≤ 1 := (div_le_one hk0).mpr (by linarith)
            have h2 : η_cap * ((k - 1) / k) ≤ η_cap := mul_le_of_le_one_right hη_pos.le h1
            have h3 : η_cap * ((k - 1) / k) * (k_esc : ℝ) ≤ η_cap * ((α_q + 1) * (n : ℝ)) :=
              mul_le_mul h2 hk_esc_ub (Nat.cast_nonneg _) hη_pos.le
            have h4 : η_cap * (α_q + 1) * (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α := ℝ) n)
            linarith [show η_cap * ((α_q + 1) * (n : ℝ)) = η_cap * (α_q + 1) * (n : ℝ) by ring]
          push_cast
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
          have hnw_nn : 0 ≤ (n : ℝ) * (w : ℝ) := mul_nonneg (Nat.cast_nonneg n) hw_nn
          have hA := mul_le_mul_of_nonneg_right hη_k hw_nn
          have hB := mul_le_mul_of_nonneg_right hφ_le1 hnw_nn
          linarith [show -(φ - η_cap) * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) =
              -φ * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) + η_cap * ((k - 1) / k) * (k_esc : ℝ) * (w : ℝ) by ring,
            show -φ * ((k - 1) / k) * (((n : ℝ) + (k_esc : ℝ)) * (w : ℝ)) =
              -φ * ((k - 1) / k) * ((n : ℝ) * (w : ℝ)) + -φ * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) by ring,
            show (1 / 4 : ℝ) * (n : ℝ) * (w : ℝ) = (1 / 4 : ℝ) * ((n : ℝ) * (w : ℝ)) by ring,
            show -2 * ((n : ℝ) * (w : ℝ)) + (1 / 2 : ℝ) * ((n : ℝ) * (w : ℝ)) = -(3 / 2 : ℝ) * ((n : ℝ) * (w : ℝ)) by ring,
            show 1 * ((n : ℝ) * (w : ℝ)) = (n : ℝ) * (w : ℝ) by ring]
  have hPiece1 : (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (M_Lk L k) ^ n * projPhi q p r L k_esc hL k ≤
      (1 / 8 : ℝ) * projPhi q p r L (n + k_esc) hL k := by
    have hM_pow : (M_Lk L k) ^ n ≤ (p : ℝ) ^ (-(τ + gap2 / 2) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) := by
      have h1 := pow_le_pow_left₀ (M_Lk_pos L hL hk).le hM_Lk_ub n
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
      refine le_trans h1 (le_of_eq ?_); push_cast; congr 1; ring
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hM_pow (Real.rpow_nonneg hp_pos.le (α₀ * ((k - 1) / k) * (M : ℝ)))) hPhi_k_ub
      (projPhi_pos _ _ _ _ _ _ hk).le (by positivity)
    refine le_trans hprod (le_trans ?_ (mul_le_mul_of_nonneg_left hPhi_lb (by norm_num)))
    have h8C : 8 * C_η ≤ (p : ℝ) ^ ((gap2 / 8) * ((k - 1) / k) * (w : ℝ) * (n : ℝ)) := by
      have h1 := hN_p1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      simpa [mul_assoc] using h1
    have h8C' : C_η ≤ (1 / 8 : ℝ) * (p : ℝ) ^ ((gap2 / 8) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h8C (by norm_num : (0 : ℝ) ≤ 1 / 8)
      refine le_trans (by linarith) (le_trans h1 (le_of_eq ?_)); congr 2; push_cast; ring
    calc (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (p : ℝ) ^ (-(τ + gap2 / 2) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
            (C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)))
        ≤ (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ)) * (p : ℝ) ^ (-(τ + gap2 / 2) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
            (((1 / 8 : ℝ) * (p : ℝ) ^ ((gap2 / 8) * ((k - 1) / k) * ((n * w : ℕ) : ℝ))) *
              (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8C' (Real.rpow_nonneg hp_pos.le _)) (by positivity)
      _ = (1 / 8 : ℝ) * (p : ℝ) ^ (α₀ * ((k - 1) / k) * (M : ℝ) + -(τ + gap2 / 2) * ((k - 1) / k) * ((n * w : ℕ) : ℝ) +
            (gap2 / 8) * ((k - 1) / k) * ((n * w : ℕ) : ℝ) + -(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_add hp_pos, Real.rpow_add hp_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (p : ℝ) ^ (-φ * ((k - 1) / k) * (((n + k_esc) * w : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by norm_num)
          have hα0_le : α₀ * (α_q + 1) ≤ gap2 / 8 := by
            have h1 : α₀ ≤ gap2 / (8 * (α_q + 1)) := min_le_right _ _
            have h2 := (le_div_iff₀ (by linarith : 0 < 8 * (α_q + 1))).mp h1; linarith
          have hη_le : η_cap * (α_q + 1) ≤ gap2 / 8 := by
            have h1 : η_cap ≤ gap2 / (8 * (α_q + 2)) := le_trans (min_le_right _ _) (min_le_left _ _)
            have h2 := (le_div_iff₀ (by linarith : 0 < 8 * (α_q + 2))).mp h1
            have h3 : η_cap * (α_q + 1) ≤ η_cap * (α_q + 2) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
            linarith
          rw [← hM_eq]; push_cast
          have hfac : 0 ≤ ((k - 1) / k) * (w : ℝ) := mul_nonneg hk_rat.le (Nat.cast_nonneg w)
          have hcore : (α₀ + η_cap) * (k_esc : ℝ) ≤ (gap2 / 4) * (n : ℝ) := by
            have h1 : (α₀ + η_cap) * (k_esc : ℝ) ≤ (α₀ + η_cap) * ((α_q + 1) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hk_esc_ub (by linarith)
            have h2 : (α₀ + η_cap) * (α_q + 1) ≤ gap2 / 4 := by linarith
            have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)
            linarith [show (α₀ + η_cap) * ((α_q + 1) * (n : ℝ)) = (α₀ + η_cap) * (α_q + 1) * (n : ℝ) by ring]
          have hA := mul_le_mul_of_nonneg_right hcore hfac
          have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hφ_le_τ (Nat.cast_nonneg (α := ℝ) n)) hfac
          have hC : 0 ≤ (gap2 / 8) * (n : ℝ) * (((k - 1) / k) * (w : ℝ)) := by positivity
          linarith [show α₀ * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) +
              -(τ + gap2 / 2) * ((k - 1) / k) * ((n : ℝ) * (w : ℝ)) +
              gap2 / 8 * ((k - 1) / k) * ((n : ℝ) * (w : ℝ)) +
              -(φ - η_cap) * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) -
              -φ * ((k - 1) / k) * (((n : ℝ) + (k_esc : ℝ)) * (w : ℝ)) =
              ((α₀ + η_cap) * (k_esc : ℝ) - gap2 / 4 * (n : ℝ)) * (((k - 1) / k) * (w : ℝ)) -
              (τ - φ) * (n : ℝ) * (((k - 1) / k) * (w : ℝ)) -
              (gap2 / 8) * (n : ℝ) * (((k - 1) / k) * (w : ℝ)) by ring]
  have hPiece2 : (p : ℝ) ^ (-δ * (M : ℝ) / k) * projPhi q p r L n hL k * projPhi q p r L k_esc hL k ≤
      (1 / 8 : ℝ) * projPhi q p r L (n + k_esc) hL k := by
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hPhi_n_ub (Real.rpow_nonneg hp_pos.le (-δ * (M : ℝ) / k))) hPhi_k_ub
      (projPhi_pos _ _ _ _ _ _ hk).le (by positivity)
    refine le_trans hprod (le_trans ?_ (mul_le_mul_of_nonneg_left hPhi_lb (by norm_num)))
    have h8C : 8 * C_η ^ 2 ≤ (p : ℝ) ^ ((δ * α_q / (2 * k)) * (w : ℝ) * (n : ℝ)) := by
      have h1 := hN_p2 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      simpa [mul_assoc] using h1
    have h8C' : C_η ^ 2 ≤ (1 / 8 : ℝ) * (p : ℝ) ^ ((δ * α_q / (2 * k)) * ((n * w : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h8C (by norm_num : (0 : ℝ) ≤ 1 / 8)
      refine le_trans (by linarith) (le_trans h1 (le_of_eq ?_)); congr 2; push_cast; ring
    calc (p : ℝ) ^ (-δ * (M : ℝ) / k) * (C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ))) *
            (C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)))
        = C_η ^ 2 * ((p : ℝ) ^ (-δ * (M : ℝ) / k) * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
            (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ))) := by ring
      _ ≤ ((1 / 8 : ℝ) * (p : ℝ) ^ ((δ * α_q / (2 * k)) * ((n * w : ℕ) : ℝ))) *
            ((p : ℝ) ^ (-δ * (M : ℝ) / k) * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
              (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right h8C' (by positivity)
      _ = (1 / 8 : ℝ) * (p : ℝ) ^ ((δ * α_q / (2 * k)) * ((n * w : ℕ) : ℝ) + -δ * (M : ℝ) / k +
            -(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ) + -(φ - η_cap) * ((k - 1) / k) * ((k_esc * w : ℕ) : ℝ)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_add hp_pos, Real.rpow_add hp_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (p : ℝ) ^ (-φ * ((k - 1) / k) * (((n + k_esc) * w : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by norm_num)
          have hη2 : η_cap * ((k - 1) / k) * (α_q + 2) ≤ δ * α_q / (4 * k) := by
            have h1 : η_cap ≤ δ * α_q / (4 * k * ((k - 1) / k) * (α_q + 2)) :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            have h2 := (le_div_iff₀ (by positivity : 0 < 4 * k * ((k - 1) / k) * (α_q + 2))).mp h1
            have h3 : η_cap * ((k - 1) / k) * (α_q + 2) * (4 * k) ≤ δ * α_q := by linarith
            exact (le_div_iff₀ (by positivity : 0 < 4 * k)).mpr h3
          rw [← hM_eq]; push_cast
          have hM_lb_n : δ * α_q / k * (n : ℝ) ≤ δ * (k_esc : ℝ) / k := by
            have := mul_le_mul_of_nonneg_left hk_esc (div_nonneg hδ0.le hk0.le)
            linarith [show δ / k * (α_q * (n : ℝ)) = δ * α_q / k * (n : ℝ) by ring,
                      show δ / k * (k_esc : ℝ) = δ * (k_esc : ℝ) / k by ring]
          have hsum_nk : (n : ℝ) + (k_esc : ℝ) ≤ (α_q + 2) * (n : ℝ) := by linarith
          have hη_tot : η_cap * ((k - 1) / k) * ((n : ℝ) + (k_esc : ℝ)) ≤ δ * α_q / (4 * k) * (n : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_nk (mul_nonneg hη_pos.le hk_rat.le)
            have h2 := mul_le_mul_of_nonneg_right hη2 (Nat.cast_nonneg (α := ℝ) n)
            linarith [show η_cap * ((k - 1) / k) * ((α_q + 2) * (n : ℝ)) = η_cap * ((k - 1) / k) * (α_q + 2) * (n : ℝ) by ring]
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
          have hA := mul_le_mul_of_nonneg_right hM_lb_n hw_nn
          have hB := mul_le_mul_of_nonneg_right hη_tot hw_nn
          have hC : 0 ≤ δ * α_q / (4 * k) * (n : ℝ) * (w : ℝ) := by positivity
          linarith [show δ * α_q / (2 * k) * ((n : ℝ) * (w : ℝ)) + -δ * ((k_esc : ℝ) * (w : ℝ)) / k +
              -(φ - η_cap) * ((k - 1) / k) * ((n : ℝ) * (w : ℝ)) +
              -(φ - η_cap) * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) -
              -φ * ((k - 1) / k) * (((n : ℝ) + (k_esc : ℝ)) * (w : ℝ)) =
              (δ * α_q / k * (n : ℝ) * (w : ℝ) - δ * (k_esc : ℝ) / k * (w : ℝ)) +
              (η_cap * ((k - 1) / k) * ((n : ℝ) + (k_esc : ℝ)) * (w : ℝ) - δ * α_q / (4 * k) * (n : ℝ) * (w : ℝ)) -
              δ * α_q / (4 * k) * (n : ℝ) * (w : ℝ) by ring]
  -- Bound Piece 3 (`Case B`)!
  set C_B : ℝ :=
    (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
    ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
    ((4 * ((Nat.log 2 (p ^ d) + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ^ R *
    (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
      ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k))
  set J_good : Finset (Fin R → Fin (d + 1)) :=
    Finset.univ.filter (fun j => α₁ * (M : ℝ) ≤ ((∑ s : Fin R, (d - (j s).1) : ℕ) : ℝ))
  have hCB_ub : C_B ≤ C_const_B * (p : ℝ) ^ ((3 * S_gain / 8) * (M : ℝ)) := by
    have hL'_pow : ((4 * ((Nat.log 2 (p ^ d) + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ^ R ≤
        (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_bound3 R
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
      refine le_trans h1 (le_of_eq ?_); dsimp only [M]; push_cast; congr 1; ring
    have hγ_pow : ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4) ≤ (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_
      have h1 : (M : ℝ) / (m : ℝ) * ((2 * p ^ d + 4 : ℕ) : ℝ) = ((2 * p ^ d + 4 : ℕ) : ℝ) / (m : ℝ) * (M : ℝ) := by ring
      rw [h1]; exact mul_le_mul_of_nonneg_right hm_bound (Nat.cast_nonneg M)
    -- Bound the `(1 / k)` and `((k - 1) / k)` powers by exponent `1` (since each base `≥ 1`!)
    have hterm1 : (16 * K ^ 2 / δ_last) ^ (1 / k) ≤ 16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2) := by
      have heq : 16 * K ^ 2 / δ_last = 16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2) := by
        dsimp only [δ_last]; rw [div_inv_eq_mul, mul_pow, pow_add]; ring
      rw [heq]
      have hge1 : 1 ≤ 16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2) := by
        have h1 : (1 : ℝ) ≤ (128 : ℝ) ^ (2 ^ m - 1) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ K ^ ((2 ^ m - 1) + 2) := one_le_pow₀ hK_ge1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
      conv_rhs => rw [← Real.rpow_one (16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2))]
      exact Real.rpow_le_rpow_of_exponent_le hge1 ((div_le_one hk0).mpr hk.le)
    have hterm2 : (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
          ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k)) ≤
        (128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
          K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
      have heq : 128 * K ^ 3 / δ_last ^ 2 = 128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * K ^ (2 * (2 ^ m - 1) + 3) := by
        have hδ2 : δ_last ^ 2 = ((128 : ℝ) ^ (2 * (2 ^ m - 1)) * K ^ (2 * (2 ^ m - 1)))⁻¹ := by
          dsimp only [δ_last]; rw [inv_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2, mul_pow]
        rw [hδ2, div_inv_eq_mul, pow_add]; ring
      have hbase_le : (128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
            ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4) ≤
          (128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
            K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hγ_pow (by positivity : 0 ≤ 128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * K ^ (2 * (2 ^ m - 1) + 3) * (12 : ℝ) ^ (p ^ d + 2))
        linarith [show 128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * K ^ (2 * (2 ^ m - 1) + 3) * (12 : ℝ) ^ (p ^ d + 2) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) =
            128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2) * K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) by ring]
      have hge1 : 1 ≤ (128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
          K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
            (one_le_pow₀ (by norm_num))
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hK_ge1))
          (Real.one_le_rpow hp_gt1.le (by positivity))
      refine le_trans (Real.rpow_le_rpow (by positivity) hbase_le hk_rat.le) ?_
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hge1 ((div_le_one hk0).mpr (by linarith)))
        (by rw [Real.rpow_one])
    have hK_tot_le : (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
          K ^ ((2 ^ m - 1) + 2) * K ^ (2 * (2 ^ m - 1) + 3) ≤
        4 * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
      have hK_comb : K ^ ((2 ^ m - 1) + 2) * K ^ (2 * (2 ^ m - 1) + 3) ≤
          (p : ℝ) ^ ((k * e_k * c_dyad + δ * e_k) * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) * (M : ℝ)) := by
        rw [← pow_add, add_comm ((2 ^ m - 1) + 2)]
        have h1 := pow_le_pow_left₀ (by linarith) hK_le ((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2))
        rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
        refine le_trans h1 (le_of_eq ?_); congr 1; ring
      have hL_le' : (4 * (L_dyad : ℝ)) ≤ 4 * (p : ℝ) ^ (c_dyad * (M : ℝ)) := by
        have := h4L_le; linarith [Real.rpow_pos_of_pos hp_pos (c_dyad * (M : ℝ))]
      calc (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * K ^ ((2 ^ m - 1) + 2) * K ^ (2 * (2 ^ m - 1) + 3)
          = (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * (K ^ ((2 ^ m - 1) + 2) * K ^ (2 * (2 ^ m - 1) + 3)) := by ring
        _ ≤ (4 * (p : ℝ) ^ (c_dyad * (M : ℝ))) * (p : ℝ) ^ (δ * (M : ℝ) / k) *
              (p : ℝ) ^ ((k * e_k * c_dyad + δ * e_k) * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) * (M : ℝ)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hL_le' (Real.rpow_nonneg hp_pos.le _)) hK_comb (by positivity) (by positivity)
        _ = 4 * (p : ℝ) ^ ((c_dyad + δ / k + (k * e_k * c_dyad + δ * e_k) *
              (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ)) * (M : ℝ)) := by
            rw [mul_assoc 4, ← Real.rpow_add hp_pos, mul_assoc 4, ← Real.rpow_add hp_pos]; congr 2; ring
        _ ≤ 4 * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by norm_num)
            have hcd_le : c_dyad ≤ S_gain / (32 * k * e_k * exp_B) := min_le_right _ _
            have hcd_mul := (le_div_iff₀ (by positivity : 0 < 32 * k * e_k * exp_B)).mp hcd_le
            have hke_ge1 : 1 ≤ k * e_k := one_le_mul_of_one_le_of_one_le hk.le hek_ge1
            have hc_sum : c_dyad + k * e_k * c_dyad * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) ≤
                k * e_k * c_dyad * exp_B := by
              have h1 : c_dyad ≤ k * e_k * c_dyad := le_mul_of_one_le_left hc_dyad_pos.le hke_ge1
              have heq : k * e_k * c_dyad * exp_B =
                  k * e_k * c_dyad * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) + k * e_k * c_dyad := by
                dsimp only [exp_B]; push_cast; ring
              linarith
            have hδ_sum : δ / k + δ * e_k * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) ≤
                δ * e_k * exp_B := by
              have hδk : δ / k ≤ δ * e_k := by
                have h1 : δ / k ≤ δ := div_le_self hδ0.le hk.le
                have h2 : δ ≤ δ * e_k := le_mul_of_one_le_right hδ0.le hek_ge1
                linarith
              have heq : δ * e_k * exp_B =
                  δ * e_k * (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) + δ * e_k := by
                dsimp only [exp_B]; push_cast; ring
              linarith
            have htot_c : c_dyad + δ / k + (k * e_k * c_dyad + δ * e_k) *
                (((2 * (2 ^ m - 1) + 3) + ((2 ^ m - 1) + 2) : ℕ) : ℝ) ≤ S_gain / 8 := by linarith
            exact mul_le_mul_of_nonneg_right htot_c (Nat.cast_nonneg M)
    dsimp only [C_B]
    have hstep1 : (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * ((16 * K ^ 2 / δ_last) ^ (1 / k)) *
          ((4 * ((Nat.log 2 (p ^ d) + 1) * (Nat.log 2 (p ^ d) + 1)) : ℕ) : ℝ) ^ R *
          (((128 * K ^ 3 / δ_last ^ 2) * (12 : ℝ) ^ (p ^ d + 2) *
            ((p : ℝ) ^ ((M : ℝ) / (m : ℝ))) ^ (2 * p ^ d + 4)) ^ ((k - 1) / k)) ≤
        (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * (16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2)) *
          (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) *
          ((128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
            K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ))) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hterm1 (by positivity)) hL'_pow (by positivity) (by positivity))
        hterm2 (by positivity) (by positivity)
    refine le_trans hstep1 ?_
    have hrearr : (4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * (16 * (128 : ℝ) ^ (2 ^ m - 1) * K ^ ((2 ^ m - 1) + 2)) *
          (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) *
          ((128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
            K ^ (2 * (2 ^ m - 1) + 3) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ))) =
        (16 * (128 : ℝ) ^ (2 ^ m - 1)) * (128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2)) *
          ((4 * (L_dyad : ℝ)) * (p : ℝ) ^ (δ * (M : ℝ) / k) * K ^ ((2 ^ m - 1) + 2) * K ^ (2 * (2 ^ m - 1) + 3)) *
          ((p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ))) := by ring
    rw [hrearr]
    have hstep2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK_tot_le
        (by positivity : 0 ≤ (16 * (128 : ℝ) ^ (2 ^ m - 1)) * (128 * (128 : ℝ) ^ (2 * (2 ^ m - 1)) * (12 : ℝ) ^ (p ^ d + 2))))
      (by positivity : 0 ≤ (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)))
    refine le_trans hstep2 (le_of_eq ?_)
    dsimp only [C_const_B]
    have hp_m : (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) * ((p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ))) =
        (p : ℝ) ^ ((3 * S_gain / 8) * (M : ℝ)) := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
    rw [← hp_m]; ring
  have hJsum_ub : ∑ j ∈ J_good, ∏ s : Fin R,
      (projPhi q p r L ((j s).1 / w) hL k * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) ≤
      (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ)) := by
    have hterm_j : ∀ j ∈ J_good,
        ∏ s : Fin R, (projPhi q p r L ((j s).1 / w) hL k * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) ≤
          (C_φ * (p : ℝ) ^ w) ^ R * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ)) := by
      intro j hj
      have hj_drop : α₁ * (M : ℝ) ≤ ((∑ s : Fin R, (d - (j s).1) : ℕ) : ℝ) := (Finset.mem_filter.mp hj).2
      have hfac : ∀ s : Fin R,
          projPhi q p r L ((j s).1 / w) hL k * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) ≤
            (C_φ * (p : ℝ) ^ w) * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (d : ℝ) - (1 - φ) * ((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) := by
        intro s
        have h1 := hC_φ_ub ((j s).1 / w)
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))
        refine le_trans hmul ?_
        have hrew : C_φ * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * ((((j s).1 / w) * w : ℕ) : ℝ)) *
              (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) =
            C_φ * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * ((((j s).1 / w) * w : ℕ) : ℝ) +
              -((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hp_pos]
        rw [hrew, mul_assoc C_φ, ← Real.rpow_natCast (p : ℝ) w, ← Real.rpow_add hp_pos]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by linarith)
        have hdiv_lb : ((j s).1 : ℝ) - (w : ℝ) ≤ ((((j s).1 / w) * w : ℕ) : ℝ) := by
          have hlt : (j s).1 < ((j s).1 / w) * w + w := Nat.lt_div_mul_add hw_pos
          have hltR : ((j s).1 : ℝ) < ((((j s).1 / w) * w : ℕ) : ℝ) + (w : ℝ) := by
            exact_mod_cast hlt
          linarith
        have hj_le_d : (j s).1 ≤ d := Nat.le_of_lt_succ (j s).2
        have hsub_cast : ((d - (j s).1 : ℕ) : ℝ) = (d : ℝ) - ((j s).1 : ℝ) := Nat.cast_sub hj_le_d
        have hφ_le1 : φ * ((k - 1) / k) ≤ 1 :=
          le_trans (mul_le_of_le_one_right hφ_nn ((div_le_one hk0).mpr (by linarith))) (by linarith)
        have hε_pos_drop : 0 ≤ ε_φ * ((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ) := by positivity
        have hdiv_le_j : ((((j s).1 / w) * w : ℕ) : ℝ) ≤ ((j s).1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self (j s).1 w
        have hA := mul_le_mul_of_nonneg_left hdiv_lb (mul_nonneg hφ_nn hk_rat.le)
        have hB := mul_le_mul_of_nonneg_left hdiv_le_j (mul_nonneg hε_φ_pos.le hk_rat.le)
        have hC := mul_le_mul_of_nonneg_right hφ_le1 (Nat.cast_nonneg (α := ℝ) w)
        rw [hsub_cast] at hε_pos_drop ⊢
        linarith [show -(φ - ε_φ) * ((k - 1) / k) * ((((j s).1 / w) * w : ℕ) : ℝ) =
            -(φ * ((k - 1) / k) * ((((j s).1 / w) * w : ℕ) : ℝ)) +
            ε_φ * ((k - 1) / k) * ((((j s).1 / w) * w : ℕ) : ℝ) by ring,
          show φ * ((k - 1) / k) * (((j s).1 : ℝ) - (w : ℝ)) =
            φ * ((k - 1) / k) * ((j s).1 : ℝ) - φ * ((k - 1) / k) * (w : ℝ) by ring,
          show 1 * (w : ℝ) = (w : ℝ) by ring,
          show -(φ - ε_φ) * ((k - 1) / k) * (d : ℝ) - (1 - φ) * ((k - 1) / k) * ((d : ℝ) - ((j s).1 : ℝ)) =
            -φ * ((k - 1) / k) * ((j s).1 : ℝ) + ε_φ * ((k - 1) / k) * ((j s).1 : ℝ) +
            ε_φ * ((k - 1) / k) * ((d : ℝ) - ((j s).1 : ℝ)) - ((k - 1) / k) * ((d : ℝ) - ((j s).1 : ℝ)) by ring]
      calc ∏ s : Fin R, (projPhi q p r L ((j s).1 / w) hL k * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ)))
          ≤ ∏ s : Fin R, ((C_φ * (p : ℝ) ^ w) * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (d : ℝ) - (1 - φ) * ((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) :=
            finset_prod_le_prod_of_nonneg (fun s _ => mul_nonneg (projPhi_pos _ _ _ _ _ _ hk).le (Real.rpow_nonneg hp_pos.le _)) (fun s _ => hfac s)
        _ = (C_φ * (p : ℝ) ^ w) ^ R * (p : ℝ) ^ (∑ s : Fin R, (-(φ - ε_φ) * ((k - 1) / k) * (d : ℝ) - (1 - φ) * ((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; exact (Real.rpow_sum_of_pos hp_pos _ _).symm
        _ ≤ (C_φ * (p : ℝ) ^ w) ^ R * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by positivity)
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum]
            have hsum_cast : ∑ s : Fin R, ((d - (j s).1 : ℕ) : ℝ) = ((∑ s : Fin R, (d - (j s).1) : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
            rw [hsum_cast]
            have hdrop_mul := mul_le_mul_of_nonneg_left hj_drop (mul_nonneg h1_sub_φ.le hk_rat.le)
            have hM_eq_Rd : (R : ℝ) * (-(φ - ε_φ) * ((k - 1) / k) * (d : ℝ)) = -(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) := by
              dsimp only [M]; push_cast; ring
            have hSg_eq : (1 - φ) * ((k - 1) / k) * (α₁ * (M : ℝ)) = S_gain * (M : ℝ) := by
              dsimp only [S_gain]; ring
            linarith
    have hcard_J : (J_good.card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ R := by
      have h1 : J_good.card ≤ Fintype.card (Fin R → Fin (d + 1)) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      exact_mod_cast h1
    calc ∑ j ∈ J_good, ∏ s : Fin R, _
        ≤ ∑ _j ∈ J_good, ((C_φ * (p : ℝ) ^ w) ^ R * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ))) :=
          Finset.sum_le_sum hterm_j
      _ = (J_good.card : ℝ) * ((C_φ * (p : ℝ) ^ w) ^ R * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((d + 1 : ℕ) : ℝ) * (C_φ * (p : ℝ) ^ w)) ^ R * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ)) := by
          rw [mul_pow (((d + 1 : ℕ) : ℝ)) (C_φ * (p : ℝ) ^ w) R, mul_assoc (((d + 1 : ℕ) : ℝ) ^ R)]
          exact mul_le_mul_of_nonneg_right hcard_J
            (mul_nonneg (pow_nonneg (mul_nonneg (by linarith : 0 ≤ C_φ) (pow_nonneg hp_pos.le w)) R)
              (Real.rpow_nonneg hp_pos.le _))
      _ ≤ (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) * (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - S_gain * (M : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp_pos.le _)
          have h1 := pow_le_pow_left₀ (by positivity) hd_bound1 R
          rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le] at h1
          refine le_trans h1 (le_of_eq ?_); dsimp only [M]; push_cast; congr 1; ring
      _ = (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; ring
  have hPiece3 : C_B * projPhi q p r L n hL k *
      ∑ j ∈ J_good, ∏ s : Fin R,
        (projPhi q p r L ((j s).1 / w) hL k * (p : ℝ) ^ (-((k - 1) / k) * ((d - (j s).1 : ℕ) : ℝ))) ≤
      (1 / 8 : ℝ) * projPhi q p r L (n + k_esc) hL k := by
    have hprod := mul_le_mul (mul_le_mul hCB_ub hPhi_n_ub (projPhi_pos _ _ _ _ _ _ hk).le (by positivity))
      hJsum_ub (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun s _ => mul_nonneg (projPhi_pos _ _ _ _ _ _ hk).le (Real.rpow_nonneg hp_pos.le _))
      (by positivity)
    refine le_trans hprod (le_trans ?_ (mul_le_mul_of_nonneg_left hPhi_lb (by norm_num)))
    have h8C : 8 * C_η * C_const_B ≤ (p : ℝ) ^ ((S_gain * α_q / 8) * (w : ℝ) * (n : ℝ)) := by
      have h1 := hN_p3 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
      have h2 : 8 * C_η * C_const_B ≤ 8 * C_η ^ 2 * C_const_B := by
        have hC_sq : C_η ≤ C_η ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hC_η_ge1
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_sq (by norm_num)) (by linarith)
      exact le_trans h2 (by simpa [mul_assoc] using h1)
    have h8C' : C_const_B * C_η ≤ (1 / 8 : ℝ) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ)) := by
      have h1 : (S_gain * α_q / 8) * (w : ℝ) * (n : ℝ) ≤ (S_gain / 8) * (M : ℝ) := by
        rw [← hM_eq, Nat.cast_mul k_esc w]
        have h := mul_le_mul_of_nonneg_left hk_esc (by positivity : 0 ≤ (S_gain / 8) * (w : ℝ))
        linarith [show (S_gain * α_q / 8) * (w : ℝ) * (n : ℝ) = (S_gain / 8) * (w : ℝ) * (α_q * (n : ℝ)) by ring,
                  show (S_gain / 8) * ((k_esc : ℝ) * (w : ℝ)) = (S_gain / 8) * (w : ℝ) * (k_esc : ℝ) by ring]
      have h2 := le_trans h8C (Real.rpow_le_rpow_of_exponent_le hp_gt1.le h1)
      linarith
    calc C_const_B * (p : ℝ) ^ ((3 * S_gain / 8) * (M : ℝ)) *
            (C_η * (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ))) *
            (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ))
        = (C_const_B * C_η) * ((p : ℝ) ^ ((3 * S_gain / 8) * (M : ℝ)) *
            (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
            (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ))) := by ring
      _ ≤ ((1 / 8 : ℝ) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ))) *
            ((p : ℝ) ^ ((3 * S_gain / 8) * (M : ℝ)) *
              (p : ℝ) ^ (-(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ)) *
              (p : ℝ) ^ (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right h8C' (by positivity)
      _ = (1 / 8 : ℝ) * (p : ℝ) ^ ((S_gain / 8) * (M : ℝ) + (3 * S_gain / 8) * (M : ℝ) +
            -(φ - η_cap) * ((k - 1) / k) * ((n * w : ℕ) : ℝ) +
            (-(φ - ε_φ) * ((k - 1) / k) * (M : ℝ) - (7 * S_gain / 8) * (M : ℝ))) := by
          rw [Real.rpow_add hp_pos, Real.rpow_add hp_pos, Real.rpow_add hp_pos]; ring
      _ ≤ (1 / 8 : ℝ) * (p : ℝ) ^ (-φ * ((k - 1) / k) * (((n + k_esc) * w : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp_gt1.le ?_) (by norm_num)
          have hε_eq : ε_φ * ((k - 1) / k) = S_gain / 8 := by
            dsimp only [ε_φ]; field_simp [hk_rat.ne']
          have hη_B : η_cap * ((k - 1) / k) * (n : ℝ) ≤ (S_gain / 16) * (k_esc : ℝ) := by
            have h1 : η_cap ≤ S_gain * α_q / (16 * ((k - 1) / k) * (α_q + 2)) :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
            have h2 := (le_div_iff₀ (by positivity : 0 < 16 * ((k - 1) / k) * (α_q + 2))).mp h1
            have h3 : η_cap * ((k - 1) / k) ≤ S_gain * α_q / 16 := by
              have h_gt1 : (1 : ℝ) ≤ α_q + 2 := by linarith
              have h4 : η_cap * (16 * ((k - 1) / k)) ≤ η_cap * (16 * ((k - 1) / k) * (α_q + 2)) := by
                have h4' := le_mul_of_one_le_right (by positivity : 0 ≤ η_cap * (16 * ((k - 1) / k))) h_gt1
                linarith [show η_cap * (16 * ((k - 1) / k)) * (α_q + 2) = η_cap * (16 * ((k - 1) / k) * (α_q + 2)) by ring]
              linarith
            have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) n)
            have h5 := mul_le_mul_of_nonneg_left hk_esc (by positivity : 0 ≤ S_gain / 16)
            linarith [show S_gain * α_q / 16 * (n : ℝ) = S_gain / 16 * (α_q * (n : ℝ)) by ring]
          rw [← hM_eq]; push_cast
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
          have hA := mul_le_mul_of_nonneg_right hη_B hw_nn
          have hB : 0 ≤ S_gain * ((k_esc : ℝ) * (w : ℝ)) := mul_nonneg hS_gain_pos.le (mul_nonneg (Nat.cast_nonneg _) hw_nn)
          have hE_M : ε_φ * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) = (S_gain / 8) * ((k_esc : ℝ) * (w : ℝ)) := by
            rw [hε_eq]
          linarith [show S_gain / 8 * ((k_esc : ℝ) * (w : ℝ)) + 3 * S_gain / 8 * ((k_esc : ℝ) * (w : ℝ)) +
              -(φ - η_cap) * ((k - 1) / k) * ((n : ℝ) * (w : ℝ)) +
              (-(φ - ε_φ) * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) - 7 * S_gain / 8 * ((k_esc : ℝ) * (w : ℝ))) -
              -φ * ((k - 1) / k) * (((n : ℝ) + (k_esc : ℝ)) * (w : ℝ)) =
              (η_cap * ((k - 1) / k) * (n : ℝ) * (w : ℝ) - S_gain / 16 * (k_esc : ℝ) * (w : ℝ)) +
              (ε_φ * ((k - 1) / k) * ((k_esc : ℝ) * (w : ℝ)) - S_gain / 8 * ((k_esc : ℝ) * (w : ℝ))) -
              (3 / 16 : ℝ) * (S_gain * ((k_esc : ℝ) * (w : ℝ))) by ring]
  -- Final contradiction: `projPhi (n + k_esc) ≤ (1 / 2) * projPhi (n + k_esc)`!
  linarith

/-! ### Subsection 3.7: Crown Jewel All-Odd-`q` Exact `L^k`-Dimension & Headline Corollaries -/

/-- **CROWN JEWEL (`theorem_exact_syracuse_Lk_dimension_all_odd`):**
For **EVERY** odd natural number `q ≥ 3` (prime, prime power, **AND composite** — zero exceptions,
zero Tao Prop. 1.14, zero custom axioms!) and **EVERY** real `k > 1`:
`lim_{m → ∞} -Real.log (momentZ q m k) / ((k - 1) * m * Real.log q) = min 1 (Real.log (2 ^ k - 1) / ((k - 1) * Real.log q))`. -/
theorem theorem_exact_syracuse_Lk_dimension_all_odd {q : ℕ} [NeZero q]
    (hq_odd : Odd q) (hq3 : 3 ≤ q) {k : ℝ} (hk : 1 < k) :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (momentZ q m k) / ((k - 1) * (m : ℝ) * Real.log (q : ℝ)))
      Filter.atTop
      (nhds (min 1 (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ))))) := by
  have hq_ne0 : q ≠ 0 := by omega
  have hpf_ne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set p := q.primeFactors.max' hpf_ne
  have hp_mem : p ∈ q.primeFactors := Finset.max'_mem q.primeFactors hpf_ne
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hq_odd.of_dvd_nat hp_dvd
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  set r := multiplicity p q
  have hr : 1 ≤ r := one_le_multiplicity_of_dvd hq_ne0 hp_dvd
  have hdiv : p ^ r ∣ q := pow_multiplicity_dvd p q
  set u := q / p ^ r
  have hq_eq : q = u * p ^ r := (Nat.div_mul_cancel hdiv).symm
  have hcop : Nat.Coprime u p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr fun hpu => ?_
    obtain ⟨c, hc⟩ := hpu
    have hdvd1 : p ^ (r + 1) ∣ q := ⟨c, by rw [hq_eq, hc, pow_succ]; ring⟩
    have hle : r + 1 ≤ r := (multiplicity_dvd_iff_le hq_ne0).mp hdvd1
    omega
  by_cases hu1 : u = 1
  · -- Case 1: `q = p ^ r` is a prime power — `projMomentZ q p r m hdiv k = momentZ q m k`!
    have hq_pr : p ^ r = q := by rw [hq_eq, hu1, one_mul]
    have hproj := theorem_proj_syracuse_Lk_dimension hq_eq hq_odd hp hp_odd hcop hr hdiv hk
    rw [hq_pr] at hproj
    refine hproj.congr fun m => ?_
    have hmom_eq : projMomentZ q p r m hdiv k = momentZ q m k := by
      rw [projMomentZ_eq_lkSum, momentZ_eq_lkSum]
      let e : ZMod (q ^ m) ≃+* ZMod ((p ^ r) ^ m) := zmodRingEquivOfEq (congrArg (· ^ m) hq_pr.symm)
      have hdist : projSyrDist q p r m hdiv = mapDist e (syrDist q m) := by
        unfold projSyrDist
        refine congrArg (fun f => mapDist f (syrDist q m)) (funext fun x => ?_)
        conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
      rw [hdist]
      exact lkSum_mapDist_equiv e.toEquiv k _
    rw [hmom_eq]
  · -- Case 2: `q` is composite (`u > 1`) — `p = p_max(q) ≥ 5 > 4`, sandwich via `corollary_Lk_prime_projection_inequality`!
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (pow_pos hp.pos r)
    have hu_gt1 : 1 < u := by omega
    set p₁ := u.minFac
    have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
    have hp₁_dvd_u : p₁ ∣ u := Nat.minFac_dvd u
    have hp₁_dvd_q : p₁ ∣ q := dvd_trans hp₁_dvd_u ⟨p ^ r, hq_eq⟩
    have hp₁_mem : p₁ ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁, hp₁_dvd_q, hq_ne0⟩
    have hp₁_le : p₁ ≤ p := Finset.le_max' q.primeFactors p₁ hp₁_mem
    have hp₁_ne : p₁ ≠ p := by
      intro heq; rw [heq] at hp₁_dvd_u
      have hdvd_gcd : p ∣ Nat.gcd u p := Nat.dvd_gcd hp₁_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at hdvd_gcd
      exact absurd (Nat.le_of_dvd one_pos hdvd_gcd) (by have := hp.two_le; omega)
    have hp₁_odd : Odd p₁ := hq_odd.of_dvd_nat hp₁_dvd_q
    have hp₁_ge3 : 3 ≤ p₁ := by have h2 := hp₁.two_le; obtain ⟨t, ht⟩ := hp₁_odd; omega
    have hp_ge5 : 5 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; omega
    have hpr_ge5 : 5 ≤ p ^ r :=
      calc 5 ≤ p := hp_ge5
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
    have hq_ge5 : 5 ≤ q := le_trans hpr_ge5 (Nat.le_of_dvd (by omega) hdiv)
    have hlogpr_pos : 0 < Real.log ((p ^ r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p ^ r))
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hk1 : 0 < k - 1 := by linarith
    have h2k_pos : 0 < (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ k := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have h4_lt : (2 : ℝ) ^ k - 1 < (4 : ℝ) ^ (k - 1) := by
      have hpos := lemma_four_pow_sub_two_pow_pos k hk; linarith
    have hpr_lt : (2 : ℝ) ^ k - 1 < ((p ^ r : ℕ) : ℝ) ^ (k - 1) :=
      lt_trans h4_lt (Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 4 < p ^ r)) hk1)
    have hq_lt : (2 : ℝ) ^ k - 1 < (q : ℝ) ^ (k - 1) :=
      lt_trans h4_lt (Real.rpow_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 4 < q)) hk1)
    have hmin_pr : min (1 : ℝ) (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))) =
        Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ)) := by
      refine min_eq_right ((div_le_one (mul_pos hk1 hlogpr_pos)).mpr ?_)
      have hlog := Real.log_le_log h2k_pos hpr_lt.le
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < p ^ r))] at hlog
    have hmin_q : min (1 : ℝ) (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ))) =
        Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ)) := by
      refine min_eq_right ((div_le_one (mul_pos hk1 hlogq_pos)).mpr ?_)
      have hlog := Real.log_le_log h2k_pos hq_lt.le
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < q))] at hlog
    rw [hmin_q]
    have hproj_tend := theorem_proj_syracuse_Lk_dimension hq_eq hq_odd hp hp_odd hcop hr hdiv hk
    rw [hmin_pr] at hproj_tend
    have hscaled : Filter.Tendsto
        (fun m : ℕ => (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
          (-Real.log (projMomentZ q p r m hdiv k) / ((k - 1) * (m : ℝ) * Real.log ((p ^ r : ℕ) : ℝ))))
        Filter.atTop
        (nhds ((Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
          (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))))) :=
      hproj_tend.const_mul (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ))
    have hlim_eq : (Real.log ((p ^ r : ℕ) : ℝ) / Real.log (q : ℝ)) *
        (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log ((p ^ r : ℕ) : ℝ))) =
        Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ)) := by
      field_simp [hlogpr_pos.ne', hlogq_pos.ne', hk1.ne']
    rw [hlim_eq] at hscaled
    have hlo_tend : Filter.Tendsto
        (fun m : ℕ => -Real.log (projMomentZ q p r m hdiv k) / ((k - 1) * (m : ℝ) * Real.log (q : ℝ)))
        Filter.atTop (nhds (Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ)))) := by
      refine hscaled.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne, hlogpr_pos.ne', hlogq_pos.ne', hk1.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hden_pos : 0 < (k - 1) * (m : ℝ) * Real.log (q : ℝ) := mul_pos (mul_pos hk1 hm_pos) hlogq_pos
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hmom_pos : 0 < momentZ q m k :=
        lt_of_lt_of_le (inv_pos.mpr (pow_pos h2k_pos m)) (le_trans (le_max_right _ _) (momentZ_ge_max (q := q) (m := m) hk))
      have hproj_ge : momentZ q m k ≤ projMomentZ q p r m hdiv k :=
        corollary_Lk_prime_projection_inequality hq_odd hq3 hdiv hm hk
      linarith [Real.log_le_log hmom_pos hproj_ge]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hden_pos : 0 < (k - 1) * (m : ℝ) * Real.log (q : ℝ) := mul_pos (mul_pos hk1 hm_pos) hlogq_pos
      have hge := le_trans (le_max_right _ _) (momentZ_ge_max (q := q) (m := m) hk)
      have hlog := Real.log_le_log (inv_pos.mpr (pow_pos h2k_pos m)) hge
      rw [Real.log_inv, Real.log_pow] at hlog
      rw [div_le_iff₀ hden_pos]
      have hrew : Real.log ((2 : ℝ) ^ k - 1) / ((k - 1) * Real.log (q : ℝ)) * ((k - 1) * (m : ℝ) * Real.log (q : ℝ)) =
          (m : ℝ) * Real.log ((2 : ℝ) ^ k - 1) := by field_simp [hk1.ne', hlogq_pos.ne']
      rw [hrew]; linarith

/-- **Headline Corollary 1 (`corollary_collatz_3adic_D2_eq_one`):**
At `q = 3, k = 2`, `-Real.log (momentZ 3 m 2) / (m * Real.log 3) → 1`
(100% UNCONDITIONAL, ZERO Tao Prop. 1.14, ZERO custom axioms!). -/
theorem corollary_collatz_3adic_D2_eq_one :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (momentZ 3 m 2) / ((m : ℝ) * Real.log 3))
      Filter.atTop (nhds 1) := by
  have h := theorem_exact_syracuse_Lk_dimension_all_odd (q := 3) (k := 2) ⟨1, by decide⟩ (by decide) (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmin : min (1 : ℝ) (Real.log ((2 : ℝ) ^ (2 : ℝ) - 1) / ((2 - 1) * Real.log ((3 : ℕ) : ℝ))) = 1 := by
    have h2 : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
    rw [h2, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_self hlog3.ne', min_self]
  rw [hmin] at h
  refine h.congr fun m => ?_
  rw [Nat.cast_ofNat]; ring

/-- **Headline Corollary 2 (`corollary_collatz_3adic_D3`):**
At `q = 3, k = 3`, `-Real.log (momentZ 3 m 3) / (2 * m * Real.log 3) → Real.log 7 / (2 * Real.log 3)`. -/
theorem corollary_collatz_3adic_D3 :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (momentZ 3 m 3) / (2 * (m : ℝ) * Real.log 3))
      Filter.atTop (nhds (Real.log 7 / (2 * Real.log 3))) := by
  have h := theorem_exact_syracuse_Lk_dimension_all_odd (q := 3) (k := 3) ⟨1, by decide⟩ (by decide) (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmin : min (1 : ℝ) (Real.log ((2 : ℝ) ^ (3 : ℝ) - 1) / ((3 - 1) * Real.log ((3 : ℕ) : ℝ))) =
      Real.log 7 / (2 * Real.log 3) := by
    have h2 : (2 : ℝ) ^ (3 : ℝ) - 1 = 7 := by norm_num
    rw [h2, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num]
    refine min_eq_right ((div_le_one (by positivity)).mpr ?_)
    have h79 : Real.log 7 ≤ Real.log ((3 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at h79
  rw [hmin] at h
  refine h.congr fun m => ?_
  rw [Nat.cast_ofNat]; ring

/-- **Headline Corollary 3 (`corollary_syracuse_5adic_D2`):**
At `q = 5, k = 2`, `-Real.log (momentZ 5 m 2) / (m * Real.log 5) → Real.log 3 / Real.log 5`. -/
theorem corollary_syracuse_5adic_D2 :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (momentZ 5 m 2) / ((m : ℝ) * Real.log 5))
      Filter.atTop (nhds (Real.log 3 / Real.log 5)) := by
  have h := theorem_exact_syracuse_Lk_dimension_all_odd (q := 5) (k := 2) ⟨2, by decide⟩ (by decide) (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hmin : min (1 : ℝ) (Real.log ((2 : ℝ) ^ (2 : ℝ) - 1) / ((2 - 1) * Real.log ((5 : ℕ) : ℝ))) =
      Real.log 3 / Real.log 5 := by
    have h2 : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
    rw [h2, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    exact min_eq_right ((div_le_one hlog5).mpr (Real.log_le_log (by norm_num) (by norm_num)))
  rw [hmin] at h
  refine h.congr fun m => ?_
  rw [Nat.cast_ofNat]; ring

/-- **Headline Corollary 4 (`corollary_syracuse_15adic_D2`):**
At the minimal composite odd modulus `q = 15 = 3 * 5`, `k = 2`,
`-Real.log (momentZ 15 m 2) / (m * Real.log 15) → Real.log 3 / Real.log 15`. -/
theorem corollary_syracuse_15adic_D2 :
    Filter.Tendsto
      (fun m : ℕ => -Real.log (momentZ 15 m 2) / ((m : ℝ) * Real.log 15))
      Filter.atTop (nhds (Real.log 3 / Real.log 15)) := by
  have h := theorem_exact_syracuse_Lk_dimension_all_odd (q := 15) (k := 2) ⟨7, by decide⟩ (by decide) (by norm_num)
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hmin : min (1 : ℝ) (Real.log ((2 : ℝ) ^ (2 : ℝ) - 1) / ((2 - 1) * Real.log ((15 : ℕ) : ℝ))) =
      Real.log 3 / Real.log 15 := by
    have h2 : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
    rw [h2, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    exact min_eq_right ((div_le_one hlog15).mpr (Real.log_le_log (by norm_num) (by norm_num)))
  rw [hmin] at h
  refine h.congr fun m => ?_
  rw [Nat.cast_ofNat]; ring

end Collatz.Wave249.AllOddQSyracuseLkDimension

-- Axiom audit on ALL headline public theorems (strictly within `[propext, Classical.choice, Quot.sound]`)
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_unit_step_saturation
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_ruzsa_triangle
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_petridis_ruzsa
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.theorem_asymmetric_bsg_plunnecke
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_uniform_scale_j_young_ceiling
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_projPhi_submultiplicative
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_momentZ_submultiplicative
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_proj_momentZ_submultiplicative
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.lemma_bottom_up_regularization_backward_induction
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.theorem_proj_syracuse_Lk_dimension
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.theorem_exact_syracuse_Lk_dimension_all_odd
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.corollary_collatz_3adic_D2_eq_one
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.corollary_collatz_3adic_D3
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.corollary_syracuse_5adic_D2
#print axioms Collatz.Wave249.AllOddQSyracuseLkDimension.corollary_syracuse_15adic_D2
