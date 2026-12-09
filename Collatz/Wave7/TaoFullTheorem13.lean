import Collatz.Wave6.TaoFineScaleAndMeetings
import Collatz.Theory.KrasikovLagariasAndDensity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.OrderClosed

/-! # Tao’s logarithmic-density theorem and integer bank meetings

The public endpoints are `Collatz.Wave7.Tao.tao_prop_1_9`, `tao_prop_1_11` and
`tao_theorem_1_3` in that namespace. The height and stopped-residue inequalities
appear before the attributed first-passage replay. -/

namespace Collatz.Wave7.Tao
open Collatz.Theory Filter Finset
open scoped BigOperators Topology

/-- Positive starts whose ordinary Collatz orbit visits the moving target. -/
def collatzHits (f : ℕ → ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ j, Collatz.iter j n ≤ f n}

/-- Exceptional odd starts for a constant Syracuse target. -/
def oddSyrMiss (B : ℕ) : Set ℕ :=
  {n | n % 2 = 1 ∧ ∀ j, B < syrIter j n}

private def rawMiss (B : ℕ) : Set ℕ := {n | ∀ j, B < Collatz.iter j n}

private theorem harmonicSum_mono {s t : Finset ℕ} (h : s ⊆ t) :
    (∑ n ∈ s, (n : ℝ)⁻¹) ≤ ∑ n ∈ t, (n : ℝ)⁻¹ :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ by positivity)

/-- Lifting odd starts to all positive starts costs at most a factor of two
in reciprocal weight, uniformly in both the cutoff and the target. -/
theorem logSum_collatzMiss_le_twice (B X : ℕ) :
    logSum {n | ∀ j, B < Collatz.iter j n} X ≤ 2 * logSum (oddSyrMiss B) X := by
  classical
  let S := (Ioc 0 X).filter (· ∈ rawMiss B)
  have oddSub : S.filter (fun n ↦ n % 2 = 1) ⊆
      (Ioc 0 X).filter (· ∈ oddSyrMiss B) := by
    intro n hn
    obtain ⟨⟨hI, hm⟩, ho⟩ := (show (n ∈ Ioc 0 X ∧ n ∈ rawMiss B) ∧ n % 2 = 1 by
      simpa only [S, mem_filter] using hn)
    exact mem_filter.mpr ⟨hI, ho, fun j ↦ by rw [syrIter_eq_iter j n ho]; exact hm _⟩
  have evenSub : S.filter (fun n ↦ ¬ n % 2 = 1) ⊆ S.image (fun t ↦ 2 * t) := by
    intro n hn
    obtain ⟨⟨⟨hpos,hX⟩, hm⟩, he⟩ :=
      (show ((0 < n ∧ n ≤ X) ∧ n ∈ rawMiss B) ∧ ¬ n % 2 = 1 by
        simpa only [S, mem_filter, mem_Ioc] using hn)
    have hn₂ : Collatz.step n = n/2 := by simp [Collatz.step, show n%2 = 0 by omega]
    refine mem_image.mpr ⟨n/2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    intro j
    simpa only [Collatz.iter, hn₂] using hm (j+1)
  have hscale : (∑ n ∈ S.image (fun t : ℕ ↦ (2 * t : ℕ)), (n : ℝ)⁻¹) =
      (1/2 : ℝ) * ∑ n ∈ S, (n : ℝ)⁻¹ := by
    rw [sum_image (fun a _ b _ h ↦ by omega), mul_sum]
    simp [mul_inv_rev, mul_comm]
  have ho := harmonicSum_mono oddSub
  have he := (harmonicSum_mono evenSub).trans_eq hscale
  have hsplit := sum_filter_add_sum_filter_not S (fun n ↦ n % 2 = 1) (fun n ↦ (n : ℝ)⁻¹)
  change (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 2 * ∑ n ∈ (Ioc 0 X).filter (· ∈ oddSyrMiss B), (n : ℝ)⁻¹
  linarith

private theorem movingMiss_bound (f : ℕ → ℕ) (N B X : ℕ) (hN : ∀ n ≥ N, B ≤ f n) :
    logSum (collatzHits f)ᶜ X ≤ (harmonic N : ℝ) + logSum (rawMiss B) X := by
  classical
  let S := (Ioc 0 X).filter (· ∈ (collatzHits f)ᶜ)
  have early : S.filter (· < N) ⊆ Icc 1 N := by
    intro n hn
    simp only [S, mem_filter, mem_Ioc, mem_Icc] at *
    omega
  have late : S.filter (fun n ↦ ¬ n < N) ⊆ (Ioc 0 X).filter (· ∈ rawMiss B) := by
    intro n hn
    obtain ⟨⟨hin,hmiss⟩,hle⟩ :=
      (show (n ∈ Ioc 0 X ∧ n ∈ (collatzHits f)ᶜ) ∧ ¬n < N by
        simpa only [S, mem_filter] using hn)
    refine mem_filter.mpr ⟨hin, fun j ↦ lt_of_not_ge fun h ↦ hmiss ?_⟩
    exact ⟨(mem_Ioc.mp hin).1, j, h.trans (hN n (by omega))⟩
  have h₁ := harmonicSum_mono early
  have h₂ := harmonicSum_mono late
  have hsplit := sum_filter_add_sum_filter_not S (· < N) (fun n ↦ (n : ℝ)⁻¹)
  have hb := (add_le_add h₁ h₂)
  rw [hsplit] at hb
  unfold logSum
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  convert hb using 2
  ext n
  simp [S]

private theorem harmonicRatio_tendsto :
    Tendsto (fun X : ℕ ↦ (harmonic X : ℝ) / Real.log X) atTop (𝓝 1) := by
  have h := (hasNaturalDensity_arithProg 1 0 (by decide)).hasLogDensity
  classical
  change Tendsto (fun X ↦ logSum {n | n ≡ 0 [MOD 1]} X / Real.log X) atTop (𝓝 (1/(1 : ℕ) : ℝ)) at h
  simpa [logSum, Nat.ModEq, Nat.mod_one, harmonic_eq_sum_Icc,
    show ∀ X : ℕ, Ioc 0 X = Icc 1 X from fun X ↦ by ext n; simp; omega] using h

/-- The qualitative odd exceptional-set consequence of Tao's Theorem 3.1
implies his Theorem 1.3 for the frozen ordinary iteration. The hypothesis
requires only an eventual bound at each accuracy. -/
theorem tao_theorem_1_3_of_odd_tightness
    (tight : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ X in atTop, logDensityRatio (oddSyrMiss B) X ≤ ε)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) : HasLogDensity (collatzHits f) 1 := by
  have hlog : Tendsto (fun X : ℕ ↦ Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (logDensityRatio (collatzHits f)ᶜ) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [hlog.eventually_gt_atTop 0] with X hX
      have hnon : 0 ≤ logSum (collatzHits f)ᶜ X := sum_nonneg fun _ _ ↦ by positivity
      exact hb.trans_le (div_nonneg hnon hX.le)
    · intro b hb
      obtain ⟨B, hB⟩ := tight (b/4) (by positivity)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop B)
      have small := (hlog.const_div_atTop (harmonic N : ℝ)).eventually_lt_const
        (show (0 : ℝ) < b/2 by positivity)
      filter_upwards [small, hB, hlog.eventually_gt_atTop 0] with X hs hodd hl
      have hraw := logSum_collatzMiss_le_twice B X
      have hbound := movingMiss_bound f N B X hN
      change logSum (rawMiss B) X ≤ _ at hraw
      unfold logDensityRatio at hodd ⊢
      rw [div_lt_iff₀ hl] at hs ⊢
      rw [div_le_iff₀ hl] at hodd
      linarith
  have h := harmonicRatio_tendsto.sub hzero
  rw [sub_zero] at h
  apply h.congr
  intro X
  change (harmonic X : ℝ) / Real.log X - logSum (collatzHits f)ᶜ X / Real.log X = _
  rw [← sub_div, ← logSum_add_compl (collatzHits f) X, add_sub_cancel_right]
  rfl

/-! ## The event comparison and telescope in §3 -/

/-- The actual first Syracuse landing at or below an integer threshold.
The paper uses the value 1 on failure, recovered by `getD 1`. -/
noncomputable def firstPass (x n : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ j, syrIter j n ≤ x then some (syrIter (Nat.find h) n) else none

private theorem syrIter_join (i j n : ℕ) :
    syrIter (i+j) n = syrIter j (syrIter i n) := by
  induction i generalizing n with
  | zero => simp [syrIter]
  | succ i ih => simpa only [Nat.succ_add, syrIter] using ih (syrStep n)

/-- A genuine first landing from which the orbit reaches `B` exists exactly
when the original orbit reaches the smaller of the two thresholds. -/
theorem firstPass_reaches_iff (x n B : ℕ) :
    (∃ y, firstPass x n = some y ∧ ∃ j, syrIter j y ≤ B) ↔
      ∃ j, syrIter j n ≤ min x B := by
  classical
  by_cases hx : ∃ i, syrIter i n ≤ x
  · simp only [firstPass, dite_eq_left hx, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : x ≤ B
      · exact ⟨Nat.find hx, (min_eq_left h).symm ▸ Nat.find_spec hx⟩
      · refine ⟨Nat.find hx+j, ?_⟩
        rw [min_eq_right (by omega), syrIter_join]
        exact hj
    · rintro ⟨j,hj⟩
      have hi := Nat.find_min' hx (hj.trans (min_le_left _ _))
      refine ⟨j-Nat.find hx, ?_⟩
      rw [← syrIter_join, Nat.add_sub_of_le hi]
      exact hj.trans (min_le_right _ _)
  · have hm : ¬ ∃ j, syrIter j n ≤ min x B := fun ⟨j,hj⟩ ↦ hx ⟨j,hj.trans (min_le_left _ _)⟩
    constructor
    · rintro ⟨y,hy,_⟩
      simp [firstPass, hx] at hy
    · exact fun h ↦ (hm h).elim

/-- Reciprocal-weighted event probability on a finite set of positive starts;
the total-division convention gives zero on the empty support. -/
noncomputable def bandProb (S : Finset ℕ) (E : Set ℕ) : ℝ := by
  classical
  exact (∑ n ∈ S, if n ∈ E then (n : ℝ)⁻¹ else 0) / ∑ n ∈ S, (n : ℝ)⁻¹

private theorem bandProb_mono {S : Finset ℕ} {E F : Set ℕ} (h : E ⊆ F) :
    bandProb S E ≤ bandProb S F := by
  classical
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun _ _ ↦ by positivity)
  refine sum_le_sum fun n _ ↦ ?_
  by_cases hn : n ∈ E
  · simp [hn, h hn]
  · simp only [hn, ite_false]; split <;> positivity

private theorem bandProb_union_le (S : Finset ℕ) (E F : Set ℕ) :
    bandProb S (E ∪ F) ≤ bandProb S E + bandProb S F := by
  classical
  unfold bandProb
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun _ _ ↦ by positivity)
  refine sum_le_sum fun n _ ↦ ?_
  by_cases he : n ∈ E <;> by_cases hf : n ∈ F <;> simp [he, hf]

/-- A sufficiently large cumulative valuation forces the actual orbit below
the threshold by the designated time. The additive term bounds the Syracuse offset. -/
theorem firstPass_of_valuation_sum {x U t s n : ℕ} (hn : n ≤ U) (h₃ : 3^t ≤ x)
    (hscale : 3^t * U ≤ 2^s * (x - 3^t)) (hwait : s ≤ (syrPath t n).sum) :
    firstPass x n ≠ none := by
  have hp : 2^s ≤ 2^(syrPath t n).sum := Nat.pow_le_pow_right (by decide) hwait
  have hmul := calc
    3^t * n ≤ 3^t * U := Nat.mul_le_mul_left _ hn
    _ ≤ 2^s * (x - 3^t) := hscale
    _ ≤ 2^(syrPath t n).sum * (x - 3^t) := Nat.mul_le_mul_right _ hp
  have ho := (Collatz.Wave3.TwoSidedCycles.syrOffset_lt_envelope (syrPath t n)).le
  rw [syrPath_length] at ho
  have htotal := add_le_add hmul ho
  rw [← syrAffine, ← Nat.mul_add, Nat.sub_add_cancel h₃] at htotal
  have hit : ∃ j, syrIter j n ≤ x :=
    ⟨t,Nat.le_of_mul_le_mul_left htotal (by positivity)⟩
  simp [firstPass, hit]

/-- Bound non-passage probability by the lower tail of actual finite valuation
sums for any band capped at `U`. -/
theorem band_timeout_le_wait_tail (S : Finset ℕ) {x U t s : ℕ} (hU : ∀ n ∈ S, n ≤ U)
    (h₃ : 3^t ≤ x) (hscale : 3^t * U ≤ 2^s * (x - 3^t)) :
    bandProb S {n | firstPass x n = none} ≤ bandProb S {n | (syrPath t n).sum < s} := by
  classical
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun _ _ ↦ by positivity)
  refine sum_le_sum fun n hn ↦ ?_
  by_cases h : s ≤ (syrPath t n).sum
  · simp [firstPass_of_valuation_sum (hU _ hn) h₃ hscale h, not_lt.mpr h]
  · simp only [Set.mem_ofPred_eq, lt_of_not_ge h, ite_true]
    split <;> first | exact le_rfl | positivity

/-- Starts whose Syracuse orbit stays strictly above a fixed threshold. -/
def misses (b : ℕ) : Set ℕ := {n | ¬∃ j, syrIter j n ≤ b}

/-- One step of the §3 comparison. The two error terms concern the actual
integer first landing (using Tao's default value) and failure to cross. -/
theorem band_firstPass_step (S T : Finset ℕ) {x y B : ℕ} (hxy : x ≤ y) {δ τ : ℝ}
    (compare : ∀ E : Set ℕ,
      |bandProb T {n | (firstPass x n).getD 1 ∈ E} -
       bandProb S {n | (firstPass x n).getD 1 ∈ E}| ≤ δ)
    (timeout : bandProb T {n | firstPass x n = none} ≤ τ) :
    bandProb T (misses (min y B)) ≤ bandProb S (misses (min x B)) + δ + τ := by
  let F : Set ℕ := {n | (firstPass x n).getD 1 ∈ misses B}
  let D : Set ℕ := {n | firstPass x n = none}
  have left : misses (min y B) ⊆ F ∪ D := by
    intro n hn
    cases hp : firstPass x n with
    | none => exact Or.inr hp
    | some t =>
      left
      change ¬ ∃ j, syrIter j ((firstPass x n).getD 1) ≤ B
      rw [hp]; intro hex
      obtain ⟨i, hi⟩ := (firstPass_reaches_iff x n B).mp ⟨t, hp, hex⟩
      exact hn ⟨i, hi.trans (min_le_min_right B hxy)⟩
  have right : F ⊆ misses (min x B) := by
    intro n hn hex
    obtain ⟨t,hp,hj⟩ := (firstPass_reaches_iff x n B).mpr hex
    change ¬ ∃ j, syrIter j ((firstPass x n).getD 1) ≤ B at hn
    rw [hp] at hn
    exact hn hj
  have tv : bandProb T F - bandProb S F ≤ δ := (abs_le.mp (compare (misses B))).2
  linarith [bandProb_mono (S := T) left, bandProb_union_le T F D,
    bandProb_mono (S := S) right, show bandProb T D ≤ τ from timeout]

/-- Sum the stabilization and timeout errors over actual consecutive start
laws and thresholds. `S i` can be any finite logarithmic band. -/
theorem band_firstPass_telescope (S : ℕ → Finset ℕ) (x : ℕ → ℕ) (δ τ : ℕ → ℝ)
    (B J : ℕ) (up : ∀ i < J, x i ≤ x (i+1))
    (compare : ∀ i < J, ∀ E : Set ℕ,
      |bandProb (S (i+1)) {n | (firstPass (x i) n).getD 1 ∈ E} -
       bandProb (S i) {n | (firstPass (x i) n).getD 1 ∈ E}| ≤ δ i)
    (timeout : ∀ i < J, bandProb (S (i+1)) {n | firstPass (x i) n = none} ≤ τ i) :
    bandProb (S J) (misses (min (x J) B)) ≤
      bandProb (S 0) (misses (min (x 0) B)) + ∑ i ∈ range J, (δ i + τ i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hJ := ih (fun i hi ↦ up i (by omega)) (fun i hi ↦ compare i (by omega))
      (fun i hi ↦ timeout i (by omega))
    have step := band_firstPass_step (S J) (S (J+1)) (B := B) (up J (by omega))
      (compare J (by omega)) (timeout J (by omega))
    rw [sum_range_succ]
    linarith

/-- Odd starts in the half-open band `(a,b]`. Such bands can be joined
without charging an endpoint twice. -/
def oddBand (a b : ℕ) := (Ioc a b).filter (fun n ↦ n % 2 = 1)

private theorem harmonic_interval (X : ℕ) :
    (harmonic X : ℝ) = ∑ n ∈ Ioc 0 X, (n : ℝ)⁻¹ := by
  rw [show Ioc 0 X = Icc 1 X by ext n; simp; omega]
  simp [harmonic_eq_sum_Icc]

private theorem band_weight_bound {B a X : ℕ} {ε : ℝ} (ha : a ≤ X) (hε : 0 ≤ ε)
    (h : bandProb (oddBand a X) (misses B) ≤ ε) :
    logSum (oddSyrMiss B) X - logSum (oddSyrMiss B) a ≤
      ε * ((harmonic X : ℝ) - harmonic a) := by
  classical
  let S := oddBand a X
  let w := fun n : ℕ ↦ (n : ℝ)⁻¹
  have hw : ∑ n ∈ S, (if n ∈ misses B then w n else 0) ≤ ε * ∑ n ∈ S, w n := by
    by_cases hs : S.Nonempty
    · have hpos : 0 < ∑ n ∈ S, w n := sum_pos (fun n hn ↦ by
        have hpos := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact inv_pos.mpr (Nat.cast_pos.mpr (by omega))) hs
      exact (div_le_iff₀ hpos).mp h
    · simp [not_nonempty_iff_eq_empty.mp hs]
  have hnum : (∑ n ∈ Ioc a X, if n ∈ oddSyrMiss B then w n else 0) =
      ∑ n ∈ S, if n ∈ misses B then w n else 0 := by
    rw [show S = (Ioc a X).filter (fun n ↦ n%2=1) from rfl, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases ho : n % 2 = 1 <;> simp [oddSyrMiss, misses, ho, not_exists, not_le]
  have hd := harmonicSum_mono (show S ⊆ Ioc a X from filter_subset _ _)
  rw [harmonic_interval, harmonic_interval, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) ha,
      sum_union (Ioc_disjoint_Ioc_of_le (le_refl a))]
  unfold logSum
  simp only [sum_filter]
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) ha, sum_union (Ioc_disjoint_Ioc_of_le (le_refl a))]
  dsimp [w] at hnum hw
  linarith [mul_le_mul_of_nonneg_left hd hε]

/-- Strong induction assembles adjacent, possibly unequal logarithmic bands
into an estimate at every positive cutoff. -/
theorem odd_prefix_bound_of_bands (B N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (bands : ∀ X > N, ∃ a < X, bandProb (oddBand a X) (misses B) ≤ ε)
    (X : ℕ) : logSum (oddSyrMiss B) X ≤ (harmonic N : ℝ) + ε * harmonic X := by
  classical
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : N < X
    · obtain ⟨a,ha,he⟩ := bands X hX
      linarith [ih a ha, band_weight_bound ha.le hε he]
    · have hsub : (Ioc 0 X).filter (· ∈ oddSyrMiss B) ⊆ Ioc 0 N := by
        intro n hn
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        exact mem_Ioc.mpr ⟨h₁, by omega⟩
      have hw := harmonicSum_mono hsub
      rw [← harmonic_interval] at hw
      have hnon : 0 ≤ (harmonic X : ℝ) := by rw [harmonic_interval]; positivity
      exact hw.trans (le_add_of_nonneg_right (mul_nonneg hε hnon))

/-- A finite-band hypothesis suffices for every diverging target. It only
tests the odd Syracuse law in a terminal band for each large cutoff. -/
theorem tao_theorem_1_3_of_band_tightness
    (tight : ∀ ε : ℝ, 0 < ε → ∃ B N : ℕ, ∀ X > N, ∃ a < X,
      bandProb (oddBand a X) (misses B) ≤ ε)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) : HasLogDensity (collatzHits f) 1 := by
  apply tao_theorem_1_3_of_odd_tightness _ f hf
  intro ε hε
  obtain ⟨B,N,h⟩ := tight (ε/2) (by positivity)
  refine ⟨B, ?_⟩
  have hlog : Tendsto (fun X : ℕ ↦ Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl := (hlog.const_div_atTop (harmonic N : ℝ)).add (harmonicRatio_tendsto.const_mul (ε/2))
  have hl' := hl.eventually_lt_const (show (0 : ℝ) + ε/2 * 1 < ε by linarith)
  filter_upwards [hl', hlog.eventually_gt_atTop 0] with X hsmall hX
  have hb := div_le_div_of_nonneg_right (odd_prefix_bound_of_bands B N (by positivity) h X) hX.le
  rw [add_div, mul_div_assoc] at hb
  exact hb.trans hsmall.le

/-- Harmonic-normalized prefix mass in the source convention. -/
private noncomputable def prefixProb (S : Set ℕ) (X : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ (Icc 1 X).filter (· ∈ S), (1 : ℝ)/n) /
    ∑ n ∈ (Icc 1 X).filter (· ∈ (Set.univ : Set ℕ)), (1 : ℝ)/n

/-- Convert the attained orbit minimum and harmonic normalization into an
actual ordinary iteration witness and the repository's logarithmic density. -/
private theorem endpoint_of_minima (c : ℕ → ℕ) (hc : c = Collatz.step) (f : ℕ → ℕ)
    (h : Tendsto (prefixProb {n | ((sInf (Set.range fun j ↦ c^[j] n) : ℕ) : ℝ) <
          ((f n+1 : ℕ) : ℝ)}) atTop (𝓝 1)) : HasLogDensity (collatzHits f) 1 := by
  classical
  have orbit (j n : ℕ) : c^[j] n = Collatz.iter j n := by
    subst c
    induction j generalizing n with
    | zero => rfl
    | succ j ih => simpa only [Function.iterate_succ_apply, Collatz.iter] using ih (Collatz.step n)
  let A : Set ℕ := {n | ((sInf (Set.range fun j ↦ c^[j] n) : ℕ) : ℝ) < ((f n+1 : ℕ) : ℝ)}
  have memA (n : ℕ) (hn : 0 < n) : n ∈ A ↔ n ∈ collatzHits f := by
    change ((_ : ℕ) : ℝ) < ((_ : ℕ) : ℝ) ↔ 0 < n ∧ ∃ j, Collatz.iter j n ≤ f n
    rw [Nat.cast_lt, Nat.lt_succ_iff]
    obtain ⟨k,hk⟩ := Nat.sInf_mem (Set.range_nonempty (fun j ↦ c^[j] n))
    constructor
    · intro ha
      exact ⟨hn, k, (orbit k n).symm.trans_le (hk.trans_le ha)⟩
    · rintro ⟨_,j,hj⟩
      exact (Nat.sInf_le (show c^[j] n ∈ Set.range (fun t ↦ c^[t] n) from ⟨j,rfl⟩)).trans
        ((orbit j n).trans_le hj)
  have numerator (X : ℕ) : (∑ n ∈ (Icc 1 X).filter (· ∈ A), (1 : ℝ)/n) =
      logSum (collatzHits f) X := by
    simp only [logSum, one_div]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    by_cases hn : 0 < n
    · simp [hn, show 1 ≤ n by omega, memA n hn]
    · simp [hn, show ¬1 ≤ n by omega]
  have denominator (X : ℕ) : (∑ n ∈ (Icc 1 X).filter (· ∈ (Set.univ : Set ℕ)), (1 : ℝ)/n) =
      (harmonic X : ℝ) := by simp [harmonic_eq_sum_Icc, one_div]
  have hproduct := h.mul harmonicRatio_tendsto
  rw [one_mul] at hproduct
  apply hproduct.congr'
  filter_upwards [harmonicRatio_tendsto.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with X hpos
  change prefixProb A X * ((harmonic X : ℝ) / Real.log X) = logDensityRatio (collatzHits f) X
  unfold prefixProb logDensityRatio
  rw [numerator, denominator]
  have hn : (harmonic X : ℝ) ≠ 0 := by
    intro hz
    change 0 < (harmonic X : ℝ) / Real.log X at hpos
    simp [hz] at hpos
  field_simp

end Collatz.Wave7.Tao

-- HEIGHT SECTION

namespace Collatz.Wave7.Height
open Finset
open scoped BigOperators

/-- All occupied integer levels over a residue. A bank can occupy several levels. -/
def bankLevels (B : Finset ℕ) (m r : ℕ) : Finset ℕ :=
  (B.filter fun b => b % m = r).image (· / m)

theorem endpoint_decomposition (m y : ℕ) :
    y = y % m + m * (y / m) ∧ (y - y % m) / m = y / m := by
  constructor
  · exact (Nat.mod_add_div y m).symm
  · by_cases hm : m = 0
    · simp [hm]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hm
    subst m
    have he : y - y % (t+1) = (t+1) * (y / (t+1)) := by
      have := Nat.mod_add_div y (t+1)
      omega
    simp [he]

theorem mem_bank_iff_level (B : Finset ℕ) (m y : ℕ) :
    y ∈ B ↔ y / m ∈ bankLevels B m (y % m) := by
  constructor
  · intro hy
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, rfl⟩, rfl⟩
  · intro h
    obtain ⟨b, hb, hq⟩ := mem_image.mp h
    obtain ⟨hb, hr⟩ := mem_filter.mp hb
    have he : b = y := by
      calc
        b = b % m + m * (b / m) := (Nat.mod_add_div b m).symm
        _ = y % m + m * (y / m) := by rw [hr, hq]
        _ = y := Nat.mod_add_div y m
    exact he ▸ hb

theorem alias_iff_missing_level (B : Finset ℕ) (m y : ℕ) :
    (y % m ∈ B.image (· % m) ∧ y ∉ B) ↔
      (bankLevels B m (y % m)).Nonempty ∧ y / m ∉ bankLevels B m (y % m) := by
  rw [mem_bank_iff_level B m y]
  apply and_congr_left
  intro _
  simp [bankLevels, Finset.Nonempty]

theorem singleton_level_hit (B : Finset ℕ) (m y q : ℕ)
    (h : bankLevels B m (y % m) = {q}) : y ∈ B ↔ y / m = q := by
  simp [mem_bank_iff_level B m y, h]

/-- When both heights fit, modular equality certifies the integer meeting. -/
theorem height_matched_meeting {m y : ℕ} (B : Finset ℕ)
    (hB : ∀ b ∈ B, b < m) (hy : y < m) : y % m ∈ B.image (· % m) ↔ y ∈ B := by
  constructor
  · intro h
    obtain ⟨b, hb, hr⟩ := mem_image.mp h
    rw [Nat.mod_eq_of_lt (hB b hb), Nat.mod_eq_of_lt hy] at hr
    exact hr ▸ hb
  · exact fun h => mem_image_of_mem _ h

theorem height_matched_ternary {k H y : ℕ} (B : Finset ℕ)
    (hB : ∀ b ∈ B, b ≤ H) (hy : y ≤ H) (hk : H < 3^k) :
    y / 3^k = 0 ∧ (y % 3^k ∈ B.image (· % 3^k) ↔ y ∈ B) :=
  ⟨Nat.div_eq_of_lt (hy.trans_lt hk),
    height_matched_meeting B (fun b hb => (hB b hb).trans_lt hk) (hy.trans_lt hk)⟩

theorem low_endpoint_alias_example :
    5 < 3^2 ∧ 5 % 3^2 ∈ ({1,23} : Finset ℕ).image (· % 3^2) ∧
      5 ∉ ({1,23} : Finset ℕ) := by decide

def candidates (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :=
  S.filter fun n => Y n % m ∈ B.image (· % m)

def aliases (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :=
  (candidates S B m Y).filter fun n => Y n ∉ B

/-- This identity counts starts, preserving multiplicities of endpoint fibers. -/
theorem candidate_partition (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ) :
    (candidates S B m Y).card = (S.filter (fun n => Y n ∈ B)).card +
      (aliases S B m Y).card := by
  have he : (candidates S B m Y).filter (fun n => Y n ∈ B) =
      S.filter (fun n => Y n ∈ B) := by
    ext n
    simp only [candidates, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,mem_image_of_mem _ h.2⟩,h.2⟩⟩
  rw [← he]
  exact ((candidates S B m Y).card_filter_add_card_filter_not _).symm

theorem alias_height_tail (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ)
    (hB : ∀ b ∈ B, b < m) :
    aliases S B m Y ⊆ S.filter (fun n => m ≤ Y n) := by
  intro n hn
  obtain ⟨hc, hm⟩ := mem_filter.mp hn
  obtain ⟨hs, hr⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hs, le_of_not_gt fun hy =>
    hm ((height_matched_meeting B hB hy).mp hr)⟩

/-- A first-moment bound for alias counts at a bank truncated below the modulus. -/
theorem alias_height_budget (S B : Finset ℕ) (m : ℕ) (Y : ℕ → ℕ)
    (hB : ∀ b ∈ B, b < m) :
    m * (aliases S B m Y).card ≤ ∑ n ∈ S, Y n := by
  let T := S.filter fun n => m ≤ Y n
  calc
    m * (aliases S B m Y).card ≤ m * T.card :=
      Nat.mul_le_mul_left _ (card_le_card (alias_height_tail S B m Y hB))
    _ = ∑ _n ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ ∑ n ∈ T, Y n := sum_le_sum fun _ hn => (mem_filter.mp hn).2
    _ ≤ ∑ n ∈ S, Y n := sum_le_sum_of_subset (filter_subset _ _)

end Collatz.Wave7.Height

namespace Collatz.Wave7.Annulus
open Finset
open scoped BigOperators

private theorem prefix_discrepancy {q : ℕ} (hq : 0 < q) (r t : ℕ) :
    |∑ i ∈ range t, ((if i ≡ r [MOD q] then 1 else 0 : ℝ) - (q : ℝ)⁻¹)| ≤ 1 := by
  rw [sum_sub_distrib]
  have he : (∑ i ∈ range t, (if i ≡ r [MOD q] then 1 else 0 : ℝ)) =
      (t.count (· ≡ r [MOD q]) : ℝ) := by
    simp [Nat.count_eq_card_filter_range]
  rw [he, Nat.count_modEq_card t hq r]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hdecomp : (t : ℝ) = (t % q : ℕ) + (q : ℝ) * (t / q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div t q).symm
  have hr : (↑(t % q) : ℝ) < q := by exact_mod_cast Nat.mod_lt t hq
  have hmod : (0 : ℝ) ≤ (↑(t % q) : ℝ) := by positivity
  rw [abs_le, ← div_eq_mul_inv]
  constructor <;> split_ifs <;> push_cast <;> field_simp <;> nlinarith

/-- Abel summation transfers a prefix discrepancy bound to decreasing weights. -/
private theorem weighted_prefix (w g : ℕ → ℝ) (L : ℕ) (hw : Antitone w)
    (hp : ∀ i, 0 ≤ w i) (hg : ∀ t, |∑ i ∈ range t, g i| ≤ 1) :
    |∑ i ∈ range L, w i * g i| ≤ w 0 := by
  cases L with
  | zero => simpa using hp 0
  | succ L =>
    let G := fun t => ∑ i ∈ range t, g i
    have ab := sum_range_by_parts w g (L+1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at ab
    rw [ab]
    calc
      _ ≤ |w L * G (L+1)| + |∑ i ∈ range L, (w (i+1)-w i) * G (i+1)| := abs_sub _ _
      _ ≤ w L + ∑ i ∈ range L, (w i - w (i+1)) := by
        apply add_le_add
        · simpa [abs_mul, abs_of_nonneg (hp L)] using
            (mul_le_mul_of_nonneg_left (hg (L+1)) (hp L))
        · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ i))), neg_sub]
          simpa using mul_le_mul_of_nonneg_left (hg (i+1)) (sub_nonneg.mpr (hw (Nat.le_succ i)))
      _ = w 0 := by rw [sum_range_sub']; ring

/-- The odd starting values are `a, a+2, ..., a+2*(L-1)` when `a` is odd.
The class indexed by `r` consists of the values congruent to `a+2*r` modulo `2*q`. -/
noncomputable def oddWeight (a i : ℕ) : ℝ := ((a : ℝ) + 2*i)⁻¹

noncomputable def harmonicMass (a L : ℕ) : ℝ := ∑ i ∈ range L, oddWeight a i

noncomputable def classMass (a L q r : ℕ) : ℝ :=
  ∑ i ∈ range L with i ≡ r [MOD q], oddWeight a i

theorem odd_class_coordinates (q a i r : ℕ) :
    (a+2*i ≡ a+2*r [MOD 2*q]) ↔ i ≡ r [MOD q] := by
  rw [Nat.ModEq.add_iff_left Nat.ModEq.rfl]
  exact Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0)

theorem harmonic_class_discrepancy {a q : ℕ} (ha : 0 < a) (hq : 0 < q) (L r : ℕ) :
    |classMass a L q r - harmonicMass a L / q| ≤ (a : ℝ)⁻¹ := by
  have hmono : Antitone (oddWeight a) := by
    intro i j hij
    unfold oddWeight
    apply inv_anti₀ (by positivity)
    gcongr
  have h := weighted_prefix (oddWeight a)
    (fun i => (if i ≡ r [MOD q] then 1 else 0 : ℝ) - (q : ℝ)⁻¹) L hmono
    (fun i => by unfold oddWeight; positivity) (prefix_discrepancy hq r)
  simpa only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter,
    ← sum_mul, classMass, harmonicMass, div_eq_mul_inv, oddWeight, Nat.cast_zero,
    mul_zero, add_zero] using h

/-- Half-TV for the normalized logarithmic input law on one odd interval. -/
theorem harmonic_annulus_tv {a q L : ℕ} (ha : 0 < a) (hq : 0 < q) (hL : 0 < L) :
    (∑ r ∈ range q, |classMass a L q r / harmonicMass a L - (q : ℝ)⁻¹|) / 2 ≤
      q / (2 * a * harmonicMass a L) := by
  have hZ : 0 < harmonicMass a L :=
    sum_pos (fun _ _ => by unfold oddWeight; positivity) (nonempty_range_iff.mpr hL.ne')
  have h (r : ℕ) : |classMass a L q r / harmonicMass a L - (q : ℝ)⁻¹| ≤
      (a : ℝ)⁻¹ / harmonicMass a L := by
    have hd := div_le_div_of_nonneg_right (harmonic_class_discrepancy ha hq L r) hZ.le
    calc
      _ = |(classMass a L q r - harmonicMass a L / q) / harmonicMass a L| := by
        congr 1
        rw [sub_div, div_right_comm, div_self hZ.ne', one_div]
      _ ≤ _ := by rwa [abs_div, abs_of_pos hZ]
  calc
    _ ≤ (∑ _r ∈ range q, (a : ℝ)⁻¹ / harmonicMass a L) / 2 := by
      gcongr with r
      exact h r
    _ = _ := by simp; ring

end Collatz.Wave7.Annulus

namespace Collatz.Wave7.Transport
open Finset Collatz.Theory Collatz.Wave6.FineScale
open scoped BigOperators
noncomputable section

/-- The harmonic test on an integer landing set in Tao's equation (5.23). -/
def landingWeight (E : Finset ℕ) (s : ℕ) (z : ZMod (3^s)) : ℝ :=
  (3:ℝ)^s * ∑ y ∈ E.filter (fun y : ℕ => (y : ZMod (3^s)) = z), (y:ℝ)⁻¹

/-- Each occupied level contributes at most its reciprocal. This allows an
`O(log H)` test bound for any landing set in the given interval. -/
theorem landingWeight_le_harmonic (E : Finset ℕ) (s H : ℕ)
    (hE : ∀ y ∈ E, 3^s ≤ y ∧ y ≤ H) (z : ZMod (3^s)) :
    landingWeight E s z ≤ (harmonic H : ℝ) := by
  let m := 3^s
  let F := E.filter fun y : ℕ => (y : ZMod (3^s)) = z
  have hm : 0 < m := pow_pos (by decide) _
  have lo {y : ℕ} (hy : y ∈ F) : 1 ≤ y/m :=
    (Nat.le_div_iff_mul_le hm).mpr (by simpa using (hE _ (mem_filter.mp hy).1).1)
  have inj : ∀ a ∈ F, ∀ b ∈ F, a/m = b/m → a = b := by
    intro a ha b hb h
    have hr : a % m = b % m := (ZMod.natCast_eq_natCast_iff ..).mp
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have ha' := Nat.mod_add_div a m
    rw [hr,h] at ha'
    exact ha'.symm.trans (Nat.mod_add_div b m)
  have sub : F.image (· / m) ⊆ Icc 1 H := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨lo hy, (Nat.div_le_self _ _).trans (hE _ (mem_filter.mp hy).1).2⟩
  change (3:ℝ)^s * (∑ y ∈ F, (y:ℝ)⁻¹) ≤ _
  rw [mul_sum]
  calc
    _ ≤ ∑ y ∈ F, (↑(y/m) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro y hy
      have hq : (0:ℝ) < ↑(y/m) := by exact_mod_cast lo hy
      have hY : (0:ℝ) < y := by exact_mod_cast hm.trans_le (hE _ (mem_filter.mp hy).1).1
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hY hq, one_mul]
      exact_mod_cast (Nat.mul_div_le y m)
    _ = ∑ t ∈ F.image (· / m), (t:ℝ)⁻¹ := by rw [sum_image inj]
    _ ≤ ∑ t ∈ Icc 1 H, (t:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]

private theorem landing_test (E : Finset ℕ) (s : ℕ) (p : ZMod (3^s) → ℝ) :
    ∑ z, landingWeight E s z * p z =
      ∑ y ∈ E, (3:ℝ)^s * p y / y := by
  classical
  unfold landingWeight
  simp_rw [mul_sum, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Harmonic integer landing tests descend from the fine conductor to the
coarse conductor. The same target set is tested at both levels. -/
theorem harmonic_landing_transport (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m d H : ℕ) (E : Finset ℕ), 1 ≤ m →
      (∀ y ∈ E, 3^(m+d) ≤ y ∧ y ≤ H) →
      |(∑ y ∈ E, (3:ℝ)^(m+d) * syrLaw (m+d) y / y) -
        ∑ y ∈ E, (3:ℝ)^m * syrLaw m y / y| ≤
        (harmonic H : ℝ) * (C * (m:ℝ)^(-A)) := by
  obtain ⟨C,hC,cap⟩ := tao_prop_1_14 A hA
  refine ⟨C,hC,fun m d H E hm hE => ?_⟩
  let p : ZMod (3^(m+d)) → ℝ := fun z => syrLaw m (coarseProj m d z) / (3:ℝ)^d
  have coarse := landing_test E (m+d) p
  have e (y : ℕ) : (3:ℝ)^(m+d) * p y / y = (3:ℝ)^m * syrLaw m y / y := by
    simp only [p, map_natCast, pow_add]
    field_simp
  simp_rw [e] at coarse
  rw [← landing_test, ← coarse, ← sum_sub_distrib]
  have non : 0 ≤ (harmonic H : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  calc
    _ ≤ ∑ z, |landingWeight E (m+d) z * syrLaw (m+d) z - landingWeight E (m+d) z * p z| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, (harmonic H : ℝ) * |syrLaw (m+d) z - p z| := by
      apply sum_le_sum
      intro z _
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ landingWeight E (m+d) z by
        unfold landingWeight; positivity)]
      exact mul_le_mul_of_nonneg_right (landingWeight_le_harmonic E (m+d) H hE z) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (cap m d hm) non

end
end Collatz.Wave7.Transport

-- PASSAGE SECTION

namespace Collatz.Wave7.Passage
open Collatz.Theory Finset
open scoped BigOperators

private theorem odd_factor {x a u : ℕ} (he : 3*x+1 = 2^a*u) (hu : u%2 = 1) :
    syrExp x = a ∧ syrStep x = u := by
  have hv := (padicVal_eq_iff (p := 2) (by decide) (show 0 < 3*x+1 by omega)).2 (syrExp_exact x)
  have ha := padicVal_eq_of_factor (p := 2) (by decide) (show 0 < 3*x+1 by omega) he
    (show ¬2 ∣ u by omega)
  have h := hv.symm.trans ha
  exact ⟨h, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a)
    (by simpa only [← h] using (syrStep_factor x).trans he)⟩

private theorem odd_affine_class (d v : ℕ) :
    ∃ r < 2^d, ∀ x : ℕ, (3*x+1 ≡ v [MOD 2^d]) ↔ x ≡ r [MOD 2^d] := by
  let M := 2^d
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  have hu : IsUnit (3 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 3 M).mpr ((by decide : Nat.Coprime 3 2).pow_right d)
  obtain ⟨u, he⟩ := hu
  let z : ZMod M := ↑u⁻¹ * ((v : ZMod M)-1)
  refine ⟨z.val, z.val_lt, fun x => ?_⟩
  change (3*x+1 ≡ v [MOD M]) ↔ x ≡ z.val [MOD M]
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← he]
  dsimp only [z]
  constructor
  · intro hh
    rw [← eq_sub_of_add_eq hh, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro hh
    rw [hh, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

/-- A positive word cuts out precisely one odd input class. The extra bit above its total
wait enforces oddness after the last division. The equivalence includes realizability. -/
theorem valuation_cylinder (w : List ℕ) (hp : ∀ a ∈ w, 0 < a) :
    ∃ r < 2^(w.sum+1), r%2 = 1 ∧ ∀ x,
      (x%2 = 1 ∧ syrPath w.length x = w) ↔ x ≡ r [MOD 2^(w.sum+1)] := by
  induction w with
  | nil =>
    exact ⟨1, by decide, rfl, fun x => by simp [syrPath, Nat.ModEq]⟩
  | cons a w ih =>
    obtain ⟨r, _, hr, hclass⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    have ha : 0 < a := hp _ (by simp)
    let M := 2^(w.sum+1)
    obtain ⟨r',hr',hclass'⟩ := odd_affine_class (a+(w.sum+1)) (2^a*r)
    have hiff (x : ℕ) : (x%2 = 1 ∧ syrPath (a::w).length x = a::w) ↔
        x ≡ r' [MOD 2^(a+(w.sum+1))] := by
      rw [← hclass', pow_add]
      change _ ↔ 3*x+1 ≡ 2^a*r [MOD 2^a*M]
      constructor
      · rintro ⟨_,hx⟩
        obtain ⟨he,hw⟩ := List.cons.inj hx
        have hs := ((hclass _).mp ⟨syrStep_odd x, hw⟩).mul_left' (2^a)
        simpa only [← he, syrStep_factor] using hs
      · intro hc
        have hd : 2^a ∣ 3*x+1 := (hc.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
        obtain ⟨u,hu⟩ := hd
        rw [hu] at hc
        have huc := (hclass u).mpr (Nat.ModEq.mul_left_cancel' (by positivity) hc)
        obtain ⟨he,hs⟩ := odd_factor hu huc.1
        have hpar : 2 ∣ 3*x+1 := (dvd_pow_self 2 ha.ne').trans ⟨u,hu⟩
        exact ⟨by omega, by simp [syrPath, he, hs, huc.2]⟩
    simp only [List.sum_cons, Nat.add_assoc]
    exact ⟨r', hr', ((hiff r').mpr .rfl).1, hiff⟩

private theorem half_cylinder (w : List ℕ) (hp : ∀ a ∈ w, 0 < a) :
    ∃ r < 2^w.sum, ∀ t, syrPath w.length (2*t+1) = w ↔ t ≡ r [MOD 2^w.sum] := by
  obtain ⟨r,hr,ho,he⟩ := valuation_cylinder w hp
  obtain ⟨s,hs⟩ : ∃ s, r=2*s+1 := ⟨r/2, by omega⟩
  rw [hs,pow_succ'] at hr
  refine ⟨s,by omega,fun t => ?_⟩
  have hh := he (2*t+1)
  rw [hs, pow_succ', (Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)),
    Nat.ModEq.mul_left_cancel_iff' (by decide : 2≠0)] at hh
  simpa using hh

private theorem count_full_blocks (d q r : ℕ) (hd : 0 < d) :
    ((range (q*d)).filter (fun j => j ≡ r [MOD d])).card = q := by
  have h := Nat.count_modEq_card_eq_ceil (q*d) hd r
  rw [Nat.count_eq_card_filter_range] at h
  have hc : ⌈(((q*d : ℕ) : ℚ) - ↑(r%d)) / d⌉ = (q : ℤ) := by
    apply Int.ceil_eq_iff.mpr
    have hp : 0 < (d : ℚ) := by exact_mod_cast hd
    have hr : (↑(r%d) : ℚ) < d := by exact_mod_cast Nat.mod_lt r hd
    push_cast
    constructor
    · apply (lt_div_iff₀ hp).2
      linarith
    · apply (div_le_iff₀ hp).2
      linarith [Nat.cast_nonneg (α := ℚ) (r%d)]
  exact_mod_cast h.trans hc

/-- At dyadic precision `K+1` the uniform odd representatives have exactly the independent
geometric mass on each word of total wait at most `K`. Here the normalization is `2^K`. -/
theorem uniform_valuation_card (w : List ℕ) (K : ℕ) (hp : ∀ a ∈ w, 0 < a) (hk : w.sum ≤ K) :
    ((range (2^K)).filter (fun j => syrPath w.length (2*j+1) = w)).card = 2^(K-w.sum) := by
  obtain ⟨r,_,hr⟩ := half_cylinder w hp
  simp_rw [hr]
  have he : 2^(K-w.sum) * 2^w.sum = (2^K : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [← he]
  exact count_full_blocks _ _ _ (by positivity)

end Collatz.Wave7.Passage

namespace Collatz.Wave7.Stopped
open Collatz.Theory Finset
open scoped BigOperators

noncomputable def harmonicWeight (S : Finset ℕ) : ℝ := ∑ n ∈ S, (n : ℝ)⁻¹

/-- Reciprocal-weighted law of a stopped residue. Equal endpoints retain every start's weight. -/
noncomputable def residueLaw (X k : ℕ) (time : ℕ → ℕ) (r : ZMod (3^k)) : ℝ :=
  harmonicWeight ((Ioc 0 X).filter (fun n => (Collatz.iter (time n) n : ZMod (3^k)) = r)) /
    harmonicWeight (Ioc 0 X)

private theorem weight_mono {S T : Finset ℕ} (h : S ⊆ T) : harmonicWeight S ≤ harmonicWeight T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private theorem raw_join (i j n : ℕ) : Collatz.iter (i+j) n = Collatz.iter j (Collatz.iter i n) := by
  induction i generalizing n with
  | zero => simp [Collatz.iter]
  | succ i ih => simpa only [Nat.succ_add, Collatz.iter] using ih (Collatz.step n)

/-- Every bank entry must continue to the moving target. Take `D = Height.aliases ...` for
the exact quotient-level loss. If all bank heights are below the modulus, `alias_height_tail`
allows all starts with high endpoints as `D`; bounding both heights removes this term. -/
theorem logDensityRatio_of_stopped_residues (X k : ℕ) (hX : 1 < X) (time f : ℕ → ℕ)
    (B D : Finset ℕ) (hB : ∀ n ∈ Ioc 0 X, ∀ b ∈ B, ∃ j, Collatz.iter j b ≤ f n)
    (hD : Height.aliases (Ioc 0 X) B (3^k) (fun n => Collatz.iter (time n) n) ⊆ D) :
    (harmonicWeight (Ioc 0 X) *
      ((∑ r ∈ B.image (fun b : ℕ => (b : ZMod (3^k))), syrLaw k r) -
       ∑ r : ZMod (3^k), |syrLaw k r - residueLaw X k time r|) - harmonicWeight D) /
      Real.log X ≤ logDensityRatio (Tao.collatzHits f) X := by
  classical
  let S := Ioc 0 X
  let Y := fun n => Collatz.iter (time n) n
  let g := fun n => (Y n : ZMod (3^k))
  let R := B.image (fun b : ℕ => (b : ZMod (3^k)))
  let C := S.filter (fun n => g n ∈ R)
  have hH : 0 < harmonicWeight S := sum_pos (fun n hn => inv_pos.mpr
    (by exact_mod_cast (mem_Ioc.mp hn).1)) ⟨1,mem_Ioc.mpr ⟨by decide, by omega⟩⟩
  have hsum : (∑ r ∈ R, residueLaw X k time r) = harmonicWeight C / harmonicWeight S := by
    simp only [residueLaw, harmonicWeight, ← Finset.sum_div]
    exact congrArg (· / harmonicWeight S) (sum_fiberwise_eq_sum_filter S R g (fun n => (n : ℝ)⁻¹))
  have htv : (∑ r ∈ R, syrLaw k r) - (∑ r ∈ R, residueLaw X k time r) ≤
      ∑ r : ZMod (3^k), |syrLaw k r - residueLaw X k time r| := by
    rw [← sum_sub_distrib]
    exact (sum_le_sum (fun i _ => le_abs_self _)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => abs_nonneg _))
  have hgood : C.filter (fun n => Y n ∈ B) ⊆ S.filter (· ∈ Tao.collatzHits f) := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    have hs := (mem_filter.mp hn).1
    obtain ⟨j,hj⟩ := hB n hs _ hb
    exact mem_filter.mpr ⟨hs,(mem_Ioc.mp hs).1,time n+j,by rwa [raw_join]⟩
  have hbad : C.filter (fun n => Y n ∉ B) ⊆ D := by
    intro n hn
    obtain ⟨hn,hnot⟩ := mem_filter.mp hn
    obtain ⟨hs,hr⟩ := mem_filter.mp hn
    obtain ⟨b,hb,he⟩ := mem_image.mp hr
    have eqm : b % (3^k) = Y n % (3^k) := (ZMod.natCast_eq_natCast_iff ..).mp he
    exact hD (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,mem_image.mpr ⟨b,hb,eqm⟩⟩,hnot⟩)
  have hpart := sum_filter_add_sum_filter_not C (fun n => Y n ∈ B) (fun n => (n : ℝ)⁻¹)
  have hcover : harmonicWeight C ≤ logSum (Tao.collatzHits f) X + harmonicWeight D := by
    calc
      _ = harmonicWeight (C.filter fun n => Y n ∈ B) +
          harmonicWeight (C.filter fun n => Y n ∉ B) := hpart.symm
      _ ≤ _ := add_le_add (weight_mono hgood) (weight_mono hbad)
  rw [hsum] at htv
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hX.le))
  have hmul := (le_div_iff₀ hH).mp (by linarith only [htv] :
    (∑ r ∈ R, syrLaw k r) - (∑ r, |syrLaw k r-residueLaw X k time r|) ≤
      harmonicWeight C / harmonicWeight S)
  change harmonicWeight S * _ - _ ≤ _
  linarith only [hmul,hcover]

/-- When every bank value and every stopping endpoint fits, the full quotient loss is zero. -/
theorem logDensityRatio_height_matched (X k : ℕ) (hX : 1 < X) (time f : ℕ → ℕ)
    (B : Finset ℕ) (hB : ∀ n ∈ Ioc 0 X, ∀ b ∈ B, ∃ j, Collatz.iter j b ≤ f n)
    (bankLow : ∀ b ∈ B, b < 3^k) (endLow : ∀ n ∈ Ioc 0 X, Collatz.iter (time n) n < 3^k) :
    harmonicWeight (Ioc 0 X) * ((∑ r ∈ B.image (fun b : ℕ => (b : ZMod (3^k))), syrLaw k r) -
      ∑ r : ZMod (3^k), |syrLaw k r - residueLaw X k time r|) / Real.log X ≤
        logDensityRatio (Tao.collatzHits f) X := by
  have hn : Height.aliases (Ioc 0 X) B (3^k) (fun n => Collatz.iter (time n) n) ⊆ ∅ := by
    intro n h
    obtain ⟨hs,ho⟩ := mem_filter.mp (Height.alias_height_tail _ _ _ _ bankLow h)
    exact False.elim ((endLow n hs).not_ge ho)
  simpa only [show harmonicWeight ∅ = 0 by simp [harmonicWeight], sub_zero] using
    logDensityRatio_of_stopped_residues X k hX time f B ∅ hB hn

end Collatz.Wave7.Stopped

-- PINNED REPLAY
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
The replay sections below adapt the indicated modules of gotrevor/tao-collatz,
commit 907302e6dcf796ad64261d668b18b12fecdd7096. Module boundaries and imports are consolidated;
Wave 6 supplies Proposition 1.14. The original license follows.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- REPLAY CORE

/-! ## Replay of TaoCollatz.Basic.Collatz -/
section
set_option autoImplicit false

namespace TaoCollatz

/-- The Collatz map (paper (1.1)): `3N+1` on odds, `N/2` on evens. -/
def col (N : ℕ) : ℕ := if N % 2 = 1 then 3 * N + 1 else N / 2

/-- `Colmin(N)`, the least value attained by the Collatz orbit of `N`. -/
noncomputable def colMin (N : ℕ) : ℕ := sInf (Set.range fun k => col^[k] N)

/-- Odd part of `N`: divide out the exact power of 2. -/
def oddPart (N : ℕ) : ℕ := N / 2 ^ (padicValNat 2 N)

/-- The Syracuse map (paper (1.1)): odd part of `3N+1`. -/
def syr (N : ℕ) : ℕ := oddPart (3 * N + 1)

/-- `Syrmin(N)`, the least value attained by the Syracuse orbit of `N`. -/
noncomputable def syrMin (N : ℕ) : ℕ := sInf (Set.range fun k => syr^[k] N)

/-- `2 ^ (padicValNat 2 N)` divides `N`. -/
theorem pow_padicValNat_two_dvd (N : ℕ) : 2 ^ (padicValNat 2 N) ∣ N := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 N

/-- Extracting the exact 2-power recovers `N`. -/
theorem two_pow_mul_oddPart (N : ℕ) : 2 ^ (padicValNat 2 N) * oddPart N = N :=
  Nat.mul_div_cancel' (pow_padicValNat_two_dvd N)

/-- The odd part is odd whenever `N` is positive. -/
theorem oddPart_odd {N : ℕ} (hN : 0 < N) : oddPart N % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (oddPart N) with h | h
  · -- if `oddPart N` were even, `2 ^ (v+1)` would divide `N`, contradiction
    exfalso
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    apply pow_succ_multiplicity_not_dvd (p := 2) hN.ne'
    rw [← Nat.padicValNat_def]
    have hNeq : 2 ^ padicValNat 2 N * oddPart N = N := two_pow_mul_oddPart N
    exact ⟨k, by rw [pow_succ, mul_assoc, ← hk, hNeq]⟩
  · exact h

/-- The Syracuse map lands on odd numbers. -/
theorem syr_odd {N : ℕ} (_hN : N % 2 = 1) : syr N % 2 = 1 :=
  oddPart_odd (by positivity)

/-- Unconditional single-step identity (the version the (1.7) induction consumes). -/
theorem two_pow_val_mul_syr' (M : ℕ) :
    2 ^ padicValNat 2 (3 * M + 1) * syr M = 3 * M + 1 :=
  two_pow_mul_oddPart (3 * M + 1)

/-- `padicValNat 2` vanishes on odd numbers. -/
theorem padicValNat_two_of_odd {a : ℕ} (h : a % 2 = 1) : padicValNat 2 a = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero]; omega)

/-- The odd part of an odd number is itself. -/
theorem oddPart_of_odd {a : ℕ} (h : a % 2 = 1) : oddPart a = a := by
  unfold oddPart; rw [padicValNat_two_of_odd h, pow_zero, Nat.div_one]

/-- Doubling shifts the 2-adic valuation by one. -/
theorem padicValNat_two_two_mul {a : ℕ} (ha : 0 < a) :
    padicValNat 2 (2 * a) = padicValNat 2 a + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h22 : padicValNat 2 2 = 1 := by rw [Nat.padicValNat_def]; exact Nat.Prime.multiplicity_self
  simp only [Nat.padicValNat_def] at h22 ⊢
  rw [Nat.multiplicity_mul (by norm_num) ha.ne', h22]; omega

/-- The odd part is invariant under doubling. -/
theorem oddPart_two_mul {a : ℕ} (ha : 0 < a) : oddPart (2 * a) = oddPart a := by
  have h1 : 2 ^ padicValNat 2 (2 * a) * oddPart (2 * a) = 2 * a := two_pow_mul_oddPart (2 * a)
  have h2 : 2 ^ padicValNat 2 a * oddPart a = a := two_pow_mul_oddPart a
  rw [padicValNat_two_two_mul ha, pow_succ] at h1
  have h3 : 2 ^ padicValNat 2 a * 2 * oddPart (2 * a) = 2 ^ padicValNat 2 a * 2 * oddPart a := by
    rw [h1, mul_comm (2 ^ padicValNat 2 a) 2, mul_assoc, h2]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h3

/-- `col` preserves positivity. -/
theorem col_pos {N : ℕ} (hN : 0 < N) : 0 < col N := by
  unfold col; split_ifs with h <;> omega

/-- Every Collatz iterate of a positive start is positive. -/
theorem col_iterate_pos {N : ℕ} (hN : 0 < N) : ∀ k, 0 < col^[k] N := by
  intro k; induction k with
  | zero => simpa using hN
  | succ k ih => rw [Function.iterate_succ_apply']; exact col_pos ih

/-- `col` halves down to the odd part in exactly `padicValNat 2 a` steps. -/
theorem col_iterate_oddPart : ∀ a : ℕ, 0 < a → col^[padicValNat 2 a] a = oddPart a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases hodd : a % 2 = 1
    · rw [padicValNat_two_of_odd hodd, Function.iterate_zero_apply, oddPart_of_odd hodd]
    · have ha2 : 0 < a / 2 := by omega
      have hlt : a / 2 < a := Nat.div_lt_self ha (by norm_num)
      have hxeq : 2 * (a / 2) = a := by omega
      have hval : padicValNat 2 a = padicValNat 2 (a / 2) + 1 := by
        conv_lhs => rw [← hxeq]
        rw [padicValNat_two_two_mul ha2]
      have hcol : col a = a / 2 := by unfold col; rw [ite_eq_right hodd]
      have hop : oddPart (a / 2) = oddPart a := by
        conv_rhs => rw [← hxeq]
        rw [oddPart_two_mul ha2]
      rw [hval, Function.iterate_succ_apply, hcol, ih (a / 2) hlt ha2, hop]

/-- **Fact A**: every Syracuse iterate of `oddPart N` is a Collatz iterate of `N`. -/
theorem col_reaches_syr {N : ℕ} (hN : 0 < N) :
    ∀ j, ∃ k, col^[k] N = syr^[j] (oddPart N) := by
  intro j
  induction j with
  | zero => exact ⟨padicValNat 2 N, by rw [col_iterate_oddPart N hN, Function.iterate_zero_apply]⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    set M := syr^[j] (oddPart N) with hM
    have hModd : M % 2 = 1 := by
      rw [hM]; cases j with
      | zero => rw [Function.iterate_zero_apply]; exact oddPart_odd hN
      | succ j' => rw [Function.iterate_succ_apply']; exact oddPart_odd (by positivity)
    refine ⟨padicValNat 2 (3 * M + 1) + 1 + k, ?_⟩
    calc col^[padicValNat 2 (3 * M + 1) + 1 + k] N
        = oddPart (3 * M + 1) := by
          rw [Function.iterate_add_apply, hk, Function.iterate_succ_apply,
            show col M = 3 * M + 1 from by unfold col; rw [ite_eq_left hModd],
            col_iterate_oddPart (3 * M + 1) (by positivity)]
      _ = syr M := rfl
      _ = syr^[j + 1] (oddPart N) := by
          rw [hM]; exact (Function.iterate_succ_apply' syr j (oddPart N)).symm

/-- **Invariant B**: the odd part of every Collatz iterate of `N` is a Syracuse iterate
of `oddPart N`. -/
theorem oddPart_col_iterate {N : ℕ} (hN : 0 < N) :
    ∀ k, ∃ j, oddPart (col^[k] N) = syr^[j] (oddPart N) := by
  intro k
  induction k with
  | zero => exact ⟨0, by rw [Function.iterate_zero_apply, Function.iterate_zero_apply]⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    set x := col^[k] N with hx
    have hxpos : 0 < x := by rw [hx]; exact col_iterate_pos hN k
    rw [Function.iterate_succ_apply']
    by_cases hodd : x % 2 = 1
    · refine ⟨j + 1, ?_⟩
      have hox : oddPart x = x := oddPart_of_odd hodd
      calc oddPart (col x) = oddPart (3 * x + 1) := by
              rw [show col x = 3 * x + 1 from by unfold col; rw [ite_eq_left hodd]]
        _ = syr x := rfl
        _ = syr (oddPart x) := by rw [hox]
        _ = syr^[j + 1] (oddPart N) := by
            rw [hj]; exact (Function.iterate_succ_apply' syr j (oddPart N)).symm
    · refine ⟨j, ?_⟩
      have hx2 : 0 < x / 2 := by omega
      have hxeq : 2 * (x / 2) = x := by omega
      have hop : oddPart (x / 2) = oddPart x := by
        conv_rhs => rw [← hxeq, oddPart_two_mul hx2]
      rw [show col x = x / 2 from by unfold col; rw [ite_eq_right hodd], hop, hj]

/-- Paper (1.2): the Collatz minimum equals the Syracuse minimum of the odd part. -/
theorem colMin_eq_syrMin_oddPart {N : ℕ} (hN : 0 < N) :
    colMin N = syrMin (oddPart N) := by
  apply le_antisymm
  · -- `colMin N ≤ syrMin (oddPart N)`: `syrMin` is attained and reachable by `col`.
    have hne : (Set.range fun j => syr^[j] (oddPart N)).Nonempty := ⟨oddPart N, 0, rfl⟩
    obtain ⟨j, hj⟩ := Nat.sInf_mem hne
    obtain ⟨k, hk⟩ := col_reaches_syr hN j
    have hmem : syrMin (oddPart N) ∈ Set.range fun k => col^[k] N := by
      refine ⟨k, ?_⟩
      show col^[k] N = syrMin (oddPart N)
      rw [hk]; exact hj
    exact Nat.sInf_le hmem
  · -- `syrMin (oddPart N) ≤ colMin N`: `colMin` is attained; its odd part is a `syr` iterate.
    have hne : (Set.range fun k => col^[k] N).Nonempty := ⟨N, 0, rfl⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem hne
    obtain ⟨j, hj⟩ := oddPart_col_iterate hN k
    have h1 : syr^[j] (oddPart N) ≤ col^[k] N := by
      rw [← hj]; unfold oddPart; exact Nat.div_le_self _ _
    calc syrMin (oddPart N) ≤ syr^[j] (oddPart N) := Nat.sInf_le ⟨j, rfl⟩
      _ ≤ col^[k] N := h1
      _ = colMin N := hk

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Basic.Valuation -/
section
set_option autoImplicit false

namespace TaoCollatz

open Finset

/-- Prefix sum `a_{[1,m]} = a₁ + ⋯ + a_m` (paper convention, 0-indexed here). -/
def pre {n : ℕ} (a : Fin n → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if h : i < n then a ⟨i, h⟩ else 0

/-- The `n`-Syracuse valuation vector `a⁽ⁿ⁾(N)`, paper (1.8):
`aᵢ = ν₂(3·syr^[i](N) + 1)`. -/
def valVec (N n : ℕ) : Fin n → ℕ := fun i => padicValNat 2 (3 * syr^[(i : ℕ)] N + 1)

/-- The D2 integerification `Fnat n a = 2^|a| · F_n(a) ∈ ℕ`, paper (1.5) scaled:
`∑ₘ 3^(n-1-m) · 2^(a_{[1,m]})`. -/
def fnat (n : ℕ) (a : Fin n → ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ pre a m

/-- Prefix sum of the valuations along the Syracuse orbit (the ℕ-indexed form of
`pre (valVec N n)`, used for the (1.7) induction). -/
def valSum (N n : ℕ) : ℕ := ∑ i ∈ Finset.range n, padicValNat 2 (3 * syr^[i] N + 1)

@[simp] theorem valSum_zero (N : ℕ) : valSum N 0 = 0 := by simp [valSum]

theorem valSum_succ (N n : ℕ) :
    valSum N (n + 1) = valSum N n + padicValNat 2 (3 * syr^[n] N + 1) := by
  unfold valSum; rw [Finset.sum_range_succ]

/-- `pre (valVec N n) m = valSum N m` whenever `m ≤ n` (the guard is satisfied). -/
theorem pre_valVec {N n m : ℕ} (hmn : m ≤ n) : pre (valVec N n) m = valSum N m := by
  unfold pre valSum valVec
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dite_eq_left (lt_of_lt_of_le hi hmn)]

/-- `fnat n (valVec N n)` expressed with the ℕ-indexed prefix sums. -/
theorem fnat_valVec (N n : ℕ) :
    fnat n (valVec N n) = ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m := by
  unfold fnat
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [pre_valVec (le_of_lt hm)]

/-- The recursion for the `Fnat` sum: peeling off the last prefix multiplies by 3
and adds the top-level `2^(valSum N n)`. -/
theorem fnatSum_succ (N n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), 3 ^ (n + 1 - 1 - m) * 2 ^ valSum N m)
      = 3 * (∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m) + 2 ^ valSum N n := by
  rw [Finset.sum_range_succ]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  have h1 : n + 1 - 1 - m = n - m := by omega
  have h2 : n - m = (n - 1 - m) + 1 := by omega
  rw [h1, h2, pow_succ]; ring

/-- Core induction for paper (1.7) × 2^|a|, in ℕ-indexed form. -/
theorem key_aux (N n : ℕ) :
    2 ^ valSum N n * syr^[n] N
      = 3 ^ n * N + ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : 2 ^ padicValNat 2 (3 * syr^[n] N + 1) * syr (syr^[n] N)
          = 3 * syr^[n] N + 1 := two_pow_val_mul_syr' (syr^[n] N)
      rw [valSum_succ, pow_add, Function.iterate_succ_apply', mul_assoc, hstep,
          mul_add, mul_one,
          show 2 ^ valSum N n * (3 * syr^[n] N) = 3 * (2 ^ valSum N n * syr^[n] N) from by ring,
          ih, fnatSum_succ, pow_succ]
      ring

/-- **Paper (1.7) × 2^|a|, entirely in ℕ (node C2's heart).** For odd `N`:
`2 ^ |a| · syr^[n] N = 3 ^ n · N + Fnat n a`, where `a = valVec N n`. -/
theorem syr_iterate_key (N n : ℕ) (_hN : N % 2 = 1) :
    2 ^ pre (valVec N n) n * syr^[n] N = 3 ^ n * N + fnat n (valVec N n) := by
  rw [pre_valVec (le_refl n), fnat_valVec]
  exact key_aux N n

/-- `valSum` is monotone in the length (all terms are nonnegative). -/
theorem valSum_mono (N : ℕ) {m n : ℕ} (h : m ≤ n) : valSum N m ≤ valSum N n := by
  unfold valSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => Nat.zero_le _)

/-- Geometric-sum bound in ℕ: `∑_{j<n} 3^j ≤ 3^n`. -/
theorem geom_three_le (n : ℕ) : (∑ j ∈ Finset.range n, 3 ^ j) ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc (∑ j ∈ Finset.range n, 3 ^ j) + 3 ^ n ≤ 3 ^ n + 3 ^ n := Nat.add_le_add_right ih _
      _ ≤ 3 ^ n * 3 := by omega

/-- Reflected geometric-sum bound: `∑_{m<n} 3^{n-1-m} ≤ 3^n` (the `fnat` head coefficients). -/
theorem sum_three_pow_reflect_le (n : ℕ) :
    (∑ m ∈ Finset.range n, 3 ^ (n - 1 - m)) ≤ 3 ^ n := by
  rw [Finset.sum_range_reflect (fun j => 3 ^ j) n]
  exact geom_three_le n

/-- **`fnat` upper bound via the top valuation.** Since every prefix sum `valSum N m ≤ valSum N n`
(for `m ≤ n`) and `∑_{m<n} 3^{n-1-m} ≤ 3^n`:
`fnat n (valVec N n) ≤ 2^{valSum N n} · 3^n`. -/
theorem fnat_valVec_le (N n : ℕ) : fnat n (valVec N n) ≤ 2 ^ valSum N n * 3 ^ n := by
  rw [fnat_valVec]
  calc (∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N m)
      ≤ ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) * 2 ^ valSum N n := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_range] at hm
        gcongr
        exact valSum_mono N hm.le
    _ = 2 ^ valSum N n * ∑ m ∈ Finset.range n, 3 ^ (n - 1 - m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 2 ^ valSum N n * 3 ^ n := by
        exact Nat.mul_le_mul_left _ (sum_three_pow_reflect_le n)

theorem syr_descent_bound (N n : ℕ) (hN : N % 2 = 1) :
    2 ^ valSum N n * syr^[n] N ≤ 3 ^ n * N + 2 ^ valSum N n * 3 ^ n := by
  have hp : pre (valVec N n) n = valSum N n := pre_valVec (le_refl n)
  have hkey := syr_iterate_key N n hN
  rw [hp] at hkey
  rw [hkey]
  exact Nat.add_le_add_left (fnat_valVec_le N n) _

/-- The affine map `Aff_a(N) = (3^n·N + Fnat n a) / 2^(a_{[1,n]})` (paper (1.3),
guarded by the divisibility). -/
noncomputable def Aff (N n : ℕ) (a : Fin n → ℕ) : ℕ :=
  (3 ^ n * N + fnat n a) / 2 ^ pre a n

private def initVec {n : ℕ} (a : Fin (n + 1) → ℕ) : Fin n → ℕ :=
  fun i => a i.castSucc

private theorem pre_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) (m : ℕ) (hm : m ≤ n) :
    pre a m = pre (initVec a) m := by
  unfold pre initVec
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hin : i < n := lt_of_lt_of_le hi hm
  rw [dite_eq_left (lt_trans hin (Nat.lt_succ_self n)), dite_eq_left hin]
  congr

private theorem pre_succ_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) :
    pre a (n + 1) = pre (initVec a) n + a (Fin.last n) := by
  unfold pre
  rw [Finset.sum_range_succ]
  have hn : n < n + 1 := Nat.lt_succ_self n
  rw [dite_eq_left hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dite_eq_left (lt_trans hi hn), dite_eq_left hi]
  rfl

private theorem fnat_succ_initVec {n : ℕ} (a : Fin (n + 1) → ℕ) :
    fnat (n + 1) a = 3 * fnat n (initVec a) + 2 ^ pre (initVec a) n := by
  unfold fnat
  rw [Finset.sum_range_succ]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, one_mul, pre_initVec a n (le_refl n), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [pre_initVec a m (le_of_lt hm)]
  have h1 : n + 1 - 1 - m = (n - 1 - m) + 1 := by omega
  rw [h1, pow_succ]
  ring

/-- The integerified affine offset is odd for every nonempty positive valuation vector. -/
theorem fnat_mod_two_of_pos {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    fnat n a % 2 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp [fnat]
  | succ n ih =>
      rw [fnat_succ_initVec]
      have hb : ∀ i, 1 ≤ initVec a i := fun i => ha i.castSucc
      have hpre : n ≤ pre (initVec a) n := by
        unfold pre
        calc
          n = ∑ _i ∈ Finset.range n, 1 := by simp
          _ ≤ ∑ i ∈ Finset.range n,
              if h : i < n then initVec a ⟨i, h⟩ else 0 := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_range] at hi
            rw [dite_eq_left hi]
            exact hb ⟨i, hi⟩
      rw [ite_eq_right (by omega), Nat.add_mod, Nat.mul_mod, ih (initVec a) hb]
      by_cases hn : n = 0
      · subst n
        simp [pre]
      · rw [ite_eq_right hn]
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hpow : 2 ^ pre (initVec a) n % 2 = 0 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_trans hn1 hpre)
          rw [hk, pow_add]
          norm_num
        rw [hpow]

private theorem padicValNat_two_eq_of_mul_odd {x k q : ℕ} (h : 2 ^ k * q = x)
    (hq : q % 2 = 1) : padicValNat 2 x = k := by
  have hx : x ≠ 0 := by
    intro hx0
    have hq0 : q ≠ 0 := by omega
    exact (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) hq0) (h.trans hx0)
  rw [Nat.padicValNat_def]
  apply le_antisymm
  · by_contra hn
    have hk : k + 1 ≤ multiplicity 2 x := by omega
    have hd := (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := k + 1) (n := x)
      (by omega) hx).2 hk
    obtain ⟨c, hc⟩ := hd
    have heq : 2 ^ k * q = 2 ^ (k + 1) * c := h.trans hc
    have hc' : 2 * c = q := by
      have hp : 0 < 2 ^ k := by positivity
      simp only [pow_succ] at heq
      nlinarith
    omega
  · exact (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := k) (n := x)
      (by omega) hx).1 ⟨q, h.symm⟩

private theorem valVec_unique_of (n : ℕ) : ∀ (N : ℕ), N % 2 = 1 →
    ∀ (a : Fin n → ℕ), (∀ i, 1 ≤ a i) →
      (2 ^ pre a n ∣ 3 ^ n * N + fnat n a ∧ Aff N n a % 2 = 1) →
      a = valVec N n := by
  induction n with
  | zero =>
      intro N hN a ha h
      funext i
      exact i.elim0
  | succ n ih =>
      intro N hN a ha h
      let b : Fin n → ℕ := initVec a
      let S := pre b n
      let x := a (Fin.last n)
      let E := 3 ^ n * N + fnat n b
      let q := Aff N (n + 1) a
      have hq : q % 2 = 1 := h.2
      have hfactor : 2 ^ pre a (n + 1) * q = 3 ^ (n + 1) * N + fnat (n + 1) a := by
        exact Nat.mul_div_cancel' h.1
      have hfactor' : 2 ^ S * (2 ^ x * q) = 2 ^ S + 3 * E := by
        dsimp [S, x, E, q] at *
        rw [pre_succ_initVec, pow_add, fnat_succ_initVec, pow_succ] at hfactor
        nlinarith
      have hd3E : 2 ^ S ∣ 3 * E := by
        have hxq : 1 ≤ 2 ^ x * q := by
          have hqpos : 0 < q := by omega
          have : 0 < 2 ^ x * q := Nat.mul_pos (by positivity) hqpos
          omega
        have hsplit : 2 ^ x * q = (2 ^ x * q - 1) + 1 := by omega
        refine ⟨2 ^ x * q - 1, ?_⟩
        rw [hsplit, mul_add, mul_one] at hfactor'
        omega
      have hdE : 2 ^ S ∣ E := by
        exact ((by decide : Nat.Coprime 2 3).pow_left S).dvd_of_dvd_mul_left hd3E
      let M := E / 2 ^ S
      have hEM : 2 ^ S * M = E := Nat.mul_div_cancel' hdE
      have hlastFactor : 2 ^ x * q = 3 * M + 1 := by
        have hp : 0 < 2 ^ S := by positivity
        nlinarith [hfactor', hEM]
      have hx : 1 ≤ x := ha (Fin.last n)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hx
      have hMmod : M % 2 = 1 := by
        have hd2 : 2 ∣ 3 * M + 1 := by
          refine ⟨2 ^ k * q, ?_⟩
          rw [← hlastFactor, hk, pow_add]
          ring
        have hz := Nat.dvd_iff_mod_eq_zero.mp hd2
        omega
      have hAffM : Aff N n b = M := by
        unfold Aff
        dsimp [S, E, M] at hEM ⊢
      have hbcond : 2 ^ pre b n ∣ 3 ^ n * N + fnat n b ∧ Aff N n b % 2 = 1 := by
        constructor
        · exact hdE
        · rw [hAffM]
          exact hMmod
      have hbpos : ∀ i, 1 ≤ b i := fun i => ha i.castSucc
      have hb : b = valVec N n := ih N hN b hbpos hbcond
      have hMorb : M = syr^[n] N := by
        have hkey := syr_iterate_key N n hN
        rw [← hb] at hkey
        have hEM' : 2 ^ pre b n * M = 3 ^ n * N + fnat n b := by
          simpa [S, E] using hEM
        exact Nat.eq_of_mul_eq_mul_left (by positivity) (hEM'.trans hkey.symm)
      have hxval : x = padicValNat 2 (3 * syr^[n] N + 1) := by
        rw [← hMorb]
        exact (padicValNat_two_eq_of_mul_odd hlastFactor hq).symm
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [x, valVec] using hxval
      · simpa [b, initVec, valVec] using congrFun hb j

/-- Every Syracuse iterate of an odd natural number is odd. -/
theorem syr_iterate_odd (N n : ℕ) (hN : N % 2 = 1) : syr^[n] N % 2 = 1 := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact syr_odd ih

/-- **Lemma 2.1 (uniqueness).** For odd `N`, among vectors with every step `≥ 1`,
`valVec N n` is the unique one making the guarded affine value odd. -/
theorem valVec_unique (N n : ℕ) (hN : N % 2 = 1) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (2 ^ pre a n ∣ 3 ^ n * N + fnat n a ∧ Aff N n a % 2 = 1) ↔ a = valVec N n := by
  constructor
  · exact valVec_unique_of n N hN a ha
  · intro haeq
    subst a
    have hkey := syr_iterate_key N n hN
    constructor
    · exact ⟨syr^[n] N, hkey.symm⟩
    · unfold Aff
      rw [← hkey]
      rw [Nat.mul_comm (2 ^ pre (valVec N n) n) (syr^[n] N),
        Nat.mul_div_left _ (by positivity)]
      exact syr_iterate_odd N n hN

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Prob.Basic -/
section
set_option autoImplicit false

open scoped ENNReal

namespace PMF

variable {α : Type*}

/-- Change of variables for `∑' b, (p.bind f) b * g b` (ℝ≥0∞: no summability side
conditions; Fubini and scalar-pull are unconditional). -/
theorem tsum_bind_mul {β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b, (p.bind f) b * g b = ∑' a, p a * ∑' b, f a b * g b := by
  simp only [PMF.bind_apply]
  calc ∑' b, (∑' a, p a * f a b) * g b
      = ∑' b, ∑' a, p a * f a b * g b :=
        tsum_congr fun b => ENNReal.tsum_mul_right.symm
    _ = ∑' a, ∑' b, p a * f a b * g b := tsum_comm
    _ = ∑' a, p a * ∑' b, f a b * g b := tsum_congr fun a => by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => mul_assoc _ _ _

/-- Pushforward change of variables: `∑' b, (p.map φ) b * g b = ∑' a, p a * g (φ a)`. -/
theorem tsum_map_mul {β : Type*} (p : PMF α) (φ : α → β) (g : β → ℝ≥0∞) :
    ∑' b, (p.map φ) b * g b = ∑' a, p a * g (φ a) := by
  rw [PMF.map, tsum_bind_mul]
  refine tsum_congr fun a => ?_
  congr 1
  rw [tsum_eq_single (φ a) (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply]

/-- Total variation distance (D1 form): `∑' a, |p a − q a|` over reals. -/
noncomputable def dTV (p q : PMF α) : ℝ := ∑' a, |(p a).toReal - (q a).toReal|

/-- Expectation of a real observable `f` under `p` (D1 form). -/
noncomputable def expect (p : PMF α) (f : α → ℝ) : ℝ := ∑' a, (p a).toReal * f a

/-- The `n`-fold iid product of `p`, as a `PMF (Fin n → α)`. -/
noncomputable def iid (p : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure (fun i => i.elim0)
  | n + 1 => p.bind fun a => (iid p n).map (Fin.cons a)

/-- Peel one coordinate off an `iid` vector tsum: the head is a fresh `p`-draw, the
tail restarts as `iid n` under `Fin.cons`. -/
theorem tsum_iid_succ_mul (p : PMF α) (n : ℕ) (h : (Fin (n + 1) → α) → ℝ≥0∞) :
    ∑' v : Fin (n + 1) → α, (p.iid (n + 1)) v * h v
      = ∑' a, p a * ∑' w : Fin n → α, (p.iid n) w * h (Fin.cons a w) := by
  rw [show p.iid (n + 1) = p.bind fun a => (p.iid n).map (Fin.cons a) from rfl,
    tsum_bind_mul]
  exact tsum_congr fun a => by rw [tsum_map_mul]

/-- The `iid 0` tsum collapses: the empty vector has full mass. -/
theorem tsum_iid_zero_mul (p : PMF α) (h : (Fin 0 → α) → ℝ≥0∞) :
    ∑' v : Fin 0 → α, (p.iid 0) v * h v = h (fun i => i.elim0) := by
  rw [tsum_eq_single (fun i => i.elim0)
    (fun v hv => absurd (funext fun i => i.elim0) hv)]
  rw [show p.iid 0 = PMF.pure (fun i => i.elim0) from rfl]
  simp [PMF.pure_apply]

/-- `toReal` bridge for a PMF-weighted `ofReal` tsum (no side conditions beyond
pointwise nonnegativity: every term is finite). -/
theorem toReal_tsum_mul_ofReal (p : PMF α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑' x, p x * ENNReal.ofReal (f x)).toReal = ∑' x, (p x).toReal * f x := by
  rw [ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top (p.apply_ne_top x) ENNReal.ofReal_ne_top)]
  exact tsum_congr fun x => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf x)]

/-- Paper (1.10), indicator/expectation form: the difference of event probabilities
under `p` and `q` is controlled by their total variation. -/
theorem abs_expect_indicator_sub_le_dTV (p q : PMF α) (E : Set α) :
    |p.expect (Set.indicator E 1) - q.expect (Set.indicator E 1)| ≤ p.dTV q := by
  have hp : Summable fun a => (p a).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have hq : Summable fun a => (q a).toReal :=
    ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)
  have hnn : ∀ (r : PMF α) (a : α), 0 ≤ (r a).toReal * Set.indicator E 1 a := fun r a =>
    mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) a)
  have hle : ∀ (r : PMF α) (a : α), (r a).toReal * Set.indicator E 1 a ≤ (r a).toReal := by
    intro r a
    by_cases h : a ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h, ENNReal.toReal_nonneg]
  have hpE : Summable fun a => (p a).toReal * Set.indicator E 1 a :=
    Summable.of_nonneg_of_le (hnn p) (hle p) hp
  have hqE : Summable fun a => (q a).toReal * Set.indicator E 1 a :=
    Summable.of_nonneg_of_le (hnn q) (hle q) hq
  have hkey : ∀ a,
      |(p a).toReal * Set.indicator E 1 a - (q a).toReal * Set.indicator E 1 a|
        ≤ |(p a).toReal - (q a).toReal| := by
    intro a
    rw [← sub_mul, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    by_cases h : a ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  unfold expect dTV
  rw [← hpE.tsum_sub hqE]
  calc |∑' a, ((p a).toReal * Set.indicator E 1 a - (q a).toReal * Set.indicator E 1 a)|
      ≤ ∑' a, |(p a).toReal * Set.indicator E 1 a - (q a).toReal * Set.indicator E 1 a| := by
        have h := norm_tsum_le_tsum_norm
          (f := fun a => (p a).toReal * Set.indicator E 1 a
            - (q a).toReal * Set.indicator E 1 a)
          (by simpa only [Real.norm_eq_abs] using (hpE.sub hqE).abs)
        simpa only [Real.norm_eq_abs] using h
    _ ≤ ∑' a, |(p a).toReal - (q a).toReal| :=
        ((hpE.sub hqE).abs).tsum_le_tsum hkey ((hp.sub hq).abs)

/-- The pointwise mass of an iid vector factorizes as the product of coordinate masses. -/
theorem iid_apply_eq_prod (p : PMF α) (n : Nat) (v : Fin n → α) :
    p.iid n v = ∏ i, p (v i) := by
  classical
  induction n with
  | zero =>
      have hv : v = fun i : Fin 0 => i.elim0 := by
        funext i
        exact i.elim0
      subst v
      rw [show p.iid 0 = PMF.pure (fun i : Fin 0 => i.elim0) from rfl]
      simp [PMF.pure_apply]
  | succ n ih =>
      rw [show p.iid (n + 1) = p.bind fun a => (p.iid n).map (Fin.cons a) from rfl,
        PMF.bind_apply]
      rw [tsum_eq_single (v 0)]
      · rw [PMF.map_apply]
        rw [tsum_eq_single (Fin.tail v)]
        · rw [ite_eq_left (Fin.cons_self_tail v).symm, ih, Fin.prod_univ_succ]
          congr 1
        · intro w hw
          rw [ite_eq_right]
          intro heq
          apply hw
          funext j
          exact (congrFun heq j.succ).symm
      · intro a ha
        rw [PMF.map_apply]
        rw [mul_eq_zero]
        right
        apply tsum_eq_zero_iff.mpr
        intro w
        rw [ite_eq_right]
        intro heq
        apply ha
        exact (congrFun heq 0).symm

end PMF

end


/-! ## Replay of TaoCollatz.Prob.Geometric -/
section
set_option autoImplicit false

open scoped ENNReal NNReal

namespace TaoCollatz

/-- Reindex a `∑'` over ℕ whose zeroth term is suppressed to a shifted `∑'`. -/
theorem tsum_ite_zero_eq_succ (g : ℕ → ℝ≥0∞) :
    ∑' a : ℕ, (if a = 0 then 0 else g a) = ∑' n : ℕ, g (n + 1) := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]; simp

/-- `Geom(2)`: `P(a) = 2⁻ᵃ` for `a ≥ 1` (paper Def 1.7). -/
noncomputable def geomHalf : PMF ℕ :=
  ⟨fun a => if a = 0 then 0 else 2⁻¹ ^ a, by
    have h : ∑' a : ℕ, (if a = 0 then (0 : ℝ≥0∞) else 2⁻¹ ^ a) = 1 := by
      rw [tsum_ite_zero_eq_succ (fun a => (2⁻¹ : ℝ≥0∞) ^ a),
        ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]
    rw [← h]; exact CompleteLattice.summable.hasSum⟩

/-- Pointwise mass of `geomHalf`. -/
theorem geomHalf_apply (a : ℕ) : geomHalf a = if a = 0 then 0 else 2⁻¹ ^ a := rfl

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Syracuse.SyracRV -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- `Syrac(ℤ/3ⁿℤ)`, paper (1.26) reversed form: pushforward of `Geom(2)ⁿ` under
`a ↦ ∑ⱼ 3ʲ · 2⁻⁽ᵃ¹⁺⋯⁺ᵃⱼ⁺¹⁾` in `ZMod (3ⁿ)`. -/
noncomputable def syracZ (n : ℕ) : PMF (ZMod (3 ^ n)) :=
  (PMF.iid geomHalf n).map fun a =>
    ∑ j ∈ Finset.range n, (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre a (j + 1)

/-- `pre a m` as a plain ℕ-indexed summand (the `dite`-guarded coordinate). -/
private def preNat {n : ℕ} (a : Fin n → ℕ) (i : ℕ) : ℕ :=
  if h : i < n then a ⟨i, h⟩ else 0

private theorem pre_eq_sum_preNat {n : ℕ} (a : Fin n → ℕ) (m : ℕ) :
    pre a m = ∑ i ∈ Finset.range m, preNat a i := rfl

/-- The prefix-`k` marginal of an iid vector is again iid: pushing `p.iid n` forward
under restriction to the first `k` coordinates (`· ∘ Fin.castLE`) gives `p.iid k`. -/
theorem iid_map_castLE {α : Type*} (p : PMF α) :
    ∀ (k n : ℕ) (h : k ≤ n),
      (p.iid n).map (fun a : Fin n → α => a ∘ Fin.castLE h) = p.iid k := by
  intro k
  induction k with
  | zero =>
      intro n _
      -- target `Fin 0 → α` is a subsingleton: the map is constant.
      rw [show (fun a : Fin n → α => a ∘ Fin.castLE (Nat.zero_le n))
            = Function.const _ (fun i : Fin 0 => i.elim0) from by
          funext a; funext i; exact i.elim0]
      rw [PMF.map_const]
      rfl
  | succ k ih =>
      intro n h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h' : k ≤ m := Nat.succ_le_succ_iff.mp h
      -- cons/castLE commutation: restricting `cons a0 w` to `k+1` prefix = `cons a0`
      -- of the `k`-prefix restriction of `w`.
      have hcons : ∀ (a0 : α) (w : Fin m → α),
          (Fin.cons a0 w : Fin (m + 1) → α) ∘ Fin.castLE h
            = Fin.cons a0 (w ∘ Fin.castLE h') := by
        intro a0 w
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp only [Function.comp_apply]
          rw [show Fin.castLE h (0 : Fin (k + 1)) = (0 : Fin (m + 1)) from by
            apply Fin.ext; simp, Fin.cons_zero, Fin.cons_zero]
        · simp only [Function.comp_apply]
          rw [show Fin.castLE h j.succ = (Fin.castLE h' j).succ from by
            apply Fin.ext; simp, Fin.cons_succ, Fin.cons_succ, Function.comp_apply]
      rw [show p.iid (m + 1) = p.bind fun a0 => (p.iid m).map (Fin.cons a0) from rfl,
        PMF.map_bind, show p.iid (k + 1) = p.bind fun a0 => (p.iid k).map (Fin.cons a0) from rfl]
      congr 1
      funext a0
      rw [PMF.map_comp, show (fun a : Fin (m + 1) → α => a ∘ Fin.castLE h) ∘ Fin.cons a0
          = Fin.cons a0 ∘ (fun w : Fin m → α => w ∘ Fin.castLE h') from by
        funext w; exact hcons a0 w, ← PMF.map_comp, ih m h']

/-- Paper (1.22): reducing `Syrac(ℤ/3ⁿℤ)` mod `3ᵏ` gives `Syrac(ℤ/3ᵏℤ)`. -/
theorem syracZ_map_cast {k n : ℕ} (hkn : k ≤ n) :
    (syracZ n).map (ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k))) = syracZ k := by
  set φ := ZMod.castHom (pow_dvd_pow 3 hkn) (ZMod (3 ^ k)) with hφ
  -- `2` is a unit mod `3ⁿ` and mod `3ᵏ`.
  have hunit : ∀ r : ℕ, (2 : ZMod (3 ^ r)) * (2 : ZMod (3 ^ r))⁻¹ = 1 := by
    intro r
    apply ZMod.mul_inv_of_unit
    rw [show (2 : ZMod (3 ^ r)) = ((2 : ℕ) : ZMod (3 ^ r)) from by norm_cast,
      ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right r (by decide)
  have hphi3 : φ (3 : ZMod (3 ^ n)) = (3 : ZMod (3 ^ k)) := map_ofNat φ 3
  have hphi2 : φ ((2 : ZMod (3 ^ n))⁻¹) = (2 : ZMod (3 ^ k))⁻¹ := by
    have h1 : (2 : ZMod (3 ^ k)) * φ ((2 : ZMod (3 ^ n))⁻¹) = 1 := by
      rw [show (2 : ZMod (3 ^ k)) = φ 2 from (map_ofNat φ 2).symm, ← map_mul, hunit n, map_one]
    calc φ ((2 : ZMod (3 ^ n))⁻¹)
        = 1 * φ ((2 : ZMod (3 ^ n))⁻¹) := (one_mul _).symm
      _ = ((2 : ZMod (3 ^ k))⁻¹ * 2) * φ ((2 : ZMod (3 ^ n))⁻¹) := by
          rw [mul_comm ((2 : ZMod (3 ^ k))⁻¹) 2, hunit k]
      _ = (2 : ZMod (3 ^ k))⁻¹ * ((2 : ZMod (3 ^ k)) * φ ((2 : ZMod (3 ^ n))⁻¹)) := by ring
      _ = (2 : ZMod (3 ^ k))⁻¹ := by rw [h1, mul_one]
  -- `3^j = 0` in `ZMod (3ᵏ)` for `j ≥ k`.
  have h3zero : ∀ j, k ≤ j → (3 : ZMod (3 ^ k)) ^ j = 0 := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, show (3 : ZMod (3 ^ k)) ^ k = ((3 ^ k : ℕ) : ZMod (3 ^ k)) from by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  -- prefix sums are unchanged by the restriction on the first `k` coordinates.
  have hpre : ∀ (a : Fin n → ℕ) (j : ℕ), j + 1 ≤ k →
      pre (a ∘ Fin.castLE hkn) (j + 1) = pre a (j + 1) := by
    intro a j hj
    rw [pre_eq_sum_preNat, pre_eq_sum_preNat]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hik : i < k := by omega
    have hin : i < n := lt_of_lt_of_le hik hkn
    unfold preNat
    rw [dite_eq_left hik, dite_eq_left hin]
    show a (Fin.castLE hkn ⟨i, hik⟩) = a ⟨i, hin⟩
    congr 1
  -- truncation: `φ (F_n a) = F_k (a ∘ castLE)`.
  have htrunc : ∀ a : Fin n → ℕ,
      φ (∑ j ∈ Finset.range n,
            (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre a (j + 1))
        = ∑ j ∈ Finset.range k,
            (3 : ZMod (3 ^ k)) ^ j * (2 : ZMod (3 ^ k))⁻¹ ^ pre (a ∘ Fin.castLE hkn) (j + 1) := by
    intro a
    rw [map_sum]
    -- push `φ` through each term.
    have hterm : ∀ j, φ ((3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre a (j + 1))
        = (3 : ZMod (3 ^ k)) ^ j * (2 : ZMod (3 ^ k))⁻¹ ^ pre a (j + 1) := by
      intro j
      rw [map_mul, map_pow, map_pow, hphi3, hphi2]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    -- split `range n` into `range k` and the vanishing tail.
    rw [← Finset.sum_range_add_sum_Ico _ hkn]
    rw [show (∑ j ∈ Finset.Ico k n,
          (3 : ZMod (3 ^ k)) ^ j * (2 : ZMod (3 ^ k))⁻¹ ^ pre a (j + 1)) = 0 from by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [h3zero j hj.1, zero_mul]]
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hpre a j (by omega)]
  -- assembly.
  unfold syracZ
  rw [PMF.map_comp,
    show (φ ∘ fun a : Fin n → ℕ =>
          ∑ j ∈ Finset.range n,
            (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre a (j + 1))
        = (fun a' : Fin k → ℕ =>
              ∑ j ∈ Finset.range k,
                (3 : ZMod (3 ^ k)) ^ j * (2 : ZMod (3 ^ k))⁻¹ ^ pre a' (j + 1))
            ∘ (fun a : Fin n → ℕ => a ∘ Fin.castLE hkn) from by
      funext a; exact htrunc a,
    ← PMF.map_comp, iid_map_castLE]

/-- Peeling the head coordinate off a prefix sum: `pre a (m+1) = a 0 + pre (tail a) m`. -/
private theorem pre_succ_tail {n : ℕ} (a : Fin (n + 1) → ℕ) (m : ℕ) :
    pre a (m + 1) = a 0 + pre (Fin.tail a) m := by
  rw [pre_eq_sum_preNat, pre_eq_sum_preNat, Finset.sum_range_succ']
  have h0 : preNat a 0 = a 0 := by
    unfold preNat; rw [dite_eq_left (Nat.succ_pos n)]; rfl
  have hshift : ∀ i ∈ Finset.range m, preNat a (i + 1) = preNat (Fin.tail a) i := by
    intro i _
    unfold preNat Fin.tail
    by_cases hi : i < n
    · rw [dite_eq_left (by omega : i + 1 < n + 1), dite_eq_left hi]; rfl
    · rw [dite_eq_right (by omega : ¬ i + 1 < n + 1), dite_eq_right hi]
  rw [Finset.sum_congr rfl hshift, h0, add_comm]

/-- Reversal splits a prefix sum: the first `m` reversed coordinates plus the first
`n - m` forward coordinates cover the whole vector. (Exchangeability's ℕ backbone.) -/
theorem pre_comp_rev {n : ℕ} (a : Fin n → ℕ) {m : ℕ} (hm : m ≤ n) :
    pre (a ∘ Fin.rev) m + pre a (n - m) = pre a n := by
  rw [pre_eq_sum_preNat, pre_eq_sum_preNat, pre_eq_sum_preNat]
  -- Rewrite the reversed summand into `preNat a (n-1-i)`.
  have hrev : ∀ i ∈ Finset.range m, preNat (a ∘ Fin.rev) i = preNat a (n - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hin : i < n := lt_of_lt_of_le hi hm
    have hni : n - 1 - i < n := by omega
    unfold preNat
    rw [dite_eq_left hin, dite_eq_left hni]
    show a (Fin.rev ⟨i, hin⟩) = a ⟨n - 1 - i, hni⟩
    congr 1
    apply Fin.ext
    rw [Fin.val_rev]
    show n - (i + 1) = n - 1 - i
    omega
  rw [Finset.sum_congr rfl hrev]
  -- Reindex `∑_{i<m} preNat a (n-1-i)` to `∑_{i<m} preNat a (n-m+i)` (reflection).
  have hreflect : (∑ i ∈ Finset.range m, preNat a (n - 1 - i))
      = ∑ i ∈ Finset.range m, preNat a (n - m + i) := by
    rw [← Finset.sum_range_reflect (fun i => preNat a (n - m + i)) m]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [hreflect]
  -- `∑_{i<m} preNat a (n-m+i) = ∑_{Ico (n-m) n} preNat a`, then merge with `[0, n-m)`.
  have hIco : (∑ i ∈ Finset.range m, preNat a (n - m + i))
      = ∑ i ∈ Finset.Ico (n - m) n, preNat a i := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hm]
  rw [hIco, add_comm, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le n m), Finset.range_eq_Ico]

/-- The reversal map on `iid` vectors preserves the law (exchangeability of iid). -/
theorem iid_map_rev {α : Type*} (p : PMF α) (n : ℕ) :
    (p.iid n).map (fun a => a ∘ Fin.rev) = p.iid n := by
  classical
  ext v
  rw [PMF.map_apply, tsum_eq_single (v ∘ Fin.rev)]
  · rw [ite_eq_left, PMF.iid_apply_eq_prod, PMF.iid_apply_eq_prod]
    · exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => by
        rw [Function.comp_apply, Fin.revPerm_apply])
    · funext i; show v i = v (Fin.rev (Fin.rev i)); rw [Fin.rev_rev]
  · intro a ha
    rw [ite_eq_right]
    intro heq
    apply ha
    funext i
    have := congrFun heq (Fin.rev i)
    simpa [Function.comp, Fin.rev_rev] using this.symm

/-- Paper (1.21) bridge: the reversed form agrees in law with the `fnat`-based offset
form `a ↦ (Fnat n a) · 2⁻⁽ᵃ¹⁺⋯⁺ᵃⁿ⁾` in `ZMod (3ⁿ)`. -/
theorem syracZ_eq_rev_fnat (n : ℕ) :
    syracZ n
      = (PMF.iid geomHalf n).map
          (fun a => (fnat n a : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ ^ pre a n) := by
  -- `2` is a unit mod `3ⁿ`, so `2 * 2⁻¹ = 1`.
  have hunit : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 := by
    apply ZMod.mul_inv_of_unit
    rw [show (2 : ZMod (3 ^ n)) = ((2 : ℕ) : ZMod (3 ^ n)) from by norm_cast,
      ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n (by decide)
  -- Pointwise: `g b = f (b ∘ rev)` where `f` is the (1.26)-reversed summand.
  have hkey : ∀ b : Fin n → ℕ,
      (fnat n b : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ ^ pre b n
        = ∑ j ∈ Finset.range n,
            (3 : ZMod (3 ^ n)) ^ j
              * (2 : ZMod (3 ^ n))⁻¹ ^ pre (b ∘ Fin.rev) (j + 1) := by
    intro b
    rw [fnat, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    -- Left summand at reflected index `n-1-j`.
    have hj' : n - 1 - (n - 1 - j) = j := by omega
    rw [hj', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    -- Additive exponent identity: `pre (b∘rev) (j+1) + pre b (n-1-j) = pre b n`.
    have hsplit : pre (b ∘ Fin.rev) (j + 1) + pre b (n - 1 - j) = pre b n := by
      have := pre_comp_rev b (m := j + 1) (by omega)
      rwa [show n - (j + 1) = n - 1 - j from by omega] at this
    -- `3^j * 2^(pre b (n-1-j)) * (2⁻¹)^(pre b n) = 3^j * (2⁻¹)^(pre (b∘rev) (j+1))`.
    rw [mul_assoc]
    congr 1
    set P := pre b (n - 1 - j)
    set Q := pre (b ∘ Fin.rev) (j + 1)
    rw [← hsplit, pow_add,
      show (2 : ZMod (3 ^ n)) ^ P * ((2 : ZMod (3 ^ n))⁻¹ ^ Q * (2 : ZMod (3 ^ n))⁻¹ ^ P)
        = ((2 : ZMod (3 ^ n)) ^ P * (2 : ZMod (3 ^ n))⁻¹ ^ P) * (2 : ZMod (3 ^ n))⁻¹ ^ Q from by
          ring,
      ← mul_pow, hunit, one_pow, one_mul]
  -- Assemble via reversal-invariance of the iid law: `G = F ∘ (·∘rev)`.
  have hGF :
      (fun a : Fin n → ℕ => (fnat n a : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ ^ pre a n)
        = ((fun b : Fin n → ℕ =>
              ∑ j ∈ Finset.range n,
                (3 : ZMod (3 ^ n)) ^ j * (2 : ZMod (3 ^ n))⁻¹ ^ pre b (j + 1))
            ∘ (fun a : Fin n → ℕ => a ∘ Fin.rev)) := funext hkey
  unfold syracZ
  rw [hGF, ← PMF.map_comp, iid_map_rev]

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Fourier.ZMod3 -/
section
set_option autoImplicit false

namespace TaoCollatz

/-- Oscillation functional (paper (1.24)): the total deviation of `c : ZMod (3ⁿ) → ℝ`
from its average over `3ᵐ`-scale fibers. -/
noncomputable def osc (m n : ℕ) (hmn : m ≤ n) (c : ZMod (3 ^ n) → ℝ) : ℝ :=
  ∑ Y : ZMod (3 ^ n),
    |c Y - (3 : ℝ) ^ ((m : ℤ) - (n : ℤ)) *
      ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) =>
        ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y'
          = ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y), c Y'|

end TaoCollatz

end

namespace TaoCollatz

theorem osc_syracZ_eq_sum_dev {m fine : ℕ} (hmn : m ≤ fine) :
    osc m fine hmn (fun Y => ((syracZ fine) Y).toReal)
      = ∑ X : ZMod (3 ^ fine),
          |((syracZ fine) X).toReal
            - (3 : ℝ) ^ ((m : ℤ) - (fine : ℤ))
                * ((syracZ m)
                    (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) X)).toReal| := by
  have hfib : ∀ Y : ZMod (3 ^ fine),
      (∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ fine) =>
          ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y'
            = ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y), ((syracZ fine) Y').toReal)
        = ((syracZ m) (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y)).toReal := by
    intro Y
    rw [← ENNReal.toReal_sum (fun Y' _ => PMF.apply_ne_top _ _)]
    congr 1
    rw [← syracZ_map_cast hmn, PMF.map_apply, tsum_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hc : ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) a
        = ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ m)) Y
    · rw [ite_eq_left hc, ite_eq_left hc.symm]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm)]
  rw [osc]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  rw [hfib Y]

end TaoCollatz

-- LOCAL MIXING
namespace TaoCollatz

section
open scoped ENNReal Classical
open Collatz.Theory

private noncomputable def bridgeOffset (M : ℕ) {s : ℕ} (v : Fin s → ℕ) : ZMod M :=
  ∑ j ∈ Finset.range s, (3 : ZMod M)^j * (2 : ZMod M)⁻¹ ^ pre v (j+1)

private theorem bridgeOffset_cons (M s a : ℕ) (w : Fin s → ℕ) :
    bridgeOffset M (Fin.cons a w) =
      (2 : ZMod M)⁻¹ ^ a * (3 * bridgeOffset M w + 1) := by
  unfold bridgeOffset
  rw [Finset.sum_range_succ']
  have tailTerm (j : ℕ) :
      (3 : ZMod M)^(j+1) * (2 : ZMod M)⁻¹ ^ pre (Fin.cons a w) (j+1+1) =
      (2 : ZMod M)⁻¹ ^ a * (3 * (3^j * (2 : ZMod M)⁻¹ ^ pre w (j+1))) := by
    rw [pre_succ_tail, Fin.cons_zero, Fin.tail_cons, pow_add, pow_succ]
    ring
  simp_rw [tailTerm]
  rw [← Finset.mul_sum, ← Finset.mul_sum, pre_succ_tail, Fin.cons_zero, Fin.tail_cons]
  simp only [show pre w 0 = 0 from rfl, add_zero, pow_zero, one_mul]
  ring

private noncomputable def bridgeMass (M s : ℕ) (P : ZMod M → Prop) : ℝ≥0∞ :=
  ∑' w : Fin s → ℕ, (geomHalf.iid s) w * (if P (bridgeOffset M w) then 1 else 0)

private theorem bridgeMass_le (M s : ℕ) (P : ZMod M → Prop) : bridgeMass M s P ≤ 1 := by
  unfold bridgeMass
  calc _ ≤ ∑' w, (geomHalf.iid s) w := tsum_le_tsum (fun w => by split <;> simp)
       _ = 1 := (geomHalf.iid s).tsum_coe

private theorem bridgeMass_step (M s : ℕ) (P : ZMod M → Prop) :
    bridgeMass M (s+1) P = ∑' a : ℕ, (2⁻¹ : ℝ≥0∞)^(a+1) *
      bridgeMass M s (fun x => P ((2 : ZMod M)⁻¹^(a+1) * (3*x+1))) := by
  let g (a : ℕ) := bridgeMass M s (fun x => P ((2 : ZMod M)⁻¹^a * (3*x+1)))
  calc
    _ = ∑' a : ℕ, geomHalf a * g a := by
      unfold g bridgeMass
      rw [PMF.tsum_iid_succ_mul]
      simp_rw [bridgeOffset_cons]
    _ = ∑' a : ℕ, if a = 0 then 0 else (2⁻¹ : ℝ≥0∞)^a * g a := by
      exact tsum_congr fun a => by by_cases ha : a = 0 <;> simp [geomHalf_apply, ha]
    _ = _ := tsum_ite_zero_eq_succ _

private theorem bridgeMass_mean (M s : ℕ) (P : ZMod M → Prop) :
    (((bridgeMass M s P).toReal : ℝ) : ℂ) =
      geometricOrbitMean (2 : ZMod M)⁻¹ s (fun x => if P x then 1 else 0) := by
  induction s generalizing P with
  | zero =>
    rw [bridgeMass, PMF.tsum_iid_zero_mul]
    by_cases h : P 0 <;> simp [bridgeOffset, geometricOrbitMean, h]
  | succ s ih =>
    rw [bridgeMass_step, ENNReal.tsum_toReal_eq (fun a =>
      ENNReal.mul_ne_top (by finiteness)
        (ne_top_of_le_ne_top (by simp) (bridgeMass_le _ _ _))),
      Complex.ofReal_tsum, geometricOrbitMean]
    apply tsum_congr
    intro a
    rw [ENNReal.toReal_mul, Complex.ofReal_mul, ih]
    norm_num [ENNReal.toReal_pow, one_div]

private theorem syracZ_toReal_eq_syrLaw (s : ℕ) (y : ZMod (3^s)) :
    ((syracZ s) y).toReal = syrLaw s y := by
  have event : (syracZ s) y = bridgeMass (3^s) s (fun x => x = y) := by
    rw [syracZ, PMF.map_apply, bridgeMass]
    apply tsum_congr
    intro v
    by_cases h : y = bridgeOffset (3^s) v
    · have he := h
      unfold bridgeOffset at he
      simp [he, h.symm]
    · have he := h
      unfold bridgeOffset at he
      simp [he, Ne.symm h]
  have h := bridgeMass_mean (3^s) s (fun x => x = y)
  rw [geometricOrbitMean_syrLaw] at h
  simpa only [← event, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.ofReal_inj] using h

private noncomputable def C_fineScale (A : ℝ) : ℝ :=
  if h : 0 < A then (Collatz.Wave6.FineScale.tao_prop_1_14 A h).choose else 1

private theorem C_fineScale_pos (A : ℝ) : 0 < C_fineScale A := by
  by_cases h : 0 < A
  · simpa [C_fineScale, h] using (Collatz.Wave6.FineScale.tao_prop_1_14 A h).choose_spec.1
  · simp [C_fineScale, h]

set_option maxHeartbeats 1200000 in
private theorem fine_scale_mixing_at (A : ℝ) (hA : 0 < A) :
    ∀ n m : ℕ, ∀ hmn : m ≤ n, 1 ≤ m →
      osc m n hmn (fun Y => ((syracZ n) Y).toReal) ≤ C_fineScale A * (m : ℝ)^(-A) := by
  intro n m hmn hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [osc_syracZ_eq_sum_dev]
  have hz : ((m : ℤ) - (↑(m + d) : ℤ)) = -(d : ℤ) := by omega
  rw [C_fineScale, dite_eq_left hA]
  refine le_trans ?_ ((Collatz.Wave6.FineScale.tao_prop_1_14 A hA).choose_spec.2 m d hm)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro X _
  simp only [syracZ_toReal_eq_syrLaw, hz, zpow_neg, zpow_natCast, div_eq_mul_inv,
    mul_comm (((3 : ℝ)^d)⁻¹), Collatz.Wave6.FineScale.coarseProj]

end

end TaoCollatz

-- REPLAY ANALYSIS

/-! ## Replay of TaoCollatz.Basic.LogDensity -/
section
set_option autoImplicit false

namespace TaoCollatz

open Filter Topology

-- The finite-set log-uniform "score": Σ_{N ∈ A ∩ R} 1/N for the
-- fragment of A lying in finite R ⊂ ℕ+.
open Classical in
/-- Σ_{N ∈ A ∩ R} 1/N, the log-uniform score of `A` on the finite window `R`. -/
noncomputable def logSum (A : Set ℕ) (R : Finset ℕ) : ℝ :=
  ∑ N ∈ R.filter (· ∈ A), (1 : ℝ) / N

/-- Probability mass of `A` under `Log(R)`. -/
noncomputable def logProb (A : Set ℕ) (R : Finset ℕ) : ℝ :=
  logSum A R / logSum Set.univ R

/-- Logarithmic density of `A ⊂ ℕ+` (Tao Def. 1.2). Predicate form so it makes
sense even when the limit does not exist; assert a specific value `d` via
`HasLogDensity A d`. -/
def HasLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun x => logProb A (Finset.Icc 1 x)) atTop (𝓝 d)

/-- A property `P` holds for *almost all* `N ∈ ℕ+` (logarithmic density) if
`{N | P N}` has log density `1`. -/
def AlmostAllPos (P : ℕ → Prop) : Prop :=
  HasLogDensity {N | P N} 1

/-- The "odd window" `(2ℕ+1) ∩ [1, x]` as a `Finset`. -/
noncomputable def oddInterval (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter (fun N => N % 2 = 1)

end TaoCollatz

end


namespace Collatz.Wave7.Tao
open Filter
open scoped Topology

private theorem prefix_of_replay (f : ℕ → ℕ)
    (h : TaoCollatz.AlmostAllPos (fun n => (TaoCollatz.colMin n : ℝ) < ((f n+1 : ℕ) : ℝ))) :
    Tendsto (prefixProb {n | ((sInf (Set.range fun j => TaoCollatz.col^[j] n) : ℕ) : ℝ) <
      ((f n+1 : ℕ) : ℝ)}) atTop (𝓝 1) := by
  unfold TaoCollatz.AlmostAllPos TaoCollatz.HasLogDensity at h
  apply h.congr
  intro X
  classical
  unfold TaoCollatz.logProb TaoCollatz.logSum prefixProb TaoCollatz.colMin
  congr!

end Collatz.Wave7.Tao

/-! ## Replay of TaoCollatz.Prob.LocalBound -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- The Gaussian-type weight `G_t(x) = exp(-x²/t) + exp(-|x|)` (paper (2.2)). -/
noncomputable def Gweight (t x : ℝ) : ℝ := Real.exp (-(x ^ 2) / t) + Real.exp (-|x|)

theorem Gweight_pos (t x : ℝ) : 0 < Gweight t x :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem Gweight_nonneg (t x : ℝ) : 0 ≤ Gweight t x := (Gweight_pos t x).le

variable {M : Type*} [AddCommMonoid M]

/-- The law of the sum `v₁ + ⋯ + vₙ` of `n` iid copies of `p` (paper `v_{[1,n]}`),
for `p` on any additive commutative monoid (ℕ for the d=1 instances, `ℕ × ℤ` for
the `Hold` walk). -/
noncomputable def iidSum (p : PMF M) (n : ℕ) : PMF M :=
  (p.iid n).map fun v => ∑ i, v i

theorem iidSum_zero (p : PMF M) : iidSum p 0 = PMF.pure 0 := by
  rw [iidSum, show p.iid 0 = PMF.pure (fun i : Fin 0 => i.elim0) from rfl,
    PMF.pure_map]
  simp

/-- Peel the head draw off an iid sum: `S_{n+1} = a + S_n` in law. -/
theorem iidSum_succ (p : PMF M) (n : ℕ) :
    iidSum p (n + 1) = p.bind fun a => (iidSum p n).map (a + ·) := by
  rw [iidSum, show p.iid (n + 1) = p.bind fun a => (p.iid n).map (Fin.cons a) from rfl,
    PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.map_comp, iidSum, PMF.map_comp]
  have hf : ((fun v : Fin (n + 1) → M => ∑ i, v i) ∘ Fin.cons a)
      = ((a + ·) ∘ fun w : Fin n → M => ∑ i, w i) := by
    funext w
    simp only [Function.comp_apply]
    rw [Fin.sum_cons]
  rw [hf]


end TaoCollatz

end


/-! ## Replay of TaoCollatz.Prob.Tilt -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

variable {M : Type*}

/-- The partition function (moment generating function at the tilt weight `w`). -/
noncomputable def tiltZ (p : PMF M) (w : M → ℝ≥0∞) : ℝ≥0∞ := ∑' d, p d * w d

/-- **The exponentially tilted PMF** `tilt p w = p · w / Z` (paper p.15, the measure
`P_λ`), for any weight with finite nonzero partition function. -/
noncomputable def tilt (p : PMF M) (w : M → ℝ≥0∞) (hZ0 : tiltZ p w ≠ 0)
    (hZt : tiltZ p w ≠ ∞) : PMF M :=
  ⟨fun d => p d * w d * (tiltZ p w)⁻¹, by
    have h : ∑' d, p d * w d * (tiltZ p w)⁻¹ = 1 := by
      rw [ENNReal.tsum_mul_right, ← tiltZ, ENNReal.mul_inv_cancel hZ0 hZt]
    rw [← h]
    exact CompleteLattice.summable.hasSum⟩

theorem tilt_apply (p : PMF M) (w : M → ℝ≥0∞) (hZ0 : tiltZ p w ≠ 0)
    (hZt : tiltZ p w ≠ ∞) (d : M) :
    tilt p w hZ0 hZt d = p d * w d * (tiltZ p w)⁻¹ := rfl

theorem iidSum_tilt_apply [AddCommMonoid M] (p : PMF M) {w : M → ℝ≥0∞} (hw0 : w 0 = 1)
    (hwadd : ∀ a b, w (a + b) = w a * w b)
    (hZ0 : tiltZ p w ≠ 0) (hZt : tiltZ p w ≠ ∞) (n : ℕ) (v : M) :
    (iidSum (tilt p w hZ0 hZt) n) v * (tiltZ p w) ^ n = (iidSum p n) v * w v := by
  classical
  induction n generalizing v with
  | zero =>
    rw [iidSum_zero, iidSum_zero, pow_zero, mul_one, PMF.pure_apply]
    split_ifs with h
    · rw [h, hw0, mul_one]
    · rw [zero_mul]
  | succ n IH =>
    rw [iidSum_succ, iidSum_succ, pow_succ]
    simp only [PMF.bind_apply, PMF.map_apply]
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [tilt_apply]
    -- the tail sum, tilted back through the induction hypothesis
    have hA : (∑' e, if v = a + e then (iidSum (tilt p w hZ0 hZt) n) e else 0)
          * tiltZ p w ^ n
        = ∑' e, if v = a + e then (iidSum p n) e * w e else 0 := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun e => ?_
      split_ifs with h
      · exact IH e
      · rw [zero_mul]
    -- weights recombine on the diagonal `v = a + e`
    have hB : w a * ((∑' e, if v = a + e then (iidSum (tilt p w hZ0 hZt) n) e else 0)
          * tiltZ p w ^ n)
        = (∑' e, if v = a + e then (iidSum p n) e else 0) * w v := by
      rw [hA, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun e => ?_
      split_ifs with h
      · rw [h, hwadd a e]
        ring
      · rw [mul_zero, zero_mul]
    calc p a * w a * (tiltZ p w)⁻¹
          * (∑' e, if v = a + e then (iidSum (tilt p w hZ0 hZt) n) e else 0)
          * (tiltZ p w ^ n * tiltZ p w)
        = ((tiltZ p w)⁻¹ * tiltZ p w) * (p a
            * (w a * ((∑' e, if v = a + e then (iidSum (tilt p w hZ0 hZt) n) e else 0)
              * tiltZ p w ^ n))) := by ring
      _ = p a * ((∑' e, if v = a + e then (iidSum p n) e else 0) * w v) := by
          rw [ENNReal.inv_mul_cancel hZ0 hZt, one_mul, hB]
      _ = p a * (∑' e, if v = a + e then (iidSum p n) e else 0) * w v := by ring

/-- **Partition functions of iid sums are powers** (MGF multiplicativity, the
Chernoff engine): `Z_{S_n}(λ) = Z(λ)ⁿ`. -/
theorem tiltZ_iidSum [AddCommMonoid M] (p : PMF M) {w : M → ℝ≥0∞} (hw0 : w 0 = 1)
    (hwadd : ∀ a b, w (a + b) = w a * w b)
    (hZ0 : tiltZ p w ≠ 0) (hZt : tiltZ p w ≠ ∞) (n : ℕ) :
    tiltZ (iidSum p n) w = (tiltZ p w) ^ n := by
  rw [tiltZ,
    tsum_congr fun v => (iidSum_tilt_apply p hw0 hwadd hZ0 hZt n v).symm,
    ENNReal.tsum_mul_right, (iidSum (tilt p w hZ0 hZt) n).tsum_coe, one_mul]

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Prob.Mgf -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- The exponential tilt weight `a ↦ e^{λa}` on `ℕ`. -/
noncomputable def expW (lam : ℝ) : ℕ → ℝ≥0∞ :=
  fun a => ENNReal.ofReal (Real.exp (lam * a))

theorem expW_zero (lam : ℝ) : expW lam 0 = 1 := by
  rw [expW]
  norm_num

theorem expW_add (lam : ℝ) (a b : ℕ) :
    expW lam (a + b) = expW lam a * expW lam b := by
  rw [expW, expW, expW, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-- **The `Geom(2)` MGF, exact** (paper p.15's `M(λ)` prototype): a geometric
series, valid for every `λ` (both sides are `∞` off the strip `e^λ < 2`). -/
theorem tiltZ_geomHalf (lam : ℝ) :
    tiltZ geomHalf (expW lam)
      = ENNReal.ofReal (Real.exp lam / 2)
          * (1 - ENNReal.ofReal (Real.exp lam / 2))⁻¹ := by
  set r := ENNReal.ofReal (Real.exp lam / 2) with hr
  have hterm : ∀ a : ℕ, geomHalf a * expW lam a
      = if a = 0 then 0 else r ^ a := by
    intro a
    rw [geomHalf_apply, expW]
    split_ifs with h
    · rw [zero_mul]
    · rw [hr, ← ENNReal.ofReal_pow (by positivity), div_pow,
        show (Real.exp lam ^ a / 2 ^ a) = Real.exp lam ^ a * (2 ^ a)⁻¹ from
          div_eq_mul_inv _ _,
        ENNReal.ofReal_mul (by positivity), ← Real.exp_nat_mul,
        ENNReal.ofReal_inv_of_pos (by positivity)]
      rw [show ENNReal.ofReal ((2 : ℝ) ^ a) = 2 ^ a from by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.inv_pow, mul_comm]
      congr 2
      ring
  rw [tiltZ, tsum_congr hterm, tsum_ite_zero_eq_succ (fun a => r ^ a),
    ENNReal.tsum_geometric_add_one]

/-- Quadratic upper envelope of the exponential: `e^u ≤ 1 + u + 2u²` for
`u ≤ 1/2` (via `e^u ≤ (1-u)⁻¹`). -/
theorem exp_le_one_add_add_two_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hexp : Real.exp u ≤ (1 - u)⁻¹ := by
    have h : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u)
      linarith
    have h2 := inv_anti₀ h1u h
    rwa [Real.exp_neg, inv_inv] at h2
  refine le_trans hexp ?_
  rw [inv_eq_one_div, div_le_iff₀ h1u]
  nlinarith [sq_nonneg u]

/-- Monotone evaluation of `a·(1-r)⁻¹` at rational majorants (generalizes
`geom_closed_le` to a free numerator). -/
theorem frac_closed_le {a a' r r' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hr : 0 ≤ r)
    (hrr : r ≤ r') (h1 : r' < 1) :
    ENNReal.ofReal a * (1 - ENNReal.ofReal r)⁻¹
      ≤ ENNReal.ofReal (a' / (1 - r')) := by
  have h1r : 0 < 1 - r' := by linarith
  have hstep : ENNReal.ofReal a * (1 - ENNReal.ofReal r)⁻¹
      ≤ ENNReal.ofReal a' * (1 - ENNReal.ofReal r')⁻¹ := by
    have h1 := ENNReal.ofReal_le_ofReal haa
    have h2 := ENNReal.ofReal_le_ofReal hrr
    gcongr
  refine le_trans hstep (le_of_eq ?_)
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
    ← ENNReal.ofReal_sub 1 (le_trans hr hrr), ← ENNReal.ofReal_inv_of_pos h1r,
    ← ENNReal.ofReal_mul (le_trans ha haa), div_eq_mul_inv]

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Prob.LocalInstances -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- Positive tilt weights never kill the partition function: `Z(λ) ≠ 0` for any
PMF on `ℕ` (some atom has positive mass, and `e^{λa} > 0`). -/
theorem tiltZ_expW_ne_zero (p : PMF ℕ) (lam : ℝ) : tiltZ p (expW lam) ≠ 0 := by
  intro h
  rw [tiltZ, tsum_eq_zero_iff] at h
  have hp : ∀ a : ℕ, p a = 0 := fun a => by
    have ha := h a
    rcases mul_eq_zero.mp ha with h0 | h0
    · exact h0
    · exact absurd h0 (by
        rw [expW]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  have := p.tsum_coe
  rw [tsum_congr hp, tsum_zero] at this
  exact zero_ne_one this

theorem chernoff_clip_le_nonneg {n : ℕ} (hn : 1 ≤ n) {dev : ℝ} (hdev : 0 ≤ dev) :
    ∃ mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 / 200 ∧
      1000 * (n : ℝ) * mu ^ 2 - mu * dev
        ≤ -min (dev ^ 2 / (4000 * n)) (dev / 400) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  by_cases hc : dev ≤ 10 * n
  · refine ⟨dev / (2000 * n), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · have heq : 1000 * (n : ℝ) * (dev / (2000 * n)) ^ 2 - dev / (2000 * n) * dev
          = -(dev ^ 2 / (4000 * n)) := by
        field_simp
        ring
      rw [heq, neg_le_neg_iff]
      exact min_le_left _ _
  · push Not at hc
    refine ⟨1 / 200, by norm_num, le_refl _, ?_⟩
    refine le_trans ?_ (neg_le_neg (min_le_right (dev ^ 2 / (4000 * n)) (dev / 400)))
    nlinarith

/-- Matching the optimized Chernoff exponent to the two `Gweight` branches
(shared by all Lemma 2.2 assemblies): for `n ≥ 1`, `x ≥ 0`,
`e^{−min(x²/4000n, x/400)} ≤ G_{1+n}(x/400)`. -/
theorem exp_neg_min_le_Gweight {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-min (x ^ 2 / (4000 * n)) (x / 400)) ≤ Gweight (1 + n) (1 / 400 * x) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  rcases min_cases (x ^ 2 / (4000 * (n : ℝ))) (x / 400) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]
    have hbr : Real.exp (-(x ^ 2 / (4000 * n)))
        ≤ Real.exp (-((1 / 400 * x) ^ 2) / (1 + (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hnpos.le]
    exact le_trans hbr (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [hm]
    have hbr : -(x / 400) = -|1 / 400 * x| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 400 * x)]
      ring
    rw [hbr]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- **Second-order MGF bound for `Geom(2)`** (mean 2 exact): on `|λ| ≤ 1/200`,
`Z(λ) ≤ 1 + 2λ + 1000λ²` (the tight constant is `K = 8`; numerically validated).
From the geometric closed form `tiltZ_geomHalf` with envelope `e^λ ≤ 1+λ+2λ²`. -/
theorem tiltZ_geomHalf_le_quad {lam : ℝ} (hlo : -(1 / 200) ≤ lam)
    (hhi : lam ≤ 1 / 200) :
    tiltZ geomHalf (expW lam) ≤ ENNReal.ofReal (1 + 2 * lam + 8 * lam ^ 2) := by
  set E : ℝ := 1 + lam + 2 * lam ^ 2 with hE
  have hexpE : Real.exp lam ≤ E := exp_le_one_add_add_two_sq (by linarith)
  have hE1 : E / 2 < 1 := by
    rw [hE]
    nlinarith
  have hEpos : (0 : ℝ) < E := by
    rw [hE]
    nlinarith
  rw [tiltZ_geomHalf]
  refine le_trans (frac_closed_le (by positivity) (by linarith : Real.exp lam / 2 ≤ E / 2)
    (by positivity) (by linarith : Real.exp lam / 2 ≤ E / 2) hE1) ?_
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - E / 2)]
  rw [hE]
  have hb1 : (0 : ℝ) ≤ 1 / 200 - lam := by linarith
  have hb2 : (0 : ℝ) ≤ 1 / 200 + lam := by linarith
  nlinarith [sq_nonneg lam, mul_nonneg hb1 (sq_nonneg lam),
    mul_nonneg hb2 (sq_nonneg lam),
    mul_nonneg (mul_nonneg hb1 hb2) (sq_nonneg lam)]

/-- **One-sided Markov bound for a 1-D tail half-line** (mirror of
`holdSum_halfspace_le`, generic in the walk): if the tilt weight is `≥ e^a` on
the region `cond`, the region's `iidSum` mass is `≤ e^{-a}·Z(λ)ⁿ`. -/
theorem iidSum_nat_halfspace_le (p : PMF ℕ) {t : ℝ}
    (hZt : tiltZ p (expW t) ≠ ∞) (n : ℕ)
    (cond : ℕ → Prop) [DecidablePred cond] (a : ℝ)
    (hcond : ∀ L : ℕ, cond L → a ≤ t * L) :
    (∑' L : ℕ, if cond L then (iidSum p n) L else 0)
      ≤ ENNReal.ofReal (Real.exp (-a)) * tiltZ p (expW t) ^ n := by
  have hZ0 := tiltZ_expW_ne_zero p t
  rw [← tiltZ_iidSum p (expW_zero t) (expW_add t) hZ0 hZt n, tiltZ,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun L => ?_
  split_ifs with h
  · have hw : ENNReal.ofReal (Real.exp a) ≤ expW t L := by
      rw [expW]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hcond L h))
    calc (iidSum p n) L
        = ENNReal.ofReal (Real.exp (-a))
            * (ENNReal.ofReal (Real.exp a) * (iidSum p n) L) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-a))
            * ((iidSum p n) L * expW t L) := by
          rw [mul_comm (ENNReal.ofReal (Real.exp a))]
          gcongr
  · exact bot_le

/-- **The generic d=1 Lemma 2.2(ii)** (direct Chernoff): any walk on `ℕ` with a
second-order MGF bound `Z(λ) ≤ 1 + mλ + 1000λ²` on `|λ| ≤ 1/200` satisfies the
tail bound with `c = 1/400`, `C = 2` — two half-lines, clipped tilt, `Gweight`
branch matching. -/
theorem iidSum_nat_tail_of_quad (p : PMF ℕ) (m : ℝ)
    (hquad : ∀ lam : ℝ, -(1 / 200) ≤ lam → lam ≤ 1 / 200 →
      tiltZ p (expW lam) ≤ ENNReal.ofReal (1 + m * lam + 1000 * lam ^ 2))
    (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∑' L : ℕ, if lam ≤ |(L : ℝ) - m * n| then ((iidSum p n) L).toReal else 0)
      ≤ 2 * Gweight (1 + n) (1 / 400 * lam) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- n = 0: point mass at the origin
    simp only [iidSum_zero]
    rw [tsum_eq_single (0 : ℕ) (fun L hL => by
      rw [PMF.pure_apply, ite_eq_right hL, ENNReal.toReal_zero, ite_self])]
    rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    split_ifs with h0
    · have hlam0 : lam = 0 := by
        simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_zero] at h0
        linarith
      rw [hlam0]
      rw [Gweight]
      norm_num [Real.exp_zero]
    · exact mul_nonneg (by norm_num) (Gweight_nonneg _ _)
  · -- n ≥ 1: two half-line Chernoff bounds
    have hn1 : 1 ≤ n := hn
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    obtain ⟨mu, hmu0, hmuhi, hexp⟩ := chernoff_clip_le_nonneg hn1 hlam
    set B : ℝ := Real.exp (1000 * n * mu ^ 2 - mu * lam) with hB
    have hmulo : -(1 / 200) ≤ mu := by linarith
    have hmulo' : -(1 / 200) ≤ -mu := by linarith
    have hmuhi' : -mu ≤ 1 / 200 := by linarith
    -- exp-form MGF bounds at ±μ
    have hq1 : tiltZ p (expW mu) ≤ ENNReal.ofReal (Real.exp (m * mu + 1000 * mu ^ 2)) :=
      le_trans (hquad mu hmulo hmuhi) (ENNReal.ofReal_le_ofReal (by
        have h := Real.add_one_le_exp (m * mu + 1000 * mu ^ 2)
        linarith))
    have hq2 : tiltZ p (expW (-mu))
        ≤ ENNReal.ofReal (Real.exp (m * -mu + 1000 * mu ^ 2)) :=
      le_trans (hquad (-mu) hmulo' hmuhi') (ENNReal.ofReal_le_ofReal (by
        have h := Real.add_one_le_exp (m * -mu + 1000 * mu ^ 2)
        nlinarith [sq_nonneg mu]))
    have hZt1 : tiltZ p (expW mu) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq1
    have hZt2 : tiltZ p (expW (-mu)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq2
    -- powers
    have hpow : ∀ {t q : ℝ}, tiltZ p (expW t) ≤ ENNReal.ofReal (Real.exp q) →
        tiltZ p (expW t) ^ n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * q)) := by
      intro t q hZq
      calc tiltZ p (expW t) ^ n
          ≤ ENNReal.ofReal (Real.exp q) ^ n := by gcongr
        _ = ENNReal.ofReal (Real.exp q ^ n) :=
            (ENNReal.ofReal_pow (Real.exp_pos _).le n).symm
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * q)) := by rw [← Real.exp_nat_mul]
    -- the two half-line bounds
    have hT1 : (∑' L : ℕ, if lam ≤ (L : ℝ) - m * n then (iidSum p n) L else 0)
        ≤ ENNReal.ofReal B := by
      refine le_trans (le_trans (le_of_eq rfl)
        (iidSum_nat_halfspace_le p hZt1 n _ (mu * (m * n + lam))
          (fun L hL => by nlinarith))) ?_
      calc ENNReal.ofReal (Real.exp (-(mu * (m * n + lam)))) * tiltZ p (expW mu) ^ n
          ≤ ENNReal.ofReal (Real.exp (-(mu * (m * n + lam))))
            * ENNReal.ofReal (Real.exp ((n : ℝ) * (m * mu + 1000 * mu ^ 2))) := by
            gcongr
            exact hpow hq1
        _ = ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hB]
            congr 1
            ring
    have hT2 : (∑' L : ℕ, if (L : ℝ) - m * n ≤ -lam then (iidSum p n) L else 0)
        ≤ ENNReal.ofReal B := by
      refine le_trans (le_trans (le_of_eq rfl)
        (iidSum_nat_halfspace_le p hZt2 n _ (-mu * (m * n - lam))
          (fun L hL => by nlinarith))) ?_
      calc ENNReal.ofReal (Real.exp (-(-mu * (m * n - lam)))) * tiltZ p (expW (-mu)) ^ n
          ≤ ENNReal.ofReal (Real.exp (-(-mu * (m * n - lam))))
            * ENNReal.ofReal (Real.exp ((n : ℝ) * (m * -mu + 1000 * mu ^ 2))) := by
            gcongr
            exact hpow hq2
        _ = ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hB]
            congr 1
            ring
    -- pointwise 2-way split of the tail indicator
    have hsplit : ∀ L : ℕ,
        (if lam ≤ |(L : ℝ) - m * n| then (iidSum p n) L else 0)
          ≤ (if lam ≤ (L : ℝ) - m * n then (iidSum p n) L else 0)
            + (if (L : ℝ) - m * n ≤ -lam then (iidSum p n) L else 0) := by
      intro L
      by_cases h0 : lam ≤ |(L : ℝ) - m * n|
      · rw [ite_eq_left h0]
        rcases le_abs.mp h0 with h' | h'
        · exact le_of_eq (ite_eq_left h').symm |>.trans (self_le_add_right _ _)
        · have hc : (L : ℝ) - m * n ≤ -lam := by linarith
          exact le_of_eq (ite_eq_left hc).symm |>.trans (self_le_add_left _ _)
      · rw [ite_eq_right h0]
        exact bot_le
    have hchain : (∑' L : ℕ, if lam ≤ |(L : ℝ) - m * n| then (iidSum p n) L else 0)
        ≤ 2 * ENNReal.ofReal B := by
      refine le_trans (tsum_le_tsum hsplit) ?_
      rw [tsum_add]
      calc _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add hT1 hT2
        _ = 2 * ENNReal.ofReal B := (two_mul _).symm
    -- pass to `toReal`
    have hTop : ∀ L : ℕ,
        (if lam ≤ |(L : ℝ) - m * n| then (iidSum p n) L else 0) ≠ ∞ := fun L => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
    have hlhs : (∑' L : ℕ, if lam ≤ |(L : ℝ) - m * n| then ((iidSum p n) L).toReal else 0)
        = (∑' L : ℕ, if lam ≤ |(L : ℝ) - m * n| then (iidSum p n) L else 0).toReal := by
      rw [ENNReal.tsum_toReal_eq hTop]
      refine tsum_congr fun L => ?_
      rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [hlhs]
    have hfin : (2 : ℝ≥0∞) * ENNReal.ofReal B ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    calc (∑' L : ℕ, if lam ≤ |(L : ℝ) - m * n| then (iidSum p n) L else 0).toReal
        ≤ ((2 : ℝ≥0∞) * ENNReal.ofReal B).toReal := ENNReal.toReal_mono hfin hchain
      _ = 2 * B := by
          rw [hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
          norm_num
      _ ≤ 2 * Gweight (1 + n) (1 / 400 * lam) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact le_trans (Real.exp_le_exp.mpr hexp) (exp_neg_min_le_Gweight hn1 hlam)

noncomputable def c_geomTail : ℝ := 1 / 400

theorem c_geomTail_pos : 0 < c_geomTail := by norm_num [c_geomTail]

noncomputable def C_geomTail : ℝ := 2

theorem C_geomTail_pos : 0 < C_geomTail := by norm_num [C_geomTail]

theorem geomHalf_tail_bound_atC :
    ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' L : ℕ, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0)
        ≤ C_geomTail * Gweight (1 + n) (c_geomTail * lam) := by
  intro n lam hlam
  unfold C_geomTail c_geomTail
  exact iidSum_nat_tail_of_quad geomHalf 2
    (fun t hlo hhi => le_trans (tiltZ_geomHalf_le_quad hlo hhi)
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg t]))) n lam hlam

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Syracuse.ValuationDist -/
section
set_option autoImplicit false

namespace TaoCollatz

open scoped ENNReal

noncomputable def unifOddMod (n' : ℕ) : PMF (ZMod (2 ^ n')) :=
  if _h : n' = 0 then PMF.pure 0
  else PMF.ofFinset
    (fun z => if z.val % 2 = 1 then
        ((Finset.univ.filter fun w : ZMod (2 ^ n') => w.val % 2 = 1).card : ℝ≥0∞)⁻¹ else 0)
    (Finset.univ.filter fun z : ZMod (2 ^ n') => z.val % 2 = 1)
    (by
      have h2 : 1 < 2 ^ n' := by
        calc 1 < 2 := one_lt_two
          _ ≤ 2 ^ n' := Nat.le_self_pow _h 2
      have : Fact (1 < 2 ^ n') := ⟨h2⟩
      have : NeZero (2 ^ n') := ⟨by omega⟩
      have hmem : (1 : ZMod (2 ^ n')) ∈
          Finset.univ.filter fun z : ZMod (2 ^ n') => z.val % 2 = 1 := by
        simp [Finset.mem_filter, ZMod.val_one]
      rw [Finset.sum_congr rfl fun z hz =>
        ite_eq_left (Finset.mem_filter.mp hz).2]
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.mul_inv_cancel]
      · exact_mod_cast Finset.card_ne_zero_of_mem hmem
      · exact ENNReal.natCast_ne_top _)
    (by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [ite_eq_right ha])
theorem factor_odd_iff_mod (E d : Nat) (hd : 0 < d) :
    (d ∣ E ∧ E / d % 2 = 1) ↔ E % (2 * d) = d := by
  constructor
  · rintro ⟨⟨q, rfl⟩, hq⟩
    rw [Nat.mul_comm d q, Nat.mul_div_left _ hd] at hq
    have hq' : q = 2 * (q / 2) + 1 := by omega
    rw [hq']
    have heq : d * (2 * (q / 2) + 1) = (2 * d) * (q / 2) + d := by ring
    rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro h
    have hdecomp := (Nat.mod_add_div E (2 * d)).symm
    rw [h] at hdecomp
    have hE : E = d * (2 * (E / (2 * d)) + 1) := by
      calc
        E = d + 2 * d * (E / (2 * d)) := hdecomp
        _ = d * (2 * (E / (2 * d)) + 1) := by ring
    constructor
    · exact ⟨_, hE⟩
    · rw [hE, Nat.mul_comm d, Nat.mul_div_left _ hd]
      omega

theorem valVec_eq_iff_mod (N n : Nat) (hN : N % 2 = 1) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) :
    a = valVec N n ↔
      (3 ^ n * N + fnat n a) % (2 ^ (pre a n + 1)) = 2 ^ pre a n := by
  rw [← valVec_unique N n hN a ha]
  unfold Aff
  rw [factor_odd_iff_mod _ _ (by positivity)]
  simp only [pow_succ, Nat.mul_comm]

theorem valVec_eq_iff_mod' (N n : Nat) (hN : N % 2 = 1) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) :
    valVec N n = a ↔
      (3 ^ n * N + fnat n a) % (2 ^ (pre a n + 1)) = 2 ^ pre a n := by
  rw [eq_comm, valVec_eq_iff_mod N n hN a ha]

noncomputable def valuationResidue (n : Nat) (a : Fin n -> Nat) :
    ZMod (2 ^ (pre a n + 1)) :=
  (3 ^ n : ZMod (2 ^ (pre a n + 1)))⁻¹ * (2 ^ pre a n - fnat n a)

theorem valuationResidue_spec (n : Nat) (a : Fin n -> Nat) :
    (3 ^ n : ZMod (2 ^ (pre a n + 1))) * valuationResidue n a + fnat n a =
      2 ^ pre a n := by
  unfold valuationResidue
  have hu : IsUnit (3 ^ n : ZMod (2 ^ (pre a n + 1))) := by
    exact ((ZMod.isUnit_iff_coprime _ _).2
      ((by decide : Nat.Coprime 3 2).pow_right (pre a n + 1))).pow n
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu]
  ring

theorem valuationResidue_unique (n : Nat) (a : Fin n -> Nat) (z : ZMod (2 ^ (pre a n + 1)))
    (hz : (3 ^ n : ZMod (2 ^ (pre a n + 1))) * z + fnat n a = 2 ^ pre a n) :
    z = valuationResidue n a := by
  have hu : IsUnit (3 ^ n : ZMod (2 ^ (pre a n + 1))) := by
    exact ((ZMod.isUnit_iff_coprime _ _).2
      ((by decide : Nat.Coprime 3 2).pow_right (pre a n + 1))).pow n
  apply_fun (fun w : ZMod (2 ^ (pre a n + 1)) =>
    (3 ^ n : ZMod (2 ^ (pre a n + 1)))⁻¹ *
      (w - (fnat n a : ZMod (2 ^ (pre a n + 1))))) at hz
  simpa [valuationResidue, ← mul_assoc, ZMod.inv_mul_of_unit _ hu] using hz

theorem valVec_eq_iff_residue (N n : Nat) (hN : N % 2 = 1) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) :
    valVec N n = a ↔
      (N : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a := by
  rw [valVec_eq_iff_mod' N n hN a ha]
  constructor
  · intro h
    apply valuationResidue_unique
    have hc : ((3 ^ n * N + fnat n a : Nat) : ZMod (2 ^ (pre a n + 1))) =
        (2 ^ pre a n : Nat) := by
      rw [ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
      exact h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  · intro h
    have hc := congrArg
      (fun z : ZMod (2 ^ (pre a n + 1)) =>
        (3 ^ n : ZMod (2 ^ (pre a n + 1))) * z +
          (fnat n a : ZMod (2 ^ (pre a n + 1)))) h
    rw [valuationResidue_spec] at hc
    have hc' : ((3 ^ n * N + fnat n a : Nat) : ZMod (2 ^ (pre a n + 1))) =
        (2 ^ pre a n : Nat) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    rw [ZMod.natCast_eq_natCast_iff'] at hc'
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))] at hc'
    exact hc'

theorem valuationResidue_odd (n : Nat) (a : Fin n -> Nat) (ha : ∀ i, 1 ≤ a i) :
    (valuationResidue n a).val % 2 = 1 := by
  have natCast_two (x : Nat) : (x : ZMod 2) = (x % 2 : Nat) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simp only [Nat.mod_mod_of_dvd _ (dvd_refl 2)]
  have hpre : n ≤ pre a n := by
    unfold pre
    calc
      n = ∑ _i ∈ Finset.range n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range n, if h : i < n then a ⟨i, h⟩ else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [dite_eq_left hi]
        exact ha ⟨i, hi⟩
  let cast2 := ZMod.castHom (pow_dvd_pow 2 (show 1 ≤ pre a n + 1 by omega)) (ZMod 2)
  have hs := congrArg cast2 (valuationResidue_spec n a)
  have hfn : cast2 (fnat n a : ZMod (2 ^ (pre a n + 1))) =
      if n = 0 then 0 else 1 := by
    rw [map_natCast, natCast_two, fnat_mod_two_of_pos a ha]
    split_ifs <;> norm_num
  have hcast : cast2 (valuationResidue n a) = 1 := by
    rcases n with _ | n
    · norm_num [cast2, pre, fnat] at hs ⊢
      exact hs
    · have hp : cast2 (2 ^ pre a (n + 1) : ZMod (2 ^ (pre a (n + 1) + 1))) = 0 := by
        rw [map_pow]
        have h2 : cast2 (2 : ZMod (2 ^ (pre a (n + 1) + 1))) = 0 := by
          calc
            cast2 (2 : ZMod (2 ^ (pre a (n + 1) + 1))) = (2 : ZMod 2) :=
              ZMod.cast_natCast (pow_dvd_pow 2 (show 1 ≤ pre a (n + 1) + 1 by omega)) 2
            _ = 0 := by decide
        rw [h2, zero_pow (by omega : pre a (n + 1) ≠ 0)]
      simp only [map_add, map_mul, map_pow] at hs
      have hp' : cast2 (2 : ZMod (2 ^ (pre a (n + 1) + 1))) ^ pre a (n + 1) = 0 := by
        simpa only [map_pow] using hp
      have h3 : cast2 (3 : ZMod (2 ^ (pre a (n + 1) + 1))) = 1 := by
        calc
          cast2 (3 : ZMod (2 ^ (pre a (n + 1) + 1))) = (3 : ZMod 2) :=
            ZMod.cast_natCast (pow_dvd_pow 2 (show 1 ≤ pre a (n + 1) + 1 by omega)) 3
          _ = 1 := by decide
      rw [hfn, ite_eq_right (by omega), hp', h3, one_pow, one_mul] at hs
      have hr : cast2 (valuationResidue (n + 1) a) = -1 :=
        eq_neg_of_add_eq_zero_left hs
      rw [hr]
      decide
  have hv : ((valuationResidue n a).val : ZMod 2) = 1 := by
    simpa [cast2] using hcast
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hv
  simpa using this

theorem card_zmod_two_pow_cast_fiber (n k : Nat) (hkn : k ≤ n) (r : ZMod (2 ^ k)) :
    (Finset.univ.filter fun z : ZMod (2 ^ n) =>
      ZMod.cast z = r).card = 2 ^ (n - k) := by
  let m := 2 ^ k
  let q := 2 ^ (n - k)
  have hpow : 2 ^ n = m * q := by
    dsimp [m, q]
    rw [← pow_add]
    congr 1
    omega
  let f : ZMod (2 ^ n) → Nat := fun z => z.val / m
  let g : Nat → ZMod (2 ^ n) := fun j => r.val + m * j
  rw [show 2 ^ (n - k) = (Finset.range q).card by simp [q]]
  apply Finset.card_nbij' f g
  · intro z hz
    change f z ∈ Finset.range q
    rw [Finset.mem_range]
    have hzlt : z.val < m * q := by simpa [← hpow] using z.val_lt
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [Nat.mul_comm] using hzlt)
  · intro j hj
    change j ∈ Finset.range q at hj
    change g j ∈ Finset.univ.filter fun z : ZMod (2 ^ n) => ZMod.cast z = r
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ _
    · rw [Finset.mem_range] at hj
      have hrlt : r.val < m := by simpa [m] using r.val_lt
      have hval : r.val + m * j < 2 ^ n := by
        rw [hpow]
        nlinarith
      have hg : g j = (r.val + m * j : Nat) := by simp [g, Nat.cast_add, Nat.cast_mul]
      rw [hg]
      rw [← ZMod.natCast_zmod_val r]
      rw [ZMod.cast_natCast (by simpa [m] using pow_dvd_pow 2 hkn)]
      rw [ZMod.natCast_eq_natCast_iff']
      simp [m, Nat.add_mod, Nat.mod_eq_of_lt hrlt]
  · intro z hz
    change z ∈ Finset.univ.filter (fun z : ZMod (2 ^ n) => ZMod.cast z = r) at hz
    rw [Finset.mem_filter] at hz
    have hcast := hz.2
    rw [← ZMod.natCast_zmod_val z, ← ZMod.natCast_zmod_val r] at hcast
    rw [ZMod.cast_natCast (by simpa [m] using pow_dvd_pow 2 hkn)] at hcast
    rw [ZMod.natCast_eq_natCast_iff'] at hcast
    have hrlt : r.val < m := by simpa [m] using r.val_lt
    have hmod : z.val % m = r.val := by
      simpa [m, Nat.mod_eq_of_lt hrlt] using hcast
    apply ZMod.val_injective
    simp only [f]
    have hzdecomp := (Nat.mod_add_div z.val m).symm
    rw [hmod] at hzdecomp
    have hlt : r.val + m * (z.val / m) < 2 ^ n := by
      rw [← hzdecomp]
      exact z.val_lt
    have hg : g (z.val / m) = (r.val + m * (z.val / m) : Nat) := by
      simp [g, Nat.cast_add, Nat.cast_mul]
    rw [hg, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact hzdecomp.symm
  · intro j hj
    change j ∈ Finset.range q at hj
    rw [Finset.mem_range] at hj
    simp only [f]
    have hrlt : r.val < m := by simpa [m] using r.val_lt
    have hval : r.val + m * j < 2 ^ n := by
      rw [hpow]
      nlinarith
    have hg : g j = (r.val + m * j : Nat) := by simp [g, Nat.cast_add, Nat.cast_mul]
    rw [hg, ZMod.val_natCast, Nat.mod_eq_of_lt hval]
    rw [Nat.add_mul_div_left _ _ (show 0 < m by simp [m]), Nat.div_eq_of_lt hrlt, zero_add]

/-- Re-exported from `Prob/Basic.lean`: the pointwise mass of an iid vector is the
product of its coordinate masses. -/
theorem iid_apply_eq_prod {α : Type*} (p : PMF α) (n : Nat) (v : Fin n → α) :
    p.iid n v = ∏ i, p (v i) := PMF.iid_apply_eq_prod p n v

theorem iid_geomHalf_apply_of_pos (n : Nat) (a : Fin n -> Nat) (ha : ∀ i, 1 ≤ a i) :
    (geomHalf.iid n) a = 2⁻¹ ^ pre a n := by
  rw [iid_apply_eq_prod]
  have hpre : pre a n = ∑ i, a i := by
    unfold pre
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => if h : i < n then a ⟨i, h⟩ else 0) n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dite_eq_left i.isLt]
  rw [hpre]
  let half : ℝ≥0∞ := 2⁻¹
  calc
    (∏ i : Fin n, geomHalf (a i)) = (∏ i : Fin n, half ^ a i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [geomHalf_apply, ite_eq_right (by have := ha i; omega)]
    _ = half ^ (∑ i : Fin n, a i) := by
      simpa using Finset.prod_pow_eq_pow_sum Finset.univ a half

theorem zmod_two_pow_odd_iff_cast_one (n : Nat) (hn : 1 ≤ n) (z : ZMod (2 ^ n)) :
    z.val % 2 = 1 ↔ ZMod.cast z = (1 : ZMod 2) := by
  have hcast : (ZMod.cast z : ZMod 2) = (z.val : ZMod 2) := by
    calc
      (ZMod.cast z : ZMod 2) = ZMod.cast (z.val : ZMod (2 ^ n)) :=
        congrArg (fun w : ZMod (2 ^ n) => (ZMod.cast w : ZMod 2))
          (ZMod.natCast_zmod_val z).symm
      _ = (z.val : ZMod 2) :=
        ZMod.cast_natCast (R := ZMod 2) (pow_dvd_pow 2 hn) z.val
  rw [hcast]
  simpa using (ZMod.natCast_eq_natCast_iff' z.val 1 2).symm

theorem card_odd_zmod_two_pow (n : Nat) (hn : 1 ≤ n) :
    (Finset.univ.filter fun z : ZMod (2 ^ n) => z.val % 2 = 1).card = 2 ^ (n - 1) := by
  have heq : (Finset.univ.filter fun z : ZMod (2 ^ n) => z.val % 2 = 1) =
      Finset.univ.filter fun z : ZMod (2 ^ n) => ZMod.cast z = (1 : ZMod 2) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact zmod_two_pow_odd_iff_cast_one n hn z
  rw [heq]
  exact card_zmod_two_pow_cast_fiber n 1 hn (1 : ZMod 2)

theorem unifOddMod_apply_of_pos (n : Nat) (hn : 1 ≤ n) (z : ZMod (2 ^ n)) :
    unifOddMod n z = if z.val % 2 = 1 then (2 ^ (n - 1) : ℝ≥0∞)⁻¹ else 0 := by
  unfold unifOddMod
  rw [dite_eq_right (by omega)]
  rw [PMF.ofFinset_apply]
  congr 1
  rw [card_odd_zmod_two_pow n hn]
  norm_cast

theorem odd_and_valVec_eq_iff_cast (n n' : Nat) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) (hL : pre a n < n') (z : ZMod (2 ^ n')) :
    (z.val % 2 = 1 ∧ valVec z.val n = a) ↔
      (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a := by
  have hkn : pre a n + 1 ≤ n' := by omega
  have hdvd : 2 ^ (pre a n + 1) ∣ 2 ^ n' := pow_dvd_pow 2 hkn
  have hcast : (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) =
      (z.val : ZMod (2 ^ (pre a n + 1))) := by
    calc
      (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) =
          ZMod.cast (z.val : ZMod (2 ^ n')) :=
        congrArg (fun w : ZMod (2 ^ n') =>
          (ZMod.cast w : ZMod (2 ^ (pre a n + 1))))
            (ZMod.natCast_zmod_val z).symm
      _ = (z.val : ZMod (2 ^ (pre a n + 1))) :=
        ZMod.cast_natCast (R := ZMod (2 ^ (pre a n + 1))) hdvd z.val
  constructor
  · rintro ⟨hzodd, hzval⟩
    rw [hcast]
    exact (valVec_eq_iff_residue z.val n hzodd a ha).mp hzval
  · intro hz
    have hzr : (z.val : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a :=
      hcast.symm.trans hz
    have hmod := (ZMod.natCast_eq_natCast_iff' z.val (valuationResidue n a).val
      (2 ^ (pre a n + 1))).mp (hzr.trans (ZMod.natCast_zmod_val _).symm)
    have hrlt := (valuationResidue n a).val_lt
    rw [Nat.mod_eq_of_lt hrlt] at hmod
    have h2dvd : 2 ∣ 2 ^ (pre a n + 1) := by
      refine ⟨2 ^ pre a n, ?_⟩
      rw [pow_succ]
      omega
    have hzodd : z.val % 2 = 1 := by
      calc
        z.val % 2 = (z.val % 2 ^ (pre a n + 1)) % 2 :=
          (Nat.mod_mod_of_dvd z.val h2dvd).symm
        _ = (valuationResidue n a).val % 2 := by rw [hmod]
        _ = 1 := valuationResidue_odd n a ha
    exact ⟨hzodd, (valVec_eq_iff_residue z.val n hzodd a ha).mpr hzr⟩

theorem unifOddMod_map_valVec_apply (n n' : Nat) (a : Fin n -> Nat)
    (ha : ∀ i, 1 ≤ a i) (hL : pre a n < n') :
    ((unifOddMod n').map fun z => valVec z.val n) a = (geomHalf.iid n) a := by
  classical
  have hn' : 1 ≤ n' := by omega
  let c : ℝ≥0∞ := (2 ^ (n' - 1) : ℝ≥0∞)⁻¹
  rw [PMF.map_apply]
  have hterm : ∀ z : ZMod (2 ^ n'),
      (@ite ℝ≥0∞ (a = valVec z.val n) (Classical.propDecidable _)
        (unifOddMod n' z) 0) =
        if (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a then c else 0 := by
    intro z
    by_cases hz : (ZMod.cast z : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a
    · obtain ⟨hzodd, hzval⟩ := (odd_and_valVec_eq_iff_cast n n' a ha hL z).mpr hz
      rw [ite_eq_left hz, ite_eq_left hzval.symm, unifOddMod_apply_of_pos n' hn' z, ite_eq_left hzodd]
    · rw [ite_eq_right hz]
      by_cases hzodd : z.val % 2 = 1
      · have hzval : valVec z.val n ≠ a := by
          intro heq
          exact hz ((odd_and_valVec_eq_iff_cast n n' a ha hL z).mp ⟨hzodd, heq⟩)
        rw [ite_eq_right (Ne.symm hzval)]
      · rw [unifOddMod_apply_of_pos n' hn' z, ite_eq_right hzodd]
        split_ifs <;> rfl
  refine (tsum_congr fun z => hterm z).trans ?_
  rw [tsum_fintype]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [card_zmod_two_pow_cast_fiber n' (pre a n + 1) (by omega) (valuationResidue n a)]
  have hexp : n' - 1 = pre a n + (n' - (pre a n + 1)) := by omega
  have hpowNat : 2 ^ (n' - 1) = 2 ^ pre a n * 2 ^ (n' - (pre a n + 1)) := by
    rw [hexp, pow_add]
  have hpowEN : (2 ^ (n' - 1) : ℝ≥0∞) =
      (2 ^ pre a n : ℝ≥0∞) * (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) := by
    exact_mod_cast hpowNat
  dsimp [c]
  rw [hpowEN]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  rw [show (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
      ((2 ^ pre a n : ℝ≥0∞)⁻¹ * (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹) =
      (2 ^ pre a n : ℝ≥0∞)⁻¹ * ((2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
        (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹) by ring,
    show (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞) *
      (2 ^ (n' - (pre a n + 1)) : ℝ≥0∞)⁻¹ = 1 by
        exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)]
  rw [mul_one, ENNReal.inv_pow]
  exact (iid_geomHalf_apply_of_pos n a ha).symm

theorem valVec_pos (N n : Nat) (hN : N % 2 = 1) (i : Fin n) : 1 ≤ valVec N n i := by
  unfold valVec
  rw [Nat.padicValNat_def]
  apply one_le_multiplicity_of_dvd (by positivity)
  apply Nat.dvd_of_mod_eq_zero
  have hi : syr^[(i : Nat)] N % 2 = 1 := syr_iterate_odd N i hN
  omega

theorem iid_geomHalf_apply_eq_zero_of_not_pos (n : Nat) (a : Fin n -> Nat)
    (ha : ¬ ∀ i, 1 ≤ a i) : (geomHalf.iid n) a = 0 := by
  rw [iid_apply_eq_prod]
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  have hai : a i = 0 := by omega
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [geomHalf_apply, ite_eq_left hai]

theorem unifOddMod_map_valVec_apply_eq_zero_of_not_pos (n n' : Nat) (hn' : 1 ≤ n')
    (a : Fin n -> Nat) (ha : ¬ ∀ i, 1 ≤ a i) :
    ((unifOddMod n').map fun z => valVec z.val n) a = 0 := by
  classical
  rw [PMF.map_apply]
  apply tsum_eq_zero_iff.mpr
  intro z
  split_ifs with hz
  · by_cases hzodd : z.val % 2 = 1
    · exfalso
      apply ha
      rw [hz]
      exact fun i => valVec_pos z.val n hzodd i
    · rw [unifOddMod]
      rw [dite_eq_right (by omega), PMF.ofFinset_apply]
      rw [ite_eq_right hzodd]
  · rfl

theorem valVec_stable_below (N M n k : Nat) (hN : N % 2 = 1) (hM : M % 2 = 1)
    (hmod : N % 2 ^ k = M % 2 ^ k) (hL : pre (valVec N n) n < k) :
    valVec M n = valVec N n := by
  let a := valVec N n
  have ha : ∀ i, 1 ≤ a i := fun i => valVec_pos N n hN i
  have hkn : pre a n + 1 ≤ k := by
    dsimp [a]
    omega
  have hdvd : 2 ^ (pre a n + 1) ∣ 2 ^ k := pow_dvd_pow 2 hkn
  have hlow : M % 2 ^ (pre a n + 1) = N % 2 ^ (pre a n + 1) := by
    calc
      M % 2 ^ (pre a n + 1) = (M % 2 ^ k) % 2 ^ (pre a n + 1) :=
        (Nat.mod_mod_of_dvd M hdvd).symm
      _ = (N % 2 ^ k) % 2 ^ (pre a n + 1) := by rw [hmod]
      _ = N % 2 ^ (pre a n + 1) := Nat.mod_mod_of_dvd N hdvd
  have hNres : (N : ZMod (2 ^ (pre a n + 1))) = valuationResidue n a :=
    (valVec_eq_iff_residue N n hN a ha).mp rfl
  have hMN : (M : ZMod (2 ^ (pre a n + 1))) = (N : ZMod (2 ^ (pre a n + 1))) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hlow
  exact (valVec_eq_iff_residue M n hM a ha).mpr (hMN.trans hNres)

noncomputable def truncateVal (n k : Nat) (z : ZMod (2 ^ k)) : Option (Fin n -> Nat) :=
  if pre (valVec z.val n) n < k then some (valVec z.val n) else none

theorem truncateVal_natCast (N n k : Nat) (hN : N % 2 = 1) :
    truncateVal n k (N : ZMod (2 ^ k)) =
      if pre (valVec N n) n < k then some (valVec N n) else none := by
  rcases k with _ | k
  · simp [truncateVal]
  unfold truncateVal
  let M := ((N : ZMod (2 ^ (k + 1)))).val
  change (if pre (valVec M n) n < k + 1 then some (valVec M n) else none) = _
  have hmod : M % 2 ^ (k + 1) = N % 2 ^ (k + 1) := by
    dsimp [M]
    rw [ZMod.val_natCast]
    exact Nat.mod_mod _ _
  have hM : M % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ (k + 1) := by
      rw [pow_succ]
      exact ⟨2 ^ k, by rw [mul_comm]⟩
    calc
      M % 2 = (M % 2 ^ (k + 1)) % 2 := (Nat.mod_mod_of_dvd M h2dvd).symm
      _ = (N % 2 ^ (k + 1)) % 2 := by rw [hmod]
      _ = N % 2 := Nat.mod_mod_of_dvd N h2dvd
      _ = 1 := hN
  by_cases hL : pre (valVec N n) n < k + 1
  · have hv := valVec_stable_below N M n (k + 1) hN hM hmod.symm hL
    simp [hv, hL]
  · have hLM : ¬pre (valVec M n) n < k + 1 := by
      intro h
      have hv := valVec_stable_below M N n (k + 1) hM hN hmod h
      rw [← hv] at h
      exact hL h
    simp [hL, hLM]

open Classical in
theorem PMF.dTV_map_le {α β : Type*} (p q : PMF α) (f : α → β) :
    (p.map f).dTV (q.map f) ≤ p.dTV q := by
  let r : α → ℝ := fun a => (p a).toReal - (q a).toReal
  have hp : Summable fun a => (p a).toReal :=
    ENNReal.summable_toReal p.tsum_coe_ne_top
  have hq : Summable fun a => (q a).toReal :=
    ENNReal.summable_toReal q.tsum_coe_ne_top
  have hr : Summable r := hp.sub hq
  have habs : Summable fun a => |r a| := hr.abs
  have hreal (s : PMF α) (b : β) :
      ((s.map f) b).toReal = ∑' a, if b = f a then (s a).toReal else 0 := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
    · exact tsum_congr fun a => by
        rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    · intro a
      split
      · exact s.apply_ne_top a
      · exact ENNReal.zero_ne_top
  have hfiber (b : β) : Summable fun a => if b = f a then r a else 0 := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun a => norm_nonneg _) ?_ habs)
    intro a
    split <;> simp [Real.norm_eq_abs]
  have hfiber_abs (b : β) : Summable fun a => if b = f a then |r a| else 0 := by
    refine Summable.of_nonneg_of_le (fun a => by positivity) ?_ habs
    intro a
    split <;> simp
  have hdiff (b : β) :
      ((p.map f) b).toReal - ((q.map f) b).toReal =
        ∑' a, if b = f a then r a else 0 := by
    have hpf : Summable fun a => if b = f a then (p a).toReal else 0 := by
      refine Summable.of_nonneg_of_le (fun a => by positivity) ?_ hp
      intro a
      split <;> simp [ENNReal.toReal_nonneg]
    have hqf : Summable fun a => if b = f a then (q a).toReal else 0 := by
      refine Summable.of_nonneg_of_le (fun a => by positivity) ?_ hq
      intro a
      split <;> simp [ENNReal.toReal_nonneg]
    rw [hreal p b, hreal q b, ← hpf.tsum_sub hqf]
    refine tsum_congr fun a => ?_
    dsimp only [r]
    split <;> simp
  have hpoint (b : β) :
      |((p.map f) b).toReal - ((q.map f) b).toReal| ≤
        ∑' a, if b = f a then |r a| else 0 := by
    rw [hdiff b]
    have hnorm : Summable fun a => ‖if b = f a then r a else 0‖ := by
      refine (hfiber_abs b).congr fun a => ?_
      split <;> simp [Real.norm_eq_abs]
    calc
      |∑' a, if b = f a then r a else 0| = ‖∑' a, if b = f a then r a else 0‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∑' a, ‖if b = f a then r a else 0‖ := norm_tsum_le_tsum_norm hnorm
      _ = ∑' a, if b = f a then |r a| else 0 := tsum_congr fun a => by
        split <;> simp [Real.norm_eq_abs]
  have hprod : Summable fun ba : β × α =>
      if ba.1 = f ba.2 then |r ba.2| else 0 := by
    have hswap : Summable fun ab : α × β =>
        if ab.2 = f ab.1 then |r ab.1| else 0 := by
      rw [summable_prod_of_nonneg (fun ab => by positivity)]
      constructor
      · intro a
        exact summable_of_ne_finset_zero (s := {f a}) fun b hb => by
          rw [ite_eq_right (by simpa using hb)]
      · have hi : (fun a => ∑' b, if b = f a then |r a| else 0) = fun a => |r a| := by
          funext a
          rw [tsum_eq_single (f a)]
          · simp
          · intro b hb
            rw [ite_eq_right hb]
        rw [hi]
        exact habs
    refine ((Equiv.prodComm β α).summable_iff.mpr hswap).congr fun ba => ?_
    rfl
  have hout : Summable fun b => ∑' a, if b = f a then |r a| else 0 :=
    (summable_prod_of_nonneg (fun ba : β × α => by positivity)).mp hprod |>.2
  have hcol (a : α) : Summable fun b => if b = f a then |r a| else 0 :=
    summable_of_ne_finset_zero (s := {f a}) fun b hb => by
      rw [ite_eq_right (by simpa using hb)]
  unfold PMF.dTV
  calc
    (∑' b, |((p.map f) b).toReal - ((q.map f) b).toReal|) ≤
        ∑' b, ∑' a, if b = f a then |r a| else 0 :=
      (Summable.of_nonneg_of_le (fun b => abs_nonneg _) hpoint
        hout).tsum_le_tsum hpoint hout
    _ = ∑' a, ∑' b, if b = f a then |r a| else 0 :=
      (Summable.tsum_comm' hprod (fun b => hfiber_abs b) hcol).symm
    _ = ∑' a, |r a| := by
      refine tsum_congr fun a => ?_
      rw [tsum_eq_single (f a)]
      · simp
      · intro b hb
        rw [ite_eq_right hb]
    _ = ∑' a, |(p a).toReal - (q a).toReal| := rfl

noncomputable def truncateVec (n k : Nat) (a : Fin n → Nat) : Option (Fin n → Nat) :=
  if pre a n < k then some a else none

theorem PMF.map_truncateVec_some {n : Nat} (p : PMF (Fin n → Nat)) (k : Nat)
    (a : Fin n → Nat) :
    (p.map (truncateVec n k)) (some a) = if pre a n < k then p a else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases hL : pre a n < k
  · rw [ite_eq_left hL, tsum_eq_single a]
    · simp [truncateVec, hL]
    · intro b hb
      rw [ite_eq_right]
      intro heq
      by_cases hbL : pre b n < k
      · simp only [truncateVec, hbL, ite_eq_left, Option.some.injEq] at heq
        exact hb heq.symm
      · simp [truncateVec, hbL] at heq
  · rw [ite_eq_right hL]
    apply tsum_eq_zero_iff.mpr
    intro b
    split_ifs with heq
    · by_cases hbL : pre b n < k
      · simp only [truncateVec, hbL, ite_eq_left, Option.some.injEq] at heq
        exact (hL (heq ▸ hbL)).elim
      · simp [truncateVec, hbL] at heq
    · rfl

theorem PMF.option_ext {α : Type*} (p q : PMF (Option α))
    (h : ∀ a, p (some a) = q (some a)) : p = q := by
  classical
  apply PMF.ext
  intro x
  rcases x with _ | a
  · let rp := ∑' x, @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (p x)
    let rq := ∑' x, @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (q x)
    have hrest : rp = rq := by
      dsimp only [rp, rq]
      apply tsum_congr
      intro x
      rcases x with _ | a
      · simp
      · simp [h a]
    have hp := tsum_eq_add_tsum_ite (f := fun x => p x) none
    have hq := tsum_eq_add_tsum_ite (f := fun x => q x) none
    rw [p.tsum_coe] at hp
    rw [q.tsum_coe] at hq
    change 1 = p none + rp at hp
    change 1 = q none + rq at hq
    have hq' : 1 = q none + rp :=
      hq.trans (congrArg (fun t => q none + t) hrest.symm)
    have hfinite : rp ≠ ∞ := by
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      calc
        rp ≤ p none + rp := le_add_self
        _ = 1 := hp.symm
    apply (ENNReal.add_right_inj hfinite).mp
    simpa only [add_comm] using hp.symm.trans hq'
  · exact h a

theorem truncated_uniform_eq_geom (n k : Nat) :
    (((unifOddMod k).map fun z => valVec z.val n).map (truncateVec n k)) =
      (geomHalf.iid n).map (truncateVec n k) := by
  apply PMF.option_ext
  intro a
  rw [PMF.map_truncateVec_some, PMF.map_truncateVec_some]
  by_cases hL : pre a n < k
  · rw [ite_eq_left hL, ite_eq_left hL]
    by_cases ha : ∀ i, 1 ≤ a i
    · exact unifOddMod_map_valVec_apply n k a ha hL
    · have hk : 1 ≤ k := by omega
      rw [unifOddMod_map_valVec_apply_eq_zero_of_not_pos n k hk a ha,
        iid_geomHalf_apply_eq_zero_of_not_pos n a ha]
  · rw [ite_eq_right hL, ite_eq_right hL]

theorem PMF.dTV_le_of_truncateVec {n : Nat} (p q : PMF (Fin n → Nat)) (k : Nat) :
    p.dTV q ≤ 2 * (p.map (truncateVec n k)).dTV (q.map (truncateVec n k)) +
      2 * ∑' a, if k ≤ pre a n then (q a).toReal else 0 := by
  classical
  let D : ℝ := (p.map (truncateVec n k)).dTV (q.map (truncateVec n k))
  let tail (r : PMF (Fin n → Nat)) : ℝ :=
    ∑' a, if k ≤ pre a n then (r a).toReal else 0
  have mass_summable (r : PMF (Fin n → Nat)) : Summable fun a => (r a).toReal :=
    ENNReal.summable_toReal r.tsum_coe_ne_top
  have tail_summable (r : PMF (Fin n → Nat)) :
      Summable fun a => if k ≤ pre a n then (r a).toReal else 0 :=
    Summable.of_nonneg_of_le
      (fun a => by split <;> simp [ENNReal.toReal_nonneg])
      (fun a => by split <;> simp [ENNReal.toReal_nonneg]) (mass_summable r)
  have low_summable (r : PMF (Fin n → Nat)) :
      Summable fun a => if pre a n < k then (r a).toReal else 0 :=
    Summable.of_nonneg_of_le
      (fun a => by split <;> simp [ENNReal.toReal_nonneg])
      (fun a => by split <;> simp [ENNReal.toReal_nonneg]) (mass_summable r)
  have diff_summable (r s : PMF (Fin n → Nat)) :
      Summable fun a => |(r a).toReal - (s a).toReal| :=
    ((mass_summable r).sub (mass_summable s)).abs
  have map_diff_summable : Summable fun x =>
      |((p.map (truncateVec n k)) x).toReal -
        ((q.map (truncateVec n k)) x).toReal| :=
    ((ENNReal.summable_toReal (p.map (truncateVec n k)).tsum_coe_ne_top).sub
      (ENNReal.summable_toReal (q.map (truncateVec n k)).tsum_coe_ne_top)).abs
  have hlow : (∑' a, if pre a n < k then |(p a).toReal - (q a).toReal| else 0) ≤ D := by
    have hcomp : (fun a => |((p.map (truncateVec n k)) (some a)).toReal -
        ((q.map (truncateVec n k)) (some a)).toReal|) =
        fun a => if pre a n < k then |(p a).toReal - (q a).toReal| else 0 := by
      funext a
      rw [PMF.map_truncateVec_some, PMF.map_truncateVec_some]
      by_cases hL : pre a n < k <;> simp [hL]
    rw [← hcomp]
    exact tsum_comp_le_tsum_of_inj map_diff_summable (fun x => abs_nonneg _)
      (Option.some_injective _)
  have hnone (r : PMF (Fin n → Nat)) :
      ((r.map (truncateVec n k)) none).toReal = tail r := by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq]
    · dsimp only [tail]
      apply tsum_congr
      intro a
      by_cases hL : pre a n < k
      · simp [truncateVec, hL, show ¬k ≤ pre a n by omega]
      · simp [truncateVec, hL, show k ≤ pre a n by omega]
    · intro a
      split
      · exact r.apply_ne_top a
      · exact ENNReal.zero_ne_top
  have htailp : tail p ≤ tail q + D := by
    have hpoint : |((p.map (truncateVec n k)) none).toReal -
        ((q.map (truncateVec n k)) none).toReal| ≤ D := by
      dsimp only [D, PMF.dTV]
      exact map_diff_summable.le_tsum none (fun _ _ => abs_nonneg _)
    rw [hnone p, hnone q] at hpoint
    linarith [le_abs_self (tail p - tail q)]
  have hsplit : p.dTV q =
      (∑' a, if pre a n < k then |(p a).toReal - (q a).toReal| else 0) +
      (∑' a, if k ≤ pre a n then |(p a).toReal - (q a).toReal| else 0) := by
    unfold PMF.dTV
    rw [← (Summable.of_nonneg_of_le
      (fun a => by split <;> positivity)
      (fun a => by split <;> simp) (diff_summable p q)).tsum_add
      (Summable.of_nonneg_of_le
        (fun a => by split <;> positivity)
        (fun a => by split <;> simp) (diff_summable p q))]
    apply tsum_congr
    intro a
    by_cases hL : pre a n < k
    · have hn : ¬k ≤ pre a n := by omega
      simp [hL, hn]
    · have hn : k ≤ pre a n := Nat.le_of_not_gt hL
      simp [hL, hn]
  have hhigh : (∑' a, if k ≤ pre a n then |(p a).toReal - (q a).toReal| else 0) ≤
      tail p + tail q := by
    dsimp only [tail]
    have hs := (tail_summable p).add (tail_summable q)
    have hpoint : ∀ a,
        (if k ≤ pre a n then |(p a).toReal - (q a).toReal| else 0) ≤
          (if k ≤ pre a n then (p a).toReal else 0) +
            (if k ≤ pre a n then (q a).toReal else 0) := by
      intro a
      by_cases ha : k ≤ pre a n
      · simp only [ha, ite_eq_left]
        rw [abs_le]
        have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
        have hq0 : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
        constructor <;> linarith
      · simp [ha]
    have hsumdiff : Summable fun a =>
        if k ≤ pre a n then |(p a).toReal - (q a).toReal| else 0 :=
      Summable.of_nonneg_of_le (fun a => by positivity) hpoint hs
    calc
      (∑' a, if k ≤ pre a n then |(p a).toReal - (q a).toReal| else 0) ≤
          ∑' a, ((if k ≤ pre a n then (p a).toReal else 0) +
            (if k ≤ pre a n then (q a).toReal else 0)) :=
        hsumdiff.tsum_le_tsum hpoint hs
      _ = (∑' a, if k ≤ pre a n then (p a).toReal else 0) +
          ∑' a, if k ≤ pre a n then (q a).toReal else 0 :=
        (tail_summable p).tsum_add (tail_summable q)
  rw [hsplit]
  change _ ≤ 2 * D + 2 * tail q
  linarith

theorem PMF.map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hpa : p a = 0 := not_ne_iff.mp (mt (p.mem_support_iff a).mpr ha)
    simp [hpa]

theorem truncated_val_dTV_le (X : PMF Nat) (n k : Nat)
    (hodd : ∀ N ∈ X.support, N % 2 = 1) :
    ((X.map fun N => valVec N n).map (truncateVec n k)).dTV
        ((geomHalf.iid n).map (truncateVec n k)) ≤
      PMF.dTV (PMF.map (fun N => (N : ZMod (2 ^ k))) X) (unifOddMod k) := by
  let castMod : Nat → ZMod (2 ^ k) := fun N => (N : ZMod (2 ^ k))
  have hX : (X.map fun N => valVec N n).map (truncateVec n k) =
      (PMF.map castMod X).map (truncateVal n k) := by
    calc
      (X.map fun N => valVec N n).map (truncateVec n k) =
          X.map (truncateVec n k ∘ fun N => valVec N n) :=
        PMF.map_comp (p := X) (f := fun N => valVec N n) (truncateVec n k)
      _ = X.map (truncateVal n k ∘ castMod) := by
        apply PMF.map_congr_support
        intro N hN
        exact (truncateVal_natCast N n k (hodd N hN)).symm
      _ = (PMF.map castMod X).map (truncateVal n k) := by
        exact (PMF.map_comp (p := X) (f := castMod) (truncateVal n k)).symm
  have hU : ((unifOddMod k).map fun z => valVec z.val n).map (truncateVec n k) =
      (unifOddMod k).map (truncateVal n k) := by
    rw [PMF.map_comp]
    apply PMF.map_congr_support
    intro z hz
    rfl
  rw [hX, ← truncated_uniform_eq_geom n k, hU]
  change _ ≤ (PMF.map (fun z : ZMod (2 ^ k) => z) (PMF.map castMod X)).dTV
    (unifOddMod k)
  rw [show (fun z : ZMod (2 ^ k) => z) = id by rfl, PMF.map_id]
  exact PMF.dTV_map_le (PMF.map castMod X) (unifOddMod k) (truncateVal n k)

theorem PMF.expect_map_of_nonneg {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ)
    (hg : ∀ b, 0 ≤ g b) : (p.map f).expect g = p.expect (g ∘ f) := by
  unfold PMF.expect
  rw [← PMF.toReal_tsum_mul_ofReal (p.map f) g hg, PMF.tsum_map_mul]
  simpa only [Function.comp_apply] using
    PMF.toReal_tsum_mul_ofReal p (fun a => g (f a)) (fun a => hg (f a))

theorem pre_eq_fin_sum {n : ℕ} (a : Fin n → Nat) : pre a n = ∑ i, a i := by
  unfold pre
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => if h : i < n then a ⟨i, h⟩ else 0) n]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left i.isLt]

theorem iid_geomHalf_overflow_eq (n k : Nat) :
    (∑' a : Fin n → Nat, if k ≤ pre a n then ((geomHalf.iid n) a).toReal else 0) =
      (∑' L : Nat, if k ≤ L then ((iidSum geomHalf n) L).toReal else 0) := by
  let E : Set Nat := {L | k ≤ L}
  have hmap := PMF.expect_map_of_nonneg (geomHalf.iid n) (fun a => ∑ i, a i)
    (Set.indicator E 1) (fun L => Set.indicator_nonneg (fun _ _ => zero_le_one) L)
  rw [show (geomHalf.iid n).map (fun a => ∑ i, a i) = iidSum geomHalf n from rfl] at hmap
  unfold PMF.expect at hmap
  simpa only [Function.comp_apply, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
    mul_ite, mul_one, mul_zero, pre_eq_fin_sum] using hmap.symm

theorem geomHalf_overflow_le_Gweight (c₀ c C : ℝ) (hc₀ : 0 < c₀)
    (htail : ∀ (n : Nat) (lam : ℝ), 0 ≤ lam →
      (∑' L : Nat, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0) ≤
        C * Gweight (1 + n) (c * lam))
    (n k : Nat) (hsize : (2 + c₀) * n ≤ (k : ℝ)) :
    (∑' a : Fin n → Nat, if k ≤ pre a n then ((geomHalf.iid n) a).toReal else 0) ≤
      C * Gweight (1 + n) (c * (c₀ * n)) := by
  rw [iid_geomHalf_overflow_eq]
  have hdom : ∀ L : Nat,
      (if k ≤ L then ((iidSum geomHalf n) L).toReal else 0) ≤
        if c₀ * n ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 := by
    intro L
    by_cases hL : k ≤ L
    · have hLR : (k : ℝ) ≤ L := by exact_mod_cast hL
      have hdev : c₀ * n ≤ (L : ℝ) - 2 * n := by linarith
      rw [ite_eq_left hL, ite_eq_left (le_trans hdev (le_abs_self _))]
    · rw [ite_eq_right hL]
      positivity
  have hsum : Summable fun L : Nat =>
      if c₀ * n ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 :=
    Summable.of_nonneg_of_le (fun L => by split <;> positivity)
      (fun L => by split <;> simp [ENNReal.toReal_nonneg])
      (ENNReal.summable_toReal (iidSum geomHalf n).tsum_coe_ne_top)
  exact le_trans ((Summable.of_nonneg_of_le (fun L => by split <;> positivity) hdom hsum).tsum_le_tsum
    hdom hsum) (htail n (c₀ * n) (mul_nonneg hc₀.le (Nat.cast_nonneg n)))

noncomputable def linearDecay (d : ℝ) : ℝ := min (d ^ 2 / 2) d

theorem linearDecay_pos {d : ℝ} (hd : 0 < d) : 0 < linearDecay d := by
  unfold linearDecay
  exact lt_min (div_pos (sq_pos_of_pos hd) (by norm_num)) hd

theorem Gweight_linear_le (d : ℝ) (hd : 0 < d) (n : Nat) :
    Gweight (1 + n) (d * n) ≤ 2 * Real.exp (-linearDecay d * n) := by
  rcases n with _ | n
  · norm_num [Gweight]
  have hn : (1 : ℝ) ≤ (n + 1 : Nat) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hden : 0 < (1 : ℝ) + (n + 1 : Nat) := by positivity
  have hd2 : 0 ≤ d ^ 2 / 2 := by positivity
  have hgamma1 : linearDecay d ≤ d ^ 2 / 2 := min_le_left _ _
  have hgamma2 : linearDecay d ≤ d := min_le_right _ _
  have hquad : linearDecay d * (n + 1 : Nat) ≤
      (d * (n + 1 : Nat)) ^ 2 / (1 + (n + 1 : Nat)) := by
    apply (le_div_iff₀ hden).2
    calc
      linearDecay d * (n + 1 : Nat) * (1 + (n + 1 : Nat)) ≤
          (d ^ 2 / 2) * (n + 1 : Nat) * (1 + (n + 1 : Nat)) := by gcongr
      _ ≤ (d ^ 2 / 2) * (n + 1 : Nat) * (2 * (n + 1 : Nat)) := by
        gcongr; linarith
      _ = (d * (n + 1 : Nat)) ^ 2 := by ring
  have hlin : linearDecay d * (n + 1 : Nat) ≤ |d * (n + 1 : Nat)| := by
    rw [abs_of_pos (mul_pos hd (by positivity))]
    gcongr
  unfold Gweight
  have he1 : Real.exp (-(d * (n + 1 : Nat)) ^ 2 / (1 + (n + 1 : Nat))) ≤
      Real.exp (-linearDecay d * (n + 1 : Nat)) :=
    Real.exp_le_exp.mpr (by
      rw [show -(d * (n + 1 : Nat)) ^ 2 / (1 + (n + 1 : Nat)) =
        -((d * (n + 1 : Nat)) ^ 2 / (1 + (n + 1 : Nat))) by ring]
      linarith)
  have he2 : Real.exp (-|d * (n + 1 : Nat)|) ≤
      Real.exp (-linearDecay d * (n + 1 : Nat)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    Real.exp (-(d * (n + 1 : Nat)) ^ 2 / (1 + (n + 1 : Nat))) +
        Real.exp (-|d * (n + 1 : Nat)|) ≤
      Real.exp (-linearDecay d * (n + 1 : Nat)) +
        Real.exp (-linearDecay d * (n + 1 : Nat)) := add_le_add he1 he2
    _ = 2 * Real.exp (-linearDecay d * (n + 1 : Nat)) := by ring

noncomputable def finalDecay (d : ℝ) : ℝ := min (Real.log 2) (linearDecay d)

theorem finalDecay_pos {d : ℝ} (hd : 0 < d) : 0 < finalDecay d := by
  unfold finalDecay
  exact lt_min (Real.log_pos one_lt_two) (linearDecay_pos hd)

theorem exp_linearDecay_le_two_rpow (d : ℝ) (n : Nat) :
    Real.exp (-linearDecay d * n) ≤
      (2 : ℝ) ^ (-(finalDecay d / Real.log 2) * (n : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heq : Real.log 2 * (-(finalDecay d / Real.log 2) * (n : ℝ)) =
      -finalDecay d * n := by field_simp
  rw [heq]
  apply Real.exp_le_exp.mpr
  have hle : finalDecay d ≤ linearDecay d := min_le_right _ _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

theorem two_rpow_neg_nat_le (d : ℝ) (hd : 0 < d) (n k : Nat)
    (hnk : (n : ℝ) ≤ k) :
    (2 : ℝ) ^ (-(k : ℝ)) ≤
      (2 : ℝ) ^ (-(finalDecay d / Real.log 2) * (n : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrho : finalDecay d ≤ Real.log 2 := min_le_left _ _
  have hc1 : finalDecay d / Real.log 2 ≤ 1 := (div_le_one hlog).2 hrho
  have hc10 : 0 ≤ finalDecay d / Real.log 2 :=
    (div_nonneg (finalDecay_pos hd).le hlog.le)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

noncomputable def c_valuationDist (c₀ : ℝ) : ℝ :=
  finalDecay (c_geomTail * c₀) / Real.log 2

theorem c_valuationDist_pos {c₀ : ℝ} (hc₀ : 0 < c₀) : 0 < c_valuationDist c₀ :=
  div_pos (finalDecay_pos (mul_pos c_geomTail_pos hc₀)) (Real.log_pos one_lt_two)

noncomputable def C_valuationDistC (K : ℝ) : ℝ := 2 * K + 4 * C_geomTail

theorem C_valuationDistC_pos {K : ℝ} (hK : 0 < K) : 0 < C_valuationDistC K := by
  unfold C_valuationDistC; nlinarith [C_geomTail_pos]

theorem valuation_dist_atC (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C_valuationDistC K * (2 : ℝ) ^ (-(c_valuationDist c₀) * (n : ℝ)) := by
  have htail := geomHalf_tail_bound_atC
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  have hc : 0 < c_geomTail := c_geomTail_pos
  set c : ℝ := c_geomTail with hcdef
  let d := c * c₀
  let c₁ := finalDecay d / Real.log 2
  have hc₁eq : c₁ = c_valuationDist c₀ := rfl
  let C := 2 * K + 4 * Ct
  have hd : 0 < d := mul_pos hc hc₀
  have hc₁ : 0 < c₁ := div_pos (finalDecay_pos hd) (Real.log_pos one_lt_two)
  have hC : 0 < C := by dsimp only [C]; positivity
  rw [← hc₁eq, show C_valuationDistC K = C from rfl]
  intro n n' X hsize hodd hmod
  let P := X.map fun N => valVec N n
  let Q := geomHalf.iid n
  let T : ℝ := ∑' a : Fin n → Nat, if n' ≤ pre a n then (Q a).toReal else 0
  have htrunc : (P.map (truncateVec n n')).dTV (Q.map (truncateVec n n')) ≤
      K * (2 : ℝ) ^ (-(n' : ℝ)) := by
    exact (truncated_val_dTV_le X n n' hodd).trans hmod
  have hrec := PMF.dTV_le_of_truncateVec P Q n'
  have hoverG : T ≤ Ct * Gweight (1 + n) (c * (c₀ * n)) := by
    exact geomHalf_overflow_le_Gweight c₀ c Ct hc₀ htail n n' hsize
  have harg : c * (c₀ * (n : ℝ)) = d * n := by dsimp only [d]; ring
  have hoverExp : T ≤ 2 * Ct * Real.exp (-linearDecay d * n) := by
    calc
      T ≤ Ct * Gweight (1 + n) (c * (c₀ * n)) := hoverG
      _ = Ct * Gweight (1 + n) (d * n) := by rw [harg]
      _ ≤ Ct * (2 * Real.exp (-linearDecay d * n)) := by
        gcongr
        exact Gweight_linear_le d hd n
      _ = 2 * Ct * Real.exp (-linearDecay d * n) := by ring
  have hn'n : (n : ℝ) ≤ n' := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hresDecay := two_rpow_neg_nat_le d hd n n' hn'n
  have hgeomDecay := exp_linearDecay_le_two_rpow d n
  have hresDecay' : (2 : ℝ) ^ (-(n' : ℝ)) ≤
      (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by simpa only [c₁] using hresDecay
  have hgeomDecay' : Real.exp (-linearDecay d * n) ≤
      (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by simpa only [c₁] using hgeomDecay
  change P.dTV Q ≤ C * (2 : ℝ) ^ (-c₁ * (n : ℝ))
  have hpow0 : 0 ≤ (2 : ℝ) ^ (-c₁ * (n : ℝ)) := Real.rpow_nonneg (by norm_num) _
  calc
    P.dTV Q ≤ 2 * (P.map (truncateVec n n')).dTV (Q.map (truncateVec n n')) + 2 * T := hrec
    _ ≤ 2 * (K * (2 : ℝ) ^ (-(n' : ℝ))) +
        2 * (2 * Ct * Real.exp (-linearDecay d * n)) := by gcongr
    _ ≤ 2 * K * (2 : ℝ) ^ (-c₁ * (n : ℝ)) +
        4 * Ct * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by
      apply add_le_add
      · simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hresDecay' (mul_nonneg (by norm_num) hK.le)
      · have hm := mul_le_mul_of_nonneg_left hgeomDecay'
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hCt.le)
        convert hm using 1; ring
    _ = C * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by dsimp only [C]; ring

/-- `valuation_dist` with the `c`-slot pinned to `c_valuationDist c₀`; only `C` stays
existential. Sibling of the ratified `valuation_dist`, which delegates here.
Now delegates to the fully-pinned `valuation_dist_atC`. -/
theorem valuation_dist_explicit (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C * (2 : ℝ) ^ (-(c_valuationDist c₀) * (n : ℝ)) :=
  ⟨C_valuationDistC K, C_valuationDistC_pos hK, valuation_dist_atC c₀ K hc₀ hK⟩

/-- **Proposition 1.9.** The valuation vector of an odd distribution whose reduction
modulo `2ⁿ'` is close to uniform is exponentially close to `Geom(2)ⁿ`. -/
theorem valuation_dist (c₀ K : ℝ) (hc₀ : 0 < c₀) (hK : 0 < K) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ (n n' : ℕ) (X : PMF ℕ),
      (2 + c₀) * n ≤ (n' : ℝ) →
      (∀ N ∈ X.support, N % 2 = 1) →
      PMF.dTV (X.map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n') ≤ K * (2 : ℝ) ^ (-(n' : ℝ)) →
      PMF.dTV (X.map fun N => valVec N n) (PMF.iid geomHalf n)
        ≤ C * (2 : ℝ) ^ (-c₁ * (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := valuation_dist_explicit c₀ K hc₀ hK
  exact ⟨c_valuationDist c₀, C, c_valuationDist_pos hc₀, hC, h⟩

theorem two_rpow_decay_mono {c c' : ℝ} (hcc' : c ≤ c') (n : Nat) :
    (2 : ℝ) ^ (-c' * (n : ℝ)) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Sec5.FirstPassage -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- `T_x(N) < ∞`: the Syracuse orbit of `N` eventually drops to `≤ x`. -/
def passes (x N : ℕ) : Prop := ∃ n, syr^[n] N ≤ x

/-- First passage time `T_x(N)` below `x` (junk `0` if it never passes). -/
noncomputable def passTime (x N : ℕ) : ℕ := sInf {n | syr^[n] N ≤ x}

open Classical in
/-- First passage location `Pass_x(N)`, with the paper's `Syr^∞ := 1` convention. -/
noncomputable def passLoc (x N : ℕ) : ℕ := if passes x N then syr^[passTime x N] N else 1

theorem passTime_stepback (x N k : ℕ) (hpass : passes x N) (hk : k ≤ passTime x N) :
    passes x (syr^[k] N) ∧ passTime x (syr^[k] N) = passTime x N - k ∧
      passLoc x (syr^[k] N) = passLoc x N := by
  classical
  set T := passTime x N with hT
  have hne : {n | syr^[n] N ≤ x}.Nonempty := hpass
  have hTmem : syr^[T] N ≤ x := Nat.sInf_mem hne
  -- `syr^[i] (syr^[k] N) = syr^[k+i] N`
  have hshift : ∀ i, syr^[i] (syr^[k] N) = syr^[k + i] N := by
    intro i; rw [← Function.iterate_add_apply]; congr 1; omega
  -- passes: witness `i = T - k`
  have hpassM : passes x (syr^[k] N) := by
    refine ⟨T - k, ?_⟩
    rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
  refine ⟨hpassM, ?_, ?_⟩
  · -- passTime x (syr^[k] N) = T - k
    have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
      Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
    have hle1 : passTime x (syr^[k] N) ≤ T - k := by
      apply Nat.sInf_le
      show syr^[T - k] (syr^[k] N) ≤ x
      rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
    have hle2 : T - k ≤ passTime x (syr^[k] N) := by
      have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by
        rw [← hshift]; exact hMmem
      have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
      omega
    exact Nat.le_antisymm hle1 hle2
  · -- passLoc unchanged
    have hTM : passTime x (syr^[k] N) = T - k := by
      have hMmem : syr^[passTime x (syr^[k] N)] (syr^[k] N) ≤ x :=
        Nat.sInf_mem (show {n | syr^[n] (syr^[k] N) ≤ x}.Nonempty from hpassM)
      have hle1 : passTime x (syr^[k] N) ≤ T - k := by
        apply Nat.sInf_le
        show syr^[T - k] (syr^[k] N) ≤ x
        rw [hshift, show k + (T - k) = T from by omega]; exact hTmem
      have hle2 : T - k ≤ passTime x (syr^[k] N) := by
        have hin : syr^[k + passTime x (syr^[k] N)] N ≤ x := by rw [← hshift]; exact hMmem
        have hTle : T ≤ k + passTime x (syr^[k] N) := Nat.sInf_le hin
        omega
      exact Nat.le_antisymm hle1 hle2
    unfold passLoc
    rw [ite_eq_left hpassM, ite_eq_left hpass, hTM, hshift, show k + (T - k) = T from by omega]

/-- The odd numbers in `[lo, hi]`, as a `Finset` (window support). -/
noncomputable def logWindow (lo hi : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil hi + 1)).filter fun N => N % 2 = 1 ∧ lo ≤ (N : ℝ) ∧ (N : ℝ) ≤ hi

/-- Log-uniform distribution on the odd numbers in `[lo, hi]` (mass `∝ 1/N`);
falls back to `pure 1` when the window is empty. -/
noncomputable def logUnifOdd (lo hi : ℝ) : PMF ℕ :=
  if h : (logWindow lo hi).Nonempty then
    PMF.ofFinset
      (fun N => if N ∈ logWindow lo hi then
          (N : ℝ≥0∞)⁻¹ / ∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹ else 0)
      (logWindow lo hi)
      (by
        -- denominator `D = ∑_{M∈W} M⁻¹` is positive (nonempty window) and finite (odd ⇒ M≠0),
        -- so `∑_{N∈W} N⁻¹/D = D/D = 1`.
        have hnetop : (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) ≠ ∞ := by
          rw [ENNReal.sum_ne_top]
          intro M hM
          rw [ENNReal.inv_ne_top]
          simp only [logWindow, Finset.mem_filter] at hM
          have : M % 2 = 1 := hM.2.1
          simp only [ne_eq, Nat.cast_eq_zero]; omega
        have hne0 : (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) ≠ 0 := by
          obtain ⟨M₀, hM₀⟩ := h
          intro hsum0
          rw [Finset.sum_eq_zero_iff] at hsum0
          have h0 := hsum0 M₀ hM₀
          rw [ENNReal.inv_eq_zero] at h0
          exact ENNReal.natCast_ne_top M₀ h0
        rw [Finset.sum_congr rfl (fun N hN => ite_eq_left hN)]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ENNReal.mul_inv_cancel hne0 hnetop])
      (by intro a ha; rw [ite_eq_right ha])
  else PMF.pure 1

/-- Paper (1.18): the scaling exponent `α = 1.001`. -/
def alpha : ℝ := 1.001

/-- Paper (5.1): `n₀ := ⌊log x / (10 log 2)⌋`, so `2^{n₀} ≍ x^{0.1}`. -/
noncomputable def nZero (x : ℝ) : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊

/-- Paper (5.2): `m₀ := ⌊(α−1)/100 · log x⌋` — the fixed number of backward steps. -/
noncomputable def mZero (x : ℝ) : ℕ := ⌊(alpha - 1) / 100 * Real.log x⌋₊

theorem logUnifOdd_support_le {lo hi : ℝ} (hhi : 1 ≤ hi)
    {N : ℕ} (hN : N ∈ (logUnifOdd lo hi).support) : N % 2 = 1 ∧ (N : ℝ) ≤ hi := by
  unfold logUnifOdd at hN
  by_cases h : (logWindow lo hi).Nonempty
  · rw [dite_eq_left h, PMF.mem_support_ofFinset_iff] at hN
    have hw := hN.1
    simp only [logWindow, Finset.mem_filter, Finset.mem_range] at hw
    exact ⟨hw.2.1, hw.2.2.2⟩
  · rw [dite_eq_right h, PMF.mem_support_iff, PMF.pure_apply] at hN
    have hN1 : N = 1 := by by_contra hne; simp [hne] at hN
    subst hN1
    exact ⟨by norm_num, by exact_mod_cast hhi⟩

theorem logUnifOdd_map_even_zero {lo hi : ℝ} (hhi : 1 ≤ hi) {n' : ℕ} (hn' : 0 < n')
    (r : ZMod (2 ^ n')) (hr : r.val % 2 = 0) :
    ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r = 0 := by
  rw [show (fun N : ZMod (2 ^ n') => N) = id from rfl, PMF.map_id]
  show (PMF.map (fun N : ℕ => (N : ZMod (2 ^ n'))) (logUnifOdd lo hi)) r = 0
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro N
  split_ifs with hcond
  · by_contra hne
    have hsupp : N ∈ (logUnifOdd lo hi).support := hne
    have hodd : N % 2 = 1 := (logUnifOdd_support_le hhi hsupp).1
    have hval : ((N : ℕ) : ZMod (2 ^ n')).val % 2 = 1 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd N (dvd_pow_self 2 hn'.ne')]; exact hodd
    have hr1 : r.val % 2 = 1 := by rw [hcond]; exact hval
    omega
  · rfl

theorem intTest_numeric_atX :
    ∀ x : ℝ, (1 : ℝ) ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (2 : ℝ) ^ (3 * (nZero x : ℝ)) / y ≤ (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) := by
  intro x hx1 y hy
  have hxpos : (0 : ℝ) < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 0 ≤ Real.log x / (10 * Real.log 2) := by positivity
  have hν_le : (nZero x : ℝ) * (10 * Real.log 2) ≤ Real.log x := by
    have h : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le harg
    exact (le_div_iff₀ (by positivity)).mp h
  have h6le : (2 : ℝ) ^ (6 * (nZero x : ℝ)) ≤ x ^ (0.6 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le, hlog2, hL0]
  have hy6 : x ^ (0.6 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have h6y : (2 : ℝ) ^ (6 * (nZero x : ℝ)) ≤ y := le_trans h6le hy6
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) h6y
  rw [div_le_iff₀ hypos]
  have hsplit : (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * (2 : ℝ) ^ (6 * (nZero x : ℝ))
      = (2 : ℝ) ^ (3 * (nZero x : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc (2 : ℝ) ^ (3 * (nZero x : ℝ))
      = (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * (2 : ℝ) ^ (6 * (nZero x : ℝ)) := hsplit.symm
    _ ≤ (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) * y :=
        mul_le_mul_of_nonneg_left h6y (Real.rpow_nonneg (by norm_num) _)

theorem l1_normalize_telescope {ι : Type*} (O : Finset ι) (s : ι → ℝ) (D t ε : ℝ)
    (hDpos : 0 < D) (hD : D = ∑ r ∈ O, s r)
    (hdev : ∀ r ∈ O, |s r - t| ≤ ε) :
    ∑ r ∈ O, |s r / D - ((O.card : ℝ))⁻¹| ≤ 2 * ε * (O.card : ℝ) / D := by
  by_cases hcard : O.card = 0
  · rw [Finset.card_eq_zero] at hcard
    simp [hcard]
  set c : ℝ := (O.card : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Nat.pos_of_ne_zero hcard
  -- the average `D/c` is within `ε` of the shared target `t`
  have hDavg : |D / c - t| ≤ ε := by
    have heq : D / c - t = (∑ r ∈ O, (s r - t)) / c := by
      rw [hD, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hc]
      field_simp
    rw [heq, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
    calc |∑ r ∈ O, (s r - t)| ≤ ∑ r ∈ O, |s r - t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ O, ε := Finset.sum_le_sum hdev
      _ = ε * c := by rw [Finset.sum_const, nsmul_eq_mul, ← hc]; ring
  -- each class mass is within `2ε` of the average
  have hterm : ∀ r ∈ O, |s r - D / c| ≤ 2 * ε := by
    intro r hr
    calc |s r - D / c| ≤ |s r - t| + |t - D / c| := _root_.abs_sub_le _ _ _
      _ ≤ ε + ε := add_le_add (hdev r hr) (by rw [abs_sub_comm]; exact hDavg)
      _ = 2 * ε := by ring
  -- rewrite each normalized deviation and sum
  have hrw : ∀ r ∈ O, |s r / D - c⁻¹| = |s r - D / c| / D := by
    intro r _
    rw [show s r / D - c⁻¹ = (s r - D / c) / D by field_simp, abs_div, abs_of_pos hDpos]
  rw [Finset.sum_congr rfl hrw, ← Finset.sum_div, div_le_div_iff_of_pos_right hDpos]
  calc ∑ r ∈ O, |s r - D / c| ≤ ∑ _r ∈ O, 2 * ε := Finset.sum_le_sum hterm
    _ = 2 * ε * c := by rw [Finset.sum_const, nsmul_eq_mul, ← hc]; ring

/-- Raw class mass `S_r := ∑_{N ∈ W, N ≡ r (mod 2^{n'})} 1/N` for the log-uniform window
`W = logWindow lo hi`.  The pushforward of `logUnifOdd` mod `2^{n'}` puts real mass `S_r / D` on
residue `r`, where `D = windowMass`. -/
noncomputable def classMass (lo hi : ℝ) (n' : ℕ) (r : ZMod (2 ^ n')) : ℝ :=
  ∑ N ∈ (logWindow lo hi).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r), (N : ℝ)⁻¹

/-- Total window mass `D := ∑_{N ∈ W} 1/N` (the log-uniform normalizer, in ℝ). -/
noncomputable def windowMass (lo hi : ℝ) : ℝ := ∑ N ∈ logWindow lo hi, (N : ℝ)⁻¹

/-- Apply lemma for `logUnifOdd` in the nonempty-window case: mass `∝ 1/N` on the window. -/
theorem logUnifOdd_apply_of_nonempty {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) (N : ℕ) :
    logUnifOdd lo hi N
      = if N ∈ logWindow lo hi then
          (N : ℝ≥0∞)⁻¹ / (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) else 0 := by
  unfold logUnifOdd
  rw [dite_eq_left h, PMF.ofFinset_apply]

theorem map_res_apply_toReal {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) {n' : ℕ}
    (r : ZMod (2 ^ n')) :
    (((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r).toReal
      = classMass lo hi n' r / windowMass lo hi := by
  -- odd ⇒ every window element is nonzero (needed for `toReal` of `(N)⁻¹`)
  have hne : ∀ N ∈ logWindow lo hi, (N : ℝ≥0∞) ≠ 0 := by
    intro N hN
    simp only [logWindow, Finset.mem_filter] at hN
    have : N % 2 = 1 := hN.2.1
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  -- ENNReal pushforward value: `S_r^{en} / D^{en}`
  have hmap : ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r
      = (∑ N ∈ (logWindow lo hi).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r), (N : ℝ≥0∞)⁻¹)
          / (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹) := by
    rw [show (fun N : ZMod (2 ^ n') => N) = id from rfl, PMF.map_id]
    show (PMF.map (fun N : ℕ => (N : ZMod (2 ^ n'))) (logUnifOdd lo hi)) r = _
    rw [PMF.map_apply]
    rw [tsum_eq_sum (s := logWindow lo hi) (fun N hN => by
      rw [logUnifOdd_apply_of_nonempty h, ite_eq_right hN]; split_ifs <;> rfl)]
    -- ENNReal has no `sum_div`; push the normalizer as `* D⁻¹` instead.
    rw [Finset.sum_filter, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun N hN => ?_
    rw [logUnifOdd_apply_of_nonempty h, ite_eq_left hN]
    by_cases hc : (N : ZMod (2 ^ n')) = r
    · rw [ite_eq_left hc.symm, ite_eq_left hc, div_eq_mul_inv]
    · rw [ite_eq_right (fun hh => hc hh.symm), ite_eq_right hc, zero_mul]
  rw [hmap, ENNReal.toReal_div]
  congr 1
  · rw [ENNReal.toReal_sum fun N hN => by
      rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
      exact fun h0 => hne N (Finset.mem_of_mem_filter N hN) (by simp [h0])]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [ENNReal.toReal_sum fun M hM => by
      rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]
      exact fun h0 => hne M hM (by simp [h0])]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Casting an odd `N` to `ZMod (2^{n'})` (`n' ≥ 1`) preserves the low bit. -/
theorem cast_val_odd {n' : ℕ} (hn' : 0 < n') {N : ℕ} (hN : N % 2 = 1) :
    ((N : ZMod (2 ^ n')).val) % 2 = 1 := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd N (dvd_pow_self 2 hn'.ne')]; exact hN

theorem windowMass_eq_sum_classMass {lo hi : ℝ} {n' : ℕ} (hn' : 0 < n') :
    windowMass lo hi
      = ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 ^ n') => r.val % 2 = 1),
          classMass lo hi n' r := by
  classical
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  unfold windowMass classMass
  refine (Finset.sum_fiberwise_of_maps_to (fun N hN => ?_) _).symm
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, cast_val_odd hn' ?_⟩
  simp only [logWindow, Finset.mem_filter] at hN
  exact hN.2.1

theorem intTest_dTV_le {lo hi : ℝ} (hhi : 1 ≤ hi) (hne : (logWindow lo hi).Nonempty)
    {n' : ℕ} (hn' : 0 < n') {t ε : ℝ} (hDpos : 0 < windowMass lo hi)
    (hdev : ∀ r : ZMod (2 ^ n'), r.val % 2 = 1 → |classMass lo hi n' r - t| ≤ ε) :
    PMF.dTV ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n')
      ≤ 2 * ε * ((2 ^ (n' - 1) : ℕ) : ℝ) / windowMass lo hi := by
  classical
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  set O : Finset (ZMod (2 ^ n')) := Finset.univ.filter (fun r => r.val % 2 = 1) with hOdef
  have hcard : O.card = 2 ^ (n' - 1) := card_odd_zmod_two_pow n' hn'
  -- the uniform mass on an odd residue in `ℝ`
  have hu : ((2 ^ (n' - 1) : ℝ≥0∞)⁻¹).toReal = (O.card : ℝ)⁻¹ := by
    rw [hcard, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
  -- Step 1: dTV collapses to the odd residues
  have hdtv : PMF.dTV ((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) (unifOddMod n')
      = ∑ r ∈ O, |classMass lo hi n' r / windowMass lo hi - (O.card : ℝ)⁻¹| := by
    unfold PMF.dTV
    rw [tsum_fintype,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : ZMod (2 ^ n') => r.val % 2 = 1),
      ← hOdef]
    have heven : ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 ^ n') => ¬ r.val % 2 = 1),
        |(((logUnifOdd lo hi).map fun N => (N : ZMod (2 ^ n'))) r).toReal
          - (unifOddMod n' r).toReal| = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter] at hr
      have hre : r.val % 2 = 0 := by omega
      rw [logUnifOdd_map_even_zero hhi hn' r hre, unifOddMod_apply_of_pos n' hn' r, ite_eq_right (by omega)]
      simp
    rw [heven, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [map_res_apply_toReal hne r, unifOddMod_apply_of_pos n' hn' r, ite_eq_left hr.2, hu]
  rw [hdtv]
  calc ∑ r ∈ O, |classMass lo hi n' r / windowMass lo hi - (O.card : ℝ)⁻¹|
      ≤ 2 * ε * (O.card : ℝ) / windowMass lo hi :=
        l1_normalize_telescope O (classMass lo hi n') (windowMass lo hi) t ε hDpos
          (windowMass_eq_sum_classMass hn') (fun r hr => hdev r ((Finset.mem_filter.mp hr).2))
    _ = 2 * ε * ((2 ^ (n' - 1) : ℕ) : ℝ) / windowMass lo hi := by rw [hcard]

noncomputable def X_nZeroPos : ℝ := 2 ^ 11

theorem nZero_pos_atX : ∀ x : ℝ, X_nZeroPos ≤ x → 0 < nZero x := by
  rw [show X_nZeroPos = 2 ^ 11 from rfl]
  intro x hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold nZero
  rw [Nat.floor_pos, le_div_iff₀ (by positivity)]
  have hmono : Real.log ((2 : ℝ) ^ 11) ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.log_pow] at hmono
  push_cast at hmono
  nlinarith [hmono, hlog2]

noncomputable def X_windowBase : ℝ := max X_nZeroPos ((2 : ℝ) ^ (2000 : ℝ))

theorem harmonic_ap_integral_bound {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (n : ℕ) :
    |(∑ i ∈ Finset.range n, (a + M * i)⁻¹) - M⁻¹ * Real.log ((a + M * n) / a)| ≤ a⁻¹ := by
  set f : ℝ → ℝ := fun x => (a + M * x)⁻¹ with hf
  -- antitonicity of `f` on `[0, n]`
  have hAnti : AntitoneOn f (Set.Icc (0 : ℝ) (0 + (n : ℝ))) := by
    intro u hu v hv huv
    have hpu : 0 < a + M * u := by have := hu.1; positivity
    have hle : a + M * u ≤ a + M * v := by nlinarith [hM.le]
    exact inv_anti₀ hpu hle
  -- the integral value
  have hInt : (∫ x in (0 : ℝ)..(0 + (n : ℝ)), f x) = M⁻¹ * Real.log ((a + M * n) / a) := by
    have hsub : (∫ x in (0 : ℝ)..(n : ℝ), (a + M * x)⁻¹)
        = M⁻¹ • ∫ x in (a + M * 0)..(a + M * (n : ℝ)), x⁻¹ :=
      intervalIntegral.integral_comp_add_mul (f := fun t => t⁻¹) hM.ne' a
    have hmem : (0 : ℝ) ∉ Set.uIcc (a + M * 0) (a + M * (n : ℝ)) := by
      intro hc
      rw [Set.mem_uIcc] at hc
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith [ha, hM.le, hn0]
    rw [zero_add]
    simp only [hf]
    rw [hsub, integral_inv hmem, smul_eq_mul, mul_zero, add_zero]
  -- the two integral-test inequalities, normalized to `(a + M * i)⁻¹`
  have h1 := AntitoneOn.sum_le_integral hAnti
  have h2 := AntitoneOn.integral_le_sum hAnti
  rw [hInt] at h1 h2
  simp only [hf, zero_add, Nat.cast_add, Nat.cast_one] at h1 h2
  set S := ∑ i ∈ Finset.range n, (a + M * (i : ℝ))⁻¹ with hSdef
  -- telescoping bound on `S − ∑ f(i+1)`
  have htel := Finset.sum_range_sub' (fun i : ℕ => (a + M * (i : ℝ))⁻¹) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero] at htel
  have hSminus : S - (∑ i ∈ Finset.range n, (a + M * ((i : ℝ) + 1))⁻¹) = a⁻¹ - (a + M * (n : ℝ))⁻¹ := by
    rw [hSdef, ← Finset.sum_sub_distrib]; exact htel
  have hpos_end : 0 ≤ (a + M * (n : ℝ))⁻¹ := by positivity
  have hainv : (0 : ℝ) ≤ a⁻¹ := by positivity
  -- assemble: `0 ≤ S − I ≤ a⁻¹`
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, hSminus, hpos_end, hainv]

theorem window_arith {x : ℝ} (hx : (2:ℝ) ^ (2000:ℝ) ≤ x) {y : ℝ}
    (hy : y = x ^ alpha ∨ y = x ^ alpha ^ 2) :
    ((2 ^ (3 * nZero x) : ℕ) : ℝ) ≤ y ∧ 2 * y ≤ y ^ alpha := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1le2000 : (1:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) := by
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx1 : (1:ℝ) ≤ x := le_trans h1le2000 hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hxbig : (2:ℝ) ^ (1000:ℝ) ≤ x := by
    refine le_trans ?_ hx
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hyx : x ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy1 : (1:ℝ) ≤ y := le_trans hx1 hyx
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hybig : (2:ℝ) ^ (1000:ℝ) ≤ y := le_trans hxbig hyx
  constructor
  · refine le_trans ?_ hyx
    have hcast : ((2 ^ (3 * nZero x) : ℕ) : ℝ) = (2:ℝ) ^ (3 * nZero x) := by push_cast; ring
    rw [hcast]
    have hMr0 : (0:ℝ) < (2:ℝ) ^ (3 * nZero x) := by positivity
    rw [← Real.log_le_log_iff hMr0 hx0, Real.log_pow]
    have hlogx0 : (0:ℝ) ≤ Real.log x := Real.log_nonneg hx1
    have hfloor : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le (by positivity)
    have hk : ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) := by push_cast; ring
    rw [hk]
    have hstep : 3 * (nZero x : ℝ) * Real.log 2 ≤ 3 * (Real.log x / (10 * Real.log 2)) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog2.le; linarith [hfloor]
    calc 3 * (nZero x : ℝ) * Real.log 2
        ≤ 3 * (Real.log x / (10 * Real.log 2)) * Real.log 2 := hstep
      _ = 3 / 10 * Real.log x := by field_simp
      _ ≤ Real.log x := by linarith [hlogx0]
  · have hsplit : y ^ alpha = y * y ^ (alpha - 1) := by
      have h := Real.rpow_add hy0 1 (alpha - 1)
      rw [Real.rpow_one, show (1:ℝ) + (alpha - 1) = alpha by ring] at h
      exact h
    have hge2 : (2:ℝ) ≤ y ^ (alpha - 1) := by
      have := Real.rpow_le_rpow (by positivity) hybig (by unfold alpha; norm_num : (0:ℝ) ≤ alpha - 1)
      refine le_trans ?_ this
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (1000:ℝ) * (alpha - 1) = 1 by unfold alpha; norm_num, Real.rpow_one]
    calc 2 * y = y * 2 := by ring
      _ ≤ y * y ^ (alpha - 1) := by apply mul_le_mul_of_nonneg_left hge2 hy0.le
      _ = y ^ alpha := hsplit.symm

theorem classMass_ap_form_atX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        ∃ a count : ℕ, 1 ≤ count ∧
          classMass y (y ^ alpha) (3 * nZero x) r
            = ∑ i ∈ Finset.range count,
                ((a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (i : ℝ))⁻¹ ∧
          (y : ℝ) ≤ (a : ℝ) ∧ (a : ℝ) < y + ((2 ^ (3 * nZero x) : ℕ) : ℝ) ∧
          y ^ alpha < (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ∧
          (a : ℝ) + ((2 ^ (3 * nZero x) : ℕ) : ℝ) * (count : ℝ) ≤ y ^ alpha
            + ((2 ^ (3 * nZero x) : ℕ) : ℝ) := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by
    simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  set n' : ℕ := 3 * nZero x with hn'def
  intro r hr
  have hn'pos : 0 < n' := by omega
  have hMpos : 0 < 2 ^ n' := by positivity
  have hM2 : 2 ≤ 2 ^ n' := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n' := Nat.pow_le_pow_right (by norm_num) hn'pos
  have : NeZero (2 ^ n') := ⟨by positivity⟩
  have hMdvd2 : 2 ∣ 2 ^ n' := dvd_pow_self 2 hn'pos.ne'
  -- reals
  have hy2 : (2:ℝ) ≤ y := le_trans (by exact_mod_cast hM2) hMy
  have hy0 : (0:ℝ) < y := by linarith
  have hyα0 : (0:ℝ) ≤ y ^ alpha := by linarith [h2y]
  -- interval endpoints
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊y ^ alpha⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ y ^ alpha := Nat.floor_le hyα0
  have hyhi_lt : y ^ alpha < (yhi : ℝ) + 1 := Nat.lt_floor_add_one _
  have hM_ylo : 2 ^ n' ≤ ylo := by exact_mod_cast le_trans hMy hylo_ge
  -- residue
  set ρ : ℕ := r.val with hρdef
  have hρlt : ρ < 2 ^ n' := ZMod.val_lt r
  have hρodd : ρ % 2 = 1 := by rw [hρdef]; exact hr
  -- ZMod ↔ mod bridge
  have hZbridge : ∀ N : ℕ, ((N : ZMod (2 ^ n')) = r) ↔ N % (2 ^ n') = ρ := by
    intro N
    rw [show r = ((ρ : ℕ) : ZMod (2 ^ n')) from (ZMod.natCast_zmod_val r).symm,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hρlt]
  -- least class element ≥ ylo (the AP start `a`)
  have hex : ∃ N, ylo ≤ N ∧ N % (2 ^ n') = ρ := by
    refine ⟨ρ + 2 ^ n' * ylo, ?_, ?_⟩
    · exact le_trans (Nat.le_mul_of_pos_left ylo hMpos) (Nat.le_add_left _ _)
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρlt]
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, hamod⟩ : ylo ≤ a ∧ a % (2 ^ n') = ρ := Nat.find_spec hex
  have ha_lt : a < ylo + 2 ^ n' := by
    by_contra hcon
    push Not at hcon
    have hle : 2 ^ n' ≤ a := by omega
    have hre : a - 2 ^ n' + 2 ^ n' = a := Nat.sub_add_cancel hle
    have h2 : (a - 2 ^ n') % (2 ^ n') = ρ := by
      rw [← Nat.add_mod_right (a - 2 ^ n') (2 ^ n'), hre]; exact hamod
    exact Nat.find_min hex (show a - 2 ^ n' < a by omega) ⟨by omega, h2⟩
  -- `a < y + M` (real)
  have haR : (a : ℝ) < y + (2 ^ n' : ℕ) := by
    have h1 : (a : ℝ) + 1 ≤ (ylo : ℝ) + (2 ^ n' : ℕ) := by exact_mod_cast ha_lt
    push_cast at h1 ⊢
    linarith
  have haleyα : (a : ℝ) < y ^ alpha := by
    have hle : ((2 ^ n' : ℕ) : ℝ) ≤ y := hMy
    push_cast at haR hle
    nlinarith [h2y]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  -- the AP length `count`
  set count : ℕ := (yhi - a) / (2 ^ n') + 1 with hcountdef
  have hcount1 : 1 ≤ count := Nat.le_add_left 1 _
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 ^ n' * i = a + 2 ^ n' * j → i = j := by
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hMpos (Nat.add_left_cancel h)
  -- the class finset IS the arithmetic progression `{a + M·i : i < count}`
  have hFeq : (logWindow y (y ^ alpha)).filter (fun N : ℕ => (N : ZMod (2 ^ n')) = r)
      = (Finset.range count).image (fun i => a + 2 ^ n' * i) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, logWindow,
      Nat.lt_add_one_iff, hZbridge]
    constructor
    · rintro ⟨⟨_, hNodd, hNy, hNyα⟩, hNmod⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNmod⟩
      have hdvd : 2 ^ n' ∣ N - a := (Nat.modEq_iff_dvd' haN).mp (by
        show a % (2 ^ n') = N % (2 ^ n'); rw [hamod, hNmod])
      refine ⟨(N - a) / (2 ^ n'), ?_, ?_⟩
      · have : (N - a) / (2 ^ n') ≤ (yhi - a) / (2 ^ n') :=
          Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · rw [Nat.mul_div_cancel' hdvd]; omega
    · rintro ⟨i, hi, rfl⟩
      have hmod : (a + 2 ^ n' * i) % (2 ^ n') = ρ := by
        rw [Nat.add_mul_mod_self_left]; exact hamod
      have hle_yhi : a + 2 ^ n' * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / (2 ^ n') := by omega
        have hmul : 2 ^ n' * i ≤ yhi - a := by
          calc 2 ^ n' * i ≤ 2 ^ n' * ((yhi - a) / (2 ^ n')) := Nat.mul_le_mul_left _ hile
            _ = (yhi - a) / (2 ^ n') * (2 ^ n') := by ring
            _ ≤ yhi - a := Nat.div_mul_le_self _ _
        omega
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · have h1 : a + 2 ^ n' * i ≤ ⌊y ^ alpha⌋₊ := hle_yhi
        have h2 : ⌊y ^ alpha⌋₊ ≤ ⌈y ^ alpha⌉₊ := Nat.floor_le_ceil _
        omega
      · have hmodeq : (a + 2 ^ n' * i) ≡ ρ [MOD 2 ^ n'] := by
          show (a + 2 ^ n' * i) % (2 ^ n') = ρ % (2 ^ n')
          rw [hmod, Nat.mod_eq_of_lt hρlt]
        have hmod2 := hmodeq.of_dvd hMdvd2
        show (a + 2 ^ n' * i) % 2 = 1
        have h2 : (a + 2 ^ n' * i) % 2 = ρ % 2 := hmod2
        rw [h2, hρodd]
      · have hya : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
        push_cast
        have h2 : (0:ℝ) ≤ (2:ℝ) ^ n' * (i : ℝ) := by positivity
        linarith [hya, h2]
      · have hle2 : (a + 2 ^ n' * i : ℕ) ≤ yhi := hle_yhi
        have hcast : ((a + 2 ^ n' * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcast]
      · rw [hmod]
  -- the two `count`-endpoint bounds (nat, then cast)
  have hcount_upper : yhi < a + 2 ^ n' * count := by
    have hkey : yhi - a < 2 ^ n' * count := by
      have hdm := Nat.div_add_mod (yhi - a) (2 ^ n')
      have hmlt := Nat.mod_lt (yhi - a) hMpos
      have hexp : 2 ^ n' * count = 2 ^ n' * ((yhi - a) / (2 ^ n')) + 2 ^ n' := by
        rw [hcountdef]; ring
      omega
    omega
  have hcount_lower : a + 2 ^ n' * count ≤ yhi + 2 ^ n' := by
    have hmul : 2 ^ n' * ((yhi - a) / (2 ^ n')) ≤ yhi - a := by
      calc 2 ^ n' * ((yhi - a) / (2 ^ n')) = (yhi - a) / (2 ^ n') * (2 ^ n') := by ring
        _ ≤ yhi - a := Nat.div_mul_le_self _ _
    have hexp : 2 ^ n' * count = 2 ^ n' * ((yhi - a) / (2 ^ n')) + 2 ^ n' := by rw [hcountdef]; ring
    omega
  -- assemble the witness
  refine ⟨a, count, hcount1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [classMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro i _; push_cast; ring_nf
  · exact le_trans hylo_ge (by exact_mod_cast haylo)
  · have hMcast : ((2 ^ n' : ℕ) : ℝ) = (2:ℝ) ^ n' := by push_cast; ring
    rw [hMcast]; rw [hMcast] at haR; exact haR
  · have hnat : yhi + 1 ≤ a + 2 ^ n' * count := hcount_upper
    have hcast : ((a + 2 ^ n' * count : ℕ) : ℝ) = (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      push_cast; ring
    have hge : (yhi : ℝ) + 1 ≤ (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      rw [← hcast]; exact_mod_cast hnat
    linarith [hyhi_lt]
  · have hcast : ((a + 2 ^ n' * count : ℕ) : ℝ) = (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) := by
      push_cast; ring
    have hle3 : (a : ℝ) + ((2 ^ n' : ℕ) : ℝ) * (count : ℝ) ≤ (yhi : ℝ) + ((2 ^ n' : ℕ) : ℝ) := by
      rw [← hcast]; push_cast; exact_mod_cast hcount_lower
    linarith [hyhi_le]

/-- The `intTest_class_dev` cutoff (X-chase). -/
noncomputable def X_intTestDev : ℝ := max X_windowBase 1

theorem intTest_class_dev_atCX :
    ∀ x : ℝ, X_intTestDev ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∃ t : ℝ, ∀ r : ZMod (2 ^ (3 * nZero x)), r.val % 2 = 1 →
        |classMass y (y ^ alpha) (3 * nZero x) r - t| ≤ 2 / y := by
  have hbridge := classMass_ap_form_atX
  set x₀b : ℝ := X_windowBase with hx₀bdef
  rw [show X_intTestDev = max x₀b 1 from rfl]
  intro x hx y hy
  have hxb : x₀b ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  -- `y ≥ 1`, `y^α ≥ y`, positivity
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hyα_ge : y ≤ y ^ alpha := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ alpha := Real.rpow_le_rpow_of_exponent_le hy1 (by unfold alpha; norm_num)
  have hyαpos : (0 : ℝ) < y ^ alpha := lt_of_lt_of_le hypos hyα_ge
  -- modulus `M = 2^{3n₀}` as a real, `M ≥ 1`
  set M : ℝ := ((2 ^ (3 * nZero x) : ℕ) : ℝ) with hMdef
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast Nat.one_le_two_pow
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  refine ⟨M⁻¹ * Real.log (y ^ alpha / y), fun r hr => ?_⟩
  obtain ⟨a, count, hcount, hsum, hay, hayM, hlo, hhi⟩ := hbridge x hxb y hy r hr
  rw [← hMdef] at hsum hayM hlo hhi
  rw [hsum]
  set P : ℝ := (a : ℝ) + M * (count : ℝ) with hPdef
  have hApos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hypos hay
  have hPpos : (0 : ℝ) < P := lt_trans hyαpos hlo
  -- harmonic-sum ↔ integral bound (discretization ≤ 1/a ≤ 1/y)
  have hharm := harmonic_ap_integral_bound hApos hMpos count
  rw [← hPdef] at hharm
  have hinv_a : (a : ℝ)⁻¹ ≤ 1 / y := by
    rw [one_div]; exact inv_anti₀ hypos hay
  -- reconciliation: |M⁻¹ log(P/a) − M⁻¹ log(y^α/y)| ≤ 1/y
  have hrecon : |M⁻¹ * Real.log (P / (a : ℝ)) - M⁻¹ * Real.log (y ^ alpha / y)| ≤ 1 / y := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M⁻¹)]
    rw [Real.log_div hPpos.ne' hApos.ne', Real.log_div hyαpos.ne' hypos.ne']
    -- D = (log P − log a) − (log y^α − log y) = (log P − log y^α) + (log y − log a)
    have hlogP : Real.log P - Real.log (y ^ alpha) ≤ M / y ^ alpha := by
      have h1 : Real.log (P / y ^ alpha) ≤ P / y ^ alpha - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hPpos.ne' hyαpos.ne'] at h1
      have h2 : P / y ^ alpha - 1 = (P - y ^ alpha) / y ^ alpha := by field_simp
      rw [h2] at h1
      refine h1.trans ?_
      rw [div_le_div_iff_of_pos_right hyαpos]; linarith [hhi]
    have hlogP0 : 0 ≤ Real.log P - Real.log (y ^ alpha) := by
      have := Real.log_le_log hyαpos (le_of_lt hlo); linarith
    have hlogA : Real.log (a : ℝ) - Real.log y ≤ M / y := by
      have h1 : Real.log ((a : ℝ) / y) ≤ (a : ℝ) / y - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hApos.ne' hypos.ne'] at h1
      have h2 : (a : ℝ) / y - 1 = ((a : ℝ) - y) / y := by field_simp
      rw [h2] at h1
      refine h1.trans ?_
      rw [div_le_div_iff_of_pos_right hypos]; linarith [hayM]
    have hlogA0 : 0 ≤ Real.log (a : ℝ) - Real.log y := by
      have := Real.log_le_log hypos hay; linarith
    have hMyα : M / y ^ alpha ≤ M / y := div_le_div_of_nonneg_left hMpos.le hypos hyα_ge
    have hDbound : |Real.log P - Real.log (a : ℝ) - (Real.log (y ^ alpha) - Real.log y)| ≤ M / y := by
      rw [abs_le]; constructor <;> nlinarith [hlogP, hlogP0, hlogA, hlogA0, hMyα]
    calc M⁻¹ * |Real.log P - Real.log (a : ℝ) - (Real.log (y ^ alpha) - Real.log y)|
        ≤ M⁻¹ * (M / y) := by
          apply mul_le_mul_of_nonneg_left hDbound (by positivity)
      _ = 1 / y := by field_simp
  -- assemble via triangle inequality
  calc |(∑ i ∈ Finset.range count, ((a : ℝ) + M * (i : ℝ))⁻¹) - M⁻¹ * Real.log (y ^ alpha / y)|
      ≤ |(∑ i ∈ Finset.range count, ((a : ℝ) + M * (i : ℝ))⁻¹) - M⁻¹ * Real.log (P / (a : ℝ))|
          + |M⁻¹ * Real.log (P / (a : ℝ)) - M⁻¹ * Real.log (y ^ alpha / y)| := abs_sub_le _ _ _
    _ ≤ (a : ℝ)⁻¹ + 1 / y := add_le_add hharm hrecon
    _ ≤ 1 / y + 1 / y := by linarith [hinv_a]
    _ = 2 / y := by ring

theorem intTest_D_lower_atCX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (1/8 : ℝ) ≤ windowMass y (y ^ alpha) := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  -- y is huge: y ≥ 8
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  -- make `y ^ alpha` a genuinely opaque variable (`linarith` chokes on the decimal `alpha`, and it
  -- unfolds a `set` let-binding, so introduce the variable via an existential instead)
  obtain ⟨Yα, hYα⟩ : ∃ Y : ℝ, y ^ alpha = Y := ⟨y ^ alpha, rfl⟩
  rw [hYα] at h2y ⊢
  have hyα0 : (0:ℝ) ≤ Yα := by linarith only [h2y, hy8]
  have hyαpos : (0:ℝ) < Yα := by linarith only [h2y, hy8]
  -- interval endpoints
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊Yα⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ Yα := Nat.floor_le hyα0
  have hyhi_gt : Yα - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one Yα]
  -- least odd ≥ ylo (the AP start `a`, step 2)
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < y + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hay : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  have haleyα : (a : ℝ) < Yα := by linarith only [haR, h2y, hy8]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by
    intro i _ j _ h; omega
  -- logWindow IS the odd AP `{a + 2·i : i < count}`
  have hFeq : logWindow y Yα = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNy, hNyα⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ ⌊Yα⌋₊ := hle_yhi
        have h2 : ⌊Yα⌋₊ ≤ ⌈Yα⌉₊ := Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hay, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  -- windowMass as the AP reciprocal sum
  have hWM : windowMass y Yα = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    rw [windowMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
  -- lower-bound each term by `1/Yα` ⟹ `windowMass ≥ count/Yα`
  have hterm : ∀ i ∈ Finset.range count, Yα⁻¹ ≤ ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hile : a + 2 * i ≤ yhi := by
      have hile2 : i ≤ (yhi - a) / 2 := by omega
      have hmul : 2 * i ≤ yhi - a := by
        calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
          _ ≤ yhi - a := by omega
      omega
    have hposi : (0:ℝ) < (a : ℝ) + 2 * (i : ℝ) := by
      have ha0 : (0:ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
      linarith only [ha0, h0]
    have hle : (a : ℝ) + 2 * (i : ℝ) ≤ Yα := by
      have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hile
      push_cast at hcst; linarith [hyhi_le]
    exact inv_anti₀ hposi hle
  have hWMlb : (count : ℝ) * Yα⁻¹ ≤ windowMass y Yα := by
    rw [hWM]
    calc (count : ℝ) * Yα⁻¹
        = ∑ _i ∈ Finset.range count, Yα⁻¹ := by
          rw [Finset.sum_const, Finset.card_range]; ring_nf
      _ ≤ ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := Finset.sum_le_sum hterm
  -- count lower bound: `yhi + 1 ≤ a + 2·count`
  have hcountnat : yhi + 1 ≤ a + 2 * count := by omega
  have hac : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hcountnat
  have hcountR : Yα - y - 3 < 2 * (count : ℝ) := by linarith only [hac, hyhi_gt, haR]
  -- assemble: `windowMass ≥ count/Yα > (Yα-y-3)/(2Yα) ≥ 1/8`
  refine le_trans ?_ hWMlb
  rw [← div_eq_mul_inv, le_div_iff₀ hyαpos]
  linarith only [hcountR, h2y, hy8]

theorem windowMass_estimate_atCX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      |windowMass y (y ^ alpha) - (alpha - 1) / 2 * Real.log y| ≤ 3 := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  have hy1 : (1:ℝ) ≤ y := le_trans (by norm_num) hy8
  -- `log Yα = α · log y` computed BEFORE Yα is made opaque
  have hlogYα : Real.log (y ^ alpha) = alpha * Real.log y := Real.log_rpow hy0 alpha
  obtain ⟨Yα, hYα⟩ : ∃ Y : ℝ, y ^ alpha = Y := ⟨y ^ alpha, rfl⟩
  rw [hYα] at h2y hlogYα ⊢
  have hyα0 : (0:ℝ) ≤ Yα := by linarith only [h2y, hy8]
  have hyαpos : (0:ℝ) < Yα := by linarith only [h2y, hy8]
  -- interval endpoints (mirrors `intTest_D_lower`)
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊Yα⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ Yα := Nat.floor_le hyα0
  have hyhi_gt : Yα - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one Yα]
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < y + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hay : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  have haleyα : (a : ℝ) < Yα := by linarith only [haR, h2y, hy8]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
  have hFeq : logWindow y Yα = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNy, hNyα⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ ⌊Yα⌋₊ := hle_yhi
        have h2 : ⌊Yα⌋₊ ≤ ⌈Yα⌉₊ := Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hay, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  have hWM : windowMass y Yα = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    rw [windowMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
  -- positivity of `a` and endpoint reals
  have ha0 : (0:ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hane : (a : ℝ) ≠ 0 := ne_of_gt ha0
  have hYαne : Yα ≠ 0 := ne_of_gt hyαpos
  -- integral test at step 2
  have hharm := harmonic_ap_integral_bound ha0 (show (0:ℝ) < 2 by norm_num) count
  rw [← hWM] at hharm
  -- upper/lower nat bounds on `a + 2·count`
  have hac_lo : yhi + 1 ≤ a + 2 * count := by omega
  have hac_hi : a + 2 * count ≤ yhi + 2 := by omega
  have hacR_lo : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hac_lo
  have hacR_hi : (a : ℝ) + 2 * (count : ℝ) ≤ (yhi : ℝ) + 2 := by exact_mod_cast hac_hi
  -- `a + 2count` real positivity and > Yα
  have hAC0 : (0:ℝ) < (a : ℝ) + 2 * (count : ℝ) := by linarith only [ha0, hacR_lo, hyhi_gt]
  have hACgtY : Yα < (a : ℝ) + 2 * (count : ℝ) := by linarith only [hacR_lo, hyhi_gt]
  have hACleY2 : (a : ℝ) + 2 * (count : ℝ) ≤ Yα + 2 := by linarith only [hacR_hi, hyhi_le]
  -- the harmonic log argument, split
  set A2 := (a : ℝ) + 2 * (count : ℝ) with hA2
  -- P := log A2 − log Yα ∈ [0, 2/Yα]
  have hP_lo : Real.log Yα ≤ Real.log A2 := Real.log_le_log hyαpos (le_of_lt hACgtY)
  have hP_hi : Real.log A2 - Real.log Yα ≤ 2 / Yα := by
    rw [← Real.log_div (ne_of_gt hAC0) hYαne]
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    rw [div_sub_one hYαne, div_le_div_iff_of_pos_right hyαpos]
    linarith only [hACleY2]
  -- Q := log a − log y ∈ [0, 3/y]
  have hQ_lo : Real.log y ≤ Real.log a := Real.log_le_log hy0 hay
  have hQ_hi : Real.log (a : ℝ) - Real.log y ≤ 3 / y := by
    rw [← Real.log_div hane (ne_of_gt hy0)]
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    rw [div_sub_one (ne_of_gt hy0), div_le_div_iff_of_pos_right hy0]
    linarith only [haR]
  -- assemble via `harmonic` (|windowMass − (1/2)log(A2/a)| ≤ 1/a) + log_div + endpoint bounds
  rw [Real.log_div (ne_of_gt hAC0) hane] at hharm
  have h1a : (2:ℝ)⁻¹ ≤ 1 := by norm_num
  have hia : (a : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ ha0]; linarith only [hay, hy8]
  have h2Y : 2 / Yα ≤ 1 := by rw [div_le_one hyαpos]; linarith only [h2y, hy8]
  have h3y : 3 / y ≤ 1 := by rw [div_le_one hy0]; linarith only [hy8]
  -- target: rewrite `(α−1)/2·log y` via `hlogYα : log Yα = α·log y`
  have hT : (alpha - 1) / 2 * Real.log y = (2:ℝ)⁻¹ * (Real.log Yα - Real.log y) := by
    rw [hlogYα]; ring
  rw [abs_le] at hharm
  rw [hT, abs_le]
  obtain ⟨hh1, hh2⟩ := hharm
  constructor <;> nlinarith [hh1, hh2, hP_lo, hP_hi, hQ_lo, hQ_hi, hia, h2Y, h3y, hyαpos, hy0]

/-- **Window nonemptiness** — for large `x` there is an odd integer in `[y, y^α]` (the interval has
length `y^α − y → ∞`).  Owed: an explicit odd point, e.g. `2⌊y/2⌋+1`.  Cutoff-pinned ∀-form
(X-chase). -/
theorem logWindow_nonempty_atX :
    ∀ x : ℝ, X_windowBase ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (logWindow y (y ^ alpha)).Nonempty := by
  have hzpos := nZero_pos_atX
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show X_windowBase = max x₀z ((2:ℝ) ^ (2000:ℝ)) from rfl]
  intro x hx y hy
  have hxz : x₀z ≤ x := le_trans (le_max_left _ _) hx
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hnz : 0 < nZero x := hzpos x hxz
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  have hM2 : (2:ℝ) ≤ ((2 ^ (3 * nZero x) : ℕ) : ℝ) := by
    have hnat : (2:ℕ) ≤ 2 ^ (3 * nZero x) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (3 * nZero x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hy2 : (2:ℝ) ≤ y := le_trans hM2 hMy
  have hy0 : (0:ℝ) < y := by linarith
  have hgap : y + 2 ≤ y ^ alpha := by nlinarith [h2y, hy2]
  -- witness: least odd ≥ ⌈y⌉₊
  set k : ℕ := ⌈y⌉₊ with hkdef
  have hk_ge : y ≤ (k : ℝ) := Nat.le_ceil y
  have hk_lt : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  set N : ℕ := k + (k + 1) % 2 with hNdef
  have hN_odd : N % 2 = 1 := by omega
  have hN_ge : k ≤ N := by omega
  have hN_le : N ≤ k + 1 := by omega
  have hNy : y ≤ (N : ℝ) := le_trans hk_ge (by exact_mod_cast hN_ge)
  have hNyα : (N : ℝ) ≤ y ^ alpha := by
    have : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hN_le
    linarith [hk_lt, hgap]
  refine ⟨N, ?_⟩
  simp only [logWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]
  refine ⟨?_, hN_odd, hNy, hNyα⟩
  have h1 : N ≤ ⌊y ^ alpha⌋₊ := Nat.le_floor hNyα
  have h2 : ⌊y ^ alpha⌋₊ ≤ ⌈y ^ alpha⌉₊ := Nat.floor_le_ceil _
  omega

noncomputable def K_intTest : ℝ := 2 / (1 / 8)

theorem K_intTest_pos : 0 < K_intTest := by unfold K_intTest; norm_num

/-- The `intTest_error` cutoff (X-chase): the witness max-tree over the four inputs. -/
noncomputable def X_intTestErr : ℝ :=
  max (max X_intTestDev X_windowBase) (max X_windowBase (max X_nZeroPos 1))

theorem intTest_error_atCX :
    ∀ x : ℝ, X_intTestErr ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * ((2 : ℝ) ^ (3 * (nZero x : ℝ)) / y) := by
  have hdev := intTest_class_dev_atCX
  have hDl := intTest_D_lower_atCX
  have hnon := logWindow_nonempty_atX
  have hzpos := nZero_pos_atX
  set x₀d : ℝ := X_intTestDev with hx₀ddef
  set x₀D : ℝ := X_windowBase with hx₀Ddef
  set x₀n : ℝ := X_windowBase with hx₀ndef
  set x₀z : ℝ := X_nZeroPos with hx₀zdef
  rw [show K_intTest = 2 / (1/8 : ℝ) from rfl,
    show X_intTestErr = max (max x₀d x₀D) (max x₀n (max x₀z 1)) from rfl]
  intro x hx y hy
  have hxd : x₀d ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxD : x₀D ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxn : x₀n ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxz : x₀z ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hx)
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hx)
  -- `y ≥ 1`, `y^α ≥ 1`, `y > 0`
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  -- the pieces
  have hn'pos : 0 < 3 * nZero x := by have := hzpos x hxz; omega
  have hDpos : 0 < windowMass y (y ^ alpha) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) (hDl x hxD y hy)
  obtain ⟨t, ht⟩ := hdev x hxd y hy
  have hbound := intTest_dTV_le hyα1 (hnon x hxn y hy) hn'pos hDpos ht
  refine le_trans hbound ?_
  -- `2·(c/y)·2^{n'-1}/D ≤ (c/D₀)·(2^{3n₀}/y)`
  set n' := 3 * nZero x with hn'def
  set B : ℝ := ((2 ^ (n' - 1) : ℕ) : ℝ) with hBdef
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hpow : (2 : ℝ) ^ (3 * (nZero x : ℝ)) = 2 * B := by
    rw [hBdef, show (3 : ℝ) * (nZero x : ℝ) = ((n' : ℕ) : ℝ) by rw [hn'def]; push_cast; ring,
      Real.rpow_natCast]
    rw [show n' = (n' - 1) + 1 by omega, pow_succ]
    push_cast; ring
  rw [hpow]
  have hDge : (1/8 : ℝ) ≤ windowMass y (y ^ alpha) := hDl x hxD y hy
  rw [show 2 * (2 / y) * B / windowMass y (y ^ alpha)
        = 2 * 2 * B / (y * windowMass y (y ^ alpha)) by field_simp,
      show 2 / (1/8 : ℝ) * (2 * B / y) = 2 * 2 * B / (y * (1/8)) by field_simp]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left hDge hypos.le

noncomputable def X_intTestLogUnif : ℝ := max X_intTestErr 1

theorem integral_test_logUnif_atCX :
    ∀ x : ℝ, X_intTestLogUnif ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
                (unifOddMod (3 * nZero x))
          ≤ K_intTest * (2 : ℝ) ^ (-(3 * (nZero x : ℝ))) := by
  -- Assembled from the analytic error estimate `intTest_error` (dTV ≤ K·2^{3n₀}/y) and the numeric
  -- closure `intTest_numeric` (2^{3n₀}/y ≤ 2^{-3n₀}).  Only `intTest_error` carries owed content.
  have herr := intTest_error_atCX
  have hnum := intTest_numeric_atX
  set x₀e : ℝ := X_intTestErr with hx₀edef
  set x₀n : ℝ := (1 : ℝ) with hx₀ndef
  rw [show X_intTestLogUnif = max x₀e x₀n from rfl]
  intro x hx y hy
  have hxe : x₀e ≤ x := le_trans (le_max_left _ _) hx
  have hxn : x₀n ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (herr x hxe y hy)
    (mul_le_mul_of_nonneg_left (hnum x hxn y hy) K_intTest_pos.le)

theorem geomHalf_underflow_le_Gweight (c C : ℝ)
    (htail : ∀ (n : Nat) (lam : ℝ), 0 ≤ lam →
      (∑' L : Nat, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0) ≤
        C * Gweight (1 + n) (c * lam))
    (n : Nat) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∑' a : Fin n → Nat, if (pre a n : ℝ) ≤ 2 * n - lam then ((geomHalf.iid n) a).toReal else 0) ≤
      C * Gweight (1 + n) (c * lam) := by
  have hbridge :
      (∑' a : Fin n → Nat, if (pre a n : ℝ) ≤ 2 * n - lam then ((geomHalf.iid n) a).toReal else 0)
        = (∑' L : Nat, if (L : ℝ) ≤ 2 * n - lam then ((iidSum geomHalf n) L).toReal else 0) := by
    let E : Set Nat := {L | (L : ℝ) ≤ 2 * n - lam}
    have hmap := PMF.expect_map_of_nonneg (geomHalf.iid n) (fun a => ∑ i, a i)
      (Set.indicator E 1) (fun L => Set.indicator_nonneg (fun _ _ => zero_le_one) L)
    rw [show (geomHalf.iid n).map (fun a => ∑ i, a i) = iidSum geomHalf n from rfl] at hmap
    unfold PMF.expect at hmap
    simpa only [Function.comp_apply, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
      mul_ite, mul_one, mul_zero, pre_eq_fin_sum] using hmap.symm
  rw [hbridge]
  have hdom : ∀ L : Nat,
      (if (L : ℝ) ≤ 2 * n - lam then ((iidSum geomHalf n) L).toReal else 0) ≤
        if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 := by
    intro L
    by_cases hL : (L : ℝ) ≤ 2 * n - lam
    · have hdev : lam ≤ |(L : ℝ) - 2 * n| := le_abs.mpr (Or.inr (by linarith))
      rw [ite_eq_left hL, ite_eq_left hdev]
    · rw [ite_eq_right hL]; positivity
  have hsum : Summable fun L : Nat =>
      if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0 :=
    Summable.of_nonneg_of_le (fun L => by split <;> positivity)
      (fun L => by split <;> simp [ENNReal.toReal_nonneg])
      (ENNReal.summable_toReal (iidSum geomHalf n).tsum_coe_ne_top)
  exact le_trans ((Summable.of_nonneg_of_le (fun L => by split <;> positivity) hdom hsum).tsum_le_tsum
    hdom hsum) (htail n lam hlam)

/-- The `two_rpow_neg_nZero_le` cutoff (X-chase) — independent of the exponent slack `c`. -/
noncomputable def X_rpowNZero : ℝ := (2 : ℝ) ^ (20 : ℕ)

theorem two_rpow_neg_nZero_le_atX {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, X_rpowNZero ≤ x →
      (2 : ℝ) ^ (-c * (nZero x : ℝ)) ≤ x ^ (-(c / 20)) := by
  rw [show X_rpowNZero = (2 : ℝ) ^ (20 : ℕ) from rfl]
  intro x hx
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx
  have hxlog : (20 : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at h
  have hfloor : Real.log x / (10 * Real.log 2) < (nZero x : ℝ) + 1 := by
    unfold nZero; exact Nat.lt_floor_add_one _
  have hν : Real.log x - 10 * Real.log 2 < (nZero x : ℝ) * (10 * Real.log 2) := by
    rw [div_lt_iff₀ (by positivity)] at hfloor; nlinarith [hfloor]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith [hν, hxlog, hc, hlog2, mul_pos hc hlog2]

noncomputable def c_valSumGeom : ℝ :=
  min (c_valuationDist 1) (finalDecay (c_geomTail * 0.1) / Real.log 2)

theorem c_valSumGeom_pos : 0 < c_valSumGeom :=
  lt_min (c_valuationDist_pos one_pos)
    (div_pos (finalDecay_pos (mul_pos c_geomTail_pos (by norm_num)))
      (Real.log_pos one_lt_two))

noncomputable def C_valSumGeom : ℝ := C_valuationDistC K_intTest + 2 * C_geomTail

theorem C_valSumGeom_pos : 0 < C_valSumGeom := by
  unfold C_valSumGeom
  nlinarith [C_valuationDistC_pos K_intTest_pos, C_geomTail_pos]

/-- The `valSum_lower_geom` cutoff (X-chase). -/
noncomputable def X_valSumGeom : ℝ := max X_intTestLogUnif 1

theorem valSum_lower_geom_atCX :
    ∀ x : ℝ, X_valSumGeom ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * (2 : ℝ) ^ (-c_valSumGeom * (nZero x : ℝ)) := by
  have herr := integral_test_logUnif_atCX
  set x₀e : ℝ := X_intTestLogUnif with hx₀edef
  have hdist := valuation_dist_atC 1 K_intTest (by norm_num) K_intTest_pos
  have htail := geomHalf_tail_bound_atC
  set Cd : ℝ := C_valuationDistC K_intTest with hCddef
  have hCd : 0 < Cd := C_valuationDistC_pos K_intTest_pos
  set K : ℝ := K_intTest with hKdef
  have hK : 0 < K := K_intTest_pos
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  set cd : ℝ := c_valuationDist 1 with hcddef
  have hcd : 0 < cd := c_valuationDist_pos one_pos
  set d : ℝ := c_geomTail * 0.1 with hddef
  have hd : 0 < d := mul_pos c_geomTail_pos (by norm_num)
  set cg : ℝ := finalDecay d / Real.log 2 with hcgdef
  have hcg : 0 < cg := div_pos (finalDecay_pos hd) (Real.log_pos one_lt_two)
  set c : ℝ := min cd cg with hcdef
  have hc : 0 < c := lt_min hcd hcg
  have hceq : c_valSumGeom = c := rfl
  rw [hceq, show C_valSumGeom = Cd + 2 * Ct from rfl,
    show X_valSumGeom = max x₀e 1 from rfl]
  intro x hx y hy
  have hxe : x₀e ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  have hodd : ∀ N ∈ (logUnifOdd y (y ^ alpha)).support, N % 2 = 1 :=
    fun N hN => (logUnifOdd_support_le hyα1 hN).1
  have hsize : (2 + 1) * (nZero x : ℝ) ≤ ((3 * nZero x : ℕ) : ℝ) :=
    le_of_eq (by push_cast; ring)
  have hmod : PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
      (unifOddMod (3 * nZero x)) ≤ K * (2 : ℝ) ^ (-((3 * nZero x : ℕ) : ℝ)) := by
    rw [show ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) by push_cast; ring]
    exact herr x hxe y hy
  have hdistPQ := hdist (nZero x) (3 * nZero x) (logUnifOdd y (y ^ alpha)) hsize hodd hmod
  set P : PMF (Fin (nZero x) → ℕ) := (logUnifOdd y (y ^ alpha)).map fun N => valVec N (nZero x)
    with hPdef
  set Q : PMF (Fin (nZero x) → ℕ) := geomHalf.iid (nZero x) with hQdef
  set E : Set (Fin (nZero x) → ℕ) := {a | (pre a (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} with hEdef
  have htarget : (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
      = P.expect (Set.indicator E 1) := by
    rw [hPdef, PMF.expect_map_of_nonneg (logUnifOdd y (y ^ alpha)) (fun N => valVec N (nZero x))
      (Set.indicator E 1) (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a)]
    unfold PMF.expect
    apply tsum_congr; intro N
    congr 1
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq, hEdef,
      pre_valVec (le_refl (nZero x)), Pi.one_apply]
  have hQside : Q.expect (Set.indicator E 1)
      ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ))) := by
    have key := geomHalf_underflow_le_Gweight c_geomTail Ct htail (nZero x)
      (0.1 * (nZero x : ℝ)) (by positivity)
    rw [show (2 : ℝ) * (nZero x : ℝ) - 0.1 * (nZero x : ℝ) = 1.9 * (nZero x : ℝ) from by ring] at key
    refine le_trans (le_of_eq ?_) key
    rw [hQdef, hEdef]
    unfold PMF.expect
    apply tsum_congr; intro a
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
  have hevent := PMF.abs_expect_indicator_sub_le_dTV P Q E
  have hXevent : P.expect (Set.indicator E 1) ≤ Q.expect (Set.indicator E 1) + P.dTV Q := by
    have := le_abs_self (P.expect (Set.indicator E 1) - Q.expect (Set.indicator E 1))
    linarith [hevent, this]
  have hGdecay : Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
      ≤ 2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ)) := by
    rw [show c_geomTail * (0.1 * (nZero x : ℝ)) = d * (nZero x : ℝ) from by rw [hddef]; ring]
    refine le_trans (Gweight_linear_le d hd (nZero x)) ?_
    rw [hcgdef]
    have hexp := exp_linearDecay_le_two_rpow d (nZero x)
    linarith [hexp]
  have hcgmono : (2 : ℝ) ^ (-cg * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_right cd cg) (nZero x)
  have hcdmono : (2 : ℝ) ^ (-cd * (nZero x : ℝ)) ≤ (2 : ℝ) ^ (-c * (nZero x : ℝ)) :=
    two_rpow_decay_mono (min_le_left cd cg) (nZero x)
  rw [htarget]
  calc P.expect (Set.indicator E 1)
      ≤ Q.expect (Set.indicator E 1) + P.dTV Q := hXevent
    _ ≤ Ct * Gweight (1 + nZero x) (c_geomTail * (0.1 * (nZero x : ℝ)))
          + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := add_le_add hQside hdistPQ
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-cg * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-cd * (nZero x : ℝ)) := by
        gcongr
    _ ≤ Ct * (2 * (2 : ℝ) ^ (-c * (nZero x : ℝ))) + Cd * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by
        gcongr
    _ = (Cd + 2 * Ct) * (2 : ℝ) ^ (-c * (nZero x : ℝ)) := by ring

/-- The `c`-witness of `valSum_lower_tail` / `first_passage_nonescape` — and, by the step-1
branch trace (PENDING_WORK.md 2026-07-16), of the whole `c`-tower: `c_valSumGeom / 20`,
numerically `1 / (640000000 · log 2)`. -/
noncomputable def c_valSumTail : ℝ := c_valSumGeom / 20

theorem c_valSumTail_pos : 0 < c_valSumTail :=
  div_pos c_valSumGeom_pos (by norm_num)

/-- The `valSum_lower_tail` cutoff (X-chase). -/
noncomputable def X_valSumTail : ℝ := max X_valSumGeom X_rpowNZero

theorem valSum_lower_tail_atCX :
    ∀ x : ℝ, X_valSumTail ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have hgeom := valSum_lower_geom_atCX
  have hconv := two_rpow_neg_nZero_le_atX c_valSumGeom_pos
  set x₀g : ℝ := X_valSumGeom with hx₀gdef
  set x₀c : ℝ := X_rpowNZero with hx₀cdef
  rw [show X_valSumTail = max x₀g x₀c from rfl]
  intro x hx y hy
  have hxg : x₀g ≤ x := le_trans (le_max_left _ _) hx
  have hxc : x₀c ≤ x := le_trans (le_max_right _ _) hx
  exact le_trans (hgeom x hxg y hy)
    (mul_le_mul_of_nonneg_left (hconv x hxc) C_valSumGeom_pos.le)

/-- The `rpow_le_eps_mul_of_lt_one` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_rpowEps (θ ε : ℝ) : ℝ := max 1 ((1 / ε) ^ (1 / (1 - θ)))

/-- Universal-cutoff form of `rpow_le_eps_mul_of_lt_one` (X-chase). -/
theorem rpow_le_eps_mul_of_lt_one_atX {θ ε : ℝ} (hθ1 : θ < 1) (hε : 0 < ε) :
    1 ≤ X_rpowEps θ ε ∧ ∀ x : ℝ, X_rpowEps θ ε ≤ x → x ^ θ ≤ ε * x := by
  rw [show X_rpowEps θ ε = max 1 ((1 / ε) ^ (1 / (1 - θ))) from rfl]
  refine ⟨le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  have hlb : (1 / ε) ^ (1 / (1 - θ)) ≤ x := le_trans (le_max_right _ _) hx
  have hkey : 1 / ε ≤ x ^ (1 - θ) := by
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hlb (le_of_lt h1θ)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt h1θ), Real.rpow_one] at hmono
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hsplit : x ^ θ * x ^ (1 - θ) = x := by
    rw [← Real.rpow_add hxpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have h1 : 1 ≤ ε * x ^ (1 - θ) := by
    have hmul := mul_le_mul_of_nonneg_left hkey hε.le
    rwa [mul_one_div, div_self (ne_of_gt hε)] at hmul
  calc x ^ θ = x ^ θ * 1 := (mul_one _).symm
    _ ≤ x ^ θ * (ε * x ^ (1 - θ)) := mul_le_mul_of_nonneg_left h1 hxθ.le
    _ = ε * (x ^ θ * x ^ (1 - θ)) := by ring
    _ = ε * x := by rw [hsplit]

/-- The `descent_pow_bounds` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_descentPow : ℝ := (2 : ℝ) ^ (30 : ℕ)

/-- Universal-cutoff form of `descent_pow_bounds` (X-chase). -/
theorem descent_pow_bounds_atX :
    1 ≤ X_descentPow ∧ ∀ x : ℝ, X_descentPow ≤ x →
      (3 : ℝ) ^ (nZero x) ≤ x ^ (0.2 : ℝ) ∧
      (3 : ℝ) ^ (nZero x) * x ^ (alpha ^ 3) / (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ x ^ (0.99 : ℝ) := by
  rw [show X_descentPow = (2 : ℝ) ^ (30 : ℕ) from rfl]
  refine ⟨by norm_num, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hxpos : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < (3 : ℝ) ^ (5 : ℕ) by positivity)
      (show (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hlog30 : (30 : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [show (30 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (30 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by positivity) hx
  have harg : 0 ≤ Real.log x / (10 * Real.log 2) := by positivity
  have hν_le' : (nZero x : ℝ) * (10 * Real.log 2) ≤ Real.log x := by
    have h : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le harg
    exact (le_div_iff₀ (by positivity)).mp h
  have hν_ge' : Real.log x < ((nZero x : ℝ) + 1) * (10 * Real.log 2) := by
    have h : Real.log x / (10 * Real.log 2) < (nZero x : ℝ) + 1 := by
      unfold nZero; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (by positivity)).mp h
  have hν0 : (0 : ℝ) ≤ (nZero x : ℝ) := Nat.cast_nonneg _
  have hprod2 : (0 : ℝ) ≤ (nZero x : ℝ) * (8 * Real.log 2 - 5 * Real.log 3) :=
    mul_nonneg hν0 (by linarith)
  refine ⟨?_, ?_⟩
  · -- 3^{n₀} ≤ x^{0.2}
    rw [← Real.rpow_natCast (3 : ℝ) (nZero x),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos hxpos]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le', hprod2, hlog2, hL0]
  · -- 3^{n₀}·x^{α³}/2^{1.9 n₀} ≤ x^{0.99}
    have hα3 : alpha ^ 3 ≤ 1.01 := by unfold alpha; norm_num
    rw [← Real.rpow_natCast (3 : ℝ) (nZero x),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos hxpos (alpha ^ 3),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hxpos (0.99 : ℝ),
        ← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hν_le', hν_ge', hprod2, hlog2, hL0, hlog30, hα3, hν0]

/-- The `descent_passes` cutoff (X-chase): the witness max-tree copied verbatim from its
proof, with the obtained locals replaced by their explicit `X_*` names. -/
noncomputable def X_descentPasses : ℝ :=
  max (max (X_rpowEps (0.99 : ℝ) (1 / 4 : ℝ)) (X_rpowEps (0.2 : ℝ) (1 / 4 : ℝ)))
    (max X_descentPow 2)

theorem descent_passes_atX :
    ∀ x : ℝ, X_descentPasses ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      ∀ N ∈ (logUnifOdd y (y ^ alpha)).support,
        1.9 * (nZero x : ℝ) < (valSum N (nZero x) : ℝ) → passes ⌊x⌋₊ N := by
  obtain ⟨hxa1, hxa⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.99 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxb1, hxb⟩ := rpow_le_eps_mul_of_lt_one_atX (θ := (0.2 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  obtain ⟨hxc1, hpow⟩ := descent_pow_bounds_atX
  set xa : ℝ := X_rpowEps (0.99 : ℝ) (1 / 4 : ℝ) with hxadef
  set xb : ℝ := X_rpowEps (0.2 : ℝ) (1 / 4 : ℝ) with hxbdef
  set xc : ℝ := X_descentPow with hxcdef
  rw [show X_descentPasses = max (max xa xb) (max xc 2) from rfl]
  refine fun x hx y hy N hNsupp hval => ?_
  have hxa' : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb' : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc' : xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hone : ∀ z : ℝ, 0 ≤ z → (1 : ℝ) ≤ x ^ z := fun z hz => by
    calc (1 : ℝ) = 1 ^ z := (Real.one_rpow z).symm
      _ ≤ x ^ z := Real.rpow_le_rpow zero_le_one hx1 hz
  have haα : (0 : ℝ) ≤ alpha := by unfold alpha; norm_num
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h]
    · exact hone alpha haα
    · exact hone (alpha ^ 2) (by positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    calc (1 : ℝ) = 1 ^ alpha := (Real.one_rpow alpha).symm
      _ ≤ y ^ alpha := Real.rpow_le_rpow zero_le_one hyge1 haα
  obtain ⟨hodd, hNle⟩ := logUnifOdd_support_le hyα1 hNsupp
  have hNb : (N : ℝ) ≤ x ^ (alpha ^ 3) := by
    refine le_trans hNle ?_
    rcases hy with h | h
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; nlinarith)
    · rw [h, ← Real.rpow_mul hxpos.le]
      exact le_of_eq (by rw [show alpha ^ 2 * alpha = alpha ^ 3 by ring])
  -- descent bound cast to ℝ
  have h2v : (0 : ℝ) < 2 ^ (valSum N (nZero x)) := by positivity
  have hsdR : (2 : ℝ) ^ (valSum N (nZero x)) * (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) + 2 ^ (valSum N (nZero x)) * 3 ^ (nZero x) := by
    exact_mod_cast syr_descent_bound N (nZero x) hodd
  have hsyr_le : (syr^[nZero x] N : ℝ)
      ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := by
    have hrhs : (3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x))
          * 2 ^ (valSum N (nZero x))
        = 3 ^ (nZero x) * (N : ℝ) + 3 ^ (nZero x) * 2 ^ (valSum N (nZero x)) := by
      field_simp
    refine le_of_mul_le_mul_right ?_ h2v
    rw [hrhs]; nlinarith [hsdR]
  have h2vge : (2 : ℝ) ^ (1.9 * (nZero x : ℝ)) ≤ 2 ^ (valSum N (nZero x)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (valSum N (nZero x))]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hval)
  have hfrac : 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
      ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) := by
    have hnumpos : (0 : ℝ) ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) := by positivity
    calc 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x))
        ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (valSum N (nZero x)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNb (by positivity)) h2v.le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) :=
          div_le_div_of_nonneg_left hnumpos (by positivity) h2vge
  obtain ⟨hp1, hp2⟩ := hpow x hxc'
  have hsyr_final : (syr^[nZero x] N : ℝ) ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := by
    calc (syr^[nZero x] N : ℝ)
        ≤ 3 ^ (nZero x) * (N : ℝ) / 2 ^ (valSum N (nZero x)) + 3 ^ (nZero x) := hsyr_le
      _ ≤ 3 ^ (nZero x) * x ^ (alpha ^ 3) / 2 ^ (1.9 * (nZero x : ℝ)) + 3 ^ (nZero x) :=
          add_le_add hfrac (le_refl _)
      _ ≤ x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) := add_le_add hp2 hp1
  have hxx : x ^ (0.99 : ℝ) + x ^ (0.2 : ℝ) ≤ x - 1 := by
    have ha := hxa x hxa'
    have hb := hxb x hxb'
    nlinarith [ha, hb, hx2]
  refine ⟨nZero x, ?_⟩
  have hsyrR : (syr^[nZero x] N : ℝ) ≤ x - 1 := le_trans hsyr_final hxx
  have hfloor : x - 1 < (⌊x⌋₊ : ℝ) := by have := Nat.lt_floor_add_one x; linarith
  exact_mod_cast (lt_of_le_of_lt hsyrR hfloor).le

/-- The `first_passage_nonescape` cutoff (X-chase): witness copied verbatim from the proof
of `first_passage_nonescape_atC` (`max x₀t x₀d` at the explicit upstream names). -/
noncomputable def X_firstPassNonescape : ℝ := max X_valSumTail X_descentPasses

/-- Universal-cutoff form of `first_passage_nonescape_atC` (X-chase).  This is the c7
branch of the stabilization min-tree at its explicit cutoff. -/
theorem first_passage_nonescape_atCX :
    ∀ x : ℝ, X_firstPassNonescape ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_valSumGeom * x ^ (-c_valSumTail) := by
  have htail := valSum_lower_tail_atCX
  have hdesc := descent_passes_atX
  set C : ℝ := C_valSumGeom with hCdef
  have hC : 0 < C := C_valSumGeom_pos
  set x₀t : ℝ := X_valSumTail with hx₀tdef
  set x₀d : ℝ := X_descentPasses with hx₀ddef
  rw [show X_firstPassNonescape = max x₀t x₀d from rfl]
  intro x hx y hy
  have hxt : x₀t ≤ x := le_trans (le_max_left _ _) hx
  have hxd : x₀d ≤ x := le_trans (le_max_right _ _) hx
  have htail' := htail x hxt y hy
  have hsummable : ∀ (S : Set ℕ),
      Summable (fun N => ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N) := by
    intro S
    refine Summable.of_nonneg_of_le
      (fun N => mul_nonneg ENNReal.toReal_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) N))
      (fun N => ?_)
      (ENNReal.summable_toReal (logUnifOdd y (y ^ alpha)).tsum_coe_ne_top)
    have hind : Set.indicator S (1 : ℕ → ℝ) N ≤ 1 := by
      by_cases h : N ∈ S <;> simp [Set.indicator, h]
    calc ((logUnifOdd y (y ^ alpha)) N).toReal * Set.indicator S 1 N
        ≤ ((logUnifOdd y (y ^ alpha)) N).toReal * 1 :=
          mul_le_mul_of_nonneg_left hind ENNReal.toReal_nonneg
      _ = ((logUnifOdd y (y ^ alpha)) N).toReal := mul_one _
  refine le_trans ?_ htail'
  unfold PMF.expect
  refine Summable.tsum_le_tsum (fun N => ?_)
    (hsummable {N | ¬ passes ⌊x⌋₊ N})
    (hsummable {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)})
  by_cases hsupp : N ∈ (logUnifOdd y (y ^ alpha)).support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hp1 : ¬ passes ⌊x⌋₊ N
    · have hvle : (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ) := by
        by_contra hgt
        push Not at hgt
        exact hp1 (hdesc x hxd y hy N hsupp hgt)
      rw [Set.indicator_of_mem (show N ∈ {N | ¬ passes ⌊x⌋₊ N} from hp1),
          Set.indicator_of_mem
            (show N ∈ {N | (valSum N (nZero x) : ℝ) ≤ 1.9 * (nZero x : ℝ)} from hvle)]
    · rw [Set.indicator_of_notMem
            (show N ∉ {N | ¬ passes ⌊x⌋₊ N} from not_not.mpr (not_not.mp hp1))]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) N
  · have h0 : (logUnifOdd y (y ^ alpha)) N = 0 := by
      rw [PMF.mem_support_iff] at hsupp; exact not_not.mp hsupp
    rw [h0]; simp


end TaoCollatz

end


/-! ## Replay of TaoCollatz.Sec5.ApproxFormula -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

-- `nZero` (5.1) and `mZero` (5.2) live in `Sec5.FirstPassage` (shared with node C7).

/-- Paper (5.11): the good-tuple set `𝒜⁽ⁿ'⁾ ⊂ (ℕ+1)ⁿ'` — tuples `(a₁,…,a_{n'})` with every
`aᵢ ≥ 1` whose every prefix sum stays within `log^{0.6} x` of the mean `2n`:
`|a_{[1,n]} − 2n| < log^{0.6} x` for all `0 ≤ n ≤ n'`.  (`a_{[1,n]} = pre a n`.) -/
def goodTuple (x : ℝ) (n' : ℕ) (a : Fin n' → ℕ) : Prop :=
  (∀ i, 1 ≤ a i) ∧ ∀ n, n ≤ n' → |(pre a n : ℝ) - 2 * n| < Real.log x ^ (0.6 : ℝ)

/-- Prefix sums grow with the length argument (`pre a` is monotone). -/
theorem pre_mono {n : ℕ} (a : Fin n → ℕ) {m m' : ℕ} (h : m ≤ m') : pre a m ≤ pre a m' := by
  unfold pre
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => Nat.zero_le _)
  intro x hx
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h)

theorem fnat_lt_pow_mul (k : ℕ) (a : Fin k → ℕ) : fnat k a < 3 ^ k * 2 ^ pre a k := by
  unfold fnat
  have hpk : (1 : ℕ) ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  calc ∑ m ∈ Finset.range k, 3 ^ (k - 1 - m) * 2 ^ pre a m
      ≤ ∑ m ∈ Finset.range k, 3 ^ (k - 1 - m) * 2 ^ pre a k := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle : pre a m ≤ pre a k := pre_mono a (Nat.le_of_lt (Finset.mem_range.mp hm))
        exact Nat.mul_le_mul (le_refl _) (Nat.pow_le_pow_right (by norm_num) hle)
    _ = (∑ m ∈ Finset.range k, 3 ^ (k - 1 - m)) * 2 ^ pre a k := by rw [Finset.sum_mul]
    _ = (∑ j ∈ Finset.range k, 3 ^ j) * 2 ^ pre a k := by
        rw [Finset.sum_range_reflect (fun j => 3 ^ j) k]
    _ < 3 ^ k * 2 ^ pre a k := by
        refine (Nat.mul_lt_mul_right (by positivity)).mpr ?_
        rw [Nat.geomSum_eq (by norm_num) k]
        omega

theorem syr_iterate_bracket (N n : ℕ) (hN : N % 2 = 1) :
    (3 ^ n * N : ℝ) / 2 ^ valSum N n ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ) ≤ (3 ^ n * N : ℝ) / 2 ^ valSum N n + 3 ^ n := by
  have hkey := syr_iterate_key N n hN
  rw [pre_valVec (le_refl n)] at hkey
  have hle := fnat_valVec_le N n
  have hpos : (0 : ℝ) < 2 ^ valSum N n := by positivity
  have hkeyR : (2 ^ valSum N n : ℝ) * (syr^[n] N : ℝ)
      = (3 ^ n * N : ℝ) + (fnat n (valVec N n) : ℝ) := by exact_mod_cast hkey
  have hleR : (fnat n (valVec N n) : ℝ) ≤ (2 ^ valSum N n : ℝ) * 3 ^ n := by exact_mod_cast hle
  have hS : (syr^[n] N : ℝ)
      = ((3 ^ n * N : ℝ) + (fnat n (valVec N n) : ℝ)) / 2 ^ valSum N n :=
    eq_div_of_mul_eq hpos.ne' (by rw [mul_comm]; exact hkeyR)
  refine ⟨?_, ?_⟩
  · rw [hS]; gcongr
    exact le_add_of_nonneg_right (by positivity)
  · rw [hS, add_div]
    gcongr (3 ^ n * N : ℝ) / 2 ^ valSum N n + ?_
    rw [div_le_iff₀ hpos]; nlinarith [hleR]

theorem valSum_dev_on_good (x : ℝ) (N n' n : ℕ)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    |(valSum N n : ℝ) - 2 * n| < Real.log x ^ (0.6 : ℝ) := by
  have h := hgood.2 n hn
  rwa [pre_valVec hn] at h

theorem two_rpow_valSum_bounds (x : ℝ) (N n' n : ℕ)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (2 : ℝ) ^ (2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)) < (2 : ℝ) ^ ((valSum N n : ℝ)) ∧
      (2 : ℝ) ^ ((valSum N n : ℝ)) < (2 : ℝ) ^ (2 * (n : ℝ) + Real.log x ^ (0.6 : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (valSum_dev_on_good x N n' n hgood hn)
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]; linarith
  · rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]; linarith

theorem syr_iterate_good_bracket (x : ℝ) (N n' n : ℕ) (hN : N % 2 = 1)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) + Real.log x ^ (0.6 : ℝ)) ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ)
        ≤ (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)) + 3 ^ n := by
  obtain ⟨hb_lo, hb_hi⟩ := syr_iterate_bracket N n hN
  obtain ⟨hB_lo, hB_hi⟩ := two_rpow_valSum_bounds x N n' n hgood hn
  rw [← Real.rpow_natCast (2 : ℝ) (valSum N n)] at hb_lo hb_hi
  refine ⟨le_trans ?_ hb_lo, le_trans hb_hi ?_⟩
  · gcongr
  · gcongr

/-- `(2:ℝ)^{2n} = 4^n` (rpow exponent `2·n`, natural base).  Reusable bridge for the orbit estimate. -/
theorem two_rpow_two_mul (n : ℕ) : (2 : ℝ) ^ (2 * (n : ℝ)) = (4 : ℝ) ^ n := by
  rw [show (2 : ℝ) * (n : ℝ) = (n : ℝ) + (n : ℝ) from by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simp only [Real.rpow_natCast]
  rw [← mul_pow]; norm_num

theorem syr_iterate_good_bracket' (x : ℝ) (N n' n : ℕ) (hN : N % 2 = 1)
    (hgood : goodTuple x n' (valVec N n')) (hn : n ≤ n') :
    (3 / 4 : ℝ) ^ n * N * 2 ^ (-(Real.log x ^ (0.6 : ℝ))) ≤ (syr^[n] N : ℝ) ∧
      (syr^[n] N : ℝ) ≤ (3 / 4 : ℝ) ^ n * N * 2 ^ (Real.log x ^ (0.6 : ℝ)) + 3 ^ n := by
  obtain ⟨hlo, hhi⟩ := syr_iterate_good_bracket x N n' n hN hgood hn
  have hrw : ∀ s : ℝ, (3 : ℝ) ^ n * N / 2 ^ (2 * (n : ℝ) + s) = (3 / 4 : ℝ) ^ n * N * 2 ^ (-s) := by
    intro s
    have h2s : (2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) s).ne'
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_rpow_two_mul,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_pow]
    field_simp
  rw [hrw] at hlo
  have hup := hrw (-(Real.log x ^ (0.6 : ℝ)))
  rw [neg_neg] at hup
  rw [show 2 * (n : ℝ) - Real.log x ^ (0.6 : ℝ)
      = 2 * (n : ℝ) + (-(Real.log x ^ (0.6 : ℝ))) from by ring, hup] at hhi
  exact ⟨hlo, hhi⟩

/-- Lower endpoint of the interval `I_y` (5.9): `log(y/x)/log(4/3) + log^{0.8} x`. -/
noncomputable def IyLo (x y : ℝ) : ℝ :=
  Real.log (y / x) / Real.log (4 / 3) + Real.log x ^ (0.8 : ℝ)

/-- Upper endpoint of the interval `I_y` (5.9): `log(y^α/x)/log(4/3) − log^{0.8} x`. -/
noncomputable def IyHi (x y : ℝ) : ℝ :=
  Real.log (y ^ alpha / x) / Real.log (4 / 3) - Real.log x ^ (0.8 : ℝ)

open Classical in
/-- Paper (5.9): the summation range `I_y` as the natural numbers in `[IyLo, IyHi]`.  Bounded by
`range (n₀+1)` since `I_y ⊂ [m₀, n₀]` (the observation after (5.11)). -/
noncomputable def Iy (x y : ℝ) : Finset ℕ :=
  (Finset.range (nZero x + 1)).filter fun n => IyLo x y ≤ (n : ℝ) ∧ (n : ℝ) ≤ IyHi x y

/-- Paper (5.10): the set `E'` of odd naturals `M` with `T_x(M) = m₀`, `Pass_x(M) ∈ E`, and
`exp(−log^{0.7} x)·(4/3)^{m₀}·x ≤ M ≤ exp(log^{0.7} x)·(4/3)^{m₀}·x`. -/
def Eprime (x : ℝ) (E : Set ℕ) (M : ℕ) : Prop :=
  M % 2 = 1 ∧ passTime ⌊x⌋₊ M = mZero x ∧ passLoc ⌊x⌋₊ M ∈ E ∧
    Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x

open Classical in

noncomputable def approxMainTerm (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
      if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
        (∑' N, if 3 ^ (n - mZero x) * N + fnat (n - mZero x) ā
                    = M * 2 ^ pre ā (n - mZero x)
               then (logUnifOdd y (y ^ alpha)) N else 0).toReal
      else 0

-- The positivity hypothesis `valVec_unique` / Lemma 2.1 and the good-tuple set `𝒜⁽ⁿ'⁾` (5.11)
-- require on the reindexing vectors is already proved: `valVec_pos` (`Syracuse/ValuationDist.lean`)
-- gives `1 ≤ valVec N k i` for odd `N` (since `3·(odd)+1` is even).

/-- Expectation of an event indicator dominated pointwise by a sum of two indicators is at most the
sum of their expectations (a binary union/subadditivity bound for `PMF.expect`). -/
theorem expect_le_add_of_indicator_le {α : Type*} (p : PMF α) (U S T : Set α)
    (h : ∀ a, Set.indicator U (1 : α → ℝ) a ≤ Set.indicator S 1 a + Set.indicator T 1 a) :
    p.expect (Set.indicator U 1) ≤
      p.expect (Set.indicator S 1) + p.expect (Set.indicator T 1) := by
  classical
  have hsumP : Summable fun a => (p a).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
  have ind01 : ∀ (V : Set α) a,
      (0 : ℝ) ≤ Set.indicator V (1 : α → ℝ) a ∧ Set.indicator V (1 : α → ℝ) a ≤ 1 := by
    intro V a
    refine ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) a, ?_⟩
    rw [Set.indicator_apply]; split <;> simp
  have hsum : ∀ (V : Set α), Summable fun a => (p a).toReal * Set.indicator V (1 : α → ℝ) a := by
    intro V
    exact Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (ind01 V a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (ind01 V a).2) hsumP
  show (∑' a, (p a).toReal * Set.indicator U 1 a) ≤
      (∑' a, (p a).toReal * Set.indicator S 1 a) + (∑' a, (p a).toReal * Set.indicator T 1 a)
  rw [← (hsum S).tsum_add (hsum T)]
  refine (hsum U).tsum_le_tsum (fun a => ?_) ((hsum S).add (hsum T))
  calc (p a).toReal * Set.indicator U 1 a
      ≤ (p a).toReal * (Set.indicator S 1 a + Set.indicator T 1 a) :=
        mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = (p a).toReal * Set.indicator S 1 a + (p a).toReal * Set.indicator T 1 a := by ring

/-- Finset version of the union bound: an indicator dominated pointwise by a finite sum of
indicators has expectation at most the sum of the term expectations. -/
theorem expect_le_sum_of_indicator_le {α ι : Type*} (p : PMF α) (U : Set α)
    (s : Finset ι) (T : ι → Set α)
    (h : ∀ a, Set.indicator U (1 : α → ℝ) a ≤ ∑ i ∈ s, Set.indicator (T i) 1 a) :
    p.expect (Set.indicator U 1) ≤ ∑ i ∈ s, p.expect (Set.indicator (T i) 1) := by
  classical
  have hsumP : Summable fun a => (p a).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
  have ind01 : ∀ (V : Set α) a,
      (0 : ℝ) ≤ Set.indicator V (1 : α → ℝ) a ∧ Set.indicator V (1 : α → ℝ) a ≤ 1 := by
    intro V a
    refine ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) a, ?_⟩
    rw [Set.indicator_apply]; split <;> simp
  have hsum : ∀ (V : Set α), Summable fun a => (p a).toReal * Set.indicator V (1 : α → ℝ) a := by
    intro V
    exact Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (ind01 V a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (ind01 V a).2) hsumP
  have hsumRHS : Summable fun a => (p a).toReal * ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => (ind01 (T i) a).1))
      (fun a => ?_) (hsumP.mul_right (s.card : ℝ))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a ≤ ∑ _i ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (ind01 (T i) a).2
      _ = (s.card : ℝ) := by simp
  have hswap : (∑ i ∈ s, p.expect (Set.indicator (T i) 1))
      = ∑' a, (p a).toReal * ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a := by
    unfold PMF.expect
    rw [← Summable.tsum_finsetSum (fun i _ => hsum (T i))]
    exact tsum_congr fun a => by rw [Finset.mul_sum]
  rw [hswap]
  show (∑' a, (p a).toReal * Set.indicator U 1 a) ≤ _
  refine (hsum U).tsum_le_tsum (fun a => ?_) hsumRHS
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- For `x ≥ e` and `c > 0`, `x^{-c} ≤ (log x)^{-c}` (since `1 ≤ log x ≤ x`).  This is what lets the
escape term's `x^{-c}` bound (`first_passage_nonescape`) fold into the `(log x)^{-c}` target. -/
theorem escape_to_log {x c : ℝ} (hx : Real.exp 1 ≤ x) (hc : 0 < c) :
    x ^ (-c) ≤ (Real.log x) ^ (-c) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog1
  have hle : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos hxpos) (by linarith)
  rw [Real.rpow_neg hxpos.le, Real.rpow_neg hlogpos.le, inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogpos c)
    (Real.rpow_le_rpow hlogpos.le hle hc.le)

theorem not_goodTuple_iff_prefix_dev {x : ℝ} {N n₀ : ℕ} (hN : N % 2 = 1) :
    ¬ goodTuple x n₀ (valVec N n₀) ↔
      ∃ n ∈ Finset.range (n₀ + 1), Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n| := by
  have hpos : ∀ i, 1 ≤ valVec N n₀ i := fun i => valVec_pos N n₀ hN i
  unfold goodTuple
  rw [not_and]
  constructor
  · intro h
    have hdev := h hpos
    push Not at hdev
    obtain ⟨n, hn, hge⟩ := hdev
    exact ⟨n, Finset.mem_range.mpr (by omega), by rwa [pre_valVec (by omega : n ≤ n₀)] at hge⟩
  · rintro ⟨n, hn, hge⟩ _
    rw [Finset.mem_range] at hn
    push Not
    exact ⟨n, by omega, by rw [pre_valVec (by omega : n ≤ n₀)]; exact hge⟩

/-- The `log_le_eps_mul_real` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_logEpsMul (ε : ℝ) : ℝ := (2 / ε) ^ 2

/-- Real-variable version of `log_le_eps_mul_of_large`: `log w ≤ ε w` for `w` large.
Universal-cutoff form (X-chase). -/
theorem log_le_eps_mul_real_atX {ε : ℝ} (hε : 0 < ε) :
    ∀ w : ℝ, X_logEpsMul ε ≤ w → Real.log w ≤ ε * w := by
  rw [show X_logEpsMul ε = (2 / ε) ^ 2 from rfl]
  intro w hw
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwpos
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hwpos.le
  have hlog_le : Real.log w ≤ 2 * Real.sqrt w := by
    calc Real.log w = Real.log (Real.sqrt w ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt w) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * (Real.sqrt w - 1) := by
          have := Real.log_le_sub_one_of_pos hsqrt_pos; linarith
      _ ≤ 2 * Real.sqrt w := by linarith [hsqrt_pos.le]
  have hsqrt_lb : 2 / ε ≤ Real.sqrt w := by
    calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt w := Real.sqrt_le_sqrt hw
  have hcomb : 2 * Real.sqrt w ≤ ε * w := by
    have h1 : (2 : ℝ) ≤ ε * Real.sqrt w := by
      have := mul_le_mul_of_nonneg_left hsqrt_lb hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    calc 2 * Real.sqrt w ≤ (ε * Real.sqrt w) * Real.sqrt w :=
          mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
      _ = ε * (Real.sqrt w ^ 2) := by ring
      _ = ε * w := by rw [hsq]
  linarith

/-- The `log_rpow_mul_exp_neg_le_one` cutoff (X-chase): witness copied verbatim from its
proof, at the explicit `X_logEpsMul` upstream. -/
noncomputable def X_logRpowExp (p κ θ : ℝ) : ℝ :=
  Real.exp (max ((max (X_logEpsMul (κ * θ / p)) 1) ^ (1/θ)) 1)

/-- Superpolynomial-decay core: for `p, κ, θ > 0`, once `x` is large,
`(log x)^p · exp(−κ·(log x)^θ) ≤ 1`.  (Polynomial-in-`log x` beaten by a stretched exponential.)
Universal-cutoff form (X-chase). -/
theorem log_rpow_mul_exp_neg_le_one_atX {p κ θ : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hθ : 0 < θ) :
    ∀ x : ℝ, X_logRpowExp p κ θ ≤ x →
      (Real.log x) ^ p * Real.exp (-κ * (Real.log x) ^ θ) ≤ 1 := by
  have hs₀ := log_le_eps_mul_real_atX (ε := κ * θ / p) (by positivity)
  set s₀ : ℝ := X_logEpsMul (κ * θ / p) with hs₀def
  rw [show X_logRpowExp p κ θ = Real.exp (max ((max s₀ 1) ^ (1/θ)) 1) from rfl]
  intro x hx
  have hlogx : (max ((max s₀ 1) ^ (1/θ)) 1) ≤ Real.log x := by
    rw [← Real.log_exp (max ((max s₀ 1) ^ (1/θ)) 1)]
    exact Real.log_le_log (Real.exp_pos _) hx
  set w : ℝ := Real.log x with hwdef
  have hw1 : (1 : ℝ) ≤ w := le_trans (le_max_right _ _) hlogx
  have hwpos : 0 < w := lt_of_lt_of_le one_pos hw1
  have hwbig : (max s₀ 1) ^ (1/θ) ≤ w := le_trans (le_max_left _ _) hlogx
  set s : ℝ := w ^ θ with hsdef
  have hspos : 0 < s := Real.rpow_pos_of_pos hwpos θ
  have hsbig : max s₀ 1 ≤ s := by
    have hmono : ((max s₀ 1) ^ (1/θ)) ^ θ ≤ w ^ θ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_max_of_le_right zero_le_one) _) hwbig hθ.le
    rwa [← Real.rpow_mul (le_max_of_le_right zero_le_one), one_div_mul_cancel hθ.ne',
      Real.rpow_one] at hmono
  have hkey : p * Real.log w ≤ κ * s := by
    have hs0 : s₀ ≤ s := le_trans (le_max_left _ _) hsbig
    have hlogs := hs₀ s hs0
    have hws : w = s ^ (1/θ) := by
      rw [hsdef, ← Real.rpow_mul hwpos.le, mul_one_div, div_self hθ.ne', Real.rpow_one]
    have hlogw : Real.log w = (1/θ) * Real.log s := by
      rw [hws, Real.log_rpow hspos]
    rw [hlogw]
    rw [show p * ((1/θ) * Real.log s) = (p/θ) * Real.log s by ring]
    have hpθ : 0 < p / θ := by positivity
    calc (p/θ) * Real.log s ≤ (p/θ) * ((κ * θ / p) * s) :=
          mul_le_mul_of_nonneg_left hlogs hpθ.le
      _ = κ * s := by field_simp [hp.ne', hθ.ne']
  have hexp : w ^ p ≤ Real.exp (κ * s) := by
    rw [Real.rpow_def_of_pos hwpos]
    exact Real.exp_le_exp.mpr (by rw [mul_comm (Real.log w) p]; exact hkey)
  calc w ^ p * Real.exp (-κ * s)
      ≤ Real.exp (κ * s) * Real.exp (-κ * s) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, show κ * s + -κ * s = 0 by ring, Real.exp_zero]

/-- Inline copy of `pre_eq_fin_sum_castLE` (lives in Sec6, not visible here). -/
theorem pre_eq_fin_sum_castLE' {n : ℕ} (a : Fin n → ℕ) {r : ℕ} (h : r ≤ n) :
    pre a r = ∑ i : Fin r, a (Fin.castLE h i) := by
  rw [pre, ← Fin.sum_univ_eq_sum_range (fun i => if hh : i < n then a ⟨i, hh⟩ else 0) r]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dite_eq_left (lt_of_lt_of_le i.isLt h)]
  rfl

/-- Inline copy of `iidMap_pre` (Sec6): under `geomHalf.iid n`, the prefix sum `pre a r` is
distributed as `iidSum geomHalf r`, for `r ≤ n`. -/
theorem iidMap_pre' (n r : ℕ) (h : r ≤ n) :
    (geomHalf.iid n).map (fun a : Fin n → ℕ => pre a r) = iidSum geomHalf r := by
  have hcomp : (fun a : Fin n → ℕ => pre a r)
      = (fun w : Fin r → ℕ => ∑ i, w i) ∘ (fun a : Fin n → ℕ => a ∘ Fin.castLE h) := by
    funext a; simp only [Function.comp_apply]; rw [pre_eq_fin_sum_castLE' a h]
  rw [hcomp, ← PMF.map_comp, iid_map_castLE geomHalf r n h]
  rfl

/-- The `Gweight_prefix_decay` rate (X-chase): the `κ`-witness copied verbatim from its proof. -/
noncomputable def K_Gweight (d : ℝ) : ℝ := min (4 * d ^ 2) d

theorem K_Gweight_pos {d : ℝ} (hd : 0 < d) : 0 < K_Gweight d :=
  lt_min (by positivity) hd

/-- The `Gweight_prefix_decay` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_Gweight : ℝ := Real.exp 20

/-- Universal-cutoff form of `Gweight_prefix_decay` (X-chase), at the explicit rate
`K_Gweight d` and cutoff `X_Gweight`. -/
theorem Gweight_prefix_decay_atX {d : ℝ} (hd : 0 < d) :
    ∀ x : ℝ, X_Gweight ≤ x → ∀ n : ℕ, n ≤ nZero x →
      Gweight (1 + n) (d * (Real.log x ^ (0.6:ℝ)))
        ≤ 2 * Real.exp (-(K_Gweight d) * (Real.log x ^ (0.2:ℝ))) := by
  rw [show X_Gweight = Real.exp 20 from rfl,
    show K_Gweight d = min (4 * d ^ 2) d from rfl]
  refine fun x hx n hn => ?_
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL20 : (20 : ℝ) ≤ L := by
    rw [hLdef, ← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hx
  have hLpos : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set P02 : ℝ := L ^ (0.2 : ℝ) with hP02
  set P06 : ℝ := L ^ (0.6 : ℝ) with hP06
  have hP02pos : 0 < P02 := Real.rpow_pos_of_pos hLpos _
  have hP06pos : 0 < P06 := Real.rpow_pos_of_pos hLpos _
  have hP02ge1 : (1 : ℝ) ≤ P02 := Real.one_le_rpow hL1 (by norm_num)
  have hP0602 : P02 ≤ P06 := by
    rw [hP02, hP06]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hP06sq : P06 ^ 2 = L * P02 := by
    rw [hP06, hP02, ← Real.rpow_natCast (L ^ (0.6:ℝ)) 2, ← Real.rpow_mul hLpos.le,
      show (0.6:ℝ) * (2:ℕ) = 1.2 by push_cast; norm_num,
      show (1.2:ℝ) = 1 + 0.2 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (by have := Real.log_two_gt_d9; linarith)
  have hnZ : (nZero x : ℝ) ≤ L / 5 := by
    have hfloor : (nZero x : ℝ) ≤ L / (10 * Real.log 2) := by
      rw [hLdef]; unfold nZero; exact Nat.floor_le (by positivity)
    refine le_trans hfloor
      ((div_le_div_iff_of_pos_left hLpos (by linarith) (by norm_num)).mpr (by linarith))
  have hnR : (n : ℝ) ≤ L / 5 := le_trans (by exact_mod_cast hn) hnZ
  have h1n4 : (1 : ℝ) + n ≤ L / 4 := by
    have h20 : (1 : ℝ) ≤ L / 20 := by linarith
    have : L / 5 + L / 20 ≤ L / 4 := by linarith
    linarith
  have h1npos : (0 : ℝ) < 1 + n := by positivity
  set κ : ℝ := min (4 * d ^ 2) d with hκdef
  have hκpos : 0 < κ := lt_min (by positivity) hd
  have hexpand : (d * P06) ^ 2 = d ^ 2 * (L * P02) := by rw [mul_pow, hP06sq]
  have hterm1 : Real.exp (-((d * P06) ^ 2) / (1 + n)) ≤ Real.exp (-κ * P02) := by
    apply Real.exp_le_exp.mpr
    have hκle : κ ≤ 4 * d ^ 2 := min_le_left _ _
    have hkey : κ * P02 * (1 + n) ≤ (d * P06) ^ 2 := by
      rw [hexpand]
      calc κ * P02 * (1 + n) ≤ 4 * d ^ 2 * P02 * (L / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hκle hP02pos.le) h1n4 h1npos.le (by positivity)
        _ = d ^ 2 * (L * P02) := by ring
    rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ h1npos]
    exact hkey
  have hterm2 : Real.exp (-|d * P06|) ≤ Real.exp (-κ * P02) := by
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg (by positivity), neg_mul]
    have hκd : κ ≤ d := min_le_right _ _
    have hkey2 : κ * P02 ≤ d * P06 :=
      le_trans (mul_le_mul_of_nonneg_right hκd hP02pos.le) (mul_le_mul_of_nonneg_left hP0602 hd.le)
    linarith
  calc Gweight (1 + n) (d * P06)
      = Real.exp (-((d * P06) ^ 2) / (1 + n)) + Real.exp (-|d * P06|) := by simp only [Gweight]
    _ ≤ Real.exp (-κ * P02) + Real.exp (-κ * P02) := add_le_add hterm1 hterm2
    _ = 2 * Real.exp (-κ * P02) := by ring

/-- Prefix analogue of `iid_geomHalf_overflow_eq`, two-sided: the prefix deviation mass under
`geomHalf.iid n₀` equals the `iidSum geomHalf n` deviation mass, for `n ≤ n₀`. -/
theorem iid_prefix_twosided_eq (n₀ n : ℕ) (h : n ≤ n₀) (lam : ℝ) :
    (∑' a : Fin n₀ → ℕ, if lam ≤ |(pre a n : ℝ) - 2 * n| then ((geomHalf.iid n₀) a).toReal else 0)
      = (∑' L : ℕ, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0) := by
  let E : Set ℕ := {L | lam ≤ |(L : ℝ) - 2 * n|}
  have hmap := PMF.expect_map_of_nonneg (geomHalf.iid n₀) (fun a => pre a n)
    (Set.indicator E 1) (fun L => Set.indicator_nonneg (fun _ _ => zero_le_one) L)
  rw [iidMap_pre' n₀ n h] at hmap
  unfold PMF.expect at hmap
  simpa only [Function.comp_apply, E, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply,
    mul_ite, mul_one, mul_zero] using hmap.symm


noncomputable def c_goodTupleDev : ℝ := 1

theorem c_goodTupleDev_pos : 0 < c_goodTupleDev := by norm_num [c_goodTupleDev]

noncomputable def C_goodTupleDev : ℝ := 2 * C_geomTail + C_valuationDistC K_intTest

theorem C_goodTupleDev_pos : 0 < C_goodTupleDev := by
  unfold C_goodTupleDev
  nlinarith [C_geomTail_pos, C_valuationDistC_pos K_intTest_pos]

/-- The `goodTuple_prefix_dev_sum` cutoff (X-chase): the witness max-tree copied verbatim
from the `_atC` proof, with the obtained locals replaced by their explicit upstream names
(`κ := K_Gweight c_geomTail`, `cq := c_valuationDist 1 / 20`). -/
noncomputable def X_goodTupleDev : ℝ :=
  max X_intTestLogUnif
    (max (X_logRpowExp 2 (K_Gweight c_geomTail) 0.2)
      (max X_rpowNZero
        (max (X_logRpowExp 2 (c_valuationDist 1 / 20) 1) (max (Real.exp 20) X_Gweight))))

/-- Universal-cutoff form of `goodTuple_prefix_dev_sum_atC` (X-chase). -/
theorem goodTuple_prefix_dev_sum_atCX :
    ∀ x : ℝ, X_goodTupleDev ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        ∑ n ∈ Finset.range (nZero x + 1),
            (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
          ≤ C_goodTupleDev * (Real.log x) ^ (-c_goodTupleDev) := by
  rw [show c_goodTupleDev = 1 from rfl]
  have herr := integral_test_logUnif_atCX
  have hdist := valuation_dist_atC 1 K_intTest (by norm_num) K_intTest_pos
  have htail := geomHalf_tail_bound_atC
  set Cd : ℝ := C_valuationDistC K_intTest with hCddef
  have hCd : 0 < Cd := C_valuationDistC_pos K_intTest_pos
  set K : ℝ := K_intTest with hKdef
  have hK : 0 < K := K_intTest_pos
  set Ct : ℝ := C_geomTail with hCtdef
  have hCt : 0 < Ct := C_geomTail_pos
  set ct : ℝ := c_geomTail with hctdef
  have hct : 0 < ct := c_geomTail_pos
  set cd : ℝ := c_valuationDist 1 with hcddef
  have hcd : 0 < cd := c_valuationDist_pos one_pos
  have hκ : 0 < K_Gweight ct := K_Gweight_pos hct
  have hGdecay := Gweight_prefix_decay_atX (d := ct) hct
  have hA := log_rpow_mul_exp_neg_le_one_atX (p := 2) (κ := K_Gweight ct) (θ := 0.2)
    (by norm_num) hκ (by norm_num)
  have hcq : 0 < cd / 20 := by positivity
  have hqle := two_rpow_neg_nZero_le_atX hcd
  have hB := log_rpow_mul_exp_neg_le_one_atX (p := 2) (κ := cd / 20) (θ := 1)
    (by norm_num) hcq (by norm_num)
  set κ : ℝ := K_Gweight ct with hκdef
  set cq : ℝ := cd / 20 with hcqdef
  set x₀e : ℝ := X_intTestLogUnif with hx₀edef
  set x₀A : ℝ := X_logRpowExp 2 κ 0.2 with hx₀Adef
  set x₀q : ℝ := X_rpowNZero with hx₀qdef
  set x₀B : ℝ := X_logRpowExp 2 cq 1 with hx₀Bdef
  set x₀g : ℝ := X_Gweight with hx₀gdef
  rw [show C_goodTupleDev = 2 * Ct + Cd from rfl]
  rw [show X_goodTupleDev
      = max x₀e (max x₀A (max x₀q (max x₀B (max (Real.exp 20) x₀g)))) from rfl]
  intro x hx y hy
  simp only [max_le_iff] at hx
  obtain ⟨hxe, hxA, hxq, hxB, hx20, hxg⟩ := hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
  have hL20 : (20 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hx20
  have hLpos : 0 < Real.log x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx20
  have hlam : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  -- window preliminaries (mirror valSum_lower_geom)
  have hy1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h <;> rw [h] <;>
      · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
        exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  have hodd : ∀ N ∈ (logUnifOdd y (y ^ alpha)).support, N % 2 = 1 :=
    fun N hN => (logUnifOdd_support_le hyα1 hN).1
  have hsize : (2 + 1) * (nZero x : ℝ) ≤ ((3 * nZero x : ℕ) : ℝ) := le_of_eq (by push_cast; ring)
  have hmod : PMF.dTV ((logUnifOdd y (y ^ alpha)).map fun N => (N : ZMod (2 ^ (3 * nZero x))))
      (unifOddMod (3 * nZero x)) ≤ K * (2 : ℝ) ^ (-((3 * nZero x : ℕ) : ℝ)) := by
    rw [show ((3 * nZero x : ℕ) : ℝ) = 3 * (nZero x : ℝ) by push_cast; ring]
    exact herr x hxe y hy
  have hdistPQ := hdist (nZero x) (3 * nZero x) (logUnifOdd y (y ^ alpha)) hsize hodd hmod
  set P₀ : PMF (Fin (nZero x) → ℕ) := (logUnifOdd y (y ^ alpha)).map fun N => valVec N (nZero x)
    with hP₀def
  set Q₀ : PMF (Fin (nZero x) → ℕ) := geomHalf.iid (nZero x) with hQ₀def
  -- hdistPQ : P₀.dTV Q₀ ≤ Cd * 2^(-cd * n₀)
  -- STEP: per-prefix bound
  have hStep : ∀ n ∈ Finset.range (nZero x + 1),
      (logUnifOdd y (y ^ alpha)).expect
          (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
        ≤ Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) + P₀.dTV Q₀ := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hnle : n ≤ nZero x := by omega
    -- transfer to P₀
    have htarget : (logUnifOdd y (y ^ alpha)).expect
        (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
        = P₀.expect (Set.indicator
            {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1) := by
      rw [hP₀def, PMF.expect_map_of_nonneg (logUnifOdd y (y ^ alpha)) (fun N => valVec N (nZero x))
        (Set.indicator {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a)]
      unfold PMF.expect
      apply tsum_congr; intro N; congr 1
      simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
        pre_valVec hnle, Pi.one_apply]
    have hev := PMF.abs_expect_indicator_sub_le_dTV P₀ Q₀
      {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|}
    have hXe : P₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        ≤ Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
          + P₀.dTV Q₀ := by
      have := le_abs_self (P₀.expect (Set.indicator
        {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        - Q₀.expect (Set.indicator
        {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1))
      linarith [hev, this]
    have hQside : Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
        ≤ Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) := by
      have hexpand : Q₀.expect (Set.indicator
          {a : Fin (nZero x) → ℕ | Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|} 1)
          = ∑' a : Fin (nZero x) → ℕ,
              if Real.log x ^ (0.6 : ℝ) ≤ |(pre a n : ℝ) - 2 * n|
                then (Q₀ a).toReal else 0 := by
        unfold PMF.expect
        apply tsum_congr; intro a
        simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero]
      rw [hexpand, hQ₀def, iid_prefix_twosided_eq (nZero x) n hnle (Real.log x ^ (0.6 : ℝ))]
      exact htail n (Real.log x ^ (0.6 : ℝ)) hlam
    rw [htarget]; linarith [hXe, hQside]
  -- sum the steps
  have hsum1 := Finset.sum_le_sum hStep
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum1
  -- bound the Gweight sum by (n₀+1)·(Ct·2·exp(-κ·log^{0.2}x))
  have hGsum : ∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
      ≤ ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
    have hle : ∀ n ∈ Finset.range (nZero x + 1),
        Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
          ≤ Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := fun n hn =>
      mul_le_mul_of_nonneg_left (hGdecay x hxg n (by rw [Finset.mem_range] at hn; omega)) hCt.le
    calc ∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
        ≤ ∑ _n ∈ Finset.range (nZero x + 1), Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
          Finset.sum_le_sum hle
      _ = ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- (n₀+1 : ℝ) ≤ log x
  have hnZ5 : (nZero x : ℝ) ≤ Real.log x / 5 := by
    have hfloor : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le (by positivity)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (by have := Real.log_two_gt_d9; linarith)
    exact le_trans hfloor
      ((div_le_div_iff_of_pos_left hLpos (by linarith) (by norm_num)).mpr (by linarith))
  have hn1L : ((nZero x + 1 : ℕ) : ℝ) ≤ Real.log x := by push_cast; linarith [hnZ5]
  -- the "shrink" step: log x · E ≤ (log x)^{-1} when (log x)^2 · E ≤ 1
  have shrink : ∀ E : ℝ, 0 ≤ E → (Real.log x) ^ (2 : ℝ) * E ≤ 1 →
      Real.log x * E ≤ (Real.log x) ^ (-(1 : ℝ)) := by
    intro E hE0 hE
    have h1 : (Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    calc Real.log x * E = ((Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ)) * E := by rw [h1]
      _ = (Real.log x) ^ (-(1 : ℝ)) * ((Real.log x) ^ (2 : ℝ) * E) := by ring
      _ ≤ (Real.log x) ^ (-(1 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hLpos.le _)
      _ = (Real.log x) ^ (-(1 : ℝ)) := mul_one _
  -- A-term: the Gweight-decay sum contribution
  have hAterm : ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
      ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) := by
    have hE0 : (0 : ℝ) ≤ Real.exp (-κ * Real.log x ^ (0.2 : ℝ)) := (Real.exp_pos _).le
    have hs := shrink _ hE0 (hA x hxA)
    calc ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
        = 2 * Ct * (((nZero x + 1 : ℕ) : ℝ) * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := by ring
      _ ≤ 2 * Ct * (Real.log x * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1L hE0) (by positivity)
      _ ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hs (by positivity)
  -- B-term: the dTV contribution
  have hBterm : ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) ≤ Cd * (Real.log x) ^ (-(1 : ℝ)) := by
    have hdtv : P₀.dTV Q₀ ≤ Cd * x ^ (-cq) :=
      le_trans hdistPQ (mul_le_mul_of_nonneg_left (hqle x hxq) hCd.le)
    have hxexp : x ^ (-cq) = Real.exp (-cq * (Real.log x) ^ (1 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_def_of_pos hxpos, mul_comm (Real.log x) (-cq)]
    have hE0 : (0 : ℝ) ≤ Real.exp (-cq * (Real.log x) ^ (1 : ℝ)) := (Real.exp_pos _).le
    have hs := shrink _ hE0 (hB x hxB)
    calc ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀)
        ≤ ((nZero x + 1 : ℕ) : ℝ) * (Cd * x ^ (-cq)) :=
          mul_le_mul_of_nonneg_left hdtv (by positivity)
      _ = Cd * (((nZero x + 1 : ℕ) : ℝ) * Real.exp (-cq * (Real.log x) ^ (1 : ℝ))) := by
          rw [hxexp]; ring
      _ ≤ Cd * (Real.log x * Real.exp (-cq * (Real.log x) ^ (1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1L hE0) hCd.le
      _ ≤ Cd * (Real.log x) ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hs hCd.le
  -- assemble
  calc ∑ n ∈ Finset.range (nZero x + 1),
          (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1)
      ≤ (∑ n ∈ Finset.range (nZero x + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)))
          + ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) := hsum1
    _ ≤ ((nZero x + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))))
          + ((nZero x + 1 : ℕ) : ℝ) * (P₀.dTV Q₀) := by linarith [hGsum]
    _ ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) + Cd * (Real.log x) ^ (-(1 : ℝ)) := by
        linarith [hAterm, hBterm]
    _ = (2 * Ct + Cd) * (Real.log x) ^ (-(1 : ℝ)) := by ring

/-- The `approx_good_tuple_whp` cutoff (X-chase): witness copied verbatim from the
`_atC` proof (`max x₀ 1` at the explicit upstream). -/
noncomputable def X_goodTupleWhp : ℝ := max X_goodTupleDev 1

/-- Universal-cutoff form of `approx_good_tuple_whp_atC` (X-chase). -/
theorem approx_good_tuple_whp_atCX :
    ∀ x : ℝ, X_goodTupleWhp ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
          ≤ C_goodTupleDev * (Real.log x) ^ (-c_goodTupleDev) := by
  have hsum := goodTuple_prefix_dev_sum_atCX
  set C : ℝ := C_goodTupleDev with hCdef
  have hC : 0 < C := C_goodTupleDev_pos
  set c : ℝ := c_goodTupleDev with hcdef
  have hc : 0 < c := c_goodTupleDev_pos
  set x₀ : ℝ := X_goodTupleDev with hx₀def
  rw [show X_goodTupleWhp = max x₀ 1 from rfl]
  refine fun x hx y hy => ?_
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    have hy1 : (1 : ℝ) ≤ y := by
      rcases hy with h | h <;> rw [h] <;>
        · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
          exact Real.rpow_le_rpow (by norm_num) hx1 (by unfold alpha; positivity)
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  set P := logUnifOdd y (y ^ alpha) with hPdef
  have heven0 : P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) = 0 := by
    have hzero : ∀ a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) a = 0 := by
      intro a
      by_cases ha : P a = 0
      · rw [ha]; simp
      · have hmem : a ∈ P.support := ha
        have hodd : a % 2 = 1 := (logUnifOdd_support_le hyα1 hmem).1
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hodd)]; ring
    show ∑' a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 a = 0
    simp_rw [hzero]; exact tsum_zero
  have hpw1 : ∀ N, Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} (1 : ℕ → ℝ) N ≤
      Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 N +
      Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      by_cases hodd : N % 2 = 1
      · have hmem : N ∈ {N | ∃ n ∈ Finset.range (nZero x + 1),
            Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} :=
          (not_goodTuple_iff_prefix_dev hodd).mp hN
        rw [Set.indicator_of_mem hmem, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N : ℕ | ¬ (N % 2 = 1)} from hodd), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hpw2 : ∀ N, Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} (1 : ℕ → ℝ) N ≤
      ∑ n ∈ Finset.range (nZero x + 1),
        Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1 N := by
    intro N
    by_cases hN : N ∈ {N | ∃ n ∈ Finset.range (nZero x + 1),
        Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      obtain ⟨n, hn, hdev⟩ := hN
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun k => Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N k : ℝ) - 2 * k|}
          (1 : ℕ → ℝ) N)
        (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) N) hn)
      rw [Set.indicator_of_mem (show N ∈ {M | Real.log x ^ (0.6 : ℝ) ≤ |(valSum M n : ℝ) - 2 * n|}
        from hdev), Pi.one_apply]
    · rw [Set.indicator_of_notMem hN]
      exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) N)
  calc P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
      ≤ P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1)
          + P.expect (Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
              Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpw1
    _ = P.expect (Set.indicator {N | ∃ n ∈ Finset.range (nZero x + 1),
              Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) := by rw [heven0]; ring
    _ ≤ ∑ n ∈ Finset.range (nZero x + 1),
          P.expect (Set.indicator {N | Real.log x ^ (0.6 : ℝ) ≤ |(valSum N n : ℝ) - 2 * n|} 1) :=
        expect_le_sum_of_indicator_le _ _ _ _ hpw2
    _ ≤ C * (Real.log x) ^ (-c) := hsum x hx0 y hy

noncomputable def sEdge (x : ℝ) : ℝ := Real.log x ^ (0.8 : ℝ)

noncomputable def Edge (x y : ℝ) : Set ℕ :=
  {N | (N : ℝ) ≤ y * Real.exp (sEdge x) ∨ y ^ alpha * Real.exp (- sEdge x) ≤ (N : ℝ)}

/-- The `passtime_edge_of_good` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_edgeOfGood : ℝ := Real.exp 100000

-- HEARTBEAT: the (5.15) interval-algebra proof carries ~40 chained `have`s over the orbit
-- estimate + three margin lemmas; the single proof term exceeds the default whnf budget.
set_option maxHeartbeats 1600000 in

theorem passtime_edge_of_good_atX :
    1 ≤ X_edgeOfGood ∧ ∀ x : ℝ, X_edgeOfGood ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ N : ℕ, N % 2 = 1 →
        goodTuple x (nZero x) (valVec N (nZero x)) →
        passes ⌊x⌋₊ N → passTime ⌊x⌋₊ N ∉ Iy x y → N ∈ Edge x y := by
  classical
  rw [show X_edgeOfGood = Real.exp 100000 from rfl]
  refine ⟨Real.one_le_exp (by norm_num), fun x hx y hy N hodd hgood hpass hTnotIy => ?_⟩
  -- positivity / basic
  have hxe : Real.exp 100000 ≤ x := hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (100000 : ℝ)]) hxe
  have hxpos : 0 < x := by linarith
  set ℓ := Real.log x with hℓdef
  have hℓbig : (100000 : ℝ) ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hℓpos : 0 < ℓ := by linarith
  -- constants
  have hb_lo : (0.693 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hb_hi : Real.log 2 < (0.694 : ℝ) := by have := Real.log_two_lt_d9; linarith
  have hb_pos : 0 < Real.log 2 := by linarith
  have hg_hi : Real.log (4 / 3) ≤ (1 / 3 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num); linarith
  have hg_lo : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    rw [show (4:ℝ)/3 = (3/4)⁻¹ by norm_num, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num); linarith
  have hg_pos : 0 < Real.log (4 / 3) := by linarith
  have hlog3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  -- u-substitution basis
  set u := ℓ ^ (0.2 : ℝ) with hudef
  have hupos : 0 < u := Real.rpow_pos_of_pos hℓpos _
  have hu10 : (10 : ℝ) ≤ u := by
    rw [hudef]
    have h1 : ((100000 : ℝ)) ^ (0.2 : ℝ) ≤ ℓ ^ (0.2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hℓbig (by norm_num)
    have h2 : ((100000 : ℝ)) ^ (0.2 : ℝ) = 10 := by
      rw [show (100000:ℝ) = (10:ℝ) ^ (5:ℕ) by norm_num, ← Real.rpow_natCast (10:ℝ) 5,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [h2 ▸ h1]
  have hu3 : ℓ ^ (0.6 : ℝ) = u ^ 3 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 3, ← Real.rpow_mul hℓpos.le]; norm_num
  have hu4 : ℓ ^ (0.8 : ℝ) = u ^ 4 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 4, ← Real.rpow_mul hℓpos.le]; norm_num
  have hu5 : ℓ = u ^ 5 := by
    rw [hudef, ← Real.rpow_natCast (ℓ ^ (0.2:ℝ)) 5, ← Real.rpow_mul hℓpos.le]; norm_num
  -- abbreviations for s = log^{0.8} x, L = log^{0.6} x
  set s := ℓ ^ (0.8 : ℝ) with hsdef
  set L := ℓ ^ (0.6 : ℝ) with hLdef
  have hspos : 0 < s := Real.rpow_pos_of_pos hℓpos _
  have hLpos : 0 < L := Real.rpow_pos_of_pos hℓpos _
  clear_value ℓ u s L
  -- the three margin inequalities (pure in ℓ,s,L), proved via u-substitution + nlinarith
  have hg1 : (1 - Real.log (4 / 3)) ≥ (2 / 3 : ℝ) := by linarith
  -- (i)   L·b ≤ s·(1-g)
  have hMargI : L * Real.log 2 ≤ s * (1 - Real.log (4 / 3)) := by
    have hinner : Real.log 2 ≤ u * (1 - Real.log (4 / 3)) := by nlinarith [hu10, hg_hi, hupos, hb_hi]
    rw [hu3, hu4]
    have hstep : u ^ 3 * Real.log 2 ≤ u ^ 3 * (u * (1 - Real.log (4 / 3))) :=
      mul_le_mul_of_nonneg_left hinner (pow_pos hupos 3).le
    nlinarith [hstep]
  -- (ii)  L·b + (b+g) ≤ s·(1-g)
  have hMargII : L * Real.log 2 + (Real.log 2 + Real.log (4 / 3)) ≤ s * (1 - Real.log (4 / 3)) := by
    have hinner : Real.log 2 + (Real.log 2 + Real.log (4 / 3)) ≤ u * (u * (1 - Real.log (4 / 3))) := by
      nlinarith [hu10, hg_hi, hupos, hb_hi, hg_lo]
    rw [hu3, hu4]
    have hstep : u ^ 3 * Real.log 2 ≤ u ^ 3 * (u * (1 - Real.log (4 / 3))) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hu10, hg_hi, hupos, hb_hi] :
        Real.log 2 ≤ u * (1 - Real.log (4 / 3))) (pow_pos hupos 3).le
    nlinarith [hstep, hinner, pow_pos hupos 3]
  -- (iii) b·L + (g+b) ≤ (30/1000)·ℓ + s   (the T ≤ ν margin)
  have hMargIII : L * Real.log 2 + (Real.log (4 / 3) + Real.log 2)
      ≤ (30 / 1000 : ℝ) * ℓ + s := by
    rw [hu3, hu4, hu5]
    have hbL : u ^ 3 * Real.log 2 ≤ u ^ 4 := by
      have : u ^ 3 * Real.log 2 ≤ u ^ 3 * 1 := by nlinarith [pow_pos hupos 3, hb_hi]
      nlinarith [this, hu10, pow_pos hupos 3]
    nlinarith [hbL, hu10, hg_hi, hb_hi, pow_pos hupos 4, pow_pos hupos 5]
  -- alpha facts
  have halpha1 : (1 : ℝ) ≤ alpha := by unfold alpha; norm_num
  have halpha_pos : (0 : ℝ) < alpha := by unfold alpha; norm_num
  have halpha3 : alpha ^ 3 ≤ (1004 / 1000 : ℝ) := by unfold alpha; norm_num
  have halpha_gt1 : (1 : ℝ) < alpha := by unfold alpha; norm_num
  have halpha_le2 : alpha ≤ alpha ^ 2 := by unfold alpha; norm_num
  -- sEdge x = s
  have hs_eq : sEdge x = s := by rw [sEdge, hsdef, hℓdef]
  -- unfold Edge and do contrapositive
  simp only [Edge, Set.mem_ofPred_eq, hs_eq]
  by_contra hcon
  push Not at hcon
  obtain ⟨hIntLo, hIntHi⟩ := hcon
  -- y > 0
  have hy0 : 0 < y := by rcases hy with h | h <;> rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  set LY := Real.log y with hLYdef
  -- N positive
  have hNRpos : (0 : ℝ) < (N : ℝ) := lt_trans (mul_pos hy0 (Real.exp_pos s)) hIntLo
  -- log of interior bounds
  have hlogNlo : LY + s < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (mul_pos hy0 (Real.exp_pos s)) hIntLo
    rwa [Real.log_mul hy0.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have hlogNhi : Real.log (N : ℝ) < alpha * LY + (-s) := by
    have h := Real.log_lt_log hNRpos hIntHi
    rwa [Real.log_mul (Real.rpow_pos_of_pos hy0 alpha).ne' (Real.exp_pos _).ne',
      Real.log_rpow hy0, Real.log_exp] at h
  -- log y ≤ alpha^2 · ℓ, hence alpha·log y ≤ alpha^3·ℓ
  have hlogy_le : LY ≤ alpha ^ 2 * ℓ := by
    rcases hy with h | h
    · rw [hLYdef, h, Real.log_rpow hxpos, ← hℓdef]
      calc alpha * ℓ = 1 * (alpha * ℓ) := (one_mul _).symm
        _ ≤ alpha * (alpha * ℓ) :=
            mul_le_mul_of_nonneg_right halpha1 (mul_nonneg halpha_pos.le hℓpos.le)
        _ = alpha ^ 2 * ℓ := by ring
    · rw [hLYdef, h, Real.log_rpow hxpos, ← hℓdef]
  have hlogN_ub : Real.log (N : ℝ) < (1004 / 1000 : ℝ) * ℓ - s := by
    have h1 : alpha * LY ≤ alpha ^ 3 * ℓ := by
      calc alpha * LY ≤ alpha * (alpha ^ 2 * ℓ) := mul_le_mul_of_nonneg_left hlogy_le halpha_pos.le
        _ = alpha ^ 3 * ℓ := by ring
    have h2 : alpha ^ 3 * ℓ ≤ (1004 / 1000 : ℝ) * ℓ := mul_le_mul_of_nonneg_right halpha3 hℓpos.le
    linarith
  -- ν bounds
  set ν := nZero x with hνdef
  have hνnn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg _
  have h10b_pos : (0 : ℝ) < 10 * Real.log 2 := by linarith
  have hν_le : (ν : ℝ) * (10 * Real.log 2) ≤ ℓ := by
    have h : (ν : ℝ) ≤ ℓ / (10 * Real.log 2) := by
      rw [hνdef, hℓdef]; unfold nZero
      exact Nat.floor_le (div_nonneg (Real.log_nonneg hx1.le) (mul_nonneg (by norm_num) hb_pos.le))
    exact (le_div_iff₀ h10b_pos).mp h
  have hν_lb : ℓ < ((ν : ℝ) + 1) * (10 * Real.log 2) := by
    have h : ℓ / (10 * Real.log 2) < (ν : ℝ) + 1 := by
      rw [hνdef, hℓdef]; exact_mod_cast Nat.lt_floor_add_one _
    exact (div_lt_iff₀ h10b_pos).mp h
  clear_value ν
  -- ν·g lower bound (feeds step iii)
  have hgb : (34 / 1000 : ℝ) ≤ Real.log (4 / 3) / (10 * Real.log 2) := by
    rw [le_div_iff₀ h10b_pos]; linarith only [hg_lo, hb_hi]
  have hνg : (34 / 1000 : ℝ) * ℓ - Real.log (4 / 3) ≤ (ν : ℝ) * Real.log (4 / 3) := by
    have hfrac : ℓ / (10 * Real.log 2) - 1 < (ν : ℝ) := by
      have h := (div_lt_iff₀ h10b_pos).mpr hν_lb; linarith only [h]
    have h2 : ℓ / (10 * Real.log 2) * Real.log (4 / 3) - Real.log (4 / 3)
        ≤ (ν : ℝ) * Real.log (4 / 3) := by
      have := mul_le_mul_of_nonneg_right hfrac.le hg_pos.le; nlinarith only [this]
    have h3 : (34 / 1000 : ℝ) * ℓ ≤ ℓ / (10 * Real.log 2) * Real.log (4 / 3) := by
      have hm := mul_le_mul_of_nonneg_left hgb hℓpos.le
      calc (34 / 1000 : ℝ) * ℓ = ℓ * (34 / 1000) := by ring
        _ ≤ ℓ * (Real.log (4 / 3) / (10 * Real.log 2)) := hm
        _ = ℓ / (10 * Real.log 2) * Real.log (4 / 3) := by ring
    linarith only [h2, h3]
  -- 3^ν ≤ x/2  (feeds steps ii,iii)
  have h2ν : 2 * (ν : ℝ) ≤ ℓ - Real.log 2 := by
    have hprod : (0 : ℝ) ≤ (ν : ℝ) * (Real.log 2 - 0.693) :=
      mul_nonneg hνnn (by linarith only [hb_lo])
    nlinarith only [hν_le, hb_lo, hb_hi, hℓbig, hνnn, hprod]
  have h3ν : (3 : ℝ) ^ ν ≤ x / 2 := by
    have hlog : Real.log ((3 : ℝ) ^ ν) ≤ Real.log (x / 2) := by
      rw [Real.log_pow, Real.log_div hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0), ← hℓdef]
      have hle3 : (ν : ℝ) * Real.log 3 ≤ (ν : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog3 hνnn
      linarith only [hle3, h2ν]
    exact (Real.log_le_log_iff (by positivity) (by linarith only [hxpos] : (0 : ℝ) < x / 2)).mp hlog
  -- rewriting helpers for the orbit slack exponent
  have hLval : Real.log x ^ (0.6 : ℝ) = L := by rw [← hℓdef, ← hLdef]
  have hsval : Real.log x ^ (0.8 : ℝ) = s := by rw [← hℓdef, ← hsdef]
  have hlog34 : Real.log (3 / 4) = -Real.log (4 / 3) := by
    rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  -- reusable log expansion for (3/4)^m · N · 2^e
  have hlogexp : ∀ (m : ℕ) (e : ℝ),
      Real.log ((3 / 4 : ℝ) ^ m * (N : ℝ) * (2 : ℝ) ^ e)
        = (m : ℝ) * Real.log (3 / 4) + Real.log (N : ℝ) + e * Real.log 2 := by
    intro m e
    rw [Real.log_mul (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^m) hNRpos).ne'
          (by positivity : (0:ℝ) < (2:ℝ)^e).ne',
        Real.log_mul (by positivity : (0:ℝ) < (3/4:ℝ)^m).ne' hNRpos.ne',
        Real.log_pow, Real.log_rpow (by norm_num)]
  -- passage-time facts
  set T := passTime ⌊x⌋₊ N with hTdef
  have hne : {n | syr^[n] N ≤ ⌊x⌋₊}.Nonempty := hpass
  have hTmem : syr^[T] N ≤ ⌊x⌋₊ := Nat.sInf_mem hne
  have hxfloor_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hTmemR : (syr^[T] N : ℝ) ≤ x := le_trans (by exact_mod_cast hTmem) hxfloor_le
  -- N > ⌊x⌋₊  (so T ≥ 1)
  have hxα_gt : x < x ^ alpha := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hx1 halpha_gt1
    rwa [Real.rpow_one] at h
  have hyge : x ^ alpha ≤ y := by
    rcases hy with h | h
    · rw [h]
    · rw [h]; exact Real.rpow_le_rpow_of_exponent_le hx1.le halpha_le2
  have hNbig : ((⌊x⌋₊ : ℕ) : ℝ) < (N : ℝ) := by
    have h1 : x ^ alpha ≤ y * Real.exp s :=
      calc x ^ alpha = x ^ alpha * 1 := (mul_one _).symm
        _ ≤ y * Real.exp s := mul_le_mul hyge (Real.one_le_exp hspos.le) (by norm_num) hy0.le
    linarith only [hIntLo, hxα_gt, h1, hxfloor_le]
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h
    · exfalso; rw [h0] at hTmem
      simp only [Function.iterate_zero, id] at hTmem
      have : (N : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hTmem
      linarith only [hNbig, this]
    · exact h
  -- STEP (iii): T ≤ ν
  obtain ⟨_, hUpν⟩ := syr_iterate_good_bracket' x N ν ν hodd hgood (le_refl _)
  rw [hLval] at hUpν
  have hmainν_half : (3 / 4 : ℝ) ^ ν * (N : ℝ) * 2 ^ L ≤ x / 2 := by
    have hlog : Real.log ((3 / 4 : ℝ) ^ ν * (N : ℝ) * 2 ^ L) ≤ Real.log (x / 2) := by
      rw [hlogexp ν L, hlog34, Real.log_div hxpos.ne' (by norm_num : (2:ℝ) ≠ 0), ← hℓdef]
      linarith only [hνg, hlogN_ub, hMargIII]
    exact (Real.log_le_log_iff
      (mul_pos (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^ν) hNRpos) (by positivity : (0:ℝ) < (2:ℝ)^L))
      (by linarith only [hxpos] : (0:ℝ) < x/2)).mp hlog
  have hν_final : (syr^[ν] N : ℝ) ≤ x := le_trans hUpν (by linarith only [hmainν_half, h3ν])
  have hTν : T ≤ ν := by
    rw [hTdef]; exact Nat.sInf_le (Nat.le_floor hν_final)
  -- STEP (i): IyLo ≤ T
  have hIyLo : IyLo x y ≤ (T : ℝ) := by
    obtain ⟨hLoT, _⟩ := syr_iterate_good_bracket' x N ν T hodd hgood hTν
    rw [hLval] at hLoT
    have hle : (3 / 4 : ℝ) ^ T * (N : ℝ) * 2 ^ (-L) ≤ x := le_trans hLoT hTmemR
    have hlogle : (T : ℝ) * Real.log (3 / 4) + Real.log (N : ℝ) + (-L) * Real.log 2 ≤ ℓ := by
      rw [← hlogexp T (-L), hℓdef]
      exact Real.log_le_log
        (mul_pos (mul_pos (by positivity : (0:ℝ) < (3/4:ℝ)^T) hNRpos) (by positivity : (0:ℝ) < (2:ℝ)^(-L))) hle
    rw [hlog34] at hlogle
    have hTg : Real.log (N : ℝ) - L * Real.log 2 - ℓ ≤ (T : ℝ) * Real.log (4 / 3) := by
      nlinarith only [hlogle]
    have hkey : Real.log y - ℓ + s * Real.log (4 / 3) ≤ (T : ℝ) * Real.log (4 / 3) := by
      linarith only [hTg, hlogNlo, hMargI]
    rw [IyLo, hsval, Real.log_div hy0.ne' hxpos.ne', ← hℓdef, ← hLYdef,
      div_add' _ _ _ hg_pos.ne', div_le_iff₀ hg_pos]
    linarith only [hkey]
  -- STEP (ii): T ≤ IyHi
  have hIyHi : (T : ℝ) ≤ IyHi x y := by
    obtain ⟨_, hUpTm⟩ := syr_iterate_good_bracket' x N ν (T - 1) hodd hgood (by omega : T - 1 ≤ ν)
    rw [hLval] at hUpTm
    have hnm : ¬ (syr^[T - 1] N ≤ ⌊x⌋₊) := by
      intro hle
      have hh : passTime ⌊x⌋₊ N ≤ T - 1 := Nat.sInf_le hle
      rw [← hTdef] at hh; omega
    have hprevnat : ⌊x⌋₊ < syr^[T - 1] N := Nat.lt_of_not_le hnm
    have hprevR : x < (syr^[T - 1] N : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (syr^[T - 1] N : ℝ) := by exact_mod_cast hprevnat
      linarith only [h1, h2]
    have h3Tm : (3 : ℝ) ^ (T - 1) ≤ x / 2 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by omega : T - 1 ≤ ν)) h3ν
    have hmain'half : x / 2 < (3 / 4 : ℝ) ^ (T - 1) * (N : ℝ) * 2 ^ L := by
      linarith only [hprevR, hUpTm, h3Tm]
    have hloglt : Real.log (x / 2)
        < (T : ℝ) * Real.log (3 / 4) - Real.log (3 / 4) + Real.log (N : ℝ) + L * Real.log 2 := by
      have h := Real.log_lt_log (by linarith only [hxpos] : (0:ℝ) < x/2) hmain'half
      rw [hlogexp (T - 1) L] at h
      rw [Nat.cast_sub hT1, Nat.cast_one] at h
      nlinarith only [h]
    rw [Real.log_div hxpos.ne' (by norm_num : (2:ℝ) ≠ 0), ← hℓdef, hlog34] at hloglt
    have hkey2 : (T : ℝ) * Real.log (4 / 3) ≤ alpha * Real.log y - ℓ - s * Real.log (4 / 3) := by
      nlinarith only [hloglt, hlogNhi, hMargII]
    rw [IyHi, hsval, Real.log_div (Real.rpow_pos_of_pos hy0 alpha).ne' hxpos.ne',
      Real.log_rpow hy0, ← hℓdef, ← hLYdef, le_sub_iff_add_le, le_div_iff₀ hg_pos]
    nlinarith only [hkey2]
  -- CONCLUDE: T ∈ Iy x y, contradicting hTnotIy
  have hTin : T ∈ Iy x y :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [← hνdef]; omega), hIyLo, hIyHi⟩
  exact hTnotIy hTin

open Classical in

theorem logUnifOdd_expect_indicator_eq {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) (S : Set ℕ) :
    (logUnifOdd lo hi).expect (Set.indicator S 1)
      = (∑ N ∈ (logWindow lo hi).filter (fun N => N ∈ S), (N : ℝ)⁻¹) / windowMass lo hi := by
  classical
  -- every window element is a nonzero natural (odd), so `(N:ℝ≥0∞)⁻¹ ≠ ⊤`
  have hne : ∀ N ∈ logWindow lo hi, (N : ℝ≥0∞) ≠ 0 := by
    intro N hN
    simp only [logWindow, Finset.mem_filter] at hN
    have : N % 2 = 1 := hN.2.1
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  -- `D.toReal = windowMass`
  have hD : (∑ M ∈ logWindow lo hi, (M : ℝ≥0∞)⁻¹).toReal = windowMass lo hi := by
    rw [ENNReal.toReal_sum (fun M hM => ENNReal.inv_ne_top.mpr (hne M hM))]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  -- reduce the `tsum` to the finite window
  unfold PMF.expect
  rw [tsum_eq_sum (s := logWindow lo hi) (fun N hN => by
    rw [logUnifOdd_apply_of_nonempty h, ite_eq_right hN, ENNReal.toReal_zero, zero_mul])]
  rw [Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hPN : ((logUnifOdd lo hi) N).toReal = (N : ℝ)⁻¹ / windowMass lo hi := by
    rw [logUnifOdd_apply_of_nonempty h, ite_eq_left hN, ENNReal.toReal_div, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hD]
  rw [hPN, Set.indicator_apply]
  by_cases hS : N ∈ S <;> simp [hS]

theorem windowMass_ge_clog_at :
    ∀ x : ℝ, (2:ℝ) ^ (2000:ℝ) ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (1 / 10000 : ℝ) * Real.log x ≤ windowMass y (y ^ alpha) := by
  intro x hx y hy
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := hx
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  -- basic size facts (mirrors intTest_D_lower)
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  -- `log y ≥ α·log x`
  have hlogx0 : (0:ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hlogy_ge : alpha * Real.log x ≤ Real.log y := by
    rcases hyset with h | h
    · rw [h, Real.log_rpow hx0]
    · rw [h, Real.log_rpow hx0]
      have hmul : alpha * Real.log x ≤ alpha ^ 2 * Real.log x :=
        mul_le_mul_of_nonneg_right (by unfold alpha; nlinarith) hlogx0
      linarith
  have hlogxbig : (1000:ℝ) ≤ Real.log x := by
    have h1 : Real.log ((2:ℝ) ^ (2000:ℝ)) ≤ Real.log x := Real.log_le_log (by positivity) hx2000
    rw [Real.log_rpow (by norm_num)] at h1
    have hl2 : (0.6931:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith [h1, hl2]
  -- make `y^α` opaque (linarith chokes on the decimal-rpow atom)
  obtain ⟨Yα, hYα⟩ : ∃ Y : ℝ, y ^ alpha = Y := ⟨y ^ alpha, rfl⟩
  rw [hYα] at h2y ⊢
  have hyα0 : (0:ℝ) ≤ Yα := by linarith only [h2y, hy8]
  have hyαpos : (0:ℝ) < Yα := by linarith only [h2y, hy8]
  have hlogYα : Real.log Yα = alpha * Real.log y := by rw [← hYα, Real.log_rpow hy0]
  -- ===== AP decomposition of the window (mirrors intTest_D_lower) =====
  set ylo : ℕ := ⌈y⌉₊ with hylodef
  set yhi : ℕ := ⌊Yα⌋₊ with hyhidef
  have hylo_ge : y ≤ (ylo : ℝ) := Nat.le_ceil y
  have hylo_lt : (ylo : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hyhi_le : (yhi : ℝ) ≤ Yα := Nat.floor_le hyα0
  have hyhi_gt : Yα - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one Yα]
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < y + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hay : y ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  have haleyα : (a : ℝ) < Yα := by linarith only [haR, h2y, hy8]
  have ha_yhi : a ≤ yhi := by rw [hyhidef]; exact Nat.le_floor haleyα.le
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
  have hFeq : logWindow y Yα = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNy, hNyα⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNy
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNyα
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ ⌊Yα⌋₊ := hle_yhi
        have h2 : ⌊Yα⌋₊ ≤ ⌈Yα⌉₊ := Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hay, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  have hWM : windowMass y Yα = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
    rw [windowMass, hFeq, Finset.sum_image hinj]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf
  -- ===== harmonic integral test on the AP =====
  have ha0R : (0:ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hharm := harmonic_ap_integral_bound ha0R (by norm_num : (0:ℝ) < 2) count
  -- `a + 2·count ≥ yhi + 1 > Yα`
  have hcountnat : yhi + 1 ≤ a + 2 * count := by omega
  have hac : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hcountnat
  have hA2C_gt : Yα < (a : ℝ) + 2 * (count : ℝ) := by linarith only [hac, hyhi_gt]
  have hA2C_pos : (0:ℝ) < (a : ℝ) + 2 * (count : ℝ) := lt_trans hyαpos hA2C_gt
  -- lower-bound the log argument: `(a+2count)/a ≥ Yα/(y+3)`
  have hlog_lb : Real.log ((a : ℝ) + 2 * (count : ℝ)) - Real.log (a : ℝ)
      ≥ (alpha - 1) * Real.log y - 3 / y := by
    have hstep1 : Real.log ((a : ℝ) + 2 * (count : ℝ)) ≥ Real.log Yα :=
      Real.log_le_log hyαpos hA2C_gt.le
    have hstep2 : Real.log (a : ℝ) ≤ Real.log (y + 3) :=
      Real.log_le_log ha0R haR.le
    have hstep3 : Real.log (y + 3) ≤ Real.log y + 3 / y := by
      have hfac : y + 3 = y * (1 + 3 / y) := by field_simp
      rw [hfac, Real.log_mul hy0.ne' (by positivity)]
      have hlog1 : Real.log (1 + 3 / y) ≤ 3 / y := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + 3/y by positivity)
        linarith
      linarith
    rw [hlogYα] at hstep1
    linarith [hstep1, hstep2, hstep3]
  -- assemble: `windowMass ≥ ½·logdiff − 1/a`
  have hWMlb : (1/2 : ℝ) * ((alpha - 1) * Real.log y - 3 / y) - (a:ℝ)⁻¹ ≤ windowMass y Yα := by
    rw [hWM]
    have h := (abs_le.mp hharm).1
    have hlogdiv : Real.log (((a:ℝ) + 2 * (count:ℝ)) / (a:ℝ))
        = Real.log ((a:ℝ) + 2 * (count:ℝ)) - Real.log (a:ℝ) :=
      Real.log_div hA2C_pos.ne' ha0R.ne'
    rw [hlogdiv] at h
    -- h : -(a⁻¹) ≤ (∑ …) − 2⁻¹·(log(a+2c) − log a)
    nlinarith [h, hlog_lb]
  -- close: `windowMass ≥ ½(α−1)log y − 5/(2y) ≥ (1/10000)·log x`
  have hyinv : y⁻¹ ≤ (8:ℝ)⁻¹ := inv_anti₀ (by norm_num) hy8
  have hainv2 : (a:ℝ)⁻¹ ≤ y⁻¹ := inv_anti₀ hy0 hay
  have hfinal : (1:ℝ) / 10000 * Real.log x
      ≤ (1/2 : ℝ) * ((alpha - 1) * Real.log y - 3 / y) - (a:ℝ)⁻¹ := by
    have h_ly : (1.001:ℝ) * Real.log x ≤ Real.log y := by
      have := hlogy_ge; unfold alpha at this; exact this
    have ha1 : alpha - 1 = (0.001:ℝ) := by unfold alpha; norm_num
    have hb2 : (a:ℝ)⁻¹ ≤ (8:ℝ)⁻¹ := le_trans hainv2 hyinv
    have hb1 : (3:ℝ) / y ≤ 3 / 8 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nlinarith [hyinv]
    rw [ha1]
    nlinarith [h_ly, hlogxbig, hb1, hb2]
  calc (1:ℝ) / 10000 * Real.log x
      ≤ (1/2 : ℝ) * ((alpha - 1) * Real.log y - 3 / y) - (a:ℝ)⁻¹ := hfinal
    _ ≤ windowMass y Yα := hWMlb

theorem logWindow_odd_ap {lo hi : ℝ} (hlo0 : 0 < lo) (hne : (logWindow lo hi).Nonempty) :
    ∃ (a count : ℕ), 0 < count ∧ lo ≤ (a : ℝ) ∧ (a : ℝ) < lo + 3 ∧
      hi < (a : ℝ) + 2 * (count : ℝ) ∧ (a : ℝ) + 2 * (count : ℝ) ≤ hi + 2 ∧
      logWindow lo hi = (Finset.range count).image (fun i => a + 2 * i) := by
  have hhi0 : (0:ℝ) < hi := by
    obtain ⟨N, hN⟩ := hne
    simp only [logWindow, Finset.mem_filter] at hN
    exact lt_of_lt_of_le hlo0 (le_trans hN.2.2.1 hN.2.2.2)
  set ylo : ℕ := ⌈lo⌉₊ with hylodef
  set yhi : ℕ := ⌊hi⌋₊ with hyhidef
  have hylo_ge : lo ≤ (ylo : ℝ) := Nat.le_ceil lo
  have hylo_lt : (ylo : ℝ) < lo + 1 := Nat.ceil_lt_add_one hlo0.le
  have hyhi_le : (yhi : ℝ) ≤ hi := Nat.floor_le hhi0.le
  have hyhi_gt : hi - 1 < (yhi : ℝ) := by linarith [Nat.lt_floor_add_one hi]
  have hex : ∃ N, ylo ≤ N ∧ N % 2 = 1 := ⟨2 * ylo + 1, by omega, by omega⟩
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, haodd⟩ : ylo ≤ a ∧ a % 2 = 1 := Nat.find_spec hex
  have ha_lt : a < ylo + 2 := by
    by_contra hcon
    push Not at hcon
    exact Nat.find_min hex (show a - 2 < a by omega) ⟨by omega, by omega⟩
  have haR : (a : ℝ) < lo + 3 := by
    have h1 : (a : ℝ) < (ylo : ℝ) + 2 := by exact_mod_cast ha_lt
    linarith [hylo_lt]
  have hloa : lo ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  -- nonempty ⟹ `a ≤ yhi`
  obtain ⟨N₀, hN₀⟩ := hne
  simp only [logWindow, Finset.mem_filter, Finset.mem_range] at hN₀
  have hN₀ylo : ylo ≤ N₀ := by rw [hylodef]; exact Nat.ceil_le.mpr hN₀.2.2.1
  have haN₀ : a ≤ N₀ := Nat.find_min' hex ⟨hN₀ylo, hN₀.2.1⟩
  have hN₀yhi : N₀ ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hN₀.2.2.2
  have ha_yhi : a ≤ yhi := le_trans haN₀ hN₀yhi
  set count : ℕ := (yhi - a) / 2 + 1 with hcountdef
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
  have hFeq : logWindow lo hi = (Finset.range count).image (fun i => a + 2 * i) := by
    ext N
    simp only [Finset.mem_image, Finset.mem_range, logWindow, Finset.mem_filter,
      Nat.lt_add_one_iff]
    constructor
    · rintro ⟨_, hNodd, hNlo, hNhi⟩
      have hNylo : ylo ≤ N := by rw [hylodef]; exact Nat.ceil_le.mpr hNlo
      have hNyhi : N ≤ yhi := by rw [hyhidef]; exact Nat.le_floor hNhi
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNodd⟩
      refine ⟨(N - a) / 2, ?_, ?_⟩
      · have : (N - a) / 2 ≤ (yhi - a) / 2 := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · omega
    · rintro ⟨i, hi_lt, rfl⟩
      have hle_yhi : a + 2 * i ≤ yhi := by
        have hile : i ≤ (yhi - a) / 2 := by omega
        have hmul : 2 * i ≤ yhi - a := by
          calc 2 * i ≤ 2 * ((yhi - a) / 2) := by omega
            _ ≤ yhi - a := by omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : a + 2 * i ≤ yhi := hle_yhi
        have h2 : yhi ≤ ⌈hi⌉₊ := by rw [hyhidef]; exact Nat.floor_le_ceil _
        omega
      · omega
      · push_cast
        have h0 : (0:ℝ) ≤ 2 * (i : ℝ) := by positivity
        linarith [hloa, h0]
      · have hle2 : (a + 2 * i : ℕ) ≤ yhi := hle_yhi
        have hcst : ((a + 2 * i : ℕ) : ℝ) ≤ (yhi : ℝ) := by exact_mod_cast hle2
        linarith [hyhi_le, hcst]
  refine ⟨a, count, by omega, hloa, haR, ?_, ?_, hFeq⟩
  · -- `hi < a + 2·count`
    have hcountnat : yhi + 1 ≤ a + 2 * count := by omega
    have hac : (yhi : ℝ) + 1 ≤ (a : ℝ) + 2 * (count : ℝ) := by exact_mod_cast hcountnat
    linarith only [hac, hyhi_gt]
  · -- `a + 2·count ≤ hi + 2`
    have hcountnat : a + 2 * count ≤ yhi + 2 := by omega
    have hac : (a : ℝ) + 2 * (count : ℝ) ≤ (yhi : ℝ) + 2 := by exact_mod_cast hcountnat
    linarith only [hac, hyhi_le]

/-- **Window mass as an AP reciprocal sum** — glue for the integral test.  In the nonempty case
`windowMass lo hi = ∑_{i<count} 1/(a+2i)` for the AP data of `logWindow_odd_ap`. -/
theorem windowMass_eq_ap_sum {lo hi : ℝ} {a count : ℕ}
    (hFeq : logWindow lo hi = (Finset.range count).image (fun i => a + 2 * i))
    (hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count, a + 2 * i = a + 2 * j → i = j) :
    windowMass lo hi = ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by
  rw [windowMass, hFeq, Finset.sum_image hinj]
  apply Finset.sum_congr rfl; intro i _; push_cast; ring_nf

theorem windowMass_le_half_log {lo hi : ℝ} (hlo1 : 1 ≤ lo) (hlohi : lo ≤ hi) :
    windowMass lo hi ≤ (1/2) * Real.log (hi / lo) + 2 / lo := by
  have hlo0 : (0:ℝ) < lo := lt_of_lt_of_le one_pos hlo1
  have hhi0 : (0:ℝ) < hi := lt_of_lt_of_le hlo0 hlohi
  have hlogpos : (0:ℝ) ≤ Real.log (hi / lo) :=
    Real.log_nonneg (by rw [le_div_iff₀ hlo0]; linarith)
  by_cases hne : (logWindow lo hi).Nonempty
  · obtain ⟨a, count, hcount0, hloa, haR, hHiLt, hHiLe, hFeq⟩ := logWindow_odd_ap hlo0 hne
    have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
        a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
    have ha0R : (0:ℝ) < (a : ℝ) := lt_of_lt_of_le hlo0 hloa
    have hA2C_pos : (0:ℝ) < (a : ℝ) + 2 * (count : ℝ) := by positivity
    rw [windowMass_eq_ap_sum hFeq hinj]
    have hharm := (abs_le.mp (harmonic_ap_integral_bound ha0R (by norm_num : (0:ℝ) < 2) count)).2
    have hlogdiv : Real.log (((a:ℝ) + 2 * (count:ℝ)) / (a:ℝ))
        = Real.log ((a:ℝ) + 2 * (count:ℝ)) - Real.log (a:ℝ) := Real.log_div hA2C_pos.ne' ha0R.ne'
    -- `log((a+2count)/a) ≤ log(hi/lo) + 2/lo`
    have hlogub : Real.log (((a:ℝ) + 2 * (count:ℝ)) / (a:ℝ)) ≤ Real.log (hi / lo) + 2 / lo := by
      have hnum : Real.log ((a:ℝ) + 2 * (count:ℝ)) ≤ Real.log (hi + 2) :=
        Real.log_le_log hA2C_pos hHiLe
      have hden : Real.log lo ≤ Real.log (a:ℝ) := Real.log_le_log hlo0 hloa
      have hsplit : Real.log (hi + 2) ≤ Real.log hi + 2 / lo := by
        have hfac : hi + 2 = hi * (1 + 2 / hi) := by field_simp
        rw [hfac, Real.log_mul hhi0.ne' (by positivity)]
        have h1 : Real.log (1 + 2 / hi) ≤ 2 / hi :=
          le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by simp)
        have h2 : (2:ℝ) / hi ≤ 2 / lo := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hlo0 hlohi) (by norm_num)
        linarith
      rw [hlogdiv, Real.log_div hhi0.ne' hlo0.ne']
      linarith [hnum, hden, hsplit]
    have hainv : (a:ℝ)⁻¹ ≤ (1/2) * (2 / lo) := by
      rw [show (1/2:ℝ) * (2 / lo) = 1 / lo from by ring, one_div]; exact inv_anti₀ hlo0 hloa
    -- `∑ ≤ 2⁻¹·log((a+2count)/a) + a⁻¹ ≤ ½(log(hi/lo)+2/lo) + ½·(2/lo)`
    nlinarith [hharm, hlogub, hainv]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [windowMass, hne, Finset.sum_empty]
    positivity

/-- Membership in `logWindow` is exactly: odd, and in `[lo, hi]` (the range bound is implied). -/
theorem mem_logWindow_iff {lo hi : ℝ} {N : ℕ} :
    N ∈ logWindow lo hi ↔ N % 2 = 1 ∧ lo ≤ (N : ℝ) ∧ (N : ℝ) ≤ hi := by
  simp only [logWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3⟩
    have hle : (N : ℝ) ≤ (⌈hi⌉₊ : ℝ) := le_trans h3 (Nat.le_ceil hi)
    have : N ≤ ⌈hi⌉₊ := by exact_mod_cast hle
    omega

noncomputable def c_edgeMass : ℝ := 1/5

theorem c_edgeMass_pos : 0 < c_edgeMass := by norm_num [c_edgeMass]

noncomputable def C_edgeMass : ℝ := 2 / (1 / 10000)

theorem C_edgeMass_pos : 0 < C_edgeMass := by unfold C_edgeMass; norm_num

/-- The `passtime_edge_mass` cutoff (X-chase): witness copied verbatim from the `_atC`
proof (`xn := X_windowBase`, the `logWindow_nonempty_atX` cutoff). -/
noncomputable def X_edgeMass : ℝ :=
  max (max ((2:ℝ) ^ (2000:ℝ)) X_windowBase) ((2:ℝ) ^ (2000:ℝ))

/-- Universal-cutoff form of `passtime_edge_mass_atC` (X-chase). -/
theorem passtime_edge_mass_atCX :
    ∀ x : ℝ, X_edgeMass ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator (Edge x y) 1)
          ≤ C_edgeMass * (Real.log x) ^ (-c_edgeMass) := by
  classical
  have hnon := logWindow_nonempty_atX
  have hDlb := windowMass_ge_clog_at
  set cD : ℝ := (1 / 10000 : ℝ) with hcDdef
  have hcD : 0 < cD := by rw [hcDdef]; norm_num
  set xD : ℝ := (2:ℝ) ^ (2000:ℝ) with hxDdef
  set xn : ℝ := X_windowBase with hxndef
  rw [show c_edgeMass = 1/5 from rfl, show C_edgeMass = 2/cD from rfl]
  rw [show X_edgeMass = max (max ((2:ℝ) ^ (2000:ℝ)) xn) xD from rfl]
  intro x hx y hy
  have hx2000 : (2:ℝ) ^ (2000:ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxn : xn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxD : xD ≤ x := le_trans (le_max_right _ _) hx
  have hyset : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  obtain ⟨hMy, h2y⟩ := window_arith hx2000 hyset
  have hx1 : (1:ℝ) ≤ x := by
    refine le_trans ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hxy : x ≤ y := by
    rcases hyset with h | h <;> rw [h] <;>
      · nth_rewrite 1 [show x = x ^ (1:ℝ) from (Real.rpow_one x).symm]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by unfold alpha; norm_num)
  have hy8 : (8:ℝ) ≤ y := by
    refine le_trans ?_ (le_trans hx2000 hxy)
    have h1 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (2000:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h2] at h1; exact h1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by norm_num) hy8
  have hy1 : (1:ℝ) ≤ y := le_trans (by norm_num) hy8
  have h1ltx : (1:ℝ) < x := by
    refine lt_of_lt_of_le ?_ hx2000
    rw [show (1:ℝ) = (2:ℝ) ^ (0:ℝ) from (Real.rpow_zero 2).symm]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hlogxpos : (0:ℝ) < Real.log x := Real.log_pos h1ltx
  have hlogx1386 : (1386:ℝ) ≤ Real.log x := by
    have h1 : Real.log ((2:ℝ) ^ (2000:ℝ)) ≤ Real.log x := Real.log_le_log (by positivity) hx2000
    rw [Real.log_rpow (by norm_num)] at h1
    have hl2 : (0.6931:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    nlinarith [h1, hl2]
  have hyαy : y ≤ y ^ alpha := by
    nth_rewrite 1 [← Real.rpow_one y]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by unfold alpha; norm_num)
  have hyα0 : (0:ℝ) < y ^ alpha := Real.rpow_pos_of_pos hy0 alpha
  -- edge half-width facts (`sEdge x = log^{0.8} x`)
  have hs0 : (0:ℝ) ≤ sEdge x := by unfold sEdge; positivity
  have hexps_pos : (0:ℝ) < Real.exp (sEdge x) := Real.exp_pos _
  have hexps1 : (1:ℝ) ≤ Real.exp (sEdge x) := Real.one_le_exp_iff.mpr hs0
  have hs_half : sEdge x ≤ (1/2) * Real.log x := by
    unfold sEdge
    have hsplit : Real.log x ^ (-(0.2):ℝ) * Real.log x = Real.log x ^ (0.8:ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add hlogxpos]; norm_num
    have hlog02ge2 : (2:ℝ) ≤ Real.log x ^ (0.2:ℝ) := by
      have h32 : ((32:ℝ))^(0.2:ℝ) = 2 := by
        rw [show (32:ℝ) = (2:ℝ) ^ (5:ℕ) by norm_num, ← Real.rpow_natCast (2:ℝ) 5,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
          show ((5:ℕ):ℝ) * (0.2:ℝ) = 1 by norm_num, Real.rpow_one]
      calc (2:ℝ) = (32:ℝ) ^ (0.2:ℝ) := h32.symm
        _ ≤ Real.log x ^ (0.2:ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by linarith [hlogx1386]) (by norm_num)
    have hneg02 : Real.log x ^ (-(0.2):ℝ) ≤ 1/2 := by
      rw [Real.rpow_neg hlogxpos.le, show (1/2:ℝ) = (2:ℝ)⁻¹ from by norm_num]
      exact inv_anti₀ (by norm_num) hlog02ge2
    calc Real.log x ^ (0.8:ℝ) = Real.log x ^ (-(0.2):ℝ) * Real.log x := hsplit.symm
      _ ≤ (1/2) * Real.log x := mul_le_mul_of_nonneg_right hneg02 hlogxpos.le
  -- `2·exp(sEdge x) ≤ y^α` (so the upper edge slab lies above `1`)
  have hlog2half : Real.log 2 ≤ (1/2) * Real.log x := by
    have h := Real.log_two_lt_d9; nlinarith [hlogx1386, h]
  have h2expx : (2:ℝ) * Real.exp (sEdge x) ≤ x := by
    calc (2:ℝ) * Real.exp (sEdge x)
        = Real.exp (Real.log 2) * Real.exp (sEdge x) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + sEdge x) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith [hs_half, hlog2half])
      _ = x := Real.exp_log hx0
  have h2exp : (2:ℝ) * Real.exp (sEdge x) ≤ y ^ alpha := le_trans h2expx (le_trans hxy hyαy)
  have hyαexp_pos : (0:ℝ) < y ^ alpha * Real.exp (-sEdge x) := mul_pos hyα0 (Real.exp_pos _)
  have h2SU : (2:ℝ) ≤ y ^ alpha * Real.exp (-sEdge x) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexps_pos]; exact h2exp
  -- slab masses via the integral-test upper bound
  have hSL : windowMass y (y * Real.exp (sEdge x)) ≤ (1/2) * sEdge x + 2 / y := by
    have hle := windowMass_le_half_log hy1 (le_mul_of_one_le_right hy0.le hexps1)
    rwa [show y * Real.exp (sEdge x) / y = Real.exp (sEdge x) from by
      rw [mul_comm, mul_div_assoc, div_self hy0.ne', mul_one], Real.log_exp] at hle
  have hSU : windowMass (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha)
      ≤ (1/2) * sEdge x + 2 / (y ^ alpha * Real.exp (-sEdge x)) := by
    have hlohi : y ^ alpha * Real.exp (-sEdge x) ≤ y ^ alpha := by
      nth_rewrite 2 [← mul_one (y ^ alpha)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hs0])) hyα0.le
    have hle := windowMass_le_half_log (by linarith [h2SU]) hlohi
    have hlogeq : Real.log (y ^ alpha / (y ^ alpha * Real.exp (-sEdge x))) = sEdge x := by
      rw [Real.log_div hyα0.ne' hyαexp_pos.ne', Real.log_mul hyα0.ne' (Real.exp_ne_zero _),
        Real.log_exp]; ring
    rwa [hlogeq] at hle
  -- `2 ≤ sEdge x`
  have hspos : (2:ℝ) ≤ sEdge x := by
    unfold sEdge
    have h2 : ((2:ℝ) ^ (1.25:ℝ)) ^ (0.8:ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), show (1.25:ℝ) * 0.8 = 1 by norm_num,
        Real.rpow_one]
    have h1 : (2:ℝ) ^ (1.25:ℝ) ≤ Real.log x := by
      have ha : (2:ℝ) ^ (1.25:ℝ) ≤ (2:ℝ) ^ ((4:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_natCast] at ha; norm_num at ha; linarith [hlogx1386]
    calc (2:ℝ) = ((2:ℝ) ^ (1.25:ℝ)) ^ (0.8:ℝ) := h2.symm
      _ ≤ Real.log x ^ (0.8:ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  -- numerator (edge-slab reciprocal sum) ≤ `2·sEdge x`
  have hnum : (∑ N ∈ (logWindow y (y ^ alpha)).filter (fun N => N ∈ Edge x y), (N : ℝ)⁻¹)
      ≤ 2 * sEdge x := by
    have hsub : (logWindow y (y ^ alpha)).filter (fun N => N ∈ Edge x y) ⊆
        logWindow y (y * Real.exp (sEdge x)) ∪
          logWindow (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha) := by
      intro N hN
      rw [Finset.mem_filter] at hN
      obtain ⟨hNW, hNE⟩ := hN
      rw [mem_logWindow_iff] at hNW
      obtain ⟨hodd, hylo, hyhi⟩ := hNW
      simp only [Edge, Set.mem_ofPred_eq] at hNE
      rw [Finset.mem_union, mem_logWindow_iff, mem_logWindow_iff]
      rcases hNE with hE | hE
      · exact Or.inl ⟨hodd, hylo, hE⟩
      · exact Or.inr ⟨hodd, hE, hyhi⟩
    have hunion : (∑ N ∈ (logWindow y (y ^ alpha)).filter (fun N => N ∈ Edge x y), (N : ℝ)⁻¹)
        ≤ windowMass y (y * Real.exp (sEdge x))
          + windowMass (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha) := by
      calc (∑ N ∈ (logWindow y (y ^ alpha)).filter (fun N => N ∈ Edge x y), (N : ℝ)⁻¹)
          ≤ ∑ N ∈ logWindow y (y * Real.exp (sEdge x)) ∪
              logWindow (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha), (N : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun N _ _ => by positivity)
        _ ≤ (∑ N ∈ logWindow y (y * Real.exp (sEdge x)), (N : ℝ)⁻¹)
              + ∑ N ∈ logWindow (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha), (N : ℝ)⁻¹ := by
            rw [← Finset.sum_union_inter]
            exact le_add_of_nonneg_right (Finset.sum_nonneg (fun N _ => by positivity))
        _ = windowMass y (y * Real.exp (sEdge x))
              + windowMass (y ^ alpha * Real.exp (-sEdge x)) (y ^ alpha) := rfl
    have hb1 : (2:ℝ) / y ≤ 1 := (div_le_one hy0).mpr (show (2:ℝ) ≤ y by linarith only [hy8])
    have hb2 : (2:ℝ) / (y ^ alpha * Real.exp (-sEdge x)) ≤ 1 := (div_le_one hyαexp_pos).mpr h2SU
    linarith only [hunion, hSL, hSU, hb1, hb2, hspos]
  -- reduce the expectation to the ratio and close by dividing by `windowMass`
  rw [logUnifOdd_expect_indicator_eq (hnon x hxn y hy) (Edge x y)]
  have hWMpos : (0:ℝ) < windowMass y (y ^ alpha) :=
    lt_of_lt_of_le (by positivity) (hDlb x hxD y hy)
  rw [div_le_iff₀ hWMpos]
  have hLmul : Real.log x ^ (-(1/5):ℝ) * Real.log x = Real.log x ^ (0.8:ℝ) := by
    nth_rewrite 2 [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_add hlogxpos]; norm_num
  have hErpow : 2 / cD * Real.log x ^ (-(1/5):ℝ) * (cD * Real.log x)
      = 2 * Real.log x ^ (0.8:ℝ) := by
    rw [show 2 / cD * Real.log x ^ (-(1/5):ℝ) * (cD * Real.log x)
        = (cD / cD) * (2 * (Real.log x ^ (-(1/5):ℝ) * Real.log x)) from by ring,
      div_self (ne_of_gt hcD), one_mul, hLmul]
  calc (∑ N ∈ (logWindow y (y ^ alpha)).filter (fun N => N ∈ Edge x y), (N : ℝ)⁻¹)
      ≤ 2 * sEdge x := hnum
    _ = 2 * Real.log x ^ (0.8:ℝ) := rfl
    _ = 2 / cD * Real.log x ^ (-(1/5):ℝ) * (cD * Real.log x) := hErpow.symm
    _ ≤ 2 / cD * Real.log x ^ (-(1/5):ℝ) * windowMass y (y ^ alpha) :=
        mul_le_mul_of_nonneg_left (hDlb x hxD y hy) (by positivity)

noncomputable def c_passtimeInner : ℝ := min c_goodTupleDev c_edgeMass

theorem c_passtimeInner_pos : 0 < c_passtimeInner :=
  lt_min c_goodTupleDev_pos c_edgeMass_pos

noncomputable def C_passtimeInner : ℝ := C_goodTupleDev + C_edgeMass

theorem C_passtimeInner_pos : 0 < C_passtimeInner :=
  add_pos C_goodTupleDev_pos C_edgeMass_pos

/-- The `passtime_window_inner` cutoff (X-chase): witness copied verbatim from the `_atC`
proof at the explicit upstream names. -/
noncomputable def X_passtimeInner : ℝ :=
  max (max (max X_goodTupleWhp X_edgeMass) X_edgeOfGood) (Real.exp 1)

/-- Universal-cutoff form of `passtime_window_inner_atC` (X-chase). -/
theorem passtime_window_inner_atCX :
    ∀ x : ℝ, X_passtimeInner ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1)
          ≤ C_passtimeInner * (Real.log x) ^ (-c_passtimeInner) := by
  classical
  have hgoodwhp := approx_good_tuple_whp_atCX
  have hmass := passtime_edge_mass_atCX
  have hx3one := passtime_edge_of_good_atX.1
  have hincl := passtime_edge_of_good_atX.2
  set x1 : ℝ := X_goodTupleWhp with hx1def
  set x2 : ℝ := X_edgeMass with hx2def
  set x3 : ℝ := X_edgeOfGood with hx3def
  set C1 : ℝ := C_goodTupleDev with hC1def
  set C2 : ℝ := C_edgeMass with hC2def
  have hC1 : 0 < C1 := C_goodTupleDev_pos
  have hC2 : 0 < C2 := C_edgeMass_pos
  set c1 : ℝ := c_goodTupleDev with hc1def
  set c2 : ℝ := c_edgeMass with hc2def
  have hc1 : 0 < c1 := c_goodTupleDev_pos
  have hc2 : 0 < c2 := c_edgeMass_pos
  rw [show c_passtimeInner = min c1 c2 from rfl,
    show C_passtimeInner = C1 + C2 from rfl,
    show X_passtimeInner = max (max (max x1 x2) x3) (Real.exp 1) from rfl]
  intro x hx y hy
  have hx1 : x1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hxe
  -- `1 ≤ y^α` (log-uniform support needs the upper endpoint `≥ 1`)
  have hx1le : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxe
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := by
    have hy1 : (1 : ℝ) ≤ y := by
      rcases hy with h | h <;> rw [h] <;>
        · rw [show (1 : ℝ) = (1 : ℝ) ^ (_ : ℝ) from (Real.one_rpow _).symm]
          exact Real.rpow_le_rpow (by norm_num) hx1le (by unfold alpha; positivity)
    rw [show (1 : ℝ) = (1 : ℝ) ^ alpha from (Real.one_rpow _).symm]
    exact Real.rpow_le_rpow (by norm_num) hy1 (by unfold alpha; positivity)
  set P := logUnifOdd y (y ^ alpha) with hPdef
  -- the even set carries no `logUnifOdd`-mass
  have heven0 : P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) = 0 := by
    have hzero : ∀ a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) a = 0 := by
      intro a
      by_cases ha : P a = 0
      · rw [ha]; simp
      · have hmem : a ∈ P.support := ha
        have hodd : a % 2 = 1 := (logUnifOdd_support_le hyα1 hmem).1
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_not]; exact hodd)]; ring
    show ∑' a, (P a).toReal * Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 a = 0
    simp_rw [hzero]; exact tsum_zero
  -- the "bad" set: not a good tuple, or in the edge window
  set Sgood : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} with hSgood
  set T : Set ℕ := {N | N ∈ Sgood ∨ N ∈ Edge x y} with hT
  -- pointwise: the target event is dominated by `¬odd ∪ T`
  have hpwUT : ∀ N, Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} (1 : ℕ → ℝ) N
      ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1 N + Set.indicator T 1 N := by
    intro N
    have h0odd : (0 : ℝ) ≤ Set.indicator {N : ℕ | ¬ (N % 2 = 1)} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h0T : (0 : ℝ) ≤ Set.indicator T (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hU : N ∈ {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y}
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      by_cases hodd : N % 2 = 1
      · have hNT : N ∈ T := by
          by_cases hg : goodTuple x (nZero x) (valVec N (nZero x))
          · exact Or.inr (hincl x hx3 y hy N hodd hg hU.1 hU.2)
          · exact Or.inl hg
        rw [Set.indicator_of_mem hNT, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N : ℕ | ¬ (N % 2 = 1)} from hodd), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hU]; linarith
  -- pointwise: `T` is dominated by `¬good ∪ Edge`
  have hpwT : ∀ N, Set.indicator T (1 : ℕ → ℝ) N
      ≤ Set.indicator Sgood 1 N + Set.indicator (Edge x y) 1 N := by
    intro N
    have h0g : (0 : ℝ) ≤ Set.indicator Sgood (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h0e : (0 : ℝ) ≤ Set.indicator (Edge x y) (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hNT : N ∈ T
    · rw [Set.indicator_of_mem hNT, Pi.one_apply]
      rcases hNT with hg | he
      · rw [Set.indicator_of_mem hg, Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem he, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hNT]; linarith
  -- exponent-monotonicity closers
  have hmono1 : C1 * (Real.log x) ^ (-c1) ≤ C1 * (Real.log x) ^ (-(min c1 c2)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by simp [neg_le_neg_iff])) hC1.le
  have hmono2 : C2 * (Real.log x) ^ (-c2) ≤ C2 * (Real.log x) ^ (-(min c1 c2)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by simp [neg_le_neg_iff])) hC2.le
  calc P.expect (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1)
      ≤ P.expect (Set.indicator {N : ℕ | ¬ (N % 2 = 1)} 1) + P.expect (Set.indicator T 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpwUT
    _ = P.expect (Set.indicator T 1) := by rw [heven0]; ring
    _ ≤ P.expect (Set.indicator Sgood 1) + P.expect (Set.indicator (Edge x y) 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpwT
    _ ≤ C1 * (Real.log x) ^ (-c1) + C2 * (Real.log x) ^ (-c2) := by
        have hg := hgoodwhp x hx1 y hy
        have hm := hmass x hx2 y hy
        rw [← hPdef] at hg hm
        exact add_le_add hg hm
    _ ≤ C1 * (Real.log x) ^ (-(min c1 c2)) + C2 * (Real.log x) ^ (-(min c1 c2)) :=
        add_le_add hmono1 hmono2
    _ = (C1 + C2) * (Real.log x) ^ (-(min c1 c2)) := by ring

noncomputable def c_passtimeWindow : ℝ := min c_valSumTail c_passtimeInner

theorem c_passtimeWindow_pos : 0 < c_passtimeWindow :=
  lt_min c_valSumTail_pos c_passtimeInner_pos

noncomputable def C_passtimeWindow : ℝ := C_valSumGeom + C_passtimeInner

theorem C_passtimeWindow_pos : 0 < C_passtimeWindow :=
  add_pos C_valSumGeom_pos C_passtimeInner_pos

/-- The `approx_passtime_window` cutoff (X-chase): witness copied verbatim from the `_atC`
proof at the explicit upstream names. -/
noncomputable def X_passtimeWindow : ℝ :=
  max (max X_firstPassNonescape X_passtimeInner) (Real.exp 1)

/-- Universal-cutoff form of `approx_passtime_window_atC` (X-chase). -/
theorem approx_passtime_window_atCX :
    ∀ x : ℝ, X_passtimeWindow ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect
            (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)
          ≤ C_passtimeWindow * (Real.log x) ^ (-c_passtimeWindow) := by
  have hesc := first_passage_nonescape_atCX
  have hwin := passtime_window_inner_atCX
  set x₁ : ℝ := X_firstPassNonescape with hx₁def
  set x₂ : ℝ := X_passtimeInner with hx₂def
  set C₁ : ℝ := C_valSumGeom with hC1def
  set C₂ : ℝ := C_passtimeInner with hC2def
  have hC₁ : 0 < C₁ := C_valSumGeom_pos
  have hC₂ : 0 < C₂ := C_passtimeInner_pos
  set c₁ : ℝ := c_valSumTail with hc1def
  set c₂ : ℝ := c_passtimeInner with hc2def
  have hc₁ : 0 < c₁ := c_valSumTail_pos
  have hc₂ : 0 < c₂ := c_passtimeInner_pos
  rw [show c_passtimeWindow = min c₁ c₂ from rfl,
    show C_passtimeWindow = C₁ + C₂ from rfl,
    show X_passtimeWindow = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hpw : ∀ N, Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} (1 : ℕ → ℝ) N ≤
      Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1 N +
      Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N | ¬ passes ⌊x⌋₊ N} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      rcases Classical.em (passes ⌊x⌋₊ N) with hp | hp
      · have hq : passTime ⌊x⌋₊ N ∉ Iy x y := fun hq => hN ⟨hp, hq⟩
        have hmemT : N ∈ {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} := ⟨hp, hq⟩
        rw [Set.indicator_of_mem hmemT, Pi.one_apply]; linarith
      · have hmemS : N ∈ {N | ¬ passes ⌊x⌋₊ N} := hp
        rw [Set.indicator_of_mem hmemS, Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hA : x ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    le_trans (escape_to_log hxe hc₁)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂)))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc (logUnifOdd y (y ^ alpha)).expect
          (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)
      ≤ (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          + (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∉ Iy x y} 1) :=
        expect_le_add_of_indicator_le _ _ _ _ hpw
    _ ≤ C₁ * x ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hesc x hx1 y hy) (hwin x hx2 y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

open Classical in
/-- The bridge term for (5.8): the passage-location probability restricted to the good-tuple event
and partitioned by the passage time `T_x(N_y) = n` over the window `I_y` (5.9). -/
noncomputable def firstPassMid (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
        goodTuple x (nZero x) (valVec N (nZero x))} 1)

noncomputable def c_windowReduce : ℝ := min c_goodTupleDev c_passtimeWindow

theorem c_windowReduce_pos : 0 < c_windowReduce :=
  lt_min c_goodTupleDev_pos c_passtimeWindow_pos

noncomputable def C_windowReduce : ℝ := C_goodTupleDev + C_passtimeWindow

theorem C_windowReduce_pos : 0 < C_windowReduce :=
  add_pos C_goodTupleDev_pos C_passtimeWindow_pos

/-- The `first_passage_window_reduce` cutoff (X-chase): witness copied verbatim from the
`_atC` proof at the explicit upstream names. -/
noncomputable def X_windowReduce : ℝ :=
  max (max X_goodTupleWhp X_passtimeWindow) (Real.exp 1)

/-- Universal-cutoff form of `first_passage_window_reduce_atC` (X-chase). -/
theorem first_passage_window_reduce_atCX :
    ∀ x : ℝ, X_windowReduce ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
              - firstPassMid x E y|
            ≤ C_windowReduce * (Real.log x) ^ (-c_windowReduce) := by
  have hgood := approx_good_tuple_whp_atCX
  have hwin := approx_passtime_window_atCX
  set xg : ℝ := X_goodTupleWhp with hxgdef
  set xw : ℝ := X_passtimeWindow with hxwdef
  set Cg : ℝ := C_goodTupleDev with hCgdef
  set Cw : ℝ := C_passtimeWindow with hCwdef
  have hCg : 0 < Cg := C_goodTupleDev_pos
  have hCw : 0 < Cw := C_passtimeWindow_pos
  set cg : ℝ := c_goodTupleDev with hcgdef
  set cw : ℝ := c_passtimeWindow with hcwdef
  have hcg : 0 < cg := c_goodTupleDev_pos
  have hcw : 0 < cw := c_passtimeWindow_pos
  rw [show c_windowReduce = min cg cw from rfl,
    show C_windowReduce = Cg + Cw from rfl,
    show X_windowReduce = max (max xg xw) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hxg : xg ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxw : xw ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  classical
  set P := logUnifOdd y (y ^ alpha) with hP
  -- the big restricted event
  set Sbig : Set ℕ := {N | passTime ⌊x⌋₊ N ∈ Iy x y ∧ passLoc ⌊x⌋₊ N ∈ E ∧
    goodTuple x (nZero x) (valVec N (nZero x))} with hSbig
  have hsum : ∀ (V : Set ℕ), Summable fun a => (P a).toReal * Set.indicator V 1 a := by
    intro V
    have hsumP : Summable fun a => (P a).toReal := ENNReal.summable_toReal P.tsum_coe_ne_top
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) a))
      (fun a => ?_) hsumP
    rw [Set.indicator_apply]; split
    · simp
    · simp
  -- Step 1: firstPassMid = P.expect (ind Sbig)
  have hcollapse : ∀ a, Set.indicator Sbig (1 : ℕ → ℝ) a
      = ∑ n ∈ Iy x y, Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
          goodTuple x (nZero x) (valVec N (nZero x))} 1 a := by
    intro a
    by_cases hP2 : passLoc ⌊x⌋₊ a ∈ E ∧ goodTuple x (nZero x) (valVec a (nZero x))
    · by_cases hT : passTime ⌊x⌋₊ a ∈ Iy x y
      · rw [Set.indicator_of_mem (show a ∈ Sbig from ⟨hT, hP2.1, hP2.2⟩), Pi.one_apply]
        rw [Finset.sum_eq_single (passTime ⌊x⌋₊ a)]
        · rw [Set.indicator_of_mem (show a ∈ {N | passTime ⌊x⌋₊ N = passTime ⌊x⌋₊ a ∧
            passLoc ⌊x⌋₊ N ∈ E ∧ goodTuple x (nZero x) (valVec N (nZero x))} from
            ⟨rfl, hP2.1, hP2.2⟩), Pi.one_apply]
        · intro n _ hne
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_ofPred_eq]; rintro ⟨he, _, _⟩; exact hne he.symm
        · intro hna; exact absurd hT hna
      · rw [Set.indicator_of_notMem (show a ∉ Sbig from fun h => hT h.1)]
        symm
        apply Finset.sum_eq_zero
        intro n hn
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_ofPred_eq]; rintro ⟨he, _, _⟩; exact hT (he ▸ hn)
    · rw [Set.indicator_of_notMem (show a ∉ Sbig from fun h => hP2 ⟨h.2.1, h.2.2⟩)]
      symm
      apply Finset.sum_eq_zero
      intro n _
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]; rintro ⟨_, h2, h3⟩; exact hP2 ⟨h2, h3⟩
  have hmid : firstPassMid x E y = P.expect (Set.indicator Sbig 1) := by
    unfold firstPassMid PMF.expect
    rw [← hP]
    rw [← Summable.tsum_finsetSum (fun n _ => hsum _)]
    apply tsum_congr; intro a
    rw [hcollapse a, Finset.mul_sum]
  -- Step 2: pointwise domination indA ≤ ind Sbig + ind U23, ind U23 ≤ ind¬G + ind¬window
  set U23 : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∨
    ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} with hU23
  have hpw1 : ∀ N, Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} (1 : ℕ → ℝ) N ≤
      Set.indicator Sbig 1 N + Set.indicator U23 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator Sbig (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator U23 (1 : ℕ → ℝ) N :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ {N | passLoc ⌊x⌋₊ N ∈ E}
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      by_cases hG : goodTuple x (nZero x) (valVec N (nZero x))
      · by_cases hT : passTime ⌊x⌋₊ N ∈ Iy x y
        · rw [Set.indicator_of_mem (show N ∈ Sbig from ⟨hT, hN, hG⟩), Pi.one_apply]; linarith
        · rw [Set.indicator_of_mem (show N ∈ U23 from Or.inr (fun h => hT h.2)), Pi.one_apply]
          linarith
      · rw [Set.indicator_of_mem (show N ∈ U23 from Or.inl hG), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  have hpw2 : ∀ N, Set.indicator U23 (1 : ℕ → ℝ) N ≤
      Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1 N +
      Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1 N := by
    intro N
    have h1 : (0 : ℝ) ≤ Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
      (1 : ℕ → ℝ) N := Set.indicator_nonneg (fun _ _ => zero_le_one) N
    have h2 : (0 : ℝ) ≤ Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
      (1 : ℕ → ℝ) N := Set.indicator_nonneg (fun _ _ => zero_le_one) N
    by_cases hN : N ∈ U23
    · rw [Set.indicator_of_mem hN, Pi.one_apply]
      rcases hN with hg | hw
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from hg), Pi.one_apply]; linarith
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)}
          from hw), Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem hN]; linarith
  -- combine
  have hAbound : P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
      ≤ P.expect (Set.indicator Sbig 1) + (P.expect (Set.indicator
          {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
        + P.expect (Set.indicator {N | ¬ (passes ⌊x⌋₊ N ∧ passTime ⌊x⌋₊ N ∈ Iy x y)} 1)) := by
    refine le_trans (expect_le_add_of_indicator_le P _ Sbig U23 hpw1) ?_
    gcongr
    exact expect_le_add_of_indicator_le P U23 _ _ hpw2
  -- firstPassMid ≤ P.expect (indA)  (ind Sbig ≤ indA pointwise)
  have hsub : Sbig ⊆ {N | passLoc ⌊x⌋₊ N ∈ E} := fun a ha => ha.2.1
  have hmidle : firstPassMid x E y ≤ P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
    rw [hmid]
    unfold PMF.expect
    refine (hsum Sbig).tsum_le_tsum
      (fun a => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) (hsum _)
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) a
  have hA : (Real.log x) ^ (-cg) ≤ (Real.log x) ^ (-(min cg cw)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left cg cw))
  have hB : (Real.log x) ^ (-cw) ≤ (Real.log x) ^ (-(min cg cw)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right cg cw))
  rw [abs_of_nonneg (by linarith [hmidle])]
  have hthis := hAbound
  rw [← hmid] at hthis
  calc P.expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) - firstPassMid x E y
      ≤ Cg * (Real.log x) ^ (-cg) + Cw * (Real.log x) ^ (-cw) := by
        linarith [hgood x hxg y hy, hwin x hxw y hy, hthis]
    _ ≤ Cg * (Real.log x) ^ (-(min cg cw)) + Cw * (Real.log x) ^ (-(min cg cw)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hCg.le) (mul_le_mul_of_nonneg_left hB hCw.le)
    _ = (Cg + Cw) * (Real.log x) ^ (-(min cg cw)) := by ring

open Classical in

noncomputable def steppedMid (x : ℝ) (E : Set ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Iy x y,
    (logUnifOdd y (y ^ alpha)).expect
      (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
        Eprime x E (syr^[n - mZero x] N)} 1)

open Classical in
/-- **Indicator expectation as a source mass.**  `P.expect (𝟙_S) = (∑_{N∈S} P N).toReal`.  Puts both
`steppedMid` (an indicator expectation) and `approxMainTerm` on the same `(∑' N …).toReal` footing for
the (5.18) exact reindex. -/
theorem expect_indicator_toReal (P : PMF ℕ) (S : Set ℕ) :
    P.expect (Set.indicator S 1) = (∑' N, if N ∈ S then P N else 0).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun N => by split; exacts [PMF.apply_ne_top _ _, by simp])]
  unfold PMF.expect
  refine tsum_congr fun N => ?_
  by_cases h : N ∈ S <;> simp [h]

open Classical in

theorem approxMainTerm_eq_steppedMid (x : ℝ) (E : Set ℕ) (y : ℝ)
    (hy1 : (1 : ℝ) ≤ y ^ alpha) :
    approxMainTerm x E y = steppedMid x E y := by
  classical
  unfold approxMainTerm steppedMid
  refine Finset.sum_congr rfl fun n _ => ?_
  set k := n - mZero x with hk
  set P := logUnifOdd y (y ^ alpha) with hP
  set S : Set ℕ := {N | goodTuple x k (valVec N k) ∧ Eprime x E (syr^[k] N)} with hS
  -- `P N = 0` for even `N` (log-uniform-odd support).
  have hPodd : ∀ N : ℕ, N % 2 ≠ 1 → P N = 0 := by
    intro N hN
    by_contra hne
    exact hN (logUnifOdd_support_le hy1 (hne : N ∈ P.support)).1
  -- any `P`-dominated nonneg sum is `≤ 1` (instance-agnostic in the summand shape).
  have hmass_le : ∀ g : ℕ → ℝ≥0∞, (∀ N, g N ≤ P N) → (∑' N, g N) ≤ 1 :=
    fun g hg => le_trans (tsum_le_tsum hg) (le_of_eq P.tsum_coe)
  -- The (5.18)/(5.19) forcing: any good `ā`, odd `M`, with the exact affine relation IS the diagonal.
  have hforce : ∀ (N : ℕ), N % 2 = 1 → ∀ (ā : Fin k → ℕ) (M : ℕ),
      goodTuple x k ā → Eprime x E M →
      3 ^ k * N + fnat k ā = M * 2 ^ pre ā k → ā = valVec N k ∧ M = syr^[k] N := by
    intro N hodd ā M hg hE' haff
    have h2pos : 0 < 2 ^ pre ā k := by positivity
    have hdvd : 2 ^ pre ā k ∣ 3 ^ k * N + fnat k ā := ⟨M, by rw [haff, Nat.mul_comm]⟩
    have hAffM : Aff N k ā = M := by
      unfold Aff; rw [haff, Nat.mul_div_cancel _ h2pos]
    have hāeq : ā = valVec N k := (valVec_unique N k hodd ā hg.1).mp ⟨hdvd, by rw [hAffM]; exact hE'.1⟩
    refine ⟨hāeq, ?_⟩
    subst hāeq
    have hkey := syr_iterate_key N k hodd
    have hmm : M * 2 ^ pre (valVec N k) k = syr^[k] N * 2 ^ pre (valVec N k) k := by
      rw [← haff, ← hkey, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmm
  -- Per-`N` collapse of the `(ā,M)` double sum to the diagonal indicator.
  have hperN : ∀ N : ℕ,
      (∑' (ā : Fin k → ℕ), ∑' (M : ℕ),
        (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0))
      = (if N ∈ S then P N else 0) := by
    intro N
    by_cases hodd : N % 2 = 1
    · by_cases hNS : N ∈ S
      · have hazero : ∀ ā : Fin k → ℕ, ā ≠ valVec N k →
            (∑' M : ℕ, if goodTuple x k ā ∧ Eprime x E M
                ∧ 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) = 0 := by
          intro ā hā
          refine tsum_eq_zero_iff.mpr fun M => ite_eq_right ?_
          rintro ⟨hg, hE', haff⟩
          exact hā (hforce N hodd ā M hg hE' haff).1
        have hMzero : ∀ M : ℕ, M ≠ syr^[k] N →
            (if goodTuple x k (valVec N k) ∧ Eprime x E M
                ∧ 3 ^ k * N + fnat k (valVec N k) = M * 2 ^ pre (valVec N k) k then P N else 0) = 0 := by
          intro M hM
          refine ite_eq_right ?_
          rintro ⟨hg, hE', haff⟩
          exact hM (hforce N hodd (valVec N k) M hg hE' haff).2
        have hcond : goodTuple x k (valVec N k) ∧ Eprime x E (syr^[k] N) ∧
            3 ^ k * N + fnat k (valVec N k) = syr^[k] N * 2 ^ pre (valVec N k) k :=
          ⟨hNS.1, hNS.2, by
            rw [Nat.mul_comm (syr^[k] N) (2 ^ pre (valVec N k) k)]
            exact (syr_iterate_key N k hodd).symm⟩
        rw [ite_eq_left hNS, tsum_eq_single (valVec N k) hazero,
          tsum_eq_single (syr^[k] N) hMzero, ite_eq_left hcond]
      · rw [ite_eq_right hNS]
        refine tsum_eq_zero_iff.mpr fun ā => tsum_eq_zero_iff.mpr fun M => ite_eq_right ?_
        rintro ⟨hg, hE', haff⟩
        obtain ⟨hāeq, hMeq⟩ := hforce N hodd ā M hg hE' haff
        subst hāeq; subst hMeq
        exact hNS ⟨hg, hE'⟩
    · rw [hPodd N hodd]; simp
  -- `if C then (∑' N …) else 0 = ∑' N, if C ∧ … else 0`, to expose the `N`-sum.
  have hEq : ∀ (ā : Fin k → ℕ) (M : ℕ),
      (if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) else 0)
      = ∑' N, (if goodTuple x k ā ∧ Eprime x E M
          ∧ 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) := by
    intro ā M
    by_cases hC : goodTuple x k ā ∧ Eprime x E M
    · rw [ite_eq_left hC]; exact tsum_congr fun N => by simp only [hC, true_and]
    · rw [ite_eq_right hC]
      exact (tsum_eq_zero_iff.mpr fun N => ite_eq_right fun ⟨hg, hE', _⟩ => hC ⟨hg, hE'⟩).symm
  -- The ℝ≥0∞ core identity.
  have hcore : (∑' (ā : Fin k → ℕ), ∑' (M : ℕ),
        (if goodTuple x k ā ∧ Eprime x E M then
          (∑' N, if 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) else 0))
      = ∑' N, (if N ∈ S then P N else 0) := by
    simp_rw [hEq]
    rw [show (∑' (ā : Fin k → ℕ), ∑' (M : ℕ), ∑' N,
          (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0))
        = ∑' (ā : Fin k → ℕ), ∑' N, ∑' (M : ℕ),
          (if goodTuple x k ā ∧ Eprime x E M
              ∧ 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0)
        from tsum_congr fun ā => tsum_comm]
    rw [tsum_comm]
    exact tsum_congr fun N => hperN N
  -- finiteness for the `.toReal` pulls
  have hFfin : ∀ (ā : Fin k → ℕ) (M : ℕ),
      (if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) else 0) ≠ ⊤ := by
    intro ā M; split
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        (hmass_le _ fun N => by split <;> first | exact le_rfl | exact zero_le)
    · simp
  have hGfin : ∀ ā : Fin k → ℕ,
      (∑' (M : ℕ), if goodTuple x k ā ∧ Eprime x E M then
        (∑' N, if 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) else 0) ≠ ⊤ := by
    intro ā
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc (∑' (M : ℕ), if goodTuple x k ā ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k then P N else 0) else 0)
          ≤ ∑' (ā' : Fin k → ℕ), ∑' (M : ℕ), if goodTuple x k ā' ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N + fnat k ā' = M * 2 ^ pre ā' k then P N else 0) else 0 :=
            le_tsum (fun ā' : Fin k → ℕ => ∑' (M : ℕ), if goodTuple x k ā' ∧ Eprime x E M then
              (∑' N, if 3 ^ k * N + fnat k ā' = M * 2 ^ pre ā' k then P N else 0) else 0) ā
      _ = ∑' N, (if N ∈ S then P N else 0) := hcore
      _ ≤ 1 := hmass_le _ fun N => by split <;> first | exact le_rfl | exact zero_le
  -- local `expect → sum` over the concrete `S` (so the `N ∈ S` decidability instance matches `hcore`).
  have hexp : P.expect (Set.indicator S 1) = (∑' N, if N ∈ S then P N else 0).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun N => by split; exacts [PMF.apply_ne_top _ _, by simp])]
    unfold PMF.expect
    refine tsum_congr fun N => ?_
    by_cases h : N ∈ S <;> simp [h]
  -- assemble: rewrite the diagonal mass to the double sum, then pull `.toReal` termwise.
  rw [hexp, ← hcore, ENNReal.tsum_toReal_eq hGfin]
  refine tsum_congr fun ā => ?_
  rw [ENNReal.tsum_toReal_eq (hFfin ā)]
  refine tsum_congr fun M => ?_
  split <;> simp

open Classical in

theorem steppedMid_le_approxMainTerm (x : ℝ) (E : Set ℕ) (y : ℝ)
    (hy1 : (1 : ℝ) ≤ y ^ alpha) :
    steppedMid x E y ≤ approxMainTerm x E y :=
  le_of_eq (approxMainTerm_eq_steppedMid x E y hy1).symm

theorem good_nested {x : ℝ} {N n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (hg : goodTuple x n₂ (valVec N n₂)) : goodTuple x n₁ (valVec N n₁) := by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · exact hg.1 ⟨(i : ℕ), lt_of_lt_of_le i.isLt hn⟩
  · have hk2 : k ≤ n₂ := le_trans hk hn
    have h := hg.2 k hk2
    rw [pre_valVec hk2] at h
    rwa [pre_valVec hk]

/-- `I_y ⊂ [0, n₀]`: any summation index is `≤ n₀` (immediate from the `range (n₀+1)` filter). -/
theorem mem_Iy_le_nZero {x y : ℝ} {n : ℕ} (hn : n ∈ Iy x y) : n ≤ nZero x := by
  rw [Iy, Finset.mem_filter, Finset.mem_range] at hn; omega

/-- Real-interval bounds carried by any `n ∈ I_y`: `IyLo ≤ n ≤ IyHi` (the filter predicate). -/
theorem mem_Iy_bounds {x y : ℝ} {n : ℕ} (hn : n ∈ Iy x y) :
    IyLo x y ≤ (n : ℝ) ∧ (n : ℝ) ≤ IyHi x y := by
  rw [Iy, Finset.mem_filter] at hn; exact hn.2

theorem expect_mono_on_support {α : Type*} (p : PMF α) (S T : Set α)
    (h : ∀ a ∈ p.support, a ∈ S → a ∈ T) :
    p.expect (Set.indicator S (1 : α → ℝ)) ≤ p.expect (Set.indicator T (1 : α → ℝ)) := by
  classical
  have hsum : ∀ V : Set α, Summable fun a => (p a).toReal * Set.indicator V (1 : α → ℝ) a := by
    intro V
    have hsumP : Summable fun a => (p a).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) a))
      (fun a => ?_) hsumP
    rw [Set.indicator_apply]; split
    · simp
    · simp
  unfold PMF.expect
  refine (hsum S).tsum_le_tsum (fun a => ?_) (hsum T)
  by_cases ha : p a = 0
  · simp [ha]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases haS : a ∈ S
    · rw [Set.indicator_of_mem haS,
        Set.indicator_of_mem (h a ((PMF.mem_support_iff p a).mpr ha) haS)]
    · rw [Set.indicator_of_notMem haS]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) a

/-- The `mZero_le_of_mem_Iy` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_mZeroIy : ℝ := Real.exp 100000

theorem mZero_le_of_mem_Iy_atX :
    1 ≤ X_mZeroIy ∧ ∀ x : ℝ, X_mZeroIy ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        1 ≤ mZero x ∧ mZero x ≤ n := by
  rw [show X_mZeroIy = Real.exp 100000 from rfl]
  refine ⟨Real.one_le_exp (by norm_num), fun x hx y hy n hn => ?_⟩
  have hxe : Real.exp 100000 ≤ x := hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (100000 : ℝ)]) hxe
  have hxpos : 0 < x := by linarith
  have hLbig : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hLnn : (0 : ℝ) ≤ Real.log x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  -- frozen α facts (concrete rationals — no decimal rpow poison)
  have ha1 : alpha - 1 = (1 : ℝ) / 1000 := by unfold alpha; norm_num
  have hagt : (1 : ℝ) < alpha := by unfold alpha; norm_num
  have hcoef : (alpha - 1) / 100 = (1 : ℝ) / 100000 := by rw [ha1]; norm_num
  -- log(4/3) ∈ (0, 1/3]
  have hg_hi : Real.log (4 / 3) ≤ (1 / 3 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num); linarith
  have hg_pos : 0 < Real.log (4 / 3) := by
    rw [show (4:ℝ)/3 = (3/4)⁻¹ by norm_num, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num); linarith
  -- 1 ≤ m₀
  have hmval : (1 : ℝ) ≤ (alpha - 1) / 100 * Real.log x := by rw [hcoef]; linarith
  have hm1 : 1 ≤ mZero x := by
    unfold mZero; exact Nat.le_floor (by exact_mod_cast hmval)
  -- (m₀ : ℝ) ≤ (α−1)/100 · log x
  have hmle : (mZero x : ℝ) ≤ (alpha - 1) / 100 * Real.log x := by
    unfold mZero
    exact Nat.floor_le (by rw [hcoef]; exact mul_nonneg (by norm_num) hLnn)
  -- log(y/x) ≥ (α−1) log x
  have hlogyx : (alpha - 1) * Real.log x ≤ Real.log (y / x) := by
    have hlogdiv : ∀ z : ℝ, Real.log (x ^ z / x) = (z - 1) * Real.log x := by
      intro z
      rw [Real.log_div (by positivity) (ne_of_gt hxpos), Real.log_rpow hxpos]; ring
    rcases hy with h | h
    · rw [h, hlogdiv alpha]
    · rw [h, hlogdiv (alpha ^ 2)]
      nlinarith [hLpos, mul_pos (show (0:ℝ) < alpha by linarith) (show (0:ℝ) < alpha - 1 by linarith)]
  -- assemble m₀ ≤ IyLo ≤ n
  have haLnn : (0 : ℝ) ≤ (alpha - 1) * Real.log x := mul_nonneg (by rw [ha1]; norm_num) hLnn
  have hIyLo_ge : (mZero x : ℝ) ≤ IyLo x y := by
    unfold IyLo
    have hlog08 : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLnn _
    have h3aL : (0 : ℝ) ≤ 3 * (alpha - 1) * Real.log x :=
      mul_nonneg (by rw [ha1]; norm_num) hLnn
    have hdiv : 3 * (alpha - 1) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hg_pos]
      nlinarith [hlogyx, mul_nonneg h3aL (sub_nonneg.mpr hg_hi)]
    have hbridge : (alpha - 1) / 100 * Real.log x ≤ 3 * (alpha - 1) * Real.log x := by
      nlinarith [haLnn]
    linarith [hmle, hbridge, hdiv, hlog08]
  have hnge : IyLo x y ≤ (n : ℝ) := (mem_Iy_bounds hn).1
  exact ⟨hm1, by exact_mod_cast le_trans hIyLo_ge hnge⟩

noncomputable def X_twoMZero : ℝ := Real.exp 100000

theorem two_mZero_le_of_mem_Iy_at :
    ∀ x : ℝ, X_twoMZero ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        2 * mZero x ≤ n := by
  unfold X_twoMZero
  intro x hx y hy n hn
  have hxe : Real.exp 100000 ≤ x := hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (100000 : ℝ)]) hxe
  have hxpos : 0 < x := by linarith
  have hLbig : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hLnn : (0 : ℝ) ≤ Real.log x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have ha1 : alpha - 1 = (1 : ℝ) / 1000 := by unfold alpha; norm_num
  have hcoef : (alpha - 1) / 100 = (1 : ℝ) / 100000 := by rw [ha1]; norm_num
  have hg_hi : Real.log (4 / 3) ≤ (1 / 3 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num); linarith
  have hg_pos : 0 < Real.log (4 / 3) := by
    rw [show (4:ℝ)/3 = (3/4)⁻¹ by norm_num, Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3/4 by norm_num); linarith
  -- (m₀ : ℝ) ≤ (α−1)/100 · log x
  have hmle : (mZero x : ℝ) ≤ (alpha - 1) / 100 * Real.log x := by
    unfold mZero
    exact Nat.floor_le (by rw [hcoef]; exact mul_nonneg (by norm_num) hLnn)
  -- log(y/x) ≥ (α−1) log x
  have hlogyx : (alpha - 1) * Real.log x ≤ Real.log (y / x) := by
    have hlogdiv : ∀ z : ℝ, Real.log (x ^ z / x) = (z - 1) * Real.log x := by
      intro z
      rw [Real.log_div (by positivity) (ne_of_gt hxpos), Real.log_rpow hxpos]; ring
    rcases hy with h | h
    · rw [h, hlogdiv alpha]
    · rw [h, hlogdiv (alpha ^ 2)]
      nlinarith [hLpos, mul_pos (show (0:ℝ) < alpha by linarith) (show (0:ℝ) < alpha - 1 by linarith)]
  -- assemble 2·m₀ ≤ IyLo ≤ n
  have haLnn : (0 : ℝ) ≤ (alpha - 1) * Real.log x := mul_nonneg (by rw [ha1]; norm_num) hLnn
  have hIyLo_ge : (2 * mZero x : ℝ) ≤ IyLo x y := by
    unfold IyLo
    have hlog08 : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLnn _
    have h3aL : (0 : ℝ) ≤ 3 * (alpha - 1) * Real.log x :=
      mul_nonneg (by rw [ha1]; norm_num) hLnn
    have hdiv : 3 * (alpha - 1) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hg_pos]
      nlinarith [hlogyx, mul_nonneg h3aL (sub_nonneg.mpr hg_hi)]
    have hbridge : 2 * ((alpha - 1) / 100 * Real.log x) ≤ 3 * (alpha - 1) * Real.log x := by
      nlinarith [haLnn]
    linarith [hmle, hbridge, hdiv, hlog08]
  have hnge : IyLo x y ≤ (n : ℝ) := (mem_Iy_bounds hn).1
  exact_mod_cast le_trans hIyLo_ge hnge

/-- Step-back pow split: `(3/4)^{n−m} = (4/3)^m · (3/4)^n` for `m ≤ n` (real, `(4/3)=(3/4)⁻¹`). -/
theorem pow_stepback_eq {m n : ℕ} (h : m ≤ n) :
    (3 / 4 : ℝ) ^ (n - m) = (4 / 3) ^ m * (3 / 4) ^ n := by
  have hsplit : (3 / 4 : ℝ) ^ n = (3 / 4) ^ m * (3 / 4) ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, inv_pow]
  have : (3 / 4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- `3^{n₀} ≤ x^{1/5}` for `x ≥ 1`: `n₀·log 3 ≤ (log x/(10 log 2))·log 3 ≤ (1/5) log x` since
`log 3 ≤ 2 log 2 = log 4`.  Bounds the `+3^{n−m₀}` rounding term of the orbit bracket. -/
theorem three_pow_nZero_le {x : ℝ} (hx1 : 1 ≤ x) : (3 : ℝ) ^ nZero x ≤ x ^ ((1 : ℝ) / 5) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hquot : 0 ≤ Real.log x / (10 * Real.log 2) := div_nonneg hlogx (by positivity)
  have hnf : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
    unfold nZero; exact Nat.floor_le hquot
  have he : (3 : ℝ) ^ nZero x = Real.exp (Real.log 3 * (nZero x : ℝ)) := by
    rw [← Real.rpow_natCast (3 : ℝ) (nZero x), Real.rpow_def_of_pos (by norm_num)]
  have hx5 : x ^ ((1 : ℝ) / 5) = Real.exp (Real.log x * (1 / 5)) := Real.rpow_def_of_pos hxpos _
  rw [he, hx5]
  apply Real.exp_le_exp.mpr
  have hlog3le : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by norm_num) (by norm_num)
  calc Real.log 3 * (nZero x : ℝ) ≤ Real.log 3 * (Real.log x / (10 * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hnf hlog3.le
    _ ≤ (2 * Real.log 2) * (Real.log x / (10 * Real.log 2)) :=
        mul_le_mul_of_nonneg_right hlog3le hquot
    _ = Real.log x * (1 / 5) := by field_simp; ring

/-- The `slack_key` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_slackKey : ℝ := Real.exp ((2 * Real.log 2 + 1) ^ (10 : ℕ))

/-- **Slack core** for the (5.17) window: `2·log 2·log^{0.6}x + 1 ≤ log^{0.7}x` for `x` large
(`log^{0.7} = log^{0.6}·log^{0.1}`, and `log^{0.1}x ≥ 2 log 2 + 1` once `log x ≥ (2 log 2 + 1)^{10}`).
Universal-cutoff form (X-chase). -/
theorem slack_key_atX :
    1 ≤ X_slackKey ∧ ∀ x : ℝ, X_slackKey ≤ x →
      2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ) + 1 ≤ (Real.log x) ^ (0.7 : ℝ) := by
  have hl2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : (0 : ℝ) ≤ 2 * Real.log 2 + 1 := by positivity
  have hb1 : (1 : ℝ) ≤ 2 * Real.log 2 + 1 := by linarith
  rw [show X_slackKey = Real.exp ((2 * Real.log 2 + 1) ^ (10 : ℕ)) from rfl]
  refine ⟨Real.one_le_exp (by positivity), fun x hx => ?_⟩
  have hL : (2 * Real.log 2 + 1) ^ (10 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp ((2 * Real.log 2 + 1) ^ (10 : ℕ))]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (one_le_pow₀ hb1) hL
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hL01 : (2 * Real.log 2 + 1) ≤ (Real.log x) ^ (0.1 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ (0.1 : ℝ))
    rwa [← Real.rpow_natCast (2 * Real.log 2 + 1) 10, ← Real.rpow_mul hb,
      show ((10 : ℕ) : ℝ) * (0.1 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hL06 : (1 : ℝ) ≤ (Real.log x) ^ (0.6 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL06nn : (0 : ℝ) ≤ (Real.log x) ^ (0.6 : ℝ) := by linarith
  have hsplit : (Real.log x) ^ (0.7 : ℝ) = (Real.log x) ^ (0.6 : ℝ) * (Real.log x) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  rw [hsplit]
  nlinarith [hL01, hL06, hL06nn, mul_le_mul_of_nonneg_left hL01 hL06nn]

/-- Upper slack (from `slack_key`): `2^{2 log^{0.6}x} + 1 ≤ exp(log^{0.7}x)`.  (`2^{2t}=exp(2 log2·t)`,
and `exp(2log2 t)·e ≤ exp(log^{0.7})` with `e ≥ 2`, `2^{2t} ≥ 1`.) -/
theorem slack_upper {x : ℝ} (hLnn : 0 ≤ Real.log x)
    (hslack : 2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ) + 1 ≤ (Real.log x) ^ (0.7 : ℝ)) :
    (2 : ℝ) ^ (2 * (Real.log x) ^ (0.6 : ℝ)) + 1 ≤ Real.exp ((Real.log x) ^ (0.7 : ℝ)) := by
  have harg : (0 : ℝ) ≤ 2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (Real.rpow_nonneg hLnn _)
  have heq : (2 : ℝ) ^ (2 * (Real.log x) ^ (0.6 : ℝ))
      = Real.exp (2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [heq]
  have hmono : Real.exp (2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ)) * Real.exp 1
      ≤ Real.exp ((Real.log x) ^ (0.7 : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hslack
  have hApos := Real.exp_pos (2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ))
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hA1 : (1 : ℝ) ≤ Real.exp (2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ)) := Real.one_le_exp harg
  nlinarith [hmono, hA1, he1, hApos]

/-- Lower slack (from `slack_key`): `exp(−log^{0.7}x) ≤ (3/8)·2^{−2 log^{0.6}x}`.  (`exp(2log2 t − log^{0.7})
≤ exp(−1) ≤ 3/8`, using `e ≥ 8/3`.) -/
theorem slack_lower {x : ℝ}
    (hslack : 2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ) + 1 ≤ (Real.log x) ^ (0.7 : ℝ)) :
    Real.exp (-(Real.log x) ^ (0.7 : ℝ)) ≤ (3 / 8) * (2 : ℝ) ^ (-(2 * (Real.log x) ^ (0.6 : ℝ))) := by
  have heq : (2 : ℝ) ^ (-(2 * (Real.log x) ^ (0.6 : ℝ)))
      = Real.exp (-(2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [heq]
  have hle : -(Real.log x) ^ (0.7 : ℝ) ≤ -1 + -(2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ)) := by
    linarith
  calc Real.exp (-(Real.log x) ^ (0.7 : ℝ))
        ≤ Real.exp (-1 + -(2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ))) := Real.exp_le_exp.mpr hle
    _ = Real.exp (-1) * Real.exp (-(2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ))) := by
        rw [Real.exp_add]
    _ ≤ (3 / 8) * Real.exp (-(2 * Real.log 2 * (Real.log x) ^ (0.6 : ℝ))) := by
        have he8 : Real.exp (-1) ≤ 3 / 8 := by
          have he : (8 : ℝ) / 3 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          have hid : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (-1), he, hid,
            mul_nonneg (Real.exp_pos (-1)).le (by linarith : (0 : ℝ) ≤ Real.exp 1 - 8 / 3)]
        exact mul_le_mul_of_nonneg_right he8 (Real.exp_pos _).le

/-- The `stepback_passage_scale` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_stepbackScale : ℝ := max X_mZeroIy (Real.exp 100000)

theorem stepback_passage_scale_atX :
    1 ≤ X_stepbackScale ∧ ∀ x : ℝ, X_stepbackScale ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ N : ℕ, N % 2 = 1 → passTime ⌊x⌋₊ N = n →
          goodTuple x (nZero x) (valVec N (nZero x)) →
            (3 / 8) * x * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) ≤ (3 / 4 : ℝ) ^ n * (N : ℝ) ∧
              (3 / 4 : ℝ) ^ n * (N : ℝ) ≤ x * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := by
  have hmz := mZero_le_of_mem_Iy_atX.2
  set xmz : ℝ := X_mZeroIy with hxmzdef
  rw [show X_stepbackScale = max xmz (Real.exp 100000) from rfl]
  refine ⟨le_max_of_le_right (Real.one_le_exp (by norm_num)),
    fun x hx y hy n hn N hodd hT hgood => ?_⟩
  have hxmz : xmz ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp 100000 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp (by norm_num)) hxexp
  have hxpos : (0 : ℝ) < x := by linarith
  have hLbig : (100000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 100000]; exact Real.log_le_log (Real.exp_pos _) hxexp
  -- positivity of the slack factors
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hcancel : (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hcancel2 : (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  -- index facts
  obtain ⟨hm1, hmn⟩ := hmz x hxmz y hy n hn
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hn_le_n0 : n ≤ nZero x := mem_Iy_le_nZero hn
  have hn1_le_n0 : n - 1 ≤ nZero x := le_trans (Nat.sub_le n 1) hn_le_n0
  -- passes N (from T_x N = n ≥ 1)
  have hpass : passes ⌊x⌋₊ N := by
    by_contra hnp
    have hempty : {k | syr^[k] N ≤ ⌊x⌋₊} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => hnp ⟨k, hk⟩
    have hz : passTime ⌊x⌋₊ N = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  have hne : {k | syr^[k] N ≤ ⌊x⌋₊}.Nonempty := hpass
  have hTs : sInf {k | syr^[k] N ≤ ⌊x⌋₊} = n := hT
  -- passage: Syr^n N ≤ ⌊x⌋ and ⌊x⌋ < Syr^{n−1}N
  have hpassmem : syr^[n] N ≤ ⌊x⌋₊ := by
    have h := Nat.sInf_mem hne; rw [hTs] at h; exact h
  have hmin : ⌊x⌋₊ < syr^[n - 1] N := by
    by_contra hle
    push Not at hle
    have hmem : n - 1 ∈ {k | syr^[k] N ≤ ⌊x⌋₊} := hle
    have hle' : sInf {k | syr^[k] N ≤ ⌊x⌋₊} ≤ n - 1 := Nat.sInf_le hmem
    rw [hTs] at hle'; omega
  -- good bracket at n and n−1
  obtain ⟨hbn_lo, _hbn_hi⟩ := syr_iterate_good_bracket' x N (nZero x) n hodd hgood hn_le_n0
  obtain ⟨_hbn1_lo, hbn1_hi⟩ := syr_iterate_good_bracket' x N (nZero x) (n - 1) hodd hgood hn1_le_n0
  -- pow split for the n−1 bracket
  have hpow1 : (3 / 4 : ℝ) ^ (n - 1) = (4 / 3) * (3 / 4) ^ n := by
    have h := pow_stepback_eq (m := 1) (n := n) hn1; rwa [pow_one] at h
  rw [hpow1] at hbn1_hi
  -- x < Syr^{n−1}N
  have hx_lt : x < (syr^[n - 1] N : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (syr^[n - 1] N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmin
    linarith
  -- 3^{n−1} ≤ x/2
  have h3half : (3 : ℝ) ^ (n - 1) ≤ x / 2 := by
    have hmono : (3 : ℝ) ^ (n - 1) ≤ (3 : ℝ) ^ nZero x := pow_le_pow_right₀ (by norm_num) hn1_le_n0
    have hx15 : (3 : ℝ) ^ nZero x ≤ x ^ ((1 : ℝ) / 5) := three_pow_nZero_le hx1
    have hx15half : x ^ ((1 : ℝ) / 5) ≤ x / 2 := by
      have hxd : (0 : ℝ) < x / 2 := by linarith
      rw [← Real.exp_log (Real.rpow_pos_of_pos hxpos _), ← Real.exp_log hxd]
      apply Real.exp_le_exp.mpr
      rw [Real.log_rpow hxpos, Real.log_div (ne_of_gt hxpos) (by norm_num)]
      have hlog2le1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      nlinarith [hLbig, hlog2le1]
    linarith
  refine ⟨?_, ?_⟩
  · -- lower: (3/8)·x·2^{−L^{0.6}} ≤ (3/4)^n·N
    have hge2 : (3 / 8) * x ≤ (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := by
      have hxlt2 := lt_of_lt_of_le hx_lt hbn1_hi
      nlinarith [hxlt2, h3half]
    have keyL : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ))
        * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) = (3 / 4 : ℝ) ^ n * N := by
      rw [mul_assoc, hcancel2, mul_one]
    have hfin := mul_le_mul_of_nonneg_right hge2 hsn_pos.le
    rw [keyL] at hfin
    exact hfin
  · -- upper: (3/4)^n·N ≤ x·2^{L^{0.6}}
    have hfloorx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hxpos.le
    have hup1 : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) ≤ x :=
      le_trans hbn_lo (le_trans (by exact_mod_cast hpassmem) hfloorx)
    have key : (3 / 4 : ℝ) ^ n * N * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))
        * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) = (3 / 4 : ℝ) ^ n * N := by
      rw [mul_assoc, hcancel, mul_one]
    have hup2 := mul_le_mul_of_nonneg_right hup1 hs_pos.le
    rw [key] at hup2
    exact hup2

/-- The `stepback_size_window` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_stepbackSize : ℝ := max (max X_stepbackScale X_slackKey) X_mZeroIy

theorem stepback_size_window_atX :
    1 ≤ X_stepbackSize ∧ ∀ x : ℝ, X_stepbackSize ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ N : ℕ, N % 2 = 1 → passTime ⌊x⌋₊ N = n →
          goodTuple x (nZero x) (valVec N (nZero x)) →
            Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x
                ≤ (syr^[n - mZero x] N : ℝ) ∧
              (syr^[n - mZero x] N : ℝ)
                ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
  have hxps1 := stepback_passage_scale_atX.1
  have hscale := stepback_passage_scale_atX.2
  have hsk := slack_key_atX.2
  have hmz := mZero_le_of_mem_Iy_atX.2
  set xps : ℝ := X_stepbackScale with hxpsdef
  set xsk : ℝ := X_slackKey with hxskdef
  set xmz : ℝ := X_mZeroIy with hxmzdef
  rw [show X_stepbackSize = max (max xps xsk) xmz from rfl]
  refine ⟨le_max_of_le_left (le_max_of_le_left hxps1),
    fun x hx y hy n hn N hodd hT hgood => ?_⟩
  have hxps : xps ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxsk : xsk ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxmz : xmz ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans hxps1 hxps
  have hxpos : (0 : ℝ) < x := by linarith
  have hLnn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  -- positivity of the slack factors
  have hs_pos : (0 : ℝ) < (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hQpos : (0 : ℝ) < (4 / 3 : ℝ) ^ mZero x := by positivity
  have hQ1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ mZero x := one_le_pow₀ (by norm_num)
  -- interval facts
  obtain ⟨_, hmn⟩ := hmz x hxmz y hy n hn
  have hk : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  -- good bracket at k = n − m₀, rewritten via the (3/4)^{n−m₀} split
  obtain ⟨hbr_lo, hbr_hi⟩ := syr_iterate_good_bracket' x N (nZero x) (n - mZero x) hodd hgood hk
  rw [pow_stepback_eq hmn] at hbr_lo hbr_hi
  -- passage scale
  obtain ⟨hsc_lo, hsc_hi⟩ := hscale x hxps y hy n hn N hodd hT hgood
  -- 3^{n−m₀} ≤ (4/3)^{m₀}·x
  have h3k : (3 : ℝ) ^ (n - mZero x) ≤ (4 / 3 : ℝ) ^ mZero x * x := by
    have hmono : (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x :=
      pow_le_pow_right₀ (by norm_num) hk
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
      rwa [Real.rpow_one] at this
    have hxle : x ≤ (4 / 3 : ℝ) ^ mZero x * x := by nlinarith [hQ1, hxpos]
    calc (3 : ℝ) ^ (n - mZero x) ≤ (3 : ℝ) ^ nZero x := hmono
      _ ≤ x ^ ((1 : ℝ) / 5) := three_pow_nZero_le hx1
      _ ≤ x := hx15
      _ ≤ (4 / 3 : ℝ) ^ mZero x * x := hxle
  -- square identities for the slack factors
  have hss : (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ))
      = (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hssn : (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))
      = (2 : ℝ) ^ (-(2 * Real.log x ^ (0.6 : ℝ))) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- slack lemmas, folded to the squared factors
  have hSU : (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) * (2 : ℝ) ^ (Real.log x ^ (0.6 : ℝ)) + 1
      ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) := by
    rw [hss]; exact slack_upper hLnn (hsk x hxsk)
  have hSL : Real.exp (-(Real.log x ^ (0.7 : ℝ)))
      ≤ (3 / 8) * ((2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ))) * (2 : ℝ) ^ (-(Real.log x ^ (0.6 : ℝ)))) := by
    rw [hssn]; exact slack_lower (hsk x hxsk)
  refine ⟨?_, ?_⟩
  · -- lower
    have hC := mul_nonneg (mul_nonneg hQpos.le hsn_pos.le) (sub_nonneg.mpr hsc_lo)
    have hD := mul_nonneg (mul_nonneg hQpos.le hxpos.le) (sub_nonneg.mpr hSL)
    nlinarith [hbr_lo, hC, hD]
  · -- upper
    have hA := mul_nonneg (mul_nonneg hQpos.le hs_pos.le) (sub_nonneg.mpr hsc_hi)
    have hB := mul_nonneg (mul_nonneg hQpos.le hxpos.le) (sub_nonneg.mpr hSU)
    nlinarith [hbr_hi, hA, hB, h3k]

/-- The `firstPassMid_le_steppedMid` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_fpmLeStepped : ℝ := max X_stepbackSize X_mZeroIy

open Classical in

theorem firstPassMid_le_steppedMid_atX :
    1 ≤ X_fpmLeStepped ∧ ∀ x : ℝ, X_fpmLeStepped ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          firstPassMid x E y ≤ steppedMid x E y := by
  have hxw1 := stepback_size_window_atX.1
  have hwin := stepback_size_window_atX.2
  have hint := mZero_le_of_mem_Iy_atX.2
  set xw : ℝ := X_stepbackSize with hxwdef
  set xi : ℝ := X_mZeroIy with hxidef
  rw [show X_fpmLeStepped = max xw xi from rfl]
  refine ⟨le_max_of_le_left hxw1, fun x hx E hE y hy => ?_⟩
  have hxw : xw ≤ x := le_trans (le_max_left _ _) hx
  have hxi : xi ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans hxw1 hxw
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h
    · rw [h]; exact Real.one_le_rpow hx1 (by unfold alpha; norm_num)
    · rw [h]; exact Real.one_le_rpow hx1 (by positivity)
  have hy1 : (1 : ℝ) ≤ y ^ alpha := Real.one_le_rpow hyge1 (by unfold alpha; norm_num)
  unfold firstPassMid steppedMid
  refine Finset.sum_le_sum (fun n hn => ?_)
  refine expect_mono_on_support (logUnifOdd y (y ^ alpha)) _ _ (fun N hNsupp hNS => ?_)
  obtain ⟨hT, hL, hG⟩ := hNS
  have hNodd : N % 2 = 1 := (logUnifOdd_support_le hy1 hNsupp).1
  obtain ⟨hm1, hmn⟩ := hint x hxi y hy n hn
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hpass : passes ⌊x⌋₊ N := by
    by_contra hnp
    have hempty : {k | syr^[k] N ≤ ⌊x⌋₊} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hk => hnp ⟨k, hk⟩
    have hz : passTime ⌊x⌋₊ N = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  have hk : n - mZero x ≤ passTime ⌊x⌋₊ N := by rw [hT]; omega
  obtain ⟨_hpassM, hTM, hLM⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hk
  have hGnest : goodTuple x (n - mZero x) (valVec N (n - mZero x)) :=
    good_nested (le_trans (Nat.sub_le n (mZero x)) (mem_Iy_le_nZero hn)) hG
  refine ⟨hGnest, syr_iterate_odd N (n - mZero x) hNodd, ?_, ?_, ?_, ?_⟩
  · rw [hTM, hT]; omega
  · rw [hLM]; exact hL
  · exact (hwin x hxw y hy n hn N hNodd hT hG).1
  · exact (hwin x hxw y hy n hn N hNodd hT hG).2

theorem eprime_forces_passTime {x : ℝ} {E : Set ℕ} {N n : ℕ}
    (hpass : passes ⌊x⌋₊ N) (hk : n - mZero x ≤ passTime ⌊x⌋₊ N) (hmn : mZero x ≤ n)
    (hE : Eprime x E (syr^[n - mZero x] N)) : passTime ⌊x⌋₊ N = n := by
  obtain ⟨_, hTM, _⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hk
  have hEm : passTime ⌊x⌋₊ (syr^[n - mZero x] N) = mZero x := hE.2.1
  rw [hTM] at hEm
  omega

theorem sum_expect_le_of_indicator_ge {α ι : Type*} (p : PMF α) (s : Finset ι) (T : ι → Set α)
    (U : Set α)
    (h : ∀ a, ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a ≤ Set.indicator U 1 a) :
    ∑ i ∈ s, p.expect (Set.indicator (T i) 1) ≤ p.expect (Set.indicator U 1) := by
  classical
  have hsumP : Summable fun a => (p a).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
  have ind01 : ∀ (V : Set α) a,
      (0 : ℝ) ≤ Set.indicator V (1 : α → ℝ) a ∧ Set.indicator V (1 : α → ℝ) a ≤ 1 := by
    intro V a
    refine ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) a, ?_⟩
    rw [Set.indicator_apply]; split <;> simp
  have hsum : ∀ (V : Set α), Summable fun a => (p a).toReal * Set.indicator V (1 : α → ℝ) a := by
    intro V
    exact Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg (ind01 V a).1)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (ind01 V a).2) hsumP
  have hswap : (∑ i ∈ s, p.expect (Set.indicator (T i) 1))
      = ∑' a, (p a).toReal * ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a := by
    unfold PMF.expect
    rw [← Summable.tsum_finsetSum (fun i _ => hsum (T i))]
    exact tsum_congr fun a => by rw [Finset.mul_sum]
  rw [hswap]
  show (∑' a, (p a).toReal * ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a) ≤
      ∑' a, (p a).toReal * Set.indicator U 1 a
  have hsumLHS : Summable fun a => (p a).toReal * ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => (ind01 (T i) a).1))
      (fun a => ?_) (hsumP.mul_right (s.card : ℝ))
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ∑ i ∈ s, Set.indicator (T i) (1 : α → ℝ) a ≤ ∑ _i ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (ind01 (T i) a).2
      _ = (s.card : ℝ) := by simp
  refine hsumLHS.tsum_le_tsum (fun a => ?_) (hsum U)
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- `Eprime` at a step-back time forces the base point to pass (given `1 ≤ m₀`): `E'` pins the
first-passage time of `Syr^{k}N` to `m₀ ≥ 1`, so `Syr^{k}N` — hence `N` itself — reaches `≤ ⌊x⌋`. -/
theorem passes_of_eprime {x : ℝ} {E : Set ℕ} {N k : ℕ} (hm : 1 ≤ mZero x)
    (hE : Eprime x E (syr^[k] N)) : passes ⌊x⌋₊ N := by
  have hT : passTime ⌊x⌋₊ (syr^[k] N) = mZero x := hE.2.1
  have hpassM : passes ⌊x⌋₊ (syr^[k] N) := by
    by_contra hnp
    have hempty : {j | syr^[j] (syr^[k] N) ≤ ⌊x⌋₊} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hj => hnp ⟨j, hj⟩
    have hz : passTime ⌊x⌋₊ (syr^[k] N) = 0 := by unfold passTime; rw [hempty, Nat.sInf_empty]
    omega
  obtain ⟨j, hj⟩ := hpassM
  exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩

noncomputable def X_earlyReturnSize : ℝ :=
  Real.exp (max 1 ((5 / ((alpha - 1) / 100 * Real.log (4 / 3)) + 1) ^ (10 / 3 : ℝ)))

/-- Universal-cutoff form of `earlyReturn_size_contra` (X-chase). -/
theorem earlyReturn_size_contra_atX : 1 ≤ X_earlyReturnSize ∧ ∀ x : ℝ, X_earlyReturnSize ≤ x →
    (3 / 4 : ℝ) * x * (2 : ℝ) ^ (2 * Real.log x ^ (0.6 : ℝ)) + x ^ ((1 : ℝ) / 5)
      < Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x := by
  have hβpos : (0 : ℝ) < (alpha - 1) / 100 := by unfold alpha; norm_num
  have hlg43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlg2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlg2le1 : Real.log 2 ≤ 1 := by
    have : Real.log 2 ≤ Real.log (Real.exp 1) :=
      Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  have hlg43le1 : Real.log (4 / 3) ≤ 1 := by
    have : Real.log (4 / 3) ≤ Real.log (Real.exp 1) :=
      Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  set θ := 5 / ((alpha - 1) / 100 * Real.log (4 / 3)) with hθdef
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  rw [show X_earlyReturnSize = Real.exp (max 1 ((θ + 1) ^ (10 / 3 : ℝ))) from rfl]
  refine ⟨Real.one_le_exp_iff.mpr (le_trans zero_le_one (le_max_left _ _)), fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (Real.one_le_exp_iff.mpr (le_trans zero_le_one (le_max_left _ _))) hx
  have hLge : max 1 ((θ + 1) ^ (10 / 3 : ℝ)) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hLpos : (0 : ℝ) < Real.log x := lt_of_lt_of_le zero_lt_one hL1
  set L06 := Real.log x ^ (0.6 : ℝ) with hL06def
  set L07 := Real.log x ^ (0.7 : ℝ) with hL07def
  have hL07pos : (0 : ℝ) < L07 := Real.rpow_pos_of_pos hLpos _
  have h1L07 : (1 : ℝ) ≤ L07 := Real.one_le_rpow hL1 (by norm_num)
  have hL06nn : (0 : ℝ) ≤ L06 := (Real.rpow_pos_of_pos hLpos _).le
  have hL0607 : L06 ≤ L07 := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hm0R : (alpha - 1) / 100 * Real.log x - 1 < (mZero x : ℝ) := by
    have h := Nat.lt_floor_add_one ((alpha - 1) / 100 * Real.log x)
    have heq : (mZero x : ℝ) = (⌊(alpha - 1) / 100 * Real.log x⌋₊ : ℝ) := rfl
    rw [heq]; linarith
  have h43m0 : Real.exp (Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1))
      ≤ (4 / 3 : ℝ) ^ mZero x := by
    rw [← Real.rpow_natCast (4 / 3 : ℝ) (mZero x),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4 / 3) hm0R.le
  -- master polynomial inequality: sublinear LHS < linear RHS
  have hmaster : Real.log 2 + 2 * L06 * Real.log 2 + L07 + Real.log (4 / 3)
      < (alpha - 1) / 100 * Real.log (4 / 3) * Real.log x := by
    have hupper : Real.log 2 + 2 * L06 * Real.log 2 + L07 + Real.log (4 / 3) ≤ 5 * L07 := by
      nlinarith [hlg2le1, hlg43le1, hL0607, h1L07, hL06nn, hlg2pos.le,
        mul_le_mul_of_nonneg_left hlg2le1 hL06nn]
    have hL03 : θ < Real.log x ^ (0.3 : ℝ) := by
      have hpow : ((θ + 1) ^ (10 / 3 : ℝ)) ^ (0.3 : ℝ) = θ + 1 := by
        rw [← Real.rpow_mul (by positivity), show (10 / 3 : ℝ) * 0.3 = 1 by norm_num, Real.rpow_one]
      have hmono : ((θ + 1) ^ (10 / 3 : ℝ)) ^ (0.3 : ℝ) ≤ Real.log x ^ (0.3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hLge) (by norm_num)
      rw [hpow] at hmono; linarith
    have hLsplit : L07 * Real.log x ^ (0.3 : ℝ) = Real.log x := by
      rw [hL07def, ← Real.rpow_add hLpos, show (0.7 : ℝ) + 0.3 = 1 by norm_num, Real.rpow_one]
    have hkey : θ * ((alpha - 1) / 100 * Real.log (4 / 3)) = 5 := by
      rw [hθdef]; exact div_mul_cancel₀ 5 (by positivity)
    have hstepb : 5 * L07 < (alpha - 1) / 100 * Real.log (4 / 3) * Real.log x := by
      have hpos : (0 : ℝ) < (alpha - 1) / 100 * Real.log (4 / 3) := by positivity
      have h5 : 5 < Real.log x ^ (0.3 : ℝ) * ((alpha - 1) / 100 * Real.log (4 / 3)) := by
        nlinarith [mul_lt_mul_of_pos_right hL03 hpos, hkey]
      rw [← hLsplit]
      nlinarith [mul_lt_mul_of_pos_right h5 hL07pos]
    linarith [hupper, hstepb]
  -- exp conversions
  have hxexp : x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
  have hLHS : (3 / 4 : ℝ) * x * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5)
      ≤ Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * L06) := Real.rpow_pos_of_pos (by norm_num) _
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * L06) := Real.one_le_rpow (by norm_num) (by positivity)
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 5 ≤ 1)
      rwa [Real.rpow_one] at this
    have hstep1 : (3 / 4 : ℝ) * x * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5)
        ≤ 2 * x * (2 : ℝ) ^ (2 * L06) := by
      have hxx : x ^ ((1 : ℝ) / 5) ≤ x * (2 : ℝ) ^ (2 * L06) :=
        le_trans hx15 (le_mul_of_one_le_right hxpos.le h2ge1)
      nlinarith [hxx, mul_nonneg hxpos.le h2pos.le]
    have hexpeq : 2 * x * (2 : ℝ) ^ (2 * L06)
        = Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by
      have ha : (2 : ℝ) * (2 : ℝ) ^ (2 * L06) = (2 : ℝ) ^ (1 + 2 * L06) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      calc 2 * x * (2 : ℝ) ^ (2 * L06)
          = x * ((2 : ℝ) * (2 : ℝ) ^ (2 * L06)) := by ring
        _ = x * (2 : ℝ) ^ (1 + 2 * L06) := by rw [ha]
        _ = Real.exp (Real.log x) * Real.exp (Real.log 2 * (1 + 2 * L06)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hxexp]
        _ = Real.exp (Real.log x + Real.log 2 * (1 + 2 * L06)) := (Real.exp_add _ _).symm
        _ = Real.exp (Real.log x + Real.log 2 + 2 * L06 * Real.log 2) := by congr 1; ring
    exact le_trans hstep1 hexpeq.le
  have hRHS : Real.exp (Real.log x + Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1) - L07)
      ≤ Real.exp (-L07) * (4 / 3 : ℝ) ^ mZero x * x := by
    have key : Real.exp (-L07)
          * Real.exp (Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1))
          * Real.exp (Real.log x)
        = Real.exp (Real.log x + Real.log (4 / 3) * ((alpha - 1) / 100 * Real.log x - 1) - L07) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← key]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h43m0 (Real.exp_pos _).le) hxexp.ge
      (Real.exp_pos _).le (by positivity)
  refine lt_of_le_of_lt hLHS (lt_of_lt_of_le ?_ hRHS)
  rw [Real.exp_lt_exp]
  nlinarith [hmaster]

open Classical in

noncomputable def c_earlyReturn : ℝ := 1

theorem c_earlyReturn_pos : 0 < c_earlyReturn := by norm_num [c_earlyReturn]

/-- The `reverse_early_return_whp` cutoff (X-chase): witness copied verbatim from the
`_atC` proof at the explicit upstream names. -/
noncomputable def X_earlyReturn : ℝ :=
  max (max X_earlyReturnSize X_mZeroIy) (Real.exp 1)

/-- Universal-cutoff form of `reverse_early_return_whp_atC` (X-chase). -/
theorem reverse_early_return_whp_atCX :
    ∀ x : ℝ, X_earlyReturn ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          ∑ n ∈ Iy x y, (logUnifOdd y (y ^ alpha)).expect
              (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
                passTime ⌊x⌋₊ N < n - mZero x} 1)
            ≤ 1 * (Real.log x) ^ (-c_earlyReturn) := by
  have hsize := earlyReturn_size_contra_atX.2
  have hint := mZero_le_of_mem_Iy_atX.2
  set xs : ℝ := X_earlyReturnSize with hxsdef
  set xi : ℝ := X_mZeroIy with hxidef
  rw [show c_earlyReturn = 1 from rfl]
  rw [show X_earlyReturn = max (max xs xi) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hxs : xs ≤ x := (le_max_left xs xi).trans ((le_max_left _ _).trans hx)
  have hxi : xi ≤ x := (le_max_right xs xi).trans ((le_max_left _ _).trans hx)
  have hexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx_gt1 : (1 : ℝ) < x := by linarith [Real.add_one_le_exp (1 : ℝ), hexp]
  have hx1 : (1 : ℝ) ≤ x := hx_gt1.le
  have hxpos : (0 : ℝ) < x := lt_trans one_pos hx_gt1
  have hlogpos : (0 : ℝ) < Real.log x := Real.log_pos hx_gt1
  have hyge1 : (1 : ℝ) ≤ y := by
    rcases hy with h | h
    · rw [h]; exact Real.one_le_rpow hx1 (by unfold alpha; norm_num)
    · rw [h]; exact Real.one_le_rpow hx1 (by positivity)
  have hyα1 : (1 : ℝ) ≤ y ^ alpha := Real.one_le_rpow hyge1 (by unfold alpha; norm_num)
  classical
  set P := logUnifOdd y (y ^ alpha) with hPdef
  have hzero : ∀ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
      (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
      passTime ⌊x⌋₊ N < n - mZero x} 1) ≤ 0 := by
    intro n hn
    obtain ⟨hm1, hmn⟩ := hint x hxi y hy n hn
    refine le_trans (expect_mono_on_support P _ (∅ : Set ℕ) (fun N hNsupp hNS => ?_))
      (by simp [PMF.expect])
    obtain ⟨hgood, hE', hlt⟩ := hNS
    set k := n - mZero x with hk_def
    have hN : N % 2 = 1 := (logUnifOdd_support_le hyα1 hNsupp).1
    have hkn0 : k ≤ nZero x := le_trans (Nat.sub_le n (mZero x)) (mem_Iy_le_nZero hn)
    have hpass : passes ⌊x⌋₊ N := passes_of_eprime hm1 hE'
    have ht_le : passTime ⌊x⌋₊ N ≤ k := le_of_lt hlt
    have hne : {j | syr^[j] N ≤ ⌊x⌋₊}.Nonempty := hpass
    have htmem : syr^[passTime ⌊x⌋₊ N] N ≤ ⌊x⌋₊ := Nat.sInf_mem hne
    have htmemR : (syr^[passTime ⌊x⌋₊ N] N : ℝ) ≤ x :=
      le_trans (by exact_mod_cast htmem) (Nat.floor_le hxpos.le)
    obtain ⟨hblo_t, -⟩ := syr_iterate_good_bracket' x N k (passTime ⌊x⌋₊ N) hN hgood ht_le
    obtain ⟨-, hbhi_k⟩ := syr_iterate_good_bracket' x N k k hN hgood (le_refl k)
    set L06 := Real.log x ^ (0.6 : ℝ) with hL06
    have hs_pos : (0 : ℝ) < (2 : ℝ) ^ L06 := Real.rpow_pos_of_pos (by norm_num) L06
    have hEfloor : Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
        ≤ (syr^[k] N : ℝ) := hE'.2.2.2.1
    -- (3/4)^t · N ≤ x · 2^{L06}
    have hI : (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N ≤ x * (2 : ℝ) ^ L06 := by
      have h1 : (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N * (2 : ℝ) ^ (-L06) ≤ x := le_trans hblo_t htmemR
      have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
      rwa [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, mul_one] at h2
    -- (3/4)^k ≤ (3/4) · (3/4)^t
    have hkt : (3 / 4 : ℝ) ^ k ≤ (3 / 4) * (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) := by
      rw [show k = passTime ⌊x⌋₊ N + (k - passTime ⌊x⌋₊ N) from (Nat.add_sub_cancel' ht_le).symm,
        pow_add]
      have hkt1 : (3 / 4 : ℝ) ^ (k - passTime ⌊x⌋₊ N) ≤ 3 / 4 := by
        have h1 : 1 ≤ k - passTime ⌊x⌋₊ N := by omega
        calc (3 / 4 : ℝ) ^ (k - passTime ⌊x⌋₊ N) ≤ (3 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
          _ = 3 / 4 := by norm_num
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (passTime ⌊x⌋₊ N), hkt1]
    -- (3/4)^k · N · 2^{L06} ≤ (3/4) · x · (2^{L06} · 2^{L06})
    have hpkNrs : (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06
        ≤ (3 / 4) * x * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) := by
      have hstep : (3 / 4 : ℝ) ^ k * N ≤ (3 / 4) * (x * (2 : ℝ) ^ L06) := by
        calc (3 / 4 : ℝ) ^ k * N ≤ ((3 / 4) * (3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N)) * N :=
              mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg N)
          _ = (3 / 4) * ((3 / 4 : ℝ) ^ (passTime ⌊x⌋₊ N) * N) := by ring
          _ ≤ (3 / 4) * (x * (2 : ℝ) ^ L06) := mul_le_mul_of_nonneg_left hI (by norm_num)
      calc (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06
          ≤ ((3 / 4) * (x * (2 : ℝ) ^ L06)) * (2 : ℝ) ^ L06 :=
            mul_le_mul_of_nonneg_right hstep hs_pos.le
        _ = (3 / 4) * x * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) := by ring
    have hss : (2 : ℝ) ^ L06 * (2 : ℝ) ^ L06 = (2 : ℝ) ^ (2 * L06) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    have h3k : (3 : ℝ) ^ k ≤ x ^ ((1 : ℝ) / 5) :=
      le_trans (pow_le_pow_right₀ (by norm_num) hkn0) (three_pow_nZero_le hx1)
    have hIV : Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
        ≤ (3 / 4 : ℝ) * x * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5) := by
      calc Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3 : ℝ) ^ mZero x * x
          ≤ (3 / 4 : ℝ) ^ k * N * (2 : ℝ) ^ L06 + (3 : ℝ) ^ k := le_trans hEfloor hbhi_k
        _ ≤ (3 / 4) * x * ((2 : ℝ) ^ L06 * (2 : ℝ) ^ L06) + x ^ ((1 : ℝ) / 5) :=
            add_le_add hpkNrs h3k
        _ = (3 / 4) * x * (2 : ℝ) ^ (2 * L06) + x ^ ((1 : ℝ) / 5) := by rw [hss]
    exact absurd (lt_of_le_of_lt hIV (hsize x hxs)) (lt_irrefl _)
  calc ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
          (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
          passTime ⌊x⌋₊ N < n - mZero x} 1)
      ≤ ∑ _n ∈ Iy x y, (0 : ℝ) := Finset.sum_le_sum hzero
    _ = 0 := Finset.sum_const_zero
    _ ≤ 1 * (Real.log x) ^ (-(1 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg hlogpos.le _)

noncomputable def c_steppedMid : ℝ := min c_goodTupleDev c_earlyReturn

theorem c_steppedMid_pos : 0 < c_steppedMid :=
  lt_min c_goodTupleDev_pos c_earlyReturn_pos

noncomputable def C_steppedMid : ℝ := C_goodTupleDev + 1

theorem C_steppedMid_pos : 0 < C_steppedMid :=
  add_pos C_goodTupleDev_pos one_pos

/-- The `steppedMid_le_firstPassMid_add` cutoff (X-chase): witness copied verbatim from
the `_atC` proof at the explicit upstream names. -/
noncomputable def X_steppedMid : ℝ :=
  max (max X_goodTupleWhp X_earlyReturn) (max X_mZeroIy (Real.exp 1))

/-- Universal-cutoff form of `steppedMid_le_firstPassMid_add_atC` (X-chase). -/
theorem steppedMid_le_firstPassMid_add_atCX :
    ∀ x : ℝ, X_steppedMid ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          steppedMid x E y
            ≤ firstPassMid x E y + C_steppedMid * (Real.log x) ^ (-c_steppedMid) := by
  have hgood := approx_good_tuple_whp_atCX
  have hearly := reverse_early_return_whp_atCX
  have hint := mZero_le_of_mem_Iy_atX.2
  set xg : ℝ := X_goodTupleWhp with hxgdef
  set xe : ℝ := X_earlyReturn with hxedef
  set xi : ℝ := X_mZeroIy with hxidef
  set Cg : ℝ := C_goodTupleDev with hCgdef
  have hCg : 0 < Cg := C_goodTupleDev_pos
  set Ce : ℝ := (1 : ℝ) with hCedef
  have hCe : 0 < Ce := by rw [hCedef]; norm_num
  set cg : ℝ := c_goodTupleDev with hcgdef
  set ce : ℝ := c_earlyReturn with hcedef
  have hcg : 0 < cg := c_goodTupleDev_pos
  have hce : 0 < ce := c_earlyReturn_pos
  rw [show c_steppedMid = min cg ce from rfl, show C_steppedMid = Cg + Ce from rfl,
    show X_steppedMid = max (max xg xe) (max xi (Real.exp 1)) from rfl]
  intro x hx E hE y hy
  have hxg : xg ≤ x := (le_max_left xg xe).trans ((le_max_left _ _).trans hx)
  have hxe : xe ≤ x := (le_max_right xg xe).trans ((le_max_left _ _).trans hx)
  have hxi : xi ≤ x := (le_max_left xi (Real.exp 1)).trans ((le_max_right _ _).trans hx)
  have hexp : Real.exp 1 ≤ x := (le_max_right xi (Real.exp 1)).trans ((le_max_right _ _).trans hx)
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hm : ∀ n ∈ Iy x y, 1 ≤ mZero x ∧ mZero x ≤ n := hint x hxi y hy
  classical
  unfold steppedMid firstPassMid
  set P := logUnifOdd y (y ^ alpha) with hPdef
  -- middle (¬good ∧ T_x=n) and early-return (E′ ∧ T_x<n−m₀) event families
  -- per-`n` ternary domination of the stepped-back indicator
  have hpern : ∀ n ∈ Iy x y,
      P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)} 1)
        ≤ P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1)
          + (P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
              passTime ⌊x⌋₊ N = n} 1)
            + P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1)) := by
    intro n hn
    obtain ⟨hm1, hmn⟩ := hm n hn
    set Sn : Set ℕ := {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
      goodTuple x (nZero x) (valVec N (nZero x))} with hSn
    set Gn : Set ℕ := {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
      passTime ⌊x⌋₊ N = n} with hGn
    set Cn : Set ℕ := {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
      Eprime x E (syr^[n - mZero x] N) ∧ passTime ⌊x⌋₊ N < n - mZero x} with hCn
    have hpw1 : ∀ N, Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)} (1 : ℕ → ℝ) N
        ≤ Set.indicator Sn 1 N + Set.indicator (Gn ∪ Cn) 1 N := by
      intro N
      have h1 : (0 : ℝ) ≤ Set.indicator Sn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      have h2 : (0 : ℝ) ≤ Set.indicator (Gn ∪ Cn) (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      by_cases hT : N ∈ {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
          Eprime x E (syr^[n - mZero x] N)}
      · rw [Set.indicator_of_mem hT, Pi.one_apply]
        obtain ⟨hGnm, hEp⟩ := hT
        by_cases hlt : passTime ⌊x⌋₊ N < n - mZero x
        · have hmemU : N ∈ Gn ∪ Cn := Or.inr ⟨hGnm, hEp, hlt⟩
          rw [Set.indicator_of_mem hmemU, Pi.one_apply]; linarith
        · push Not at hlt
          have hpass : passes ⌊x⌋₊ N := passes_of_eprime hm1 hEp
          have hPT : passTime ⌊x⌋₊ N = n := eprime_forces_passTime hpass hlt hmn hEp
          obtain ⟨_, _, hLM⟩ := passTime_stepback ⌊x⌋₊ N (n - mZero x) hpass hlt
          have hLE : passLoc ⌊x⌋₊ N ∈ E := by rw [← hLM]; exact hEp.2.2.1
          by_cases hG0 : goodTuple x (nZero x) (valVec N (nZero x))
          · have hmemS : N ∈ Sn := ⟨hPT, hLE, hG0⟩
            rw [Set.indicator_of_mem hmemS, Pi.one_apply]; linarith
          · have hmemU : N ∈ Gn ∪ Cn := Or.inl ⟨hG0, hPT⟩
            rw [Set.indicator_of_mem hmemU, Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem hT]; linarith
    have hpw2 : ∀ N, Set.indicator (Gn ∪ Cn) (1 : ℕ → ℝ) N
        ≤ Set.indicator Gn 1 N + Set.indicator Cn 1 N := by
      intro N
      have h1 : (0 : ℝ) ≤ Set.indicator Gn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      have h2 : (0 : ℝ) ≤ Set.indicator Cn (1 : ℕ → ℝ) N :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) N
      by_cases hU : N ∈ Gn ∪ Cn
      · rw [Set.indicator_of_mem hU, Pi.one_apply]
        rcases hU with hG | hC
        · rw [Set.indicator_of_mem hG, Pi.one_apply]; linarith
        · rw [Set.indicator_of_mem hC, Pi.one_apply]; linarith
      · rw [Set.indicator_of_notMem hU]; linarith
    calc P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧
            Eprime x E (syr^[n - mZero x] N)} 1)
        ≤ P.expect (Set.indicator Sn 1) + P.expect (Set.indicator (Gn ∪ Cn) 1) :=
          expect_le_add_of_indicator_le P _ Sn (Gn ∪ Cn) hpw1
      _ ≤ P.expect (Set.indicator Sn 1)
            + (P.expect (Set.indicator Gn 1) + P.expect (Set.indicator Cn 1)) := by
          gcongr
          exact expect_le_add_of_indicator_le P (Gn ∪ Cn) Gn Cn hpw2
  -- middle collapse: ∑_n E[𝟙_{¬good ∧ T_x=n}] ≤ E[𝟙_{¬good}]
  have hmid : ∑ n ∈ Iy x y, P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
        passTime ⌊x⌋₊ N = n} 1)
      ≤ P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1) := by
    have hptwise : ∀ N, ∑ n ∈ Iy x y, Set.indicator {N | ¬ goodTuple x (nZero x)
          (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n} (1 : ℕ → ℝ) N
        ≤ Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1 N := by
      intro N
      by_cases hNG : ¬ goodTuple x (nZero x) (valVec N (nZero x))
      · rw [Set.indicator_of_mem (show N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from hNG), Pi.one_apply]
        calc ∑ n ∈ Iy x y, Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
                passTime ⌊x⌋₊ N = n} (1 : ℕ → ℝ) N
            ≤ ∑ n ∈ Iy x y, (if n = passTime ⌊x⌋₊ N then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum (fun n _ => ?_)
              by_cases hNn : N ∈ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
                  passTime ⌊x⌋₊ N = n}
              · rw [Set.indicator_of_mem hNn, Pi.one_apply, ite_eq_left hNn.2.symm]
              · rw [Set.indicator_of_notMem hNn]; split <;> norm_num
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq' (Iy x y) (passTime ⌊x⌋₊ N) (fun _ => (1 : ℝ))]
              split <;> norm_num
      · rw [Set.indicator_of_notMem (show N ∉ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))}
          from by simpa using hNG)]
        refine le_of_eq (Finset.sum_eq_zero (fun n _ => ?_))
        rw [Set.indicator_of_notMem (show N ∉ {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
          passTime ⌊x⌋₊ N = n} from fun hmem => hNG hmem.1)]
    exact sum_expect_le_of_indicator_ge P (Iy x y)
      (fun n => {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n})
      {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} hptwise
  -- early-return sum bound
  have hearlyx : ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
        passTime ⌊x⌋₊ N < n - mZero x} 1) ≤ Ce * (Real.log x) ^ (-ce) := by
    rw [hPdef]; exact hearly x hxe E hE y hy
  have hgoodx : P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x))} 1)
      ≤ Cg * (Real.log x) ^ (-cg) := by rw [hPdef]; exact hgood x hxg y hy
  -- assemble
  calc ∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x)
          (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N)} 1)
      ≤ ∑ n ∈ Iy x y, (P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1)
          + (P.expect (Set.indicator {N | ¬ goodTuple x (nZero x) (valVec N (nZero x)) ∧
              passTime ⌊x⌋₊ N = n} 1)
            + P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1))) := Finset.sum_le_sum hpern
    _ = (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + ((∑ n ∈ Iy x y, P.expect (Set.indicator {N | ¬ goodTuple x (nZero x)
              (valVec N (nZero x)) ∧ passTime ⌊x⌋₊ N = n} 1))
            + (∑ n ∈ Iy x y, P.expect (Set.indicator {N | goodTuple x (n - mZero x) (valVec N (n - mZero x)) ∧ Eprime x E (syr^[n - mZero x] N) ∧
              passTime ⌊x⌋₊ N < n - mZero x} 1))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + (Cg * (Real.log x) ^ (-cg) + Ce * (Real.log x) ^ (-ce)) :=
        add_le_add (le_refl _) (add_le_add (hmid.trans hgoodx) hearlyx)
    _ ≤ (∑ n ∈ Iy x y, P.expect (Set.indicator {N | passTime ⌊x⌋₊ N = n ∧ passLoc ⌊x⌋₊ N ∈ E ∧
            goodTuple x (nZero x) (valVec N (nZero x))} 1))
          + (Cg + Ce) * (Real.log x) ^ (-(min cg ce)) := by
        have hA : (Real.log x) ^ (-cg) ≤ (Real.log x) ^ (-(min cg ce)) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left cg ce))
        have hB : (Real.log x) ^ (-ce) ≤ (Real.log x) ^ (-(min cg ce)) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right cg ce))
        nlinarith [mul_le_mul_of_nonneg_left hA hCg.le, mul_le_mul_of_nonneg_left hB hCe.le]

/-- The `first_passage_stepback_reduce` cutoff (X-chase): witness copied verbatim from the
`_atC` proof at the explicit upstream names. -/
noncomputable def X_stepbackReduce : ℝ := max X_fpmLeStepped X_steppedMid

/-- Universal-cutoff form of `first_passage_stepback_reduce_atC` (X-chase). -/
theorem first_passage_stepback_reduce_atCX :
    ∀ x : ℝ, X_stepbackReduce ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |firstPassMid x E y - steppedMid x E y|
            ≤ C_steppedMid * (Real.log x) ^ (-c_steppedMid) := by
  have hfwd := firstPassMid_le_steppedMid_atX.2
  have hrev := steppedMid_le_firstPassMid_add_atCX
  set x₁ : ℝ := X_fpmLeStepped with hx₁def
  set x₂ : ℝ := X_steppedMid with hx₂def
  rw [show X_stepbackReduce = max x₁ x₂ from rfl]
  intro x hx E hE y hy
  have h1 := hfwd x (le_trans (le_max_left _ _) hx) E hE y hy
  have h2 := hrev x (le_trans (le_max_right _ _) hx) E hE y hy
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

noncomputable def c_truncation : ℝ := 1

theorem c_truncation_pos : 0 < c_truncation := by norm_num [c_truncation]

/-- The `truncation_error_bound` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_truncation : ℝ := Real.exp 1

/-- Universal-cutoff form of `truncation_error_bound_atC` (X-chase). -/
theorem truncation_error_bound_atCX :
    ∀ x : ℝ, X_truncation ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          approxMainTerm x E y - steppedMid x E y
            ≤ 1 * (Real.log x) ^ (-c_truncation) := by
  rw [show c_truncation = 1 from rfl, show X_truncation = Real.exp 1 from rfl]
  intro x hx E hE y hy
  have hx1 : (1 : ℝ) ≤ x := le_trans (Real.one_le_exp_iff.mpr (by norm_num)) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog1
  have hone : ∀ b z : ℝ, 1 ≤ b → 0 ≤ z → (1 : ℝ) ≤ b ^ z := fun b z hb hz => by
    calc (1 : ℝ) = b ^ (0 : ℝ) := (Real.rpow_zero b).symm
      _ ≤ b ^ z := Real.rpow_le_rpow_of_exponent_le hb hz
  have haz : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have hy1 : (1 : ℝ) ≤ y ^ alpha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hone _ alpha (hone x alpha hx1 haz) haz
    · exact hone _ alpha (hone x (alpha ^ 2) hx1 (by positivity)) haz
  rw [approxMainTerm_eq_steppedMid x E y hy1, sub_self, one_mul]
  exact Real.rpow_nonneg hlogpos.le _

/-- The `first_passage_truncation_reindex` cutoff (X-chase): witness copied verbatim from
the `_atC` proof. -/
noncomputable def X_truncReindex : ℝ := max X_truncation 1

/-- Universal-cutoff form of `first_passage_truncation_reindex_atC` (X-chase). -/
theorem first_passage_truncation_reindex_atCX :
    ∀ x : ℝ, X_truncReindex ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |steppedMid x E y - approxMainTerm x E y|
            ≤ 1 * (Real.log x) ^ (-c_truncation) := by
  have herr := truncation_error_bound_atCX
  set x₀ : ℝ := X_truncation with hx₀def
  rw [show X_truncReindex = max x₀ 1 from rfl]
  intro x hx E hE y hy
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  -- `1 ≤ b^z` from `1 ≤ b`, `0 ≤ z` (via `b^0 = 1 ≤ b^z`)
  have hone : ∀ b z : ℝ, 1 ≤ b → 0 ≤ z → (1 : ℝ) ≤ b ^ z := fun b z hb hz => by
    calc (1 : ℝ) = b ^ (0 : ℝ) := (Real.rpow_zero b).symm
      _ ≤ b ^ z := Real.rpow_le_rpow_of_exponent_le hb hz
  have haz : (0 : ℝ) ≤ alpha := by norm_num [alpha]
  have hy1 : (1 : ℝ) ≤ y ^ alpha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hone _ alpha (hone x alpha hx1 haz) haz
    · exact hone _ alpha (hone x (alpha ^ 2) hx1 (by positivity)) haz
  have hdom := steppedMid_le_approxMainTerm x E y hy1
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  exact herr x hx0 E hE y hy

noncomputable def c_affineReindex : ℝ := min c_steppedMid c_truncation

theorem c_affineReindex_pos : 0 < c_affineReindex :=
  lt_min c_steppedMid_pos c_truncation_pos

noncomputable def C_affineReindex : ℝ := C_steppedMid + 1

theorem C_affineReindex_pos : 0 < C_affineReindex :=
  add_pos C_steppedMid_pos one_pos

/-- The `first_passage_affine_reindex` cutoff (X-chase): witness copied verbatim from the
`_atC` proof at the explicit upstream names. -/
noncomputable def X_affineReindex : ℝ :=
  max (max X_stepbackReduce X_truncReindex) (Real.exp 1)

/-- Universal-cutoff form of `first_passage_affine_reindex_atC` (X-chase). -/
theorem first_passage_affine_reindex_atCX :
    ∀ x : ℝ, X_affineReindex ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |firstPassMid x E y - approxMainTerm x E y|
            ≤ C_affineReindex * (Real.log x) ^ (-c_affineReindex) := by
  have hsr := first_passage_stepback_reduce_atCX
  have htr := first_passage_truncation_reindex_atCX
  set x₁ : ℝ := X_stepbackReduce with hx₁def
  set x₂ : ℝ := X_truncReindex with hx₂def
  set C₁ : ℝ := C_steppedMid with hC1def
  have hC₁ : 0 < C₁ := C_steppedMid_pos
  set C₂ : ℝ := (1 : ℝ) with hC2def
  have hC₂ : 0 < C₂ := by rw [hC2def]; norm_num
  set c₁ : ℝ := c_steppedMid with hc1def
  set c₂ : ℝ := c_truncation with hc2def
  have hc₁ : 0 < c₁ := c_steppedMid_pos
  have hc₂ : 0 < c₂ := c_truncation_pos
  rw [show c_affineReindex = min c₁ c₂ from rfl,
    show C_affineReindex = C₁ + C₂ from rfl,
    show X_affineReindex = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hA : (Real.log x) ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc |firstPassMid x E y - approxMainTerm x E y|
      ≤ |firstPassMid x E y - steppedMid x E y|
          + |steppedMid x E y - approxMainTerm x E y| := abs_sub_le _ _ _
    _ ≤ C₁ * (Real.log x) ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hsr x hx1 E hE y hy) (htr x hx2 E hE y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

noncomputable def c_fpApprox : ℝ := min c_windowReduce c_affineReindex

theorem c_fpApprox_pos : 0 < c_fpApprox :=
  lt_min c_windowReduce_pos c_affineReindex_pos

noncomputable def C_fpApprox : ℝ := C_windowReduce + C_affineReindex

theorem C_fpApprox_pos : 0 < C_fpApprox :=
  add_pos C_windowReduce_pos C_affineReindex_pos

/-- **The reified C8 cutoff** (X-chase): witness copied verbatim from the `_atC` proof at
the explicit upstream names. -/
noncomputable def X_fpApprox : ℝ :=
  max (max X_windowReduce X_affineReindex) (Real.exp 1)

/-- Universal-cutoff form of `first_passage_approx_atC` (X-chase).  **This is C8 at its
explicit cutoff.** -/
theorem first_passage_approx_atCX :
    ∀ x : ℝ, X_fpApprox ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
              - approxMainTerm x E y|
            ≤ C_fpApprox * (Real.log x) ^ (-c_fpApprox) := by
  have hwr := first_passage_window_reduce_atCX
  have har := first_passage_affine_reindex_atCX
  set x₁ : ℝ := X_windowReduce with hx₁def
  set x₂ : ℝ := X_affineReindex with hx₂def
  set C₁ : ℝ := C_windowReduce with hC1def
  set C₂ : ℝ := C_affineReindex with hC2def
  have hC₁ : 0 < C₁ := C_windowReduce_pos
  have hC₂ : 0 < C₂ := C_affineReindex_pos
  set c₁ : ℝ := c_windowReduce with hc1def
  set c₂ : ℝ := c_affineReindex with hc2def
  have hc₁ : 0 < c₁ := c_windowReduce_pos
  have hc₂ : 0 < c₂ := c_affineReindex_pos
  rw [show c_fpApprox = min c₁ c₂ from rfl, show C_fpApprox = C₁ + C₂ from rfl,
    show X_fpApprox = max (max x₁ x₂) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hA : (Real.log x) ^ (-c₁) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_left c₁ c₂))
  have hB : (Real.log x) ^ (-c₂) ≤ (Real.log x) ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg (min_le_right c₁ c₂))
  calc |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
          - approxMainTerm x E y|
      ≤ |(logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
            - firstPassMid x E y|
          + |firstPassMid x E y - approxMainTerm x E y| := abs_sub_le _ _ _
    _ ≤ C₁ * (Real.log x) ^ (-c₁) + C₂ * (Real.log x) ^ (-c₂) :=
        add_le_add (hwr x hx1 E hE y hy) (har x hx2 E hE y hy)
    _ ≤ C₁ * (Real.log x) ^ (-(min c₁ c₂)) + C₂ * (Real.log x) ^ (-(min c₁ c₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hC₁.le) (mul_le_mul_of_nonneg_left hB hC₂.le)
    _ = (C₁ + C₂) * (Real.log x) ^ (-(min c₁ c₂)) := by ring

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Sec5.Stabilization -/
section
set_option autoImplicit false

open scoped ENNReal

namespace TaoCollatz

/-- Pushforward–expectation identity for indicators: the `μ.map φ`-probability of an event `E`
equals the `μ`-probability of its `φ`-preimage.  `(μ.map φ).expect 𝟙_E = μ.expect 𝟙_{φ ∈ E}`. -/
theorem expect_map_indicator {α β : Type*} (μ : PMF α) (φ : α → β) (E : Set β) :
    (μ.map φ).expect (Set.indicator E 1)
      = μ.expect (Set.indicator {a | φ a ∈ E} 1) := by
  classical
  unfold PMF.expect
  rw [← PMF.toReal_tsum_mul_ofReal (μ.map φ) (Set.indicator E 1)
        (fun b => Set.indicator_nonneg (fun _ _ => zero_le_one) b),
      PMF.tsum_map_mul μ φ (fun b => ENNReal.ofReal (Set.indicator E 1 b)),
      PMF.toReal_tsum_mul_ofReal μ (fun a => Set.indicator E 1 (φ a))
        (fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) (φ a))]
  rfl

/-- Every passage location of an odd start is odd (Syracuse iterate of an odd, or the default `1`). -/
theorem passLoc_odd (xn N : ℕ) (hN : N % 2 = 1) : passLoc xn N % 2 = 1 := by
  unfold passLoc
  split
  · exact syr_iterate_odd N _ hN
  · rfl

/-- The passage location is `≤ xn` (when it passes) or the default `1`. -/
theorem passLoc_le (xn N : ℕ) : passLoc xn N ≤ xn ∨ passLoc xn N = 1 := by
  unfold passLoc
  split
  · exact Or.inl (Nat.sInf_mem (s := {n | syr^[n] N ≤ xn}) ‹passes xn N›)
  · exact Or.inr rfl

/-- The real bound `(passLoc ⌊x⌋₊ N : ℝ) ≤ x` for `x ≥ 1`. -/
theorem passLoc_le_cast (N : ℕ) (x : ℝ) (hx : 1 ≤ x) : (passLoc ⌊x⌋₊ N : ℝ) ≤ x := by
  rcases passLoc_le ⌊x⌋₊ N with h | h
  · calc (passLoc ⌊x⌋₊ N : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h
      _ ≤ x := Nat.floor_le (by linarith)
  · rw [h]; simpa using hx

theorem dTV_passLoc_event_witness (x : ℝ) (hx : 1 ≤ x) :
    ∃ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ 2 * |(logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                    (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
                - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                    (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)| := by
  classical
  set P₁ := (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊) with hP1
  set P₂ := (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊) with hP2
  -- The two windows are `≥ 1`, so their base measures are supported on odds (`logUnifOdd_support_le`).
  have hone : ∀ z : ℝ, 0 ≤ z → (1 : ℝ) ≤ x ^ z := fun z hz => by
    calc (1 : ℝ) = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ z := Real.rpow_le_rpow_of_exponent_le hx hz
  have hhi1 : (1 : ℝ) ≤ x ^ alpha ^ 2 := hone _ (by positivity)
  -- Pushforward support: a positive-mass value is odd and `≤ x`.
  have hsupp1 : ∀ M : ℕ, P₁ M ≠ 0 → M % 2 = 1 ∧ (M : ℝ) ≤ x := by
    intro M hM
    have hmem : M ∈ P₁.support := hM
    rw [hP1, PMF.mem_support_map_iff] at hmem
    obtain ⟨N, hNsupp, hNM⟩ := hmem
    have hNodd : N % 2 = 1 := (logUnifOdd_support_le hhi1 hNsupp).1
    subst hNM
    exact ⟨passLoc_odd _ _ hNodd, passLoc_le_cast _ _ hx⟩
  -- Summability + total mass of the two real densities.
  have hg : Summable (fun v => (P₁ v).toReal) :=
    ENNReal.summable_toReal (by rw [P₁.tsum_coe]; exact ENNReal.one_ne_top)
  have hh : Summable (fun v => (P₂ v).toReal) :=
    ENNReal.summable_toReal (by rw [P₂.tsum_coe]; exact ENNReal.one_ne_top)
  have hsg : ∑' v, (P₁ v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v => P₁.apply_ne_top v), P₁.tsum_coe]; simp
  have hsh : ∑' v, (P₂ v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun v => P₂.apply_ne_top v), P₂.tsum_coe]; simp
  have hf : Summable (fun v => (P₁ v).toReal - (P₂ v).toReal) := hg.sub hh
  have hsf : ∑' v, ((P₁ v).toReal - (P₂ v).toReal) = 0 := by
    rw [hg.tsum_sub hh, hsg, hsh]; ring
  refine ⟨{M : ℕ | M % 2 = 1 ∧ (M : ℝ) ≤ x ∧ (P₂ M).toReal ≤ (P₁ M).toReal}, ?_, ?_⟩
  · intro M hM
    exact ⟨hM.1, by have := hM.1; omega, hM.2.1⟩
  · set E := {M : ℕ | M % 2 = 1 ∧ (M : ℝ) ≤ x ∧ (P₂ M).toReal ≤ (P₁ M).toReal} with hEdef
    -- event masses ↔ base-measure expectations
    have hEexp : ∀ μ : PMF ℕ,
        ∑' v, Set.indicator E (fun w => (μ w).toReal) v = μ.expect (Set.indicator E 1) := by
      intro μ
      unfold PMF.expect
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]; simp
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]; simp
    have hD1 : ∑' v, Set.indicator E (fun w => (P₁ w).toReal) v
        = (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
            (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
      rw [hEexp P₁, hP1, expect_map_indicator]
    have hD2 : ∑' v, Set.indicator E (fun w => (P₂ w).toReal) v
        = (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
            (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) := by
      rw [hEexp P₂, hP2, expect_map_indicator]
    -- pointwise Hahn identity: `|g − h| = 2·(𝟙_E g − 𝟙_E h) − (g − h)`
    have key : ∀ v, |(P₁ v).toReal - (P₂ v).toReal|
        = 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
               - Set.indicator E (fun w => (P₂ w).toReal) v)
          - ((P₁ v).toReal - (P₂ v).toReal) := by
      intro v
      by_cases hv : v ∈ E
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv,
            abs_of_nonneg (by have := hv.2.2; linarith)]; ring
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv]
        have hle : (P₁ v).toReal ≤ (P₂ v).toReal := by
          by_cases hox : v % 2 = 1 ∧ (v : ℝ) ≤ x
          · have hc : ¬ ((P₂ v).toReal ≤ (P₁ v).toReal) := fun hc => hv ⟨hox.1, hox.2, hc⟩
            linarith [not_le.mp hc]
          · have h0 : P₁ v = 0 := by
              by_contra hne; exact hox (hsupp1 v hne)
            rw [h0]; simp
        rw [abs_of_nonpos (by linarith)]; ring
    have hIndG : Summable (Set.indicator E (fun w => (P₁ w).toReal)) := hg.indicator E
    have hIndH : Summable (Set.indicator E (fun w => (P₂ w).toReal)) := hh.indicator E
    have hFsum : Summable (fun v => 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                    - Set.indicator E (fun w => (P₂ w).toReal) v)) :=
      Summable.mul_left 2 (hIndG.sub hIndH)
    calc PMF.dTV P₁ P₂
        = ∑' v, |(P₁ v).toReal - (P₂ v).toReal| := rfl
      _ = ∑' v, (2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                      - Set.indicator E (fun w => (P₂ w).toReal) v)
                 - ((P₁ v).toReal - (P₂ v).toReal)) := tsum_congr key
      _ = (∑' v, 2 * (Set.indicator E (fun w => (P₁ w).toReal) v
                      - Set.indicator E (fun w => (P₂ w).toReal) v))
          - ∑' v, ((P₁ v).toReal - (P₂ v).toReal) := hFsum.tsum_sub hf
      _ = 2 * (∑' v, Set.indicator E (fun w => (P₁ w).toReal) v)
          - 2 * (∑' v, Set.indicator E (fun w => (P₂ w).toReal) v) := by
            rw [tsum_mul_left, hIndG.tsum_sub hIndH, hsf]; ring
      _ = 2 * ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
               - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)) := by
            rw [hD1, hD2]; ring
      _ ≤ 2 * |(logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)
               - (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                  (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1)| := by
            gcongr; exact le_abs_self _

open Classical in

noncomputable def mainZ (x : ℝ) (E : Set ℕ) : ℝ :=
  ∑' M : ℕ, if Eprime x E M then
      (3 : ℝ) ^ mZero x * ((syracZ (mZero x)) (M : ZMod (3 ^ mZero x))).toReal / (M : ℝ)
    else 0

open Classical in
/-- The per-`n` summand of `approxMainTerm` (5.8): `∑_{ā∈𝒜⁽ⁿ⁻ᵐ⁰⁾} ∑_{M∈E'} ℙ(Aff_ā(N_y)=M)`, i.e. the
contribution of a single first-passage time `n ∈ I_y`. -/
noncomputable def perNTerm (x : ℝ) (E : Set ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
      (∑' N, if 3 ^ (n - mZero x) * N + fnat (n - mZero x) ā = M * 2 ^ pre ā (n - mZero x)
             then (logUnifOdd y (y ^ alpha)) N else 0).toReal
    else 0

/-- `approxMainTerm` is the sum of its per-`n` terms over `I_y` (definitional unfolding of (5.8)). -/
theorem approxMainTerm_eq_sum_perNTerm (x : ℝ) (E : Set ℕ) (y : ℝ) :
    approxMainTerm x E y = ∑ n ∈ Iy x y, perNTerm x E y n := rfl

/-- **Affine single-point selection** — the ENNReal core of Tao's (5.19).  The affine equation
`a·N + b = c` in `N` has at most one solution when `a > 0` (the map `N ↦ a·N + b` is injective), so if
`N₀` solves it the masked tsum collapses to the single mass `g N₀`. -/
theorem tsum_ite_affine_of_sol (a b c N₀ : ℕ) (ha : 0 < a) (hsol : a * N₀ + b = c)
    (g : ℕ → ℝ≥0∞) :
    (∑' N, if a * N + b = c then g N else 0) = g N₀ := by
  rw [tsum_eq_single N₀, ite_eq_left hsol]
  intro N hN
  rw [ite_eq_right]
  intro h
  exact hN (Nat.eq_of_mul_eq_mul_left ha (by omega))

/-- **Affine no-solution collapse** — if the affine equation `a·N + b = c` has no solution in `N`, the
masked tsum vanishes.  (Companion of `tsum_ite_affine_of_sol`.) -/
theorem tsum_ite_affine_of_nosol (a b c : ℕ) (g : ℕ → ℝ≥0∞)
    (hns : ∀ N, ¬ (a * N + b = c)) :
    (∑' N, if a * N + b = c then g N else 0) = 0 := by
  rw [tsum_congr (fun N => ite_eq_right (hns N)), tsum_zero]

theorem logUnifOdd_apply_toReal {lo hi : ℝ} (h : (logWindow lo hi).Nonempty) (N : ℕ) :
    (logUnifOdd lo hi N).toReal
      = if N ∈ logWindow lo hi then (N : ℝ)⁻¹ / windowMass lo hi else 0 := by
  rw [logUnifOdd_apply_of_nonempty h]
  by_cases hN : N ∈ logWindow lo hi
  · rw [ite_eq_left hN, ite_eq_left hN, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        windowMass]
    have hne : ∀ M ∈ logWindow lo hi, (M : ℝ≥0∞) ≠ 0 := by
      intro M hM
      simp only [logWindow, Finset.mem_filter] at hM
      have : M % 2 = 1 := hM.2.1
      simp only [ne_eq, Nat.cast_eq_zero]; omega
    congr 1
    rw [ENNReal.toReal_sum fun M hM => by
      rw [ne_eq, ENNReal.inv_eq_top, Nat.cast_eq_zero]; exact fun h0 => hne M hM (by simp [h0])]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [ite_eq_right hN, ite_eq_right hN]; simp

/-- Point-mass value on the window (the `ite_eq_left` case of `logUnifOdd_apply_toReal`). -/
theorem logUnifOdd_apply_toReal_of_mem {lo hi : ℝ} (h : (logWindow lo hi).Nonempty)
    {N : ℕ} (hN : N ∈ logWindow lo hi) :
    (logUnifOdd lo hi N).toReal = (N : ℝ)⁻¹ / windowMass lo hi := by
  rw [logUnifOdd_apply_toReal h, ite_eq_left hN]

open Classical in

theorem perNTerm_pointmass (x : ℝ) (E : Set ℕ) (y : ℝ) (n : ℕ) :
    perNTerm x E y n
      = ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
          if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
            (if 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
                ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) then
              (logUnifOdd y (y ^ alpha)
                ((M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā) / 3 ^ (n - mZero x))).toReal
            else 0)
          else 0 := by
  unfold perNTerm
  set k := n - mZero x with hk
  refine tsum_congr fun ā => tsum_congr fun M => ?_
  by_cases hcond : goodTuple x k ā ∧ Eprime x E M
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    set b := fnat k ā with hb
    set c := M * 2 ^ pre ā k with hc
    by_cases hsolv : 3 ^ k ∣ (c - b) ∧ b ≤ c
    · rw [ite_eq_left hsolv]
      obtain ⟨hdvd, hle⟩ := hsolv
      congr 1
      refine tsum_ite_affine_of_sol (3 ^ k) b c ((c - b) / 3 ^ k) (by positivity) ?_ _
      rw [Nat.mul_div_cancel' hdvd]; omega
    · rw [ite_eq_right hsolv,
          tsum_ite_affine_of_nosol (3 ^ k) b c _ (fun N hN => hsolv ⟨⟨N, by omega⟩, by omega⟩)]
      simp
  · rw [ite_eq_right hcond, ite_eq_right hcond]

-- **`mainZ` is `O(1)`** (`mainZ_bound`): stated and PROVED *below*, after `harmonic_to_Z` —
-- its proof runs Tao's a-posteriori route `Z ≍ (log(4/3)/2)·ℙ(Pass∈E) = O(1)` (p.26) through the
-- (5.19)/(5.20) reductions and Prop 5.2, all of which live later in this file.

open Classical in

noncomputable def perNHarmonic (x : ℝ) (E : Set ℕ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (n - mZero x) * ∑' (ā : Fin (n - mZero x) → ℕ), ∑' (M : ℕ),
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
        ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x)
    then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ) else 0

-- **(5.19) harmonic reduction `perNTerm_harmonic_approx`** (C9 leaf A) is decomposed and stated
-- *below*, after the rib-1 fiber machinery it consumes (`perNHarmonic_eq_sum_cn` → `perNHarmonic_le`)
-- and the `N*` sub-lemmas (`Nstar_odd`, `Nstar_mem_logWindow`).

open Classical in

noncomputable def harmZfine (x : ℝ) (E : Set ℕ) (n : ℕ) : ℝ :=
  ∑' M : ℕ, if Eprime x E M then
      (3 : ℝ) ^ (n - mZero x)
        * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal / (M : ℝ)
    else 0

open Classical in

noncomputable def cn (x : ℝ) (E : Set ℕ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) : ℝ :=
  (3 : ℝ) ^ (n - mZero x)
    * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0

open Classical in

theorem harmonic_reindex (x : ℝ) (E : Set ℕ) (q : ℕ) [NeZero q] (W : ZMod q → ℝ)
    (hsum : ∀ X : ZMod q,
      Summable (fun M : ℕ => if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)) :
    (∑' M : ℕ, if Eprime x E M then W (M : ZMod q) * (M : ℝ)⁻¹ else 0)
      = ∑ X : ZMod q, W X
          * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0 := by
  -- pull `W X` inside each class tsum, then swap `∑_X` past the tsum
  have hstep1 : (∑ X : ZMod q, W X
        * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
      = ∑' M : ℕ, ∑ X : ZMod q,
          W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
    calc (∑ X : ZMod q, W X
          * ∑' M : ℕ, if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
        = ∑ X : ZMod q, ∑' M : ℕ,
            W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl (fun X _ => (Summable.tsum_mul_left (W X) (hsum X)).symm)
      _ = ∑' M : ℕ, ∑ X : ZMod q,
            W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) :=
          (Summable.tsum_finsetSum (fun X _ => (hsum X).mul_left (W X))).symm
  rw [hstep1]
  refine tsum_congr (fun M => ?_)
  -- collapse the finite `∑_X`: only `X = (M : ZMod q)` contributes
  by_cases hEp : Eprime x E M
  · have : ∀ X : ZMod q,
        W X * (if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
          = if (M : ZMod q) = X then W X * (M : ℝ)⁻¹ else 0 := by
      intro X; by_cases hX : (M : ZMod q) = X
      · rw [ite_eq_left (And.intro hEp hX), ite_eq_left hX]
      · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX, mul_zero]
    rw [Finset.sum_congr rfl (fun X _ => this X),
      Finset.sum_ite_eq Finset.univ (M : ZMod q) (fun X => W X * (M : ℝ)⁻¹),
      ite_eq_left (Finset.mem_univ _), ite_eq_left hEp]
  · rw [ite_eq_right hEp]
    refine (Finset.sum_eq_zero (fun X _ => ?_)).symm
    rw [ite_eq_right (fun h => hEp h.1), mul_zero]

theorem class_window_ap_form {lo hi : ℝ} (hlo : 1 ≤ lo) {q : ℕ} (hq : 1 ≤ q)
    (hwide : (lo : ℝ) + (q : ℝ) + 1 ≤ hi) (X : ZMod q) :
    ∃ a count : ℕ,
      ((Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod q) = X)
        = (Finset.range count).image (fun i => a + q * i))
      ∧ lo ≤ (a : ℝ)
      ∧ (a : ℝ) + (q : ℝ) * (count : ℝ) ≤ hi + (q : ℝ) := by
  have hqpos : 0 < q := hq
  have : NeZero q := ⟨by omega⟩
  have hlopos : (0 : ℝ) < lo := by linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hhi : (0 : ℝ) ≤ hi := by linarith
  set ylo : ℕ := ⌈lo⌉₊ with hylodef
  set yhi : ℕ := ⌊hi⌋₊ with hyhidef
  have hylo_ge : lo ≤ (ylo : ℝ) := Nat.le_ceil lo
  have hylo_lt : (ylo : ℝ) < lo + 1 := Nat.ceil_lt_add_one hlopos.le
  have hyhi_le : (yhi : ℝ) ≤ hi := Nat.floor_le hhi
  have hyhi_gt : hi - 1 < (yhi : ℝ) := by
    have := Nat.lt_floor_add_one hi; rw [← hyhidef] at this; linarith
  -- residue
  set ρ : ℕ := X.val with hρdef
  have hρlt : ρ < q := ZMod.val_lt X
  have hZbridge : ∀ N : ℕ, ((N : ZMod q) = X) ↔ N % q = ρ := by
    intro N
    rw [show X = ((ρ : ℕ) : ZMod q) from (ZMod.natCast_zmod_val X).symm,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hρlt]
  -- least class element ≥ ylo (the AP start `a`)
  have hex : ∃ N, ylo ≤ N ∧ N % q = ρ := by
    refine ⟨ρ + q * ylo, ?_, ?_⟩
    · exact le_trans (Nat.le_mul_of_pos_left ylo hqpos) (Nat.le_add_left _ _)
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρlt]
  set a : ℕ := Nat.find hex with hadef
  obtain ⟨haylo, hamod⟩ : ylo ≤ a ∧ a % q = ρ := Nat.find_spec hex
  have ha_lt : a < ylo + q := by
    by_contra hcon
    push Not at hcon
    have hle : q ≤ a := by omega
    have hre : a - q + q = a := Nat.sub_add_cancel hle
    have h2 : (a - q) % q = ρ := by rw [← Nat.add_mod_right (a - q) q, hre]; exact hamod
    exact Nat.find_min hex (show a - q < a by omega) ⟨by omega, h2⟩
  have haR_ge : lo ≤ (a : ℝ) := le_trans hylo_ge (by exact_mod_cast haylo)
  -- `a ≤ yhi` from the width hypothesis (guarantees the class is nonempty)
  have ha_le_yhi : a ≤ yhi := by
    have haRlt : (a : ℝ) < lo + q := by
      have h1 : (a : ℝ) + 1 ≤ (ylo : ℝ) + q := by exact_mod_cast ha_lt
      linarith [hylo_lt]
    have : (a : ℝ) < (yhi : ℝ) := by linarith [hyhi_gt, hwide]
    exact_mod_cast Nat.le_of_lt (by exact_mod_cast this)
  set count : ℕ := (yhi - a) / q + 1 with hcountdef
  -- the class finset IS the AP `{a + q·i : i < count}`
  have hFeq : (Finset.Icc ylo yhi).filter (fun N : ℕ => (N : ZMod q) = X)
      = (Finset.range count).image (fun i => a + q * i) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Icc, hZbridge]
    constructor
    · rintro ⟨⟨hNylo, hNyhi⟩, hNmod⟩
      have haN : a ≤ N := Nat.find_min' hex ⟨hNylo, hNmod⟩
      have hdvd : q ∣ N - a := (Nat.modEq_iff_dvd' haN).mp (by
        show a % q = N % q; rw [hamod, hNmod])
      refine ⟨(N - a) / q, ?_, ?_⟩
      · have : (N - a) / q ≤ (yhi - a) / q := Nat.div_le_div_right (Nat.sub_le_sub_right hNyhi a)
        omega
      · rw [Nat.mul_div_cancel' hdvd]; omega
    · rintro ⟨i, hi, rfl⟩
      have hmod : (a + q * i) % q = ρ := by rw [Nat.add_mul_mod_self_left]; exact hamod
      have hile : i ≤ (yhi - a) / q := by omega
      have hmul : q * i ≤ yhi - a := by
        calc q * i ≤ q * ((yhi - a) / q) := Nat.mul_le_mul (le_refl q) hile
          _ = (yhi - a) / q * q := by ring
          _ ≤ yhi - a := Nat.div_mul_le_self _ _
      exact ⟨⟨by omega, by omega⟩, hmod⟩
  have hcount_lower : a + q * count ≤ yhi + q := by
    have hmul : q * ((yhi - a) / q) ≤ yhi - a := by
      calc q * ((yhi - a) / q) = (yhi - a) / q * q := by ring
        _ ≤ yhi - a := Nat.div_mul_le_self _ _
    have hexp : q * count = q * ((yhi - a) / q) + q := by rw [hcountdef]; ring
    omega
  refine ⟨a, count, hFeq, haR_ge, ?_⟩
  · have hcast : ((a + q * count : ℕ) : ℝ) = (a : ℝ) + (q : ℝ) * (count : ℝ) := by push_cast; ring
    have hle : ((a + q * count : ℕ) : ℝ) ≤ ((yhi + q : ℕ) : ℝ) := by exact_mod_cast hcount_lower
    rw [hcast] at hle
    push_cast at hle
    linarith [hyhi_le]

theorem harmonic_class_window_bound {lo hi : ℝ} (hlo : 1 ≤ lo) {q : ℕ} (hq : 1 ≤ q)
    (hwide : (lo : ℝ) + (q : ℝ) + 1 ≤ hi) (X : ZMod q) :
    (∑' M : ℕ, if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
      ≤ (q : ℝ)⁻¹ * Real.log ((hi + q) / lo) + 1 / lo := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlopos : (0 : ℝ) < lo := by linarith
  have hhipos : (0 : ℝ) < hi := by linarith
  obtain ⟨a, count, hAP, ha_ge, hend⟩ := class_window_ap_form hlo hq hwide X
  have haposR : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hlopos ha_ge
  have hcond : ∀ M : ℕ, (lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod q) = X)
      ↔ M ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod q) = X) := by
    intro M
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhipos.le]
    tauto
  have htsum : (∑' M : ℕ, if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0)
      = ∑ M ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod q) = X), (M : ℝ)⁻¹ := by
    rw [tsum_eq_sum (s := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod q) = X))
      (fun M hM => ite_eq_right (fun h => hM ((hcond M).mp h)))]
    exact Finset.sum_congr rfl (fun M hM => ite_eq_left ((hcond M).mpr hM))
  rw [htsum, hAP]
  have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
      a + q * i = a + q * j → i = j := fun i _ j _ h =>
    Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  rw [Finset.sum_image hinj]
  have hcast : ∀ i : ℕ, ((a + q * i : ℕ) : ℝ)⁻¹ = ((a : ℝ) + (q : ℝ) * (i : ℝ))⁻¹ := by
    intro i; push_cast; ring_nf
  rw [Finset.sum_congr rfl (fun i _ => hcast i)]
  have hharm := harmonic_ap_integral_bound haposR hqR count
  have hsum_le : (∑ i ∈ Finset.range count, ((a : ℝ) + (q : ℝ) * (i : ℝ))⁻¹)
      ≤ (q : ℝ)⁻¹ * Real.log (((a : ℝ) + (q : ℝ) * (count : ℝ)) / (a : ℝ)) + (a : ℝ)⁻¹ := by
    have h := (abs_le.mp hharm).2; linarith
  refine le_trans hsum_le ?_
  have hlog_le : Real.log (((a : ℝ) + (q : ℝ) * (count : ℝ)) / (a : ℝ))
      ≤ Real.log ((hi + q) / lo) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ haposR hlopos]
    nlinarith [mul_le_mul_of_nonneg_right hend hlopos.le,
      mul_le_mul_of_nonneg_left ha_ge (by positivity : (0 : ℝ) ≤ hi + (q : ℝ))]
  have hainv : (a : ℝ)⁻¹ ≤ 1 / lo := by rw [one_div]; exact inv_anti₀ hlopos ha_ge
  exact add_le_add (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hainv

theorem cn_window_size {x : ℝ} (hx : Real.exp 1024 ≤ x) {k m : ℕ} (hk : k ≤ nZero x) :
    2 * (3 : ℝ) ^ k + 2 ≤ Real.exp (-(Real.log x ^ (0.7 : ℝ))) * (4 / 3) ^ m * x ∧
    2 * (Real.exp (-(Real.log x ^ (0.7 : ℝ))) * (4 / 3) ^ m * x)
      ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ m * x ∧
    Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ m * x
      = Real.exp (2 * Real.log x ^ (0.7 : ℝ))
          * (Real.exp (-(Real.log x ^ (0.7 : ℝ))) * (4 / 3) ^ m * x) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1024 : ℝ)]) hx
  have hL1024 : (1024 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1024]; exact Real.log_le_log (Real.exp_pos _) hx
  set L := Real.log x with hLdef
  have hLpos : (0 : ℝ) < L := by linarith
  set t := L ^ (0.7 : ℝ) with htdef
  have ht1 : (1 : ℝ) ≤ t := by
    rw [htdef]
    calc (1 : ℝ) = (1 : ℝ) ^ (0.7 : ℝ) := (Real.one_rpow _).symm
      _ ≤ L ^ (0.7 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith : (1 : ℝ) ≤ L) (by norm_num)
  have htnn : (0 : ℝ) ≤ t := le_trans zero_le_one ht1
  have hxe : Real.exp L = x := Real.exp_log hxpos
  have hm1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  -- `hi = exp(2t)·lo`
  have hhieq : Real.exp t * (4 / 3) ^ m * x
      = Real.exp (2 * t) * (Real.exp (-t) * (4 / 3) ^ m * x) := by
    rw [show Real.exp (2 * t) * (Real.exp (-t) * (4 / 3 : ℝ) ^ m * x)
        = (Real.exp (2 * t) * Real.exp (-t)) * ((4 / 3 : ℝ) ^ m * x) by ring,
      ← Real.exp_add, show 2 * t + -t = t by ring]
    ring
  refine ⟨?_, ?_, hhieq⟩
  · -- (i) `2·3^k + 2 ≤ lo`
    have h3k : (3 : ℝ) ^ k ≤ x ^ ((1 : ℝ) / 5) :=
      le_trans (pow_le_pow_right₀ (by norm_num) hk) (three_pow_nZero_le hx1.le)
    have hx15_1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) :=
      calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 5) := (Real.one_rpow _).symm
        _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by norm_num) hx1.le (by norm_num)
    have hLsplit : L = t * L ^ (0.3 : ℝ) := by rw [htdef, ← Real.rpow_add hLpos]; norm_num
    have he1024 : (1024 : ℝ) ^ (0.3 : ℝ) = 8 := by
      rw [show (0.3 : ℝ) = (3 : ℝ) / 10 by norm_num,
        show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((10 : ℕ) : ℝ) * ((3 : ℝ) / 10) = ((3 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast]
      norm_num
    have hL03 : (8 : ℝ) ≤ L ^ (0.3 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1024) hL1024
        (by norm_num : (0 : ℝ) ≤ (0.3 : ℝ))
      rwa [he1024] at h
    have hkey1 : 8 * t ≤ L := by
      have hml := mul_le_mul_of_nonneg_left hL03 htnn
      nlinarith [hLsplit, hml]
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    have hkey : t + Real.log 4 ≤ 4 * L / 5 := by nlinarith [hkey1, hlog4, hL1024]
    have hx15e : x ^ ((1 : ℝ) / 5) = Real.exp (L * (1 / 5)) := by
      rw [Real.rpow_def_of_pos hxpos]
    have hstep : 4 * x ^ ((1 : ℝ) / 5) ≤ Real.exp (-t) * x := by
      have hlhs : 4 * x ^ ((1 : ℝ) / 5) = Real.exp (Real.log 4 + L * (1 / 5)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4), ← hx15e]
      have hrhs : Real.exp (-t) * x = Real.exp (-t + L) := by rw [Real.exp_add, hxe]
      rw [hlhs, hrhs]; exact Real.exp_le_exp.mpr (by linarith [hkey])
    have hlo_ge : Real.exp (-t) * x ≤ Real.exp (-t) * (4 / 3) ^ m * x := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_right (mul_pos (Real.exp_pos _) hxpos).le hm1
    have hcombine : 2 * (3 : ℝ) ^ k + 2 ≤ 4 * x ^ ((1 : ℝ) / 5) := by nlinarith [h3k, hx15_1]
    calc 2 * (3 : ℝ) ^ k + 2 ≤ 4 * x ^ ((1 : ℝ) / 5) := hcombine
      _ ≤ Real.exp (-t) * x := hstep
      _ ≤ Real.exp (-t) * (4 / 3) ^ m * x := hlo_ge
  · -- (ii) `2·lo ≤ hi`
    have hlopos : (0 : ℝ) < Real.exp (-t) * (4 / 3) ^ m * x :=
      mul_pos (mul_pos (Real.exp_pos _) (by positivity)) hxpos
    have hexp2 : (2 : ℝ) ≤ Real.exp (2 * t) := by
      have hlog2 : Real.log 2 ≤ 2 * t := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); nlinarith [ht1]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr hlog2
    rw [hhieq]; nlinarith [hlopos, hexp2]

noncomputable def X_cnBound : ℝ := Real.exp 1024

theorem cn_bound_at :
    ∀ x : ℝ, X_cnBound ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ 4 * (Real.log x) ^ (0.7 : ℝ) := by
  unfold X_cnBound
  intro x hx E hE y hy n hn X
  classical
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1024 : ℝ)]) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _)
      (le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 1024)) hx)
  have ht1 : (1 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) :=
    calc (1 : ℝ) = (1 : ℝ) ^ (0.7 : ℝ) := (Real.one_rpow _).symm
      _ ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_le_rpow (by norm_num) hL1 (by norm_num)
  -- fine scale `n − m₀`, modulus `q = 3^{n−m₀}` (kept explicit to match `cn` after unfolding)
  have hkn0 : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have hq1 : 1 ≤ 3 ^ (n - mZero x) := Nat.one_le_pow _ _ (by norm_num)
  have hqcast : ((3 ^ (n - mZero x) : ℕ) : ℝ) = (3 : ℝ) ^ (n - mZero x) := by push_cast; ring
  have h3kpos : (1 : ℝ) ≤ (3 : ℝ) ^ (n - mZero x) := one_le_pow₀ (by norm_num)
  -- window endpoints (byte-identical to `Eprime`'s (5.10) bounds)
  obtain ⟨hS1, hS2, hhieq⟩ := cn_window_size hx hkn0 (m := mZero x)
  set lo := Real.exp (-(Real.log x ^ (0.7 : ℝ))) * (4 / 3) ^ mZero x * x with hlodef
  set hi := Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x with hidef
  have hlopos : (0 : ℝ) < lo := by nlinarith [hS1, h3kpos]
  have hhipos : (0 : ℝ) < hi := by nlinarith [hS1, hS2, h3kpos]
  have hlo1 : (1 : ℝ) ≤ lo := by nlinarith [hS1, h3kpos]
  have hQle_lo : (3 : ℝ) ^ (n - mZero x) ≤ lo := by nlinarith [hS1, h3kpos]
  have hwide : lo + ((3 ^ (n - mZero x) : ℕ) : ℝ) + 1 ≤ hi := by
    rw [hqcast]; nlinarith [hS1, hS2, h3kpos]
  -- the residue-class harmonic window bound (integral test)
  have hwin := harmonic_class_window_bound hlo1 hq1 hwide X
  -- termwise domination: `Eprime`-mask ≤ window-mask (explicit lambdas; `le_trans` bridges by defeq)
  have hf_nonneg : ∀ M : ℕ,
      0 ≤ (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0) := by
    intro M; split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg M)
    · exact le_rfl
  have hdom : ∀ M : ℕ,
      (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0)
        ≤ (if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X
            then (M : ℝ)⁻¹ else 0) := by
    intro M
    by_cases hA : Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
    · have hwc : lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X := by
        refine ⟨?_, ?_, hA.2⟩
        · rw [hlodef]; exact hA.1.2.2.2.1
        · rw [hidef]; exact hA.1.2.2.2.2
      rw [ite_eq_left hA, ite_eq_left hwc]
    · rw [ite_eq_right hA]; split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg M)
      · exact le_rfl
  have hg_summ : Summable (fun M : ℕ =>
      if lo ≤ (M : ℝ) ∧ (M : ℝ) ≤ hi ∧ (M : ZMod (3 ^ (n - mZero x))) = X
        then (M : ℝ)⁻¹ else 0) := by
    refine summable_of_ne_finset_zero
      (s := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun M : ℕ => (M : ZMod (3 ^ (n - mZero x))) = X))
      (fun b hb => ?_)
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hb (by
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhipos.le]
      exact ⟨⟨h1, h2⟩, h3⟩)
  have hf_summ : Summable (fun M : ℕ =>
      if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0) :=
    Summable.of_nonneg_of_le hf_nonneg hdom hg_summ
  have hcore := le_trans (hf_summ.tsum_le_tsum hdom hg_summ) hwin
  -- assemble: `cn = q·∑ ≤ q·(window bound) ≤ 4 log^{0.7}x`
  have hQne : (3 : ℝ) ^ (n - mZero x) ≠ 0 := by positivity
  have hQdivlo : (3 : ℝ) ^ (n - mZero x) / lo ≤ 1 := (div_le_one hlopos).mpr hQle_lo
  have hlo_le_hi : lo ≤ hi := by nlinarith [hS2, hlopos]
  have hnum : hi + (3 : ℝ) ^ (n - mZero x) ≤ 2 * hi := by nlinarith [le_trans hQle_lo hlo_le_hi]
  have hfrac : (hi + (3 : ℝ) ^ (n - mZero x)) / lo ≤ 2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ)) := by
    rw [div_le_iff₀ hlopos]
    calc hi + (3 : ℝ) ^ (n - mZero x) ≤ 2 * hi := hnum
      _ = 2 * (Real.exp (2 * Real.log x ^ (0.7 : ℝ)) * lo) := by rw [hhieq]
      _ = 2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ)) * lo := by ring
  have hlogbound : Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo)
      ≤ Real.log 2 + 2 * Real.log x ^ (0.7 : ℝ) := by
    have hpos : (0 : ℝ) < (hi + (3 : ℝ) ^ (n - mZero x)) / lo := by positivity
    calc Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo)
        ≤ Real.log (2 * Real.exp (2 * Real.log x ^ (0.7 : ℝ))) := Real.log_le_log hpos hfrac
      _ = Real.log 2 + 2 * Real.log x ^ (0.7 : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have harith : (3 : ℝ) ^ (n - mZero x)
        * (((3 ^ (n - mZero x) : ℕ) : ℝ)⁻¹
            * Real.log ((hi + ((3 ^ (n - mZero x) : ℕ) : ℝ)) / lo) + 1 / lo)
      = Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo) + (3 : ℝ) ^ (n - mZero x) / lo := by
    rw [hqcast, mul_add, ← mul_assoc, mul_inv_cancel₀ hQne, one_mul, mul_one_div]
  rw [cn]
  calc (3 : ℝ) ^ (n - mZero x)
        * (∑' M, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X then (M : ℝ)⁻¹ else 0))
      ≤ (3 : ℝ) ^ (n - mZero x)
          * (((3 ^ (n - mZero x) : ℕ) : ℝ)⁻¹
              * Real.log ((hi + ((3 ^ (n - mZero x) : ℕ) : ℝ)) / lo) + 1 / lo) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = Real.log ((hi + (3 : ℝ) ^ (n - mZero x)) / lo) + (3 : ℝ) ^ (n - mZero x) / lo := harith
    _ ≤ 4 * Real.log x ^ (0.7 : ℝ) := by nlinarith [hlogbound, hQdivlo, hlog2, ht1]

noncomputable def X_mZeroLin : ℝ := Real.exp 200000

theorem mZero_ge_lin_at :
    ∀ x : ℝ, X_mZeroLin ≤ x → (1 / 200000 : ℝ) * Real.log x ≤ (mZero x : ℝ) := by
  unfold X_mZeroLin
  intro x hx
  have hL : (200000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 200000]; exact Real.log_le_log (Real.exp_pos _) hx
  have ha1 : (alpha - 1) / 100 = (1 : ℝ) / 100000 := by unfold alpha; norm_num
  have hlt : (alpha - 1) / 100 * Real.log x < (mZero x : ℝ) + 1 := by
    unfold mZero; exact Nat.lt_floor_add_one _
  rw [ha1] at hlt
  linarith

open Classical in
/-- Each residue-class harmonic sum `∑_{M∈E', M≡X} 1/M` is summable: `E'` bounds `M` to the finite
window `[·, ⌊exp(log^{0.7}x)(4/3)^{m₀}x⌋]` (`Eprime`'s upper bound), so the support is finite. -/
theorem cn_class_summable (x : ℝ) (E : Set ℕ) (q : ℕ) (X : ZMod q) :
    Summable (fun M : ℕ => if Eprime x E M ∧ (M : ZMod q) = X then (M : ℝ)⁻¹ else 0) := by
  classical
  refine summable_of_ne_finset_zero
    (s := Finset.range
      (⌊Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x⌋₊ + 1)) (fun b hb => ?_)
  rw [ite_eq_right]
  rintro ⟨hEp, _⟩
  refine hb (Finset.mem_range.mpr ?_)
  have hble : (b : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := hEp.2.2.2.2
  have := Nat.le_floor hble
  omega

open Classical in

theorem harmZfine_eq_sum_cn (x : ℝ) (E : Set ℕ) (n : ℕ) :
    harmZfine x E n
      = ∑ X : ZMod (3 ^ (n - mZero x)), ((syracZ (n - mZero x)) X).toReal * cn x E n X := by
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  have hreindex := harmonic_reindex x E (3 ^ (n - mZero x))
    (fun X => (3 : ℝ) ^ (n - mZero x) * ((syracZ (n - mZero x)) X).toReal)
    (fun X => cn_class_summable x E _ X)
  rw [harmZfine]
  have hconv : (∑' M : ℕ, if Eprime x E M then
        (3 : ℝ) ^ (n - mZero x)
          * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal / (M : ℝ) else 0)
      = ∑' M : ℕ, if Eprime x E M then
        ((3 : ℝ) ^ (n - mZero x)
          * ((syracZ (n - mZero x)) (M : ZMod (3 ^ (n - mZero x)))).toReal) * (M : ℝ)⁻¹ else 0 := by
    refine tsum_congr (fun M => ?_)
    by_cases h : Eprime x E M
    · rw [ite_eq_left h, ite_eq_left h, div_eq_mul_inv]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hconv, hreindex]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [cn]; ring

open Classical in

theorem mainZ_eq_sum_fiber_cn (x : ℝ) (E : Set ℕ) (n : ℕ) (hmn : mZero x ≤ n - mZero x) :
    mainZ x E
      = ∑ X : ZMod (3 ^ (n - mZero x)),
          ((3 : ℝ) ^ ((mZero x : ℤ) - ((n - mZero x : ℕ) : ℤ))
              * ((syracZ (mZero x))
                  (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x)) X)).toReal)
            * cn x E n X := by
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  have hreindex := harmonic_reindex x E (3 ^ (n - mZero x))
    (fun X => (3 : ℝ) ^ mZero x
      * ((syracZ (mZero x)) (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x)) X)).toReal)
    (fun X => cn_class_summable x E _ X)
  rw [mainZ]
  have hconv : (∑' M : ℕ, if Eprime x E M then
        (3 : ℝ) ^ mZero x * ((syracZ (mZero x)) (M : ZMod (3 ^ mZero x))).toReal / (M : ℝ) else 0)
      = ∑' M : ℕ, if Eprime x E M then
        ((3 : ℝ) ^ mZero x * ((syracZ (mZero x))
          (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x))
            (M : ZMod (3 ^ (n - mZero x))))).toReal) * (M : ℝ)⁻¹ else 0 := by
    refine tsum_congr (fun M => ?_)
    by_cases h : Eprime x E M
    · rw [ite_eq_left h, ite_eq_left h, div_eq_mul_inv,
        map_natCast (ZMod.castHom (pow_dvd_pow 3 hmn) (ZMod (3 ^ mZero x))) M]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hconv, hreindex]
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [cn]
  have h3 : (3 : ℝ) ^ mZero x
      = (3 : ℝ) ^ ((mZero x : ℤ) - ((n - mZero x : ℕ) : ℤ)) * (3 : ℝ) ^ (n - mZero x) := by
    rw [← zpow_natCast (3 : ℝ) (n - mZero x), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← zpow_natCast (3 : ℝ) (mZero x)]
    congr 1; ring
  rw [h3]; ring

/-- `c_n(X) ≥ 0` — it is `3^{n−m₀}` times a `tsum` of nonnegative masked reciprocals. -/
theorem cn_nonneg (x : ℝ) (E : Set ℕ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    0 ≤ cn x E n X := by
  classical
  rw [cn]
  refine mul_nonneg (by positivity) (tsum_nonneg (fun M => ?_))
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg M)
  · exact le_rfl

theorem harmZfine_sub_mainZ_le_osc {x : ℝ} {E : Set ℕ} {n : ℕ} (hmn : mZero x ≤ n - mZero x)
    {Ccn : ℝ}
    (hcn : ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ Ccn * Real.log x ^ (0.7 : ℝ)) :
    |harmZfine x E n - mainZ x E|
      ≤ (Ccn * Real.log x ^ (0.7 : ℝ))
          * osc (mZero x) (n - mZero x) hmn (fun Y => ((syracZ (n - mZero x)) Y).toReal) := by
  rw [harmZfine_eq_sum_cn, mainZ_eq_sum_fiber_cn x E n hmn, osc_syracZ_eq_sum_dev hmn,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun X _ => ?_))
  rw [← sub_mul, abs_mul, mul_comm (Ccn * Real.log x ^ (0.7 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (cn_nonneg x E n X)]
  exact hcn X

open Classical in

noncomputable def perNGoodMass (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) : ℝ :=
  ∑' ā : Fin (n - mZero x) → ℕ,
    if goodTuple x (n - mZero x) ā
        ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
      then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0

open Classical in

theorem perNGoodMass_eq_iid (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    perNGoodMass x n X
      = ∑' ā : Fin (n - mZero x) → ℕ,
          if goodTuple x (n - mZero x) ā
              ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                  * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
            then ((geomHalf.iid (n - mZero x)) ā).toReal else 0 := by
  rw [perNGoodMass]
  refine tsum_congr fun ā => ?_
  by_cases h : goodTuple x (n - mZero x) ā
      ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
  · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1.1,
      ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]

open Classical in
/-- **`syracZ` marginal in `fnat`-pushforward form.**  `syracZ k = (geomHalf.iid k).map (ā ↦
(fnat ā)·2^{−pre ā})` (`syracZ_eq_rev_fnat`), so its real mass at `X` is the iid mass summed over the
fiber `{ā | (fnat ā)·2^{−pre ā} = X}`. -/
theorem syracZ_toReal_eq_tsum_fnat (x : ℝ) (n : ℕ) (X : ZMod (3 ^ (n - mZero x))) :
    ((syracZ (n - mZero x)) X).toReal
      = ∑' ā : Fin (n - mZero x) → ℕ,
          if (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                  * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
            then ((geomHalf.iid (n - mZero x)) ā).toReal else 0 := by
  rw [syracZ_eq_rev_fnat, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun ā => by split_ifs; exacts [PMF.apply_ne_top _ _, ENNReal.zero_ne_top])]
  refine tsum_congr fun ā => ?_
  by_cases h : (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
      * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun he => h he.symm), ite_eq_right h, ENNReal.toReal_zero]

/-- Summability of the `syracZ`-fiber iid mass (bounded above by the full iid mass, which sums to 1). -/
theorem iid_fiber_summable (k : ℕ) (P : (Fin k → ℕ) → Prop) [DecidablePred P] :
    Summable (fun ā : Fin k → ℕ => if P ā then ((geomHalf.iid k) ā).toReal else 0) := by
  refine Summable.of_nonneg_of_le (fun ā => by positivity) (fun ā => ?_)
    (ENNReal.summable_toReal (by rw [(geomHalf.iid k).tsum_coe]; exact ENNReal.one_ne_top))
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- `2` is a unit mod `3^k` (coprime), so `2·2⁻¹ = 1` there. -/
theorem two_mul_inv_zmod_three_pow (k : ℕ) :
    (2 : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [show (2 : ZMod (3 ^ k)) = ((2 : ℕ) : ZMod (3 ^ k)) from by norm_cast,
    ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right k (by decide)

theorem solvable_iff_fmapZ (k : ℕ) [NeZero (3 ^ k)] (ā : Fin k → ℕ) (M : ℕ)
    (hguard : fnat k ā ≤ M * 2 ^ pre ā k) :
    (3 ^ k ∣ (M * 2 ^ pre ā k - fnat k ā))
      ↔ (M : ZMod (3 ^ k))
          = (fnat k ā : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k := by
  have hunit := two_mul_inv_zmod_three_pow k
  -- divisibility ↔ ZMod equality of the naturals
  have hdvd_iff : (3 ^ k ∣ (M * 2 ^ pre ā k - fnat k ā))
      ↔ (fnat k ā : ZMod (3 ^ k)) = ((M * 2 ^ pre ā k : ℕ) : ZMod (3 ^ k)) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hguard]
  rw [hdvd_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- `(fnat) = (M)·2^pre  ↔  (M) = (fnat)·(2⁻¹)^pre`
  constructor
  · intro h
    rw [h, mul_assoc, ← mul_pow, hunit, one_pow, mul_one]
  · intro h
    rw [h, mul_assoc, ← mul_pow, mul_comm (2 : ZMod (3 ^ k))⁻¹ 2, hunit, one_pow, mul_one]

theorem perNHarmonic_eq_sum_cn (x : ℝ) (E : Set ℕ) (n : ℕ)
    (hx : Real.exp 1024 ≤ x) (hkn : n - mZero x ≤ nZero x) :
    perNHarmonic x E n
      = ∑ X : ZMod (3 ^ (n - mZero x)), perNGoodMass x n X * cn x E n X := by
  classical
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  -- every `M ∈ E'` dominates the modulus: `3^{n−m₀} ≤ M` (window floor, `cn_window_size` (i))
  have h3kM : ∀ M : ℕ, Eprime x E M → 3 ^ (n - mZero x) ≤ M := by
    intro M hEp
    have hlo := (cn_window_size hx hkn (m := mZero x)).1
    have hMlo := hEp.2.2.2.1
    have h3R : ((3 ^ (n - mZero x) : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      linarith [pow_pos (show (0 : ℝ) < 3 by norm_num) (n - mZero x)]
    exact_mod_cast h3R
  -- so the ℕ-affine size guard is automatic on `E'`
  have hguard : ∀ (ā : Fin (n - mZero x) → ℕ) (M : ℕ), Eprime x E M →
      fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) := fun ā M hEp =>
    le_trans (fnat_lt_pow_mul (n - mZero x) ā).le
      (Nat.mul_le_mul (h3kM M hEp) le_rfl)
  -- LHS: solvability mask → residue fiber (`solvable_iff_fmapZ`), inner `M`-sum factors
  have hLHS : perNHarmonic x E n
      = (3 : ℝ) ^ (n - mZero x) * ∑' ā : Fin (n - mZero x) → ℕ,
          (if goodTuple x (n - mZero x) ā then
              ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
                * ∑' M : ℕ, (if Eprime x E M
                    ∧ (M : ZMod (3 ^ (n - mZero x)))
                        = (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)
                  then (M : ℝ)⁻¹ else 0)
            else 0) := by
    rw [perNHarmonic]
    congr 1
    refine tsum_congr fun ā => ?_
    by_cases hg : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left hg, ← tsum_mul_left]
      refine tsum_congr fun M => ?_
      by_cases hEp : Eprime x E M
      · by_cases hc : (M : ZMod (3 ^ (n - mZero x)))
            = (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x)
        · rw [ite_eq_left ⟨hg, hEp,
              (solvable_iff_fmapZ (n - mZero x) ā M (hguard ā M hEp)).mpr hc,
              hguard ā M hEp⟩, ite_eq_left ⟨hEp, hc⟩, div_eq_mul_inv]
        · rw [ite_eq_right (fun h =>
              hc ((solvable_iff_fmapZ (n - mZero x) ā M (hguard ā M hEp)).mp h.2.2.1)),
            ite_eq_right (fun h => hc h.2), mul_zero]
      · rw [ite_eq_right (fun h => hEp h.2.1), ite_eq_right (fun h => hEp h.1), mul_zero]
    · rw [ite_eq_right hg]
      exact (tsum_congr fun M => ite_eq_right (fun h => hg h.1)).trans tsum_zero
  -- summability of the good-restricted fiber (via the iid form, `iid_fiber_summable`)
  have hsummG : ∀ X : ZMod (3 ^ (n - mZero x)),
      Summable (fun ā : Fin (n - mZero x) → ℕ =>
        if goodTuple x (n - mZero x) ā
            ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0) := by
    intro X
    refine (iid_fiber_summable (n - mZero x)
      (fun ā => goodTuple x (n - mZero x) ā
        ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X)).congr fun ā => ?_
    by_cases h : goodTuple x (n - mZero x) ā
        ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
    · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1.1,
        ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  -- RHS termwise: push `cn X` into the `ā`-tsum of `perNGoodMass X`
  have hRHS : ∀ X : ZMod (3 ^ (n - mZero x)),
      perNGoodMass x n X * cn x E n X
        = ∑' ā : Fin (n - mZero x) → ℕ,
            (if goodTuple x (n - mZero x) ā
                ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                    * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
              then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
            * ((3 : ℝ) ^ (n - mZero x)
                * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                    then (M : ℝ)⁻¹ else 0)) := by
    intro X
    rw [perNGoodMass, cn, ← tsum_mul_right]
  rw [hLHS, Finset.sum_congr rfl (fun X _ => hRHS X),
    (Summable.tsum_finsetSum (fun (X : ZMod (3 ^ (n - mZero x))) _ =>
      (hsummG X).mul_right ((3 : ℝ) ^ (n - mZero x)
        * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
            then (M : ℝ)⁻¹ else 0)))).symm, ← tsum_mul_left]
  refine tsum_congr fun ā => ?_
  by_cases hg : goodTuple x (n - mZero x) ā
  · -- collapse the finite `∑_X`: only `X = F ā` survives
    have hterm : ∀ X : ZMod (3 ^ (n - mZero x)),
        (if goodTuple x (n - mZero x) ā
            ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
                * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
          * ((3 : ℝ) ^ (n - mZero x)
              * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                  then (M : ℝ)⁻¹ else 0))
        = if (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
              * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
          then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
              * ((3 : ℝ) ^ (n - mZero x)
                  * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                      then (M : ℝ)⁻¹ else 0))
          else 0 := by
      intro X
      by_cases hX : (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
      · rw [ite_eq_left ⟨hg, hX⟩, ite_eq_left hX]
      · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX, zero_mul]
    rw [ite_eq_left hg, Finset.sum_congr rfl (fun X _ => hterm X),
      Finset.sum_ite_eq Finset.univ
        ((fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
          * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x))
        (fun X => ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹
          * ((3 : ℝ) ^ (n - mZero x)
              * ∑' M : ℕ, (if Eprime x E M ∧ (M : ZMod (3 ^ (n - mZero x))) = X
                  then (M : ℝ)⁻¹ else 0))),
      ite_eq_left (Finset.mem_univ _)]
    ring
  · rw [ite_eq_right hg, mul_zero]
    exact (Finset.sum_eq_zero fun X _ => by
      rw [ite_eq_right (fun h => hg h.1), zero_mul]).symm

/-- On a positive tuple every nonempty prefix sum is `≥ 1` (the `i = 0` summand already is). -/
theorem pre_pos {k : ℕ} (hk : 0 < k) (ā : Fin k → ℕ) (hpos : ∀ i, 1 ≤ ā i) {m : ℕ}
    (hm : 1 ≤ m) : 1 ≤ pre ā m := by
  have hs := Finset.single_le_sum (f := fun i => if h : i < k then ā ⟨i, h⟩ else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < m by omega))
  rw [pre]
  refine le_trans ?_ hs
  rw [dite_eq_left hk]
  exact hpos _

/-- **`fnat` is odd** for `k ≥ 1` on positive tuples: the `m = 0` summand is `3^{k−1}·2^{pre ā 0} =
3^{k−1}` (odd), and every `m ≥ 1` summand carries `2^{pre ā m}` with `pre ā m ≥ ā₀ ≥ 1` (even). -/
theorem fnat_odd {k : ℕ} (hk : 1 ≤ k) (ā : Fin k → ℕ) (hpos : ∀ i, 1 ≤ ā i) :
    fnat k ā % 2 = 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [fnat, Finset.sum_range_succ']
  have h0 : pre ā 0 = 0 := by simp [pre]
  have htail : 2 ∣ ∑ m ∈ Finset.range k', 3 ^ (k' + 1 - 1 - (m + 1)) * 2 ^ pre ā (m + 1) := by
    refine Finset.dvd_sum fun m _ => Dvd.dvd.mul_left ?_ _
    exact dvd_pow_self 2 (by have := pre_pos (Nat.succ_pos k') ā hpos (m := m + 1) (by omega); omega)
  have hodd : (3 ^ (k' + 1 - 1 - 0) * 2 ^ pre ā 0) % 2 = 1 := by
    rw [h0, pow_zero, mul_one, Nat.pow_mod]; norm_num
  obtain ⟨t, ht⟩ := htail
  omega

theorem Nstar_odd {k : ℕ} (ā : Fin k → ℕ) (hpos : ∀ i, 1 ≤ ā i) {M : ℕ} (hM : M % 2 = 1)
    (hdvd : 3 ^ k ∣ (M * 2 ^ pre ā k - fnat k ā)) (hle : fnat k ā ≤ M * 2 ^ pre ā k) :
    ((M * 2 ^ pre ā k - fnat k ā) / 3 ^ k) % 2 = 1 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · subst hk0
    have h0 : pre ā 0 = 0 := by simp [pre]
    have hf0 : fnat 0 ā = 0 := by simp [fnat]
    simpa [h0, hf0] using hM
  · obtain ⟨N, hN⟩ := hdvd
    rw [hN, Nat.mul_div_cancel_left N (by positivity)]
    have heq : 3 ^ k * N + fnat k ā = M * 2 ^ pre ā k := by omega
    have hf := fnat_odd hk1 ā hpos
    have h3 : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hNprod : (3 ^ k * N) % 2 = N % 2 := by
      rw [Nat.mul_mod, h3, one_mul]; omega
    obtain ⟨c, hc⟩ := (dvd_pow_self 2
      (by have := pre_pos hk1 ā hpos (m := k) hk1; omega : pre ā k ≠ 0)).mul_left M
    omega

/-- The `Nstar_mem_logWindow` cutoff (X-chase): witness copied verbatim from its proof. -/
noncomputable def X_NstarWindow : ℝ := max (Real.exp 1073741824) X_twoMZero

-- HEARTBEAT: one large log-arithmetic assembly (window bounds × margin rpow algebra × casts); the
-- many linarith/nlinarith/positivity calls exhaust the default per-declaration budget cumulatively.
set_option maxHeartbeats 1600000 in
open Classical in

theorem Nstar_mem_logWindow_atX :
    ∀ x : ℝ, X_NstarWindow ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
        ∀ ā : Fin (n - mZero x) → ℕ, goodTuple x (n - mZero x) ā →
          ∀ M : ℕ, M % 2 = 1 →
            Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x ≤ (M : ℝ) →
            (M : ℝ) ≤ Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x →
            3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā) →
            fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) →
            ((M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā) / 3 ^ (n - mZero x))
              ∈ logWindow y (y ^ alpha) := by
  classical
  have htwo := two_mZero_le_of_mem_Iy_at
  set x₁ : ℝ := X_twoMZero with hx₁def
  rw [show X_NstarWindow = max (Real.exp 1073741824) x₁ from rfl]
  intro x hx y hy n hn ā hg M hModd hMlo hMhi hdvd hle
  have hxbig : Real.exp 1073741824 ≤ x := le_trans (le_max_left _ _) hx
  have hxx1 : x₁ ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxbig
  have hL : (1073741824 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1073741824]; exact Real.log_le_log (Real.exp_pos _) hxbig
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hy0 : (0 : ℝ) < y := by
    rcases (by simpa [Set.mem_insert_iff] using hy : y = x ^ alpha ∨ y = x ^ alpha ^ 2) with h | h <;>
      rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have hx1024 : Real.exp 1024 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hxbig
  -- `E'` dominates the modulus (window floor), so the guard is comfortable: `2·fnat ≤ M·2^{pre}`
  obtain ⟨hS1, -, -⟩ := cn_window_size hx1024 hkn (m := mZero x)
  have hMposR : (0 : ℝ) < (M : ℝ) := by
    have h32 : (0 : ℝ) < 2 * (3 : ℝ) ^ (n - mZero x) + 2 := by positivity
    linarith [hS1, hMlo]
  have hM3nat : 2 * 3 ^ (n - mZero x) ≤ M := by
    have hR : ((2 * 3 ^ (n - mZero x) : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith [hS1, hMlo]
    exact_mod_cast hR
  have hf2 : 2 * fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) :=
    calc 2 * fnat (n - mZero x) ā
        ≤ (2 * 3 ^ (n - mZero x)) * 2 ^ pre ā (n - mZero x) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul le_rfl (fnat_lt_pow_mul _ ā).le
      _ ≤ M * 2 ^ pre ā (n - mZero x) := Nat.mul_le_mul hM3nat le_rfl
  have hf2R : 2 * (fnat (n - mZero x) ā : ℝ) ≤ (M : ℝ) * 2 ^ pre ā (n - mZero x) := by
    exact_mod_cast hf2
  -- rpow margin arithmetic: `log^{0.8}·log(4/3) ≥ log^{0.7} + log^{0.6}·log 2 + log 2`
  have ht6nn : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht7nn : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht8nn : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLpos.le _
  have ht61 : (1 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) :=
    calc (1 : ℝ) = (1 : ℝ) ^ (0.6 : ℝ) := (Real.one_rpow _).symm
      _ ≤ Real.log x ^ (0.6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hL01 : (8 : ℝ) ≤ Real.log x ^ (0.1 : ℝ) := by
    have h8 : ((1073741824 : ℝ)) ^ ((0.1 : ℝ)) = 8 := by
      rw [show (1073741824 : ℝ) = (8 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast (8 : ℝ) 10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
        show ((10 : ℕ) : ℝ) * (0.1 : ℝ) = 1 by push_cast; norm_num, Real.rpow_one]
    have h := Real.rpow_le_rpow (by norm_num) hL (by norm_num : (0 : ℝ) ≤ (0.1 : ℝ))
    rwa [h8] at h
  have hsplit87 : Real.log x ^ (0.1 : ℝ) * Real.log x ^ (0.7 : ℝ) = Real.log x ^ (0.8 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hsplit76 : Real.log x ^ (0.1 : ℝ) * Real.log x ^ (0.6 : ℝ) = Real.log x ^ (0.7 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hl43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hl43_lb : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h34 : Real.log (3 / 4 : ℝ) ≤ 3 / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log ((3 / 4 : ℝ)⁻¹) = -Real.log (3 / 4 : ℝ) := Real.log_inv _
    rw [show ((3 / 4 : ℝ)⁻¹) = (4 / 3 : ℝ) by norm_num] at hinv
    linarith
  have hA : 8 * Real.log x ^ (0.7 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := by
    rw [← hsplit87]; exact mul_le_mul_of_nonneg_right hL01 ht7nn
  have hB : 8 * Real.log x ^ (0.6 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := by
    rw [← hsplit76]; exact mul_le_mul_of_nonneg_right hL01 ht6nn
  have hD : Real.log x ^ (0.6 : ℝ) * Real.log 2 ≤ Real.log x ^ (0.6 : ℝ) :=
    mul_le_of_le_one_right ht6nn hlog2le1
  have hE : Real.log x ^ (0.8 : ℝ) * (1 / 4) ≤ Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) :=
    mul_le_mul_of_nonneg_left hl43_lb ht8nn
  have hmargin : Real.log x ^ (0.7 : ℝ) + Real.log x ^ (0.6 : ℝ) * Real.log 2 + Real.log 2
      ≤ Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) := by linarith
  -- `log M` window bounds
  have hlml : -Real.log x ^ (0.7 : ℝ) + (mZero x : ℝ) * Real.log (4 / 3) + Real.log x
      ≤ Real.log (M : ℝ) := by
    have hlopos : (0 : ℝ) < Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
      positivity
    have h := Real.log_le_log hlopos hMlo
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h
  have hlmh : Real.log (M : ℝ)
      ≤ Real.log x ^ (0.7 : ℝ) + (mZero x : ℝ) * Real.log (4 / 3) + Real.log x := by
    have h := Real.log_le_log hMposR hMhi
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at h
  -- good-tuple prefix bound at full length: `|pre − 2k| < log^{0.6}`
  have habs := hg.2 (n - mZero x) le_rfl
  rw [abs_lt] at habs
  have hPlo : 2 * ((n - mZero x : ℕ) : ℝ) - Real.log x ^ (0.6 : ℝ)
      ≤ (pre ā (n - mZero x) : ℝ) := by linarith [habs.1]
  have hPhi : (pre ā (n - mZero x) : ℝ)
      ≤ 2 * ((n - mZero x : ℕ) : ℝ) + Real.log x ^ (0.6 : ℝ) := by linarith [habs.2]
  have hPlo2 : 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2
        - Real.log x ^ (0.6 : ℝ) * Real.log 2
      ≤ (pre ā (n - mZero x) : ℝ) * Real.log 2 := by nlinarith [hPlo, hlog2pos.le]
  have hPhi2 : (pre ā (n - mZero x) : ℝ) * Real.log 2
      ≤ 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2
        + Real.log x ^ (0.6 : ℝ) * Real.log 2 := by nlinarith [hPhi, hlog2pos.le]
  -- `2·log 2 = log(4/3) + log 3`, and `m₀ + (n − m₀) = n`
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hl43eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  have e2l : ((n - mZero x : ℕ) : ℝ) * Real.log (4 / 3)
      = 2 * ((n - mZero x : ℕ) : ℝ) * Real.log 2 - ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
    rw [hl43eq]; ring
  have hm0n : mZero x ≤ n := by have := htwo x hxx1 y hy n hn; omega
  have e3 : (mZero x : ℝ) + ((n - mZero x : ℕ) : ℝ) = (n : ℝ) := by
    push_cast [Nat.cast_sub hm0n]; ring
  have e3l : (mZero x : ℝ) * Real.log (4 / 3) + ((n - mZero x : ℕ) : ℝ) * Real.log (4 / 3)
      = (n : ℝ) * Real.log (4 / 3) := by rw [← add_mul, e3]
  -- `I_y` endpoint bounds, multiplied through by `log(4/3)`
  have hIy1 : Real.log y - Real.log x + Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3)
      ≤ (n : ℝ) * Real.log (4 / 3) := by
    have h := (mem_Iy_bounds hn).1
    rw [IyLo] at h
    have h' := mul_le_mul_of_nonneg_right h hl43pos.le
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hl43pos),
      Real.log_div (ne_of_gt hy0) (ne_of_gt hxpos)] at h'
    linarith
  have hIy2 : (n : ℝ) * Real.log (4 / 3)
      ≤ alpha * Real.log y - Real.log x - Real.log x ^ (0.8 : ℝ) * Real.log (4 / 3) := by
    have h := (mem_Iy_bounds hn).2
    rw [IyHi] at h
    have h' := mul_le_mul_of_nonneg_right h hl43pos.le
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hl43pos),
      Real.log_div (Real.rpow_pos_of_pos hy0 alpha).ne' (ne_of_gt hxpos),
      Real.log_rpow hy0] at h'
    linarith
  -- the two multiplicative bounds on `Q = M·2^{pre}`
  have hQpos : (0 : ℝ) < (M : ℝ) * 2 ^ pre ā (n - mZero x) :=
    mul_pos hMposR (by positivity)
  have e1 : Real.log ((M : ℝ) * 2 ^ pre ā (n - mZero x))
      = Real.log (M : ℝ) + (pre ā (n - mZero x) : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hQlo : 2 * y * (3 : ℝ) ^ (n - mZero x) ≤ (M : ℝ) * 2 ^ pre ā (n - mZero x) := by
    have h2y3pos : (0 : ℝ) < 2 * y * (3 : ℝ) ^ (n - mZero x) :=
      mul_pos (mul_pos two_pos hy0) (by positivity)
    have tlo : Real.log (2 * y * (3 : ℝ) ^ (n - mZero x))
        = Real.log 2 + Real.log y + ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_pow]
    have hlog : Real.log (2 * y * (3 : ℝ) ^ (n - mZero x))
        ≤ Real.log ((M : ℝ) * 2 ^ pre ā (n - mZero x)) := by
      rw [tlo, e1]
      linarith [hlml, hPlo2, e2l, e3l, hIy1, hmargin]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log h2y3pos, Real.exp_log hQpos] at h
  have hQhi : (M : ℝ) * 2 ^ pre ā (n - mZero x) ≤ y ^ alpha * (3 : ℝ) ^ (n - mZero x) := by
    have hyapos : (0 : ℝ) < y ^ alpha * (3 : ℝ) ^ (n - mZero x) :=
      mul_pos (Real.rpow_pos_of_pos hy0 _) (by positivity)
    have thi : Real.log (y ^ alpha * (3 : ℝ) ^ (n - mZero x))
        = alpha * Real.log y + ((n - mZero x : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hy0 alpha).ne' (by positivity),
        Real.log_rpow hy0, Real.log_pow]
    have hlog : Real.log ((M : ℝ) * 2 ^ pre ā (n - mZero x))
        ≤ Real.log (y ^ alpha * (3 : ℝ) ^ (n - mZero x)) := by
      rw [thi, e1]
      linarith [hlmh, hPhi2, e2l, e3l, hIy2, hmargin, hlog2pos]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hQpos, Real.exp_log hyapos] at h
  -- exact real value of `N*`, then the window bounds
  obtain ⟨N, hN⟩ := hdvd
  have hcastN : (((M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
        / 3 ^ (n - mZero x) : ℕ) : ℝ)
      = ((M : ℝ) * 2 ^ pre ā (n - mZero x) - (fnat (n - mZero x) ā : ℝ))
          / 3 ^ (n - mZero x) := by
    rw [hN, Nat.mul_div_cancel_left N (by positivity)]
    have hNR : (M : ℝ) * 2 ^ pre ā (n - mZero x) - (fnat (n - mZero x) ā : ℝ)
        = 3 ^ (n - mZero x) * (N : ℝ) := by
      have h := congrArg (fun t : ℕ => (t : ℝ)) hN
      push_cast [Nat.cast_sub hle] at h
      exact h
    rw [hNR, mul_div_cancel_left₀ _ (by positivity : ((3 : ℝ) ^ (n - mZero x)) ≠ 0)]
  rw [mem_logWindow_iff]
  refine ⟨Nstar_odd ā hg.1 hModd ⟨N, hN⟩ hle, ?_, ?_⟩
  · rw [hcastN, le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x))]
    linarith [hQlo, hf2R]
  · rw [hcastN, div_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x))]
    have hfnn : (0 : ℝ) ≤ (fnat (n - mZero x) ā : ℝ) := Nat.cast_nonneg _
    linarith [hQhi, hfnn]

/-- **`N*` cast to ℝ** — the exact-division value `(M·2^{pre ā} − fnat)/3^k` as a real quotient
(the division is exact by the affine divisibility). -/
theorem Nstar_cast {k : ℕ} (ā : Fin k → ℕ) {M : ℕ}
    (hdvd : 3 ^ k ∣ (M * 2 ^ pre ā k - fnat k ā)) (hle : fnat k ā ≤ M * 2 ^ pre ā k) :
    (((M * 2 ^ pre ā k - fnat k ā) / 3 ^ k : ℕ) : ℝ)
      = ((M : ℝ) * 2 ^ pre ā k - (fnat k ā : ℝ)) / 3 ^ k := by
  obtain ⟨N, hN⟩ := hdvd
  rw [hN, Nat.mul_div_cancel_left N (by positivity)]
  have hNR : (M : ℝ) * 2 ^ pre ā k - (fnat k ā : ℝ) = 3 ^ k * (N : ℝ) := by
    have h := congrArg (fun t : ℕ => (t : ℝ)) hN
    push_cast [Nat.cast_sub hle] at h
    exact h
  rw [hNR, mul_div_cancel_left₀ _ (by positivity : ((3 : ℝ) ^ k) ≠ 0)]

theorem three_pow_log_le_window {x : ℝ} (hx : Real.exp 1024 ≤ x) {k : ℕ} (hk : k ≤ nZero x) :
    (3 : ℝ) ^ k * Real.log x
      ≤ Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by nlinarith [Real.add_one_le_exp (1024 : ℝ)]) hx
  have hL1024 : (1024 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1024]; exact Real.log_le_log (Real.exp_pos _) hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  have h3k : (3 : ℝ) ^ k ≤ x ^ ((1 : ℝ) / 5) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hk) (three_pow_nZero_le hx1.le)
  have h12 : Real.log (Real.log x ^ ((1 : ℝ) / 2)) ≤ Real.log x ^ ((1 : ℝ) / 2) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos _)
  have hlogrw : Real.log (Real.log x ^ ((1 : ℝ) / 2)) = (1 / 2) * Real.log (Real.log x) :=
    Real.log_rpow hLpos _
  have h1207 : Real.log x ^ ((1 : ℝ) / 2) ≤ Real.log x ^ (0.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsplit : Real.log x ^ (0.3 : ℝ) * Real.log x ^ (0.7 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hLpos, show (0.3 : ℝ) + 0.7 = 1 by norm_num, Real.rpow_one]
  have h03 : (8 : ℝ) ≤ Real.log x ^ (0.3 : ℝ) := by
    have he : ((1024 : ℝ)) ^ ((0.3 : ℝ)) = 8 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((10 : ℕ) : ℝ) * (0.3 : ℝ) = ((3 : ℕ) : ℝ) by push_cast; norm_num,
        Real.rpow_natCast]
      norm_num
    have h := Real.rpow_le_rpow (by norm_num) hL1024 (by norm_num : (0 : ℝ) ≤ (0.3 : ℝ))
    rwa [he] at h
  have ht7nn : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hexp : Real.log x * (1 / 5) + Real.log (Real.log x)
      ≤ -Real.log x ^ (0.7 : ℝ) + Real.log x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h03) ht7nn, hsplit, h12, hlogrw, h1207]
  calc (3 : ℝ) ^ k * Real.log x
      ≤ x ^ ((1 : ℝ) / 5) * Real.log x := mul_le_mul_of_nonneg_right h3k hLpos.le
    _ = Real.exp (Real.log x * (1 / 5)) * Real.exp (Real.log (Real.log x)) := by
        rw [Real.rpow_def_of_pos hxpos, Real.exp_log hLpos]
    _ = Real.exp (Real.log x * (1 / 5) + Real.log (Real.log x)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-Real.log x ^ (0.7 : ℝ) + Real.log x) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (-Real.log x ^ (0.7 : ℝ)) * x := by rw [Real.exp_add, Real.exp_log hxpos]
    _ ≤ Real.exp (-Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_right (mul_pos (Real.exp_pos _) hxpos).le
          (one_le_pow₀ (by norm_num))

/-- **Nested-tsum monotonicity** — `∑'∑' f ≤ ∑'∑' g` from termwise `0 ≤ f ≤ g`, needing only the
DOMINATING family's summability (inner per-`a`, and of the inner sums). -/
theorem tsum_tsum_le_tsum_tsum {α β : Type*} {f g : α → β → ℝ}
    (hf0 : ∀ a b, 0 ≤ f a b) (hfg : ∀ a b, f a b ≤ g a b)
    (hgM : ∀ a, Summable (g a)) (hgS : Summable fun a => ∑' b, g a b) :
    (∑' a, ∑' b, f a b) ≤ ∑' a, ∑' b, g a b := by
  have hfM : ∀ a, Summable (f a) := fun a =>
    Summable.of_nonneg_of_le (hf0 a) (hfg a) (hgM a)
  have hinner : ∀ a, (∑' b, f a b) ≤ ∑' b, g a b := fun a =>
    (hfM a).tsum_le_tsum (hfg a) (hgM a)
  exact (Summable.of_nonneg_of_le (fun a => tsum_nonneg (hf0 a)) hinner hgS).tsum_le_tsum
    hinner hgS

theorem perNHarmonic_le_at :
    ∀ x : ℝ, max X_cnBound (Real.exp 1024) ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          perNHarmonic x E n ≤ 4 * (Real.log x) ^ (0.7 : ℝ) := by
  classical
  have hcn := cn_bound_at
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set xcn : ℝ := X_cnBound with hxcndef
  have hCcn : (0 : ℝ) < Ccn := by norm_num
  intro x hx E hE y hy n hn
  have hxcn : xcn ≤ x := le_trans (le_max_left _ _) hx
  have hx1024 : Real.exp 1024 ≤ x := le_trans (le_max_right _ _) hx
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have : NeZero (3 ^ (n - mZero x)) := ⟨by positivity⟩
  rw [perNHarmonic_eq_sum_cn x E n hx1024 hkn]
  -- pointwise `perNGoodMass ≤ syracZ` (drop the good-restriction)
  have hpoint : ∀ X : ZMod (3 ^ (n - mZero x)),
      perNGoodMass x n X ≤ ((syracZ (n - mZero x)) X).toReal := by
    intro X
    rw [perNGoodMass_eq_iid, syracZ_toReal_eq_tsum_fnat]
    refine (iid_fiber_summable _ _).tsum_le_tsum (fun ā => ?_) (iid_fiber_summable _ _)
    by_cases hgx : goodTuple x (n - mZero x) ā
        ∧ (fnat (n - mZero x) ā : ZMod (3 ^ (n - mZero x)))
            * (2 : ZMod (3 ^ (n - mZero x)))⁻¹ ^ pre ā (n - mZero x) = X
    · rw [ite_eq_left hgx, ite_eq_left hgx.2]
    · rw [ite_eq_right hgx]; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  -- total `syracZ` mass is `1`
  have hmass1 : ∑ X : ZMod (3 ^ (n - mZero x)), ((syracZ (n - mZero x)) X).toReal = 1 := by
    have h1 : ∑ X : ZMod (3 ^ (n - mZero x)), (syracZ (n - mZero x)) X = 1 := by
      have h := (syracZ (n - mZero x)).tsum_coe
      rwa [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun X _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  calc ∑ X : ZMod (3 ^ (n - mZero x)), perNGoodMass x n X * cn x E n X
      ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          ((syracZ (n - mZero x)) X).toReal * (Ccn * Real.log x ^ (0.7 : ℝ)) :=
        Finset.sum_le_sum fun X _ => mul_le_mul (hpoint X) (hcn x hxcn E hE y hy n hn X)
          (cn_nonneg x E n X) ENNReal.toReal_nonneg
    _ = Ccn * Real.log x ^ (0.7 : ℝ) := by rw [← Finset.sum_mul, hmass1, one_mul]

noncomputable def c_perNHarm : ℝ := 0.3

theorem c_perNHarm_pos : 0 < c_perNHarm := by norm_num [c_perNHarm]

noncomputable def C_epsPerNHarm : ℝ := 2 + 3 * ((3 : ℝ) / (1 / 10000)) + 2 * 3 / (alpha - 1)

theorem C_epsPerNHarm_pos : 0 < C_epsPerNHarm := by
  unfold C_epsPerNHarm alpha; norm_num

noncomputable def C_perNHarm : ℝ := C_epsPerNHarm * 4

theorem C_perNHarm_pos : 0 < C_perNHarm :=
  mul_pos C_epsPerNHarm_pos (by norm_num)

/-- The `perNTerm_harmonic_approx` cutoff (X-chase): witness copied verbatim from the
`_atC` proof at the explicit upstream names (last arm: `exp Cε`,
`Cε = 2 + 3·(Cw/cD) + 2·Cw/(α−1)` at `Cw = 3`, `cD = 1/10000`). -/
noncomputable def X_perNHarm : ℝ :=
  max (max X_windowBase ((2 : ℝ) ^ (2000 : ℝ)))
    (max (max (max X_cnBound (Real.exp 1024)) X_NstarWindow)
      (max (Real.exp 1024)
        (Real.exp (2 + 3 * ((3 : ℝ) / (1 / 10000)) + 2 * 3 / (alpha - 1)))))

-- HEARTBEAT: one large analytic assembly (per-(ā,M) window/harmonic algebra with two nlinarith
-- cores, plus nested-tsum summability plumbing); the many nlinarith/positivity calls exhaust the
-- default per-declaration budget cumulatively (mirrors `Nstar_mem_logWindow`).
set_option maxHeartbeats 1600000 in
open Classical in
/-- Universal-cutoff form of `perNTerm_harmonic_approx_atC` (X-chase). -/
theorem perNTerm_harmonic_approx_atCX :
    ∀ x : ℝ, X_perNHarm ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNTerm x E y n - perNHarmonic x E n / ((alpha - 1) / 2 * Real.log y)|
            ≤ C_perNHarm * (Real.log x) ^ (-c_perNHarm) / ((alpha - 1) / 2 * Real.log y) := by
  rw [show c_perNHarm = 0.3 from rfl]
  classical
  have hw := windowMass_estimate_atCX
  set xw : ℝ := X_windowBase with hxwdef
  have hDlbAll := windowMass_ge_clog_at
  have hHAll := perNHarmonic_le_at
  -- (`set` the pinned constants FIRST, then obtain `Nstar_mem_logWindow` — its statement
  -- carries `4/3` literals that `set Cw := 3`/`set CH := 4` must not abstract)
  set Cw : ℝ := (3 : ℝ) with hCwdef
  set cD : ℝ := (1 / 10000 : ℝ) with hcDdef
  set CH : ℝ := (4 : ℝ) with hCHdef
  set xD : ℝ := (2 : ℝ) ^ (2000 : ℝ) with hxDdef
  set xH : ℝ := max X_cnBound (Real.exp 1024) with hxHdef
  have hCwpos : (0 : ℝ) < Cw := by rw [hCwdef]; norm_num
  have hcDpos : (0 : ℝ) < cD := by rw [hcDdef]; norm_num
  have hCHpos : (0 : ℝ) < CH := by rw [hCHdef]; norm_num
  have hNwin := Nstar_mem_logWindow_atX
  set xN : ℝ := X_NstarWindow with hxNdef
  have halpha1 : (0 : ℝ) < alpha - 1 := by norm_num [alpha]
  have hC1nn : (0 : ℝ) ≤ Cw / cD := (div_pos hCwpos hcDpos).le
  have hC2nn : (0 : ℝ) ≤ 2 * Cw / (alpha - 1) :=
    div_nonneg (by linarith [hCwpos]) halpha1.le
  set Cε : ℝ := 2 + 3 * (Cw / cD) + 2 * Cw / (alpha - 1) with hCεdef
  have hCεpos : 0 < Cε := by rw [hCεdef]; linarith
  have hCeq : C_perNHarm = Cε * CH := by
    rw [hCεdef, hCwdef, hcDdef, hCHdef]; unfold C_perNHarm C_epsPerNHarm; norm_num
  rw [hCeq]
  rw [show X_perNHarm = max (max xw xD) (max (max xH xN) (max (Real.exp 1024) (Real.exp Cε)))
    from rfl]
  intro x hx E hE y hy n hn
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxw, hxD⟩, ⟨hxH, hxN⟩, hx1024, hxCε⟩ := hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx1024
  have hL1024 : (1024 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1024]; exact Real.log_le_log (Real.exp_pos _) hx1024
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hLCε : Cε ≤ Real.log x := by
    rw [← Real.log_exp Cε]; exact Real.log_le_log (Real.exp_pos _) hxCε
  have ha1 : (1 : ℝ) ≤ alpha := by norm_num [alpha]
  have ha2 : (1 : ℝ) ≤ alpha ^ 2 := by norm_num [alpha]
  have hlogy : Real.log x ≤ Real.log y := by
    rcases (by simpa [Set.mem_insert_iff] using hy :
        y = x ^ alpha ∨ y = x ^ alpha ^ 2) with h | h <;> rw [h, Real.log_rpow hxpos]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ alpha - 1) hLpos.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ alpha ^ 2 - 1) hLpos.le]
  set nrm := (alpha - 1) / 2 * Real.log y with hnrmdef
  have hnrmlb : (alpha - 1) / 2 * Real.log x ≤ nrm := by
    rw [hnrmdef]; exact mul_le_mul_of_nonneg_left hlogy (by linarith)
  have hnrmpos : (0 : ℝ) < nrm :=
    lt_of_lt_of_le (mul_pos (by linarith) hLpos) hnrmlb
  set D := windowMass y (y ^ alpha) with hDdef
  have hDest : |D - nrm| ≤ Cw := hw x hxw y hy
  have hDub : D ≤ nrm + Cw := by have := (abs_le.mp hDest).2; linarith
  have hDlb2 : nrm - Cw ≤ D := by have := (abs_le.mp hDest).1; linarith
  have hDlbL : cD * Real.log x ≤ D := hDlbAll x hxD y hy
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (mul_pos hcDpos hLpos) hDlbL
  have hC1L : Cw * Real.log x ≤ Cw / cD * D := by
    have h := mul_le_mul_of_nonneg_left hDlbL hC1nn
    calc Cw * Real.log x = Cw / cD * (cD * Real.log x) := by
          field_simp
      _ ≤ Cw / cD * D := h
  have hC2L : Cw * Real.log x ≤ 2 * Cw / (alpha - 1) * nrm := by
    have h := mul_le_mul_of_nonneg_left hnrmlb hC2nn
    calc Cw * Real.log x = 2 * Cw / (alpha - 1) * ((alpha - 1) / 2 * Real.log x) := by
          field_simp
      _ ≤ 2 * Cw / (alpha - 1) * nrm := h
  have hkn : n - mZero x ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  have h3M : ∀ M : ℕ, Eprime x E M → 2 * (3 : ℝ) ^ (n - mZero x) + 2 ≤ (M : ℝ) := fun M hEp =>
    le_trans (cn_window_size hx1024 hkn (m := mZero x)).1 hEp.2.2.2.1
  have h3LM : ∀ M : ℕ, Eprime x E M →
      (3 : ℝ) ^ (n - mZero x) * Real.log x ≤ (M : ℝ) := fun M hEp =>
    le_trans (three_pow_log_le_window hx1024 hkn) hEp.2.2.2.1
  -- the two masked integrand families: `A1` = (5.19) point masses, `G2` = harmonic terms
  set A1 : (Fin (n - mZero x) → ℕ) → ℕ → ℝ := fun ā M =>
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M then
      (if 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
          ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x) then
        (logUnifOdd y (y ^ alpha)
          ((M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā) / 3 ^ (n - mZero x))).toReal
      else 0)
    else 0 with hA1def
  set G2 : (Fin (n - mZero x) → ℕ) → ℕ → ℝ := fun ā M =>
    if goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
        ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x)
    then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ) else 0 with hG2def
  have hA1nn : ∀ ā M, 0 ≤ A1 ā M := by
    intro ā M; rw [hA1def]; dsimp only
    split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  have hG2nn : ∀ ā M, 0 ≤ G2 ā M := by
    intro ā M; rw [hG2def]; dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  -- the (5.19) termwise band: `cL·(3^k·G2) ≤ A1 ≤ cU·(3^k·G2)`
  have hband : ∀ ā M,
      (Real.log x - Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) ≤ A1 ā M
      ∧ A1 ā M ≤ (Real.log x + Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) := by
    intro ā M
    rw [hA1def, hG2def]; dsimp only
    by_cases hcond : goodTuple x (n - mZero x) ā ∧ Eprime x E M
    · obtain ⟨hg, hEp⟩ := hcond
      by_cases hs : 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
          ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x)
      · obtain ⟨hdvd, hle⟩ := hs
        rw [ite_eq_left ⟨hg, hEp, hdvd, hle⟩, ite_eq_left ⟨hg, hEp⟩, ite_eq_left ⟨hdvd, hle⟩]
        -- window/size facts for this (ā, M)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - mZero x) := by positivity
        have h2Ppos : (0 : ℝ) < (2 : ℝ) ^ pre ā (n - mZero x) := by positivity
        have hM2 : 2 * (3 : ℝ) ^ (n - mZero x) + 2 ≤ (M : ℝ) := h3M M hEp
        have hML : (3 : ℝ) ^ (n - mZero x) * Real.log x ≤ (M : ℝ) := h3LM M hEp
        have hMpos : (0 : ℝ) < (M : ℝ) := by linarith [h3pos]
        have hfQR : (fnat (n - mZero x) ā : ℝ)
            < (3 : ℝ) ^ (n - mZero x) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          exact_mod_cast fnat_lt_pow_mul (n - mZero x) ā
        have hfnn : (0 : ℝ) ≤ (fnat (n - mZero x) ā : ℝ) := Nat.cast_nonneg _
        have hQpos : (0 : ℝ) < (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) :=
          mul_pos hMpos h2Ppos
        have h2f : 2 * (fnat (n - mZero x) ā : ℝ)
            ≤ (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          nlinarith [hfQR, h2Ppos,
            mul_nonneg (by linarith : (0 : ℝ) ≤ (M : ℝ) - 2 * (3 : ℝ) ^ (n - mZero x))
              h2Ppos.le]
        have hfL : (fnat (n - mZero x) ā : ℝ) * Real.log x
            ≤ (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) := by
          nlinarith [mul_le_mul_of_nonneg_right hfQR.le hLpos.le,
            mul_nonneg
              (by linarith : (0 : ℝ) ≤ (M : ℝ) - (3 : ℝ) ^ (n - mZero x) * Real.log x)
              h2Ppos.le]
        have hQfpos : (0 : ℝ)
            < (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) - (fnat (n - mZero x) ā : ℝ) := by
          linarith [h2f, hQpos, hfnn]
        -- evaluate the point mass at `N*`
        have hNmem := hNwin x hxN y hy n hn ā hg M hEp.1 hEp.2.2.2.1 hEp.2.2.2.2 hdvd hle
        have hval : (logUnifOdd y (y ^ alpha)
              ((M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
                / 3 ^ (n - mZero x))).toReal
            = (3 : ℝ) ^ (n - mZero x)
              / (((M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) - (fnat (n - mZero x) ā : ℝ)) * D) := by
          rw [logUnifOdd_apply_toReal_of_mem ⟨_, hNmem⟩ hNmem, Nstar_cast ā hdvd hle,
            inv_div, div_div, ← hDdef]
        have hharm : ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ / (M : ℝ)
            = ((M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x))⁻¹ := by
          rw [mul_inv, div_eq_mul_inv]; exact mul_comm _ _
        rw [hval, hharm]
        set QR := (M : ℝ) * (2 : ℝ) ^ pre ā (n - mZero x) with hQRdef
        set fR := (fnat (n - mZero x) ā : ℝ) with hfRdef
        -- the two cross-multiplied cores (exact positive combinations; see handoff plan)
        have hcoreUP : Real.log x * nrm * QR ≤ (Real.log x + Cε) * ((QR - fR) * D) := by
          nlinarith [mul_nonneg (mul_nonneg hQpos.le hLpos.le)
              (by linarith [hDlb2] : (0 : ℝ) ≤ D + Cw - nrm),
            mul_nonneg hQpos.le (by linarith [hC1L] : (0 : ℝ) ≤ Cw / cD * D - Cw * Real.log x),
            mul_nonneg hDpos.le (by linarith [hfL] : (0 : ℝ) ≤ QR - fR * Real.log x),
            mul_nonneg hDpos.le (by linarith [h2f] : (0 : ℝ) ≤ QR - 2 * fR),
            mul_nonneg (mul_nonneg hC1nn hDpos.le) (by linarith [h2f] : (0 : ℝ) ≤ QR - 2 * fR),
            mul_nonneg (mul_nonneg (by linarith [hC1nn, hC2nn] :
                (0 : ℝ) ≤ Cw / cD + 2 * Cw / (alpha - 1)) hQfpos.le) hDpos.le,
            hCεdef]
        have hcoreDOWN : (Real.log x - Cε) * ((QR - fR) * D) ≤ Real.log x * nrm * QR := by
          nlinarith [mul_nonneg (mul_nonneg (by linarith [hLCε] :
                (0 : ℝ) ≤ Real.log x - Cε) hDpos.le) hfnn,
            mul_nonneg (mul_nonneg (by linarith [hLCε] :
                (0 : ℝ) ≤ Real.log x - Cε) hQpos.le)
              (by linarith [hDub] : (0 : ℝ) ≤ nrm + Cw - D),
            mul_nonneg hQpos.le
              (by linarith [hC2L] : (0 : ℝ) ≤ 2 * Cw / (alpha - 1) * nrm - Cw * Real.log x),
            mul_nonneg (mul_nonneg hCεpos.le hQpos.le) hCwpos.le,
            mul_nonneg (mul_nonneg (by linarith [hC1nn] : (0 : ℝ) ≤ 2 + 3 * (Cw / cD))
              hQpos.le) hnrmpos.le,
            hCεdef]
        constructor
        · -- DOWN: `cL·3^k/QR ≤ 3^k/((QR−fR)·D)`
          rw [show (Real.log x - Cε) / (Real.log x * nrm)
                * ((3 : ℝ) ^ (n - mZero x) * QR⁻¹)
              = (Real.log x - Cε) * (3 : ℝ) ^ (n - mZero x) / (Real.log x * nrm * QR) by
            rw [← div_eq_mul_inv, div_mul_div_comm, mul_assoc]]
          rw [div_le_div_iff₀ (mul_pos (mul_pos hLpos hnrmpos) hQpos)
            (mul_pos hQfpos hDpos)]
          nlinarith [mul_le_mul_of_nonneg_left hcoreDOWN h3pos.le]
        · -- UP: `3^k/((QR−fR)·D) ≤ cU·3^k/QR`
          rw [show (Real.log x + Cε) / (Real.log x * nrm)
                * ((3 : ℝ) ^ (n - mZero x) * QR⁻¹)
              = (Real.log x + Cε) * (3 : ℝ) ^ (n - mZero x) / (Real.log x * nrm * QR) by
            rw [← div_eq_mul_inv, div_mul_div_comm, mul_assoc]]
          rw [div_le_div_iff₀ (mul_pos hQfpos hDpos)
            (mul_pos (mul_pos hLpos hnrmpos) hQpos)]
          nlinarith [mul_le_mul_of_nonneg_left hcoreUP h3pos.le]
      · rw [ite_eq_right (fun h => hs ⟨h.2.2.1, h.2.2.2⟩), ite_eq_left ⟨hg, hEp⟩, ite_eq_right hs]
        constructor <;> simp
    · rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.1⟩), ite_eq_right hcond]
      constructor <;> simp
  -- summability plumbing (dominating sides)
  have hCSsumm : Summable (fun M : ℕ => if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range
      (⌊Real.exp (Real.log x ^ (0.7 : ℝ)) * (4 / 3) ^ mZero x * x⌋₊ + 1)) (fun b hb => ?_)
    rw [ite_eq_right]
    intro hEp
    exact hb (Finset.mem_range.mpr (by have := Nat.le_floor hEp.2.2.2.2; omega))
  have hdomG2 : ∀ ā M, G2 ā M
      ≤ ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ * (if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    intro ā M
    rw [hG2def]; dsimp only
    by_cases h : goodTuple x (n - mZero x) ā ∧ Eprime x E M
        ∧ 3 ^ (n - mZero x) ∣ (M * 2 ^ pre ā (n - mZero x) - fnat (n - mZero x) ā)
        ∧ fnat (n - mZero x) ā ≤ M * 2 ^ pre ā (n - mZero x)
    · rw [ite_eq_left h, ite_eq_left h.2.1, div_eq_mul_inv]
    · rw [ite_eq_right h]
      split_ifs
      · positivity
      · simp
  have hG2M : ∀ ā, Summable (fun M => G2 ā M) := fun ā =>
    Summable.of_nonneg_of_le (hG2nn ā) (hdomG2 ā)
      (hCSsumm.mul_left ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹)
  have hgoodsumm : Summable (fun ā : Fin (n - mZero x) → ℕ =>
      if goodTuple x (n - mZero x) ā then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0) := by
    refine (iid_fiber_summable (n - mZero x)
      (fun ā => goodTuple x (n - mZero x) ā)).congr fun ā => ?_
    by_cases h : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left h, ite_eq_left h, iid_geomHalf_apply_of_pos _ _ h.1,
        ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
      norm_num
    · rw [ite_eq_right h, ite_eq_right h]
  have hG2inner_le : ∀ ā, (∑' M, G2 ā M)
      ≤ (if goodTuple x (n - mZero x) ā then ((2 : ℝ) ^ pre ā (n - mZero x))⁻¹ else 0)
        * (∑' M : ℕ, if Eprime x E M then (M : ℝ)⁻¹ else 0) := by
    intro ā
    by_cases hgd : goodTuple x (n - mZero x) ā
    · rw [ite_eq_left hgd, ← tsum_mul_left]
      exact (hG2M ā).tsum_le_tsum (hdomG2 ā) (hCSsumm.mul_left _)
    · rw [ite_eq_right hgd, zero_mul]
      have hz : ∀ M, G2 ā M = 0 := by
        intro M; rw [hG2def]; dsimp only
        exact ite_eq_right (fun h => hgd h.1)
      rw [tsum_congr hz, tsum_zero]
  have hG2outer : Summable (fun ā => ∑' M, G2 ā M) :=
    Summable.of_nonneg_of_le (fun ā => tsum_nonneg (hG2nn ā)) hG2inner_le
      (hgoodsumm.mul_right _)
  -- the two tsum-level bounds
  have hPT : perNTerm x E y n = ∑' ā, ∑' M, A1 ā M := by
    rw [hA1def]; exact perNTerm_pointmass x E y n
  have hHeq : perNHarmonic x E n = (3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M := by
    rw [hG2def]; rfl
  have hgMU : ∀ ā, Summable (fun M =>
      (Real.log x + Cε) / (Real.log x * nrm) * ((3 : ℝ) ^ (n - mZero x) * G2 ā M)) := fun ā =>
    ((hG2M ā).mul_left ((3 : ℝ) ^ (n - mZero x))).mul_left _
  have hpullU : ∀ ā, (∑' M, (Real.log x + Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * G2 ā M))
      = (Real.log x + Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * ∑' M, G2 ā M) := fun ā => by
    rw [tsum_mul_left, tsum_mul_left]
  have hgSU : Summable (fun ā => ∑' M, (Real.log x + Cε) / (Real.log x * nrm)
      * ((3 : ℝ) ^ (n - mZero x) * G2 ā M)) :=
    (((hG2outer.mul_left ((3 : ℝ) ^ (n - mZero x))).mul_left _).congr
      (fun ā => (hpullU ā).symm))
  have hUP : perNTerm x E y n
      ≤ (Real.log x + Cε) / (Real.log x * nrm) * perNHarmonic x E n := by
    rw [hPT, hHeq]
    calc (∑' ā, ∑' M, A1 ā M)
        ≤ ∑' ā, ∑' M, (Real.log x + Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) :=
          tsum_tsum_le_tsum_tsum hA1nn (fun ā M => (hband ā M).2) hgMU hgSU
      _ = (Real.log x + Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M) := by
          rw [tsum_congr hpullU, tsum_mul_left, tsum_mul_left]
  have hA1M : ∀ ā, Summable (fun M => A1 ā M) := fun ā =>
    Summable.of_nonneg_of_le (hA1nn ā) (fun M => (hband ā M).2) (hgMU ā)
  have hA1S : Summable (fun ā => ∑' M, A1 ā M) := by
    refine Summable.of_nonneg_of_le (fun ā => tsum_nonneg (hA1nn ā)) (fun ā => ?_) hgSU
    exact (hA1M ā).tsum_le_tsum (fun M => (hband ā M).2) (hgMU ā)
  have hcLnn : (0 : ℝ) ≤ (Real.log x - Cε) / (Real.log x * nrm) :=
    div_nonneg (by linarith [hLCε]) (mul_pos hLpos hnrmpos).le
  have hpullD : ∀ ā, (∑' M, (Real.log x - Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * G2 ā M))
      = (Real.log x - Cε) / (Real.log x * nrm)
        * ((3 : ℝ) ^ (n - mZero x) * ∑' M, G2 ā M) := fun ā => by
    rw [tsum_mul_left, tsum_mul_left]
  have hDOWN : (Real.log x - Cε) / (Real.log x * nrm) * perNHarmonic x E n
      ≤ perNTerm x E y n := by
    rw [hPT, hHeq]
    calc (Real.log x - Cε) / (Real.log x * nrm)
          * ((3 : ℝ) ^ (n - mZero x) * ∑' ā, ∑' M, G2 ā M)
        = ∑' ā, ∑' M, (Real.log x - Cε) / (Real.log x * nrm)
            * ((3 : ℝ) ^ (n - mZero x) * G2 ā M) := by
          rw [tsum_congr hpullD, tsum_mul_left, tsum_mul_left]
      _ ≤ ∑' ā, ∑' M, A1 ā M :=
          tsum_tsum_le_tsum_tsum
            (fun ā M => mul_nonneg hcLnn (mul_nonneg (by positivity) (hG2nn ā M)))
            (fun ā M => (hband ā M).1) hA1M hA1S
  -- assemble: relative → absolute error via `perNHarmonic_le`
  have hH : perNHarmonic x E n ≤ CH * Real.log x ^ (0.7 : ℝ) :=
    hHAll x hxH E hE y hy n hn
  have hHnn : 0 ≤ perNHarmonic x E n := by
    rw [hHeq]
    exact mul_nonneg (by positivity)
      (tsum_nonneg fun ā => tsum_nonneg fun M => hG2nn ā M)
  obtain ⟨t3, ht3⟩ : ∃ t, t = Real.log x ^ (-(0.3 : ℝ)) := ⟨_, rfl⟩
  have ht3nn : 0 ≤ t3 := by rw [ht3]; positivity
  have ht7eq : Real.log x ^ (0.7 : ℝ) = t3 * Real.log x := by
    rw [ht3, show Real.log x ^ (0.7 : ℝ) = Real.log x ^ (-(0.3 : ℝ) + 1) by norm_num,
      Real.rpow_add hLpos, Real.rpow_one]
  rw [ht7eq] at hH
  set H := perNHarmonic x E n with hHdef
  have hkey : Cε * H / (Real.log x * nrm) ≤ Cε * CH * t3 / nrm := by
    rw [div_le_div_iff₀ (mul_pos hLpos hnrmpos) hnrmpos]
    nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hCεpos.le hnrmpos.le)]
  rw [← ht3, abs_le]
  constructor
  · have hid : (Real.log x - Cε) / (Real.log x * nrm) * H - H / nrm
        = -(Cε * H / (Real.log x * nrm)) := by
      field_simp
      ring
    linarith [hDOWN, hid, hkey]
  · have hid : (Real.log x + Cε) / (Real.log x * nrm) * H - H / nrm
        = Cε * H / (Real.log x * nrm) := by
      field_simp
      ring
    linarith [hUP, hid, hkey]

noncomputable def C_goodWhp : ℝ := 2 * C_geomTail

theorem C_goodWhp_pos : 0 < C_goodWhp := by
  unfold C_goodWhp; exact mul_pos (by norm_num) C_geomTail_pos

/-- The `good_tuple_whp_iid` cutoff (X-chase): the witness max-tree copied verbatim from the
`_atC` proof, with the obtained locals replaced by their explicit upstream names
(`κ := K_Gweight c_geomTail`, `x₀A := X_logRpowExp 2 κ 0.2`, `x₀g := X_Gweight`). -/
noncomputable def X_goodWhp : ℝ :=
  max (X_logRpowExp 2 (K_Gweight c_geomTail) 0.2) (max (Real.exp 20) X_Gweight)

open Classical in
/-- Universal-cutoff form of `good_tuple_whp_iid_atC` (X-chase).  Body verbatim from the
`_atC` form; the two `obtain`s are replaced by the `_atX` upstream lemmas at the explicit
rate `κ = K_Gweight c_geomTail` and cutoffs `X_logRpowExp 2 κ 0.2` / `X_Gweight`. -/
theorem good_tuple_whp_iid_atCX :
    ∀ x : ℝ, X_goodWhp ≤ x → ∀ k : ℕ, k ≤ nZero x →
      (∑' ā : Fin k → ℕ,
          if ¬ goodTuple x k ā then ((geomHalf.iid k) ā).toReal else 0)
        ≤ C_goodWhp * (Real.log x) ^ (-(1 : ℝ)) := by
  classical
  set ct : ℝ := c_geomTail
  set Ct : ℝ := C_geomTail
  have hct : (0 : ℝ) < ct := c_geomTail_pos
  have hCt : (0 : ℝ) < Ct := C_geomTail_pos
  have htail : ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' L : ℕ, if lam ≤ |(L : ℝ) - 2 * n| then ((iidSum geomHalf n) L).toReal else 0)
        ≤ Ct * Gweight (1 + n) (ct * lam) := geomHalf_tail_bound_atC
  have hκ : 0 < K_Gweight ct := K_Gweight_pos hct
  have hGdecay := Gweight_prefix_decay_atX (d := ct) hct
  have hA := log_rpow_mul_exp_neg_le_one_atX (p := 2) (κ := K_Gweight ct) (θ := 0.2)
    (by norm_num) hκ (by norm_num)
  set κ : ℝ := K_Gweight ct with hκdef
  set x₀A : ℝ := X_logRpowExp 2 κ 0.2 with hx₀Adef
  set x₀g : ℝ := X_Gweight with hx₀gdef
  rw [show X_goodWhp = max x₀A (max (Real.exp 20) x₀g) from rfl]
  intro x hx k hk
  show (∑' ā : Fin k → ℕ,
      if ¬ goodTuple x k ā then ((geomHalf.iid k) ā).toReal else 0)
        ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ))
  simp only [max_le_iff] at hx
  obtain ⟨hxA, hx20, hxg⟩ := hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
  have hL20 : (20 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hx20
  have hLpos : 0 < Real.log x := by linarith
  have hlam : (0 : ℝ) ≤ Real.log x ^ (0.6 : ℝ) := Real.rpow_nonneg hLpos.le _
  -- masked fiber families: `Z` = coord-zero event, `D n` = prefix-`n` deviation event
  set m : (Fin k → ℕ) → ℝ := fun ā => ((geomHalf.iid k) ā).toReal with hm
  set Z : (Fin k → ℕ) → ℝ := fun ā => if ¬ (∀ i, 1 ≤ ā i) then m ā else 0 with hZ
  set D : ℕ → (Fin k → ℕ) → ℝ := fun n ā =>
    if Real.log x ^ (0.6 : ℝ) ≤ |(pre ā n : ℝ) - 2 * n| then m ā else 0 with hD
  have hmnn : ∀ ā, 0 ≤ m ā := fun ā => ENNReal.toReal_nonneg
  have hDnn : ∀ n ā, 0 ≤ D n ā := fun n ā => by
    simp only [hD]; split_ifs <;> first | exact hmnn ā | exact le_rfl
  have hZnn : ∀ ā, 0 ≤ Z ā := fun ā => by
    simp only [hZ]; split_ifs <;> first | exact hmnn ā | exact le_rfl
  have hsummZ : Summable Z := iid_fiber_summable k (fun ā => ¬ (∀ i, 1 ≤ ā i))
  have hsummD : ∀ n, Summable (D n) := fun n =>
    iid_fiber_summable k (fun ā => Real.log x ^ (0.6 : ℝ) ≤ |(pre ā n : ℝ) - 2 * n|)
  have hsummLHS : Summable (fun ā : Fin k → ℕ => if ¬ goodTuple x k ā then m ā else 0) :=
    iid_fiber_summable k (fun ā => ¬ goodTuple x k ā)
  have hsummDsum : Summable (fun ā : Fin k → ℕ => ∑ n ∈ Finset.range (k + 1), D n ā) := by
    have h : Summable (∑ n ∈ Finset.range (k + 1), D n) :=
      Finset.sum_induction D Summable (fun _ _ ha hb => ha.add hb) summable_zero
        (fun n _ => hsummD n)
    exact h.congr (fun ā => Finset.sum_apply ā (Finset.range (k + 1)) D)
  -- termwise: `[¬good] m ≤ Z + ∑_{n≤k} D n`
  have hterm : ∀ ā, (if ¬ goodTuple x k ā then m ā else 0)
      ≤ Z ā + ∑ n ∈ Finset.range (k + 1), D n ā := by
    intro ā
    have hsumnn : 0 ≤ ∑ n ∈ Finset.range (k + 1), D n ā :=
      Finset.sum_nonneg (fun n _ => hDnn n ā)
    by_cases hg : goodTuple x k ā
    · rw [ite_eq_right (not_not.mpr hg)]; linarith [hZnn ā]
    · rw [ite_eq_left hg]
      -- unfold `¬good`
      rw [goodTuple, not_and_or] at hg
      rcases hg with hpos | hdev
      · -- coord zero ⟹ `Z ā = m ā`, and it dominates
        have hZm : Z ā = m ā := by simp only [hZ]; rw [ite_eq_left hpos]
        linarith
      · -- prefix deviation at some `n* ≤ k`
        push Not at hdev
        obtain ⟨n, hnk, hn⟩ := hdev
        have hnmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have hDn : D n ā = m ā := by simp only [hD]; rw [ite_eq_left hn]
        have hsingle : D n ā ≤ ∑ n' ∈ Finset.range (k + 1), D n' ā :=
          Finset.single_le_sum (fun n' _ => hDnn n' ā) hnmem
        rw [hDn] at hsingle; linarith [hZnn ā]
  -- `∑' Z = 0` (coord-zero has iid mass `0`)
  have hZzero : ∑' ā : Fin k → ℕ, Z ā = 0 := by
    refine (tsum_congr (fun ā => ?_)).trans tsum_zero
    simp only [hZ]
    by_cases hp : (∀ i, 1 ≤ ā i)
    · rw [ite_eq_right (not_not.mpr hp)]
    · rw [ite_eq_left hp]; simp only [hm]
      rw [iid_geomHalf_apply_eq_zero_of_not_pos k ā hp, ENNReal.toReal_zero]
  -- per-prefix deviation mass `≤ Ct·Gweight`
  have hDbound : ∀ n ∈ Finset.range (k + 1),
      ∑' ā : Fin k → ℕ, D n ā ≤ Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) := by
    intro n hn
    have hnk : n ≤ k := by rw [Finset.mem_range] at hn; omega
    simp only [hD, hm]
    rw [iid_prefix_twosided_eq k n hnk (Real.log x ^ (0.6 : ℝ))]
    exact htail n (Real.log x ^ (0.6 : ℝ)) hlam
  -- assemble the tsum bound
  have hmain : ∑' ā : Fin k → ℕ, (if ¬ goodTuple x k ā then m ā else 0)
      ≤ ∑ n ∈ Finset.range (k + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) := by
    calc ∑' ā : Fin k → ℕ, (if ¬ goodTuple x k ā then m ā else 0)
        ≤ ∑' ā : Fin k → ℕ, (Z ā + ∑ n ∈ Finset.range (k + 1), D n ā) :=
          hsummLHS.tsum_le_tsum hterm (hsummZ.add hsummDsum)
      _ = (∑' ā, Z ā) + ∑' ā, ∑ n ∈ Finset.range (k + 1), D n ā :=
          hsummZ.tsum_add hsummDsum
      _ = ∑ n ∈ Finset.range (k + 1), ∑' ā, D n ā := by
          rw [hZzero, zero_add, ← Summable.tsum_finsetSum (fun n _ => hsummD n)]
      _ ≤ ∑ n ∈ Finset.range (k + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ)) :=
          Finset.sum_le_sum hDbound
  -- Gweight decay + (k+1 ≤ log x) + the `log·exp ≤ log^{-1}` shrink
  have hnZ5 : (nZero x : ℝ) ≤ Real.log x / 5 := by
    have hfloor : (nZero x : ℝ) ≤ Real.log x / (10 * Real.log 2) := by
      unfold nZero; exact Nat.floor_le (by positivity)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (by have := Real.log_two_gt_d9; linarith)
    exact le_trans hfloor
      ((div_le_div_iff_of_pos_left hLpos (by linarith) (by norm_num)).mpr (by linarith))
  have hn1L : ((k + 1 : ℕ) : ℝ) ≤ Real.log x := by
    have hkR : (k : ℝ) ≤ Real.log x / 5 := le_trans (by exact_mod_cast hk) hnZ5
    push_cast; linarith
  have hGsum : ∑ n ∈ Finset.range (k + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
      ≤ ((k + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
    calc ∑ n ∈ Finset.range (k + 1), Ct * Gweight (1 + n) (ct * Real.log x ^ (0.6 : ℝ))
        ≤ ∑ _n ∈ Finset.range (k + 1), Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
          Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
            (hGdecay x hxg n (by rw [Finset.mem_range] at hn; omega)) hCt.le)
      _ = ((k + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have shrink : Real.log x * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)) ≤ Real.log x ^ (-(1 : ℝ)) := by
    have h1 : (Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos]; norm_num
    calc Real.log x * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))
        = ((Real.log x) ^ (-(1 : ℝ)) * (Real.log x) ^ (2 : ℝ))
            * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)) := by rw [h1]
      _ = (Real.log x) ^ (-(1 : ℝ))
            * ((Real.log x) ^ (2 : ℝ) * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := by ring
      _ ≤ (Real.log x) ^ (-(1 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hA x hxA) (Real.rpow_nonneg hLpos.le _)
      _ = (Real.log x) ^ (-(1 : ℝ)) := mul_one _
  calc ∑' ā : Fin k → ℕ, (if ¬ goodTuple x k ā then ((geomHalf.iid k) ā).toReal else 0)
      = ∑' ā : Fin k → ℕ, (if ¬ goodTuple x k ā then m ā else 0) := by rw [hm]
    _ ≤ ((k + 1 : ℕ) : ℝ) * (Ct * (2 * Real.exp (-κ * Real.log x ^ (0.2 : ℝ)))) :=
        le_trans hmain hGsum
    _ = 2 * Ct * (((k + 1 : ℕ) : ℝ) * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) := by ring
    _ ≤ 2 * Ct * (Real.log x * Real.exp (-κ * Real.log x ^ (0.2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hn1L (Real.exp_pos _).le) (by positivity)
    _ ≤ 2 * Ct * (Real.log x) ^ (-(1 : ℝ)) :=
        mul_le_mul_of_nonneg_left shrink (by positivity)

noncomputable def C_syracZsub : ℝ := C_goodWhp

theorem C_syracZsub_pos : 0 < C_syracZsub := C_goodWhp_pos

/-- The `syracZ_sub_perNGoodMass_bound` cutoff (X-chase): a pure passthrough of
`good_tuple_whp_iid`'s cutoff, `X_syracZsub := X_goodWhp`. -/
noncomputable def X_syracZsub : ℝ := X_goodWhp

theorem syracZ_sub_perNGoodMass_bound_atCX :
    ∀ x : ℝ, X_syracZsub ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          (∀ X : ZMod (3 ^ (n - mZero x)),
              perNGoodMass x n X ≤ ((syracZ (n - mZero x)) X).toReal) ∧
            ∑ X : ZMod (3 ^ (n - mZero x)),
                (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
              ≤ C_syracZsub * (Real.log x) ^ (-(1 : ℝ)) := by
  classical
  have hwhp := good_tuple_whp_iid_atCX
  set x₀ : ℝ := X_goodWhp with hx₀def
  rw [show X_syracZsub = x₀ from rfl]
  intro x hx E hE y hy n hn
  set k := n - mZero x with hk
  have hkn : k ≤ nZero x := le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)
  -- abbreviations for the two masked fiber families
  set F : (Fin k → ℕ) → ZMod (3 ^ k) := fun ā =>
    (fnat k ā : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k))⁻¹ ^ pre ā k with hF
  -- summability of the full and good-restricted fibers
  have hFsumm : ∀ X : ZMod (3 ^ k),
      Summable (fun ā : Fin k → ℕ => if F ā = X then ((geomHalf.iid k) ā).toReal else 0) :=
    fun X => iid_fiber_summable k (fun ā => F ā = X)
  have hGsumm : ∀ X : ZMod (3 ^ k),
      Summable (fun ā : Fin k → ℕ =>
        if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) :=
    fun X => iid_fiber_summable k (fun ā => goodTuple x k ā ∧ F ā = X)
  -- pointwise `perNGoodMass ≤ syracZ.toReal`
  have hpoint : ∀ X : ZMod (3 ^ k),
      perNGoodMass x n X ≤ ((syracZ k) X).toReal := by
    intro X
    rw [perNGoodMass_eq_iid, syracZ_toReal_eq_tsum_fnat]
    refine (hGsumm X).tsum_le_tsum (fun ā => ?_) (hFsumm X)
    by_cases hgx : goodTuple x k ā ∧ F ā = X
    · rw [ite_eq_left hgx, ite_eq_left hgx.2]
    · rw [ite_eq_right hgx]; split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  refine ⟨hpoint, ?_⟩
  -- the residue sum collapses to `ℙ(¬good)` under the iid law
  have hcollapse :
      ∑ X : ZMod (3 ^ k), (((syracZ k) X).toReal - perNGoodMass x n X)
        = ∑' ā : Fin k → ℕ, if ¬ goodTuple x k ā then ((geomHalf.iid k) ā).toReal else 0 := by
    have hterm : ∀ X : ZMod (3 ^ k),
        ((syracZ k) X).toReal - perNGoodMass x n X
          = ∑' ā : Fin k → ℕ,
              ((if F ā = X then ((geomHalf.iid k) ā).toReal else 0)
                - if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) := by
      intro X
      rw [syracZ_toReal_eq_tsum_fnat, perNGoodMass_eq_iid,
        (hFsumm X).tsum_sub (hGsumm X)]
    rw [Finset.sum_congr rfl (fun X _ => hterm X),
      (Summable.tsum_finsetSum (fun X _ => (hFsumm X).sub (hGsumm X))).symm]
    refine tsum_congr fun ā => ?_
    -- fiber count = 1: `∑_X ([F ā=X] − [good ∧ F ā=X]) = [¬good]`
    rw [Finset.sum_sub_distrib]
    have hfull : ∑ X : ZMod (3 ^ k), (if F ā = X then ((geomHalf.iid k) ā).toReal else 0)
        = ((geomHalf.iid k) ā).toReal := by
      rw [Finset.sum_ite_eq Finset.univ (F ā) (fun _ => ((geomHalf.iid k) ā).toReal),
        ite_eq_left (Finset.mem_univ _)]
    by_cases hg : goodTuple x k ā
    · have hgood : ∑ X : ZMod (3 ^ k),
          (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0)
          = ((geomHalf.iid k) ā).toReal := by
        have hcongr : ∀ X : ZMod (3 ^ k),
            (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0)
              = (if F ā = X then ((geomHalf.iid k) ā).toReal else 0) := by
          intro X
          by_cases hX : F ā = X
          · rw [ite_eq_left ⟨hg, hX⟩, ite_eq_left hX]
          · rw [ite_eq_right (fun h => hX h.2), ite_eq_right hX]
        rw [Finset.sum_congr rfl (fun X _ => hcongr X), hfull]
      rw [hfull, hgood, ite_eq_right (not_not.mpr hg), sub_self]
    · have hgood : ∑ X : ZMod (3 ^ k),
          (if goodTuple x k ā ∧ F ā = X then ((geomHalf.iid k) ā).toReal else 0) = 0 :=
        Finset.sum_eq_zero (fun X _ => ite_eq_right (fun h => hg h.1))
      rw [hfull, hgood, ite_eq_left hg, sub_zero]
  rw [hcollapse]
  exact hwhp x hx k hkn

noncomputable def c_harmZfine : ℝ := 0.3

theorem c_harmZfine_pos : 0 < c_harmZfine := by norm_num [c_harmZfine]

noncomputable def C_harmZfine : ℝ := 4 * C_syracZsub

theorem C_harmZfine_pos : 0 < C_harmZfine := by
  unfold C_harmZfine; exact mul_pos (by norm_num) C_syracZsub_pos

/-- The `perNHarmonic_eq_harmZfine_approx` cutoff (X-chase): the witness max-tree copied
verbatim from the `_atC` proof, with `x₀w := X_syracZsub`. -/
noncomputable def X_harmZfine : ℝ := max (max X_cnBound X_syracZsub) (Real.exp 1024)

theorem perNHarmonic_eq_harmZfine_approx_atCX :
    ∀ x : ℝ, X_harmZfine ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNHarmonic x E n - harmZfine x E n| ≤ C_harmZfine * (Real.log x) ^ (-c_harmZfine) := by
  have hwhp := syracZ_sub_perNGoodMass_bound_atCX
  set x₀w : ℝ := X_syracZsub with hx₀wdef
  have hcn := cn_bound_at
  rw [show c_harmZfine = 0.3 from rfl]
  rw [show X_harmZfine = max (max X_cnBound x₀w) (Real.exp 1024) from rfl]
  intro x hx E hE y hy n hn
  show |perNHarmonic x E n - harmZfine x E n| ≤ 4 * C_syracZsub * Real.log x ^ (-(0.3 : ℝ))
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set Cw : ℝ := C_syracZsub with hCwdef
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxcn, hxw⟩, hxe1024⟩ := hx
  have hLpos : (0 : ℝ) < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1024) hxe1024
    rw [Real.log_exp] at h; linarith
  have hL07 : (0 : ℝ) ≤ Real.log x ^ (0.7 : ℝ) := Real.rpow_nonneg hLpos.le _
  obtain ⟨hle, hsum⟩ := hwhp x hxw E hE y hy n hn
  -- termwise: `|perNGoodMass·cn − syracZ·cn| ≤ (syracZ − perNGoodMass)·(Ccn·log^{0.7})`
  have key : ∀ X : ZMod (3 ^ (n - mZero x)),
      |perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X|
        ≤ (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := by
    intro X
    rw [← sub_mul, abs_mul,
      abs_of_nonpos (by linarith [hle X] : perNGoodMass x n X - ((syracZ (n - mZero x)) X).toReal ≤ 0),
      abs_of_nonneg (cn_nonneg x E n X), neg_sub]
    exact mul_le_mul_of_nonneg_left (hcn x hxcn E hE y hy n hn X)
      (by linarith [hle X])
  -- `log^{0.7}·log^{-1} = log^{-0.3}`
  have hmul : Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1 : ℝ)) = Real.log x ^ (-(0.3 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  rw [perNHarmonic_eq_sum_cn x E n hxe1024
      (le_trans (Nat.sub_le _ _) (mem_Iy_le_nZero hn)),
    harmZfine_eq_sum_cn, ← Finset.sum_sub_distrib]
  calc |∑ X : ZMod (3 ^ (n - mZero x)),
          (perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X)|
      ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          |perNGoodMass x n X * cn x E n X - ((syracZ (n - mZero x)) X).toReal * cn x E n X| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ X : ZMod (3 ^ (n - mZero x)),
          (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X)
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := Finset.sum_le_sum (fun X _ => key X)
    _ = (∑ X : ZMod (3 ^ (n - mZero x)),
          (((syracZ (n - mZero x)) X).toReal - perNGoodMass x n X))
            * (Ccn * Real.log x ^ (0.7 : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ (Cw * Real.log x ^ (-(1 : ℝ))) * (Ccn * Real.log x ^ (0.7 : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = Ccn * Cw * Real.log x ^ (-(0.3 : ℝ)) := by rw [← hmul]; ring

noncomputable def c_mainZbridge : ℝ := 1

theorem c_mainZbridge_pos : 0 < c_mainZbridge := by norm_num [c_mainZbridge]

noncomputable def C_mainZbridge : ℝ :=
  4 * C_fineScale 1.7 * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ))

theorem C_mainZbridge_pos : 0 < C_mainZbridge := by
  unfold C_mainZbridge
  exact mul_pos (mul_pos (by norm_num) (C_fineScale_pos 1.7))
    (Real.rpow_pos_of_pos (by norm_num) _)

noncomputable def X_mainZbridge : ℝ :=
  max (Real.exp 200000) (max X_twoMZero (max X_mZeroLin X_cnBound))

theorem harmZfine_to_mainZ_at :
    ∀ x : ℝ, X_mainZbridge ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |harmZfine x E n - mainZ x E| ≤ C_mainZbridge * (Real.log x) ^ (-c_mainZbridge) := by
  have htwo := two_mZero_le_of_mem_Iy_at
  have hmzlin := mZero_ge_lin_at
  have hCfsm : (0 : ℝ) < C_fineScale 1.7 := C_fineScale_pos 1.7
  have hfsm := fine_scale_mixing_at 1.7 (by norm_num)
  have hCcnpos : (0 : ℝ) < (4 : ℝ) := by norm_num
  have hcnb := cn_bound_at
  unfold C_mainZbridge X_mainZbridge
  rw [show c_mainZbridge = 1 from rfl]
  set Cfsm : ℝ := C_fineScale 1.7 with hCfsmdef
  set Ccn : ℝ := (4 : ℝ) with hCcndef
  set x1 : ℝ := X_twoMZero with hx1def
  set x2 : ℝ := X_mZeroLin with hx2def
  set xcn : ℝ := X_cnBound with hxcndef
  intro x hx E hE y hy n hn
  have h200 : Real.exp 200000 ≤ x := le_trans (le_max_left _ _) hx
  have hrest : max x1 (max x2 xcn) ≤ x := le_trans (le_max_right _ _) hx
  have hxx1 : x1 ≤ x := le_trans (le_max_left _ _) hrest
  have hx2xcn : max x2 xcn ≤ x := le_trans (le_max_right _ _) hrest
  have hxx2 : x2 ≤ x := le_trans (le_max_left _ _) hx2xcn
  have hxxcn : xcn ≤ x := le_trans (le_max_right _ _) hx2xcn
  have hL200 : (200000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 200000]; exact Real.log_le_log (Real.exp_pos _) h200
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hmn : mZero x ≤ n - mZero x := by have := htwo x hxx1 y hy n hn; omega
  have hmzR : (1 / 200000 : ℝ) * Real.log x ≤ (mZero x : ℝ) := hmzlin x hxx2
  have hm1R : (1 : ℝ) ≤ (mZero x : ℝ) := by nlinarith [hmzR, hL200]
  have hm1 : 1 ≤ mZero x := by exact_mod_cast hm1R
  have hcn : ∀ X : ZMod (3 ^ (n - mZero x)), cn x E n X ≤ Ccn * Real.log x ^ (0.7 : ℝ) :=
    fun X => hcnb x hxxcn E hE y hy n hn X
  have hkey := harmZfine_sub_mainZ_le_osc hmn hcn
  have hosc := hfsm (n - mZero x) (mZero x) hmn hm1
  have hCnn : (0 : ℝ) ≤ Ccn * Real.log x ^ (0.7 : ℝ) := by positivity
  have hc0pos : (0 : ℝ) < (1 / 200000 : ℝ) * Real.log x := by positivity
  have hmono : (mZero x : ℝ) ^ (-(1.7 : ℝ))
      ≤ ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hc0pos hmzR (by norm_num)
  have hsplit : ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ))
      = (1 / 200000 : ℝ) ^ (-(1.7 : ℝ)) * Real.log x ^ (-(1.7 : ℝ)) :=
    Real.mul_rpow (by norm_num) hLpos.le
  have hcomb : Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1.7 : ℝ)) = Real.log x ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hLpos]; norm_num
  calc |harmZfine x E n - mainZ x E|
      ≤ (Ccn * Real.log x ^ (0.7 : ℝ))
          * osc (mZero x) (n - mZero x) hmn (fun Y => ((syracZ (n - mZero x)) Y).toReal) := hkey
    _ ≤ (Ccn * Real.log x ^ (0.7 : ℝ)) * (Cfsm * (mZero x : ℝ) ^ (-(1.7 : ℝ))) :=
        mul_le_mul_of_nonneg_left hosc hCnn
    _ ≤ (Ccn * Real.log x ^ (0.7 : ℝ)) * (Cfsm * ((1 / 200000 : ℝ) * Real.log x) ^ (-(1.7 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hCnn
        exact mul_le_mul_of_nonneg_left hmono hCfsm.le
    _ = (Ccn * Cfsm * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ)))
          * (Real.log x ^ (0.7 : ℝ) * Real.log x ^ (-(1.7 : ℝ))) := by rw [hsplit]; ring
    _ = (Ccn * Cfsm * (1 / 200000 : ℝ) ^ (-(1.7 : ℝ))) * Real.log x ^ (-(1 : ℝ)) := by rw [hcomb]

noncomputable def c_harmonicZ : ℝ := min c_harmZfine c_mainZbridge

theorem c_harmonicZ_pos : 0 < c_harmonicZ :=
  lt_min c_harmZfine_pos c_mainZbridge_pos

noncomputable def C_harmonicZ : ℝ := C_harmZfine + C_mainZbridge

theorem C_harmonicZ_pos : 0 < C_harmonicZ :=
  add_pos C_harmZfine_pos C_mainZbridge_pos

/-- The `harmonic_to_Z` cutoff (X-chase): the witness max-tree copied verbatim from the
`_atC` proof, with `x1 := X_harmZfine`, `x2 := X_mainZbridge`. -/
noncomputable def X_harmonicZ : ℝ := max (max X_harmZfine X_mainZbridge) (Real.exp 1)

/-- Sibling of `harmonic_to_Z` with the `c`/`C` slots pinned at
(`c_harmonicZ`, `C_harmonicZ`) and the cutoff at `X_harmonicZ` (X-chase). -/
theorem harmonic_to_Z_atCX :
    ∀ x : ℝ, X_harmonicZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNHarmonic x E n - mainZ x E| ≤ C_harmonicZ * (Real.log x) ^ (-c_harmonicZ) := by
  have h1 := perNHarmonic_eq_harmZfine_approx_atCX
  set x1 : ℝ := X_harmZfine with hx1def
  have h2 := harmZfine_to_mainZ_at
  set C1 : ℝ := C_harmZfine with hC1def
  set C2 : ℝ := C_mainZbridge with hC2def
  set x2 : ℝ := X_mainZbridge with hx2def
  have hC1 : 0 < C1 := C_harmZfine_pos
  have hC2 : 0 < C2 := C_mainZbridge_pos
  set c1 : ℝ := c_harmZfine with hc1def
  set c2 : ℝ := c_mainZbridge with hc2def
  have hc1 : 0 < c1 := c_harmZfine_pos
  have hc2 : 0 < c2 := c_mainZbridge_pos
  rw [show C_harmonicZ = C1 + C2 from rfl, show c_harmonicZ = min c1 c2 from rfl]
  rw [show X_harmonicZ = max (max x1 x2) (Real.exp 1) from rfl]
  intro x hx E hE y hy n hn
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set L := Real.log x with hLdef
  have hLc1 : L ^ (-c1) ≤ L ^ (-(min c1 c2)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_left _ _))
  have hLc2 : L ^ (-c2) ≤ L ^ (-(min c1 c2)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (min_le_right _ _))
  have hp1 := h1 x hx1 E hE y hy n hn
  have hp2 := h2 x hx2 E hE y hy n hn
  calc |perNHarmonic x E n - mainZ x E|
      ≤ |perNHarmonic x E n - harmZfine x E n| + |harmZfine x E n - mainZ x E| :=
        abs_sub_le _ _ _
    _ ≤ C1 * L ^ (-c1) + C2 * L ^ (-c2) := add_le_add hp1 hp2
    _ ≤ C1 * L ^ (-(min c1 c2)) + C2 * L ^ (-(min c1 c2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLc1 hC1.le)
          (mul_le_mul_of_nonneg_left hLc2 hC2.le)
    _ = (C1 + C2) * L ^ (-(min c1 c2)) := by ring

/-- An indicator expectation is at most the total mass `1`. -/
theorem PMF.expect_indicator_le_one {α : Type*} (p : PMF α) (S : Set α) :
    p.expect (Set.indicator S 1) ≤ 1 := by
  have hsum1 : Summable (fun a => (p a).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  have htot : ∑' a, (p a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), p.tsum_coe]; simp
  have hterm : ∀ a, (p a).toReal * Set.indicator S 1 a ≤ (p a).toReal := by
    intro a
    by_cases h : a ∈ S
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  have htermnn : ∀ a, 0 ≤ (p a).toReal * Set.indicator S 1 a := fun a =>
    mul_nonneg ENNReal.toReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) a)
  have hfs : Summable (fun a => (p a).toReal * Set.indicator S 1 a) :=
    Summable.of_nonneg_of_le htermnn hterm hsum1
  calc p.expect (Set.indicator S 1) = ∑' a, (p a).toReal * Set.indicator S 1 a := rfl
    _ ≤ ∑' a, (p a).toReal := hfs.tsum_le_tsum hterm hsum1
    _ = 1 := htot

noncomputable def X_IyCard : ℝ := Real.exp ((2000 : ℝ) ^ (5 : ℕ))

-- HEARTBEAT: floor/ceiling lattice count over rpow window endpoints; many small linarith calls
-- over rpow atoms exhaust the default per-declaration budget cumulatively.
set_option maxHeartbeats 800000 in
theorem Iy_card_bracket_atX :
    ∀ x : ℝ, X_IyCard ≤ x → ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
      (alpha - 1) * Real.log y / Real.log (4 / 3) - 2 * Real.log x ^ (0.8 : ℝ) - 1
          ≤ ((Iy x y).card : ℝ)
        ∧ ((Iy x y).card : ℝ)
          ≤ (alpha - 1) * Real.log y / Real.log (4 / 3) - 2 * Real.log x ^ (0.8 : ℝ) + 1 := by
  rw [show X_IyCard = Real.exp ((2000 : ℝ) ^ (5 : ℕ)) from rfl]
  intro x hx y hy
  have hyval : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLT5 : (2000 : ℝ) ^ (5 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp ((2000 : ℝ) ^ (5 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hLbig : (3.2e16 : ℝ) ≤ Real.log x := by
    rw [show (3.2e16 : ℝ) = (2000 : ℝ) ^ (5 : ℕ) by norm_num]; exact hLT5
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hy0 : (0 : ℝ) < y := by
    rcases hyval with h | h <;> rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  have halpha1 : (0 : ℝ) < alpha - 1 := by norm_num [alpha]
  have hly_ge : Real.log x ≤ Real.log y := by
    rcases hyval with h | h
    · rw [h, Real.log_rpow hxpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ alpha - 1 by norm_num [alpha]) hLpos.le]
    · rw [h, Real.log_rpow hxpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ alpha ^ 2 - 1 by norm_num [alpha]) hLpos.le]
  have hlynn : (0 : ℝ) ≤ Real.log y := le_trans hLpos.le hly_ge
  have hly_le : Real.log y ≤ alpha ^ 2 * Real.log x := by
    rcases hyval with h | h
    · rw [h, Real.log_rpow hxpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ alpha ^ 2 - alpha by norm_num [alpha]) hLpos.le]
    · rw [h, Real.log_rpow hxpos]
  have hlog43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_ub : Real.log (4 / 3) ≤ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
  have hlog43_lb : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h34 : Real.log (3 / 4) ≤ 3 / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log (4 / 3) = -Real.log (3 / 4) := by
      rw [show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith [hinv]
  -- `log^{0.8}x ≤ log x/2000`
  have h02 : (2000 : ℝ) ≤ Real.log x ^ (0.2 : ℝ) := by
    have hcomp : ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) = 2000 := by
      rw [← Real.rpow_natCast (2000 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2000),
        show ((5 : ℕ) : ℝ) * (0.2 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc (2000 : ℝ) = ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) := hcomp.symm
      _ ≤ Real.log x ^ (0.2 : ℝ) := Real.rpow_le_rpow (by positivity) hLT5 (by norm_num)
  have hsplit : Real.log x ^ (0.2 : ℝ) * Real.log x ^ (0.8 : ℝ) = Real.log x := by
    rw [← Real.rpow_add hLpos, show (0.2 : ℝ) + 0.8 = 1 by norm_num, Real.rpow_one]
  have h08nn : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLpos.le _
  have hL08 : Real.log x ^ (0.8 : ℝ) ≤ Real.log x / 2000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
    nlinarith [mul_le_mul_of_nonneg_right h02 h08nn, hsplit]
  -- endpoint values and the width
  have hIyHi_eq : IyHi x y
      = (alpha * Real.log y - Real.log x) / Real.log (4 / 3) - Real.log x ^ (0.8 : ℝ) := by
    rw [IyHi, Real.log_div (Real.rpow_pos_of_pos hy0 alpha).ne' hxpos.ne', Real.log_rpow hy0]
  have hIyLo_eq : IyLo x y
      = (Real.log y - Real.log x) / Real.log (4 / 3) + Real.log x ^ (0.8 : ℝ) := by
    rw [IyLo, Real.log_div hy0.ne' hxpos.ne']
  have hW : IyHi x y - IyLo x y
      = (alpha - 1) * Real.log y / Real.log (4 / 3) - 2 * Real.log x ^ (0.8 : ℝ) := by
    rw [hIyHi_eq, hIyLo_eq]; ring
  -- width lower bound `≥ 0.002·log x`
  have hwidth_term : 3 * ((alpha - 1) * Real.log y)
      ≤ (alpha - 1) * Real.log y / Real.log (4 / 3) := by
    rw [le_div_iff₀ hlog43pos]
    have h3nn : (0 : ℝ) ≤ 3 * ((alpha - 1) * Real.log y) :=
      mul_nonneg (by norm_num) (mul_nonneg halpha1.le hlynn)
    nlinarith [mul_le_mul_of_nonneg_left hlog43_ub h3nn]
  have hkey1 : 0.003 * Real.log x ≤ 3 * ((alpha - 1) * Real.log y) := by
    nlinarith [mul_le_mul_of_nonneg_left hly_ge
        (show (0 : ℝ) ≤ 3 * (alpha - 1) by norm_num [alpha]),
      mul_le_mul_of_nonneg_right (show (0.003 : ℝ) ≤ 3 * (alpha - 1) by norm_num [alpha])
        hLpos.le]
  have hwidth : 0.002 * Real.log x ≤ IyHi x y - IyLo x y := by
    rw [hW]; linarith [hwidth_term, hL08, hkey1]
  -- endpoints sit in `[0, n₀]`
  have hIyLo_nn : (0 : ℝ) ≤ IyLo x y := by
    rw [hIyLo_eq]
    have : (0 : ℝ) ≤ (Real.log y - Real.log x) / Real.log (4 / 3) :=
      div_nonneg (by linarith [hly_ge]) hlog43pos.le
    linarith [h08nn]
  have hIyHi_nn : (0 : ℝ) ≤ IyHi x y := by linarith [hwidth, hIyLo_nn, hLpos]
  have hIyHi_le_nZ : IyHi x y ≤ (nZero x : ℝ) := by
    have hann : (0 : ℝ) ≤ alpha * Real.log y - Real.log x := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ alpha by norm_num [alpha]) hlynn
      rw [one_mul] at h
      linarith [hly_ge]
    have hup : alpha * Real.log y - Real.log x ≤ 0.0031 * Real.log x := by
      have h1 := mul_le_mul_of_nonneg_left hly_le (show (0 : ℝ) ≤ alpha by norm_num [alpha])
      have h2 := mul_le_mul_of_nonneg_right
        (show alpha * alpha ^ 2 ≤ 1.0031 by norm_num [alpha]) hLpos.le
      nlinarith [h1, h2]
    have hdiv4 : (alpha * Real.log y - Real.log x) / Real.log (4 / 3)
        ≤ 4 * (alpha * Real.log y - Real.log x) := by
      rw [div_le_iff₀ hlog43pos]
      nlinarith [mul_le_mul_of_nonneg_left hlog43_lb hann]
    have hlog2ub : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hnZ : Real.log x / 7 - 1 ≤ (nZero x : ℝ) := by
      have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hfl := Nat.lt_floor_add_one (Real.log x / (10 * Real.log 2))
      have h7 : Real.log x / 7 ≤ Real.log x / (10 * Real.log 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [hLpos.le, hlog2ub]
      rw [nZero]
      linarith [hfl, h7]
    rw [hIyHi_eq]
    linarith [hdiv4, hup, hnZ, hLbig, h08nn]
  -- the integer interval
  have haR_lt : ((⌈IyLo x y⌉₊ : ℝ)) < IyLo x y + 1 := Nat.ceil_lt_add_one hIyLo_nn
  have haR_ge : IyLo x y ≤ ((⌈IyLo x y⌉₊ : ℝ)) := Nat.le_ceil _
  have hbR_gt : IyHi x y - 1 < ((⌊IyHi x y⌋₊ : ℝ)) := by
    have := Nat.lt_floor_add_one (IyHi x y); linarith
  have hbR_le : ((⌊IyHi x y⌋₊ : ℝ)) ≤ IyHi x y := Nat.floor_le hIyHi_nn
  have hab : ⌈IyLo x y⌉₊ ≤ ⌊IyHi x y⌋₊ := by
    have : ((⌈IyLo x y⌉₊ : ℝ)) < ((⌊IyHi x y⌋₊ : ℝ)) := by linarith [hwidth, hLbig]
    exact_mod_cast this.le
  have hsub1 : Finset.Icc ⌈IyLo x y⌉₊ ⌊IyHi x y⌋₊ ⊆ Iy x y := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Iy, Finset.mem_filter, Finset.mem_range]
    have h1 : IyLo x y ≤ (n : ℝ) := le_trans haR_ge (by exact_mod_cast hn.1)
    have h2 : (n : ℝ) ≤ IyHi x y := le_trans (by exact_mod_cast hn.2) hbR_le
    have h4 : n ≤ nZero x := by exact_mod_cast le_trans h2 hIyHi_le_nZ
    exact ⟨by omega, h1, h2⟩
  have hsub2 : Iy x y ⊆ Finset.Icc ⌈IyLo x y⌉₊ ⌊IyHi x y⌋₊ := by
    intro n hn
    rw [Iy, Finset.mem_filter] at hn
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr hn.2.1, Nat.le_floor hn.2.2⟩
  have hcardR : ((Finset.Icc ⌈IyLo x y⌉₊ ⌊IyHi x y⌋₊).card : ℝ)
      = ((⌊IyHi x y⌋₊ : ℝ)) + 1 - ((⌈IyLo x y⌉₊ : ℝ)) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega : ⌈IyLo x y⌉₊ ≤ ⌊IyHi x y⌋₊ + 1)]
    push_cast; ring
  have hle1 : ((Finset.Icc ⌈IyLo x y⌉₊ ⌊IyHi x y⌋₊).card : ℝ) ≤ ((Iy x y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub1
  have hle2 : ((Iy x y).card : ℝ) ≤ ((Finset.Icc ⌈IyLo x y⌉₊ ⌊IyHi x y⌋₊).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub2
  constructor
  · rw [← hW]; linarith [hle1, hcardR, haR_lt, hbR_gt]
  · rw [← hW]; linarith [hle2, hcardR, haR_ge, hbR_le]

noncomputable def C_mainZ : ℝ := C_perNHarm + C_harmonicZ + 1000 * (1 + C_fpApprox)

theorem C_mainZ_pos : 0 < C_mainZ :=
  add_pos (add_pos C_perNHarm_pos C_harmonicZ_pos)
    (by nlinarith [C_fpApprox_pos])

/-- The `mainZ_bound` cutoff (X-chase): the witness max-tree copied verbatim from the
`_atC` proof, with `xA := X_perNHarm`, `xB := X_harmonicZ`, `x8 := X_fpApprox`,
`xI := X_IyCard`. -/
noncomputable def X_mainZ : ℝ :=
  max (max X_perNHarm X_harmonicZ)
    (max X_fpApprox (max X_IyCard (Real.exp ((2000 : ℝ) ^ (5 : ℕ)))))

-- HEARTBEAT: assembles four ∃-lemmas and a lattice count; the cumulative linarith/nlinarith
-- budget exceeds the default.
set_option maxHeartbeats 800000 in

theorem mainZ_bound_atCX :
    ∀ x : ℝ, X_mainZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) → |mainZ x E| ≤ C_mainZ := by
  classical
  have hA := perNTerm_harmonic_approx_atCX
  have hB := harmonic_to_Z_atCX
  have h8 := first_passage_approx_atCX
  have hIcard := Iy_card_bracket_atX
  set xA : ℝ := X_perNHarm with hxAdef
  set xB : ℝ := X_harmonicZ with hxBdef
  set x8 : ℝ := X_fpApprox with hx8def
  set xI : ℝ := X_IyCard with hxIdef
  set cA : ℝ := c_perNHarm with hcAdef
  set CA : ℝ := C_perNHarm with hCAdef
  set cB : ℝ := c_harmonicZ with hcBdef
  set CB : ℝ := C_harmonicZ with hCBdef
  set c8 : ℝ := c_fpApprox with hc8def
  set C8 : ℝ := C_fpApprox with hC8def
  have hcA : 0 < cA := c_perNHarm_pos
  have hCA : 0 < CA := C_perNHarm_pos
  have hcB : 0 < cB := c_harmonicZ_pos
  have hCB : 0 < CB := C_harmonicZ_pos
  have hc8 : 0 < c8 := c_fpApprox_pos
  have hC8 : 0 < C8 := C_fpApprox_pos
  rw [show C_mainZ = CA + CB + 1000 * (1 + C8) from rfl]
  rw [show X_mainZ = max (max xA xB)
      (max x8 (max xI (Real.exp ((2000 : ℝ) ^ (5 : ℕ))))) from rfl]
  intro x hx E hE
  simp only [max_le_iff] at hx
  obtain ⟨⟨hxA, hxB⟩, hx8, hxI, hxT⟩ := hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxT
  have hLT5 : (2000 : ℝ) ^ (5 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp ((2000 : ℝ) ^ (5 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) hxT
  have hLbig : (3.2e16 : ℝ) ≤ Real.log x := by
    rw [show (3.2e16 : ℝ) = (2000 : ℝ) ^ (5 : ℕ) by norm_num]; exact hLT5
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by linarith
  -- work in the window `y = x^α`
  have hy : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
  have hlogy : Real.log (x ^ alpha) = alpha * Real.log x := Real.log_rpow hxpos alpha
  have hnrmpos : (0 : ℝ) < (alpha - 1) / 2 * Real.log (x ^ alpha) := by
    rw [hlogy]
    exact mul_pos (by norm_num [alpha]) (mul_pos (by norm_num [alpha]) hLpos)
  have hnrm_le_L : (alpha - 1) / 2 * Real.log (x ^ alpha) ≤ Real.log x := by
    rw [hlogy]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - (alpha - 1) / 2 * alpha by norm_num [alpha])
      hLpos.le]
  -- `mainZ ≥ 0`
  have hZnn : 0 ≤ mainZ x E := by
    rw [mainZ]
    refine tsum_nonneg fun M => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (Nat.cast_nonneg M)
    · exact le_rfl
  -- per-`n` lower bound: `mainZ − (CA + CB) ≤ perNTerm·norm`
  have hLcA : Real.log x ^ (-cA) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLcB : Real.log x ^ (-cB) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hLc8 : Real.log x ^ (-c8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hlow : ∀ n ∈ Iy x (x ^ alpha),
      mainZ x E - (CA + CB)
        ≤ perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
    intro n hn
    have h1 := (abs_le.mp (hA x hxA E hE _ hy n hn)).1
    have h2 := (abs_le.mp (hB x hxB E hE _ hy n hn)).1
    -- clear the divisions in `h1` by multiplying through `norm > 0`
    have h1' : perNHarmonic x E n - CA * Real.log x ^ (-cA)
        ≤ perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hnrmpos.le
      rw [sub_mul, div_mul_cancel₀ _ hnrmpos.ne', neg_mul,
        div_mul_cancel₀ _ hnrmpos.ne'] at hmul
      linarith
    have hCAle : CA * Real.log x ^ (-cA) ≤ CA :=
      mul_le_of_le_one_right hCA.le hLcA
    have hCBle : CB * Real.log x ^ (-cB) ≤ CB :=
      mul_le_of_le_one_right hCB.le hLcB
    linarith
  -- sum over `I_y`, compare with the (5.8) formula and `ℙ ≤ 1`
  have hsum : ((Iy x (x ^ alpha)).card : ℝ) * (mainZ x E - (CA + CB))
      ≤ approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) := by
    have h := Finset.card_nsmul_le_sum (Iy x (x ^ alpha))
      (fun n => perNTerm x E (x ^ alpha) n * ((alpha - 1) / 2 * Real.log (x ^ alpha)))
      (mainZ x E - (CA + CB)) hlow
    rw [nsmul_eq_mul] at h
    rw [approxMainTerm_eq_sum_perNTerm, Finset.sum_mul]
    exact h
  have h8x := (abs_le.mp (h8 x hx8 E hE _ hy)).1
  have hexp1 : (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha)).expect
      (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) ≤ 1 :=
    PMF.expect_indicator_le_one _ _
  have hAMT : approxMainTerm x E (x ^ alpha) ≤ 1 + C8 := by
    have hC8le : C8 * Real.log x ^ (-c8) ≤ C8 := mul_le_of_le_one_right hC8.le hLc8
    linarith
  -- the count lower bound `0.001·log x ≤ #I_y`
  have hcard : 0.001 * Real.log x ≤ ((Iy x (x ^ alpha)).card : ℝ) := by
    have hbr := (hIcard x hxI _ hy).1
    have hlog43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hlog43_ub : Real.log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have hlynn : (0 : ℝ) ≤ Real.log (x ^ alpha) := by
      rw [hlogy]; exact mul_nonneg (by norm_num [alpha]) hLpos.le
    have hwt : 3 * ((alpha - 1) * Real.log (x ^ alpha))
        ≤ (alpha - 1) * Real.log (x ^ alpha) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hlog43pos]
      have h3nn : (0 : ℝ) ≤ 3 * ((alpha - 1) * Real.log (x ^ alpha)) :=
        mul_nonneg (by norm_num)
          (mul_nonneg (show (0 : ℝ) ≤ alpha - 1 by norm_num [alpha]) hlynn)
      nlinarith [mul_le_mul_of_nonneg_left hlog43_ub h3nn]
    have h02 : (2000 : ℝ) ≤ Real.log x ^ (0.2 : ℝ) := by
      have hcomp : ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) = 2000 := by
        rw [← Real.rpow_natCast (2000 : ℝ) 5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2000),
          show ((5 : ℕ) : ℝ) * (0.2 : ℝ) = 1 by norm_num, Real.rpow_one]
      calc (2000 : ℝ) = ((2000 : ℝ) ^ (5 : ℕ)) ^ (0.2 : ℝ) := hcomp.symm
        _ ≤ Real.log x ^ (0.2 : ℝ) := Real.rpow_le_rpow (by positivity) hLT5 (by norm_num)
    have hsplit : Real.log x ^ (0.2 : ℝ) * Real.log x ^ (0.8 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hLpos, show (0.2 : ℝ) + 0.8 = 1 by norm_num, Real.rpow_one]
    have h08nn : (0 : ℝ) ≤ Real.log x ^ (0.8 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hL08 : Real.log x ^ (0.8 : ℝ) ≤ Real.log x / 2000 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
      nlinarith [mul_le_mul_of_nonneg_right h02 h08nn, hsplit]
    have hgrow : 0.003 * Real.log x ≤ 3 * ((alpha - 1) * Real.log (x ^ alpha)) := by
      rw [hlogy]
      nlinarith [mul_le_mul_of_nonneg_right
        (show (0.003 : ℝ) ≤ 3 * ((alpha - 1) * alpha) by norm_num [alpha]) hLpos.le]
    linarith [hbr, hwt, hL08, hgrow, hLbig]
  -- collapse
  rw [abs_of_nonneg hZnn]
  by_cases hZsmall : mainZ x E ≤ CA + CB
  · nlinarith [hC8.le]
  · push Not at hZsmall
    have hpos : (0 : ℝ) < mainZ x E - (CA + CB) := by linarith
    have hA1 : (0.001 * Real.log x) * (mainZ x E - (CA + CB))
        ≤ ((Iy x (x ^ alpha)).card : ℝ) * (mainZ x E - (CA + CB)) :=
      mul_le_mul_of_nonneg_right hcard hpos.le
    have hA2 : approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha))
        ≤ (1 + C8) * Real.log x := by
      have h1 : approxMainTerm x E (x ^ alpha) * ((alpha - 1) / 2 * Real.log (x ^ alpha))
          ≤ (1 + C8) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) :=
        mul_le_mul_of_nonneg_right hAMT hnrmpos.le
      have h2 : (1 + C8) * ((alpha - 1) / 2 * Real.log (x ^ alpha)) ≤ (1 + C8) * Real.log x :=
        mul_le_mul_of_nonneg_left hnrm_le_L (by linarith)
      linarith
    have hfin : 0.001 * (mainZ x E - (CA + CB)) ≤ 1 + C8 := by
      have hchain : (0.001 * Real.log x) * (mainZ x E - (CA + CB)) ≤ (1 + C8) * Real.log x := by
        linarith [hA1, hsum, hA2]
      nlinarith [hchain, hLpos, hpos]
    linarith

noncomputable def c_perNTermEval : ℝ := min c_perNHarm c_harmonicZ

theorem c_perNTermEval_pos : 0 < c_perNTermEval :=
  lt_min c_perNHarm_pos c_harmonicZ_pos

noncomputable def C_perNTermEval : ℝ := C_perNHarm + C_harmonicZ

theorem C_perNTermEval_pos : 0 < C_perNTermEval :=
  add_pos C_perNHarm_pos C_harmonicZ_pos

/-- The `perNTerm_eval` cutoff (X-chase): the witness max-tree copied verbatim from the
`_atC` proof, with `xA := X_perNHarm`, `xB := X_harmonicZ`. -/
noncomputable def X_perNTermEval : ℝ := max (max X_perNHarm X_harmonicZ) (Real.exp 1)

/-- Sibling of `perNTerm_eval` with the `c`/`C` slots pinned at
(`c_perNTermEval`, `C_perNTermEval`) and the cutoff at `X_perNTermEval` (X-chase). -/
theorem perNTerm_eval_atCX :
    ∀ x : ℝ, X_perNTermEval ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ), ∀ n ∈ Iy x y,
          |perNTerm x E y n - mainZ x E / ((alpha - 1) / 2 * Real.log y)|
            ≤ C_perNTermEval * (Real.log x) ^ (-c_perNTermEval)
              / ((alpha - 1) / 2 * Real.log y) := by
  have hA := perNTerm_harmonic_approx_atCX
  have hB := harmonic_to_Z_atCX
  set xA : ℝ := X_perNHarm with hxAdef
  set xB : ℝ := X_harmonicZ with hxBdef
  set CA : ℝ := C_perNHarm with hCAdef
  set CB : ℝ := C_harmonicZ with hCBdef
  have hCA : 0 < CA := C_perNHarm_pos
  have hCB : 0 < CB := C_harmonicZ_pos
  set cA : ℝ := c_perNHarm with hcAdef
  set cB : ℝ := c_harmonicZ with hcBdef
  have hcA : 0 < cA := c_perNHarm_pos
  have hcB : 0 < cB := c_harmonicZ_pos
  rw [show C_perNTermEval = CA + CB from rfl, show c_perNTermEval = min cA cB from rfl]
  rw [show X_perNTermEval = max (max xA xB) (Real.exp 1) from rfl]
  intro x hx E hE y hy n hn
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxA : xA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : xB ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x with hLdef
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  have hLy : 0 < Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hxpos]; exact mul_pos halpha0 hL0
    · rw [Real.log_rpow hxpos]; exact mul_pos (pow_pos halpha0 2) hL0
  have hnormpos : 0 < (alpha - 1) / 2 * Real.log y := mul_pos (by norm_num [alpha]) hLy
  set c := min cA cB with hcdef
  have hccA : c ≤ cA := min_le_left _ _
  have hccB : c ≤ cB := min_le_right _ _
  have hLcA : L ^ (-cA) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hccA)
  have hLcB : L ^ (-cB) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hccB)
  have hApiece := hA x hxA E hE y hy n hn
  have hBpiece := hB x hxB E hE y hy n hn
  set norm := (alpha - 1) / 2 * Real.log y with hnormdef
  -- clean two-term split through the shared harmonic content
  have hsplit : perNTerm x E y n - mainZ x E / norm
      = (perNTerm x E y n - perNHarmonic x E n / norm)
        + (perNHarmonic x E n - mainZ x E) / norm := by
    field_simp; ring
  calc |perNTerm x E y n - mainZ x E / norm|
      ≤ |perNTerm x E y n - perNHarmonic x E n / norm|
        + |(perNHarmonic x E n - mainZ x E) / norm| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ CA * L ^ (-cA) / norm + CB * L ^ (-cB) / norm := by
        refine add_le_add hApiece ?_
        rw [abs_div, abs_of_pos hnormpos]
        exact div_le_div_of_nonneg_right hBpiece hnormpos.le
    _ ≤ CA * L ^ (-c) / norm + CB * L ^ (-c) / norm := by
        refine add_le_add ?_ ?_
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLcA hCA.le) hnormpos.le
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLcB hCB.le) hnormpos.le
    _ = (CA + CB) * L ^ (-c) / norm := by ring

noncomputable def c_IyRatio : ℝ := 0.2

theorem c_IyRatio_pos : 0 < c_IyRatio := by norm_num [c_IyRatio]

noncomputable def X_IyRatio : ℝ := max X_IyCard (Real.exp ((2000 : ℝ) ^ (5 : ℕ)))

/-- (5.9) count ratio at the explicit cutoff `X_IyRatio` (X-chase). -/
theorem Iy_count_ratio_atCX :
    ∀ x : ℝ, X_IyRatio ≤ x →
      ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        |((Iy x y).card : ℝ) / ((alpha - 1) / 2 * Real.log y) - 2 / Real.log (4 / 3)|
          ≤ 6000 * (Real.log x) ^ (-c_IyRatio) := by
  have hB := Iy_card_bracket_atX
  set xB : ℝ := X_IyCard with hxBdef
  rw [show c_IyRatio = 0.2 from rfl]
  rw [show X_IyRatio = max xB (Real.exp ((2000 : ℝ) ^ (5 : ℕ))) from rfl]
  intro x hx y hy
  have hxB : xB ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp ((2000 : ℝ) ^ (5 : ℕ)) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hLT5 : (2000 : ℝ) ^ (5 : ℕ) ≤ Real.log x := by
    rw [← Real.log_exp ((2000 : ℝ) ^ (5 : ℕ))]
    exact Real.log_le_log (Real.exp_pos _) hxe
  have hLpos : (0 : ℝ) < Real.log x := lt_of_lt_of_le (by positivity) hLT5
  have hL1 : (1 : ℝ) ≤ Real.log x := le_trans (by norm_num) hLT5
  have hyval : y = x ^ alpha ∨ y = x ^ alpha ^ 2 := by simpa [Set.mem_insert_iff] using hy
  have hy0 : (0 : ℝ) < y := by
    rcases hyval with h | h <;> rw [h] <;> exact Real.rpow_pos_of_pos hxpos _
  have halpha1 : (0 : ℝ) < alpha - 1 := by norm_num [alpha]
  have hly_ge : Real.log x ≤ Real.log y := by
    rcases hyval with h | h
    · rw [h, Real.log_rpow hxpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ alpha - 1 by norm_num [alpha]) hLpos.le]
    · rw [h, Real.log_rpow hxpos]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ alpha ^ 2 - 1 by norm_num [alpha]) hLpos.le]
  have hlog43pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  obtain ⟨hlo, hhi⟩ := hB x hxB y hy
  -- opaque rpow atoms: `u = log^{0.8}x`, `v = log^{-0.2}x`, glued by `v·log x = u`
  set L := Real.log x with hLdef
  set u := L ^ (0.8 : ℝ) with hudef
  set v := L ^ (-(0.2 : ℝ)) with hvdef
  have hvL : v * L = u := by
    rw [hudef, hvdef, ← Real.rpow_add_one hLpos.ne']; norm_num
  have hu1 : (1 : ℝ) ≤ u := by
    calc (1 : ℝ) = (1 : ℝ) ^ (0.8 : ℝ) := (Real.one_rpow _).symm
      _ ≤ u := Real.rpow_le_rpow (by norm_num) hL1 (by norm_num)
  have hvpos : (0 : ℝ) < v := Real.rpow_pos_of_pos hLpos _
  -- the normaliser: `nrm = 0.0005·log y ≥ 0.0005·L > 0`
  set nrm := (alpha - 1) / 2 * Real.log y with hnrmdef
  have hnrmpos : (0 : ℝ) < nrm :=
    mul_pos (by norm_num [alpha]) (lt_of_lt_of_le hLpos hly_ge)
  have hnrm_lb : (alpha - 1) / 2 * L ≤ nrm :=
    mul_le_mul_of_nonneg_left hly_ge (by norm_num [alpha])
  -- exact ratio identity: the window midpoint `W = (α−1)·log y/log(4/3)` has `W/nrm = 2/log(4/3)`
  have key : ((Iy x y).card : ℝ) / nrm - 2 / Real.log (4 / 3)
      = (((Iy x y).card : ℝ) - (alpha - 1) * Real.log y / Real.log (4 / 3)) / nrm := by
    have hlogy_ne : Real.log y ≠ 0 := (lt_of_lt_of_le hLpos hly_ge).ne'
    rw [hnrmdef]
    field_simp
  rw [key, abs_div, abs_of_pos hnrmpos]
  -- numerator bracket: `|card − W| ≤ 2u + 1` from `Iy_card_bracket`
  have hnum : |((Iy x y).card : ℝ) - (alpha - 1) * Real.log y / Real.log (4 / 3)|
      ≤ 2 * u + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hu1]
  calc |((Iy x y).card : ℝ) - (alpha - 1) * Real.log y / Real.log (4 / 3)| / nrm
      ≤ (2 * u + 1) / nrm := div_le_div_of_nonneg_right hnum hnrmpos.le
    _ ≤ (2 * u + 1) / ((alpha - 1) / 2 * L) :=
        div_le_div_of_nonneg_left (by nlinarith [hu1])
          (mul_pos (by norm_num [alpha]) hLpos) hnrm_lb
    _ ≤ 6000 * L ^ (-(0.2 : ℝ)) := by
        rw [← hvdef, div_le_iff₀ (mul_pos (by norm_num [alpha] : (0:ℝ) < (alpha - 1)/2) hLpos)]
        -- `6000·v·0.0005·L = 3·v·L = 3u ≥ 2u + 1` since `u ≥ 1`
        have halpha : alpha - 1 = 0.001 := by norm_num [alpha]
        rw [halpha]
        nlinarith [hvL, hu1, hvpos.le, hLpos.le]

noncomputable def c_approxToZ : ℝ := min c_IyRatio c_perNTermEval

theorem c_approxToZ_pos : 0 < c_approxToZ :=
  lt_min c_IyRatio_pos c_perNTermEval_pos

noncomputable def C_approxToZ : ℝ :=
  (2 / Real.log (4 / 3) + 6000) * C_perNTermEval + C_mainZ * 6000

theorem C_approxToZ_pos : 0 < C_approxToZ :=
  add_pos
    (mul_pos (add_pos (by positivity : (0 : ℝ) < 2 / Real.log (4 / 3)) (by norm_num))
      C_perNTermEval_pos)
    (mul_pos C_mainZ_pos (by norm_num))

/-- The `approxMainTerm_to_Z` cutoff (X-chase): the witness max-tree copied verbatim from
the `_atC` proof, with `x1 := X_IyRatio`, `xz := X_mainZ`, `x2 := X_perNTermEval`. -/
noncomputable def X_approxToZ : ℝ :=
  max (max (max X_IyRatio X_mainZ) X_perNTermEval) (Real.exp 1)

theorem approxMainTerm_to_Z_atCX :
    ∀ x : ℝ, X_approxToZ ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        ∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
          |approxMainTerm x E y - 2 / Real.log (4 / 3) * mainZ x E|
            ≤ C_approxToZ * (Real.log x) ^ (-c_approxToZ) := by
  have h9 := Iy_count_ratio_atCX
  have hZb := mainZ_bound_atCX
  have hp := perNTerm_eval_atCX
  set x1 : ℝ := X_IyRatio with hx1def
  set xz : ℝ := X_mainZ with hxzdef
  set x2 : ℝ := X_perNTermEval with hx2def
  set C1 : ℝ := (6000 : ℝ) with hC1def
  set Cz : ℝ := C_mainZ with hCzdef
  set C2 : ℝ := C_perNTermEval with hC2def
  have hC1 : (0 : ℝ) < C1 := by rw [hC1def]; norm_num
  have hCz : 0 < Cz := C_mainZ_pos
  have hC2 : 0 < C2 := C_perNTermEval_pos
  set c1 : ℝ := c_IyRatio with hc1def
  set c2 : ℝ := c_perNTermEval with hc2def
  have hc1 : 0 < c1 := c_IyRatio_pos
  have hc2 : 0 < c2 := c_perNTermEval_pos
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have halpha0 : 0 < alpha := by norm_num [alpha]
  have halpha1 : 0 < alpha - 1 := by norm_num [alpha]
  have hb2 : (0 : ℝ) < 2 / Real.log (4 / 3) := by positivity
  rw [show c_approxToZ = min c1 c2 from rfl,
    show C_approxToZ = (2 / Real.log (4 / 3) + C1) * C2 + Cz * C1 from rfl]
  rw [show X_approxToZ = max (max (max x1 xz) x2) (Real.exp 1) from rfl]
  intro x hx E hE y hy
  -- thresholds
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : x1 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxz : xz ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  have hLy : 0 < Real.log y := by
    rcases hy with rfl | rfl
    · rw [Real.log_rpow hxpos]; exact mul_pos halpha0 hL0
    · rw [Real.log_rpow hxpos]; exact mul_pos (pow_pos halpha0 2) hL0
  set c := min c1 c2 with hc
  have hcc1 : c ≤ c1 := min_le_left _ _
  have hcc2 : c ≤ c2 := min_le_right _ _
  set L := Real.log x with hLdef
  have hLc1 : L ^ (-c1) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hcc1)
  have hLc2 : L ^ (-c2) ≤ L ^ (-c) := Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg hcc2)
  have hLc1le1 : L ^ (-c1) ≤ 1 := by
    rw [show (1 : ℝ) = L ^ (0 : ℝ) from (Real.rpow_zero L).symm]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hc1.le])
  have hLcpos : 0 < L ^ (-c) := Real.rpow_pos_of_pos hL0 _
  set norm := (alpha - 1) / 2 * Real.log y with hnorm
  have hnormpos : 0 < norm := mul_pos (by linarith) hLy
  -- (5.9) ratio bound, and nonnegativity of the ratio
  have h9' := h9 x hx1 y hy
  set ratio := ((Iy x y).card : ℝ) / norm with hratio
  have hratio_nn : 0 ≤ ratio := by rw [hratio]; positivity
  have hratio_le : ratio ≤ 2 / Real.log (4 / 3) + C1 * L ^ (-c1) := by
    have := (abs_le.mp h9').2; linarith
  -- Structural split of the target through the shared `mainZ`.
  rw [approxMainTerm_eq_sum_perNTerm]
  have hsplit : (∑ n ∈ Iy x y, perNTerm x E y n) - 2 / Real.log (4 / 3) * mainZ x E
      = (∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm))
        + mainZ x E * (ratio - 2 / Real.log (4 / 3)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hratio]; ring
  rw [hsplit]
  -- Part A: ∑|δ_n| ≤ ratio · C2 L^{-c2}
  have hPartA : (∑ n ∈ Iy x y, |perNTerm x E y n - mainZ x E / norm|)
      ≤ ratio * (C2 * L ^ (-c2)) := by
    calc (∑ n ∈ Iy x y, |perNTerm x E y n - mainZ x E / norm|)
        ≤ ∑ _n ∈ Iy x y, C2 * L ^ (-c2) / norm := by
          refine Finset.sum_le_sum fun n hn => ?_
          have := hp x hx2 E hE y hy n hn
          rw [hnorm, hLdef]; exact this
      _ = ((Iy x y).card : ℝ) * (C2 * L ^ (-c2) / norm) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ratio * (C2 * L ^ (-c2)) := by rw [hratio]; ring
  -- Two component bounds, then a numeric collapse.
  have ha1nn : 0 ≤ L ^ (-c1) := (Real.rpow_pos_of_pos hL0 _).le
  have ha2nn : 0 ≤ L ^ (-c2) := (Real.rpow_pos_of_pos hL0 _).le
  have hAbs : |∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm)| ≤ ratio * (C2 * L ^ (-c2)) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) hPartA
  have hMZ : |mainZ x E * (ratio - 2 / Real.log (4 / 3))| ≤ Cz * (C1 * L ^ (-c1)) := by
    rw [abs_mul]
    exact mul_le_mul (hZb x hxz E hE) h9' (abs_nonneg _) hCz.le
  -- ratio·(C2 a2) ≤ (2/log43 + C1)·C2·a  and  Cz·(C1 a1) ≤ Cz·C1·a
  have hStepA : ratio * (C2 * L ^ (-c2)) ≤ (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) := by
    have h1 : ratio * (C2 * L ^ (-c2))
        ≤ (2 / Real.log (4 / 3) + C1 * L ^ (-c1)) * (C2 * L ^ (-c2)) :=
      mul_le_mul_of_nonneg_right hratio_le (mul_nonneg hC2.le ha2nn)
    have h2 : (2 / Real.log (4 / 3) + C1 * L ^ (-c1)) * (C2 * L ^ (-c2))
        ≤ (2 / Real.log (4 / 3) + C1) * (C2 * L ^ (-c)) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hLc2 hC2.le) (mul_nonneg hC2.le ha2nn)
        (by positivity)
      nlinarith [hLc1le1, hC1.le]
    calc ratio * (C2 * L ^ (-c2)) ≤ (2 / Real.log (4 / 3) + C1) * (C2 * L ^ (-c)) := le_trans h1 h2
      _ = (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) := by ring
  have hStepB : Cz * (C1 * L ^ (-c1)) ≤ Cz * C1 * L ^ (-c) := by
    have : C1 * L ^ (-c1) ≤ C1 * L ^ (-c) := mul_le_mul_of_nonneg_left hLc1 hC1.le
    calc Cz * (C1 * L ^ (-c1)) ≤ Cz * (C1 * L ^ (-c)) := mul_le_mul_of_nonneg_left this hCz.le
      _ = Cz * C1 * L ^ (-c) := by ring
  calc |(∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm))
          + mainZ x E * (ratio - 2 / Real.log (4 / 3))|
      ≤ |∑ n ∈ Iy x y, (perNTerm x E y n - mainZ x E / norm)|
        + |mainZ x E * (ratio - 2 / Real.log (4 / 3))| := abs_add_le _ _
    _ ≤ ratio * (C2 * L ^ (-c2)) + Cz * (C1 * L ^ (-c1)) := add_le_add hAbs hMZ
    _ ≤ (2 / Real.log (4 / 3) + C1) * C2 * L ^ (-c) + Cz * C1 * L ^ (-c) :=
        add_le_add hStepA hStepB
    _ = ((2 / Real.log (4 / 3) + C1) * C2 + Cz * C1) * L ^ (-c) := by ring

noncomputable def C_windowStable : ℝ := 2 * C_approxToZ

theorem C_windowStable_pos : 0 < C_windowStable :=
  mul_pos (by norm_num) C_approxToZ_pos

noncomputable def X_windowStable : ℝ := X_approxToZ

theorem approxMainTerm_window_stable_atCX :
    ∀ x : ℝ, X_windowStable ≤ x →
      ∀ E : Set ℕ, (∀ M ∈ E, M % 2 = 1 ∧ 1 ≤ M ∧ (M : ℝ) ≤ x) →
        |approxMainTerm x E (x ^ alpha) - approxMainTerm x E (x ^ alpha ^ 2)|
          ≤ C_windowStable * (Real.log x) ^ (-c_approxToZ) := by
  have hZ := approxMainTerm_to_Z_atCX
  set x₀ : ℝ := X_approxToZ with hx₀def
  set C : ℝ := C_approxToZ with hCdef
  have hC : 0 < C := C_approxToZ_pos
  set c : ℝ := c_approxToZ with hcdef
  have hc : 0 < c := c_approxToZ_pos
  rw [show C_windowStable = 2 * C from rfl]
  rw [show X_windowStable = x₀ from rfl]
  intro x hx E hE
  have hmem1 : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
  have hmem2 : (x ^ alpha ^ 2) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) :=
    Set.mem_insert_of_mem _ rfl
  have h1 := hZ x hx E hE (x ^ alpha) hmem1
  have h2 := hZ x hx E hE (x ^ alpha ^ 2) hmem2
  calc |approxMainTerm x E (x ^ alpha) - approxMainTerm x E (x ^ alpha ^ 2)|
      ≤ |approxMainTerm x E (x ^ alpha) - 2 / Real.log (4 / 3) * mainZ x E|
        + |2 / Real.log (4 / 3) * mainZ x E - approxMainTerm x E (x ^ alpha ^ 2)| :=
        abs_sub_le _ _ _
    _ ≤ C * (Real.log x) ^ (-c) + C * (Real.log x) ^ (-c) := by
        rw [abs_sub_comm (2 / Real.log (4 / 3) * mainZ x E)]; exact add_le_add h1 h2
    _ = 2 * C * (Real.log x) ^ (-c) := by ring

noncomputable def c_stab : ℝ := min (min c_valSumTail c_fpApprox) c_approxToZ

theorem c_stab_pos : 0 < c_stab :=
  lt_min (lt_min c_valSumTail_pos c_fpApprox_pos) c_approxToZ_pos

noncomputable def C_stab : ℝ := C_valSumGeom + 4 * C_fpApprox + 2 * C_windowStable

theorem C_stab_pos : 0 < C_stab :=
  add_pos (add_pos C_valSumGeom_pos (mul_pos (by norm_num) C_fpApprox_pos))
    (mul_pos (by norm_num) C_windowStable_pos)

/-- **The reified stabilization cutoff** (X-chase, phase-3 capstone): the witness max-tree
copied verbatim from the `_atC` proof, with `x7 := X_firstPassNonescape`,
`x8 := X_fpApprox`, `xs := X_windowStable`. -/
noncomputable def X_stab : ℝ :=
  max (max (max X_firstPassNonescape X_fpApprox) X_windowStable) (Real.exp 1)

theorem stabilization_atCX :
    ∀ x : ℝ, X_stab ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_stab * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C_stab * (Real.log x) ^ (-c_stab) := by
  have h7 := first_passage_nonescape_atCX
  have h8 := first_passage_approx_atCX
  have hstab := approxMainTerm_window_stable_atCX
  set x7 : ℝ := X_firstPassNonescape with hx7def
  set x8 : ℝ := X_fpApprox with hx8def
  set xs : ℝ := X_windowStable with hxsdef
  set C7 : ℝ := C_valSumGeom with hC7def
  set C8 : ℝ := C_fpApprox with hC8def
  set Cs : ℝ := C_windowStable with hCsdef
  have hC7 : 0 < C7 := C_valSumGeom_pos
  have hC8 : 0 < C8 := C_fpApprox_pos
  have hCs : 0 < Cs := C_windowStable_pos
  set c7 : ℝ := c_valSumTail with hc7def
  set c8 : ℝ := c_fpApprox with hc8def
  set cs : ℝ := c_approxToZ with hcsdef
  have hc7 : 0 < c7 := c_valSumTail_pos
  have hc8 : 0 < c8 := c_fpApprox_pos
  have hcs : 0 < cs := c_approxToZ_pos
  rw [show c_stab = min (min c7 c8) cs from rfl,
    show C_stab = C7 + 4 * C8 + 2 * Cs from rfl]
  rw [show X_stab = max (max (max x7 x8) xs) (Real.exp 1) from rfl]
  intro x hx
  -- thresholds
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx7 : x7 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hx8 : x8 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxs : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by
    calc (1 : ℝ) ≤ Real.exp 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
      _ ≤ x := hxe) le_rfl
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num) hx1
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  set c := min (min c7 c8) cs with hc
  have hcc7 : c ≤ c7 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcc8 : c ≤ c8 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hccs : c ≤ cs := min_le_right _ _
  -- rpow window bridges: `(x^α)^α = x^{α²}` and `(x^{α²})^α = x^{α³}`
  have hpow2 : (x ^ alpha) ^ alpha = x ^ alpha ^ 2 := by
    rw [← Real.rpow_mul hx0, pow_two]
  have hpow3 : (x ^ alpha ^ 2) ^ alpha = x ^ alpha ^ 3 := by
    have he : alpha ^ 2 * alpha = alpha ^ 3 := by ring
    rw [← Real.rpow_mul hx0, he]
  have hμ1 : logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)
      = logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha) := by rw [hpow2]
  have hμ2 : logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)
      = logUnifOdd (x ^ alpha ^ 2) ((x ^ alpha ^ 2) ^ alpha) := by rw [hpow3]
  refine ⟨?_, ?_⟩
  · -- Conjunct 1 = first_passage_nonescape (C7)
    intro y hy
    refine le_trans (h7 x hx7 y hy) ?_
    have hmono : x ^ (-c7) ≤ x ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hcc7)
    calc C7 * x ^ (-c7) ≤ C7 * x ^ (-c) := mul_le_mul_of_nonneg_left hmono hC7.le
      _ ≤ (C7 + 4 * C8 + 2 * Cs) * x ^ (-c) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0 _); nlinarith [hC8, hCs]
  · -- Conjunct 2 = dTV stability, via C8 + the two ribs
    obtain ⟨E, hEodd, hwit⟩ := dTV_passLoc_event_witness x hx1
    -- abbreviations
    set D₁ := (logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).expect
                (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) with hD1
    set D₂ := (logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).expect
                (Set.indicator {N | passLoc ⌊x⌋₊ N ∈ E} 1) with hD2
    set m₁ := approxMainTerm x E (x ^ alpha) with hm1
    set m₂ := approxMainTerm x E (x ^ alpha ^ 2) with hm2
    -- C8 at y = x^α : |D₁ − m₁| ≤ C8 log^{-c8}
    have hmem1 : (x ^ alpha) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) := Set.mem_insert _ _
    have hmem2 : (x ^ alpha ^ 2) ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ) :=
      Set.mem_insert_of_mem _ rfl
    have h8a := h8 x hx8 E hEodd (x ^ alpha) hmem1
    have h8b := h8 x hx8 E hEodd (x ^ alpha ^ 2) hmem2
    rw [← hμ1] at h8a
    rw [← hμ2] at h8b
    -- now h8a : |D₁ − m₁| ≤ C8 log^{-c8}, h8b : |D₂ − m₂| ≤ C8 log^{-c8}
    have hD1m : |D₁ - m₁| ≤ C8 * (Real.log x) ^ (-c8) := h8a
    have hD2m : |D₂ - m₂| ≤ C8 * (Real.log x) ^ (-c8) := h8b
    -- rib B : |m₁ − m₂| ≤ Cs log^{-cs}
    have hmm : |m₁ - m₂| ≤ Cs * (Real.log x) ^ (-cs) := hstab x hxs E hEodd
    -- triangle : |D₁ − D₂| ≤ 2 C8 log^{-c8} + Cs log^{-cs}
    have htri : |D₁ - D₂| ≤ 2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs) := by
      calc |D₁ - D₂| ≤ |D₁ - m₁| + |m₁ - m₂| + |m₂ - D₂| := by
            calc |D₁ - D₂| ≤ |D₁ - m₁| + |m₁ - D₂| := abs_sub_le _ _ _
              _ ≤ |D₁ - m₁| + (|m₁ - m₂| + |m₂ - D₂|) := by gcongr; exact abs_sub_le _ _ _
              _ = |D₁ - m₁| + |m₁ - m₂| + |m₂ - D₂| := by ring
        _ ≤ C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs)
              + C8 * (Real.log x) ^ (-c8) := by
            gcongr
            rw [abs_sub_comm]; exact hD2m
        _ = 2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs) := by ring
    -- log-exponent monotonicity to the shared exponent −c
    have hmono8 : (Real.log x) ^ (-c8) ≤ (Real.log x) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg hcc8)
    have hmonos : (Real.log x) ^ (-cs) ≤ (Real.log x) ^ (-c) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (neg_le_neg hccs)
    have hLnn : (0 : ℝ) ≤ (Real.log x) ^ (-c) := Real.rpow_nonneg (by linarith) _
    calc PMF.dTV _ _ ≤ 2 * |D₁ - D₂| := hwit
      _ ≤ 2 * (2 * C8 * (Real.log x) ^ (-c8) + Cs * (Real.log x) ^ (-cs)) := by
          gcongr
      _ ≤ 2 * (2 * C8 * (Real.log x) ^ (-c) + Cs * (Real.log x) ^ (-c)) := by
          have e1 : (2 : ℝ) * C8 * (Real.log x) ^ (-c8) ≤ 2 * C8 * (Real.log x) ^ (-c) :=
            mul_le_mul_of_nonneg_left hmono8 (by linarith)
          have e2 : Cs * (Real.log x) ^ (-cs) ≤ Cs * (Real.log x) ^ (-c) :=
            mul_le_mul_of_nonneg_left hmonos hCs.le
          linarith [e1, e2]
      _ = (4 * C8 + 2 * Cs) * (Real.log x) ^ (-c) := by ring
      _ ≤ (C7 + 4 * C8 + 2 * Cs) * (Real.log x) ^ (-c) := by
          apply mul_le_mul_of_nonneg_right _ hLnn; linarith

theorem stabilization_atC :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C_stab * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C_stab * (Real.log x) ^ (-c_stab) :=
  ⟨X_stab, stabilization_atCX⟩


theorem stabilization_explicit :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c_stab)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C * (Real.log x) ^ (-c_stab) := by
  obtain ⟨x₀, h⟩ := stabilization_atC
  exact ⟨C_stab, x₀, C_stab_pos, h⟩

/-- **Proposition 1.11** (stabilization): the passage-location law is stable across the
two nearby log-windows, and non-passage is rare. The spine's key input. -/
theorem stabilization :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
      (∀ y ∈ ({x ^ alpha, x ^ alpha ^ 2} : Set ℝ),
        (logUnifOdd y (y ^ alpha)).expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1)
          ≤ C * x ^ (-c)) ∧
      PMF.dTV ((logUnifOdd (x ^ alpha) (x ^ alpha ^ 2)).map (passLoc ⌊x⌋₊))
              ((logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3)).map (passLoc ⌊x⌋₊))
        ≤ C * (Real.log x) ^ (-c) := by
  obtain ⟨C, x₀, hC, h⟩ := stabilization_explicit
  exact ⟨c_stab, C, x₀, c_stab_pos, hC, h⟩

end TaoCollatz

end


/-! ## Replay of TaoCollatz.Sec3.Reduction -/
section
set_option autoImplicit false

namespace TaoCollatz

open Filter

/-- `Syrmin` can only rise along the orbit: the orbit of `syr^[k] N` is a tail of `N`'s. -/
theorem syrMin_le_syrMin_iterate (N k : ℕ) : syrMin N ≤ syrMin (syr^[k] N) := by
  apply le_csInf (Set.range_nonempty _)
  rintro b ⟨j, rfl⟩
  show syrMin N ≤ syr^[j] (syr^[k] N)
  rw [← Function.iterate_add_apply]
  exact Nat.sInf_le ⟨j + k, rfl⟩

/-- `Syrmin M ≤ M` (the orbit starts at `M`). -/
theorem syrMin_le_self (M : ℕ) : syrMin M ≤ M := Nat.sInf_le ⟨0, rfl⟩

/-- Passing a lower threshold implies passing a higher one. -/
theorem passes_mono {x x' N : ℕ} (h : x ≤ x') : passes x N → passes x' N :=
  fun ⟨n, hn⟩ => ⟨n, le_trans hn h⟩

/-- The passage location is at most the threshold (on passage). -/
theorem passLoc_le_of_passes {x N : ℕ} (h : passes x N) : passLoc x N ≤ x := by
  have hne : {n | syr^[n] N ≤ x}.Nonempty := h
  have hmem : syr^[passTime x N] N ≤ x := Nat.sInf_mem hne
  rw [passLoc, ite_eq_left h]
  exact hmem

/-- A higher threshold is passed no later. -/
theorem passTime_anti {x x' N : ℕ} (hxx' : x ≤ x') (h : passes x N) :
    passTime x' N ≤ passTime x N := by
  have hne : {n | syr^[n] N ≤ x}.Nonempty := h
  have hmem : syr^[passTime x N] N ≤ x := Nat.sInf_mem hne
  exact Nat.sInf_le (le_trans hmem hxx')

/-- For `x ≤ x'` the `x`-passage location sits on the orbit of the `x'`-passage location,
so its `Syrmin` is at least as small (paper p.17: `SyrN(Pass_x) ⊆ SyrN(Pass_{x^α})`). -/
theorem syrMin_passLoc_anti {x x' N : ℕ} (hxx' : x ≤ x') (h : passes x N) :
    syrMin (passLoc x' N) ≤ syrMin (passLoc x N) := by
  have h' : passes x' N := passes_mono hxx' h
  have hloc' : passLoc x' N = syr^[passTime x' N] N := by rw [passLoc, ite_eq_left h']
  have hloc : passLoc x N = syr^[passTime x N] N := by rw [passLoc, ite_eq_left h]
  have hshift : passLoc x N = syr^[passTime x N - passTime x' N] (passLoc x' N) := by
    rw [hloc', ← Function.iterate_add_apply, hloc]
    congr 1
    have := passTime_anti hxx' h
    omega
  rw [hshift]
  exact syrMin_le_syrMin_iterate _ _

/-- The §3 descent event `B_x` (p.17): the orbit passes `≤ x`, and from the passage
location it eventually reaches `≤ N₀`. -/
def descentEvent (x N₀ : ℕ) : Set ℕ := {N | passes x N ∧ syrMin (passLoc x N) ≤ N₀}

/-- `B` is monotone in the threshold (the deterministic inclusion driving the recursion,
p.17: `T_x < ∞ ∧ Pass_x ∈ E_{N₀}` implies `B_{x^α}`). -/
theorem descentEvent_mono {x x' N₀ : ℕ} (hxx' : x ≤ x') :
    descentEvent x N₀ ⊆ descentEvent x' N₀ := by
  rintro N ⟨hp, hs⟩
  exact ⟨passes_mono hxx' hp, le_trans (syrMin_passLoc_anti hxx' hp) hs⟩

/-- On the descent event, `Syrmin(N) ≤ N₀` (p.18: `Syrmin(N_x) ≤ Syrmin(Pass) ≤ N₀`). -/
theorem syrMin_le_of_descentEvent {x N₀ N : ℕ} (h : N ∈ descentEvent x N₀) :
    syrMin N ≤ N₀ := by
  obtain ⟨hp, hs⟩ := h
  have hloc : passLoc x N = syr^[passTime x N] N := by rw [passLoc, ite_eq_left hp]
  rw [hloc] at hs
  exact le_trans (syrMin_le_syrMin_iterate _ _) hs

/-- `ℙ(B_x)` over the log-uniform window `[y, y^α]`. -/
noncomputable def descentProb (x : ℕ) (y : ℝ) (N₀ : ℕ) : ℝ :=
  (logUnifOdd y (y ^ alpha)).expect (Set.indicator (descentEvent x N₀) 1)

/-- Complement identity for indicator expectations: `𝔼[1_S] = 1 − 𝔼[1_{Sᶜ}]`. -/
theorem expect_indicator_compl (P : PMF ℕ) (S : Set ℕ) :
    P.expect (Set.indicator S 1) = 1 - P.expect (Set.indicator Sᶜ 1) := by
  have hsumP : Summable fun N => (P N).toReal := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hsum : ∀ V : Set ℕ, Summable fun N => (P N).toReal * Set.indicator V 1 N := by
    intro V
    refine Summable.of_nonneg_of_le (fun N => mul_nonneg ENNReal.toReal_nonneg
      (Set.indicator_nonneg (fun _ _ => zero_le_one) N)) (fun N => ?_) hsumP
    by_cases h : N ∈ V <;> simp [h]
  have hadd : P.expect (Set.indicator S 1) + P.expect (Set.indicator Sᶜ 1)
      = ∑' N, (P N).toReal := by
    unfold PMF.expect
    rw [← Summable.tsum_add (hsum S) (hsum Sᶜ)]
    refine tsum_congr fun N => ?_
    by_cases h : N ∈ S <;>
      simp [h]
  have htot : ∑' N, (P N).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun N => PMF.apply_ne_top _ _), P.tsum_coe,
      ENNReal.toReal_one]
  linarith [hadd, htot]

/-- Terms `(p N)·1_V(N)` are summable (dominated by the PMF mass). -/
theorem summable_indicator_term (p : PMF ℕ) (V : Set ℕ) :
    Summable fun N => (p N).toReal * Set.indicator V 1 N := by
  refine Summable.of_nonneg_of_le (fun N => mul_nonneg ENNReal.toReal_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) N)) (fun N => ?_)
    (ENNReal.summable_toReal p.tsum_coe_ne_top)
  by_cases h : N ∈ V <;> simp [h]

/-- Indicator expectation of a pushforward is the expectation of the preimage indicator. -/
theorem expect_indicator_map (p : PMF ℕ) (f : ℕ → ℕ) (E : Set ℕ) :
    (p.map f).expect (Set.indicator E 1) = p.expect (Set.indicator (f ⁻¹' E) 1) := by
  classical
  rw [expect_indicator_toReal, expect_indicator_toReal]
  congr 1
  calc ∑' b, (if b ∈ E then (p.map f) b else 0)
      = ∑' b, ∑' a, (if b ∈ E then (if b = f a then p a else 0) else 0) := by
        refine tsum_congr fun b => ?_
        by_cases hbE : b ∈ E
        · simp only [ite_eq_left hbE, PMF.map_apply]
          exact tsum_congr fun a => by congr
        · simp only [ite_eq_right hbE, tsum_zero]
    _ = ∑' a, ∑' b, (if b ∈ E then (if b = f a then p a else 0) else 0) :=
        tsum_comm
    _ = ∑' a, (if a ∈ f ⁻¹' E then p a else 0) := by
        refine tsum_congr fun a => ?_
        rw [tsum_eq_single (f a) (fun b hb => by
          by_cases hbE : b ∈ E
          · rw [ite_eq_left hbE, ite_eq_right hb]
          · rw [ite_eq_right hbE])]
        by_cases hE : f a ∈ E
        · rw [ite_eq_left hE, ite_eq_left rfl, ite_eq_left (Set.mem_preimage.mpr hE)]
        · rw [ite_eq_right hE, ite_eq_right (fun h => hE (Set.mem_preimage.mp h))]

/-- Union subadditivity for indicator expectations. -/
theorem expect_indicator_union_le (p : PMF ℕ) (S T : Set ℕ) :
    p.expect (Set.indicator (S ∪ T) 1)
      ≤ p.expect (Set.indicator S 1) + p.expect (Set.indicator T 1) := by
  unfold PMF.expect
  rw [← Summable.tsum_add (summable_indicator_term p S) (summable_indicator_term p T)]
  refine Summable.tsum_le_tsum (fun N => ?_) (summable_indicator_term p (S ∪ T))
    ((summable_indicator_term p S).add (summable_indicator_term p T))
  have hnn : (0 : ℝ) ≤ (p N).toReal := ENNReal.toReal_nonneg
  by_cases hS : N ∈ S <;> by_cases hT : N ∈ T <;>
    simp [hS, hT]

noncomputable def C_descStep : ℝ := 2 * C_stab

theorem C_descStep_pos : 0 < C_descStep := mul_pos (by norm_num) C_stab_pos

noncomputable def X_descStep : ℝ := max X_stab (Real.exp 1)

/-- One-scale recursion at the explicit cutoff `X_descStep` (X-chase). -/
theorem descentProb_step_atCX :
    ∀ x : ℝ, X_descStep ≤ x → ∀ N₀ : ℕ, 1 ≤ N₀ →
      descentProb ⌊x⌋₊ (x ^ alpha) N₀
        ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀
          + C_descStep * (Real.log x) ^ (-c_stab) := by
  have hstab := stabilization_atCX
  set x₀ : ℝ := X_stab with hx₀def
  set C : ℝ := C_stab with hCdef
  have hC : 0 < C := C_stab_pos
  set c : ℝ := c_stab with hcdef
  have hc : 0 < c := c_stab_pos
  rw [show C_descStep = 2 * C from rfl]
  rw [show X_descStep = max x₀ (Real.exp 1) from rfl]
  intro x hx N₀ hN₀
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ x := hxe
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx1
  obtain ⟨hesc, hdTV⟩ := hstab x hx₀
  -- rpow window identifications
  have hw1 : (x ^ alpha) ^ alpha = x ^ alpha ^ 2 := by rw [pow_two, Real.rpow_mul hx0]
  have hw2 : (x ^ alpha ^ 2) ^ alpha = x ^ alpha ^ 3 := by
    conv_rhs => rw [pow_succ, Real.rpow_mul hx0]
  set W₁ := logUnifOdd (x ^ alpha) (x ^ alpha ^ 2) with hW₁
  set W₂ := logUnifOdd (x ^ alpha ^ 2) (x ^ alpha ^ 3) with hW₂
  set E : Set ℕ := {M | syrMin M ≤ N₀} with hE
  set B₁ := descentEvent ⌊x⌋₊ N₀ with hB₁
  set B₂ := descentEvent ⌊x ^ alpha⌋₊ N₀ with hB₂
  -- error pieces from `stabilization`
  have hesc₂ : W₂.expect (Set.indicator {N | ¬ passes ⌊x⌋₊ N} 1) ≤ C * x ^ (-c) := by
    have := hesc (x ^ alpha ^ 2) (Set.mem_insert_of_mem _ rfl)
    rwa [hw2] at this
  have hdTV' := PMF.abs_expect_indicator_sub_le_dTV
    (W₁.map (passLoc ⌊x⌋₊)) (W₂.map (passLoc ⌊x⌋₊)) E
  -- the two probability chains
  have hchain1 : descentProb ⌊x⌋₊ (x ^ alpha) N₀
      ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1) + C * (Real.log x) ^ (-c) := by
    have hsub : ∀ N ∈ W₁.support, N ∈ B₁ → N ∈ passLoc ⌊x⌋₊ ⁻¹' E := by
      rintro N _ ⟨_, hs⟩
      exact Set.mem_preimage.mpr hs
    have h1 : descentProb ⌊x⌋₊ (x ^ alpha) N₀
        ≤ W₁.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1) := by
      unfold descentProb
      rw [hw1]
      exact expect_mono_on_support W₁ B₁ _ hsub
    have h2 : W₁.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1)
        = (W₁.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1) :=
      (expect_indicator_map W₁ _ E).symm
    have h3 : (W₁.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
          + C * (Real.log x) ^ (-c) := by
      have := (abs_le.mp hdTV').2
      linarith [le_trans this hdTV]
    linarith
  have hchain2 : (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
      ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ + C * x ^ (-c) := by
    have h4 : (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        = W₂.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1) :=
      expect_indicator_map W₂ _ E
    have hsub2 : ∀ N ∈ W₂.support, N ∈ passLoc ⌊x⌋₊ ⁻¹' E
        → N ∈ B₁ ∪ {N | ¬ passes ⌊x⌋₊ N} := by
      intro N _ hN
      by_cases hp : passes ⌊x⌋₊ N
      · exact Or.inl ⟨hp, Set.mem_preimage.mp hN⟩
      · exact Or.inr hp
    have h5 : W₂.expect (Set.indicator (passLoc ⌊x⌋₊ ⁻¹' E) 1)
        ≤ W₂.expect (Set.indicator (B₁ ∪ {N | ¬ passes ⌊x⌋₊ N}) 1) :=
      expect_mono_on_support W₂ _ _ hsub2
    have h6 := expect_indicator_union_le W₂ B₁ {N | ¬ passes ⌊x⌋₊ N}
    -- threshold bump `⌊x⌋ ≤ ⌊x^α⌋`
    have hxxa : x ≤ x ^ alpha := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ alpha := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [alpha])
    have h7 : W₂.expect (Set.indicator B₁ 1) ≤ W₂.expect (Set.indicator B₂ 1) :=
      expect_mono_on_support W₂ B₁ B₂ fun N _ hN =>
        descentEvent_mono (Nat.floor_mono hxxa) hN
    have h8 : W₂.expect (Set.indicator B₂ 1)
        = descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ := by
      unfold descentProb
      rw [hw2]
    linarith [hesc₂]
  -- `x^{-c} ≤ (log x)^{-c}` for `x ≥ e`
  have hlog1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlogpos : (0 : ℝ) < Real.log x := lt_of_lt_of_le one_pos hlog1
  have herr : x ^ (-c) ≤ (Real.log x) ^ (-c) := by
    rw [Real.rpow_neg hx0, Real.rpow_neg hlogpos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hlogpos _) ?_
    exact Real.rpow_le_rpow hlogpos.le (Real.log_le_self hx0) hc.le
  calc descentProb ⌊x⌋₊ (x ^ alpha) N₀
      ≤ (W₂.map (passLoc ⌊x⌋₊)).expect (Set.indicator E 1)
        + C * (Real.log x) ^ (-c) := hchain1
    _ ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀ + C * x ^ (-c)
        + C * (Real.log x) ^ (-c) := by linarith [hchain2]
    _ ≤ descentProb ⌊x ^ alpha⌋₊ (x ^ alpha ^ 2) N₀
        + 2 * C * (Real.log x) ^ (-c) := by nlinarith [herr, hC]

noncomputable def X_descBase : ℝ := max X_firstPassNonescape 0

/-- Base case at the explicit cutoff `X_descBase` (X-chase). -/
theorem descentProb_base_atCX :
    ∀ x : ℝ, X_descBase ≤ x → ∀ N₀ : ℕ, x ≤ (N₀ : ℝ) →
      1 - C_valSumGeom * x ^ (-c_valSumTail) ≤ descentProb ⌊x⌋₊ (x ^ alpha) N₀ := by
  have hne := first_passage_nonescape_atCX
  set x₀ : ℝ := X_firstPassNonescape with hx₀def
  set C : ℝ := C_valSumGeom with hCdef
  have hC : 0 < C := C_valSumGeom_pos
  set c : ℝ := c_valSumTail with hcdef
  have hc : 0 < c := c_valSumTail_pos
  rw [show X_descBase = max x₀ 0 from rfl]
  intro x hx N₀ hxN₀
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : (0 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hkey := hne x hx₀ (x ^ alpha) (Set.mem_insert _ _)
  have hfloor : ⌊x⌋₊ ≤ N₀ := by
    calc ⌊x⌋₊ ≤ ⌊(N₀ : ℝ)⌋₊ := Nat.floor_mono hxN₀
      _ = N₀ := Nat.floor_natCast N₀
  unfold descentProb
  rw [expect_indicator_compl]
  have hsub : ∀ N ∈ (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha)).support,
      N ∈ (descentEvent ⌊x⌋₊ N₀)ᶜ → N ∈ {N | ¬ passes ⌊x⌋₊ N} := by
    intro N _ hN
    by_contra hpass
    rw [Set.mem_ofPred_eq, not_not] at hpass
    exact hN ⟨hpass, le_trans
      (le_trans (syrMin_le_self _) (passLoc_le_of_passes hpass)) hfloor⟩
  have hmono := expect_mono_on_support (logUnifOdd (x ^ alpha) ((x ^ alpha) ^ alpha))
    (descentEvent ⌊x⌋₊ N₀)ᶜ {N | ¬ passes ⌊x⌋₊ N} hsub
  linarith [le_trans hmono hkey]

noncomputable def c_ladder : ℝ := min c_valSumTail c_stab

theorem c_ladder_pos : 0 < c_ladder := lt_min c_valSumTail_pos c_stab_pos

noncomputable def C_descLadder : ℝ := max C_valSumGeom C_descStep

theorem C_descLadder_pos : 0 < C_descLadder :=
  lt_of_lt_of_le C_valSumGeom_pos (le_max_left _ _)

/-- The `descentProb_ladder` cutoff (X-chase): the witness max-tree copied verbatim from
the `_atC` proof, with `xb := X_descBase`, `xs := X_descStep`. -/
noncomputable def X_descLadder : ℝ := max (max X_descBase X_descStep) (Real.exp 1)

/-- Sibling of `descentProb_ladder` with the `c`/`C` slots pinned at
(`c_ladder`, `C_descLadder`) and the cutoff at `X_descLadder` (X-chase). -/
theorem descentProb_ladder_atCX :
    ∀ N₀ : ℕ, ∀ y : ℝ, X_descLadder ≤ y → y ≤ (N₀ : ℝ) → ∀ j : ℕ,
      1 - C_descLadder * y ^ (-c_ladder)
        - C_descLadder * (Real.log y) ^ (-c_ladder)
            * ∑ i ∈ Finset.range j, (alpha ^ (-c_ladder)) ^ i
        ≤ descentProb ⌊y ^ (alpha ^ j)⌋₊ ((y ^ (alpha ^ j)) ^ alpha) N₀ := by
  have hbase := descentProb_base_atCX
  have hstep := descentProb_step_atCX
  set xb : ℝ := X_descBase with hxbdef
  set xs : ℝ := X_descStep with hxsdef
  set Cb : ℝ := C_valSumGeom with hCbdef
  set Cs : ℝ := C_descStep with hCsdef
  have hCb : 0 < Cb := C_valSumGeom_pos
  have hCs : 0 < Cs := C_descStep_pos
  set cb : ℝ := c_valSumTail with hcbdef
  set cs : ℝ := c_stab with hcsdef
  have hcb : 0 < cb := c_valSumTail_pos
  have hcs : 0 < cs := c_stab_pos
  set c := min cb cs with hcdef
  have hc : 0 < c := lt_min hcb hcs
  set C := max Cb Cs with hCdef
  have hC : 0 < C := lt_of_lt_of_le hCb (le_max_left _ _)
  rw [show c_ladder = c from rfl, show C_descLadder = C from rfl]
  rw [show X_descLadder = max (max xb xs) (Real.exp 1) from rfl]
  intro N₀ y hy hyN j
  have hyb : xb ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hys : xs ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hye : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy1 : (1 : ℝ) ≤ y := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ y := hye
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy1
  have hL1 : (1 : ℝ) ≤ Real.log y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
  have hL0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le one_pos hL1
  have hN₀1 : 1 ≤ N₀ := by exact_mod_cast le_trans hy1 hyN
  have halpha1 : (1 : ℝ) ≤ alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  -- scale monotonicity: `y ≤ y^{α^j}`, and every ladder scale clears the thresholds
  have hpow1 : ∀ i : ℕ, (1 : ℝ) ≤ alpha ^ i := fun i => one_le_pow₀ halpha1
  have hscale : ∀ i : ℕ, y ≤ y ^ (alpha ^ i) := by
    intro i
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (alpha ^ i) := Real.rpow_le_rpow_of_exponent_le hy1 (hpow1 i)
  induction j with
  | zero =>
    have hb := hbase y hyb N₀ hyN
    have h0 : y ^ (alpha ^ (0 : ℕ)) = y := by rw [pow_zero, Real.rpow_one]
    rw [h0, Finset.sum_range_zero, mul_zero, sub_zero]
    have herr : Cb * y ^ (-cb) ≤ C * y ^ (-c) := by
      refine mul_le_mul (le_max_left _ _) ?_ (Real.rpow_nonneg hy0.le _) hC.le
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by simp [hcdef, neg_le_neg_iff])
    linarith
  | succ j ih =>
    -- one `descentProb_step` at scale `x = y^{α^j}`
    have hxstep : xs ≤ y ^ (alpha ^ j) := le_trans hys (hscale j)
    have hs := hstep (y ^ (alpha ^ j)) hxstep N₀ hN₀1
    -- scale identities
    have hup : (y ^ (alpha ^ j)) ^ alpha = y ^ (alpha ^ (j + 1)) := by
      rw [← Real.rpow_mul hy0.le]
      congr 1
    have hup2 : (y ^ (alpha ^ j)) ^ (alpha ^ 2) = (y ^ (alpha ^ (j + 1))) ^ alpha := by
      rw [← Real.rpow_mul hy0.le, ← Real.rpow_mul hy0.le]
      congr 1
      ring
    rw [hup, hup2] at hs
    rw [hup] at ih
    -- error conversion: `Cs·(log y^{α^j})^{-cs} ≤ C·(α^{-c})^j·(log y)^{-c}`
    have hlogx : Real.log (y ^ (alpha ^ j)) = alpha ^ j * Real.log y :=
      Real.log_rpow hy0 _
    have hbase1 : (1 : ℝ) ≤ alpha ^ j * Real.log y := by
      nlinarith [hpow1 j, hL1]
    have hgeom : ((alpha ^ j : ℝ)) ^ (-c) = (alpha ^ (-c)) ^ j := by
      rw [← Real.rpow_natCast alpha j, ← Real.rpow_natCast (alpha ^ (-c)) j,
        ← Real.rpow_mul halpha0.le, ← Real.rpow_mul halpha0.le]
      congr 1
      ring
    have herrstep : Cs * Real.log (y ^ (alpha ^ j)) ^ (-cs)
        ≤ C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by
      rw [hlogx]
      have h1 : (alpha ^ j * Real.log y) ^ (-cs) ≤ (alpha ^ j * Real.log y) ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 (neg_le_neg (min_le_right cb cs))
      have h2 : (alpha ^ j * Real.log y) ^ (-c)
          = (alpha ^ (-c)) ^ j * Real.log y ^ (-c) := by
        rw [Real.mul_rpow (pow_nonneg halpha0.le j) hL0.le, hgeom]
      have h3 : (0 : ℝ) ≤ (alpha ^ (-c)) ^ j * Real.log y ^ (-c) := by positivity
      calc Cs * (alpha ^ j * Real.log y) ^ (-cs)
          ≤ Cs * (alpha ^ j * Real.log y) ^ (-c) :=
            mul_le_mul_of_nonneg_left h1 hCs.le
        _ = Cs * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by rw [h2]
        _ ≤ C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) :=
            mul_le_mul_of_nonneg_right (le_max_right Cb Cs) h3
    rw [Finset.sum_range_succ, mul_add, mul_comm (C * Real.log y ^ (-c)) ((alpha ^ (-c)) ^ j)]
    have := herrstep
    have hCL : C * Real.log y ^ (-c) * (alpha ^ (-c)) ^ j
        = C * ((alpha ^ (-c)) ^ j * Real.log y ^ (-c)) := by ring
    linarith [hs, ih]

noncomputable def C_descWhp : ℝ :=
  C_descLadder * (1 + (1 - alpha ^ (-c_ladder))⁻¹) * alpha ^ c_ladder

theorem C_descWhp_pos : 0 < C_descWhp := by
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  have hr1 : alpha ^ (-c_ladder) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg halpha1 (neg_lt_zero.mpr c_ladder_pos)
  exact mul_pos
    (mul_pos C_descLadder_pos
      (add_pos one_pos (inv_pos.mpr (by linarith))))
    (Real.rpow_pos_of_pos halpha0 _)

/-- The `descent_whp` cutoff (X-chase): the witness copied verbatim from the `_atC` proof,
with `xl := X_descLadder` (so `A = max X_descLadder e`, cutoff `max (A^α) e`). -/
noncomputable def X_descWhp : ℝ :=
  max ((max X_descLadder (Real.exp 1)) ^ (alpha : ℝ)) (Real.exp 1)

/-- Sibling of `descent_whp` with the `c`/`C` slots pinned at (`c_ladder`, `C_descWhp`)
and the cutoff at `X_descWhp` (X-chase). -/
theorem descent_whp_atCX :
    ∀ N₀ : ℕ, ∀ x : ℝ, X_descWhp ≤ x → X_descWhp ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ x →
      1 - C_descWhp * (Real.log N₀) ^ (-c_ladder) ≤ descentProb ⌊x ^ (alpha⁻¹)⌋₊ x N₀ := by
  have hlad := descentProb_ladder_atCX
  set xl : ℝ := X_descLadder with hxldef
  set Cl : ℝ := C_descLadder with hCldef
  have hCl : 0 < Cl := C_descLadder_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  set r := alpha ^ (-c) with hrdef
  have hr0 : (0 : ℝ) < r := Real.rpow_pos_of_pos halpha0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg halpha1 (by linarith)
  have hr1' : (0 : ℝ) < 1 - r := by linarith
  set A := max xl (Real.exp 1) with hAdef
  have hAe : Real.exp 1 ≤ A := le_max_right _ _
  have hA1 : (1 : ℝ) ≤ A := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ A := hAe
  have hA0 : (0 : ℝ) < A := lt_of_lt_of_le one_pos hA1
  rw [show C_descWhp = Cl * (1 + (1 - r)⁻¹) * alpha ^ c from rfl]
  rw [show X_descWhp = max (A ^ alpha) (Real.exp 1) from rfl]
  intro N₀ x hx hN₀lb hN₀x
  -- basic sizes
  · have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx1 : (1 : ℝ) ≤ x := by
      calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
        _ ≤ x := hxe
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
    have hN₀e : Real.exp 1 ≤ (N₀ : ℝ) := le_trans (le_max_right _ _) hN₀lb
    have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN₀e
    have hLN1 : (1 : ℝ) ≤ Real.log N₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN₀e
    have hLN0 : (0 : ℝ) < Real.log N₀ := lt_of_lt_of_le one_pos hLN1
    have hAα : A ^ alpha ≤ (N₀ : ℝ) := le_trans (le_max_left _ _) hN₀lb
    -- the base-window scale `z = x^{1/α}` and its log
    set z := x ^ (alpha⁻¹) with hzdef
    have hz0 : (0 : ℝ) < z := Real.rpow_pos_of_pos hx0 _
    have hlogz : Real.log z = alpha⁻¹ * Real.log x := Real.log_rpow hx0 _
    have hlogx_ge : Real.log N₀ ≤ Real.log x := Real.log_le_log hN₀0 hN₀x
    have hlogz_lb : Real.log N₀ / alpha ≤ Real.log z := by
      rw [hlogz, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hlogx_ge (by positivity)
    have hlogz0 : (0 : ℝ) < Real.log z := lt_of_lt_of_le (by positivity) hlogz_lb
    -- pick the number of ladder steps
    set R := Real.log z / Real.log N₀ with hRdef
    have hR0 : (0 : ℝ) < R := by positivity
    set j := ⌈Real.logb alpha R⌉₊ with hjdef
    have hαt : alpha ^ Real.logb alpha R = R :=
      Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0
    have hαjR : R ≤ alpha ^ j := by
      calc R = alpha ^ Real.logb alpha R := hαt.symm
        _ ≤ alpha ^ ((j : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le halpha1.le (Nat.le_ceil _)
        _ = alpha ^ j := Real.rpow_natCast alpha j
    have hpj0 : (0 : ℝ) < alpha ^ j := pow_pos halpha0 j
    -- the base scale `y = z^{α^{-j}}`
    set y := z ^ ((alpha ^ j : ℝ)⁻¹) with hydef
    have hy0 : (0 : ℝ) < y := Real.rpow_pos_of_pos hz0 _
    have hyz : y ^ (alpha ^ j) = z := by
      rw [hydef, ← Real.rpow_mul hz0.le, inv_mul_cancel₀ hpj0.ne', Real.rpow_one]
    have hlogy : Real.log y = (alpha ^ j : ℝ)⁻¹ * Real.log z := Real.log_rpow hz0 _
    -- `y ≤ N₀`
    have hzR : Real.log z = R * Real.log N₀ := by rw [hRdef]; field_simp
    have hyN₀ : y ≤ (N₀ : ℝ) := by
      have hlog_le : Real.log y ≤ Real.log N₀ := by
        rw [hlogy, hzR, inv_mul_le_iff₀ hpj0]
        exact mul_le_mul_of_nonneg_right hαjR hLN0.le
      exact (Real.log_le_log_iff hy0 hN₀0).mp hlog_le
    -- `log y ≥ log N₀ / α` (scale lands in `[N₀^{1/α}, N₀]`)
    have hlogy_lb : Real.log N₀ / alpha ≤ Real.log y := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hlogy, hj0, pow_zero, inv_one, one_mul]; exact hlogz_lb
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjpos
        have hklt : (k : ℝ) < Real.logb alpha R := by
          have : k < j := by omega
          exact_mod_cast Nat.lt_ceil.mp (by rw [← hjdef]; exact this)
        have hαk : (alpha : ℝ) ^ k < R := by
          calc (alpha : ℝ) ^ k = alpha ^ ((k : ℕ) : ℝ) := (Real.rpow_natCast alpha k).symm
            _ < alpha ^ Real.logb alpha R := by
                exact Real.rpow_lt_rpow_of_exponent_lt halpha1 hklt
            _ = R := hαt
        have hjk : j = k + 1 := by omega
        rw [hlogy, hjk, pow_succ, hzR]
        have hαk' : (alpha : ℝ) ^ k ≤ R := hαk.le
        have hposk : (0 : ℝ) < alpha ^ k := pow_pos halpha0 k
        have key : Real.log N₀ / alpha
            = (alpha ^ k * alpha)⁻¹ * (alpha ^ k * Real.log N₀) := by
          field_simp
        refine le_trans (le_of_eq key) ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hαk' hLN0.le) (by positivity)
    -- `y ≥ A` (clears the ladder threshold and `e`)
    have hlogA : Real.log (A ^ alpha) = alpha * Real.log A := Real.log_rpow hA0 _
    have hlogN₀_A : alpha * Real.log A ≤ Real.log N₀ := by
      rw [← hlogA]; exact Real.log_le_log (by positivity) hAα
    have hyA : A ≤ y := by
      have : Real.log A ≤ Real.log y := by
        refine le_trans ?_ hlogy_lb
        rw [le_div_iff₀ halpha0]
        linarith
      exact (Real.log_le_log_iff hA0 hy0).mp this
    have hyxl : xl ≤ y := le_trans (le_max_left _ _) hyA
    have hye : Real.exp 1 ≤ y := le_trans hAe hyA
    have hLy1 : (1 : ℝ) ≤ Real.log y := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
    have hLy0 : (0 : ℝ) < Real.log y := lt_of_lt_of_le one_pos hLy1
    -- the ladder
    have hlad' := hlad N₀ y hyxl hyN₀ j
    have hz2 : z ^ alpha = x := by
      rw [hzdef, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ (ne_of_gt halpha0),
        Real.rpow_one]
    rw [hyz, hz2] at hlad'
    -- error algebra: geometric sum + scale conversion to `log N₀`
    have hgeom : ∑ i ∈ Finset.range j, r ^ i ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr1.ne j]
      rw [div_le_iff_of_neg (by linarith : r - 1 < 0)]
      have : (0 : ℝ) ≤ r ^ j := pow_nonneg hr0.le j
      have hexp : (1 - r)⁻¹ * (r - 1) = -1 := by
        field_simp
        ring
      rw [hexp]; linarith
    have hyc : y ^ (-c) ≤ Real.log y ^ (-c) := by
      rw [Real.rpow_neg hy0.le, Real.rpow_neg hLy0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hLy0 _) ?_
      exact Real.rpow_le_rpow hLy0.le (Real.log_le_self hy0.le) hc.le
    have hLyN : Real.log y ^ (-c) ≤ alpha ^ c * Real.log N₀ ^ (-c) := by
      have h1 : Real.log N₀ / alpha ≤ Real.log y := hlogy_lb
      have h2 : (0 : ℝ) < Real.log N₀ / alpha := by positivity
      have h3 : Real.log y ^ (-c) ≤ (Real.log N₀ / alpha) ^ (-c) := by
        rw [Real.rpow_neg hLy0.le, Real.rpow_neg h2.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2 _)
          (Real.rpow_le_rpow h2.le h1 hc.le)
      refine le_trans h3 (le_of_eq ?_)
      rw [Real.div_rpow hLN0.le halpha0.le, div_eq_mul_inv, ← Real.rpow_neg halpha0.le,
        neg_neg, mul_comm]
    -- assemble
    have hLyc0 : (0 : ℝ) ≤ Real.log y ^ (-c) := Real.rpow_nonneg hLy0.le _
    have hsum0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range j, r ^ i :=
      Finset.sum_nonneg fun i _ => pow_nonneg hr0.le i
    have herr : Cl * y ^ (-c) + Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
        ≤ Cl * (1 + (1 - r)⁻¹) * alpha ^ c * Real.log N₀ ^ (-c) := by
      have e1 : Cl * y ^ (-c) ≤ Cl * Real.log y ^ (-c) :=
        mul_le_mul_of_nonneg_left hyc hCl.le
      have e2 : Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
          ≤ Cl * Real.log y ^ (-c) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      have e3 : Cl * Real.log y ^ (-c) + Cl * Real.log y ^ (-c) * (1 - r)⁻¹
          = Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c) := by ring
      have e4 : Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c)
          ≤ Cl * (1 + (1 - r)⁻¹) * (alpha ^ c * Real.log N₀ ^ (-c)) := by
        refine mul_le_mul_of_nonneg_left hLyN ?_
        have : (0 : ℝ) < (1 - r)⁻¹ := by positivity
        positivity
      calc Cl * y ^ (-c) + Cl * Real.log y ^ (-c) * ∑ i ∈ Finset.range j, r ^ i
          ≤ Cl * Real.log y ^ (-c) + Cl * Real.log y ^ (-c) * (1 - r)⁻¹ := by
            linarith
        _ = Cl * (1 + (1 - r)⁻¹) * Real.log y ^ (-c) := e3
        _ ≤ Cl * (1 + (1 - r)⁻¹) * (alpha ^ c * Real.log N₀ ^ (-c)) := e4
        _ = Cl * (1 + (1 - r)⁻¹) * alpha ^ c * Real.log N₀ ^ (-c) := by ring
    linarith [hlad']

noncomputable def C_windowBad : ℝ := 2 * C_descWhp

theorem C_windowBad_pos : 0 < C_windowBad := mul_pos (by norm_num) C_descWhp_pos

/-- The `window_bad_sum` cutoff (X-chase): the witness max-tree copied verbatim from the
`_atC` proof, with `x₀d := X_descWhp`, `x₀z := X_windowBase` (so `M = max X_windowBase 1`). -/
noncomputable def X_windowBad : ℝ :=
  max (max X_descWhp ((max X_windowBase 1) ^ (alpha : ℝ))) (Real.exp 1)

/-- Sibling of `window_bad_sum` with the `c`/`C` slots pinned at (`c_ladder`, `C_windowBad`)
and the cutoff at `X_windowBad` (X-chase). -/
theorem window_bad_sum_atCX :
    ∀ N₀ : ℕ, ∀ x : ℝ, X_windowBad ≤ x → X_windowBad ≤ (N₀ : ℝ) →
      (N₀ : ℝ) ≤ x →
      ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
        ≤ C_windowBad * (Real.log N₀) ^ (-c_ladder) * Real.log x := by
  classical
  have hwhp := descent_whp_atCX
  set x₀d : ℝ := X_descWhp with hx₀ddef
  set C : ℝ := C_descWhp with hCdef
  have hC : 0 < C := C_descWhp_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have hnonempty := logWindow_nonempty_atX
  set x₀z : ℝ := X_windowBase with hx₀zdef
  have halpha0 : (0 : ℝ) < alpha := by norm_num [alpha]
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  set M := max x₀z 1 with hMdef
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  rw [show C_windowBad = 2 * C from rfl]
  rw [show X_windowBad = max (max x₀d (M ^ alpha)) (Real.exp 1) from rfl]
  intro N₀ x hx hN₀lb hN₀x
  -- basic sizes
  have hxd : x₀d ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hN₀d : x₀d ≤ (N₀ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀lb
  have hxMα : M ^ alpha ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ x := hxe
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hlogx0 : (0 : ℝ) < Real.log x := lt_of_lt_of_le one_pos hlogx1
  have hN₀e : Real.exp 1 ≤ (N₀ : ℝ) := le_trans (le_max_right _ _) hN₀lb
  have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN₀e
  have hLN1 : (1 : ℝ) ≤ Real.log N₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN₀e
  have hLN0 : (0 : ℝ) < Real.log N₀ := lt_of_lt_of_le one_pos hLN1
  have hLNc : (0 : ℝ) ≤ (Real.log N₀) ^ (-c) := Real.rpow_nonneg hLN0.le _
  have hxa : x ≤ x ^ alpha := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ alpha := Real.rpow_le_rpow_of_exponent_le hx1 halpha1.le
  -- window nonemptiness, via the `x' = x^{1/α}` reparametrization
  have hxid : (x ^ alpha⁻¹) ^ alpha = x := by
    rw [← Real.rpow_mul hx0.le, inv_mul_cancel₀ halpha0.ne', Real.rpow_one]
  have hx'M : M ≤ x ^ alpha⁻¹ := by
    have h1 : (M ^ alpha) ^ alpha⁻¹ ≤ x ^ alpha⁻¹ :=
      Real.rpow_le_rpow (by positivity) hxMα (by positivity)
    rwa [← Real.rpow_mul hM0.le, mul_inv_cancel₀ halpha0.ne', Real.rpow_one] at h1
  have hx'z : x₀z ≤ x ^ alpha⁻¹ := le_trans (le_max_left _ _) hx'M
  have hne : (logWindow x (x ^ alpha)).Nonempty := by
    have := hnonempty (x ^ alpha⁻¹) hx'z ((x ^ alpha⁻¹) ^ alpha) (Set.mem_insert _ _)
    rwa [hxid] at this
  -- window mass: positive, and `≤ 2 log x`
  have hmass_pos : (0 : ℝ) < windowMass x (x ^ alpha) := by
    refine Finset.sum_pos (fun N hN => ?_) hne
    have hodd : N % 2 = 1 := (mem_logWindow_iff.mp hN).1
    have : (0 : ℕ) < N := by omega
    positivity
  have hmass_ub : windowMass x (x ^ alpha) ≤ 2 * Real.log x := by
    have h1 := windowMass_le_half_log hx1 hxa
    have hlogdiv : Real.log (x ^ alpha / x) = (alpha - 1) * Real.log x := by
      rw [Real.log_div (by positivity) hx0.ne', Real.log_rpow hx0]; ring
    have hx2 : (2 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      linarith [hxe]
    have h2x : 2 / x ≤ 1 := by
      rw [div_le_one hx0]; exact hx2
    have halphale : alpha - 1 ≤ 2 := by norm_num [alpha]
    calc windowMass x (x ^ alpha) ≤ (1/2) * ((alpha - 1) * Real.log x) + 2 / x := by
          rw [← hlogdiv]; exact h1
      _ ≤ (1/2) * (2 * Real.log x) + 1 := by
          have := mul_le_mul_of_nonneg_right halphale hlogx0.le
          linarith
      _ ≤ 2 * Real.log x := by linarith
  -- the descent-event complement has probability ≤ C·(log N₀)^{-c}
  set B := descentEvent ⌊x ^ alpha⁻¹⌋₊ N₀ with hBdef
  have hwhp' := hwhp N₀ x hxd hN₀d hN₀x
  have hcompl : (logUnifOdd x (x ^ alpha)).expect (Set.indicator Bᶜ 1)
      ≤ C * (Real.log N₀) ^ (-c) := by
    have heq := expect_indicator_compl (logUnifOdd x (x ^ alpha)) B
    unfold descentProb at hwhp'
    linarith [heq, hwhp']
  -- convert to the reciprocal-sum form
  have hexpect_eq := logUnifOdd_expect_indicator_eq hne Bᶜ
  have hsum_compl : ∑ N ∈ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ), (N : ℝ)⁻¹
      ≤ C * (Real.log N₀) ^ (-c) * windowMass x (x ^ alpha) := by
    rw [hexpect_eq, div_le_iff₀ hmass_pos] at hcompl
    convert hcompl using 3
  -- bad set ⊆ complement of the descent event
  have hsubset : (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N})
      ⊆ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ) := by
    intro N hN
    rw [Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, fun hmem => ?_⟩
    have h1 : syrMin N ≤ N₀ := syrMin_le_of_descentEvent hmem
    have h2 : N₀ < syrMin N := hN.2
    omega
  have hbad_le : ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
      ≤ ∑ N ∈ (logWindow x (x ^ alpha)).filter (fun N => N ∈ Bᶜ), (N : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset fun N _ _ => by positivity
  -- assemble
  calc ∑ N ∈ (logWindow x (x ^ alpha)).filter (· ∈ {N | N₀ < syrMin N}), (N : ℝ)⁻¹
      ≤ C * (Real.log N₀) ^ (-c) * windowMass x (x ^ alpha) := le_trans hbad_le hsum_compl
    _ ≤ C * (Real.log N₀) ^ (-c) * (2 * Real.log x) := by
        refine mul_le_mul_of_nonneg_left hmass_ub ?_
        positivity
    _ = 2 * C * (Real.log N₀) ^ (-c) * Real.log x := by ring

noncomputable def C_syrSum (X : ℝ) : ℝ :=
  max (C_windowBad * alpha / (alpha - 1)) (4 * max 1 ((Real.log X) ^ c_ladder))

theorem C_syrSum_pos (X : ℝ) : 0 < C_syrSum X :=
  lt_of_lt_of_le
    (div_pos (mul_pos C_windowBad_pos (by norm_num [alpha])) (by norm_num [alpha]))
    (le_max_left _ _)

noncomputable def X_syrSum : ℝ := max X_windowBad (Real.exp 1)

/-- Sibling of the RATIFY-C6a `tao_syracuse_quantitative_sum` with the `c`-slot pinned to
`c_ladder` and the `C`-slot pinned to the closed `C_syrSum X_syrSum` (X-chase). -/
theorem tao_syracuse_quantitative_sum_atCX :
    ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      logSum {N | N₀ < syrMin N} (oddInterval x)
        ≤ C_syrSum X_syrSum * Real.log x / (Real.log N₀) ^ c_ladder := by
  have hwbs := window_bad_sum_atCX
  set xw : ℝ := X_windowBad with hxwdef
  set Cw : ℝ := C_windowBad with hCwdef
  have hCw : 0 < Cw := C_windowBad_pos
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  have halpha1 : (1 : ℝ) < alpha := by norm_num [alpha]
  have halpha0 : (0 : ℝ) < alpha := by linarith
  have hden : (0 : ℝ) < alpha - 1 := by linarith
  set X := max xw (Real.exp 1) with hXdef
  have hXe : Real.exp 1 ≤ X := le_max_right _ _
  have hX1 : (1 : ℝ) ≤ X := by
    calc (1 : ℝ) = Real.exp 0 := (Real.exp_zero).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr zero_le_one
      _ ≤ X := hXe
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX1
  set K1 := max 1 ((Real.log X) ^ c) with hK1def
  have hK11 : (1 : ℝ) ≤ K1 := le_max_left _ _
  set C := max (Cw * alpha / (alpha - 1)) (4 * K1) with hCdef
  have hC0 : (0 : ℝ) < C := by
    have h1 : (0 : ℝ) < Cw * alpha / (alpha - 1) := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  rw [show X_syrSum = X from rfl, show C_syrSum X = C from rfl]
  intro N₀ x hN₀2 hx2
  -- common size facts
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hN₀2R : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
  have hN₀0 : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hLN0 : (0 : ℝ) < Real.log N₀ := Real.log_pos (by linarith)
  have hLc0 : (0 : ℝ) < (Real.log N₀) ^ c := Real.rpow_pos_of_pos hLN0 _
  by_cases hbig : X ≤ (N₀ : ℝ)
  · -- large N₀
    by_cases hxN : x ≤ N₀
    · -- bad set empty: every N in the window has `syrMin N ≤ N ≤ x ≤ N₀`
      have h0 : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ 0 := by
        unfold logSum
        rw [Finset.sum_filter]
        refine le_of_eq (Finset.sum_eq_zero fun N hN => ite_eq_right ?_)
        rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hN
        simp only [Set.mem_ofPred_eq, not_lt]
        have := syrMin_le_self N
        omega
      have hRHS : (0 : ℝ) ≤ C * Real.log x / (Real.log N₀) ^ c := by positivity
      linarith
    · -- covering argument over the windows `[N₀^{α^k}, N₀^{α^{k+1}}]`
      push Not at hxN
      have hN₀x : (N₀ : ℝ) < (x : ℝ) := by exact_mod_cast hxN
      have hLxL : Real.log N₀ < Real.log x := Real.log_lt_log hN₀0 hN₀x
      set R := Real.log x / Real.log N₀ with hRdef
      have hR0 : (0 : ℝ) < R := by positivity
      have hR1 : (1 : ℝ) < R := (one_lt_div hLN0).mpr hLxL
      have hlogb0 : (0 : ℝ) < Real.logb alpha R := Real.logb_pos halpha1 hR1
      set K := ⌈Real.logb alpha R⌉₊ with hKdef
      set z : ℕ → ℝ := fun k => (N₀ : ℝ) ^ (alpha ^ k) with hzdef
      have hz0 : z 0 = (N₀ : ℝ) := by simp [hzdef]
      have hzpos : ∀ k, (0 : ℝ) < z k := fun k => Real.rpow_pos_of_pos hN₀0 _
      have hzsucc : ∀ k, (z k) ^ alpha = z (k + 1) := by
        intro k
        simp only [hzdef]
        rw [← Real.rpow_mul hN₀0.le, ← pow_succ]
      have hlogz : ∀ k, Real.log (z k) = alpha ^ k * Real.log N₀ := by
        intro k
        simp only [hzdef]
        rw [Real.log_rpow hN₀0]
      have hzN₀ : ∀ k, (N₀ : ℝ) ≤ z k := by
        intro k
        have h1 : (N₀ : ℝ) = (N₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        rw [h1]
        simp only [hzdef]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith)
          (one_le_pow₀ halpha1.le)
      -- top window covers `x`
      have hzK : (x : ℝ) ≤ z K := by
        have hRK : R ≤ alpha ^ K := by
          calc R = alpha ^ Real.logb alpha R :=
                (Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0).symm
            _ ≤ alpha ^ ((K : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le halpha1.le (Nat.le_ceil _)
            _ = alpha ^ K := Real.rpow_natCast alpha K
        have hlog_le : Real.log x ≤ Real.log (z K) := by
          rw [hlogz K]
          calc Real.log x = R * Real.log N₀ := by rw [hRdef]; field_simp
            _ ≤ alpha ^ K * Real.log N₀ :=
                mul_le_mul_of_nonneg_right hRK hLN0.le
        exact (Real.log_le_log_iff hx0 (hzpos K)).mp hlog_le
      -- every bad `N` lands in some window
      have hstep : ∀ m : ℕ, ∀ N : ℕ, (N₀ : ℝ) < (N : ℝ) → (N : ℝ) ≤ z m →
          ∃ k, k < m ∧ z k ≤ (N : ℝ) ∧ (N : ℝ) ≤ z (k + 1) := by
        intro m
        induction m with
        | zero =>
          intro N hlt hle
          rw [hz0] at hle
          exact absurd hle (not_le.mpr hlt)
        | succ m ih =>
          intro N hlt hle
          rcases le_or_gt (z m) (N : ℝ) with hzm | hzm
          · exact ⟨m, Nat.lt_succ_self m, hzm, hle⟩
          · obtain ⟨k, hk, h1, h2⟩ := ih N hlt hzm.le
            exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      set W : ℕ → Finset ℕ :=
        fun k => (logWindow (z k) ((z k) ^ alpha)).filter (· ∈ {N | N₀ < syrMin N})
        with hWdef
      -- per-window bad-mass bound
      have hwin : ∀ k, ∑ N ∈ W k, ((N : ℝ))⁻¹
          ≤ Cw * (Real.log N₀) ^ (-c) * (alpha ^ k * Real.log N₀) := by
        intro k
        have hXzk : X ≤ z k := le_trans hbig (hzN₀ k)
        have hxwzk : xw ≤ z k := le_trans (le_max_left _ _) hXzk
        have hxwN₀ : xw ≤ (N₀ : ℝ) := le_trans (le_max_left _ _) hbig
        have := hwbs N₀ (z k) hxwzk hxwN₀ (hzN₀ k)
        rw [hlogz k] at this
        exact this
      -- cover: bad filter ⊆ ⋃_{k<K} W k
      have hsubset : (oddInterval x).filter (· ∈ {N | N₀ < syrMin N})
          ⊆ (Finset.range K).biUnion W := by
        intro N hN
        rw [Finset.mem_filter] at hN
        obtain ⟨hNi, hNbad⟩ := hN
        rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hNi
        have hNbad' : N₀ < syrMin N := hNbad
        have hNN₀ : N₀ < N := lt_of_lt_of_le hNbad' (syrMin_le_self N)
        have hNlt : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast hNN₀
        have hNx : (N : ℝ) ≤ (x : ℝ) := by
          have : N ≤ x := by omega
          exact_mod_cast this
        obtain ⟨k, hkK, hzk, hzk1⟩ := hstep K N hNlt (le_trans hNx hzK)
        rw [Finset.mem_biUnion]
        refine ⟨k, Finset.mem_range.mpr hkK, ?_⟩
        rw [hWdef, Finset.mem_filter]
        refine ⟨mem_logWindow_iff.mpr ⟨hNi.2, hzk, ?_⟩, hNbad⟩
        rw [hzsucc k]
        exact hzk1
      -- sum over an overlapping cover is at most the sum of window sums
      have hbiu : ∀ u : Finset ℕ, ∑ N ∈ u.biUnion W, ((N : ℝ))⁻¹
          ≤ ∑ k ∈ u, ∑ N ∈ W k, ((N : ℝ))⁻¹ := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | insert a u ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hui := Finset.sum_union_inter (s₁ := W a) (s₂ := u.biUnion W)
            (f := fun N : ℕ => ((N : ℝ))⁻¹)
          have hnn : (0 : ℝ) ≤ ∑ N ∈ (W a) ∩ (u.biUnion W), ((N : ℝ))⁻¹ :=
            Finset.sum_nonneg fun N _ => by positivity
          linarith [ih]
      -- geometric sum
      have hgeom : ∑ k ∈ Finset.range K, (alpha : ℝ) ^ k ≤ alpha * R / (alpha - 1) := by
        have hK_le : (alpha : ℝ) ^ K ≤ alpha * R := by
          have h1 : ((K : ℕ) : ℝ) < Real.logb alpha R + 1 :=
            Nat.ceil_lt_add_one hlogb0.le
          calc (alpha : ℝ) ^ K = alpha ^ ((K : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ alpha ^ (Real.logb alpha R + 1) :=
                Real.rpow_le_rpow_of_exponent_le halpha1.le h1.le
            _ = alpha * R := by
                rw [Real.rpow_add halpha0,
                  Real.rpow_logb halpha0 (ne_of_gt halpha1) hR0, Real.rpow_one]
                ring
        rw [geom_sum_eq (ne_of_gt halpha1) K, div_le_div_iff_of_pos_right hden]
        linarith [hK_le]
      -- assemble
      have hL_neg : (Real.log N₀) ^ (-c) = ((Real.log N₀) ^ c)⁻¹ :=
        Real.rpow_neg hLN0.le c
      have hLc : (0 : ℝ) ≤ (Real.log N₀) ^ (-c) := Real.rpow_nonneg hLN0.le _
      have hchain : logSum {N | N₀ < syrMin N} (oddInterval x)
          ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k := by
        unfold logSum
        simp_rw [one_div]
        rw [Finset.filter_congr_decidable]
        calc ∑ N ∈ (oddInterval x).filter (· ∈ {N | N₀ < syrMin N}), ((N : ℝ))⁻¹
            ≤ ∑ N ∈ (Finset.range K).biUnion W, ((N : ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubset fun N _ _ => by positivity
          _ ≤ ∑ k ∈ Finset.range K, ∑ N ∈ W k, ((N : ℝ))⁻¹ := hbiu _
          _ ≤ ∑ k ∈ Finset.range K,
                Cw * (Real.log N₀) ^ (-c) * (alpha ^ k * Real.log N₀) :=
              Finset.sum_le_sum fun k _ => hwin k
          _ = Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
      have hLR : Real.log N₀ * R = Real.log x := by
        rw [hRdef]; field_simp
      calc logSum {N | N₀ < syrMin N} (oddInterval x)
          ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * ∑ k ∈ Finset.range K, alpha ^ k :=
            hchain
        _ ≤ Cw * (Real.log N₀) ^ (-c) * Real.log N₀ * (alpha * R / (alpha - 1)) := by
            refine mul_le_mul_of_nonneg_left hgeom ?_
            positivity
        _ = Cw * alpha / (alpha - 1) * Real.log x / (Real.log N₀) ^ c := by
            rw [hL_neg, ← hLR]
            field_simp
        _ ≤ C * Real.log x / (Real.log N₀) ^ c := by
            have hAC : Cw * alpha / (alpha - 1) ≤ C := le_max_left _ _
            gcongr
  · -- small `N₀ < X`: trivial harmonic bound `logSum ≤ windowMass 1 x ≤ 4 log x`
    push Not at hbig
    have hLK : (Real.log N₀) ^ c ≤ K1 := by
      have hNX : Real.log N₀ ≤ Real.log X := Real.log_le_log hN₀0 hbig.le
      rcases le_or_gt (Real.log N₀) 1 with hL1 | hL1
      · exact le_trans (Real.rpow_le_one hLN0.le hL1 hc.le) hK11
      · exact le_trans (Real.rpow_le_rpow hLN0.le hNX hc.le) (le_max_right _ _)
    have hharm : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ windowMass 1 x := by
      unfold logSum windowMass
      simp_rw [one_div]
      rw [Finset.filter_congr_decidable]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
      intro N hN
      rw [Finset.mem_filter] at hN
      have hNi := hN.1
      rw [oddInterval, Finset.mem_filter, Finset.mem_range] at hNi
      rw [mem_logWindow_iff]
      have h1 : 1 ≤ N := by omega
      have h2 : N ≤ x := by omega
      exact ⟨hNi.2, by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hwm := windowMass_le_half_log (le_refl (1 : ℝ)) (le_trans one_le_two hx2R)
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2R
    have hdiv1 : Real.log ((x : ℝ) / 1) = Real.log x := by rw [div_one]
    have h4 : logSum {N | N₀ < syrMin N} (oddInterval x) ≤ 4 * Real.log x := by
      rw [hdiv1] at hwm
      have : (2 : ℝ) / 1 = 2 := by norm_num
      linarith [hharm, hwm]
    rw [le_div_iff₀ hLc0]
    have hCK : 4 * K1 ≤ C := le_max_right _ _
    nlinarith [h4, hLK, hlogx0, hK11, hLc0.le, hC0]

/-- The odd-window normalizer `D = logSum univ (oddInterval x)` is at least the `N = 1` term. -/
theorem one_le_logSum_univ_oddInterval {x : ℕ} (hx2 : 2 ≤ x) :
    (1 : ℝ) ≤ logSum Set.univ (oddInterval x) := by
  unfold logSum
  rw [Finset.filter_congr_decidable]
  have h1mem : 1 ∈ (oddInterval x).filter (· ∈ Set.univ) := by
    rw [Finset.mem_filter]
    refine ⟨?_, Set.mem_univ 1⟩
    rw [oddInterval, Finset.mem_filter, Finset.mem_range]
    omega
  calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ N ∈ (oddInterval x).filter (· ∈ Set.univ), (1 : ℝ) / N :=
        Finset.single_le_sum (f := fun N : ℕ => (1 : ℝ) / N)
          (fun i _ => by positivity) h1mem

/-- **Odd-window harmonic lower bound**: `log x ≤ 8·D` where `D` is the odd-window normalizer.
Via the AP integral test on `logWindow 1 x` (whose first term `a ≤ 3`). -/
theorem log_le_eight_logSum_univ_oddInterval {x : ℕ} (hx2 : 2 ≤ x) :
    Real.log x ≤ 8 * logSum Set.univ (oddInterval x) := by
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hD1 := one_le_logSum_univ_oddInterval hx2
  set D := logSum Set.univ (oddInterval x) with hDdef
  -- `D` is the odd-window mass of `[1, x]`
  have hwm_eq : D = windowMass 1 (x : ℝ) := by
    rw [hDdef]; unfold logSum windowMass
    simp_rw [one_div]
    rw [Finset.filter_congr_decidable]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext N
    rw [Finset.mem_filter, oddInterval, Finset.mem_filter, Finset.mem_range,
      mem_logWindow_iff]
    constructor
    · rintro ⟨⟨hlt, hodd⟩, -⟩
      have h1 : 1 ≤ N := by omega
      have h2 : N ≤ x := by omega
      exact ⟨hodd, by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨hodd, h1, h2⟩
      have h2' : N ≤ x := by exact_mod_cast h2
      exact ⟨⟨by omega, hodd⟩, Set.mem_univ N⟩
  rcases le_or_gt (Real.log x) 8 with h8 | h8
  · linarith
  · have hne : (logWindow 1 (x : ℝ)).Nonempty := by
      refine ⟨1, ?_⟩
      rw [mem_logWindow_iff]
      exact ⟨by omega, by norm_num, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (x : ℝ))⟩
    obtain ⟨a, count, hcount0, hloa, halt, hxlt, hxle, hFeq⟩ :=
      logWindow_odd_ap one_pos hne
    have hinj : ∀ i ∈ Finset.range count, ∀ j ∈ Finset.range count,
        a + 2 * i = a + 2 * j → i = j := by intro i _ j _ h; omega
    have ha0 : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le one_pos hloa
    have ha3 : (a : ℝ) < 4 := by linarith
    have hharm := (abs_le.mp (harmonic_ap_integral_bound ha0 two_pos count)).1
    have hmass := windowMass_eq_ap_sum hFeq hinj
    have hac0 : (0 : ℝ) < (a : ℝ) + 2 * (count : ℝ) := by positivity
    have hlog_ge : Real.log x - Real.log 4
        ≤ Real.log (((a : ℝ) + 2 * (count : ℝ)) / (a : ℝ)) := by
      rw [Real.log_div hac0.ne' ha0.ne']
      have h1 : Real.log x ≤ Real.log ((a : ℝ) + 2 * (count : ℝ)) :=
        Real.log_le_log hx0 hxlt.le
      have h2 : Real.log (a : ℝ) ≤ Real.log 4 := Real.log_le_log ha0 ha3.le
      linarith
    have hlog4 : Real.log 4 < 2 := by
      have h2 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h1 : (4 : ℝ) < Real.exp 2 := by nlinarith
      calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    have hainv : (a : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact hloa
    have hD_ge : (1/2) * (Real.log x - 2) - 1 ≤ D := by
      rw [hwm_eq, hmass]
      have hkey : (2 : ℝ)⁻¹ * Real.log (((a : ℝ) + 2 * (count : ℝ)) / (a : ℝ)) - (a : ℝ)⁻¹
          ≤ ∑ i ∈ Finset.range count, ((a : ℝ) + 2 * (i : ℝ))⁻¹ := by linarith
      refine le_trans ?_ hkey
      nlinarith [hlog_ge, hlog4]
    linarith

/-- Quantitative (1.2) pullback: the full-window log-mass of an odd-part preimage is at
most twice the odd-window log-mass of the set (geometric series over `ν₂`). Feeds the
Colmin forms of Thm 3.1 from the Syracuse forms. -/
theorem logSum_oddPart_pullback (A : Set ℕ) (x : ℕ) :
    logSum {N | oddPart N ∈ A} (Finset.Icc 1 x) ≤ 2 * logSum A (oddInterval x) := by
  classical
  unfold logSum
  set S := (Finset.Icc 1 x).filter (· ∈ {N | oddPart N ∈ A}) with hSdef
  set T := (oddInterval x).filter (· ∈ A) with hTdef
  have hmem : ∀ N ∈ S, 1 ≤ N ∧ N ≤ x ∧ oddPart N ∈ A := by
    intro N hN
    simp only [hSdef, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_ofPred_eq] at hN
    exact ⟨hN.1.1, hN.1.2, hN.2⟩
  -- reindex `N ↦ (ν₂ N, oddPart N)`; recover `N` via `2^{ν₂ N}·oddPart N = N`
  have hinj : ∀ a ∈ S, ∀ b ∈ S,
      (fun N => (padicValNat 2 N, oddPart N)) a
        = (fun N => (padicValNat 2 N, oddPart N)) b → a = b := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← two_pow_mul_oddPart a, ← two_pow_mul_oddPart b, hab.1, hab.2]
  have hmaps : ∀ N ∈ S, (padicValNat 2 N, oddPart N) ∈ Finset.range (x + 1) ×ˢ T := by
    intro N hN
    obtain ⟨h1, hxle, hA⟩ := hmem N hN
    have h0 : 0 < N := h1
    have hMle : oddPart N ≤ x := le_trans (Nat.div_le_self _ _) hxle
    have hvle : padicValNat 2 N ≤ x := by
      have h2 : 2 ^ padicValNat 2 N ≤ N := Nat.le_of_dvd h0 (pow_padicValNat_two_dvd N)
      have h3 : padicValNat 2 N < 2 ^ padicValNat 2 N := Nat.lt_two_pow_self
      omega
    simp only [Finset.mem_product, Finset.mem_range, hTdef, oddInterval,
      Finset.mem_filter]
    exact ⟨by omega, ⟨by omega, oddPart_odd h0⟩, hA⟩
  have hTnn : (0 : ℝ) ≤ ∑ M ∈ T, (1 : ℝ) / M :=
    Finset.sum_nonneg fun M _ => by positivity
  calc ∑ N ∈ S, (1 : ℝ) / N
      = ∑ p ∈ S.image fun N => (padicValNat 2 N, oddPart N),
          (1 : ℝ) / ((2 : ℝ) ^ p.1 * p.2) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun N hN => ?_
        have hNR : (N : ℝ) = (2 : ℝ) ^ padicValNat 2 N * (oddPart N : ℝ) := by
          exact_mod_cast (two_pow_mul_oddPart N).symm
        rw [hNR]
    _ ≤ ∑ p ∈ Finset.range (x + 1) ×ˢ T, (1 : ℝ) / ((2 : ℝ) ^ p.1 * p.2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
        intro p hp
        obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hp
        exact hmaps N hN
    _ = (∑ a ∈ Finset.range (x + 1), (1 / 2 : ℝ) ^ a) * ∑ M ∈ T, (1 : ℝ) / M := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        rw [div_pow, one_pow]; field_simp
    _ ≤ 2 * ∑ M ∈ T, (1 : ℝ) / M := by
        refine mul_le_mul_of_nonneg_right ?_ hTnn
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (x + 1) := by positivity
        have hid : ((1 / 2 : ℝ) ^ (x + 1) - 1) / (1 / 2 - 1)
            = 2 - 2 * (1 / 2 : ℝ) ^ (x + 1) := by ring
        rw [hid]; linarith

noncomputable def C_spine (X : ℝ) : ℝ := 16 * C_syrSum X

theorem C_spine_pos (X : ℝ) : 0 < C_spine X :=
  mul_pos (by norm_num) (C_syrSum_pos X)

theorem tao_collatz_quantitative_spine_atCX :
    ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C_spine X_syrSum / (Real.log N₀) ^ c_ladder
        ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  have hsum := tao_syracuse_quantitative_sum_atCX
  set X : ℝ := X_syrSum with hXdef
  set Ca : ℝ := C_syrSum X with hCadef
  have hCa : 0 < Ca := C_syrSum_pos X
  set c : ℝ := c_ladder with hcdef
  have hc : 0 < c := c_ladder_pos
  rw [show C_spine X = 16 * Ca from rfl]
  intro N₀ x hN₀2 hx2
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
  have hlogx0 : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hN₀2R : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
  have hLN0 : (0 : ℝ) < Real.log N₀ := Real.log_pos (by linarith)
  have hLc0 : (0 : ℝ) < (Real.log N₀) ^ c := Real.rpow_pos_of_pos hLN0 _
  set D := logSum Set.univ (Finset.Icc 1 x) with hDdef
  set G := logSum {N | colMin N ≤ N₀} (Finset.Icc 1 x) with hGdef
  set B := logSum {N | N₀ < colMin N} (Finset.Icc 1 x) with hBdef
  -- complement split
  have hsplit : G + B = D := by
    rw [hGdef, hBdef, hDdef]
    unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ => ?_
    by_cases h : colMin N ≤ N₀
    · have h1 : N ∈ {N | colMin N ≤ N₀} := h
      have h2 : N ∉ {N | N₀ < colMin N} := by simp only [Set.mem_ofPred_eq]; omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Set.mem_univ N)]
      ring
    · have h1 : N ∉ {N | colMin N ≤ N₀} := h
      have h2 : N ∈ {N | N₀ < colMin N} := by simp only [Set.mem_ofPred_eq]; omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Set.mem_univ N)]
      ring
  have hB0 : (0 : ℝ) ≤ B := by
    rw [hBdef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- `D ≥ 1` (the `N = 1` term)
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hDdef]; unfold logSum
    rw [Finset.filter_congr_decidable]
    have h1mem : 1 ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ) := by
      rw [Finset.mem_filter]
      refine ⟨?_, Set.mem_univ 1⟩
      rw [Finset.mem_Icc]
      omega
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ ∑ N ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ), (1 : ℝ) / N :=
          Finset.single_le_sum (f := fun N : ℕ => (1 : ℝ) / N)
            (fun i _ => by positivity) h1mem
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  -- `D` dominates the odd-window mass, so `log x ≤ 8 D`
  have hDodd : logSum Set.univ (oddInterval x) ≤ D := by
    rw [hDdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, -⟩ := hN
    simp only [oddInterval, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  have hDlog : Real.log x ≤ 8 * D := by
    have := log_le_eight_logSum_univ_oddInterval hx2
    linarith
  -- the bad set pulls back through `oddPart` (paper (1.2))
  have hbad : B ≤ logSum {N | oddPart N ∈ {M | N₀ < syrMin M}} (Finset.Icc 1 x) := by
    rw [hBdef]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun N hN => ?_
    have hN1 : 1 ≤ N := by
      simp only [Finset.mem_Icc] at hN
      exact hN.1
    by_cases h : N ∈ {N | N₀ < colMin N}
    · rw [ite_eq_left h]
      have h' : N₀ < colMin N := h
      have hgood : N ∈ {N | oddPart N ∈ {M | N₀ < syrMin M}} := by
        simp only [Set.mem_ofPred_eq]
        rwa [← colMin_eq_syrMin_oddPart (by omega : 0 < N)]
      rw [ite_eq_left hgood]
    · rw [ite_eq_right h]
      have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      split_ifs <;> linarith
  -- (1.2) pullback + C6a
  have hB8 : B ≤ 16 * Ca * D / (Real.log N₀) ^ c := by
    calc B ≤ logSum {N | oddPart N ∈ {M | N₀ < syrMin M}} (Finset.Icc 1 x) := hbad
      _ ≤ 2 * logSum {M | N₀ < syrMin M} (oddInterval x) :=
          logSum_oddPart_pullback _ x
      _ ≤ 2 * (Ca * Real.log x / (Real.log N₀) ^ c) := by
          have := hsum N₀ x hN₀2 hx2
          linarith
      _ ≤ 2 * (Ca * (8 * D) / (Real.log N₀) ^ c) := by gcongr
      _ = 16 * Ca * D / (Real.log N₀) ^ c := by ring
  -- assemble
  unfold logProb
  rw [← hGdef, ← hDdef]
  have hGD : G = D - B := by linarith
  rw [hGD, sub_div, div_self hD0.ne']
  have hBD : B / D ≤ 16 * Ca / (Real.log N₀) ^ c := by
    have h1 : B / D ≤ (16 * Ca * D / (Real.log N₀) ^ c) / D := by gcongr
    calc B / D ≤ (16 * Ca * D / (Real.log N₀) ^ c) / D := h1
      _ = 16 * Ca / (Real.log N₀) ^ c := by field_simp
  linarith [hBD]

theorem tao_collatz_quantitative_spine_atC :
    ∃ X : ℝ, ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C_spine X / (Real.log N₀) ^ c_ladder
        ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) :=
  ⟨X_syrSum, tao_collatz_quantitative_spine_atCX⟩

theorem tao_collatz_quantitative_spine_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C / (Real.log N₀) ^ c_ladder ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  obtain ⟨X, h⟩ := tao_collatz_quantitative_spine_atC
  exact ⟨C_spine X, C_spine_pos X, h⟩

/-- Spine for **Theorem 3.1 (Colmin form)**: statement identical to the frozen
`tao_collatz_quantitative`. -/
theorem tao_collatz_quantitative_spine :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ x : ℕ, 2 ≤ N₀ → 2 ≤ x →
      1 - C / (Real.log N₀) ^ c ≤ logProb {N | colMin N ≤ N₀} (Finset.Icc 1 x) := by
  obtain ⟨C, hC, h⟩ := tao_collatz_quantitative_spine_explicit
  exact ⟨c_ladder, C, c_ladder_pos, hC, h⟩

/-- Spine for **Theorem 1.3**: statement identical to the frozen `tao_collatz`. -/
theorem tao_collatz_spine (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    AlmostAllPos fun N => (colMin N : ℝ) < f N := by
  obtain ⟨cb, Cb, hcb, hCb, hq⟩ := tao_collatz_quantitative_spine
  unfold AlmostAllPos HasLogDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- pick a fixed `N₀` with `Cb/(log N₀)^cb < ε/3`
  have hlogto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpowto : Tendsto (fun n : ℕ => (Real.log n) ^ cb) atTop atTop :=
    (tendsto_rpow_atTop hcb).comp hlogto
  have h0 : Tendsto (fun n : ℕ => Cb / (Real.log n) ^ cb) atTop (nhds 0) :=
    Tendsto.div_atTop tendsto_const_nhds hrpowto
  have hev : ∀ᶠ n : ℕ in atTop, Cb / (Real.log n) ^ cb < ε / 3 :=
    (tendsto_order.1 h0).2 (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀2, hN₀ε⟩ : ∃ N₀ : ℕ, 2 ≤ N₀ ∧ Cb / (Real.log N₀) ^ cb < ε / 3 := by
    obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 2)).exists
    exact ⟨n, hn.2, hn.1⟩
  -- pick `M` past which `f > N₀`
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.eventually_gt_atTop (N₀ : ℝ))
  set SM := logSum Set.univ (Finset.Icc 1 M) with hSMdef
  have hSM0 : (0 : ℝ) ≤ SM := by
    rw [hSMdef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- eventual threshold in `x`
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((hlogto.eventually_gt_atTop (24 * SM / ε)).and (eventually_ge_atTop 2))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hlogx_big, hx2⟩ := hX x hx
  -- per-`x` objects
  set D := logSum Set.univ (Finset.Icc 1 x) with hDdef
  set Sgood := logSum {N | (colMin N : ℝ) < f N} (Finset.Icc 1 x) with hSgooddef
  set S1 := logSum {N | colMin N ≤ N₀} (Finset.Icc 1 x) with hS1def
  set S2 := logSum {N | N < M} (Finset.Icc 1 x) with hS2def
  -- `D ≥ 1` (the `N = 1` term)
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hDdef]; unfold logSum
    rw [Finset.filter_congr_decidable]
    have h1mem : 1 ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ) := by
      rw [Finset.mem_filter]
      refine ⟨?_, Set.mem_univ 1⟩
      rw [Finset.mem_Icc]
      omega
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
      _ ≤ ∑ N ∈ (Finset.Icc 1 x).filter (· ∈ Set.univ), (1 : ℝ) / N :=
          Finset.single_le_sum (f := fun N : ℕ => (1 : ℝ) / N)
            (fun i _ => by positivity) h1mem
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  -- `log x ≤ 8D` (dominates the odd-window mass)
  have hDodd : logSum Set.univ (oddInterval x) ≤ D := by
    rw [hDdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, -⟩ := hN
    simp only [oddInterval, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  have hDlog : Real.log x ≤ 8 * D := by
    have := log_le_eight_logSum_univ_oddInterval hx2
    linarith
  have hSgood0 : (0 : ℝ) ≤ Sgood := by
    rw [hSgooddef]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  have hS20 : (0 : ℝ) ≤ S2 := by
    rw [hS2def]; unfold logSum
    exact Finset.sum_nonneg fun N _ => by positivity
  -- `Sgood ≤ D`
  have hSgoodD : Sgood ≤ D := by
    rw [hSgooddef, hDdef]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun N _ => ?_
    rw [ite_eq_left (Set.mem_univ N)]
    have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    split_ifs <;> linarith
  -- the split: `{colMin ≤ N₀} ⊆ {good} ∪ {N < M}` termwise
  have hkey : S1 ≤ Sgood + S2 := by
    rw [hS1def, hSgooddef, hS2def]; unfold logSum
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun N _ => ?_
    by_cases h1 : N ∈ {N | colMin N ≤ N₀}
    · rw [ite_eq_left h1]
      have h1' : colMin N ≤ N₀ := h1
      rcases le_or_gt M N with h2 | h2
      · have hgood : N ∈ {N | (colMin N : ℝ) < f N} := by
          simp only [Set.mem_ofPred_eq]
          have hs : (colMin N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast h1'
          exact lt_of_le_of_lt hs (hM N h2)
        rw [ite_eq_left hgood]
        have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        split_ifs <;> linarith
      · have hsmall : N ∈ {N | N < M} := h2
        rw [ite_eq_left hsmall]
        have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        split_ifs <;> linarith
    · rw [ite_eq_right h1]
      have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      split_ifs <;> linarith
  -- `S2 ≤ SM` (the small terms live in `Finset.Icc 1 M`)
  have hS2SM : S2 ≤ SM := by
    rw [hS2def, hSMdef]; unfold logSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun N _ _ => by positivity
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    obtain ⟨hNi, hNM⟩ := hN
    have hNM' : N < M := hNM
    simp only [Finset.mem_Icc] at hNi ⊢
    exact ⟨⟨by omega, by omega⟩, Set.mem_univ N⟩
  -- `S2/D < ε/3` from `24·SM/ε < log x ≤ 8D`
  have hS2D : S2 / D < ε / 3 := by
    have h1 : 24 * SM / ε < 8 * D := lt_of_lt_of_le hlogx_big hDlog
    have h2 : 24 * SM < 8 * D * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hD0]
    nlinarith [hS2SM]
  -- quantitative bound at `N₀`
  have hq' : 1 - Cb / (Real.log N₀) ^ cb ≤ S1 / D := hq N₀ x hN₀2 hx2
  -- assemble
  have hp_eq : logProb {N | (colMin N : ℝ) < f N} (Finset.Icc 1 x) = Sgood / D := rfl
  have h2 : S1 / D ≤ Sgood / D + S2 / D := by
    rw [← add_div]
    gcongr
  have hp_ge : 1 - 2 * ε / 3 < Sgood / D := by
    have := hN₀ε
    linarith
  have hp_le : Sgood / D ≤ 1 := by
    rw [div_le_one hD0]
    exact hSgoodD
  rw [hp_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

end TaoCollatz

end

-- LOCAL ENDPOINT

namespace Collatz.Wave7.Tao
open Collatz.Theory Filter

/-- The positive geometric waits use exactly the exponent removed by the repository map. -/
theorem tao_valuation_eq_syrExp (n : ℕ) : padicValNat 2 (3 * n + 1) = syrExp n := by
  have factor (k q : ℕ) (hq : q % 2 = 1) : padicValNat 2 (2^k * q) = k := by
    have hpos : 0 < q := by omega
    induction k with
    | zero => simpa only [pow_zero, one_mul] using TaoCollatz.padicValNat_two_of_odd hq
    | succ k ih =>
      rw [pow_succ', Nat.mul_assoc, TaoCollatz.padicValNat_two_two_mul (by positivity), ih]
  rw [← syrStep_factor n]
  exact factor _ _ (syrStep_odd n)

theorem tao_syr_eq_syrStep (n : ℕ) : TaoCollatz.syr n = syrStep n := by
  rw [TaoCollatz.syr, TaoCollatz.oddPart, tao_valuation_eq_syrExp, syrStep_eq_div]

theorem tao_syr_iterate_eq_syrIter (k n : ℕ) : TaoCollatz.syr^[k] n = syrIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, tao_syr_eq_syrStep, syrIter]

/-- Each entry of the source valuation vector is the wait at the corresponding repository iterate. -/
theorem tao_valVec_eq (n k : ℕ) (i : Fin k) :
    TaoCollatz.valVec n k i = syrExp (syrIter i.val n) := by
  rw [TaoCollatz.valVec, tao_syr_iterate_eq_syrIter, tao_valuation_eq_syrExp]

theorem tao_syr_iterate_eq_frozen (k n : ℕ) (hn : n % 2 = 1) :
    TaoCollatz.syr^[k] n = Collatz.iter (k + (syrPath k n).sum) n :=
  (tao_syr_iterate_eq_syrIter k n).trans (syrIter_eq_iter k n hn)

/-- The successful first-passage location in Proposition 1.11 is an integer on the frozen orbit. -/
theorem tao_passLoc_eq_frozen {x n : ℕ} (hn : n % 2 = 1) (hit : TaoCollatz.passes x n) :
    TaoCollatz.passLoc x n = Collatz.iter
      (TaoCollatz.passTime x n + (syrPath (TaoCollatz.passTime x n) n).sum) n := by
  rw [TaoCollatz.passLoc, ite_eq_left hit, tao_syr_iterate_eq_frozen _ _ hn]

/-- Tao's Proposition 1.9 for the dyadic valuation law. -/
alias tao_prop_1_9 := TaoCollatz.valuation_dist

/-- Tao's Proposition 1.11 for the two logarithmic starting bands. -/
alias tao_prop_1_11 := TaoCollatz.stabilization

/-- Tao's Theorem 1.3 for the frozen ordinary Collatz map. -/
theorem tao_theorem_1_3 (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    HasLogDensity {n : ℕ | 0 < n ∧ ∃ k : ℕ, Collatz.iter k n ≤ f n} 1 := by
  have hc : TaoCollatz.col = Collatz.step := by
    funext n
    unfold TaoCollatz.col Collatz.step
    by_cases he : n % 2 = 0
    · simp [he]
    · simp [show n % 2 = 1 by omega]
  apply endpoint_of_minima TaoCollatz.col hc f
  let g : ℕ → ℝ := fun n ↦ ((f n+1 : ℕ) : ℝ)
  have hg : Tendsto g atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hf)
  exact prefix_of_replay f (TaoCollatz.tao_collatz_spine g hg)

end Collatz.Wave7.Tao

-- AXIOM AUDIT
#print axioms Collatz.Wave7.Tao.tao_valuation_eq_syrExp
#print axioms Collatz.Wave7.Tao.tao_syr_eq_syrStep
#print axioms Collatz.Wave7.Tao.tao_syr_iterate_eq_syrIter
#print axioms Collatz.Wave7.Tao.tao_valVec_eq
#print axioms Collatz.Wave7.Tao.tao_syr_iterate_eq_frozen
#print axioms Collatz.Wave7.Tao.tao_passLoc_eq_frozen
#print axioms Collatz.Wave7.Tao.tao_prop_1_9
#print axioms Collatz.Wave7.Tao.tao_prop_1_11
#print axioms TaoCollatz.Gweight_pos
#print axioms TaoCollatz.Gweight_nonneg
#print axioms TaoCollatz.iidSum_zero
#print axioms TaoCollatz.iidSum_succ
#print axioms TaoCollatz.tilt_apply
#print axioms TaoCollatz.iidSum_tilt_apply
#print axioms TaoCollatz.tiltZ_iidSum
#print axioms TaoCollatz.expW_zero
#print axioms TaoCollatz.expW_add
#print axioms TaoCollatz.tiltZ_geomHalf
#print axioms TaoCollatz.exp_le_one_add_add_two_sq
#print axioms TaoCollatz.frac_closed_le
#print axioms TaoCollatz.tiltZ_expW_ne_zero
#print axioms TaoCollatz.chernoff_clip_le_nonneg
#print axioms TaoCollatz.exp_neg_min_le_Gweight
#print axioms TaoCollatz.tiltZ_geomHalf_le_quad
#print axioms TaoCollatz.iidSum_nat_halfspace_le
#print axioms TaoCollatz.iidSum_nat_tail_of_quad
#print axioms TaoCollatz.c_geomTail_pos
#print axioms TaoCollatz.C_geomTail_pos
#print axioms TaoCollatz.geomHalf_tail_bound_atC
#print axioms TaoCollatz.factor_odd_iff_mod
#print axioms TaoCollatz.valVec_eq_iff_mod
#print axioms TaoCollatz.valVec_eq_iff_mod'
#print axioms TaoCollatz.valuationResidue_spec
#print axioms TaoCollatz.valuationResidue_unique
#print axioms TaoCollatz.valVec_eq_iff_residue
#print axioms TaoCollatz.valuationResidue_odd
#print axioms TaoCollatz.card_zmod_two_pow_cast_fiber
#print axioms TaoCollatz.iid_apply_eq_prod
#print axioms TaoCollatz.iid_geomHalf_apply_of_pos
#print axioms TaoCollatz.zmod_two_pow_odd_iff_cast_one
#print axioms TaoCollatz.card_odd_zmod_two_pow
#print axioms TaoCollatz.unifOddMod_apply_of_pos
#print axioms TaoCollatz.odd_and_valVec_eq_iff_cast
#print axioms TaoCollatz.unifOddMod_map_valVec_apply
#print axioms TaoCollatz.valVec_pos
#print axioms TaoCollatz.iid_geomHalf_apply_eq_zero_of_not_pos
#print axioms TaoCollatz.unifOddMod_map_valVec_apply_eq_zero_of_not_pos
#print axioms TaoCollatz.valVec_stable_below
#print axioms TaoCollatz.truncateVal_natCast
#print axioms TaoCollatz.PMF.dTV_map_le
#print axioms TaoCollatz.PMF.map_truncateVec_some
#print axioms TaoCollatz.PMF.option_ext
#print axioms TaoCollatz.truncated_uniform_eq_geom
#print axioms TaoCollatz.PMF.dTV_le_of_truncateVec
#print axioms TaoCollatz.PMF.map_congr_support
#print axioms TaoCollatz.truncated_val_dTV_le
#print axioms TaoCollatz.PMF.expect_map_of_nonneg
#print axioms TaoCollatz.pre_eq_fin_sum
#print axioms TaoCollatz.iid_geomHalf_overflow_eq
#print axioms TaoCollatz.geomHalf_overflow_le_Gweight
#print axioms TaoCollatz.linearDecay_pos
#print axioms TaoCollatz.Gweight_linear_le
#print axioms TaoCollatz.finalDecay_pos
#print axioms TaoCollatz.exp_linearDecay_le_two_rpow
#print axioms TaoCollatz.two_rpow_neg_nat_le
#print axioms TaoCollatz.c_valuationDist_pos
#print axioms TaoCollatz.C_valuationDistC_pos
#print axioms TaoCollatz.valuation_dist_atC
#print axioms TaoCollatz.valuation_dist_explicit
#print axioms TaoCollatz.valuation_dist
#print axioms TaoCollatz.two_rpow_decay_mono
#print axioms TaoCollatz.passTime_stepback
#print axioms TaoCollatz.logUnifOdd_support_le
#print axioms TaoCollatz.logUnifOdd_map_even_zero
#print axioms TaoCollatz.intTest_numeric_atX
#print axioms TaoCollatz.l1_normalize_telescope
#print axioms TaoCollatz.logUnifOdd_apply_of_nonempty
#print axioms TaoCollatz.map_res_apply_toReal
#print axioms TaoCollatz.cast_val_odd
#print axioms TaoCollatz.windowMass_eq_sum_classMass
#print axioms TaoCollatz.intTest_dTV_le
#print axioms TaoCollatz.nZero_pos_atX
#print axioms TaoCollatz.harmonic_ap_integral_bound
#print axioms TaoCollatz.window_arith
#print axioms TaoCollatz.classMass_ap_form_atX
#print axioms TaoCollatz.intTest_class_dev_atCX
#print axioms TaoCollatz.intTest_D_lower_atCX
#print axioms TaoCollatz.windowMass_estimate_atCX
#print axioms TaoCollatz.logWindow_nonempty_atX
#print axioms TaoCollatz.K_intTest_pos
#print axioms TaoCollatz.intTest_error_atCX
#print axioms TaoCollatz.integral_test_logUnif_atCX
#print axioms TaoCollatz.geomHalf_underflow_le_Gweight
#print axioms TaoCollatz.two_rpow_neg_nZero_le_atX
#print axioms TaoCollatz.c_valSumGeom_pos
#print axioms TaoCollatz.C_valSumGeom_pos
#print axioms TaoCollatz.valSum_lower_geom_atCX
#print axioms TaoCollatz.c_valSumTail_pos
#print axioms TaoCollatz.valSum_lower_tail_atCX
#print axioms TaoCollatz.rpow_le_eps_mul_of_lt_one_atX
#print axioms TaoCollatz.descent_pow_bounds_atX
#print axioms TaoCollatz.descent_passes_atX
#print axioms TaoCollatz.first_passage_nonescape_atCX
#print axioms TaoCollatz.pre_mono
#print axioms TaoCollatz.fnat_lt_pow_mul
#print axioms TaoCollatz.syr_iterate_bracket
#print axioms TaoCollatz.valSum_dev_on_good
#print axioms TaoCollatz.two_rpow_valSum_bounds
#print axioms TaoCollatz.syr_iterate_good_bracket
#print axioms TaoCollatz.two_rpow_two_mul
#print axioms TaoCollatz.syr_iterate_good_bracket'
#print axioms TaoCollatz.expect_le_add_of_indicator_le
#print axioms TaoCollatz.expect_le_sum_of_indicator_le
#print axioms TaoCollatz.escape_to_log
#print axioms TaoCollatz.not_goodTuple_iff_prefix_dev
#print axioms TaoCollatz.log_le_eps_mul_real_atX
#print axioms TaoCollatz.log_rpow_mul_exp_neg_le_one_atX
#print axioms TaoCollatz.pre_eq_fin_sum_castLE'
#print axioms TaoCollatz.iidMap_pre'
#print axioms TaoCollatz.K_Gweight_pos
#print axioms TaoCollatz.Gweight_prefix_decay_atX
#print axioms TaoCollatz.iid_prefix_twosided_eq
#print axioms TaoCollatz.c_goodTupleDev_pos
#print axioms TaoCollatz.C_goodTupleDev_pos
#print axioms TaoCollatz.goodTuple_prefix_dev_sum_atCX
#print axioms TaoCollatz.approx_good_tuple_whp_atCX
#print axioms TaoCollatz.passtime_edge_of_good_atX
#print axioms TaoCollatz.logUnifOdd_expect_indicator_eq
#print axioms TaoCollatz.windowMass_ge_clog_at
#print axioms TaoCollatz.logWindow_odd_ap
#print axioms TaoCollatz.windowMass_eq_ap_sum
#print axioms TaoCollatz.windowMass_le_half_log
#print axioms TaoCollatz.mem_logWindow_iff
#print axioms TaoCollatz.c_edgeMass_pos
#print axioms TaoCollatz.C_edgeMass_pos
#print axioms TaoCollatz.passtime_edge_mass_atCX
#print axioms TaoCollatz.c_passtimeInner_pos
#print axioms TaoCollatz.C_passtimeInner_pos
#print axioms TaoCollatz.passtime_window_inner_atCX
#print axioms TaoCollatz.c_passtimeWindow_pos
#print axioms TaoCollatz.C_passtimeWindow_pos
#print axioms TaoCollatz.approx_passtime_window_atCX
#print axioms TaoCollatz.c_windowReduce_pos
#print axioms TaoCollatz.C_windowReduce_pos
#print axioms TaoCollatz.first_passage_window_reduce_atCX
#print axioms TaoCollatz.expect_indicator_toReal
#print axioms TaoCollatz.approxMainTerm_eq_steppedMid
#print axioms TaoCollatz.steppedMid_le_approxMainTerm
#print axioms TaoCollatz.good_nested
#print axioms TaoCollatz.mem_Iy_le_nZero
#print axioms TaoCollatz.mem_Iy_bounds
#print axioms TaoCollatz.expect_mono_on_support
#print axioms TaoCollatz.mZero_le_of_mem_Iy_atX
#print axioms TaoCollatz.two_mZero_le_of_mem_Iy_at
#print axioms TaoCollatz.pow_stepback_eq
#print axioms TaoCollatz.three_pow_nZero_le
#print axioms TaoCollatz.slack_key_atX
#print axioms TaoCollatz.slack_upper
#print axioms TaoCollatz.slack_lower
#print axioms TaoCollatz.stepback_passage_scale_atX
#print axioms TaoCollatz.stepback_size_window_atX
#print axioms TaoCollatz.firstPassMid_le_steppedMid_atX
#print axioms TaoCollatz.eprime_forces_passTime
#print axioms TaoCollatz.sum_expect_le_of_indicator_ge
#print axioms TaoCollatz.passes_of_eprime
#print axioms TaoCollatz.earlyReturn_size_contra_atX
#print axioms TaoCollatz.c_earlyReturn_pos
#print axioms TaoCollatz.reverse_early_return_whp_atCX
#print axioms TaoCollatz.c_steppedMid_pos
#print axioms TaoCollatz.C_steppedMid_pos
#print axioms TaoCollatz.steppedMid_le_firstPassMid_add_atCX
#print axioms TaoCollatz.first_passage_stepback_reduce_atCX
#print axioms TaoCollatz.c_truncation_pos
#print axioms TaoCollatz.truncation_error_bound_atCX
#print axioms TaoCollatz.first_passage_truncation_reindex_atCX
#print axioms TaoCollatz.c_affineReindex_pos
#print axioms TaoCollatz.C_affineReindex_pos
#print axioms TaoCollatz.first_passage_affine_reindex_atCX
#print axioms TaoCollatz.c_fpApprox_pos
#print axioms TaoCollatz.C_fpApprox_pos
#print axioms TaoCollatz.first_passage_approx_atCX
#print axioms TaoCollatz.expect_map_indicator
#print axioms TaoCollatz.passLoc_odd
#print axioms TaoCollatz.passLoc_le
#print axioms TaoCollatz.passLoc_le_cast
#print axioms TaoCollatz.dTV_passLoc_event_witness
#print axioms TaoCollatz.approxMainTerm_eq_sum_perNTerm
#print axioms TaoCollatz.tsum_ite_affine_of_sol
#print axioms TaoCollatz.tsum_ite_affine_of_nosol
#print axioms TaoCollatz.logUnifOdd_apply_toReal
#print axioms TaoCollatz.logUnifOdd_apply_toReal_of_mem
#print axioms TaoCollatz.perNTerm_pointmass
#print axioms TaoCollatz.harmonic_reindex
#print axioms TaoCollatz.class_window_ap_form
#print axioms TaoCollatz.harmonic_class_window_bound
#print axioms TaoCollatz.cn_window_size
#print axioms TaoCollatz.cn_bound_at
#print axioms TaoCollatz.mZero_ge_lin_at
#print axioms TaoCollatz.cn_class_summable
#print axioms TaoCollatz.harmZfine_eq_sum_cn
#print axioms TaoCollatz.mainZ_eq_sum_fiber_cn
#print axioms TaoCollatz.cn_nonneg
#print axioms TaoCollatz.harmZfine_sub_mainZ_le_osc
#print axioms TaoCollatz.perNGoodMass_eq_iid
#print axioms TaoCollatz.syracZ_toReal_eq_tsum_fnat
#print axioms TaoCollatz.iid_fiber_summable
#print axioms TaoCollatz.two_mul_inv_zmod_three_pow
#print axioms TaoCollatz.solvable_iff_fmapZ
#print axioms TaoCollatz.perNHarmonic_eq_sum_cn
#print axioms TaoCollatz.pre_pos
#print axioms TaoCollatz.fnat_odd
#print axioms TaoCollatz.Nstar_odd
#print axioms TaoCollatz.Nstar_mem_logWindow_atX
#print axioms TaoCollatz.Nstar_cast
#print axioms TaoCollatz.three_pow_log_le_window
#print axioms TaoCollatz.tsum_tsum_le_tsum_tsum
#print axioms TaoCollatz.perNHarmonic_le_at
#print axioms TaoCollatz.c_perNHarm_pos
#print axioms TaoCollatz.C_epsPerNHarm_pos
#print axioms TaoCollatz.C_perNHarm_pos
#print axioms TaoCollatz.perNTerm_harmonic_approx_atCX
#print axioms TaoCollatz.C_goodWhp_pos
#print axioms TaoCollatz.good_tuple_whp_iid_atCX
#print axioms TaoCollatz.C_syracZsub_pos
#print axioms TaoCollatz.syracZ_sub_perNGoodMass_bound_atCX
#print axioms TaoCollatz.c_harmZfine_pos
#print axioms TaoCollatz.C_harmZfine_pos
#print axioms TaoCollatz.perNHarmonic_eq_harmZfine_approx_atCX
#print axioms TaoCollatz.c_mainZbridge_pos
#print axioms TaoCollatz.C_mainZbridge_pos
#print axioms TaoCollatz.harmZfine_to_mainZ_at
#print axioms TaoCollatz.c_harmonicZ_pos
#print axioms TaoCollatz.C_harmonicZ_pos
#print axioms TaoCollatz.harmonic_to_Z_atCX
#print axioms TaoCollatz.PMF.expect_indicator_le_one
#print axioms TaoCollatz.Iy_card_bracket_atX
#print axioms TaoCollatz.C_mainZ_pos
#print axioms TaoCollatz.mainZ_bound_atCX
#print axioms TaoCollatz.c_perNTermEval_pos
#print axioms TaoCollatz.C_perNTermEval_pos
#print axioms TaoCollatz.perNTerm_eval_atCX
#print axioms TaoCollatz.c_IyRatio_pos
#print axioms TaoCollatz.Iy_count_ratio_atCX
#print axioms TaoCollatz.c_approxToZ_pos
#print axioms TaoCollatz.C_approxToZ_pos
#print axioms TaoCollatz.approxMainTerm_to_Z_atCX
#print axioms TaoCollatz.C_windowStable_pos
#print axioms TaoCollatz.approxMainTerm_window_stable_atCX
#print axioms TaoCollatz.c_stab_pos
#print axioms TaoCollatz.C_stab_pos
#print axioms TaoCollatz.stabilization_atCX
#print axioms TaoCollatz.stabilization_atC
#print axioms TaoCollatz.stabilization_explicit
#print axioms TaoCollatz.stabilization
#print axioms TaoCollatz.syrMin_le_syrMin_iterate
#print axioms TaoCollatz.syrMin_le_self
#print axioms TaoCollatz.passes_mono
#print axioms TaoCollatz.passLoc_le_of_passes
#print axioms TaoCollatz.passTime_anti
#print axioms TaoCollatz.syrMin_passLoc_anti
#print axioms TaoCollatz.descentEvent_mono
#print axioms TaoCollatz.syrMin_le_of_descentEvent
#print axioms TaoCollatz.expect_indicator_compl
#print axioms TaoCollatz.summable_indicator_term
#print axioms TaoCollatz.expect_indicator_map
#print axioms TaoCollatz.expect_indicator_union_le
#print axioms TaoCollatz.C_descStep_pos
#print axioms TaoCollatz.descentProb_step_atCX
#print axioms TaoCollatz.descentProb_base_atCX
#print axioms TaoCollatz.c_ladder_pos
#print axioms TaoCollatz.C_descLadder_pos
#print axioms TaoCollatz.descentProb_ladder_atCX
#print axioms TaoCollatz.C_descWhp_pos
#print axioms TaoCollatz.descent_whp_atCX
#print axioms TaoCollatz.C_windowBad_pos
#print axioms TaoCollatz.window_bad_sum_atCX
#print axioms TaoCollatz.C_syrSum_pos
#print axioms TaoCollatz.tao_syracuse_quantitative_sum_atCX
#print axioms TaoCollatz.one_le_logSum_univ_oddInterval
#print axioms TaoCollatz.log_le_eight_logSum_univ_oddInterval
#print axioms TaoCollatz.logSum_oddPart_pullback
#print axioms TaoCollatz.C_spine_pos
#print axioms TaoCollatz.tao_collatz_quantitative_spine_atCX
#print axioms TaoCollatz.tao_collatz_quantitative_spine_atC
#print axioms TaoCollatz.tao_collatz_quantitative_spine_explicit
#print axioms TaoCollatz.tao_collatz_quantitative_spine
#print axioms TaoCollatz.tao_collatz_spine
#print axioms TaoCollatz.pow_padicValNat_two_dvd
#print axioms TaoCollatz.two_pow_mul_oddPart
#print axioms TaoCollatz.oddPart_odd
#print axioms TaoCollatz.syr_odd
#print axioms TaoCollatz.two_pow_val_mul_syr'
#print axioms TaoCollatz.padicValNat_two_of_odd
#print axioms TaoCollatz.oddPart_of_odd
#print axioms TaoCollatz.padicValNat_two_two_mul
#print axioms TaoCollatz.oddPart_two_mul
#print axioms TaoCollatz.col_pos
#print axioms TaoCollatz.col_iterate_pos
#print axioms TaoCollatz.col_iterate_oddPart
#print axioms TaoCollatz.col_reaches_syr
#print axioms TaoCollatz.oddPart_col_iterate
#print axioms TaoCollatz.colMin_eq_syrMin_oddPart
#print axioms TaoCollatz.valSum_zero
#print axioms TaoCollatz.valSum_succ
#print axioms TaoCollatz.pre_valVec
#print axioms TaoCollatz.fnat_valVec
#print axioms TaoCollatz.fnatSum_succ
#print axioms TaoCollatz.key_aux
#print axioms TaoCollatz.syr_iterate_key
#print axioms TaoCollatz.valSum_mono
#print axioms TaoCollatz.geom_three_le
#print axioms TaoCollatz.sum_three_pow_reflect_le
#print axioms TaoCollatz.fnat_valVec_le
#print axioms TaoCollatz.syr_descent_bound
#print axioms TaoCollatz.fnat_mod_two_of_pos
#print axioms TaoCollatz.syr_iterate_odd
#print axioms TaoCollatz.valVec_unique
#print axioms PMF.tsum_bind_mul
#print axioms PMF.tsum_map_mul
#print axioms PMF.tsum_iid_succ_mul
#print axioms PMF.tsum_iid_zero_mul
#print axioms PMF.toReal_tsum_mul_ofReal
#print axioms PMF.abs_expect_indicator_sub_le_dTV
#print axioms PMF.iid_apply_eq_prod
#print axioms TaoCollatz.tsum_ite_zero_eq_succ
#print axioms TaoCollatz.geomHalf_apply
#print axioms TaoCollatz.iid_map_castLE
#print axioms TaoCollatz.syracZ_map_cast
#print axioms TaoCollatz.pre_comp_rev
#print axioms TaoCollatz.iid_map_rev
#print axioms TaoCollatz.syracZ_eq_rev_fnat
#print axioms TaoCollatz.osc_syracZ_eq_sum_dev
#print axioms Collatz.Wave7.Tao.tao_theorem_1_3
#print axioms Collatz.Wave7.Tao.odd_prefix_bound_of_bands
#print axioms Collatz.Wave7.Tao.tao_theorem_1_3_of_band_tightness
#print axioms Collatz.Wave7.Tao.firstPass_of_valuation_sum
#print axioms Collatz.Wave7.Tao.band_timeout_le_wait_tail
#print axioms Collatz.Wave7.Transport.landingWeight_le_harmonic
#print axioms Collatz.Wave7.Transport.harmonic_landing_transport
#print axioms Collatz.Wave7.Tao.firstPass_reaches_iff
#print axioms Collatz.Wave7.Tao.band_firstPass_step
#print axioms Collatz.Wave7.Tao.band_firstPass_telescope
#print axioms Collatz.Wave7.Annulus.odd_class_coordinates
#print axioms Collatz.Wave7.Annulus.harmonic_class_discrepancy
#print axioms Collatz.Wave7.Annulus.harmonic_annulus_tv
#print axioms Collatz.Wave7.Tao.logSum_collatzMiss_le_twice
#print axioms Collatz.Wave7.Tao.tao_theorem_1_3_of_odd_tightness
#print axioms Collatz.Wave7.Passage.valuation_cylinder
#print axioms Collatz.Wave7.Stopped.logDensityRatio_of_stopped_residues
#print axioms Collatz.Wave7.Stopped.logDensityRatio_height_matched
#print axioms Collatz.Wave7.Passage.uniform_valuation_card
#print axioms Collatz.Wave7.Height.endpoint_decomposition
#print axioms Collatz.Wave7.Height.mem_bank_iff_level
#print axioms Collatz.Wave7.Height.alias_iff_missing_level
#print axioms Collatz.Wave7.Height.singleton_level_hit
#print axioms Collatz.Wave7.Height.height_matched_meeting
#print axioms Collatz.Wave7.Height.height_matched_ternary
#print axioms Collatz.Wave7.Height.low_endpoint_alias_example
#print axioms Collatz.Wave7.Height.candidate_partition
#print axioms Collatz.Wave7.Height.alias_height_tail
#print axioms Collatz.Wave7.Height.alias_height_budget
