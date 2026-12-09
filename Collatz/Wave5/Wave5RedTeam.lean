import Collatz.Wave4.DensityAndRenewal
import Collatz.Wave4.Wave4RedTeam
import Collatz.Wave4.RewritingAndTiles

namespace Collatz.Wave5.RedTeam

open Collatz.Theory
open scoped BigOperators ComplexConjugate Topology

noncomputable section

/-- Finite pushforward by the offset multiplier, valid also for nonunits. -/
def syrLawOffset (d : ℤ) (k : ℕ) (y : ZMod (3^k)) : ℝ :=
  ∑ x, if (d : ZMod (3^k)) * x = y then syrLaw k x else 0

def syrLawMinus := syrLawOffset (-1)

/-- Independent positive geometric waits for the actual modular update
`x ↦ q^a * (3*x+d)`, started at zero. -/
def offsetOrbitMean {N : ℕ} (q d : ZMod N) : ℕ → (ZMod N → ℂ) → ℂ
  | 0, f => f 0
  | n+1, f => ∑' a : ℕ, (1/2 : ℂ)^(a+1) *
      offsetOrbitMean q d n (fun y => f (q^(a+1) * (3*y+d)))

theorem offsetOrbitMean_scale {N : ℕ} (q d : ZMod N) (n : ℕ) (f : ZMod N → ℂ) :
    offsetOrbitMean q d n f = geometricOrbitMean q n (fun x => f (d*x)) := by
  induction n generalizing f with
  | zero => simp [offsetOrbitMean, geometricOrbitMean]
  | succ n ih =>
    simp only [offsetOrbitMean, geometricOrbitMean, ih]
    apply tsum_congr
    intro a
    congr 2
    funext x
    congr 1
    ring

private theorem offset_apply_test (d : ℤ) (k : ℕ) (f : ZMod (3^k) → ℂ) :
    ∑ y, (syrLawOffset d k y : ℂ) * f y = ∑ x, (syrLaw k x : ℂ) * f (d*x) := by
  classical
  simp only [syrLawOffset, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq]

/-- The pushforward integrates every test function against the offset dynamics. -/
theorem offsetOrbitMean_law (d : ℤ) (k : ℕ) (f : ZMod (3^k) → ℂ) :
    offsetOrbitMean (2 : ZMod (3^k))⁻¹ d k f = ∑ y, (syrLawOffset d k y : ℂ) * f y := by
  rw [offsetOrbitMean_scale, geometricOrbitMean_syrLaw, offset_apply_test]

/-- Exact complex covariance, before taking absolute values. -/
theorem fourier_offset (d : ℤ) (k : ℕ) (ξ : ZMod (3^k)) :
    fourierCoeff (3^k) (fun y => (syrLawOffset d k y : ℂ)) ξ =
      fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) (d*ξ) := by
  unfold fourierCoeff
  rw [offset_apply_test d k (fun y => eMod (3^k) (ξ*y))]
  simp only [mul_left_comm, mul_assoc]

theorem syrLawMinus_reflection (k : ℕ) (x : ZMod (3^k)) :
    syrLawMinus k x = syrLaw k (-x) := by
  classical
  simp [syrLawMinus, syrLawOffset, neg_eq_iff_eq_neg]

theorem fourier_minus_conjugate (k : ℕ) (ξ : ZMod (3^k)) :
    fourierCoeff (3^k) (fun x => (syrLawMinus k x : ℂ)) ξ =
      conj (fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ) := by
  rw [syrLawMinus, fourier_offset]
  simp [fourierCoeff, neg_mul, eMod_neg]

theorem norm_fourier_minus (k : ℕ) (ξ : ZMod (3^k)) :
    ‖fourierCoeff (3^k) (fun x => (syrLawMinus k x : ℂ)) ξ‖ =
      ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖ := by
  rw [fourier_minus_conjugate, Complex.norm_conj]

private theorem offset_unit (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) :
    IsUnit (d : ZMod (3^k)) := by
  cases d with
  | ofNat n => simpa using (ZMod.isUnit_iff_coprime n (3^k)).2 (hd.pow_right k)
  | negSucc n =>
    have hu := (ZMod.isUnit_iff_coprime (n+1) _).2 (hd.pow_right k)
    simpa using hu.neg

theorem offset_frequency_bijective (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) :
    Function.Bijective (fun ξ : ZMod (3^k) => (d : ZMod (3^k))*ξ) :=
  IsUnit.isUnit_iff_mulLeft_bijective.mp (offset_unit d hd k)

/-- Unit multiplication gives a bijection on *primitive* frequencies, so the
same bound works with exactly the same constants, in both directions. -/
theorem primitive_bound_offset_iff (d : ℤ) (hd : d.natAbs.Coprime 3) (k : ℕ) (B : ℝ) :
    (∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (fun x => (syrLawOffset d k x : ℂ)) ξ‖ ≤ B) ↔
    (∀ ξ : ZMod (3^k), IsUnit ξ →
      ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖ ≤ B) := by
  simp only [fourier_offset]
  obtain ⟨u, hu⟩ := offset_unit d hd k
  rw [← hu]
  constructor
  · intro h ξ hξ
    simpa using h ((↑u⁻¹ : ZMod (3^k))*ξ) (u⁻¹.isUnit.mul hξ)
  · intro h ξ hξ
    exact h _ (u.isUnit.mul hξ)

private theorem fourier_reflected_real {N : ℕ} [NeZero N]
    (μ : ZMod N → ℝ) (ξ : ZMod N) :
    fourierCoeff N (fun x => (μ (-x) : ℂ)) ξ =
      conj (fourierCoeff N (fun x => (μ x : ℂ)) ξ) := by
  simp only [fourierCoeff, map_sum]
  apply Fintype.sum_equiv (Equiv.neg _) _ _
  intro x
  simp [eMod_neg]

/-- Equal pointwise Fourier magnitudes imply equal circular autocorrelations
at every shift. This gives a rational-arithmetic test for pointwise claims. -/
theorem autocorrelation_of_norm_eq {N : ℕ} [NeZero N] (μ ν : ZMod N → ℝ)
    (h : ∀ ξ, ‖fourierCoeff N (fun x => (μ x : ℂ)) ξ‖ =
      ‖fourierCoeff N (fun x => (ν x : ℂ)) ξ‖) (t : ZMod N) :
    ∑ x, μ x * μ (x-t) = ∑ x, ν x * ν (x-t) := by
  let corr (p : ZMod N → ℝ) := zmodConv N (fun x => (p x : ℂ)) (fun x => (p (-x) : ℂ))
  have four (p : ZMod N → ℝ) (ξ : ZMod N) : fourierCoeff N (corr p) ξ =
      (‖fourierCoeff N (fun x => (p x : ℂ)) ξ‖ : ℂ)^2 := by
    dsimp only [corr]
    rw [fourier_conv, fourier_reflected_real, Complex.mul_conj']
  have eqn : corr μ t = corr ν t := by
    rw [fourier_inversion N (corr μ) t, fourier_inversion N (corr ν) t]
    simp only [four, h]
  apply Complex.ofReal_injective
  simpa [corr, zmodConv, neg_sub] using eqn

/-- Already modulo nine, d = 5 fails pointwise equality of magnitudes. The
unit action preserves the spectrum as a permutation. -/
theorem offset_five_not_pointwise :
    ¬ ∀ ξ : ZMod 9, ‖fourierCoeff 9 (fun x => (syrLawOffset 5 2 x : ℂ)) ξ‖ =
      ‖fourierCoeff 9 (fun x => (syrLaw 2 x : ℂ)) ξ‖ := by
  classical
  intro h
  have hc := autocorrelation_of_norm_eq (N := 9) (syrLawOffset 5 2) (syrLaw 2) h 1
  let q (x : ZMod 9) : ℚ := ![0, 8, 16, 0, 11, 4, 0, 2, 22] x / 63
  let r (x : ZMod 9) : ℚ := ∑ y : ZMod 9, if 5*y = x then q y else 0
  have mass (x : ZMod 9) : syrLaw 2 x = (q x : ℝ) := syrLaw_mod_nine x
  have scaled (x : ZMod 9) : syrLawOffset 5 2 x = (r x : ℝ) := by
    simp only [syrLawOffset, Int.cast_ofNat, r, Rat.cast_sum, apply_ite, Rat.cast_zero, mass]
    congr! 4
  simp only [scaled, mass, ← Rat.cast_mul, ← Rat.cast_sum] at hc
  have a : ∑ x : ZMod 9, r x * r (x-1) = 40/441 := by decide +kernel
  have b : ∑ x : ZMod 9, q x * q (x-1) = 8/147 := by decide +kernel
  have eqRat : ∑ x : ZMod 9, r x * r (x-1) = ∑ x : ZMod 9, q x * q (x-1) := by
    exact_mod_cast hc
  rw [a, b] at eqRat
  norm_num at eqRat

open Collatz.Wave1.AdversarialBarriers Collatz.Wave3.RedTeam.Basins
open Collatz.Wave4 Filter

/-- Source convention for the signed predecessor theorem: distinct positive
visitors in the half-open interval [0,X) eventually number at least c X. -/
def predecessorCountInput (f : ℕ → ℕ) : Prop := by
  classical
  exact ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ,
    ∀ X ≥ X₀, c*X ≤ (((Finset.range X).filter (· ∈ basin f a)).card : ℝ)

theorem positive_basin_of_count {f : ℕ → ℕ} (h : predecessorCountInput f)
    {a : ℕ} (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    0 < Wave3.DensityAmplification.lowerNaturalDensity (basin f a) := by
  classical
  obtain ⟨c, hc, X₀, hX⟩ := h a ha h3
  unfold Collatz.Wave3.DensityAmplification.lowerNaturalDensity
  rw [densityAt_eq_naturalDensityRatio]
  apply hc.trans_le
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (.of_forall (naturalDensityRatio_le_one (basin f a)))).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop X₀, eventually_gt_atTop 0] with X h₀ hpos
  apply (le_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < X)).2
  apply (hX X h₀).trans
  exact_mod_cast Finset.card_le_card (show
      ((Finset.range X).filter (· ∈ basin f a)) ⊆ ((Finset.Ioc 0 X).filter (· ∈ basin f a)) by
    intro n hn
    obtain ⟨hn, hb⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb.1, (Finset.mem_range.mp hn).le⟩, hb⟩)

/-- Even the complete profile of absolute values is shared with a map on
which the universal positive-start hitting statement fails. -/
theorem signed_norm_counterexample :
    (∀ k ξ, ‖fourierCoeff (3^k) (fun x => (syrLawMinus k x : ℂ)) ξ‖ =
      ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖) ∧
    ¬ (∀ n : ℕ, 0 < n → ∃ j : ℕ, minusControl^[j] n = 1) := by
  refine ⟨norm_fourier_minus, fun h => ?_⟩
  exact Set.disjoint_left.mp minus_three_disjoint.1
    (show 5 ∈ basin minusControl 1 from ⟨by decide, h 5 (by decide)⟩)
    (show 5 ∈ basin minusControl 5 from ⟨by decide, 0, rfl⟩)

/-- Scaling starts in the ordinary root basin gives a positive-density subset
of the offset-d cycle basin which never visits 1. This only uses the root
case of the plus-map predecessor input. -/
theorem scaled_nonroot_basin_positive {d : ℕ} (hd : d % 2 = 1) (hd₁ : 1 < d)
    (hroot : 0 < Wave3.DensityAmplification.lowerNaturalDensity
      (Wave3.DensityAmplification.Basin 1)) :
    0 < Wave3.DensityAmplification.lowerNaturalDensity
      (basin (plusControl 3 d) d \ basin (plusControl 3 d) 1) := by
  classical
  let A := Wave3.DensityAmplification.Basin 1
  let B := basin (plusControl 3 d) d \ basin (plusControl 3 d) 1
  have hp : 0 < d := by omega
  have mem {n : ℕ} (hn : n ∈ A) : d*n ∈ B := by
    obtain ⟨hn, j, hj⟩ := hn
    refine ⟨⟨Nat.mul_pos hp hn, j, ?_⟩, ?_⟩
    · rw [Wave4.RedTeam.Controls.scaled_offset_orbit hd, hj, mul_one]
    · rintro ⟨_, i, hi⟩
      rw [Wave4.RedTeam.Controls.scaled_offset_orbit hd] at hi
      exact (Nat.ne_of_gt hd₁) (Nat.dvd_one.mp ⟨_, hi.symm⟩)
  have count (X : ℕ) : countingFn A (X/d) ≤ countingFn B X := by
    apply Finset.card_le_card_of_injOn (d*·)
    · intro n hn
      obtain ⟨hn, ha⟩ := Finset.mem_filter.mp hn
      obtain ⟨hpos, hle⟩ := Finset.mem_Ioc.mp hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨Nat.mul_pos hp hpos, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hle⟩, mem ha⟩
    · intro n _ m _ eqn
      exact Nat.eq_of_mul_eq_mul_left hp eqn
  unfold Wave3.DensityAmplification.lowerNaturalDensity at hroot ⊢
  rw [densityAt_eq_naturalDensityRatio] at hroot ⊢
  obtain ⟨c, hc, hc'⟩ := exists_between hroot
  have bound : atTop.IsBoundedUnder (· ≥ ·) (naturalDensityRatio A) :=
    isBoundedUnder_of_eventually_ge (.of_forall (naturalDensityRatio_nonneg _))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hc' bound)
  apply lt_of_lt_of_le (show 0 < c / (2 * (d : ℝ)) by positivity)
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (.of_forall (naturalDensityRatio_le_one B))).isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop ((M+1)*d)] with X hX
  have hq := (Nat.le_div_iff_mul_le hp).2 hX
  have hX' : 0 < X := lt_of_lt_of_le (Nat.mul_pos (by omega) hp) hX
  have hq' : (0 : ℝ) < ((X/d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X/d)
  have hsource := (lt_div_iff₀ hq').1 (hM (X/d) (by omega))
  have hcounts : (countingFn A (X/d) : ℝ) ≤ countingFn B X := by exact_mod_cast count X
  have hxscale : (X : ℝ) ≤ 2 * (d : ℝ) * ((X/d : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 2*d*(X/d) by
      rw [Nat.mul_assoc]
      have hh := Nat.div_add_mod X d
      have hr := Nat.mod_lt X hp
      have bound := Nat.mul_le_mul_left d (show 1 ≤ X/d by omega)
      rw [Nat.mul_one] at bound
      omega)
  change c / (2 * (d : ℝ)) ≤ (countingFn B X : ℝ) / X
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hX')]
  calc
    c * X ≤ c * (2 * (d : ℝ) * ((X/d : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hxscale hc.le
    _ = (c * ((X/d : ℕ) : ℝ)) * (2 * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsource.le.trans hcounts) (by positivity)

abbrev SignedLaw (minus : Bool) (k : ℕ) := if minus then syrLawMinus k else syrLaw k
abbrev signedMap (minus : Bool) := if minus then minusControl else Collatz.step

theorem plus_member_iff_conjecture :
    (∀ n : ℕ, 0 < n → ∃ j : ℕ, (signedMap false)^[j] n = 1) ↔ Collatz.Conjecture := by
  have it (j n : ℕ) : (signedMap false)^[j] n = Collatz.iter j n := by
    induction j generalizing n with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, ih]; rfl
  simp only [it, Collatz.Conjecture]

/-- Any transfer uniform over the two signs, using any predicate of the
whole Fourier norm profile plus positive predecessor densities, is refuted
once the two named external analytic inputs are supplied. -/
theorem no_sign_uniform_transfer
    (P : ((k : ℕ) → ZMod (3^k) → ℝ) → Prop)
    (hFourier : P (fun k ξ => ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖))
    (hCount : predecessorCountInput minusControl) :
    ¬ (∀ s : Bool,
      P (fun k ξ => ‖fourierCoeff (3^k) (fun x => (SignedLaw s k x : ℂ)) ξ‖) →
      (∀ a : ℕ, 0 < a → ¬ 3 ∣ a → 0 < Wave3.DensityAmplification.lowerNaturalDensity (basin (signedMap s) a)) →
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, (signedMap s)^[j] n = 1) := by
  intro h
  apply signed_norm_counterexample.2
  apply h true _ (fun _ => positive_basin_of_count hCount)
  simpa only [SignedLaw, ite_true, Bool.true_eq, norm_fourier_minus] using hFourier

/-- A positive signed predecessor count at the five-cycle is enough to
exclude both upper density one and vanishing certified survivor products. -/
theorem signed_survivor_obstruction (hCount : predecessorCountInput minusControl)
    (S : CertifiedSurvivors (basin minusControl 1)) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (hc : CommonCutoffDecay S δ) :
    Wave3.DensityAmplification.upperNaturalDensity (basin minusControl 1) < 1 ∧
    ¬ Tendsto (survivalProduct δ) atTop (𝓝 0) := by
  have h5 := positive_basin_of_count hCount (a := 5) (by decide) (by decide)
  have hu := Wave3.DensityAmplification.disjoint_upper_add_lower_le_one minus_three_disjoint.1
  exact ⟨by linarith, minus_basin_blocks_survivor_decay (Or.inl rfl) h5 S δ hδ hc⟩

end

end Collatz.Wave5.RedTeam

namespace Collatz.Wave5.RedTeam.Rewriting

open Collatz.Wave2.Rewriting Collatz.Wave2.Rewriting.Digit
open Collatz.Wave4.RewritingAndTiles.Matrices Collatz.Wave4.RewritingAndTiles.Control
open Collatz.Wave3.RedTeam.Rewriting (Interpretation wordState)

private theorem contextTag {k u v} (o : Word) (h : TaggedConvert k u v) :
    TaggedConvert k (o ++ u) (o ++ v) := by
  induction o with
  | nil => exact h
  | cons d _ ih => exact .outer d ih

private theorem commandTag (c : Command) : TaggedStep (ruleIndex c) (source c) (target 2 c) := by
  cases c with
  | even w => exact .even w
  | odd w => exact .odd w
  | leadAt j o => exact .convert (contextTag o (.leading j))
  | swapAt i j o w => exact .convert (contextTag o (.swap i j w))

/-- Stored low digit first, with the leading binary one implicit. -/
def word27 : Word := [bin 1, bin 1, bin 0, bin 1]
def word890 : Word := [bin 0, bin 1, bin 0, bin 1, bin 1] ++ word27

private def findConversion (o : Word) : Word → Option Command
  | [ter j] => some (.leadAt j o)
  | ter j :: bin i :: s => some (.swapAt i j o s)
  | d :: s => findConversion (o ++ [d]) s
  | [] => none

private def instruction (w : Word) : Command :=
  (findConversion [] w).getD (match w with
    | bin i :: s => if i = 0 then .even s else .odd s
    | _ => .even [])

private def replay : Nat → Word → List Command
  | 0, _ => []
  | n+1, w => let c := instruction w; c :: replay n (target 2 c)

private def chained (v : Word) : Word → List Command → Bool
  | w, [] => w == v
  | w, c :: cs => (source c == w) && chained v (target 2 c) cs

private def trace27 := replay 130 word27

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem trace27_checked :
    value word27 = 27 ∧ value word890 = 890 ∧ chained word890 word27 trace27 = true ∧
    ∀ k : Fin 11, k.val ∈ trace27.map ruleIndex := by decide +kernel

private theorem chain_le {α : Type*} [Preorder α] (M : Word → α)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u) {w v cs}
    (h : chained v w cs = true) : M v ≤ M w := by
  induction cs generalizing w with
  | nil =>
    have eqn : w = v := by simpa [chained] using h
    exact le_of_eq (congrArg M eqn.symm)
  | cons c cs ih =>
    obtain ⟨hw, ht⟩ : source c = w ∧ chained v (target 2 c) cs = true := by simpa [chained] using h
    exact (ih ht).trans (hw ▸ weak (positive_command c))

private theorem chain_tie {α : Type*} [PartialOrder α] (M : Word → α)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u) {w v cs k}
    (h : chained v w cs = true) (back : M w ≤ M v) (occ : k ∈ cs.map ruleIndex) :
    ∃ a b, TaggedStep k a b ∧ M b = M a := by
  induction cs generalizing w with
  | nil => simp at occ
  | cons c cs ih =>
    obtain ⟨hw, ht⟩ : source c = w ∧ chained v (target 2 c) cs = true := by simpa [chained] using h
    subst w
    have down := weak (positive_command c)
    rcases List.mem_cons.mp occ with htag | later
    · subst k
      exact ⟨_, _, commandTag c, le_antisymm down (back.trans (chain_le M weak ht))⟩
    · exact ih ht (down.trans back) later

/-- A single positive trace tests all eleven relative targets in any partially ordered score. -/
theorem prefix_return_ties {α : Type*} [PartialOrder α] (M : Word → α)
    (weak : ∀ {u v}, Rewrite u v → M v ≤ M u) (back : M word27 ≤ M word890)
    (k : Fin 11) : ∃ u v, TaggedStep k.val u v ∧ M v = M u :=
  chain_tie M weak trace27_checked.2.2.1 back (trace27_checked.2.2.2 k)

/-- Every reset-color score is inflationary on binary extension. The positive trace alone
forces a tie on each rule, irrespective of multipliers, costs, colors, or dimension. -/
theorem no_reset_color_relative_rule (I : Interpretation n)
    (weak : ∀ {u v}, Rewrite u v → (wordState I v).1 ≤ (wordState I u).1) (k : Fin 11) :
    ¬ ∀ {u v}, TaggedStep k.val u v → (wordState I v).1 < (wordState I u).1 := by
  intro strict
  have grow (i : Fin 2) (w : Word) : (wordState I w).1 ≤ (wordState I (bin i :: w)).1 := by
    change _ ≤ I.mult (bin i) * (wordState I w).1 + _
    have := Nat.mul_le_mul_right (wordState I w).1 (I.positive (bin i))
    omega
  have back : (wordState I word27).1 ≤ (wordState I word890).1 :=
    (grow 1 _).trans ((grow 1 _).trans ((grow 0 _).trans ((grow 1 _).trans (grow 0 _))))
  obtain ⟨_, _, h, eqn⟩ := prefix_return_ties (fun w => (wordState I w).1) weak back k
  exact (strict h).ne eqn

private theorem outer_of_conversion_tag {k : Nat} {u v : Word} (hk : 2 ≤ k)
    (d : Digit) (h : TaggedStep k u v) : TaggedStep k (d :: u) (d :: v) := by
  cases h with
  | even => omega
  | odd => omega
  | convert c => exact .convert (.outer d c)

/-- All scalar natural quadratics, including constant or erasing binary digit maps.
This covers each of the nine conversions as a relative target, in all its contexts. -/
theorem no_scalar_quadratic_relative_conversion (A B C : Digit → ℕ) (z : ℕ)
    (k : Fin 11) (hk : 2 ≤ k.val) :
    let op (d : Digit) (x : ℕ) := A d*x^2 + B d*x + C d
    let M (w : Word) := w.foldr op z
    (∀ {u v}, Rewrite u v → M v ≤ M u) → ¬ ∀ {u v}, TaggedStep k.val u v → M v < M u := by
  intro op M weak strict
  by_cases grows : ∀ i : Fin 2, A (bin i) ≠ 0 ∨ B (bin i) ≠ 0
  · have ext (i : Fin 2) (w : Word) : M w ≤ M (bin i :: w) := by
      change M w ≤ A (bin i)*(M w)^2 + B (bin i)*M w + C (bin i)
      rcases grows i with a | b
      · have h₁ := Nat.mul_le_mul_right ((M w)^2) (Nat.one_le_iff_ne_zero.mpr a)
        have h₂ : M w ≤ (M w)^2 := by simpa [pow_two] using Nat.le_mul_self (M w)
        omega
      · have := Nat.mul_le_mul_right (M w) (Nat.one_le_iff_ne_zero.mpr b)
        omega
    have back : M word27 ≤ M word890 :=
      (ext 1 _).trans ((ext 1 _).trans ((ext 0 _).trans ((ext 1 _).trans (ext 0 _))))
    obtain ⟨_, _, h, he⟩ := prefix_return_ties M weak back k
    exact (strict h).ne he
  · push Not at grows
    obtain ⟨i, hA, hB⟩ := grows
    obtain ⟨c, _, he⟩ := List.mem_map.mp (trace27_checked.2.2.2 k)
    have st := commandTag c
    rw [he] at st
    have h := strict (outer_of_conversion_tag hk (bin i) st)
    simp [M, op, hA, hB] at h

/-- Every one of the 45 positive unit margins must be paid for on the signed 17-loop. -/
theorem signed_full_margin (M : Word → ℤ)
    (strict : ∀ {u v}, Rewrite u v → M v < M u) :
    45 ≤ (loop17.map (fun c => M (target 1 c) - M (target 2 c))).sum := by
  have h := control_margin_budget M (fun _ => 1) (fun c _ => by
    have := strict (positive_command c)
    omega)
  exact (show (45 : ℤ) = (loop17.map (fun _ => (1 : ℤ))).sum by decide) ▸ h

/-- Record the previous at most k digits at each input, plus the terminal history.
Short histories encode the initial boundary; the terminal history encodes the other boundary. -/
def localView (k : Nat) (q : Word) : Word → Word × Multiset (Word × Digit)
  | [] => (q, 0)
  | d :: w =>
    let rest := localView k ((d :: q).take k) w
    (rest.1, {(q,d)} + rest.2)

private theorem local_append (k : Nat) (q x y : Word) :
    localView k q (x ++ y) =
      let a := localView k q x
      let b := localView k a.1 y
      (b.1, a.2 + b.2) := by
  induction x generalizing q with
  | nil => simp [localView]
  | cons d x ih => simp [localView, ih]

private theorem history_end (k : Nat) (q w : Word) (hq : q.length ≤ k) :
    (localView k q w).1 = (w.reverse ++ q).take k := by
  induction w generalizing q with
  | nil => simp [localView, List.take_of_length_le hq]
  | cons d w ih =>
    have bound : ((d :: q).take k).length ≤ k := by simp
    simp only [localView, ih _ bound, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    simp [List.take_append, List.take_take]

/-- Blocks which return the same history can be exchanged without changing
the entire multiset of local observations. -/
private theorem local_commute (k : Nat) (p a b : Word)
    (ha : (localView k (localView k [] p).1 a).1 = (localView k [] p).1)
    (hb : (localView k (localView k [] p).1 b).1 = (localView k [] p).1) :
    localView k [] (p ++ (a ++ b)) = localView k [] (p ++ (b ++ a)) := by
  simp only [local_append, ha, hb]
  rw [add_comm (localView k (localView k [] p).1 a).2]

/-- Even an arbitrary nonlinear function of every bounded-width factor count
and the final history ties an actual t2 step at each width. -/
theorem bounded_view_t2_tie (k : Nat) :
    ∃ u v, TaggedStep 7 u v ∧ localView k [] u = localView k [] v := by
  let d := ter 2
  let t := bin 1
  let p := List.replicate k d
  have hp : (localView k [] p).1 = p := by simp [history_end, p]
  have ha : (localView k (localView k [] p).1 [d]).1 = (localView k [] p).1 := by
    rw [hp, history_end k p [d] (by simp [p])]
    change (d :: List.replicate k d).take k = List.replicate k d
    rw [← List.replicate_succ, List.take_replicate]
    simp
  have hb : (localView k (localView k [] p).1 (t :: p)).1 = (localView k [] p).1 := by
    rw [hp, history_end k p (t :: p) (by simp [p])]
    simp [p]
  have eqn := local_commute k p [d] (t :: p) ha hb
  have shift : p ++ [d] = d :: p := by
    change List.replicate k d ++ List.replicate 1 d = _
    rw [List.replicate_append_replicate, List.replicate_succ]
  refine ⟨p ++ d :: t :: p, p ++ t :: d :: p, .convert (contextTag p (.swap 1 2 p)), ?_⟩
  simpa [shift] using eqn

private def tileA : Word := [ter 1, ter 2, ter 1, ter 0]
private def tileB : Word := [bin 1, bin 1, bin 0, bin 0]

private def isSwap : Command → Bool
  | .swapAt .. => true
  | _ => false

private def surround (p s : Word) : Command → Command
  | .swapAt i j o w => .swapAt i j (p ++ o) (w ++ s)
  | c => c

private theorem surround_chain (p s w v : Word) (cs : List Command)
    (h : chained v w cs = true) (hs : ∀ c ∈ cs, isSwap c = true) :
    chained (p ++ v ++ s) (p ++ w ++ s) (cs.map (surround p s)) = true := by
  induction cs generalizing w with
  | nil => simpa [chained] using congrArg (fun z => p ++ z ++ s) (show w = v by simpa [chained] using h)
  | cons c cs ih =>
    obtain ⟨he, ht⟩ : source c = w ∧ chained v (target 2 c) cs = true := by simpa [chained] using h
    have ok := hs c (by simp)
    have tailOk := ih (target 2 c) ht (fun a ha => hs a (by simp [ha]))
    subst w
    cases c <;> simp [isSwap] at ok
    case swapAt i j o z =>
      simpa [chained, surround, source, target, List.append_assoc] using tailOk

private def crossing := replay 16 (tileA ++ tileB)

private theorem crossing_ok :
    chained (tileB ++ tileA) (tileA ++ tileB) crossing = true ∧ crossing.all isSwap = true ∧
    ∀ i ∈ [3,4,5,6], i ∈ crossing.map ruleIndex := by decide +kernel

private theorem collar_commutes (k : Nat) (a b p : Word) (len : k ≤ p.length)
    (comm : p ++ a = a ++ p) :
    localView k [] (p ++ (a ++ b) ++ p) = localView k [] (p ++ (b ++ a) ++ p) := by
  let q := (localView k [] p).1
  have hq : q = p.reverse.take k := by simp [q, history_end]
  have qlen : q.length ≤ k := by simp [hq]
  have same (c : Word) : (localView k [] (c ++ p)).1 = q := by
    rw [history_end k [] _ (by simp), hq]
    simp only [List.append_nil, List.reverse_append]
    apply List.take_append_of_le_length
    simpa using len
  have ha : (localView k q a).1 = q := by
    have he := same a
    rw [← comm, local_append] at he
    exact he
  have hb : (localView k q (b ++ p)).1 = q := by
    rw [history_end k q _ qlen, hq]
    simp only [List.reverse_append, List.append_assoc]
    apply List.take_append_of_le_length
    simpa using len
  have eqn := local_commute k p a (b ++ p) ha hb
  simpa only [List.append_assoc, comm] using eqn

/-- Collar the 16-swap crossing with copies of its ternary block. The collar
erases all endpoint changes to bounded-width word counts. Any function of these
counts, of arbitrary degree and sign, ties an instance of every internal tag on
the crossing when weakly decreasing on the positive system. -/
theorem bounded_view_crossing_ties {α : Type*} [PartialOrder α] (k : Nat)
    (f : Word × Multiset (Word × Digit) → α)
    (weak : ∀ {u v}, Rewrite u v → f (localView k [] v) ≤ f (localView k [] u))
    (i : Nat) (hi : i ∈ [3,4,5,6]) :
    ∃ u v, TaggedStep i u v ∧ f (localView k [] v) = f (localView k [] u) := by
  let p := (List.replicate k tileA).flatten
  have len : k ≤ p.length := by
    change k ≤ ((List.replicate k tileA).flatten).length
    clear weak p
    induction k with
    | zero => decide
    | succ j ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append]
      change j+1 ≤ 4+_
      omega
  have comm : p ++ tileA = tileA ++ p := by
    change (List.replicate k tileA).flatten ++ tileA = tileA ++ (List.replicate k tileA).flatten
    clear weak len p
    induction k with
    | zero => simp
    | succ j ih => simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]; rw [ih]
  have eqn := collar_commutes k tileA tileB p len comm
  have hroute := surround_chain p p _ _ crossing crossing_ok.1 (List.all_eq_true.mp crossing_ok.2.1)
  have occurs : i ∈ (crossing.map (surround p p)).map ruleIndex := by
    rw [List.map_map]
    have labels (c : Command) : (ruleIndex ∘ surround p p) c = ruleIndex c := by cases c <;> rfl
    simpa only [show ruleIndex ∘ surround p p = ruleIndex from funext labels]
      using crossing_ok.2.2 i hi
  exact chain_tie (fun w => f (localView k [] w)) weak hroute (le_of_eq (congrArg f eqn)) occurs

end Collatz.Wave5.RedTeam.Rewriting

namespace Collatz.Wave5.RedTeam.Circuits

/-- One starting shadow propagates through every overlapping subwindow of a common
positive affine itinerary, with the same one-sided relative tolerance at every node. -/
theorem synchronous_relative_caps (N : ℕ) (a c x g : ℕ → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (ha : ∀ j < N, 0 ≤ a j) (hc : ∀ j < N, 0 ≤ c j)
    (hx : ∀ j < N, x (j+1) = a j * x j + c j)
    (hg : ∀ j < N, g (j+1) = a j * g j + c j)
    (h₀ : (1-ε) * g 0 ≤ x 0 ∧ x 0 ≤ g 0) :
    ∀ j ≤ N, (1-ε) * g j ≤ x j ∧ x j ≤ g j := by
  intro j
  induction j with
  | zero => exact fun _ => h₀
  | succ j ih =>
    intro hj
    have h := Nat.lt_of_succ_le hj
    obtain ⟨lo, hi⟩ := ih (by omega)
    rw [hx j h, hg j h]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left lo (ha j h), mul_nonneg hε (hc j h)],
      add_le_add (mul_le_mul_of_nonneg_left hi (ha j h)) le_rfl⟩

end Collatz.Wave5.RedTeam.Circuits

namespace Collatz.Wave5.RedTeam.Tiles

open Collatz.Wave1.AdelicSpectral

def sevenSeed : Nat := 278598949942534787244281217916627928376

def sevenRuns : List (List Nat) :=
  [[3,2,4,1,2,2,4], [1,2,3,2,3,3,4], [3,2,4,4,2,2,1], [3,1,4,1,1,4,4],
   [3,4,1,4,1,3,2], [4,3,1,4,1,1,4], [4,1,3,3,2,1,4]]

def parityTile (runs : List Nat) : List Bool :=
  [false,false,false] ++ ((runs.map (fun n => List.replicate n true)).intersperse [false]).flatten

/-- Wave 2D's two alphabet classes together: seven bounded one-runs,
18 odd steps and no period-at-most-five fifth power up to the next marker. -/
def eligible (runs : List Nat) : Bool :=
  let w := parityTile runs ++ [false,false]
  runs.length == 7 && runs.sum == 18 && runs.all (fun n => decide (1 ≤ n ∧ n ≤ 4)) &&
    (List.range 5).all fun j =>
      let p := j+1
      (List.range (w.length+1-5*p)).all fun i =>
        (List.replicate 5 (((w.drop i).take p))).flatten != (w.drop i).take (5*p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Direct kernel replay on the original shortcut inputs and the exact alphabet test. -/
theorem seven_tile_replay :
    2^104 < sevenSeed ∧ sevenSeed < 2^128 ∧ sevenRuns.all eligible = true ∧
    (List.range 7).map (fun j => (List.range 27).map
      (fun i => bit i (trajectory (27*j) sevenSeed))) = sevenRuns.map parityTile ∧
    trajectory 189 sevenSeed = 465145034756577541771949628917009834704661 ∧
    trajectory 189 sevenSeed % 8 ≠ 0 ∧ Collatz.iter 1255 sevenSeed = 1 := by decide +kernel

end Collatz.Wave5.RedTeam.Tiles

#print axioms Collatz.Wave5.RedTeam.offsetOrbitMean_scale
#print axioms Collatz.Wave5.RedTeam.offsetOrbitMean_law
#print axioms Collatz.Wave5.RedTeam.fourier_offset
#print axioms Collatz.Wave5.RedTeam.syrLawMinus_reflection
#print axioms Collatz.Wave5.RedTeam.fourier_minus_conjugate
#print axioms Collatz.Wave5.RedTeam.norm_fourier_minus
#print axioms Collatz.Wave5.RedTeam.offset_frequency_bijective
#print axioms Collatz.Wave5.RedTeam.primitive_bound_offset_iff
#print axioms Collatz.Wave5.RedTeam.autocorrelation_of_norm_eq
#print axioms Collatz.Wave5.RedTeam.offset_five_not_pointwise
#print axioms Collatz.Wave5.RedTeam.positive_basin_of_count
#print axioms Collatz.Wave5.RedTeam.signed_norm_counterexample
#print axioms Collatz.Wave5.RedTeam.scaled_nonroot_basin_positive
#print axioms Collatz.Wave5.RedTeam.plus_member_iff_conjecture
#print axioms Collatz.Wave5.RedTeam.no_sign_uniform_transfer
#print axioms Collatz.Wave5.RedTeam.signed_survivor_obstruction

#print axioms Collatz.Wave5.RedTeam.Rewriting.prefix_return_ties
#print axioms Collatz.Wave5.RedTeam.Rewriting.no_reset_color_relative_rule
#print axioms Collatz.Wave5.RedTeam.Rewriting.no_scalar_quadratic_relative_conversion
#print axioms Collatz.Wave5.RedTeam.Rewriting.signed_full_margin

#print axioms Collatz.Wave5.RedTeam.Rewriting.bounded_view_t2_tie

#print axioms Collatz.Wave5.RedTeam.Rewriting.bounded_view_crossing_ties

#print axioms Collatz.Wave5.RedTeam.Tiles.seven_tile_replay

#print axioms Collatz.Wave5.RedTeam.Circuits.synchronous_relative_caps
