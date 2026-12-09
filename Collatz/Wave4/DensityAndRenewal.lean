import Collatz.Wave1.AdelicSpectral
import Collatz.Wave3.DensityAmplification
import Collatz.Wave3.Wave3RedTeam
import Collatz.Theory.FourierAndRenewal
import Collatz.Theory.KrasikovLagariasAndDensity

/-!
# Nested certified survivors and the Syracuse renewal law

A vanishing product of conditional survival bounds yields upper natural density one
and, under Mazur's predecessor hypothesis, the raw Collatz conjecture. For the
independent Syracuse law, this module controls centered renewal phases, reduces
Fourier decay to a white-visit count, and bounds primitive coefficients by 3/7
at every conductor exponent at least two.
-/

namespace Collatz.Wave4

noncomputable section

/-! ## Common-cutoff survivor bounds -/

section Density

open Filter Wave3.DensityAmplification
open scoped BigOperators Topology

/-- Stage zero contains all positive starts through the cutoff. Removing a start
requires a certificate of membership in the target set. -/
structure CertifiedSurvivors (A : Set ℕ) where
  stage : ℕ → ℕ → Finset ℕ
  initial : ∀ X, stage 0 X = Finset.Ioc 0 X
  nested : ∀ j X, stage (j+1) X ⊆ stage j X
  certified : ∀ j X n, n ∈ stage j X → n ∉ stage (j+1) X → n ∈ A

/-- Direct raw-path stages. At depth `j+1` the horizon is `(j+1) * steps X`.
Stage zero keeps every start, including 1. -/
def rawTimeSurvivors (steps : ℕ → ℕ) : CertifiedSurvivors (Basin 1) := by
  classical
  let stage : ℕ → ℕ → Finset ℕ
    | 0, X => Finset.Ioc 0 X
    | j+1, X => (Finset.Ioc 0 X).filter (fun n => ∀ t ≤ (j+1)*steps X, iter t n ≠ 1)
  refine ⟨stage, fun _ => rfl, ?_, ?_⟩
  · rintro (_|j) X n hn
    · exact (Finset.mem_filter.mp hn).1
    · obtain ⟨hx,h⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hx, fun t ht =>
        h t (ht.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))⟩
  · intro j X n hn h
    have hx : n ∈ Finset.Ioc 0 X := by
      cases j with
      | zero => exact hn
      | succ j => exact (Finset.mem_filter.mp hn).1
    refine ⟨(Finset.mem_Ioc.mp hx).1, ?_⟩
    by_contra! hall
    exact h (Finset.mem_filter.mpr ⟨hx, fun t _ => hall t⟩)

/-- Each finite collection of rate bounds holds at the same arbitrarily large cutoffs. -/
def CommonCutoffDecay {A : Set ℕ} (S : CertifiedSurvivors A) (δ : ℕ → ℝ) : Prop :=
  ∀ r, ∃ᶠ X : ℕ in atTop, ∀ j < r,
    ((S.stage (j+1) X).card : ℝ) ≤ (1 - δ j) * (S.stage j X).card

def survivalProduct (δ : ℕ → ℝ) (r : ℕ) : ℝ := ∏ j ∈ Finset.range r, (1 - δ j)

/-- Diverging cumulative conditional hit rates force the survival product to zero,
even when every individual rate tends to zero. -/
theorem survivalProduct_tendsto_zero_of_sum (δ : ℕ → ℝ) (hδ : ∀ j, δ j ≤ 1)
    (hs : Tendsto (fun r => ∑ j ∈ Finset.range r, δ j) atTop atTop) :
    Tendsto (survivalProduct δ) atTop (𝓝 0) := by
  have hnonneg r : 0 ≤ survivalProduct δ r :=
    Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hδ j)
  apply squeeze_zero hnonneg (g := fun r => Real.exp (-(∑ j ∈ Finset.range r, δ j)))
  · intro r
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (hδ j))
      (fun j _ => Real.one_sub_le_exp_neg (δ j))
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)

/-- Rates `1/(j+2)` tend to zero but leave exactly `1/(r+1)` after r stages. -/
theorem survivalProduct_harmonic (r : ℕ) :
    survivalProduct (fun j => 1 / ((j : ℝ) + 2)) r = 1 / ((r : ℝ) + 1) := by
  induction r with
  | zero => simp [survivalProduct]
  | succ r ih =>
    unfold survivalProduct at ih ⊢
    rw [Finset.prod_range_succ, ih, Nat.cast_succ]
    field_simp
    ring

/-- The Wave 3A and T3 count conventions agree at every cutoff, including zero. -/
theorem densityAt_eq_naturalDensityRatio (A : Set ℕ) :
    densityAt A = Theory.naturalDensityRatio A := by
  classical
  funext X
  unfold densityAt Theory.naturalDensityRatio Theory.countingFn
  congr 2
  refine Finset.card_bij' (fun i _ => i+1) (fun n _ => n-1) ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    rintro i ⟨hi, ha⟩
    exact ⟨⟨by omega, by omega⟩, ha⟩
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    rintro n ⟨⟨hn,hx⟩, ha⟩
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hn] using ha⟩
  · simp
  · intro n hn
    exact Nat.sub_add_cancel (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1

private theorem uncertified_survives {A : Set ℕ} (S : CertifiedSurvivors A)
    {n X : ℕ} (hn : n ∈ Finset.Ioc 0 X) (ha : n ∉ A) (r : ℕ) : n ∈ S.stage r X := by
  induction r with
  | zero => rwa [S.initial]
  | succ r ih =>
    by_contra h
    exact ha (S.certified r X n ih h)

/-- Multiplication of the conditional bounds takes place at a single cutoff. -/
theorem survivor_count_bound {A : Set ℕ} (S : CertifiedSurvivors A) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (r X : ℕ)
    (hr : ∀ j < r, ((S.stage (j+1) X).card : ℝ) ≤ (1 - δ j) * (S.stage j X).card) :
    ((S.stage r X).card : ℝ) ≤ survivalProduct δ r * X := by
  induction r with
  | zero => simp [S.initial, survivalProduct]
  | succ r ih =>
    calc
      _ ≤ (1 - δ r) * (S.stage r X).card := hr r (Nat.lt_succ_self _)
      _ ≤ (1 - δ r) * (survivalProduct δ r * X) :=
        mul_le_mul_of_nonneg_left (ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))) (sub_nonneg.mpr (hδ r))
      _ = _ := by simp [survivalProduct, Finset.prod_range_succ]; ring

/-- Each finite product bounds the upper-density deficit, before taking any limit in depth. -/
theorem survivor_decay_density_bound {A : Set ℕ} (S : CertifiedSurvivors A) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (h : CommonCutoffDecay S δ) (r : ℕ) :
    1 - survivalProduct δ r ≤ upperNaturalDensity A := by
  classical
  rw [upperNaturalDensity, densityAt_eq_naturalDensityRatio]
  apply le_limsup_of_frequently_le _
    (isBoundedUnder_of_eventually_le (.of_forall (Theory.naturalDensityRatio_le_one A)))
  apply ((h r).and_eventually (eventually_gt_atTop 0)).mono
  rintro X ⟨hr,hX⟩
  have hcard : Theory.countingFn Aᶜ X ≤ (S.stage r X).card := by
    unfold Theory.countingFn
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Set.mem_compl_iff] at hn
    exact uncertified_survives S hn.1 hn.2 r
  have hsum : (Theory.countingFn A X : ℝ) + Theory.countingFn Aᶜ X = X := by
    exact_mod_cast Theory.countingFn_add_compl A X
  have bound := (show (Theory.countingFn Aᶜ X : ℝ) ≤ _ by exact_mod_cast hcard).trans
    (survivor_count_bound S δ hδ r X hr)
  unfold Theory.naturalDensityRatio
  rw [le_div_iff₀ (by exact_mod_cast hX)]
  linarith

theorem survivor_decay_upperDensity_one {A : Set ℕ} (S : CertifiedSurvivors A) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (h : CommonCutoffDecay S δ)
    (hz : Tendsto (survivalProduct δ) atTop (𝓝 0)) : upperNaturalDensity A = 1 := by
  apply le_antisymm
  · rw [upperNaturalDensity, densityAt_eq_naturalDensityRatio]
    exact Theory.upperNaturalDensity_le_one A
  · have H := le_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).sub hz)
      (.of_forall (survivor_decay_density_bound S δ hδ h))
    simpa using H

/-- Mazur's predecessor input and conditional survival-product decay suffice for the raw conjecture. -/
theorem survivor_decay_implies_conjecture (hM : HasPositiveLowerDensityPredecessors)
    (S : CertifiedSurvivors (Basin 1)) (δ : ℕ → ℝ) (hδ : ∀ j, δ j ≤ 1)
    (h : CommonCutoffDecay S δ) (hz : Tendsto (survivalProduct δ) atTop (𝓝 0)) : Conjecture :=
  (mazur_reduction_conjecture_iff_upperDensity_one hM).mpr (survivor_decay_upperDensity_one S δ hδ h hz)

theorem constant_survivor_decay_implies_conjecture (hM : HasPositiveLowerDensityPredecessors)
    (S : CertifiedSurvivors (Basin 1)) {δ : ℝ} (hpos : 0 < δ) (hlt : δ < 1)
    (h : CommonCutoffDecay S (fun _ => δ)) : Conjecture := by
  apply survivor_decay_implies_conjecture hM S (fun _ => δ) (fun _ => hlt.le) h
  rw [show survivalProduct (fun _ => δ) = (fun r : ℕ => (1 - δ)^r) by
    funext r; simp [survivalProduct]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hlt.le) (by linarith)

/-- Every finite survival product dominates the lower density of any disjoint set. -/
theorem disjoint_basin_le_survival_product {A B : Set ℕ} (hab : Disjoint A B)
    (S : CertifiedSurvivors A) (δ : ℕ → ℝ) (hδ : ∀ j, δ j ≤ 1) (h : CommonCutoffDecay S δ)
    (r : ℕ) : lowerNaturalDensity B ≤ survivalProduct δ r := by
  linarith [disjoint_upper_add_lower_le_one hab, survivor_decay_density_bound S δ hδ h r]

theorem disjoint_basin_blocks_survivor_decay {A B : Set ℕ} (hab : Disjoint A B)
    (hb : 0 < lowerNaturalDensity B) (S : CertifiedSurvivors A) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (h : CommonCutoffDecay S δ) :
    ¬ Tendsto (survivalProduct δ) atTop (𝓝 0) := by
  intro hz
  exact hb.not_ge (ge_of_tendsto hz (.of_forall (disjoint_basin_le_survival_product hab S δ hδ h)))

open Wave3.RedTeam.Basins Wave1.AdversarialBarriers in
/-- Either certified minus-cycle disjointness gives the control obstruction,
once that cycle basin has positive lower density. -/
theorem minus_basin_blocks_survivor_decay {a : ℕ} (ha : a = 5 ∨ a = 17)
    (hb : 0 < lowerNaturalDensity (basin minusControl a))
    (S : CertifiedSurvivors (basin minusControl 1)) (δ : ℕ → ℝ)
    (hδ : ∀ j, δ j ≤ 1) (h : CommonCutoffDecay S δ) :
    ¬ Tendsto (survivalProduct δ) atTop (𝓝 0) := by
  apply disjoint_basin_blocks_survivor_decay _ hb S δ hδ h
  rcases ha with rfl | rfl
  · exact minus_three_disjoint.1
  · exact minus_three_disjoint.2.1

end Density

/-! ## A parity obstruction for short raw hitting times -/

section RawTime

open Wave1.AdelicSpectral

private theorem raw_time_add (i j n : ℕ) : iter (i+j) n = iter j (iter i n) := by
  induction i generalizing n with
  | zero => simp [iter]
  | succ i ih => simpa [Nat.succ_add, iter] using ih (step n)

private theorem start_le_scaled_endpoint (t n : ℕ) : n ≤ 2^t * iter t n := by
  induction t generalizing n with
  | zero => simp [iter]
  | succ t ih =>
    have hs : n ≤ 2 * step n := by unfold step; split <;> omega
    calc
      n ≤ 2 * step n := hs
      _ ≤ 2 * (2^t * iter t (step n)) := Nat.mul_le_mul_left _ (ih (step n))
      _ = _ := by simp [iter, pow_succ]; ring

/-- A raw hit by time `T` is expensive in a parity cylinder with many odd steps.
The first alternative covers hits before the compressed prefix ends. -/
theorem fast_raw_hit_parity_obstruction (n L T : ℕ) (hit : ∃ t ≤ T, iter t n = 1) :
    3^(oddCount L n) * n ≤ 4*2^L ∨ n * 6^(oddCount L n) ≤ 2^T := by
  let a := oddCount L n
  have hlo : 3^a * n ≤ 2^L * trajectory L n := by rw [affine_numerator]; exact Nat.le_add_right _ _
  obtain ⟨t, ht, h₁⟩ := hit
  by_cases hs : t ≤ L+a
  · left
    have stay (i x : ℕ) (hx : x = 1 ∨ x = 2 ∨ x = 4) : iter i x ≤ 4 := by
      induction i generalizing x with
      | zero => change x ≤ 4; omega
      | succ i ih =>
        apply ih (step x)
        rcases hx with rfl | rfl | rfl <;> decide
    have he := trajectory_eq_iter L n
    change trajectory L n = iter (L+a) n at he
    rw [show L+a = t+(L+a-t) by omega, raw_time_add, h₁] at he
    exact hlo.trans (by rw [he, mul_comm 4]; gcongr; exact stay _ _ (Or.inl rfl))
  · right
    let d := t - (L+a)
    have he : L+a+d = t := by dsimp [d]; omega
    have hh : iter d (trajectory L n) = 1 := by
      rw [trajectory_eq_iter, ← raw_time_add]
      exact he ▸ h₁
    have hy := start_le_scaled_endpoint d (trajectory L n)
    rw [hh, mul_one] at hy
    calc
      n * 6^a = (3^a * n) * 2^a := by rw [show (6:ℕ) = 3*2 by decide, mul_pow]; ring
      _ ≤ (2^L * 2^d) * 2^a := Nat.mul_le_mul_right _ (hlo.trans (Nat.mul_le_mul_left _ hy))
      _ = 2^t := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2^T := Nat.pow_le_pow_right (by decide) ht

end RawTime

/-! ## The renewal lattice and centered phases -/

section RenewalGeometry

open Collatz.Theory

/-- Zero-based pair index and total waiting time, at terminal precision `3^k`. -/
def renewalFrequency (k j B : ℕ) (ξ : ZMod (3^k)) : ZMod (3^k) :=
  9^j * ((2 : ZMod (3^k))⁻¹)^B * ξ

/-- The phase tested by the pair split at total three. The factor two is essential. -/
def phaseDistance {N : ℕ} [NeZero N] (z : ZMod N) : ℝ :=
  integerDistance (2 * ((z.val : ℝ) / N))

theorem renewal_frequency_step (k j B b : ℕ) (ξ : ZMod (3^k)) :
    renewalFrequency k (j+1) (B+b) ξ =
      renewalFrequency k j B ξ * 9 * ((2 : ZMod (3^k))⁻¹)^b := by
  simp only [renewalFrequency, pow_succ, pow_add]
  ring

/-- At the head, the phase uses this pair's wait, while the tail sees its factor nine. -/
theorem pairDistanceSum_transport (k j B s : ℕ) (ss : List ℕ) (ξ : ZMod (3^k)) :
    pairDistanceSum (2 : ZMod (3^k))⁻¹ (s :: ss) (renewalFrequency k j B ξ) =
      (if s = 1 then phaseDistance (renewalFrequency k j (B+(s+2)) ξ)^2 else 0) +
      pairDistanceSum (2 : ZMod (3^k))⁻¹ ss (renewalFrequency k (j+1) (B+(s+2)) ξ) := by
  have h : renewalFrequency k j (B+(s+2)) ξ =
      renewalFrequency k j B ξ * ((2 : ZMod (3^k))⁻¹)^(s+2) := by
    simp only [renewalFrequency, pow_add]
    ring
  rw [pairDistanceSum, renewal_frequency_step, h]
  simp only [phaseDistance, mul_right_comm (renewalFrequency k j B ξ) 9]

private theorem two_inv_identity (k : ℕ) : (2 : ZMod (3^k)) * 2⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right _)

theorem renewal_frequency_cross_mul (k j B a b : ℕ) (ξ : ZMod (3^k)) :
    (2 : ZMod (3^k))^b * renewalFrequency k (j+a) (B+b) ξ =
      9^a * renewalFrequency k j B ξ := by
  have h : (2 : ZMod (3^k))^b * (2⁻¹)^b = 1 := by
    rw [← mul_pow, two_inv_identity, one_pow]
  simp only [renewalFrequency, pow_add]
  linear_combination (9^j * 9^a * ((2 : ZMod (3^k))⁻¹)^B * ξ) * h

/-- The centered integer representing `2*z` modulo `N`. -/
def phaseNumerator {N : ℕ} [NeZero N] (z : ZMod N) : ℤ :=
  2 * (z.val : ℤ) - (N : ℤ) * round (2 * ((z.val : ℝ) / N))

theorem phaseNumerator_cast {N : ℕ} [NeZero N] (z : ZMod N) :
    (phaseNumerator z : ZMod N) = 2*z := by
  simp [phaseNumerator]

theorem abs_phaseNumerator {N : ℕ} [NeZero N] (z : ZMod N) :
    |(phaseNumerator z : ℝ)| = N * phaseDistance z := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he : (phaseNumerator z : ℝ) =
      N * (2 * ((z.val : ℝ) / N) - round (2 * ((z.val : ℝ) / N))) := by
    simp only [phaseNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    field_simp
  rw [he, abs_mul, abs_of_nonneg hN.le]
  rfl

private theorem phaseNumerator_min {N : ℕ} [NeZero N] {z : ZMod N}
    {u : ℤ} (hu : (u : ZMod N) = 2*z) : |(phaseNumerator z : ℝ)| ≤ |(u : ℝ)| := by
  have hz : (u : ZMod N) = ((2 * (z.val : ℤ) : ℤ) : ZMod N) := by simpa using hu
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have ht' : 2 * (z.val : ℝ) - u = N * (t : ℝ) := by exact_mod_cast ht
  have he : (N : ℝ) * (2 * ((z.val : ℝ) / N) - t) = u := by
    field_simp
    linarith
  rw [abs_phaseNumerator]
  calc
    _ ≤ N * |2 * ((z.val : ℝ) / N) - t| :=
      mul_le_mul_of_nonneg_left (integerDistance_le _ t) hN.le
    _ = _ := by simpa only [abs_mul, abs_of_pos hN] using congrArg abs he

private theorem lift_small_congruence {N : ℕ} (u v : ℤ)
    (hc : (u : ZMod N) = v) (hs : |(v : ℝ) - u| < N) : u = v := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  have hs' : |v-u| < (N : ℤ) := by exact_mod_cast hs
  have he := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg (v-u)) hs' ((dvd_abs _ _).mpr hd)
  exact (sub_eq_zero.mp (abs_eq_zero.mp he)).symm

/-- Two nearby black lattice points obey an integer equation whenever the potential
wrap is shorter than one period. The offsets can skip multiple pairs. -/
theorem bad_phase_cross_mul (k j B a b : ℕ) (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : ((2:ℝ)^b + 9^a)*ε < 1)
    (h₀ : phaseDistance (renewalFrequency k j B ξ) ≤ ε)
    (h₁ : phaseDistance (renewalFrequency k (j+a) (B+b) ξ) ≤ ε) :
    (2:ℤ)^b * phaseNumerator (renewalFrequency k (j+a) (B+b) ξ) =
      9^a * phaseNumerator (renewalFrequency k j B ξ) := by
  let z := renewalFrequency k j B ξ
  let w := renewalFrequency k (j+a) (B+b) ξ
  change (2:ℤ)^b * phaseNumerator w = 9^a * phaseNumerator z
  apply lift_small_congruence (N := 3^k)
  · push_cast
    rw [phaseNumerator_cast, phaseNumerator_cast]
    linear_combination 2 * renewal_frequency_cross_mul k j B a b ξ
  · push_cast
    calc
      _ ≤ |(9:ℝ)^a * (phaseNumerator z : ℝ)| + |(2:ℝ)^b * (phaseNumerator w : ℝ)| :=
        abs_sub _ _
      _ = 9^a * ((3:ℝ)^k * phaseDistance z) + 2^b * ((3:ℝ)^k * phaseDistance w) := by
        simp only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 9^a),
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^b), abs_phaseNumerator, Nat.cast_pow,
          Nat.cast_ofNat]
      _ ≤ 9^a * ((3:ℝ)^k * ε) + 2^b * ((3:ℝ)^k * ε) := by gcongr
      _ = (3:ℝ)^k * ((2^b+9^a)*ε) := by ring
      _ < (3:ℝ)^k := by simpa using mul_lt_mul_of_pos_left hε (by positivity : (0:ℝ) < 3^k)

/-- For a total-three transition, simultaneous bad phases force the lifts to be
`8t,9t`; in particular the first lift must be divisible by eight. -/
theorem bad_phase_escape_step (k j B : ℕ) (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : 17*ε < 1)
    (h₀ : phaseDistance (renewalFrequency k j B ξ) ≤ ε)
    (h₁ : phaseDistance (renewalFrequency k (j+1) (B+3) ξ) ≤ ε) :
    ∃ t : ℤ, phaseNumerator (renewalFrequency k j B ξ) = 8*t ∧
      phaseNumerator (renewalFrequency k (j+1) (B+3) ξ) = 9*t ∧
      9 * |(t : ℝ)| ≤ (3:ℝ)^k * ε := by
  have he := bad_phase_cross_mul k j B 1 3 ξ (by norm_num; linarith) h₀ h₁
  norm_num at he
  let t := phaseNumerator (renewalFrequency k (j+1) (B+3) ξ) -
    phaseNumerator (renewalFrequency k j B ξ)
  have hA : phaseNumerator (renewalFrequency k j B ξ) = 8*t := by dsimp [t]; omega
  have hB : phaseNumerator (renewalFrequency k (j+1) (B+3) ξ) = 9*t := by dsimp [t]; omega
  refine ⟨t, hA, hB, ?_⟩
  have h := abs_phaseNumerator (renewalFrequency k (j+1) (B+3) ξ)
  rw [hB] at h
  push_cast at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9)] at h
  rw [h]
  gcongr

/-- Positive horizontal and downward displacements act by the integer multiplier
`9^a * 2^c` (Tao's equation (7.12) on the renewal domain). -/
theorem renewal_frequency_triangle (k j B a c : ℕ) (ξ : ZMod (3^k)) :
    renewalFrequency k (j+a) B ξ =
      (9^a * 2^c) * renewalFrequency k j (B+c) ξ := by
  have h : (2 : ZMod (3^k))^c * (2⁻¹)^c = 1 := by
    rw [← mul_pow, two_inv_identity, one_pow]
  simp only [renewalFrequency, pow_add]
  linear_combination -(9^j * 9^a * ((2 : ZMod (3^k))⁻¹)^B * ξ) * h

/-- Inside the first half-period there is no wrap. The sublevel region in
this cone is therefore exactly the exponential (log-triangular) sublevel set. -/
theorem triangle_phase_exact (k j B a c : ℕ) (ξ : ZMod (3^k))
    (hh : (9^a * 2^c : ℝ) * phaseDistance (renewalFrequency k j (B+c) ξ) < 1/2) :
    phaseDistance (renewalFrequency k (j+a) B ξ) =
      (9^a * 2^c : ℝ) * phaseDistance (renewalFrequency k j (B+c) ξ) := by
  let z := renewalFrequency k j (B+c) ξ
  let w := renewalFrequency k (j+a) B ξ
  let u : ℤ := (9^a * 2^c) * phaseNumerator z
  have hu : (u : ZMod (3^k)) = 2*w := by
    dsimp [u, z, w]
    push_cast
    rw [phaseNumerator_cast, renewal_frequency_triangle k j B a c ξ]
    ring
  have hsize : |(u : ℝ)| = (3:ℝ)^k * ((9^a*2^c) * phaseDistance z) := by
    dsimp [u]
    push_cast
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^a * 2^c), abs_phaseNumerator]
    push_cast
    ring
  have hlt : |(u:ℝ)| < (3:ℝ)^k * (1/2) := by
    rw [hsize]
    exact mul_lt_mul_of_pos_left hh (by positivity)
  have he : u = phaseNumerator w := by
    apply lift_small_congruence (N := 3^k)
    · rw [hu, phaseNumerator_cast]
    · push_cast
      have hmin := phaseNumerator_min hu
      have htri := abs_sub ((phaseNumerator w : ℤ) : ℝ) (u : ℝ)
      linarith
  rw [he, abs_phaseNumerator] at hsize
  push_cast at hsize
  exact mul_left_cancel₀ (by positivity : (3:ℝ)^k ≠ 0) hsize

/-- Sharp if-and-only-if for a bad total-three step. The arithmetic constraint and
real window on the first centered lift suffice, including at the endpoints. -/
theorem bad_phase_escape_step_iff (k j B : ℕ) (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : 17*ε < 1) :
    (phaseDistance (renewalFrequency k j B ξ) ≤ ε ∧
      phaseDistance (renewalFrequency k (j+1) (B+3) ξ) ≤ ε) ↔
      ∃ t : ℤ, phaseNumerator (renewalFrequency k j B ξ) = 8*t ∧
        9 * |(t : ℝ)| ≤ (3:ℝ)^k * ε := by
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨t, ht, _, hwin⟩ := bad_phase_escape_step k j B ξ hε h₀ h₁
    exact ⟨t, ht, hwin⟩
  · rintro ⟨t, ht, hwin⟩
    let z := renewalFrequency k j B ξ
    let w := renewalFrequency k (j+1) (B+3) ξ
    have h₈ : IsUnit (8 : ZMod (3^k)) := (ZMod.isUnit_iff_coprime 8 _).mpr
      ((show Nat.Coprime 8 3 by decide).pow_right k)
    have hc := phaseNumerator_cast z
    change phaseNumerator z = 8*t at ht
    rw [ht] at hc
    push_cast at hc
    have hw := renewal_frequency_cross_mul k j B 1 3 ξ
    change (2:ZMod (3^k))^3 * w = 9^1 * z at hw
    norm_num at hw
    have hrep : ((9*t : ℤ) : ZMod (3^k)) = 2*w := by
      push_cast
      apply h₈.mul_left_cancel
      linear_combination 9 * hc - 2 * hw
    have ha := abs_phaseNumerator z
    rw [ht] at ha
    push_cast at ha
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at ha
    have hb := phaseNumerator_min hrep
    rw [abs_phaseNumerator] at hb
    push_cast at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)] at hb
    constructor <;> apply (le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^k))
    · change (3:ℝ)^k * phaseDistance z ≤ _
      linarith [abs_nonneg (t:ℝ)]
    · exact hb.trans hwin

/-- At zero-based index `j` a primitive phase has denominator `3^(k-2*j)`.
In particular black points cannot reach the terminal strip at any threshold
below this reciprocal. -/
theorem primitive_phase_floor (k j B : ℕ) (ξ : ZMod (3^k)) (hξ : IsUnit ξ)
    (hj : 2*j < k) :
    (9:ℝ)^j / 3^k ≤ phaseDistance (renewalFrequency k j B ξ) := by
  let z := renewalFrequency k j B ξ
  let u : ZMod (3^k) := 2 * ((2 : ZMod (3^k))⁻¹)^B * ξ
  have hd : 9^j = 3^(2*j) := by rw [pow_mul]; rfl
  have hdvd : 9^j ∣ 3^k := hd ▸ pow_dvd_pow 3 hj.le
  have hlt : 9^j < 3^k := hd ▸ Nat.pow_lt_pow_right (by decide) hj
  have hq : IsUnit ((2 : ZMod (3^k))⁻¹) := isUnit_iff_exists_inv.mpr
    ⟨2, by rw [mul_comm, two_inv_identity]⟩
  have hu : IsUnit u := ((isUnit_iff_exists_inv.mpr ⟨_, two_inv_identity k⟩).mul (hq.pow B)).mul hξ
  have hc : (phaseNumerator z : ZMod (3^k)) = (9^j : ℕ) * u := by
    rw [phaseNumerator_cast]
    dsimp [z, renewalFrequency, u]
    push_cast
    ring
  have hn : phaseNumerator z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hc
    have hz := hu.mul_left_eq_zero.mp hc.symm
    have hdiv := (ZMod.natCast_eq_zero_iff (9^j) (3^k)).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) hlt) hdiv
  have hc' : (phaseNumerator z : ZMod (3^k)) = (((9^j : ℕ) * (u.val : ℤ) : ℤ) : ZMod (3^k)) := by
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hc
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc'
  have hdiv' : ((9^j : ℕ) : ℤ) ∣ ((3^k : ℕ) : ℤ) := by exact_mod_cast hdvd
  have hzdiv : ((9^j : ℕ) : ℤ) ∣ phaseNumerator z := by
    have hsub := hdiv'.trans hdiv
    exact (dvd_sub_right (dvd_mul_right _ _)).mp hsub
  have hbound := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hzdiv)
  have hreal : (9:ℝ)^j ≤ |(phaseNumerator z : ℝ)| := by exact_mod_cast hbound
  rw [abs_phaseNumerator] at hreal
  push_cast at hreal
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hreal)
/-- Conductor-dependent minimum square attached to each pair of total three. -/
def gridDistanceSum (k : ℕ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | j, s :: ss =>
      (if s = 1 then ((9:ℝ)^j / 3^k)^2 else 0) + gridDistanceSum k (j+1) ss

theorem gridDistanceSum_le (k j B : ℕ) (ss : List ℕ) (ξ : ZMod (3^k)) (hξ : IsUnit ξ)
    (hlen : 2 * (j + ss.length) ≤ k) :
    gridDistanceSum k j ss ≤
      pairDistanceSum (2 : ZMod (3^k))⁻¹ ss (renewalFrequency k j B ξ) := by
  induction ss generalizing j B with
  | nil => simp [gridDistanceSum, pairDistanceSum]
  | cons s ss ih =>
    rw [gridDistanceSum, pairDistanceSum_transport]
    simp only [List.length_cons] at hlen
    apply add_le_add _ (ih _ _ (by omega))
    split_ifs
    · have h := primitive_phase_floor k j (B + (s + 2)) ξ hξ (by omega)
      exact pow_le_pow_left₀ (by positivity) h _
    · rfl

theorem gridDistanceSum_le_pairDistanceSum (m : ℕ) (ss : List ℕ) (h : ss.length = m)
    (ξ : ZMod (3^(2*m))) (hξ : IsUnit ξ) :
    gridDistanceSum (2*m) 0 ss ≤ pairDistanceSum (2 : ZMod (3^(2*m)))⁻¹ ss ξ := by
  simpa [renewalFrequency] using gridDistanceSum_le (2*m) 0 0 ss ξ hξ (by omega)

/-- Two actual total-three pairs can both have arbitrarily small primitive phases.
At frequency 32 their tested doubled numerators have representatives 8 and 9. -/
theorem consecutive_small_primitive_phases (k : ℕ) :
    IsUnit (32 : ZMod (3^k)) ∧
    phaseDistance (renewalFrequency k 0 3 32) ≤ 8 / (3:ℝ)^k ∧
    phaseDistance (renewalFrequency k 1 6 32) ≤ 9 / (3:ℝ)^k := by
  have h₈ : IsUnit (8 : ZMod (3^k)) := (ZMod.isUnit_iff_coprime 8 _).mpr
    ((show Nat.Coprime 8 3 by decide).pow_right k)
  have h := renewal_frequency_cross_mul k 0 0 0 3 32
  norm_num [renewalFrequency] at h
  have hc : ((8:ℤ) : ZMod (3^k)) = 2 * renewalFrequency k 0 3 32 := by
    apply h₈.mul_left_cancel
    norm_num [renewalFrequency] at *
    linear_combination -2*h
  have h' := renewal_frequency_cross_mul k 0 3 1 3 32
  have hc' : ((9:ℤ) : ZMod (3^k)) = 2 * renewalFrequency k 1 6 32 := by
    apply h₈.mul_left_cancel
    norm_num at hc h' ⊢
    linear_combination 9*hc - 2*h'
  refine ⟨(ZMod.isUnit_iff_coprime 32 _).mpr
    ((show Nat.Coprime 32 3 by decide).pow_right k), ?_, ?_⟩
  · have hmin := phaseNumerator_min hc
    rw [abs_phaseNumerator] at hmin
    norm_num at hmin
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · have hmin := phaseNumerator_min hc'
    rw [abs_phaseNumerator] at hmin
    norm_num at hmin
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- If a candidate integer represents the doubled phase, its absolute size bounds
the distance to the nearest integer. -/
private theorem phaseDistance_le_of_rep {k : ℕ} {z : ZMod (3^k)} (u : ℤ)
    (h : (u : ZMod (3^k)) = 2*z) {ε : ℝ} (hh : |(u : ℝ)| ≤ (3:ℝ)^k * ε) :
    phaseDistance z ≤ ε := by
  have hm := phaseNumerator_min h
  rw [abs_phaseNumerator] at hm
  push_cast at hm
  exact le_of_mul_le_mul_left (hm.trans hh) (by positivity)

/-- Nearby bad points in the up-right direction share a path of bad lattice sites
through their common upper-left corner. This is the local connectivity behind
triangle separation. It applies to every pair of nonnegative lattice offsets. -/
theorem bad_phase_common_corner (k j B a b : ℕ) (ξ : ZMod (3^k)) {ε : ℝ}
    (hε : ((2:ℝ)^b + 9^a)*ε < 1)
    (h₀ : phaseDistance (renewalFrequency k j B ξ) ≤ ε)
    (h₁ : phaseDistance (renewalFrequency k (j+a) (B+b) ξ) ≤ ε) :
    (∀ c ≤ b, phaseDistance (renewalFrequency k j (B+c) ξ) ≤ ε) ∧
    (∀ d ≤ a, phaseDistance (renewalFrequency k (j+d) (B+b) ξ) ≤ ε) := by
  let z := renewalFrequency k j B ξ
  let w := renewalFrequency k (j+a) (B+b) ξ
  let corner := renewalFrequency k j (B+b) ξ
  have hx : (2:ℤ)^b * phaseNumerator w = 9^a * phaseNumerator z :=
    bad_phase_cross_mul k j B a b ξ hε h₀ h₁
  have hcop : IsCoprime (2:ℤ) 9 := ⟨-4,1,by norm_num⟩
  obtain ⟨t, ht⟩ := hcop.pow.dvd_of_dvd_mul_left (Dvd.intro (phaseNumerator w) hx)
  have hw : phaseNumerator w = (9:ℤ)^a * t := by
    apply mul_left_cancel₀ (by positivity : (2:ℤ)^b ≠ 0)
    rw [hx, ht]
    ring
  have hz : (2:ZMod (3^k))^b * corner = z := by
    simpa [corner, z] using renewal_frequency_cross_mul k j B 0 b ξ
  have hu : IsUnit (2 : ZMod (3^k)) := isUnit_iff_exists_inv.mpr ⟨_, two_inv_identity k⟩
  have hr : (t : ZMod (3^k)) = 2*corner := by
    apply (hu.pow b).mul_left_cancel
    have hh := phaseNumerator_cast z
    rw [ht] at hh
    push_cast at hh
    linear_combination hh - 2 * hz
  have hsize {p : ℕ} {v : ZMod (3^k)} (hp : phaseNumerator v = (p:ℤ)*t)
      (hv : phaseDistance v ≤ ε) : (p:ℝ)*|(t:ℝ)| ≤ (3:ℝ)^k*ε := by
    have hh := abs_phaseNumerator v
    rw [hp] at hh
    push_cast at hh
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at hh
    rw [hh]
    gcongr
  have h₂ : (2:ℝ)^b * |(t:ℝ)| ≤ (3:ℝ)^k * ε := by
    simpa using hsize (p := 2^b) (by simpa using ht) h₀
  have h₉ : (9:ℝ)^a * |(t:ℝ)| ≤ (3:ℝ)^k * ε := by
    simpa using hsize (p := 9^a) (by simpa using hw) h₁
  constructor
  · intro c hc
    have he := renewal_frequency_triangle k j (B+c) 0 (b-c) ξ
    have hb : B+c+(b-c) = B+b := by omega
    simp only [Nat.add_zero, pow_zero, one_mul, hb] at he
    apply phaseDistance_le_of_rep ((2:ℤ)^(b-c)*t)
    · push_cast
      rw [hr, he]
      dsimp [corner]
      ring
    · push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(b-c))]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le b c))
        (abs_nonneg _)).trans h₂
  · intro d hd
    have he := renewal_frequency_triangle k j (B+b) d 0 ξ
    simp only [Nat.add_zero, pow_zero, mul_one] at he
    apply phaseDistance_le_of_rep ((9:ℤ)^d*t)
    · push_cast
      rw [hr, he]
      dsimp [corner]
      ring
    · push_cast
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9^d)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd)
        (abs_nonneg _)).trans h₉

end RenewalGeometry

/-! ## Averaging the conditional cancellation -/

open Collatz.Theory

/-- Probability of a pair total of `s + 2` under two independent positive geometric waits. -/
def renewalWeight (s : ℕ) : ℝ := (s+1 : ℝ) * (1/2 : ℝ)^(s+2)

private theorem renewalWeight_nonneg (s : ℕ) : 0 ≤ renewalWeight s := by
  unfold renewalWeight
  positivity

theorem renewalWeight_hasSum : HasSum renewalWeight 1 := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have he := ((hasSum_coe_mul_geometric_of_norm_lt_one h).add
    (hasSum_geometric_of_norm_lt_one h)).mul_right ((1/2 : ℝ)^2)
  convert he using 1
  · ext s
    simp only [renewalWeight, pow_add]
    ring
  · norm_num

private theorem renewalWeight_cast (s : ℕ) :
    (renewalWeight s : ℂ) = (s+1 : ℂ) * (1/2 : ℂ)^(s+2) := by
  push_cast [renewalWeight]
  rfl

private theorem norm_renewalWeight_mul (s : ℕ) (z : ℂ) :
    ‖(renewalWeight s : ℂ) * z‖ = renewalWeight s * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (renewalWeight_nonneg s)]

/-- Increasing the conductor preserves a uniform upper bound on primitive coefficients.
Every projected frequency in the one-step recurrence is again a unit. -/
theorem primitive_fourier_bound_step (k : ℕ) {C : ℝ}
    (h : ∀ z : ZMod (3^k), IsUnit z →
      ‖fourierCoeff (3^k) (fun x ↦ (syrLaw k x : ℂ)) z‖ ≤ C)
    (ξ : ZMod (3^(k+1))) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^(k+1)) (fun x ↦ (syrLaw (k+1) x : ℂ)) ξ‖ ≤ C := by
  have h2 : IsUnit (2 : ZMod (3^(k+1))) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr ((show Nat.Coprime 2 3 by decide).pow_right _)
  have hu (j : ℕ) : IsUnit ((ξ * 2^j).val : ZMod (3^k)) := by
    have hp := (hξ.mul (h2.pow j)).map (syrProj k)
    convert hp using 1
    conv_rhs => rw [← ZMod.natCast_zmod_val (ξ * 2^j), map_natCast]
  rw [fourier_syrLaw_step]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (syrPeriod (k+1)), (syrWeight (syrPeriod (k+1)) j : ℝ) * C := by
      apply Finset.sum_le_sum
      intro j _
      have hw : 0 ≤ (syrWeight (syrPeriod (k+1)) j : ℝ) := by exact_mod_cast syrWeight_nonneg _ _
      simpa only [norm_mul, norm_eMod, mul_one, Complex.norm_ratCast, abs_of_nonneg hw] using
        mul_le_mul_of_nonneg_left (h _ (hu j)) hw
    _ = C := by
      rw [← Finset.sum_mul]
      have hw := syrWeight_sum_one (syrPeriod_pos (k+1))
      have hr : ∑ j ∈ Finset.range (syrPeriod (k+1)), (syrWeight (syrPeriod (k+1)) j : ℝ) = 1 :=
        by exact_mod_cast hw
      rw [hr, one_mul]

/-- Real expectation for the same independent pair totals as T4's complex `pairTotalsMean`. -/
def renewalMean : ℕ → (List ℕ → ℝ) → ℝ
  | 0, f => f []
  | m+1, f => ∑' s, renewalWeight s * renewalMean m (fun ss ↦ f (s :: ss))

private theorem renewal_summable {a : ℕ → ℝ} {C : ℝ} (ha : ∀ s, 0 ≤ a s ∧ a s ≤ C) :
    Summable (fun s ↦ renewalWeight s * a s) :=
  (renewalWeight_hasSum.summable.mul_right C).of_nonneg_of_le
    (fun s ↦ mul_nonneg (renewalWeight_nonneg s) (ha s).1)
    (fun s ↦ mul_le_mul_of_nonneg_left (ha s).2 (renewalWeight_nonneg s))

private theorem renewalMean_compare (m : ℕ) (f g : List ℕ → ℝ) {B : ℝ}
    (h : ∀ ss, ss.length = m → 0 ≤ f ss ∧ f ss ≤ g ss ∧ g ss ≤ B) :
    0 ≤ renewalMean m f ∧ renewalMean m f ≤ renewalMean m g ∧ renewalMean m g ≤ B := by
  induction m generalizing f g with
  | zero => exact h [] rfl
  | succ m ih =>
    have hs (s : ℕ) := ih (fun ss ↦ f (s :: ss)) (fun ss ↦ g (s :: ss))
      (fun ss he ↦ h _ (by simpa using he))
    have hsf := renewal_summable (fun s ↦ ⟨(hs s).1, (hs s).2.1.trans (hs s).2.2⟩)
    have hsg := renewal_summable (fun s ↦ ⟨(hs s).1.trans (hs s).2.1, (hs s).2.2⟩)
    refine ⟨tsum_nonneg (fun s ↦ mul_nonneg (renewalWeight_nonneg s) (hs s).1), ?_, ?_⟩
    · exact hsf.tsum_le_tsum (fun s ↦ mul_le_mul_of_nonneg_left (hs s).2.1 (renewalWeight_nonneg s)) hsg
    · have ht := renewalWeight_hasSum.mul_right B
      apply (hsg.tsum_le_tsum
        (fun s ↦ mul_le_mul_of_nonneg_left (hs s).2.2 (renewalWeight_nonneg s)) ht.summable).trans_eq
      simpa using ht.tsum_eq

/-- A bounded real majorant of the conditional norms bounds the modulus of T4's outer mean. -/
theorem norm_pairTotalsMean_le_renewalMean (m : ℕ) (f : List ℕ → ℂ) (g : List ℕ → ℝ) {B : ℝ}
    (h : ∀ ss, ss.length = m → ‖f ss‖ ≤ g ss ∧ g ss ≤ B) :
    ‖pairTotalsMean m f‖ ≤ renewalMean m g := by
  induction m generalizing f g with
  | zero => exact (h [] rfl).1
  | succ m ih =>
    let F (s : ℕ) := pairTotalsMean m (fun ss ↦ f (s :: ss))
    let G (s : ℕ) := renewalMean m (fun ss ↦ g (s :: ss))
    have hs (s : ℕ) : ‖F s‖ ≤ G s := ih _ _ (fun ss he ↦ h _ (by simpa using he))
    have hg (s : ℕ) : 0 ≤ G s ∧ G s ≤ B := by
      have hc := renewalMean_compare m (fun ss ↦ g (s :: ss)) (fun ss ↦ g (s :: ss))
        (B := B) (fun ss he ↦ by
          have ht := h (s :: ss) (by simpa using he)
          exact ⟨(norm_nonneg _).trans ht.1, le_rfl, ht.2⟩)
      exact ⟨hc.1, hc.2.2⟩
    have hp (s : ℕ) : ‖(renewalWeight s : ℂ) * F s‖ ≤ renewalWeight s * G s := by
      rw [norm_renewalWeight_mul]
      exact mul_le_mul_of_nonneg_left (hs s) (renewalWeight_nonneg s)
    have ht := renewal_summable hg
    have hu := ht.of_norm_bounded hp
    simp only [pairTotalsMean, ← renewalWeight_cast, renewalMean]
    exact (norm_tsum_le_tsum_norm hu.norm).trans (hu.norm.tsum_le_tsum hp ht)

private theorem renewalMean_smul (m : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    renewalMean m (fun ss ↦ c * f ss) = c * renewalMean m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [renewalMean, ih, mul_left_comm (renewalWeight _), tsum_mul_left]

private theorem renewal_mark_weight (t : ℝ) :
    HasSum (fun s ↦ renewalWeight s * (if s = 1 then t else 1)) ((3+t)/4) := by
  convert renewalWeight_hasSum.sub (hasSum_ite_eq (1 : ℕ) ((1-t)/4)) using 1
  · ext s
    by_cases hs : s = 1
    · subst s
      norm_num [renewalWeight]
      ring
    · simp [hs]
  · ring

/-- The exponential moment of the number of pair sums equal to three. -/
theorem renewal_half_count (m : ℕ) :
    renewalMean m (fun ss ↦ (1/2 : ℝ)^(ss.count 1)) = (7/8)^m := by
  induction m with
  | zero => simp [renewalMean]
  | succ m ih =>
    have hc (s : ℕ) (ss : List ℕ) :
        (1/2 : ℝ)^((s :: ss).count 1) = (if s = 1 then (1/2 : ℝ) else 1) * (1/2 : ℝ)^(ss.count 1) := by
      by_cases he : s = 1 <;> simp [he, pow_succ, mul_comm]
    simp only [renewalMean, hc, renewalMean_smul, ih, ← mul_assoc, tsum_mul_right]
    rw [(renewal_mark_weight (1/2)).tsum_eq, pow_succ]
    ring

/-- An exponentially small lower tail for the number of total-three pairs.
Taking `r ≤ m / 8` gives exponential decay in the number of pairs. -/
theorem renewal_count_lower_tail (m r : ℕ) :
    renewalMean m (fun ss ↦ if ss.count 1 ≤ r then 1 else 0) ≤ (2:ℝ)^r * (7/8)^m := by
  have h := renewalMean_compare m (fun ss ↦ if ss.count 1 ≤ r then 1 else 0)
    (fun ss ↦ (2:ℝ)^r * (1/2 : ℝ)^(ss.count 1)) (B := (2:ℝ)^r) (fun ss _ ↦ by
      refine ⟨by split <;> norm_num, ?_, ?_⟩
      · split_ifs with he
        · calc
            1 = (2:ℝ)^r * (1/2 : ℝ)^r := by rw [← mul_pow]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) he) (by positivity)
        · positivity
      · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  simpa only [renewalMean_smul, renewal_half_count] using h.2.1

private theorem renewalMean_const_add (m : ℕ) (c : ℝ) (f : List ℕ → ℝ) {B : ℝ}
    (hf : ∀ ss, ss.length = m → 0 ≤ f ss ∧ f ss ≤ B) :
    renewalMean m (fun ss ↦ c + f ss) = c + renewalMean m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    have hc (s : ℕ) := ih (fun ss ↦ f (s :: ss)) (fun ss he ↦ hf _ (by simpa using he))
    have hs (s : ℕ) : 0 ≤ renewalMean m (fun ss ↦ f (s :: ss)) ∧
        renewalMean m (fun ss ↦ f (s :: ss)) ≤ B := by
      have h := renewalMean_compare m (fun ss ↦ f (s :: ss)) (fun ss ↦ f (s :: ss))
        (B := B) (fun ss he ↦ by
          have ht := hf (s :: ss) (by simpa using he)
          exact ⟨ht.1, le_rfl, ht.2⟩)
      exact ⟨h.1, h.2.2⟩
    simp only [renewalMean, hc, mul_add]
    rw [Summable.tsum_add (renewalWeight_hasSum.summable.mul_right c) (renewal_summable hs),
      tsum_mul_right, renewalWeight_hasSum.tsum_eq, one_mul]

private theorem distanceSum_nonneg {N : ℕ} [NeZero N] (q : ZMod N) (ss : List ℕ) (ξ : ZMod N) :
    0 ≤ pairDistanceSum q ss ξ := by
  induction ss generalizing ξ with
  | nil => rfl
  | cons s ss ih =>
    rw [pairDistanceSum]
    exact add_nonneg (by split <;> positivity) (ih _)

/-- A lower-tail estimate for the *actual* accumulated squared phase distance
immediately transfers to a Fourier bound, uniformly in the chosen threshold. -/
theorem fourier_le_distance_tail (m : ℕ) (ξ : ZMod (3^(2*m))) (R : ℝ) :
    ‖fourierCoeff (3^(2*m)) (fun x ↦ (syrLaw (2*m) x : ℂ)) ξ‖ ≤
      Real.exp (-2*R) + renewalMean m
        (fun ss ↦ if pairDistanceSum (2 : ZMod (3^(2*m)))⁻¹ ss ξ < R then 1 else 0) := by
  let q : ZMod (3^(2*m)) := (2 : ZMod (3^(2*m)))⁻¹
  let p (ss : List ℕ) : ℝ := if pairDistanceSum q ss ξ < R then 1 else 0
  let c := Real.exp (-2*R)
  have hq : q * 2 = 1 := ZMod.inv_mul_of_unit 2 ((ZMod.isUnit_iff_coprime 2 _).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right _))
  have hp (ss : List ℕ) : 0 ≤ p ss ∧ p ss ≤ 1 := by dsimp [p]; split <;> norm_num
  rw [fourier_syrLaw_pair_product]
  refine (norm_pairTotalsMean_le_renewalMean m _ (fun ss ↦ c + p ss) (B := c+1) ?_).trans_eq
    (renewalMean_const_add m c p (fun ss _ ↦ hp ss))
  intro ss _
  refine ⟨?_, by linarith [(hp ss).2]⟩
  have hc := conditioned_pair_fourier_decay q hq ss ξ
  rw [conditioned_pair_product q hq] at hc
  apply hc.trans
  dsimp [p, c]
  split_ifs with h
  · have he := Real.exp_le_one_iff.mpr (show -2 * pairDistanceSum q ss ξ ≤ 0 by
      linarith [distanceSum_nonneg q ss ξ])
    linarith [Real.exp_pos (-2*R)]
  · simpa using Real.exp_le_exp.mpr (show -2 * pairDistanceSum q ss ξ ≤ -2*R by linarith)

/-- Each renewal with pair total three pays at least its remaining conductor's grid spacing. -/
def gridFourierFactor (k j : ℕ) : ℝ := (3 + Real.exp (-2*((9:ℝ)^j/3^k)^2))/4

private theorem gridDistanceSum_nonneg (k j : ℕ) (ss : List ℕ) : 0 ≤ gridDistanceSum k j ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    rw [gridDistanceSum]
    exact add_nonneg (by split <;> positivity) (ih _)

/-- Independent marking evaluates the Gaussian average of the pathwise grid lower bound exactly. -/
theorem renewal_grid_product (k j m : ℕ) :
    renewalMean m (fun ss ↦ Real.exp (-2 * gridDistanceSum k j ss)) =
      ∏ i ∈ Finset.range m, gridFourierFactor k (j+i) := by
  induction m generalizing j with
  | zero => simp [gridDistanceSum, renewalMean]
  | succ m ih =>
    let t := Real.exp (-2 * ((9:ℝ)^j/3^k)^2)
    have hc (s : ℕ) (ss : List ℕ) :
        Real.exp (-2 * gridDistanceSum k j (s :: ss)) =
          (if s=1 then t else 1) * Real.exp (-2 * gridDistanceSum k (j+1) ss) := by
      by_cases he : s = 1 <;> simp [gridDistanceSum, he, mul_add, Real.exp_add, t]
    simp only [renewalMean, hc, renewalMean_smul, ih, ← mul_assoc, tsum_mul_right]
    rw [(renewal_mark_weight t).tsum_eq, Finset.prod_range_succ']
    simp only [Nat.add_zero]
    rw [mul_comm]
    simp only [gridFourierFactor, t, Nat.add_right_comm j 1, Nat.add_assoc]

/-- Primitive even-conductor Fourier bound from the full independent-pair product.
The product includes one grid gain for each remaining conductor `9, 81, …, 9^m`. -/
theorem primitive_fourier_grid_product (m : ℕ) (ξ : ZMod (3^(2*m))) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^(2*m)) (fun x ↦ (syrLaw (2*m) x : ℂ)) ξ‖ ≤
      ∏ j ∈ Finset.range m, gridFourierFactor (2*m) j := by
  let q : ZMod (3^(2*m)) := (2 : ZMod (3^(2*m)))⁻¹
  have hq : q * 2 = 1 := ZMod.inv_mul_of_unit 2 ((ZMod.isUnit_iff_coprime 2 _).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right _))
  rw [fourier_syrLaw_pair_product]
  have he := norm_pairTotalsMean_le_renewalMean m
    (fun ss ↦ (pairSplitFactors q ss ξ).prod) (fun ss ↦ Real.exp (-2 * gridDistanceSum (2*m) 0 ss))
    (B := 1) (fun ss hlen ↦ by
      have hg := gridDistanceSum_le_pairDistanceSum m ss hlen ξ hξ
      have hc := conditioned_pair_fourier_decay q hq ss ξ
      rw [conditioned_pair_product q hq] at hc
      exact ⟨hc.trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith)),
        Real.exp_le_one_iff.mpr (by linarith [gridDistanceSum_nonneg (2*m) 0 ss])⟩)
  simpa only [renewal_grid_product, Nat.zero_add] using he

/-- The first even conductor already gives a strict gain from a total-three pair. -/
theorem primitive_fourier_nine_bound (ξ : ZMod 9) (hξ : IsUnit ξ) :
    ‖fourierCoeff 9 (fun x ↦ (syrLaw 2 x : ℂ)) ξ‖ ≤ 1 - (1-Real.exp (-2/81))/4 := by
  have h := primitive_fourier_grid_product 1 ξ hξ
  norm_num [gridFourierFactor] at h
  change ‖fourierCoeff 9 (fun x ↦ (syrLaw 2 x : ℂ)) ξ‖ ≤ _ at h
  rw [neg_div]
  linarith

/-- A single absolute gap from one at every primitive conductor `3^k` for `k ≥ 2`. -/
theorem primitive_fourier_uniform_bound {k : ℕ} (hk : 2 ≤ k) (ξ : ZMod (3^k)) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^k) (fun x ↦ (syrLaw k x : ℂ)) ξ‖ ≤ 1 - (1-Real.exp (-2/81))/4 := by
  induction k, hk using Nat.le_induction with
  | base => exact primitive_fourier_nine_bound ξ hξ
  | succ k _ ih => exact primitive_fourier_bound_step k ih ξ hξ

theorem primitive_fourier_lt_one {k : ℕ} (hk : 2 ≤ k) (ξ : ZMod (3^k)) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^k) (fun x ↦ (syrLaw k x : ℂ)) ξ‖ < 1 := by
  apply (primitive_fourier_uniform_bound hk ξ hξ).trans_lt
  have h : Real.exp (-2/81) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Even after all grid gains are multiplied, their entire saving is at most one part in 160. -/
theorem grid_product_lower_bound (m : ℕ) :
    (159:ℝ)/160 ≤ ∏ j ∈ Finset.range m, gridFourierFactor (2*m) j := by
  let a (j : ℕ) := ((9:ℝ)^j/3^(2*m))^2
  let f (j : ℕ) := gridFourierFactor (2*m) j
  have ha (j : ℕ) : 0 ≤ a j := sq_nonneg _
  have hf (j : ℕ) : 0 ≤ f j ∧ f j ≤ 1 ∧ 1 - f j ≤ a j/2 := by
    change 0 ≤ (3+Real.exp (-2*a j))/4 ∧ (3+Real.exp (-2*a j))/4 ≤ 1 ∧
      1-(3+Real.exp (-2*a j))/4 ≤ a j/2
    have h1 := Real.exp_le_one_iff.mpr (show -2*a j ≤ 0 by linarith [ha j])
    exact ⟨by positivity, by linarith, by linarith [Real.add_one_le_exp (-2*a j)]⟩
  have hs (S : Finset ℕ) : 1 - ∑ j ∈ S, a j/2 ≤ ∏ j ∈ S, f j := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      have ho : (∏ i ∈ S, f i) ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (hf i).1)
        (fun i _ ↦ (hf i).2.1)
      have ht := mul_le_of_le_one_right (sub_nonneg.mpr (hf j).2.1) ho
      nlinarith [(hf j).2.2]
  have ha' (j : ℕ) : a j = (81:ℝ)^j/81^m := by
    dsimp [a]
    have hpow (n : ℕ) : ((9:ℝ)^n)^2 = 81^n := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [div_pow, pow_mul, hpow]
    norm_num
    rw [hpow]
  have hgeom := geom_sum_mul (81:ℝ) m
  have hb : (∑ j ∈ Finset.range m, a j) ≤ 1/80 := by
    simp only [ha', ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc := hs (Finset.range m)
  rw [← Finset.sum_div] at hc
  change (159:ℝ)/160 ≤ ∏ j ∈ Finset.range m, f j
  linarith

/-- White visits on the actual path, latest pair first. The phase at a pair
uses the cumulative wait including that pair and the number of preceding pairs. -/
def whiteCount (k : ℕ) (ξ : ZMod (3^k)) (ε : ℝ) : ℕ → ℕ → List ℕ → ℕ
  | _, _, [] => 0
  | j, B, s :: ss =>
    (if s = 1 ∧ ε < phaseDistance (renewalFrequency k j (B + (s+2)) ξ) then 1 else 0) +
      whiteCount k ξ ε (j+1) (B + (s+2)) ss

/-- Each white visit contributes at least ε² to T4's actual distance sum. -/
theorem whiteCount_le_pairDistanceSum (k : ℕ) (ξ : ZMod (3^k)) {ε : ℝ} (hε : 0 ≤ ε)
    (j B : ℕ) (ss : List ℕ) :
    ε^2 * (whiteCount k ξ ε j B ss : ℝ) ≤
      pairDistanceSum (2 : ZMod (3^k))⁻¹ ss (renewalFrequency k j B ξ) := by
  induction ss generalizing j B with
  | nil => simp [whiteCount, pairDistanceSum]
  | cons s ss ih =>
    rw [pairDistanceSum_transport, whiteCount, Nat.cast_add, mul_add]
    apply add_le_add _ (ih _ _)
    by_cases hs : s = 1
    · by_cases hp : ε < phaseDistance (renewalFrequency k j (B + (s+2)) ξ)
      · rw [ite_eq_left ⟨hs, hp⟩, ite_eq_left hs, Nat.cast_one, mul_one]
        exact pow_le_pow_left₀ hε hp.le 2
      · simp [hs, hs ▸ hp, sq_nonneg]
    · simp [hs]

/-- The white-visit Laplace transform bounds the primitive or imprimitive
Fourier coefficient at every even conductor, without a renewal-count assumption. -/
theorem fourier_syrLaw_white_count (m : ℕ) (ξ : ZMod (3^(2*m))) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖fourierCoeff (3^(2*m)) (fun x => (syrLaw (2*m) x : ℂ)) ξ‖ ≤
      renewalMean m (fun ss => Real.exp (-2 * (ε^2 * (whiteCount (2*m) ξ ε 0 0 ss : ℝ)))) := by
  let q : ZMod (3^(2*m)) := (2 : ZMod (3^(2*m)))⁻¹
  have hq : q * 2 = 1 := ZMod.inv_mul_of_unit 2 ((ZMod.isUnit_iff_coprime 2 _).mpr
    ((show Nat.Coprime 2 3 by decide).pow_right _))
  rw [fourier_syrLaw_pair_product]
  apply norm_pairTotalsMean_le_renewalMean _ _ _ (B := 1)
  intro ss _
  have hc := conditioned_pair_fourier_decay q hq ss ξ
  rw [conditioned_pair_product q hq] at hc
  have hw := whiteCount_le_pairDistanceSum (2*m) ξ hε 0 0 ss
  simp only [renewalFrequency, pow_zero, one_mul] at hw
  exact ⟨hc.trans (Real.exp_le_exp.mpr (by dsimp [q]; linarith)),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩

/-! ## Explicit bounds from the small conductors -/

section SmallConductors

open scoped ComplexConjugate

private theorem norm_fourier_real_neg {N : ℕ} [NeZero N] (μ : ZMod N → ℝ) (ξ : ZMod N) :
    ‖fourierCoeff N (fun x => (μ x : ℂ)) (-ξ)‖ =
      ‖fourierCoeff N (fun x => (μ x : ℂ)) ξ‖ := by
  have h : fourierCoeff N (fun x => (μ x : ℂ)) (-ξ) =
      conj (fourierCoeff N (fun x => (μ x : ℂ)) ξ) := by
    simp [fourierCoeff, neg_mul, eMod_neg]
  rw [h, Complex.norm_conj]

theorem primitive_fourier_three_sq (ξ : ZMod 3) (hξ : IsUnit ξ) :
    ‖fourierCoeff 3 (fun x => (syrLaw 1 x : ℂ)) ξ‖ ^ 2 = 1/3 := by
  let μ : ZMod 3 → ℂ := fun x => (syrLaw 1 x : ℂ)
  have hsum (f : ZMod 3 → ℝ) : ∑ t, f t = f 0 + f 1 + f 2 :=
    Fin.sum_univ_three f
  have e := plancherel_zmod 3 μ
  rw [hsum, hsum] at e
  have hz : fourierCoeff 3 μ 0 = 1 := by
    rw [fourierCoeff_zero]
    dsimp [μ]
    exact_mod_cast syrLaw_sum_one 1
  have hs : ‖fourierCoeff 3 μ 2‖ = ‖fourierCoeff 3 μ 1‖ := by
    exact norm_fourier_real_neg (syrLaw 1) 1
  have hm : ‖μ 0‖ ^ 2 + ‖μ 1‖ ^ 2 + ‖μ 2‖ ^ 2 = 5/9 := by
    norm_num [μ, syrLaw_mod_three]
  rw [hm, hz, hs, norm_one] at e
  have he : ξ = 1 ∨ ξ = 2 := by
    have H : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    exact H ξ hξ.ne_zero
  change ‖fourierCoeff 3 μ ξ‖ ^ 2 = _
  rcases he with rfl | rfl
  · norm_num at e
    linarith
  · rw [hs]
    norm_num at e
    linarith

/-- The exact base-conductor value bounds all primitive conductors. -/
theorem primitive_fourier_sqrt_third {k : ℕ} (hk : 1 ≤ k) (ξ : ZMod (3^k)) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖ ≤ Real.sqrt (1/3) := by
  induction k, hk using Nat.le_induction with
  | base => exact Real.le_sqrt_of_sq_le (primitive_fourier_three_sq ξ hξ).le
  | succ k _ ih => exact primitive_fourier_bound_step k ih ξ hξ

/-- Subtracting any function invariant under translation by `h` preserves the
Fourier coefficient when its character is nontrivial at `h`. -/
theorem fourier_le_shift_residual {N : ℕ} [NeZero N] (μ m : ZMod N → ℂ)
    (h ξ : ZMod N) (hm : ∀ x, m (x+h) = m x) (hξ : ξ*h ≠ 0) :
    ‖fourierCoeff N μ ξ‖ ≤ ∑ x, ‖μ x - m x‖ := by
  have hne : eMod N (ξ*h) ≠ 1 := by
    intro he
    exact hξ (ZMod.injective_stdAddChar (he.trans (eMod_zero N).symm))
  have hshift : fourierCoeff N m ξ * eMod N (ξ*h) = fourierCoeff N m ξ := by
    calc
      _ = ∑ x, m (x+h) * eMod N (ξ*(x+h)) := by
        simp only [fourierCoeff, Finset.sum_mul, hm, mul_add, eMod_add, mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.addRight h) (fun x => m x * eMod N (ξ*x))
  have hzero : fourierCoeff N m ξ = 0 := by
    by_contra ha
    exact hne ((mul_right_inj' ha).mp (hshift.trans (mul_one _).symm))
  have he : fourierCoeff N μ ξ =
      fourierCoeff N (fun x => μ x - m x) ξ := by
    simp only [fourierCoeff, sub_mul, Finset.sum_sub_distrib] at hzero ⊢
    rw [hzero, sub_zero]
  rw [he, fourierCoeff]
  simpa only [norm_mul, norm_eMod, mul_one] using
    (norm_sum_le Finset.univ (fun x => (μ x - m x) * eMod N (ξ*x)))

/-- The fiber medians 0, 8/63 and 16/63 leave a rational ℓ¹ residual of 3/7. -/
theorem primitive_fourier_nine_medians (ξ : ZMod 9) (hξ : IsUnit ξ) :
    ‖fourierCoeff 9 (fun x => (syrLaw 2 x : ℂ)) ξ‖ ≤ 3/7 := by
  let m (x : ZMod 9) : ℚ := (if x.val % 3 = 1 then 8 else if x.val % 3 = 2 then 16 else 0)/63
  have hm : ∀ x, m (x+3) = m x := by decide +kernel
  have hn : ξ*3 ≠ 0 := by
    intro he
    exact (show (3 : ZMod 9) ≠ 0 by decide) (hξ.mul_right_inj.mp (he.trans (mul_zero _).symm))
  apply (fourier_le_shift_residual _ (fun x => (m x : ℂ)) 3 ξ
    (fun x => congrArg (fun y : ℚ => (y : ℂ)) (hm x)) hn).trans_eq
  have hc : ∑ x, |syrLawQ 2 x - m x| = 3/7 := by decide +kernel
  simp only [syrLaw, Complex.ofReal_ratCast, ← Rat.cast_sub, Complex.norm_ratCast]
  have hh := congrArg (fun y : ℚ => (y : ℝ)) hc
  push_cast at hh ⊢
  exact hh

/-- The conductor-nine rational bound persists at every higher conductor. -/
theorem primitive_fourier_three_sevenths {k : ℕ} (hk : 2 ≤ k)
    (ξ : ZMod (3^k)) (hξ : IsUnit ξ) :
    ‖fourierCoeff (3^k) (fun x => (syrLaw k x : ℂ)) ξ‖ ≤ 3/7 := by
  induction k, hk using Nat.le_induction with
  | base => exact primitive_fourier_nine_medians ξ hξ
  | succ k _ ih => exact primitive_fourier_bound_step k ih ξ hξ

end SmallConductors

/-! ## Axiom audit -/

#print axioms survivalProduct_tendsto_zero_of_sum
#print axioms survivalProduct_harmonic
#print axioms densityAt_eq_naturalDensityRatio
#print axioms survivor_count_bound
#print axioms survivor_decay_density_bound
#print axioms survivor_decay_upperDensity_one
#print axioms survivor_decay_implies_conjecture
#print axioms constant_survivor_decay_implies_conjecture
#print axioms disjoint_basin_le_survival_product
#print axioms disjoint_basin_blocks_survivor_decay
#print axioms minus_basin_blocks_survivor_decay
#print axioms fast_raw_hit_parity_obstruction
#print axioms renewal_frequency_step
#print axioms pairDistanceSum_transport
#print axioms renewal_frequency_cross_mul
#print axioms phaseNumerator_cast
#print axioms abs_phaseNumerator
#print axioms bad_phase_cross_mul
#print axioms bad_phase_escape_step
#print axioms renewal_frequency_triangle
#print axioms triangle_phase_exact
#print axioms bad_phase_escape_step_iff
#print axioms primitive_phase_floor
#print axioms gridDistanceSum_le
#print axioms gridDistanceSum_le_pairDistanceSum
#print axioms consecutive_small_primitive_phases
#print axioms bad_phase_common_corner
#print axioms renewalWeight_hasSum
#print axioms primitive_fourier_bound_step
#print axioms norm_pairTotalsMean_le_renewalMean
#print axioms renewal_half_count
#print axioms renewal_count_lower_tail
#print axioms fourier_le_distance_tail
#print axioms renewal_grid_product
#print axioms primitive_fourier_grid_product
#print axioms primitive_fourier_nine_bound
#print axioms primitive_fourier_uniform_bound
#print axioms primitive_fourier_lt_one
#print axioms grid_product_lower_bound
#print axioms whiteCount_le_pairDistanceSum
#print axioms fourier_syrLaw_white_count
#print axioms primitive_fourier_three_sq
#print axioms primitive_fourier_sqrt_third
#print axioms fourier_le_shift_residual
#print axioms primitive_fourier_nine_medians
#print axioms primitive_fourier_three_sevenths

end
end Collatz.Wave4
