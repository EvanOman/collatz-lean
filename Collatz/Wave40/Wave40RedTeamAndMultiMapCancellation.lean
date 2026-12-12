import Collatz.Statement
import Collatz.Wave37.Wave37RedTeamAndRosettaStone
import Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
import Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants
import Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
import Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers

/-!
# Wave 40B — Expanded Rosetta Stone, 25-Test Elimination Filter Synthesis, Multi-Map (`5x+1`, `3x-1`) Additive-Rectangle Cancellation, & Unbounded Denominator Growth Along the `D^{1 - o(1)}` Strict Raney Family

`Collatz.Conjecture` remains **open**. Every global equivalence, elimination barrier, and
multi-map cancellation theorem below is kernel-verified directly against frozen
`Collatz.Statement` (`Collatz.Conjecture` and `Collatz.iter`), with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Master 11-Way Full-Conjecture, 10-Way No-Divergence, & 4-Way No-Cycles Rosetta Stone
1. **`collatz_no_divergence_ten_way_rosetta_stone`**: Single 10-way `List.TFAE` directly on
   frozen `Collatz.iter` boundedness uniting:
   - (1) `∀ n > 0, BddAbove (Set.range (fun k => Collatz.iter k n))`,
   - (2) `escapeEnergy → 0` (Wave 34A),
   - (3) `gammaDefect → 0` (Wave 35A),
   - (4) `movingSpike → 0` (Wave 35A),
   - (5) `ker B_arith = {0}` (Wave 35B),
   - (6) `∀ aperiodic odd x, liminf syrLimit(U^t x) / U^t x = 0` (Wave 35A),
   - (7) `escapeDefectFrac = 0` (Wave 36A),
   - (8) simultaneous Archimedean + `2`-adic escape of negative rational periodic approximants
     (Wave 38B),
   - (9) finite-depth signed restriction `signedWindowMax → 0` (Wave 39A),
   - (10) finite-depth signed restriction `liminf_{k → ∞} sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0`
     (Wave 39A).
2. **`collatz_master_rosetta_and_25_test_synthesis`**: Master capstone uniting the 11-way
   Full-Conjecture `List.TFAE`, 10-way No-Divergence `List.TFAE`, 4-way No-Cycles `List.TFAE`,
   and Waves 37–39's Elimination Filter barriers (`Tests 18–25`) alongside Pillar 2's multi-map
   cancellation and unbounded-denominator theorems.

## Pillar 2 — Multi-Map (`5x+1`, `3x-1`) Additive-Rectangle Cancellation & Unbounded Denominator Growth Along the `D^{1 - o(1)}` Strict Raney Family
1. **`strict_raney_interlaced_denom_lower_bound`** &
   **`strict_raney_interlacing_denom_still_diverges`**: Proves unconditionally for EVERY member of
   Wave 39B's `strictRaneyInterlaced ell s p h` family (`3^ℓ < 2^s`, `Nat.Coprime p h`) that
   `F_p * F_h ∣ 5771 * redDenom 3 a` and `(2^s)^(p + h - 2) ≤ 5771 * redDenom 3 a`, establishing
   both uniform unbounded growth (`redDenom 3 a → ∞`) and simultaneous `(b ≤ D^ε ∧ M < b)`
   corridor witnesses — explaining formally why the `D^{1-o(1)}` family refutes `log b ≥ c K`
   WITHOUT refuting `min_a b(a) → ∞`.
2. **`quintic_additive_rectangle_exact`**: Certifies the `5x + 1` exact 3-letter additive
   rectangle (`[1, 1, 4], [2, 3, 1], [1, 2, 3], [3, 1, 2]` with `cycQ 5` values
   `39 + 81 = 77 + 43 = 120`), proves `F_p * F_h ∣ 19 * redDenom 5 a` and
   `redDenom 5 a ∣ (2^s - 5^ℓ) * F_p * F_h`, and delivers the infinite `5x + 1` strict Raney
   ceiling-corridor `D^{1 - o(1)}` cancellation family with simultaneously diverging `redDenom 5 a`.
3. **`minus_collatz_lower_convergent_subexp_denom_family`**: Proves the parallel `3x - 1`
   (`cycD 3 a = 2^S - 3^K < 0`, lower corridor `S = ⌊K log₂ 3⌋`) infinite primitive strict Raney
   `D^{1 - o(1)}` cancellation family via lower convergents to `log₂ 3`, together with the exact
   two-sided Lucas-quotient divisibility sandwich
   `F_p * F_h ∣ 5771 * redDenom 3 a` and `redDenom 3 a ∣ (3^ℓ - 2^s) * F_p * F_h`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave37.GramHankelPositivityAndMahlerBergman
open Collatz.Wave37.Wave37RedTeamAndRosettaStone
open Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
open Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants
open Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Filter Topology
open scoped BigOperators

/-! ## Pillar 1 — Master 10-Way No-Divergence Rosetta Stone -/

section Pillar1RosettaStone

private lemma not_isDivergentOrbit_iff_bddAbove (n : ℕ) :
    ¬ IsDivergentOrbit n ↔ BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) := by
  unfold IsDivergentOrbit
  constructor
  · intro h
    push Not at h
    rcases h with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hB k
  · rintro ⟨B, hB⟩ hdiv
    obtain ⟨k, hk⟩ := hdiv B
    have hle : Collatz.iter k n ≤ B := hB ⟨k, rfl⟩
    omega

/-- **Pillar 1.1 — Master 10-Way No-Divergence Rosetta Stone:**
A single 10-way `List.TFAE` directly on frozen `Collatz.iter` boundedness uniting all ten
kernel-verified global characterizations of No-Divergence across Waves 34A, 35A, 35B, 36A, 38B,
and 39A. -/
theorem collatz_no_divergence_ten_way_rosetta_stone :
    List.TFAE [
      -- (1) All positive orbits are bounded (canonical No-Divergence on frozen Collatz.iter)
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))),
      -- (2) Escape energy vanishes: ℰ_n → 0 (Wave 34A)
      Tendsto escapeEnergy atTop (nhds 0),
      -- (3) Harmonic defect vanishes: Γ_n → 0 (Wave 35A)
      Tendsto gammaDefect atTop (nhds 0),
      -- (4) Cancellation-free moving spike vanishes: J_n → 0 (Wave 35A)
      Tendsto movingSpike atTop (nhds 0),
      -- (5) Stopping-time-free divergence operator is injective: ker B_arith = {0} (Wave 35B)
      (∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
        (∀ r ≥ 1, 2 * f (2 * r) = f r) →
        (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0),
      -- (6) Sublinear stationary trace liminf along every aperiodic odd orbit (Wave 35A)
      (∀ x : ℕ, x % 2 = 1 → (∀ j k : ℕ, 0 < k → syrOdd x (j + k) ≠ syrOdd x j) →
        liminf (fun t : ℕ => syrLimit (syrOdd x t) / (syrOdd x t : ℝ)) atTop = 0),
      -- (7) Exact escape-defect fraction vanishes: escapeDefectFrac = 0 (Wave 36A)
      (escapeDefectFrac = 0),
      -- (8) Simultaneous Archimedean + 2-adic escape of negative rational periodic approximants (Wave 38B)
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w),
      -- (9) Finite-depth signed restriction: signedWindowMax → 0 (Wave 39A)
      Tendsto signedWindowMax atTop (nhds 0),
      -- (10) Finite-depth signed restriction: liminf sup_{j ∈ [k - ⌊√k⌋, k]} signedWindowMax j = 0 (Wave 39A)
      (liminf (fun k : ℕ =>
        (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax)
        atTop = 0)
    ] := by
  have h18 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w) := by
    have hbdd_iff : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
        (∀ n : ℕ, 0 < n → ¬ IsDivergentOrbit n) := by
      constructor
      · intro h n hn; exact (not_isDivergentOrbit_iff_bddAbove n).mpr (h n hn)
      · intro h n hn; exact (not_isDivergentOrbit_iff_bddAbove n).mp (h n hn)
    exact hbdd_iff.trans rational_periodic_approximant_escape_iff_no_divergence.2.1
  tfae_have 1 ↔ 2 := escape_energy_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 3 := gammaDefect_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 4 := moving_spike_vanishes_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 5 := div_operator_injective_iff_all_orbits_bounded.symm
  tfae_have 1 ↔ 6 := all_orbits_bounded_iff_aperiodic_sublinear_liminf
  tfae_have 1 ↔ 7 := divergent_escape_defect_dirichlet_bridge.2.2.symm
  tfae_have 1 ↔ 8 := h18
  tfae_have 1 ↔ 9 := finite_depth_signed_restriction_iff_all_orbits_bounded.1
  tfae_have 9 ↔ 10 := finite_depth_signed_restriction_iff_all_orbits_bounded.2
  tfae_finish

end Pillar1RosettaStone

/-! ## Pillar 2 — Shared Multi-Map Algebraic Engine (`lucasQuot`, Rotations, Convergents, & Exact Block Collapse/Lower Bounds) -/

section Pillar2SharedAlgebra

private lemma cycQ_append_gen (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

private lemma flatten_range_length_40b (B : ℕ → List ℕ) (ell : ℕ)
    (hB : ∀ i, (B i).length = ell) (n : ℕ) :
    (((List.range n).map B).flatten).length = n * ell := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [hB k]; ring

private lemma flatten_range_sum_40b (B : ℕ → List ℕ) (s : ℕ)
    (hB : ∀ i, (B i).sum = s) (n : ℕ) :
    (((List.range n).map B).flatten).sum = n * s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ih]
    simp [hB k]; ring

private lemma cycQ_flatten_uniform_gen (q : ℤ) (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r : ℕ) :
    cycQ q (((List.range r).map B).flatten) =
      ∑ i ∈ Finset.range r, (q ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ q (B i) := by
  induction r with
  | zero => simp [cycQ]
  | succ r ih =>
    have hsum : (((List.range r).map B).flatten).sum = r * s :=
      flatten_range_sum_40b B s (fun i => (hB i).2) r
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, cycQ_append_gen, ih, (hB r).1, hsum, Finset.sum_range_succ,
      Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_comm r s, pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show r - i = (r - 1 - i) + 1 by omega, pow_succ]
    ring

private lemma flatten_take_sum_40b (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r i j : ℕ) (hi : i < r) (hj : j ≤ ell) :
    ((((List.range r).map B).flatten).take (i * ell + j)).sum = i * s + ((B i).take j).sum := by
  have hsplit_range : List.range r =
      List.range i ++ (i :: (List.range (r - i - 1)).map (fun x => i + (x + 1))) := by
    have h1 : List.range r = List.range i ++ (List.range (r - i)).map (fun x => i + x) := by
      have : r = i + (r - i) := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [h1, show r - i = (r - i - 1) + 1 by omega, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, add_comm]
  have hlen_pre : (((List.range i).map B).flatten).length = i * ell :=
    flatten_range_length_40b B ell (fun k => (hB k).1) i
  have hsum_pre : (((List.range i).map B).flatten).sum = i * s :=
    flatten_range_sum_40b B s (fun k => (hB k).2) i
  rw [hsplit_range, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
    List.take_append, hlen_pre,
    List.take_of_length_le (by rw [hlen_pre]; omega),
    show i * ell + j - i * ell = j by omega,
    List.take_append_of_le_length (by rw [(hB i).1]; exact hj),
    List.sum_append, hsum_pre]

/-- Rotation invariance of `redDenom q a` for ANY positive odd integer `q` and nonempty positive
valuation word `a`. -/
theorem redDenom_rotate_gen {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    (a : List ℕ) (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) (k : ℕ) :
    redDenom q (a.rotate k) = redDenom q a := by
  have hD_odd : Odd (cycD q a) := cycD_odd hq_odd ha hpos
  have hD_cop2 : Nat.Coprime (cycD q a).natAbs 2 := by
    have ho : Odd (cycD q a).natAbs := Int.natAbs_odd.mpr hD_odd
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
  have hD_copq : Nat.Coprime (cycD q a).natAbs q.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpD hpq => ?_
    have hpDZ : (p : ℤ) ∣ cycD q a := Int.natCast_dvd.mpr hpD
    have hpqZ : (p : ℤ) ∣ q := Int.natCast_dvd.mpr hpq
    have hKpos : 0 < a.length := List.length_pos_iff.mpr ha
    have hpqK : (p : ℤ) ∣ q ^ a.length := dvd_pow hpqZ hKpos.ne'
    have hp2S : (p : ℤ) ∣ (2 : ℤ) ^ a.sum := by
      have h := dvd_add hpDZ hpqK
      unfold cycD at h
      simpa using h
    have hp2S_nat : p ∣ 2 ^ a.sum := by exact_mod_cast hp2S
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2S_nat
    have hpeq : p = 2 := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp hp2 |>.symm
    subst hpeq
    have hq_even : Even q.natAbs := even_iff_two_dvd.mpr hpq
    exact (Nat.not_even_iff_odd.mpr (Int.natAbs_odd.mpr hq_odd)) hq_even
  have hgcd_step : ∀ i : ℕ,
      Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs =
      Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs := by
    intro i
    obtain ⟨h, -, -, hrot⟩ := cycQ_rotation_step q a ha i
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs ∣
          (q * cycQ q (a.rotate i)).natAbs := by
        have hd1 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            cycD q a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            cycQ q (a.rotate (i + 1)) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs : ℕ) : ℤ) ∣
            q * cycQ q (a.rotate i) := by
          have e : q * cycQ q (a.rotate i) = 2 ^ h * cycQ q (a.rotate (i + 1)) - cycD q a := by
            linarith
          rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hd2 _) hd1
        exact Int.natCast_dvd.mp hd3
      rw [Int.natAbs_mul] at h1
      have hcop : Nat.Coprime (Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate (i + 1))).natAbs) q.natAbs :=
        hD_copq.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      exact hcop.dvd_of_dvd_mul_left h1
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have h1 : Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs ∣
          (2 ^ h * cycQ q (a.rotate (i + 1))).natAbs := by
        have hd1 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            cycD q a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd2 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            cycQ q (a.rotate i) := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
        have hd3 : ((Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs : ℕ) : ℤ) ∣
            2 ^ h * cycQ q (a.rotate (i + 1)) := by
          rw [hrot]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) hd1
        exact Int.natCast_dvd.mp hd3
      rw [Int.natAbs_mul] at h1
      have hcop : Nat.Coprime (Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs)
          ((2 : ℤ) ^ h).natAbs := by
        have hc := (hD_cop2.coprime_dvd_left
          (Nat.gcd_dvd_left (cycD q a).natAbs (cycQ q (a.rotate i)).natAbs)).pow_right h
        simpa using hc
      exact hcop.dvd_of_dvd_mul_left h1
  have hgcd_all : Nat.gcd (cycD q a).natAbs (cycQ q (a.rotate k)).natAbs =
      Nat.gcd (cycD q a).natAbs (cycQ q a).natAbs := by
    induction k with
    | zero => simp
    | succ k ih => rw [hgcd_step k, ih]
  have _ := hq_pos
  unfold redDenom
  rw [cycD_rotate, hgcd_all]

/-! ### Lucas quotient arithmetic helpers -/

private lemma lucasQuot_comm (A B j : ℕ) : lucasQuot A B j = lucasQuot B A j := by
  unfold lucasQuot
  refine Finset.sum_nbij (fun t => j - 1 - t)
    (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
    (fun a ha b hb heq => by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; dsimp at heq; omega)
    (fun y hy => ⟨j - 1 - y, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by have := Finset.mem_range.mp hy; omega)), by
      have hy' := Finset.mem_range.mp hy; dsimp; omega⟩)
    (fun t ht => by
      have ht' := Finset.mem_range.mp ht
      rw [show j - 1 - (j - 1 - t) = t by omega, mul_comm])

private lemma lucasQuot_mul_sub_int_40b (U V j : ℕ) :
    ((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ) = (U : ℤ) ^ j - (V : ℤ) ^ j := by
  induction j with
  | zero => simp [lucasQuot]
  | succ j ih =>
    have hsum : (lucasQuot U V (j + 1) : ℤ) = (V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j := by
      unfold lucasQuot
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Nat.cast_add, Nat.cast_sum,
        Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [show j - t = (j - 1 - t) + 1 by omega, pow_succ]
      ring
    rw [hsum]
    calc ((U : ℤ) - (V : ℤ)) * ((V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j)
        = (V : ℤ) * (((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ)) +
          ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by ring
      _ = (V : ℤ) * ((U : ℤ) ^ j - (V : ℤ) ^ j) + ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by rw [ih]
      _ = (U : ℤ) ^ (j + 1) - (V : ℤ) ^ (j + 1) := by rw [pow_succ, pow_succ]; ring

private lemma lucasQuot_mul_sub_40b {U V : ℕ} (hVU : V ≤ U) (j : ℕ) :
    (U - V) * lucasQuot U V j = U ^ j - V ^ j := by
  have h1 := lucasQuot_mul_sub_int_40b U V j
  have hle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU j
  have hcast : (((U - V) * lucasQuot U V j : ℕ) : ℤ) = ((U ^ j - V ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hVU, Nat.cast_sub hle]
    push_cast
    exact h1
  exact_mod_cast hcast

private lemma lucasQuot_mul_eq_40b {U V : ℕ} (hVU : V < U) (p h : ℕ) :
    lucasQuot U V (p * h) = lucasQuot U V p * lucasQuot (U ^ p) (V ^ p) h := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < U - V by omega)
  rw [lucasQuot_mul_sub_40b hVU.le (p * h), ← mul_assoc, lucasQuot_mul_sub_40b hVU.le p,
    lucasQuot_mul_sub_40b (Nat.pow_le_pow_left hVU.le p) h, ← pow_mul, ← pow_mul]

private lemma lucasQuot_pos_40b {U V : ℕ} (hVU : V < U) {j : ℕ} (hj : 1 ≤ j) :
    0 < lucasQuot U V j := by
  have h1 : 0 < U ^ j - V ^ j := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
  rw [← lucasQuot_mul_sub_40b hVU.le j] at h1
  exact Nat.pos_of_mul_pos_left h1

private lemma lucasQuot_ge_pow_40b (U V : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    U ^ (j - 1) ≤ lucasQuot U V j := by
  unfold lucasQuot
  have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  simpa using Finset.single_le_sum (f := fun t => U ^ t * V ^ (j - 1 - t))
    (fun _ _ => Nat.zero_le _) hmem

private lemma lucasQuot_le_pow_40b {U V j : ℕ} (hVU : V < U) (hj : 1 ≤ j) (hjU : j ≤ U) :
    lucasQuot U V j ≤ U ^ j := by
  unfold lucasQuot
  calc ∑ t ∈ Finset.range j, U ^ t * V ^ (j - 1 - t)
      ≤ ∑ _t ∈ Finset.range j, U ^ (j - 1) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        calc U ^ t * V ^ (j - 1 - t) ≤ U ^ t * U ^ (j - 1 - t) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hVU.le _)
          _ = U ^ (t + (j - 1 - t)) := (pow_add U _ _).symm
          _ = U ^ (j - 1) := by congr 1; omega
    _ = j * U ^ (j - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ U * U ^ (j - 1) := Nat.mul_le_mul_right _ hjU
    _ = U ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj]

private lemma lucasQuot_coprime_bases {U V j : ℕ} (hVU : V < U) (hj : 1 ≤ j)
    (hUV : Nat.Coprime U V) :
    Nat.Coprime (lucasQuot U V j) U ∧ Nat.Coprime (lucasQuot U V j) V := by
  have hcopV : Nat.Coprime (lucasQuot U V j) V := by
    refine Nat.coprime_of_dvd fun q hq hqF hqV => ?_
    have hqsub : q ∣ U ^ j - V ^ j := by
      rw [← lucasQuot_mul_sub_40b hVU.le j]; exact dvd_mul_of_dvd_right hqF _
    have hVle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU.le j
    have hqVj : q ∣ V ^ j := dvd_pow hqV (by omega)
    have hqUj : q ∣ U ^ j := by
      have := Nat.dvd_add hqsub hqVj
      rwa [Nat.sub_add_cancel hVle] at this
    have hqU : q ∣ U := hq.dvd_of_dvd_pow hqUj
    have := Nat.dvd_gcd hqU hqV
    rw [hUV.gcd_eq_one] at this
    exact hq.not_dvd_one this
  have hcopU : Nat.Coprime (lucasQuot U V j) U := by
    refine Nat.coprime_of_dvd fun q hq hqF hqU => ?_
    have hqsub : q ∣ U ^ j - V ^ j := by
      rw [← lucasQuot_mul_sub_40b hVU.le j]; exact dvd_mul_of_dvd_right hqF _
    have hVle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU.le j
    have hqUj : q ∣ U ^ j := dvd_pow hqU (by omega)
    have hqVj : q ∣ V ^ j := by
      have := Nat.dvd_sub hqUj hqsub
      rwa [Nat.sub_sub_self hVle] at this
    have hqV : q ∣ V := hq.dvd_of_dvd_pow hqVj
    have := Nat.dvd_gcd hqU hqV
    rw [hUV.gcd_eq_one] at this
    exact hq.not_dvd_one this
  exact ⟨hcopU, hcopV⟩

private lemma lucasQuot_coprime_40b {U V p h : ℕ} (hVU : V < U)
    (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hUV : Nat.Coprime U V) (hph : Nat.Coprime p h) :
    Nat.Coprime (lucasQuot U V p) (lucasQuot U V h) := by
  refine Nat.coprime_of_dvd fun q hq hqp hqh => ?_
  have : Fact q.Prime := ⟨hq⟩
  have hqp_pow : q ∣ U ^ p - V ^ p := by
    rw [← lucasQuot_mul_sub_40b hVU.le p]; exact dvd_mul_of_dvd_right hqp _
  have hqh_pow : q ∣ U ^ h - V ^ h := by
    rw [← lucasQuot_mul_sub_40b hVU.le h]; exact dvd_mul_of_dvd_right hqh _
  have hqV : ¬ q ∣ V := fun hdV =>
    hq.not_dvd_one (by
      have := Nat.dvd_gcd hqp hdV
      rwa [(lucasQuot_coprime_bases hVU hp hUV).2.gcd_eq_one] at this)
  have hqU : ¬ q ∣ U := fun hdU =>
    hq.not_dvd_one (by
      have := Nat.dvd_gcd hqp hdU
      rwa [(lucasQuot_coprime_bases hVU hp hUV).1.gcd_eq_one] at this)
  have hV0 : (V : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hU0 : (U : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  by_cases hUV_eq : (U : ZMod q) = (V : ZMod q)
  · have hFp_mod : ∀ j : ℕ, 1 ≤ j →
        (lucasQuot U V j : ZMod q) = (j : ZMod q) * (V : ZMod q) ^ (j - 1) := by
      intro j hj
      unfold lucasQuot; push_cast
      have hterm : ∀ t ∈ Finset.range j, (U : ZMod q) ^ t * (V : ZMod q) ^ (j - 1 - t) =
          (V : ZMod q) ^ (j - 1) := by
        intro t ht
        have ht' := Finset.mem_range.mp ht
        rw [hUV_eq, ← pow_add, show t + (j - 1 - t) = j - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h0p : (p : ZMod q) * (V : ZMod q) ^ (p - 1) = 0 := by
      rw [← hFp_mod p hp, ZMod.natCast_eq_zero_iff]; exact hqp
    have h0h : (h : ZMod q) * (V : ZMod q) ^ (h - 1) = 0 := by
      rw [← hFp_mod h hh, ZMod.natCast_eq_zero_iff]; exact hqh
    have hqp' : q ∣ p :=
      (ZMod.natCast_eq_zero_iff p q).mp ((mul_eq_zero.mp h0p).resolve_right (pow_ne_zero _ hV0))
    have hqh' : q ∣ h :=
      (ZMod.natCast_eq_zero_iff h q).mp ((mul_eq_zero.mp h0h).resolve_right (pow_ne_zero _ hV0))
    have := Nat.dvd_gcd hqp' hqh'
    rw [hph.gcd_eq_one] at this
    exact hq.not_dvd_one this
  · let w : (ZMod q)ˣ := Units.mk0 ((U : ZMod q) * (V : ZMod q)⁻¹) (mul_ne_zero hU0 (inv_ne_zero hV0))
    have hUp_eq : (U : ZMod q) ^ p = (V : ZMod q) ^ p := by
      have hz : ((U ^ p - V ^ p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqp_pow
      rw [Nat.cast_sub (Nat.pow_le_pow_left hVU.le p), Nat.cast_pow, Nat.cast_pow] at hz
      exact sub_eq_zero.mp hz
    have hUh_eq : (U : ZMod q) ^ h = (V : ZMod q) ^ h := by
      have hz : ((U ^ h - V ^ h : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqh_pow
      rw [Nat.cast_sub (Nat.pow_le_pow_left hVU.le h), Nat.cast_pow, Nat.cast_pow] at hz
      exact sub_eq_zero.mp hz
    have hwp : w ^ p = 1 := by
      apply Units.ext
      simp only [w, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow,
        hUp_eq, mul_inv_cancel₀ (pow_ne_zero p hV0)]
    have hwh : w ^ h = 1 := by
      apply Units.ext
      simp only [w, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow,
        hUh_eq, mul_inv_cancel₀ (pow_ne_zero h hV0)]
    have hord1 : orderOf w = 1 := by
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwp) (orderOf_dvd_of_pow_eq_one hwh)
      rw [hph.gcd_eq_one] at hd
      exact Nat.eq_one_of_dvd_one hd
    have hval1 := congrArg Units.val (orderOf_eq_one_iff.mp hord1)
    simp only [w, Units.val_mk0, Units.val_one] at hval1
    apply hUV_eq
    calc (U : ZMod q) = (U : ZMod q) * (V : ZMod q)⁻¹ * (V : ZMod q) := by
          rw [mul_assoc, inv_mul_cancel₀ hV0, mul_one]
      _ = 1 * (V : ZMod q) := by rw [hval1]
      _ = (V : ZMod q) := one_mul _

/-! ### General two-sided block-interlacing denominator sandwich (works for `3x+1`, `5x+1`, and `3x-1`) -/

private lemma block_interlace_denom_sandwich {q : ℕ} (hq_odd : Odd q) (hq1 : 1 < q)
    {ell s p h : ℕ} (hell : 1 ≤ ell) (hs : 1 ≤ s) (hp : 2 ≤ p) (hh : 2 ≤ h)
    (hph : Nat.Coprime p h) (hne : 2 ^ s ≠ q ^ ell)
    (B : ℕ → List ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (Q0 cp ch : ℤ)
    (hQ_block : ∀ i : ℕ, cycQ (q : ℤ) (B i) =
      Q0 + (if i % p = 0 then cp else 0) + (if i % h = 0 then ch else 0))
    (cp_core ch_core : ℕ) (cp_unit ch_unit : ℤ)
    (hcp_fac : cp = (cp_core : ℤ) * cp_unit)
    (hch_fac : ch = (ch_core : ℤ) * ch_unit)
    (hcp_cop : Nat.Coprime (lucasQuot (max (2 ^ s) (q ^ ell)) (min (2 ^ s) (q ^ ell)) p) cp_unit.natAbs)
    (hch_cop : Nat.Coprime (lucasQuot (max (2 ^ s) (q ^ ell)) (min (2 ^ s) (q ^ ell)) h) ch_unit.natAbs) :
    let U := max (2 ^ s) (q ^ ell)
    let V := min (2 ^ s) (q ^ ell)
    let w := ((List.range (p * h)).map B).flatten
    redDenom (q : ℤ) w ∣ (U - V) * lucasQuot U V p * lucasQuot U V h ∧
    lucasQuot U V p * lucasQuot U V h ∣ (cp_core * ch_core) * redDenom (q : ℤ) w := by
  dsimp only
  set U := max (2 ^ s) (q ^ ell) with hU_def
  set V := min (2 ^ s) (q ^ ell) with hV_def
  set r := p * h with hr_def
  set w := ((List.range r).map B).flatten with hw_def
  have hVU : V < U := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hU_def, hV_def, max_eq_right hlt.le, min_eq_left hlt.le]; exact hlt
    · rw [hU_def, hV_def, max_eq_left hgt.le, min_eq_right hgt.le]; exact hgt
  have h2q_cop : Nat.Coprime (2 ^ s) (q ^ ell) := by
    have h2q : Nat.Coprime 2 q := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact fun hd => (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr hd)
    exact h2q.pow s ell
  have hUV_cop : Nat.Coprime U V := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hU_def, hV_def, max_eq_right hlt.le, min_eq_left hlt.le]; exact h2q_cop.symm
    · rw [hU_def, hV_def, max_eq_left hgt.le, min_eq_right hgt.le]; exact h2q_cop
  have hFpFh_cop : Nat.Coprime (lucasQuot U V p) (lucasQuot U V h) :=
    lucasQuot_coprime_40b hVU (by omega) (by omega) hUV_cop hph
  have hFp_dvd : lucasQuot U V p ∣ lucasQuot U V r :=
    ⟨lucasQuot (U ^ p) (V ^ p) h, lucasQuot_mul_eq_40b hVU p h⟩
  have hFh_dvd : lucasQuot U V h ∣ lucasQuot U V r := by
    rw [hr_def, mul_comm]
    exact ⟨lucasQuot (U ^ h) (V ^ h) p, lucasQuot_mul_eq_40b hVU h p⟩
  have hprod_dvd : lucasQuot U V p * lucasQuot U V h ∣ lucasQuot U V r :=
    hFpFh_cop.mul_dvd_of_dvd_of_dvd hFp_dvd hFh_dvd
  set Fp := lucasQuot U V p with hFp_def
  set Fh := lucasQuot U V h with hFh_def
  set Fr := lucasQuot U V r with hFr_def
  set G := Fr / (Fp * Fh) with hG_def
  have hFr_eq : Fr = Fp * Fh * G := (Nat.mul_div_cancel' hprod_dvd).symm
  have hFp_pos : 0 < Fp := lucasQuot_pos_40b hVU (by omega)
  have hFh_pos : 0 < Fh := lucasQuot_pos_40b hVU (by omega)
  have hFr_pos : 0 < Fr := lucasQuot_pos_40b hVU (by rw [hr_def]; nlinarith)
  have hG_pos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h0 | hpG
    · rw [h0, mul_zero] at hFr_eq; omega
    · exact hpG
  have hw_len : w.length = r * ell := flatten_range_length_40b B ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s := flatten_range_sum_40b B s (fun i => (hB i).2) r
  -- Compute |cycD q w| = (U - V) * Fp * Fh * G
  have hD_nat : (cycD (q : ℤ) w).natAbs = (U - V) * Fp * Fh * G := by
    have hD_abs : (cycD (q : ℤ) w).natAbs = U ^ r - V ^ r := by
      unfold cycD
      rw [hw_sum, hw_len]
      have h2r : (2 : ℤ) ^ (r * s) = ((2 ^ s : ℕ) : ℤ) ^ r := by
        rw [mul_comm r s, pow_mul]; push_cast; rfl
      have hqr : (q : ℤ) ^ (r * ell) = ((q ^ ell : ℕ) : ℤ) ^ r := by
        rw [mul_comm r ell, pow_mul]; push_cast; rfl
      rw [h2r, hqr]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hU_eq : U = q ^ ell := max_eq_right hlt.le
        have hV_eq : V = 2 ^ s := min_eq_left hlt.le
        rw [hU_eq, hV_eq]
        have hsub : ((2 ^ s : ℕ) : ℤ) ^ r - ((q ^ ell : ℕ) : ℤ) ^ r =
            -(((q ^ ell) ^ r - (2 ^ s) ^ r : ℕ) : ℤ) := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hlt.le r)]; push_cast; ring
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      · have hU_eq : U = 2 ^ s := max_eq_left hgt.le
        have hV_eq : V = q ^ ell := min_eq_right hgt.le
        rw [hU_eq, hV_eq]
        have hsub : ((2 ^ s : ℕ) : ℤ) ^ r - ((q ^ ell : ℕ) : ℤ) ^ r =
            (((2 ^ s) ^ r - (q ^ ell) ^ r : ℕ) : ℤ) := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hgt.le r)]; push_cast; rfl
        rw [hsub, Int.natAbs_natCast]
    rw [hD_abs, ← lucasQuot_mul_sub_40b hVU.le r, ← hFr_def, hFr_eq]; ring
  -- Helper: symmetric Lucas quotient identity for (2^s, q^ell) vs (U, V)
  have hlucas_sym : ∀ k a : ℕ, lucasQuot ((2 ^ s) ^ k) ((q ^ ell) ^ k) a = lucasQuot (U ^ k) (V ^ k) a := by
    intro k a
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hU_def, hV_def, max_eq_right hlt.le, min_eq_left hlt.le, lucasQuot_comm]
    · rw [hU_def, hV_def, max_eq_left hgt.le, min_eq_right hgt.le]
  -- Evaluate the three geometric sums in cycQ q w
  have hsum_all : ∑ i ∈ Finset.range r, ((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i =
      (Fr : ℤ) := by
    have h1 : (lucasQuot (2 ^ s) (q ^ ell) r : ℤ) = (Fr : ℤ) := by
      have := hlucas_sym 1 r; simp only [pow_one] at this; exact_mod_cast this
    rw [← h1]
    unfold lucasQuot; push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum_div : ∀ (a b : ℕ), 1 ≤ a → r = a * b →
      ∑ i ∈ Finset.range r,
          ((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i *
            (if i % a = 0 then (1 : ℤ) else 0) =
        ((q ^ ell : ℕ) : ℤ) ^ (a - 1) * (lucasQuot (U ^ a) (V ^ a) b : ℤ) := by
    intro a b ha hrb
    have h1 : ∀ i ∈ Finset.range r,
        ((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i *
          (if i % a = 0 then (1 : ℤ) else 0) =
        if i % a = 0 then ((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i else 0 := by
      intro i _; split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (Finset.range r).filter (fun i => i % a = 0) =
        (Finset.range b).image (fun m => a * m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hir, hmod⟩
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
        refine ⟨m, ?_, rfl⟩
        rw [hrb] at hir; exact Nat.lt_of_mul_lt_mul_left hir
      · rintro ⟨m, hmb, rfl⟩
        exact ⟨by rw [hrb]; exact Nat.mul_lt_mul_of_pos_left hmb ha, Nat.mul_mod_right a m⟩
    rw [hfilt, Finset.sum_image (fun m₁ _ m₂ _ heq => Nat.eq_of_mul_eq_mul_left ha heq),
      ← hlucas_sym a b]
    unfold lucasQuot; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    have hexp : r - 1 - a * m = (a - 1) + a * (b - 1 - m) := by
      have : a * m + a ≤ a * b := by rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left a hm'
      rw [hrb, Nat.mul_sub, Nat.mul_sub, mul_one]; omega
    rw [hexp, pow_add, pow_mul, pow_mul]; ring
  have hFh_G : lucasQuot (U ^ p) (V ^ p) h = Fh * G := by
    apply Nat.eq_of_mul_eq_mul_left hFp_pos
    rw [← lucasQuot_mul_eq_40b hVU p h, ← hr_def, ← hFr_def, hFr_eq]; ring
  have hFp_G : lucasQuot (U ^ h) (V ^ h) p = Fp * G := by
    apply Nat.eq_of_mul_eq_mul_left hFh_pos
    rw [← lucasQuot_mul_eq_40b hVU h p, mul_comm h p, ← hr_def, ← hFr_def, hFr_eq]; ring
  set Qred : ℤ :=
    Q0 * (Fp : ℤ) * (Fh : ℤ) +
    cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ) +
    ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ) with hQred_def
  have hQw_eq : cycQ (q : ℤ) w = (G : ℤ) * Qred := by
    dsimp only [w]
    rw [cycQ_flatten_uniform_gen (q : ℤ) B ell s hB r]
    have hrew : ∀ i ∈ Finset.range r,
        ((q : ℤ) ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ (q : ℤ) (B i) =
          Q0 * (((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i) +
          cp * (((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i *
            (if i % p = 0 then (1 : ℤ) else 0)) +
          ch * (((q ^ ell : ℕ) : ℤ) ^ (r - 1 - i) * ((2 ^ s : ℕ) : ℤ) ^ i *
            (if i % h = 0 then (1 : ℤ) else 0)) := by
      intro i _; rw [hQ_block i]; push_cast; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_all, hsum_div p h (by omega) rfl, hsum_div h p (by omega) (mul_comm p h),
      hFr_eq, hFh_G, hFp_G]
    dsimp only [Qred]; push_cast; ring
  -- Reduce redDenom (q : ℤ) w = M / gcd(M, Qred.natAbs)
  set M := (U - V) * Fp * Fh with hM_def
  have hred_eq : redDenom (q : ℤ) w = M / Nat.gcd M Qred.natAbs := by
    unfold redDenom
    rw [hD_nat, hQw_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm M G, Nat.gcd_mul_left,
      Nat.mul_div_mul_left _ _ hG_pos]
  -- Part 1: Upper divisibility redDenom q w ∣ M
  have hupper : redDenom (q : ℤ) w ∣ M := by
    rw [hred_eq]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M Qred.natAbs)
  -- Part 2: Lower divisibility Fp * Fh ∣ (cp_core * ch_core) * redDenom q w
  have hFp_cop_q : Nat.Coprime Fp (q ^ ell) := by
    have hb := lucasQuot_coprime_bases hVU (by omega : 1 ≤ p) hUV_cop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hU : q ^ ell = U := (max_eq_right hlt.le).symm
      rw [hU]; exact hb.1
    · have hV : q ^ ell = V := (min_eq_right hgt.le).symm
      rw [hV]; exact hb.2
  have hFh_cop_q : Nat.Coprime Fh (q ^ ell) := by
    have hb := lucasQuot_coprime_bases hVU (by omega : 1 ≤ h) hUV_cop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hU : q ^ ell = U := (max_eq_right hlt.le).symm
      rw [hU]; exact hb.1
    · have hV : q ^ ell = V := (min_eq_right hgt.le).symm
      rw [hV]; exact hb.2
  set g_red := Nat.gcd M Qred.natAbs with hg_def
  have hred_mul_g : redDenom (q : ℤ) w * g_red = M := by
    rw [hred_eq]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left M Qred.natAbs)
  -- Show Fp ∣ cp_core * redDenom q w
  have hFp_dvd_red : Fp ∣ cp_core * redDenom (q : ℤ) w := by
    set dp := Nat.gcd Fp g_red with hdp_def
    have hdp_pos : 0 < dp := Nat.gcd_pos_of_pos_left g_red hFp_pos
    have hdp_Fp : dp ∣ Fp := Nat.gcd_dvd_left Fp g_red
    have hdp_g : dp ∣ g_red := Nat.gcd_dvd_right Fp g_red
    have hdp_Qred : dp ∣ Qred.natAbs := dvd_trans hdp_g (Nat.gcd_dvd_right M Qred.natAbs)
    have hdp_cp_term : dp ∣ (cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ)).natAbs := by
      have hd1 : (dp : ℤ) ∣ Qred := Int.natCast_dvd.mpr hdp_Qred
      have hdFp : (dp : ℤ) ∣ (Fp : ℤ) := Int.natCast_dvd_natCast.mpr hdp_Fp
      have hd2 : (dp : ℤ) ∣ Q0 * (Fp : ℤ) * (Fh : ℤ) + ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ) :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdFp _) _) (dvd_mul_of_dvd_right hdFp _)
      have hd3 : (dp : ℤ) ∣ cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ) := by
        have hrew : cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ) =
            Qred - (Q0 * (Fp : ℤ) * (Fh : ℤ) + ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ)) := by
          dsimp only [Qred]; ring
        rw [hrew]; exact dvd_sub hd1 hd2
      exact Int.natCast_dvd.mp hd3
    have hdp_cp_core : dp ∣ cp_core := by
      rw [hcp_fac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at hdp_cp_term
      have hcop_all : Nat.Coprime dp (cp_unit.natAbs * (q ^ ell) ^ (p - 1) * Fh) := by
        have hc1 := hcp_cop.coprime_dvd_left hdp_Fp
        have hc2 := (hFp_cop_q.pow_right (p - 1)).coprime_dvd_left hdp_Fp
        have hc3 := hFpFh_cop.coprime_dvd_left hdp_Fp
        exact (hc1.mul_right hc2).mul_right hc3
      have hrew : cp_core * cp_unit.natAbs * (q ^ ell) ^ (p - 1) * Fh =
          (cp_unit.natAbs * (q ^ ell) ^ (p - 1) * Fh) * cp_core := by ring
      rw [hrew] at hdp_cp_term
      exact hcop_all.dvd_of_dvd_mul_left hdp_cp_term
    have hFp_div_dvd : Fp / dp ∣ redDenom (q : ℤ) w := by
      have hFp_M : Fp ∣ redDenom (q : ℤ) w * g_red := by
        rw [hred_mul_g, hM_def]; exact ⟨(U - V) * Fh, by ring⟩
      have hdiv_dvd : Fp / dp ∣ redDenom (q : ℤ) w * (g_red / dp) := by
        rcases hFp_M with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hdp_pos
        calc dp * (redDenom (q : ℤ) w * (g_red / dp))
            = redDenom (q : ℤ) w * (dp * (g_red / dp)) := by ring
          _ = redDenom (q : ℤ) w * g_red := by rw [Nat.mul_div_cancel' hdp_g]
          _ = Fp * k := hk
          _ = (dp * (Fp / dp)) * k := by rw [Nat.mul_div_cancel' hdp_Fp]
          _ = dp * (Fp / dp * k) := by ring
      have hcop_div : Nat.Coprime (Fp / dp) (g_red / dp) :=
        Nat.coprime_div_gcd_div_gcd hdp_pos
      exact hcop_div.dvd_of_dvd_mul_right hdiv_dvd
    calc Fp = dp * (Fp / dp) := (Nat.mul_div_cancel' hdp_Fp).symm
      _ ∣ cp_core * redDenom (q : ℤ) w := mul_dvd_mul hdp_cp_core hFp_div_dvd
  -- Symmetrically show Fh ∣ ch_core * redDenom q w
  have hFh_dvd_red : Fh ∣ ch_core * redDenom (q : ℤ) w := by
    set dh := Nat.gcd Fh g_red with hdh_def
    have hdh_pos : 0 < dh := Nat.gcd_pos_of_pos_left g_red hFh_pos
    have hdh_Fh : dh ∣ Fh := Nat.gcd_dvd_left Fh g_red
    have hdh_g : dh ∣ g_red := Nat.gcd_dvd_right Fh g_red
    have hdh_Qred : dh ∣ Qred.natAbs := dvd_trans hdh_g (Nat.gcd_dvd_right M Qred.natAbs)
    have hdh_ch_term : dh ∣ (ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ)).natAbs := by
      have hd1 : (dh : ℤ) ∣ Qred := Int.natCast_dvd.mpr hdh_Qred
      have hdFh : (dh : ℤ) ∣ (Fh : ℤ) := Int.natCast_dvd_natCast.mpr hdh_Fh
      have hd2 : (dh : ℤ) ∣ Q0 * (Fp : ℤ) * (Fh : ℤ) + cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ) :=
        dvd_add (dvd_mul_of_dvd_right hdFh _) (dvd_mul_of_dvd_right hdFh _)
      have hd3 : (dh : ℤ) ∣ ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ) := by
        have hrew : ch * ((q ^ ell : ℕ) : ℤ) ^ (h - 1) * (Fp : ℤ) =
            Qred - (Q0 * (Fp : ℤ) * (Fh : ℤ) + cp * ((q ^ ell : ℕ) : ℤ) ^ (p - 1) * (Fh : ℤ)) := by
          dsimp only [Qred]; ring
        rw [hrew]; exact dvd_sub hd1 hd2
      exact Int.natCast_dvd.mp hd3
    have hdh_ch_core : dh ∣ ch_core := by
      rw [hch_fac, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at hdh_ch_term
      have hcop_all : Nat.Coprime dh (ch_unit.natAbs * (q ^ ell) ^ (h - 1) * Fp) := by
        have hc1 := hch_cop.coprime_dvd_left hdh_Fh
        have hc2 := (hFh_cop_q.pow_right (h - 1)).coprime_dvd_left hdh_Fh
        have hc3 := hFpFh_cop.symm.coprime_dvd_left hdh_Fh
        exact (hc1.mul_right hc2).mul_right hc3
      have hrew : ch_core * ch_unit.natAbs * (q ^ ell) ^ (h - 1) * Fp =
          (ch_unit.natAbs * (q ^ ell) ^ (h - 1) * Fp) * ch_core := by ring
      rw [hrew] at hdh_ch_term
      exact hcop_all.dvd_of_dvd_mul_left hdh_ch_term
    have hFh_div_dvd : Fh / dh ∣ redDenom (q : ℤ) w := by
      have hFh_M : Fh ∣ redDenom (q : ℤ) w * g_red := by
        rw [hred_mul_g, hM_def]; exact ⟨(U - V) * Fp, by ring⟩
      have hdiv_dvd : Fh / dh ∣ redDenom (q : ℤ) w * (g_red / dh) := by
        rcases hFh_M with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hdh_pos
        calc dh * (redDenom (q : ℤ) w * (g_red / dh))
            = redDenom (q : ℤ) w * (dh * (g_red / dh)) := by ring
          _ = redDenom (q : ℤ) w * g_red := by rw [Nat.mul_div_cancel' hdh_g]
          _ = Fh * k := hk
          _ = (dh * (Fh / dh)) * k := by rw [Nat.mul_div_cancel' hdh_Fh]
          _ = dh * (Fh / dh * k) := by ring
      have hcop_div : Nat.Coprime (Fh / dh) (g_red / dh) :=
        Nat.coprime_div_gcd_div_gcd hdh_pos
      exact hcop_div.dvd_of_dvd_mul_right hdiv_dvd
    calc Fh = dh * (Fh / dh) := (Nat.mul_div_cancel' hdh_Fh).symm
      _ ∣ ch_core * redDenom (q : ℤ) w := mul_dvd_mul hdh_ch_core hFh_div_dvd
  have hlower : Fp * Fh ∣ (cp_core * ch_core) * redDenom (q : ℤ) w := by
    have h1 : Fp ∣ (cp_core * ch_core) * redDenom (q : ℤ) w := by
      have : (cp_core * ch_core) * redDenom (q : ℤ) w = ch_core * (cp_core * redDenom (q : ℤ) w) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hFp_dvd_red ch_core
    have h2 : Fh ∣ (cp_core * ch_core) * redDenom (q : ℤ) w := by
      have : (cp_core * ch_core) * redDenom (q : ℤ) w = cp_core * (ch_core * redDenom (q : ℤ) w) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hFh_dvd_red cp_core
    exact hFpFh_cop.mul_dvd_of_dvd_of_dvd h1 h2
  have _ := hell; have _ := hs; have _ := hq1
  exact ⟨hupper, hlower⟩

/-! ### General sharp upper and lower convergents to `log₂ q` for any odd `q > 1` -/

private lemma log2_odd_irrational {q : ℕ} (hq_odd : Odd q) (hq1 : 1 < q)
    (p : ℤ) (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * (Real.log (q : ℝ) / Real.log 2) ≠ (p : ℝ) := by
  intro heq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR1
  have h1 : (k : ℝ) * Real.log (q : ℝ) = (p : ℝ) * Real.log 2 := by
    have hmul := congrArg (· * Real.log 2) heq
    rw [mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at hmul
    exact hmul
  have hp_pos : (0 : ℝ) < p := by
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    nlinarith [mul_pos hkR hlogq]
  have hpZ : 0 < p := by exact_mod_cast hp_pos
  set m : ℕ := p.toNat with hm_def
  have hm_eq : (m : ℤ) = p := Int.toNat_of_nonneg hpZ.le
  have hm_pos : 0 < m := by omega
  have h2 : Real.exp ((k : ℝ) * Real.log (q : ℝ)) = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [h1, ← hm_eq]; simp
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by linarith),
    Real.exp_log (by norm_num)] at h2
  have hnat : q ^ k = 2 ^ m := by exact_mod_cast h2
  have hodd : Odd (q ^ k) := hq_odd.pow
  have hev : Even (2 ^ m) := even_two.pow_of_ne_zero hm_pos.ne'
  rw [hnat] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma exists_pigeonhole_step {q : ℕ} (hq_odd : Odd q) (hq1 : 1 < q)
    (M : ℕ) (hM : 2 ≤ M) :
    ∃ (d : ℕ) (n : ℤ) (δ : ℝ), 0 < d ∧ δ ≠ 0 ∧ |δ| < 1 / (M : ℝ) ∧
      (d : ℝ) * (Real.log (q : ℝ) / Real.log 2) = (n : ℝ) + δ := by
  set α : ℝ := Real.log (q : ℝ) / Real.log 2 with hα_def
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let bucket : ℕ → ℕ := fun k => ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋.toNat
  have hmaps : ∀ k ∈ Finset.range (M + 1), bucket k ∈ Finset.range M := by
    intro k _
    rw [Finset.mem_range]
    have hf1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
    have hf0 : 0 ≤ Int.fract ((k : ℝ) * α) := Int.fract_nonneg _
    have hlt : (M : ℝ) * Int.fract ((k : ℝ) * α) < (M : ℝ) := by nlinarith
    have hfl : ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋ < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
    have hnn : 0 ≤ ⌊(M : ℝ) * Int.fract ((k : ℝ) * α)⌋ := Int.floor_nonneg.mpr (mul_nonneg hMR.le hf0)
    dsimp only [bucket]; omega
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨a₁, _, a₂, _, hne, hbeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨k₁, k₂, hlt_k, hb_eq⟩ : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ bucket k₁ = bucket k₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₁, a₂, h, hbeq⟩
    · exact ⟨a₂, a₁, h, hbeq.symm⟩
  set d : ℕ := k₂ - k₁
  have hd_pos : 0 < d := by omega
  set δ : ℝ := Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α)
  have hδ_abs : |δ| < 1 / (M : ℝ) := by
    have hfl_eq : ⌊(M : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ = ⌊(M : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ := by
      have hnn1 := Int.floor_nonneg.mpr (mul_nonneg hMR.le (Int.fract_nonneg ((k₁ : ℝ) * α)))
      have hnn2 := Int.floor_nonneg.mpr (mul_nonneg hMR.le (Int.fract_nonneg ((k₂ : ℝ) * α)))
      dsimp only [bucket] at hb_eq; omega
    have h1a := Int.floor_le ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h1b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₁ : ℝ) * α))
    have h2a := Int.floor_le ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    have h2b := Int.lt_floor_add_one ((M : ℝ) * Int.fract ((k₂ : ℝ) * α))
    rw [hfl_eq] at h1a h1b
    have hMδ : |(M : ℝ) * δ| < 1 := by rw [abs_lt]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hMR] at hMδ
    rw [lt_div_iff₀ hMR]; linarith
  set n : ℤ := ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋
  have hdα : (d : ℝ) * α = (n : ℝ) + δ := by
    have hdR : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by exact_mod_cast Nat.cast_sub hlt_k.le
    rw [hdR, Int.cast_sub]
    have h1 := Int.floor_add_fract ((k₁ : ℝ) * α)
    have h2 := Int.floor_add_fract ((k₂ : ℝ) * α)
    linarith
  have hδ_ne : δ ≠ 0 := by
    intro h0; rw [h0, add_zero] at hdα
    exact log2_odd_irrational hq_odd hq1 n d hd_pos hdα
  exact ⟨d, n, δ, hd_pos, hδ_ne, hδ_abs, hdα⟩

/-- Infinitely many arbitrarily sharp **upper** convergents `q^ℓ < 2^s` with `2^{r s} < 2 * q^{r ℓ}`
for any odd `q > 1`. -/
private lemma exists_large_upper_convergent_gen {q : ℕ} (hq_odd : Odd q) (hq1 : 1 < q)
    (r : ℕ) (hr : 1 ≤ r) (L₀ : ℕ) :
    ∃ ℓ s : ℕ, L₀ ≤ ℓ ∧ q ^ ℓ < 2 ^ s ∧ 2 ^ (r * s) < 2 * q ^ (r * ℓ) := by
  set α : ℝ := Real.log (q : ℝ) / Real.log 2 with hα_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR1
  have hα_pos : 0 < α := div_pos hlogq hlog2
  set M : ℕ := max r 2
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_ge_r : r ≤ M := le_max_left _ _
  obtain ⟨d, n, δ, hd_pos, hδ_ne, hδ_abs, hdα⟩ := exists_pigeonhole_step hq_odd hq1 M hM_ge2
  set L₁ : ℕ := max L₀ 1
  have hL₁_pos : 0 < L₁ := by omega
  set u₀ : ℝ := Int.fract ((L₁ : ℝ) * α)
  have hu₀_pos : 0 < u₀ := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
    have hfl := Int.floor_add_fract ((L₁ : ℝ) * α)
    rw [show Int.fract ((L₁ : ℝ) * α) = 0 from h0.symm, add_zero] at hfl
    exact log2_odd_irrational hq_odd hq1 ⌊(L₁ : ℝ) * α⌋ L₁ hL₁_pos hfl.symm
  have hu₀_lt1 : u₀ < 1 := Int.fract_lt_one _
  obtain ⟨ℓ, s, hℓ_ge, hlow, hhigh⟩ :
      ∃ ℓ s : ℕ, L₁ ≤ ℓ ∧ 0 < (s : ℝ) - (ℓ : ℝ) * α ∧ (s : ℝ) - (ℓ : ℝ) * α < 1 / (M : ℝ) := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · set δ' : ℝ := -δ
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < 1 / (M : ℝ) := by rw [abs_of_neg hδ_neg] at hδ_abs; linarith
      set m : ℕ := ⌊u₀ / δ'⌋.toNat + 1
      have hm_fl_nn : 0 ≤ ⌊u₀ / δ'⌋ := Int.floor_nonneg.mpr (div_nonneg hu₀_pos.le hδ'_pos.le)
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (⌊u₀ / δ'⌋ : ℝ) := by
        have : m - 1 = ⌊u₀ / δ'⌋.toNat := by omega
        rw [this, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m - 1 : ℝ) * δ' ≤ u₀ := by
        have h2 : (m - 1 : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [h2, hm_cast]; exact (le_div_iff₀ hδ'_pos).mp (Int.floor_le _)
      have hm_gt : u₀ < (m : ℝ) * δ' := by
        have h2 : (m : ℝ) = (⌊u₀ / δ'⌋ : ℝ) + 1 := by
          have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          rw [this, hm_cast]
        rw [h2]; exact (div_lt_iff₀ hδ'_pos).mp (Int.lt_floor_add_one _)
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n
      have hdiff : (sZ : ℝ) - (ℓ : ℝ) * α = (m : ℝ) * δ' - u₀ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hsZ_nat : 0 < sZ := by
        have : (0 : ℝ) < (sZ : ℝ) := by
          have hℓp : (0 : ℝ) < (ℓ : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) hα_pos
          linarith
        exact_mod_cast this
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩ <;>
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
    · have hδ_lt : δ < 1 / (M : ℝ) := by rw [abs_of_pos hδ_pos] at hδ_abs; exact hδ_abs
      set m : ℕ := ⌊(1 - u₀) / δ⌋.toNat
      have hm_fl_nn : 0 ≤ ⌊(1 - u₀) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hδ_pos.le)
      have hm_cast : (m : ℝ) = (⌊(1 - u₀) / δ⌋ : ℝ) := by
        rw [show m = ⌊(1 - u₀) / δ⌋.toNat from rfl, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m : ℝ) * δ ≤ 1 - u₀ := by rw [hm_cast]; exact (le_div_iff₀ hδ_pos).mp (Int.floor_le _)
      have hm_gt : 1 - u₀ < ((m : ℝ) + 1) * δ := by
        rw [hm_cast]; exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one _)
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n + 1
      have hdiff : (sZ : ℝ) - (ℓ : ℝ) * α = 1 - u₀ - (m : ℝ) * δ := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hdiff_pos : 0 < (sZ : ℝ) - (ℓ : ℝ) * α :=
        lt_of_le_of_ne (by linarith) fun h0 => log2_odd_irrational hq_odd hq1 sZ ℓ (by omega) (by linarith)
      have hsZ_nat : 0 < sZ := by
        have : (0 : ℝ) < (sZ : ℝ) := by
          have hℓp : (0 : ℝ) < (ℓ : ℝ) * α := mul_pos (by exact_mod_cast (by omega : 0 < ℓ)) hα_pos
          linarith
        exact_mod_cast this
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc]; exact hdiff_pos
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nat.le
        rw [hc, hdiff]; linarith
  have h1r : (s : ℝ) - (ℓ : ℝ) * α < 1 / (r : ℝ) := by
    have hMr : 1 / (M : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hr) (by exact_mod_cast hM_ge_r)
    linarith
  have hqlt2 : q ^ ℓ < 2 ^ s := by
    have hmul : (ℓ : ℝ) * Real.log (q : ℝ) < (s : ℝ) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right hlow hlog2
      rw [zero_mul, sub_mul, hα_def, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at this; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  have h2ltq : 2 ^ (r * s) < 2 * q ^ (r * ℓ) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hr_lt : (r : ℝ) * ((s : ℝ) - (ℓ : ℝ) * α) < 1 := by rwa [lt_div_iff₀ hrR, mul_comm] at h1r
    have hmul : ((r * s : ℕ) : ℝ) * Real.log 2 < Real.log 2 + ((r * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) := by
      have := mul_lt_mul_of_pos_right hr_lt hlog2
      rw [one_mul, mul_sub, sub_mul, hα_def] at this
      have hrew : (r : ℝ) * ((ℓ : ℝ) * (Real.log (q : ℝ) / Real.log 2)) * Real.log 2 =
          ((r * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) := by push_cast; field_simp [hlog2.ne']
      rw [hrew] at this; push_cast at this ⊢; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by linarith)] at hexp
    exact_mod_cast hexp
  exact ⟨ℓ, s, le_trans (le_max_left _ _) hℓ_ge, hqlt2, h2ltq⟩

/-- Infinitely many arbitrarily sharp **lower** convergents `2^s < q^ℓ` with `q^{r ℓ} < 2 * 2^{r s}`
for any odd `q > 1` (used for `3x - 1`). -/
private lemma exists_large_lower_convergent_gen {q : ℕ} (hq_odd : Odd q) (hq1 : 1 < q)
    (r : ℕ) (hr : 1 ≤ r) (L₀ : ℕ) :
    ∃ ℓ s : ℕ, L₀ ≤ ℓ ∧ 2 ^ s < q ^ ℓ ∧ q ^ (r * ℓ) < 2 * 2 ^ (r * s) := by
  set α : ℝ := Real.log (q : ℝ) / Real.log 2 with hα_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR1
  have hα_gt1 : 1 < α := by
    rw [hα_def, one_lt_div hlog2]
    have hq2 : (2 : ℝ) < (q : ℝ) := by
      have : 3 ≤ q := by rcases hq_odd with ⟨t, rfl⟩; omega
      exact_mod_cast (show 2 < q by omega)
    exact Real.log_lt_log (by norm_num) hq2
  set M : ℕ := max r 2
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_ge_r : r ≤ M := le_max_left _ _
  obtain ⟨d, n, δ, hd_pos, hδ_ne, hδ_abs, hdα⟩ := exists_pigeonhole_step hq_odd hq1 M hM_ge2
  set L₁ : ℕ := max L₀ 1
  have hL₁_pos : 0 < L₁ := by omega
  set u₀ : ℝ := Int.fract ((L₁ : ℝ) * α)
  have hu₀_pos : 0 < u₀ := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_
    have hfl := Int.floor_add_fract ((L₁ : ℝ) * α)
    rw [show Int.fract ((L₁ : ℝ) * α) = 0 from h0.symm, add_zero] at hfl
    exact log2_odd_irrational hq_odd hq1 ⌊(L₁ : ℝ) * α⌋ L₁ hL₁_pos hfl.symm
  have hu₀_lt1 : u₀ < 1 := Int.fract_lt_one _
  obtain ⟨ℓ, s, hℓ_ge, hlow, hhigh⟩ :
      ∃ ℓ s : ℕ, L₁ ≤ ℓ ∧ 0 < (ℓ : ℝ) * α - (s : ℝ) ∧ (ℓ : ℝ) * α - (s : ℝ) < 1 / (M : ℝ) := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · -- δ < 0: step down by δ' = -δ ∈ (0, 1/M) via m = ⌊u₀ / δ'⌋
      set δ' : ℝ := -δ
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < 1 / (M : ℝ) := by rw [abs_of_neg hδ_neg] at hδ_abs; linarith
      set m : ℕ := ⌊u₀ / δ'⌋.toNat
      have hm_fl_nn : 0 ≤ ⌊u₀ / δ'⌋ := Int.floor_nonneg.mpr (div_nonneg hu₀_pos.le hδ'_pos.le)
      have hm_cast : (m : ℝ) = (⌊u₀ / δ'⌋ : ℝ) := by
        rw [show m = ⌊u₀ / δ'⌋.toNat from rfl, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m : ℝ) * δ' ≤ u₀ := by rw [hm_cast]; exact (le_div_iff₀ hδ'_pos).mp (Int.floor_le _)
      have hm_gt : u₀ < ((m : ℝ) + 1) * δ' := by
        rw [hm_cast]; exact (div_lt_iff₀ hδ'_pos).mp (Int.lt_floor_add_one _)
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n
      have hdiff : (ℓ : ℝ) * α - (sZ : ℝ) = u₀ - (m : ℝ) * δ' := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hdiff_pos : 0 < (ℓ : ℝ) * α - (sZ : ℝ) :=
        lt_of_le_of_ne (by linarith) fun h0 => log2_odd_irrational hq_odd hq1 sZ ℓ (by omega) (by linarith)
      have hsZ_nn : 0 ≤ sZ := by
        have hℓge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        have h1M : 1 / (M : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < M))]
          exact_mod_cast (by omega : 1 ≤ M)
        have : (0 : ℝ) < (sZ : ℝ) := by nlinarith
        exact_mod_cast this.le
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nn
        rw [hc]; exact hdiff_pos
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nn
        rw [hc, hdiff]; linarith
    · -- δ > 0: step up past 1 via m = ⌊(1 - u₀) / δ⌋ + 1
      have hδ_lt : δ < 1 / (M : ℝ) := by rw [abs_of_pos hδ_pos] at hδ_abs; exact hδ_abs
      set m : ℕ := ⌊(1 - u₀) / δ⌋.toNat + 1
      have hm_fl_nn : 0 ≤ ⌊(1 - u₀) / δ⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hδ_pos.le)
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (⌊(1 - u₀) / δ⌋ : ℝ) := by
        have : m - 1 = ⌊(1 - u₀) / δ⌋.toNat := by omega
        rw [this, ← Int.cast_natCast, Int.toNat_of_nonneg hm_fl_nn]
      have hm_le : (m - 1 : ℝ) * δ ≤ 1 - u₀ := by
        have h2 : (m - 1 : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [h2, hm_cast]; exact (le_div_iff₀ hδ_pos).mp (Int.floor_le _)
      have hm_gt : 1 - u₀ < (m : ℝ) * δ := by
        have h2 : (m : ℝ) = (⌊(1 - u₀) / δ⌋ : ℝ) + 1 := by
          have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
          rw [this, hm_cast]
        rw [h2]; exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one _)
      set ℓ : ℕ := L₁ + m * d
      set sZ : ℤ := ⌊(L₁ : ℝ) * α⌋ + (m : ℤ) * n + 1
      have hdiff : (ℓ : ℝ) * α - (sZ : ℝ) = u₀ + (m : ℝ) * δ - 1 := by
        have hL1 := Int.floor_add_fract ((L₁ : ℝ) * α)
        dsimp only [ℓ, sZ]; push_cast; rw [add_mul, mul_assoc, hdα]; linarith
      have hsZ_nn : 0 ≤ sZ := by
        have hℓge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        have h1M : 1 / (M : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < M))]
          exact_mod_cast (by omega : 1 ≤ M)
        have : (0 : ℝ) < (sZ : ℝ) := by nlinarith
        exact_mod_cast this.le
      refine ⟨ℓ, sZ.toNat, by omega, ?_, ?_⟩ <;>
      · have hc : ((sZ.toNat : ℕ) : ℝ) = (sZ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hsZ_nn
        rw [hc, hdiff]; linarith
  have h1r : (ℓ : ℝ) * α - (s : ℝ) < 1 / (r : ℝ) := by
    have hMr : 1 / (M : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hr) (by exact_mod_cast hM_ge_r)
    linarith
  have h2ltq : 2 ^ s < q ^ ℓ := by
    have hmul : (s : ℝ) * Real.log 2 < (ℓ : ℝ) * Real.log (q : ℝ) := by
      have := mul_lt_mul_of_pos_right hlow hlog2
      rw [zero_mul, sub_mul, hα_def, mul_assoc, div_mul_cancel₀ _ hlog2.ne'] at this; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by linarith)] at hexp
    exact_mod_cast hexp
  have hqlt2 : q ^ (r * ℓ) < 2 * 2 ^ (r * s) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hr_lt : (r : ℝ) * ((ℓ : ℝ) * α - (s : ℝ)) < 1 := by rwa [lt_div_iff₀ hrR, mul_comm] at h1r
    have hmul : ((r * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) < Real.log 2 + ((r * s : ℕ) : ℝ) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right hr_lt hlog2
      rw [one_mul, mul_sub, sub_mul, hα_def] at this
      have hrew : (r : ℝ) * ((ℓ : ℝ) * (Real.log (q : ℝ) / Real.log 2)) * Real.log 2 =
          ((r * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) := by push_cast; field_simp [hlog2.ne']
      rw [hrew] at this; push_cast at this ⊢; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by linarith),
      Real.exp_log (by norm_num)] at hexp
    exact_mod_cast hexp
  exact ⟨ℓ, s, le_trans (le_max_left _ _) hℓ_ge, h2ltq, hqlt2⟩

end Pillar2SharedAlgebra

/-! ## Pillar 2A — Unbounded Denominator Growth Along Wave 39B's `3x+1` `D^{1 - o(1)}` Family -/

section Pillar2AUnboundedDenomGrowth

private lemma floorSuffix_specs_40b {ell s : ℕ} (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) :
    (floorSuffix ell s).length = ell - 6 ∧
    (floorSuffix ell s).sum = s - 9 ∧
    (∀ v ∈ floorSuffix ell s, 1 ≤ v) := by
  have htake : ∀ k ≤ ell - 6, ((floorSuffix ell s).take k).sum = k * (s - 9) / (ell - 6) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < (floorSuffix ell s).length := by simp [floorSuffix]; omega
      rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
      simp only [floorSuffix, List.getElem_map, List.getElem_range]
      have hmono : k * (s - 9) / (ell - 6) ≤ (k + 1) * (s - 9) / (ell - 6) :=
        Nat.div_le_div_right (Nat.mul_le_mul_right (s - 9) (Nat.le_succ k))
      omega
  refine ⟨by simp [floorSuffix], ?_, ?_⟩
  · have h := htake (ell - 6) le_rfl
    rw [List.take_of_length_le (by simp [floorSuffix])] at h
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · intro v hv
    simp only [floorSuffix, List.mem_map, List.mem_range] at hv
    obtain ⟨k, _, rfl⟩ := hv
    have h1 : k * (s - 9) + (ell - 6) ≤ (k + 1) * (s - 9) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (by omega) _
    have h2 : k * (s - 9) / (ell - 6) + 1 ≤ (k + 1) * (s - 9) / (ell - 6) := by
      have := Nat.div_le_div_right (c := ell - 6) h1
      rwa [Nat.add_div_right _ (by omega)] at this
    omega

private lemma interlacedBlock_specs_40b {ell s p h : ℕ} (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) (i : ℕ) :
    (interlacedBlock ell s p h i).length = ell ∧
    (interlacedBlock ell s p h i).sum = s ∧
    (∀ v ∈ interlacedBlock ell s p h i, 1 ≤ v) := by
  obtain ⟨hfl, hfs, hfp⟩ := floorSuffix_specs_40b hell hs
  have hpref : ∀ dp dh, (rectPrefix dp dh).length = 6 ∧ (rectPrefix dp dh).sum = 9 ∧
      (∀ v ∈ rectPrefix dp dh, 1 ≤ v) := by decide
  obtain ⟨hpl, hps, hpp⟩ := hpref (decide (i % p = 0)) (decide (i % h = 0))
  unfold interlacedBlock
  refine ⟨by rw [List.length_append, hpl, hfl]; omega,
    by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
  rcases List.mem_append.mp hv with h1 | h2
  · exact hpp v h1
  · exact hfp v h2

private lemma strictRaneyInterlaced_both_bounds {ell s p h : ℕ}
    (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) (hp : 2 ≤ p) (hh : 2 ≤ h) (hph : Nat.Coprime p h)
    (hne : 2 ^ s ≠ 3 ^ ell) :
    let U := max (2 ^ s) (3 ^ ell)
    let V := min (2 ^ s) (3 ^ ell)
    let a := strictRaneyInterlaced ell s p h
    redDenom 3 a ∣ (U - V) * lucasQuot U V p * lucasQuot U V h ∧
    lucasQuot U V p * lucasQuot U V h ∣ 5771 * redDenom 3 a ∧
    U ^ (p + h - 2) ≤ 5771 * redDenom 3 a := by
  dsimp only
  set U := max (2 ^ s) (3 ^ ell) with hU_def
  set V := min (2 ^ s) (3 ^ ell) with hV_def
  have hB : ∀ i, (interlacedBlock ell s p h i).length = ell ∧
      (interlacedBlock ell s p h i).sum = s := fun i =>
    ⟨(interlacedBlock_specs_40b hell hs i).1, (interlacedBlock_specs_40b hell hs i).2.1⟩
  have hw_pos : ∀ v ∈ interlacedWord ell s p h, 1 ≤ v := by
    intro v hv
    simp only [interlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (interlacedBlock_specs_40b hell hs i).2.2 v hvl
  have hw_ne : interlacedWord ell s p h ≠ [] := by
    have hlen : (interlacedWord ell s p h).length = p * h * ell :=
      flatten_range_length_40b (interlacedBlock ell s p h) ell (fun i => (hB i).1) (p * h)
    exact List.ne_nil_of_length_pos (by
      rw [hlen]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  have hrot : redDenom 3 (strictRaneyInterlaced ell s p h) =
      redDenom 3 (interlacedWord ell s p h) :=
    redDenom_rotate (interlacedWord ell s p h) hw_ne hw_pos 4
  rw [hrot]
  obtain ⟨hfl, _, _⟩ := floorSuffix_specs_40b hell hs
  set Q0 : ℤ := 3 ^ (ell - 6) * 977 + 2 ^ 9 * cycQ 3 (floorSuffix ell s) with hQ0_def
  set cp : ℤ := 398 * 3 ^ (ell - 6) with hcp_def
  set ch : ℤ := 174 * 3 ^ (ell - 6) with hch_def
  have hQ_block : ∀ i : ℕ, cycQ (3 : ℤ) (interlacedBlock ell s p h i) =
      Q0 + (if i % p = 0 then cp else 0) + (if i % h = 0 then ch else 0) := by
    intro i
    unfold interlacedBlock
    rw [cycQ_append_gen, hfl]
    have hpsum : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 9 := by
      cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
    rw [hpsum]
    obtain ⟨h00, h10, h01, h11, _⟩ := rectPrefix_additive_rectangle
    by_cases h1 : i % p = 0 <;> by_cases h2 : i % h = 0
    · simp only [h1, h2, decide_true, ↓reduceIte, h11, hQ0_def, hcp_def, hch_def]; ring
    · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h10, hQ0_def, hcp_def]; ring
    · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h01, hQ0_def, hch_def]; ring
    · simp only [h1, h2, decide_false, ↓reduceIte, h00, hQ0_def]; ring
  have hVU : V < U := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hU_def, hV_def, max_eq_right hlt.le, min_eq_left hlt.le]; exact hlt
    · rw [hU_def, hV_def, max_eq_left hgt.le, min_eq_right hgt.le]; exact hgt
  have hUV_cop : Nat.Coprime U V := by
    have h23 : Nat.Coprime (2 ^ s) (3 ^ ell) := (by decide : Nat.Coprime 2 3).pow s ell
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hU_def, hV_def, max_eq_right hlt.le, min_eq_left hlt.le]; exact h23.symm
    · rw [hU_def, hV_def, max_eq_left hgt.le, min_eq_right hgt.le]; exact h23
  have hcop23 : ∀ j, 1 ≤ j → Nat.Coprime (lucasQuot U V j) 2 ∧ Nat.Coprime (lucasQuot U V j) 3 := by
    intro j hj
    have hb := lucasQuot_coprime_bases hVU hj hUV_cop
    have h2s : Nat.Coprime (lucasQuot U V j) (2 ^ s) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hV : 2 ^ s = V := (min_eq_left hlt.le).symm; rw [hV]; exact hb.2
      · have hU : 2 ^ s = U := (max_eq_left hgt.le).symm; rw [hU]; exact hb.1
    have h3e : Nat.Coprime (lucasQuot U V j) (3 ^ ell) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hU : 3 ^ ell = U := (max_eq_right hlt.le).symm; rw [hU]; exact hb.1
      · have hV : 3 ^ ell = V := (min_eq_right hgt.le).symm; rw [hV]; exact hb.2
    exact ⟨h2s.coprime_dvd_right (dvd_pow_self 2 (by omega)),
      h3e.coprime_dvd_right (dvd_pow_self 3 (by omega))⟩
  have hcp_cop : Nat.Coprime (lucasQuot U V p) ((2 : ℤ) * 3 ^ (ell - 6)).natAbs := by
    have hnat : ((2 : ℤ) * 3 ^ (ell - 6)).natAbs = 2 * 3 ^ (ell - 6) := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [hnat]
    exact (hcop23 p (by omega)).1.mul_right ((hcop23 p (by omega)).2.pow_right (ell - 6))
  have hch_cop : Nat.Coprime (lucasQuot U V h) ((6 : ℤ) * 3 ^ (ell - 6)).natAbs := by
    have hnat : ((6 : ℤ) * 3 ^ (ell - 6)).natAbs = 2 * 3 * 3 ^ (ell - 6) := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [hnat]
    exact ((hcop23 h (by omega)).1.mul_right (hcop23 h (by omega)).2).mul_right
      ((hcop23 h (by omega)).2.pow_right (ell - 6))
  have hsand := block_interlace_denom_sandwich (q := 3) (by decide) (by decide)
    (by omega) (by omega) hp hh hph hne (interlacedBlock ell s p h) hB Q0 cp ch hQ_block
    199 29 ((2 : ℤ) * 3 ^ (ell - 6)) ((6 : ℤ) * 3 ^ (ell - 6))
    (by dsimp only [cp]; ring) (by dsimp only [ch]; ring) hcp_cop hch_cop
  have h5771 : 199 * 29 = 5771 := by decide
  rw [h5771] at hsand
  refine ⟨hsand.1, hsand.2, ?_⟩
  have hpos_red : 0 < 5771 * redDenom 3 (interlacedWord ell s p h) := by
    have hD_pos : 0 < (cycD 3 (interlacedWord ell s p h)).natAbs := by
      have hneD : cycD 3 (interlacedWord ell s p h) ≠ 0 := by
        intro h0
        have hlen : (interlacedWord ell s p h).length = p * h * ell :=
          flatten_range_length_40b (interlacedBlock ell s p h) ell (fun i => (hB i).1) (p * h)
        have hsum : (interlacedWord ell s p h).sum = p * h * s :=
          flatten_range_sum_40b (interlacedBlock ell s p h) s (fun i => (hB i).2) (p * h)
        unfold cycD at h0
        rw [hlen, hsum] at h0
        have heqZ : (2 : ℤ) ^ (p * h * s) = (3 : ℤ) ^ (p * h * ell) := sub_eq_zero.mp h0
        have heqN : 2 ^ (p * h * s) = 3 ^ (p * h * ell) := by exact_mod_cast heqZ
        have hodd : Odd (3 ^ (p * h * ell)) := (by decide : Odd 3).pow
        have hev : Even (2 ^ (p * h * s)) :=
          even_two.pow_of_ne_zero (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)).ne'
        rw [← heqN] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) hev
      exact Int.natAbs_pos.mpr hneD
    have hg_le := Nat.le_of_dvd hD_pos (Nat.gcd_dvd_left (cycD 3 (interlacedWord ell s p h)).natAbs
      (cycQ 3 (interlacedWord ell s p h)).natAbs)
    have hg_pos := Nat.gcd_pos_of_pos_left (cycQ 3 (interlacedWord ell s p h)).natAbs hD_pos
    exact Nat.mul_pos (by decide) (Nat.div_pos hg_le hg_pos)
  have hle_prod : lucasQuot U V p * lucasQuot U V h ≤ 5771 * redDenom 3 (interlacedWord ell s p h) :=
    Nat.le_of_dvd hpos_red hsand.2
  calc U ^ (p + h - 2) = U ^ (p - 1) * U ^ (h - 1) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ lucasQuot U V p * lucasQuot U V h :=
        Nat.mul_le_mul (lucasQuot_ge_pow_40b U V (by omega)) (lucasQuot_ge_pow_40b U V (by omega))
    _ ≤ 5771 * redDenom 3 (interlacedWord ell s p h) := hle_prod

/-- **Pillar 2.3a — Exact Two-Sided Divisibility & Exponential Lower Bound Along Wave 39B's
`strictRaneyInterlaced` Family:**
For EVERY `(ℓ, s, p, h)` with `7 ≤ ℓ`, `ℓ + 3 ≤ s`, `2 ≤ p`, `2 ≤ h`, `Nat.Coprime p h`, and
`3^ℓ < 2^s`:
1. `redDenom 3 (strictRaneyInterlaced ℓ s p h) ∣ (2^s - 3^ℓ) * F_p * F_h`,
2. `F_p * F_h ∣ 5771 * redDenom 3 (strictRaneyInterlaced ℓ s p h)`,
3. `(2^s)^(p + h - 2) ≤ 5771 * redDenom 3 (strictRaneyInterlaced ℓ s p h)`! -/
theorem strict_raney_interlaced_denom_lower_bound {ell s p h : ℕ}
    (hell : 7 ≤ ell) (hs : ell + 3 ≤ s) (hp : 2 ≤ p) (hh : 2 ≤ h) (hph : Nat.Coprime p h)
    (hVU : 3 ^ ell < 2 ^ s) :
    redDenom 3 (strictRaneyInterlaced ell s p h) ∣
      (2 ^ s - 3 ^ ell) * lucasQuot (2 ^ s) (3 ^ ell) p * lucasQuot (2 ^ s) (3 ^ ell) h ∧
    lucasQuot (2 ^ s) (3 ^ ell) p * lucasQuot (2 ^ s) (3 ^ ell) h ∣
      5771 * redDenom 3 (strictRaneyInterlaced ell s p h) ∧
    (2 ^ s) ^ (p + h - 2) ≤ 5771 * redDenom 3 (strictRaneyInterlaced ell s p h) := by
  have h := strictRaneyInterlaced_both_bounds hell hs hp hh hph (ne_of_gt hVU)
  simpa [max_eq_left hVU.le, min_eq_right hVU.le] using h

/-- **Pillar 2.3b — Unbounded Denominator Growth Along the `D^{1 - o(1)}` Strict Raney Family:**
Proves BOTH:
1. Uniform divergence along Wave 39B's entire `strictRaneyInterlaced` family: for every threshold
   `M : ℕ`, once `ℓ ≥ max 7 (M + 14)` every valid family member `(ℓ, s, p, h)` satisfies
   `M < redDenom 3 (strictRaneyInterlaced ℓ s p h)`.
2. Simultaneous `D^{1 - o(1)}` collapse AND unbounded growth: for every `ε > 0`, `K₀ : ℕ`, and
   `M : ℕ`, there exist `K ≥ K₀` and a primitive strict Raney ceiling-corridor word `a` achieving
   `redDenom 3 a ≤ (cycD 3 a)^ε` (so `gcd(D, Q) ≥ D^{1 - ε}`) AND `M < redDenom 3 a` simultaneously.

This formally proves why the `D^{1 - o(1)}` cancellation family refutes `log b ≥ c K` WITHOUT
refuting `min_a b(a) → ∞`! -/
theorem strict_raney_interlacing_denom_still_diverges :
    (∀ M : ℕ, ∃ ell₀ : ℕ, ∀ ell s p h : ℕ, ell₀ ≤ ell → ell + 3 ≤ s →
      2 ≤ p → 2 ≤ h → Nat.Coprime p h → 3 ^ ell < 2 ^ s →
      M < redDenom 3 (strictRaneyInterlaced ell s p h)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
      IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧
      0 < cycD 3 a ∧
      M < redDenom 3 a ∧
      (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧
      (cycD 3 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)) := by
  constructor
  · intro M
    refine ⟨max 7 (M + 14), fun ell s p h hell hs hp hh hph hVU => ?_⟩
    have hell7 : 7 ≤ ell := le_trans (le_max_left _ _) hell
    have hlb := (strict_raney_interlaced_denom_lower_bound hell7 hs hp hh hph hVU).2.2
    have hph2 : 2 ≤ p + h - 2 := by omega
    have h2s_ge : 2 ^ (ell + 3) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have hpow_ge : 2 ^ (ell + 3) ≤ (2 ^ s) ^ (p + h - 2) := by
      calc 2 ^ (ell + 3) ≤ 2 ^ s := h2s_ge
        _ = (2 ^ s) ^ 1 := (pow_one _).symm
        _ ≤ (2 ^ s) ^ (p + h - 2) := Nat.pow_le_pow_right (by positivity) (by omega)
    have hlt_5771 : 5771 * M < 2 ^ (ell + 3) := by
      have h14 : M + 14 ≤ ell := le_trans (le_max_right _ _) hell
      have h213 : 5771 < 2 ^ 13 := by decide
      have hM_lt : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      have hpow_split : 2 ^ 13 * 2 ^ (M + 1) ≤ 2 ^ (ell + 3) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    omega
  · intro ε hε K₀ M
    -- Reuse the exact Wave 39B construction with ell ≥ max 15 (max K₀ (max h (M + 14)))!
    obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / ε)
    set p : ℕ := max 2 N0 with hp_def
    set h : ℕ := p + 1 with hh_def
    set r : ℕ := p * h with hr_def
    have hp2 : 2 ≤ p := le_max_left _ _
    have hh2 : 2 ≤ h := by omega
    have hph : Nat.Coprime p h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
    have hph_eps : ((p + h : ℕ) : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
      have hpR : (3 / ε) < (p : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
      have h3 : (3 : ℝ) < ε * (p : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hpR
      have hph_le : (p + h : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (show p + h ≤ 3 * p by omega)
      have hp2_le : (p : ℝ) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) := by
        have : p * p ≤ r - 1 := by rw [hr_def, hh_def, mul_add, mul_one]; omega
        simpa [sq] using (by exact_mod_cast this : ((p * p : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
      calc ((p + h : ℕ) : ℝ) = (p : ℝ) + (h : ℝ) := by push_cast; rfl
        _ ≤ 3 * (p : ℝ) := hph_le
        _ ≤ (ε * (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right h3.le (by positivity)
        _ = ε * (p : ℝ) ^ 2 := by ring
        _ ≤ ε * ((r - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hp2_le hε.le
    obtain ⟨ell, s, hell_ge, h3lt2, h2lt3⟩ :=
      exists_large_upper_convergent_gen (q := 3) (by decide) (by decide) r (by nlinarith)
        (max 15 (max K₀ (max h (M + 14))))
    have hell15 : 15 ≤ ell := le_trans (le_max_left _ _) hell_ge
    have hell_K0 : K₀ ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell_ge
    have hell_h : h ≤ ell :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
    have hell_M : M + 14 ≤ ell :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
    have h2s_lt : 2 ^ s < 2 * 3 ^ ell := by
      by_contra hge; push Not at hge
      have h1 : (2 * 3 ^ ell) ^ r ≤ (2 ^ s) ^ r := Nat.pow_le_pow_left hge r
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at h1
      have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have h2 : 2 * 3 ^ (r * ell) ≤ 2 ^ r * 3 ^ (r * ell) := Nat.mul_le_mul_right _ h2r
      omega
    have hlo : 3 * ell < 2 * s := by
      have h1 : 8 ^ ell < 9 ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
      have h2 : 9 ^ ell < 4 ^ s := by
        have := Nat.pow_lt_pow_left h3lt2 (n := 2) (by decide)
        rwa [← pow_mul, ← pow_mul, mul_comm ell 2, mul_comm s 2, pow_mul, pow_mul] at this
      have h3 : 2 ^ (3 * ell) < 2 ^ (2 * s) := by rw [pow_mul, pow_mul]; exact lt_trans h1 h2
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    have hhi : 3 * s < 5 * ell := by
      have h1 : (2 ^ s) ^ 5 < (2 * 3 ^ ell) ^ 5 := Nat.pow_lt_pow_left h2s_lt (by decide)
      rw [mul_pow, ← pow_mul, ← pow_mul] at h1
      have h243 : (3 ^ 5) ^ ell ≤ (2 ^ 8) ^ ell := Nat.pow_le_pow_left (by decide) ell
      rw [← pow_mul, ← pow_mul] at h243
      have h2 : 2 ^ (s * 5) < 2 ^ (5 + 8 * ell) := by
        rw [pow_add]
        calc 2 ^ (s * 5) < 2 ^ 5 * 3 ^ (ell * 5) := h1
          _ = 2 ^ 5 * 3 ^ (5 * ell) := by rw [mul_comm ell 5]
          _ ≤ 2 ^ 5 * 2 ^ (8 * ell) := Nat.mul_le_mul_left _ h243
      have h5s : s * 5 < 5 + 8 * ell := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
      omega
    -- Verify strict Raney, corridor, primitivity, upper bound, and lower bound M < redDenom!
    set K := r * ell with hK_def
    set S := r * s with hS_def
    set a := strictRaneyInterlaced ell s p h with ha_def
    have hs_ge : ell + 3 ≤ s := by omega
    have hB : ∀ i, (interlacedBlock ell s p h i).length = ell ∧
        (interlacedBlock ell s p h i).sum = s := fun i =>
      ⟨(interlacedBlock_specs_40b (by omega) hs_ge i).1,
       (interlacedBlock_specs_40b (by omega) hs_ge i).2.1⟩
    have hw_len : (interlacedWord ell s p h).length = K :=
      flatten_range_length_40b (interlacedBlock ell s p h) ell (fun i => (hB i).1) r
    have hw_sum : (interlacedWord ell s p h).sum = S :=
      flatten_range_sum_40b (interlacedBlock ell s p h) s (fun i => (hB i).2) r
    have hw_pos : ∀ v ∈ interlacedWord ell s p h, 1 ≤ v := by
      intro v hv
      simp only [interlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
      obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
      exact (interlacedBlock_specs_40b (by omega) hs_ge i).2.2 v hvl
    have ha_len : a.length = K := by rw [ha_def, strictRaneyInterlaced, List.length_rotate, hw_len]
    have ha_sum : a.sum = S := by
      rw [ha_def, strictRaneyInterlaced, (List.rotate_perm _ 4).sum_eq, hw_sum]
    have ha_pos : ∀ v ∈ a, 1 ≤ v := fun v hv => hw_pos v (List.mem_rotate.mp hv)
    -- Strict Raney & primitivity (identical unique maximum at position 4)
    have hdisc : ∀ m < K, m ≠ 4 →
        ((K : ℤ) * (((interlacedWord ell s p h).take m).sum : ℤ) - (m : ℤ) * (S : ℤ)) <
          ((K : ℤ) * 7 - 4 * (S : ℤ)) := by
      intro m hm hm4
      set i := m / ell; set j := m % ell
      have hi_lt : i < r := Nat.div_lt_of_lt_mul (by rw [hK_def, mul_comm] at hm; exact hm)
      have hj_lt : j < ell := Nat.mod_lt m (by omega)
      have hm_eq : m = i * ell + j := by rw [mul_comm, Nat.div_add_mod]
      have htake : ((interlacedWord ell s p h).take m).sum =
          i * s + ((interlacedBlock ell s p h i).take j).sum := by
        rw [hm_eq]; exact flatten_take_sum_40b (interlacedBlock ell s p h) ell s hB r i j hi_lt hj_lt.le
      have hblock : (ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ) <
          (ell : ℤ) * 7 - 4 * (s : ℤ) := by
        by_cases hj6 : j < 6
        · have htake_pref : (interlacedBlock ell s p h i).take j =
              (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).take j := by
            unfold interlacedBlock
            have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
              cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
            exact List.take_append_of_le_length (by omega)
          rw [htake_pref]
          by_cases hi0 : i = 0
          · rw [hi0] at hm_eq ⊢
            have hj4 : j ≠ 4 := by omega
            simp only [Nat.zero_mod, decide_true, rectPrefix]
            interval_cases j <;> first | exact absurd rfl hj4 | (simp; omega)
          · have hnot_both : ¬ (i % p = 0 ∧ i % h = 0) := by
              rintro ⟨h1, h2⟩
              have hdph := hph.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdph
              rw [hr_def] at hi_lt; omega
            cases hdp : decide (i % p = 0) <;> cases hdh : decide (i % h = 0)
            · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
            · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
            · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
            · exfalso; exact hnot_both ⟨of_decide_eq_true hdp, of_decide_eq_true hdh⟩
        · have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
            cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
          have hpsum : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 9 := by
            cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
          have hfs_take : ((floorSuffix ell s).take (j - 6)).sum = (j - 6) * (s - 9) / (ell - 6) := by
            have hgen : ∀ k ≤ ell - 6, ((floorSuffix ell s).take k).sum = k * (s - 9) / (ell - 6) := by
              intro k hk; induction k with
              | zero => simp
              | succ k ih =>
                have hlt : k < (floorSuffix ell s).length := by simp [floorSuffix]; omega
                rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
                simp only [floorSuffix, List.getElem_map, List.getElem_range]
                have hmono : k * (s - 9) / (ell - 6) ≤ (k + 1) * (s - 9) / (ell - 6) :=
                  Nat.div_le_div_right (Nat.mul_le_mul_right (s - 9) (Nat.le_succ k))
                omega
            exact hgen (j - 6) (by omega)
          have htake_suf : ((interlacedBlock ell s p h i).take j).sum =
              9 + (j - 6) * (s - 9) / (ell - 6) := by
            unfold interlacedBlock
            rw [List.take_append, List.take_of_length_le (by omega), hplen, List.sum_append, hpsum, hfs_take]
          rw [htake_suf]
          have hle0 : ell * (9 + (j - 6) * (s - 9) / (ell - 6)) ≤ j * s := by
            refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ell - 6 by omega)
            have h1 : (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6))) ≤
                (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) := by
              calc (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6)))
                  = (ell - 6) * (ell * 9) + ell * ((ell - 6) * ((j - 6) * (s - 9) / (ell - 6))) := by ring
                _ ≤ (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_left ell (Nat.mul_div_le _ _)) _
            have h2 : (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) ≤ (ell - 6) * (j * s) := by
              have hz : (((ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) : ℕ) : ℤ) ≤
                  (((ell - 6) * (j * s) : ℕ) : ℤ) := by
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                  Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ ell),
                  Nat.cast_sub (by omega : 6 ≤ j), Nat.cast_sub (by omega : 9 ≤ s)]
                push_cast
                have hid : ((ell : ℤ) - 6) * ((j : ℤ) * s) -
                    (((ell : ℤ) - 6) * ((ell : ℤ) * 9) + (ell : ℤ) * (((j : ℤ) - 6) * ((s : ℤ) - 9))) =
                    ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) := by ring
                have hnn : 0 ≤ ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) :=
                  mul_nonneg (by omega) (by omega)
                linarith
              exact_mod_cast hz
            exact le_trans h1 h2
          have hle0Z : (ell : ℤ) * (9 + (j - 6) * (s - 9) / (ell - 6) : ℕ) ≤ (j : ℤ) * (s : ℤ) := by
            exact_mod_cast hle0
          omega
      rw [htake, hm_eq, hK_def, hS_def]
      have hid1 : ((r * ell : ℕ) : ℤ) * ((i * s + ((interlacedBlock ell s p h i).take j).sum : ℕ) : ℤ) -
          ((i * ell + j : ℕ) : ℤ) * ((r * s : ℕ) : ℤ) =
          (r : ℤ) * ((ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ)) := by
        push_cast; ring
      have hid2 : ((r * ell : ℕ) : ℤ) * 7 - 4 * ((r * s : ℕ) : ℤ) =
          (r : ℤ) * ((ell : ℤ) * 7 - 4 * (s : ℤ)) := by push_cast; ring
      rw [hid1, hid2]
      exact mul_lt_mul_of_pos_left hblock (by exact_mod_cast (show 0 < r by nlinarith))
    have hw4 : ((interlacedWord ell s p h).take 4).sum = 7 := by
      have h1 := flatten_take_sum_40b (interlacedBlock ell s p h) ell s hB r 0 4 (by nlinarith) (by omega)
      simp only [zero_mul, zero_add] at h1
      rw [interlacedWord, h1]
      have h0 : interlacedBlock ell s p h 0 = [1, 2, 2, 2, 1, 1] ++ floorSuffix ell s := by
        simp [interlacedBlock, rectPrefix]
      rw [h0, List.take_append_of_le_length (by decide)]; decide
    have ha_strict : IsStrictRaney a := by
      intro t ht0 htK
      rw [ha_len] at htK ⊢; rw [ha_sum]
      set w := interlacedWord ell s p h
      have hrot : a = w.drop 4 ++ w.take 4 := by
        rw [ha_def, strictRaneyInterlaced]
        exact List.rotate_eq_drop_append_take (by rw [hw_len, hK_def]; nlinarith)
      have hdrop_len : (w.drop 4).length = K - 4 := by rw [List.length_drop, hw_len]
      have hdrop_sum : (w.drop 4).sum = S - 7 := by
        have := List.sum_take_add_sum_drop w 4; rw [hw4, hw_sum] at this; omega
      have htake_a : (a.take t).sum =
          if t ≤ K - 4 then (w.take (4 + t)).sum - 7 else S - 7 + (w.take (t - (K - 4))).sum := by
        rw [hrot]
        split_ifs with hle
        · rw [List.take_append_of_le_length (by rw [hdrop_len]; exact hle)]
          have hs := congrArg List.sum (List.take_add (l := w) (i := 4) (j := t))
          rw [List.sum_append, hw4] at hs; omega
        · rw [List.take_append, List.take_of_length_le (by rw [hdrop_len]; omega), hdrop_len,
            List.take_take, Nat.min_eq_left (by omega), List.sum_append, hdrop_sum]
      rw [htake_a]
      have h7le : 7 ≤ S := by rw [hS_def]; nlinarith
      split_ifs with hle
      · have hw4_le : 7 ≤ (w.take (4 + t)).sum := by
          rw [List.take_add, List.sum_append, hw4]; omega
        by_cases h4t : 4 + t = K
        · have hwt : (w.take (4 + t)).sum = S := by rw [h4t, ← hw_len, List.take_length, hw_sum]
          rw [hwt]
          have h0 := hdisc 0 (by rw [hK_def]; nlinarith) (by decide)
          simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero] at h0
          have hz : ((K * (S - 7) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub h7le]; push_cast
            have h4tZ : (4 : ℤ) + (t : ℤ) = (K : ℤ) := by exact_mod_cast h4t
            nlinarith
          exact_mod_cast hz
        · have hd := hdisc (4 + t) (by omega) (by omega)
          have hz : ((K * ((w.take (4 + t)).sum - 7) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub hw4_le]; push_cast at hd ⊢; linarith
          exact_mod_cast hz
      · set u := t - (K - 4)
        have hK4 : 4 ≤ K := by
          rw [hK_def]
          exact le_trans (by omega : 4 ≤ ell) (Nat.le_mul_of_pos_left ell (by rw [hr_def]; nlinarith))
        have hd := hdisc u (by omega) (by omega)
        have hz : ((K * (S - 7 + (w.take u).sum) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h7le]
          have htZ : (t : ℤ) = (K : ℤ) - 4 + (u : ℤ) := by omega
          push_cast at hd ⊢; rw [htZ]; linarith
        exact_mod_cast hz
    have ha_prim : IsPrimitiveWord a := by
      intro i hi0 hiK hrot
      rw [ha_len] at hiK
      have h1 := ha_strict i hi0 (by rw [ha_len]; exact hiK)
      have h2 := ha_strict (K - i) (by omega) (by rw [ha_len]; omega)
      rw [ha_len, ha_sum] at h1 h2
      have h3 : (a.take (K - i)).sum + (a.take i).sum = S := by
        have e1 : a.rotate i = a.drop i ++ a.take i := List.rotate_eq_drop_append_take (by rw [ha_len]; omega)
        have e2 : (a.rotate i).take (K - i) = a.drop i := by
          rw [e1, List.take_left' (by rw [List.length_drop, ha_len])]
        rw [hrot] at e2; rw [e2]
        have := List.sum_take_add_sum_drop a i; rw [ha_sum] at this; omega
      have hmul : K * ((a.take (K - i)).sum + (a.take i).sum) < ((K - i) + i) * S := by
        rw [mul_add, add_mul]; omega
      rw [h3, Nat.sub_add_cancel hiK.le] at hmul; omega
    have hceilS : ceilS K = S := by
      refine ceilS_unique (by rw [hK_def]; nlinarith) ?_ ?_
      · rw [hK_def, hS_def, mul_comm r ell, mul_comm r s, pow_mul 3 ell r, pow_mul 2 s r]
        exact Nat.pow_lt_pow_left h3lt2 (by nlinarith)
      · exact h2lt3
    have ha_corr : IsCorridorWord K a := ⟨ha_len, ha_pos, by rw [ha_sum, hceilS]⟩
    have hD_pos : 0 < cycD 3 a := by
      unfold cycD; rw [ha_sum, ha_len, hK_def, hS_def]
      have h1 : (3 : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
        rw [mul_comm r ell, mul_comm r s, pow_mul (3 : ℤ) ell r, pow_mul (2 : ℤ) s r]
        exact_mod_cast Nat.pow_lt_pow_left h3lt2 (by nlinarith)
      linarith
    have hboth := strict_raney_interlaced_denom_lower_bound (by omega) hs_ge hp2 hh2 hph h3lt2
    -- Lower bound M < redDenom 3 a
    have hM_lt : M < redDenom 3 a := by
      have h2s_ge : 2 ^ (ell + 3) ≤ (2 ^ s) ^ (p + h - 2) :=
        calc 2 ^ (ell + 3) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge
          _ = (2 ^ s) ^ 1 := (pow_one _).symm
          _ ≤ (2 ^ s) ^ (p + h - 2) := Nat.pow_le_pow_right (by positivity) (by omega)
      have hlt_5771 : 5771 * M < 2 ^ (ell + 3) := by
        have h213 : 5771 < 2 ^ 13 := by decide
        have hM_lt2 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
        have hpow_split : 2 ^ 13 * 2 ^ (M + 1) ≤ 2 ^ (ell + 3) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      have hlb : (2 ^ s) ^ (p + h - 2) ≤ 5771 * redDenom 3 a := hboth.2.2
      omega
    -- Upper bound (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε
    set U := 2 ^ s; set V := 3 ^ ell
    have hU_ge_h : h ≤ U := by
      have : ell < s := by omega
      have : s < 2 ^ s := Nat.lt_two_pow_self
      omega
    have hFh_le : lucasQuot U V h ≤ U ^ h := lucasQuot_le_pow_40b h3lt2 (by omega) hU_ge_h
    have hFp_sub : (U - V) * lucasQuot U V p ≤ U ^ p := by
      rw [lucasQuot_mul_sub_40b h3lt2.le p]; exact Nat.sub_le _ _
    have hM_pos : 0 < (U - V) * lucasQuot U V p * lucasQuot U V h := by
      have h1 : 0 < U ^ p - V ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h3lt2 (by omega))
      rw [← lucasQuot_mul_sub_40b h3lt2.le p] at h1
      exact Nat.mul_pos h1 (lucasQuot_pos_40b h3lt2 (by omega))
    have hred_le : redDenom 3 a ≤ U ^ (p + h) :=
      calc redDenom 3 a ≤ (U - V) * lucasQuot U V p * lucasQuot U V h := Nat.le_of_dvd hM_pos hboth.1
        _ ≤ U ^ p * U ^ h := Nat.mul_le_mul hFp_sub hFh_le
        _ = U ^ (p + h) := (pow_add U p h).symm
    have hD_ge : U ^ (r - 1) ≤ (cycD 3 a).natAbs := by
      have hD_nat : (cycD 3 a).natAbs = U ^ r - V ^ r := by
        have h1 : cycD 3 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
          unfold cycD
          rw [ha_sum, ha_len, hK_def, hS_def, Nat.cast_sub (Nat.pow_le_pow_left h3lt2.le r)]
          dsimp only [U, V]; push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
        rw [h1, Int.natAbs_natCast]
      rw [hD_nat, ← lucasQuot_mul_sub_40b h3lt2.le r]
      calc U ^ (r - 1) = 1 * U ^ (r - 1) := (one_mul _).symm
        _ ≤ (U - V) * lucasQuot U V r := Nat.mul_le_mul (by omega) (lucasQuot_ge_pow_40b U V (by nlinarith))
    have hDR_eq : (cycD 3 a : ℝ) = ((cycD 3 a).natAbs : ℝ) := by
      have hZ : cycD 3 a = ((cycD 3 a).natAbs : ℤ) := (Int.natAbs_of_nonneg hD_pos.le).symm
      rw [hZ]; simp
    have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
    have hred_rpow : (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε :=
      calc (redDenom 3 a : ℝ) ≤ ((U ^ (p + h) : ℕ) : ℝ) := by exact_mod_cast hred_le
        _ = (U : ℝ) ^ ((p + h : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
        _ ≤ (U : ℝ) ^ (ε * ((r - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hph_eps
        _ = ((U : ℝ) ^ ((r - 1 : ℕ) : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul (by linarith)]
        _ = (((U ^ (r - 1) : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast, ← Nat.cast_pow]
        _ ≤ (cycD 3 a : ℝ) ^ ε := by
            rw [hDR_eq]; exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD_ge) hε.le
    have hgcd_rpow : (cycD 3 a : ℝ) ^ (1 - ε) ≤
        (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
      have hD_posR : (0 : ℝ) < (cycD 3 a : ℝ) := by exact_mod_cast hD_pos
      have hprod_eq : (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) =
          (cycD 3 a : ℝ) := by
        rw [hDR_eq]
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (cycD 3 a).natAbs (cycQ 3 a).natAbs)
      have hred_pos : (0 : ℝ) < (redDenom 3 a : ℝ) := by exact_mod_cast (by omega : 0 < redDenom 3 a)
      have hsplit : (cycD 3 a : ℝ) = (cycD 3 a : ℝ) ^ ε * (cycD 3 a : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_add hD_posR, add_sub_cancel, Real.rpow_one]
      have hmul : (redDenom 3 a : ℝ) * (cycD 3 a : ℝ) ^ (1 - ε) ≤
          (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
        conv_rhs => rw [hprod_eq, hsplit]
        exact mul_le_mul_of_nonneg_right hred_rpow (by positivity)
      exact le_of_mul_le_mul_left hmul hred_pos
    exact ⟨K, le_trans hell_K0 (Nat.le_mul_of_pos_left ell (by nlinarith)),
      a, ha_strict, ha_corr, ha_prim, hD_pos, hM_lt, hred_rpow, hgcd_rpow⟩

end Pillar2AUnboundedDenomGrowth

/-! ## Pillar 2B — `5x + 1` Exact Additive Rectangle & Infinite Strict Raney `D^{1 - o(1)}` Cancellation Family -/

section Pillar2BQuinticCancellation

/-- Ceiling corridor exponent `S_5(K) = ⌈K log₂ 5⌉` for `5x + 1`. -/
def ceilS5 (K : ℕ) : ℕ := Nat.clog 2 (5 ^ K)

private lemma ceilS5_spec {K : ℕ} (hK : 1 ≤ K) : 5 ^ K < 2 ^ ceilS5 K ∧ 2 ^ ceilS5 K < 2 * 5 ^ K := by
  have h5 : 1 < 5 ^ K := Nat.one_lt_pow (by omega) (by norm_num)
  have hle : 5 ^ K ≤ 2 ^ ceilS5 K := Nat.le_pow_clog (by norm_num) _
  have hS : 0 < ceilS5 K := Nat.clog_pos (by norm_num) h5
  have hlt : 2 ^ (ceilS5 K - 1) < 5 ^ K := Nat.pow_pred_clog_lt_self 2 h5
  constructor
  · rcases hle.eq_or_lt with h | h
    · exfalso
      have hodd : Odd (5 ^ K) := (by decide : Odd 5).pow
      have hev : Even (2 ^ ceilS5 K) := even_two.pow_of_ne_zero (by omega)
      rw [← h] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact h
  · have : 2 ^ ceilS5 K = 2 * 2 ^ (ceilS5 K - 1) := by rw [← pow_succ']; congr 1; omega
    omega

private lemma ceilS5_unique {K S : ℕ} (hK : 1 ≤ K) (h1 : 5 ^ K < 2 ^ S) (h2 : 2 ^ S < 2 * 5 ^ K) :
    ceilS5 K = S := by
  obtain ⟨g1, g2⟩ := ceilS5_spec hK
  have a1 : 2 ^ S < 2 ^ (ceilS5 K + 1) := by rw [pow_succ]; omega
  have a2 : 2 ^ ceilS5 K < 2 ^ (S + 1) := by rw [pow_succ]; omega
  have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
  have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a2
  omega

/-- Positive valuation words in the `5x + 1` ceiling corridor `S = ⌈K log₂ 5⌉`. -/
def IsQuinticCorridorWord (K : ℕ) (a : List ℕ) : Prop :=
  a.length = K ∧ (∀ v ∈ a, 1 ≤ v) ∧ a.sum = ceilS5 K

/-- The four 3-letter `5x + 1` additive-rectangle prefixes with `cycQ 5` values
`39, 77, 43, 81` (`39 + 81 = 77 + 43 = 120`). -/
def quinticRectPrefix (dp dh : Bool) : List ℕ :=
  match dp, dh with
  | false, false => [1, 1, 4]
  | true,  false => [2, 3, 1]
  | false, true  => [1, 2, 3]
  | true,  true  => [3, 1, 2]

/-- Floor-increment suffix of length `ℓ - 3` and sum `s - 6` for `5x + 1`. -/
def quinticFloorSuffix (ell s : ℕ) : List ℕ :=
  (List.range (ell - 3)).map fun k =>
    (k + 1) * (s - 6) / (ell - 3) - k * (s - 6) / (ell - 3)

/-- Block `i` of length `ℓ` and sum `s` selected by `(p ∣ i, h ∣ i)` for `5x + 1`. -/
def quinticInterlacedBlock (ell s p h i : ℕ) : List ℕ :=
  quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0)) ++ quinticFloorSuffix ell s

/-- Unrotated `5x + 1` interlaced word of length `p * h * ℓ` and sum `p * h * s`. -/
def quinticInterlacedWord (ell s p h : ℕ) : List ℕ :=
  ((List.range (p * h)).map (quinticInterlacedBlock ell s p h)).flatten

/-- Strict Raney primitive `5x + 1` word obtained by rotating `quinticInterlacedWord` to its
unique discrepancy maximum at position `1` (after the leading `3` of `[3, 1, 2]` in block `0`). -/
def quinticStrictRaneyInterlaced (ell s p h : ℕ) : List ℕ :=
  (quinticInterlacedWord ell s p h).rotate 1

private lemma quinticFloorSuffix_take_sum {ell s : ℕ} :
    ∀ k ≤ ell - 3, ((quinticFloorSuffix ell s).take k).sum = k * (s - 6) / (ell - 3) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < (quinticFloorSuffix ell s).length := by simp [quinticFloorSuffix]; omega
    rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
    simp only [quinticFloorSuffix, List.getElem_map, List.getElem_range]
    have hmono : k * (s - 6) / (ell - 3) ≤ (k + 1) * (s - 6) / (ell - 3) :=
      Nat.div_le_div_right (Nat.mul_le_mul_right (s - 6) (Nat.le_succ k))
    omega

private lemma quinticFloorSuffix_specs {ell s : ℕ} (hell : 4 ≤ ell) (hs : ell + 3 ≤ s) :
    (quinticFloorSuffix ell s).length = ell - 3 ∧
    (quinticFloorSuffix ell s).sum = s - 6 ∧
    (∀ v ∈ quinticFloorSuffix ell s, 1 ≤ v) := by
  refine ⟨by simp [quinticFloorSuffix], ?_, ?_⟩
  · have h := quinticFloorSuffix_take_sum (ell := ell) (s := s) (ell - 3) le_rfl
    rw [List.take_of_length_le (by simp [quinticFloorSuffix])] at h
    rw [h, Nat.mul_div_cancel_left _ (by omega)]
  · intro v hv
    simp only [quinticFloorSuffix, List.mem_map, List.mem_range] at hv
    obtain ⟨k, _, rfl⟩ := hv
    have h1 : k * (s - 6) + (ell - 3) ≤ (k + 1) * (s - 6) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left (by omega) _
    have h2 : k * (s - 6) / (ell - 3) + 1 ≤ (k + 1) * (s - 6) / (ell - 3) := by
      have := Nat.div_le_div_right (c := ell - 3) h1
      rwa [Nat.add_div_right _ (by omega)] at this
    omega

private lemma quinticInterlacedBlock_specs {ell s p h : ℕ} (hell : 4 ≤ ell) (hs : ell + 3 ≤ s) (i : ℕ) :
    (quinticInterlacedBlock ell s p h i).length = ell ∧
    (quinticInterlacedBlock ell s p h i).sum = s ∧
    (∀ v ∈ quinticInterlacedBlock ell s p h i, 1 ≤ v) := by
  obtain ⟨hfl, hfs, hfp⟩ := quinticFloorSuffix_specs hell hs
  have hpref : ∀ dp dh, (quinticRectPrefix dp dh).length = 3 ∧ (quinticRectPrefix dp dh).sum = 6 ∧
      (∀ v ∈ quinticRectPrefix dp dh, 1 ≤ v) := by decide
  obtain ⟨hpl, hps, hpp⟩ := hpref (decide (i % p = 0)) (decide (i % h = 0))
  unfold quinticInterlacedBlock
  refine ⟨by rw [List.length_append, hpl, hfl]; omega,
    by rw [List.sum_append, hps, hfs]; omega, fun v hv => ?_⟩
  rcases List.mem_append.mp hv with h1 | h2
  · exact hpp v h1
  · exact hfp v h2

private lemma quintic_raney_and_prim {ell s p h : ℕ}
    (hell : 4 ≤ ell) (hp : 2 ≤ p) (hh : 2 ≤ h) (hph : Nat.Coprime p h)
    (hlo : 2 * ell < s) (hhi : s < 3 * ell) :
    let a := quinticStrictRaneyInterlaced ell s p h
    a.length = p * h * ell ∧ a.sum = p * h * s ∧ (∀ v ∈ a, 1 ≤ v) ∧
    IsStrictRaney a ∧ IsPrimitiveWord a := by
  dsimp only
  have hs_ge : ell + 3 ≤ s := by omega
  have hB : ∀ i, (quinticInterlacedBlock ell s p h i).length = ell ∧
      (quinticInterlacedBlock ell s p h i).sum = s := fun i =>
    ⟨(quinticInterlacedBlock_specs hell hs_ge i).1, (quinticInterlacedBlock_specs hell hs_ge i).2.1⟩
  set r := p * h with hr_def
  set w := quinticInterlacedWord ell s p h with hw_def
  have hw_len : w.length = r * ell :=
    flatten_range_length_40b (quinticInterlacedBlock ell s p h) ell (fun i => (hB i).1) r
  have hw_sum : w.sum = r * s :=
    flatten_range_sum_40b (quinticInterlacedBlock ell s p h) s (fun i => (hB i).2) r
  have hw_pos : ∀ v ∈ w, 1 ≤ v := by
    intro v hv
    simp only [w, quinticInterlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (quinticInterlacedBlock_specs hell hs_ge i).2.2 v hvl
  have hw1 : (w.take 1).sum = 3 := by
    have h1 := flatten_take_sum_40b (quinticInterlacedBlock ell s p h) ell s hB r 0 1 (by nlinarith) (by omega)
    simp only [zero_mul, zero_add] at h1
    rw [hw_def, quinticInterlacedWord, h1]
    have h0 : quinticInterlacedBlock ell s p h 0 = [3, 1, 2] ++ quinticFloorSuffix ell s := by
      simp [quinticInterlacedBlock, quinticRectPrefix]
    rw [h0, List.take_append_of_le_length (by decide)]; decide
  -- Unique discrepancy maximum at position 1: ell * 3 - 1 * s
  have hdisc : ∀ m < r * ell, m ≠ 1 →
      ((r * ell : ℤ) * ((w.take m).sum : ℤ) - (m : ℤ) * (r * s : ℤ)) <
        ((r * ell : ℤ) * 3 - 1 * (r * s : ℤ)) := by
    intro m hm hm1
    set i := m / ell; set j := m % ell
    have hi_lt : i < r := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_lt : j < ell := Nat.mod_lt m (by omega)
    have hm_eq : m = i * ell + j := by rw [mul_comm, Nat.div_add_mod]
    have htake : (w.take m).sum = i * s + ((quinticInterlacedBlock ell s p h i).take j).sum := by
      rw [hm_eq]; exact flatten_take_sum_40b (quinticInterlacedBlock ell s p h) ell s hB r i j hi_lt hj_lt.le
    have hblock : (ell : ℤ) * (((quinticInterlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ) <
        (ell : ℤ) * 3 - 1 * (s : ℤ) := by
      by_cases hj3 : j < 3
      · have htake_pref : (quinticInterlacedBlock ell s p h i).take j =
            (quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0))).take j := by
          unfold quinticInterlacedBlock
          have hplen : (quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 3 := by
            cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
          exact List.take_append_of_le_length (by omega)
        rw [htake_pref]
        by_cases hi0 : i = 0
        · rw [hi0] at hm_eq ⊢
          have hj1 : j ≠ 1 := by omega
          simp only [Nat.zero_mod, decide_true, quinticRectPrefix]
          interval_cases j <;> first | exact absurd rfl hj1 | (simp; omega)
        · have hnot_both : ¬ (i % p = 0 ∧ i % h = 0) := by
            rintro ⟨h1, h2⟩
            have hdph := hph.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdph
            rw [hr_def] at hi_lt; omega
          cases hdp : decide (i % p = 0) <;> cases hdh : decide (i % h = 0)
          · simp only [quinticRectPrefix]; interval_cases j <;> simp <;> omega
          · simp only [quinticRectPrefix]; interval_cases j <;> simp <;> omega
          · simp only [quinticRectPrefix]; interval_cases j <;> simp <;> omega
          · exfalso; exact hnot_both ⟨of_decide_eq_true hdp, of_decide_eq_true hdh⟩
      · have hplen : (quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 3 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have hpsum : (quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 6 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have htake_suf : ((quinticInterlacedBlock ell s p h i).take j).sum =
            6 + (j - 3) * (s - 6) / (ell - 3) := by
          unfold quinticInterlacedBlock
          rw [List.take_append, List.take_of_length_le (by omega), hplen, List.sum_append, hpsum,
            quinticFloorSuffix_take_sum (j - 3) (by omega)]
        rw [htake_suf]
        have hle0 : ell * (6 + (j - 3) * (s - 6) / (ell - 3)) ≤ j * s := by
          refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ell - 3 by omega)
          have h1 : (ell - 3) * (ell * (6 + (j - 3) * (s - 6) / (ell - 3))) ≤
              (ell - 3) * (ell * 6) + ell * ((j - 3) * (s - 6)) := by
            calc (ell - 3) * (ell * (6 + (j - 3) * (s - 6) / (ell - 3)))
                = (ell - 3) * (ell * 6) + ell * ((ell - 3) * ((j - 3) * (s - 6) / (ell - 3))) := by ring
              _ ≤ (ell - 3) * (ell * 6) + ell * ((j - 3) * (s - 6)) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left ell (Nat.mul_div_le _ _)) _
          have h2 : (ell - 3) * (ell * 6) + ell * ((j - 3) * (s - 6)) ≤ (ell - 3) * (j * s) := by
            have hz : (((ell - 3) * (ell * 6) + ell * ((j - 3) * (s - 6)) : ℕ) : ℤ) ≤
                (((ell - 3) * (j * s) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ ell),
                Nat.cast_sub (by omega : 3 ≤ j), Nat.cast_sub (by omega : 6 ≤ s)]
              push_cast
              have hid : ((ell : ℤ) - 3) * ((j : ℤ) * s) -
                  (((ell : ℤ) - 3) * ((ell : ℤ) * 6) + (ell : ℤ) * (((j : ℤ) - 3) * ((s : ℤ) - 6))) =
                  ((ell : ℤ) - j) * (3 * (s : ℤ) - 6 * ell) := by ring
              have hnn : 0 ≤ ((ell : ℤ) - j) * (3 * (s : ℤ) - 6 * ell) :=
                mul_nonneg (by omega) (by omega)
              linarith
            exact_mod_cast hz
          exact le_trans h1 h2
        have hle0Z : (ell : ℤ) * (6 + (j - 3) * (s - 6) / (ell - 3) : ℕ) ≤ (j : ℤ) * (s : ℤ) := by
          exact_mod_cast hle0
        omega
    rw [htake, hm_eq]
    have hid1 : (r * ell : ℤ) * ((i * s + ((quinticInterlacedBlock ell s p h i).take j).sum : ℕ) : ℤ) -
        ((i * ell + j : ℕ) : ℤ) * (r * s : ℤ) =
        (r : ℤ) * ((ell : ℤ) * (((quinticInterlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ)) := by
      push_cast; ring
    have hid2 : (r * ell : ℤ) * 3 - 1 * (r * s : ℤ) = (r : ℤ) * ((ell : ℤ) * 3 - 1 * (s : ℤ)) := by ring
    rw [hid1, hid2]
    exact mul_lt_mul_of_pos_left hblock (by exact_mod_cast (show 0 < r by nlinarith))
  set a := w.rotate 1 with ha_def
  have ha_len : a.length = r * ell := by rw [ha_def, List.length_rotate, hw_len]
  have ha_sum : a.sum = r * s := by rw [ha_def, (List.rotate_perm w 1).sum_eq, hw_sum]
  have ha_pos : ∀ v ∈ a, 1 ≤ v := fun v hv => hw_pos v (List.mem_rotate.mp hv)
  have ha_strict : IsStrictRaney a := by
    intro t ht0 htK
    rw [ha_len] at htK ⊢; rw [ha_sum]
    have hrot : a = w.drop 1 ++ w.take 1 := by
      rw [ha_def]; exact List.rotate_eq_drop_append_take (by rw [hw_len]; nlinarith)
    have hdrop_len : (w.drop 1).length = r * ell - 1 := by rw [List.length_drop, hw_len]
    have hdrop_sum : (w.drop 1).sum = r * s - 3 := by
      have := List.sum_take_add_sum_drop w 1; rw [hw1, hw_sum] at this; omega
    have htake_a : (a.take t).sum = (w.take (1 + t)).sum - 3 := by
      rw [hrot, List.take_append_of_le_length (by rw [hdrop_len]; omega)]
      have hs := congrArg List.sum (List.take_add (l := w) (i := 1) (j := t))
      rw [List.sum_append, hw1] at hs; omega
    rw [htake_a]
    have hw1_le : 3 ≤ (w.take (1 + t)).sum := by rw [List.take_add, List.sum_append, hw1]; omega
    by_cases h1t : 1 + t = r * ell
    · have hwt : (w.take (1 + t)).sum = r * s := by rw [h1t, ← hw_len, List.take_length, hw_sum]
      rw [hwt]
      have h0 := hdisc 0 (by nlinarith) (by decide)
      simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero] at h0
      have hz : ((r * ell * (r * s - 3) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 3 ≤ r * s)]; push_cast
        have h1tZ : (1 : ℤ) + (t : ℤ) = (r : ℤ) * (ell : ℤ) := by exact_mod_cast h1t
        nlinarith
      exact_mod_cast hz
    · have hd := hdisc (1 + t) (by omega) (by omega)
      have hz : ((r * ell * ((w.take (1 + t)).sum - 3) : ℕ) : ℤ) < ((t * (r * s) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hw1_le]; push_cast at hd ⊢; linarith
      exact_mod_cast hz
  have ha_prim : IsPrimitiveWord a := by
    intro i hi0 hiK hrot
    rw [ha_len] at hiK
    have h1 := ha_strict i hi0 (by rw [ha_len]; exact hiK)
    have h2 := ha_strict (r * ell - i) (by omega) (by rw [ha_len]; omega)
    rw [ha_len, ha_sum] at h1 h2
    have h3 : (a.take (r * ell - i)).sum + (a.take i).sum = r * s := by
      have e1 : a.rotate i = a.drop i ++ a.take i := List.rotate_eq_drop_append_take (by rw [ha_len]; omega)
      have e2 : (a.rotate i).take (r * ell - i) = a.drop i := by
        rw [e1, List.take_left' (by rw [List.length_drop, ha_len])]
      rw [hrot] at e2; rw [e2]
      have := List.sum_take_add_sum_drop a i; rw [ha_sum] at this; omega
    have hmul : (r * ell) * ((a.take (r * ell - i)).sum + (a.take i).sum) < ((r * ell - i) + i) * (r * s) := by
      rw [mul_add, add_mul]; omega
    rw [h3, Nat.sub_add_cancel hiK.le] at hmul; omega
  exact ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_prim⟩

/-- **Pillar 2.1 — Exact `5x + 1` Additive Rectangle (`39 + 81 = 77 + 43`) & Infinite Strict Raney
`D^{1 - o(1)}` Cancellation Family (with Unbounded Denominator Growth):**
1. Certifies the exact 3-letter `5x + 1` additive rectangle (`114, 231, 123, 312` with `cycQ 5`
   values `39, 77, 43, 81` and `39 + 81 = 77 + 43`).
2. Proves the exact two-sided Lucas-quotient sandwich
   `redDenom 5 a ∣ (2^s - 5^ℓ) * F_p * F_h` and `F_p * F_h ∣ 19 * redDenom 5 a`.
3. Proves that for every `ε > 0`, `K₀ : ℕ`, and `M : ℕ`, there exist `K ≥ K₀` and a primitive,
   strict Raney `5x + 1` ceiling-corridor word `a` (`S = ⌈K log₂ 5⌉`) with
   `0 < cycD 5 a`, `M < redDenom 5 a`, `(redDenom 5 a : ℝ) ≤ (cycD 5 a : ℝ) ^ ε`, and
   `(cycD 5 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 5 a).natAbs (cycQ 5 a).natAbs : ℝ)`! -/
theorem quintic_additive_rectangle_exact :
    (cycQ 5 (quinticRectPrefix false false) = 39 ∧
     cycQ 5 (quinticRectPrefix true false) = 77 ∧
     cycQ 5 (quinticRectPrefix false true) = 43 ∧
     cycQ 5 (quinticRectPrefix true true) = 81 ∧
     cycQ 5 (quinticRectPrefix false false) + cycQ 5 (quinticRectPrefix true true) =
       cycQ 5 (quinticRectPrefix true false) + cycQ 5 (quinticRectPrefix false true)) ∧
    (∀ ell s p h : ℕ, 4 ≤ ell → ell + 3 ≤ s → 2 ≤ p → 2 ≤ h → Nat.Coprime p h →
      5 ^ ell < 2 ^ s →
      redDenom 5 (quinticStrictRaneyInterlaced ell s p h) ∣
        (2 ^ s - 5 ^ ell) * lucasQuot (2 ^ s) (5 ^ ell) p * lucasQuot (2 ^ s) (5 ^ ell) h ∧
      lucasQuot (2 ^ s) (5 ^ ell) p * lucasQuot (2 ^ s) (5 ^ ell) h ∣
        19 * redDenom 5 (quinticStrictRaneyInterlaced ell s p h)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
      IsStrictRaney a ∧ IsQuinticCorridorWord K a ∧ IsPrimitiveWord a ∧
      0 < cycD 5 a ∧
      M < redDenom 5 a ∧
      (redDenom 5 a : ℝ) ≤ (cycD 5 a : ℝ) ^ ε ∧
      (cycD 5 a : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 5 a).natAbs (cycQ 5 a).natAbs : ℝ)) := by
  have hrect :
      cycQ 5 (quinticRectPrefix false false) = 39 ∧
      cycQ 5 (quinticRectPrefix true false) = 77 ∧
      cycQ 5 (quinticRectPrefix false true) = 43 ∧
      cycQ 5 (quinticRectPrefix true true) = 81 ∧
      cycQ 5 (quinticRectPrefix false false) + cycQ 5 (quinticRectPrefix true true) =
        cycQ 5 (quinticRectPrefix true false) + cycQ 5 (quinticRectPrefix false true) := by
    decide
  have hsand_all : ∀ ell s p h : ℕ, 4 ≤ ell → ell + 3 ≤ s → 2 ≤ p → 2 ≤ h → Nat.Coprime p h →
      5 ^ ell < 2 ^ s →
      redDenom 5 (quinticStrictRaneyInterlaced ell s p h) ∣
        (2 ^ s - 5 ^ ell) * lucasQuot (2 ^ s) (5 ^ ell) p * lucasQuot (2 ^ s) (5 ^ ell) h ∧
      lucasQuot (2 ^ s) (5 ^ ell) p * lucasQuot (2 ^ s) (5 ^ ell) h ∣
        19 * redDenom 5 (quinticStrictRaneyInterlaced ell s p h) := by
    intro ell s p h hell hs hp hh hph h5lt2
    have hB : ∀ i, (quinticInterlacedBlock ell s p h i).length = ell ∧
        (quinticInterlacedBlock ell s p h i).sum = s := fun i =>
      ⟨(quinticInterlacedBlock_specs hell hs i).1, (quinticInterlacedBlock_specs hell hs i).2.1⟩
    have hw_pos : ∀ v ∈ quinticInterlacedWord ell s p h, 1 ≤ v := by
      intro v hv
      simp only [quinticInterlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
      obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
      exact (quinticInterlacedBlock_specs hell hs i).2.2 v hvl
    have hw_ne : quinticInterlacedWord ell s p h ≠ [] := by
      have hlen : (quinticInterlacedWord ell s p h).length = p * h * ell :=
        flatten_range_length_40b (quinticInterlacedBlock ell s p h) ell (fun i => (hB i).1) (p * h)
      exact List.ne_nil_of_length_pos (by
        rw [hlen]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    rw [quinticStrictRaneyInterlaced,
      redDenom_rotate_gen (q := 5) (by decide) (by decide) _ hw_ne hw_pos 1]
    obtain ⟨hfl, _, _⟩ := quinticFloorSuffix_specs hell hs
    set Q0 : ℤ := 5 ^ (ell - 3) * 39 + 2 ^ 6 * cycQ 5 (quinticFloorSuffix ell s) with hQ0_def
    set cp : ℤ := 38 * 5 ^ (ell - 3) with hcp_def
    set ch : ℤ := 4 * 5 ^ (ell - 3) with hch_def
    have hQ_block : ∀ i : ℕ, cycQ (5 : ℤ) (quinticInterlacedBlock ell s p h i) =
        Q0 + (if i % p = 0 then cp else 0) + (if i % h = 0 then ch else 0) := by
      intro i
      unfold quinticInterlacedBlock
      rw [cycQ_append_gen, hfl]
      have hpsum : (quinticRectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 6 := by
        cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
      rw [hpsum]
      obtain ⟨h00, h10, h01, h11, _⟩ := hrect
      by_cases h1 : i % p = 0 <;> by_cases h2 : i % h = 0
      · simp only [h1, h2, decide_true, ↓reduceIte, h11, hQ0_def, hcp_def, hch_def]; ring
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h10, hQ0_def, hcp_def]; ring
      · simp only [h1, h2, decide_true, decide_false, ↓reduceIte, h01, hQ0_def, hch_def]; ring
      · simp only [h1, h2, decide_false, ↓reduceIte, h00, hQ0_def]; ring
    have h25_cop : Nat.Coprime (2 ^ s) (5 ^ ell) := (by decide : Nat.Coprime 2 5).pow s ell
    have hcop25 : ∀ j, 1 ≤ j → Nat.Coprime (lucasQuot (2 ^ s) (5 ^ ell) j) 2 ∧
        Nat.Coprime (lucasQuot (2 ^ s) (5 ^ ell) j) 5 := by
      intro j hj
      have hb := lucasQuot_coprime_bases h5lt2 hj h25_cop
      exact ⟨hb.1.coprime_dvd_right (dvd_pow_self 2 (by omega)),
        hb.2.coprime_dvd_right (dvd_pow_self 5 (by omega))⟩
    have hcp_cop : Nat.Coprime (lucasQuot (max (2 ^ s) (5 ^ ell)) (min (2 ^ s) (5 ^ ell)) p)
        ((2 : ℤ) * 5 ^ (ell - 3)).natAbs := by
      rw [max_eq_left h5lt2.le, min_eq_right h5lt2.le]
      have hnat : ((2 : ℤ) * 5 ^ (ell - 3)).natAbs = 2 * 5 ^ (ell - 3) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [hnat]
      exact (hcop25 p (by omega)).1.mul_right ((hcop25 p (by omega)).2.pow_right (ell - 3))
    have hch_cop : Nat.Coprime (lucasQuot (max (2 ^ s) (5 ^ ell)) (min (2 ^ s) (5 ^ ell)) h)
        ((4 : ℤ) * 5 ^ (ell - 3)).natAbs := by
      rw [max_eq_left h5lt2.le, min_eq_right h5lt2.le]
      have hnat : ((4 : ℤ) * 5 ^ (ell - 3)).natAbs = 2 ^ 2 * 5 ^ (ell - 3) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [hnat]
      exact ((hcop25 h (by omega)).1.pow_right 2).mul_right ((hcop25 h (by omega)).2.pow_right (ell - 3))
    have hsand := block_interlace_denom_sandwich (q := 5) (by decide) (by decide)
      (by omega) (by omega) hp hh hph (ne_of_gt h5lt2) (quinticInterlacedBlock ell s p h) hB
      Q0 cp ch hQ_block 19 1 ((2 : ℤ) * 5 ^ (ell - 3)) ((4 : ℤ) * 5 ^ (ell - 3))
      (by dsimp only [cp]; ring) (by dsimp only [ch]; ring) hcp_cop hch_cop
    simpa [quinticInterlacedWord, max_eq_left h5lt2.le, min_eq_right h5lt2.le] using hsand
  refine ⟨hrect, hsand_all, ?_⟩
  intro ε hε K₀ M
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / ε)
  set p : ℕ := max 2 N0 with hp_def
  set h : ℕ := p + 1 with hh_def
  set r : ℕ := p * h with hr_def
  have hp2 : 2 ≤ p := le_max_left _ _
  have hh2 : 2 ≤ h := by omega
  have hph : Nat.Coprime p h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  have hph_eps : ((p + h : ℕ) : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
    have hpR : (3 / ε) < (p : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    have h3 : (3 : ℝ) < ε * (p : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hpR
    have hph_le : (p + h : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (show p + h ≤ 3 * p by omega)
    have hp2_le : (p : ℝ) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have : p * p ≤ r - 1 := by rw [hr_def, hh_def, mul_add, mul_one]; omega
      simpa [sq] using (by exact_mod_cast this : ((p * p : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
    calc ((p + h : ℕ) : ℝ) = (p : ℝ) + (h : ℝ) := by push_cast; rfl
      _ ≤ 3 * (p : ℝ) := hph_le
      _ ≤ (ε * (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right h3.le (by positivity)
      _ = ε * (p : ℝ) ^ 2 := by ring
      _ ≤ ε * ((r - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hp2_le hε.le
  obtain ⟨ell, s, hell_ge, h5lt2, h2lt5⟩ :=
    exists_large_upper_convergent_gen (q := 5) (by decide) (by decide) r (by nlinarith)
      (max 6 (max K₀ (max h (M + 6))))
  have hell6 : 6 ≤ ell := le_trans (le_max_left _ _) hell_ge
  have hell_K0 : K₀ ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell_ge
  have hell_h : h ≤ ell :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
  have hell_M : M + 6 ≤ ell :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
  have h2s_lt : 2 ^ s < 2 * 5 ^ ell := by
    by_contra hge; push Not at hge
    have h1 : (2 * 5 ^ ell) ^ r ≤ (2 ^ s) ^ r := Nat.pow_le_pow_left hge r
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at h1
    have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have h2 : 2 * 5 ^ (r * ell) ≤ 2 ^ r * 5 ^ (r * ell) := Nat.mul_le_mul_right _ h2r
    omega
  have hlo : 2 * ell < s := by
    have h1 : 2 ^ (2 * ell) < 2 ^ s := by
      rw [pow_mul]; exact lt_trans (Nat.pow_lt_pow_left (by decide : 2 ^ 2 < 5) (by omega)) h5lt2
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  have hhi : s < 3 * ell := by
    have h258 : ∀ k : ℕ, 2 ≤ k → 2 * 5 ^ k < 8 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        calc 2 * 5 ^ (k + 1) = 5 * (2 * 5 ^ k) := by rw [pow_succ]; ring
          _ < 5 * 8 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ ≤ 8 * 8 ^ k := Nat.mul_le_mul_right _ (by decide)
          _ = 8 ^ (k + 1) := by rw [pow_succ']
    have h1 : 2 ^ s < 2 ^ (3 * ell) := by
      rw [pow_mul]; exact lt_trans h2s_lt (h258 ell (by omega))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  set K := r * ell with hK_def
  set S := r * s with hS_def
  set a := quinticStrictRaneyInterlaced ell s p h with ha_def
  obtain ⟨ha_len, ha_sum, ha_pos, ha_strict, ha_prim⟩ :=
    quintic_raney_and_prim (by omega) hp2 hh2 hph hlo hhi
  have hceilS5 : ceilS5 K = S := by
    refine ceilS5_unique (by rw [hK_def]; nlinarith) ?_ ?_
    · rw [hK_def, hS_def, mul_comm r ell, mul_comm r s, pow_mul 5 ell r, pow_mul 2 s r]
      exact Nat.pow_lt_pow_left h5lt2 (by nlinarith)
    · exact h2lt5
  have ha_corr : IsQuinticCorridorWord K a := ⟨ha_len, ha_pos, by rw [ha_sum, hceilS5]⟩
  have hD_pos : 0 < cycD 5 a := by
    unfold cycD; rw [ha_sum, ha_len, ← hr_def]
    have h1 : (5 : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (5 : ℤ) ell r, pow_mul (2 : ℤ) s r]
      exact_mod_cast Nat.pow_lt_pow_left h5lt2 (by nlinarith)
    linarith
  have hboth := hsand_all ell s p h (by omega) (by omega) hp2 hh2 hph h5lt2
  set U := 2 ^ s; set V := 5 ^ ell
  have hM_lt : M < redDenom 5 a := by
    have hpos_red : 0 < 19 * redDenom 5 a := by
      have hD_nat_pos : 0 < (cycD 5 a).natAbs := Int.natAbs_pos.mpr hD_pos.ne'
      have hg_le := Nat.le_of_dvd hD_nat_pos (Nat.gcd_dvd_left (cycD 5 a).natAbs (cycQ 5 a).natAbs)
      have hg_pos := Nat.gcd_pos_of_pos_left (cycQ 5 a).natAbs hD_nat_pos
      exact Nat.mul_pos (by decide) (Nat.div_pos hg_le hg_pos)
    have hle1 : U ^ (p + h - 2) ≤ 19 * redDenom 5 a :=
      calc U ^ (p + h - 2) = U ^ (p - 1) * U ^ (h - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ lucasQuot U V p * lucasQuot U V h :=
            Nat.mul_le_mul (lucasQuot_ge_pow_40b U V (by omega)) (lucasQuot_ge_pow_40b U V (by omega))
        _ ≤ 19 * redDenom 5 a := Nat.le_of_dvd hpos_red hboth.2
    have h2s_ge : 2 ^ ell ≤ U ^ (p + h - 2) :=
      calc 2 ^ ell ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
        _ = U ^ 1 := (pow_one _).symm
        _ ≤ U ^ (p + h - 2) := Nat.pow_le_pow_right (by positivity) (by omega)
    have h19M : 19 * M < 2 ^ ell := by
      have h25 : 19 < 2 ^ 5 := by decide
      have hM2 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      have hpow : 2 ^ 5 * 2 ^ (M + 1) ≤ 2 ^ ell := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    omega
  have hU_ge_h : h ≤ U := by
    have : ell < s := by omega
    have : s < 2 ^ s := Nat.lt_two_pow_self
    omega
  have hFh_le : lucasQuot U V h ≤ U ^ h := lucasQuot_le_pow_40b h5lt2 (by omega) hU_ge_h
  have hFp_sub : (U - V) * lucasQuot U V p ≤ U ^ p := by
    rw [lucasQuot_mul_sub_40b h5lt2.le p]; exact Nat.sub_le _ _
  have hM_pos : 0 < (U - V) * lucasQuot U V p * lucasQuot U V h := by
    have h1 : 0 < U ^ p - V ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h5lt2 (by omega))
    rw [← lucasQuot_mul_sub_40b h5lt2.le p] at h1
    exact Nat.mul_pos h1 (lucasQuot_pos_40b h5lt2 (by omega))
  have hred_le : redDenom 5 a ≤ U ^ (p + h) :=
    calc redDenom 5 a ≤ (U - V) * lucasQuot U V p * lucasQuot U V h := Nat.le_of_dvd hM_pos hboth.1
      _ ≤ U ^ p * U ^ h := Nat.mul_le_mul hFp_sub hFh_le
      _ = U ^ (p + h) := (pow_add U p h).symm
  have hD_ge : U ^ (r - 1) ≤ (cycD 5 a).natAbs := by
    have hD_nat : (cycD 5 a).natAbs = U ^ r - V ^ r := by
      have h1 : cycD 5 a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
        unfold cycD
        rw [ha_sum, ha_len, ← hr_def, Nat.cast_sub (Nat.pow_le_pow_left h5lt2.le r)]
        dsimp only [U, V]; push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
      rw [h1, Int.natAbs_natCast]
    rw [hD_nat, ← lucasQuot_mul_sub_40b h5lt2.le r]
    calc U ^ (r - 1) = 1 * U ^ (r - 1) := (one_mul _).symm
      _ ≤ (U - V) * lucasQuot U V r := Nat.mul_le_mul (by omega) (lucasQuot_ge_pow_40b U V (by nlinarith))
  have hDR_eq : (cycD 5 a : ℝ) = ((cycD 5 a).natAbs : ℝ) := by
    have hZ : cycD 5 a = ((cycD 5 a).natAbs : ℤ) := (Int.natAbs_of_nonneg hD_pos.le).symm
    rw [hZ]; simp
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.one_le_pow s 2 (by decide)
  have hred_rpow : (redDenom 5 a : ℝ) ≤ (cycD 5 a : ℝ) ^ ε :=
    calc (redDenom 5 a : ℝ) ≤ ((U ^ (p + h) : ℕ) : ℝ) := by exact_mod_cast hred_le
      _ = (U : ℝ) ^ ((p + h : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (U : ℝ) ^ (ε * ((r - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hph_eps
      _ = ((U : ℝ) ^ ((r - 1 : ℕ) : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul (by linarith)]
      _ = (((U ^ (r - 1) : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast, ← Nat.cast_pow]
      _ ≤ (cycD 5 a : ℝ) ^ ε := by
          rw [hDR_eq]; exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD_ge) hε.le
  have hgcd_rpow : (cycD 5 a : ℝ) ^ (1 - ε) ≤
      (Nat.gcd (cycD 5 a).natAbs (cycQ 5 a).natAbs : ℝ) := by
    have hD_posR : (0 : ℝ) < (cycD 5 a : ℝ) := by exact_mod_cast hD_pos
    have hprod_eq : (redDenom 5 a : ℝ) * (Nat.gcd (cycD 5 a).natAbs (cycQ 5 a).natAbs : ℝ) =
        (cycD 5 a : ℝ) := by
      rw [hDR_eq]
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (cycD 5 a).natAbs (cycQ 5 a).natAbs)
    have hred_pos : (0 : ℝ) < (redDenom 5 a : ℝ) := by exact_mod_cast (by omega : 0 < redDenom 5 a)
    have hsplit : (cycD 5 a : ℝ) = (cycD 5 a : ℝ) ^ ε * (cycD 5 a : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hD_posR, add_sub_cancel, Real.rpow_one]
    have hmul : (redDenom 5 a : ℝ) * (cycD 5 a : ℝ) ^ (1 - ε) ≤
        (redDenom 5 a : ℝ) * (Nat.gcd (cycD 5 a).natAbs (cycQ 5 a).natAbs : ℝ) := by
      conv_rhs => rw [hprod_eq, hsplit]
      exact mul_le_mul_of_nonneg_right hred_rpow (by positivity)
    exact le_of_mul_le_mul_left hmul hred_pos
  exact ⟨K, le_trans hell_K0 (Nat.le_mul_of_pos_left ell (by nlinarith)),
    a, ha_strict, ha_corr, ha_prim, hD_pos, hM_lt, hred_rpow, hgcd_rpow⟩

end Pillar2BQuinticCancellation

/-! ## Pillar 2C — `3x - 1` Lower-Convergent Infinite Strict Raney `D^{1 - o(1)}` Cancellation Family -/

section Pillar2CMinusCollatzCancellation

/-- Lower corridor exponent `floorS K = ⌊K log₂ 3⌋` for `3x - 1` (`2^S < 3^K < 2 · 2^S`). -/
def floorS (K : ℕ) : ℕ := Nat.log 2 (3 ^ K)

private lemma floorS_spec {K : ℕ} (hK : 1 ≤ K) : 2 ^ floorS K < 3 ^ K ∧ 3 ^ K < 2 * 2 ^ floorS K := by
  have h3_pos : 3 ^ K ≠ 0 := by positivity
  have hle : 2 ^ floorS K ≤ 3 ^ K := Nat.pow_log_le_self 2 h3_pos
  have hlt : 3 ^ K < 2 ^ (floorS K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hS_pos : 1 ≤ floorS K := by
    have : 2 ^ 1 ≤ 3 ^ K := le_trans (by decide : 2 ^ 1 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hK)
    exact Nat.le_log_of_pow_le (by norm_num) this
  constructor
  · rcases hle.eq_or_lt with h | h
    · exfalso
      have hodd : Odd (3 ^ K) := (by decide : Odd 3).pow
      have hev : Even (2 ^ floorS K) := even_two.pow_of_ne_zero (by omega)
      rw [h] at hev
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · exact h
  · rwa [pow_succ'] at hlt

private lemma floorS_unique {K S : ℕ} (hK : 1 ≤ K) (h1 : 2 ^ S < 3 ^ K) (h2 : 3 ^ K < 2 * 2 ^ S) :
    floorS K = S := by
  obtain ⟨g1, g2⟩ := floorS_spec hK
  have a1 : 2 ^ S < 2 ^ (floorS K + 1) := by rw [pow_succ']; omega
  have a2 : 2 ^ floorS K < 2 ^ (S + 1) := by rw [pow_succ']; omega
  have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
  have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a2
  omega

/-- Positive valuation words in the `3x - 1` lower corridor `S = ⌊K log₂ 3⌋` (`D = 2^S - 3^K < 0`). -/
def IsLowerCorridorWord (K : ℕ) (a : List ℕ) : Prop :=
  a.length = K ∧ (∀ v ∈ a, 1 ≤ v) ∧ a.sum = floorS K

/-- **Pillar 2.2 — `3x - 1` Lower-Convergent Infinite Strict Raney `D^{1 - o(1)}` Cancellation Family:**
Using lower convergents `2^s < 3^ℓ` (`3^{r ℓ} < 2 · 2^{r s}`, so `S = ⌊K log₂ 3⌋` and
`cycD 3 a = 2^S - 3^K < 0`, matching the positive-cycle sign condition `(-1) * cycD 3 a > 0` of
`3x - 1`), proves:
1. Exact two-sided Lucas-quotient divisibility sandwich with `U = 3^ℓ > V = 2^s`:
   `redDenom 3 a ∣ (3^ℓ - 2^s) * F_p * F_h` and `F_p * F_h ∣ 5771 * redDenom 3 a`.
2. For every `ε > 0`, `K₀ : ℕ`, and `M : ℕ`, there exist `K ≥ K₀` and a primitive, strict Raney
   `3x - 1` lower-corridor word `a` with `cycD 3 a < 0` (`3^K - 2^S > 0`), `M < redDenom 3 a`,
   `(redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε`, and
   `((cycD 3 a).natAbs : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)`! -/
theorem minus_collatz_lower_convergent_subexp_denom_family :
    (∀ ell s p h : ℕ, 7 ≤ ell → ell + 3 ≤ s → 2 ≤ p → 2 ≤ h → Nat.Coprime p h →
      2 ^ s < 3 ^ ell →
      redDenom 3 (strictRaneyInterlaced ell s p h) ∣
        (3 ^ ell - 2 ^ s) * lucasQuot (3 ^ ell) (2 ^ s) p * lucasQuot (3 ^ ell) (2 ^ s) h ∧
      lucasQuot (3 ^ ell) (2 ^ s) p * lucasQuot (3 ^ ell) (2 ^ s) h ∣
        5771 * redDenom 3 (strictRaneyInterlaced ell s p h)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
      IsStrictRaney a ∧ IsLowerCorridorWord K a ∧ IsPrimitiveWord a ∧
      cycD 3 a < 0 ∧
      M < redDenom 3 a ∧
      (redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε ∧
      ((cycD 3 a).natAbs : ℝ) ^ (1 - ε) ≤ (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ)) := by
  have hsand_all : ∀ ell s p h : ℕ, 7 ≤ ell → ell + 3 ≤ s → 2 ≤ p → 2 ≤ h → Nat.Coprime p h →
      2 ^ s < 3 ^ ell →
      redDenom 3 (strictRaneyInterlaced ell s p h) ∣
        (3 ^ ell - 2 ^ s) * lucasQuot (3 ^ ell) (2 ^ s) p * lucasQuot (3 ^ ell) (2 ^ s) h ∧
      lucasQuot (3 ^ ell) (2 ^ s) p * lucasQuot (3 ^ ell) (2 ^ s) h ∣
        5771 * redDenom 3 (strictRaneyInterlaced ell s p h) := by
    intro ell s p h hell hs hp hh hph h2lt3
    have hb := strictRaneyInterlaced_both_bounds hell hs hp hh hph (ne_of_lt h2lt3)
    exact ⟨by simpa [max_eq_right h2lt3.le, min_eq_left h2lt3.le] using hb.1,
      by simpa [max_eq_right h2lt3.le, min_eq_left h2lt3.le] using hb.2.1⟩
  refine ⟨hsand_all, ?_⟩
  intro ε hε K₀ M
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 / ε)
  set p : ℕ := max 2 N0 with hp_def
  set h : ℕ := p + 1 with hh_def
  set r : ℕ := p * h with hr_def
  have hp2 : 2 ≤ p := le_max_left _ _
  have hh2 : 2 ≤ h := by omega
  have hph : Nat.Coprime p h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  have hph_eps : ((p + h : ℕ) : ℝ) ≤ ε * ((r - 1 : ℕ) : ℝ) := by
    have hpR : (3 / ε) < (p : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    have h3 : (3 : ℝ) < ε * (p : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hpR
    have hph_le : (p + h : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast (show p + h ≤ 3 * p by omega)
    have hp2_le : (p : ℝ) ^ 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have : p * p ≤ r - 1 := by rw [hr_def, hh_def, mul_add, mul_one]; omega
      simpa [sq] using (by exact_mod_cast this : ((p * p : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ))
    calc ((p + h : ℕ) : ℝ) = (p : ℝ) + (h : ℝ) := by push_cast; rfl
      _ ≤ 3 * (p : ℝ) := hph_le
      _ ≤ (ε * (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right h3.le (by positivity)
      _ = ε * (p : ℝ) ^ 2 := by ring
      _ ≤ ε * ((r - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hp2_le hε.le
  obtain ⟨ell, s, hell_ge, h2lt3, h3lt2⟩ :=
    exists_large_lower_convergent_gen (q := 3) (by decide) (by decide) r (by nlinarith)
      (max 15 (max K₀ (max h (M + 14))))
  have hell15 : 15 ≤ ell := le_trans (le_max_left _ _) hell_ge
  have hell_K0 : K₀ ≤ ell := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hell_ge
  have hell_h : h ≤ ell :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
  have hell_M : M + 14 ≤ ell :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hell_ge
  have h3_lt_2s : 3 ^ ell < 2 * 2 ^ s := by
    by_contra hge; push Not at hge
    have h1 : (2 * 2 ^ s) ^ r ≤ (3 ^ ell) ^ r := Nat.pow_le_pow_left hge r
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r] at h1
    have h2r : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have h2 : 2 * 2 ^ (r * s) ≤ 2 ^ r * 2 ^ (r * s) := Nat.mul_le_mul_right _ h2r
    omega
  -- Prove 3 * ell < 2 * s (via 4 * 8^ell < 9^ell < 4 * 4^s for ell ≥ 12) and 3 * s < 5 * ell
  have hlo : 3 * ell < 2 * s := by
    have h489 : ∀ k : ℕ, 12 ≤ k → 4 * 8 ^ k < 9 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        calc 4 * 8 ^ (k + 1) = 8 * (4 * 8 ^ k) := by rw [pow_succ]; ring
          _ < 8 * 9 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ ≤ 9 * 9 ^ k := Nat.mul_le_mul_right _ (by decide)
          _ = 9 ^ (k + 1) := by rw [pow_succ']
    have hsq : 9 ^ ell < 4 * 4 ^ s := by
      have h1 := Nat.pow_lt_pow_left h3_lt_2s (n := 2) (by decide)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ell 2, mul_comm s 2, pow_mul, pow_mul] at h1
      simpa using h1
    have h4lt : 4 * 8 ^ ell < 4 * 4 ^ s := lt_trans (h489 ell (by omega)) hsq
    have h8lt4 : 8 ^ ell < 4 ^ s := Nat.lt_of_mul_lt_mul_left h4lt
    have hpow : 2 ^ (3 * ell) < 2 ^ (2 * s) := by rw [pow_mul, pow_mul]; exact h8lt4
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hhi : 3 * s < 5 * ell := by
    have h1 : (2 ^ s) ^ 3 < (3 ^ ell) ^ 3 := Nat.pow_lt_pow_left h2lt3 (by decide)
    rw [← pow_mul, ← pow_mul] at h1
    have h27 : (3 ^ 3) ^ ell < (2 ^ 5) ^ ell := Nat.pow_lt_pow_left (by decide) (by omega)
    rw [← pow_mul, ← pow_mul] at h27
    have hpow : 2 ^ (3 * s) < 2 ^ (5 * ell) := by
      calc 2 ^ (3 * s) = 2 ^ (s * 3) := by rw [mul_comm]
        _ < 3 ^ (ell * 3) := h1
        _ = 3 ^ (3 * ell) := by rw [mul_comm]
        _ < 2 ^ (5 * ell) := h27
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  set K := r * ell with hK_def
  set S := r * s with hS_def
  set a := strictRaneyInterlaced ell s p h with ha_def
  have hs_ge : ell + 3 ≤ s := by omega
  have hB : ∀ i, (interlacedBlock ell s p h i).length = ell ∧
      (interlacedBlock ell s p h i).sum = s := fun i =>
    ⟨(interlacedBlock_specs_40b (by omega) hs_ge i).1,
     (interlacedBlock_specs_40b (by omega) hs_ge i).2.1⟩
  have hw_len : (interlacedWord ell s p h).length = K :=
    flatten_range_length_40b (interlacedBlock ell s p h) ell (fun i => (hB i).1) r
  have hw_sum : (interlacedWord ell s p h).sum = S :=
    flatten_range_sum_40b (interlacedBlock ell s p h) s (fun i => (hB i).2) r
  have hw_pos : ∀ v ∈ interlacedWord ell s p h, 1 ≤ v := by
    intro v hv
    simp only [interlacedWord, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (interlacedBlock_specs_40b (by omega) hs_ge i).2.2 v hvl
  have ha_len : a.length = K := by rw [ha_def, strictRaneyInterlaced, List.length_rotate, hw_len]
  have ha_sum : a.sum = S := by
    rw [ha_def, strictRaneyInterlaced, (List.rotate_perm _ 4).sum_eq, hw_sum]
  have ha_pos : ∀ v ∈ a, 1 ≤ v := fun v hv => hw_pos v (List.mem_rotate.mp hv)
  -- Strict Raney & primitivity (identical to 3x+1 since 3*ell < 2*s and 3*s < 5*ell hold!)
  have hdisc : ∀ m < K, m ≠ 4 →
      ((K : ℤ) * (((interlacedWord ell s p h).take m).sum : ℤ) - (m : ℤ) * (S : ℤ)) <
        ((K : ℤ) * 7 - 4 * (S : ℤ)) := by
    intro m hm hm4
    set i := m / ell; set j := m % ell
    have hi_lt : i < r := Nat.div_lt_of_lt_mul (by rw [hK_def, mul_comm] at hm; exact hm)
    have hj_lt : j < ell := Nat.mod_lt m (by omega)
    have hm_eq : m = i * ell + j := by rw [mul_comm, Nat.div_add_mod]
    have htake : ((interlacedWord ell s p h).take m).sum =
        i * s + ((interlacedBlock ell s p h i).take j).sum := by
      rw [hm_eq]; exact flatten_take_sum_40b (interlacedBlock ell s p h) ell s hB r i j hi_lt hj_lt.le
    have hblock : (ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ) <
        (ell : ℤ) * 7 - 4 * (s : ℤ) := by
      by_cases hj6 : j < 6
      · have htake_pref : (interlacedBlock ell s p h i).take j =
            (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).take j := by
          unfold interlacedBlock
          have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
            cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
          exact List.take_append_of_le_length (by omega)
        rw [htake_pref]
        by_cases hi0 : i = 0
        · rw [hi0] at hm_eq ⊢
          have hj4 : j ≠ 4 := by omega
          simp only [Nat.zero_mod, decide_true, rectPrefix]
          interval_cases j <;> first | exact absurd rfl hj4 | (simp; omega)
        · have hnot_both : ¬ (i % p = 0 ∧ i % h = 0) := by
            rintro ⟨h1, h2⟩
            have hdph := hph.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdph
            rw [hr_def] at hi_lt; omega
          cases hdp : decide (i % p = 0) <;> cases hdh : decide (i % h = 0)
          · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
          · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
          · simp only [rectPrefix]; interval_cases j <;> simp <;> omega
          · exfalso; exact hnot_both ⟨of_decide_eq_true hdp, of_decide_eq_true hdh⟩
      · have hplen : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).length = 6 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have hpsum : (rectPrefix (decide (i % p = 0)) (decide (i % h = 0))).sum = 9 := by
          cases decide (i % p = 0) <;> cases decide (i % h = 0) <;> decide
        have hfs_take : ((floorSuffix ell s).take (j - 6)).sum = (j - 6) * (s - 9) / (ell - 6) := by
          have hgen : ∀ k ≤ ell - 6, ((floorSuffix ell s).take k).sum = k * (s - 9) / (ell - 6) := by
            intro k hk; induction k with
            | zero => simp
            | succ k ih =>
              have hlt : k < (floorSuffix ell s).length := by simp [floorSuffix]; omega
              rw [List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, ih (by omega)]
              simp only [floorSuffix, List.getElem_map, List.getElem_range]
              have hmono : k * (s - 9) / (ell - 6) ≤ (k + 1) * (s - 9) / (ell - 6) :=
                Nat.div_le_div_right (Nat.mul_le_mul_right (s - 9) (Nat.le_succ k))
              omega
          exact hgen (j - 6) (by omega)
        have htake_suf : ((interlacedBlock ell s p h i).take j).sum =
            9 + (j - 6) * (s - 9) / (ell - 6) := by
          unfold interlacedBlock
          rw [List.take_append, List.take_of_length_le (by omega), hplen, List.sum_append, hpsum, hfs_take]
        rw [htake_suf]
        have hle0 : ell * (9 + (j - 6) * (s - 9) / (ell - 6)) ≤ j * s := by
          refine Nat.le_of_mul_le_mul_left ?_ (show 0 < ell - 6 by omega)
          have h1 : (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6))) ≤
              (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) := by
            calc (ell - 6) * (ell * (9 + (j - 6) * (s - 9) / (ell - 6)))
                = (ell - 6) * (ell * 9) + ell * ((ell - 6) * ((j - 6) * (s - 9) / (ell - 6))) := by ring
              _ ≤ (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left ell (Nat.mul_div_le _ _)) _
          have h2 : (ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) ≤ (ell - 6) * (j * s) := by
            have hz : (((ell - 6) * (ell * 9) + ell * ((j - 6) * (s - 9)) : ℕ) : ℤ) ≤
                (((ell - 6) * (j * s) : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
                Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ ell),
                Nat.cast_sub (by omega : 6 ≤ j), Nat.cast_sub (by omega : 9 ≤ s)]
              push_cast
              have hid : ((ell : ℤ) - 6) * ((j : ℤ) * s) -
                  (((ell : ℤ) - 6) * ((ell : ℤ) * 9) + (ell : ℤ) * (((j : ℤ) - 6) * ((s : ℤ) - 9))) =
                  ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) := by ring
              have hnn : 0 ≤ ((ell : ℤ) - j) * (6 * (s : ℤ) - 9 * ell) :=
                mul_nonneg (by omega) (by omega)
              linarith
            exact_mod_cast hz
          exact le_trans h1 h2
        have hle0Z : (ell : ℤ) * (9 + (j - 6) * (s - 9) / (ell - 6) : ℕ) ≤ (j : ℤ) * (s : ℤ) := by
          exact_mod_cast hle0
        omega
    rw [htake, hm_eq, hK_def, hS_def]
    have hid1 : ((r * ell : ℕ) : ℤ) * ((i * s + ((interlacedBlock ell s p h i).take j).sum : ℕ) : ℤ) -
        ((i * ell + j : ℕ) : ℤ) * ((r * s : ℕ) : ℤ) =
        (r : ℤ) * ((ell : ℤ) * (((interlacedBlock ell s p h i).take j).sum : ℤ) - (j : ℤ) * (s : ℤ)) := by
      push_cast; ring
    have hid2 : ((r * ell : ℕ) : ℤ) * 7 - 4 * ((r * s : ℕ) : ℤ) =
        (r : ℤ) * ((ell : ℤ) * 7 - 4 * (s : ℤ)) := by push_cast; ring
    rw [hid1, hid2]
    exact mul_lt_mul_of_pos_left hblock (by exact_mod_cast (show 0 < r by nlinarith))
  have hw4 : ((interlacedWord ell s p h).take 4).sum = 7 := by
    have h1 := flatten_take_sum_40b (interlacedBlock ell s p h) ell s hB r 0 4 (by nlinarith) (by omega)
    simp only [zero_mul, zero_add] at h1
    rw [interlacedWord, h1]
    have h0 : interlacedBlock ell s p h 0 = [1, 2, 2, 2, 1, 1] ++ floorSuffix ell s := by
      simp [interlacedBlock, rectPrefix]
    rw [h0, List.take_append_of_le_length (by decide)]; decide
  have ha_strict : IsStrictRaney a := by
    intro t ht0 htK
    rw [ha_len] at htK ⊢; rw [ha_sum]
    set w := interlacedWord ell s p h
    have hrot : a = w.drop 4 ++ w.take 4 := by
      rw [ha_def, strictRaneyInterlaced]
      exact List.rotate_eq_drop_append_take (by rw [hw_len, hK_def]; nlinarith)
    have hdrop_len : (w.drop 4).length = K - 4 := by rw [List.length_drop, hw_len]
    have hdrop_sum : (w.drop 4).sum = S - 7 := by
      have := List.sum_take_add_sum_drop w 4; rw [hw4, hw_sum] at this; omega
    have htake_a : (a.take t).sum =
        if t ≤ K - 4 then (w.take (4 + t)).sum - 7 else S - 7 + (w.take (t - (K - 4))).sum := by
      rw [hrot]
      split_ifs with hle
      · rw [List.take_append_of_le_length (by rw [hdrop_len]; exact hle)]
        have hs := congrArg List.sum (List.take_add (l := w) (i := 4) (j := t))
        rw [List.sum_append, hw4] at hs; omega
      · rw [List.take_append, List.take_of_length_le (by rw [hdrop_len]; omega), hdrop_len,
          List.take_take, Nat.min_eq_left (by omega), List.sum_append, hdrop_sum]
    rw [htake_a]
    have h7le : 7 ≤ S := by rw [hS_def]; nlinarith
    split_ifs with hle
    · have hw4_le : 7 ≤ (w.take (4 + t)).sum := by
        rw [List.take_add, List.sum_append, hw4]; omega
      by_cases h4t : 4 + t = K
      · have hwt : (w.take (4 + t)).sum = S := by rw [h4t, ← hw_len, List.take_length, hw_sum]
        rw [hwt]
        have h0 := hdisc 0 (by rw [hK_def]; nlinarith) (by decide)
        simp only [List.take_zero, List.sum_nil, Nat.cast_zero, mul_zero] at h0
        have hz : ((K * (S - 7) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub h7le]; push_cast
          have h4tZ : (4 : ℤ) + (t : ℤ) = (K : ℤ) := by exact_mod_cast h4t
          nlinarith
        exact_mod_cast hz
      · have hd := hdisc (4 + t) (by omega) (by omega)
        have hz : ((K * ((w.take (4 + t)).sum - 7) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub hw4_le]; push_cast at hd ⊢; linarith
        exact_mod_cast hz
    · set u := t - (K - 4)
      have hK4 : 4 ≤ K := by
        rw [hK_def]
        exact le_trans (by omega : 4 ≤ ell) (Nat.le_mul_of_pos_left ell (by rw [hr_def]; nlinarith))
      have hd := hdisc u (by omega) (by omega)
      have hz : ((K * (S - 7 + (w.take u).sum) : ℕ) : ℤ) < ((t * S : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h7le]
        have htZ : (t : ℤ) = (K : ℤ) - 4 + (u : ℤ) := by omega
        push_cast at hd ⊢; rw [htZ]; linarith
      exact_mod_cast hz
  have ha_prim : IsPrimitiveWord a := by
    intro i hi0 hiK hrot
    rw [ha_len] at hiK
    have h1 := ha_strict i hi0 (by rw [ha_len]; exact hiK)
    have h2 := ha_strict (K - i) (by omega) (by rw [ha_len]; omega)
    rw [ha_len, ha_sum] at h1 h2
    have h3 : (a.take (K - i)).sum + (a.take i).sum = S := by
      have e1 : a.rotate i = a.drop i ++ a.take i := List.rotate_eq_drop_append_take (by rw [ha_len]; omega)
      have e2 : (a.rotate i).take (K - i) = a.drop i := by
        rw [e1, List.take_left' (by rw [List.length_drop, ha_len])]
      rw [hrot] at e2; rw [e2]
      have := List.sum_take_add_sum_drop a i; rw [ha_sum] at this; omega
    have hmul : K * ((a.take (K - i)).sum + (a.take i).sum) < ((K - i) + i) * S := by
      rw [mul_add, add_mul]; omega
    rw [h3, Nat.sub_add_cancel hiK.le] at hmul; omega
  have hfloorS : floorS K = S := by
    refine floorS_unique (by rw [hK_def]; nlinarith) ?_ ?_
    · rw [hK_def, hS_def, mul_comm r ell, mul_comm r s, pow_mul 2 s r, pow_mul 3 ell r]
      exact Nat.pow_lt_pow_left h2lt3 (by nlinarith)
    · exact h3lt2
  have ha_corr : IsLowerCorridorWord K a := ⟨ha_len, ha_pos, by rw [ha_sum, hfloorS]⟩
  have hD_neg : cycD 3 a < 0 := by
    unfold cycD; rw [ha_sum, ha_len, hK_def, hS_def]
    have h1 : (2 : ℤ) ^ (r * s) < (3 : ℤ) ^ (r * ell) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (2 : ℤ) s r, pow_mul (3 : ℤ) ell r]
      exact_mod_cast Nat.pow_lt_pow_left h2lt3 (by nlinarith)
    linarith
  have hboth := strictRaneyInterlaced_both_bounds (by omega) hs_ge hp2 hh2 hph (ne_of_lt h2lt3)
  simp only [max_eq_right h2lt3.le, min_eq_left h2lt3.le] at hboth
  set U := 3 ^ ell; set V := 2 ^ s
  have hM_lt : M < redDenom 3 a := by
    have h3e_ge : 2 ^ (ell + 3) ≤ U ^ (p + h - 2) :=
      calc 2 ^ (ell + 3) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge
        _ ≤ U := h2lt3.le
        _ = U ^ 1 := (pow_one _).symm
        _ ≤ U ^ (p + h - 2) := Nat.pow_le_pow_right (by positivity) (by omega)
    have hlt_5771 : 5771 * M < 2 ^ (ell + 3) := by
      have h213 : 5771 < 2 ^ 13 := by decide
      have hM_lt2 : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
      have hpow_split : 2 ^ 13 * 2 ^ (M + 1) ≤ 2 ^ (ell + 3) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hlb : U ^ (p + h - 2) ≤ 5771 * redDenom 3 a := hboth.2.2
    omega
  have hU_ge_h : h ≤ U := by
    have : ell < 2 ^ ell := Nat.lt_two_pow_self
    have : 2 ^ ell ≤ 3 ^ ell := Nat.pow_le_pow_left (by decide) ell
    omega
  have hFh_le : lucasQuot U V h ≤ U ^ h := lucasQuot_le_pow_40b h2lt3 (by omega) hU_ge_h
  have hFp_sub : (U - V) * lucasQuot U V p ≤ U ^ p := by
    rw [lucasQuot_mul_sub_40b h2lt3.le p]; exact Nat.sub_le _ _
  have hM_pos : 0 < (U - V) * lucasQuot U V p * lucasQuot U V h := by
    have h1 : 0 < U ^ p - V ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h2lt3 (by omega))
    rw [← lucasQuot_mul_sub_40b h2lt3.le p] at h1
    exact Nat.mul_pos h1 (lucasQuot_pos_40b h2lt3 (by omega))
  have hred_le : redDenom 3 a ≤ U ^ (p + h) :=
    calc redDenom 3 a ≤ (U - V) * lucasQuot U V p * lucasQuot U V h := Nat.le_of_dvd hM_pos hboth.1
      _ ≤ U ^ p * U ^ h := Nat.mul_le_mul hFp_sub hFh_le
      _ = U ^ (p + h) := (pow_add U p h).symm
  have hD_ge : U ^ (r - 1) ≤ (cycD 3 a).natAbs := by
    have hD_nat : (cycD 3 a).natAbs = U ^ r - V ^ r := by
      have h1 : cycD 3 a = -(((U ^ r - V ^ r : ℕ) : ℤ)) := by
        unfold cycD
        rw [ha_sum, ha_len, hK_def, hS_def, Nat.cast_sub (Nat.pow_le_pow_left h2lt3.le r)]
        dsimp only [U, V]; push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]; ring
      rw [h1, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hD_nat, ← lucasQuot_mul_sub_40b h2lt3.le r]
    calc U ^ (r - 1) = 1 * U ^ (r - 1) := (one_mul _).symm
      _ ≤ (U - V) * lucasQuot U V r := Nat.mul_le_mul (by omega) (lucasQuot_ge_pow_40b U V (by nlinarith))
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.one_le_pow ell 3 (by decide)
  have hred_rpow : (redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε :=
    calc (redDenom 3 a : ℝ) ≤ ((U ^ (p + h) : ℕ) : ℝ) := by exact_mod_cast hred_le
      _ = (U : ℝ) ^ ((p + h : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (U : ℝ) ^ (ε * ((r - 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hU_ge1 hph_eps
      _ = ((U : ℝ) ^ ((r - 1 : ℕ) : ℝ)) ^ ε := by rw [mul_comm, Real.rpow_mul (by linarith)]
      _ = (((U ^ (r - 1) : ℕ) : ℝ)) ^ ε := by rw [Real.rpow_natCast, ← Nat.cast_pow]
      _ ≤ ((cycD 3 a).natAbs : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hD_ge) hε.le
  have hgcd_rpow : ((cycD 3 a).natAbs : ℝ) ^ (1 - ε) ≤
      (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
    have hD_posR : (0 : ℝ) < ((cycD 3 a).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne
    have hprod_eq : (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) =
        ((cycD 3 a).natAbs : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left (cycD 3 a).natAbs (cycQ 3 a).natAbs)
    have hred_pos : (0 : ℝ) < (redDenom 3 a : ℝ) := by exact_mod_cast (by omega : 0 < redDenom 3 a)
    have hsplit : ((cycD 3 a).natAbs : ℝ) = ((cycD 3 a).natAbs : ℝ) ^ ε * ((cycD 3 a).natAbs : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hD_posR, add_sub_cancel, Real.rpow_one]
    have hmul : (redDenom 3 a : ℝ) * ((cycD 3 a).natAbs : ℝ) ^ (1 - ε) ≤
        (redDenom 3 a : ℝ) * (Nat.gcd (cycD 3 a).natAbs (cycQ 3 a).natAbs : ℝ) := by
      conv_rhs => rw [hprod_eq, hsplit]
      exact mul_le_mul_of_nonneg_right hred_rpow (by positivity)
    exact le_of_mul_le_mul_left hmul hred_pos
  exact ⟨K, le_trans hell_K0 (Nat.le_mul_of_pos_left ell (by nlinarith)),
    a, ha_strict, ha_corr, ha_prim, hD_neg, hM_lt, hred_rpow, hgcd_rpow⟩

end Pillar2CMinusCollatzCancellation

/-! ## Pillar 1.2 — Master Capstone: 11-Way Full-Conjecture, 10-Way No-Divergence, 4-Way No-Cycles, & 25-Test Elimination Filter Synthesis -/

section MasterSynthesis

/-- **Pillar 1.2 — Master Rosetta Stone & 25-Test Elimination Filter Synthesis:**
Single kernel-verified capstone uniting:
1. The **11-way Full-Conjecture `List.TFAE`** directly on frozen `Collatz.Conjecture` (Wave 38A),
2. The **10-way No-Divergence `List.TFAE`** directly on frozen `Collatz.iter` (Wave 40B Pillar 1),
3. The **4-way No-Nontrivial-Cycles `List.TFAE`** directly on frozen `Collatz.iter` (Wave 37B),
4. **Tests 18–25** of the Elimination Filter across Waves 37–39:
   - **Test 18**: Ternary-martingale moment/conservation countermodel (`lim Γ̃_n < 0`, Wave 37B) AND
     its exponential first-period excess blowup (`≥ c k 2^{k/3}`, Wave 39A),
   - **Test 19**: Unconditional `5x + 1` fine-scale TV entropy floor `8 log(5/4)/(5 log 5) ≤ τ_n^(5)`
     (Wave 37B),
   - **Test 20**: Decoupled coalescing phase-flow countermodel satisfying all local slice laws
     (Wave 37B),
   - **Test 21**: Bernstein–Ridout 6-form product lower-bound barrier (`≥ c > 0`, Wave 38B),
   - **Test 22**: Signed-block averaging exponential `‖G‖₁ ≥ 2^{S/50} h^{-3/2}` barrier (Wave 39B),
   - **Test 23**: BGK trivial-mode invariance `∑_{t ≠ 0} G_U(t) = p Z_p - |A|` (Wave 39B),
   - **Test 24**: All-proper-conductors + all-Fourier-magnitudes reflection barrier (Wave 39B),
   - **Test 25**: Infinite strict Raney `D^{1 - o(1)}` cancellation refuting `log b ≥ c K` on
     `3x + 1` (Wave 39B), `5x + 1`, and `3x - 1`, together with strict unbounded denominator growth
     `b(a) → ∞` along the interlacing family (Wave 40B Pillar 2)! -/
theorem collatz_master_rosetta_and_25_test_synthesis :
    -- (A) 11-Way Full-Conjecture Rosetta Stone (directly on frozen Collatz.Conjecture)
    List.TFAE [
      Collatz.Conjecture,
      (∀ ε : ℚ, 0 < ε → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ f : ℕ → ℕ, Test H f →
        6 * modNineB f - modThreeM f ≤ ε * (H : ℚ)),
      (Tendsto escapeEnergy atTop (nhds 0) ∧ Tendsto cycleEnergy atTop (nhds 0)),
      Tendsto rootArrival atTop (nhds ((1 / 2 : ℝ) * Real.log (4 / 3))),
      Tendsto (fun n : ℕ => pairCollision n / (n : ℝ)) atTop (nhds 0),
      Tendsto (fun n : ℕ => pairCollision (n + 1) - pairCollision n) atTop (nhds 0),
      ((∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
          (∀ r ≥ 1, 2 * f (2 * r) = f r) →
          (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0) ∧
       (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
          (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
          ∀ m ≥ 1, j m = 0)),
      (∃ C : ℝ, ∀ f : ℕ → ℝ, f 1 = 0 →
        BddAbove (Set.range (fun n => |f n|)) →
        Summable (fun n : ℕ => if n > 1 then (n : ℝ) * (f n - f (Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.T n)) ^ 2 else 0) →
        ∀ n ≥ 1, (f n) ^ 2 ≤ C * dirichletEnergy Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly.T f),
      (∀ n : ℕ, 1 ≤ n → ∃ w : List DeMolSym, DeMolReaches (List.replicate n .α) w ∧ DeMolHalting w),
      Tendsto (fun N : ℕ => (hankelMatrix N).det / (shiftedHankelMatrix N).det) atTop (nhds 0),
      Tendsto (fun H : ℕ => (∑' n : ℕ, (dualIter H n : ℝ)) / (H : ℝ)) atTop (nhds 0)
    ] ∧
    -- (B) 10-Way No-Divergence Rosetta Stone (directly on frozen Collatz.iter)
    List.TFAE [
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))),
      Tendsto escapeEnergy atTop (nhds 0),
      Tendsto gammaDefect atTop (nhds 0),
      Tendsto movingSpike atTop (nhds 0),
      (∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
        (∀ r ≥ 1, 2 * f (2 * r) = f r) →
        (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0),
      (∀ x : ℕ, x % 2 = 1 → (∀ j k : ℕ, 0 < k → syrOdd x (j + k) ≠ syrOdd x j) →
        liminf (fun t : ℕ => syrLimit (syrOdd x t) / (syrOdd x t : ℝ)) atTop = 0),
      (escapeDefectFrac = 0),
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w),
      Tendsto signedWindowMax atTop (nhds 0),
      (liminf (fun k : ℕ =>
        (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax)
        atTop = 0)
    ] ∧
    -- (C) 4-Way No-Nontrivial-Cycles Rosetta Stone (directly on frozen Collatz.iter)
    List.TFAE [
      (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4),
      Tendsto cycleEnergy atTop (nhds 0),
      Tendsto lateLoss atTop (nhds 0),
      (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
        (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
        ∀ m ≥ 1, j m = 0)
    ] ∧
    -- (D) Test 18: Martingale moment/conservation barrier + exponential first-period excess blowup
    ((∃ L : ℝ, L < 0 ∧ Tendsto (fun n : ℕ => martDefect n - (1 / 2 : ℝ) * Real.log (4 / 3)) atTop (nhds L)) ∧
     (∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
        c * (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 3) ≤ test18PeriodExcess k)) ∧
    -- (E) Test 19: Unconditional 5x + 1 Syracuse entropy floor
    (0 < 8 * Real.log (5 / 4) / (5 * Real.log 5) ∧
      ∀ n : ℕ, 8 * Real.log (5 / 4) / (5 * Real.log 5) ≤ quinticFineScaleTV n) ∧
    -- (F) Test 20: Decoupled coalescing phase-flow countermodel
    ((∀ t : ℤ, decSliceMass (t - 1) - decSliceMass t = decSignedMass t) ∧
     (∃ F : ℝ, 0 < F ∧ Tendsto (fun m : ℕ => decSliceMass (-(m : ℤ))) atTop (nhds F)) ∧
     (∀ t : ℤ, ∀ u : DecoupledNode, decValid u → decPhase u = t → decSliceProb t u ≤ 3 / 4)) ∧
    -- (G) Test 21: Bernstein–Ridout 6-form product lower-bound barrier
    (∀ x : ℕ, x % 2 = 1 → IsDivergentOrbit x →
      ∀ (α0 β0 γ0 δ0 : ℝ), α0 * δ0 - β0 * γ0 ≠ 0 →
      ∀ (α2 β2 γ2 δ2 : ℤ), α2 * δ2 - β2 * γ2 ≠ 0 →
      ∀ (α3 β3 γ3 δ3 : ℤ), α3 * δ3 - β3 * γ3 ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ,
        ∀ K ≥ K₀,
          c ≤ |α0 * (((3 : ℤ) ^ K : ℤ) : ℝ) + β0 * ((syrCarry x K : ℤ) : ℝ)| *
              |γ0 * (((3 : ℤ) ^ K : ℤ) : ℝ) + δ0 * ((syrCarry x K : ℤ) : ℝ)| *
              padicNormInt 2 (α2 * (3 : ℤ) ^ K + β2 * (syrCarry x K : ℤ)) *
              padicNormInt 2 (γ2 * (3 : ℤ) ^ K + δ2 * (syrCarry x K : ℤ)) *
              padicNormInt 3 (α3 * (3 : ℤ) ^ K + β3 * (syrCarry x K : ℤ)) *
              padicNormInt 3 (γ3 * (3 : ℤ) ^ K + δ3 * (syrCarry x K : ℤ))) ∧
    -- (H) Test 22: Signed-block averaging exponential barrier
    (∀ c : ℕ, ∃ S0 : ℕ, ∀ K S : ℕ, 2 ≤ K → 3 ^ K < 2 ^ S → 2 ^ S < 2 * 3 ^ K → S0 ≤ S →
      ∀ (D : ℕ) [NeZero D], D = 2 ^ S - 3 ^ K →
      ∀ A : Finset (List ℕ),
        (∀ a ∈ A, (∀ v ∈ a, 1 ≤ v) ∧ a.length = K ∧ a.sum = S ∧ IsRaney a) →
        S.choose K ≤ S ^ c * A.card →
      ∀ U : Finset (ZMod D)ˣ, U.Nonempty →
        (2 : ℝ) ^ ((S : ℝ) / 50) * (U.card : ℝ) ^ (-(3 : ℝ) / 2) ≤
          (1 / (D : ℝ)) *
            ∑ t : ZMod D, ‖blockAvgExpSum D A (fun a => ((cycQ 3 a : ℤ) : ZMod D)) U t‖) ∧
    -- (I) Test 23: BGK trivial-mode invariance barrier
    (∀ (p : ℕ) (hp : Nat.Prime p) (A : Finset ℕ) (g : ℕ → ZMod p),
      haveI : NeZero p := ⟨hp.ne_zero⟩
      ∀ U : Finset (ZMod p)ˣ, U.Nonempty →
        ∑ t ∈ Finset.univ.erase (0 : ZMod p), blockAvgExpSum p A g U t =
          (p : ℂ) * ((A.filter (fun a => g a = 0)).card : ℕ) - A.card) ∧
    -- (J) Test 24: All-proper-conductors + all-Fourier-magnitudes reflection barrier
    (∀ (D : ℕ) (_ : 1 < D), Nat.Coprime D 6 →
      have : NeZero D := ⟨by omega⟩
      ∃ A B : Finset (ZMod D), A.card = B.card ∧ (0 : ZMod D) ∈ A ∧ (0 : ZMod D) ∉ B ∧
        (∀ t : ZMod D, 1 < Nat.gcd t.val D → expSum D A id t = expSum D B id t) ∧
        (∀ t : ZMod D, ‖expSum D A id t‖ = ‖expSum D B id t‖)) ∧
    -- (K) Test 25: Infinite strict Raney D^{1-o(1)} cancellation on 3x+1, 5x+1, 3x-1 + redDenom → ∞
    ((∀ c : ℝ, 0 < c → ¬ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ a : List ℕ,
        IsStrictRaney a → IsCorridorWord K a → IsPrimitiveWord a →
          c * (K : ℝ) ≤ Real.log (redDenom 3 a : ℝ)) ∧
     (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧
        0 < cycD 3 a ∧ M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε) ∧
     (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsQuinticCorridorWord K a ∧ IsPrimitiveWord a ∧
        0 < cycD 5 a ∧ M < redDenom 5 a ∧ (redDenom 5 a : ℝ) ≤ (cycD 5 a : ℝ) ^ ε) ∧
     (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsLowerCorridorWord K a ∧ IsPrimitiveWord a ∧
        cycD 3 a < 0 ∧ M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε)) := by
  refine ⟨collatz_eleven_way_rosetta_stone,
    collatz_no_divergence_ten_way_rosetta_stone,
    collatz_no_nontrivial_cycles_rosetta_stone,
    ⟨martingale_moment_conservation_barrier.2.2.2.2.2.2.2.2.2,
     test18_martingale_period_excess_exp_blowup.1⟩,
    quintic_syracuse_entropy_floor_unconditional,
    ⟨decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.1,
     decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.2.2.2.1,
     decoupled_phase_flow_countermodel.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    wave38b_master.2.2.2.2,
    ?_, ?_, all_proper_conductors_and_magnitudes_reflection_barrier, ?_⟩
  · intro c
    obtain ⟨S0, hS0⟩ := signed_block_averaging_exponential_barrier c
    exact ⟨S0, fun K S hK h1 h2 hS D _ hD A hA hcard U hU =>
      (hS0 K S hK h1 h2 hS D hD A hA hcard U hU).2⟩
  · intro p hp A g U hU
    exact (bgk_trivial_mode_invariance_barrier p hp A g).2.1 U hU
  · refine ⟨refutes_uniform_positive_proportion_height_bound, ?_, ?_, ?_⟩
    · intro ε hε K₀ M
      obtain ⟨K, hK, a, h1, h2, h3, h4, h5, h6, _⟩ :=
        strict_raney_interlacing_denom_still_diverges.2 ε hε K₀ M
      exact ⟨K, hK, a, h1, h2, h3, h4, h5, h6⟩
    · intro ε hε K₀ M
      obtain ⟨K, hK, a, h1, h2, h3, h4, h5, h6, _⟩ :=
        quintic_additive_rectangle_exact.2.2 ε hε K₀ M
      exact ⟨K, hK, a, h1, h2, h3, h4, h5, h6⟩
    · intro ε hε K₀ M
      obtain ⟨K, hK, a, h1, h2, h3, h4, h5, h6, _⟩ :=
        minus_collatz_lower_convergent_subexp_denom_family.2 ε hε K₀ M
      exact ⟨K, hK, a, h1, h2, h3, h4, h5, h6⟩

end MasterSynthesis

end Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation

/-! ### Complete EOF Axiom Audit (Every Public Theorem Strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.collatz_no_divergence_ten_way_rosetta_stone
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.redDenom_rotate_gen
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.strict_raney_interlaced_denom_lower_bound
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.strict_raney_interlacing_denom_still_diverges
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.quintic_additive_rectangle_exact
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.minus_collatz_lower_convergent_subexp_denom_family
#print axioms Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation.collatz_master_rosetta_and_25_test_synthesis
