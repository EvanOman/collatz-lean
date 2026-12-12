import Collatz.Statement
import Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
import Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
import Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
import Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
import Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
import Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-!
# Wave 42B — Wave 40–41 Audited Global Summary, Multi-Rotation Projection & Word-Recovery Theory, Exponential-Height (`M · r ≤ V^{1 - δ}`) Cyclotomic Resultants, & General Odd-Multiplier (`q x + 1`) Obstructions

`Collatz.Conjecture` remains **open**. Every theorem below is kernel-verified directly against
frozen `Collatz.Statement` (`Collatz.iter` and `Collatz.Conjecture`) and Waves 36–41, with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, zero warnings, and
strictly targeted imports.

## Pillar 1 — 15-Way No-Divergence Rosetta Stone & Audited Wave 40A–41B Global Summary
- **`collatz_no_divergence_fifteen_way_rosetta_stone`**: Upgrades Wave 40B's 10-way No-Divergence
  `List.TFAE` directly on frozen `Collatz.iter` to a **15-way `List.TFAE`** incorporating Wave 40A's
  3 Mellin-spectrum characterizations (`∀ ℓ, atomicFourierCoeff ℓ = 0`, `atomicFourierCoeff 0 = 0`,
  `‖atomicFourierCoeff ℓ‖ → 0`) and Wave 41A's 2 resonant/Fejér criteria
  (`0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ)`, `fejerEnergy → 0`).
- **`wave40_41_audited_global_summary`**: Master audited capstone uniting the 15-way No-Divergence
  Rosetta Stone, Wave 40A's complex-frequency conservation law, Wave 41A's cutoff/defect
  unboundedness and uniform divergent-ray resonance, Wave 40B's multi-map (`3x+1`, `5x+1`, `3x-1`)
  cancellation + unbounded denominator growth, Wave 41B's global cyclotomic resultant classification,
  and Elimination Filter Tests 26–27.

## Pillar 2 — Complete Multi-Rotation Projection Theory & Step-by-Step Word Recovery
For any positive odd multiplier `q`, nonempty positive word `a`, and divisor `m ∣ (cycD q a).natAbs`,
define `rotProj q m a (j : Fin a.length) : ZMod m := (cycQ q (a.rotate j.1) : ZMod m)`:
- **`rotProj_zero_iff`**: Exact zero-detection invariance across rotations:
  `m ∣ (cycQ q a).natAbs ↔ ∀ j, rotProj q m a j = 0 ↔ ∃ j, rotProj q m a j = 0`.
- **`rotProj_step_law`**: Exact step-by-step multiplicative ratio law with cyclic wraparound:
  `(2 : ZMod m) ^ (a.get j) * rotProj q m a (j + 1) = (q : ZMod m) * rotProj q m a j`.
- **`rotProj_prime_ratio_formula`** & **`rotProj_prime_word_recovery`**: For prime `p ∣ |cycD q a|`
  with `p ∤ |cycQ q a|`, `rotProj q p a j ≠ 0` and
  `(2 : ZMod p) ^ (a.get j) = (q : ZMod p) * rotProj q p a j * (rotProj q p a (j + 1))⁻¹`.
  Hence if two equal-length words `a, b` with `p ∣ |cycD q a|, |cycD q b|`, `p ∤ |cycQ q a|`
  satisfy `rotProj q p a = rotProj q p b` and every letter is `< orderOf (2 : ZMod p)`, then
  **`a = b` identically**!
- **`rotProj_reflection_persistence_law`**: Exact rotated-reflection formula
  `Q(rot_j b) ≡ c · q^j · 2^{-S_j(b)} - 2^{S_j(a) - S_j(b)} Q(rot_j a) (mod p)` and exact
  persistence criterion `Q(rot_j b) + Q(rot_j a) ≡ c · q^j · 2^{-S_j(b)} (mod p) ↔ S_j(a) ≡ S_j(b) (mod ord_p(2))`
  (assuming `p ∤ |cycQ q a|`).
- **`test27_order_two_mod_71_and_recovery_mechanism`**: Proves `orderOf (2 : ZMod 71) = 35` (exceeding
  every letter `≤ 5` of all 8 Test 27 words) and explains algebraically why Test 27's reflection
  matched at `j = 1` (`S_1 = 1`) and collapsed at `j = 2` (`S_2 = 3 ≢ 2 mod 35`).

## Pillar 3 — Exponential-Height (`M · r ≤ V^{1 - δ}`) Cyclotomic Resultants & General Odd-Multiplier (`q x + 1`) Obstructions
- **`global_odd_multiplier_denom_sandwich`**: Generalizes Wave 41B's two-sided cyclotomic resultant
  sandwich `(V_q √e / (M r))^e ≤ redDenom q a ≤ Δ_q R_h ≤ Δ_q (U + V_q)^e` (`V_q = q^ℓ < U = 2^s`,
  `Δ_q = U - V_q`) to EVERY odd multiplier `q ≥ 3` (e.g. `5x + 1`).
- **`exponential_height_denom_lower_bound_odd_q`**, **`exponential_height_unconditional_divergence_r`**,
  **`exponential_height_unconditional_divergence_ell`**, & **`exponential_height_collatz_corridor_divergence`**:
  Shatters Wave 41B's constant-`M` hypothesis! For ANY odd `q ≥ 3`, ANY `δ ∈ (0, 1)`, and ANY
  exponentially growing height `M` obeying `M · r ≤ V_q^{1 - δ}`, proves unconditionally
  `((V_q : ℝ) ^ δ * √e) ^ e ≤ redDenom q a` and `redDenom q a → ∞` as `r → ∞` OR as `ℓ → ∞`!
- **`pure_ordered_difference_block_obstruction_odd_q`** & **`pure_ordered_difference_redDenom_odd_q`**:
  Generalizes Wave 41B's pure zero-spectral-estimate ordered-difference obstruction to EVERY odd
  `q ≥ 3`, deducing block-entry nonconstancy automatically from `∃ i j, q_i ≠ q_j` and yielding
  `redDenom q a * (max q_i - min q_i) ≥ (2^s + q^ℓ) * Nat.lcm T 2`.
-/

namespace Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.CycleFinitenessBarriersAndConwayBoundary
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants
open Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
open Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
open Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
open Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection
open Filter Topology Polynomial
open scoped BigOperators

/-! ## Pillar 1 — 15-Way No-Divergence Rosetta Stone & Audited Wave 40A–41B Global Summary -/

section Pillar1AuditedSummary

/-- **Pillar 1.1 — 15-Way No-Divergence Rosetta Stone (Directly on Frozen `Collatz.iter`):**
Upgrades Wave 40B's 10-way No-Divergence `List.TFAE` with Wave 40A's 3 Mellin-spectrum criteria
and Wave 41A's 2 resonant/Fejér criteria. -/
theorem collatz_no_divergence_fifteen_way_rosetta_stone :
    List.TFAE [
      -- (1) Frozen No-Divergence on Collatz.iter
      (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))),
      -- (2) Escape energy vanishes (Wave 34A)
      Tendsto escapeEnergy atTop (nhds 0),
      -- (3) Harmonic defect vanishes (Wave 35A)
      Tendsto gammaDefect atTop (nhds 0),
      -- (4) Moving spike vanishes (Wave 35A)
      Tendsto movingSpike atTop (nhds 0),
      -- (5) ker B_arith = {0} (Wave 35B)
      (∀ f : ℕ → ℝ, Summable (fun n => (f n) ^ 2) →
        (∀ r ≥ 1, 2 * f (2 * r) = f r) →
        (∀ r ≥ 1, 2 * f (2 * r - 1) = 3 * f (3 * r - 1)) → ∀ n ≥ 1, f n = 0),
      -- (6) Aperiodic sublinear stationary trace liminf = 0 (Wave 35A)
      (∀ x : ℕ, x % 2 = 1 → (∀ j k : ℕ, 0 < k → syrOdd x (j + k) ≠ syrOdd x j) →
        liminf (fun t : ℕ => syrLimit (syrOdd x t) / (syrOdd x t : ℝ)) atTop = 0),
      -- (7) Exact escape-defect fraction = 0 (Wave 36A)
      (escapeDefectFrac = 0),
      -- (8) Simultaneous Archimedean + 2-adic escape of negative rational periodic approximants (Wave 38B)
      (∀ x : ℕ, x % 2 = 1 → ∀ B : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : List Bool,
        IsExpandingCycle w → negCycleCong x L w → B < negCycleAbs w),
      -- (9) Finite-depth signed restriction: signedWindowMax → 0 (Wave 39A)
      Tendsto signedWindowMax atTop (nhds 0),
      -- (10) Finite-depth signed restriction: liminf sup window = 0 (Wave 39A)
      (liminf (fun k : ℕ =>
        (Finset.Icc (k - Nat.sqrt k) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k _)) signedWindowMax)
        atTop = 0),
      -- (11) Full Mellin spectrum vanishes: ∀ ℓ, atomicFourierCoeff ℓ = 0 (Wave 40A)
      (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0),
      -- (12) Zero-frequency Mellin coefficient vanishes: atomicFourierCoeff 0 = 0 (Wave 40A)
      (atomicFourierCoeff 0 = 0),
      -- (13) High-frequency Mellin decay: ‖atomicFourierCoeff ℓ‖ → 0 (Wave 40A)
      Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0),
      -- (14) One-sided resonant real-part target: 0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ) (Wave 41A)
      (0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter),
      -- (15) Phase-free Fejér-weighted mean-square energy vanishes: fejerEnergy → 0 (Wave 41A)
      Tendsto fejerEnergy atTop (nhds 0)
    ] := by
  have h10 := collatz_no_divergence_ten_way_rosetta_stone
  have h40 := all_orbits_bounded_iff_mellin_spectrum_vanishes
  tfae_have 1 ↔ 2 := h10.out 1 2
  tfae_have 1 ↔ 3 := h10.out 1 3
  tfae_have 1 ↔ 4 := h10.out 1 4
  tfae_have 1 ↔ 5 := h10.out 1 5
  tfae_have 1 ↔ 6 := h10.out 1 6
  tfae_have 1 ↔ 7 := h10.out 1 7
  tfae_have 1 ↔ 8 := h10.out 1 8
  tfae_have 1 ↔ 9 := h10.out 1 9
  tfae_have 1 ↔ 10 := h10.out 1 10
  tfae_have 1 ↔ 11 := h40.out 1 2
  tfae_have 1 ↔ 12 := h40.out 1 3
  tfae_have 1 ↔ 13 := h40.out 1 4
  tfae_have 1 ↔ 14 := all_orbits_bounded_iff_resonant_liminf_re_nonneg
  tfae_have 1 ↔ 15 := all_orbits_bounded_iff_fejerEnergy_tendsto_zero
  tfae_finish

/-- **Pillar 1.2 — Audited Global Summary Capstone of Waves 40A–41B (4 Modules, 127 Public Theorems/Lemmas):**
Bundles the 15-way No-Divergence Rosetta Stone directly on frozen `Collatz.iter`, Wave 40A's
complex-frequency conservation law, Wave 41A's unconditional cutoff/defect unboundedness and uniform
divergent-ray resonance, Wave 40B's multi-map (`3x+1`, `5x+1`, `3x-1`) cancellation + unbounded
denominator growth, Wave 41B's global cyclotomic resultant divergence theorem, and Elimination
Filter Tests 26–27 into a single audited summary. -/
theorem wave40_41_audited_global_summary :
    -- (A) 15-Way No-Divergence Rosetta Stone directly on frozen Collatz.iter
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
        atTop = 0),
      (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0),
      (atomicFourierCoeff 0 = 0),
      Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0),
      (0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter),
      Tendsto fejerEnergy atTop (nhds 0)
    ] ∧
    -- (B) Wave 40A complex-frequency conservation law & exact ℓ = 0 reduction
    ((∀ ℓ : ℤ, twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ) ∧
     (twistedCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
      twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ) ∧
      atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ))) ∧
    -- (C) Wave 41A unconditional cutoff/defect unboundedness & Fejér energy bounds
    (¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedCutoffConst ℓ‖)) ∧
     ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedHarmonicDefectLim ℓ‖)) ∧
     Tendsto twistedCutoffConst resonantFilter (nhds 0) ∧
     (∑' B : DivComp, (divFlux B) ^ 2) ≤ Filter.liminf fejerEnergy atTop ∧
     Filter.limsup fejerEnergy atTop ≤ (∑' B : DivComp, divFlux B) ^ 2) ∧
    -- (D) Wave 40B multi-map (3x+1, 5x+1, 3x-1) D^{1-o(1)} cancellation + redDenom → ∞
    ((∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧
        0 < cycD 3 a ∧ M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε) ∧
     (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsQuinticCorridorWord K a ∧ IsPrimitiveWord a ∧
        0 < cycD 5 a ∧ M < redDenom 5 a ∧ (redDenom 5 a : ℝ) ≤ (cycD 5 a : ℝ) ^ ε) ∧
     (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : List ℕ,
        IsStrictRaney a ∧ IsLowerCorridorWord K a ∧ IsPrimitiveWord a ∧
        cycD 3 a < 0 ∧ M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε)) ∧
    -- (E) Wave 41B unconditional bounded-dictionary denominator divergence
    (∀ M N : ℕ, 1 ≤ M → ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ ell s : ℕ,
      3 ^ ell < 2 ^ s → 2 ^ (r * s) < 2 * 3 ^ (r * ell) →
      ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
      ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ 3 (B i) = q0 + T * c i) →
      (∀ i < r, |c i| ≤ M) →
      Nat.Coprime T.natAbs (cycD 3 (((List.range r).map B).flatten)).natAbs →
      IsPrimitiveSeq r c →
      N < redDenom 3 (((List.range r).map B).flatten)) ∧
    -- (F) Test 26: Infinite primitive-only primorial D^{1-o(1)} family defeating all proper-period decompositions
    (∀ ε : ℝ, 0 < ε → ∀ K₀ M : ℕ, ∃ K r ell s : ℕ,
      K₀ ≤ K ∧ K = r * ell ∧ IsAdmissiblePrimorial r ∧ Nat.Coprime ell s ∧
      let a := strictRaneyPrimorial ell s r
      IsStrictRaney a ∧ IsCorridorWord K a ∧ IsPrimitiveWord a ∧ 0 < cycD 3 a ∧
      activeDivisors r (primorialCoeff r) = {r} ∧
      M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ (cycD 3 a : ℝ) ^ ε ∧
      (∀ k t ell' s' : ℕ, 1 < t → ∀ B' : ℕ → List ℕ,
        (∀ i, (B' i).length = ell' ∧ (B' i).sum = s') →
        a.rotate k = ((List.range t).map B').flatten →
        t ∣ r ∧ ¬ ∃ f : ℕ → ℕ → ℤ, ∀ i < t, cycQ 3 (B' i) = ∑ d ∈ (Nat.divisors t).erase t, f d (i % d))) ∧
    -- (G) Test 27: Genuine ordered strict Raney 187-cycle reflection + rot j = 2 mod 71 separation
    (RealizesCycle 3 5 (test27Row 0) ∧
     rotModResidues 71 0 test27A = rotModResidues 71 0 test27B ∧
     rotModResidues 14303 0 test27A = rotModResidues 14303 0 test27B ∧
     rotModResidues 71 1 test27A = rotModResidues 71 1 test27B ∧
     rotModResidues 71 2 test27A = ({0, 0, 1, 36} : Multiset (ZMod 71)) ∧
     rotModResidues 71 2 test27B = ({0, 0, 1, 1} : Multiset (ZMod 71)) ∧
     rotModResidues 71 2 test27A ≠ rotModResidues 71 2 test27B) := by
  refine ⟨collatz_no_divergence_fifteen_way_rosetta_stone,
    ⟨wave40a_master_package.2.2.1, wave40a_master_package.2.2.2.1⟩,
    ⟨wave41a_master_package.1.2.2.1, wave41a_master_package.1.2.2.2,
     wave41a_master_package.2.2.1, wave41a_master_package.2.2.2.2.2.2.2.1,
     wave41a_master_package.2.2.2.2.2.2.2.2.1⟩,
    ⟨collatz_master_rosetta_and_25_test_synthesis.2.2.2.2.2.2.2.2.2.2.2.1,
     collatz_master_rosetta_and_25_test_synthesis.2.2.2.2.2.2.2.2.2.2.2.2.1,
     collatz_master_rosetta_and_25_test_synthesis.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun M N hM => unconditional_bounded_dictionary_denom_divergence M N hM,
    ?_,
    ⟨test27_rows_genuine_strict_raney_primitive.2.2.2.2.2.2.2.2.2,
     test27_genuine_ordered_reflection_and_rot2_separation.2.1,
     test27_genuine_ordered_reflection_and_rot2_separation.2.2.1,
     test27_genuine_ordered_reflection_and_rot2_separation.2.2.2.2.2.1,
     test27_genuine_ordered_reflection_and_rot2_separation.2.2.2.2.2.2.2.1,
     test27_genuine_ordered_reflection_and_rot2_separation.2.2.2.2.2.2.2.2.1,
     test27_genuine_ordered_reflection_and_rot2_separation.2.2.2.2.2.2.2.2.2⟩⟩
  intro ε hε K₀ M
  obtain ⟨K, r, ell, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, h12, h13, -, h15⟩ :=
    test26_infinite_primorial_strict_raney_family ε hε K₀ M
  exact ⟨K, r, ell, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, h15⟩

end Pillar1AuditedSummary

/-! ## Pillar 2 — Complete Multi-Rotation Projection Theory & Step-by-Step Word Recovery -/

section Pillar2MultiRotationRecovery

/-- Rotation projection vector `j ↦ Q_q(a.rotate j) mod m` on `Fin a.length`. -/
def rotProj (q : ℤ) (m : ℕ) (a : List ℕ) (j : Fin a.length) : ZMod m :=
  (cycQ q (a.rotate j.1) : ZMod m)

/-- **Pillar 2.1 — Exact Coprimality of Every Divisor of `|cycD q a|` with `2` and `q`:**
For any positive odd multiplier `q`, nonempty positive valuation word `a`, and `m ∣ (cycD q a).natAbs`,
`m` is positive and coprime to both `2` and `q.natAbs`. -/
theorem coprime_two_and_q_of_dvd_cycD {q : ℤ} (hq_odd : Odd q) (_hq_pos : 0 < q)
    {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v)
    {m : ℕ} (hm : m ∣ (cycD q a).natAbs) :
    Nat.Coprime 2 m ∧ Nat.Coprime q.natAbs m ∧ 0 < m := by
  have hD_odd : Odd (cycD q a) := cycD_odd hq_odd ha hpos
  have hD_odd_nat : Odd (cycD q a).natAbs := Int.natAbs_odd.mpr hD_odd
  have hD_ne : (cycD q a).natAbs ≠ 0 := by
    intro h0; rw [h0] at hD_odd_nat; exact (by decide : ¬ Odd 0) hD_odd_nat
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero hD_ne)
  have hD_cop2 : Nat.Coprime 2 (cycD q a).natAbs := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun hd => (Nat.not_even_iff_odd.mpr hD_odd_nat) (even_iff_two_dvd.mpr hd)
  have hD_copq : Nat.Coprime q.natAbs (cycD q a).natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpq hpD => ?_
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
    exact (Nat.not_even_iff_odd.mpr (Int.natAbs_odd.mpr hq_odd)) (even_iff_two_dvd.mpr hpq)
  exact ⟨hD_cop2.coprime_dvd_right hm, hD_copq.coprime_dvd_right hm, hm_pos⟩

/-- **Pillar 2.2 — General-`q` Exact Rotation-Conditioned Congruence:**
For ANY integer `q`, nonempty `a`, `m ∣ (cycD q a).natAbs`, and `j ≤ a.length`:
`(2 : ZMod m) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod m) = (q : ZMod m) ^ j * (cycQ q a : ZMod m)`. -/
theorem cycQ_rotate_congruence_gen (q : ℤ) (a : List ℕ) (ha : a ≠ [])
    (m : ℕ) (hm : m ∣ (cycD q a).natAbs) :
    ∀ j ≤ a.length,
      (2 : ZMod m) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod m) =
        (q : ZMod m) ^ j * (cycQ q a : ZMod m) := by
  have hmZ : (m : ℤ) ∣ cycD q a := Int.natCast_dvd.mpr hm
  have hD0 : (cycD q a : ZMod m) = 0 := by
    obtain ⟨k, hk⟩ := hmZ
    rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < a.length := by omega
    have htake : (a.take (j + 1)).sum = (a.take j).sum + a[j] := by
      rw [List.take_succ_eq_append_getElem hj_lt, List.sum_append, List.sum_singleton]
    obtain ⟨h, -, hh_get, hstep⟩ := cycQ_rotation_step q a ha j
    have hh_eq : h = a[j] := hh_get hj_lt
    have hstep_mod : (2 : ZMod m) ^ a[j] * (cycQ q (a.rotate (j + 1)) : ZMod m) =
        (q : ZMod m) * (cycQ q (a.rotate j) : ZMod m) := by
      have h1 := congrArg (Int.cast (R := ZMod m)) hstep
      push_cast at h1
      rw [hh_eq, hD0, add_zero] at h1
      exact h1
    rw [htake, pow_add, mul_assoc, hstep_mod]
    calc (2 : ZMod m) ^ (a.take j).sum * ((q : ZMod m) * (cycQ q (a.rotate j) : ZMod m))
        = (q : ZMod m) * ((2 : ZMod m) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod m)) := by ring
      _ = (q : ZMod m) * ((q : ZMod m) ^ j * (cycQ q a : ZMod m)) := by rw [ih (by omega)]
      _ = (q : ZMod m) ^ (j + 1) * (cycQ q a : ZMod m) := by rw [pow_succ']; ring

/-- **Pillar 2.3 — Exact Step-by-Step Multiplicative Ratio Law (With Cyclic Wraparound):**
For ANY `q : ℤ`, nonempty `a : List ℕ`, `m ∣ (cycD q a).natAbs`, and every `j : Fin a.length`:
`(2 : ZMod m) ^ (a.get j) * rotProj q m a (j + 1) = (q : ZMod m) * rotProj q m a j`. -/
theorem rotProj_step_law (q : ℤ) (a : List ℕ) (ha : a ≠ [])
    (m : ℕ) (hm : m ∣ (cycD q a).natAbs) :
    haveI : NeZero a.length := ⟨(List.length_pos_iff.mpr ha).ne'⟩
    ∀ j : Fin a.length,
      (2 : ZMod m) ^ (a.get j) * rotProj q m a (j + 1) = (q : ZMod m) * rotProj q m a j := by
  have : NeZero a.length := ⟨(List.length_pos_iff.mpr ha).ne'⟩
  intro j
  have hmZ : (m : ℤ) ∣ cycD q a := Int.natCast_dvd.mpr hm
  have hD0 : (cycD q a : ZMod m) = 0 := by
    obtain ⟨k, hk⟩ := hmZ
    rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  obtain ⟨h, -, hh_get, hstep⟩ := cycQ_rotation_step q a ha j.1
  have hh_eq : h = a.get j := by
    simpa [List.get_eq_getElem] using hh_get j.2
  have hrot_next : a.rotate (j + 1).1 = a.rotate (j.1 + 1) := by
    have hval : (j + 1).1 = (j.1 + 1) % a.length := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [hval, List.rotate_mod]
  unfold rotProj
  rw [hrot_next]
  have h1 := congrArg (Int.cast (R := ZMod m)) hstep
  push_cast at h1
  rw [hh_eq, hD0, add_zero] at h1
  exact h1

/-- **Pillar 2.4 — Exact Zero-Detection Invariance Across Rotations:**
For any positive odd `q`, nonempty positive `a`, and `m ∣ (cycD q a).natAbs`, the following three
statements are pairwise equivalent:
1. `m ∣ (cycQ q a).natAbs`,
2. `∀ j : Fin a.length, rotProj q m a j = 0`,
3. `∃ j : Fin a.length, rotProj q m a j = 0`. -/
theorem rotProj_zero_iff {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v)
    {m : ℕ} (hm : m ∣ (cycD q a).natAbs) :
    List.TFAE [
      m ∣ (cycQ q a).natAbs,
      ∀ j : Fin a.length, rotProj q m a j = 0,
      ∃ j : Fin a.length, rotProj q m a j = 0
    ] := by
  obtain ⟨hcop2, hcopq, hm_pos⟩ := coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos hm
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hu2 : IsUnit (2 : ZMod m) := by
    rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num]
    exact (ZMod.isUnit_iff_coprime 2 m).mpr hcop2
  have huq : IsUnit (q : ZMod m) := by
    have hq_eq : (q : ZMod m) = ((q.natAbs : ℕ) : ZMod m) := by
      have h1 : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq_pos.le
      rw [← Int.cast_natCast, h1]
    rw [hq_eq]
    exact (ZMod.isUnit_iff_coprime q.natAbs m).mpr hcopq
  have hiff_j : ∀ j : Fin a.length, rotProj q m a j = 0 ↔ (cycQ q a : ZMod m) = 0 := by
    intro j
    have hcong := cycQ_rotate_congruence_gen q a ha m hm j.1 j.2.le
    change (2 : ZMod m) ^ (a.take j.1).sum * rotProj q m a j =
      (q : ZMod m) ^ j.1 * (cycQ q a : ZMod m) at hcong
    have hu2p : IsUnit ((2 : ZMod m) ^ (a.take j.1).sum) := hu2.pow _
    have huqp : IsUnit ((q : ZMod m) ^ j.1) := huq.pow _
    constructor
    · intro h0
      rw [h0, mul_zero] at hcong
      exact (huqp.mul_right_eq_zero).mp hcong.symm
    · intro h0
      rw [h0, mul_zero] at hcong
      exact (hu2p.mul_right_eq_zero).mp hcong
  have hdvd_iff : m ∣ (cycQ q a).natAbs ↔ (cycQ q a : ZMod m) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  tfae_have 1 ↔ 2 := by
    rw [hdvd_iff]
    constructor
    · intro h0 j; exact (hiff_j j).mpr h0
    · intro hall; exact (hiff_j ⟨0, List.length_pos_iff.mpr ha⟩).mp (hall ⟨0, List.length_pos_iff.mpr ha⟩)
  tfae_have 2 → 3 := fun hall => ⟨⟨0, List.length_pos_iff.mpr ha⟩, hall _⟩
  tfae_have 3 → 1 := by
    rintro ⟨j, hj⟩
    exact hdvd_iff.mpr ((hiff_j j).mp hj)
  tfae_finish

/-- **Pillar 2.5 — Prime-Conductor Ratio Formula:**
If `p` is prime with `p ∣ (cycD q a).natAbs` and `¬ p ∣ (cycQ q a).natAbs`, then for every
`j : Fin a.length`, `rotProj q p a j ≠ 0` AND
`(2 : ZMod p) ^ (a.get j) = (q : ZMod p) * rotProj q p a j * (rotProj q p a (j + 1))⁻¹`. -/
theorem rotProj_prime_ratio_formula {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {a : List ℕ} (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v)
    {p : ℕ} (hp : Nat.Prime p) (hpD : p ∣ (cycD q a).natAbs) (hndvd : ¬ p ∣ (cycQ q a).natAbs) :
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero a.length := ⟨(List.length_pos_iff.mpr ha).ne'⟩
    ∀ j : Fin a.length,
      rotProj q p a j ≠ 0 ∧
      (2 : ZMod p) ^ (a.get j) =
        (q : ZMod p) * rotProj q p a j * (rotProj q p a (j + 1))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero a.length := ⟨(List.length_pos_iff.mpr ha).ne'⟩
  have hnz : ∀ j : Fin a.length, rotProj q p a j ≠ 0 := by
    intro j h0
    have hiff : (∃ j : Fin a.length, rotProj q p a j = 0) ↔ p ∣ (cycQ q a).natAbs :=
      (rotProj_zero_iff hq_odd hq_pos ha hpos hpD).out 3 1
    exact hndvd (hiff.mp ⟨j, h0⟩)
  intro j
  refine ⟨hnz j, ?_⟩
  have hstep := rotProj_step_law q a ha p hpD j
  have hnext_ne : rotProj q p a (j + 1) ≠ 0 := hnz (j + 1)
  calc (2 : ZMod p) ^ (a.get j)
      = ((2 : ZMod p) ^ (a.get j) * rotProj q p a (j + 1)) * (rotProj q p a (j + 1))⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hnext_ne, mul_one]
    _ = (q : ZMod p) * rotProj q p a j * (rotProj q p a (j + 1))⁻¹ := by rw [hstep]

private lemma zmod_prime_two_pow_eq_iff {p : ℕ} (hp : Nat.Prime p) (hp_ne2 : p ≠ 2)
    (m n : ℕ) :
    (2 : ZMod p) ^ m = (2 : ZMod p) ^ n ↔ m ≡ n [MOD orderOf (2 : ZMod p)] := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp_ne2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  have hord_eq : orderOf u = orderOf (2 : ZMod p) := by
    have h := orderOf_injective (Units.coeHom (ZMod p)) (fun _ _ heq => Units.ext heq) u
    simpa [u] using h.symm
  have hpow_iff : (2 : ZMod p) ^ m = (2 : ZMod p) ^ n ↔ u ^ m = u ^ n := by
    constructor
    · intro h
      apply Units.ext
      simpa [u] using h
    · intro h
      have h1 := congrArg Units.val h
      simpa [u] using h1
  rw [hpow_iff, ← hord_eq, pow_eq_pow_iff_modEq]

/-- **Pillar 2.6 — Prime-Conductor Word-Recovery Theorem:**
If `p` is prime with `p ∣ (cycD q a).natAbs`, `p ∣ (cycD q b).natAbs`, `¬ p ∣ (cycQ q a).natAbs`,
two equal-length nonempty positive words `a, b` have identical rotation projection vectors
`rotProj q p a = rotProj q p b` (up to `Fin.cast hlen`), AND every letter of `a` and `b` is
strictly smaller than `orderOf (2 : ZMod p)`, then **`a = b` IDENTICALLY**! -/
theorem rotProj_prime_word_recovery {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {a b : List ℕ} (ha : a ≠ []) (hlen : a.length = b.length)
    (hpos_a : ∀ v ∈ a, 1 ≤ v) (hpos_b : ∀ v ∈ b, 1 ≤ v)
    {p : ℕ} (hp : Nat.Prime p)
    (hpDa : p ∣ (cycD q a).natAbs) (hpDb : p ∣ (cycD q b).natAbs)
    (hndvd_a : ¬ p ∣ (cycQ q a).natAbs)
    (hproj : ∀ j : Fin a.length, rotProj q p a j = rotProj q p b (j.cast hlen))
    (ha_lt : ∀ v ∈ a, v < orderOf (2 : ZMod p))
    (hb_lt : ∀ v ∈ b, v < orderOf (2 : ZMod p)) :
    a = b := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : b ≠ [] := List.ne_nil_of_length_pos (by rw [← hlen]; exact List.length_pos_iff.mpr ha)
  have : NeZero a.length := ⟨(List.length_pos_iff.mpr ha).ne'⟩
  have : NeZero b.length := ⟨(List.length_pos_iff.mpr hb).ne'⟩
  have hp_ne2 : p ≠ 2 := by
    have hcop2 := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos_a hpDa).1
    intro h2; subst h2; exact absurd hcop2 (by decide)
  have hndvd_b : ¬ p ∣ (cycQ q b).natAbs := by
    intro hd
    have hiff_b : p ∣ (cycQ q b).natAbs ↔ ∀ j : Fin b.length, rotProj q p b j = 0 :=
      (rotProj_zero_iff hq_odd hq_pos hb hpos_b hpDb).out 1 2
    have h0b : rotProj q p b ((⟨0, List.length_pos_iff.mpr ha⟩ : Fin a.length).cast hlen) = 0 :=
      hiff_b.mp hd _
    have h0a : rotProj q p a ⟨0, List.length_pos_iff.mpr ha⟩ = 0 := by
      rw [hproj]; exact h0b
    have hiff_a : (∃ j : Fin a.length, rotProj q p a j = 0) ↔ p ∣ (cycQ q a).natAbs :=
      (rotProj_zero_iff hq_odd hq_pos ha hpos_a hpDa).out 3 1
    exact hndvd_a (hiff_a.mp ⟨⟨0, List.length_pos_iff.mpr ha⟩, h0a⟩)
  refine List.ext_getElem hlen fun i hi_a hi_b => ?_
  let j : Fin a.length := ⟨i, hi_a⟩
  have hra := (rotProj_prime_ratio_formula hq_odd hq_pos ha hpos_a hp hpDa hndvd_a j).2
  have hrb := (rotProj_prime_ratio_formula hq_odd hq_pos hb hpos_b hp hpDb hndvd_b (j.cast hlen)).2
  have hcast_succ : (j + 1).cast hlen = j.cast hlen + 1 := by
    ext
    simp only [Fin.val_cast, Fin.val_add, Fin.val_one', hlen]
  have hpow_eq : (2 : ZMod p) ^ (a.get j) = (2 : ZMod p) ^ (b.get (j.cast hlen)) := by
    rw [hra, hrb, hproj j, hproj (j + 1), hcast_succ]
  have hmod : a.get j ≡ b.get (j.cast hlen) [MOD orderOf (2 : ZMod p)] :=
    (zmod_prime_two_pow_eq_iff hp hp_ne2 _ _).mp hpow_eq
  have ha_j : a.get j < orderOf (2 : ZMod p) := ha_lt _ (List.get_mem a j)
  have hb_j : b.get (j.cast hlen) < orderOf (2 : ZMod p) := hb_lt _ (List.get_mem b (j.cast hlen))
  have heq_get : a.get j = b.get (j.cast hlen) := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_j, Nat.mod_eq_of_lt hb_j] at hmod
    exact hmod
  simpa [j, List.get_eq_getElem] using heq_get

/-- **Pillar 2.7 — Exact Equal-Residue Rotation Persistence Criterion:**
For prime `p` dividing `|cycD q a|` and `|cycD q b|`, if `(cycQ q a : ZMod p) = (cycQ q b : ZMod p)`
and `¬ p ∣ (cycQ q a).natAbs`, then at any rotation `j ≤ a.length`, `j ≤ b.length`:
`(cycQ q (a.rotate j) : ZMod p) = (cycQ q (b.rotate j) : ZMod p) ↔ (a.take j).sum ≡ (b.take j).sum [MOD orderOf (2 : ZMod p)]`. -/
theorem rotProj_equality_iff_prefix_sum_mod_order {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ [])
    (hpos_a : ∀ v ∈ a, 1 ≤ v) (_hpos_b : ∀ v ∈ b, 1 ≤ v)
    {p : ℕ} (hp : Nat.Prime p)
    (hpDa : p ∣ (cycD q a).natAbs) (hpDb : p ∣ (cycD q b).natAbs)
    (heq0 : (cycQ q a : ZMod p) = (cycQ q b : ZMod p))
    (hndvd_a : ¬ p ∣ (cycQ q a).natAbs)
    {j : ℕ} (hj_a : j ≤ a.length) (hj_b : j ≤ b.length) :
    (cycQ q (a.rotate j) : ZMod p) = (cycQ q (b.rotate j) : ZMod p) ↔
      (a.take j).sum ≡ (b.take j).sum [MOD orderOf (2 : ZMod p)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    have hcop2 := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos_a hpDa).1
    intro h2; subst h2; exact absurd hcop2 (by decide)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact hp_ne2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  have hqa_ne : (cycQ q a : ZMod p) ≠ 0 := by
    intro h0; exact hndvd_a (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
  have hq_ne : (q : ZMod p) ≠ 0 := by
    have hcopq := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos_a hpDa).2.1
    intro h0
    have hd : p ∣ q.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hcopq.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hca := cycQ_rotate_congruence_gen q a ha p hpDa j hj_a
  have hcb := cycQ_rotate_congruence_gen q b hb p hpDb j hj_b
  have hqrot_a_ne : (cycQ q (a.rotate j) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hca
    exact mul_ne_zero (pow_ne_zero j hq_ne) hqa_ne hca.symm
  rw [← zmod_prime_two_pow_eq_iff hp hp_ne2]
  constructor
  · intro hrot
    have hmul : (2 : ZMod p) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod p) =
        (2 : ZMod p) ^ (b.take j).sum * (cycQ q (a.rotate j) : ZMod p) := by
      rw [hca, heq0, ← hcb, hrot]
    exact mul_right_cancel₀ hqrot_a_ne hmul
  · intro hpow
    have hmul : (2 : ZMod p) ^ (b.take j).sum * (cycQ q (a.rotate j) : ZMod p) =
        (2 : ZMod p) ^ (b.take j).sum * (cycQ q (b.rotate j) : ZMod p) := by
      calc (2 : ZMod p) ^ (b.take j).sum * (cycQ q (a.rotate j) : ZMod p)
          = (2 : ZMod p) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod p) := by rw [hpow]
        _ = (q : ZMod p) ^ j * (cycQ q a : ZMod p) := hca
        _ = (q : ZMod p) ^ j * (cycQ q b : ZMod p) := by rw [heq0]
        _ = (2 : ZMod p) ^ (b.take j).sum * (cycQ q (b.rotate j) : ZMod p) := hcb.symm
    exact mul_left_cancel₀ (pow_ne_zero _ h2ne) hmul

/-- **Pillar 2.8 — Exact Reflection-Persistence Law:**
Suppose `p` is prime, `p ∣ (cycD q a).natAbs`, `p ∣ (cycD q b).natAbs`, and
`(cycQ q b : ZMod p) = c - (cycQ q a : ZMod p)`. Then for every `j ≤ a.length`, `j ≤ b.length`:
1. Exact rotated-reflection formula:
   `Q(rot_j b) = c · q^j · (2^{S_j(b)})⁻¹ - 2^{(S_j(a) : ℤ) - (S_j(b) : ℤ)} · Q(rot_j a)` in `ZMod p`.
2. Assuming `¬ p ∣ (cycQ q a).natAbs`, reflection persists at rotation `j` iff
   `S_j(a) ≡ S_j(b) [MOD orderOf (2 : ZMod p)]`:
   `Q(rot_j b) + Q(rot_j a) = c · q^j · (2^{S_j(b)})⁻¹ ↔ (a.take j).sum ≡ (b.take j).sum [MOD orderOf (2 : ZMod p)]`. -/
theorem rotProj_reflection_persistence_law {q : ℤ} (hq_odd : Odd q) (hq_pos : 0 < q)
    {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ [])
    (hpos_a : ∀ v ∈ a, 1 ≤ v) (_hpos_b : ∀ v ∈ b, 1 ≤ v)
    {p : ℕ} (hp : Nat.Prime p)
    (hpDa : p ∣ (cycD q a).natAbs) (hpDb : p ∣ (cycD q b).natAbs)
    (c : ZMod p) (hrefl : (cycQ q b : ZMod p) = c - (cycQ q a : ZMod p))
    {j : ℕ} (hj_a : j ≤ a.length) (hj_b : j ≤ b.length) :
    haveI : Fact p.Prime := ⟨hp⟩
    ((cycQ q (b.rotate j) : ZMod p) =
      c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ -
        (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ)) *
          (cycQ q (a.rotate j) : ZMod p)) ∧
    (¬ p ∣ (cycQ q a).natAbs →
      ((cycQ q (b.rotate j) : ZMod p) + (cycQ q (a.rotate j) : ZMod p) =
          c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ ↔
        (a.take j).sum ≡ (b.take j).sum [MOD orderOf (2 : ZMod p)])) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by
    have hcop2 := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos_a hpDa).1
    intro h2; subst h2; exact absurd hcop2 (by decide)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact hp_ne2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm
  have h2b_ne : (2 : ZMod p) ^ (b.take j).sum ≠ 0 := pow_ne_zero _ h2ne
  have hca := cycQ_rotate_congruence_gen q a ha p hpDa j hj_a
  have hcb := cycQ_rotate_congruence_gen q b hb p hpDb j hj_b
  have hzpow : (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ)) =
      (2 : ZMod p) ^ (a.take j).sum * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ := by
    rw [zpow_sub₀ h2ne, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hform : (cycQ q (b.rotate j) : ZMod p) =
      c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ -
        (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ)) *
          (cycQ q (a.rotate j) : ZMod p) := by
    rw [hzpow]
    calc (cycQ q (b.rotate j) : ZMod p)
        = ((2 : ZMod p) ^ (b.take j).sum * (cycQ q (b.rotate j) : ZMod p)) *
            ((2 : ZMod p) ^ (b.take j).sum)⁻¹ := by
          rw [mul_comm ((2 : ZMod p) ^ _), mul_assoc, mul_inv_cancel₀ h2b_ne, mul_one]
      _ = ((q : ZMod p) ^ j * (c - (cycQ q a : ZMod p))) *
            ((2 : ZMod p) ^ (b.take j).sum)⁻¹ := by rw [hcb, hrefl]
      _ = c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ -
            ((q : ZMod p) ^ j * (cycQ q a : ZMod p)) * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ := by ring
      _ = c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ -
            ((2 : ZMod p) ^ (a.take j).sum * (cycQ q (a.rotate j) : ZMod p)) *
              ((2 : ZMod p) ^ (b.take j).sum)⁻¹ := by rw [← hca]
      _ = c * (q : ZMod p) ^ j * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ -
            (2 : ZMod p) ^ (a.take j).sum * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ *
              (cycQ q (a.rotate j) : ZMod p) := by ring
  refine ⟨hform, fun hndvd_a => ?_⟩
  have hqa_ne : (cycQ q a : ZMod p) ≠ 0 := by
    intro h0; exact hndvd_a (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
  have hq_ne : (q : ZMod p) ≠ 0 := by
    have hcopq := (coprime_two_and_q_of_dvd_cycD hq_odd hq_pos ha hpos_a hpDa).2.1
    intro h0
    have hd : p ∣ q.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have h1 := Nat.dvd_gcd hd dvd_rfl
    rw [hcopq.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hqrot_a_ne : (cycQ q (a.rotate j) : ZMod p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hca
    exact mul_ne_zero (pow_ne_zero j hq_ne) hqa_ne hca.symm
  rw [hform, ← zmod_prime_two_pow_eq_iff hp hp_ne2]
  constructor
  · intro heq
    have hzero : (1 - (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ))) *
        (cycQ q (a.rotate j) : ZMod p) = 0 := by
      linear_combination heq
    have h1eq : (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ)) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hqrot_a_ne) |>.symm
    rw [hzpow] at h1eq
    calc (2 : ZMod p) ^ (a.take j).sum
        = (2 : ZMod p) ^ (a.take j).sum * ((2 : ZMod p) ^ (b.take j).sum)⁻¹ *
            (2 : ZMod p) ^ (b.take j).sum := by
          rw [mul_assoc, inv_mul_cancel₀ h2b_ne, mul_one]
      _ = 1 * (2 : ZMod p) ^ (b.take j).sum := by rw [h1eq]
      _ = (2 : ZMod p) ^ (b.take j).sum := one_mul _
  · intro hpow
    have h1eq : (2 : ZMod p) ^ (((a.take j).sum : ℤ) - ((b.take j).sum : ℤ)) = 1 := by
      rw [hzpow, hpow, mul_inv_cancel₀ h2b_ne]
    rw [h1eq, one_mul]
    ring

/-- **Pillar 2.9 — Conceptual Explanation of Test 27's `rot j = 2` Mod `71` Collapse:**
Certifies `orderOf (2 : ZMod 71) = 35`, every letter of all 8 Test 27 words is `≤ 5 < 35`,
concluding that `rotProj 3 71` uniquely recovers every nonzero-mod-71 Test 27 word (and any
equal-length word with letters `< 35`), while `S_1(Row 3) = S_1(Row 5) = 1` vs
`S_2(Row 3) = 3 ≢ 2 = S_2(Row 5) [MOD 35]` explains the exact `j = 1` persistence and `j = 2`
separation of Test 27. -/
theorem test27_order_two_mod_71_and_recovery_mechanism :
    orderOf (2 : ZMod 71) = 35 ∧
    (∀ i : Fin 8, ∀ v ∈ test27Row i, v ≤ 5 ∧ v < orderOf (2 : ZMod 71)) ∧
    ((test27Row 3).take 1).sum ≡ ((test27Row 5).take 1).sum [MOD orderOf (2 : ZMod 71)] ∧
    ¬ (((test27Row 3).take 2).sum ≡ ((test27Row 5).take 2).sum [MOD orderOf (2 : ZMod 71)]) ∧
    (∀ b : List ℕ, ∀ (hlen : (test27Row 3).length = b.length), (∀ v ∈ b, 1 ≤ v) →
      71 ∣ (cycD 3 b).natAbs →
      (∀ j : Fin (test27Row 3).length, rotProj 3 71 (test27Row 3) j = rotProj 3 71 b (j.cast hlen)) →
      (∀ v ∈ b, v < 35) → test27Row 3 = b) := by
  have hord : orderOf (2 : ZMod 71) = 35 := by
    have h35 : (2 : ZMod 71) ^ 35 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 71) ∣ 35 := orderOf_dvd_of_pow_eq_one h35
    have hne1 : (2 : ZMod 71) ^ 1 ≠ 1 := by decide
    have hne5 : (2 : ZMod 71) ^ 5 ≠ 1 := by decide
    have hne7 : (2 : ZMod 71) ^ 7 ≠ 1 := by decide
    have hcases : orderOf (2 : ZMod 71) ∈ ({1, 5, 7, 35} : Finset ℕ) := by
      have hmem : orderOf (2 : ZMod 71) ∈ Nat.divisors 35 :=
        Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
      have hdiv35 : Nat.divisors 35 = {1, 5, 7, 35} := by decide
      rwa [hdiv35] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with h1 | h5 | h7 | h35'
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 71); rwa [h1] at h) hne1
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 71); rwa [h5] at h) hne5
    · exact absurd (by have h := pow_orderOf_eq_one (2 : ZMod 71); rwa [h7] at h) hne7
    · exact h35'
  have hletters : ∀ i : Fin 8, ∀ v ∈ test27Row i, v ≤ 5 ∧ v < orderOf (2 : ZMod 71) := by
    intro i v hv
    rw [hord]
    have h5 : v ≤ 5 := by
      fin_cases i <;> revert v hv <;> decide
    exact ⟨h5, by omega⟩
  refine ⟨hord, hletters, ?_, ?_, ?_⟩
  · rw [hord]; decide
  · rw [hord]; decide
  · intro b hlen hpos_b hpDb hproj hb_lt
    have h3_spec := test27_rows_genuine_strict_raney_primitive.1 3
    have ha_ne : test27Row 3 ≠ [] := List.ne_nil_of_length_pos (by rw [h3_spec.1]; decide)
    have hpDa : 71 ∣ (cycD 3 (test27Row 3)).natAbs := by decide
    have hndvd_3 : ¬ 71 ∣ (cycQ 3 (test27Row 3)).natAbs := by decide
    exact rotProj_prime_word_recovery (by decide) (by decide) ha_ne hlen h3_spec.2.2.1 hpos_b
      (by norm_num : Nat.Prime 71) hpDa hpDb hndvd_3 hproj
      (fun v hv => (hletters 3 v hv).2) (fun v hv => by rw [hord]; exact hb_lt v hv)

end Pillar2MultiRotationRecovery

/-! ## Pillar 3 — General Odd-Multiplier (`q x + 1`) Cyclotomic Resultants, Exponential-Height (`M · r ≤ V^{1 - δ}`) Divergence, & Pure Ordered-Difference Obstructions -/

section Pillar3GrowingHeightAndGeneralOddQ

private lemma cycQ_append_42b (q : ℤ) (u v : List ℕ) :
    cycQ q (u ++ v) = q ^ v.length * cycQ q u + 2 ^ u.sum * cycQ q v := by
  induction u with
  | nil => simp [cycQ]
  | cons x t ih =>
    simp only [List.cons_append, cycQ, ih, List.length_append, List.sum_cons, pow_add]
    ring

private lemma flatten_range_length_42b (B : ℕ → List ℕ) (ell : ℕ)
    (hB : ∀ i, (B i).length = ell) (n : ℕ) :
    (((List.range n).map B).flatten).length = n * ell := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [hB k]; ring

private lemma flatten_range_sum_42b (B : ℕ → List ℕ) (s : ℕ)
    (hB : ∀ i, (B i).sum = s) (n : ℕ) :
    (((List.range n).map B).flatten).sum = n * s := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append, ih]
    simp [hB k]; ring

private lemma cycQ_flatten_uniform_42b (q : ℤ) (B : ℕ → List ℕ) (ell s : ℕ)
    (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s) (r : ℕ) :
    cycQ q (((List.range r).map B).flatten) =
      ∑ i ∈ Finset.range r, (q ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ q (B i) := by
  induction r with
  | zero => simp [cycQ]
  | succ r ih =>
    have hsum : (((List.range r).map B).flatten).sum = r * s :=
      flatten_range_sum_42b B s (fun i => (hB i).2) r
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, cycQ_append_42b, ih, (hB r).1, hsum, Finset.sum_range_succ,
      Finset.mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [mul_comm r s, pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show r - i = (r - 1 - i) + 1 by omega, pow_succ]
    ring

private lemma lucasQuot_mul_sub_42b {U V : ℕ} (hVU : V ≤ U) (j : ℕ) :
    (U - V) * lucasQuot U V j = U ^ j - V ^ j := by
  have h1 : ((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ) = (U : ℤ) ^ j - (V : ℤ) ^ j := by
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
        rw [show j - t = (j - 1 - t) + 1 by omega, pow_succ]; ring
      rw [hsum]
      calc ((U : ℤ) - (V : ℤ)) * ((V : ℤ) * (lucasQuot U V j : ℤ) + (U : ℤ) ^ j)
          = (V : ℤ) * (((U : ℤ) - (V : ℤ)) * (lucasQuot U V j : ℤ)) +
            ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by ring
        _ = (V : ℤ) * ((U : ℤ) ^ j - (V : ℤ) ^ j) + ((U : ℤ) - (V : ℤ)) * (U : ℤ) ^ j := by rw [ih]
        _ = (U : ℤ) ^ (j + 1) - (V : ℤ) ^ (j + 1) := by rw [pow_succ, pow_succ]; ring
  have hle : V ^ j ≤ U ^ j := Nat.pow_le_pow_left hVU j
  have hcast : (((U - V) * lucasQuot U V j : ℕ) : ℤ) = ((U ^ j - V ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hVU, Nat.cast_sub hle]; push_cast; exact h1
  exact_mod_cast hcast

private lemma r_lt_V_of_ceiling_corridor_42b {r U V : ℕ} (hr : 1 ≤ r) (hVU : V < U)
    (hcorr : U ^ r < 2 * V ^ r) : r < V := by
  have hV_pos : 0 < V := by
    by_contra h0; push Not at h0
    have hV0 : V = 0 := by omega
    rw [hV0, zero_pow (by omega)] at hcorr
    omega
  have hbern : ∀ k : ℕ, V ^ k + k * V ^ (k - 1) ≤ (V + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.add_sub_cancel]
      cases k with
      | zero => simp
      | succ m =>
        have hstep : (V ^ (m + 1) + (m + 1) * V ^ m) * (V + 1) =
            V ^ (m + 1) * V + (m + 1 + 1) * V ^ (m + 1) + (m + 1) * V ^ m := by
          rw [pow_succ V m]; ring
        have h1 : (V ^ (m + 1) + (m + 1) * V ^ m) * (V + 1) ≤ (V + 1) ^ (m + 1) * (V + 1) := by
          have ih' : V ^ (m + 1) + (m + 1) * V ^ m ≤ (V + 1) ^ (m + 1) := by
            simpa only [Nat.add_sub_cancel] using ih
          exact Nat.mul_le_mul_right (V + 1) ih'
        rw [pow_succ (V + 1) (m + 1)]
        omega
  have h1 : V ^ r + r * V ^ (r - 1) ≤ U ^ r :=
    le_trans (hbern r) (Nat.pow_le_pow_left (by omega : V + 1 ≤ U) r)
  have hlt : r * V ^ (r - 1) < V * V ^ (r - 1) := by
    have hpow : V ^ r = V * V ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Pillar 3.1 — General-`q` Exact Ordered Block Recursion:**
For ANY integer `q` (in particular any odd `q ≥ 3`) and `r ≥ 1` equal-signature blocks with
`cycQ q (B i) = q0 + T * c i`:
`cycQ q a = q0 * lucasQuot (2^s) (q^ℓ) r + T * homogEval (coeffPoly r c) (r - 1) (2^s) (q^ℓ)`. -/
theorem ordered_block_recursion_exact_gen (q : ℕ) {r ell s : ℕ} (hr : 1 ≤ r)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) :
    cycQ (q : ℤ) (((List.range r).map B).flatten) =
      q0 * (lucasQuot (2 ^ s) (q ^ ell) r : ℤ) +
        T * homogEval (coeffPoly r c) (r - 1) ((2 : ℤ) ^ s) ((q : ℤ) ^ ell) := by
  rw [cycQ_flatten_uniform_42b (q : ℤ) B ell s hB r]
  have h1 : ∀ i ∈ Finset.range r,
      ((q : ℤ) ^ ell) ^ (r - 1 - i) * ((2 : ℤ) ^ s) ^ i * cycQ (q : ℤ) (B i) =
        q0 * (((2 : ℤ) ^ s) ^ i * ((q : ℤ) ^ ell) ^ (r - 1 - i)) +
        T * ((coeffPoly r c).coeff i * ((2 : ℤ) ^ s) ^ i * ((q : ℤ) ^ ell) ^ (r - 1 - i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hq i hi', coeffPoly_coeff]
    simp only [hi', ↓reduceIte]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · unfold lucasQuot; push_cast; rfl
  · unfold homogEval; rw [Nat.sub_add_cancel hr]

/-- **Pillar 3.2 — General Odd-Multiplier (`q ≥ 3` odd) Exact Cyclotomic Resultant Divisibility:**
Under `Odd q`, `3 ≤ q`, `1 < r`, `q^ℓ < 2^s`, and `Nat.Coprime T.natAbs (cycD q a).natAbs`:
`Nat.gcd (cycQ q a).natAbs (activeHomog r c (2^s) (q^ℓ)).natAbs ∣ |Res(activePoly r c, coeffPoly r c)|`. -/
theorem cyclotomic_resultant_divisibility_odd_q {q r ell s : ℕ}
    (hq_odd : Odd q) (_hq3 : 3 ≤ q) (hr : 1 < r) (hVU : q ^ ell < 2 ^ s)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i)
    (hT : Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs) :
    Nat.gcd (cycQ (q : ℤ) (((List.range r).map B).flatten)).natAbs
        (activeHomog r c ((2 : ℤ) ^ s) ((q : ℤ) ^ ell)).natAbs ∣
      (Polynomial.resultant (activePoly r c) (coeffPoly r c) (activeModeCount r c) (r - 1)).natAbs := by
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := q ^ ell with hV_def
  set e : ℕ := activeModeCount r c with he_def
  set n : ℕ := r - 1 with hn_def
  have hQ_rec := ordered_block_recursion_exact_gen q (by omega : 1 ≤ r) B hB q0 T c hq
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_42b B s (fun i => (hB i).2) r
  have hD_nat : (cycD (q : ℤ) a).natAbs = (U - V) * lucasQuot U V r := by
    have hD_eq : cycD (q : ℤ) a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    rw [hD_eq, Int.natAbs_natCast, lucasQuot_mul_sub_42b hVU.le r]
  have hRh_dvd_Fr : (activeHomog r c (U : ℤ) (V : ℤ)) ∣ (lucasQuot U V r : ℤ) :=
    ⟨inactiveHomog r c (U : ℤ) (V : ℤ), (activeHomog_mul_inactiveHomog (by omega) c U V).symm⟩
  have hRh_dvd_D : (activeHomog r c (U : ℤ) (V : ℤ)).natAbs ∣ (cycD (q : ℤ) a).natAbs := by
    rw [hD_nat]
    exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hRh_dvd_Fr) (U - V)
  set g := Nat.gcd (cycQ (q : ℤ) a).natAbs (activeHomog r c (U : ℤ) (V : ℤ)).natAbs with hg_def
  have hg_dvd_Rh : (g : ℤ) ∣ activeHomog r c (U : ℤ) (V : ℤ) :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_dvd_Q : (g : ℤ) ∣ cycQ (q : ℤ) a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_Fr : (g : ℤ) ∣ (lucasQuot U V r : ℤ) := dvd_trans hg_dvd_Rh hRh_dvd_Fr
  have hg_dvd_TCh : (g : ℤ) ∣ T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
    have heq : T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) =
        cycQ (q : ℤ) a - q0 * (lucasQuot U V r : ℤ) := by
      have hQ' : cycQ (q : ℤ) a = q0 * (lucasQuot U V r : ℤ) +
          T * homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
        simpa [ha_def, hU_def, hV_def, hn_def] using hQ_rec
      linarith
    rw [heq]
    exact dvd_sub hg_dvd_Q (dvd_mul_of_dvd_right hg_dvd_Fr q0)
  have hg_cop_T : Nat.Coprime g T.natAbs :=
    (hT.coprime_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) hRh_dvd_D)).symm
  have hg_dvd_Ch : (g : ℤ) ∣ homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) := by
    have h1 : g ∣ T.natAbs * (homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ)).natAbs := by
      rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hg_dvd_TCh
    exact Int.natCast_dvd.mpr (hg_cop_T.dvd_of_dvd_mul_left h1)
  obtain ⟨P, Qp, hP_deg, hQp_deg, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (activePoly r c) (coeffPoly r c)
      (m := e) (n := n) (activePoly_natDegree r c).le (coeffPoly_natDegree_le (by omega) c)
      (Or.inr (by omega))
  have hP_le : P.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le hP_deg.le
  have hQp_le : Qp.natDegree ≤ e := Polynomial.natDegree_le_of_degree_le hQp_deg.le
  have hhom_bez :
      activeHomog r c (U : ℤ) (V : ℤ) * homogEval P n (U : ℤ) (V : ℤ) +
      homogEval (coeffPoly r c) n (U : ℤ) (V : ℤ) * homogEval Qp e (U : ℤ) (V : ℤ) =
        Polynomial.resultant (activePoly r c) (coeffPoly r c) e n * (V : ℤ) ^ (e + n) := by
    have h1 := congrArg (fun f => homogEval f (e + n) (U : ℤ) (V : ℤ)) hbez
    rw [homogEval_add,
      homogEval_mul (activePoly r c) P e n (activePoly_natDegree r c).le hP_le (U : ℤ) (V : ℤ),
      show e + n = n + e by omega,
      homogEval_mul (coeffPoly r c) Qp n e (coeffPoly_natDegree_le (by omega) c) hQp_le (U : ℤ) (V : ℤ),
      show n + e = e + n by omega,
      homogEval_C] at h1
    exact h1
  have hg_dvd_resV : (g : ℤ) ∣
      Polynomial.resultant (activePoly r c) (coeffPoly r c) e n * (V : ℤ) ^ (e + n) := by
    rw [← hhom_bez]
    exact dvd_add (dvd_mul_of_dvd_left hg_dvd_Rh _) (dvd_mul_of_dvd_left hg_dvd_Ch _)
  have hg_cop_V : Nat.Coprime g (V ^ (e + n)) := by
    have h2q : Nat.Coprime 2 q := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact fun hd => (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr hd)
    have hD_cop_V : Nat.Coprime (cycD (q : ℤ) a).natAbs V := by
      refine Nat.coprime_of_dvd fun p hp hpD hpV => ?_
      have hpU : p ∣ U ^ r := by
        have hDsub : (cycD (q : ℤ) a).natAbs = U ^ r - V ^ r := by
          rw [hD_nat, lucasQuot_mul_sub_42b hVU.le r]
        rw [hDsub] at hpD
        have hpVr : p ∣ V ^ r := dvd_pow hpV (by omega)
        have hle : V ^ r ≤ U ^ r := Nat.pow_le_pow_left hVU.le r
        have := Nat.dvd_add hpD hpVr
        rwa [Nat.sub_add_cancel hle] at this
      have hpU1 : p ∣ U := hp.dvd_of_dvd_pow hpU
      have hUV : Nat.Coprime U V := h2q.pow s ell
      have := Nat.dvd_gcd hpU1 hpV
      rw [hUV.gcd_eq_one] at this
      exact hp.not_dvd_one this
    exact (hD_cop_V.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) hRh_dvd_D)).pow_right (e + n)
  have hnat : g ∣ (Polynomial.resultant (activePoly r c) (coeffPoly r c) e n).natAbs * V ^ (e + n) := by
    have h := Int.natCast_dvd.mp hg_dvd_resV
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    exact h
  exact hg_cop_V.dvd_of_dvd_mul_right hnat

/-- **Pillar 3.3 — General Odd-Multiplier (`q ≥ 3` odd) Global Two-Sided Cyclotomic Resultant Sandwich:**
For EVERY odd `q ≥ 3` (e.g. `q = 3, 5, 7, ...`), EVERY `r > 1`, equal-signature blocks `B_0, ..., B_{r-1}`
with `V_q = q^ℓ < U = 2^s`, `Δ_q = U - V_q`, `q_i = q0 + T c_i`, `|c_i| ≤ M` (`M ≥ 1`),
`Nat.Coprime T D`, and `1 ≤ e = activeModeCount r c`:
1. `V_q ^ e ≤ R_h(U, V_q) ≤ (U + V_q) ^ e`,
2. `redDenom q a ∣ Δ_q * R_h(U, V_q)`,
3. `(V_q * √e / (M * r)) ^ e ≤ redDenom q a ≤ Δ_q * R_h(U, V_q) ≤ Δ_q * (U + V_q) ^ e`. -/
theorem global_odd_multiplier_denom_sandwich {q r ell s M : ℕ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hr : 1 < r)
    (hVU : q ^ ell < 2 ^ s) (hM : 1 ≤ M)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i)
    (hcM : ∀ i < r, |c i| ≤ M)
    (hT : Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs)
    (he : 1 ≤ activeModeCount r c) :
    let a := ((List.range r).map B).flatten
    let U : ℕ := 2 ^ s
    let V : ℕ := q ^ ell
    let Δ : ℕ := U - V
    let e : ℕ := activeModeCount r c
    let Rh : ℤ := activeHomog r c (U : ℤ) (V : ℤ)
    (V : ℤ) ^ e ≤ Rh ∧ Rh ≤ ((U + V : ℕ) : ℤ) ^ e ∧
    redDenom (q : ℤ) a ∣ Δ * Rh.natAbs ∧
    ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e ≤ (redDenom (q : ℤ) a : ℝ) ∧
    (redDenom (q : ℤ) a : ℝ) ≤ (Δ : ℝ) * (Rh : ℝ) ∧
    (Δ : ℝ) * (Rh : ℝ) ≤ (Δ : ℝ) * ((U + V : ℕ) : ℝ) ^ e := by
  dsimp only
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℕ := 2 ^ s with hU_def
  set V : ℕ := q ^ ell with hV_def
  set Δ : ℕ := U - V with hΔ_def
  set e : ℕ := activeModeCount r c with he_def
  set Rh : ℤ := activeHomog r c (U : ℤ) (V : ℤ) with hRh_def
  set Sh : ℤ := inactiveHomog r c (U : ℤ) (V : ℤ) with hSh_def
  have hV_pos : 0 < V := pow_pos (by omega) ell
  have hV_posZ : (0 : ℤ) < (V : ℤ) := by exact_mod_cast hV_pos
  have hVU_Z : (V : ℤ) < (U : ℤ) := by exact_mod_cast hVU
  have hRh_ge : (V : ℤ) ^ e ≤ Rh := activeHomog_ge_pow (by omega) c hV_posZ hVU_Z
  have hRh_le : Rh ≤ ((U + V : ℕ) : ℤ) ^ e := by
    simpa [Nat.cast_add] using activeHomog_le_add_pow (by omega) c hV_posZ hVU_Z
  have hRh_pos : 0 < Rh := activeHomog_pos (by omega) c hV_posZ hVU_Z
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_42b B s (fun i => (hB i).2) r
  have hD_nat : (cycD (q : ℤ) a).natAbs = Δ * lucasQuot U V r := by
    have hD_eq : cycD (q : ℤ) a = ((U ^ r - V ^ r : ℕ) : ℤ) := by
      unfold cycD
      rw [ha_sum, ha_len, Nat.cast_sub (Nat.pow_le_pow_left hVU.le r), hU_def, hV_def]
      push_cast; rw [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
    rw [hD_eq, Int.natAbs_natCast, lucasQuot_mul_sub_42b hVU.le r]
  have hRhSh : Rh * Sh = (lucasQuot U V r : ℤ) := activeHomog_mul_inactiveHomog (by omega) c U V
  have hSh_pos : 0 < Sh := by
    have hFr_pos : (0 : ℤ) < (lucasQuot U V r : ℤ) := by
      have : 0 < U ^ r - V ^ r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hVU (by omega))
      rw [← lucasQuot_mul_sub_42b hVU.le r] at this
      exact_mod_cast Nat.pos_of_mul_pos_left this
    nlinarith
  have hFr_nat : lucasQuot U V r = Rh.natAbs * Sh.natAbs := by
    have h1 := congrArg Int.natAbs hRhSh
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1.symm
  have hD_fact : (cycD (q : ℤ) a).natAbs = Δ * Rh.natAbs * Sh.natAbs := by
    rw [hD_nat, hFr_nat]; ring
  have hSh_dvd_Ch : Sh ∣ homogEval (coeffPoly r c) (r - 1) (U : ℤ) (V : ℤ) := by
    obtain ⟨C1, hC1⟩ := inactivePoly_dvd_coeffPoly (by omega : 1 ≤ r) c
    have hsum_all : ∑ d ∈ (Nat.divisors r).erase 1, Nat.totient d = r - 1 := by
      have htot := Nat.sum_totient r
      have h1mem : 1 ∈ Nat.divisors r := Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩
      have hadd := Finset.add_sum_erase (Nat.divisors r) Nat.totient h1mem
      rw [Nat.totient_one, htot] at hadd; omega
    have hdisj : Disjoint (activeDivisors r c) (inactiveDivisors r c) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      exact (mem_activeDivisors.mp h1).2 (mem_inactiveDivisors.mp h2).2
    have hunion : activeDivisors r c ∪ inactiveDivisors r c = (Nat.divisors r).erase 1 := by
      ext d; simp only [Finset.mem_union, mem_activeDivisors, mem_inactiveDivisors]; tauto
    have hadd_tot : e + ∑ d ∈ inactiveDivisors r c, Nat.totient d = r - 1 := by
      have h := Finset.sum_union hdisj (f := Nat.totient)
      rw [hunion, hsum_all] at h
      exact h.symm
    have hC1_deg : C1.natDegree ≤ e := by
      by_cases hC10 : C1 = 0
      · simp [hC10]
      · have h1 := congrArg Polynomial.natDegree hC1
        rw [(inactivePoly_monic r c).natDegree_mul' hC10, inactivePoly_natDegree] at h1
        have hle := coeffPoly_natDegree_le (by omega : 1 ≤ r) c
        omega
    refine ⟨homogEval C1 e (U : ℤ) (V : ℤ), ?_⟩
    rw [hC1, show r - 1 = (∑ d ∈ inactiveDivisors r c, Nat.totient d) + e by omega,
      homogEval_mul (inactivePoly r c) C1 _ e (inactivePoly_natDegree r c).le hC1_deg (U : ℤ) (V : ℤ)]
    rfl
  have hSh_dvd_Q : Sh.natAbs ∣ (cycQ (q : ℤ) a).natAbs := by
    have hQrec := ordered_block_recursion_exact_gen q (by omega : 1 ≤ r) B hB q0 T c hq
    have hZ : Sh ∣ cycQ (q : ℤ) a := by
      rw [hQrec]
      refine dvd_add ?_ (dvd_mul_of_dvd_right hSh_dvd_Ch T)
      exact dvd_mul_of_dvd_right ⟨Rh, by rw [← hRhSh]; ring⟩ q0
    exact Int.natCast_dvd.mp (by rwa [Int.natAbs_of_nonneg hSh_pos.le])
  have hSh_dvd_g : Sh.natAbs ∣ Nat.gcd (cycD (q : ℤ) a).natAbs (cycQ (q : ℤ) a).natAbs :=
    Nat.dvd_gcd ⟨Δ * Rh.natAbs, by rw [hD_fact]; ring⟩ hSh_dvd_Q
  have hred_dvd : redDenom (q : ℤ) a ∣ Δ * Rh.natAbs := by
    obtain ⟨k, hk⟩ := hSh_dvd_g
    have hSh_nat_pos : 0 < Sh.natAbs := Int.natAbs_pos.mpr hSh_pos.ne'
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hSh_nat_pos
    calc Δ * Rh.natAbs * Sh.natAbs = (cycD (q : ℤ) a).natAbs := hD_fact.symm
      _ = redDenom (q : ℤ) a * Nat.gcd (cycD (q : ℤ) a).natAbs (cycQ (q : ℤ) a).natAbs :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      _ = redDenom (q : ℤ) a * (Sh.natAbs * k) := by rw [hk]
      _ = redDenom (q : ℤ) a * k * Sh.natAbs := by ring
  have hg_dvd_res := cyclotomic_resultant_divisibility_odd_q hq_odd hq3 hr hVU B hB q0 T c hq hT
  obtain ⟨hres_ne, hres_bound⟩ := resultant_parseval_amgm_bound (by omega : 1 ≤ r) c hcM he
  set gR := Nat.gcd (cycQ (q : ℤ) a).natAbs Rh.natAbs with hgR_def
  have hgR_le_res : gR ≤ (Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hres_ne) hg_dvd_res
  have hRh_le_red_gR : Rh.natAbs ≤ redDenom (q : ℤ) a * gR := by
    have hK_eq : (cycD (q : ℤ) a).natAbs = Rh.natAbs * (Δ * Sh.natAbs) := by rw [hD_fact]; ring
    have hgcd_dvd : Nat.gcd (cycD (q : ℤ) a).natAbs (cycQ (q : ℤ) a).natAbs ∣ gR * (Δ * Sh.natAbs) := by
      rw [hK_eq, hgR_def, Nat.gcd_comm (cycQ (q : ℤ) a).natAbs Rh.natAbs, ← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have hK_pos : 0 < Δ * Sh.natAbs := Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hSh_pos.ne')
    have hle1 : Nat.gcd (cycD (q : ℤ) a).natAbs (cycQ (q : ℤ) a).natAbs ≤ gR * (Δ * Sh.natAbs) :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hRh_pos.ne')) hK_pos) hgcd_dvd
    have hmul : Rh.natAbs * (Δ * Sh.natAbs) ≤ redDenom (q : ℤ) a * gR * (Δ * Sh.natAbs) := by
      calc Rh.natAbs * (Δ * Sh.natAbs) = (cycD (q : ℤ) a).natAbs := hK_eq.symm
        _ = redDenom (q : ℤ) a * Nat.gcd (cycD (q : ℤ) a).natAbs (cycQ (q : ℤ) a).natAbs :=
          (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        _ ≤ redDenom (q : ℤ) a * (gR * (Δ * Sh.natAbs)) := Nat.mul_le_mul_left _ hle1
        _ = redDenom (q : ℤ) a * gR * (Δ * Sh.natAbs) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hK_pos
  have hlow : ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e ≤ (redDenom (q : ℤ) a : ℝ) := by
    have hMr_pos : (0 : ℝ) < (M : ℝ) * (r : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < e))
    have hden_pos : (0 : ℝ) < ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by positivity
    have h1 : (V : ℝ) ^ e ≤ (redDenom (q : ℤ) a : ℝ) * ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by
      calc (V : ℝ) ^ e ≤ (Rh : ℝ) := by exact_mod_cast hRh_ge
        _ = (Rh.natAbs : ℝ) := by
            have hZ : (Rh.natAbs : ℤ) = Rh := Int.natAbs_of_nonneg hRh_pos.le
            rw [← Int.cast_natCast, hZ]
        _ ≤ (redDenom (q : ℤ) a : ℝ) * (gR : ℝ) := by exact_mod_cast hRh_le_red_gR
        _ ≤ (redDenom (q : ℤ) a : ℝ) * ((Polynomial.resultant (activePoly r c) (coeffPoly r c) e (r - 1)).natAbs : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hgR_le_res) (by positivity)
        _ ≤ (redDenom (q : ℤ) a : ℝ) * ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e :=
          mul_le_mul_of_nonneg_left hres_bound (by positivity)
    have hdiv_eq : ((V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ))) ^ e =
        (V : ℝ) ^ e / ((M : ℝ) * (r : ℝ) / Real.sqrt (e : ℝ)) ^ e := by
      rw [← div_pow]; congr 1; field_simp [hMr_pos.ne', hsq_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hden_pos]
    exact h1
  have hup1 : (redDenom (q : ℤ) a : ℝ) ≤ (Δ : ℝ) * (Rh : ℝ) := by
    have hle_nat : redDenom (q : ℤ) a ≤ Δ * Rh.natAbs :=
      Nat.le_of_dvd (Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hRh_pos.ne')) hred_dvd
    have hcast : (Rh.natAbs : ℝ) = (Rh : ℝ) := by
      have hZ : (Rh.natAbs : ℤ) = Rh := Int.natAbs_of_nonneg hRh_pos.le
      rw [← Int.cast_natCast, hZ]
    rw [← hcast]
    exact_mod_cast hle_nat
  have hup2 : (Δ : ℝ) * (Rh : ℝ) ≤ (Δ : ℝ) * ((U + V : ℕ) : ℝ) ^ e :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hRh_le) (by positivity)
  exact ⟨hRh_ge, hRh_le, hred_dvd, hlow, hup1, hup2⟩

/-- **Pillar 3.4 — Exponential-Height (`M · r ≤ V_q^{1 - δ}`) Denominator Lower Bound (All Odd `q ≥ 3`):**
Shatters Wave 41B's constant-`M` restriction! Whenever `M · r ≤ (q^ℓ)^{1 - δ}` (`δ > 0`):
1. `((q^ℓ : ℝ) ^ δ * √e) ^ e ≤ redDenom q a` unconditionally,
2. Under the ceiling corridor `2^{r s} < 2 · q^{r ℓ}`, Bernoulli gives `r < q^ℓ`, yielding the
   strictly stronger explicit growth `((r : ℝ) ^ δ * √e) ^ e < ((q^ℓ : ℝ) ^ δ * √e) ^ e ≤ redDenom q a`. -/
theorem exponential_height_denom_lower_bound_odd_q {q r ell s M : ℕ} {δ : ℝ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hr : 1 < r) (hVU : q ^ ell < 2 ^ s) (hM : 1 ≤ M)
    (hδ_pos : 0 < δ)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s)
    (q0 T : ℤ) (c : ℕ → ℤ) (hq : ∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i)
    (hcM : ∀ i < r, |c i| ≤ M)
    (hT : Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs)
    (he : 1 ≤ activeModeCount r c)
    (hMr : (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ)) :
    let a := ((List.range r).map B).flatten
    let V : ℕ := q ^ ell
    let e : ℕ := activeModeCount r c
    (((V : ℝ) ^ δ * Real.sqrt (e : ℝ)) ^ e ≤ (redDenom (q : ℤ) a : ℝ)) ∧
    (2 ^ (r * s) < 2 * q ^ (r * ell) →
      r < V ∧
      ((r : ℝ) ^ δ * Real.sqrt (e : ℝ)) ^ e < ((V : ℝ) ^ δ * Real.sqrt (e : ℝ)) ^ e) := by
  dsimp only
  set a := ((List.range r).map B).flatten
  set V : ℕ := q ^ ell
  set e : ℕ := activeModeCount r c
  have hsand := global_odd_multiplier_denom_sandwich hq_odd hq3 hr hVU hM B hB q0 T c hq hcM hT he
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q) ell
  have hMr_pos : (0 : ℝ) < (M : ℝ) * (r : ℝ) := by positivity
  have hV1δ_pos : (0 : ℝ) < (V : ℝ) ^ (1 - δ) := Real.rpow_pos_of_pos hV_pos (1 - δ)
  have hbase_le : (V : ℝ) ^ δ * Real.sqrt (e : ℝ) ≤
      (V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ)) := by
    have hdiv1 : (V : ℝ) ^ δ = (V : ℝ) / (V : ℝ) ^ (1 - δ) := by
      have h1 := Real.rpow_sub hV_pos (1 : ℝ) (1 - δ)
      rw [show (1 : ℝ) - (1 - δ) = δ by ring, Real.rpow_one] at h1
      exact h1
    calc (V : ℝ) ^ δ * Real.sqrt (e : ℝ)
        = (V : ℝ) * Real.sqrt (e : ℝ) / (V : ℝ) ^ (1 - δ) := by rw [hdiv1]; ring
      _ ≤ (V : ℝ) * Real.sqrt (e : ℝ) / ((M : ℝ) * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hMr_pos hMr
  have hlow : ((V : ℝ) ^ δ * Real.sqrt (e : ℝ)) ^ e ≤ (redDenom (q : ℤ) a : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) hbase_le e) hsand.2.2.2.1
  refine ⟨hlow, fun hcorr => ?_⟩
  have hcorr' : (2 ^ s) ^ r < 2 * (q ^ ell) ^ r := by
    rwa [← pow_mul, ← pow_mul, mul_comm s r, mul_comm ell r]
  have hr_lt_V : r < V := r_lt_V_of_ceiling_corridor_42b (by omega) hVU hcorr'
  refine ⟨hr_lt_V, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsq_pos : (0 : ℝ) < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < e))
  have hrδ_lt : (r : ℝ) ^ δ < (V : ℝ) ^ δ :=
    Real.rpow_lt_rpow hr_pos.le (by exact_mod_cast hr_lt_V) hδ_pos
  have hbase_lt : (r : ℝ) ^ δ * Real.sqrt (e : ℝ) < (V : ℝ) ^ δ * Real.sqrt (e : ℝ) :=
    mul_lt_mul_of_pos_right hrδ_lt hsq_pos
  exact pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)

/-- **Pillar 3.5 — Unconditional Exponential-Height Divergence as `r → ∞` (All Odd `q ≥ 3`):**
For ANY odd `q ≥ 3`, ANY `δ ∈ (0, 1)`, and ANY target `N : ℕ`, there exists `r₀ ≥ 2` such that for
EVERY `r ≥ r₀`, EVERY `(ℓ, s, M)` with `q^ℓ < 2^s`, `1 ≤ M`, and exponentially growing height
`M · r ≤ (q^ℓ)^{1 - δ}`, EVERY primitive equal-signature `r`-block word satisfies **`N < redDenom q a`**! -/
theorem exponential_height_unconditional_divergence_r {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_lt : δ < 1) (N : ℕ) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ ell s M : ℕ,
      q ^ ell < 2 ^ s → 1 ≤ M →
      (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ) →
      ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
      ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) →
      (∀ i < r, |c i| ≤ M) →
      Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
      IsPrimitiveSeq r c →
      N < redDenom (q : ℤ) (((List.range r).map B).flatten) := by
  set B_e := max 4 N with hBe_def
  obtain ⟨r₀, hr₀2, hr₀⟩ := activeModeCount_gt_of_primitive (B := B_e)
  refine ⟨r₀, hr₀2, fun r hr ell s M hVU hM hMr B hB q0 T c hq hcM hT hc_prim => ?_⟩
  have he_gt : B_e < activeModeCount r c := hr₀ r hr c hc_prim
  set e := activeModeCount r c with he_def
  have he1 : 1 ≤ e := by omega
  have hlow := (exponential_height_denom_lower_bound_odd_q hq_odd hq3 (by omega : 1 < r)
    hVU hM hδ_pos B hB q0 T c hq hcM hT he1 hMr).1
  have hV_ge1 : (1 : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow ell q (by omega)
  have hVδ_ge1 : (1 : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ δ := Real.one_le_rpow hV_ge1 hδ_pos.le
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (e : ℝ) := by
    have h4 : (2 : ℝ) ^ 2 ≤ (e : ℝ) := by
      have : 4 ≤ e := by omega
      have hcast : ((4 : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast this
      norm_num at hcast ⊢; linarith
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt h4
  have hbase_ge2 : (2 : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ δ * Real.sqrt (e : ℝ) := by nlinarith
  have hpow2 : (2 : ℝ) ^ e ≤ (redDenom (q : ℤ) (((List.range r).map B).flatten) : ℝ) :=
    le_trans (pow_le_pow_left₀ (by positivity) hbase_ge2 e) hlow
  have hN_lt_2e : (N : ℝ) < (2 : ℝ) ^ e := by
    have h1 : N < e := by omega
    have h2 : e < 2 ^ e := Nat.lt_two_pow_self
    exact_mod_cast lt_trans h1 h2
  exact_mod_cast lt_of_lt_of_le hN_lt_2e hpow2

/-- **Pillar 3.6 — Unconditional Exponential-Height Divergence as `ℓ → ∞` (All Odd `q ≥ 3`):**
For ANY odd `q ≥ 3`, ANY `δ ∈ (0, 1)`, and ANY target `N : ℕ`, there exists `ℓ₀ : ℕ` such that for
EVERY `ℓ ≥ ℓ₀`, EVERY `r > 1`, EVERY `(s, M)` with `q^ℓ < 2^s`, `1 ≤ M`, and exponentially growing
height `M · r ≤ (q^ℓ)^{1 - δ}`, EVERY primitive equal-signature `r`-block word satisfies
**`N < redDenom q a`** (even for fixed small `r = 2`!)! -/
theorem exponential_height_unconditional_divergence_ell {q : ℕ} (hq_odd : Odd q) (hq3 : 3 ≤ q)
    {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_lt : δ < 1) (N : ℕ) :
    ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∀ r s M : ℕ,
      1 < r → q ^ ell < 2 ^ s → 1 ≤ M →
      (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ) →
      ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
      ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) →
      (∀ i < r, |c i| ≤ M) →
      Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
      IsPrimitiveSeq r c →
      N < redDenom (q : ℤ) (((List.range r).map B).flatten) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqδ_gt1 : (1 : ℝ) < (q : ℝ) ^ δ := Real.one_lt_rpow hq_gt1 hδ_pos
  have htend : Tendsto (fun ell : ℕ => ((q : ℝ) ^ δ) ^ ell) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hqδ_gt1
  obtain ⟨ell₀, hell₀⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (N : ℝ))
  refine ⟨ell₀, fun ell hell r s M hr hVU hM hMr B hB q0 T c hq hcM hT hc_prim => ?_⟩
  obtain ⟨-, he1⟩ := primitive_seq_lcm_activeDivisors hr hc_prim
  set e := activeModeCount r c with he_def
  have hlow := (exponential_height_denom_lower_bound_odd_q hq_odd hq3 hr hVU hM hδ_pos
    B hB q0 T c hq hcM hT he1 hMr).1
  have hVδ_eq : ((q ^ ell : ℕ) : ℝ) ^ δ = ((q : ℝ) ^ δ) ^ ell := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hVδ_ge1 : (1 : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow ell q (by omega)) hδ_pos.le
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (e : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (e : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast he1)
  have hbase_ge1 : (1 : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ δ * Real.sqrt (e : ℝ) := by nlinarith
  have hpow1 : ((q ^ ell : ℕ) : ℝ) ^ δ * Real.sqrt (e : ℝ) ≤
      (((q ^ ell : ℕ) : ℝ) ^ δ * Real.sqrt (e : ℝ)) ^ e :=
    le_self_pow₀ hbase_ge1 (by omega)
  have hVδ_le : ((q ^ ell : ℕ) : ℝ) ^ δ ≤ ((q ^ ell : ℕ) : ℝ) ^ δ * Real.sqrt (e : ℝ) :=
    le_mul_of_one_le_right (by positivity) hsq_ge1
  have hN_lt : (N : ℝ) < ((q ^ ell : ℕ) : ℝ) ^ δ := by
    rw [hVδ_eq]; exact hell₀ ell hell
  exact_mod_cast lt_of_lt_of_le hN_lt (le_trans hVδ_le (le_trans hpow1 hlow))

/-- **Pillar 3.7 — Collatz (`q = 3`) Exponential-Height (`M · r ≤ V^{1 - δ}`) Ceiling-Corridor Divergence:**
Specialized `q = 3` statement bundling the pointwise lower bound `((3^ℓ)^δ √e)^e ≤ redDenom 3 a`
and unconditional `Tendsto (redDenom 3 (a n)) atTop atTop` along ANY sequence of primitive
equal-signature `r_n`-block ceiling-corridor words with `M_n · r_n ≤ (3^{ℓ_n})^{1 - δ}`
whenever EITHER `r_n → ∞` OR `ℓ_n → ∞`! -/
theorem exponential_height_collatz_corridor_divergence
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (r ell s M : ℕ → ℕ) (B : ℕ → ℕ → List ℕ) (q0 T : ℕ → ℤ) (c : ℕ → ℕ → ℤ)
    (hr1 : ∀ n, 1 < r n)
    (hVU : ∀ n, 3 ^ ell n < 2 ^ s n)
    (hcorr : ∀ n, 2 ^ (r n * s n) < 2 * 3 ^ (r n * ell n))
    (hM : ∀ n, 1 ≤ M n)
    (hB : ∀ n i, (B n i).length = ell n ∧ (B n i).sum = s n)
    (hq : ∀ n, ∀ i < r n, cycQ 3 (B n i) = q0 n + T n * c n i)
    (hcM : ∀ n, ∀ i < r n, |c n i| ≤ M n)
    (hT : ∀ n, Nat.Coprime (T n).natAbs (cycD 3 (((List.range (r n)).map (B n)).flatten)).natAbs)
    (hc_prim : ∀ n, IsPrimitiveSeq (r n) (c n))
    (hMr : ∀ n, (M n : ℝ) * (r n : ℝ) ≤ ((3 ^ ell n : ℕ) : ℝ) ^ (1 - δ)) :
    let a : ℕ → List ℕ := fun n => ((List.range (r n)).map (B n)).flatten
    (∀ n, (((3 ^ ell n : ℕ) : ℝ) ^ δ * Real.sqrt (activeModeCount (r n) (c n) : ℝ)) ^
            activeModeCount (r n) (c n) ≤ (redDenom 3 (a n) : ℝ)) ∧
    ((Tendsto r atTop atTop ∨ Tendsto ell atTop atTop) →
      Tendsto (fun n => redDenom 3 (a n)) atTop atTop) := by
  dsimp only
  set a : ℕ → List ℕ := fun n => ((List.range (r n)).map (B n)).flatten
  have hpoint : ∀ n, (((3 ^ ell n : ℕ) : ℝ) ^ δ * Real.sqrt (activeModeCount (r n) (c n) : ℝ)) ^
      activeModeCount (r n) (c n) ≤ (redDenom 3 (a n) : ℝ) := fun n => by
    obtain ⟨-, he1⟩ := primitive_seq_lcm_activeDivisors (hr1 n) (hc_prim n)
    exact (exponential_height_denom_lower_bound_odd_q (q := 3) (by decide) (by decide)
      (hr1 n) (hVU n) (hM n) hδ_pos (B n) (hB n) (q0 n) (T n) (c n) (hq n) (hcM n) (hT n)
      he1 (hMr n)).1
  have _ := hcorr
  refine ⟨hpoint, fun hor => ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro N
  rcases hor with hr_top | hell_top
  · obtain ⟨r₀, -, hr₀⟩ := exponential_height_unconditional_divergence_r (q := 3)
      (by decide) (by decide) hδ_pos hδ_lt N
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hr_top r₀
    exact ⟨N₀, fun n hn => (hr₀ (r n) (hN₀ n hn) (ell n) (s n) (M n) (hVU n) (hM n) (hMr n)
      (B n) (hB n) (q0 n) (T n) (c n) (hq n) (hcM n) (hT n) (hc_prim n)).le⟩
  · obtain ⟨ell₀, hell₀⟩ := exponential_height_unconditional_divergence_ell (q := 3)
      (by decide) (by decide) hδ_pos hδ_lt N
    obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hell_top ell₀
    exact ⟨N₀, fun n hn => (hell₀ (ell n) (hN₀ n hn) (r n) (s n) (M n) (hr1 n) (hVU n) (hM n)
      (hMr n) (B n) (hB n) (q0 n) (T n) (c n) (hq n) (hcM n) (hT n) (hc_prim n)).le⟩

/-! ### General Odd-Multiplier (`q ≥ 3` odd) Pure Ordered-Difference Block Obstruction -/

private lemma rotate_flatten_blocks_42b {r ell : ℕ} (B : ℕ → List ℕ)
    (hB : ∀ i, (B i).length = ell) (i : ℕ) (hi : i < r) :
    (((List.range r).map B).flatten).rotate (i * ell) =
      B i ++ (((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten) ∧
    (((List.range r).map B).flatten).rotate ((i + 1) * ell) =
      (((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten) ++ B i := by
  set a := ((List.range r).map B).flatten with ha_def
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell hB r
  have hsplit_r : List.range r =
      List.range i ++ (i :: (List.range (r - 1 - i)).map (fun t => i + 1 + t)) := by
    have h1 : List.range r = List.range i ++ (List.range (r - i)).map (fun x => i + x) := by
      have : r = i + (r - i) := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [h1, show r - i = (r - 1 - i) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_cons, add_zero, List.map_map, Function.comp_def]
    congr 2
    refine List.map_congr_left fun x _ => by omega
  set pre := ((List.range i).map B).flatten with hpre_def
  set suf := (((List.range (r - 1 - i)).map (fun t => i + 1 + t)).map B).flatten with hsuf_def
  have ha_eq : a = pre ++ B i ++ suf := by
    rw [ha_def, hsplit_r, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      List.append_assoc]
  have hpre_len : pre.length = i * ell := flatten_range_length_42b B ell hB i
  have hrot1 : a.rotate (i * ell) = B i ++ (suf ++ pre) := by
    rw [List.rotate_eq_drop_append_take (by rw [ha_len]; exact Nat.mul_le_mul_right ell hi.le)]
    rw [ha_eq, List.append_assoc, List.drop_append_of_le_length (by rw [hpre_len]),
      List.take_append_of_le_length (by rw [hpre_len]),
      List.drop_eq_nil_of_le (by rw [hpre_len]), List.nil_append,
      List.take_of_length_le (by rw [hpre_len]), List.append_assoc]
  have hrot2 : a.rotate ((i + 1) * ell) = (suf ++ pre) ++ B i := by
    rw [show (i + 1) * ell = i * ell + ell by ring, ← List.rotate_rotate, hrot1]
    have hlen1 : (B i ++ (suf ++ pre)).length = r * ell := by
      rw [← hrot1, List.length_rotate, ha_len]
    rw [List.rotate_eq_drop_append_take
      (by rw [hlen1]; exact Nat.mul_le_mul_right ell (by omega : 1 ≤ r) |> le_trans (by simp))]
    rw [List.drop_append_of_le_length (by rw [hB i]),
      List.take_append_of_le_length (by rw [hB i]),
      List.drop_eq_nil_of_le (by rw [hB i]), List.nil_append,
      List.take_of_length_le (by rw [hB i])]
  have hsufpre : suf ++ pre = ((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten := by
    have hrange : List.range (r - 1) =
        List.range (r - 1 - i) ++ (List.range i).map (fun t => (r - 1 - i) + t) := by
      have : r - 1 = (r - 1 - i) + i := by omega
      conv_lhs => rw [this]
      rw [List.range_add]
    rw [hrange, List.map_append, List.flatten_append, hsuf_def, hpre_def, List.map_map, List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun t ht => ?_
      have ht' := List.mem_range.mp ht
      simp only [Function.comp_def]
      rw [Nat.mod_eq_of_lt (by omega)]
    · congr 1
      refine List.map_congr_left fun t ht => ?_
      have ht' := List.mem_range.mp ht
      simp only [Function.comp_def]
      have : i + 1 + (r - 1 - i + t) = r + t := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [← hsufpre]
  exact ⟨hrot1, hrot2⟩

private lemma cycQ_odd_of_pos_odd_q {q : ℤ} (hq_odd : Odd q) {a : List ℕ}
    (ha : a ≠ []) (hpos : ∀ v ∈ a, 1 ≤ v) : Odd (cycQ q a) := by
  induction a with
  | nil => exact absurd rfl ha
  | cons x t _ =>
    simp only [cycQ]
    have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
    have hqodd : Odd (q ^ t.length) := hq_odd.pow
    have h2even : Even ((2 : ℤ) ^ x * cycQ q t) :=
      (even_two.pow_of_ne_zero (by omega)).mul_right _
    exact hqodd.add_even h2even

/-- **Pillar 3.8 — General Odd-Multiplier (`q ≥ 3` odd) Pure Ordered-Difference Block Obstruction:**
Zero spectral estimates! For EVERY odd `q ≥ 3`, `r > 1` positive equal-signature blocks `B_0, ..., B_{r-1}`
(`length = ℓ ≥ 1`, `sum = s`, `q^ℓ < 2^s`), `q_i ≡ q_0 (mod T)` (`1 ≤ T`, `Nat.Coprime T D.natAbs`),
any `b > 0` with `D ∣ b * Q_q(a)`, and ANY nonconstant block-numerator sequence `∃ i j < r, q_i ≠ q_j`:
**`∃ i₁ < r, ∃ i₂ < r, (2^s + q^ℓ) * Nat.lcm T 2 ≤ b * (q_{i₂} - q_{i₁})`**! -/
theorem pure_ordered_difference_block_obstruction_odd_q {q r ell s T : ℕ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hr : 1 < r) (hell : 1 ≤ ell)
    (hVU : q ^ ell < 2 ^ s) (hT_pos : 1 ≤ T)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s ∧ ∀ v ∈ B i, 1 ≤ v)
    (hmod : ∀ i < r, (T : ℤ) ∣ cycQ (q : ℤ) (B i) - cycQ (q : ℤ) (B 0))
    (hT_cop : Nat.Coprime T (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs)
    (b : ℤ) (hb_pos : 0 < b)
    (hb_dvd : cycD (q : ℤ) (((List.range r).map B).flatten) ∣ b * cycQ (q : ℤ) (((List.range r).map B).flatten))
    (hnonconst_q : ∃ i < r, ∃ j < r, cycQ (q : ℤ) (B i) ≠ cycQ (q : ℤ) (B j)) :
    ∃ i₁ < r, ∃ i₂ < r,
      (((2 ^ s + q ^ ell : ℕ) : ℤ) * (Nat.lcm T 2 : ℤ)) ≤
        b * (cycQ (q : ℤ) (B i₂) - cycQ (q : ℤ) (B i₁)) := by
  set a := ((List.range r).map B).flatten with ha_def
  set U : ℤ := (2 : ℤ) ^ s with hU_def
  set V : ℤ := (q : ℤ) ^ ell with hV_def
  set D : ℤ := cycD (q : ℤ) a with hD_def
  set L : ℤ := (Nat.lcm T 2 : ℤ) with hL_def
  have hq_oddZ : Odd (q : ℤ) := by
    obtain ⟨k, hk⟩ := hq_odd
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  have hq_posZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_42b B s (fun i => (hB i).2.1) r
  have ha_pos : ∀ v ∈ a, 1 ≤ v := by
    intro v hv
    simp only [a, List.mem_flatten, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, _, rfl⟩, hvl⟩ := hv
    exact (hB i).2.2 v hvl
  have ha_ne : a ≠ [] := List.ne_nil_of_length_pos (by rw [ha_len]; exact Nat.mul_pos (by omega) hell)
  have hD_eq : D = U ^ r - V ^ r := by
    unfold D cycD
    rw [ha_sum, ha_len, hU_def, hV_def, mul_comm r s, mul_comm r ell, pow_mul, pow_mul]
  have hD_pos : 0 < D := by
    rw [hD_eq]
    have : (q ^ ell : ℕ) ^ r < (2 ^ s : ℕ) ^ r := Nat.pow_lt_pow_left hVU (by omega)
    have hZ : V ^ r < U ^ r := by rw [hV_def, hU_def]; exact_mod_cast this
    linarith
  have hD_odd : Odd D := cycD_odd hq_oddZ ha_ne ha_pos
  have hrot_id : ∀ i < r,
      U * cycQ (q : ℤ) (a.rotate ((i + 1) * ell)) - V * cycQ (q : ℤ) (a.rotate (i * ell)) =
        D * cycQ (q : ℤ) (B i) := by
    intro i hi
    obtain ⟨hr1, hr2⟩ := rotate_flatten_blocks_42b B (fun k => (hB k).1) i hi
    set rest := ((List.range (r - 1)).map (fun t => B ((i + 1 + t) % r))).flatten
    have hrest_len : rest.length = (r - 1) * ell :=
      flatten_range_length_42b (fun t => B ((i + 1 + t) % r)) ell (fun t => (hB _).1) (r - 1)
    have hrest_sum : rest.sum = (r - 1) * s :=
      flatten_range_sum_42b (fun t => B ((i + 1 + t) % r)) s (fun t => (hB _).2.1) (r - 1)
    rw [hr1, hr2, cycQ_append_42b, cycQ_append_42b, hrest_len, hrest_sum, (hB i).1, (hB i).2.1]
    have hpowq : (q : ℤ) ^ ((r - 1) * ell) = V ^ (r - 1) := by rw [hV_def, mul_comm, pow_mul]
    have hpow2 : (2 : ℤ) ^ ((r - 1) * s) = U ^ (r - 1) := by rw [hU_def, mul_comm, pow_mul]
    rw [hpowq, hpow2, ← hU_def, ← hV_def, hD_eq]
    have hUr : U * U ^ (r - 1) = U ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hVr : V * V ^ (r - 1) = V ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc U * (V * cycQ (q : ℤ) rest + U ^ (r - 1) * cycQ (q : ℤ) (B i)) -
          V * (V ^ (r - 1) * cycQ (q : ℤ) (B i) + U * cycQ (q : ℤ) rest)
        = (U * U ^ (r - 1) - V * V ^ (r - 1)) * cycQ (q : ℤ) (B i) := by ring
      _ = (U ^ r - V ^ r) * cycQ (q : ℤ) (B i) := by rw [hUr, hVr]
  have hdvd_rot : ∀ k : ℕ, D ∣ b * cycQ (q : ℤ) (a.rotate k) := by
    intro k
    have hred_eq : redDenom (q : ℤ) (a.rotate k) = redDenom (q : ℤ) a :=
      redDenom_rotate_gen hq_oddZ hq_posZ a ha_ne ha_pos k
    have hb_red : redDenom (q : ℤ) a ∣ b.natAbs := (redDenom_dvd_iff hD_pos.ne' b).mpr hb_dvd
    rw [← hred_eq] at hb_red
    have hDrot : cycD (q : ℤ) (a.rotate k) = D := cycD_rotate (q : ℤ) a k
    exact hDrot ▸ (redDenom_dvd_iff (hDrot.symm ▸ hD_pos.ne') b).mp hb_red
  let nv : ℕ → ℤ := fun i => b * cycQ (q : ℤ) (a.rotate (i * ell)) / D
  have hnv_mul : ∀ i : ℕ, D * nv i = b * cycQ (q : ℤ) (a.rotate (i * ell)) := fun i =>
    Int.mul_ediv_cancel' (hdvd_rot (i * ell))
  have hnv_per : ∀ i : ℕ, nv (i + r) = nv i := by
    intro i
    dsimp only [nv]
    rw [add_mul, ← ha_len, ← List.rotate_rotate, ← List.length_rotate (l := a) (n := i * ell),
      List.rotate_length]
  have hnv_mod : ∀ k : ℕ, nv k = nv (k % r) := by
    intro k
    have hdiv : k = k % r + (k / r) * r := by rw [mul_comm, Nat.mod_add_div]
    conv_lhs => rw [hdiv]
    induction (k / r) with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, ← add_assoc, hnv_per, ih]
  have hnv_step : ∀ i < r, U * nv (i + 1) - V * nv i = b * cycQ (q : ℤ) (B i) := by
    intro i hi
    apply mul_left_cancel₀ hD_pos.ne'
    calc D * (U * nv (i + 1) - V * nv i)
        = U * (D * nv (i + 1)) - V * (D * nv i) := by ring
      _ = U * (b * cycQ (q : ℤ) (a.rotate ((i + 1) * ell))) -
            V * (b * cycQ (q : ℤ) (a.rotate (i * ell))) := by rw [hnv_mul, hnv_mul]
      _ = b * (U * cycQ (q : ℤ) (a.rotate ((i + 1) * ell)) -
            V * cycQ (q : ℤ) (a.rotate (i * ell))) := by ring
      _ = b * (D * cycQ (q : ℤ) (B i)) := by rw [hrot_id i hi]
      _ = D * (b * cycQ (q : ℤ) (B i)) := by ring
  -- Deduce nonconstancy of nv directly from nonconstancy of i ↦ cycQ q (B i)!
  have hnonconst : ∃ i < r, ∃ j < r, nv i ≠ nv j := by
    by_contra hconst
    push Not at hconst
    have hall_eq : ∀ k : ℕ, nv k = nv 0 := fun k => by
      rw [hnv_mod k]; exact hconst (k % r) (Nat.mod_lt k (by omega)) 0 (by omega)
    obtain ⟨i0, hi0, j0, hj0, hne_q⟩ := hnonconst_q
    have h1 := hnv_step i0 hi0
    have h2 := hnv_step j0 hj0
    rw [hall_eq (i0 + 1), hall_eq i0] at h1
    rw [hall_eq (j0 + 1), hall_eq j0] at h2
    exact hne_q (mul_left_cancel₀ hb_pos.ne' (h1.symm.trans h2))
  have hL_dvd_diff : ∀ i < r, ∀ j < r, L ∣ (nv i - nv j) := by
    intro i hi j hj
    have h2_dvd : (2 : ℤ) ∣ (nv i - nv j) := by
      have hQi : Odd (cycQ (q : ℤ) (a.rotate (i * ell))) :=
        cycQ_odd_of_pos_odd_q hq_oddZ (by rwa [ne_eq, List.rotate_eq_nil_iff])
          (fun v hv => ha_pos v (List.mem_rotate.mp hv))
      have hQj : Odd (cycQ (q : ℤ) (a.rotate (j * ell))) :=
        cycQ_odd_of_pos_odd_q hq_oddZ (by rwa [ne_eq, List.rotate_eq_nil_iff])
          (fun v hv => ha_pos v (List.mem_rotate.mp hv))
      have h2Q : (2 : ℤ) ∣ cycQ (q : ℤ) (a.rotate (i * ell)) - cycQ (q : ℤ) (a.rotate (j * ell)) := by
        obtain ⟨k1, hk1⟩ := hQi; obtain ⟨k2, hk2⟩ := hQj
        exact ⟨k1 - k2, by linarith⟩
      have h2D : (2 : ℤ) ∣ D * (nv i - nv j) := by
        have : D * (nv i - nv j) =
            b * (cycQ (q : ℤ) (a.rotate (i * ell)) - cycQ (q : ℤ) (a.rotate (j * ell))) := by
          rw [mul_sub, hnv_mul, hnv_mul]; ring
        rw [this]; exact dvd_mul_of_dvd_right h2Q b
      have hcop2 : Nat.Coprime 2 D.natAbs := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2
        exact (Nat.not_even_iff_odd.mpr (Int.natAbs_odd.mpr hD_odd)) (even_iff_two_dvd.mpr h2)
      have hnat : 2 ∣ D.natAbs * (nv i - nv j).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp h2D
      exact Int.natCast_dvd.mpr (hcop2.dvd_of_dvd_mul_left hnat)
    have hT_dvd : (T : ℤ) ∣ (nv i - nv j) := by
      have hQ_mod : ∀ k < r,
          (T : ℤ) ∣ cycQ (q : ℤ) (a.rotate (k * ell)) -
            cycQ (q : ℤ) (B 0) * (lucasQuot (2 ^ s) (q ^ ell) r : ℤ) := by
        intro k hk
        have hrot_flat : a.rotate (k * ell) =
            ((List.range r).map (fun t => B ((k + t) % r))).flatten := by
          have h1 := (rotate_flatten_blocks_42b B (fun m => (hB m).1) k hk).1
          rw [h1]
          have hrange : List.range r = 0 :: (List.range (r - 1)).map (fun t => t + 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega]
            rw [List.range_succ_eq_map]
          conv_rhs => rw [hrange, List.map_cons, List.flatten_cons, add_zero, Nat.mod_eq_of_lt hk]
          congr 2
          rw [List.map_map]
          refine List.map_congr_left fun t _ => by
            simp only [Function.comp_def]; congr 1; congr 1; omega
        rw [hrot_flat, cycQ_flatten_uniform_42b (q : ℤ) (fun t => B ((k + t) % r)) ell s
          (fun t => ⟨(hB _).1, (hB _).2.1⟩) r]
        have hFr : cycQ (q : ℤ) (B 0) * (lucasQuot (2 ^ s) (q ^ ell) r : ℤ) =
            ∑ t ∈ Finset.range r, ((q : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ (q : ℤ) (B 0) := by
          unfold lucasQuot; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hFr, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun t _ => ?_
        have hsub : ((q : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ (q : ℤ) (B ((k + t) % r)) -
            ((q : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t * cycQ (q : ℤ) (B 0) =
            ((q : ℤ) ^ ell) ^ (r - 1 - t) * ((2 : ℤ) ^ s) ^ t *
              (cycQ (q : ℤ) (B ((k + t) % r)) - cycQ (q : ℤ) (B 0)) := by ring
        rw [hsub]
        exact dvd_mul_of_dvd_right (hmod ((k + t) % r) (Nat.mod_lt _ (by omega))) _
      have hTQ : (T : ℤ) ∣ cycQ (q : ℤ) (a.rotate (i * ell)) - cycQ (q : ℤ) (a.rotate (j * ell)) := by
        have := dvd_sub (hQ_mod i hi) (hQ_mod j hj)
        simpa using this
      have hTD : (T : ℤ) ∣ D * (nv i - nv j) := by
        have : D * (nv i - nv j) =
            b * (cycQ (q : ℤ) (a.rotate (i * ell)) - cycQ (q : ℤ) (a.rotate (j * ell))) := by
          rw [mul_sub, hnv_mul, hnv_mul]; ring
        rw [this]; exact dvd_mul_of_dvd_right hTQ b
      have hnat : T ∣ D.natAbs * (nv i - nv j).natAbs := by
        rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hTD
      exact Int.natCast_dvd.mpr (hT_cop.dvd_of_dvd_mul_left hnat)
    exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hT_dvd) (Int.natCast_dvd.mp h2_dvd))
  have hne_range : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨m_idx, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range r) nv hne_range
  have hm_lt : m_idx < r := Finset.mem_range.mp hm_mem
  set nmax := nv m_idx with hnmax_def
  have hle_max : ∀ k < r, nv k ≤ nmax := fun k hk => hm_max k (Finset.mem_range.mpr hk)
  have hle_max_all : ∀ k : ℕ, nv k ≤ nmax := fun k => by
    rw [hnv_mod k]; exact hle_max (k % r) (Nat.mod_lt k (by omega))
  obtain ⟨k0, hk0_lt, hk0_lt_max⟩ : ∃ k < r, nv k < nmax := by
    obtain ⟨i0, hi0, j0, hj0, hne⟩ := hnonconst
    have h1 := hle_max i0 hi0
    have h2 := hle_max j0 hj0
    by_cases h : nv i0 < nmax
    · exact ⟨i0, hi0, h⟩
    · exact ⟨j0, hj0, lt_of_le_of_ne h2 (by omega)⟩
  obtain ⟨i₁, hi₁_lt, hi₁_eq, hi₁_next⟩ : ∃ i₁ < r, nv i₁ = nmax ∧ nv (i₁ + 1) < nmax := by
    by_contra hall
    push Not at hall
    have hall_eq : ∀ t : ℕ, nv (m_idx + t) = nmax := by
      intro t
      induction t with
      | zero => simp [hnmax_def]
      | succ t ih =>
        set idx := (m_idx + t) % r
        have hidx_lt : idx < r := Nat.mod_lt _ (by omega)
        have hper1 : nv idx = nv (m_idx + t) := (hnv_mod (m_idx + t)).symm
        have hper2 : nv (idx + 1) = nv (m_idx + (t + 1)) := by
          rw [hnv_mod (idx + 1), hnv_mod (m_idx + (t + 1))]
          congr 1
          dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hge := hall idx hidx_lt (hper1.trans ih)
        have hle := hle_max_all (idx + 1)
        rw [← hper2]; omega
    have hstep_k : ∃ t : ℕ, (m_idx + t) % r = k0 :=
      ⟨(r + k0 - m_idx) % r, by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m_idx + (r + k0 - m_idx) = r + k0 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hk0_lt]⟩
    obtain ⟨t, ht⟩ := hstep_k
    have hper : nv k0 = nv (m_idx + t) := by rw [← ht, ← hnv_mod]
    rw [hall_eq t] at hper
    omega
  obtain ⟨i₂, hi₂_lt, hi₂_lt_max, hi₂_next⟩ : ∃ i₂ < r, nv i₂ < nmax ∧ nv (i₂ + 1) = nmax := by
    by_contra hall
    push Not at hall
    have hall_lt : ∀ t : ℕ, nv (k0 + t) < nmax := by
      intro t
      induction t with
      | zero => simpa using hk0_lt_max
      | succ t ih =>
        set idx := (k0 + t) % r
        have hidx_lt : idx < r := Nat.mod_lt _ (by omega)
        have hper1 : nv idx = nv (k0 + t) := (hnv_mod (k0 + t)).symm
        have hper2 : nv (idx + 1) = nv (k0 + (t + 1)) := by
          rw [hnv_mod (idx + 1), hnv_mod (k0 + (t + 1))]
          congr 1
          dsimp only [idx]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hne := hall idx hidx_lt (hper1.trans_lt ih)
        have hle := hle_max_all (idx + 1)
        rw [← hper2]; exact lt_of_le_of_ne hle hne
    have hstep_m : ∃ t : ℕ, (k0 + t) % r = m_idx :=
      ⟨(r + m_idx - k0) % r, by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k0 + (r + m_idx - k0) = r + m_idx by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hm_lt]⟩
    obtain ⟨t, ht⟩ := hstep_m
    have hper : nv m_idx = nv (k0 + t) := by rw [← ht, ← hnv_mod]
    have := hall_lt t
    rw [← hper] at this
    exact lt_irrefl _ this
  have hL_pos : 0 < L := by
    have : 0 < Nat.lcm T 2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by decide))
    rw [hL_def]; exact_mod_cast this
  have hgap1 : nv (i₁ + 1) ≤ nmax - L := by
    have hdvd : L ∣ nmax - nv (i₁ + 1) := by
      rw [hnv_mod (i₁ + 1), ← hi₁_eq]
      exact hL_dvd_diff i₁ hi₁_lt ((i₁ + 1) % r) (Nat.mod_lt _ (by omega))
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  have hgap2 : nv i₂ ≤ nmax - L := by
    have hdvd : L ∣ nmax - nv i₂ := by
      rw [← hi₁_eq]; exact hL_dvd_diff i₁ hi₁_lt i₂ hi₂_lt
    obtain ⟨k, hk⟩ := hdvd
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  have hstep1 := hnv_step i₁ hi₁_lt
  have hstep2 := hnv_step i₂ hi₂_lt
  have hU_nn : 0 ≤ U := by positivity
  have hV_nn : 0 ≤ V := by positivity
  have hq1_le : b * cycQ (q : ℤ) (B i₁) ≤ (U - V) * nmax - U * L := by
    rw [← hstep1, hi₁_eq]; nlinarith
  have hq2_ge : (U - V) * nmax + V * L ≤ b * cycQ (q : ℤ) (B i₂) := by
    rw [← hstep2, hi₂_next]; nlinarith
  refine ⟨i₁, hi₁_lt, i₂, hi₂_lt, ?_⟩
  have hUV_cast : ((2 ^ s + q ^ ell : ℕ) : ℤ) = U + V := by push_cast [hU_def, hV_def]; rfl
  rw [hUV_cast]
  nlinarith

/-- **Pillar 3.9 — General Odd-Multiplier (`q ≥ 3` odd) Pure Ordered-Difference Obstruction for `redDenom q a`:**
Instantiates `b = redDenom q a` and states the obstruction directly in terms of `max q_i - min q_i`:
`((2^s + q^ℓ : ℕ) : ℤ) * (Nat.lcm T 2 : ℤ) ≤ (redDenom q a : ℤ) * (max_{i < r} q_i - min_{i < r} q_i)`. -/
theorem pure_ordered_difference_redDenom_odd_q {q r ell s T : ℕ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hr : 1 < r) (hell : 1 ≤ ell)
    (hVU : q ^ ell < 2 ^ s) (hT_pos : 1 ≤ T)
    (B : ℕ → List ℕ) (hB : ∀ i, (B i).length = ell ∧ (B i).sum = s ∧ ∀ v ∈ B i, 1 ≤ v)
    (hmod : ∀ i < r, (T : ℤ) ∣ cycQ (q : ℤ) (B i) - cycQ (q : ℤ) (B 0))
    (hT_cop : Nat.Coprime T (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs)
    (hnonconst_q : ∃ i < r, ∃ j < r, cycQ (q : ℤ) (B i) ≠ cycQ (q : ℤ) (B j)) :
    let a := ((List.range r).map B).flatten
    let hne : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    (((2 ^ s + q ^ ell : ℕ) : ℤ) * (Nat.lcm T 2 : ℤ)) ≤
      (redDenom (q : ℤ) a : ℤ) *
        ((Finset.range r).sup' hne (fun i => cycQ (q : ℤ) (B i)) -
         (Finset.range r).inf' hne (fun i => cycQ (q : ℤ) (B i))) := by
  dsimp only
  set a := ((List.range r).map B).flatten with ha_def
  have hne : (Finset.range r).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_42b B s (fun i => (hB i).2.1) r
  have hD_pos : 0 < cycD (q : ℤ) a := by
    unfold cycD; rw [ha_sum, ha_len]
    have h1 : (q : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (q : ℤ), pow_mul (2 : ℤ)]
      exact_mod_cast Nat.pow_lt_pow_left hVU (by omega)
    linarith
  have hred_pos : 0 < (redDenom (q : ℤ) a : ℤ) := by
    unfold redDenom
    exact_mod_cast Nat.div_pos
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hD_pos.ne') (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD_pos.ne'))
  have hred_dvd : cycD (q : ℤ) a ∣ (redDenom (q : ℤ) a : ℤ) * cycQ (q : ℤ) a :=
    (redDenom_dvd_iff hD_pos.ne' (redDenom (q : ℤ) a : ℤ)).mp (by simp)
  obtain ⟨i₁, hi₁, i₂, hi₂, hineq⟩ :=
    pure_ordered_difference_block_obstruction_odd_q hq_odd hq3 hr hell hVU hT_pos B hB
      hmod hT_cop (redDenom (q : ℤ) a : ℤ) hred_pos hred_dvd hnonconst_q
  have hle_sup : cycQ (q : ℤ) (B i₂) ≤ (Finset.range r).sup' hne (fun i => cycQ (q : ℤ) (B i)) :=
    Finset.le_sup' (fun i => cycQ (q : ℤ) (B i)) (Finset.mem_range.mpr hi₂)
  have hinf_le : (Finset.range r).inf' hne (fun i => cycQ (q : ℤ) (B i)) ≤ cycQ (q : ℤ) (B i₁) :=
    Finset.inf'_le (fun i => cycQ (q : ℤ) (B i)) (Finset.mem_range.mpr hi₁)
  nlinarith

end Pillar3GrowingHeightAndGeneralOddQ

/-! ## Master Wave 42B Capstone Package -/

section MasterPackage

/-- **Wave 42B Master Package (`wave42b_master_package`):**
Unites all three global pillars of Wave 42B:
1. 15-way No-Divergence Rosetta Stone directly on frozen `Collatz.iter` + audited Wave 40A–41B summary,
2. Complete multi-rotation projection theory (exact zero-detection invariance, step-by-step ratio law,
   prime-conductor word recovery, exact reflection-persistence law, and Test 27 `ord_{71}(2) = 35` mechanism),
3. Exponential-height (`M · r ≤ V_q^{1 - δ}`) unconditional divergence as `r → ∞` OR `ℓ → ∞` for EVERY
   odd `q ≥ 3`, together with the general odd-multiplier cyclotomic resultant sandwich and pure
   ordered-difference block obstruction. -/
theorem wave42b_master_package :
    -- (1) Pillar 1: 15-Way No-Divergence Rosetta Stone on frozen Collatz.iter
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
        atTop = 0),
      (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0),
      (atomicFourierCoeff 0 = 0),
      Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0),
      (0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter),
      Tendsto fejerEnergy atTop (nhds 0)
    ] ∧
    -- (2) Pillar 2: Prime-conductor word recovery & Test 27 ord_71(2) = 35 explanation
    ((∀ (q : ℤ), Odd q → 0 < q → ∀ (a b : List ℕ), a ≠ [] → ∀ (hlen : a.length = b.length),
        (∀ v ∈ a, 1 ≤ v) → (∀ v ∈ b, 1 ≤ v) →
        ∀ (p : ℕ), Nat.Prime p → p ∣ (cycD q a).natAbs → p ∣ (cycD q b).natAbs →
        ¬ p ∣ (cycQ q a).natAbs →
        (∀ j : Fin a.length, rotProj q p a j = rotProj q p b (j.cast hlen)) →
        (∀ v ∈ a, v < orderOf (2 : ZMod p)) → (∀ v ∈ b, v < orderOf (2 : ZMod p)) →
        a = b) ∧
     orderOf (2 : ZMod 71) = 35 ∧
     (∀ i : Fin 8, ∀ v ∈ test27Row i, v ≤ 5 ∧ v < orderOf (2 : ZMod 71))) ∧
    -- (3) Pillar 3: Exponential-height (M * r ≤ V_q^{1-δ}) divergence (r → ∞ and ℓ → ∞) & odd-q ordered difference
    ((∀ (q : ℕ), Odd q → 3 ≤ q → ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ N : ℕ,
        ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ ell s M : ℕ,
          q ^ ell < 2 ^ s → 1 ≤ M → (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ) →
          ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
          ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) →
          (∀ i < r, |c i| ≤ M) →
          Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
          IsPrimitiveSeq r c → N < redDenom (q : ℤ) (((List.range r).map B).flatten)) ∧
     (∀ (q : ℕ), Odd q → 3 ≤ q → ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ N : ℕ,
        ∃ ell₀ : ℕ, ∀ ell ≥ ell₀, ∀ r s M : ℕ,
          1 < r → q ^ ell < 2 ^ s → 1 ≤ M → (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ) →
          ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
          ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) →
          (∀ i < r, |c i| ≤ M) →
          Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
          IsPrimitiveSeq r c → N < redDenom (q : ℤ) (((List.range r).map B).flatten)) ∧
     (∀ (q r ell s T : ℕ), Odd q → 3 ≤ q → 1 < r → 1 ≤ ell → q ^ ell < 2 ^ s → 1 ≤ T →
        ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s ∧ ∀ v ∈ B i, 1 ≤ v) →
        (∀ i < r, (T : ℤ) ∣ cycQ (q : ℤ) (B i) - cycQ (q : ℤ) (B 0)) →
        Nat.Coprime T (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
        (∃ i < r, ∃ j < r, cycQ (q : ℤ) (B i) ≠ cycQ (q : ℤ) (B j)) →
        ∃ i₁ < r, ∃ i₂ < r,
          (((2 ^ s + q ^ ell : ℕ) : ℤ) * (Nat.lcm T 2 : ℤ)) ≤
            (redDenom (q : ℤ) (((List.range r).map B).flatten) : ℤ) *
              (cycQ (q : ℤ) (B i₂) - cycQ (q : ℤ) (B i₁)))) := by
  refine ⟨collatz_no_divergence_fifteen_way_rosetta_stone,
    ⟨fun _ hq_odd hq_pos _ _ ha hlen hpa hpb _ hp hpDa hpDb hndvd hproj halt hblt =>
      rotProj_prime_word_recovery hq_odd hq_pos ha hlen hpa hpb hp hpDa hpDb hndvd hproj halt hblt,
     test27_order_two_mod_71_and_recovery_mechanism.1,
     test27_order_two_mod_71_and_recovery_mechanism.2.1⟩,
    ⟨fun _ hq_odd hq3 _ hδ0 hδ1 N =>
      exponential_height_unconditional_divergence_r hq_odd hq3 hδ0 hδ1 N,
     fun _ hq_odd hq3 _ hδ0 hδ1 N =>
      exponential_height_unconditional_divergence_ell hq_odd hq3 hδ0 hδ1 N,
     ?_⟩⟩
  intro q r ell s T hq_odd hq3 hr hell hVU hT_pos B hB hmod hT_cop hnonconst
  set a := ((List.range r).map B).flatten
  have ha_len : a.length = r * ell := flatten_range_length_42b B ell (fun i => (hB i).1) r
  have ha_sum : a.sum = r * s := flatten_range_sum_42b B s (fun i => (hB i).2.1) r
  have hD_pos : 0 < cycD (q : ℤ) a := by
    unfold cycD; rw [ha_sum, ha_len]
    have h1 : (q : ℤ) ^ (r * ell) < (2 : ℤ) ^ (r * s) := by
      rw [mul_comm r ell, mul_comm r s, pow_mul (q : ℤ), pow_mul (2 : ℤ)]
      exact_mod_cast Nat.pow_lt_pow_left hVU (by omega)
    linarith
  have hred_pos : 0 < (redDenom (q : ℤ) a : ℤ) := by
    unfold redDenom
    exact_mod_cast Nat.div_pos
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hD_pos.ne') (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hD_pos.ne'))
  have hred_dvd : cycD (q : ℤ) a ∣ (redDenom (q : ℤ) a : ℤ) * cycQ (q : ℤ) a :=
    (redDenom_dvd_iff hD_pos.ne' (redDenom (q : ℤ) a : ℤ)).mp (by simp)
  exact pure_ordered_difference_block_obstruction_odd_q hq_odd hq3 hr hell hVU hT_pos B hB
    hmod hT_cop (redDenom (q : ℤ) a : ℤ) hred_pos hred_dvd hnonconst

end MasterPackage

end Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam

/-! ## Complete EOF Soundness Axiom Audit (Every Public Theorem Strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.collatz_no_divergence_fifteen_way_rosetta_stone
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.wave40_41_audited_global_summary
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.coprime_two_and_q_of_dvd_cycD
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.cycQ_rotate_congruence_gen
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_step_law
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_zero_iff
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_prime_ratio_formula
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_prime_word_recovery
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_equality_iff_prefix_sum_mod_order
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.rotProj_reflection_persistence_law
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.test27_order_two_mod_71_and_recovery_mechanism
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.ordered_block_recursion_exact_gen
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.cyclotomic_resultant_divisibility_odd_q
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.global_odd_multiplier_denom_sandwich
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.exponential_height_denom_lower_bound_odd_q
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.exponential_height_unconditional_divergence_r
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.exponential_height_unconditional_divergence_ell
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.exponential_height_collatz_corridor_divergence
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.pure_ordered_difference_block_obstruction_odd_q
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.pure_ordered_difference_redDenom_odd_q
#print axioms Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam.wave42b_master_package
