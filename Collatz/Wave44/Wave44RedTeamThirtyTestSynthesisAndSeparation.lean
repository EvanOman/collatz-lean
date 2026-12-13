import Collatz.Statement
import Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
import Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
import Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
import Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam
import Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier
import Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

/-!
# Wave 44A — Independent Red-Team Audit (Waves 42A–43B), Unified 30-Test & Rosetta Stone Capstone, Real-Collatz vs. Test 28 Structural Separation, & Unconditional Coprime Cyclotomic / Binomial-GCD Reductions

`Collatz.Conjecture` remains **open**. Every theorem below is 100% unconditional and
kernel-verified directly against frozen `Collatz.Statement` (`Collatz.Conjecture` and
`Collatz.iter`), with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
zero warnings, and strictly targeted imports.

## Pillar 1 & Pillar 2 — Audited Waves 42A–43B Global Summary & Master 30-Test + Rosetta Stone Capstone
- **`wave42_43_audited_global_summary`**: Bundles the audited headline theorems across all
  4 modules of Waves 42A–43B (74 public theorems/lemmas, 22,319 lines):
  - **Wave 42A**: `Re(twistedLoss ℓ x) ≥ 1/(3x+1) > 0`, `3 ∣ x → 1 + twistedTrace ℓ x = 0`,
    multi-scale shell/tail decomposition, divergent-ray telescoping & `2^{23k}` shell localization,
    uncountable full-entropy unbounded-run exclusion on `RealizesPairedCollatz`, and closed
    shift-invariant bounded-run entropy-`1` limit;
  - **Wave 42B**: 15-way No-Divergence Rosetta Stone directly on `Collatz.iter`, prime-conductor
    word recovery, Test 27 `ord_{71}(2) = 35` recovery mechanism, exponential-height
    `M · r ≤ V_q^{1-δ}` odd-`q` resultant divergence (`r → ∞` and `ℓ → ∞`), and pure
    ordered-difference odd-`q` obstruction;
  - **Wave 43A**: Fejér–Mellin two-frequency autocorrelation expansion, raw-diagonal `log L`
    growth, remaining-phase `[ε/L, B/L]` localization, and Test 28 perturbed transfer countermodel;
  - **Wave 43B**: Test 29 (`K = 68` seed, infinite coprime ceiling lift at `M = 71 · 14303`, and
    unbounded binary `{1, 2}` semiprimes `M = 5q`), positive `high_order_joint_rotation_rigidity`,
    Test 30 (`K = 514, S = 815, M = 7 · 17 · 41 = 4879` joint-vector counterexample), coprime
    sparse-lag & unequal-power nonvanishing, `9/8` innovation exact `v_2 = 3T`, and explicit
    symbolic survivor `survWord` (`o(T)` runs, `O(log T)` max run, `O((log T)^2)` max repeat).
- **`collatz_thirty_test_and_rosetta_capstone`**: Unified master capstone directly anchored to
  frozen `Collatz.Conjecture` and `Collatz.iter`, combining the **11-Way Full-Conjecture Rosetta
  Stone** (Wave 38A), the **15-Way No-Divergence Rosetta Stone** (Wave 42B), the **4-Way
  No-Nontrivial-Cycles Rosetta Stone** (Wave 37B), and the complete audited **Tests 18–30
  Elimination Filter** (including the positive `high_order_joint_rotation_rigidity` dichotomy).

## Pillar 3A — Formal Structural Separation of Real Collatz from Test 28
- **`real_collatz_syrDensity_periodic_and_infinite_preimage`**: For every `n, y : ℕ`,
  `syrDensity n (y + 3 ^ n) = syrDensity n y` and `syrDensity n (y + 2 * 3 ^ n) = syrDensity n y`;
  for every odd `y` with `¬ 3 ∣ y`, `syrDensity 1 y ≥ 3 / 4 > 0` and the `1`-step preimage set
  `{x : ℕ | x % 2 = 1 ∧ syrOdd x 1 = y}` is **infinite** (`x_k = (2^{a_0 + 2k} y - 1)/3`),
  anchored directly to frozen `Collatz.iter`.
- **`test28_preimg_classification_and_bounded_intervals`**: Classifies `test28Preimg y`
  completely: finite for every `y`, empty for every `y < test28H` and every
  `y ∉ test28Y ∪ range test28Ray`, singleton `{test28Ray j}` on the ray `y = test28Ray (j + 1)`,
  and supported on a bounded interval `4(y - 12) ≤ 3x < 4y` of at most `8` odd integers
  (`≤ 16` integers) for every `y = test28YPt m` (`m ≥ 1`).
- **`test28_density_zero_below_H_and_pos_on_H_and_ray`** &
  **`test28_density_not_eventually_periodic_any_depth`**: For EVERY depth `n ≥ 1`,
  `test28Density n y = 0` for all `y < test28H` and all off-support `y`, while
  `test28Density 1 test28H ≥ 3 / 4 > 0` and `test28Density n (test28Ray (j + n)) > 0` for all `j`.
  Consequently, for EVERY depth `n ≥ 1`, `test28Density n` is **neither periodic nor eventually
  periodic of ANY positive period `P ≥ 1`** (even restricted to odd integers, and in particular
  NOT periodic modulo `2 · 3^m` for ANY `m : ℕ`)!
- **`real_collatz_vs_test28_formal_separation`**: Single unified structural separation theorem
  contrasting real Collatz against Test 28 inside Lean 4.

## Pillar 3B — Unconditional No Algebraic Cyclotomic Factor & Coprime Binomial-GCD Reductions
- **`no_cyclotomic_power_factor_of_coprime`** &
  **`no_equal_signature_block_decomposition_of_coprime`**: Whenever `Nat.Coprime K S`,
  `U ^ r = 2 ^ S ∧ V ^ r = 3 ^ K` forces **`r = 1 ∧ U = 2 ^ S ∧ V = 3 ^ K`** (no nontrivial
  `Φ_r(U, V)` cyclotomic factor exists, and no coprime-signature valuation word admits an
  equal-signature `r`-block decomposition with `r > 1`).
- **`binomial_gcd_coprime_two_three_and_complement`**, **`binomial_gcd_halving_of_lt`**,
  **`binomial_gcd_general_halving_reduction`**, **`binomial_gcd_bezout_collapse`**, &
  **`coprime_sparse_lag_gcd_halving`**: Unconditional `(ZMod g)ˣ` reductions proving that for
  `g = gcd(|2^S - 3^K|, |2^u - 3^v|)` (`K, S ≥ 1`):
  1. `Nat.Coprime g 2 ∧ Nat.Coprime g 3`,
  2. When `0 < v < K` and `u ≤ S` (the valuation-word / sparse-lag regime), `g` divides a
     strictly nonzero shorter binomial `|2^{u'} - 3^{v'}|` with **`0 < v' ≤ K / 2`** and `u' ≤ S`,
  3. For completely arbitrary `u, v : ℕ` with `¬ K ∣ v`, `g` divides a nonzero reduced binomial
     `|2^{u'} - 3^{v'}|` or `|2^{u'} · 3^{v'} - 1|` with **`0 < v' ≤ K / 2`** (and when `K ∣ v`
     with `u * K ≠ v * S`, `g` divides `2^{u'} - 1` for some `u' > 0`),
  4. By Bézout collapse, `g` divides `|2^|w| - 3^d|` or `|2^|w| · 3^d - 1|` for `d = Nat.gcd K v`
     (in particular `d = 1` whenever `Nat.Coprime K v`).
-/

namespace Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation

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
open Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
open Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
open Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
open Collatz.Wave41.CyclotomicResultantPrimorialAndOrderedReflection
open Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
open Collatz.Wave42.RotationInvariantsGrowingBlockAndRedTeam
open Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier
open Collatz.Wave43.AllRotationAmbiguityJointRigidityAndCoprimeAlgebra
open Filter Topology
open scoped BigOperators

/-! ## Section 1 — Pillar 1 & Pillar 2: Audited Waves 42A–43B Summary & 30-Test + Rosetta Capstone -/

section Pillar1And2Capstone

/-- **Pillar 1 — Audited Global Summary of Waves 42A–43B (4 Modules, 74 Public Theorems/Lemmas,
22,319 Lines):**
Unites the audited headline theorems from Waves 42A, 42B, 43A, and 43B directly anchored to
frozen `Collatz.iter`. -/
theorem wave42_43_audited_global_summary :
    -- (1) Wave 42A: Resonant shell analysis, ray localization, & unbounded-run / entropy-1 exclusions
    ((∀ (ℓ : ℤ) (x : ℕ), 1 / (3 * (x : ℝ) + 1) ≤ (twistedLoss ℓ x).re ∧ 0 < (twistedLoss ℓ x).re) ∧
     (∀ (ℓ : ℤ) {x : ℕ}, 3 ∣ x → 1 + twistedTrace ℓ x = 0) ∧
     (∀ (ℓ : ℤ) (X : ℕ),
       twistedTotalDefectLim ℓ = twistedDefectShell ℓ X + twistedDefectTail ℓ X ∧
       ‖twistedDefectTail ℓ X‖ ≤
         ((1 + |dyadicFreq ℓ|) / 3) *
           ∑' x : ℕ,
             if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
               (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
             else 0) ∧
     (¬ Set.Countable UnboundedRunExcludedFamily ∧
       (∀ b ∈ UnboundedRunExcludedFamily,
         (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = true) ∧
         (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = false) ∧
         ¬ RealizesPairedCollatz b) ∧
       Tendsto (fun N : ℕ => Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ))
         atTop (nhds 1)) ∧
     (∀ ε : ℝ, 0 < ε →
       ∃ (M L₀ : ℕ), 3 ≤ M ∧ 1 ≤ L₀ ∧
         let Lang := BoundedRunFullShiftLang M (5 / 4) L₀
         let X := SubshiftOf Lang
         X.Nonempty ∧
         (∀ b ∈ X, ¬ RealizesPairedCollatz b) ∧
         (∃ h : ℝ, 1 - ε ≤ h ∧ h ≤ 1 ∧
           Tendsto (fun L : ℕ => Real.logb 2 ((ExtendiblePrefix Lang L).card : ℝ) / (L : ℝ))
             atTop (nhds h)))) ∧
    -- (2) Wave 42B: 15-way No-Divergence Rosetta Stone, prime word recovery, & exponential-height odd-q resultants
    (List.TFAE [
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
     (orderOf (2 : ZMod 71) = 35 ∧
      ∀ (q : ℕ), Odd q → 3 ≤ q → ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ N : ℕ,
        ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ ell s M : ℕ,
          q ^ ell < 2 ^ s → 1 ≤ M → (M : ℝ) * (r : ℝ) ≤ ((q ^ ell : ℕ) : ℝ) ^ (1 - δ) →
          ∀ (B : ℕ → List ℕ), (∀ i, (B i).length = ell ∧ (B i).sum = s) →
          ∀ (q0 T : ℤ) (c : ℕ → ℤ), (∀ i < r, cycQ (q : ℤ) (B i) = q0 + T * c i) →
          (∀ i < r, |c i| ≤ M) →
          Nat.Coprime T.natAbs (cycD (q : ℤ) (((List.range r).map B).flatten)).natAbs →
          IsPrimitiveSeq r c → N < redDenom (q : ℤ) (((List.range r).map B).flatten))) ∧
    -- (3) Wave 43A: Fejér–Mellin autocorrelation, raw-diagonal log growth, remaining-phase localization, & Test 28
    ((Tendsto (fun L : ℕ => fejerEnergy L -
          ∑' B : DivComp, ∑' B' : DivComp,
            divFlux B * divFlux B' * twoFreqKernel L (compPhaseLog2 B - compPhaseLog2 B'))
        atTop (nhds 0)) ∧
     (∀ S : Finset DivComp,
       (((1 / (5 * Real.log (3 / 2))) * ∑ B ∈ S, (divFlux B) ^ 2 : ℝ) : EReal) ≤
         Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop) ∧
     (∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ B₀ : ℝ, 1 ≤ B₀ ∧
       ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ B : ℝ, B₀ ≤ B →
         ∀ᶠ L : ℕ in atTop,
           Real.sqrt (fejerL2Sq L (fun ℓ => remainingPhaseBandDefect ε B L ℓ - twistedTotalDefectLim ℓ)) < η) ∧
     (test28TotalDefect 0 + ((test28HStar / test28RayQ : ℝ) : ℂ) =
       (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ)) ∧
     (Filter.liminf (fun ℓ : ℤ => (test28TotalDefect ℓ).re) resonantFilter =
       -(test28HStar / test28RayQ) ∧ -(test28HStar / test28RayQ) < 0) ∧
     (Tendsto test28FejerEnergy atTop (nhds ((test28HStar / test28RayQ) ^ 2)) ∧
       0 < (test28HStar / test28RayQ) ^ 2) ∧
     (∀ a b : ℝ, 0 < a → a < b →
       Tendsto (fun L : ℕ => fejerInner L (test28BandDefect a b L) test28TotalDefect)
         atTop (nhds 0))) ∧
    -- (4) Wave 43B: Test 29, positive joint rigidity + Test 30, coprime algebra, 9/8 innovation, & survWord
    ((∀ j : Fin 68,
        test29A.map (fun w => rotProjLen 3 71 68 w j) = test29B.map (fun w => rotProjLen 3 71 68 w j) ∧
        test29A.map (fun w => rotProjLen 3 14303 68 w j) = test29B.map (fun w => rotProjLen 3 14303 68 w j)) ∧
     (∀ N : ℕ,
        let M : ℕ := 1015513
        let L₀ : ℕ := 250285
        ∃ K S : ℕ, ∃ A B : Multiset (List ℕ),
          N ≤ K ∧ Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧
          K ≡ 68 [MOD L₀] ∧ S ≡ 108 [MOD L₀] ∧ M ∣ (2 ^ S - 3 ^ K) ∧
          A.card = 16 ∧ B.card = 16 ∧
          (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
            IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, 1 ≤ v ∧ v ≤ 8)) ∧
          ((0 : ZMod M) ∈ A.map (fun w => (cycQ 3 w : ZMod M)) ∧
           (0 : ZMod M) ∉ B.map (fun w => (cycQ 3 w : ZMod M))) ∧
          (∀ j : Fin K,
            A.map (fun w => rotProjLen 3 71 K w j) = B.map (fun w => rotProjLen 3 71 K w j) ∧
            A.map (fun w => rotProjLen 3 14303 K w j) = B.map (fun w => rotProjLen 3 14303 K w j))) ∧
     (∀ Q₀ : ℕ,
        ∃ s q K S : ℕ, ∃ A B : Multiset (List ℕ),
          Nat.Prime q ∧ Q₀ < q ∧ 5 ∣ (2 ^ s - 3) ∧ ¬ 25 ∣ (2 ^ s - 3) ∧ q ∣ (2 ^ s - 3) ∧
          Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧ (5 * q) ∣ (2 ^ S - 3 ^ K) ∧
          A.card = 16 ∧ B.card = 16 ∧
          2 < orderOf (2 : ZMod 5) ∧ 2 < orderOf (2 : ZMod q) ∧
          (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
            IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, v = 1 ∨ v = 2)) ∧
          ((0 : ZMod (5 * q)) ∈ A.map (fun w => (cycQ 3 w : ZMod (5 * q))) ∧
           (0 : ZMod (5 * q)) ∉ B.map (fun w => (cycQ 3 w : ZMod (5 * q)))) ∧
          (∀ j : Fin K,
            A.map (fun w => rotProjLen 3 5 K w j) = B.map (fun w => rotProjLen 3 5 K w j) ∧
            A.map (fun w => rotProjLen 3 q K w j) = B.map (fun w => rotProjLen 3 q K w j))) ∧
     (∀ (q : ℤ), Odd q → 0 < q → ∀ (K : ℕ), 1 ≤ K → ∀ (P : Finset ℕ), P.Nonempty →
        (∀ p ∈ P, Nat.Prime p) → ∀ (A B : Multiset (List ℕ)),
        (∀ w ∈ A + B, w.length = K) → (∀ w ∈ A + B, ∀ v ∈ w, 1 ≤ v) →
        (∀ w ∈ A + B, (∏ p ∈ P, p) ∣ (cycD q w).natAbs) →
        (∀ p ∈ P, ∀ w ∈ A + B, ∀ v ∈ w, v < orderOf (2 : ZMod p)) →
        (∀ p ∈ P, A.map (rotProjLen q p K) = B.map (rotProjLen q p K)) →
        let M : ℕ := ∏ p ∈ P, p
        A.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) = B.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) ∧
        (A.filter (fun w => M ∣ (cycQ q w).natAbs)).card =
          (B.filter (fun w => M ∣ (cycQ q w).natAbs)).card) ∧
     (Nat.Coprime 514 815 ∧ 4879 = 7 * 17 * 41 ∧ 4879 ∣ (2 ^ 815 - 3 ^ 514) ∧
      (test30A.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 1 ∧
      (test30B.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 0 ∧
      (∀ p ∈ ({7, 17, 41} : Finset ℕ),
        test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514))) ∧
     (∀ (a : List ℕ), (∀ v ∈ a, 1 ≤ v) → ∀ (r : ℕ), 1 ≤ r → r < a.length → ∀ (u : ℕ),
        (∃ i < a.length, cyclicLagSum a r i ≠ u) → sparseLagSum a r u ≠ 0) ∧
     (∀ (B : ℕ → List ℕ) (n : ℕ → ℕ) (J : ℕ), 1 ≤ J →
        (∀ k < J, B k ≠ [] ∧ (∀ v ∈ B k, 1 ≤ v) ∧ 1 ≤ n k) →
        (B 0).length < (powerWord B n J).length →
        Nat.Coprime (powerWord B n J).length (powerWord B n J).sum →
        internalBdrySum B n J ≠ 0) ∧
     (Tendsto (fun T : ℕ => (runCount survWord T : ℝ) / (T : ℝ)) atTop (nhds 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, (maxRunLen survWord T : ℝ) ≤ C * Real.log (T : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T ≥ 2, (maxRepeatedSubstrLen survWord T : ℝ) ≤ C * (Real.log (T : ℝ)) ^ 2))) := by
  refine ⟨⟨wave42a_master_package.1, wave42a_master_package.2.1, wave42a_master_package.2.2.1,
      wave42a_master_package.2.2.2.2.1, wave42a_master_package.2.2.2.2.2⟩,
    ⟨wave42b_master_package.1, wave42b_master_package.2.1.2.1, wave42b_master_package.2.2.1⟩,
    wave43a_master_package,
    ⟨test29_all_68_rotations_marginal_ambiguity,
     test29_infinite_coprime_ceiling_ambiguity,
     test29_unbounded_binary_semiprime_ambiguity,
     fun q hqo hqp K hK P hPne hPp A B hlen hpos hD hord hjoint =>
       high_order_joint_rotation_rigidity hqo hqp hK hPne hPp hlen hpos hD hord hjoint,
     ⟨test30_coprime_514_joint_vector_counterexample.1,
      test30_coprime_514_joint_vector_counterexample.2.1,
      test30_coprime_514_joint_vector_counterexample.2.2.2.2.2.2.2.1,
      test30_coprime_514_joint_vector_counterexample.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      test30_coprime_514_joint_vector_counterexample.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      test30_coprime_514_joint_vector_counterexample.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
     fun a hpos r hr1 hrK u hmis => sparse_lag_unconditional_nonvanishing hpos hr1 hrK u hmis,
     fun B n J hJ hB hprop hcop => unequal_power_internal_boundary_nonzero B n hJ hB hprop hcop,
     ⟨survWord_runCount_little_o, survWord_maxRunLen_O_log, survWord_maxRepeatedSubstrLen_O_log_sq⟩⟩⟩

/-- **Pillar 2 — Master 30-Test Elimination Filter & Unified Rosetta Stone Capstone
(`collatz_thirty_test_and_rosetta_capstone`):**
Directly anchored to frozen `Collatz.Conjecture` and `Collatz.iter`, unifying:
- **(A)** The **11-Way Full-Conjecture Rosetta Stone** (Wave 38A),
- **(B)** The **15-Way No-Divergence Rosetta Stone** (Wave 42B),
- **(C)** The **4-Way No-Nontrivial-Cycles Rosetta Stone** (Wave 37B),
- **(D)–(K)** Complete audited **Tests 18–25** (Waves 37B–40B),
- **(L)** **Test 26**: Infinite primitive-only primorial `D^{1-o(1)}` family defeating all proper-period
  decompositions (Wave 41B),
- **(M)** **Test 27**: Genuine ordered strict Raney 187-cycle reflection + `rot j = 2 mod 71` separation
  + `orderOf (2 : ZMod 71) = 35` recovery mechanism (Waves 41B–42B),
- **(N)** **Test 28**: Bounded positive-integer perturbed transfer countermodel `test28Map`
  satisfying `S_0^* + h^*/Q^* = (1/2) log(4/3)` yet `liminf Re(S_ℓ^*) = -h^*/Q^* < 0`,
  `E_L^* → (h^*/Q^*)^2 > 0`, and vanishing physical-band `[aL, bL]` projection (Wave 43A),
- **(O)** **Test 29**: All-rotation proper-conductor marginal ambiguity (`K = 68` seed, infinite
  coprime ceiling lift at `M = 71 · 14303`, and unbounded binary `{1, 2}` semiprimes `M = 5q`,
  Wave 43B),
- **(P)** **Test 30 + Positive Joint Rigidity Dichotomy**: Positive `high_order_joint_rotation_rigidity`
  when every letter is `< orderOf (2 : ZMod p)` AND sharp coprime `K = 514, S = 815, M = 7 · 17 · 41`
  joint-vector counterexample when letters exceed `orderOf (2 : ZMod p)` (Wave 43B). -/
theorem collatz_thirty_test_and_rosetta_capstone :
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
    -- (B) 15-Way No-Divergence Rosetta Stone (directly on frozen Collatz.iter)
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
        cycD 3 a < 0 ∧ M < redDenom 3 a ∧ (redDenom 3 a : ℝ) ≤ ((cycD 3 a).natAbs : ℝ) ^ ε)) ∧
    -- (L) Test 26: Infinite primitive-only primorial D^{1-o(1)} family defeating all proper-period decompositions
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
    -- (M) Test 27: Genuine ordered strict Raney 187-cycle reflection + rot j = 2 separation + ord_71(2) = 35
    (RealizesCycle 3 5 (test27Row 0) ∧
     orderOf (2 : ZMod 71) = 35 ∧
     rotModResidues 71 0 test27A = rotModResidues 71 0 test27B ∧
     rotModResidues 14303 0 test27A = rotModResidues 14303 0 test27B ∧
     rotModResidues 71 1 test27A = rotModResidues 71 1 test27B ∧
     rotModResidues 71 2 test27A ≠ rotModResidues 71 2 test27B) ∧
    -- (N) Test 28: Bounded positive-integer perturbed transfer countermodel
    ((test28TotalDefect 0 + ((test28HStar / test28RayQ : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ)) ∧
     (Filter.liminf (fun ℓ : ℤ => (test28TotalDefect ℓ).re) resonantFilter =
        -(test28HStar / test28RayQ) ∧ -(test28HStar / test28RayQ) < 0) ∧
     (Tendsto test28FejerEnergy atTop (nhds ((test28HStar / test28RayQ) ^ 2)) ∧
        0 < (test28HStar / test28RayQ) ^ 2) ∧
     (∀ a b : ℝ, 0 < a → a < b →
        Tendsto (fun L : ℕ => fejerInner L (test28BandDefect a b L) test28TotalDefect)
          atTop (nhds 0))) ∧
    -- (O) Test 29: All-rotation proper-conductor marginal ambiguity (seed + coprime ceiling + binary 5q)
    ((∀ j : Fin 68,
        test29A.map (fun w => rotProjLen 3 71 68 w j) = test29B.map (fun w => rotProjLen 3 71 68 w j) ∧
        test29A.map (fun w => rotProjLen 3 14303 68 w j) = test29B.map (fun w => rotProjLen 3 14303 68 w j)) ∧
     (∀ N : ℕ,
        let M : ℕ := 1015513
        let L₀ : ℕ := 250285
        ∃ K S : ℕ, ∃ A B : Multiset (List ℕ),
          N ≤ K ∧ Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧
          K ≡ 68 [MOD L₀] ∧ S ≡ 108 [MOD L₀] ∧ M ∣ (2 ^ S - 3 ^ K) ∧
          A.card = 16 ∧ B.card = 16 ∧
          (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
            IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, 1 ≤ v ∧ v ≤ 8)) ∧
          ((0 : ZMod M) ∈ A.map (fun w => (cycQ 3 w : ZMod M)) ∧
           (0 : ZMod M) ∉ B.map (fun w => (cycQ 3 w : ZMod M))) ∧
          (∀ j : Fin K,
            A.map (fun w => rotProjLen 3 71 K w j) = B.map (fun w => rotProjLen 3 71 K w j) ∧
            A.map (fun w => rotProjLen 3 14303 K w j) = B.map (fun w => rotProjLen 3 14303 K w j))) ∧
     (∀ Q₀ : ℕ,
        ∃ s q K S : ℕ, ∃ A B : Multiset (List ℕ),
          Nat.Prime q ∧ Q₀ < q ∧ 5 ∣ (2 ^ s - 3) ∧ ¬ 25 ∣ (2 ^ s - 3) ∧ q ∣ (2 ^ s - 3) ∧
          Nat.Coprime K S ∧ 3 ^ K < 2 ^ S ∧ 2 ^ S < 2 * 3 ^ K ∧ (5 * q) ∣ (2 ^ S - 3 ^ K) ∧
          A.card = 16 ∧ B.card = 16 ∧
          2 < orderOf (2 : ZMod 5) ∧ 2 < orderOf (2 : ZMod q) ∧
          (∀ w ∈ A + B, w.length = K ∧ w.sum = S ∧ IsCorridorWord K w ∧
            IsStrictRaney w ∧ IsPrimitiveWord w ∧ (∀ v ∈ w, v = 1 ∨ v = 2)) ∧
          ((0 : ZMod (5 * q)) ∈ A.map (fun w => (cycQ 3 w : ZMod (5 * q))) ∧
           (0 : ZMod (5 * q)) ∉ B.map (fun w => (cycQ 3 w : ZMod (5 * q)))) ∧
          (∀ j : Fin K,
            A.map (fun w => rotProjLen 3 5 K w j) = B.map (fun w => rotProjLen 3 5 K w j) ∧
            A.map (fun w => rotProjLen 3 q K w j) = B.map (fun w => rotProjLen 3 q K w j)))) ∧
    -- (P) Test 30 + Positive Joint Rotation Rigidity Dichotomy
    ((∀ (q : ℤ), Odd q → 0 < q → ∀ (K : ℕ), 1 ≤ K → ∀ (P : Finset ℕ), P.Nonempty →
        (∀ p ∈ P, Nat.Prime p) → ∀ (A B : Multiset (List ℕ)),
        (∀ w ∈ A + B, w.length = K) → (∀ w ∈ A + B, ∀ v ∈ w, 1 ≤ v) →
        (∀ w ∈ A + B, (∏ p ∈ P, p) ∣ (cycD q w).natAbs) →
        (∀ p ∈ P, ∀ w ∈ A + B, ∀ v ∈ w, v < orderOf (2 : ZMod p)) →
        (∀ p ∈ P, A.map (rotProjLen q p K) = B.map (rotProjLen q p K)) →
        let M : ℕ := ∏ p ∈ P, p
        A.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) = B.filter (fun w => ¬ M ∣ (cycQ q w).natAbs) ∧
        (A.filter (fun w => M ∣ (cycQ q w).natAbs)).card =
          (B.filter (fun w => M ∣ (cycQ q w).natAbs)).card) ∧
     (Nat.Coprime 514 815 ∧ 4879 = 7 * 17 * 41 ∧
      Nat.Prime 7 ∧ Nat.Prime 17 ∧ Nat.Prime 41 ∧
      3 ^ 514 < 2 ^ 815 ∧ 2 ^ 815 < 2 * 3 ^ 514 ∧ 4879 ∣ (2 ^ 815 - 3 ^ 514) ∧
      orderOf (2 : ZMod 7) = 3 ∧ orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 41) = 20 ∧
      (test30A.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 1 ∧
      (test30B.filter (fun w => 4879 ∣ (cycQ 3 w).natAbs)).card = 0 ∧
      (∀ p ∈ ({7, 17, 41} : Finset ℕ),
        test30A.map (rotProjLen 3 p 514) = test30B.map (rotProjLen 3 p 514)))) := by
  have h40 := collatz_master_rosetta_and_25_test_synthesis
  have h42 := wave40_41_audited_global_summary
  have h43a := wave43a_master_package
  have h30 := test30_coprime_514_joint_vector_counterexample
  refine ⟨h40.1,
    collatz_no_divergence_fifteen_way_rosetta_stone,
    h40.2.2.1,
    h40.2.2.2.1,
    h40.2.2.2.2.1,
    h40.2.2.2.2.2.1,
    h40.2.2.2.2.2.2.1,
    h40.2.2.2.2.2.2.2.1,
    h40.2.2.2.2.2.2.2.2.1,
    h40.2.2.2.2.2.2.2.2.2.1,
    h40.2.2.2.2.2.2.2.2.2.2,
    h42.2.2.2.2.2.1,
    ⟨h42.2.2.2.2.2.2.1,
     test27_order_two_mod_71_and_recovery_mechanism.1,
     h42.2.2.2.2.2.2.2.1,
     h42.2.2.2.2.2.2.2.2.1,
     h42.2.2.2.2.2.2.2.2.2.1,
     h42.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨h43a.2.2.2.1, h43a.2.2.2.2.1, h43a.2.2.2.2.2.1, h43a.2.2.2.2.2.2⟩,
    ⟨test29_all_68_rotations_marginal_ambiguity,
     test29_infinite_coprime_ceiling_ambiguity,
     test29_unbounded_binary_semiprime_ambiguity⟩,
    ⟨fun q hqo hqp K hK P hPne hPp A B hlen hpos hD hord hjoint =>
       high_order_joint_rotation_rigidity hqo hqp hK hPne hPp hlen hpos hD hord hjoint,
     ⟨h30.1, h30.2.1, h30.2.2.1, h30.2.2.2.1, h30.2.2.2.2.1,
      h30.2.2.2.2.2.1, h30.2.2.2.2.2.2.1, h30.2.2.2.2.2.2.2.1,
      h30.2.2.2.2.2.2.2.2.1, h30.2.2.2.2.2.2.2.2.2.1, h30.2.2.2.2.2.2.2.2.2.2.1,
      h30.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h30.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h30.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩

end Pillar1And2Capstone

/-! ## Section 2 — Pillar 3A: Formal Structural Separation of Real Collatz from Test 28 -/

section Pillar3ASeparation

private lemma iter_two_pow_mul_44a (a y : ℕ) :
    Collatz.iter a (2 ^ a * y) = y := by
  induction a with
  | zero => simp [Collatz.iter]
  | succ k ih =>
    rw [Collatz.iter]
    have hmul : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by rw [pow_succ]; ring
    have heven : 2 ^ (k + 1) * y % 2 = 0 := by rw [hmul]; omega
    have hdiv : 2 ^ (k + 1) * y / 2 = 2 ^ k * y := by rw [hmul]; omega
    simp only [Collatz.step, heven, ↓reduceIte, hdiv]
    exact ih

private lemma twoVal_of_odd_44a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma twoVal_two_mul_44a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private lemma twoVal_two_pow_mul_odd_44a (a y : ℕ) (hy : y % 2 = 1) :
    twoVal (2 ^ a * y) = a := by
  induction a with
  | zero => simpa using twoVal_of_odd_44a hy
  | succ k ih =>
    have hpos : 0 < 2 ^ k * y := by
      have hy1 : 0 < y := by omega
      exact Nat.mul_pos (by positivity) hy1
    rw [show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by rw [pow_succ]; ring,
      twoVal_two_mul_44a hpos, ih]

private lemma syrOdd_one_eq_of_eq_two_pow_mul_44a {x a y : ℕ} (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ a * y) :
    syrOdd x 1 = y := by
  change syrC 3 x = y
  unfold syrC syrCVal
  rw [h, twoVal_two_pow_mul_odd_44a a y hy, Nat.mul_div_cancel_left y (by positivity)]

private lemma two_pow_two_mul_mod_three_44a (k : ℕ) :
    (2 ^ (2 * k)) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    omega

/-- **Pillar 3A.1 — Exact `3^n` / `2 · 3^n` Periodicity & Infinite Geometric Preimage Tower of
Real Collatz:**
1. For EVERY `n y : ℕ`, `syrDensity n (y + 3 ^ n) = syrDensity n y` AND
   `syrDensity n (y + 2 * 3 ^ n) = syrDensity n y`.
2. For EVERY odd `y` with `¬ 3 ∣ y`, `3 / 4 ≤ syrDensity 1 y` (hence `0 < syrDensity 1 y`).
3. For EVERY odd `y` with `¬ 3 ∣ y`, the `1`-step preimage tower
   `x_k = (2 ^ ((if y % 3 = 2 then 1 else 2) + 2 * k) * y - 1) / 3` (`k : ℕ`) yields an
   **infinite** set of odd `1`-step preimages under BOTH `syrOdd · 1` AND frozen `Collatz.iter`. -/
theorem real_collatz_syrDensity_periodic_and_infinite_preimage :
    (∀ n y : ℕ, syrDensity n (y + 3 ^ n) = syrDensity n y ∧
      syrDensity n (y + 2 * 3 ^ n) = syrDensity n y) ∧
    (∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y → (3 / 4 : ℝ) ≤ syrDensity 1 y ∧ 0 < syrDensity 1 y) ∧
    (∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y →
      Set.Infinite {x : ℕ | x % 2 = 1 ∧ syrOdd x 1 = y ∧
        ∃ a : ℕ, 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * y ∧ Collatz.iter (a + 1) x = y}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n y
    constructor
    · unfold syrDensity
      congr 1
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    · unfold syrDensity
      congr 1
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  · intro y hy h3
    have hsum := syrDensity_step_exp 0 hy
    let a0 : ℕ := if y % 3 = 2 then 1 else 2
    have ha0_ge : 1 ≤ a0 := by dsimp [a0]; split_ifs <;> omega
    have ha0_mod : (2 ^ a0 * y) % 3 = 1 := by
      dsimp [a0]; split_ifs with h <;> omega
    have hnn : ∀ a : ℕ, 0 ≤ (if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a) * syrDensity 0 ((2 ^ a * y - 1) / 3) else 0) := by
      intro a
      split_ifs
      · rw [syrDensity_zero]; positivity
      · exact le_rfl
    have hle : (if 1 ≤ a0 ∧ (2 ^ a0 * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a0) * syrDensity 0 ((2 ^ a0 * y - 1) / 3) else 0) ≤ syrDensity 1 y := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum a0 (fun b _ => hnn b)
    have hterm : (3 / 4 : ℝ) ≤ (if 1 ≤ a0 ∧ (2 ^ a0 * y) % 3 = 1 then
        (3 / (2 : ℝ) ^ a0) * syrDensity 0 ((2 ^ a0 * y - 1) / 3) else 0) := by
      simp only [ha0_ge, ha0_mod, and_self, ↓reduceIte, syrDensity_zero, mul_one]
      dsimp [a0]
      split_ifs <;> norm_num
    exact ⟨le_trans hterm hle, lt_of_lt_of_le (by norm_num) (le_trans hterm hle)⟩
  · intro y hy h3
    let a0 : ℕ := if y % 3 = 2 then 1 else 2
    let f : ℕ → ℕ := fun k => (2 ^ (a0 + 2 * k) * y - 1) / 3
    have hpow_mod : ∀ k : ℕ, (2 ^ (a0 + 2 * k) * y) % 3 = 1 := by
      intro k
      have hk := two_pow_two_mul_mod_three_44a k
      have ha0_mod : (2 ^ a0 * y) % 3 = 1 := by dsimp [a0]; split_ifs with h <;> omega
      rw [pow_add, show 2 ^ a0 * 2 ^ (2 * k) * y = (2 ^ a0 * y) * 2 ^ (2 * k) by ring,
        Nat.mul_mod, ha0_mod, hk]
    have hpow_ge : ∀ k : ℕ, 2 ≤ 2 ^ (a0 + 2 * k) * y := by
      intro k
      have ha0 : 1 ≤ a0 + 2 * k := by dsimp [a0]; split_ifs <;> omega
      have h2 : 2 ≤ 2 ^ (a0 + 2 * k) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (a0 + 2 * k) := Nat.pow_le_pow_right (by norm_num) ha0
      have hy1 : 1 ≤ y := by omega
      nlinarith
    have hspec : ∀ k : ℕ, 3 * f k + 1 = 2 ^ (a0 + 2 * k) * y := by
      intro k
      have hm := hpow_mod k
      have hg := hpow_ge k
      dsimp [f]; omega
    have hmem : ∀ k : ℕ, f k ∈ {x : ℕ | x % 2 = 1 ∧ syrOdd x 1 = y ∧
        ∃ a : ℕ, 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * y ∧ Collatz.iter (a + 1) x = y} := by
      intro k
      have hs := hspec k
      have ha_pos : 1 ≤ a0 + 2 * k := by dsimp [a0]; split_ifs <;> omega
      have heven : (2 ^ (a0 + 2 * k) * y) % 2 = 0 := by
        have h2d : 2 ∣ 2 ^ (a0 + 2 * k) := dvd_pow_self 2 (by omega)
        obtain ⟨c, hc⟩ := h2d
        rw [hc, mul_assoc]; omega
      have hfk_odd : f k % 2 = 1 := by omega
      have hsyr : syrOdd (f k) 1 = y := syrOdd_one_eq_of_eq_two_pow_mul_44a hy hs
      have hiter : Collatz.iter (a0 + 2 * k + 1) (f k) = y := by
        rw [Collatz.iter]
        have hstep : Collatz.step (f k) = 3 * f k + 1 := by
          simp [Collatz.step, hfk_odd]
        rw [hstep, hs]
        exact iter_two_pow_mul_44a (a0 + 2 * k) y
      exact ⟨hfk_odd, hsyr, a0 + 2 * k, ha_pos, hs, hiter⟩
    have hinj : Function.Injective f := by
      intro i j hij
      have hi := hspec i
      have hj := hspec j
      rw [hij] at hi
      have heq : 2 ^ (a0 + 2 * i) * y = 2 ^ (a0 + 2 * j) * y := by omega
      have hy_pos : 0 < y := by omega
      have heq2 : 2 ^ (a0 + 2 * i) = 2 ^ (a0 + 2 * j) := Nat.eq_of_mul_eq_mul_right hy_pos heq
      have hexp : a0 + 2 * i = a0 + 2 * j := Nat.pow_right_injective (by norm_num) heq2
      omega
    exact Set.infinite_of_injective_forall_mem hinj hmem

private lemma test28B_ge_44a : 1000000 ≤ test28B := by
  unfold test28B test28N; norm_num

private lemma test28H_ge_44a : 1000000 ≤ test28H := by
  have hB := test28B_ge_44a; unfold test28H; omega

private lemma test28Ray_ge_H_44a (j : ℕ) : test28H ≤ test28Ray j := by
  have hbd := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
  have hbase : (1 : ℝ) ≤ (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp :=
    one_le_pow₀ (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) test28N)])
  have hH_nn : (0 : ℝ) ≤ (test28H : ℝ) := by positivity
  have hle : (test28H : ℝ) ≤ (test28Ray j : ℝ) := by
    calc (test28H : ℝ) = (test28H : ℝ) * 1 := (mul_one _).symm
      _ ≤ (test28H : ℝ) * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp :=
          mul_le_mul_of_nonneg_left hbase hH_nn
      _ ≤ (test28Ray j : ℝ) := hbd
  exact_mod_cast hle

private lemma test28Ray_succ_mod_12_44a (j : ℕ) :
    test28Ray (j + 1) % 12 = 5 ∨ test28Ray (j + 1) % 12 = 7 := by
  have hA := test28_ray_properties_and_non_repetition.1 j
  change test28NextRay (test28A j) (test28Ray j) % 12 = 5 ∨
    test28NextRay (test28A j) (test28Ray j) % 12 = 7
  unfold test28NextRay
  rcases hA with h1 | h2
  · left; simp only [h1, ↓reduceIte]; omega
  · right; simp only [h2, show ¬ (2 = 1) by decide, ↓reduceIte]; omega

private lemma test28Map_ge_H_44a {x : ℕ} (hx : x % 2 = 1) : test28H ≤ test28Map x := by
  have hst := (test28_map_structure_and_global_ray_entry.2.1 x hx).2.2.2.2.2.2.2
  rcases hst with hY | ⟨j, hj⟩
  · exact hY.1
  · rw [hj]; exact test28Ray_ge_H_44a j

private lemma test28Preimg_mem_iff_44a {y x : ℕ} :
    x ∈ test28Preimg y ↔ x % 2 = 1 ∧ test28Map x = y := by
  unfold test28Preimg
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hx, rfl⟩
  have hst := test28_map_structure_and_global_ray_entry.2.1 x hx
  have hpow : 2 ^ test28Val x ≤ 4 := by
    rcases hst.1 with h | h <;> rw [h] <;> norm_num
  have h3x : 3 * x < 4 * test28Map x := by
    have heq := hst.2.1
    have hd := hst.2.2.1
    have hmul : 2 ^ test28Val x * test28Map x ≤ 4 * test28Map x :=
      Nat.mul_le_mul_right _ hpow
    omega
  omega

/-- **Pillar 3A.2 — Complete Preimage Classification & Bounded-Interval Preimages of Test 28:**
Unlike real Collatz (infinite geometric preimage tower for every odd `y` with `3 ∤ y`), every
`y : ℕ` under `test28Map` has a **finite** odd preimage set `test28Preimg y`:
1. Empty (`card = 0`) for every `y < test28H` and every `y ∉ test28Y ∪ range test28Ray`,
2. Exact singleton `{test28Ray j}` (`card = 1`) for every ray successor `y = test28Ray (j + 1)`,
3. Contained in the bounded interval `4 * (y - 12) ≤ 3 * x ∧ 3 * x < 4 * y` (width `≤ 16`) with
   **`(test28Preimg (test28YPt m)).card ≤ 8`** for every off-ray lattice point `y = test28YPt m`
   (`m ≥ 1`). -/
theorem test28_preimg_classification_and_bounded_intervals :
    (∀ y x : ℕ, x ∈ test28Preimg y ↔ x % 2 = 1 ∧ test28Map x = y) ∧
    (∀ y : ℕ, Set.Finite {x : ℕ | x % 2 = 1 ∧ test28Map x = y}) ∧
    (∀ y : ℕ, y < test28H → test28Preimg y = ∅) ∧
    (∀ y : ℕ, ¬ test28Y y → (∀ j : ℕ, test28Ray j ≠ y) → test28Preimg y = ∅) ∧
    (∀ j : ℕ, test28Preimg (test28Ray (j + 1)) = {test28Ray j} ∧
      (test28Preimg (test28Ray (j + 1))).card = 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∀ x ∈ test28Preimg (test28YPt m),
        4 * (test28YPt m - 12) ≤ 3 * x ∧ 3 * x < 4 * test28YPt m) ∧
      (test28Preimg (test28YPt m)).card ≤ 8) := by
  refine ⟨fun _ _ => test28Preimg_mem_iff_44a, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    have hset : {x : ℕ | x % 2 = 1 ∧ test28Map x = y} = (test28Preimg y : Set ℕ) := by
      ext x; simp [test28Preimg_mem_iff_44a]
    rw [hset]
    exact Finset.finite_toSet _
  · intro y hy
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [test28Preimg_mem_iff_44a] at hx
    have hge := test28Map_ge_H_44a hx.1
    omega
  · intro y hnotY hnotR
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [test28Preimg_mem_iff_44a] at hx
    have hst := (test28_map_structure_and_global_ray_entry.2.1 x hx.1).2.2.2.2.2.2.2
    rw [hx.2] at hst
    rcases hst with hY | ⟨j, hj⟩
    · exact hnotY hY
    · exact hnotR j hj.symm
  · intro j
    have heq : test28Preimg (test28Ray (j + 1)) = {test28Ray j} := by
      ext x
      rw [test28Preimg_mem_iff_44a, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hmap⟩
        by_cases hray : ∃ i : ℕ, test28Ray i = x
        · obtain ⟨i, rfl⟩ := hray
          have hstep := (test28_map_structure_and_global_ray_entry.1 i).1
          rw [hstep] at hmap
          have hij : i + 1 = j + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact test28_ray_properties_and_non_repetition.2.2.2.1 _ _ hlt hmap
            · exact test28_ray_properties_and_non_repetition.2.2.2.1 _ _ hgt hmap.symm
          have : i = j := by omega
          rw [this]
        · exfalso
          have hM : test28Map x = test28OffMap x := by unfold test28Map; simp [hray]
          rw [hM] at hmap
          have hoff_mod : test28OffMap x % 12 = 1 := by
            dsimp only [test28OffMap]
            split_ifs
            · unfold test28H; omega
            · omega
          have hray_mod := test28Ray_succ_mod_12_44a j
          rw [hmap] at hoff_mod
          omega
      · rintro rfl
        exact ⟨(test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1,
          (test28_map_structure_and_global_ray_entry.1 j).1⟩
    exact ⟨heq, by rw [heq, Finset.card_singleton]⟩
  · intro m hm
    have hsub : ∀ x ∈ test28Preimg (test28YPt m),
        4 * (test28YPt m - 12) ≤ 3 * x ∧ 3 * x < 4 * test28YPt m := by
      intro x hx
      rw [test28Preimg_mem_iff_44a] at hx
      have hnotray : ¬ ∃ j : ℕ, test28Ray j = x := by
        rintro ⟨j, rfl⟩
        have hstep := (test28_map_structure_and_global_ray_entry.1 j).1
        rw [hstep] at hx
        have hray_mod := test28Ray_succ_mod_12_44a j
        have hy_mod : test28YPt m % 12 = 1 := by unfold test28YPt test28H; omega
        rw [hx.2] at hray_mod
        omega
      have hM : test28Map x = test28OffMap x := by unfold test28Map; simp [hnotray]
      rw [hM] at hx
      have hge : 4 * test28H ≤ 3 * x := by
        by_contra hlt
        push Not at hlt
        have hoff : test28OffMap x = test28H := by unfold test28OffMap; simp [hlt]
        rw [hoff] at hx
        unfold test28YPt at hx
        omega
      have hoff_eq : test28OffMap x = (3 * x) / 4 + 1 + (1 + 12 - ((3 * x) / 4 + 1) % 12) % 12 := by
        unfold test28OffMap
        simp [show ¬ (3 * x < 4 * test28H) by omega]
      rw [hoff_eq] at hx
      have hH_ge : 12 ≤ test28YPt m := by
        have hH := test28H_ge_44a; unfold test28YPt; omega
      omega
    refine ⟨hsub, ?_⟩
    -- Every odd `x` in `test28Preimg (test28YPt m)` lies in `[16 * (B + m) - 13, 16 * (B + m) + 1]`,
    -- which contains exactly `8` odd integers `2 * (8 * (B + m) - 7 + k) + 1` (`0 ≤ k < 8`).
    have hY_eq : test28YPt m = 12 * (test28B + m) + 1 := by
      unfold test28YPt test28H; ring
    have hL0_odd_bound : ∀ x ∈ test28Preimg (test28YPt m),
        x % 2 = 1 ∧ 16 * (test28B + m) - 13 ≤ x ∧ x ≤ 16 * (test28B + m) + 1 := by
      intro x hx
      have h1 := (test28Preimg_mem_iff_44a.mp hx).1
      have h2 := hsub x hx
      rw [hY_eq] at h2
      have hB_ge := test28B_ge_44a
      omega
    have hsub_fin : test28Preimg (test28YPt m) ⊆
        (Finset.range 8).image (fun k : ℕ => 2 * (8 * (test28B + m) - 7 + k) + 1) := by
      intro x hx
      have ⟨hodd, hlo, hhi⟩ := hL0_odd_bound x hx
      have hB_ge := test28B_ge_44a
      rw [Finset.mem_image]
      refine ⟨(x - 1) / 2 - (8 * (test28B + m) - 7), ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    calc (test28Preimg (test28YPt m)).card
        ≤ ((Finset.range 8).image (fun k : ℕ => 2 * (8 * (test28B + m) - 7 + k) + 1)).card :=
            Finset.card_le_card hsub_fin
      _ ≤ (Finset.range 8).card := Finset.card_image_le
      _ = 8 := Finset.card_range 8

private lemma test28_density_one_ge_of_preimg_one_44a {y : ℕ}
    (hmap : test28Map 1 = y) (hval : test28Val 1 = 2) :
    (3 / 4 : ℝ) ≤ test28Density 1 y ∧ 0 < test28Density 1 y := by
  have h1_mem : (1 : ℕ) ∈ test28Preimg y :=
    test28Preimg_mem_iff_44a.mpr ⟨by decide, hmap⟩
  have hnn0 : ∀ x : ℕ, 0 ≤ test28Density 0 x := by
    intro x; unfold test28Density; split_ifs <;> norm_num
  have hle : (3 / (2 : ℝ) ^ (test28Val 1)) * test28Density 0 1 ≤ test28Density 1 y := by
    change (3 / (2 : ℝ) ^ (test28Val 1)) * test28Density 0 1 ≤
      ∑ x ∈ test28Preimg y, (3 / (2 : ℝ) ^ (test28Val x)) * test28Density 0 x
    exact Finset.single_le_sum
      (f := fun x => (3 / (2 : ℝ) ^ (test28Val x)) * test28Density 0 x)
      (fun x _ => mul_nonneg (by positivity) (hnn0 x)) h1_mem
  have heq1 : (3 / (2 : ℝ) ^ (test28Val 1)) * test28Density 0 1 = 3 / 4 := by
    have hd0 : test28Density 0 1 = 1 := by simp [test28Density]
    rw [hval, hd0]; norm_num
  rw [heq1] at hle
  exact ⟨hle, by linarith⟩

/-- **Pillar 3A.3 — Exact Vanishing & Positivity Support of `test28Density n`:**
1. `0 ≤ test28Density n y` for all `n, y : ℕ`.
2. For EVERY `n ≥ 1` and EVERY `y < test28H` (and every `y ∉ test28Y ∪ range test28Ray`),
   `test28Density n y = 0`.
3. `3 / 4 ≤ test28Density 1 test28H` (hence `0 < test28Density 1 test28H`).
4. For EVERY `n ≥ 1` and EVERY `j : ℕ`, `0 < test28Density n (test28Ray (j + n))`. -/
theorem test28_density_zero_below_H_and_pos_on_H_and_ray :
    (∀ n y : ℕ, 0 ≤ test28Density n y) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, y < test28H → test28Density n y = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, ¬ test28Y y → (∀ j : ℕ, test28Ray j ≠ y) → test28Density n y = 0) ∧
    ((3 / 4 : ℝ) ≤ test28Density 1 test28H ∧ 0 < test28Density 1 test28H) ∧
    (∀ n j : ℕ, 0 < test28Density n (test28Ray (j + n))) := by
  have hnn : ∀ n y : ℕ, 0 ≤ test28Density n y := by
    intro n
    induction n with
    | zero =>
      intro y; unfold test28Density; split_ifs <;> norm_num
    | succ k ih =>
      intro y
      unfold test28Density test28Op
      exact Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ih x)
  have hzero_H : ∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, y < test28H → test28Density n y = 0 := by
    intro n hn y hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold test28Density test28Op
    rw [test28_preimg_classification_and_bounded_intervals.2.2.1 y hy]
    simp
  have hzero_off : ∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, ¬ test28Y y → (∀ j : ℕ, test28Ray j ≠ y) →
      test28Density n y = 0 := by
    intro n hn y hY hR
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    unfold test28Density test28Op
    rw [test28_preimg_classification_and_bounded_intervals.2.2.2.1 y hY hR]
    simp
  have hH_pos : (3 / 4 : ℝ) ≤ test28Density 1 test28H ∧ 0 < test28Density 1 test28H := by
    have h1_notray : ¬ ∃ j : ℕ, test28Ray j = 1 := by
      rintro ⟨j, hj⟩
      have hge := test28Ray_ge_H_44a j
      have hH := test28H_ge_44a
      omega
    have h1_map : test28Map 1 = test28H := by
      unfold test28Map
      simp only [h1_notray, ↓reduceDIte]
      unfold test28OffMap
      have hH_gt : 3 * 1 < 4 * test28H := by have := test28H_ge_44a; omega
      simp [hH_gt]
    have h1_val : test28Val 1 = 2 := by
      unfold test28Val; simp [h1_notray]
    exact test28_density_one_ge_of_preimg_one_44a h1_map h1_val
  have hray_pos : ∀ n j : ℕ, 0 < test28Density n (test28Ray (j + n)) := by
    intro n
    induction n with
    | zero =>
      intro j
      have hodd := (test28_ray_properties_and_non_repetition.2.2.1 j).2.2.2.2.1
      simp only [Nat.add_zero, test28Density, hodd, ↓reduceIte]
      norm_num
    | succ k ih =>
      intro j
      unfold test28Density test28Op
      rw [show j + (k + 1) = (j + k) + 1 by omega]
      rw [(test28_preimg_classification_and_bounded_intervals.2.2.2.2.1 (j + k)).1,
        Finset.sum_singleton]
      exact mul_pos (by positivity) (ih j)
  exact ⟨hnn, hzero_H, hzero_off, hH_pos, hray_pos⟩

/-- **Pillar 3A.4 — Complete Non-Periodicity & Non-Eventual-Periodicity of `test28Density n` at
EVERY Depth `n ≥ 1`:**
Because the ray points `test28Ray (j + n)` (`j : ℕ`) satisfy `y % 12 ∈ {5, 7}` and grow
polynomially as `≥ H · (1 + (j + n)/128)^32`, while `test28Density n` vanishes on EVERY
`y % 12 ∈ {5, 7}` outside `range test28Ray`, NO positive arithmetic progression `y + k · P'`
starting at a large ray point can stay inside `range test28Ray`!
Hence for EVERY depth `n ≥ 1`, `test28Density n` is **neither periodic nor eventually periodic of
ANY positive period `P ≥ 1`**, even when restricted to odd integers (and in particular NOT
periodic modulo `2 · 3^m` for ANY `m : ℕ`)! -/
theorem test28_density_not_eventually_periodic_any_depth :
    (∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → ∀ Y₀ : ℕ,
      ∃ y : ℕ, Y₀ ≤ y ∧ y % 2 = 1 ∧ test28Density n (y + 2 * P) ≠ test28Density n y) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → ∀ Y₀ : ℕ,
      ∃ y : ℕ, Y₀ ≤ y ∧ test28Density n (y + P) ≠ test28Density n y) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      ¬ (∀ y : ℕ, y % 2 = 1 → test28Density n (y + 2 * 3 ^ m) = test28Density n y)) := by
  have hmain : ∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → ∀ Y₀ : ℕ,
      ∃ y : ℕ, Y₀ ≤ y ∧ y % 2 = 1 ∧ test28Density n (y + 2 * P) ≠ test28Density n y := by
    intro n hn P hP Y₀
    by_contra hall
    push Not at hall
    -- If `test28Density n (y + 2 * P) = test28Density n y` for all odd `y ≥ Y₀`, then
    -- shifting by `Q := 12 * P` preserves both `y % 12` and `test28Density n`!
    set Q : ℕ := 12 * P
    have hQ_pos : 1 ≤ Q := by omega
    have hshift : ∀ y : ℕ, Y₀ ≤ y → y % 2 = 1 → ∀ k : ℕ,
        test28Density n (y + k * Q) = test28Density n y := by
      intro y hy hodd k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep6 : ∀ r : ℕ, Y₀ ≤ r → r % 2 = 1 →
            test28Density n (r + Q) = test28Density n r := by
          intro r hr hro
          have h1 := hall r hr hro
          have h2 := hall (r + 2 * P) (by omega) (by omega)
          have h3 := hall (r + 4 * P) (by omega) (by omega)
          have h4 := hall (r + 6 * P) (by omega) (by omega)
          have h5 := hall (r + 8 * P) (by omega) (by omega)
          have h6 := hall (r + 10 * P) (by omega) (by omega)
          have heqQ : r + Q = r + 10 * P + 2 * P := by omega
          rw [heqQ, h6, show r + 10 * P = r + 8 * P + 2 * P by omega, h5,
            show r + 8 * P = r + 6 * P + 2 * P by omega, h4,
            show r + 6 * P = r + 4 * P + 2 * P by omega, h3,
            show r + 4 * P = r + 2 * P + 2 * P by omega, h2, h1]
        have hodd_k : (y + k * Q) % 2 = 1 := by
          have hmul : y + k * Q = y + 2 * (6 * k * P) := by dsimp [Q]; ring
          omega
        rw [show y + (k + 1) * Q = (y + k * Q) + Q by ring]
        rw [hstep6 (y + k * Q) (by omega) hodd_k, ih]
    -- Choose a starting ray index `j0` with `y0 := test28Ray (j0 + n) ≥ Y₀`.
    let j0 : ℕ := test28N * Y₀
    let y0 : ℕ := test28Ray (j0 + n)
    have hy0_ge : Y₀ ≤ y0 := by
      have hbd := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 (j0 + n)).1
      have hbase_ge : (1 + (Y₀ : ℝ)) ≤ 1 + ((j0 + n : ℕ) : ℝ) / (test28N : ℝ) := by
        have hN_pos : (0 : ℝ) < (test28N : ℝ) := by unfold test28N; norm_num
        rw [add_le_add_iff_left, le_div_iff₀ hN_pos]
        dsimp [j0]; push_cast; linarith
      have hpow_ge : (1 + (Y₀ : ℝ)) ≤ (1 + ((j0 + n : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp := by
        calc (1 + (Y₀ : ℝ)) = (1 + (Y₀ : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (1 + (Y₀ : ℝ)) ^ test28PExp :=
              pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + (Y₀ : ℝ)) (by unfold test28PExp; norm_num)
          _ ≤ (1 + ((j0 + n : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp :=
              pow_le_pow_left₀ (by positivity) hbase_ge _
      have hH_ge1 : (1 : ℝ) ≤ (test28H : ℝ) := by
        have hH : 1 ≤ test28H := le_trans (by norm_num) test28H_ge_44a
        exact_mod_cast hH
      have hle : (Y₀ : ℝ) ≤ (y0 : ℝ) := by
        calc (Y₀ : ℝ) ≤ 1 + (Y₀ : ℝ) := by linarith
          _ = 1 * (1 + (Y₀ : ℝ)) := (one_mul _).symm
          _ ≤ (test28H : ℝ) * (1 + ((j0 + n : ℕ) : ℝ) / (test28N : ℝ)) ^ test28PExp :=
              mul_le_mul hH_ge1 hpow_ge (by positivity) (by positivity)
          _ ≤ (y0 : ℝ) := hbd
      exact_mod_cast hle
    have hy0_mod : y0 % 12 = 5 ∨ y0 % 12 = 7 := by
      have hjn : j0 + n = (j0 + n - 1) + 1 := by omega
      dsimp [y0]; rw [hjn]
      exact test28Ray_succ_mod_12_44a (j0 + n - 1)
    have hy0_odd : y0 % 2 = 1 := by omega
    have hy0_pos : 0 < test28Density n y0 :=
      test28_density_zero_below_H_and_pos_on_H_and_ray.2.2.2.2 n j0
    -- Every `y0 + k * Q` has `(y0 + k * Q) % 12 ∈ {5, 7}` (hence `∉ test28Y`) and
    -- `test28Density n (y0 + k * Q) = test28Density n y0 > 0`, so it MUST lie on `test28Ray`!
    have hon_ray : ∀ k : ℕ, ∃ t : ℕ, test28Ray t = y0 + k * Q := by
      intro k
      by_contra hnot
      push Not at hnot
      have hnotY : ¬ test28Y (y0 + k * Q) := by
        intro hY
        have hmod1 : (y0 + k * Q) % 12 = 1 := hY.2
        have hmul : y0 + k * Q = y0 + 12 * (k * P) := by dsimp [Q]; ring
        omega
      have hz := test28_density_zero_below_H_and_pos_on_H_and_ray.2.2.1 n hn (y0 + k * Q) hnotY hnot
      rw [hshift y0 hy0_ge hy0_odd k] at hz
      linarith
    choose idx hidx using hon_ray
    -- `idx` is injective because `y0 + k * Q` is strictly increasing in `k` (`Q ≥ 1`).
    have hidx_inj : Function.Injective idx := by
      intro k1 k2 heq
      have h1 := hidx k1
      have h2 := hidx k2
      rw [heq] at h1
      have hmul : k1 * Q = k2 * Q := by omega
      exact Nat.eq_of_mul_eq_mul_right hQ_pos hmul
    -- Pick `M = 128 * (y0 + Q + 2) + 1`. By pigeonhole on `Finset.range M`, some `k < M`
    -- must satisfy `idx k ≥ M - 1 = 128 * (y0 + Q + 2)`.
    let M : ℕ := 128 * (y0 + Q + 2) + 1
    have hex_large : ∃ k < M, M - 1 ≤ idx k := by
      by_contra hsmall
      push Not at hsmall
      have hsub : (Finset.range M).image idx ⊆ Finset.range (M - 1) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (hsmall k (Finset.mem_range.mp hk))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_range, Finset.card_range] at hcard
      omega
    obtain ⟨k, hkM, hidx_ge⟩ := hex_large
    -- Upper bound: `test28Ray (idx k) = y0 + k * Q ≤ y0 + M * Q`.
    -- Lower bound: `test28Ray (idx k) ≥ H * (1 + (M - 1)/128)^32 ≥ 128 * (y0 + Q + 2)^3 > y0 + M * Q`!
    have hupper : (test28Ray (idx k) : ℝ) ≤ (y0 : ℝ) + (M : ℝ) * (Q : ℝ) := by
      rw [hidx k]
      have hle : y0 + k * Q ≤ y0 + M * Q :=
        Nat.add_le_add_left (Nat.mul_le_mul_right Q (le_of_lt hkM)) y0
      exact_mod_cast hle
    have hlower : (y0 : ℝ) + (M : ℝ) * (Q : ℝ) < (test28Ray (idx k) : ℝ) := by
      have hbd := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 (idx k)).1
      have hN_eq : (test28N : ℝ) = 128 := by unfold test28N; norm_num
      have hP_eq : test28PExp = 32 := rfl
      have hS_ge : ((y0 + Q + 2 : ℕ) : ℝ) ≤ 1 + (idx k : ℝ) / (test28N : ℝ) := by
        rw [hN_eq]
        have h1 : (128 * (y0 + Q + 2) : ℝ) ≤ (idx k : ℝ) := by
          exact_mod_cast hidx_ge
        push_cast
        linarith
      have hpow_ge : ((y0 + Q + 2 : ℕ) : ℝ) ^ 2 ≤
          (1 + (idx k : ℝ) / (test28N : ℝ)) ^ test28PExp := by
        rw [hP_eq]
        calc ((y0 + Q + 2 : ℕ) : ℝ) ^ 2
            ≤ ((y0 + Q + 2 : ℕ) : ℝ) ^ 32 :=
              pow_le_pow_right₀ (by push_cast; linarith : (1 : ℝ) ≤ ((y0 + Q + 2 : ℕ) : ℝ)) (by norm_num)
          _ ≤ (1 + (idx k : ℝ) / (test28N : ℝ)) ^ 32 :=
              pow_le_pow_left₀ (by positivity) hS_ge 32
      have hH_ge : (256 : ℝ) ≤ (test28H : ℝ) := by
        have hH : 256 ≤ test28H := le_trans (by norm_num) test28H_ge_44a
        exact_mod_cast hH
      have hstep : (256 : ℝ) * ((y0 + Q + 2 : ℕ) : ℝ) ^ 2 ≤ (test28Ray (idx k) : ℝ) := by
        calc (256 : ℝ) * ((y0 + Q + 2 : ℕ) : ℝ) ^ 2
            ≤ (test28H : ℝ) * (1 + (idx k : ℝ) / (test28N : ℝ)) ^ test28PExp :=
              mul_le_mul hH_ge hpow_ge (by positivity) (by positivity)
          _ ≤ (test28Ray (idx k) : ℝ) := hbd
      have hM_eq : (M : ℝ) = 128 * ((y0 : ℝ) + (Q : ℝ) + 2) + 1 := by
        dsimp [M]; push_cast; ring
      have hstrict : (y0 : ℝ) + (M : ℝ) * (Q : ℝ) < (256 : ℝ) * ((y0 + Q + 2 : ℕ) : ℝ) ^ 2 := by
        rw [hM_eq]; push_cast
        have hy_nn : (0 : ℝ) ≤ (y0 : ℝ) := by positivity
        have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := by positivity
        nlinarith only [hy_nn, hQ_nn]
      linarith
    linarith
  refine ⟨hmain, ?_, ?_⟩
  · intro n hn P hP Y₀
    by_contra hall
    push Not at hall
    obtain ⟨y, hy, _, hne⟩ := hmain n hn P hP Y₀
    have h1 := hall y hy
    have h2 := hall (y + P) (by omega)
    rw [show y + 2 * P = y + P + P by omega, h2, h1] at hne
    exact hne rfl
  · intro n hn m hper
    obtain ⟨y, _, hyodd, hne⟩ := hmain n hn (3 ^ m) (Nat.one_le_pow m 3 (by decide)) 0
    exact hne (hper y hyodd)

/-- **Pillar 3A.5 — Formal Structural Separation of Real Collatz from Test 28:**
Packages the complete kernel-verified structural separation between real Collatz
(`syrDensity`, `syrOdd`, `Collatz.iter`) and Test 28 (`test28Density`, `test28Map`):
1. Real Collatz `syrDensity n` is exact-periodic modulo `3^n` and `2 · 3^n` for every `n : ℕ`,
   with `3 / 4 ≤ syrDensity 1 y` and an **infinite** `1`-step preimage tower for every odd `y`
   coprime to `3`;
2. Test 28's `test28Density n` vanishes on all `y < test28H` (while `3 / 4 ≤ test28Density 1 test28H`),
   has **finite bounded-interval preimages** (`card = 0` below `H`, `card = 1` on the ray,
   `card ≤ 8` on `Y \ {H}`), and is **neither periodic nor eventually periodic of ANY positive
   period `P ≥ 1` at ANY depth `n ≥ 1`** (in particular NOT periodic modulo `2 · 3^m` for any `m`). -/
theorem real_collatz_vs_test28_formal_separation :
    (∀ n y : ℕ, syrDensity n (y + 3 ^ n) = syrDensity n y ∧
      syrDensity n (y + 2 * 3 ^ n) = syrDensity n y) ∧
    (∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y → (3 / 4 : ℝ) ≤ syrDensity 1 y ∧
      Set.Infinite {x : ℕ | x % 2 = 1 ∧ syrOdd x 1 = y ∧
        ∃ a : ℕ, 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * y ∧ Collatz.iter (a + 1) x = y}) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, y < test28H → test28Density n y = 0) ∧
    ((3 / 4 : ℝ) ≤ test28Density 1 test28H) ∧
    (∀ y : ℕ, Set.Finite {x : ℕ | x % 2 = 1 ∧ test28Map x = y}) ∧
    (∀ m : ℕ, 1 ≤ m → (test28Preimg (test28YPt m)).card ≤ 8) ∧
    (∀ j : ℕ, (test28Preimg (test28Ray (j + 1))).card = 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → ∀ Y₀ : ℕ,
      ∃ y : ℕ, Y₀ ≤ y ∧ y % 2 = 1 ∧ test28Density n (y + 2 * P) ≠ test28Density n y) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      ¬ (∀ y : ℕ, y % 2 = 1 → test28Density n (y + 2 * 3 ^ m) = test28Density n y)) := by
  exact ⟨real_collatz_syrDensity_periodic_and_infinite_preimage.1,
    fun y hy h3 => ⟨(real_collatz_syrDensity_periodic_and_infinite_preimage.2.1 y hy h3).1,
      real_collatz_syrDensity_periodic_and_infinite_preimage.2.2 y hy h3⟩,
    test28_density_zero_below_H_and_pos_on_H_and_ray.2.1,
    test28_density_zero_below_H_and_pos_on_H_and_ray.2.2.2.1.1,
    test28_preimg_classification_and_bounded_intervals.2.1,
    fun m hm => (test28_preimg_classification_and_bounded_intervals.2.2.2.2.2 m hm).2,
    fun j => (test28_preimg_classification_and_bounded_intervals.2.2.2.2.1 j).2,
    test28_density_not_eventually_periodic_any_depth.1,
    test28_density_not_eventually_periodic_any_depth.2.2⟩

end Pillar3ASeparation

/-! ## Section 3 — Pillar 3B: No Algebraic Cyclotomic Factor & Coprime Binomial-GCD Reductions -/

section Pillar3BCoprimeAlgebra

/-- **Pillar 3B.1 — No Algebraic Cyclotomic Power Factorization When `Nat.Coprime K S`:**
If `Nat.Coprime K S` and `U ^ r = 2 ^ S ∧ V ^ r = 3 ^ K` (without even assuming `U = 2^s` or
`V = 3^ℓ` in advance!), then **`r = 1 ∧ U = 2 ^ S ∧ V = 3 ^ K`**.
Hence `2^S - 3^K` admits NO nontrivial `U^r - V^r` (cyclotomic `Φ_r(U, V)`) factorization with
`r > 1`. -/
theorem no_cyclotomic_power_factor_of_coprime {K S r U V : ℕ}
    (hcop : Nat.Coprime K S) (hU : U ^ r = 2 ^ S) (hV : V ^ r = 3 ^ K) :
    r = 1 ∧ U = 2 ^ S ∧ V = 3 ^ K := by
  have hr_ne : r ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hU hV
    have hS0 : S = 0 := by
      by_contra h
      have hgt : 1 < 2 ^ S := Nat.one_lt_pow h (by decide)
      omega
    have hK0 : K = 0 := by
      by_contra h
      have hgt : 1 < 3 ^ K := Nat.one_lt_pow h (by decide)
      omega
    rw [hK0, hS0] at hcop
    exact absurd hcop (by decide)
  have hU_dvd : U ∣ 2 ^ S := by
    rw [← hU]
    exact dvd_pow_self U hr_ne
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hU_dvd
  have hV_dvd : V ∣ 3 ^ K := by
    rw [← hV]
    exact dvd_pow_self V hr_ne
  obtain ⟨ℓ, _, hℓ⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hV_dvd
  have hSr : s * r = S := by
    rw [hs, ← pow_mul] at hU
    exact Nat.pow_right_injective (by decide : 1 < 2) hU
  have hKr : ℓ * r = K := by
    rw [hℓ, ← pow_mul] at hV
    exact Nat.pow_right_injective (by decide : 1 < 3) hV
  have hr_dvd_K : r ∣ K := ⟨ℓ, by rw [← hKr, mul_comm]⟩
  have hr_dvd_S : r ∣ S := ⟨s, by rw [← hSr, mul_comm]⟩
  have hr_dvd_1 : r ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hr_dvd_K hr_dvd_S
  have hr1 : r = 1 := Nat.dvd_one.mp hr_dvd_1
  subst hr1
  simp only [pow_one] at hU hV
  exact ⟨rfl, hU, hV⟩

/-- **Pillar 3B.2 — No Equal-Signature `r`-Block Decomposition When `Nat.Coprime a.length a.sum`:**
If `a` decomposes into `r` blocks `B 0, ..., B (r - 1)` all sharing `(length, sum) = (ℓ, s)` and
`Nat.Coprime a.length a.sum`, then **`r = 1`**. -/
theorem no_equal_signature_block_decomposition_of_coprime {a : List ℕ} {r ℓ s : ℕ}
    {B : ℕ → List ℕ} (hcop : Nat.Coprime a.length a.sum)
    (hB : ∀ i < r, (B i).length = ℓ ∧ (B i).sum = s)
    (hflat : a = ((List.range r).map B).flatten) :
    r = 1 := by
  have hlen_aux : ∀ m ≤ r, (((List.range m).map B).flatten).length = m * ℓ := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
        ih (by omega)]
      simp [(hB k (by omega)).1]; ring
  have hsum_aux : ∀ m ≤ r, (((List.range m).map B).flatten).sum = m * s := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.sum_append,
        ih (by omega)]
      simp [(hB k (by omega)).2]; ring
  have hlen : a.length = r * ℓ := by rw [hflat]; exact hlen_aux r le_rfl
  have hsum : a.sum = r * s := by rw [hflat]; exact hsum_aux r le_rfl
  rw [hlen, hsum] at hcop
  have hr1 : r ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (dvd_mul_right r ℓ) (dvd_mul_right r s)
  exact Nat.dvd_one.mp hr1

private lemma two_pow_sub_three_pow_ne_zero_44a {u v : ℕ} (hv : 1 ≤ v) :
    (2 : ℤ) ^ u - 3 ^ v ≠ 0 := by
  intro h
  have heq : (2 : ℕ) ^ u = 3 ^ v := by
    have h1 : ((2 : ℕ) ^ u : ℤ) = ((3 : ℕ) ^ v : ℤ) := by push_cast; linarith
    exact_mod_cast h1
  have h3 : 3 ∣ 2 ^ u := by
    rw [heq]; exact dvd_pow_self 3 (by omega)
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

private lemma coprime_two_three_of_two_pow_sub_three_pow_44a {K S : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    Nat.Coprime ((2 : ℤ) ^ S - 3 ^ K).natAbs 2 ∧ Nat.Coprime ((2 : ℤ) ^ S - 3 ^ K).natAbs 3 := by
  constructor
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    have h2z : (2 : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ K := Int.natCast_dvd.mpr hd
    have h2S : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self (2 : ℤ) (by omega)
    have h23 : (2 : ℤ) ∣ (3 : ℤ) ^ K := by
      have : (3 : ℤ) ^ K = (2 : ℤ) ^ S - ((2 : ℤ) ^ S - 3 ^ K) := by ring
      rw [this]; exact dvd_sub h2S h2z
    have h23n : 2 ∣ 3 ^ K := by exact_mod_cast h23
    have h23' : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h23n
    omega
  · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    have h3z : (3 : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ K := Int.natCast_dvd.mpr hd
    have h3K : (3 : ℤ) ∣ (3 : ℤ) ^ K := dvd_pow_self (3 : ℤ) (by omega)
    have h32 : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - 3 ^ K) + (3 : ℤ) ^ K := by ring
      rw [this]; exact dvd_add h3z h3K
    have h32n : 3 ∣ 2 ^ S := by exact_mod_cast h32
    have h32' : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h32n
    omega

/-- Core `(ZMod g)ˣ` linear-combination reduction lemma powering all coprime binomial-GCD theorems. -/
private lemma binomial_gcd_zpow_combo_44a {K S : ℕ} (u : ℕ) {v : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S)
    (a b : ℤ) {v' : ℕ} (hv' : a * (K : ℤ) + b * (v : ℤ) = (v' : ℤ)) :
    let g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
    let w : ℤ := a * (S : ℤ) + b * (u : ℤ)
    (0 ≤ w → g ∣ ((2 : ℤ) ^ w.natAbs - 3 ^ v').natAbs) ∧
    (w ≤ 0 → g ∣ ((2 : ℤ) ^ w.natAbs * 3 ^ v' - 1).natAbs) := by
  dsimp only
  set g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
  set w : ℤ := a * (S : ℤ) + b * (u : ℤ)
  have hD_ne : ((2 : ℤ) ^ S - 3 ^ K).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (two_pow_sub_three_pow_ne_zero_44a hK)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hD_ne)
  have hcopD := coprime_two_three_of_two_pow_sub_three_pow_44a hK hS
  have hcop2 : Nat.Coprime g 2 := hcopD.1.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hcop3 : Nat.Coprime g 3 := hcopD.2.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have : NeZero g := ⟨hg_pos.ne'⟩
  let u2 : (ZMod g)ˣ := ZMod.unitOfCoprime 2 (Nat.coprime_comm.mp hcop2)
  let u3 : (ZMod g)ˣ := ZMod.unitOfCoprime 3 (Nat.coprime_comm.mp hcop3)
  have hu2_val : (u2 : ZMod g) = (2 : ZMod g) := ZMod.coe_unitOfCoprime 2 _
  have hu3_val : (u3 : ZMod g) = (3 : ZMod g) := ZMod.coe_unitOfCoprime 3 _
  have hg_dvd_D : (g : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ K := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_B : (g : ℤ) ∣ (2 : ℤ) ^ u - 3 ^ v := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hKS_mod : (2 : ZMod g) ^ S = (3 : ZMod g) ^ K := by
    have hz : (((2 : ℤ) ^ S - 3 ^ K : ℤ) : ZMod g) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hg_dvd_D
    push_cast at hz
    exact sub_eq_zero.mp hz
  have huv_mod : (2 : ZMod g) ^ u = (3 : ZMod g) ^ v := by
    have hz : (((2 : ℤ) ^ u - 3 ^ v : ℤ) : ZMod g) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hg_dvd_B
    push_cast at hz
    exact sub_eq_zero.mp hz
  have huKS : u2 ^ (S : ℤ) = u3 ^ (K : ℤ) := by
    apply Units.ext
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu2_val, hu3_val]
    exact hKS_mod
  have huuv : u2 ^ (u : ℤ) = u3 ^ (v : ℤ) := by
    apply Units.ext
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu2_val, hu3_val]
    exact huv_mod
  have hcombo : u2 ^ w = u3 ^ (v' : ℤ) := by
    calc u2 ^ w
        = u2 ^ ((S : ℤ) * a + (u : ℤ) * b) := by
            congr 1; dsimp [w]; ring
      _ = (u2 ^ (S : ℤ)) ^ a * (u2 ^ (u : ℤ)) ^ b := by
            rw [zpow_add, zpow_mul, zpow_mul]
      _ = (u3 ^ (K : ℤ)) ^ a * (u3 ^ (v : ℤ)) ^ b := by
            rw [huKS, huuv]
      _ = u3 ^ ((K : ℤ) * a + (v : ℤ) * b) := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_add]
      _ = u3 ^ (v' : ℤ) := by
            congr 1; linarith
  constructor
  · intro hw0
    have hw_eq : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw0
    rw [← hw_eq] at hcombo
    have hval := congrArg Units.val hcombo
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu2_val, hu3_val] at hval
    have hz : (((2 : ℤ) ^ w.natAbs - 3 ^ v' : ℤ) : ZMod g) = 0 := by
      push_cast; exact sub_eq_zero.mpr hval
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp hz)
  · intro hw0
    have hw_eq : -(w.natAbs : ℤ) = w := by
      have h1 : (w.natAbs : ℤ) = -w := Int.ofNat_natAbs_of_nonpos hw0
      linarith
    rw [← hw_eq] at hcombo
    have hprod : u2 ^ (w.natAbs : ℤ) * u3 ^ (v' : ℤ) = 1 := by
      rw [← hcombo, ← zpow_add, add_neg_cancel, zpow_zero]
    have hval := congrArg Units.val hprod
    simp only [Units.val_mul, Units.val_one, zpow_natCast, Units.val_pow_eq_pow_val,
      hu2_val, hu3_val] at hval
    have hz : (((2 : ℤ) ^ w.natAbs * 3 ^ v' - 1 : ℤ) : ZMod g) = 0 := by
      push_cast; exact sub_eq_zero.mpr hval
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp hz)

/-- **Pillar 3B.3 — Coprimality with `2, 3` and Exact Complementary Exponent Reduction:**
For ANY `K, S ≥ 1` and `u, v : ℕ`, let `g = gcd(|2^S - 3^K|, |2^u - 3^v|)`:
1. `Nat.Coprime g 2 ∧ Nat.Coprime g 3`,
2. If `v ≤ K` and `u ≤ S`, then **`g ∣ |2^(S - u) - 3^(K - v)|`**,
3. If `v ≤ K` and `S ≤ u`, then **`g ∣ |2^(u - S) * 3^(K - v) - 1|`**. -/
theorem binomial_gcd_coprime_two_three_and_complement {K S u v : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    let g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
    (Nat.Coprime g 2 ∧ Nat.Coprime g 3) ∧
    (v ≤ K → u ≤ S → g ∣ ((2 : ℤ) ^ (S - u) - 3 ^ (K - v)).natAbs) ∧
    (v ≤ K → S ≤ u → g ∣ ((2 : ℤ) ^ (u - S) * 3 ^ (K - v) - 1).natAbs) := by
  dsimp only
  have hcopD := coprime_two_three_of_two_pow_sub_three_pow_44a hK hS
  refine ⟨⟨hcopD.1.coprime_dvd_left (Nat.gcd_dvd_left _ _),
      hcopD.2.coprime_dvd_left (Nat.gcd_dvd_left _ _)⟩, ?_, ?_⟩
  · intro hv hu
    have hv' : (1 : ℤ) * (K : ℤ) + (-1 : ℤ) * (v : ℤ) = ((K - v : ℕ) : ℤ) := by omega
    have hres := (binomial_gcd_zpow_combo_44a u hK hS 1 (-1) hv').1 (by omega)
    have hwa : ((1 : ℤ) * (S : ℤ) + (-1 : ℤ) * (u : ℤ)).natAbs = S - u := by omega
    rwa [hwa] at hres
  · intro hv hu
    have hv' : (1 : ℤ) * (K : ℤ) + (-1 : ℤ) * (v : ℤ) = ((K - v : ℕ) : ℤ) := by omega
    have hres := (binomial_gcd_zpow_combo_44a u hK hS 1 (-1) hv').2 (by omega)
    have hwa : ((1 : ℤ) * (S : ℤ) + (-1 : ℤ) * (u : ℤ)).natAbs = u - S := by omega
    rwa [hwa] at hres

/-- **Pillar 3B.4 — Exact Exponent-Halving Reduction on `0 < v < K`, `u ≤ S`:**
In the valuation-word / corridor / sparse-lag regime (`0 < v < K` and `u ≤ S`), the common divisor
`g = gcd(|2^S - 3^K|, |2^u - 3^v|)` divides a **strictly nonzero** binomial `|2^{u'} - 3^{v'}|`
with **`0 < v' ≤ K / 2`** and **`u' ≤ S`** (no exponent blowup!). -/
theorem binomial_gcd_halving_of_lt {K S u v : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S)
    (hv0 : 0 < v) (hvK : v < K) (huS : u ≤ S) :
    ∃ u' v' : ℕ, 0 < v' ∧ v' ≤ K / 2 ∧ u' ≤ S ∧ (2 : ℤ) ^ u' - 3 ^ v' ≠ 0 ∧
      Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs ∣
        ((2 : ℤ) ^ u' - 3 ^ v').natAbs := by
  by_cases hle : v ≤ K / 2
  · exact ⟨u, v, hv0, hle, huS, two_pow_sub_three_pow_ne_zero_44a (by omega),
      Nat.gcd_dvd_right _ _⟩
  · refine ⟨S - u, K - v, by omega, by omega, by omega,
      two_pow_sub_three_pow_ne_zero_44a (by omega), ?_⟩
    exact (binomial_gcd_coprime_two_three_and_complement hK hS).2.1 (by omega) huS

/-- **Pillar 3B.5 — General Arbitrary-Exponent Halving Reduction (Unrestricted `u, v : ℕ`):**
For ANY `K, S ≥ 1` and ANY `u, v : ℕ` (with NO `u ≤ S` or `v < K` assumptions!):
1. If `¬ K ∣ v`, then `g = gcd(|2^S - 3^K|, |2^u - 3^v|)` divides a **strictly nonzero** reduced
   binomial `|2^{u'} - 3^{v'}|` OR `|2^{u'} · 3^{v'} - 1|` with **`0 < v' ≤ K / 2`**.
2. If `K ∣ v` and `u * K ≠ v * S` (in particular whenever `¬ S ∣ u`), then `g` divides
   `2^{u'} - 1` for some **`0 < u'`** (strictly nonzero!). -/
theorem binomial_gcd_general_halving_reduction {K S u v : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    let g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
    (¬ K ∣ v →
      ∃ u' v' : ℕ, 0 < v' ∧ v' ≤ K / 2 ∧
        ((g ∣ ((2 : ℤ) ^ u' - 3 ^ v').natAbs ∧ (2 : ℤ) ^ u' - 3 ^ v' ≠ 0) ∨
         (g ∣ ((2 : ℤ) ^ u' * 3 ^ v' - 1).natAbs ∧ (2 : ℤ) ^ u' * 3 ^ v' - 1 ≠ 0))) ∧
    (K ∣ v → u * K ≠ v * S →
      ∃ u' : ℕ, 0 < u' ∧ g ∣ ((2 : ℤ) ^ u' - 1).natAbs) := by
  dsimp only
  constructor
  · intro hndvd
    set q : ℕ := v / K
    set r : ℕ := v % K
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => hndvd (Nat.dvd_of_mod_eq_zero hr0))
    have hr_lt : r < K := Nat.mod_lt v (by omega)
    have hdiv : q * K + r = v := by
      dsimp [q, r]; linarith [Nat.div_add_mod v K]
    by_cases hle : r ≤ K / 2
    · have hv' : (-(q : ℤ)) * (K : ℤ) + (1 : ℤ) * (v : ℤ) = (r : ℤ) := by
        have hdivz : (q : ℤ) * (K : ℤ) + (r : ℤ) = (v : ℤ) := by exact_mod_cast hdiv
        linarith
      have hres := binomial_gcd_zpow_combo_44a u hK hS (-(q : ℤ)) 1 hv'
      set w : ℤ := (-(q : ℤ)) * (S : ℤ) + (1 : ℤ) * (u : ℤ)
      refine ⟨w.natAbs, r, hr_pos, hle, ?_⟩
      rcases le_total 0 w with hw0 | hw0
      · exact Or.inl ⟨hres.1 hw0, two_pow_sub_three_pow_ne_zero_44a (by omega)⟩
      · refine Or.inr ⟨hres.2 hw0, ?_⟩
        have h3 : (3 : ℤ) ≤ 3 ^ r := by
          calc (3 : ℤ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ w.natAbs := one_le_pow₀ (by norm_num)
        nlinarith
    · have hv' : ((q + 1 : ℕ) : ℤ) * (K : ℤ) + (-1 : ℤ) * (v : ℤ) = ((K - r : ℕ) : ℤ) := by
        have hdivz : (q : ℤ) * (K : ℤ) + (r : ℤ) = (v : ℤ) := by exact_mod_cast hdiv
        have hKr : ((K - r : ℕ) : ℤ) = (K : ℤ) - (r : ℤ) := by omega
        push_cast; linarith
      have hres := binomial_gcd_zpow_combo_44a u hK hS ((q + 1 : ℕ) : ℤ) (-1) hv'
      set w : ℤ := ((q + 1 : ℕ) : ℤ) * (S : ℤ) + (-1 : ℤ) * (u : ℤ)
      refine ⟨w.natAbs, K - r, by omega, by omega, ?_⟩
      rcases le_total 0 w with hw0 | hw0
      · exact Or.inl ⟨hres.1 hw0, two_pow_sub_three_pow_ne_zero_44a (by omega)⟩
      · refine Or.inr ⟨hres.2 hw0, ?_⟩
        have h3 : (3 : ℤ) ≤ 3 ^ (K - r) := by
          calc (3 : ℤ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ (K - r) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ w.natAbs := one_le_pow₀ (by norm_num)
        nlinarith
  · rintro ⟨q, rfl⟩ hne
    have hv' : (-(q : ℤ)) * (K : ℤ) + (1 : ℤ) * ((K * q : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by
      push_cast; ring
    have hres := binomial_gcd_zpow_combo_44a u hK hS (-(q : ℤ)) 1 hv'
    set w : ℤ := (-(q : ℤ)) * (S : ℤ) + (1 : ℤ) * (u : ℤ)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have huq : (u : ℤ) = (q : ℤ) * (S : ℤ) := by dsimp [w] at hw0; linarith
      have huqn : u = q * S := by exact_mod_cast huq
      apply hne
      rw [huqn]; ring
    refine ⟨w.natAbs, Int.natAbs_pos.mpr hw_ne, ?_⟩
    rcases le_total 0 w with hw0 | hw0
    · simpa using hres.1 hw0
    · simpa using hres.2 hw0

/-- **Pillar 3B.6 — Exact Bézout `gcd(K, v)`-Collapse Theorem:**
For ANY `K, S ≥ 1` and ANY `u, v : ℕ`, with `d = Nat.gcd K v`, the common divisor
`g = gcd(|2^S - 3^K|, |2^u - 3^v|)` divides `|2^|w| - 3^d|` (if `w ≥ 0`) or `|2^|w| · 3^d - 1|`
(if `w ≤ 0`) for the explicit Bézout exponent `w = (Nat.gcdA K v) * S + (Nat.gcdB K v) * u`.
In particular, whenever `Nat.Coprime K v`, `g` divides `|2^|w| - 3|` or `|2^|w| · 3 - 1|`! -/
theorem binomial_gcd_bezout_collapse {K S u v : ℕ} (hK : 1 ≤ K) (hS : 1 ≤ S) :
    let g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
    let d := Nat.gcd K v
    ∃ w : ℤ,
      (0 ≤ w → g ∣ ((2 : ℤ) ^ w.natAbs - 3 ^ d).natAbs) ∧
      (w ≤ 0 → g ∣ ((2 : ℤ) ^ w.natAbs * 3 ^ d - 1).natAbs) := by
  dsimp only
  have hbez : Nat.gcdA K v * (K : ℤ) + Nat.gcdB K v * (v : ℤ) = ((Nat.gcd K v : ℕ) : ℤ) := by
    linarith [Nat.gcd_eq_gcd_ab K v]
  exact ⟨Nat.gcdA K v * (S : ℤ) + Nat.gcdB K v * (u : ℤ),
    binomial_gcd_zpow_combo_44a u hK hS (Nat.gcdA K v) (Nat.gcdB K v) hbez⟩

/-- **Pillar 3B.7 — Coprime Sparse-Lag GCD Halving Bridge (Connecting Pillar 3B to Wave 43B):**
For every positive valuation word `a` with `1 ≤ r < a.length` and `u ≤ a.sum` (such as any
cyclic `r`-step sum `u = cyclicLagSum a r i`), every common divisor of `cycD 3 a = 2^S - 3^K`
and the Wave 43B sparse-lag multiplier `3^r - 2^u` divides a strictly nonzero shorter binomial
`|2^{u'} - 3^{r'}|` with **`0 < r' ≤ a.length / 2`** and **`u' ≤ a.sum`**. -/
theorem coprime_sparse_lag_gcd_halving {a : List ℕ} (hpos : ∀ v ∈ a, 1 ≤ v)
    {r : ℕ} (hr1 : 1 ≤ r) (hrK : r < a.length) {u : ℕ} (huS : u ≤ a.sum) :
    ∃ u' r' : ℕ, 0 < r' ∧ r' ≤ a.length / 2 ∧ u' ≤ a.sum ∧ (2 : ℤ) ^ u' - 3 ^ r' ≠ 0 ∧
      Nat.gcd (cycD 3 a).natAbs ((3 : ℤ) ^ r - 2 ^ u).natAbs ∣
        ((2 : ℤ) ^ u' - 3 ^ r').natAbs := by
  have hK : 1 ≤ a.length := by omega
  have hS : 1 ≤ a.sum := by
    cases a with
    | nil => simp at hrK
    | cons x xs =>
      have hx : 1 ≤ x := hpos x (by simp)
      simp only [List.sum_cons]
      omega
  have habs : ((3 : ℤ) ^ r - 2 ^ u).natAbs = ((2 : ℤ) ^ u - 3 ^ r).natAbs := by
    rw [← Int.natAbs_neg]; ring_nf
  have hD : cycD 3 a = (2 : ℤ) ^ a.sum - 3 ^ a.length := rfl
  rw [hD, habs]
  exact binomial_gcd_halving_of_lt hK hS (by omega) hrK huS

end Pillar3BCoprimeAlgebra

/-! ## Section 4 — Wave 44A Master Package -/

section MasterPackage44A

/-- **Wave 44A Master Package (`wave44a_master_package`):**
Unites all three unconditional global pillars of Wave 44A into a single top-level theorem
anchored directly to frozen `Collatz.Conjecture` and `Collatz.iter`:
1. Audited Waves 42A–43B summary & 11-way / 15-way / 4-way Rosetta + Tests 18–30 capstone,
2. Formal structural separation of real Collatz (`3^n`-periodic densities + infinite preimage
   tower) from Test 28 (non-eventually-periodic at every depth `n ≥ 1` + bounded-interval
   preimages),
3. Unconditional no-cyclotomic-power-factor and coprime binomial-GCD exponent-halving / Bézout
   collapse theorems. -/
theorem wave44a_master_package :
    -- (1) Full 11-Way Rosetta + 15-Way No-Divergence + 4-Way No-Cycles + Tests 18–30 Capstone
    (List.TFAE [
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
     List.TFAE [
        (∀ x : ℕ, 0 < x → (∃ k : ℕ, 0 < k ∧ Collatz.iter k x = x) → x = 1 ∨ x = 2 ∨ x = 4),
        Tendsto cycleEnergy atTop (nhds 0),
        Tendsto lateLoss atTop (nhds 0),
        (∀ j : ℕ → ℝ, Summable (fun n => |j n|) → j 0 = 0 → j 1 = 0 →
          (∀ m ≥ 1, j m = j (2 * m) + if m % 3 = 2 then j ((2 * m - 1) / 3) else 0) →
          ∀ m ≥ 1, j m = 0)
      ]) ∧
    -- (2) Real Collatz vs. Test 28 formal structural separation
    ((∀ n y : ℕ, syrDensity n (y + 2 * 3 ^ n) = syrDensity n y) ∧
     (∀ y : ℕ, y % 2 = 1 → ¬ 3 ∣ y →
        Set.Infinite {x : ℕ | x % 2 = 1 ∧ syrOdd x 1 = y ∧
          ∃ a : ℕ, 1 ≤ a ∧ 3 * x + 1 = 2 ^ a * y ∧ Collatz.iter (a + 1) x = y}) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ y : ℕ, y < test28H → test28Density n y = 0) ∧
     ((3 / 4 : ℝ) ≤ test28Density 1 test28H) ∧
     (∀ m : ℕ, 1 ≤ m → (test28Preimg (test28YPt m)).card ≤ 8) ∧
     (∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → ∀ Y₀ : ℕ,
        ∃ y : ℕ, Y₀ ≤ y ∧ y % 2 = 1 ∧ test28Density n (y + 2 * P) ≠ test28Density n y)) ∧
    -- (3) Unconditional no-cyclotomic-factor & coprime binomial-GCD halving / Bézout collapse
    ((∀ K S r U V : ℕ, Nat.Coprime K S → U ^ r = 2 ^ S → V ^ r = 3 ^ K →
        r = 1 ∧ U = 2 ^ S ∧ V = 3 ^ K) ∧
     (∀ K S u v : ℕ, 1 ≤ K → 1 ≤ S → 0 < v → v < K → u ≤ S →
        ∃ u' v' : ℕ, 0 < v' ∧ v' ≤ K / 2 ∧ u' ≤ S ∧ (2 : ℤ) ^ u' - 3 ^ v' ≠ 0 ∧
          Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs ∣
            ((2 : ℤ) ^ u' - 3 ^ v').natAbs) ∧
     (∀ K S u v : ℕ, 1 ≤ K → 1 ≤ S → ¬ K ∣ v →
        ∃ u' v' : ℕ, 0 < v' ∧ v' ≤ K / 2 ∧
          ((Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs ∣
              ((2 : ℤ) ^ u' - 3 ^ v').natAbs ∧ (2 : ℤ) ^ u' - 3 ^ v' ≠ 0) ∨
           (Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs ∣
              ((2 : ℤ) ^ u' * 3 ^ v' - 1).natAbs ∧ (2 : ℤ) ^ u' * 3 ^ v' - 1 ≠ 0))) ∧
     (∀ K S u v : ℕ, 1 ≤ K → 1 ≤ S →
        let g := Nat.gcd ((2 : ℤ) ^ S - 3 ^ K).natAbs ((2 : ℤ) ^ u - 3 ^ v).natAbs
        let d := Nat.gcd K v
        ∃ w : ℤ,
          (0 ≤ w → g ∣ ((2 : ℤ) ^ w.natAbs - 3 ^ d).natAbs) ∧
          (w ≤ 0 → g ∣ ((2 : ℤ) ^ w.natAbs * 3 ^ d - 1).natAbs))) := by
  exact ⟨⟨collatz_thirty_test_and_rosetta_capstone.1,
      collatz_thirty_test_and_rosetta_capstone.2.1,
      collatz_thirty_test_and_rosetta_capstone.2.2.1⟩,
    ⟨fun n y => (real_collatz_vs_test28_formal_separation.1 n y).2,
     fun y hy h3 => (real_collatz_vs_test28_formal_separation.2.1 y hy h3).2,
     real_collatz_vs_test28_formal_separation.2.2.1,
     real_collatz_vs_test28_formal_separation.2.2.2.1,
     real_collatz_vs_test28_formal_separation.2.2.2.2.2.1,
     real_collatz_vs_test28_formal_separation.2.2.2.2.2.2.2.1⟩,
    ⟨fun _ _ _ _ _ hcop hU hV => no_cyclotomic_power_factor_of_coprime hcop hU hV,
     fun _ _ _ _ hK hS hv0 hvK huS => binomial_gcd_halving_of_lt hK hS hv0 hvK huS,
     fun _ _ _ _ hK hS hndvd => (binomial_gcd_general_halving_reduction hK hS).1 hndvd,
     fun _ _ _ _ hK hS => binomial_gcd_bezout_collapse hK hS⟩⟩

end MasterPackage44A

end Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation

/-! ## Complete EOF Axiom Audit (Every Public Theorem Strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.wave42_43_audited_global_summary
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.collatz_thirty_test_and_rosetta_capstone
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.real_collatz_syrDensity_periodic_and_infinite_preimage
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.test28_preimg_classification_and_bounded_intervals
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.test28_density_zero_below_H_and_pos_on_H_and_ray
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.test28_density_not_eventually_periodic_any_depth
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.real_collatz_vs_test28_formal_separation
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.no_cyclotomic_power_factor_of_coprime
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.no_equal_signature_block_decomposition_of_coprime
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.binomial_gcd_coprime_two_three_and_complement
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.binomial_gcd_halving_of_lt
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.binomial_gcd_general_halving_reduction
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.binomial_gcd_bezout_collapse
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.coprime_sparse_lag_gcd_halving
#print axioms Collatz.Wave44.Wave44RedTeamThirtyTestSynthesisAndSeparation.wave44a_master_package
