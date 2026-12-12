import Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
import Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
import Mathlib.Analysis.Subadditive

/-!
# Wave 42A — Master 14-Way No-Divergence Rosetta Stone, Resonant Shell Analysis of `S_ℓ`, & Unbounded-Run / Entropy-`1` `{12, 21}^ℕ` Exclusions

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Master 14-Way No-Divergence Rosetta Stone Directly on Frozen `Collatz.iter`
- `collatz_no_divergence_fourteen_way_rosetta_stone`: Single 14-way `List.TFAE` directly on frozen
  `Collatz.iter` boundedness (`∀ n > 0, BddAbove (Set.range (Collatz.iter · n))`), uniting
  Wave 40B's 10 equivalences with:
  - (11) `∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0` (Wave 40A),
  - (12) `Tendsto (fun ℓ : ℤ => ‖atomicFourierCoeff ℓ‖) cofinite (nhds 0)` (Wave 40A),
  - (13) `0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter` (Wave 41A),
  - (14) `Tendsto fejerEnergy atTop (nhds 0)` (Wave 41A).

## Pillar 2 — Unconditional Positivity of `Re(λ_ℓ(x))`, Exact Zero-Support on `3 ∣ x`, & Multi-Scale Shell Localization of `S_ℓ`
1. `twistedLoss_re_eq_and_pos`: For every `ℓ : ℤ` and every `x : ℕ`:
   `(twistedLoss ℓ x).re = 1 - (3x / (3x + 1)) * cos(τ_ℓ log(1 + 1/(3x)))`,
   `1 / (3x + 1) ≤ (twistedLoss ℓ x).re` (hence `0 < (twistedLoss ℓ x).re` unconditionally!),
   and for `x ≥ 1` equality holds iff `τ_ℓ log(1 + 1/(3x)) ∈ 2π ℤ`.
2. `one_add_twistedTrace_of_dvd_three` & `twistedTotalDefectLim_support_coprime_three`:
   Exact vanishing `1 + twistedTrace ℓ x = 0` on all multiples of `3`, restricting the entire sum
   `S_ℓ = twistedTotalDefectLim ℓ` to `{x | x % 6 = 1 ∨ x % 6 = 5}`, together with the phase-alignment
   necessity theorem showing any negative real part in `S_ℓ` must arise purely from phase alignment of
   `(1 + H_ℓ(x)) x^{i τ_ℓ}`.
3. `twistedDefect_shell_tail_bound`: Exact shell/tail decomposition `S_ℓ = Shell_ℓ(X) + Tail_ℓ(X)`
   with absolute tail bound
   `‖Tail_ℓ(X)‖ ≤ ((1 + |τ_ℓ|) / 3) * ∑'_{x > X, odd, ¬3∣x} (1 + ∑'_n |ρ_{n+1}(x) - ρ_n(x)|) / x^2`,
   plus the uniform `O(1/A)` `1/x`-background bound beyond `X ≥ A * (1 + |τ_ℓ|)`.
4. `divergent_ray_telescoping_and_shell_localization`: On any divergent ray `r_t = U^t r` (`r ∈ B`):
   - Exact ray telescoping identity `rayPhase ℓ r t * twistedLoss ℓ r_t = rayPhase ℓ r t - rayPhase ℓ r (t+1)`
     and exact infinite resonant tail sum `compFourierCoeff B ℓ * ((R_∞(r_T))^{i τ_ℓ - 1} - 1)`.
   - Uniform-in-`(t, ℓ)` normalized trace bound `‖(H_ℓ(r_t) + 1) / r_t‖ ≤ C_r`.
   - Unconditional Wave-31B dyadic ray reciprocal/defect tail bound yielding uniform-in-`ℓ` `O(1/A)`
     localization beyond `r_t ≥ 2^{23 k}` (`A (1 + |τ_ℓ|) ≤ 2^k`), pointwise uniform `O(1/A)` bound
     beyond `r_t > A (1 + |τ_ℓ|)`, and exact linear-threshold `O(1/A)` ray tail for any ray with
     `O(1/Y)` reciprocal tail.

## Pillar 3 — Breaking Bounded-Run `{12, 21}^ℕ` / `9/8` Exclusions: Explicit Unbounded-Run Exclusions & Closed Shift-Invariant Bounded-Run Entropy-`1` Limit
1. `realizesPairedCollatz_iff_realizesNineEighths`: Exact equivalence between frozen `Collatz.iter`
   `{12, 21}^ℕ` realization and `RealizesNineEighths b`, linking Wave 39B's `R_L(b) = o(8^L)`
   criterion directly to `Collatz.iter`.
2. `unbounded_run_nine_eighths_full_entropy_exclusion`: Explicit uncountable, full-entropy (`dim = 1`
   bit/symbol!) family `UnboundedRunExcludedFamily ⊆ {12, 21}^ℕ` every member of which contains
   arbitrarily long unbounded runs of BOTH `true` (`21`) and `false` (`12`) yet satisfies
   `R_{2^j}(b) ≥ 8^{2^j - 1}` for all `j`, hence is unconditionally excluded from `RealizesNineEighths`
   and `RealizesPairedCollatz` on frozen `Collatz.iter`.
3. `closed_shift_invariant_bounded_run_entropy_one_limit`: For every `ε > 0`, constructs a closed,
   shift-invariant, bounded-run (`runLen < M`) excluded subshift `X_ε ⊆ {12, 21}^ℕ` with zero
   `RealizesNineEighths` / `Collatz.iter` realization whose exact Fekete topological entropy limit
   `lim_{L → ∞} (1/L) log₂ |L_L(X_ε)|` exists and lies in `[1 - ε, 1]`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths

open Collatz
open Collatz.Theory
open Collatz.Wave6.FineScale
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
open Collatz.Wave33.GlobalPotentialAndModNineEquivalences
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave35.ArithmeticOperatorElectricalAndCyclePoly
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave37.Wave37RedTeamAndRosettaStone
open Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
open Collatz.Wave38.PositiveEntropyShiftExclusionsAndRationalApproximants
open Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
open Collatz.Wave39.AllWordNineEighthsGapAndCycleFourierHeightBarriers
open Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
open Collatz.Wave40.Wave40RedTeamAndMultiMapCancellation
open Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 1: Pillar 1 — Master 14-Way No-Divergence Rosetta Stone Directly on Frozen `Collatz.iter` -/

section Pillar1FourteenWayRosetta

private lemma tendsto_natCast_int_cofinite_42a :
    Tendsto (fun ℓ : ℕ => (ℓ : ℤ)) atTop cofinite := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs
  rw [Filter.mem_atTop_sets]
  let B : ℕ := hs.toFinset.sup (fun z : ℤ => z.toNat) + 1
  refine ⟨B, fun n hn => ?_⟩
  by_contra hnot
  have hmem : (n : ℤ) ∈ hs.toFinset := hs.mem_toFinset.mpr hnot
  have hle : ((n : ℤ).toNat) ≤ hs.toFinset.sup (fun z : ℤ => z.toNat) :=
    Finset.le_sup (f := fun z : ℤ => z.toNat) hmem
  have htoNat : (n : ℤ).toNat = n := Int.toNat_natCast n
  omega

/-- **Pillar 1 — Master 14-Way No-Divergence Rosetta Stone (`collatz_no_divergence_fourteen_way_rosetta_stone`):**
Single 14-way `List.TFAE` directly on frozen `Collatz.iter` boundedness uniting Wave 40B's 10
No-Divergence characterizations with Wave 40A's full `ℓ`-spectrum vanishing and `cofinite` decay
and Wave 41A's one-sided resonant defect target and phase-free Fejér energy criterion. -/
theorem collatz_no_divergence_fourteen_way_rosetta_stone :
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
        atTop = 0),
      -- (11) Full complex-frequency Mellin atomic spectrum vanishes: ∀ ℓ, μ̂(ℓ) = 0 (Wave 40A)
      (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0),
      -- (12) Cofinite decay of the Mellin atomic spectrum: ‖μ̂(ℓ)‖ → 0 along cofinite (Wave 40A)
      Tendsto (fun ℓ : ℤ => ‖atomicFourierCoeff ℓ‖) cofinite (nhds 0),
      -- (13) Purely one-sided resonant defect target: 0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ) (Wave 41A)
      (0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter),
      -- (14) Phase-free Fejér-weighted mean-square energy vanishes: E_L → 0 (Wave 41A)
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
  tfae_have 11 → 12 := by
    intro hall
    have h0 : (fun ℓ : ℤ => ‖atomicFourierCoeff ℓ‖) = fun _ => 0 := by
      funext ℓ; rw [hall ℓ, norm_zero]
    rw [h0]
    exact tendsto_const_nhds
  tfae_have 12 → 1 := by
    intro hcof
    have hnat : Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) :=
      hcof.comp tendsto_natCast_int_cofinite_42a
    exact (h40.out 4 1).mp hnat
  tfae_have 1 ↔ 13 := all_orbits_bounded_iff_resonant_liminf_re_nonneg
  tfae_have 1 ↔ 14 := all_orbits_bounded_iff_fejerEnergy_tendsto_zero
  tfae_finish

end Pillar1FourteenWayRosetta

/-! ## Section 2: Pillar 2 — Unconditional Positivity of `Re(λ_ℓ(x))`, Zero-Support on `3 ∣ x`, & Multi-Scale Shell Localization of `S_ℓ` -/

section Pillar2ResonantShellAnalysis

private lemma cPhase_eq_cos_add_sin_I_42a (θ : ℝ) :
    cPhase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold cPhase
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma cPhase_add_42a (a b : ℝ) : cPhase (a + b) = cPhase a * cPhase b := by
  unfold cPhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma cPhase_two_pi_int_42a (m : ℤ) : cPhase (2 * Real.pi * (m : ℝ)) = 1 := by
  unfold cPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

private lemma one_sub_cos_eq_two_sin_sq_42a (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h2 := Real.cos_two_mul' (θ / 2)
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  have heq : 2 * (θ / 2) = θ := by ring
  rw [heq] at h2
  nlinarith

/-- **Pillar 2.1 (`twistedLoss_re_eq_and_pos`):**
Unconditional strict positivity and exact cosine/sine representation of the real part of the
twisted attenuation loss `twistedLoss ℓ x` for EVERY frequency `ℓ : ℤ` and EVERY `x : ℕ`:
1. `(twistedLoss ℓ x).re = 1 - (3x / (3x + 1)) * cos(τ_ℓ log(1 + 1 / (3x)))`.
2. `(twistedLoss ℓ x).re - 1 / (3x + 1) = (6x / (3x + 1)) * sin(τ_ℓ log(1 + 1 / (3x)) / 2)^2`.
3. `1 / (3x + 1) ≤ (twistedLoss ℓ x).re` and `0 < (twistedLoss ℓ x).re` unconditionally!
4. `(twistedLoss ℓ x).re ≤ 2 - 1 / (3x + 1)`.
5. For `1 ≤ x`, equality `(twistedLoss ℓ x).re = 1 / (3x + 1)` holds if and only if
   `∃ k : ℤ, dyadicFreq ℓ * Real.log (1 + 1 / (3x)) = 2 * Real.pi * k`. -/
theorem twistedLoss_re_eq_and_pos (ℓ : ℤ) (x : ℕ) :
    (twistedLoss ℓ x).re =
      1 - (3 * (x : ℝ) / (3 * (x : ℝ) + 1)) *
        Real.cos (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))) ∧
    (twistedLoss ℓ x).re - 1 / (3 * (x : ℝ) + 1) =
      (6 * (x : ℝ) / (3 * (x : ℝ) + 1)) *
        Real.sin (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))) / 2) ^ 2 ∧
    1 / (3 * (x : ℝ) + 1) ≤ (twistedLoss ℓ x).re ∧
    0 < (twistedLoss ℓ x).re ∧
    (twistedLoss ℓ x).re ≤ 2 - 1 / (3 * (x : ℝ) + 1) ∧
    (1 ≤ x →
      ((twistedLoss ℓ x).re = 1 / (3 * (x : ℝ) + 1) ↔
        ∃ k : ℤ, dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))) = 2 * Real.pi * (k : ℝ))) := by
  set θ : ℝ := dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))
  set r : ℝ := 3 * (x : ℝ) / (3 * (x : ℝ) + 1)
  have hden : (0 : ℝ) < 3 * (x : ℝ) + 1 := by positivity
  have hre : (twistedLoss ℓ x).re = 1 - r * Real.cos θ := by
    unfold twistedLoss
    change (1 - (r : ℂ) * cPhase θ).re = 1 - r * Real.cos θ
    rw [cPhase_eq_cos_add_sin_I_42a θ, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h1mr : 1 - r = 1 / (3 * (x : ℝ) + 1) := by
    dsimp [r]; field_simp [hden.ne']; ring
  have hexcess : (twistedLoss ℓ x).re - 1 / (3 * (x : ℝ) + 1) =
      (6 * (x : ℝ) / (3 * (x : ℝ) + 1)) * Real.sin (θ / 2) ^ 2 := by
    rw [hre, ← h1mr]
    have h1 : 1 - r * Real.cos θ - (1 - r) = r * (1 - Real.cos θ) := by ring
    rw [h1, one_sub_cos_eq_two_sin_sq_42a θ]
    dsimp [r]; ring
  have hge : 1 / (3 * (x : ℝ) + 1) ≤ (twistedLoss ℓ x).re := by
    have hnn : 0 ≤ (6 * (x : ℝ) / (3 * (x : ℝ) + 1)) * Real.sin (θ / 2) ^ 2 := by positivity
    linarith
  have hpos : 0 < (twistedLoss ℓ x).re :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (3 * (x : ℝ) + 1)) hge
  have hle : (twistedLoss ℓ x).re ≤ 2 - 1 / (3 * (x : ℝ) + 1) := by
    rw [hre, ← h1mr]
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    nlinarith
  refine ⟨hre, hexcess, hge, hpos, hle, fun hx1 => ?_⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hcoeff_pos : (0 : ℝ) < 6 * (x : ℝ) / (3 * (x : ℝ) + 1) := by positivity
  constructor
  · intro heq
    have h0 : (6 * (x : ℝ) / (3 * (x : ℝ) + 1)) * Real.sin (θ / 2) ^ 2 = 0 := by linarith
    have hsin2 : Real.sin (θ / 2) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hcoeff_pos.ne'
    have hsin0 : Real.sin (θ / 2) = 0 := sq_eq_zero_iff.mp hsin2
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hhalf : θ / 2 = (k : ℝ) * Real.pi := by linarith
    have hsin0 : Real.sin (θ / 2) = 0 := by rw [hhalf]; exact Real.sin_int_mul_pi k
    rw [hsin0, zero_pow (by norm_num), mul_zero] at hexcess
    linarith

/-- **Pillar 2.2a (`one_add_twistedTrace_of_dvd_three`):**
For every integer frequency `ℓ : ℤ` and every multiple of `3`, `1 + twistedTrace ℓ x = 0`. -/
theorem one_add_twistedTrace_of_dvd_three (ℓ : ℤ) {x : ℕ} (hx : 3 ∣ x) :
    1 + twistedTrace ℓ x = 0 ∧ twistedTrace ℓ x + 1 = 0 := by
  rw [twistedTrace_of_dvd_three ℓ hx]
  norm_num

/-- Individual summand of `twistedTotalDefectLim ℓ` at `x : ℕ`. -/
noncomputable def twistedDefectTerm (ℓ : ℤ) (x : ℕ) : ℂ :=
  if x % 2 = 1 then
    ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
  else 0

/-- Finite shell partial sum `∑_{x ≤ X} twistedDefectTerm ℓ x`. -/
noncomputable def twistedDefectShell (ℓ : ℤ) (X : ℕ) : ℂ :=
  ∑ x ∈ Finset.range (X + 1), twistedDefectTerm ℓ x

/-- Infinite tail `∑'_{x > X} twistedDefectTerm ℓ x`. -/
noncomputable def twistedDefectTail (ℓ : ℤ) (X : ℕ) : ℂ :=
  ∑' x : ℕ, if X < x then twistedDefectTerm ℓ x else 0

/-- **Pillar 2.2b (`twistedTotalDefectLim_support_coprime_three`):**
1. Exact zero-support on `3 ∣ x`: the entire sum `S_ℓ = twistedTotalDefectLim ℓ` is supported
   strictly on `{x | x % 2 = 1 ∧ ¬ 3 ∣ x}`, equivalently `{x | x % 6 = 1 ∨ x % 6 = 5}`.
2. Phase-alignment necessity: since `Re(λ_ℓ(x)) > 0` unconditionally everywhere, if
   `(twistedTotalDefectLim ℓ).re < 0` then some `x ≡ 1, 5 (mod 6)` must satisfy
   `(twistedDefectTerm ℓ x).re < 0`; conversely if `(1 + H_ℓ(x)) * x^{i τ_ℓ}` were nonnegative real
   for every `x ≡ 1, 5 (mod 6)`, then `0 ≤ (twistedTotalDefectLim ℓ).re` unconditionally. -/
theorem twistedTotalDefectLim_support_coprime_three (ℓ : ℤ) :
    (twistedTotalDefectLim ℓ =
      ∑' x : ℕ,
        if x % 2 = 1 ∧ ¬ 3 ∣ x then
          ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0) ∧
    (twistedTotalDefectLim ℓ =
      ∑' x : ℕ,
        if x % 6 = 1 ∨ x % 6 = 5 then
          ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0) ∧
    ((twistedTotalDefectLim ℓ).re < 0 →
      ∃ x : ℕ, (x % 6 = 1 ∨ x % 6 = 5) ∧ (twistedDefectTerm ℓ x).re < 0) ∧
    ((∀ x : ℕ, (x % 6 = 1 ∨ x % 6 = 5) →
        0 ≤ ((1 + twistedTrace ℓ x) * dyadicPhase ℓ (x : ℝ)).re ∧
        ((1 + twistedTrace ℓ x) * dyadicPhase ℓ (x : ℝ)).im = 0) →
      0 ≤ (twistedTotalDefectLim ℓ).re) := by
  have h1 : twistedTotalDefectLim ℓ =
      ∑' x : ℕ,
        if x % 2 = 1 ∧ ¬ 3 ∣ x then
          ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0 := by
    unfold twistedTotalDefectLim
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · by_cases h3 : 3 ∣ x
      · simp [hx, h3, (one_add_twistedTrace_of_dvd_three ℓ h3).2]
      · simp [hx, h3]
    · simp [hx]
  have h2 : twistedTotalDefectLim ℓ =
      ∑' x : ℕ,
        if x % 6 = 1 ∨ x % 6 = 5 then
          ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0 := by
    rw [h1]
    refine tsum_congr fun x => ?_
    have hiff : (x % 2 = 1 ∧ ¬ 3 ∣ x) ↔ (x % 6 = 1 ∨ x % 6 = 5) := by omega
    simp [hiff]
  have hsumm : Summable (twistedDefectTerm ℓ) :=
    Summable.of_norm (twisted_mellin_telescoping_and_conservation_law.1 ℓ).2.2.1
  have hre_tsum : (twistedTotalDefectLim ℓ).re = ∑' x : ℕ, (twistedDefectTerm ℓ x).re := by
    change (∑' x : ℕ, twistedDefectTerm ℓ x).re = _
    exact Complex.re_tsum hsumm
  have h3 : (twistedTotalDefectLim ℓ).re < 0 →
      ∃ x : ℕ, (x % 6 = 1 ∨ x % 6 = 5) ∧ (twistedDefectTerm ℓ x).re < 0 := by
    intro hlt
    by_contra hall
    push Not at hall
    have hnn : ∀ x : ℕ, 0 ≤ (twistedDefectTerm ℓ x).re := by
      intro x
      by_cases hmod : x % 6 = 1 ∨ x % 6 = 5
      · exact hall x hmod
      · have hzero : twistedDefectTerm ℓ x = 0 := by
          unfold twistedDefectTerm
          by_cases hx : x % 2 = 1
          · have h3d : 3 ∣ x := by omega
            simp [hx, (one_add_twistedTrace_of_dvd_three ℓ h3d).2]
          · simp [hx]
        rw [hzero, Complex.zero_re]
    have hge0 : 0 ≤ (twistedTotalDefectLim ℓ).re := by
      rw [hre_tsum]; exact tsum_nonneg hnn
    linarith
  have h4 : (∀ x : ℕ, (x % 6 = 1 ∨ x % 6 = 5) →
        0 ≤ ((1 + twistedTrace ℓ x) * dyadicPhase ℓ (x : ℝ)).re ∧
        ((1 + twistedTrace ℓ x) * dyadicPhase ℓ (x : ℝ)).im = 0) →
      0 ≤ (twistedTotalDefectLim ℓ).re := by
    intro halign
    rw [hre_tsum]
    refine tsum_nonneg fun x => ?_
    by_cases hmod : x % 6 = 1 ∨ x % 6 = 5
    · have hx : x % 2 = 1 := by omega
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have ha := halign x hmod
      have hterm : twistedDefectTerm ℓ x =
          (((1 + twistedTrace ℓ x) * dyadicPhase ℓ (x : ℝ)) * twistedLoss ℓ x) / (x : ℂ) := by
        unfold twistedDefectTerm
        simp only [hx, ↓reduceIte]
        ring
      rw [hterm, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re, ha.2, zero_mul, sub_zero]
      exact div_nonneg (mul_nonneg ha.1 (twistedLoss_re_eq_and_pos ℓ x).2.2.2.1.le) hxpos.le
    · have hzero : twistedDefectTerm ℓ x = 0 := by
        unfold twistedDefectTerm
        by_cases hx : x % 2 = 1
        · have h3d : 3 ∣ x := by omega
          simp [hx, (one_add_twistedTrace_of_dvd_three ℓ h3d).2]
        · simp [hx]
      rw [hzero, Complex.zero_re]
  exact ⟨h1, h2, h3, h4⟩

private lemma inv_sq_tail_le_inv_42a {X : ℕ} (hX : 1 ≤ X) :
    Summable (fun x : ℕ => if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ∧
    (∑' x : ℕ, if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤ 1 / (X : ℝ) := by
  have htel : ∀ N : ℕ,
      ∑ x ∈ Finset.range N, (if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) ≤ 1 / (X : ℝ) := by
    intro N
    rcases le_total N (X + 1) with hle | hgt
    · have h0 : ∑ x ∈ Finset.range N, (if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := Finset.mem_range.mp hx
          have hnot : ¬ X < x := by omega
          simp [hnot]
      rw [h0]; positivity
    · have hfilt : (Finset.range N).filter (fun x => X < x) = Finset.Ico (X + 1) N := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_filter, hfilt]
      have hterm : ∑ x ∈ Finset.Ico (X + 1) N, (1 : ℝ) / (x : ℝ) ^ 2 ≤
          ∑ x ∈ Finset.Ico (X + 1) N, ((1 : ℝ) / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.mem_Ico] at hx
        have hxp : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
        have hxm : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x - 1 by omega)
        have hcast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
        have hrhs : (1 : ℝ) / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ) = 1 / (((x - 1 : ℕ) : ℝ) * (x : ℝ)) := by
          field_simp [hxm.ne', hxp.ne']; linarith
        rw [hrhs]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        rw [sq]; nlinarith
      refine hterm.trans ?_
      have ht : ∀ d : ℕ,
          ∑ x ∈ Finset.Ico (X + 1) (X + 1 + d), ((1 : ℝ) / ((x - 1 : ℕ) : ℝ) - 1 / (x : ℝ)) =
            1 / (X : ℝ) - 1 / ((X + d : ℕ) : ℝ) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep : Finset.Ico (X + 1) (X + 1 + (d + 1)) =
              insert (X + 1 + d) (Finset.Ico (X + 1) (X + 1 + d)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hstep, Finset.sum_insert (by simp), ih]
          have hsub : X + 1 + d - 1 = X + d := by omega
          have hadd : X + 1 + d = X + (d + 1) := by omega
          rw [hsub, hadd]; ring
      have hNd : N = X + 1 + (N - (X + 1)) := by omega
      rw [hNd, ht (N - (X + 1))]
      have hnn : (0 : ℝ) ≤ 1 / ((X + (N - (X + 1)) : ℕ) : ℝ) := by positivity
      linarith
  have hs := summable_of_sum_range_le (fun _ => by split_ifs <;> positivity) htel
  exact ⟨hs, hs.tsum_le_of_sum_range_le htel⟩

private lemma majorant_trace_inv_sq_summable_42a :
    Summable (fun x : ℕ =>
      if x % 2 = 1 then (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
      else 0) := by
  have h1sq : Summable (fun x : ℕ => if x % 2 = 1 then (1 : ℝ) / (x : ℝ) ^ 2 else 0) := by
    have h0 := (inv_sq_tail_le_inv_42a (X := 1) le_rfl).1
    have h1 : Summable (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ 2) := by
      have hadd := h0.add (summable_of_ne_finset_zero (s := Finset.range 2)
        (f := fun x : ℕ => if x ≤ 1 then (1 : ℝ) / (x : ℝ) ^ 2 else 0)
        fun x hx => by simp only [Finset.mem_range, not_lt] at hx; simp [show ¬ x ≤ 1 by omega])
      refine hadd.congr fun x => ?_
      by_cases hx : 1 < x
      · simp [hx, show ¬ x ≤ 1 by omega]
      · simp [hx, show x ≤ 1 by omega]
    refine h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun x => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have hprod0 := twistedLossTerm_prod_summable 0
  have hswap0 : Summable (fun p : ℕ × ℕ => ‖twistedLossTerm 0 p.2 p.1‖) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖twistedLossTerm 0 p.1 p.2‖)).mpr hprod0
  have hcol0 : Summable (fun x : ℕ => ∑' n : ℕ, ‖twistedLossTerm 0 n x‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap0).2
  have htr : Summable (fun x : ℕ =>
      if x % 2 = 1 then (∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2 else 0) := by
    refine (hcol0.mul_left 4).of_nonneg_of_le
      (fun x => by
        split_ifs
        · exact div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by positivity)
        · exact le_rfl) fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      have h3x : (0 : ℝ) < 3 * (x : ℝ) + 1 := by positivity
      have hpt : ∀ n : ℕ,
          |syrDensity (n + 1) x - syrDensity n x| / (x : ℝ) ^ 2 ≤ 4 * ‖twistedLossTerm 0 n x‖ := by
        intro n
        unfold twistedLossTerm syrRecipDiff syrDiff
        simp only [hx, ↓reduceIte, omegaPhase_zero, one_pow, one_mul, dyadicPhase_zero, mul_one,
          twisted_attenuation_factor_identity.2.2.2.1 x]
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_of_pos hxpos, abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 * (x : ℝ) + 1))]
        have hinv : 1 / (x : ℝ) ^ 2 ≤ 4 * ((1 / (x : ℝ)) * (1 / (3 * (x : ℝ) + 1))) := by
          have hrew : 4 * ((1 / (x : ℝ)) * (1 / (3 * (x : ℝ) + 1))) = 4 / ((x : ℝ) * (3 * (x : ℝ) + 1)) := by
            field_simp [hxpos.ne', h3x.ne']
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc |syrDensity (n + 1) x - syrDensity n x| / (x : ℝ) ^ 2
            = |syrDensity (n + 1) x - syrDensity n x| * (1 / (x : ℝ) ^ 2) := by ring
          _ ≤ |syrDensity (n + 1) x - syrDensity n x| * (4 * ((1 / (x : ℝ)) * (1 / (3 * (x : ℝ) + 1)))) :=
              mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
          _ = 4 * (|syrDensity (n + 1) x - syrDensity n x| / (x : ℝ) * (1 / (3 * (x : ℝ) + 1))) := by ring
      have hsL : Summable (fun n : ℕ => |syrDensity (n + 1) x - syrDensity n x| / (x : ℝ) ^ 2) :=
        (syracuse_density_pointwise_abs_summable hx).div_const _
      have hsR : Summable (fun n : ℕ => 4 * ‖twistedLossTerm 0 n x‖) :=
        (((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap0).1 x).mul_left 4
      rw [← tsum_div_const, ← tsum_mul_left]
      exact hsL.tsum_le_tsum hpt hsR
    · simp only [hx, ↓reduceIte]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => norm_nonneg _)
  refine (h1sq.add htr).congr fun x => ?_
  by_cases hx : x % 2 = 1
  · simp only [hx, ↓reduceIte]; ring
  · simp [hx]

/-- **Pillar 2.3 (`twistedDefect_shell_tail_bound`):**
Exact multi-scale shell/tail decomposition and absolute tail bound for `S_ℓ = twistedTotalDefectLim ℓ`:
1. `twistedTotalDefectLim ℓ = twistedDefectShell ℓ X + twistedDefectTail ℓ X`.
2. Both the complex tail and its `1/x^2` trace majorant are absolutely summable, with
   `‖twistedDefectTail ℓ X‖ ≤ ((1 + |τ_ℓ|) / 3) * ∑'_{x > X, odd, ¬3∣x} (1 + ∑'_n |ρ_{n+1}(x) - ρ_n(x)|) / x^2`
   and `≤ ((1 + |τ_ℓ|) / 3) * ∑'_{x > X, odd} (1 + ∑'_n |ρ_{n+1}(x) - ρ_n(x)|) / x^2`.
3. For the `1/x` background sum, beyond any threshold `X ≥ 1` with `A * (1 + |τ_ℓ|) ≤ X` (`A > 0`),
   the tail norm is `≤ 1 / (3 * A)` uniformly in `ℓ`. -/
theorem twistedDefect_shell_tail_bound (ℓ : ℤ) (X : ℕ) :
    twistedTotalDefectLim ℓ = twistedDefectShell ℓ X + twistedDefectTail ℓ X ∧
    Summable (fun x : ℕ => ‖if X < x then twistedDefectTerm ℓ x else 0‖) ∧
    Summable (fun x : ℕ =>
      if X < x ∧ x % 2 = 1 then
        (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
      else 0) ∧
    (‖twistedDefectTail ℓ X‖ ≤
      ((1 + |dyadicFreq ℓ|) / 3) *
        ∑' x : ℕ,
          if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
            (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
          else 0) ∧
    (‖twistedDefectTail ℓ X‖ ≤
      ((1 + |dyadicFreq ℓ|) / 3) *
        ∑' x : ℕ,
          if X < x ∧ x % 2 = 1 then
            (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
          else 0) ∧
    (∀ {A : ℝ}, 0 < A → 1 ≤ X → A * (1 + |dyadicFreq ℓ|) ≤ (X : ℝ) →
      ‖∑' x : ℕ, if X < x ∧ x % 2 = 1 then
          (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0‖ ≤ 1 / (3 * A)) := by
  have hnorm_all : Summable (fun x : ℕ => ‖twistedDefectTerm ℓ x‖) :=
    (twisted_mellin_telescoping_and_conservation_law.1 ℓ).2.2.1
  have htail_norm : Summable (fun x : ℕ => ‖if X < x then twistedDefectTerm ℓ x else 0‖) :=
    hnorm_all.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      split_ifs <;> simp [norm_nonneg]
  have hhead_sum : Summable (fun x : ℕ => if x < X + 1 then twistedDefectTerm ℓ x else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (X + 1)) fun x hx => by
      simp only [Finset.mem_range, not_lt] at hx
      simp [show ¬ x < X + 1 by omega]
  have hsplit : twistedTotalDefectLim ℓ = twistedDefectShell ℓ X + twistedDefectTail ℓ X := by
    have heq : (fun x : ℕ => twistedDefectTerm ℓ x) =
        fun x : ℕ => (if x < X + 1 then twistedDefectTerm ℓ x else 0) +
          (if X < x then twistedDefectTerm ℓ x else 0) := by
      funext x
      by_cases hx : X < x
      · simp [hx, show ¬ x < X + 1 by omega]
      · simp [hx, show x < X + 1 by omega]
    change (∑' x : ℕ, twistedDefectTerm ℓ x) = _
    rw [heq, Summable.tsum_add hhead_sum (Summable.of_norm htail_norm)]
    congr 1
    unfold twistedDefectShell
    rw [tsum_eq_sum (s := Finset.range (X + 1)) fun x hx => by
      simp only [Finset.mem_range, not_lt] at hx
      simp [show ¬ x < X + 1 by omega]]
    refine Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
  have hmaj_all := majorant_trace_inv_sq_summable_42a
  have hmaj_tail : Summable (fun x : ℕ =>
      if X < x ∧ x % 2 = 1 then
        (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
      else 0) :=
    hmaj_all.of_nonneg_of_le
      (fun x => by
        split_ifs
        · exact div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) (by positivity)
        · exact le_rfl)
      (fun x => by
        by_cases h1 : X < x <;> by_cases h2 : x % 2 = 1
        · simp [h1, h2]
        · simp [h1, h2]
        · simp only [h1, h2, false_and, ↓reduceIte]
          exact div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) (by positivity)
        · simp [h1, h2])
  have hmaj_cop3 : Summable (fun x : ℕ =>
      if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
        (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
      else 0) :=
    hmaj_tail.of_nonneg_of_le
      (fun x => by
        split_ifs
        · exact div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) (by positivity)
        · exact le_rfl)
      (fun x => by
        by_cases h1 : X < x <;> by_cases h2 : x % 2 = 1 <;> by_cases h3 : 3 ∣ x <;>
          simp [h1, h2, h3]
        exact div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) (by positivity))
  have hpt : ∀ x : ℕ,
      ‖if X < x then twistedDefectTerm ℓ x else 0‖ ≤
        ((1 + |dyadicFreq ℓ|) / 3) *
          (if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
            (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
           else 0) := by
    intro x
    by_cases hX : X < x
    · by_cases hx : x % 2 = 1
      · by_cases h3 : 3 ∣ x
        · simp only [hX, hx, h3, not_true_eq_false, and_false, ↓reduceIte, mul_zero,
            twistedDefectTerm, (one_add_twistedTrace_of_dvd_three ℓ h3).2, zero_div, zero_mul, norm_zero, le_rfl]
        · simp only [hX, hx, h3, not_false_eq_true, and_self, ↓reduceIte, twistedDefectTerm]
          have hx1 : 1 ≤ x := by omega
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, dyadicPhase_norm, mul_one]
          have htr1 : ‖twistedTrace ℓ x + 1‖ ≤ 1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x| := by
            calc ‖twistedTrace ℓ x + 1‖ ≤ ‖twistedTrace ℓ x‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ ≤ (∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) + 1 := by
                  rw [norm_one]; linarith [(twistedTrace_summable ℓ hx).2.2]
              _ = 1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x| := by ring
          have hloss := twisted_attenuation_factor_identity.2.1 ℓ hx1
          calc (‖twistedTrace ℓ x + 1‖ / (x : ℝ)) * ‖twistedLoss ℓ x‖
              ≤ ((1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ)) *
                  ((1 + |dyadicFreq ℓ|) / (3 * (x : ℝ))) :=
                mul_le_mul (div_le_div_of_nonneg_right htr1 hxpos.le) hloss (norm_nonneg _)
                  (div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) hxpos.le)
            _ = ((1 + |dyadicFreq ℓ|) / 3) *
                  ((1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2) := by
                rw [sq]; ring
      · simp [hX, hx, twistedDefectTerm]
    · simp [hX]
  have hbd_cop3 : ‖twistedDefectTail ℓ X‖ ≤
      ((1 + |dyadicFreq ℓ|) / 3) *
        ∑' x : ℕ,
          if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
            (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
          else 0 := by
    unfold twistedDefectTail
    calc ‖∑' x : ℕ, if X < x then twistedDefectTerm ℓ x else 0‖
        ≤ ∑' x : ℕ, ‖if X < x then twistedDefectTerm ℓ x else 0‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' x : ℕ, ((1 + |dyadicFreq ℓ|) / 3) *
            (if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
              (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
             else 0) :=
          htail_norm.tsum_le_tsum hpt (hmaj_cop3.mul_left _)
      _ = _ := by rw [tsum_mul_left]
  have hbd_odd : ‖twistedDefectTail ℓ X‖ ≤
      ((1 + |dyadicFreq ℓ|) / 3) *
        ∑' x : ℕ,
          if X < x ∧ x % 2 = 1 then
            (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
          else 0 := by
    refine hbd_cop3.trans (mul_le_mul_of_nonneg_left (hmaj_cop3.tsum_le_tsum (fun x => ?_) hmaj_tail) (by positivity))
    by_cases h1 : X < x <;> by_cases h2 : x % 2 = 1 <;> by_cases h3 : 3 ∣ x <;> simp [h1, h2, h3]
    exact div_nonneg (add_nonneg zero_le_one (tsum_nonneg fun _ => abs_nonneg _)) (by positivity)
  have hbg : ∀ {A : ℝ}, 0 < A → 1 ≤ X → A * (1 + |dyadicFreq ℓ|) ≤ (X : ℝ) →
      ‖∑' x : ℕ, if X < x ∧ x % 2 = 1 then
          (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
        else 0‖ ≤ 1 / (3 * A) := by
    intro A hA hX1 hAX
    have hinv := inv_sq_tail_le_inv_42a hX1
    have hbg_norm : Summable (fun x : ℕ =>
        ‖if X < x ∧ x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) :=
      (twisted_mellin_telescoping_and_conservation_law.1 ℓ).2.1.of_nonneg_of_le
        (fun _ => norm_nonneg _) fun x => by
          by_cases h1 : X < x <;> by_cases h2 : x % 2 = 1
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, false_and, ↓reduceIte, norm_zero, norm_nonneg]
          · simp [h1, h2]
    have hpt_bg : ∀ x : ℕ,
        ‖if X < x ∧ x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖ ≤
          ((1 + |dyadicFreq ℓ|) / 3) * (if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) := by
      intro x
      by_cases h1 : X < x
      · by_cases h2 : x % 2 = 1
        · simp only [h1, h2, and_self, ↓reduceIte]
          rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, dyadicPhase_norm, mul_one]
          have hloss := twisted_attenuation_factor_identity.2.1 ℓ (by omega : 1 ≤ x)
          calc (1 / (x : ℝ)) * ‖twistedLoss ℓ x‖
              ≤ (1 / (x : ℝ)) * ((1 + |dyadicFreq ℓ|) / (3 * (x : ℝ))) :=
                mul_le_mul_of_nonneg_left hloss (by positivity)
            _ = ((1 + |dyadicFreq ℓ|) / 3) * (1 / (x : ℝ) ^ 2) := by rw [sq]; ring
        · simp only [h1, h2, and_false, ↓reduceIte, norm_zero]; positivity
      · simp [h1]
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    calc ‖∑' x : ℕ, if X < x ∧ x % 2 = 1 then
            (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
          else 0‖
        ≤ ∑' x : ℕ, ‖if X < x ∧ x % 2 = 1 then
            (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
          else 0‖ := norm_tsum_le_tsum_norm hbg_norm
      _ ≤ ∑' x : ℕ, ((1 + |dyadicFreq ℓ|) / 3) * (if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) :=
          hbg_norm.tsum_le_tsum hpt_bg (hinv.1.mul_left _)
      _ = ((1 + |dyadicFreq ℓ|) / 3) * ∑' x : ℕ, (if X < x then (1 : ℝ) / (x : ℝ) ^ 2 else 0) := by
          rw [tsum_mul_left]
      _ ≤ ((1 + |dyadicFreq ℓ|) / 3) * (1 / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv.2 (by positivity)
      _ ≤ 1 / (3 * A) := by
          rw [show ((1 + |dyadicFreq ℓ|) / 3) * (1 / (X : ℝ)) = (1 + |dyadicFreq ℓ|) / (3 * (X : ℝ)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  exact ⟨hsplit, htail_norm, hmaj_tail, hbd_cop3, hbd_odd, hbg⟩

/-- Demodulated ray phase `u_t(ℓ) := ω_ℓ^t * (U^t r)^{i τ_ℓ} / R_∞(U^t r)` along a Syracuse ray. -/
noncomputable def rayPhase (ℓ : ℤ) (r t : ℕ) : ℂ :=
  (omegaPhase ℓ) ^ t * dyadicPhase ℓ (syrOdd r t : ℝ) / (rDiscInf (syrOdd r t) : ℂ)

private lemma twoVal_of_odd_42a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma twoVal_two_mul_42a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private lemma twoVal_spec_42a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_42a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_42a hodd]
      simpa using hodd

private lemma syr_spec_42a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_42a (Nat.succ_pos (3 * x))

private lemma syrOdd_odd_42a {x : ℕ} (hx : x % 2 = 1) (t : ℕ) : syrOdd x t % 2 = 1 := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih (syr_spec_42a x).2

private lemma syrOdd_add_42a (x a b : ℕ) : syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private lemma syrOdd_succ_42a (x t : ℕ) : syrOdd x (t + 1) = syr (syrOdd x t) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using syrOdd_add_42a x t 1

private lemma shortcutIter_add_42a (a b n : ℕ) :
    shortcutIter (a + b) n = shortcutIter b (shortcutIter a n) := by
  induction a generalizing n with
  | zero => simp [shortcutIter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (shortcut n)

private lemma shortcutIter_halve_42a (k y : ℕ) : shortcutIter k (2 ^ k * y) = y := by
  induction k generalizing y with
  | zero => simp [shortcutIter]
  | succ k ih =>
    have hev : (2 ^ (k + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (k + 1) * y) / 2 = 2 ^ k * y := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    change shortcutIter k (shortcut (2 ^ (k + 1) * y)) = y
    unfold shortcut
    simp only [hev, ↓reduceIte, hdiv]
    exact ih y

private lemma shortcutIter_syrVal_eq_syr_42a {x : ℕ} (hx : x % 2 = 1) :
    shortcutIter (syrVal x) x = syr x := by
  have hsp := syr_spec_42a x
  have hv_pos : 1 ≤ syrVal x := by
    by_contra h0
    have hv0 : syrVal x = 0 := by omega
    have h1 := hsp.1
    rw [hv0, pow_zero, one_mul] at h1
    have := hsp.2
    omega
  obtain ⟨a, ha⟩ : ∃ a, syrVal x = a + 1 := ⟨syrVal x - 1, by omega⟩
  have hstep0 : shortcut x = 2 ^ a * syr x := by
    unfold shortcut
    have hne : x % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hmul : 3 * x + 1 = 2 * (2 ^ a * syr x) := by
      rw [← hsp.1, ha, pow_succ', mul_assoc]
    rw [hmul, Nat.mul_div_right _ (by decide)]
  rw [ha, show a + 1 = 1 + a by omega, shortcutIter_add_42a]
  change shortcutIter a (shortcut x) = syr x
  rw [hstep0]
  exact shortcutIter_halve_42a a (syr x)

private lemma shortcutIter_syrValSum_eq_syrOdd_42a {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) (K : ℕ) :
    shortcutIter (syrValSum x₀ K) x₀ = syrOdd x₀ K := by
  induction K generalizing x₀ with
  | zero => simp [syrValSum, syrCValSum, shortcutIter, syrOdd,
      Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ K ih =>
    change shortcutIter (syrVal x₀ + syrValSum (syr x₀) K) x₀ = syrOdd (syr x₀) K
    rw [shortcutIter_add_42a, shortcutIter_syrVal_eq_syr_42a hx₀]
    exact ih (syr_spec_42a x₀).2

private lemma syrValSum_strictMono_42a {x₀ : ℕ} (hx₀ : x₀ % 2 = 1) :
    StrictMono (syrValSum x₀) := by
  have hsucc : ∀ (y k : ℕ), syrValSum y (k + 1) = syrValSum y k + syrVal (syrOdd y k) := by
    intro y k
    induction k generalizing y with
    | zero => simp [syrValSum, syrCValSum, syrOdd,
        Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
    | succ k ih =>
      change syrVal y + syrValSum (syr y) (k + 1) =
        syrVal y + syrValSum (syr y) k + syrVal (syrOdd (syr y) k)
      rw [ih (syr y)]; omega
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hodd : syrOdd x₀ k % 2 = 1 := syrOdd_odd_42a hx₀ k
  have hv_pos : 1 ≤ syrVal (syrOdd x₀ k) := by
    by_contra h0
    have hv0 : syrVal (syrOdd x₀ k) = 0 := by omega
    have hsp := syr_spec_42a (syrOdd x₀ k)
    have h1 := hsp.1
    rw [hv0, pow_zero, one_mul] at h1
    have := hsp.2
    omega
  rw [hsucc x₀ k]; omega

private lemma rDiscProd_nonneg_42a (x k : ℕ) : 0 ≤ rDiscProd x k := by
  unfold rDiscProd; exact Finset.prod_nonneg fun _ _ => by unfold rDisc; positivity

private lemma rDiscProd_le_one_42a (x k : ℕ) : rDiscProd x k ≤ 1 := by
  induction k with
  | zero => simp [rDiscProd]
  | succ k ih =>
    unfold rDiscProd
    rw [Finset.prod_range_succ]
    have h1 : rDisc (syrOdd x k) ≤ 1 := by
      unfold rDisc; rw [div_le_one (by positivity)]; linarith
    have h0 : 0 ≤ rDisc (syrOdd x k) := by unfold rDisc; positivity
    calc rDiscProd x k * rDisc (syrOdd x k) ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
      _ = 1 := mul_one 1

private lemma sourceL1Norm_summable_42a : Summable sourceL1Norm := by
  refine source_l1_first_moment_summable.of_nonneg_of_le sourceL1Norm_nonneg fun m => ?_
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa using mul_le_mul_of_nonneg_right h1 (sourceL1Norm_nonneg m)

/-- **Pillar 2.4 (`divergent_ray_telescoping_and_shell_localization`):**
Multi-scale resonant shell localization along any hypothetical divergent ray `r_t = syrOdd r t`
(`r ∈ B : DivComp`):
1. **Exact ray telescoping identity:** for every `ℓ : ℤ`, `t : ℕ`,
   `rayPhase ℓ r t = dyadicPhase ℓ (bernsteinHeight r) * ((rDiscInf r_t)⁻¹ * dyadicPhase ℓ (rDiscInf r_t))`,
   `rayPhase ℓ r t * twistedLoss ℓ r_t = rayPhase ℓ r t - rayPhase ℓ r (t + 1)`, and for every `T : ℕ`
   the leading resonant ray tail sums identically to
   `compFourierCoeff B ℓ * ((rDiscInf r_T)⁻¹ * dyadicPhase ℓ (rDiscInf r_T) - 1)`.
2. **Uniform-in-`(t, ℓ)` normalized trace bound & Wave-31B dyadic/shell localization:**
   There exists `C_r > 0` (independent of `t` and `ℓ`) such that:
   - `∀ t ℓ, ‖(twistedTrace ℓ r_t + 1) / r_t‖ ≤ C_r`.
   - For every `L : ℕ`, `∑'_{t : 2^L ≤ r_t} 1 / r_t ≤ 4 * shortcutRho ^ (L + 1) / (1 - shortcutRho)`.
   - For every `ℓ : ℤ` and `L : ℕ`,
     `‖∑'_{t : 2^L ≤ r_t} twistedDefectTerm ℓ r_t‖ ≤ (4 * C_r / (3 * (1 - shortcutRho))) * (1 + |τ_ℓ|) * shortcutRho ^ (L + 1)`.
   - **Unconditional uniform-in-`ℓ` `O(1/A)` polynomial-shell localization:** whenever `A > 0` and
     `A * (1 + |τ_ℓ|) ≤ 2^k`,
     `‖∑'_{t : 2^{23 k} ≤ r_t} twistedDefectTerm ℓ r_t‖ ≤ (4 * C_r / (3 * (1 - shortcutRho))) / A`.
   - **Exact linear-shell `r_t > A * (1 + |τ_ℓ|)` localization:**
     (a) Unconditionally pointwise: `A * (1 + |τ_ℓ|) < r_t → ‖twistedDefectTerm ℓ r_t‖ ≤ C_r / (3 * A)`.
     (b) For any ray with `O(1/Y)` reciprocal tail (`∀ Y > 0, ∑'_{r_t > Y} 1/r_t ≤ K / Y`),
         `‖∑'_{r_t > A (1 + |τ_ℓ|)} twistedDefectTerm ℓ r_t‖ ≤ (C_r * K / 3) / A` uniformly in `ℓ`. -/
theorem divergent_ray_telescoping_and_shell_localization (B : DivComp) {r : ℕ}
    (hr : inDivComp B r) :
    (∀ (ℓ : ℤ) (t : ℕ),
      rayPhase ℓ r t =
        dyadicPhase ℓ (bernsteinHeight r) *
          (((rDiscInf (syrOdd r t) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r t))) ∧
      rayPhase ℓ r t * twistedLoss ℓ (syrOdd r t) = rayPhase ℓ r t - rayPhase ℓ r (t + 1)) ∧
    (∀ (ℓ : ℤ) (T : ℕ),
      HasSum
        (fun k : ℕ =>
          compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k)))
        (compFourierCoeff B ℓ *
          (((rDiscInf (syrOdd r T) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r T)) - 1))) ∧
    (∃ C_r : ℝ, 0 < C_r ∧
      (∀ (t : ℕ) (ℓ : ℤ),
        ‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ ≤ C_r) ∧
      (∀ L : ℕ,
        ∑' t : ℕ, (if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) ≤
          4 * shortcutRho ^ (L + 1) / (1 - shortcutRho)) ∧
      (∀ (ℓ : ℤ) (L : ℕ),
        ‖∑' t : ℕ, if 2 ^ L ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ ≤
          (4 * C_r / (3 * (1 - shortcutRho))) * (1 + |dyadicFreq ℓ|) * shortcutRho ^ (L + 1)) ∧
      (∀ (ℓ : ℤ) {A : ℝ} (k : ℕ), 0 < A → A * (1 + |dyadicFreq ℓ|) ≤ (2 : ℝ) ^ k →
        ‖∑' t : ℕ, if 2 ^ (23 * k) ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ ≤
          (4 * C_r / (3 * (1 - shortcutRho))) / A) ∧
      (∀ (ℓ : ℤ) {A : ℝ} (t : ℕ), 0 < A → A * (1 + |dyadicFreq ℓ|) < (syrOdd r t : ℝ) →
        ‖twistedDefectTerm ℓ (syrOdd r t)‖ ≤ C_r / (3 * A)) ∧
      (∀ {K : ℝ}, 0 ≤ K →
        (∀ Y : ℝ, 0 < Y →
          ∑' t : ℕ, (if Y < (syrOdd r t : ℝ) then (1 : ℝ) / (syrOdd r t : ℝ) else 0) ≤ K / Y) →
        ∀ (ℓ : ℤ) {A : ℝ}, 0 < A →
          ‖∑' t : ℕ, if A * (1 + |dyadicFreq ℓ|) < (syrOdd r t : ℝ) then
              twistedDefectTerm ℓ (syrOdd r t)
            else 0‖ ≤ (C_r * K / 3) / A)) := by
  have hr_odd : r % 2 = 1 := hr.1.1
  have hr_div : IsDivergentOrbit r := hr.1.2
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hRr_pos : 0 < rDiscInf r := rDiscInf_pos_of_divergent hr_odd hr_div
  have hQr_pos : 0 < bernsteinHeight r :=
    div_pos (by exact_mod_cast (show 0 < r by omega)) hRr_pos
  have hrt_odd : ∀ t : ℕ, syrOdd r t % 2 = 1 := syrOdd_odd_42a hr_odd
  have hrt_div : ∀ t : ℕ, IsDivergentOrbit (syrOdd r t) := fun t =>
    ((inDivComp_syrOdd_iff hr_odd t).mp hr).1.2
  have hRt_pos : ∀ t : ℕ, 0 < rDiscInf (syrOdd r t) := fun t =>
    rDiscInf_pos_of_divergent (hrt_odd t) (hrt_div t)
  have hRt_ge : ∀ t : ℕ, rDiscInf r ≤ rDiscInf (syrOdd r t) := fun t => by
    have heq := rDiscInf_eq_rDiscProd_mul r t
    have hle1 := rDiscProd_le_one_42a r t
    have hnn := rDiscInf_nonneg (syrOdd r t)
    nlinarith
  -- Part 1: Exact rayPhase formula and telescoping step
  have hray_eq : ∀ (ℓ : ℤ) (t : ℕ),
      rayPhase ℓ r t =
        dyadicPhase ℓ (bernsteinHeight r) *
          (((rDiscInf (syrOdd r t) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r t))) := by
    intro ℓ t
    have hQt := bernsteinHeight_iter hr_odd hr_div t
    have hRtp := hRt_pos t
    have hy_eq : (syrOdd r t : ℝ) =
        ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSum r t) * bernsteinHeight r * rDiscInf (syrOdd r t) := by
      rw [← hQt]; unfold bernsteinHeight; field_simp [hRtp.ne']
    have hlog_y : Real.log (syrOdd r t : ℝ) =
        (t : ℝ) * Real.log 3 - (syrValSum r t : ℝ) * Real.log 2 +
        Real.log (bernsteinHeight r) + Real.log (rDiscInf (syrOdd r t)) := by
      rw [hy_eq, Real.log_mul (by positivity) hRtp.ne', Real.log_mul (by positivity) hQr_pos.ne',
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hph : (omegaPhase ℓ) ^ t * dyadicPhase ℓ (syrOdd r t : ℝ) =
        dyadicPhase ℓ (bernsteinHeight r) * dyadicPhase ℓ (rDiscInf (syrOdd r t)) := by
      rw [omegaPhase_pow]
      unfold dyadicPhase
      rw [← cPhase_add_42a, ← cPhase_add_42a, hlog_y]
      have harg : -(t : ℝ) * dyadicFreq ℓ * Real.log 3 +
            dyadicFreq ℓ * ((t : ℝ) * Real.log 3 - (syrValSum r t : ℝ) * Real.log 2 +
              Real.log (bernsteinHeight r) + Real.log (rDiscInf (syrOdd r t))) =
          (dyadicFreq ℓ * Real.log (bernsteinHeight r) + dyadicFreq ℓ * Real.log (rDiscInf (syrOdd r t))) +
            2 * Real.pi * ((-(ℓ * (syrValSum r t : ℤ)) : ℤ) : ℝ) := by
        unfold dyadicFreq; push_cast; field_simp [hlog2]; ring
      rw [harg, cPhase_add_42a, cPhase_two_pi_int_42a, mul_one]
    unfold rayPhase
    rw [hph, div_eq_mul_inv]
    ring
  have hray_step : ∀ (ℓ : ℤ) (t : ℕ),
      rayPhase ℓ r t * twistedLoss ℓ (syrOdd r t) = rayPhase ℓ r t - rayPhase ℓ r (t + 1) := by
    intro ℓ t
    have hR1 : rDiscInf (syrOdd r t) = rDisc (syrOdd r t) * rDiscInf (syrOdd r (t + 1)) := by
      have h := rDiscInf_eq_rDiscProd_mul (syrOdd r t) 1
      have hprod1 : rDiscProd (syrOdd r t) 1 = rDisc (syrOdd r t) := by
        unfold rDiscProd; simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
      rw [hprod1, ← syrOdd_add_42a] at h
      exact h
    have hRtp_c : ((rDiscInf (syrOdd r t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hRt_pos t).ne'
    have hRtp1_c : ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hRt_pos (t + 1)).ne'
    have hstep_c := twisted_attenuation_factor_identity.1 ℓ (hrt_odd t)
    rw [← syrOdd_succ_42a] at hstep_c
    have hrel : rayPhase ℓ r (t + 1) = rayPhase ℓ r t * (1 - twistedLoss ℓ (syrOdd r t)) := by
      unfold rayPhase
      have hR1_c : ((rDiscInf (syrOdd r t) : ℝ) : ℂ) =
          ((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
            ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ) := by
        unfold rDisc at hR1; exact_mod_cast hR1
      rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv]
      apply mul_right_cancel₀ hRtp_c
      have h1 : (omegaPhase ℓ) ^ t * omegaPhase ℓ * dyadicPhase ℓ (syrOdd r (t + 1) : ℝ) *
            ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ)⁻¹ * ((rDiscInf (syrOdd r t) : ℝ) : ℂ) =
          (omegaPhase ℓ) ^ t * (omegaPhase ℓ *
            (((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
              dyadicPhase ℓ (syrOdd r (t + 1) : ℝ))) := by
        rw [hR1_c]
        have hinv : ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ)⁻¹ *
            ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hRtp1_c
        calc (omegaPhase ℓ) ^ t * omegaPhase ℓ * dyadicPhase ℓ (syrOdd r (t + 1) : ℝ) *
              ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ)⁻¹ *
              (((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
                ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ))
            = (omegaPhase ℓ) ^ t * (omegaPhase ℓ *
                (((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
                  dyadicPhase ℓ (syrOdd r (t + 1) : ℝ))) *
              (((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ)⁻¹ *
                ((rDiscInf (syrOdd r (t + 1)) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hinv, mul_one]
      have h2 : (omegaPhase ℓ) ^ t * dyadicPhase ℓ (syrOdd r t : ℝ) *
            ((rDiscInf (syrOdd r t) : ℝ) : ℂ)⁻¹ * (1 - twistedLoss ℓ (syrOdd r t)) *
            ((rDiscInf (syrOdd r t) : ℝ) : ℂ) =
          (omegaPhase ℓ) ^ t * (dyadicPhase ℓ (syrOdd r t : ℝ) * (1 - twistedLoss ℓ (syrOdd r t))) := by
        calc (omegaPhase ℓ) ^ t * dyadicPhase ℓ (syrOdd r t : ℝ) *
              ((rDiscInf (syrOdd r t) : ℝ) : ℂ)⁻¹ * (1 - twistedLoss ℓ (syrOdd r t)) *
              ((rDiscInf (syrOdd r t) : ℝ) : ℂ)
            = (omegaPhase ℓ) ^ t * (dyadicPhase ℓ (syrOdd r t : ℝ) * (1 - twistedLoss ℓ (syrOdd r t))) *
              (((rDiscInf (syrOdd r t) : ℝ) : ℂ)⁻¹ * ((rDiscInf (syrOdd r t) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hRtp_c, mul_one]
      rw [h1, h2, hstep_c]
    linear_combination hrel
  -- Part 2: Exact HasSum for the leading resonant ray tail
  have hRt_tendsto_one : Tendsto (fun t : ℕ => rDiscInf (syrOdd r t)) atTop (nhds 1) := by
    have hdiv_t : Tendsto (fun t : ℕ => rDiscInf r / rDiscProd r t) atTop (nhds (rDiscInf r / rDiscInf r)) :=
      tendsto_const_nhds.div (rDiscProd_tendsto_rDiscInf r) hRr_pos.ne'
    rw [div_self hRr_pos.ne'] at hdiv_t
    refine hdiv_t.congr fun t => ?_
    have heq := rDiscInf_eq_rDiscProd_mul r t
    have hPne : rDiscProd r t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at heq; linarith
    field_simp [hPne]; linarith
  have hray_hasSum : ∀ (ℓ : ℤ) (T : ℕ),
      HasSum
        (fun k : ℕ =>
          compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k)))
        (compFourierCoeff B ℓ *
          (((rDiscInf (syrOdd r T) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r T)) - 1)) := by
    intro ℓ T
    have hrec_sum : Summable (fun k : ℕ => (1 : ℝ) / (syrOdd r (T + k) : ℝ)) :=
      (divergent_odd_reciprocal_summable hr_odd hr_div).comp_injective (fun a b h => by omega)
    have hnorm_sum : Summable (fun k : ℕ =>
        ‖compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k))‖) := by
      refine (hrec_sum.mul_left
        (‖compAmplitude B r (omegaPhase ℓ)‖ * (1 / rDiscInf r) * ((1 + |dyadicFreq ℓ|) / 3))).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun k => ?_
      have hrt1 : 1 ≤ syrOdd r (T + k) := by have := hrt_odd (T + k); omega
      have hnorm_ray : ‖rayPhase ℓ r (T + k)‖ ≤ 1 / rDiscInf r := by
        unfold rayPhase
        rw [norm_div, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, dyadicPhase_norm,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hRt_pos (T + k))]
        exact one_div_le_one_div_of_le hRr_pos (hRt_ge (T + k))
      have hloss := twisted_attenuation_factor_identity.2.1 ℓ hrt1
      rw [norm_mul, norm_mul]
      calc ‖compAmplitude B r (omegaPhase ℓ)‖ * ‖rayPhase ℓ r (T + k)‖ * ‖twistedLoss ℓ (syrOdd r (T + k))‖
          ≤ ‖compAmplitude B r (omegaPhase ℓ)‖ * (1 / rDiscInf r) *
              ((1 + |dyadicFreq ℓ|) / (3 * (syrOdd r (T + k) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm_ray (norm_nonneg _)) hloss
              (norm_nonneg _) (by positivity)
        _ = ‖compAmplitude B r (omegaPhase ℓ)‖ * (1 / rDiscInf r) * ((1 + |dyadicFreq ℓ|) / 3) *
              (1 / (syrOdd r (T + k) : ℝ)) := by ring
    have hsumm := Summable.of_norm hnorm_sum
    have hpart : ∀ N : ℕ,
        ∑ k ∈ Finset.range N,
          compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k)) =
        compAmplitude B r (omegaPhase ℓ) * (rayPhase ℓ r T - rayPhase ℓ r (T + N)) := by
      intro N
      have htel : ∀ M : ℕ, ∑ k ∈ Finset.range M, (rayPhase ℓ r (T + k) - rayPhase ℓ r (T + k + 1)) =
          rayPhase ℓ r T - rayPhase ℓ r (T + M) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      calc ∑ k ∈ Finset.range N,
            compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k))
          = compAmplitude B r (omegaPhase ℓ) *
              ∑ k ∈ Finset.range N, (rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = compAmplitude B r (omegaPhase ℓ) *
              ∑ k ∈ Finset.range N, (rayPhase ℓ r (T + k) - rayPhase ℓ r (T + k + 1)) := by
            congr 1; refine Finset.sum_congr rfl fun k _ => hray_step ℓ (T + k)
        _ = compAmplitude B r (omegaPhase ℓ) * (rayPhase ℓ r T - rayPhase ℓ r (T + N)) := by
            rw [htel N]
    have hshift : Tendsto (fun N : ℕ => rDiscInf (syrOdd r (T + N))) atTop (nhds 1) :=
      hRt_tendsto_one.comp ((tendsto_add_atTop_nat T).congr fun a => Nat.add_comm a T)
    have hinv_t : Tendsto (fun N : ℕ => (((rDiscInf (syrOdd r (T + N)) : ℝ) : ℂ)⁻¹)) atTop (nhds 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hshift).inv₀ one_ne_zero
    have hph_t : Tendsto (fun N : ℕ => dyadicPhase ℓ (rDiscInf (syrOdd r (T + N)))) atTop (nhds 1) := by
      have hlog : Tendsto (fun N : ℕ => dyadicFreq ℓ * Real.log (rDiscInf (syrOdd r (T + N)))) atTop (nhds 0) := by
        simpa using (Real.continuousAt_log one_ne_zero |>.tendsto.comp hshift).const_mul (dyadicFreq ℓ)
      have hc : Continuous (fun θ : ℝ => cPhase θ) := by
        unfold cPhase; exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have h0 := hc.continuousAt.tendsto.comp hlog
      have hc0 : cPhase 0 = 1 := by unfold cPhase; simp
      rwa [hc0] at h0
    have hray_lim : Tendsto (fun N : ℕ => rayPhase ℓ r (T + N)) atTop (nhds (dyadicPhase ℓ (bernsteinHeight r))) := by
      have hmul := tendsto_const_nhds (x := dyadicPhase ℓ (bernsteinHeight r)) |>.mul (hinv_t.mul hph_t)
      simp only [mul_one] at hmul
      exact hmul.congr fun N => (hray_eq ℓ (T + N)).symm
    have hlim_part : Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.range N,
            compAmplitude B r (omegaPhase ℓ) * rayPhase ℓ r (T + k) * twistedLoss ℓ (syrOdd r (T + k)))
        atTop
        (nhds (compFourierCoeff B ℓ *
          (((rDiscInf (syrOdd r T) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r T)) - 1))) := by
      have hsub := (tendsto_const_nhds (x := rayPhase ℓ r T) |>.sub hray_lim).const_mul
        (compAmplitude B r (omegaPhase ℓ))
      have hrhs : compAmplitude B r (omegaPhase ℓ) * (rayPhase ℓ r T - dyadicPhase ℓ (bernsteinHeight r)) =
          compFourierCoeff B ℓ *
            (((rDiscInf (syrOdd r T) : ℝ) : ℂ)⁻¹ * dyadicPhase ℓ (rDiscInf (syrOdd r T)) - 1) := by
        rw [compFourierCoeff_eq_dyadicPhase_mul_compAmplitude B hr ℓ, hray_eq ℓ T]
        ring
      rw [hrhs] at hsub
      exact hsub.congr fun N => (hpart N).symm
    have heq_lim := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hlim_part
    rw [← heq_lim]
    exact hsumm.hasSum
  -- Part 3: Uniform-in-(t, ℓ) normalized trace bound C_r > 0
  obtain ⟨T₀, hT₀⟩ := (divergent_ray_uniform_twisted_resonance B hr).1 1 zero_lt_one
  have hA_bd : ∀ ℓ : ℤ, ‖compAmplitude B r (omegaPhase ℓ)‖ ≤ ∑' m : ℕ, sourceL1Norm m := by
    intro ℓ
    have habs := compAmplitude_abs_summable B r (omegaPhase_norm ℓ)
    have houter : Summable (fun m : ℕ =>
        ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0‖) :=
      habs.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => norm_sum_le _ _
    have hsrc_sum : Summable sourceL1Norm := sourceL1Norm_summable_42a
    unfold compAmplitude
    calc ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
            else 0‖
        ≤ ∑' m : ℕ, ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
            else 0‖ := norm_tsum_le_tsum_norm houter
      _ ≤ ∑' m : ℕ, sourceL1Norm m :=
          houter.tsum_le_tsum (fun m => (norm_sum_le _ _).trans (habs.2 m)) hsrc_sum
  let M_tail : ℝ := (1 + ∑' m : ℕ, sourceL1Norm m) / rDiscInf r + 1
  let headF : ℕ → ℝ := fun j =>
    (∑' n : ℕ, |syrDensity (n + 1) (syrOdd r j) - syrDensity n (syrOdd r j)|) + 1
  let C_r : ℝ := max M_tail ((Finset.range (T₀ + 1)).sum headF)
  have hCr_pos : 0 < C_r := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    dsimp [M_tail]
    have hnn : 0 ≤ ∑' m : ℕ, sourceL1Norm m := tsum_nonneg fun m =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hCr_bound : ∀ (t : ℕ) (ℓ : ℤ),
      ‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ ≤ C_r := by
    intro t ℓ
    have hrt1 : (1 : ℝ) ≤ (syrOdd r t : ℝ) := by exact_mod_cast (show 1 ≤ syrOdd r t by have := hrt_odd t; omega)
    have hrt_pos : (0 : ℝ) < (syrOdd r t : ℝ) := by linarith
    by_cases ht : T₀ ≤ t
    · have hres := hT₀ t ht ℓ
      have hnorm_w : ‖(omegaPhase ℓ) ^ (-(t : ℤ))‖ = 1 := by
        rw [norm_zpow, omegaPhase_norm, one_zpow]
      have hRt_norm : ‖((rDiscInf (syrOdd r t) : ℝ) : ℂ)‖ = rDiscInf (syrOdd r t) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hRt_pos t)]
      have h1 : ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ))‖ ≤
          1 + ∑' m : ℕ, sourceL1Norm m := by
        have htri := norm_le_norm_sub_add
          ((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)))
          (compAmplitude B r (omegaPhase ℓ))
        linarith [hA_bd ℓ]
      rw [norm_mul, norm_mul, hnorm_w, one_mul, hRt_norm] at h1
      have hH_div : ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ ≤
          (1 + ∑' m : ℕ, sourceL1Norm m) / rDiscInf r := by
        rw [le_div_iff₀ hRr_pos]
        calc ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ * rDiscInf r
            ≤ ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ * rDiscInf (syrOdd r t) :=
              mul_le_mul_of_nonneg_left (hRt_ge t) (norm_nonneg _)
          _ = rDiscInf (syrOdd r t) * ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ := by ring
          _ ≤ 1 + ∑' m : ℕ, sourceL1Norm m := h1
      have hsp : (twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ) =
          twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ) + 1 / (syrOdd r t : ℂ) := by ring
      rw [hsp]
      have h1_le : ‖(1 : ℂ) / (syrOdd r t : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_one, Complex.norm_natCast, div_le_one hrt_pos]; exact hrt1
      calc ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ) + 1 / (syrOdd r t : ℂ)‖
          ≤ ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ + ‖(1 : ℂ) / (syrOdd r t : ℂ)‖ := norm_add_le _ _
        _ ≤ M_tail := by dsimp [M_tail]; linarith
        _ ≤ C_r := le_max_left _ _
    · have hmem : t ∈ Finset.range (T₀ + 1) := Finset.mem_range.mpr (by omega)
      have htr := (twistedTrace_summable ℓ (hrt_odd t)).2.2
      have hhead_nn : ∀ j ∈ Finset.range (T₀ + 1), 0 ≤ headF j := fun j _ =>
        add_nonneg (tsum_nonneg fun _ => abs_nonneg _) zero_le_one
      have hle_sum : headF t ≤ (Finset.range (T₀ + 1)).sum headF :=
        Finset.single_le_sum hhead_nn hmem
      rw [norm_div, Complex.norm_natCast]
      calc ‖twistedTrace ℓ (syrOdd r t) + 1‖ / (syrOdd r t : ℝ)
          ≤ ‖twistedTrace ℓ (syrOdd r t) + 1‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hrt1
        _ = ‖twistedTrace ℓ (syrOdd r t) + 1‖ := div_one _
        _ ≤ ‖twistedTrace ℓ (syrOdd r t)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ headF t := by dsimp [headF]; rw [norm_one]; linarith
        _ ≤ C_r := hle_sum.trans (le_max_right _ _)
  -- Part 4: Unconditional Wave-31B dyadic ray reciprocal tail bound on `syrOdd r t`
  have h31b := divergent_shortcut_reciprocal_tail_bound hr_odd hr_div
  have hrho_pos : 0 < shortcutRho := h31b.1.1
  have hrho_lt97 : shortcutRho < 97 / 100 := h31b.1.2.1
  have hrho_lt1 : shortcutRho < 1 := h31b.1.2.2
  have hray_rec_tail : ∀ L : ℕ,
      ∑' t : ℕ, (if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) ≤
        4 * shortcutRho ^ (L + 1) / (1 - shortcutRho) := by
    intro L
    have hcomp : ∀ t : ℕ,
        (if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) =
        (fun k : ℕ => if 2 ^ L ≤ shortcutIter k r then (1 : ℝ) / (shortcutIter k r : ℝ) else 0)
          (syrValSum r t) := fun t => by
      dsimp only
      rw [shortcutIter_syrValSum_eq_syrOdd_42a hr_odd t]
    have hsh_sum : Summable (fun k : ℕ =>
        if 2 ^ L ≤ shortcutIter k r then (1 : ℝ) / (shortcutIter k r : ℝ) else 0) :=
      h31b.2.1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun k => by
        by_cases h : 2 ^ L ≤ shortcutIter k r
        · simp [h]
        · simp only [h, ↓reduceIte]; positivity
    have hle_inj : (∑' t : ℕ, if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) ≤
        ∑' k : ℕ, if 2 ^ L ≤ shortcutIter k r then (1 : ℝ) / (shortcutIter k r : ℝ) else 0 := by
      simp_rw [hcomp]
      have hsub_sum := hsh_sum.comp_injective (syrValSum_strictMono_42a hr_odd).injective
      refine hsub_sum.tsum_le_of_sum_range_le fun N => ?_
      change ∑ t ∈ Finset.range N,
          (if 2 ^ L ≤ shortcutIter (syrValSum r t) r then (1 : ℝ) / (shortcutIter (syrValSum r t) r : ℝ) else 0) ≤ _
      have himg : ∑ t ∈ Finset.range N,
            (if 2 ^ L ≤ shortcutIter (syrValSum r t) r then (1 : ℝ) / (shortcutIter (syrValSum r t) r : ℝ) else 0) =
          ∑ k ∈ (Finset.range N).image (syrValSum r),
            (if 2 ^ L ≤ shortcutIter k r then (1 : ℝ) / (shortcutIter k r : ℝ) else 0) := by
        rw [Finset.sum_image (fun a _ b _ h => (syrValSum_strictMono_42a hr_odd).injective h)]
      rw [himg]
      exact hsh_sum.sum_le_tsum _ fun _ _ => by split_ifs <;> positivity
    exact hle_inj.trans (h31b.2.2 L)
  -- Helper pointwise defect norm bound on `syrOdd r t`
  have hdef_pt : ∀ (ℓ : ℤ) (t : ℕ),
      ‖twistedDefectTerm ℓ (syrOdd r t)‖ ≤ (C_r * (1 + |dyadicFreq ℓ|) / 3) * (1 / (syrOdd r t : ℝ)) := by
    intro ℓ t
    unfold twistedDefectTerm
    simp only [hrt_odd t, ↓reduceIte]
    rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one]
    have hrt1 : 1 ≤ syrOdd r t := by have := hrt_odd t; omega
    calc ‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ * ‖twistedLoss ℓ (syrOdd r t)‖
        ≤ C_r * ((1 + |dyadicFreq ℓ|) / (3 * (syrOdd r t : ℝ))) :=
          mul_le_mul (hCr_bound t ℓ) (twisted_attenuation_factor_identity.2.1 ℓ hrt1)
            (norm_nonneg _) hCr_pos.le
      _ = (C_r * (1 + |dyadicFreq ℓ|) / 3) * (1 / (syrOdd r t : ℝ)) := by ring
  have hray_def_dyad : ∀ (ℓ : ℤ) (L : ℕ),
      ‖∑' t : ℕ, if 2 ^ L ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ ≤
        (4 * C_r / (3 * (1 - shortcutRho))) * (1 + |dyadicFreq ℓ|) * shortcutRho ^ (L + 1) := by
    intro ℓ L
    have hrec_L : Summable (fun t : ℕ => if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) :=
      (divergent_odd_reciprocal_summable hr_odd hr_div).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) fun t => by
          by_cases h : 2 ^ L ≤ syrOdd r t
          · simp [h]
          · simp only [h, ↓reduceIte]; positivity
    have hnorm_L : Summable (fun t : ℕ =>
        ‖if 2 ^ L ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖) :=
      (hrec_L.mul_left (C_r * (1 + |dyadicFreq ℓ|) / 3)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun t => by
          by_cases h : 2 ^ L ≤ syrOdd r t
          · simp only [h, ↓reduceIte]; exact hdef_pt ℓ t
          · simp [h]
    calc ‖∑' t : ℕ, if 2 ^ L ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖
        ≤ ∑' t : ℕ, ‖if 2 ^ L ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ :=
          norm_tsum_le_tsum_norm hnorm_L
      _ ≤ ∑' t : ℕ, (C_r * (1 + |dyadicFreq ℓ|) / 3) *
            (if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) :=
          hnorm_L.tsum_le_tsum (fun t => by
            by_cases h : 2 ^ L ≤ syrOdd r t
            · simp only [h, ↓reduceIte]; exact hdef_pt ℓ t
            · simp [h]) (hrec_L.mul_left _)
      _ = (C_r * (1 + |dyadicFreq ℓ|) / 3) *
            ∑' t : ℕ, (if 2 ^ L ≤ syrOdd r t then (1 : ℝ) / (syrOdd r t : ℝ) else 0) := by
          rw [tsum_mul_left]
      _ ≤ (C_r * (1 + |dyadicFreq ℓ|) / 3) * (4 * shortcutRho ^ (L + 1) / (1 - shortcutRho)) :=
          mul_le_mul_of_nonneg_left (hray_rec_tail L) (by positivity)
      _ = (4 * C_r / (3 * (1 - shortcutRho))) * (1 + |dyadicFreq ℓ|) * shortcutRho ^ (L + 1) := by
          have h1m : 1 - shortcutRho ≠ 0 := sub_ne_zero.mpr hrho_lt1.ne'
          field_simp [h1m]
  have hpoly_shell : ∀ (ℓ : ℤ) {A : ℝ} (k : ℕ), 0 < A → A * (1 + |dyadicFreq ℓ|) ≤ (2 : ℝ) ^ k →
      ‖∑' t : ℕ, if 2 ^ (23 * k) ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ ≤
        (4 * C_r / (3 * (1 - shortcutRho))) / A := by
    intro ℓ A k hA hAk
    have hrho23 : shortcutRho ^ 23 ≤ 1 / 2 := by
      have h1 : shortcutRho ^ 23 ≤ (97 / 100 : ℝ) ^ 23 :=
        pow_le_pow_left₀ hrho_pos.le hrho_lt97.le 23
      have h2 : (97 / 100 : ℝ) ^ 23 ≤ 1 / 2 := by norm_num
      exact h1.trans h2
    have hrho_pow : shortcutRho ^ (23 * k + 1) ≤ 1 / (2 : ℝ) ^ k := by
      calc shortcutRho ^ (23 * k + 1)
          = (shortcutRho ^ 23) ^ k * shortcutRho := by rw [pow_succ, pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hrho23 k) hrho_lt1.le hrho_pos.le (by positivity)
        _ = 1 / (2 : ℝ) ^ k := by rw [mul_one, one_div_pow]
    have hinv2k : (1 + |dyadicFreq ℓ|) * (1 / (2 : ℝ) ^ k) ≤ 1 / A := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hA]; linarith
    calc ‖∑' t : ℕ, if 2 ^ (23 * k) ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖
        ≤ (4 * C_r / (3 * (1 - shortcutRho))) * (1 + |dyadicFreq ℓ|) * shortcutRho ^ (23 * k + 1) :=
          hray_def_dyad ℓ (23 * k)
      _ ≤ (4 * C_r / (3 * (1 - shortcutRho))) * ((1 + |dyadicFreq ℓ|) * (1 / (2 : ℝ) ^ k)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrho_pow (by positivity))
            (div_nonneg (by positivity) (by linarith))
      _ ≤ (4 * C_r / (3 * (1 - shortcutRho))) * (1 / A) :=
          mul_le_mul_of_nonneg_left hinv2k (div_nonneg (by positivity) (by linarith))
      _ = (4 * C_r / (3 * (1 - shortcutRho))) / A := by ring
  have hpt_lin : ∀ (ℓ : ℤ) {A : ℝ} (t : ℕ), 0 < A → A * (1 + |dyadicFreq ℓ|) < (syrOdd r t : ℝ) →
      ‖twistedDefectTerm ℓ (syrOdd r t)‖ ≤ C_r / (3 * A) := by
    intro ℓ A t hA hlt
    have hrt_pos : (0 : ℝ) < (syrOdd r t : ℝ) := by exact_mod_cast (show 0 < syrOdd r t by have := hrt_odd t; omega)
    calc ‖twistedDefectTerm ℓ (syrOdd r t)‖
        ≤ (C_r * (1 + |dyadicFreq ℓ|) / 3) * (1 / (syrOdd r t : ℝ)) := hdef_pt ℓ t
      _ = C_r * (1 + |dyadicFreq ℓ|) / (3 * (syrOdd r t : ℝ)) := by ring
      _ ≤ C_r / (3 * A) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hlin_tail : ∀ {K : ℝ}, 0 ≤ K →
      (∀ Y : ℝ, 0 < Y →
        ∑' t : ℕ, (if Y < (syrOdd r t : ℝ) then (1 : ℝ) / (syrOdd r t : ℝ) else 0) ≤ K / Y) →
      ∀ (ℓ : ℤ) {A : ℝ}, 0 < A →
        ‖∑' t : ℕ, if A * (1 + |dyadicFreq ℓ|) < (syrOdd r t : ℝ) then
            twistedDefectTerm ℓ (syrOdd r t)
          else 0‖ ≤ (C_r * K / 3) / A := by
    intro K hK hKtail ℓ A hA
    set Y : ℝ := A * (1 + |dyadicFreq ℓ|)
    have hYpos : 0 < Y := by dsimp [Y]; positivity
    have hrec_Y : Summable (fun t : ℕ => if Y < (syrOdd r t : ℝ) then (1 : ℝ) / (syrOdd r t : ℝ) else 0) :=
      (divergent_odd_reciprocal_summable hr_odd hr_div).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) fun t => by
          by_cases h : Y < (syrOdd r t : ℝ)
          · simp [h]
          · simp only [h, ↓reduceIte]; positivity
    have hnorm_Y : Summable (fun t : ℕ =>
        ‖if Y < (syrOdd r t : ℝ) then twistedDefectTerm ℓ (syrOdd r t) else 0‖) :=
      (hrec_Y.mul_left (C_r * (1 + |dyadicFreq ℓ|) / 3)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun t => by
          by_cases h : Y < (syrOdd r t : ℝ)
          · simp only [h, ↓reduceIte]; exact hdef_pt ℓ t
          · simp [h]
    calc ‖∑' t : ℕ, if Y < (syrOdd r t : ℝ) then twistedDefectTerm ℓ (syrOdd r t) else 0‖
        ≤ ∑' t : ℕ, ‖if Y < (syrOdd r t : ℝ) then twistedDefectTerm ℓ (syrOdd r t) else 0‖ :=
          norm_tsum_le_tsum_norm hnorm_Y
      _ ≤ ∑' t : ℕ, (C_r * (1 + |dyadicFreq ℓ|) / 3) *
            (if Y < (syrOdd r t : ℝ) then (1 : ℝ) / (syrOdd r t : ℝ) else 0) :=
          hnorm_Y.tsum_le_tsum (fun t => by
            by_cases h : Y < (syrOdd r t : ℝ)
            · simp only [h, ↓reduceIte]; exact hdef_pt ℓ t
            · simp [h]) (hrec_Y.mul_left _)
      _ = (C_r * (1 + |dyadicFreq ℓ|) / 3) *
            ∑' t : ℕ, (if Y < (syrOdd r t : ℝ) then (1 : ℝ) / (syrOdd r t : ℝ) else 0) := by
          rw [tsum_mul_left]
      _ ≤ (C_r * (1 + |dyadicFreq ℓ|) / 3) * (K / Y) :=
          mul_le_mul_of_nonneg_left (hKtail Y hYpos) (by positivity)
      _ = (C_r * K / 3) / A := by
          dsimp [Y]
          have h1p : (1 + |dyadicFreq ℓ|) ≠ 0 := by positivity
          field_simp [hA.ne', h1p]
  exact ⟨fun ℓ t => ⟨hray_eq ℓ t, hray_step ℓ t⟩, hray_hasSum,
    ⟨C_r, hCr_pos, hCr_bound, hray_rec_tail, hray_def_dyad, hpoly_shell, hpt_lin, hlin_tail⟩⟩

end Pillar2ResonantShellAnalysis

/-! ## Section 3: Pillar 3 — Unbounded-Run `{12, 21}^ℕ` Exclusions & Closed Shift-Invariant Bounded-Run Entropy-`1` Limit -/

section Pillar3UnboundedRunAndEntropyOne

/-- Realization of a binary word `b : ℕ → Bool` as a `{12, 21}^ℕ` paired Collatz orbit directly on
frozen `Collatz.iter`. -/
def RealizesPairedCollatz (b : ℕ → Bool) : Prop :=
  ∃ u : ℕ → ℕ, (∀ n, 3 ≤ u n) ∧ (∀ n, 8 * u (n + 1) = 9 * u n + bitNat b n) ∧
    (∀ n, Collatz.iter 5 (2 * u n - 5) = 2 * u (n + 1) - 5)

/-- **Pillar 3.1a (`realizesPairedCollatz_iff_realizesNineEighths`):**
Exact equivalence between `{12, 21}^ℕ` realization on frozen `Collatz.iter` and positive integer
`9/8` realization, transferring Wave 39B's `R_L(b) = o(8^L)` criterion directly to `Collatz.iter`. -/
theorem realizesPairedCollatz_iff_realizesNineEighths (b : ℕ → Bool) :
    (RealizesPairedCollatz b ↔ RealizesNineEighths b) ∧
    ((∃ t, b t = true) →
      (RealizesPairedCollatz b ↔
        Tendsto (fun L => (colResidue b L : ℝ) / (8 : ℝ) ^ L) atTop (nhds 0))) := by
  have hiff : RealizesPairedCollatz b ↔ RealizesNineEighths b := by
    constructor
    · rintro ⟨u, hu3, hrec, _⟩
      exact ⟨u, by have := hu3 0; omega, hrec⟩
    · rintro ⟨u, hu1, hrec⟩
      have hu7 := realizesNineEighths_ge_seven hu1 hrec
      refine ⟨u, fun n => by have := hu7 n; omega, hrec, fun n => ?_⟩
      exact paired_five_steps (by have := hu7 n; omega) (bitNat_le_one b n) (hrec n)
  exact ⟨hiff, fun hnz => hiff.trans (realizable_nine_eighths_iff_column_residue_little_o hnz)⟩

/-! ### Part 3A — Explicit Uncountable Full-Entropy (`dim = 1`) Unbounded-Run `{12, 21}^ℕ` Exclusion -/

private lemma two_mul_add_five_le_eighteen_pow_two (j : ℕ) :
    2 * j + 5 ≤ 18 * 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

private instance neZero_eight_pow_42a (L : ℕ) : NeZero (8 ^ L) := ⟨by positivity⟩

private lemma colResidue_flip_last_42a {b₀ b₁ : ℕ → Bool} {L : ℕ} (hL : 1 ≤ L)
    (hagree : ∀ t < 18 * L - 1, b₁ t = b₀ t)
    (hb0 : b₀ (18 * L - 1) = false) (hb1 : b₁ (18 * L - 1) = true) :
    (colResidue b₁ L : ZMod (8 ^ L)) =
      (colResidue b₀ L : ZMod (8 ^ L)) + ((7 * 8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) := by
  have hpoly : colPoly b₁ L = colPoly b₀ L + 8 ^ (L - 1) := by
    unfold colPoly
    have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range L, f j =
        (∑ j ∈ Finset.range (L - 1), f j) + f (L - 1) := by
      intro f
      conv_lhs => rw [show L = (L - 1) + 1 by omega]
      exact Finset.sum_range_succ f (L - 1)
    rw [hsplit, hsplit]
    have hlt : ∑ j ∈ Finset.range (L - 1), 8 ^ j * 9 ^ (L - 1 - j) * colCount b₁ L j =
        ∑ j ∈ Finset.range (L - 1), 8 ^ j * 9 ^ (L - 1 - j) * colCount b₀ L j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      apply congrArg (8 ^ j * 9 ^ (L - 1 - j) * ·)
      unfold colCount bitNat
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hidx_lt : i * L + j < 18 * L - 1 := by
        have h1 : i * L ≤ 17 * L := Nat.mul_le_mul_right L (by omega)
        omega
      rw [hagree (i * L + j) hidx_lt]
    rw [hlt]
    have hlast : colCount b₁ L (L - 1) = colCount b₀ L (L - 1) + 1 := by
      unfold colCount
      rw [show (18 : ℕ) = 17 + 1 by decide]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      have h17 : ∑ i ∈ Finset.range 17, bitNat b₁ (i * L + (L - 1)) =
          ∑ i ∈ Finset.range 17, bitNat b₀ (i * L + (L - 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        unfold bitNat
        have hidx_lt : i * L + (L - 1) < 18 * L - 1 := by
          have h1 : i * L ≤ 16 * L := Nat.mul_le_mul_right L (by omega)
          omega
        rw [hagree (i * L + (L - 1)) hidx_lt]
      rw [h17, show 17 * L + (L - 1) = 18 * L - 1 by omega]
      unfold bitNat; rw [hb0, hb1]; simp
    rw [hlast]; simp only [Nat.sub_self, pow_zero, mul_one]; ring
  have hcancel : ∀ x y : ZMod (8 ^ L), (9 ^ L : ZMod (8 ^ L)) * x = (9 ^ L : ZMod (8 ^ L)) * y → x = y := by
    intro x y h
    have h1 := congrArg (fun z => (9 ^ L : ZMod (8 ^ L))⁻¹ * z) h
    change (9 ^ L : ZMod (8 ^ L))⁻¹ * ((9 ^ L : ZMod (8 ^ L)) * x) =
      (9 ^ L : ZMod (8 ^ L))⁻¹ * ((9 ^ L : ZMod (8 ^ L)) * y) at h1
    rw [← mul_assoc, ← mul_assoc, mul_comm ((9 ^ L : ZMod (8 ^ L))⁻¹), nine_pow_mul_inv_zmod,
      one_mul, one_mul] at h1
    exact h1
  apply hcancel
  have hs0 : (9 ^ L : ZMod (8 ^ L)) * (colResidue b₀ L : ZMod (8 ^ L)) = -(colPoly b₀ L : ZMod (8 ^ L)) :=
    eq_neg_of_add_eq_zero_left (colResidue_spec b₀ L)
  have hs1 : (9 ^ L : ZMod (8 ^ L)) * (colResidue b₁ L : ZMod (8 ^ L)) = -(colPoly b₁ L : ZMod (8 ^ L)) :=
    eq_neg_of_add_eq_zero_left (colResidue_spec b₁ L)
  have h98 : (9 ^ L : ZMod (8 ^ L)) * ((7 * 8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) =
      -((8 ^ (L - 1) : ℕ) : ZMod (8 ^ L)) := by
    have h9mod8 : ∀ n : ℕ, (9 ^ n) % 8 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h9L := h9mod8 L
    obtain ⟨q, hq⟩ : ∃ q, 9 ^ L = 8 * q + 1 := ⟨9 ^ L / 8, by omega⟩
    have hid : 9 ^ L * (7 * 8 ^ (L - 1)) + 8 ^ (L - 1) = (7 * q + 1) * 8 ^ L := by
      have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hq, h8L]; ring
    have hcast := congrArg (fun n : ℕ => (n : ZMod (8 ^ L))) hid
    push_cast at hcast
    have h8z : (8 ^ L : ZMod (8 ^ L)) = 0 := by
      have h : ((8 ^ L : ℕ) : ZMod (8 ^ L)) = 0 := ZMod.natCast_self (8 ^ L)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    rw [h8z, mul_zero] at hcast
    exact eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_mul, Nat.cast_pow] using hcast)
  rw [mul_add, hs1, hs0, h98, hpoly]
  push_cast; ring

/-- Recursive construction of a binary word with:
- greedy 18-row kill bits at `18 * 2^j - 1` guaranteeing `colResidue b (2^j) ≥ 8^{2^j - 1}`,
- planted `true`-runs of length `j + 1` at `[18 * 2^j, 18 * 2^j + j + 1)`,
- planted `false`-runs of length `j + 1` at `[18 * 2^j + j + 1, 18 * 2^j + 2 * (j + 1))`,
- arbitrary free choice `c n` at all remaining positions `n`. -/
def buildUnboundedRunWord (c : ℕ → Bool) (n : ℕ) : Bool :=
  if ∃ j ≤ n, n = 18 * 2 ^ j - 1 then
    let L := (n + 1) / 18
    let b0 : ℕ → Bool := fun t => if t < n then buildUnboundedRunWord c t else false
    if colResidue b0 L < 8 ^ (L - 1) then true else false
  else if ∃ j ≤ n, 18 * 2 ^ j ≤ n ∧ n < 18 * 2 ^ j + (j + 1) then
    true
  else if ∃ j ≤ n, 18 * 2 ^ j + (j + 1) ≤ n ∧ n < 18 * 2 ^ j + 2 * (j + 1) then
    false
  else
    c n

/-- The explicit uncountable full-entropy (`dim = 1`) family of `{12, 21}^ℕ` words with unbounded
runs of BOTH `true` (`21`) and `false` (`12`), every member of which is unconditionally excluded
from `RealizesNineEighths` and `RealizesPairedCollatz` on frozen `Collatz.iter`. -/
def UnboundedRunExcludedFamily : Set (ℕ → Bool) :=
  { b | ∃ c : ℕ → Bool, b = buildUnboundedRunWord c }

/-- Exact set of length-`N` prefixes attained by `UnboundedRunExcludedFamily`. -/
noncomputable def unboundedRunPrefixes (N : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun w => ∃ b ∈ UnboundedRunExcludedFamily, ∀ i : Fin N, b i.val = w i

private lemma pow_two_lt_or_ge_block (j₁ j₂ : ℕ) (h : j₁ < j₂) :
    18 * 2 ^ j₁ + 2 * (j₁ + 1) + 1 < 18 * 2 ^ j₂ - 1 := by
  have hle : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := two_mul_add_five_le_eighteen_pow_two j₁
  have hp1 : 1 ≤ 2 ^ j₁ := Nat.one_le_pow j₁ 2 (by decide)
  rw [pow_succ] at hle
  omega

private lemma buildUnboundedRunWord_kill (c : ℕ → Bool) (j : ℕ) :
    8 ^ (2 ^ j - 1) ≤ colResidue (buildUnboundedRunWord c) (2 ^ j) := by
  set L := 2 ^ j with hL_def
  have hL_pos : 1 ≤ L := Nat.one_le_pow j 2 (by decide)
  set n := 18 * L - 1 with hn_def
  have hex : ∃ j' ≤ n, n = 18 * 2 ^ j' - 1 := by
    refine ⟨j, ?_, rfl⟩
    have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hL_calc : (n + 1) / 18 = L := by
    rw [hn_def, Nat.sub_add_cancel (by omega), Nat.mul_div_right _ (by decide)]
  let b0 : ℕ → Bool := fun t => if t < n then buildUnboundedRunWord c t else false
  have hval : buildUnboundedRunWord c n =
      if colResidue b0 L < 8 ^ (L - 1) then true else false := by
    conv_lhs => rw [buildUnboundedRunWord]
    rw [ite_eq_left hex, hL_calc]
  by_cases hlt : colResidue b0 L < 8 ^ (L - 1)
  · have hbn : buildUnboundedRunWord c n = true := by rw [hval, ite_eq_left hlt]
    have hagree : ∀ t < 18 * L - 1, buildUnboundedRunWord c t = b0 t := by
      intro t ht; dsimp [b0]; rw [← hn_def] at ht; rw [ite_eq_left ht]
    have hb0_last : b0 (18 * L - 1) = false := by dsimp [b0]; rw [← hn_def]; simp
    have hflip := colResidue_flip_last_42a (b₀ := b0) (b₁ := buildUnboundedRunWord c) hL_pos
      hagree hb0_last (by rwa [← hn_def])
    have hsum_lt : colResidue b0 L + 7 * 8 ^ (L - 1) < 8 ^ L := by
      have h8L : 8 ^ L = 8 * 8 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have hEq : colResidue (buildUnboundedRunWord c) L = colResidue b0 L + 7 * 8 ^ (L - 1) := by
      have hv := congrArg ZMod.val hflip
      rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (colResidue_lt _ L), Nat.mod_eq_of_lt hsum_lt] at hv
      exact hv
    rw [hEq]; omega
  · have hbn : buildUnboundedRunWord c n = false := by rw [hval, ite_eq_right hlt]
    have hcongr : colResidue (buildUnboundedRunWord c) L = colResidue b0 L := by
      apply colResidue_congr_colCount
      intro r hr
      unfold colCount bitNat
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hle : i * L + r ≤ n := by
        rw [hn_def]
        have h1 : i * L ≤ 17 * L := Nat.mul_le_mul_right L (by omega)
        omega
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · simp only [b0, hlt', ↓reduceIte]
      · rw [heq', hbn]; simp only [b0, lt_irrefl, ↓reduceIte]
    rw [hcongr]; omega

private lemma buildUnboundedRunWord_true_run (c : ℕ → Bool) (j t : ℕ) (ht : t < j + 1) :
    buildUnboundedRunWord c (18 * 2 ^ j + t) = true := by
  set n := 18 * 2 ^ j + t with hn_def
  have hnot_kill : ¬ ∃ j' ≤ n, n = 18 * 2 ^ j' - 1 := by
    rintro ⟨j', _, heq⟩
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · have := pow_two_lt_or_ge_block j' j hlt; omega
    · have : 1 ≤ 2 ^ j' := Nat.one_le_pow j' 2 (by decide); omega
    · have := pow_two_lt_or_ge_block j j' hgt; omega
  have htrue : ∃ j' ≤ n, 18 * 2 ^ j' ≤ n ∧ n < 18 * 2 ^ j' + (j' + 1) := by
    refine ⟨j, ?_, by omega, by omega⟩
    have := Nat.lt_two_pow_self (n := j); omega
  conv_lhs => rw [buildUnboundedRunWord]
  rw [ite_eq_right hnot_kill, ite_eq_left htrue]

private lemma buildUnboundedRunWord_false_run (c : ℕ → Bool) (j t : ℕ) (ht : t < j + 1) :
    buildUnboundedRunWord c (18 * 2 ^ j + (j + 1) + t) = false := by
  set n := 18 * 2 ^ j + (j + 1) + t with hn_def
  have hnot_kill : ¬ ∃ j' ≤ n, n = 18 * 2 ^ j' - 1 := by
    rintro ⟨j', _, heq⟩
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · have := pow_two_lt_or_ge_block j' j hlt; omega
    · have : 1 ≤ 2 ^ j' := Nat.one_le_pow j' 2 (by decide); omega
    · have := pow_two_lt_or_ge_block j j' hgt; omega
  have hnot_true : ¬ ∃ j' ≤ n, 18 * 2 ^ j' ≤ n ∧ n < 18 * 2 ^ j' + (j' + 1) := by
    rintro ⟨j', _, hlo, hhi⟩
    rcases lt_trichotomy j' j with hlt | rfl | hgt
    · have := pow_two_lt_or_ge_block j' j hlt; omega
    · omega
    · have := pow_two_lt_or_ge_block j j' hgt; omega
  have hfalse : ∃ j' ≤ n, 18 * 2 ^ j' + (j' + 1) ≤ n ∧ n < 18 * 2 ^ j' + 2 * (j' + 1) := by
    refine ⟨j, ?_, by omega, by omega⟩
    have := Nat.lt_two_pow_self (n := j); omega
  conv_lhs => rw [buildUnboundedRunWord]
  rw [ite_eq_right hnot_kill, ite_eq_right hnot_true, ite_eq_left hfalse]

private lemma buildUnboundedRunWord_free (c : ℕ → Bool) {n : ℕ}
    (hfree : ∀ j : ℕ, ¬ (18 * 2 ^ j - 1 ≤ n ∧ n < 18 * 2 ^ j + 2 * (j + 1))) :
    buildUnboundedRunWord c n = c n := by
  have h1 : ¬ ∃ j ≤ n, n = 18 * 2 ^ j - 1 := by
    rintro ⟨j, _, rfl⟩
    exact hfree j ⟨le_rfl, by have := Nat.one_le_pow j 2 (by decide); omega⟩
  have h2 : ¬ ∃ j ≤ n, 18 * 2 ^ j ≤ n ∧ n < 18 * 2 ^ j + (j + 1) := by
    rintro ⟨j, _, hlo, hhi⟩
    exact hfree j ⟨by omega, by omega⟩
  have h3 : ¬ ∃ j ≤ n, 18 * 2 ^ j + (j + 1) ≤ n ∧ n < 18 * 2 ^ j + 2 * (j + 1) := by
    rintro ⟨j, _, hlo, hhi⟩
    exact hfree j ⟨by omega, by omega⟩
  conv_lhs => rw [buildUnboundedRunWord]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma witness_free_pos_42a (k : ℕ) :
    ∀ j : ℕ, ¬ (18 * 2 ^ j - 1 ≤ 18 * 2 ^ k + 2 * (k + 1) ∧
      18 * 2 ^ k + 2 * (k + 1) < 18 * 2 ^ j + 2 * (j + 1)) := by
  intro j ⟨hlo, hhi⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have := pow_two_lt_or_ge_block j k hlt; omega
  · omega
  · have := pow_two_lt_or_ge_block k j hgt; omega

/-- **Pillar 3.1b (`unbounded_run_nine_eighths_full_entropy_exclusion`):**
Breaks bounded-run confinement completely: `UnboundedRunExcludedFamily ⊆ {12, 21}^ℕ` is an
explicit **uncountable, full-entropy (`1` bit/symbol!)** family of words such that:
1. Every `b ∈ UnboundedRunExcludedFamily` has **arbitrarily long unbounded runs** of BOTH `true`
   (`21`) AND `false` (`12`).
2. Every `b ∈ UnboundedRunExcludedFamily` satisfies `8^{2^j - 1} ≤ colResidue b (2^j)` for all `j`,
   hence `¬ RealizesNineEighths b` and `¬ RealizesPairedCollatz b` (zero Collatz realization).
3. Uncountable: admits an explicit injection `(ℕ → Bool) ↪ UnboundedRunExcludedFamily`, hence
   `¬ Set.Countable UnboundedRunExcludedFamily`.
4. Full entropy `1` bit/symbol:
   `∀ N, 2 ^ (N - (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3)) ≤ (unboundedRunPrefixes N).card`, and
   `Tendsto (fun N => Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ)) atTop (nhds 1)`. -/
theorem unbounded_run_nine_eighths_full_entropy_exclusion :
    (∀ b ∈ UnboundedRunExcludedFamily,
      (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = true) ∧
      (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = false) ∧
      (∀ j : ℕ, 8 ^ (2 ^ j - 1) ≤ colResidue b (2 ^ j)) ∧
      ¬ RealizesNineEighths b ∧
      ¬ RealizesPairedCollatz b) ∧
    (∃ ι : (ℕ → Bool) → (ℕ → Bool),
      Function.Injective ι ∧ ∀ g : ℕ → Bool, ι g ∈ UnboundedRunExcludedFamily) ∧
    ¬ Set.Countable UnboundedRunExcludedFamily ∧
    (∀ N : ℕ,
      2 ^ (N - (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3)) ≤ (unboundedRunPrefixes N).card) ∧
    Tendsto (fun N : ℕ => Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
  -- Part 1: Properties of every word in UnboundedRunExcludedFamily
  have hpart1 : ∀ b ∈ UnboundedRunExcludedFamily,
      (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = true) ∧
      (∀ R : ℕ, ∃ n : ℕ, ∀ t < R, b (n + t) = false) ∧
      (∀ j : ℕ, 8 ^ (2 ^ j - 1) ≤ colResidue b (2 ^ j)) ∧
      ¬ RealizesNineEighths b ∧
      ¬ RealizesPairedCollatz b := by
    rintro b ⟨c, rfl⟩
    have htr : ∀ R : ℕ, ∃ n : ℕ, ∀ t < R, buildUnboundedRunWord c (n + t) = true := fun R =>
      ⟨18 * 2 ^ R, fun t ht => buildUnboundedRunWord_true_run c R t (by omega)⟩
    have hfa : ∀ R : ℕ, ∃ n : ℕ, ∀ t < R, buildUnboundedRunWord c (n + t) = false := fun R =>
      ⟨18 * 2 ^ R + (R + 1), fun t ht => buildUnboundedRunWord_false_run c R t (by omega)⟩
    have hkill := buildUnboundedRunWord_kill c
    have hnz : ∃ t, buildUnboundedRunWord c t = true :=
      ⟨18 * 2 ^ 0 + 0, buildUnboundedRunWord_true_run c 0 0 (by omega)⟩
    have hnot98 : ¬ RealizesNineEighths (buildUnboundedRunWord c) := by
      intro hreal
      have ht := (realizable_nine_eighths_iff_column_residue_little_o hnz).mp hreal
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨L₀, hL₀⟩ := ht (1 / 8) (by norm_num)
      have hge := hL₀ (2 ^ L₀) (le_of_lt Nat.lt_two_pow_self)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hge
      have hkj : (8 : ℝ) ^ (2 ^ L₀ - 1) ≤ (colResidue (buildUnboundedRunWord c) (2 ^ L₀) : ℝ) := by
        exact_mod_cast hkill L₀
      have h8L : (8 : ℝ) ^ (2 ^ L₀) = 8 * (8 : ℝ) ^ (2 ^ L₀ - 1) := by
        have hpos : 1 ≤ 2 ^ L₀ := Nat.one_le_pow L₀ 2 (by decide)
        conv_lhs => rw [show 2 ^ L₀ = (2 ^ L₀ - 1) + 1 by omega, pow_succ']
      have hdiv : (1 : ℝ) / 8 ≤ (colResidue (buildUnboundedRunWord c) (2 ^ L₀) : ℝ) / (8 : ℝ) ^ (2 ^ L₀) := by
        rw [h8L, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hnotCol : ¬ RealizesPairedCollatz (buildUnboundedRunWord c) :=
      fun h => hnot98 ((realizesPairedCollatz_iff_realizesNineEighths _).1.mp h)
    exact ⟨htr, hfa, hkill, hnot98, hnotCol⟩
  -- Part 2: Explicit injection (ℕ → Bool) ↪ UnboundedRunExcludedFamily & uncountability
  let ι : (ℕ → Bool) → (ℕ → Bool) := fun g =>
    buildUnboundedRunWord fun n =>
      if h : ∃ k ≤ n, n = 18 * 2 ^ k + 2 * (k + 1) then g (Nat.find h) else false
  have hι_mem : ∀ g : ℕ → Bool, ι g ∈ UnboundedRunExcludedFamily := fun g => ⟨_, rfl⟩
  have hι_eval : ∀ (g : ℕ → Bool) (k : ℕ), ι g (18 * 2 ^ k + 2 * (k + 1)) = g k := by
    intro g k
    dsimp only [ι]
    rw [buildUnboundedRunWord_free _ (witness_free_pos_42a k)]
    have hex : ∃ k' ≤ 18 * 2 ^ k + 2 * (k + 1), 18 * 2 ^ k + 2 * (k + 1) = 18 * 2 ^ k' + 2 * (k' + 1) := by
      refine ⟨k, ?_, rfl⟩
      have := Nat.lt_two_pow_self (n := k); omega
    have hfind : Nat.find hex = k := by
      have hsp := Nat.find_spec hex
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_two_lt_or_ge_block _ _ hlt; omega
      · have := pow_two_lt_or_ge_block _ _ hgt; omega
    rw [dite_eq_left hex, hfind]
  have hι_inj : Function.Injective ι := by
    intro g₁ g₂ heq
    funext k
    have h1 := congrFun heq (18 * 2 ^ k + 2 * (k + 1))
    rwa [hι_eval g₁ k, hι_eval g₂ k] at h1
  have huncount : ¬ Set.Countable UnboundedRunExcludedFamily := by
    intro hcount
    rw [Set.countable_iff_exists_injective] at hcount
    obtain ⟨f, hf⟩ := hcount
    let g : ℕ → Bool := fun n =>
      if h : ∃ x : UnboundedRunExcludedFamily, f x = n then
        !(Classical.choose h).1 (18 * 2 ^ n + 2 * (n + 1))
      else false
    let x₀ : UnboundedRunExcludedFamily := ⟨ι g, hι_mem g⟩
    set n₀ : ℕ := f x₀
    have hex_f : ∃ x : UnboundedRunExcludedFamily, f x = n₀ := ⟨x₀, rfl⟩
    have hch : Classical.choose hex_f = x₀ := hf (Classical.choose_spec hex_f)
    have hval : (ι g) (18 * 2 ^ n₀ + 2 * (n₀ + 1)) = g n₀ := hι_eval g n₀
    have hdiag : g n₀ = !((ι g) (18 * 2 ^ n₀ + 2 * (n₀ + 1))) := by
      dsimp only [g]
      rw [dite_eq_left hex_f, hch]
    rw [hval] at hdiag
    cases h : g n₀ <;> simp [h] at hdiag
  -- Part 3: Exact prefix-count lower bound & entropy-1 limit
  have hpref_card : ∀ N : ℕ,
      2 ^ (N - (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3)) ≤ (unboundedRunPrefixes N).card := by
    intro N
    let bad : Finset ℕ := (Finset.range (Nat.log 2 N + 1)).biUnion
      (fun j => Finset.Ico (18 * 2 ^ j - 1) (18 * 2 ^ j + 2 * (j + 1)))
    let free : Finset ℕ := (Finset.range N) \ bad
    have hbad_card : bad.card ≤ (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) := by
      calc bad.card
          ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1),
              (Finset.Ico (18 * 2 ^ j - 1) (18 * 2 ^ j + 2 * (j + 1))).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 N + 1), (2 * Nat.log 2 N + 3) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            rw [Nat.card_Ico]
            have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
            omega
        _ = (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hfree_card : N - (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) ≤ free.card := by
      have hs : N - bad.card ≤ free.card := by
        have h := Finset.le_card_sdiff bad (Finset.range N)
        simpa only [Finset.card_range] using h
      omega
    have hfree_ok : ∀ n ∈ free, ∀ j : ℕ,
        ¬ (18 * 2 ^ j - 1 ≤ n ∧ n < 18 * 2 ^ j + 2 * (j + 1)) := by
      intro n hn j ⟨hlo, hhi⟩
      rw [Finset.mem_sdiff, Finset.mem_range] at hn
      apply hn.2
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨hlo, hhi⟩⟩
      have h2j : 2 ^ j ≤ n := by have := Nat.one_le_pow j 2 (by decide); omega
      have hlog : j ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
    -- Map `(free → Bool)` injectively into `unboundedRunPrefixes N`
    let φ : (free → Bool) → (Fin N → Bool) := fun f i =>
      buildUnboundedRunWord (fun n => if h : n ∈ free then f ⟨n, h⟩ else false) i.val
    have hmaps : ∀ f ∈ (Finset.univ : Finset (free → Bool)), φ f ∈ unboundedRunPrefixes N := by
      intro f _
      simp only [unboundedRunPrefixes, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨buildUnboundedRunWord (fun n => if h : n ∈ free then f ⟨n, h⟩ else false),
        ⟨_, rfl⟩, fun i => rfl⟩
    have hinj : Set.InjOn φ (Finset.univ : Finset (free → Bool)) := by
      intro f₁ _ f₂ _ heq
      funext ⟨n, hn⟩
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1
      have h1 := congrFun heq ⟨n, hnN⟩
      dsimp only [φ] at h1
      rw [buildUnboundedRunWord_free _ (hfree_ok n hn),
        buildUnboundedRunWord_free _ (hfree_ok n hn)] at h1
      simpa [hn] using h1
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    have hcard_dom : (Finset.univ : Finset (free → Bool)).card = 2 ^ free.card := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const]
      simp
    rw [hcard_dom] at hle
    exact (Nat.pow_le_pow_right (by decide) hfree_card).trans hle
  -- Entropy-1 limit via squeeze theorem
  have hent_lim : Tendsto (fun N : ℕ => Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ))
      atTop (nhds 1) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hhi : ∀ N : ℕ, 1 ≤ N → Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ) ≤ 1 := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hcard_le : (unboundedRunPrefixes N).card ≤ 2 ^ N := by
        calc (unboundedRunPrefixes N).card ≤ (Finset.univ : Finset (Fin N → Bool)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ N := by simp
      have hcard_pos : (0 : ℝ) < ((unboundedRunPrefixes N).card : ℝ) := by
        have h1 : 1 ≤ (unboundedRunPrefixes N).card := by
          have := hpref_card N
          have hpow : 1 ≤ 2 ^ (N - (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3)) :=
            Nat.one_le_pow _ 2 (by decide)
          omega
        exact_mod_cast (show 0 < (unboundedRunPrefixes N).card by omega)
      rw [div_le_one hNpos]
      calc Real.logb 2 ((unboundedRunPrefixes N).card : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ N) :=
            Real.logb_le_logb_of_le (by norm_num) hcard_pos (by exact_mod_cast hcard_le)
        _ = (N : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlo : ∀ N : ℕ, 1 ≤ N →
        1 - (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) / (N : ℝ) ≤
          Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      set E := (Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N - E) := by positivity
      have hlb : ((N - E : ℕ) : ℝ) ≤ Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) := by
        calc ((N - E : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (N - E)) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          _ ≤ Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) hpow_pos (by exact_mod_cast hpref_card N)
      have hsub_le : (N : ℝ) - (E : ℝ) ≤ ((N - E : ℕ) : ℝ) := by
        by_cases hEN : E ≤ N
        · rw [Nat.cast_sub hEN]
        · have h0 : N - E = 0 := by omega
          rw [h0, Nat.cast_zero]
          have : (N : ℝ) < (E : ℝ) := by exact_mod_cast (show N < E by omega)
          linarith
      calc 1 - (E : ℝ) / (N : ℝ) = ((N : ℝ) - (E : ℝ)) / (N : ℝ) := by field_simp [hNpos.ne']
        _ ≤ ((N - E : ℕ) : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hsub_le hNpos.le
        _ ≤ Real.logb 2 ((unboundedRunPrefixes N).card : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right hlb hNpos.le
    -- Show `E(N) / N → 0` using `Nat.log 2 N ≤ (4 / log 2) * N^(1/4)`
    have hE_zero : Tendsto
        (fun N : ℕ => (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) / (N : ℝ))
        atTop (nhds 0) := by
      have hlog_le : ∀ N : ℕ, 1 ≤ N → (Nat.log 2 N : ℝ) ≤ (4 / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
        have hlog1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          have := Real.log_le_log (by positivity) h2pow
          rwa [Real.log_pow] at this
        have hlog_rpow : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 4))
          rw [Real.log_rpow hNpos] at h4
          linarith
        rw [show (4 / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 4) =
            (4 * (N : ℝ) ^ ((1 : ℝ) / 4)) / Real.log 2 by ring, le_div_iff₀ hlog2_pos]
        linarith
      let C : ℝ := (4 / Real.log 2 + 1) * (8 / Real.log 2 + 3)
      have hdom : ∀ᶠ N : ℕ in atTop,
          (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) / (N : ℝ) ≤
            C / (N : ℝ) ^ ((1 : ℝ) / 2) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
        have hr1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hN1 (by norm_num)
        have hlg := hlog_le N hN
        have hfac1 : (Nat.log 2 N : ℝ) + 1 ≤ (4 / Real.log 2 + 1) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          nlinarith
        have hfac2 : 2 * (Nat.log 2 N : ℝ) + 3 ≤ (8 / Real.log 2 + 3) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
          have h2lg : 2 * (Nat.log 2 N : ℝ) ≤ (8 / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
            calc 2 * (Nat.log 2 N : ℝ)
                ≤ 2 * ((4 / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
                  mul_le_mul_of_nonneg_left hlg (by norm_num)
              _ = (8 / Real.log 2) * (N : ℝ) ^ ((1 : ℝ) / 4) := by ring
          nlinarith
        have hsq_rpow : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hmul_rpow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hprod : (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) ≤
            C * (N : ℝ) ^ ((1 : ℝ) / 2) := by
          push_cast
          calc ((Nat.log 2 N : ℝ) + 1) * (2 * (Nat.log 2 N : ℝ) + 3)
              ≤ ((4 / Real.log 2 + 1) * (N : ℝ) ^ ((1 : ℝ) / 4)) *
                  ((8 / Real.log 2 + 3) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
                mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
            _ = C * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by dsimp [C]; ring
            _ = C * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [hsq_rpow]
        calc (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) / (N : ℝ)
            ≤ (C * (N : ℝ) ^ ((1 : ℝ) / 2)) / (N : ℝ) := div_le_div_of_nonneg_right hprod hNpos.le
          _ = C / (N : ℝ) ^ ((1 : ℝ) / 2) := by
              have hr2_ne : (N : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)).ne'
              rw [div_eq_div_iff hNpos.ne' hr2_ne, mul_assoc, hmul_rpow]
      have hrpow_top : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      have hrhs_zero : Tendsto (fun N : ℕ => C / (N : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hrpow_top
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) hdom hrhs_zero
    have hlo_lim : Tendsto
        (fun N : ℕ => 1 - (((Nat.log 2 N + 1) * (2 * Nat.log 2 N + 3) : ℕ) : ℝ) / (N : ℝ))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hE_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
      (Filter.eventually_atTop.mpr ⟨1, hlo⟩) (Filter.eventually_atTop.mpr ⟨1, hhi⟩)
  exact ⟨hpart1, ⟨ι, hι_inj, hι_mem⟩, huncount, hpref_card, hent_lim⟩

/-! ### Part 3B — Closed, Shift-Invariant, Bounded-Run Excluded Subshifts Approaching Entropy `1` -/

/-- Factor-closed predicate forbidding any constant run of length `M` inside a finite word. -/
def NoConstRun (M : ℕ) (n : ℕ) (w : Fin n → Bool) : Prop :=
  ∀ s : ℕ, (hs : s + M ≤ n) → (hs' : s < n) → ∃ i : Fin M, w ⟨s + i.val, by omega⟩ ≠ w ⟨s, hs'⟩

/-- Closed, shift-invariant, bounded-run (`runLen < M`) `9/8` CRT exclusion language. -/
def BoundedRunFullShiftLang (M : ℕ) (lam : ℝ) (L₀ : ℕ) (n : ℕ) (w : Fin n → Bool) : Prop :=
  NoConstRun M n w ∧ FullShiftLang lam L₀ n w

lemma boundedRunFullShiftLang_factor_closed (M : ℕ) (lam : ℝ) (L₀ : ℕ) :
    IsFactorClosed (BoundedRunFullShiftLang M lam L₀) := by
  intro n s m hsm u ⟨hrun, hfull⟩
  refine ⟨?_, fullShiftLang_factor_closed lam L₀ hsm u hfull⟩
  intro t ht ht'
  obtain ⟨i, hi⟩ := hrun (s + t) (by omega) (by omega)
  refine ⟨i, ?_⟩
  simpa [Nat.add_assoc] using hi

private lemma boundedRunFullShiftLang_card_step (M : ℕ) (hM : 2 ≤ M) (lam : ℝ) (hlam : 0 < lam)
    (L₀ : ℕ) (hL₀ : 1 ≤ L₀) (m : ℕ) :
    2 * ((Finset.univ.filter (BoundedRunFullShiftLang M lam L₀ m)).card : ℝ) -
      (if M ≤ m + 1 then
        2 * ((Finset.univ.filter (BoundedRunFullShiftLang M lam L₀ (m + 1 - M))).card : ℝ)
       else 0) -
      ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2),
        (3 * (lam ^ 2) ^ L) *
          ((Finset.univ.filter (BoundedRunFullShiftLang M lam L₀ (m + 1 - 2 * L))).card : ℝ) ≤
      ((Finset.univ.filter (BoundedRunFullShiftLang M lam L₀ (m + 1))).card : ℝ) := by
  let Lang := BoundedRunFullShiftLang M lam L₀
  have hfc : IsFactorClosed Lang := boundedRunFullShiftLang_factor_closed M lam L₀
  let Ext : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter fun u => Lang m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  have hExt_card : (Ext.card : ℝ) = 2 * ((Finset.univ.filter (Lang m)).card : ℝ) := by
    let e := snocEquiv Bool m
    have hnat : Ext.card = 2 * (Finset.univ.filter (Lang m)).card := by
      have hbij : Ext.card = ((Finset.univ.filter (Lang m)) ×ˢ (Finset.univ : Finset Bool)).card := by
        refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
        · intro u hu
          simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [e, snocEquiv, hu]
        · intro u₁ _ u₂ _ h; exact e.symm.injective h
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
          refine ⟨e p, ?_, e.left_inv p⟩
          simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
          have hpref : (fun i : Fin m => e p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = p.1 := by
            funext i; exact snocWord_cast p.1 p.2 i
          rw [hpref]; exact hp
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact_mod_cast hnat
  let Legal : Finset (Fin (m + 1) → Bool) := Finset.univ.filter (Lang (m + 1))
  have hLegal_sub : Legal ⊆ Ext := by
    intro u hu
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
    have h := hfc (n := m + 1) (s := 0) (m := m) (by omega) u (Finset.mem_filter.mp hu).2
    convert h using 1
    funext i; congr 1; exact Fin.ext (by dsimp; omega)
  let BadRun : Finset (Fin (m + 1) → Bool) :=
    Ext.filter fun u => ¬ NoConstRun M (m + 1) u
  let BadL : ℕ → Finset (Fin (m + 1) → Bool) := fun L =>
    Ext.filter fun u =>
      ∃ h2L : 2 * L ≤ m + 1,
        (cantorReconHeight (padBoolWord fun i : Fin (2 * L) =>
          u ⟨m + 1 - 2 * L + i.val, by omega⟩) L : ℝ) ≤ lam ^ L
  have hDiff_sub : Ext \ Legal ⊆ BadRun ∪ (Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    have huExt := (Finset.mem_filter.mp hu.1).2
    have hnotL : ¬ Lang (m + 1) u := fun h => hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    rw [Finset.mem_union]
    by_cases hrun : NoConstRun M (m + 1) u
    · right
      have hnotF : ¬ FullShiftLang lam L₀ (m + 1) u := fun hF => hnotL ⟨hrun, hF⟩
      unfold FullShiftLang at hnotF
      push Not at hnotF
      obtain ⟨L, hL, s, hs, hbad⟩ := hnotF
      have hs_eq : s + 2 * L = m + 1 := by
        by_contra hne
        have hok := huExt.2 L hL s (by omega)
        linarith
      refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_Icc.mpr ⟨hL, by omega⟩, ?_⟩
      simp only [BadL, Finset.mem_filter]
      refine ⟨hu.1, by omega, ?_⟩
      convert hbad using 4
      funext i; congr 1; exact Fin.ext (by dsimp; omega)
    · left
      exact Finset.mem_filter.mpr ⟨hu.1, hrun⟩
  have hBadRun_bound : (BadRun.card : ℝ) ≤
      if M ≤ m + 1 then 2 * ((Finset.univ.filter (Lang (m + 1 - M))).card : ℝ) else 0 := by
    by_cases hMm : M ≤ m + 1
    · simp only [hMm, ↓reduceIte]
      set k := m + 1 - M
      let Pref : Finset (Fin k → Bool) := Finset.univ.filter (Lang k)
      let split : (Fin (m + 1) → Bool) → (Fin k → Bool) × Bool :=
        fun u => (fun i => u ⟨i.val, by omega⟩, u ⟨k, by omega⟩)
      have hmaps : ∀ u ∈ BadRun, split u ∈ Pref ×ˢ (Finset.univ : Finset Bool) := by
        intro u hu
        have huExt := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        simp only [Pref, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
        have h := hfc (n := m) (s := 0) (m := k) (by omega)
          (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) huExt
        convert h using 1
        funext i; simp [split]
      have hconst_tail : ∀ u ∈ BadRun, ∀ j : Fin (m + 1), k ≤ j.val → u j = u ⟨k, by omega⟩ := by
        intro u hu j hj
        have huExt := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
        have hnotR := (Finset.mem_filter.mp hu).2
        unfold NoConstRun at hnotR
        push Not at hnotR
        obtain ⟨s, hs, hs', hconst⟩ := hnotR
        have hs_eq : s = k := by
          by_contra hne
          have hok := huExt s (by omega) (by omega)
          obtain ⟨i, hi⟩ := hok
          exact hi (hconst i)
        subst hs_eq
        have hjlt : j.val - k < M := by omega
        have h := hconst ⟨j.val - k, hjlt⟩
        have hidx : k + (j.val - k) = j.val := by omega
        convert h using 1
        exact congrArg u (Fin.ext hidx.symm)
      have hinj : Set.InjOn split BadRun := by
        intro u₁ hu₁ u₂ hu₂ heq
        funext idx
        by_cases hlt : idx.val < k
        · exact congrFun (congrArg Prod.fst heq) ⟨idx.val, hlt⟩
        · rw [hconst_tail u₁ hu₁ idx (by omega), hconst_tail u₂ hu₂ idx (by omega)]
          exact congrArg Prod.snd heq
      have hcard := Finset.card_le_card_of_injOn split hmaps hinj
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hcard
      exact_mod_cast hcard
    · simp only [hMm, ↓reduceIte]
      have hemp : BadRun = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _
        push Not
        intro s hs _ ; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hBadL_bound : ∀ L ∈ Finset.Icc L₀ ((m + 1) / 2),
      ((BadL L).card : ℝ) ≤ (3 * (lam ^ 2) ^ L) * ((Finset.univ.filter (Lang (m + 1 - 2 * L))).card : ℝ) := by
    intro L hL
    have h2L_le : 2 * L ≤ m + 1 := by have := (Finset.mem_Icc.mp hL).2; omega
    set k := m + 1 - 2 * L
    set H : ℕ := Nat.floor (lam ^ L)
    let Pref : Finset (Fin k → Bool) := Finset.univ.filter (Lang k)
    let Forb : Finset (Fin (2 * L) → Bool) :=
      Finset.univ.filter fun v => cantorReconHeight (padBoolWord v) L ≤ H
    let split : (Fin (m + 1) → Bool) → (Fin k → Bool) × (Fin (2 * L) → Bool) :=
      fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨k + j.val, by omega⟩)
    have hmaps : ∀ u ∈ BadL L, split u ∈ Pref ×ˢ Forb := by
      intro u hu
      have huExt := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      obtain ⟨_, hbad⟩ := (Finset.mem_filter.mp hu).2
      simp only [Pref, Forb, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Nat.le_floor hbad⟩
      have h := hfc (n := m) (s := 0) (m := k) (by have := (Finset.mem_Icc.mp hL).1; omega)
        (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) huExt
      convert h using 1
      funext i; simp [split]
    have hinj : Set.InjOn split (BadL L) := by
      intro u₁ _ u₂ _ heq
      funext idx
      by_cases hlt : idx.val < k
      · exact congrFun (congrArg Prod.fst heq) ⟨idx.val, hlt⟩
      · have h := congrFun (congrArg Prod.snd heq) ⟨idx.val - k, by omega⟩
        have hidx : k + (idx.val - k) = idx.val := by omega
        simpa [split, hidx] using h
    have hcard_le := Finset.card_le_card_of_injOn split hmaps hinj
    rw [Finset.card_product] at hcard_le
    have hForb_le : Forb.card ≤ 3 * H ^ 2 := cantor_forbidden_word_card_le L H
    have hH_le : (H : ℝ) ≤ lam ^ L := Nat.floor_le (by positivity)
    have hForb_R : (Forb.card : ℝ) ≤ 3 * (lam ^ 2) ^ L := by
      have h1 : (Forb.card : ℝ) ≤ 3 * (H : ℝ) ^ 2 := by exact_mod_cast hForb_le
      have h2 : (H : ℝ) ^ 2 ≤ (lam ^ L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
      have h3 : (lam ^ L) ^ 2 = (lam ^ 2) ^ L := by rw [← pow_mul, mul_comm, pow_mul]
      linarith
    have hR : ((BadL L).card : ℝ) ≤ (Pref.card : ℝ) * (Forb.card : ℝ) := by exact_mod_cast hcard_le
    calc ((BadL L).card : ℝ) ≤ (Pref.card : ℝ) * (Forb.card : ℝ) := hR
      _ ≤ (Pref.card : ℝ) * (3 * (lam ^ 2) ^ L) := mul_le_mul_of_nonneg_left hForb_R (Nat.cast_nonneg _)
      _ = (3 * (lam ^ 2) ^ L) * (Pref.card : ℝ) := by ring
  have hcard_diff : (Ext.card : ℝ) - (Legal.card : ℝ) ≤
      (BadRun.card : ℝ) + ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ((BadL L).card : ℝ) := by
    have hnat : Ext.card - Legal.card ≤
        BadRun.card + ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (BadL L).card := by
      rw [← Finset.card_sdiff_of_subset hLegal_sub]
      calc (Ext \ Legal).card
          ≤ (BadRun ∪ (Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL).card := Finset.card_le_card hDiff_sub
        _ ≤ BadRun.card + ((Finset.Icc L₀ ((m + 1) / 2)).biUnion BadL).card := Finset.card_union_le _ _
        _ ≤ BadRun.card + ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (BadL L).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    have hle : Legal.card ≤ Ext.card := Finset.card_le_card hLegal_sub
    have hR : ((Ext.card - Legal.card : ℕ) : ℝ) ≤
        (BadRun.card : ℝ) + ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), ((BadL L).card : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hle] at hR
  have hsum_bad := Finset.sum_le_sum hBadL_bound
  linarith

private lemma extendiblePrefix_submultiplicative_42a
    {Lang : ∀ n : ℕ, (Fin n → Bool) → Prop} (hfc : IsFactorClosed Lang) (m n : ℕ) :
    (ExtendiblePrefix Lang (m + n)).card ≤
      (ExtendiblePrefix Lang m).card * (ExtendiblePrefix Lang n).card := by
  let split : (Fin (m + n) → Bool) → (Fin m → Bool) × (Fin n → Bool) :=
    fun w => (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨m + j.val, by omega⟩)
  have hmaps : ∀ w ∈ ExtendiblePrefix Lang (m + n),
      split w ∈ ExtendiblePrefix Lang m ×ˢ ExtendiblePrefix Lang n := by
    intro w hw
    obtain ⟨x, hx, hxw⟩ := (Finset.mem_filter.mp hw).2
    have hx_shift : (fun k => x (m + k)) ∈ SubshiftOf Lang := by
      have hshift_k : ∀ k : ℕ, ∀ y ∈ SubshiftOf Lang, (fun j => y (k + j)) ∈ SubshiftOf Lang := by
        intro k
        induction k with
        | zero => intro y hy; simpa using hy
        | succ k ih =>
          intro y hy
          have h1 := subshiftOf_shift_invariant hfc hy
          have h2 := ih _ h1
          convert h2 using 1
          funext j; congr 1; omega
      exact hshift_k m x hx
    simp only [Finset.mem_product, ExtendiblePrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨x, hx, fun i => hxw ⟨i.val, by omega⟩⟩,
      ⟨fun k => x (m + k), hx_shift, fun j => hxw ⟨m + j.val, by omega⟩⟩⟩
  have hinj : Set.InjOn split (ExtendiblePrefix Lang (m + n)) := by
    intro w₁ _ w₂ _ heq
    funext idx
    by_cases hlt : idx.val < m
    · exact congrFun (congrArg Prod.fst heq) ⟨idx.val, hlt⟩
    · have h := congrFun (congrArg Prod.snd heq) ⟨idx.val - m, by omega⟩
      have hidx : m + (idx.val - m) = idx.val := by omega
      simpa [split, hidx] using h
  simpa [Finset.card_product] using Finset.card_le_card_of_injOn split hmaps hinj

/-- **Pillar 3.2 (`closed_shift_invariant_bounded_run_entropy_one_limit`):**
Exact full-dimension entropy-`1` limit for closed, shift-invariant, bounded-run `{12, 21}^ℕ`
exclusions: for EVERY `ε > 0`, there exist `M ≥ 3` and `L₀ ≥ 1` such that the subshift
`X := SubshiftOf (BoundedRunFullShiftLang M (5 / 4) L₀) ⊆ (ℕ → Bool)` satisfies:
1. **Closed** in the cylinder topology,
2. **Shift-invariant**,
3. **Bounded runs** (`∀ b ∈ X, ∀ n, ∃ t < M, b (n + t) ≠ b n`),
4. **Zero Collatz realization** (`∀ b ∈ X, ¬ RealizesNineEighths b ∧ ¬ RealizesPairedCollatz b`),
5. **Exact topological entropy limit `h ∈ [1 - ε, 1]`**:
   `∃ h : ℝ, 1 - ε ≤ h ∧ h ≤ 1 ∧ Tendsto (fun L => Real.logb 2 ((ExtendiblePrefix ... L).card : ℝ) / L) atTop (nhds h)`. -/
theorem closed_shift_invariant_bounded_run_entropy_one_limit :
    ∀ ε : ℝ, 0 < ε →
      ∃ (M L₀ : ℕ), 3 ≤ M ∧ 1 ≤ L₀ ∧
        let Lang := BoundedRunFullShiftLang M (5 / 4) L₀
        let X := SubshiftOf Lang
        X.Nonempty ∧
        (∀ b ∈ X, (fun i => b (i + 1)) ∈ X) ∧
        (∀ b ∉ X, ∃ N : ℕ, ∀ b', (∀ i < N, b' i = b i) → b' ∉ X) ∧
        (∀ b ∈ X, ∀ n : ℕ, ∃ t < M, b (n + t) ≠ b n) ∧
        (∀ b ∈ X, ¬ RealizesNineEighths b ∧ ¬ RealizesPairedCollatz b) ∧
        (∃ h : ℝ, 1 - ε ≤ h ∧ h ≤ 1 ∧
          Tendsto (fun L : ℕ => Real.logb 2 ((ExtendiblePrefix Lang L).card : ℝ) / (L : ℝ))
            atTop (nhds h)) := by
  intro ε hε
  -- Choose `r ∈ (5/4, 2)` with `1 - ε ≤ logb 2 r`
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  let r : ℝ := (2 : ℝ) ^ (1 - δ)
  have hr_lt2 : r < 2 := by
    dsimp [r]
    calc (2 : ℝ) ^ (1 - δ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hr_gt54 : (5 / 4 : ℝ) < r := by
    have hsq : ((5 / 4 : ℝ)) ^ 2 < (2 : ℝ) := by norm_num
    have hsqrt : (5 / 4 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      have hrp_sq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 : ℝ) / 2)]
    exact lt_of_lt_of_le hsqrt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hr_pos : 0 < r := by linarith
  have h1r : 1 < r := by linarith
  have h2mr_pos : 0 < 2 - r := by linarith
  -- Choose `M ≥ 3` with `2 / r^(M - 1) ≤ (2 - r) / 2`
  have hinv_r : Tendsto (fun k : ℕ => 2 * (1 / r) ^ k) atTop (nhds 0) := by
    have hlt1 : 1 / r < 1 := (div_lt_one hr_pos).mpr h1r
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / r) hlt1).const_mul 2
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hinv_r) ((2 - r) / 2) (by linarith)
  let M : ℕ := max 3 (K₁ + 1)
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_bound : 2 * (r ^ (M - 1))⁻¹ ≤ (2 - r) / 2 := by
    have h := hK₁ (M - 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div_pow, one_div] at h
    exact h.le
  -- Choose `L₀ ≥ 1` with `3 * r * ((25/16 / r^2)^L₀ / (1 - 25/16 / r^2)) ≤ (2 - r) / 2`
  let q : ℝ := (5 / 4 : ℝ) ^ 2 / r ^ 2
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; nlinarith
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hq_tend : Tendsto (fun L : ℕ => 3 * r * (q ^ L / (1 - q))) atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).div_const (1 - q)).const_mul (3 * r)
    simpa using h1
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hq_tend) ((2 - r) / 2) (by linarith)
  let L₀ : ℕ := max 1 K₂
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_bound : 3 * r * (q ^ L₀ / (1 - q)) ≤ (2 - r) / 2 := by
    have h := hK₂ L₀ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  refine ⟨M, L₀, hM3, hL₀1, ?_⟩
  dsimp only
  let Lang := BoundedRunFullShiftLang M (5 / 4) L₀
  have hfc : IsFactorClosed Lang := boundedRunFullShiftLang_factor_closed M (5 / 4) L₀
  -- Step 1: Prove `∀ m, r ^ m ≤ (ExtendiblePrefix Lang m).card` via suffix subtraction
  let A : ℕ → ℝ := fun k => ((Finset.univ.filter (Lang k)).card : ℝ)
  have hA0 : A 0 = 1 := by
    have heq : Finset.univ.filter (Lang 0) = Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun s hs _ => by omega, fun L hL s hs => by omega⟩
    dsimp [A]; rw [heq]; simp
  have hstep_ind : ∀ n : ℕ, r * A n ≤ A (n + 1) ∧ 0 < A n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind m ih =>
      have hAm_pos : 0 < A m := by
        cases m with
        | zero => rw [hA0]; norm_num
        | succ m' =>
          have hprev := ih m' (Nat.lt_succ_self m')
          exact lt_of_lt_of_le (mul_pos hr_pos hprev.2) hprev.1
      have hback : ∀ d : ℕ, d ≤ m → A (m - d) ≤ (r ^ d)⁻¹ * A m := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have h1 := (ih (m - (d + 1)) (by omega)).1
          have hsub : m - (d + 1) + 1 = m - d := by omega
          rw [hsub] at h1
          have h2 := ihd (by omega)
          have h3 : r * A (m - (d + 1)) ≤ (r ^ d)⁻¹ * A m := h1.trans h2
          rw [pow_succ', mul_inv, mul_assoc]
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hr_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at h4
      have hrun_le : (if M ≤ m + 1 then 2 * A (m + 1 - M) else 0) ≤ ((2 - r) / 2) * A m := by
        split_ifs with hMm
        · have hsub : m + 1 - M = m - (M - 1) := by omega
          rw [hsub]
          have hb := hback (M - 1) (by omega)
          calc 2 * A (m - (M - 1)) ≤ 2 * ((r ^ (M - 1))⁻¹ * A m) := mul_le_mul_of_nonneg_left hb (by norm_num)
            _ = (2 * (r ^ (M - 1))⁻¹) * A m := by ring
            _ ≤ ((2 - r) / 2) * A m := mul_le_mul_of_nonneg_right hM_bound hAm_pos.le
        · positivity
      have hfull_le : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * A (m + 1 - 2 * L) ≤
          ((2 - r) / 2) * A m := by
        have hterm : ∀ L ∈ Finset.Icc L₀ ((m + 1) / 2),
            (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * A (m + 1 - 2 * L) ≤ (3 * r * q ^ L) * A m := by
          intro L hL
          have hL1 : 1 ≤ L := le_trans hL₀1 (Finset.mem_Icc.mp hL).1
          have h2L : 2 * L ≤ m + 1 := by have := (Finset.mem_Icc.mp hL).2; omega
          have hsub : m + 1 - 2 * L = m - (2 * L - 1) := by omega
          rw [hsub]
          have hb := hback (2 * L - 1) (by omega)
          have hpow : r ^ (2 * L) = r * r ^ (2 * L - 1) := by
            conv_lhs => rw [show 2 * L = (2 * L - 1) + 1 by omega, pow_succ']
          have hcoef : (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * (r ^ (2 * L - 1))⁻¹ = 3 * r * q ^ L := by
            dsimp [q]
            rw [div_pow ((5 / 4 : ℝ) ^ 2) (r ^ 2) L, ← pow_mul r 2 L, hpow]
            field_simp [hr_pos.ne']
          calc (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * A (m - (2 * L - 1))
              ≤ (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * ((r ^ (2 * L - 1))⁻¹ * A m) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = (3 * r * q ^ L) * A m := by rw [← mul_assoc, hcoef]
        have hgeom : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), q ^ L ≤ q ^ L₀ / (1 - q) := by
          by_cases hLN : L₀ ≤ (m + 1) / 2
          · have hshift : ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), q ^ L =
                q ^ L₀ * ∑ j ∈ Finset.range ((m + 1) / 2 + 1 - L₀), q ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun L _ => L - L₀) ?_ ?_ ?_ ?_
              · intro L hL; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hL; omega)
              · intro L₁ hL₁ L₂ hL₂ h; have := Finset.mem_Icc.mp hL₁; have := Finset.mem_Icc.mp hL₂; omega
              · intro j hj
                refine ⟨L₀ + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
              · intro L hL; have := Finset.mem_Icc.mp hL; rw [← pow_add, Nat.add_sub_cancel' this.1]
            rw [hshift, geom_sum_eq hq_lt1.ne]
            have hrew : (q ^ ((m + 1) / 2 + 1 - L₀) - 1) / (q - 1) =
                (1 - q ^ ((m + 1) / 2 + 1 - L₀)) / (1 - q) := by
              field_simp [h1mq.ne', (sub_ne_zero.mpr hq_lt1.ne)]; ring
            rw [hrew, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (by nlinarith [pow_nonneg hq_nn L₀, pow_nonneg hq_nn ((m + 1) / 2 + 1 - L₀)]) h1mq.le
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
        calc ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (3 * ((5 / 4 : ℝ) ^ 2) ^ L) * A (m + 1 - 2 * L)
            ≤ ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), (3 * r * q ^ L) * A m := Finset.sum_le_sum hterm
          _ = (3 * r * ∑ L ∈ Finset.Icc L₀ ((m + 1) / 2), q ^ L) * A m := by
              rw [← Finset.sum_mul, Finset.mul_sum]
          _ ≤ (3 * r * (q ^ L₀ / (1 - q))) * A m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) hAm_pos.le
          _ ≤ ((2 - r) / 2) * A m := mul_le_mul_of_nonneg_right hL₀_bound hAm_pos.le
      have hcard_s := boundedRunFullShiftLang_card_step M (by omega) (5 / 4) (by norm_num) L₀ hL₀1 m
      exact ⟨by dsimp [A] at hrun_le hfull_le ⊢; linarith, hAm_pos⟩
  have hA_growth : ∀ n : ℕ, 1 * r ^ n ≤ A n := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, hA0]
    | succ n ih =>
      rw [one_mul] at ih ⊢
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hr_pos.le).trans (hstep_ind n).1
  have hext : ∀ m : ℕ, r ^ m ≤ ((ExtendiblePrefix Lang m).card : ℝ) := by
    intro m
    simpa using extendible_card_ge_of_lang_growth hfc (c := 1) (r := r) zero_lt_one hr_pos hA_growth m
  -- Step 2: Nonemptiness, shift-invariance, closedness, bounded runs, zero Collatz realization
  have hne : (SubshiftOf Lang).Nonempty := by
    have hne0 : (ExtendiblePrefix Lang 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h0 := hext 0
      rw [hemp, Finset.card_empty] at h0
      norm_num at h0
    obtain ⟨w0, hw0⟩ := hne0
    obtain ⟨x, hx, _⟩ := (Finset.mem_filter.mp hw0).2
    exact ⟨x, hx⟩
  have hshift : ∀ b ∈ SubshiftOf Lang, (fun i => b (i + 1)) ∈ SubshiftOf Lang :=
    fun _ hb => subshiftOf_shift_invariant hfc hb
  have hclosed : ∀ b ∉ SubshiftOf Lang, ∃ N : ℕ, ∀ b', (∀ i < N, b' i = b i) → b' ∉ SubshiftOf Lang :=
    fun _ hb => subshiftOf_cylinder_closed hb
  have hruns : ∀ b ∈ SubshiftOf Lang, ∀ n : ℕ, ∃ t < M, b (n + t) ≠ b n := by
    intro b hb n
    have h := (hb (n + M)).1 n le_rfl (by omega)
    obtain ⟨i, hi⟩ := h
    exact ⟨i.val, i.isLt, hi⟩
  have hexcl : ∀ b ∈ SubshiftOf Lang, ¬ RealizesNineEighths b ∧ ¬ RealizesPairedCollatz b := by
    intro b hb
    have hsub_full : b ∈ SubshiftOf (FullShiftLang (5 / 4) L₀) := fun n => (hb n).2
    have hmem38 := subshift_fullShiftLang_mem (5 / 4) L₀ hsub_full
    have hnotCol38 := ((nine_eighths_active_push.1 (5 / 4) (by norm_num) L₀).2.2 _ hmem38).2
    have hnotCol : ¬ RealizesPairedCollatz b := by
      rintro ⟨u, hu3, hrec, hiter⟩
      apply hnotCol38
      refine ⟨u, hu3, fun n => ?_, hiter⟩
      simpa [boolSeqToNat, bitNat] using hrec n
    exact ⟨fun h98 => hnotCol ((realizesPairedCollatz_iff_realizesNineEighths b).1.mpr h98), hnotCol⟩
  -- Step 3: Exact Fekete topological entropy limit in `[1 - ε, 1]`
  let u : ℕ → ℝ := fun n => Real.logb 2 ((ExtendiblePrefix Lang n).card : ℝ)
  have hu_pos : ∀ n : ℕ, (0 : ℝ) < ((ExtendiblePrefix Lang n).card : ℝ) := fun n =>
    lt_of_lt_of_le (pow_pos hr_pos n) (hext n)
  have hu_subadd : Subadditive u := by
    intro m n
    dsimp [u]
    have hsm : ((ExtendiblePrefix Lang (m + n)).card : ℝ) ≤
        ((ExtendiblePrefix Lang m).card : ℝ) * ((ExtendiblePrefix Lang n).card : ℝ) := by
      exact_mod_cast extendiblePrefix_submultiplicative_42a hfc m n
    calc Real.logb 2 ((ExtendiblePrefix Lang (m + n)).card : ℝ)
        ≤ Real.logb 2 (((ExtendiblePrefix Lang m).card : ℝ) * ((ExtendiblePrefix Lang n).card : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (hu_pos (m + n)) hsm
      _ = Real.logb 2 ((ExtendiblePrefix Lang m).card : ℝ) +
            Real.logb 2 ((ExtendiblePrefix Lang n).card : ℝ) :=
          Real.logb_mul (hu_pos m).ne' (hu_pos n).ne'
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => by
    dsimp [u]
    have hge1 : (1 : ℝ) ≤ ((ExtendiblePrefix Lang n).card : ℝ) := by
      have := hext n
      have h1 : (1 : ℝ) ≤ r ^ n := one_le_pow₀ h1r.le
      linarith
    exact Real.logb_nonneg (by norm_num) hge1
  have hu_bddBelow : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)⟩
  have hlim := hu_subadd.tendsto_lim hu_bddBelow
  have hlogr : Real.logb 2 r = 1 - δ := by
    dsimp [r]
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have hlo_div : ∀ n : ℕ, 1 ≤ n → 1 - ε ≤ u n / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlb : (n : ℝ) * (1 - δ) ≤ u n := by
      dsimp [u]
      calc (n : ℝ) * (1 - δ) = Real.logb 2 (r ^ n) := by rw [Real.logb_pow, hlogr]
        _ ≤ Real.logb 2 ((ExtendiblePrefix Lang n).card : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (pow_pos hr_pos n) (hext n)
    rw [le_div_iff₀ hn_pos]
    nlinarith
  have hhi_div : ∀ n : ℕ, 1 ≤ n → u n / (n : ℝ) ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hle2 : ((ExtendiblePrefix Lang n).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (ExtendiblePrefix Lang n).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      exact_mod_cast h1.trans_eq h2
    rw [div_le_one hn_pos]
    dsimp [u]
    calc Real.logb 2 ((ExtendiblePrefix Lang n).card : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ n) := Real.logb_le_logb_of_le (by norm_num) (hu_pos n) hle2
      _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hge_eps : 1 - ε ≤ hu_subadd.lim :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hlo_div⟩)
  have hle_one : hu_subadd.lim ≤ 1 :=
    le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hhi_div⟩)
  exact ⟨hne, hshift, hclosed, hruns, hexcl, ⟨hu_subadd.lim, hge_eps, hle_one, hlim⟩⟩

end Pillar3UnboundedRunAndEntropyOne

/-! ## Section 4: Master Packaging & Full Axiom Audit -/

/-- **Wave 42A Master Package (`wave42a_master_package`):**
Collects all three brand-new global pillars verified directly against frozen `Collatz.iter`:
1. Master 14-way No-Divergence Rosetta Stone (`collatz_no_divergence_fourteen_way_rosetta_stone`).
2. Unconditional strict positivity of `Re(twistedLoss ℓ x) ≥ 1 / (3x + 1)`, exact zero-support of
   `1 + H_ℓ(x)` on `3 ∣ x`, exact shell/tail bound for `S_ℓ`, and exact ray telescoping + Wave-31B
   uniform `O(1/A)` shell localization on any divergent ray.
3. Full-entropy (`dim = 1`) uncountable unbounded-run `{12, 21}^ℕ` exclusion AND closed,
   shift-invariant, bounded-run excluded subshifts with exact Fekete topological entropy limit
   approaching `1` bit/symbol. -/
theorem wave42a_master_package :
    (∀ (ℓ : ℤ) (x : ℕ), 1 / (3 * (x : ℝ) + 1) ≤ (twistedLoss ℓ x).re ∧ 0 < (twistedLoss ℓ x).re) ∧
    (∀ (ℓ : ℤ) {x : ℕ}, 3 ∣ x → 1 + twistedTrace ℓ x = 0) ∧
    (∀ (ℓ : ℤ) (X : ℕ),
      twistedTotalDefectLim ℓ = twistedDefectShell ℓ X + twistedDefectTail ℓ X ∧
      ‖twistedDefectTail ℓ X‖ ≤
        ((1 + |dyadicFreq ℓ|) / 3) *
          ∑' x : ℕ,
            if X < x ∧ x % 2 = 1 ∧ ¬ 3 ∣ x then
              (1 + ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ) ^ 2
            else 0) ∧
    (∀ (B : DivComp) {r : ℕ}, inDivComp B r →
      (∀ (ℓ : ℤ) (t : ℕ),
        rayPhase ℓ r t * twistedLoss ℓ (syrOdd r t) = rayPhase ℓ r t - rayPhase ℓ r (t + 1)) ∧
      ∃ C_r : ℝ, 0 < C_r ∧
        ∀ (ℓ : ℤ) {A : ℝ} (k : ℕ), 0 < A → A * (1 + |dyadicFreq ℓ|) ≤ (2 : ℝ) ^ k →
          ‖∑' t : ℕ, if 2 ^ (23 * k) ≤ syrOdd r t then twistedDefectTerm ℓ (syrOdd r t) else 0‖ ≤
            (4 * C_r / (3 * (1 - shortcutRho))) / A) ∧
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
            atTop (nhds h))) := by
  refine ⟨fun ℓ x => ⟨(twistedLoss_re_eq_and_pos ℓ x).2.2.1, (twistedLoss_re_eq_and_pos ℓ x).2.2.2.1⟩,
    fun ℓ _ hx => (one_add_twistedTrace_of_dvd_three ℓ hx).1,
    fun ℓ X => ⟨(twistedDefect_shell_tail_bound ℓ X).1, (twistedDefect_shell_tail_bound ℓ X).2.2.2.1⟩,
    fun B _ hr =>
      let h := divergent_ray_telescoping_and_shell_localization B hr
      let ⟨C_r, hCr, _, _, _, hpoly, _, _⟩ := h.2.2
      ⟨fun ℓ t => (h.1 ℓ t).2, ⟨C_r, hCr, hpoly⟩⟩,
    ⟨unbounded_run_nine_eighths_full_entropy_exclusion.2.2.1,
     fun b hb =>
       let h := unbounded_run_nine_eighths_full_entropy_exclusion.1 b hb
       ⟨h.1, h.2.1, h.2.2.2.2⟩,
     unbounded_run_nine_eighths_full_entropy_exclusion.2.2.2.2⟩,
    fun ε hε => by
      obtain ⟨M, L₀, hM, hL₀, hne, _, _, _, hexcl, hh⟩ :=
        closed_shift_invariant_bounded_run_entropy_one_limit ε hε
      exact ⟨M, L₀, hM, hL₀, hne, fun b hb => (hexcl b hb).2, hh⟩⟩

end Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths

/-! ## Axiom Audit (All Public Theorems & Lemmas) -/
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.collatz_no_divergence_fourteen_way_rosetta_stone
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.twistedLoss_re_eq_and_pos
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.one_add_twistedTrace_of_dvd_three
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.twistedTotalDefectLim_support_coprime_three
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.twistedDefect_shell_tail_bound
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.divergent_ray_telescoping_and_shell_localization
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.realizesPairedCollatz_iff_realizesNineEighths
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.unbounded_run_nine_eighths_full_entropy_exclusion
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.boundedRunFullShiftLang_factor_closed
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.closed_shift_invariant_bounded_run_entropy_one_limit
#print axioms Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths.wave42a_master_package
