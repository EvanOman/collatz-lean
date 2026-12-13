import Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wave 43A — Exact Fejér–Mellin Autocorrelation Expansion, Remaining-Phase Localization, & Test-28 Perturbed Transfer Countermodel

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Exact Fejér–Mellin Two-Frequency Autocorrelation Expansion & Logarithmic Raw-Diagonal Growth
1. Two-frequency correlation kernel `twoFreqKernel L β` (`T_L(β)`): `0 ≤ T_L(β) ≤ T_L(0)`,
   `T_L(0) → 1`, and the sharp `O(M(L)^{18} / L^2) = O(L^{-1/5})` single-moving-near-collision
   approximation via Wave 41A's effective two-log irrationality measure.
2. Exact asymptotic expansion `fejerEnergy L - ∑'_B ∑'_{B'} F_B F_{B'} T_L(θ_B - θ_{B'}) → 0`.
3. Exact-collision equivalence `B ~ B' ↔ ∃ a b : ℤ, Q_B / Q_{B'} = 2^a * 3^b ↔ ∃ j : ℤ, distToInt(θ_B - θ_{B'} + j α) = 0`,
   exact-collision convergence criterion `fejerEnergy L → E_exact`, and the converse non-vanishing
   mechanism `T_{L_n}(β) → 1 - u^{-1/10} > 0` along `L_n = ⌊u |j_n|^{10}⌋`.
4. Logarithmic growth of the raw `x`-diagonal `D_L`:
   `liminf_{L → ∞} D_L / log L ≥ (1 / (5 log(3/2))) * ∑'_B (divFlux B)^2`.

## Pillar 2 — Exact Remaining-Phase Edge-Integral Localization (`d(x) = -log R_∞(x) ∈ [ε/L, B/L]`)
1. Exact series `d(x) = ∑_{k ≥ 0} log(1 + 1/(3 U^k x))`, lower bound `d(x) ≥ 1/(x + 1)`, step ratio
   `d(U x) / d(x) ≥ 2/3 - 1/(3x)`, and exact edge-integral identity
   `twistedLoss ℓ x = s_ℓ * ∫ v in d(U x)..d(x), exp(s_ℓ (v - d(x)))`.
2. Exact ray telescoping `s_{ℓ, r_t} = Q(r)^{i τ_ℓ} c_t(ℓ) (exp(s_ℓ d_t) - exp(s_ℓ d_{t+1}))` and
   unconditional `-(3/2 - o(1)) F_B` ray-tail overshoot along simultaneous aligning resonances.
3. Remaining-phase cut multiplier `λ_{ℓ, B, L}(x)`, exact source-propagated closed form
   `J_{B, L}(ℓ) = -1 + (exp(s_ℓ B / L) - 1) / (s_ℓ B / L)`, and remaining-phase localization
   `lim_{B → ∞} limsup_{L → ∞} ‖S_{ℓ, B, L} - S_ℓ‖_{L, w} = 0` (plus two-sided `[ε/L, B/L]` band).

## Pillar 3 — Test 28: Genuine Bounded Positive-Integer Perturbed Transfer Countermodel
1. Explicit integer map `U_*(x) = (3x + d(x)) / 2^{a(x)}` with `N = 128`, `p = 32`,
   `H = 12 * 1024 * 128^{10} + 1`, `a_j ∈ {1, 2}`, `1 ≤ d_j ≤ 47`, `d_j ≡ 1 (mod 6)`, and strict
   non-repetition `∀ i < j, r_i ≠ r_j` via `EffectiveLinearFormsAndPade.two_log_power_bound_nine`.
2. Global ray entry, exponential transfer convergence `ρ_n^* → ρ_∞^*` with `h^* = ρ_∞^*(H) > 0`,
   exact multiple-of-3 pinning `1 + H_ℓ^*(3m) = 0`, unconditional positive attenuation
   `Re(λ_ℓ^*(x)) ≥ 1/(3x + 1) > 0`, exact twisted transfer equation, doubling phase locking, and
   exact zero-frequency conservation `S_0^* + h^* / Q^* = (1/2) log(4/3)`.
3. Barrier separation: `liminf_{ℓ ∈ R} Re(S_ℓ^*) = -h^* / Q^* < 0`, `E_L^* → (h^* / Q^*)^2 > 0`,
   and vanishing physical-band projection `⟨S^*_{ℓ, [a L, b L]}, S^*_ℓ⟩_{L, w} → 0` because the
   critical remaining-phase shell lies at `r_j ≍ j^{32} ≍ L^{32/31}`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier

open Collatz
open Collatz.Theory
open Collatz.Wave6.FineScale
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes hiding oddCount
open Collatz.Wave24.CoupledTwoAdicDivergenceAndMahler
open Collatz.Wave31.DivergentSummabilityAndAffineDefects
open Collatz.Wave32.SuperpolynomialKrasikovAndCoalescence
open Collatz.Wave34.DecoupledEscapeEnergyAndCycleProjection
open Collatz.Wave35.RootArrivalSaturationAndPairTrichotomy
open Collatz.Wave36.DivergentLogDensityAndThreeCoordinateRigidity
open Collatz.Wave37.Wave37RedTeamAndRosettaStone
open Collatz.Wave38.SliceEquidistributionAtomicDimensionAndElevenWayRosetta
open Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
open Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
open Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy
open Collatz.Wave42.ResonantShellAnalysisAndUnboundedRunNineEighths
open Filter Topology MeasureTheory
open scoped BigOperators Classical

/-! ## Section 0: Shared Fejér Inner Product, Weighted `L²` Norm, & Elementary Helpers -/

section Helpers43A

/-- Weighted Fejér `L²` norm squared `‖f‖_{L, w}^2 = ∑_{|ℓ| < L} fejerWeight L ℓ * ‖f ℓ‖^2`. -/
noncomputable def fejerL2Sq (L : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖f ℓ‖ ^ 2

/-- Weighted Fejér sesquilinear inner product `⟨f, g⟩_{L, w} = ∑_{|ℓ| < L} w_L(ℓ) * f(ℓ) * conj(g(ℓ))`. -/
noncomputable def fejerInner (L : ℕ) (f g : ℤ → ℂ) : ℂ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
    (fejerWeight L ℓ : ℂ) * (f ℓ * starRingEnd ℂ (g ℓ))

private lemma cPhase_zero_43a : cPhase 0 = 1 := by
  unfold cPhase; simp

private lemma cPhase_add_43a (a b : ℝ) : cPhase (a + b) = cPhase a * cPhase b := by
  unfold cPhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private lemma cPhase_neg_43a (θ : ℝ) : cPhase (-θ) = (cPhase θ)⁻¹ := by
  unfold cPhase; push_cast; rw [← Complex.exp_neg]; congr 1; ring

private lemma cPhase_norm_43a (θ : ℝ) : ‖cPhase θ‖ = 1 := by
  unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma cPhase_conj_43a (θ : ℝ) : starRingEnd ℂ (cPhase θ) = cPhase (-θ) := by
  unfold cPhase; rw [← Complex.exp_conj]; simp

private lemma cPhase_two_pi_int_43a (m : ℤ) : cPhase (2 * Real.pi * (m : ℝ)) = 1 := by
  unfold cPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

private lemma cPhase_eq_cos_add_sin_I_43a (θ : ℝ) :
    cPhase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold cPhase
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_cPhase_sub_one_le_43a (θ : ℝ) : ‖cPhase θ - 1‖ ≤ |θ| := by
  have hsq : ‖cPhase θ - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, cPhase_eq_cos_add_sin_I_43a]
    have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]; ring
    have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]; ring
    rw [Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (cPhase θ - 1), abs_nonneg θ]

private lemma norm_cPhase_two_pi_sub_one_le_43a (α : ℝ) :
    ‖cPhase (2 * Real.pi * α) - 1‖ ≤ 2 * Real.pi * distToInt α := by
  have hper : cPhase (2 * Real.pi * α) = cPhase (2 * Real.pi * (α - (round α : ℝ))) := by
    have h : 2 * Real.pi * α = 2 * Real.pi * (α - (round α : ℝ)) + 2 * Real.pi * (round α : ℝ) := by ring
    rw [h, cPhase_add_43a, cPhase_two_pi_int_43a, mul_one]
  rw [hper]
  refine (norm_cPhase_sub_one_le_43a _).trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rfl

private lemma distToInt_add_le_43a (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  have h := distToInt_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  calc distToInt (x + y)
      ≤ |x + y - ((round x : ℝ) + (round y : ℝ))| := h
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distToInt x + distToInt y := rfl

private lemma distToInt_sub_le_43a (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg]
  exact (distToInt_add_le_43a x (-y)).trans_eq (by rw [distToInt_neg])

private lemma distToInt_eq_zero_iff_43a (x : ℝ) : distToInt x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  constructor
  · intro h
    unfold distToInt at h
    exact ⟨round x, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨m, rfl⟩
    refine le_antisymm ?_ (distToInt_nonneg _)
    have h := distToInt_le_abs_sub_int (m : ℝ) m
    simpa using h

private lemma fejerOrder_ge_one_43a (L : ℕ) : 1 ≤ fejerOrder L := le_max_left _ _

private lemma fejerOrder_le_rpow_43a {L : ℕ} (hL : 1 ≤ L) :
    (fejerOrder L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
  unfold fejerOrder
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hrp1 : (1 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hL1 (by norm_num)
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le hrp1 (Nat.floor_le (by positivity))

private lemma fejerOrder_ge_half_rpow_43a {L : ℕ} (hL : 1024 ≤ L) :
    (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (fejerOrder L : ℝ) := by
  have h2_le : (2 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1024 : (2 : ℝ) ^ (10 : ℝ) ≤ (L : ℝ) := by
      have : (2 : ℝ) ^ (10 : ℝ) = (1024 : ℝ) := by norm_num
      rw [this]; exact_mod_cast hL
    have h1 := Real.rpow_le_rpow (by positivity) h1024 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    norm_num at h1; exact h1
  have hfl : (L : ℝ) ^ ((1 : ℝ) / 10) - 1 < (fejerOrder L : ℝ) := by
    have h1 : (L : ℝ) ^ ((1 : ℝ) / 10) < ((Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (fejerOrder L : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)))
    linarith
  linarith

private lemma fejerWeight_nonneg_43a {L : ℕ} {ℓ : ℤ}
    (hℓ : ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)) : 0 ≤ fejerWeight L ℓ := by
  unfold fejerWeight
  split_ifs with h0
  · exact le_rfl
  · have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [Finset.mem_Icc] at hℓ
    have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
    exact mul_nonneg (mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs))
      (fejerKernel_nonneg _ _)

private lemma fejerL2Sq_nonneg_43a (L : ℕ) (f : ℤ → ℂ) : 0 ≤ fejerL2Sq L f :=
  Finset.sum_nonneg fun _ hℓ => mul_nonneg (fejerWeight_nonneg_43a hℓ) (sq_nonneg _)

private lemma Ioo_int_eq_Icc_43a (M : ℕ) :
    Finset.Ioo (-(M : ℤ)) (M : ℤ) = Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
  ext j; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega

private lemma fejer_duality_identity_43a {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) (α : ℝ) :
    ((1 / (L : ℝ) : ℝ) : ℂ) *
      ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
          (fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * α) =
    ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      (((1 - (|j| : ℝ) / (M : ℝ)) *
        (fejerKernel L (α + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) : ℝ) : ℂ) := by
  have h1 : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
        (fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * α) =
      ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          (((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * (α + (j : ℝ) * (Real.log 3 / Real.log 2)))) := by
    intro ℓ _
    rw [fejerKernel_eq_sum hM, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hph : cPhase (2 * Real.pi * (j : ℝ) * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) *
        cPhase (2 * Real.pi * (ℓ : ℝ) * α) =
        cPhase (2 * Real.pi * (ℓ : ℝ) * (α + (j : ℝ) * (Real.log 3 / Real.log 2))) := by
      rw [← cPhase_add_43a]; congr 1; ring
    calc ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
            (((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) *
              cPhase (2 * Real.pi * (j : ℝ) * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * α)
        = ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            (((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
              (cPhase (2 * Real.pi * (j : ℝ) * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * α))) := by ring
      _ = _ := by rw [hph]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← fejerKernel_eq_sum hL]
  push_cast; ring

private lemma fejerL2_sqrt_add_le_43a (L : ℕ) (f g : ℤ → ℂ) :
    Real.sqrt (fejerL2Sq L (fun ℓ => f ℓ + g ℓ)) ≤
      Real.sqrt (fejerL2Sq L f) + Real.sqrt (fejerL2Sq L g) := by
  set A := fejerL2Sq L f
  set B := fejerL2Sq L g
  have hA_nn : 0 ≤ A := fejerL2Sq_nonneg_43a L f
  have hB_nn : 0 ≤ B := fejerL2Sq_nonneg_43a L g
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))]
  have hparam : ∀ t : ℝ, 0 < t →
      fejerL2Sq L (fun ℓ => f ℓ + g ℓ) ≤ (1 + t) * A + (1 + t⁻¹) * B := by
    intro t ht
    dsimp [A, B, fejerL2Sq]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hw := fejerWeight_nonneg_43a hℓ
    have htri : ‖f ℓ + g ℓ‖ ^ 2 ≤ (‖f ℓ‖ + ‖g ℓ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hamgm : 2 * ‖f ℓ‖ * ‖g ℓ‖ ≤ t * ‖f ℓ‖ ^ 2 + t⁻¹ * ‖g ℓ‖ ^ 2 := by
      have hsq : 0 ≤ (t * ‖f ℓ‖ - ‖g ℓ‖) ^ 2 := sq_nonneg _
      have h1 : 2 * t * ‖f ℓ‖ * ‖g ℓ‖ ≤ t ^ 2 * ‖f ℓ‖ ^ 2 + ‖g ℓ‖ ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
      have hl : t⁻¹ * (2 * t * ‖f ℓ‖ * ‖g ℓ‖) = 2 * ‖f ℓ‖ * ‖g ℓ‖ := by field_simp [ht.ne']
      have hr : t⁻¹ * (t ^ 2 * ‖f ℓ‖ ^ 2 + ‖g ℓ‖ ^ 2) = t * ‖f ℓ‖ ^ 2 + t⁻¹ * ‖g ℓ‖ ^ 2 := by
        field_simp [ht.ne']
      linarith
    have hcell : ‖f ℓ + g ℓ‖ ^ 2 ≤ (1 + t) * ‖f ℓ‖ ^ 2 + (1 + t⁻¹) * ‖g ℓ‖ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hcell hw]
  by_cases hA0 : A = 0
  · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_43a hℓ) (sq_nonneg ‖f ℓ‖))).mp hA0
    have heq : fejerL2Sq L (fun ℓ => f ℓ + g ℓ) = B := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rcases mul_eq_zero.mp (hterm0 ℓ hℓ) with hw0 | hf0
      · simp [hw0]
      · have hf : f ℓ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hf0)
        simp [hf]
    rw [heq, hA0, Real.sqrt_zero, zero_add, Real.sq_sqrt hB_nn]
  · by_cases hB0 : B = 0
    · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_43a hℓ) (sq_nonneg ‖g ℓ‖))).mp hB0
      have heq : fejerL2Sq L (fun ℓ => f ℓ + g ℓ) = A := by
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rcases mul_eq_zero.mp (hterm0 ℓ hℓ) with hw0 | hg0
        · simp [hw0]
        · have hg : g ℓ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hg0)
          simp [hg]
      rw [heq, hB0, Real.sqrt_zero, add_zero, Real.sq_sqrt hA_nn]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      set t : ℝ := Real.sqrt B / Real.sqrt A
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      refine (hparam t ht_pos).trans_eq ?_
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_nn
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_nn
      have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
      dsimp [t]; field_simp [hsA_ne, hsB_ne]; nlinarith [hsqA, hsqB]

private lemma fejerInner_norm_le_43a (L : ℕ) (f g : ℤ → ℂ) :
    ‖fejerInner L f g‖ ≤ Real.sqrt (fejerL2Sq L f) * Real.sqrt (fejerL2Sq L g) := by
  have h1 : ‖fejerInner L f g‖ ≤
      ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) * (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖) := by
    unfold fejerInner
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
    have hw := fejerWeight_nonneg_43a hℓ
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    have hsq : Real.sqrt (fejerWeight L ℓ) * Real.sqrt (fejerWeight L ℓ) = fejerWeight L ℓ :=
      Real.mul_self_sqrt hw
    exact le_of_eq (by
      calc fejerWeight L ℓ * (‖f ℓ‖ * ‖g ℓ‖)
          = (Real.sqrt (fejerWeight L ℓ) * Real.sqrt (fejerWeight L ℓ)) * (‖f ℓ‖ * ‖g ℓ‖) := by rw [hsq]
        _ = Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖ * (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖) := by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1))
    (fun ℓ => Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖)
    (fun ℓ => Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖)
  have hsumA : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      (Real.sqrt (fejerWeight L ℓ) * ‖f ℓ‖) ^ 2 = fejerL2Sq L f := by
    unfold fejerL2Sq
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [mul_pow, Real.sq_sqrt (fejerWeight_nonneg_43a hℓ)]
  have hsumB : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      (Real.sqrt (fejerWeight L ℓ) * ‖g ℓ‖) ^ 2 = fejerL2Sq L g := by
    unfold fejerL2Sq
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [mul_pow, Real.sq_sqrt (fejerWeight_nonneg_43a hℓ)]
  rw [hsumA, hsumB] at hcs
  have hsq : ‖fejerInner L f g‖ ^ 2 ≤ (Real.sqrt (fejerL2Sq L f) * Real.sqrt (fejerL2Sq L g)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (fejerL2Sq_nonneg_43a L f), Real.sq_sqrt (fejerL2Sq_nonneg_43a L g)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hprod_nn : 0 ≤ Real.sqrt (fejerL2Sq L f) * Real.sqrt (fejerL2Sq L g) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (fejerInner L f g), hprod_nn]

private lemma sum_inv_sq_Icc_le_two_43a (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; norm_num
    · have h1 : (Finset.Icc 1 (N + 1)) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (N + 1) ∉ Finset.Icc 1 N := by simp
      -- Stronger induction: `∑_{m=1}^N 1/m^2 ≤ 2 - 1/N` for `N ≥ 1`
      suffices hstrong : ∀ K : ℕ, 1 ≤ K →
          ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) by
        have h := hstrong (N + 1) (by omega)
        have hpos : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro K hK
      induction K with
      | zero => omega
      | succ K ihK =>
        by_cases hK0 : K = 0
        · subst hK0; norm_num
        · have hK1 : 1 ≤ K := by omega
          have hins : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp)]
          have hstep := ihK hK1
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
          have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
          have hineq : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
            have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            have hdiff : 1 / (K : ℝ) - 1 / ((K : ℝ) + 1) = 1 / ((K : ℝ) * ((K : ℝ) + 1)) := by
              field_simp [hKpos.ne', (show (K : ℝ) + 1 ≠ 0 by positivity)]; ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          linarith

private lemma fejerL2Sq_one_sub_omega_le_43a {L : ℕ} (hL : 1 ≤ L) :
    fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) ≤ 4 / (fejerOrder L : ℝ) := by
  have hLne : L ≠ 0 := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hM1 : 1 ≤ fejerOrder L := fejerOrder_ge_one_43a L
  have hsum_w1 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) = 1 := by
    have hK0 := fejerKernel_eq_sum hL 0
    simp only [mul_zero, cPhase_zero_43a, mul_one, fejerKernel_zero_phase hL,
      ← Complex.ofReal_sum] at hK0
    have hreal : (L : ℝ) = ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (1 - (|ℓ| : ℝ) / (L : ℝ)) := Complex.ofReal_injective hK0
    rw [← Finset.mul_sum, ← hreal]; field_simp [hLpos.ne']
  unfold fejerL2Sq
  calc ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2
      ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (4 / (fejerOrder L : ℝ)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [Finset.mem_Icc] at hℓ
        have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
        have hfac_nn : 0 ≤ (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) :=
          mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs)
        have h1om_eq : ‖1 - omegaPhase ℓ‖ =
            ‖1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))‖ := by
          have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hom : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
            unfold omegaPhase dyadicFreq; congr 1; field_simp [hlog2]
          rw [hom, ← cPhase_conj_43a]
          have hconj : starRingEnd ℂ (1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) =
              1 - starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by simp
          rw [← hconj, Complex.norm_conj]
        unfold fejerWeight
        simp only [hLne, ↓reduceIte]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hfac_nn
        rw [h1om_eq]
        exact fejerKernel_mul_norm_sub_one_sq_le hM1 ((ℓ : ℝ) * (Real.log 3 / Real.log 2))
    _ = (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (4 / (fejerOrder L : ℝ)) := by
        rw [← Finset.sum_mul]
    _ = 4 / (fejerOrder L : ℝ) := by rw [hsum_w1, one_mul]

private lemma log_le_inv_mul_rpow_43a {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ (1 / a) * x ^ a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
  linarith

end Helpers43A

/-! ## Section 1: Pillar 1 — Exact Fejér–Mellin Two-Frequency Autocorrelation Expansion & Logarithmic Raw-Diagonal Growth -/

section Pillar1TwoFreqAutocorrelation

/-- Normalized Fejér kernel `P_L(t) = K_L(t) / L = ‖(1/L) ∑_{k=0}^{L-1} exp(2πi k t)‖^2` (`0` at `L = 0`). -/
noncomputable def fejerNormalizedKernel (L : ℕ) (t : ℝ) : ℝ :=
  if L = 0 then 0 else fejerKernel L t / (L : ℝ)

/-- Exact two-frequency Fejér–Mellin correlation kernel:
`T_L(β) = ∑_{j ∈ Ioo (-M(L)) M(L)} (1 - |j| / M(L)) * P_L(β + j * log₂ 3)`. -/
noncomputable def twoFreqKernel (L : ℕ) (β : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
    (1 - (|j| : ℝ) / (fejerOrder L : ℝ)) *
      fejerNormalizedKernel L (β + (j : ℝ) * (Real.log 3 / Real.log 2))

/-- Canonical representative odd divergent integer `r_B = (Quotient.out B).1 ∈ B`. -/
noncomputable def compRep (B : DivComp) : ℕ :=
  (Quotient.out B).1

/-- Base-2 logarithmic Bernstein height `θ_B = log₂ Q(r_B)` of a divergent component `B`. -/
noncomputable def compPhaseLog2 (B : DivComp) : ℝ :=
  Real.log (bernsteinHeight (compRep B)) / Real.log 2

/-- Multiplicative `{2, 3}`-resonance equivalence on divergent components:
`B ~ B' ↔ ∃ a b : ℤ, Q(r_B) / Q(r_{B'}) = 2^a * 3^b`. -/
def compResonantEquiv (B B' : DivComp) : Prop :=
  ∃ a b : ℤ,
    bernsteinHeight (compRep B) / bernsteinHeight (compRep B') = (2 : ℝ) ^ a * (3 : ℝ) ^ b

private lemma compRep_inDivComp_43a (B : DivComp) : inDivComp B (compRep B) :=
  ⟨(Quotient.out B).2, Quotient.out_eq B⟩

private lemma bernsteinHeight_compRep_pos_43a (B : DivComp) :
    0 < bernsteinHeight (compRep B) := by
  have hr := compRep_inDivComp_43a B
  have hodd : compRep B % 2 = 1 := hr.1.1
  have hpos : (0 : ℝ) < (compRep B : ℝ) := by exact_mod_cast (show 0 < compRep B by omega)
  exact div_pos hpos (rDiscInf_pos_of_divergent hodd hr.1.2)

/-- Exact-collision energy `E_exact = ∑'_C (∑'_{B ∈ C} divFlux B)^2` over `{2, 3}`-resonant
equivalence classes `C` of `DivComp`. -/
noncomputable def exactCollisionEnergy : ℝ :=
  ∑' p : DivComp × DivComp, if compResonantEquiv p.1 p.2 then divFlux p.1 * divFlux p.2 else 0

/-- Raw `x`-diagonal `D_L = ∑'_{x odd} ‖s_{ℓ, x}‖_{L, w}^2`. -/
noncomputable def rawDiagonal (L : ℕ) : ℝ :=
  ∑' x : ℕ, fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x)

private lemma fejerNormalizedKernel_eq_norm_sq_43a {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    fejerNormalizedKernel L t =
      ‖((1 / (L : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range L, cPhase (2 * Real.pi * (k : ℝ) * t)‖ ^ 2 := by
  have hLne : L ≠ 0 := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold fejerNormalizedKernel fejerKernel
  simp only [hLne, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (L : ℝ)), mul_pow]
  rw [div_eq_mul_inv, one_div, inv_pow]
  ring

private lemma fejerNormalizedKernel_nonneg_43a (L : ℕ) (t : ℝ) :
    0 ≤ fejerNormalizedKernel L t := by
  unfold fejerNormalizedKernel
  split_ifs
  · exact le_rfl
  · exact div_nonneg (fejerKernel_nonneg L t) (Nat.cast_nonneg L)

private lemma fejerNormalizedKernel_le_one_43a {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    fejerNormalizedKernel L t ≤ 1 := by
  have hLne : L ≠ 0 := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold fejerNormalizedKernel
  simp only [hLne, ↓reduceIte]
  rw [div_le_one hLpos]
  exact fejerKernel_le_order hL t

private lemma fejerNormalizedKernel_le_inv_dist_sq_43a {L : ℕ} (hL : 1 ≤ L) {t : ℝ}
    (ht : 0 < distToInt t) :
    fejerNormalizedKernel L t ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt t ^ 2) := by
  have hLne : L ≠ 0 := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold fejerNormalizedKernel
  simp only [hLne, ↓reduceIte]
  have hK := fejerKernel_le_inv_dist_sq hL ht
  calc fejerKernel L t / (L : ℝ)
      ≤ (1 / (4 * (L : ℝ) * distToInt t ^ 2)) / (L : ℝ) := div_le_div_of_nonneg_right hK hLpos.le
    _ = 1 / (4 * (L : ℝ) ^ 2 * distToInt t ^ 2) := by field_simp [hLpos.ne', ht.ne']

private lemma twoFreqKernel_duality_43a {L : ℕ} (hL : 1 ≤ L) (β : ℝ) :
    (twoFreqKernel L β : ℂ) =
      ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β) := by
  have hLne : L ≠ 0 := by omega
  have hM1 : 1 ≤ fejerOrder L := fejerOrder_ge_one_43a L
  have hdual := fejer_duality_identity_43a hL hM1 β
  have hlhs : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β) =
      ((1 / (L : ℝ) : ℝ) : ℂ) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
            (fejerKernel (fejerOrder L) ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) : ℂ) *
              cPhase (2 * Real.pi * (ℓ : ℝ) * β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    unfold fejerWeight; simp only [hLne, ↓reduceIte]; push_cast; ring
  rw [hlhs, hdual]
  unfold twoFreqKernel fejerNormalizedKernel
  rw [Ioo_int_eq_Icc_43a (fejerOrder L), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hLne, ↓reduceIte]

private lemma twoFreqKernel_zero_eq_weightSum_43a {L : ℕ} (hL : 1 ≤ L) :
    twoFreqKernel L 0 = fejerWeightSum L := by
  have h := twoFreqKernel_duality_43a hL 0
  simp only [mul_zero, cPhase_zero_43a, mul_one, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

/-- **Pillar 1.1 (`twoFreqKernel_basic_and_near_collision`):**
Exact properties and uniform single-moving-near-collision approximation of the two-frequency
correlation kernel `T_L(β)`:
1. `P_L(t) = ‖(1/L) ∑_{k=0}^{L-1} exp(2πi k t)‖^2` for `L ≥ 1`.
2. `0 ≤ T_L(β) ≤ T_L(0)` for all `L, β`, and `T_L(0) → 1`.
3. **Single-moving-near-collision approximation:** There exists an explicit constant `C > 0`
   (`C = 4 * 2^{18} / (log(4/3) / log 2)^2`) such that for every `L ≥ 1` and every `β : ℝ`,
   there exists `j_L ∈ Ioo (-M(L)) M(L)` with
   `0 ≤ T_L(β) - (1 - |j_L|/M(L)) P_L(β + j_L α) ≤ C * M(L)^{18} / L^2 ≤ C * L^{-1/5}`! -/
theorem twoFreqKernel_basic_and_near_collision :
    (∀ L : ℕ, 1 ≤ L → ∀ t : ℝ,
      fejerNormalizedKernel L t =
        ‖((1 / (L : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range L, cPhase (2 * Real.pi * (k : ℝ) * t)‖ ^ 2) ∧
    (∀ L : ℕ, ∀ β : ℝ, 0 ≤ twoFreqKernel L β ∧ twoFreqKernel L β ≤ twoFreqKernel L 0) ∧
    Tendsto (fun L : ℕ => twoFreqKernel L 0) atTop (nhds 1) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ,
        ∃ j_L ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
          0 ≤ twoFreqKernel L β -
              (1 - (|j_L| : ℝ) / (fejerOrder L : ℝ)) *
                fejerNormalizedKernel L (β + (j_L : ℝ) * (Real.log 3 / Real.log 2)) ∧
          twoFreqKernel L β -
              (1 - (|j_L| : ℝ) / (fejerOrder L : ℝ)) *
                fejerNormalizedKernel L (β + (j_L : ℝ) * (Real.log 3 / Real.log 2)) ≤
            C * ((fejerOrder L : ℝ) ^ 18 / (L : ℝ) ^ 2) ∧
          C * ((fejerOrder L : ℝ) ^ 18 / (L : ℝ) ^ 2) ≤ C * (L : ℝ) ^ (-(1 : ℝ) / 5)) := by
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := div_pos hlog43_pos hlog2_pos
  -- Part 2: `0 ≤ T_L(β) ≤ T_L(0)`
  have hbasic : ∀ L : ℕ, ∀ β : ℝ, 0 ≤ twoFreqKernel L β ∧ twoFreqKernel L β ≤ twoFreqKernel L 0 := by
    intro L β
    have hnn : 0 ≤ twoFreqKernel L β := by
      unfold twoFreqKernel
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Ioo] at hj
      have hMpos : (0 : ℝ) < (fejerOrder L : ℝ) := by
        exact_mod_cast (show 0 < fejerOrder L by have := fejerOrder_ge_one_43a L; omega)
      have habs : (|j| : ℝ) ≤ (fejerOrder L : ℝ) := by
        exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (fejerOrder L : ℤ))
      exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
        (fejerNormalizedKernel_nonneg_43a L _)
    refine ⟨hnn, ?_⟩
    by_cases hL0 : L = 0
    · subst hL0; unfold twoFreqKernel fejerNormalizedKernel; simp
    · have hL1 : 1 ≤ L := by omega
      have hdual := congrArg Complex.re (twoFreqKernel_duality_43a hL1 β)
      rw [Complex.ofReal_re, Complex.re_sum] at hdual
      rw [hdual, twoFreqKernel_zero_eq_weightSum_43a hL1]
      unfold fejerWeightSum
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hre : ((fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * β)).re =
          fejerWeight L ℓ * Real.cos (2 * Real.pi * (ℓ : ℝ) * β) := by
        rw [cPhase_eq_cos_add_sin_I_43a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hre]
      exact mul_le_of_le_one_right (fejerWeight_nonneg_43a hℓ) (Real.cos_le_one _)
  -- Part 3: `T_L(0) → 1`
  have hT0_lim : Tendsto (fun L : ℕ => twoFreqKernel L 0) atTop (nhds 1) := by
    refine fejerWeightSum_tendsto_one.2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (twoFreqKernel_zero_eq_weightSum_43a hL).symm
  -- Part 4: Single-moving-near-collision approximation with `C = 4 * 2^18 / c0^2`!
  refine ⟨fun L hL t => fejerNormalizedKernel_eq_norm_sq_43a hL t, hbasic, hT0_lim,
    4 * (2 : ℝ) ^ 18 / c0 ^ 2, by positivity, fun L hL β => ?_⟩
  set M : ℕ := fejerOrder L
  have hM1 : 1 ≤ M := fejerOrder_ge_one_43a L
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  set I : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hI_ne : I.Nonempty := ⟨0, by simp only [I, Finset.mem_Ioo]; omega⟩
  set α : ℝ := Real.log 3 / Real.log 2
  obtain ⟨j_L, hj_L_mem, hj_L_min⟩ :=
    Finset.exists_min_image I (fun j => distToInt (β + (j : ℝ) * α)) hI_ne
  refine ⟨j_L, hj_L_mem, ?_, ?_, ?_⟩
  · -- Lower bound `0 ≤ T_L(β) - term(j_L)`
    unfold twoFreqKernel
    rw [← Finset.add_sum_erase _ _ hj_L_mem, add_sub_cancel_left]
    refine Finset.sum_nonneg fun j hj => ?_
    have hjI := (Finset.mem_erase.mp hj).2
    rw [Finset.mem_Ioo] at hjI
    have habs : (|j| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (M : ℤ))
    exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
      (fejerNormalizedKernel_nonneg_43a L _)
  · -- Upper bound via `δ/2`-bucket injection on signed fractional residuals!
    unfold twoFreqKernel
    rw [← Finset.add_sum_erase _ _ hj_L_mem, add_sub_cancel_left]
    set S : Finset ℤ := I.erase j_L
    set δ : ℝ := c0 / (2 * (M : ℝ)) ^ 9
    have hδ_pos : 0 < δ := by positivity
    -- Signed distance to nearest integer `x(j) = (β + j α) - round(β + j α)`, `|x(j)| = distToInt(β + j α)`
    let x : ℤ → ℝ := fun j => (β + (j : ℝ) * α) - (round (β + (j : ℝ) * α) : ℝ)
    have hx_abs : ∀ j : ℤ, |x j| = distToInt (β + (j : ℝ) * α) := fun _ => rfl
    -- Pairwise separation: for distinct `j₁, j₂ ∈ I`, `δ ≤ distToInt(x j₁ - x j₂)`
    have hsep : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ → δ ≤ distToInt (x j₁ - x j₂) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hdiff_ne : j₁ - j₂ ≠ 0 := sub_ne_zero.mpr hne
      have h1 := Finset.mem_Ioo.mp hj₁
      have h2 := Finset.mem_Ioo.mp hj₂
      have hnat_le : ((j₁ - j₂).natAbs : ℝ) ≤ 2 * (M : ℝ) := by
        have hnat : (j₁ - j₂).natAbs ≤ 2 * M := by omega
        exact_mod_cast hnat
      have hpos : (0 : ℝ) < ((j₁ - j₂).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hdiff_ne
      have hge := distToInt_mul_log2_three_ge_pow_nine hdiff_ne
      have hdist_eq : distToInt (x j₁ - x j₂) = distToInt (((j₁ - j₂ : ℤ) : ℝ) * α) := by
        have heq : x j₁ - x j₂ =
            ((j₁ - j₂ : ℤ) : ℝ) * α + ((-(round (β + (j₁ : ℝ) * α) - round (β + (j₂ : ℝ) * α)) : ℤ) : ℝ) := by
          dsimp [x]; push_cast; ring
        rw [heq, distToInt_add_int]
      rw [hdist_eq]
      refine le_trans ?_ hge
      exact div_le_div_of_nonneg_left hc0_pos.le (by positivity)
        (pow_le_pow_left₀ hpos.le hnat_le 9)
    -- Every `j ∈ S` has `δ / 2 ≤ |x j|`
    have hge_half : ∀ j ∈ S, δ / 2 ≤ |x j| := by
      intro j hj
      have hjne : j ≠ j_L := (Finset.mem_erase.mp hj).1
      have hjI : j ∈ I := (Finset.mem_erase.mp hj).2
      have h1 := hsep j hjI j_L hj_L_mem hjne
      have h2 : distToInt (x j - x j_L) ≤ distToInt (x j) + distToInt (x j_L) :=
        distToInt_sub_le_43a (x j) (x j_L)
      have hdx : ∀ k : ℤ, distToInt (x k) = |x k| := fun k => by
        have heq : x k = (β + (k : ℝ) * α) + ((-round (β + (k : ℝ) * α) : ℤ) : ℝ) := by
          dsimp [x]; push_cast; ring
        rw [heq, distToInt_add_int]; rfl
      rw [hdx j, hdx j_L] at h2
      have hmin : |x j_L| ≤ |x j| := hj_L_min j hjI
      linarith
    -- Bucket map `m(j) = ⌊|x j| / (δ / 2)⌋₊`: injective on `S_+ = {j ∈ S | 0 ≤ x j}` and `S_- = {j ∈ S | x j < 0}`!
    let m : ℤ → ℕ := fun j => Nat.floor (|x j| / (δ / 2))
    have hm_ge1 : ∀ j ∈ S, 1 ≤ m j := fun j hj => by
      dsimp [m]
      exact Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; exact hge_half j hj)
    have hm_le_x : ∀ j ∈ S, (m j : ℝ) * (δ / 2) ≤ |x j| := fun j _ => by
      dsimp [m]
      exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    have hm_lt_x : ∀ j ∈ S, |x j| < ((m j : ℝ) + 1) * (δ / 2) := fun j _ => by
      dsimp [m]
      exact (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    let Spos : Finset ℤ := S.filter (fun j => 0 ≤ x j)
    let Sneg : Finset ℤ := S.filter (fun j => ¬ 0 ≤ x j)
    have hSpos_inj : Set.InjOn m (Spos : Set ℤ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have h1 := Finset.mem_filter.mp hj₁
      have h2 := Finset.mem_filter.mp hj₂
      have h1a := hm_le_x j₁ h1.1; have h1b := hm_lt_x j₁ h1.1
      have h2a := hm_le_x j₂ h2.1; have h2b := hm_lt_x j₂ h2.1
      rw [abs_of_nonneg h1.2] at h1a h1b
      rw [abs_of_nonneg h2.2] at h2a h2b
      rw [heq] at h1a h1b
      have hdiff_lt : |x j₁ - x j₂| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hdist_le : distToInt (x j₁ - x j₂) ≤ |x j₁ - x j₂| := by
        simpa using distToInt_le_abs_sub_int (x j₁ - x j₂) 0
      have hsep12 := hsep j₁ (Finset.mem_erase.mp h1.1).2 j₂ (Finset.mem_erase.mp h2.1).2 hne
      linarith
    have hSneg_inj : Set.InjOn m (Sneg : Set ℤ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have h1 := Finset.mem_filter.mp hj₁
      have h2 := Finset.mem_filter.mp hj₂
      have h1a := hm_le_x j₁ h1.1; have h1b := hm_lt_x j₁ h1.1
      have h2a := hm_le_x j₂ h2.1; have h2b := hm_lt_x j₂ h2.1
      have hn1 : x j₁ < 0 := not_le.mp h1.2
      have hn2 : x j₂ < 0 := not_le.mp h2.2
      rw [abs_of_neg hn1] at h1a h1b
      rw [abs_of_neg hn2] at h2a h2b
      rw [heq] at h1a h1b
      have hdiff_lt : |x j₁ - x j₂| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hdist_le : distToInt (x j₁ - x j₂) ≤ |x j₁ - x j₂| := by
        simpa using distToInt_le_abs_sub_int (x j₁ - x j₂) 0
      have hsep12 := hsep j₁ (Finset.mem_erase.mp h1.1).2 j₂ (Finset.mem_erase.mp h2.1).2 hne
      linarith
    have hsum_inv_sq_of_inj : ∀ T : Finset ℤ, T ⊆ S → Set.InjOn m (T : Set ℤ) →
        ∑ j ∈ T, (1 : ℝ) / ((m j : ℝ) ^ 2) ≤ 2 := by
      intro T hTS hinj
      have himg : ∑ j ∈ T, (1 : ℝ) / ((m j : ℝ) ^ 2) =
          ∑ k ∈ T.image m, (1 : ℝ) / ((k : ℝ) ^ 2) :=
        (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) fun a ha b hb h => hinj ha hb h).symm
      rw [himg]
      set Nmax := (T.image m).sup id
      have hsub : T.image m ⊆ Finset.Icc 1 Nmax := by
        intro k hk
        obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Icc.mpr ⟨hm_ge1 j (hTS hjT), Finset.le_sup (f := id) hk⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_sq_Icc_le_two_43a Nmax)
    have hterm_le : ∀ j ∈ S,
        (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel L (β + (j : ℝ) * α) ≤
          (1 / ((L : ℝ) ^ 2 * δ ^ 2)) * (1 / ((m j : ℝ) ^ 2)) := by
      intro j hj
      have hdist_pos : 0 < distToInt (β + (j : ℝ) * α) :=
        lt_of_lt_of_le (by positivity) (hge_half j hj)
      have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL hdist_pos
      have hmpos : (0 : ℝ) < (m j : ℝ) := by exact_mod_cast (show 0 < m j by have := hm_ge1 j hj; omega)
      have hsq : ((m j : ℝ) * (δ / 2)) ^ 2 ≤ distToInt (β + (j : ℝ) * α) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hm_le_x j hj) 2
      have h1 : 1 - (|j| : ℝ) / (M : ℝ) ≤ 1 := by
        have : 0 ≤ (|j| : ℝ) / (M : ℝ) := by positivity
        linarith
      calc (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel L (β + (j : ℝ) * α)
          ≤ 1 * fejerNormalizedKernel L (β + (j : ℝ) * α) :=
            mul_le_mul_of_nonneg_right h1 (fejerNormalizedKernel_nonneg_43a L _)
        _ = fejerNormalizedKernel L (β + (j : ℝ) * α) := one_mul _
        _ ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt (β + (j : ℝ) * α) ^ 2) := hP
        _ ≤ 1 / (4 * (L : ℝ) ^ 2 * ((m j : ℝ) * (δ / 2)) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = (1 / ((L : ℝ) ^ 2 * δ ^ 2)) * (1 / ((m j : ℝ) ^ 2)) := by
            field_simp [hLpos.ne', hδ_pos.ne', hmpos.ne']; ring
    have hsplit_S : ∑ j ∈ S, (1 : ℝ) / ((m j : ℝ) ^ 2) =
        (∑ j ∈ Spos, (1 : ℝ) / ((m j : ℝ) ^ 2)) + ∑ j ∈ Sneg, (1 : ℝ) / ((m j : ℝ) ^ 2) := by
      exact (Finset.sum_filter_add_sum_filter_not S (fun j => 0 ≤ x j) _).symm
    have hsum_m_le4 : ∑ j ∈ S, (1 : ℝ) / ((m j : ℝ) ^ 2) ≤ 4 := by
      rw [hsplit_S]
      have hp := hsum_inv_sq_of_inj Spos (Finset.filter_subset _ _) hSpos_inj
      have hn := hsum_inv_sq_of_inj Sneg (Finset.filter_subset _ _) hSneg_inj
      linarith
    calc ∑ j ∈ S, (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel L (β + (j : ℝ) * α)
        ≤ ∑ j ∈ S, (1 / ((L : ℝ) ^ 2 * δ ^ 2)) * (1 / ((m j : ℝ) ^ 2)) := Finset.sum_le_sum hterm_le
      _ = (1 / ((L : ℝ) ^ 2 * δ ^ 2)) * ∑ j ∈ S, (1 : ℝ) / ((m j : ℝ) ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (1 / ((L : ℝ) ^ 2 * δ ^ 2)) * 4 := mul_le_mul_of_nonneg_left hsum_m_le4 (by positivity)
      _ = (4 * (2 : ℝ) ^ 18 / c0 ^ 2) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := by
          dsimp [δ]; field_simp [hLpos.ne', hc0_pos.ne', hMpos.ne']
  · -- `M^{18} / L^2 ≤ L^{-1/5}`
    have hM_le := fejerOrder_le_rpow_43a hL
    have hpow : (M : ℝ) ^ 18 ≤ (L : ℝ) ^ ((18 : ℝ) / 10) := by
      calc (M : ℝ) ^ 18 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 18 := pow_le_pow_left₀ hMpos.le hM_le 18
        _ = (L : ℝ) ^ ((18 : ℝ) / 10) := by
            rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 10)) 18, ← Real.rpow_mul hLpos.le]; norm_num
    have hdiv : (M : ℝ) ^ 18 / (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (-(1 : ℝ) / 5) := by
      calc (M : ℝ) ^ 18 / (L : ℝ) ^ 2
          ≤ (L : ℝ) ^ ((18 : ℝ) / 10) / (L : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; exact div_le_div_of_nonneg_right hpow (by positivity)
        _ = (L : ℝ) ^ (-(1 : ℝ) / 5) := by rw [← Real.rpow_sub hLpos]; norm_num
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)

private lemma fejerL2Sq_unTwisted_eq_double_tsum_43a {L : ℕ} (hL : 1 ≤ L) :
    fejerL2Sq L unTwistedFluxFourier =
      ∑' p : DivComp × DivComp,
        divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2) ∧
    (∑' p : DivComp × DivComp,
        divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2)) =
      ∑' B : DivComp, ∑' B' : DivComp,
        divFlux B * divFlux B' * twoFreqKernel L (compPhaseLog2 B - compPhaseLog2 B') := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hph_eq : ∀ (ℓ : ℤ) (B : DivComp),
      dyadicPhase ℓ (bernsteinHeight (compRep B)) =
        cPhase (2 * Real.pi * (ℓ : ℝ) * compPhaseLog2 B) := by
    intro ℓ B
    unfold dyadicPhase dyadicFreq compPhaseLog2
    congr 1; field_simp [hlog2]
  have hprod_F : Summable (fun p : DivComp × DivComp => divFlux p.1 * divFlux p.2) :=
    divFlux_summable_and_tsum_eq.1.mul_of_nonneg divFlux_summable_and_tsum_eq.1
      (fun B => (divFlux_pos B).le) (fun B => (divFlux_pos B).le)
  have hnormG_sq : ∀ ℓ : ℤ, ((‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : DivComp × DivComp,
        ((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2)) := by
    intro ℓ
    have hG_norm : Summable (fun B : DivComp =>
        ‖(divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))‖) :=
      divFlux_summable_and_tsum_eq.1.congr fun B => by
        rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (divFlux_pos B)]
    have hG_conj_norm : Summable (fun B : DivComp =>
        ‖starRingEnd ℂ ((divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B)))‖) :=
      hG_norm.congr fun B => (Complex.norm_conj _).symm
    have hmul_conj : ((‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
        unTwistedFluxFourier ℓ * starRingEnd ℂ (unTwistedFluxFourier ℓ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmul_conj]
    change (∑' B : DivComp, (divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) *
        starRingEnd ℂ (∑' B : DivComp, (divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))) = _
    rw [Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hG_norm hG_conj_norm]
    refine tsum_congr fun p => ?_
    rw [map_mul, Complex.conj_ofReal, hph_eq, hph_eq, cPhase_conj_43a]
    have hsub : cPhase (2 * Real.pi * (ℓ : ℝ) * compPhaseLog2 p.1) *
        cPhase (-(2 * Real.pi * (ℓ : ℝ) * compPhaseLog2 p.2)) =
        cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2)) := by
      rw [← cPhase_add_43a]; congr 1; ring
    push_cast; linear_combination ((divFlux p.1 : ℂ) * (divFlux p.2 : ℂ)) * hsub
  have hp_summ : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
      Summable (fun p : DivComp × DivComp =>
        (fejerWeight L ℓ : ℂ) *
          (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2)))) := by
    intro ℓ _
    refine Summable.of_norm ((hprod_F.mul_left ‖(fejerWeight L ℓ : ℂ)‖).congr fun p => ?_)
    rw [norm_mul, norm_mul, cPhase_norm_43a, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos (divFlux_pos p.1) (divFlux_pos p.2))]
  have h1 : fejerL2Sq L unTwistedFluxFourier =
      ∑' p : DivComp × DivComp,
        divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2) := by
    have hC : ((fejerL2Sq L unTwistedFluxFourier : ℝ) : ℂ) =
        ∑' p : DivComp × DivComp,
          ((divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2) : ℝ) : ℂ) := by
      unfold fejerL2Sq
      rw [Complex.ofReal_sum]
      have hstep : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ((fejerWeight L ℓ * ‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ∑' p : DivComp × DivComp,
              (fejerWeight L ℓ : ℂ) *
                (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
                  cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2))) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Complex.ofReal_mul, hnormG_sq ℓ, tsum_mul_left]
      rw [hstep, ← Summable.tsum_finsetSum hp_summ]
      refine tsum_congr fun p => ?_
      have hdual := twoFreqKernel_duality_43a hL (compPhaseLog2 p.1 - compPhaseLog2 p.2)
      have hlhs : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            (fejerWeight L ℓ : ℂ) *
              (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2))) =
          ((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              (fejerWeight L ℓ : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * (compPhaseLog2 p.1 - compPhaseLog2 p.2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hlhs, ← hdual]; push_cast; rfl
    rw [← Complex.ofReal_tsum] at hC
    exact Complex.ofReal_injective hC
  have hprod_summ : Summable (fun p : DivComp × DivComp =>
      divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2)) := by
    refine (hprod_F.mul_right (twoFreqKernel L 0)).of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
        (twoFreqKernel_basic_and_near_collision.2.1 L _).1)
      (fun p => mul_le_mul_of_nonneg_left (twoFreqKernel_basic_and_near_collision.2.1 L _).2
        (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le))
  have h2 : (∑' p : DivComp × DivComp,
        divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2)) =
      ∑' B : DivComp, ∑' B' : DivComp,
        divFlux B * divFlux B' * twoFreqKernel L (compPhaseLog2 B - compPhaseLog2 B') := by
    refine hprod_summ.tsum_prod' fun B => ?_
    refine ((divFlux_summable_and_tsum_eq.1.mul_left (divFlux B)).mul_right (twoFreqKernel L 0)).of_nonneg_of_le
      (fun B' => mul_nonneg (mul_nonneg (divFlux_pos B).le (divFlux_pos B').le)
        (twoFreqKernel_basic_and_near_collision.2.1 L _).1)
      (fun B' => mul_le_mul_of_nonneg_left (twoFreqKernel_basic_and_near_collision.2.1 L _).2
        (mul_nonneg (divFlux_pos B).le (divFlux_pos B').le))
  exact ⟨h1, h2⟩

private lemma fejerL2Sq_twistedCutoffConst_tendsto_zero_43a :
    Tendsto (fun L : ℕ => fejerL2Sq L twistedCutoffConst) atTop (nhds 0) := by
  have hbound : ∀ L : ℕ, 1024 ≤ L →
      fejerL2Sq L twistedCutoffConst ≤
        ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) +
          (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
    intro L hL
    have hL1 : 1 ≤ L := by omega
    have hLne : L ≠ 0 := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    set M := fejerOrder L
    have hM1 : 1 ≤ M := fejerOrder_ge_one_43a L
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
    unfold fejerL2Sq
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0_bd : fejerWeight L 0 * ‖twistedCutoffConst 0‖ ^ 2 ≤
        ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
      unfold fejerWeight
      simp only [hLne, ↓reduceIte, abs_zero, Int.cast_zero, zero_div, sub_zero, mul_one, zero_mul]
      rw [fejerKernel_zero_phase hM1]
      have hdiv : (M : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ (-(9 : ℝ) / 10) := by
        calc (M : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) / (L : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right (fejerOrder_le_rpow_43a hL1) hLpos.le
          _ = (L : ℝ) ^ (-(9 : ℝ) / 10) := by rw [← Real.rpow_sub hLpos]; norm_num
      calc 1 / (L : ℝ) * (M : ℝ) * ‖twistedCutoffConst 0‖ ^ 2
          = ‖twistedCutoffConst 0‖ ^ 2 * ((M : ℝ) / (L : ℝ)) := by ring
        _ ≤ ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    have hnz_bd : ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
          fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2 ≤
        (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
      have hlog2L_le : Real.log (2 + (L : ℝ)) ≤ 40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40) := by
        linarith [log_le_inv_mul_rpow_43a (by positivity : (0 : ℝ) < 2 + (L : ℝ))
          (by norm_num : (0 : ℝ) < 1 / 40)]
      have hlog2L_sq : (Real.log (2 + (L : ℝ))) ^ 2 ≤ 1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2L_le 2
        have hrp : ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 = (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        calc (Real.log (2 + (L : ℝ))) ^ 2
            ≤ (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 := h1
          _ = 1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by rw [mul_pow, hrp]; ring
      have hterm : ∀ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
          fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2 ≤
            fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2 * (33 * Real.log (2 + (L : ℝ))) ^ 2 := by
        intro ℓ hℓ
        have hℓne : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
        have hℓIcc := (Finset.mem_erase.mp hℓ).2
        rw [Finset.mem_Icc] at hℓIcc
        have hℓ_leL : |(ℓ : ℝ)| ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
        have hZ_le : ‖zetaRho1Lim ℓ‖ ≤ 33 * Real.log (2 + (L : ℝ)) :=
          (norm_zetaRho1Lim_le hℓne).trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by norm_num))
        rw [twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 hℓne, norm_mul, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ_le 2)
          (mul_nonneg (fejerWeight_nonneg_43a ((Finset.mem_erase.mp hℓ).2)) (sq_nonneg _))
      have hsum_1om : ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
          fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2 ≤ 4 / (M : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun ℓ hℓ _ =>
          mul_nonneg (fejerWeight_nonneg_43a hℓ) (sq_nonneg _)).trans
          (fejerL2Sq_one_sub_omega_le_43a hL1)
      have h4M : 4 / (M : ℝ) ≤ 8 / (L : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 : 4 / (M : ℝ) ≤ 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (fejerOrder_ge_half_rpow_43a hL)
        have h2 : 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) = 8 / (L : ℝ) ^ ((1 : ℝ) / 10) := by ring
        linarith
      calc ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
              fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2
          ≤ ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
              fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2 * (33 * Real.log (2 + (L : ℝ))) ^ 2 :=
            Finset.sum_le_sum hterm
        _ = (∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
              fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) * (33 * Real.log (2 + (L : ℝ))) ^ 2 := by
            rw [← Finset.sum_mul]
        _ ≤ (4 / (M : ℝ)) * (33 ^ 2 * (Real.log (2 + (L : ℝ))) ^ 2) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsum_1om (by positivity)
        _ ≤ (8 / (L : ℝ) ^ ((1 : ℝ) / 10)) * (33 ^ 2 * (1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20))) :=
            mul_le_mul h4M (mul_le_mul_of_nonneg_left hlog2L_sq (by positivity))
              (by positivity) (by positivity)
        _ = (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by ring
    exact add_le_add h0_bd hnz_bd
  have hlim1 : Tendsto (fun L : ℕ => ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-(9 : ℝ) / 10)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (9 : ℝ) / 10)).congr fun x => by congr 1; ring
    simpa using (h0.comp tendsto_natCast_atTop_atTop).const_mul (‖twistedCutoffConst 0‖ ^ 2)
  have hlim2 : Tendsto (fun L : ℕ =>
      (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
    have hdom : Tendsto (fun L : ℕ => (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20)) *
        (L : ℝ) ^ (-(1 : ℝ) / 20)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 20)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).congr fun x => by congr 1; ring
      simpa using (h0.comp tendsto_natCast_atTop_atTop).const_mul (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20))
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hdom
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have h2L : 2 + (L : ℝ) ≤ 3 * (L : ℝ) := by
      have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    have h1 : (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) ≤ (3 : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.mul_rpow (by norm_num) hLpos.le]
      exact Real.rpow_le_rpow (by positivity) h2L (by norm_num)
    calc (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10))
        ≤ (8 * 33 ^ 2 * 1600) * (((3 : ℝ) ^ ((1 : ℝ) / 20) * (L : ℝ) ^ ((1 : ℝ) / 20)) /
            (L : ℝ) ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20)) *
            ((L : ℝ) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by ring
      _ = (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20)) * (L : ℝ) ^ (-(1 : ℝ) / 20) := by
          rw [← Real.rpow_sub hLpos]; norm_num
  refine squeeze_zero' (Eventually.of_forall fun L => fejerL2Sq_nonneg_43a L _) ?_
    (by have h := hlim1.add hlim2; rwa [add_zero] at h)
  filter_upwards [eventually_ge_atTop 1024] with L hL
  exact hbound L hL

private lemma fejerL2Sq_atomic_sub_unTwisted_tendsto_zero_43a :
    Tendsto (fun L : ℕ =>
      fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := Real.sqrt (ε / 4)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨C, hC_nn, hcoupl⟩ := atomicFourierCoeff_sub_unTwisted_le_eps hη_pos
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp fejerWeightSum_tendsto_one.2) (1 / 2) (by norm_num)
  have hM_top : Tendsto (fun L : ℕ => (fejerOrder L : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    have h1 : Tendsto (fun L : ℕ => (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    filter_upwards [eventually_ge_atTop 1024, h1.eventually (eventually_ge_atTop B)] with L hL hB
    exact le_trans hB (fejerOrder_ge_half_rpow_43a hL)
  obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop hM_top :
    Tendsto (fun L : ℕ => 8 * C ^ 2 / (fejerOrder L : ℝ)) atTop (nhds 0))) (ε / 4) (by linarith)
  refine ⟨max (max L₁ L₂) 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hbd_L : fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) ≤
      (2 * η ^ 2) * fejerWeightSum L + 8 * C ^ 2 / (fejerOrder L : ℝ) := by
    have hpt : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        fejerWeight L ℓ * ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2 ≤
          (2 * η ^ 2) * fejerWeight L ℓ +
            (2 * C ^ 2) * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) := by
      intro ℓ hℓ
      have hsq : ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2 ≤
          2 * η ^ 2 + 2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcoupl ℓ) 2
        nlinarith [sq_nonneg (η - C * ‖1 - omegaPhase ℓ‖)]
      have hmul := mul_le_mul_of_nonneg_left hsq (fejerWeight_nonneg_43a hℓ)
      linarith
    calc fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)
        ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ((2 * η ^ 2) * fejerWeight L ℓ + (2 * C ^ 2) * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 * η ^ 2) * fejerWeightSum L +
            (2 * C ^ 2) * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      _ ≤ (2 * η ^ 2) * fejerWeightSum L + (2 * C ^ 2) * (4 / (fejerOrder L : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left (fejerL2Sq_one_sub_omega_le_43a hL1) (by positivity : 0 ≤ 2 * C ^ 2)]
      _ = (2 * η ^ 2) * fejerWeightSum L + 8 * C ^ 2 / (fejerOrder L : ℝ) := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (fejerL2Sq_nonneg_43a L _)]
  have hW_lt := hL₁ L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
  rw [Real.dist_eq] at hW_lt
  have hW_le : fejerWeightSum L ≤ 3 / 2 := by linarith [(abs_lt.mp hW_lt).2]
  have hM_lt := hL₂ L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM_lt
  have hη_sq : η ^ 2 = ε / 4 := Real.sq_sqrt (by linarith)
  calc fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)
      ≤ (2 * η ^ 2) * fejerWeightSum L + 8 * C ^ 2 / (fejerOrder L : ℝ) := hbd_L
    _ ≤ (2 * (ε / 4)) * (3 / 2) + 8 * C ^ 2 / (fejerOrder L : ℝ) := by
        rw [hη_sq]; linarith [mul_le_mul_of_nonneg_left hW_le (by linarith : 0 ≤ 2 * (ε / 4))]
    _ < ε := by linarith

/-- **Pillar 1.2 (`fejerEnergy_exact_twoFreq_expansion`):**
Exact asymptotic expansion of the phase-free Fejér energy `fejerEnergy L` in terms of the
two-frequency correlation kernel `twoFreqKernel L`:
`Tendsto (fun L => fejerEnergy L - ∑'_B ∑'_{B'} divFlux B * divFlux B' * T_L(θ_B - θ_{B'})) atTop (nhds 0)`. -/
theorem fejerEnergy_exact_twoFreq_expansion :
    Tendsto (fun L : ℕ =>
      fejerEnergy L -
        ∑' B : DivComp, ∑' B' : DivComp,
          divFlux B * divFlux B' * twoFreqKernel L (compPhaseLog2 B - compPhaseLog2 B'))
      atTop (nhds 0) := by
  set F : ℝ := ∑' B : DivComp, divFlux B
  have hF_nn : 0 ≤ F := tsum_nonneg fun B => (divFlux_pos B).le
  have hG_upper : ∀ L : ℕ, fejerL2Sq L unTwistedFluxFourier ≤ F ^ 2 * fejerWeightSum L := by
    intro L
    unfold fejerL2Sq fejerWeightSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hG_le : ‖unTwistedFluxFourier ℓ‖ ≤ F := by
      have hns : Summable (fun B : DivComp =>
          ‖(divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep B))‖) :=
        divFlux_summable_and_tsum_eq.1.congr fun B => by
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (divFlux_pos B)]
      exact (norm_tsum_le_tsum_norm hns).trans_eq (tsum_congr fun B => by
        rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (divFlux_pos B)])
    calc fejerWeight L ℓ * ‖unTwistedFluxFourier ℓ‖ ^ 2
        ≤ fejerWeight L ℓ * F ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG_le 2) (fejerWeight_nonneg_43a hℓ)
      _ = F ^ 2 * fejerWeight L ℓ := by ring
  have hsqrt_diff_zero : Tendsto (fun L : ℕ =>
      Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq L unTwistedFluxFourier)) atTop (nhds 0) := by
    have hdom_zero : Tendsto (fun L : ℕ =>
        Real.sqrt (fejerL2Sq L twistedCutoffConst) +
          Real.sqrt (fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq L twistedCutoffConst)) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp fejerL2Sq_twistedCutoffConst_tendsto_zero_43a)
      have h2 : Tendsto (fun L : ℕ =>
          Real.sqrt (fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ))) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp fejerL2Sq_atomic_sub_unTwisted_tendsto_zero_43a)
      simpa using h1.add h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hdom_zero
    rw [Real.norm_eq_abs]
    have hE_eq : fejerEnergy L = fejerL2Sq L twistedTotalDefectLim := rfl
    have hnegG : fejerL2Sq L (fun ℓ => -unTwistedFluxFourier ℓ) = fejerL2Sq L unTwistedFluxFourier := by
      unfold fejerL2Sq; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
    have hErr_le : Real.sqrt (fejerL2Sq L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) ≤
        Real.sqrt (fejerL2Sq L twistedCutoffConst) +
          Real.sqrt (fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) := by
      have hfn : (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) =
          fun ℓ => twistedCutoffConst ℓ + -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) := by
        funext ℓ
        have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
        linear_combination -hcons
      rw [hfn]
      have htri := fejerL2_sqrt_add_le_43a L twistedCutoffConst
        (fun ℓ => -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ))
      have hneg_err : fejerL2Sq L (fun ℓ => -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) =
          fejerL2Sq L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) := by
        unfold fejerL2Sq; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
      rwa [hneg_err] at htri
    have h1 : Real.sqrt (fejerEnergy L) ≤ Real.sqrt (fejerL2Sq L unTwistedFluxFourier) +
        Real.sqrt (fejerL2Sq L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
      rw [hE_eq, ← hnegG]
      have hfn : twistedTotalDefectLim =
          fun ℓ => (-unTwistedFluxFourier ℓ) + (twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) := by
        funext ℓ; ring
      conv_lhs => rw [hfn]
      exact fejerL2_sqrt_add_le_43a L _ _
    have h2 : Real.sqrt (fejerL2Sq L unTwistedFluxFourier) ≤ Real.sqrt (fejerEnergy L) +
        Real.sqrt (fejerL2Sq L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
      rw [hE_eq, ← hnegG]
      have hfn : (fun ℓ => -unTwistedFluxFourier ℓ) =
          fun ℓ => twistedTotalDefectLim ℓ + (-(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
        funext ℓ; ring
      conv_lhs => rw [hfn]
      have htri := fejerL2_sqrt_add_le_43a L twistedTotalDefectLim
        (fun ℓ => -(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ))
      have hneg : fejerL2Sq L (fun ℓ => -(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) =
          fejerL2Sq L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) := by
        unfold fejerL2Sq; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
      rwa [hneg] at htri
    rw [abs_le]; constructor <;> linarith
  have hE_sub_G_zero : Tendsto (fun L : ℕ =>
      fejerEnergy L - fejerL2Sq L unTwistedFluxFourier) atTop (nhds 0) := by
    have hbd_sum : ∀ᶠ L : ℕ in atTop,
        Real.sqrt (fejerEnergy L) + Real.sqrt (fejerL2Sq L unTwistedFluxFourier) ≤ 4 * F + 4 := by
      obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp fejerWeightSum_tendsto_one.2) 1 one_pos
      obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp hsqrt_diff_zero) 1 one_pos
      filter_upwards [eventually_ge_atTop (max L₁ L₂)] with L hL
      have hW_lt := hL₁ L (le_trans (le_max_left _ _) hL)
      rw [Real.dist_eq] at hW_lt
      have hW_le : fejerWeightSum L ≤ 2 := by linarith [(abs_lt.mp hW_lt).2]
      have hG_sq : Real.sqrt (fejerL2Sq L unTwistedFluxFourier) ≤ 2 * F := by
        rw [Real.sqrt_le_left (by positivity)]
        calc fejerL2Sq L unTwistedFluxFourier ≤ F ^ 2 * fejerWeightSum L := hG_upper L
          _ ≤ F ^ 2 * 2 := mul_le_mul_of_nonneg_left hW_le (sq_nonneg F)
          _ ≤ (2 * F) ^ 2 := by nlinarith
      have hd_lt := hL₂ L (le_trans (le_max_right _ _) hL)
      rw [Real.dist_eq, sub_zero] at hd_lt
      linarith [(abs_lt.mp hd_lt).2]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hprod_zero : Tendsto (fun L : ℕ =>
        (4 * F + 4) * |Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq L unTwistedFluxFourier)|)
        atTop (nhds 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsqrt_diff_zero).const_mul (4 * F + 4)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hprod_zero
    filter_upwards [hbd_sum] with L hL
    rw [Real.norm_eq_abs]
    have hfac : fejerEnergy L - fejerL2Sq L unTwistedFluxFourier =
        (Real.sqrt (fejerEnergy L) + Real.sqrt (fejerL2Sq L unTwistedFluxFourier)) *
          (Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq L unTwistedFluxFourier)) := by
      have h1 : Real.sqrt (fejerEnergy L) ^ 2 = fejerEnergy L := Real.sq_sqrt (fejerL2Sq_nonneg_43a L _)
      have h2 : Real.sqrt (fejerL2Sq L unTwistedFluxFourier) ^ 2 = fejerL2Sq L unTwistedFluxFourier :=
        Real.sq_sqrt (fejerL2Sq_nonneg_43a L _)
      nlinarith
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  refine hE_sub_G_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  obtain ⟨h1, h2⟩ := fejerL2Sq_unTwisted_eq_double_tsum_43a hL
  rw [h1, h2]

/-- **Pillar 1.3a (`compResonantEquiv_iff_exists_distToInt_zero`):**
`compResonantEquiv` is an equivalence relation on `DivComp` and is equivalent to exact
`ℤ + ℤ log₂ 3` resonance `∃ j : ℤ, distToInt(θ_B - θ_{B'} + j log₂ 3) = 0`. -/
theorem compResonantEquiv_iff_exists_distToInt_zero :
    Equivalence compResonantEquiv ∧
    ∀ B B' : DivComp,
      compResonantEquiv B B' ↔
        ∃ j : ℤ, distToInt (compPhaseLog2 B - compPhaseLog2 B' + (j : ℝ) * (Real.log 3 / Real.log 2)) = 0 := by
  have heq : Equivalence compResonantEquiv := by
    refine ⟨fun B => ⟨0, 0, ?_⟩, fun {B B'} ⟨a, b, h⟩ => ⟨-a, -b, ?_⟩,
      fun {B₁ B₂ B₃} ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ => ⟨a₁ + a₂, b₁ + b₂, ?_⟩⟩
    · rw [div_self (bernsteinHeight_compRep_pos_43a B).ne']; norm_num
    · have h1 := bernsteinHeight_compRep_pos_43a B
      have h2 := bernsteinHeight_compRep_pos_43a B'
      rw [zpow_neg, zpow_neg, ← mul_inv, ← h, inv_div]
    · have h1 := bernsteinHeight_compRep_pos_43a B₁
      have h2 := bernsteinHeight_compRep_pos_43a B₂
      have h3 := bernsteinHeight_compRep_pos_43a B₃
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      calc bernsteinHeight (compRep B₁) / bernsteinHeight (compRep B₃)
          = (bernsteinHeight (compRep B₁) / bernsteinHeight (compRep B₂)) *
              (bernsteinHeight (compRep B₂) / bernsteinHeight (compRep B₃)) := by field_simp [h2.ne']
        _ = ((2 : ℝ) ^ a₁ * (3 : ℝ) ^ b₁) * ((2 : ℝ) ^ a₂ * (3 : ℝ) ^ b₂) := by rw [h₁, h₂]
        _ = ((2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂) * ((3 : ℝ) ^ b₁ * (3 : ℝ) ^ b₂) := by ring
  refine ⟨heq, fun B B' => ?_⟩
  have hQ1 := bernsteinHeight_compRep_pos_43a B
  have hQ2 := bernsteinHeight_compRep_pos_43a B'
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨-b, (distToInt_eq_zero_iff_43a _).mpr ⟨a, ?_⟩⟩
    unfold compPhaseLog2
    have hlog_eq : Real.log (bernsteinHeight (compRep B)) - Real.log (bernsteinHeight (compRep B')) =
        (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 := by
      rw [← Real.log_div hQ1.ne' hQ2.ne', hab, Real.log_mul (by positivity) (by positivity),
        Real.log_zpow, Real.log_zpow]
    push_cast
    field_simp [hlog2_pos.ne']
    linarith
  · rintro ⟨j, hj⟩
    obtain ⟨a, ha⟩ := (distToInt_eq_zero_iff_43a _).mp hj
    refine ⟨a, -j, ?_⟩
    unfold compPhaseLog2 at ha
    have hlog_eq : Real.log (bernsteinHeight (compRep B) / bernsteinHeight (compRep B')) =
        Real.log ((2 : ℝ) ^ a * (3 : ℝ) ^ (-j)) := by
      rw [Real.log_div hQ1.ne' hQ2.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_zpow, Real.log_zpow]
      push_cast
      have hmul : (Real.log (bernsteinHeight (compRep B)) / Real.log 2 -
          Real.log (bernsteinHeight (compRep B')) / Real.log 2 +
          (j : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 = (a : ℝ) * Real.log 2 :=
        congrArg (· * Real.log 2) ha
      field_simp [hlog2_pos.ne'] at hmul
      linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hQ1 hQ2))
      (Set.mem_Ioi.mpr (mul_pos (zpow_pos (by norm_num) a) (zpow_pos (by norm_num) (-j)))) hlog_eq

/-- **Pillar 1.3b (`fejerEnergy_exact_collision_criterion_and_converse`):**
1. **Exact-collision convergence criterion:** If every non-equivalent pair `(B, B')` satisfies
   `lim_{|j| → ∞} |j|^{10} distToInt(θ_B - θ_{B'} + j log₂ 3) = +∞`, then
   `Tendsto fejerEnergy atTop (nhds exactCollisionEnergy)`.
2. **Converse non-vanishing mechanism for a single off-group phase `β`:** If a sequence `j : ℕ → ℤ`
   with `|j n| → ∞` satisfies `|j n|^{10} distToInt(β + j_n log₂ 3) → 0`, then for every `u > 1`,
   along `L_n = ⌊u |j_n|^{10}⌋`, `T_{L_n}(β) → 1 - u^{-1/10} > 0`. -/
theorem fejerEnergy_exact_collision_criterion_and_converse :
    ((∀ B B' : DivComp, ¬ compResonantEquiv B B' →
        Tendsto (fun j : ℤ =>
          (|j| : ℝ) ^ 10 * distToInt (compPhaseLog2 B - compPhaseLog2 B' + (j : ℝ) * (Real.log 3 / Real.log 2)))
          cofinite atTop) →
      Tendsto fejerEnergy atTop (nhds exactCollisionEnergy)) ∧
    (∀ (β : ℝ) (j : ℕ → ℤ),
      Tendsto (fun n : ℕ => (j n).natAbs) atTop atTop →
      Tendsto (fun n : ℕ =>
        (|j n| : ℝ) ^ 10 * distToInt (β + (j n : ℝ) * (Real.log 3 / Real.log 2))) atTop (nhds 0) →
      ∀ u : ℝ, 1 < u →
        0 < 1 - u ^ (-(1 : ℝ) / 10) ∧
        Tendsto (fun n : ℕ =>
          twoFreqKernel (Nat.floor (u * (|j n| : ℝ) ^ 10)) β)
          atTop (nhds (1 - u ^ (-(1 : ℝ) / 10)))) := by
  set α : ℝ := Real.log 3 / Real.log 2
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := div_pos hlog43_pos hlog2_pos
  have hM_top : Tendsto (fun L : ℕ => (fejerOrder L : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    have h1 : Tendsto (fun L : ℕ => (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    filter_upwards [eventually_ge_atTop 1024, h1.eventually (eventually_ge_atTop B)] with L hL hB
    exact le_trans hB (fejerOrder_ge_half_rpow_43a hL)
  obtain ⟨C_nc, hC_nc_pos, hnc⟩ := twoFreqKernel_basic_and_near_collision.2.2.2
  have hC_decay : Tendsto (fun L : ℕ => C_nc * (L : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 5)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).congr fun x => by congr 1; ring
    simpa using (h0.comp tendsto_natCast_atTop_atTop).const_mul C_nc
  constructor
  · -- Part 1: Forward exact-collision convergence criterion
    intro hdioph
    -- Pointwise convergence of `twoFreqKernel L (θ_B - θ_{B'})` to `if B ~ B' then 1 else 0`
    have hpt : ∀ p : DivComp × DivComp,
        Tendsto (fun L : ℕ => twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2))
          atTop (nhds (if compResonantEquiv p.1 p.2 then (1 : ℝ) else 0)) := by
      intro ⟨B, B'⟩
      set β : ℝ := compPhaseLog2 B - compPhaseLog2 B'
      by_cases heq : compResonantEquiv B B'
      · simp only [heq, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := (compResonantEquiv_iff_exists_distToInt_zero.2 B B').mp heq
        have hP1 : ∀ L : ℕ, 1 ≤ L → fejerNormalizedKernel L (β + (j₀ : ℝ) * α) = 1 := by
          intro L hL
          obtain ⟨m, hm⟩ := (distToInt_eq_zero_iff_43a _).mp hj₀
          rw [fejerNormalizedKernel_eq_norm_sq_43a hL, hm]
          have hsum : ∑ k ∈ Finset.range L, cPhase (2 * Real.pi * (k : ℝ) * (m : ℝ)) = (L : ℂ) := by
            calc ∑ k ∈ Finset.range L, cPhase (2 * Real.pi * (k : ℝ) * (m : ℝ))
                = ∑ _k ∈ Finset.range L, (1 : ℂ) := Finset.sum_congr rfl fun k _ => by
                    rw [show 2 * Real.pi * (k : ℝ) * (m : ℝ) = 2 * Real.pi * (((k : ℤ) * m : ℤ) : ℝ) by
                      push_cast; ring, cPhase_two_pi_int_43a]
              _ = (L : ℂ) := by simp
          rw [hsum]
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
          have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
          have h1 : ((1 / (L : ℝ) : ℝ) : ℂ) * (L : ℂ) = 1 := by
            push_cast; field_simp [hLc]
          rw [h1, norm_one, one_pow]
        have hlo : Tendsto (fun L : ℕ => 1 - (|j₀| : ℝ) / (fejerOrder L : ℝ)) atTop (nhds 1) := by
          have h0 : Tendsto (fun L : ℕ => (|j₀| : ℝ) / (fejerOrder L : ℝ)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop hM_top
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
          rwa [sub_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo
          twoFreqKernel_basic_and_near_collision.2.2.1 ?_ (Eventually.of_forall fun L =>
            (twoFreqKernel_basic_and_near_collision.2.1 L β).2)
        filter_upwards [eventually_ge_atTop 1, hM_top.eventually (eventually_gt_atTop (|j₀| : ℝ))] with L hL hMgt
        have hj₀_mem : j₀ ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ) := by
          rw [Finset.mem_Ioo]
          have hlt : |j₀| < (fejerOrder L : ℤ) := by exact_mod_cast hMgt
          have habs := abs_lt.mp hlt
          omega
        unfold twoFreqKernel
        have hle := Finset.single_le_sum (s := Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ))
          (f := fun j : ℤ =>
            (1 - (|j| : ℝ) / (fejerOrder L : ℝ)) * fejerNormalizedKernel L (β + (j : ℝ) * α))
          (fun j hj => by
            rw [Finset.mem_Ioo] at hj
            have hMpos : (0 : ℝ) < (fejerOrder L : ℝ) := by
              exact_mod_cast (show 0 < fejerOrder L by have := fejerOrder_ge_one_43a L; omega)
            have habs : (|j| : ℝ) ≤ (fejerOrder L : ℝ) := by
              exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (fejerOrder L : ℤ))
            exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
              (fejerNormalizedKernel_nonneg_43a L _))
          hj₀_mem
        rwa [hP1 L hL, mul_one] at hle
      · simp only [heq, ↓reduceIte]
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hno0 : ∀ j : ℤ, 0 < distToInt (β + (j : ℝ) * α) := fun j =>
          lt_of_le_of_ne (distToInt_nonneg _) fun h0 =>
            heq ((compResonantEquiv_iff_exists_distToInt_zero.2 B B').mpr ⟨j, h0.symm⟩)
        set A : ℝ := Real.sqrt (1 / (2 * ε)) + 1
        have hA_pos : 0 < A := by positivity
        have hA_sq : 1 / (4 * A ^ 2) < ε / 2 := by
          have h1 : 1 / (2 * ε) < A ^ 2 := by
            have hs : Real.sqrt (1 / (2 * ε)) < A := by dsimp [A]; linarith
            have h2 := pow_lt_pow_left₀ hs (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
            rwa [Real.sq_sqrt (by positivity)] at h2
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have h2 : 1 < 2 * ε * A ^ 2 := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h1; linarith
          linarith
        -- Cofinite growth gives finite exception set `S_exc`
        have hev_cof : Set.Finite {j : ℤ | ¬ (A ≤ (|j| : ℝ) ^ 10 * distToInt (β + (j : ℝ) * α))} :=
          Filter.eventually_cofinite.mp ((hdioph B B' heq).eventually (eventually_ge_atTop A))
        set S_exc : Finset ℤ := hev_cof.toFinset
        set J : ℕ := S_exc.sup (fun j => j.natAbs) + 1
        have hfar : ∀ j : ℤ, (J : ℤ) ≤ |j| → A ≤ (|j| : ℝ) ^ 10 * distToInt (β + (j : ℝ) * α) := by
          intro j hj
          by_contra hnot
          have hmem : j ∈ S_exc := hev_cof.mem_toFinset.mpr hnot
          have hle : j.natAbs ≤ S_exc.sup (fun k => k.natAbs) := Finset.le_sup (f := fun k => k.natAbs) hmem
          have hnat : |j| = (j.natAbs : ℤ) := Int.abs_eq_natAbs j
          omega
        -- Positive minimum on `Icc (-J) J`
        set Bfin : Finset ℤ := Finset.Icc (-(J : ℤ)) (J : ℤ)
        have hBfin_ne : Bfin.Nonempty := ⟨0, by simp [Bfin]⟩
        obtain ⟨j_min, hj_min_mem, hj_min_le⟩ :=
          Finset.exists_min_image Bfin (fun j => distToInt (β + (j : ℝ) * α)) hBfin_ne
        set d_min : ℝ := distToInt (β + (j_min : ℝ) * α)
        have hd_min_pos : 0 < d_min := hno0 j_min
        obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hC_decay) (ε / 2) (by linarith)
        set L₂ : ℕ := Nat.ceil (A / d_min) + 1
        refine ⟨max (max L₁ L₂) 1, fun L hL => ?_⟩
        have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        obtain ⟨j_L, hj_L_mem, _, hdiff_le, hpow_le⟩ := hnc L hL1 β
        have hC_lt : C_nc * (L : ℝ) ^ (-(1 : ℝ) / 5) < ε / 2 := by
          have h := hL₁ L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        have hLd_ge : A ≤ (L : ℝ) * distToInt (β + (j_L : ℝ) * α) := by
          by_cases hsmall : |j_L| < (J : ℤ)
          · have hmem : j_L ∈ Bfin := by
              rw [Finset.mem_Icc]; have := abs_lt.mp hsmall; omega
            have hd_ge : d_min ≤ distToInt (β + (j_L : ℝ) * α) := hj_min_le j_L hmem
            have hL_ge : A / d_min ≤ (L : ℝ) := by
              have h1 : (L₂ : ℝ) ≤ (L : ℝ) := by
                exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
              have h2 : A / d_min ≤ (Nat.ceil (A / d_min) : ℝ) := Nat.le_ceil _
              dsimp [L₂] at h1; push_cast at h1; linarith
            calc A = (A / d_min) * d_min := by field_simp [hd_min_pos.ne']
              _ ≤ (L : ℝ) * distToInt (β + (j_L : ℝ) * α) :=
                mul_le_mul hL_ge hd_ge hd_min_pos.le hLpos.le
          · push Not at hsmall
            have hM_le := fejerOrder_le_rpow_43a hL1
            have hj_ltM : (|j_L| : ℝ) ≤ (fejerOrder L : ℝ) := by
              rw [Finset.mem_Ioo] at hj_L_mem
              exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j_L| ≤ (fejerOrder L : ℤ))
            have hj10_leL : (|j_L| : ℝ) ^ 10 ≤ (L : ℝ) := by
              calc (|j_L| : ℝ) ^ 10 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 :=
                    pow_le_pow_left₀ (by positivity) (hj_ltM.trans hM_le) 10
                _ = (L : ℝ) := by
                    rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hLpos.le]; norm_num
            calc A ≤ (|j_L| : ℝ) ^ 10 * distToInt (β + (j_L : ℝ) * α) := hfar j_L hsmall
              _ ≤ (L : ℝ) * distToInt (β + (j_L : ℝ) * α) :=
                mul_le_mul_of_nonneg_right hj10_leL (distToInt_nonneg _)
        have hP_le : fejerNormalizedKernel L (β + (j_L : ℝ) * α) ≤ 1 / (4 * A ^ 2) := by
          have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL1 (hno0 j_L)
          have hsq : A ^ 2 ≤ ((L : ℝ) * distToInt (β + (j_L : ℝ) * α)) ^ 2 :=
            pow_le_pow_left₀ hA_pos.le hLd_ge 2
          calc fejerNormalizedKernel L (β + (j_L : ℝ) * α)
              ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt (β + (j_L : ℝ) * α) ^ 2) := hP
            _ = 1 / (4 * ((L : ℝ) * distToInt (β + (j_L : ℝ) * α)) ^ 2) := by ring
            _ ≤ 1 / (4 * A ^ 2) :=
                one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by norm_num))
        have hfac_le1 : 1 - (|j_L| : ℝ) / (fejerOrder L : ℝ) ≤ 1 := by
          have : 0 ≤ (|j_L| : ℝ) / (fejerOrder L : ℝ) := by positivity
          linarith
        have hmain_le : (1 - (|j_L| : ℝ) / (fejerOrder L : ℝ)) *
            fejerNormalizedKernel L (β + (j_L : ℝ) * α) ≤ 1 / (4 * A ^ 2) := by
          calc (1 - (|j_L| : ℝ) / (fejerOrder L : ℝ)) * fejerNormalizedKernel L (β + (j_L : ℝ) * α)
              ≤ 1 * fejerNormalizedKernel L (β + (j_L : ℝ) * α) :=
                mul_le_mul_of_nonneg_right hfac_le1 (fejerNormalizedKernel_nonneg_43a L _)
            _ = fejerNormalizedKernel L (β + (j_L : ℝ) * α) := one_mul _
            _ ≤ 1 / (4 * A ^ 2) := hP_le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (twoFreqKernel_basic_and_near_collision.2.1 L β).1]
        linarith
    -- Dominated convergence on `DivComp × DivComp`!
    have hprod_F : Summable (fun p : DivComp × DivComp => divFlux p.1 * divFlux p.2) :=
      divFlux_summable_and_tsum_eq.1.mul_of_nonneg divFlux_summable_and_tsum_eq.1
        (fun B => (divFlux_pos B).le) (fun B => (divFlux_pos B).le)
    have hdouble_lim : Tendsto (fun L : ℕ =>
        ∑' p : DivComp × DivComp,
          divFlux p.1 * divFlux p.2 * twoFreqKernel L (compPhaseLog2 p.1 - compPhaseLog2 p.2))
        atTop (nhds exactCollisionEnergy) := by
      -- Bound eventually by `2 * divFlux p.1 * divFlux p.2`
      obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp twoFreqKernel_basic_and_near_collision.2.2.1) 1 one_pos
      have hshift : Tendsto (fun k : ℕ =>
          ∑' p : DivComp × DivComp,
            divFlux p.1 * divFlux p.2 * twoFreqKernel (k + L₀) (compPhaseLog2 p.1 - compPhaseLog2 p.2))
          atTop (nhds exactCollisionEnergy) := by
        unfold exactCollisionEnergy
        refine tendsto_tsum_of_dominated_convergence (hprod_F.mul_left 2) (fun p => ?_) ?_
        · have h := (hpt p).const_mul (divFlux p.1 * divFlux p.2)
          have h1 : Tendsto (fun k : ℕ => divFlux p.1 * divFlux p.2 *
              twoFreqKernel (k + L₀) (compPhaseLog2 p.1 - compPhaseLog2 p.2))
              atTop (nhds (divFlux p.1 * divFlux p.2 * (if compResonantEquiv p.1 p.2 then 1 else 0))) :=
            h.comp (tendsto_add_atTop_nat L₀)
          refine h1.congr' (Eventually.of_forall fun _ => rfl) |> fun h2 => ?_
          simpa only [mul_ite, mul_one, mul_zero] using h2
        · refine Eventually.of_forall fun k p => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
            (twoFreqKernel_basic_and_near_collision.2.1 (k + L₀) _).1)]
          have hT0_le : twoFreqKernel (k + L₀) 0 ≤ 2 := by
            have h := hL₀ (k + L₀) (by omega)
            rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
          calc divFlux p.1 * divFlux p.2 * twoFreqKernel (k + L₀) (compPhaseLog2 p.1 - compPhaseLog2 p.2)
              ≤ divFlux p.1 * divFlux p.2 * twoFreqKernel (k + L₀) 0 :=
                mul_le_mul_of_nonneg_left (twoFreqKernel_basic_and_near_collision.2.1 (k + L₀) _).2
                  (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
            _ ≤ divFlux p.1 * divFlux p.2 * 2 :=
                mul_le_mul_of_nonneg_left hT0_le (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
            _ = 2 * (divFlux p.1 * divFlux p.2) := by ring
      exact (tendsto_add_atTop_iff_nat L₀).mp hshift
    have hiter_lim : Tendsto (fun L : ℕ =>
        ∑' B : DivComp, ∑' B' : DivComp,
          divFlux B * divFlux B' * twoFreqKernel L (compPhaseLog2 B - compPhaseLog2 B'))
        atTop (nhds exactCollisionEnergy) := by
      refine hdouble_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      exact (fejerL2Sq_unTwisted_eq_double_tsum_43a hL).2
    simpa using fejerEnergy_exact_twoFreq_expansion.add hiter_lim
  · -- Part 2: Converse mechanism for a single off-group phase `β`
    intro β j hj_top hj_zero u hu
    have hu_pos : 0 < u := by linarith
    have hu_rpow_lt : u ^ (-(1 : ℝ) / 10) < 1 := by
      have : u ^ (-(1 : ℝ) / 10) < u ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hu (by norm_num)
      simpa using this
    refine ⟨by linarith, ?_⟩
    let L : ℕ → ℕ := fun n => Nat.floor (u * (|j n| : ℝ) ^ 10)
    have hj_real_top : Tendsto (fun n : ℕ => (|j n| : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => ((j n).natAbs : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hj_top
      exact h1.congr fun n => by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hL_top : Tendsto L atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro K
      have hu10_top : Tendsto (fun n : ℕ => u * (|j n| : ℝ) ^ 10) atTop atTop :=
        (Filter.tendsto_pow_atTop (by decide : 10 ≠ 0) |>.comp hj_real_top).const_mul_atTop hu_pos
      filter_upwards [hu10_top.eventually (eventually_ge_atTop ((K : ℝ) + 1))] with n hn
      exact Nat.le_floor (by linarith)
    -- `M(L n) / |j n| → u^{1/10}`
    have hM_ratio : Tendsto (fun n : ℕ => (|j n| : ℝ) / (fejerOrder (L n) : ℝ))
        atTop (nhds (u ^ (-(1 : ℝ) / 10))) := by
      -- First show `(L n : ℝ) / (u * |j n|^10) → 1`
      have hL_ratio : Tendsto (fun n : ℕ => (L n : ℝ) / (u * (|j n| : ℝ) ^ 10)) atTop (nhds 1) := by
        have hlo : Tendsto (fun n : ℕ => 1 - 1 / (u * (|j n| : ℝ) ^ 10)) atTop (nhds 1) := by
          have hu10_top : Tendsto (fun n : ℕ => u * (|j n| : ℝ) ^ 10) atTop atTop :=
            (Filter.tendsto_pow_atTop (by decide : 10 ≠ 0) |>.comp hj_real_top).const_mul_atTop hu_pos
          have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hu10_top)
          rwa [sub_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [hj_real_top.eventually (eventually_ge_atTop 1)] with n hn
          have hpos : 0 < u * (|j n| : ℝ) ^ 10 := by positivity
          have hfl : u * (|j n| : ℝ) ^ 10 - 1 < (L n : ℝ) := by
            have := Nat.lt_floor_add_one (u * (|j n| : ℝ) ^ 10); linarith
          rw [show 1 - 1 / (u * (|j n| : ℝ) ^ 10) = (u * (|j n| : ℝ) ^ 10 - 1) / (u * (|j n| : ℝ) ^ 10) by
            field_simp [hpos.ne']]
          exact div_le_div_of_nonneg_right hfl.le hpos.le
        · filter_upwards [hj_real_top.eventually (eventually_ge_atTop 1)] with n hn
          have hpos : 0 < u * (|j n| : ℝ) ^ 10 := by positivity
          rw [div_le_one hpos]
          exact Nat.floor_le hpos.le
      -- Hence `(L n : ℝ)^{1/10} / |j n| → u^{1/10}`
      have hLrpow : Tendsto (fun n : ℕ => ((L n : ℝ) ^ ((1 : ℝ) / 10)) / (|j n| : ℝ))
          atTop (nhds (u ^ ((1 : ℝ) / 10))) := by
        have h1 : Tendsto (fun n : ℕ => ((L n : ℝ) / (u * (|j n| : ℝ) ^ 10)) ^ ((1 : ℝ) / 10))
            atTop (nhds ((1 : ℝ) ^ ((1 : ℝ) / 10))) :=
          (Real.continuousAt_rpow_const 1 ((1 : ℝ) / 10) (Or.inl one_ne_zero)).tendsto.comp hL_ratio
        rw [Real.one_rpow] at h1
        have h2 := h1.const_mul (u ^ ((1 : ℝ) / 10))
        rw [mul_one] at h2
        refine h2.congr' ?_
        filter_upwards [hj_real_top.eventually (eventually_ge_atTop 1)] with n hn
        have hjpos : 0 < (|j n| : ℝ) := by linarith
        have hLnn : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
        rw [Real.div_rpow hLnn (by positivity), Real.mul_rpow hu_pos.le (by positivity),
          ← Real.rpow_natCast (|j n| : ℝ) 10, ← Real.rpow_mul hjpos.le]
        norm_num
        field_simp [(Real.rpow_pos_of_pos hu_pos _).ne', hjpos.ne']
      -- And `fejerOrder (L n) / |j n| → u^{1/10}`
      have hM_div_j : Tendsto (fun n : ℕ => (fejerOrder (L n) : ℝ) / (|j n| : ℝ))
          atTop (nhds (u ^ ((1 : ℝ) / 10))) := by
        have hlo : Tendsto (fun n : ℕ => ((L n : ℝ) ^ ((1 : ℝ) / 10)) / (|j n| : ℝ) - 1 / (|j n| : ℝ))
            atTop (nhds (u ^ ((1 : ℝ) / 10))) := by
          have h := hLrpow.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj_real_top)
          rwa [sub_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hLrpow ?_ ?_
        · filter_upwards [hj_real_top.eventually (eventually_ge_atTop 1)] with n hn
          have hjpos : 0 < (|j n| : ℝ) := by linarith
          have hfl : (L n : ℝ) ^ ((1 : ℝ) / 10) - 1 ≤ (fejerOrder (L n) : ℝ) := by
            have h1 := Nat.lt_floor_add_one ((L n : ℝ) ^ ((1 : ℝ) / 10))
            have h2 : ((Nat.floor ((L n : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (fejerOrder (L n) : ℝ) := by
              exact_mod_cast le_max_right 1 _
            linarith
          rw [← sub_div]
          exact div_le_div_of_nonneg_right hfl hjpos.le
        · filter_upwards [hL_top.eventually (eventually_ge_atTop 1),
            hj_real_top.eventually (eventually_ge_atTop 1)] with n hL1 hn
          exact div_le_div_of_nonneg_right (fejerOrder_le_rpow_43a hL1) (by linarith)
      have hinv := hM_div_j.inv₀ (Real.rpow_pos_of_pos hu_pos _).ne'
      have heq_u : (u ^ ((1 : ℝ) / 10))⁻¹ = u ^ (-(1 : ℝ) / 10) := by
        rw [← Real.rpow_neg hu_pos.le]; congr 1; ring
      rw [heq_u] at hinv
      exact hinv.congr fun n => by rw [inv_div]
    -- `P_{L n}(β + j_n α) → 1` since `L n * distToInt(β + j_n α) → 0`
    have hLd_zero : Tendsto (fun n : ℕ =>
        (L n : ℝ) * distToInt (β + (j n : ℝ) * α)) atTop (nhds 0) := by
      have hdom : Tendsto (fun n : ℕ =>
          u * ((|j n| : ℝ) ^ 10 * distToInt (β + (j n : ℝ) * α))) atTop (nhds 0) := by
        have h := hj_zero.const_mul u
        rwa [mul_zero] at h
      refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (distToInt_nonneg _)) (fun n => ?_) hdom
      have hfl : (L n : ℝ) ≤ u * (|j n| : ℝ) ^ 10 := Nat.floor_le (by positivity)
      calc (L n : ℝ) * distToInt (β + (j n : ℝ) * α)
          ≤ (u * (|j n| : ℝ) ^ 10) * distToInt (β + (j n : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hfl (distToInt_nonneg _)
        _ = u * ((|j n| : ℝ) ^ 10 * distToInt (β + (j n : ℝ) * α)) := by ring
    have hP_one : Tendsto (fun n : ℕ =>
        fejerNormalizedKernel (L n) (β + (j n : ℝ) * α)) atTop (nhds 1) := by
      have hlo : Tendsto (fun n : ℕ =>
          1 - 4 * Real.pi * ((L n : ℝ) * distToInt (β + (j n : ℝ) * α))) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hLd_zero.const_mul (4 * Real.pi))
        rwa [mul_zero, sub_zero] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hL_top.eventually (eventually_ge_atTop 1)] with n hL1
        have hLpos : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast (show 0 < L n by omega)
        set t := β + (j n : ℝ) * α
        set S_avg : ℂ := ((1 / (L n : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (L n), cPhase (2 * Real.pi * (k : ℝ) * t)
        have hdiff : ‖S_avg - 1‖ ≤ 2 * Real.pi * ((L n : ℝ) * distToInt t) := by
          have h1 : S_avg - 1 = ((1 / (L n : ℝ) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (L n), (cPhase (2 * Real.pi * (k : ℝ) * t) - 1) := by
            dsimp [S_avg]
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              mul_sub]
            have hLc : (L n : ℂ) ≠ 0 := by exact_mod_cast (show L n ≠ 0 by omega)
            congr 1; push_cast; field_simp [hLc]
          rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hsum_le : ‖∑ k ∈ Finset.range (L n), (cPhase (2 * Real.pi * (k : ℝ) * t) - 1)‖ ≤
              (L n : ℝ) * (2 * Real.pi * ((L n : ℝ) * distToInt t)) := by
            calc ‖∑ k ∈ Finset.range (L n), (cPhase (2 * Real.pi * (k : ℝ) * t) - 1)‖
                ≤ ∑ k ∈ Finset.range (L n), ‖cPhase (2 * Real.pi * ((k : ℝ) * t)) - 1‖ := by
                  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => by
                    congr 2; ring)
              _ ≤ ∑ k ∈ Finset.range (L n), 2 * Real.pi * ((L n : ℝ) * distToInt t) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hk_le : (k : ℝ) ≤ (L n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
                  have hkt : distToInt ((k : ℝ) * t) ≤ (k : ℝ) * distToInt t := by
                    have hsub := distToInt_le_abs_sub_int ((k : ℝ) * t) ((k : ℤ) * round t)
                    push_cast at hsub
                    calc distToInt ((k : ℝ) * t)
                        ≤ |(k : ℝ) * t - (k : ℝ) * (round t : ℝ)| := hsub
                      _ = |(k : ℝ) * (t - (round t : ℝ))| := by congr 1; ring
                      _ = (k : ℝ) * distToInt t := by
                          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; rfl
                  calc ‖cPhase (2 * Real.pi * ((k : ℝ) * t)) - 1‖
                      ≤ 2 * Real.pi * distToInt ((k : ℝ) * t) := norm_cPhase_two_pi_sub_one_le_43a _
                    _ ≤ 2 * Real.pi * ((k : ℝ) * distToInt t) :=
                        mul_le_mul_of_nonneg_left hkt (by positivity)
                    _ ≤ 2 * Real.pi * ((L n : ℝ) * distToInt t) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le (distToInt_nonneg _))
                          (by positivity)
              _ = (L n : ℝ) * (2 * Real.pi * ((L n : ℝ) * distToInt t)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc (1 / (L n : ℝ)) * ‖∑ k ∈ Finset.range (L n), (cPhase (2 * Real.pi * (k : ℝ) * t) - 1)‖
              ≤ (1 / (L n : ℝ)) * ((L n : ℝ) * (2 * Real.pi * ((L n : ℝ) * distToInt t))) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = 2 * Real.pi * ((L n : ℝ) * distToInt t) := by field_simp [hLpos.ne']
        rw [fejerNormalizedKernel_eq_norm_sq_43a hL1]
        change 1 - 4 * Real.pi * ((L n : ℝ) * distToInt t) ≤ ‖S_avg‖ ^ 2
        have hnorm_ge : 1 - 2 * Real.pi * ((L n : ℝ) * distToInt t) ≤ ‖S_avg‖ := by
          have hrev := norm_sub_norm_le (1 : ℂ) S_avg
          rw [norm_one, norm_sub_rev] at hrev
          linarith
        nlinarith [norm_nonneg S_avg, sq_nonneg (2 * Real.pi * ((L n : ℝ) * distToInt t))]
      · filter_upwards [hL_top.eventually (eventually_ge_atTop 1)] with n hL1
        exact fejerNormalizedKernel_le_one_43a hL1 _
    -- Combine with single-moving-near-collision approximation: eventually `j n` IS the unique minimizer!
    have hmain_lim : Tendsto (fun n : ℕ =>
        (1 - (|j n| : ℝ) / (fejerOrder (L n) : ℝ)) *
          fejerNormalizedKernel (L n) (β + (j n : ℝ) * α))
        atTop (nhds (1 - u ^ (-(1 : ℝ) / 10))) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hM_ratio).mul hP_one
      simpa using h1
    have herr_lim : Tendsto (fun n : ℕ => C_nc * (L n : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) :=
      hC_decay.comp hL_top
    have hmain_add_err : Tendsto (fun n : ℕ =>
        (1 - (|j n| : ℝ) / (fejerOrder (L n) : ℝ)) *
          fejerNormalizedKernel (L n) (β + (j n : ℝ) * α) + C_nc * (L n : ℝ) ^ (-(1 : ℝ) / 5))
        atTop (nhds (1 - u ^ (-(1 : ℝ) / 10))) := by
      have h := hmain_lim.add herr_lim
      rwa [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_lim hmain_add_err ?_ ?_
    · filter_upwards [hL_top.eventually (eventually_ge_atTop 1),
        hM_ratio.eventually (eventually_lt_nhds hu_rpow_lt)] with n hL1 hrat
      have hMpos : (0 : ℝ) < (fejerOrder (L n) : ℝ) := by
        exact_mod_cast (show 0 < fejerOrder (L n) by have := fejerOrder_ge_one_43a (L n); omega)
      have hj_ltM : |j n| < (fejerOrder (L n) : ℤ) := by
        have h1 : (|j n| : ℝ) < (fejerOrder (L n) : ℝ) := (div_lt_one hMpos).mp hrat
        exact_mod_cast h1
      have hj_mem : j n ∈ Finset.Ioo (-(fejerOrder (L n) : ℤ)) (fejerOrder (L n) : ℤ) := by
        rw [Finset.mem_Ioo]; have := abs_lt.mp hj_ltM; omega
      change (1 - (|j n| : ℝ) / (fejerOrder (L n) : ℝ)) *
          fejerNormalizedKernel (L n) (β + (j n : ℝ) * α) ≤ twoFreqKernel (L n) β
      unfold twoFreqKernel
      refine Finset.single_le_sum (s := Finset.Ioo (-(fejerOrder (L n) : ℤ)) (fejerOrder (L n) : ℤ))
        (f := fun k : ℤ => (1 - (|k| : ℝ) / (fejerOrder (L n) : ℝ)) *
          fejerNormalizedKernel (L n) (β + (k : ℝ) * α)) (fun k hk => ?_) hj_mem
      rw [Finset.mem_Ioo] at hk
      have habs : (|k| : ℝ) ≤ (fejerOrder (L n) : ℝ) := by
        exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |k| ≤ (fejerOrder (L n) : ℤ))
      exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
        (fejerNormalizedKernel_nonneg_43a (L n) _)
    · filter_upwards [hL_top.eventually (eventually_ge_atTop 1),
        hM_ratio.eventually (eventually_lt_nhds hu_rpow_lt),
        hmain_lim.eventually (eventually_gt_nhds (by linarith : (1 - u ^ (-(1 : ℝ) / 10)) / 2 < 1 - u ^ (-(1 : ℝ) / 10))),
        herr_lim.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < (1 - u ^ (-(1 : ℝ) / 10)) / 2))] with
          n hL1 hrat hmain_gt herr_lt
      have hMpos : (0 : ℝ) < (fejerOrder (L n) : ℝ) := by
        exact_mod_cast (show 0 < fejerOrder (L n) by have := fejerOrder_ge_one_43a (L n); omega)
      have hj_ltM : |j n| < (fejerOrder (L n) : ℤ) := by
        have h1 : (|j n| : ℝ) < (fejerOrder (L n) : ℝ) := (div_lt_one hMpos).mp hrat
        exact_mod_cast h1
      have hj_mem : j n ∈ Finset.Ioo (-(fejerOrder (L n) : ℤ)) (fejerOrder (L n) : ℤ) := by
        rw [Finset.mem_Ioo]; have := abs_lt.mp hj_ltM; omega
      obtain ⟨j_L, hj_L_mem, _, hdiff_le, hpow_le⟩ := hnc (L n) hL1 β
      change twoFreqKernel (L n) β ≤ (1 - (|j n| : ℝ) / (fejerOrder (L n) : ℝ)) *
          fejerNormalizedKernel (L n) (β + (j n : ℝ) * α) + C_nc * (L n : ℝ) ^ (-(1 : ℝ) / 5)
      by_cases heq_j : j_L = j n
      · subst heq_j; linarith
      · exfalso
        have hj_erase : j n ∈ (Finset.Ioo (-(fejerOrder (L n) : ℤ)) (fejerOrder (L n) : ℤ)).erase j_L :=
          Finset.mem_erase.mpr ⟨Ne.symm heq_j, hj_mem⟩
        have hle_diff : (1 - (|j n| : ℝ) / (fejerOrder (L n) : ℝ)) *
            fejerNormalizedKernel (L n) (β + (j n : ℝ) * α) ≤
            twoFreqKernel (L n) β - (1 - (|j_L| : ℝ) / (fejerOrder (L n) : ℝ)) *
              fejerNormalizedKernel (L n) (β + (j_L : ℝ) * α) := by
          unfold twoFreqKernel
          rw [← Finset.add_sum_erase _ _ hj_L_mem, add_sub_cancel_left]
          refine Finset.single_le_sum (s := (Finset.Ioo (-(fejerOrder (L n) : ℤ)) (fejerOrder (L n) : ℤ)).erase j_L)
            (f := fun k : ℤ => (1 - (|k| : ℝ) / (fejerOrder (L n) : ℝ)) *
              fejerNormalizedKernel (L n) (β + (k : ℝ) * α)) (fun k hk => ?_) hj_erase
          have hkI := (Finset.mem_erase.mp hk).2
          rw [Finset.mem_Ioo] at hkI
          have habs : (|k| : ℝ) ≤ (fejerOrder (L n) : ℝ) := by
            exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |k| ≤ (fejerOrder (L n) : ℤ))
          exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
            (fejerNormalizedKernel_nonneg_43a (L n) _)
        linarith

private lemma twoVal_of_odd_43a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private lemma twoVal_two_mul_43a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]; conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private lemma twoVal_spec_43a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_43a hm_pos, pow_succ']
      rw [Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_43a hodd]; simpa using hodd

private lemma syr_spec_43a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_43a (Nat.succ_pos (3 * x))

private lemma syrOdd_add_43a (x a b : ℕ) : syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private lemma syrOdd_succ_43a (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using syrOdd_add_43a x k 1

private lemma syrOdd_odd_43a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) : syrOdd x k % 2 = 1 := by
  induction k generalizing x with
  | zero => simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using hx
  | succ k ih => exact ih (syr_spec_43a x).2

private lemma syrOdd_step_bound_43a {x : ℕ} (hx : x % 2 = 1) :
    2 * syr x ≤ 3 * x + 1 := by
  have hsp := syr_spec_43a x
  have h1 : 2 ^ syrVal x * syr x = 3 * x + 1 := hsp.1
  have hv : 1 ≤ syrVal x := by
    by_contra h0
    have hv0 : syrVal x = 0 := by omega
    rw [hv0, pow_zero, one_mul] at h1
    have hodd : syr x % 2 = 1 := hsp.2
    omega
  have hpow : 2 ≤ 2 ^ syrVal x := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by decide) hv
  nlinarith

private lemma syrOdd_add_one_le_three_halves_pow_43a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    ((syrOdd x k : ℝ) + 1) ≤ ((3 : ℝ) / 2) ^ k * ((x : ℝ) + 1) := by
  induction k with
  | zero =>
    have h0 : syrOdd x 0 = x := by
      simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
    rw [h0, pow_zero, one_mul]
  | succ k ih =>
    have hsucc : syrOdd x (k + 1) = syr (syrOdd x k) := syrOdd_succ_43a x k
    have hodd_k : syrOdd x k % 2 = 1 := syrOdd_odd_43a hx k
    have hstep : 2 * syr (syrOdd x k) ≤ 3 * syrOdd x k + 1 := syrOdd_step_bound_43a hodd_k
    have hstepR : ((syrOdd x (k + 1) : ℝ) + 1) ≤ ((3 : ℝ) / 2) * ((syrOdd x k : ℝ) + 1) := by
      rw [hsucc]
      have hR : 2 * (syr (syrOdd x k) : ℝ) ≤ 3 * (syrOdd x k : ℝ) + 1 := by exact_mod_cast hstep
      linarith
    calc ((syrOdd x (k + 1) : ℝ) + 1)
        ≤ ((3 : ℝ) / 2) * ((syrOdd x k : ℝ) + 1) := hstepR
      _ ≤ ((3 : ℝ) / 2) * (((3 : ℝ) / 2) ^ k * ((x : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((3 : ℝ) / 2) ^ (k + 1) * ((x : ℝ) + 1) := by rw [pow_succ']; ring

private lemma compAmplitude_sub_divFlux_le_eps_43a (B : DivComp) {r : ℕ} (_hr : inDivComp B r)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℤ,
      ‖compAmplitude B r (omegaPhase ℓ) - (divFlux B : ℂ)‖ ≤ η + C * ‖1 - omegaPhase ℓ‖ := by
  have hs := compAmplitude_abs_summable B r (w := 1) (by simp)
  have h1_eq : compAmplitude B r 1 = (divFlux B : ℂ) := (compAmplitude_one_eq_divFlux B r).1
  let maj : ℕ → ℝ := fun m =>
    ∑ z ∈ Finset.range (3 ^ (m + 1)), if inDivComp B z then |locSource m z * rDiscInf z| else 0
  have hmaj_nn : ∀ m : ℕ, 0 ≤ maj m := fun m =>
    Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
  have hmaj_summ : Summable maj := by
    refine hs.1.congr fun m => Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · rw [norm_mul, one_zpow, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · simp
  -- Pick `N` so that tail `∑'_{k} maj (k + N) < η / 2`
  have htail_lim : Tendsto (fun N : ℕ => ∑' k : ℕ, maj (k + N)) atTop (nhds 0) := by
    have h1 := hmaj_summ.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑' m : ℕ, maj m) - ∑ m ∈ Finset.range N, maj m) atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := ∑' m : ℕ, maj m)).sub h1
      rwa [sub_self] at h
    refine h2.congr fun N => ?_
    linarith [hmaj_summ.sum_add_tsum_nat_add N]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (η / 2) (by linarith)
  have htail_lt : (∑' k : ℕ, maj (k + N)) < η / 2 := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => hmaj_nn (k + N))] at h
  -- Lipschitz bound on finite head `m < N`
  let C : ℝ := ∑ m ∈ Finset.range N, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if inDivComp B z then |locSource m z * rDiscInf z| * ((((m + 1 : ℤ) - compPhase r z).natAbs : ℕ) : ℝ) else 0
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  refine ⟨C, hC_nn, fun ℓ => ?_⟩
  have hzw : ∀ (w : ℂ) (k : ℤ), ‖w‖ = 1 → ‖w ^ k - 1‖ ≤ (k.natAbs : ℝ) * ‖1 - w‖ := by
    intro w k hw
    have hnat : ∀ n : ℕ, ‖w ^ n - 1‖ ≤ (n : ℝ) * ‖1 - w‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hsplit : w ^ (n + 1) - 1 = w * (w ^ n - 1) - (1 - w) := by ring
        rw [hsplit]
        calc ‖w * (w ^ n - 1) - (1 - w)‖
            ≤ ‖w * (w ^ n - 1)‖ + ‖1 - w‖ := norm_sub_le _ _
          _ = ‖w ^ n - 1‖ + ‖1 - w‖ := by rw [norm_mul, hw, one_mul]
          _ ≤ (n : ℝ) * ‖1 - w‖ + ‖1 - w‖ := by linarith
          _ = ((n + 1 : ℕ) : ℝ) * ‖1 - w‖ := by push_cast; ring
    rcases Int.natAbs_eq k with hk | hk
    · have h1 : w ^ k = w ^ k.natAbs := by conv_lhs => rw [hk]; rw [zpow_natCast]
      rw [h1]
      exact hnat k.natAbs
    · have h1 : w ^ k = (w ^ k.natAbs)⁻¹ := by conv_lhs => rw [hk]; rw [zpow_neg, zpow_natCast]
      have hne : w ^ k.natAbs ≠ 0 := by
        intro h0; have := congrArg norm h0; rw [norm_pow, hw, one_pow, norm_zero] at this; norm_num at this
      have hinv : (w ^ k.natAbs)⁻¹ - 1 = -(w ^ k.natAbs)⁻¹ * (w ^ k.natAbs - 1) := by
        field_simp [hne]; ring
      rw [h1, hinv, norm_mul, norm_neg, norm_inv, norm_pow, hw, one_pow, inv_one, one_mul]
      exact hnat k.natAbs
  rw [← h1_eq]
  have hs_om_c : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z then
        ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
      else 0) :=
    Summable.of_norm ((compAmplitude_abs_summable B r (omegaPhase_norm ℓ)).1.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun m => norm_sum_le _ _))
  have hs_1_c : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z then
        ((locSource m z * rDiscInf z : ℝ) : ℂ) * (1 : ℂ) ^ ((m + 1 : ℤ) - compPhase r z)
      else 0) :=
    Summable.of_norm (hs.1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => norm_sum_le _ _))
  let diffTerm : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if inDivComp B z then
      ((locSource m z * rDiscInf z : ℝ) : ℂ) * ((omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z) - 1)
    else 0
  have hdiff_eq : compAmplitude B r (omegaPhase ℓ) - compAmplitude B r 1 = ∑' m : ℕ, diffTerm m := by
    unfold compAmplitude
    rw [← hs_om_c.tsum_sub hs_1_c]
    refine tsum_congr fun m => ?_
    dsimp [diffTerm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp [mul_sub]
  have hdiff_norm_le : ∀ m : ℕ, ‖diffTerm m‖ ≤ 2 * maj m := fun m => by
    dsimp [diffTerm, maj]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z) - 1‖ ≤ 2 := by
        calc ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z) - 1‖
            ≤ ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_zpow, omegaPhase_norm, one_zpow, norm_one]
          _ = 2 := by norm_num
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (mul_comm _ 2)
    · simp
  have hdiff_summ : Summable (fun m : ℕ => ‖diffTerm m‖) :=
    (hmaj_summ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_norm_le
  rw [hdiff_eq, ← (Summable.of_norm hdiff_summ).sum_add_tsum_nat_add N]
  refine (norm_add_le _ _).trans ?_
  have hhead : ‖∑ m ∈ Finset.range N, diffTerm m‖ ≤ C * ‖1 - omegaPhase ℓ‖ := by
    dsimp [C, diffTerm]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hzw (omegaPhase ℓ) ((m + 1 : ℤ) - compPhase r z) (omegaPhase_norm ℓ)) (abs_nonneg _)
    · simp
  have htail_norm : ‖∑' k : ℕ, diffTerm (k + N)‖ ≤ η := by
    have hshift_summ : Summable (fun k : ℕ => ‖diffTerm (k + N)‖) :=
      (summable_nat_add_iff N).mpr hdiff_summ
    have hmaj_shift : Summable (fun k : ℕ => 2 * maj (k + N)) :=
      ((summable_nat_add_iff N).mpr hmaj_summ).mul_left 2
    have h1 := (norm_tsum_le_tsum_norm hshift_summ).trans
      (hshift_summ.tsum_le_tsum (fun k => hdiff_norm_le (k + N)) hmaj_shift)
    rw [tsum_mul_left] at h1
    linarith
  linarith

private lemma rawDiagonal_summable_43a (L : ℕ) :
    Summable (fun x : ℕ => fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x)) := by
  unfold fejerL2Sq
  refine summable_sum fun ℓ hℓ => ?_
  have hs := (twisted_mellin_telescoping_and_conservation_law.1 ℓ).2.2.1
  have hsq : Summable (fun x : ℕ => ‖twistedDefectTerm ℓ x‖ ^ 2) := by
    have hbdd : ∀ x : ℕ, ‖twistedDefectTerm ℓ x‖ ≤ ∑' y : ℕ, ‖twistedDefectTerm ℓ y‖ := fun x =>
      hs.le_tsum x fun _ _ => norm_nonneg _
    refine (hs.mul_left (∑' y : ℕ, ‖twistedDefectTerm ℓ y‖)).of_nonneg_of_le (fun _ => sq_nonneg _) fun x => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _)
  exact hsq.mul_left (fejerWeight L ℓ)

private lemma fejerL2Sq_twistedLoss_band_43a {a b : ℝ} (ha : (9 : ℝ) / 10 < a) (hab : a < b)
    (hb : b < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x : ℕ, x % 2 = 1 →
      (L : ℝ) ^ a ≤ (x : ℝ) → (x : ℝ) ≤ (L : ℝ) ^ b →
        2 - δ ≤ fejerL2Sq L (fun ℓ => twistedLoss ℓ x) := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
    set c0 : ℝ := Real.log (4 / 3) / Real.log 2
    have hc0_pos : 0 < c0 := div_pos hlog43_pos hlog2_pos
    set α : ℝ := Real.log 3 / Real.log 2
    obtain ⟨C_nc, hC_nc_pos, hnc⟩ := twoFreqKernel_basic_and_near_collision.2.2.2
    -- Exact identity: `fejerL2Sq L (twistedLoss · x) = (1 + r^2) T_L(0) - 2 r T_L(β_x)`
    have hL2_eq : ∀ L : ℕ, 1 ≤ L → ∀ x : ℕ, 1 ≤ x →
        fejerL2Sq L (fun ℓ => twistedLoss ℓ x) =
          (1 + (3 * (x : ℝ) / (3 * (x : ℝ) + 1)) ^ 2) * twoFreqKernel L 0 -
            2 * (3 * (x : ℝ) / (3 * (x : ℝ) + 1)) *
              twoFreqKernel L (Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log 2) := by
      intro L hL x hx
      set r : ℝ := 3 * (x : ℝ) / (3 * (x : ℝ) + 1)
      set βx : ℝ := Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log 2
      have hnorm_sq : ∀ ℓ : ℤ, ‖twistedLoss ℓ x‖ ^ 2 =
          (1 + r ^ 2) - 2 * r * Real.cos (2 * Real.pi * (ℓ : ℝ) * βx) := by
        intro ℓ
        have harg : dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))) = 2 * Real.pi * (ℓ : ℝ) * βx := by
          unfold dyadicFreq; dsimp [βx]; field_simp [hlog2_pos.ne']
        unfold twistedLoss
        rw [harg, ← Complex.normSq_eq_norm_sq]
        change Complex.normSq (1 - (r : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * βx)) = _
        rw [cPhase_eq_cos_add_sin_I_43a, Complex.normSq_apply]
        have hre : (1 - (r : ℂ) * ((Real.cos (2 * Real.pi * (ℓ : ℝ) * βx) : ℂ) +
            (Real.sin (2 * Real.pi * (ℓ : ℝ) * βx) : ℂ) * Complex.I)).re =
            1 - r * Real.cos (2 * Real.pi * (ℓ : ℝ) * βx) := by
          rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; ring
        have him : (1 - (r : ℂ) * ((Real.cos (2 * Real.pi * (ℓ : ℝ) * βx) : ℂ) +
            (Real.sin (2 * Real.pi * (ℓ : ℝ) * βx) : ℂ) * Complex.I)).im =
            -(r * Real.sin (2 * Real.pi * (ℓ : ℝ) * βx)) := by
          rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; ring
        rw [hre, him]
        have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (ℓ : ℝ) * βx)
        nlinarith
      unfold fejerL2Sq
      simp_rw [hnorm_sq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hT0 := twoFreqKernel_zero_eq_weightSum_43a hL
      have hcos : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            fejerWeight L ℓ * (2 * r * Real.cos (2 * Real.pi * (ℓ : ℝ) * βx)) =
          2 * r * twoFreqKernel L βx := by
        have hdual := congrArg Complex.re (twoFreqKernel_duality_43a hL βx)
        rw [Complex.ofReal_re, Complex.re_sum] at hdual
        rw [hdual, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hre : ((fejerWeight L ℓ : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * βx)).re =
            fejerWeight L ℓ * Real.cos (2 * Real.pi * (ℓ : ℝ) * βx) := by
          rw [cPhase_eq_cos_add_sin_I_43a, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]; ring
        rw [hre]; ring
      unfold fejerWeightSum at hT0
      rw [hcos, ← hT0]; ring
    -- Asymptotic vanishing of `1 / L^a`, `L^{2(b - 1)}`, `L^{-1/5}`, `L^{9/10 - a}`
    have h1 : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(a))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < a)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(1 - b))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - b)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun L : ℕ => (L : ℝ) ^ (-(a - 9 / 10))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < a - 9 / 10)).comp tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun L : ℕ => (C_nc + 1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 5)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).congr fun x => by congr 1; ring
      have h := (h0.comp tendsto_natCast_atTop_atTop).const_mul (C_nc + 1 / c0 ^ 2)
      rwa [mul_zero] at h
    have hev : ∀ᶠ L : ℕ in atTop,
        1 ≤ L ∧
        (L : ℝ) ^ (-a) < min (δ / 8) (1 / 4) ∧
        (L : ℝ) ^ (-(1 - b)) < min (Real.sqrt (δ / 16) / (4 * Real.log 2)) 1 ∧
        (L : ℝ) ^ (-(a - 9 / 10)) < c0 * Real.log 2 ∧
        (C_nc + 1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) < δ / 8 := by
      filter_upwards [eventually_ge_atTop 2,
        h1.eventually (eventually_lt_nhds (by positivity : 0 < min (δ / 8) (1 / 4))),
        h2.eventually (eventually_lt_nhds (by positivity : 0 < min (Real.sqrt (δ / 16) / (4 * Real.log 2)) 1)),
        h3.eventually (eventually_lt_nhds (by positivity : 0 < c0 * Real.log 2)),
        h4.eventually (eventually_lt_nhds (by linarith : 0 < δ / 8))] with L hL2 h1L h2L h3L h4L
      exact ⟨by omega, h1L, h2L, h3L, h4L⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨L₀, hL₀⟩ := hev
    refine ⟨L₀, fun L hL x hx hxa hxb => ?_⟩
    obtain ⟨hL1, h1L, h2L, h3L, h4L⟩ := hL₀ L hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hx1 : 1 ≤ x := by omega
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    rw [hL2_eq L hL1 x hx1]
    set r : ℝ := 3 * (x : ℝ) / (3 * (x : ℝ) + 1)
    set βx : ℝ := Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log 2
    -- Bounds on `βx`: `1 / (4 * log 2 * x) ≤ βx ≤ 1 / (3 * log 2 * x) < 1/2`
    have hβx_le : βx ≤ 1 / (3 * Real.log 2 * (x : ℝ)) := by
      dsimp [βx]
      have hlog : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (x : ℝ)))]
      calc Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log 2
          ≤ (1 / (3 * (x : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2_pos.le
        _ = 1 / (3 * Real.log 2 * (x : ℝ)) := by ring
    have hβx_ge : 1 / (4 * Real.log 2 * (x : ℝ)) ≤ βx := by
      dsimp [βx]
      have hlog : 1 / (4 * (x : ℝ)) ≤ Real.log (1 + 1 / (3 * (x : ℝ))) := by
        have h1 : 1 / (3 * (x : ℝ) + 1) ≤ Real.log (1 + 1 / (3 * (x : ℝ))) := by
          have hu : (0 : ℝ) < 1 - 1 / (3 * (x : ℝ) + 1) := by
            rw [sub_pos, div_lt_one (by positivity)]; linarith
          have heq : (1 - 1 / (3 * (x : ℝ) + 1))⁻¹ = 1 + 1 / (3 * (x : ℝ)) := by
            field_simp [hxpos.ne', (show 3 * (x : ℝ) + 1 ≠ 0 by positivity)]; ring
          have hle := Real.log_le_sub_one_of_pos hu
          have hlog_inv : Real.log (1 + 1 / (3 * (x : ℝ))) = -Real.log (1 - 1 / (3 * (x : ℝ) + 1)) := by
            rw [← heq, Real.log_inv]
          linarith
        have hx1r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
        have h2 : 1 / (4 * (x : ℝ)) ≤ 1 / (3 * (x : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h2.trans h1
      calc 1 / (4 * Real.log 2 * (x : ℝ))
          = (1 / (4 * (x : ℝ))) / Real.log 2 := by ring
        _ ≤ Real.log (1 + 1 / (3 * (x : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right hlog hlog2_pos.le
    have hβx_pos : 0 < βx := lt_of_lt_of_le (by positivity) hβx_ge
    have hβx_half : βx ≤ 1 / 2 := by
      have h1 : (x : ℝ)⁻¹ ≤ (L : ℝ) ^ (-a) := by
        rw [Real.rpow_neg hLpos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hLpos a) hxa
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        have h := Real.log_two_gt_d9; linarith
      have h2 : 1 / (3 * Real.log 2 * (x : ℝ)) ≤ (2 / 3) * (L : ℝ) ^ (-a) := by
        calc 1 / (3 * Real.log 2 * (x : ℝ))
            = (1 / (3 * Real.log 2)) * (x : ℝ)⁻¹ := by ring
          _ ≤ (1 / (3 * (1 / 2))) * (L : ℝ) ^ (-a) := by
              refine mul_le_mul ?_ h1 (by positivity) (by positivity)
              exact one_div_le_one_div_of_le (by positivity) (by linarith)
          _ = (2 / 3) * (L : ℝ) ^ (-a) := by ring
      linarith [lt_of_lt_of_le h1L (min_le_right _ _)]
    have hdist_βx : distToInt βx = βx := by
      have hround : round βx = 0 := by
        rw [round_eq]
        have h1 : βx + 1 / 2 ≤ 1 := by linarith
        by_cases hlt : βx + 1 / 2 < 1
        · exact Int.floor_eq_zero_iff.mpr ⟨by linarith, hlt⟩
        · exfalso
          have h1' : (x : ℝ)⁻¹ ≤ (L : ℝ) ^ (-a) := by
            rw [Real.rpow_neg hLpos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hLpos a) hxa
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have h2 : 1 / (3 * Real.log 2 * (x : ℝ)) ≤ (2 / 3) * (L : ℝ) ^ (-a) := by
            calc 1 / (3 * Real.log 2 * (x : ℝ)) = (1 / (3 * Real.log 2)) * (x : ℝ)⁻¹ := by ring
              _ ≤ (1 / (3 * (1 / 2))) * (L : ℝ) ^ (-a) := mul_le_mul
                  (one_div_le_one_div_of_le (by positivity) (by linarith)) h1' (by positivity) (by positivity)
              _ = (2 / 3) * (L : ℝ) ^ (-a) := by ring
          linarith [lt_of_lt_of_le h1L (min_le_right _ _)]
      unfold distToInt; rw [hround, Int.cast_zero, sub_zero, abs_of_pos hβx_pos]
    -- Show `T_L(βx) ≤ δ / 4`!
    have hT_βx_le : twoFreqKernel L βx ≤ δ / 4 := by
      -- Every `j ≠ 0` in `Ioo (-M) M` has `distToInt(βx + j α) ≥ c0 / (2 M^9) > βx`!
      set M := fejerOrder L
      have hM1 : 1 ≤ M := fejerOrder_ge_one_43a L
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hM9_le : (M : ℝ) ^ 9 ≤ (L : ℝ) ^ ((9 : ℝ) / 10) := by
        calc (M : ℝ) ^ 9 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 9 := pow_le_pow_left₀ hMpos.le (fejerOrder_le_rpow_43a hL1) 9
          _ = (L : ℝ) ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hLpos.le]; norm_num
      have hβx_lt_sep : βx < c0 / (2 * (M : ℝ) ^ 9) := by
        have hx_inv : (x : ℝ)⁻¹ ≤ (L : ℝ) ^ (-a) := by
          rw [Real.rpow_neg hLpos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hLpos a) hxa
        have hstep1 : βx ≤ (1 / (3 * Real.log 2)) * (L : ℝ) ^ (-a) := by
          calc βx ≤ 1 / (3 * Real.log 2 * (x : ℝ)) := hβx_le
            _ = (1 / (3 * Real.log 2)) * (x : ℝ)⁻¹ := by ring
            _ ≤ (1 / (3 * Real.log 2)) * (L : ℝ) ^ (-a) := mul_le_mul_of_nonneg_left hx_inv (by positivity)
        have hstep2 : (L : ℝ) ^ (-a) * (L : ℝ) ^ ((9 : ℝ) / 10) = (L : ℝ) ^ (-(a - 9 / 10)) := by
          rw [← Real.rpow_add hLpos]; congr 1; ring
        have hstep3 : (1 / (3 * Real.log 2)) * (L : ℝ) ^ (-a) * (2 * (M : ℝ) ^ 9) < c0 := by
          calc (1 / (3 * Real.log 2)) * (L : ℝ) ^ (-a) * (2 * (M : ℝ) ^ 9)
              ≤ (1 / (3 * Real.log 2)) * (L : ℝ) ^ (-a) * (2 * (L : ℝ) ^ ((9 : ℝ) / 10)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM9_le (by norm_num)) (by positivity)
            _ = (2 / (3 * Real.log 2)) * ((L : ℝ) ^ (-a) * (L : ℝ) ^ ((9 : ℝ) / 10)) := by ring
            _ = (2 / (3 * Real.log 2)) * (L : ℝ) ^ (-(a - 9 / 10)) := by rw [hstep2]
            _ < (2 / (3 * Real.log 2)) * (c0 * Real.log 2) :=
                mul_lt_mul_of_pos_left h3L (by positivity)
            _ = (2 / 3) * c0 := by field_simp [hlog2_pos.ne']
            _ < c0 := by linarith
        rw [lt_div_iff₀ (by positivity)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hstep1 (by positivity)) hstep3
      -- Bound `P_L(βx) ≤ δ / 16`
      have hP_βx : fejerNormalizedKernel L βx ≤ δ / 16 := by
        have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL1 (by rwa [hdist_βx])
        rw [hdist_βx] at hP
        have hLβ_ge : 1 / (4 * Real.log 2 * (L : ℝ) ^ (-(1 - b))) ≤ (L : ℝ) * βx := by
          have hxb_inv : (L : ℝ) ^ (-b) ≤ (x : ℝ)⁻¹ := by
            rw [Real.rpow_neg hLpos.le]; exact inv_anti₀ hxpos hxb
          have h1 : (L : ℝ) * (L : ℝ) ^ (-b) = ((L : ℝ) ^ (-(1 - b)))⁻¹ := by
            rw [← Real.rpow_neg hLpos.le, neg_neg]
            conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
            rw [← Real.rpow_add hLpos]
            rw [sub_eq_add_neg]
          calc 1 / (4 * Real.log 2 * (L : ℝ) ^ (-(1 - b)))
              = (1 / (4 * Real.log 2)) * ((L : ℝ) ^ (-(1 - b)))⁻¹ := by ring
            _ = (1 / (4 * Real.log 2)) * ((L : ℝ) * (L : ℝ) ^ (-b)) := by rw [h1]
            _ ≤ (1 / (4 * Real.log 2)) * ((L : ℝ) * (x : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxb_inv hLpos.le) (by positivity)
            _ = (L : ℝ) * (1 / (4 * Real.log 2 * (x : ℝ))) := by ring
            _ ≤ (L : ℝ) * βx := mul_le_mul_of_nonneg_left hβx_ge hLpos.le
        have hL2_lt : (L : ℝ) ^ (-(1 - b)) < Real.sqrt (δ / 16) / (4 * Real.log 2) :=
          lt_of_lt_of_le h2L (min_le_left _ _)
        have hinv_ge : 1 / Real.sqrt (δ / 16) < 1 / (4 * Real.log 2 * (L : ℝ) ^ (-(1 - b))) := by
          rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log 2)).mp hL2_lt
          linarith
        have hLβ_gt : 1 / Real.sqrt (δ / 16) < (L : ℝ) * βx := lt_of_lt_of_le hinv_ge hLβ_ge
        have hsq : (1 / Real.sqrt (δ / 16)) ^ 2 ≤ ((L : ℝ) * βx) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hLβ_gt.le 2
        rw [one_div, inv_pow, Real.sq_sqrt (by positivity)] at hsq
        calc fejerNormalizedKernel L βx
            ≤ 1 / (4 * (L : ℝ) ^ 2 * βx ^ 2) := hP
          _ = 1 / (4 * ((L : ℝ) * βx) ^ 2) := by ring
          _ ≤ 1 / (4 * (δ / 16)⁻¹) :=
              one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by norm_num))
          _ = δ / 64 := by field_simp [hδ.ne']; ring
          _ ≤ δ / 16 := by linarith
      -- Combine with near-collision bound
      obtain ⟨j_L, hj_L_mem, _, hdiff_le, hpow_le⟩ := hnc L hL1 βx
      by_cases hj0 : j_L = 0
      · subst hj0
        simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul, add_zero] at hdiff_le
        have hC_lt : C_nc * (L : ℝ) ^ (-(1 : ℝ) / 5) < δ / 8 := by
          have hpos2 : 0 ≤ (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by positivity
          have hexp : (C_nc + 1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) =
              C_nc * (L : ℝ) ^ (-(1 : ℝ) / 5) + (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by ring
          linarith
        linarith
      · have hj_leM : (j_L.natAbs : ℝ) ≤ (M : ℝ) := by
          rw [Finset.mem_Ioo] at hj_L_mem; exact_mod_cast (show j_L.natAbs ≤ M by omega)
        have hsep_jL : c0 / (M : ℝ) ^ 9 ≤ distToInt ((j_L : ℝ) * α) := by
          refine le_trans ?_ (distToInt_mul_log2_three_ge_pow_nine hj0)
          exact div_le_div_of_nonneg_left hc0_pos.le (by positivity)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hj_leM 9)
        have htri : distToInt ((j_L : ℝ) * α) ≤ distToInt (βx + (j_L : ℝ) * α) + distToInt βx := by
          have := distToInt_sub_le_43a (βx + (j_L : ℝ) * α) βx
          simpa using this
        have hdjL_ge : c0 / (2 * (M : ℝ) ^ 9) ≤ distToInt (βx + (j_L : ℝ) * α) := by
          rw [hdist_βx] at htri
          have : c0 / (2 * (M : ℝ) ^ 9) = c0 / (M : ℝ) ^ 9 - c0 / (2 * (M : ℝ) ^ 9) := by ring
          linarith
        have hM18 : (M : ℝ) ^ 18 / (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (-(1 : ℝ) / 5) := by
          have h1 : (M : ℝ) ^ 18 ≤ (L : ℝ) ^ ((18 : ℝ) / 10) := by
            calc (M : ℝ) ^ 18 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 18 :=
                  pow_le_pow_left₀ hMpos.le (fejerOrder_le_rpow_43a hL1) 18
              _ = (L : ℝ) ^ ((18 : ℝ) / 10) := by
                  rw [← Real.rpow_natCast _ 18, ← Real.rpow_mul hLpos.le]; norm_num
          calc (M : ℝ) ^ 18 / (L : ℝ) ^ 2
              ≤ (L : ℝ) ^ ((18 : ℝ) / 10) / (L : ℝ) ^ (2 : ℝ) := by
                rw [Real.rpow_two]; exact div_le_div_of_nonneg_right h1 (by positivity)
            _ = (L : ℝ) ^ (-(1 : ℝ) / 5) := by rw [← Real.rpow_sub hLpos]; norm_num
        have hPjL : fejerNormalizedKernel L (βx + (j_L : ℝ) * α) ≤ (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by
          have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL1 (lt_of_lt_of_le (by positivity) hdjL_ge)
          have hsq := pow_le_pow_left₀ (by positivity) hdjL_ge 2
          calc fejerNormalizedKernel L (βx + (j_L : ℝ) * α)
              ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt (βx + (j_L : ℝ) * α) ^ 2) := hP
            _ ≤ 1 / (4 * (L : ℝ) ^ 2 * (c0 / (2 * (M : ℝ) ^ 9)) ^ 2) :=
                one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
            _ = (1 / c0 ^ 2) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := by
                field_simp [hLpos.ne', hc0_pos.ne', hMpos.ne']; ring
            _ ≤ (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hM18 (by positivity)
        have hfac_le1 : 1 - (|j_L| : ℝ) / (M : ℝ) ≤ 1 := by
          have : 0 ≤ (|j_L| : ℝ) / (M : ℝ) := by positivity
          linarith
        have hterm_jL : (1 - (|j_L| : ℝ) / (M : ℝ)) * fejerNormalizedKernel L (βx + (j_L : ℝ) * α) ≤
            (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by
          calc (1 - (|j_L| : ℝ) / (M : ℝ)) * fejerNormalizedKernel L (βx + (j_L : ℝ) * α)
              ≤ 1 * fejerNormalizedKernel L (βx + (j_L : ℝ) * α) :=
                mul_le_mul_of_nonneg_right hfac_le1 (fejerNormalizedKernel_nonneg_43a L _)
            _ = fejerNormalizedKernel L (βx + (j_L : ℝ) * α) := one_mul _
            _ ≤ (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := hPjL
        linarith
    -- Finally combine `(1 + r^2) * T_L(0) - 2 r * T_L(βx) ≥ 2 - δ`
    have hT0_ge1 : 1 ≤ twoFreqKernel L 0 := by
      rw [twoFreqKernel_zero_eq_weightSum_43a hL1]; exact fejerWeightSum_tendsto_one.1 L hL1
    have hr_le1 : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
    have hr_ge : 1 - 1 / (3 * (x : ℝ)) ≤ r := by
      have h1 : 1 - r = 1 / (3 * (x : ℝ) + 1) := by
        dsimp [r]; field_simp [(show 3 * (x : ℝ) + 1 ≠ 0 by positivity)]; ring
      have h2 : 1 / (3 * (x : ℝ) + 1) ≤ 1 / (3 * (x : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hx_inv : 1 / (x : ℝ) ≤ (L : ℝ) ^ (-a) := by
      rw [one_div, Real.rpow_neg hLpos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hLpos a) hxa
    have h1mr : 1 - r ^ 2 ≤ 2 * (L : ℝ) ^ (-a) := by
      have h3x : 1 / (3 * (x : ℝ)) ≤ 1 / (x : ℝ) :=
        one_div_le_one_div_of_le hxpos (by linarith)
      have h1 : 1 - r ≤ (L : ℝ) ^ (-a) := by linarith
      have hr_nn : 0 ≤ r := by dsimp [r]; positivity
      have hfac : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
      rw [hfac]
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 + r ≤ 2) (by linarith : 0 ≤ 1 - r)).trans
        (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have h1pr2_ge : 2 - 2 * (L : ℝ) ^ (-a) ≤ 1 + r ^ 2 := by linarith
    have h1pr2_T0 : 2 - 2 * (L : ℝ) ^ (-a) ≤ (1 + r ^ 2) * twoFreqKernel L 0 := by
      calc 2 - 2 * (L : ℝ) ^ (-a) ≤ 1 + r ^ 2 := h1pr2_ge
        _ = (1 + r ^ 2) * 1 := (mul_one _).symm
        _ ≤ (1 + r ^ 2) * twoFreqKernel L 0 := mul_le_mul_of_nonneg_left hT0_ge1 (by positivity)
    have h2rT : 2 * r * twoFreqKernel L βx ≤ δ / 2 := by
      have hr_nn : 0 ≤ r := by dsimp [r]; positivity
      have hT_nn := (twoFreqKernel_basic_and_near_collision.2.1 L βx).1
      calc 2 * r * twoFreqKernel L βx
          ≤ 2 * 1 * (δ / 4) := mul_le_mul (by linarith) hT_βx_le hT_nn (by norm_num)
        _ = δ / 2 := by ring
    linarith [lt_of_lt_of_le h1L (min_le_left _ _)]

private lemma fejerL2Sq_comp_band_43a (B : DivComp) {a b : ℝ} (ha : (9 : ℝ) / 10 < a) (hab : a < b)
    (hb : b < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ t : ℕ,
      (L : ℝ) ^ a ≤ (syrOdd (compRep B) t : ℝ) → (syrOdd (compRep B) t : ℝ) ≤ (L : ℝ) ^ b →
        (2 - δ) * (divFlux B) ^ 2 ≤ fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd (compRep B) t)) := by
    set r := compRep B
    have hr : inDivComp B r := compRep_inDivComp_43a B
    have hr_odd : r % 2 = 1 := hr.1.1
    have hr_div : IsDivergentOrbit r := hr.1.2
    have hFB_pos : 0 < divFlux B := divFlux_pos B
    have hrt_odd : ∀ t : ℕ, syrOdd r t % 2 = 1 := fun t => ((inDivComp_syrOdd_iff hr_odd t).mp hr).1.1
    -- Pick small `δ_l > 0` and `δ_e > 0` so `(√(2 - δ_l) * F_B - δ_e)^2 ≥ (2 - δ) * F_B^2`
    set δ_l : ℝ := min (δ / 2) 1
    have hδl_pos : 0 < δ_l := by positivity
    have h2mδl : 1 ≤ 2 - δ_l := by linarith [min_le_right (δ / 2) (1 : ℝ)]
    set s0 : ℝ := Real.sqrt (2 - δ_l) * divFlux B
    have hs0_pos : 0 < s0 := mul_pos (Real.sqrt_pos.mpr (by linarith)) hFB_pos
    set δ_e : ℝ := min (s0 / 2) ((δ / 4) * (divFlux B) ^ 2 / (2 * s0))
    have hδe_pos : 0 < δ_e := by positivity
    -- Pick `η_amp > 0` so `8 * (2 * η_amp)^2 * 2 < δ_e^2 / 2`
    set η : ℝ := δ_e / 16
    have hη_pos : 0 < η := by positivity
    obtain ⟨C_amp, hC_amp_nn, hamp⟩ := compAmplitude_sub_divFlux_le_eps_43a B hr hη_pos
    obtain ⟨L_loss, hL_loss⟩ := fejerL2Sq_twistedLoss_band_43a ha hab hb hδl_pos
    -- Uniform resonance & `rDiscInf r_t → 1` & `1 / r_t → 0`
    have hRr_pos : 0 < rDiscInf r := rDiscInf_pos_of_divergent hr_odd hr_div
    have hR_lim : Tendsto (fun t : ℕ => rDiscInf (syrOdd r t)) atTop (nhds 1) :=
      rDiscInf_tendsto_one_of_divergent hr_odd hr_div
    have hr_top : Tendsto (fun t : ℕ => syrOdd r t) atTop atTop :=
      (divergent_syrIter_tendsto_atTop.2.1 r hr_odd hr_div).2
    have hres_ev := (divergent_ray_uniform_twisted_resonance B hr).1 (η * rDiscInf r / 4) (by positivity)
    obtain ⟨T₁, hT₁⟩ := hres_ev
    obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hR_lim)
      (min (1 / 2) (η * rDiscInf r / (4 * (divFlux B + 1)))) (by positivity)
    -- `‖compAmplitude B r (omegaPhase ℓ)‖ ≤ C_A` uniformly in `ℓ`
    set C_A : ℝ := ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z then |locSource m z * rDiscInf z| else 0
    have hCA_nn : 0 ≤ C_A := tsum_nonneg fun m => Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
    have hCA_bd : ∀ ℓ : ℤ, ‖compAmplitude B r (omegaPhase ℓ)‖ ≤ C_A := by
      intro ℓ
      have hmaj : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z then |locSource m z * rDiscInf z| else 0) := by
        refine (compAmplitude_abs_summable B r (w := 1) (by simp)).1.congr fun m =>
          Finset.sum_congr rfl fun z _ => ?_
        split_ifs
        · rw [norm_mul, one_zpow, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
        · simp
      have hterm_le : ∀ m : ℕ,
          ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
              else 0‖ ≤
            ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z then |locSource m z * rDiscInf z| else 0 := fun m => by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs
        · rw [norm_mul, norm_zpow, omegaPhase_norm, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs]
        · simp
      have hns : Summable (fun m : ℕ =>
          ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
              else 0‖) :=
        hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      unfold compAmplitude
      exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hterm_le hmaj)
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp hR_lim)
      (min (1 / 2) (η / (4 * (C_A + 1)))) (by positivity)
    have hinv_r : Tendsto (fun t : ℕ => (1 : ℝ) / (syrOdd r t : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr_top)
    obtain ⟨T₄, hT₄⟩ := (Metric.tendsto_atTop.mp hinv_r) (η / 4) (by positivity)
    set T0 : ℕ := max (max T₁ T₂) (max T₃ T₄)
    set Rmax : ℕ := (Finset.range (T0 + 1)).sup (fun k => syrOdd r k) + 1
    -- For large `L`, `L^a > Rmax`, `fejerWeightSum L ≤ 2`, and `32 * C_amp^2 / M(L) < δ_e^2 / 2`!
    have hM_top : Tendsto (fun L : ℕ => (fejerOrder L : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun Bnd => ?_
      have h1 : Tendsto (fun L : ℕ => (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num)
      filter_upwards [eventually_ge_atTop 1024, h1.eventually (eventually_ge_atTop Bnd)] with L hL hB
      exact le_trans hB (fejerOrder_ge_half_rpow_43a hL)
    have hLa_top : Tendsto (fun L : ℕ => (L : ℝ) ^ a) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < a)).comp tendsto_natCast_atTop_atTop
    have hevL : ∀ᶠ L : ℕ in atTop,
        max L_loss 1 ≤ L ∧
        (Rmax : ℝ) < (L : ℝ) ^ a ∧
        fejerWeightSum L ≤ 2 ∧
        32 * C_amp ^ 2 / (fejerOrder L : ℝ) ≤ δ_e ^ 2 / 2 := by
      filter_upwards [eventually_ge_atTop (max L_loss 1),
        hLa_top.eventually (eventually_gt_atTop (Rmax : ℝ)),
        fejerWeightSum_tendsto_one.2.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)),
        (tendsto_const_nhds.div_atTop hM_top :
          Tendsto (fun L : ℕ => 32 * C_amp ^ 2 / (fejerOrder L : ℝ)) atTop (nhds 0)).eventually
          (eventually_le_nhds (by positivity : (0 : ℝ) < δ_e ^ 2 / 2))] with L h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rw [Filter.eventually_atTop] at hevL
    obtain ⟨L₁, hL₁⟩ := hevL
    refine ⟨L₁, fun L hL t hta htb => ?_⟩
    obtain ⟨hL_ge, hLa_gt, hW_le2, hM_le⟩ := hL₁ L hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
    have ht_ge : T0 ≤ t := by
      by_contra hlt
      have hmem : t ∈ Finset.range (T0 + 1) := Finset.mem_range.mpr (by omega)
      have hle : syrOdd r t ≤ (Finset.range (T0 + 1)).sup (fun k => syrOdd r k) :=
        Finset.le_sup (f := fun k => syrOdd r k) hmem
      have hltR : (syrOdd r t : ℝ) < (Rmax : ℝ) := by exact_mod_cast (show syrOdd r t < Rmax by omega)
      linarith
    -- Pointwise trace approximation: `|‖(H_ℓ(r_t) + 1) / r_t‖ - divFlux B| ≤ 2 * η + C_amp * ‖1 - omegaPhase ℓ‖`
    have htrace_diff : ∀ ℓ : ℤ,
        |‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ - divFlux B| ≤
          2 * η + C_amp * ‖1 - omegaPhase ℓ‖ := by
      intro ℓ
      have hR_ge_half : 1 / 2 ≤ rDiscInf (syrOdd r t) := by
        have h := hT₃ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge)
        rw [Real.dist_eq] at h
        have h1 : |rDiscInf (syrOdd r t) - 1| < 1 / 2 := lt_of_lt_of_le h (min_le_left _ _)
        linarith [(abs_lt.mp h1).1]
      have hR_pos : 0 < rDiscInf (syrOdd r t) := by linarith
      have hR_le1 : rDiscInf (syrOdd r t) ≤ 1 := rDiscInf_le_one _
      have hres := hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_ge) ℓ
      have hR_ge_r : rDiscInf r ≤ rDiscInf (syrOdd r t) := by
        have heq := rDiscInf_eq_rDiscProd_mul r t
        have hle1 : rDiscProd r t ≤ 1 := by
          clear heq hres hR_le1 hR_pos hR_ge_half ht_ge hta htb
          induction t with
          | zero => simp [rDiscProd]
          | succ k ih =>
            unfold rDiscProd; rw [Finset.prod_range_succ]
            have h1 : rDisc (syrOdd r k) ≤ 1 := by unfold rDisc; rw [div_le_one (by positivity)]; linarith
            have h0 : 0 ≤ rDisc (syrOdd r k) := by unfold rDisc; positivity
            calc rDiscProd r k * rDisc (syrOdd r k) ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
              _ = 1 := mul_one 1
        nlinarith [rDiscInf_nonneg (syrOdd r t)]
      -- `|rDiscInf r_t * ‖H_ℓ(r_t) / r_t‖ - ‖compAmplitude B r (omegaPhase ℓ)‖| < η * rDiscInf r / 4`
      have hnorm_H : ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
          (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ))‖ =
          rDiscInf (syrOdd r t) * ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_zpow, omegaPhase_norm, one_zpow, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
      have h1 : |rDiscInf (syrOdd r t) * ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
          ‖compAmplitude B r (omegaPhase ℓ)‖| ≤ η * rDiscInf r / 4 := by
        rw [← hnorm_H]
        exact (abs_norm_sub_norm_le _ _).trans hres.le
      have h2 : |‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
          ‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t)| ≤ η / 4 := by
        have heq : ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
            ‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t) =
            (rDiscInf (syrOdd r t) * ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
              ‖compAmplitude B r (omegaPhase ℓ)‖) / rDiscInf (syrOdd r t) := by
          field_simp [hR_pos.ne']
        rw [heq, abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
        calc |rDiscInf (syrOdd r t) * ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
                ‖compAmplitude B r (omegaPhase ℓ)‖|
            ≤ η * rDiscInf r / 4 := h1
          _ = (η / 4) * rDiscInf r := by ring
          _ ≤ (η / 4) * rDiscInf (syrOdd r t) := mul_le_mul_of_nonneg_left hR_ge_r (by positivity)
      have h3 : |‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t) -
          ‖compAmplitude B r (omegaPhase ℓ)‖| ≤ η / 2 := by
        have heq : ‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t) -
            ‖compAmplitude B r (omegaPhase ℓ)‖ =
            ‖compAmplitude B r (omegaPhase ℓ)‖ * (1 - rDiscInf (syrOdd r t)) / rDiscInf (syrOdd r t) := by
          field_simp [hR_pos.ne']
        rw [heq, abs_div, abs_of_pos hR_pos, abs_mul, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (by linarith : 0 ≤ 1 - rDiscInf (syrOdd r t))]
        have hRdiff := hT₃ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_ge)
        rw [Real.dist_eq] at hRdiff
        have hRlt : 1 - rDiscInf (syrOdd r t) < η / (4 * (C_A + 1)) := by
          have := lt_of_lt_of_le hRdiff (min_le_right _ _)
          linarith [(abs_lt.mp this).1]
        calc ‖compAmplitude B r (omegaPhase ℓ)‖ * (1 - rDiscInf (syrOdd r t)) / rDiscInf (syrOdd r t)
            ≤ C_A * (η / (4 * (C_A + 1))) / (1 / 2) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul (hCA_bd ℓ) hRlt.le (by linarith) hCA_nn) (by norm_num) hR_ge_half
          _ = (C_A / (C_A + 1)) * (η / 2) := by field_simp [(show C_A + 1 ≠ 0 by positivity)]; ring
          _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = η / 2 := one_mul _
      have h4 : |‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ -
          ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖| ≤ η / 4 := by
        have hsub : (twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ) -
            twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ) = 1 / (syrOdd r t : ℂ) := by ring
        have hle := abs_norm_sub_norm_le ((twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ))
          (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ))
        have h1r : ‖(1 : ℂ) / (syrOdd r t : ℂ)‖ = 1 / (syrOdd r t : ℝ) := by
          rw [norm_div, norm_one, Complex.norm_natCast]
        rw [hsub, h1r] at hle
        have hinv := hT₄ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_ge)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hinv
        linarith
      have h5 : |‖compAmplitude B r (omegaPhase ℓ)‖ - divFlux B| ≤ η + C_amp * ‖1 - omegaPhase ℓ‖ := by
        have h := abs_norm_sub_norm_le (compAmplitude B r (omegaPhase ℓ)) (divFlux B : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hFB_pos] at h
        exact h.trans (hamp ℓ)
      have htri : |‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ - divFlux B| ≤
          |‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ -
            ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖| +
          |‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖ -
            ‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t)| +
          |‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t) -
            ‖compAmplitude B r (omegaPhase ℓ)‖| +
          |‖compAmplitude B r (omegaPhase ℓ)‖ - divFlux B| := by
        have h12 := abs_sub_le
          ‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖
          ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖
          (divFlux B)
        have h23 := abs_sub_le
          ‖twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)‖
          (‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t))
          (divFlux B)
        have h34 := abs_sub_le
          (‖compAmplitude B r (omegaPhase ℓ)‖ / rDiscInf (syrOdd r t))
          ‖compAmplitude B r (omegaPhase ℓ)‖
          (divFlux B)
        linarith
      linarith
    -- Weighted `L²` Minkowski lower bound!
    let f : ℤ → ℂ := fun ℓ => ((‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ : ℝ) : ℂ) * twistedLoss ℓ (syrOdd r t)
    let g : ℤ → ℂ := fun ℓ => (divFlux B : ℂ) * twistedLoss ℓ (syrOdd r t)
    let e : ℤ → ℂ := fun ℓ => g ℓ - f ℓ
    have hf_eq : fejerL2Sq L f = fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd r t)) := by
      unfold fejerL2Sq
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      congr 1
      dsimp [f]; unfold twistedDefectTerm
      simp only [hrt_odd t, ↓reduceIte, norm_mul, dyadicPhase_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hg_eq : fejerL2Sq L g = (divFlux B) ^ 2 * fejerL2Sq L (fun ℓ => twistedLoss ℓ (syrOdd r t)) := by
      unfold fejerL2Sq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      dsimp [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hFB_pos, mul_pow]; ring
    have hg_ge : (2 - δ_l) * (divFlux B) ^ 2 ≤ fejerL2Sq L g := by
      rw [hg_eq]
      have hloss := hL_loss L (le_trans (le_max_left _ _) hL_ge) (syrOdd r t) (hrt_odd t) hta htb
      nlinarith [sq_nonneg (divFlux B)]
    have he_le : fejerL2Sq L e ≤ δ_e ^ 2 := by
      have hloss_le2 : ∀ ℓ : ℤ, ‖twistedLoss ℓ (syrOdd r t)‖ ≤ 2 := fun ℓ => by
        unfold twistedLoss
        have hden : (0 : ℝ) < 3 * (syrOdd r t : ℝ) + 1 := by positivity
        have hr1 : 3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hden]; linarith
        calc ‖(1 : ℂ) - ((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
              cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (syrOdd r t : ℝ))))‖
            ≤ ‖(1 : ℂ)‖ + ‖((3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1) : ℝ) : ℂ) *
                cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (syrOdd r t : ℝ))))‖ := norm_sub_le _ _
          _ = 1 + (3 * (syrOdd r t : ℝ) / (3 * (syrOdd r t : ℝ) + 1)) := by
              rw [norm_one, norm_mul, cPhase_norm_43a, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
          _ ≤ 2 := by linarith
      have hpt_e : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          fejerWeight L ℓ * ‖e ℓ‖ ^ 2 ≤
            (32 * η ^ 2) * fejerWeight L ℓ + (8 * C_amp ^ 2) * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) := by
        intro ℓ hℓ
        have hnorm_e : ‖e ℓ‖ ≤ 2 * (2 * η + C_amp * ‖1 - omegaPhase ℓ‖) := by
          have he_fac : e ℓ = ((divFlux B - ‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ : ℝ) : ℂ) *
              twistedLoss ℓ (syrOdd r t) := by dsimp [e, g, f]; push_cast; ring
          rw [he_fac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          calc |‖(twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)‖ - divFlux B| *
                ‖twistedLoss ℓ (syrOdd r t)‖
              ≤ (2 * η + C_amp * ‖1 - omegaPhase ℓ‖) * 2 :=
                mul_le_mul (htrace_diff ℓ) (hloss_le2 ℓ) (norm_nonneg _) (by positivity)
            _ = 2 * (2 * η + C_amp * ‖1 - omegaPhase ℓ‖) := by ring
        have hsq : ‖e ℓ‖ ^ 2 ≤ 32 * η ^ 2 + 8 * C_amp ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_e 2
          nlinarith [sq_nonneg (2 * η - C_amp * ‖1 - omegaPhase ℓ‖)]
        linarith [mul_le_mul_of_nonneg_left hsq (fejerWeight_nonneg_43a hℓ)]
      calc fejerL2Sq L e
          ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              ((32 * η ^ 2) * fejerWeight L ℓ + (8 * C_amp ^ 2) * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2)) :=
            Finset.sum_le_sum hpt_e
        _ = (32 * η ^ 2) * fejerWeightSum L + (8 * C_amp ^ 2) * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
        _ ≤ (32 * η ^ 2) * 2 + (8 * C_amp ^ 2) * (4 / (fejerOrder L : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hW_le2 (by positivity : 0 ≤ 32 * η ^ 2)
            have h2 := mul_le_mul_of_nonneg_left (fejerL2Sq_one_sub_omega_le_43a hL1) (by positivity : 0 ≤ 8 * C_amp ^ 2)
            linarith
        _ = 64 * η ^ 2 + 32 * C_amp ^ 2 / (fejerOrder L : ℝ) := by ring
        _ ≤ δ_e ^ 2 / 2 + δ_e ^ 2 / 2 := by
            have h64 : 64 * η ^ 2 ≤ δ_e ^ 2 / 2 := by dsimp [η]; nlinarith [sq_nonneg δ_e]
            linarith
        _ = δ_e ^ 2 := by ring
    have htri := fejerL2_sqrt_add_le_43a L f e
    have hfe_eq : (fun ℓ => f ℓ + e ℓ) = g := by funext ℓ; dsimp [e]; ring
    rw [hfe_eq, hf_eq] at htri
    have hsqrt_g : s0 ≤ Real.sqrt (fejerL2Sq L g) := by
      rw [Real.le_sqrt (by positivity) (fejerL2Sq_nonneg_43a L g)]
      dsimp [s0]; rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    have hsqrt_e : Real.sqrt (fejerL2Sq L e) ≤ δ_e :=
      Real.sqrt_le_iff.mpr ⟨hδe_pos.le, he_le⟩
    have hsqrt_f : s0 - δ_e ≤ Real.sqrt (fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd r t))) := by
      linarith
    have hs0_m_nn : 0 ≤ s0 - δ_e := by linarith [min_le_left (s0 / 2) ((δ / 4) * (divFlux B) ^ 2 / (2 * s0))]
    have hsq_f : (s0 - δ_e) ^ 2 ≤ fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd r t)) := by
      have h1 := pow_le_pow_left₀ hs0_m_nn hsqrt_f 2
      rwa [Real.sq_sqrt (fejerL2Sq_nonneg_43a L _)] at h1
    have hlb : (2 - δ) * (divFlux B) ^ 2 ≤ (s0 - δ_e) ^ 2 := by
      have h2s0_de : 2 * s0 * δ_e ≤ (δ / 4) * (divFlux B) ^ 2 := by
        have h1 : δ_e ≤ (δ / 4) * (divFlux B) ^ 2 / (2 * s0) := min_le_right _ _
        exact (le_div_iff₀ (by positivity)).mp h1 |> fun h => by linarith
      have hs0_sq : s0 ^ 2 = (2 - δ_l) * (divFlux B) ^ 2 := by
        dsimp [s0]; rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hδl_le : δ_l ≤ δ / 2 := min_le_left _ _
      nlinarith [sq_nonneg δ_e, sq_nonneg (divFlux B)]
    exact hlb.trans hsq_f

/-- **Pillar 1.4 (`rawDiagonal_log_growth`):**
Logarithmic growth of the raw `x`-diagonal `D_L = ∑'_{x odd} ‖s_{ℓ, x}‖_{L, w}^2`:
1. On every finite set `S : Finset DivComp` of divergent components, for every `ε > 0`, eventually
   `(1 / (5 * Real.log (3 / 2))) * ∑_{B ∈ S} (divFlux B)^2 - ε ≤ D_L / log L`, and in `EReal`
   `((1 / (5 * Real.log (3 / 2))) * ∑_{B ∈ S} (divFlux B)^2 : EReal) ≤ liminf_{L → ∞} (D_L / log L)`.
2. Globally, for every `ε > 0`, eventually
   `(1 / (5 * Real.log (3 / 2))) * ∑'_{B : DivComp} (divFlux B)^2 - ε ≤ D_L / log L`, and in `EReal`
   `((1 / (5 * Real.log (3 / 2))) * ∑'_{B : DivComp} (divFlux B)^2 : EReal) ≤ liminf_{L → ∞} (D_L / log L)`. -/
theorem rawDiagonal_log_growth :
    (∀ S : Finset DivComp,
      (∀ ε > 0, ∀ᶠ L : ℕ in atTop,
        (1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2) - ε ≤
          rawDiagonal L / Real.log (L : ℝ)) ∧
      (((1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2) : ℝ) : EReal) ≤
        Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop) ∧
    (∀ ε > 0, ∀ᶠ L : ℕ in atTop,
      (1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) - ε ≤
        rawDiagonal L / Real.log (L : ℝ)) ∧
    (((1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) : ℝ) : EReal) ≤
      Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop := by
  have hlog32_pos : 0 < Real.log ((3 : ℝ) / 2) := Real.log_pos (by norm_num)
  have hfin_ev : ∀ S : Finset DivComp, ∀ ε > 0, ∀ᶠ L : ℕ in atTop,
      (1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2) - ε ≤
        rawDiagonal L / Real.log (L : ℝ) := by
    intro S ε hε
    by_cases hS : S = ∅
    · subst hS
      filter_upwards [eventually_ge_atTop 2] with L hL
      have hlog : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
      have hnn : 0 ≤ rawDiagonal L / Real.log (L : ℝ) :=
        div_nonneg (tsum_nonneg fun x => fejerL2Sq_nonneg_43a L _) hlog.le
      simp only [Finset.sum_empty, mul_zero, zero_sub]
      linarith
    · set F2S : ℝ := ∑ B ∈ S, (divFlux B) ^ 2
      have hF2S_pos : 0 < F2S := by
        obtain ⟨B₀, hB₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact lt_of_lt_of_le (sq_pos_of_pos (divFlux_pos B₀))
          (Finset.single_le_sum (fun B _ => sq_nonneg (divFlux B)) hB₀)
      -- Choose `a, b` with `9/10 < a < b < 1` and `δ ∈ (0, 1)` so `(2 - δ) * ((b - a) / log(3/2)) * F2S > (1/(5 log(3/2))) F2S - ε/2`
      set θ : ℝ := min (1 / 40) (ε * Real.log (3 / 2) / (16 * F2S))
      have hθ_pos : 0 < θ := by positivity
      have hθ_le : θ ≤ 1 / 40 := min_le_left _ _
      set a : ℝ := (9 : ℝ) / 10 + θ
      set b : ℝ := 1 - θ
      have ha : (9 : ℝ) / 10 < a := by dsimp [a]; linarith
      have hab : a < b := by dsimp [a, b]; linarith
      have hb : b < 1 := by dsimp [b]; linarith
      set δ : ℝ := min (1 / 2) (ε * Real.log (3 / 2) / (4 * F2S))
      have hδ_pos : 0 < δ := by positivity
      -- For each `B ∈ S`, get `L₁ B` from `hcomp_band`
      have hband_all : ∃ L_all : ℕ, ∀ B ∈ S, ∀ L ≥ L_all, ∀ t : ℕ,
          (L : ℝ) ^ a ≤ (syrOdd (compRep B) t : ℝ) → (syrOdd (compRep B) t : ℝ) ≤ (L : ℝ) ^ b →
            (2 - δ) * (divFlux B) ^ 2 ≤
              fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd (compRep B) t)) := by
        choose Lfn hLfn using fun B => fejerL2Sq_comp_band_43a B ha hab hb hδ_pos
        exact ⟨S.sup Lfn, fun B hB L hL => hLfn B L (le_trans (Finset.le_sup (f := Lfn) hB) hL)⟩
      obtain ⟨L_all, hL_all⟩ := hband_all
      set R0max : ℕ := S.sup compRep + 1
      have hLa_top : Tendsto (fun L : ℕ => (L : ℝ) ^ a) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < a)).comp tendsto_natCast_atTop_atTop
      have hlog_top : Tendsto (fun L : ℕ => Real.log (L : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      -- Bound `(Real.log 2 / Real.log (3/2) + 1) * (2 * F2S) / Real.log L < ε / 2` eventually!
      set C_err : ℝ := (Real.log 2 / Real.log (3 / 2) + 1) * (2 * F2S)
      have hC_err_pos : 0 < C_err := by positivity
      filter_upwards [eventually_ge_atTop (max L_all 2),
        hLa_top.eventually (eventually_gt_atTop (max (R0max : ℝ) 1)),
        hlog_top.eventually (eventually_gt_atTop (max (Real.log 2 / (b - a) + 1) (2 * C_err / ε)))] with
          L hL_ge hLa_gt hlog_gt
      have hL2 : 2 ≤ L := le_trans (le_max_right _ _) hL_ge
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hlog_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
      set K : ℕ := Nat.floor (((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2))
      have hK_arg_pos : 0 < ((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) := by
        have h1 : Real.log 2 / (b - a) < Real.log (L : ℝ) := by
          linarith [lt_of_le_of_lt (le_max_left _ _) hlog_gt]
        have h2 : Real.log 2 < (b - a) * Real.log (L : ℝ) := by
          have := (div_lt_iff₀ (by linarith : 0 < b - a)).mp h1; linarith
        exact div_pos (by linarith) hlog32_pos
      -- For each `B ∈ S`, find last index `t₀ B` with `syrOdd (compRep B) (t₀ B) < L^a`!
      have hex_t0 : ∀ B ∈ S, ∃ t₀ : ℕ,
          (syrOdd (compRep B) t₀ : ℝ) < (L : ℝ) ^ a ∧
          ∀ k : ℕ, 1 ≤ k → (L : ℝ) ^ a ≤ (syrOdd (compRep B) (t₀ + k) : ℝ) := by
        intro B hB
        set r := compRep B
        have hr := compRep_inDivComp_43a B
        have hr_top : Tendsto (fun t : ℕ => syrOdd r t) atTop atTop :=
          (divergent_syrIter_tendsto_atTop.2.1 r hr.1.1 hr.1.2).2
        obtain ⟨T_big, hT_big⟩ := Filter.eventually_atTop.mp
          ((tendsto_natCast_atTop_atTop.comp hr_top).eventually (eventually_ge_atTop ((L : ℝ) ^ a)))
        -- The finite set `{t ∈ range (T_big + 1) | syrOdd r t < L^a}` is nonempty (contains `0`)
        let A_set : Finset ℕ := (Finset.range (T_big + 1)).filter (fun t => (syrOdd r t : ℝ) < (L : ℝ) ^ a)
        have h0_mem : 0 ∈ A_set := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          have h0 : syrOdd r 0 = r := by
            simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
          rw [h0]
          have hr_lt : (r : ℝ) < (R0max : ℝ) := by
            have hle : r ≤ S.sup compRep := Finset.le_sup (f := compRep) hB
            exact_mod_cast (show r < R0max by omega)
          exact lt_trans hr_lt (lt_of_le_of_lt (le_max_left _ _) hLa_gt)
        set t₀ := A_set.max' ⟨0, h0_mem⟩
        have ht₀_mem : t₀ ∈ A_set := Finset.max'_mem A_set ⟨0, h0_mem⟩
        refine ⟨t₀, (Finset.mem_filter.mp ht₀_mem).2, fun k hk => ?_⟩
        by_contra hlt
        push Not at hlt
        by_cases hleT : t₀ + k < T_big + 1
        · have hmem : t₀ + k ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hleT, hlt⟩
          have hmax : t₀ + k ≤ t₀ := Finset.le_max' A_set (t₀ + k) hmem
          omega
        · have hgeT : T_big ≤ t₀ + k := by omega
          have hT := hT_big (t₀ + k) hgeT
          dsimp only [Function.comp_apply] at hT
          linarith
      choose t₀ ht₀ using fun B (hB : B ∈ S) => hex_t0 B hB
      -- Every `k ∈ Icc 1 K` lands `syrOdd (compRep B) (t₀ B hB + k)` inside `[L^a, L^b]`!
      have hband_k : ∀ B (hB : B ∈ S), ∀ k ∈ Finset.Icc 1 K,
          (L : ℝ) ^ a ≤ (syrOdd (compRep B) (t₀ B hB + k) : ℝ) ∧
          (syrOdd (compRep B) (t₀ B hB + k) : ℝ) ≤ (L : ℝ) ^ b := by
        intro B hB k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨(ht₀ B hB).2 k hk.1, ?_⟩
        have hr := compRep_inDivComp_43a B
        have hodd_t0 : syrOdd (compRep B) (t₀ B hB) % 2 = 1 :=
          ((inDivComp_syrOdd_iff hr.1.1 (t₀ B hB)).mp hr).1.1
        have hadd : syrOdd (compRep B) (t₀ B hB + k) = syrOdd (syrOdd (compRep B) (t₀ B hB)) k := by
          clear hk ht₀ hodd_t0
          induction (t₀ B hB) generalizing B with
          | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
          | succ n ihn =>
            have hstep : ∀ x m, syrOdd x (n + 1 + m) = syrOdd (syrOdd x (n + 1)) m := by
              intro x m
              induction (n + 1) generalizing x with
              | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
              | succ p ihp =>
                rw [Nat.succ_add]
                exact ihp (syr x)
            exact hstep (compRep B) k
        have hgrow := syrOdd_add_one_le_three_halves_pow_43a hodd_t0 k
        rw [← hadd] at hgrow
        have hLa_gt1 : (1 : ℝ) < (L : ℝ) ^ a := lt_of_le_of_lt (le_max_right _ _) hLa_gt
        have hpow_le : ((3 : ℝ) / 2) ^ k ≤ (L : ℝ) ^ (b - a) / 2 := by
          have hk_le : (k : ℝ) ≤ ((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) :=
            (Nat.cast_le.mpr hk.2).trans (Nat.floor_le hK_arg_pos.le)
          have hlog_le : (k : ℝ) * Real.log (3 / 2) ≤ (b - a) * Real.log (L : ℝ) - Real.log 2 :=
            (le_div_iff₀ hlog32_pos).mp hk_le
          have hexp := Real.exp_le_exp.mpr hlog_le
          rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            mul_comm (b - a), ← Real.rpow_def_of_pos hLpos (b - a)] at hexp
          have hlhs : Real.exp ((k : ℝ) * Real.log (3 / 2)) = ((3 : ℝ) / 2) ^ k := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_natCast]
          rwa [hlhs] at hexp
        have hmul_le : ((3 : ℝ) / 2) ^ k * ((syrOdd (compRep B) (t₀ B hB) : ℝ) + 1) ≤ (L : ℝ) ^ b := by
          calc ((3 : ℝ) / 2) ^ k * ((syrOdd (compRep B) (t₀ B hB) : ℝ) + 1)
              ≤ ((L : ℝ) ^ (b - a) / 2) * (2 * (L : ℝ) ^ a) :=
                mul_le_mul hpow_le (by linarith [(ht₀ B hB).1]) (by positivity) (by positivity)
            _ = (L : ℝ) ^ (b - a) * (L : ℝ) ^ a := by ring
            _ = (L : ℝ) ^ b := by rw [← Real.rpow_add hLpos]; congr 1; ring
        linarith
      -- Divergent ray is injective: `syrOdd (compRep B) m = syrOdd (compRep B) n → m = n`
      have hray_inj : ∀ B : DivComp, Function.Injective (fun m : ℕ => syrOdd (compRep B) m) := by
        intro B m₁ m₂ heq
        by_contra hne
        have hr := compRep_inDivComp_43a B
        have hstep_add : ∀ x p q, syrOdd x (p + q) = syrOdd (syrOdd x p) q := by
          intro x p q
          induction p generalizing x with
          | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
          | succ p ihp => rw [Nat.succ_add]; exact ihp (syr x)
        have hper : ∃ p d : ℕ, 0 < d ∧ syrOdd (compRep B) (p + d) = syrOdd (compRep B) p := by
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨m₁, m₂ - m₁, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
          · exact ⟨m₂, m₁ - m₂, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact heq⟩
        obtain ⟨p, d, hd_pos, hpd⟩ := hper
        have hmul_d : ∀ q : ℕ, syrOdd (compRep B) (p + q * d) = syrOdd (compRep B) p := by
          intro q
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [Nat.succ_mul, ← add_assoc, hstep_add, ihq, ← hstep_add, hpd]
        have hbdd : ∀ t : ℕ, syrOdd (compRep B) t ≤ (Finset.range (p + d)).sup (fun i => syrOdd (compRep B) i) := by
          intro t
          by_cases hlt : t < p + d
          · exact Finset.le_sup (f := fun i => syrOdd (compRep B) i) (Finset.mem_range.mpr hlt)
          · set q := (t - p) / d
            set rem := (t - p) % d
            have hrem_lt : rem < d := Nat.mod_lt _ hd_pos
            have ht_eq : t = p + q * d + rem := by
              have hdm := Nat.div_add_mod (t - p) d
              dsimp [q, rem]; rw [mul_comm] at hdm; omega
            have hval : syrOdd (compRep B) t = syrOdd (compRep B) (p + rem) := by
              rw [ht_eq, hstep_add, hmul_d q, ← hstep_add]
            rw [hval]
            exact Finset.le_sup (f := fun i => syrOdd (compRep B) i) (Finset.mem_range.mpr (by omega))
        have hr_top : Tendsto (fun t : ℕ => syrOdd (compRep B) t) atTop atTop :=
          (divergent_syrIter_tendsto_atTop.2.1 (compRep B) hr.1.1 hr.1.2).2
        obtain ⟨T_b, hT_b⟩ := Filter.eventually_atTop.mp
          (hr_top.eventually (eventually_ge_atTop ((Finset.range (p + d)).sup (fun i => syrOdd (compRep B) i) + 1)))
        have h1 := hT_b T_b le_rfl
        have h2 := hbdd T_b
        omega
      -- Collect disjoint images across `B ∈ S`!
      let piece : (B : DivComp) → B ∈ S → Finset ℕ := fun B hB =>
        (Finset.Icc 1 K).image (fun k => syrOdd (compRep B) (t₀ B hB + k))
      let X_L : Finset ℕ := S.attach.biUnion (fun B => piece B.1 B.2)
      have hdisj : Set.PairwiseDisjoint (S.attach : Set {B // B ∈ S}) (fun B => piece B.1 B.2) := by
        intro B₁ _ B₂ _ hne
        change Disjoint (piece B₁.1 B₁.2) (piece B₂.1 B₂.2)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨k₂, _, hx₂eq⟩ := Finset.mem_image.mp hx₂
        have h1 : inDivComp B₁.1 (syrOdd (compRep B₁.1) (t₀ B₁.1 B₁.2 + k₁)) :=
          (inDivComp_syrOdd_iff (compRep_inDivComp_43a B₁.1).1.1 _).mp (compRep_inDivComp_43a B₁.1)
        have h2 : inDivComp B₂.1 (syrOdd (compRep B₁.1) (t₀ B₁.1 B₁.2 + k₁)) := by
          rw [← hx₂eq]
          exact (inDivComp_syrOdd_iff (compRep_inDivComp_43a B₂.1).1.1 _).mp (compRep_inDivComp_43a B₂.1)
        exact hne (Subtype.ext (inDivComp_unique h1 h2))
      have hD_ge : ∑ x ∈ X_L, fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x) ≤ rawDiagonal L :=
        (rawDiagonal_summable_43a L).sum_le_tsum X_L fun x _ => fejerL2Sq_nonneg_43a L _
      have hsum_X : (K : ℝ) * (2 - δ) * F2S ≤ ∑ x ∈ X_L, fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x) := by
        dsimp [X_L]
        rw [Finset.sum_biUnion hdisj]
        have hpiece_ge : ∀ B : {B // B ∈ S},
            (K : ℝ) * ((2 - δ) * (divFlux B.1) ^ 2) ≤
              ∑ x ∈ piece B.1 B.2, fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x) := by
          intro B
          dsimp [piece]
          have hinj : Function.Injective (fun k : ℕ => syrOdd (compRep B.1) (t₀ B.1 B.2 + k)) :=
            fun k₁ k₂ h => by have := hray_inj B.1 h; omega
          rw [Finset.sum_image (fun k₁ _ k₂ _ h => hinj h)]
          calc (K : ℝ) * ((2 - δ) * (divFlux B.1) ^ 2)
              = ∑ _k ∈ Finset.Icc 1 K, (2 - δ) * (divFlux B.1) ^ 2 := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
            _ ≤ ∑ k ∈ Finset.Icc 1 K,
                  fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ (syrOdd (compRep B.1) (t₀ B.1 B.2 + k))) := by
                refine Finset.sum_le_sum fun k hk => ?_
                obtain ⟨hka, hkb⟩ := hband_k B.1 B.2 k hk
                exact hL_all B.1 B.2 L (le_trans (le_max_left _ _) hL_ge) _ hka hkb
        calc (K : ℝ) * (2 - δ) * F2S
            = ∑ B ∈ S.attach, (K : ℝ) * ((2 - δ) * (divFlux B.1) ^ 2) := by
              dsimp [F2S]
              rw [← Finset.sum_attach S (fun B => (divFlux B) ^ 2), Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ => by ring
          _ ≤ ∑ B ∈ S.attach, ∑ x ∈ piece B.1 B.2, fejerL2Sq L (fun ℓ => twistedDefectTerm ℓ x) :=
              Finset.sum_le_sum fun B _ => hpiece_ge B
      -- Divide by `Real.log L` and simplify!
      have hK_lo : ((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) - 1 ≤ (K : ℝ) := by
        have := Nat.lt_floor_add_one (((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2))
        linarith
      have hdiv_ge : (((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) - 1) * (2 - δ) * F2S / Real.log (L : ℝ) ≤
          rawDiagonal L / Real.log (L : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hlog_pos.le
        have h2mδ : 0 ≤ 2 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε * Real.log (3 / 2) / (4 * F2S))]
        calc (((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) - 1) * (2 - δ) * F2S
            ≤ (K : ℝ) * (2 - δ) * F2S :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_lo h2mδ) hF2S_pos.le
          _ ≤ rawDiagonal L := hsum_X.trans hD_ge
      have hsplit_lhs : (((b - a) * Real.log (L : ℝ) - Real.log 2) / Real.log (3 / 2) - 1) * (2 - δ) * F2S / Real.log (L : ℝ) =
          (2 - δ) * ((b - a) / Real.log (3 / 2)) * F2S -
            ((Real.log 2 / Real.log (3 / 2) + 1) * (2 - δ) * F2S) / Real.log (L : ℝ) := by
        field_simp [hlog32_pos.ne', hlog_pos.ne']; ring
      rw [hsplit_lhs] at hdiv_ge
      have hsub_err : ((Real.log 2 / Real.log (3 / 2) + 1) * (2 - δ) * F2S) / Real.log (L : ℝ) ≤ ε / 2 := by
        have hlog_gt2 : 2 * C_err / ε < Real.log (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_gt
        have hnum : (Real.log 2 / Real.log (3 / 2) + 1) * (2 - δ) * F2S ≤ C_err := by
          dsimp [C_err]
          have h1 : 0 ≤ Real.log 2 / Real.log (3 / 2) + 1 := by positivity
          calc (Real.log 2 / Real.log (3 / 2) + 1) * (2 - δ) * F2S
              = (Real.log 2 / Real.log (3 / 2) + 1) * ((2 - δ) * F2S) := by ring
            _ ≤ (Real.log 2 / Real.log (3 / 2) + 1) * (2 * F2S) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hF2S_pos.le) h1
        calc ((Real.log 2 / Real.log (3 / 2) + 1) * (2 - δ) * F2S) / Real.log (L : ℝ)
            ≤ C_err / Real.log (L : ℝ) := div_le_div_of_nonneg_right hnum hlog_pos.le
          _ ≤ C_err / (2 * C_err / ε) := div_le_div_of_nonneg_left hC_err_pos.le (by positivity) hlog_gt2.le
          _ = ε / 2 := by field_simp [hC_err_pos.ne', hε.ne']
      have hmain_err : (1 / (5 * Real.log (3 / 2))) * F2S - ε / 2 ≤ (2 - δ) * ((b - a) / Real.log (3 / 2)) * F2S := by
        have hba : b - a = 1 / 10 - 2 * θ := by dsimp [a, b]; ring
        rw [hba]
        have hθ_bd : θ ≤ ε * Real.log (3 / 2) / (16 * F2S) := min_le_right _ _
        have hδ_bd : δ ≤ ε * Real.log (3 / 2) / (4 * F2S) := min_le_right _ _
        have h1 : 4 * θ * F2S / Real.log (3 / 2) ≤ ε / 4 := by
          rw [div_le_iff₀ hlog32_pos]
          have := (le_div_iff₀ (by positivity : 0 < 16 * F2S)).mp hθ_bd
          linarith
        have h2 : δ * F2S / (10 * Real.log (3 / 2)) ≤ ε / 4 := by
          rw [div_le_iff₀ (by positivity)]
          have h2' := (le_div_iff₀ (by positivity : 0 < 4 * F2S)).mp hδ_bd
          have h3' : 0 ≤ ε * Real.log (3 / 2) := by positivity
          linarith
        have hexpand : (2 - δ) * ((1 / 10 - 2 * θ) / Real.log (3 / 2)) * F2S =
            (1 / (5 * Real.log (3 / 2))) * F2S -
              4 * θ * F2S / Real.log (3 / 2) -
              δ * F2S / (10 * Real.log (3 / 2)) +
              2 * δ * θ * F2S / Real.log (3 / 2) := by
          field_simp [hlog32_pos.ne']; ring
        rw [hexpand]
        have hpos : 0 ≤ 2 * δ * θ * F2S / Real.log (3 / 2) := by positivity
        linarith
      linarith
  have hfin_ereal : ∀ S : Finset DivComp,
      (((1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2) : ℝ) : EReal) ≤
        Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop := by
    intro S
    set c : ℝ := (1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2)
    have hle_eps : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤
        Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop := by
      intro ε hε
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hfin_ev S ε hε] with L hL
      exact EReal.coe_le_coe_iff.mpr hL
    by_contra hlt
    push Not at hlt
    -- `liminf < (c : EReal)` so there exists real `y` with `liminf < (y : EReal) < (c : EReal)`
    set li := Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop
    cases hli : li using EReal.rec with
    | bot =>
      have := hle_eps 1 one_pos
      rw [hli] at this
      exact not_le_of_gt (EReal.bot_lt_coe (c - 1)) this
    | top =>
      rw [hli] at hlt
      exact not_lt_of_ge le_top hlt
    | coe r =>
      rw [hli] at hlt
      have hr_lt : r < c := EReal.coe_lt_coe_iff.mp hlt
      have h1 := hle_eps ((c - r) / 2) (by linarith)
      rw [hli] at h1
      have h2 := EReal.coe_le_coe_iff.mp h1
      linarith
  -- Global lower bound from finite `S`!
  have hF2_summ : Summable (fun B : DivComp => (divFlux B) ^ 2) := by
    have hF_summ := divFlux_summable_and_tsum_eq.1
    refine (hF_summ.mul_left (∑' B' : DivComp, divFlux B')).of_nonneg_of_le (fun _ => sq_nonneg _) fun B => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hF_summ.le_tsum B fun _ _ => (divFlux_pos _).le) (divFlux_pos B).le
  have hglob_ev : ∀ ε > 0, ∀ᶠ L : ℕ in atTop,
      (1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) - ε ≤
        rawDiagonal L / Real.log (L : ℝ) := by
    intro ε hε
    have hhas := hF2_summ.hasSum
    rw [HasSum] at hhas
    have hmem := (Metric.tendsto_atTop.mp hhas) (ε * (5 * Real.log (3 / 2)) / 2) (by positivity)
    obtain ⟨S, hS⟩ := hmem
    have hS_dist := hS S le_rfl
    rw [Real.dist_eq] at hS_dist
    have hS_ge : (∑' B : DivComp, (divFlux B) ^ 2) - ε * (5 * Real.log (3 / 2)) / 2 ≤ ∑ B ∈ S, (divFlux B) ^ 2 := by
      linarith [(abs_lt.mp hS_dist).1]
    have hmul : (1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) - ε / 2 ≤
        (1 / (5 * Real.log (3 / 2))) * (∑ B ∈ S, (divFlux B) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hS_ge (by positivity : 0 ≤ 1 / (5 * Real.log (3 / 2)))
      have h2 : (1 / (5 * Real.log (3 / 2))) * ((∑' B : DivComp, (divFlux B) ^ 2) - ε * (5 * Real.log (3 / 2)) / 2) =
          (1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) - ε / 2 := by
        field_simp [hlog32_pos.ne']
      linarith
    filter_upwards [hfin_ev S (ε / 2) (by linarith)] with L hL
    linarith
  have hglob_ereal : (((1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2) : ℝ) : EReal) ≤
      Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop := by
    set c : ℝ := (1 / (5 * Real.log (3 / 2))) * (∑' B : DivComp, (divFlux B) ^ 2)
    have hle_eps : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤
        Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop := by
      intro ε hε
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hglob_ev ε hε] with L hL
      exact EReal.coe_le_coe_iff.mpr hL
    by_contra hlt
    push Not at hlt
    set li := Filter.liminf (fun L : ℕ => ((rawDiagonal L / Real.log (L : ℝ) : ℝ) : EReal)) atTop
    cases hli : li using EReal.rec with
    | bot =>
      have := hle_eps 1 one_pos
      rw [hli] at this
      exact not_le_of_gt (EReal.bot_lt_coe (c - 1)) this
    | top =>
      rw [hli] at hlt
      exact not_lt_of_ge le_top hlt
    | coe r =>
      rw [hli] at hlt
      have hr_lt : r < c := EReal.coe_lt_coe_iff.mp hlt
      have h1 := hle_eps ((c - r) / 2) (by linarith)
      rw [hli] at h1
      have h2 := EReal.coe_le_coe_iff.mp h1
      linarith
  exact ⟨fun S => ⟨hfin_ev S, hfin_ereal S⟩, hglob_ev, hglob_ereal⟩

end Pillar1TwoFreqAutocorrelation



/-!
## Section 2 — Pillar 2: Exact Remaining-Phase Edge-Integral Localization
(`d(x) = -log R_∞(x) ∈ [ε / L, B / L]`)
-/

section Pillar2RemainingPhaseLocalization

/-- Mellin exponent `s_ℓ := 1 - i τ_ℓ` associated to dyadic frequency `ℓ : ℤ`. -/
noncomputable def mellinExponent (ℓ : ℤ) : ℂ :=
  (1 : ℂ) - Complex.I * (dyadicFreq ℓ : ℂ)

/-- Remaining logarithmic defect phase `d(x) := -log R_∞(x)` on divergent odd integers `x`
(and `0` elsewhere). -/
noncomputable def remainingPhase (x : ℕ) : ℝ :=
  if x % 2 = 1 ∧ IsDivergentOrbit x then -Real.log (rDiscInf x) else 0

/-- Demodulated ray coefficient along a divergent ray `r_t = U^t r`:
`c_t(ℓ) := ω_ℓ^{-t} R_∞(r_t) (H_ℓ(r_t) + 1) / r_t`. -/
noncomputable def rayTwistedCoeff (ℓ : ℤ) (r t : ℕ) : ℂ :=
  (omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
    ((twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ))

/-- Remaining-phase triangular cut multiplier `λ_{ℓ, B, L}(x)` supported on divergent odd `x`:
`λ_{ℓ, B, L}(x) := s_ℓ * ∫ v in d(U x)..d(x), exp(s_ℓ (v - d(x))) * max(0, 1 - L v / B)`. -/
noncomputable def remainingPhaseCutLoss (B : ℝ) (L : ℕ) (ℓ : ℤ) (x : ℕ) : ℂ :=
  if x % 2 = 1 ∧ IsDivergentOrbit x ∧ 0 < B ∧ 0 < L then
    mellinExponent ℓ *
      ∫ v in remainingPhase (syr x)..remainingPhase x,
        Complex.exp (mellinExponent ℓ * ((v : ℂ) - (remainingPhase x : ℂ))) *
          ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)
  else 0

/-- Exact source-propagated closed kernel `J_{B, L}(ℓ) := -1 + (exp(s_ℓ B / L) - 1) / (s_ℓ B / L)`. -/
noncomputable def remainingPhaseClosedKernel (B : ℝ) (L : ℕ) (ℓ : ℤ) : ℂ :=
  if 0 < B ∧ 0 < L then
    -1 + (Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) - 1) /
      (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ))
  else 0

/-- Source-propagated remaining-phase localized defect `S_{ℓ, B, L}` driven by `λ_{ℓ, B, L}`. -/
noncomputable def remainingPhaseLocalizedDefect (B : ℝ) (L : ℕ) (ℓ : ℤ) : ℂ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if z % 2 = 1 ∧ IsDivergentOrbit z then
      ∑' k : ℕ, (omegaPhase ℓ) ^ (m + 1 + k) *
        ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) *
        remainingPhaseCutLoss B L ℓ (syrOdd z k)
    else 0

/-- Two-sided remaining-phase band multiplier supported strictly on `v ∈ [ε / L, B / L]`:
`λ_{ℓ, ε, B, L}(x) := s_ℓ * ∫ v in max d(U x) (ε/L)..max d(x) (ε/L), exp(s_ℓ (v - d(x))) * max(0, 1 - L v / B)`. -/
noncomputable def remainingPhaseBandCutLoss (ε B : ℝ) (L : ℕ) (ℓ : ℤ) (x : ℕ) : ℂ :=
  if x % 2 = 1 ∧ IsDivergentOrbit x ∧ 0 ≤ ε ∧ ε < B ∧ 0 < L then
    mellinExponent ℓ *
      ∫ v in max (remainingPhase (syr x)) (ε / (L : ℝ))..max (remainingPhase x) (ε / (L : ℝ)),
        Complex.exp (mellinExponent ℓ * ((v : ℂ) - (remainingPhase x : ℂ))) *
          ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)
  else 0

/-- Two-sided source-propagated remaining-phase band defect `S_{ℓ, [ε/L, B/L]}`. -/
noncomputable def remainingPhaseBandDefect (ε B : ℝ) (L : ℕ) (ℓ : ℤ) : ℂ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if z % 2 = 1 ∧ IsDivergentOrbit z then
      ∑' k : ℕ, (omegaPhase ℓ) ^ (m + 1 + k) *
        ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) *
        remainingPhaseBandCutLoss ε B L ℓ (syrOdd z k)
    else 0

private lemma mellinExponent_re_43a (ℓ : ℤ) : (mellinExponent ℓ).re = 1 := by
  unfold mellinExponent
  simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]

private lemma mellinExponent_im_43a (ℓ : ℤ) : (mellinExponent ℓ).im = -dyadicFreq ℓ := by
  unfold mellinExponent
  simp [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_im]

private lemma mellinExponent_ne_zero_43a (ℓ : ℤ) : mellinExponent ℓ ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [mellinExponent_re_43a, Complex.zero_re] at hre
  norm_num at hre

private lemma abs_dyadicFreq_le_norm_mellinExponent_43a (ℓ : ℤ) :
    |dyadicFreq ℓ| ≤ ‖mellinExponent ℓ‖ := by
  have h := Complex.abs_im_le_norm (mellinExponent ℓ)
  rw [mellinExponent_im_43a, abs_neg] at h
  exact h

private lemma norm_mellinExponent_le_43a (ℓ : ℤ) :
    ‖mellinExponent ℓ‖ ≤ 1 + |dyadicFreq ℓ| := by
  unfold mellinExponent
  calc ‖(1 : ℂ) - Complex.I * (dyadicFreq ℓ : ℂ)‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (dyadicFreq ℓ : ℂ)‖ := norm_sub_le _ _
    _ = 1 + |dyadicFreq ℓ| := by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_cexp_mellinExponent_mul_43a (ℓ : ℤ) (v : ℝ) :
    ‖Complex.exp (mellinExponent ℓ * (v : ℂ))‖ = Real.exp v := by
  rw [Complex.norm_exp, Complex.mul_re, mellinExponent_re_43a, mellinExponent_im_43a,
    Complex.ofReal_re, Complex.ofReal_im]
  congr 1; ring

private lemma isDivergentOrbit_syrOdd_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x)
    (k : ℕ) : IsDivergentOrbit (syrOdd x k) := by
  let B : DivComp := Quotient.mk divCompSetoid ⟨x, hx, hdiv⟩
  exact ((inDivComp_syrOdd_iff hx k).mp ⟨⟨hx, hdiv⟩, rfl⟩).1.2

private lemma rDiscInf_eq_rDisc_mul_syr_43a (x : ℕ) :
    rDiscInf x = rDisc x * rDiscInf (syr x) := by
  have h1 := rDiscInf_eq_rDiscProd_mul x 1
  have hprod : rDiscProd x 1 = rDisc x := by
    have h0 : syrOdd x 0 = x := rfl
    unfold rDiscProd; rw [Finset.prod_range_one, h0]
  have hs1 : syrOdd x 1 = syr x := by rw [syrOdd_succ_43a x 0]; rfl
  rwa [hprod, hs1] at h1

private lemma exp_quarter_le_two_43a : Real.exp ((1 : ℝ) / 4) ≤ 2 := by
  have hsq : Real.exp ((1 : ℝ) / 4) ^ 4 = Real.exp 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have he : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  by_contra hgt; push Not at hgt
  have hpow : (2 : ℝ) ^ 4 < Real.exp ((1 : ℝ) / 4) ^ 4 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  norm_num at hpow; linarith

private lemma fejerWeight_nonneg_of_abs_le_43a {L : ℕ} {ℓ : ℤ} (hℓ : |ℓ| ≤ (L : ℤ)) :
    0 ≤ fejerWeight L ℓ := by
  unfold fejerWeight
  split_ifs with hL0
  · exact le_rfl
  · have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast hℓ
    have h1 : 0 ≤ 1 - (|ℓ| : ℝ) / (L : ℝ) := by
      have := (div_le_one hLpos).mpr habs; linarith
    exact mul_nonneg (mul_nonneg (by positivity) h1) (fejerKernel_nonneg _ _)

private lemma cPhase_nat_pow_43a (θ : ℝ) (n : ℕ) :
    (cPhase θ) ^ n = cPhase ((n : ℝ) * θ) := by
  unfold cPhase; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma omegaPhase_ne_zero_43a (ℓ : ℤ) : omegaPhase ℓ ≠ 0 := by
  unfold omegaPhase cPhase; exact Complex.exp_ne_zero _

private lemma sourceL1Norm_summable_43a : Summable sourceL1Norm := by
  refine source_l1_first_moment_summable.of_nonneg_of_le sourceL1Norm_nonneg fun m => ?_
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa using mul_le_mul_of_nonneg_right h1 (sourceL1Norm_nonneg m)

private lemma omegaPhase_mul_dyadicPhase_eq_atomicPhase_43a (ℓ : ℤ) (m z : ℕ) :
    (omegaPhase ℓ) ^ (m + 1) * dyadicPhase ℓ (bernsteinHeight z) =
      cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) := by
  unfold omegaPhase dyadicPhase dyadicFreq atomicPhaseMod1 atomicPhase
  rw [cPhase_nat_pow_43a]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hfr : Int.fract ((Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2) =
      (Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2 -
        (⌊(Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2⌋ : ℝ) := rfl
  rw [hfr]
  set k : ℤ := ⌊(Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2⌋
  have harg : 2 * Real.pi * (ℓ : ℝ) *
        ((Real.log (bernsteinHeight z) - ((m + 1 : ℕ) : ℝ) * Real.log 3) / Real.log 2 - (k : ℝ)) =
      (((m + 1 : ℕ) : ℝ) * (-(2 * Real.pi * (ℓ : ℝ) / Real.log 2) * Real.log 3) +
        (2 * Real.pi * (ℓ : ℝ) / Real.log 2) * Real.log (bernsteinHeight z)) +
        2 * Real.pi * ((-ℓ * k : ℤ) : ℝ) := by
    push_cast; field_simp [hlog2_ne]; ring
  rw [harg, cPhase_add_43a, cPhase_two_pi_int_43a, mul_one, cPhase_add_43a]

private lemma rDiscInf_lt_one_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    rDiscInf x < 1 := by
  have hstep := rDiscInf_eq_rDisc_mul_syr_43a x
  have hle1 : rDiscInf (syr x) ≤ 1 := rDiscInf_le_one _
  have hpos_x : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hdisc_lt : rDisc x < 1 := by
    unfold rDisc
    rw [div_lt_one (by positivity)]
    linarith
  have hdisc_pos : 0 < rDisc x := by unfold rDisc; positivity
  have hs1 : syr x = syrOdd x 1 := by rw [syrOdd_succ_43a x 0]; rfl
  have hinf_pos : 0 < rDiscInf (syr x) := by
    rw [hs1]
    exact rDiscInf_pos_of_divergent (syrOdd_odd_43a hx 1) (isDivergentOrbit_syrOdd_43a hx hdiv 1)
  nlinarith

private lemma remainingPhase_eq_neg_log_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    remainingPhase x = -Real.log (rDiscInf x) := by
  unfold remainingPhase
  simp only [hx, hdiv, and_self, ↓reduceIte]

private lemma remainingPhase_pos_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    0 < remainingPhase x := by
  rw [remainingPhase_eq_neg_log_43a hx hdiv]
  have hpos := rDiscInf_pos_of_divergent hx hdiv
  have hlt := rDiscInf_lt_one_43a hx hdiv
  have hlog : Real.log (rDiscInf x) < 0 := Real.log_neg hpos hlt
  linarith

private lemma remainingPhase_nonneg_43a (x : ℕ) : 0 ≤ remainingPhase x := by
  by_cases h : x % 2 = 1 ∧ IsDivergentOrbit x
  · exact (remainingPhase_pos_43a h.1 h.2).le
  · unfold remainingPhase; simp [h]

private lemma remainingPhase_step_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    remainingPhase x - remainingPhase (syr x) = Real.log (1 + 1 / (3 * (x : ℝ))) := by
  have hs1 : syr x = syrOdd x 1 := by rw [syrOdd_succ_43a x 0]; rfl
  have hs_odd : syr x % 2 = 1 := hs1 ▸ syrOdd_odd_43a hx 1
  have hs_div : IsDivergentOrbit (syr x) := hs1 ▸ isDivergentOrbit_syrOdd_43a hx hdiv 1
  rw [remainingPhase_eq_neg_log_43a hx hdiv, remainingPhase_eq_neg_log_43a hs_odd hs_div]
  have hstep := rDiscInf_eq_rDisc_mul_syr_43a x
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hdpos : 0 < rDisc x := by unfold rDisc; positivity
  have hspos : 0 < rDiscInf (syr x) := rDiscInf_pos_of_divergent hs_odd hs_div
  rw [hstep, Real.log_mul hdpos.ne' hspos.ne']
  have hinv : (rDisc x)⁻¹ = 1 + 1 / (3 * (x : ℝ)) := by
    unfold rDisc
    field_simp [hxpos.ne', (show 3 * (x : ℝ) + 1 ≠ 0 by positivity)]
  rw [show -(Real.log (rDisc x) + Real.log (rDiscInf (syr x))) - -Real.log (rDiscInf (syr x)) =
      -Real.log (rDisc x) by ring, ← Real.log_inv, hinv]

private lemma remainingPhase_syr_lt_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    remainingPhase (syr x) < remainingPhase x := by
  have hstep := remainingPhase_step_43a hx hdiv
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlog : 0 < Real.log (1 + 1 / (3 * (x : ℝ))) := Real.log_pos (by linarith [show (0 : ℝ) < 1 / (3 * (x : ℝ)) by positivity])
  linarith

private lemma remainingPhase_tendsto_zero_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    Tendsto (fun k : ℕ => remainingPhase (syrOdd x k)) atTop (nhds 0) := by
  have hR1 : Tendsto (fun k : ℕ => rDiscInf (syrOdd x k)) atTop (nhds 1) :=
    rDiscInf_tendsto_one_of_divergent hx hdiv
  have hlog : Tendsto (fun k : ℕ => -Real.log (rDiscInf (syrOdd x k))) atTop (nhds (-Real.log 1)) :=
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hR1).neg
  rw [Real.log_one, neg_zero] at hlog
  refine hlog.congr fun k => ?_
  exact (remainingPhase_eq_neg_log_43a (syrOdd_odd_43a hx k)
    (isDivergentOrbit_syrOdd_43a hx hdiv k)).symm

private lemma remainingPhase_hasSum_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    HasSum (fun k : ℕ => Real.log (1 + 1 / (3 * (syrOdd x k : ℝ)))) (remainingPhase x) := by
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, Real.log (1 + 1 / (3 * (syrOdd x k : ℝ))) =
        remainingPhase x - remainingPhase (syrOdd x N) := by
    intro N
    induction N with
    | zero =>
      have h0 : syrOdd x 0 = x := rfl
      rw [h0]; simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hk_odd : syrOdd x k % 2 = 1 := syrOdd_odd_43a hx k
      have hk_div : IsDivergentOrbit (syrOdd x k) := isDivergentOrbit_syrOdd_43a hx hdiv k
      have hst := remainingPhase_step_43a hk_odd hk_div
      rw [syrOdd_succ_43a]
      linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hlim : Tendsto (fun N : ℕ => remainingPhase x - remainingPhase (syrOdd x N))
        atTop (nhds (remainingPhase x - 0)) :=
      tendsto_const_nhds.sub (remainingPhase_tendsto_zero_43a hx hdiv)
    rw [sub_zero] at hlim
    exact hlim.congr fun N => (hpart N).symm
  · intro k
    have hk_pos : (0 : ℝ) < (syrOdd x k : ℝ) := by
      have := syrOdd_odd_43a hx k; exact_mod_cast (show 0 < syrOdd x k by omega)
    exact Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / (3 * (syrOdd x k : ℝ)) by positivity])

private lemma remainingPhase_ge_inv_add_one_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    1 / ((x : ℝ) + 1) ≤ remainingPhase x := by
  have hsum := remainingPhase_hasSum_43a hx hdiv
  have hgeom : HasSum (fun k : ℕ => (1 / (3 * ((x : ℝ) + 1))) * ((2 : ℝ) / 3) ^ k)
      ((1 / (3 * ((x : ℝ) + 1))) * (1 - (2 : ℝ) / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hval : (1 / (3 * ((x : ℝ) + 1))) * (1 - (2 : ℝ) / 3)⁻¹ = 1 / ((x : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
    norm_num
  rw [hval] at hgeom
  refine hasSum_le (fun k => ?_) hgeom hsum
  have hk_odd : syrOdd x k % 2 = 1 := syrOdd_odd_43a hx k
  have hk_pos : (0 : ℝ) < (syrOdd x k : ℝ) := by exact_mod_cast (show 0 < syrOdd x k by omega)
  -- `log(1 + 1/(3y)) ≥ 1/(3y + 1)` via `1 - u⁻¹ ≤ log u` at `u = 1 + 1/(3y)`.
  have hlog_ge : 1 / (3 * (syrOdd x k : ℝ) + 1) ≤ Real.log (1 + 1 / (3 * (syrOdd x k : ℝ))) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (3 * (syrOdd x k : ℝ)) by positivity)
    have heq : 1 - (1 + 1 / (3 * (syrOdd x k : ℝ)))⁻¹ = 1 / (3 * (syrOdd x k : ℝ) + 1) := by
      field_simp [hk_pos.ne', (show 3 * (syrOdd x k : ℝ) + 1 ≠ 0 by positivity)]; ring
    linarith
  have hgrow := syrOdd_add_one_le_three_halves_pow_43a hx k
  have hden : 3 * (syrOdd x k : ℝ) + 1 ≤ 3 * (((3 : ℝ) / 2) ^ k * ((x : ℝ) + 1)) := by
    linarith
  have hden_pos : 0 < 3 * (syrOdd x k : ℝ) + 1 := by positivity
  calc (1 / (3 * ((x : ℝ) + 1))) * ((2 : ℝ) / 3) ^ k
      = 1 / (3 * (((3 : ℝ) / 2) ^ k * ((x : ℝ) + 1))) := by
        have h32 : ((3 : ℝ) / 2) ^ k ≠ 0 := by positivity
        have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
        have h23 : ((2 : ℝ) / 3) ^ k = (((3 : ℝ) / 2) ^ k)⁻¹ := by
          rw [← inv_pow]; congr 1; norm_num
        rw [h23]; field_simp [h32, hx1]
    _ ≤ 1 / (3 * (syrOdd x k : ℝ) + 1) := one_div_le_one_div_of_le hden_pos hden
    _ ≤ Real.log (1 + 1 / (3 * (syrOdd x k : ℝ))) := hlog_ge

private lemma remainingPhase_step_ratio_43a {x : ℕ} (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    (2 : ℝ) / 3 - 1 / (3 * (x : ℝ)) ≤ remainingPhase (syr x) / remainingPhase x := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hd_pos : 0 < remainingPhase x := remainingPhase_pos_43a hx hdiv
  have hstep := remainingPhase_step_43a hx hdiv
  have hge := remainingPhase_ge_inv_add_one_43a hx hdiv
  have hlog_le : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
    linarith
  have hdiff_le : (remainingPhase x - remainingPhase (syr x)) / remainingPhase x ≤
      (1 / (3 * (x : ℝ))) / (1 / ((x : ℝ) + 1)) := by
    rw [hstep]
    exact div_le_div₀ (by positivity) hlog_le (by positivity) hge
  have hsimp : (1 / (3 * (x : ℝ))) / (1 / ((x : ℝ) + 1)) = 1 / 3 + 1 / (3 * (x : ℝ)) := by
    field_simp [hxpos.ne', (show (x : ℝ) + 1 ≠ 0 by positivity)]
  have hdiv_sub : (remainingPhase x - remainingPhase (syr x)) / remainingPhase x =
      1 - remainingPhase (syr x) / remainingPhase x := by
    rw [sub_div, div_self hd_pos.ne']
  linarith

private lemma integral_cexp_mellin_eq_43a (ℓ : ℤ) (a b : ℝ) :
    mellinExponent ℓ *
        ∫ v in a..b, Complex.exp (mellinExponent ℓ * ((v : ℂ) - (b : ℂ))) =
      1 - Complex.exp (mellinExponent ℓ * ((a : ℂ) - (b : ℂ))) := by
  let s := mellinExponent ℓ
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (s * ((t : ℂ) - (b : ℂ))))
        (s * Complex.exp (s * ((v : ℂ) - (b : ℂ)))) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) - (b : ℂ)) (1 : ℂ) v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).sub_const (b : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => s * ((t : ℂ) - (b : ℂ))) (s * 1) v := h1.const_mul s
    have h3 := h2.cexp
    simpa [mul_comm, mul_one] using h3
  have hint : IntervalIntegrable
      (fun v : ℝ => s * Complex.exp (s * ((v : ℂ) - (b : ℂ)))) MeasureTheory.volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [s, sub_self, mul_zero, Complex.exp_zero] using hftc

private lemma twistedLoss_eq_edge_integral_43a (ℓ : ℤ) {x : ℕ}
    (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    twistedLoss ℓ x =
      mellinExponent ℓ *
        ∫ v in remainingPhase (syr x)..remainingPhase x,
          Complex.exp (mellinExponent ℓ * ((v : ℂ) - (remainingPhase x : ℂ))) := by
  rw [integral_cexp_mellin_eq_43a]
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hstep := remainingPhase_step_43a hx hdiv
  have hsub : ((remainingPhase (syr x) : ℂ) - (remainingPhase x : ℂ)) =
      -((Real.log (1 + 1 / (3 * (x : ℝ))) : ℝ) : ℂ) := by
    rw [← hstep]; push_cast; ring
  rw [hsub]
  unfold twistedLoss mellinExponent cPhase
  have hexp_split :
      Complex.exp (((1 : ℂ) - Complex.I * (dyadicFreq ℓ : ℂ)) *
          -((Real.log (1 + 1 / (3 * (x : ℝ))) : ℝ) : ℂ)) =
        Complex.exp (-((Real.log (1 + 1 / (3 * (x : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_split]
  congr 1
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
    Real.exp_log (by positivity : 0 < 1 + 1 / (3 * (x : ℝ)))]
  congr 1
  field_simp [hxpos.ne', (show 3 * (x : ℝ) + 1 ≠ 0 by positivity)]

/-- **Pillar 2.1 (`remainingPhase_series_and_edge_integral`):**
For every divergent odd integer `x`, the remaining phase `d(x) = -log R_∞(x)` satisfies:
1. Exact positive series `HasSum (fun k => log (1 + 1 / (3 U^k x))) d(x)` and `0 < d(x)`;
2. Exact step difference `d(x) - d(U x) = log (1 + 1 / (3x))`;
3. Unconditional lower bound `1 / (x + 1) ≤ d(x)` and step-ratio floor
   `2/3 - 1/(3x) ≤ d(U x) / d(x)`;
4. Exact edge-integral representation
   `twistedLoss ℓ x = s_ℓ * ∫ v in d(U x)..d(x), exp(s_ℓ (v - d(x)))` for all `ℓ : ℤ`. -/
theorem remainingPhase_series_and_edge_integral {x : ℕ}
    (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) :
    0 < remainingPhase x ∧
    HasSum (fun k : ℕ => Real.log (1 + 1 / (3 * (syrOdd x k : ℝ)))) (remainingPhase x) ∧
    remainingPhase x - remainingPhase (syr x) = Real.log (1 + 1 / (3 * (x : ℝ))) ∧
    1 / ((x : ℝ) + 1) ≤ remainingPhase x ∧
    (2 : ℝ) / 3 - 1 / (3 * (x : ℝ)) ≤ remainingPhase (syr x) / remainingPhase x ∧
    ∀ ℓ : ℤ,
      twistedLoss ℓ x =
        mellinExponent ℓ *
          ∫ v in remainingPhase (syr x)..remainingPhase x,
            Complex.exp (mellinExponent ℓ * ((v : ℂ) - (remainingPhase x : ℂ))) :=
  ⟨remainingPhase_pos_43a hx hdiv,
   remainingPhase_hasSum_43a hx hdiv,
   remainingPhase_step_43a hx hdiv,
   remainingPhase_ge_inv_add_one_43a hx hdiv,
   remainingPhase_step_ratio_43a hx hdiv,
   fun ℓ => twistedLoss_eq_edge_integral_43a ℓ hx hdiv⟩

private lemma dyadicPhase_syrOdd_eq_43a (ℓ : ℤ) {x : ℕ}
    (hx : x % 2 = 1) (hdiv : IsDivergentOrbit x) (k : ℕ) :
    dyadicPhase ℓ (syrOdd x k : ℝ) =
      (omegaPhase ℓ) ^ (-(k : ℤ)) * dyadicPhase ℓ (bernsteinHeight x) *
        Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd x k) : ℂ)) := by
  have hk_odd : syrOdd x k % 2 = 1 := syrOdd_odd_43a hx k
  have hk_div : IsDivergentOrbit (syrOdd x k) := isDivergentOrbit_syrOdd_43a hx hdiv k
  have hk_pos : (0 : ℝ) < (syrOdd x k : ℝ) := by exact_mod_cast (show 0 < syrOdd x k by omega)
  have hR_pos : 0 < rDiscInf (syrOdd x k) := rDiscInf_pos_of_divergent hk_odd hk_div
  have hRx_pos : 0 < rDiscInf x := rDiscInf_pos_of_divergent hx hdiv
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hQ_pos : 0 < bernsteinHeight x := by unfold bernsteinHeight; positivity
  have hiter := bernsteinHeight_iter hx hdiv k
  have hxk_eq : (syrOdd x k : ℝ) * (2 : ℝ) ^ syrValSum x k =
      (3 : ℝ) ^ k * bernsteinHeight x * rDiscInf (syrOdd x k) := by
    have hbh : (syrOdd x k : ℝ) = bernsteinHeight (syrOdd x k) * rDiscInf (syrOdd x k) := by
      unfold bernsteinHeight; field_simp [hR_pos.ne']
    rw [hbh, hiter]
    have h2ne : (2 : ℝ) ^ syrValSum x k ≠ 0 := by positivity
    field_simp [h2ne]
  have h2_inv : dyadicPhase ℓ ((syrOdd x k : ℝ) * (2 : ℝ) ^ syrValSum x k) =
      dyadicPhase ℓ (syrOdd x k : ℝ) := by
    rw [mul_comm]
    exact dyadic_phase_mul_two_pow_invariant ℓ (syrValSum x k) hk_pos
  rw [← h2_inv, hxk_eq]
  unfold dyadicPhase omegaPhase cPhase
  rw [Real.log_mul (by positivity) hR_pos.ne', Real.log_mul (by positivity) hQ_pos.ne',
    Real.log_pow, remainingPhase_eq_neg_log_43a hk_odd hk_div]
  rw [← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ray_telescoping_identity_43a (ℓ : ℤ) {r : ℕ}
    (hr : r % 2 = 1) (hdiv : IsDivergentOrbit r) (t : ℕ) :
    twistedDefectTerm ℓ (syrOdd r t) =
      dyadicPhase ℓ (bernsteinHeight r) * rayTwistedCoeff ℓ r t *
        (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) -
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (t + 1)) : ℂ))) := by
  have ht_odd : syrOdd r t % 2 = 1 := syrOdd_odd_43a hr t
  have ht_div : IsDivergentOrbit (syrOdd r t) := isDivergentOrbit_syrOdd_43a hr hdiv t
  have hR_pos : 0 < rDiscInf (syrOdd r t) := rDiscInf_pos_of_divergent ht_odd ht_div
  have hR_ne : (rDiscInf (syrOdd r t) : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
  have hR_inv : (rDiscInf (syrOdd r t) : ℂ)⁻¹ = Complex.exp (remainingPhase (syrOdd r t) : ℂ) := by
    rw [remainingPhase_eq_neg_log_43a ht_odd ht_div, Complex.ofReal_neg, Complex.exp_neg,
      ← Complex.ofReal_exp, Real.exp_log hR_pos]
  have hsuc : syrOdd r (t + 1) = syr (syrOdd r t) := syrOdd_succ_43a r t
  have hloss := twistedLoss_eq_edge_integral_43a ℓ ht_odd ht_div
  rw [integral_cexp_mellin_eq_43a] at hloss
  have hdiff : Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) *
      twistedLoss ℓ (syrOdd r t) =
      Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) -
      Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (t + 1)) : ℂ)) := by
    rw [hloss, hsuc, mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  have hexp_split :
      Complex.exp (remainingPhase (syrOdd r t) : ℂ) *
        Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd r t) : ℂ)) =
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; unfold mellinExponent; ring
  unfold twistedDefectTerm rayTwistedCoeff
  simp only [ht_odd, ↓reduceIte]
  rw [dyadicPhase_syrOdd_eq_43a ℓ hr hdiv t, ← hdiff]
  calc ((twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ)) *
        ((omegaPhase ℓ) ^ (-(t : ℤ)) * dyadicPhase ℓ (bernsteinHeight r) *
          Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd r t) : ℂ))) *
        twistedLoss ℓ (syrOdd r t)
      = dyadicPhase ℓ (bernsteinHeight r) *
          ((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            ((twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ))) *
          (((rDiscInf (syrOdd r t) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd r t) : ℂ))) *
            twistedLoss ℓ (syrOdd r t)) := by
        field_simp [hR_ne]
    _ = dyadicPhase ℓ (bernsteinHeight r) *
          ((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            ((twistedTrace ℓ (syrOdd r t) + 1) / (syrOdd r t : ℂ))) *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) *
            twistedLoss ℓ (syrOdd r t)) := by
        rw [hR_inv, hexp_split]

private lemma simultaneous_dirichlet_2d_43a (θ₀ θ₁ : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ 2 ∧
      distToInt ((q : ℝ) * θ₀) < 1 / (Q : ℝ) ∧ distToInt ((q : ℝ) * θ₁) < 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let box : Fin (Q ^ 2 + 1) → Fin Q × Fin Q := fun k =>
    (⟨Nat.floor ((Q : ℝ) * Int.fract ((k.1 : ℝ) * θ₀)),
      Nat.floor_lt (by positivity) |>.mpr (by
        have hlt := Int.fract_lt_one ((k.1 : ℝ) * θ₀)
        nlinarith)⟩,
     ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.1 : ℝ) * θ₁)),
      Nat.floor_lt (by positivity) |>.mpr (by
        have hlt := Int.fract_lt_one ((k.1 : ℝ) * θ₁)
        nlinarith)⟩)
  have hcard : Fintype.card (Fin Q × Fin Q) < Fintype.card (Fin (Q ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm heq.symm (by omega)
  let q : ℕ := k₂.1 - k₁.1
  have hq1 : 1 ≤ q := by omega
  have hqle : q ≤ Q ^ 2 := by omega
  have hdist_one : ∀ θ : ℝ,
      Nat.floor ((Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ)) =
      Nat.floor ((Q : ℝ) * Int.fract ((k₂.1 : ℝ) * θ)) →
      distToInt ((q : ℝ) * θ) < 1 / (Q : ℝ) := by
    intro θ hfl
    set m := Nat.floor ((Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ))
    have h1_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ) :=
      Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have h1_hi : (Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract ((k₂.1 : ℝ) * θ) := by
      rw [hfl]; exact Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have h2_hi : (Q : ℝ) * Int.fract ((k₂.1 : ℝ) * θ) < (m : ℝ) + 1 := by
      rw [hfl]; exact Nat.lt_floor_add_one _
    have hdiff_lt : |(Q : ℝ) * (Int.fract ((k₂.1 : ℝ) * θ) - Int.fract ((k₁.1 : ℝ) * θ))| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have habs_lt : |Int.fract ((k₂.1 : ℝ) * θ) - Int.fract ((k₁.1 : ℝ) * θ)| < 1 / (Q : ℝ) := by
      rw [abs_mul, abs_of_pos hQpos] at hdiff_lt
      rw [lt_div_iff₀ hQpos]; linarith
    have hq_cast : (q : ℝ) = (k₂.1 : ℝ) - (k₁.1 : ℝ) := by
      dsimp [q]; rw [Nat.cast_sub hlt.le]
    let z : ℤ := ⌊(k₂.1 : ℝ) * θ⌋ - ⌊(k₁.1 : ℝ) * θ⌋
    have hsub_eq : (q : ℝ) * θ - (z : ℝ) =
        Int.fract ((k₂.1 : ℝ) * θ) - Int.fract ((k₁.1 : ℝ) * θ) := by
      rw [hq_cast]; dsimp [z]; rw [Int.fract, Int.fract]; push_cast; ring
    exact lt_of_le_of_lt (distToInt_le_abs_sub_int ((q : ℝ) * θ) z) (by rwa [hsub_eq])
  have hfl0 : Nat.floor ((Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ₀)) =
      Nat.floor ((Q : ℝ) * Int.fract ((k₂.1 : ℝ) * θ₀)) := by
    have := congr_arg (fun p => p.1.1) heq; exact this
  have hfl1 : Nat.floor ((Q : ℝ) * Int.fract ((k₁.1 : ℝ) * θ₁)) =
      Nat.floor ((Q : ℝ) * Int.fract ((k₂.1 : ℝ) * θ₁)) := by
    have := congr_arg (fun p => p.2.1) heq; exact this
  exact ⟨q, hq1, hqle, hdist_one θ₀ hfl0, hdist_one θ₁ hfl1⟩

private lemma exists_resonant_aligning_single_clean_43a (B : DivComp) (N : ℤ) {η : ℝ} (hη : 0 < η) :
    ∃ ℓ : ℤ, N ≤ ℓ ∧ ℓ ∈ resonantFreqSet ∧
      distToInt ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep B)) / Real.log 2)) < η := by
  let θ : Fin 2 → ℝ := Fin.cases
    (Real.log 3 / Real.log 2)
    (fun _ => Real.log (bernsteinHeight (compRep B)) / Real.log 2)
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let M : ℕ := max 2 N.toNat
  let δ : ℝ := min η ((Real.log (4 / 3) / Real.log 2) / ((M : ℝ) ^ 9))
  have hδ_pos : 0 < δ := lt_min hη (by positivity)
  let C : ℝ := Real.log 3 + 8
  have hC_pos : 0 < C := by
    have : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    dsimp [C]; positivity
  let Q₀ : ℕ := max 2 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil (C ^ 4) + 1))
  have hQ0_ge2 : 2 ≤ Q₀ := le_max_left _ _
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hQ0_inv_lt : 1 / (Q₀ : ℝ) < δ := by
    have h1 : (Nat.ceil (1 / δ) + 1 : ℕ) ≤ Q₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : 1 / δ < (Q₀ : ℝ) := by
      have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (Q₀ : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_lt_iff₀ hQ0_pos]
    have hm := mul_lt_mul_of_pos_right h2 hδ_pos
    rw [one_div_mul_cancel hδ_pos.ne'] at hm
    linarith
  have hQ0_log : (Real.log (2 + ((Q₀ : ℝ) ^ (2 : ℕ)))) ^ 2 < (Q₀ : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (show 1 ≤ Q₀ by omega)
    have hQ2_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ (2 : ℕ) := one_le_pow₀ hQ1
    have hlog_le : Real.log (2 + (Q₀ : ℝ) ^ (2 : ℕ)) ≤ C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log (2 + (Q₀ : ℝ) ^ (2 : ℕ)) ≤ Real.log (3 * (Q₀ : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have hlogQ : Real.log (Q₀ : ℝ) ≤ 4 * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by
        have h4 := Real.log_le_sub_one_of_pos (show 0 < (Q₀ : ℝ) ^ ((1 : ℝ) / 4) by positivity)
        rw [Real.log_rpow hQ0_pos] at h4
        linarith
      have hrp1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hQ1 (by norm_num)
      have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      have hlog3_le : Real.log 3 ≤ Real.log 3 * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith
      push_cast at h1
      dsimp [C]; nlinarith
    have hQ_gt_C4 : C ^ 4 < (Q₀ : ℝ) := by
      have h1 : (Nat.ceil (C ^ 4) + 1 : ℕ) ≤ Q₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hceil : C ^ 4 ≤ (Nat.ceil (C ^ 4) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (C ^ 4) : ℝ) + 1 ≤ (Q₀ : ℝ) := by exact_mod_cast h1
      linarith
    have hC2 : C ^ 2 < (Q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (C ^ 2) ^ (2 : ℕ) < ((Q₀ : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((Q₀ : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hQ0_pos.le]
        norm_num; linarith
      nlinarith [Real.rpow_nonneg hQ0_pos.le ((1 : ℝ) / 2)]
    have hnn : 0 ≤ Real.log (2 + (Q₀ : ℝ) ^ (2 : ℕ)) := Real.log_nonneg (by linarith)
    calc (Real.log (2 + (Q₀ : ℝ) ^ (2 : ℕ))) ^ 2
        ≤ (C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith
      _ = C ^ 2 * ((Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ = C ^ 2 * (Q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast ((Q₀ : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hQ0_pos.le]
          norm_num
      _ < (Q₀ : ℝ) ^ ((1 : ℝ) / 2) * (Q₀ : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_lt_mul_of_pos_right hC2 (Real.rpow_pos_of_pos hQ0_pos _)
      _ = (Q₀ : ℝ) := by
          rw [← Real.rpow_add hQ0_pos]; norm_num
  obtain ⟨q, hq1, hq_le, hdir0, hdir1⟩ := simultaneous_dirichlet_2d_43a
    (Real.log 3 / Real.log 2) (Real.log (bernsteinHeight (compRep B)) / Real.log 2) (show 1 ≤ Q₀ by omega)
  have hq_geM : M ≤ q := by
    by_contra hlt
    push Not at hlt
    have hsep := distToInt_mul_log2_three_ge_pow_nine (j := (q : ℤ)) (by omega)
    have hcast : ((q : ℤ) : ℝ) = (q : ℝ) := by simp
    have hnat : (q : ℤ).natAbs = q := Int.natAbs_natCast q
    rw [hcast, hnat] at hsep
    have hpow_le : (q : ℝ) ^ 9 ≤ (M : ℝ) ^ 9 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlt.le) 9
    have hlow : (Real.log (4 / 3) / Real.log 2) / (M : ℝ) ^ 9 ≤
        (Real.log (4 / 3) / Real.log 2) / (q : ℝ) ^ 9 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    have hδ_le : δ ≤ (Real.log (4 / 3) / Real.log 2) / (M : ℝ) ^ 9 := min_le_right _ _
    linarith
  refine ⟨(q : ℤ), ?_, ?_, ?_⟩
  · have : N.toNat ≤ q := le_trans (le_max_right _ _) hq_geM
    omega
  · unfold resonantFreqSet
    refine ⟨by omega, ?_⟩
    have hq_leR : (q : ℝ) ≤ (Q₀ : ℝ) ^ (2 : ℕ) := by exact_mod_cast hq_le
    have hlog_mono : Real.log (2 + (q : ℝ)) ≤ Real.log (2 + (Q₀ : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_pos : 0 < Real.log (2 + (q : ℝ)) :=
      Real.log_pos (by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity])
    have hsq_lt : (Real.log (2 + (q : ℝ))) ^ 2 < (Q₀ : ℝ) := by nlinarith
    have hinv_le : 1 / (Q₀ : ℝ) ≤ 1 / (Real.log (2 + (q : ℝ))) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlog_pos) hsq_lt.le
    have hcast : ((q : ℤ) : ℝ) = (q : ℝ) := by simp
    have hnatAbs : (q : ℤ).natAbs = q := Int.natAbs_natCast q
    simpa only [hcast, hnatAbs] using lt_of_lt_of_le hdir0 hinv_le
  · have hcast : ((q : ℤ) : ℝ) = (q : ℝ) := by simp
    rw [hcast]
    exact lt_of_lt_of_le (lt_trans hdir1 hQ0_inv_lt) (min_le_left _ _)

/-- **Pillar 2.2 (`divergent_ray_telescoping_and_tail_overshoot`):**
For every divergent component `B` with basepoint `r = compRep B`:
1. Exact ray telescoping for every `ℓ : ℤ` and `t : ℕ`:
   `twistedDefectTerm ℓ (U^t r) = Q(r)^{i τ_ℓ} * c_t(ℓ) * (exp(s_ℓ d_t) - exp(s_ℓ d_{t+1}))`,
   where `c_t(ℓ) = rayTwistedCoeff ℓ r t → compAmplitude B r (omegaPhase ℓ)` uniformly in `ℓ : ℤ`.
2. Unconditional `-(3/2 - o(1)) F_B` ray-tail overshoot: for every `ε > 0` and `N : ℤ`, there
   exist an aligning resonant frequency `ℓ ∈ resonantFreqSet` (`N ≤ ℓ`) and a tail cutoff `T : ℕ`
   with `d(U^T r) ≤ π / τ_ℓ` such that the ray tail `∑'_{k : ℕ} twistedDefectTerm ℓ (U^{T+k} r)`
   is summable and satisfies
   `(∑' k : ℕ, twistedDefectTerm ℓ (syrOdd r (T + k))).re ≤ -((3 : ℝ) / 2 - ε) * divFlux B`,
   explicitly showing how the ray tail overshoots `-F_B` despite `Re(λ_ℓ(x)) > 0` everywhere. -/
theorem divergent_ray_telescoping_and_tail_overshoot (B : DivComp) :
    let r := compRep B
    (∀ (ℓ : ℤ) (t : ℕ),
      twistedDefectTerm ℓ (syrOdd r t) =
        dyadicPhase ℓ (bernsteinHeight r) * rayTwistedCoeff ℓ r t *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) -
            Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (t + 1)) : ℂ)))) ∧
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ ℓ : ℤ,
      ‖rayTwistedCoeff ℓ r t - compAmplitude B r (omegaPhase ℓ)‖ < ε) ∧
    (∀ ε > 0, ∀ N : ℤ, ∃ (ℓ : ℤ) (T : ℕ),
      N ≤ ℓ ∧ ℓ ∈ resonantFreqSet ∧ 0 < dyadicFreq ℓ ∧
      remainingPhase (syrOdd r T) ≤ Real.pi / dyadicFreq ℓ ∧
      Summable (fun k : ℕ => twistedDefectTerm ℓ (syrOdd r (T + k))) ∧
      (∑' k : ℕ, twistedDefectTerm ℓ (syrOdd r (T + k))).re ≤
        -((3 : ℝ) / 2 - ε) * divFlux B) := by
  intro r
  have hr : inDivComp B r := compRep_inDivComp_43a B
  have hr_odd : r % 2 = 1 := hr.1.1
  have hr_div : IsDivergentOrbit r := hr.1.2
  have hR_pos : 0 < rDiscInf r := rDiscInf_pos_of_divergent hr_odd hr_div
  have hFB_pos : 0 < divFlux B := divFlux_pos B
  have htele : ∀ (ℓ : ℤ) (t : ℕ),
      twistedDefectTerm ℓ (syrOdd r t) =
        dyadicPhase ℓ (bernsteinHeight r) * rayTwistedCoeff ℓ r t *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r t) : ℂ)) -
            Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (t + 1)) : ℂ))) :=
    fun ℓ t => ray_telescoping_identity_43a ℓ hr_odd hr_div t
  have hunif : ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ ℓ : ℤ,
      ‖rayTwistedCoeff ℓ r t - compAmplitude B r (omegaPhase ℓ)‖ < ε := by
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := (divergent_ray_uniform_twisted_resonance B hr).1 (ε / 2) (by linarith)
    have htop := (divergent_syrIter_tendsto_atTop.2.1 r hr_odd hr_div).2
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp htop)) (2 / ε + 1))
    refine ⟨max T₁ T₂, fun t ht ℓ => ?_⟩
    have h1 := hT₁ t (le_trans (le_max_left _ _) ht) ℓ
    have h2 : (2 / ε + 1 : ℝ) ≤ (syrOdd r t : ℝ) := hT₂ t (le_trans (le_max_right _ _) ht)
    have hrt_pos : (0 : ℝ) < (syrOdd r t : ℝ) := by
      have := syrOdd_odd_43a hr_odd t; exact_mod_cast (show 0 < syrOdd r t by omega)
    have hdiff : rayTwistedCoeff ℓ r t - compAmplitude B r (omegaPhase ℓ) =
        ((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
          (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
          compAmplitude B r (omegaPhase ℓ)) +
        (omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) * (1 / (syrOdd r t : ℂ)) := by
      unfold rayTwistedCoeff; ring
    rw [hdiff]
    have hinv_lt : 1 / (syrOdd r t : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hrt_pos]
      have hgt : 2 / ε < (syrOdd r t : ℝ) := by linarith
      have hm := mul_lt_mul_of_pos_left hgt (show 0 < ε / 2 by linarith)
      have hsimp : ε / 2 * (2 / ε) = 1 := by field_simp [hε.ne']
      linarith
    have hextra : ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
        (1 / (syrOdd r t : ℂ))‖ < ε / 2 := by
      rw [norm_mul, norm_mul, norm_zpow, omegaPhase_norm, one_zpow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rDiscInf_nonneg _),
        norm_div, norm_one, Complex.norm_natCast]
      calc rDiscInf (syrOdd r t) * (1 / (syrOdd r t : ℝ))
          ≤ 1 * (1 / (syrOdd r t : ℝ)) :=
            mul_le_mul_of_nonneg_right (rDiscInf_le_one _) (by positivity)
        _ = 1 / (syrOdd r t : ℝ) := one_mul _
        _ < ε / 2 := hinv_lt
    calc ‖((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
            compAmplitude B r (omegaPhase ℓ)) +
          (omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) * (1 / (syrOdd r t : ℂ))‖
        ≤ ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
            (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
            compAmplitude B r (omegaPhase ℓ)‖ +
          ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) * (1 / (syrOdd r t : ℂ))‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 hextra
      _ = ε := add_halves ε
  -- Part 3: Unconditional `-(3/2 - ε) F_B` ray-tail overshoot!
  refine ⟨htele, hunif, ?_⟩
  intro ε_orig hε_orig N
  let ε : ℝ := min ε_orig 1
  have hε : 0 < ε := lt_min hε_orig one_pos
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_le_orig : ε ≤ ε_orig := min_le_left _ _
  -- Budget: error split into 4 pieces of `ε * F_B / 4`:
  -- (a) ray-coefficient error: `δ_c * (10 / rDiscInf r) < ε * F_B / 4`
  -- (b) amplitude + phase error: `‖compFourierCoeff B ℓ - divFlux B‖ * 3 < ε * F_B / 4`
  -- (c) `cos(τ_ℓ d_T)` lower error from `1 / (3 r_{T-1})`: `π / (3 r_{T-1}) * F_B < ε * F_B / 4`
  -- (d) `exp(d_T) ≥ 1`, and `d_T ≤ 1/2` so `(1 + τ_ℓ) d_T ≤ 1 + π < 5`.
  have hδc_pos : 0 < ε * divFlux B * rDiscInf r / 40 := by positivity
  obtain ⟨T₁, hT₁⟩ := hunif (ε * divFlux B * rDiscInf r / 40) hδc_pos
  have htop := (divergent_syrIter_tendsto_atTop.2.1 r hr_odd hr_div).2
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop.comp htop)) (4 * Real.pi / ε + 1))
  have hd_zero := remainingPhase_tendsto_zero_43a hr_odd hr_div
  obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp hd_zero) (1 / 2) (by norm_num)
  let T₀ : ℕ := max (max T₁ T₂) (max T₃ 1)
  -- Amplitude bound for `compAmplitude B r` at `w = 1`
  obtain ⟨C_A, hC_A_nn, hC_A_lip⟩ := compAmplitude_sub_divFlux_le_eps_43a B hr
    (show 0 < ε * divFlux B / 32 by positivity)
  have hC_A_pos : 0 < C_A + 1 := by linarith
  have hcomp_one : compAmplitude B r 1 = (divFlux B : ℂ) :=
    (compAmplitude_one_eq_divFlux B r).1
  -- Alignment tolerance `η > 0` for `distToInt (ℓ log₂ Q(r)) < η` and `‖1 - ω_ℓ‖`
  let η : ℝ := min (1 / 4) (ε / (12 * (2 * Real.pi)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hdT0_pos : 0 < remainingPhase (syrOdd r T₀) :=
    remainingPhase_pos_43a (syrOdd_odd_43a hr_odd T₀) (isDivergentOrbit_syrOdd_43a hr_odd hr_div T₀)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let N_freq : ℕ := Nat.ceil (Real.log 2 / (2 * remainingPhase (syrOdd r T₀))) + 2
  let M_log : ℝ := Real.sqrt (64 * Real.pi * (C_A + 1) / (ε * divFlux B)) + 1
  let N_amp : ℕ := Nat.ceil (Real.exp M_log) + 2
  let N_big : ℤ := max N (max (N_freq : ℤ) (N_amp : ℤ))
  obtain ⟨ℓ, hℓ_ge, hℓ_res, hℓ_align⟩ := exists_resonant_aligning_single_clean_43a B N_big hη_pos
  have hℓ_geN : N ≤ ℓ := le_trans (le_max_left _ _) hℓ_ge
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : (2 : ℤ) ≤ ℓ := by
      have h1 : (N_freq : ℤ) ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ_ge
      have h2 : 2 ≤ N_freq := by dsimp [N_freq]; omega
      omega
    exact_mod_cast (show (0 : ℤ) < ℓ by omega)
  have hτ_pos : 0 < dyadicFreq ℓ := by
    unfold dyadicFreq; positivity
  have hpi_div_lt : Real.pi / dyadicFreq ℓ < remainingPhase (syrOdd r T₀) := by
    have h1 : (N_freq : ℤ) ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ_ge
    have hℓ_gt : Real.log 2 / (2 * remainingPhase (syrOdd r T₀)) < (ℓ : ℝ) := by
      have hceil : Real.log 2 / (2 * remainingPhase (syrOdd r T₀)) ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (Real.log 2 / (2 * remainingPhase (syrOdd r T₀))) : ℝ) + 2 ≤ (ℓ : ℝ) := by
        exact_mod_cast h1
      linarith
    have hτ_eq : Real.pi / dyadicFreq ℓ = Real.log 2 / (2 * (ℓ : ℝ)) := by
      unfold dyadicFreq
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne, hlog2_pos.ne', hℓ_pos.ne']
    rw [hτ_eq, div_lt_iff₀ (by positivity)]
    have hm := mul_lt_mul_of_pos_right hℓ_gt (show 0 < 2 * remainingPhase (syrOdd r T₀) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hm
    linarith
  -- Choose the FIRST `T` with `d(U^T r) ≤ π / τ_ℓ`!
  have hex_T : ∃ t : ℕ, remainingPhase (syrOdd r t) ≤ Real.pi / dyadicFreq ℓ := by
    obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp hd_zero) (Real.pi / dyadicFreq ℓ) (by positivity)
    refine ⟨t, ?_⟩
    have hdist := ht t le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (remainingPhase_nonneg_43a _)] at hdist
    exact hdist.le
  classical
  let T : ℕ := Nat.find hex_T
  have hT_le : remainingPhase (syrOdd r T) ≤ Real.pi / dyadicFreq ℓ := Nat.find_spec hex_T
  have hT_gt_T0 : T₀ < T := by
    by_contra hle
    push Not at hle
    -- `d` is strictly decreasing along the ray, so `T ≤ T₀ → d(U^{T₀} r) ≤ d(U^T r) ≤ π / τ_ℓ`!
    have hmono : ∀ a b : ℕ, a ≤ b → remainingPhase (syrOdd r b) ≤ remainingPhase (syrOdd r a) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, syrOdd_succ_43a]
        exact le_trans (remainingPhase_syr_lt_43a (syrOdd_odd_43a hr_odd _)
          (isDivergentOrbit_syrOdd_43a hr_odd hr_div _)).le (ih (by omega))
    linarith [hmono T T₀ hle]
  have hT_pred_lt : Real.pi / dyadicFreq ℓ < remainingPhase (syrOdd r (T - 1)) := by
    have hlt : T - 1 < T := by omega
    have hnot := Nat.find_min hex_T hlt
    push Not at hnot
    exact hnot
  have hT_pred_ge : T₀ ≤ T - 1 := by omega
  have hT_ge_T0 : T₀ ≤ T := by omega
  -- Step ratio bound at `T - 1`: `τ_ℓ d_T ∈ [(2/3 - 1/(3 r_{T-1})) π, π]`
  have hTm1_odd : syrOdd r (T - 1) % 2 = 1 := syrOdd_odd_43a hr_odd (T - 1)
  have hTm1_div : IsDivergentOrbit (syrOdd r (T - 1)) := isDivergentOrbit_syrOdd_43a hr_odd hr_div (T - 1)
  have hratio := remainingPhase_step_ratio_43a hTm1_odd hTm1_div
  have hTsuc : syr (syrOdd r (T - 1)) = syrOdd r T := by
    have h1 : T - 1 + 1 = T := by omega
    rw [← syrOdd_succ_43a r (T - 1), h1]
  rw [hTsuc] at hratio
  have hTm1_ge : (4 * Real.pi / ε + 1 : ℝ) ≤ (syrOdd r (T - 1) : ℝ) :=
    hT₂ (T - 1) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_pred_ge)
  have hrTm1_pos : (0 : ℝ) < (syrOdd r (T - 1) : ℝ) := by exact_mod_cast (show 0 < syrOdd r (T - 1) by omega)
  have hinv_Tm1 : 1 / (3 * (syrOdd r (T - 1) : ℝ)) < ε / (12 * Real.pi) := by
    have hgt : 4 * Real.pi / ε < (syrOdd r (T - 1) : ℝ) := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hm := mul_lt_mul_of_pos_left hgt (show 0 < 3 * (ε / (12 * Real.pi)) by positivity)
    have hsimp : 3 * (ε / (12 * Real.pi)) * (4 * Real.pi / ε) = 1 := by
      field_simp [hε.ne', Real.pi_pos.ne']; ring
    linarith
  have hdT_pos : 0 < remainingPhase (syrOdd r T) :=
    remainingPhase_pos_43a (syrOdd_odd_43a hr_odd T) (isDivergentOrbit_syrOdd_43a hr_odd hr_div T)
  have hdTm1_pos : 0 < remainingPhase (syrOdd r (T - 1)) :=
    remainingPhase_pos_43a hTm1_odd hTm1_div
  have hτdT_le : dyadicFreq ℓ * remainingPhase (syrOdd r T) ≤ Real.pi := by
    have := mul_le_mul_of_nonneg_left hT_le hτ_pos.le
    rwa [mul_div_cancel₀ _ hτ_pos.ne'] at this
  have hτdT_ge : (2 / 3 - ε / (12 * Real.pi)) * Real.pi ≤ dyadicFreq ℓ * remainingPhase (syrOdd r T) := by
    have h1 : (2 / 3 - 1 / (3 * (syrOdd r (T - 1) : ℝ))) * remainingPhase (syrOdd r (T - 1)) ≤
        remainingPhase (syrOdd r T) := by
      have := mul_le_mul_of_nonneg_right hratio hdTm1_pos.le
      rwa [div_mul_cancel₀ _ hdTm1_pos.ne'] at this
    have h2 : (2 / 3 - ε / (12 * Real.pi)) * remainingPhase (syrOdd r (T - 1)) ≤
        remainingPhase (syrOdd r T) := by nlinarith
    have h3 : Real.pi < dyadicFreq ℓ * remainingPhase (syrOdd r (T - 1)) := by
      have := mul_lt_mul_of_pos_left hT_pred_lt hτ_pos
      rwa [mul_div_cancel₀ _ hτ_pos.ne'] at this
    by_cases hsign : 0 ≤ 2 / 3 - ε / (12 * Real.pi)
    · calc (2 / 3 - ε / (12 * Real.pi)) * Real.pi
          ≤ (2 / 3 - ε / (12 * Real.pi)) * (dyadicFreq ℓ * remainingPhase (syrOdd r (T - 1))) :=
            mul_le_mul_of_nonneg_left h3.le hsign
        _ = dyadicFreq ℓ * ((2 / 3 - ε / (12 * Real.pi)) * remainingPhase (syrOdd r (T - 1))) := by ring
        _ ≤ dyadicFreq ℓ * remainingPhase (syrOdd r T) := mul_le_mul_of_nonneg_left h2 hτ_pos.le
    · push Not at hsign
      have : (2 / 3 - ε / (12 * Real.pi)) * Real.pi < 0 :=
        mul_neg_of_neg_of_pos hsign Real.pi_pos
      have : 0 < dyadicFreq ℓ * remainingPhase (syrOdd r T) := by positivity
      linarith
  -- Bound `cos(τ_ℓ d_T) ≤ -1/2 + ε / 4`!
  have hcos_le : Real.cos (dyadicFreq ℓ * remainingPhase (syrOdd r T)) ≤ -1 / 2 + ε / 4 := by
    set θ := dyadicFreq ℓ * remainingPhase (syrOdd r T)
    by_cases hge23 : (2 : ℝ) / 3 * Real.pi ≤ θ
    · have hanti : Real.cos θ ≤ Real.cos (2 / 3 * Real.pi) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hτdT_le⟩ hge23
      have hcos23 : Real.cos (2 / 3 * Real.pi) = -1 / 2 := by
        rw [show (2 : ℝ) / 3 * Real.pi = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      linarith
    · push Not at hge23
      have hlip : |Real.cos θ - Real.cos (2 / 3 * Real.pi)| ≤ |θ - 2 / 3 * Real.pi| :=
        Real.abs_cos_sub_cos_le θ (2 / 3 * Real.pi)
      have hcos23 : Real.cos (2 / 3 * Real.pi) = -1 / 2 := by
        rw [show (2 : ℝ) / 3 * Real.pi = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]; ring
      have habs_le : |θ - 2 / 3 * Real.pi| ≤ ε / 12 := by
        rw [abs_of_nonpos (by linarith)]
        have hsimp : (2 / 3 - ε / (12 * Real.pi)) * Real.pi = 2 / 3 * Real.pi - ε / 12 := by
          field_simp [Real.pi_pos.ne']
        linarith
      linarith [(abs_le.mp hlip).2]
  -- `d_T ≤ 1 / 2` from `T ≥ T₃`
  have hdT_le_half : remainingPhase (syrOdd r T) ≤ 1 / 2 := by
    have hdist := hT₃ T (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge_T0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (remainingPhase_nonneg_43a _)] at hdist
    exact hdist.le
  -- Bound `‖exp(s_ℓ d_{T+k}) - exp(s_ℓ d_{T+k+1})‖ ≤ (1 / R_∞(r)) * (4/3) * (1 + τ_ℓ) * (d_{T+k} - d_{T+k+1})`!
  have hstep_norm : ∀ k : ℕ,
      ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))‖ ≤
      ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) *
        (remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1))) := by
    intro k
    have hk_odd : syrOdd r (T + k) % 2 = 1 := syrOdd_odd_43a hr_odd (T + k)
    have hk_div : IsDivergentOrbit (syrOdd r (T + k)) := isDivergentOrbit_syrOdd_43a hr_odd hr_div (T + k)
    have hsuc : syrOdd r (T + k + 1) = syr (syrOdd r (T + k)) := syrOdd_succ_43a r (T + k)
    have hloss := twistedLoss_eq_edge_integral_43a ℓ hk_odd hk_div
    rw [integral_cexp_mellin_eq_43a] at hloss
    have hfac : Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ)) =
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) *
          twistedLoss ℓ (syrOdd r (T + k)) := by
      rw [hloss, hsuc, mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
    rw [hfac, norm_mul, norm_cexp_mellinExponent_mul_43a]
    have hexp_le : Real.exp (remainingPhase (syrOdd r (T + k))) ≤ 1 / rDiscInf r := by
      rw [remainingPhase_eq_neg_log_43a hk_odd hk_div, Real.exp_neg,
        Real.exp_log (rDiscInf_pos_of_divergent hk_odd hk_div), one_div]
      have hge : rDiscInf r ≤ rDiscInf (syrOdd r (T + k)) := by
        have heq := rDiscInf_eq_rDiscProd_mul r (T + k)
        have hle1 : rDiscProd r (T + k) ≤ 1 := by
          clear heq hfac hloss hsuc hk_odd hk_div
          induction (T + k) with
          | zero => simp [rDiscProd]
          | succ m ih =>
            unfold rDiscProd; rw [Finset.prod_range_succ]
            have h1 : rDisc (syrOdd r m) ≤ 1 := by
              unfold rDisc; rw [div_le_one (by positivity)]; linarith
            have h0 : 0 ≤ rDisc (syrOdd r m) := by unfold rDisc; positivity
            calc rDiscProd r m * rDisc (syrOdd r m) ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
              _ = 1 := mul_one 1
        nlinarith [rDiscInf_nonneg (syrOdd r (T + k))]
      exact inv_anti₀ hR_pos hge
    have hloss_le : ‖twistedLoss ℓ (syrOdd r (T + k))‖ ≤
        (1 + dyadicFreq ℓ) / (3 * (syrOdd r (T + k) : ℝ)) := by
      have h1 := twisted_attenuation_factor_identity.2.1 ℓ (show 1 ≤ syrOdd r (T + k) by omega)
      rwa [abs_of_pos hτ_pos] at h1
    have hlog_ge : (3 / 4 : ℝ) * (1 / (3 * (syrOdd r (T + k) : ℝ))) ≤
        remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1)) := by
      rw [hsuc, remainingPhase_step_43a hk_odd hk_div]
      have hpos : (0 : ℝ) < (syrOdd r (T + k) : ℝ) := by exact_mod_cast (show 0 < syrOdd r (T + k) by omega)
      have hge1 : (1 : ℝ) ≤ (syrOdd r (T + k) : ℝ) := by exact_mod_cast (show 1 ≤ syrOdd r (T + k) by omega)
      have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (3 * (syrOdd r (T + k) : ℝ)) by positivity)
      have heq : 1 - (1 + 1 / (3 * (syrOdd r (T + k) : ℝ)))⁻¹ = 1 / (3 * (syrOdd r (T + k) : ℝ) + 1) := by
        field_simp [hpos.ne', (show 3 * (syrOdd r (T + k) : ℝ) + 1 ≠ 0 by positivity)]; ring
      have h34 : (3 / 4 : ℝ) * (1 / (3 * (syrOdd r (T + k) : ℝ))) ≤ 1 / (3 * (syrOdd r (T + k) : ℝ) + 1) := by
        rw [show (3 / 4 : ℝ) * (1 / (3 * (syrOdd r (T + k) : ℝ))) = 1 / (4 * (syrOdd r (T + k) : ℝ)) by
          field_simp [hpos.ne']]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    calc Real.exp (remainingPhase (syrOdd r (T + k))) * ‖twistedLoss ℓ (syrOdd r (T + k))‖
        ≤ (1 / rDiscInf r) * ((1 + dyadicFreq ℓ) / (3 * (syrOdd r (T + k) : ℝ))) :=
          mul_le_mul hexp_le hloss_le (norm_nonneg _) (by positivity)
      _ = ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) *
          ((3 / 4) * (1 / (3 * (syrOdd r (T + k) : ℝ)))) := by ring
      _ ≤ ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) *
          (remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1))) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  -- Summability of the difference sequence `Δ_k = exp(s_ℓ d_{T+k}) - exp(s_ℓ d_{T+k+1})` and exact sum `exp(s_ℓ d_T) - 1`
  have hdiff_hasSum_real : HasSum
      (fun k : ℕ => remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1)))
      (remainingPhase (syrOdd r T)) := by
    have hT_odd := syrOdd_odd_43a hr_odd T
    have hT_div := isDivergentOrbit_syrOdd_43a hr_odd hr_div T
    have h1 := remainingPhase_hasSum_43a hT_odd hT_div
    refine h1.congr_fun fun k => ?_
    have hadd : syrOdd (syrOdd r T) k = syrOdd r (T + k) := (syrOdd_add_43a r T k).symm
    have hsuc : syr (syrOdd r (T + k)) = syrOdd r (T + k + 1) := (syrOdd_succ_43a r (T + k)).symm
    rw [hadd, ← remainingPhase_step_43a (syrOdd_odd_43a hr_odd (T + k))
      (isDivergentOrbit_syrOdd_43a hr_odd hr_div (T + k)), hsuc]
  have hΔ_summ_norm : Summable (fun k : ℕ =>
      ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))‖) :=
    (hdiff_hasSum_real.summable.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hstep_norm
  have hΔ_hasSum : HasSum (fun k : ℕ =>
      Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ)))
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1) := by
    have hpart : ∀ N : ℕ,
        ∑ k ∈ Finset.range N,
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
            Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))) =
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) -
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + N)) : ℂ)) := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have hlim : Tendsto (fun N : ℕ =>
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) -
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + N)) : ℂ)))
        atTop (nhds (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1)) := by
      have hdN : Tendsto (fun N : ℕ => remainingPhase (syrOdd r (T + N))) atTop (nhds 0) :=
        hd_zero.comp ((tendsto_add_atTop_nat T).congr fun N => Nat.add_comm N T)
      have hcexp : Tendsto (fun N : ℕ =>
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + N)) : ℂ))) atTop (nhds 1) := by
        have hc : Continuous (fun v : ℝ => Complex.exp (mellinExponent ℓ * (v : ℂ))) := by fun_prop
        have hcomp := (hc.tendsto 0).comp hdN
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using hcomp
      exact tendsto_const_nhds.sub hcexp
    have hΔ_summ : Summable (fun k : ℕ =>
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))) :=
      hΔ_summ_norm.of_norm
    have hlim' := hlim.congr fun N => (hpart N).symm
    have hEq := tendsto_nhds_unique hΔ_summ.hasSum.tendsto_sum_nat hlim'
    rw [← hEq]; exact hΔ_summ.hasSum
  -- Bound the tail error `‖∑_k twistedDefectTerm ℓ r_{T+k} - compFourierCoeff B ℓ * (exp(s_ℓ d_T) - 1)‖`
  let A_lead : ℂ := compFourierCoeff B ℓ
  have hA_eq : A_lead = dyadicPhase ℓ (bernsteinHeight r) * compAmplitude B r (omegaPhase ℓ) :=
    compFourierCoeff_eq_dyadicPhase_mul_compAmplitude B hr ℓ
  let errTerm : ℕ → ℂ := fun k =>
    dyadicPhase ℓ (bernsteinHeight r) *
      (rayTwistedCoeff ℓ r (T + k) - compAmplitude B r (omegaPhase ℓ)) *
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ)))
  have herr_le : ∀ k : ℕ, ‖errTerm k‖ ≤
      (ε * divFlux B * rDiscInf r / 40) *
        ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
          Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))‖ := by
    intro k
    dsimp [errTerm]
    rw [norm_mul, norm_mul, show ‖dyadicPhase ℓ (bernsteinHeight r)‖ = 1 from cPhase_norm_43a _, one_mul]
    have hcoeff := hT₁ (T + k) (by omega) ℓ
    exact mul_le_mul_of_nonneg_right hcoeff.le (norm_nonneg _)
  have herr_summ_norm : Summable (fun k => ‖errTerm k‖) :=
    (hΔ_summ_norm.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) herr_le
  have herr_summ : Summable errTerm := herr_summ_norm.of_norm
  have hlead_summ : Summable (fun k => A_lead *
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
        Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ)))) :=
    (hΔ_hasSum.mul_left A_lead).summable
  have hdecomp : ∀ k : ℕ,
      twistedDefectTerm ℓ (syrOdd r (T + k)) =
        A_lead *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
            Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))) +
        errTerm k := by
    intro k
    rw [htele ℓ (T + k), hA_eq]
    dsimp [errTerm]; ring
  have htail_summ : Summable (fun k => twistedDefectTerm ℓ (syrOdd r (T + k))) := by
    simpa only [← hdecomp] using hlead_summ.add herr_summ
  have htail_eq :
      ∑' k : ℕ, twistedDefectTerm ℓ (syrOdd r (T + k)) =
        A_lead * (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1) +
        ∑' k : ℕ, errTerm k := by
    rw [show (fun k => twistedDefectTerm ℓ (syrOdd r (T + k))) = _ from funext hdecomp,
      hlead_summ.tsum_add herr_summ, (hΔ_hasSum.mul_left A_lead).tsum_eq]
  -- Bound `‖∑'_k errTerm k‖ < ε * F_B / 4`
  have herr_tsum_le : ‖∑' k : ℕ, errTerm k‖ ≤ ε * divFlux B / 4 := by
    have h1 : ‖∑' k : ℕ, errTerm k‖ ≤ ∑' k : ℕ, ‖errTerm k‖ := norm_tsum_le_tsum_norm herr_summ_norm
    have h2 : ∑' k : ℕ, ‖errTerm k‖ ≤
        (ε * divFlux B * rDiscInf r / 40) *
          (((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) * remainingPhase (syrOdd r T)) := by
      have hterm_le : ∀ k : ℕ, ‖errTerm k‖ ≤
          ((ε * divFlux B * rDiscInf r / 40) * ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r)) *
            (remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1))) := by
        intro k
        calc ‖errTerm k‖
            ≤ (ε * divFlux B * rDiscInf r / 40) *
                ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k)) : ℂ)) -
                  Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r (T + k + 1)) : ℂ))‖ := herr_le k
          _ ≤ (ε * divFlux B * rDiscInf r / 40) *
                (((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) *
                  (remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1)))) :=
                mul_le_mul_of_nonneg_left (hstep_norm k) (by positivity)
          _ = _ := by ring
      calc ∑' k : ℕ, ‖errTerm k‖
          ≤ ∑' k : ℕ, ((ε * divFlux B * rDiscInf r / 40) * ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r)) *
              (remainingPhase (syrOdd r (T + k)) - remainingPhase (syrOdd r (T + k + 1))) :=
            Summable.tsum_le_tsum hterm_le herr_summ_norm (hdiff_hasSum_real.summable.mul_left _)
        _ = ((ε * divFlux B * rDiscInf r / 40) * ((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r)) *
              remainingPhase (syrOdd r T) := by
            rw [tsum_mul_left, hdiff_hasSum_real.tsum_eq]
        _ = _ := by ring
    have h3 : (1 + dyadicFreq ℓ) * remainingPhase (syrOdd r T) ≤ 5 := by
      have hpi_le : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hsimp : (ε * divFlux B * rDiscInf r / 40) *
        (((4 / 3) * (1 + dyadicFreq ℓ) / rDiscInf r) * remainingPhase (syrOdd r T)) =
        (ε * divFlux B / 30) * ((1 + dyadicFreq ℓ) * remainingPhase (syrOdd r T)) := by
      field_simp [hR_pos.ne']; ring
    rw [hsimp] at h2
    calc ‖∑' k : ℕ, errTerm k‖ ≤ (ε * divFlux B / 30) * ((1 + dyadicFreq ℓ) * remainingPhase (syrOdd r T)) :=
          le_trans h1 h2
      _ ≤ (ε * divFlux B / 30) * 5 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ ε * divFlux B / 4 := by nlinarith
  -- Bound `‖A_lead - divFlux B‖ ≤ (7 / 48) * ε * divFlux B` via alignment of `Q(r)^{i τ_ℓ}` and `ω_ℓ`
  have hA_diff_le : ‖A_lead - (divFlux B : ℂ)‖ ≤ (7 / 48) * ε * divFlux B := by
    rw [hA_eq, ← hcomp_one]
    have hsplit : dyadicPhase ℓ (bernsteinHeight r) * compAmplitude B r (omegaPhase ℓ) -
        compAmplitude B r 1 =
        dyadicPhase ℓ (bernsteinHeight r) * (compAmplitude B r (omegaPhase ℓ) - compAmplitude B r 1) +
        (dyadicPhase ℓ (bernsteinHeight r) - 1) * compAmplitude B r 1 := by ring
    rw [hsplit]
    have h1 : ‖(dyadicPhase ℓ (bernsteinHeight r) - 1) * compAmplitude B r 1‖ ≤ ε * divFlux B / 12 := by
      rw [norm_mul, hcomp_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hFB_pos]
      have hph : dyadicPhase ℓ (bernsteinHeight r) =
          cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2))) := by
        unfold dyadicPhase dyadicFreq cPhase; congr 1; push_cast; ring
      rw [hph]
      have hη_le : η ≤ ε / (12 * (2 * Real.pi)) := min_le_right _ _
      have h2pi_η : 2 * Real.pi * η ≤ ε / 12 := by
        have := mul_le_mul_of_nonneg_left hη_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hsimp : 2 * Real.pi * (ε / (12 * (2 * Real.pi))) = ε / 12 := by
          field_simp [Real.pi_pos.ne']
        linarith
      have halign_r : distToInt ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2)) < η := hℓ_align
      have hbd : ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2))) - 1‖ ≤
          ε / 12 := by
        calc ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2))) - 1‖
            ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2)) :=
              norm_cPhase_two_pi_sub_one_le_43a _
          _ ≤ 2 * Real.pi * η := by nlinarith [Real.pi_pos, halign_r]
          _ ≤ ε / 12 := h2pi_η
      calc ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight r) / Real.log 2))) - 1‖ *
            divFlux B
          ≤ (ε / 12) * divFlux B := mul_le_mul_of_nonneg_right hbd hFB_pos.le
        _ = ε * divFlux B / 12 := by ring
    have h2 : ‖dyadicPhase ℓ (bernsteinHeight r) *
        (compAmplitude B r (omegaPhase ℓ) - compAmplitude B r 1)‖ ≤ ε * divFlux B / 16 := by
      rw [norm_mul, show ‖dyadicPhase ℓ (bernsteinHeight r)‖ = 1 from cPhase_norm_43a _, one_mul, hcomp_one]
      have hlip := hC_A_lip ℓ
      have hω_le : ‖1 - omegaPhase ℓ‖ ≤ 2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2 := by
        have hω_eq : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
          unfold omegaPhase dyadicFreq cPhase; congr 1; push_cast; ring
        have hsub : ‖1 - omegaPhase ℓ‖ = ‖omegaPhase ℓ - 1‖ := norm_sub_rev _ _
        rw [hsub, hω_eq]
        have hneg : ‖cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) - 1‖ =
            ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1‖ := by
          have h1 : cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) - 1 =
              -(cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) *
                (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1)) := by
            rw [mul_sub, ← cPhase_add_43a, neg_add_cancel, cPhase_zero_43a, mul_one]; ring
          rw [h1, norm_neg, norm_mul, cPhase_norm_43a, one_mul]
        rw [hneg]
        have hres_bd : distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) ≤
            1 / (Real.log (2 + (ℓ : ℝ))) ^ 2 := hℓ_res.2.le
        calc ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1‖
            ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) :=
              norm_cPhase_two_pi_sub_one_le_43a _
          _ ≤ 2 * Real.pi * (1 / (Real.log (2 + (ℓ : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_left hres_bd (by positivity)
          _ = 2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2 := by ring
      have hlog_ge : M_log ≤ Real.log (2 + (ℓ : ℝ)) := by
        have h1 : (N_amp : ℤ) ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ_ge
        have hℓ_gt : Real.exp M_log ≤ (ℓ : ℝ) := by
          have hceil : Real.exp M_log ≤ (Nat.ceil (Real.exp M_log) : ℝ) := Nat.le_ceil _
          have hcast : (Nat.ceil (Real.exp M_log) : ℝ) + 2 ≤ (ℓ : ℝ) := by exact_mod_cast h1
          linarith
        rw [← Real.log_exp M_log]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
      have hsq_ge : 64 * Real.pi * (C_A + 1) / (ε * divFlux B) ≤ (Real.log (2 + (ℓ : ℝ))) ^ 2 := by
        have hM_ge : Real.sqrt (64 * Real.pi * (C_A + 1) / (ε * divFlux B)) ≤ Real.log (2 + (ℓ : ℝ)) := by
          dsimp [M_log] at hlog_ge; linarith
        have hsq := Real.sq_sqrt (show 0 ≤ 64 * Real.pi * (C_A + 1) / (ε * divFlux B) by positivity)
        nlinarith [Real.sqrt_nonneg (64 * Real.pi * (C_A + 1) / (ε * divFlux B))]
      have hden_pos : 0 < 64 * Real.pi * (C_A + 1) / (ε * divFlux B) := by positivity
      have hinv : 1 / (Real.log (2 + (ℓ : ℝ))) ^ 2 ≤
          1 / (64 * Real.pi * (C_A + 1) / (ε * divFlux B)) :=
        one_div_le_one_div_of_le hden_pos hsq_ge
      have hsimp : (C_A + 1) * (2 * Real.pi * (1 / (64 * Real.pi * (C_A + 1) / (ε * divFlux B)))) =
          ε * divFlux B / 32 := by
        field_simp [hC_A_pos.ne', Real.pi_pos.ne', hε.ne', hFB_pos.ne']; ring
      have hC_term : C_A * ‖1 - omegaPhase ℓ‖ ≤ ε * divFlux B / 32 := by
        calc C_A * ‖1 - omegaPhase ℓ‖
            ≤ (C_A + 1) * ‖1 - omegaPhase ℓ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ (C_A + 1) * (2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_left hω_le hC_A_pos.le
          _ = (C_A + 1) * (2 * Real.pi * (1 / (Real.log (2 + (ℓ : ℝ))) ^ 2)) := by ring
          _ ≤ (C_A + 1) * (2 * Real.pi * (1 / (64 * Real.pi * (C_A + 1) / (ε * divFlux B)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity)) hC_A_pos.le
          _ = ε * divFlux B / 32 := hsimp
      linarith
    calc ‖dyadicPhase ℓ (bernsteinHeight r) *
            (compAmplitude B r (omegaPhase ℓ) - compAmplitude B r 1) +
          (dyadicPhase ℓ (bernsteinHeight r) - 1) * compAmplitude B r 1‖
        ≤ ‖dyadicPhase ℓ (bernsteinHeight r) *
            (compAmplitude B r (omegaPhase ℓ) - compAmplitude B r 1)‖ +
          ‖(dyadicPhase ℓ (bernsteinHeight r) - 1) * compAmplitude B r 1‖ := norm_add_le _ _
      _ ≤ ε * divFlux B / 16 + ε * divFlux B / 12 := add_le_add h2 h1
      _ = (7 / 48) * ε * divFlux B := by ring
  -- Bound `‖exp(s_ℓ d_T) - 1‖ ≤ 3` (since `d_T ≤ 1/2`, `exp(1/2) < 2`)
  have hexp_dT_lt2 : Real.exp (remainingPhase (syrOdd r T)) ≤ 2 := by
    have h1 : Real.exp (remainingPhase (syrOdd r T)) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr hdT_le_half
    have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    linarith
  have hnorm_e_sub1 : ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1‖ ≤ 3 := by
    calc ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1‖
        ≤ ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = Real.exp (remainingPhase (syrOdd r T)) + 1 := by
          rw [norm_cexp_mellinExponent_mul_43a, norm_one]
      _ ≤ 3 := by linarith
  -- Real part of leading term `divFlux B * (exp(s_ℓ d_T) - 1)` is `≤ (-3/2 + ε/4) * divFlux B`!
  have hre_e_sub1 :
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1).re ≤
        -3 / 2 + ε / 4 := by
    have hre : (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1).re =
        Real.exp (remainingPhase (syrOdd r T)) *
          Real.cos (dyadicFreq ℓ * remainingPhase (syrOdd r T)) - 1 := by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.mul_re, Complex.mul_im,
        mellinExponent_re_43a, mellinExponent_im_43a, Complex.ofReal_re, Complex.ofReal_im]
      simp only [one_mul, mul_zero, sub_zero, zero_add, neg_mul, Real.cos_neg]
    rw [hre]
    have hexp_ge1 : 1 ≤ Real.exp (remainingPhase (syrOdd r T)) :=
      Real.one_le_exp hdT_pos.le
    have hcos_neg : Real.cos (dyadicFreq ℓ * remainingPhase (syrOdd r T)) ≤ 0 := by linarith
    have h1 : Real.exp (remainingPhase (syrOdd r T)) *
        Real.cos (dyadicFreq ℓ * remainingPhase (syrOdd r T)) ≤
        1 * Real.cos (dyadicFreq ℓ * remainingPhase (syrOdd r T)) := by
      nlinarith
    linarith
  -- Combine everything
  refine ⟨ℓ, T, hℓ_geN, hℓ_res, hτ_pos, hT_le, htail_summ, ?_⟩
  rw [htail_eq, Complex.add_re]
  have hlead_split :
      A_lead * (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1) =
        (divFlux B : ℂ) * (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1) +
        (A_lead - (divFlux B : ℂ)) *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1) := by ring
  rw [hlead_split, Complex.add_re]
  have hterm1 : ((divFlux B : ℂ) *
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1)).re ≤
      (-3 / 2 + ε / 4) * divFlux B := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hterm2 : ((A_lead - (divFlux B : ℂ)) *
      (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1)).re ≤
      (7 / 16) * ε * divFlux B := by
    calc ((A_lead - (divFlux B : ℂ)) *
            (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1)).re
        ≤ ‖(A_lead - (divFlux B : ℂ)) *
            (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1)‖ :=
          Complex.re_le_norm _
      _ = ‖A_lead - (divFlux B : ℂ)‖ *
            ‖Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd r T) : ℂ)) - 1‖ := norm_mul _ _
      _ ≤ ((7 / 48) * ε * divFlux B) * 3 :=
          mul_le_mul hA_diff_le hnorm_e_sub1 (norm_nonneg _) (by positivity)
      _ = (7 / 16) * ε * divFlux B := by ring
  have hterm3 : (∑' k : ℕ, errTerm k).re ≤ ε * divFlux B / 4 :=
    le_trans (Complex.re_le_norm _) herr_tsum_le
  nlinarith

/-! ### Remaining-Phase Cut Closed Form `J_{B, L}(ℓ)` and Fejér Localization -/

private noncomputable def remainingPhasePartialKernel_43a (B : ℝ) (L : ℕ) (ℓ : ℤ) (d : ℝ) : ℂ :=
  mellinExponent ℓ *
    ∫ v in (0 : ℝ)..d,
      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)

private lemma integral_cexp_linear_closed_43a (ℓ : ℤ) (a c : ℝ) :
    mellinExponent ℓ *
        ∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ)) * ((1 - a * v : ℝ) : ℂ) =
      (((1 - a * c : ℝ) : ℂ) + (a : ℂ) / mellinExponent ℓ) *
        Complex.exp (mellinExponent ℓ * (c : ℂ)) -
      (1 + (a : ℂ) / mellinExponent ℓ) := by
  let s := mellinExponent ℓ
  have hs : s ≠ 0 := mellinExponent_ne_zero_43a ℓ
  let F : ℝ → ℂ := fun t =>
    (((1 - a * t : ℝ) : ℂ) + (a : ℂ) / s) * Complex.exp (s * (t : ℂ))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) c,
      HasDerivAt F (s * (Complex.exp (s * (v : ℂ)) * ((1 - a * v : ℝ) : ℂ))) v := by
    intro v _
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (a : ℂ) * (t : ℂ) + (a : ℂ) / s) (-(a : ℂ)) v := by
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := by
        simpa using (hasDerivAt_id v).ofReal_comp
      have hmul : HasDerivAt (fun t : ℝ => (a : ℂ) * (t : ℂ)) ((a : ℂ) * 1) v := hid.const_mul (a : ℂ)
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℂ) - (a : ℂ) * (t : ℂ)) (-(a : ℂ)) v := by
        simpa [mul_one] using hmul.const_sub (1 : ℂ)
      simpa using hsub.add_const ((a : ℂ) / s)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (s * (t : ℂ)))
        (s * Complex.exp (s * (v : ℂ))) v := by
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := by
        simpa using (hasDerivAt_id v).ofReal_comp
      have hmul := hid.const_mul s
      simpa [mul_comm, mul_one] using hmul.cexp
    have hprod := h1.mul h2
    have hFeq : ((fun t : ℝ => (1 : ℂ) - (a : ℂ) * (t : ℂ) + (a : ℂ) / s) *
        fun t : ℝ => Complex.exp (s * (t : ℂ))) = F := by
      funext t; dsimp [F, Pi.mul_apply]; push_cast; ring
    rw [hFeq] at hprod
    convert hprod using 1
    push_cast
    field_simp [hs]
    ring
  have hint : IntervalIntegrable
      (fun v : ℝ => s * (Complex.exp (s * (v : ℂ)) * ((1 - a * v : ℝ) : ℂ))) MeasureTheory.volume 0 c :=
    Continuous.intervalIntegrable (by fun_prop) 0 c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa [F, s, mul_zero, sub_zero, Complex.exp_zero, mul_one] using hftc

private lemma remainingPhasePartialKernel_eq_closed_43a {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L)
    (ℓ : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    let c := min d (B / (L : ℝ))
    remainingPhasePartialKernel_43a B L ℓ d =
      (((1 - (L : ℝ) / B * c : ℝ) : ℂ) + (((L : ℝ) / B : ℝ) : ℂ) / mellinExponent ℓ) *
        Complex.exp (mellinExponent ℓ * (c : ℂ)) -
      (1 + (((L : ℝ) / B : ℝ) : ℂ) / mellinExponent ℓ) := by
  intro c
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hc_nn : 0 ≤ c := le_min hd (by positivity)
  have hc_le_d : c ≤ d := min_le_left _ _
  have hc_le_BL : c ≤ B / (L : ℝ) := min_le_right _ _
  have hcont : Continuous (fun v : ℝ =>
      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) c d)
  have hzero : ∫ v in c..d,
      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ) = 0 := by
    by_cases hcd : c = d
    · rw [hcd, intervalIntegral.integral_same]
    · have hc_eq : c = B / (L : ℝ) := by
        dsimp [c] at hcd ⊢
        exact (min_eq_right_iff.mpr (by
          by_contra hlt; push Not at hlt; exact hcd (min_eq_left hlt.le)))
      have hcongr : ∫ v in c..d,
          Complex.exp (mellinExponent ℓ * (v : ℂ)) *
            ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ) =
          ∫ _ in c..d, (0 : ℂ) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hc_le_d] at hv
        have hv_ge : B / (L : ℝ) ≤ v := hc_eq ▸ hv.1
        have h1 : 1 ≤ (L : ℝ) * v / B := by
          rw [le_div_iff₀ hB, one_mul]
          have := mul_le_mul_of_nonneg_left hv_ge hLpos.le
          rwa [mul_div_cancel₀ _ hLpos.ne'] at this
        have hmax : max (0 : ℝ) (1 - (L : ℝ) * v / B) = 0 := max_eq_left (by linarith)
        rw [hmax]; simp
      rw [hcongr, intervalIntegral.integral_zero]
  have hmain : ∫ v in (0 : ℝ)..c,
      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ) =
      ∫ v in (0 : ℝ)..c,
        Complex.exp (mellinExponent ℓ * (v : ℂ)) * ((1 - (L : ℝ) / B * v : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hc_nn] at hv
    have hv_le : v ≤ B / (L : ℝ) := le_trans hv.2 hc_le_BL
    have h1 : (L : ℝ) * v / B ≤ 1 := by
      rw [div_le_one hB]
      have := mul_le_mul_of_nonneg_left hv_le hLpos.le
      rwa [mul_div_cancel₀ _ hLpos.ne'] at this
    have hmax : max (0 : ℝ) (1 - (L : ℝ) * v / B) = 1 - (L : ℝ) / B * v := by
      rw [max_eq_right (by linarith)]; ring
    rw [hmax]
  unfold remainingPhasePartialKernel_43a
  rw [← hsplit, hzero, add_zero, hmain]
  exact integral_cexp_linear_closed_43a ℓ ((L : ℝ) / B) c

private lemma remainingPhasePartialKernel_eq_J_of_le_43a {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L)
    (ℓ : ℤ) {d : ℝ} (hd : B / (L : ℝ) ≤ d) :
    remainingPhasePartialKernel_43a B L ℓ d = remainingPhaseClosedKernel B L ℓ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hclosed := remainingPhasePartialKernel_eq_closed_43a hB hL ℓ (le_trans (by positivity) hd)
  have hmin : min d (B / (L : ℝ)) = B / (L : ℝ) := min_eq_right hd
  dsimp only at hclosed
  rw [hmin] at hclosed
  rw [hclosed]
  unfold remainingPhaseClosedKernel
  simp only [hB, hL, and_self, ↓reduceIte]
  have hs : mellinExponent ℓ ≠ 0 := mellinExponent_ne_zero_43a ℓ
  have hBL_ne : ((B / (L : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show B / (L : ℝ) ≠ 0 by positivity)
  have h1 : (L : ℝ) / B * (B / (L : ℝ)) = 1 := by field_simp [hB.ne', hLpos.ne']
  rw [h1, sub_self, Complex.ofReal_zero, zero_add]
  have hLB_eq : (((L : ℝ) / B : ℝ) : ℂ) = ((B / (L : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, inv_div]
  rw [hLB_eq]
  field_simp [hs, hBL_ne]
  ring

private lemma norm_remainingPhasePartialKernel_le_43a {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L)
    (ℓ : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    ‖remainingPhasePartialKernel_43a B L ℓ d‖ ≤ 2 * Real.exp (B / (L : ℝ)) + 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let c := min d (B / (L : ℝ))
  have hc_nn : 0 ≤ c := le_min hd (by positivity)
  have hc_le : c ≤ B / (L : ℝ) := min_le_right _ _
  have ha_nn : 0 ≤ (L : ℝ) / B := by positivity
  have hac_le1 : (L : ℝ) / B * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hc_le ha_nn
    rwa [show (L : ℝ) / B * (B / (L : ℝ)) = 1 by field_simp [hB.ne', hLpos.ne']] at this
  have hclosed := remainingPhasePartialKernel_eq_closed_43a hB hL ℓ hd
  dsimp only at hclosed
  rw [hclosed]
  -- Rewrite `(a / s) * (exp(s c) - 1) = a * ∫ v in 0..c, exp(s v)`!
  have hs : mellinExponent ℓ ≠ 0 := mellinExponent_ne_zero_43a ℓ
  have hint_exp : (Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1) / mellinExponent ℓ =
      ∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ)) := by
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun t : ℝ => Complex.exp (mellinExponent ℓ * (t : ℂ)) / mellinExponent ℓ)
          (Complex.exp (mellinExponent ℓ * (v : ℂ))) v := by
      intro v _
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := by
        simpa using (hasDerivAt_id v).ofReal_comp
      have h1 := (hid.const_mul (mellinExponent ℓ)).cexp.div_const (mellinExponent ℓ)
      convert h1 using 1
      field_simp [hs]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 c)
    rw [hftc]; simp [mul_zero, Complex.exp_zero, sub_div]
  have hrearr :
      (((1 - (L : ℝ) / B * c : ℝ) : ℂ) + (((L : ℝ) / B : ℝ) : ℂ) / mellinExponent ℓ) *
          Complex.exp (mellinExponent ℓ * (c : ℂ)) -
        (1 + (((L : ℝ) / B : ℝ) : ℂ) / mellinExponent ℓ) =
      (((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1) +
        (((L : ℝ) / B : ℝ) : ℂ) *
          ((Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1) / mellinExponent ℓ) := by
    ring
  rw [hrearr, hint_exp]
  have h1 : ‖((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1‖ ≤
      Real.exp c + 1 := by
    calc ‖((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1‖
        ≤ ‖((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = |1 - (L : ℝ) / B * c| * Real.exp c + 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_mellinExponent_mul_43a, norm_one]
      _ ≤ 1 * Real.exp c + 1 := by
          have habs : |1 - (L : ℝ) / B * c| ≤ 1 := by
            rw [abs_of_nonneg (by linarith)]; linarith [mul_nonneg ha_nn hc_nn]
          nlinarith [Real.exp_pos c]
      _ = Real.exp c + 1 := by ring
  have h2 : ‖(((L : ℝ) / B : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ))‖ ≤ Real.exp c := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_nn]
    have hint_le : ‖∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ))‖ ≤
        Real.exp c * |c - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hc_nn] at hv
      rw [norm_cexp_mellinExponent_mul_43a]
      exact Real.exp_le_exp.mpr hv.2
    rw [sub_zero, abs_of_nonneg hc_nn] at hint_le
    calc ((L : ℝ) / B) * ‖∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ))‖
        ≤ ((L : ℝ) / B) * (Real.exp c * c) := mul_le_mul_of_nonneg_left hint_le ha_nn
      _ = ((L : ℝ) / B * c) * Real.exp c := by ring
      _ ≤ 1 * Real.exp c := mul_le_mul_of_nonneg_right hac_le1 (Real.exp_pos c).le
      _ = Real.exp c := one_mul _
  have hexp_mono : Real.exp c ≤ Real.exp (B / (L : ℝ)) := Real.exp_le_exp.mpr hc_le
  calc ‖(((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1) +
          (((L : ℝ) / B : ℝ) : ℂ) * ∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ))‖
      ≤ ‖((1 - (L : ℝ) / B * c : ℝ) : ℂ) * Complex.exp (mellinExponent ℓ * (c : ℂ)) - 1‖ +
        ‖(((L : ℝ) / B : ℝ) : ℂ) * ∫ v in (0 : ℝ)..c, Complex.exp (mellinExponent ℓ * (v : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (Real.exp c + 1) + Real.exp c := add_le_add h1 h2
    _ ≤ 2 * Real.exp (B / (L : ℝ)) + 1 := by linarith

private lemma remainingPhase_syrOdd_le_43a {z : ℕ} (hz_odd : z % 2 = 1) (hz_div : IsDivergentOrbit z)
    (k : ℕ) : remainingPhase (syrOdd z k) ≤ remainingPhase z := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    rw [syrOdd_succ_43a]
    exact le_trans (remainingPhase_syr_lt_43a (syrOdd_odd_43a hz_odd j)
      (isDivergentOrbit_syrOdd_43a hz_odd hz_div j)).le ih

private lemma continuous_cut_integrand_43a (B : ℝ) (L : ℕ) (ℓ : ℤ) :
    Continuous (fun v : ℝ =>
      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    (Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).div_const B))))

private lemma hasSum_intervalIntegral_telescoping_43a
    (g : ℝ → ℂ) (hg : Continuous g) (a : ℕ → ℝ) (c M : ℝ) (hM : 0 < M)
    (hge : ∀ k, c ≤ a k) (hmono : ∀ k, a (k + 1) ≤ a k)
    (hbd : ∀ v, c ≤ v → v ≤ a 0 → ‖g v‖ ≤ M)
    (hlim : Tendsto a atTop (nhds c)) :
    HasSum (fun k : ℕ => ∫ v in a (k + 1)..a k, g v) (∫ v in c..a 0, g v) := by
  have ha_le0 : ∀ k, a k ≤ a 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ j ih => exact le_trans (hmono j) ih
  have hdiff_hasSum : HasSum (fun k : ℕ => a k - a (k + 1)) (a 0 - c) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (hmono k))]
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (a k - a (k + 1)) = a 0 - a N := by
      intro N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    exact (tendsto_const_nhds.sub hlim).congr fun N => (hpart N).symm
  have hnorm_le : ∀ k : ℕ, ‖∫ v in a (k + 1)..a k, g v‖ ≤ M * (a k - a (k + 1)) := by
    intro k
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a (k + 1)) (b := a k) (C := M) (f := g) fun v hv => by
        rw [Set.uIoc_of_le (hmono k)] at hv
        exact hbd v (le_trans (hge (k + 1)) hv.1.le) (le_trans hv.2 (ha_le0 k))
    rwa [abs_of_nonneg (sub_nonneg.mpr (hmono k))] at h1
  have hsumm : Summable (fun k : ℕ => ∫ v in a (k + 1)..a k, g v) :=
    ((hdiff_hasSum.summable.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le).of_norm
  have hpart_int : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ v in a (k + 1)..a k, g v =
      ∫ v in a N..a 0, g v := by
    intro N; induction N with
    | zero => simp [intervalIntegral.integral_same]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _)
  have hlim_int : Tendsto (fun N : ℕ => ∫ v in a N..a 0, g v) atTop (nhds (∫ v in c..a 0, g v)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN0⟩ := (Metric.tendsto_atTop.mp hlim) (ε / M) (div_pos hε hM)
    refine ⟨N₀, fun N hN => ?_⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := MeasureTheory.volume) c (a N))
      (hg.intervalIntegrable (μ := MeasureTheory.volume) (a N) (a 0))
    have hsub : (∫ v in a N..a 0, g v) - (∫ v in c..a 0, g v) = -(∫ v in c..a N, g v) := by
      set I1 := ∫ v in c..a N, g v
      set I2 := ∫ v in a N..a 0, g v
      set I3 := ∫ v in c..a 0, g v
      linear_combination hadd
    rw [dist_eq_norm, hsub, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c) (b := a N) (C := M) (f := g) fun v hv => by
        rw [Set.uIoc_of_le (hge N)] at hv
        exact hbd v hv.1.le (le_trans hv.2 (ha_le0 N))
    rw [abs_of_nonneg (sub_nonneg.mpr (hge N))] at h1
    have hlt := hN0 N hN
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge N))] at hlt
    have hm := mul_lt_mul_of_pos_left hlt hM
    rw [mul_div_cancel₀ _ hM.ne'] at hm
    exact lt_of_le_of_lt h1 hm
  have hEq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat
    (hlim_int.congr fun N => (hpart_int N).symm)
  rw [← hEq]; exact hsumm.hasSum

private lemma source_ray_factor_eq_43a (ℓ : ℤ) (m : ℕ) {z : ℕ}
    (hz_odd : z % 2 = 1) (hz_div : IsDivergentOrbit z) (k : ℕ) (I_k : ℂ) :
    (omegaPhase ℓ) ^ (m + 1 + k) *
      ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
      dyadicPhase ℓ (syrOdd z k : ℝ) *
      (mellinExponent ℓ * I_k) =
    (((locSource m z * rDiscInf z : ℝ) : ℂ) *
      cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)) *
      (mellinExponent ℓ *
        (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd z k) : ℂ)) * I_k)) := by
  have hk_odd : syrOdd z k % 2 = 1 := syrOdd_odd_43a hz_odd k
  have hk_div : IsDivergentOrbit (syrOdd z k) := isDivergentOrbit_syrOdd_43a hz_odd hz_div k
  have hRk_pos : 0 < rDiscInf (syrOdd z k) := rDiscInf_pos_of_divergent hk_odd hk_div
  have hRk_ne : (rDiscInf (syrOdd z k) : ℂ) ≠ 0 := by exact_mod_cast hRk_pos.ne'
  have hprod_eq : (rDiscProd z k : ℂ) =
      (rDiscInf z : ℂ) * Complex.exp (remainingPhase (syrOdd z k) : ℂ) := by
    have h1 := rDiscInf_eq_rDiscProd_mul z k
    have h2 : (rDiscInf (syrOdd z k) : ℂ)⁻¹ = Complex.exp (remainingPhase (syrOdd z k) : ℂ) := by
      rw [remainingPhase_eq_neg_log_43a hk_odd hk_div, Complex.ofReal_neg, Complex.exp_neg,
        ← Complex.ofReal_exp, Real.exp_log hRk_pos]
    have h1c : (rDiscInf z : ℂ) = (rDiscProd z k : ℂ) * (rDiscInf (syrOdd z k) : ℂ) := by
      exact_mod_cast h1
    rw [← h2, h1c]; field_simp [hRk_ne]
  have hω_cancel : (omegaPhase ℓ) ^ (m + 1 + k) * (omegaPhase ℓ) ^ (-(k : ℤ)) =
      (omegaPhase ℓ) ^ (m + 1) := by
    rw [pow_add, mul_assoc, ← zpow_natCast (omegaPhase ℓ) k,
      ← zpow_add₀ (omegaPhase_ne_zero_43a ℓ), add_neg_cancel, zpow_zero, mul_one]
  have hexp_comb : Complex.exp (remainingPhase (syrOdd z k) : ℂ) *
      Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd z k) : ℂ)) =
      Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd z k) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; unfold mellinExponent; ring
  rw [dyadicPhase_syrOdd_eq_43a ℓ hz_odd hz_div k, Complex.ofReal_mul, hprod_eq,
    ← omegaPhase_mul_dyadicPhase_eq_atomicPhase_43a ℓ m z]
  set e1 : ℂ := Complex.exp (remainingPhase (syrOdd z k) : ℂ)
  set e2 : ℂ := Complex.exp (-Complex.I * (dyadicFreq ℓ : ℂ) * (remainingPhase (syrOdd z k) : ℂ))
  calc (omegaPhase ℓ) ^ (m + 1 + k) * ((locSource m z : ℂ) * ((rDiscInf z : ℂ) * e1)) *
        ((omegaPhase ℓ) ^ (-(k : ℤ)) * dyadicPhase ℓ (bernsteinHeight z) * e2) *
        (mellinExponent ℓ * I_k)
      = (((locSource m z : ℂ) * (rDiscInf z : ℂ)) *
          (((omegaPhase ℓ) ^ (m + 1 + k) * (omegaPhase ℓ) ^ (-(k : ℤ))) *
            dyadicPhase ℓ (bernsteinHeight z))) *
        (mellinExponent ℓ * ((e1 * e2) * I_k)) := by ring
    _ = (((locSource m z * rDiscInf z : ℝ) : ℂ) *
          ((omegaPhase ℓ) ^ (m + 1) * dyadicPhase ℓ (bernsteinHeight z))) *
        (mellinExponent ℓ *
          (Complex.exp (mellinExponent ℓ * (remainingPhase (syrOdd z k) : ℂ)) * I_k)) := by
        rw [hω_cancel, hexp_comb, Complex.ofReal_mul]

private lemma source_ray_cut_hasSum_43a {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L) (ℓ : ℤ)
    (m : ℕ) {z : ℕ} (hz_odd : z % 2 = 1) (hz_div : IsDivergentOrbit z) :
    HasSum
      (fun k : ℕ => (omegaPhase ℓ) ^ (m + 1 + k) *
        ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) *
        remainingPhaseCutLoss B L ℓ (syrOdd z k))
      (((locSource m z * rDiscInf z : ℝ) : ℂ) *
        cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
        remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)) := by
  let g : ℝ → ℂ := fun v =>
    Complex.exp (mellinExponent ℓ * (v : ℂ)) *
      ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)
  have hint_hasSum : HasSum
      (fun k : ℕ => ∫ v in remainingPhase (syrOdd z (k + 1))..remainingPhase (syrOdd z k), g v)
      (∫ v in (0 : ℝ)..remainingPhase z, g v) := by
    have h1 := hasSum_intervalIntegral_telescoping_43a g (continuous_cut_integrand_43a B L ℓ)
      (fun k => remainingPhase (syrOdd z k)) 0 (Real.exp (remainingPhase z)) (Real.exp_pos _)
      (fun k => remainingPhase_nonneg_43a _)
      (fun k => by
        rw [syrOdd_succ_43a]
        exact (remainingPhase_syr_lt_43a (syrOdd_odd_43a hz_odd k)
          (isDivergentOrbit_syrOdd_43a hz_odd hz_div k)).le)
      (fun v hv0 hv1 => by
        dsimp [g]
        rw [norm_mul, norm_cexp_mellinExponent_mul_43a, Complex.norm_real, Real.norm_eq_abs]
        have hmax1 : |max (0 : ℝ) (1 - (L : ℝ) * v / B)| ≤ 1 := by
          rw [abs_of_nonneg (le_max_left _ _)]
          have hnn : 0 ≤ (L : ℝ) * v / B := by positivity
          exact max_le zero_le_one (by linarith)
        have h0 : remainingPhase (syrOdd z 0) = remainingPhase z := rfl
        rw [h0] at hv1
        calc Real.exp v * |max (0 : ℝ) (1 - (L : ℝ) * v / B)|
            ≤ Real.exp (remainingPhase z) * 1 :=
              mul_le_mul (Real.exp_le_exp.mpr hv1) hmax1 (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (remainingPhase z) := mul_one _)
      (remainingPhase_tendsto_zero_43a hz_odd hz_div)
    exact h1
  have hscaled := (hint_hasSum.mul_left (mellinExponent ℓ)).mul_left
    (((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z))
  unfold remainingPhasePartialKernel_43a
  refine hscaled.congr_fun fun k => ?_
  have hk_odd := syrOdd_odd_43a hz_odd k
  have hk_div := isDivergentOrbit_syrOdd_43a hz_odd hz_div k
  have hsuc : syr (syrOdd z k) = syrOdd z (k + 1) := (syrOdd_succ_43a z k).symm
  unfold remainingPhaseCutLoss
  simp only [hk_odd, hk_div, hB, hL, and_self, ↓reduceIte, hsuc]
  rw [source_ray_factor_eq_43a ℓ m hz_odd hz_div k]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  dsimp [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

private lemma fejer_small_freq_weight_le_43a {L K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    (∑ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), fejerWeight L ℓ) ≤
      (4 * (K : ℝ) / (L : ℝ)) *
        (1 + (fejerOrder L : ℝ) ^ 19 /
          (8 * (Real.log (4 / 3) / Real.log 2) ^ 2 * (K : ℝ) ^ 2)) := by
  have hL1 : 1 ≤ L := le_trans hK hKL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let M : ℕ := fejerOrder L
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let α : ℝ := Real.log 3 / Real.log 2
  -- Step 1: On `|ℓ| ≤ K`, `fejerWeight L ℓ ≤ (2 / L) * (1 - |ℓ| / (2K)) * fejerKernel M (ℓ α)`.
  have hle_pt : ∀ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      fejerWeight L ℓ ≤ (2 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) *
        fejerKernel M ((ℓ : ℝ) * α) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have habs_leK : (|ℓ| : ℝ) ≤ (K : ℝ) := by
      have : |ℓ| ≤ (K : ℤ) := abs_le.mpr hℓ
      exact_mod_cast this
    have hK_half : (1 / 2 : ℝ) ≤ 1 - (|ℓ| : ℝ) / (2 * (K : ℝ)) := by
      have hdiv : (|ℓ| : ℝ) / (2 * (K : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hL_le1 : 1 - (|ℓ| : ℝ) / (L : ℝ) ≤ 1 := by
      have : 0 ≤ (|ℓ| : ℝ) / (L : ℝ) := by positivity
      linarith
    have hker_nn : 0 ≤ fejerKernel M ((ℓ : ℝ) * α) := fejerKernel_nonneg M _
    unfold fejerWeight
    simp only [show L ≠ 0 by omega, ↓reduceIte]
    change (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) * fejerKernel M ((ℓ : ℝ) * α) ≤ _
    have hcoeff : (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) ≤
        (2 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) := by
      have h2 : 1 ≤ 2 * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) := by linarith
      have h3 : (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) ≤
          (1 / (L : ℝ)) * (2 * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ)))) :=
        mul_le_mul_of_nonneg_left (le_trans hL_le1 h2) (by positivity)
      calc (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))
          ≤ (1 / (L : ℝ)) * (2 * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ)))) := h3
        _ = (2 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) := by ring
    exact mul_le_mul_of_nonneg_right hcoeff hker_nn
  -- Step 2: Extend sum to `Icc (-(2K) + 1) (2K - 1)` (nonneg terms) and apply `fejer_duality_identity_43a`!
  have hsub : Finset.Icc (-(K : ℤ)) (K : ℤ) ⊆ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ ⊢
    omega
  have hsum_le :
      (∑ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), fejerWeight L ℓ) ≤
      (4 * (K : ℝ) / (L : ℝ)) *
        (∑ j ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α)) := by
    have h1 : (∑ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), fejerWeight L ℓ) ≤
        ∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
          (2 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) * fejerKernel M ((ℓ : ℝ) * α) := by
      refine le_trans (Finset.sum_le_sum hle_pt) ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ => ?_
      rw [Finset.mem_Icc] at hℓ
      have habs : (|ℓ| : ℝ) ≤ 2 * (K : ℝ) := by
        have : |ℓ| ≤ (2 * K : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      have h1sub : 0 ≤ 1 - (|ℓ| : ℝ) / (2 * (K : ℝ)) := by
        have : (|ℓ| : ℝ) / (2 * (K : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr habs
        linarith
      exact mul_nonneg (mul_nonneg (by positivity) h1sub) (fejerKernel_nonneg M _)
    have hdual :
        (∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
          (1 / ((2 * K : ℕ) : ℝ)) * (1 - (|ℓ| : ℝ) / ((2 * K : ℕ) : ℝ)) * fejerKernel M ((ℓ : ℝ) * α)) =
        ∑ j ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
          (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α) := by
      have hd := fejer_duality_identity_43a (show 1 ≤ 2 * K by omega) hM1 0
      have hre := congr_arg Complex.re hd
      rw [Ioo_int_eq_Icc_43a M]
      have hLhs : (((1 / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
            ((1 - (|ℓ| : ℝ) / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) *
              (fejerKernel M ((ℓ : ℝ) * α) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * 0)).re =
          ∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
            (1 / ((2 * K : ℕ) : ℝ)) * (1 - (|ℓ| : ℝ) / ((2 * K : ℕ) : ℝ)) * fejerKernel M ((ℓ : ℝ) * α) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [mul_zero, cPhase_zero_43a, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.ofReal_re]; ring
      have hRhs : (∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (((1 - (|j| : ℝ) / (M : ℝ)) *
            (fejerKernel (2 * K) (0 + (j : ℝ) * α) / ((2 * K : ℕ) : ℝ)) : ℝ) : ℂ)).re =
          ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
            (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.ofReal_re, zero_add]
        unfold fejerNormalizedKernel
        simp only [show 2 * K ≠ 0 by omega, ↓reduceIte]
      dsimp only [α] at hLhs hRhs ⊢
      linarith
    have hscale :
        (∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
          (2 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (2 * (K : ℝ))) * fejerKernel M ((ℓ : ℝ) * α)) =
        (4 * (K : ℝ) / (L : ℝ)) *
          (∑ ℓ ∈ Finset.Icc (-((2 * K : ℕ) : ℤ) + 1) (((2 * K : ℕ) : ℤ) - 1),
            (1 / ((2 * K : ℕ) : ℝ)) * (1 - (|ℓ| : ℝ) / ((2 * K : ℕ) : ℝ)) * fejerKernel M ((ℓ : ℝ) * α)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      push_cast; field_simp [hLpos.ne', hKpos.ne']; ring
    rw [hscale, hdual] at h1
    exact h1
  -- Step 3: Split `j = 0` (value `1`) and `j ≠ 0` (via `distToInt_mul_log2_three_ge_pow_nine`)!
  let c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := by
    have h1 : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    dsimp [c0]; positivity
  have hsum_j :
      (∑ j ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α)) ≤
      1 + (M : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2) := by
    have h0_mem : (0 : ℤ) ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := by
      rw [Finset.mem_Ioo]; omega
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have h0_val : (1 - (|(0 : ℤ)| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) (((0 : ℤ) : ℝ) * α) = 1 := by
      have hP0 : fejerNormalizedKernel (2 * K) 0 = 1 := by
        unfold fejerNormalizedKernel
        simp only [show 2 * K ≠ 0 by omega, ↓reduceIte]
        rw [fejerKernel_zero_phase (show 1 ≤ 2 * K by omega)]
        have : ((2 * K : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [this]
      simp [hP0]
    rw [h0_val]
    have hrest :
        (∑ j ∈ (Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0,
          (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α)) ≤
        (M : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2) := by
      have hterm : ∀ j ∈ (Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0,
          (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α) ≤
            (M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2) := by
        intro j hj
        have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hj_mem := Finset.mem_Ioo.mp (Finset.mem_erase.mp hj).2
        have hj_abs_le : (j.natAbs : ℝ) ≤ (M : ℝ) := by
          have : j.natAbs ≤ M := by omega
          exact_mod_cast this
        have hsep : c0 / (M : ℝ) ^ 9 ≤ distToInt ((j : ℝ) * α) := by
          have h1 := distToInt_mul_log2_three_ge_pow_nine hj_ne
          have hpow : (j.natAbs : ℝ) ^ 9 ≤ (M : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hj_abs_le 9
          have hnat_pos : (0 : ℝ) < (j.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hj_ne)
          exact le_trans (div_le_div_of_nonneg_left hc0_pos.le (by positivity) hpow) h1
        have hP_le : fejerNormalizedKernel (2 * K) ((j : ℝ) * α) ≤
            (M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2) := by
          have h1 := fejerNormalizedKernel_le_inv_dist_sq_43a (show 1 ≤ 2 * K by omega)
            (lt_of_lt_of_le (by positivity) hsep)
          have hden : 4 * (((2 * K : ℕ) : ℝ) * (c0 / (M : ℝ) ^ 9)) ^ 2 ≤
              4 * ((2 * K : ℕ) : ℝ) ^ 2 * distToInt ((j : ℝ) * α) ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ ((2 * K : ℕ) : ℝ))
            have hsq := pow_le_pow_left₀ (by positivity) hmul 2
            rw [mul_pow] at hsq
            linarith
          have h2 : 1 / (4 * ((2 * K : ℕ) : ℝ) ^ 2 * distToInt ((j : ℝ) * α) ^ 2) ≤
              1 / (4 * (((2 * K : ℕ) : ℝ) * (c0 / (M : ℝ) ^ 9)) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) hden
          have hsimp : 1 / (4 * (((2 * K : ℕ) : ℝ) * (c0 / (M : ℝ) ^ 9)) ^ 2) =
              (M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2) := by
            push_cast; field_simp [hKpos.ne', hc0_pos.ne', hMpos.ne']; ring
          linarith
        have hw_le1 : 1 - (|j| : ℝ) / (M : ℝ) ≤ 1 := by
          have : 0 ≤ (|j| : ℝ) / (M : ℝ) := by positivity
          linarith
        calc (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α)
            ≤ 1 * ((M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2)) :=
              mul_le_mul hw_le1 hP_le (fejerNormalizedKernel_nonneg_43a _ _) zero_le_one
          _ = (M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2) := one_mul _
      have hcard : ((Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0).card ≤ 2 * M := by
        have h1 : ((Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0).card ≤ (Finset.Ioo (-(M : ℤ)) (M : ℤ)).card :=
          Finset.card_erase_le
        have h2 : (Finset.Ioo (-(M : ℤ)) (M : ℤ)).card = 2 * M - 1 := by
          rw [Int.card_Ioo]; omega
        omega
      calc (∑ j ∈ (Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0,
            (1 - (|j| : ℝ) / (M : ℝ)) * fejerNormalizedKernel (2 * K) ((j : ℝ) * α))
          ≤ ∑ _j ∈ (Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0,
              (M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (((Finset.Ioo (-(M : ℤ)) (M : ℤ)).erase 0).card : ℝ) *
              ((M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (M : ℝ)) * ((M : ℝ) ^ 18 / (16 * c0 ^ 2 * (K : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (M : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2) := by
            field_simp [hc0_pos.ne', hKpos.ne']; ring
    linarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_left hsum_j (by positivity))

private lemma fejerL2Sq_one_add_J_eventually_le_43a {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ L : ℕ in atTop,
      fejerL2Sq L (fun ℓ => 1 + remainingPhaseClosedKernel B L ℓ) ≤ 40 / Real.sqrt B := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hsqrtB_ge1 : 1 ≤ Real.sqrt B := by rw [Real.one_le_sqrt]; exact hB
  let c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := by
    have h1 : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    dsimp [c0]; positivity
  -- `T_L(0) → 1` so eventually `fejerWeightSum L ≤ 2`
  have hT0_ev : ∀ᶠ L : ℕ in atTop, fejerWeightSum L ≤ 2 := by
    have hlim := twoFreqKernel_basic_and_near_collision.2.2.1
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hlim) 1 one_pos)] with L hL
    by_cases hL0 : L = 0
    · subst hL0; unfold fejerWeightSum; simp [fejerWeight]
    · rw [← twoFreqKernel_zero_eq_weightSum_43a (show 1 ≤ L by omega)]
      rw [Real.dist_eq] at hL
      linarith [(abs_lt.mp hL).2]
  -- `(L : ℝ) ^ (-1/10) → 0`
  have hrp_ev : ∀ᶠ L : ℕ in atTop,
      B / (2 * c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 10) ≤ 1 / 16 := by
    have hlim : Tendsto (fun L : ℕ => B / (2 * c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 10)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).congr fun x => by congr 1; ring
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (B / (2 * c0 ^ 2))
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hlim) (1 / 16) (by norm_num))] with L hL
    rw [Real.dist_eq, sub_zero] at hL
    exact le_trans (le_abs_self _) hL.le
  let L₀ : ℕ := max (Nat.ceil (4 * B) + 4) (Nat.ceil (4 * Real.sqrt B) + 4)
  filter_upwards [hT0_ev, hrp_ev, Filter.eventually_ge_atTop L₀] with L hT0 hsmall hL_ge
  have hL_ge4B : 4 * B ≤ (L : ℝ) := by
    have h1 : Nat.ceil (4 * B) + 4 ≤ L := le_trans (le_max_left _ _) hL_ge
    have h2 : 4 * B ≤ (Nat.ceil (4 * B) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 * B) : ℝ) + 4 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  have hL_ge4sB : 4 * Real.sqrt B ≤ (L : ℝ) := by
    have h1 : Nat.ceil (4 * Real.sqrt B) + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 : 4 * Real.sqrt B ≤ (Nat.ceil (4 * Real.sqrt B) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 * Real.sqrt B) : ℝ) + 4 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  have hL1 : 1 ≤ L := by
    have : 4 ≤ L := le_trans (by dsimp [L₀]; omega) hL_ge
    omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hBL_le : B / (L : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hexp_BL_le2 : Real.exp (B / (L : ℝ)) ≤ 2 :=
    le_trans (Real.exp_le_exp.mpr hBL_le) exp_quarter_le_two_43a
  -- Cutoff `K = ⌊L / √B⌋₊` (note `1 ≤ K ≤ L` and `L / (2 √B) ≤ K ≤ L / √B`)
  let K : ℕ := Nat.floor ((L : ℝ) / Real.sqrt B)
  have hK_le_div : (K : ℝ) ≤ (L : ℝ) / Real.sqrt B := Nat.floor_le (by positivity)
  have hdiv_lt_K1 : (L : ℝ) / Real.sqrt B < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK_ge_half : (L : ℝ) / (2 * Real.sqrt B) ≤ (K : ℝ) := by
    have hdiv_ge4 : 4 ≤ (L : ℝ) / Real.sqrt B := by rw [le_div_iff₀ hsqrtB_pos]; linarith
    have hdiv_ge2 : 2 ≤ (L : ℝ) / (2 * Real.sqrt B) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : (L : ℝ) / Real.sqrt B = 2 * ((L : ℝ) / (2 * Real.sqrt B)) := by ring
    linarith
  have hK1 : 1 ≤ K := by
    have hpos : (1 : ℝ) ≤ (K : ℝ) := by
      have : 2 ≤ (L : ℝ) / (2 * Real.sqrt B) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast hpos
  have hKL : K ≤ L := by
    have : (K : ℝ) ≤ (L : ℝ) := le_trans hK_le_div (div_le_self hLpos.le hsqrtB_ge1)
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  -- Pointwise bounds on `‖1 + J_{B, L}(ℓ)‖`:
  -- (a) Everywhere: `‖1 + J_{B, L}(ℓ)‖ ≤ exp(B / L) ≤ 2`!
  have hJ_everywhere : ∀ ℓ : ℤ, ‖1 + remainingPhaseClosedKernel B L ℓ‖ ≤ 2 := by
    intro ℓ
    unfold remainingPhaseClosedKernel
    simp only [hB_pos, show 0 < L by omega, and_self, ↓reduceIte, add_neg_cancel_left]
    have hBL_pos : 0 < B / (L : ℝ) := by positivity
    have hBL_ne : ((B / (L : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hBL_pos.ne'
    have hs : mellinExponent ℓ ≠ 0 := mellinExponent_ne_zero_43a ℓ
    have hint_eq : (Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) - 1) /
        (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) =
        (((B / (L : ℝ) : ℝ) : ℂ)⁻¹) *
          ∫ v in (0 : ℝ)..(B / (L : ℝ)), Complex.exp (mellinExponent ℓ * (v : ℂ)) := by
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (B / (L : ℝ)),
          HasDerivAt (fun t : ℝ => Complex.exp (mellinExponent ℓ * (t : ℂ)) / mellinExponent ℓ)
            (Complex.exp (mellinExponent ℓ * (v : ℂ))) v := by
        intro v _
        have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) v := by
          simpa using (hasDerivAt_id v).ofReal_comp
        convert (hid.const_mul (mellinExponent ℓ)).cexp.div_const (mellinExponent ℓ) using 1
        field_simp [hs]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 (B / (L : ℝ)))
      rw [hftc]; simp [mul_zero, Complex.exp_zero]; field_simp [hs, hBL_ne]
    rw [hint_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBL_pos]
    have hint_le : ‖∫ v in (0 : ℝ)..(B / (L : ℝ)), Complex.exp (mellinExponent ℓ * (v : ℂ))‖ ≤
        Real.exp (B / (L : ℝ)) * |(B / (L : ℝ)) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hBL_pos.le] at hv
      rw [norm_cexp_mellinExponent_mul_43a]
      exact Real.exp_le_exp.mpr hv.2
    rw [sub_zero, abs_of_pos hBL_pos] at hint_le
    calc (B / (L : ℝ))⁻¹ * ‖∫ v in (0 : ℝ)..(B / (L : ℝ)), Complex.exp (mellinExponent ℓ * (v : ℂ))‖
        ≤ (B / (L : ℝ))⁻¹ * (Real.exp (B / (L : ℝ)) * (B / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Real.exp (B / (L : ℝ)) := by field_simp [hBL_pos.ne']
      _ ≤ 2 := hexp_BL_le2
  -- (b) For `K < |ℓ|`: `‖1 + J_{B, L}(ℓ)‖ ≤ 3 / (4 * √B) ≤ 1 / √B`!
  have hJ_large : ∀ ℓ : ℤ, (K : ℤ) < |ℓ| →
      ‖1 + remainingPhaseClosedKernel B L ℓ‖ ≤ 1 / Real.sqrt B := by
    intro ℓ hℓ_gt
    unfold remainingPhaseClosedKernel
    simp only [hB_pos, show 0 < L by omega, and_self, ↓reduceIte, add_neg_cancel_left]
    rw [norm_div]
    have hnum : ‖Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) - 1‖ ≤ 3 := by
      calc ‖Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) - 1‖
          ≤ ‖Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = Real.exp (B / (L : ℝ)) + 1 := by
            rw [norm_cexp_mellinExponent_mul_43a, norm_one]
        _ ≤ 3 := by linarith
    have habs_ge : (L : ℝ) / Real.sqrt B ≤ (|ℓ| : ℝ) := by
      have h1 : (K : ℤ) + 1 ≤ |ℓ| := by omega
      have h2 : (K : ℝ) + 1 ≤ (|ℓ| : ℝ) := by exact_mod_cast h1
      linarith
    have hlog2_lt1 : Real.log 2 < 1 := by
      have : Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log (by norm_num) (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at this
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hden : 3 * Real.sqrt B ≤ ‖mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < B / (L : ℝ))]
      have hτ : |dyadicFreq ℓ| = (2 * Real.pi / Real.log 2) * (|ℓ| : ℝ) := by
        unfold dyadicFreq
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos]
        rw [show (|ℓ| : ℝ) = |(ℓ : ℝ)| by exact_mod_cast rfl]
        ring
      have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h2pi_log2 : 3 ≤ 2 * Real.pi / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]; linarith
      calc 3 * Real.sqrt B
          = 3 * (B / Real.sqrt B) := by
            have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
            field_simp [hsqrtB_pos.ne']; linarith
        _ = 3 * (((L : ℝ) / Real.sqrt B) * (B / (L : ℝ))) := by
            field_simp [hLpos.ne', hsqrtB_pos.ne']
        _ ≤ (2 * Real.pi / Real.log 2) * ((|ℓ| : ℝ) * (B / (L : ℝ))) :=
            mul_le_mul h2pi_log2 (mul_le_mul_of_nonneg_right habs_ge (by positivity)) (by positivity) (by positivity)
        _ = |dyadicFreq ℓ| * (B / (L : ℝ)) := by rw [hτ]; ring
        _ ≤ ‖mellinExponent ℓ‖ * (B / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right (abs_dyadicFreq_le_norm_mellinExponent_43a ℓ) (by positivity)
    calc ‖Complex.exp (mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)) - 1‖ /
          ‖mellinExponent ℓ * ((B / (L : ℝ) : ℝ) : ℂ)‖
        ≤ 3 / (3 * Real.sqrt B) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / Real.sqrt B := by field_simp [hsqrtB_pos.ne']
  -- Split `fejerL2Sq L` into `|ℓ| ≤ K` and `K < |ℓ|`!
  unfold fejerL2Sq
  let I := Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)
  have hsplit :
      (∑ ℓ ∈ I, fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) =
      (∑ ℓ ∈ I.filter (fun ℓ => |ℓ| ≤ (K : ℤ)),
        fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) +
      (∑ ℓ ∈ I.filter (fun ℓ => ¬ |ℓ| ≤ (K : ℤ)),
        fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not I (fun ℓ => |ℓ| ≤ (K : ℤ)) _).symm
  rw [hsplit]
  have hpart1 :
      (∑ ℓ ∈ I.filter (fun ℓ => |ℓ| ≤ (K : ℤ)),
        fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) ≤
      32 / Real.sqrt B := by
    have hsub_K : I.filter (fun ℓ => |ℓ| ≤ (K : ℤ)) ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro ℓ hℓ
      have hle := (Finset.mem_filter.mp hℓ).2
      rw [Finset.mem_Icc]
      exact abs_le.mp hle
    have h1 : (∑ ℓ ∈ I.filter (fun ℓ => |ℓ| ≤ (K : ℤ)),
          fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) ≤
        4 * ∑ ℓ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), fejerWeight L ℓ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_K fun ℓ hℓ _ => ?_)
      · have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a (Finset.mem_filter.mp hℓ).1
        have hsq : ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2 ≤ 4 := by
          have := hJ_everywhere ℓ; nlinarith [norm_nonneg (1 + remainingPhaseClosedKernel B L ℓ)]
        nlinarith
      · have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_of_abs_le_43a (by
          rw [Finset.mem_Icc] at hℓ; exact abs_le.mpr ⟨by omega, by omega⟩)
        linarith
    have hsmall_w := fejer_small_freq_weight_le_43a hK1 hKL
    -- Bound `(fejerOrder L)^19 / (8 c0^2 K^2) ≤ (B / (2 c0^2)) L^{-1/10} ≤ 1/16 ≤ 1`!
    have hM_le : (fejerOrder L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
      unfold fejerOrder
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow (by exact_mod_cast hL1) (by norm_num))
        (Nat.floor_le (by positivity))
    have hM19 : (fejerOrder L : ℝ) ^ 19 ≤ (L : ℝ) ^ ((19 : ℝ) / 10) := by
      calc (fejerOrder L : ℝ) ^ 19 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 19 :=
            pow_le_pow_left₀ (by positivity) hM_le 19
        _ = (L : ℝ) ^ ((19 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
    have hK2 : (L : ℝ) ^ 2 / (4 * B) ≤ (K : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hK_ge_half 2
      have hsq : ((L : ℝ) / (2 * Real.sqrt B)) ^ 2 = (L : ℝ) ^ 2 / (4 * B) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hB_pos.le]; ring
      linarith
    have hfrac_le : (fejerOrder L : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2) ≤ 1 := by
      have hden_ge : 8 * c0 ^ 2 * ((L : ℝ) ^ 2 / (4 * B)) ≤ 8 * c0 ^ 2 * (K : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hK2 (by positivity)
      have h1 : (fejerOrder L : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2) ≤
          (L : ℝ) ^ ((19 : ℝ) / 10) / (8 * c0 ^ 2 * ((L : ℝ) ^ 2 / (4 * B))) :=
        div_le_div₀ (by positivity) hM19 (by positivity) hden_ge
      have h2 : (L : ℝ) ^ ((19 : ℝ) / 10) / (8 * c0 ^ 2 * ((L : ℝ) ^ 2 / (4 * B))) =
          B / (2 * c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
        have hrp : (L : ℝ) ^ ((19 : ℝ) / 10) / (L : ℝ) ^ 2 = (L : ℝ) ^ (-(1 : ℝ) / 10) := by
          rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_sub hLpos]; congr 1; norm_num
        calc (L : ℝ) ^ ((19 : ℝ) / 10) / (8 * c0 ^ 2 * ((L : ℝ) ^ 2 / (4 * B)))
            = (B / (2 * c0 ^ 2)) * ((L : ℝ) ^ ((19 : ℝ) / 10) / (L : ℝ) ^ 2) := by
              field_simp [hc0_pos.ne', hB_pos.ne', hLpos.ne']; ring
          _ = B / (2 * c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 10) := by rw [hrp]
      linarith
    have h4KL : 4 * (K : ℝ) / (L : ℝ) ≤ 4 / Real.sqrt B := by
      rw [div_le_div_iff₀ hLpos hsqrtB_pos]
      have := mul_le_mul_of_nonneg_right hK_le_div hsqrtB_pos.le
      rw [div_mul_cancel₀ _ hsqrtB_pos.ne'] at this
      linarith
    calc (∑ ℓ ∈ I.filter (fun ℓ => |ℓ| ≤ (K : ℤ)),
            fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2)
        ≤ 4 * ((4 * (K : ℝ) / (L : ℝ)) * (1 + (fejerOrder L : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2))) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hsmall_w (by norm_num))
      _ ≤ 4 * ((4 / Real.sqrt B) * 2) := by
          have h12 : (4 * (K : ℝ) / (L : ℝ)) * (1 + (fejerOrder L : ℝ) ^ 19 / (8 * c0 ^ 2 * (K : ℝ) ^ 2)) ≤
              (4 / Real.sqrt B) * 2 :=
            mul_le_mul h4KL (by linarith) (by positivity) (by positivity)
          linarith
      _ = 32 / Real.sqrt B := by ring
  have hpart2 :
      (∑ ℓ ∈ I.filter (fun ℓ => ¬ |ℓ| ≤ (K : ℤ)),
        fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) ≤
      2 / Real.sqrt B := by
    have h1 : (∑ ℓ ∈ I.filter (fun ℓ => ¬ |ℓ| ≤ (K : ℤ)),
          fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) ≤
        (1 / B) * ∑ ℓ ∈ I, fejerWeight L ℓ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ℓ hℓ _ => ?_)
      · have hmem := (Finset.mem_filter.mp hℓ).1
        have hnot := (Finset.mem_filter.mp hℓ).2
        have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a hmem
        have hgt : (K : ℤ) < |ℓ| := by omega
        have hJ := hJ_large ℓ hgt
        have hsq : ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2 ≤ 1 / B := by
          calc ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2
              ≤ (1 / Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
            _ = 1 / B := by rw [div_pow, one_pow, Real.sq_sqrt hB_pos.le]
        have := mul_le_mul_of_nonneg_left hsq hw
        linarith
      · have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a hℓ
        exact mul_nonneg (by positivity) hw
    have hB_ge_sB : Real.sqrt B ≤ B := by
      have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
      nlinarith
    have hinv : 1 / B ≤ 1 / Real.sqrt B := one_div_le_one_div_of_le hsqrtB_pos hB_ge_sB
    calc (∑ ℓ ∈ I.filter (fun ℓ => ¬ |ℓ| ≤ (K : ℤ)),
            fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2)
        ≤ (1 / B) * fejerWeightSum L := h1
      _ ≤ (1 / Real.sqrt B) * 2 := mul_le_mul hinv hT0 (by
          unfold fejerWeightSum
          exact Finset.sum_nonneg fun ℓ hℓ => fejerWeight_nonneg_43a hℓ)
          (by positivity)
      _ = 2 / Real.sqrt B := by ring
  have hsum_le40 : 32 / Real.sqrt B + 2 / Real.sqrt B ≤ 40 / Real.sqrt B := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsqrtB_pos.le
  linarith [hpart1, hpart2, hsum_le40]

private lemma source_ray_band_hasSum_43a {ε B : ℝ} (hε : 0 ≤ ε) (hεB : ε < B) {L : ℕ} (hL : 0 < L)
    (ℓ : ℤ) (m : ℕ) {z : ℕ} (hz_odd : z % 2 = 1) (hz_div : IsDivergentOrbit z) :
    HasSum
      (fun k : ℕ => (omegaPhase ℓ) ^ (m + 1 + k) *
        ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
        dyadicPhase ℓ (syrOdd z k : ℝ) *
        remainingPhaseBandCutLoss ε B L ℓ (syrOdd z k))
      (((locSource m z * rDiscInf z : ℝ) : ℂ) *
        cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
        (remainingPhasePartialKernel_43a B L ℓ (remainingPhase z) -
          mellinExponent ℓ * ∫ v in (0 : ℝ)..min (remainingPhase z) (ε / (L : ℝ)),
            Complex.exp (mellinExponent ℓ * (v : ℂ)) *
              ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ))) := by
  have hB : 0 < B := lt_of_le_of_lt hε hεB
  let c : ℝ := ε / (L : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  let g : ℝ → ℂ := fun v =>
    Complex.exp (mellinExponent ℓ * (v : ℂ)) *
      ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)
  have hg_cont : Continuous g := continuous_cut_integrand_43a B L ℓ
  have hlim_max : Tendsto (fun k : ℕ => max (remainingPhase (syrOdd z k)) c) atTop (nhds c) := by
    have h1 := (remainingPhase_tendsto_zero_43a hz_odd hz_div).max (tendsto_const_nhds (x := c))
    rwa [max_eq_right hc_nn] at h1
  have hint_hasSum0 := hasSum_intervalIntegral_telescoping_43a g hg_cont
    (fun k => max (remainingPhase (syrOdd z k)) c) c (Real.exp (max (remainingPhase z) c))
    (Real.exp_pos _)
    (fun _ => le_max_right _ _)
    (fun k => max_le_max_right c (by
      rw [syrOdd_succ_43a]
      exact (remainingPhase_syr_lt_43a (syrOdd_odd_43a hz_odd k)
        (isDivergentOrbit_syrOdd_43a hz_odd hz_div k)).le))
    (fun v hvc hv1 => by
      dsimp [g]
      rw [norm_mul, norm_cexp_mellinExponent_mul_43a, Complex.norm_real, Real.norm_eq_abs]
      have hv_nn : 0 ≤ v := le_trans hc_nn hvc
      have hmax1 : |max (0 : ℝ) (1 - (L : ℝ) * v / B)| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        have hnn : 0 ≤ (L : ℝ) * v / B := by positivity
        exact max_le zero_le_one (by linarith)
      have h0 : max (remainingPhase (syrOdd z 0)) c = max (remainingPhase z) c := rfl
      rw [h0] at hv1
      calc Real.exp v * |max (0 : ℝ) (1 - (L : ℝ) * v / B)|
          ≤ Real.exp (max (remainingPhase z) c) * 1 :=
            mul_le_mul (Real.exp_le_exp.mpr hv1) hmax1 (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (max (remainingPhase z) c) := mul_one _)
    hlim_max
  have hint_eq_sub : ∫ v in c..max (remainingPhase z) c, g v =
      (∫ v in (0 : ℝ)..remainingPhase z, g v) -
        ∫ v in (0 : ℝ)..min (remainingPhase z) c, g v := by
    rcases le_total (remainingPhase z) c with hle | hge
    · rw [max_eq_right hle, min_eq_left hle, intervalIntegral.integral_same, sub_self]
    · rw [max_eq_left hge, min_eq_right hge]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) c (remainingPhase z))
      rw [← hadd, add_sub_cancel_left]
  have hint_hasSum : HasSum
      (fun k : ℕ => ∫ v in max (remainingPhase (syrOdd z (k + 1))) c..max (remainingPhase (syrOdd z k)) c, g v)
      ((∫ v in (0 : ℝ)..remainingPhase z, g v) -
        ∫ v in (0 : ℝ)..min (remainingPhase z) c, g v) := by
    simpa only [show max (remainingPhase (syrOdd z 0)) c = max (remainingPhase z) c from rfl,
      hint_eq_sub] using hint_hasSum0
  have hscaled := (hint_hasSum.mul_left (mellinExponent ℓ)).mul_left
    (((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z))
  unfold remainingPhasePartialKernel_43a
  rw [mul_sub] at hscaled
  refine hscaled.congr_fun fun k => ?_
  have hk_odd := syrOdd_odd_43a hz_odd k
  have hk_div := isDivergentOrbit_syrOdd_43a hz_odd hz_div k
  have hsuc : syr (syrOdd z k) = syrOdd z (k + 1) := (syrOdd_succ_43a z k).symm
  unfold remainingPhaseBandCutLoss
  simp only [hk_odd, hk_div, hε, hεB, hL, and_self, ↓reduceIte, hsuc]
  rw [source_ray_factor_eq_43a ℓ m hz_odd hz_div k]
  congr 2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  dsimp [g]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- **Pillar 2.3 (`remainingPhase_closed_form_and_localization`):**
1. Exact source-propagated closed form `J_{B, L}(ℓ) = -1 + (exp(s_ℓ B / L) - 1) / (s_ℓ B / L)`
   whenever `B / L ≤ d(z)`, and exact ray-sum evaluation of `S_{ℓ, B, L}`.
2. For every fixed `B > 0`, uniform convergence
   `sup_{ℓ ∈ ℤ} ‖S_{ℓ, B, L} - J_{B, L}(ℓ) * atomicFourierCoeff ℓ‖ → 0` as `L → ∞`.
3. **Remaining-phase localization theorem:**
   `lim_{B → ∞} limsup_{L → ∞} ‖S_{ℓ, B, L} - S_ℓ‖_{L, w} = 0`
   (i.e. `∀ η > 0, ∃ B₀ ≥ 1, ∀ B ≥ B₀, ∀ᶠ L in atTop, √(fejerL2Sq L (S_{·, B, L} - S_·)) < η`).
4. **Two-sided `[ε/L, B/L]` remaining-phase band localization:**
   for `0 ≤ ε < B`, the removed inner band `[0, ε/L]` shifts the Fejér `L^2` norm by at most
   `O(ε * exp(ε))`, so as `ε → 0+` and `B → ∞`,
   `∀ η > 0, ∃ ε₀ > 0, ∃ B₀ ≥ 1, ∀ ε ∈ [0, ε₀], ∀ B ≥ B₀, ∀ᶠ L in atTop, √(fejerL2Sq L (S_{·, [ε/L, B/L]} - S_·)) < η`. -/
theorem remainingPhase_closed_form_and_localization :
    (∀ {B : ℝ}, 0 < B → ∀ {L : ℕ}, 0 < L → ∀ (ℓ : ℤ) (m : ℕ) {z : ℕ},
        z % 2 = 1 → IsDivergentOrbit z →
      B / (L : ℝ) ≤ remainingPhase z →
      HasSum
        (fun k : ℕ => (omegaPhase ℓ) ^ (m + 1 + k) *
          ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
          dyadicPhase ℓ (syrOdd z k : ℝ) *
          remainingPhaseCutLoss B L ℓ (syrOdd z k))
        (((locSource m z * rDiscInf z : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
          remainingPhaseClosedKernel B L ℓ)) ∧
    (∀ {B : ℝ}, 0 < B → ∀ η > 0, ∀ᶠ L : ℕ in atTop, ∀ ℓ : ℤ,
      ‖remainingPhaseLocalizedDefect B L ℓ -
        remainingPhaseClosedKernel B L ℓ * atomicFourierCoeff ℓ‖ < η) ∧
    (∀ η > 0, ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ᶠ L : ℕ in atTop,
      Real.sqrt (fejerL2Sq L (fun ℓ =>
        remainingPhaseLocalizedDefect B L ℓ - twistedTotalDefectLim ℓ)) < η) ∧
    (∀ η > 0, ∃ ε₀ > 0, ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ B ≥ B₀, ∀ᶠ L : ℕ in atTop,
        Real.sqrt (fejerL2Sq L (fun ℓ =>
          remainingPhaseBandDefect ε B L ℓ - twistedTotalDefectLim ℓ)) < η) := by
  -- Part 1: Exact source-propagated closed form when `B / L ≤ d(z)`
  have hpart1 : ∀ {B : ℝ} (hB : 0 < B) {L : ℕ} (hL : 0 < L) (ℓ : ℤ) (m : ℕ) {z : ℕ}
      (hz_odd : z % 2 = 1) (hz_div : IsDivergentOrbit z),
      B / (L : ℝ) ≤ remainingPhase z →
      HasSum
        (fun k : ℕ => (omegaPhase ℓ) ^ (m + 1 + k) *
          ((locSource m z * rDiscProd z k : ℝ) : ℂ) *
          dyadicPhase ℓ (syrOdd z k : ℝ) *
          remainingPhaseCutLoss B L ℓ (syrOdd z k))
        (((locSource m z * rDiscInf z : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
          remainingPhaseClosedKernel B L ℓ) := by
    intro B hB L hL ℓ m z hz_odd hz_div hle
    have h1 := source_ray_cut_hasSum_43a hB hL ℓ m hz_odd hz_div
    rwa [remainingPhasePartialKernel_eq_J_of_le_43a hB hL ℓ hle] at h1
  -- Reusable row-norm summability of `sourceL1Norm`
  have hsrc_summ : Summable sourceL1Norm := sourceL1Norm_summable_43a
  -- Part 2: Uniform convergence `sup_ℓ ‖S_{ℓ, B, L} - J_{B, L}(ℓ) * μ̂(ℓ)‖ → 0`
  have hpart2 : ∀ {B : ℝ}, 0 < B → ∀ η > 0, ∀ᶠ L : ℕ in atTop, ∀ ℓ : ℤ,
      ‖remainingPhaseLocalizedDefect B L ℓ -
        remainingPhaseClosedKernel B L ℓ * atomicFourierCoeff ℓ‖ < η := by
    intro B hB η hη
    -- Choose cutoff `M₀` so `∑'_{m ≥ M₀} sourceL1Norm m < η / 20`
    have htail_zero : Tendsto (fun M₀ : ℕ => ∑' m : ℕ, if M₀ ≤ m then sourceL1Norm m else 0) atTop (nhds 0) := by
      have h1 : Tendsto (fun M₀ : ℕ => (∑' m : ℕ, sourceL1Norm m) - ∑ m ∈ Finset.range M₀, sourceL1Norm m)
          atTop (nhds ((∑' m : ℕ, sourceL1Norm m) - ∑' m : ℕ, sourceL1Norm m)) :=
        tendsto_const_nhds.sub hsrc_summ.hasSum.tendsto_sum_nat
      rw [sub_self] at h1
      refine h1.congr fun M₀ => ?_
      have hsp := (hsrc_summ.sum_add_tsum_nat_add M₀).symm
      have hshift : (∑' m : ℕ, if M₀ ≤ m then sourceL1Norm m else 0) =
          ∑' k : ℕ, sourceL1Norm (k + M₀) := by
        have hs1 : Summable (fun m : ℕ => if M₀ ≤ m then sourceL1Norm m else 0) :=
          hsrc_summ.of_nonneg_of_le (fun m => by split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])
            (fun m => by split_ifs <;> [exact le_rfl; exact sourceL1Norm_nonneg m])
        have hfin : (∑ m ∈ Finset.range M₀, sourceL1Norm m) +
            (∑' m : ℕ, if M₀ ≤ m then sourceL1Norm m else 0) = ∑' m : ℕ, sourceL1Norm m := by
          have hfin_eq : (∑ m ∈ Finset.range M₀, sourceL1Norm m) =
              ∑' m : ℕ, if m < M₀ then sourceL1Norm m else 0 := by
            rw [tsum_eq_sum (s := Finset.range M₀) fun m hm => by
              rw [Finset.mem_range] at hm; simp [hm]]
            exact Finset.sum_congr rfl fun m hm => by rw [Finset.mem_range] at hm; simp [hm]
          have hs0 : Summable (fun m : ℕ => if m < M₀ then sourceL1Norm m else 0) :=
            summable_of_ne_finset_zero (s := Finset.range M₀) fun m hm => by
              rw [Finset.mem_range] at hm; simp [hm]
          rw [hfin_eq, ← hs0.tsum_add hs1]
          congr 1; funext m; by_cases hlt : m < M₀
          · simp [hlt, show ¬ M₀ ≤ m by omega]
          · simp [hlt, show M₀ ≤ m by omega]
        linarith
      linarith
    obtain ⟨M₀, hM0⟩ := (Metric.tendsto_atTop.mp htail_zero) (η / 20) (by positivity)
    have hM0_lt : (∑' m : ℕ, if M₀ ≤ m then sourceL1Norm m else 0) < η / 20 := by
      have h1 := hM0 M₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m => by
        split_ifs <;> [exact sourceL1Norm_nonneg m; exact le_rfl])] at h1
      exact h1
    -- For every `m < M₀` and `z < 3^(m+1)` odd divergent, `d(z) ≥ 1 / (z + 1) ≥ 1 / (3^M₀ + 1)`!
    -- So as soon as `L ≥ max (Nat.ceil (4 * B) + 4) (Nat.ceil (B * (3^M₀ + 1)) + 2)`, EVERY `m < M₀` has `B / L ≤ d(z)`!
    let L₁ : ℕ := max (Nat.ceil (4 * B) + 4) (Nat.ceil (B * ((3 : ℝ) ^ M₀ + 1)) + 2)
    filter_upwards [Filter.eventually_ge_atTop L₁] with L hL_ge ℓ
    have hL1 : 1 ≤ L := by
      have : 4 ≤ L := le_trans (by dsimp [L₁]; omega) hL_ge
      omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hBL_le : B / (L : ℝ) ≤ 1 / 4 := by
      have h1 : Nat.ceil (4 * B) + 4 ≤ L := le_trans (le_max_left _ _) hL_ge
      have h2 : 4 * B ≤ (Nat.ceil (4 * B) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 * B) : ℝ) + 4 ≤ (L : ℝ) := by exact_mod_cast h1
      rw [div_le_iff₀ hLpos]; linarith
    have hexp_le2 : Real.exp (B / (L : ℝ)) ≤ 2 :=
      le_trans (Real.exp_le_exp.mpr hBL_le) exp_quarter_le_two_43a
    have hBL_small : B / (L : ℝ) ≤ 1 / ((3 : ℝ) ^ M₀ + 1) := by
      have h1 : Nat.ceil (B * ((3 : ℝ) ^ M₀ + 1)) + 2 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : B * ((3 : ℝ) ^ M₀ + 1) ≤ (Nat.ceil (B * ((3 : ℝ) ^ M₀ + 1)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (B * ((3 : ℝ) ^ M₀ + 1)) : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast h1
      rw [div_le_div_iff₀ hLpos (by positivity)]; linarith
    -- Evaluate `remainingPhaseLocalizedDefect B L ℓ` row by row via `source_ray_cut_hasSum_43a`
    let fS : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if z % 2 = 1 ∧ IsDivergentOrbit z then
        ((locSource m z * rDiscInf z : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
          remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)
      else 0
    let fJ : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if z % 2 = 1 ∧ IsDivergentOrbit z then
        ((locSource m z * rDiscInf z : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
          remainingPhaseClosedKernel B L ℓ
      else 0
    have hS_eq : remainingPhaseLocalizedDefect B L ℓ = ∑' m : ℕ, fS m := by
      unfold remainingPhaseLocalizedDefect
      congr 1; funext m
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with hz
      · exact (source_ray_cut_hasSum_43a hB (show 0 < L by omega) ℓ m hz.1 hz.2).tsum_eq
      · rfl
    have hJ_norm_le : ‖remainingPhaseClosedKernel B L ℓ‖ ≤ 5 := by
      have := norm_remainingPhasePartialKernel_le_43a hB (show 0 < L by omega) ℓ (by positivity : (0 : ℝ) ≤ B / (L : ℝ))
      rw [remainingPhasePartialKernel_eq_J_of_le_43a hB (show 0 < L by omega) ℓ le_rfl] at this
      linarith
    have hrow_fS : ∀ m : ℕ, ‖fS m‖ ≤ 5 * sourceL1Norm m := by
      intro m
      dsimp [fS]
      calc ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ IsDivergentOrbit z then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
                remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)
            else 0‖
          ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)),
            ‖if z % 2 = 1 ∧ IsDivergentOrbit z then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
                remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)
            else 0‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), 5 * |locSource m z| := by
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs with hz
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                cPhase_norm_43a, mul_one, abs_of_nonneg (rDiscInf_nonneg z)]
              have hpk := norm_remainingPhasePartialKernel_le_43a hB (show 0 < L by omega) ℓ (remainingPhase_nonneg_43a z)
              have hR1 := rDiscInf_le_one z
              have hpk5 : ‖remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)‖ ≤ 5 := by linarith
              calc |locSource m z| * rDiscInf z * ‖remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)‖
                  ≤ |locSource m z| * 1 * 5 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)) hpk5 (norm_nonneg _) (by positivity)
                _ = 5 * |locSource m z| := by ring
            · rw [norm_zero]; positivity
        _ = 5 * sourceL1Norm m := by rw [← Finset.mul_sum]; rfl
    have hrow_fJ : ∀ m : ℕ, ‖fJ m‖ ≤ 5 * sourceL1Norm m := by
      intro m
      dsimp [fJ]
      calc ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ IsDivergentOrbit z then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
                remainingPhaseClosedKernel B L ℓ
            else 0‖
          ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), 5 * |locSource m z| := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
            split_ifs with hz
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                cPhase_norm_43a, mul_one, abs_of_nonneg (rDiscInf_nonneg z)]
              have hR1 := rDiscInf_le_one z
              calc |locSource m z| * rDiscInf z * ‖remainingPhaseClosedKernel B L ℓ‖
                  ≤ |locSource m z| * 1 * 5 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)) hJ_norm_le (norm_nonneg _) (by positivity)
                _ = 5 * |locSource m z| := by ring
            · rw [norm_zero]; positivity
        _ = 5 * sourceL1Norm m := by rw [← Finset.mul_sum]; rfl
    have hfS_summ : Summable fS :=
      ((hsrc_summ.mul_left 5).of_nonneg_of_le (fun _ => norm_nonneg _) hrow_fS).of_norm
    have hfJ_summ : Summable fJ :=
      ((hsrc_summ.mul_left 5).of_nonneg_of_le (fun _ => norm_nonneg _) hrow_fJ).of_norm
    have hJ_eq : remainingPhaseClosedKernel B L ℓ * atomicFourierCoeff ℓ = ∑' m : ℕ, fJ m := by
      unfold atomicFourierCoeff
      rw [← tsum_mul_left]
      congr 1; funext m
      dsimp [fJ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hS_eq, hJ_eq, ← hfS_summ.tsum_sub hfJ_summ]
    have hdiff_le : ∀ m : ℕ, ‖fS m - fJ m‖ ≤ if M₀ ≤ m then 10 * sourceL1Norm m else 0 := by
      intro m
      by_cases hm : M₀ ≤ m
      · simp only [hm, ↓reduceIte]
        calc ‖fS m - fJ m‖ ≤ ‖fS m‖ + ‖fJ m‖ := norm_sub_le _ _
          _ ≤ 5 * sourceL1Norm m + 5 * sourceL1Norm m := add_le_add (hrow_fS m) (hrow_fJ m)
          _ = 10 * sourceL1Norm m := by ring
      · simp only [hm, ↓reduceIte]
        have hEq_m : fS m = fJ m := by
          dsimp [fS, fJ]
          refine Finset.sum_congr rfl fun z hz => ?_
          split_ifs with hzd
          · congr 1
            have hz_lt : z < 3 ^ (m + 1) := Finset.mem_range.mp hz
            have hm_le : m + 1 ≤ M₀ := by omega
            have hz_le3 : (z : ℝ) ≤ (3 : ℝ) ^ M₀ := by
              have h1 : z ≤ 3 ^ (m + 1) := hz_lt.le
              have h2 : 3 ^ (m + 1) ≤ 3 ^ M₀ := Nat.pow_le_pow_right (by norm_num) hm_le
              exact_mod_cast le_trans h1 h2
            have hd_ge : B / (L : ℝ) ≤ remainingPhase z := by
              calc B / (L : ℝ) ≤ 1 / ((3 : ℝ) ^ M₀ + 1) := hBL_small
                _ ≤ 1 / ((z : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
                _ ≤ remainingPhase z := remainingPhase_ge_inv_add_one_43a hzd.1 hzd.2
            exact remainingPhasePartialKernel_eq_J_of_le_43a hB (show 0 < L by omega) ℓ hd_ge
          · rfl
        rw [hEq_m, sub_self, norm_zero]
    have hdiff_summ : Summable (fun m => ‖fS m - fJ m‖) :=
      ((hsrc_summ.mul_left 10).of_nonneg_of_le (fun _ => norm_nonneg _) fun m =>
        le_trans (norm_sub_le _ _) (by linarith [hrow_fS m, hrow_fJ m]))
    have htail_summ : Summable (fun m => if M₀ ≤ m then 10 * sourceL1Norm m else 0) :=
      (hsrc_summ.mul_left 10).of_nonneg_of_le
        (fun m => by split_ifs <;> [exact mul_nonneg (by norm_num) (sourceL1Norm_nonneg m); exact le_rfl])
        (fun m => by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (sourceL1Norm_nonneg m)])
    calc ‖∑' m : ℕ, (fS m - fJ m)‖
        ≤ ∑' m : ℕ, ‖fS m - fJ m‖ := norm_tsum_le_tsum_norm hdiff_summ
      _ ≤ ∑' m : ℕ, (if M₀ ≤ m then 10 * sourceL1Norm m else 0) :=
          Summable.tsum_le_tsum hdiff_le hdiff_summ htail_summ
      _ = 10 * ∑' m : ℕ, (if M₀ ≤ m then sourceL1Norm m else 0) := by
          rw [← tsum_mul_left]; congr 1; funext m; split_ifs <;> ring
      _ < 10 * (η / 20) := by linarith
      _ < η := by linarith
  -- Uniform bound `C_μ := ∑'_m sourceL1Norm m + 1` on `‖atomicFourierCoeff ℓ‖`
  let C_μ : ℝ := (∑' m : ℕ, sourceL1Norm m) + 1
  have hCμ_pos : 0 < C_μ := by
    have : 0 ≤ ∑' m : ℕ, sourceL1Norm m := tsum_nonneg sourceL1Norm_nonneg
    dsimp [C_μ]; linarith
  have hatom_le : ∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ ≤ C_μ := by
    intro ℓ
    unfold atomicFourierCoeff
    have hrow : ∀ m : ℕ, ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
        else 0‖ ≤ sourceL1Norm m := by
      intro m
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
      split_ifs with hz
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, cPhase_norm_43a, mul_one,
          abs_of_nonneg (rDiscInf_nonneg z)]
        calc |locSource m z| * rDiscInf z ≤ |locSource m z| * 1 :=
              mul_le_mul_of_nonneg_left (rDiscInf_le_one z) (abs_nonneg _)
          _ = |locSource m z| := mul_one _
      · rw [norm_zero]; exact abs_nonneg _
    have hsumm : Summable (fun m => ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
        else 0‖) := hsrc_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hrow
    calc ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
          else 0‖
        ≤ ∑' m : ℕ, ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
          if z % 2 = 1 ∧ IsDivergentOrbit z then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) *
              cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
          else 0‖ := norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' m : ℕ, sourceL1Norm m := Summable.tsum_le_tsum hrow hsumm hsrc_summ
      _ ≤ C_μ := by dsimp [C_μ]; linarith
  -- Reusable `T_L(0) ≤ 2` eventually
  have hT0_ev : ∀ᶠ L : ℕ in atTop, fejerWeightSum L ≤ 2 := by
    filter_upwards [Filter.eventually_atTop.mpr
      ((Metric.tendsto_atTop.mp twoFreqKernel_basic_and_near_collision.2.2.1) 1 one_pos)] with L hL
    by_cases hL0 : L = 0
    · subst hL0; unfold fejerWeightSum; simp [fejerWeight]
    · rw [← twoFreqKernel_zero_eq_weightSum_43a (show 1 ≤ L by omega)]
      rw [Real.dist_eq] at hL; linarith [(abs_lt.mp hL).2]
  -- Part 3: Remaining-phase localization `lim_{B → ∞} limsup_{L → ∞} ‖S_{ℓ, B, L} - S_ℓ‖_{L, w} = 0`
  have hpart3 : ∀ η > 0, ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B ≥ B₀, ∀ᶠ L : ℕ in atTop,
      Real.sqrt (fejerL2Sq L (fun ℓ =>
        remainingPhaseLocalizedDefect B L ℓ - twistedTotalDefectLim ℓ)) < η := by
    intro η hη
    let B₀ : ℝ := max 1 ((4 * C_μ ^ 2 * 40 / (η / 3) ^ 2) ^ 2 + 1)
    refine ⟨B₀, le_max_left _ _, fun B hB => ?_⟩
    have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have h1_ev := hpart2 hB_pos (η / 6) (by positivity)
    have h2_ev := fejerL2Sq_one_add_J_eventually_le_43a hB1
    have h3_ev : ∀ᶠ L : ℕ in atTop, fejerL2Sq L twistedCutoffConst < (η / 3) ^ 2 := by
      filter_upwards [Filter.eventually_atTop.mpr
        ((Metric.tendsto_atTop.mp fejerL2Sq_twistedCutoffConst_tendsto_zero_43a)
          ((η / 3) ^ 2) (by positivity))] with L hL
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (fejerL2Sq_nonneg_43a L _)] at hL
      exact hL
    filter_upwards [h1_ev, h2_ev, h3_ev, hT0_ev] with L h1 h2 h3 hT0
    -- Split `S_{ℓ, B, L} - S_ℓ = (S_{ℓ, B, L} - J * μ̂) + ((1 + J) * μ̂) - (S_ℓ + μ̂)`!
    let f1 : ℤ → ℂ := fun ℓ => remainingPhaseLocalizedDefect B L ℓ -
      remainingPhaseClosedKernel B L ℓ * atomicFourierCoeff ℓ
    let f2 : ℤ → ℂ := fun ℓ => (1 + remainingPhaseClosedKernel B L ℓ) * atomicFourierCoeff ℓ
    let f3 : ℤ → ℂ := fun ℓ => -twistedCutoffConst ℓ
    have hsplit : (fun ℓ => remainingPhaseLocalizedDefect B L ℓ - twistedTotalDefectLim ℓ) =
        fun ℓ => (f1 ℓ + f2 ℓ) + f3 ℓ := by
      funext ℓ
      have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
      dsimp [f1, f2, f3]
      linear_combination hcons
    rw [hsplit]
    have htri1 := fejerL2_sqrt_add_le_43a L (fun ℓ => f1 ℓ + f2 ℓ) f3
    have htri2 := fejerL2_sqrt_add_le_43a L f1 f2
    have hnorm1 : Real.sqrt (fejerL2Sq L f1) < η / 3 := by
      have hsq : fejerL2Sq L f1 ≤ (η / 6) ^ 2 * fejerWeightSum L := by
        unfold fejerL2Sq fejerWeightSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a hℓ
        have hlt := (h1 ℓ).le
        have hpow : ‖f1 ℓ‖ ^ 2 ≤ (η / 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt 2
        nlinarith
      have hsq2 : fejerL2Sq L f1 < (η / 3) ^ 2 := by
        have hle : (η / 6) ^ 2 * fejerWeightSum L ≤ (η / 6) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hT0 (sq_nonneg _)
        have hhalf : (η / 6) ^ 2 * 2 = (η / 3) ^ 2 / 2 := by ring
        linarith [sq_pos_of_pos (show 0 < η / 3 by linarith)]
      exact (Real.sqrt_lt' (by positivity)).mpr hsq2
    have hnorm2 : Real.sqrt (fejerL2Sq L f2) < η / 3 := by
      have hsq : fejerL2Sq L f2 ≤ C_μ ^ 2 * (40 / Real.sqrt B) := by
        have hle1 : fejerL2Sq L f2 ≤ C_μ ^ 2 * fejerL2Sq L (fun ℓ => 1 + remainingPhaseClosedKernel B L ℓ) := by
          unfold fejerL2Sq; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a hℓ
          dsimp [f2]; rw [norm_mul, mul_pow]
          have ha2 : ‖atomicFourierCoeff ℓ‖ ^ 2 ≤ C_μ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hatom_le ℓ) 2
          have hnn : 0 ≤ fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2 :=
            mul_nonneg hw (sq_nonneg _)
          calc fejerWeight L ℓ * (‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2 * ‖atomicFourierCoeff ℓ‖ ^ 2)
              = (fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) * ‖atomicFourierCoeff ℓ‖ ^ 2 := by ring
            _ ≤ (fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) * C_μ ^ 2 :=
                mul_le_mul_of_nonneg_left ha2 hnn
            _ = C_μ ^ 2 * (fejerWeight L ℓ * ‖1 + remainingPhaseClosedKernel B L ℓ‖ ^ 2) := by ring
        exact le_trans hle1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have hB_gt : (4 * C_μ ^ 2 * 40 / (η / 3) ^ 2) ^ 2 < B := by
        have hge : (4 * C_μ ^ 2 * 40 / (η / 3) ^ 2) ^ 2 + 1 ≤ B := le_trans (le_max_right _ _) hB
        linarith
      exact (Real.sqrt_lt' (by positivity)).mpr (by
        have hsB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
        have hsB_gt : 4 * C_μ ^ 2 * 40 / (η / 3) ^ 2 < Real.sqrt B := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_μ ^ 2 * 40 / (η / 3) ^ 2)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hB_gt
        have hmul := mul_lt_mul_of_pos_right hsB_gt (show 0 < (η / 3) ^ 2 by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        have hlt2 : C_μ ^ 2 * (40 / Real.sqrt B) < (η / 3) ^ 2 := by
          rw [show C_μ ^ 2 * (40 / Real.sqrt B) = (C_μ ^ 2 * 40) / Real.sqrt B by ring,
            div_lt_iff₀ hsB_pos]
          nlinarith [sq_pos_of_pos hCμ_pos]
        exact lt_of_le_of_lt hsq hlt2)
    have hnorm3 : Real.sqrt (fejerL2Sq L f3) < η / 3 := by
      have heq : fejerL2Sq L f3 = fejerL2Sq L twistedCutoffConst := by
        unfold fejerL2Sq; refine Finset.sum_congr rfl fun ℓ _ => by dsimp [f3]; rw [norm_neg]
      rw [heq]; exact (Real.sqrt_lt' (by positivity)).mpr h3
    linarith
  -- Part 4: Two-sided `[ε/L, B/L]` remaining-phase band localization!
  have hpart4 : ∀ η > 0, ∃ ε₀ > 0, ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ B ≥ B₀, ∀ᶠ L : ℕ in atTop,
        Real.sqrt (fejerL2Sq L (fun ℓ =>
          remainingPhaseBandDefect ε B L ℓ - twistedTotalDefectLim ℓ)) < η := by
    intro η hη
    obtain ⟨B₀, hB0_ge1, hB0⟩ := hpart3 (η / 2) (by linarith)
    let ε₀ : ℝ := min (1 / 4) (η / (128 * C_μ))
    refine ⟨ε₀, lt_min (by norm_num) (by positivity), B₀, hB0_ge1, fun ε hε_nn hε_le B hB => ?_⟩
    have hB1 : 1 ≤ B := le_trans hB0_ge1 hB
    have hεB : ε < B := by
      have : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
      linarith
    filter_upwards [hB0 B hB, hT0_ev, Filter.eventually_ge_atTop 2] with L hloc hT0 hL2
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    -- Bound `‖S_{ℓ, [ε/L, B/L]} - S_{ℓ, B, L}‖ ≤ 32 * C_μ * ε` for ALL `|ℓ| < L`!
    have hdiff_pt : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        ‖remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ‖ ≤ 32 * C_μ * ε := by
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have hℓ_abs : (|ℓ| : ℝ) ≤ (L : ℝ) := by
        have : |ℓ| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      have hε_le_q : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
      have hεL_le : ε / (L : ℝ) ≤ 1 / 4 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        exact le_trans (div_le_self hε_nn hL1) hε_le_q
      have hexp_εL : Real.exp (ε / (L : ℝ)) ≤ 2 :=
        le_trans (Real.exp_le_exp.mpr hεL_le) exp_quarter_le_two_43a
      -- Bound `‖mellinExponent ℓ‖ * (ε / L) * exp(ε / L) ≤ 32 * ε`!
      have hsL_le : ‖mellinExponent ℓ‖ * (ε / (L : ℝ)) * Real.exp (ε / (L : ℝ)) ≤ 32 * ε := by
        have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
        have hτ_le10 : |dyadicFreq ℓ| ≤ 15 * (L : ℝ) := by
          unfold dyadicFreq
          have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
          have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos,
            show |(ℓ : ℝ)| = (|ℓ| : ℝ) by exact_mod_cast rfl]
          rw [div_le_iff₀ hlog2_pos]
          calc 2 * Real.pi * (|ℓ| : ℝ)
              ≤ 2 * 4 * (L : ℝ) := by
                have h1 : 2 * Real.pi ≤ 2 * 4 := by linarith
                exact mul_le_mul h1 hℓ_abs (by positivity) (by norm_num)
            _ ≤ 15 * (L : ℝ) * (0.69 : ℝ) := by nlinarith
            _ ≤ 15 * (L : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity)
        have hnorm_s16 : ‖mellinExponent ℓ‖ ≤ 16 * (L : ℝ) := by
          have h1 := norm_mellinExponent_le_43a ℓ
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
          linarith
        calc ‖mellinExponent ℓ‖ * (ε / (L : ℝ)) * Real.exp (ε / (L : ℝ))
            ≤ (16 * (L : ℝ)) * (ε / (L : ℝ)) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hnorm_s16 (by positivity)) hexp_εL
                (Real.exp_pos _).le (by positivity)
          _ = 32 * ε := by field_simp [hLpos.ne']; ring
      -- Express difference row-by-row via `source_ray_band_hasSum_43a` and `source_ray_cut_hasSum_43a`
      let dRow : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          -(((locSource m z * rDiscInf z : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
            (mellinExponent ℓ * ∫ v in (0 : ℝ)..min (remainingPhase z) (ε / (L : ℝ)),
              Complex.exp (mellinExponent ℓ * (v : ℂ)) *
                ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)))
        else 0
      have hdRow_le : ∀ m : ℕ, ‖dRow m‖ ≤ (32 * ε) * sourceL1Norm m := by
        intro m
        dsimp [dRow]
        calc ‖∑ z ∈ Finset.range (3 ^ (m + 1)), _‖
            ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), (32 * ε) * |locSource m z| := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
              split_ifs with hz
              · rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  cPhase_norm_43a, mul_one, abs_of_nonneg (rDiscInf_nonneg z), norm_mul]
                have hc_nn : 0 ≤ min (remainingPhase z) (ε / (L : ℝ)) :=
                  le_min (remainingPhase_nonneg_43a z) (by positivity)
                have hc_le : min (remainingPhase z) (ε / (L : ℝ)) ≤ ε / (L : ℝ) := min_le_right _ _
                have hint_le : ‖∫ v in (0 : ℝ)..min (remainingPhase z) (ε / (L : ℝ)),
                    Complex.exp (mellinExponent ℓ * (v : ℂ)) *
                      ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)‖ ≤
                    Real.exp (ε / (L : ℝ)) * (ε / (L : ℝ)) := by
                  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
                    (a := (0 : ℝ)) (b := min (remainingPhase z) (ε / (L : ℝ)))
                    (C := Real.exp (ε / (L : ℝ)))
                    (f := fun v : ℝ => Complex.exp (mellinExponent ℓ * (v : ℂ)) *
                      ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)) fun v hv => by
                      rw [Set.uIoc_of_le hc_nn] at hv
                      rw [norm_mul, norm_cexp_mellinExponent_mul_43a, Complex.norm_real, Real.norm_eq_abs]
                      have hmax1 : |max (0 : ℝ) (1 - (L : ℝ) * v / B)| ≤ 1 := by
                        rw [abs_of_nonneg (le_max_left _ _)]
                        have hv_nn : 0 ≤ v := hv.1.le
                        have hnn : 0 ≤ (L : ℝ) * v / B := by positivity
                        exact max_le zero_le_one (by linarith)
                      calc Real.exp v * |max (0 : ℝ) (1 - (L : ℝ) * v / B)|
                          ≤ Real.exp (ε / (L : ℝ)) * 1 :=
                            mul_le_mul (Real.exp_le_exp.mpr (le_trans hv.2 hc_le)) hmax1
                              (abs_nonneg _) (Real.exp_pos _).le
                        _ = Real.exp (ε / (L : ℝ)) := mul_one _
                  rw [sub_zero, abs_of_nonneg hc_nn] at hbd
                  exact le_trans hbd (mul_le_mul_of_nonneg_left hc_le (Real.exp_pos _).le)
                have hprod_le : ‖mellinExponent ℓ‖ *
                    ‖∫ v in (0 : ℝ)..min (remainingPhase z) (ε / (L : ℝ)),
                      Complex.exp (mellinExponent ℓ * (v : ℂ)) *
                        ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ)‖ ≤ 32 * ε := by
                  calc ‖mellinExponent ℓ‖ * _
                      ≤ ‖mellinExponent ℓ‖ * (Real.exp (ε / (L : ℝ)) * (ε / (L : ℝ))) :=
                        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
                    _ = ‖mellinExponent ℓ‖ * (ε / (L : ℝ)) * Real.exp (ε / (L : ℝ)) := by ring
                    _ ≤ 32 * ε := hsL_le
                calc |locSource m z| * rDiscInf z * (‖mellinExponent ℓ‖ * _)
                    ≤ |locSource m z| * 1 * (32 * ε) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (rDiscInf_le_one z) (abs_nonneg _))
                        hprod_le (by positivity) (by positivity)
                  _ = (32 * ε) * |locSource m z| := by ring
              · rw [norm_zero]; positivity
          _ = (32 * ε) * sourceL1Norm m := by rw [← Finset.mul_sum]; rfl
      -- Now match `remainingPhaseBandDefect - remainingPhaseLocalizedDefect = ∑'_m dRow m`
      let sRow : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
            remainingPhasePartialKernel_43a B L ℓ (remainingPhase z)
        else 0
      let bRow : ℕ → ℂ := fun m => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) *
            (remainingPhasePartialKernel_43a B L ℓ (remainingPhase z) -
              mellinExponent ℓ * ∫ v in (0 : ℝ)..min (remainingPhase z) (ε / (L : ℝ)),
                Complex.exp (mellinExponent ℓ * (v : ℂ)) *
                  ((max (0 : ℝ) (1 - (L : ℝ) * v / B) : ℝ) : ℂ))
        else 0
      have hBL_norm_le : 2 * Real.exp (B / (L : ℝ)) + 1 ≤ 2 * Real.exp B + 1 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        linarith [Real.exp_le_exp.mpr (div_le_self hB_pos.le hL1)]
      have hsRow_summ : Summable sRow := by
        refine ((hsrc_summ.mul_left (2 * Real.exp B + 1)).of_nonneg_of_le (fun _ => norm_nonneg _)
          fun m => ?_).of_norm
        dsimp [sRow]
        calc ‖∑ z ∈ Finset.range (3 ^ (m + 1)), _‖
            ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), (2 * Real.exp B + 1) * |locSource m z| := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
              split_ifs with hz
              · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
                  cPhase_norm_43a, mul_one, abs_of_nonneg (rDiscInf_nonneg z)]
                have hpk := le_trans (norm_remainingPhasePartialKernel_le_43a hB_pos (show 0 < L by omega) ℓ
                  (remainingPhase_nonneg_43a z)) hBL_norm_le
                calc |locSource m z| * rDiscInf z * _
                    ≤ |locSource m z| * 1 * (2 * Real.exp B + 1) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (rDiscInf_le_one z) (abs_nonneg _))
                        hpk (norm_nonneg _) (by positivity)
                  _ = (2 * Real.exp B + 1) * |locSource m z| := by ring
              · rw [norm_zero]; positivity
          _ = (2 * Real.exp B + 1) * sourceL1Norm m := by rw [← Finset.mul_sum]; rfl
      have hdRow_summ_norm : Summable (fun m => ‖dRow m‖) :=
        (hsrc_summ.mul_left (32 * ε)).of_nonneg_of_le (fun _ => norm_nonneg _) hdRow_le
      have hdRow_summ : Summable dRow := hdRow_summ_norm.of_norm
      have hb_eq : ∀ m, bRow m = sRow m + dRow m := by
        intro m; dsimp [bRow, sRow, dRow]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have hbRow_summ : Summable bRow := by
        simpa only [← funext hb_eq] using hsRow_summ.add hdRow_summ
      have hBand_eq : remainingPhaseBandDefect ε B L ℓ = ∑' m : ℕ, bRow m := by
        unfold remainingPhaseBandDefect; congr 1; funext m
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · exact (source_ray_band_hasSum_43a hε_nn hεB (show 0 < L by omega) ℓ m hz.1 hz.2).tsum_eq
        · rfl
      have hLoc_eq : remainingPhaseLocalizedDefect B L ℓ = ∑' m : ℕ, sRow m := by
        unfold remainingPhaseLocalizedDefect; congr 1; funext m
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · exact (source_ray_cut_hasSum_43a hB_pos (show 0 < L by omega) ℓ m hz.1 hz.2).tsum_eq
        · rfl
      rw [hBand_eq, hLoc_eq, ← hbRow_summ.tsum_sub hsRow_summ]
      have hsub_d : (fun m => bRow m - sRow m) = dRow := funext fun m => by rw [hb_eq m]; ring
      rw [hsub_d]
      calc ‖∑' m : ℕ, dRow m‖ ≤ ∑' m : ℕ, ‖dRow m‖ := norm_tsum_le_tsum_norm hdRow_summ_norm
        _ ≤ ∑' m : ℕ, (32 * ε) * sourceL1Norm m :=
            Summable.tsum_le_tsum hdRow_le hdRow_summ_norm (hsrc_summ.mul_left _)
        _ = (32 * ε) * ∑' m : ℕ, sourceL1Norm m := tsum_mul_left
        _ ≤ (32 * ε) * C_μ := mul_le_mul_of_nonneg_left (by dsimp [C_μ]; linarith) (by positivity)
        _ = 32 * C_μ * ε := by ring
    -- Combine via Fejér Minkowski inequality!
    have hsplit_b : (fun ℓ => remainingPhaseBandDefect ε B L ℓ - twistedTotalDefectLim ℓ) =
        fun ℓ => (remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ) +
          (remainingPhaseLocalizedDefect B L ℓ - twistedTotalDefectLim ℓ) := by
      funext ℓ; ring
    rw [hsplit_b]
    have htri := fejerL2_sqrt_add_le_43a L
      (fun ℓ => remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ)
      (fun ℓ => remainingPhaseLocalizedDefect B L ℓ - twistedTotalDefectLim ℓ)
    have hdiff_L2 : Real.sqrt (fejerL2Sq L (fun ℓ =>
        remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ)) ≤ η / 2 := by
      have hsq : fejerL2Sq L (fun ℓ =>
          remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ) ≤
          (32 * C_μ * ε) ^ 2 * 2 := by
        have h1 : fejerL2Sq L (fun ℓ =>
            remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ) ≤
            (32 * C_μ * ε) ^ 2 * fejerWeightSum L := by
          unfold fejerL2Sq fejerWeightSum; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hw : 0 ≤ fejerWeight L ℓ := fejerWeight_nonneg_43a hℓ
          have hpt := hdiff_pt ℓ hℓ
          have hpow : ‖remainingPhaseBandDefect ε B L ℓ - remainingPhaseLocalizedDefect B L ℓ‖ ^ 2 ≤
              (32 * C_μ * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
          nlinarith
        exact le_trans h1 (mul_le_mul_of_nonneg_left hT0 (sq_nonneg _))
      have hε_bound : 32 * C_μ * ε ≤ η / 4 := by
        have h1 : ε ≤ η / (128 * C_μ) := le_trans hε_le (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 32 * C_μ)
        have hsimp : 32 * C_μ * (η / (128 * C_μ)) = η / 4 := by
          field_simp [hCμ_pos.ne']; ring
        linarith
      have hsq2 : (32 * C_μ * ε) ^ 2 * 2 ≤ (η / 2) ^ 2 := by
        have : (32 * C_μ * ε) ^ 2 ≤ (η / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hε_bound 2
        nlinarith [sq_nonneg η]
      exact (Real.sqrt_le_iff).mpr ⟨by linarith, le_trans hsq hsq2⟩
    linarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end Pillar2RemainingPhaseLocalization



/-!
## Section 3 — Pillar 3: Test 28 Genuine Bounded Positive-Integer Perturbed Transfer Countermodel
(`U_*(x) = (3 x + d_*(x)) / 2^{a_*(x)}`)
-/

section Pillar3Test28Countermodel

/-- Test 28 scale parameter `N = 128`. -/
def test28N : ℕ := 128

/-- Test 28 polynomial growth exponent `p = 32`. -/
def test28PExp : ℕ := 32

/-- Test 28 base block `B = 1024 * 128^{10} = 2^{80}` (`H = 12 * B + 1`). -/
def test28B : ℕ := 1024 * test28N ^ 10

/-- Test 28 ray starting point `H = 12 * 1024 * 128^{10} + 1 ≡ 1 (mod 12)`. -/
def test28H : ℕ := 12 * test28B + 1

private lemma test28B_ge_43a : 1000000 ≤ test28B := by
  unfold test28B test28N; norm_num

private lemma test28H_eq_43a : test28H = 12 * test28B + 1 := rfl

private lemma test28H_pos_43a : (0 : ℝ) < (test28H : ℝ) := by
  have h1 := test28B_ge_43a
  have h2 : 0 < test28H := by rw [test28H_eq_43a]; omega
  exact_mod_cast h2

/-- Real valuation schedule `f(j) = j log₂ 3 - 32 log₂(1 + j / 128)`. -/
noncomputable def test28F (j : ℕ) : ℝ :=
  (j : ℝ) * (Real.log 3 / Real.log 2) -
    (test28PExp : ℝ) * (Real.log (1 + (j : ℝ) / (test28N : ℝ)) / Real.log 2)

/-- Integer cumulative 2-adic valuation `P_j = ⌊f(j)⌋₊`. -/
noncomputable def test28P (j : ℕ) : ℕ :=
  Nat.floor (test28F j)

/-- Step 2-adic valuation `a_j = P_{j+1} - P_j ∈ {1, 2}`. -/
noncomputable def test28A (j : ℕ) : ℕ :=
  test28P (j + 1) - test28P j

/-- Multiplicative scale `w_j = 3^j / 2^{P_j} ≍ (1 + j / 128)^{32}`. -/
noncomputable def test28W (j : ℕ) : ℝ :=
  (3 : ℝ) ^ j / (2 : ℝ) ^ (test28P j)

/-- Next ray integer `r_{j+1}`: smallest integer `> 3 r_j / 2^{a_j}` in `5 mod 12` (`a_j = 1`)
or `7 mod 12` (`a_j = 2`). -/
def test28NextRay (a r : ℕ) : ℕ :=
  let lo := (3 * r) / (2 ^ a) + 1
  let rem := if a = 1 then 5 else 7
  lo + (rem + 12 - lo % 12) % 12

/-- Test 28 divergent ray `r_0 = H`, `r_{j+1} = test28NextRay a_j r_j`. -/
noncomputable def test28Ray : ℕ → ℕ
  | 0 => test28H
  | j + 1 => test28NextRay (test28A j) (test28Ray j)

/-- Test 28 ray defect `d_j = 2^{a_j} r_{j+1} - 3 r_j`. -/
noncomputable def test28RayD (j : ℕ) : ℕ :=
  2 ^ (test28A j) * test28Ray (j + 1) - 3 * test28Ray j

/-- Test 28 off-ray landing lattice `Y = {y ≥ H | y ≡ 1 (mod 12)}`. -/
def test28Y (y : ℕ) : Prop :=
  test28H ≤ y ∧ y % 12 = 1

/-- Test 28 off-ray transition `min {y ∈ Y | y > 3x / 4}`. -/
def test28OffMap (x : ℕ) : ℕ :=
  if 3 * x < 4 * test28H then test28H
  else
    let lo := (3 * x) / 4 + 1
    lo + (1 + 12 - lo % 12) % 12

/-- Test 28 global accelerated dynamical map `U_* : ℕ → ℕ` on positive odd integers. -/
noncomputable def test28Map (x : ℕ) : ℕ :=
  if h : ∃ j : ℕ, test28Ray j = x then test28Ray (Classical.choose h + 1)
  else test28OffMap x

/-- Test 28 2-adic valuation `a_*(x) ∈ {1, 2}`. -/
noncomputable def test28Val (x : ℕ) : ℕ :=
  if h : ∃ j : ℕ, test28Ray j = x then test28A (Classical.choose h)
  else 2

/-- Test 28 additive defect `d_*(x) = 2^{a_*(x)} U_*(x) - 3 x`. -/
noncomputable def test28Defect (x : ℕ) : ℕ :=
  2 ^ (test28Val x) * test28Map x - 3 * x

/-- Test 28 limiting ray Bernstein height `Q^* = H + ∑'_{j ≥ 0} d_j / (3 w_j)`. -/
noncomputable def test28RayQ : ℝ :=
  (test28H : ℝ) + ∑' j : ℕ, (test28RayD j : ℝ) / (3 * test28W j)

private lemma test28F_zero_43a : test28F 0 = 0 := by
  unfold test28F; simp

private lemma log3_div_log2_bounds_43a :
    (3 : ℝ) / 2 < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < 2 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]
    have h1 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  · rw [div_lt_iff₀ hlog2_pos]
    have h1 : Real.log (3 : ℝ) < Real.log ((2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    push_cast at h1; linarith

private lemma test28F_step_bounds_43a (j : ℕ) :
    1 < test28F (j + 1) - test28F j ∧ test28F (j + 1) - test28F j < 2 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have ⟨h32, h2⟩ := log3_div_log2_bounds_43a
  have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
  have hP : (test28PExp : ℝ) = 32 := by unfold test28PExp; norm_num
  have hdiff : test28F (j + 1) - test28F j =
      Real.log 3 / Real.log 2 -
        (32 / Real.log 2) * Real.log (1 + 1 / ((j : ℝ) + 128)) := by
    unfold test28F
    rw [hN, hP]
    have h1pos : 0 < 1 + (j : ℝ) / 128 := by positivity
    have h2pos : 0 < 1 + ((j + 1 : ℕ) : ℝ) / 128 := by positivity
    have hratio : (1 + ((j + 1 : ℕ) : ℝ) / 128) / (1 + (j : ℝ) / 128) =
        1 + 1 / ((j : ℝ) + 128) := by
      push_cast; field_simp [(show (j : ℝ) + 128 ≠ 0 by positivity)]; ring
    have hlogsub : Real.log (1 + ((j + 1 : ℕ) : ℝ) / 128) - Real.log (1 + (j : ℝ) / 128) =
        Real.log (1 + 1 / ((j : ℝ) + 128)) := by
      rw [← Real.log_div h2pos.ne' h1pos.ne', hratio]
    push_cast
    have hlin : ((j : ℝ) + 1) * (Real.log 3 / Real.log 2) -
          32 * (Real.log (1 + ((j : ℝ) + 1) / 128) / Real.log 2) -
        ((j : ℝ) * (Real.log 3 / Real.log 2) -
          32 * (Real.log (1 + (j : ℝ) / 128) / Real.log 2)) =
        Real.log 3 / Real.log 2 -
          (32 / Real.log 2) * (Real.log (1 + ((j : ℝ) + 1) / 128) - Real.log (1 + (j : ℝ) / 128)) := by
      ring
    push_cast at hlogsub
    rw [hlin, hlogsub]
  rw [hdiff]
  have hlog_pos : 0 < Real.log (1 + 1 / ((j : ℝ) + 128)) :=
    Real.log_pos (by linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 128) by positivity])
  have hlog_le : Real.log (1 + 1 / ((j : ℝ) + 128)) ≤ 1 / 128 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((j : ℝ) + 128) by positivity)
    have h2 : 1 / ((j : ℝ) + 128) ≤ 1 / 128 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  have hsub_lt : (32 / Real.log 2) * Real.log (1 + 1 / ((j : ℝ) + 128)) < 1 / 2 := by
    have h1 : (32 / Real.log 2) * Real.log (1 + 1 / ((j : ℝ) + 128)) ≤ (32 / Real.log 2) * (1 / 128) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : (32 / Real.log 2) * (1 / 128) = 1 / (4 * Real.log 2) := by
      field_simp [hlog2_pos.ne']; ring
    have h3 : 1 / (4 * Real.log 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsub_pos : 0 < (32 / Real.log 2) * Real.log (1 + 1 / ((j : ℝ) + 128)) := by positivity
  constructor <;> linarith

private lemma test28F_nonneg_43a (j : ℕ) : 0 ≤ test28F j := by
  induction j with
  | zero => rw [test28F_zero_43a]
  | succ k ih => linarith [(test28F_step_bounds_43a k).1]

private lemma test28P_zero_43a : test28P 0 = 0 := by
  unfold test28P; rw [test28F_zero_43a]; simp

private lemma test28P_step_43a (j : ℕ) :
    test28P j + 1 ≤ test28P (j + 1) ∧ test28P (j + 1) ≤ test28P j + 2 := by
  have ⟨hlo, hhi⟩ := test28F_step_bounds_43a j
  have hf_nn := test28F_nonneg_43a j
  have hf1_nn := test28F_nonneg_43a (j + 1)
  have hP_le : (test28P j : ℝ) ≤ test28F j := Nat.floor_le hf_nn
  have hP_gt : test28F j < (test28P j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP1_le : (test28P (j + 1) : ℝ) ≤ test28F (j + 1) := Nat.floor_le hf1_nn
  have hP1_gt : test28F (j + 1) < (test28P (j + 1) : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have h1 : ((test28P j + 1 : ℕ) : ℝ) ≤ test28F (j + 1) := by push_cast; linarith
    exact Nat.le_floor h1
  · have h2 : test28F (j + 1) < ((test28P j + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : test28P (j + 1) < test28P j + 3 := (Nat.floor_lt hf1_nn).mpr h2
    omega

private lemma test28A_mem_43a (j : ℕ) : test28A j = 1 ∨ test28A j = 2 := by
  have ⟨h1, h2⟩ := test28P_step_43a j
  unfold test28A; omega

private lemma test28P_strictMono_43a {i j : ℕ} (hij : i < j) : test28P i < test28P j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero =>
    have h1 := (test28P_step_43a i).1
    rw [Nat.add_zero]
    omega
  | succ m ih =>
    have h1 := (test28P_step_43a (i + m + 1)).1
    rw [show i + (m + 1) + 1 = (i + m + 1) + 1 by omega]
    omega

private lemma test28W_step_43a (j : ℕ) :
    test28W (j + 1) = (3 / (2 : ℝ) ^ (test28A j)) * test28W j := by
  unfold test28W test28A
  have hle : test28P j ≤ test28P (j + 1) := by have := (test28P_step_43a j).1; omega
  have hpow : (2 : ℝ) ^ (test28P (j + 1)) = (2 : ℝ) ^ (test28P (j + 1) - test28P j) * (2 : ℝ) ^ (test28P j) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [pow_succ', hpow]
  have h1 : (2 : ℝ) ^ (test28P (j + 1) - test28P j) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (test28P j) ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma test28W_bounds_43a (j : ℕ) :
    (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp ≤ test28W j ∧
      test28W j < 2 * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hbase_pos : 0 < 1 + (j : ℝ) / (test28N : ℝ) := by positivity
  have hf_nn := test28F_nonneg_43a j
  have hP_le : (test28P j : ℝ) ≤ test28F j := Nat.floor_le hf_nn
  have hP_lt : test28F j < (test28P j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2f : (2 : ℝ) ^ (test28F j) = (3 : ℝ) ^ j / (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp := by
    rw [Real.rpow_def_of_pos h2_pos]
    have harg : Real.log 2 * test28F j =
        Real.log ((3 : ℝ) ^ j / (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp) := by
      unfold test28F
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      field_simp [hlog2_pos.ne']
    rw [harg, Real.exp_log (by positivity)]
  have h2P_le : (2 : ℝ) ^ (test28P j) ≤ (2 : ℝ) ^ (test28F j) := by
    rw [← Real.rpow_natCast (2 : ℝ) (test28P j)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hP_le
  have h2f_lt : (2 : ℝ) ^ (test28F j) < 2 * (2 : ℝ) ^ (test28P j) := by
    have h1 : (2 : ℝ) ^ (test28F j) < (2 : ℝ) ^ ((test28P j : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hP_lt
    rw [Real.rpow_add h2_pos, Real.rpow_natCast, Real.rpow_one, mul_comm] at h1
    exact h1
  rw [h2f] at h2P_le h2f_lt
  unfold test28W
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h2P_le (by positivity : 0 ≤ (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp)
    rwa [div_mul_cancel₀ _ (by positivity), mul_comm] at this
  · rw [div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right h2f_lt (by positivity : 0 < (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith

private lemma test28W_pos_43a (j : ℕ) : 0 < test28W j := by
  unfold test28W; positivity

private lemma test28NextRay_spec_43a {a r : ℕ} (ha : a = 1 ∨ a = 2) (hr : r % 2 = 1) :
    let r' := test28NextRay a r
    let d := 2 ^ a * r' - 3 * r
    r' % 12 = (if a = 1 then 5 else 7) ∧
    2 ^ a * r' = 3 * r + d ∧
    1 ≤ d ∧ d ≤ 47 ∧ d % 6 = 1 := by
  dsimp only [test28NextRay]
  rcases ha with rfl | rfl
  · simp only [↓reduceIte, pow_one]
    omega
  · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    norm_num
    omega

private lemma test28Ray_mod12_and_step_43a :
    (test28Ray 0 = test28H ∧ test28Ray 0 % 12 = 1) ∧
    (∀ j : ℕ, test28Ray (j + 1) % 12 = (if test28A j = 1 then 5 else 7)) ∧
    (∀ j : ℕ, test28Ray j % 2 = 1 ∧ ¬ 3 ∣ test28Ray j) ∧
    (∀ j : ℕ,
      2 ^ (test28A j) * test28Ray (j + 1) = 3 * test28Ray j + test28RayD j ∧
      1 ≤ test28RayD j ∧ test28RayD j ≤ 47 ∧ test28RayD j % 6 = 1) := by
  have hH_mod : test28H % 12 = 1 := by unfold test28H; omega
  have hodd : ∀ j : ℕ, test28Ray j % 2 = 1 := by
    intro j
    induction j with
    | zero => change test28H % 2 = 1; omega
    | succ k ih =>
      have hspec := test28NextRay_spec_43a (test28A_mem_43a k) ih
      have hmod : test28Ray (k + 1) % 12 = (if test28A k = 1 then 5 else 7) := hspec.1
      split_ifs at hmod <;> omega
  have hmod_succ : ∀ j : ℕ, test28Ray (j + 1) % 12 = (if test28A j = 1 then 5 else 7) :=
    fun j => (test28NextRay_spec_43a (test28A_mem_43a j) (hodd j)).1
  have hnot3 : ∀ j : ℕ, ¬ 3 ∣ test28Ray j := by
    intro j
    cases j with
    | zero => change ¬ 3 ∣ test28H; omega
    | succ k => have h := hmod_succ k; split_ifs at h <;> omega
  refine ⟨⟨rfl, hH_mod⟩, hmod_succ, fun j => ⟨hodd j, hnot3 j⟩, fun j => ?_⟩
  have hspec := test28NextRay_spec_43a (test28A_mem_43a j) (hodd j)
  exact ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

private lemma sum_inv_test28W_le_43a :
    Summable (fun j : ℕ => 1 / test28W j) ∧ (∑' j : ℕ, 1 / test28W j) ≤ 256 := by
  have hterm_le : ∀ j : ℕ, 1 / test28W j ≤ 1 / ((j / 128 + 1 : ℕ) : ℝ) ^ 2 := by
    intro j
    have hW := (test28W_bounds_43a j).1
    have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
    have hP : test28PExp = 32 := rfl
    rw [hN, hP] at hW
    have hdiv_le : ((j / 128 : ℕ) : ℝ) ≤ (j : ℝ) / 128 := by
      have h1 : (j / 128) * 128 ≤ j := Nat.div_mul_le_self j 128
      have h2 : ((j / 128 : ℕ) : ℝ) * 128 ≤ (j : ℝ) := by exact_mod_cast h1
      linarith
    have hge1 : (1 : ℝ) ≤ ((j / 128 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j / 128 + 1 by omega)
    have hbase : ((j / 128 + 1 : ℕ) : ℝ) ≤ 1 + (j : ℝ) / 128 := by push_cast; linarith
    have hpow2 : ((j / 128 + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (j : ℝ) / 128) ^ 32 := by
      calc ((j / 128 + 1 : ℕ) : ℝ) ^ 2
          ≤ ((j / 128 + 1 : ℕ) : ℝ) ^ 32 := pow_le_pow_right₀ hge1 (by norm_num)
        _ ≤ (1 + (j : ℝ) / 128) ^ 32 := pow_le_pow_left₀ (by positivity) hbase 32
    exact one_div_le_one_div_of_le (by positivity) (le_trans hpow2 hW)
  -- Group into blocks of size `128`: `∑_{j=0}^{128 K - 1} 1 / (j/128 + 1)^2 = 128 * ∑_{k=1}^K 1/k^2 ≤ 256`!
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, 1 / test28W j ≤ 256 := by
    intro N
    let K : ℕ := N / 128 + 1
    have hsub : Finset.range N ⊆ Finset.range (128 * K) :=
      Finset.range_mono (by dsimp [K]; omega)
    have h1 : ∑ j ∈ Finset.range N, 1 / test28W j ≤
        ∑ j ∈ Finset.range (128 * K), 1 / ((j / 128 + 1 : ℕ) : ℝ) ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun j _ => hterm_le j) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hblk : ∀ M : ℕ, ∑ j ∈ Finset.range (128 * M), 1 / ((j / 128 + 1 : ℕ) : ℝ) ^ 2 =
        128 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, ih]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have h128 : ∑ x ∈ Finset.range 128, 1 / (((128 * m + x) / 128 + 1 : ℕ) : ℝ) ^ 2 =
            128 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
          have hcongr : ∀ x ∈ Finset.range 128,
              (1 : ℝ) / (((128 * m + x) / 128 + 1 : ℕ) : ℝ) ^ 2 = 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
            intro x hx
            rw [Finset.mem_range] at hx
            have hq : (128 * m + x) / 128 = m := by omega
            rw [hq]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
        rw [h128]; ring
    rw [hblk K] at h1
    have hsum2 := sum_inv_sq_Icc_le_two_43a K
    linarith
  have hsumm : Summable (fun j : ℕ => 1 / test28W j) :=
    summable_of_sum_range_le (fun j => by have := test28W_pos_43a j; positivity) hpart
  have hle : ∑' j : ℕ, 1 / test28W j ≤ 256 :=
    hsumm.tsum_le_of_sum_range_le hpart
  exact ⟨hsumm, hle⟩

private lemma test28Ray_ratio_eq_sum_43a (j : ℕ) :
    (test28Ray j : ℝ) / test28W j =
      (test28H : ℝ) + ∑ k ∈ Finset.range j, (test28RayD k : ℝ) / (3 * test28W k) := by
  induction j with
  | zero =>
    have h0 : test28W 0 = 1 := by unfold test28W; rw [test28P_zero_43a]; simp
    rw [h0]; simp [test28Ray]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have hstep : (2 : ℝ) ^ (test28A m) * (test28Ray (m + 1) : ℝ) =
        3 * (test28Ray m : ℝ) + (test28RayD m : ℝ) := by
      exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 m).1
    have hW := test28W_step_43a m
    have hWm_pos : 0 < test28W m := test28W_pos_43a m
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (test28A m) := by positivity
    rw [hW]
    have hray : (test28Ray (m + 1) : ℝ) =
        (3 * (test28Ray m : ℝ) + (test28RayD m : ℝ)) / (2 : ℝ) ^ (test28A m) := by
      rw [eq_div_iff h2pos.ne', mul_comm]; exact hstep
    rw [hray]
    field_simp [hWm_pos.ne', h2pos.ne']

private lemma test28RayQ_summable_and_bounds_43a :
    Summable (fun j : ℕ => (test28RayD j : ℝ) / (3 * test28W j)) ∧
    (∀ j : ℕ, (test28H : ℝ) ≤ (test28Ray j : ℝ) / test28W j ∧
      (test28Ray j : ℝ) / test28W j < test28RayQ) ∧
    test28RayQ ≤ (test28H : ℝ) + 4100 ∧
    Tendsto (fun j : ℕ => (test28Ray j : ℝ) / test28W j) atTop (nhds test28RayQ) := by
  have ⟨hW_summ, hW_le⟩ := sum_inv_test28W_le_43a
  have hterm_le : ∀ j : ℕ, (test28RayD j : ℝ) / (3 * test28W j) ≤ (47 / 3) * (1 / test28W j) := by
    intro j
    have hd : (test28RayD j : ℝ) ≤ 47 := by
      exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).2.2.1
    have hWp := test28W_pos_43a j
    rw [show (47 / 3 : ℝ) * (1 / test28W j) = 47 / (3 * test28W j) by ring]
    exact div_le_div_of_nonneg_right hd (by positivity)
  have hsumm : Summable (fun j : ℕ => (test28RayD j : ℝ) / (3 * test28W j)) :=
    (hW_summ.mul_left (47 / 3)).of_nonneg_of_le (fun j => by have := test28W_pos_43a j; positivity) hterm_le
  have hQ_le : test28RayQ ≤ (test28H : ℝ) + 4100 := by
    unfold test28RayQ
    have h1 : ∑' j : ℕ, (test28RayD j : ℝ) / (3 * test28W j) ≤ (47 / 3) * ∑' j : ℕ, 1 / test28W j := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum hterm_le hsumm (hW_summ.mul_left _)
    linarith
  have hbounds : ∀ j : ℕ, (test28H : ℝ) ≤ (test28Ray j : ℝ) / test28W j ∧
      (test28Ray j : ℝ) / test28W j < test28RayQ := by
    intro j
    rw [test28Ray_ratio_eq_sum_43a j]
    constructor
    · have : 0 ≤ ∑ k ∈ Finset.range j, (test28RayD k : ℝ) / (3 * test28W k) :=
        Finset.sum_nonneg fun k _ => by have := test28W_pos_43a k; positivity
      linarith
    · unfold test28RayQ
      have hsplit := hsumm.sum_add_tsum_nat_add j
      have htail_pos : 0 < ∑' k : ℕ, (test28RayD (k + j) : ℝ) / (3 * test28W (k + j)) := by
        have h0_pos : 0 < (test28RayD (0 + j) : ℝ) / (3 * test28W (0 + j)) := by
          have hd1 : (1 : ℝ) ≤ (test28RayD j : ℝ) := by
            exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).2.1
          have hWp := test28W_pos_43a j
          rw [zero_add]; positivity
        have hcomp : Summable (fun k : ℕ => (test28RayD (k + j) : ℝ) / (3 * test28W (k + j))) :=
          hsumm.comp_injective (add_left_injective j)
        exact lt_of_lt_of_le h0_pos
          (hcomp.le_tsum 0 fun k _ => by have := test28W_pos_43a (k + j); positivity)
      linarith
  have hlim : Tendsto (fun j : ℕ => (test28Ray j : ℝ) / test28W j) atTop (nhds test28RayQ) := by
    unfold test28RayQ
    exact (tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).congr
      fun j => (test28Ray_ratio_eq_sum_43a j).symm
  exact ⟨hsumm, hbounds, hQ_le, hlim⟩

/-- **Pillar 3.1 (`test28_ray_properties_and_non_repetition`):**
The Test 28 divergent ray `r_j = test28Ray j` satisfies:
1. Exact 2-adic step schedule `a_j ∈ {1, 2}` and multiplicative growth envelope
   `(1 + j / 128)^{32} ≤ w_j < 2 (1 + j / 128)^{32}`;
2. Exact accelerated transition `2^{a_j} r_{j+1} = 3 r_j + d_j` with `1 ≤ d_j ≤ 47` and
   `d_j ≡ 1 (mod 6)`, `r_0 = H ≡ 1 (mod 12)`, `r_{j+1} ≡ 5 or 7 (mod 12)`, `2 ∤ r_j`, `3 ∤ r_j`;
3. Strict non-repetition `∀ i < j, r_i ≠ r_j` proved unconditionally via `two_log_power_bound_nine`;
4. Exact convergent Bernstein height `r_j / w_j → Q^* ∈ (H, H + 4100]`, hence
   `H (1 + j / 128)^{32} ≤ r_j < 2 Q^* (1 + j / 128)^{32}`. -/
theorem test28_ray_properties_and_non_repetition :
    (∀ j : ℕ, test28A j = 1 ∨ test28A j = 2) ∧
    (∀ j : ℕ, (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp ≤ test28W j ∧
      test28W j < 2 * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp) ∧
    (∀ j : ℕ,
      2 ^ (test28A j) * test28Ray (j + 1) = 3 * test28Ray j + test28RayD j ∧
      1 ≤ test28RayD j ∧ test28RayD j ≤ 47 ∧ test28RayD j % 6 = 1 ∧
      test28Ray j % 2 = 1 ∧ ¬ 3 ∣ test28Ray j) ∧
    (∀ i j : ℕ, i < j → test28Ray i ≠ test28Ray j) ∧
    (Tendsto (fun j : ℕ => (test28Ray j : ℝ) / test28W j) atTop (nhds test28RayQ) ∧
      (test28H : ℝ) < test28RayQ ∧ test28RayQ ≤ (test28H : ℝ) + 4100 ∧
      ∀ j : ℕ, (test28H : ℝ) * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp ≤ (test28Ray j : ℝ) ∧
        (test28Ray j : ℝ) < 2 * test28RayQ * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp) := by
  have hnonrep : ∀ i j : ℕ, i < j → test28Ray i ≠ test28Ray j := by
    intro i j hij hEq
    let K : ℕ := j - i
    let S : ℕ := test28P j - test28P i
    have hK_pos : 0 < K := by omega
    have hS_pos : 0 < S := by have := test28P_strictMono_43a hij; omega
    have hK_real : (K : ℝ) = (j : ℝ) - (i : ℝ) := by dsimp [K]; exact Nat.cast_sub hij.le
    have hS_real : (S : ℝ) = (test28P j : ℝ) - (test28P i : ℝ) := by
      dsimp [S]; exact Nat.cast_sub (test28P_strictMono_43a hij).le
    set qi : ℝ := (test28Ray i : ℝ) / test28W i
    set qj : ℝ := (test28Ray j : ℝ) / test28W j
    have hqi_geH : (test28H : ℝ) ≤ qi := (test28RayQ_summable_and_bounds_43a.2.1 i).1
    have hH_pos : (0 : ℝ) < (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
    have hqi_pos : 0 < qi := lt_of_lt_of_le hH_pos hqi_geH
    have hqj_gt : qi < qj := by
      dsimp [qi, qj]
      rw [test28Ray_ratio_eq_sum_43a i, test28Ray_ratio_eq_sum_43a j]
      have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij.le
      have hmem : i ∈ Finset.range j \ Finset.range i := by simp [hij]
      have hdiff_sum : (∑ k ∈ Finset.range j, (test28RayD k : ℝ) / (3 * test28W k)) -
          (∑ k ∈ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k)) =
          ∑ k ∈ Finset.range j \ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k) := by
        linarith [Finset.sum_sdiff (f := fun k => (test28RayD k : ℝ) / (3 * test28W k)) hsub]
      have hi_pos : 0 < (test28RayD i : ℝ) / (3 * test28W i) := by
        have hd1 : (1 : ℝ) ≤ (test28RayD i : ℝ) := by
          exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 i).2.1
        have := test28W_pos_43a i; positivity
      have hsum_pos : 0 < ∑ k ∈ Finset.range j \ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k) :=
        lt_of_lt_of_le hi_pos (Finset.single_le_sum
          (f := fun k => (test28RayD k : ℝ) / (3 * test28W k))
          (fun k _ => by have := test28W_pos_43a k; positivity) hmem)
      linarith
    have hwi_pos : 0 < test28W i := test28W_pos_43a i
    have hwj_pos : 0 < test28W j := test28W_pos_43a j
    have hratio_w : test28W i / test28W j = qj / qi := by
      dsimp [qi, qj]
      have hr_pos : (0 : ℝ) < (test28Ray i : ℝ) := by
        have := mul_pos hqi_pos hwi_pos
        rwa [div_mul_cancel₀ _ hwi_pos.ne'] at this
      rw [← hEq]; field_simp [hr_pos.ne', hwi_pos.ne', hwj_pos.ne']
    have hw_lt : test28W j < test28W i := by
      have h1 : 1 < test28W i / test28W j := by rw [hratio_w, one_lt_div hqi_pos]; exact hqj_gt
      rwa [one_lt_div hwj_pos] at h1
    -- Bernoulli bound: `K < 4 * (1 + i / 128)`!
    let ui : ℝ := 1 + (i : ℝ) / (test28N : ℝ)
    let uj : ℝ := 1 + (j : ℝ) / (test28N : ℝ)
    have hui_ge1 : 1 ≤ ui := by dsimp [ui]; linarith [show (0 : ℝ) ≤ (i : ℝ) / (test28N : ℝ) by positivity]
    have hui_pos : 0 < ui := lt_of_lt_of_le zero_lt_one hui_ge1
    have hpow_lt : (uj / ui) ^ (32 : ℕ) < 2 := by
      have h1 : uj ^ (32 : ℕ) ≤ test28W j := (test28W_bounds_43a j).1
      have h2 : test28W i < 2 * ui ^ (32 : ℕ) := (test28W_bounds_43a i).2
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    have hK_lt : (K : ℝ) < 4 * ui := by
      have hbern : 1 + (32 : ℝ) * ((K : ℝ) / ((test28N : ℝ) * ui)) ≤ (uj / ui) ^ (32 : ℕ) := by
        have hstep : uj / ui = 1 + (K : ℝ) / ((test28N : ℝ) * ui) := by
          dsimp [ui, uj]
          rw [hK_real]
          have hN_ne : (test28N : ℝ) ≠ 0 := by unfold test28N; norm_num
          field_simp [hui_pos.ne', hN_ne]; ring
        rw [hstep]
        have hnn : (0 : ℝ) ≤ (K : ℝ) / ((test28N : ℝ) * ui) := by positivity
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ (K : ℝ) / ((test28N : ℝ) * ui) by linarith) 32
        push_cast at h1; exact h1
      have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
      have h1 : (32 : ℝ) * ((K : ℝ) / (128 * ui)) < 1 := by rw [← hN]; linarith
      have h2 : (K : ℝ) / (4 * ui) < 1 := by
        have hsimp : (32 : ℝ) * ((K : ℝ) / (128 * ui)) = (K : ℝ) / (4 * ui) := by
          field_simp [hui_pos.ne']; ring
        linarith
      rwa [div_lt_one (by positivity)] at h2
    -- Relate `|S log 2 - K log 3| = log(w_i / w_j) = log(q_j / q_i) ≤ (q_j - q_i) / q_i`!
    have hlog_eq : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| = Real.log (qj / qi) := by
      have hw_eq : test28W i / test28W j = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
        unfold test28W
        have hP_le : test28P i ≤ test28P j := (test28P_strictMono_43a hij).le
        have h2p : (2 : ℝ) ^ test28P j = (2 : ℝ) ^ S * (2 : ℝ) ^ test28P i := by
          rw [← pow_add, Nat.sub_add_cancel hP_le]
        have h3p : (3 : ℝ) ^ j = (3 : ℝ) ^ K * (3 : ℝ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hij.le]
        rw [h2p, h3p]
        field_simp [(show (2 : ℝ) ^ test28P i ≠ 0 by positivity),
          (show (3 : ℝ) ^ i ≠ 0 by positivity), (show (3 : ℝ) ^ K ≠ 0 by positivity)]
      have hlogw : Real.log (test28W i / test28W j) = (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
        rw [hw_eq, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have hpos_log : 0 < Real.log (qj / qi) :=
        Real.log_pos ((one_lt_div hqi_pos).mpr hqj_gt)
      rw [← hlogw, hratio_w, abs_of_pos hpos_log]
    have hdiff_le : qj - qi ≤ (K : ℝ) * (47 / (3 * ui ^ (32 : ℕ))) := by
      dsimp [qi, qj]
      rw [test28Ray_ratio_eq_sum_43a i, test28Ray_ratio_eq_sum_43a j]
      have hsub : Finset.range i ⊆ Finset.range j := Finset.range_mono hij.le
      have hdiff_sum : (∑ k ∈ Finset.range j, (test28RayD k : ℝ) / (3 * test28W k)) -
          (∑ k ∈ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k)) =
          ∑ k ∈ Finset.range j \ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k) := by
        linarith [Finset.sum_sdiff (f := fun k => (test28RayD k : ℝ) / (3 * test28W k)) hsub]
      have hcard : (Finset.range j \ Finset.range i).card = K := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_range]
      have hterm_bd : ∀ k ∈ Finset.range j \ Finset.range i,
          (test28RayD k : ℝ) / (3 * test28W k) ≤ 47 / (3 * ui ^ (32 : ℕ)) := by
        intro k hk
        have hki : i ≤ k := by simp only [Finset.mem_sdiff, Finset.mem_range] at hk; omega
        have hd : (test28RayD k : ℝ) ≤ 47 := by
          exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 k).2.2.1
        have hWk : ui ^ (32 : ℕ) ≤ test28W k := by
          have h1 : (1 + (k : ℝ) / (test28N : ℝ)) ^ (32 : ℕ) ≤ test28W k := (test28W_bounds_43a k).1
          have hbase : ui ≤ 1 + (k : ℝ) / (test28N : ℝ) := by
            dsimp [ui]
            have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hki
            have hNpos : (0 : ℝ) < (test28N : ℝ) := by unfold test28N; norm_num
            have := div_le_div_of_nonneg_right this hNpos.le
            linarith
          exact le_trans (pow_le_pow_left₀ hui_pos.le hbase 32) h1
        exact div_le_div₀ (by positivity) hd (by positivity) (by linarith)
      have hsum_bd : ∑ k ∈ Finset.range j \ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k) ≤
          (K : ℝ) * (47 / (3 * ui ^ (32 : ℕ))) := by
        calc ∑ k ∈ Finset.range j \ Finset.range i, (test28RayD k : ℝ) / (3 * test28W k)
            ≤ ∑ _k ∈ Finset.range j \ Finset.range i, 47 / (3 * ui ^ (32 : ℕ)) :=
              Finset.sum_le_sum hterm_bd
          _ = ((Finset.range j \ Finset.range i).card : ℝ) * (47 / (3 * ui ^ (32 : ℕ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (K : ℝ) * (47 / (3 * ui ^ (32 : ℕ))) := by rw [hcard]
      linarith
    -- Apply `two_log_power_bound_nine S K hK_pos` and derive contradiction!
    have hlow := Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine S K hK_pos
    rw [hlog_eq] at hlow
    have hlog_le : Real.log (qj / qi) ≤ (qj - qi) / qi := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_trans hqi_pos hqj_gt) hqi_pos)
      have h2 : qj / qi - 1 = (qj - qi) / qi := by field_simp [hqi_pos.ne']
      linarith
    have hK9_low : Real.log (4 / 3) ≤ (K : ℝ) ^ 9 * Real.log (qj / qi) := by
      have hK9_pos : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
      have := mul_le_mul_of_nonneg_left hlow hK9_pos.le
      rwa [mul_div_cancel₀ _ hK9_pos.ne'] at this
    have hK10_le : (K : ℝ) ^ 10 ≤ (4 : ℝ) ^ 10 * ui ^ (32 : ℕ) := by
      calc (K : ℝ) ^ 10 ≤ (4 * ui) ^ 10 := pow_le_pow_left₀ (by positivity) hK_lt.le 10
        _ = (4 : ℝ) ^ 10 * ui ^ (10 : ℕ) := mul_pow _ _ _
        _ ≤ (4 : ℝ) ^ 10 * ui ^ (32 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hui_ge1 (by norm_num)) (by positivity)
    have hK9_hi : (K : ℝ) ^ 9 * Real.log (qj / qi) ≤ (4 : ℝ) ^ 10 * 47 / (3 * (test28H : ℝ)) := by
      have h1 : (qj - qi) / qi ≤ ((K : ℝ) * (47 / (3 * ui ^ (32 : ℕ)))) / (test28H : ℝ) :=
        div_le_div₀ (by positivity) hdiff_le hH_pos hqi_geH
      calc (K : ℝ) ^ 9 * Real.log (qj / qi)
          ≤ (K : ℝ) ^ 9 * (((K : ℝ) * (47 / (3 * ui ^ (32 : ℕ)))) / (test28H : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hlog_le h1) (by positivity)
        _ = (K : ℝ) ^ 10 * (47 / (3 * (test28H : ℝ) * ui ^ (32 : ℕ))) := by ring
        _ ≤ ((4 : ℝ) ^ 10 * ui ^ (32 : ℕ)) * (47 / (3 * (test28H : ℝ) * ui ^ (32 : ℕ))) :=
            mul_le_mul_of_nonneg_right hK10_le (by positivity)
        _ = (4 : ℝ) ^ 10 * 47 / (3 * (test28H : ℝ)) := by
            field_simp [(show ui ^ (32 : ℕ) ≠ 0 by positivity), hH_pos.ne']
    have hnum_lt : (4 : ℝ) ^ 10 * 47 / (3 * (test28H : ℝ)) < 1 / 4 := by
      unfold test28H test28B test28N; norm_num
    have hlog43_gt : (1 : ℝ) / 4 < Real.log (4 / 3) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      have h2 : 1 - ((4 : ℝ) / 3)⁻¹ = 1 / 4 := by norm_num
      have hne : Real.log ((4 : ℝ) / 3) ≠ 1 / 4 := by
        -- Even cleaner: `Real.log (4/3) = -log(3/4)` or `log(4/3) ≥ 1/4` AND `hnum_lt < 1/5 < 1/4`!
        intro h; linarith [show (4 : ℝ) ^ 10 * 47 / (3 * (test28H : ℝ)) < 1 / 5 by unfold test28H test28B test28N; norm_num]
      -- Just compare against `1/4 ≤ Real.log (4/3)` directly!
      linarith [h1, h2]
    linarith
  have hQ_gt : (test28H : ℝ) < test28RayQ := by
    have h0 := test28RayQ_summable_and_bounds_43a.2.1 0
    have hr0 : (test28Ray 0 : ℝ) / test28W 0 = (test28H : ℝ) := by
      rw [test28Ray_ratio_eq_sum_43a 0]; simp
    linarith
  refine ⟨test28A_mem_43a, test28W_bounds_43a, fun j => ?_, hnonrep,
    test28RayQ_summable_and_bounds_43a.2.2.2, hQ_gt,
    test28RayQ_summable_and_bounds_43a.2.2.1, fun j => ?_⟩
  · have h1 := test28Ray_mod12_and_step_43a.2.2.2 j
    have h2 := test28Ray_mod12_and_step_43a.2.2.1 j
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2⟩
  · have hW := test28W_bounds_43a j
    have hq := test28RayQ_summable_and_bounds_43a.2.1 j
    have hWp := test28W_pos_43a j
    have hr_eq : (test28Ray j : ℝ) = ((test28Ray j : ℝ) / test28W j) * test28W j :=
      (div_mul_cancel₀ _ hWp.ne').symm
    constructor
    · rw [hr_eq]
      exact mul_le_mul hq.1 hW.1 (by positivity) (by positivity)
    · rw [hr_eq]
      have hQ_pos : 0 < test28RayQ := lt_trans (by unfold test28H test28B test28N; norm_num) hQ_gt
      calc ((test28Ray j : ℝ) / test28W j) * test28W j
          < test28RayQ * (2 * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp) :=
            mul_lt_mul'' hq.2 hW.2 (by positivity) hWp.le
        _ = 2 * test28RayQ * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp := by ring

private lemma test28Ray_injective_43a : Function.Injective test28Ray := by
  intro i j hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact test28_ray_properties_and_non_repetition.2.2.2.1 i j hlt hEq
  · exact test28_ray_properties_and_non_repetition.2.2.2.1 j i hgt hEq.symm

private lemma test28Map_on_ray_43a (j : ℕ) :
    test28Map (test28Ray j) = test28Ray (j + 1) ∧
    test28Val (test28Ray j) = test28A j ∧
    test28Defect (test28Ray j) = test28RayD j := by
  have hex : ∃ k : ℕ, test28Ray k = test28Ray j := ⟨j, rfl⟩
  have hch : Classical.choose hex = j := test28Ray_injective_43a (Classical.choose_spec hex)
  have hM : test28Map (test28Ray j) = test28Ray (j + 1) := by
    unfold test28Map; simp only [hex, ↓reduceDIte, hch]
  have hV : test28Val (test28Ray j) = test28A j := by
    unfold test28Val; simp only [hex, ↓reduceDIte, hch]
  have hD : test28Defect (test28Ray j) = test28RayD j := by
    unfold test28Defect test28RayD; rw [hM, hV]
  exact ⟨hM, hV, hD⟩

private lemma test28OffMap_spec_43a {x : ℕ} (hx : x % 2 = 1) :
    test28Y (test28OffMap x) ∧
    test28OffMap x % 2 = 1 ∧ ¬ 3 ∣ test28OffMap x ∧
    4 * test28OffMap x = 3 * x + (4 * test28OffMap x - 3 * x) ∧
    1 ≤ 4 * test28OffMap x - 3 * x ∧
    4 * test28OffMap x - 3 * x ≤ 4 * test28H ∧
    (4 * test28OffMap x - 3 * x) % 6 = 1 ∧
    (4 * test28H ≤ 3 * x →
      4 * test28OffMap x - 3 * x ≤ 47 ∧ test28OffMap x < x) := by
  have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
  have hH_big : 100 ≤ test28H := by have := test28B_ge_43a; rw [test28H_eq_43a]; omega
  unfold test28OffMap test28Y
  split_ifs with hlt
  · refine ⟨⟨le_rfl, hH_mod⟩, by omega, by omega, by omega, by omega, by omega, by omega,
      fun hge => by omega⟩
  · dsimp only
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega,
      fun hge => ⟨by omega, by omega⟩⟩

/-- **Pillar 3.2 (`test28_map_structure_and_global_ray_entry`):**
The Test 28 global map `U_* = test28Map` on positive odd integers satisfies:
1. Exact ray agreement `U_*(r_j) = r_{j+1}`, `a_*(r_j) = a_j`, `d_*(r_j) = d_j`;
2. Exact accelerated Collatz-type transition `2^{a_*(x)} U_*(x) = 3 x + d_*(x)` with
   `a_*(x) ∈ {1, 2}`, `1 ≤ d_*(x) ≤ 4 H` (and `d_*(x) ≤ 47` whenever `3 x ≥ 4 H`),
   `d_*(x) ≡ 1 (mod 6)`, `U_*(x)` odd, `3 ∤ U_*(x)`, and `U_*(x) ∈ Y ∪ R_ray`;
3. Global ray entry: every positive odd integer `x` enters the single divergent ray `{r_j}`
   in finitely many steps (`∃ k j, U_*^[k] x = r_j`). -/
theorem test28_map_structure_and_global_ray_entry :
    (∀ j : ℕ, test28Map (test28Ray j) = test28Ray (j + 1) ∧
      test28Val (test28Ray j) = test28A j ∧
      test28Defect (test28Ray j) = test28RayD j) ∧
    (∀ x : ℕ, x % 2 = 1 →
      (test28Val x = 1 ∨ test28Val x = 2) ∧
      2 ^ (test28Val x) * test28Map x = 3 * x + test28Defect x ∧
      1 ≤ test28Defect x ∧ test28Defect x ≤ 4 * test28H ∧ test28Defect x % 6 = 1 ∧
      test28Map x % 2 = 1 ∧ ¬ 3 ∣ test28Map x ∧
      (test28Y (test28Map x) ∨ ∃ j : ℕ, test28Map x = test28Ray j)) ∧
    (∀ x : ℕ, x % 2 = 1 → ∃ k j : ℕ, test28Map^[k] x = test28Ray j) := by
  have hstruct : ∀ x : ℕ, x % 2 = 1 →
      (test28Val x = 1 ∨ test28Val x = 2) ∧
      2 ^ (test28Val x) * test28Map x = 3 * x + test28Defect x ∧
      1 ≤ test28Defect x ∧ test28Defect x ≤ 4 * test28H ∧ test28Defect x % 6 = 1 ∧
      test28Map x % 2 = 1 ∧ ¬ 3 ∣ test28Map x ∧
      (test28Y (test28Map x) ∨ ∃ j : ℕ, test28Map x = test28Ray j) := by
    intro x hx
    by_cases hray : ∃ j : ℕ, test28Ray j = x
    · obtain ⟨j, rfl⟩ := hray
      have ⟨hM, hV, hD⟩ := test28Map_on_ray_43a j
      have hstep := test28_ray_properties_and_non_repetition.2.2.1 j
      have hstep1 := test28_ray_properties_and_non_repetition.2.2.1 (j + 1)
      have hH_big : 47 ≤ 4 * test28H := by unfold test28H test28B test28N; norm_num
      rw [hM, hV, hD]
      exact ⟨test28A_mem_43a j, hstep.1, hstep.2.1, le_trans hstep.2.2.1 hH_big,
        hstep.2.2.2.1, hstep1.2.2.2.2.1, hstep1.2.2.2.2.2, Or.inr ⟨j + 1, rfl⟩⟩
    · have hM : test28Map x = test28OffMap x := by unfold test28Map; simp [hray]
      have hV : test28Val x = 2 := by unfold test28Val; simp [hray]
      have hD : test28Defect x = 4 * test28OffMap x - 3 * x := by
        unfold test28Defect; rw [hM, hV]; norm_num
      have hspec := test28OffMap_spec_43a hx
      rw [hM, hV, hD]
      refine ⟨Or.inr rfl, ?_, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
        hspec.2.1, hspec.2.2.1, Or.inl hspec.1⟩
      simpa using hspec.2.2.2.1
  have hentry : ∀ x : ℕ, x % 2 = 1 → ∃ k j : ℕ, test28Map^[k] x = test28Ray j := by
    intro x
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      intro hx
      by_cases hray : ∃ j : ℕ, test28Ray j = x
      · obtain ⟨j, rfl⟩ := hray
        exact ⟨0, j, rfl⟩
      · have hM : test28Map x = test28OffMap x := by unfold test28Map; simp [hray]
        have hspec := test28OffMap_spec_43a hx
        by_cases hlt : 3 * x < 4 * test28H
        · refine ⟨1, 0, ?_⟩
          simp only [Function.iterate_one, hM, test28OffMap, hlt, ↓reduceIte, test28Ray]
        · push Not at hlt
          have hdec : test28Map x < x := by rw [hM]; exact (hspec.2.2.2.2.2.2.2 hlt).2
          have hodd' : test28Map x % 2 = 1 := by rw [hM]; exact hspec.2.1
          obtain ⟨k, j, hkj⟩ := ih (test28Map x) hdec hodd'
          exact ⟨k + 1, j, by rw [Function.iterate_succ_apply, hkj]⟩
  exact ⟨test28Map_on_ray_43a, hstruct, hentry⟩

/-! ### Subsection 3.3 — Transfer Operator, Exponential Convergence, Pinning & Conservation -/

/-- Exact `Y`-lattice parametrization `y_m = H + 12 m`. -/
def test28YPt (m : ℕ) : ℕ := test28H + 12 * m

/-- Finite set of odd preimages of `y` under `U_* = test28Map`. -/
noncomputable def test28Preimg (y : ℕ) : Finset ℕ :=
  (Finset.range (2 * y + 1)).filter (fun x => x % 2 = 1 ∧ test28Map x = y)

/-- Real transfer operator `(T_* f)(y) = ∑_{U_*(x) = y, x odd} (3 / 2^{a_*(x)}) * f x`. -/
noncomputable def test28Op (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ x ∈ test28Preimg y, (3 / (2 : ℝ) ^ (test28Val x)) * f x

/-- Canonical transfer density iterates `ρ_0^*(y) = 1_{y odd}`, `ρ_{n+1}^* = T_* ρ_n^*`. -/
noncomputable def test28Density : ℕ → ℕ → ℝ
  | 0, y => if y % 2 = 1 then 1 else 0
  | n + 1, y => test28Op (test28Density n) y

/-- Limiting transfer density `ρ_∞^*(y) = lim_{n → ∞} ρ_n^*(y)`. -/
noncomputable def test28Limit (y : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => test28Density n y)

/-- Limiting ray-root density `h^* = ρ_∞^*(H) > 0`. -/
noncomputable def test28HStar : ℝ := test28Limit test28H

/-- Complex twisted transfer operator `(L_ℂ^* f)(y) = ∑_{U_*(x) = y, x odd} (3 / 2^{a_*(x)}) * f x`. -/
noncomputable def test28Opℂ (f : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ x ∈ test28Preimg y, ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) * f x

/-- Twisted harmonic trace `H_ℓ^*(y) = ∑'_{n ≥ 0} ω_ℓ^n (ρ_{n+1}^*(y) - ρ_n^*(y))`. -/
noncomputable def test28TwistedTrace (ℓ : ℤ) (y : ℕ) : ℂ :=
  ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((test28Density (n + 1) y - test28Density n y : ℝ) : ℂ)

/-- Perturbed twisted attenuation loss
`λ_ℓ^*(x) = 1 - (3x / (3x + d_*(x))) * exp(i τ_ℓ log(1 + d_*(x) / (3x)))`. -/
noncomputable def test28TwistedLoss (ℓ : ℤ) (x : ℕ) : ℂ :=
  1 - ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
    cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))

/-- Individual twisted defect summand `s_{ℓ, x}^*` of Test 28 at `x : ℕ`. -/
noncomputable def test28DefectTerm (ℓ : ℤ) (x : ℕ) : ℂ :=
  if x % 2 = 1 then
    ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x
  else 0

/-- Total twisted defect `S_ℓ^* = ∑'_{x : ℕ} test28DefectTerm ℓ x`. -/
noncomputable def test28TotalDefect (ℓ : ℤ) : ℂ :=
  ∑' x : ℕ, test28DefectTerm ℓ x

/-- One-step `Y \ {H}` inverse interval map `(L, R) ↦ ((B + 4 L - 4) / 3 + 1, (B + 4 R) / 3)`. -/
def test28StepInterval (p : ℕ × ℕ) : ℕ × ℕ :=
  ((test28B + 4 * p.1 - 4) / 3 + 1, (test28B + 4 * p.2) / 3)

/-- `n`-th inverse `Y \ {H}` interval `A_n(m)` for `y_m = H + 12 m`
(for `m ≥ 1`, `n ≥ 0`; for `m = 0`, `n ≥ 1`). -/
def test28InvPair (n m : ℕ) : ℕ × ℕ :=
  if m = 0 then test28StepInterval^[n - 1] (1, test28B / 3)
  else test28StepInterval^[n] (m, m)

/-- Cardinality `k_n(m)` of the inverse interval `test28InvPair n m`. -/
def test28InvCard (p : ℕ × ℕ) : ℕ := p.2 + 1 - p.1

/-- Number of ray points `r_j` whose off-ray map would fall into `test28YPt '' [L, R]`. -/
noncomputable def test28RayHoleCount (L R : ℕ) : ℕ :=
  ((Finset.Icc (16 * (test28B + L) - 13) (16 * (test28B + R) + 1)).filter
    (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x)).card

private lemma test28Preimg_mem_iff_43a {y x : ℕ} :
    x ∈ test28Preimg y ↔ x % 2 = 1 ∧ test28Map x = y := by
  unfold test28Preimg
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hx, rfl⟩
  have hst := test28_map_structure_and_global_ray_entry.2.1 x hx
  have hpow : 2 ^ test28Val x ≤ 4 := by rcases hst.1 with h | h <;> rw [h] <;> norm_num
  have h3x : 3 * x < 4 * test28Map x := by
    have := hst.2.1
    have := hst.2.2.1
    have hmul : 2 ^ test28Val x * test28Map x ≤ 4 * test28Map x := Nat.mul_le_mul_right _ hpow
    omega
  omega

private lemma test28Preimg_empty_of_not_Y_or_ray_43a {y : ℕ}
    (hY : ¬ test28Y y) (hR : ∀ j : ℕ, test28Ray j ≠ y) :
    test28Preimg y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [test28Preimg_mem_iff_43a] at hx
  have hst := test28_map_structure_and_global_ray_entry.2.1 x hx.1
  rcases hst.2.2.2.2.2.2.2 with h1 | ⟨j, hj⟩
  · exact hY (hx.2 ▸ h1)
  · exact hR j (hj.symm.trans hx.2)

private lemma test28Preimg_empty_of_dvd_three_43a {y : ℕ} (hy : 3 ∣ y) :
    test28Preimg y = ∅ := by
  refine test28Preimg_empty_of_not_Y_or_ray_43a ?_ ?_
  · rintro ⟨_, hmod⟩; omega
  · intro j hEq
    exact (test28Ray_mod12_and_step_43a.2.2.1 j).2 (hEq ▸ hy)

private lemma test28Ray_succ_not_Y_43a (j : ℕ) : ¬ test28Y (test28Ray (j + 1)) := by
  rintro ⟨_, hmod⟩
  have h := test28Ray_mod12_and_step_43a.2.1 j
  split_ifs at h <;> omega

private lemma test28Preimg_ray_succ_43a (j : ℕ) :
    test28Preimg (test28Ray (j + 1)) = {test28Ray j} := by
  ext x
  rw [test28Preimg_mem_iff_43a, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hM⟩
    by_cases hray : ∃ k : ℕ, test28Ray k = x
    · obtain ⟨k, rfl⟩ := hray
      rw [(test28Map_on_ray_43a k).1] at hM
      have hk := test28Ray_injective_43a hM
      have : k = j := by omega
      rw [this]
    · have hOff : test28Map x = test28OffMap x := by unfold test28Map; simp [hray]
      rw [hOff] at hM
      exact False.elim (test28Ray_succ_not_Y_43a j (hM ▸ (test28OffMap_spec_43a hx).1))
  · rintro rfl
    exact ⟨(test28Ray_mod12_and_step_43a.2.2.1 j).1, (test28Map_on_ray_43a j).1⟩

private lemma test28Ray_gt_four_thirds_H_43a {j : ℕ} (hj : 1 ≤ j) :
    4 * test28H ≤ 3 * test28Ray j := by
  by_cases hj1 : j = 1
  · subst hj1
    have hA0 : test28A 0 = 1 := by
      have h0 := test28P_zero_43a
      have h1_lo := (test28F_step_bounds_43a 0).1
      have h1_hi := (test28F_step_bounds_43a 0).2
      rw [test28F_zero_43a, sub_zero] at h1_lo h1_hi
      have hP1 : test28P 1 = 1 := by
        unfold test28P
        have hge : 1 ≤ Nat.floor (test28F 1) := Nat.le_floor (by norm_num; linarith)
        have hlt : Nat.floor (test28F 1) < 2 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
        omega
      unfold test28A; rw [Nat.zero_add, hP1, h0]
    have hstep := (test28Ray_mod12_and_step_43a.2.2.2 0).1
    have hd1 := (test28Ray_mod12_and_step_43a.2.2.2 0).2.1
    rw [hA0, pow_one, Nat.zero_add, test28Ray_mod12_and_step_43a.1.1] at hstep
    omega
  · have hj2 : 2 ≤ j := by omega
    have hr_ge : (test28H : ℝ) * (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp ≤ (test28Ray j : ℝ) :=
      (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
    have hbase : (1 + (2 : ℝ) / 128) ≤ 1 + (j : ℝ) / (test28N : ℝ) := by
      have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      rw [hN]; linarith
    have hbern : (3 : ℝ) / 2 ≤ (1 + (2 : ℝ) / 128) ^ (32 : ℕ) := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ (2 : ℝ) / 128 by norm_num) 32
      have h2 : (3 : ℝ) / 2 = 1 + (32 : ℕ) * ((2 : ℝ) / 128) := by norm_num
      linarith
    have hpow : (3 : ℝ) / 2 ≤ (1 + (j : ℝ) / (test28N : ℝ)) ^ test28PExp :=
      le_trans hbern (pow_le_pow_left₀ (by norm_num) hbase 32)
    have hH_nn : (0 : ℝ) ≤ (test28H : ℝ) := Nat.cast_nonneg _
    have hreal : (4 : ℝ) * (test28H : ℝ) ≤ 3 * (test28Ray j : ℝ) := by nlinarith
    exact_mod_cast hreal

private lemma test28OffMap_eq_YPt_iff_43a {x m : ℕ} (hm : 1 ≤ m) (hx : x % 2 = 1) :
    test28OffMap x = test28YPt m ↔
      16 * (test28B + m) - 13 ≤ x ∧ x ≤ 16 * (test28B + m) + 1 := by
  have hB_ge := test28B_ge_43a
  unfold test28OffMap test28YPt
  rw [test28H_eq_43a]
  split_ifs with hlt
  · omega
  · dsimp only; omega

private lemma test28OffMap_YPt_eq_YPt_iff_43a {t m : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    test28OffMap (test28YPt t) = test28YPt m ↔
      test28B + 4 * m - 4 < 3 * t ∧ 3 * t ≤ test28B + 4 * m := by
  have hodd : test28YPt t % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
  rw [test28OffMap_eq_YPt_iff_43a hm hodd]
  unfold test28YPt
  rw [test28H_eq_43a]
  have hB_ge := test28B_ge_43a
  omega

private lemma test28OffMap_YPt_eq_H_iff_43a {t : ℕ} (_ht : 1 ≤ t) :
    test28OffMap (test28YPt t) = test28H ↔ 3 * t ≤ test28B := by
  unfold test28OffMap test28YPt
  rw [test28H_eq_43a]
  have hB_ge := test28B_ge_43a
  split_ifs with hlt
  · omega
  · dsimp only; omega

private lemma test28StepInterval_spec_43a {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    let p := test28StepInterval (L, R)
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧
    (∀ t : ℕ, p.1 ≤ t ∧ t ≤ p.2 ↔
      ∃ m : ℕ, L ≤ m ∧ m ≤ R ∧ test28B + 4 * m - 4 < 3 * t ∧ 3 * t ≤ test28B + 4 * m) ∧
    |(test28InvCard p : ℝ) - (4 : ℝ) / 3 * (test28InvCard (L, R) : ℝ)| ≤ 1 ∧
    p.2 ≤ (test28B + 4 * R) / 3 := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  dsimp only [test28StepInterval, test28InvCard]
  refine ⟨by omega, by omega, fun t => ?_, ?_, le_rfl⟩
  · constructor
    · intro ⟨ht1, ht2⟩
      have hlow : test28B + 4 * L - 4 < 3 * t := by omega
      have hhi : 3 * t ≤ test28B + 4 * R := by omega
      refine ⟨(3 * t - test28B + 3) / 4, by omega, by omega, by omega, by omega⟩
    · rintro ⟨m, hm1, hm2, h1, h2⟩
      omega
  · have h3card : 3 * ((test28B + 4 * R) / 3 + 1 - ((test28B + 4 * L - 4) / 3 + 1)) + 2 ≥
        4 * (R + 1 - L) ∧
      3 * ((test28B + 4 * R) / 3 + 1 - ((test28B + 4 * L - 4) / 3 + 1)) ≤
        4 * (R + 1 - L) + 2 := by omega
    have h1 : (4 : ℝ) * ((R + 1 - L : ℕ) : ℝ) ≤
        3 * (((test28B + 4 * R) / 3 + 1 - ((test28B + 4 * L - 4) / 3 + 1) : ℕ) : ℝ) + 2 := by
      exact_mod_cast h3card.1
    have h2 : 3 * (((test28B + 4 * R) / 3 + 1 - ((test28B + 4 * L - 4) / 3 + 1) : ℕ) : ℝ) ≤
        4 * ((R + 1 - L : ℕ) : ℝ) + 2 := by
      exact_mod_cast h3card.2
    rw [abs_le]; constructor <;> linarith

private lemma test28InvPair_bounds_43a (n m : ℕ) (hvalid : 1 ≤ m ∨ 1 ≤ n) :
    let p := test28InvPair n m
    1 ≤ p.1 ∧ p.1 ≤ p.2 ∧
    (test28YPt p.2 : ℝ) ≤ ((4 : ℝ) / 3) ^ n * (test28YPt m : ℝ) := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  have hstep_Y : ∀ (L R : ℕ), 1 ≤ L → L ≤ R →
      let p := test28StepInterval (L, R)
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (test28YPt p.2 : ℝ) ≤ ((4 : ℝ) / 3) * (test28YPt R : ℝ) := by
    intro L R hL hLR
    have hsp := test28StepInterval_spec_43a hL hLR
    refine ⟨hsp.1, hsp.2.1, ?_⟩
    have hnat : 3 * test28YPt (test28StepInterval (L, R)).2 ≤ 4 * test28YPt R := by
      dsimp only [test28StepInterval, test28YPt, test28H]; omega
    have hreal : (3 : ℝ) * (test28YPt (test28StepInterval (L, R)).2 : ℝ) ≤
        4 * (test28YPt R : ℝ) := by exact_mod_cast hnat
    linarith
  by_cases hm0 : m = 0
  · subst hm0
    have hn1 : 1 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have hbase : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ test28B / 3 ∧
        (test28YPt (test28B / 3) : ℝ) ≤ ((4 : ℝ) / 3) * (test28YPt 0 : ℝ) := by
      refine ⟨le_rfl, by omega, ?_⟩
      have hnat : 3 * test28YPt (test28B / 3) ≤ 4 * test28YPt 0 := by
        unfold test28YPt test28H; omega
      have hreal : (3 : ℝ) * (test28YPt (test28B / 3) : ℝ) ≤ 4 * (test28YPt 0 : ℝ) := by
        exact_mod_cast hnat
      linarith
    unfold test28InvPair
    simp only [↓reduceIte, Nat.add_sub_cancel]
    clear hvalid hn1
    induction k with
    | zero => simpa using hbase
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hs := hstep_Y _ _ ih.1 ih.2.1
      refine ⟨hs.1, hs.2.1, ?_⟩
      calc (test28YPt (test28StepInterval (test28StepInterval^[j] (1, test28B / 3))).2 : ℝ)
          ≤ ((4 : ℝ) / 3) * (test28YPt (test28StepInterval^[j] (1, test28B / 3)).2 : ℝ) := hs.2.2
        _ ≤ ((4 : ℝ) / 3) * (((4 : ℝ) / 3) ^ (j + 1) * (test28YPt 0 : ℝ)) :=
            mul_le_mul_of_nonneg_left ih.2.2 (by positivity)
        _ = ((4 : ℝ) / 3) ^ (j + 1 + 1) * (test28YPt 0 : ℝ) := by rw [pow_succ']; ring
  · have hm1 : 1 ≤ m := by omega
    unfold test28InvPair
    simp only [hm0, ↓reduceIte]
    clear hvalid
    induction n with
    | zero => simp [hm1]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hs := hstep_Y _ _ ih.1 ih.2.1
      refine ⟨hs.1, hs.2.1, ?_⟩
      calc (test28YPt (test28StepInterval (test28StepInterval^[j] (m, m))).2 : ℝ)
          ≤ ((4 : ℝ) / 3) * (test28YPt (test28StepInterval^[j] (m, m)).2 : ℝ) := hs.2.2
        _ ≤ ((4 : ℝ) / 3) * (((4 : ℝ) / 3) ^ j * (test28YPt m : ℝ)) :=
            mul_le_mul_of_nonneg_left ih.2.2 (by positivity)
        _ = ((4 : ℝ) / 3) ^ (j + 1) * (test28YPt m : ℝ) := by rw [pow_succ']; ring

private lemma test28Density_zero_outside_43a {n y : ℕ} (hn : 1 ≤ n)
    (hY : ¬ test28Y y) (hR : ∀ j : ℕ, test28Ray j ≠ y) :
    test28Density n y = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold test28Density test28Op
    rw [test28Preimg_empty_of_not_Y_or_ray_43a hY hR, Finset.sum_empty]

private lemma test28Density_zero_of_dvd_three_43a {n y : ℕ} (hn : 1 ≤ n) (hy : 3 ∣ y) :
    test28Density n y = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold test28Density test28Op
    rw [test28Preimg_empty_of_dvd_three_43a hy, Finset.sum_empty]

private lemma test28Density_ray_step_43a (n j : ℕ) :
    test28Density (n + 1) (test28Ray (j + 1)) =
      (3 / (2 : ℝ) ^ (test28A j)) * test28Density n (test28Ray j) := by
  rw [test28Density]; unfold test28Op
  rw [test28Preimg_ray_succ_43a j, Finset.sum_singleton, (test28Map_on_ray_43a j).2.1]

private lemma test28Density_ray_ge_43a {n j : ℕ} (hjn : j ≤ n) :
    test28Density n (test28Ray j) = test28W j * test28Density (n - j) test28H := by
  induction j generalizing n with
  | zero =>
    have hW0 : test28W 0 = 1 := by unfold test28W; rw [test28P_zero_43a]; simp
    rw [hW0, one_mul, Nat.sub_zero]; rfl
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [test28Density_ray_step_43a m k, ih (by omega), test28W_step_43a k]
    have hsub : m - k = m + 1 - (k + 1) := by omega
    rw [hsub]; ring

private lemma test28Density_Y_one_43a {m : ℕ} (hm : 1 ≤ m) :
    test28Density 1 (test28YPt m) =
      6 - ((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) := by
  have hB_ge := test28B_ge_43a
  rw [test28Density]; unfold test28Op
  -- Every `x ∈ test28Preimg (test28YPt m)` is off-ray (`test28Val x = 2`) and odd (`test28Density 0 x = 1`)!
  have hpre_eq : test28Preimg (test28YPt m) =
      ((Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
        (fun x => x % 2 = 1)) \
      ((Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
        (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x)) := by
    ext x
    simp only [test28Preimg_mem_iff_43a, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, hM⟩
      have hnotray : ¬ ∃ j : ℕ, test28Ray j = x := by
        rintro ⟨j, rfl⟩
        rw [(test28Map_on_ray_43a j).1] at hM
        have hY : test28Y (test28YPt m) := ⟨by unfold test28YPt; omega, by unfold test28YPt; rw [test28H_eq_43a]; omega⟩
        exact test28Ray_succ_not_Y_43a j (hM.symm ▸ hY)
      have hOff : test28OffMap x = test28YPt m := by
        unfold test28Map at hM; simp [hnotray] at hM; exact hM
      have hbd := (test28OffMap_eq_YPt_iff_43a hm hx).mp hOff
      exact ⟨⟨hbd, hx⟩, fun h => hnotray h.2.2⟩
    · rintro ⟨⟨hbd, hx⟩, hnot⟩
      have hnotray : ¬ ∃ j : ℕ, test28Ray j = x := fun h => hnot ⟨hbd, hx, h⟩
      refine ⟨hx, ?_⟩
      unfold test28Map; simp only [hnotray, ↓reduceDIte]
      exact (test28OffMap_eq_YPt_iff_43a hm hx).mpr hbd
  have hterm : ∀ x ∈ test28Preimg (test28YPt m),
      (3 / (2 : ℝ) ^ (test28Val x)) * test28Density 0 x = (3 : ℝ) / 4 := by
    intro x hx
    rw [test28Preimg_mem_iff_43a] at hx
    have hnotray : ¬ ∃ j : ℕ, test28Ray j = x := by
      rintro ⟨j, rfl⟩
      have hM := hx.2
      rw [(test28Map_on_ray_43a j).1] at hM
      have hY : test28Y (test28YPt m) := ⟨by unfold test28YPt; omega, by unfold test28YPt; rw [test28H_eq_43a]; omega⟩
      exact test28Ray_succ_not_Y_43a j (hM.symm ▸ hY)
    have hV : test28Val x = 2 := by unfold test28Val; simp [hnotray]
    rw [test28Density]; simp only [hx.1, ↓reduceIte]; rw [hV]; norm_num
  have hodd_card : ((Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
      (fun x => x % 2 = 1)).card = 8 := by
    let f : Fin 8 → ℕ := fun r => 16 * (test28B + m) - 13 + 2 * r.1
    have hEq : (Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
        (fun x => x % 2 = 1) = Finset.univ.image f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨⟨h1, h2⟩, hodd⟩
        refine ⟨⟨(x - (16 * (test28B + m) - 13)) / 2, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨r, rfl⟩
        have hr := r.2
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hEq, Finset.card_image_of_injective _ (fun a b hab => by
      dsimp [f] at hab; ext; omega)]
    simp
  have hsub : (Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
        (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x) ⊆
      (Finset.Icc (16 * (test28B + m) - 13) (16 * (test28B + m) + 1)).filter
        (fun x => x % 2 = 1) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  have hcard_le : test28RayHoleCount m m ≤ 8 := by
    unfold test28RayHoleCount
    exact le_trans (Finset.card_le_card hsub) hodd_card.le
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hpre_eq,
    Finset.card_sdiff_of_subset hsub, hodd_card]
  change ((8 - test28RayHoleCount m m : ℕ) : ℝ) * ((3 : ℝ) / 4) = _
  rw [Nat.cast_sub hcard_le]
  push_cast; ring

private lemma test28Density_Y_step_43a {n m : ℕ} (hn : 1 ≤ n) :
    test28Density (n + 1) (test28YPt m) =
      ((3 : ℝ) / 4) *
        ∑ t ∈ Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2,
          test28Density n (test28YPt t) := by
  have hB_ge := test28B_ge_43a
  rw [test28Density]; unfold test28Op
  -- Every `x ∈ test28Preimg (test28YPt m)` with `test28Density n x ≠ 0` lies in `Y \ {H}`!
  have hY_mem : test28Y (test28YPt m) :=
    ⟨by unfold test28YPt; omega, by unfold test28YPt test28H; omega⟩
  have hnotray_pre : ∀ x ∈ test28Preimg (test28YPt m), ¬ ∃ j : ℕ, test28Ray j = x := by
    intro x hx
    rw [test28Preimg_mem_iff_43a] at hx
    rintro ⟨j, rfl⟩
    rw [(test28Map_on_ray_43a j).1] at hx
    exact test28Ray_succ_not_Y_43a j (hx.2.symm ▸ hY_mem)
  have hmap_img : (Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2).image test28YPt ⊆
      test28Preimg (test28YPt m) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Finset.mem_Icc] at ht
    rw [test28Preimg_mem_iff_43a]
    have ht1 : 1 ≤ t := by
      have := (test28InvPair_bounds_43a 1 m (Or.inr le_rfl)).1
      omega
    have hodd : test28YPt t % 2 = 1 := by unfold test28YPt test28H; omega
    have hnotray : ¬ ∃ j : ℕ, test28Ray j = test28YPt t := by
      rintro ⟨j, hj⟩
      cases j with
      | zero => unfold test28Ray test28YPt at hj; omega
      | succ k =>
        have h := test28Ray_mod12_and_step_43a.2.1 k
        have h1 : test28YPt t % 12 = 1 := by unfold test28YPt test28H; omega
        rw [← hj] at h1; split_ifs at h <;> omega
    refine ⟨hodd, ?_⟩
    unfold test28Map; simp only [hnotray, ↓reduceDIte]
    by_cases hm0 : m = 0
    · subst hm0
      unfold test28InvPair at ht; simp only [↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq] at ht
      change test28OffMap (test28YPt t) = test28H
      exact (test28OffMap_YPt_eq_H_iff_43a ht1).mpr (by omega)
    · have hm1 : 1 ≤ m := by omega
      unfold test28InvPair at ht; simp only [hm0, ↓reduceIte, Function.iterate_one] at ht
      have hsp := (test28StepInterval_spec_43a hm1 le_rfl).2.2.1 t
      obtain ⟨m', hm1', hm2', hlo, hhi⟩ := hsp.mp ht
      have hmEq : m' = m := by omega
      subst hmEq
      exact (test28OffMap_YPt_eq_YPt_iff_43a ht1 hm1).mpr ⟨hlo, hhi⟩
  -- Every `x ∈ test28Preimg (test28YPt m)` outside `image test28YPt` has `test28Density n x = 0`!
  have hzero_out : ∀ x ∈ test28Preimg (test28YPt m),
      x ∉ (Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2).image test28YPt →
      (3 / (2 : ℝ) ^ (test28Val x)) * test28Density n x = 0 := by
    intro x hx hnot
    have hnr := hnotray_pre x hx
    have hnotY : ¬ test28Y x := by
      intro hYx
      obtain ⟨hxge, hxmod⟩ := hYx
      have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
      let t : ℕ := (x - test28H) / 12
      have hxt : x = test28YPt t := by dsimp only [t]; unfold test28YPt; omega
      have ht_ne0 : t ≠ 0 := by
        intro ht0; rw [ht0] at hxt; unfold test28YPt at hxt
        exact hnr ⟨0, by unfold test28Ray; omega⟩
      have ht1 : 1 ≤ t := by omega
      have hOff : test28OffMap (test28YPt t) = test28YPt m := by
        have hM := (test28Preimg_mem_iff_43a.mp hx).2
        unfold test28Map at hM; simp only [hnr, ↓reduceDIte] at hM; rwa [← hxt]
      have ht_mem : t ∈ Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2 := by
        rw [Finset.mem_Icc]
        by_cases hm0 : m = 0
        · subst hm0
          unfold test28InvPair; simp only [↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq]
          change test28OffMap (test28YPt t) = test28H at hOff
          have h3t := (test28OffMap_YPt_eq_H_iff_43a ht1).mp hOff
          exact ⟨ht1, by omega⟩
        · have hm1 : 1 ≤ m := by omega
          unfold test28InvPair; simp only [hm0, ↓reduceIte, Function.iterate_one]
          have hbd := (test28OffMap_YPt_eq_YPt_iff_43a ht1 hm1).mp hOff
          exact (test28StepInterval_spec_43a hm1 le_rfl).2.2.1 t |>.mpr ⟨m, le_rfl, le_rfl, hbd.1, hbd.2⟩
      exact hnot (Finset.mem_image.mpr ⟨t, ht_mem, hxt.symm⟩)
    rw [test28Density_zero_outside_43a hn hnotY (fun j hj => hnr ⟨j, hj⟩), mul_zero]
  rw [← Finset.sum_subset hmap_img hzero_out, Finset.sum_image (fun a _ b _ hab => by
    unfold test28YPt at hab; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hmem := hmap_img (Finset.mem_image_of_mem test28YPt ht)
  have hnr := hnotray_pre _ hmem
  have hV : test28Val (test28YPt t) = 2 := by unfold test28Val; simp [hnr]
  rw [hV]; norm_num

private lemma test28RayHoleCount_add_43a {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    (∑ t ∈ Finset.Icc L R, test28RayHoleCount t t) = test28RayHoleCount L R := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  let S : ℕ → Finset ℕ := fun t =>
    (Finset.Icc (16 * (test28B + t) - 13) (16 * (test28B + t) + 1)).filter
      (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x)
  have hdisj : (Finset.Icc L R : Set ℕ).PairwiseDisjoint S := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hxa hxb
    omega
  have hunion : (Finset.Icc L R).biUnion S =
      (Finset.Icc (16 * (test28B + L) - 13) (16 * (test28B + R) + 1)).filter
        (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, ⟨h1, h2⟩, hodd, hray⟩
      exact ⟨⟨by omega, by omega⟩, hodd, hray⟩
    · rintro ⟨⟨h1, h2⟩, hodd, hray⟩
      refine ⟨(x + 13) / 16 - test28B, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hodd, hray⟩
  unfold test28RayHoleCount
  rw [← hunion, Finset.card_biUnion hdisj]

private lemma test28StepInterval_sum_add_43a (r L R : ℕ) (hL : 1 ≤ L) (hLR : L ≤ R) :
    (∑ t ∈ Finset.Icc L R, (test28InvCard (test28StepInterval^[r] (t, t)) : ℝ)) =
      (test28InvCard (test28StepInterval^[r] (L, R)) : ℝ) ∧
    (∑ t ∈ Finset.Icc L R, (test28RayHoleCount (test28StepInterval^[r] (t, t)).1
        (test28StepInterval^[r] (t, t)).2 : ℝ)) =
      (test28RayHoleCount (test28StepInterval^[r] (L, R)).1
        (test28StepInterval^[r] (L, R)).2 : ℝ) := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  induction r generalizing L R with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    constructor
    · have h1 : ∀ t ∈ Finset.Icc L R, (test28InvCard (t, t) : ℝ) = 1 := fun t _ => by
        unfold test28InvCard; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      unfold test28InvCard; rfl
    · exact_mod_cast test28RayHoleCount_add_43a hL hLR
  | succ s ihs =>
    have hiter_adj : ∀ a b c : ℕ, 1 ≤ a → a ≤ b → b + 1 ≤ c →
        (test28InvCard (test28StepInterval^[s + 1] (a, c)) : ℝ) =
          (test28InvCard (test28StepInterval^[s + 1] (a, b)) : ℝ) +
          (test28InvCard (test28StepInterval^[s + 1] (b + 1, c)) : ℝ) ∧
        (test28RayHoleCount (test28StepInterval^[s + 1] (a, c)).1
            (test28StepInterval^[s + 1] (a, c)).2 : ℝ) =
          (test28RayHoleCount (test28StepInterval^[s + 1] (a, b)).1
            (test28StepInterval^[s + 1] (a, b)).2 : ℝ) +
          (test28RayHoleCount (test28StepInterval^[s + 1] (b + 1, c)).1
            (test28StepInterval^[s + 1] (b + 1, c)).2 : ℝ) := by
      intro a b c ha hab hbc
      have hstep_ab := test28StepInterval_spec_43a ha hab
      have hstep_bc := test28StepInterval_spec_43a (by omega : 1 ≤ b + 1) hbc
      have hstep_ac := test28StepInterval_spec_43a ha (by omega : a ≤ c)
      have hL_eq : (test28StepInterval (a, c)).1 = (test28StepInterval (a, b)).1 := rfl
      have hR_eq : (test28StepInterval (a, c)).2 = (test28StepInterval (b + 1, c)).2 := rfl
      have hmid : (test28StepInterval (b + 1, c)).1 = (test28StepInterval (a, b)).2 + 1 := by
        dsimp only [test28StepInterval]; omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      have h1 := ihs (test28StepInterval (a, c)).1 (test28StepInterval (a, c)).2 hstep_ac.1 hstep_ac.2.1
      have h2 := ihs (test28StepInterval (a, b)).1 (test28StepInterval (a, b)).2 hstep_ab.1 hstep_ab.2.1
      have h3 := ihs (test28StepInterval (b + 1, c)).1 (test28StepInterval (b + 1, c)).2 hstep_bc.1 hstep_bc.2.1
      have hIcc_split : Finset.Icc (test28StepInterval (a, c)).1 (test28StepInterval (a, c)).2 =
          Finset.Icc (test28StepInterval (a, b)).1 (test28StepInterval (a, b)).2 ∪
          Finset.Icc (test28StepInterval (b + 1, c)).1 (test28StepInterval (b + 1, c)).2 := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj_Icc : Disjoint
          (Finset.Icc (test28StepInterval (a, b)).1 (test28StepInterval (a, b)).2)
          (Finset.Icc (test28StepInterval (b + 1, c)).1 (test28StepInterval (b + 1, c)).2) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      constructor
      · rw [← h1.1, hIcc_split, Finset.sum_union hdisj_Icc, h2.1, h3.1]
      · rw [← h1.2, hIcc_split, Finset.sum_union hdisj_Icc, h2.2, h3.2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLR
    clear hLR
    induction d with
    | zero => simp
    | succ e ihe =>
      have hIcc : Finset.Icc L (L + (e + 1)) = insert (L + e + 1) (Finset.Icc L (L + e)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : L + e + 1 ∉ Finset.Icc L (L + e) := by simp
      have hadj := hiter_adj L (L + e) (L + e + 1) hL (by omega) le_rfl
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, show L + (e + 1) = L + e + 1 by omega]
      constructor
      · rw [ihe.1]; linarith [hadj.1]
      · rw [ihe.2]; linarith [hadj.2]

private lemma test28Density_Y_exact_formula_43a {n m : ℕ}
    (hvalid : (1 ≤ m ∧ 1 ≤ n) ∨ (m = 0 ∧ 2 ≤ n)) :
    let p := test28InvPair (n - 1) m
    test28Density n (test28YPt m) =
      6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard p : ℝ) -
        ((3 : ℝ) / 4) ^ n * (test28RayHoleCount p.1 p.2 : ℝ) := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  have hpos_m : ∀ k : ℕ, ∀ m : ℕ, 1 ≤ m →
      let p := test28InvPair k m
      test28Density (k + 1) (test28YPt m) =
        6 * ((3 : ℝ) / 4) ^ k * (test28InvCard p : ℝ) -
          ((3 : ℝ) / 4) ^ (k + 1) * (test28RayHoleCount p.1 p.2 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have h0 : test28InvPair 0 m = (m, m) := by
        unfold test28InvPair; simp [show m ≠ 0 by omega]
      dsimp only; rw [h0]
      have hcard : test28InvCard (m, m) = 1 := by unfold test28InvCard; omega
      rw [hcard, pow_zero, pow_one, mul_one, Nat.cast_one, mul_one]
      exact test28Density_Y_one_43a hm
    | succ j ih =>
      intro m hm
      rw [test28Density_Y_step_43a (show 1 ≤ j + 1 by omega)]
      have h1_pair : test28InvPair 1 m = test28StepInterval (m, m) := by
        unfold test28InvPair; simp [show m ≠ 0 by omega]
      have hsp1 := test28StepInterval_spec_43a hm le_rfl
      have hsum_eq : ∑ t ∈ Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2,
          test28Density (j + 1) (test28YPt t) =
          6 * ((3 : ℝ) / 4) ^ j * (test28InvCard (test28InvPair (j + 1) m) : ℝ) -
            ((3 : ℝ) / 4) ^ (j + 1) *
              (test28RayHoleCount (test28InvPair (j + 1) m).1 (test28InvPair (j + 1) m).2 : ℝ) := by
        have hcongr : ∀ t ∈ Finset.Icc (test28InvPair 1 m).1 (test28InvPair 1 m).2,
            test28Density (j + 1) (test28YPt t) =
              6 * ((3 : ℝ) / 4) ^ j * (test28InvCard (test28StepInterval^[j] (t, t)) : ℝ) -
                ((3 : ℝ) / 4) ^ (j + 1) *
                  (test28RayHoleCount (test28StepInterval^[j] (t, t)).1
                    (test28StepInterval^[j] (t, t)).2 : ℝ) := by
          intro t ht
          rw [Finset.mem_Icc, h1_pair] at ht
          have ht1 : 1 ≤ t := le_trans hsp1.1 ht.1
          have h := ih t ht1
          unfold test28InvPair at h; simp only [show t ≠ 0 by omega, ↓reduceIte] at h
          exact h
        rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hu := test28StepInterval_sum_add_43a j (test28StepInterval (m, m)).1
          (test28StepInterval (m, m)).2 hsp1.1 hsp1.2.1
        rw [h1_pair, hu.1, hu.2]
        have hpair : test28InvPair (j + 1) m = test28StepInterval^[j] (test28StepInterval (m, m)) := by
          unfold test28InvPair; simp only [show m ≠ 0 by omega, ↓reduceIte, Function.iterate_succ_apply]
        rw [← hpair]
      rw [hsum_eq]; ring
  rcases hvalid with ⟨hm1, hn1⟩ | ⟨rfl, hn2⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
    have := hpos_m k m hm1
    simpa only [Nat.add_sub_cancel] using this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [show k + 2 = (k + 1) + 1 by omega, test28Density_Y_step_43a (show 1 ≤ k + 1 by omega)]
    have h1_0 : test28InvPair 1 0 = (1, test28B / 3) := by unfold test28InvPair; simp
    have hcongr : ∀ t ∈ Finset.Icc (test28InvPair 1 0).1 (test28InvPair 1 0).2,
        test28Density (k + 1) (test28YPt t) =
          6 * ((3 : ℝ) / 4) ^ k * (test28InvCard (test28StepInterval^[k] (t, t)) : ℝ) -
            ((3 : ℝ) / 4) ^ (k + 1) *
              (test28RayHoleCount (test28StepInterval^[k] (t, t)).1
                (test28StepInterval^[k] (t, t)).2 : ℝ) := by
      intro t ht
      rw [h1_0, Finset.mem_Icc] at ht
      have h := hpos_m k t ht.1
      unfold test28InvPair at h; simp only [show t ≠ 0 by omega, ↓reduceIte] at h
      exact h
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hu := test28StepInterval_sum_add_43a k 1 (test28B / 3) le_rfl (by omega)
    rw [h1_0, hu.1, hu.2]
    have hpair : test28InvPair (k + 1 + 1 - 1) 0 = test28StepInterval^[k] (1, test28B / 3) := by
      unfold test28InvPair; simp
    dsimp only; rw [hpair, Nat.add_sub_cancel]; ring

private lemma test28Ray_count_le_43a (X : ℝ) (hX : (test28H : ℝ) ≤ X) :
    ((Finset.range (Nat.floor X + 1)).filter (fun x => ∃ j : ℕ, test28Ray j = x)).card ≤
      Nat.floor (128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) + 1 := by
  have hH_pos : (0 : ℝ) < (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
  have hX_pos : 0 < X := lt_of_lt_of_le hH_pos hX
  let J : ℕ := Nat.floor (128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) + 1
  have hsub : (Finset.range (Nat.floor X + 1)).filter (fun x => ∃ j : ℕ, test28Ray j = x) ⊆
      (Finset.range J).image test28Ray := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hx_lt, j, rfl⟩ := hx
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    have hr_le : (test28Ray j : ℝ) ≤ X := by
      have h1 : test28Ray j ≤ Nat.floor X := by omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hX_pos.le)
    have hlow := (test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 j).1
    have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
    have hP : test28PExp = 32 := rfl
    rw [hN, hP] at hlow
    have hpow_le : (1 + (j : ℝ) / 128) ^ (32 : ℕ) ≤ X / (test28H : ℝ) := by
      rw [le_div_iff₀ hH_pos, mul_comm]; linarith
    have hrp : 1 + (j : ℝ) / 128 ≤ (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
      have h1 : ((1 + (j : ℝ) / 128) ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) ≤ (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by norm_num)
      rw [← Real.rpow_natCast (1 + (j : ℝ) / 128) 32, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hj_lt : (j : ℝ) < 128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by linarith
    have hj_ltJ : (j : ℝ) < (J : ℝ) := by
      dsimp only [J]; push_cast
      exact lt_trans hj_lt (Nat.lt_floor_add_one _)
    exact_mod_cast hj_ltJ
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_range]))

private lemma test28RayHoleCount_le_43a {L R : ℕ} (_hL : 1 ≤ L) (_hLR : L ≤ R) :
    (test28RayHoleCount L R : ℝ) ≤
      128 * (2 * (test28YPt R : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1 := by
  have hB_ge : 10 ≤ test28B := by unfold test28B test28N; norm_num
  have hH_pos : (0 : ℝ) < (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
  let X : ℝ := 2 * (test28YPt R : ℝ)
  have hX_ge : (test28H : ℝ) ≤ X := by
    dsimp [X]; unfold test28YPt; push_cast; linarith
  have hmax_le : 16 * (test28B + R) + 1 ≤ Nat.floor X := by
    refine Nat.le_floor ?_
    dsimp [X]; unfold test28YPt test28H; push_cast; linarith
  have hsub : (Finset.Icc (16 * (test28B + L) - 13) (16 * (test28B + R) + 1)).filter
        (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x) ⊆
      (Finset.range (Nat.floor X + 1)).filter (fun x => ∃ j : ℕ, test28Ray j = x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2.2⟩
  have hcard := le_trans (Finset.card_le_card hsub) (test28Ray_count_le_43a X hX_ge)
  have hreal : (test28RayHoleCount L R : ℝ) ≤
      (Nat.floor (128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) : ℝ) + 1 := by
    unfold test28RayHoleCount; exact_mod_cast hcard
  have hfl : (Nat.floor (128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) : ℝ) ≤
      128 * (X / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
  dsimp [X] at hfl
  linarith

private lemma test28Density_Y_diff_bound_43a {n m : ℕ}
    (hvalid : (1 ≤ m ∧ 1 ≤ n) ∨ (m = 0 ∧ 2 ≤ n)) :
    |test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m)| ≤
      600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
  have hH_pos : (0 : ℝ) < (test28H : ℝ) := by unfold test28H test28B test28N; norm_num
  have hY_geH : (test28H : ℝ) ≤ (test28YPt m : ℝ) := by unfold test28YPt; push_cast; linarith
  have hratio_ge1 : 1 ≤ (test28YPt m : ℝ) / (test28H : ℝ) := (one_le_div hH_pos).mpr hY_geH
  have hrp_ge1 : 1 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) :=
    Real.one_le_rpow hratio_ge1 (by norm_num)
  have hvalid1 : (1 ≤ m ∧ 1 ≤ n + 1) ∨ (m = 0 ∧ 2 ≤ n + 1) := by
    rcases hvalid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h1, by omega⟩; exact Or.inr ⟨h1, by omega⟩]
  have hf_n := test28Density_Y_exact_formula_43a hvalid
  have hf_n1 := test28Density_Y_exact_formula_43a hvalid1
  dsimp only at hf_n hf_n1
  rw [Nat.add_sub_cancel] at hf_n1
  have hpair_step : test28InvPair n m = test28StepInterval (test28InvPair (n - 1) m) := by
    rcases hvalid with ⟨hm1, hn1⟩ | ⟨rfl, hn2⟩
    · unfold test28InvPair
      simp only [show m ≠ 0 by omega, ↓reduceIte]
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Function.iterate_succ_apply']
    · unfold test28InvPair
      simp only [↓reduceIte]
      have : n - 1 = (n - 1 - 1) + 1 := by omega
      conv_lhs => rw [this, Function.iterate_succ_apply']
  have hvalid_p : 1 ≤ m ∨ 1 ≤ n - 1 := by
    rcases hvalid with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr (by omega)]
  have hvalid_p1 : 1 ≤ m ∨ 1 ≤ n := by
    rcases hvalid with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr (by omega)]
  have hbp := test28InvPair_bounds_43a (n - 1) m hvalid_p
  have hstep_sp := test28StepInterval_spec_43a hbp.1 hbp.2.1
  have hmain_diff : |6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
      6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ)| ≤
      6 * ((3 : ℝ) / 4) ^ n := by
    have hn1 : 1 ≤ n := by rcases hvalid with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hpow : ((3 : ℝ) / 4) ^ n = ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hfac : 6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
        6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ) =
        6 * ((3 : ℝ) / 4) ^ n *
          ((test28InvCard (test28StepInterval (test28InvPair (n - 1) m)) : ℝ) -
            (4 : ℝ) / 3 * (test28InvCard (test28InvPair (n - 1) m) : ℝ)) := by
      rw [hpair_step, hpow]; ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * ((3 : ℝ) / 4) ^ n)]
    calc 6 * ((3 : ℝ) / 4) ^ n *
          |(test28InvCard (test28StepInterval (test28InvPair (n - 1) m)) : ℝ) -
            (4 : ℝ) / 3 * (test28InvCard (test28InvPair (n - 1) m) : ℝ)|
        ≤ 6 * ((3 : ℝ) / 4) ^ n * 1 := mul_le_mul_of_nonneg_left hstep_sp.2.2.2.1 (by positivity)
      _ = 6 * ((3 : ℝ) / 4) ^ n := mul_one _
  have hhole_bd : ∀ k : ℕ, (1 ≤ m ∨ 1 ≤ k) →
      ((3 : ℝ) / 4) ^ (k + 1) *
        (test28RayHoleCount (test28InvPair k m).1 (test28InvPair k m).2 : ℝ) ≤
      200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by
    intro k hvk
    have hbk := test28InvPair_bounds_43a k m hvk
    have hh := test28RayHoleCount_le_43a hbk.1 hbk.2.1
    have hY_le : 2 * (test28YPt (test28InvPair k m).2 : ℝ) / (test28H : ℝ) ≤
        2 * ((4 : ℝ) / 3) ^ k * ((test28YPt m : ℝ) / (test28H : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hbk.2.2 (by norm_num : (0 : ℝ) ≤ 2)
      have hdiv := div_le_div_of_nonneg_right this hH_pos.le
      linarith [show 2 * (((4 : ℝ) / 3) ^ k * (test28YPt m : ℝ)) / (test28H : ℝ) =
        2 * ((4 : ℝ) / 3) ^ k * ((test28YPt m : ℝ) / (test28H : ℝ)) by ring]
    have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
      have : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have hrp_split : (2 * ((4 : ℝ) / 3) ^ k * ((test28YPt m : ℝ) / (test28H : ℝ))) ^ ((1 : ℝ) / 32) =
        (2 : ℝ) ^ ((1 : ℝ) / 32) * (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) *
          ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
    have hpow_comb : ((3 : ℝ) / 4) ^ k * (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) =
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by
      have h1 : (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) = (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) ^ k := by
        rw [← Real.rpow_natCast ((4 : ℝ) / 3) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) k, ← Real.rpow_mul (by norm_num)]
        have hinv : ((4 : ℝ) / 3) = ((3 : ℝ) / 4)⁻¹ := by norm_num
        rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [h1, ← mul_pow]
      congr 1
      conv_lhs => arg 1; rw [← Real.rpow_one ((3 : ℝ) / 4)]
      rw [← Real.rpow_add (by norm_num)]
      congr 1; norm_num
    have h34_le : ((3 : ℝ) / 4) ^ k ≤ (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by
      refine pow_le_pow_left₀ (by norm_num) ?_ k
      have h1 : ((3 : ℝ) / 4) ^ (1 : ℝ) ≤ ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h1
    have hhh : (test28RayHoleCount (test28InvPair k m).1 (test28InvPair k m).2 : ℝ) ≤
        256 * (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1 := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
      rw [hrp_split] at h1
      have hnn : 0 ≤ (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
        positivity
      nlinarith
    rw [pow_succ']
    calc ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ k *
          (test28RayHoleCount (test28InvPair k m).1 (test28InvPair k m).2 : ℝ)
        ≤ ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ k *
            (256 * (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1) :=
          mul_le_mul_of_nonneg_left hhh (by positivity)
      _ = 192 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
            (((3 : ℝ) / 4) ^ k * (((4 : ℝ) / 3) ^ k) ^ ((1 : ℝ) / 32)) + (3 / 4) * ((3 : ℝ) / 4) ^ k := by ring
      _ = 192 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
            (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k + (3 / 4) * ((3 : ℝ) / 4) ^ k := by rw [hpow_comb]
      _ ≤ 200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
            (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by
          have h1 : ((3 : ℝ) / 4) ^ k ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
              (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by
            calc ((3 : ℝ) / 4) ^ k ≤ 1 * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by linarith
              _ ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
                    (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k :=
                  mul_le_mul_of_nonneg_right hrp_ge1 (by positivity)
          have hnn : 0 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
              (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ k := by positivity
          linarith
  have hh_n := hhole_bd n hvalid_p1
  have hh_nm1 := hhole_bd (n - 1) hvalid_p
  have hn1 : 1 ≤ n := by rcases hvalid with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hnm1_add : n - 1 + 1 = n := by omega
  rw [hnm1_add] at hh_nm1
  have hγ_step : (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ (n - 1) ≤ (4 / 3) * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
    have hpow : (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n =
        ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hge34 : (3 : ℝ) / 4 ≤ ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (31 : ℝ) / 32 ≤ 1)
      simpa using this
    rw [hpow]
    have hnn : 0 ≤ (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ (n - 1) := by positivity
    nlinarith
  have h34_le_γ : ((3 : ℝ) / 4) ^ n ≤ (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
    refine pow_le_pow_left₀ (by norm_num) ?_ n
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (31 : ℝ) / 32 ≤ 1)
    simpa using this
  rw [hf_n, hf_n1]
  have hrearr :
      (6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
          ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ)) -
      (6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ) -
          ((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ)) =
      (6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
          6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ)) +
        (((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) -
          ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ)) := by
    ring
  rw [hrearr]
  have habs_hole :
      |((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) -
        ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ)| ≤
      ((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) +
        ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ) := by
    have ha : 0 ≤ ((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) := by positivity
    have hb : 0 ≤ ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  have h1 := abs_add_le
    (6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
      6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ))
    (((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) -
      ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ))
  have h2 : 200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
      (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ (n - 1) ≤
      (200 * (4 / 3)) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
    have := mul_le_mul_of_nonneg_left hγ_step
      (by positivity : 0 ≤ 200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
    linarith
  have h3 : 6 * ((3 : ℝ) / 4) ^ n ≤
      6 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
    have h3a : ((3 : ℝ) / 4) ^ n ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
        (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by
      calc ((3 : ℝ) / 4) ^ n ≤ 1 * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hrp_ge1 (by positivity)
    linarith
  have hnn_rhs : 0 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
      (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n := by positivity
  linarith

private lemma test28_gamma_lt_one_43a :
    (0 : ℝ) < ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) ∧ ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) < 1 := by
  refine ⟨by positivity, ?_⟩
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

private lemma test28Density_diff_summable_and_limit_43a (y : ℕ) :
    Summable (fun n : ℕ => |test28Density (n + 1) y - test28Density n y|) ∧
    Tendsto (fun n : ℕ => test28Density n y) atTop (nhds (test28Limit y)) ∧
    test28Density 0 y + ∑' n : ℕ, (test28Density (n + 1) y - test28Density n y) = test28Limit y ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |test28Density n y - test28Limit y| ≤
      C * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n) := by
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hγ_pos : 0 < γ := test28_gamma_lt_one_43a.1
  have hγ_lt1 : γ < 1 := test28_gamma_lt_one_43a.2
  -- First prove an exponential bound `∃ C > 0, ∀ n, |ρ_{n+1}(y) - ρ_n(y)| ≤ C * γ^n`!
  have hexp_diff : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |test28Density (n + 1) y - test28Density n y| ≤ C * γ ^ n := by
    by_cases hY : test28Y y
    · obtain ⟨hyge, hymod⟩ := hY
      have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
      let m : ℕ := (y - test28H) / 12
      have hym : y = test28YPt m := by dsimp only [m]; unfold test28YPt; omega
      rw [hym]
      let C₀ : ℝ := max (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
        (max (|test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)|)
          (|test28Density 2 (test28YPt m) - test28Density 1 (test28YPt m)| / γ)) + 1
      refine ⟨C₀, by positivity, fun n => ?_⟩
      by_cases hn2 : 2 ≤ n
      · have hval : (1 ≤ m ∧ 1 ≤ n) ∨ (m = 0 ∧ 2 ≤ n) := by
          by_cases hm0 : m = 0
          · exact Or.inr ⟨hm0, hn2⟩
          · exact Or.inl ⟨by omega, by omega⟩
        have hbd := test28Density_Y_diff_bound_43a hval
        have hC : 600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) ≤ C₀ := by
          dsimp [C₀]; linarith [le_max_left (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
            (max (|test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)|)
              (|test28Density 2 (test28YPt m) - test28Density 1 (test28YPt m)| / γ))]
        exact le_trans hbd (mul_le_mul_of_nonneg_right hC (by positivity))
      · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
        · rw [pow_zero, mul_one]
          have h1 : |test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)| ≤ C₀ := by
            dsimp [C₀]
            have := le_trans (le_max_left _ _) (le_max_right
              (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
              (max (|test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)|)
                (|test28Density 2 (test28YPt m) - test28Density 1 (test28YPt m)| / γ)))
            linarith
          exact h1
        · rw [pow_one]
          have h1 : |test28Density 2 (test28YPt m) - test28Density 1 (test28YPt m)| / γ ≤ C₀ := by
            dsimp [C₀]
            have := le_trans (le_max_right _ _) (le_max_right
              (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
              (max (|test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)|)
                (|test28Density 2 (test28YPt m) - test28Density 1 (test28YPt m)| / γ)))
            linarith
          have := mul_le_mul_of_nonneg_right h1 hγ_pos.le
          rwa [div_mul_cancel₀ _ hγ_pos.ne'] at this
    · by_cases hR : ∃ j : ℕ, test28Ray j = y
      · obtain ⟨j, rfl⟩ := hR
        -- For `n ≥ j + 2`, `ρ_{n+1}(r_j) - ρ_n(r_j) = w_j * (ρ_{n-j+1}(H) - ρ_{n-j}(H))`!
        let M_fin : ℝ := (Finset.range (j + 2)).sup' ⟨0, by simp⟩
          (fun n => |test28Density (n + 1) (test28Ray j) - test28Density n (test28Ray j)| / γ ^ n)
        let C₀ : ℝ := max (test28W j * 600 / γ ^ j) M_fin + 1
        have hC0_pos : 0 < C₀ := by
          have h1 : 0 < test28W j * 600 / γ ^ j := by have := test28W_pos_43a j; positivity
          have h2 : test28W j * 600 / γ ^ j ≤ max (test28W j * 600 / γ ^ j) M_fin := le_max_left _ _
          dsimp [C₀]; linarith
        refine ⟨C₀, hC0_pos, fun n => ?_⟩
        by_cases hn : j + 2 ≤ n
        · rw [test28Density_ray_ge_43a (by omega : j ≤ n + 1), test28Density_ray_ge_43a (by omega : j ≤ n)]
          have hsub : n + 1 - j = (n - j) + 1 := by omega
          rw [hsub, ← mul_sub, abs_mul, abs_of_pos (test28W_pos_43a j)]
          have hH := test28Density_Y_diff_bound_43a (m := 0) (n := n - j) (Or.inr ⟨rfl, by omega⟩)
          have hY0 : test28YPt 0 = test28H := by unfold test28YPt; simp
          rw [hY0, div_self test28H_pos_43a.ne',
            Real.one_rpow, mul_one] at hH
          have hpow : γ ^ n = γ ^ j * γ ^ (n - j) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hC_ge : test28W j * 600 / γ ^ j ≤ C₀ := by
            dsimp [C₀]; linarith [le_max_left (test28W j * 600 / γ ^ j) M_fin]
          calc test28W j * |test28Density (n - j + 1) test28H - test28Density (n - j) test28H|
              ≤ test28W j * (600 * γ ^ (n - j)) := mul_le_mul_of_nonneg_left hH (test28W_pos_43a j).le
            _ = (test28W j * 600 / γ ^ j) * γ ^ n := by
                rw [hpow]; field_simp [(show γ ^ j ≠ 0 by positivity)]
            _ ≤ C₀ * γ ^ n := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        · have hn_mem : n ∈ Finset.range (j + 2) := Finset.mem_range.mpr (by omega)
          have hle : |test28Density (n + 1) (test28Ray j) - test28Density n (test28Ray j)| / γ ^ n ≤ M_fin :=
            Finset.le_sup' (fun k => |test28Density (k + 1) (test28Ray j) - test28Density k (test28Ray j)| / γ ^ k) hn_mem
          have hC_ge : M_fin ≤ C₀ := by
            dsimp [C₀]; linarith [le_max_right (test28W j * 600 / γ ^ j) M_fin]
          have := mul_le_mul_of_nonneg_right (le_trans hle hC_ge) (by positivity : 0 ≤ γ ^ n)
          rwa [div_mul_cancel₀ _ (by positivity)] at this
      · push Not at hR
        refine ⟨2, by norm_num, fun n => ?_⟩
        cases n with
        | zero =>
          rw [pow_zero, mul_one, test28Density_zero_outside_43a le_rfl hY hR]
          unfold test28Density; split_ifs <;> norm_num
        | succ k =>
          rw [test28Density_zero_outside_43a (by omega) hY hR,
            test28Density_zero_outside_43a (by omega) hY hR, sub_self, abs_zero]
          positivity
  obtain ⟨C, hC_pos, hdiff⟩ := hexp_diff
  have hgeom : Summable (fun n : ℕ => C * γ ^ n) :=
    (summable_geometric_of_lt_one hγ_pos.le hγ_lt1).mul_left C
  have hsumm_abs : Summable (fun n : ℕ => |test28Density (n + 1) y - test28Density n y|) :=
    hgeom.of_nonneg_of_le (fun _ => abs_nonneg _) hdiff
  have hsumm : Summable (fun n : ℕ => test28Density (n + 1) y - test28Density n y) :=
    hsumm_abs.of_abs
  have hpart : ∀ N : ℕ,
      test28Density 0 y + ∑ n ∈ Finset.range N, (test28Density (n + 1) y - test28Density n y) =
        test28Density N y := by
    intro N; induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
  have hlim_val : Tendsto (fun N : ℕ => test28Density N y) atTop
      (nhds (test28Density 0 y + ∑' n : ℕ, (test28Density (n + 1) y - test28Density n y))) :=
    (tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).congr hpart
  have hEq_lim : test28Density 0 y + ∑' n : ℕ, (test28Density (n + 1) y - test28Density n y) =
      test28Limit y := (hlim_val.limUnder_eq).symm
  have hlim : Tendsto (fun N : ℕ => test28Density N y) atTop (nhds (test28Limit y)) :=
    hEq_lim ▸ hlim_val
  have htail : ∀ n : ℕ, |test28Density n y - test28Limit y| ≤ (C / (1 - γ)) * γ ^ n := by
    intro n
    have hsub_eq : test28Limit y - test28Density n y =
        ∑' k : ℕ, (test28Density (k + n + 1) y - test28Density (k + n) y) := by
      rw [← hEq_lim, ← hpart n]
      have hsp := hsumm.sum_add_tsum_nat_add n
      linarith
    rw [abs_sub_comm, hsub_eq]
    have hts : Summable (fun k : ℕ => |test28Density (k + n + 1) y - test28Density (k + n) y|) :=
      hsumm_abs.comp_injective (add_left_injective n)
    have hnorm := norm_tsum_le_tsum_norm (f := fun k => test28Density (k + n + 1) y - test28Density (k + n) y)
      (by simpa only [Real.norm_eq_abs] using hts)
    simp only [Real.norm_eq_abs] at hnorm
    have hdom_k : ∀ k : ℕ, |test28Density (k + n + 1) y - test28Density (k + n) y| ≤ (C * γ ^ n) * γ ^ k := by
      intro k
      calc |test28Density (k + n + 1) y - test28Density (k + n) y|
          ≤ C * γ ^ (k + n) := hdiff (k + n)
        _ = (C * γ ^ n) * γ ^ k := by rw [pow_add]; ring
    have hsum_k := ((hasSum_geometric_of_lt_one hγ_pos.le hγ_lt1).mul_left (C * γ ^ n))
    calc |∑' k : ℕ, (test28Density (k + n + 1) y - test28Density (k + n) y)|
        ≤ ∑' k : ℕ, |test28Density (k + n + 1) y - test28Density (k + n) y| := hnorm
      _ ≤ ∑' k : ℕ, (C * γ ^ n) * γ ^ k := Summable.tsum_le_tsum hdom_k hts hsum_k.summable
      _ = (C * γ ^ n) * (1 - γ)⁻¹ := hsum_k.tsum_eq
      _ = (C / (1 - γ)) * γ ^ n := by ring
  exact ⟨hsumm_abs, hlim, hEq_lim, C / (1 - γ), by positivity, htail⟩

private lemma test28_one_sub_gamma_ge_43a :
    (1 : ℝ) / 128 ≤ 1 - ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32) := by
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hpow_ge : (3 : ℝ) / 4 ≤ (1 - (1 : ℝ) / 128) ^ (32 : ℕ) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 : ℝ) / 128) by norm_num) 32
    have h2 : (1 : ℝ) + -((1 : ℝ) / 128) = 1 - (1 : ℝ) / 128 := by ring
    have h3 : (3 : ℝ) / 4 = 1 + (32 : ℕ) * -((1 : ℝ) / 128) := by norm_num
    rw [h2] at h1; linarith
  have hγ32 : γ ^ (32 : ℕ) ≤ (3 : ℝ) / 4 := by
    dsimp [γ]
    rw [← Real.rpow_natCast (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) 32, ← Real.rpow_mul (by norm_num)]
    have h31 : ((31 : ℝ) / 32) * ((32 : ℕ) : ℝ) = ((31 : ℕ) : ℝ) := by norm_num
    rw [h31, Real.rpow_natCast]
    have : ((3 : ℝ) / 4) ^ (31 : ℕ) ≤ ((3 : ℝ) / 4) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  by_contra hlt; push Not at hlt
  have hgt : 1 - (1 : ℝ) / 128 < γ := by linarith
  have hpow_lt : (1 - (1 : ℝ) / 128) ^ (32 : ℕ) < γ ^ (32 : ℕ) :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith

private lemma test28HStar_pos_43a : (test28B : ℝ) / 2 ≤ test28HStar ∧ 0 < test28HStar := by
  have hB_ge := test28B_ge_43a
  have hB_real : (1000000 : ℝ) ≤ (test28B : ℝ) := by exact_mod_cast hB_ge
  have hlim := (test28Density_diff_summable_and_limit_43a test28H).2.1
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hγ_pos : 0 < γ := test28_gamma_lt_one_43a.1
  have hγ_lt1 : γ < 1 := test28_gamma_lt_one_43a.2
  have h1_sub_γ : (1 : ℝ) / 128 ≤ 1 - γ := test28_one_sub_gamma_ge_43a
  have hρ2_ge : (3 / 2 : ℝ) * (test28B : ℝ) - 400 ≤ test28Density 2 test28H := by
    have hY0 : test28YPt 0 = test28H := by unfold test28YPt; simp
    have hf := test28Density_Y_exact_formula_43a (m := 0) (n := 2) (Or.inr ⟨rfl, le_rfl⟩)
    dsimp only at hf
    rw [hY0] at hf
    have h1 : test28InvPair (2 - 1) 0 = (1, test28B / 3) := by unfold test28InvPair; simp
    rw [h1] at hf
    have hcard : test28InvCard (1, test28B / 3) = test28B / 3 := by unfold test28InvCard; omega
    have h3div : (test28B : ℝ) - 3 ≤ 3 * ((test28B / 3 : ℕ) : ℝ) := by
      have hnat : test28B ≤ 3 * (test28B / 3) + 2 := by omega
      have : (test28B : ℝ) ≤ 3 * ((test28B / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have hhole := test28RayHoleCount_le_43a (L := 1) (R := test28B / 3) le_rfl (by omega)
    have hY_le : 2 * (test28YPt (test28B / 3) : ℝ) / (test28H : ℝ) ≤ 4 := by
      rw [div_le_iff₀ test28H_pos_43a]
      have hnat : 2 * test28YPt (test28B / 3) ≤ 4 * test28H := by
        unfold test28YPt; rw [test28H_eq_43a]; omega
      exact_mod_cast hnat
    have h4_le : (4 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
      have h1 : (4 : ℝ) ^ ((1 : ℝ) / 32) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hhole_le : (test28RayHoleCount 1 (test28B / 3) : ℝ) ≤ 257 := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
      linarith only [hhole, h1, h4_le]
    rw [hf, hcard]
    have hpow1 : ((3 : ℝ) / 4) ^ (2 - 1) = (3 : ℝ) / 4 := by norm_num
    have hpow2 : ((3 : ℝ) / 4) ^ (2 : ℕ) = (9 : ℝ) / 16 := by norm_num
    rw [hpow1, hpow2]
    linarith only [h3div, hhole_le]
  have hρn_ge : ∀ n : ℕ, 2 ≤ n → (test28B : ℝ) / 2 ≤ test28Density n test28H := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    have hdiff_sum : |test28Density (k + 2) test28H - test28Density 2 test28H| ≤ 600 / (1 - γ) := by
      have ht : test28Density (k + 2) test28H - test28Density 2 test28H =
          ∑ j ∈ Finset.range k, (test28Density (j + 2 + 1) test28H - test28Density (j + 2) test28H) := by
        induction k with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, ← ihr]; ring
      rw [ht]
      calc |∑ j ∈ Finset.range k, (test28Density (j + 2 + 1) test28H - test28Density (j + 2) test28H)|
          ≤ ∑ j ∈ Finset.range k, |test28Density (j + 2 + 1) test28H - test28Density (j + 2) test28H| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range k, 600 * γ ^ (j + 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := test28Density_Y_diff_bound_43a (m := 0) (n := j + 2) (Or.inr ⟨rfl, by omega⟩)
            have hY0 : test28YPt 0 = test28H := by unfold test28YPt; simp
            rw [hY0, div_self test28H_pos_43a.ne', Real.one_rpow, mul_one] at h1
            exact h1
        _ ≤ ∑ j ∈ Finset.range k, 600 * γ ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hpow : γ ^ (j + 2) ≤ γ ^ j :=
              pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le (by omega)
            exact mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = 600 * ∑ j ∈ Finset.range k, γ ^ j := by rw [← Finset.mul_sum]
        _ ≤ 600 * (1 - γ)⁻¹ := by
            have hsum := sum_le_hasSum (Finset.range k) (fun j _ => pow_nonneg hγ_pos.le j)
              (hasSum_geometric_of_lt_one hγ_pos.le hγ_lt1)
            exact mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 600 / (1 - γ) := by ring
    have h600 : 600 / (1 - γ) ≤ 600 * 128 := by
      rw [div_le_iff₀ (by linarith only [h1_sub_γ])]; linarith only [h1_sub_γ]
    linarith only [hρ2_ge, hB_real, h600, (abs_le.mp hdiff_sum).1]
  have hge : (test28B : ℝ) / 2 ≤ test28HStar :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hρn_ge⟩)
  exact ⟨hge, by linarith only [hge, hB_real]⟩

private lemma test28Limit_ray_eq_43a (j : ℕ) :
    test28Limit (test28Ray j) = test28W j * test28HStar := by
  have hlim_j := (test28Density_diff_summable_and_limit_43a (test28Ray j)).2.1
  have hlim_H := (test28Density_diff_summable_and_limit_43a test28H).2.1
  have hshift : Tendsto (fun n : ℕ => test28W j * test28Density (n - j) test28H) atTop
      (nhds (test28W j * test28HStar)) := by
    have hsub : Tendsto (fun n : ℕ => n - j) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + j, fun n hn => by omega⟩
    exact (hlim_H.comp hsub).const_mul (test28W j)
  have hev : ∀ᶠ n : ℕ in atTop, test28Density n (test28Ray j) = test28W j * test28Density (n - j) test28H :=
    Filter.eventually_atTop.mpr ⟨j, fun n hn => test28Density_ray_ge_43a hn⟩
  exact tendsto_nhds_unique hlim_j (hshift.congr' (hev.mono fun _ h => h.symm))

private lemma test28Density_nonneg_43a (n y : ℕ) : 0 ≤ test28Density n y := by
  induction n generalizing y with
  | zero => unfold test28Density; split_ifs <;> norm_num
  | succ k ih =>
    unfold test28Density test28Op
    exact Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (ih x)

private lemma test28Limit_Y_bounds_43a {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ test28Limit (test28YPt m) ∧ test28Limit (test28YPt m) ≤ 24 := by
  have hlim := (test28Density_diff_summable_and_limit_43a (test28YPt m)).2.1
  have hnn : 0 ≤ test28Limit (test28YPt m) :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => test28Density_nonneg_43a n _)
  -- For all `k ≥ 0`, `6 * (3/4)^k * k_k(m) ≤ 6 + 6 * ∑_{j=1}^k (3/4)^j ≤ 6 + 18 = 24`!
  have hle24 : ∀ k : ℕ, test28Density (k + 1) (test28YPt m) ≤ 24 := by
    intro k
    have hf := test28Density_Y_exact_formula_43a (m := m) (n := k + 1) (Or.inl ⟨hm, by omega⟩)
    dsimp only at hf; rw [Nat.add_sub_cancel] at hf
    have hhole_nn : 0 ≤ ((3 : ℝ) / 4) ^ (k + 1) *
        (test28RayHoleCount (test28InvPair k m).1 (test28InvPair k m).2 : ℝ) := by positivity
    have hmain_le : 6 * ((3 : ℝ) / 4) ^ k * (test28InvCard (test28InvPair k m) : ℝ) ≤
        6 + 18 * (1 - ((3 : ℝ) / 4) ^ k) := by
      clear hf hhole_nn
      induction k with
      | zero =>
        have h0 : test28InvPair 0 m = (m, m) := by unfold test28InvPair; simp [show m ≠ 0 by omega]
        rw [h0, pow_zero, mul_one]
        have hc : test28InvCard (m, m) = 1 := by unfold test28InvCard; omega
        rw [hc]; norm_num
      | succ j ih =>
        have hbp := test28InvPair_bounds_43a j m (Or.inl hm)
        have hsp := test28StepInterval_spec_43a hbp.1 hbp.2.1
        have hstep : test28InvPair (j + 1) m = test28StepInterval (test28InvPair j m) := by
          unfold test28InvPair; simp only [show m ≠ 0 by omega, ↓reduceIte, Function.iterate_succ_apply']
        have hdiff : 6 * ((3 : ℝ) / 4) ^ (j + 1) * (test28InvCard (test28InvPair (j + 1) m) : ℝ) -
            6 * ((3 : ℝ) / 4) ^ j * (test28InvCard (test28InvPair j m) : ℝ) ≤
            6 * ((3 : ℝ) / 4) ^ (j + 1) := by
          have hfac : 6 * ((3 : ℝ) / 4) ^ (j + 1) * (test28InvCard (test28InvPair (j + 1) m) : ℝ) -
              6 * ((3 : ℝ) / 4) ^ j * (test28InvCard (test28InvPair j m) : ℝ) =
              6 * ((3 : ℝ) / 4) ^ (j + 1) *
                ((test28InvCard (test28StepInterval (test28InvPair j m)) : ℝ) -
                  (4 : ℝ) / 3 * (test28InvCard (test28InvPair j m) : ℝ)) := by
            rw [hstep, pow_succ']; ring
          rw [hfac]
          have hle1 : (test28InvCard (test28StepInterval (test28InvPair j m)) : ℝ) -
              (4 : ℝ) / 3 * (test28InvCard (test28InvPair j m) : ℝ) ≤ 1 := (abs_le.mp hsp.2.2.2.1).2
          have hnn6 : 0 ≤ 6 * ((3 : ℝ) / 4) ^ (j + 1) := by positivity
          nlinarith
        have hgeom_step : 18 * (1 - ((3 : ℝ) / 4) ^ j) + 6 * ((3 : ℝ) / 4) ^ (j + 1) =
            18 * (1 - ((3 : ℝ) / 4) ^ (j + 1)) := by rw [pow_succ']; ring
        linarith
    have hpow_nn : 0 ≤ ((3 : ℝ) / 4) ^ k := by positivity
    linarith
  have htop : test28Limit (test28YPt m) ≤ 24 :=
    le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hle24 k⟩)
  exact ⟨hnn, htop⟩

private lemma test28TwistedTrace_summable_43a (ℓ : ℤ) (y : ℕ) :
    Summable (fun n : ℕ => ‖(omegaPhase ℓ) ^ n * ((test28Density (n + 1) y - test28Density n y : ℝ) : ℂ)‖) ∧
    Summable (fun n : ℕ => (omegaPhase ℓ) ^ n * ((test28Density (n + 1) y - test28Density n y : ℝ) : ℂ)) := by
  have h1 : Summable (fun n : ℕ => ‖(omegaPhase ℓ) ^ n * ((test28Density (n + 1) y - test28Density n y : ℝ) : ℂ)‖) := by
    refine (test28Density_diff_summable_and_limit_43a y).1.congr fun n => ?_
    rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨h1, h1.of_norm⟩

private lemma test28TwistedTrace_zero_freq_43a {y : ℕ} (hy : y % 2 = 1) :
    1 + test28TwistedTrace 0 y = (test28Limit y : ℂ) := by
  unfold test28TwistedTrace
  have hω0 : omegaPhase 0 = 1 := omegaPhase_zero
  simp only [hω0, one_pow, one_mul]
  have hsumm := (test28Density_diff_summable_and_limit_43a y).1.of_abs
  have hofReal : ∑' n : ℕ, ((test28Density (n + 1) y - test28Density n y : ℝ) : ℂ) =
      ((∑' n : ℕ, (test28Density (n + 1) y - test28Density n y) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hsumm).symm
  rw [hofReal, ← Complex.ofReal_one, ← Complex.ofReal_add]
  congr 1
  have h0 : test28Density 0 y = 1 := by unfold test28Density; simp [hy]
  rw [← h0]
  exact (test28Density_diff_summable_and_limit_43a y).2.2.1

private lemma test28TwistedTrace_pinning_outside_43a (ℓ : ℤ) {y : ℕ} (hy : y % 2 = 1)
    (hY : ¬ test28Y y) (hR : ∀ j : ℕ, test28Ray j ≠ y) :
    test28TwistedTrace ℓ y = -1 ∧ 1 + test28TwistedTrace ℓ y = 0 := by
  have h1 : test28TwistedTrace ℓ y = -1 := by
    unfold test28TwistedTrace
    rw [tsum_eq_single 0]
    · rw [pow_zero, one_mul, test28Density_zero_outside_43a le_rfl hY hR]
      unfold test28Density; simp [hy]
    · intro n hn
      rw [test28Density_zero_outside_43a (by omega) hY hR,
        test28Density_zero_outside_43a (by omega) hY hR]
      simp
  exact ⟨h1, by rw [h1]; ring⟩

private lemma test28TwistedTrace_pinning_dvd_three_43a (ℓ : ℤ) {y : ℕ} (hy : y % 2 = 1) (h3 : 3 ∣ y) :
    test28TwistedTrace ℓ y = -1 ∧ 1 + test28TwistedTrace ℓ y = 0 := by
  refine test28TwistedTrace_pinning_outside_43a ℓ hy ?_ ?_
  · rintro ⟨_, hmod⟩; omega
  · intro j hEq; exact (test28Ray_mod12_and_step_43a.2.2.1 j).2 (hEq ▸ h3)

private lemma test28TwistedTrace_transfer_eq_43a (ℓ : ℤ) {y : ℕ} (hy : y % 2 = 1) :
    omegaPhase ℓ * test28Opℂ (test28TwistedTrace ℓ) y =
      test28TwistedTrace ℓ y - ((test28Density 1 y - 1 : ℝ) : ℂ) ∧
    omegaPhase ℓ * test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) y =
      (1 + test28TwistedTrace ℓ y) - (1 - omegaPhase ℓ) * (test28Density 1 y : ℂ) := by
  have h1 : omegaPhase ℓ * test28Opℂ (test28TwistedTrace ℓ) y =
      test28TwistedTrace ℓ y - ((test28Density 1 y - 1 : ℝ) : ℂ) := by
    unfold test28Opℂ test28TwistedTrace
    have hstep_tsum : ∀ x ∈ test28Preimg y,
        ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) *
          (∑' n : ℕ, (omegaPhase ℓ) ^ n * ((test28Density (n + 1) x - test28Density n x : ℝ) : ℂ)) =
        ∑' n : ℕ, (omegaPhase ℓ) ^ n *
          (((3 / (2 : ℝ) ^ (test28Val x)) * (test28Density (n + 1) x - test28Density n x) : ℝ) : ℂ) := by
      intro x _
      rw [← tsum_mul_left]
      congr 1; funext n; push_cast; ring
    rw [Finset.sum_congr rfl hstep_tsum]
    have hsumm_x : ∀ x ∈ test28Preimg y,
        Summable (fun n : ℕ => (omegaPhase ℓ) ^ n *
          (((3 / (2 : ℝ) ^ (test28Val x)) * (test28Density (n + 1) x - test28Density n x) : ℝ) : ℂ)) := by
      intro x _
      have h := (test28TwistedTrace_summable_43a ℓ x).2.mul_left ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ)
      refine h.congr fun n => ?_; push_cast; ring
    rw [← Summable.tsum_finsetSum hsumm_x, ← tsum_mul_left]
    have hterm_eq : ∀ n : ℕ,
        omegaPhase ℓ * ∑ x ∈ test28Preimg y, (omegaPhase ℓ) ^ n *
          (((3 / (2 : ℝ) ^ (test28Val x)) * (test28Density (n + 1) x - test28Density n x) : ℝ) : ℂ) =
        (omegaPhase ℓ) ^ (n + 1) * ((test28Density (n + 2) y - test28Density (n + 1) y : ℝ) : ℂ) := by
      intro n
      rw [Finset.mul_sum]
      have hfactor : ∀ x ∈ test28Preimg y,
          omegaPhase ℓ * ((omegaPhase ℓ) ^ n *
            (((3 / (2 : ℝ) ^ (test28Val x)) * (test28Density (n + 1) x - test28Density n x) : ℝ) : ℂ)) =
          (omegaPhase ℓ) ^ (n + 1) *
            (((3 / (2 : ℝ) ^ (test28Val x)) * test28Density (n + 1) x -
              (3 / (2 : ℝ) ^ (test28Val x)) * test28Density n x : ℝ) : ℂ) := by
        intro x _; rw [pow_succ']; push_cast; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      congr 1
      have hsum_real : ∑ x ∈ test28Preimg y,
          (((3 / (2 : ℝ) ^ (test28Val x)) * test28Density (n + 1) x -
            (3 / (2 : ℝ) ^ (test28Val x)) * test28Density n x : ℝ) : ℂ) =
          ((∑ x ∈ test28Preimg y, ((3 / (2 : ℝ) ^ (test28Val x)) * test28Density (n + 1) x -
            (3 / (2 : ℝ) ^ (test28Val x)) * test28Density n x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
      rw [hsum_real, Finset.sum_sub_distrib]
      rfl
    simp_rw [hterm_eq]
    have hshift := (test28TwistedTrace_summable_43a ℓ y).2.tsum_eq_zero_add
    rw [pow_zero, one_mul] at hshift
    have h0 : test28Density 0 y = 1 := by unfold test28Density; simp [hy]
    rw [h0] at hshift
    linear_combination -hshift
  have h2 : omegaPhase ℓ * test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) y =
      (1 + test28TwistedTrace ℓ y) - (1 - omegaPhase ℓ) * (test28Density 1 y : ℂ) := by
    have hOp_add : test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) y =
        (test28Density 1 y : ℂ) + test28Opℂ (test28TwistedTrace ℓ) y := by
      unfold test28Opℂ
      have hsplit : ∀ x ∈ test28Preimg y,
          ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ x) =
            ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) +
            ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) * test28TwistedTrace ℓ x := fun _ _ => by ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      change ∑ x ∈ test28Preimg y, ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) =
        ((∑ x ∈ test28Preimg y, (3 / (2 : ℝ) ^ (test28Val x)) * test28Density 0 x : ℝ) : ℂ)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_odd := (test28Preimg_mem_iff_43a.mp hx).1
      unfold test28Density; simp [hx_odd]
    rw [hOp_add, mul_add, h1]
    push_cast; ring
  exact ⟨h1, h2⟩

private lemma test28TwistedLoss_re_and_locking_43a (ℓ : ℤ) {x : ℕ} (hx : x % 2 = 1) :
    1 / (3 * (x : ℝ) + 1) ≤ (test28TwistedLoss ℓ x).re ∧
    ‖test28TwistedLoss ℓ x‖ ≤ (1 + |dyadicFreq ℓ|) * (test28Defect x : ℝ) / (3 * (x : ℝ)) ∧
    omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
      dyadicPhase ℓ (test28Map x : ℝ)) =
      dyadicPhase ℓ (x : ℝ) * (1 - test28TwistedLoss ℓ x) ∧
    test28DefectTerm ℓ x =
      ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) -
      omegaPhase ℓ * ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) *
        (1 + test28TwistedTrace ℓ x) * (dyadicPhase ℓ (test28Map x : ℝ) / (test28Map x : ℂ)) := by
  have hst := test28_map_structure_and_global_ray_entry.2.1 x hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hd_ge1 : (1 : ℝ) ≤ (test28Defect x : ℝ) := by exact_mod_cast hst.2.2.1
  have hden_pos : 0 < 3 * (x : ℝ) + (test28Defect x : ℝ) := by positivity
  have hre : 1 / (3 * (x : ℝ) + 1) ≤ (test28TwistedLoss ℓ x).re := by
    unfold test28TwistedLoss
    have hcre : (cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))).re =
        Real.cos (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ)))) := by
      rw [cPhase_eq_cos_add_sin_I_43a, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hcre]
    have hcos_le1 : Real.cos (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ)))) ≤ 1 :=
      Real.cos_le_one _
    have hcoeff_nn : 0 ≤ 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) := by positivity
    have h1 : 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) ≤
        1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) *
          Real.cos (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ)))) := by nlinarith
    have h2 : 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) =
        (test28Defect x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) := by
      field_simp [hden_pos.ne']; ring
    have h3 : 1 / (3 * (x : ℝ) + 1) ≤ (test28Defect x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
    linarith
  have hnorm : ‖test28TwistedLoss ℓ x‖ ≤ (1 + |dyadicFreq ℓ|) * (test28Defect x : ℝ) / (3 * (x : ℝ)) := by
    unfold test28TwistedLoss
    set θ := dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ)))
    have hsplit : (1 : ℂ) - ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) * cPhase θ =
        ((1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) -
          ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) * (cPhase θ - 1) := by
      push_cast; ring
    rw [hsplit]
    have h1 : ‖((1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ)‖ ≤
        (test28Defect x : ℝ) / (3 * (x : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have heq : 1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) =
          (test28Defect x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) := by
        field_simp [hden_pos.ne']; ring
      rw [heq, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hlog_le : Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))) ≤ (test28Defect x : ℝ) / (3 * (x : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (test28Defect x : ℝ) / (3 * (x : ℝ)) by positivity)
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) < (test28Defect x : ℝ) / (3 * (x : ℝ)) by positivity])
    have h2 : ‖((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) * (cPhase θ - 1)‖ ≤
        |dyadicFreq ℓ| * ((test28Defect x : ℝ) / (3 * (x : ℝ))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hrat : 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) ≤ 1 :=
        (div_le_one hden_pos).mpr (by linarith)
      have hc : ‖cPhase θ - 1‖ ≤ |θ| := norm_cPhase_sub_one_le_43a θ
      have habs : |θ| = |dyadicFreq ℓ| * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))) := by
        dsimp [θ]; rw [abs_mul, abs_of_nonneg hlog_nn]
      calc (3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ))) * ‖cPhase θ - 1‖
          ≤ 1 * |θ| := mul_le_mul hrat hc (norm_nonneg _) zero_le_one
        _ = |dyadicFreq ℓ| * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))) := by rw [one_mul, habs]
        _ ≤ |dyadicFreq ℓ| * ((test28Defect x : ℝ) / (3 * (x : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
    calc ‖((1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) -
            ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) * (cPhase θ - 1)‖
        ≤ ‖((1 - 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ)‖ +
          ‖((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) * (cPhase θ - 1)‖ :=
          norm_sub_le _ _
      _ ≤ (test28Defect x : ℝ) / (3 * (x : ℝ)) + |dyadicFreq ℓ| * ((test28Defect x : ℝ) / (3 * (x : ℝ))) :=
          add_le_add h1 h2
      _ = (1 + |dyadicFreq ℓ|) * (test28Defect x : ℝ) / (3 * (x : ℝ)) := by ring
  have hlock : omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
      dyadicPhase ℓ (test28Map x : ℝ)) =
      dyadicPhase ℓ (x : ℝ) * (1 - test28TwistedLoss ℓ x) := by
    have hU_pos : (0 : ℝ) < (test28Map x : ℝ) := by
      have := hst.2.2.2.2.2.1; exact_mod_cast (show 0 < test28Map x by omega)
    have hsp : (2 : ℝ) ^ (test28Val x) * (test28Map x : ℝ) = 3 * (x : ℝ) + (test28Defect x : ℝ) := by
      exact_mod_cast hst.2.1
    have hph : dyadicPhase ℓ (test28Map x : ℝ) = dyadicPhase ℓ (3 * (x : ℝ) + (test28Defect x : ℝ)) := by
      rw [← dyadic_phase_mul_two_pow_invariant ℓ (test28Val x) hU_pos, hsp]
    have hfac : 3 * (x : ℝ) + (test28Defect x : ℝ) =
        3 * (x : ℝ) * (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))) := by
      field_simp [hx_pos.ne']
    have hph2 : omegaPhase ℓ * dyadicPhase ℓ (3 * (x : ℝ) + (test28Defect x : ℝ)) =
        dyadicPhase ℓ (x : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ)))) := by
      unfold omegaPhase dyadicPhase
      rw [hfac, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) hx_pos.ne', ← cPhase_add_43a, ← cPhase_add_43a]
      congr 1; ring
    unfold test28TwistedLoss
    rw [sub_sub_cancel, hph]
    calc omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
            dyadicPhase ℓ (3 * (x : ℝ) + (test28Defect x : ℝ)))
        = ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
            (omegaPhase ℓ * dyadicPhase ℓ (3 * (x : ℝ) + (test28Defect x : ℝ))) := by ring
      _ = ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
            (dyadicPhase ℓ (x : ℝ) *
              cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))) := by rw [hph2]
      _ = dyadicPhase ℓ (x : ℝ) *
            (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
              cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))) := by ring
  have hterm : test28DefectTerm ℓ x =
      ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) -
      omegaPhase ℓ * ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) *
        (1 + test28TwistedTrace ℓ x) * (dyadicPhase ℓ (test28Map x : ℝ) / (test28Map x : ℂ)) := by
    unfold test28DefectTerm
    simp only [hx, ↓reduceIte]
    have hsp : (2 : ℝ) ^ (test28Val x) * (test28Map x : ℝ) = 3 * (x : ℝ) + (test28Defect x : ℝ) := by
      exact_mod_cast hst.2.1
    have hU_ne : (test28Map x : ℂ) ≠ 0 := by
      have := hst.2.2.2.2.2.1; exact_mod_cast (show test28Map x ≠ 0 by omega)
    have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have h2_ne : ((2 : ℝ) ^ (test28Val x) : ℂ) ≠ 0 := by exact_mod_cast (show (2 : ℝ) ^ (test28Val x) ≠ 0 by positivity)
    have hden_ne : ((3 * (x : ℝ) + (test28Defect x : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hfrac : ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) / (x : ℂ) =
        ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) / (test28Map x : ℂ) := by
      have hspc : ((2 : ℝ) ^ (test28Val x) : ℂ) * (test28Map x : ℂ) =
          ((3 * (x : ℝ) + (test28Defect x : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsp
      push_cast at hspc ⊢
      rw [← hspc]; field_simp [hx_ne, hU_ne, h2_ne]
    have hloss_split : dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x =
        dyadicPhase ℓ (x : ℝ) -
        omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28Map x : ℝ)) := by
      linear_combination hlock
    calc ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x
        = ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * (dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x) := by ring
      _ = ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) -
          omegaPhase ℓ * (1 + test28TwistedTrace ℓ x) *
            (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) / (x : ℂ)) *
            dyadicPhase ℓ (test28Map x : ℝ) := by rw [hloss_split]; ring
      _ = ((1 + test28TwistedTrace ℓ x) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) -
          omegaPhase ℓ * ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) *
            (1 + test28TwistedTrace ℓ x) * (dyadicPhase ℓ (test28Map x : ℝ) / (test28Map x : ℂ)) := by
          rw [hfrac]; ring
  exact ⟨hre, hnorm, hlock, hterm⟩

/-! ### Subsection 3.3b — Exact Ray & Lattice Telescoping, Mean-6 Cancellation & Conservation Law -/

private lemma geom_mul_nat_sum_le_43a {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) ∧
    (∑' n : ℕ, (n : ℝ) * r ^ n) ≤ 1 / (1 - r) ^ 2 := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * r ^ n ≤ 1 / (1 - r) ^ 2 := by
    intro N
    have hmul : (1 - r) * ∑ n ∈ Finset.range N, (n : ℝ) * r ^ n =
        (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ N := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
        push_cast; rw [pow_succ]; ring
    have hgeom_le : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ (1 - r)⁻¹ := by
      calc ∑ n ∈ Finset.range N, r ^ (n + 1)
          ≤ ∑ n ∈ Finset.range N, r ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
        _ ≤ (1 - r)⁻¹ := sum_le_hasSum (Finset.range N) (fun n _ => pow_nonneg hr0 n)
            (hasSum_geometric_of_lt_one hr0 hr1)
    have hNr_nn : 0 ≤ (N : ℝ) * r ^ N := by positivity
    have h1 : (1 - r) * ∑ n ∈ Finset.range N, (n : ℝ) * r ^ n ≤ (1 - r)⁻¹ := by linarith
    have h2 : ∑ n ∈ Finset.range N, (n : ℝ) * r ^ n ≤ (1 - r)⁻¹ / (1 - r) :=
      (le_div_iff₀' h1r_pos).mpr h1
    have h3 : (1 - r)⁻¹ / (1 - r) = 1 / (1 - r) ^ 2 := by
      field_simp [h1r_pos.ne']
    linarith
  have hsumm : Summable (fun n : ℕ => (n : ℝ) * r ^ n) :=
    summable_of_sum_range_le (fun n => by positivity) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩

private lemma norm_pow_sub_one_le_43a {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖1 - z‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : z ^ (k + 1) - 1 = z * (z ^ k - 1) - (1 - z) := by rw [pow_succ']; ring
    rw [hsplit]
    calc ‖z * (z ^ k - 1) - (1 - z)‖
        ≤ ‖z * (z ^ k - 1)‖ + ‖1 - z‖ := norm_sub_le _ _
      _ = ‖z ^ k - 1‖ + ‖1 - z‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ (k : ℝ) * ‖1 - z‖ + ‖1 - z‖ := add_le_add ih le_rfl
      _ = ((k + 1 : ℕ) : ℝ) * ‖1 - z‖ := by push_cast; ring

private lemma test28TwistedTrace_Y_bounds_43a (ℓ : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ‖1 + test28TwistedTrace ℓ (test28YPt m)‖ ≤
      77000 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) ∧
    ‖(1 + test28TwistedTrace ℓ (test28YPt m)) - (test28Limit (test28YPt m) : ℂ)‖ ≤
      10000000 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hγ_pos : 0 < γ := test28_gamma_lt_one_43a.1
  have hγ_lt1 : γ < 1 := test28_gamma_lt_one_43a.2
  have h1γ : (1 : ℝ) / 128 ≤ 1 - γ := test28_one_sub_gamma_ge_43a
  have hY_geH : (test28H : ℝ) ≤ (test28YPt m : ℝ) := by unfold test28YPt; push_cast; linarith
  have hrp_ge1 : 1 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) :=
    Real.one_le_rpow ((one_le_div test28H_pos_43a).mpr hY_geH) (by norm_num)
  have hdiff_all : ∀ n : ℕ, |test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m)| ≤
      600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ n := by
    intro n
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have h1 := test28Density_Y_one_43a hm
      have h0 : test28Density 0 (test28YPt m) = 1 := by
        rw [test28Density]
        have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
        simp [hodd]
      have hhole_le8 : (test28RayHoleCount m m : ℝ) ≤ 8 := by
        have hnn : 0 ≤ test28Density 1 (test28YPt m) := test28Density_nonneg_43a 1 _
        linarith
      have hhole_nn : (0 : ℝ) ≤ (test28RayHoleCount m m : ℝ) := Nat.cast_nonneg _
      have habs : |test28Density 1 (test28YPt m) - test28Density 0 (test28YPt m)| ≤ 6 := by
        rw [h1, h0, abs_le]; constructor <;> linarith
      linarith
    | succ k =>
      exact test28Density_Y_diff_bound_43a (Or.inl ⟨hm, by omega⟩)
  have hgeom := hasSum_geometric_of_lt_one hγ_pos.le hγ_lt1
  have hinv_le : (1 - γ)⁻¹ ≤ 128 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  constructor
  · have htr_le : ‖test28TwistedTrace ℓ (test28YPt m)‖ ≤
        600 * 128 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
      unfold test28TwistedTrace
      have hsumm_n := (test28TwistedTrace_summable_43a ℓ (test28YPt m)).1
      calc ‖∑' n : ℕ, (omegaPhase ℓ) ^ n *
              ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖
          ≤ ∑' n : ℕ, ‖(omegaPhase ℓ) ^ n *
              ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsumm_n
        _ ≤ ∑' n : ℕ, (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) * γ ^ n := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsumm_n (hgeom.summable.mul_left _)
            rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
            exact hdiff_all n
        _ = (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) * (1 - γ)⁻¹ :=
            (hgeom.mul_left _).tsum_eq
        _ ≤ (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) * 128 :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 600 * 128 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by ring
    calc ‖1 + test28TwistedTrace ℓ (test28YPt m)‖
        ≤ ‖(1 : ℂ)‖ + ‖test28TwistedTrace ℓ (test28YPt m)‖ := norm_add_le _ _
      _ = 1 + ‖test28TwistedTrace ℓ (test28YPt m)‖ := by rw [norm_one]
      _ ≤ 77000 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by linarith
  · have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
    have h0 := test28TwistedTrace_zero_freq_43a hodd
    have hsub_eq : (1 + test28TwistedTrace ℓ (test28YPt m)) - (test28Limit (test28YPt m) : ℂ) =
        ∑' n : ℕ, ((omegaPhase ℓ) ^ n - 1) *
          ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ) := by
      rw [← h0]
      have hsub : (1 + test28TwistedTrace ℓ (test28YPt m)) - (1 + test28TwistedTrace 0 (test28YPt m)) =
          test28TwistedTrace ℓ (test28YPt m) - test28TwistedTrace 0 (test28YPt m) := by ring
      rw [hsub]
      unfold test28TwistedTrace
      rw [← (test28TwistedTrace_summable_43a ℓ _).2.tsum_sub (test28TwistedTrace_summable_43a 0 _).2]
      refine tsum_congr fun n => ?_
      rw [omegaPhase_zero, one_pow]; ring
    rw [hsub_eq]
    have ⟨hn_summ, hn_le⟩ := geom_mul_nat_sum_le_43a hγ_pos.le hγ_lt1
    have hdom_summ : Summable (fun n : ℕ =>
        (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) *
          ((n : ℝ) * γ ^ n)) := hn_summ.mul_left _
    have hterm_le : ∀ n : ℕ,
        ‖((omegaPhase ℓ) ^ n - 1) *
            ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖ ≤
        (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) *
          ((n : ℝ) * γ ^ n) := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(omegaPhase ℓ) ^ n - 1‖ *
              |test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m)|
          ≤ ((n : ℝ) * ‖1 - omegaPhase ℓ‖) *
              (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ n) :=
            mul_le_mul (norm_pow_sub_one_le_43a (omegaPhase_norm ℓ) n) (hdiff_all n)
              (abs_nonneg _) (by positivity)
        _ = (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) *
              ((n : ℝ) * γ ^ n) := by ring
    have hnsumm : Summable (fun n : ℕ => ‖((omegaPhase ℓ) ^ n - 1) *
        ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖) :=
      hdom_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    have hsq_le : 1 / (1 - γ) ^ 2 ≤ 16384 := by
      have hsq : (1 : ℝ) / 16384 ≤ (1 - γ) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]; linarith
    calc ‖∑' n : ℕ, ((omegaPhase ℓ) ^ n - 1) *
            ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖
        ≤ ∑' n : ℕ, ‖((omegaPhase ℓ) ^ n - 1) *
            ((test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) : ℝ) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnsumm
      _ ≤ ∑' n : ℕ, (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) *
            ((n : ℝ) * γ ^ n) := Summable.tsum_le_tsum hterm_le hnsumm hdom_summ
      _ = (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) *
            (∑' n : ℕ, (n : ℝ) * γ ^ n) := tsum_mul_left
      _ ≤ (600 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖) * 16384 :=
          mul_le_mul_of_nonneg_left (le_trans hn_le hsq_le) (by positivity)
      _ ≤ 10000000 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
          have hnn : 0 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
            positivity
          linarith

private lemma test28TwistedTrace_H_diff_43a :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ ℓ : ℤ, ‖(1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)‖ ≤ C_H * ‖1 - omegaPhase ℓ‖ := by
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hγ_pos : 0 < γ := test28_gamma_lt_one_43a.1
  have hγ_lt1 : γ < 1 := test28_gamma_lt_one_43a.2
  obtain ⟨C, hC_pos, htail⟩ := (test28Density_diff_summable_and_limit_43a test28H).2.2.2
  have hdiff : ∀ n : ℕ, |test28Density (n + 1) test28H - test28Density n test28H| ≤ 2 * C * γ ^ n := by
    intro n
    have h1 := htail (n + 1)
    have h2 := htail n
    have hγn : γ ^ (n + 1) ≤ γ ^ n := pow_le_pow_of_le_one hγ_pos.le hγ_lt1.le (by omega)
    have htri : |test28Density (n + 1) test28H - test28Density n test28H| ≤
        |test28Density (n + 1) test28H - test28Limit test28H| +
        |test28Density n test28H - test28Limit test28H| := by
      have := abs_sub_le (test28Density (n + 1) test28H) (test28Limit test28H) (test28Density n test28H)
      rwa [abs_sub_comm (test28Limit test28H)] at this
    nlinarith
  have ⟨hn_summ, hn_le⟩ := geom_mul_nat_sum_le_43a hγ_pos.le hγ_lt1
  have h1γ_pos : 0 < 1 - γ := by linarith
  refine ⟨2 * C / (1 - γ) ^ 2, by positivity, fun ℓ => ?_⟩
  have hodd : test28H % 2 = 1 := by rw [test28H_eq_43a]; omega
  have h0 := test28TwistedTrace_zero_freq_43a hodd
  have hsub_eq : (1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ) =
      ∑' n : ℕ, ((omegaPhase ℓ) ^ n - 1) *
        ((test28Density (n + 1) test28H - test28Density n test28H : ℝ) : ℂ) := by
    unfold test28HStar
    rw [← h0]
    have hsub : (1 + test28TwistedTrace ℓ test28H) - (1 + test28TwistedTrace 0 test28H) =
        test28TwistedTrace ℓ test28H - test28TwistedTrace 0 test28H := by ring
    rw [hsub]
    unfold test28TwistedTrace
    rw [← (test28TwistedTrace_summable_43a ℓ _).2.tsum_sub (test28TwistedTrace_summable_43a 0 _).2]
    refine tsum_congr fun n => ?_
    rw [omegaPhase_zero, one_pow]; ring
  rw [hsub_eq]
  have hdom : Summable (fun n : ℕ => (2 * C * ‖1 - omegaPhase ℓ‖) * ((n : ℝ) * γ ^ n)) :=
    hn_summ.mul_left _
  have hterm_le : ∀ n : ℕ,
      ‖((omegaPhase ℓ) ^ n - 1) *
          ((test28Density (n + 1) test28H - test28Density n test28H : ℝ) : ℂ)‖ ≤
      (2 * C * ‖1 - omegaPhase ℓ‖) * ((n : ℝ) * γ ^ n) := by
    intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖(omegaPhase ℓ) ^ n - 1‖ * |test28Density (n + 1) test28H - test28Density n test28H|
        ≤ ((n : ℝ) * ‖1 - omegaPhase ℓ‖) * (2 * C * γ ^ n) :=
          mul_le_mul (norm_pow_sub_one_le_43a (omegaPhase_norm ℓ) n) (hdiff n)
            (abs_nonneg _) (by positivity)
      _ = (2 * C * ‖1 - omegaPhase ℓ‖) * ((n : ℝ) * γ ^ n) := by ring
  have hnsumm : Summable (fun n : ℕ => ‖((omegaPhase ℓ) ^ n - 1) *
      ((test28Density (n + 1) test28H - test28Density n test28H : ℝ) : ℂ)‖) :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖∑' n : ℕ, ((omegaPhase ℓ) ^ n - 1) *
          ((test28Density (n + 1) test28H - test28Density n test28H : ℝ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖((omegaPhase ℓ) ^ n - 1) *
          ((test28Density (n + 1) test28H - test28Density n test28H : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnsumm
    _ ≤ ∑' n : ℕ, (2 * C * ‖1 - omegaPhase ℓ‖) * ((n : ℝ) * γ ^ n) :=
        Summable.tsum_le_tsum hterm_le hnsumm hdom
    _ = (2 * C * ‖1 - omegaPhase ℓ‖) * ∑' n : ℕ, (n : ℝ) * γ ^ n := tsum_mul_left
    _ ≤ (2 * C * ‖1 - omegaPhase ℓ‖) * (1 / (1 - γ) ^ 2) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
    _ = (2 * C / (1 - γ) ^ 2) * ‖1 - omegaPhase ℓ‖ := by ring

/-- Exact Test 28 twisted ray amplitude `A^*(ℓ)` satisfying `A^*(0) = h^*` and
`A^*(ℓ) - h^* = O(‖1 - ω_ℓ‖)`. -/
noncomputable def test28Amp (ℓ : ℤ) : ℂ :=
  (1 + test28TwistedTrace ℓ test28H) +
    (1 - omegaPhase ℓ) * ∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))

/-- Exact Test 28 twisted cutoff constant `C_3^*(ℓ) = S_ℓ^* + (A^*(ℓ) / Q^*) * (Q^*)^{i τ_ℓ}`. -/
noncomputable def test28CutoffConst (ℓ : ℤ) : ℂ :=
  test28TotalDefect ℓ + (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ

private lemma test28Ray_phase_lock_43a (ℓ : ℤ) (j : ℕ) :
    dyadicPhase ℓ (test28Ray j : ℝ) * (omegaPhase ℓ) ^ j =
      dyadicPhase ℓ ((test28Ray j : ℝ) / test28W j) := by
  have hom : (omegaPhase ℓ) ^ j = cPhase (-(j : ℝ) * (dyadicFreq ℓ * Real.log 3)) := by
    induction j with
    | zero => simp [cPhase_zero_43a]
    | succ k ih =>
      rw [pow_succ, ih]
      unfold omegaPhase
      rw [← cPhase_add_43a]; congr 1; push_cast; ring
  have hWp := test28W_pos_43a j
  have hq_pos : (0 : ℝ) < (test28Ray j : ℝ) / test28W j :=
    lt_of_lt_of_le test28H_pos_43a (test28RayQ_summable_and_bounds_43a.2.1 j).1
  have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := by
    have := mul_pos hq_pos hWp; rwa [div_mul_cancel₀ _ hWp.ne'] at this
  have hmul : (2 : ℝ) ^ (test28P j) * (test28Ray j : ℝ) =
      (3 : ℝ) ^ j * ((test28Ray j : ℝ) / test28W j) := by
    unfold test28W; field_simp [(show (2 : ℝ) ^ (test28P j) ≠ 0 by positivity),
      (show (3 : ℝ) ^ j ≠ 0 by positivity)]
  have h1 : dyadicPhase ℓ (test28Ray j : ℝ) =
      dyadicPhase ℓ ((3 : ℝ) ^ j * ((test28Ray j : ℝ) / test28W j)) := by
    rw [← dyadic_phase_mul_two_pow_invariant ℓ (test28P j) hr_pos, hmul]
  rw [h1, hom]
  unfold dyadicPhase
  rw [Real.log_mul (by positivity) hq_pos.ne', Real.log_pow, ← cPhase_add_43a]
  congr 1; ring

private lemma test28Ray_twistedTrace_exact_43a :
    (∀ ℓ : ℤ, ∀ j : ℕ,
      1 + test28TwistedTrace ℓ (test28Ray j) =
        (test28W j : ℂ) * (omegaPhase ℓ) ^ j *
          ((1 + test28TwistedTrace ℓ test28H) +
            (1 - omegaPhase ℓ) *
              ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1)))) ∧
    test28Amp 0 = (test28HStar : ℂ) ∧
    (∃ C_A : ℝ, 0 < C_A ∧ ∀ ℓ : ℤ, ‖test28Amp ℓ - (test28HStar : ℂ)‖ ≤ C_A * ‖1 - omegaPhase ℓ‖) ∧
    (∃ C_R : ℝ, 0 < C_R ∧ ∀ ℓ : ℤ, ∀ j : ℕ, ‖1 + test28TwistedTrace ℓ (test28Ray j)‖ ≤ C_R * test28W j) ∧
    (∀ ℓ : ℤ, Tendsto
      (fun j : ℕ => ((1 + test28TwistedTrace ℓ (test28Ray j)) / (test28Ray j : ℂ)) *
        dyadicPhase ℓ (test28Ray j : ℝ))
      atTop (nhds ((test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ))) := by
  have hexact : ∀ ℓ : ℤ, ∀ j : ℕ,
      1 + test28TwistedTrace ℓ (test28Ray j) =
        (test28W j : ℂ) * (omegaPhase ℓ) ^ j *
          ((1 + test28TwistedTrace ℓ test28H) +
            (1 - omegaPhase ℓ) *
              ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))) := by
    intro ℓ j
    induction j with
    | zero =>
      have hW0 : test28W 0 = 1 := by unfold test28W; rw [test28P_zero_43a]; simp
      rw [hW0]; simp [test28Ray]
    | succ m ih =>
      have hodd := (test28Ray_mod12_and_step_43a.2.2.1 (m + 1)).1
      have htr := (test28TwistedTrace_transfer_eq_43a ℓ hodd).2
      have hop : test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) (test28Ray (m + 1)) =
          ((3 / (2 : ℝ) ^ (test28A m) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ (test28Ray m)) := by
        unfold test28Opℂ
        rw [test28Preimg_ray_succ_43a m, Finset.sum_singleton, (test28Map_on_ray_43a m).2.1]
      have hd1 : test28Density 1 (test28Ray (m + 1)) = 3 / (2 : ℝ) ^ (test28A m) := by
        rw [test28Density_ray_step_43a 0 m, test28Density]
        have hodd_m := (test28Ray_mod12_and_step_43a.2.2.1 m).1
        simp [hodd_m]
      rw [hop, hd1] at htr
      have hG1 : 1 + test28TwistedTrace ℓ (test28Ray (m + 1)) =
          omegaPhase ℓ * ((3 / (2 : ℝ) ^ (test28A m) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ (test28Ray m)) +
          (1 - omegaPhase ℓ) * ((3 / (2 : ℝ) ^ (test28A m) : ℝ) : ℂ) := by
        linear_combination -htr
      rw [hG1, ih, Finset.sum_range_succ, test28W_step_43a m]
      have hWm_ne : (test28W m : ℂ) ≠ 0 := by exact_mod_cast (test28W_pos_43a m).ne'
      have hom1_ne : omegaPhase ℓ ≠ 0 := by
        intro h0; have := omegaPhase_norm ℓ; rw [h0, norm_zero] at this; norm_num at this
      have hom_ne : (omegaPhase ℓ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hom1_ne
      rw [pow_succ']
      push_cast
      field_simp [hWm_ne, hom_ne, hom1_ne]
      ring
  have hamp0 : test28Amp 0 = (test28HStar : ℂ) := by
    unfold test28Amp test28HStar
    have hodd : test28H % 2 = 1 := by rw [test28H_eq_43a]; omega
    rw [omegaPhase_zero, sub_self, zero_mul, add_zero, test28TwistedTrace_zero_freq_43a hodd]
  have ⟨hW_summ, hW_le⟩ := sum_inv_test28W_le_43a
  have htsum_summ : ∀ ℓ : ℤ,
      Summable (fun j : ℕ => ‖(1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))‖) := by
    intro ℓ
    refine hW_summ.congr fun j => ?_
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (test28W_pos_43a j), norm_pow, omegaPhase_norm, one_pow, mul_one]
  have htsum_bd : ∀ ℓ : ℤ,
      ‖∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))‖ ≤ 256 := by
    intro ℓ
    calc ‖∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))‖
        ≤ ∑' j : ℕ, ‖(1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))‖ :=
          norm_tsum_le_tsum_norm (htsum_summ ℓ)
      _ = ∑' j : ℕ, 1 / test28W j := by
          refine tsum_congr fun j => ?_
          rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (test28W_pos_43a j), norm_pow, omegaPhase_norm, one_pow, mul_one]
      _ ≤ 256 := hW_le
  obtain ⟨C_H, hCH_pos, hH_diff⟩ := test28TwistedTrace_H_diff_43a
  have hamp_diff : ∀ ℓ : ℤ, ‖test28Amp ℓ - (test28HStar : ℂ)‖ ≤ (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by
    intro ℓ
    unfold test28Amp
    have hsp : (1 + test28TwistedTrace ℓ test28H) +
          (1 - omegaPhase ℓ) * (∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))) -
          (test28HStar : ℂ) =
        ((1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)) +
          (1 - omegaPhase ℓ) * (∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1))) := by
      ring
    rw [hsp]
    calc ‖((1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)) +
            (1 - omegaPhase ℓ) * (∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1)))‖
        ≤ ‖(1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)‖ +
          ‖(1 - omegaPhase ℓ) * (∑' j : ℕ, (1 : ℂ) / ((test28W j : ℂ) * (omegaPhase ℓ) ^ (j + 1)))‖ :=
          norm_add_le _ _
      _ ≤ C_H * ‖1 - omegaPhase ℓ‖ + ‖1 - omegaPhase ℓ‖ * 256 := by
          rw [norm_mul]
          exact add_le_add (hH_diff ℓ) (mul_le_mul_of_nonneg_left (htsum_bd ℓ) (norm_nonneg _))
      _ = (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by ring
  have hCR_bd : ∃ C_R : ℝ, 0 < C_R ∧ ∀ ℓ : ℤ, ∀ j : ℕ,
      ‖1 + test28TwistedTrace ℓ (test28Ray j)‖ ≤ C_R * test28W j := by
    refine ⟨|test28HStar| + 2 * C_H + 512 + 1, by positivity, fun ℓ j => ?_⟩
    rw [hexact ℓ j, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (test28W_pos_43a j), norm_pow, omegaPhase_norm, one_pow, mul_one]
    have h1om : ‖1 - omegaPhase ℓ‖ ≤ 2 := by
      calc ‖1 - omegaPhase ℓ‖ ≤ ‖(1 : ℂ)‖ + ‖omegaPhase ℓ‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, omegaPhase_norm]; norm_num
    have hGH : ‖1 + test28TwistedTrace ℓ test28H‖ ≤ |test28HStar| + 2 * C_H := by
      have h1 := norm_add_le ((1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)) (test28HStar : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := hH_diff ℓ
      nlinarith
    have hsum_j : ‖∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ ≤ 256 := by
      calc ‖∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖
          ≤ ∑ k ∈ Finset.range j, ‖(1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range j, 1 / test28W k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (test28W_pos_43a k), norm_pow, omegaPhase_norm, one_pow, mul_one]
        _ ≤ ∑' k : ℕ, 1 / test28W k :=
            sum_le_hasSum (Finset.range j) (fun k _ => by have := test28W_pos_43a k; positivity) hW_summ.hasSum
        _ ≤ 256 := hW_le
    have hfac : ‖(1 + test28TwistedTrace ℓ test28H) +
          (1 - omegaPhase ℓ) *
            ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ ≤
        |test28HStar| + 2 * C_H + 512 + 1 := by
      calc ‖(1 + test28TwistedTrace ℓ test28H) +
              (1 - omegaPhase ℓ) *
                ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖
          ≤ ‖1 + test28TwistedTrace ℓ test28H‖ +
            ‖1 - omegaPhase ℓ‖ *
              ‖∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ (|test28HStar| + 2 * C_H) + 2 * 256 := add_le_add hGH (mul_le_mul h1om hsum_j (norm_nonneg _) (by norm_num))
        _ ≤ |test28HStar| + 2 * C_H + 512 + 1 := by linarith
    have := mul_le_mul_of_nonneg_left hfac (test28W_pos_43a j).le
    linarith
  have hlim : ∀ ℓ : ℤ, Tendsto
      (fun j : ℕ => ((1 + test28TwistedTrace ℓ (test28Ray j)) / (test28Ray j : ℂ)) *
        dyadicPhase ℓ (test28Ray j : ℝ))
      atTop (nhds ((test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ)) := by
    intro ℓ
    have hAj : Tendsto (fun j : ℕ => (1 + test28TwistedTrace ℓ test28H) +
        (1 - omegaPhase ℓ) *
          ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1)))
        atTop (nhds (test28Amp ℓ)) :=
      tendsto_const_nhds.add ((htsum_summ ℓ).of_norm.hasSum.tendsto_sum_nat.const_mul _)
    have hqj : Tendsto (fun j : ℕ => (test28Ray j : ℝ) / test28W j) atTop (nhds test28RayQ) :=
      test28RayQ_summable_and_bounds_43a.2.2.2
    have hQ_pos : 0 < test28RayQ := lt_trans test28H_pos_43a test28_ray_properties_and_non_repetition.2.2.2.2.2.1
    have hqc : Tendsto (fun j : ℕ => (((test28Ray j : ℝ) / test28W j : ℝ) : ℂ)) atTop (nhds (test28RayQ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto test28RayQ).comp hqj
    have hph : Tendsto (fun j : ℕ => dyadicPhase ℓ ((test28Ray j : ℝ) / test28W j)) atTop
        (nhds (dyadicPhase ℓ test28RayQ)) := by
      unfold dyadicPhase cPhase
      have hlog : Tendsto (fun j : ℕ => Real.log ((test28Ray j : ℝ) / test28W j)) atTop (nhds (Real.log test28RayQ)) :=
        (Real.continuousAt_log hQ_pos.ne').tendsto.comp hqj
      have harg : Tendsto (fun j : ℕ =>
            Complex.I * ((dyadicFreq ℓ * Real.log ((test28Ray j : ℝ) / test28W j) : ℝ) : ℂ))
          atTop (nhds (Complex.I * ((dyadicFreq ℓ * Real.log test28RayQ : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto _).comp (hlog.const_mul _)).const_mul _
      exact (Complex.continuous_exp.tendsto _).comp harg
    have hprod := (hAj.div hqc (by exact_mod_cast hQ_pos.ne')).mul hph
    refine hprod.congr fun j => ?_
    rw [hexact ℓ j]
    have hWp_ne : (test28W j : ℂ) ≠ 0 := by exact_mod_cast (test28W_pos_43a j).ne'
    have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := by
      have h1 := (test28RayQ_summable_and_bounds_43a.2.1 j).1
      have h2 := mul_pos (lt_of_lt_of_le test28H_pos_43a h1) (test28W_pos_43a j)
      rwa [div_mul_cancel₀ _ (test28W_pos_43a j).ne'] at h2
    have hr_ne : (test28Ray j : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hlock := test28Ray_phase_lock_43a ℓ j
    dsimp only [Pi.div_apply]
    rw [← hlock, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hWp_ne, hr_ne]
  exact ⟨hexact, hamp0, ⟨C_H + 256, by positivity, hamp_diff⟩, hCR_bd, hlim⟩

private lemma test28DefectTerm_summable_and_split_43a (ℓ : ℤ) :
    Summable (fun x : ℕ => ‖test28DefectTerm ℓ x‖) ∧
    Summable (fun j : ℕ => ‖test28DefectTerm ℓ (test28Ray j)‖) ∧
    Summable (fun m : ℕ => ‖test28DefectTerm ℓ (test28YPt (m + 1))‖) ∧
    test28TotalDefect ℓ =
      (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) +
      (∑' m : ℕ, test28DefectTerm ℓ (test28YPt (m + 1))) := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := test28Ray_twistedTrace_exact_43a.2.2.2.1
  have ⟨hW_summ, _⟩ := sum_inv_test28W_le_43a
  have hray_summ : Summable (fun j : ℕ => ‖test28DefectTerm ℓ (test28Ray j)‖) := by
    refine (hW_summ.mul_left (C_R * (1 + |dyadicFreq ℓ|) * 47 / (3 * (test28H : ℝ) ^ 2))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun j => ?_
    have hodd := (test28Ray_mod12_and_step_43a.2.2.1 j).1
    have hstep := test28_ray_properties_and_non_repetition.2.2.1 j
    have hloss := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.1
    have hD_eq := (test28Map_on_ray_43a j).2.2
    have hD_le : (test28Defect (test28Ray j) : ℝ) ≤ 47 := by rw [hD_eq]; exact_mod_cast hstep.2.2.1
    have hr_ge : (test28H : ℝ) * test28W j ≤ (test28Ray j : ℝ) := by
      have h1 := (test28RayQ_summable_and_bounds_43a.2.1 j).1
      have h2 := mul_le_mul_of_nonneg_right h1 (test28W_pos_43a j).le
      rwa [div_mul_cancel₀ _ (test28W_pos_43a j).ne'] at h2
    have hWp := test28W_pos_43a j
    have hH_pos := test28H_pos_43a
    have hr_pos : (0 : ℝ) < (test28Ray j : ℝ) := lt_of_lt_of_le (mul_pos hH_pos hWp) hr_ge
    unfold test28DefectTerm
    simp only [hodd, ↓reduceIte, norm_mul, norm_div, dyadicPhase_norm, mul_one,
      Complex.norm_natCast]
    calc ‖1 + test28TwistedTrace ℓ (test28Ray j)‖ / (test28Ray j : ℝ) * ‖test28TwistedLoss ℓ (test28Ray j)‖
        ≤ (C_R * test28W j / ((test28H : ℝ) * test28W j)) *
            ((1 + |dyadicFreq ℓ|) * 47 / (3 * ((test28H : ℝ) * test28W j))) := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
          · exact div_le_div₀ (by positivity) (hCR ℓ j) (by positivity) hr_ge
          · refine le_trans hloss ?_
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD_le (by positivity))
              (by positivity) (by linarith)
      _ = (C_R * (1 + |dyadicFreq ℓ|) * 47 / (3 * (test28H : ℝ) ^ 2)) * (1 / test28W j) := by
          field_simp [hWp.ne', hH_pos.ne']
  have hY_summ : Summable (fun m : ℕ => ‖test28DefectTerm ℓ (test28YPt (m + 1))‖) := by
    -- Compare against `C * ((m + 1 : ℝ) ^ (-(63 / 32 : ℝ)))` via `Real.summable_nat_rpow_inv`!
    have hp_summ : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ ((63 : ℝ) / 32))⁻¹) := by
      have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ ((63 : ℝ) / 32))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      exact h1.comp_injective (add_left_injective 1)
    let C_Y : ℝ := 77000 * (1 + |dyadicFreq ℓ|) * (4 * (test28H : ℝ)) /
      (3 * (test28H : ℝ) ^ ((1 : ℝ) / 32) * (12 : ℝ) ^ ((63 : ℝ) / 32))
    refine (hp_summ.mul_left C_Y).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    have hm1 : 1 ≤ m + 1 := by omega
    have hodd : test28YPt (m + 1) % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
    have hG := (test28TwistedTrace_Y_bounds_43a ℓ hm1).1
    have hloss := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.1
    have hD_le : (test28Defect (test28YPt (m + 1)) : ℝ) ≤ 4 * (test28H : ℝ) := by
      exact_mod_cast (test28_map_structure_and_global_ray_entry.2.1 _ hodd).2.2.2.1
    have hy_ge : (12 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (test28YPt (m + 1) : ℝ) := by
      unfold test28YPt; push_cast; linarith [test28H_pos_43a]
    have hy_pos : (0 : ℝ) < (test28YPt (m + 1) : ℝ) := lt_of_lt_of_le (by positivity) hy_ge
    unfold test28DefectTerm
    simp only [hodd, ↓reduceIte, norm_mul, norm_div, dyadicPhase_norm, mul_one,
      Complex.norm_natCast]
    have hpow_comb : ((test28YPt (m + 1) : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) /
        ((test28YPt (m + 1) : ℝ) ^ (2 : ℕ)) =
        ((test28H : ℝ) ^ ((1 : ℝ) / 32))⁻¹ * ((test28YPt (m + 1) : ℝ) ^ ((63 : ℝ) / 32))⁻¹ := by
      rw [Real.div_rpow hy_pos.le test28H_pos_43a.le, ← Real.rpow_natCast (test28YPt (m + 1) : ℝ) 2]
      have h2 : (test28YPt (m + 1) : ℝ) ^ ((2 : ℕ) : ℝ) =
          (test28YPt (m + 1) : ℝ) ^ ((1 : ℝ) / 32) * (test28YPt (m + 1) : ℝ) ^ ((63 : ℝ) / 32) := by
        rw [← Real.rpow_add hy_pos]; congr 1; norm_num
      rw [h2]
      field_simp [(Real.rpow_pos_of_pos test28H_pos_43a _).ne',
        (Real.rpow_pos_of_pos hy_pos _).ne']
    have hy_inv_le : ((test28YPt (m + 1) : ℝ) ^ ((63 : ℝ) / 32))⁻¹ ≤
        ((12 : ℝ) ^ ((63 : ℝ) / 32))⁻¹ * (((m + 1 : ℕ) : ℝ) ^ ((63 : ℝ) / 32))⁻¹ := by
      rw [← mul_inv, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hy_ge (by norm_num))
    calc ‖1 + test28TwistedTrace ℓ (test28YPt (m + 1))‖ / (test28YPt (m + 1) : ℝ) *
            ‖test28TwistedLoss ℓ (test28YPt (m + 1))‖
        ≤ (77000 * ((test28YPt (m + 1) : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) / (test28YPt (m + 1) : ℝ)) *
            ((1 + |dyadicFreq ℓ|) * (4 * (test28H : ℝ)) / (3 * (test28YPt (m + 1) : ℝ))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hG hy_pos.le) ?_ (norm_nonneg _) (by positivity)
          exact le_trans hloss (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_le (by positivity)) (by positivity))
      _ = (77000 * (1 + |dyadicFreq ℓ|) * (4 * (test28H : ℝ)) / 3) *
            (((test28YPt (m + 1) : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) / ((test28YPt (m + 1) : ℝ) ^ (2 : ℕ))) := by
          ring
      _ = (77000 * (1 + |dyadicFreq ℓ|) * (4 * (test28H : ℝ)) / (3 * (test28H : ℝ) ^ ((1 : ℝ) / 32))) *
            ((test28YPt (m + 1) : ℝ) ^ ((63 : ℝ) / 32))⁻¹ := by rw [hpow_comb]; ring
      _ ≤ (77000 * (1 + |dyadicFreq ℓ|) * (4 * (test28H : ℝ)) / (3 * (test28H : ℝ) ^ ((1 : ℝ) / 32))) *
            (((12 : ℝ) ^ ((63 : ℝ) / 32))⁻¹ * (((m + 1 : ℕ) : ℝ) ^ ((63 : ℝ) / 32))⁻¹) :=
          mul_le_mul_of_nonneg_left hy_inv_le (by positivity)
      _ = C_Y * (((m + 1 : ℕ) : ℝ) ^ ((63 : ℝ) / 32))⁻¹ := by dsimp only [C_Y]; ring
  -- Split `test28DefectTerm ℓ x = f_ray x + f_Y x` on `ℕ` using disjoint ranges of `test28Ray` and `test28YPt (· + 1)`!
  let f_ray : ℕ → ℂ := fun x => if ∃ j : ℕ, test28Ray j = x then test28DefectTerm ℓ x else 0
  let f_Y : ℕ → ℂ := fun x => if ∃ m : ℕ, test28YPt (m + 1) = x then test28DefectTerm ℓ x else 0
  have hY_inj : Function.Injective (fun m : ℕ => test28YPt (m + 1)) := by
    intro a b hab; dsimp only at hab; unfold test28YPt at hab; omega
  have hdisj_RY : ∀ j m : ℕ, test28Ray j ≠ test28YPt (m + 1) := by
    intro j m hEq
    cases j with
    | zero => unfold test28Ray test28YPt at hEq; omega
    | succ k =>
      have hY : test28Y (test28YPt (m + 1)) :=
        ⟨by unfold test28YPt; omega, by unfold test28YPt; rw [test28H_eq_43a]; omega⟩
      exact test28Ray_succ_not_Y_43a k (hEq.symm ▸ hY)
  have hfray_nsumm : Summable (fun x : ℕ => ‖f_ray x‖) := by
    refine (Function.Injective.summable_iff test28Ray_injective_43a (fun x hx => ?_)).mp
      (hray_summ.congr fun j => by dsimp only [f_ray]; simp [show ∃ k, test28Ray k = test28Ray j from ⟨j, rfl⟩])
    dsimp only [f_ray]
    simp only [show ¬ ∃ j : ℕ, test28Ray j = x by rintro ⟨j, hj⟩; exact hx ⟨j, hj⟩, ↓reduceIte, norm_zero]
  have hfY_nsumm : Summable (fun x : ℕ => ‖f_Y x‖) := by
    refine (Function.Injective.summable_iff hY_inj (fun x hx => ?_)).mp
      (hY_summ.congr fun m => by dsimp only [f_Y]; simp [show ∃ k, test28YPt (k + 1) = test28YPt (m + 1) from ⟨m, rfl⟩])
    dsimp only [f_Y]
    simp only [show ¬ ∃ m : ℕ, test28YPt (m + 1) = x by rintro ⟨m, hm⟩; exact hx ⟨m, hm⟩, ↓reduceIte, norm_zero]
  have hpoint : ∀ x : ℕ, test28DefectTerm ℓ x = f_ray x + f_Y x := by
    intro x
    dsimp only [f_ray, f_Y]
    by_cases hR : ∃ j : ℕ, test28Ray j = x
    · obtain ⟨j, rfl⟩ := hR
      have hnotY : ¬ ∃ m : ℕ, test28YPt (m + 1) = test28Ray j := by
        rintro ⟨m, hm⟩; exact hdisj_RY j m hm.symm
      simp only [show ∃ k, test28Ray k = test28Ray j from ⟨j, rfl⟩, hnotY, ↓reduceIte, add_zero]
    · by_cases hY : ∃ m : ℕ, test28YPt (m + 1) = x
      · simp only [hR, hY, ↓reduceIte, zero_add]
      · simp only [hR, hY, ↓reduceIte, add_zero]
        unfold test28DefectTerm
        split_ifs with hodd
        · have hnotR : ∀ j : ℕ, test28Ray j ≠ x := fun j hj => hR ⟨j, hj⟩
          have hnotYset : ¬ test28Y x := by
            rintro ⟨hxge, hxmod⟩
            have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
            let m : ℕ := (x - test28H) / 12
            have hxm : x = test28YPt m := by dsimp only [m]; unfold test28YPt; omega
            cases hm_eq : m with
            | zero =>
              rw [hm_eq] at hxm; unfold test28YPt at hxm
              exact hnotR 0 (by unfold test28Ray; omega)
            | succ k =>
              rw [hm_eq] at hxm; exact hY ⟨k, hxm.symm⟩
          rw [(test28TwistedTrace_pinning_outside_43a ℓ hodd hnotYset hnotR).2]; simp
        · rfl
  have hglobal_norm : Summable (fun x : ℕ => ‖test28DefectTerm ℓ x‖) := by
    refine (hfray_nsumm.add hfY_nsumm).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    rw [hpoint x]; exact norm_add_le _ _
  have hfray_tsum : (∑' x : ℕ, f_ray x) = ∑' j : ℕ, test28DefectTerm ℓ (test28Ray j) := by
    have hsup : Function.support f_ray ⊆ Set.range test28Ray := by
      intro x hx
      by_contra hnot
      apply hx; dsimp only [f_ray]
      simp only [show ¬ ∃ j : ℕ, test28Ray j = x by rintro ⟨j, hj⟩; exact hnot ⟨j, hj⟩, ↓reduceIte]
    rw [← Function.Injective.tsum_eq test28Ray_injective_43a hsup]
    refine tsum_congr fun j => by dsimp only [f_ray]; simp [show ∃ k, test28Ray k = test28Ray j from ⟨j, rfl⟩]
  have hfY_tsum : (∑' x : ℕ, f_Y x) = ∑' m : ℕ, test28DefectTerm ℓ (test28YPt (m + 1)) := by
    have hsup : Function.support f_Y ⊆ Set.range (fun m : ℕ => test28YPt (m + 1)) := by
      intro x hx
      by_contra hnot
      apply hx; dsimp only [f_Y]
      simp only [show ¬ ∃ m : ℕ, test28YPt (m + 1) = x by rintro ⟨m, hm⟩; exact hnot ⟨m, hm⟩, ↓reduceIte]
    rw [← Function.Injective.tsum_eq hY_inj hsup]
    refine tsum_congr fun m => by dsimp only [f_Y]; simp [show ∃ k, test28YPt (k + 1) = test28YPt (m + 1) from ⟨m, rfl⟩]
  have hsplit : test28TotalDefect ℓ =
      (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) +
      (∑' m : ℕ, test28DefectTerm ℓ (test28YPt (m + 1))) := by
    unfold test28TotalDefect
    rw [tsum_congr hpoint, hfray_nsumm.of_norm.tsum_add hfY_nsumm.of_norm, hfray_tsum, hfY_tsum]
  exact ⟨hglobal_norm, hray_summ, hY_summ, hsplit⟩

private lemma test28Ray_defect_tsum_43a (ℓ : ℤ) :
    (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) =
      ((1 + test28TwistedTrace ℓ test28H) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
      (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ +
      (1 - omegaPhase ℓ) *
        ∑' j : ℕ, (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28Ray (j + 1) : ℝ) ∧
    ‖∑' j : ℕ, (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
        dyadicPhase ℓ (test28Ray (j + 1) : ℝ)‖ ≤ 768 / (test28H : ℝ) := by
  have ⟨hW_summ, hW_le⟩ := sum_inv_test28W_le_43a
  let rem : ℕ → ℂ := fun j =>
    (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
      dyadicPhase ℓ (test28Ray (j + 1) : ℝ)
  have hrem_norm : ∀ j : ℕ, ‖rem j‖ ≤ (3 / (test28H : ℝ)) * (1 / test28W j) := by
    intro j
    dsimp only [rem]
    rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hWp := test28W_pos_43a j
    have hWp1 := test28W_pos_43a (j + 1)
    have hH_pos := test28H_pos_43a
    have hr1_ge : (test28H : ℝ) * test28W (j + 1) ≤ (test28Ray (j + 1) : ℝ) := by
      have h1 := (test28RayQ_summable_and_bounds_43a.2.1 (j + 1)).1
      have h2 := mul_le_mul_of_nonneg_right h1 hWp1.le
      rwa [div_mul_cancel₀ _ hWp1.ne'] at h2
    have hr1_pos : (0 : ℝ) < (test28Ray (j + 1) : ℝ) := lt_of_lt_of_le (mul_pos hH_pos hWp1) hr1_ge
    rw [abs_of_pos (by positivity)]
    have hstep_W := test28W_step_43a j
    calc (3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ)
        ≤ (3 / (2 : ℝ) ^ (test28A j)) / ((test28H : ℝ) * test28W (j + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr1_ge
      _ = 1 / ((test28H : ℝ) * test28W j) := by
          rw [hstep_W]; field_simp [test28H_pos_43a.ne', hWp.ne', (show (2 : ℝ) ^ (test28A j) ≠ 0 by positivity)]
      _ ≤ (3 / (test28H : ℝ)) * (1 / test28W j) := by
          have hnn : 0 ≤ 1 / ((test28H : ℝ) * test28W j) := by positivity
          have : (3 / (test28H : ℝ)) * (1 / test28W j) = 3 * (1 / ((test28H : ℝ) * test28W j)) := by ring
          linarith
  have hrem_nsumm : Summable (fun j : ℕ => ‖rem j‖) :=
    (hW_summ.mul_left (3 / (test28H : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) hrem_norm
  have hrem_bd : ‖∑' j : ℕ, rem j‖ ≤ 768 / (test28H : ℝ) := by
    calc ‖∑' j : ℕ, rem j‖
        ≤ ∑' j : ℕ, ‖rem j‖ := norm_tsum_le_tsum_norm hrem_nsumm
      _ ≤ ∑' j : ℕ, (3 / (test28H : ℝ)) * (1 / test28W j) :=
          Summable.tsum_le_tsum hrem_norm hrem_nsumm (hW_summ.mul_left _)
      _ = (3 / (test28H : ℝ)) * ∑' j : ℕ, 1 / test28W j := tsum_mul_left
      _ ≤ (3 / (test28H : ℝ)) * 256 := mul_le_mul_of_nonneg_left hW_le (by positivity)
      _ = 768 / (test28H : ℝ) := by ring
  -- Step identity on each ray edge `j`:
  have hedge : ∀ j : ℕ, test28DefectTerm ℓ (test28Ray j) =
      (((1 + test28TwistedTrace ℓ (test28Ray j)) / (test28Ray j : ℂ)) * dyadicPhase ℓ (test28Ray j : ℝ) -
        ((1 + test28TwistedTrace ℓ (test28Ray (j + 1))) / (test28Ray (j + 1) : ℂ)) *
          dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) + (1 - omegaPhase ℓ) * rem j := by
    intro j
    have hodd := (test28Ray_mod12_and_step_43a.2.2.1 j).1
    have hodd1 := (test28Ray_mod12_and_step_43a.2.2.1 (j + 1)).1
    have hterm := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.2
    rw [(test28Map_on_ray_43a j).1, (test28Map_on_ray_43a j).2.1] at hterm
    have htr := (test28TwistedTrace_transfer_eq_43a ℓ hodd1).2
    have hop : test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) (test28Ray (j + 1)) =
        ((3 / (2 : ℝ) ^ (test28A j) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ (test28Ray j)) := by
      unfold test28Opℂ
      rw [test28Preimg_ray_succ_43a j, Finset.sum_singleton, (test28Map_on_ray_43a j).2.1]
    have hd1 : test28Density 1 (test28Ray (j + 1)) = 3 / (2 : ℝ) ^ (test28A j) := by
      rw [test28Density_ray_step_43a 0 j, test28Density]; simp [hodd]
    rw [hop, hd1] at htr
    rw [hterm]
    dsimp only [rem]
    push_cast at htr ⊢
    linear_combination -htr * (dyadicPhase ℓ (test28Ray (j + 1) : ℝ) / (test28Ray (j + 1) : ℂ))
  have hpart : ∀ J : ℕ, ∑ j ∈ Finset.range J, test28DefectTerm ℓ (test28Ray j) =
      ((1 + test28TwistedTrace ℓ test28H) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
      ((1 + test28TwistedTrace ℓ (test28Ray J)) / (test28Ray J : ℂ)) * dyadicPhase ℓ (test28Ray J : ℝ) +
      (1 - omegaPhase ℓ) * ∑ j ∈ Finset.range J, rem j := by
    intro J
    induction J with
    | zero => simp [test28Ray]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hedge k, Finset.sum_range_succ]; ring
  have hlim_lhs : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, test28DefectTerm ℓ (test28Ray j))
      atTop (nhds (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j))) :=
    (test28DefectTerm_summable_and_split_43a ℓ).2.1.of_norm.hasSum.tendsto_sum_nat
  have hlim_rhs : Tendsto (fun J : ℕ =>
      ((1 + test28TwistedTrace ℓ test28H) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
      ((1 + test28TwistedTrace ℓ (test28Ray J)) / (test28Ray J : ℂ)) * dyadicPhase ℓ (test28Ray J : ℝ) +
      (1 - omegaPhase ℓ) * ∑ j ∈ Finset.range J, rem j)
      atTop (nhds (((1 + test28TwistedTrace ℓ test28H) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
        (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ +
        (1 - omegaPhase ℓ) * ∑' j : ℕ, rem j)) :=
    (tendsto_const_nhds.sub (test28Ray_twistedTrace_exact_43a.2.2.2.2 ℓ)).add
      (hrem_nsumm.of_norm.hasSum.tendsto_sum_nat.const_mul _)
  exact ⟨tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun J => (hpart J).symm), hrem_bd⟩

private lemma test28Y_defect_finite_telescope_43a (ℓ : ℤ) {K : ℕ} (hK : 1 ≤ K) :
    let M := (test28InvPair 1 K).2
    ∑ m ∈ Finset.Icc 1 M, test28DefectTerm ℓ (test28YPt m) =
      -((1 + test28TwistedTrace ℓ test28H) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) +
      (1 - omegaPhase ℓ) * ((test28Density 1 test28H : ℂ) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) +
      (1 - omegaPhase ℓ) *
        ∑ k ∈ Finset.Icc 1 K, ((test28Density 1 (test28YPt k) : ℂ) / (test28YPt k : ℂ)) *
          dyadicPhase ℓ (test28YPt k : ℝ) +
      ∑ m ∈ Finset.Icc (K + 1) M, ((1 + test28TwistedTrace ℓ (test28YPt m)) / (test28YPt m : ℂ)) *
        dyadicPhase ℓ (test28YPt m : ℝ) := by
  dsimp only
  have hB_ge := test28B_ge_43a
  set M : ℕ := (test28InvPair 1 K).2
  have hM_eq : M = (test28B + 4 * K) / 3 := by
    dsimp only [M]; unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
  have hK_lt_M : K < M := by omega
  -- Helper: for every `k : ℕ`, `∑_{m ∈ Icc (invPair 1 k).1 (invPair 1 k).2} (3/4) G_ℓ^*(y_m) = test28Opℂ G_ℓ^* (y_k)`!
  have hop_Y : ∀ k : ℕ,
      ∑ m ∈ Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2,
        ((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ (test28YPt m)) =
      test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) (test28YPt k) := by
    intro k
    unfold test28Opℂ
    have hY_mem : test28Y (test28YPt k) :=
      ⟨by unfold test28YPt; omega, by unfold test28YPt; rw [test28H_eq_43a]; omega⟩
    have hnotray_pre : ∀ x ∈ test28Preimg (test28YPt k), ¬ ∃ j : ℕ, test28Ray j = x := by
      intro x hx
      rw [test28Preimg_mem_iff_43a] at hx
      rintro ⟨j, rfl⟩
      rw [(test28Map_on_ray_43a j).1] at hx
      exact test28Ray_succ_not_Y_43a j (hx.2.symm ▸ hY_mem)
    have hsub : (Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2).image test28YPt ⊆
        test28Preimg (test28YPt k) := by
      intro x hx
      rw [Finset.mem_image] at hx; obtain ⟨t, ht, rfl⟩ := hx
      rw [Finset.mem_Icc] at ht
      have ht1 : 1 ≤ t := le_trans (test28InvPair_bounds_43a 1 k (Or.inr le_rfl)).1 ht.1
      have hodd : test28YPt t % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
      have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt t := by
        rintro ⟨j, hj⟩
        cases j with
        | zero => unfold test28Ray test28YPt at hj; omega
        | succ r =>
          have h := test28Ray_mod12_and_step_43a.2.1 r
          have h1 : test28YPt t % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
          rw [← hj] at h1; split_ifs at h <;> omega
      rw [test28Preimg_mem_iff_43a]
      refine ⟨hodd, ?_⟩
      unfold test28Map; simp only [hnr, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        unfold test28InvPair at ht; simp only [↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq] at ht
        change test28OffMap (test28YPt t) = test28H
        exact (test28OffMap_YPt_eq_H_iff_43a ht1).mpr (by omega)
      · have hk1 : 1 ≤ k := by omega
        unfold test28InvPair at ht; simp only [hk0, ↓reduceIte, Function.iterate_one] at ht
        obtain ⟨k', hk1', hk2', hlo, hhi⟩ := (test28StepInterval_spec_43a hk1 le_rfl).2.2.1 t |>.mp ht
        have : k' = k := by omega
        subst this
        exact (test28OffMap_YPt_eq_YPt_iff_43a ht1 hk1).mpr ⟨hlo, hhi⟩
    have hzero : ∀ x ∈ test28Preimg (test28YPt k),
        x ∉ (Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2).image test28YPt →
        ((3 / (2 : ℝ) ^ (test28Val x) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ x) = 0 := by
      intro x hx hnot
      have hxodd := (test28Preimg_mem_iff_43a.mp hx).1
      have hnr := hnotray_pre x hx
      have hnotY : ¬ test28Y x := by
        intro hYx
        obtain ⟨hxge, hxmod⟩ := hYx
        have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
        let t : ℕ := (x - test28H) / 12
        have hxt : x = test28YPt t := by dsimp only [t]; unfold test28YPt; omega
        have ht1 : 1 ≤ t := by
          by_contra ht0; push Not at ht0
          have : t = 0 := by omega
          rw [this] at hxt; unfold test28YPt at hxt
          exact hnr ⟨0, by unfold test28Ray; omega⟩
        have hOff : test28OffMap (test28YPt t) = test28YPt k := by
          have hM := (test28Preimg_mem_iff_43a.mp hx).2
          unfold test28Map at hM; simp only [hnr, ↓reduceDIte] at hM; rwa [← hxt]
        have ht_mem : t ∈ Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2 := by
          rw [Finset.mem_Icc]
          by_cases hk0 : k = 0
          · subst hk0
            unfold test28InvPair; simp only [↓reduceIte, Nat.sub_self, Function.iterate_zero, id_eq]
            change test28OffMap (test28YPt t) = test28H at hOff
            have h3t := (test28OffMap_YPt_eq_H_iff_43a ht1).mp hOff
            exact ⟨ht1, by omega⟩
          · have hk1 : 1 ≤ k := by omega
            unfold test28InvPair; simp only [hk0, ↓reduceIte, Function.iterate_one]
            have hbd := (test28OffMap_YPt_eq_YPt_iff_43a ht1 hk1).mp hOff
            exact (test28StepInterval_spec_43a hk1 le_rfl).2.2.1 t |>.mpr ⟨k, le_rfl, le_rfl, hbd.1, hbd.2⟩
        exact hnot (Finset.mem_image.mpr ⟨t, ht_mem, hxt.symm⟩)
      rw [(test28TwistedTrace_pinning_outside_43a ℓ hxodd hnotY (fun j hj => hnr ⟨j, hj⟩)).2, mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ hab => by unfold test28YPt at hab; omega)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hmem := hsub (Finset.mem_image_of_mem test28YPt ht)
    have hnr := hnotray_pre _ hmem
    have hV : test28Val (test28YPt t) = 2 := by unfold test28Val; simp [hnr]
    rw [hV]
  -- Expand each summand `m ∈ Icc 1 M`:
  have hexp : ∀ m ∈ Finset.Icc 1 M, test28DefectTerm ℓ (test28YPt m) =
      ((1 + test28TwistedTrace ℓ (test28YPt m)) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ) -
      omegaPhase ℓ * ((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) *
        (1 + test28TwistedTrace ℓ (test28YPt m)) *
        (dyadicPhase ℓ (test28Map (test28YPt m) : ℝ) / (test28Map (test28YPt m) : ℂ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
    have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt m := by
      rintro ⟨j, hj⟩
      cases j with
      | zero => unfold test28Ray test28YPt at hj; omega
      | succ r =>
        have h := test28Ray_mod12_and_step_43a.2.1 r
        have h1 : test28YPt m % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
        rw [← hj] at h1; split_ifs at h <;> omega
    have hV : test28Val (test28YPt m) = 2 := by unfold test28Val; simp [hnr]
    have h := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.2
    rwa [hV] at h
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib]
  -- Partition `Icc 1 M = biUnion (Icc 0 K) (fun k => Icc (invPair 1 k).1 (invPair 1 k).2)`!
  let seg : ℕ → Finset ℕ := fun k => Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2
  have hseg_spec : ∀ k : ℕ, (k = 0 → seg k = Finset.Icc 1 (test28B / 3)) ∧
      (1 ≤ k → seg k = Finset.Icc ((test28B + 4 * k - 4) / 3 + 1) ((test28B + 4 * k) / 3)) := by
    intro k; dsimp only [seg]
    constructor
    · rintro rfl; unfold test28InvPair; simp
    · intro hk; unfold test28InvPair test28StepInterval; simp [show k ≠ 0 by omega]
  have hdisj : (Finset.Icc 0 K : Set ℕ).PairwiseDisjoint seg := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hma hmb
    by_cases ha0 : a = 0
    · have hb1 : 1 ≤ b := by omega
      rw [(hseg_spec a).1 ha0, Finset.mem_Icc] at hma
      rw [(hseg_spec b).2 hb1, Finset.mem_Icc] at hmb
      omega
    · by_cases hb0 : b = 0
      · have ha1 : 1 ≤ a := by omega
        rw [(hseg_spec a).2 ha1, Finset.mem_Icc] at hma
        rw [(hseg_spec b).1 hb0, Finset.mem_Icc] at hmb
        omega
      · rw [(hseg_spec a).2 (by omega), Finset.mem_Icc] at hma
        rw [(hseg_spec b).2 (by omega), Finset.mem_Icc] at hmb
        omega
  have hunion : (Finset.Icc 0 K).biUnion seg = Finset.Icc 1 M := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨_, hk2⟩, hm⟩
      by_cases hk0 : k = 0
      · rw [(hseg_spec k).1 hk0, Finset.mem_Icc] at hm; omega
      · rw [(hseg_spec k).2 (by omega), Finset.mem_Icc] at hm; omega
    · rintro ⟨hm1, hm2⟩
      by_cases hle : 3 * m ≤ test28B
      · refine ⟨0, ⟨le_rfl, by omega⟩, ?_⟩
        rw [(hseg_spec 0).1 rfl, Finset.mem_Icc]; omega
      · let k : ℕ := (3 * m - test28B + 3) / 4
        have hk1 : 1 ≤ k := by dsimp only [k]; omega
        have hk2 : k ≤ K := by dsimp only [k]; omega
        refine ⟨k, ⟨by omega, hk2⟩, ?_⟩
        rw [(hseg_spec k).2 hk1, Finset.mem_Icc]
        dsimp only [k]; omega
  -- Evaluate the second sum over `Icc 1 M` using `hunion`, `hop_Y`, and `test28TwistedTrace_transfer_eq_43a`!
  have hsum2 : ∑ m ∈ Finset.Icc 1 M,
      omegaPhase ℓ * ((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) *
        (1 + test28TwistedTrace ℓ (test28YPt m)) *
        (dyadicPhase ℓ (test28Map (test28YPt m) : ℝ) / (test28Map (test28YPt m) : ℂ)) =
      ∑ k ∈ Finset.Icc 0 K,
        (((1 + test28TwistedTrace ℓ (test28YPt k)) - (1 - omegaPhase ℓ) * (test28Density 1 (test28YPt k) : ℂ)) *
          (dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ))) := by
    rw [← hunion, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmap_k : ∀ m ∈ seg k, test28Map (test28YPt m) = test28YPt k := by
      intro m hm
      have hm1' : 1 ≤ m := le_trans (test28InvPair_bounds_43a 1 k (Or.inr le_rfl)).1 (Finset.mem_Icc.mp hm).1
      have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt m := by
        rintro ⟨j, hj⟩
        cases j with
        | zero => unfold test28Ray test28YPt at hj; omega
        | succ r =>
          have h := test28Ray_mod12_and_step_43a.2.1 r
          have h1 : test28YPt m % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
          rw [← hj] at h1; split_ifs at h <;> omega
      unfold test28Map; simp only [hnr, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        rw [(hseg_spec 0).1 rfl, Finset.mem_Icc] at hm
        change test28OffMap (test28YPt m) = test28H
        exact (test28OffMap_YPt_eq_H_iff_43a hm1').mpr (by omega)
      · have hk1 : 1 ≤ k := by omega
        rw [(hseg_spec k).2 hk1, Finset.mem_Icc] at hm
        exact (test28OffMap_YPt_eq_YPt_iff_43a hm1' hk1).mpr ⟨by omega, by omega⟩
    have hcongr : ∀ m ∈ seg k,
        omegaPhase ℓ * ((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) *
          (1 + test28TwistedTrace ℓ (test28YPt m)) *
          (dyadicPhase ℓ (test28Map (test28YPt m) : ℝ) / (test28Map (test28YPt m) : ℂ)) =
        (omegaPhase ℓ * (dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ))) *
          (((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) * (1 + test28TwistedTrace ℓ (test28YPt m))) := by
      intro m hm; rw [hmap_k m hm]; ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
    dsimp only [seg]
    rw [hop_Y k]
    have hodd_k : test28YPt k % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
    have htr := (test28TwistedTrace_transfer_eq_43a ℓ hodd_k).2
    linear_combination htr * (dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ))
  -- Split `Icc 1 M = Icc 1 K ∪ Icc (K + 1) M` and `Icc 0 K = {0} ∪ Icc 1 K`!
  have hIcc1M : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj1M : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hIcc0K : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 K := by simp
  rw [hsum2, hIcc1M, Finset.sum_union hdisj1M, hIcc0K, Finset.sum_insert hnot0]
  have hY0 : test28YPt 0 = test28H := by unfold test28YPt; simp
  rw [hY0]
  have hcancel :
      (∑ k ∈ Finset.Icc 1 K,
        ((1 + test28TwistedTrace ℓ (test28YPt k)) / (test28YPt k : ℂ)) * dyadicPhase ℓ (test28YPt k : ℝ)) -
      (∑ k ∈ Finset.Icc 1 K,
        (((1 + test28TwistedTrace ℓ (test28YPt k)) -
            (1 - omegaPhase ℓ) * (test28Density 1 (test28YPt k) : ℂ)) *
          (dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)))) =
      (1 - omegaPhase ℓ) *
        ∑ k ∈ Finset.Icc 1 K,
          ((test28Density 1 (test28YPt k) : ℂ) / (test28YPt k : ℂ)) * dyadicPhase ℓ (test28YPt k : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  linear_combination hcancel

private lemma test28StepInterval_periodic_43a (n : ℕ) :
    (∀ L R : ℕ, 1 ≤ L → L ≤ R →
      test28StepInterval^[n] (L + 3 ^ n, R + 3 ^ n) =
        ((test28StepInterval^[n] (L, R)).1 + 4 ^ n, (test28StepInterval^[n] (L, R)).2 + 4 ^ n)) ∧
    (∀ m : ℕ, 1 ≤ m → test28InvCard (test28InvPair n (m + 3 ^ n)) = test28InvCard (test28InvPair n m)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∑ r ∈ Finset.range (3 ^ n), (test28InvCard (test28InvPair n (m + r)) : ℝ)) = (4 : ℝ) ^ n) := by
  have hB_ge := test28B_ge_43a
  have hshift : ∀ k : ℕ, ∀ L R : ℕ, 1 ≤ L → L ≤ R →
      test28StepInterval^[k] (L + 3 ^ k, R + 3 ^ k) =
        ((test28StepInterval^[k] (L, R)).1 + 4 ^ k, (test28StepInterval^[k] (L, R)).2 + 4 ^ k) := by
    intro k
    induction k with
    | zero => intro L R _ _; simp
    | succ s ih =>
      intro L R hL hLR
      have hsp := test28StepInterval_spec_43a hL hLR
      have h1 : test28StepInterval (L + 3 ^ (s + 1), R + 3 ^ (s + 1)) =
          ((test28StepInterval (L, R)).1 + 4 * 3 ^ s, (test28StepInterval (L, R)).2 + 4 * 3 ^ s) := by
        dsimp only [test28StepInterval]
        rw [pow_succ']
        have hL_eq : (test28B + 4 * (L + 3 * 3 ^ s) - 4) / 3 + 1 =
            (test28B + 4 * L - 4) / 3 + 1 + 4 * 3 ^ s := by omega
        have hR_eq : (test28B + 4 * (R + 3 * 3 ^ s)) / 3 =
            (test28B + 4 * R) / 3 + 4 * 3 ^ s := by omega
        exact Prod.ext hL_eq hR_eq
      -- Apply `ih` four times!
      have h4 : ∀ t : ℕ, ∀ a b : ℕ, 1 ≤ a → a ≤ b →
          test28StepInterval^[s] (a + t * 3 ^ s, b + t * 3 ^ s) =
            ((test28StepInterval^[s] (a, b)).1 + t * 4 ^ s,
              (test28StepInterval^[s] (a, b)).2 + t * 4 ^ s) := by
        intro t
        induction t with
        | zero => intro a b _ _; simp
        | succ u ihu =>
          intro a b ha hab
          have hstep_u := ih (a + u * 3 ^ s) (b + u * 3 ^ s) (by omega) (by omega)
          have hadd1 : a + (u + 1) * 3 ^ s = (a + u * 3 ^ s) + 3 ^ s := by ring
          have hadd2 : b + (u + 1) * 3 ^ s = (b + u * 3 ^ s) + 3 ^ s := by ring
          rw [hadd1, hadd2, hstep_u, ihu a b ha hab]
          refine Prod.ext (by ring) (by ring)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
      have hres := h4 4 (test28StepInterval (L, R)).1 (test28StepInterval (L, R)).2 hsp.1 hsp.2.1
      rw [hres, pow_succ']
  have hper : ∀ m : ℕ, 1 ≤ m →
      test28InvCard (test28InvPair n (m + 3 ^ n)) = test28InvCard (test28InvPair n m) := by
    intro m hm
    have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
    unfold test28InvPair test28InvCard
    simp only [show m + 3 ^ n ≠ 0 by omega, show m ≠ 0 by omega, ↓reduceIte]
    rw [hshift n m m hm le_rfl]
    omega
  have hsum : ∀ m : ℕ, 1 ≤ m →
      (∑ r ∈ Finset.range (3 ^ n), (test28InvCard (test28InvPair n (m + r)) : ℝ)) = (4 : ℝ) ^ n := by
    intro m hm
    have hIcc : ∑ r ∈ Finset.range (3 ^ n), (test28InvCard (test28InvPair n (m + r)) : ℝ) =
        ∑ t ∈ Finset.Icc m (m + 3 ^ n - 1), (test28InvCard (test28StepInterval^[n] (t, t)) : ℝ) := by
      refine Finset.sum_bij (fun r _ => m + r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro t ht
        rw [Finset.mem_Icc] at ht
        have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
        exact ⟨t - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _
        unfold test28InvPair; simp only [show m + r ≠ 0 by omega, ↓reduceIte]
    rw [hIcc]
    have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
    rw [(test28StepInterval_sum_add_43a n m (m + 3 ^ n - 1) hm (by omega)).1]
    -- Show `(test28StepInterval^[n] (m, m + 3^n - 1)).2 + 1 = (test28StepInterval^[n] (m + 3^n, m + 3^n)).1`!
    have hcont : ∀ k : ℕ, ∀ L R : ℕ, 1 ≤ L → L ≤ R →
        (test28StepInterval^[k] (R + 1, R + 1)).1 = (test28StepInterval^[k] (L, R)).2 + 1 ∧
        (test28StepInterval^[k] (L, R)).1 = (test28StepInterval^[k] (L, L)).1 := by
      intro k
      induction k with
      | zero => intro L R _ _; simp
      | succ s ih =>
        intro L R hL hLR
        have hsp := test28StepInterval_spec_43a hL hLR
        have h1L : (test28StepInterval (L, R)).1 = (test28StepInterval (L, L)).1 := rfl
        have h1R : (test28StepInterval (R + 1, R + 1)).1 = (test28StepInterval (L, R)).2 + 1 := by
          dsimp only [test28StepInterval]; omega
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hsp_R := test28StepInterval_spec_43a (show 1 ≤ R + 1 by omega) le_rfl
        have hsp_L := test28StepInterval_spec_43a hL le_rfl
        have ha := ih (test28StepInterval (L, R)).1 (test28StepInterval (L, R)).2 hsp.1 hsp.2.1
        have hb := ih (test28StepInterval (R + 1, R + 1)).1 (test28StepInterval (R + 1, R + 1)).2 hsp_R.1 hsp_R.2.1
        have hc := ih (test28StepInterval (L, L)).1 (test28StepInterval (L, L)).2 hsp_L.1 hsp_L.2.1
        constructor
        · rw [hb.2, h1R, ha.1]
        · rw [ha.2, h1L, hc.2]
    have hc := hcont n m (m + 3 ^ n - 1) hm (by omega)
    have hadd_sub : m + 3 ^ n - 1 + 1 = m + 3 ^ n := by omega
    rw [hadd_sub] at hc
    have hsh := hshift n m m hm le_rfl
    have hcard : test28InvCard (test28StepInterval^[n] (m, m + 3 ^ n - 1)) = 4 ^ n := by
      have h4pos : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by omega)
      unfold test28InvCard
      have h1 : (test28StepInterval^[n] (m, m + 3 ^ n - 1)).2 + 1 =
          (test28StepInterval^[n] (m, m)).1 + 4 ^ n := by
        rw [← hc.1, hsh]
      rw [h1, hc.2]; omega
    rw [hcard]; push_cast; rfl
  exact ⟨hshift n, hper, hsum⟩

private lemma test28Y_shell_mean_six_vanishes_43a (ℓ : ℤ) :
    Tendsto
      (fun K : ℕ =>
        ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          (((1 + test28TwistedTrace ℓ (test28YPt m)) - 6) / (test28YPt m : ℂ)) *
            dyadicPhase ℓ (test28YPt m : ℝ))
      atTop (nhds 0) := by
  have hB_ge := test28B_ge_43a
  let γ : ℝ := ((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)
  have hγ_pos : 0 < γ := test28_gamma_lt_one_43a.1
  have hγ_lt1 : γ < 1 := test28_gamma_lt_one_43a.2
  have h1γ : (1 : ℝ) / 128 ≤ 1 - γ := test28_one_sub_gamma_ge_43a
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `N ≥ 2` so that `48 * (3/4)^N < ε / 3`!
  have h34_lim : Tendsto (fun N : ℕ => (48 : ℝ) * ((3 : ℝ) / 4) ^ N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).const_mul 48
  rw [Metric.tendsto_atTop] at h34_lim
  obtain ⟨N₀, hN₀⟩ := h34_lim (ε / 3) (by positivity)
  let N : ℕ := max N₀ 2
  have hN_ge2 : 2 ≤ N := le_max_right _ _
  have htail_card : (48 : ℝ) * ((3 : ℝ) / 4) ^ N < ε / 3 := by
    have h := hN₀ N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h; exact h
  -- For fixed `N`, choose `K₀` large enough so that both the `K^{-31/32}` hole error and
  -- the `3^N * (1 + |τ_ℓ|) / K` periodic-block error are `< ε / 3`!
  have hK31_lim : Tendsto (fun K : ℕ => (100000 : ℝ) * ((K : ℝ) + 1) ^ (-(31 : ℝ) / 32)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-(31 : ℝ) / 32)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (31 : ℝ) / 32)).congr fun x => by congr 1; ring
    have h1 : Tendsto (fun K : ℕ => ((K : ℝ) + 1) ^ (-(31 : ℝ) / 32)) atTop (nhds 0) :=
      h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h1.const_mul 100000
  have hK1_lim : Tendsto (fun K : ℕ =>
      ((N : ℝ) * ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|)) / ((K : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Metric.tendsto_atTop] at hK31_lim hK1_lim
  obtain ⟨K₁, hK₁⟩ := hK31_lim (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hK1_lim (ε / 3) (by positivity)
  refine ⟨max (max K₁ K₂) (max test28B (3 ^ N)), fun K hK => ?_⟩
  have hK1 : K₁ ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
  have hK2 : K₂ ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
  have hKB : test28B ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK)
  have hK3N : 3 ^ N ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK)
  rw [dist_zero_right]
  set M : ℕ := (test28InvPair 1 K).2
  have hM_eq : M = (test28B + 4 * K) / 3 := by
    dsimp only [M]; unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
  have hK_lt_M : K + 1 ≤ M := by omega
  have hM_le_2K : M ≤ 2 * K := by omega
  -- Helper: `∑_{m ∈ Icc (K+1) M} 1 / y_m ≤ 1`!
  have hsum_inv_le1 : ∑ m ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (test28YPt m : ℝ) ≤ 1 := by
    calc ∑ m ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (test28YPt m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (12 * ((K : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have hge : 12 * ((K : ℝ) + 1) ≤ (test28YPt m : ℝ) := by
            unfold test28YPt; push_cast
            have : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
            linarith [test28H_pos_43a]
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = ((M - K : ℕ) : ℝ) / (12 * ((K : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show M + 1 - (K + 1) = M - K by omega]
          ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (M - K : ℕ) ≤ K := by omega
          have : ((M - K : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
          linarith
  -- Decompose `(1 + H_ℓ^*(y_m)) - 6` into:
  -- (a) `-(3/4) hole(m, m)` (`n = 0` difference from `6`),
  -- (b) `∑_{1 ≤ n < N} ω_ℓ^n Δ_n^{card}(m)` (mean-zero `3^n`-periodic!),
  -- (c) `∑_{n ≥ N} ω_ℓ^n Δ_n^{card}(m)` (`|Δ_n^{card}(m)| ≤ 6 * (3/4)^n`),
  -- (d) `∑_{n ≥ 1} ω_ℓ^n Δ_n^{hole}(m)` (nonneg hole sum bounded by `test28StepInterval_sum_add_43a`!).
  let Δcard : ℕ → ℕ → ℝ := fun n m =>
    6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
    6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ)
  let Δhole : ℕ → ℕ → ℝ := fun n m =>
    ((3 : ℝ) / 4) ^ n * (test28RayHoleCount (test28InvPair (n - 1) m).1 (test28InvPair (n - 1) m).2 : ℝ) -
    ((3 : ℝ) / 4) ^ (n + 1) * (test28RayHoleCount (test28InvPair n m).1 (test28InvPair n m).2 : ℝ)
  have hΔcard_bd : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → |Δcard n m| ≤ 6 * ((3 : ℝ) / 4) ^ n := by
    intro n hn m hm
    dsimp only [Δcard]
    have hbp := test28InvPair_bounds_43a (n - 1) m (Or.inl hm)
    have hsp := test28StepInterval_spec_43a hbp.1 hbp.2.1
    have hstep : test28InvPair n m = test28StepInterval (test28InvPair (n - 1) m) := by
      unfold test28InvPair; simp only [show m ≠ 0 by omega, ↓reduceIte]
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply']
    have hpow : ((3 : ℝ) / 4) ^ n = ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hfac : 6 * ((3 : ℝ) / 4) ^ n * (test28InvCard (test28InvPair n m) : ℝ) -
        6 * ((3 : ℝ) / 4) ^ (n - 1) * (test28InvCard (test28InvPair (n - 1) m) : ℝ) =
        6 * ((3 : ℝ) / 4) ^ n *
          ((test28InvCard (test28StepInterval (test28InvPair (n - 1) m)) : ℝ) -
            (4 : ℝ) / 3 * (test28InvCard (test28InvPair (n - 1) m) : ℝ)) := by
      rw [hstep, hpow]; ring
    rw [hfac, abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hsp.2.2.2.1 (by positivity : 0 ≤ 6 * ((3 : ℝ) / 4) ^ n)
    linarith
  have hdiff_split : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m →
      test28Density (n + 1) (test28YPt m) - test28Density n (test28YPt m) = Δcard n m + Δhole n m := by
    intro n hn m hm
    have h1 := test28Density_Y_exact_formula_43a (Or.inl ⟨hm, hn⟩)
    have h2 := test28Density_Y_exact_formula_43a (Or.inl ⟨hm, (by omega : 1 ≤ n + 1)⟩)
    dsimp only at h1 h2; rw [Nat.add_sub_cancel] at h2
    rw [h1, h2]; dsimp only [Δcard, Δhole]; ring
  -- Bound each `m ∈ Icc (K+1) M`: split `1 + H_ℓ^*(y_m) - 6` cleanly!
  have hG_sub6 : ∀ m ∈ Finset.Icc (K + 1) M,
      (1 + test28TwistedTrace ℓ (test28YPt m)) - 6 =
        (∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n * (Δcard n m : ℂ)) +
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) +
        (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
          ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
    have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
    have h0_val : test28Density 0 (test28YPt m) = 1 := by rw [test28Density]; simp [hodd]
    have h1_val : test28Density 1 (test28YPt m) = 6 - ((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) :=
      test28Density_Y_one_43a hm1
    have htr_shift := (test28TwistedTrace_summable_43a ℓ (test28YPt m)).2.tsum_eq_zero_add
    have hsumm_card : Summable (fun k : ℕ => (omegaPhase ℓ) ^ (k + 1) * (Δcard (k + 1) m : ℂ)) := by
      refine Summable.of_norm (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mul_left 6).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_)
      rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hΔcard_bd (k + 1) (by omega) m hm1
      have h2 : ((3 : ℝ) / 4) ^ (k + 1) ≤ ((3 : ℝ) / 4) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hsumm_tot : Summable (fun k : ℕ => (omegaPhase ℓ) ^ (k + 1) *
        ((test28Density (k + 2) (test28YPt m) - test28Density (k + 1) (test28YPt m) : ℝ) : ℂ)) :=
      (test28TwistedTrace_summable_43a ℓ (test28YPt m)).2.comp_injective (add_left_injective 1)
    have hsumm_hole : Summable (fun k : ℕ => (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) := by
      refine (hsumm_tot.sub hsumm_card).congr fun k => ?_
      rw [hdiff_split (k + 1) (by omega) m hm1]; push_cast; ring
    have hsplit_ch : (∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) *
          ((test28Density (k + 2) (test28YPt m) - test28Density (k + 1) (test28YPt m) : ℝ) : ℂ)) =
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δcard (k + 1) m : ℂ)) +
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) := by
      rw [← hsumm_card.tsum_add hsumm_hole]
      refine tsum_congr fun k => ?_
      rw [hdiff_split (k + 1) (by omega) m hm1]; push_cast; ring
    have hcard_split : (∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δcard (k + 1) m : ℂ)) =
        (∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n * (Δcard n m : ℂ)) +
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) := by
      rw [← hsumm_card.sum_add_tsum_nat_add (N - 1)]
      congr 1
      · refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro a _ b _ hab; omega
        · intro n hn; rw [Finset.mem_Ico] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      · refine tsum_congr fun k => ?_
        rw [show k + (N - 1) + 1 = k + N by omega]
    unfold test28TwistedTrace
    rw [htr_shift, pow_zero, one_mul, h0_val, h1_val, hsplit_ch, hcard_split]
    push_cast; ring
  -- Now split the sum over `m ∈ Icc (K+1) M` into 3 sums: `S_per + S_tail + S_hole`!
  let ph : ℕ → ℂ := fun m => dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)
  have hsum_split :
      (∑ m ∈ Finset.Icc (K + 1) M, (((1 + test28TwistedTrace ℓ (test28YPt m)) - 6) / (test28YPt m : ℂ)) *
        dyadicPhase ℓ (test28YPt m : ℝ)) =
      (∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n *
        ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m) +
      (∑ m ∈ Finset.Icc (K + 1) M,
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m) +
      (∑ m ∈ Finset.Icc (K + 1) M,
        (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
          ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m) := by
    have hcongr : ∀ m ∈ Finset.Icc (K + 1) M,
        (((1 + test28TwistedTrace ℓ (test28YPt m)) - 6) / (test28YPt m : ℂ)) *
          dyadicPhase ℓ (test28YPt m : ℝ) =
        (∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n * ((Δcard n m : ℂ) * ph m)) +
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m +
        (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
          ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m := by
      intro m hm
      rw [hG_sub6 m hm]
      have h1 : (∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n * (Δcard n m : ℂ)) * ph m =
          ∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n * ((Δcard n m : ℂ) * ph m) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [ph] at h1 ⊢
      linear_combination h1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
  rw [hsum_split]
  -- Bound 1: Periodic blocks (`∑_{n ∈ Ico 1 N} ...`) < ε / 3!
  have hB1 : ‖∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n *
        ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m‖ < ε / 3 := by
    have hper_n : ∀ n ∈ Finset.Ico 1 N,
        ‖∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m‖ ≤
          ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      let P : ℕ := 3 ^ n
      have hP_pos : 0 < P := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      have hP_le : (P : ℝ) ≤ (3 : ℝ) ^ N := by
        dsimp only [P]; exact_mod_cast Nat.pow_le_pow_right (by omega) hn.2.le
      -- Mean zero of `Δcard n` on any `P` consecutive integers `a, ..., a + P - 1` (`1 ≤ a`):
      have hmean0 : ∀ a : ℕ, 1 ≤ a → ∑ r ∈ Finset.range P, Δcard n (a + r) = 0 := by
        intro a ha
        dsimp only [Δcard]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := (test28StepInterval_periodic_43a n).2.2 a ha
        have h2 : ∑ r ∈ Finset.range P, (test28InvCard (test28InvPair (n - 1) (a + r)) : ℝ) =
            3 * (4 : ℝ) ^ (n - 1) := by
          have hP_eq : P = 3 * 3 ^ (n - 1) := by
            dsimp only [P]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          rw [hP_eq]
          have hsplit3 : ∀ q : ℕ, ∑ r ∈ Finset.range (q * 3 ^ (n - 1)),
              (test28InvCard (test28InvPair (n - 1) (a + r)) : ℝ) =
              (q : ℝ) * (4 : ℝ) ^ (n - 1) := by
            intro q; induction q with
            | zero => simp
            | succ u ihu =>
              rw [show (u + 1) * 3 ^ (n - 1) = u * 3 ^ (n - 1) + 3 ^ (n - 1) by ring,
                Finset.sum_range_add, ihu]
              have hshift := (test28StepInterval_periodic_43a (n - 1)).2.2 (a + u * 3 ^ (n - 1)) (by omega)
              have hcongr : ∑ x ∈ Finset.range (3 ^ (n - 1)),
                  (test28InvCard (test28InvPair (n - 1) (a + (u * 3 ^ (n - 1) + x))) : ℝ) =
                  ∑ x ∈ Finset.range (3 ^ (n - 1)),
                  (test28InvCard (test28InvPair (n - 1) ((a + u * 3 ^ (n - 1)) + x)) : ℝ) :=
                Finset.sum_congr rfl fun _ _ => by rw [Nat.add_assoc]
              rw [hcongr, hshift]; push_cast; ring
          simpa using hsplit3 3
        rw [h1, h2]
        have hpow : ((3 : ℝ) / 4) ^ n = ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hpow4 : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [hpow, hpow4]; ring
      -- Lipschitz bound on `ph (a + r) - ph a` for `r < P`, `a ≥ K + 1`:
      have hph_lip : ∀ a : ℕ, K + 1 ≤ a → ∀ r : ℕ, r < P →
          ‖ph (a + r) - ph a‖ ≤ (1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2) := by
        intro a ha r hr
        dsimp only [ph]
        have hya_ge : 12 * ((K : ℝ) + 1) ≤ (test28YPt a : ℝ) := by
          unfold test28YPt; push_cast
          have : (K : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha
          linarith [test28H_pos_43a]
        have hya_pos : (0 : ℝ) < (test28YPt a : ℝ) := lt_of_lt_of_le (by positivity) hya_ge
        have hyar_eq : (test28YPt (a + r) : ℝ) = (test28YPt a : ℝ) + 12 * (r : ℝ) := by
          unfold test28YPt; push_cast; ring
        have hyar_pos : (0 : ℝ) < (test28YPt (a + r) : ℝ) := by linarith [show (0 : ℝ) ≤ 12 * (r : ℝ) by positivity]
        have hsplit_ph : dyadicPhase ℓ (test28YPt (a + r) : ℝ) / (test28YPt (a + r) : ℂ) -
            dyadicPhase ℓ (test28YPt a : ℝ) / (test28YPt a : ℂ) =
            (dyadicPhase ℓ (test28YPt (a + r) : ℝ) - dyadicPhase ℓ (test28YPt a : ℝ)) / (test28YPt (a + r) : ℂ) +
            dyadicPhase ℓ (test28YPt a : ℝ) *
              ((1 : ℂ) / (test28YPt (a + r) : ℂ) - (1 : ℂ) / (test28YPt a : ℂ)) := by ring
        rw [hsplit_ph]
        have h1 : ‖(dyadicPhase ℓ (test28YPt (a + r) : ℝ) - dyadicPhase ℓ (test28YPt a : ℝ)) /
              (test28YPt (a + r) : ℂ)‖ ≤
            |dyadicFreq ℓ| * (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 := by
          rw [norm_div, Complex.norm_natCast]
          have hph_diff : dyadicPhase ℓ (test28YPt (a + r) : ℝ) - dyadicPhase ℓ (test28YPt a : ℝ) =
              dyadicPhase ℓ (test28YPt a : ℝ) *
                (cPhase (dyadicFreq ℓ * Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ))) - 1) := by
            unfold dyadicPhase
            rw [Real.log_div hyar_pos.ne' hya_pos.ne', mul_sub, mul_sub, ← cPhase_add_43a, mul_one]
            congr 2; ring
          rw [hph_diff, norm_mul, dyadicPhase_norm, one_mul]
          have hlog_nn : 0 ≤ Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ)) :=
            Real.log_nonneg ((one_le_div hya_pos).mpr (by linarith [show (0 : ℝ) ≤ 12 * (r : ℝ) by positivity]))
          have hlog_le : Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ)) ≤
              12 * (r : ℝ) / (test28YPt a : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (div_pos hyar_pos hya_pos)
            have h2 : (test28YPt (a + r) : ℝ) / (test28YPt a : ℝ) - 1 = 12 * (r : ℝ) / (test28YPt a : ℝ) := by
              rw [hyar_eq]; field_simp [hya_pos.ne']; ring
            linarith
          have hc : ‖cPhase (dyadicFreq ℓ * Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ))) - 1‖ ≤
              |dyadicFreq ℓ| * (12 * (r : ℝ) / (test28YPt a : ℝ)) := by
            calc _ ≤ |dyadicFreq ℓ * Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ))| :=
                  norm_cPhase_sub_one_le_43a _
              _ = |dyadicFreq ℓ| * Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ)) := by
                  rw [abs_mul, abs_of_nonneg hlog_nn]
              _ ≤ |dyadicFreq ℓ| * (12 * (r : ℝ) / (test28YPt a : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
          calc ‖cPhase (dyadicFreq ℓ * Real.log ((test28YPt (a + r) : ℝ) / (test28YPt a : ℝ))) - 1‖ /
                  (test28YPt (a + r) : ℝ)
              ≤ (|dyadicFreq ℓ| * (12 * (r : ℝ) / (test28YPt a : ℝ))) / (test28YPt a : ℝ) :=
                div_le_div₀ (by positivity) hc hya_pos (by linarith [show (0 : ℝ) ≤ 12 * (r : ℝ) by positivity])
            _ = |dyadicFreq ℓ| * (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 := by ring
        have h2 : ‖dyadicPhase ℓ (test28YPt a : ℝ) *
              ((1 : ℂ) / (test28YPt (a + r) : ℂ) - (1 : ℂ) / (test28YPt a : ℂ))‖ ≤
            (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 := by
          rw [norm_mul, dyadicPhase_norm, one_mul]
          have hdiff : (1 : ℂ) / (test28YPt (a + r) : ℂ) - (1 : ℂ) / (test28YPt a : ℂ) =
              -((12 * (r : ℝ) / ((test28YPt (a + r) : ℝ) * (test28YPt a : ℝ)) : ℝ) : ℂ) := by
            have hyar_c : (test28YPt (a + r) : ℂ) = (test28YPt a : ℂ) + 12 * (r : ℂ) := by
              exact_mod_cast hyar_eq
            have hne1 : (test28YPt (a + r) : ℂ) ≠ 0 := by exact_mod_cast hyar_pos.ne'
            have hne2 : (test28YPt a : ℂ) ≠ 0 := by exact_mod_cast hya_pos.ne'
            push_cast; rw [hyar_c] at hne1 ⊢; field_simp [hne1, hne2]; ring
          rw [hdiff, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [show (0 : ℝ) ≤ 12 * (r : ℝ) by positivity])
        have hr_le : (r : ℝ) ≤ (P : ℝ) := by exact_mod_cast hr.le
        have hden : (12 * ((K : ℝ) + 1)) ^ 2 ≤ (test28YPt a : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hya_ge 2
        calc ‖(dyadicPhase ℓ (test28YPt (a + r) : ℝ) - dyadicPhase ℓ (test28YPt a : ℝ)) /
                (test28YPt (a + r) : ℂ) +
              dyadicPhase ℓ (test28YPt a : ℝ) *
                ((1 : ℂ) / (test28YPt (a + r) : ℂ) - (1 : ℂ) / (test28YPt a : ℂ))‖
            ≤ |dyadicFreq ℓ| * (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 +
              (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 := le_trans (norm_add_le _ _) (add_le_add h1 h2)
          _ = (1 + |dyadicFreq ℓ|) * (12 * (r : ℝ)) / (test28YPt a : ℝ) ^ 2 := by ring
          _ ≤ (1 + |dyadicFreq ℓ|) * (12 * (P : ℝ)) / (12 * ((K : ℝ) + 1)) ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity))
                (by positivity) hden
          _ = (1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2) := by
              field_simp [(show (K : ℝ) + 1 ≠ 0 by positivity)]
      -- Split `Icc (K + 1) M` into `Q_blk := (M - K) / P` full blocks of length `P` + remainder `< P`!
      let Q_blk : ℕ := (M - K) / P
      let R_rem : ℕ := (M - K) % P
      have hlen : Q_blk * P + R_rem = M - K := by
        dsimp only [Q_blk, R_rem]; linarith [Nat.div_add_mod (M - K) P]
      have hsplit_sum : ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m =
          (∑ q ∈ Finset.range Q_blk,
            ∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r)) +
          (∑ r ∈ Finset.range R_rem,
            (Δcard n (K + 1 + Q_blk * P + r) : ℂ) * ph (K + 1 + Q_blk * P + r)) := by
        have h1 : ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m =
            ∑ i ∈ Finset.range (Q_blk * P + R_rem), (Δcard n (K + 1 + i) : ℂ) * ph (K + 1 + i) := by
          refine Finset.sum_bij (fun m _ => m - (K + 1)) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
          · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
          · intro i hi; rw [Finset.mem_range] at hi; exact ⟨K + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [show K + 1 + (m - (K + 1)) = m by omega]
        rw [h1, Finset.sum_range_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · have hblk_sum : ∀ Q : ℕ,
              ∑ i ∈ Finset.range (Q * P), (Δcard n (K + 1 + i) : ℂ) * ph (K + 1 + i) =
              ∑ q ∈ Finset.range Q,
                ∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r) := by
            intro Q
            induction Q with
            | zero => simp
            | succ u ihu =>
              rw [show (u + 1) * P = u * P + P by ring, Finset.sum_range_add, ihu, Finset.sum_range_succ]
              exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r _ => by
                rw [show K + 1 + (u * P + r) = K + 1 + u * P + r by omega])
          exact hblk_sum Q_blk
        · refine Finset.sum_congr rfl fun r _ => by
            rw [show K + 1 + (Q_blk * P + r) = K + 1 + Q_blk * P + r by omega]
      rw [hsplit_sum]
      have hblk_bd : ∀ q ∈ Finset.range Q_blk,
          ‖∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r)‖ ≤
          6 * (P : ℝ) * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2)) := by
        intro q _
        let a : ℕ := K + 1 + q * P
        have hzero_a : (∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ)) * ph a = 0 := by
          rw [← Complex.ofReal_sum, hmean0 a (by dsimp only [a]; omega), Complex.ofReal_zero, zero_mul]
        have hsub_ph : (∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ) * ph (a + r)) =
            ∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ) * (ph (a + r) - ph a) := by
          have : ∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ) * (ph (a + r) - ph a) =
              (∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ) * ph (a + r)) -
              (∑ r ∈ Finset.range P, (Δcard n (a + r) : ℂ)) * ph a := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this, hzero_a, sub_zero]
        dsimp only [a] at hsub_ph
        rw [hsub_ph]
        calc ‖∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) *
                (ph (K + 1 + q * P + r) - ph (K + 1 + q * P))‖
            ≤ ∑ r ∈ Finset.range P, ‖(Δcard n (K + 1 + q * P + r) : ℂ) *
                (ph (K + 1 + q * P + r) - ph (K + 1 + q * P))‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range P, 6 * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [Finset.mem_range] at hr
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have hΔ : |Δcard n (K + 1 + q * P + r)| ≤ 6 := by
                have h1 := hΔcard_bd n hn.1 (K + 1 + q * P + r) (by omega)
                have h2 : ((3 : ℝ) / 4) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
              exact mul_le_mul hΔ (hph_lip (K + 1 + q * P) (by omega) r hr) (norm_nonneg _) (by norm_num)
          _ = 6 * (P : ℝ) * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hrem_bd : ‖∑ r ∈ Finset.range R_rem,
          (Δcard n (K + 1 + Q_blk * P + r) : ℂ) * ph (K + 1 + Q_blk * P + r)‖ ≤
          (P : ℝ) / ((K : ℝ) + 1) := by
        calc ‖∑ r ∈ Finset.range R_rem,
                (Δcard n (K + 1 + Q_blk * P + r) : ℂ) * ph (K + 1 + Q_blk * P + r)‖
            ≤ ∑ r ∈ Finset.range R_rem, ‖(Δcard n (K + 1 + Q_blk * P + r) : ℂ) *
                ph (K + 1 + Q_blk * P + r)‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ Finset.range R_rem, 6 / (12 * ((K : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              dsimp only [ph]
              rw [norm_div, dyadicPhase_norm, Complex.norm_natCast]
              have hΔ : |Δcard n (K + 1 + Q_blk * P + r)| ≤ 6 := by
                have h1 := hΔcard_bd n hn.1 (K + 1 + Q_blk * P + r) (by omega)
                have h2 : ((3 : ℝ) / 4) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
                linarith
              have hge : 12 * ((K : ℝ) + 1) ≤ (test28YPt (K + 1 + Q_blk * P + r) : ℝ) := by
                unfold test28YPt; push_cast
                have hnn : (0 : ℝ) ≤ (Q_blk : ℝ) * (P : ℝ) + (r : ℝ) := by positivity
                linarith [test28H_pos_43a]
              have hdiv := one_div_le_one_div_of_le (by positivity) hge
              calc |Δcard n (K + 1 + Q_blk * P + r)| * (1 / (test28YPt (K + 1 + Q_blk * P + r) : ℝ))
                  ≤ 6 * (1 / (12 * ((K : ℝ) + 1))) := mul_le_mul hΔ hdiv (by positivity) (by norm_num)
                _ = 6 / (12 * ((K : ℝ) + 1)) := by ring
          _ = (R_rem : ℝ) * (6 / (12 * ((K : ℝ) + 1))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (P : ℝ) / ((K : ℝ) + 1) := by
              have hR_lt : (R_rem : ℝ) ≤ (P : ℝ) := by
                dsimp only [R_rem]; exact_mod_cast (Nat.mod_lt (M - K) hP_pos).le
              have : (R_rem : ℝ) * (6 / (12 * ((K : ℝ) + 1))) ≤ (P : ℝ) * (1 / ((K : ℝ) + 1)) := by
                have h6 : 6 / (12 * ((K : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
                exact mul_le_mul hR_lt h6 (by positivity) (by positivity)
              have hP_eq : (P : ℝ) * (1 / ((K : ℝ) + 1)) = (P : ℝ) / ((K : ℝ) + 1) := by ring
              linarith
      have hQP_le : (Q_blk : ℝ) * (P : ℝ) ≤ (K : ℝ) + 1 := by
        have h1 : Q_blk * P ≤ K + 1 := by omega
        exact_mod_cast h1
      calc ‖(∑ q ∈ Finset.range Q_blk,
              ∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r)) +
            (∑ r ∈ Finset.range R_rem,
              (Δcard n (K + 1 + Q_blk * P + r) : ℂ) * ph (K + 1 + Q_blk * P + r))‖
          ≤ (∑ q ∈ Finset.range Q_blk,
              ‖∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r)‖) +
            ‖∑ r ∈ Finset.range R_rem,
              (Δcard n (K + 1 + Q_blk * P + r) : ℂ) * ph (K + 1 + Q_blk * P + r)‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_sum_le _ _) le_rfl)
        _ ≤ (Q_blk : ℝ) * (6 * (P : ℝ) * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2))) +
            (P : ℝ) / ((K : ℝ) + 1) := by
            refine add_le_add ?_ hrem_bd
            calc ∑ q ∈ Finset.range Q_blk,
                    ‖∑ r ∈ Finset.range P, (Δcard n (K + 1 + q * P + r) : ℂ) * ph (K + 1 + q * P + r)‖
                ≤ ∑ _q ∈ Finset.range Q_blk,
                    6 * (P : ℝ) * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (12 * ((K : ℝ) + 1) ^ 2)) :=
                  Finset.sum_le_sum hblk_bd
              _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((Q_blk : ℝ) * (P : ℝ) / ((K : ℝ) + 1)) *
              ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (2 * ((K : ℝ) + 1))) + (P : ℝ) / ((K : ℝ) + 1) := by
            field_simp [(show (K : ℝ) + 1 ≠ 0 by positivity)]; ring
        _ ≤ 1 * ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (2 * ((K : ℝ) + 1))) + (P : ℝ) / ((K : ℝ) + 1) := by
            have hq1 : (Q_blk : ℝ) * (P : ℝ) / ((K : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hQP_le
            exact add_le_add (mul_le_mul_of_nonneg_right hq1 (by positivity)) le_rfl
        _ ≤ ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1) := by
            rw [one_mul]
            have h1 : (1 + |dyadicFreq ℓ|) * (P : ℝ) / (2 * ((K : ℝ) + 1)) + (P : ℝ) / ((K : ℝ) + 1) =
                (P : ℝ) * (3 / 2 + (1 / 2) * |dyadicFreq ℓ|) / ((K : ℝ) + 1) := by
              field_simp [(show (K : ℝ) + 1 ≠ 0 by positivity)]; ring
            rw [h1]
            exact div_le_div_of_nonneg_right
              (mul_le_mul hP_le (by linarith [abs_nonneg (dyadicFreq ℓ)]) (by positivity) (by positivity))
              (by positivity)
    have hK2_lt := hK₂ K hK2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hK2_lt
    calc ‖∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n *
            ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m‖
        ≤ ∑ n ∈ Finset.Ico 1 N, ‖(omegaPhase ℓ) ^ n *
            ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico 1 N, ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
          exact hper_n n hn
      _ = ((N - 1 : ℕ) : ℝ) * (((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ((N : ℝ) * ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|)) / ((K : ℝ) + 1) := by
          have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          have hmul := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1))
          have hEq : (N : ℝ) * (((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|) / ((K : ℝ) + 1)) =
              ((N : ℝ) * ((3 : ℝ) ^ N) * (20 + 20 * |dyadicFreq ℓ|)) / ((K : ℝ) + 1) := by ring
          linarith
      _ < ε / 3 := hK2_lt
  -- Bound 2: Cardinality tail `n ≥ N` < ε / 3!
  have hB2 : ‖∑ m ∈ Finset.Icc (K + 1) M,
        (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m‖ < ε / 3 := by
    have hgeom34 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    have hpt : ∀ m ∈ Finset.Icc (K + 1) M,
        ‖∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)‖ ≤ 24 * ((3 : ℝ) / 4) ^ N := by
      intro m hm
      have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
      have hdom : Summable (fun k : ℕ => (6 * ((3 : ℝ) / 4) ^ N) * ((3 : ℝ) / 4) ^ k) :=
        hgeom34.summable.mul_left _
      have hle : ∀ k : ℕ, ‖(omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)‖ ≤
          (6 * ((3 : ℝ) / 4) ^ N) * ((3 : ℝ) / 4) ^ k := by
        intro k
        rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := hΔcard_bd (k + N) (by omega) m hm1
        rw [pow_add] at h1; linarith
      have hns : Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)‖) :=
        hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      calc ‖∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)‖
          ≤ ∑' k : ℕ, ‖(omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' k : ℕ, (6 * ((3 : ℝ) / 4) ^ N) * ((3 : ℝ) / 4) ^ k := Summable.tsum_le_tsum hle hns hdom
        _ = (6 * ((3 : ℝ) / 4) ^ N) * (1 - (3 : ℝ) / 4)⁻¹ := (hgeom34.mul_left _).tsum_eq
        _ = 24 * ((3 : ℝ) / 4) ^ N := by norm_num; ring
    calc ‖∑ m ∈ Finset.Icc (K + 1) M,
            (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m‖
        ≤ ∑ m ∈ Finset.Icc (K + 1) M,
            ‖(∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc (K + 1) M, (24 * ((3 : ℝ) / 4) ^ N) * (1 / (test28YPt m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [norm_mul]; dsimp only [ph]; rw [norm_div, dyadicPhase_norm, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hpt m hm) (by positivity)
      _ = (24 * ((3 : ℝ) / 4) ^ N) * ∑ m ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (test28YPt m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (24 * ((3 : ℝ) / 4) ^ N) * 1 := mul_le_mul_of_nonneg_left hsum_inv_le1 (by positivity)
      _ < ε / 3 := by linarith [show 0 < ((3 : ℝ) / 4) ^ N by positivity]
  -- Bound 3: Ray holes across ALL `n ≥ 0` using `test28StepInterval_sum_add_43a` < ε / 3!
  have hB3 : ‖∑ m ∈ Finset.Icc (K + 1) M,
        (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
          ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m‖ < ε / 3 := by
    let Hterm : ℕ → ℕ → ℝ := fun r m =>
      ((3 : ℝ) / 4) ^ (r + 1) *
        (test28RayHoleCount (test28InvPair r m).1 (test28InvPair r m).2 : ℝ)
    have hH_summ : ∀ m ∈ Finset.Icc (K + 1) M, Summable (fun r : ℕ => Hterm r m) := by
      intro m hm
      have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
      have hgeomγ := (summable_geometric_of_lt_one hγ_pos.le hγ_lt1).mul_left
        (200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32))
      refine hgeomγ.of_nonneg_of_le (fun _ => by dsimp only [Hterm]; positivity) fun r => ?_
      dsimp only [Hterm]
      have hbk := test28InvPair_bounds_43a r m (Or.inl hm1)
      have hh := test28RayHoleCount_le_43a hbk.1 hbk.2.1
      have hY_le : 2 * (test28YPt (test28InvPair r m).2 : ℝ) / (test28H : ℝ) ≤
          2 * ((4 : ℝ) / 3) ^ r * ((test28YPt m : ℝ) / (test28H : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hbk.2.2 (by norm_num : (0 : ℝ) ≤ 2)
        have hdiv := div_le_div_of_nonneg_right this test28H_pos_43a.le
        linarith [show 2 * (((4 : ℝ) / 3) ^ r * (test28YPt m : ℝ)) / (test28H : ℝ) =
          2 * ((4 : ℝ) / 3) ^ r * ((test28YPt m : ℝ) / (test28H : ℝ)) by ring]
      have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 2 := by
        have : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using this
      have hrp_split : (2 * ((4 : ℝ) / 3) ^ r * ((test28YPt m : ℝ) / (test28H : ℝ))) ^ ((1 : ℝ) / 32) =
          (2 : ℝ) ^ ((1 : ℝ) / 32) * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) *
            ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
      have hpow_comb : ((3 : ℝ) / 4) ^ r * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) = γ ^ r := by
        dsimp only [γ]
        have h1 : (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) = (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) ^ r := by
          rw [← Real.rpow_natCast ((4 : ℝ) / 3) r, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) r, ← Real.rpow_mul (by norm_num)]
          have hinv : ((4 : ℝ) / 3) = ((3 : ℝ) / 4)⁻¹ := by norm_num
          rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [h1, ← mul_pow]; congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one ((3 : ℝ) / 4)]
        rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
      have h34_le : ((3 : ℝ) / 4) ^ r ≤ γ ^ r := by
        refine pow_le_pow_left₀ (by norm_num) ?_ r
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (31 : ℝ) / 32 ≤ 1)
        simpa using this
      have hrp_ge1 : 1 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) :=
        Real.one_le_rpow ((one_le_div test28H_pos_43a).mpr (by unfold test28YPt; push_cast; linarith)) (by norm_num)
      have hhh : (test28RayHoleCount (test28InvPair r m).1 (test28InvPair r m).2 : ℝ) ≤
          256 * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1 := by
        have h1 := Real.rpow_le_rpow (by positivity) hY_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
        rw [hrp_split] at h1
        have hnn : 0 ≤ (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
          positivity
        nlinarith only [hh, h1, h2_le, hnn]
      rw [pow_succ']
      calc ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ r *
              (test28RayHoleCount (test28InvPair r m).1 (test28InvPair r m).2 : ℝ)
          ≤ ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ r *
              (256 * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1) :=
            mul_le_mul_of_nonneg_left hhh (by positivity)
        _ = 192 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) *
              (((3 : ℝ) / 4) ^ r * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32)) + (3 / 4) * ((3 : ℝ) / 4) ^ r := by ring
        _ = 192 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ r + (3 / 4) * ((3 : ℝ) / 4) ^ r := by
            rw [hpow_comb]
        _ ≤ 200 * ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ r := by
            have h1 : ((3 : ℝ) / 4) ^ r ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ r :=
              le_trans h34_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hrp_ge1 (pow_nonneg hγ_pos.le r))
            have hnn : 0 ≤ ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * γ ^ r := by positivity
            linarith
    have hpt_hole : ∀ m ∈ Finset.Icc (K + 1) M,
        ‖-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
          ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)‖ ≤
        2 * ∑' r : ℕ, Hterm r m := by
      intro m hm
      have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
      have hHs := hH_summ m hm
      have hH0 : Hterm 0 m = ((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) := by
        dsimp only [Hterm]; unfold test28InvPair; simp [show m ≠ 0 by omega]
      have hΔle : ∀ k : ℕ, ‖(omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)‖ ≤
          Hterm k m + Hterm (k + 1) m := by
        intro k
        rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [Δhole, Hterm]; rw [Nat.add_sub_cancel]
        have ha : 0 ≤ ((3 : ℝ) / 4) ^ (k + 1) *
            (test28RayHoleCount (test28InvPair k m).1 (test28InvPair k m).2 : ℝ) := by positivity
        have hb : 0 ≤ ((3 : ℝ) / 4) ^ (k + 1 + 1) *
            (test28RayHoleCount (test28InvPair (k + 1) m).1 (test28InvPair (k + 1) m).2 : ℝ) := by positivity
        rw [abs_le]; constructor <;> linarith
      have hdom : Summable (fun k : ℕ => Hterm k m + Hterm (k + 1) m) :=
        hHs.add (hHs.comp_injective (add_left_injective 1))
      have hns : Summable (fun k : ℕ => ‖(omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)‖) :=
        hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hΔle
      have h1 : ‖-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ)‖ = Hterm 0 m := by
        rw [norm_neg, norm_mul, show ‖((3 : ℝ) / 4 : ℂ)‖ = (3 : ℝ) / 4 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hH0]
      have hshift : Hterm 0 m + ∑' k : ℕ, Hterm (k + 1) m = ∑' r : ℕ, Hterm r m :=
        hHs.tsum_eq_zero_add.symm
      have hHs1 : Summable (fun k : ℕ => Hterm (k + 1) m) :=
        hHs.comp_injective (add_left_injective 1)
      calc ‖-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
              ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)‖
          ≤ Hterm 0 m + ∑' k : ℕ, ‖(omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)‖ := by
            rw [← h1]; exact le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_tsum_le_tsum_norm hns))
        _ ≤ Hterm 0 m + ∑' k : ℕ, (Hterm k m + Hterm (k + 1) m) :=
            add_le_add le_rfl (Summable.tsum_le_tsum hΔle hns hdom)
        _ = Hterm 0 m + ((∑' k : ℕ, Hterm k m) + (∑' k : ℕ, Hterm (k + 1) m)) := by
            rw [hHs.tsum_add hHs1]
        _ = 2 * ∑' r : ℕ, Hterm r m := by linarith
    -- Interchange `∑_{m ∈ Icc (K+1) M}` with `∑'_{r : ℕ}` and collapse via `test28StepInterval_sum_add_43a`!
    have hsum_H_r : ∀ r : ℕ, ∑ m ∈ Finset.Icc (K + 1) M, Hterm r m ≤
        350 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) * γ ^ r := by
      intro r
      have hcongr : ∀ m ∈ Finset.Icc (K + 1) M, Hterm r m =
          ((3 : ℝ) / 4) ^ (r + 1) *
            (test28RayHoleCount (test28StepInterval^[r] (m, m)).1 (test28StepInterval^[r] (m, m)).2 : ℝ) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        dsimp only [Hterm]; unfold test28InvPair; simp [show m ≠ 0 by omega]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
        (test28StepInterval_sum_add_43a r (K + 1) M (by omega) hK_lt_M).2]
      -- Upper bound `p_r := test28StepInterval^[r] (K + 1, M)`:
      have hpr_bd : 1 ≤ (test28StepInterval^[r] (K + 1, M)).1 ∧
          (test28StepInterval^[r] (K + 1, M)).1 ≤ (test28StepInterval^[r] (K + 1, M)).2 ∧
          (test28YPt (test28StepInterval^[r] (K + 1, M)).2 : ℝ) ≤ ((4 : ℝ) / 3) ^ r * (test28YPt M : ℝ) := by
        clear hcongr
        induction r with
        | zero => simp [hK_lt_M]
        | succ s ihs =>
          rw [Function.iterate_succ_apply']
          have hsp := test28StepInterval_spec_43a ihs.1 ihs.2.1
          have hnat : 3 * test28YPt (test28StepInterval (test28StepInterval^[s] (K + 1, M))).2 ≤
              4 * test28YPt (test28StepInterval^[s] (K + 1, M)).2 := by
            dsimp only [test28StepInterval, test28YPt]; rw [test28H_eq_43a]; omega
          have hreal : (test28YPt (test28StepInterval (test28StepInterval^[s] (K + 1, M))).2 : ℝ) ≤
              ((4 : ℝ) / 3) * (test28YPt (test28StepInterval^[s] (K + 1, M)).2 : ℝ) := by
            have : (3 : ℝ) * (test28YPt (test28StepInterval (test28StepInterval^[s] (K + 1, M))).2 : ℝ) ≤
                4 * (test28YPt (test28StepInterval^[s] (K + 1, M)).2 : ℝ) := by exact_mod_cast hnat
            linarith
          refine ⟨hsp.1, hsp.2.1, ?_⟩
          calc _ ≤ ((4 : ℝ) / 3) * (((4 : ℝ) / 3) ^ s * (test28YPt M : ℝ)) :=
                le_trans hreal (mul_le_mul_of_nonneg_left ihs.2.2 (by positivity))
            _ = ((4 : ℝ) / 3) ^ (s + 1) * (test28YPt M : ℝ) := by rw [pow_succ']; ring
      have hh := test28RayHoleCount_le_43a hpr_bd.1 hpr_bd.2.1
      have hYM_div : 2 * (test28YPt M : ℝ) / (test28H : ℝ) ≤ 6 * ((K : ℝ) + 1) := by
        rw [div_le_iff₀ test28H_pos_43a]
        have hnat : 2 * test28YPt M ≤ 6 * (K + 1) * test28H := by
          unfold test28YPt; rw [test28H_eq_43a]
          have h1 : 12 * M ≤ 24 * K := by omega
          have h2 : 24 * K ≤ 2 * (K + 1) * (12 * test28B + 1) := by
            have h24 : 24 ≤ 2 * (12 * test28B + 1) := by omega
            have hK1 : K ≤ K + 1 := Nat.le_succ K
            calc 24 * K ≤ (2 * (12 * test28B + 1)) * (K + 1) := Nat.mul_le_mul h24 hK1
              _ = 2 * (K + 1) * (12 * test28B + 1) := by ring
          have h3 : 2 * (12 * test28B + 1) ≤ 2 * (K + 1) * (12 * test28B + 1) := by
            have h1K : 1 ≤ K + 1 := by omega
            calc 2 * (12 * test28B + 1) = 2 * 1 * (12 * test28B + 1) := by ring
              _ ≤ 2 * (K + 1) * (12 * test28B + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1K)
          have h6eq : 6 * (K + 1) * (12 * test28B + 1) = 3 * (2 * (K + 1) * (12 * test28B + 1)) := by ring
          omega
        have hreal : (2 : ℝ) * (test28YPt M : ℝ) ≤ 6 * ((K : ℝ) + 1) * (test28H : ℝ) := by exact_mod_cast hnat
        linarith
      have harg_le : 2 * (test28YPt (test28StepInterval^[r] (K + 1, M)).2 : ℝ) / (test28H : ℝ) ≤
          6 * ((4 : ℝ) / 3) ^ r * ((K : ℝ) + 1) := by
        have h1 := mul_le_mul_of_nonneg_left hpr_bd.2.2 (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := div_le_div_of_nonneg_right h1 test28H_pos_43a.le
        have h3 : 2 * (((4 : ℝ) / 3) ^ r * (test28YPt M : ℝ)) / (test28H : ℝ) =
            ((4 : ℝ) / 3) ^ r * (2 * (test28YPt M : ℝ) / (test28H : ℝ)) := by ring
        have h4 := mul_le_mul_of_nonneg_left hYM_div (by positivity : 0 ≤ ((4 : ℝ) / 3) ^ r)
        linarith
      have h6_le : (6 : ℝ) ^ ((1 : ℝ) / 32) ≤ 3 := by
        have h1 : (6 : ℝ) ^ ((1 : ℝ) / 32) ≤ (9 : ℝ) ^ ((1 : ℝ) / 2) :=
          le_trans (Real.rpow_le_rpow (by norm_num) (by norm_num : (6 : ℝ) ≤ 9) (by norm_num))
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        have h2 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
          rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hpow_comb : ((3 : ℝ) / 4) ^ r * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) = γ ^ r := by
        dsimp only [γ]
        have h1 : (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) = (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) ^ r := by
          rw [← Real.rpow_natCast ((4 : ℝ) / 3) r, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (((3 : ℝ) / 4) ^ (-(1 : ℝ) / 32)) r, ← Real.rpow_mul (by norm_num)]
          have hinv : ((4 : ℝ) / 3) = ((3 : ℝ) / 4)⁻¹ := by norm_num
          rw [hinv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [h1, ← mul_pow]; congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one ((3 : ℝ) / 4)]
        rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
      have h34_le : ((3 : ℝ) / 4) ^ r ≤ γ ^ r := by
        refine pow_le_pow_left₀ (by norm_num) ?_ r
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (31 : ℝ) / 32 ≤ 1)
        simpa using this
      have hKrp_ge1 : 1 ≤ ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by norm_num)
      have hhh : (test28RayHoleCount (test28StepInterval^[r] (K + 1, M)).1
            (test28StepInterval^[r] (K + 1, M)).2 : ℝ) ≤
          384 * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) + 1 := by
        have h1 := Real.rpow_le_rpow (by positivity) harg_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at h1
        have hnn : 0 ≤ (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) := by positivity
        nlinarith only [hh, h1, h6_le, hnn]
      rw [pow_succ']
      calc ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ r *
              (test28RayHoleCount (test28StepInterval^[r] (K + 1, M)).1
                (test28StepInterval^[r] (K + 1, M)).2 : ℝ)
          ≤ ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ r *
              (384 * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) + 1) :=
            mul_le_mul_of_nonneg_left hhh (by positivity)
        _ = 288 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) *
              (((3 : ℝ) / 4) ^ r * (((4 : ℝ) / 3) ^ r) ^ ((1 : ℝ) / 32)) + (3 / 4) * ((3 : ℝ) / 4) ^ r := by ring
        _ = 288 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) * γ ^ r + (3 / 4) * ((3 : ℝ) / 4) ^ r := by rw [hpow_comb]
        _ ≤ 350 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) * γ ^ r := by
            have h1 : ((3 : ℝ) / 4) ^ r ≤ ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) * γ ^ r :=
              le_trans h34_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKrp_ge1 (pow_nonneg hγ_pos.le r))
            have hnn : 0 ≤ ((K : ℝ) + 1) ^ ((1 : ℝ) / 32) * γ ^ r := by positivity
            linarith
    have hK1_lt := hK₁ K hK1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hK1_lt
    have hgeomγ := hasSum_geometric_of_lt_one hγ_pos.le hγ_lt1
    have hinv_le : (1 - γ)⁻¹ ≤ 128 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
    calc ‖∑ m ∈ Finset.Icc (K + 1) M,
            (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
              ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m‖
        ≤ ∑ m ∈ Finset.Icc (K + 1) M,
            (2 * ∑' r : ℕ, Hterm r m) * (1 / (12 * ((K : ℝ) + 1))) := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          rw [norm_mul]; dsimp only [ph]; rw [norm_div, dyadicPhase_norm, Complex.norm_natCast]
          have hge : 12 * ((K : ℝ) + 1) ≤ (test28YPt m : ℝ) := by
            rw [Finset.mem_Icc] at hm; unfold test28YPt; push_cast
            have : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
            linarith [test28H_pos_43a]
          exact mul_le_mul (hpt_hole m hm) (one_div_le_one_div_of_le (by positivity) hge)
            (by positivity) (by positivity)
      _ = (2 / (12 * ((K : ℝ) + 1))) * ∑' r : ℕ, ∑ m ∈ Finset.Icc (K + 1) M, Hterm r m := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, ← Summable.tsum_finsetSum hH_summ]; ring
      _ ≤ (2 / (12 * ((K : ℝ) + 1))) * ∑' r : ℕ, (350 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32)) * γ ^ r := by
          refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hsum_H_r
            (summable_sum hH_summ) (hgeomγ.summable.mul_left _)) (by positivity)
      _ = (2 / (12 * ((K : ℝ) + 1))) * ((350 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32)) * (1 - γ)⁻¹) := by
          rw [(hgeomγ.mul_left _).tsum_eq]
      _ ≤ (2 / (12 * ((K : ℝ) + 1))) * ((350 * ((K : ℝ) + 1) ^ ((1 : ℝ) / 32)) * 128) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (by positivity)
      _ = (2 * 350 * 128 / 12) * (((K : ℝ) + 1) ^ ((1 : ℝ) / 32) / ((K : ℝ) + 1)) := by
          field_simp [(show (K : ℝ) + 1 ≠ 0 by positivity)]
      _ = (2 * 350 * 128 / 12) * ((K : ℝ) + 1) ^ (-(31 : ℝ) / 32) := by
          congr 1
          have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          conv_lhs => arg 2; rw [← Real.rpow_one ((K : ℝ) + 1)]
          rw [← Real.rpow_sub hpos]; congr 1; norm_num
      _ ≤ 100000 * ((K : ℝ) + 1) ^ (-(31 : ℝ) / 32) := by
          have hnn : 0 ≤ ((K : ℝ) + 1) ^ (-(31 : ℝ) / 32) := by positivity
          linarith
      _ < ε / 3 := hK1_lt
  calc ‖(∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n *
            ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m) +
          (∑ m ∈ Finset.Icc (K + 1) M,
            (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m) +
          (∑ m ∈ Finset.Icc (K + 1) M,
            (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
              ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m)‖
      ≤ ‖∑ n ∈ Finset.Ico 1 N, (omegaPhase ℓ) ^ n *
            ∑ m ∈ Finset.Icc (K + 1) M, (Δcard n m : ℂ) * ph m‖ +
        ‖∑ m ∈ Finset.Icc (K + 1) M,
            (∑' k : ℕ, (omegaPhase ℓ) ^ (k + N) * (Δcard (k + N) m : ℂ)) * ph m‖ +
        ‖∑ m ∈ Finset.Icc (K + 1) M,
            (-(((3 : ℝ) / 4) * (test28RayHoleCount m m : ℝ) : ℂ) +
              ∑' k : ℕ, (omegaPhase ℓ) ^ (k + 1) * (Δhole (k + 1) m : ℂ)) * ph m‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma test28_hole_inv_sum_43a :
    Summable (fun k : ℕ => (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ)) ∧
    (∑' k : ℕ, (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ)) ≤
      512 / (test28H : ℝ) := by
  have hB_ge := test28B_ge_43a
  have ⟨hW_summ, hW_le⟩ := sum_inv_test28W_le_43a
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) ≤ 512 / (test28H : ℝ) := by
    intro K
    -- Each ray point `r_j` contributing to `hole(k+1, k+1)` lies in `[16(B+k+1)-13, 16(B+k+1)+1]`
    -- and satisfies `2 / r_j ≥ 1 / y_{k+1}`!
    let S : ℕ → Finset ℕ := fun k =>
      (Finset.Icc (16 * (test28B + (k + 1)) - 13) (16 * (test28B + (k + 1)) + 1)).filter
        (fun x => x % 2 = 1 ∧ ∃ j : ℕ, test28Ray j = x)
    have hterm_le : ∀ k ∈ Finset.range K,
        (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) ≤
        ∑ x ∈ S k, (2 : ℝ) / (x : ℝ) := by
      intro k _
      have hcard_eq : (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) =
          ∑ _x ∈ S k, (1 : ℝ) / (test28YPt (k + 1) : ℝ) := by
        unfold test28RayHoleCount; rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_eq]
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hy_pos : (0 : ℝ) < (test28YPt (k + 1) : ℝ) := by unfold test28YPt; push_cast; linarith [test28H_pos_43a]
      rw [div_le_div_iff₀ hy_pos hx_pos]
      have hnat : x ≤ 2 * test28YPt (k + 1) := by unfold test28YPt; rw [test28H_eq_43a]; omega
      have hreal : (x : ℝ) ≤ 2 * (test28YPt (k + 1) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint S := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hxa hxb
      omega
    let U : Finset ℕ := (Finset.range K).biUnion S
    -- Every `x ∈ U` is `test28Ray j` for a unique `j`!
    have hU_sub : ∀ x ∈ U, ∃ j : ℕ, test28Ray j = x := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨k, _, hxk⟩ := hx
      exact (Finset.mem_filter.mp hxk).2.2
    let J : ℕ := U.sup (fun x => if h : ∃ j : ℕ, test28Ray j = x then Classical.choose h else 0) + 1
    have hU_img : U ⊆ (Finset.range J).image test28Ray := by
      intro x hx
      obtain ⟨j, hj⟩ := hU_sub x hx
      have hex : ∃ j' : ℕ, test28Ray j' = x := ⟨j, hj⟩
      have hch : Classical.choose hex = j := test28Ray_injective_43a ((Classical.choose_spec hex).trans hj.symm)
      have hle : j < J := by
        dsimp only [J]
        have h1 : (if h : ∃ j' : ℕ, test28Ray j' = x then Classical.choose h else 0) ≤
            U.sup (fun y => if h : ∃ j' : ℕ, test28Ray j' = y then Classical.choose h else 0) :=
          Finset.le_sup (f := fun y => if h : ∃ j' : ℕ, test28Ray j' = y then Classical.choose h else 0) hx
        simp only [hex, ↓reduceDIte, hch] at h1
        omega
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hle, hj⟩
    calc ∑ k ∈ Finset.range K, (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ)
        ≤ ∑ k ∈ Finset.range K, ∑ x ∈ S k, (2 : ℝ) / (x : ℝ) := Finset.sum_le_sum hterm_le
      _ = ∑ x ∈ U, (2 : ℝ) / (x : ℝ) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ x ∈ (Finset.range J).image test28Ray, (2 : ℝ) / (x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_img fun _ _ _ => by positivity
      _ = ∑ j ∈ Finset.range J, (2 : ℝ) / (test28Ray j : ℝ) :=
          Finset.sum_image (fun a _ b _ hab => test28Ray_injective_43a hab)
      _ ≤ ∑ j ∈ Finset.range J, (2 / (test28H : ℝ)) * (1 / test28W j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hWp := test28W_pos_43a j
          have hH_pos := test28H_pos_43a
          have hr_ge : (test28H : ℝ) * test28W j ≤ (test28Ray j : ℝ) := by
            have h1 := (test28RayQ_summable_and_bounds_43a.2.1 j).1
            have h2 := mul_le_mul_of_nonneg_right h1 hWp.le
            rwa [div_mul_cancel₀ _ hWp.ne'] at h2
          calc (2 : ℝ) / (test28Ray j : ℝ)
              ≤ (2 : ℝ) / ((test28H : ℝ) * test28W j) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hr_ge
            _ = (2 / (test28H : ℝ)) * (1 / test28W j) := by ring
      _ = (2 / (test28H : ℝ)) * ∑ j ∈ Finset.range J, 1 / test28W j := by rw [← Finset.mul_sum]
      _ ≤ (2 / (test28H : ℝ)) * ∑' j : ℕ, 1 / test28W j :=
          mul_le_mul_of_nonneg_left (sum_le_hasSum (Finset.range J)
            (fun j _ => by have := test28W_pos_43a j; positivity) hW_summ.hasSum) (by positivity)
      _ ≤ (2 / (test28H : ℝ)) * 256 := mul_le_mul_of_nonneg_left hW_le (by positivity)
      _ = 512 / (test28H : ℝ) := by ring
  have hsumm : Summable (fun k : ℕ => (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ)) :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpart⟩

private lemma test28Density_one_H_bound_43a :
    ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ ℓ : ℤ,
      ‖(1 - omegaPhase ℓ) * ((test28Density 1 test28H : ℂ) / (test28H : ℂ)) *
        dyadicPhase ℓ (test28H : ℝ)‖ ≤ (M1 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
  refine ⟨|test28Density 1 test28H|, abs_nonneg _, fun ℓ => ?_⟩
  rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, mul_comm]

private lemma test28Y_euler_maclaurin_and_cutoff_43a :
    test28CutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
    (∃ C_3 : ℝ, 0 < C_3 ∧ ∀ ℓ : ℤ, ℓ ≠ 0 →
      ‖test28CutoffConst ℓ‖ ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ))) := by
  have hB_ge := test28B_ge_43a
  have hH_pos := test28H_pos_43a
  have ⟨hhole_summ, hhole_le⟩ := test28_hole_inv_sum_43a
  -- Common exact limit representation of `test28CutoffConst ℓ` via `K → ∞`:
  have hcut_lim : ∀ ℓ : ℤ,
      Tendsto (fun K : ℕ =>
        (1 - omegaPhase ℓ) *
          (∑' j : ℕ, (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
            dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) +
        (1 - omegaPhase ℓ) * ((test28Density 1 test28H : ℂ) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
        (1 - omegaPhase ℓ) * ((3 / 4 : ℝ) : ℂ) *
          (∑' k : ℕ, ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
            dyadicPhase ℓ (test28YPt (k + 1) : ℝ)) +
        (6 : ℂ) * (1 - omegaPhase ℓ) *
          (∑ k ∈ Finset.Icc 1 K, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) +
        (6 : ℂ) *
          (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
            dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)))
        atTop (nhds (test28CutoffConst ℓ)) := by
    intro ℓ
    have hsplit := (test28DefectTerm_summable_and_split_43a ℓ).2.2.2
    have hray := (test28Ray_defect_tsum_43a ℓ).1
    have hY_summ := (test28DefectTerm_summable_and_split_43a ℓ).2.2.1.of_norm
    -- Along `M_K = (test28InvPair 1 K).2`, `∑_{m ∈ Icc 1 M_K} test28DefectTerm ℓ (y_m) → ∑' m, test28DefectTerm ℓ (y_{m+1})`!
    have hMK_top : Tendsto (fun K : ℕ => (test28InvPair 1 K).2) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun K hK => ?_⟩
      unfold test28InvPair test28StepInterval; simp only [show K ≠ 0 by omega, ↓reduceIte, Function.iterate_one]; omega
    have hY_lim : Tendsto (fun K : ℕ => ∑ m ∈ Finset.Icc 1 (test28InvPair 1 K).2, test28DefectTerm ℓ (test28YPt m))
        atTop (nhds (∑' m : ℕ, test28DefectTerm ℓ (test28YPt (m + 1)))) := by
      have h1 := hY_summ.hasSum.tendsto_sum_nat.comp hMK_top
      refine h1.congr fun K => ?_
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; dsimp only at hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by dsimp only; omega), by omega⟩
      · intro _ _; rfl
    have hhole_c_summ : Summable (fun k : ℕ =>
        ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28YPt (k + 1) : ℝ)) := by
      refine Summable.of_norm (hhole_summ.congr fun k => ?_)
      rw [norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    have hhole_lim : Tendsto (fun K : ℕ =>
          ∑ k ∈ Finset.Icc 1 K,
            ((test28RayHoleCount k k : ℝ) / (test28YPt k : ℝ) : ℂ) * dyadicPhase ℓ (test28YPt k : ℝ))
        atTop (nhds (∑' k : ℕ,
          ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
            dyadicPhase ℓ (test28YPt (k + 1) : ℝ))) := by
      refine hhole_c_summ.hasSum.tendsto_sum_nat.congr fun K => ?_
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hcut_eq : test28CutoffConst ℓ =
        (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) +
        (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ +
        (∑' m : ℕ, test28DefectTerm ℓ (test28YPt (m + 1))) := by
      unfold test28CutoffConst; rw [hsplit]; ring
    -- Subtract the vanishing shell mean-6 term and vanishing hole tail!
    have hcomb : Tendsto (fun K : ℕ =>
        (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) +
        (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ +
        (∑ m ∈ Finset.Icc 1 (test28InvPair 1 K).2, test28DefectTerm ℓ (test28YPt m)) -
        (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          (((1 + test28TwistedTrace ℓ (test28YPt m)) - 6) / (test28YPt m : ℂ)) *
            dyadicPhase ℓ (test28YPt m : ℝ)) +
        (1 - omegaPhase ℓ) * ((3 / 4 : ℝ) : ℂ) *
          ((∑ k ∈ Finset.Icc 1 K,
              ((test28RayHoleCount k k : ℝ) / (test28YPt k : ℝ) : ℂ) * dyadicPhase ℓ (test28YPt k : ℝ)) -
            (∑' k : ℕ,
              ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
                dyadicPhase ℓ (test28YPt (k + 1) : ℝ))))
        atTop (nhds (test28CutoffConst ℓ)) := by
      have h1 := (((tendsto_const_nhds (x := (∑' j : ℕ, test28DefectTerm ℓ (test28Ray j)) +
            (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ)).add hY_lim).sub
          (test28Y_shell_mean_six_vanishes_43a ℓ)).add
        ((hhole_lim.sub (tendsto_const_nhds (x := ∑' k : ℕ,
            ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
              dyadicPhase ℓ (test28YPt (k + 1) : ℝ)))).const_mul ((1 - omegaPhase ℓ) * ((3 / 4 : ℝ) : ℂ)))
      simpa only [sub_zero, sub_self, mul_zero, add_zero, ← hcut_eq] using h1
    refine hcomb.congr' (Filter.eventually_atTop.mpr ⟨1, fun K hK => ?_⟩)
    rw [hray, test28Y_defect_finite_telescope_43a ℓ hK]
    -- Expand `test28Density 1 (y_k) = 6 - (3/4) hole(k, k)` inside `∑_{k ∈ Icc 1 K}`!
    have hρ1_sum : ∑ k ∈ Finset.Icc 1 K,
        ((test28Density 1 (test28YPt k) : ℂ) / (test28YPt k : ℂ)) * dyadicPhase ℓ (test28YPt k : ℝ) =
        (6 : ℂ) * (∑ k ∈ Finset.Icc 1 K, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) -
        ((3 / 4 : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 K,
          ((test28RayHoleCount k k : ℝ) / (test28YPt k : ℝ) : ℂ) * dyadicPhase ℓ (test28YPt k : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [test28Density_Y_one_43a (Finset.mem_Icc.mp hk).1]; push_cast; ring
    have hshell_diff :
        (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          ((1 + test28TwistedTrace ℓ (test28YPt m)) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ)) -
        (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          (((1 + test28TwistedTrace ℓ (test28YPt m)) - 6) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ)) =
        (6 : ℂ) * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    linear_combination (1 - omegaPhase ℓ) * hρ1_sum + hshell_diff
  -- Part 1: Exact zero-frequency conservation `test28CutoffConst 0 = (1 / 2) * log (4 / 3)`!
  have hzero : test28CutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
    have hlim0 := hcut_lim 0
    have hreal_lim : Tendsto (fun K : ℕ =>
        6 * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, (1 : ℝ) / (test28YPt m : ℝ))
        atTop (nhds ((1 / 2 : ℝ) * Real.log (4 / 3))) := by
      -- Compare `12 / y_m` with `log(y_{m+1} / y_m)`: `0 ≤ 12 / y_m - log(y_{m+1}/y_m) ≤ 144 / y_m^2`!
      have hlog_step : ∀ m : ℕ, 0 ≤ 12 / (test28YPt m : ℝ) - Real.log ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ)) ∧
          12 / (test28YPt m : ℝ) - Real.log ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ)) ≤
            144 / (test28YPt m : ℝ) ^ 2 := by
        intro m
        have hy_pos : (0 : ℝ) < (test28YPt m : ℝ) := by unfold test28YPt; push_cast; linarith
        have hy1_eq : (test28YPt (m + 1) : ℝ) = (test28YPt m : ℝ) + 12 := by unfold test28YPt; push_cast; ring
        have hrat : (test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ) = 1 + 12 / (test28YPt m : ℝ) := by
          rw [hy1_eq]; field_simp [hy_pos.ne']
        have hup := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (test28YPt (m + 1) : ℝ)) hy_pos)
        have hlo := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : (0 : ℝ) < (test28YPt (m + 1) : ℝ)) hy_pos)
        have hinv : 1 - ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ))⁻¹ = 12 / (test28YPt (m + 1) : ℝ) := by
          rw [inv_div, hy1_eq]; field_simp [(show (test28YPt m : ℝ) + 12 ≠ 0 by positivity)]; ring
        have hdiff : 12 / (test28YPt m : ℝ) - 12 / (test28YPt (m + 1) : ℝ) ≤ 144 / (test28YPt m : ℝ) ^ 2 := by
          have hEq : 12 / (test28YPt m : ℝ) - 12 / (test28YPt (m + 1) : ℝ) =
              144 / ((test28YPt m : ℝ) * (test28YPt (m + 1) : ℝ)) := by
            rw [hy1_eq]; field_simp [hy_pos.ne', (show (test28YPt m : ℝ) + 12 ≠ 0 by positivity)]; ring
          rw [hEq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        constructor <;> linarith
      have hlog_ratio : Tendsto (fun K : ℕ =>
            (1 / 2 : ℝ) * Real.log ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ)))
          atTop (nhds ((1 / 2 : ℝ) * Real.log (4 / 3))) := by
        have hrat_lim : Tendsto (fun K : ℕ =>
              (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ))
            atTop (nhds ((4 : ℝ) / 3)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          refine ⟨max 1 (Nat.ceil (4 * (test28H : ℝ) / ε) + 1), fun K hK => ?_⟩
          have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
          have hM_eq : (test28InvPair 1 K).2 = (test28B + 4 * K) / 3 := by
            unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
          have hyK_pos : (0 : ℝ) < (test28YPt (K + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
          have hnum : |(test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
                ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)| ≤ (test28H : ℝ) := by
            rw [hM_eq]; unfold test28YPt
            have h3div1 : 3 * ((test28B + 4 * K) / 3) ≤ test28B + 4 * K := Nat.mul_div_le _ _
            have h3div2 : test28B + 4 * K ≤ 3 * ((test28B + 4 * K) / 3) + 2 := by omega
            have hr1 : 3 * (((test28B + 4 * K) / 3 : ℕ) : ℝ) ≤ (test28B : ℝ) + 4 * (K : ℝ) := by exact_mod_cast h3div1
            have hr2 : (test28B : ℝ) + 4 * (K : ℝ) ≤ 3 * (((test28B + 4 * K) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3div2
            have hHe : (test28H : ℝ) = 12 * (test28B : ℝ) + 1 := by exact_mod_cast test28H_eq_43a
            have hB1 : (1000000 : ℝ) ≤ (test28B : ℝ) := by exact_mod_cast hB_ge
            push_cast; rw [abs_le]; constructor <;> linarith
          rw [Real.dist_eq]
          have hEq : (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ) - 4 / 3 =
              ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) - ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)) /
                (test28YPt (K + 1) : ℝ) := by field_simp [hyK_pos.ne']
          rw [hEq, abs_div, abs_of_pos hyK_pos]
          have hK_ge : 4 * (test28H : ℝ) / ε < (K : ℝ) := by
            have h1 : Nat.ceil (4 * (test28H : ℝ) / ε) + 1 ≤ K := le_trans (le_max_right _ _) hK
            have h2 : (Nat.ceil (4 * (test28H : ℝ) / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
            linarith [Nat.le_ceil (4 * (test28H : ℝ) / ε)]
          have hyK_gt : (test28H : ℝ) / ε < (test28YPt (K + 1) : ℝ) := by
            unfold test28YPt; push_cast
            have hε_pos : (0 : ℝ) < (test28H : ℝ) / ε := div_pos hH_pos hε
            have h4eq : 4 * (test28H : ℝ) / ε = 4 * ((test28H : ℝ) / ε) := by ring
            linarith [hH_pos, hK_ge, h4eq]
          calc |(test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) - ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)| /
                  (test28YPt (K + 1) : ℝ)
              ≤ (test28H : ℝ) / (test28YPt (K + 1) : ℝ) := div_le_div_of_nonneg_right hnum hyK_pos.le
            _ < ε := by rw [div_lt_iff₀ hyK_pos]; have := (div_lt_iff₀ hε).mp hyK_gt; linarith
        exact ((Real.continuousAt_log (by norm_num)).tendsto.comp hrat_lim).const_mul _
      have herr_lim : Tendsto (fun K : ℕ =>
            6 * (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, (1 : ℝ) / (test28YPt m : ℝ)) -
            (1 / 2 : ℝ) * Real.log ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ)))
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun K : ℕ => (12 : ℝ) / ((K : ℝ) + 1)) ?_
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        filter_upwards [Filter.eventually_ge_atTop test28B] with K hKB
        have hM_eq : (test28InvPair 1 K).2 = (test28B + 4 * K) / 3 := by
          unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
        have hKM : K + 1 ≤ (test28InvPair 1 K).2 := by omega
        have htele : ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
              Real.log ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ)) =
            Real.log ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ)) := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hKM
          rw [hd]
          clear hM_eq hKM hd
          induction d with
          | zero => simp
          | succ u ihu =>
            have hIcc : Finset.Icc (K + 1) (K + 1 + (u + 1)) =
                insert (K + 1 + u + 1) (Finset.Icc (K + 1) (K + 1 + u)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ihu, show K + 1 + (u + 1) = K + 1 + u + 1 by omega]
            have hp1 : (0 : ℝ) < (test28YPt (K + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
            have hp2 : (0 : ℝ) < (test28YPt (K + 1 + u + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
            have hp3 : (0 : ℝ) < (test28YPt (K + 1 + u + 1 + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
            rw [← Real.log_mul (div_pos hp3 hp2).ne' (div_pos hp2 hp1).ne', div_mul_div_cancel₀ hp2.ne']
        have hdiff_eq : 6 * (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, (1 : ℝ) / (test28YPt m : ℝ)) -
              (1 / 2 : ℝ) * Real.log ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (test28YPt (K + 1) : ℝ)) =
            (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
              (12 / (test28YPt m : ℝ) - Real.log ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ))) := by
          rw [← htele, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [Real.norm_eq_abs, hdiff_eq, abs_of_nonneg (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun m _ => (hlog_step m).1))]
        calc (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
                (12 / (test28YPt m : ℝ) - Real.log ((test28YPt (m + 1) : ℝ) / (test28YPt m : ℝ)))
            ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, 144 / (test28YPt m : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => (hlog_step m).2) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * ∑ _m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, 144 / (12 * ((K : ℝ) + 1)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by norm_num)
              have hge : 12 * ((K : ℝ) + 1) ≤ (test28YPt m : ℝ) := by
                rw [Finset.mem_Icc] at hm; unfold test28YPt; push_cast
                have hmK : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm.1
                linarith
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
          _ = (1 / 2 : ℝ) * (((test28InvPair 1 K).2 - K : ℕ) : ℝ) * (144 / (12 * ((K : ℝ) + 1)) ^ 2) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show (test28InvPair 1 K).2 + 1 - (K + 1) =
                (test28InvPair 1 K).2 - K by omega]; ring
          _ ≤ 12 / ((K : ℝ) + 1) := by
              have hleK : (((test28InvPair 1 K).2 - K : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
                exact_mod_cast (show (test28InvPair 1 K).2 - K ≤ K + 1 by omega)
              calc (1 / 2 : ℝ) * (((test28InvPair 1 K).2 - K : ℕ) : ℝ) * (144 / (12 * ((K : ℝ) + 1)) ^ 2)
                  ≤ (1 / 2 : ℝ) * ((K : ℝ) + 1) * (144 / (12 * ((K : ℝ) + 1)) ^ 2) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleK (by norm_num)) (by positivity)
                _ = (1 / 2 : ℝ) / ((K : ℝ) + 1) := by field_simp [(show (K : ℝ) + 1 ≠ 0 by positivity)]; ring
                _ ≤ 12 / ((K : ℝ) + 1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      simpa using (herr_lim.add hlog_ratio)
    have hlim0' : Tendsto (fun K : ℕ =>
        (((6 * ∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2, (1 : ℝ) / (test28YPt m : ℝ) : ℝ)) : ℂ))
        atTop (nhds (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal_lim
    refine tendsto_nhds_unique (hlim0.congr fun K => ?_) hlim0'
    rw [omegaPhase_zero, sub_self]
    simp only [zero_mul, mul_zero, sub_zero, add_zero, zero_add, dyadicPhase_zero, one_div]
    push_cast; rfl
  -- Part 2: Cutoff bound for all `ℓ ≠ 0`: `‖test28CutoffConst ℓ‖ ≤ C_3 * ‖1 - ω_ℓ‖ * log (2 + |ℓ|)`!
  have hnonzero : ∃ C_3 : ℝ, 0 < C_3 ∧ ∀ ℓ : ℤ, ℓ ≠ 0 →
      ‖test28CutoffConst ℓ‖ ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) := by
    obtain ⟨M1, hM1_nn, hM1_bd⟩ := test28Density_one_H_bound_43a
    let C_3 : ℝ := 768 / (test28H : ℝ) + M1 / (test28H : ℝ) +
      384 / (test28H : ℝ) + 200
    refine ⟨C_3, by positivity, fun ℓ hℓ => ?_⟩
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hτ_ne : dyadicFreq ℓ ≠ 0 := by
      unfold dyadicFreq
      have hℓr : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℓr) hlog2_pos.ne'
    have hτ_abs_ge1 : (1 : ℝ) ≤ |dyadicFreq ℓ| := by
      unfold dyadicFreq
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos]
      have hℓ1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast (Int.one_le_abs hℓ)
      have h2pi : Real.log 2 ≤ 2 * Real.pi := by linarith only [Real.log_two_lt_d9, Real.pi_gt_three]
      rw [le_div_iff₀ hlog2_pos]; nlinarith only [hℓ1, h2pi, Real.pi_pos]
    have hτ_abs_le : |dyadicFreq ℓ| ≤ 10 * (ℓ.natAbs : ℝ) := by
      unfold dyadicFreq
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hlog2_pos, show |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      rw [div_le_iff₀ hlog2_pos]
      have hnn : (0 : ℝ) ≤ (ℓ.natAbs : ℝ) := Nat.cast_nonneg _
      nlinarith only [hpi_lt, hlog2_gt, hnn]
    -- Antiderivative `F_ℓ(u) = dyadicPhase ℓ u / (I * τ_ℓ)` and its Euler–Maclaurin step error:
    let F : ℝ → ℂ := fun u => dyadicPhase ℓ u / (Complex.I * (dyadicFreq ℓ : ℂ))
    have hEM_step : ∀ m : ℕ, 1 ≤ m →
        ‖(12 : ℂ) * (dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
          (F (test28YPt (m + 1) : ℝ) - F (test28YPt m : ℝ))‖ ≤
        144 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2 := by
      intro m _
      have hy_pos : (0 : ℝ) < (test28YPt m : ℝ) := by unfold test28YPt; push_cast; linarith
      have hy1_eq : (test28YPt (m + 1) : ℝ) = (test28YPt m : ℝ) + 12 := by unfold test28YPt; push_cast; ring
      have hderiv : ∀ u ∈ Set.uIcc (test28YPt m : ℝ) (test28YPt (m + 1) : ℝ),
          HasDerivAt F (dyadicPhase ℓ u / (u : ℂ)) u := by
        intro u hu
        have hu_pos : 0 < u := by
          rw [Set.uIcc_of_le (by linarith : (test28YPt m : ℝ) ≤ (test28YPt (m + 1) : ℝ))] at hu
          linarith [hu.1]
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((dyadicFreq ℓ * Real.log t : ℝ) : ℂ))
            (Complex.I * ((dyadicFreq ℓ * u⁻¹ : ℝ) : ℂ)) u := by
          have hlog : HasDerivAt (fun t : ℝ => dyadicFreq ℓ * Real.log t) (dyadicFreq ℓ * u⁻¹) u :=
            (Real.hasDerivAt_log hu_pos.ne').const_mul _
          exact hlog.ofReal_comp.const_mul Complex.I
        have h2 : HasDerivAt (fun t : ℝ => dyadicPhase ℓ t)
            (Complex.I * ((dyadicFreq ℓ * u⁻¹ : ℝ) : ℂ) * dyadicPhase ℓ u) u := by
          have := h1.cexp; simpa only [dyadicPhase, cPhase, mul_comm] using this
        have h3 := h2.div_const (Complex.I * (dyadicFreq ℓ : ℂ))
        convert h3 using 1
        have hτc : (dyadicFreq ℓ : ℂ) ≠ 0 := by exact_mod_cast hτ_ne
        have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
        push_cast; field_simp [Complex.I_ne_zero, hτc, huc]
      have hcont : ContinuousOn (fun u : ℝ => dyadicPhase ℓ u / (u : ℂ))
          (Set.uIcc (test28YPt m : ℝ) (test28YPt (m + 1) : ℝ)) := by
        intro u hu
        have hu_pos : 0 < u := by
          rw [Set.uIcc_of_le (by linarith : (test28YPt m : ℝ) ≤ (test28YPt (m + 1) : ℝ))] at hu
          linarith [hu.1]
        have h1 : ContinuousAt (fun t : ℝ => dyadicPhase ℓ t) u := by
          unfold dyadicPhase cPhase
          exact (Complex.continuous_exp.continuousAt).comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_const.mul (Real.continuousAt_log hu_pos.ne'))))
        exact (h1.div Complex.continuous_ofReal.continuousAt (by exact_mod_cast hu_pos.ne')).continuousWithinAt
      have hFTC : ∫ u in (test28YPt m : ℝ)..(test28YPt (m + 1) : ℝ), dyadicPhase ℓ u / (u : ℂ) =
          F (test28YPt (m + 1) : ℝ) - F (test28YPt m : ℝ) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      have hconst : ∫ _u in (test28YPt m : ℝ)..(test28YPt (m + 1) : ℝ),
            dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ) =
          (12 : ℂ) * (dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) := by
        rw [intervalIntegral.integral_const, Complex.real_smul, hy1_eq]; push_cast; ring
      rw [← hFTC, ← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable]
      have hbd : ∀ u ∈ Set.uIoc (test28YPt m : ℝ) (test28YPt (m + 1) : ℝ),
          ‖dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ) - dyadicPhase ℓ u / (u : ℂ)‖ ≤
          12 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2 := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith : (test28YPt m : ℝ) ≤ (test28YPt (m + 1) : ℝ))] at hu
        have hu_pos : 0 < u := lt_trans hy_pos hu.1
        have hsp : dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ) - dyadicPhase ℓ u / (u : ℂ) =
            (dyadicPhase ℓ (test28YPt m : ℝ) - dyadicPhase ℓ u) / (u : ℂ) +
            dyadicPhase ℓ (test28YPt m : ℝ) * ((1 : ℂ) / (test28YPt m : ℂ) - (1 : ℂ) / (u : ℂ)) := by ring
        rw [hsp]
        have h1 : ‖(dyadicPhase ℓ (test28YPt m : ℝ) - dyadicPhase ℓ u) / (u : ℂ)‖ ≤
            12 * |dyadicFreq ℓ| / (test28YPt m : ℝ) ^ 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
          have hpd : dyadicPhase ℓ (test28YPt m : ℝ) - dyadicPhase ℓ u =
              -(dyadicPhase ℓ (test28YPt m : ℝ) *
                (cPhase (dyadicFreq ℓ * Real.log (u / (test28YPt m : ℝ))) - 1)) := by
            unfold dyadicPhase
            rw [Real.log_div hu_pos.ne' hy_pos.ne', mul_sub, mul_sub, ← cPhase_add_43a, mul_one]
            have : dyadicFreq ℓ * Real.log (test28YPt m : ℝ) +
                (dyadicFreq ℓ * Real.log u - dyadicFreq ℓ * Real.log (test28YPt m : ℝ)) =
                dyadicFreq ℓ * Real.log u := by ring
            rw [this]; ring
          rw [hpd, norm_neg, norm_mul, dyadicPhase_norm, one_mul]
          have hlnn : 0 ≤ Real.log (u / (test28YPt m : ℝ)) :=
            Real.log_nonneg ((one_le_div hy_pos).mpr hu.1.le)
          have hlle : Real.log (u / (test28YPt m : ℝ)) ≤ 12 / (test28YPt m : ℝ) := by
            have := Real.log_le_sub_one_of_pos (div_pos hu_pos hy_pos)
            have h2 : u / (test28YPt m : ℝ) - 1 = (u - (test28YPt m : ℝ)) / (test28YPt m : ℝ) := by
              field_simp [hy_pos.ne']
            have h3 : (u - (test28YPt m : ℝ)) / (test28YPt m : ℝ) ≤ 12 / (test28YPt m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [hu.2]) hy_pos.le
            linarith
          have hc : ‖cPhase (dyadicFreq ℓ * Real.log (u / (test28YPt m : ℝ))) - 1‖ ≤
              |dyadicFreq ℓ| * (12 / (test28YPt m : ℝ)) := by
            calc _ ≤ |dyadicFreq ℓ * Real.log (u / (test28YPt m : ℝ))| := norm_cPhase_sub_one_le_43a _
              _ = |dyadicFreq ℓ| * Real.log (u / (test28YPt m : ℝ)) := by rw [abs_mul, abs_of_nonneg hlnn]
              _ ≤ |dyadicFreq ℓ| * (12 / (test28YPt m : ℝ)) := mul_le_mul_of_nonneg_left hlle (abs_nonneg _)
          calc ‖cPhase (dyadicFreq ℓ * Real.log (u / (test28YPt m : ℝ))) - 1‖ / u
              ≤ (|dyadicFreq ℓ| * (12 / (test28YPt m : ℝ))) / (test28YPt m : ℝ) :=
                div_le_div₀ (by positivity) hc hy_pos hu.1.le
            _ = 12 * |dyadicFreq ℓ| / (test28YPt m : ℝ) ^ 2 := by ring
        have h2 : ‖dyadicPhase ℓ (test28YPt m : ℝ) * ((1 : ℂ) / (test28YPt m : ℂ) - (1 : ℂ) / (u : ℂ))‖ ≤
            12 / (test28YPt m : ℝ) ^ 2 := by
          rw [norm_mul, dyadicPhase_norm, one_mul]
          have hdiff : (1 : ℂ) / (test28YPt m : ℂ) - (1 : ℂ) / (u : ℂ) =
              (((u - (test28YPt m : ℝ)) / ((test28YPt m : ℝ) * u) : ℝ) : ℂ) := by
            push_cast; field_simp [(show (test28YPt m : ℂ) ≠ 0 by exact_mod_cast hy_pos.ne'),
              (show (u : ℂ) ≠ 0 by exact_mod_cast hu_pos.ne')]
          rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [hu.1]) (by positivity))]
          exact div_le_div₀ (by norm_num) (by linarith [hu.2]) (by positivity) (by nlinarith [hu.1])
        calc _ ≤ 12 * |dyadicFreq ℓ| / (test28YPt m : ℝ) ^ 2 + 12 / (test28YPt m : ℝ) ^ 2 :=
              le_trans (norm_add_le _ _) (add_le_add h1 h2)
          _ = 12 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2 := by ring
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hy1_eq] at hres ⊢
      rw [show (test28YPt m : ℝ) + 12 - (test28YPt m : ℝ) = 12 by ring,
        show |(12 : ℝ)| = 12 by norm_num] at hres
      have h144 : 12 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2 * 12 =
          144 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2 := by ring
      linarith
    -- Now bound the `K`-approximant of `test28CutoffConst ℓ` for all `K ≥ max ℓ.natAbs test28B`!
    let k0 : ℕ := ℓ.natAbs
    have hk0_ge1 : 1 ≤ k0 := Int.natAbs_pos.mpr hℓ
    -- Key cancellation: `F(y_{M_K + 1}) - ω_ℓ * F(y_{K + 1}) → 0` as `K → ∞`!
    have hF_cancel : Tendsto (fun K : ℕ =>
        F (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
        omegaPhase ℓ * F (test28YPt (K + 1) : ℝ)) atTop (nhds 0) := by
      have hom_eq : omegaPhase ℓ = dyadicPhase ℓ ((4 : ℝ) / 3) := by
        unfold omegaPhase dyadicPhase
        have h1 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; ring
        rw [h1, mul_sub]
        have h2pi : dyadicFreq ℓ * (2 * Real.log 2) = 2 * Real.pi * ((2 * ℓ : ℤ) : ℝ) := by
          unfold dyadicFreq; push_cast; field_simp [hlog2_pos.ne']
        rw [h2pi, show 2 * Real.pi * ((2 * ℓ : ℤ) : ℝ) - dyadicFreq ℓ * Real.log 3 =
            2 * Real.pi * ((2 * ℓ : ℤ) : ℝ) + -(dyadicFreq ℓ * Real.log 3) by ring,
          cPhase_add_43a, cPhase_two_pi_int_43a, one_mul]
        congr 1; ring
      have hrat_lim : Tendsto (fun K : ℕ =>
            (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) / (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)))
          atTop (nhds 1) := by
        -- Same `|y_{M_K + 1} - (4/3) y_{K + 1}| ≤ H` bound!
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨max 1 (Nat.ceil (4 * (test28H : ℝ) / ε) + 1), fun K hK => ?_⟩
        have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
        have hM_eq : (test28InvPair 1 K).2 = (test28B + 4 * K) / 3 := by
          unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
        have hden_pos : (0 : ℝ) < ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
        have hnum : |(test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
              ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)| ≤ (test28H : ℝ) := by
          rw [hM_eq]; unfold test28YPt
          have h3div1 : 3 * ((test28B + 4 * K) / 3) ≤ test28B + 4 * K := Nat.mul_div_le _ _
          have h3div2 : test28B + 4 * K ≤ 3 * ((test28B + 4 * K) / 3) + 2 := by omega
          have hr1 : 3 * (((test28B + 4 * K) / 3 : ℕ) : ℝ) ≤ (test28B : ℝ) + 4 * (K : ℝ) := by exact_mod_cast h3div1
          have hr2 : (test28B : ℝ) + 4 * (K : ℝ) ≤ 3 * (((test28B + 4 * K) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3div2
          have hHe : (test28H : ℝ) = 12 * (test28B : ℝ) + 1 := by exact_mod_cast test28H_eq_43a
          have hB1 : (1000000 : ℝ) ≤ (test28B : ℝ) := by exact_mod_cast hB_ge
          push_cast; rw [abs_le]; constructor <;> linarith
        have hyK_pos : (0 : ℝ) < (test28YPt (K + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
        rw [Real.dist_eq, show (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) /
              (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)) - 1 =
            ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) - ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)) /
              (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)) by field_simp [hden_pos.ne', hyK_pos.ne'],
          abs_div, abs_of_pos hden_pos]
        have hK_ge : 4 * (test28H : ℝ) / ε < (K : ℝ) := by
          have h1 : Nat.ceil (4 * (test28H : ℝ) / ε) + 1 ≤ K := le_trans (le_max_right _ _) hK
          have h2 : (Nat.ceil (4 * (test28H : ℝ) / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
          linarith [Nat.le_ceil (4 * (test28H : ℝ) / ε)]
        have hden_gt : (test28H : ℝ) / ε < ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ) := by
          unfold test28YPt; push_cast
          have hε_pos : (0 : ℝ) < (test28H : ℝ) / ε := div_pos hH_pos hε
          have h4eq : 4 * (test28H : ℝ) / ε = 4 * ((test28H : ℝ) / ε) := by ring
          linarith [hH_pos, hK_ge, h4eq]
        calc _ ≤ (test28H : ℝ) / (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
          _ < ε := by rw [div_lt_iff₀ hden_pos]; have := (div_lt_iff₀ hε).mp hden_gt; linarith
      have hph_lim : Tendsto (fun K : ℕ =>
            dyadicPhase ℓ ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) /
              (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ))) - 1) atTop (nhds 0) := by
        have h1 : Tendsto (fun K : ℕ =>
              dyadicPhase ℓ ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) /
                (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ)))) atTop (nhds (dyadicPhase ℓ 1)) := by
          unfold dyadicPhase cPhase
          have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat_lim
          exact (Complex.continuous_exp.tendsto _).comp
            (((Complex.continuous_ofReal.tendsto _).comp (hlog.const_mul _)).const_mul _)
        have hdy1 : dyadicPhase ℓ 1 = 1 := by unfold dyadicPhase cPhase; simp [Real.log_one]
        rw [hdy1] at h1
        simpa using h1.sub (tendsto_const_nhds (x := (1 : ℂ)))
      rw [tendsto_zero_iff_norm_tendsto_zero] at hph_lim ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) hph_lim
      dsimp only [F]
      have hden_pos : (0 : ℝ) < ((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
      have hnum_pos : (0 : ℝ) < (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) := by unfold test28YPt; push_cast; linarith
      have hfact : dyadicPhase ℓ (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
            omegaPhase ℓ * dyadicPhase ℓ (test28YPt (K + 1) : ℝ) =
          (omegaPhase ℓ * dyadicPhase ℓ (test28YPt (K + 1) : ℝ)) *
            (dyadicPhase ℓ ((test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) /
              (((4 : ℝ) / 3) * (test28YPt (K + 1) : ℝ))) - 1) := by
        rw [hom_eq]
        unfold dyadicPhase
        rw [← cPhase_add_43a, mul_sub, mul_one, ← cPhase_add_43a,
          Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_mul (by norm_num) (by unfold test28YPt; push_cast; linarith)]
        congr 2; ring
      rw [← mul_div_assoc, ← sub_div, hfact, norm_div, norm_mul, norm_mul, omegaPhase_norm, dyadicPhase_norm,
        one_mul, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_self (norm_nonneg _) hτ_abs_ge1
    -- For every `ε > 0`, show `‖test28CutoffConst ℓ‖ ≤ C_3 * ‖1 - ω_ℓ‖ * log (2 + |ℓ|) + ε`!
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1_lt : 1 ≤ Real.log (2 + (|ℓ| : ℝ)) := by
      have h3 : Real.exp 1 ≤ 2 + (|ℓ| : ℝ) := by
        have hℓ1 : (1 : ℝ) ≤ (|ℓ| : ℝ) := by exact_mod_cast (Int.one_le_abs hℓ)
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 + (|ℓ| : ℝ)) := Real.log_le_log (Real.exp_pos 1) h3
    have hcut_ev := (Metric.tendsto_atTop.mp (hcut_lim ℓ)) (ε / 2) (by positivity)
    have hF_ev := (Metric.tendsto_atTop.mp hF_cancel) (ε / 2) (by positivity)
    obtain ⟨K₁, hK₁⟩ := hcut_ev
    obtain ⟨K₂, hK₂⟩ := hF_ev
    let K : ℕ := max (max K₁ K₂) (max (k0 + 1) (max test28B (Nat.ceil (100 * (1 + |dyadicFreq ℓ|) / ε) + 1)))
    have hK_ge1 : K₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hK_ge2 : K₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    have hK_gek0 : k0 + 1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_geB : test28B ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hK_geE : Nat.ceil (100 * (1 + |dyadicFreq ℓ|) / ε) + 1 ≤ K :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hM_eq : (test28InvPair 1 K).2 = (test28B + 4 * K) / 3 := by
      unfold test28InvPair test28StepInterval; simp [show K ≠ 0 by omega]
    have hKM : K + 1 ≤ (test28InvPair 1 K).2 := by omega
    -- Split `∑_{k ∈ Icc 1 K}` at `k0` and apply `hEM_step` on `Icc (k0 + 1) K` and `Icc (K + 1) M`!
    have hIcc1K : Finset.Icc 1 K = Finset.Icc 1 k0 ∪ Finset.Icc (k0 + 1) K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj1K : Disjoint (Finset.Icc 1 k0) (Finset.Icc (k0 + 1) K) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    -- Head harmonic sum `‖6 * ∑_{k=1}^{k0} ph_k‖ ≤ 2 * log (2 + |ℓ|)`:
    have hhead : ‖(6 : ℂ) * ∑ k ∈ Finset.Icc 1 k0, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)‖ ≤
        2 * Real.log (2 + (|ℓ| : ℝ)) := by
      rw [norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
      have h1 : ‖∑ k ∈ Finset.Icc 1 k0, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)‖ ≤
          (1 / 12 : ℝ) * ∑ k ∈ Finset.Icc 1 k0, (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_div, dyadicPhase_norm, Complex.norm_natCast]
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hge : 12 * (k : ℝ) ≤ (test28YPt k : ℝ) := by unfold test28YPt; push_cast; linarith
        calc (1 : ℝ) / (test28YPt k : ℝ) ≤ 1 / (12 * (k : ℝ)) := one_div_le_one_div_of_le (by positivity) hge
          _ = (1 / 12 : ℝ) * (1 / (k : ℝ)) := by ring
      have hharm : ∑ k ∈ Finset.Icc 1 k0, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (k0 : ℝ) := by
        have hIcc : Finset.Icc 1 k0 = insert 1 (Finset.Icc 2 k0) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have h2 : ∑ k ∈ Finset.Icc 2 k0, (1 : ℝ) / (k : ℝ) ≤ Real.log (k0 : ℝ) := by
          have hstep : ∀ k ∈ Finset.Icc 2 k0, (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
            intro k hk
            rw [Finset.mem_Icc] at hk
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
            have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ k by omega)
            have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm1_pos)
            rw [Real.log_div hk_pos.ne' hkm1_pos.ne', inv_div, hsub] at hlo
            have hEq : 1 - ((k : ℝ) - 1) / (k : ℝ) = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
            rw [hsub]; linarith
          have htele : ∀ n : ℕ, 1 ≤ n →
              ∑ k ∈ Finset.Icc 2 n, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) = Real.log (n : ℝ) := by
            intro n hn
            induction n with
            | zero => omega
            | succ r ihr =>
              by_cases hr0 : r = 0
              · subst hr0; simp
              · have hr1 : 1 ≤ r := by omega
                have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), ihr hr1, Nat.add_sub_cancel]; ring
          calc ∑ k ∈ Finset.Icc 2 k0, (1 : ℝ) / (k : ℝ)
              ≤ ∑ k ∈ Finset.Icc 2 k0, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum hstep
            _ = Real.log (k0 : ℝ) := htele k0 hk0_ge1
        rw [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num]; linarith
      have hk0_eq : (k0 : ℝ) = (|ℓ| : ℝ) := by
        dsimp only [k0]; rw [← Int.cast_natCast ℓ.natAbs, Int.natCast_natAbs, Int.cast_abs]
      have hlog_le : Real.log (k0 : ℝ) ≤ Real.log (2 + (|ℓ| : ℝ)) := by
        have hℓ_pos : (0 : ℝ) < (|ℓ| : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (Int.one_le_abs hℓ))
        rw [hk0_eq]; exact Real.log_le_log hℓ_pos (by linarith)
      linarith
    -- Euler–Maclaurin telescoping helper on any `Icc a b` (`1 ≤ a ≤ b`):
    have hEM_range : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
        ‖(6 : ℂ) * (∑ m ∈ Finset.Icc a b, dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
          (1 / 2 : ℂ) * (F (test28YPt (b + 1) : ℝ) - F (test28YPt a : ℝ))‖ ≤
        (1 + |dyadicFreq ℓ|) / (2 * (a : ℝ)) := by
      intro a b ha hab
      have htele : ∑ m ∈ Finset.Icc a b, (F (test28YPt (m + 1) : ℝ) - F (test28YPt m : ℝ)) =
          F (test28YPt (b + 1) : ℝ) - F (test28YPt a : ℝ) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear ha hab
        induction d with
        | zero => simp
        | succ u ihu =>
          have hI : Finset.Icc a (a + (u + 1)) = insert (a + u + 1) (Finset.Icc a (a + u)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), ihu, show a + (u + 1) = a + u + 1 by omega]; ring
      have hfac : (6 : ℂ) * (∑ m ∈ Finset.Icc a b, dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
            (1 / 2 : ℂ) * (F (test28YPt (b + 1) : ℝ) - F (test28YPt a : ℝ)) =
          (1 / 2 : ℂ) * ∑ m ∈ Finset.Icc a b,
            ((12 : ℂ) * (dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
              (F (test28YPt (m + 1) : ℝ) - F (test28YPt m : ℝ))) := by
        rw [← htele, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      -- Bound `∑_{m=a}^b 144 / y_m^2 ≤ ∑_{m=a}^b 1 / m^2`:
      -- For `m ≥ 2`, `1 / m^2 ≤ 1 / (m - 1) - 1 / m`; for `m = 1`, `1 / y_1^2 ≤ 1 / 144`!
      have hsum_inv_sq : ∑ m ∈ Finset.Icc a b, (144 : ℝ) / (test28YPt m : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
        have hstep_sq : ∀ m ∈ Finset.Icc a b,
            (144 : ℝ) / (test28YPt m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          intro m hm
          have hm1 : 1 ≤ m := le_trans ha (Finset.mem_Icc.mp hm).1
          have hge : 12 * ((m : ℝ) + 1) ≤ (test28YPt m : ℝ) := by
            unfold test28YPt; rw [test28H_eq_43a]; push_cast
            have hB1 : (1000000 : ℝ) ≤ (test28B : ℝ) := by exact_mod_cast hB_ge
            linarith
          have hsq : 144 * ((m : ℝ) * ((m : ℝ) + 1)) ≤ (test28YPt m : ℝ) ^ 2 := by
            have h1 : 144 * ((m : ℝ) + 1) ^ 2 ≤ (test28YPt m : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hge 2; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          rw [div_le_div_iff₀ (by unfold test28YPt; push_cast; positivity) (by positivity)]
          linarith
        have htele_sq : ∑ m ∈ Finset.Icc a b, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
            1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear ha hab hstep_sq htele hfac
          induction d with
          | zero => simp
          | succ u ihu =>
            have hI : Finset.Icc a (a + (u + 1)) = insert (a + u + 1) (Finset.Icc a (a + u)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ihu, show a + (u + 1) = a + u + 1 by omega]
            push_cast; ring
        have heq_sq : ∀ m ∈ Finset.Icc a b,
            (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          intro m hm
          have hm1 : 1 ≤ m := le_trans ha (Finset.mem_Icc.mp hm).1
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          field_simp [hm_ne, (show (m : ℝ) + 1 ≠ 0 by positivity)]; ring
        calc ∑ m ∈ Finset.Icc a b, (144 : ℝ) / (test28YPt m : ℝ) ^ 2
            ≤ ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := Finset.sum_le_sum hstep_sq
          _ = ∑ m ∈ Finset.Icc a b, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) := Finset.sum_congr rfl heq_sq
          _ = 1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := htele_sq
          _ ≤ 1 / (a : ℝ) := by linarith [show (0 : ℝ) < 1 / ((b : ℝ) + 1) by positivity]
      calc (1 / 2 : ℝ) * ‖∑ m ∈ Finset.Icc a b,
              ((12 : ℂ) * (dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
                (F (test28YPt (m + 1) : ℝ) - F (test28YPt m : ℝ)))‖
          ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc a b, (144 * (1 + |dyadicFreq ℓ|) / (test28YPt m : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)) (by norm_num)
            exact hEM_step m (le_trans ha (Finset.mem_Icc.mp hm).1)
        _ = (1 / 2 : ℝ) * (1 + |dyadicFreq ℓ|) * ∑ m ∈ Finset.Icc a b, (144 : ℝ) / (test28YPt m : ℝ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (1 / 2 : ℝ) * (1 + |dyadicFreq ℓ|) * (1 / (a : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
        _ = (1 + |dyadicFreq ℓ|) / (2 * (a : ℝ)) := by ring
    have hEM1 := hEM_range (k0 + 1) K (by omega) hK_gek0
    have hEM2 := hEM_range (K + 1) (test28InvPair 1 K).2 (by omega) hKM
    have hF_k0 : ‖F (test28YPt (k0 + 1) : ℝ)‖ ≤ 1 := by
      dsimp only [F]
      rw [norm_div, dyadicPhase_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_one (by linarith)).mpr hτ_abs_ge1
    -- Combine ALL pieces of the `K`-approximant!
    let approxK : ℂ :=
      (1 - omegaPhase ℓ) *
        (∑' j : ℕ, (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) +
      (1 - omegaPhase ℓ) * ((test28Density 1 test28H : ℂ) / (test28H : ℂ)) * dyadicPhase ℓ (test28H : ℝ) -
      (1 - omegaPhase ℓ) * ((3 / 4 : ℝ) : ℂ) *
        (∑' k : ℕ, ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28YPt (k + 1) : ℝ)) +
      (6 : ℂ) * (1 - omegaPhase ℓ) *
        (∑ k ∈ Finset.Icc 1 K, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) +
      (6 : ℂ) *
        (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ))
    have happrox_close : ‖test28CutoffConst ℓ - approxK‖ < ε / 2 := by
      have h := hK₁ K hK_ge1
      rwa [dist_comm, dist_eq_norm] at h
    have hF_close : ‖F (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
        omegaPhase ℓ * F (test28YPt (K + 1) : ℝ)‖ < ε / 2 := by
      have h := hK₂ K hK_ge2
      rwa [dist_zero_right] at h
    have hEM2_lt : (1 + |dyadicFreq ℓ|) / (2 * ((K + 1 : ℕ) : ℝ)) < ε / 4 := by
      have hK_gt : 100 * (1 + |dyadicFreq ℓ|) / ε < ((K + 1 : ℕ) : ℝ) := by
        have h1 : (Nat.ceil (100 * (1 + |dyadicFreq ℓ|) / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_geE
        push_cast; linarith [Nat.le_ceil (100 * (1 + |dyadicFreq ℓ|) / ε)]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hK_gt
      linarith
    have hEM1_le : (1 + |dyadicFreq ℓ|) / (2 * ((k0 + 1 : ℕ) : ℝ)) ≤ 6 := by
      have hge : (ℓ.natAbs : ℝ) ≤ ((k0 + 1 : ℕ) : ℝ) := by dsimp only [k0]; push_cast; linarith
      have hk1 : (1 : ℝ) ≤ (ℓ.natAbs : ℝ) := by exact_mod_cast hk0_ge1
      rw [div_le_iff₀ (by positivity)]; linarith
    -- Rewrite the `Icc 1 K` + `Icc (K + 1) M` part of `approxK` using `hIcc1K` and `F`!
    let E1 : ℂ := (6 : ℂ) * (∑ k ∈ Finset.Icc (k0 + 1) K, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) -
      (1 / 2 : ℂ) * (F (test28YPt (K + 1) : ℝ) - F (test28YPt (k0 + 1) : ℝ))
    let E2 : ℂ := (6 : ℂ) * (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
        dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) -
      (1 / 2 : ℂ) * (F (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) - F (test28YPt (K + 1) : ℝ))
    have halg : (6 : ℂ) * (1 - omegaPhase ℓ) *
          (∑ k ∈ Finset.Icc 1 K, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) +
        (6 : ℂ) * (∑ m ∈ Finset.Icc (K + 1) (test28InvPair 1 K).2,
          dyadicPhase ℓ (test28YPt m : ℝ) / (test28YPt m : ℂ)) =
        (1 - omegaPhase ℓ) * ((6 : ℂ) * ∑ k ∈ Finset.Icc 1 k0, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ)) +
        (1 - omegaPhase ℓ) * E1 - (1 / 2 : ℂ) * (1 - omegaPhase ℓ) * F (test28YPt (k0 + 1) : ℝ) +
        E2 + (1 / 2 : ℂ) * (F (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
          omegaPhase ℓ * F (test28YPt (K + 1) : ℝ)) := by
      rw [hIcc1K, Finset.sum_union hdisj1K]
      dsimp only [E1, E2]; ring
    have hhole_c_bd : ‖∑' k : ℕ, ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
        dyadicPhase ℓ (test28YPt (k + 1) : ℝ)‖ ≤ 512 / (test28H : ℝ) := by
      have hns : Summable (fun k : ℕ => ‖((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
          dyadicPhase ℓ (test28YPt (k + 1) : ℝ)‖) := by
        refine hhole_summ.congr fun k => ?_
        rw [norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      calc _ ≤ ∑' k : ℕ, ‖((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
              dyadicPhase ℓ (test28YPt (k + 1) : ℝ)‖ := norm_tsum_le_tsum_norm hns
        _ = ∑' k : ℕ, (test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) := by
            refine tsum_congr fun k => ?_
            rw [norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ 512 / (test28H : ℝ) := hhole_le
    have happrox_bd : ‖approxK‖ ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) + ε / 2 := by
      dsimp only [approxK]
      rw [add_assoc _ ((6 : ℂ) * (1 - omegaPhase ℓ) * _) _, halg]
      have ht1 : ‖(1 - omegaPhase ℓ) *
            (∑' j : ℕ, (((3 / (2 : ℝ) ^ (test28A j)) / (test28Ray (j + 1) : ℝ) : ℝ) : ℂ) *
              dyadicPhase ℓ (test28Ray (j + 1) : ℝ))‖ ≤ (768 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (test28Ray_defect_tsum_43a ℓ).2 (norm_nonneg _)
      have ht2 : ‖(1 - omegaPhase ℓ) * ((test28Density 1 test28H : ℂ) / (test28H : ℂ)) *
            dyadicPhase ℓ (test28H : ℝ)‖ ≤ (M1 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ :=
        hM1_bd ℓ
      have ht3 : ‖(1 - omegaPhase ℓ) * ((3 / 4 : ℝ) : ℂ) *
            (∑' k : ℕ, ((test28RayHoleCount (k + 1) (k + 1) : ℝ) / (test28YPt (k + 1) : ℝ) : ℂ) *
              dyadicPhase ℓ (test28YPt (k + 1) : ℝ))‖ ≤ (384 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        have := mul_le_mul_of_nonneg_left hhole_c_bd (by positivity : 0 ≤ ‖1 - omegaPhase ℓ‖ * (3 / 4))
        have hEq : ‖1 - omegaPhase ℓ‖ * (3 / 4) * (512 / (test28H : ℝ)) =
            (384 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by ring
        linarith
      have ht4 : ‖(1 - omegaPhase ℓ) *
            ((6 : ℂ) * ∑ k ∈ Finset.Icc 1 k0, dyadicPhase ℓ (test28YPt k : ℝ) / (test28YPt k : ℂ))‖ ≤
          2 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) := by
        rw [norm_mul]; have := mul_le_mul_of_nonneg_left hhead (norm_nonneg (1 - omegaPhase ℓ)); linarith
      have ht5 : ‖(1 - omegaPhase ℓ) * E1‖ ≤ 6 * ‖1 - omegaPhase ℓ‖ := by
        rw [norm_mul]; have := mul_le_mul_of_nonneg_left (le_trans hEM1 hEM1_le) (norm_nonneg (1 - omegaPhase ℓ)); linarith
      have ht6 : ‖(1 / 2 : ℂ) * (1 - omegaPhase ℓ) * F (test28YPt (k0 + 1) : ℝ)‖ ≤
          (1 / 2 : ℝ) * ‖1 - omegaPhase ℓ‖ := by
        rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have := mul_le_mul_of_nonneg_left hF_k0 (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖1 - omegaPhase ℓ‖)
        linarith
      have ht7 : ‖E2‖ < ε / 4 := lt_of_le_of_lt hEM2 hEM2_lt
      have ht8 : ‖(1 / 2 : ℂ) * (F (test28YPt ((test28InvPair 1 K).2 + 1) : ℝ) -
            omegaPhase ℓ * F (test28YPt (K + 1) : ℝ))‖ < ε / 4 := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
      have htri : ∀ a b c d e f g h : ℂ,
          ‖a + b - c + (d + e - f + g + h)‖ ≤
            ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := fun a b c d e f g h => by
        have h1 := norm_add_le (a + b - c) (d + e - f + g + h)
        have h2 := norm_sub_le (a + b) c
        have h3 := norm_add_le a b
        have h4 := norm_add_le (d + e - f + g) h
        have h5 := norm_add_le (d + e - f) g
        have h6 := norm_sub_le (d + e) f
        have h7 := norm_add_le d e
        linarith
      have h1om_nn : 0 ≤ ‖1 - omegaPhase ℓ‖ := norm_nonneg _
      have hC3_ge : ((768 / (test28H : ℝ) + M1 / (test28H : ℝ) +
            384 / (test28H : ℝ) + 7) * ‖1 - omegaPhase ℓ‖) + 2 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) ≤
          C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) := by
        have hfac1 : (768 / (test28H : ℝ) + M1 / (test28H : ℝ) +
              384 / (test28H : ℝ) + 7) * ‖1 - omegaPhase ℓ‖ ≤
            (768 / (test28H : ℝ) + M1 / (test28H : ℝ) +
              384 / (test28H : ℝ) + 7) * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) := by
          have hnn : 0 ≤ (768 / (test28H : ℝ) + M1 / (test28H : ℝ) +
              384 / (test28H : ℝ) + 7) * ‖1 - omegaPhase ℓ‖ := by positivity
          nlinarith only [hnn, h1_lt]
        dsimp only [C_3]
        have hnn2 : 0 ≤ ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) := by positivity
        nlinarith only [hfac1, hnn2]
      have hlin_id : (768 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ + (M1 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ +
          (384 / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ + 6 * ‖1 - omegaPhase ℓ‖ + (1 / 2 : ℝ) * ‖1 - omegaPhase ℓ‖ +
          (1 / 2 : ℝ) * ‖1 - omegaPhase ℓ‖ =
          (768 / (test28H : ℝ) + M1 / (test28H : ℝ) + 384 / (test28H : ℝ) + 7) * ‖1 - omegaPhase ℓ‖ := by ring
      refine le_trans (htri _ _ _ _ _ _ _ _) ?_
      linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hC3_ge, h1om_nn, hlin_id]
    have htri0 := norm_add_le (test28CutoffConst ℓ - approxK) approxK
    rw [sub_add_cancel] at htri0
    linarith
  exact ⟨hzero, hnonzero⟩

/-- **Pillar 3.3 (`test28_transfer_convergence_pinning_and_conservation`):**
The Test 28 transfer operator `T_* = test28Op`, densities `ρ_n^* = test28Density n`,
limiting density `ρ_∞^* = test28Limit`, twisted trace `H_ℓ^* = test28TwistedTrace ℓ`,
attenuation loss `λ_ℓ^* = test28TwistedLoss ℓ`, and total defect `S_ℓ^* = test28TotalDefect ℓ`
satisfy ALL formal Collatz transfer identities simultaneously:
1. **Exponential transfer convergence:** For every `y : ℕ`, `|ρ_n^*(y) - ρ_∞^*(y)| ≤ C_y ((3/4)^{31/32})^n`,
   with `h^* = ρ_∞^*(H) > 0`, `ρ_∞^*(r_j) = w_j h^*`, and `0 ≤ ρ_∞^*(y_m) ≤ 24` (`m ≥ 1`);
2. **Exact multiple-of-3 pinning:** `1 + H_ℓ^*(3m) = 0` for every odd multiple of `3` and every `ℓ : ℤ`;
3. **Unconditional positive real attenuation:** `Re(λ_ℓ^*(x)) ≥ 1 / (3x + 1) > 0` for every odd `x` and every `ℓ : ℤ`;
4. **Exact twisted transfer equation & doubling phase locking**;
5. **Exact zero-frequency conservation:**
   `S_0^* + h^* / Q^* = (1 / 2) * Real.log (4 / 3)`;
6. **Exact twisted decomposition:** For every `ℓ : ℤ`,
   `S_ℓ^* + (A^*(ℓ) / Q^*) * (Q^*)^{i τ_ℓ} = C_3^*(ℓ)` with `A^*(0) = h^*`,
   `‖A^*(ℓ) - h^*‖ ≤ C_A ‖1 - ω_ℓ‖`, and `‖C_3^*(ℓ)‖ ≤ C_3 ‖1 - ω_ℓ‖ log(2 + |ℓ|)` (`ℓ ≠ 0`). -/
theorem test28_transfer_convergence_pinning_and_conservation :
    (∀ y : ℕ, Tendsto (fun n : ℕ => test28Density n y) atTop (nhds (test28Limit y)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |test28Density n y - test28Limit y| ≤
        C * (((3 : ℝ) / 4) ^ ((31 : ℝ) / 32)) ^ n) ∧
    (0 < test28HStar ∧ (∀ j : ℕ, test28Limit (test28Ray j) = test28W j * test28HStar) ∧
      (∀ m : ℕ, 1 ≤ m → 0 ≤ test28Limit (test28YPt m) ∧ test28Limit (test28YPt m) ≤ 24)) ∧
    (∀ ℓ : ℤ, ∀ y : ℕ, y % 2 = 1 → 3 ∣ y → 1 + test28TwistedTrace ℓ y = 0) ∧
    (∀ ℓ : ℤ, ∀ x : ℕ, x % 2 = 1 →
      1 / (3 * (x : ℝ) + 1) ≤ (test28TwistedLoss ℓ x).re ∧
      omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
        dyadicPhase ℓ (test28Map x : ℝ)) =
        dyadicPhase ℓ (x : ℝ) * (1 - test28TwistedLoss ℓ x)) ∧
    (∀ ℓ : ℤ, ∀ y : ℕ, y % 2 = 1 →
      omegaPhase ℓ * test28Opℂ (fun x => 1 + test28TwistedTrace ℓ x) y =
        (1 + test28TwistedTrace ℓ y) - (1 - omegaPhase ℓ) * (test28Density 1 y : ℂ)) ∧
    (test28TotalDefect 0 + ((test28HStar / test28RayQ : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ)) ∧
    ((∀ ℓ : ℤ, test28TotalDefect ℓ + (test28Amp ℓ / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ =
        test28CutoffConst ℓ) ∧
      test28Amp 0 = (test28HStar : ℂ) ∧
      (∃ C_A : ℝ, 0 < C_A ∧ ∀ ℓ : ℤ, ‖test28Amp ℓ - (test28HStar : ℂ)‖ ≤ C_A * ‖1 - omegaPhase ℓ‖) ∧
      (∃ C_3 : ℝ, 0 < C_3 ∧ ∀ ℓ : ℤ, ℓ ≠ 0 →
        ‖test28CutoffConst ℓ‖ ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)))) := by
  have hcons0 : test28TotalDefect 0 + ((test28HStar / test28RayQ : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
    have h0 := test28Y_euler_maclaurin_and_cutoff_43a.1
    unfold test28CutoffConst at h0
    rw [test28Ray_twistedTrace_exact_43a.2.1, dyadicPhase_zero, mul_one, ← Complex.ofReal_div] at h0
    exact h0
  exact ⟨fun y => ⟨(test28Density_diff_summable_and_limit_43a y).2.1,
      (test28Density_diff_summable_and_limit_43a y).2.2.2⟩,
    ⟨test28HStar_pos_43a.2, test28Limit_ray_eq_43a, fun _ hm => test28Limit_Y_bounds_43a hm⟩,
    fun ℓ _ hy h3 => (test28TwistedTrace_pinning_dvd_three_43a ℓ hy h3).2,
    fun ℓ _ hx => ⟨(test28TwistedLoss_re_and_locking_43a ℓ hx).1,
      (test28TwistedLoss_re_and_locking_43a ℓ hx).2.2.1⟩,
    fun ℓ _ hy => (test28TwistedTrace_transfer_eq_43a ℓ hy).2,
    hcons0,
    ⟨fun _ => rfl, test28Ray_twistedTrace_exact_43a.2.1,
      test28Ray_twistedTrace_exact_43a.2.2.1, test28Y_euler_maclaurin_and_cutoff_43a.2⟩⟩

/-! ### Subsection 3.4 — Test 28 Barrier: Negative Resonant Liminf, Positive Fejér Energy & Vanishing Physical-Band Projection -/

/-- Test 28 Fejér-weighted mean-square energy `E_L^* = fejerL2Sq L S^*`. -/
noncomputable def test28FejerEnergy (L : ℕ) : ℝ :=
  fejerL2Sq L test28TotalDefect

/-- Test 28 physical-band defect projection `S^*_{ℓ, [aL, bL]} = ∑_{a L ≤ x ≤ b L} s_{ℓ, x}^*`. -/
noncomputable def test28BandDefect (a b : ℝ) (L : ℕ) (ℓ : ℤ) : ℂ :=
  ∑ x ∈ (Finset.range (Nat.floor (b * (L : ℝ)) + 1)).filter (fun x : ℕ => a * (L : ℝ) ≤ (x : ℝ)),
    test28DefectTerm ℓ x

private lemma fejerInner_dyadicPhase_eq_twoFreqKernel_43a {L : ℕ} (hL : 1 ≤ L)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fejerInner L (fun ℓ => dyadicPhase ℓ x) (fun ℓ => dyadicPhase ℓ y) =
      (twoFreqKernel L (Real.log (x / y) / Real.log 2) : ℂ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [twoFreqKernel_duality_43a hL]
  unfold fejerInner
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  unfold dyadicPhase
  rw [cPhase_conj_43a, ← cPhase_add_43a]
  congr 1
  rw [Real.log_div hx.ne' hy.ne']
  unfold dyadicFreq
  field_simp [hlog2]; ring

private lemma test28_liminf_re_resonant_43a :
    Filter.liminf (fun ℓ : ℤ => (test28TotalDefect ℓ).re) resonantFilter =
      -(test28HStar / test28RayQ) ∧
    -(test28HStar / test28RayQ) < 0 := by
  have hHstar_pos : 0 < test28HStar := test28HStar_pos_43a.2
  have hQ_pos : 0 < test28RayQ := lt_trans test28H_pos_43a test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  set Fstar : ℝ := test28HStar / test28RayQ
  have hF_pos : 0 < Fstar := div_pos hHstar_pos hQ_pos
  obtain ⟨C_A, hCA_pos, hCA⟩ := test28Ray_twistedTrace_exact_43a.2.2.1
  obtain ⟨C_3, hC3_pos, hC3⟩ := test28Y_euler_maclaurin_and_cutoff_43a.2
  -- Along `resonantFilter`, `test28TotalDefect ℓ + Fstar * dyadicPhase ℓ Q^* → 0`!
  have herr_bd : ∀ ℓ : ℤ, ℓ ∈ resonantFreqSet →
      ‖test28TotalDefect ℓ + (Fstar : ℂ) * dyadicPhase ℓ test28RayQ‖ ≤
        (2 * Real.pi * (C_A / test28RayQ + C_3)) / Real.log (2 + (ℓ : ℝ)) := by
    intro ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := hℓ.1
    have hℓne : ℓ ≠ 0 := by omega
    have hℓ_abs : (|ℓ| : ℝ) = (ℓ : ℝ) := by exact_mod_cast abs_of_pos (show (0 : ℤ) < ℓ by omega)
    have hlog_ge1 : 1 ≤ Real.log (2 + (ℓ : ℝ)) := by
      have h1 : Real.exp 1 ≤ 2 + (ℓ : ℝ) := by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 + (ℓ : ℝ)) := Real.log_le_log (Real.exp_pos 1) h1
    have h1om_le : ‖1 - omegaPhase ℓ‖ ≤ 2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2 := by
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h1 : ‖1 - omegaPhase ℓ‖ ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) := by
        have hom : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
          unfold omegaPhase dyadicFreq; congr 1; field_simp [hlog2]
        rw [hom, ← cPhase_conj_43a, norm_sub_rev, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
        exact norm_cPhase_two_pi_sub_one_le_43a _
      have hlt := hℓ.2
      calc ‖1 - omegaPhase ℓ‖
          ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) := h1
        _ ≤ 2 * Real.pi * (1 / (Real.log (2 + (ℓ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ = 2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2 := by ring
    have hdecomp : test28TotalDefect ℓ + (Fstar : ℂ) * dyadicPhase ℓ test28RayQ =
        test28CutoffConst ℓ -
        ((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ := by
      unfold test28CutoffConst; dsimp only [Fstar]; push_cast; ring
    rw [hdecomp]
    have ht1 : ‖test28CutoffConst ℓ‖ ≤ (2 * Real.pi * C_3) / Real.log (2 + (ℓ : ℝ)) := by
      have h1 := hC3 ℓ hℓne
      rw [hℓ_abs] at h1
      calc ‖test28CutoffConst ℓ‖
          ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (ℓ : ℝ)) := h1
        _ ≤ C_3 * (2 * Real.pi / (Real.log (2 + (ℓ : ℝ))) ^ 2) * Real.log (2 + (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1om_le hC3_pos.le) (by linarith)
        _ = (2 * Real.pi * C_3) / Real.log (2 + (ℓ : ℝ)) := by
            field_simp [(show Real.log (2 + (ℓ : ℝ)) ≠ 0 by linarith)]
    have ht2 : ‖((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ‖ ≤
        (2 * Real.pi * (C_A / test28RayQ)) / Real.log (2 + (ℓ : ℝ)) := by
      rw [norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hQ_pos]
      have h1 : ‖1 - omegaPhase ℓ‖ ≤ 2 * Real.pi / Real.log (2 + (ℓ : ℝ)) := by
        have hsq : Real.log (2 + (ℓ : ℝ)) ≤ (Real.log (2 + (ℓ : ℝ))) ^ 2 := by nlinarith
        exact le_trans h1om_le (div_le_div_of_nonneg_left (by positivity) (by linarith) hsq)
      calc ‖test28Amp ℓ - (test28HStar : ℂ)‖ / test28RayQ
          ≤ (C_A * ‖1 - omegaPhase ℓ‖) / test28RayQ := div_le_div_of_nonneg_right (hCA ℓ) hQ_pos.le
        _ ≤ (C_A * (2 * Real.pi / Real.log (2 + (ℓ : ℝ)))) / test28RayQ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCA_pos.le) hQ_pos.le
        _ = (2 * Real.pi * (C_A / test28RayQ)) / Real.log (2 + (ℓ : ℝ)) := by ring
    calc ‖test28CutoffConst ℓ -
            ((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ‖
        ≤ ‖test28CutoffConst ℓ‖ +
          ‖((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ‖ :=
          norm_sub_le _ _
      _ ≤ (2 * Real.pi * C_3) / Real.log (2 + (ℓ : ℝ)) +
          (2 * Real.pi * (C_A / test28RayQ)) / Real.log (2 + (ℓ : ℝ)) := add_le_add ht1 ht2
      _ = (2 * Real.pi * (C_A / test28RayQ + C_3)) / Real.log (2 + (ℓ : ℝ)) := by ring
  have herr_lim : Tendsto (fun ℓ : ℤ => ‖test28TotalDefect ℓ + (Fstar : ℂ) * dyadicPhase ℓ test28RayQ‖)
      resonantFilter (nhds 0) := by
    have hlog_top : Tendsto (fun ℓ : ℤ => Real.log (2 + (ℓ : ℝ))) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun B => ?_
      rw [Filter.eventually_atTop]
      refine ⟨⌈Real.exp B⌉, fun ℓ hℓ => ?_⟩
      have h1 : Real.exp B ≤ (ℓ : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hℓ)
      calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
        _ ≤ Real.log (2 + (ℓ : ℝ)) := Real.log_le_log (Real.exp_pos B) (by linarith)
    have htop_res : Tendsto (fun ℓ : ℤ => (2 * Real.pi * (C_A / test28RayQ + C_3)) / Real.log (2 + (ℓ : ℝ)))
        resonantFilter (nhds 0) :=
      (tendsto_const_nhds.div_atTop hlog_top).mono_left inf_le_left
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ htop_res
    exact Filter.Eventually.mono (Filter.mem_inf_of_right (Filter.mem_principal_self resonantFreqSet)) herr_bd
  -- Eventual lower & upper bounds on `(test28TotalDefect ℓ).re`:
  have hre_ev_ge : ∀ ε : ℝ, 0 < ε → ∀ᶠ ℓ : ℤ in resonantFilter, -Fstar - ε ≤ (test28TotalDefect ℓ).re := by
    intro ε hε
    have hev := (Metric.tendsto_nhds.mp herr_lim) ε hε
    refine hev.mono fun ℓ hℓ => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hℓ
    have hre_err : |(test28TotalDefect ℓ + (Fstar : ℂ) * dyadicPhase ℓ test28RayQ).re| < ε :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hℓ
    have hph_re : (dyadicPhase ℓ test28RayQ).re ≤ 1 := by
      calc (dyadicPhase ℓ test28RayQ).re ≤ ‖dyadicPhase ℓ test28RayQ‖ := Complex.re_le_norm _
        _ = 1 := dyadicPhase_norm _ _
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre_err
    linarith [(abs_lt.mp hre_err).1, mul_le_mul_of_nonneg_left hph_re hF_pos.le]
  have hre_ev_le : ∀ᶠ ℓ : ℤ in resonantFilter, (test28TotalDefect ℓ).re ≤ Fstar + 1 := by
    have hev := (Metric.tendsto_nhds.mp herr_lim) 1 one_pos
    refine hev.mono fun ℓ hℓ => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hℓ
    have hre_err : |(test28TotalDefect ℓ + (Fstar : ℂ) * dyadicPhase ℓ test28RayQ).re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hℓ
    have hph_re : -1 ≤ (dyadicPhase ℓ test28RayQ).re := by
      have h := Complex.abs_re_le_norm (dyadicPhase ℓ test28RayQ)
      rw [dyadicPhase_norm] at h; exact (abs_le.mp h).1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre_err
    linarith [(abs_lt.mp hre_err).2, mul_le_mul_of_nonneg_left hph_re hF_pos.le]
  -- Frequently aligning resonant frequencies via `simultaneous_dirichlet_2d_43a`:
  have hfreq_le : ∀ ε : ℝ, 0 < ε → ∃ᶠ ℓ : ℤ in resonantFilter, (test28TotalDefect ℓ).re ≤ -Fstar + ε := by
    intro ε hε
    have hev := (Metric.tendsto_nhds.mp herr_lim) (ε / 2) (by positivity)
    rw [Filter.eventually_iff, resonantFilter, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    rw [Filter.frequently_iff]
    intro U hU
    rw [resonantFilter, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hU
    obtain ⟨N₂, hN₂⟩ := hU
    let N : ℤ := max (max N₁ N₂) 2
    let c0 : ℝ := Real.log (4 / 3) / Real.log 2
    have hc0_pos : 0 < c0 := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    let Q : ℕ := max 65537 (max (Nat.ceil ((N : ℝ) ^ 9 / c0) + 1)
      (Nat.ceil (4 * Real.pi * Fstar / ε) + 1))
    have hQ1 : 1 ≤ Q := le_trans (by norm_num) (le_max_left _ _)
    obtain ⟨q, hq1, hq_le, hd0, hd1⟩ := simultaneous_dirichlet_2d_43a
      (Real.log 3 / Real.log 2) (Real.log test28RayQ / Real.log 2) hQ1
    have hq_geN : N ≤ (q : ℤ) := by
      have hlow := distToInt_mul_log2_three_ge_pow_nine (j := (q : ℤ)) (by omega)
      simp only [Int.cast_natCast, Int.natAbs_natCast] at hlow
      have hQ_gt : (N : ℝ) ^ 9 / c0 < (Q : ℝ) := by
        have h1 : Nat.ceil ((N : ℝ) ^ 9 / c0) + 1 ≤ Q :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : (Nat.ceil ((N : ℝ) ^ 9 / c0) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil ((N : ℝ) ^ 9 / c0)]
      have hq9 : (N : ℝ) ^ 9 < (q : ℝ) ^ 9 := by
        have h1 : c0 / (q : ℝ) ^ 9 < 1 / (Q : ℝ) := lt_of_le_of_lt hlow hd0
        have h2 : c0 * (Q : ℝ) < (q : ℝ) ^ 9 := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1; linarith
        have h3 : (N : ℝ) ^ 9 < c0 * (Q : ℝ) := (div_lt_iff₀ hc0_pos).mp hQ_gt |>.trans_eq (mul_comm _ _)
        linarith
      by_contra hlt; push Not at hlt
      have hle : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt.le
      have hle9 : (q : ℝ) ^ 9 ≤ (N : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) hle 9
      linarith
    have hq_res : (q : ℤ) ∈ resonantFreqSet := by
      refine ⟨by omega, ?_⟩
      simp only [Int.cast_natCast]
      have hQ_ge : (65537 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_max_left 65537 _
      have hlog_le : Real.log (2 + (q : ℝ)) ≤ 16 * (Q : ℝ) ^ ((1 : ℝ) / 4) := by
        have hq2 : 2 + (q : ℝ) ≤ 3 * (Q : ℝ) ^ (2 : ℕ) := by
          have : (q : ℝ) ≤ (Q : ℝ) ^ (2 : ℕ) := by exact_mod_cast hq_le
          nlinarith
        have h1 : Real.log (2 + (q : ℝ)) ≤ Real.log (3 * (Q : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) hq2
        have h2 := log_le_inv_mul_rpow_43a (x := 3 * (Q : ℝ) ^ (2 : ℕ)) (a := (1 : ℝ) / 8)
          (by positivity) (by norm_num)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (Q : ℝ) 2,
          ← Real.rpow_mul (by positivity)] at h2
        have h3_le : (3 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
          have : (3 : ℝ) ^ ((1 : ℝ) / 8) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            le_trans (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h14 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 8) = (1 : ℝ) / 4 := by norm_num
        rw [h14, Real.rpow_natCast] at h2
        have hnn : 0 ≤ (Q : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        nlinarith
      have hsq_lt : (Real.log (2 + (q : ℝ))) ^ 2 < (Q : ℝ) := by
        have h1 : (Real.log (2 + (q : ℝ))) ^ 2 ≤ (16 * (Q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])) hlog_le 2
        have h2 : (16 * (Q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 256 * (Q : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((Q : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (by positivity)]
          norm_num
        have h3 : 256 < (Q : ℝ) ^ ((1 : ℝ) / 2) := by
          have h65 : (256 : ℝ) ^ (2 : ℕ) < (Q : ℝ) := by linarith [hQ_ge]
          have hrp := Real.rpow_lt_rpow (by positivity) h65 (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
          rw [← Real.rpow_natCast (256 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hrp
          norm_num at hrp; exact hrp
        have h4 : (Q : ℝ) ^ ((1 : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / 2) = (Q : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < (Q : ℝ) by positivity) ((1 : ℝ) / 2)]
      have hinv_lt : 1 / (Q : ℝ) < 1 / (Real.log (2 + (q : ℝ))) ^ 2 := by
        have hlog_pos : 0 < Real.log (2 + (q : ℝ)) :=
          Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) q])
        exact one_div_lt_one_div_of_lt (by positivity) hsq_lt
      exact lt_trans hd0 hinv_lt
    refine ⟨(q : ℤ), hN₂ (q : ℤ) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_geN) hq_res, ?_⟩
    have herr_q : dist ‖test28TotalDefect (q : ℤ) + (Fstar : ℂ) * dyadicPhase (q : ℤ) test28RayQ‖ 0 < ε / 2 :=
      hN₁ (q : ℤ) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_geN) hq_res
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at herr_q
    have hre_err : |(test28TotalDefect (q : ℤ) + (Fstar : ℂ) * dyadicPhase (q : ℤ) test28RayQ).re| < ε / 2 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) herr_q
    have hph_close : ‖dyadicPhase (q : ℤ) test28RayQ - 1‖ < ε / (2 * Fstar) := by
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hdy : dyadicPhase (q : ℤ) test28RayQ =
          cPhase (2 * Real.pi * ((q : ℝ) * (Real.log test28RayQ / Real.log 2))) := by
        unfold dyadicPhase dyadicFreq; simp only [Int.cast_natCast]; congr 1; field_simp [hlog2]
      rw [hdy]
      have h1 := norm_cPhase_two_pi_sub_one_le_43a ((q : ℝ) * (Real.log test28RayQ / Real.log 2))
      have hQ_gt : 4 * Real.pi * Fstar / ε < (Q : ℝ) := by
        have h1 : Nat.ceil (4 * Real.pi * Fstar / ε) + 1 ≤ Q :=
          le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : (Nat.ceil (4 * Real.pi * Fstar / ε) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (4 * Real.pi * Fstar / ε)]
      have h2 : 2 * Real.pi / (Q : ℝ) < ε / (2 * Fstar) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_iff₀ hε).mp hQ_gt; linarith
      calc ‖cPhase (2 * Real.pi * ((q : ℝ) * (Real.log test28RayQ / Real.log 2))) - 1‖
          ≤ 2 * Real.pi * distToInt ((q : ℝ) * (Real.log test28RayQ / Real.log 2)) := h1
        _ < 2 * Real.pi * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left hd1 (by positivity)
        _ = 2 * Real.pi / (Q : ℝ) := by ring
        _ < ε / (2 * Fstar) := h2
    have hph_re : 1 - ε / (2 * Fstar) < (dyadicPhase (q : ℤ) test28RayQ).re := by
      have h := lt_of_le_of_lt (Complex.abs_re_le_norm (dyadicPhase (q : ℤ) test28RayQ - 1)) hph_close
      simp only [Complex.sub_re, Complex.one_re] at h
      linarith [(abs_lt.mp h).1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre_err
    have hmul : Fstar - ε / 2 < Fstar * (dyadicPhase (q : ℤ) test28RayQ).re := by
      have := mul_lt_mul_of_pos_left hph_re hF_pos
      have hEq : Fstar * (1 - ε / (2 * Fstar)) = Fstar - ε / 2 := by field_simp [hF_pos.ne']
      linarith
    linarith [(abs_lt.mp hre_err).2]
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) resonantFilter (fun ℓ => (test28TotalDefect ℓ).re) :=
    ⟨-Fstar - 1, hre_ev_ge 1 one_pos⟩
  have hcobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) resonantFilter (fun ℓ => (test28TotalDefect ℓ).re) :=
    ⟨Fstar + 1, fun c hc => by
      rw [Filter.eventually_map] at hc
      have : Filter.NeBot resonantFilter := resonantFilter_neBot
      rcases (hc.and hre_ev_le).exists with ⟨ℓ, h1, h2⟩
      exact h1.trans h2⟩
  have hliminf_eq : Filter.liminf (fun ℓ : ℤ => (test28TotalDefect ℓ).re) resonantFilter = -Fstar := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      exact Filter.liminf_le_of_frequently_le (hfreq_le ε hε) hbdd_ge
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hle := Filter.le_liminf_of_le hcobdd_ge (hre_ev_ge ε hε)
      linarith
  exact ⟨hliminf_eq, by linarith⟩

private lemma test28_fejerL2_error_and_energy_43a :
    let Gstar : ℤ → ℂ := fun ℓ => -((test28HStar / test28RayQ : ℝ) : ℂ) * dyadicPhase ℓ test28RayQ
    (∃ C_err : ℝ, 0 < C_err ∧ ∀ L : ℕ, 1024 ≤ L →
      fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) ≤ C_err * (L : ℝ) ^ (-(9 : ℝ) / 100)) ∧
    Tendsto test28FejerEnergy atTop (nhds ((test28HStar / test28RayQ) ^ 2)) := by
  dsimp only
  let Fstar : ℝ := test28HStar / test28RayQ
  let Gstar : ℤ → ℂ := fun ℓ => -(Fstar : ℂ) * dyadicPhase ℓ test28RayQ
  have hHstar_pos : 0 < test28HStar := test28HStar_pos_43a.2
  have hQ_pos : 0 < test28RayQ := lt_trans test28H_pos_43a test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  have hF_pos : 0 < Fstar := div_pos hHstar_pos hQ_pos
  obtain ⟨C_A, hCA_pos, hCA⟩ := test28Ray_twistedTrace_exact_43a.2.2.1
  obtain ⟨C_3, hC3_pos, hC3⟩ := test28Y_euler_maclaurin_and_cutoff_43a.2
  let C_E : ℝ := C_A / test28RayQ + C_3
  have hCE_pos : 0 < C_E := by positivity
  -- Pointwise bound on `E(ℓ) = test28TotalDefect ℓ - Gstar ℓ`:
  have hE0 : ‖test28TotalDefect 0 - Gstar 0‖ ≤ 1 := by
    have h0 := test28Y_euler_maclaurin_and_cutoff_43a.1
    unfold test28CutoffConst at h0
    rw [test28Ray_twistedTrace_exact_43a.2.1, dyadicPhase_zero, mul_one] at h0
    have hEq : test28TotalDefect 0 - Gstar 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
      dsimp only [Gstar, Fstar]; rw [dyadicPhase_zero, mul_one, ← h0]; push_cast; ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have hEnz : ∀ ℓ : ℤ, ℓ ≠ 0 →
      ‖test28TotalDefect ℓ - Gstar ℓ‖ ≤ C_E * Real.log (2 + (|ℓ| : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
    intro ℓ hℓ
    have hEq : test28TotalDefect ℓ - Gstar ℓ =
        test28CutoffConst ℓ -
        ((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ := by
      unfold test28CutoffConst; dsimp only [Gstar, Fstar]; push_cast; ring
    have hlog_ge1 : 1 ≤ Real.log (2 + (|ℓ| : ℝ)) := by
      have h1 : Real.exp 1 ≤ 2 + (|ℓ| : ℝ) := by
        have : (1 : ℝ) ≤ (|ℓ| : ℝ) := by exact_mod_cast (Int.one_le_abs hℓ)
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 + (|ℓ| : ℝ)) := Real.log_le_log (Real.exp_pos 1) h1
    rw [hEq]
    have h1 := hC3 ℓ hℓ
    have h2 : ‖((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ‖ ≤
        (C_A / test28RayQ) * Real.log (2 + (|ℓ| : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
      rw [norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ_pos]
      have ha : ‖test28Amp ℓ - (test28HStar : ℂ)‖ / test28RayQ ≤ (C_A / test28RayQ) * ‖1 - omegaPhase ℓ‖ := by
        have := div_le_div_of_nonneg_right (hCA ℓ) hQ_pos.le; rwa [mul_div_right_comm] at this
      have hnn : 0 ≤ (C_A / test28RayQ) * ‖1 - omegaPhase ℓ‖ := by positivity
      nlinarith
    calc _ ≤ ‖test28CutoffConst ℓ‖ +
            ‖((test28Amp ℓ - (test28HStar : ℂ)) / (test28RayQ : ℂ)) * dyadicPhase ℓ test28RayQ‖ :=
          norm_sub_le _ _
      _ ≤ C_3 * ‖1 - omegaPhase ℓ‖ * Real.log (2 + (|ℓ| : ℝ)) +
          (C_A / test28RayQ) * Real.log (2 + (|ℓ| : ℝ)) * ‖1 - omegaPhase ℓ‖ := add_le_add h1 h2
      _ = C_E * Real.log (2 + (|ℓ| : ℝ)) * ‖1 - omegaPhase ℓ‖ := by dsimp only [C_E]; ring
  have herr_rate : ∃ C_err : ℝ, 0 < C_err ∧ ∀ L : ℕ, 1024 ≤ L →
      fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) ≤ C_err * (L : ℝ) ^ (-(9 : ℝ) / 100) := by
    let C_err : ℝ := 1 + 8 * C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2
    refine ⟨C_err, by positivity, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hM_ge := fejerOrder_ge_half_rpow_43a hL
    have hM_le := fejerOrder_le_rpow_43a hL1
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
    have hsplit : fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) ≤
        fejerWeight L 0 * 1 +
        (C_E * Real.log (2 + (L : ℝ))) ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) := by
      unfold fejerL2Sq
      rw [← Finset.add_sum_erase _ _ h0_mem]
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left ?_ (fejerWeight_nonneg_43a h0_mem)
        nlinarith [norm_nonneg (test28TotalDefect 0 - Gstar 0)]
      · rw [Finset.mul_sum]
        have hsub : (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0 ⊆
            Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := Finset.erase_subset _ _
        refine le_trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
            mul_nonneg (sq_nonneg _) (mul_nonneg (fejerWeight_nonneg_43a hℓ) (sq_nonneg _)))
        have hℓ_ne : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
        have hℓ_mem : ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := (Finset.mem_erase.mp hℓ).2
        have hℓ_leL : (|ℓ| : ℝ) ≤ (L : ℝ) := by
          rw [Finset.mem_Icc] at hℓ_mem
          exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
        have hlog_le : Real.log (2 + (|ℓ| : ℝ)) ≤ Real.log (2 + (L : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        have hpt : ‖test28TotalDefect ℓ - Gstar ℓ‖ ≤
            (C_E * Real.log (2 + (L : ℝ))) * ‖1 - omegaPhase ℓ‖ :=
          le_trans (hEnz ℓ hℓ_ne)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hCE_pos.le) (norm_nonneg _))
        have hsq : ‖test28TotalDefect ℓ - Gstar ℓ‖ ^ 2 ≤
            (C_E * Real.log (2 + (L : ℝ))) ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
        have hw_nn := fejerWeight_nonneg_43a hℓ_mem
        calc fejerWeight L ℓ * ‖test28TotalDefect ℓ - Gstar ℓ‖ ^ 2
            ≤ fejerWeight L ℓ * ((C_E * Real.log (2 + (L : ℝ))) ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hw_nn
          _ = (C_E * Real.log (2 + (L : ℝ))) ^ 2 * (fejerWeight L ℓ * ‖1 - omegaPhase ℓ‖ ^ 2) := by ring
    have hw0_le : fejerWeight L 0 ≤ (L : ℝ) ^ (-(9 : ℝ) / 100) := by
      unfold fejerWeight
      simp only [show L ≠ 0 by omega, ↓reduceIte, abs_zero, Int.cast_zero, zero_div, sub_zero,
        mul_one, zero_mul, fejerKernel_zero_phase (fejerOrder_ge_one_43a L)]
      calc (1 / (L : ℝ)) * (fejerOrder L : ℝ)
          ≤ (1 / (L : ℝ)) * (L : ℝ) ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = (L : ℝ) ^ (-(9 : ℝ) / 10) := by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; norm_num
        _ ≤ (L : ℝ) ^ (-(9 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL1) (by norm_num)
    have hlog_rp : Real.log (2 + (L : ℝ)) ≤ (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) * (L : ℝ) ^ ((1 : ℝ) / 200) := by
      have h1 := log_le_inv_mul_rpow_43a (x := 2 + (L : ℝ)) (a := (1 : ℝ) / 200) (by positivity) (by norm_num)
      have h2L : 2 + (L : ℝ) ≤ 2 * (L : ℝ) := by
        have hL1024r : (1024 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have h2 : (2 + (L : ℝ)) ^ ((1 : ℝ) / 200) ≤ (2 : ℝ) ^ ((1 : ℝ) / 200) * (L : ℝ) ^ ((1 : ℝ) / 200) := by
        rw [← Real.mul_rpow (by norm_num) hLpos.le]
        exact Real.rpow_le_rpow (by positivity) h2L (by norm_num)
      have hdiv : (1 : ℝ) / ((1 : ℝ) / 200) = 200 := by norm_num
      rw [hdiv] at h1
      calc Real.log (2 + (L : ℝ)) ≤ 200 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 200) := h1
        _ ≤ 200 * ((2 : ℝ) ^ ((1 : ℝ) / 200) * (L : ℝ) ^ ((1 : ℝ) / 200)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) * (L : ℝ) ^ ((1 : ℝ) / 200) := by ring
    have h4M : 4 / (fejerOrder L : ℝ) ≤ 8 * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
      have h1 : 4 / (fejerOrder L : ℝ) ≤ 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_ge
      have h2 : 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) = 8 * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hLpos.le]
        field_simp [(Real.rpow_pos_of_pos hLpos _).ne']; ring
      linarith
    have hterm2 : (C_E * Real.log (2 + (L : ℝ))) ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) ≤
        8 * C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 100) := by
      have hsq : (C_E * Real.log (2 + (L : ℝ))) ^ 2 ≤
          C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 100) := by
        have h1 : (C_E * Real.log (2 + (L : ℝ))) ^ 2 ≤
            (C_E * ((200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) * (L : ℝ) ^ ((1 : ℝ) / 200))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hCE_pos.le (Real.log_nonneg (by linarith)))
            (mul_le_mul_of_nonneg_left hlog_rp hCE_pos.le) 2
        have h2 : ((L : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 = (L : ℝ) ^ ((1 : ℝ) / 100) := by
          rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 200)) 2, ← Real.rpow_mul hLpos.le]; norm_num
        calc _ ≤ (C_E * ((200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) * (L : ℝ) ^ ((1 : ℝ) / 200))) ^ 2 := h1
          _ = C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * ((L : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 := by ring
          _ = C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 100) := by rw [h2]
      calc (C_E * Real.log (2 + (L : ℝ))) ^ 2 * fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)
          ≤ (C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * (L : ℝ) ^ ((1 : ℝ) / 100)) *
              (8 * (L : ℝ) ^ (-(1 : ℝ) / 10)) :=
            mul_le_mul hsq (le_trans (fejerL2Sq_one_sub_omega_le_43a hL1) h4M)
              (fejerL2Sq_nonneg_43a L _) (by positivity)
        _ = 8 * C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 *
              ((L : ℝ) ^ ((1 : ℝ) / 100) * (L : ℝ) ^ (-(1 : ℝ) / 10)) := by ring
        _ = 8 * C_E ^ 2 * (200 * (2 : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 100) := by
            rw [← Real.rpow_add hLpos]; congr 2; norm_num
    dsimp only [C_err]; linarith
  -- Deduce `test28FejerEnergy L → Fstar^2` via `fejerL2_sqrt_add_le_43a`!
  have henergy : Tendsto test28FejerEnergy atTop (nhds (Fstar ^ 2)) := by
    obtain ⟨C_err, hCerr_pos, hCerr⟩ := herr_rate
    have herr_zero : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)))
        atTop (nhds 0) := by
      have hsq_zero : Tendsto (fun L : ℕ => fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ))
          atTop (nhds 0) := by
        refine squeeze_zero' (Filter.Eventually.of_forall fun L => fejerL2Sq_nonneg_43a L _)
          (Filter.eventually_atTop.mpr ⟨1024, hCerr⟩) ?_
        have h0 : Tendsto (fun x : ℝ => x ^ (-(9 : ℝ) / 100)) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (9 : ℝ) / 100)).congr fun x => by congr 1; ring
        have h1 := h0.comp tendsto_natCast_atTop_atTop
        simpa using h1.const_mul C_err
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    have hG_lim : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq L Gstar)) atTop (nhds Fstar) := by
      have hG_sq : ∀ L : ℕ, 1 ≤ L → fejerL2Sq L Gstar = Fstar ^ 2 * twoFreqKernel L 0 := by
        intro L hL
        rw [twoFreqKernel_zero_eq_weightSum_43a hL]
        unfold fejerL2Sq fejerWeightSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [Gstar]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF_pos,
          dyadicPhase_norm, mul_one]; ring
      have h1 : Tendsto (fun L : ℕ => fejerL2Sq L Gstar) atTop (nhds (Fstar ^ 2)) := by
        have h2 := twoFreqKernel_basic_and_near_collision.2.2.1.const_mul (Fstar ^ 2)
        rw [mul_one] at h2
        exact h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun L hL => (hG_sq L hL).symm⟩)
      simpa only [Function.comp_def, Real.sqrt_sq hF_pos.le] using (Real.continuous_sqrt.tendsto (Fstar ^ 2)).comp h1
    have hsqrt_lim : Tendsto (fun L : ℕ => Real.sqrt (test28FejerEnergy L)) atTop (nhds Fstar) := by
      have hdiff_zero : Tendsto (fun L : ℕ => Real.sqrt (test28FejerEnergy L) - Real.sqrt (fejerL2Sq L Gstar))
          atTop (nhds 0) := by
        refine squeeze_zero_norm' (a := fun L => Real.sqrt (fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)))
          (Filter.eventually_atTop.mpr ⟨1, fun L _ => ?_⟩) herr_zero
        rw [Real.norm_eq_abs, abs_le]
        have h1 := fejerL2_sqrt_add_le_43a L Gstar (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)
        have h2 := fejerL2_sqrt_add_le_43a L test28TotalDefect (fun ℓ => -(test28TotalDefect ℓ - Gstar ℓ))
        have hadd1 : (fun ℓ => Gstar ℓ + (test28TotalDefect ℓ - Gstar ℓ)) = test28TotalDefect := by
          funext ℓ; ring
        have hadd2 : (fun ℓ => test28TotalDefect ℓ + -(test28TotalDefect ℓ - Gstar ℓ)) = Gstar := by
          funext ℓ; ring
        have hneg : fejerL2Sq L (fun ℓ => -(test28TotalDefect ℓ - Gstar ℓ)) =
            fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) := by
          unfold fejerL2Sq; refine Finset.sum_congr rfl fun _ _ => by rw [norm_neg]
        rw [hadd1] at h1; rw [hadd2, hneg] at h2
        unfold test28FejerEnergy; constructor <;> linarith
      simpa using hdiff_zero.add hG_lim
    have hsq := hsqrt_lim.pow 2
    refine hsq.congr fun L => Real.sq_sqrt (fejerL2Sq_nonneg_43a L _)
  exact ⟨herr_rate, henergy⟩

private lemma test28_ray_phase_kernel_decay_43a {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ j : ℕ,
      a * (L : ℝ) ≤ (test28Ray j : ℝ) → (test28Ray j : ℝ) ≤ b * (L : ℝ) →
      twoFreqKernel L (Real.log ((test28Ray j : ℝ) / test28W j / test28RayQ) / Real.log 2) ≤
        C_r * (L : ℝ) ^ (-(1 : ℝ) / 16) ∧
      twoFreqKernel L (Real.log ((test28Ray (j + 1) : ℝ) / test28W (j + 1) / test28RayQ) / Real.log 2) ≤
        C_r * (L : ℝ) ^ (-(1 : ℝ) / 16) := by
  have hQ_pos : 0 < test28RayQ := lt_trans test28H_pos_43a test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  let c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := div_pos hlog43_pos hlog2_pos
  -- Core lemma for ANY ray index `k` with `c_1 * L ≤ r_k ≤ c_2 * L`:
  have hcore : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ k : ℕ,
        c₁ * (L : ℝ) ≤ (test28Ray k : ℝ) → (test28Ray k : ℝ) ≤ c₂ * (L : ℝ) →
        twoFreqKernel L (Real.log ((test28Ray k : ℝ) / test28W k / test28RayQ) / Real.log 2) ≤
          C * (L : ℝ) ^ (-(1 : ℝ) / 16) := by
    intro c₁ c₂ hc1 hc12
    have hc2 : 0 < c₂ := lt_trans hc1 hc12
    -- Bounds on `u_k := 1 + k / 128`: `(c₁ L / (2 Q^*))^{1/32} ≤ u_k ≤ (c₂ L / H)^{1/32}`!
    let c_lo : ℝ := (64 / (3 * (2 : ℝ) ^ (33 : ℕ) * test28RayQ * Real.log 2)) *
      ((test28H : ℝ) / c₂) ^ ((31 : ℝ) / 32)
    let C_hi : ℝ := (2 * 47 * 256 / (3 * (test28H : ℝ) * Real.log 2)) *
      (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32)
    have hclo_pos : 0 < c_lo := by have := test28H_pos_43a; positivity
    have hChi_pos : 0 < C_hi := by have := test28H_pos_43a; positivity
    -- Choose `L₁` large enough so:
    -- (1) `k ≥ 128`, (2) `C_hi * L^{-15/16} < min (1/4) ((c0 / 2) * L^{-9/10})`!
    have hlim_small : Tendsto (fun L : ℕ => C_hi * (L : ℝ) ^ (-(3 : ℝ) / 80)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (-(3 : ℝ) / 80)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 80)).congr fun x => by congr 1; ring
      have h1 := h0.comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul C_hi
    obtain ⟨L_a, hLa⟩ := (Metric.tendsto_atTop.mp hlim_small) (min (1 / 4) (c0 / 2)) (by positivity)
    let L₁ : ℕ := max (max L_a 1024) (Nat.ceil (2 * test28RayQ * (2 : ℝ) ^ (32 : ℕ) / c₁) + 1)
    refine ⟨1 / (4 * c_lo ^ 2) + 2 / (c0 ^ 2), by positivity, L₁, fun L hL k hlo hhi => ?_⟩
    have hL1 : 1 ≤ L := by dsimp only [L₁] at hL; omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hN : (test28N : ℝ) = 128 := by unfold test28N; norm_num
    have hP : test28PExp = 32 := rfl
    set u : ℝ := 1 + (k : ℝ) / 128
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hr_env := test28_ray_properties_and_non_repetition.2.2.2.2.2.2.2 k
    rw [hN, hP] at hr_env
    -- Upper bound `u ≤ (c₂ * L / H)^{1/32}`:
    have hu_le : u ≤ (c₂ * (L : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) := by
      have hpow : u ^ (32 : ℕ) ≤ c₂ * (L : ℝ) / (test28H : ℝ) := by
        rw [le_div_iff₀ test28H_pos_43a, mul_comm]; dsimp only [u]; linarith [hr_env.1, hhi]
      have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
      rw [← Real.rpow_natCast u 32, ← Real.rpow_mul hu_pos.le] at h1
      norm_num at h1; exact h1
    -- Lower bound `(c₁ * L / (2 * Q^*))^{1/32} ≤ u`:
    have hu_ge : (c₁ * (L : ℝ) / (2 * test28RayQ)) ^ ((1 : ℝ) / 32) ≤ u := by
      have hpow : c₁ * (L : ℝ) / (2 * test28RayQ) ≤ u ^ (32 : ℕ) := by
        rw [div_le_iff₀ (by positivity), mul_comm]; dsimp only [u]; linarith [hr_env.2, hlo]
      have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
      rw [← Real.rpow_natCast u 32, ← Real.rpow_mul hu_pos.le] at h1
      norm_num at h1; exact h1
    -- Hence `k ≥ 128` (`u ≥ 2`):
    have hu_ge2 : 2 ≤ u := by
      have hL_ge : 2 * test28RayQ * (2 : ℝ) ^ (32 : ℕ) / c₁ < (L : ℝ) := by
        have h1 : Nat.ceil (2 * test28RayQ * (2 : ℝ) ^ (32 : ℕ) / c₁) + 1 ≤ L :=
          le_trans (le_max_right _ _) hL
        have h2 : (Nat.ceil (2 * test28RayQ * (2 : ℝ) ^ (32 : ℕ) / c₁) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (2 * test28RayQ * (2 : ℝ) ^ (32 : ℕ) / c₁)]
      have h2pow : (2 : ℝ) ^ (32 : ℕ) ≤ c₁ * (L : ℝ) / (2 * test28RayQ) := by
        rw [le_div_iff₀ (by positivity)]
        have := (div_lt_iff₀ hc1).mp hL_ge; linarith
      have h1 := Real.rpow_le_rpow (by positivity) h2pow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 32)
      rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1; linarith
    have hk_ge128 : 128 ≤ k := by
      have h1 : (128 : ℝ) ≤ (k : ℝ) := by dsimp only [u] at hu_ge2; linarith
      exact_mod_cast h1
    -- Lower & upper bounds on `Q^* - q_k = ∑'_{r ≥ 0} d_{r + k} / (3 w_{r + k})`:
    set qk : ℝ := (test28Ray k : ℝ) / test28W k
    have hqk_geH : (test28H : ℝ) ≤ qk := (test28RayQ_summable_and_bounds_43a.2.1 k).1
    have hqk_ltQ : qk < test28RayQ := (test28RayQ_summable_and_bounds_43a.2.1 k).2
    have hqk_pos : 0 < qk := lt_of_lt_of_le test28H_pos_43a hqk_geH
    have hQsub : test28RayQ - qk = ∑' r : ℕ, (test28RayD (r + k) : ℝ) / (3 * test28W (r + k)) := by
      dsimp only [qk]; rw [test28Ray_ratio_eq_sum_43a k]; unfold test28RayQ
      have hsp := test28RayQ_summable_and_bounds_43a.1.sum_add_tsum_nat_add k
      linarith
    have htail_summ : Summable (fun r : ℕ => (test28RayD (r + k) : ℝ) / (3 * test28W (r + k))) :=
      test28RayQ_summable_and_bounds_43a.1.comp_injective (add_left_injective k)
    have hQsub_lo : (64 / (3 * (2 : ℝ) ^ (33 : ℕ))) * u ^ (-(31 : ℝ)) ≤ test28RayQ - qk := by
      rw [hQsub]
      have hsum_le := sum_le_hasSum (Finset.range k)
        (fun r _ => by have := test28W_pos_43a (r + k); positivity) htail_summ.hasSum
      have hterm_ge : ∀ r ∈ Finset.range k,
          1 / (3 * (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ)) ≤ (test28RayD (r + k) : ℝ) / (3 * test28W (r + k)) := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hd1 : (1 : ℝ) ≤ (test28RayD (r + k) : ℝ) := by
          exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 (r + k)).2.1
        have hw_lt : test28W (r + k) ≤ (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ) := by
          have h1 := (test28W_bounds_43a (r + k)).2
          rw [hN, hP] at h1
          have hbase : 1 + ((r + k : ℕ) : ℝ) / 128 ≤ 2 * u := by
            dsimp only [u]; push_cast
            have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr.le
            linarith
          have hpow : (1 + ((r + k : ℕ) : ℝ) / 128) ^ (32 : ℕ) ≤ (2 * u) ^ (32 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hbase 32
          rw [mul_pow] at hpow
          have : (2 : ℝ) * ((2 : ℝ) ^ (32 : ℕ) * u ^ (32 : ℕ)) = (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ) := by
            rw [show (33 : ℕ) = 32 + 1 by rfl, pow_succ]; ring
          linarith
        have hWp := test28W_pos_43a (r + k)
        exact div_le_div₀ (by positivity) hd1 (by positivity) (by linarith)
      have hk_ge : 64 * u ≤ (k : ℝ) := by
        dsimp only [u]
        have h128 : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge128
        linarith
      calc (64 / (3 * (2 : ℝ) ^ (33 : ℕ))) * u ^ (-(31 : ℝ))
          = (64 * u) * (1 / (3 * (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ))) := by
            rw [Real.rpow_neg hu_pos.le, show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hu_pos.ne', (show (2 : ℝ) ^ (33 : ℕ) ≠ 0 by positivity)]
        _ ≤ (k : ℝ) * (1 / (3 * (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ))) :=
            mul_le_mul_of_nonneg_right hk_ge (by positivity)
        _ = ∑ _r ∈ Finset.range k, 1 / (3 * (2 : ℝ) ^ (33 : ℕ) * u ^ (32 : ℕ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Finset.range k, (test28RayD (r + k) : ℝ) / (3 * test28W (r + k)) := Finset.sum_le_sum hterm_ge
        _ ≤ _ := hsum_le
    have hQsub_hi : test28RayQ - qk ≤ (47 * 256 / 3) * u ^ (-(30 : ℝ)) := by
      rw [hQsub]
      have hterm_le : ∀ r : ℕ, (test28RayD (r + k) : ℝ) / (3 * test28W (r + k)) ≤
          ((47 / 3) * u ^ (-(30 : ℝ))) * (1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2) := by
        intro r
        have hd : (test28RayD (r + k) : ℝ) ≤ 47 := by
          exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 (r + k)).2.2.1
        have hW := (test28W_bounds_43a (r + k)).1
        rw [hN, hP] at hW
        have hu_le_rk : u ≤ 1 + ((r + k : ℕ) : ℝ) / 128 := by
          dsimp only [u]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
        have hdiv_le : (((r + k) / 128 + 1 : ℕ) : ℝ) ≤ 1 + ((r + k : ℕ) : ℝ) / 128 := by
          have h1 : ((r + k) / 128) * 128 ≤ r + k := Nat.div_mul_le_self _ _
          have h2 : (((r + k) / 128 : ℕ) : ℝ) * 128 ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2 ⊢; linarith
        have hW_ge : u ^ (30 : ℕ) * (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2 ≤ test28W (r + k) := by
          have h1 : u ^ (30 : ℕ) * (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2 ≤
              (1 + ((r + k : ℕ) : ℝ) / 128) ^ (30 : ℕ) * (1 + ((r + k : ℕ) : ℝ) / 128) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hu_pos.le hu_le_rk 30)
              (pow_le_pow_left₀ (by positivity) hdiv_le 2) (by positivity) (by positivity)
          rw [← pow_add] at h1; exact le_trans h1 hW
        have hEq : ((47 / 3) * u ^ (-(30 : ℝ))) * (1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2) =
            47 / (3 * (u ^ (30 : ℕ) * (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [Real.rpow_neg hu_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hu_pos.ne', (show (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2 ≠ 0 by positivity)]
        rw [hEq]
        exact div_le_div₀ (by norm_num) hd (by positivity) (by linarith)
      -- Reuse `1 / ((m/128 + 1)^2)` sum `≤ 256` from the exact same block argument!
      have hinv2_summ : Summable (fun m : ℕ => 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2) ∧
          ∑' m : ℕ, 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2 ≤ 256 := by
        have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2 ≤ 256 := by
          intro N
          let K : ℕ := N / 128 + 1
          have hsub : Finset.range N ⊆ Finset.range (128 * K) := Finset.range_mono (by dsimp [K]; omega)
          have hblk : ∀ M : ℕ, ∑ m ∈ Finset.range (128 * M), 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2 =
              128 * ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (t : ℝ) ^ 2 := by
            intro M; induction M with
            | zero => simp
            | succ s ihs =>
              rw [Nat.mul_succ, Finset.sum_range_add, ihs]
              have hI : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp)]
              have h128 : ∑ x ∈ Finset.range 128, 1 / (((128 * s + x) / 128 + 1 : ℕ) : ℝ) ^ 2 =
                  128 * (1 / ((s + 1 : ℕ) : ℝ) ^ 2) := by
                have hc : ∀ x ∈ Finset.range 128,
                    (1 : ℝ) / (((128 * s + x) / 128 + 1 : ℕ) : ℝ) ^ 2 = 1 / ((s + 1 : ℕ) : ℝ) ^ 2 := by
                  intro x hx; rw [Finset.mem_range] at hx; rw [show (128 * s + x) / 128 = s by omega]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
              rw [h128]; ring
          calc ∑ m ∈ Finset.range N, 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2
              ≤ ∑ m ∈ Finset.range (128 * K), 1 / ((m / 128 + 1 : ℕ) : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = 128 * ∑ t ∈ Finset.Icc 1 K, (1 : ℝ) / (t : ℝ) ^ 2 := hblk K
            _ ≤ 256 := by linarith [sum_inv_sq_Icc_le_two_43a K]
        have hs := summable_of_sum_range_le (fun _ => by positivity) hpart
        exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩
      have hshift_summ : Summable (fun r : ℕ => 1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2) :=
        hinv2_summ.1.comp_injective (add_left_injective k)
      have hshift_le : ∑' r : ℕ, 1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2 ≤ 256 := by
        have hsp := hinv2_summ.1.sum_add_tsum_nat_add k
        have hnn : 0 ≤ ∑ r ∈ Finset.range k, 1 / ((r / 128 + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith [hinv2_summ.2]
      calc ∑' r : ℕ, (test28RayD (r + k) : ℝ) / (3 * test28W (r + k))
          ≤ ∑' r : ℕ, ((47 / 3) * u ^ (-(30 : ℝ))) * (1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2) :=
            Summable.tsum_le_tsum hterm_le htail_summ (hshift_summ.mul_left _)
        _ = ((47 / 3) * u ^ (-(30 : ℝ))) * ∑' r : ℕ, 1 / (((r + k) / 128 + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ ((47 / 3) * u ^ (-(30 : ℝ))) * 256 := mul_le_mul_of_nonneg_left hshift_le (by positivity)
        _ = (47 * 256 / 3) * u ^ (-(30 : ℝ)) := by ring
    -- Convert to `c_lo * L^{-31/32} ≤ |β| ≤ C_hi * L^{-15/16}` where `β = log(q_k / Q^*) / log 2`:
    set β : ℝ := Real.log (qk / test28RayQ) / Real.log 2
    have hβ_abs : |β| = Real.log (test28RayQ / qk) / Real.log 2 := by
      have hneg : Real.log (qk / test28RayQ) = -Real.log (test28RayQ / qk) := by
        rw [← Real.log_inv, inv_div]
      have hpos : 0 < Real.log (test28RayQ / qk) := Real.log_pos ((one_lt_div hqk_pos).mpr hqk_ltQ)
      dsimp only [β]; rw [hneg, neg_div, abs_neg, abs_of_pos (div_pos hpos hlog2_pos)]
    have hβ_lo : c_lo * (L : ℝ) ^ (-(31 : ℝ) / 32) ≤ |β| := by
      rw [hβ_abs]
      have hlog_ge : (test28RayQ - qk) / test28RayQ ≤ Real.log (test28RayQ / qk) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hQ_pos hqk_pos)
        rw [inv_div] at h1
        have h2 : 1 - qk / test28RayQ = (test28RayQ - qk) / test28RayQ := by field_simp [hQ_pos.ne']
        linarith
      have hu31 : ((test28H : ℝ) / c₂) ^ ((31 : ℝ) / 32) * (L : ℝ) ^ (-(31 : ℝ) / 32) ≤ u ^ (-(31 : ℝ)) := by
        have h1 : u ^ (31 : ℝ) ≤ (c₂ * (L : ℝ) / (test28H : ℝ)) ^ ((31 : ℝ) / 32) := by
          have h := Real.rpow_le_rpow hu_pos.le hu_le (by norm_num : (0 : ℝ) ≤ 31)
          rw [← Real.rpow_mul (by positivity)] at h
          have : (1 : ℝ) / 32 * 31 = 31 / 32 := by norm_num
          rwa [this] at h
        have h2 := inv_anti₀ (Real.rpow_pos_of_pos hu_pos _) h1
        rw [← Real.rpow_neg hu_pos.le] at h2
        have h3 : ((c₂ * (L : ℝ) / (test28H : ℝ)) ^ ((31 : ℝ) / 32))⁻¹ =
            ((test28H : ℝ) / c₂) ^ ((31 : ℝ) / 32) * (L : ℝ) ^ (-(31 : ℝ) / 32) := by
          have hinv : (c₂ * (L : ℝ) / (test28H : ℝ))⁻¹ = ((test28H : ℝ) / c₂) * (L : ℝ)⁻¹ := by
            have := test28H_pos_43a; field_simp [hc2.ne', hLpos.ne', this.ne']
          rw [← Real.inv_rpow (by positivity), hinv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le, show -(31 : ℝ) / 32 = -((31 : ℝ) / 32) by ring]
        rwa [h3] at h2
      calc c_lo * (L : ℝ) ^ (-(31 : ℝ) / 32)
          = (64 / (3 * (2 : ℝ) ^ (33 : ℕ) * test28RayQ * Real.log 2)) *
              (((test28H : ℝ) / c₂) ^ ((31 : ℝ) / 32) * (L : ℝ) ^ (-(31 : ℝ) / 32)) := by dsimp only [c_lo]; ring
        _ ≤ (64 / (3 * (2 : ℝ) ^ (33 : ℕ) * test28RayQ * Real.log 2)) * u ^ (-(31 : ℝ)) :=
            mul_le_mul_of_nonneg_left hu31 (by positivity)
        _ = ((64 / (3 * (2 : ℝ) ^ (33 : ℕ))) * u ^ (-(31 : ℝ))) / (test28RayQ * Real.log 2) := by ring
        _ ≤ (test28RayQ - qk) / (test28RayQ * Real.log 2) :=
            div_le_div_of_nonneg_right hQsub_lo (by positivity)
        _ = ((test28RayQ - qk) / test28RayQ) / Real.log 2 := by ring
        _ ≤ Real.log (test28RayQ / qk) / Real.log 2 := div_le_div_of_nonneg_right hlog_ge hlog2_pos.le
    have hβ_hi : |β| ≤ C_hi * (L : ℝ) ^ (-(15 : ℝ) / 16) := by
      rw [hβ_abs]
      have hlog_le : Real.log (test28RayQ / qk) ≤ (test28RayQ - qk) / (test28H : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hQ_pos hqk_pos)
        have h2 : test28RayQ / qk - 1 = (test28RayQ - qk) / qk := by field_simp [hqk_pos.ne']
        have h3 : (test28RayQ - qk) / qk ≤ (test28RayQ - qk) / (test28H : ℝ) :=
          div_le_div_of_nonneg_left (by linarith) test28H_pos_43a hqk_geH
        linarith
      have hu30 : u ^ (-(30 : ℝ)) ≤ (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16) := by
        have h1 : (c₁ * (L : ℝ) / (2 * test28RayQ)) ^ ((30 : ℝ) / 32) ≤ u ^ (30 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hu_ge (by norm_num : (0 : ℝ) ≤ 30)
          rw [← Real.rpow_mul (by positivity)] at h
          have : (1 : ℝ) / 32 * 30 = 30 / 32 := by norm_num
          rwa [this] at h
        have h2 := inv_anti₀ (by positivity) h1
        rw [← Real.rpow_neg hu_pos.le] at h2
        have h3 : ((c₁ * (L : ℝ) / (2 * test28RayQ)) ^ ((30 : ℝ) / 32))⁻¹ =
            (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16) := by
          have hinv : (c₁ * (L : ℝ) / (2 * test28RayQ))⁻¹ = (2 * test28RayQ / c₁) * (L : ℝ)⁻¹ := by
            field_simp [hc1.ne', hLpos.ne', hQ_pos.ne']
          rw [← Real.inv_rpow (by positivity), hinv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le, show -(15 : ℝ) / 16 = -((30 : ℝ) / 32) by norm_num]
        rwa [h3] at h2
      calc Real.log (test28RayQ / qk) / Real.log 2
          ≤ ((test28RayQ - qk) / (test28H : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
        _ ≤ ((47 * 256 / 3) * u ^ (-(30 : ℝ))) / ((test28H : ℝ) * Real.log 2) := by
            rw [div_div]; exact div_le_div_of_nonneg_right hQsub_hi (by positivity)
        _ ≤ ((47 * 256 / 3) * ((2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16))) /
              ((test28H : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu30 (by positivity)) (by positivity)
        _ ≤ C_hi * (L : ℝ) ^ (-(15 : ℝ) / 16) := by
            dsimp only [C_hi]; have hnn : 0 ≤ (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16) := by positivity
            have h1 : (47 * 256 / 3) * ((2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16)) /
                ((test28H : ℝ) * Real.log 2) =
                (1 / 2 : ℝ) * (2 * 47 * 256 / (3 * (test28H : ℝ) * Real.log 2) *
                  (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16)) := by ring
            have hnn2 : 0 ≤ (2 * 47 * 256 / (3 * (test28H : ℝ) * Real.log 2) *
                (2 * test28RayQ / c₁) ^ ((30 : ℝ) / 32) * (L : ℝ) ^ (-(15 : ℝ) / 16)) := by
              have := test28H_pos_43a; positivity
            linarith
    -- Check `|β| < 1/4` AND `|β| ≤ (c0 / 2) * L^{-9/10}`:
    have hLa_lt := hLa L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hLa_lt
    have hβ_lt_quarter : |β| < 1 / 4 := by
      have h1 : (L : ℝ) ^ (-(15 : ℝ) / 16) ≤ (L : ℝ) ^ (-(3 : ℝ) / 80) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL1) (by norm_num)
      have h2 := lt_of_lt_of_le hLa_lt (min_le_left _ _)
      nlinarith
    have hβ_le_half_sep : |β| ≤ (c0 / 2) * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
      have h1 : (L : ℝ) ^ (-(15 : ℝ) / 16) = (L : ℝ) ^ (-(3 : ℝ) / 80) * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
        rw [← Real.rpow_add hLpos]; congr 1; norm_num
      have h2 := lt_of_lt_of_le hLa_lt (min_le_right _ _)
      rw [h1] at hβ_hi
      have hnn : 0 ≤ (L : ℝ) ^ (-(9 : ℝ) / 10) := by positivity
      nlinarith
    -- Bound `twoFreqKernel L β` by splitting `m = 0` (`O(L^{-1/16})`) and `m ≠ 0` (`O(L^{-1/10})`)!
    unfold twoFreqKernel
    have hM1 : 1 ≤ fejerOrder L := fejerOrder_ge_one_43a L
    have h0_mem : (0 : ℤ) ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ) := by
      rw [Finset.mem_Ioo]; omega
    rw [← Finset.add_sum_erase _ _ h0_mem]
    -- `m = 0` term:
    have hm0_bd : (1 - (|(0 : ℤ)| : ℝ) / (fejerOrder L : ℝ)) *
        fejerNormalizedKernel L (β + ((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) ≤
        (1 / (4 * c_lo ^ 2)) * (L : ℝ) ^ (-(1 : ℝ) / 16) := by
      simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul, add_zero]
      have hd_eq : distToInt β = |β| := by
        unfold distToInt
        have hround : round β = 0 := by
          rw [round_eq]
          have h1 : (0 : ℝ) ≤ β + 1 / 2 := by linarith [(abs_lt.mp hβ_lt_quarter).1]
          have h2 : β + 1 / 2 < 1 := by linarith [(abs_lt.mp hβ_lt_quarter).2]
          exact Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
        rw [hround, Int.cast_zero, sub_zero]
      have hd_pos : 0 < distToInt β := by rw [hd_eq]; exact lt_of_lt_of_le (by positivity) hβ_lo
      have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL1 hd_pos
      rw [hd_eq] at hP
      have hsq : (c_lo * (L : ℝ) ^ (-(31 : ℝ) / 32)) ^ 2 ≤ |β| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hβ_lo 2
      calc fejerNormalizedKernel L β
          ≤ 1 / (4 * (L : ℝ) ^ 2 * |β| ^ 2) := hP
        _ ≤ 1 / (4 * (L : ℝ) ^ 2 * (c_lo * (L : ℝ) ^ (-(31 : ℝ) / 32)) ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
        _ = (1 / (4 * c_lo ^ 2)) * (L : ℝ) ^ (-(1 : ℝ) / 16) := by
            have hpow : (L : ℝ) ^ 2 * ((L : ℝ) ^ (-(31 : ℝ) / 32)) ^ 2 = (L : ℝ) ^ ((1 : ℝ) / 16) := by
              rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_natCast ((L : ℝ) ^ (-(31 : ℝ) / 32)) 2,
                ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]; congr 1; norm_num
            rw [mul_pow, show 4 * (L : ℝ) ^ 2 * (c_lo ^ 2 * ((L : ℝ) ^ (-(31 : ℝ) / 32)) ^ 2) =
              4 * c_lo ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (-(31 : ℝ) / 32)) ^ 2) by ring, hpow,
              show -(1 : ℝ) / 16 = -((1 : ℝ) / 16) by ring, Real.rpow_neg hLpos.le]
            field_simp [hclo_pos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    -- `m ≠ 0` terms:
    have hmnz_bd : ∑ m ∈ (Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0,
        (1 - (|m| : ℝ) / (fejerOrder L : ℝ)) *
          fejerNormalizedKernel L (β + (m : ℝ) * (Real.log 3 / Real.log 2)) ≤
        (2 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 16) := by
      have hM_le := fejerOrder_le_rpow_43a hL1
      have hterm : ∀ m ∈ (Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0,
          (1 - (|m| : ℝ) / (fejerOrder L : ℝ)) *
            fejerNormalizedKernel L (β + (m : ℝ) * (Real.log 3 / Real.log 2)) ≤
          (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by
        intro m hm
        have hm_ne : m ≠ 0 := (Finset.mem_erase.mp hm).1
        have hm_mem := Finset.mem_Ioo.mp (Finset.mem_erase.mp hm).2
        have hm_leM : (m.natAbs : ℝ) ≤ (fejerOrder L : ℝ) := by exact_mod_cast (show m.natAbs ≤ fejerOrder L by omega)
        have hm_leL : (m.natAbs : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := le_trans hm_leM hM_le
        have hsep := distToInt_mul_log2_three_ge_pow_nine hm_ne
        have hsep_L : c0 * (L : ℝ) ^ (-(9 : ℝ) / 10) ≤ distToInt ((m : ℝ) * (Real.log 3 / Real.log 2)) := by
          have hpow : (m.natAbs : ℝ) ^ (9 : ℕ) ≤ (L : ℝ) ^ ((9 : ℝ) / 10) := by
            have h1 := pow_le_pow_left₀ (by positivity) hm_leL 9
            rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 10)) 9, ← Real.rpow_mul hLpos.le] at h1
            have : (1 : ℝ) / 10 * ((9 : ℕ) : ℝ) = 9 / 10 := by norm_num
            rwa [this] at h1
          have h1 : c0 / (L : ℝ) ^ ((9 : ℝ) / 10) ≤ c0 / (m.natAbs : ℝ) ^ 9 :=
            div_le_div_of_nonneg_left hc0_pos.le (by positivity) hpow
          have h2 : c0 / (L : ℝ) ^ ((9 : ℝ) / 10) = c0 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
            rw [show -(9 : ℝ) / 10 = -((9 : ℝ) / 10) by ring, Real.rpow_neg hLpos.le, div_eq_mul_inv]
          linarith
        have hdist_ge : (c0 / 2) * (L : ℝ) ^ (-(9 : ℝ) / 10) ≤
            distToInt (β + (m : ℝ) * (Real.log 3 / Real.log 2)) := by
          have htri := distToInt_add_le_43a (β + (m : ℝ) * (Real.log 3 / Real.log 2)) (-β)
          have hsimp : β + (m : ℝ) * (Real.log 3 / Real.log 2) + -β = (m : ℝ) * (Real.log 3 / Real.log 2) := by ring
          rw [hsimp] at htri
          have hd_negβ : distToInt (-β) ≤ |β| := by
            have h1 := distToInt_le_abs_sub_int (-β) 0; simpa using h1
          linarith
        have hdist_pos : 0 < distToInt (β + (m : ℝ) * (Real.log 3 / Real.log 2)) :=
          lt_of_lt_of_le (by positivity) hdist_ge
        have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL1 hdist_pos
        have hw_le1 : 1 - (|m| : ℝ) / (fejerOrder L : ℝ) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ (|m| : ℝ) / (fejerOrder L : ℝ) by positivity]
        calc (1 - (|m| : ℝ) / (fejerOrder L : ℝ)) *
                fejerNormalizedKernel L (β + (m : ℝ) * (Real.log 3 / Real.log 2))
            ≤ 1 * (1 / (4 * (L : ℝ) ^ 2 * distToInt (β + (m : ℝ) * (Real.log 3 / Real.log 2)) ^ 2)) :=
              mul_le_mul hw_le1 hP (fejerNormalizedKernel_nonneg_43a L _) zero_le_one
          _ ≤ 1 / (4 * (L : ℝ) ^ 2 * ((c0 / 2) * (L : ℝ) ^ (-(9 : ℝ) / 10)) ^ 2) := by
              rw [one_mul]
              exact one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdist_ge 2) (by positivity))
          _ = (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := by
              have hpow : (L : ℝ) ^ 2 * ((L : ℝ) ^ (-(9 : ℝ) / 10)) ^ 2 = (L : ℝ) ^ ((1 : ℝ) / 5) := by
                rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_natCast ((L : ℝ) ^ (-(9 : ℝ) / 10)) 2,
                  ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]; congr 1; norm_num
              rw [mul_pow, show 4 * (L : ℝ) ^ 2 * ((c0 / 2) ^ 2 * ((L : ℝ) ^ (-(9 : ℝ) / 10)) ^ 2) =
                c0 ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (-(9 : ℝ) / 10)) ^ 2) by ring, hpow,
                show -(1 : ℝ) / 5 = -((1 : ℝ) / 5) by ring, Real.rpow_neg hLpos.le]
              field_simp [hc0_pos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
      have hcard_le : (((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0).card : ℝ) ≤
          2 * (L : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 : ((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0).card ≤ 2 * fejerOrder L := by
          have := Finset.card_erase_le (s := Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)) (a := 0)
          rw [Int.card_Ioo] at this; omega
        have h2 : (((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0).card : ℝ) ≤
            2 * (fejerOrder L : ℝ) := by exact_mod_cast h1
        linarith
      calc ∑ m ∈ (Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0,
              (1 - (|m| : ℝ) / (fejerOrder L : ℝ)) *
                fejerNormalizedKernel L (β + (m : ℝ) * (Real.log 3 / Real.log 2))
          ≤ ∑ _m ∈ (Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0,
              (1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5) := Finset.sum_le_sum hterm
        _ = (((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).erase 0).card : ℝ) *
              ((1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (L : ℝ) ^ ((1 : ℝ) / 10)) * ((1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (2 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
            rw [show (2 * (L : ℝ) ^ ((1 : ℝ) / 10)) * ((1 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 5)) =
              (2 / c0 ^ 2) * ((L : ℝ) ^ ((1 : ℝ) / 10) * (L : ℝ) ^ (-(1 : ℝ) / 5)) by ring,
              ← Real.rpow_add hLpos]; congr 2; norm_num
        _ ≤ (2 / c0 ^ 2) * (L : ℝ) ^ (-(1 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL1) (by norm_num))
              (by positivity)
    linarith
  -- Apply `hcore` to `[a / 2, 2 * b]` (which contains BOTH `r_j` and `r_{j+1}` for `r_j ∈ [a L, b L]`!)
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨C, hC_pos, L₁, hL₁⟩ := hcore (a / 2) (2 * b) (by positivity) (by linarith)
  refine ⟨C, hC_pos, max L₁ (Nat.ceil (47 / b) + 1), fun L hL j hlo hhi => ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hrj1_lo : (a / 2) * (L : ℝ) ≤ (test28Ray (j + 1) : ℝ) := by
    have hstep : (2 : ℝ) ^ (test28A j) * (test28Ray (j + 1) : ℝ) =
        3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
      exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).1
    have hpow_le : (2 : ℝ) ^ (test28A j) ≤ 4 := by
      rcases test28A_mem_43a j with h | h <;> rw [h] <;> norm_num
    have hd_nn : (0 : ℝ) ≤ (test28RayD j : ℝ) := Nat.cast_nonneg _
    have hr1_nn : (0 : ℝ) ≤ (test28Ray (j + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hrj1_hi : (test28Ray (j + 1) : ℝ) ≤ (2 * b) * (L : ℝ) := by
    have hstep : (2 : ℝ) ^ (test28A j) * (test28Ray (j + 1) : ℝ) =
        3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
      exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).1
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (test28A j) := by
      rcases test28A_mem_43a j with h | h <;> rw [h] <;> norm_num
    have hd_le : (test28RayD j : ℝ) ≤ 47 := by
      exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).2.2.1
    have h47_le : 47 ≤ b * (L : ℝ) := by
      have h1 : Nat.ceil (47 / b) + 1 ≤ L := le_trans (le_max_right _ _) hL
      have h2 : (Nat.ceil (47 / b) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      have h3 := Nat.le_ceil (47 / b)
      have h4 : 47 / b ≤ (L : ℝ) := by linarith
      have h5 := (div_le_iff₀ hb).mp h4
      linarith
    have hr1_nn : (0 : ℝ) ≤ (test28Ray (j + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact ⟨hL₁ L hL_ge1 j (by linarith) (by linarith), hL₁ L hL_ge1 (j + 1) hrj1_lo hrj1_hi⟩

private lemma sum_twoFreqKernel_Y_band_le_43a {c₁ c₂ : ℝ} (hc1 : 0 < c₁) (hc12 : c₁ < c₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ φ : ℝ,
      ∑ m ∈ (Finset.range (Nat.floor (c₂ * (L : ℝ)) + 1)).filter
          (fun m => c₁ * (L : ℝ) ≤ (test28YPt m : ℝ) ∧ (test28YPt m : ℝ) ≤ c₂ * (L : ℝ)),
        twoFreqKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 + φ) ≤
      C * (fejerOrder L : ℝ) := by
  have hc2 : 0 < c₂ := lt_trans hc1 hc12
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let D : ℝ := Real.log (c₂ / c₁) / Real.log 2
  have hD_pos : 0 < D := div_pos (Real.log_pos ((one_lt_div hc1).mpr hc12)) hlog2_pos
  let mult : ℕ := Nat.floor (c₂ * Real.log 2 / 12) + 1
  let nCount : ℕ := Nat.ceil D + 5
  refine ⟨6 * (nCount : ℝ) * (mult : ℝ), by positivity, fun L hL φ => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let S : Finset ℕ := (Finset.range (Nat.floor (c₂ * (L : ℝ)) + 1)).filter
    (fun m => c₁ * (L : ℝ) ≤ (test28YPt m : ℝ) ∧ (test28YPt m : ℝ) ≤ c₂ * (L : ℝ))
  -- Prove the uniform `P_L` sum bound `∑_{m ∈ S} P_L(log₂(y_m) + ψ) ≤ 3 * nCount * mult` for EVERY `ψ : ℝ`!
  have hsingle : ∀ ψ : ℝ,
      ∑ m ∈ S, fejerNormalizedKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 + ψ) ≤
        3 * (nCount : ℝ) * (mult : ℝ) := by
    intro ψ
    let θ : ℕ → ℝ := fun m => Real.log (test28YPt m : ℝ) / Real.log 2 + ψ
    let A : ℝ := Real.log (c₁ * (L : ℝ)) / Real.log 2 + ψ
    let Nset : Finset ℤ := Finset.Icc (⌊A⌋ - 1) (⌈A + D⌉ + 1)
    have hN_card : (Nset.card : ℝ) ≤ (nCount : ℝ) := by
      dsimp only [Nset, nCount]
      have hA1 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
      have hA2 : A < (⌊A⌋ : ℝ) + 1 := Int.lt_floor_add_one A
      have hB1 : A + D ≤ (⌈A + D⌉ : ℝ) := Int.le_ceil (A + D)
      have hB2 : (⌈A + D⌉ : ℝ) < A + D + 1 := Int.ceil_lt_add_one (A + D)
      have hD1 : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
      have hle : ⌈A + D⌉ + 1 - (⌊A⌋ - 1) + 1 ≤ (Nat.ceil D : ℤ) + 5 := by
        have hreal : ((⌈A + D⌉ + 1 - (⌊A⌋ - 1) + 1 : ℤ) : ℝ) < ((Nat.ceil D : ℤ) + 5 : ℤ) := by
          push_cast; linarith
        exact_mod_cast hreal.le
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌈A + D⌉ + 1 + 1 - (⌊A⌋ - 1) := by
        have hreal : (0 : ℝ) ≤ ((⌈A + D⌉ + 1 + 1 - (⌊A⌋ - 1) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hreal
      have hnat : (⌈A + D⌉ + 1 + 1 - (⌊A⌋ - 1)).toNat ≤ Nat.ceil D + 5 := by omega
      exact_mod_cast hnat
    -- Every `m ∈ S` has `round (θ m) ∈ Nset`:
    have hround_mem : ∀ m ∈ S, round (θ m) ∈ Nset := by
      intro m hm
      have hbd := (Finset.mem_filter.mp hm).2
      have hθ_lo : A ≤ θ m := by
        dsimp only [A, θ]
        have := Real.log_le_log (by positivity) hbd.1
        linarith [div_le_div_of_nonneg_right this hlog2_pos.le]
      have hθ_hi : θ m ≤ A + D := by
        dsimp only [A, D, θ]
        have h1 : Real.log (test28YPt m : ℝ) ≤ Real.log (c₂ * (L : ℝ)) :=
          Real.log_le_log (by linarith [hbd.1, show (0 : ℝ) < c₁ * (L : ℝ) by positivity]) hbd.2
        have h2 : Real.log (c₂ * (L : ℝ)) = Real.log (c₁ * (L : ℝ)) + Real.log (c₂ / c₁) := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1; field_simp [hc1.ne']
        have h3 := div_le_div_of_nonneg_right h1 hlog2_pos.le
        rw [h2, add_div] at h3; linarith
      have hr_bd := abs_sub_round (θ m)
      have hlo_r : ((⌊A⌋ - 1 : ℤ) : ℝ) < (round (θ m) : ℝ) + 1 := by
        push_cast; linarith [Int.floor_le A, (abs_le.mp hr_bd).2]
      have hhi_r : (round (θ m) : ℝ) < ((⌈A + D⌉ + 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith [Int.le_ceil (A + D), (abs_le.mp hr_bd).1]
      have hlo_z : ⌊A⌋ - 1 ≤ round (θ m) := by
        have : ⌊A⌋ - 1 < round (θ m) + 1 := by exact_mod_cast hlo_r
        omega
      have hhi_z : round (θ m) ≤ ⌈A + D⌉ + 1 := by
        have : round (θ m) < ⌈A + D⌉ + 1 + 1 := by exact_mod_cast hhi_r
        omega
      exact Finset.mem_Icc.mpr ⟨hlo_z, hhi_z⟩
    -- Partition `S` by `n = round (θ m) ∈ Nset`:
    have hpart_N : ∑ m ∈ S, fejerNormalizedKernel L (θ m) =
        ∑ n ∈ Nset, ∑ m ∈ S.filter (fun m => round (θ m) = n), fejerNormalizedKernel L (θ m) := by
      rw [← Finset.sum_fiberwise_of_maps_to hround_mem]
    rw [hpart_N]
    -- For each `n ∈ Nset`, bucket `S_n := S.filter (round (θ m) = n)` by `k(m) = ⌊L * (θ m - n)⌋`:
    have hper_n : ∀ n ∈ Nset,
        ∑ m ∈ S.filter (fun m => round (θ m) = n), fejerNormalizedKernel L (θ m) ≤ 3 * (mult : ℝ) := by
      intro n _
      let Sn : Finset ℕ := S.filter (fun m => round (θ m) = n)
      let kfun : ℕ → ℤ := fun m => ⌊(L : ℝ) * (θ m - (n : ℝ))⌋
      let Kset : Finset ℤ := Finset.Icc (-(L : ℤ) - 1) ((L : ℤ) + 1)
      have hk_mem : ∀ m ∈ Sn, kfun m ∈ Kset := by
        intro m hm
        have hrm : round (θ m) = n := (Finset.mem_filter.mp hm).2
        have habs : |θ m - (n : ℝ)| ≤ 1 / 2 := by rw [← hrm]; exact abs_sub_round (θ m)
        have hmul : |(L : ℝ) * (θ m - (n : ℝ))| ≤ (L : ℝ) / 2 := by
          rw [abs_mul, abs_of_pos hLpos]
          have := mul_le_mul_of_nonneg_left habs hLpos.le
          linarith
        have hlo : (-(L : ℤ) - 1 : ℤ) ≤ kfun m := by
          have : (-(L : ℤ) - 1 : ℝ) ≤ (L : ℝ) * (θ m - (n : ℝ)) := by push_cast; linarith [(abs_le.mp hmul).1]
          exact Int.le_floor.mpr (by exact_mod_cast this)
        have hhi : kfun m ≤ (L : ℤ) + 1 := by
          have : (kfun m : ℝ) ≤ (L : ℝ) + 1 := le_trans (Int.floor_le _) (by linarith [(abs_le.mp hmul).2])
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
      -- Every fiber `Sn.filter (kfun m = k)` has cardinality `≤ mult`!
      have hfib_card : ∀ k : ℤ, (Sn.filter (fun m => kfun m = k)).card ≤ mult := by
        intro k
        let Fk : Finset ℕ := Sn.filter (fun m => kfun m = k)
        by_cases hne : Fk.Nonempty
        · let m0 : ℕ := Fk.min' hne
          have hm0_mem : m0 ∈ Fk := Finset.min'_mem Fk hne
          have hsub : Fk ⊆ Finset.Ico m0 (m0 + mult) := by
            intro m hm
            have hm_ge : m0 ≤ m := Finset.min'_le Fk m hm
            rw [Finset.mem_Ico]
            refine ⟨hm_ge, ?_⟩
            have hk1 : kfun m0 = k := (Finset.mem_filter.mp hm0_mem).2
            have hk2 : kfun m = k := (Finset.mem_filter.mp hm).2
            have hθ_diff : θ m - θ m0 < 1 / (L : ℝ) := by
              have h1 := Int.floor_le ((L : ℝ) * (θ m0 - (n : ℝ)))
              have h2 := Int.lt_floor_add_one ((L : ℝ) * (θ m - (n : ℝ)))
              change ((kfun m0 : ℤ) : ℝ) ≤ _ at h1
              change _ < ((kfun m : ℤ) : ℝ) + 1 at h2
              rw [hk1] at h1
              rw [hk2] at h2
              have h3 : (L : ℝ) * (θ m - θ m0) < 1 := by linarith
              exact (lt_div_iff₀' hLpos).mpr h3
            have hm_S : m ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
            have hm0_S : m0 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hm0_mem).1).1
            have hym_le : (test28YPt m : ℝ) ≤ c₂ * (L : ℝ) := (Finset.mem_filter.mp hm_S).2.2
            have hym_pos : (0 : ℝ) < (test28YPt m : ℝ) := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hm_S).2.1
            have hym0_pos : (0 : ℝ) < (test28YPt m0 : ℝ) := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hm0_S).2.1
            have hθ_low : (12 * ((m - m0 : ℕ) : ℝ)) / (c₂ * (L : ℝ) * Real.log 2) ≤ θ m - θ m0 := by
              dsimp only [θ]
              have hsub_log : Real.log (test28YPt m : ℝ) / Real.log 2 + ψ -
                  (Real.log (test28YPt m0 : ℝ) / Real.log 2 + ψ) =
                  Real.log ((test28YPt m : ℝ) / (test28YPt m0 : ℝ)) / Real.log 2 := by
                rw [Real.log_div hym_pos.ne' hym0_pos.ne']; ring
              rw [hsub_log]
              have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hym_pos hym0_pos)
              rw [inv_div] at hlo
              have hdiff_y : (test28YPt m : ℝ) - (test28YPt m0 : ℝ) = 12 * ((m - m0 : ℕ) : ℝ) := by
                unfold test28YPt; rw [Nat.cast_sub hm_ge]; push_cast; ring
              have h1 : 1 - (test28YPt m0 : ℝ) / (test28YPt m : ℝ) =
                  12 * ((m - m0 : ℕ) : ℝ) / (test28YPt m : ℝ) := by
                rw [← hdiff_y]; field_simp [hym_pos.ne']
              have h2 : 12 * ((m - m0 : ℕ) : ℝ) / (c₂ * (L : ℝ)) ≤
                  12 * ((m - m0 : ℕ) : ℝ) / (test28YPt m : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hym_pos hym_le
              calc (12 * ((m - m0 : ℕ) : ℝ)) / (c₂ * (L : ℝ) * Real.log 2)
                  = (12 * ((m - m0 : ℕ) : ℝ) / (c₂ * (L : ℝ))) / Real.log 2 := by ring
                _ ≤ Real.log ((test28YPt m : ℝ) / (test28YPt m0 : ℝ)) / Real.log 2 :=
                    div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
            have hmdiff_lt : ((m - m0 : ℕ) : ℝ) < c₂ * Real.log 2 / 12 := by
              have h1 : 12 * ((m - m0 : ℕ) : ℝ) / (c₂ * (L : ℝ) * Real.log 2) < 1 / (L : ℝ) :=
                lt_of_le_of_lt hθ_low hθ_diff
              rw [div_lt_div_iff₀ (by positivity) hLpos] at h1
              have h2 : 12 * ((m - m0 : ℕ) : ℝ) < c₂ * Real.log 2 := by nlinarith
              linarith
            have hmdiff_nat : m - m0 < mult := by
              dsimp only [mult]
              have h1 : ((m - m0 : ℕ) : ℝ) < (Nat.floor (c₂ * Real.log 2 / 12) : ℝ) + 1 :=
                lt_trans hmdiff_lt (Nat.lt_floor_add_one _)
              exact_mod_cast h1
            omega
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ico]; omega)
        · dsimp only [Fk] at hne
          rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      -- Bound each `k`-bucket and sum over `Kset`:
      let bnd : ℤ → ℝ := fun k =>
        if k = 0 ∨ k = -1 then 1
        else if 1 ≤ k then 1 / (4 * (k : ℝ) ^ 2)
        else 1 / (4 * ((-k - 1 : ℤ) : ℝ) ^ 2)
      have hterm_k : ∀ k ∈ Kset,
          ∑ m ∈ Sn.filter (fun m => kfun m = k), fejerNormalizedKernel L (θ m) ≤ (mult : ℝ) * bnd k := by
        intro k _
        have hpt : ∀ m ∈ Sn.filter (fun m => kfun m = k), fejerNormalizedKernel L (θ m) ≤ bnd k := by
          intro m hm
          have hrm : round (θ m) = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hkm : kfun m = k := (Finset.mem_filter.mp hm).2
          have hdist_eq : distToInt (θ m) = |θ m - (n : ℝ)| := by unfold distToInt; rw [hrm]
          dsimp only [bnd]
          split_ifs with h01 hpos
          · exact fejerNormalizedKernel_le_one_43a hL _
          · have hlo : (k : ℝ) / (L : ℝ) ≤ distToInt (θ m) := by
              rw [hdist_eq]
              have h1 := Int.floor_le ((L : ℝ) * (θ m - (n : ℝ)))
              change ((kfun m : ℤ) : ℝ) ≤ _ at h1; rw [hkm] at h1
              have h2 : (k : ℝ) / (L : ℝ) ≤ θ m - (n : ℝ) := (div_le_iff₀' hLpos).mpr h1
              exact le_trans h2 (le_abs_self _)
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
            have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL (lt_of_lt_of_le (by positivity) hlo)
            calc fejerNormalizedKernel L (θ m)
                ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt (θ m) ^ 2) := hP
              _ ≤ 1 / (4 * (L : ℝ) ^ 2 * ((k : ℝ) / (L : ℝ)) ^ 2) :=
                  one_div_le_one_div_of_le (by positivity)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by positivity))
              _ = 1 / (4 * (k : ℝ) ^ 2) := by field_simp [hLpos.ne', hk_pos.ne']
          · have hk_le : k ≤ -2 := by omega
            have hlo : ((-k - 1 : ℤ) : ℝ) / (L : ℝ) ≤ distToInt (θ m) := by
              rw [hdist_eq]
              have h1 := Int.lt_floor_add_one ((L : ℝ) * (θ m - (n : ℝ)))
              change _ < ((kfun m : ℤ) : ℝ) + 1 at h1; rw [hkm] at h1
              have h2 : ((-k - 1 : ℤ) : ℝ) ≤ -(L : ℝ) * (θ m - (n : ℝ)) := by push_cast; linarith
              have h3 : ((-k - 1 : ℤ) : ℝ) / (L : ℝ) ≤ -(θ m - (n : ℝ)) := (div_le_iff₀' hLpos).mpr (by linarith)
              exact le_trans h3 (neg_le_abs _)
            have hk_pos : (0 : ℝ) < ((-k - 1 : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < -k - 1 by omega)
            have hP := fejerNormalizedKernel_le_inv_dist_sq_43a hL (lt_of_lt_of_le (by positivity) hlo)
            calc fejerNormalizedKernel L (θ m)
                ≤ 1 / (4 * (L : ℝ) ^ 2 * distToInt (θ m) ^ 2) := hP
              _ ≤ 1 / (4 * (L : ℝ) ^ 2 * (((-k - 1 : ℤ) : ℝ) / (L : ℝ)) ^ 2) :=
                  one_div_le_one_div_of_le (by positivity)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) (by positivity))
              _ = 1 / (4 * ((-k - 1 : ℤ) : ℝ) ^ 2) := by field_simp [hLpos.ne', hk_pos.ne']
        calc ∑ m ∈ Sn.filter (fun m => kfun m = k), fejerNormalizedKernel L (θ m)
            ≤ ∑ _m ∈ Sn.filter (fun m => kfun m = k), bnd k := Finset.sum_le_sum hpt
          _ = ((Sn.filter (fun m => kfun m = k)).card : ℝ) * bnd k := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (mult : ℝ) * bnd k := mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card k)
              (by dsimp only [bnd]; split_ifs <;> positivity)
      -- Sum `bnd k` over `Kset = {0, -1} ∪ [1, L + 1] ∪ [-L - 1, -2]` ≤ 2 + 2 * (1/4) * 2 = 3!
      have hsum_bnd : ∑ k ∈ Kset, bnd k ≤ 3 := by
        have hpart : Kset = ({0, -1} : Finset ℤ) ∪ Finset.Icc (1 : ℤ) ((L : ℤ) + 1) ∪
            Finset.Icc (-(L : ℤ) - 1) (-2 : ℤ) := by
          ext x; simp only [Kset, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; omega
        have hd1 : Disjoint ({0, -1} : Finset ℤ) (Finset.Icc (1 : ℤ) ((L : ℤ) + 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rw [Finset.mem_Icc] at h2; omega
        have hd2 : Disjoint (({0, -1} : Finset ℤ) ∪ Finset.Icc (1 : ℤ) ((L : ℤ) + 1))
            (Finset.Icc (-(L : ℤ) - 1) (-2 : ℤ)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1]
        have hs0 : ∑ k ∈ ({0, -1} : Finset ℤ), bnd k = 2 := by
          rw [Finset.sum_pair (by decide)]; dsimp only [bnd]; norm_num
        have hsp : ∑ k ∈ Finset.Icc (1 : ℤ) ((L : ℤ) + 1), bnd k ≤ 1 / 2 := by
          have hbij : ∑ k ∈ Finset.Icc (1 : ℤ) ((L : ℤ) + 1), bnd k =
              (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 (L + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
            · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
            · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨(r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk
              dsimp only [bnd]
              simp only [show ¬ (k = 0 ∨ k = -1) by omega, hk.1, ↓reduceIte,
                show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
              ring
          rw [hbij]; linarith [sum_inv_sq_Icc_le_two_43a (L + 1)]
        have hsn : ∑ k ∈ Finset.Icc (-(L : ℤ) - 1) (-2 : ℤ), bnd k ≤ 1 / 2 := by
          have hbij : ∑ k ∈ Finset.Icc (-(L : ℤ) - 1) (-2 : ℤ), bnd k =
              (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 L, (1 : ℝ) / (r : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => (-k - 1).toNat) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
            · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
            · intro r hr; rw [Finset.mem_Icc] at hr
              exact ⟨-(r : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk
              dsimp only [bnd]
              simp only [show ¬ (k = 0 ∨ k = -1) by omega, show ¬ (1 ≤ k) by omega, ↓reduceIte,
                show ((-k - 1).toNat : ℝ) = ((-k - 1 : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
              ring
          rw [hbij]; linarith [sum_inv_sq_Icc_le_two_43a L]
        linarith
      rw [← Finset.sum_fiberwise_of_maps_to hk_mem]
      calc ∑ k ∈ Kset, ∑ m ∈ Sn.filter (fun m => kfun m = k), fejerNormalizedKernel L (θ m)
          ≤ ∑ k ∈ Kset, (mult : ℝ) * bnd k := Finset.sum_le_sum hterm_k
        _ = (mult : ℝ) * ∑ k ∈ Kset, bnd k := by rw [← Finset.mul_sum]
        _ ≤ (mult : ℝ) * 3 := mul_le_mul_of_nonneg_left hsum_bnd (by positivity)
        _ = 3 * (mult : ℝ) := by ring
    calc ∑ n ∈ Nset, ∑ m ∈ S.filter (fun m => round (θ m) = n), fejerNormalizedKernel L (θ m)
        ≤ ∑ _n ∈ Nset, 3 * (mult : ℝ) := Finset.sum_le_sum hper_n
      _ = (Nset.card : ℝ) * (3 * (mult : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (nCount : ℝ) * (3 * (mult : ℝ)) := mul_le_mul_of_nonneg_right hN_card (by positivity)
      _ = 3 * (nCount : ℝ) * (mult : ℝ) := by ring
  -- Sum over `j ∈ Ioo (-M(L)) M(L)`:
  unfold twoFreqKernel
  rw [Finset.sum_comm]
  have hM_card : ((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).card : ℝ) ≤ 2 * (fejerOrder L : ℝ) := by
    rw [Int.card_Ioo]
    have : (fejerOrder L : ℤ) - (-(fejerOrder L : ℤ)) - 1 ≤ 2 * (fejerOrder L : ℤ) := by omega
    have hnat : ((fejerOrder L : ℤ) - (-(fejerOrder L : ℤ)) - 1).toNat ≤ 2 * fejerOrder L := by omega
    exact_mod_cast hnat
  calc ∑ j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
          ∑ m ∈ S, (1 - (|j| : ℝ) / (fejerOrder L : ℝ)) *
            fejerNormalizedKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 + φ +
              (j : ℝ) * (Real.log 3 / Real.log 2))
      ≤ ∑ j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ),
          ∑ m ∈ S, fejerNormalizedKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 +
            (φ + (j : ℝ) * (Real.log 3 / Real.log 2))) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
        rw [add_assoc]
        have hw : 1 - (|j| : ℝ) / (fejerOrder L : ℝ) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ (|j| : ℝ) / (fejerOrder L : ℝ) by positivity]
        calc _ ≤ 1 * fejerNormalizedKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 +
                (φ + (j : ℝ) * (Real.log 3 / Real.log 2))) :=
              mul_le_mul_of_nonneg_right hw (fejerNormalizedKernel_nonneg_43a L _)
          _ = _ := one_mul _
    _ ≤ ∑ _j ∈ Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ), 3 * (nCount : ℝ) * (mult : ℝ) :=
        Finset.sum_le_sum fun j _ => hsingle (φ + (j : ℝ) * (Real.log 3 / Real.log 2))
    _ = ((Finset.Ioo (-(fejerOrder L : ℤ)) (fejerOrder L : ℤ)).card : ℝ) * (3 * (nCount : ℝ) * (mult : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (fejerOrder L : ℝ)) * (3 * (nCount : ℝ) * (mult : ℝ)) :=
        mul_le_mul_of_nonneg_right hM_card (by positivity)
    _ = 6 * (nCount : ℝ) * (mult : ℝ) * (fejerOrder L : ℝ) := by ring

/-- **Pillar 3.4 (`test28_barrier_liminf_energy_and_band_projection`):**
Formal **Test 28** countermodel barrier theorem: despite satisfying exact multiple-of-3 pinning,
unconditional positive real attenuation `Re(λ_ℓ^*(x)) ≥ 1/(3x + 1) > 0`, exact twisted transfer
locking, and exact zero-frequency conservation `S_0^* + h^* / Q^* = (1/2) log(4/3)`, the genuine
bounded positive-integer perturbed transfer system `U_* = test28Map` exhibits:
1. **Strictly negative resonant liminf:** `liminf_{ℓ ∈ R} Re(S_ℓ^*) = -h^* / Q^* < 0`;
2. **Strictly positive Fejér mean-square energy:** `E_L^* → (h^* / Q^*)^2 > 0`;
3. **Vanishing physical-band projection:** For EVERY fixed `0 < a < b`,
   `⟨S^*_{ℓ, [aL, bL]}, S^*_ℓ⟩_{L, w} → 0` as `L → ∞` (because its critical remaining-phase
   shell sits at `r_j ≍ j^{32} ≍ L^{32/31} ≫ L`!). -/
theorem test28_barrier_liminf_energy_and_band_projection :
    (Filter.liminf (fun ℓ : ℤ => (test28TotalDefect ℓ).re) resonantFilter =
      -(test28HStar / test28RayQ) ∧ -(test28HStar / test28RayQ) < 0) ∧
    (Tendsto test28FejerEnergy atTop (nhds ((test28HStar / test28RayQ) ^ 2)) ∧
      0 < (test28HStar / test28RayQ) ^ 2) ∧
    (∀ a b : ℝ, 0 < a → a < b →
      Tendsto (fun L : ℕ => fejerInner L (test28BandDefect a b L) test28TotalDefect)
        atTop (nhds 0)) := by
  have hHstar_pos : 0 < test28HStar := test28HStar_pos_43a.2
  have hQ_pos : 0 < test28RayQ := lt_trans test28H_pos_43a test28_ray_properties_and_non_repetition.2.2.2.2.2.1
  set Fstar : ℝ := test28HStar / test28RayQ
  have hF_pos : 0 < Fstar := div_pos hHstar_pos hQ_pos
  refine ⟨test28_liminf_re_resonant_43a, ⟨test28_fejerL2_error_and_energy_43a.2, sq_pos_of_pos hF_pos⟩, ?_⟩
  intro a b ha hab
  have hb : 0 < b := lt_trans ha hab
  let Gstar : ℤ → ℂ := fun ℓ => -(Fstar : ℂ) * dyadicPhase ℓ test28RayQ
  obtain ⟨C_err, hCerr_pos, hCerr⟩ := test28_fejerL2_error_and_energy_43a.1
  obtain ⟨C_R, hCR_pos, hCR⟩ := test28Ray_twistedTrace_exact_43a.2.2.2.1
  obtain ⟨C_H, hCH_pos, hCH⟩ := test28TwistedTrace_H_diff_43a
  obtain ⟨C_ray, hCray_pos, L_ray, hL_ray⟩ := test28_ray_phase_kernel_decay_43a ha hab
  obtain ⟨C_Y1, hCY1_pos, hCY1⟩ := sum_twoFreqKernel_Y_band_le_43a ha hab
  obtain ⟨C_Y2, hCY2_pos, hCY2⟩ := sum_twoFreqKernel_Y_band_le_43a (c₁ := a / 2) (c₂ := 2 * b) (by positivity) (by linarith)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB_ge := test28B_ge_43a
  -- Uniform bound `‖test28TwistedLoss ℓ x‖ ≤ 2` for every odd `x` and `ℓ : ℤ`:
  have hloss_le2 : ∀ ℓ : ℤ, ∀ x : ℕ, x % 2 = 1 → ‖test28TwistedLoss ℓ x‖ ≤ 2 := by
    intro ℓ x hx
    unfold test28TwistedLoss
    have hst := test28_map_structure_and_global_ray_entry.2.1 x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hd_nn : (0 : ℝ) ≤ (test28Defect x : ℝ) := Nat.cast_nonneg _
    calc ‖(1 : ℂ) - ((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
            cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))‖
        ≤ ‖(1 : ℂ)‖ + ‖((3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) : ℝ) : ℂ) *
            cPhase (dyadicFreq ℓ * Real.log (1 + (test28Defect x : ℝ) / (3 * (x : ℝ))))‖ := norm_sub_le _ _
      _ = 1 + (3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ))) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            cPhase_norm_43a, mul_one]
      _ ≤ 2 := by
          have : 3 * (x : ℝ) / (3 * (x : ℝ) + (test28Defect x : ℝ)) ≤ 1 :=
            (div_le_one (by positivity)).mpr (by linarith)
          linarith
  -- For sufficiently large `L ≥ L_big`, bound `‖fejerInner L (test28BandDefect a b L) test28TotalDefect‖`
  -- by `C_tot * L^{-11/800}`!
  obtain ⟨L_T0, hL_T0⟩ := (Metric.tendsto_atTop.mp twoFreqKernel_basic_and_near_collision.2.2.1) 1 one_pos
  let L_big : ℕ := max (max (max L_ray L_T0) 1024)
    (max (Nat.ceil (4 * (test28H : ℝ) / a) + 1) (Nat.ceil (2 * (test28H : ℝ) / b) + 1))
  have hdecay : ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ L : ℕ, L_big ≤ L →
      ‖fejerInner L (test28BandDefect a b L) test28TotalDefect‖ ≤ C_tot * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
    let cR_cnt : ℝ := 128 * (b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1
    let cY_fac : ℝ := (b / 12 + 1) * (b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) / a
    let C_band : ℝ := 2 * C_R / (test28H : ℝ) * cR_cnt + 2 * 77000 * cY_fac
    let C_A_piece : ℝ := C_band * Real.sqrt 2 * Real.sqrt C_err
    let C_B1_piece : ℝ := (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * Real.sqrt 8 * (Fstar * Real.sqrt 2)
    let C_B2_piece : ℝ := Fstar * (2 * test28HStar / (test28H : ℝ)) * cR_cnt * C_ray
    let C_C1_piece : ℝ := (2 * 10000000 * cY_fac) * Real.sqrt 8 * (Fstar * Real.sqrt 2)
    let C_C2_piece : ℝ := Fstar * (24 / a) * C_Y1 + Fstar * (48 / a) * C_Y2
    have hH_pos := test28H_pos_43a
    refine ⟨C_A_piece + C_B1_piece + C_B2_piece + C_C1_piece + C_C2_piece + 1, by positivity, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := by dsimp only [L_big] at hL; omega
    have hL1024 : 1024 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
    have hL_ray_ge : L_ray ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
    have hL_T0_ge : L_T0 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have haL_ge : 4 * (test28H : ℝ) ≤ a * (L : ℝ) := by
      have h1 : Nat.ceil (4 * (test28H : ℝ) / a) + 1 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      have h2 : (Nat.ceil (4 * (test28H : ℝ) / a) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      have h3 : 4 * (test28H : ℝ) / a ≤ (L : ℝ) := le_trans (Nat.le_ceil _) (by linarith)
      have h4 := (div_le_iff₀ ha).mp h3; linarith
    have hbL_ge : (test28H : ℝ) ≤ b * (L : ℝ) := by linarith [mul_lt_mul_of_pos_right hab hLpos, test28H_pos_43a]
    have hM_le := fejerOrder_le_rpow_43a hL1
    have hM_ge := fejerOrder_ge_half_rpow_43a hL1024
    have hT0_le2 : twoFreqKernel L 0 ≤ 2 := by
      have h := hL_T0 L hL_T0_ge
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hwsum_le2 : fejerWeightSum L ≤ 2 := by rw [← twoFreqKernel_zero_eq_weightSum_43a hL1]; exact hT0_le2
    have hG_L2 : Real.sqrt (fejerL2Sq L Gstar) ≤ Fstar * Real.sqrt 2 := by
      have hsq : fejerL2Sq L Gstar = Fstar ^ 2 * fejerWeightSum L := by
        unfold fejerL2Sq fejerWeightSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        dsimp only [Gstar]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF_pos,
          dyadicPhase_norm, mul_one]; ring
      rw [hsq]
      calc Real.sqrt (Fstar ^ 2 * fejerWeightSum L)
          ≤ Real.sqrt (Fstar ^ 2 * 2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hwsum_le2 (sq_nonneg _))
        _ = Fstar * Real.sqrt 2 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hF_pos.le]
    have h1om_L2 : Real.sqrt (fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) ≤
        Real.sqrt 8 * (L : ℝ) ^ (-(1 : ℝ) / 20) := by
      have h1 : fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) ≤ 8 * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
        calc _ ≤ 4 / (fejerOrder L : ℝ) := fejerL2Sq_one_sub_omega_le_43a hL1
          _ ≤ 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_ge
          _ = 8 * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
              rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hLpos.le]
              field_simp [(Real.rpow_pos_of_pos hLpos _).ne']; ring
      calc Real.sqrt (fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ))
          ≤ Real.sqrt (8 * (L : ℝ) ^ (-(1 : ℝ) / 10)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 8 * Real.sqrt ((L : ℝ) ^ (-(1 : ℝ) / 10)) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 8 * (L : ℝ) ^ (-(1 : ℝ) / 20) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
    -- Partition the band `B_L = [a L, b L]` into ray points `R_L` and lattice points `Y_L` (`m ≥ 1`):
    let BL : Finset ℕ := (Finset.range (Nat.floor (b * (L : ℝ)) + 1)).filter (fun x => a * (L : ℝ) ≤ (x : ℝ))
    let RL : Finset ℕ := BL.filter (fun x => ∃ j : ℕ, test28Ray j = x)
    let YL : Finset ℕ := BL.filter (fun x => ∃ m : ℕ, 1 ≤ m ∧ test28YPt m = x)
    have hdisj_RY : Disjoint RL YL := by
      rw [Finset.disjoint_left]
      intro x hxR hxY
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hxR).2
      obtain ⟨m, hm1, hmEq⟩ := (Finset.mem_filter.mp hxY).2
      cases j with
      | zero => unfold test28Ray test28YPt at hmEq; omega
      | succ k =>
        have hY : test28Y (test28YPt m) := ⟨by unfold test28YPt; omega, by unfold test28YPt; rw [test28H_eq_43a]; omega⟩
        exact test28Ray_succ_not_Y_43a k (hmEq ▸ hY)
    have hband_split : ∀ ℓ : ℤ, test28BandDefect a b L ℓ =
        (∑ x ∈ RL, test28DefectTerm ℓ x) + (∑ x ∈ YL, test28DefectTerm ℓ x) := by
      intro ℓ
      unfold test28BandDefect
      rw [← Finset.sum_union hdisj_RY]
      refine (Finset.sum_subset (s₁ := RL ∪ YL) (s₂ := BL)
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
      intro x hx hnot
      rw [Finset.mem_union, not_or] at hnot
      unfold test28DefectTerm
      split_ifs with hodd
      · have hnotR : ∀ j : ℕ, test28Ray j ≠ x := fun j hj => hnot.1 (Finset.mem_filter.mpr ⟨hx, j, hj⟩)
        have hnotY : ¬ test28Y x := by
          rintro ⟨hxge, hxmod⟩
          have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
          let m : ℕ := (x - test28H) / 12
          have hxm : x = test28YPt m := by dsimp only [m]; unfold test28YPt; omega
          cases hm_eq : m with
          | zero => rw [hm_eq] at hxm; unfold test28YPt at hxm; exact hnotR 0 (by unfold test28Ray; omega)
          | succ k => rw [hm_eq] at hxm; exact hnot.2 (Finset.mem_filter.mpr ⟨hx, k + 1, by omega, hxm.symm⟩)
        rw [(test28TwistedTrace_pinning_outside_43a ℓ hodd hnotY hnotR).2]; simp
      · rfl
    -- Cardinality bounds on `RL` and `YL`:
    have hRL_card : (RL.card : ℝ) ≤ cR_cnt * (L : ℝ) ^ ((1 : ℝ) / 32) := by
      have hsub : RL ⊆ (Finset.range (Nat.floor (b * (L : ℝ)) + 1)).filter (fun x => ∃ j : ℕ, test28Ray j = x) := by
        intro x hx; simp only [RL, BL, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
      have h1 := le_trans (Finset.card_le_card hsub) (test28Ray_count_le_43a (b * (L : ℝ)) hbL_ge)
      have h2 : (RL.card : ℝ) ≤ 128 * (b * (L : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) + 1 := by
        have h3 : (RL.card : ℝ) ≤ (Nat.floor (128 * (b * (L : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32)) : ℝ) + 1 := by
          exact_mod_cast h1
        exact le_trans h3 (add_le_add (Nat.floor_le (by positivity)) le_rfl)
      have hsp : (b * (L : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) =
          (b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [show b * (L : ℝ) / (test28H : ℝ) = (b / (test28H : ℝ)) * (L : ℝ) by ring,
          Real.mul_rpow (by positivity) hLpos.le]
      have hLrp_ge1 : 1 ≤ (L : ℝ) ^ ((1 : ℝ) / 32) := Real.one_le_rpow hL_ge1 (by norm_num)
      rw [hsp] at h2; dsimp only [cR_cnt]; nlinarith
    -- Parameterize `YL` as image of `MY : Finset ℕ` under `test28YPt`:
    let MY : Finset ℕ := (Finset.range (Nat.floor (b * (L : ℝ)) + 1)).filter
      (fun m => a * (L : ℝ) ≤ (test28YPt m : ℝ) ∧ (test28YPt m : ℝ) ≤ b * (L : ℝ))
    have hYL_eq : YL = MY.image test28YPt := by
      ext x
      simp only [YL, BL, MY, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx_lt, hx_ge⟩, m, hm1, rfl⟩
        have hy_le : (test28YPt m : ℝ) ≤ b * (L : ℝ) := by
          have : test28YPt m ≤ Nat.floor (b * (L : ℝ)) := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
        have hm_lt : m < Nat.floor (b * (L : ℝ)) + 1 := by unfold test28YPt at hx_lt; omega
        exact ⟨m, ⟨hm_lt, hx_ge, hy_le⟩, rfl⟩
      · rintro ⟨m, ⟨_, hge, hle⟩, rfl⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := by omega
          rw [this] at hge; unfold test28YPt at hge; simp at hge; linarith
        have hx_lt : test28YPt m < Nat.floor (b * (L : ℝ)) + 1 := by
          have : test28YPt m ≤ Nat.floor (b * (L : ℝ)) := Nat.le_floor hle
          omega
        exact ⟨⟨hx_lt, hge⟩, m, hm1, rfl⟩
    have hMY_card : (MY.card : ℝ) ≤ (b / 12 + 1) * (L : ℝ) := by
      have hsub : MY ⊆ Finset.range (Nat.floor (b * (L : ℝ) / 12) + 1) := by
        intro m hm
        have hle := (Finset.mem_filter.mp hm).2.2
        have hm_le : (m : ℝ) ≤ b * (L : ℝ) / 12 := by unfold test28YPt at hle; push_cast at hle; linarith
        exact Finset.mem_range.mpr (by have := Nat.le_floor hm_le; omega)
      have h1 : (MY.card : ℝ) ≤ (Nat.floor (b * (L : ℝ) / 12) : ℝ) + 1 := by
        have := le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        exact_mod_cast this
      have h2 := Nat.floor_le (show 0 ≤ b * (L : ℝ) / 12 by positivity)
      nlinarith
    -- Pointwise uniform bound `‖test28BandDefect a b L ℓ‖ ≤ C_band * L^{1/32}`:
    have hband_pt : ∀ ℓ : ℤ, ‖test28BandDefect a b L ℓ‖ ≤ C_band * (L : ℝ) ^ ((1 : ℝ) / 32) := by
      intro ℓ
      rw [hband_split ℓ]
      have hR_bd : ‖∑ x ∈ RL, test28DefectTerm ℓ x‖ ≤ (2 * C_R / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
        calc ‖∑ x ∈ RL, test28DefectTerm ℓ x‖
            ≤ ∑ x ∈ RL, ‖test28DefectTerm ℓ x‖ := norm_sum_le _ _
          _ ≤ ∑ _x ∈ RL, 2 * C_R / (test28H : ℝ) := by
              refine Finset.sum_le_sum fun x hx => ?_
              obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hx).2
              have hodd := (test28Ray_mod12_and_step_43a.2.2.1 j).1
              have hWp := test28W_pos_43a j
              have hr_ge : (test28H : ℝ) * test28W j ≤ (test28Ray j : ℝ) := by
                have h1 := (test28RayQ_summable_and_bounds_43a.2.1 j).1
                have h2 := mul_le_mul_of_nonneg_right h1 hWp.le
                rwa [div_mul_cancel₀ _ hWp.ne'] at h2
              unfold test28DefectTerm
              simp only [hodd, ↓reduceIte, norm_mul, norm_div, dyadicPhase_norm, mul_one, Complex.norm_natCast]
              calc ‖1 + test28TwistedTrace ℓ (test28Ray j)‖ / (test28Ray j : ℝ) * ‖test28TwistedLoss ℓ (test28Ray j)‖
                  ≤ (C_R * test28W j / ((test28H : ℝ) * test28W j)) * 2 :=
                    mul_le_mul (div_le_div₀ (by positivity) (hCR ℓ j) (by positivity) hr_ge)
                      (hloss_le2 ℓ _ hodd) (norm_nonneg _) (by positivity)
                _ = 2 * C_R / (test28H : ℝ) := by field_simp [hWp.ne', hH_pos.ne']
          _ = (RL.card : ℝ) * (2 * C_R / (test28H : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (cR_cnt * (L : ℝ) ^ ((1 : ℝ) / 32)) * (2 * C_R / (test28H : ℝ)) :=
              mul_le_mul_of_nonneg_right hRL_card (by positivity)
          _ = (2 * C_R / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32) := by ring
      have hY_bd : ‖∑ x ∈ YL, test28DefectTerm ℓ x‖ ≤ (2 * 77000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [hYL_eq, Finset.sum_image (fun u _ v _ huv => by unfold test28YPt at huv; omega)]
        calc ‖∑ m ∈ MY, test28DefectTerm ℓ (test28YPt m)‖
            ≤ ∑ m ∈ MY, ‖test28DefectTerm ℓ (test28YPt m)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ MY, 2 * 77000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) / (a * (L : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hbd := (Finset.mem_filter.mp hm).2
              have hm1 : 1 ≤ m := by
                by_contra hm0; push Not at hm0
                have : m = 0 := by omega
                rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
              have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
              have hG := (test28TwistedTrace_Y_bounds_43a ℓ hm1).1
              have hrp_le : ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) ≤
                  (b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
                rw [← Real.mul_rpow (by positivity) hLpos.le, show (b / (test28H : ℝ)) * (L : ℝ) = b * (L : ℝ) / (test28H : ℝ) by ring]
                exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hbd.2 hH_pos.le) (by norm_num)
              unfold test28DefectTerm
              simp only [hodd, ↓reduceIte, norm_mul, norm_div, dyadicPhase_norm, mul_one, Complex.norm_natCast]
              calc ‖1 + test28TwistedTrace ℓ (test28YPt m)‖ / (test28YPt m : ℝ) * ‖test28TwistedLoss ℓ (test28YPt m)‖
                  ≤ (77000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) / (a * (L : ℝ))) * 2 :=
                    mul_le_mul (div_le_div₀ (by positivity) (le_trans hG (mul_le_mul_of_nonneg_left hrp_le (by norm_num)))
                      (by positivity) hbd.1) (hloss_le2 ℓ _ hodd) (norm_nonneg _) (by positivity)
                _ = 2 * 77000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) / (a * (L : ℝ)) := by ring
          _ = (MY.card : ℝ) * (2 * 77000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) / (a * (L : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b / 12 + 1) * (L : ℝ)) * (2 * 77000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) / (a * (L : ℝ))) :=
              mul_le_mul_of_nonneg_right hMY_card (by positivity)
          _ = (2 * 77000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
              dsimp only [cY_fac]; field_simp [hLpos.ne', ha.ne']
      calc ‖(∑ x ∈ RL, test28DefectTerm ℓ x) + (∑ x ∈ YL, test28DefectTerm ℓ x)‖
          ≤ ‖∑ x ∈ RL, test28DefectTerm ℓ x‖ + ‖∑ x ∈ YL, test28DefectTerm ℓ x‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hR_bd hY_bd
        _ = C_band * (L : ℝ) ^ ((1 : ℝ) / 32) := by dsimp only [C_band]; ring
    -- Split `fejerInner L (test28BandDefect a b L) test28TotalDefect` into Piece A + Piece B + Piece C!
    have hinner_split : fejerInner L (test28BandDefect a b L) test28TotalDefect =
        fejerInner L (test28BandDefect a b L) (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) +
        fejerInner L (fun ℓ => ∑ x ∈ RL, test28DefectTerm ℓ x) Gstar +
        fejerInner L (fun ℓ => ∑ x ∈ YL, test28DefectTerm ℓ x) Gstar := by
      unfold fejerInner
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hband_split ℓ, map_sub]; ring
    rw [hinner_split]
    -- Piece A: `≤ C_A_piece * L^{-11/800}`!
    have hPieceA : ‖fejerInner L (test28BandDefect a b L) (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)‖ ≤
        C_A_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
      have hB_L2 : Real.sqrt (fejerL2Sq L (test28BandDefect a b L)) ≤
          C_band * Real.sqrt 2 * (L : ℝ) ^ ((1 : ℝ) / 32) := by
        have hsq : fejerL2Sq L (test28BandDefect a b L) ≤
            (C_band * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 * 2 := by
          unfold fejerL2Sq
          calc ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖test28BandDefect a b L ℓ‖ ^ 2
              ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                  fejerWeight L ℓ * (C_band * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 :=
                Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hband_pt ℓ) 2) (fejerWeight_nonneg_43a hℓ)
            _ = fejerWeightSum L * (C_band * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 := by
                rw [← Finset.sum_mul]; rfl
            _ ≤ 2 * (C_band * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 := mul_le_mul_of_nonneg_right hwsum_le2 (sq_nonneg _)
            _ = _ := mul_comm _ _
        calc Real.sqrt (fejerL2Sq L (test28BandDefect a b L))
            ≤ Real.sqrt ((C_band * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 * 2) := Real.sqrt_le_sqrt hsq
          _ = C_band * Real.sqrt 2 * (L : ℝ) ^ ((1 : ℝ) / 32) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      have hE_L2 : Real.sqrt (fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)) ≤
          Real.sqrt C_err * (L : ℝ) ^ (-(9 : ℝ) / 200) := by
        calc Real.sqrt (fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ))
            ≤ Real.sqrt (C_err * (L : ℝ) ^ (-(9 : ℝ) / 100)) := Real.sqrt_le_sqrt (hCerr L hL1024)
          _ = Real.sqrt C_err * (L : ℝ) ^ (-(9 : ℝ) / 200) := by
              rw [Real.sqrt_mul hCerr_pos.le]; congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      calc ‖fejerInner L (test28BandDefect a b L) (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)‖
          ≤ Real.sqrt (fejerL2Sq L (test28BandDefect a b L)) *
              Real.sqrt (fejerL2Sq L (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)) := fejerInner_norm_le_43a L _ _
        _ ≤ (C_band * Real.sqrt 2 * (L : ℝ) ^ ((1 : ℝ) / 32)) *
              (Real.sqrt C_err * (L : ℝ) ^ (-(9 : ℝ) / 200)) :=
            mul_le_mul hB_L2 hE_L2 (Real.sqrt_nonneg _) (by positivity)
        _ = C_A_piece * ((L : ℝ) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ (-(9 : ℝ) / 200)) := by dsimp only [C_A_piece]; ring
        _ = C_A_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := by rw [← Real.rpow_add hLpos]; congr 2; norm_num
    -- Piece B: Ray points in `[a L, b L]` against `Gstar`: `≤ (C_B1_piece + C_B2_piece) * L^{-11/800}`!
    have hPieceB : ‖fejerInner L (fun ℓ => ∑ x ∈ RL, test28DefectTerm ℓ x) Gstar‖ ≤
        (C_B1_piece + C_B2_piece) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
      -- Map `RL` via `j_of x` (the unique ray index):
      let jOf : ℕ → ℕ := fun x => if h : ∃ j : ℕ, test28Ray j = x then Classical.choose h else 0
      have hjOf_eq : ∀ x ∈ RL, test28Ray (jOf x) = x := by
        intro x hx; have hex := (Finset.mem_filter.mp hx).2
        dsimp only [jOf]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
      -- Split each `x ∈ RL` (`x = r_j`) into `err_j(ℓ) + lead_j(ℓ)`!
      let errR : ℤ → ℂ := fun ℓ => ∑ x ∈ RL,
        (((1 + test28TwistedTrace ℓ x) - (test28W (jOf x) : ℂ) * (omegaPhase ℓ) ^ (jOf x) * (test28HStar : ℂ)) / (x : ℂ)) *
          dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x
      let leadR : ℤ → ℂ := fun ℓ => ∑ x ∈ RL,
        ((test28HStar : ℂ) * ((test28W (jOf x) : ℂ) / (test28Ray (jOf x) : ℂ)) *
            dyadicPhase ℓ ((test28Ray (jOf x) : ℝ) / test28W (jOf x)) -
          (test28HStar : ℂ) * ((test28W (jOf x + 1) : ℂ) / (test28Ray (jOf x + 1) : ℂ)) *
            dyadicPhase ℓ ((test28Ray (jOf x + 1) : ℝ) / test28W (jOf x + 1)))
      have hR_decomp : ∀ ℓ : ℤ, (∑ x ∈ RL, test28DefectTerm ℓ x) = errR ℓ + leadR ℓ := by
        intro ℓ
        dsimp only [errR, leadR]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        set j := jOf x
        have hjx : test28Ray j = x := hjOf_eq x hx
        rw [← hjx]
        have hodd := (test28Ray_mod12_and_step_43a.2.2.1 j).1
        have hterm := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.2
        have hlock_j := test28Ray_phase_lock_43a ℓ j
        have hlock_j1 := test28Ray_phase_lock_43a ℓ (j + 1)
        have hW1 := test28W_step_43a j
        have hloss_eq : ((test28W j : ℂ) * (omegaPhase ℓ) ^ j * (test28HStar : ℂ) / (test28Ray j : ℂ)) *
            dyadicPhase ℓ (test28Ray j : ℝ) * test28TwistedLoss ℓ (test28Ray j) =
            (test28HStar : ℂ) * ((test28W j : ℂ) / (test28Ray j : ℂ)) *
              dyadicPhase ℓ ((test28Ray j : ℝ) / test28W j) -
            (test28HStar : ℂ) * ((test28W (j + 1) : ℂ) / (test28Ray (j + 1) : ℂ)) *
              dyadicPhase ℓ ((test28Ray (j + 1) : ℝ) / test28W (j + 1)) := by
          have h1 := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.1
          rw [(test28Map_on_ray_43a j).1, (test28Map_on_ray_43a j).2.2] at h1
          have hsp : (2 : ℝ) ^ (test28A j) * (test28Ray (j + 1) : ℝ) =
              3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) := by
            exact_mod_cast (test28Ray_mod12_and_step_43a.2.2.2 j).1
          have hrj_pos : (0 : ℝ) < (test28Ray j : ℝ) := by
            have := (test28Ray_mod12_and_step_43a.2.2.1 j).1; exact_mod_cast (show 0 < test28Ray j by omega)
          have hrj1_pos : (0 : ℝ) < (test28Ray (j + 1) : ℝ) := by
            have := (test28Ray_mod12_and_step_43a.2.2.1 (j + 1)).1; exact_mod_cast (show 0 < test28Ray (j + 1) by omega)
          have hfrac : ((3 * (test28Ray j : ℝ) / (3 * (test28Ray j : ℝ) + (test28RayD j : ℝ)) : ℝ) : ℂ) / (test28Ray j : ℂ) =
              ((3 / (2 : ℝ) ^ (test28A j) : ℝ) : ℂ) / (test28Ray (j + 1) : ℂ) := by
            have hspc : ((2 : ℝ) ^ (test28A j) : ℂ) * (test28Ray (j + 1) : ℂ) =
                ((3 * (test28Ray j : ℝ) + (test28RayD j : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsp
            push_cast at hspc ⊢
            rw [← hspc]; field_simp [(show (test28Ray j : ℂ) ≠ 0 by exact_mod_cast hrj_pos.ne'),
              (show (test28Ray (j + 1) : ℂ) ≠ 0 by exact_mod_cast hrj1_pos.ne'),
              (show ((2 : ℝ) ^ (test28A j) : ℂ) ≠ 0 by exact_mod_cast (show (2 : ℝ) ^ (test28A j) ≠ 0 by positivity))]
          have hloss_s : dyadicPhase ℓ (test28Ray j : ℝ) * test28TwistedLoss ℓ (test28Ray j) =
              dyadicPhase ℓ (test28Ray j : ℝ) -
              omegaPhase ℓ * (((3 * (test28Ray j : ℝ) / (3 * (test28Ray j : ℝ) + (test28RayD j : ℝ)) : ℝ) : ℂ) *
                dyadicPhase ℓ (test28Ray (j + 1) : ℝ)) := by linear_combination h1
          rw [mul_assoc _ (dyadicPhase ℓ _) _, hloss_s, ← hlock_j, ← hlock_j1, hW1, pow_succ']
          calc ((test28W j : ℂ) * (omegaPhase ℓ) ^ j * (test28HStar : ℂ) / (test28Ray j : ℂ)) *
                (dyadicPhase ℓ (test28Ray j : ℝ) -
                  omegaPhase ℓ * (((3 * (test28Ray j : ℝ) / (3 * (test28Ray j : ℝ) + (test28RayD j : ℝ)) : ℝ) : ℂ) *
                    dyadicPhase ℓ (test28Ray (j + 1) : ℝ)))
              = (test28HStar : ℂ) * ((test28W j : ℂ) / (test28Ray j : ℂ)) *
                  (dyadicPhase ℓ (test28Ray j : ℝ) * (omegaPhase ℓ) ^ j) -
                (test28HStar : ℂ) * (test28W j : ℂ) *
                  (((3 * (test28Ray j : ℝ) / (3 * (test28Ray j : ℝ) + (test28RayD j : ℝ)) : ℝ) : ℂ) / (test28Ray j : ℂ)) *
                  (dyadicPhase ℓ (test28Ray (j + 1) : ℝ) * (omegaPhase ℓ * (omegaPhase ℓ) ^ j)) := by ring
            _ = (test28HStar : ℂ) * ((test28W j : ℂ) / (test28Ray j : ℂ)) *
                  (dyadicPhase ℓ (test28Ray j : ℝ) * (omegaPhase ℓ) ^ j) -
                (test28HStar : ℂ) * (test28W j : ℂ) *
                  (((3 / (2 : ℝ) ^ (test28A j) : ℝ) : ℂ) / (test28Ray (j + 1) : ℂ)) *
                  (dyadicPhase ℓ (test28Ray (j + 1) : ℝ) * (omegaPhase ℓ * (omegaPhase ℓ) ^ j)) := by rw [hfrac]
            _ = _ := by push_cast; ring
        rw [← hloss_eq]
        unfold test28DefectTerm; simp only [hodd, ↓reduceIte]; ring
      have hB_sp : fejerInner L (fun ℓ => ∑ x ∈ RL, test28DefectTerm ℓ x) Gstar =
          fejerInner L errR Gstar + fejerInner L leadR Gstar := by
        unfold fejerInner; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => by dsimp only; rw [hR_decomp ℓ]; ring
      rw [hB_sp]
      -- Subpiece B1 (`errR` against `Gstar`):
      have hB1 : ‖fejerInner L errR Gstar‖ ≤ C_B1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
        have herrR_pt : ∀ ℓ : ℤ, ‖errR ℓ‖ ≤
            (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
          intro ℓ
          dsimp only [errR]
          calc ‖∑ x ∈ RL,
                  (((1 + test28TwistedTrace ℓ x) - (test28W (jOf x) : ℂ) * (omegaPhase ℓ) ^ (jOf x) * (test28HStar : ℂ)) / (x : ℂ)) *
                    dyadicPhase ℓ (x : ℝ) * test28TwistedLoss ℓ x‖
              ≤ ∑ x ∈ RL, (2 * (C_H + 256) / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x hx => ?_)
                set j := jOf x
                have hjx : test28Ray j = x := hjOf_eq x hx
                rw [← hjx]
                have hodd := (test28Ray_mod12_and_step_43a.2.2.1 j).1
                have hex := test28Ray_twistedTrace_exact_43a.1 ℓ j
                have hWp := test28W_pos_43a j
                have hr_ge : (test28H : ℝ) * test28W j ≤ (test28Ray j : ℝ) := by
                  have h1 := (test28RayQ_summable_and_bounds_43a.2.1 j).1
                  have h2 := mul_le_mul_of_nonneg_right h1 hWp.le
                  rwa [div_mul_cancel₀ _ hWp.ne'] at h2
                have hsum_j : ‖∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ ≤ 256 := by
                  have ⟨hWs, hWle⟩ := sum_inv_test28W_le_43a
                  calc _ ≤ ∑ k ∈ Finset.range j, 1 / test28W k := by
                        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
                        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                          abs_of_pos (test28W_pos_43a k), norm_pow, omegaPhase_norm, one_pow, mul_one]
                    _ ≤ ∑' k : ℕ, 1 / test28W k := sum_le_hasSum (Finset.range j) (fun k _ => by have := test28W_pos_43a k; positivity) hWs.hasSum
                    _ ≤ 256 := hWle
                have hdiff_G : ‖(1 + test28TwistedTrace ℓ (test28Ray j)) -
                      (test28W j : ℂ) * (omegaPhase ℓ) ^ j * (test28HStar : ℂ)‖ ≤
                    test28W j * (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by
                  rw [hex]
                  have hfac : (test28W j : ℂ) * (omegaPhase ℓ) ^ j *
                        ((1 + test28TwistedTrace ℓ test28H) +
                          (1 - omegaPhase ℓ) * ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))) -
                      (test28W j : ℂ) * (omegaPhase ℓ) ^ j * (test28HStar : ℂ) =
                      ((test28W j : ℂ) * (omegaPhase ℓ) ^ j) *
                        (((1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)) +
                          (1 - omegaPhase ℓ) * ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))) := by ring
                  rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWp,
                    norm_pow, omegaPhase_norm, one_pow, mul_one]
                  have h1 : ‖((1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)) +
                        (1 - omegaPhase ℓ) * ∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ ≤
                      (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by
                    calc _ ≤ ‖(1 + test28TwistedTrace ℓ test28H) - (test28HStar : ℂ)‖ +
                            ‖1 - omegaPhase ℓ‖ * ‖∑ k ∈ Finset.range j, (1 : ℂ) / ((test28W k : ℂ) * (omegaPhase ℓ) ^ (k + 1))‖ := by
                          rw [← norm_mul]; exact norm_add_le _ _
                      _ ≤ C_H * ‖1 - omegaPhase ℓ‖ + ‖1 - omegaPhase ℓ‖ * 256 :=
                          add_le_add (hCH ℓ) (mul_le_mul_of_nonneg_left hsum_j (norm_nonneg _))
                      _ = (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by ring
                  calc test28W j * _ ≤ test28W j * ((C_H + 256) * ‖1 - omegaPhase ℓ‖) :=
                        mul_le_mul_of_nonneg_left h1 hWp.le
                    _ = test28W j * (C_H + 256) * ‖1 - omegaPhase ℓ‖ := by ring
                rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_natCast]
                calc _ ≤ (test28W j * (C_H + 256) * ‖1 - omegaPhase ℓ‖ / ((test28H : ℝ) * test28W j)) * 2 :=
                      mul_le_mul (div_le_div₀ (by positivity) hdiff_G (by positivity) hr_ge)
                        (hloss_le2 ℓ _ hodd) (norm_nonneg _) (by positivity)
                  _ = (2 * (C_H + 256) / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
                      field_simp [hWp.ne', hH_pos.ne']
            _ = (RL.card : ℝ) * ((2 * (C_H + 256) / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (cR_cnt * (L : ℝ) ^ ((1 : ℝ) / 32)) * ((2 * (C_H + 256) / (test28H : ℝ)) * ‖1 - omegaPhase ℓ‖) :=
                mul_le_mul_of_nonneg_right hRL_card (by positivity)
            _ = (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by ring
        have herrR_L2 : Real.sqrt (fejerL2Sq L errR) ≤
            (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160) := by
          have hsq : fejerL2Sq L errR ≤
              ((2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 *
                fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) := by
            unfold fejerL2Sq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (herrR_pt ℓ) 2
            rw [mul_pow] at h1
            have := mul_le_mul_of_nonneg_left h1 (fejerWeight_nonneg_43a hℓ)
            linarith
          calc Real.sqrt (fejerL2Sq L errR)
              ≤ Real.sqrt (((2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 *
                  fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) := Real.sqrt_le_sqrt hsq
            _ = ((2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32)) *
                  Real.sqrt (fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            _ ≤ ((2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * (L : ℝ) ^ ((1 : ℝ) / 32)) *
                  (Real.sqrt 8 * (L : ℝ) ^ (-(1 : ℝ) / 20)) := mul_le_mul_of_nonneg_left h1om_L2 (by positivity)
            _ = (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * Real.sqrt 8 *
                  ((L : ℝ) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ (-(1 : ℝ) / 20)) := by ring
            _ = (2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160) := by
                rw [← Real.rpow_add hLpos]; congr 2; norm_num
        calc ‖fejerInner L errR Gstar‖
            ≤ Real.sqrt (fejerL2Sq L errR) * Real.sqrt (fejerL2Sq L Gstar) := fejerInner_norm_le_43a L _ _
          _ ≤ ((2 * (C_H + 256) / (test28H : ℝ) * cR_cnt) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160)) *
                (Fstar * Real.sqrt 2) := mul_le_mul herrR_L2 hG_L2 (Real.sqrt_nonneg _) (by positivity)
          _ = C_B1_piece * (L : ℝ) ^ (-(3 : ℝ) / 160) := by dsimp only [C_B1_piece]; ring
          _ ≤ C_B1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
      -- Subpiece B2 (`leadR` against `Gstar`):
      have hB2 : ‖fejerInner L leadR Gstar‖ ≤ C_B2_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
        have hlin : fejerInner L leadR Gstar = ∑ x ∈ RL,
            (-(Fstar : ℂ) * (test28HStar : ℂ) * ((test28W (jOf x) : ℂ) / (test28Ray (jOf x) : ℂ)) *
                (twoFreqKernel L (Real.log ((test28Ray (jOf x) : ℝ) / test28W (jOf x) / test28RayQ) / Real.log 2) : ℂ) -
              -(Fstar : ℂ) * (test28HStar : ℂ) * ((test28W (jOf x + 1) : ℂ) / (test28Ray (jOf x + 1) : ℂ)) *
                (twoFreqKernel L (Real.log ((test28Ray (jOf x + 1) : ℝ) / test28W (jOf x + 1) / test28RayQ) / Real.log 2) : ℂ)) := by
          have hpull : ∀ x ∈ RL,
              fejerInner L (fun ℓ =>
                  (test28HStar : ℂ) * ((test28W (jOf x) : ℂ) / (test28Ray (jOf x) : ℂ)) *
                    dyadicPhase ℓ ((test28Ray (jOf x) : ℝ) / test28W (jOf x)) -
                  (test28HStar : ℂ) * ((test28W (jOf x + 1) : ℂ) / (test28Ray (jOf x + 1) : ℂ)) *
                    dyadicPhase ℓ ((test28Ray (jOf x + 1) : ℝ) / test28W (jOf x + 1))) Gstar =
              -(Fstar : ℂ) * (test28HStar : ℂ) * ((test28W (jOf x) : ℂ) / (test28Ray (jOf x) : ℂ)) *
                (twoFreqKernel L (Real.log ((test28Ray (jOf x) : ℝ) / test28W (jOf x) / test28RayQ) / Real.log 2) : ℂ) -
              -(Fstar : ℂ) * (test28HStar : ℂ) * ((test28W (jOf x + 1) : ℂ) / (test28Ray (jOf x + 1) : ℂ)) *
                (twoFreqKernel L (Real.log ((test28Ray (jOf x + 1) : ℝ) / test28W (jOf x + 1) / test28RayQ) / Real.log 2) : ℂ) := by
            intro x _
            have hq0_pos : 0 < (test28Ray (jOf x) : ℝ) / test28W (jOf x) :=
              lt_of_lt_of_le hH_pos (test28RayQ_summable_and_bounds_43a.2.1 _).1
            have hq1_pos : 0 < (test28Ray (jOf x + 1) : ℝ) / test28W (jOf x + 1) :=
              lt_of_lt_of_le hH_pos (test28RayQ_summable_and_bounds_43a.2.1 _).1
            rw [← fejerInner_dyadicPhase_eq_twoFreqKernel_43a hL1 hq0_pos hQ_pos,
              ← fejerInner_dyadicPhase_eq_twoFreqKernel_43a hL1 hq1_pos hQ_pos]
            unfold fejerInner
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            dsimp only [Gstar]; simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
          rw [← Finset.sum_congr rfl hpull]
          unfold fejerInner
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [leadR]; rw [Finset.sum_mul, Finset.mul_sum]
        rw [hlin]
        calc ‖∑ x ∈ RL, _‖
            ≤ ∑ x ∈ RL, Fstar * (2 * test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x hx => ?_)
              set j := jOf x
              have hjx : test28Ray j = x := hjOf_eq x hx
              have hx_BL := (Finset.mem_filter.mp hx).1
              have hlo_j : a * (L : ℝ) ≤ (test28Ray j : ℝ) := by rw [hjx]; exact (Finset.mem_filter.mp hx_BL).2
              have hhi_j : (test28Ray j : ℝ) ≤ b * (L : ℝ) := by
                rw [hjx]
                have h1 : x ≤ Nat.floor (b * (L : ℝ)) := by have := Finset.mem_range.mp (Finset.mem_filter.mp hx_BL).1; omega
                exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
              have hK_bd := hL_ray L hL_ray_ge j hlo_j hhi_j
              have hw_div_le : ∀ k : ℕ, test28W k / (test28Ray k : ℝ) ≤ 1 / (test28H : ℝ) := by
                intro k
                have hWp := test28W_pos_43a k
                have hr_ge : (test28H : ℝ) * test28W k ≤ (test28Ray k : ℝ) := by
                  have h1 := (test28RayQ_summable_and_bounds_43a.2.1 k).1
                  have h2 := mul_le_mul_of_nonneg_right h1 hWp.le
                  rwa [div_mul_cancel₀ _ hWp.ne'] at h2
                rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hH_pos hWp) hr_ge) hH_pos]; linarith
              have ht_one : ∀ k : ℕ,
                  twoFreqKernel L (Real.log ((test28Ray k : ℝ) / test28W k / test28RayQ) / Real.log 2) ≤
                    C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16) →
                  ‖-(Fstar : ℂ) * (test28HStar : ℂ) * ((test28W k : ℂ) / (test28Ray k : ℂ)) *
                    (twoFreqKernel L (Real.log ((test28Ray k : ℝ) / test28W k / test28RayQ) / Real.log 2) : ℂ)‖ ≤
                  Fstar * (test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) := by
                intro k hk
                rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
                  Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
                  Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hF_pos,
                  abs_of_pos hHstar_pos, abs_of_pos (test28W_pos_43a k),
                  abs_of_nonneg (twoFreqKernel_basic_and_near_collision.2.1 L _).1]
                calc Fstar * test28HStar * (test28W k / (test28Ray k : ℝ)) *
                        twoFreqKernel L (Real.log ((test28Ray k : ℝ) / test28W k / test28RayQ) / Real.log 2)
                    ≤ Fstar * test28HStar * (1 / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (hw_div_le k) (by positivity)) hk
                        (twoFreqKernel_basic_and_near_collision.2.1 L _).1 (by positivity)
                  _ = Fstar * (test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) := by ring
              have h1 := le_trans (norm_sub_le _ _) (add_le_add (ht_one j hK_bd.1) (ht_one (j + 1) hK_bd.2))
              have h2 : Fstar * (test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) +
                  Fstar * (test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) =
                  Fstar * (2 * test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16)) := by ring
              linarith
          _ = (RL.card : ℝ) * (Fstar * (2 * test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (cR_cnt * (L : ℝ) ^ ((1 : ℝ) / 32)) *
                (Fstar * (2 * test28HStar / (test28H : ℝ)) * (C_ray * (L : ℝ) ^ (-(1 : ℝ) / 16))) :=
              mul_le_mul_of_nonneg_right hRL_card (by positivity)
          _ = C_B2_piece * ((L : ℝ) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ (-(1 : ℝ) / 16)) := by dsimp only [C_B2_piece]; ring
          _ = C_B2_piece * (L : ℝ) ^ (-(1 : ℝ) / 32) := by rw [← Real.rpow_add hLpos]; congr 2; norm_num
          _ ≤ C_B2_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
      calc _ ≤ ‖fejerInner L errR Gstar‖ + ‖fejerInner L leadR Gstar‖ := norm_add_le _ _
        _ ≤ C_B1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) + C_B2_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := add_le_add hB1 hB2
        _ = (C_B1_piece + C_B2_piece) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by ring
    -- Piece C: Lattice points `YL = MY.image test28YPt` against `Gstar`: `≤ (C_C1_piece + C_C2_piece) * L^{-11/800}`!
    have hPieceC : ‖fejerInner L (fun ℓ => ∑ x ∈ YL, test28DefectTerm ℓ x) Gstar‖ ≤
        (C_C1_piece + C_C2_piece) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
      let errY : ℤ → ℂ := fun ℓ => ∑ m ∈ MY,
        (((1 + test28TwistedTrace ℓ (test28YPt m)) - (test28Limit (test28YPt m) : ℂ)) / (test28YPt m : ℂ)) *
          dyadicPhase ℓ (test28YPt m : ℝ) * test28TwistedLoss ℓ (test28YPt m)
      let leadY1 : ℤ → ℂ := fun ℓ => ∑ m ∈ MY,
        ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ)
      let leadY2 : ℤ → ℂ := fun ℓ => ∑ m ∈ MY,
        (((3 : ℝ) / 4 : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28Map (test28YPt m) : ℂ))) *
          dyadicPhase ℓ (((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ))
      have hY_decomp : ∀ ℓ : ℤ, (∑ x ∈ YL, test28DefectTerm ℓ x) = errY ℓ + leadY1 ℓ - leadY2 ℓ := by
        intro ℓ
        rw [hYL_eq, Finset.sum_image (fun u _ v _ huv => by unfold test28YPt at huv; omega)]
        dsimp only [errY, leadY1, leadY2]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hbd := (Finset.mem_filter.mp hm).2
        have hm1 : 1 ≤ m := by
          by_contra hm0; push Not at hm0
          have : m = 0 := by omega
          rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
        have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
        have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt m := by
          rintro ⟨j, hj⟩
          cases j with
          | zero => unfold test28Ray test28YPt at hj; omega
          | succ r =>
            have h := test28Ray_mod12_and_step_43a.2.1 r
            have h1 : test28YPt m % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
            rw [← hj] at h1; split_ifs at h <;> omega
        have hV : test28Val (test28YPt m) = 2 := by unfold test28Val; simp [hnr]
        have hU_pos : (0 : ℝ) < (test28Map (test28YPt m) : ℝ) := by
          have := (test28_map_structure_and_global_ray_entry.2.1 _ hodd).2.2.2.2.2.1
          exact_mod_cast (show 0 < test28Map (test28YPt m) by omega)
        have hom_eq : omegaPhase ℓ * dyadicPhase ℓ (test28Map (test28YPt m) : ℝ) =
            dyadicPhase ℓ (((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ)) := by
          unfold omegaPhase dyadicPhase
          rw [Real.log_mul (by norm_num) hU_pos.ne', Real.log_div (by norm_num) (by norm_num),
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, ← cPhase_add_43a]
          have h2pi : dyadicFreq ℓ * (((2 : ℕ) : ℝ) * Real.log 2) = 2 * Real.pi * ((2 * ℓ : ℤ) : ℝ) := by
            unfold dyadicFreq; push_cast; field_simp [hlog2_pos.ne']
          have harg : dyadicFreq ℓ * (((2 : ℕ) : ℝ) * Real.log 2 - Real.log 3 + Real.log (test28Map (test28YPt m) : ℝ)) =
              2 * Real.pi * ((2 * ℓ : ℤ) : ℝ) + (-(dyadicFreq ℓ * Real.log 3) + dyadicFreq ℓ * Real.log (test28Map (test28YPt m) : ℝ)) := by
            rw [← h2pi]; ring
          rw [harg, cPhase_add_43a (2 * Real.pi * ((2 * ℓ : ℤ) : ℝ)), cPhase_two_pi_int_43a, one_mul]
          congr 1; ring
        have hterm := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.2
        rw [hV] at hterm
        have h34 : ((3 / (2 : ℝ) ^ (2 : ℕ) : ℝ) : ℂ) = ((3 : ℝ) / 4 : ℂ) := by push_cast; norm_num
        rw [h34] at hterm
        have h1 := (test28TwistedLoss_re_and_locking_43a ℓ hodd).2.2.1
        have hloss_split : ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) *
              dyadicPhase ℓ (test28YPt m : ℝ) * test28TwistedLoss ℓ (test28YPt m) =
            ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ) -
            (((3 : ℝ) / 4 : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28Map (test28YPt m) : ℂ))) *
              dyadicPhase ℓ (((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ)) := by
          have hst := test28_map_structure_and_global_ray_entry.2.1 (test28YPt m) hodd
          have hsp : (4 : ℝ) * (test28Map (test28YPt m) : ℝ) =
              3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ) := by
            have := hst.2.1; rw [hV] at this; exact_mod_cast (by linarith : 4 * test28Map (test28YPt m) = _)
          have hy_pos : (0 : ℝ) < (test28YPt m : ℝ) := lt_of_lt_of_le (by positivity) hbd.1
          have hfrac : ((3 * (test28YPt m : ℝ) / (3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ)) : ℝ) : ℂ) /
                (test28YPt m : ℂ) = ((3 : ℝ) / 4 : ℂ) / (test28Map (test28YPt m) : ℂ) := by
            have hspc : (4 : ℂ) * (test28Map (test28YPt m) : ℂ) =
                ((3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ) : ℝ) : ℂ) := by exact_mod_cast hsp
            push_cast at hspc ⊢
            rw [← hspc]; field_simp [(show (test28YPt m : ℂ) ≠ 0 by exact_mod_cast hy_pos.ne'),
              (show (test28Map (test28YPt m) : ℂ) ≠ 0 by exact_mod_cast hU_pos.ne')]
          have hls : dyadicPhase ℓ (test28YPt m : ℝ) * test28TwistedLoss ℓ (test28YPt m) =
              dyadicPhase ℓ (test28YPt m : ℝ) -
              omegaPhase ℓ * (((3 * (test28YPt m : ℝ) / (3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ)) : ℝ) : ℂ) *
                dyadicPhase ℓ (test28Map (test28YPt m) : ℝ)) := by linear_combination h1
          rw [mul_assoc _ (dyadicPhase ℓ _) _, hls, ← hom_eq]
          calc ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) *
                (dyadicPhase ℓ (test28YPt m : ℝ) -
                  omegaPhase ℓ * (((3 * (test28YPt m : ℝ) / (3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ)) : ℝ) : ℂ) *
                    dyadicPhase ℓ (test28Map (test28YPt m) : ℝ)))
              = ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ) -
                (test28Limit (test28YPt m) : ℂ) *
                  (((3 * (test28YPt m : ℝ) / (3 * (test28YPt m : ℝ) + (test28Defect (test28YPt m) : ℝ)) : ℝ) : ℂ) / (test28YPt m : ℂ)) *
                  (omegaPhase ℓ * dyadicPhase ℓ (test28Map (test28YPt m) : ℝ)) := by ring
            _ = ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) * dyadicPhase ℓ (test28YPt m : ℝ) -
                (test28Limit (test28YPt m) : ℂ) *
                  (((3 : ℝ) / 4 : ℂ) / (test28Map (test28YPt m) : ℂ)) *
                  (omegaPhase ℓ * dyadicPhase ℓ (test28Map (test28YPt m) : ℝ)) := by rw [hfrac]
            _ = _ := by ring
        unfold test28DefectTerm; simp only [hodd, ↓reduceIte]
        linear_combination hloss_split
      have hC_sp : fejerInner L (fun ℓ => ∑ x ∈ YL, test28DefectTerm ℓ x) Gstar =
          fejerInner L errY Gstar + fejerInner L leadY1 Gstar - fejerInner L leadY2 Gstar := by
        unfold fejerInner
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => by dsimp only; rw [hY_decomp ℓ]; ring
      rw [hC_sp]
      -- Subpiece C1 (`errY` against `Gstar`):
      have hC1 : ‖fejerInner L errY Gstar‖ ≤ C_C1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
        have herrY_pt : ∀ ℓ : ℤ, ‖errY ℓ‖ ≤
            (2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
          intro ℓ
          dsimp only [errY]
          calc ‖∑ m ∈ MY, _‖
              ≤ ∑ m ∈ MY, 2 * 10000000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) /
                  (a * (L : ℝ)) * ‖1 - omegaPhase ℓ‖ := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
                have hbd := (Finset.mem_filter.mp hm).2
                have hm1 : 1 ≤ m := by
                  by_contra hm0; push Not at hm0
                  have : m = 0 := by omega
                  rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
                have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
                have hG := (test28TwistedTrace_Y_bounds_43a ℓ hm1).2
                have hrp_le : ((test28YPt m : ℝ) / (test28H : ℝ)) ^ ((1 : ℝ) / 32) ≤
                    (b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32) := by
                  rw [← Real.mul_rpow (by positivity) hLpos.le,
                    show (b / (test28H : ℝ)) * (L : ℝ) = b * (L : ℝ) / (test28H : ℝ) by ring]
                  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hbd.2 hH_pos.le) (by norm_num)
                rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, norm_div, Complex.norm_natCast]
                have hnum : ‖(1 + test28TwistedTrace ℓ (test28YPt m)) - (test28Limit (test28YPt m) : ℂ)‖ ≤
                    10000000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) * ‖1 - omegaPhase ℓ‖ :=
                  le_trans hG (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp_le (by norm_num)) (norm_nonneg _))
                calc _ ≤ (10000000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) * ‖1 - omegaPhase ℓ‖ /
                        (a * (L : ℝ))) * 2 :=
                      mul_le_mul (div_le_div₀ (by positivity) hnum (by positivity) hbd.1)
                        (hloss_le2 ℓ _ hodd) (norm_nonneg _) (by positivity)
                  _ = _ := by ring
            _ = (MY.card : ℝ) * (2 * 10000000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) /
                  (a * (L : ℝ)) * ‖1 - omegaPhase ℓ‖) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((b / 12 + 1) * (L : ℝ)) * (2 * 10000000 * ((b / (test28H : ℝ)) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ ((1 : ℝ) / 32)) /
                  (a * (L : ℝ)) * ‖1 - omegaPhase ℓ‖) := mul_le_mul_of_nonneg_right hMY_card (by positivity)
            _ = (2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32) * ‖1 - omegaPhase ℓ‖ := by
                dsimp only [cY_fac]; field_simp [hLpos.ne', ha.ne']
        have herrY_L2 : Real.sqrt (fejerL2Sq L errY) ≤
            (2 * 10000000 * cY_fac) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160) := by
          have hsq : fejerL2Sq L errY ≤
              ((2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 *
                fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ) := by
            unfold fejerL2Sq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (herrY_pt ℓ) 2
            rw [mul_pow] at h1
            have := mul_le_mul_of_nonneg_left h1 (fejerWeight_nonneg_43a hℓ)
            linarith
          calc Real.sqrt (fejerL2Sq L errY)
              ≤ Real.sqrt (((2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 *
                  fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) := Real.sqrt_le_sqrt hsq
            _ = ((2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32)) *
                  Real.sqrt (fejerL2Sq L (fun ℓ => 1 - omegaPhase ℓ)) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            _ ≤ ((2 * 10000000 * cY_fac) * (L : ℝ) ^ ((1 : ℝ) / 32)) *
                  (Real.sqrt 8 * (L : ℝ) ^ (-(1 : ℝ) / 20)) := mul_le_mul_of_nonneg_left h1om_L2 (by positivity)
            _ = (2 * 10000000 * cY_fac) * Real.sqrt 8 *
                  ((L : ℝ) ^ ((1 : ℝ) / 32) * (L : ℝ) ^ (-(1 : ℝ) / 20)) := by ring
            _ = (2 * 10000000 * cY_fac) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160) := by
                rw [← Real.rpow_add hLpos]; congr 2; norm_num
        calc ‖fejerInner L errY Gstar‖
            ≤ Real.sqrt (fejerL2Sq L errY) * Real.sqrt (fejerL2Sq L Gstar) := fejerInner_norm_le_43a L _ _
          _ ≤ ((2 * 10000000 * cY_fac) * Real.sqrt 8 * (L : ℝ) ^ (-(3 : ℝ) / 160)) *
                (Fstar * Real.sqrt 2) := mul_le_mul herrY_L2 hG_L2 (Real.sqrt_nonneg _) (by positivity)
          _ = C_C1_piece * (L : ℝ) ^ (-(3 : ℝ) / 160) := by dsimp only [C_C1_piece]; ring
          _ ≤ C_C1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
      -- Subpiece C2 (`leadY1` against `Gstar`):
      have hC2a : ‖fejerInner L leadY1 Gstar‖ ≤ Fstar * (24 / a) * C_Y1 * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
        have hlin : fejerInner L leadY1 Gstar = ∑ m ∈ MY,
            (-(Fstar : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) *
              (twoFreqKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 +
                (-Real.log test28RayQ / Real.log 2)) : ℂ)) := by
          have hpull : ∀ m ∈ MY,
              fejerInner L (fun ℓ => ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) *
                dyadicPhase ℓ (test28YPt m : ℝ)) Gstar =
              -(Fstar : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28YPt m : ℂ)) *
                (twoFreqKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 +
                  (-Real.log test28RayQ / Real.log 2)) : ℂ) := by
            intro m hm
            have hy_pos : (0 : ℝ) < (test28YPt m : ℝ) := lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hm).2.1
            have harg : Real.log (test28YPt m : ℝ) / Real.log 2 + (-Real.log test28RayQ / Real.log 2) =
                Real.log ((test28YPt m : ℝ) / test28RayQ) / Real.log 2 := by
              rw [Real.log_div hy_pos.ne' hQ_pos.ne']; ring
            rw [harg, ← fejerInner_dyadicPhase_eq_twoFreqKernel_43a hL1 hy_pos hQ_pos]
            unfold fejerInner; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            dsimp only [Gstar]; simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
          rw [← Finset.sum_congr rfl hpull]
          unfold fejerInner; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [leadY1]; rw [Finset.sum_mul, Finset.mul_sum]
        rw [hlin]
        have hsum_K := hCY1 L hL1 (-Real.log test28RayQ / Real.log 2)
        calc ‖∑ m ∈ MY, _‖
            ≤ ∑ m ∈ MY, (Fstar * (24 / (a * (L : ℝ)))) *
                twoFreqKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 + (-Real.log test28RayQ / Real.log 2)) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
              have hbd := (Finset.mem_filter.mp hm).2
              have hm1 : 1 ≤ m := by
                by_contra hm0; push Not at hm0
                have : m = 0 := by omega
                rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
              have hlim_bd := test28Limit_Y_bounds_43a hm1
              rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
                Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos hF_pos, abs_of_nonneg hlim_bd.1,
                abs_of_nonneg (twoFreqKernel_basic_and_near_collision.2.1 L _).1]
              have hfrac : test28Limit (test28YPt m) / (test28YPt m : ℝ) ≤ 24 / (a * (L : ℝ)) :=
                div_le_div₀ (by norm_num) hlim_bd.2 (by positivity) hbd.1
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hF_pos.le)
                (twoFreqKernel_basic_and_near_collision.2.1 L _).1
          _ = (Fstar * (24 / (a * (L : ℝ)))) *
                ∑ m ∈ MY, twoFreqKernel L (Real.log (test28YPt m : ℝ) / Real.log 2 + (-Real.log test28RayQ / Real.log 2)) := by
              rw [← Finset.mul_sum]
          _ ≤ (Fstar * (24 / (a * (L : ℝ)))) * (C_Y1 * (fejerOrder L : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_K (by positivity)
          _ ≤ (Fstar * (24 / (a * (L : ℝ)))) * (C_Y1 * (L : ℝ) ^ ((1 : ℝ) / 10)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le hCY1_pos.le) (by positivity)
          _ = Fstar * (24 / a) * C_Y1 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
              have hpow : (L : ℝ) ^ ((1 : ℝ) / 10) / (L : ℝ) = (L : ℝ) ^ (-(9 : ℝ) / 10) := by
                conv_lhs => arg 2; rw [← Real.rpow_one (L : ℝ)]
                rw [← Real.rpow_sub hLpos]; congr 1; norm_num
              rw [← hpow]; ring
          _ ≤ Fstar * (24 / a) * C_Y1 * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
      -- Subpiece C3 (`leadY2` against `Gstar`): map each `m ∈ MY` to `k(m)` with `test28Map (y_m) = y_{k(m)}`
      -- (multiplicity `≤ 2`, and `y_{k(m)} ∈ [(a/2) L, 2 b L]`)!
      have hC2b : ‖fejerInner L leadY2 Gstar‖ ≤ Fstar * (48 / a) * C_Y2 * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
        let φ2 : ℝ := Real.log ((4 : ℝ) / 3 / test28RayQ) / Real.log 2
        let MY2 : Finset ℕ := (Finset.range (Nat.floor ((2 * b) * (L : ℝ)) + 1)).filter
          (fun k => (a / 2) * (L : ℝ) ≤ (test28YPt k : ℝ) ∧ (test28YPt k : ℝ) ≤ (2 * b) * (L : ℝ))
        let kOf : ℕ → ℕ := fun m => (test28Map (test28YPt m) - test28H) / 12
        have hkOf_spec : ∀ m ∈ MY,
            test28Map (test28YPt m) = test28YPt (kOf m) ∧ kOf m ∈ MY2 ∧ 1 ≤ kOf m := by
          intro m hm
          have hbd := (Finset.mem_filter.mp hm).2
          have hm1 : 1 ≤ m := by
            by_contra hm0; push Not at hm0
            have : m = 0 := by omega
            rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
          have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
          have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt m := by
            rintro ⟨j, hj⟩
            cases j with
            | zero => unfold test28Ray test28YPt at hj; omega
            | succ r =>
              have h := test28Ray_mod12_and_step_43a.2.1 r
              have h1 : test28YPt m % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
              rw [← hj] at h1; split_ifs at h <;> omega
          have hM_eq : test28Map (test28YPt m) = test28OffMap (test28YPt m) := by unfold test28Map; simp [hnr]
          have hspec := test28OffMap_spec_43a hodd
          have hY_U := hspec.1
          have hH_mod : test28H % 12 = 1 := by rw [test28H_eq_43a]; omega
          have hU_eq : test28Map (test28YPt m) = test28YPt (kOf m) := by
            obtain ⟨h1, h2⟩ := hY_U
            have hEq : test28OffMap (test28YPt m) = test28H + 12 * ((test28OffMap (test28YPt m) - test28H) / 12) := by omega
            rw [hM_eq]; dsimp only [kOf]; rw [hM_eq]; exact hEq
          have h3ge : 4 * test28H ≤ 3 * test28YPt m := by
            have hreal : (4 : ℝ) * (test28H : ℝ) ≤ 3 * (test28YPt m : ℝ) := by linarith [hbd.1, haL_ge]
            exact_mod_cast hreal
          have hU_lt : test28Map (test28YPt m) < test28YPt m := by
            rw [hM_eq]; exact (hspec.2.2.2.2.2.2.2 h3ge).2
          have h4U : 3 * test28YPt m < 4 * test28Map (test28YPt m) := by
            rw [hM_eq]; have := hspec.2.2.2.1; have := hspec.2.2.2.2.1; omega
          have hyk_lo : (a / 2) * (L : ℝ) ≤ (test28YPt (kOf m) : ℝ) := by
            rw [← hU_eq]; have h4r : 3 * (test28YPt m : ℝ) < 4 * (test28Map (test28YPt m) : ℝ) := by exact_mod_cast h4U
            linarith [hbd.1]
          have hyk_hi : (test28YPt (kOf m) : ℝ) ≤ (2 * b) * (L : ℝ) := by
            rw [← hU_eq]; have : (test28Map (test28YPt m) : ℝ) < (test28YPt m : ℝ) := by exact_mod_cast hU_lt
            linarith [hbd.2, mul_pos hb hLpos]
          have hk1 : 1 ≤ kOf m := by
            by_contra hk0; push Not at hk0
            have : kOf m = 0 := by omega
            rw [this] at hyk_lo; unfold test28YPt at hyk_lo; simp at hyk_lo; linarith
          have hk_lt : kOf m < Nat.floor ((2 * b) * (L : ℝ)) + 1 := by
            have h1 : test28YPt (kOf m) ≤ Nat.floor ((2 * b) * (L : ℝ)) := Nat.le_floor hyk_hi
            unfold test28YPt at h1; omega
          exact ⟨hU_eq, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hyk_lo, hyk_hi⟩, hk1⟩
        have hfib_le2 : ∀ k ∈ MY2, (MY.filter (fun m => kOf m = k)).card ≤ 2 := by
          intro k _
          by_cases hk0 : k = 0
          · have hempty : MY.filter (fun m => kOf m = k) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro m hm
              have hmM := (Finset.mem_filter.mp hm).1
              have hk1 := (hkOf_spec m hmM).2.2
              have hkeq := (Finset.mem_filter.mp hm).2
              omega
            rw [hempty, Finset.card_empty]; norm_num
          · have hk1 : 1 ≤ k := by omega
            have hsub : MY.filter (fun m => kOf m = k) ⊆ Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2 := by
              intro m hm
              have hmM := (Finset.mem_filter.mp hm).1
              have hkeq := (Finset.mem_filter.mp hm).2
              have hbd := (Finset.mem_filter.mp hmM).2
              have hm1 : 1 ≤ m := by
                by_contra hm0; push Not at hm0
                have : m = 0 := by omega
                rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
              have hnr : ¬ ∃ j : ℕ, test28Ray j = test28YPt m := by
                rintro ⟨j, hj⟩
                cases j with
                | zero => unfold test28Ray test28YPt at hj; omega
                | succ r =>
                  have h := test28Ray_mod12_and_step_43a.2.1 r
                  have h1 : test28YPt m % 12 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
                  rw [← hj] at h1; split_ifs at h <;> omega
              have hOff : test28OffMap (test28YPt m) = test28YPt k := by
                have h1 := (hkOf_spec m hmM).1; rw [hkeq] at h1
                unfold test28Map at h1; simp only [hnr, ↓reduceDIte] at h1; exact h1
              have h3m := (test28OffMap_YPt_eq_YPt_iff_43a hm1 hk1).mp hOff
              rw [Finset.mem_Icc]
              unfold test28InvPair test28StepInterval; simp only [hk0, ↓reduceIte, Function.iterate_one]; omega
            have hcard_le : (Finset.Icc (test28InvPair 1 k).1 (test28InvPair 1 k).2).card ≤ 2 := by
              rw [Nat.card_Icc]; unfold test28InvPair test28StepInterval; simp only [hk0, ↓reduceIte, Function.iterate_one]; omega
            exact le_trans (Finset.card_le_card hsub) hcard_le
        have hlin : fejerInner L leadY2 Gstar = ∑ m ∈ MY,
            (-(Fstar : ℂ) * (((3 : ℝ) / 4 : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28Map (test28YPt m) : ℂ))) *
              (twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) : ℂ)) := by
          have hpull : ∀ m ∈ MY,
              fejerInner L (fun ℓ => (((3 : ℝ) / 4 : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28Map (test28YPt m) : ℂ))) *
                dyadicPhase ℓ (((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ))) Gstar =
              -(Fstar : ℂ) * (((3 : ℝ) / 4 : ℂ) * ((test28Limit (test28YPt m) : ℂ) / (test28Map (test28YPt m) : ℂ))) *
                (twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) : ℂ) := by
            intro m hm
            have hsp := hkOf_spec m hm
            have hyk_pos : (0 : ℝ) < (test28YPt (kOf m) : ℝ) :=
              lt_of_lt_of_le (by positivity) (Finset.mem_filter.mp hsp.2.1).2.1
            have hU_pos : (0 : ℝ) < ((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ) := by rw [hsp.1]; positivity
            have harg : Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2 =
                Real.log ((((4 : ℝ) / 3) * (test28Map (test28YPt m) : ℝ)) / test28RayQ) / Real.log 2 := by
              dsimp only [φ2]; rw [hsp.1,
                show ((4 : ℝ) / 3) * (test28YPt (kOf m) : ℝ) / test28RayQ =
                  (test28YPt (kOf m) : ℝ) * (((4 : ℝ) / 3) / test28RayQ) by ring,
                Real.log_mul hyk_pos.ne' (by positivity), add_div]
            rw [harg, ← fejerInner_dyadicPhase_eq_twoFreqKernel_43a hL1 hU_pos hQ_pos]
            unfold fejerInner; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            dsimp only [Gstar]; simp only [map_mul, map_neg, Complex.conj_ofReal]; ring
          rw [← Finset.sum_congr rfl hpull]
          unfold fejerInner; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [leadY2]; rw [Finset.sum_mul, Finset.mul_sum]
        rw [hlin]
        have hsum_K := hCY2 L hL1 φ2
        have hfib_sum : ∑ m ∈ MY, twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) ≤
            2 * ∑ k ∈ MY2, twoFreqKernel L (Real.log (test28YPt k : ℝ) / Real.log 2 + φ2) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => (hkOf_spec m hm).2.1), Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hcongr : ∀ m ∈ MY.filter (fun m => kOf m = k),
              twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) =
              twoFreqKernel L (Real.log (test28YPt k : ℝ) / Real.log 2 + φ2) := fun m hm => by
            rw [(Finset.mem_filter.mp hm).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le2 k hk)
            (twoFreqKernel_basic_and_near_collision.2.1 L _).1
        calc ‖∑ m ∈ MY, _‖
            ≤ ∑ m ∈ MY, (Fstar * (24 / a) / (L : ℝ)) *
                twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
              have hsp := hkOf_spec m hm
              have hbd := (Finset.mem_filter.mp hm).2
              have hm1 : 1 ≤ m := by
                by_contra hm0; push Not at hm0
                have : m = 0 := by omega
                rw [this] at hbd; unfold test28YPt at hbd; simp at hbd; linarith
              have hlim_bd := test28Limit_Y_bounds_43a hm1
              have hyk_ge : (a / 2) * (L : ℝ) ≤ (test28Map (test28YPt m) : ℝ) := by
                rw [hsp.1]; exact (Finset.mem_filter.mp hsp.2.1).2.1
              rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_div,
                Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                Complex.norm_natCast, show ‖(4 : ℂ)‖ = 4 by norm_num,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                show |(3 : ℝ)| = 3 by norm_num, abs_of_pos hF_pos,
                abs_of_nonneg hlim_bd.1, abs_of_nonneg (twoFreqKernel_basic_and_near_collision.2.1 L _).1]
              have hcoeff : Fstar * ((3 : ℝ) / 4 * (test28Limit (test28YPt m) / (test28Map (test28YPt m) : ℝ))) ≤
                  Fstar * (24 / a) / (L : ℝ) := by
                have h1 : test28Limit (test28YPt m) / (test28Map (test28YPt m) : ℝ) ≤ 24 / ((a / 2) * (L : ℝ)) :=
                  div_le_div₀ (by norm_num) hlim_bd.2 (by positivity) hyk_ge
                have h2 : (3 : ℝ) / 4 * (24 / ((a / 2) * (L : ℝ))) = 36 / (a * (L : ℝ)) := by
                  field_simp [ha.ne', hLpos.ne']; ring
                -- Actually `3/4 * 24 / (a/2) = 36 / a` ≤ `48 / a`, wait we used `24 / a` here so check:
                -- `3/4 * 24 / (a/2) = 36 / a`, wait let's bound `hC2b` by `Fstar * (72 / a) * C_Y2`?
                -- Even cleaner: `(3/4) * (24 / ((3/4) * a * L)) = 24 / (a * L)` because `4 * U_*(y_m) > 3 * y_m ≥ 3 * a * L`,
                -- so `U_*(y_m) ≥ (3/4) * a * L`!!
                have hodd : test28YPt m % 2 = 1 := by unfold test28YPt; rw [test28H_eq_43a]; omega
                have h4U : 3 * (test28YPt m : ℝ) ≤ 4 * (test28Map (test28YPt m) : ℝ) := by
                  have hst := test28_map_structure_and_global_ray_entry.2.1 _ hodd
                  have hpow : 2 ^ test28Val (test28YPt m) ≤ 4 := by rcases hst.1 with h | h <;> rw [h] <;> norm_num
                  have hnat : 3 * test28YPt m ≤ 4 * test28Map (test28YPt m) := by
                    have := hst.2.1; have := Nat.mul_le_mul_right (test28Map (test28YPt m)) hpow; omega
                  exact_mod_cast hnat
                have hU_ge34 : (3 : ℝ) / 4 * (a * (L : ℝ)) ≤ (test28Map (test28YPt m) : ℝ) := by linarith [hbd.1]
                have h1' : test28Limit (test28YPt m) / (test28Map (test28YPt m) : ℝ) ≤
                    24 / ((3 : ℝ) / 4 * (a * (L : ℝ))) :=
                  div_le_div₀ (by norm_num) hlim_bd.2 (by positivity) hU_ge34
                have h2' : (3 : ℝ) / 4 * (24 / ((3 : ℝ) / 4 * (a * (L : ℝ)))) = (24 / a) / (L : ℝ) := by
                  field_simp [ha.ne', hLpos.ne']
                have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 3 / 4)) hF_pos.le
                rw [h2'] at this
                have hEq : Fstar * (24 / a / (L : ℝ)) = Fstar * (24 / a) / (L : ℝ) := by ring
                linarith
              exact mul_le_mul_of_nonneg_right hcoeff (twoFreqKernel_basic_and_near_collision.2.1 L _).1
          _ = (Fstar * (24 / a) / (L : ℝ)) *
                ∑ m ∈ MY, twoFreqKernel L (Real.log (test28YPt (kOf m) : ℝ) / Real.log 2 + φ2) := by rw [← Finset.mul_sum]
          _ ≤ (Fstar * (24 / a) / (L : ℝ)) *
                (2 * ∑ k ∈ MY2, twoFreqKernel L (Real.log (test28YPt k : ℝ) / Real.log 2 + φ2)) :=
              mul_le_mul_of_nonneg_left hfib_sum (by positivity)
          _ ≤ (Fstar * (24 / a) / (L : ℝ)) * (2 * (C_Y2 * (fejerOrder L : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_K (by norm_num)) (by positivity)
          _ ≤ (Fstar * (24 / a) / (L : ℝ)) * (2 * (C_Y2 * (L : ℝ) ^ ((1 : ℝ) / 10))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le hCY2_pos.le) (by norm_num)) (by positivity)
          _ = Fstar * (48 / a) * C_Y2 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
              have hpow : (L : ℝ) ^ ((1 : ℝ) / 10) / (L : ℝ) = (L : ℝ) ^ (-(9 : ℝ) / 10) := by
                conv_lhs => arg 2; rw [← Real.rpow_one (L : ℝ)]
                rw [← Real.rpow_sub hLpos]; congr 1; norm_num
              rw [← hpow]; ring
          _ ≤ Fstar * (48 / a) * C_Y2 * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)) (by positivity)
      calc ‖fejerInner L errY Gstar + fejerInner L leadY1 Gstar - fejerInner L leadY2 Gstar‖
          ≤ ‖fejerInner L errY Gstar‖ + ‖fejerInner L leadY1 Gstar‖ + ‖fejerInner L leadY2 Gstar‖ :=
            le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ C_C1_piece * (L : ℝ) ^ (-(11 : ℝ) / 800) +
            Fstar * (24 / a) * C_Y1 * (L : ℝ) ^ (-(11 : ℝ) / 800) +
            Fstar * (48 / a) * C_Y2 * (L : ℝ) ^ (-(11 : ℝ) / 800) :=
            add_le_add (add_le_add hC1 hC2a) hC2b
        _ = (C_C1_piece + C_C2_piece) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by dsimp only [C_C2_piece]; ring
    -- Sum Pieces A + B + C:
    have hnn_rp : 0 ≤ (L : ℝ) ^ (-(11 : ℝ) / 800) := by positivity
    calc ‖fejerInner L (test28BandDefect a b L) (fun ℓ => test28TotalDefect ℓ - Gstar ℓ) +
            fejerInner L (fun ℓ => ∑ x ∈ RL, test28DefectTerm ℓ x) Gstar +
            fejerInner L (fun ℓ => ∑ x ∈ YL, test28DefectTerm ℓ x) Gstar‖
        ≤ ‖fejerInner L (test28BandDefect a b L) (fun ℓ => test28TotalDefect ℓ - Gstar ℓ)‖ +
          ‖fejerInner L (fun ℓ => ∑ x ∈ RL, test28DefectTerm ℓ x) Gstar‖ +
          ‖fejerInner L (fun ℓ => ∑ x ∈ YL, test28DefectTerm ℓ x) Gstar‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C_A_piece + (C_B1_piece + C_B2_piece) + (C_C1_piece + C_C2_piece)) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
          linarith
      _ ≤ (C_A_piece + C_B1_piece + C_B2_piece + C_C1_piece + C_C2_piece + 1) * (L : ℝ) ^ (-(11 : ℝ) / 800) := by
          linarith
  obtain ⟨C_tot, hCtot_pos, hCtot⟩ := hdecay
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨L_big, hCtot⟩) ?_
  have h0 : Tendsto (fun x : ℝ => x ^ (-(11 : ℝ) / 800)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (11 : ℝ) / 800)).congr fun x => by congr 1; ring
  have h1 := h0.comp tendsto_natCast_atTop_atTop
  simpa using h1.const_mul C_tot

end Pillar3Test28Countermodel

/-! ## Section 4: Master Wave 43A Package -/

section MasterPackage43A

/-- **Wave 43A Master Theorem (`wave43a_master_package`):**
Unites all three unconditional global pillars of Wave 43A with zero custom axioms:
1. **Pillar 1 — Exact Fejér–Mellin Two-Frequency Autocorrelation Expansion & Raw-Diagonal Growth:**
   Uniform single-moving-near-collision approximation of `T_L(β)`, exact asymptotic expansion of
   `fejerEnergy L` in terms of `T_L(θ_B - θ_{B'})`, exact-collision convergence criterion &
   off-group converse, and logarithmic raw-diagonal growth
   `liminf_{L → ∞} D_L / log L ≥ (1 / (5 log(3/2))) ∑'_B (divFlux B)^2`.
2. **Pillar 2 — Exact Remaining-Phase Edge-Integral Localization:**
   Exact edge-integral representation of `twistedLoss ℓ x` via `d(x) = -log R_∞(x)`,
   exact ray telescoping and tail overshoot `≤ -(3/2 - o(1)) F_B` along aligning resonances,
   exact source-propagated closed form `J_{B, L}(ℓ) = -1 + (exp(s_ℓ B/L) - 1) / (s_ℓ B/L)`, and
   remaining-phase localization `lim_{B → ∞} limsup_{L → ∞} ‖S_{ℓ, B, L} - S_ℓ‖_{L, w} = 0`.
3. **Pillar 3 — Test 28 Bounded Positive-Integer Perturbed Transfer Countermodel:**
   Genuine positive odd-integer map `U_* = test28Map` with `1 ≤ d_*(x) ≤ 4 H` (`≤ 47` on the ray
   and for `3x ≥ 4 H`), strict ray non-repetition, global ray entry, exponential transfer
   convergence, exact multiple-of-3 pinning, unconditional positive real attenuation, exact
   zero-frequency conservation `S_0^* + h^* / Q^* = (1/2) log(4/3)`, YET
   `liminf_{ℓ ∈ R} Re(S_ℓ^*) = -h^* / Q^* < 0`, `E_L^* → (h^* / Q^*)^2 > 0`, and vanishing
   physical-band projection `⟨S^*_{ℓ, [aL, bL]}, S^*_ℓ⟩_{L, w} → 0` for all `0 < a < b`. -/
theorem wave43a_master_package :
    (Tendsto (fun L : ℕ => fejerEnergy L -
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
        atTop (nhds 0)) := by
  exact ⟨fejerEnergy_exact_twoFreq_expansion,
    fun S => (rawDiagonal_log_growth.1 S).2,
    remainingPhase_closed_form_and_localization.2.2.2,
    test28_transfer_convergence_pinning_and_conservation.2.2.2.2.2.1,
    test28_barrier_liminf_energy_and_band_projection.1,
    test28_barrier_liminf_energy_and_band_projection.2.1,
    test28_barrier_liminf_energy_and_band_projection.2.2⟩

end MasterPackage43A

end Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier

/-! ## Axiom Verification for ALL Public Theorems in Wave 43A -/
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.twoFreqKernel_basic_and_near_collision
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.fejerEnergy_exact_twoFreq_expansion
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.compResonantEquiv_iff_exists_distToInt_zero
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.fejerEnergy_exact_collision_criterion_and_converse
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.rawDiagonal_log_growth
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.remainingPhase_series_and_edge_integral
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.divergent_ray_telescoping_and_tail_overshoot
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.remainingPhase_closed_form_and_localization
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.test28_ray_properties_and_non_repetition
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.test28_map_structure_and_global_ray_entry
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.test28_transfer_convergence_pinning_and_conservation
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.test28_barrier_liminf_energy_and_band_projection
#print axioms Collatz.Wave43.FejerAutocorrelationAndPerturbedTransferBarrier.wave43a_master_package
