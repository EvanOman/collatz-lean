import Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
import Collatz.Theory.EffectiveLinearFormsAndPade
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Wave 41A — Resonant Twisted Conservation, Uniform Divergent-Ray Resonance, One-Sided Resonant Target, & Phase-Free Fejér Energy

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Exact Geometric Boundary `B_3(ℓ)` vs. Unconditional Unboundedness of `C_3(ℓ)` & `W_ℓ`
1. `geometricBoundary ℓ` (`B_3(ℓ)`): `(1 / 2) * log(4 / 3)` at `ℓ = 0`, `(ω_ℓ - 1) / (2 i τ_ℓ)`
   at `ℓ ≠ 0`, with zero-oscillation identity `ω_ℓ^n * (2 · 3^n)^{i τ_ℓ} = 1` and `‖B_3(ℓ)‖ ≤ 1 / |τ_ℓ|`.
2. Exact Euler–Maclaurin factorization `C_3(ℓ) = (1 - ω_ℓ) * Z_{ρ_1}(ℓ)` for `ℓ ≠ 0`, yielding the
   sharp logarithmic bound `‖C_3(ℓ)‖ ≤ C * distToInt (ℓ * log 3 / log 2) * log (2 + |ℓ|)`.
3. Unconditional Cesàro mean `(1 / (2L + 1)) ∑_{|ℓ| ≤ L} C_3(ℓ) → 1` (`≠ 0`), sealing naive
   Riemann–Lebesgue decay of `C_3(ℓ)`.
4. Unconditional unboundedness of BOTH `C_3(ℓ) = twistedCutoffConst ℓ` and
   `W_ℓ = twistedHarmonicDefectLim ℓ` via the nonnegative prime-product trigonometric polynomial
   `P_P(ℓ) = ∏_{p ∈ P} (1 + cos(τ_ℓ log p))` over finite sets of primes `p > 3`.

## Pillar 2 — Uniform Twisted Resonance Across ALL `ℓ ∈ ℤ` on Any Divergent Component `D`
1. Component Laurent amplitude `A_D(r, w) = ∑_{m, z ∈ D} g_m(z) R_∞(z) w^{m + 1 - phaseOf r z}`
   satisfying `A_D(r, 1) = divFlux D > 0` and `compFourierCoeff D ℓ = Q(r)^{i τ_ℓ} * A_D(r, ω_ℓ)`.
2. Exact Test-20 phase-slice difference formula
   `A_D(r, w) = ∑'_{j : ℤ} (P_D(-j - 1) - P_D(-j)) * w^j` with unconditional total-variation summability.
3. Uniform twisted resonance across ALL `ℓ ∈ ℤ`:
   `lim_{t → ∞} sup_{ℓ ∈ ℤ} ‖ω_ℓ^{-t} R_∞(r_t) (H_ℓ(r_t) / r_t) - A_D(r, ω_ℓ)‖ = 0`.

## Pillar 3 — One-Sided Resonant Target (`liminf_{ℓ ∈ R} Re(S_ℓ) = -F`) & Phase-Free Fejér Energy
1. Along `R = {ℓ : ℤ | 2 ≤ ℓ ∧ distToInt (ℓ * log 3 / log 2) < 1 / (log (2 + ℓ))^2}`:
   `C_3(ℓ) → 0`, `limsup_{ℓ ∈ R} ‖S_ℓ‖ = F`, `liminf_{ℓ ∈ R} (S_ℓ).re = -F`, and the purely
   one-sided no-divergence equivalence on frozen `Collatz.iter`:
   `(∀ n > 0, BddAbove (Set.range (Collatz.iter · n))) ↔ 0 ≤ liminf_{ℓ ∈ R} (S_ℓ).re`.
2. Fejér-weighted mean-square energy `E_L` with `M = ⌊L^{1/10}⌋`, using our repo's verified
   effective two-log irrationality measure (`EffectiveLinearFormsAndPade.two_log_power_bound_nine`):
   `∑'_B (divFlux B)^2 ≤ liminf_L E_L ≤ limsup_L E_L ≤ F^2`, and the phase-free equivalence
   `(∀ n > 0, BddAbove (Set.range (Collatz.iter · n))) ↔ Tendsto E atTop (nhds 0)`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy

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
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Shared Elementary Helpers, Distance to `ℤ`, Fejér Kernel, & `L²` Majorant -/

section Helpers41A

/-- Distance from a real number `x` to the nearest integer: `‖x‖_ℤ = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

theorem distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| :=
  round_le x m

theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  refine le_antisymm ?_ ?_
  · have h := distToInt_le_abs_sub_int (-x) (-round x)
    push_cast at h
    have heq : |-x - -(round x : ℝ)| = distToInt x := by
      unfold distToInt
      rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    rwa [heq] at h
  · have h := distToInt_le_abs_sub_int x (-round (-x))
    push_cast at h
    have heq : |x - -(round (-x) : ℝ)| = distToInt (-x) := by
      unfold distToInt
      rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    rwa [heq] at h

private theorem cPhase_zero_41a : cPhase 0 = 1 := by
  unfold cPhase; simp

private theorem cPhase_add_41a (a b : ℝ) : cPhase (a + b) = cPhase a * cPhase b := by
  unfold cPhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private theorem cPhase_sub_41a (a b : ℝ) : cPhase (a - b) = cPhase a * (cPhase b)⁻¹ := by
  unfold cPhase; push_cast; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring

private theorem cPhase_neg_41a (θ : ℝ) : cPhase (-θ) = (cPhase θ)⁻¹ := by
  unfold cPhase; push_cast; rw [← Complex.exp_neg]; congr 1; ring

private theorem cPhase_norm_41a (θ : ℝ) : ‖cPhase θ‖ = 1 := by
  unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private theorem cPhase_conj_41a (θ : ℝ) : starRingEnd ℂ (cPhase θ) = cPhase (-θ) := by
  unfold cPhase; rw [← Complex.exp_conj]; simp

private theorem cPhase_two_pi_int_41a (m : ℤ) : cPhase (2 * Real.pi * (m : ℝ)) = 1 := by
  unfold cPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

private theorem cPhase_zpow_41a (θ : ℝ) (k : ℤ) : (cPhase θ) ^ k = cPhase ((k : ℝ) * θ) := by
  unfold cPhase
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

private theorem cPhase_pow_41a (θ : ℝ) (k : ℕ) : (cPhase θ) ^ k = cPhase ((k : ℝ) * θ) := by
  simpa using cPhase_zpow_41a θ (k : ℤ)

private theorem norm_cPhase_sub_one_sq_41a (θ : ℝ) :
    ‖cPhase θ - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hexp : cPhase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold cPhase
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [← Complex.normSq_eq_norm_sq, hexp]
  have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]; ring
  have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
    rw [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.one_im]; ring
  rw [Complex.normSq_apply, hre, him]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
    have heq : 2 * (θ / 2) = θ := by ring
    rw [heq] at h2
    nlinarith
  nlinarith

private theorem norm_cPhase_sub_one_le_41a (θ : ℝ) : ‖cPhase θ - 1‖ ≤ |θ| := by
  have hsq : ‖cPhase θ - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [norm_cPhase_sub_one_sq_41a]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (cPhase θ - 1), abs_nonneg θ]

private theorem norm_cPhase_two_pi_sub_one_le_41a (α : ℝ) :
    ‖cPhase (2 * Real.pi * α) - 1‖ ≤ 2 * Real.pi * distToInt α := by
  have hper : cPhase (2 * Real.pi * α) = cPhase (2 * Real.pi * (α - (round α : ℝ))) := by
    have h : 2 * Real.pi * α = 2 * Real.pi * (α - (round α : ℝ)) + 2 * Real.pi * (round α : ℝ) := by ring
    rw [h, cPhase_add_41a, cPhase_two_pi_int_41a, mul_one]
  rw [hper]
  refine (norm_cPhase_sub_one_le_41a _).trans_eq ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rfl

/-- Jordan lower bound on the chord length: `4 * distToInt α ≤ ‖e^{2π i α} - 1‖`. -/
private theorem four_mul_distToInt_le_norm_cPhase_sub_one_41a (α : ℝ) :
    4 * distToInt α ≤ ‖cPhase (2 * Real.pi * α) - 1‖ := by
  set δ : ℝ := α - (round α : ℝ)
  have hper : cPhase (2 * Real.pi * α) = cPhase (2 * Real.pi * δ) := by
    have h : 2 * Real.pi * α = 2 * Real.pi * δ + 2 * Real.pi * (round α : ℝ) := by dsimp [δ]; ring
    rw [h, cPhase_add_41a, cPhase_two_pi_int_41a, mul_one]
  rw [hper]
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round α
  have harg : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_ge : 2 * |δ| ≤ Real.sin (Real.pi * |δ|) := by
    have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |δ|) harg
    have hrew : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hsin_abs : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
    rcases le_total 0 δ with hpos | hneg
    · rw [abs_of_nonneg hpos] at hsin_ge ⊢
      exact hsin_ge.trans (le_abs_self _)
    · have h1 : |δ| = -δ := abs_of_nonpos hneg
      rw [h1] at hsin_ge
      have h2 : Real.sin (Real.pi * (-δ)) = -Real.sin (Real.pi * δ) := by
        rw [mul_neg, Real.sin_neg]
      rw [h2] at hsin_ge
      calc 2 * |δ| = 2 * (-δ) := by rw [h1]
        _ ≤ -Real.sin (Real.pi * δ) := hsin_ge
        _ ≤ |Real.sin (Real.pi * δ)| := neg_le_abs _
  have hsq : (4 * distToInt α) ^ 2 ≤ ‖cPhase (2 * Real.pi * δ) - 1‖ ^ 2 := by
    rw [norm_cPhase_sub_one_sq_41a]
    have hdiv : 2 * Real.pi * δ / 2 = Real.pi * δ := by ring
    rw [hdiv]
    have hsq' : (2 * |δ|) ^ 2 ≤ |Real.sin (Real.pi * δ)| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_abs 2
    rw [sq_abs] at hsq'
    change (4 * |δ|) ^ 2 ≤ 4 * Real.sin (Real.pi * δ) ^ 2
    nlinarith
  nlinarith [distToInt_nonneg α, norm_nonneg (cPhase (2 * Real.pi * δ) - 1)]

/-- Second-order Taylor bound `‖e^{iθ} - 1 - iθ‖ ≤ θ^2 / 2` for all `θ : ℝ`. -/
private theorem norm_cPhase_sub_one_sub_I_mul_le_41a (θ : ℝ) :
    ‖cPhase θ - 1 - Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 / 2 := by
  have hexp : cPhase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    unfold cPhase
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (cPhase θ - 1 - Complex.I * (θ : ℂ)).re = Real.cos θ - 1 := by
    rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re]; ring
  have him : (cPhase θ - 1 - Complex.I * (θ : ℂ)).im = Real.sin θ - θ := by
    rw [hexp, Complex.sub_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.one_im]; ring
  have hsq : ‖cPhase θ - 1 - Complex.I * (θ : ℂ)‖ ^ 2 ≤ (θ ^ 2 / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    let g : ℝ → ℝ := fun t => t ^ 4 / 4 - ((Real.cos t - 1) ^ 2 + (Real.sin t - t) ^ 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (t ^ 2 - 4 * Real.sin (t / 2) ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
        have hp := (hasDerivAt_pow 4 t).div_const 4
        refine hp.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x : ℝ => (Real.cos x - 1) ^ 2) (2 * (Real.cos t - 1) * (-Real.sin t)) t := by
        have hp := ((Real.hasDerivAt_cos t).sub_const 1).fun_pow 2
        refine hp.congr_deriv ?_; ring
      have h3 : HasDerivAt (fun x : ℝ => (Real.sin x - x) ^ 2) (2 * (Real.sin t - t) * (Real.cos t - 1)) t := by
        have hp := ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).fun_pow 2
        refine hp.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
      have hsub := h1.sub (h2.add h3)
      have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h2m := Real.cos_two_mul' (t / 2)
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        have heq : 2 * (t / 2) = t := by ring
        rw [heq] at h2m
        nlinarith
      refine hsub.congr_deriv ?_
      rw [hcos]; ring
    have hge0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
      intro t ht
      have hg0 : g 0 = 0 := by dsimp [g]; simp
      have hmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hderiv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
          have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
          have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
          nlinarith
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    have hg_even : g (-θ) = g θ := by
      dsimp [g]; rw [Real.cos_neg, Real.sin_neg]; ring
    have hgt : 0 ≤ g θ := by
      rcases le_total 0 θ with hpos | hneg
      · exact hge0 θ hpos
      · rw [← hg_even]; exact hge0 (-θ) (by linarith)
    dsimp [g] at hgt
    nlinarith
  nlinarith [norm_nonneg (cPhase θ - 1 - Complex.I * (θ : ℂ)), sq_nonneg θ]

/-- Elementary `log(1 + u)` error: `|log(1 + u) - u| ≤ u^2 / 2` for `0 ≤ u`. -/
private theorem abs_log_one_add_sub_le_41a {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (1 + u) - u| ≤ u ^ 2 / 2 := by
  have hle : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u by linarith)]
  have hge : u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
    let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hf0 : f 0 = 0 := by dsimp [f]; simp
    have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (t ^ 2 / (1 + t)) t := by
      intro t ht
      have hpos : (1 + t : ℝ) ≠ 0 := by linarith
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log hpos
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        exact (hasDerivAt_id t).sub hsq
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hpos]; ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hderiv x hx0).deriv]
        positivity
    have hfu := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    rw [hf0] at hfu
    dsimp [f] at hfu
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Fejér kernel of order `M` evaluated at real phase `θ`:
`K_M(θ) = (1 / M) * ‖∑_{j < M} e^{2π i j θ}‖^2` for `M ≥ 1` (`0` at `M = 0`). -/
noncomputable def fejerKernel (M : ℕ) (θ : ℝ) : ℝ :=
  if M = 0 then 0 else
    (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2

theorem fejerKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ fejerKernel M θ := by
  unfold fejerKernel; split_ifs <;> positivity

theorem fejerKernel_zero_phase {M : ℕ} (hM : 1 ≤ M) : fejerKernel M 0 = (M : ℝ) := by
  unfold fejerKernel
  have hne : M ≠ 0 := by omega
  simp only [hne, ↓reduceIte, mul_zero, cPhase_zero_41a, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  field_simp [hMpos.ne']

/-- Exact Fourier-cosine expansion of the Fejér kernel:
`(fejerKernel M θ : ℂ) = ∑_{|j| < M} (1 - |j| / M) * e^{2π i j θ}` for `M ≥ 1`. -/
theorem fejerKernel_eq_sum {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    (fejerKernel M θ : ℂ) =
      ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        ((1 - (|j| : ℝ) / (M : ℝ) : ℝ) : ℂ) * cPhase (2 * Real.pi * (j : ℝ) * θ) := by
  have hMne : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMc_ne : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
  unfold fejerKernel
  simp only [hMne, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow]
  -- Expand `‖∑_{a < M} z^a‖^2 = (∑_{a < M} z^a) * conj(∑_{b < M} z^b)`
  let z : ℂ := cPhase (2 * Real.pi * θ)
  have hterm : ∀ a : ℕ, cPhase (2 * Real.pi * (a : ℝ) * θ) = z ^ a := fun a => by
    dsimp [z]; rw [cPhase_pow_41a]; congr 1; ring
  have hns : ((‖∑ a ∈ Finset.range M, cPhase (2 * Real.pi * (a : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 =
      (∑ a ∈ Finset.range M, z ^ a) * starRingEnd ℂ (∑ b ∈ Finset.range M, z ^ b) := by
    have hnormSq := Complex.mul_conj (∑ a ∈ Finset.range M, z ^ a)
    have h1 : ∑ a ∈ Finset.range M, cPhase (2 * Real.pi * (a : ℝ) * θ) = ∑ a ∈ Finset.range M, z ^ a :=
      Finset.sum_congr rfl fun a _ => hterm a
    rw [h1, hnormSq, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hns, map_sum, Finset.sum_mul_sum]
  have hpair : ∀ a b : ℕ, z ^ a * starRingEnd ℂ (z ^ b) =
      cPhase (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ) := fun a b => by
    dsimp [z]
    rw [map_pow, cPhase_conj_41a, cPhase_pow_41a, cPhase_pow_41a, ← cPhase_add_41a]
    congr 1; push_cast; ring
  simp_rw [hpair]
  -- Group pairs `(a, b) ∈ range M × range M` by fiber `j = (a : ℤ) - (b : ℤ) ∈ Icc (-(M:ℤ)+1) (M-1)`
  have hfiber : ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        cPhase (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * θ) =
      ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (((M : ℝ) - (|j| : ℝ) : ℝ) : ℂ) * cPhase (2 * Real.pi * (j : ℝ) * θ) := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hconst : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
          cPhase (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ) =
        (((Finset.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = j)
            (Finset.range M ×ˢ Finset.range M)).card : ℕ) : ℂ) * cPhase (2 * Real.pi * (j : ℝ) * θ) := by
      rw [← nsmul_eq_mul]
      calc ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
              cPhase (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ)
          = ∑ _p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
              cPhase (2 * Real.pi * (j : ℝ) * θ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by rw [Finset.sum_const]
    rw [hconst]
    congr 1
    -- Count the fiber cardinality: `M - j.natAbs`!
    have hcard : ((Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = j)).card =
        M - j.natAbs := by
      rcases le_total 0 j with hj0 | hj0
      · have hjnat : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj0
        have hbi : (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = j) =
            (Finset.range (M - j.natAbs)).image (fun b : ℕ => (b + j.natAbs, b)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩
            exact ⟨b, by omega, by omega, rfl⟩
          · rintro ⟨b', hb', rfl, rfl⟩
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbi, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
      · have hjnat : (j.natAbs : ℤ) = -j := Int.ofNat_natAbs_of_nonpos hj0
        have hbi : (Finset.range M ×ˢ Finset.range M).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = j) =
            (Finset.range (M - j.natAbs)).image (fun a : ℕ => (a, a + j.natAbs)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩
            exact ⟨a, by omega, rfl, by omega⟩
          · rintro ⟨a', ha', rfl, rfl⟩
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbi, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_range]
    rw [hcard]
    have hle : j.natAbs ≤ M := by omega
    have hcast : ((M - j.natAbs : ℕ) : ℝ) = (M : ℝ) - (|j| : ℝ) := by
      rw [Nat.cast_sub hle, Nat.cast_natAbs]
      simp
    rw [← Complex.ofReal_natCast, hcast]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  push_cast
  field_simp [hMc_ne]

/-- Exact algebraic Fejér cancellation identity:
`K_M(θ) * ‖1 - e^{2π i θ}‖^2 = (1 / M) * ‖1 - e^{2π i M θ}‖^2 ≤ 4 / M` for ALL `θ : ℝ` and `M ≥ 1`! -/
theorem fejerKernel_mul_norm_sub_one_sq_le {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    fejerKernel M θ * ‖1 - cPhase (2 * Real.pi * θ)‖ ^ 2 ≤ 4 / (M : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  unfold fejerKernel
  simp only [hMne, ↓reduceIte]
  let z : ℂ := cPhase (2 * Real.pi * θ)
  have htel : (1 - z) * (∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)) = 1 - z ^ M := by
    have hrew : ∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ) = ∑ j ∈ Finset.range M, z ^ j :=
      Finset.sum_congr rfl fun j _ => by dsimp [z]; rw [cPhase_pow_41a]; congr 1; ring
    rw [hrew]
    have hgeom := mul_geom_sum z M
    linear_combination -hgeom
  have hprod : ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2 * ‖1 - z‖ ^ 2 =
      ‖1 - z ^ M‖ ^ 2 := by
    rw [mul_comm, ← mul_pow, ← norm_mul, htel]
  have hle4 : ‖1 - z ^ M‖ ^ 2 ≤ 4 := by
    have h1 : ‖1 - z ^ M‖ ≤ 2 := by
      calc ‖1 - z ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ M‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_pow, cPhase_norm_41a, one_pow]
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (1 - z ^ M)]
  calc (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2 * ‖1 - z‖ ^ 2
      = (1 / (M : ℝ)) * (‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2 * ‖1 - z‖ ^ 2) := by ring
    _ = (1 / (M : ℝ)) * ‖1 - z ^ M‖ ^ 2 := by rw [hprod]
    _ ≤ (1 / (M : ℝ)) * 4 := mul_le_mul_of_nonneg_left hle4 (by positivity)
    _ = 4 / (M : ℝ) := by ring

/-- Pointwise off-diagonal decay of the Fejér kernel:
`fejerKernel M θ ≤ 1 / (4 * M * distToInt θ ^ 2)` whenever `distToInt θ > 0`. -/
theorem fejerKernel_le_inv_dist_sq {M : ℕ} (hM : 1 ≤ M) {θ : ℝ} (hθ : 0 < distToInt θ) :
    fejerKernel M θ ≤ 1 / (4 * (M : ℝ) * distToInt θ ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hchord : 4 * distToInt θ ≤ ‖1 - cPhase (2 * Real.pi * θ)‖ := by
    rw [norm_sub_rev]
    exact four_mul_distToInt_le_norm_cPhase_sub_one_41a θ
  have hsq : 16 * distToInt θ ^ 2 ≤ ‖1 - cPhase (2 * Real.pi * θ)‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hchord 2
    nlinarith
  have hmul := fejerKernel_mul_norm_sub_one_sq_le hM θ
  have h1 : fejerKernel M θ * (16 * distToInt θ ^ 2) ≤ 4 / (M : ℝ) :=
    (mul_le_mul_of_nonneg_left hsq (fejerKernel_nonneg M θ)).trans hmul
  rw [le_div_iff₀ (by positivity)]
  have h2 : fejerKernel M θ * (16 * distToInt θ ^ 2) * (M : ℝ) ≤ 4 := by
    have := mul_le_mul_of_nonneg_right h1 hMpos.le
    rwa [div_mul_cancel₀ _ hMpos.ne'] at this
  linarith

theorem fejerKernel_le_order {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) : fejerKernel M θ ≤ (M : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  unfold fejerKernel
  simp only [hMne, ↓reduceIte]
  have hsum : ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ≤ (M : ℝ) := by
    calc ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖
        ≤ ∑ j ∈ Finset.range M, ‖cPhase (2 * Real.pi * (j : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range M, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => cPhase_norm_41a _
      _ = (M : ℝ) := by simp
  have hsq : ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum 2
  calc (1 / (M : ℝ)) * ‖∑ j ∈ Finset.range M, cPhase (2 * Real.pi * (j : ℝ) * θ)‖ ^ 2
      ≤ (1 / (M : ℝ)) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (M : ℝ) := by field_simp [hMpos.ne']

/-- Cesàro mean of a nontrivial character `ℓ ↦ e^{2π i ℓ α}` vanishes as `L → ∞`. -/
private theorem cesaroMean_cPhase_tendsto_zero_41a {α : ℝ} (hα : 0 < distToInt α) :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * α))
      atTop (nhds 0) := by
  let z : ℂ := cPhase (2 * Real.pi * α)
  have hz_ne1 : z ≠ 1 := by
    intro h
    have hch := four_mul_distToInt_le_norm_cPhase_sub_one_41a α
    change 4 * distToInt α ≤ ‖z - 1‖ at hch
    rw [h, sub_self, norm_zero] at hch
    linarith
  have hbd : ∀ L : ℕ,
      ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * α)‖ ≤
        (2 / ‖z - 1‖) / ((2 * L + 1 : ℕ) : ℝ) := by
    intro L
    have hsum_eq : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * α) =
        z ^ (-(L : ℤ)) * ∑ j ∈ Finset.range (2 * L + 1), z ^ j := by
      have hbi : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), cPhase (2 * Real.pi * (ℓ : ℝ) * α) =
          ∑ j ∈ Finset.range (2 * L + 1), cPhase (2 * Real.pi * (((j : ℤ) - (L : ℤ) : ℤ) : ℝ) * α) := by
        refine Finset.sum_nbij' (fun ℓ => (ℓ + (L : ℤ)).toNat) (fun j => (j : ℤ) - (L : ℤ))
          ?_ ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; omega
        · intro j hj; rw [Finset.mem_range] at hj; omega
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
          have h1 : (((ℓ + (L : ℤ)).toNat : ℤ) - (L : ℤ)) = ℓ := by omega
          rw [h1]
      rw [hbi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [z]
      rw [cPhase_zpow_41a, cPhase_pow_41a, ← cPhase_add_41a]
      congr 1; push_cast; ring
    rw [hsum_eq, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hzn : ‖z ^ (-(L : ℤ))‖ = 1 := by
      dsimp [z]; rw [cPhase_zpow_41a, cPhase_norm_41a]
    rw [hzn, one_mul]
    have hgeom : (z - 1) * ∑ j ∈ Finset.range (2 * L + 1), z ^ j = z ^ (2 * L + 1) - 1 := by
      simpa [mul_comm] using geom_sum_mul z (2 * L + 1)
    have hnorm_geom : ‖∑ j ∈ Finset.range (2 * L + 1), z ^ j‖ ≤ 2 / ‖z - 1‖ := by
      have hne0 : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz_ne1)
      rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1)), mul_comm, ← norm_mul, hgeom]
      calc ‖z ^ (2 * L + 1) - 1‖ ≤ ‖z ^ (2 * L + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, cPhase_norm_41a, one_pow, norm_one]
        _ = 2 := by norm_num
    have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.range (2 * L + 1), z ^ j‖
        ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * (2 / ‖z - 1‖) := mul_le_mul_of_nonneg_left hnorm_geom (by positivity)
      _ = (2 / ‖z - 1‖) / ((2 * L + 1 : ℕ) : ℝ) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  have h1 : Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  simpa using tendsto_const_nhds.div_atTop h1

/-- Exact uniqueness of dyadic phases among positive rational ratios `a / b`:
`distToInt (log (a / b) / log 2) = 0 ↔ ∃ k : ℤ, (a : ℝ) = (2 : ℝ) ^ k * (b : ℝ)`. -/
private theorem distToInt_log2_pos_of_ne_two_pow_41a {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : ∀ k : ℕ, a ≠ 2 ^ k * b ∧ b ≠ 2 ^ k * a) :
    0 < distToInt (Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  by_contra hle
  push Not at hle
  have h0 : distToInt (Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2) = 0 :=
    le_antisymm hle (distToInt_nonneg _)
  unfold distToInt at h0
  rw [abs_eq_zero, sub_eq_zero] at h0
  set m : ℤ := round (Real.log ((a : ℝ) / (b : ℝ)) / Real.log 2)
  have hlog_eq : Real.log ((a : ℝ) / (b : ℝ)) = (m : ℝ) * Real.log 2 := by
    rw [div_eq_iff hlog2.ne'] at h0; linarith
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log (div_pos (by exact_mod_cast ha) (by exact_mod_cast hb))] at hexp
  have hrhs : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
  rw [hrhs] at hexp
  rcases le_total 0 m with hm | hm
  · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    rw [hmk, zpow_natCast, div_eq_iff (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)] at hexp
    have hnat : a = 2 ^ k * b := by exact_mod_cast hexp
    exact (hne k).1 hnat
  · set k : ℕ := (-m).toNat
    have hmk : m = -(k : ℤ) := by omega
    rw [hmk, zpow_neg, zpow_natCast, inv_eq_one_div] at hexp
    have hmul : (b : ℝ) = (2 : ℝ) ^ k * (a : ℝ) := by
      have h1 := (div_eq_div_iff (by exact_mod_cast hb.ne') (by positivity : (2 : ℝ) ^ k ≠ 0)).mp hexp
      linarith
    have hnat : b = 2 ^ k * a := by exact_mod_cast hmul
    exact (hne k).2 hnat

/-- Elementary harmonic-tail bound: `∑_{k ∈ Ico N M} 1 / k^2 ≤ 2 / N` for `1 ≤ N`. -/
private theorem sum_inv_sq_Ico_le_41a {N M : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
  rcases le_total M N with hMN | hNM
  · rw [Finset.Ico_eq_empty_of_le hMN, Finset.sum_empty]; positivity
  · rcases eq_or_lt_of_le hNM with rfl | hlt
    · simp; positivity
    · have hsplit : Finset.Ico N M = insert N (Finset.Ico (N + 1) M) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : N ∉ Finset.Ico (N + 1) M := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have h1 : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        rw [sq]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h2 : ∑ k ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        have hle_t : ∑ k ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
            ∑ k ∈ Finset.Ico (N + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk1 : 1 ≤ k - 1 := by omega
          have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hkm : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have hrhs : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) = 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
            field_simp [hkm.ne', hkp.ne']; linarith
          rw [hrhs]
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          rw [sq]; nlinarith
        refine hle_t.trans ?_
        -- Telescope `∑_{k=N+1}^{M-1} (1/(k-1) - 1/k) = 1/N - 1/(M-1) ≤ 1/N`
        have htel : ∀ d : ℕ,
            ∑ k ∈ Finset.Ico (N + 1) (N + 1 + d), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
              1 / (N : ℝ) - 1 / ((N + d : ℕ) : ℝ) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            have hstep : Finset.Ico (N + 1) (N + 1 + (d + 1)) =
                insert (N + 1 + d) (Finset.Ico (N + 1) (N + 1 + d)) := by
              ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hstep, Finset.sum_insert (by simp), ih]
            have hsub : N + 1 + d - 1 = N + d := by omega
            have hadd : N + 1 + d = N + (d + 1) := by omega
            rw [hsub, hadd]; ring
        have hMd : M = N + 1 + (M - (N + 1)) := by omega
        rw [hMd, htel (M - (N + 1))]
        have hnn : (0 : ℝ) ≤ 1 / ((N + (M - (N + 1)) : ℕ) : ℝ) := by positivity
        linarith
      have hadd2 : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
      linarith

/-- Elementary harmonic partial-sum bound: `∑_{x ∈ Ico 1 (M+1)} 1 / x ≤ 1 + Real.log M` for `1 ≤ M`. -/
private theorem sum_inv_le_one_add_log_41a {M : ℕ} (hM : 1 ≤ M) :
    ∑ x ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (x : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have h2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
        rw [Real.log_div h1.ne' h2.ne'] at hlog
        have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [h2.ne']; ring
        linarith
      linarith [ih hm1]

private theorem fejerKernel_neg_41a (M : ℕ) (θ : ℝ) : fejerKernel M (-θ) = fejerKernel M θ := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp [fejerKernel]
  · have hM1 : 1 ≤ M := by omega
    apply Complex.ofReal_injective
    rw [fejerKernel_eq_sum hM1 (-θ), fejerKernel_eq_sum hM1 θ]
    refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j _; omega
    · intro j _; omega
    · intro j _
      congr 1
      · simp
      · congr 1; push_cast; ring

/-- Elementary log chord lower bound on `[1/2, 2]`: `|log u| ≥ (1/2) * |u - 1|`. -/
private theorem half_abs_sub_one_le_abs_log_41a {u : ℝ} (hlo : 1 / 2 ≤ u) (hhi : u ≤ 2) :
    (1 / 2 : ℝ) * |u - 1| ≤ |Real.log u| := by
  have hu : 0 < u := by linarith
  rcases le_total 1 u with hge | hle
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hge
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog_nn]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hinv
    have h1 : (u - 1) / u ≤ Real.log u := by
      have heq : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu.ne']
      linarith
    have h2 : (1 / 2 : ℝ) * (u - 1) ≤ (u - 1) / u := by
      rw [le_div_iff₀ hu]; nlinarith
    linarith
  · have hlog_np : Real.log u ≤ 0 := Real.log_nonpos hu.le hle
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hlog_np]
    have h1 := Real.log_le_sub_one_of_pos hu
    linarith

/-- Fejér-smoothed `L²` mean-value bound for odd Dirichlet polynomials on `[N, M)` with `‖c x‖ ≤ A / x`. -/
private theorem fejer_l2_odd_dirichlet_bound_41a {N M W : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hW : 1 ≤ W)
    {A : ℝ} (hA : 0 ≤ A) (c : ℕ → ℂ) (hc : ∀ x ∈ Finset.Ico N M, x % 2 = 1 → ‖c x‖ ≤ A / (x : ℝ)) :
    (1 / (W : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (W : ℝ)) *
            ‖∑ x ∈ Finset.Ico N M, if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0‖ ^ 2 ≤
      A ^ 2 *
        (2 / (N : ℝ) +
          24 * ((Nat.ceil (Real.log (M : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
            (1 + Real.log (M : ℝ)) / (W : ℝ)) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by have := Real.log_two_lt_d9; linarith
  let g : ℕ → ℂ := fun x => if x % 2 = 1 then c x else 0
  let log2 : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2
  have hdyad : ∀ (ℓ : ℤ) (x : ℕ), dyadicPhase ℓ (x : ℝ) = cPhase (2 * Real.pi * (ℓ : ℝ) * log2 x) := by
    intro ℓ x; unfold dyadicPhase dyadicFreq; dsimp [log2]; congr 1; ring
  -- Expand the Fejér-weighted `L²` norm into the double sum over `(x, y)`
  have hexpand :
      ((1 / (W : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (W : ℝ)) *
            ‖∑ x ∈ Finset.Ico N M, if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0‖ ^ 2 : ℝ) =
      (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
          g x * starRingEnd ℂ (g y) *
            (((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) : ℝ) : ℂ)).re := by
    have hnormSq : ∀ ℓ : ℤ,
        ((‖∑ x ∈ Finset.Ico N M, if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
          g x * starRingEnd ℂ (g y) * cPhase (2 * Real.pi * (ℓ : ℝ) * (log2 x - log2 y)) := by
      intro ℓ
      have hrew : ∑ x ∈ Finset.Ico N M, (if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0) =
          ∑ x ∈ Finset.Ico N M, g x * cPhase (2 * Real.pi * (ℓ : ℝ) * log2 x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [g]; split_ifs <;> simp [hdyad]
      rw [hrew, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, cPhase_conj_41a]
      have hph : cPhase (2 * Real.pi * (ℓ : ℝ) * log2 x) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * log2 y)) =
          cPhase (2 * Real.pi * (ℓ : ℝ) * (log2 x - log2 y)) := by
        rw [← cPhase_add_41a]; congr 1; ring
      calc g x * cPhase (2 * Real.pi * (ℓ : ℝ) * log2 x) *
            (starRingEnd ℂ (g y) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * log2 y)))
          = g x * starRingEnd ℂ (g y) *
            (cPhase (2 * Real.pi * (ℓ : ℝ) * log2 x) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * log2 y))) := by ring
        _ = _ := by rw [hph]
    have hC : (((1 / (W : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (W : ℝ)) *
            ‖∑ x ∈ Finset.Ico N M, if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
        g x * starRingEnd ℂ (g y) *
          (((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sum,
        Complex.ofReal_sub, Complex.ofReal_pow]
      simp_rw [← Complex.ofReal_pow, hnormSq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [fejerKernel_eq_sum hW, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      push_cast; ring
    have := congrArg Complex.re hC
    rwa [Complex.ofReal_re] at this
  -- Upper bound by taking norms inside the double sum
  have hle_double :
      (1 / (W : ℝ)) *
        ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (W : ℝ)) *
            ‖∑ x ∈ Finset.Ico N M, if x % 2 = 1 then c x * dyadicPhase ℓ (x : ℝ) else 0‖ ^ 2 ≤
      A ^ 2 * ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
        if x % 2 = 1 ∧ y % 2 = 1 then
          (1 / ((x : ℝ) * (y : ℝ))) * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y))
        else 0 := by
    rw [hexpand, Finset.mul_sum]
    have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := Complex.re_le_norm
    calc (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
            g x * starRingEnd ℂ (g y) * (((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) : ℝ) : ℂ)).re
        = ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
            (g x * starRingEnd ℂ (g y) * (((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) : ℝ) : ℂ)).re := by
          simp
      _ ≤ ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
            ‖g x * starRingEnd ℂ (g y) * (((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) : ℝ) : ℂ)‖ :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hre_le _
      _ ≤ ∑ x ∈ Finset.Ico N M, A ^ 2 * ∑ y ∈ Finset.Ico N M,
            if x % 2 = 1 ∧ y % 2 = 1 then
              (1 / ((x : ℝ) * (y : ℝ))) * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y))
            else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y hy => ?_
          by_cases hxy : x % 2 = 1 ∧ y % 2 = 1
          · simp only [hxy, and_self, ↓reduceIte, g, norm_mul, RCLike.norm_conj,
              Complex.norm_real, Real.norm_eq_abs]
            have hfk_nn : 0 ≤ (1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) :=
              mul_nonneg (by positivity) (fejerKernel_nonneg W _)
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (W : ℝ)),
              abs_of_nonneg (fejerKernel_nonneg W _)]
            have h1 := hc x hx hxy.1
            have h2 := hc y hy hxy.2
            have hprod : ‖c x‖ * ‖c y‖ ≤ A ^ 2 * (1 / ((x : ℝ) * (y : ℝ))) := by
              calc ‖c x‖ * ‖c y‖ ≤ (A / (x : ℝ)) * (A / (y : ℝ)) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = A ^ 2 * (1 / ((x : ℝ) * (y : ℝ))) := by ring
            calc ‖c x‖ * ‖c y‖ * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y))
                ≤ A ^ 2 * (1 / ((x : ℝ) * (y : ℝ))) * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y)) :=
                  mul_le_mul_of_nonneg_right hprod hfk_nn
              _ = A ^ 2 * ((1 / ((x : ℝ) * (y : ℝ))) * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y))) := by ring
          · have h0 : g x * starRingEnd ℂ (g y) = 0 := by
              dsimp [g]
              by_cases hx1 : x % 2 = 1
              · have hy1 : y % 2 ≠ 1 := fun hy1 => hxy ⟨hx1, hy1⟩
                simp [hx1, hy1]
              · simp [hx1]
            simp [hxy, h0]
  refine hle_double.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A))
  -- Split double sum into diagonal `x = y` and twice the upper triangle `x < y`
  let F : ℕ → ℕ → ℝ := fun x y =>
    if x % 2 = 1 ∧ y % 2 = 1 then
      (1 / ((x : ℝ) * (y : ℝ))) * ((1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y))
    else 0
  have hF_symm : ∀ x y : ℕ, F x y = F y x := fun x y => by
    dsimp [F]
    have hneg : fejerKernel W (log2 x - log2 y) = fejerKernel W (log2 y - log2 x) := by
      rw [← fejerKernel_neg_41a]; congr 1; ring
    by_cases h1 : x % 2 = 1 <;> by_cases h2 : y % 2 = 1 <;> simp [h1, h2, hneg, mul_comm]
  have hsplit_tri :
      ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, F x y =
        (∑ x ∈ Finset.Ico N M, F x x) +
        2 * ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0 := by
    have htri : ∀ x y : ℕ, F x y = (if x = y then F x y else 0) + (if x < y then F x y else 0) +
        (if y < x then F x y else 0) := fun x y => by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, hlt.ne, not_lt_of_gt hlt]
      · simp
      · simp [hgt, hgt.ne', not_lt_of_gt hgt]
    calc ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, F x y
        = ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M,
            ((if x = y then F x y else 0) + (if x < y then F x y else 0) + (if y < x then F x y else 0)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => htri x y
      _ = (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x = y then F x y else 0) +
          (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0) +
          (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if y < x then F x y else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ x ∈ Finset.Ico N M, F x x) +
          2 * ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0 := by
          have hdiag : (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x = y then F x y else 0) =
              ∑ x ∈ Finset.Ico N M, F x x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [Ne.symm hne]
            · intro hnot; exact False.elim (hnot hx)
          have hlo : (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if y < x then F x y else 0) =
              ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [hF_symm]
          rw [hdiag, hlo]; ring
  change ∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, F x y ≤ _
  rw [hsplit_tri]
  -- 1. Diagonal bound `≤ 2 / N`
  have hdiag_le : ∑ x ∈ Finset.Ico N M, F x x ≤ 2 / (N : ℝ) := by
    have hterm : ∀ x ∈ Finset.Ico N M, F x x ≤ 1 / ((x : ℝ) ^ 2) := fun x _ => by
      dsimp [F]
      split_ifs
      · rw [sub_self, fejerKernel_zero_phase hW, one_div_mul_cancel hWpos.ne', mul_one, sq]
      · positivity
    exact (Finset.sum_le_sum hterm).trans (sum_inv_sq_Ico_le_41a hN)
  -- 2. Off-diagonal bound for each odd `x ∈ Ico N M`
  set D : ℕ := Nat.ceil (Real.log (M : ℝ) / Real.log 2) + 1
  have hoff_x : ∀ x ∈ Finset.Ico N M,
      (∑ y ∈ Finset.Ico N M, if x < y then F x y else 0) ≤
        12 * ((D + 1 : ℕ) : ℝ) / ((x : ℝ) * (W : ℝ)) := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    by_cases hxo : x % 2 = 1
    · -- Filter to odd `y ∈ Ico N M` with `x < y` and fiber by `d = round(log₂(y/x)).toNat ∈ range (D + 1)`
      let Sx := (Finset.Ico N M).filter (fun y => x < y ∧ y % 2 = 1)
      have hrew_S : (∑ y ∈ Finset.Ico N M, if x < y then F x y else 0) =
          ∑ y ∈ Sx, F x y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [F]; by_cases h1 : x < y <;> by_cases h2 : y % 2 = 1 <;> simp [h1, h2, hxo]
      rw [hrew_S]
      let dfn : ℕ → ℕ := fun y => (round (log2 y - log2 x)).toNat
      have hmaps : ∀ y ∈ Sx, dfn y ∈ Finset.range (D + 1) := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hyI := Finset.mem_Ico.mp hy'.1
        have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
        have hdiff_nn : 0 ≤ log2 y - log2 x := by
          dsimp [log2]
          rw [← sub_div]
          exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hx_pos (by exact_mod_cast hy'.2.1.le))) hlog2.le
        have hdiff_le : log2 y - log2 x ≤ Real.log (M : ℝ) / Real.log 2 := by
          dsimp [log2]
          have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
          have hlogx : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx1
          have hlogy : Real.log (y : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log hy_pos (by exact_mod_cast hyI.2.le)
          have h1 : Real.log (y : ℝ) - Real.log (x : ℝ) ≤ Real.log (M : ℝ) := by linarith
          rw [← sub_div]
          exact div_le_div_of_nonneg_right h1 hlog2.le
        have hceil_le : Real.log (M : ℝ) / Real.log 2 ≤ (Nat.ceil (Real.log (M : ℝ) / Real.log 2) : ℝ) :=
          Nat.le_ceil _
        have hround_le : round (log2 y - log2 x) ≤ (D : ℤ) := by
          rw [round_eq]
          refine Int.floor_le_iff.mpr ?_
          have hDcast : ((D : ℤ) : ℝ) + 1 = (Nat.ceil (Real.log (M : ℝ) / Real.log 2) : ℝ) + 2 := by
            dsimp [D]; push_cast; ring
          linarith
        rw [Finset.mem_range]
        dsimp [dfn]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hslice_le : ∀ d ∈ Finset.range (D + 1),
          (∑ y ∈ Sx.filter (fun y => dfn y = d), F x y) ≤ 12 / ((x : ℝ) * (W : ℝ)) := by
        intro d _
        let Sd := Sx.filter (fun y => dfn y = d)
        let center : ℕ := 2 ^ d * x
        have hcenter_pos : (0 : ℝ) < (center : ℝ) := by
          dsimp [center]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact mul_pos (by positivity) hx_pos
        -- Every `y ∈ Sd` satisfies `y ≠ center`, `center / 2 ≤ y ≤ 2 * center`, and `F x y ≤ ...`
        have hy_props : ∀ y ∈ Sd,
            y ≠ center ∧
            (center : ℝ) / 2 ≤ (y : ℝ) ∧
            F x y ≤ (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (((y : ℤ) - (center : ℤ)).natAbs : ℝ))) ^ 2) := by
          intro y hy
          have hy1 := Finset.mem_filter.mp hy
          have hy2 := Finset.mem_filter.mp hy1.1
          have hyI := Finset.mem_Ico.mp hy2.1
          have hxy_lt : x < y := hy2.2.1
          have hyo : y % 2 = 1 := hy2.2.2
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
          have hne_c : y ≠ center := by
            dsimp [center]
            cases d with
            | zero => simp; omega
            | succ d' =>
              intro heq
              have hev : (2 ^ (d' + 1) * x) % 2 = 0 := by
                rw [pow_succ', mul_assoc]; omega
              omega
          have hdiff_nn : 0 ≤ log2 y - log2 x := by
            dsimp [log2]; rw [← sub_div]
            exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hx_pos (by exact_mod_cast hxy_lt.le))) hlog2.le
          have hround_nn : 0 ≤ round (log2 y - log2 x) := by
            rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
          have hround_eq : round (log2 y - log2 x) = (d : ℤ) := by
            have h := hy1.2; dsimp [dfn] at h; omega
          have hclose : |(log2 y - log2 x) - (d : ℝ)| ≤ 1 / 2 := by
            have := abs_sub_round (log2 y - log2 x)
            rwa [hround_eq, Int.cast_natCast] at this
          -- `log (y / center) = (log2 y - log2 x - d) * log 2`
          have hlog_u : Real.log ((y : ℝ) / (center : ℝ)) = ((log2 y - log2 x) - (d : ℝ)) * Real.log 2 := by
            dsimp [log2, center]
            rw [Real.log_div hy_pos.ne' (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul (by positivity) hx_pos.ne', Real.log_pow]
            field_simp [hlog2.ne']; ring
          have hu_abs : |Real.log ((y : ℝ) / (center : ℝ))| ≤ Real.log 2 / 2 := by
            rw [hlog_u, abs_mul, abs_of_pos hlog2]; nlinarith
          have hu_lo : 1 / 2 ≤ (y : ℝ) / (center : ℝ) := by
            have h1 : -Real.log 2 ≤ Real.log ((y : ℝ) / (center : ℝ)) := by
              have := (abs_le.mp hu_abs).1; linarith
            have hexp := Real.exp_le_exp.mpr h1
            rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
              Real.exp_log (div_pos hy_pos hcenter_pos)] at hexp
            simpa [one_div] using hexp
          have hu_hi : (y : ℝ) / (center : ℝ) ≤ 2 := by
            have h1 : Real.log ((y : ℝ) / (center : ℝ)) ≤ Real.log 2 := by
              have := (abs_le.mp hu_abs).2; linarith
            have hexp := Real.exp_le_exp.mpr h1
            rw [Real.exp_log (by norm_num : (0 : ℝ) < 2),
              Real.exp_log (div_pos hy_pos hcenter_pos)] at hexp
            exact hexp
          have hy_ge : (center : ℝ) / 2 ≤ (y : ℝ) := by
            rw [le_div_iff₀ hcenter_pos] at hu_lo; linarith
          have hdist_ge : (((y : ℤ) - (center : ℤ)).natAbs : ℝ) / (2 * (center : ℝ)) ≤
              distToInt (log2 x - log2 y) := by
            rw [show log2 x - log2 y = -(log2 y - log2 x) by ring, distToInt_neg]
            have hdt : distToInt (log2 y - log2 x) = |(log2 y - log2 x) - (d : ℝ)| := by
              unfold distToInt; rw [hround_eq, Int.cast_natCast]
            rw [hdt]
            have h1 : |Real.log ((y : ℝ) / (center : ℝ))| ≤ |(log2 y - log2 x) - (d : ℝ)| := by
              rw [hlog_u, abs_mul, abs_of_pos hlog2]
              nlinarith [abs_nonneg ((log2 y - log2 x) - (d : ℝ))]
            have h2 := half_abs_sub_one_le_abs_log_41a hu_lo hu_hi
            have h3 : (1 / 2 : ℝ) * |(y : ℝ) / (center : ℝ) - 1| =
                (((y : ℤ) - (center : ℤ)).natAbs : ℝ) / (2 * (center : ℝ)) := by
              have hsub : (y : ℝ) / (center : ℝ) - 1 = ((y : ℝ) - (center : ℝ)) / (center : ℝ) := by
                field_simp [hcenter_pos.ne']
              rw [hsub, abs_div, abs_of_pos hcenter_pos]
              have habs : |(y : ℝ) - (center : ℝ)| = (((y : ℤ) - (center : ℤ)).natAbs : ℝ) := by
                rw [Nat.cast_natAbs]; push_cast; rfl
              rw [habs]; ring
            linarith
          have hh_pos : (0 : ℝ) < (((y : ℤ) - (center : ℤ)).natAbs : ℝ) := by
            have : 0 < ((y : ℤ) - (center : ℤ)).natAbs := by omega
            exact_mod_cast this
          have hdist_pos : 0 < distToInt (log2 x - log2 y) := lt_of_lt_of_le (by positivity) hdist_ge
          have hinv_le : 1 / ((x : ℝ) * (y : ℝ)) ≤ 2 / ((center : ℝ) * (x : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hfk_le : (1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y) ≤
              min 1 (((center : ℝ) / ((W : ℝ) * (((y : ℤ) - (center : ℤ)).natAbs : ℝ))) ^ 2) := by
            refine le_min ?_ ?_
            · have := fejerKernel_le_order hW (log2 x - log2 y)
              calc (1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y)
                  ≤ (1 / (W : ℝ)) * (W : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
                _ = 1 := one_div_mul_cancel hWpos.ne'
            · have hfk := fejerKernel_le_inv_dist_sq hW hdist_pos
              have hsq_ge : ((((y : ℤ) - (center : ℤ)).natAbs : ℝ) / (2 * (center : ℝ))) ^ 2 ≤
                  distToInt (log2 x - log2 y) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdist_ge 2
              calc (1 / (W : ℝ)) * fejerKernel W (log2 x - log2 y)
                  ≤ (1 / (W : ℝ)) * (1 / (4 * (W : ℝ) * distToInt (log2 x - log2 y) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hfk (by positivity)
                _ = 1 / (4 * (W : ℝ) ^ 2 * distToInt (log2 x - log2 y) ^ 2) := by ring
                _ ≤ 1 / (4 * (W : ℝ) ^ 2 * ((((y : ℤ) - (center : ℤ)).natAbs : ℝ) / (2 * (center : ℝ))) ^ 2) :=
                    div_le_div_of_nonneg_left zero_le_one (by positivity)
                      (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
                _ = ((center : ℝ) / ((W : ℝ) * (((y : ℤ) - (center : ℤ)).natAbs : ℝ))) ^ 2 := by
                    field_simp [hWpos.ne', hcenter_pos.ne', hh_pos.ne']; ring
          refine ⟨hne_c, hy_ge, ?_⟩
          dsimp [F]; simp only [hxo, hyo, and_self, ↓reduceIte]
          exact mul_le_mul hinv_le hfk_le (mul_nonneg (by positivity) (fejerKernel_nonneg W _)) (by positivity)
        -- Split `Sd` into `Sd_hi = {y ∈ Sd | center < y}` and `Sd_lo = {y ∈ Sd | y < center}`
        let Sd_hi := Sd.filter (fun y => center < y)
        let Sd_lo := Sd.filter (fun y => y < center)
        have hsd_split : ∑ y ∈ Sd, F x y = (∑ y ∈ Sd_hi, F x y) + (∑ y ∈ Sd_lo, F x y) := by
          have hunion : Sd = Sd_hi ∪ Sd_lo := by
            ext y; simp only [Finset.mem_union, Finset.mem_filter, Sd_hi, Sd_lo]
            constructor
            · intro hy; have hne := (hy_props y hy).1; rcases lt_or_gt_of_ne hne with h | h
              · right; exact ⟨hy, h⟩
              · left; exact ⟨hy, h⟩
            · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
          have hdisj : Disjoint Sd_hi Sd_lo := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            have h1 := (Finset.mem_filter.mp hy1).2
            have h2 := (Finset.mem_filter.mp hy2).2
            omega
          rw [hunion, Finset.sum_union hdisj]
        -- Helper: any finite set `T ⊆ ℕ \ {0}` has `∑_{h ∈ T} (2/(center*x)) * min 1 (center/(W*h))^2 ≤ 6/(x*W)`
        have hsum_h_le : ∀ T : Finset ℕ, (∀ h ∈ T, 1 ≤ h) →
            (∑ h ∈ T, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) ≤ 6 / ((x : ℝ) * (W : ℝ)) := by
          intro T hT
          set H : ℕ := center / W
          let T1 := T.filter (fun h => h ≤ H)
          let T2 := T.filter (fun h => H < h)
          have hTsplit : ∑ h ∈ T, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2) =
            (∑ h ∈ T1, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) +
            (∑ h ∈ T2, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) := by
            have hu : T = T1 ∪ T2 := by
              ext h; simp only [Finset.mem_union, Finset.mem_filter, T1, T2]
              constructor
              · intro hh; by_cases hle : h ≤ H
                · left; exact ⟨hh, hle⟩
                · right; exact ⟨hh, by omega⟩
              · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
            have hd : Disjoint T1 T2 := by
              rw [Finset.disjoint_left]; intro h h1 h2
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
            rw [hu, Finset.sum_union hd]
          rw [hTsplit]
          -- Bound `T1`: `T1 ⊆ Ico 1 (H + 1)` has `card ≤ H ≤ center / W`
          have hT1_le : (∑ h ∈ T1, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) ≤ 2 / ((x : ℝ) * (W : ℝ)) := by
            have hsub : T1 ⊆ Finset.Ico 1 (H + 1) := by
              intro h hh
              have hh' := Finset.mem_filter.mp hh
              have hge := hT h hh'.1
              rw [Finset.mem_Ico]; omega
            have hcard : (T1.card : ℝ) ≤ (center : ℝ) / (W : ℝ) := by
              have hc1 : T1.card ≤ H := by
                calc T1.card ≤ (Finset.Ico 1 (H + 1)).card := Finset.card_le_card hsub
                  _ = H := by simp
              have hc2 : (H : ℝ) ≤ (center : ℝ) / (W : ℝ) := by
                rw [le_div_iff₀ hWpos]
                exact_mod_cast Nat.div_mul_le_self center W
              exact le_trans (by exact_mod_cast hc1) hc2
            calc ∑ h ∈ T1, (2 / ((center : ℝ) * (x : ℝ))) *
                    min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)
                ≤ ∑ _h ∈ T1, (2 / ((center : ℝ) * (x : ℝ))) * 1 :=
                  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
              _ = (T1.card : ℝ) * (2 / ((center : ℝ) * (x : ℝ))) := by simp
              _ ≤ ((center : ℝ) / (W : ℝ)) * (2 / ((center : ℝ) * (x : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = 2 / ((x : ℝ) * (W : ℝ)) := by field_simp [hcenter_pos.ne', hx_pos.ne', hWpos.ne']
          -- Bound `T2`: `T2 ⊆ Ico (H + 1) (T2.sup id + 1)`, sum `1/h^2 ≤ 2/(H + 1) ≤ 2*W/center`
          have hT2_le : (∑ h ∈ T2, (2 / ((center : ℝ) * (x : ℝ))) *
              min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) ≤ 4 / ((x : ℝ) * (W : ℝ)) := by
            let B : ℕ := T2.sup id + 1
            have hsub : T2 ⊆ Finset.Ico (H + 1) B := by
              intro h hh
              have hh' := Finset.mem_filter.mp hh
              have hle : h ≤ T2.sup id := Finset.le_sup (f := id) hh
              rw [Finset.mem_Ico]; dsimp [B]; omega
            have hinv2 : ∑ h ∈ T2, (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 2 / ((H + 1 : ℕ) : ℝ) :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (sum_inv_sq_Ico_le_41a (Nat.succ_pos H))
            have hH_gt : (center : ℝ) / (W : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by
              rw [div_le_iff₀ hWpos]
              have hnat : center < (H + 1) * W := by
                have := Nat.lt_div_mul_add (a := center) (b := W) (by omega)
                dsimp [H]; nlinarith
              exact_mod_cast hnat.le
            have hinvH : 2 / ((H + 1 : ℕ) : ℝ) ≤ 2 * (W : ℝ) / (center : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hcenter_pos]
              have := (div_le_iff₀ hWpos).mp hH_gt
              nlinarith
            calc ∑ h ∈ T2, (2 / ((center : ℝ) * (x : ℝ))) *
                    min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)
                ≤ ∑ h ∈ T2, (2 / ((center : ℝ) * (x : ℝ))) *
                    (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2) :=
                  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
              _ = (2 * (center : ℝ) / ((x : ℝ) * (W : ℝ) ^ 2)) * ∑ h ∈ T2, (1 : ℝ) / ((h : ℝ) ^ 2) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun h _ => ?_
                  field_simp [hcenter_pos.ne', hx_pos.ne', hWpos.ne']
              _ ≤ (2 * (center : ℝ) / ((x : ℝ) * (W : ℝ) ^ 2)) * (2 * (W : ℝ) / (center : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hinv2.trans hinvH) (by positivity)
              _ = 4 / ((x : ℝ) * (W : ℝ)) := by field_simp [hcenter_pos.ne', hx_pos.ne', hWpos.ne']; ring
          have hadd6 : 2 / ((x : ℝ) * (W : ℝ)) + 4 / ((x : ℝ) * (W : ℝ)) = 6 / ((x : ℝ) * (W : ℝ)) := by ring
          linarith
        -- Apply `hsum_h_le` to both `Sd_hi` and `Sd_lo` via injective `y ↦ |y - center|`
        have hhi_le : ∑ y ∈ Sd_hi, F x y ≤ 6 / ((x : ℝ) * (W : ℝ)) := by
          have hinj : Set.InjOn (fun y : ℕ => ((y : ℤ) - (center : ℤ)).natAbs) (Sd_hi : Set ℕ) := by
            intro y₁ hy₁ y₂ hy₂ heq
            have h1 := (Finset.mem_filter.mp hy₁).2
            have h2 := (Finset.mem_filter.mp hy₂).2
            dsimp only at heq; omega
          calc ∑ y ∈ Sd_hi, F x y
              ≤ ∑ y ∈ Sd_hi, (2 / ((center : ℝ) * (x : ℝ))) *
                  min 1 (((center : ℝ) / ((W : ℝ) * (((y : ℤ) - (center : ℤ)).natAbs : ℝ))) ^ 2) :=
                Finset.sum_le_sum fun y hy => (hy_props y (Finset.mem_filter.mp hy).1).2.2
            _ = ∑ h ∈ Sd_hi.image (fun y : ℕ => ((y : ℤ) - (center : ℤ)).natAbs),
                  (2 / ((center : ℝ) * (x : ℝ))) * min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2) :=
                (Finset.sum_image (f := fun h : ℕ =>
                  (2 / ((center : ℝ) * (x : ℝ))) * min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) hinj).symm
            _ ≤ 6 / ((x : ℝ) * (W : ℝ)) := hsum_h_le _ fun h hh => by
                rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
                have := (Finset.mem_filter.mp hy).2; omega
        have hlo_le : ∑ y ∈ Sd_lo, F x y ≤ 6 / ((x : ℝ) * (W : ℝ)) := by
          have hinj : Set.InjOn (fun y : ℕ => ((y : ℤ) - (center : ℤ)).natAbs) (Sd_lo : Set ℕ) := by
            intro y₁ hy₁ y₂ hy₂ heq
            have h1 := (Finset.mem_filter.mp hy₁).2
            have h2 := (Finset.mem_filter.mp hy₂).2
            dsimp only at heq; omega
          calc ∑ y ∈ Sd_lo, F x y
              ≤ ∑ y ∈ Sd_lo, (2 / ((center : ℝ) * (x : ℝ))) *
                  min 1 (((center : ℝ) / ((W : ℝ) * (((y : ℤ) - (center : ℤ)).natAbs : ℝ))) ^ 2) :=
                Finset.sum_le_sum fun y hy => (hy_props y (Finset.mem_filter.mp hy).1).2.2
            _ = ∑ h ∈ Sd_lo.image (fun y : ℕ => ((y : ℤ) - (center : ℤ)).natAbs),
                  (2 / ((center : ℝ) * (x : ℝ))) * min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2) :=
                (Finset.sum_image (f := fun h : ℕ =>
                  (2 / ((center : ℝ) * (x : ℝ))) * min 1 (((center : ℝ) / ((W : ℝ) * (h : ℝ))) ^ 2)) hinj).symm
            _ ≤ 6 / ((x : ℝ) * (W : ℝ)) := hsum_h_le _ fun h hh => by
                rcases Finset.mem_image.mp hh with ⟨y, hy, rfl⟩
                have := (Finset.mem_filter.mp hy).2; omega
        change ∑ y ∈ Sd, F x y ≤ 12 / ((x : ℝ) * (W : ℝ))
        have hadd12 : 6 / ((x : ℝ) * (W : ℝ)) + 6 / ((x : ℝ) * (W : ℝ)) = 12 / ((x : ℝ) * (W : ℝ)) := by ring
        linarith
      calc ∑ d ∈ Finset.range (D + 1), ∑ y ∈ Sx.filter (fun y => dfn y = d), F x y
          ≤ ∑ _d ∈ Finset.range (D + 1), (12 / ((x : ℝ) * (W : ℝ))) :=
            Finset.sum_le_sum hslice_le
        _ = ((D + 1 : ℕ) : ℝ) * (12 / ((x : ℝ) * (W : ℝ))) := by simp
        _ = 12 * ((D + 1 : ℕ) : ℝ) / ((x : ℝ) * (W : ℝ)) := by ring
    · have h0 : (∑ y ∈ Finset.Ico N M, if x < y then F x y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        dsimp [F]; simp [hxo]
      rw [h0]; positivity
  -- Sum over `x ∈ Ico N M`
  have hoff_tot :
      2 * (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0) ≤
        24 * ((D + 1 : ℕ) : ℝ) * (1 + Real.log (M : ℝ)) / (W : ℝ) := by
    have hsum_inv : ∑ x ∈ Finset.Ico N M, (1 : ℝ) / (x : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have hsub : Finset.Ico N M ⊆ Finset.Ico 1 (M + 1) := by
        intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_le_one_add_log_41a (by omega : 1 ≤ M))
    calc 2 * (∑ x ∈ Finset.Ico N M, ∑ y ∈ Finset.Ico N M, if x < y then F x y else 0)
        ≤ 2 * (∑ x ∈ Finset.Ico N M, 12 * ((D + 1 : ℕ) : ℝ) / ((x : ℝ) * (W : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hoff_x) (by norm_num)
      _ = (24 * ((D + 1 : ℕ) : ℝ) / (W : ℝ)) * ∑ x ∈ Finset.Ico N M, (1 : ℝ) / (x : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (24 * ((D + 1 : ℕ) : ℝ) / (W : ℝ)) * (1 + Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 24 * ((D + 1 : ℕ) : ℝ) * (1 + Real.log (M : ℝ)) / (W : ℝ) := by ring
  have hD1 : D + 1 = Nat.ceil (Real.log (M : ℝ) / Real.log 2) + 2 := rfl
  rw [hD1] at hoff_tot
  linarith

/-- Simultaneous Dirichlet Pigeonhole Theorem: for any `d : ℕ`, any `θ : Fin d → ℝ`, and any
`Q : ℕ` with `1 ≤ Q`, there exists `q : ℕ` with `1 ≤ q ≤ Q ^ d` such that
`distToInt ((q : ℝ) * θ i) ≤ 1 / (Q : ℝ)` for every `i : Fin d`. -/
private theorem simultaneous_dirichlet_approx_41a {d Q : ℕ} (hQ : 1 ≤ Q) (θ : Fin d → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ d ∧ ∀ i : Fin d, distToInt ((q : ℝ) * θ i) ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let box : Fin (Q ^ d + 1) → (Fin d → Fin Q) := fun m i =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((m.1 : ℝ) * θ i)), by
      have h1 : (Q : ℝ) * Int.fract ((m.1 : ℝ) * θ i) < (Q : ℝ) := by
        have hf := Int.fract_lt_one ((m.1 : ℝ) * θ i)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).mpr h1⟩
  have hcard : Fintype.card (Fin d → Fin Q) < Fintype.card (Fin (Q ^ d + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; omega
  obtain ⟨m₁, m₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  wlog hlt : m₁.1 < m₂.1 generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm heq.symm (by omega)
  refine ⟨m₂.1 - m₁.1, by omega, by omega, fun i => ?_⟩
  have hi : (box m₁ i).1 = (box m₂ i).1 := congrArg (fun f => (f i).1) heq
  dsimp [box] at hi
  set f₁ : ℝ := Int.fract ((m₁.1 : ℝ) * θ i)
  set f₂ : ℝ := Int.fract ((m₂.1 : ℝ) * θ i)
  have hfl1 : ((Nat.floor ((Q : ℝ) * f₁) : ℕ) : ℝ) ≤ (Q : ℝ) * f₁ :=
    Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
  have hlt1 : (Q : ℝ) * f₁ < ((Nat.floor ((Q : ℝ) * f₁) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hfl2 : ((Nat.floor ((Q : ℝ) * f₂) : ℕ) : ℝ) ≤ (Q : ℝ) * f₂ :=
    Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
  have hlt2 : (Q : ℝ) * f₂ < ((Nat.floor ((Q : ℝ) * f₂) : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [← hi] at hfl2 hlt2
  have habs_Q : |(Q : ℝ) * (f₂ - f₁)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have habs_f : |f₂ - f₁| ≤ 1 / (Q : ℝ) := by
    rw [abs_mul, abs_of_pos hQpos] at habs_Q
    rw [le_div_iff₀ hQpos]; linarith
  have hcast : ((m₂.1 - m₁.1 : ℕ) : ℝ) * θ i =
      (f₂ - f₁) + ((⌊(m₂.1 : ℝ) * θ i⌋ - ⌊(m₁.1 : ℝ) * θ i⌋ : ℤ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]
    have h1 : (m₁.1 : ℝ) * θ i = f₁ + (⌊(m₁.1 : ℝ) * θ i⌋ : ℝ) := by
      dsimp [f₁]; linarith [Int.self_sub_fract ((m₁.1 : ℝ) * θ i)]
    have h2 : (m₂.1 : ℝ) * θ i = f₂ + (⌊(m₂.1 : ℝ) * θ i⌋ : ℝ) := by
      dsimp [f₂]; linarith [Int.self_sub_fract ((m₂.1 : ℝ) * θ i)]
    push_cast; linarith
  rw [hcast, distToInt_add_int]
  exact (distToInt_le_abs_sub_int (f₂ - f₁) 0).trans (by simpa using habs_f)

end Helpers41A

/-! ## Section 1: Pillar 1 — Exact Geometric Boundary `B_3(ℓ)` vs. Unconditional Unboundedness of `C_3(ℓ)` and `W_ℓ` -/

section Pillar1GeometricBoundaryAndUnboundedness

/-- Exact geometric boundary `B_3(ℓ)` of the dyadic-resonance cutoff:
`(1 / 2) * log(4 / 3)` at `ℓ = 0` and `(ω_ℓ - 1) / (2 i τ_ℓ)` at `ℓ ≠ 0`. -/
noncomputable def geometricBoundary (ℓ : ℤ) : ℂ :=
  if ℓ = 0 then (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ)
  else (omegaPhase ℓ - 1) / (2 * Complex.I * (dyadicFreq ℓ : ℂ))

theorem geometricBoundary_zero :
    geometricBoundary 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
  simp [geometricBoundary]

/-- Zero-oscillation identity along the geometric dyadic cutoff `2 · 3^n`:
`ω_ℓ^n * (2 · 3^n)^{i τ_ℓ} = 1` for every `ℓ : ℤ` and `n : ℕ`. -/
theorem geometricBoundary_zero_oscillation (ℓ : ℤ) (n : ℕ) :
    (omegaPhase ℓ) ^ n * dyadicPhase ℓ (2 * (3 : ℝ) ^ n) = 1 := by
  have h2 : dyadicPhase ℓ (2 * (3 : ℝ) ^ n) = dyadicPhase ℓ ((3 : ℝ) ^ n) := by
    simpa [pow_one] using dyadic_phase_mul_two_pow_invariant ℓ 1 (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)
  rw [h2, omegaPhase_pow]
  unfold dyadicPhase
  rw [Real.log_pow, ← cPhase_add_41a]
  have h0 : -(n : ℝ) * dyadicFreq ℓ * Real.log 3 + dyadicFreq ℓ * ((n : ℝ) * Real.log 3) = 0 := by ring
  rw [h0, cPhase_zero_41a]

/-- Exact `O(1 / |τ_ℓ|)` decay of the geometric boundary `B_3(ℓ)` for every `ℓ ≠ 0`:
`‖B_3(ℓ)‖ ≤ 1 / |τ_ℓ|`. -/
theorem geometricBoundary_norm_le {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ‖geometricBoundary ℓ‖ ≤ 1 / |dyadicFreq ℓ| := by
  unfold geometricBoundary
  simp only [hℓ, ↓reduceIte, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hτ_pos : 0 < |dyadicFreq ℓ| := by
    unfold dyadicFreq
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hℓ
    exact abs_pos.mpr (div_ne_zero (mul_ne_zero (by positivity) hℓ_ne) hlog2.ne')
  have hnum : ‖omegaPhase ℓ - 1‖ ≤ 2 := by
    calc ‖omegaPhase ℓ - 1‖ ≤ ‖omegaPhase ℓ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [omegaPhase_norm, norm_one]
      _ = 2 := by norm_num
  calc ‖omegaPhase ℓ - 1‖ / (2 * |dyadicFreq ℓ|)
      ≤ 2 / (2 * |dyadicFreq ℓ|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / |dyadicFreq ℓ| := by field_simp [hτ_pos.ne']

theorem geometricBoundary_tendsto_zero :
    Tendsto (fun ℓ : ℕ => ‖geometricBoundary (ℓ : ℤ)‖) atTop (nhds 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbd : ∀ᶠ ℓ : ℕ in atTop, ‖geometricBoundary (ℓ : ℤ)‖ ≤ (Real.log 2 / (2 * Real.pi)) / (ℓ : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    refine (geometricBoundary_norm_le hne).trans_eq ?_
    unfold dyadicFreq
    have hpos : 0 < 2 * Real.pi * ((ℓ : ℤ) : ℝ) / Real.log 2 := by
      have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
      push_cast; positivity
    rw [abs_of_pos hpos]
    push_cast
    field_simp [hlog2.ne', Real.pi_pos.ne', (show (ℓ : ℝ) ≠ 0 by exact_mod_cast (show ℓ ≠ 0 by omega))]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd ?_
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Euler–Maclaurin regularized partial sum for the residue class `y ≡ r (mod 6)` at cutoff `6 N`:
`∑_{k < N} (6k + r)^{-1 + i τ_ℓ} - (1 / 6) * (6 N)^{i τ_ℓ} / (i τ_ℓ)`. -/
noncomputable def zetaResiduePartial (r : ℕ) (ℓ : ℤ) (N : ℕ) : ℂ :=
  (∑ k ∈ Finset.range N,
      ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)) -
    (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))

/-- Exact Euler–Maclaurin continuation of `∑_{y ≡ r (mod 6)} y^{-(1 - i τ_ℓ)}` for `ℓ ≠ 0`. -/
noncomputable def zetaResidueLim (r : ℕ) (ℓ : ℤ) : ℂ :=
  zetaResiduePartial r ℓ 1 +
    ∑' k : ℕ, (zetaResiduePartial r ℓ (k + 2) - zetaResiduePartial r ℓ (k + 1))

/-- Exact odd-`ρ_1` Dirichlet continuation `Z_{ρ_1}(ℓ) = Z_1(ℓ) + 2 Z_5(ℓ)` for `ℓ ≠ 0`. -/
noncomputable def zetaRho1Lim (ℓ : ℤ) : ℂ :=
  zetaResidueLim 1 ℓ + 2 * zetaResidueLim 5 ℓ

private theorem tendsto_finset_sum_41a {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons i s hi ih =>
    simp_rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

private theorem sum_Ico_six_41a {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ x ∈ Finset.Ico a (a + 6), f x =
      f a + f (a + 1) + f (a + 2) + f (a + 3) + f (a + 4) + f (a + 5) := by
  rw [show a + 6 = (a + 5) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show a + 5 = (a + 4) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show a + 4 = (a + 3) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show a + 3 = (a + 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    show a + 2 = (a + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]

private theorem card_Icc_neg_41a (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
  rw [Int.card_Icc]; omega

private theorem prime_dvd_finset_prod_41a {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | cons a s ha ih =>
    rw [Finset.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_cons_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_cons_of_mem hi, hid⟩

private theorem dyadicFreq_ne_zero_41a {ℓ : ℤ} (hℓ : ℓ ≠ 0) : dyadicFreq ℓ ≠ 0 := by
  unfold dyadicFreq
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hℓ)) hlog2.ne'

private theorem zetaResidue_step_bound_41a {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ‖zetaResiduePartial r ℓ (N + 1) - zetaResiduePartial r ℓ N‖ ≤
      (1 + |dyadicFreq ℓ|) / (4 * (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h6N_pos : (0 : ℝ) < (6 * N : ℝ) := by positivity
  have hτ_ne : dyadicFreq ℓ ≠ 0 := dyadicFreq_ne_zero_41a hℓ
  have hτc_ne : (dyadicFreq ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
  have hIτ_ne : Complex.I * (dyadicFreq ℓ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτc_ne
  have hdiff : zetaResiduePartial r ℓ (N + 1) - zetaResiduePartial r ℓ N =
      (((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N + r : ℕ) : ℝ) -
        ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) -
      ((1 / 6 : ℂ) * (dyadicPhase ℓ ((6 * (N + 1) : ℕ) : ℝ) - dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) /
          (Complex.I * (dyadicFreq ℓ : ℂ)) -
        ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) := by
    unfold zetaResiduePartial
    rw [Finset.sum_range_succ]
    ring
  rw [hdiff]
  -- Bound Part A: `‖(6N+r)^{-1+iτ} - (6N)^{-1+iτ}‖ ≤ (1 + |τ|) / (6 N^2)`
  have hA : ‖((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N + r : ℕ) : ℝ) -
        ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)‖ ≤
      (1 + |dyadicFreq ℓ|) / (6 * (N : ℝ) ^ 2) := by
    set u : ℝ := (r : ℝ) / (6 * (N : ℝ))
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ 5 / (6 * (N : ℝ)) := by
      dsimp [u]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hr5) (by positivity)
    have hfac : ((6 * N + r : ℕ) : ℝ) = ((6 * N : ℕ) : ℝ) * (1 + u) := by
      dsimp [u]; push_cast; field_simp [hNpos.ne']
    have hph : dyadicPhase ℓ ((6 * N + r : ℕ) : ℝ) =
        dyadicPhase ℓ ((6 * N : ℕ) : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + u)) := by
      unfold dyadicPhase
      rw [hfac, Real.log_mul (by positivity) (by positivity), mul_add, cPhase_add_41a]
    have hrew : ((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N + r : ℕ) : ℝ) -
          ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) =
        dyadicPhase ℓ ((6 * N : ℕ) : ℝ) *
          ((((1 / ((6 * N + r : ℕ) : ℝ) - 1 / (6 * (N : ℝ)) : ℝ) : ℂ)) +
            ((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)) := by
      rw [hph]; push_cast; ring
    rw [hrew, norm_mul, dyadicPhase_norm, one_mul]
    have h1 : ‖((1 / ((6 * N + r : ℕ) : ℝ) - 1 / (6 * (N : ℝ)) : ℝ) : ℂ)‖ ≤ 5 / (36 * (N : ℝ) ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsub : 1 / ((6 * N + r : ℕ) : ℝ) - 1 / (6 * (N : ℝ)) =
          -(r : ℝ) / (((6 * N + r : ℕ) : ℝ) * (6 * (N : ℝ))) := by
        push_cast; field_simp [hNpos.ne', (show 6 * (N : ℝ) + (r : ℝ) ≠ 0 by positivity)]; ring
      rw [hsub, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < ((6 * N + r : ℕ) : ℝ) * (6 * (N : ℝ)))]
      have hden : 36 * (N : ℝ) ^ 2 ≤ ((6 * N + r : ℕ) : ℝ) * (6 * (N : ℝ)) := by
        push_cast; nlinarith
      calc (r : ℝ) / (((6 * N + r : ℕ) : ℝ) * (6 * (N : ℝ)))
          ≤ 5 / (((6 * N + r : ℕ) : ℝ) * (6 * (N : ℝ))) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hr5) (by positivity)
        _ ≤ 5 / (36 * (N : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h2 : ‖((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖ ≤
        5 * |dyadicFreq ℓ| / (36 * (N : ℝ) ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hinv : 1 / ((6 * N + r : ℕ) : ℝ) ≤ 1 / (6 * (N : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; linarith)
      have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]
      have hch : ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖ ≤ |dyadicFreq ℓ| * (5 / (6 * (N : ℝ))) := by
        refine (norm_cPhase_sub_one_le_41a _).trans ?_
        rw [abs_mul, abs_of_nonneg hlog_nn]
        exact mul_le_mul_of_nonneg_left (hlog_le.trans hu_le) (abs_nonneg _)
      calc (1 / ((6 * N + r : ℕ) : ℝ)) * ‖cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1‖
          ≤ (1 / (6 * (N : ℝ))) * (|dyadicFreq ℓ| * (5 / (6 * (N : ℝ)))) :=
            mul_le_mul hinv hch (norm_nonneg _) (by positivity)
        _ = 5 * |dyadicFreq ℓ| / (36 * (N : ℝ) ^ 2) := by ring
    calc ‖((1 / ((6 * N + r : ℕ) : ℝ) - 1 / (6 * (N : ℝ)) : ℝ) : ℂ) +
            ((1 / ((6 * N + r : ℕ) : ℝ) : ℝ) : ℂ) * (cPhase (dyadicFreq ℓ * Real.log (1 + u)) - 1)‖
        ≤ 5 / (36 * (N : ℝ) ^ 2) + 5 * |dyadicFreq ℓ| / (36 * (N : ℝ) ^ 2) := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (1 + |dyadicFreq ℓ|) / (6 * (N : ℝ) ^ 2) := by
          have h56 : 5 / (36 * (N : ℝ) ^ 2) + 5 * |dyadicFreq ℓ| / (36 * (N : ℝ) ^ 2) =
              (5 / 6) * ((1 + |dyadicFreq ℓ|) / (6 * (N : ℝ) ^ 2)) := by ring
          rw [h56]; nlinarith [show (0 : ℝ) ≤ (1 + |dyadicFreq ℓ|) / (6 * (N : ℝ) ^ 2) by positivity]
  -- Bound Part B: `‖(1/6)((6(N+1))^{iτ} - (6N)^{iτ})/(iτ) - (6N)^{-1+iτ}‖ ≤ (1 + |τ|) / (12 N^2)`
  have hB : ‖(1 / 6 : ℂ) * (dyadicPhase ℓ ((6 * (N + 1) : ℕ) : ℝ) - dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) /
          (Complex.I * (dyadicFreq ℓ : ℂ)) -
        ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)‖ ≤
      (1 + |dyadicFreq ℓ|) / (12 * (N : ℝ) ^ 2) := by
    set u : ℝ := 1 / (N : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hfac : ((6 * (N + 1) : ℕ) : ℝ) = ((6 * N : ℕ) : ℝ) * (1 + u) := by
      dsimp [u]; push_cast; field_simp [hNpos.ne']
    have hph : dyadicPhase ℓ ((6 * (N + 1) : ℕ) : ℝ) =
        dyadicPhase ℓ ((6 * N : ℕ) : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + u)) := by
      unfold dyadicPhase
      rw [hfac, Real.log_mul (by positivity) (by positivity), mul_add, cPhase_add_41a]
    set θ : ℝ := dyadicFreq ℓ * Real.log (1 + u)
    have hrew : (1 / 6 : ℂ) * (dyadicPhase ℓ ((6 * (N + 1) : ℕ) : ℝ) - dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) /
          (Complex.I * (dyadicFreq ℓ : ℂ)) -
        ((1 / (6 * (N : ℝ)) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) =
        (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) *
          ((cPhase θ - 1 - Complex.I * (θ : ℂ)) / (Complex.I * (dyadicFreq ℓ : ℂ)) +
            ((Real.log (1 + u) - u : ℝ) : ℂ)) := by
      rw [hph]
      dsimp [θ, u]
      push_cast
      field_simp [hIτ_ne, hτc_ne, Complex.I_ne_zero, hNpos.ne']
      ring
    rw [hrew, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, dyadicPhase_norm, mul_one]
    have hlog_nn : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]
    have hB1 : ‖(cPhase θ - 1 - Complex.I * (θ : ℂ)) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤
        |dyadicFreq ℓ| / (2 * (N : ℝ) ^ 2) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hτpos : 0 < |dyadicFreq ℓ| := abs_pos.mpr hτ_ne
      calc ‖cPhase θ - 1 - Complex.I * (θ : ℂ)‖ / |dyadicFreq ℓ|
          ≤ (θ ^ 2 / 2) / |dyadicFreq ℓ| :=
            div_le_div_of_nonneg_right (norm_cPhase_sub_one_sub_I_mul_le_41a θ) hτpos.le
        _ = |dyadicFreq ℓ| * Real.log (1 + u) ^ 2 / 2 := by
            dsimp [θ]; rw [mul_pow, ← sq_abs (dyadicFreq ℓ)]
            field_simp [hτpos.ne']
        _ ≤ |dyadicFreq ℓ| * u ^ 2 / 2 := by
            have hsq : Real.log (1 + u) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
            nlinarith
        _ = |dyadicFreq ℓ| / (2 * (N : ℝ) ^ 2) := by dsimp [u]; rw [div_pow, one_pow]; ring
    have hB2 : ‖((Real.log (1 + u) - u : ℝ) : ℂ)‖ ≤ 1 / (2 * (N : ℝ) ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_log_one_add_sub_le_41a hu_nn).trans_eq ?_
      dsimp [u]; rw [div_pow, one_pow]; ring
    calc (1 / 6 : ℝ) * ‖(cPhase θ - 1 - Complex.I * (θ : ℂ)) / (Complex.I * (dyadicFreq ℓ : ℂ)) +
            ((Real.log (1 + u) - u : ℝ) : ℂ)‖
        ≤ (1 / 6 : ℝ) * (|dyadicFreq ℓ| / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hB1 hB2)) (by norm_num)
      _ = (1 + |dyadicFreq ℓ|) / (12 * (N : ℝ) ^ 2) := by ring
  have hadd : (1 + |dyadicFreq ℓ|) / (6 * (N : ℝ) ^ 2) + (1 + |dyadicFreq ℓ|) / (12 * (N : ℝ) ^ 2) =
      (1 + |dyadicFreq ℓ|) / (4 * (N : ℝ) ^ 2) := by ring
  exact (norm_sub_le _ _).trans (by linarith [hA, hB])

private theorem zetaResidue_converges_and_tail_41a {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    Tendsto (zetaResiduePartial r ℓ) atTop (nhds (zetaResidueLim r ℓ)) ∧
    ∀ {N : ℕ}, 1 ≤ N →
      ‖zetaResidueLim r ℓ - zetaResiduePartial r ℓ N‖ ≤ (1 + |dyadicFreq ℓ|) / (2 * (N : ℝ)) := by
  let d : ℕ → ℂ := fun k => zetaResiduePartial r ℓ (k + 2) - zetaResiduePartial r ℓ (k + 1)
  have hns : Summable (fun k : ℕ => ‖d k‖) := by
    have hinv2 : Summable (fun k : ℕ => ((1 + |dyadicFreq ℓ|) / 4) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
        simp only [one_div]
        exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      exact ((summable_nat_add_iff 1).mpr hp).mul_left _
    refine hinv2.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    have h := zetaResidue_step_bound_41a hr1 hr5 hℓ (show 1 ≤ k + 1 by omega)
    dsimp [d]
    refine h.trans_eq ?_; ring
  have hs : Summable d := Summable.of_norm hns
  have htel : ∀ M : ℕ, zetaResiduePartial r ℓ (M + 1) =
      zetaResiduePartial r ℓ 1 + ∑ k ∈ Finset.range M, d k := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; dsimp [d]; ring
  have htend : Tendsto (zetaResiduePartial r ℓ) atTop (nhds (zetaResidueLim r ℓ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := tendsto_const_nhds (x := zetaResiduePartial r ℓ 1) |>.add hs.hasSum.tendsto_sum_nat
    exact h1.congr fun M => (htel M).symm
  refine ⟨htend, fun {N} hN => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hshift : zetaResidueLim r ℓ - zetaResiduePartial r ℓ (m + 1) = ∑' j : ℕ, d (j + m) := by
    rw [htel m]
    unfold zetaResidueLim
    have hts : (∑ k ∈ Finset.range m, d k) + ∑' j : ℕ, d (j + m) = ∑' k : ℕ, d k :=
      hs.sum_add_tsum_nat_add m
    have hsub : (∑' k : ℕ, d k) - ∑ k ∈ Finset.range m, d k = ∑' j : ℕ, d (j + m) :=
      sub_eq_of_eq_add' hts.symm
    change zetaResiduePartial r ℓ 1 + (∑' k : ℕ, d k) -
      (zetaResiduePartial r ℓ 1 + ∑ k ∈ Finset.range m, d k) = _
    rw [add_sub_add_left_eq_sub, hsub]
  rw [hshift]
  have hns_shift : Summable (fun j : ℕ => ‖d (j + m)‖) :=
    (summable_nat_add_iff m).mpr hns
  refine (norm_tsum_le_tsum_norm hns_shift).trans ?_
  refine hns_shift.tsum_le_of_sum_range_le fun K => ?_
  have hpart : ∑ j ∈ Finset.range K, ‖d (j + m)‖ ≤
      ((1 + |dyadicFreq ℓ|) / 4) * ∑ k ∈ Finset.Ico (m + 1) (m + 1 + K), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    have hbi : ∑ k ∈ Finset.Ico (m + 1) (m + 1 + K), ((1 + |dyadicFreq ℓ|) / 4) * ((1 : ℝ) / ((k : ℝ) ^ 2)) =
        ∑ j ∈ Finset.range K, ((1 + |dyadicFreq ℓ|) / 4) * ((1 : ℝ) / (((j + (m + 1) : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_nbij' (fun k => k - (m + 1)) (fun j => j + (m + 1)) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        have : k - (m + 1) + (m + 1) = k := by omega
        rw [this]
    rw [hbi]
    refine Finset.sum_le_sum fun j _ => ?_
    have hstep := zetaResidue_step_bound_41a hr1 hr5 hℓ (show 1 ≤ j + m + 1 by omega)
    have hidx : j + m + 1 = j + (m + 1) := by omega
    have hidx2 : j + m + 2 = (j + m + 1) + 1 := by omega
    change ‖zetaResiduePartial r ℓ (j + m + 2) - zetaResiduePartial r ℓ (j + m + 1)‖ ≤ _
    rw [hidx2]
    refine hstep.trans_eq ?_
    rw [hidx]; ring
  calc ∑ j ∈ Finset.range K, ‖d (j + m)‖
      ≤ ((1 + |dyadicFreq ℓ|) / 4) * ∑ k ∈ Finset.Ico (m + 1) (m + 1 + K), (1 : ℝ) / ((k : ℝ) ^ 2) := hpart
    _ ≤ ((1 + |dyadicFreq ℓ|) / 4) * (2 / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_41a (Nat.succ_pos m)) (by positivity)
    _ = (1 + |dyadicFreq ℓ|) / (2 * ((m + 1 : ℕ) : ℝ)) := by ring

/-- General cutoff error bound for `∑_{y < Y, y % 6 = r} y^{-1 + i τ_ℓ} - (1/6) Y^{i τ_ℓ}/(i τ_ℓ)`
for any `Y ≥ 6`, `1 ≤ r ≤ 5`, `ℓ ≠ 0`. -/
private theorem zetaResidue_general_cutoff_bound_41a {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5)
    {ℓ : ℤ} (hℓ : ℓ ≠ 0) {Y : ℕ} (hY : 6 ≤ Y) :
    ‖(∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
        zetaResidueLim r ℓ‖ ≤
      10 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) := by
  set N : ℕ := Y / 6
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have h6N_le : 6 * N ≤ Y := Nat.mul_div_le Y 6
  have hY_lt : Y < 6 * (N + 1) := by dsimp [N]; omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have h6N_pos : (0 : ℝ) < ((6 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 6 * N by omega)
  have hY_le_12N : (Y : ℝ) ≤ 12 * (N : ℝ) := by
    have : Y ≤ 12 * N := by omega
    exact_mod_cast this
  have hτ_ne : dyadicFreq ℓ ≠ 0 := dyadicFreq_ne_zero_41a hℓ
  -- Compare `∑_{y < Y, y%6=r}` with `∑_{k < N} (6k+r)^{-s}`
  have hsum_cmp : ‖(∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (∑ k ∈ Finset.range N,
          ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ))‖ ≤
      2 / (Y : ℝ) := by
    have hbi : ∑ k ∈ Finset.range N,
          ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ) =
        ∑ y ∈ (Finset.range (6 * N)).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) := by
      refine Finset.sum_nbij' (fun k => 6 * k + r) (fun y => y / 6) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]; omega
      · intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy; rw [Finset.mem_range]; omega
      · intro k _; omega
      · intro y hy; rw [Finset.mem_filter] at hy; omega
      · intro _ _; rfl
    rw [hbi]
    have hsub : (Finset.range (6 * N)).filter (fun y => y % 6 = r) ⊆
        (Finset.range Y).filter (fun y => y % 6 = r) :=
      Finset.filter_subset_filter _ (Finset.range_mono h6N_le)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hsdiff_sub : (Finset.range Y).filter (fun y => y % 6 = r) \
        (Finset.range (6 * N)).filter (fun y => y % 6 = r) ⊆ {6 * N + r} := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hy
      rw [Finset.mem_singleton]; omega
    calc ‖∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r) \ (Finset.range (6 * N)).filter (fun y => y % 6 = r),
            ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖
        ≤ ∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r) \ (Finset.range (6 * N)).filter (fun y => y % 6 = r),
            ‖((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ ({6 * N + r} : Finset ℕ), ‖((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ => norm_nonneg _
      _ = 1 / ((6 * N + r : ℕ) : ℝ) := by
          rw [Finset.sum_singleton, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ 2 / (Y : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hYpos]; push_cast; linarith
  -- Compare `(1/6) (Y^{iτ} - (6N)^{iτ}) / (iτ)`
  have hbd_cmp : ‖(1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
        (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤
      2 / (Y : ℝ) := by
    have hrew : (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
          (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) =
        ((1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) *
          ((cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ))) - 1) /
            (Complex.I * (dyadicFreq ℓ : ℂ))) := by
      have hph : dyadicPhase ℓ (Y : ℝ) = dyadicPhase ℓ ((6 * N : ℕ) : ℝ) *
          cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ))) := by
        unfold dyadicPhase
        rw [Real.log_div hYpos.ne' h6N_pos.ne', ← cPhase_add_41a]
        congr 1; ring
      rw [hph]; ring
    rw [hrew, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, dyadicPhase_norm, mul_one,
      norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlog_nn : 0 ≤ Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ)) :=
      Real.log_nonneg ((one_le_div h6N_pos).mpr (by exact_mod_cast h6N_le))
    have hlog_le : Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ)) ≤ 1 / (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hYpos h6N_pos)
      have h2 : (Y : ℝ) / ((6 * N : ℕ) : ℝ) - 1 ≤ 1 / (N : ℝ) := by
        have hYle : (Y : ℝ) ≤ 6 * (N : ℝ) + 6 := by exact_mod_cast (show Y ≤ 6 * N + 6 by omega)
        rw [sub_le_iff_le_add, div_le_iff₀ h6N_pos]
        push_cast; field_simp [(show (N : ℝ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega))]; linarith
      linarith
    have hτpos : 0 < |dyadicFreq ℓ| := abs_pos.mpr hτ_ne
    have hch : ‖cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ))) - 1‖ / |dyadicFreq ℓ| ≤
        1 / (N : ℝ) := by
      refine (div_le_div_of_nonneg_right (norm_cPhase_sub_one_le_41a _) hτpos.le).trans ?_
      rw [abs_mul, abs_of_nonneg hlog_nn, mul_div_cancel_left₀ _ hτpos.ne']
      exact hlog_le
    calc (1 / 6 : ℝ) * (‖cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / ((6 * N : ℕ) : ℝ))) - 1‖ / |dyadicFreq ℓ|)
        ≤ (1 / 6 : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hch (by norm_num)
      _ ≤ 2 / (Y : ℝ) := by
          have h1 : (1 / 6 : ℝ) * (1 / (N : ℝ)) = 1 / (6 * (N : ℝ)) := by ring
          rw [h1, div_le_div_iff₀ (by positivity) hYpos]; linarith
  -- Tail `‖zetaResiduePartial r ℓ N - zetaResidueLim r ℓ‖ ≤ (1 + |τ|)/(2N) ≤ 6(1 + |τ|)/Y`
  have htail : ‖zetaResiduePartial r ℓ N - zetaResidueLim r ℓ‖ ≤ 6 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) := by
    rw [norm_sub_rev]
    refine ((zetaResidue_converges_and_tail_41a hr1 hr5 hℓ).2 hN1).trans ?_
    rw [div_le_div_iff₀ (by positivity) hYpos]
    nlinarith [abs_nonneg (dyadicFreq ℓ)]
  have hsplit :
      (∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
        zetaResidueLim r ℓ =
      ((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (∑ k ∈ Finset.range N,
          ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ))) -
      ((1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
        (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))) +
      (zetaResiduePartial r ℓ N - zetaResidueLim r ℓ) := by
    unfold zetaResiduePartial; ring
  rw [hsplit]
  have htri : ‖((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = r),
          ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (∑ k ∈ Finset.range N,
          ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ))) -
      ((1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
        (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))) +
      (zetaResiduePartial r ℓ N - zetaResidueLim r ℓ)‖ ≤
      2 / (Y : ℝ) + 2 / (Y : ℝ) + 6 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hsum_cmp hbd_cmp)) htail)
  have hcomb : 2 / (Y : ℝ) + 2 / (Y : ℝ) + 6 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) ≤
      10 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) := by
    have hrew : 2 / (Y : ℝ) + 2 / (Y : ℝ) + 6 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) =
        (10 + 6 * |dyadicFreq ℓ|) / (Y : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (dyadicFreq ℓ)]) hYpos.le
  exact htri.trans hcomb

private theorem syr_spec_41a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 := by
  have htwo : ∀ n : ℕ, 0 < n → 2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hm_pos : 0 < m := by omega
        have hsub := ih m (by omega) hm_pos
        have htv : twoVal (2 * m) = twoVal m + 1 := by
          obtain ⟨q, hq⟩ : ∃ q, 2 * m = q + 1 := ⟨2 * m - 1, by omega⟩
          rw [hq]; conv_lhs => unfold twoVal
          simp [show (q + 1) % 2 = 0 by omega, show (q + 1) / 2 = m by omega]
        rw [htv, pow_succ']
        have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
          Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
        rw [hdiv]
        exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
      · have hodd : n % 2 = 1 := by omega
        have htv0 : twoVal n = 0 := by
          cases n with
          | zero => omega
          | succ k => unfold twoVal; simp [show (k + 1) % 2 ≠ 0 by omega]
        rw [htv0]; simpa using hodd
  exact htwo (3 * x + 1) (Nat.succ_pos _)

private theorem lt_ceil_div_iff_41a {y M d : ℕ} (hd : 0 < d) :
    y < (M + d - 1) / d ↔ d * y < M := by
  constructor
  · intro h
    have h1 : (y + 1) * d ≤ M + d - 1 := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt h)
    have h2 : (y + 1) * d = d * y + d := by ring
    omega
  · intro h
    have h2 : (y + 1) * d = d * y + d := by ring
    have h1 : (y + 1) * d ≤ M + d - 1 := by omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hd).mpr h1)

/-- **Exact Factorization of `C_3(ℓ)` for `ℓ ≠ 0` (`twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1`):**
For every nonzero integer frequency `ℓ ≠ 0`,
`twistedCutoffConst ℓ = (1 - omegaPhase ℓ) * zetaRho1Lim ℓ`. -/
theorem twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    twistedCutoffConst ℓ = (1 - omegaPhase ℓ) * zetaRho1Lim ℓ := by
  have hτ_ne : dyadicFreq ℓ ≠ 0 := dyadicFreq_ne_zero_41a hℓ
  have hτc_ne : (dyadicFreq ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_ne
  have hIτ_ne : Complex.I * (dyadicFreq ℓ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hτc_ne
  -- Step 1: Partial sums up to `6 N` converge to `twistedCutoffConst ℓ`
  have hlim_lhs : Tendsto
      (fun N : ℕ =>
        ∑ x ∈ Finset.range (6 * N),
          if x % 2 = 1 then
            ((syrDensity 1 x : ℝ) : ℂ) * ((1 / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (x : ℝ) -
            ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3)
          else 0)
      atTop (nhds (twistedCutoffConst ℓ)) := by
    have h1 : Tendsto (fun N : ℕ => dyadicMellinPartial 0 ℓ (6 * N)) atTop (nhds (fullDyadicMellin 0 ℓ)) :=
      (dyadicMellinPartial_tendsto_fullDyadicMellin 0 ℓ).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hs2 : Summable (fun x : ℕ =>
        if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0) :=
      Summable.of_norm (twisted_mellin_telescoping_and_conservation_law.1 ℓ).2.1
    have h2 : Tendsto (fun N : ℕ => ∑ x ∈ Finset.range (6 * N),
        if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0)
        atTop (nhds (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0)) :=
      hs2.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    refine (h1.add h2).congr fun N => ?_
    unfold dyadicMellinPartial
    simp only [pow_zero, one_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x % 2 = 1
    · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hterm_loss : (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
          ((1 / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (x : ℝ) -
            ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3) := by
        have hfac : (x : ℝ) + 1 / 3 = (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
          field_simp [hx_pos.ne']
        have hph : dyadicPhase ℓ ((x : ℝ) + 1 / 3) =
            dyadicPhase ℓ (x : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))) := by
          unfold dyadicPhase
          rw [hfac, Real.log_mul hx_pos.ne' (by positivity), mul_add, cPhase_add_41a]
        have hrat : (1 / (x : ℝ)) * (3 * (x : ℝ) / (3 * (x : ℝ) + 1)) = 1 / ((x : ℝ) + 1 / 3) := by
          field_simp [hx_pos.ne', (show 3 * (x : ℝ) + 1 ≠ 0 by positivity)]
        rw [hph]; unfold twistedLoss
        push_cast
        have hrat_c : (1 / (x : ℂ)) * (3 * (x : ℂ) / (3 * (x : ℂ) + 1)) = 1 / ((x : ℂ) + 1 / 3) := by
          have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
          have h3xc : 3 * (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (show (3 * (x : ℝ) + 1) ≠ 0 by positivity)
          field_simp [hxc, h3xc]
        calc (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) *
              (1 - 3 * (x : ℂ) / (3 * (x : ℂ) + 1) * cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))))
            = (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) -
              ((1 / (x : ℂ)) * (3 * (x : ℂ) / (3 * (x : ℂ) + 1))) *
                (dyadicPhase ℓ (x : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))))) := by ring
          _ = _ := by rw [hrat_c]
      unfold syrRecipDiff syrDiff
      simp only [hx, ↓reduceIte, syrDensity_zero]
      rw [hterm_loss]; push_cast; ring
    · unfold syrRecipDiff; simp [hx]
  -- Step 2: Regularized `ρ_1` partial sum converges to `zetaRho1Lim ℓ`
  have hlim_rho : Tendsto
      (fun N : ℕ =>
        (∑ x ∈ Finset.range (6 * N),
            if x % 2 = 1 then ((syrDensity 1 x : ℝ) : ℂ) * ((1 / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (x : ℝ)
            else 0) -
          (1 / 2 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)))
      atTop (nhds (zetaRho1Lim ℓ)) := by
    have h1 := (zetaResidue_converges_and_tail_41a (r := 1) (by decide) (by decide) hℓ).1
    have h5 := (zetaResidue_converges_and_tail_41a (r := 5) (by decide) (by decide) hℓ).1
    refine (h1.add (h5.const_mul 2)).congr fun N => ?_
    unfold zetaResiduePartial
    have hsum_rho :
        (∑ x ∈ Finset.range (6 * N),
            if x % 2 = 1 then ((syrDensity 1 x : ℝ) : ℂ) * ((1 / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (x : ℝ)
            else 0) =
        (∑ k ∈ Finset.range N, ((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + 1 : ℕ) : ℝ)) +
        2 * (∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        have hblock : Finset.range (6 * (N + 1)) =
            Finset.range (6 * N) ∪ Finset.Ico (6 * N) (6 * N + 6) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (6 * N)) (Finset.Ico (6 * N) (6 * N + 6)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
        rw [hblock, Finset.sum_union hdisj, ih, Finset.sum_range_succ, Finset.sum_range_succ, sum_Ico_six_41a]
        have hm0 : (6 * N) % 2 ≠ 1 := by omega
        have hm1 : (6 * N + 1) % 2 = 1 := by omega
        have hm2 : (6 * N + 2) % 2 ≠ 1 := by omega
        have hm3 : (6 * N + 3) % 2 = 1 := by omega
        have hm4 : (6 * N + 4) % 2 ≠ 1 := by omega
        have hm5 : (6 * N + 5) % 2 = 1 := by omega
        have hr1 : syrDensity 1 (6 * N + 1) = 1 := by
          rw [syrDensity_one_eq]; have hmod : (6 * N + 1) % 3 = 1 := by omega
          rw [hmod]; norm_num
        have hr3 : syrDensity 1 (6 * N + 3) = 0 := by
          rw [syrDensity_one_eq]; have hmod : (6 * N + 3) % 3 = 0 := by omega
          rw [hmod]; norm_num
        have hr5 : syrDensity 1 (6 * N + 5) = 2 := by
          rw [syrDensity_one_eq]; have hmod : (6 * N + 5) % 3 = 2 := by omega
          rw [hmod]; norm_num
        simp only [hm0, hm1, hm2, hm3, hm4, hm5, hr1, hr3, hr5, ↓reduceIte]
        push_cast; ring
    rw [hsum_rho]; ring
  -- Step 3: Regularized shifted sum `∑_{x < 6N odd} (x + 1/3)^{-s} - (1/2) (6N)^{iτ}/(iτ)` converges to `ω_ℓ * zetaRho1Lim ℓ`!
  have hlim_shift : Tendsto
      (fun N : ℕ =>
        (∑ x ∈ Finset.range (6 * N),
            if x % 2 = 1 then ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3)
            else 0) -
          (1 / 2 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)))
      atTop (nhds (omegaPhase ℓ * zetaRho1Lim ℓ)) := by
    -- Bijection `3x + 1 = 2^a * y` (`a ≥ 1`, `y` odd, `(2^a * y) % 3 = 1`, `2^a * y < 18 * N`)
    -- Define the `a`-th dyadic slice (with `a = k + 1`, `k : ℕ`):
    let rOf : ℕ → ℕ := fun k => if (k + 1) % 2 = 0 then 1 else 5
    let slice : ℕ → ℕ → ℂ := fun N k =>
      let a := k + 1
      let Y := (18 * N + 2 ^ a - 1) / 2 ^ a
      ((1 / (2 : ℝ) ^ a : ℝ) : ℂ) *
        ((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
            ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
          (1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)))
    -- Exact identity for every `N ≥ 1`:
    have hslice_eq : ∀ N : ℕ, 1 ≤ N →
        (∑ x ∈ Finset.range (6 * N),
            if x % 2 = 1 then ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3)
            else 0) -
          (1 / 2 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) =
        3 * omegaPhase ℓ * ∑' k : ℕ, slice N k := by
      intro N hN
      have hgeom_half : HasSum (fun k : ℕ => ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ)) 1 := by
        have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
        have h1 : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
        rw [h1] at hg
        have hgc := Complex.hasSum_ofReal.mpr hg
        rw [Complex.ofReal_one] at hgc
        refine hgc.congr_fun fun k => ?_
        rw [one_div_pow, pow_succ']; push_cast; field_simp
      -- Only finitely many `k` have a nonempty filter (since `2^(k+1) ≥ 18*N` forces `Y ≤ 1`, and `0 % 6 = 0 ≠ rOf k`)
      let K : ℕ := 18 * N
      have hrOf_ne0 : ∀ k : ℕ, rOf k ≠ 0 := fun k => by dsimp [rOf]; split_ifs <;> decide
      have hrOf_odd : ∀ k : ℕ, rOf k % 2 = 1 := fun k => by dsimp [rOf]; split_ifs <;> decide
      have hY_empty : ∀ k : ℕ, K ≤ k →
          ((Finset.range ((18 * N + 2 ^ (k + 1) - 1) / 2 ^ (k + 1))).filter (fun y => y % 6 = rOf k)) = ∅ := by
        intro k hk
        have hgt : 18 * N < 2 ^ (k + 1) := by
          have := Nat.lt_two_pow_self (n := k + 1); dsimp [K] at hk; omega
        have hYle1 : (18 * N + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) ≤ 1 := by
          have h1 : 18 * N + 2 ^ (k + 1) - 1 < 2 * 2 ^ (k + 1) := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h1)
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hy
        have hy0 : y = 0 := by omega
        subst hy0
        simpa using (hrOf_ne0 k).symm
      -- Rewrite `∑'_k slice N k` as finite sum of `y`-sums minus `(1/6) ω⁻¹ (6N)^{iτ}/(iτ)`
      let fsum : ℕ → ℂ := fun k =>
        ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) *
          ∑ y ∈ (Finset.range ((18 * N + 2 ^ (k + 1) - 1) / 2 ^ (k + 1))).filter (fun y => y % 6 = rOf k),
            ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
      let c0 : ℂ := (1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))
      have hfsum_zero : ∀ k : ℕ, k ∉ Finset.range K → fsum k = 0 := by
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        dsimp [fsum]
        rw [hY_empty k hk, Finset.sum_empty, mul_zero]
      have hfsum_summ : Summable fsum := summable_of_ne_finset_zero hfsum_zero
      have hc0_hasSum : HasSum (fun k : ℕ => ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * c0) c0 := by
        simpa using hgeom_half.mul_right c0
      have htsum_split : (∑' k : ℕ, slice N k) = (∑ k ∈ Finset.range K, fsum k) - c0 := by
        have hrew : (fun k : ℕ => slice N k) = fun k => fsum k - ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * c0 := by
          funext k; dsimp [slice, fsum, c0]; ring
        rw [hrew, hfsum_summ.tsum_sub hc0_hasSum.summable, tsum_eq_sum hfsum_zero, hc0_hasSum.tsum_eq]
      rw [htsum_split]
      -- Exact bijection between `{x < 6N | x % 2 = 1}` and `Σ k < K, {y < Y(N, k) | y % 6 = rOf k}`
      have hbi_sum :
          (∑ x ∈ Finset.range (6 * N),
              if x % 2 = 1 then ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3)
              else 0) =
          3 * omegaPhase ℓ * ∑ k ∈ Finset.range K, fsum k := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hrhs : ∑ k ∈ Finset.range K, 3 * omegaPhase ℓ * fsum k =
            ∑ p ∈ (Finset.range K).sigma (fun k =>
                (Finset.range ((18 * N + 2 ^ (k + 1) - 1) / 2 ^ (k + 1))).filter (fun y => y % 6 = rOf k)),
              3 * omegaPhase ℓ * ((1 / (2 : ℝ) ^ (p.1 + 1) : ℝ) : ℂ) *
                (((1 / (p.2 : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (p.2 : ℝ)) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [fsum]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hrhs]
        -- Helper: `2^a % 3 = if a % 2 = 0 then 1 else 2`
        have h2pow_mod3 : ∀ a : ℕ, 2 ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
          intro a; induction a with
          | zero => simp
          | succ a ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
        refine Finset.sum_nbij'
          (fun x => ⟨syrVal x - 1, syr x⟩)
          (fun p => (2 ^ (p.1 + 1) * p.2 - 1) / 3)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          have hsp := syr_spec_41a x
          have ha1 : 1 ≤ syrVal x := by
            by_contra h0
            have ha0 : syrVal x = 0 := by omega
            have hmul := hsp.1
            rw [ha0, pow_zero, one_mul] at hmul
            omega
          have hlt18 : 2 ^ syrVal x * syr x < 18 * N := by omega
          have hka : syrVal x - 1 + 1 = syrVal x := by omega
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, ?_, ?_⟩
          · have h2lt : syrVal x < 2 ^ syrVal x := Nat.lt_two_pow_self
            have hy1 : 1 ≤ syr x := by omega
            have hle : 2 ^ syrVal x ≤ 2 ^ syrVal x * syr x := Nat.le_mul_of_pos_right _ hy1
            dsimp [K]; omega
          · dsimp only; rw [hka]
            exact (lt_ceil_div_iff_41a (by positivity)).mpr hlt18
          · dsimp only
            have hmod : (2 ^ syrVal x * syr x) % 3 = 1 := by rw [hsp.1]; omega
            rw [Nat.mul_mod, h2pow_mod3 (syrVal x)] at hmod
            dsimp [rOf]; rw [hka]
            split_ifs with hev <;> simp only [hev, ↓reduceIte] at hmod <;> omega
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp
          rcases hp with ⟨_, hy_lt, hy_mod⟩
          have hlt18 : 2 ^ (p.1 + 1) * p.2 < 18 * N :=
            (lt_ceil_div_iff_41a (by positivity)).mp hy_lt
          have hmod3 : (2 ^ (p.1 + 1) * p.2) % 3 = 1 := by
            rw [Nat.mul_mod, h2pow_mod3 (p.1 + 1)]
            dsimp [rOf] at hy_mod
            split_ifs with hev <;> simp only [hev, ↓reduceIte] at hy_mod <;> omega
          have hev2 : (2 ^ (p.1 + 1) * p.2) % 2 = 0 := by
            rw [pow_succ', mul_assoc]; omega
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          have hsp := syr_spec_41a x
          have ha1 : 1 ≤ syrVal x := by
            by_contra h0
            have ha0 : syrVal x = 0 := by omega
            have hmul := hsp.1
            rw [ha0, pow_zero, one_mul] at hmul; omega
          have hka : syrVal x - 1 + 1 = syrVal x := by omega
          dsimp only
          rw [hka, hsp.1]; omega
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hp
          rcases hp with ⟨_, _, hy_mod⟩
          have hyo : p.2 % 2 = 1 := by have := hrOf_odd p.1; omega
          have hmod3 : (2 ^ (p.1 + 1) * p.2) % 3 = 1 := by
            rw [Nat.mul_mod, h2pow_mod3 (p.1 + 1)]
            dsimp [rOf] at hy_mod
            split_ifs with hev <;> simp only [hev, ↓reduceIte] at hy_mod <;> omega
          have h3x : 3 * ((2 ^ (p.1 + 1) * p.2 - 1) / 3) + 1 = 2 ^ (p.1 + 1) * p.2 := by
            have h1 : 1 ≤ 2 ^ (p.1 + 1) := Nat.one_le_pow _ 2 (by decide)
            have h2 : 1 ≤ p.2 := by omega
            have hpos : 1 ≤ 2 ^ (p.1 + 1) * p.2 := Nat.mul_le_mul h1 h2
            omega
          -- Uniqueness of `twoVal (2^(p.1+1) * p.2) = p.1 + 1`
          have hval : ∀ m : ℕ, twoVal (2 ^ m * p.2) = m := by
            intro m; induction m with
            | zero =>
              rw [pow_zero, one_mul]
              cases hq : p.2 with
              | zero => omega
              | succ k => unfold twoVal; simp [show (k + 1) % 2 ≠ 0 by omega]
            | succ m ih =>
              rw [pow_succ', mul_assoc]
              have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ 2 (by decide)
              have h2 : 1 ≤ p.2 := by omega
              have hpos : 1 ≤ 2 ^ m * p.2 := Nat.mul_le_mul h1 h2
              obtain ⟨q, hq⟩ : ∃ q, 2 * (2 ^ m * p.2) = q + 1 := ⟨2 * (2 ^ m * p.2) - 1, by omega⟩
              rw [hq]; conv_lhs => unfold twoVal
              have hev : (q + 1) % 2 = 0 := by omega
              have hdiv : (q + 1) / 2 = 2 ^ m * p.2 := by omega
              simp [hev, hdiv, ih]
          have hsv : syrVal ((2 ^ (p.1 + 1) * p.2 - 1) / 3) = p.1 + 1 := by
            change twoVal (3 * ((2 ^ (p.1 + 1) * p.2 - 1) / 3) + 1) = p.1 + 1
            rw [h3x, hval]
          have hsy : syr ((2 ^ (p.1 + 1) * p.2 - 1) / 3) = p.2 := by
            change (3 * ((2 ^ (p.1 + 1) * p.2 - 1) / 3) + 1) /
              2 ^ twoVal (3 * ((2 ^ (p.1 + 1) * p.2 - 1) / 3) + 1) = p.2
            rw [h3x, hval, Nat.mul_div_right p.2 (by positivity)]
          exact Sigma.ext (by dsimp only; omega) (by dsimp only; rw [hsy])
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          have hsp := syr_spec_41a x
          have ha1 : 1 ≤ syrVal x := by
            by_contra h0
            have ha0 : syrVal x = 0 := by omega
            have hmul := hsp.1
            rw [ha0, pow_zero, one_mul] at hmul; omega
          have hka : syrVal x - 1 + 1 = syrVal x := by omega
          dsimp only
          rw [hka]
          have hy_pos : (0 : ℝ) < (syr x : ℝ) := by exact_mod_cast (show 0 < syr x by omega)
          have hx3_eq : (x : ℝ) + 1 / 3 = ((2 : ℝ) ^ syrVal x * (syr x : ℝ)) / 3 := by
            have hcast : (2 : ℝ) ^ syrVal x * (syr x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hsp.1
            linarith
          have hph : dyadicPhase ℓ ((x : ℝ) + 1 / 3) = omegaPhase ℓ * dyadicPhase ℓ (syr x : ℝ) := by
            rw [hx3_eq]
            have hdiv : dyadicPhase ℓ (((2 : ℝ) ^ syrVal x * (syr x : ℝ)) / 3) =
                omegaPhase ℓ * dyadicPhase ℓ ((2 : ℝ) ^ syrVal x * (syr x : ℝ)) := by
              unfold dyadicPhase omegaPhase
              rw [Real.log_div (by positivity) (by norm_num), mul_sub, ← cPhase_add_41a]
              congr 1; ring
            rw [hdiv, dyadic_phase_mul_two_pow_invariant ℓ (syrVal x) hy_pos]
          have hinv : (1 / ((x : ℝ) + 1 / 3)) = 3 * (1 / (2 : ℝ) ^ syrVal x) * (1 / (syr x : ℝ)) := by
            rw [hx3_eq]; field_simp [hy_pos.ne', (show (2 : ℝ) ^ syrVal x ≠ 0 by positivity)]
          rw [hinv, hph]; push_cast; ring
      rw [hbi_sum]
      dsimp [c0]
      have hwo : omegaPhase ℓ * (omegaPhase ℓ)⁻¹ = 1 := mul_inv_cancel₀ (omegaPhase_ne_zero ℓ)
      rw [mul_sub]
      congr 1
      have hrew_c0 : 3 * omegaPhase ℓ * ((1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) /
          (Complex.I * (dyadicFreq ℓ : ℂ))) =
          (omegaPhase ℓ * (omegaPhase ℓ)⁻¹) *
            ((1 / 2 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))) := by ring
      rw [hrew_c0, hwo, one_mul]
    -- Now apply Dominated Convergence to `∑'_k slice N k` as `N → ∞`!
    have hdom_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (k : ℕ), 1 ≤ N →
        ‖slice N k‖ ≤ C * (1 / (2 : ℝ) ^ (k + 1)) := by
      let B : ℝ := max ‖zetaResidueLim 1 ℓ‖ ‖zetaResidueLim 5 ℓ‖ + 10 * (1 + |dyadicFreq ℓ|) +
        1 / |dyadicFreq ℓ| + 2
      refine ⟨B, by dsimp [B]; positivity, fun N k hN => ?_⟩
      dsimp [slice]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      set a := k + 1
      set Y := (18 * N + 2 ^ a - 1) / 2 ^ a
      have hr1 : 1 ≤ rOf k := by dsimp [rOf]; split_ifs <;> decide
      have hr5 : rOf k ≤ 5 := by dsimp [rOf]; split_ifs <;> decide
      have hτpos : 0 < |dyadicFreq ℓ| := abs_pos.mpr hτ_ne
      by_cases hY6 : 6 ≤ Y
      · -- Rewrite `(omegaPhase ℓ)⁻¹ * dyadicPhase ℓ (6 * N) = dyadicPhase ℓ (18 * N / 2^a)`
        have hph18 : (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) =
            dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a) := by
          have h1 : dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a) = dyadicPhase ℓ (18 * (N : ℝ)) := by
            have h2 := dyadic_phase_mul_two_pow_invariant ℓ a
              (show (0 : ℝ) < (18 * (N : ℝ)) / (2 : ℝ) ^ a by positivity)
            have hmul : (2 : ℝ) ^ a * ((18 * (N : ℝ)) / (2 : ℝ) ^ a) = 18 * (N : ℝ) :=
              mul_div_cancel₀ _ (by positivity)
            rw [hmul] at h2
            exact h2.symm
          rw [h1]
          have h3 : (18 * (N : ℝ)) = 3 * ((6 * N : ℕ) : ℝ) := by push_cast; ring
          rw [h3, omegaPhase_inv]
          unfold dyadicPhase
          rw [Real.log_mul (by norm_num) (by positivity), mul_add, cPhase_add_41a]
        have hY_vs : ‖(1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
            (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤
            1 / (3 * |dyadicFreq ℓ|) := by
          have hrew : (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
              (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ)) =
              (1 / 6 : ℂ) * (dyadicPhase ℓ (Y : ℝ) - dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a)) /
                (Complex.I * (dyadicFreq ℓ : ℂ)) := by rw [hph18]; ring
          rw [hrew, norm_div, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdiff2 : ‖dyadicPhase ℓ (Y : ℝ) - dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a)‖ ≤ 2 := by
            calc _ ≤ ‖dyadicPhase ℓ (Y : ℝ)‖ + ‖dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a)‖ := norm_sub_le _ _
              _ = 2 := by rw [dyadicPhase_norm, dyadicPhase_norm]; norm_num
          calc (1 / 6 : ℝ) * ‖dyadicPhase ℓ (Y : ℝ) - dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a)‖ / |dyadicFreq ℓ|
              ≤ (1 / 6 : ℝ) * 2 / |dyadicFreq ℓ| := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff2 (by norm_num)) hτpos.le
            _ = 1 / (3 * |dyadicFreq ℓ|) := by ring
        have hgen := zetaResidue_general_cutoff_bound_41a hr1 hr5 hℓ hY6
        have hYge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
        have hgen1 : 10 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) ≤ 10 * (1 + |dyadicFreq ℓ|) :=
          div_le_self (by positivity) hYge1
        have hzeta_le : ‖zetaResidueLim (rOf k) ℓ‖ ≤ max ‖zetaResidueLim 1 ℓ‖ ‖zetaResidueLim 5 ℓ‖ := by
          dsimp [rOf]; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hsplit_s :
            (∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
                ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
              (1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) =
            ((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
                ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
              (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) - zetaResidueLim (rOf k) ℓ) +
            ((1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
              (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ))) +
            zetaResidueLim (rOf k) ℓ := by ring
        rw [hsplit_s]
        have h3le : 1 / (3 * |dyadicFreq ℓ|) ≤ 1 / |dyadicFreq ℓ| := by
          rw [div_le_div_iff₀ (by positivity) hτpos]; linarith
        refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        dsimp [B]; linarith
      · -- Small `Y < 6`: at most 1 term in filter (`y = rOf k`, norm `≤ 1`), boundary term `≤ 1 / (6 |τ|)`
        have hsum_le1 : ‖∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
            ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ ≤ 1 := by
          have hsub : (Finset.range Y).filter (fun y => y % 6 = rOf k) ⊆ {rOf k} := by
            intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy; rw [Finset.mem_singleton]; omega
          calc _ ≤ ∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
                  ‖((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ := norm_sum_le _ _
            _ ≤ ∑ y ∈ ({rOf k} : Finset ℕ), ‖((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
            _ = 1 / (rOf k : ℝ) := by
                rw [Finset.sum_singleton, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (by exact_mod_cast (show 0 < rOf k by omega)))]
            _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr1) (by positivity)
        have hbd_le : ‖(1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) /
            (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤ 1 / |dyadicFreq ℓ| := by
          rw [norm_div, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_inv,
            omegaPhase_norm, inv_one, mul_one, dyadicPhase_norm, mul_one, norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [div_le_div_iff₀ hτpos hτpos]; linarith
        have htri := (norm_sub_le _ _).trans (add_le_add hsum_le1 hbd_le)
        have hmax_nn : 0 ≤ max ‖zetaResidueLim 1 ℓ‖ ‖zetaResidueLim 5 ℓ‖ :=
          le_trans (norm_nonneg _) (le_max_left _ _)
        dsimp [B]; linarith
    rcases hdom_const with ⟨C, hC_nn, hdom⟩
    have hpt_tend : ∀ k : ℕ, Tendsto (fun N : ℕ => slice N k) atTop
        (nhds (((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ)) := by
      intro k
      set a := k + 1
      have hr1 : 1 ≤ rOf k := by dsimp [rOf]; split_ifs <;> decide
      have hr5 : rOf k ≤ 5 := by dsimp [rOf]; split_ifs <;> decide
      have hτpos : 0 < |dyadicFreq ℓ| := abs_pos.mpr hτ_ne
      dsimp [slice]
      refine Tendsto.const_mul _ ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Choose `N₀` so large that `Y ≥ 6`, `10(1+|τ|)/Y < ε/2`, and `1/(6 Y) < ε/2`
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 ^ a : ℝ) * (max 6 ((20 * (1 + |dyadicFreq ℓ|) + 2) / ε)) / 18 + 1)
      refine ⟨max 1 N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_of_max_le_left hN
      have hNge : N₀ ≤ N := le_of_max_le_right hN
      set Y : ℕ := (18 * N + 2 ^ a - 1) / 2 ^ a
      have hY_ge_real : (18 * (N : ℝ)) / (2 : ℝ) ^ a ≤ (Y : ℝ) := by
        have h1 : 18 * N ≤ Y * 2 ^ a := by
          have := Nat.lt_div_mul_add (a := 18 * N + 2 ^ a - 1) (b := 2 ^ a) (by positivity)
          dsimp [Y]; omega
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast h1
      have hY_le_real : (Y : ℝ) ≤ (18 * (N : ℝ)) / (2 : ℝ) ^ a + 1 := by
        have h1 : Y * 2 ^ a ≤ 18 * N + 2 ^ a - 1 := Nat.div_mul_le_self _ _
        have h2 : Y * 2 ^ a ≤ 18 * N + 2 ^ a := le_trans h1 (Nat.sub_le _ _)
        have h3 : (Y : ℝ) * (2 : ℝ) ^ a ≤ 18 * (N : ℝ) + (2 : ℝ) ^ a := by exact_mod_cast h2
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
        rw [← mul_le_mul_iff_left₀ hpos2, add_mul, div_mul_cancel₀ _ hpos2.ne', one_mul]
        exact h3
      have hY_big : max 6 ((20 * (1 + |dyadicFreq ℓ|) + 2) / ε) < (Y : ℝ) := by
        have hN_gt : (2 ^ a : ℝ) * (max 6 ((20 * (1 + |dyadicFreq ℓ|) + 2) / ε)) / 18 < (N : ℝ) := by
          have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
          linarith
        have h1 : max 6 ((20 * (1 + |dyadicFreq ℓ|) + 2) / ε) < (18 * (N : ℝ)) / (2 : ℝ) ^ a := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      have hY6 : 6 ≤ Y := by
        have h6lt : (6 : ℝ) < (Y : ℝ) := lt_of_le_of_lt (le_max_left _ _) hY_big
        have : (6 : ℕ) < Y := by exact_mod_cast h6lt
        omega
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hph18 : (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) =
          dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a) := by
        have h1 : dyadicPhase ℓ ((18 * N : ℝ) / (2 : ℝ) ^ a) = dyadicPhase ℓ (18 * (N : ℝ)) := by
          have h2 := dyadic_phase_mul_two_pow_invariant ℓ a
            (show (0 : ℝ) < (18 * (N : ℝ)) / (2 : ℝ) ^ a by positivity)
          have hmul : (2 : ℝ) ^ a * ((18 * (N : ℝ)) / (2 : ℝ) ^ a) = 18 * (N : ℝ) :=
            mul_div_cancel₀ _ (by positivity)
          rw [hmul] at h2
          exact h2.symm
        rw [h1]
        have h3 : (18 * (N : ℝ)) = 3 * ((6 * N : ℕ) : ℝ) := by push_cast; ring
        rw [h3, omegaPhase_inv]
        unfold dyadicPhase
        rw [Real.log_mul (by norm_num) (by positivity), mul_add, cPhase_add_41a]
      -- Bound `(1/6) (Y^{iτ} - (18N/2^a)^{iτ}) / (iτ)` by `1 / (Y - 1) ≤ 1 / (Y / 2) = 2 / Y`!
      have hbd_diff : ‖(1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
          (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤
          1 / (Y : ℝ) := by
        set X : ℝ := (18 * (N : ℝ)) / (2 : ℝ) ^ a
        have hXpos : 0 < X := by dsimp [X]; positivity
        have hXge : (Y : ℝ) - 1 ≤ X := by dsimp [X]; linarith
        have hXle : X ≤ (Y : ℝ) := hY_ge_real
        have hrew : (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
            (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ)) =
            (1 / 6 : ℂ) * dyadicPhase ℓ X *
              ((cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / X)) - 1) / (Complex.I * (dyadicFreq ℓ : ℂ))) := by
          rw [hph18]
          have hphY : dyadicPhase ℓ (Y : ℝ) = dyadicPhase ℓ X * cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / X)) := by
            unfold dyadicPhase
            rw [Real.log_div hYpos.ne' hXpos.ne', mul_sub, ← cPhase_add_41a]
            congr 1; ring
          rw [hphY]; ring
        rw [hrew, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat, dyadicPhase_norm, mul_one,
          norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlog_nn : 0 ≤ Real.log ((Y : ℝ) / X) := Real.log_nonneg ((one_le_div hXpos).mpr hXle)
        have hlog_le : Real.log ((Y : ℝ) / X) ≤ 1 / X := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hYpos hXpos)
          have h2 : (Y : ℝ) / X - 1 ≤ 1 / X := by
            rw [sub_le_iff_le_add, div_le_iff₀ hXpos]; field_simp [hXpos.ne']; linarith
          linarith
        have hch : ‖cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / X)) - 1‖ / |dyadicFreq ℓ| ≤ 1 / X := by
          refine (div_le_div_of_nonneg_right (norm_cPhase_sub_one_le_41a _) hτpos.le).trans ?_
          rw [abs_mul, abs_of_nonneg hlog_nn, mul_div_cancel_left₀ _ hτpos.ne']
          exact hlog_le
        have hXge_half : (Y : ℝ) / 6 ≤ X := by
          have : (6 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY6
          linarith
        calc (1 / 6 : ℝ) * (‖cPhase (dyadicFreq ℓ * Real.log ((Y : ℝ) / X)) - 1‖ / |dyadicFreq ℓ|)
            ≤ (1 / 6 : ℝ) * (1 / X) := mul_le_mul_of_nonneg_left hch (by norm_num)
          _ = 1 / (6 * X) := by ring
          _ ≤ 1 / (Y : ℝ) := div_le_div_of_nonneg_left zero_le_one hYpos (by linarith)
      rw [dist_eq_norm]
      have hsplit_e :
          (∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
              ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
            (1 / 6 : ℂ) * (omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
            zetaResidueLim (rOf k) ℓ =
          ((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
              ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
            (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
            zetaResidueLim (rOf k) ℓ) +
          ((1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
            (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ))) := by ring
      rw [hsplit_e]
      have hgen := zetaResidue_general_cutoff_bound_41a hr1 hr5 hℓ hY6
      have hsum_add : 10 * (1 + |dyadicFreq ℓ|) / (Y : ℝ) + 1 / (Y : ℝ) =
          (10 * (1 + |dyadicFreq ℓ|) + 1) / (Y : ℝ) := by ring
      have hle_sum :
          ‖((∑ y ∈ (Finset.range Y).filter (fun y => y % 6 = rOf k),
                ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) -
              (1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
              zetaResidueLim (rOf k) ℓ) +
            ((1 / 6 : ℂ) * dyadicPhase ℓ (Y : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) -
              (1 / 6 : ℂ) * ((omegaPhase ℓ)⁻¹ * dyadicPhase ℓ ((6 * N : ℕ) : ℝ)) / (Complex.I * (dyadicFreq ℓ : ℂ)))‖ ≤
          (10 * (1 + |dyadicFreq ℓ|) + 1) / (Y : ℝ) :=
        (norm_add_le _ _).trans (by linarith)
      refine hle_sum.trans_lt ?_
      rw [div_lt_iff₀ hYpos]
      have hY_gt : (20 * (1 + |dyadicFreq ℓ|) + 2) / ε < (Y : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hY_big
      have hmul := (div_lt_iff₀ hε).mp hY_gt
      nlinarith [abs_nonneg (dyadicFreq ℓ)]
    have hdom_summ : Summable (fun k : ℕ => C * (1 / (2 : ℝ) ^ (k + 1))) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).summable.mul_left (C / 2)
      refine hg.congr fun k => ?_
      rw [pow_succ', one_div_pow]; ring
    have hdc := tendsto_tsum_of_dominated_convergence hdom_summ hpt_tend
      (eventually_atTop.mpr ⟨1, fun N hN k => hdom N k hN⟩)
    -- Evaluate `3 * omegaPhase ℓ * ∑'_k (1 / 2^(k+1)) * zetaResidueLim (rOf k) ℓ = omegaPhase ℓ * zetaRho1Lim ℓ`
    have hsum_eval : (∑' k : ℕ, ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ) =
        (1 / 3 : ℂ) * zetaResidueLim 1 ℓ + (2 / 3 : ℂ) * zetaResidueLim 5 ℓ := by
      have hg4 : HasSum (fun j : ℕ => ((1 / (4 : ℝ) ^ j : ℝ) : ℂ)) (4 / 3 : ℂ) := by
        have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        have h43 : ((1 - (1 / 4 : ℝ))⁻¹ : ℝ) = 4 / 3 := by norm_num
        rw [h43] at h1
        have hc := Complex.hasSum_ofReal.mpr h1
        refine (hc.congr_fun fun j => ?_).trans_eq (by push_cast; rfl)
        rw [one_div_pow]
      have hev_has : HasSum (fun j : ℕ => ((1 / (2 : ℝ) ^ (2 * j + 2) : ℝ) : ℂ) * zetaResidueLim 1 ℓ)
          ((1 / 3 : ℂ) * zetaResidueLim 1 ℓ) := by
        have h1 := (hg4.mul_left (1 / 4 : ℂ)).mul_right (zetaResidueLim 1 ℓ)
        have hval : (1 / 4 : ℂ) * (4 / 3 : ℂ) * zetaResidueLim 1 ℓ = (1 / 3 : ℂ) * zetaResidueLim 1 ℓ := by ring
        rw [hval] at h1
        refine h1.congr_fun fun j => ?_
        congr 1
        have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [pow_mul]; norm_num
        have h2 : (2 : ℝ) ^ (2 * j + 2) = 4 * (2 : ℝ) ^ (2 * j) := by rw [pow_add]; norm_num; ring
        rw [h2, ← h4]; push_cast; ring
      have hodd_has : HasSum (fun j : ℕ => ((1 / (2 : ℝ) ^ (2 * j + 1) : ℝ) : ℂ) * zetaResidueLim 5 ℓ)
          ((2 / 3 : ℂ) * zetaResidueLim 5 ℓ) := by
        have h1 := (hg4.mul_left (1 / 2 : ℂ)).mul_right (zetaResidueLim 5 ℓ)
        have hval : (1 / 2 : ℂ) * (4 / 3 : ℂ) * zetaResidueLim 5 ℓ = (2 / 3 : ℂ) * zetaResidueLim 5 ℓ := by ring
        rw [hval] at h1
        refine h1.congr_fun fun j => ?_
        congr 1
        have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by rw [pow_mul]; norm_num
        have h2 : (2 : ℝ) ^ (2 * j + 1) = 2 * (2 : ℝ) ^ (2 * j) := by rw [pow_succ]; ring
        rw [h2, ← h4]; push_cast; ring
      have hpair : HasSum (fun j : ℕ =>
          ((1 / (2 : ℝ) ^ (2 * j + 1) : ℝ) : ℂ) * zetaResidueLim 5 ℓ +
          ((1 / (2 : ℝ) ^ (2 * j + 2) : ℝ) : ℂ) * zetaResidueLim 1 ℓ)
          ((1 / 3 : ℂ) * zetaResidueLim 1 ℓ + (2 / 3 : ℂ) * zetaResidueLim 5 ℓ) := by
        simpa [add_comm] using hodd_has.add hev_has
      have hsumm_all : Summable (fun k : ℕ => ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ) := by
        refine Summable.of_norm ?_
        let Mz : ℝ := max ‖zetaResidueLim 1 ℓ‖ ‖zetaResidueLim 5 ℓ‖
        have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).summable.mul_left (Mz / 2)
        refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hz : ‖zetaResidueLim (rOf k) ℓ‖ ≤ Mz := by
          dsimp [rOf, Mz]; split_ifs
          · exact le_max_left _ _
          · exact le_max_right _ _
        calc (1 / (2 : ℝ) ^ (k + 1)) * ‖zetaResidueLim (rOf k) ℓ‖
            ≤ (1 / (2 : ℝ) ^ (k + 1)) * Mz := mul_le_mul_of_nonneg_left hz (by positivity)
          _ = Mz / 2 * (1 / 2) ^ k := by rw [pow_succ', one_div_pow]; ring
      have hpart2 : ∀ J : ℕ,
          ∑ k ∈ Finset.range (2 * J), ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ =
          ∑ j ∈ Finset.range J,
            (((1 / (2 : ℝ) ^ (2 * j + 1) : ℝ) : ℂ) * zetaResidueLim 5 ℓ +
             ((1 / (2 : ℝ) ^ (2 * j + 2) : ℝ) : ℂ) * zetaResidueLim 1 ℓ) := by
        intro J; induction J with
        | zero => simp
        | succ J ih =>
          rw [show 2 * (J + 1) = (2 * J + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]
          have hr_ev : rOf (2 * J) = 5 := by dsimp [rOf]; exact ite_eq_right_iff.mpr fun h => by omega
          have hr_od : rOf (2 * J + 1) = 1 := by dsimp [rOf]; exact ite_eq_left_iff.mpr fun h => by omega
          rw [hr_ev, hr_od]; ring
      have ht1 : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range (2 * J),
          ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ)
          atTop (nhds (∑' k : ℕ, ((1 / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * zetaResidueLim (rOf k) ℓ)) :=
        hsumm_all.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
      have ht2 := hpair.tendsto_sum_nat.congr fun J => (hpart2 J).symm
      exact tendsto_nhds_unique ht1 ht2
    have hmul := hdc.const_mul (3 * omegaPhase ℓ)
    rw [hsum_eval] at hmul
    have hlim_eq : 3 * omegaPhase ℓ * ((1 / 3 : ℂ) * zetaResidueLim 1 ℓ + (2 / 3 : ℂ) * zetaResidueLim 5 ℓ) =
        omegaPhase ℓ * zetaRho1Lim ℓ := by unfold zetaRho1Lim; ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hslice_eq N hN).symm
  have hsub := hlim_rho.sub hlim_shift
  have hcongr : Tendsto (fun N : ℕ =>
      ∑ x ∈ Finset.range (6 * N),
        if x % 2 = 1 then
          ((syrDensity 1 x : ℝ) : ℂ) * ((1 / (x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (x : ℝ) -
          ((1 / ((x : ℝ) + 1 / 3) : ℝ) : ℂ) * dyadicPhase ℓ ((x : ℝ) + 1 / 3)
        else 0)
      atTop (nhds (zetaRho1Lim ℓ - omegaPhase ℓ * zetaRho1Lim ℓ)) := by
    refine hsub.congr fun N => ?_
    rw [show ∀ a b c : ℂ, (a - c) - (b - c) = a - b from fun _ _ _ => by ring, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  have heq := tendsto_nhds_unique hlim_lhs hcongr
  linear_combination heq

/-- Exact representation `fullDyadicMellin 0 ℓ = zetaResidueLim 5 ℓ - zetaResidueLim 3 ℓ` for `ℓ ≠ 0`. -/
private theorem fullDyadicMellin_zero_eq_zetaResidue_diff_41a {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    fullDyadicMellin 0 ℓ = zetaResidueLim 5 ℓ - zetaResidueLim 3 ℓ := by
  have h1 : Tendsto (fun N : ℕ => dyadicMellinPartial 0 ℓ (6 * N)) atTop (nhds (fullDyadicMellin 0 ℓ)) :=
    (dyadicMellinPartial_tendsto_fullDyadicMellin 0 ℓ).comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have h5 := (zetaResidue_converges_and_tail_41a (r := 5) (by decide) (by decide) hℓ).1
  have h3 := (zetaResidue_converges_and_tail_41a (r := 3) (by decide) (by decide) hℓ).1
  have hsub := h5.sub h3
  have hcongr : ∀ N : ℕ, dyadicMellinPartial 0 ℓ (6 * N) =
      zetaResiduePartial 5 ℓ N - zetaResiduePartial 3 ℓ N := by
    intro N
    unfold dyadicMellinPartial zetaResiduePartial
    simp only [pow_zero, one_mul, sub_sub_sub_cancel_right]
    induction N with
    | zero => simp
    | succ N ih =>
      have hblock : Finset.range (6 * (N + 1)) =
          Finset.range (6 * N) ∪ Finset.Ico (6 * N) (6 * N + 6) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (6 * N)) (Finset.Ico (6 * N) (6 * N + 6)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hblock, Finset.sum_union hdisj, ih, Finset.sum_range_succ, Finset.sum_range_succ, sum_Ico_six_41a]
      have hd0 : syrRecipDiff 0 (6 * N) = 0 := by unfold syrRecipDiff; exact ite_eq_right_iff.mpr fun h => by omega
      have hd1 : syrRecipDiff 0 (6 * N + 1) = 0 := by
        unfold syrRecipDiff; rw [ite_eq_left_iff.mpr fun h => by omega, syrDiff_zero_eq_chi3]
        unfold chi3; rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_left_iff.mpr fun h => by omega, zero_div]
      have hd2 : syrRecipDiff 0 (6 * N + 2) = 0 := by unfold syrRecipDiff; exact ite_eq_right_iff.mpr fun h => by omega
      have hd3 : syrRecipDiff 0 (6 * N + 3) = -(1 / ((6 * N + 3 : ℕ) : ℝ)) := by
        unfold syrRecipDiff; rw [ite_eq_left_iff.mpr fun h => by omega, syrDiff_zero_eq_chi3]
        unfold chi3; rw [ite_eq_left_iff.mpr fun h => by omega]; ring
      have hd4 : syrRecipDiff 0 (6 * N + 4) = 0 := by unfold syrRecipDiff; exact ite_eq_right_iff.mpr fun h => by omega
      have hd5 : syrRecipDiff 0 (6 * N + 5) = 1 / ((6 * N + 5 : ℕ) : ℝ) := by
        unfold syrRecipDiff; rw [ite_eq_left_iff.mpr fun h => by omega, syrDiff_zero_eq_chi3]
        unfold chi3; rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega]
      rw [hd0, hd1, hd2, hd3, hd4, hd5]
      push_cast; ring
  exact tendsto_nhds_unique h1 (hsub.congr fun N => (hcongr N).symm)

/-- Logarithmic upper bound on `zetaResidueLim r ℓ` and `zetaRho1Lim ℓ` for every `ℓ ≠ 0`:
`‖zetaRho1Lim ℓ‖ ≤ 33 * log (2 + |ℓ|)`. -/
theorem norm_zetaRho1Lim_le {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ‖zetaRho1Lim ℓ‖ ≤ 33 * Real.log (2 + (|ℓ| : ℝ)) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by have := Real.log_two_gt_d9; linarith
  have hlog_ge1 : 1 ≤ Real.log (2 + (|ℓ| : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (|ℓ| : ℝ) := by
      have : (1 : ℕ) ≤ ℓ.natAbs := by omega
      have hcast : (1 : ℝ) ≤ (ℓ.natAbs : ℝ) := by exact_mod_cast this
      rw [Nat.cast_natAbs] at hcast
      simpa using hcast
    have he : Real.exp 1 ≤ 2 + (|ℓ| : ℝ) := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + (|ℓ| : ℝ)) := Real.log_le_log (Real.exp_pos 1) he
  have hres_le : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ‖zetaResidueLim r ℓ‖ ≤ 11 * Real.log (2 + (|ℓ| : ℝ)) := by
    intro r hr1 hr5
    set N : ℕ := ℓ.natAbs
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hNreal : (N : ℝ) = (|ℓ| : ℝ) := by dsimp [N]; rw [Nat.cast_natAbs]; simp
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have htail := (zetaResidue_converges_and_tail_41a hr1 hr5 hℓ).2 hN1
    have hsplit : zetaResidueLim r ℓ = zetaResiduePartial r ℓ N + (zetaResidueLim r ℓ - zetaResiduePartial r ℓ N) := by
      ring
    -- Bound `‖zetaResiduePartial r ℓ N‖`
    have hpart_le : ‖zetaResiduePartial r ℓ N‖ ≤ 3 + Real.log (2 + (|ℓ| : ℝ)) := by
      unfold zetaResiduePartial
      have hsum_le : ‖∑ k ∈ Finset.range N,
          ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)‖ ≤
          2 + Real.log (2 + (|ℓ| : ℝ)) := by
        calc _ ≤ ∑ k ∈ Finset.range N, ‖((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)‖ :=
                norm_sum_le _ _
          _ = ∑ k ∈ Finset.range N, (1 : ℝ) / ((6 * k + r : ℕ) : ℝ) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (div_pos zero_lt_one (by exact_mod_cast (show 0 < 6 * k + r by omega)))]
          _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (by exact_mod_cast (show k + 1 ≤ 6 * k + r by omega))
          _ = ∑ x ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / (x : ℝ) := by
                refine Finset.sum_nbij' (fun k => k + 1) (fun x => x - 1) ?_ ?_ ?_ ?_ ?_
                · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
                · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
                · intro k _; omega
                · intro x hx; rw [Finset.mem_Ico] at hx; omega
                · intro _ _; rfl
          _ ≤ 1 + Real.log (N : ℝ) := sum_inv_le_one_add_log_41a hN1
          _ ≤ 2 + Real.log (2 + (|ℓ| : ℝ)) := by
                have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 + (|ℓ| : ℝ)) :=
                  Real.log_le_log hNpos (by rw [hNreal]; linarith)
                linarith
      have hbd_le : ‖(1 / 6 : ℂ) * dyadicPhase ℓ ((6 * N : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ ≤ 1 := by
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_ofNat, dyadicPhase_norm, mul_one,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hτ_ge1 : 1 ≤ |dyadicFreq ℓ| := by
          unfold dyadicFreq
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            abs_of_pos hlog2_pos, one_le_div hlog2_pos]
          have h1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
            have : (1 : ℕ) ≤ ℓ.natAbs := by omega
            have hcast : (1 : ℝ) ≤ (ℓ.natAbs : ℝ) := by exact_mod_cast this
            rw [Nat.cast_natAbs] at hcast; simpa using hcast
          have hpi : 3 < Real.pi := Real.pi_gt_three
          have h2 : Real.log (2 : ℝ) < 1 := by have := Real.log_two_lt_d9; linarith
          nlinarith
        rw [div_le_one (by linarith)]; linarith
      exact (norm_sub_le _ _).trans (by linarith)
    -- Bound `(1 + |τ_ℓ|) / (2 N) ≤ 7`
    have htail_le : (1 + |dyadicFreq ℓ|) / (2 * (N : ℝ)) ≤ 7 := by
      have hτ_eq : |dyadicFreq ℓ| = (2 * Real.pi / Real.log 2) * (N : ℝ) := by
        unfold dyadicFreq
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hlog2_pos]
        have habs : |(ℓ : ℝ)| = (N : ℝ) := by rw [hNreal]
        rw [habs]; ring
      rw [hτ_eq, div_le_iff₀ (by positivity)]
      have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hlog2_69 : (69 / 100 : ℝ) < Real.log (2 : ℝ) := by have := Real.log_two_gt_d9; linarith
      have hpi_315 : Real.pi < (315 / 100 : ℝ) := by have := Real.pi_lt_d2; linarith
      have hrat2 : 2 * Real.pi / Real.log 2 < 10 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith
      nlinarith
    rw [hsplit]
    have htri := (norm_add_le _ _).trans (add_le_add hpart_le (htail.trans htail_le))
    nlinarith
  unfold zetaRho1Lim
  have h1 := hres_le 1 (by omega) (by omega)
  have h5 := hres_le 5 (by omega) (by omega)
  calc ‖zetaResidueLim 1 ℓ + 2 * zetaResidueLim 5 ℓ‖
      ≤ ‖zetaResidueLim 1 ℓ‖ + ‖(2 : ℂ) * zetaResidueLim 5 ℓ‖ := norm_add_le _ _
    _ = ‖zetaResidueLim 1 ℓ‖ + 2 * ‖zetaResidueLim 5 ℓ‖ := by rw [norm_mul, Complex.norm_ofNat]
    _ ≤ 11 * Real.log (2 + (|ℓ| : ℝ)) + 2 * (11 * Real.log (2 + (|ℓ| : ℝ))) := by linarith
    _ = 33 * Real.log (2 + (|ℓ| : ℝ)) := by ring

/-- **Sharp Logarithmic Resonant Estimate on `C_3(ℓ)` (`norm_twistedCutoffConst_le`):**
For every nonzero `ℓ : ℤ`:
`‖twistedCutoffConst ℓ‖ ≤ 66 * π * distToInt (ℓ * log 3 / log 2) * log (2 + |ℓ|)`. -/
theorem norm_twistedCutoffConst_le {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    ‖twistedCutoffConst ℓ‖ ≤
      66 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * Real.log (2 + (|ℓ| : ℝ)) := by
  rw [twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 hℓ, norm_mul]
  have h1 : ‖1 - omegaPhase ℓ‖ ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) := by
    rw [norm_sub_rev]
    have hom : omegaPhase ℓ = cPhase (2 * Real.pi * (-((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
      unfold omegaPhase dyadicFreq; congr 1; ring
    rw [hom]
    exact (norm_cPhase_two_pi_sub_one_le_41a _).trans_eq (by rw [distToInt_neg])
  have h2 := norm_zetaRho1Lim_le hℓ
  have hlog_nn : 0 ≤ Real.log (2 + (|ℓ| : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (|ℓ| : ℝ) := by
      have : (1 : ℕ) ≤ ℓ.natAbs := by omega
      have hcast : (1 : ℝ) ≤ (ℓ.natAbs : ℝ) := by exact_mod_cast this
      rw [Nat.cast_natAbs] at hcast; simpa using hcast
    exact Real.log_nonneg (by linarith)
  calc ‖1 - omegaPhase ℓ‖ * ‖zetaRho1Lim ℓ‖
      ≤ (2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) * (33 * Real.log (2 + (|ℓ| : ℝ))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by positivity) (distToInt_nonneg _))
    _ = 66 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * Real.log (2 + (|ℓ| : ℝ)) := by ring

/-- Unified Cesàro-mean transfer lemma for `zetaResidueLim r ℓ * Q ℓ` (`r ∈ {1, 3, 5}`):
for any uniformly bounded `Q : ℤ → ℂ`, if the finite-head Cesàro mean
`(1 / (2L + 1)) ∑_{|ℓ| ≤ L} (∑_{k < N} (6k + r)^{-1 + i τ_ℓ}) * Q ℓ` converges to `v` for every
sufficiently large `N`, then `(1 / (2L + 1)) ∑_{|ℓ| ≤ L} (if ℓ = 0 then 0 else zetaResidueLim r ℓ) * Q ℓ → v`. -/
private theorem cesaroMean_zetaResidueLim_mul_tendsto_41a
    {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (hro : r % 2 = 1)
    {Q : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ ℓ : ℤ, ‖Q ℓ‖ ≤ B) {v : ℂ}
    (hhead : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              (∑ k ∈ Finset.range N, ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) *
                dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)) * Q ℓ)
        atTop (nhds v)) :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) * Q ℓ)
      atTop (nhds v) := by
  rcases hhead with ⟨N₀, hN₀⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `N ≥ max (max 1 N₀)` so large that `B * √(4 / (6 * N)) < ε / 4`
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (16 * (B + 1) ^ 2 / ε ^ 2)
  set N : ℕ := max (max 1 N₀) (N₁ + 1)
  have hN_ge1 : 1 ≤ N := le_trans (le_max_left 1 N₀) (le_max_left _ _)
  have hN_ge0 : N₀ ≤ N := le_trans (le_max_right 1 N₀) (le_max_left _ _)
  have hN_gt : 16 * (B + 1) ^ 2 / ε ^ 2 < (N : ℝ) := by
    have : N₁ < N := by dsimp [N]; omega
    exact lt_trans hN₁ (by exact_mod_cast this)
  -- For fixed `N`, the head converges to `v`
  have hhead_N := (Metric.tendsto_atTop.mp (hN₀ N hN_ge0)) (ε / 4) (by linarith)
  rcases hhead_N with ⟨L₁, hL₁⟩
  -- For large `L ≥ max N 2`, bound the 3 error terms (middle `L²`, boundary `1/|τ|`, far tail `1/L`)!
  -- Specifically:
  -- 1. Middle `[6N, 6 L^2)`: by `fejer_l2_odd_dirichlet_bound_41a` with `W = 2L + 1`,
  --    mean square `≤ 2 * (2 / (6N) + 24 * (⌈log(6 L^2)/log 2⌉ + 2) * (1 + log(6 L^2)) / (2L + 1))`
  --    which tends to `4 / (6N) < 1 / N` as `L → ∞`!
  -- 2. Boundary `(1/6) (6 L^2)^{iτ}/(iτ)` for `1 ≤ |ℓ| ≤ L`: average of `1 / |τ_ℓ|` is `≤ (1 + log L) / (2L + 1) → 0`!
  -- 3. Far tail `zetaResidueLim - zetaResiduePartial (L^2)`: pointwise `≤ (1 + |τ_ℓ|) / (2 L^2) ≤ 6 / L → 0`!
  -- 4. `ℓ = 0` head term: norm `≤ N * B / (2L + 1) → 0`!
  have hlog_div : Tendsto (fun L : ℕ =>
      (24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
        (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ))) / ((2 * L + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hlog_rpow : ∀ u : ℝ, 1 ≤ u → Real.log u ≤ 8 * u ^ (1 / 8 : ℝ) := by
      intro u hu
      have hup : 0 < u := by linarith
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hup (1 / 8 : ℝ))
      rw [Real.log_rpow hup] at h1
      linarith
    have hbd : ∀ᶠ L : ℕ in atTop,
        (24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
          (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ))) / ((2 * L + 1 : ℕ) : ℝ) ≤
        50000 / ((L : ℝ) ^ (1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      have h6L2_ge1 : (1 : ℝ) ≤ ((6 * L ^ 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * L ^ 2 by nlinarith)
      have hlog_le : Real.log ((6 * L ^ 2 : ℕ) : ℝ) ≤ 16 * (L : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := hlog_rpow ((6 * L ^ 2 : ℕ) : ℝ) h6L2_ge1
        have h6 : ((6 * L ^ 2 : ℕ) : ℝ) ≤ 256 * (L : ℝ) ^ 2 := by push_cast; nlinarith
        have hrp : ((6 * L ^ 2 : ℕ) : ℝ) ^ (1 / 8 : ℝ) ≤ (256 * (L : ℝ) ^ 2) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h6 (by norm_num)
        have h256 : (256 * (L : ℝ) ^ 2) ^ (1 / 8 : ℝ) = 2 * (L : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have h256_8 : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
            rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hL2_8 : ((L : ℝ) ^ 2) ^ (1 / 8 : ℝ) = (L : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_mul hLpos.le]; norm_num
          rw [h256_8, hL2_8]
        linarith
      have hLq_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hLge1 (by norm_num)
      have hlog_nn : 0 ≤ Real.log ((6 * L ^ 2 : ℕ) : ℝ) := Real.log_nonneg h6L2_ge1
      have hlog2_gt : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by have := Real.log_two_gt_d9; linarith
      have hceil : ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) ≤
          35 * (L : ℝ) ^ (1 / 4 : ℝ) := by
        have hc1 : (Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) : ℝ) ≤
            Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hdiv : Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2 ≤ 32 * (L : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        rw [Nat.cast_add, Nat.cast_ofNat]; linarith
      have h1log : 1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ) ≤ 17 * (L : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have hsq4 : (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      have hnum : 24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
          (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ)) ≤ 20000 * (L : ℝ) ^ (1 / 2 : ℝ) := by
        have hprod : ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
            (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ)) ≤ (35 * (L : ℝ) ^ (1 / 4 : ℝ)) * (17 * (L : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hceil h1log (by positivity) (by positivity)
        nlinarith
      have hsq2 : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = (L : ℝ) := by
        rw [← Real.rpow_add hLpos]; norm_num
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2L : (L : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc 24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
            (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ)) * (L : ℝ) ^ (1 / 2 : ℝ)
          ≤ (20000 * (L : ℝ) ^ (1 / 2 : ℝ)) * (L : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 20000 * (L : ℝ) := by linear_combination 20000 * hsq2
        _ ≤ 50000 * ((2 * L + 1 : ℕ) : ℝ) := by linarith
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbd ?_
    have hrp : Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hrp
  -- Pick `L₂` large enough for all 3 vanishing error bounds
  have hlog_small := (Metric.tendsto_atTop.mp hlog_div) (1 / (6 * (N : ℝ))) (by positivity)
  rcases hlog_small with ⟨L₂, hL₂⟩
  -- Also `(1 + log L) / (2L + 1) → 0`
  have hbd_van : Tendsto (fun L : ℕ => B * ((1 + Real.log (L : ℝ)) / ((2 * L + 1 : ℕ) : ℝ) +
      (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) +
      (N : ℝ) / ((2 * L + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
    have ht1 : Tendsto (fun L : ℕ => (1 + Real.log (L : ℝ)) / ((2 * L + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hbd1 : ∀ᶠ L : ℕ in atTop,
          (1 + Real.log (L : ℝ)) / ((2 * L + 1 : ℕ) : ℝ) ≤ 3 / (L : ℝ) ^ (1 / 2 : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have h1 : Real.log (L : ℝ) ≤ 2 * (L : ℝ) ^ (1 / 2 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ))
          rw [Real.log_rpow hLpos] at h; linarith
        have hge : (1 : ℝ) ≤ (L : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hLge1 (by norm_num)
        have hsq2 : (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) = (L : ℝ) := by
          rw [← Real.rpow_add hLpos]; norm_num
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2L : (L : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      refine squeeze_zero' (Eventually.of_forall fun L => by
        by_cases hL : L = 0
        · subst hL; simp
        · exact div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (L : ℝ) by exact_mod_cast (show 1 ≤ L by omega))]) (by positivity))
        hbd1 ?_
      have hrp : Tendsto (fun L : ℕ => (L : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hrp
    have ht2 : Tendsto (fun L : ℕ => (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) atTop (nhds 0) := by
      have hbd2 : ∀ᶠ L : ℕ in atTop,
          (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) ≤ 10 / (L : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have hlog2 : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by have := Real.log_two_gt_d9; linarith
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hrat : 2 * Real.pi / Real.log 2 < 16 := by rw [div_lt_iff₀ (by linarith)]; linarith
        rw [div_le_div_iff₀ (by positivity) hLpos]
        have h1 : 2 * Real.pi * (L : ℝ) / Real.log 2 = (2 * Real.pi / Real.log 2) * (L : ℝ) := by ring
        rw [h1]; nlinarith
      refine squeeze_zero' (Eventually.of_forall fun L => by
        have : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
        positivity) hbd2 ?_
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht3 : Tendsto (fun L : ℕ => (N : ℝ) / ((2 * L + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h2L : Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
      simpa using tendsto_const_nhds.div_atTop h2L
    simpa using ((ht1.add ht2).add ht3).const_mul B
  rcases (Metric.tendsto_atTop.mp hbd_van) (ε / 4) (by linarith) with ⟨L₃, hL₃⟩
  refine ⟨max (max (max L₁ L₂) L₃) (max N 2), fun L hL => ?_⟩
  have hge1 : L₁ ≤ L := by omega
  have hge2 : L₂ ≤ L := by omega
  have hge3 : L₃ ≤ L := by omega
  have hLN : N ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL_le_L2 : N ≤ L ^ 2 := le_trans hLN (Nat.le_self_pow (by decide) L)
  have h2L_pos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
  -- Head term is within `ε / 4` of `v`
  have hhead_close : ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (∑ k ∈ Finset.range N, ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) *
            dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)) * Q ℓ - v‖ < ε / 4 := by
    simpa [dist_eq_norm] using hL₁ L hge1
  -- Decompose `(if ℓ = 0 then 0 else zetaResidueLim r ℓ) - Head_N ℓ` for every `ℓ ∈ Icc (-L) L`
  let Head : ℤ → ℂ := fun ℓ =>
    ∑ k ∈ Finset.range N, ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ)
  let Mid : ℤ → ℂ := fun ℓ =>
    ∑ x ∈ Finset.Ico (6 * N) (6 * L ^ 2),
      if x % 2 = 1 then
        (if x % 6 = r then ((1 / (x : ℝ) : ℝ) : ℂ) else 0) * dyadicPhase ℓ (x : ℝ)
      else 0
  have hMid_eq : ∀ ℓ : ℤ,
      Mid ℓ = ∑ k ∈ Finset.Ico N (L ^ 2),
        ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ) := by
    intro ℓ
    dsimp [Mid]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 2 = 1) =
        ((Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 6 = r)) ∪
        ((Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 2 = 1 ∧ x % 6 ≠ r)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hxI, hxo⟩
        by_cases hxr : x % 6 = r
        · left; exact ⟨hxI, hxr⟩
        · right; exact ⟨hxI, hxo, hxr⟩
      · rintro (⟨hxI, hxr⟩ | ⟨hxI, hxo, _⟩)
        · exact ⟨hxI, by omega⟩
        · exact ⟨hxI, hxo⟩
    have hdisj : Disjoint ((Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 6 = r))
        ((Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 2 = 1 ∧ x % 6 ≠ r)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hfilt, Finset.sum_union hdisj]
    have hzero2 : ∑ x ∈ (Finset.Ico (6 * N) (6 * L ^ 2)).filter (fun x => x % 2 = 1 ∧ x % 6 ≠ r),
        (if x % 6 = r then ((1 / (x : ℝ) : ℝ) : ℂ) else 0) * dyadicPhase ℓ (x : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2.2]
    rw [hzero2, add_zero]
    refine Finset.sum_nbij' (fun x => x / 6) (fun k => 6 * k + r) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, hxm⟩
      rcases Finset.mem_Ico.mp hxI with ⟨hxlo, hxhi⟩
      rw [Finset.mem_Ico]
      refine ⟨Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith),
        Nat.div_lt_iff_lt_mul (by decide) |>.mpr (by linarith)⟩
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hklo, hkhi⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by omega⟩
    · intro x hx; rw [Finset.mem_filter] at hx; omega
    · intro k _; omega
    · intro x hx; rw [Finset.mem_filter] at hx
      have hxeq : 6 * (x / 6) + r = x := by omega
      simp [hx.2, hxeq]
  -- Pointwise norm bound on `((if ℓ = 0 then 0 else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ`
  have hpt_err : ∀ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ‖((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ‖ ≤
        B * (‖Mid ℓ‖ + (if ℓ = 0 then (N : ℝ) else
          1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2))) := by
    intro ℓ hℓ
    rw [norm_mul]
    by_cases h0 : ℓ = 0
    · subst h0
      simp only [↓reduceIte, zero_sub, norm_neg]
      have hH0 : ‖Head 0‖ ≤ (N : ℝ) := by
        dsimp [Head]
        calc _ ≤ ∑ k ∈ Finset.range N, ‖((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) * dyadicPhase 0 ((6 * k + r : ℕ) : ℝ)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
                rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos (div_pos zero_lt_one (by exact_mod_cast (show 0 < 6 * k + r by omega)))]
                exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ 6 * k + r by omega)) (by positivity)
          _ = (N : ℝ) := by simp
      have h1 : ‖Head 0‖ ≤ ‖Mid 0‖ + (N : ℝ) := by linarith [norm_nonneg (Mid 0)]
      exact mul_le_mul (h1) (hQ 0) (norm_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
    · simp only [h0, ↓reduceIte]
      have hsplit : zetaResidueLim r ℓ - Head ℓ =
          Mid ℓ - (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * L ^ 2 : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) +
          (zetaResidueLim r ℓ - zetaResiduePartial r ℓ (L ^ 2)) := by
        rw [hMid_eq ℓ]; dsimp [Head]; unfold zetaResiduePartial
        have hrange : Finset.range (L ^ 2) = Finset.range N ∪ Finset.Ico N (L ^ 2) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range N) (Finset.Ico N (L ^ 2)) := by
          rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
        rw [hrange, Finset.sum_union hdisj]; ring
      rw [hsplit]
      have hbd1 : ‖(1 / 6 : ℂ) * dyadicPhase ℓ ((6 * L ^ 2 : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ))‖ =
          1 / (6 * |dyadicFreq ℓ|) := by
        rw [norm_div, norm_mul, norm_div, norm_one, Complex.norm_ofNat, dyadicPhase_norm, mul_one,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        ring
      have htail1 : ‖zetaResidueLim r ℓ - zetaResiduePartial r ℓ (L ^ 2)‖ ≤
          (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) := by
        have h := (zetaResidue_converges_and_tail_41a hr1 hr5 h0).2 (show 1 ≤ L ^ 2 by nlinarith)
        rw [Nat.cast_pow] at h
        refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        have hℓ_le : |(ℓ : ℝ)| ≤ (L : ℝ) := by
          rw [Finset.mem_Icc] at hℓ
          rw [abs_le]
          exact ⟨by exact_mod_cast hℓ.1, by exact_mod_cast hℓ.2⟩
        have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        have hτ_le : |dyadicFreq ℓ| ≤ 2 * Real.pi * (L : ℝ) / Real.log 2 := by
          unfold dyadicFreq
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hlog2]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_le (by positivity)) hlog2.le
        linarith
      have hnorm : ‖Mid ℓ - (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * L ^ 2 : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)) +
          (zetaResidueLim r ℓ - zetaResiduePartial r ℓ (L ^ 2))‖ ≤
          ‖Mid ℓ‖ + (1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) := by
        have h1 := (norm_add_le
          (Mid ℓ - (1 / 6 : ℂ) * dyadicPhase ℓ ((6 * L ^ 2 : ℕ) : ℝ) / (Complex.I * (dyadicFreq ℓ : ℂ)))
          (zetaResidueLim r ℓ - zetaResiduePartial r ℓ (L ^ 2))).trans
          (add_le_add (norm_sub_le (Mid ℓ) _) htail1)
        rw [hbd1] at h1; linarith
      exact (mul_le_mul hnorm (hQ ℓ) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  -- Average the `‖Mid ℓ‖` term via Cauchy–Schwarz + `fejer_l2_odd_dirichlet_bound_41a` (`W = 2L + 1`)
  have hMid_avg : B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) < ε / 2 := by
    have hcs : ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 ≤
        (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2 := by
      have hcard : ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = ((2 * L + 1 : ℕ) : ℝ) := by
        rw [card_Icc_neg_41a]
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) (f := fun ℓ => ‖Mid ℓ‖)
      rw [hcard] at hsq
      rw [mul_pow, div_pow, one_pow]
      have h1 : (1 / ((2 * L + 1 : ℕ) : ℝ) ^ 2) * (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 ≤
          (1 / ((2 * L + 1 : ℕ) : ℝ) ^ 2) * (((2 * L + 1 : ℕ) : ℝ) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      refine h1.trans_eq ?_; field_simp [h2L_pos.ne']
    -- Majorize unweighted average on `Icc (-L) L` by `2 *` Fejér-weighted average on `W = 2L + 1`!
    set W : ℕ := 2 * L + 1
    have hW1 : 1 ≤ W := by dsimp [W]; omega
    have hmaj_fejer :
        (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2 ≤
        2 * ((1 / (W : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (W : ℝ)) * ‖Mid ℓ‖ ^ 2) := by
      have hsub : Finset.Icc (-(L : ℤ)) (L : ℤ) ⊆ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1) := by
        intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; dsimp [W]; omega
      have hle1 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2 ≤
          2 * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 - (|ℓ| : ℝ) / (W : ℝ)) * ‖Mid ℓ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [Finset.mem_Icc] at hℓ
        have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by
          have : |ℓ| ≤ (L : ℤ) := abs_le.mpr hℓ
          exact_mod_cast this
        have hwt : 1 / 2 ≤ 1 - (|ℓ| : ℝ) / (W : ℝ) := by
          have hW_eq : (W : ℝ) = 2 * (L : ℝ) + 1 := by dsimp [W]; push_cast; ring
          have hdiv : (|ℓ| : ℝ) / (2 * (L : ℝ) + 1) ≤ 1 / 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          rw [hW_eq]; linarith
        nlinarith [sq_nonneg ‖Mid ℓ‖]
      have hle2 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 - (|ℓ| : ℝ) / (W : ℝ)) * ‖Mid ℓ‖ ^ 2 ≤
          ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1), (1 - (|ℓ| : ℝ) / (W : ℝ)) * ‖Mid ℓ‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ => ?_
        rw [Finset.mem_Icc] at hℓ
        have habs : (|ℓ| : ℝ) ≤ (W : ℝ) := by
          have : |ℓ| ≤ (W : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          exact_mod_cast this
        have hwt : 0 ≤ 1 - (|ℓ| : ℝ) / (W : ℝ) := by
          rw [sub_nonneg, div_le_one (by exact_mod_cast (show 0 < W by omega))]; exact habs
        exact mul_nonneg hwt (sq_nonneg _)
      calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2
          = (1 / (W : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖ ^ 2 := rfl
        _ ≤ (1 / (W : ℝ)) * (2 * ∑ ℓ ∈ Finset.Icc (-(W : ℤ) + 1) ((W : ℤ) - 1), (1 - (|ℓ| : ℝ) / (W : ℝ)) * ‖Mid ℓ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left hle2 (by norm_num))) (by positivity)
        _ = _ := by ring
    have hl2 := fejer_l2_odd_dirichlet_bound_41a (N := 6 * N) (M := 6 * L ^ 2) (W := W)
      (by omega) (by nlinarith) hW1 (A := 1) zero_le_one
      (fun x => if x % 6 = r then ((1 / (x : ℝ) : ℝ) : ℂ) else 0) fun x hx _ => by
        rw [Finset.mem_Ico] at hx
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (by exact_mod_cast (show 0 < x by omega)))]
        · rw [norm_zero]; positivity
    have hlog_lt : (24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
        (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ))) / ((2 * L + 1 : ℕ) : ℝ) < 1 / (6 * (N : ℝ)) := by
      have h := hL₂ L hge2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hsq_lt : ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 < 1 / (N : ℝ) := by
      have h1 := hcs.trans (hmaj_fejer.trans (mul_le_mul_of_nonneg_left hl2 (by norm_num)))
      rw [one_pow, one_mul] at h1
      have h6N : (2 / ((6 * N : ℕ) : ℝ) : ℝ) = 1 / (3 * (N : ℝ)) := by push_cast; ring
      rw [h6N] at h1
      have hsumN : 2 * (1 / (3 * (N : ℝ)) + 1 / (6 * (N : ℝ))) = 1 / (N : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        field_simp [hNne]; ring
      change ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 ≤
        2 * (1 / (3 * (N : ℝ)) +
          24 * ((Nat.ceil (Real.log ((6 * L ^ 2 : ℕ) : ℝ) / Real.log 2) + 2 : ℕ) : ℝ) *
            (1 + Real.log ((6 * L ^ 2 : ℕ) : ℝ)) / ((2 * L + 1 : ℕ) : ℝ)) at h1
      linarith
    have hBsq : (B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖)) ^ 2 <
        (ε / 2) ^ 2 := by
      rw [mul_pow]
      have h1 : B ^ 2 * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 ≤
          (B + 1) ^ 2 * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h2 : (B + 1) ^ 2 * (1 / (N : ℝ)) < (ε / 2) ^ 2 := by
        have hN_mul : 16 * (B + 1) ^ 2 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN_gt
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        rw [mul_one_div, div_lt_iff₀ hNpos]; nlinarith
      have h3 : (B + 1) ^ 2 * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) ^ 2 <
          (B + 1) ^ 2 * (1 / (N : ℝ)) :=
        mul_lt_mul_of_pos_left hsq_lt (by positivity)
      linarith
    have hnn : 0 ≤ B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) :=
      mul_nonneg hB (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    nlinarith
  -- Average the remaining error terms (bounded by `ε / 4` via `hL₃`)
  have hrem_avg :
      B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        if ℓ = 0 then (N : ℝ) else
          1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) < ε / 4 := by
    have hsum_inv_tau :
        (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if ℓ = 0 then (0 : ℝ) else 1 / (6 * |dyadicFreq ℓ|)) ≤
        1 + Real.log (L : ℝ) := by
      have hsplit0 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℝ) else 1 / (6 * |dyadicFreq ℓ|)) =
          2 * ∑ k ∈ Finset.Ico 1 (L + 1), 1 / (6 * |dyadicFreq (k : ℤ)|) := by
        have hpos_part : Finset.Icc (-(L : ℤ)) (L : ℤ) =
            insert (0 : ℤ) ((Finset.Icc (1 : ℤ) (L : ℤ)) ∪ (Finset.Icc (-(L : ℤ)) (-1 : ℤ))) := by
          ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
        have hnot0 : (0 : ℤ) ∉ (Finset.Icc (1 : ℤ) (L : ℤ)) ∪ (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
          simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc (1 : ℤ) (L : ℤ)) (Finset.Icc (-(L : ℤ)) (-1 : ℤ)) := by
          rw [Finset.disjoint_left]; intro ℓ h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [hpos_part, Finset.sum_insert hnot0, ite_eq_left_iff.mpr fun h => absurd rfl h, zero_add,
          Finset.sum_union hdisj]
        have hneg_eq : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ),
              (if ℓ = 0 then (0 : ℝ) else 1 / (6 * |dyadicFreq ℓ|)) =
            ∑ ℓ ∈ Finset.Icc (1 : ℤ) (L : ℤ),
              (if ℓ = 0 then (0 : ℝ) else 1 / (6 * |dyadicFreq ℓ|)) := by
          refine Finset.sum_nbij' (fun ℓ => -ℓ) (fun ℓ => -ℓ) ?_ ?_ ?_ ?_ ?_
          · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; omega
          · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; omega
          · intro ℓ _; omega
          · intro ℓ _; omega
          · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
            rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega]
            have hτ : |dyadicFreq (-ℓ)| = |dyadicFreq ℓ| := by
              unfold dyadicFreq; push_cast; rw [mul_neg, neg_div, abs_neg]
            rw [hτ]
        rw [hneg_eq, ← two_mul]
        congr 1
        refine Finset.sum_nbij' (fun ℓ => ℓ.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_Ico]; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; omega
        · intro k _; omega
        · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
          have h1 : (ℓ.toNat : ℤ) = ℓ := by omega
          rw [ite_eq_right_iff.mpr fun h => by omega, h1]
      rw [hsplit0]
      have hterm : ∀ k ∈ Finset.Ico 1 (L + 1), 2 * (1 / (6 * |dyadicFreq (k : ℤ)|)) ≤ 1 / (k : ℝ) := by
        intro k hk; rw [Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hτ_ge : (k : ℝ) ≤ |dyadicFreq (k : ℤ)| := by
          unfold dyadicFreq
          have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
          have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by have := Real.log_two_lt_d9; linarith
          have hpi : 3 < Real.pi := Real.pi_gt_three
          rw [abs_of_pos (by push_cast; positivity), le_div_iff₀ hlog2]
          push_cast; nlinarith
        have h1 : 2 * (1 / (6 * |dyadicFreq (k : ℤ)|)) = 1 / (3 * |dyadicFreq (k : ℤ)|) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans (sum_inv_le_one_add_log_41a (by omega : 1 ≤ L))
    have hsum_le :
        (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (if ℓ = 0 then (N : ℝ) else
            1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) ≤
        (1 + Real.log (L : ℝ)) / ((2 * L + 1 : ℕ) : ℝ) +
          (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) +
          (N : ℝ) / ((2 * L + 1 : ℕ) : ℝ) := by
      have hsplit_s :
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (if ℓ = 0 then (N : ℝ) else
              1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) ≤
          (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if ℓ = 0 then (0 : ℝ) else 1 / (6 * |dyadicFreq ℓ|)) +
          (∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) +
          (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if ℓ = 0 then (N : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hpos_t : 0 ≤ (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) := by
          have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num); positivity
        split_ifs <;> linarith
      have hcard : ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = ((2 * L + 1 : ℕ) : ℝ) := by
        rw [card_Icc_neg_41a]
      have hconst_s : ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) =
          ((2 * L + 1 : ℕ) : ℝ) * ((1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hzero_s : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (N : ℝ) else 0) = (N : ℝ) := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp
        · intro ℓ _ hne; simp [hne]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_Icc]; omega
      rw [hconst_s, hzero_s] at hsplit_s
      calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * _
          ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ((1 + Real.log (L : ℝ)) +
              ((2 * L + 1 : ℕ) : ℝ) * ((1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) + (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsplit_s.trans (by linarith)) (by positivity)
        _ = _ := by field_simp [h2L_pos.ne']
    have hL3_lt := hL₃ L hge3
    have hnn3 : 0 ≤ B * ((1 + Real.log (L : ℝ)) / ((2 * L + 1 : ℕ) : ℝ) +
        (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2) +
        (N : ℝ) / ((2 * L + 1 : ℕ) : ℝ)) := by
      have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn3] at hL3_lt
    exact (mul_le_mul_of_nonneg_left hsum_le hB).trans_lt hL3_lt
  -- Combine head + middle + remainder!
  rw [dist_eq_norm]
  have hdiff_split :
      (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) * Q ℓ - v =
      ((1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ) +
      ((1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Head ℓ * Q ℓ - v) := by
    have hsub : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ =
        (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) * Q ℓ) -
        (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Head ℓ * Q ℓ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub]; ring
  rw [hdiff_split]
  have herr_norm : ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) *
      ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ‖ <
      ε / 2 + ε / 4 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ‖
        ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖((if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) - Head ℓ) * Q ℓ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              B * (‖Mid ℓ‖ + (if ℓ = 0 then (N : ℝ) else
                1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_err) (by positivity)
      _ = B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖Mid ℓ‖) +
          B * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if ℓ = 0 then (N : ℝ) else
              1 / (6 * |dyadicFreq ℓ|) + (1 + 2 * Real.pi * (L : ℝ) / Real.log 2) / (2 * (L : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ < ε / 2 + ε / 4 := add_lt_add hMid_avg hrem_avg
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Pillar 1.2 — Exact Cesàro Mean of `C_3(ℓ)` Equals `1` (`twistedCutoffConst_cesaroMean_tendsto_one`):**
`(1 / (2L + 1)) ∑_{|ℓ| ≤ L} twistedCutoffConst ℓ → 1` as `L → ∞`, unconditionally refuting
direct Riemann–Lebesgue decay `C_3(ℓ) → 0`. -/
theorem twistedCutoffConst_cesaroMean_tendsto_one :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ)
      atTop (nhds 1) := by
  let Q : ℤ → ℂ := fun ℓ => 1 - omegaPhase ℓ
  have hQ_bd : ∀ ℓ : ℤ, ‖Q ℓ‖ ≤ 2 := fun ℓ => by
    dsimp [Q]; calc ‖1 - omegaPhase ℓ‖ ≤ ‖(1 : ℂ)‖ + ‖omegaPhase ℓ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, omegaPhase_norm]; norm_num
  have hterm_mean : ∀ x : ℕ, x % 2 = 1 → x % 3 ≠ 0 →
      Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), dyadicPhase ℓ (x : ℝ) * Q ℓ)
        atTop (nhds (if x = 1 then (1 : ℂ) else 0)) := by
    intro x hxo hx3
    have hx_pos : 0 < x := by omega
    have hsplit : ∀ ℓ : ℤ, dyadicPhase ℓ (x : ℝ) * Q ℓ =
        cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((x : ℝ) / (1 : ℝ)) / Real.log 2)) -
        cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((x : ℝ) / (3 : ℝ)) / Real.log 2)) := by
      intro ℓ
      dsimp [Q]; unfold dyadicPhase omegaPhase dyadicFreq
      rw [mul_sub, mul_one, ← cPhase_add_41a, Real.log_div (by exact_mod_cast hx_pos.ne') (by norm_num),
        Real.log_div (by exact_mod_cast hx_pos.ne') (by norm_num), Real.log_one]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have h2 : Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((x : ℝ) / (3 : ℝ)) / Real.log 2)))
        atTop (nhds 0) := by
      refine cesaroMean_cPhase_tendsto_zero_41a (distToInt_log2_pos_of_ne_two_pow_41a hx_pos (by decide) fun k => ?_)
      constructor
      · intro h; have : 3 ∣ x := ⟨2 ^ k, by linarith⟩; omega
      · intro h
        cases k with
        | zero => simp at h; omega
        | succ k' =>
          have h2e : (2 ^ (k' + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          have hmod := congrArg (· % 2) h
          rw [h2e] at hmod
          exact absurd hmod (by decide)
    have h1 : Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((x : ℝ) / (1 : ℝ)) / Real.log 2)))
        atTop (nhds (if x = 1 then (1 : ℂ) else 0)) := by
      by_cases hx1 : x = 1
      · subst hx1
        simp only [Nat.cast_one, div_one, Real.log_one, zero_div, mul_zero, cPhase_zero_41a, ↓reduceIte]
        have hconst : (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℂ)) = fun _ => 1 := by
          funext L
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℂ) = ((2 * L + 1 : ℕ) : ℂ) := by
            have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
            rw [this]
          rw [hcard, one_div_mul_cancel (by exact_mod_cast (show (2 * L + 1 : ℕ) ≠ 0 by omega))]
        rw [hconst]; exact tendsto_const_nhds
      · simp only [hx1, ↓reduceIte]
        refine cesaroMean_cPhase_tendsto_zero_41a (distToInt_log2_pos_of_ne_two_pow_41a hx_pos (by decide) fun k => ?_)
        constructor
        · intro h
          cases k with
          | zero => simp at h; exact hx1 h
          | succ k' =>
            have h2e : (2 ^ (k' + 1) * 1) % 2 = 0 := by rw [pow_succ', mul_one]; omega
            have hmod := congrArg (· % 2) h
            rw [h2e] at hmod; omega
        · intro h
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          have : 2 ≤ x := by omega
          nlinarith
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun L => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun ℓ _ => (hsplit ℓ).symm
  -- Apply `cesaroMean_zetaResidueLim_mul_tendsto_41a` for `r = 1` (limit `1`) and `r = 5` (limit `0`)
  have hZ1 : Tendsto
      (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 1 ℓ) * Q ℓ)
      atTop (nhds 1) := by
    refine cesaroMean_zetaResidueLim_mul_tendsto_41a (by omega) (by omega) (by decide) (by norm_num) hQ_bd
      ⟨1, fun N hN => ?_⟩
    have hfin : Tendsto
        (fun L : ℕ => ∑ k ∈ Finset.range N, ((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ ((6 * k + 1 : ℕ) : ℝ) * Q ℓ))
        atTop (nhds (∑ k ∈ Finset.range N, ((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          (if 6 * k + 1 = 1 then (1 : ℂ) else 0))) :=
      tendsto_finset_sum_41a _ fun k _ => (hterm_mean (6 * k + 1) (by omega) (by omega)).const_mul _
    have heval : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        (if 6 * k + 1 = 1 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; rw [ite_eq_right_iff.mpr fun h => by omega, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [heval] at hfin
    refine hfin.congr fun L => ?_
    have hlhs : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ ((6 * k + 1 : ℕ) : ℝ) * Q ℓ) =
        ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (1 / ((2 * L + 1 : ℕ) : ℂ)) * (((1 / ((6 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            dyadicPhase ℓ ((6 * k + 1 : ℕ) : ℝ) * Q ℓ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have hZ5 : Tendsto
      (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 5 ℓ) * Q ℓ)
      atTop (nhds 0) := by
    refine cesaroMean_zetaResidueLim_mul_tendsto_41a (by omega) (by omega) (by decide) (by norm_num) hQ_bd
      ⟨1, fun N _ => ?_⟩
    have hfin : Tendsto
        (fun L : ℕ => ∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ) * Q ℓ))
        atTop (nhds (∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
          (if 6 * k + 5 = 1 then (1 : ℂ) else 0))) :=
      tendsto_finset_sum_41a _ fun k _ => (hterm_mean (6 * k + 5) (by omega) (by omega)).const_mul _
    have heval : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
        (if 6 * k + 5 = 1 then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [ite_eq_right_iff.mpr fun h => by omega, mul_zero]
    rw [heval] at hfin
    refine hfin.congr fun L => ?_
    have hlhs : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ) * Q ℓ) =
        ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (1 / ((2 * L + 1 : ℕ) : ℂ)) * (((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
            dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ) * Q ℓ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  -- Combine `Z1 + 2 * Z5` and add the vanishing `ℓ = 0` term `C_3(0) / (2L + 1)`
  have hzero_term : Tendsto (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) * twistedCutoffConst 0) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ L : ℕ, ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) * twistedCutoffConst 0‖ =
        ‖twistedCutoffConst 0‖ / ((2 * L + 1 : ℕ) : ℝ) := fun L => by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]; ring
    simp_rw [hbd]
    have h2L : Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    simpa using tendsto_const_nhds.div_atTop h2L
  have hcomb := (hZ1.add (hZ5.const_mul 2)).add hzero_term
  rw [mul_zero, add_zero, add_zero] at hcomb
  refine hcomb.congr fun L => ?_
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
  have hrew : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ =
      (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 1 ℓ) * Q ℓ) +
      2 * (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 5 ℓ) * Q ℓ) +
      twistedCutoffConst 0 := by
    have h0eq : twistedCutoffConst 0 = ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        if ℓ = 0 then twistedCutoffConst 0 else 0 := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro ℓ _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot h0mem)
    conv_rhs => rw [h0eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h0 : ℓ = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte, add_zero]
      rw [twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 h0]
      unfold zetaRho1Lim; dsimp [Q]; ring
  rw [hrew]; ring

/-- Nonnegative prime-product trigonometric polynomial
`P_P(ℓ) := ∏_{p ∈ P} (1 + cos(τ_ℓ * log p))`. -/
noncomputable def primeProductPoly (P : Finset ℕ) (ℓ : ℤ) : ℝ :=
  ∏ p ∈ P, (1 + Real.cos (dyadicFreq ℓ * Real.log (p : ℝ)))

theorem primeProductPoly_nonneg (P : Finset ℕ) (ℓ : ℤ) : 0 ≤ primeProductPoly P ℓ := by
  unfold primeProductPoly
  exact Finset.prod_nonneg fun p _ => by linarith [Real.neg_one_le_cos (dyadicFreq ℓ * Real.log (p : ℝ))]

theorem primeProductPoly_le_two_pow (P : Finset ℕ) (ℓ : ℤ) :
    primeProductPoly P ℓ ≤ (2 : ℝ) ^ P.card := by
  unfold primeProductPoly
  induction P using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have ha_nn : 0 ≤ 1 + Real.cos (dyadicFreq ℓ * Real.log (a : ℝ)) := by
      linarith [Real.neg_one_le_cos (dyadicFreq ℓ * Real.log (a : ℝ))]
    have ha_le : 1 + Real.cos (dyadicFreq ℓ * Real.log (a : ℝ)) ≤ 2 := by
      linarith [Real.cos_le_one (dyadicFreq ℓ * Real.log (a : ℝ))]
    have hs_nn : 0 ≤ ∏ p ∈ s, (1 + Real.cos (dyadicFreq ℓ * Real.log (p : ℝ))) :=
      Finset.prod_nonneg fun p _ => by linarith [Real.neg_one_le_cos (dyadicFreq ℓ * Real.log (p : ℝ))]
    exact mul_le_mul ha_le ih hs_nn (by norm_num)

/-- Exact Fourier expansion of `(primeProductPoly P ℓ : ℂ)` when every `p ∈ P` is positive. -/
private theorem primeProductPoly_expand_pos_41a {P : Finset ℕ} (hpos : ∀ p ∈ P, 0 < p) (ℓ : ℤ) :
    (primeProductPoly P ℓ : ℂ) =
      ∑ f : { p // p ∈ P } → Fin 3,
        (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
          cPhase (2 * Real.pi * (ℓ : ℝ) *
            (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
              ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2)) := by
  have hcos : ∀ p : ℕ, ((1 + Real.cos (dyadicFreq ℓ * Real.log (p : ℝ)) : ℝ) : ℂ) =
      (1 : ℂ) + (1 / 2 : ℂ) * cPhase (dyadicFreq ℓ * Real.log (p : ℝ)) +
        (1 / 2 : ℂ) * cPhase (-(dyadicFreq ℓ * Real.log (p : ℝ))) := fun p => by
    have he1 : cPhase (dyadicFreq ℓ * Real.log (p : ℝ)) =
        (Real.cos (dyadicFreq ℓ * Real.log (p : ℝ)) : ℂ) +
        (Real.sin (dyadicFreq ℓ * Real.log (p : ℝ)) : ℂ) * Complex.I := by
      unfold cPhase; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he2 : cPhase (-(dyadicFreq ℓ * Real.log (p : ℝ))) =
        (Real.cos (dyadicFreq ℓ * Real.log (p : ℝ)) : ℂ) -
        (Real.sin (dyadicFreq ℓ * Real.log (p : ℝ)) : ℂ) * Complex.I := by
      rw [← cPhase_conj_41a, he1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [he1, he2]; push_cast; ring
  let g : { p // p ∈ P } → Fin 3 → ℂ := fun p c =>
    if c = 0 then 1
    else if c = 1 then (1 / 2 : ℂ) * cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
    else (1 / 2 : ℂ) * cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ)))
  have hprod : (primeProductPoly P ℓ : ℂ) = ∏ p : { p // p ∈ P }, ∑ c : Fin 3, g p c := by
    unfold primeProductPoly
    rw [Complex.ofReal_prod, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_three]
    dsimp [g]; simp [hcos p.1]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  let S1 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1)
  let S2 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)
  let S0 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 0)
  have hS1_pos : (0 : ℝ) < ((∏ p ∈ S1, p.1 : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (s := S1) (f := fun p : { p // p ∈ P } => p.1) fun p _ => hpos p.1 p.2
  have hS2_pos : (0 : ℝ) < ((∏ p ∈ S2, p.1 : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (s := S2) (f := fun p : { p // p ∈ P } => p.1) fun p _ => hpos p.1 p.2
  have hpart_w : ∀ p : { p // p ∈ P }, g p (f p) =
      (if f p ≠ 0 then (1 / 2 : ℂ) else 1) *
      (if f p = 1 then cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
       else if f p = 2 then cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ))) else 1) := by
    intro p; dsimp [g]
    generalize f p = c
    fin_cases c <;> simp
  simp_rw [hpart_w, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    push_cast; rfl
  · have hprod_cPhase : ∀ S : Finset { p // p ∈ P }, ∀ sgn : ℝ,
        ∏ p ∈ S, cPhase (sgn * (dyadicFreq ℓ * Real.log (p.1 : ℝ))) =
        cPhase (sgn * dyadicFreq ℓ * Real.log ((∏ p ∈ S, p.1 : ℕ) : ℝ)) := by
      intro S sgn
      induction S using Finset.cons_induction with
      | empty => simp [cPhase_zero_41a]
      | cons a s ha ih =>
        rw [Finset.prod_cons, ih, ← cPhase_add_41a, Finset.prod_cons, Nat.cast_mul,
          Real.log_mul (by exact_mod_cast (hpos a.1 a.2).ne')
            (by exact_mod_cast (Finset.prod_pos (s := s) (f := fun p : { p // p ∈ P } => p.1) fun p _ => hpos p.1 p.2).ne')]
        congr 1; ring
    have hprod_split :
        (∏ p : { p // p ∈ P },
            if f p = 1 then cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
            else if f p = 2 then cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ))) else 1) =
        (∏ p ∈ S1, cPhase (1 * (dyadicFreq ℓ * Real.log (p.1 : ℝ)))) *
        (∏ p ∈ S2, cPhase ((-1) * (dyadicFreq ℓ * Real.log (p.1 : ℝ)))) := by
      have hunion : (Finset.univ : Finset { p // p ∈ P }) = S0 ∪ (S1 ∪ S2) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S0, S1, S2]
        generalize f p = c; fin_cases c <;> simp
      have hd0 : Disjoint S0 (S1 ∪ S2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_union, S0, S1, S2] at h1 h2
        rcases h2 with h2 | h2 <;> rw [h1.2] at h2 <;> exact absurd h2.2 (by decide)
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, S1, S2] at h1 h2
        rw [h1.2] at h2; exact absurd h2.2 (by decide)
      conv_lhs => rw [hunion, Finset.prod_union hd0, Finset.prod_union hd12]
      have h0 : ∏ p ∈ S0, (if f p = 1 then cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
          else if f p = 2 then cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ))) else 1) = 1 :=
        Finset.prod_eq_one fun p hp => by
          have hfp : f p = 0 := (Finset.mem_filter.mp hp).2
          rw [hfp]; simp
      have h1 : ∏ p ∈ S1, (if f p = 1 then cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
          else if f p = 2 then cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ))) else 1) =
          ∏ p ∈ S1, cPhase (1 * (dyadicFreq ℓ * Real.log (p.1 : ℝ))) :=
        Finset.prod_congr rfl fun p hp => by
          have hfp : f p = 1 := (Finset.mem_filter.mp hp).2
          simp [hfp]
      have h2 : ∏ p ∈ S2, (if f p = 1 then cPhase (dyadicFreq ℓ * Real.log (p.1 : ℝ))
          else if f p = 2 then cPhase (-(dyadicFreq ℓ * Real.log (p.1 : ℝ))) else 1) =
          ∏ p ∈ S2, cPhase ((-1) * (dyadicFreq ℓ * Real.log (p.1 : ℝ))) :=
        Finset.prod_congr rfl fun p hp => by
          have hfp : f p = 2 := (Finset.mem_filter.mp hp).2
          simp [hfp]
      rw [h0, one_mul, h1, h2]
    rw [hprod_split, hprod_cPhase S1 1, hprod_cPhase S2 (-1), ← cPhase_add_41a,
      Real.log_div hS1_pos.ne' hS2_pos.ne']
    unfold dyadicFreq; congr 1; ring

/-- Unique-factorization prime-product orthogonality: for a finite set `P` of primes `> 3`,
the Cesàro mean of `primeProductPoly P ℓ` is identically `1`. -/
theorem primeProductPoly_cesaroMean_tendsto_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) :
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), primeProductPoly P ℓ)
      atTop (nhds 1) := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => by have := (hP p hp).2; omega
  suffices hC : Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (primeProductPoly P ℓ : ℂ))
      atTop (nhds 1) by
    have hre := (Complex.continuous_re.continuousAt.tendsto.comp hC)
    rw [Function.comp_def, Complex.one_re] at hre
    refine hre.congr fun L => ?_
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Swap `∑ ℓ` with `∑ f : P → Fin 3`; only `f = 0` survives!
  have hterm : ∀ f : { p // p ∈ P } → Fin 3,
      Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              cPhase (2 * Real.pi * (ℓ : ℝ) *
                (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                  ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2)))
        atTop (nhds (if f = fun _ => 0 then (1 : ℂ) else 0)) := by
    intro f
    let S1 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1)
    let S2 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)
    let P1 : ℕ := ∏ p ∈ S1, p.1
    let P2 : ℕ := ∏ p ∈ S2, p.1
    have hP1_pos : 0 < P1 := Finset.prod_pos fun p _ => hpos p.1 p.2
    have hP2_pos : 0 < P2 := Finset.prod_pos fun p _ => hpos p.1 p.2
    have hP1_odd : P1 % 2 = 1 := by
      have h : ∀ S : Finset { p // p ∈ P }, (∏ p ∈ S, p.1) % 2 = 1 := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          have ha := hP a.1 a.2
          have ha_odd : a.1 % 2 = 1 := by
            rcases ha.1.eq_two_or_odd with h2 | hodd
            · omega
            · exact hodd
          rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih]
      exact h S1
    have hP2_odd : P2 % 2 = 1 := by
      have h : ∀ S : Finset { p // p ∈ P }, (∏ p ∈ S, p.1) % 2 = 1 := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          have ha := hP a.1 a.2
          have ha_odd : a.1 % 2 = 1 := by
            rcases ha.1.eq_two_or_odd with h2 | hodd
            · omega
            · exact hodd
          rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih]
      exact h S2
    by_cases hf0 : f = fun _ => 0
    · subst hf0
      simp only [↓reduceIte]
      have hS1_e : S1 = ∅ := by ext p; simp [S1]
      have hS2_e : S2 = ∅ := by ext p; simp [S2]
      have hP1_1 : P1 = 1 := by dsimp [P1]; rw [hS1_e, Finset.prod_empty]
      have hP2_1 : P2 = 1 := by dsimp [P2]; rw [hS2_e, Finset.prod_empty]
      change Tendsto (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((P1 : ℝ) / (P2 : ℝ)) / Real.log 2))) atTop (nhds 1)
      rw [hP1_1, hP2_1]
      simp only [Nat.cast_one, div_one, Real.log_one, zero_div, mul_zero, cPhase_zero_41a]
      have hconst : (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℂ)) = fun _ => 1 := by
        funext L
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have hcard : (((L : ℤ) + 1 - -(L : ℤ)).toNat : ℂ) = ((2 * L + 1 : ℕ) : ℂ) := by
          have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
          rw [this]
        rw [hcard, one_div_mul_cancel (by exact_mod_cast (show (2 * L + 1 : ℕ) ≠ 0 by omega))]
      rw [hconst]; exact tendsto_const_nhds
    · simp only [hf0, ↓reduceIte]
      refine cesaroMean_cPhase_tendsto_zero_41a
        (distToInt_log2_pos_of_ne_two_pow_41a hP1_pos hP2_pos fun k => ?_)
      have hne12 : P1 ≠ P2 := by
        intro heq
        have hex : ∃ p : { p // p ∈ P }, f p ≠ 0 := by
          by_contra hall; push Not at hall; exact hf0 (funext hall)
        rcases hex with ⟨p, hp⟩
        have hprime := (hP p.1 p.2).1
        have hcases : f p = 1 ∨ f p = 2 := by
          generalize hf : f p = c at hp ⊢; fin_cases c <;> simp at hp ⊢
        rcases hcases with h1 | h2
        · have hdvd : p.1 ∣ P2 := by
            rw [← heq]; exact Finset.dvd_prod_of_mem (fun q : { q // q ∈ P } => q.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1⟩)
          obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_41a hprime S2 (fun q => q.1) hdvd
          have hqprime := (hP q.1 q.2).1
          have hqeq : q = p := Subtype.ext ((hqprime.dvd_iff_eq hprime.ne_one).mp hqp)
          have hq2 : f q = 2 := (Finset.mem_filter.mp hq).2
          rw [hqeq, h1] at hq2; exact absurd hq2 (by decide)
        · have hdvd : p.1 ∣ P1 := by
            rw [heq]; exact Finset.dvd_prod_of_mem (fun q : { q // q ∈ P } => q.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h2⟩)
          obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_41a hprime S1 (fun q => q.1) hdvd
          have hqprime := (hP q.1 q.2).1
          have hqeq : q = p := Subtype.ext ((hqprime.dvd_iff_eq hprime.ne_one).mp hqp)
          have hq1 : f q = 1 := (Finset.mem_filter.mp hq).2
          rw [hqeq, h2] at hq1; exact absurd hq1 (by decide)
      constructor
      · intro h
        cases k with
        | zero => simp at h; exact hne12 h
        | succ k' =>
          have h2e : (2 ^ (k' + 1) * P2) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          have hmod := congrArg (· % 2) h
          change P1 % 2 = (2 ^ (k' + 1) * P2) % 2 at hmod
          rw [h2e] at hmod; omega
      · intro h
        cases k with
        | zero => simp at h; exact hne12 h.symm
        | succ k' =>
          have h2e : (2 ^ (k' + 1) * P1) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          have hmod := congrArg (· % 2) h
          change P2 % 2 = (2 ^ (k' + 1) * P1) % 2 at hmod
          rw [h2e] at hmod; omega
  have hsum := tendsto_finset_sum_41a Finset.univ fun f _ => (hterm f).const_mul
    (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ)
  have heval : ∑ f : { p // p ∈ P } → Fin 3,
      (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
        (if f = fun _ => 0 then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 3))]
    · simp
    · intro f _ hf; simp [hf]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [heval] at hsum
  refine hsum.congr fun L => ?_
  simp_rw [primeProductPoly_expand_pos_41a hpos]
  have hlhs : ∑ f : { p // p ∈ P } → Fin 3,
        (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            cPhase (2 * Real.pi * (ℓ : ℝ) *
              (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) =
      ∑ f : { p // p ∈ P } → Fin 3, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ((((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) *
              (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hlhs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum]

/-- Helper: for any `B : ℝ`, there exists a finite set `P` of primes `p > 3` such that
`B < ∏ p ∈ P, (1 + 1 / (2 * p))`. -/
private theorem exists_prime_finset_prod_gt_41a (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧ B < ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) := by
  have hnot_sum : ¬ Summable (fun n : ℕ => if n.Prime ∧ 3 < n then (1 : ℝ) / (2 * (n : ℝ)) else 0) := by
    intro hsum
    have hsum2 : Summable (fun n : ℕ => if n.Prime ∧ 3 < n then (1 : ℝ) / (n : ℝ) else 0) :=
      (hsum.mul_left 2).congr fun n => by split_ifs <;> ring
    have hind : Summable (Set.indicator { p : ℕ | p.Prime } (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
      have hfin : Summable (fun n : ℕ => if n.Prime ∧ n ≤ 3 then (1 : ℝ) / (n : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range 4) fun n hn => by
          rw [Finset.mem_range] at hn; simp [show ¬ n ≤ 3 by omega]
      refine (hsum2.add hfin).congr fun n => ?_
      by_cases hp : n.Prime
      · by_cases h3 : 3 < n
        · simp [hp, h3, show ¬ n ≤ 3 by omega]
        · simp [hp, h3, show n ≤ 3 by omega]
      · simp [hp]
    exact not_summable_one_div_on_primes hind
  have hunb : ∃ S : Finset ℕ, B < ∑ n ∈ S, if n.Prime ∧ 3 < n then (1 : ℝ) / (2 * (n : ℝ)) else 0 := by
    by_contra hall; push Not at hall
    exact hnot_sum (summable_of_sum_le (fun _ => by split_ifs <;> positivity) hall)
  rcases hunb with ⟨S, hS⟩
  let P := S.filter (fun n => n.Prime ∧ 3 < n)
  have hP : ∀ p ∈ P, p.Prime ∧ 3 < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hsum_eq : ∑ p ∈ P, (1 : ℝ) / (2 * (p : ℝ)) =
      ∑ n ∈ S, if n.Prime ∧ 3 < n then (1 : ℝ) / (2 * (n : ℝ)) else 0 := by
    rw [Finset.sum_filter]
  have hprod_ge : ∀ T : Finset ℕ, 1 + ∑ p ∈ T, (1 : ℝ) / (2 * (p : ℝ)) ≤
      ∏ p ∈ T, (1 + (1 : ℝ) / (2 * (p : ℝ))) := fun T => by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have ha_nn : 0 ≤ (1 : ℝ) / (2 * (a : ℝ)) := by positivity
      have hs_nn : 0 ≤ ∑ p ∈ s, (1 : ℝ) / (2 * (p : ℝ)) := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith
  refine ⟨P, hP, ?_⟩
  have := hprod_ge P
  linarith

/-- **Pillar 1.3a — Unconditional Unboundedness of `C_3(ℓ)` (`twistedCutoffConst_not_bddAbove`):**
`¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedCutoffConst ℓ‖))`, proved via the prime-product
trigonometric polynomial `P_P(ℓ) = ∏_{p ∈ P} (1 + cos(τ_ℓ log p))`. -/
theorem twistedCutoffConst_not_bddAbove :
    ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedCutoffConst ℓ‖)) := by
  rintro ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨0, rfl⟩)
  obtain ⟨P, hP, hprod_gt⟩ := exists_prime_finset_prod_gt_41a (M + 1)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => by have := (hP p hp).2; omega
  let Q : ℤ → ℂ := fun ℓ => (1 - omegaPhase ℓ) * (primeProductPoly P ℓ : ℂ)
  have hQ_bd : ∀ ℓ : ℤ, ‖Q ℓ‖ ≤ 2 * (2 : ℝ) ^ P.card := fun ℓ => by
    dsimp [Q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeProductPoly_nonneg P ℓ)]
    have h1 : ‖1 - omegaPhase ℓ‖ ≤ 2 := by
      calc ‖1 - omegaPhase ℓ‖ ≤ ‖(1 : ℂ)‖ + ‖omegaPhase ℓ‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, omegaPhase_norm]; norm_num
    exact mul_le_mul h1 (primeProductPoly_le_two_pow P ℓ) (primeProductPoly_nonneg P ℓ) (by norm_num)
  -- For any odd `x` with `3 ∤ x`, compute the Cesàro mean of `x^{i τ_ℓ} * Q ℓ`:
  -- equals `(1/2)^{|S|}` if `x = ∏_{p ∈ S} p` for some `S ⊆ P`, and `0` otherwise!
  have hterm_mean : ∀ x : ℕ, x % 2 = 1 → x % 3 ≠ 0 →
      Tendsto
        (fun L : ℕ =>
          (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), dyadicPhase ℓ (x : ℝ) * Q ℓ)
        atTop (nhds (∑ S ∈ P.powerset, if x = ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)) := by
    intro x hxo hx3
    have hx_pos : 0 < x := by omega
    -- Expand `dyadicPhase ℓ x * (1 - omegaPhase ℓ) * P_P(ℓ)` over `f : P → Fin 3`
    have hpart_f : ∀ f : { p // p ∈ P } → Fin 3,
        Tendsto
          (fun L : ℕ =>
            (1 / ((2 * L + 1 : ℕ) : ℂ)) *
              ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                dyadicPhase ℓ (x : ℝ) * (1 - omegaPhase ℓ) *
                  cPhase (2 * Real.pi * (ℓ : ℝ) *
                    (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                      ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2)))
          atTop (nhds (if (∀ p, f p ≠ 1) ∧ x = ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
            then (1 : ℂ) else 0)) := by
      intro f
      let S1 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1)
      let S2 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)
      let P1 : ℕ := ∏ p ∈ S1, p.1
      let P2 : ℕ := ∏ p ∈ S2, p.1
      have hP1_pos : 0 < P1 := Finset.prod_pos fun p _ => hpos p.1 p.2
      have hP2_pos : 0 < P2 := Finset.prod_pos fun p _ => hpos p.1 p.2
      have hP_odd : ∀ S : Finset { p // p ∈ P }, (∏ p ∈ S, p.1) % 2 = 1 := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          have ha := hP a.1 a.2
          have ha_odd : a.1 % 2 = 1 := by rcases ha.1.eq_two_or_odd with h2 | hodd <;> omega
          rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih]
      have hP_not3 : ∀ S : Finset { p // p ∈ P }, ¬ 3 ∣ (∏ p ∈ S, p.1) := fun S => by
        intro hdvd
        obtain ⟨q, _, hq3⟩ := prime_dvd_finset_prod_41a Nat.prime_three S (fun q => q.1) hdvd
        have hq := hP q.1 q.2
        have := (hq.1.dvd_iff_eq Nat.prime_three.ne_one).mp hq3
        omega
      have hP1_odd : P1 % 2 = 1 := hP_odd S1
      have hP2_odd : P2 % 2 = 1 := hP_odd S2
      have hsplit : ∀ ℓ : ℤ,
          dyadicPhase ℓ (x : ℝ) * (1 - omegaPhase ℓ) *
            cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((P1 : ℝ) / (P2 : ℝ)) / Real.log 2)) =
          cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log (((x * P1 : ℕ) : ℝ) / (P2 : ℝ)) / Real.log 2)) -
          cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log (((x * P1 : ℕ) : ℝ) / ((3 * P2 : ℕ) : ℝ)) / Real.log 2)) := by
        intro ℓ
        unfold dyadicPhase omegaPhase dyadicFreq
        rw [mul_sub, mul_one, sub_mul, ← cPhase_add_41a, ← cPhase_add_41a, ← cPhase_add_41a,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Real.log_div (mul_ne_zero (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hP1_pos.ne')) (by exact_mod_cast hP2_pos.ne'),
          Real.log_div (mul_ne_zero (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hP1_pos.ne')) (mul_ne_zero (by norm_num) (by exact_mod_cast hP2_pos.ne')),
          Real.log_div (by exact_mod_cast hP1_pos.ne') (by exact_mod_cast hP2_pos.ne'),
          Real.log_mul (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hP1_pos.ne'),
          Real.log_mul (by norm_num) (by exact_mod_cast hP2_pos.ne')]
        congr 1 <;> [congr 1; congr 1] <;> ring
      -- The `ω_ℓ` term ALWAYS vanishes because `3 ∤ x` and `3 ∤ P1`, so `x * P1` is never `2^k * 3 * P2`!
      have h2 : Tendsto
          (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log (((x * P1 : ℕ) : ℝ) / ((3 * P2 : ℕ) : ℝ)) / Real.log 2)))
          atTop (nhds 0) := by
        refine cesaroMean_cPhase_tendsto_zero_41a
          (distToInt_log2_pos_of_ne_two_pow_41a (Nat.mul_pos hx_pos hP1_pos) (by positivity) fun k => ?_)
        have h3_ndvd : ¬ 3 ∣ x * P1 := by
          intro h
          rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
          · omega
          · exact hP_not3 S1 h2
        constructor
        · intro h; exact h3_ndvd ⟨2 ^ k * P2, by linarith⟩
        · intro h
          cases k with
          | zero => simp at h; exact h3_ndvd ⟨P2, by linarith⟩
          | succ k' =>
            have h3P2_odd : (3 * P2) % 2 = 1 := by omega
            have h2e : (2 ^ (k' + 1) * (x * P1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
            omega
      -- The `1` term survives iff `x * P1 = P2`, which by coprimality of `S1` and `S2` holds iff `S1 = ∅ ∧ x = P2`!
      have h1 : Tendsto
          (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log (((x * P1 : ℕ) : ℝ) / (P2 : ℝ)) / Real.log 2)))
          atTop (nhds (if (∀ p, f p ≠ 1) ∧ x = P2 then (1 : ℂ) else 0)) := by
        by_cases hcond : (∀ p, f p ≠ 1) ∧ x = P2
        · have hS1_e : S1 = ∅ := by ext p; simp [S1, hcond.1 p]
          have hP1_1 : P1 = 1 := by dsimp [P1]; rw [hS1_e, Finset.prod_empty]
          have hxp : x * P1 = P2 := by rw [hP1_1, mul_one, hcond.2]
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h, hxp, div_self (by exact_mod_cast hP2_pos.ne'),
            Real.log_one, zero_div]
          simp_rw [mul_zero, cPhase_zero_41a]
          have hconst : (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
              ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℂ)) = fun _ => 1 := by
            funext L
            rw [Finset.sum_const, card_Icc_neg_41a, nsmul_eq_mul, mul_one,
              one_div_mul_cancel (by exact_mod_cast (show (2 * L + 1 : ℕ) ≠ 0 by omega))]
          rw [hconst]; exact tendsto_const_nhds
        · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
          refine cesaroMean_cPhase_tendsto_zero_41a
            (distToInt_log2_pos_of_ne_two_pow_41a (Nat.mul_pos hx_pos hP1_pos) hP2_pos fun k => ?_)
          have hne : x * P1 ≠ P2 := by
            intro heq
            have hall : ∀ p, f p ≠ 1 := by
              intro p hp1
              have hprime := (hP p.1 p.2).1
              have hdvd : p.1 ∣ P2 := by
                rw [← heq]; exact dvd_mul_of_dvd_right
                  (Finset.dvd_prod_of_mem (fun q : { q // q ∈ P } => q.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩)) x
              obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_41a hprime S2 (fun q => q.1) hdvd
              have hqeq : q = p := Subtype.ext (((hP q.1 q.2).1.dvd_iff_eq hprime.ne_one).mp hqp)
              have hq2 : f q = 2 := (Finset.mem_filter.mp hq).2
              rw [hqeq, hp1] at hq2; exact absurd hq2 (by decide)
            have hS1_e : S1 = ∅ := by ext p; simp [S1, hall p]
            have hP1_1 : P1 = 1 := by dsimp [P1]; rw [hS1_e, Finset.prod_empty]
            rw [hP1_1, mul_one] at heq
            exact hcond ⟨hall, heq⟩
          have hxP1_odd : (x * P1) % 2 = 1 := by rw [Nat.mul_mod, hxo, hP1_odd]
          constructor
          · intro h
            cases k with
            | zero => simp at h; exact hne h
            | succ k' =>
              have h2e : (2 ^ (k' + 1) * P2) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
              have hmod := congrArg (· % 2) h; rw [h2e] at hmod; omega
          · intro h
            cases k with
            | zero => simp at h; exact hne h.symm
            | succ k' =>
              have h2e : (2 ^ (k' + 1) * (x * P1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
              have hmod := congrArg (· % 2) h; rw [h2e] at hmod; omega
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      refine hsub.congr fun L => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun ℓ _ => (hsplit ℓ).symm
    have hsum := tendsto_finset_sum_41a Finset.univ fun f _ => (hpart_f f).const_mul
      (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ)
    -- Reindex surviving `f` (with `f p ∈ {0, 2}`) to `S ∈ P.powerset` (`S = {p | f p = 2}`)!
    have heval :
        (∑ f : { p // p ∈ P } → Fin 3,
            (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
              (if (∀ p, f p ≠ 1) ∧ x = ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
                then (1 : ℂ) else 0)) =
        ∑ S ∈ P.powerset, if x = ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0 := by
      have hrew1 : (∑ f : { p // p ∈ P } → Fin 3,
          (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
            (if (∀ p, f p ≠ 1) ∧ x = ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
              then (1 : ℂ) else 0)) =
          ∑ f ∈ Finset.univ.filter (fun f : { p // p ∈ P } → Fin 3 => ∀ p, f p ≠ 1),
            if x = ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
            then (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)).card : ℝ) : ℂ) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hall : ∀ p, f p ≠ 1
        · have hfeq : Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0) =
              Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := hall p; generalize f p = c at h1 ⊢; fin_cases c <;> simp at h1 ⊢
          rw [hfeq]
          rw [ite_eq_left_iff.mpr fun h => absurd hall h]
          by_cases hx2 : x = ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
          · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hall, hx2⟩ h, ite_eq_left_iff.mpr fun h => absurd hx2 h, mul_one]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hx2 h.2), ite_eq_right_iff.mpr fun h => False.elim (hx2 h), mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hall h.1), ite_eq_right_iff.mpr fun h => False.elim (hall h), mul_zero]
      rw [hrew1]
      refine Finset.sum_nbij'
        (fun f => (Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)).map ⟨Subtype.val, Subtype.val_injective⟩)
        (fun S p => if p.1 ∈ S then 2 else 0)
        ?_ ?_ ?_ ?_ ?_
      · intro f _; rw [Finset.mem_powerset]
        intro a ha; rcases Finset.mem_map.mp ha with ⟨p, _, rfl⟩; exact p.2
      · intro S _; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun p => by dsimp only; split_ifs <;> decide⟩
      · intro f hf
        have hall : ∀ p, f p ≠ 1 := (Finset.mem_filter.mp hf).2
        funext p
        have hmem : p.1 ∈ (Finset.univ.filter (fun q : { q // q ∈ P } => f q = 2)).map
            ⟨Subtype.val, Subtype.val_injective⟩ ↔ f p = 2 := by
          simp
        change (if p.1 ∈ (Finset.univ.filter (fun q : { q // q ∈ P } => f q = 2)).map
            ⟨Subtype.val, Subtype.val_injective⟩ then (2 : Fin 3) else 0) = f p
        rw [if_congr hmem rfl rfl]
        have h1 := hall p; generalize f p = c at h1 ⊢; fin_cases c <;> simp at h1 ⊢
      · intro S hS
        rw [Finset.mem_powerset] at hS
        ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨p, hp, rfl⟩; by_contra hna; simp [hna] at hp
        · intro ha; exact ⟨⟨a, hS ha⟩, by simp [ha], rfl⟩
      · intro f _
        rw [Finset.prod_map, Finset.card_map]; rfl
    rw [heval] at hsum
    refine hsum.congr fun L => ?_
    dsimp [Q]
    simp_rw [primeProductPoly_expand_pos_41a hpos]
    have hlhs : ∑ f : { p // p ∈ P } → Fin 3,
          (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
            ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              dyadicPhase ℓ (x : ℝ) * (1 - omegaPhase ℓ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) *
                  (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                    ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) =
        ∑ f : { p // p ∈ P } → Fin 3, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (1 / ((2 * L + 1 : ℕ) : ℂ)) * (dyadicPhase ℓ (x : ℝ) * ((1 - omegaPhase ℓ) *
            ((((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
              cPhase (2 * Real.pi * (ℓ : ℝ) *
                (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                  ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))))) := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    change ∑ f : { p // p ∈ P } → Fin 3,
          (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
            ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              dyadicPhase ℓ (x : ℝ) * (1 - omegaPhase ℓ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) *
                  (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                    ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) = _
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  -- Apply `cesaroMean_zetaResidueLim_mul_tendsto_41a` for `r = 1` and `r = 5` with `N₀ = ∏ p ∈ P, p + 1`
  let Pmax : ℕ := ∏ p ∈ P, p
  have hPmax_ge : ∀ S ∈ P.powerset, ∏ p ∈ S, p ≤ Pmax := fun S hS => by
    rw [Finset.mem_powerset] at hS
    have hsplit : P = S ∪ (P \ S) := (Finset.union_sdiff_of_subset hS).symm
    have hdisj : Disjoint S (P \ S) := Finset.disjoint_sdiff
    dsimp [Pmax]; rw [hsplit, Finset.prod_union hdisj]
    have hge1 : 1 ≤ ∏ p ∈ P \ S, p := Finset.one_le_prod fun p hp => by
      have := hpos p (Finset.mem_sdiff.mp hp).1; omega
    exact Nat.le_mul_of_pos_right _ hge1
  have hZr : ∀ r : ℕ, 1 ≤ r → r ≤ 5 → r % 2 = 1 → r % 3 ≠ 0 →
      Tendsto
        (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim r ℓ) * Q ℓ)
        atTop (nhds (∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = r then
          (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)) := by
    intro r hr1 hr5 hro hr3
    refine cesaroMean_zetaResidueLim_mul_tendsto_41a hr1 hr5 hro (by positivity) hQ_bd
      ⟨Pmax + 1, fun N hN => ?_⟩
    have hfin := tendsto_finset_sum_41a (Finset.range N) fun k _ =>
      (hterm_mean (6 * k + r) (by omega) (by omega)).const_mul ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ)
    have heval :
        (∑ k ∈ Finset.range N, ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ S ∈ P.powerset, if 6 * k + r = ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) =
        ∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = r then
          (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      set x := ∏ p ∈ S, p
      by_cases hmod : x % 6 = r
      · simp only [hmod, ↓reduceIte]
        have hk_lt : x / 6 < N := by have := hPmax_ge S hS; omega
        rw [Finset.sum_eq_single (x / 6)]
        · have hx_eq : 6 * (x / 6) + r = x := by omega
          simp [hx_eq]
        · intro k _ hne; simp [show 6 * k + r ≠ x by omega]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk_lt))
      · simp only [hmod, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => by simp [show 6 * k + r ≠ x by omega]
    rw [heval] at hfin
    refine hfin.congr fun L => ?_
    have hlhs : ∑ k ∈ Finset.range N, ((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) *
          ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ) * Q ℓ) =
        ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (1 / ((2 * L + 1 : ℕ) : ℂ)) * (((1 / ((6 * k + r : ℕ) : ℝ) : ℝ) : ℂ) *
            dyadicPhase ℓ ((6 * k + r : ℕ) : ℝ) * Q ℓ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_mul, Finset.mul_sum]
  have hZ1 := hZr 1 (by omega) (by omega) (by decide) (by decide)
  have hZ5 := hZr 5 (by omega) (by omega) (by decide) (by decide)
  have hzero_term : Tendsto (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) * (twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ L : ℕ, ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) * (twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ))‖ =
        ‖twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ)‖ / ((2 * L + 1 : ℕ) : ℝ) := fun L => by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]; ring
    simp_rw [hbd]
    have h2L : Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    simpa using tendsto_const_nhds.div_atTop h2L
  have hlim_C3P := (hZ1.add (hZ5.const_mul 2)).add hzero_term
  rw [add_zero] at hlim_C3P
  have hlim_congr : Tendsto
      (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
        ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ * (primeProductPoly P ℓ : ℂ))
      atTop (nhds (
        (∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 1 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) +
        2 * (∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 5 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0))) := by
    refine hlim_C3P.congr fun L => ?_
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
    have hrew : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ * (primeProductPoly P ℓ : ℂ) =
        (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 1 ℓ) * Q ℓ) +
        2 * (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 5 ℓ) * Q ℓ) +
        twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ) := by
      have h0eq : twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ) =
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            if ℓ = 0 then twistedCutoffConst 0 * (primeProductPoly P 0 : ℂ) else 0 := by
        rw [Finset.sum_eq_single (0 : ℤ)]
        · simp
        · intro ℓ _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot h0mem)
      conv_rhs => rw [h0eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h0 : ℓ = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte, add_zero]
        rw [twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 h0]
        unfold zetaRho1Lim; dsimp [Q]; ring
    rw [hrew]; ring
  -- Lower bound the real part of the limit by `∏_{p ∈ P} (1 + 1 / (2p)) > M + 1`
  have hlim_norm_ge : ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) ≤
      ‖(∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 1 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) +
       2 * (∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 5 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have hexpand_prod : ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) =
        ∑ S ∈ P.powerset, (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Nat.cast_prod, ← Finset.prod_const]
      have hrew : (1 : ℝ) / ∏ x ∈ S, (x : ℝ) = ∏ x ∈ S, ((1 : ℝ) / (x : ℝ)) := by
        rw [one_div, ← Finset.prod_inv_distrib]; simp [one_div]
      rw [hrew, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by ring
    rw [hexpand_prod]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_sum,
      Complex.im_sum, zero_mul, sub_zero, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.mem_powerset] at hS
    have hS_mod : (∏ p ∈ S, p) % 6 = 1 ∨ (∏ p ∈ S, p) % 6 = 5 := by
      have hodd : (∏ p ∈ S, p) % 2 = 1 := by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
          have ha := hP a (hS (Finset.mem_cons_self a s))
          have ha_odd : a % 2 = 1 := by rcases ha.1.eq_two_or_odd with h2 | hodd <;> omega
          rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih (Finset.Subset.trans (Finset.subset_cons _) hS)]
      have hnot3 : ¬ 3 ∣ ∏ p ∈ S, p := by
        intro hdvd
        obtain ⟨q, hq, hq3⟩ := prime_dvd_finset_prod_41a Nat.prime_three S id hdvd
        have hqp := hP q (hS hq)
        have := (hqp.1.dvd_iff_eq Nat.prime_three.ne_one).mp hq3
        omega
      omega
    rcases hS_mod with h1 | h5
    · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 5 by decide, Complex.ofReal_re, Complex.zero_re, mul_zero, add_zero]
      exact le_rfl
    · simp only [h5, ↓reduceIte, show (5 : ℕ) ≠ 1 by decide, Complex.ofReal_re, Complex.zero_re, zero_add]
      have hnn : 0 ≤ (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card := by positivity
      linarith
  -- Upper bound the norm of the limit by `M * lim mean(P_P) = M`!
  have hlim_norm_le :
      ‖(∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 1 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) +
       2 * (∑ S ∈ P.powerset, if (∏ p ∈ S, p) % 6 = 5 then (((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)‖ ≤ M := by
    have hnorm_t := hlim_congr.norm
    have hupper_t : Tendsto
        (fun L : ℕ => M * ((1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), primeProductPoly P ℓ))
        atTop (nhds M) := by
      simpa using (primeProductPoly_cesaroMean_tendsto_one hP).const_mul M
    refine le_of_tendsto_of_tendsto hnorm_t hupper_t (Eventually.of_forall fun L => ?_)
    dsimp only
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ * (primeProductPoly P ℓ : ℂ)‖
        ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖twistedCutoffConst ℓ * (primeProductPoly P ℓ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), M * primeProductPoly P ℓ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeProductPoly_nonneg P ℓ)]
          exact mul_le_mul_of_nonneg_right (hM ⟨ℓ, rfl⟩) (primeProductPoly_nonneg P ℓ)
      _ = M * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), primeProductPoly P ℓ) := by
          rw [← Finset.mul_sum]; ring
  linarith

/-- **Pillar 1.3b — Unconditional Unboundedness of `I_0(ℓ)` and `W_ℓ = twistedHarmonicDefectLim ℓ`
(`twistedHarmonicDefectLim_not_bddAbove`):**
Even if every Collatz orbit is bounded, `W_ℓ = twistedHarmonicDefectLim ℓ` is unconditionally
unbounded as `ℓ` ranges over `ℤ`, because `I_0(ℓ) = fullDyadicMellin 0 ℓ` is unbounded (detected
by `ω_ℓ * P_P(ℓ)` picking out multiples of `3` where `χ_3(3 m) = -1`) while `atomicFourierCoeff ℓ`
is uniformly bounded by total variation `∑'_α |atomicMass α|`. -/
theorem twistedHarmonicDefectLim_not_bddAbove :
    ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖fullDyadicMellin 0 ℓ‖)) ∧
    ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedHarmonicDefectLim ℓ‖)) := by
  have hI0_unb : ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖fullDyadicMellin 0 ℓ‖)) := by
    rintro ⟨M, hM⟩
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨0, rfl⟩)
    obtain ⟨P, hP, hprod_gt⟩ := exists_prime_finset_prod_gt_41a (3 * M + 1)
    have hpos : ∀ p ∈ P, 0 < p := fun p hp => by have := (hP p hp).2; omega
    let Q : ℤ → ℂ := fun ℓ => omegaPhase ℓ * (primeProductPoly P ℓ : ℂ)
    have hQ_bd : ∀ ℓ : ℤ, ‖Q ℓ‖ ≤ (2 : ℝ) ^ P.card := fun ℓ => by
      dsimp [Q]
      rw [norm_mul, omegaPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (primeProductPoly_nonneg P ℓ)]
      exact primeProductPoly_le_two_pow P ℓ
    -- For odd `x`: mean of `x^{iτ} * ω_ℓ * P_P(ℓ)` is `0` if `3 ∤ x`, and `(1/2)^{|S|}` if `x = 3 * ∏_{p ∈ S} p`!
    have hterm_mean : ∀ x : ℕ, x % 2 = 1 →
        Tendsto
          (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), dyadicPhase ℓ (x : ℝ) * Q ℓ)
          atTop (nhds (∑ S ∈ P.powerset, if x = 3 * ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)) := by
      intro x hxo
      have hx_pos : 0 < x := by omega
      have hpart_f : ∀ f : { p // p ∈ P } → Fin 3,
          Tendsto
            (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
              ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                dyadicPhase ℓ (x : ℝ) * omegaPhase ℓ *
                  cPhase (2 * Real.pi * (ℓ : ℝ) *
                    (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                      ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2)))
            atTop (nhds (if (∀ p, f p ≠ 1) ∧ x = 3 * ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
              then (1 : ℂ) else 0)) := by
        intro f
        let S1 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1)
        let S2 := Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)
        let P1 : ℕ := ∏ p ∈ S1, p.1
        let P2 : ℕ := ∏ p ∈ S2, p.1
        have hP1_pos : 0 < P1 := Finset.prod_pos fun p _ => hpos p.1 p.2
        have hP2_pos : 0 < P2 := Finset.prod_pos fun p _ => hpos p.1 p.2
        have hP_odd : ∀ S : Finset { p // p ∈ P }, (∏ p ∈ S, p.1) % 2 = 1 := fun S => by
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            have ha := hP a.1 a.2
            have ha_odd : a.1 % 2 = 1 := by rcases ha.1.eq_two_or_odd with h2 | hodd <;> omega
            rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih]
        have hP1_odd : P1 % 2 = 1 := hP_odd S1
        have hP2_odd : P2 % 2 = 1 := hP_odd S2
        have hrew : ∀ ℓ : ℤ,
            dyadicPhase ℓ (x : ℝ) * omegaPhase ℓ *
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((P1 : ℝ) / (P2 : ℝ)) / Real.log 2)) =
            cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log (((x * P1 : ℕ) : ℝ) / ((3 * P2 : ℕ) : ℝ)) / Real.log 2)) := by
          intro ℓ
          unfold dyadicPhase omegaPhase dyadicFreq
          rw [← cPhase_add_41a, ← cPhase_add_41a, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
            Real.log_div (mul_ne_zero (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hP1_pos.ne')) (mul_ne_zero (by norm_num) (by exact_mod_cast hP2_pos.ne')),
            Real.log_div (by exact_mod_cast hP1_pos.ne') (by exact_mod_cast hP2_pos.ne'),
            Real.log_mul (by exact_mod_cast hx_pos.ne') (by exact_mod_cast hP1_pos.ne'),
            Real.log_mul (by norm_num) (by exact_mod_cast hP2_pos.ne')]
          congr 1; ring
        change Tendsto (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            dyadicPhase ℓ (x : ℝ) * omegaPhase ℓ *
              cPhase (2 * Real.pi * (ℓ : ℝ) * (Real.log ((P1 : ℝ) / (P2 : ℝ)) / Real.log 2)))
          atTop (nhds (if (∀ p, f p ≠ 1) ∧ x = 3 * P2 then (1 : ℂ) else 0))
        simp_rw [hrew]
        by_cases hcond : (∀ p, f p ≠ 1) ∧ x = 3 * P2
        · have hS1_e : S1 = ∅ := by ext p; simp [S1, hcond.1 p]
          have hP1_1 : P1 = 1 := by dsimp [P1]; rw [hS1_e, Finset.prod_empty]
          have hxp : x * P1 = 3 * P2 := by rw [hP1_1, mul_one, hcond.2]
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h, hxp, div_self (by positivity : ((3 * P2 : ℕ) : ℝ) ≠ 0),
            Real.log_one, zero_div]
          simp_rw [mul_zero, cPhase_zero_41a]
          have hconst : (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
              ∑ _ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℂ)) = fun _ => 1 := by
            funext L
            rw [Finset.sum_const, card_Icc_neg_41a, nsmul_eq_mul, mul_one,
              one_div_mul_cancel (by exact_mod_cast (show (2 * L + 1 : ℕ) ≠ 0 by omega))]
          rw [hconst]; exact tendsto_const_nhds
        · rw [ite_eq_right_iff.mpr fun h => absurd h hcond]
          refine cesaroMean_cPhase_tendsto_zero_41a
            (distToInt_log2_pos_of_ne_two_pow_41a (Nat.mul_pos hx_pos hP1_pos) (by positivity) fun k => ?_)
          have hne : x * P1 ≠ 3 * P2 := by
            intro heq
            have hall : ∀ p, f p ≠ 1 := by
              intro p hp1
              have hprime := (hP p.1 p.2).1
              have hdvd : p.1 ∣ 3 * P2 := by
                rw [← heq]; exact dvd_mul_of_dvd_right
                  (Finset.dvd_prod_of_mem (fun q : { q // q ∈ P } => q.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1⟩)) x
              rcases hprime.dvd_mul.mp hdvd with h3 | hP2d
              · have := (Nat.prime_three.dvd_iff_eq hprime.ne_one).mp h3
                have := (hP p.1 p.2).2; omega
              · obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_41a hprime S2 (fun q => q.1) hP2d
                have hqeq : q = p := Subtype.ext (((hP q.1 q.2).1.dvd_iff_eq hprime.ne_one).mp hqp)
                have hq2 : f q = 2 := (Finset.mem_filter.mp hq).2
                rw [hqeq, hp1] at hq2; exact absurd hq2 (by decide)
            have hS1_e : S1 = ∅ := by ext p; simp [S1, hall p]
            have hP1_1 : P1 = 1 := by dsimp [P1]; rw [hS1_e, Finset.prod_empty]
            rw [hP1_1, mul_one] at heq
            exact hcond ⟨hall, heq⟩
          have hxP1_odd : (x * P1) % 2 = 1 := by rw [Nat.mul_mod, hxo, hP1_odd]
          have h3P2_odd : (3 * P2) % 2 = 1 := by omega
          constructor
          · intro h
            cases k with
            | zero => simp at h; exact hne h
            | succ k' =>
              have h2e : (2 ^ (k' + 1) * (3 * P2)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
              have hmod := congrArg (· % 2) h; rw [h2e] at hmod; omega
          · intro h
            cases k with
            | zero => simp at h; exact hne h.symm
            | succ k' =>
              have h2e : (2 ^ (k' + 1) * (x * P1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
              have hmod := congrArg (· % 2) h; rw [h2e] at hmod; omega
      have hsum := tendsto_finset_sum_41a Finset.univ fun f _ => (hpart_f f).const_mul
        (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ)
      have heval :
          (∑ f : { p // p ∈ P } → Fin 3,
              (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
                (if (∀ p, f p ≠ 1) ∧ x = 3 * ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
                  then (1 : ℂ) else 0)) =
          ∑ S ∈ P.powerset, if x = 3 * ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0 := by
        have hrew1 : (∑ f : { p // p ∈ P } → Fin 3,
            (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
              (if (∀ p, f p ≠ 1) ∧ x = 3 * ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
                then (1 : ℂ) else 0)) =
            ∑ f ∈ Finset.univ.filter (fun f : { p // p ∈ P } → Fin 3 => ∀ p, f p ≠ 1),
              if x = 3 * ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
              then (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)).card : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hall : ∀ p, f p ≠ 1
          · have hfeq : Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0) =
                Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have h1 := hall p; generalize f p = c at h1 ⊢; fin_cases c <;> simp at h1 ⊢
            rw [hfeq, ite_eq_left_iff.mpr fun h => absurd hall h]
            by_cases hx2 : x = 3 * ∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1
            · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hall, hx2⟩ h, ite_eq_left_iff.mpr fun h => absurd hx2 h, mul_one]
            · rw [ite_eq_right_iff.mpr fun h => False.elim (hx2 h.2), ite_eq_right_iff.mpr fun h => False.elim (hx2 h), mul_zero]
          · rw [ite_eq_right_iff.mpr fun h => False.elim (hall h.1), ite_eq_right_iff.mpr fun h => False.elim (hall h), mul_zero]
        rw [hrew1]
        refine Finset.sum_nbij'
          (fun f => (Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2)).map ⟨Subtype.val, Subtype.val_injective⟩)
          (fun S p => if p.1 ∈ S then 2 else 0)
          ?_ ?_ ?_ ?_ ?_
        · intro f _; rw [Finset.mem_powerset]
          intro a ha; rcases Finset.mem_map.mp ha with ⟨p, _, rfl⟩; exact p.2
        · intro S _; rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun p => by dsimp only; split_ifs <;> decide⟩
        · intro f hf
          have hall : ∀ p, f p ≠ 1 := (Finset.mem_filter.mp hf).2
          funext p
          have hmem : p.1 ∈ (Finset.univ.filter (fun q : { q // q ∈ P } => f q = 2)).map
              ⟨Subtype.val, Subtype.val_injective⟩ ↔ f p = 2 := by simp
          change (if p.1 ∈ (Finset.univ.filter (fun q : { q // q ∈ P } => f q = 2)).map
              ⟨Subtype.val, Subtype.val_injective⟩ then (2 : Fin 3) else 0) = f p
          rw [if_congr hmem rfl rfl]
          have h1 := hall p; generalize f p = c at h1 ⊢; fin_cases c <;> simp at h1 ⊢
        · intro S hS
          rw [Finset.mem_powerset] at hS
          ext a; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨p, hp, rfl⟩; by_contra hna; simp [hna] at hp
          · intro ha; exact ⟨⟨a, hS ha⟩, by simp [ha], rfl⟩
        · intro f _
          rw [Finset.prod_map, Finset.card_map]; rfl
      rw [heval] at hsum
      refine hsum.congr fun L => ?_
      dsimp [Q]
      simp_rw [primeProductPoly_expand_pos_41a hpos]
      have hlhs : ∑ f : { p // p ∈ P } → Fin 3,
            (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
              ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                dyadicPhase ℓ (x : ℝ) * omegaPhase ℓ *
                  cPhase (2 * Real.pi * (ℓ : ℝ) *
                    (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                      ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) =
          ∑ f : { p // p ∈ P } → Fin 3, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (1 / ((2 * L + 1 : ℕ) : ℂ)) * (dyadicPhase ℓ (x : ℝ) * (omegaPhase ℓ *
              ((((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
                cPhase (2 * Real.pi * (ℓ : ℝ) *
                  (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                    ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))))) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      change ∑ f : { p // p ∈ P } → Fin 3,
            (((1 / 2 : ℝ) ^ (Finset.univ.filter (fun p : { p // p ∈ P } => f p ≠ 0)).card : ℝ) : ℂ) *
              ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
                dyadicPhase ℓ (x : ℝ) * omegaPhase ℓ *
                  cPhase (2 * Real.pi * (ℓ : ℝ) *
                    (Real.log (((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 1), p.1 : ℕ) : ℝ) /
                      ((∏ p ∈ Finset.univ.filter (fun p : { p // p ∈ P } => f p = 2), p.1 : ℕ) : ℝ)) / Real.log 2))) = _
      rw [hlhs, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    -- Apply `cesaroMean_zetaResidueLim_mul_tendsto_41a` to `r = 5` (limit `0`) and `r = 3` (limit `(1/3) * ∏ (1 + 1/(2p))`)
    let Pmax : ℕ := 3 * ∏ p ∈ P, p
    have hPmax_ge : ∀ S ∈ P.powerset, 3 * ∏ p ∈ S, p ≤ Pmax := fun S hS => by
      rw [Finset.mem_powerset] at hS
      have hsplit : P = S ∪ (P \ S) := (Finset.union_sdiff_of_subset hS).symm
      have hdisj : Disjoint S (P \ S) := Finset.disjoint_sdiff
      dsimp [Pmax]; rw [hsplit, Finset.prod_union hdisj]
      have hge1 : 1 ≤ ∏ p ∈ P \ S, p := Finset.one_le_prod fun p hp => by
        have := hpos p (Finset.mem_sdiff.mp hp).1; omega
      have : ∏ p ∈ S, p ≤ (∏ p ∈ S, p) * ∏ p ∈ P \ S, p := Nat.le_mul_of_pos_right _ hge1
      omega
    have hZ5 : Tendsto
        (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 5 ℓ) * Q ℓ)
        atTop (nhds 0) := by
      refine cesaroMean_zetaResidueLim_mul_tendsto_41a (by omega) (by omega) (by decide) (by positivity) hQ_bd
        ⟨1, fun N _ => ?_⟩
      have hfin := tendsto_finset_sum_41a (Finset.range N) fun k _ =>
        (hterm_mean (6 * k + 5) (by omega)).const_mul ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ)
      have heval : (∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ S ∈ P.powerset, if 6 * k + 5 = 3 * ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [Finset.sum_eq_zero fun S _ => by rw [ite_eq_right_iff.mpr fun h => by omega], mul_zero]
      rw [heval] at hfin
      refine hfin.congr fun L => ?_
      have hlhs : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ) * Q ℓ) =
          ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (1 / ((2 * L + 1 : ℕ) : ℂ)) * (((1 / ((6 * k + 5 : ℕ) : ℝ) : ℝ) : ℂ) *
              dyadicPhase ℓ ((6 * k + 5 : ℕ) : ℝ) * Q ℓ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hlhs, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_mul, Finset.mul_sum]
    have hZ3 : Tendsto
        (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 3 ℓ) * Q ℓ)
        atTop (nhds ((((1 / 3 : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) : ℝ) : ℂ))) := by
      refine cesaroMean_zetaResidueLim_mul_tendsto_41a (by omega) (by omega) (by decide) (by positivity) hQ_bd
        ⟨Pmax + 1, fun N hN => ?_⟩
      have hfin := tendsto_finset_sum_41a (Finset.range N) fun k _ =>
        (hterm_mean (6 * k + 3) (by omega)).const_mul ((1 / ((6 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ)
      have heval : (∑ k ∈ Finset.range N, ((1 / ((6 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ S ∈ P.powerset, if 6 * k + 3 = 3 * ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0) =
          (((1 / 3 : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) : ℝ) : ℂ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have hlhs : (∑ S ∈ P.powerset, ∑ k ∈ Finset.range N,
            ((1 / ((6 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ) *
              (if 6 * k + 3 = 3 * ∏ p ∈ S, p then (((1 / 2 : ℝ) ^ S.card : ℝ) : ℂ) else 0)) =
            ∑ S ∈ P.powerset, (((1 / 3 : ℝ) * ((1 / ((∏ p ∈ S, p : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ S.card) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_powerset] at hS
          set x := 3 * ∏ p ∈ S, p
          have hodd : (∏ p ∈ S, p) % 2 = 1 := by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s _ ih =>
              have ha := hP a (hS (Finset.mem_cons_self a s))
              have ha_odd : a % 2 = 1 := by rcases ha.1.eq_two_or_odd with h2 | hodd <;> omega
              rw [Finset.prod_cons, Nat.mul_mod, ha_odd, ih (Finset.Subset.trans (Finset.subset_cons _) hS)]
          have hmod : x % 6 = 3 := by dsimp [x]; omega
          have hk_lt : x / 6 < N := by have := hPmax_ge S (Finset.mem_powerset.mpr hS); dsimp [x]; omega
          rw [Finset.sum_eq_single (x / 6)]
          · have hxeq : 6 * (x / 6) + 3 = x := by omega
            simp only [hxeq, ↓reduceIte]; dsimp [x]; push_cast; ring
          · intro k _ hne; simp [show 6 * k + 3 ≠ x by omega]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk_lt))
        rw [hlhs, ← Complex.ofReal_sum, ← Finset.mul_sum]
        congr 2
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Nat.cast_prod, ← Finset.prod_const]
        have hrew : (1 : ℝ) / ∏ x ∈ S, (x : ℝ) = ∏ x ∈ S, ((1 : ℝ) / (x : ℝ)) := by
          rw [one_div, ← Finset.prod_inv_distrib]; simp [one_div]
        rw [hrew, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by ring
      rw [heval] at hfin
      refine hfin.congr fun L => ?_
      have hlhs : ∑ k ∈ Finset.range N, ((1 / ((6 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ) *
            ((1 / ((2 * L + 1 : ℕ) : ℂ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              dyadicPhase ℓ ((6 * k + 3 : ℕ) : ℝ) * Q ℓ) =
          ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (1 / ((2 * L + 1 : ℕ) : ℂ)) * (((1 / ((6 * k + 3 : ℕ) : ℝ) : ℝ) : ℂ) *
              dyadicPhase ℓ ((6 * k + 3 : ℕ) : ℝ) * Q ℓ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [hlhs, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by rw [Finset.sum_mul, Finset.mul_sum]
    have hzero_t : Tendsto (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) * (fullDyadicMellin 0 0 * Q 0)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ L : ℕ, ‖(1 / ((2 * L + 1 : ℕ) : ℂ)) * (fullDyadicMellin 0 0 * Q 0)‖ =
          ‖fullDyadicMellin 0 0 * Q 0‖ / ((2 * L + 1 : ℕ) : ℝ) := fun L => by
        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]; ring
      simp_rw [hbd]
      have h2L : Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
      simpa using tendsto_const_nhds.div_atTop h2L
    have hlim_I0Q := (hZ5.sub hZ3).add hzero_t
    rw [zero_sub, add_zero] at hlim_I0Q
    have hlim_congr : Tendsto
        (fun L : ℕ => (1 / ((2 * L + 1 : ℕ) : ℂ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fullDyadicMellin 0 ℓ * Q ℓ)
        atTop (nhds (-((((1 / 3 : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) : ℝ) : ℂ)))) := by
      refine hlim_I0Q.congr fun L => ?_
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
      have hrew : ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fullDyadicMellin 0 ℓ * Q ℓ =
          (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 5 ℓ) * Q ℓ) -
          (∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (if ℓ = 0 then (0 : ℂ) else zetaResidueLim 3 ℓ) * Q ℓ) +
          fullDyadicMellin 0 0 * Q 0 := by
        have h0eq : fullDyadicMellin 0 0 * Q 0 =
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if ℓ = 0 then fullDyadicMellin 0 0 * Q 0 else 0 := by
          rw [Finset.sum_eq_single (0 : ℤ)]
          · simp
          · intro ℓ _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot h0mem)
        conv_rhs => rw [h0eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases h0 : ℓ = 0
        · subst h0; simp
        · simp only [h0, ↓reduceIte, add_zero]
          rw [fullDyadicMellin_zero_eq_zetaResidue_diff_41a h0]; ring
      rw [hrew]; ring
    have hnorm_t := hlim_congr.norm
    have hupper_t : Tendsto
        (fun L : ℕ => M * ((1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), primeProductPoly P ℓ))
        atTop (nhds M) := by
      simpa using (primeProductPoly_cesaroMean_tendsto_one hP).const_mul M
    have hleM : ‖-((((1 / 3 : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / (2 * (p : ℝ))) : ℝ) : ℂ))‖ ≤ M := by
      refine le_of_tendsto_of_tendsto hnorm_t hupper_t (Eventually.of_forall fun L => ?_)
      dsimp only
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * ‖∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), fullDyadicMellin 0 ℓ * Q ℓ‖
          ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖fullDyadicMellin 0 ℓ * Q ℓ‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), M * primeProductPoly P ℓ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => ?_) (by positivity)
            dsimp [Q]
            rw [norm_mul, norm_mul, omegaPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (primeProductPoly_nonneg P ℓ)]
            exact mul_le_mul_of_nonneg_right (hM ⟨ℓ, rfl⟩) (primeProductPoly_nonneg P ℓ)
        _ = M * ((1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), primeProductPoly P ℓ) := by
            rw [← Finset.mul_sum]; ring
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => by positivity))] at hleM
    linarith
  refine ⟨hI0_unb, fun hW => hI0_unb ?_⟩
  rcases hW with ⟨M, hM⟩
  refine ⟨M + ∑' α : ℝ, |atomicMass α|, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).1
  have hI0_eq : fullDyadicMellin 0 ℓ = twistedHarmonicDefectLim ℓ + atomicFourierCoeff ℓ := by
    linear_combination -hcons
  dsimp only
  rw [hI0_eq]
  exact (norm_add_le _ _).trans (add_le_add (hM ⟨ℓ, rfl⟩) (twisted_spectrum_parseval_energy_bound.1 ℓ))

end Pillar1GeometricBoundaryAndUnboundedness

/-! ## Section 2: Pillar 2 — Uniform Twisted Resonance Across ALL `ℓ ∈ ℤ` on Any Divergent Component -/

section Pillar2UniformTwistedResonance

private theorem syrOdd_zero_41a (x : ℕ) : syrOdd x 0 = x := rfl

private theorem syrOdd_add_41a (x a b : ℕ) : syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_41a (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using
    syrOdd_add_41a x k 1

private theorem syrOdd_odd_41a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) : syrOdd x k % 2 = 1 := by
  induction k with
  | zero => simpa [syrOdd_zero_41a] using hx
  | succ k _ => rw [syrOdd_succ_41a]; exact (syr_spec_41a _).2

private theorem syr_le_two_mul_41a {x : ℕ} (hx : x % 2 = 1) : syr x ≤ 2 * x := by
  have hspec := (syr_spec_41a x).1
  have h2ge : 2 ≤ 2 ^ syrVal x := by
    have hv : 1 ≤ syrVal x := by
      by_contra h0
      have hv0 : syrVal x = 0 := by omega
      rw [hv0, pow_zero, one_mul] at hspec
      have heven : (3 * x + 1) % 2 = 0 := by omega
      have hodd : syr x % 2 = 1 := (syr_spec_41a x).2
      omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ syrVal x := Nat.pow_le_pow_right (by decide) hv
  nlinarith

private theorem syrOdd_le_two_pow_mul_41a {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    syrOdd x k ≤ 2 ^ k * x := by
  induction k with
  | zero => simp [syrOdd_zero_41a]
  | succ k ih =>
    rw [syrOdd_succ_41a]
    calc syr (syrOdd x k) ≤ 2 * syrOdd x k := syr_le_two_mul_41a (syrOdd_odd_41a hx k)
      _ ≤ 2 * (2 ^ k * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * x := by rw [pow_succ']; ring

private theorem inPhaseSliceZ_syrOdd_iff_41a (r : ℕ) (t : ℤ) {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    inPhaseSliceZ r t x ↔ inPhaseSliceZ r (t + (k : ℤ)) (syrOdd x k) := by
  induction k generalizing t with
  | zero => simp [syrOdd_zero_41a]
  | succ k ih =>
    rw [syrOdd_succ_41a, ih t]
    have hstep := inPhaseSliceZ_syr_iff r (t + (k : ℤ)) (syrOdd_odd_41a hx k)
    have hidx : t + (k : ℤ) + 1 = t + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [hidx] at hstep

private theorem divergent_aperiodic_41a {r : ℕ} (hr_odd : r % 2 = 1) (hr_div : IsDivergentOrbit r)
    (t P : ℕ) (hP : 0 < P) : syrOdd (syrOdd r t) P ≠ syrOdd r t := by
  intro hpeq
  have hrep : syrOdd r t = syrOdd r (t + P) := by rw [syrOdd_add_41a, hpeq]
  have hper : ∀ k : ℕ, syrOdd r (t + k * P) = syrOdd r t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, syrOdd_add_41a, ih, ← syrOdd_add_41a, hrep.symm]
  obtain ⟨K₀, hK₀⟩ := (divergent_syrIter_tendsto_atTop.2.1 r hr_odd hr_div).1 (syrOdd r t)
  have hge : K₀ ≤ t + K₀ * P := by nlinarith
  have hlt := hK₀ (t + K₀ * P) hge
  rw [hper K₀] at hlt
  omega

private theorem sourceL1Norm_summable_41a : Summable sourceL1Norm := by
  refine source_l1_first_moment_summable.of_nonneg_of_le sourceL1Norm_nonneg fun m => ?_
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  simpa using mul_le_mul_of_nonneg_right h1 (sourceL1Norm_nonneg m)

/-- Unique signed phase coordinate `t = j_z - k_z : ℤ` of `z` relative to a basepoint `r`
in the same divergent component (`U^{k_z} z = U^{j_z} r`), defaulting to `0` if `z` is not
in the component of `r`. -/
noncomputable def compPhase (r z : ℕ) : ℤ :=
  if h : ∃ t : ℤ, inPhaseSliceZ r t z then Classical.choose h else 0

theorem inDivComp_iff_exists_phase {B : DivComp} {r z : ℕ} (hr : inDivComp B r) :
    inDivComp B z ↔ ∃ t : ℤ, inPhaseSliceZ r t z := by
  constructor
  · intro hz
    rcases hr with ⟨hr_dom, rfl⟩
    obtain ⟨hzo, a, b, hab⟩ := (inDivComp_iff_coalesce (x := ⟨r, hr_dom⟩) (z := z)).mp hz
    exact ⟨(b : ℤ) - (a : ℤ), hzo, a, b, rfl, hab⟩
  · rintro ⟨t, ht⟩
    exact inPhaseSliceZ_inDivComp hr ht

theorem inPhaseSliceZ_compPhase_of_inDivComp {B : DivComp} {r z : ℕ}
    (hr : inDivComp B r) (hz : inDivComp B z) :
    inPhaseSliceZ r (compPhase r z) z := by
  have hex : ∃ t : ℤ, inPhaseSliceZ r t z := (inDivComp_iff_exists_phase hr).mp hz
  unfold compPhase
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem compPhase_eq_of_inPhaseSliceZ {B : DivComp} {r z : ℕ}
    (hr : inDivComp B r) {t : ℤ} (ht : inPhaseSliceZ r t z) :
    compPhase r z = t :=
  inPhaseSliceZ_unique hr (inPhaseSliceZ_compPhase_of_inDivComp hr (inPhaseSliceZ_inDivComp hr ht)) ht

theorem compPhase_syrOdd {B : DivComp} {r z : ℕ}
    (hr : inDivComp B r) (hz : inDivComp B z) (k : ℕ) :
    compPhase r (syrOdd z k) = compPhase r z + (k : ℤ) := by
  have h1 := inPhaseSliceZ_compPhase_of_inDivComp hr hz
  have h2 := (inPhaseSliceZ_syrOdd_iff_41a r (compPhase r z) hz.1.1 k).mp h1
  exact compPhase_eq_of_inPhaseSliceZ hr h2

/-- Laurent amplitude `A_B(r, w) := ∑_{m, z ∈ B} g_m(z) R_∞(z) w^{m + 1 - compPhase r z}`
associated to a divergent component `B` with basepoint `r ∈ B`. -/
noncomputable def compAmplitude (B : DivComp) (r : ℕ) (w : ℂ) : ℂ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if inDivComp B z then
      ((locSource m z * rDiscInf z : ℝ) : ℂ) * w ^ ((m + 1 : ℤ) - compPhase r z)
    else 0

/-- Componentwise atomic Fourier coefficient `μ̂_B(ℓ)` of a divergent component `B`. -/
noncomputable def compFourierCoeff (B : DivComp) (ℓ : ℤ) : ℂ :=
  ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    if inDivComp B z then
      ((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
    else 0

/-- Absolute summability of the component Laurent amplitude `compAmplitude B r w` on the unit
circle `‖w‖ = 1`, dominated row-by-row by `sourceL1Norm m`. -/
theorem compAmplitude_abs_summable (B : DivComp) (r : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      ‖if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * w ^ ((m + 1 : ℤ) - compPhase r z)
        else 0‖) ∧
    (∀ m : ℕ, (∑ z ∈ Finset.range (3 ^ (m + 1)),
      ‖if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * w ^ ((m + 1 : ℤ) - compPhase r z)
        else 0‖) ≤ sourceL1Norm m) := by
  have hle : ∀ m : ℕ, (∑ z ∈ Finset.range (3 ^ (m + 1)),
      ‖if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * w ^ ((m + 1 : ℤ) - compPhase r z)
        else 0‖) ≤ sourceL1Norm m := by
    intro m
    unfold sourceL1Norm
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs
    · rw [norm_mul, norm_zpow, hw, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (rDiscInf_nonneg z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
    · rw [norm_zero]; exact abs_nonneg _
  exact ⟨sourceL1Norm_summable_41a.of_nonneg_of_le
    (fun m => Finset.sum_nonneg fun _ _ => norm_nonneg _) hle, hle⟩

/-- **Pillar 2.1a (`compAmplitude_one_eq_divFlux`):**
At `w = 1`, the Laurent amplitude equals the strictly positive escaping flux:
`A_B(r, 1) = divFlux B > 0`. -/
theorem compAmplitude_one_eq_divFlux (B : DivComp) (r : ℕ) :
    compAmplitude B r 1 = (divFlux B : ℂ) ∧ 0 < divFlux B := by
  refine ⟨?_, divFlux_pos B⟩
  unfold compAmplitude divFlux
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- **Pillar 2.1b (`compFourierCoeff_eq_dyadicPhase_mul_compAmplitude`):**
For every divergent component `B`, representative `r ∈ B`, and integer frequency `ℓ : ℤ`,
the component Fourier coefficient factors identically as
`μ̂_B(ℓ) = Q(r)^{i τ_ℓ} * A_B(r, ω_ℓ)`. -/
theorem compFourierCoeff_eq_dyadicPhase_mul_compAmplitude (B : DivComp) {r : ℕ}
    (hr : inDivComp B r) (ℓ : ℤ) :
    compFourierCoeff B ℓ = dyadicPhase ℓ (bernsteinHeight r) * compAmplitude B r (omegaPhase ℓ) := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hQr_pos : 0 < bernsteinHeight r :=
    div_pos (by exact_mod_cast (show 0 < r by have := hr.1.1; omega))
      (rDiscInf_pos_of_divergent hr.1.1 hr.1.2)
  have hph : ∀ (m z : ℕ), inDivComp B z →
      cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) =
        dyadicPhase ℓ (bernsteinHeight r) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z) := by
    intro m z hz
    have hQz_pos : 0 < bernsteinHeight z :=
      div_pos (by exact_mod_cast (show 0 < z by have := hz.1.1; omega))
        (rDiscInf_pos_of_divergent hz.1.1 hz.1.2)
    have hslice := inPhaseSliceZ_compPhase_of_inDivComp hr hz
    rcases hslice with ⟨_, a, b, hba, hab⟩
    have hQa := bernsteinHeight_iter hz.1.1 hz.1.2 a
    have hQb := bernsteinHeight_iter hr.1.1 hr.1.2 b
    rw [hab] at hQa
    have hQeq : ((3 : ℝ) ^ a / (2 : ℝ) ^ syrValSum z a) * bernsteinHeight z =
        ((3 : ℝ) ^ b / (2 : ℝ) ^ syrValSum r b) * bernsteinHeight r := hQa.symm.trans hQb
    have hlog_eq := congrArg Real.log hQeq
    rw [Real.log_mul (by positivity) hQz_pos.ne', Real.log_mul (by positivity) hQr_pos.ne',
      Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_eq
    have hlogQz : Real.log (bernsteinHeight z) =
        Real.log (bernsteinHeight r) + ((compPhase r z : ℝ)) * Real.log 3 +
          (((syrValSum z a : ℤ) - (syrValSum r b : ℤ) : ℤ) : ℝ) * Real.log 2 := by
      have hbaR : (compPhase r z : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast hba.symm
      rw [hbaR]; push_cast; linarith
    have hfract : cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z) =
        cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhase m z) := by
      unfold atomicPhaseMod1
      have h1 : 2 * Real.pi * (ℓ : ℝ) * Int.fract (atomicPhase m z) =
          2 * Real.pi * (ℓ : ℝ) * atomicPhase m z +
            2 * Real.pi * ((-(ℓ * ⌊atomicPhase m z⌋) : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      rw [h1, cPhase_add_41a, cPhase_two_pi_int_41a, mul_one]
    rw [hfract]
    unfold dyadicPhase omegaPhase
    rw [cPhase_zpow_41a, ← cPhase_add_41a]
    have harg : 2 * Real.pi * (ℓ : ℝ) * atomicPhase m z =
        (dyadicFreq ℓ * Real.log (bernsteinHeight r) +
          (((m + 1 : ℤ) - compPhase r z : ℤ) : ℝ) * (-dyadicFreq ℓ * Real.log 3)) +
          2 * Real.pi * ((ℓ * ((syrValSum z a : ℤ) - (syrValSum r b : ℤ)) : ℤ) : ℝ) := by
      unfold atomicPhase dyadicFreq
      rw [hlogQz]
      push_cast
      field_simp [hlog2]
      ring
    rw [harg, cPhase_add_41a, cPhase_two_pi_int_41a, mul_one]
  unfold compFourierCoeff compAmplitude
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · rw [hph m z hz]; ring
  · ring

private theorem tsum_option_41a {α : Type*} {f : Option α → ℂ} (hf : Summable f) :
    (∑' o : Option α, f o) = f none + ∑' a : α, f (some a) := by
  rw [hf.tsum_eq_add_tsum_ite none]
  congr 1
  symm
  have h1 := (Option.some_injective α).tsum_eq (f := fun o : Option α => if o = none then 0 else f o)
    (fun o ho => by
      cases o with
      | none => simp at ho
      | some a => exact ⟨a, rfl⟩)
  simpa using h1

/-- Componentwise decomposition of the global atomic Fourier spectrum:
`∑'_B ‖μ̂_B(ℓ)‖ < ∞` and `atomicFourierCoeff ℓ = ∑'_{B : DivComp} compFourierCoeff B ℓ`. -/
theorem atomicFourierCoeff_eq_tsum_compFourierCoeff (ℓ : ℤ) :
    Summable (fun B : DivComp => ‖compFourierCoeff B ℓ‖) ∧
    atomicFourierCoeff ℓ = ∑' B : DivComp, compFourierCoeff B ℓ := by
  -- Package `(m, z)` into `ℕ × ℕ` with `φ (m, z) = component of z` (via `Option DivComp`)
  let f : ℕ × ℕ → ℂ := fun p =>
    if p.2 < 3 ^ (p.1 + 1) ∧ p.2 % 2 = 1 ∧ IsDivergentOrbit p.2 then
      ((locSource p.1 p.2 * rDiscInf p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 p.1 p.2)
    else 0
  have hf_row : ∀ m : ℕ, Summable (fun z : ℕ => ‖f (m, z)‖) ∧
      (∑' z : ℕ, ‖f (m, z)‖) ≤ sourceL1Norm m := by
    intro m
    have hsupp : ∀ z : ℕ, z ∉ Finset.range (3 ^ (m + 1)) → ‖f (m, z)‖ = 0 := by
      intro z hz
      rw [Finset.mem_range, not_lt] at hz
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := by intro h; omega
      simp [f, hnot]
    have hs : Summable (fun z : ℕ => ‖f (m, z)‖) := summable_of_ne_finset_zero hsupp
    refine ⟨hs, ?_⟩
    rw [tsum_eq_sum hsupp]
    unfold sourceL1Norm
    refine Finset.sum_le_sum fun z hz => ?_
    dsimp [f]
    split_ifs
    · rw [norm_mul, cPhase_norm_41a, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (rDiscInf_nonneg z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
    · rw [norm_zero]; exact abs_nonneg _
  have hf_norm_prod : Summable (fun p : ℕ × ℕ => ‖f p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hf_row m).1,
        sourceL1Norm_summable_41a.of_nonneg_of_le (fun m => tsum_nonneg fun _ => norm_nonneg _)
          (fun m => (hf_row m).2)⟩
  have hf_prod : Summable f := Summable.of_norm hf_norm_prod
  let g : ℕ × ℕ → Option DivComp := fun p =>
    if h : p.2 % 2 = 1 ∧ IsDivergentOrbit p.2 then
      some (Quotient.mk divCompSetoid ⟨p.2, h⟩)
    else none
  have hfib_sum : ∀ o : Option DivComp, Summable (fun p : { p : ℕ × ℕ // g p = o } => ‖f p.1‖) :=
    fun o => hf_norm_prod.comp_injective Subtype.val_injective
  have hfib_eq_B : ∀ B : DivComp,
      (∑' p : { p : ℕ × ℕ // g p = some B }, f p.1) = compFourierCoeff B ℓ := by
    intro B
    have h1 : (∑' p : { p : ℕ × ℕ // g p = some B }, f p.1) =
        ∑' p : ℕ × ℕ, if g p = some B then f p else 0 := by
      rw [← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | g p = some B })]
      · refine tsum_congr fun p => by simp [p.2]
      · intro p hp; by_contra hnot; apply hp
        have hnot' : g p ≠ some B := hnot
        simp [hnot']
    rw [h1]
    have hind_norm : Summable (fun p : ℕ × ℕ => ‖if g p = some B then f p else 0‖) :=
      hf_norm_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        split_ifs <;> [exact le_rfl; simp]
    have hind_sum : Summable (fun p : ℕ × ℕ => if g p = some B then f p else 0) :=
      Summable.of_norm hind_norm
    rw [hind_sum.tsum_prod' (fun m => Summable.of_norm
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hind_norm |>.1 m))]
    unfold compFourierCoeff
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      rw [Finset.mem_range, not_lt] at hz
      split_ifs with hB
      · have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := by intro h; omega
        simp [f, hnot]
      · rfl]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    by_cases hB : inDivComp B z
    · have hgB : g (m, z) = some B := by
        dsimp [g]; simp only [hB.1.1, hB.1.2, and_self, ↓reduceDIte]; congr 1; exact hB.2
      simp only [hgB, hB, ↓reduceIte, f, hz, hB.1.1, hB.1.2, and_self]
    · have hgne : g (m, z) ≠ some B := by
        intro heq; apply hB
        dsimp [g] at heq
        split_ifs at heq with hdom
        exact ⟨hdom, Option.some.inj heq⟩
      simp [hgne, hB]
  have hfib_none : (∑' p : { p : ℕ × ℕ // g p = none }, f p.1) = 0 := by
    have h0 : ∀ p : { p : ℕ × ℕ // g p = none }, f p.1 = 0 := by
      rintro ⟨⟨m, z⟩, hgn⟩
      dsimp [g] at hgn
      split_ifs at hgn with hdom
      dsimp [f]; simp [hdom]
    simp_rw [h0, tsum_zero]
  have hopt_norm : Summable (fun o : Option DivComp => ∑' p : { p : ℕ × ℕ // g p = o }, ‖f p.1‖) := by
    have hpack := ((Equiv.sigmaFiberEquiv g).summable_iff (f := fun p : ℕ × ℕ => ‖f p‖)).mpr hf_norm_prod
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hpack |>.2
  have hB_norm : Summable (fun B : DivComp => ‖compFourierCoeff B ℓ‖) := by
    have hs := hopt_norm.comp_injective (Option.some_injective DivComp)
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun B => ?_
    rw [← hfib_eq_B B]
    exact norm_tsum_le_tsum_norm (hfib_sum (some B))
  have htotal : atomicFourierCoeff ℓ = ∑' B : DivComp, compFourierCoeff B ℓ := by
    have hleft : atomicFourierCoeff ℓ = ∑' p : ℕ × ℕ, f p := by
      rw [hf_prod.tsum_prod' (fun m => Summable.of_norm (hf_row m).1)]
      unfold atomicFourierCoeff
      refine tsum_congr fun m => ?_
      rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
        rw [Finset.mem_range, not_lt] at hz
        have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := by intro h; omega
        simp [f, hnot]]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_range] at hz
      dsimp [f]; simp [hz]
    rw [hleft, ← (Equiv.sigmaFiberEquiv g).tsum_eq f]
    have hsig : Summable (fun x : Σ o : Option DivComp, { p : ℕ × ℕ // g p = o } => f x.2.1) :=
      ((Equiv.sigmaFiberEquiv g).summable_iff (f := f)).mpr hf_prod
    change (∑' x : Σ o : Option DivComp, { p : ℕ × ℕ // g p = o }, f x.2.1) = _
    rw [hsig.tsum_sigma' (fun o => Summable.of_norm (hfib_sum o))]
    have hopt_sum : Summable (fun o : Option DivComp => ∑' p : { p : ℕ × ℕ // g p = o }, f p.1) :=
      Summable.of_norm (hopt_norm.of_nonneg_of_le (fun _ => norm_nonneg _)
        fun o => norm_tsum_le_tsum_norm (hfib_sum o))
    rw [tsum_option_41a hopt_sum, hfib_none, zero_add]
    exact tsum_congr hfib_eq_B
  exact ⟨hB_norm, htotal⟩

/-- **Pillar 2.2a (`phaseMass_diff_eq_tsum_source`):**
Exact Test-20 identity equating each phase-slice mass difference `P_B(-j - 1) - P_B(-j)`
to the exact coefficient of `w^j` in `A_B(r, w)`. -/
theorem phaseMass_diff_eq_tsum_source (B : DivComp) {r : ℕ} (hr : inDivComp B r) (j : ℤ) :
    phaseMass B r (-j - 1) - phaseMass B r (-j) =
      ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0 := by
  obtain ⟨β, hβ_pos, hdom⟩ := syrDensity_le_two_div_beta_mul_syrLimit
  have hF_pos : 0 < divFlux B := divFlux_pos B
  -- Define `n(t) = (t + j).toNat` for large `t : ℕ` so `(n : ℤ) = t + j` and `n ≥ 1`.
  let nOf : ℕ → ℕ := fun t => ((t : ℤ) + j).toNat
  have hT0 : ∃ T₀ : ℕ, ∀ t ≥ T₀,
      1 ≤ nOf t ∧ ((nOf t : ℤ) = (t : ℤ) + j) ∧ syrOdd r t < 3 ^ nOf t := by
    have h23 : Tendsto (fun t : ℕ => ((2 : ℝ) / 3) ^ t * ((r : ℝ) * (3 : ℝ) ^ (-j))) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ) / 3 < 1)).mul_const
        ((r : ℝ) * (3 : ℝ) ^ (-j))
    have hev := (Metric.tendsto_atTop.mp h23) 1 one_pos
    rcases hev with ⟨T₁, hT₁⟩
    refine ⟨max T₁ (Int.toNat (1 - j) + 1), fun t ht => ?_⟩
    have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : Int.toNat (1 - j) + 1 ≤ t := le_trans (le_max_right _ _) ht
    have hn_ge1 : 1 ≤ nOf t := by dsimp [nOf]; omega
    have hn_eq : (nOf t : ℤ) = (t : ℤ) + j := by dsimp [nOf]; omega
    have hdist := hT₁ t ht1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hlt_real : (2 : ℝ) ^ t * (r : ℝ) < (3 : ℝ) ^ nOf t := by
      have hpow_z : (3 : ℝ) ^ (nOf t) = (3 : ℝ) ^ t * (3 : ℝ) ^ j := by
        rw [← zpow_natCast (3 : ℝ) (nOf t), hn_eq, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      rw [hpow_z]
      have h3t : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
      have h3j : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
      have h3nj : (3 : ℝ) ^ (-j) = ((3 : ℝ) ^ j)⁻¹ := zpow_neg (3 : ℝ) j
      rw [div_pow, h3nj] at hdist
      have hmul := mul_lt_mul_of_pos_right hdist (mul_pos h3t h3j)
      have hlhs : (2 : ℝ) ^ t / (3 : ℝ) ^ t * ((r : ℝ) * ((3 : ℝ) ^ j)⁻¹) * ((3 : ℝ) ^ t * (3 : ℝ) ^ j) =
          (2 : ℝ) ^ t * (r : ℝ) := by
        field_simp [h3t.ne', h3j.ne']
      linarith
    have hlt_nat : 2 ^ t * r < 3 ^ nOf t := by exact_mod_cast hlt_real
    exact ⟨hn_ge1, hn_eq, lt_of_le_of_lt (syrOdd_le_two_pow_mul_41a hr.1.1 t) hlt_nat⟩
  rcases hT0 with ⟨T₀, hT₀⟩
  -- For every `t ≥ T₀`, split `P_B(-j-1) - P_B(-j) = Ext_t + Src_t`.
  let Src : ℕ → ℝ := fun n =>
    ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0
  have hrow_sum : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0) := by
    refine Summable.of_norm (sourceL1Norm_summable_41a.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold sourceL1Norm
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
    · rw [abs_zero]; exact abs_nonneg _
  have hSrc_lim : Tendsto (fun t : ℕ => Src (nOf t)) atTop
      (nhds (∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0)) := by
    have hn_top : Tendsto nOf atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ⟨b + Int.toNat (-j) + 1, fun t ht => ?_⟩
      dsimp [nOf]; omega
    exact hrow_sum.hasSum.tendsto_sum_nat.comp hn_top
  -- Exact decomposition for `t ≥ T₀`
  have hsplit_t : ∀ t ≥ T₀,
      |(phaseMass B r (-j - 1) - phaseMass B r (-j)) - Src (nOf t)| ≤
        ((4 / β) * divFlux B) * (1 - nuWeight B r (t : ℤ) (syrOdd r t)) := by
    intro t ht
    obtain ⟨hn_ge1, hn_eq, hrt_lt⟩ := hT₀ t ht
    set n := nOf t
    have hs1 := phaseMass_sub_nat_hasSum B hr (t : ℤ) (n + 1)
    have hs0 := phaseMass_sub_nat_hasSum B hr (t : ℤ) n
    have hidx1 : (t : ℤ) - ((n + 1 : ℕ) : ℤ) = -j - 1 := by omega
    have hidx0 : (t : ℤ) - (n : ℤ) = -j := by omega
    rw [hidx1] at hs1; rw [hidx0] at hs0
    have hdiff_has : HasSum (fun y : ℕ =>
        if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * syrRecipDiff n y else 0)
        (phaseMass B r (-j - 1) - phaseMass B r (-j)) := by
      refine (hs1.sub hs0).congr_fun fun y => ?_
      by_cases hy : inPhaseSliceZ r (t : ℤ) y
      · simp only [hy, ↓reduceIte]
        have hy_in : inDivComp B y := inPhaseSliceZ_inDivComp hr hy
        unfold divWeight syrRecipDiff syrDiff
        simp only [hy_in, hy.1, ↓reduceIte]
        ring
      · simp [hy]
    -- Each `m < n` source term has finite support in `y`, so we can sum it directly!
    have hsrc_has : ∀ m ∈ Finset.range n,
        HasSum (fun y : ℕ =>
          if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * discPushIter (n - 1 - m) (locSource m) y else 0)
          (∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0) := by
      intro m hm
      rw [Finset.mem_range] at hm
      set k := n - 1 - m
      have hpush : ∀ y : ℕ, discPushIter k (locSource m) y =
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if z % 2 = 1 ∧ syrOdd z k = y then rDiscProd z k * locSource m z else 0 := fun y =>
        discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
          (fun z hz => locSource_eq_zero_of_even hz) k y
      have hfin_supp : ∀ y : ℕ, y ∉ Finset.range (2 ^ k * 3 ^ (m + 1)) →
          (if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * discPushIter k (locSource m) y else 0) = 0 := by
        intro y hy
        rw [Finset.mem_range, not_lt] at hy
        split_ifs with hyt
        · rw [hpush y]
          have h0 : (∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z k = y then rDiscProd z k * locSource m z else 0) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            rw [Finset.mem_range] at hz
            split_ifs with hzk
            · exfalso
              have hle := syrOdd_le_two_pow_mul_41a hzk.1 k
              have h2p : 0 < 2 ^ k := by positivity
              have hlt : syrOdd z k < 2 ^ k * 3 ^ (m + 1) := lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hz h2p)
              omega
            · rfl
          rw [h0, mul_zero]
        · rfl
      have hsumm_y : Summable (fun y : ℕ =>
          if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * discPushIter k (locSource m) y else 0) :=
        summable_of_ne_finset_zero hfin_supp
      have htsum_eq : (∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * discPushIter k (locSource m) y else 0) =
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j then locSource m z * rDiscInf z else 0 := by
        rw [tsum_eq_sum hfin_supp]
        have hrew : ∀ y ∈ Finset.range (2 ^ k * 3 ^ (m + 1)),
            (if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * discPushIter k (locSource m) y else 0) =
            ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inPhaseSliceZ r (t : ℤ) y ∧ z % 2 = 1 ∧ syrOdd z k = y then
                rDiscInf y * (rDiscProd z k * locSource m z)
              else 0 := by
          intro y _
          split_ifs with hyt
          · rw [hpush y, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z % 2 = 1 ∧ syrOdd z k = y
            · simp [hyt, hz]
            · simp [hz]
          · refine (Finset.sum_eq_zero fun z _ => by simp [hyt]).symm
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [Finset.mem_range] at hz
        by_cases hzo : z % 2 = 1
        · have hlt_zk : syrOdd z k < 2 ^ k * 3 ^ (m + 1) := by
            have hle := syrOdd_le_two_pow_mul_41a hzo k
            have h2p : 0 < 2 ^ k := by positivity
            exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hz h2p)
          rw [Finset.sum_eq_single (syrOdd z k)]
          · simp only [hzo, and_true]
            have hiff : inPhaseSliceZ r (t : ℤ) (syrOdd z k) ↔
                inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j := by
              have hshift := inPhaseSliceZ_syrOdd_iff_41a r ((m + 1 : ℤ) - j) hzo k
              have hidx : (m + 1 : ℤ) - j + (k : ℤ) = (t : ℤ) := by dsimp [k]; omega
              rw [hidx] at hshift
              rw [← hshift]
              constructor
              · intro hs
                exact ⟨inPhaseSliceZ_inDivComp hr hs, by rw [compPhase_eq_of_inPhaseSliceZ hr hs]; ring⟩
              · rintro ⟨hzB, hph⟩
                have hph_eq : compPhase r z = (m + 1 : ℤ) - j := by linarith
                rw [← hph_eq]
                exact inPhaseSliceZ_compPhase_of_inDivComp hr hzB
            by_cases h1 : inPhaseSliceZ r (t : ℤ) (syrOdd z k)
            · have h2 := hiff.mp h1
              simp only [h1, h2.1, h2.2, and_self, ↓reduceIte]
              have hR := rDiscInf_eq_rDiscProd_mul z k
              rw [hR]; ring
            · have h2 : ¬ (inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j) := fun h => h1 (hiff.mpr h)
              simp [h1, h2]
          · intro y _ hne
            have hne' : syrOdd z k ≠ y := hne.symm
            simp [hne']
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hlt_zk))
        · have hnotB : ¬ (inDivComp B z ∧ (m + 1 : ℤ) - compPhase r z = j) := fun h => hzo h.1.1.1
          simp only [hnotB, ↓reduceIte]
          exact Finset.sum_eq_zero fun y _ => by simp [hzo]
      rw [← htsum_eq]
      exact hsumm_y.hasSum
    have hSrc_has : HasSum (fun y : ℕ =>
        if inPhaseSliceZ r (t : ℤ) y then
          rDiscInf y * ∑ m ∈ Finset.range n, discPushIter (n - 1 - m) (locSource m) y
        else 0) (Src n) := by
      have h1 := hasSum_sum hsrc_has
      refine h1.congr_fun fun y => ?_
      split_ifs with hyt
      · rw [Finset.mul_sum]
      · simp
    have hext_has : HasSum (fun y : ℕ =>
        if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0)
        ((phaseMass B r (-j - 1) - phaseMass B r (-j)) - Src n) := by
      refine (hdiff_has.sub hSrc_has).congr_fun fun y => ?_
      split_ifs with hyt
      · rw [syrRecipDiff_decomp n y]; ring
      · ring
    -- Bound the `extCut n y` sum by `(4 / β) * F_B * (1 - ν_t(r_t))`!
    have hnu_has := (h_weighted_flow_pushforward_and_ray_concentration B hr).1 (t : ℤ)
    have hnu_sub : HasSum (fun y : ℕ => if y = syrOdd r t then (0 : ℝ) else nuWeight B r (t : ℤ) y)
        (1 - nuWeight B r (t : ℤ) (syrOdd r t)) := by
      have hsingle : HasSum (fun y : ℕ => if y = syrOdd r t then nuWeight B r (t : ℤ) y else 0)
          (nuWeight B r (t : ℤ) (syrOdd r t)) :=
        (hasSum_ite_eq (syrOdd r t) (nuWeight B r (t : ℤ) (syrOdd r t))).congr_fun fun y => by
          split_ifs with h <;> [rw [h]; rfl]
      refine (hnu_has.sub hsingle).congr_fun fun y => ?_
      split_ifs <;> ring
    have hdom_has : HasSum (fun y : ℕ =>
        ((4 / β) * divFlux B) * (if y = syrOdd r t then (0 : ℝ) else nuWeight B r (t : ℤ) y))
        (((4 / β) * divFlux B) * (1 - nuWeight B r (t : ℤ) (syrOdd r t))) :=
      hnu_sub.mul_left ((4 / β) * divFlux B)
    have hpt : ∀ y : ℕ,
        |if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0| ≤
          ((4 / β) * divFlux B) * (if y = syrOdd r t then (0 : ℝ) else nuWeight B r (t : ℤ) y) := by
      intro y
      by_cases hy_eq : y = syrOdd r t
      · subst hy_eq
        simp only [↓reduceIte, mul_zero]
        split_ifs with hyt
        · unfold extCut
          have hnot : ¬ 3 ^ n ≤ syrOdd r t := not_le.mpr hrt_lt
          simp [hnot]
        · simp
      · simp only [hy_eq, ↓reduceIte]
        by_cases hyt : inPhaseSliceZ r (t : ℤ) y
        · simp only [hyt, ↓reduceIte]
          have hy_in : inDivComp B y := inPhaseSliceZ_inDivComp hr hyt
          have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by have := hyt.1; omega)
          have hnu_eq : ((4 / β) * divFlux B) * nuWeight B r (t : ℤ) y =
              (4 / β) * (divWeight B y * syrLimit y) := by
            unfold nuWeight; simp only [hyt, ↓reduceIte]
            field_simp [hF_pos.ne']
          rw [hnu_eq]
          have habs_ext : |rDiscInf y * extCut n y| ≤ divWeight B y * |syrDensity (n + 1) y - syrDensity n y| := by
            unfold extCut syrRecipDiff syrDiff divWeight
            simp only [hyt.1, hy_in, ↓reduceIte]
            split_ifs
            · rw [abs_mul, abs_div, abs_of_nonneg (rDiscInf_nonneg y), abs_of_pos hy_pos]
              ring_nf; exact le_rfl
            · rw [mul_zero, abs_zero]
              exact mul_nonneg (div_nonneg (rDiscInf_nonneg y) hy_pos.le) (abs_nonneg _)
          have hdiff_le : |syrDensity (n + 1) y - syrDensity n y| ≤ (4 / β) * syrLimit y := by
            have h1 := hdom (n + 1) (by omega) y hyt.1
            have h2 := hdom n hn_ge1 y hyt.1
            have hnn1 := syrDensity_nonneg (n + 1) y
            have hnn2 := syrDensity_nonneg n y
            have hlim_nn : 0 ≤ (2 / β) * syrLimit y := le_trans hnn2 h2
            have h4eq : (4 / β) * syrLimit y = (2 / β) * syrLimit y + (2 / β) * syrLimit y := by ring
            rw [h4eq, abs_le]
            constructor <;> linarith
          calc |rDiscInf y * extCut n y|
              ≤ divWeight B y * |syrDensity (n + 1) y - syrDensity n y| := habs_ext
            _ ≤ divWeight B y * ((4 / β) * syrLimit y) :=
                mul_le_mul_of_nonneg_left hdiff_le (divWeight_nonneg B y)
            _ = (4 / β) * (divWeight B y * syrLimit y) := by ring
        · simp only [hyt, ↓reduceIte, abs_zero]
          unfold nuWeight; simp [hyt]
    have habs_sum : Summable (fun y : ℕ =>
        |if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0|) :=
      hdom_has.summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    have habs_norm : Summable (fun y : ℕ =>
        ‖if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0‖) :=
      habs_sum.congr fun _ => (Real.norm_eq_abs _).symm
    rw [← hext_has.tsum_eq]
    calc |∑' y : ℕ, if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0|
        ≤ ∑' y : ℕ, |if inPhaseSliceZ r (t : ℤ) y then rDiscInf y * extCut n y else 0| :=
          by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
      _ ≤ ∑' y : ℕ, ((4 / β) * divFlux B) * (if y = syrOdd r t then (0 : ℝ) else nuWeight B r (t : ℤ) y) :=
          habs_sum.tsum_le_tsum hpt hdom_has.summable
      _ = ((4 / β) * divFlux B) * (1 - nuWeight B r (t : ℤ) (syrOdd r t)) := hdom_has.tsum_eq
  -- Pass to the limit `t → ∞`: `1 - ν_t(r_t) → 0` by Wave 36A ray concentration!
  have hnu_lim : Tendsto (fun t : ℕ => ((4 / β) * divFlux B) * (1 - nuWeight B r (t : ℤ) (syrOdd r t)))
      atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (h_weighted_flow_pushforward_and_ray_concentration B hr).2.2
    rw [sub_self] at h1
    simpa using h1.const_mul ((4 / β) * divFlux B)
  have hconst_lim : Tendsto (fun t : ℕ => Src (nOf t)) atTop
      (nhds (phaseMass B r (-j - 1) - phaseMass B r (-j))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hnu_lim) ε hε
    refine ⟨max T₀ T₁, fun t ht => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hle := hsplit_t t (le_trans (le_max_left _ _) ht)
    have hlt := hT₁ t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hle1 : nuWeight B r (t : ℤ) (syrOdd r t) ≤ 1 := by
        have hhas := (h_weighted_flow_pushforward_and_ray_concentration B hr).1 (t : ℤ)
        have hle' := hhas.summable.le_tsum (syrOdd r t) fun y _ => by
          unfold nuWeight; split_ifs with hyt
          · have hlim_nn : 0 ≤ syrLimit y := by
              have h1 := hdom 1 le_rfl y hyt.1
              have hnn := syrDensity_nonneg 1 y
              have h2b : 0 < 2 / β := by positivity
              nlinarith
            exact div_nonneg (mul_nonneg (divWeight_nonneg B y) hlim_nn) hF_pos.le
          · exact le_rfl
        rwa [hhas.tsum_eq] at hle'
      exact mul_nonneg (by positivity) (by linarith))] at hlt
    exact lt_of_le_of_lt hle hlt
  exact tendsto_nhds_unique hconst_lim hSrc_lim

/-- **Pillar 2.2b (`compAmplitude_eq_tsum_phaseMass_diff`):**
Test-20 exact phase-slice difference expansion of the component Laurent amplitude:
`∑'_{j : ℤ} |P_B(-j - 1) - P_B(-j)| < ∞` and
`A_B(r, w) = ∑'_{j : ℤ} (P_B(-j - 1) - P_B(-j)) * w^j` for every `w ∈ ℂ` with `‖w‖ = 1`. -/
theorem compAmplitude_eq_tsum_phaseMass_diff (B : DivComp) {r : ℕ} (hr : inDivComp B r)
    {w : ℂ} (hw : ‖w‖ = 1) :
    Summable (fun j : ℤ => |phaseMass B r (-j - 1) - phaseMass B r (-j)|) ∧
    compAmplitude B r w =
      ∑' j : ℤ, ((phaseMass B r (-j - 1) - phaseMass B r (-j) : ℝ) : ℂ) * w ^ j := by
  let f : ℕ × ℕ → ℂ := fun p =>
    if p.2 < 3 ^ (p.1 + 1) ∧ inDivComp B p.2 then
      ((locSource p.1 p.2 * rDiscInf p.2 : ℝ) : ℂ) * w ^ ((p.1 + 1 : ℤ) - compPhase r p.2)
    else 0
  let φ : ℕ × ℕ → ℤ := fun p => (p.1 + 1 : ℤ) - compPhase r p.2
  have hf_row : ∀ m : ℕ, Summable (fun z : ℕ => ‖f (m, z)‖) ∧
      (∑' z : ℕ, ‖f (m, z)‖) ≤ sourceL1Norm m := by
    intro m
    have hsupp : ∀ z : ℕ, z ∉ Finset.range (3 ^ (m + 1)) → ‖f (m, z)‖ = 0 := by
      intro z hz
      rw [Finset.mem_range, not_lt] at hz
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ inDivComp B z) := fun h => by omega
      simp [f, hnot]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    unfold sourceL1Norm
    refine Finset.sum_le_sum fun z _ => ?_
    dsimp [f]
    split_ifs
    · rw [norm_mul, norm_zpow, hw, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (rDiscInf_nonneg z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
    · rw [norm_zero]; exact abs_nonneg _
  have hf_norm_prod : Summable (fun p : ℕ × ℕ => ‖f p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hf_row m).1,
        sourceL1Norm_summable_41a.of_nonneg_of_le (fun m => tsum_nonneg fun _ => norm_nonneg _)
          (fun m => (hf_row m).2)⟩
  have hf_prod : Summable f := Summable.of_norm hf_norm_prod
  have hfib_sum : ∀ j : ℤ, Summable (fun p : { p : ℕ × ℕ // φ p = j } => ‖f p.1‖) :=
    fun j => hf_norm_prod.comp_injective Subtype.val_injective
  have hfib_eq : ∀ j : ℤ,
      (∑' p : { p : ℕ × ℕ // φ p = j }, f p.1) =
        ((phaseMass B r (-j - 1) - phaseMass B r (-j) : ℝ) : ℂ) * w ^ j := by
    intro j
    have h1 : (∑' p : { p : ℕ × ℕ // φ p = j }, f p.1) =
        ∑' p : ℕ × ℕ, if φ p = j then f p else 0 := by
      rw [← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | φ p = j })]
      · refine tsum_congr fun p => by simp [p.2]
      · intro p hp; by_contra hnot; apply hp
        have hnot' : φ p ≠ j := hnot
        simp [hnot']
    rw [h1]
    have hind_norm : Summable (fun p : ℕ × ℕ => ‖if φ p = j then f p else 0‖) :=
      hf_norm_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        split_ifs <;> [exact le_rfl; simp]
    have hind_sum : Summable (fun p : ℕ × ℕ => if φ p = j then f p else 0) := Summable.of_norm hind_norm
    rw [hind_sum.tsum_prod' (fun m => Summable.of_norm
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hind_norm |>.1 m))]
    rw [phaseMass_diff_eq_tsum_source B hr j, Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      rw [Finset.mem_range, not_lt] at hz
      split_ifs with hφ
      · have hnot : ¬ (z < 3 ^ (m + 1) ∧ inDivComp B z) := fun h => by omega
        simp [f, hnot]
      · rfl]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    dsimp [f, φ]
    by_cases h1 : (m + 1 : ℤ) - compPhase r z = j
    · by_cases hB : inDivComp B z
      · simp [h1, hB, hz]
      · simp [h1, hB, hz]
    · simp [h1]
  have hj_norm : Summable (fun j : ℤ => ∑' p : { p : ℕ × ℕ // φ p = j }, ‖f p.1‖) := by
    have hpack := ((Equiv.sigmaFiberEquiv φ).summable_iff (f := fun p : ℕ × ℕ => ‖f p‖)).mpr hf_norm_prod
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hpack |>.2
  have hdiff_summ : Summable (fun j : ℤ => |phaseMass B r (-j - 1) - phaseMass B r (-j)|) := by
    refine hj_norm.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
    have hnorm_eq : |phaseMass B r (-j - 1) - phaseMass B r (-j)| =
        ‖((phaseMass B r (-j - 1) - phaseMass B r (-j) : ℝ) : ℂ) * w ^ j‖ := by
      rw [norm_mul, norm_zpow, hw, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, ← hfib_eq j]
    exact norm_tsum_le_tsum_norm (hfib_sum j)
  have htotal : compAmplitude B r w =
      ∑' j : ℤ, ((phaseMass B r (-j - 1) - phaseMass B r (-j) : ℝ) : ℂ) * w ^ j := by
    have hleft : compAmplitude B r w = ∑' p : ℕ × ℕ, f p := by
      rw [hf_prod.tsum_prod' (fun m => Summable.of_norm (hf_row m).1)]
      unfold compAmplitude
      refine tsum_congr fun m => ?_
      rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
        rw [Finset.mem_range, not_lt] at hz
        have hnot : ¬ (z < 3 ^ (m + 1) ∧ inDivComp B z) := fun h => by omega
        simp [f, hnot]]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_range] at hz
      dsimp [f]; simp [hz]
    rw [hleft, ← (Equiv.sigmaFiberEquiv φ).tsum_eq f]
    have hsig : Summable (fun x : Σ j : ℤ, { p : ℕ × ℕ // φ p = j } => f x.2.1) :=
      ((Equiv.sigmaFiberEquiv φ).summable_iff (f := f)).mpr hf_prod
    change (∑' x : Σ j : ℤ, { p : ℕ × ℕ // φ p = j }, f x.2.1) = _
    rw [hsig.tsum_sigma' (fun j => Summable.of_norm (hfib_sum j))]
    exact tsum_congr hfib_eq
  exact ⟨hdiff_summ, htotal⟩

/-- **Pillar 2.3 — Uniform Twisted Resonance Across ALL `ℓ ∈ ℤ` (`divergent_ray_uniform_twisted_resonance`):**
Along any divergent ray `r_t = U^t r` (`r ∈ B`), the demodulated twisted trace converges to the
component Laurent amplitude `A_B(r, ω_ℓ)` **uniformly across ALL integer frequencies `ℓ : ℤ`**:
`lim_{t → ∞} sup_{ℓ ∈ ℤ} ‖ω_ℓ^{-t} R_∞(r_t) (H_ℓ(r_t) / r_t) - A_B(r, ω_ℓ)‖ = 0`. -/
theorem divergent_ray_uniform_twisted_resonance (B : DivComp) {r : ℕ} (hr : inDivComp B r) :
    (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ ℓ : ℤ,
      ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
          (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
        compAmplitude B r (omegaPhase ℓ)‖ < ε) ∧
    Tendsto
      (fun t : ℕ =>
        ⨆ ℓ : ℤ,
          ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
              (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
            compAmplitude B r (omegaPhase ℓ)‖)
      atTop (nhds 0) := by
  -- Define the `ℓ`-independent error majorants `E₁(t)` and `E₂(t)`.
  let E1 : ℕ → ℝ := fun t => 6 * ((2 : ℝ) / 3) ^ (Nat.log 3 (syrOdd r t))
  let E2 : ℕ → ℝ := fun t =>
    ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
      if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = syrOdd r t) then |locSource m z| * rDiscInf z else 0
  -- Pointwise uniform bound for every `t : ℕ` and every `ℓ : ℤ`!
  have hpt_bound : ∀ (t : ℕ) (ℓ : ℤ),
      ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
          (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
        compAmplitude B r (omegaPhase ℓ)‖ ≤ E1 t + E2 t := by
    intro t ℓ
    set rt := syrOdd r t
    have hrt_odd : rt % 2 = 1 := syrOdd_odd_41a hr.1.1 t
    have hrt_in : inDivComp B rt := (inDivComp_syrOdd_iff hr.1.1 t).mp hr
    have hrt_pos : 0 < rt := by omega
    have hrt_posR : (0 : ℝ) < (rt : ℝ) := by exact_mod_cast hrt_pos
    have hrt_phase : compPhase r rt = (t : ℤ) := by
      have h0 : compPhase r r = 0 := compPhase_eq_of_inPhaseSliceZ hr ⟨hr.1.1, 0, 0, by omega, rfl⟩
      rw [compPhase_syrOdd hr hr t, h0, zero_add]
    -- Step 1: Express `ω_ℓ^{-t} R_∞(r_t) (H_ℓ(r_t) / r_t)` as a `tsum` over `n : ℕ`.
    have hH_sum : Summable (fun n : ℕ =>
        (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) * ((rDiscInf rt * syrRecipDiff n rt : ℝ) : ℂ)) := by
      have h1 := ((twistedTrace_summable ℓ hrt_odd).1.div_const (rt : ℂ)).mul_left
        ((omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf rt : ℂ))
      refine h1.congr fun n => ?_
      unfold syrRecipDiff syrDiff
      simp only [hrt_odd, ↓reduceIte]
      rw [zpow_sub₀ (omegaPhase_ne_zero ℓ), zpow_natCast, zpow_neg, zpow_natCast]
      push_cast; ring
    have hH_eq : (omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf rt : ℂ) * (twistedTrace ℓ rt / (rt : ℂ)) =
        ∑' n : ℕ, (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) * ((rDiscInf rt * syrRecipDiff n rt : ℝ) : ℂ) := by
      unfold twistedTrace
      rw [← tsum_div_const, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      unfold syrRecipDiff syrDiff
      simp only [hrt_odd, ↓reduceIte]
      rw [zpow_sub₀ (omegaPhase_ne_zero ℓ), zpow_natCast, zpow_neg, zpow_natCast]
      push_cast; ring
    -- Step 2: Split `syrRecipDiff n rt = extCut n rt + ∑_{m < n} discPushIter (n-1-m) (locSource m) rt`.
    let extTerm : ℕ → ℂ := fun n =>
      (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) * ((rDiscInf rt * extCut n rt : ℝ) : ℂ)
    let srcMat : ℕ × ℕ → ℂ := fun p =>
      if p.2 < p.1 then
        (omegaPhase ℓ) ^ ((p.1 : ℤ) - (t : ℤ)) *
          ((rDiscInf rt * discPushIter (p.1 - 1 - p.2) (locSource p.2) rt : ℝ) : ℂ)
      else 0
    -- Key uniqueness: each `(m, z)` hits `rt` at most once (by aperiodicity of `r`)!
    have huniq_hit : ∀ {z k₁ k₂ : ℕ}, syrOdd z k₁ = rt → syrOdd z k₂ = rt → k₁ = k₂ := by
      intro z k₁ k₂ h1 h2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso
        have hper : syrOdd rt (k₂ - k₁) = rt := by
          calc syrOdd rt (k₂ - k₁) = syrOdd (syrOdd z k₁) (k₂ - k₁) := by rw [← h1]
            _ = syrOdd z (k₁ + (k₂ - k₁)) := (syrOdd_add_41a _ _ _).symm
            _ = syrOdd z k₂ := by congr 1; omega
            _ = rt := h2
        exact divergent_aperiodic_41a hr.1.1 hr.1.2 t (k₂ - k₁) (by omega) hper
      · rfl
      · exfalso
        have hper : syrOdd rt (k₁ - k₂) = rt := by
          calc syrOdd rt (k₁ - k₂) = syrOdd (syrOdd z k₂) (k₁ - k₂) := by rw [← h2]
            _ = syrOdd z (k₂ + (k₁ - k₂)) := (syrOdd_add_41a _ _ _).symm
            _ = syrOdd z k₁ := by congr 1; omega
            _ = rt := h1
        exact divergent_aperiodic_41a hr.1.1 hr.1.2 t (k₁ - k₂) (by omega) hper
    -- For each fixed `m : ℕ`, evaluate `∑'_n srcMat (n, m)` and bound `∑'_n ‖srcMat (n, m)‖ ≤ sourceL1Norm m`!
    have hcol_eval : ∀ m : ℕ,
        Summable (fun n : ℕ => ‖srcMat (n, m)‖) ∧
        (∑' n : ℕ, ‖srcMat (n, m)‖) ≤ sourceL1Norm m ∧
        (∑' n : ℕ, srcMat (n, m)) =
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
            else 0 := by
      intro m
      -- Rewrite `srcMat (n, m)` as a finite sum over `z < 3^(m+1)`!
      let cell : ℕ → ℕ → ℂ := fun z n =>
        if m < n ∧ z % 2 = 1 ∧ syrOdd z (n - 1 - m) = rt then
          (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) *
            ((rDiscInf rt * (rDiscProd z (n - 1 - m) * locSource m z) : ℝ) : ℂ)
        else 0
      have hsrc_eq_sum : ∀ n : ℕ, srcMat (n, m) = ∑ z ∈ Finset.range (3 ^ (m + 1)), cell z n := by
        intro n
        dsimp [srcMat]
        split_ifs with hmn
        · rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
              (fun z hz => locSource_eq_zero_of_even hz) (n - 1 - m) rt,
            Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp [cell]
          by_cases hz : z % 2 = 1 ∧ syrOdd z (n - 1 - m) = rt
          · simp [hmn, hz]
          · simp [hz]
        · refine (Finset.sum_eq_zero fun z _ => by simp [cell, hmn]).symm
      have hcell_eval : ∀ z ∈ Finset.range (3 ^ (m + 1)),
          Summable (fun n : ℕ => ‖cell z n‖) ∧
          (∑' n : ℕ, ‖cell z n‖) ≤ |locSource m z| ∧
          (∑' n : ℕ, cell z n) =
            if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
            else 0 := by
        intro z _
        by_cases hhit : z % 2 = 1 ∧ ∃ k : ℕ, syrOdd z k = rt
        · rcases hhit with ⟨hzo, k₀, hk₀⟩
          have hz_in : inDivComp B z := (inDivComp_syrOdd_iff hzo k₀).mpr (hk₀.symm ▸ hrt_in)
          have hph_eq : compPhase r z + (k₀ : ℤ) = (t : ℤ) := by
            rw [← compPhase_syrOdd hr hz_in k₀, hk₀, hrt_phase]
          set n₀ := m + 1 + k₀
          have hsupp : ∀ n : ℕ, n ≠ n₀ → cell z n = 0 := by
            intro n hne
            dsimp [cell]
            split_ifs with hc
            · exfalso
              have hk_eq : n - 1 - m = k₀ := huniq_hit hc.2.2 hk₀
              have : n = n₀ := by omega
              exact hne this
            · rfl
          have hnorm_supp : ∀ n : ℕ, n ≠ n₀ → ‖cell z n‖ = 0 := fun n hne => by rw [hsupp n hne, norm_zero]
          have hs_norm : Summable (fun n : ℕ => ‖cell z n‖) :=
            summable_of_ne_finset_zero (s := {n₀}) fun n hn => hnorm_supp n (Finset.mem_singleton.not.mp hn)
          have hval : cell z n₀ =
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z) := by
            have h1 : m < n₀ := by dsimp [n₀]; omega
            have h2 : n₀ - 1 - m = k₀ := by dsimp [n₀]; omega
            have h3 : (n₀ : ℤ) - (t : ℤ) = (m + 1 : ℤ) - compPhase r z := by dsimp [n₀]; omega
            dsimp [cell]
            simp only [h1, hzo, h2, hk₀, and_self, ↓reduceIte, h3]
            have hR : rDiscInf rt * rDiscProd z k₀ = rDiscInf z := by
              rw [← hk₀, mul_comm, ← rDiscInf_eq_rDiscProd_mul z k₀]
            have hR' : rDiscInf rt * (rDiscProd z k₀ * locSource m z) = locSource m z * rDiscInf z := by
              calc rDiscInf rt * (rDiscProd z k₀ * locSource m z)
                  = (rDiscInf rt * rDiscProd z k₀) * locSource m z := by ring
                _ = rDiscInf z * locSource m z := by rw [hR]
                _ = locSource m z * rDiscInf z := by ring
            rw [hR']; ring
          refine ⟨hs_norm, ?_, ?_⟩
          · rw [tsum_eq_single n₀ hnorm_supp, hval, norm_mul, norm_zpow, omegaPhase_norm, one_zpow,
              mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
            exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
          · rw [tsum_eq_single n₀ hsupp, hval]
            simp only [hz_in, true_and]
            have hex : ∃ k : ℕ, syrOdd z k = rt := ⟨k₀, hk₀⟩
            simp [hex]
        · have h0 : ∀ n : ℕ, cell z n = 0 := by
            intro n; dsimp [cell]
            split_ifs with hc
            · exfalso; exact hhit ⟨hc.2.1, n - 1 - m, hc.2.2⟩
            · rfl
          have hnot : ¬ (inDivComp B z ∧ ∃ k : ℕ, syrOdd z k = rt) := fun h => hhit ⟨h.1.1.1, h.2⟩
          refine ⟨by simp_rw [h0, norm_zero]; exact summable_zero, ?_, ?_⟩
          · simp_rw [h0, norm_zero, tsum_zero]; exact abs_nonneg _
          · simp_rw [h0, tsum_zero]; simp [hnot]
      have hs_norm : Summable (fun n : ℕ => ‖srcMat (n, m)‖) := by
        have hsum_all : Summable (fun n : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)), ‖cell z n‖) :=
          summable_sum fun z hz => (hcell_eval z hz).1
        refine hsum_all.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        rw [hsrc_eq_sum n]; exact norm_sum_le _ _
      refine ⟨hs_norm, ?_, ?_⟩
      · have hsum_all : Summable (fun n : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)), ‖cell z n‖) :=
          summable_sum fun z hz => (hcell_eval z hz).1
        calc (∑' n : ℕ, ‖srcMat (n, m)‖)
            ≤ ∑' n : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), ‖cell z n‖ :=
              hs_norm.tsum_le_tsum (fun n => by rw [hsrc_eq_sum n]; exact norm_sum_le _ _) hsum_all
          _ = ∑ z ∈ Finset.range (3 ^ (m + 1)), ∑' n : ℕ, ‖cell z n‖ :=
              Summable.tsum_finsetSum fun z hz => (hcell_eval z hz).1
          _ ≤ ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| :=
              Finset.sum_le_sum fun z hz => (hcell_eval z hz).2.1
          _ = sourceL1Norm m := rfl
      · simp_rw [hsrc_eq_sum]
        rw [Summable.tsum_finsetSum fun z hz => Summable.of_norm (hcell_eval z hz).1]
        exact Finset.sum_congr rfl fun z hz => (hcell_eval z hz).2.2
    -- Step 3: Fubini on `srcMat` (`∑'_n ∑'_m = ∑'_m ∑'_n`)!
    have hswap_norm : Summable (fun p : ℕ × ℕ => ‖srcMat (p.2, p.1)‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun m => (hcol_eval m).1,
          sourceL1Norm_summable_41a.of_nonneg_of_le (fun m => tsum_nonneg fun _ => norm_nonneg _)
            (fun m => (hcol_eval m).2.1)⟩
    have hprod_norm : Summable (fun p : ℕ × ℕ => ‖srcMat p‖) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖srcMat p‖)).mp hswap_norm
    have hprod_sum : Summable srcMat := Summable.of_norm hprod_norm
    have hrow_sum : ∀ n : ℕ, Summable (fun m : ℕ => srcMat (n, m)) := fun n =>
      Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_norm |>.1 n)
    have hcol_sum : ∀ m : ℕ, Summable (fun n : ℕ => srcMat (n, m)) := fun m =>
      Summable.of_norm (hcol_eval m).1
    have hfub : (∑' n : ℕ, ∑ m ∈ Finset.range n,
          (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) *
            ((rDiscInf rt * discPushIter (n - 1 - m) (locSource m) rt : ℝ) : ℂ)) =
        ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0 := by
      have h1 : (∑' n : ℕ, ∑ m ∈ Finset.range n,
            (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) *
              ((rDiscInf rt * discPushIter (n - 1 - m) (locSource m) rt : ℝ) : ℂ)) =
          ∑' n : ℕ, ∑' m : ℕ, srcMat (n, m) := by
        refine tsum_congr fun n => ?_
        rw [tsum_eq_sum (s := Finset.range n) fun m hm => by
          rw [Finset.mem_range] at hm; simp [srcMat, hm]]
        refine Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm; simp [srcMat, hm]
      rw [h1, ← Summable.tsum_comm' (f := fun n m => srcMat (n, m)) hprod_sum hrow_sum hcol_sum]
      exact tsum_congr fun m => (hcol_eval m).2.2
    -- Step 4: Bound `extTerm` sum (finite support `n ≤ Nat.log 3 rt`) by `E1 t`!
    have hext_supp : ∀ n : ℕ, n ∉ Finset.range (Nat.log 3 rt + 1) → extTerm n = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hlt : rt < 3 ^ n := by
        have h1 : rt < 3 ^ (Nat.log 3 rt + 1) := Nat.lt_pow_succ_log_self (by decide) rt
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hn)
      have hnot : ¬ 3 ^ n ≤ rt := not_le.mpr hlt
      simp [extTerm, extCut, hnot]
    have hext_summ : Summable extTerm := summable_of_ne_finset_zero hext_supp
    have hext_bd : ‖∑' n : ℕ, extTerm n‖ ≤ E1 t := by
      rw [tsum_eq_sum hext_supp]
      set k := Nat.log 3 rt
      have h3k_le : (3 : ℝ) ^ k ≤ (rt : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 3 (by omega : rt ≠ 0)
      have hsum_2 : ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ k := by
        have hgeom : ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n = (2 : ℝ) ^ (k + 1) - 1 := by
          have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (k + 1)
          linarith
        rw [hgeom, pow_succ]; linarith
      calc ‖∑ n ∈ Finset.range (k + 1), extTerm n‖
          ≤ ∑ n ∈ Finset.range (k + 1), ‖extTerm n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range (k + 1), (3 / (rt : ℝ)) * (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun n _ => ?_
            dsimp [extTerm]
            rw [norm_mul, norm_zpow, omegaPhase_norm, one_zpow, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (rDiscInf_nonneg rt)]
            have hle1 : |extCut n rt| ≤ 3 * (2 : ℝ) ^ n / (rt : ℝ) := by
              unfold extCut syrRecipDiff
              simp only [hrt_odd, ↓reduceIte]
              split_ifs
              · rw [abs_div, abs_of_pos hrt_posR]
                exact div_le_div_of_nonneg_right (abs_syrDiff_le n rt) hrt_posR.le
              · rw [abs_zero]; positivity
            calc rDiscInf rt * |extCut n rt|
                ≤ 1 * (3 * (2 : ℝ) ^ n / (rt : ℝ)) :=
                  mul_le_mul (rDiscInf_le_one rt) hle1 (abs_nonneg _) zero_le_one
              _ = (3 / (rt : ℝ)) * (2 : ℝ) ^ n := by ring
        _ = (3 / (rt : ℝ)) * ∑ n ∈ Finset.range (k + 1), (2 : ℝ) ^ n := by rw [← Finset.mul_sum]
        _ ≤ (3 / (rt : ℝ)) * (2 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hsum_2 (by positivity)
        _ = 6 * ((2 : ℝ) ^ k / (rt : ℝ)) := by ring
        _ ≤ 6 * ((2 : ℝ) ^ k / (3 : ℝ) ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3k_le
        _ = E1 t := by dsimp [E1]; rw [div_pow]
    -- Step 5: Combine `extTerm` + missing `(m, z)` terms to get `≤ E1 t + E2 t`!
    have hsrc_outer_sum : Summable (fun n : ℕ => ∑ m ∈ Finset.range n,
        (omegaPhase ℓ) ^ ((n : ℤ) - (t : ℤ)) *
          ((rDiscInf rt * discPushIter (n - 1 - m) (locSource m) rt : ℝ) : ℂ)) := by
      have h1 := hH_sum.sub hext_summ
      refine h1.congr fun n => ?_
      dsimp [extTerm]
      rw [syrRecipDiff_decomp n rt, mul_add, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum,
        mul_add, Finset.mul_sum]
      ring
    have hH_split : (omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf rt : ℂ) * (twistedTrace ℓ rt / (rt : ℂ)) =
        (∑' n : ℕ, extTerm n) +
          ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
              ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
            else 0 := by
      rw [hH_eq, ← hfub, ← hext_summ.tsum_add hsrc_outer_sum]
      refine tsum_congr fun n => ?_
      dsimp [extTerm]
      rw [syrRecipDiff_decomp n rt, mul_add, Finset.mul_sum, Complex.ofReal_add, Complex.ofReal_sum,
        mul_add, Finset.mul_sum]
    have hA_sum : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
        else 0) :=
      Summable.of_norm ((compAmplitude_abs_summable B r (omegaPhase_norm ℓ)).1.of_nonneg_of_le
        (fun _ => norm_nonneg _) fun _ => norm_sum_le _ _)
    have hhit_sum : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
        else 0) := by
      refine Summable.of_norm (sourceL1Norm_summable_41a.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_)
      refine (norm_sum_le _ _).trans ?_
      unfold sourceL1Norm
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · rw [norm_mul, norm_zpow, omegaPhase_norm, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
        exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
      · rw [norm_zero]; exact abs_nonneg _
    have hmiss_eq : (∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0) - compAmplitude B r (omegaPhase ℓ) =
        -(∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0) := by
      unfold compAmplitude
      rw [← hhit_sum.tsum_sub hA_sum, ← tsum_neg]
      refine tsum_congr fun m => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hB : inDivComp B z
      · by_cases hhit : ∃ k : ℕ, syrOdd z k = rt <;> simp [hB, hhit]
      · simp [hB]
    have hE2_summ : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then |locSource m z| * rDiscInf z else 0) := by
      refine sourceL1Norm_summable_41a.of_nonneg_of_le
        (fun m => Finset.sum_nonneg fun z _ => by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (rDiscInf_nonneg z); exact le_rfl])
        fun m => Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
      · exact abs_nonneg _
    have hmiss_bd : ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0‖ ≤ E2 t := by
      have hrow_le : ∀ m : ℕ, ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0‖ ≤
          ∑ z ∈ Finset.range (3 ^ (m + 1)),
            if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then |locSource m z| * rDiscInf z else 0 := by
        intro m
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        split_ifs
        · rw [norm_mul, norm_zpow, omegaPhase_norm, one_zpow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
        · rw [norm_zero]
      have hns : Summable (fun m : ℕ => ‖∑ z ∈ Finset.range (3 ^ (m + 1)),
          if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
            ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
          else 0‖) :=
        hE2_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hrow_le
      exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hrow_le hE2_summ)
    rw [hH_split, add_sub_assoc, hmiss_eq]
    calc ‖(∑' n : ℕ, extTerm n) +
            -(∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
              else 0)‖
        ≤ ‖∑' n : ℕ, extTerm n‖ +
            ‖-(∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
              else 0)‖ := norm_add_le _ _
      _ = ‖∑' n : ℕ, extTerm n‖ +
            ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = rt) then
                ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase r z)
              else 0‖ := by rw [norm_neg]
      _ ≤ E1 t + E2 t := add_le_add hext_bd hmiss_bd
  -- Show `E1 t → 0` and `E2 t → 0` as `t → ∞`!
  have hE1_lim : Tendsto E1 atTop (nhds 0) := by
    have hlog_top : Tendsto (fun t : ℕ => Nat.log 3 (syrOdd r t)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨T, hT⟩ := (divergent_syrIter_tendsto_atTop.2.1 r hr.1.1 hr.1.2).1 (3 ^ b)
      exact ⟨T, fun t ht => Nat.le_log_of_pow_le (by decide) (le_of_lt (hT t ht))⟩
    simpa [E1] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ) / 3 < 1)).comp hlog_top).const_mul 6
  have hE2_lim : Tendsto E2 atTop (nhds 0) := by
    have hdc : Tendsto E2 atTop (nhds (∑' _ : ℕ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence sourceL1Norm_summable_41a (fun m => ?_) ?_
      · -- Every `(m, z)` with `z ∈ B` eventually meets `syrOdd r t`!
        have hev_z : ∀ z ∈ Finset.range (3 ^ (m + 1)),
            ∃ T_z : ℕ, ∀ t ≥ T_z,
              (if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = syrOdd r t) then
                |locSource m z| * rDiscInf z
              else 0) = 0 := by
          intro z _
          by_cases hB : inDivComp B z
          · obtain ⟨_, a, b, _, hab⟩ := inPhaseSliceZ_compPhase_of_inDivComp hr hB
            refine ⟨b, fun t ht => ?_⟩
            have hex : ∃ k : ℕ, syrOdd z k = syrOdd r t := by
              refine ⟨a + (t - b), ?_⟩
              rw [syrOdd_add_41a, hab, ← syrOdd_add_41a, Nat.add_sub_cancel' ht]
            simp [hB, hex]
          · exact ⟨0, fun _ _ => by simp [hB]⟩
        choose T_z hTz using hev_z
        let T_m : ℕ := (Finset.range (3 ^ (m + 1))).attach.sup fun z => T_z z.1 z.2
        have hev0 : ∀ᶠ t : ℕ in atTop,
            (∑ z ∈ Finset.range (3 ^ (m + 1)),
              if inDivComp B z ∧ ¬ (∃ k : ℕ, syrOdd z k = syrOdd r t) then
                |locSource m z| * rDiscInf z
              else 0) = 0 := by
          filter_upwards [eventually_ge_atTop T_m] with t ht
          refine Finset.sum_eq_zero fun z hz => hTz z hz t (le_trans ?_ ht)
          exact Finset.le_sup (f := fun z : { x // x ∈ Finset.range (3 ^ (m + 1)) } => T_z z.1 z.2)
            (Finset.mem_attach _ ⟨z, hz⟩)
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
      · refine Eventually.of_forall fun t m => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact mul_nonneg (abs_nonneg _) (rDiscInf_nonneg z); exact le_rfl])]
        unfold sourceL1Norm
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs
        · exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
        · exact abs_nonneg _
    simpa [tsum_zero] using hdc
  have hE_lim : Tendsto (fun t : ℕ => E1 t + E2 t) atTop (nhds 0) := by
    simpa using hE1_lim.add hE2_lim
  have hE_nonneg : ∀ t : ℕ, 0 ≤ E1 t + E2 t := fun t =>
    add_nonneg (by dsimp [E1]; positivity)
      (tsum_nonneg fun m => Finset.sum_nonneg fun z _ => by
        split_ifs <;> [exact mul_nonneg (abs_nonneg _) (rDiscInf_nonneg z); exact le_rfl])
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hE_lim) ε hε
    refine ⟨T, fun t ht ℓ => ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nonneg t)] at hlt
    exact lt_of_le_of_lt (hpt_bound t ℓ) hlt
  · refine squeeze_zero (fun t => ?_) (fun t => ?_) hE_lim
    · exact Real.iSup_nonneg fun _ => norm_nonneg _
    · exact ciSup_le (hpt_bound t)

end Pillar2UniformTwistedResonance

/-! ## Section 3: Pillar 3 — One-Sided Resonant Target (`liminf_{ℓ ∈ R} Re(S_ℓ) = -F`) & Phase-Free Fejér Energy (`E_L → 0 ↔` Bounded Orbits) -/

section Pillar3ResonantTargetAndFejerEnergy

/-- Resonant frequency set
`R := {ℓ : ℤ | 2 ≤ ℓ ∧ distToInt (ℓ * log 3 / log 2) < 1 / (log (2 + ℓ))^2}`. -/
def resonantFreqSet : Set ℤ :=
  {ℓ : ℤ | 2 ≤ ℓ ∧ distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) < 1 / (Real.log (2 + (ℓ : ℝ))) ^ 2}

/-- Filter of large resonant frequencies `ℓ ∈ R` with `ℓ → ∞`. -/
noncomputable def resonantFilter : Filter ℤ :=
  atTop ⊓ Filter.principal resonantFreqSet

/-- Elementary power-law domination of `Real.log x`: for `0 < x` and `0 < a`,
`Real.log x ≤ (1 / a) * x ^ a`. -/
private theorem log_le_inv_mul_rpow_41a {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ (1 / a) * x ^ a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
  linarith

/-- **Effective Two-Log Irrationality Measure (`distToInt_mul_log2_three_ge_pow_nine`):**
Direct corollary of `EffectiveLinearFormsAndPade.two_log_power_bound_nine`: for every nonzero
integer `j : ℤ`, `distToInt (j * log₂ 3) ≥ (log (4 / 3) / log 2) / |j|^9`. -/
theorem distToInt_mul_log2_three_ge_pow_nine {j : ℤ} (hj : j ≠ 0) :
    (Real.log (4 / 3) / Real.log 2) / ((j.natAbs : ℝ) ^ 9) ≤
      distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_gt : Real.log (2 : ℝ) < Real.log (3 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  set K : ℕ := j.natAbs
  have hK_pos : 0 < K := Int.natAbs_pos.mpr hj
  have hdist_eq : distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) =
      distToInt ((K : ℝ) * (Real.log 3 / Real.log 2)) := by
    rcases Int.natAbs_eq j with hj_pos | hj_neg
    · have : (j : ℝ) = (K : ℝ) := by
        simpa [K] using congrArg (Int.cast : ℤ → ℝ) hj_pos
      rw [this]
    · have : (j : ℝ) = -((K : ℝ)) := by
        simpa [K] using congrArg (Int.cast : ℤ → ℝ) hj_neg
      rw [this, neg_mul, distToInt_neg]
  rw [hdist_eq]
  set x : ℝ := (K : ℝ) * (Real.log 3 / Real.log 2)
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    have hr1 : (1 : ℝ) ≤ Real.log 3 / Real.log 2 := (one_le_div hlog2_pos).mpr hlog3_gt.le
    exact one_le_mul_of_one_le_of_one_le hK1 hr1
  have hm_nonneg : (0 : ℤ) ≤ round x := by
    have hsub : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hlo : (1 / 2 : ℝ) ≤ (round x : ℝ) := by linarith [(abs_le.mp hsub).2]
    have hpos : (0 : ℝ) < (round x : ℝ) := by linarith
    exact_mod_cast hpos.le
  set S : ℕ := (round x).toNat
  have hS_cast : (S : ℝ) = (round x : ℝ) := by
    have h1 : (S : ℤ) = round x := Int.toNat_of_nonneg hm_nonneg
    exact_mod_cast h1
  have htwo := EffectiveLinearFormsAndPade.two_log_power_bound_nine S K hK_pos
  have hrel : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| =
      Real.log 2 * distToInt x := by
    unfold distToInt
    rw [← hS_cast, abs_sub_comm]
    conv_rhs => rw [← abs_of_pos hlog2_pos, ← abs_mul]
    congr 1
    dsimp [x]
    field_simp [hlog2_pos.ne']
  rw [hrel] at htwo
  rw [div_div, div_le_iff₀ (by positivity)]
  have hmul := div_le_div_of_nonneg_right htwo hlog2_pos.le
  have hrewrite : Real.log (4 / 3) / (K : ℝ) ^ 9 / Real.log 2 =
      Real.log (4 / 3) / (Real.log 2 * (K : ℝ) ^ 9) := by ring
  rw [hrewrite, mul_div_cancel_left₀ _ hlog2_pos.ne'] at hmul
  rw [div_le_iff₀ (by positivity)] at hmul
  linarith

/-- Representative odd divergent integer `r_B = (Quotient.out B).1 ∈ B` for each `B : DivComp`. -/
private noncomputable def compRep_41a (B : DivComp) : ℕ :=
  (Quotient.out B).1

private theorem compRep_inDivComp_41a (B : DivComp) : inDivComp B (compRep_41a B) :=
  ⟨(Quotient.out B).2, Quotient.out_eq B⟩

/-- Untwisted flux Fourier sum
`G(ℓ) := ∑'_{B : DivComp} (divFlux B : ℂ) * Q(r_B)^{i τ_ℓ}`. -/
noncomputable def unTwistedFluxFourier (ℓ : ℤ) : ℂ :=
  ∑' B : DivComp, (divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))

/-- Simultaneous resonant alignment: for any finite set `S : Finset DivComp`, any lower threshold
`N : ℤ`, and any `η > 0`, there exists `ℓ ∈ resonantFreqSet` with `N ≤ ℓ` such that
`distToInt (ℓ * log₂ Q(r_B)) < η` for every `B ∈ S`. -/
private theorem exists_resonant_aligning_finset_41a (S : Finset DivComp) (N : ℤ) {η : ℝ} (hη : 0 < η) :
    ∃ ℓ : ℤ, N ≤ ℓ ∧ ℓ ∈ resonantFreqSet ∧
      ∀ B ∈ S, distToInt ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2)) < η := by
  let d : ℕ := S.card + 1
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let θ : Fin d → ℝ := Fin.cases
    (Real.log 3 / Real.log 2)
    (fun i => Real.log (bernsteinHeight (compRep_41a (e i).1)) / Real.log 2)
  let M : ℕ := max 2 N.toNat
  -- Positive separation floor for `1 ≤ k < M` from `two_log_power_bound_nine`
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let δ : ℝ := min η ((Real.log (4 / 3) / Real.log 2) / ((M : ℝ) ^ 9))
  have hδ_pos : 0 < δ := lt_min hη (by positivity)
  -- Choose `Q : ℕ` large enough that `1 / Q < δ` AND `(log (2 + Q^d))^2 < Q`!
  have hQ_ex : ∃ Q : ℕ, 2 ≤ Q ∧ 1 / (Q : ℝ) < δ ∧
      (Real.log (2 + ((Q : ℝ) ^ d))) ^ 2 < (Q : ℝ) := by
    -- Elementary bound: `log (2 + Q^d) ≤ log (3 * Q^d) = log 3 + d * log Q ≤ log 3 + 4 * d * Q^(1/4)`
    -- so `(log (2 + Q^d))^2 ≤ C * Q^(1/2) < Q` once `Q > C^2`!
    let C : ℝ := Real.log 3 + 4 * (d : ℝ)
    have hC_pos : 0 < C := by
      have : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      dsimp [C]; positivity
    let Q₀ : ℕ := max 2 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil (C ^ 4) + 1))
    refine ⟨Q₀, le_max_left _ _, ?_, ?_⟩
    · have hQ1 : (Nat.ceil (1 / δ) + 1 : ℕ) ≤ Q₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      have hQgt : 1 / δ < (Q₀ : ℝ) := by
        have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
        have h2 : ((Nat.ceil (1 / δ) : ℝ) + 1) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ1
        linarith
      have hQpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by dsimp [Q₀]; omega)
      rw [div_lt_iff₀ hQpos]
      have hmul := mul_lt_mul_of_pos_right hQgt hδ_pos
      rw [one_div_mul_cancel hδ_pos.ne'] at hmul
      linarith
    · have hQpos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by dsimp [Q₀]; omega)
      have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (show 1 ≤ Q₀ by dsimp [Q₀]; omega)
      have hQd_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ d := one_le_pow₀ hQ1
      have hlog_le : Real.log (2 + (Q₀ : ℝ) ^ d) ≤ C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by
        have h23 : 2 + (Q₀ : ℝ) ^ d ≤ 3 * (Q₀ : ℝ) ^ d := by linarith
        have h1 : Real.log (2 + (Q₀ : ℝ) ^ d) ≤ Real.log (3 * (Q₀ : ℝ) ^ d) :=
          Real.log_le_log (by positivity) h23
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hlogQ : Real.log (Q₀ : ℝ) ≤ 4 * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by
          have := log_le_inv_mul_rpow_41a hQpos (by norm_num : (0 : ℝ) < 1 / 4)
          linarith
        have hQ14 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hQ1 (by norm_num)
        have hlog3_nn : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
        calc Real.log (2 + (Q₀ : ℝ) ^ d)
            ≤ Real.log 3 + (d : ℝ) * Real.log (Q₀ : ℝ) := h1
          _ ≤ Real.log 3 * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) + (d : ℝ) * (4 * (Q₀ : ℝ) ^ ((1 : ℝ) / 4)) :=
              add_le_add (le_mul_of_one_le_right hlog3_nn hQ14)
                (mul_le_mul_of_nonneg_left hlogQ (Nat.cast_nonneg d))
          _ = C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4) := by dsimp [C]; ring
      have hlog_nn : 0 ≤ Real.log (2 + (Q₀ : ℝ) ^ d) :=
        Real.log_nonneg (by linarith)
      have hsq : (Real.log (2 + (Q₀ : ℝ) ^ d)) ^ 2 ≤ C ^ 2 * Real.sqrt (Q₀ : ℝ) := by
        have h1 : (Real.log (2 + (Q₀ : ℝ) ^ d)) ^ 2 ≤ (C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        have hrp : ((Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (Q₀ : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Q₀ : ℝ) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hQpos.le]
          norm_num
        calc (Real.log (2 + (Q₀ : ℝ) ^ d)) ^ 2
            ≤ (C * (Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := h1
          _ = C ^ 2 * ((Q₀ : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
          _ = C ^ 2 * Real.sqrt (Q₀ : ℝ) := by rw [hrp]
      have hQgt : C ^ 4 < (Q₀ : ℝ) := by
        have h1 : (Nat.ceil (C ^ 4) + 1 : ℕ) ≤ Q₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : C ^ 4 ≤ (Nat.ceil (C ^ 4) : ℝ) := Nat.le_ceil _
        have h3 : ((Nat.ceil (C ^ 4) : ℝ) + 1) ≤ (Q₀ : ℝ) := by exact_mod_cast h1
        linarith
      have hC2_lt : C ^ 2 < Real.sqrt (Q₀ : ℝ) := by
        have h1 : (C ^ 2) ^ 2 < (Q₀ : ℝ) := by linarith
        have := Real.sqrt_lt_sqrt (by positivity) h1
        rwa [Real.sqrt_sq (by positivity)] at this
      have hsqrt_lt : C ^ 2 * Real.sqrt (Q₀ : ℝ) < (Q₀ : ℝ) := by
        calc C ^ 2 * Real.sqrt (Q₀ : ℝ)
            < Real.sqrt (Q₀ : ℝ) * Real.sqrt (Q₀ : ℝ) :=
              mul_lt_mul_of_pos_right hC2_lt (Real.sqrt_pos.mpr hQpos)
          _ = (Q₀ : ℝ) := Real.mul_self_sqrt hQpos.le
      exact lt_of_le_of_lt hsq hsqrt_lt
  rcases hQ_ex with ⟨Q, hQ2, hQ_inv, hQ_log⟩
  obtain ⟨q, hq1, hq_le, hq_approx⟩ := simultaneous_dirichlet_approx_41a (by omega : 1 ≤ Q) θ
  have hq0 := hq_approx 0
  dsimp [θ] at hq0
  have hq_geM : M ≤ q := by
    by_contra hlt
    push Not at hlt
    have hq_ne : (q : ℤ) ≠ 0 := by omega
    have hlow := distToInt_mul_log2_three_ge_pow_nine hq_ne
    have hq_natAbs : (q : ℤ).natAbs = q := Int.natAbs_natCast q
    rw [hq_natAbs, Int.cast_natCast] at hlow
    have hq_leM : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
    have hlow2 : (Real.log (4 / 3) / Real.log 2) / ((M : ℝ) ^ 9) ≤
        distToInt ((q : ℝ) * (Real.log 3 / Real.log 2)) := by
      refine le_trans ?_ hlow
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hq_leM 9)
    have hle_δ : distToInt ((q : ℝ) * (Real.log 3 / Real.log 2)) < δ :=
      lt_of_le_of_lt hq0 hQ_inv
    linarith [min_le_right η ((Real.log (4 / 3) / Real.log 2) / ((M : ℝ) ^ 9))]
  refine ⟨(q : ℤ), by dsimp [M] at hq_geM; omega, ⟨by dsimp [M] at hq_geM; omega, ?_⟩, fun B hB => ?_⟩
  · have hq_leR : (q : ℝ) ≤ (Q : ℝ) ^ d := by exact_mod_cast hq_le
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
    have hlog_pos : 0 < Real.log (2 + (q : ℝ)) := Real.log_pos (by linarith)
    have hlog_le : Real.log (2 + (q : ℝ)) ≤ Real.log (2 + (Q : ℝ) ^ d) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsq_lt : (Real.log (2 + (q : ℝ))) ^ 2 < (Q : ℝ) :=
      lt_of_le_of_lt (pow_le_pow_left₀ hlog_pos.le hlog_le 2) hQ_log
    have h1Q_lt : 1 / (Q : ℝ) < 1 / (Real.log (2 + (q : ℝ))) ^ 2 := by
      exact one_div_lt_one_div_of_lt (pow_pos hlog_pos 2) hsq_lt
    simpa only [Int.cast_natCast] using lt_of_le_of_lt hq0 h1Q_lt
  · set i : Fin S.card := e.symm ⟨B, hB⟩
    have hi := hq_approx i.succ
    have hθi : θ i.succ = Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2 := by
      dsimp [θ, i]; simp
    rw [hθi] at hi
    have hlt_δ : distToInt ((q : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2)) < δ :=
      lt_of_le_of_lt hi hQ_inv
    simpa only [Int.cast_natCast] using lt_of_lt_of_le hlt_δ (min_le_left _ _)

/-- `resonantFilter` is nontrivial (`Filter.NeBot resonantFilter`). -/
theorem resonantFilter_neBot : Filter.NeBot resonantFilter := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set ℤ) ∈ resonantFilter := by rw [hbot]; exact Filter.mem_bot
  unfold resonantFilter at hempty
  rw [Filter.mem_inf_principal, Filter.mem_atTop_sets] at hempty
  rcases hempty with ⟨N, hN⟩
  obtain ⟨ℓ, hℓN, hℓR, _⟩ := exists_resonant_aligning_finset_41a ∅ N one_pos
  exact hN ℓ hℓN hℓR

/-- **Pillar 3.1a (`twistedCutoffConst_tendsto_zero_along_resonant`):**
Along the resonant frequency set `R`, the complex cutoff constant vanishes:
`twistedCutoffConst ℓ → 0` along `resonantFilter`. -/
theorem twistedCutoffConst_tendsto_zero_along_resonant :
    Tendsto twistedCutoffConst resonantFilter (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlog_top : Tendsto (fun ℓ : ℤ => Real.log (2 + (ℓ : ℝ))) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B => ?_
    rw [Filter.eventually_atTop]
    refine ⟨⌈Real.exp B⌉, fun ℓ hℓ => ?_⟩
    have h1 : Real.exp B ≤ (ℓ : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hℓ)
    have h2 : Real.exp B ≤ 2 + (ℓ : ℝ) := by linarith
    calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
      _ ≤ Real.log (2 + (ℓ : ℝ)) := Real.log_le_log (Real.exp_pos B) h2
  have hbound_zero : Tendsto (fun ℓ : ℤ => (66 * Real.pi) / Real.log (2 + (ℓ : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hbound_res : Tendsto (fun ℓ : ℤ => (66 * Real.pi) / Real.log (2 + (ℓ : ℝ))) resonantFilter (nhds 0) :=
    hbound_zero.mono_left inf_le_left
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_res
  unfold resonantFilter
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨2, fun ℓ hℓ hR => ?_⟩
  have hℓ_ne : ℓ ≠ 0 := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show (0 : ℤ) < ℓ by omega)
  have hlog_pos : 0 < Real.log (2 + (ℓ : ℝ)) := Real.log_pos (by linarith)
  have hC := norm_twistedCutoffConst_le hℓ_ne
  rw [abs_of_pos hℓ_pos] at hC
  have hR_lt : distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) < 1 / (Real.log (2 + (ℓ : ℝ))) ^ 2 := hR.2
  calc ‖twistedCutoffConst ℓ‖
      ≤ 66 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * Real.log (2 + (ℓ : ℝ)) := hC
    _ ≤ 66 * Real.pi * (1 / (Real.log (2 + (ℓ : ℝ))) ^ 2) * Real.log (2 + (ℓ : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR_lt.le (by positivity)) hlog_pos.le
    _ = (66 * Real.pi) / Real.log (2 + (ℓ : ℝ)) := by
        rw [sq]; field_simp [hlog_pos.ne']

/-- **Pillar 3.1b (`atomicFourierCoeff_sub_unTwisted_le_eps`):**
Uniform `ω_ℓ → 1` coupling between the full atomic Fourier spectrum `μ̂(ℓ)` and the untwisted
component-flux sum `G(ℓ)`: for every `ε > 0`, there exists `C ≥ 0` such that
`‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ≤ ε + C * ‖1 - omegaPhase ℓ‖` for ALL `ℓ : ℤ`. -/
theorem atomicFourierCoeff_sub_unTwisted_le_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℤ,
      ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ≤ ε + C * ‖1 - omegaPhase ℓ‖ := by
  -- Choose `N₀` so that `2 * ∑_{m ≥ N₀} sourceL1Norm m ≤ ε`!
  have htail : Tendsto (fun N : ℕ => ∑' m : ℕ, sourceL1Norm (m + N)) atTop (nhds 0) := by
    have h1 := sourceL1Norm_summable_41a.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑' m : ℕ, sourceL1Norm m) - ∑ m ∈ Finset.range N, sourceL1Norm m)
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := ∑' m : ℕ, sourceL1Norm m)).sub h1
    refine h2.congr fun N => ?_
    have hsplit := sourceL1Norm_summable_41a.sum_add_tsum_nat_add N
    linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (by linarith)
  have htail_le : ∑' m : ℕ, sourceL1Norm (m + N₀) ≤ ε / 2 := by
    have h := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sourceL1Norm_nonneg _)] at h
    exact h.le
  -- Bound `‖w^k - 1‖ ≤ |k| * ‖1 - w‖` for any `w` with `‖w‖ = 1` and any `k : ℤ`!
  have hzpow_diff : ∀ (w : ℂ) (_ : ‖w‖ = 1) (k : ℤ),
      ‖w ^ k - 1‖ ≤ (k.natAbs : ℝ) * ‖1 - w‖ := by
    intro w hw k
    have hnat : ∀ n : ℕ, ‖w ^ n - 1‖ ≤ (n : ℝ) * ‖1 - w‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : w ^ (n + 1) - 1 = w * (w ^ n - 1) - (1 - w) := by rw [pow_succ']; ring
        rw [hstep]
        calc ‖w * (w ^ n - 1) - (1 - w)‖
            ≤ ‖w * (w ^ n - 1)‖ + ‖1 - w‖ := norm_sub_le _ _
          _ = ‖w ^ n - 1‖ + ‖1 - w‖ := by rw [norm_mul, hw, one_mul]
          _ ≤ (n : ℝ) * ‖1 - w‖ + ‖1 - w‖ := by linarith
          _ = ((n + 1 : ℕ) : ℝ) * ‖1 - w‖ := by push_cast; ring
    rcases Int.natAbs_eq k with hk | hk
    · conv_lhs => rw [hk, zpow_natCast]
      exact hnat k.natAbs
    · have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
      conv_lhs => rw [hk, zpow_neg, zpow_natCast]
      have hrew : (w ^ k.natAbs)⁻¹ - 1 = -(w ^ k.natAbs)⁻¹ * (w ^ k.natAbs - 1) := by
        field_simp [pow_ne_zero k.natAbs hw_ne]; ring
      rw [hrew, norm_mul, norm_neg, norm_inv, norm_pow, hw, one_pow, inv_one, one_mul]
      exact hnat k.natAbs
  -- Finite constant `C` coming from the finitely many `(m, z)` with `m < N₀`, `z < 3^(m+1)`!
  let expBound : ℕ → ℕ → ℝ := fun m z =>
    if h : z % 2 = 1 ∧ IsDivergentOrbit z then
      let B : DivComp := Quotient.mk divCompSetoid ⟨z, h⟩
      (((m + 1 : ℤ) - compPhase (compRep_41a B) z).natAbs : ℝ)
    else 0
  let C : ℝ := ∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)),
    |locSource m z| * expBound m z
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (by dsimp [expBound]; split_ifs <;> positivity), fun ℓ => ?_⟩
  -- Rewrite `unTwistedFluxFourier ℓ` via `compAmplitude B r_B 1 = divFlux B`!
  have hG_summ : Summable (fun B : DivComp =>
      (divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))) := by
    refine Summable.of_norm (divFlux_summable_and_tsum_eq.1.congr fun B => ?_)
    rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (divFlux_pos B)]
  have hμ_summ := (atomicFourierCoeff_eq_tsum_compFourierCoeff ℓ).1
  have hdiff_B : atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ =
      ∑' B : DivComp, dyadicPhase ℓ (bernsteinHeight (compRep_41a B)) *
        (compAmplitude B (compRep_41a B) (omegaPhase ℓ) - compAmplitude B (compRep_41a B) 1) := by
    rw [(atomicFourierCoeff_eq_tsum_compFourierCoeff ℓ).2, unTwistedFluxFourier,
      ← (Summable.of_norm hμ_summ).tsum_sub hG_summ]
    refine tsum_congr fun B => ?_
    rw [compFourierCoeff_eq_dyadicPhase_mul_compAmplitude B (compRep_inDivComp_41a B) ℓ,
      (compAmplitude_one_eq_divFlux B (compRep_41a B)).1]
    ring
  -- Express the `B`-sum directly as a `ℕ × ℕ` sum over `(m, z)`!
  let δTerm : ℕ × ℕ → ℂ := fun p =>
    if h : p.2 < 3 ^ (p.1 + 1) ∧ p.2 % 2 = 1 ∧ IsDivergentOrbit p.2 then
      let B : DivComp := Quotient.mk divCompSetoid ⟨p.2, h.2⟩
      dyadicPhase ℓ (bernsteinHeight (compRep_41a B)) *
        ((locSource p.1 p.2 * rDiscInf p.2 : ℝ) : ℂ) *
        ((omegaPhase ℓ) ^ ((p.1 + 1 : ℤ) - compPhase (compRep_41a B) p.2) - 1)
    else 0
  have hδ_row : ∀ m : ℕ, Summable (fun z : ℕ => ‖δTerm (m, z)‖) ∧
      (∑' z : ℕ, ‖δTerm (m, z)‖) ≤ 2 * sourceL1Norm m := by
    intro m
    have hsupp : ∀ z : ℕ, z ∉ Finset.range (3 ^ (m + 1)) → ‖δTerm (m, z)‖ = 0 := by
      intro z hz
      rw [Finset.mem_range, not_lt] at hz
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => by omega
      simp [δTerm, hnot]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp]
    unfold sourceL1Norm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    dsimp [δTerm]
    split_ifs with h
    · rw [norm_mul, norm_mul, dyadicPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
      have hw2 : ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h.2⟩⟧) z) - 1‖ ≤ 2 := by
        calc ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h.2⟩⟧) z) - 1‖
            ≤ ‖(omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h.2⟩⟧) z)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [norm_zpow, omegaPhase_norm, one_zpow, norm_one]; norm_num
      have hR : |locSource m z| * rDiscInf z ≤ |locSource m z| :=
        mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
      calc (|locSource m z| * rDiscInf z) * ‖(omegaPhase ℓ) ^ _ - 1‖
          ≤ |locSource m z| * 2 := mul_le_mul hR hw2 (norm_nonneg _) (abs_nonneg _)
        _ = 2 * |locSource m z| := by ring
    · rw [norm_zero]; positivity
  have hδ_norm_prod : Summable (fun p : ℕ × ℕ => ‖δTerm p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun m => (hδ_row m).1,
        (sourceL1Norm_summable_41a.mul_left 2).of_nonneg_of_le
          (fun m => tsum_nonneg fun _ => norm_nonneg _) (fun m => (hδ_row m).2)⟩
  have hδ_prod : Summable δTerm := Summable.of_norm hδ_norm_prod
  -- Group `δTerm` by component `g : ℕ × ℕ → Option DivComp` to show `atomicFourierCoeff ℓ - G ℓ = ∑'_p δTerm p`!
  let g : ℕ × ℕ → Option DivComp := fun p =>
    if h : p.2 % 2 = 1 ∧ IsDivergentOrbit p.2 then some (Quotient.mk divCompSetoid ⟨p.2, h⟩) else none
  have hfib_sum : ∀ o : Option DivComp, Summable (fun p : { p : ℕ × ℕ // g p = o } => ‖δTerm p.1‖) :=
    fun o => hδ_norm_prod.comp_injective Subtype.val_injective
  have hfib_eq_B : ∀ B : DivComp,
      (∑' p : { p : ℕ × ℕ // g p = some B }, δTerm p.1) =
        dyadicPhase ℓ (bernsteinHeight (compRep_41a B)) *
          (compAmplitude B (compRep_41a B) (omegaPhase ℓ) - compAmplitude B (compRep_41a B) 1) := by
    intro B
    have h1 : (∑' p : { p : ℕ × ℕ // g p = some B }, δTerm p.1) =
        ∑' p : ℕ × ℕ, if g p = some B then δTerm p else 0 := by
      rw [← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | g p = some B })]
      · refine tsum_congr fun p => by simp [p.2]
      · intro p hp; by_contra hnot; apply hp
        have hnot' : g p ≠ some B := hnot
        simp [hnot']
    rw [h1]
    have hind_norm : Summable (fun p : ℕ × ℕ => ‖if g p = some B then δTerm p else 0‖) :=
      hδ_norm_prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
        split_ifs <;> [exact le_rfl; simp]
    have hind_sum : Summable (fun p : ℕ × ℕ => if g p = some B then δTerm p else 0) :=
      Summable.of_norm hind_norm
    rw [hind_sum.tsum_prod' (fun m => Summable.of_norm
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hind_norm |>.1 m))]
    have hA1 : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * (omegaPhase ℓ) ^ ((m + 1 : ℤ) - compPhase (compRep_41a B) z)
        else 0) :=
      Summable.of_norm ((compAmplitude_abs_summable B (compRep_41a B) (omegaPhase_norm ℓ)).1.of_nonneg_of_le
        (fun _ => norm_nonneg _) fun _ => norm_sum_le _ _)
    have hA0 : Summable (fun m : ℕ => ∑ z ∈ Finset.range (3 ^ (m + 1)),
        if inDivComp B z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * (1 : ℂ) ^ ((m + 1 : ℤ) - compPhase (compRep_41a B) z)
        else 0) :=
      Summable.of_norm ((compAmplitude_abs_summable B (compRep_41a B) norm_one).1.of_nonneg_of_le
        (fun _ => norm_nonneg _) fun _ => norm_sum_le _ _)
    unfold compAmplitude
    rw [← hA1.tsum_sub hA0, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      rw [Finset.mem_range, not_lt] at hz
      split_ifs with hB
      · have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => by omega
        simp [δTerm, hnot]
      · rfl]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz
    by_cases hB : inDivComp B z
    · have hgB : g (m, z) = some B := by
        dsimp [g]; simp only [hB.1.1, hB.1.2, and_self, ↓reduceDIte]; congr 1; exact hB.2
      have hqB : (Quotient.mk divCompSetoid ⟨z, hB.1⟩ : DivComp) = B := hB.2
      simp only [hgB, hB, ↓reduceIte, one_zpow, mul_one]
      dsimp [δTerm]
      have hdom : z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z := ⟨hz, hB.1⟩
      simp only [hdom.1, hdom.2.1, hdom.2.2, and_self, ↓reduceDIte, hqB]
      ring
    · have hgne : g (m, z) ≠ some B := by
        intro heq; apply hB
        dsimp [g] at heq
        split_ifs at heq with hdom
        exact ⟨hdom, Option.some.inj heq⟩
      simp [hgne, hB]
  have hfib_none : (∑' p : { p : ℕ × ℕ // g p = none }, δTerm p.1) = 0 := by
    have h0 : ∀ p : { p : ℕ × ℕ // g p = none }, δTerm p.1 = 0 := by
      rintro ⟨⟨m, z⟩, hgn⟩
      dsimp [g] at hgn
      split_ifs at hgn with hdom
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => hdom h.2
      simp [δTerm, hnot]
    simp_rw [h0, tsum_zero]
  have hdiff_eq_tsum : atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ =
      ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z) := by
    have hopt_norm : Summable (fun o : Option DivComp => ∑' p : { p : ℕ × ℕ // g p = o }, ‖δTerm p.1‖) := by
      have hpack := ((Equiv.sigmaFiberEquiv g).summable_iff (f := fun p : ℕ × ℕ => ‖δTerm p‖)).mpr hδ_norm_prod
      exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp hpack |>.2
    have hopt_sum : Summable (fun o : Option DivComp => ∑' p : { p : ℕ × ℕ // g p = o }, δTerm p.1) :=
      Summable.of_norm (hopt_norm.of_nonneg_of_le (fun _ => norm_nonneg _)
        fun o => norm_tsum_le_tsum_norm (hfib_sum o))
    have h1 : (∑' p : ℕ × ℕ, δTerm p) = atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ := by
      rw [hdiff_B, ← (Equiv.sigmaFiberEquiv g).tsum_eq δTerm]
      have hsig : Summable (fun x : Σ o : Option DivComp, { p : ℕ × ℕ // g p = o } => δTerm x.2.1) :=
        ((Equiv.sigmaFiberEquiv g).summable_iff (f := δTerm)).mpr hδ_prod
      change (∑' x : Σ o : Option DivComp, { p : ℕ × ℕ // g p = o }, δTerm x.2.1) = _
      rw [hsig.tsum_sigma' (fun o => Summable.of_norm (hfib_sum o)), tsum_option_41a hopt_sum,
        hfib_none, zero_add]
      exact tsum_congr hfib_eq_B
    rw [← h1, hδ_prod.tsum_prod' (fun m => Summable.of_norm (hδ_row m).1)]
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      rw [Finset.mem_range, not_lt] at hz
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => by omega
      simp [δTerm, hnot]]
  -- Split `∑'_m` at `N₀`: head `< N₀` is `≤ C * ‖1 - ω_ℓ‖`, tail `≥ N₀` is `≤ 2 * ∑_{m ≥ N₀} sourceL1Norm m ≤ ε`!
  have houter_norm : Summable (fun m : ℕ => ‖∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z)‖) := by
    refine (sourceL1Norm_summable_41a.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    have h1 := (hδ_row m).2
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      rw [Finset.mem_range, not_lt] at hz
      have hnot : ¬ (z < 3 ^ (m + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => by omega
      simp [δTerm, hnot]] at h1
    exact (norm_sum_le _ _).trans h1
  rw [hdiff_eq_tsum, ← (Summable.of_norm houter_norm).sum_add_tsum_nat_add N₀]
  have hhead_le : ‖∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z)‖ ≤
      C * ‖1 - omegaPhase ℓ‖ := by
    calc ‖∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z)‖
        ≤ ∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), ‖δTerm (m, z)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
      _ ≤ ∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)),
            (|locSource m z| * expBound m z) * ‖1 - omegaPhase ℓ‖ := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun z hz => ?_
          rw [Finset.mem_range] at hz
          dsimp [δTerm, expBound]
          split_ifs with h1 h2 h2
          · rw [norm_mul, norm_mul, dyadicPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
            have hR : |locSource m z| * rDiscInf z ≤ |locSource m z| :=
              mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
            have hzp := hzpow_diff (omegaPhase ℓ) (omegaPhase_norm ℓ)
              ((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h1.2⟩⟧) z)
            calc (|locSource m z| * rDiscInf z) * ‖(omegaPhase ℓ) ^ _ - 1‖
                ≤ |locSource m z| * ((((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h1.2⟩⟧) z).natAbs : ℝ) *
                    ‖1 - omegaPhase ℓ‖) := mul_le_mul hR hzp (norm_nonneg _) (abs_nonneg _)
              _ = (|locSource m z| * (((m + 1 : ℤ) - compPhase (compRep_41a ⟦⟨z, h1.2⟩⟧) z).natAbs : ℝ)) *
                    ‖1 - omegaPhase ℓ‖ := by ring
          · exact absurd h1.2 h2
          · exact absurd ⟨hz, h2⟩ h1
          · rw [norm_zero]; simp
      _ = C * ‖1 - omegaPhase ℓ‖ := by
          dsimp [C]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  have htail_bd : ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖ ≤ ε := by
    have hshift : Summable (fun m : ℕ => ‖∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖) :=
      (summable_nat_add_iff N₀).mpr houter_norm
    have h2s : Summable (fun m : ℕ => 2 * sourceL1Norm (m + N₀)) :=
      ((summable_nat_add_iff N₀).mpr sourceL1Norm_summable_41a).mul_left 2
    calc ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖
        ≤ ∑' m : ℕ, ‖∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖ :=
          norm_tsum_le_tsum_norm hshift
      _ ≤ ∑' m : ℕ, 2 * sourceL1Norm (m + N₀) := by
          refine hshift.tsum_le_tsum (fun m => ?_) h2s
          have h1 := (hδ_row (m + N₀)).2
          rw [tsum_eq_sum (s := Finset.range (3 ^ (m + N₀ + 1))) fun z hz => by
            rw [Finset.mem_range, not_lt] at hz
            have hnot : ¬ (z < 3 ^ (m + N₀ + 1) ∧ z % 2 = 1 ∧ IsDivergentOrbit z) := fun h => by omega
            simp [δTerm, hnot]] at h1
          exact (norm_sum_le _ _).trans h1
      _ = 2 * ∑' m : ℕ, sourceL1Norm (m + N₀) := tsum_mul_left
      _ ≤ 2 * (ε / 2) := by linarith
      _ = ε := by ring
  calc ‖(∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z)) +
          ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖
      ≤ ‖∑ m ∈ Finset.range N₀, ∑ z ∈ Finset.range (3 ^ (m + 1)), δTerm (m, z)‖ +
          ‖∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + N₀ + 1)), δTerm (m + N₀, z)‖ := norm_add_le _ _
    _ ≤ C * ‖1 - omegaPhase ℓ‖ + ε := add_le_add hhead_le htail_bd
    _ = ε + C * ‖1 - omegaPhase ℓ‖ := by ring

/-- **Pillar 3.1c (`resonant_twisted_defect_limsup_and_liminf`):**
Along `resonantFilter`, `S_ℓ := twistedTotalDefectLim ℓ` satisfies the exact two-sided resonant
extremal laws
`limsup_{ℓ ∈ R} ‖S_ℓ‖ = F` and `liminf_{ℓ ∈ R} (S_ℓ).re = -F`, where `F = ∑'_B divFlux B`. -/
theorem resonant_twisted_defect_limsup_and_liminf :
    Filter.limsup (fun ℓ : ℤ => ‖twistedTotalDefectLim ℓ‖) resonantFilter = (∑' B : DivComp, divFlux B) ∧
    Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter = -(∑' B : DivComp, divFlux B) := by
  have : Filter.NeBot resonantFilter := resonantFilter_neBot
  set F : ℝ := ∑' B : DivComp, divFlux B
  have hF_nn : 0 ≤ F := tsum_nonneg fun B => (divFlux_pos B).le
  -- Uniform bound `‖G(ℓ)‖ ≤ F` for all `ℓ : ℤ`
  have hG_le : ∀ ℓ : ℤ, ‖unTwistedFluxFourier ℓ‖ ≤ F := by
    intro ℓ
    unfold unTwistedFluxFourier
    have hns : Summable (fun B : DivComp =>
        ‖(divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖) :=
      divFlux_summable_and_tsum_eq.1.congr fun B => by
        rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (divFlux_pos B)]
    exact (norm_tsum_le_tsum_norm hns).trans_eq (tsum_congr fun B => by
      rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (divFlux_pos B)])
  -- Show `S_ℓ + G(ℓ) → 0` along `resonantFilter`!
  have hSG_zero : Tendsto (fun ℓ : ℤ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)
      resonantFilter (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC_nn, hcoupl⟩ := atomicFourierCoeff_sub_unTwisted_le_eps (show 0 < ε / 3 by linarith)
    have hC3_ev : ∀ᶠ ℓ : ℤ in resonantFilter, ‖twistedCutoffConst ℓ‖ < ε / 3 := by
      have h := (Metric.tendsto_nhds.mp twistedCutoffConst_tendsto_zero_along_resonant) (ε / 3) (by linarith)
      exact h.mono fun ℓ hℓ => by simpa [Complex.dist_eq] using hℓ
    -- Along `resonantFilter`, `‖1 - omegaPhase ℓ‖ → 0`!
    have h1om_zero : Tendsto (fun ℓ : ℤ => ‖1 - omegaPhase ℓ‖) resonantFilter (nhds 0) := by
      have hlog_top : Tendsto (fun ℓ : ℤ => (Real.log (2 + (ℓ : ℝ))) ^ 2) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun B => ?_
        rw [Filter.eventually_atTop]
        refine ⟨⌈Real.exp (max B 1)⌉, fun ℓ hℓ => ?_⟩
        have h1 : Real.exp (max B 1) ≤ (ℓ : ℝ) := le_trans (Int.le_ceil _) (by exact_mod_cast hℓ)
        have h2 : max B 1 ≤ Real.log (2 + (ℓ : ℝ)) := by
          calc max B 1 = Real.log (Real.exp (max B 1)) := (Real.log_exp _).symm
            _ ≤ Real.log (2 + (ℓ : ℝ)) := Real.log_le_log (Real.exp_pos _) (by linarith)
        have hge1 : 1 ≤ Real.log (2 + (ℓ : ℝ)) := le_trans (le_max_right _ _) h2
        have hgeB : B ≤ Real.log (2 + (ℓ : ℝ)) := le_trans (le_max_left _ _) h2
        nlinarith
      have hbd : Tendsto (fun ℓ : ℤ => (2 * Real.pi) / (Real.log (2 + (ℓ : ℝ))) ^ 2)
          resonantFilter (nhds 0) :=
        (tendsto_const_nhds.div_atTop hlog_top).mono_left inf_le_left
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbd
      unfold resonantFilter
      rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
      refine ⟨2, fun ℓ hℓ hR => ?_⟩
      have h1 : ‖1 - omegaPhase ℓ‖ = ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1‖ := by
        have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
        rw [norm_sub_rev]
        have hom : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
          unfold omegaPhase dyadicFreq; congr 1; field_simp [hlog2]
        rw [hom, ← cPhase_conj_41a]
        have hconj : starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1) =
            starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) - 1 := by
          simp
        rw [← hconj, Complex.norm_conj]
      rw [h1]
      calc ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) - 1‖
          ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) :=
            norm_cPhase_two_pi_sub_one_le_41a _
        _ ≤ 2 * Real.pi * (1 / (Real.log (2 + (ℓ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hR.2.le (by positivity)
        _ = (2 * Real.pi) / (Real.log (2 + (ℓ : ℝ))) ^ 2 := by ring
    have hom_ev : ∀ᶠ ℓ : ℤ in resonantFilter, C * ‖1 - omegaPhase ℓ‖ < ε / 3 := by
      have h := (Metric.tendsto_nhds.mp (h1om_zero.const_mul C)) (ε / 3) (by linarith)
      exact h.mono fun ℓ hℓ => by
        rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (norm_nonneg _))] at hℓ
        exact hℓ
    filter_upwards [hC3_ev, hom_ev] with ℓ hC3 hom
    rw [Complex.dist_eq, sub_zero]
    have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
    have hrew : twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ =
        twistedCutoffConst ℓ - (atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) := by
      linear_combination -hcons
    rw [hrew]
    have h1 := norm_sub_le (twistedCutoffConst ℓ) (atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)
    have h2 := hcoupl ℓ
    linarith
  -- Boundedness / coboundedness of `‖S_ℓ‖` and `(S_ℓ).re` along `resonantFilter`
  have hnorm_ev_le : ∀ ε > 0, ∀ᶠ ℓ : ℤ in resonantFilter, ‖twistedTotalDefectLim ℓ‖ ≤ F + ε := by
    intro ε hε
    have h := (Metric.tendsto_nhds.mp hSG_zero) ε hε
    refine h.mono fun ℓ hℓ => ?_
    rw [Complex.dist_eq, sub_zero] at hℓ
    have htri : ‖twistedTotalDefectLim ℓ‖ ≤ ‖twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ‖ +
        ‖-unTwistedFluxFourier ℓ‖ := by
      simpa using norm_add_le (twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) (-unTwistedFluxFourier ℓ)
    rw [norm_neg] at htri
    linarith [hG_le ℓ]
  have hre_ev_ge : ∀ ε > 0, ∀ᶠ ℓ : ℤ in resonantFilter, -(F + ε) ≤ (twistedTotalDefectLim ℓ).re := by
    intro ε hε
    refine (hnorm_ev_le ε hε).mono fun ℓ hℓ => ?_
    have h1 : |(twistedTotalDefectLim ℓ).re| ≤ ‖twistedTotalDefectLim ℓ‖ := Complex.abs_re_le_norm _
    linarith [(abs_le.mp h1).1]
  have hre_ev_le : ∀ᶠ ℓ : ℤ in resonantFilter, (twistedTotalDefectLim ℓ).re ≤ F + 1 := by
    refine (hnorm_ev_le 1 one_pos).mono fun ℓ hℓ => ?_
    have h1 : (twistedTotalDefectLim ℓ).re ≤ ‖twistedTotalDefectLim ℓ‖ := Complex.re_le_norm _
    linarith
  -- Frequent alignment lower bound: for every `ε > 0`, frequently `(S_ℓ).re ≤ -(F - ε)` and `F - ε ≤ ‖S_ℓ‖`!
  have hfreq_align : ∀ ε > 0, ∃ᶠ ℓ : ℤ in resonantFilter,
      (twistedTotalDefectLim ℓ).re ≤ -(F - ε) ∧ F - ε ≤ ‖twistedTotalDefectLim ℓ‖ := by
    intro ε hε
    -- Pick finite `S : Finset DivComp` capturing `≥ F - ε / 6` of `F`!
    obtain ⟨S, hS⟩ : ∃ S : Finset DivComp, F - ε / 6 < ∑ B ∈ S, divFlux B := by
      have hhas := divFlux_summable_and_tsum_eq.1.hasSum
      have hev := (Metric.tendsto_nhds.mp hhas) (ε / 6) (by linarith)
      obtain ⟨S, hS⟩ := hev.exists
      rw [Real.dist_eq] at hS
      exact ⟨S, by linarith [(abs_lt.mp hS).1]⟩
    -- Eventual smallness of `‖S_ℓ + G(ℓ)‖ < ε / 3` along `resonantFilter`
    have hSG_ev := (Metric.tendsto_nhds.mp hSG_zero) (ε / 3) (by linarith)
    unfold resonantFilter at hSG_ev
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hSG_ev
    rcases hSG_ev with ⟨N₁, hN₁⟩
    rw [Filter.frequently_iff]
    intro U hU
    unfold resonantFilter at hU
    rw [Filter.mem_inf_principal, Filter.mem_atTop_sets] at hU
    rcases hU with ⟨N₂, hN₂⟩
    -- Choose `η > 0` so that `2π η * F < ε / 3`
    let η : ℝ := ε / (6 * Real.pi * (F + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨ℓ, hℓN, hℓR, hℓ_align⟩ := exists_resonant_aligning_finset_41a S (max N₁ N₂) hη_pos
    refine ⟨ℓ, hN₂ ℓ (le_trans (le_max_right _ _) hℓN) hℓR, ?_⟩
    -- Lower bound `(G(ℓ)).re ≥ F - 2 ε / 3`!
    have hG_re_ge : F - 2 * ε / 3 ≤ (unTwistedFluxFourier ℓ).re := by
      have hG_summ : Summable (fun B : DivComp =>
          (divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))) :=
        Summable.of_norm (divFlux_summable_and_tsum_eq.1.congr fun B => by
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (divFlux_pos B)])
      have hre_eq : (unTwistedFluxFourier ℓ).re =
          ∑' B : DivComp, divFlux B * (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re := by
        unfold unTwistedFluxFourier
        rw [Complex.re_tsum hG_summ]
        refine tsum_congr fun B => ?_
        simp
      rw [hre_eq]
      have hre_summ : Summable (fun B : DivComp =>
          divFlux B * (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) := by
        refine Summable.of_norm (divFlux_summable_and_tsum_eq.1.of_nonneg_of_le
          (fun _ => norm_nonneg _) fun B => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (divFlux_pos B)]
        have hle1 : |(dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re| ≤ 1 := by
          calc |(dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re|
              ≤ ‖dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖ := Complex.abs_re_le_norm _
            _ = 1 := dyadicPhase_norm _ _
        exact mul_le_of_le_one_right (divFlux_pos B).le hle1
      have hdiff_summ : Summable (fun B : DivComp =>
          divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re)) :=
        (divFlux_summable_and_tsum_eq.1.sub hre_summ).congr fun B => by ring
      have hF_sub : F - (∑' B : DivComp, divFlux B * (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) =
          ∑' B : DivComp, divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) := by
        rw [← divFlux_summable_and_tsum_eq.1.tsum_sub hre_summ]
        exact tsum_congr fun B => by ring
      -- Bound `∑'_B F_B * (1 - Re(phase_B))` by splitting `B ∈ S` and `B ∉ S`!
      have hterm_nn : ∀ B : DivComp, 0 ≤ divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) := by
        intro B
        have hle1 : (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re ≤ 1 := by
          calc (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re
              ≤ ‖dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖ := Complex.re_le_norm _
            _ = 1 := dyadicPhase_norm _ _
        exact mul_nonneg (divFlux_pos B).le (by linarith)
      have hterm_le_2F : ∀ B : DivComp,
          divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) ≤ 2 * divFlux B := by
        intro B
        have hge : -1 ≤ (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re := by
          have h1 : |(dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re| ≤ 1 := by
            calc |(dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re|
                ≤ ‖dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖ := Complex.abs_re_le_norm _
              _ = 1 := dyadicPhase_norm _ _
          exact (abs_le.mp h1).1
        nlinarith [divFlux_pos B]
      -- Split `∑'_B F_B * (1 - Re(phase_B))` into `B ∈ S` (`≤ 2π η F < ε/3`) and `B ∉ S` (`≤ 2 (F - ∑_S F_B) < ε/3`)!
      have hsplit_S : (∑' B : DivComp, divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re)) ≤
          2 * Real.pi * η * F + 2 * (F - ∑ B ∈ S, divFlux B) := by
        let f_in : DivComp → ℝ := fun B =>
          if B ∈ S then divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re) else 0
        let f_out : DivComp → ℝ := fun B =>
          if B ∈ S then 0 else divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re)
        have hfin_s : Summable f_in := summable_of_ne_finset_zero (s := S) fun B hB => by simp [f_in, hB]
        have hfout_s : Summable f_out :=
          hdiff_summ.of_nonneg_of_le (fun B => by dsimp [f_out]; split_ifs <;> [exact le_rfl; exact hterm_nn B])
            (fun B => by dsimp [f_out]; split_ifs <;> [exact hterm_nn B; exact le_rfl])
        have hsum_eq : (∑' B : DivComp, divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re)) =
            (∑' B : DivComp, f_in B) + (∑' B : DivComp, f_out B) := by
          rw [← hfin_s.tsum_add hfout_s]
          refine tsum_congr fun B => by dsimp [f_in, f_out]; split_ifs <;> ring
        have hin_le : (∑' B : DivComp, f_in B) ≤ 2 * Real.pi * η * F := by
          rw [tsum_eq_sum (s := S) fun B hB => by simp [f_in, hB]]
          have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
          calc ∑ B ∈ S, f_in B
              ≤ ∑ B ∈ S, (2 * Real.pi * η) * divFlux B := by
                refine Finset.sum_le_sum fun B hB => ?_
                dsimp [f_in]; simp only [hB, ↓reduceIte]
                have hph : dyadicPhase ℓ (bernsteinHeight (compRep_41a B)) =
                    cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2))) := by
                  unfold dyadicPhase dyadicFreq; congr 1; field_simp [hlog2]
                have h1sub : 1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re ≤ 2 * Real.pi * η := by
                  rw [hph]
                  calc 1 - (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2)))).re
                      ≤ |(cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2))) - 1).re| := by
                        rw [Complex.sub_re, Complex.one_re]
                        have hneg := neg_le_abs ((cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2)))).re - 1)
                        linarith
                    _ ≤ ‖cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2))) - 1‖ :=
                        Complex.abs_re_le_norm _
                    _ ≤ 2 * Real.pi * distToInt ((ℓ : ℝ) * (Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2)) :=
                        norm_cPhase_two_pi_sub_one_le_41a _
                    _ ≤ 2 * Real.pi * η := mul_le_mul_of_nonneg_left (hℓ_align B hB).le (by positivity)
                calc divFlux B * (1 - (dyadicPhase ℓ (bernsteinHeight (compRep_41a B))).re)
                    ≤ divFlux B * (2 * Real.pi * η) := mul_le_mul_of_nonneg_left h1sub (divFlux_pos B).le
                  _ = (2 * Real.pi * η) * divFlux B := by ring
            _ = (2 * Real.pi * η) * ∑ B ∈ S, divFlux B := by rw [← Finset.mul_sum]
            _ ≤ (2 * Real.pi * η) * F :=
                mul_le_mul_of_nonneg_left
                  (divFlux_summable_and_tsum_eq.1.sum_le_tsum S fun B _ => (divFlux_pos B).le) (by positivity)
            _ = 2 * Real.pi * η * F := by ring
        have hout_le : (∑' B : DivComp, f_out B) ≤ 2 * (F - ∑ B ∈ S, divFlux B) := by
          let g_out : DivComp → ℝ := fun B => if B ∈ S then 0 else 2 * divFlux B
          have hg_in : Summable (fun B : DivComp => if B ∈ S then 2 * divFlux B else 0) :=
            summable_of_ne_finset_zero (s := S) fun B hB => by simp [hB]
          have hg_out : Summable g_out :=
            (divFlux_summable_and_tsum_eq.1.mul_left 2).of_nonneg_of_le
              (fun B => by dsimp [g_out]; split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (divFlux_pos B).le])
              (fun B => by dsimp [g_out]; split_ifs <;> [exact mul_nonneg (by norm_num) (divFlux_pos B).le; exact le_rfl])
          have hg_tot : (∑' B : DivComp, g_out B) = 2 * (F - ∑ B ∈ S, divFlux B) := by
            have hadd : (∑' B : DivComp, if B ∈ S then 2 * divFlux B else 0) + (∑' B : DivComp, g_out B) = 2 * F := by
              rw [← hg_in.tsum_add hg_out, ← tsum_mul_left]
              refine tsum_congr fun B => by dsimp [g_out]; split_ifs <;> ring
            have hfin : (∑' B : DivComp, if B ∈ S then 2 * divFlux B else 0) = 2 * ∑ B ∈ S, divFlux B := by
              rw [tsum_eq_sum (s := S) fun B hB => by simp [hB]]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun B hB => by simp [hB]
            linarith
          rw [← hg_tot]
          refine hfout_s.tsum_le_tsum (fun B => ?_) hg_out
          dsimp [f_out, g_out]
          split_ifs
          · exact le_rfl
          · exact hterm_le_2F B
        linarith
      have h2pi_lt : 2 * Real.pi * η * F < ε / 3 := by
        dsimp [η]
        have h1 : 2 * Real.pi * (ε / (6 * Real.pi * (F + 1))) * F = (ε / 3) * (F / (F + 1)) := by
          field_simp [Real.pi_ne_zero, show F + 1 ≠ 0 by linarith]
          ring
        rw [h1]
        have hlt1 : F / (F + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith
      linarith
    have hSG_lt := hN₁ ℓ (le_trans (le_max_left _ _) hℓN) hℓR
    rw [Complex.dist_eq, sub_zero] at hSG_lt
    have hre_diff : |(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ).re| < ε / 3 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hSG_lt
    rw [Complex.add_re] at hre_diff
    have hre_le : (twistedTotalDefectLim ℓ).re ≤ -(F - ε) := by
      linarith [(abs_lt.mp hre_diff).2]
    have hnorm_ge : F - ε ≤ ‖twistedTotalDefectLim ℓ‖ := by
      have h1 : -(twistedTotalDefectLim ℓ).re ≤ ‖twistedTotalDefectLim ℓ‖ := by
        have h := Complex.abs_re_le_norm (twistedTotalDefectLim ℓ)
        linarith [(abs_le.mp h).1]
      linarith
    exact ⟨hre_le, hnorm_ge⟩
  -- Conclude exact `limsup` and `liminf`!
  have hnorm_bdd_le : Filter.IsBoundedUnder (· ≤ ·) resonantFilter (fun ℓ => ‖twistedTotalDefectLim ℓ‖) :=
    ⟨F + 1, hnorm_ev_le 1 one_pos⟩
  have hnorm_cobdd_le : Filter.IsCoboundedUnder (· ≤ ·) resonantFilter (fun ℓ => ‖twistedTotalDefectLim ℓ‖) :=
    ⟨0, fun c hc => by
      rw [Filter.eventually_map] at hc
      rcases (hc.and (Eventually.of_forall fun ℓ => norm_nonneg (twistedTotalDefectLim ℓ))).exists with ⟨ℓ, h1, h2⟩
      exact h2.trans h1⟩
  have hre_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) resonantFilter (fun ℓ => (twistedTotalDefectLim ℓ).re) :=
    ⟨-(F + 1), hre_ev_ge 1 one_pos⟩
  have hre_cobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) resonantFilter (fun ℓ => (twistedTotalDefectLim ℓ).re) :=
    ⟨F + 1, fun c hc => by
      rw [Filter.eventually_map] at hc
      rcases (hc.and hre_ev_le).exists with ⟨ℓ, h1, h2⟩
      exact h1.trans h2⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact Filter.limsup_le_of_le hnorm_cobdd_le (hnorm_ev_le ε hε)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfreq : ∃ᶠ ℓ : ℤ in resonantFilter, F - ε ≤ ‖twistedTotalDefectLim ℓ‖ :=
      (hfreq_align ε hε).mono fun _ h => h.2
    have hle := Filter.le_limsup_of_frequently_le hfreq hnorm_bdd_le
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hfreq : ∃ᶠ ℓ : ℤ in resonantFilter, (twistedTotalDefectLim ℓ).re ≤ -(F - ε) :=
      (hfreq_align ε hε).mono fun _ h => h.1
    have hle := Filter.liminf_le_of_frequently_le hfreq hre_bdd_ge
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle := Filter.le_liminf_of_le hre_cobdd_ge (hre_ev_ge ε hε)
    linarith

/-- **Pillar 3.1d (`all_orbits_bounded_iff_resonant_liminf_re_nonneg`):**
Purely one-sided No-Divergence criterion directly on frozen `Collatz.iter`:
all positive orbits of `Collatz.iter` are bounded if and only if
`0 ≤ liminf_{ℓ ∈ R} Re(twistedTotalDefectLim ℓ)`. -/
theorem all_orbits_bounded_iff_resonant_liminf_re_nonneg :
    (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter := by
  rw [resonant_twisted_defect_limsup_and_liminf.2]
  have hF_nn : 0 ≤ ∑' B : DivComp, divFlux B := tsum_nonneg fun B => (divFlux_pos B).le
  have hTFAE := all_orbits_bounded_iff_mellin_spectrum_vanishes
  have hiff0 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      atomicFourierCoeff 0 = 0 := hTFAE.out 1 3
  rw [hiff0, dyadic_mellin_tendsto_atomic_fourier.2, Complex.ofReal_eq_zero]
  constructor
  · intro h0; linarith
  · intro hge; linarith

/-! ### Part 3B — Phase-Free Fejér-Weighted Mean-Square Energy (`E_L → 0 ↔` Bounded Orbits) -/

/-- Fejér kernel order `M(L) := max 1 ⌊L^{1/10}⌋`. -/
noncomputable def fejerOrder (L : ℕ) : ℕ :=
  max 1 (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)))

/-- Nonnegative Fejér weight at frequency `ℓ : ℤ` and scale `L : ℕ`:
`w_L(ℓ) = (1 / L) * (1 - |ℓ| / L) * K_{M(L)}(ℓ log₂ 3)` (`0` at `L = 0`). -/
noncomputable def fejerWeight (L : ℕ) (ℓ : ℤ) : ℝ :=
  if L = 0 then 0
  else
    (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) *
      fejerKernel (fejerOrder L) ((ℓ : ℝ) * (Real.log 3 / Real.log 2))

/-- Normalized Fejér weight sum `W_L = ∑_{|ℓ| < L} w_L(ℓ)`. -/
noncomputable def fejerWeightSum (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ

/-- Phase-free Fejér-weighted mean-square energy
`E_L = (1 / L) * ∑_{|ℓ| < L} (1 - |ℓ| / L) * K_{M(L)}(ℓ log₂ 3) * ‖twistedTotalDefectLim ℓ‖^2`. -/
noncomputable def fejerEnergy (L : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
    fejerWeight L ℓ * ‖twistedTotalDefectLim ℓ‖ ^ 2

private noncomputable def fejerL2Sq_41a (L : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖f ℓ‖ ^ 2

private theorem fejerOrder_ge_one_41a (L : ℕ) : 1 ≤ fejerOrder L :=
  le_max_left _ _

private theorem fejerOrder_le_rpow_41a {L : ℕ} (hL : 1 ≤ L) :
    (fejerOrder L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
  unfold fejerOrder
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hrp1 : (1 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hL1 (by norm_num)
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le hrp1 (Nat.floor_le (by positivity))

private theorem fejerOrder_ge_half_rpow_41a {L : ℕ} (hL : 1024 ≤ L) :
    (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10) ≤ (fejerOrder L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h2_le : (2 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1024 : (2 : ℝ) ^ (10 : ℝ) ≤ (L : ℝ) := by
      have : (2 : ℝ) ^ (10 : ℝ) = (1024 : ℝ) := by norm_num
      rw [this]; exact_mod_cast hL
    have h1 := Real.rpow_le_rpow (by positivity) h1024 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    norm_num at h1
    exact h1
  have hfl : (L : ℝ) ^ ((1 : ℝ) / 10) - 1 < (fejerOrder L : ℝ) := by
    have h1 : (L : ℝ) ^ ((1 : ℝ) / 10) < ((Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)) : ℕ) : ℝ) ≤ (fejerOrder L : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor ((L : ℝ) ^ ((1 : ℝ) / 10)))
    linarith
  linarith

private theorem fejerWeight_nonneg_41a {L : ℕ} {ℓ : ℤ}
    (hℓ : ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)) : 0 ≤ fejerWeight L ℓ := by
  unfold fejerWeight
  split_ifs with h0
  · exact le_rfl
  · have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    rw [Finset.mem_Icc] at hℓ
    have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by
      have h1 : |ℓ| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast h1
    have hfac : 0 ≤ 1 - (|ℓ| : ℝ) / (L : ℝ) := by
      rw [sub_nonneg, div_le_one hLpos]; exact habs
    exact mul_nonneg (mul_nonneg (by positivity) hfac) (fejerKernel_nonneg _ _)

private theorem fejerL2Sq_nonneg_41a (L : ℕ) (f : ℤ → ℂ) : 0 ≤ fejerL2Sq_41a L f :=
  Finset.sum_nonneg fun _ hℓ => mul_nonneg (fejerWeight_nonneg_41a hℓ) (sq_nonneg _)

/-- Exact Fejér duality identity for any real phase `α` and `L ≥ 1`, `M ≥ 1`:
`(1 / L) ∑_{|ℓ| < L} (1 - |ℓ| / L) K_M(ℓ log₂ 3) e^{2π i ℓ α} =
  ∑_{|j| < M} (1 - |j| / M) (K_L(α + j log₂ 3) / L)`. -/
private theorem fejer_duality_identity_41a {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) (α : ℝ) :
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
      rw [← cPhase_add_41a]; congr 1; ring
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

/-- Weighted `L²` Minkowski triangle inequality for `fejerL2Sq_41a`. -/
private theorem fejerL2_sqrt_add_le_41a (L : ℕ) (f g : ℤ → ℂ) :
    Real.sqrt (fejerL2Sq_41a L (fun ℓ => f ℓ + g ℓ)) ≤
      Real.sqrt (fejerL2Sq_41a L f) + Real.sqrt (fejerL2Sq_41a L g) := by
  set A := fejerL2Sq_41a L f
  set B := fejerL2Sq_41a L g
  have hA_nn : 0 ≤ A := fejerL2Sq_nonneg_41a L f
  have hB_nn : 0 ≤ B := fejerL2Sq_nonneg_41a L g
  have hAB_nn : 0 ≤ Real.sqrt A + Real.sqrt B := add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  rw [Real.sqrt_le_left hAB_nn]
  -- For every `t > 0`, `fejerL2Sq (f + g) ≤ (1 + t) * A + (1 + t⁻¹) * B`
  have hparam : ∀ t : ℝ, 0 < t →
      fejerL2Sq_41a L (fun ℓ => f ℓ + g ℓ) ≤ (1 + t) * A + (1 + t⁻¹) * B := by
    intro t ht
    dsimp [A, B, fejerL2Sq_41a]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hw := fejerWeight_nonneg_41a hℓ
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
    have hmul := mul_le_mul_of_nonneg_left hcell hw
    linarith
  by_cases hA0 : A = 0
  · -- `A = 0` means every term with `w ℓ > 0` has `‖f ℓ‖ = 0`, so `fejerL2Sq (f + g) = B`!
    have hterm0 : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖f ℓ‖ ^ 2 = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1))
        (f := fun ℓ => fejerWeight L ℓ * ‖f ℓ‖ ^ 2)
        (fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_41a hℓ) (sq_nonneg _))
      exact h.mp hA0
    have heq : fejerL2Sq_41a L (fun ℓ => f ℓ + g ℓ) = B := by
      dsimp [B, fejerL2Sq_41a]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rcases mul_eq_zero.mp (hterm0 ℓ hℓ) with hw0 | hf0
      · simp [hw0]
      · have hf : f ℓ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hf0)
        simp [hf]
    rw [heq, hA0, Real.sqrt_zero, zero_add, Real.sq_sqrt hB_nn]
  · by_cases hB0 : B = 0
    · have hterm0 : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ * ‖g ℓ‖ ^ 2 = 0 := by
        have h := Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1))
          (f := fun ℓ => fejerWeight L ℓ * ‖g ℓ‖ ^ 2)
          (fun ℓ hℓ => mul_nonneg (fejerWeight_nonneg_41a hℓ) (sq_nonneg _))
        exact h.mp hB0
      have heq : fejerL2Sq_41a L (fun ℓ => f ℓ + g ℓ) = A := by
        dsimp [A, fejerL2Sq_41a]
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
      dsimp [t]
      field_simp [hsA_ne, hsB_ne]
      nlinarith [hsqA, hsqB]

/-- **Pillar 3.2a (`fejerWeightSum_tendsto_one`):**
Using our repo's verified effective two-log irrationality measure
(`EffectiveLinearFormsAndPade.two_log_power_bound_nine`), the normalized Fejér weight sum with
`M(L) = max 1 ⌊L^{1/10}⌋` satisfies `1 ≤ fejerWeightSum L` for all `L ≥ 1` and
`fejerWeightSum L → 1` as `L → ∞`. -/
theorem fejerWeightSum_tendsto_one :
    (∀ L : ℕ, 1 ≤ L → 1 ≤ fejerWeightSum L) ∧
    Tendsto fejerWeightSum atTop (nhds 1) := by
  have hlog43_pos : 0 < Real.log ((4 : ℝ) / 3) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  set c0 : ℝ := Real.log (4 / 3) / Real.log 2
  have hc0_pos : 0 < c0 := div_pos hlog43_pos hlog2_pos
  -- Exact identity for `fejerWeightSum L` (`L ≥ 1`) via Fejér duality at `α = 0`!
  have hW_eq : ∀ L : ℕ, 1 ≤ L →
      fejerWeightSum L =
        ∑ j ∈ Finset.Icc (-(fejerOrder L : ℤ) + 1) ((fejerOrder L : ℤ) - 1),
          (1 - (|j| : ℝ) / (fejerOrder L : ℝ)) *
            (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) := by
    intro L hL
    have hLne : L ≠ 0 := by omega
    have hdual := fejer_duality_identity_41a hL (fejerOrder_ge_one_41a L) 0
    simp only [mul_zero, cPhase_zero_41a, mul_one, zero_add] at hdual
    have hlhs : ((fejerWeightSum L : ℝ) : ℂ) =
        ((1 / (L : ℝ) : ℝ) : ℂ) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
              (fejerKernel (fejerOrder L) ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) : ℂ) := by
      unfold fejerWeightSum fejerWeight
      simp only [hLne, ↓reduceIte, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => by push_cast; ring
    rw [← hlhs, ← Complex.ofReal_sum] at hdual
    exact Complex.ofReal_injective hdual
  -- Pointwise lower bound `1 ≤ fejerWeightSum L` and upper bound `≤ 1 + C * L^{-1/10}` for `L ≥ 1`!
  have hW_ge1 : ∀ L : ℕ, 1 ≤ L → 1 ≤ fejerWeightSum L := by
    intro L hL
    rw [hW_eq L hL]
    set M := fejerOrder L
    have hM1 : 1 ≤ M := fejerOrder_ge_one_41a L
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have hnn : ∀ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        0 ≤ (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have habs : (|j| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (M : ℤ))
      exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
        (div_nonneg (fejerKernel_nonneg _ _) (Nat.cast_nonneg L))
    have hle := Finset.single_le_sum hnn h0mem
    have h0val : (1 - (|(0 : ℤ)| : ℝ) / (M : ℝ)) *
        (fejerKernel L (((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) = 1 := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul,
        fejerKernel_zero_phase hL, div_self hLpos.ne']
    rwa [h0val] at hle
  have hW_upper : ∀ L : ℕ, 1 ≤ L →
      fejerWeightSum L - 1 ≤ (1 / (2 * c0 ^ 2)) * (L : ℝ) ^ (-(1 : ℝ) / 10) := by
    intro L hL
    rw [hW_eq L hL]
    set M := fejerOrder L
    have hM1 : 1 ≤ M := fejerOrder_ge_one_41a L
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have h0val : (1 - (|(0 : ℤ)| : ℝ) / (M : ℝ)) *
        (fejerKernel L (((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) = 1 := by
      simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul,
        fejerKernel_zero_phase hL, div_self hLpos.ne']
    have hsplit : (∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ))) - 1 =
        ∑ j ∈ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0,
          (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ h0mem, h0val]; ring
    rw [hsplit]
    have hterm_bd : ∀ j ∈ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0,
        (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) ≤
          (1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := by
      intro j hj
      have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjIcc := (Finset.mem_erase.mp hj).2
      rw [Finset.mem_Icc] at hjIcc
      have hj_leM : (j.natAbs : ℝ) ≤ (M : ℝ) := by
        have h1 : j.natAbs ≤ M := by omega
        exact_mod_cast h1
      have hdist_ge : c0 / (M : ℝ) ^ 9 ≤ distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) := by
        refine le_trans ?_ (distToInt_mul_log2_three_ge_pow_nine hjne)
        have hjpos : (0 : ℝ) < (j.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hjne)
        exact div_le_div_of_nonneg_left hc0_pos.le (by positivity)
          (pow_le_pow_left₀ hjpos.le hj_leM 9)
      have hdist_pos : 0 < distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) :=
        lt_of_lt_of_le (by positivity) hdist_ge
      have hK_le := fejerKernel_le_inv_dist_sq hL hdist_pos
      have hfac_le1 : 1 - (|j| : ℝ) / (M : ℝ) ≤ 1 := by
        have : 0 ≤ (|j| : ℝ) / (M : ℝ) := by positivity
        linarith
      have hK_bd : fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ) ≤
          (1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := by
        have hsq : (c0 / (M : ℝ) ^ 9) ^ 2 ≤ distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist_ge 2
        calc fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)
            ≤ (1 / (4 * (L : ℝ) * distToInt ((j : ℝ) * (Real.log 3 / Real.log 2)) ^ 2)) / (L : ℝ) :=
              div_le_div_of_nonneg_right hK_le hLpos.le
          _ ≤ (1 / (4 * (L : ℝ) * (c0 / (M : ℝ) ^ 9) ^ 2)) / (L : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hLpos.le
              exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
          _ = (1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := by
              field_simp [hLpos.ne', hc0_pos.ne', hMpos.ne']
      calc (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ))
          ≤ 1 * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac_le1 (div_nonneg (fejerKernel_nonneg _ _) hLpos.le)
        _ = fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ) := one_mul _
        _ ≤ (1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := hK_bd
    have hcard_le : (((Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0).card : ℝ) ≤ 2 * (M : ℝ) := by
      have h1 : ((Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0).card ≤
          (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).card := Finset.card_erase_le
      have h2 : (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).card = 2 * M - 1 := by
        rw [Int.card_Icc]; omega
      have h3 : ((Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0).card ≤ 2 * M := by omega
      exact_mod_cast h3
    have hM19 : (M : ℝ) ^ 19 / (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (-(1 : ℝ) / 10) := by
      have hM_le := fejerOrder_le_rpow_41a hL
      have hpow : (M : ℝ) ^ 19 ≤ (L : ℝ) ^ ((19 : ℝ) / 10) := by
        calc (M : ℝ) ^ 19 ≤ ((L : ℝ) ^ ((1 : ℝ) / 10)) ^ 19 := pow_le_pow_left₀ hMpos.le hM_le 19
          _ = (L : ℝ) ^ ((19 : ℝ) / 10) := by
              rw [← Real.rpow_natCast ((L : ℝ) ^ ((1 : ℝ) / 10)) 19, ← Real.rpow_mul hLpos.le]
              norm_num
      calc (M : ℝ) ^ 19 / (L : ℝ) ^ 2
          ≤ (L : ℝ) ^ ((19 : ℝ) / 10) / (L : ℝ) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; exact div_le_div_of_nonneg_right hpow (by positivity)
        _ = (L : ℝ) ^ (-(1 : ℝ) / 10) := by
            rw [← Real.rpow_sub hLpos]; norm_num
    calc ∑ j ∈ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0,
            (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ))
        ≤ ∑ _j ∈ (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0,
            (1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2) := Finset.sum_le_sum hterm_bd
      _ = (((Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).erase 0).card : ℝ) *
            ((1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (M : ℝ)) * ((1 / (4 * c0 ^ 2)) * ((M : ℝ) ^ 18 / (L : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / (2 * c0 ^ 2)) * ((M : ℝ) ^ 19 / (L : ℝ) ^ 2) := by ring
      _ ≤ (1 / (2 * c0 ^ 2)) * (L : ℝ) ^ (-(1 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hM19 (by positivity)
  refine ⟨hW_ge1, ?_⟩
  have hdiff_zero : Tendsto (fun L : ℕ => fejerWeightSum L - 1) atTop (nhds 0) := by
    have hupper_lim : Tendsto (fun L : ℕ => (1 / (2 * c0 ^ 2)) * (L : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 10))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)
      have h1' : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 10)) atTop (nhds 0) :=
        h1.congr fun x => by congr 1; ring
      have h2 := (h1'.comp tendsto_natCast_atTop_atTop).const_mul (1 / (2 * c0 ^ 2))
      rwa [mul_zero] at h2
    refine squeeze_zero' ?_ ?_ hupper_lim
    · filter_upwards [eventually_ge_atTop 1] with L hL; linarith [hW_ge1 L hL]
    · filter_upwards [eventually_ge_atTop 1] with L hL; exact hW_upper L hL
  simpa using hdiff_zero.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Pillar 3.2b (`fejerEnergy_bounds`):**
Exact unconditional asymptotic sandwich for the phase-free Fejér energy `E_L`:
`∑'_{B : DivComp} (divFlux B)^2 ≤ liminf_{L → ∞} E_L ≤ limsup_{L → ∞} E_L ≤ (∑'_{B : DivComp} divFlux B)^2`. -/
theorem fejerEnergy_bounds :
    (∑' B : DivComp, (divFlux B) ^ 2) ≤ Filter.liminf fejerEnergy atTop ∧
    Filter.liminf fejerEnergy atTop ≤ Filter.limsup fejerEnergy atTop ∧
    Filter.limsup fejerEnergy atTop ≤ (∑' B : DivComp, divFlux B) ^ 2 ∧
    Filter.IsBoundedUnder (· ≤ ·) atTop fejerEnergy := by
  set F : ℝ := ∑' B : DivComp, divFlux B
  have hF_nn : 0 ≤ F := tsum_nonneg fun B => (divFlux_pos B).le
  -- Step 1: Show `fejerL2Sq_41a L twistedCutoffConst → 0` as `L → ∞`!
  have hC3_L2_zero : Tendsto (fun L : ℕ => fejerL2Sq_41a L twistedCutoffConst) atTop (nhds 0) := by
    -- For `L ≥ 1024`, split `ℓ = 0` and `0 < |ℓ| < L`!
    have hbound : ∀ L : ℕ, 1024 ≤ L →
        fejerL2Sq_41a L twistedCutoffConst ≤
          ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) +
            (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
      intro L hL
      have hL1 : 1 ≤ L := by omega
      have hLne : L ≠ 0 := by omega
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      set M := fejerOrder L
      have hM1 : 1 ≤ M := fejerOrder_ge_one_41a L
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1) := by
        rw [Finset.mem_Icc]; omega
      unfold fejerL2Sq_41a
      rw [← Finset.add_sum_erase _ _ h0mem]
      -- `ℓ = 0` term: `(M / L) * ‖C_3(0)‖^2 ≤ ‖C_3(0)‖^2 * L^{-9/10}`
      have h0_bd : fejerWeight L 0 * ‖twistedCutoffConst 0‖ ^ 2 ≤
          ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) := by
        unfold fejerWeight
        simp only [hLne, ↓reduceIte, abs_zero, Int.cast_zero, zero_div, sub_zero, mul_one, zero_mul]
        rw [fejerKernel_zero_phase (fejerOrder_ge_one_41a L)]
        have hM_le := fejerOrder_le_rpow_41a hL1
        have hdiv : (M : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ (-(9 : ℝ) / 10) := by
          calc (M : ℝ) / (L : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 10) / (L : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hM_le hLpos.le
            _ = (L : ℝ) ^ (-(9 : ℝ) / 10) := by rw [← Real.rpow_sub hLpos]; norm_num
        calc 1 / (L : ℝ) * (M : ℝ) * ‖twistedCutoffConst 0‖ ^ 2
            = ‖twistedCutoffConst 0‖ ^ 2 * ((M : ℝ) / (L : ℝ)) := by ring
          _ ≤ ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      -- `0 < |ℓ| < L` sum: use `C_3(ℓ) = (1 - ω_ℓ) Z(ℓ)` and `K_M * ‖1 - ω_ℓ‖^2 ≤ 4 / M`!
      have hnz_bd : ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
            fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2 ≤
          (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by
        have hlog2L_le : Real.log (2 + (L : ℝ)) ≤ 40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40) := by
          have := log_le_inv_mul_rpow_41a (by positivity : (0 : ℝ) < 2 + (L : ℝ))
            (by norm_num : (0 : ℝ) < 1 / 40)
          linarith
        have hlog2L_sq : (Real.log (2 + (L : ℝ))) ^ 2 ≤ 1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by
          have hnn : 0 ≤ Real.log (2 + (L : ℝ)) := Real.log_nonneg (by linarith)
          have h1 := pow_le_pow_left₀ hnn hlog2L_le 2
          have hrp : ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 = (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by
            rw [← Real.rpow_natCast ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
          calc (Real.log (2 + (L : ℝ))) ^ 2
              ≤ (40 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 := h1
            _ = 1600 * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 40)) ^ 2 := by ring
            _ = 1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20) := by rw [hrp]
        have hterm : ∀ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
            fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2 ≤
              ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                ((4 / (M : ℝ)) * (33 * Real.log (2 + (L : ℝ))) ^ 2) := by
          intro ℓ hℓ
          have hℓne : ℓ ≠ 0 := (Finset.mem_erase.mp hℓ).1
          have hℓIcc := (Finset.mem_erase.mp hℓ).2
          rw [Finset.mem_Icc] at hℓIcc
          have hℓ_leL : |(ℓ : ℝ)| ≤ (L : ℝ) := by
            have h1 : |ℓ| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            exact_mod_cast h1
          have hfac_nn : 0 ≤ (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) := by
            refine mul_nonneg (by positivity) ?_
            rw [sub_nonneg, div_le_one hLpos]
            simpa only [Int.cast_abs] using hℓ_leL
          have hC_fac := twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1 hℓne
          have hZ_le : ‖zetaRho1Lim ℓ‖ ≤ 33 * Real.log (2 + (L : ℝ)) := by
            refine (norm_zetaRho1Lim_le hℓne).trans ?_
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by linarith)) (by norm_num)
          have h1om_eq : ‖1 - omegaPhase ℓ‖ =
              ‖1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))‖ := by
            have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
            have hom : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
              unfold omegaPhase dyadicFreq; congr 1; field_simp [hlog2]
            rw [hom, ← cPhase_conj_41a]
            have hconj : starRingEnd ℂ (1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) =
                1 - starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by simp
            rw [← hconj, Complex.norm_conj]
          have hK_mul : fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * ‖1 - omegaPhase ℓ‖ ^ 2 ≤
              4 / (M : ℝ) := by
            rw [h1om_eq]
            exact fejerKernel_mul_norm_sub_one_sq_le hM1 ((ℓ : ℝ) * (Real.log 3 / Real.log 2))
          unfold fejerWeight
          simp only [hLne, ↓reduceIte]
          rw [hC_fac, norm_mul, mul_pow]
          have hsqZ : ‖zetaRho1Lim ℓ‖ ^ 2 ≤ (33 * Real.log (2 + (L : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hZ_le 2
          calc 1 / (L : ℝ) * (1 - (|ℓ| : ℝ) / (L : ℝ)) *
                  fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) *
                  (‖1 - omegaPhase ℓ‖ ^ 2 * ‖zetaRho1Lim ℓ‖ ^ 2)
              = ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                  ((fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * ‖1 - omegaPhase ℓ‖ ^ 2) *
                    ‖zetaRho1Lim ℓ‖ ^ 2) := by ring
            _ ≤ ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                  ((4 / (M : ℝ)) * (33 * Real.log (2 + (L : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hK_mul hsqZ (sq_nonneg _) (by positivity)) hfac_nn
        -- Sum `(1 / L) * (1 - |ℓ| / L)` over `erase 0` is `≤ 1` (since full sum is `fejerKernel L 0 / L = 1`)!
        have hsum_w1 : ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
            (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) ≤ 1 := by
          have hfull : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) = 1 := by
            have hK0 := fejerKernel_eq_sum hL1 0
            simp only [mul_zero, cPhase_zero_41a, mul_one, fejerKernel_zero_phase hL1,
              ← Complex.ofReal_sum] at hK0
            have hreal : (L : ℝ) = ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                (1 - (|ℓ| : ℝ) / (L : ℝ)) := Complex.ofReal_injective hK0
            rw [← Finset.mul_sum, ← hreal]
            field_simp [hLpos.ne']
          calc ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
                (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))
              ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                  (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun ℓ hℓ _ => ?_
                rw [Finset.mem_Icc] at hℓ
                have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
                exact mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs)
            _ = 1 := hfull
        have hM_lo := fejerOrder_ge_half_rpow_41a hL
        have h4M : 4 / (M : ℝ) ≤ 8 / (L : ℝ) ^ ((1 : ℝ) / 10) := by
          have h1 : 4 / (M : ℝ) ≤ 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_lo
          have h2 : 4 / ((1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) = 8 / (L : ℝ) ^ ((1 : ℝ) / 10) := by ring
          linarith
        calc ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
                fejerWeight L ℓ * ‖twistedCutoffConst ℓ‖ ^ 2
            ≤ ∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
                ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                  ((4 / (M : ℝ)) * (33 * Real.log (2 + (L : ℝ))) ^ 2) := Finset.sum_le_sum hterm
          _ = (∑ ℓ ∈ (Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1)).erase 0,
                (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                ((4 / (M : ℝ)) * (33 * Real.log (2 + (L : ℝ))) ^ 2) := by rw [← Finset.sum_mul]
          _ ≤ 1 * ((4 / (M : ℝ)) * (33 * Real.log (2 + (L : ℝ))) ^ 2) :=
              mul_le_mul_of_nonneg_right hsum_w1 (by positivity)
          _ = (4 / (M : ℝ)) * (33 ^ 2 * (Real.log (2 + (L : ℝ))) ^ 2) := by ring
          _ ≤ (8 / (L : ℝ) ^ ((1 : ℝ) / 10)) * (33 ^ 2 * (1600 * (2 + (L : ℝ)) ^ ((1 : ℝ) / 20))) :=
              mul_le_mul h4M (mul_le_mul_of_nonneg_left hlog2L_sq (by positivity))
                (by positivity) (by positivity)
          _ = (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10)) := by ring
      exact add_le_add h0_bd hnz_bd
    have hlim1 : Tendsto (fun L : ℕ => ‖twistedCutoffConst 0‖ ^ 2 * (L : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (-((9 : ℝ) / 10))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (9 : ℝ) / 10)
      have h0' : Tendsto (fun x : ℝ => x ^ (-(9 : ℝ) / 10)) atTop (nhds 0) :=
        h0.congr fun x => by congr 1; ring
      have h2 := (h0'.comp tendsto_natCast_atTop_atTop).const_mul (‖twistedCutoffConst 0‖ ^ 2)
      rwa [mul_zero] at h2
    have hlim2 : Tendsto (fun L : ℕ =>
        (8 * 33 ^ 2 * 1600) * ((2 + (L : ℝ)) ^ ((1 : ℝ) / 20) / (L : ℝ) ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
      have hdom : Tendsto (fun L : ℕ => (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20)) *
          (L : ℝ) ^ (-(1 : ℝ) / 20)) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 20))) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)
        have h0' : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 20)) atTop (nhds 0) :=
          h0.congr fun x => by congr 1; ring
        have h2 := (h0'.comp tendsto_natCast_atTop_atTop).const_mul (8 * 33 ^ 2 * 1600 * (3 : ℝ) ^ ((1 : ℝ) / 20))
        rwa [mul_zero] at h2
      refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_ hdom
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
      have h2L : 2 + (L : ℝ) ≤ 3 * (L : ℝ) := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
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
    refine squeeze_zero' (Eventually.of_forall fun L => fejerL2Sq_nonneg_41a L _) ?_
      (by have h := hlim1.add hlim2; rwa [add_zero] at h)
    filter_upwards [eventually_ge_atTop 1024] with L hL
    exact hbound L hL
  -- Step 2: Show `fejerL2Sq_41a L (atomicFourierCoeff - unTwistedFluxFourier) → 0` as `L → ∞`!
  have hdiff_L2_zero : Tendsto (fun L : ℕ =>
      fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := Real.sqrt (ε / 4)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨C, hC_nn, hcoupl⟩ := atomicFourierCoeff_sub_unTwisted_le_eps hη_pos
    have hW_ev := (Metric.tendsto_atTop.mp fejerWeightSum_tendsto_one.2) (1 / 2) (by norm_num)
    rcases hW_ev with ⟨L₁, hL₁⟩
    have hM_zero : Tendsto (fun L : ℕ => 8 * C ^ 2 / (fejerOrder L : ℝ)) atTop (nhds 0) := by
      have hM_top : Tendsto (fun L : ℕ => (fejerOrder L : ℝ)) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun B => ?_
        have h1 : Tendsto (fun L : ℕ => (1 / 2 : ℝ) * (L : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (by norm_num)
        filter_upwards [eventually_ge_atTop 1024, h1.eventually (eventually_ge_atTop B)] with L hL hB
        exact le_trans hB (fejerOrder_ge_half_rpow_41a hL)
      exact tendsto_const_nhds.div_atTop hM_top
    rcases (Metric.tendsto_atTop.mp hM_zero) (ε / 4) (by linarith) with ⟨L₂, hL₂⟩
    refine ⟨max (max L₁ L₂) 1, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hLne : L ≠ 0 := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    set M := fejerOrder L
    have hM1 : 1 ≤ M := fejerOrder_ge_one_41a L
    have hsum_w1 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) = 1 := by
      have hK0 := fejerKernel_eq_sum hL1 0
      simp only [mul_zero, cPhase_zero_41a, mul_one, fejerKernel_zero_phase hL1,
        ← Complex.ofReal_sum] at hK0
      have hreal : (L : ℝ) = ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          (1 - (|ℓ| : ℝ) / (L : ℝ)) := Complex.ofReal_injective hK0
      rw [← Finset.mul_sum, ← hreal]; field_simp [hLpos.ne']
    have hbd_L : fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) ≤
        (2 * η ^ 2) * fejerWeightSum L + 8 * C ^ 2 / (M : ℝ) := by
      unfold fejerL2Sq_41a fejerWeightSum
      have hpt : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
          fejerWeight L ℓ * ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2 ≤
            (2 * η ^ 2) * fejerWeight L ℓ +
              ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ)) := by
        intro ℓ hℓ
        have hw := fejerWeight_nonneg_41a hℓ
        have hsq : ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2 ≤
            2 * η ^ 2 + 2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcoupl ℓ) 2
          nlinarith [sq_nonneg (η - C * ‖1 - omegaPhase ℓ‖)]
        have h1om_eq : ‖1 - omegaPhase ℓ‖ =
            ‖1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))‖ := by
          have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have hom : omegaPhase ℓ = cPhase (-(2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by
            unfold omegaPhase dyadicFreq; congr 1; field_simp [hlog2]
          rw [hom, ← cPhase_conj_41a]
          have hconj : starRingEnd ℂ (1 - cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) =
              1 - starRingEnd ℂ (cPhase (2 * Real.pi * ((ℓ : ℝ) * (Real.log 3 / Real.log 2)))) := by simp
          rw [← hconj, Complex.norm_conj]
        have hK_mul : fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * ‖1 - omegaPhase ℓ‖ ^ 2 ≤
            4 / (M : ℝ) := by
          rw [h1om_eq]; exact fejerKernel_mul_norm_sub_one_sq_le hM1 ((ℓ : ℝ) * (Real.log 3 / Real.log 2))
        have hfac_nn : 0 ≤ (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ)) := by
          rw [Finset.mem_Icc] at hℓ
          have habs : (|ℓ| : ℝ) ≤ (L : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |ℓ| ≤ (L : ℤ))
          exact mul_nonneg (by positivity) (by rw [sub_nonneg, div_le_one hLpos]; exact habs)
        have h2nd : fejerWeight L ℓ * (2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2) ≤
            ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ)) := by
          unfold fejerWeight
          simp only [hLne, ↓reduceIte]
          calc (1 / (L : ℝ) * (1 - (|ℓ| : ℝ) / (L : ℝ)) *
                  fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2))) *
                  (2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2)
              = ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) *
                  ((2 * C ^ 2) * (fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) * ‖1 - omegaPhase ℓ‖ ^ 2)) := by
                ring
            _ ≤ ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * ((2 * C ^ 2) * (4 / (M : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_mul (by positivity)) hfac_nn
            _ = ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ)) := by ring
        calc fejerWeight L ℓ * ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2
            ≤ fejerWeight L ℓ * (2 * η ^ 2 + 2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hw
          _ = (2 * η ^ 2) * fejerWeight L ℓ + fejerWeight L ℓ * (2 * C ^ 2 * ‖1 - omegaPhase ℓ‖ ^ 2) := by ring
          _ ≤ (2 * η ^ 2) * fejerWeight L ℓ +
                ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ)) := by linarith
      calc ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              fejerWeight L ℓ * ‖atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ‖ ^ 2
          ≤ ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              ((2 * η ^ 2) * fejerWeight L ℓ +
                ((1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = (2 * η ^ 2) * (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ) +
              (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                (1 / (L : ℝ)) * (1 - (|ℓ| : ℝ) / (L : ℝ))) * (8 * C ^ 2 / (M : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (2 * η ^ 2) * (∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1), fejerWeight L ℓ) +
              8 * C ^ 2 / (M : ℝ) := by rw [hsum_w1, one_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (fejerL2Sq_nonneg_41a L _)]
    have hW_lt := hL₁ L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
    rw [Real.dist_eq] at hW_lt
    have hW_le : fejerWeightSum L ≤ 3 / 2 := by linarith [(abs_lt.mp hW_lt).2]
    have hM_lt := hL₂ L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM_lt
    have hη_sq : η ^ 2 = ε / 4 := Real.sq_sqrt (by linarith)
    calc fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)
        ≤ (2 * η ^ 2) * fejerWeightSum L + 8 * C ^ 2 / (M : ℝ) := hbd_L
      _ ≤ (2 * (ε / 4)) * (3 / 2) + 8 * C ^ 2 / (M : ℝ) := by
          rw [hη_sq]
          have h1 : (2 * (ε / 4)) * fejerWeightSum L ≤ (2 * (ε / 4)) * (3 / 2) :=
            mul_le_mul_of_nonneg_left hW_le (by linarith)
          linarith
      _ < ε := by linarith
  -- Step 3: Exact bounds on `fejerL2Sq_41a L unTwistedFluxFourier` for EVERY `L ≥ 1`:
  -- `∑'_B (divFlux B)^2 ≤ fejerL2Sq_41a L G ≤ F^2 * fejerWeightSum L`!
  have hG_upper : ∀ L : ℕ, fejerL2Sq_41a L unTwistedFluxFourier ≤ F ^ 2 * fejerWeightSum L := by
    intro L
    unfold fejerL2Sq_41a fejerWeightSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hG_le : ‖unTwistedFluxFourier ℓ‖ ≤ F := by
      unfold unTwistedFluxFourier
      have hns : Summable (fun B : DivComp =>
          ‖(divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖) :=
        divFlux_summable_and_tsum_eq.1.congr fun B => by
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (divFlux_pos B)]
      exact (norm_tsum_le_tsum_norm hns).trans_eq (tsum_congr fun B => by
        rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (divFlux_pos B)])
    calc fejerWeight L ℓ * ‖unTwistedFluxFourier ℓ‖ ^ 2
        ≤ fejerWeight L ℓ * F ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG_le 2) (fejerWeight_nonneg_41a hℓ)
      _ = F ^ 2 * fejerWeight L ℓ := by ring
  have hG_lower : ∀ L : ℕ, 1 ≤ L →
      (∑' B : DivComp, (divFlux B) ^ 2) ≤ fejerL2Sq_41a L unTwistedFluxFourier := by
    intro L hL
    have hLne : L ≠ 0 := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    set M := fejerOrder L
    have hM1 : 1 ≤ M := fejerOrder_ge_one_41a L
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    let α : DivComp → ℝ := fun B => Real.log (bernsteinHeight (compRep_41a B)) / Real.log 2
    have hph_eq : ∀ (ℓ : ℤ) (B : DivComp),
        dyadicPhase ℓ (bernsteinHeight (compRep_41a B)) = cPhase (2 * Real.pi * (ℓ : ℝ) * α B) := by
      intro ℓ B
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      unfold dyadicPhase dyadicFreq; dsimp [α]; congr 1; field_simp [hlog2]
    -- Expand `‖G(ℓ)‖^2 = G(ℓ) * conj(G(ℓ)) = ∑'_{B₁, B₂} F_{B₁} F_{B₂} e^{2π i ℓ (α B₁ - α B₂)}`!
    have hprod_F : Summable (fun p : DivComp × DivComp => divFlux p.1 * divFlux p.2) :=
      divFlux_summable_and_tsum_eq.1.mul_of_nonneg divFlux_summable_and_tsum_eq.1
        (fun B => (divFlux_pos B).le) (fun B => (divFlux_pos B).le)
    have hnormG_sq : ∀ ℓ : ℤ, ((‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : DivComp × DivComp,
          ((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2)) := by
      intro ℓ
      have hG_norm : Summable (fun B : DivComp =>
          ‖(divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B))‖) :=
        divFlux_summable_and_tsum_eq.1.congr fun B => by
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (divFlux_pos B)]
      have hG_conj_norm : Summable (fun B : DivComp =>
          ‖starRingEnd ℂ ((divFlux B : ℂ) * dyadicPhase ℓ (bernsteinHeight (compRep_41a B)))‖) :=
        hG_norm.congr fun B => (Complex.norm_conj _).symm
      have hmul_conj : ((‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
          unTwistedFluxFourier ℓ * starRingEnd ℂ (unTwistedFluxFourier ℓ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmul_conj, unTwistedFluxFourier, Complex.conj_tsum,
        tsum_mul_tsum_of_summable_norm hG_norm hG_conj_norm]
      refine tsum_congr fun p => ?_
      rw [map_mul, Complex.conj_ofReal, hph_eq, hph_eq, cPhase_conj_41a]
      have hsub : cPhase (2 * Real.pi * (ℓ : ℝ) * α p.1) * cPhase (-(2 * Real.pi * (ℓ : ℝ) * α p.2)) =
          cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2)) := by
        rw [← cPhase_add_41a]; congr 1; ring
      push_cast; linear_combination ((divFlux p.1 : ℂ) * (divFlux p.2 : ℂ)) * hsub
    -- Swap finite `ℓ`-sum with `∑'_{p : DivComp × DivComp}` and apply `fejer_duality_identity_41a`!
    have hp_summ : ∀ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
        Summable (fun p : DivComp × DivComp =>
          (fejerWeight L ℓ : ℂ) *
            (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2)))) := by
      intro ℓ _
      refine Summable.of_norm ((hprod_F.mul_left ‖(fejerWeight L ℓ : ℂ)‖).congr fun p => ?_)
      rw [norm_mul, norm_mul, cPhase_norm_41a, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos (divFlux_pos p.1) (divFlux_pos p.2))]
    let kernelPair : DivComp × DivComp → ℝ := fun p =>
      (divFlux p.1 * divFlux p.2) *
        ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (1 - (|j| : ℝ) / (M : ℝ)) *
            (fejerKernel L (α p.1 - α p.2 + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ))
    have hGL_eq : fejerL2Sq_41a L unTwistedFluxFourier = ∑' p : DivComp × DivComp, kernelPair p := by
      have hC : ((fejerL2Sq_41a L unTwistedFluxFourier : ℝ) : ℂ) =
          ∑' p : DivComp × DivComp, (kernelPair p : ℂ) := by
        unfold fejerL2Sq_41a
        rw [Complex.ofReal_sum]
        have hstep1 : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            ((fejerWeight L ℓ * ‖unTwistedFluxFourier ℓ‖ ^ 2 : ℝ) : ℂ) =
            ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
              ∑' p : DivComp × DivComp,
                (fejerWeight L ℓ : ℂ) *
                  (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2))) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Complex.ofReal_mul, hnormG_sq ℓ, tsum_mul_left]
        rw [hstep1, ← Summable.tsum_finsetSum hp_summ]
        refine tsum_congr fun p => ?_
        have hdual := fejer_duality_identity_41a hL hM1 (α p.1 - α p.2)
        have hlhs : ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
            (fejerWeight L ℓ : ℂ) *
              (((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2))) =
            ((divFlux p.1 * divFlux p.2 : ℝ) : ℂ) *
              (((1 / (L : ℝ) : ℝ) : ℂ) *
                ∑ ℓ ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) - 1),
                  ((1 - (|ℓ| : ℝ) / (L : ℝ) : ℝ) : ℂ) *
                    (fejerKernel M ((ℓ : ℝ) * (Real.log 3 / Real.log 2)) : ℂ) *
                      cPhase (2 * Real.pi * (ℓ : ℝ) * (α p.1 - α p.2))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          unfold fejerWeight; simp only [hLne, ↓reduceIte]; push_cast; ring
        rw [hlhs, hdual]
        dsimp [kernelPair]; push_cast; rfl
      rw [← Complex.ofReal_tsum] at hC
      exact Complex.ofReal_injective hC
    -- Every `kernelPair p ≥ 0` and on the diagonal `p = (B, B)`, `kernelPair (B, B) ≥ (divFlux B)^2`!
    have hk_nn : ∀ p : DivComp × DivComp, 0 ≤ kernelPair p := by
      intro p
      refine mul_nonneg (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
        (Finset.sum_nonneg fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      have habs : (|j| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (M : ℤ))
      exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
        (div_nonneg (fejerKernel_nonneg _ _) hLpos.le)
    have hk_summ : Summable kernelPair := by
      refine (hprod_F.mul_right ((2 * M : ℝ) * 1)).of_nonneg_of_le hk_nn fun p => ?_
      have hsum_le : ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          (1 - (|j| : ℝ) / (M : ℝ)) *
            (fejerKernel L (α p.1 - α p.2 + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) ≤
          2 * (M : ℝ) := by
        have hterm : ∀ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
            (1 - (|j| : ℝ) / (M : ℝ)) *
              (fejerKernel L (α p.1 - α p.2 + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) ≤ 1 := by
          intro j _
          have h1 : 1 - (|j| : ℝ) / (M : ℝ) ≤ 1 := by
            have : 0 ≤ (|j| : ℝ) / (M : ℝ) := by positivity
            linarith
          have h2 : fejerKernel L (α p.1 - α p.2 + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ) ≤ 1 := by
            rw [div_le_one hLpos]; exact fejerKernel_le_order hL _
          calc (1 - (|j| : ℝ) / (M : ℝ)) *
                (fejerKernel L (α p.1 - α p.2 + (j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ))
              ≤ 1 * 1 := mul_le_mul h1 h2 (div_nonneg (fejerKernel_nonneg _ _) hLpos.le) zero_le_one
            _ = 1 := one_mul 1
        calc ∑ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), _
            ≤ ∑ _j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (1 : ℝ) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).card : ℝ) := by simp
          _ ≤ 2 * (M : ℝ) := by
              have hc : (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).card = 2 * M - 1 := by
                rw [Int.card_Icc]; omega
              have hle : (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)).card ≤ 2 * M := by omega
              exact_mod_cast hle
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (divFlux_pos p.1).le (divFlux_pos p.2).le)
    have hdiag_ge : ∀ B : DivComp, (divFlux B) ^ 2 ≤ kernelPair (B, B) := by
      intro B
      dsimp [kernelPair]
      rw [sub_self, sq]
      simp_rw [zero_add]
      refine le_mul_of_one_le_right (mul_nonneg (divFlux_pos B).le (divFlux_pos B).le) ?_
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
      have hnn : ∀ j ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          0 ≤ (1 - (|j| : ℝ) / (M : ℝ)) * (fejerKernel L ((j : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have habs : (|j| : ℝ) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |j| ≤ (M : ℤ))
        exact mul_nonneg (by rw [sub_nonneg, div_le_one hMpos]; exact habs)
          (div_nonneg (fejerKernel_nonneg _ _) hLpos.le)
      have hle := Finset.single_le_sum hnn h0mem
      have h0val : (1 - (|(0 : ℤ)| : ℝ) / (M : ℝ)) *
          (fejerKernel L (((0 : ℤ) : ℝ) * (Real.log 3 / Real.log 2)) / (L : ℝ)) = 1 := by
        simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, zero_mul,
          fejerKernel_zero_phase hL, div_self hLpos.ne']
      rwa [h0val] at hle
    -- Drop all off-diagonal terms `p.1 ≠ p.2`!
    have hdiag_summ : Summable (fun p : DivComp × DivComp => if p.1 = p.2 then kernelPair p else 0) :=
      hk_summ.of_nonneg_of_le (fun p => by split_ifs <;> [exact hk_nn p; exact le_rfl])
        (fun p => by split_ifs <;> [exact le_rfl; exact hk_nn p])
    have hdiag_eq : (∑' p : DivComp × DivComp, if p.1 = p.2 then kernelPair p else 0) =
        ∑' B : DivComp, kernelPair (B, B) := by
      rw [hdiag_summ.tsum_prod' (fun B => summable_of_ne_finset_zero (s := {B}) fun B' hB' => by
        simp [Ne.symm (Finset.mem_singleton.not.mp hB')])]
      refine tsum_congr fun B => ?_
      rw [tsum_eq_single B fun B' hB' => by simp [Ne.symm hB']]
      simp
    have hdiag_inj : Function.Injective (fun B : DivComp => (B, B)) :=
      fun _ _ h => (Prod.mk.inj h).1
    have hdiag_B_summ : Summable (fun B : DivComp => kernelPair (B, B)) := by
      have h1 := hdiag_summ.comp_injective hdiag_inj
      simpa [Function.comp_def] using h1
    have hF2_summ : Summable (fun B : DivComp => (divFlux B) ^ 2) :=
      hdiag_B_summ.of_nonneg_of_le (fun _ => sq_nonneg _) hdiag_ge
    rw [hGL_eq]
    calc (∑' B : DivComp, (divFlux B) ^ 2)
        ≤ ∑' B : DivComp, kernelPair (B, B) := hF2_summ.tsum_le_tsum hdiag_ge hdiag_B_summ
      _ = ∑' p : DivComp × DivComp, if p.1 = p.2 then kernelPair p else 0 := hdiag_eq.symm
      _ ≤ ∑' p : DivComp × DivComp, kernelPair p :=
          hdiag_summ.tsum_le_tsum (fun p => by split_ifs <;> [exact le_rfl; exact hk_nn p]) hk_summ
  -- Step 4: Compare `fejerEnergy L` with `fejerL2Sq_41a L unTwistedFluxFourier` via Minkowski!
  have hsqrt_diff_zero : Tendsto (fun L : ℕ =>
      Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier)) atTop (nhds 0) := by
    have hdom_zero : Tendsto (fun L : ℕ =>
        Real.sqrt (fejerL2Sq_41a L twistedCutoffConst) +
          Real.sqrt (fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun L : ℕ => Real.sqrt (fejerL2Sq_41a L twistedCutoffConst)) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hC3_L2_zero)
      have h2 : Tendsto (fun L : ℕ =>
          Real.sqrt (fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ))) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hdiff_L2_zero)
      simpa using h1.add h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hdom_zero
    rw [Real.norm_eq_abs]
    have hE_eq : fejerEnergy L = fejerL2Sq_41a L twistedTotalDefectLim := rfl
    have hnegG : fejerL2Sq_41a L (fun ℓ => -unTwistedFluxFourier ℓ) = fejerL2Sq_41a L unTwistedFluxFourier := by
      unfold fejerL2Sq_41a; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
    have hErr_le : Real.sqrt (fejerL2Sq_41a L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) ≤
        Real.sqrt (fejerL2Sq_41a L twistedCutoffConst) +
          Real.sqrt (fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) := by
      have hfn : (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) =
          fun ℓ => twistedCutoffConst ℓ + -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) := by
        funext ℓ
        have hcons := (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2
        linear_combination -hcons
      rw [hfn]
      have htri := fejerL2_sqrt_add_le_41a L twistedCutoffConst
        (fun ℓ => -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ))
      have hneg_err : fejerL2Sq_41a L (fun ℓ => -(atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ)) =
          fejerL2Sq_41a L (fun ℓ => atomicFourierCoeff ℓ - unTwistedFluxFourier ℓ) := by
        unfold fejerL2Sq_41a; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
      rwa [hneg_err] at htri
    have h1 : Real.sqrt (fejerEnergy L) ≤ Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier) +
        Real.sqrt (fejerL2Sq_41a L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
      rw [hE_eq, ← hnegG]
      have hfn : twistedTotalDefectLim =
          fun ℓ => (-unTwistedFluxFourier ℓ) + (twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) := by
        funext ℓ; ring
      conv_lhs => rw [hfn]
      exact fejerL2_sqrt_add_le_41a L _ _
    have h2 : Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier) ≤ Real.sqrt (fejerEnergy L) +
        Real.sqrt (fejerL2Sq_41a L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
      rw [hE_eq, ← hnegG]
      have hfn : (fun ℓ => -unTwistedFluxFourier ℓ) =
          fun ℓ => twistedTotalDefectLim ℓ + (-(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) := by
        funext ℓ; ring
      conv_lhs => rw [hfn]
      have htri := fejerL2_sqrt_add_le_41a L twistedTotalDefectLim
        (fun ℓ => -(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ))
      have hneg : fejerL2Sq_41a L (fun ℓ => -(twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ)) =
          fejerL2Sq_41a L (fun ℓ => twistedTotalDefectLim ℓ + unTwistedFluxFourier ℓ) := by
        unfold fejerL2Sq_41a; refine Finset.sum_congr rfl fun ℓ _ => by rw [norm_neg]
      rwa [hneg] at htri
    rw [abs_le]
    constructor <;> linarith
  -- Hence `fejerEnergy L - fejerL2Sq_41a L G → 0` (since both square roots are eventually bounded by `F + 2`)!
  have hE_sub_G_zero : Tendsto (fun L : ℕ =>
      fejerEnergy L - fejerL2Sq_41a L unTwistedFluxFourier) atTop (nhds 0) := by
    have hbd_sum : ∀ᶠ L : ℕ in atTop,
        Real.sqrt (fejerEnergy L) + Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier) ≤ 4 * F + 4 := by
      have hW_ev := (Metric.tendsto_atTop.mp fejerWeightSum_tendsto_one.2) 1 one_pos
      have hd_ev := (Metric.tendsto_atTop.mp hsqrt_diff_zero) 1 one_pos
      rcases hW_ev with ⟨L₁, hL₁⟩
      rcases hd_ev with ⟨L₂, hL₂⟩
      filter_upwards [eventually_ge_atTop (max L₁ L₂)] with L hL
      have hW_lt := hL₁ L (le_trans (le_max_left _ _) hL)
      rw [Real.dist_eq] at hW_lt
      have hW_le : fejerWeightSum L ≤ 2 := by linarith [(abs_lt.mp hW_lt).2]
      have hG_sq : Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier) ≤ 2 * F := by
        rw [Real.sqrt_le_left (by positivity)]
        calc fejerL2Sq_41a L unTwistedFluxFourier ≤ F ^ 2 * fejerWeightSum L := hG_upper L
          _ ≤ F ^ 2 * 2 := mul_le_mul_of_nonneg_left hW_le (sq_nonneg F)
          _ ≤ (2 * F) ^ 2 := by nlinarith
      have hd_lt := hL₂ L (le_trans (le_max_right _ _) hL)
      rw [Real.dist_eq, sub_zero] at hd_lt
      linarith [(abs_lt.mp hd_lt).2]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hprod_zero : Tendsto (fun L : ℕ =>
        (4 * F + 4) * |Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier)|)
        atTop (nhds 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsqrt_diff_zero).const_mul (4 * F + 4)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hprod_zero
    filter_upwards [hbd_sum] with L hL
    rw [Real.norm_eq_abs]
    have hfac : fejerEnergy L - fejerL2Sq_41a L unTwistedFluxFourier =
        (Real.sqrt (fejerEnergy L) + Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier)) *
          (Real.sqrt (fejerEnergy L) - Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier)) := by
      have h1 : Real.sqrt (fejerEnergy L) ^ 2 = fejerEnergy L := Real.sq_sqrt (fejerL2Sq_nonneg_41a L _)
      have h2 : Real.sqrt (fejerL2Sq_41a L unTwistedFluxFourier) ^ 2 = fejerL2Sq_41a L unTwistedFluxFourier :=
        Real.sq_sqrt (fejerL2Sq_nonneg_41a L _)
      nlinarith
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
  -- Conclude the three inequalities!
  have hE_ev_lo : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, (∑' B : DivComp, (divFlux B) ^ 2) - ε ≤ fejerEnergy L := by
    intro ε hε
    obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hE_sub_G_zero) ε hε
    filter_upwards [eventually_ge_atTop (max L₀ 1)] with L hL
    have hd := hL₀ L (le_trans (le_max_left _ _) hL)
    rw [Real.dist_eq, sub_zero] at hd
    have hlo := hG_lower L (le_trans (le_max_right _ _) hL)
    linarith [(abs_lt.mp hd).1]
  have hE_ev_hi : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, fejerEnergy L ≤ F ^ 2 + ε := by
    intro ε hε
    have hup : Tendsto (fun L : ℕ => F ^ 2 * fejerWeightSum L +
        (fejerEnergy L - fejerL2Sq_41a L unTwistedFluxFourier)) atTop (nhds (F ^ 2)) := by
      simpa using (fejerWeightSum_tendsto_one.2.const_mul (F ^ 2)).add hE_sub_G_zero
    obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hup) ε hε
    filter_upwards [eventually_ge_atTop L₀] with L hL
    have hd := hL₀ L hL
    rw [Real.dist_eq] at hd
    linarith [hG_upper L, (abs_lt.mp hd).2]
  have hE_bdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop fejerEnergy := ⟨F ^ 2 + 1, hE_ev_hi 1 one_pos⟩
  have hE_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop fejerEnergy :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun L => fejerL2Sq_nonneg_41a L twistedTotalDefectLim)⟩
  have hE_cobdd_le : Filter.IsCoboundedUnder (· ≤ ·) atTop fejerEnergy :=
    ⟨0, fun c hc => by
      rw [Filter.eventually_map] at hc
      rcases (hc.and (Eventually.of_forall fun L => fejerL2Sq_nonneg_41a L twistedTotalDefectLim)).exists with ⟨L, h1, h2⟩
      exact h2.trans h1⟩
  have hE_cobdd_ge : Filter.IsCoboundedUnder (· ≥ ·) atTop fejerEnergy :=
    ⟨F ^ 2 + 1, fun c hc => by
      rw [Filter.eventually_map] at hc
      rcases (hc.and (hE_ev_hi 1 one_pos)).exists with ⟨L, h1, h2⟩
      exact h1.trans h2⟩
  refine ⟨?_, Filter.liminf_le_limsup hE_bdd_le hE_bdd_ge, ?_, hE_bdd_le⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hle := Filter.le_liminf_of_le hE_cobdd_ge (hE_ev_lo ε hε)
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact Filter.limsup_le_of_le hE_cobdd_le (hE_ev_hi ε hε)

/-- **Pillar 3.2c (`all_orbits_bounded_iff_fejerEnergy_tendsto_zero`):**
Phase-free No-Divergence criterion directly on frozen `Collatz.iter`:
all positive orbits of `Collatz.iter` are bounded if and only if the Fejér-weighted mean-square
energy `fejerEnergy L` converges to `0` as `L → ∞`. -/
theorem all_orbits_bounded_iff_fejerEnergy_tendsto_zero :
    (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      Tendsto fejerEnergy atTop (nhds 0) := by
  have hTFAE := all_orbits_bounded_iff_mellin_spectrum_vanishes
  have hiff_mu0 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      atomicFourierCoeff 0 = 0 := hTFAE.out 1 3
  have hiff0 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
      (∑' B : DivComp, divFlux B) = 0 := by
    rwa [dyadic_mellin_tendsto_atomic_fourier.2, Complex.ofReal_eq_zero] at hiff_mu0
  obtain ⟨hlo, _, hhi, hE_bdd_le⟩ := fejerEnergy_bounds
  constructor
  · intro hbdd
    have hF0 : (∑' B : DivComp, divFlux B) = 0 := hiff0.mp hbdd
    rw [hF0, sq, mul_zero] at hhi
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hhi hε) hE_bdd_le
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨L₀, hL₀⟩
    refine ⟨L₀, fun L hL => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ fejerEnergy L from fejerL2Sq_nonneg_41a L _)]
    exact hL₀ L hL
  · intro hE0
    rw [hE0.liminf_eq] at hlo
    by_contra hunb
    push Not at hunb
    rcases hunb with ⟨n, hn, hnotbdd⟩
    have hdiv_n : IsDivergentOrbit n := by
      intro M; by_contra hle; push Not at hle
      exact hnotbdd ⟨M, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    have hodd := divergent_syrIter_tendsto_atTop.2.2.1 n hn hdiv_n
    let B₀ : DivComp := Quotient.mk divCompSetoid ⟨n / 2 ^ twoVal n, hodd⟩
    have hF2_summ : Summable (fun B : DivComp => (divFlux B) ^ 2) := by
      refine (divFlux_summable_and_tsum_eq.1.mul_left (∑' B' : DivComp, divFlux B')).of_nonneg_of_le
        (fun _ => sq_nonneg _) fun B => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (divFlux_summable_and_tsum_eq.1.le_tsum B fun B' _ => (divFlux_pos B').le) (divFlux_pos B).le
    have hle := hF2_summ.le_tsum B₀ fun B _ => sq_nonneg _
    have hpos : 0 < (divFlux B₀) ^ 2 := sq_pos_of_pos (divFlux_pos B₀)
    linarith

end Pillar3ResonantTargetAndFejerEnergy

/-! ## Section 4: Master Packaging & Axiom Audit -/

/-- **Wave 41A Master Package (`wave41a_master_package`):**
Collects all three brand-new global pillars on the complex-frequency conservation law family:
1. Exact geometric boundary decay `‖B_3(ℓ)‖ ≤ 1 / |τ_ℓ|` vs. unconditional non-decay
   (`Cesàro(C_3) → 1`) and unboundedness of BOTH `C_3(ℓ)` and `W_ℓ`.
2. Uniform twisted resonance across ALL `ℓ ∈ ℤ` along any divergent ray `r_t = U^t r`, with exact
   Test-20 phase-slice difference expansion of the component Laurent amplitude `A_B(r, w)`.
3. One-sided resonant no-divergence criterion `0 ≤ liminf_{ℓ ∈ R} Re(S_ℓ)` and phase-free
   Fejér-weighted mean-square energy criterion `fejerEnergy L → 0`, both directly on frozen
   `Collatz.iter`. -/
theorem wave41a_master_package :
    ((∀ {ℓ : ℤ}, ℓ ≠ 0 → ‖geometricBoundary ℓ‖ ≤ 1 / |dyadicFreq ℓ|) ∧
     Tendsto
       (fun L : ℕ =>
         (1 / ((2 * L + 1 : ℕ) : ℂ)) *
           ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), twistedCutoffConst ℓ)
       atTop (nhds 1) ∧
     ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedCutoffConst ℓ‖)) ∧
     ¬ BddAbove (Set.range (fun ℓ : ℤ => ‖twistedHarmonicDefectLim ℓ‖))) ∧
    (∀ (B : DivComp) {r : ℕ}, inDivComp B r →
      compAmplitude B r 1 = (divFlux B : ℂ) ∧
      (∀ ℓ : ℤ, compFourierCoeff B ℓ = dyadicPhase ℓ (bernsteinHeight r) * compAmplitude B r (omegaPhase ℓ)) ∧
      (∀ {w : ℂ}, ‖w‖ = 1 →
        compAmplitude B r w =
          ∑' j : ℤ, ((phaseMass B r (-j - 1) - phaseMass B r (-j) : ℝ) : ℂ) * w ^ j) ∧
      Tendsto
        (fun t : ℕ =>
          ⨆ ℓ : ℤ,
            ‖(omegaPhase ℓ) ^ (-(t : ℤ)) * (rDiscInf (syrOdd r t) : ℂ) *
                (twistedTrace ℓ (syrOdd r t) / (syrOdd r t : ℂ)) -
              compAmplitude B r (omegaPhase ℓ)‖)
        atTop (nhds 0)) ∧
    (Tendsto twistedCutoffConst resonantFilter (nhds 0) ∧
     Filter.limsup (fun ℓ : ℤ => ‖twistedTotalDefectLim ℓ‖) resonantFilter = (∑' B : DivComp, divFlux B) ∧
     Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter = -(∑' B : DivComp, divFlux B) ∧
     ((∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
       0 ≤ Filter.liminf (fun ℓ : ℤ => (twistedTotalDefectLim ℓ).re) resonantFilter) ∧
     Tendsto fejerWeightSum atTop (nhds 1) ∧
     (∑' B : DivComp, (divFlux B) ^ 2) ≤ Filter.liminf fejerEnergy atTop ∧
     Filter.limsup fejerEnergy atTop ≤ (∑' B : DivComp, divFlux B) ^ 2 ∧
     ((∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) ↔
       Tendsto fejerEnergy atTop (nhds 0))) :=
  ⟨⟨fun h => geometricBoundary_norm_le h,
    twistedCutoffConst_cesaroMean_tendsto_one,
    twistedCutoffConst_not_bddAbove,
    twistedHarmonicDefectLim_not_bddAbove.2⟩,
   fun B _ hr =>
    ⟨(compAmplitude_one_eq_divFlux B _).1,
     fun ℓ => compFourierCoeff_eq_dyadicPhase_mul_compAmplitude B hr ℓ,
     fun hw => (compAmplitude_eq_tsum_phaseMass_diff B hr hw).2,
     (divergent_ray_uniform_twisted_resonance B hr).2⟩,
   ⟨twistedCutoffConst_tendsto_zero_along_resonant,
    resonant_twisted_defect_limsup_and_liminf.1,
    resonant_twisted_defect_limsup_and_liminf.2,
    all_orbits_bounded_iff_resonant_liminf_re_nonneg,
    fejerWeightSum_tendsto_one.2,
    fejerEnergy_bounds.1,
    fejerEnergy_bounds.2.2.1,
    all_orbits_bounded_iff_fejerEnergy_tendsto_zero⟩⟩

end Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy

#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_nonneg
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_le_half
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_le_abs_sub_int
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_add_int
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_neg
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_nonneg
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_zero_phase
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_eq_sum
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_mul_norm_sub_one_sq_le
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_le_inv_dist_sq
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerKernel_le_order
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.geometricBoundary_zero
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.geometricBoundary_zero_oscillation
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.geometricBoundary_norm_le
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.geometricBoundary_tendsto_zero
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.twistedCutoffConst_eq_one_sub_omega_mul_zetaRho1
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.norm_zetaRho1Lim_le
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.norm_twistedCutoffConst_le
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.twistedCutoffConst_cesaroMean_tendsto_one
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.primeProductPoly_nonneg
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.primeProductPoly_le_two_pow
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.primeProductPoly_cesaroMean_tendsto_one
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.twistedCutoffConst_not_bddAbove
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.twistedHarmonicDefectLim_not_bddAbove
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.inDivComp_iff_exists_phase
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.inPhaseSliceZ_compPhase_of_inDivComp
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compPhase_eq_of_inPhaseSliceZ
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compPhase_syrOdd
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compAmplitude_abs_summable
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compAmplitude_one_eq_divFlux
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compFourierCoeff_eq_dyadicPhase_mul_compAmplitude
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.atomicFourierCoeff_eq_tsum_compFourierCoeff
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.phaseMass_diff_eq_tsum_source
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.compAmplitude_eq_tsum_phaseMass_diff
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.divergent_ray_uniform_twisted_resonance
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.distToInt_mul_log2_three_ge_pow_nine
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.resonantFilter_neBot
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.twistedCutoffConst_tendsto_zero_along_resonant
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.atomicFourierCoeff_sub_unTwisted_le_eps
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.resonant_twisted_defect_limsup_and_liminf
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.all_orbits_bounded_iff_resonant_liminf_re_nonneg
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerWeightSum_tendsto_one
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.fejerEnergy_bounds
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.all_orbits_bounded_iff_fejerEnergy_tendsto_zero
#print axioms Collatz.Wave41.ResonantTwistedConservationAndFejerEnergy.wave41a_master_package




