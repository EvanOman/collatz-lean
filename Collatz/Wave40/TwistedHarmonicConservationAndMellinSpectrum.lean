import Collatz.Wave39.FiniteDepthSignedRestrictionAndDyadicMellin
import Mathlib.Data.List.TFAE

/-!
# Wave 40A — Complex-Frequency Twisted Harmonic Conservation Law Family at `s_ℓ = 1 - 2πi ℓ / log 2`, Exact Twisted Syracuse Transfer Equation, Exact Complex Defect `μ̂(ℓ)`, & Complete `ℓ`-Spectrum No-Divergence Equivalence

`Collatz.Conjecture` remains **open**. Every theorem in this module is kernel-verified directly
against frozen `Collatz.iter` (`Collatz/Statement.lean`) with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms, zero warnings, and strictly targeted imports.

## Pillar 1 — Twisted Stationary Syracuse Trace `H_ℓ(x)` & Exact Twisted Transfer Equation
For every integer frequency `ℓ : ℤ`, set `τ_ℓ = 2πℓ / log 2 = dyadicFreq ℓ` and
`ω_ℓ = 3^{-i τ_ℓ} = exp(-i (log 3) τ_ℓ)` (`‖ω_ℓ‖ = 1`), and define the twisted stationary
Syracuse trace on positive odd integers:
`H_ℓ(x) := ∑'_{n : ℕ} ω_ℓ^n * (ρ_{n+1}(x) - ρ_n(x))`.
1. `twistedTrace_summable`, `twistedTrace_zero_eq`, `twistedTrace_neg_eq_conj`,
   `twistedTrace_of_dvd_three`:
   - Absolute pointwise convergence with uniform bound `‖H_ℓ(x)‖ ≤ ∑'_n |ρ_{n+1}(x) - ρ_n(x)|`.
   - At `ℓ = 0`: `H_0(x) = syrLimit x - 1`.
   - Hermitian conjugation symmetry `H_{-ℓ}(x) = conj(H_ℓ(x))`.
   - Exact multiple-of-3 pinning: `3 ∣ x → H_ℓ(x) = -1` for every `ℓ : ℤ`.
2. `twistedTrace_transfer_eq`:
   With the complex Syracuse transfer operator
   `(L_ℂ f)(y) = ∑'_{a ≥ 1, 2^a y ≡ 1 mod 3} (3 / 2^a) * f((2^a y - 1) / 3)`,
   joint absolute summability yields the exact twisted transfer equation on every positive odd `y`:
   `(L_ℂ H_ℓ)(y) = ω_ℓ⁻¹ * H_ℓ(y) - ω_ℓ⁻¹ * (ρ_1(y) - 1)`
   (equivalently `ω_ℓ * (L_ℂ H_ℓ)(y) = H_ℓ(y) - (ρ_1(y) - 1)`).

## Pillar 2 — Doubling Invariance, Twisted Attenuation Factor, & Complex-Frequency Conservation Law
1. `dyadic_phase_mul_two_pow_invariant`: for all `ℓ : ℤ`, `a : ℕ`, `y > 0`,
   `(2^a * y)^{i τ_ℓ} = y^{i τ_ℓ}`.
2. `twisted_attenuation_factor_identity`: with
   `twistedLoss ℓ x := 1 - (3x / (3x + 1)) * exp(i τ_ℓ log(1 + 1 / (3x)))`,
   every odd `x ≥ 1` satisfies the exact one-step identity
   `ω_ℓ * (3x / (3x + 1)) * (U x)^{i τ_ℓ} = x^{i τ_ℓ} * (1 - twistedLoss ℓ x)`
   together with `‖twistedLoss ℓ x‖ ≤ (1 + |τ_ℓ|) / (3x)` and `twistedLoss 0 x = 1 / (3x + 1)`.
3. `twisted_mellin_telescoping_and_conservation_law`:
   - For every `n : ℕ` and `ℓ : ℤ`, the full-line Mellin sum `I_n(ℓ) = lim_{X → ∞} ω_ℓ^n ∑_{y < X odd} ((ρ_{n+1}(y) - ρ_n(y)) / y) y^{i τ_ℓ}`
     converges and satisfies `I_n(ℓ) → atomicFourierCoeff ℓ` as `n → ∞`, with exact one-step
     twisted telescoping
     `I_{n+1}(ℓ) - I_n(ℓ) = - ∑'_{x odd} ω_ℓ^n ((ρ_{n+1}(x) - ρ_n(x)) / x) x^{i τ_ℓ} twistedLoss ℓ x`.
   - Joint absolute summability yields the exact complex-frequency conservation law for every `ℓ : ℤ`:
     `C_3(ℓ) = ∑'_{x odd} ((H_ℓ(x) + 1) / x) x^{i τ_ℓ} twistedLoss ℓ x + atomicFourierCoeff ℓ`,
     where `C_3(ℓ) = I_0(ℓ) + ∑'_{x odd} (1 / x) x^{i τ_ℓ} twistedLoss ℓ x` reduces identically at
     `ℓ = 0` to Wave 35A's `(1 / 2) log(4 / 3) = harmonicDefectLim + ∑'_B divFlux B`.

## Pillar 3 — Complete `ℓ`-Spectrum No-Divergence Equivalence & Parseval / Wiener Energy Bounds
1. `all_orbits_bounded_iff_mellin_spectrum_vanishes`: 4-way `List.TFAE` directly on frozen
   `Collatz.iter` between boundedness of all positive orbits, `∀ ℓ, atomicFourierCoeff ℓ = 0`,
   `atomicFourierCoeff 0 = 0`, and `‖atomicFourierCoeff ℓ‖ → 0` as `ℓ → ∞`.
2. `twisted_spectrum_parseval_energy_bound`: unconditional total-variation Fourier bound
   `‖atomicFourierCoeff ℓ‖ ≤ ∑'_α |atomicMass α|`, Wiener `L²` identity and energy inequality
   `∑'_α (atomicMass α)^2 = lim_{L → ∞} (1 / (2L + 1)) ∑_{|ℓ| ≤ L} ‖atomicFourierCoeff ℓ‖^2 ≤ (∑'_α |atomicMass α|)^2`
   with exact equality iff atomic mass concentrates on at most one phase mod `1`, plus the exact
   `∑'_B divFlux B` specialization under nonnegative atomic mass or single-phase concentration.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum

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
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 0: Shared Elementary Helpers & Complex Phase Definitions -/

section Helpers40A

/-- Dyadic-resonance base-3 phase multiplier `ω_ℓ = 3^{-i τ_ℓ} = exp(-i (log 3) τ_ℓ)`. -/
noncomputable def omegaPhase (ℓ : ℤ) : ℂ :=
  cPhase (-dyadicFreq ℓ * Real.log 3)

/-- Dyadic-resonance multiplicative phase `y^{i τ_ℓ} = exp(i τ_ℓ log y)` for `y > 0`. -/
noncomputable def dyadicPhase (ℓ : ℤ) (y : ℝ) : ℂ :=
  cPhase (dyadicFreq ℓ * Real.log y)

private theorem cPhase_zero_40a : cPhase 0 = 1 := by
  unfold cPhase; simp

private theorem cPhase_add_40a (a b : ℝ) : cPhase (a + b) = cPhase a * cPhase b := by
  unfold cPhase; push_cast; rw [← Complex.exp_add]; congr 1; ring

private theorem cPhase_neg_40a (θ : ℝ) : cPhase (-θ) = (cPhase θ)⁻¹ := by
  unfold cPhase; push_cast; rw [← Complex.exp_neg]; congr 1; ring

private theorem cPhase_norm_40a (θ : ℝ) : ‖cPhase θ‖ = 1 := by
  unfold cPhase; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private theorem cPhase_conj_40a (θ : ℝ) : starRingEnd ℂ (cPhase θ) = cPhase (-θ) := by
  unfold cPhase; rw [← Complex.exp_conj]; simp

private theorem cPhase_two_pi_int_40a (m : ℤ) : cPhase (2 * Real.pi * (m : ℝ)) = 1 := by
  unfold cPhase
  have h : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I m

private theorem cPhase_nat_mul_40a (n : ℕ) (θ : ℝ) : (cPhase θ) ^ n = cPhase ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [cPhase_zero_40a]
  | succ n ih =>
    push_cast
    rw [pow_succ, ih, ← cPhase_add_40a]
    congr 1; ring

/-- Elementary chord-length bound `‖e^{iθ} - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
private theorem norm_cPhase_sub_one_le_40a (θ : ℝ) : ‖cPhase θ - 1‖ ≤ |θ| := by
  have hsq : ‖cPhase θ - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hns : ‖cPhase θ - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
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
    rw [hns]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (cPhase θ - 1), abs_nonneg θ]

theorem omegaPhase_zero : omegaPhase 0 = 1 := by
  unfold omegaPhase dyadicFreq; simp [cPhase_zero_40a]

theorem omegaPhase_norm (ℓ : ℤ) : ‖omegaPhase ℓ‖ = 1 :=
  cPhase_norm_40a _

theorem omegaPhase_ne_zero (ℓ : ℤ) : omegaPhase ℓ ≠ 0 := by
  intro h
  have := omegaPhase_norm ℓ
  rw [h, norm_zero] at this
  norm_num at this

theorem omegaPhase_neg (ℓ : ℤ) : omegaPhase (-ℓ) = starRingEnd ℂ (omegaPhase ℓ) := by
  unfold omegaPhase dyadicFreq
  rw [cPhase_conj_40a]
  congr 1; push_cast; ring

theorem omegaPhase_inv (ℓ : ℤ) : (omegaPhase ℓ)⁻¹ = cPhase (dyadicFreq ℓ * Real.log 3) := by
  unfold omegaPhase
  rw [← cPhase_neg_40a]
  congr 1; ring

theorem omegaPhase_pow (ℓ : ℤ) (n : ℕ) :
    (omegaPhase ℓ) ^ n = cPhase (-(n : ℝ) * dyadicFreq ℓ * Real.log 3) := by
  unfold omegaPhase
  rw [cPhase_nat_mul_40a]
  congr 1; ring

theorem dyadicPhase_zero (y : ℝ) : dyadicPhase 0 y = 1 := by
  unfold dyadicPhase dyadicFreq; simp [cPhase_zero_40a]

theorem dyadicPhase_norm (ℓ : ℤ) (y : ℝ) : ‖dyadicPhase ℓ y‖ = 1 :=
  cPhase_norm_40a _

theorem dyadicPhase_neg (ℓ : ℤ) (y : ℝ) : dyadicPhase (-ℓ) y = starRingEnd ℂ (dyadicPhase ℓ y) := by
  unfold dyadicPhase dyadicFreq
  rw [cPhase_conj_40a]
  congr 1; push_cast; ring

private theorem twoVal_of_odd_40a {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    unfold twoVal
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

private theorem twoVal_two_mul_40a {n : ℕ} (hn : 0 < n) : twoVal (2 * n) = twoVal n + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm]
  conv_lhs => unfold twoVal
  have hev : (m + 1) % 2 = 0 := by omega
  have hdiv : (m + 1) / 2 = n := by omega
  simp [hev, hdiv]

private theorem twoVal_spec_40a {n : ℕ} (hn : 0 < n) :
    2 ^ twoVal n * (n / 2 ^ twoVal n) = n ∧ (n / 2 ^ twoVal n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm_pos : 0 < m := by omega
      have hsub := ih m (by omega) hm_pos
      rw [twoVal_two_mul_40a hm_pos, pow_succ']
      have hdiv : 2 * m / (2 * 2 ^ twoVal m) = m / 2 ^ twoVal m :=
        Nat.mul_div_mul_left m (2 ^ twoVal m) (by decide)
      rw [hdiv]
      exact ⟨by rw [mul_assoc, hsub.1], hsub.2⟩
    · have hodd : n % 2 = 1 := by omega
      rw [twoVal_of_odd_40a hodd]
      simpa using hodd

private theorem twoVal_unique_40a {n a y : ℕ} (hy : y % 2 = 1) (h : 2 ^ a * y = n) :
    twoVal n = a ∧ n / 2 ^ a = y := by
  have hy_pos : 0 < y := by omega
  have hdiv : n / 2 ^ a = y := by rw [← h, Nat.mul_div_right y (by positivity)]
  have hval : ∀ k : ℕ, twoVal (2 ^ k * y) = k := by
    intro k
    induction k with
    | zero => simpa using twoVal_of_odd_40a hy
    | succ k ih => rw [pow_succ', mul_assoc, twoVal_two_mul_40a (by positivity), ih]
  rw [← h, hval a]
  exact ⟨rfl, by simpa [h] using hdiv⟩

private theorem syr_spec_40a (x : ℕ) :
    2 ^ syrVal x * syr x = 3 * x + 1 ∧ syr x % 2 = 1 :=
  twoVal_spec_40a (Nat.succ_pos (3 * x))

private theorem syrVal_pos_40a {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x := by
  obtain ⟨m, hm⟩ : ∃ m, 3 * x + 1 = 2 * m := ⟨(3 * x + 1) / 2, by omega⟩
  have hm_pos : 0 < m := by omega
  change 1 ≤ twoVal (3 * x + 1)
  rw [hm, twoVal_two_mul_40a hm_pos]
  omega

private theorem syrVal_of_preimage_40a {y a : ℕ} (hy : y % 2 = 1) (ha : 1 ≤ a)
    (hmod : (2 ^ a * y) % 3 = 1) :
    syrVal ((2 ^ a * y - 1) / 3) = a ∧ syr ((2 ^ a * y - 1) / 3) = y ∧
      ((2 ^ a * y - 1) / 3) % 2 = 1 := by
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h2ay_pos : 1 ≤ 2 ^ a * y := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have : 1 ≤ y := by omega
    nlinarith
  have h3x : 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by omega
  have hu := twoVal_unique_40a hy h3x.symm
  have hxodd : ((2 ^ a * y - 1) / 3) % 2 = 1 := by
    have hev : (2 ^ a * y) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2a y)
    omega
  refine ⟨hu.1, ?_, hxodd⟩
  change (3 * ((2 ^ a * y - 1) / 3) + 1) / 2 ^ twoVal (3 * ((2 ^ a * y - 1) / 3) + 1) = y
  rw [hu.1, hu.2]

private theorem syrOdd_add_40a (x a b : ℕ) :
    syrOdd x (a + b) = syrOdd (syrOdd x a) b := by
  induction a generalizing x with
  | zero => simp [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrOdd_succ_40a (x k : ℕ) : syrOdd x (k + 1) = syr (syrOdd x k) := by
  simpa [syrOdd, Collatz.Wave18.SeventyFourPinningAndEscapeDecay.syrIter, syrCIter] using syrOdd_add_40a x k 1

private theorem rDisc_nonneg_40a (x : ℕ) : 0 ≤ rDisc x := by
  unfold rDisc; positivity

private theorem rDisc_le_one_40a (x : ℕ) : rDisc x ≤ 1 := by
  unfold rDisc; rw [div_le_one (by positivity)]; linarith

private theorem one_sub_rDisc_40a (x : ℕ) : 1 - rDisc x = 1 / (3 * (x : ℝ) + 1) := by
  unfold rDisc
  have hne : 3 * (x : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

private theorem rDiscProd_nonneg_40a (x k : ℕ) : 0 ≤ rDiscProd x k := by
  unfold rDiscProd; exact Finset.prod_nonneg fun _ _ => rDisc_nonneg_40a _

private theorem rDiscProd_succ_40a (x k : ℕ) :
    rDiscProd x (k + 1) = rDiscProd x k * rDisc (syrOdd x k) := by
  unfold rDiscProd; rw [Finset.prod_range_succ]

private theorem abs_syrDiff_le_40a (n x : ℕ) : |syrDiff n x| ≤ 3 * (2 : ℝ) ^ n := by
  unfold syrDiff
  have h1 := syrDensity_le_two_pow (n + 1) x
  have h0 := syrDensity_le_two_pow n x
  have hn1 := syrDensity_nonneg (n + 1) x
  have hn0 := syrDensity_nonneg n x
  rw [pow_succ'] at h1
  rw [abs_le]
  constructor <;> linarith

/-- Bijection between admissible dyadic preimage exponents `{a | 1 ≤ a ∧ (2^a y) % 3 = 1}`
and odd Syracuse preimages `{x | x % 2 = 1 ∧ syr x = y}`. -/
private def syrPreimageEquiv_40a {y : ℕ} (hy : y % 2 = 1) :
    { a : ℕ // 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 } ≃ { x : ℕ // x % 2 = 1 ∧ syr x = y } where
  toFun a := ⟨(2 ^ a.1 * y - 1) / 3,
    let h := syrVal_of_preimage_40a hy a.2.1 a.2.2
    ⟨h.2.2, h.2.1⟩⟩
  invFun x := ⟨syrVal x.1,
    ⟨syrVal_pos_40a x.2.1, by
      have hsp := (syr_spec_40a x.1).1
      rw [x.2.2] at hsp; omega⟩⟩
  left_inv a := Subtype.ext (syrVal_of_preimage_40a hy a.2.1 a.2.2).1
  right_inv x := Subtype.ext (by
    dsimp only
    have hsp := (syr_spec_40a x.1).1
    rw [x.2.2] at hsp; omega)

private theorem inv_sq_sum_le_two_40a :
    Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ∧
    (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    intro N
    cases N with
    | zero => norm_num
    | succ M =>
      have htel : ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          1 - 1 / ((M + 1 : ℕ) : ℝ) := by
        induction M with
        | zero => norm_num
        | succ M ih => rw [Finset.sum_range_succ, ih]; ring
      have hshift : ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
          1 + ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_range_succ']
        norm_num
        ring
      rw [hshift]
      have hle_t : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          ∑ k ∈ Finset.range M, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hdiff : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        have hrhs : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) =
            1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']; linarith
        rw [hrhs]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hle12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show k + 1 ≤ k + 2 by omega)
        rw [sq]
        exact mul_le_mul_of_nonneg_right hle12 h2.le
      have hpos_m : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
      linarith [htel]
  have hs := summable_of_sum_range_le (fun _ => by positivity) hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

end Helpers40A

/-! ## Section 1: Pillar 1 — Twisted Stationary Syracuse Trace `H_ℓ(x)` & Exact Twisted Transfer Equation -/

section Pillar1TwistedTraceAndTransfer

/-- Twisted stationary Syracuse trace at integer frequency `ℓ : ℤ`:
`H_ℓ(x) := ∑'_{n : ℕ} ω_ℓ^n * (ρ_{n+1}(x) - ρ_n(x))`, where `ω_ℓ = 3^{-i τ_ℓ}`. -/
noncomputable def twistedTrace (ℓ : ℤ) (x : ℕ) : ℂ :=
  ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)

/-- Complex Syracuse transfer operator on `ℕ → ℂ`:
`(L_ℂ f)(y) = ∑'_{a ≥ 1, (2^a * y) % 3 = 1} (3 / 2^a) * f((2^a * y - 1) / 3)`. -/
noncomputable def syrOpℂ (f : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑' a : ℕ,
    if 1 ≤ a ∧ (2 ^ a * y) % 3 = 1 then
      ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) * f ((2 ^ a * y - 1) / 3)
    else 0

/-- Equivalence between the dyadic-exponent and odd-preimage forms of `syrOpℂ` on odd `y`. -/
theorem syrOpℂ_eq_tsum_odd_preimage (f : ℕ → ℂ) {y : ℕ} (hy : y % 2 = 1) :
    syrOpℂ f y =
      ∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * f x else 0 := by
  let P : ℕ → Prop := fun a => 1 ≤ a ∧ (2 ^ a * y) % 3 = 1
  let Q : ℕ → Prop := fun x => x % 2 = 1 ∧ syr x = y
  let e := syrPreimageEquiv_40a hy
  unfold syrOpℂ
  have h1 : (∑' a : ℕ, if P a then ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) * f ((2 ^ a * y - 1) / 3) else 0) =
      ∑' a : { a : ℕ // P a }, ((3 / (2 : ℝ) ^ a.1 : ℝ) : ℂ) * f ((2 ^ a.1 * y - 1) / 3) := by
    rw [← tsum_subtype_eq_of_support_subset (s := { a : ℕ | P a })]
    · refine tsum_congr fun a => ?_
      have ha : P a.1 := a.2
      simp only [ha, ↓reduceIte]
    · intro a ha
      by_contra hna
      have hna' : ¬ P a := hna
      apply ha
      simp only [hna', ↓reduceIte]
  have h2 : (∑' x : ℕ, if Q x then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * f x else 0) =
      ∑' x : { x : ℕ // Q x }, ((3 / (2 : ℝ) ^ syrVal x.1 : ℝ) : ℂ) * f x.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := { x : ℕ | Q x })]
    · refine tsum_congr fun x => ?_
      have hx : Q x.1 := x.2
      simp only [hx, ↓reduceIte]
    · intro x hx
      by_contra hnx
      have hnx' : ¬ Q x := hnx
      apply hx
      simp only [hnx', ↓reduceIte]
  rw [h1, h2, ← e.tsum_eq]
  refine tsum_congr fun a => ?_
  dsimp [e, syrPreimageEquiv_40a]
  rw [(syrVal_of_preimage_40a hy a.2.1 a.2.2).1]

/-- **Pillar 1.1a (`twistedTrace_summable`):**
For every `ℓ : ℤ` and every odd `x`, the defining series of `H_ℓ(x)` converges absolutely
with a frequency-uniform norm bound `‖H_ℓ(x)‖ ≤ ∑'_n |ρ_{n+1}(x) - ρ_n(x)|`. -/
theorem twistedTrace_summable (ℓ : ℤ) {x : ℕ} (hx : x % 2 = 1) :
    Summable (fun n : ℕ => (omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)) ∧
    Summable (fun n : ℕ => ‖(omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)‖) ∧
    ‖twistedTrace ℓ x‖ ≤ ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x| := by
  have hnorm_eq : ∀ n : ℕ,
      ‖(omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)‖ =
        |syrDensity (n + 1) x - syrDensity n x| := fun n => by
    rw [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hns : Summable (fun n : ℕ => ‖(omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)‖) :=
    (syracuse_density_pointwise_abs_summable hx).congr fun n => (hnorm_eq n).symm
  have hs : Summable (fun n : ℕ => (omegaPhase ℓ) ^ n * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)) :=
    Summable.of_norm hns
  refine ⟨hs, hns, ?_⟩
  unfold twistedTrace
  exact (norm_tsum_le_tsum_norm hns).trans_eq (tsum_congr hnorm_eq)

/-- **Pillar 1.1b (`twistedTrace_zero_eq`):**
At `ℓ = 0`, `H_0(x) = syrLimit x - 1` for every positive odd `x`. -/
theorem twistedTrace_zero_eq {x : ℕ} (hx : x % 2 = 1) :
    twistedTrace 0 x = ((syrLimit x - 1 : ℝ) : ℂ) := by
  unfold twistedTrace
  simp only [omegaPhase_zero, one_pow, one_mul]
  rw [← Complex.ofReal_tsum]
  congr 1
  have hs : Summable (fun n : ℕ => syrDensity (n + 1) x - syrDensity n x) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using syracuse_density_pointwise_abs_summable hx)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (syrDensity (n + 1) x - syrDensity n x) =
      syrDensity N x - 1 := by
    intro N
    induction N with
    | zero => simp [syrDensity_zero]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have ht1 := hs.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ => syrDensity N x - 1) atTop (nhds (syrLimit x - 1)) :=
    (syracuse_density_pointwise_limit_exists.1 x hx).1.sub tendsto_const_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hpart N).symm)

/-- **Pillar 1.1c (`twistedTrace_neg_eq_conj`):**
Hermitian conjugation symmetry `H_{-ℓ}(x) = conj(H_ℓ(x))`. -/
theorem twistedTrace_neg_eq_conj (ℓ : ℤ) (x : ℕ) :
    twistedTrace (-ℓ) x = starRingEnd ℂ (twistedTrace ℓ x) := by
  unfold twistedTrace
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, omegaPhase_neg]

/-- **Pillar 1.1d (`twistedTrace_of_dvd_three`):**
For every `ℓ : ℤ` and every multiple of `3`, `H_ℓ(3m) = -1` identically. -/
theorem twistedTrace_of_dvd_three (ℓ : ℤ) {x : ℕ} (hx : 3 ∣ x) :
    twistedTrace ℓ x = -1 := by
  unfold twistedTrace
  rw [tsum_eq_single 0]
  · simp [syrDensity_zero, syrDensity_zero_of_dvd_three (by omega : 1 ≤ 1) hx]
  · intro n hn
    have h1 : 1 ≤ n := by omega
    have h2 : 1 ≤ n + 1 := by omega
    rw [syrDensity_zero_of_dvd_three h2 hx, syrDensity_zero_of_dvd_three h1 hx]
    simp

/-- Joint absolute summability of `(n, x) ↦ (3 / 2^{syrVal x}) * |ρ_{n+1}(x) - ρ_n(x)|` over
odd preimages `syr x = y` and depths `n : ℕ`. -/
private theorem transfer_twistedTrace_joint_abs_summable {y : ℕ} (hy : y % 2 = 1) :
    Summable (fun p : ℕ × ℕ =>
      if p.2 % 2 = 1 ∧ syr p.2 = y then
        (3 / (2 : ℝ) ^ syrVal p.2) * |syrDensity (p.1 + 1) p.2 - syrDensity p.1 p.2|
      else 0) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  let F : ℕ → ℕ → ℝ := fun n x =>
    if x % 2 = 1 ∧ syr x = y then
      (3 / (2 : ℝ) ^ syrVal x) * |syrDensity (n + 1) x - syrDensity n x|
    else 0
  -- Rewrite `F n x = y * (rDisc x * |syrRecipDiff n x|)` on preimages `syr x = y`
  have hF_eq : ∀ n x : ℕ, F n x =
      if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |syrRecipDiff n x|) else 0 := by
    intro n x
    dsimp [F]
    split_ifs with hx
    · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hrat := rDisc_ratio_eq hx.1 hx.2
      unfold syrRecipDiff syrDiff
      simp only [hx.1, ↓reduceIte, abs_div, abs_of_pos hx_pos]
      have hmul : (y : ℝ) * (rDisc x * (1 / (x : ℝ))) = 3 / (2 : ℝ) ^ syrVal x := by
        rw [hrat]; field_simp [hy_pos.ne']
      calc (3 / (2 : ℝ) ^ syrVal x) * |syrDensity (n + 1) x - syrDensity n x|
          = ((y : ℝ) * (rDisc x * (1 / (x : ℝ)))) * |syrDensity (n + 1) x - syrDensity n x| := by rw [hmul]
        _ = (y : ℝ) * (rDisc x * (|syrDensity (n + 1) x - syrDensity n x| / (x : ℝ))) := by ring
    · rfl
  -- Row summability for each fixed `n` (uniform `|syrDiff n x| ≤ 3 * 2^n` against `L(1)(y) ≤ 2`)
  have hrow_one : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (3 : ℝ) / (2 : ℝ) ^ syrVal x else 0) := by
    have h0 := (syrDensity_step 0 hy).summable
    exact h0.congr fun x => by simp [syrDensity_zero]
  have hrow : ∀ n : ℕ, Summable (F n) := fun n => by
    refine (hrow_one.mul_right (3 * (2 : ℝ) ^ n)).of_nonneg_of_le
      (fun x => by dsimp [F]; split_ifs <;> positivity) fun x => ?_
    dsimp [F]
    split_ifs with hx
    · exact mul_le_mul_of_nonneg_left (abs_syrDiff_le_40a n x) (by positivity)
    · simp
  -- Bound the `extCut` piece of row `n` by `6 * y * (2 / 3)^n`
  have hext_row : ∀ n : ℕ,
      Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) ∧
      (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) ≤
        6 * (y : ℝ) * (2 / 3 : ℝ) ^ n := by
    intro n
    have hdom_x : ∀ x : ℕ,
        (if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) ≤
        if x % 2 = 1 ∧ syr x = y ∧ 3 ^ n ≤ x then (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0 := by
      intro x
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · by_cases hge : 3 ^ n ≤ x
        · simp only [hx, hge, and_self, ↓reduceIte]
          have hrew : (y : ℝ) * (rDisc x * |extCut n x|) =
              (3 / (2 : ℝ) ^ syrVal x) * |syrDiff n x| := by
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
            have hrat := rDisc_ratio_eq hx.1 hx.2
            unfold extCut syrRecipDiff
            simp only [hge, hx.1, ↓reduceIte, abs_div, abs_of_pos hx_pos]
            have hmul : (y : ℝ) * (rDisc x * (1 / (x : ℝ))) = 3 / (2 : ℝ) ^ syrVal x := by
              rw [hrat]; field_simp [hy_pos.ne']
            calc (y : ℝ) * (rDisc x * (|syrDiff n x| / (x : ℝ)))
                = ((y : ℝ) * (rDisc x * (1 / (x : ℝ)))) * |syrDiff n x| := by ring
              _ = (3 / (2 : ℝ) ^ syrVal x) * |syrDiff n x| := by rw [hmul]
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (abs_syrDiff_le_40a n x) (by positivity)
        · simp [hx, extCut, hge]
      · simp only [hx, ↓reduceIte]
        split_ifs <;> positivity
    have hsum_rhs : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y ∧ 3 ^ n ≤ x then (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0) :=
      (hrow_one.mul_right (3 * (2 : ℝ) ^ n)).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity)
        (fun x => by by_cases h1 : x % 2 = 1 <;> by_cases h2 : syr x = y <;> by_cases h3 : 3 ^ n ≤ x <;> simp [h1, h2, h3])
    have hsum_lhs : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) :=
      hsum_rhs.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg hy_pos.le (mul_nonneg (rDisc_nonneg_40a _) (abs_nonneg _)); exact le_rfl]) hdom_x
    refine ⟨hsum_lhs, (hsum_lhs.tsum_le_tsum hdom_x hsum_rhs).trans ?_⟩
    -- Reindex `x ↦ a = syrVal x` via `syrPreimageEquiv_40a hy`: every `x ≥ 3^n` satisfies `2^a * y ≥ 3^{n+1}`!
    have hex_a0 : ∃ a : ℕ, 3 ^ (n + 1) ≤ 2 ^ a * y := by
      refine ⟨3 ^ (n + 1), ?_⟩
      have h1 : 3 ^ (n + 1) ≤ 2 ^ (3 ^ (n + 1)) := le_of_lt Nat.lt_two_pow_self
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    classical
    let a₀ : ℕ := Nat.find hex_a0
    have ha₀_spec : 3 ^ (n + 1) ≤ 2 ^ a₀ * y := Nat.find_spec hex_a0
    -- Bound every term by the geometric tail `a ≥ a₀`
    have htail_ge : ∀ x : ℕ,
        (if x % 2 = 1 ∧ syr x = y ∧ 3 ^ n ≤ x then (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0) ≤
        if x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x then (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0 := by
      intro x
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hsp := (syr_spec_40a x).1
        rw [h1.2.1] at hsp
        have hge3 : 3 ^ (n + 1) ≤ 2 ^ syrVal x * y := by
          rw [hsp, pow_succ']; have := h1.2.2; omega
        exact h2 ⟨h1.1, h1.2.1, Nat.find_min' hex_a0 hge3⟩
      · positivity
      · exact le_rfl
    have hsum_a0_x : Summable (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x then (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0) :=
      (hrow_one.mul_right (3 * (2 : ℝ) ^ n)).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity)
        (fun x => by by_cases h1 : x % 2 = 1 <;> by_cases h2 : syr x = y <;> by_cases ha : a₀ ≤ syrVal x <;> simp [h1, h2, ha])
    refine (hsum_rhs.tsum_le_tsum htail_ge hsum_a0_x).trans ?_
    -- Compare the `x`-sum with `∑'_{a ≥ a₀} (3 / 2^a) * (3 * 2^n)` via injective map `x ↦ syrVal x`
    have hgeom : HasSum (fun j : ℕ => (3 / (2 : ℝ) ^ (a₀ + j)) * (3 * (2 : ℝ) ^ n))
        ((6 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n)) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
        ((3 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n))
      have hrhs : (3 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n) * (1 - 1 / 2)⁻¹ =
          (6 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n) := by ring
      rw [hrhs] at hg
      refine hg.congr_fun fun j => ?_
      rw [pow_add, one_div_pow]
      field_simp [show (2 : ℝ) ^ a₀ ≠ 0 by positivity, show (2 : ℝ) ^ j ≠ 0 by positivity]
    have hsum_x_le_geom : (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x then
        (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0) ≤
        (6 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n) := by
      rw [← hgeom.tsum_eq]
      refine hsum_a0_x.tsum_le_of_sum_range_le fun N => ?_
      -- Map each `x < N` with `x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x` injectively to `syrVal x - a₀`
      let S := (Finset.range N).filter (fun x => x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x)
      have hrew : ∑ x ∈ Finset.range N, (if x % 2 = 1 ∧ syr x = y ∧ a₀ ≤ syrVal x then
          (3 / (2 : ℝ) ^ syrVal x) * (3 * (2 : ℝ) ^ n) else 0) =
          ∑ x ∈ S, (3 / (2 : ℝ) ^ (a₀ + (syrVal x - a₀))) * (3 * (2 : ℝ) ^ n) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxa : a₀ ≤ syrVal x := (Finset.mem_filter.mp hx).2.2.2
        rw [Nat.add_sub_of_le hxa]
      rw [hrew]
      have hinj : Set.InjOn (fun x : ℕ => syrVal x - a₀) (S : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        dsimp only at heq
        have ha1 : a₀ ≤ syrVal x₁ := h1.2.2
        have ha2 : a₀ ≤ syrVal x₂ := h2.2.2
        have hv : syrVal x₁ = syrVal x₂ := by omega
        have hsp1 := (syr_spec_40a x₁).1
        have hsp2 := (syr_spec_40a x₂).1
        rw [h1.2.1] at hsp1; rw [h2.2.1, ← hv] at hsp2
        omega
      rw [← Finset.sum_image (f := fun b : ℕ => (3 / (2 : ℝ) ^ (a₀ + b)) * (3 * (2 : ℝ) ^ n)) hinj]
      exact hgeom.summable.sum_le_tsum _ fun _ _ => by positivity
    refine hsum_x_le_geom.trans ?_
    have ha₀_r : (3 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ a₀ * (y : ℝ) := by exact_mod_cast ha₀_spec
    have hinv_le : 1 / (2 : ℝ) ^ a₀ ≤ (y : ℝ) / (3 : ℝ) ^ (n + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (6 / (2 : ℝ) ^ a₀) * (3 * (2 : ℝ) ^ n)
        = 18 * (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ a₀) := by ring
      _ ≤ 18 * (2 : ℝ) ^ n * ((y : ℝ) / (3 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 6 * (y : ℝ) * (2 / 3 : ℝ) ^ n := by
          rw [pow_succ, div_pow]
          field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]
          ring
  -- Bound the localized-source piece of row `n` and sum over `n : ℕ` using `deterministic_visit_bound`
  obtain ⟨C_y, hCy_pos, hvisit⟩ := deterministic_visit_bound hy
  have hsrc_row : ∀ n m : ℕ, m < n →
      Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then
        (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|) else 0) ∧
      (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then
        (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|) else 0) ≤
        (y : ℝ) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z| := by
    intro n m hmn
    have hiter_le : ∀ x : ℕ,
        (if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|) else 0) ≤
        (y : ℝ) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then
            rDiscProd z (n - m) * |locSource m z| else 0) := by
      intro x
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · simp only [hx, and_self, true_and, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ hy_pos.le
        rw [discPushIter_eq_sum_of_support_lt (fun z hz => locSource_eq_zero_of_ge hz)
          (fun z hz => locSource_eq_zero_of_even hz)]
        calc rDisc x * |∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then rDiscProd z (n - 1 - m) * locSource m z else 0|
            ≤ rDisc x * ∑ z ∈ Finset.range (3 ^ (m + 1)),
              |if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then rDiscProd z (n - 1 - m) * locSource m z else 0| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (rDisc_nonneg_40a x)
          _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
              rDisc x * |if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then rDiscProd z (n - 1 - m) * locSource m z else 0| :=
              Finset.mul_sum _ _ _
          _ = ∑ z ∈ Finset.range (3 ^ (m + 1)),
              if z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then rDiscProd z (n - m) * |locSource m z| else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              split_ifs with hz
              · have hsub : n - m = (n - 1 - m) + 1 := by omega
                rw [hsub, rDiscProd_succ_40a, hz.2, abs_mul, abs_of_nonneg (rDiscProd_nonneg_40a z _)]
                ring
              · simp
      · simp only [hx, ↓reduceIte]
        exact mul_nonneg hy_pos.le (Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact mul_nonneg (rDiscProd_nonneg_40a z _) (abs_nonneg _); exact le_rfl])
    -- The RHS has finite support in `x` (contained in `(range (3^(m+1))).image (fun z => syrOdd z (n - 1 - m))`)!
    let Sx : Finset ℕ := (Finset.range (3 ^ (m + 1))).image (fun z => syrOdd z (n - 1 - m))
    have hrhs_supp : ∀ x : ℕ, x ∉ Sx →
        (y : ℝ) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then
            rDiscProd z (n - m) * |locSource m z| else 0) = 0 := by
      intro x hxS
      have h0 : ∑ z ∈ Finset.range (3 ^ (m + 1)),
          (if x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then
            rDiscProd z (n - m) * |locSource m z| else 0) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        split_ifs with h
        · exfalso; exact hxS (Finset.mem_image.mpr ⟨z, hz, h.2.2.2⟩)
        · rfl
      rw [h0, mul_zero]
    have hsum_rhs : Summable (fun x : ℕ => (y : ℝ) * ∑ z ∈ Finset.range (3 ^ (m + 1)),
        (if x % 2 = 1 ∧ syr x = y ∧ z % 2 = 1 ∧ syrOdd z (n - 1 - m) = x then
          rDiscProd z (n - m) * |locSource m z| else 0)) :=
      summable_of_ne_finset_zero hrhs_supp
    have hsum_lhs : Summable (fun x : ℕ => if x % 2 = 1 ∧ syr x = y then
        (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|) else 0) :=
      hsum_rhs.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg hy_pos.le (mul_nonneg (rDisc_nonneg_40a _) (abs_nonneg _)); exact le_rfl]) hiter_le
    refine ⟨hsum_lhs, (hsum_lhs.tsum_le_tsum hiter_le hsum_rhs).trans_eq ?_⟩
    rw [tsum_eq_sum hrhs_supp, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    have hmem_x : syrOdd z (n - 1 - m) ∈ Sx := Finset.mem_image.mpr ⟨z, hz, rfl⟩
    rw [Finset.sum_eq_single (syrOdd z (n - 1 - m))]
    · have hsub : n - m = (n - 1 - m) + 1 := by omega
      by_cases hzo : z % 2 = 1
      · have hxo : syrOdd z (n - 1 - m) % 2 = 1 := by
          induction (n - 1 - m) with
          | zero => exact hzo
          | succ k _ => rw [syrOdd_succ_40a]; exact (syr_spec_40a _).2
        have hsy : syr (syrOdd z (n - 1 - m)) = syrOdd z (n - m) := by
          rw [hsub, syrOdd_succ_40a]
        by_cases hhit : syrOdd z (n - m) = y
        · simp [hzo, hxo, hsy, hhit]
        · simp [hzo, hxo, hsy, hhit]
      · simp [hzo]
    · intro x _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot hmem_x)
  -- Combine ext + source bounds for each row `n` and sum over `n : ℕ`
  have hrow_le : ∀ n : ℕ, ∑' x : ℕ, F n x ≤
      6 * (y : ℝ) * (2 / 3 : ℝ) ^ n +
      (y : ℝ) * ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
        (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z| := by
    intro n
    have hpt : ∀ x : ℕ, F n x ≤
        (if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) +
        ∑ m ∈ Finset.range n,
          if x % 2 = 1 ∧ syr x = y then
            (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|)
          else 0 := by
      intro x
      rw [hF_eq n x]
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · simp only [hx, and_self, ↓reduceIte]
        rw [syrRecipDiff_decomp n x, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
            (rDisc_nonneg_40a x)) hy_pos.le
      · simp [hx]
    have hsum_rhs : Summable (fun x : ℕ =>
        (if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) +
        ∑ m ∈ Finset.range n,
          if x % 2 = 1 ∧ syr x = y then
            (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|)
          else 0) :=
      (hext_row n).1.add (summable_sum fun m hm => (hsrc_row n m (Finset.mem_range.mp hm)).1)
    calc ∑' x : ℕ, F n x
        ≤ ∑' x : ℕ, ((if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) +
            ∑ m ∈ Finset.range n,
              if x % 2 = 1 ∧ syr x = y then
                (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|)
              else 0) := (hrow n).tsum_le_tsum hpt hsum_rhs
      _ = (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then (y : ℝ) * (rDisc x * |extCut n x|) else 0) +
            ∑ m ∈ Finset.range n, ∑' x : ℕ,
              if x % 2 = 1 ∧ syr x = y then
                (y : ℝ) * (rDisc x * |discPushIter (n - 1 - m) (locSource m) x|)
              else 0 := by
          rw [Summable.tsum_add (hext_row n).1 (summable_sum fun m hm => (hsrc_row n m (Finset.mem_range.mp hm)).1),
            Summable.tsum_finsetSum fun m hm => (hsrc_row n m (Finset.mem_range.mp hm)).1]
      _ ≤ 6 * (y : ℝ) * (2 / 3 : ℝ) ^ n +
            (y : ℝ) * ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z| := by
          rw [Finset.mul_sum]
          exact add_le_add (hext_row n).2 (Finset.sum_le_sum fun m hm => (hsrc_row n m (Finset.mem_range.mp hm)).2)
  have hcol_sum : Summable (fun n : ℕ => ∑' x : ℕ, F n x) := by
    refine summable_of_sum_range_le (fun n => tsum_nonneg fun x => by dsimp [F]; split_ifs <;> positivity)
      (c := 18 * (y : ℝ) + (y : ℝ) * C_y * ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z|) fun N => ?_
    calc ∑ n ∈ Finset.range N, ∑' x : ℕ, F n x
        ≤ ∑ n ∈ Finset.range N, (6 * (y : ℝ) * (2 / 3 : ℝ) ^ n +
            (y : ℝ) * ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z|) :=
          Finset.sum_le_sum fun n _ => hrow_le n
      _ = (∑ n ∈ Finset.range N, 6 * (y : ℝ) * (2 / 3 : ℝ) ^ n) +
            (y : ℝ) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
              (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 18 * (y : ℝ) + (y : ℝ) * C_y * ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
          refine add_le_add ?_ ?_
          · have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).mul_left (6 * (y : ℝ))
            have hle := hg.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
            rw [hg.tsum_eq] at hle; linarith
          · -- Swap `∑_{n < N} ∑_{m < n}` into `∑_{m < N} ∑_{j ∈ [1, N - m)}`
            have hswap : ∀ K : ℕ,
                ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range n, ∑ z ∈ Finset.range (3 ^ (m + 1)),
                  (if z % 2 = 1 ∧ syrOdd z (n - m) = y then rDiscProd z (n - m) else 0) * |locSource m z| =
                ∑ m ∈ Finset.range K, ∑ k ∈ Finset.range (K - 1 - m), ∑ z ∈ Finset.range (3 ^ (m + 1)),
                  (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then rDiscProd z (k + 1) else 0) * |locSource m z| := by
              intro K
              induction K with
              | zero => simp
              | succ K ih =>
                rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
                have hlast : K + 1 - 1 - K = 0 := by omega
                rw [hlast, Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [Finset.mem_range] at hm
                have hsub : K + 1 - 1 - m = (K - 1 - m) + 1 := by omega
                have hkm : K - m = (K - 1 - m) + 1 := by omega
                rw [hsub, Finset.sum_range_succ, hkm]
            rw [hswap N, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hy_pos.le
            calc ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (N - 1 - m), ∑ z ∈ Finset.range (3 ^ (m + 1)),
                    (if z % 2 = 1 ∧ syrOdd z (k + 1) = y then rDiscProd z (k + 1) else 0) * |locSource m z|
                ≤ ∑ m ∈ Finset.range N, C_y * ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
                  refine Finset.sum_le_sum fun m _ => ?_
                  rw [Finset.sum_comm, Finset.mul_sum]
                  refine Finset.sum_le_sum fun z _ => ?_
                  rw [← Finset.sum_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  by_cases hz : z % 2 = 1
                  · have hv := hvisit z hz
                    simp only [hz, true_and]
                    have hshift_le : ∑ k ∈ Finset.range (N - 1 - m),
                          (if syrOdd z (k + 1) = y then rDiscProd z (k + 1) else 0) ≤
                        ∑ j ∈ Finset.range (N - m), (if syrOdd z j = y then rDiscProd z j else 0) := by
                      cases hNm : N - m with
                      | zero =>
                        have h0 : N - 1 - m = 0 := by omega
                        simp [h0]
                      | succ L =>
                        have hL : N - 1 - m = L := by omega
                        rw [hL, Finset.sum_range_succ']
                        have h0nn : 0 ≤ (if syrOdd z 0 = y then rDiscProd z 0 else 0) := by
                          split_ifs <;> [exact rDiscProd_nonneg_40a z 0; exact le_rfl]
                        linarith
                    exact hshift_le.trans ((hv.1.sum_le_tsum (Finset.range (N - m)) (fun j _ => by
                      split_ifs <;> [exact rDiscProd_nonneg_40a z j; exact le_rfl])).trans hv.2)
                  · simp [hz, hCy_pos.le]
              _ = C_y * ∑ m ∈ Finset.range N, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| := by
                  rw [← Finset.mul_sum]
              _ ≤ C_y * ∑' m : ℕ, ∑ z ∈ Finset.range (3 ^ (m + 1)), |locSource m z| :=
                  mul_le_mul_of_nonneg_left
                    (source_l1_summable.sum_le_tsum (Finset.range N) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
                    hCy_pos.le
  rw [summable_prod_of_nonneg (fun p => by split_ifs <;> positivity)]
  exact ⟨hrow, hcol_sum⟩

/-- **Pillar 1.2 (`twistedTrace_transfer_eq`):**
Exact twisted Syracuse transfer equation on every positive odd integer `y` and every `ℓ : ℤ`:
1. The transfer sum `(L_ℂ H_ℓ)(y)` converges absolutely (both in dyadic-exponent and odd-preimage form).
2. `(L_ℂ H_ℓ)(y) = ω_ℓ⁻¹ * H_ℓ(y) - ω_ℓ⁻¹ * (ρ_1(y) - 1)`.
3. Equivalently, `ω_ℓ * (L_ℂ H_ℓ)(y) = H_ℓ(y) - (ρ_1(y) - 1)`. -/
theorem twistedTrace_transfer_eq (ℓ : ℤ) {y : ℕ} (hy : y % 2 = 1) :
    Summable (fun x : ℕ =>
      ‖if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0‖) ∧
    HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0)
      ((omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ)) ∧
    syrOpℂ (twistedTrace ℓ) y =
      (omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ) ∧
    omegaPhase ℓ * syrOpℂ (twistedTrace ℓ) y =
      twistedTrace ℓ y - ((syrDensity 1 y - 1 : ℝ) : ℂ) := by
  let g : ℕ × ℕ → ℂ := fun p =>
    if p.2 % 2 = 1 ∧ syr p.2 = y then
      ((3 / (2 : ℝ) ^ syrVal p.2 : ℝ) : ℂ) *
        ((omegaPhase ℓ) ^ p.1 * ((syrDensity (p.1 + 1) p.2 - syrDensity p.1 p.2 : ℝ) : ℂ))
    else 0
  have hg_norm : ∀ p : ℕ × ℕ, ‖g p‖ =
      if p.2 % 2 = 1 ∧ syr p.2 = y then
        (3 / (2 : ℝ) ^ syrVal p.2) * |syrDensity (p.1 + 1) p.2 - syrDensity p.1 p.2|
      else 0 := fun p => by
    dsimp [g]
    split_ifs with h
    · rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    · rw [norm_zero]
  have hg_abs : Summable (fun p : ℕ × ℕ => ‖g p‖) :=
    (transfer_twistedTrace_joint_abs_summable hy).congr fun p => (hg_norm p).symm
  have hg_sum : Summable g := Summable.of_norm hg_abs
  have hg_row : ∀ n : ℕ, Summable (fun x : ℕ => g (n, x)) := fun n =>
    hg_sum.comp_injective fun _ _ h => (Prod.mk.inj h).2
  have hg_col : ∀ x : ℕ, Summable (fun n : ℕ => g (n, x)) := fun x =>
    hg_sum.comp_injective fun _ _ h => (Prod.mk.inj h).1
  -- Absolute summability of the odd-preimage transfer sum
  have hL_abs : Summable (fun x : ℕ =>
      ‖if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0‖) := by
    have hg_abs_col : Summable (fun x : ℕ => ∑' n : ℕ, ‖g (n, x)‖) := by
      have hswap : Summable (fun p : ℕ × ℕ => ‖g (p.2, p.1)‖) :=
        hg_abs.comp_injective (Prod.swap_injective)
      exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap |>.2
    refine hg_abs_col.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    by_cases hx : x % 2 = 1 ∧ syr x = y
    · simp only [hx, and_self, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hbd := (twistedTrace_summable ℓ hx.1).2.2
      calc (3 / (2 : ℝ) ^ syrVal x) * ‖twistedTrace ℓ x‖
          ≤ (3 / (2 : ℝ) ^ syrVal x) * ∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x| :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ∑' n : ℕ, (3 / (2 : ℝ) ^ syrVal x) * |syrDensity (n + 1) x - syrDensity n x| :=
            tsum_mul_left.symm
        _ = ∑' n : ℕ, ‖g (n, x)‖ := tsum_congr fun n => by rw [hg_norm (n, x)]; simp [hx]
    · simp [hx]; exact tsum_nonneg fun _ => norm_nonneg _
  have hL_sum : Summable (fun x : ℕ =>
      if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0) :=
    Summable.of_norm hL_abs
  -- Compute the sum via Fubini `∑'_x ∑'_n g(n, x) = ∑'_n ∑'_x g(n, x)`
  have heq : (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0) =
      (omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ) := by
    have hstep1 : (∑' x : ℕ, if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0) =
        ∑' x : ℕ, ∑' n : ℕ, g (n, x) := by
      refine tsum_congr fun x => ?_
      by_cases hx : x % 2 = 1 ∧ syr x = y
      · simp only [hx, and_self, ↓reduceIte, twistedTrace]
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_; dsimp [g]; simp [hx]
      · simp only [hx, ↓reduceIte]
        symm
        have h0 : (fun n : ℕ => g (n, x)) = fun _ => 0 := by funext n; dsimp [g]; simp [hx]
        rw [h0, tsum_zero]
    rw [hstep1, Summable.tsum_comm' (f := fun n x => g (n, x)) hg_sum hg_row hg_col]
    have hinner : ∀ n : ℕ, (∑' x : ℕ, g (n, x)) =
        (omegaPhase ℓ) ^ n * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ) := by
      intro n
      have hs1 := (syrDensity_step (n + 1) hy).sub (syrDensity_step n hy)
      have hs1c : HasSum (fun x : ℕ =>
          if x % 2 = 1 ∧ syr x = y then
            ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * ((syrDensity (n + 1) x - syrDensity n x : ℝ) : ℂ)
          else 0)
          ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ) := by
        have hreal := Complex.ofRealCLM.hasSum hs1
        refine hreal.congr_fun fun x => ?_
        dsimp only [Complex.ofRealCLM_apply]
        split_ifs <;> push_cast <;> ring
      have hmul := hs1c.mul_left ((omegaPhase ℓ) ^ n)
      refine (hmul.congr_fun fun x => ?_).tsum_eq
      dsimp [g]; split_ifs <;> ring
    simp_rw [hinner]
    -- Shift index `m = n + 1` in `twistedTrace ℓ y`
    have htr_sum := (twistedTrace_summable ℓ hy).1
    have hsplit : twistedTrace ℓ y =
        ((syrDensity 1 y - 1 : ℝ) : ℂ) +
        ∑' n : ℕ, (omegaPhase ℓ) ^ (n + 1) * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ) := by
      unfold twistedTrace
      rw [htr_sum.tsum_eq_zero_add]
      simp [syrDensity_zero]
    have hshift : (∑' n : ℕ, (omegaPhase ℓ) ^ (n + 1) * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ)) =
        omegaPhase ℓ * ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [pow_succ', mul_assoc]
    rw [hshift] at hsplit
    have hne := omegaPhase_ne_zero ℓ
    calc ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ)
        = (omegaPhase ℓ)⁻¹ * (omegaPhase ℓ *
            ∑' n : ℕ, (omegaPhase ℓ) ^ n * ((syrDensity (n + 2) y - syrDensity (n + 1) y : ℝ) : ℂ)) := by
          rw [inv_mul_cancel_left₀ hne]
      _ = (omegaPhase ℓ)⁻¹ * (twistedTrace ℓ y - ((syrDensity 1 y - 1 : ℝ) : ℂ)) := by
          congr 1; linear_combination -hsplit
      _ = (omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ) := by ring
  have hhas : HasSum (fun x : ℕ =>
      if x % 2 = 1 ∧ syr x = y then ((3 / (2 : ℝ) ^ syrVal x : ℝ) : ℂ) * twistedTrace ℓ x else 0)
      ((omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ)) := by
    rw [← heq]; exact hL_sum.hasSum
  have hop : syrOpℂ (twistedTrace ℓ) y =
      (omegaPhase ℓ)⁻¹ * twistedTrace ℓ y - (omegaPhase ℓ)⁻¹ * ((syrDensity 1 y - 1 : ℝ) : ℂ) := by
    rw [syrOpℂ_eq_tsum_odd_preimage _ hy, heq]
  have hmul : omegaPhase ℓ * syrOpℂ (twistedTrace ℓ) y =
      twistedTrace ℓ y - ((syrDensity 1 y - 1 : ℝ) : ℂ) := by
    rw [hop, mul_sub, mul_inv_cancel_left₀ (omegaPhase_ne_zero ℓ), mul_inv_cancel_left₀ (omegaPhase_ne_zero ℓ)]
  exact ⟨hL_abs, hhas, hop, hmul⟩

end Pillar1TwistedTraceAndTransfer

/-! ## Section 2: Pillar 2 — Doubling Invariance, Twisted Attenuation Factor, & Complex-Frequency Conservation Law -/

section Pillar2ComplexConservationLaw

/-- **Pillar 2.1 (`dyadic_phase_mul_two_pow_invariant`):**
Exact doubling invariance `(2^a * y)^{i τ_ℓ} = y^{i τ_ℓ}` for every `ℓ : ℤ`, `a : ℕ`, `y > 0`. -/
theorem dyadic_phase_mul_two_pow_invariant (ℓ : ℤ) (a : ℕ) {y : ℝ} (hy : 0 < y) :
    dyadicPhase ℓ ((2 : ℝ) ^ a * y) = dyadicPhase ℓ y := by
  unfold dyadicPhase
  rw [Real.log_mul (by positivity) hy.ne', Real.log_pow, mul_add, cPhase_add_40a]
  have h2 : dyadicFreq ℓ * ((a : ℝ) * Real.log 2) = 2 * Real.pi * ((ℓ * (a : ℤ) : ℤ) : ℝ) := by
    unfold dyadicFreq
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    push_cast
    field_simp [hlog2]
  rw [h2, cPhase_two_pi_int_40a, one_mul]

/-- Complex-frequency twisted attenuation loss factor on positive odd `x`:
`twistedLoss ℓ x := 1 - (3x / (3x + 1)) * exp(i τ_ℓ log(1 + 1 / (3x)))`. -/
noncomputable def twistedLoss (ℓ : ℤ) (x : ℕ) : ℂ :=
  1 - ((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) *
    cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))))

/-- **Pillar 2.2 (`twisted_attenuation_factor_identity`):**
Exact one-step twisted attenuation identity, explicit `O((1 + |τ_ℓ|) / x)` norm bound,
`ℓ = 0` reduction `1 / (3x + 1)`, and Hermitian conjugation symmetry. -/
theorem twisted_attenuation_factor_identity :
    (∀ (ℓ : ℤ) {x : ℕ}, x % 2 = 1 →
      omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) * dyadicPhase ℓ (syr x : ℝ)) =
        dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)) ∧
    (∀ (ℓ : ℤ) {x : ℕ}, 1 ≤ x →
      ‖twistedLoss ℓ x‖ ≤ (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ))) ∧
    (∀ (ℓ : ℤ) {x : ℕ}, 1 ≤ x →
      ‖twistedLoss ℓ x‖ ≤ (4 / 3 : ℝ) * (1 + |dyadicFreq ℓ|) * (1 - rDisc x)) ∧
    (∀ x : ℕ, twistedLoss 0 x = ((1 / (3 * (x : ℝ) + 1) : ℝ) : ℂ)) ∧
    (∀ (ℓ : ℤ) (x : ℕ), twistedLoss (-ℓ) x = starRingEnd ℂ (twistedLoss ℓ x)) := by
  have hstep : ∀ (ℓ : ℤ) {x : ℕ}, x % 2 = 1 →
      omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) * dyadicPhase ℓ (syr x : ℝ)) =
        dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x) := by
    intro ℓ x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hsy_pos : (0 : ℝ) < (syr x : ℝ) := by
      have := (syr_spec_40a x).2; exact_mod_cast (show 0 < syr x by omega)
    have hsp : (2 : ℝ) ^ syrVal x * (syr x : ℝ) = 3 * (x : ℝ) + 1 := by
      exact_mod_cast (syr_spec_40a x).1
    have hph : dyadicPhase ℓ (syr x : ℝ) = dyadicPhase ℓ (3 * (x : ℝ) + 1) := by
      rw [← dyadic_phase_mul_two_pow_invariant ℓ (syrVal x) hsy_pos, hsp]
    have hfac : (3 * (x : ℝ) + 1 : ℝ) = 3 * (x : ℝ) * (1 + 1 / (3 * (x : ℝ))) := by
      field_simp [hx_pos.ne']
    have hlog : Real.log (3 * (x : ℝ) + 1) =
        Real.log 3 + Real.log (x : ℝ) + Real.log (1 + 1 / (3 * (x : ℝ))) := by
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hx_pos.ne']
    have hmul_ph : omegaPhase ℓ * dyadicPhase ℓ (syr x : ℝ) =
        dyadicPhase ℓ (x : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))) := by
      rw [hph]
      unfold omegaPhase dyadicPhase
      rw [hlog, ← cPhase_add_40a, ← cPhase_add_40a]
      congr 1; ring
    unfold twistedLoss
    have hsub : 1 - (1 - ((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) *
        cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))))) =
        ((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) *
        cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))) := by ring
    rw [hsub]
    calc omegaPhase ℓ * (((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) * dyadicPhase ℓ (syr x : ℝ))
        = ((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) * (omegaPhase ℓ * dyadicPhase ℓ (syr x : ℝ)) := by ring
      _ = ((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) *
            (dyadicPhase ℓ (x : ℝ) * cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))))) := by rw [hmul_ph]
      _ = dyadicPhase ℓ (x : ℝ) * (((3 * (x : ℝ) / (3 * (x : ℝ) + 1) : ℝ) : ℂ) *
            cPhase (dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ))))) := by ring
  have hbd : ∀ (ℓ : ℤ) {x : ℕ}, 1 ≤ x →
      ‖twistedLoss ℓ x‖ ≤ (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ)) := by
    intro ℓ x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    set r : ℝ := 3 * (x : ℝ) / (3 * (x : ℝ) + 1)
    set θ : ℝ := dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have hr_le1 : r ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith
    have hsplit : twistedLoss ℓ x = ((1 - r : ℝ) : ℂ) - (r : ℂ) * (cPhase θ - 1) := by
      unfold twistedLoss; dsimp [r, θ]; push_cast; ring
    rw [hsplit]
    have h1 : ‖((1 - r : ℝ) : ℂ)‖ ≤ 1 / (3 * (x : ℝ)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h1r : 1 - r = 1 / (3 * (x : ℝ) + 1) := one_sub_rDisc_40a x
      rw [h1r]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : ‖(r : ℂ) * (cPhase θ - 1)‖ ≤ |dyadicFreq ℓ| / (3 * (x : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn]
      have hlog_nn : 0 ≤ Real.log (1 + 1 / (3 * (x : ℝ))) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / (3 * (x : ℝ)) by positivity])
      have hlog_le : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) by positivity)]
      have hθ : |θ| ≤ |dyadicFreq ℓ| / (3 * (x : ℝ)) := by
        dsimp [θ]
        calc |dyadicFreq ℓ * Real.log (1 + 1 / (3 * (x : ℝ)))|
            = |dyadicFreq ℓ| * Real.log (1 + 1 / (3 * (x : ℝ))) := by rw [abs_mul, abs_of_nonneg hlog_nn]
          _ ≤ |dyadicFreq ℓ| * (1 / (3 * (x : ℝ))) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
          _ = |dyadicFreq ℓ| / (3 * (x : ℝ)) := by ring
      calc r * ‖cPhase θ - 1‖ ≤ 1 * |θ| :=
            mul_le_mul hr_le1 (norm_cPhase_sub_one_le_40a θ) (norm_nonneg _) zero_le_one
        _ = |θ| := one_mul _
        _ ≤ |dyadicFreq ℓ| / (3 * (x : ℝ)) := hθ
    calc ‖((1 - r : ℝ) : ℂ) - (r : ℂ) * (cPhase θ - 1)‖
        ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (cPhase θ - 1)‖ := norm_sub_le _ _
      _ ≤ 1 / (3 * (x : ℝ)) + |dyadicFreq ℓ| / (3 * (x : ℝ)) := add_le_add h1 h2
      _ = (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ)) := by ring
  have hbd_rDisc : ∀ (ℓ : ℤ) {x : ℕ}, 1 ≤ x →
      ‖twistedLoss ℓ x‖ ≤ (4 / 3 : ℝ) * (1 + |dyadicFreq ℓ|) * (1 - rDisc x) := by
    intro ℓ x hx
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [one_sub_rDisc_40a x]
    refine (hbd ℓ hx).trans ?_
    have hinv : 1 / (3 * (x : ℝ)) ≤ (4 / 3 : ℝ) * (1 / (3 * (x : ℝ) + 1)) := by
      have h1 : (0 : ℝ) < 3 * (x : ℝ) := by positivity
      have h2 : (0 : ℝ) < 3 * (3 * (x : ℝ) + 1) := by positivity
      have hr : (4 / 3 : ℝ) * (1 / (3 * (x : ℝ) + 1)) = 4 / (3 * (3 * (x : ℝ) + 1)) := by
        field_simp [show 3 * (x : ℝ) + 1 ≠ 0 by positivity]
      rw [hr, div_le_div_iff₀ h1 h2]
      linarith
    calc (1 + |dyadicFreq ℓ|) / (3 * (x : ℝ))
        = (1 + |dyadicFreq ℓ|) * (1 / (3 * (x : ℝ))) := by ring
      _ ≤ (1 + |dyadicFreq ℓ|) * ((4 / 3 : ℝ) * (1 / (3 * (x : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (4 / 3 : ℝ) * (1 + |dyadicFreq ℓ|) * (1 / (3 * (x : ℝ) + 1)) := by ring
  have hzero : ∀ x : ℕ, twistedLoss 0 x = ((1 / (3 * (x : ℝ) + 1) : ℝ) : ℂ) := by
    intro x
    unfold twistedLoss dyadicFreq
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, cPhase_zero_40a, mul_one]
    have hne : 3 * (x : ℝ) + 1 ≠ 0 := by positivity
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1; field_simp [hne]; ring
  have hconj : ∀ (ℓ : ℤ) (x : ℕ), twistedLoss (-ℓ) x = starRingEnd ℂ (twistedLoss ℓ x) := by
    intro ℓ x
    unfold twistedLoss dyadicFreq
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, cPhase_conj_40a]
    congr 2; push_cast; ring
  exact ⟨hstep, hbd, hbd_rDisc, hzero, hconj⟩

/-- Finite-cutoff depth-`n` demodulated dyadic Mellin partial sum up to `X`. -/
noncomputable def dyadicMellinPartial (n : ℕ) (ℓ : ℤ) (X : ℕ) : ℂ :=
  (omegaPhase ℓ) ^ n * ∑ y ∈ Finset.range X, (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)

theorem dyadicMellinPartial_two_mul_three_pow (n : ℕ) (ℓ : ℤ) :
    dyadicMellinPartial n ℓ (2 * 3 ^ n) = dyadicMellin n ℓ := by
  unfold dyadicMellinPartial dyadicMellin oddBelow
  rw [omegaPhase_pow]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold syrRecipDiff syrDiff dyadicPhase
  split_ifs <;> simp

/-- Period-`2 * 3^(n+1)` block sum of the unweighted depth-`n` reciprocal Mellin summand. -/
private noncomputable def mellinBlock (n : ℕ) (ℓ : ℤ) (k : ℕ) : ℂ :=
  ∑ y ∈ Finset.Ico (k * (2 * 3 ^ (n + 1))) ((k + 1) * (2 * 3 ^ (n + 1))),
    (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)

/-- Full-line depth-`n` demodulated dyadic Mellin transform
`I_n(ℓ) = lim_{X → ∞} ω_ℓ^n ∑_{y < X odd} ((ρ_{n+1}(y) - ρ_n(y)) / y) y^{i τ_ℓ}`,
defined constructively by period blocking over `P = 2 * 3^(n + 1)`. -/
noncomputable def fullDyadicMellin (n : ℕ) (ℓ : ℤ) : ℂ :=
  (omegaPhase ℓ) ^ n * (mellinBlock n ℓ 0 + ∑' k : ℕ, mellinBlock n ℓ (k + 1))

/-- Depth-`n` Haar `L¹` increment norm `(1 / 3^(n+1)) ∑_{r : ZMod (3^(n+1))} |ρ_{n+1}(r) - ρ_n(r)|`. -/
private noncomputable def haarDiffNorm (n : ℕ) : ℝ :=
  (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / (3 : ℝ) ^ (n + 1)

private theorem haarDiffNorm_nonneg (n : ℕ) : 0 ≤ haarDiffNorm n := by
  unfold haarDiffNorm
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

private theorem syrDiff_period_eq_40a (n y : ℕ) :
    syrDiff n y = syrDiff n ((y : ZMod (3 ^ (n + 1))).val) := by
  have h1 : syrDensity (n + 1) y = syrDensity (n + 1) ((y : ZMod (3 ^ (n + 1))).val) := by
    unfold syrDensity; rw [ZMod.natCast_zmod_val]
  have h0 : syrDensity n y = syrDensity n ((y : ZMod (3 ^ (n + 1))).val) := by
    unfold syrDensity
    have hcast : (((y : ZMod (3 ^ (n + 1))).val : ℕ) : ZMod (3 ^ n)) = (y : ZMod (3 ^ n)) := by
      have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, pow_succ 3 n⟩
      have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ n))) (ZMod.natCast_zmod_val (y : ZMod (3 ^ (n + 1))))
      rw [map_natCast, map_natCast] at h1
      exact h1
    rw [hcast]
  unfold syrDiff; rw [h1, h0]

private theorem syrDiff_zmod_sum_zero_40a (n : ℕ) :
    ∑ r : ZMod (3 ^ (n + 1)), syrDiff n r.val = 0 := by
  have hsum1 : ∑ r : ZMod (3 ^ (n + 1)), syrDensity (n + 1) r.val = (3 : ℝ) ^ (n + 1) := by
    have hrew : ∀ r : ZMod (3 ^ (n + 1)), syrDensity (n + 1) r.val =
        (3 : ℝ) ^ (n + 1) * Collatz.Theory.syrLaw (n + 1) r := fun r => by
      unfold syrDensity syrDensityMod; rw [ZMod.natCast_zmod_val]
    simp_rw [hrew, ← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
  have hsum0 : ∑ r : ZMod (3 ^ (n + 1)), syrDensity n r.val = (3 : ℝ) ^ (n + 1) := by
    have hproj : ∀ r : ZMod (3 ^ (n + 1)), syrDensity n r.val =
        (3 : ℝ) ^ n * Collatz.Theory.syrLaw n (coarseProj n 1 r) := fun r => by
      unfold syrDensity syrDensityMod coarseProj
      congr 1
      have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, pow_succ 3 n⟩
      have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ n))) (ZMod.natCast_zmod_val r)
      rw [map_natCast] at h1
      rw [h1]
    simp_rw [hproj, ← Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := coarseProj n 1) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ u : ZMod (3 ^ n),
        ∑ r ∈ Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) => coarseProj n 1 r = u),
          Collatz.Theory.syrLaw n (coarseProj n 1 r) = 3 * Collatz.Theory.syrLaw n u := by
      intro u
      have hcard : (Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) => coarseProj n 1 r = u)).card = 3 := by
        have hbi : Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) => coarseProj n 1 r = u) =
            (Finset.range 3).image (fun t => ((u.val + t * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hr
            have hmod : r.val % 3 ^ n = u.val := by
              have h1 : (r.val : ZMod (3 ^ n)) = u := by
                rw [← hr]; unfold coarseProj
                conv_rhs => rw [← ZMod.natCast_zmod_val r, map_natCast]
              have hv := congrArg ZMod.val h1; rwa [ZMod.val_natCast] at hv
            refine ⟨r.val / 3 ^ n, ?_, ?_⟩
            · have hrlt : r.val < 3 * 3 ^ n :=
                lt_of_lt_of_eq r.val_lt (pow_succ' 3 n)
              exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hrlt
            · have hdm := Nat.mod_add_div r.val (3 ^ n)
              rw [hmod, mul_comm (3 ^ n)] at hdm
              rw [hdm, ZMod.natCast_zmod_val]
          · rintro ⟨t, _, rfl⟩
            unfold coarseProj; rw [map_natCast]
            have h0 : ((t * 3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
            rw [Nat.cast_add, h0, add_zero, ZMod.natCast_zmod_val]
        rw [hbi, Finset.card_image_of_injOn, Finset.card_range]
        intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
        have hu_lt : u.val < 3 ^ n := u.val_lt
        have hv := congrArg ZMod.val heq
        have hlt1 : u.val + t₁ * 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ']; nlinarith
        have hlt2 : u.val + t₂ * 3 ^ n < 3 ^ (n + 1) := by rw [pow_succ']; nlinarith
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        nlinarith
      calc ∑ r ∈ Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) => coarseProj n 1 r = u),
              Collatz.Theory.syrLaw n (coarseProj n 1 r)
          = ∑ _r ∈ Finset.univ.filter (fun r : ZMod (3 ^ (n + 1)) => coarseProj n 1 r = u),
              Collatz.Theory.syrLaw n u := Finset.sum_congr rfl fun r hr => congrArg _ (Finset.mem_filter.mp hr).2
        _ = 3 * Collatz.Theory.syrLaw n u := by rw [Finset.sum_const, hcard]; norm_num
    simp_rw [hfib, ← Finset.mul_sum, Collatz.Theory.syrLaw_sum_one, mul_one]
    rw [pow_succ]
  unfold syrDiff
  rw [Finset.sum_sub_distrib, hsum1, hsum0, sub_self]

/-- On any interval `[u₀, u₀ + 2 * 3^(n+1))`, odd integers biject onto `ZMod (3^(n+1))`! -/
private theorem sum_odd_period_eq_zmod_40a (n u₀ : ℕ) (F : ℝ → ℝ) :
    ∑ y ∈ Finset.Ico u₀ (u₀ + 2 * 3 ^ (n + 1)), (if y % 2 = 1 then F (syrDiff n y) else 0) =
      ∑ r : ZMod (3 ^ (n + 1)), F (syrDiff n r.val) := by
  let S := (Finset.Ico u₀ (u₀ + 2 * 3 ^ (n + 1))).filter (fun y => y % 2 = 1)
  rw [← Finset.sum_filter]
  have hP_pos : 0 < 3 ^ (n + 1) := by positivity
  refine Finset.sum_bij (fun y _ => (y : ZMod (3 ^ (n + 1)))) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1 := Finset.mem_filter.mp hy₁
    have h2 := Finset.mem_filter.mp hy₂
    have h1i := Finset.mem_Ico.mp h1.1
    have h2i := Finset.mem_Ico.mp h2.1
    have hmod := (ZMod.natCast_eq_natCast_iff y₁ y₂ (3 ^ (n + 1))).mp heq
    -- Both `y₁, y₂` are odd and congruent mod `3^(n+1)`, hence congruent mod `2 * 3^(n+1)`!
    have hdvd3 : (3 ^ (n + 1) : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) :=
      Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr hmod).symm)
    have hdvd2 : (2 : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := by omega
    have hcop : IsCoprime (2 : ℤ) (3 ^ (n + 1) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((show Nat.Coprime 2 3 by decide).pow_right (n + 1))
    have hdvd : (2 * 3 ^ (n + 1) : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := hcop.mul_dvd hdvd2 hdvd3
    obtain ⟨q, hq⟩ := hdvd
    have hlt : -((2 * 3 ^ (n + 1) : ℕ) : ℤ) < (y₁ : ℤ) - (y₂ : ℤ) ∧
        (y₁ : ℤ) - (y₂ : ℤ) < ((2 * 3 ^ (n + 1) : ℕ) : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    have hy_eq : (y₁ : ℤ) = (y₂ : ℤ) := by linarith
    exact_mod_cast hy_eq
  · intro r _
    -- Find unique odd `y ∈ [u₀, u₀ + 2 * 3^(n+1))` with `y ≡ r.val (mod 3^(n+1))`
    let P3 := 3 ^ (n + 1)
    have hP3_odd : P3 % 2 = 1 := by
      dsimp [P3]
      induction (n + 1) with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    let d := (r.val + P3 - u₀ % P3) % P3
    have hd_lt : d < P3 := Nat.mod_lt _ hP_pos
    let y₁ := u₀ + d
    let y₂ := u₀ + d + P3
    have hy1_mod : (y₁ : ZMod P3) = r := by
      have h1 : y₁ % P3 = r.val := by
        have hr_lt : r.val < P3 := r.val_lt
        have hu_lt : u₀ % P3 < P3 := Nat.mod_lt _ hP_pos
        dsimp [y₁, d]
        have hsum : u₀ % P3 + (r.val + P3 - u₀ % P3) = r.val + P3 := by omega
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      rw [← ZMod.natCast_zmod_val r]
      exact (ZMod.natCast_eq_natCast_iff y₁ r.val P3).mpr (by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt r.val_lt])
    have hy2_mod : (y₂ : ZMod P3) = r := by
      dsimp [y₂]; rw [Nat.cast_add, ZMod.natCast_self, add_zero]; exact hy1_mod
    by_cases hy1_odd : y₁ % 2 = 1
    · exact ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hy1_odd⟩, hy1_mod⟩
    · have hy2_odd : y₂ % 2 = 1 := by dsimp [y₂]; omega
      exact ⟨y₂, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hy2_odd⟩, hy2_mod⟩
  · intro y _
    exact congrArg F (syrDiff_period_eq_40a n y)

/-- Variation bound for `y⁻¹ y^{i τ_ℓ}` across a window `[u₀, u₀ + Q)`. -/
private theorem norm_recip_phase_sub_le_40a (ℓ : ℤ) {u₀ y Q : ℕ} (hu₀ : 0 < u₀)
    (hlo : u₀ ≤ y) (hhi : y < u₀ + Q) :
    ‖((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
      ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)‖ ≤
      (1 + |dyadicFreq ℓ|) * (Q : ℝ) / ((u₀ : ℝ) ^ 2) := by
  have hu_pos : (0 : ℝ) < (u₀ : ℝ) := by exact_mod_cast hu₀
  have hy_ge : (u₀ : ℝ) ≤ (y : ℝ) := by exact_mod_cast hlo
  have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le hu_pos hy_ge
  have hy_sub : (y : ℝ) - (u₀ : ℝ) ≤ (Q : ℝ) := by
    have : y - u₀ ≤ Q := by omega
    have h1 : (y : ℝ) - (u₀ : ℝ) = ((y - u₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hlo]
    rw [h1]; exact_mod_cast this
  have hsplit :
      ((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
        ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ) =
      (((1 / (y : ℝ) - 1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) +
        (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) *
          (cPhase (dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))) - 1) := by
    have hph_mul : dyadicPhase ℓ (u₀ : ℝ) * cPhase (dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))) =
        dyadicPhase ℓ (y : ℝ) := by
      unfold dyadicPhase
      rw [← cPhase_add_40a, Real.log_div hy_pos.ne' hu_pos.ne']
      congr 1; ring
    push_cast
    linear_combination -((1 / (u₀ : ℂ)) * hph_mul)
  rw [hsplit]
  have h1 : ‖((1 / (y : ℝ) - 1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)‖ ≤
      (Q : ℝ) / (u₀ : ℝ) ^ 2 := by
    rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsub : 1 / (y : ℝ) - 1 / (u₀ : ℝ) = -(((y : ℝ) - (u₀ : ℝ)) / ((y : ℝ) * (u₀ : ℝ))) := by
      field_simp [hy_pos.ne', hu_pos.ne']; ring
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    calc ((y : ℝ) - (u₀ : ℝ)) / ((y : ℝ) * (u₀ : ℝ))
        ≤ (Q : ℝ) / ((y : ℝ) * (u₀ : ℝ)) := div_le_div_of_nonneg_right hy_sub (by positivity)
      _ ≤ (Q : ℝ) / ((u₀ : ℝ) * (u₀ : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by positivity) (mul_le_mul_of_nonneg_right hy_ge hu_pos.le)
      _ = (Q : ℝ) / (u₀ : ℝ) ^ 2 := by rw [sq]
  have h2 : ‖(((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) *
      (cPhase (dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))) - 1)‖ ≤
      |dyadicFreq ℓ| * (Q : ℝ) / (u₀ : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hlog_nn : 0 ≤ Real.log ((y : ℝ) / (u₀ : ℝ)) :=
      Real.log_nonneg ((one_le_div hu_pos).mpr hy_ge)
    have hlog_le : Real.log ((y : ℝ) / (u₀ : ℝ)) ≤ (Q : ℝ) / (u₀ : ℝ) := by
      have hsub1 : (y : ℝ) / (u₀ : ℝ) - 1 = ((y : ℝ) - (u₀ : ℝ)) / (u₀ : ℝ) := by
        field_simp [hu_pos.ne']
      calc Real.log ((y : ℝ) / (u₀ : ℝ))
          ≤ (y : ℝ) / (u₀ : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hu_pos)
        _ = ((y : ℝ) - (u₀ : ℝ)) / (u₀ : ℝ) := hsub1
        _ ≤ (Q : ℝ) / (u₀ : ℝ) := div_le_div_of_nonneg_right hy_sub hu_pos.le
    calc (1 / (u₀ : ℝ)) * ‖cPhase (dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))) - 1‖
        ≤ (1 / (u₀ : ℝ)) * |dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))| :=
          mul_le_mul_of_nonneg_left (norm_cPhase_sub_one_le_40a _) (by positivity)
      _ = (1 / (u₀ : ℝ)) * (|dyadicFreq ℓ| * Real.log ((y : ℝ) / (u₀ : ℝ))) := by
          rw [abs_mul, abs_of_nonneg hlog_nn]
      _ ≤ (1 / (u₀ : ℝ)) * (|dyadicFreq ℓ| * ((Q : ℝ) / (u₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)) (by positivity)
      _ = |dyadicFreq ℓ| * (Q : ℝ) / (u₀ : ℝ) ^ 2 := by rw [sq]; ring
  calc ‖(((1 / (y : ℝ) - 1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)) +
        (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) *
          (cPhase (dyadicFreq ℓ * Real.log ((y : ℝ) / (u₀ : ℝ))) - 1)‖
      ≤ (Q : ℝ) / (u₀ : ℝ) ^ 2 + |dyadicFreq ℓ| * (Q : ℝ) / (u₀ : ℝ) ^ 2 :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (1 + |dyadicFreq ℓ|) * (Q : ℝ) / (u₀ : ℝ) ^ 2 := by ring

/-- Exact `1 / (k + 1)^2` norm decay for period-`2 * 3^(n+1)` Mellin blocks. -/
private theorem norm_mellinBlock_succ_le_40a (n : ℕ) (ℓ : ℤ) (k : ℕ) :
    ‖mellinBlock n ℓ (k + 1)‖ ≤
      ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  let P := 2 * 3 ^ (n + 1)
  let u₀ := (k + 1) * P
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  have hico : Finset.Ico ((k + 1) * P) ((k + 2) * P) = Finset.Ico u₀ (u₀ + P) := by
    congr 1; dsimp [u₀]; ring
  unfold mellinBlock
  change ‖∑ y ∈ Finset.Ico ((k + 1) * P) ((k + 2) * P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖ ≤ _
  rw [hico]
  have hzero_c : ∑ y ∈ Finset.Ico u₀ (u₀ + P),
      (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) *
        (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) = 0 := by
    rw [← Finset.sum_mul]
    have hreal : ∑ y ∈ Finset.Ico u₀ (u₀ + P), (if y % 2 = 1 then syrDiff n y else 0) = 0 := by
      have := sum_odd_period_eq_zmod_40a n u₀ id
      simpa only [id_eq, syrDiff_zmod_sum_zero_40a] using this
    have hc : ∑ y ∈ Finset.Ico u₀ (u₀ + P), (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) = 0 := by
      have hrew : ∀ y, (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) =
          ((if y % 2 = 1 then syrDiff n y else 0 : ℝ) : ℂ) := fun y => by split_ifs <;> simp
      simp_rw [hrew, ← Complex.ofReal_sum, hreal, Complex.ofReal_zero]
    rw [hc, zero_mul]
  have hrew : ∑ y ∈ Finset.Ico u₀ (u₀ + P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) =
      ∑ y ∈ Finset.Ico u₀ (u₀ + P),
        (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) *
          (((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
            ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) := by
    have hsub_eq : (∑ y ∈ Finset.Ico u₀ (u₀ + P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) - 0 =
        ∑ y ∈ Finset.Ico u₀ (u₀ + P),
          ((syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) -
            (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) *
              (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ))) := by
      conv_lhs => rw [← hzero_c]
      rw [Finset.sum_sub_distrib]
    rw [← sub_zero (∑ y ∈ Finset.Ico u₀ (u₀ + P), _), hsub_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold syrRecipDiff
    split_ifs <;> push_cast <;> ring
  rw [hrew]
  calc ‖∑ y ∈ Finset.Ico u₀ (u₀ + P),
          (if y % 2 = 1 then (syrDiff n y : ℂ) else 0) *
            (((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
              ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ))‖
      ≤ ∑ y ∈ Finset.Ico u₀ (u₀ + P),
          ‖(if y % 2 = 1 then (syrDiff n y : ℂ) else 0) *
            (((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
              ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ Finset.Ico u₀ (u₀ + P),
          (if y % 2 = 1 then |syrDiff n y| else 0) *
            ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (u₀ : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyi := Finset.mem_Ico.mp hy
        rw [norm_mul]
        have h1 : ‖if y % 2 = 1 then (syrDiff n y : ℂ) else 0‖ =
            if y % 2 = 1 then |syrDiff n y| else 0 := by
          split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (norm_recip_phase_sub_le_40a ℓ hu₀_pos hyi.1 hyi.2)
          (by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
    _ = (∑ y ∈ Finset.Ico u₀ (u₀ + P), (if y % 2 = 1 then |syrDiff n y| else 0)) *
          ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (u₀ : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) *
          ((1 + |dyadicFreq ℓ|) * (P : ℝ) / (u₀ : ℝ) ^ 2) := by
        rw [sum_odd_period_eq_zmod_40a n u₀ abs]
    _ = ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        unfold haarDiffNorm
        dsimp [u₀, P]
        push_cast
        field_simp [show (3 : ℝ) ^ (n + 1) ≠ 0 by positivity, show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]

private theorem mellinBlock_succ_summable_40a (n : ℕ) (ℓ : ℤ) :
    Summable (fun k : ℕ => mellinBlock n ℓ (k + 1)) := by
  refine Summable.of_norm ((inv_sq_sum_le_two_40a.1.mul_left ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => norm_mellinBlock_succ_le_40a n ℓ k))

/-- Convergence of the finite-cutoff partial sums `dyadicMellinPartial n ℓ X` to
`fullDyadicMellin n ℓ` as `X → ∞`, for every `n : ℕ` and `ℓ : ℤ`. -/
theorem dyadicMellinPartial_tendsto_fullDyadicMellin (n : ℕ) (ℓ : ℤ) :
    Tendsto (dyadicMellinPartial n ℓ) atTop (nhds (fullDyadicMellin n ℓ)) := by
  let P := 2 * 3 ^ (n + 1)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  unfold dyadicMellinPartial fullDyadicMellin
  refine tendsto_const_nhds.mul ?_
  have hblocks : Tendsto (fun q : ℕ => mellinBlock n ℓ 0 + ∑ k ∈ Finset.range q, mellinBlock n ℓ (k + 1))
      atTop (nhds (mellinBlock n ℓ 0 + ∑' k : ℕ, mellinBlock n ℓ (k + 1))) :=
    tendsto_const_nhds.add (mellinBlock_succ_summable_40a n ℓ).hasSum.tendsto_sum_nat
  have hq_tend : Tendsto (fun X : ℕ => X / P - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(b + 1) * P, fun X hX => by
      have : b + 1 ≤ X / P := (Nat.le_div_iff_mul_le hP_pos).mpr hX
      omega⟩
  have hmain := hblocks.comp hq_tend
  -- Show the remainder `∑_{y ∈ [(X/P)*P, X)} (syrRecipDiff n y) * dyadicPhase ℓ y → 0`
  have hrem0 : Tendsto (fun X : ℕ =>
      (∑ y ∈ Finset.range X, (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (mellinBlock n ℓ 0 + ∑ k ∈ Finset.range (X / P - 1), mellinBlock n ℓ (k + 1))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨P, fun X hX => ?_⟩)
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun X : ℕ => ((3 : ℝ) ^ (n + 1) * haarDiffNorm n * (2 * (P : ℝ))) / (X : ℝ)) atTop (nhds 0)))
    set q := X / P
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hP_pos).mpr (by simpa using hX)
    have hsum_q : mellinBlock n ℓ 0 + ∑ k ∈ Finset.range (q - 1), mellinBlock n ℓ (k + 1) =
        ∑ y ∈ Finset.range (q * P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) := by
      have hind : ∀ m : ℕ, ∑ k ∈ Finset.range m, mellinBlock n ℓ k =
          ∑ y ∈ Finset.range (m * P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          unfold mellinBlock
          change (∑ y ∈ Finset.range (m * P), _) + (∑ y ∈ Finset.Ico (m * P) ((m + 1) * P), _) = _
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
            Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right P (Nat.le_succ m))]
      have hqm : q = (q - 1) + 1 := by omega
      conv_rhs => rw [hqm, ← hind]
      rw [Finset.sum_range_succ']
      ring
    rw [hsum_q]
    have hqP_le : q * P ≤ X := Nat.div_mul_le_self X P
    have hX_lt : X < (q + 1) * P := by
      have := Nat.lt_mul_div_succ X hP_pos; dsimp [q]; nlinarith
    have hdiff_eq : (∑ y ∈ Finset.range X, (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) -
        (∑ y ∈ Finset.range (q * P), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) =
        ∑ y ∈ Finset.Ico (q * P) X, (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive (f := fun y => (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ))
          (Nat.zero_le (q * P)) hqP_le]
      ring
    rw [hdiff_eq]
    have hqP_pos : (0 : ℝ) < ((q * P : ℕ) : ℝ) := by positivity
    calc ‖∑ y ∈ Finset.Ico (q * P) X, (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖
        ≤ ∑ y ∈ Finset.Ico (q * P) X, ‖(syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ Finset.Ico (q * P) X, (if y % 2 = 1 then |syrDiff n y| else 0) / ((q * P : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hy_ge : q * P ≤ y := (Finset.mem_Ico.mp hy).1
          rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          unfold syrRecipDiff
          split_ifs with hyo
          · rw [abs_div, abs_of_nonneg (a := (y : ℝ)) (Nat.cast_nonneg y)]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hqP_pos (by exact_mod_cast hy_ge)
          · simp
      _ ≤ ∑ y ∈ Finset.Ico (q * P) (q * P + P), (if y % 2 = 1 then |syrDiff n y| else 0) / ((q * P : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by linarith))
            (fun _ _ _ => div_nonneg (by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) hqP_pos.le)
      _ = (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / ((q * P : ℕ) : ℝ) := by
          rw [← Finset.sum_div, sum_odd_period_eq_zmod_40a n (q * P) abs]
      _ = ((3 : ℝ) ^ (n + 1) * haarDiffNorm n) / ((q * P : ℕ) : ℝ) := by
          unfold haarDiffNorm; field_simp [show (3 : ℝ) ^ (n + 1) ≠ 0 by positivity]
      _ ≤ ((3 : ℝ) ^ (n + 1) * haarDiffNorm n * (2 * (P : ℝ))) / (X : ℝ) := by
          have hX_le : (X : ℝ) ≤ 2 * ((q * P : ℕ) : ℝ) := by
            have : X ≤ 2 * (q * P) := by nlinarith
            exact_mod_cast this
          have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_pos
          have hnum_nn : 0 ≤ (3 : ℝ) ^ (n + 1) * haarDiffNorm n := mul_nonneg (by positivity) (haarDiffNorm_nonneg n)
          have hX_le2 : (X : ℝ) ≤ (2 * (P : ℝ)) * ((q * P : ℕ) : ℝ) := by nlinarith
          rw [div_le_div_iff₀ hqP_pos (by exact_mod_cast (lt_of_lt_of_le hP_pos hX))]
          nlinarith
  have hadd := hmain.add hrem0
  rw [add_zero] at hadd
  exact hadd.congr fun X => by dsimp only [Function.comp_apply]; ring

/-- Convergence of the full-line depth-`n` Mellin transform `fullDyadicMellin n ℓ` to
`atomicFourierCoeff ℓ` as `n → ∞`, for every `ℓ : ℤ`. -/
theorem fullDyadicMellin_tendsto_atomicFourierCoeff (ℓ : ℤ) :
    Tendsto (fun n : ℕ => fullDyadicMellin n ℓ) atTop (nhds (atomicFourierCoeff ℓ)) := by
  have hgap : Tendsto (fun n : ℕ => fullDyadicMellin n ℓ - dyadicMellin n ℓ) atTop (nhds 0) := by
    obtain ⟨C₁, hC₁_pos, htao1⟩ := Collatz.Wave6.FineScale.tao_prop_1_14 1 (by norm_num)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => ((5 / 2 : ℝ) + |dyadicFreq ℓ|) * C₁ / (n : ℝ)) atTop (nhds 0))
    rw [← dyadicMellinPartial_two_mul_three_pow]
    unfold fullDyadicMellin dyadicMellinPartial
    rw [← mul_sub, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul]
    -- Split `mellinBlock n ℓ 0 - ∑_{y < 2*3^n}` as `∑_{y ∈ [2*3^n, 2*3^(n+1))}`
    have h0_sub : mellinBlock n ℓ 0 -
        ∑ y ∈ Finset.range (2 * 3 ^ n), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) =
        ∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) := by
      unfold mellinBlock
      simp only [zero_mul, zero_add, one_mul]
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive (f := fun y => (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ))
          (Nat.zero_le (2 * 3 ^ n)) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))]
      ring
    have hsplit : (mellinBlock n ℓ 0 + ∑' k : ℕ, mellinBlock n ℓ (k + 1)) -
        ∑ y ∈ Finset.range (2 * 3 ^ n), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ) =
        (∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) +
          ∑' k : ℕ, mellinBlock n ℓ (k + 1) := by
      rw [← h0_sub]; ring
    rw [hsplit]
    have hpart1 : ‖∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)),
        (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖ ≤ (3 / 2 : ℝ) * haarDiffNorm n := by
      calc ‖∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖
          ≤ ∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)), ‖(syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)),
              (if y % 2 = 1 then |syrDiff n y| else 0) / (2 * (3 : ℝ) ^ n) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy_ge : 2 * 3 ^ n ≤ y := (Finset.mem_Ico.mp hy).1
            rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
            unfold syrRecipDiff
            split_ifs with hyo
            · rw [abs_div, abs_of_nonneg (a := (y : ℝ)) (Nat.cast_nonneg y)]
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast hy_ge)
            · simp
        _ ≤ ∑ y ∈ Finset.Ico 0 (2 * 3 ^ (n + 1)),
              (if y % 2 = 1 then |syrDiff n y| else 0) / (2 * (3 : ℝ) ^ n) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le _))
              (fun _ _ _ => div_nonneg (by split_ifs <;> [exact abs_nonneg _; exact le_rfl]) (by positivity))
        _ = (∑ r : ZMod (3 ^ (n + 1)), |syrDiff n r.val|) / (2 * (3 : ℝ) ^ n) := by
            rw [← Finset.sum_div]
            simpa using congrArg (· / (2 * (3 : ℝ) ^ n)) (sum_odd_period_eq_zmod_40a n 0 abs)
        _ = (3 / 2 : ℝ) * haarDiffNorm n := by
            unfold haarDiffNorm
            have h3p : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := pow_succ (3 : ℝ) n
            rw [h3p]
            field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]
    have hpart2 : ‖∑' k : ℕ, mellinBlock n ℓ (k + 1)‖ ≤ (1 + |dyadicFreq ℓ|) * haarDiffNorm n := by
      have hs := mellinBlock_succ_summable_40a n ℓ
      have hdom := inv_sq_sum_le_two_40a.1.mul_left ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n)
      calc ‖∑' k : ℕ, mellinBlock n ℓ (k + 1)‖
          ≤ ∑' k : ℕ, ‖mellinBlock n ℓ (k + 1)‖ := norm_tsum_le_tsum_norm hs.norm
        _ ≤ ∑' k : ℕ, ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
            hs.norm.tsum_le_tsum (fun k => norm_mellinBlock_succ_le_40a n ℓ k) hdom
        _ = ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n) * ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 :=
            tsum_mul_left
        _ ≤ ((1 + |dyadicFreq ℓ|) / 2 * haarDiffNorm n) * 2 :=
            mul_le_mul_of_nonneg_left inv_sq_sum_le_two_40a.2
              (mul_nonneg (by positivity) (haarDiffNorm_nonneg n))
        _ = (1 + |dyadicFreq ℓ|) * haarDiffNorm n := by ring
    have hhaar_le : haarDiffNorm n ≤ C₁ / (n : ℝ) := by
      have htao := htao1 n 1 hn
      have hhaar_eq : haarDiffNorm n =
          ∑ x : ZMod (3 ^ (n + 1)),
            |Collatz.Theory.syrLaw (n + 1) x -
              Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 x) / (3 : ℝ) ^ 1| := by
        unfold haarDiffNorm
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h3p : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
        rw [← abs_of_pos h3p, ← abs_div]
        congr 1
        unfold syrDiff syrDensity syrDensityMod
        rw [ZMod.natCast_zmod_val]
        have hproj : ((x.val : ℕ) : ZMod (3 ^ n)) = Collatz.Wave6.FineScale.coarseProj n 1 x := by
          unfold Collatz.Wave6.FineScale.coarseProj
          have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, pow_succ 3 n⟩
          have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ n))) (ZMod.natCast_zmod_val x)
          rw [map_natCast] at h1
          exact h1
        rw [hproj, pow_succ, pow_one]
        field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]
      rw [hhaar_eq]
      have hrpow : (n : ℝ) ^ (-(1 : ℝ)) = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
      rw [hrpow] at htao
      calc ∑ x : ZMod (3 ^ (n + 1)),
            |Collatz.Theory.syrLaw (n + 1) x -
              Collatz.Theory.syrLaw n (Collatz.Wave6.FineScale.coarseProj n 1 x) / (3 : ℝ) ^ 1|
          ≤ C₁ * (1 / (n : ℝ)) := htao
        _ = C₁ / (n : ℝ) := by ring
    calc ‖(∑ y ∈ Finset.Ico (2 * 3 ^ n) (2 * 3 ^ (n + 1)), (syrRecipDiff n y : ℂ) * dyadicPhase ℓ (y : ℝ)) +
            ∑' k : ℕ, mellinBlock n ℓ (k + 1)‖
        ≤ (3 / 2 : ℝ) * haarDiffNorm n + (1 + |dyadicFreq ℓ|) * haarDiffNorm n :=
          (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
      _ = ((5 / 2 : ℝ) + |dyadicFreq ℓ|) * haarDiffNorm n := by ring
      _ ≤ ((5 / 2 : ℝ) + |dyadicFreq ℓ|) * (C₁ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hhaar_le (by positivity)
      _ = ((5 / 2 : ℝ) + |dyadicFreq ℓ|) * C₁ / (n : ℝ) := by ring
  have hadd := hgap.add (dyadic_mellin_tendsto_atomic_fourier.1 ℓ)
  rw [zero_add] at hadd
  exact hadd.congr fun n => by ring

theorem fullDyadicMellin_zero_zero :
    fullDyadicMellin 0 0 = ((- gammaDefect 0 : ℝ) : ℂ) := by
  have h1 := dyadicMellinPartial_tendsto_fullDyadicMellin 0 0
  have h2 : Tendsto (dyadicMellinPartial 0 0) atTop (nhds ((- gammaDefect 0 : ℝ) : ℂ)) := by
    have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp (syrRecipDiff_partial_sum_tendsto 0)
    refine hr.congr fun X => ?_
    dsimp only [Function.comp_apply]
    unfold dyadicMellinPartial
    simp [omegaPhase_zero, dyadicPhase_zero, Complex.ofReal_sum]
  exact tendsto_nhds_unique h1 h2

theorem fullDyadicMellin_neg (n : ℕ) (ℓ : ℤ) :
    fullDyadicMellin n (-ℓ) = starRingEnd ℂ (fullDyadicMellin n ℓ) := by
  have h1 := dyadicMellinPartial_tendsto_fullDyadicMellin n (-ℓ)
  have h2 := Complex.continuous_conj.continuousAt.tendsto.comp (dyadicMellinPartial_tendsto_fullDyadicMellin n ℓ)
  have heq : ∀ X : ℕ, dyadicMellinPartial n (-ℓ) X = starRingEnd ℂ (dyadicMellinPartial n ℓ X) := fun X => by
    unfold dyadicMellinPartial
    rw [map_mul, map_pow, omegaPhase_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, dyadicPhase_neg]
  exact tendsto_nhds_unique h1 (h2.congr fun X => (heq X).symm)

/-- Twisted attenuation loss term at depth `n` and odd integer `x`:
`ω_ℓ^n * ((ρ_{n+1}(x) - ρ_n(x)) / x) * x^{i τ_ℓ} * twistedLoss ℓ x`. -/
noncomputable def twistedLossTerm (ℓ : ℤ) (n x : ℕ) : ℂ :=
  (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x

/-- Joint absolute summability of `twistedLossTerm ℓ n x` over `(n, x) : ℕ × ℕ`. -/
theorem twistedLossTerm_prod_summable (ℓ : ℤ) :
    Summable (fun p : ℕ × ℕ => ‖twistedLossTerm ℓ p.1 p.2‖) := by
  let C : ℝ := (4 / 3 : ℝ) * (1 + |dyadicFreq ℓ|)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hle : ∀ n x : ℕ, ‖twistedLossTerm ℓ n x‖ ≤ C * |lambdaStep (n + 1) x - lambdaStep n x| := by
    intro n x
    unfold twistedLossTerm
    rw [norm_mul, norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
      dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x % 2 = 1
    · have hx1 : 1 ≤ x := by omega
      have hloss := twisted_attenuation_factor_identity.2.2.1 ℓ hx1
      have hlam : |lambdaStep (n + 1) x - lambdaStep n x| = (1 - rDisc x) * |syrRecipDiff n x| := by
        unfold lambdaStep syrRecip syrRecipDiff syrDiff
        simp only [hx, ↓reduceIte]
        have h1 : (1 - rDisc x) * (syrDensity (n + 1) x / (x : ℝ)) -
            (1 - rDisc x) * (syrDensity n x / (x : ℝ)) =
            (1 - rDisc x) * ((syrDensity (n + 1) x - syrDensity n x) / (x : ℝ)) := by ring
        rw [h1, abs_mul, abs_of_nonneg (by linarith [rDisc_le_one_40a x])]
      rw [hlam]
      calc |syrRecipDiff n x| * ‖twistedLoss ℓ x‖
          ≤ |syrRecipDiff n x| * (C * (1 - rDisc x)) := mul_le_mul_of_nonneg_left hloss (abs_nonneg _)
        _ = C * ((1 - rDisc x) * |syrRecipDiff n x|) := by ring
    · unfold syrRecipDiff; simp only [hx, ↓reduceIte, abs_zero, zero_mul]; positivity
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun n => ((lambdaStep_diff_l1_summable.1 n).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) (hle n), ?_⟩
  refine (lambdaStep_diff_l1_summable.2.1.mul_left C).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => ?_
  have hr : Summable (fun x : ℕ => ‖twistedLossTerm ℓ n x‖) :=
    ((lambdaStep_diff_l1_summable.1 n).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) (hle n)
  exact (hr.tsum_le_tsum (hle n) ((lambdaStep_diff_l1_summable.1 n).mul_left C)).trans_eq tsum_mul_left

/-- On any interval `[u₀, u₀ + 6 * 3^(n+1))`, the odd integers `y` with `(2^a * y) % 3 = 1`
map `y ↦ (2^a * y - 1) / 3` bijectively onto `ZMod (3^(n+1))`! -/
private theorem sum_preimage_period_zero_40a (n a u₀ : ℕ) (_ha : 1 ≤ a) :
    ∑ y ∈ Finset.Ico u₀ (u₀ + 6 * 3 ^ (n + 1)),
      (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then syrDiff n ((2 ^ a * y - 1) / 3) else 0) = 0 := by
  let P3 := 3 ^ (n + 1)
  have hP3_pos : 0 < P3 := by dsimp [P3]; positivity
  let S := (Finset.Ico u₀ (u₀ + 6 * P3)).filter (fun y => y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1)
  rw [← Finset.sum_filter]
  have heq_zmod : ∑ y ∈ S, syrDiff n ((2 ^ a * y - 1) / 3) = ∑ r : ZMod P3, syrDiff n r.val := by
    refine Finset.sum_bij (fun y _ => (((2 ^ a * y - 1) / 3 : ℕ) : ZMod P3))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · -- Injectivity: if `x(y₁) ≡ x(y₂) (mod 3^(n+1))`, then `2^a y₁ ≡ 2^a y₂ (mod 3^(n+2))`,
      -- hence `y₁ ≡ y₂ (mod 3^(n+2))` and `y₁ ≡ y₂ (mod 2)`, hence `y₁ = y₂` inside `[u₀, u₀ + 6*P3)`.
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := Finset.mem_filter.mp hy₁
      have h2 := Finset.mem_filter.mp hy₂
      have h1i := Finset.mem_Ico.mp h1.1
      have h2i := Finset.mem_Ico.mp h2.1
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ P3).mp heq
      have h3x1 : 3 * ((2 ^ a * y₁ - 1) / 3) + 1 = 2 ^ a * y₁ := by
        have hpos : 1 ≤ 2 ^ a * y₁ := Nat.mul_pos (by positivity) (by omega)
        omega
      have h3x2 : 3 * ((2 ^ a * y₂ - 1) / 3) + 1 = 2 ^ a * y₂ := by
        have hpos : 1 ≤ 2 ^ a * y₂ := Nat.mul_pos (by positivity) (by omega)
        omega
      have hdvd_x : (P3 : ℤ) ∣ (((2 ^ a * y₁ - 1) / 3 : ℕ) : ℤ) - (((2 ^ a * y₂ - 1) / 3 : ℕ) : ℤ) :=
        Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr hmod).symm)
      have hdvd_3x : (3 * P3 : ℤ) ∣ (2 ^ a : ℤ) * ((y₁ : ℤ) - (y₂ : ℤ)) := by
        obtain ⟨q, hq⟩ := hdvd_x
        refine ⟨q, ?_⟩
        have h1z : 3 * (((2 ^ a * y₁ - 1) / 3 : ℕ) : ℤ) + 1 = (2 ^ a : ℤ) * (y₁ : ℤ) := by exact_mod_cast h3x1
        have h2z : 3 * (((2 ^ a * y₂ - 1) / 3 : ℕ) : ℤ) + 1 = (2 ^ a : ℤ) * (y₂ : ℤ) := by exact_mod_cast h3x2
        linarith
      have hcop3 : IsCoprime (3 * P3 : ℤ) (2 ^ a : ℤ) := by
        have h3p : 3 * P3 = 3 ^ (n + 2) := by dsimp [P3]; ring
        have hc : Nat.Coprime (3 * P3) (2 ^ a) := by
          rw [h3p]; exact (show Nat.Coprime 3 2 by decide).pow (n + 2) a
        exact Nat.isCoprime_iff_coprime.mpr hc
      have hdvd_3 : (3 * P3 : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := hcop3.dvd_of_dvd_mul_left hdvd_3x
      have hdvd_2 : (2 : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := by omega
      have hcop2 : IsCoprime (2 : ℤ) (3 * P3 : ℤ) := by
        have h3p : 3 * P3 = 3 ^ (n + 2) := by dsimp [P3]; ring
        exact Nat.isCoprime_iff_coprime.mpr (by rw [h3p]; exact (show Nat.Coprime 2 3 by decide).pow_right (n + 2))
      have hdvd_6 : (6 * P3 : ℤ) ∣ (y₁ : ℤ) - (y₂ : ℤ) := by
        have := hcop2.mul_dvd hdvd_2 hdvd_3
        rwa [show (2 : ℤ) * (3 * P3 : ℤ) = (6 * P3 : ℤ) by ring] at this
      obtain ⟨q, hq⟩ := hdvd_6
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have hy_eq : (y₁ : ℤ) = (y₂ : ℤ) := by linarith
      exact_mod_cast hy_eq
    · -- Surjectivity: solve `2^a * y ≡ 3 * r.val + 1 (mod 3 * P3)` and `y ≡ 1 (mod 2)` inside `[u₀, u₀ + 6*P3)`!
      intro r _
      have h3p : 3 * P3 = 3 ^ (n + 2) := by dsimp [P3]; ring
      have hcop_2a : Nat.Coprime (2 ^ a) (3 * P3) := by
        rw [h3p]; exact (show Nat.Coprime 2 3 by decide).pow a (n + 2)
      -- Invert `2^a` in `ZMod (3 * P3)`
      let u2a : (ZMod (3 * P3))ˣ := ZMod.unitOfCoprime (2 ^ a) hcop_2a
      let target : ZMod (3 * P3) := ((u2a⁻¹ : (ZMod (3 * P3))ˣ) : ZMod (3 * P3)) * ((3 * r.val + 1 : ℕ) : ZMod (3 * P3))
      have htarget : ((2 ^ a : ℕ) : ZMod (3 * P3)) * target = ((3 * r.val + 1 : ℕ) : ZMod (3 * P3)) := by
        dsimp [target]
        rw [← mul_assoc]
        have hu : ((2 ^ a : ℕ) : ZMod (3 * P3)) = (u2a : ZMod (3 * P3)) := rfl
        rw [hu, Units.mul_inv, one_mul]
      let Q3 := 3 * P3
      have hQ3_pos : 0 < Q3 := by dsimp [Q3]; positivity
      have hQ3_odd : Q3 % 2 = 1 := by
        dsimp [Q3]; rw [h3p]
        induction (n + 2) with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      let d := (target.val + Q3 - u₀ % Q3) % Q3
      have hd_lt : d < Q3 := Nat.mod_lt _ hQ3_pos
      let y₁ := u₀ + d
      let y₂ := u₀ + d + Q3
      have hy_check : ∀ y : ℕ, (y : ZMod Q3) = target →
          (2 ^ a * y) % 3 = 1 ∧ (((2 ^ a * y - 1) / 3 : ℕ) : ZMod P3) = r := by
        intro y hy_eq
        have hmul : ((2 ^ a * y : ℕ) : ZMod Q3) = ((3 * r.val + 1 : ℕ) : ZMod Q3) := by
          rw [Nat.cast_mul, hy_eq]; exact htarget
        have hmodQ := (ZMod.natCast_eq_natCast_iff (2 ^ a * y) (3 * r.val + 1) Q3).mp hmul
        have hmod3 : (2 ^ a * y) % 3 = 1 := by
          have hdvd3 : 3 ∣ Q3 := ⟨P3, rfl⟩
          have hm3 := hmodQ.of_dvd hdvd3
          rw [Nat.ModEq] at hm3
          omega
        refine ⟨hmod3, ?_⟩
        have hpos_2ay : 1 ≤ 2 ^ a * y := by
          by_contra h0; have : 2 ^ a * y = 0 := by omega
          rw [this] at hmod3; norm_num at hmod3
        have h3x : 3 * ((2 ^ a * y - 1) / 3) + 1 = 2 ^ a * y := by omega
        have hdvdQ : (Q3 : ℤ) ∣ (2 ^ a * y : ℤ) - (3 * r.val + 1 : ℤ) :=
          Int.modEq_iff_dvd.mp ((Int.natCast_modEq_iff.mpr hmodQ).symm)
        obtain ⟨q, hq⟩ := hdvdQ
        have hdiv3 : (((2 ^ a * y - 1) / 3 : ℕ) : ℤ) - (r.val : ℤ) = (P3 : ℤ) * q := by
          have h3xz : 3 * (((2 ^ a * y - 1) / 3 : ℕ) : ℤ) + 1 = (2 ^ a * y : ℤ) := by exact_mod_cast h3x
          have hQ3z : (Q3 : ℤ) = 3 * (P3 : ℤ) := Nat.cast_mul 3 P3
          rw [hQ3z] at hq
          linarith
        have hmodP : ((2 ^ a * y - 1) / 3) ≡ r.val [MOD P3] :=
          Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩)
        rw [← ZMod.natCast_zmod_val r]
        exact (ZMod.natCast_eq_natCast_iff _ _ P3).mpr hmodP
      have hy1_mod : (y₁ : ZMod Q3) = target := by
        have h1 : y₁ % Q3 = target.val := by
          have ht_lt : target.val < Q3 := target.val_lt
          have hu_lt : u₀ % Q3 < Q3 := Nat.mod_lt _ hQ3_pos
          dsimp [y₁, d]
          have hsum : u₀ % Q3 + (target.val + Q3 - u₀ % Q3) = target.val + Q3 := by omega
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
        rw [← ZMod.natCast_zmod_val target]
        exact (ZMod.natCast_eq_natCast_iff y₁ target.val Q3).mpr (by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt target.val_lt])
      have hy2_mod : (y₂ : ZMod Q3) = target := by
        dsimp [y₂]; rw [Nat.cast_add, ZMod.natCast_self, add_zero]; exact hy1_mod
      by_cases hy1_odd : y₁ % 2 = 1
      · have hc := hy_check y₁ hy1_mod
        exact ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [Q3] at hd_lt; omega⟩,
          hy1_odd, hc.1⟩, hc.2⟩
      · have hy2_odd : y₂ % 2 = 1 := by dsimp [y₂]; omega
        have hc := hy_check y₂ hy2_mod
        exact ⟨y₂, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [Q3] at hd_lt; omega⟩,
          hy2_odd, hc.1⟩, hc.2⟩
    · intro y _
      exact syrDiff_period_eq_40a n ((2 ^ a * y - 1) / 3)
  rw [heq_zmod, syrDiff_zmod_sum_zero_40a]

/-- Elementary harmonic interval bound: `∑_{y ∈ [L, R)} (1 / y) ≤ 1 + log(R / L)` for `1 ≤ L ≤ R`. -/
private theorem sum_inv_Ico_le_one_add_log_40a {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    ∑ y ∈ Finset.Ico L R, (1 : ℝ) / (y : ℝ) ≤ 1 + Real.log ((R : ℝ) / (L : ℝ)) := by
  have hstep : ∀ y : ℕ, 1 ≤ y → (1 : ℝ) / ((y + 1 : ℕ) : ℝ) ≤ Real.log (((y + 1 : ℕ) : ℝ) / (y : ℝ)) := by
    intro y hy
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have h1_pos : (0 : ℝ) < ((y + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos h1_pos)
    rw [Real.log_div hy_pos.ne' h1_pos.ne'] at hlog
    rw [Real.log_div h1_pos.ne' hy_pos.ne']
    have hsub : 1 - (y : ℝ) / ((y + 1 : ℕ) : ℝ) = 1 / ((y + 1 : ℕ) : ℝ) := by
      field_simp [h1_pos.ne']; push_cast; ring
    linarith
  by_cases heq : L = R
  · subst heq; simp [div_self (show (L : ℝ) ≠ 0 by positivity)]
  · have hlt : L < R := lt_of_le_of_ne hLR heq
    have hsplit : Finset.Ico L R = insert L (Finset.Ico (L + 1) R) := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hfirst : (1 : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hL
    have hrest : ∑ y ∈ Finset.Ico (L + 1) R, (1 : ℝ) / (y : ℝ) ≤ Real.log ((R : ℝ) / (L : ℝ)) := by
      have hind : ∀ k : ℕ, ∑ y ∈ Finset.Ico (L + 1) (L + 1 + k), (1 : ℝ) / (y : ℝ) ≤
          Real.log (((L + k : ℕ) : ℝ) / (L : ℝ)) := by
        intro k
        induction k with
        | zero => simp [div_self (show (L : ℝ) ≠ 0 by positivity)]
        | succ k ih =>
          have hcon : Finset.Ico (L + 1) (L + 1 + (k + 1)) =
              insert (L + 1 + k) (Finset.Ico (L + 1) (L + 1 + k)) := by
            ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hcon, Finset.sum_insert (by simp)]
          have hs := hstep (L + k) (by omega)
          have hlog_add : Real.log (((L + (k + 1) : ℕ) : ℝ) / (L : ℝ)) =
              Real.log (((L + k : ℕ) : ℝ) / (L : ℝ)) +
                Real.log (((L + k + 1 : ℕ) : ℝ) / ((L + k : ℕ) : ℝ)) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1
            have hne : ((L + k : ℕ) : ℝ) ≠ 0 := by positivity
            have hLne : (L : ℝ) ≠ 0 := by positivity
            field_simp [hne, hLne]; push_cast; ring
          rw [hlog_add]
          have hs' : (1 : ℝ) / ((L + 1 + k : ℕ) : ℝ) ≤ Real.log (((L + k + 1 : ℕ) : ℝ) / ((L + k : ℕ) : ℝ)) := by
            rwa [show L + 1 + k = L + k + 1 by omega]
          linarith
      have hR : R = L + 1 + (R - L - 1) := by omega
      have hR2 : R - 1 = L + (R - L - 1) := by omega
      have h1 := hind (R - L - 1)
      rw [← hR, ← hR2] at h1
      have hR1_pos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < R - 1 by omega)
      refine h1.trans (Real.log_le_log (div_pos hR1_pos (by positivity)) ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le R 1)) (by positivity)
    linarith

/-- **Pillar 2.3a — Exact One-Step Twisted Telescoping Identity (`fullDyadicMellin_step_eq`):**
For every `n : ℕ` and every `ℓ : ℤ`,
`fullDyadicMellin (n + 1) ℓ - fullDyadicMellin n ℓ = - ∑' x, twistedLossTerm ℓ n x`. -/
theorem fullDyadicMellin_step_eq (n : ℕ) (ℓ : ℤ) :
    fullDyadicMellin (n + 1) ℓ - fullDyadicMellin n ℓ = - ∑' x : ℕ, twistedLossTerm ℓ n x := by
  have hloss_row : Summable (fun x : ℕ => twistedLossTerm ℓ n x) :=
    Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (twistedLossTerm_prod_summable ℓ) |>.1 n)
  suffices hzero : Tendsto (fun X : ℕ =>
      (dyadicMellinPartial (n + 1) ℓ X - dyadicMellinPartial n ℓ X) +
        ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x) atTop (nhds 0) by
    have hlim : Tendsto (fun X : ℕ =>
        (dyadicMellinPartial (n + 1) ℓ X - dyadicMellinPartial n ℓ X) +
          ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x) atTop
        (nhds ((fullDyadicMellin (n + 1) ℓ - fullDyadicMellin n ℓ) + ∑' x : ℕ, twistedLossTerm ℓ n x)) :=
      ((dyadicMellinPartial_tendsto_fullDyadicMellin (n + 1) ℓ).sub
        (dyadicMellinPartial_tendsto_fullDyadicMellin n ℓ)).add hloss_row.hasSum.tendsto_sum_nat
    have heq0 := tendsto_nhds_unique hlim hzero
    linear_combination heq0
  -- Decompose the cutoff discrepancy by Syracuse valuation `a = k + 1` reindexed by `y = syr x`
  let valSlice : ℕ → ℕ → ℂ := fun k X =>
    let a := k + 1
    (omegaPhase ℓ) ^ (n + 1) * ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) *
      if k = 0 then
        - ∑ y ∈ Finset.Ico X ((3 * X + 1) / 2),
            if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then
              ((syrDiff n ((2 ^ a * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
            else 0
      else
        ∑ y ∈ Finset.Ico ((3 * X + 2 ^ a) / 2 ^ a) X,
          if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then
            ((syrDiff n ((2 ^ a * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
          else 0
  -- Step 1: Exact algebraic identity `(M_{n+1}(X) - M_n(X)) + ∑_{x < X} loss = ∑'_k valSlice k X` for `X ≥ 1`
  have hdecomp : ∀ X : ℕ, 1 ≤ X →
      (dyadicMellinPartial (n + 1) ℓ X - dyadicMellinPartial n ℓ X) +
        ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x = ∑' k : ℕ, valSlice k X := by
    intro X hX
    -- Express `dyadicMellinPartial (n + 1) ℓ X` as a sum over `(y < X, a ≥ 1)` via `syrRecipDiff_step_hasSum`
    have hstep_y : ∀ y : ℕ,
        HasSum (fun x : ℕ =>
          if x % 2 = 1 ∧ syr x = y then
            (omegaPhase ℓ) ^ (n + 1) * (rDisc x : ℂ) * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (y : ℝ)
          else 0)
          ((omegaPhase ℓ) ^ (n + 1) * (syrRecipDiff (n + 1) y : ℂ) * dyadicPhase ℓ (y : ℝ)) := by
      intro y
      have h1 := ((Complex.ofRealCLM.hasSum (syrRecipDiff_step_hasSum n y)).mul_left
        ((omegaPhase ℓ) ^ (n + 1))).mul_right (dyadicPhase ℓ (y : ℝ))
      refine h1.congr_fun fun x => ?_
      dsimp only [Complex.ofRealCLM_apply]
      split_ifs <;> push_cast <;> ring
    have hsum_y := hasSum_sum fun y (_ : y ∈ Finset.range X) => hstep_y y
    -- Collapse the finite `y`-sum inside `HasSum` to `if x % 2 = 1 ∧ syr x < X`
    have hM1 : HasSum (fun x : ℕ =>
        if x % 2 = 1 ∧ syr x < X then
          (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)
        else 0) (dyadicMellinPartial (n + 1) ℓ X) := by
      have hrew_tot : (∑ y ∈ Finset.range X,
          (omegaPhase ℓ) ^ (n + 1) * (syrRecipDiff (n + 1) y : ℂ) * dyadicPhase ℓ (y : ℝ)) =
          dyadicMellinPartial (n + 1) ℓ X := by
        unfold dyadicMellinPartial
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hrew_tot] at hsum_y
      refine hsum_y.congr_fun fun x => ?_
      by_cases hx : x % 2 = 1 ∧ syr x < X
      · simp only [hx, and_self, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single (syr x)]
        · simp only [and_self, ↓reduceIte]
          have hatt := twisted_attenuation_factor_identity.1 ℓ hx.1
          change (omegaPhase ℓ) ^ (n + 1) * (rDisc x : ℂ) * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (syr x : ℝ) = _
          unfold rDisc
          rw [pow_succ]
          linear_combination ((omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ)) * hatt
        · intro y _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hx.2))
      · simp only [hx, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_range] at hy
        split_ifs with h
        · exfalso; exact hx ⟨h.1, h.2.symm ▸ hy⟩
        · rfl
    -- Subtract the finite sum over `x < X`
    have hM0 : HasSum (fun x : ℕ =>
        if x % 2 = 1 ∧ x < X then
          (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)
        else 0) (dyadicMellinPartial n ℓ X - ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x) := by
      have hfin : (∑ x ∈ Finset.range X,
          if x % 2 = 1 ∧ x < X then
            (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)
          else 0) = dyadicMellinPartial n ℓ X - ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x := by
        unfold dyadicMellinPartial twistedLossTerm
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt := Finset.mem_range.mp hx
        by_cases hxo : x % 2 = 1
        · simp only [hxo, hxlt, and_self, ↓reduceIte]; ring
        · unfold syrRecipDiff; simp [hxo]
      rw [← hfin]
      exact hasSum_sum_of_ne_finset_zero (s := Finset.range X) fun x hx => by
        rw [Finset.mem_range] at hx; simp [hx]
    have hsub := hM1.sub hM0
    have hsub_rhs : dyadicMellinPartial (n + 1) ℓ X -
        (dyadicMellinPartial n ℓ X - ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x) =
        (dyadicMellinPartial (n + 1) ℓ X - dyadicMellinPartial n ℓ X) +
          ∑ x ∈ Finset.range X, twistedLossTerm ℓ n x := by ring
    rw [hsub_rhs] at hsub
    -- Group the `x`-sum by `k = syrVal x - 1` (absolutely summable in `x` since `syr x < X` has `rDisc x / x = (3/2^a)/y`)
    let termX : ℕ → ℂ := fun x =>
      (if x % 2 = 1 ∧ syr x < X then
        (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)
      else 0) -
      (if x % 2 = 1 ∧ x < X then
        (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)
      else 0)
    -- Show `termX` is absolutely summable (hence we can partition by `k = syrVal x - 1` via Fubini!)
    have hterm_abs : Summable (fun x : ℕ => ‖termX x‖) := by
      have h1 : Summable (fun x : ℕ => ‖if x % 2 = 1 ∧ syr x < X then
          (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x) else 0‖) := by
        have hy_abs : ∀ y ∈ Finset.range X, Summable (fun x : ℕ =>
            if x % 2 = 1 ∧ syr x = y then rDisc x * |syrRecipDiff n x| else 0) := fun y _ => by
          by_cases hyo : y % 2 = 1
          · have h0 := (syrDensity_step 0 hyo).summable.mul_right (3 * (2 : ℝ) ^ n / (y : ℝ))
            refine h0.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg (rDisc_nonneg_40a _) (abs_nonneg _); exact le_rfl]) fun x => ?_
            split_ifs with hx
            · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
              have hrat := rDisc_ratio_eq hx.1 hx.2
              unfold syrRecipDiff
              simp only [hx.1, syrDensity_zero, mul_one, ↓reduceIte, abs_div, abs_of_pos hx_pos]
              have hrew : rDisc x * (|syrDiff n x| / (x : ℝ)) =
                  (3 / (2 : ℝ) ^ syrVal x) * (|syrDiff n x| / (y : ℝ)) := by
                calc rDisc x * (|syrDiff n x| / (x : ℝ))
                    = (rDisc x * (1 / (x : ℝ))) * |syrDiff n x| := by ring
                  _ = ((3 / (2 : ℝ) ^ syrVal x) * (1 / (y : ℝ))) * |syrDiff n x| := by rw [hrat]
                  _ = (3 / (2 : ℝ) ^ syrVal x) * (|syrDiff n x| / (y : ℝ)) := by ring
              rw [hrew]
              have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (abs_syrDiff_le_40a n x) hy_pos.le) (by positivity)
            · simp only [zero_mul, le_refl]
          · refine summable_zero.congr fun x => ?_
            split_ifs with hx
            · exfalso; exact hyo (hx.2 ▸ (syr_spec_40a x).2)
            · rfl
        refine (summable_sum hy_abs).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
        by_cases hx : x % 2 = 1 ∧ syr x < X
        · simp only [hx, and_self, ↓reduceIte]
          have hatt := twisted_attenuation_factor_identity.1 ℓ hx.1
          have hnorm_att : ‖dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)‖ = rDisc x := by
            rw [← hatt, norm_mul, omegaPhase_norm, one_mul, norm_mul, dyadicPhase_norm, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            unfold rDisc
            exact abs_of_nonneg (by positivity)
          have hlhs : ‖(omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x)‖ =
              rDisc x * |syrRecipDiff n x| := by
            rw [mul_assoc ((omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ)), norm_mul, hnorm_att,
              norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
            ring
          rw [hlhs]
          rw [Finset.sum_eq_single (syr x)]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hx.2))
        · simp only [hx, ↓reduceIte, norm_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact mul_nonneg (rDisc_nonneg_40a _) (abs_nonneg _); exact le_rfl]
      have h2 : Summable (fun x : ℕ => ‖if x % 2 = 1 ∧ x < X then
          (omegaPhase ℓ) ^ n * (syrRecipDiff n x : ℂ) * dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x) else 0‖) :=
        summable_of_ne_finset_zero (s := Finset.range X) fun x hx => by rw [Finset.mem_range] at hx; simp [hx]
      exact (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_sub_le _ _
    -- Partition `termX` over `k : ℕ` where `syrVal x = k + 1`
    let g2 : ℕ × ℕ → ℂ := fun p => if syrVal p.2 = p.1 + 1 then termX p.2 else 0
    have hg2_abs : Summable (fun p : ℕ × ℕ => ‖g2 p‖) := by
      have hswap : Summable (fun p : ℕ × ℕ => ‖g2 (p.2, p.1)‖) := by
        rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
        refine ⟨fun x => summable_of_ne_finset_zero (s := {syrVal x - 1}) fun k hk => ?_, ?_⟩
        · dsimp [g2]
          have hne : k ≠ syrVal x - 1 := Finset.mem_singleton.not.mp hk
          split_ifs with h
          · exfalso; omega
          · rw [norm_zero]
        · refine hterm_abs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun x => ?_
          by_cases hx0 : syrVal x = 0
          · have h0 : (fun k : ℕ => ‖g2 (k, x)‖) = fun _ => 0 := by
              funext k; dsimp [g2]; simp [hx0]
            rw [h0, tsum_zero]; exact norm_nonneg _
          · rw [tsum_eq_single (syrVal x - 1)]
            · dsimp [g2]
              have hvv : syrVal x = syrVal x - 1 + 1 := by omega
              split_ifs
              exact le_rfl
            · intro k hk
              dsimp [g2]
              have hne : syrVal x ≠ k + 1 := by omega
              split_ifs with h
              · exact absurd h hne
              · exact norm_zero
      exact ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖g2 p‖)).mp hswap
    have hg2_sum : Summable g2 := Summable.of_norm hg2_abs
    have hsum_k : (∑' x : ℕ, termX x) = ∑' k : ℕ, ∑' x : ℕ, g2 (k, x) := by
      have h1 : (∑' x : ℕ, termX x) = ∑' x : ℕ, ∑' k : ℕ, g2 (k, x) := by
        refine tsum_congr fun x => ?_
        by_cases hxo : x % 2 = 1
        · have hv := syrVal_pos_40a hxo
          rw [tsum_eq_single (syrVal x - 1)]
          · dsimp [g2]
            have hvv : syrVal x = syrVal x - 1 + 1 := by omega
            split_ifs
            rfl
          · intro k hk
            dsimp [g2]
            have hne : syrVal x ≠ k + 1 := by omega
            split_ifs with h
            · exact absurd h hne
            · rfl
        · have htx0 : termX x = 0 := by dsimp [termX]; simp [hxo]
          rw [htx0]
          symm
          have h0 : (fun k : ℕ => g2 (k, x)) = fun _ => 0 := by
            funext k; dsimp [g2]; simp [htx0]
          rw [h0, tsum_zero]
      have hg2_row : ∀ k : ℕ, Summable (fun x : ℕ => g2 (k, x)) := fun k =>
        Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hg2_abs |>.1 k)
      have hg2_col : ∀ x : ℕ, Summable (fun k : ℕ => g2 (k, x)) := fun x =>
        summable_of_ne_finset_zero (s := {syrVal x - 1}) fun k hk => by
          dsimp [g2]
          have hne : k ≠ syrVal x - 1 := Finset.mem_singleton.not.mp hk
          split_ifs with h
          · exfalso; omega
          · rfl
      rw [h1, Summable.tsum_comm' (f := fun k x => g2 (k, x)) hg2_sum hg2_row hg2_col]
    rw [← hsub.tsum_eq]
    change (∑' x : ℕ, termX x) = ∑' k : ℕ, valSlice k X
    rw [hsum_k]
    refine tsum_congr fun k => ?_
    -- Identify `∑'_x g2 (k, x)` with `valSlice k X` via `x = (2^(k+1) * y - 1) / 3`!
    dsimp [valSlice, g2]
    set a := k + 1
    have ha_pos : 1 ≤ a := by omega
    by_cases hk0 : k = 0
    · -- `a = 1`: `syr x = (3x + 1)/2 > x`, so only `x < X ≤ syr x` contributes!
      have ha1 : a = 1 := by omega
      split_ifs
      have hsupp : ∀ x : ℕ, x ∉ Finset.range X → (if syrVal x = a then termX x else 0) = 0 := by
        intro x hx
        rw [Finset.mem_range, not_lt] at hx
        split_ifs with hv
        · dsimp [termX]
          have hnot_lt : ¬ x < X := by omega
          have hnot_syr : ¬ syr x < X := by
            have hsp := (syr_spec_40a x).1
            rw [hv, ha1, pow_one] at hsp
            omega
          simp [hnot_lt, hnot_syr]
        · rfl
      rw [tsum_eq_sum hsupp]
      let Sx := (Finset.range X).filter (fun x => x % 2 = 1 ∧ syrVal x = 1 ∧ X ≤ syr x)
      have hl : ∑ x ∈ Finset.range X, (if syrVal x = a then termX x else 0) =
          ∑ x ∈ Sx, -((omegaPhase ℓ) ^ (n + 1) * ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) *
            (((syrDiff n x / (syr x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (syr x : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt := Finset.mem_range.mp hx
        by_cases hc : x % 2 = 1 ∧ syrVal x = 1 ∧ X ≤ syr x
        · simp only [hc, ha1, and_self, ↓reduceIte]
          dsimp [termX]
          have hnot : ¬ syr x < X := by omega
          simp only [hc.1, hxlt, hnot, and_false, and_true, ↓reduceIte, zero_sub]
          have hatt := twisted_attenuation_factor_identity.1 ℓ hc.1
          have hrat := rDisc_ratio_eq hc.1 rfl
          have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          have hsy_pos : (0 : ℝ) < (syr x : ℝ) := by
            have := (syr_spec_40a x).2; exact_mod_cast (show 0 < syr x by omega)
          rw [← neg_eq_iff_eq_neg, neg_neg]
          unfold syrRecipDiff
          simp only [hc.1, ↓reduceIte]
          have hpow_rw : (omegaPhase ℓ) ^ (n + 1) = (omegaPhase ℓ) ^ n * omegaPhase ℓ := pow_succ _ _
          rw [hpow_rw]
          have hr_eq : (rDisc x : ℂ) * ((syrDiff n x / (x : ℝ) : ℝ) : ℂ) =
              ((3 / (2 : ℝ) ^ (1 : ℕ) : ℝ) : ℂ) * ((syrDiff n x / (syr x : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            rw [hc.2.1] at hrat
            calc rDisc x * (syrDiff n x / (x : ℝ))
                = syrDiff n x * (rDisc x * (1 / (x : ℝ))) := by ring
              _ = syrDiff n x * ((3 / (2 : ℝ) ^ (1 : ℕ)) * (1 / (syr x : ℝ))) := by rw [hrat]
              _ = (3 / (2 : ℝ) ^ (1 : ℕ)) * (syrDiff n x / (syr x : ℝ)) := by ring
          have hatt' : omegaPhase ℓ * ((rDisc x : ℂ) * dyadicPhase ℓ (syr x : ℝ)) =
              dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x) := hatt
          linear_combination -((omegaPhase ℓ) ^ n * ((syrDiff n x / (x : ℝ) : ℝ) : ℂ)) * hatt'
            + ((omegaPhase ℓ) ^ n * omegaPhase ℓ * dyadicPhase ℓ (syr x : ℝ)) * hr_eq
        · simp only [hc, ↓reduceIte]
          split_ifs with hv
          · dsimp [termX]
            by_cases hxo : x % 2 = 1
            · have hsp := (syr_spec_40a x).1
              rw [hv, ha1, pow_one] at hsp
              have hlt_syr : syr x < X := by omega
              simp [hxo, hxlt, hlt_syr]
            · simp [hxo]
          · rfl
      rw [hl, mul_neg, ← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun x _ => syr x) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := Finset.mem_filter.mp hx
        have hxlt := Finset.mem_range.mp h1.1
        have hsp := (syr_spec_40a x).1
        rw [h1.2.2.1, pow_one] at hsp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1.2.2.2, by omega⟩, (syr_spec_40a x).2, ?_⟩
        rw [hk0]; simp only [zero_add, pow_one]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hsp1 := (syr_spec_40a x₁).1; rw [h1.2.1, pow_one] at hsp1
        have hsp2 := (syr_spec_40a x₂).1; rw [h2.2.1, pow_one] at hsp2
        omega
      · intro y hy
        have h1 := Finset.mem_filter.mp hy
        have hyi := Finset.mem_Ico.mp h1.1
        have hpre := syrVal_of_preimage_40a h1.2.1 ha_pos h1.2.2
        refine ⟨(2 ^ a * y - 1) / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
          hpre.2.2, ha1 ▸ hpre.1, hpre.2.1.symm ▸ hyi.1⟩, hpre.2.1⟩
        rw [ha1, pow_one]; omega
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        have hsp := (syr_spec_40a x).1; rw [h1.2.1, pow_one] at hsp
        have hpre : (2 ^ a * syr x - 1) / 3 = x := by rw [ha1, pow_one]; omega
        rw [hpre]
    · -- `k ≥ 1`, so `a = k + 1 ≥ 2`: `syr x = (3x + 1)/2^a < x`, so only `X ≤ x ∧ syr x < X` contributes!
      have ha2 : 2 ≤ a := by omega
      simp only [hk0, ↓reduceIte]
      -- `syr x < X` with `syrVal x = a` implies `3x + 1 = 2^a * syr x < 2^a * X`, so finite support in `range (2^a * X)`!
      have hsupp : ∀ x : ℕ, x ∉ Finset.range (2 ^ a * X) → (if syrVal x = a then termX x else 0) = 0 := by
        intro x hx
        rw [Finset.mem_range, not_lt] at hx
        split_ifs with hv
        · dsimp [termX]
          have h2a_ge : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
          have hnot_x : ¬ x < X := by nlinarith
          have hnot_syr : ¬ syr x < X := by
            have hsp := (syr_spec_40a x).1
            rw [hv] at hsp; nlinarith
          simp [hnot_x, hnot_syr]
        · rfl
      rw [tsum_eq_sum hsupp]
      let Sx := (Finset.range (2 ^ a * X)).filter (fun x => x % 2 = 1 ∧ syrVal x = a ∧ X ≤ x ∧ syr x < X)
      have hl : ∑ x ∈ Finset.range (2 ^ a * X), (if syrVal x = a then termX x else 0) =
          ∑ x ∈ Sx, (omegaPhase ℓ) ^ (n + 1) * ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) *
            (((syrDiff n x / (syr x : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (syr x : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hc : x % 2 = 1 ∧ syrVal x = a ∧ X ≤ x ∧ syr x < X
        · simp only [hc, and_self, ↓reduceIte]
          dsimp [termX]
          have hnot : ¬ x < X := by omega
          simp only [hc.1, hc.2.2.2, hnot, and_false, and_true, ↓reduceIte, sub_zero]
          have hatt := twisted_attenuation_factor_identity.1 ℓ hc.1
          have hrat := rDisc_ratio_eq hc.1 rfl
          unfold syrRecipDiff
          simp only [hc.1, ↓reduceIte]
          have hpow_rw : (omegaPhase ℓ) ^ (n + 1) = (omegaPhase ℓ) ^ n * omegaPhase ℓ := pow_succ _ _
          rw [hpow_rw]
          have hr_eq : (rDisc x : ℂ) * ((syrDiff n x / (x : ℝ) : ℝ) : ℂ) =
              ((3 / (2 : ℝ) ^ a : ℝ) : ℂ) * ((syrDiff n x / (syr x : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            rw [hc.2.1] at hrat
            calc rDisc x * (syrDiff n x / (x : ℝ))
                = syrDiff n x * (rDisc x * (1 / (x : ℝ))) := by ring
              _ = syrDiff n x * ((3 / (2 : ℝ) ^ a) * (1 / (syr x : ℝ))) := by rw [hrat]
              _ = (3 / (2 : ℝ) ^ a) * (syrDiff n x / (syr x : ℝ)) := by ring
          have hatt' : omegaPhase ℓ * ((rDisc x : ℂ) * dyadicPhase ℓ (syr x : ℝ)) =
              dyadicPhase ℓ (x : ℝ) * (1 - twistedLoss ℓ x) := hatt
          linear_combination -((omegaPhase ℓ) ^ n * ((syrDiff n x / (x : ℝ) : ℝ) : ℂ)) * hatt'
            + ((omegaPhase ℓ) ^ n * omegaPhase ℓ * dyadicPhase ℓ (syr x : ℝ)) * hr_eq
        · simp only [hc, ↓reduceIte]
          split_ifs with hv
          · dsimp [termX]
            by_cases hxo : x % 2 = 1
            · by_cases hxlt : x < X
              · have hsp := (syr_spec_40a x).1; rw [hv] at hsp
                have h4 : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
                have hsyr_lt : syr x < X := by nlinarith
                simp [hxo, hxlt, hsyr_lt]
              · have hnot_syr : ¬ syr x < X := fun h => hc ⟨hxo, hv, by omega, h⟩
                simp [hxo, hxlt, hnot_syr]
            · simp [hxo]
          · rfl
      rw [hl, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => syr x) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        have hsp := (syr_spec_40a x).1; rw [h1.2.1] at hsp
        have hge : (3 * X + 2 ^ a) / 2 ^ a ≤ syr x := by
          have h2a_pos : 0 < 2 ^ a := by positivity
          exact (Nat.div_le_iff_le_mul_add_pred h2a_pos).mpr (by have := h1.2.2.1; omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, h1.2.2.2⟩, (syr_spec_40a x).2,
          by show (2 ^ a * syr x) % 3 = 1; omega⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        have hsp1 := (syr_spec_40a x₁).1; rw [h1.2.1] at hsp1
        have hsp2 := (syr_spec_40a x₂).1; rw [h2.2.1] at hsp2
        rw [heq] at hsp1
        omega
      · intro y hy
        have h1 := Finset.mem_filter.mp hy
        have hyi := Finset.mem_Ico.mp h1.1
        have hpre := syrVal_of_preimage_40a h1.2.1 ha_pos h1.2.2
        have h2a_pos : 0 < 2 ^ a := by positivity
        have hy_lb : 3 * X + 1 ≤ 2 ^ a * y := by
          have hdiv := hyi.1
          have h1' : 3 * X + 2 ^ a < (y + 1) * 2 ^ a := by
            have := Nat.lt_mul_div_succ (3 * X + 2 ^ a) h2a_pos
            nlinarith
          nlinarith
        have hx_ge : X ≤ (2 ^ a * y - 1) / 3 := by omega
        have hx_lt : (2 ^ a * y - 1) / 3 < 2 ^ a * X := by
          have : 2 ^ a * y ≤ 2 ^ a * X := Nat.mul_le_mul_left _ hyi.2.le
          omega
        exact ⟨(2 ^ a * y - 1) / 3,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hpre.2.2, hpre.1, hx_ge, hpre.2.1.symm ▸ hyi.2⟩,
          hpre.2.1⟩
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        have hsp := (syr_spec_40a x).1; rw [h1.2.1] at hsp
        have hpre : (2 ^ a * syr x - 1) / 3 = x := by omega
        rw [hpre]
  -- Step 2: Uniform-in-`X` summable dominating bound `‖valSlice k X‖ ≤ bound k`
  let bound : ℕ → ℝ := fun k =>
    (3 / (2 : ℝ) ^ (k + 1)) * (3 * (2 : ℝ) ^ n) * (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2)
  have hbound_sum : Summable bound := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
      exact hg.congr fun k => by rw [pow_succ', one_div_pow]; ring
    have h2 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) := by
      have hdom : Summable (fun k : ℕ => 2 * (3 / 4 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left 2
      refine hdom.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
      have h32 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h1' : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          push_cast at ih ⊢; rw [pow_succ]; linarith
      calc ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
          ≤ (2 * (3 / 2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k) := by
            rw [pow_succ']; exact div_le_div_of_nonneg_right h32 (by positivity)
        _ = (3 / 4 : ℝ) ^ k := by
            rw [mul_div_mul_left _ _ two_ne_zero, ← div_pow]; norm_num
        _ ≤ 2 * (3 / 4 : ℝ) ^ k := by linarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k by positivity]
    have hcomb := (h1.add (h2.mul_right (Real.log 2))).mul_left (3 * (3 * (2 : ℝ) ^ n))
    refine hcomb.congr fun k => ?_; dsimp [bound]; ring
  have hval_le : ∀ X : ℕ, 1 ≤ X → ∀ k : ℕ, ‖valSlice k X‖ ≤ bound k := by
    intro X hX k
    dsimp [valSlice, bound]
    rw [norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, norm_neg]
      calc ‖∑ y ∈ Finset.Ico X ((3 * X + 1) / 2),
              if y % 2 = 1 ∧ (2 ^ (0 + 1) * y) % 3 = 1 then
                ((syrDiff n ((2 ^ (0 + 1) * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
              else 0‖
          ≤ ∑ y ∈ Finset.Ico X ((3 * X + 1) / 2), (3 * (2 : ℝ) ^ n) * (1 / (y : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            split_ifs
            · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_div, abs_of_nonneg (a := (y : ℝ)) (Nat.cast_nonneg y), div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right (abs_syrDiff_le_40a n _) (by positivity)
            · rw [norm_zero]; positivity
        _ = (3 * (2 : ℝ) ^ n) * ∑ y ∈ Finset.Ico X ((3 * X + 1) / 2), (1 : ℝ) / (y : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * (2 : ℝ) ^ n) * (1 + ((0 + 1 : ℕ) : ℝ) * Real.log 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle_R : X ≤ (3 * X + 1) / 2 := by omega
            refine (sum_inv_Ico_le_one_add_log_40a hX hle_R).trans ?_
            have hratio : (((3 * X + 1) / 2 : ℕ) : ℝ) / (X : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by exact_mod_cast hX)]
              have : (3 * X + 1) / 2 ≤ 2 * X := by omega
              exact_mod_cast this
            have hlog_le : Real.log ((((3 * X + 1) / 2 : ℕ) : ℝ) / (X : ℝ)) ≤ Real.log 2 :=
              Real.log_le_log (div_pos (by exact_mod_cast (lt_of_lt_of_le hX hle_R)) (by exact_mod_cast hX)) hratio
            push_cast; linarith
    · simp only [hk0, ↓reduceIte]
      set L := (3 * X + 2 ^ (k + 1)) / 2 ^ (k + 1)
      have hL_pos : 1 ≤ L := by
        dsimp [L]; exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      calc ‖∑ y ∈ Finset.Ico L X,
              if y % 2 = 1 ∧ (2 ^ (k + 1) * y) % 3 = 1 then
                ((syrDiff n ((2 ^ (k + 1) * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
              else 0‖
          ≤ ∑ y ∈ Finset.Ico L X, (3 * (2 : ℝ) ^ n) * (1 / (y : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            split_ifs
            · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_div, abs_of_nonneg (a := (y : ℝ)) (Nat.cast_nonneg y), div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right (abs_syrDiff_le_40a n _) (by positivity)
            · rw [norm_zero]; positivity
        _ = (3 * (2 : ℝ) ^ n) * ∑ y ∈ Finset.Ico L X, (1 : ℝ) / (y : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * (2 : ℝ) ^ n) * (1 + ((k + 1 : ℕ) : ℝ) * Real.log 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hLX : L ≤ X
            · refine (sum_inv_Ico_le_one_add_log_40a hL_pos hLX).trans ?_
              have hratio : (X : ℝ) / (L : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
                rw [div_le_iff₀ (by exact_mod_cast hL_pos)]
                have h2a_pos : 0 < 2 ^ (k + 1) := by positivity
                have hmul : 3 * X < (L + 1) * 2 ^ (k + 1) := by
                  have := Nat.lt_mul_div_succ (3 * X + 2 ^ (k + 1)) h2a_pos
                  dsimp [L]; nlinarith
                have hX_le : X ≤ 2 ^ (k + 1) * L := by
                  have h1 : 3 * X + 2 ^ (k + 1) ≤ (L + 1) * 2 ^ (k + 1) := by
                    have := Nat.lt_mul_div_succ (3 * X + 2 ^ (k + 1)) h2a_pos
                    dsimp [L]; nlinarith
                  nlinarith
                exact_mod_cast hX_le
              have hlog_le : Real.log ((X : ℝ) / (L : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
                rw [← Real.log_pow]
                exact Real.log_le_log (div_pos (by exact_mod_cast hX) (by exact_mod_cast hL_pos)) hratio
              linarith
            · have hemp : Finset.Ico L X = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hLX)
              rw [hemp, Finset.sum_empty]
              have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              positivity
  -- Step 3: For each fixed `k : ℕ`, `valSlice k X → 0` as `X → ∞` by period-`6 * 3^(n+1)` blocking!
  have hslice_zero : ∀ k : ℕ, Tendsto (valSlice k) atTop (nhds 0) := by
    intro k
    set a := k + 1
    have ha_pos : 1 ≤ a := by omega
    let Q := 6 * 3 ^ (n + 1)
    have hQ_pos : 0 < Q := by dsimp [Q]; positivity
    -- General period-blocking bound on ANY interval `[L, R)` with `1 ≤ L ≤ R`
    have hinterval_bound : ∀ L R : ℕ, 1 ≤ L → L ≤ R →
        ‖∑ y ∈ Finset.Ico L R,
          if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then
            ((syrDiff n ((2 ^ a * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
          else 0‖ ≤
        ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) * ((R : ℝ) / (L : ℝ)) +
          (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / (L : ℝ) := by
      intro L R hL hLR
      set m := (R - L) / Q
      have hmQ_le : L + m * Q ≤ R := by
        have := Nat.div_mul_le_self (R - L) Q; dsimp [m]; omega
      have hrem_lt : R - (L + m * Q) < Q := by
        have hlt := Nat.lt_mul_div_succ (R - L) hQ_pos
        rw [mul_comm Q, add_mul, one_mul] at hlt
        dsimp [m] at hmQ_le ⊢
        omega
      -- Split `[L, R)` into `m` complete periods of length `Q` plus a tail of length `< Q`
      let f : ℕ → ℂ := fun y =>
        if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then
          ((syrDiff n ((2 ^ a * y - 1) / 3) / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ)
        else 0
      have hsplit_LR : ∑ y ∈ Finset.Ico L R, f y =
          (∑ j ∈ Finset.range m, ∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y) +
            ∑ y ∈ Finset.Ico (L + m * Q) R, f y := by
        have hblocks : ∀ t : ℕ, ∑ j ∈ Finset.range t, ∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y =
            ∑ y ∈ Finset.Ico L (L + t * Q), f y := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [Finset.sum_range_succ, ih,
              Finset.sum_Ico_consecutive f (Nat.le_add_right L (t * Q)) (by omega)]
            congr 1; ring
        rw [hblocks m, Finset.sum_Ico_consecutive f (Nat.le_add_right L (m * Q)) hmQ_le]
      rw [hsplit_LR]
      -- Bound each complete period `[u₀, u₀ + Q)` using `sum_preimage_period_zero_40a`
      have hblock_le : ∀ j ∈ Finset.range m,
          ‖∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y‖ ≤
            (1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2 := by
        intro j _
        set u₀ := L + j * Q
        have hu₀_pos : 0 < u₀ := by dsimp [u₀]; omega
        have hu₀_ge : (L : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast (Nat.le_add_right L (j * Q))
        have hzero_c : ∑ y ∈ Finset.Ico u₀ (u₀ + Q),
            (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) *
              (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) = 0 := by
          rw [← Finset.sum_mul]
          have hreal := sum_preimage_period_zero_40a n a u₀ ha_pos
          have hc : ∑ y ∈ Finset.Ico u₀ (u₀ + Q),
              (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) = 0 := by
            have hrew : ∀ y, (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) =
                ((if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then syrDiff n ((2 ^ a * y - 1) / 3) else 0 : ℝ) : ℂ) :=
              fun y => by split_ifs <;> [rfl; exact Complex.ofReal_zero.symm]
            simp_rw [hrew]
            rw [← Complex.ofReal_sum]
            change ((∑ y ∈ Finset.Ico u₀ (u₀ + 6 * 3 ^ (n + 1)),
              if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then syrDiff n ((2 ^ a * y - 1) / 3) else 0 : ℝ) : ℂ) = 0
            rw [hreal, Complex.ofReal_zero]
          rw [hc, zero_mul]
        have hrew : ∑ y ∈ Finset.Ico u₀ (u₀ + Q), f y =
            ∑ y ∈ Finset.Ico u₀ (u₀ + Q),
              (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) *
                (((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
                  ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ)) := by
          have hs : (∑ y ∈ Finset.Ico u₀ (u₀ + Q), f y) - 0 =
              ∑ y ∈ Finset.Ico u₀ (u₀ + Q), (f y -
                (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) *
                  (((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ))) := by
            conv_lhs => rw [← hzero_c]
            rw [Finset.sum_sub_distrib]
          rw [← sub_zero (∑ y ∈ Finset.Ico u₀ (u₀ + Q), f y), hs]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [f]; split_ifs <;> push_cast <;> ring
        rw [hrew]
        calc ‖∑ y ∈ Finset.Ico u₀ (u₀ + Q),
                (if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0) *
                  (((1 / (y : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (y : ℝ) -
                    ((1 / (u₀ : ℝ) : ℝ) : ℂ) * dyadicPhase ℓ (u₀ : ℝ))‖
            ≤ ∑ y ∈ Finset.Ico u₀ (u₀ + Q),
                (3 * (2 : ℝ) ^ n) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) / (u₀ : ℝ) ^ 2) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
              have hyi := Finset.mem_Ico.mp hy
              rw [norm_mul]
              have h1 : ‖if y % 2 = 1 ∧ (2 ^ a * y) % 3 = 1 then (syrDiff n ((2 ^ a * y - 1) / 3) : ℂ) else 0‖ ≤
                  3 * (2 : ℝ) ^ n := by
                split_ifs
                · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_syrDiff_le_40a n _
                · rw [norm_zero]; positivity
              exact mul_le_mul h1 (norm_recip_phase_sub_le_40a ℓ hu₀_pos hyi.1 hyi.2) (norm_nonneg _) (by positivity)
          _ = (Q : ℝ) * ((3 * (2 : ℝ) ^ n) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) / (u₀ : ℝ) ^ 2)) := by
              rw [Finset.sum_const, Nat.card_Ico, show u₀ + Q - u₀ = Q by omega, nsmul_eq_mul]
          _ = (1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (u₀ : ℝ) ^ 2 := by ring
          _ ≤ (1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ (by positivity) hu₀_ge 2)
      -- Bound the tail `[L + m*Q, R)`
      have htail_le : ‖∑ y ∈ Finset.Ico (L + m * Q) R, f y‖ ≤ (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) := by
        calc ‖∑ y ∈ Finset.Ico (L + m * Q) R, f y‖
            ≤ ∑ y ∈ Finset.Ico (L + m * Q) R, (3 * (2 : ℝ) ^ n) / (L : ℝ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
              have hy_ge : L ≤ y := le_trans (Nat.le_add_right L (m * Q)) (Finset.mem_Ico.mp hy).1
              dsimp [f]
              split_ifs
              · rw [norm_mul, dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_div, abs_of_nonneg (a := (y : ℝ)) (Nat.cast_nonneg y)]
                exact div_le_div₀ (by positivity) (abs_syrDiff_le_40a n _) (by exact_mod_cast hL) (by exact_mod_cast hy_ge)
              · rw [norm_zero]; positivity
          _ = ((R - (L + m * Q) : ℕ) : ℝ) * ((3 * (2 : ℝ) ^ n) / (L : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (Q : ℝ) * ((3 * (2 : ℝ) ^ n) / (L : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_lt.le) (by positivity)
          _ = (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) := by ring
      have hm_le : (m : ℝ) * (Q : ℝ) ≤ (R : ℝ) := by
        have : m * Q ≤ R := by linarith
        exact_mod_cast this
      calc ‖(∑ j ∈ Finset.range m, ∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y) +
              ∑ y ∈ Finset.Ico (L + m * Q) R, f y‖
          ≤ (∑ j ∈ Finset.range m, ‖∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y‖) +
              ‖∑ y ∈ Finset.Ico (L + m * Q) R, f y‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
        _ ≤ (m : ℝ) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2) +
              (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) := by
            refine add_le_add ?_ htail_le
            calc ∑ j ∈ Finset.range m, ‖∑ y ∈ Finset.Ico (L + j * Q) (L + j * Q + Q), f y‖
                ≤ ∑ _j ∈ Finset.range m, (1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2 :=
                  Finset.sum_le_sum hblock_le
              _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) * ((R : ℝ) / (L : ℝ)) +
              (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / (L : ℝ) := by
            have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
            have h1 : (m : ℝ) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) ^ 2 * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2) =
                ((m : ℝ) * (Q : ℝ)) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2) := by ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_right hm_le
              (show 0 ≤ (1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2 by positivity)
            have h3 : (R : ℝ) * ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) ^ 2) +
                (Q : ℝ) * (3 * (2 : ℝ) ^ n) / (L : ℝ) =
                ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) * ((R : ℝ) / (L : ℝ)) +
                  (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / (L : ℝ) := by
              field_simp [hL_pos_r.ne']
            linarith
    -- Apply `hinterval_bound` to `k = 0` (`[X, (3X+1)/2)`) and `k ≥ 1` (`[(3X+2^a)/2^a, X)`)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hk0 : k = 0
    · let C0 : ℝ := (3 / (2 : ℝ) ^ a) *
          ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) * 2 + (Q : ℝ) * (3 * (2 : ℝ) ^ n))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨1, fun X hX => ?_⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun X : ℕ => C0 / (X : ℝ)) atTop (nhds 0))
      dsimp [valSlice]
      split_ifs
      simp only [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_neg]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 / (2 : ℝ) ^ a by positivity)]
      have hle_R : X ≤ (3 * X + 1) / 2 := by omega
      have hratio : (((3 * X + 1) / 2 : ℕ) : ℝ) / (X : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by exact_mod_cast hX)]
        exact_mod_cast (show (3 * X + 1) / 2 ≤ 2 * X by omega)
      calc (3 / (2 : ℝ) ^ a) * ‖∑ y ∈ Finset.Ico X ((3 * X + 1) / 2), _‖
          ≤ (3 / (2 : ℝ) ^ a) * (((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) *
              ((((3 * X + 1) / 2 : ℕ) : ℝ) / (X : ℝ)) + (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinterval_bound X ((3 * X + 1) / 2) hX hle_R) (by positivity)
        _ ≤ C0 / (X : ℝ) := by
            dsimp [C0]; rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) le_rfl
    · let Ck : ℝ := (3 / (2 : ℝ) ^ a) * (2 : ℝ) ^ a *
          ((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) * (2 : ℝ) ^ a + (Q : ℝ) * (3 * (2 : ℝ) ^ n))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨2 ^ a, fun X hX => ?_⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun X : ℕ => Ck / (X : ℝ)) atTop (nhds 0))
      dsimp [valSlice]
      split_ifs
      simp only [norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 / (2 : ℝ) ^ a by positivity)]
      set L := (3 * X + 2 ^ a) / 2 ^ a
      have ha2 : 2 ≤ a := by omega
      have h4 : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha2)
      have h2a_pos : 0 < 2 ^ a := by positivity
      have hL_pos : 1 ≤ L := by dsimp [L]; exact (Nat.le_div_iff_mul_le h2a_pos).mpr (by omega)
      have hLX : L ≤ X := by
        dsimp [L]; exact Nat.div_le_of_le_mul (by nlinarith)
      have hL_lb : (X : ℝ) / (2 : ℝ) ^ a ≤ (L : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : X ≤ L * 2 ^ a := by
          have := Nat.lt_mul_div_succ (3 * X + 2 ^ a) h2a_pos
          dsimp [L]; nlinarith
        exact_mod_cast this
      have hratio : (X : ℝ) / (L : ℝ) ≤ (2 : ℝ) ^ a := by
        rw [div_le_iff₀ (by exact_mod_cast hL_pos)]
        have := (div_le_iff₀ (by positivity)).mp hL_lb; linarith
      calc (3 / (2 : ℝ) ^ a) * ‖∑ y ∈ Finset.Ico L X, _‖
          ≤ (3 / (2 : ℝ) ^ a) * (((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) *
              ((X : ℝ) / (L : ℝ)) + (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinterval_bound L X hL_pos hLX) (by positivity)
        _ ≤ (3 / (2 : ℝ) ^ a) * (((1 + |dyadicFreq ℓ|) * (Q : ℝ) * (3 * (2 : ℝ) ^ n) *
              (2 : ℝ) ^ a + (Q : ℝ) * (3 * (2 : ℝ) ^ n)) / ((X : ℝ) / (2 : ℝ) ^ a)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div₀ (by positivity)
              (add_le_add (mul_le_mul_of_nonneg_left hratio (by positivity)) le_rfl)
              (div_pos (by exact_mod_cast (lt_of_lt_of_le h2a_pos hX)) (by positivity)) hL_lb
        _ = Ck / (X : ℝ) := by
            dsimp [Ck]; field_simp [show (2 : ℝ) ^ a ≠ 0 by positivity,
              show (X : ℝ) ≠ 0 by exact_mod_cast (lt_of_lt_of_le h2a_pos hX).ne']
  -- Step 4: Dominated convergence over `k : ℕ` yields `∑'_k valSlice k X → 0` as `X → ∞`!
  have hdc : Tendsto (fun X : ℕ => ∑' k : ℕ, valSlice k X) atTop (nhds (∑' _k : ℕ, (0 : ℂ))) :=
    tendsto_tsum_of_dominated_convergence hbound_sum hslice_zero
      (eventually_atTop.mpr ⟨1, fun X hX k => hval_le X hX k⟩)
  rw [tsum_zero] at hdc
  refine hdc.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact (hdecomp X hX).symm

/-- Twisted harmonic defect sum over the twisted stationary trace `H_ℓ(x)`:
`∑'_{x odd} (H_ℓ(x) / x) * x^{i τ_ℓ} * twistedLoss ℓ x`. -/
noncomputable def twistedHarmonicDefectLim (ℓ : ℤ) : ℂ :=
  ∑' x : ℕ,
    if x % 2 = 1 then
      (twistedTrace ℓ x / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
    else 0

/-- Exact complex cutoff constant `C_3(ℓ)` at dyadic resonance frequency `τ_ℓ`:
`C_3(ℓ) := I_0(ℓ) + ∑'_{x odd} (1 / x) * x^{i τ_ℓ} * twistedLoss ℓ x`.
At `ℓ = 0`, `C_3(0) = (1 / 2) * log(4 / 3)` identically! -/
noncomputable def twistedCutoffConst (ℓ : ℤ) : ℂ :=
  fullDyadicMellin 0 ℓ +
    ∑' x : ℕ,
      if x % 2 = 1 then
        (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
      else 0

/-- Total twisted harmonic defect sum over `H_ℓ(x) + 1`:
`∑'_{x odd} ((H_ℓ(x) + 1) / x) * x^{i τ_ℓ} * twistedLoss ℓ x`.
At `ℓ = 0`, `H_0(x) + 1 = h(x)`, so this reduces identically to `harmonicDefectLim`! -/
noncomputable def twistedTotalDefectLim (ℓ : ℤ) : ℂ :=
  ∑' x : ℕ,
    if x % 2 = 1 then
      ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x
    else 0

private theorem twistedHarmonicDefectLim_abs_and_fubini_40a (ℓ : ℤ) :
    Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then (twistedTrace ℓ x / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
    Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
    Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
    (∑' n : ℕ, ∑' x : ℕ, twistedLossTerm ℓ n x) = twistedHarmonicDefectLim ℓ := by
  have hprod_abs := twistedLossTerm_prod_summable ℓ
  have hprod_sum : Summable (fun p : ℕ × ℕ => twistedLossTerm ℓ p.1 p.2) := Summable.of_norm hprod_abs
  have hswap_abs : Summable (fun p : ℕ × ℕ => ‖twistedLossTerm ℓ p.2 p.1‖) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => ‖twistedLossTerm ℓ p.1 p.2‖)).mpr hprod_abs
  have hrow : ∀ n : ℕ, Summable (fun x : ℕ => twistedLossTerm ℓ n x) := fun n =>
    Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_abs |>.1 n)
  have hcol : ∀ x : ℕ, Summable (fun n : ℕ => twistedLossTerm ℓ n x) := fun x =>
    Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap_abs |>.1 x)
  have habs_col : Summable (fun x : ℕ => ∑' n : ℕ, ‖twistedLossTerm ℓ n x‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap_abs |>.2
  have hsum_H : Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then (twistedTrace ℓ x / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) := by
    refine habs_col.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, dyadicPhase_norm, mul_one]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      calc (‖twistedTrace ℓ x‖ / (x : ℝ)) * ‖twistedLoss ℓ x‖
          ≤ ((∑' n : ℕ, |syrDensity (n + 1) x - syrDensity n x|) / (x : ℝ)) * ‖twistedLoss ℓ x‖ :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (twistedTrace_summable ℓ hx).2.2 hx_pos.le) (norm_nonneg _)
        _ = ∑' n : ℕ, (|syrDensity (n + 1) x - syrDensity n x| / (x : ℝ)) * ‖twistedLoss ℓ x‖ := by
            rw [div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
            refine tsum_congr fun n => by ring
        _ = ∑' n : ℕ, ‖twistedLossTerm ℓ n x‖ := by
            refine tsum_congr fun n => ?_
            unfold twistedLossTerm syrRecipDiff syrDiff
            simp only [hx, ↓reduceIte]
            rw [norm_mul, norm_mul, norm_mul, norm_pow, omegaPhase_norm, one_pow, one_mul,
              dyadicPhase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx_pos]
    · simp only [hx, ↓reduceIte, norm_zero]
      exact tsum_nonneg fun _ => norm_nonneg _
  have hsum_1 : Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) := by
    let C : ℝ := (1 + |dyadicFreq ℓ|) / 3
    have hinv2 : Summable (fun x : ℕ => C * (1 / ((x : ℝ) ^ 2))) := by
      have hs : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := inv_sq_sum_le_two_40a.1
      have h0 : Summable (fun x : ℕ => (1 : ℝ) / ((x : ℝ) ^ 2)) :=
        (summable_nat_add_iff 1).mp (by simpa using hs)
      exact h0.mul_left C
    refine hinv2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, dyadicPhase_norm, mul_one]
      have hx1 : 1 ≤ x := by omega
      have hbd := twisted_attenuation_factor_identity.2.1 ℓ hx1
      calc (1 / (x : ℝ)) * ‖twistedLoss ℓ x‖
          ≤ (1 / (x : ℝ)) * ((1 + |dyadicFreq ℓ|) / (3 * (x : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = C * (1 / (x : ℝ) ^ 2) := by dsimp [C]; rw [sq]; ring
    · simp only [hx, ↓reduceIte, norm_zero]; dsimp [C]; positivity
  have hsum_tot : Summable (fun x : ℕ =>
      ‖if x % 2 = 1 then ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) := by
    refine (hsum_H.add hsum_1).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte]
      have hsp : ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x =
          (twistedTrace ℓ x / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x +
          (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x := by ring
      rw [hsp]; exact norm_add_le _ _
    · simp [hx]
  have hfub : (∑' n : ℕ, ∑' x : ℕ, twistedLossTerm ℓ n x) = twistedHarmonicDefectLim ℓ := by
    rw [← Summable.tsum_comm' (f := fun n x => twistedLossTerm ℓ n x) hprod_sum hrow hcol]
    unfold twistedHarmonicDefectLim
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, twistedTrace]
      rw [div_eq_mul_inv, mul_assoc, mul_assoc, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      unfold twistedLossTerm syrRecipDiff syrDiff
      simp only [hx, ↓reduceIte]
      push_cast; ring
    · simp only [hx, ↓reduceIte]
      have h0 : (fun n : ℕ => twistedLossTerm ℓ n x) = fun _ => 0 := by
        funext n; unfold twistedLossTerm syrRecipDiff; simp [hx]
      rw [h0, tsum_zero]
  exact ⟨hsum_H, hsum_1, hsum_tot, hfub⟩

private theorem twisted_conservation_eq_40a (ℓ : ℤ) :
    atomicFourierCoeff ℓ = fullDyadicMellin 0 ℓ - twistedHarmonicDefectLim ℓ ∧
    twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ := by
  have hp1 := twistedHarmonicDefectLim_abs_and_fubini_40a ℓ
  have htel : ∀ N : ℕ, fullDyadicMellin N ℓ =
      fullDyadicMellin 0 ℓ - ∑ n ∈ Finset.range N, ∑' x : ℕ, twistedLossTerm ℓ n x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := fullDyadicMellin_step_eq N ℓ
      linear_combination ih + hstep
  have houter_sum : Summable (fun n : ℕ => ∑' x : ℕ, twistedLossTerm ℓ n x) := by
    have hprod_abs := twistedLossTerm_prod_summable ℓ
    have hcol_norm : Summable (fun n : ℕ => ∑' x : ℕ, ‖twistedLossTerm ℓ n x‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_abs |>.2
    refine Summable.of_norm (hcol_norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    have hrow_abs : Summable (fun x : ℕ => ‖twistedLossTerm ℓ n x‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_abs |>.1 n
    exact norm_tsum_le_tsum_norm hrow_abs
  have hlim_rhs : Tendsto (fun N : ℕ => fullDyadicMellin N ℓ) atTop
      (nhds (fullDyadicMellin 0 ℓ - twistedHarmonicDefectLim ℓ)) := by
    have h1 := tendsto_const_nhds (x := fullDyadicMellin 0 ℓ) |>.sub houter_sum.hasSum.tendsto_sum_nat
    rw [hp1.2.2.2] at h1
    exact h1.congr fun N => (htel N).symm
  have hcons1 : atomicFourierCoeff ℓ = fullDyadicMellin 0 ℓ - twistedHarmonicDefectLim ℓ :=
    tendsto_nhds_unique (fullDyadicMellin_tendsto_atomicFourierCoeff ℓ) hlim_rhs
  have hadd_tot : twistedTotalDefectLim ℓ =
      twistedHarmonicDefectLim ℓ +
        ∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0 := by
    unfold twistedTotalDefectLim twistedHarmonicDefectLim
    rw [← Summable.tsum_add (Summable.of_norm hp1.1) (Summable.of_norm hp1.2.1)]
    refine tsum_congr fun x => ?_
    split_ifs <;> ring
  have hcons2 : twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ := by
    unfold twistedCutoffConst
    rw [hadd_tot, hcons1]; ring
  exact ⟨hcons1, hcons2⟩

private theorem twisted_conservation_zero_40a :
    twistedCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
    twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ) ∧
    atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ) := by
  have hC0 : twistedCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) := by
    unfold twistedCutoffConst
    rw [fullDyadicMellin_zero_zero]
    have hD0 : (∑' x : ℕ, if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase 0 (x : ℝ) * twistedLoss 0 x else 0) =
        (harmonicDefectSum 0 : ℂ) := by
      rw [harmonicDefectSum_eq 0, Complex.ofReal_tsum]
      refine tsum_congr fun x => ?_
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte, dyadicPhase_zero, mul_one, twisted_attenuation_factor_identity.2.2.2.1 x,
          syrDensity_zero]
        have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
        have h3x_ne : 3 * (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 3 * x + 1 ≠ 0 by omega)
        push_cast; field_simp [hx_ne, h3x_ne]
      · simp [hx]
    rw [hD0, ← Complex.ofReal_add]
    congr 1; unfold gammaDefect; ring
  have hDlim : twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ) := by
    unfold twistedTotalDefectLim
    rw [harmonicDefectLim_eq, Complex.ofReal_tsum]
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, dyadicPhase_zero, mul_one, twisted_attenuation_factor_identity.2.2.2.1 x,
        twistedTrace_zero_eq hx]
      have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
      have h3x_ne : 3 * (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 3 * x + 1 ≠ 0 by omega)
      push_cast; field_simp [hx_ne, h3x_ne]; ring
    · simp [hx]
  exact ⟨hC0, hDlim, dyadic_mellin_tendsto_atomic_fourier.2⟩

private theorem twisted_conservation_conj_40a (ℓ : ℤ) :
    twistedCutoffConst (-ℓ) = starRingEnd ℂ (twistedCutoffConst ℓ) ∧
    twistedTotalDefectLim (-ℓ) = starRingEnd ℂ (twistedTotalDefectLim ℓ) ∧
    atomicFourierCoeff (-ℓ) = starRingEnd ℂ (atomicFourierCoeff ℓ) := by
  have hC_conj : twistedCutoffConst (-ℓ) = starRingEnd ℂ (twistedCutoffConst ℓ) := by
    unfold twistedCutoffConst
    rw [map_add, fullDyadicMellin_neg 0 ℓ, Complex.conj_tsum]
    refine congrArg (starRingEnd ℂ (fullDyadicMellin 0 ℓ) + ·) (tsum_congr fun x => ?_)
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, map_mul, map_div₀, map_one, Complex.conj_natCast,
        dyadicPhase_neg, twisted_attenuation_factor_identity.2.2.2.2]
    · simp [hx]
  have hD_conj : twistedTotalDefectLim (-ℓ) = starRingEnd ℂ (twistedTotalDefectLim ℓ) := by
    unfold twistedTotalDefectLim
    rw [Complex.conj_tsum]
    refine tsum_congr fun x => ?_
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, map_mul, map_div₀, map_add, map_one, Complex.conj_natCast,
        twistedTrace_neg_eq_conj, dyadicPhase_neg, twisted_attenuation_factor_identity.2.2.2.2]
    · simp [hx]
  have hmu_conj : atomicFourierCoeff (-ℓ) = starRingEnd ℂ (atomicFourierCoeff ℓ) := by
    have h1 := (twisted_conservation_eq_40a (-ℓ)).2
    have h2 := congrArg (starRingEnd ℂ) (twisted_conservation_eq_40a ℓ).2
    rw [map_add, ← hC_conj, ← hD_conj] at h2
    linear_combination -h1 + h2
  exact ⟨hC_conj, hD_conj, hmu_conj⟩

/-- **Pillar 2.3b — Exact Complex-Frequency Conservation Law (`twisted_mellin_telescoping_and_conservation_law`):**
For every `ℓ : ℤ`:
1. Both `twistedHarmonicDefectLim ℓ` and `twistedTotalDefectLim ℓ` (and the `1/x` series in `C_3(ℓ)`)
   converge absolutely, and Fubini identifies `∑'_n ∑'_x twistedLossTerm ℓ n x = twistedHarmonicDefectLim ℓ`.
2. Exact complex-frequency conservation law (both trace and shifted forms):
   `atomicFourierCoeff ℓ = fullDyadicMellin 0 ℓ - twistedHarmonicDefectLim ℓ`
   and `twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ`.
3. Exact reduction at `ℓ = 0` to Wave 35A's `global_harmonic_conservation`:
   `twistedCutoffConst 0 = ((1 / 2 : ℝ) * Real.log (4 / 3) : ℂ)`,
   `twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ)`,
   `atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ)`.
4. Hermitian conjugation symmetry of `C_3(ℓ)`, `twistedTotalDefectLim ℓ`, and `atomicFourierCoeff ℓ`. -/
theorem twisted_mellin_telescoping_and_conservation_law :
    (∀ ℓ : ℤ,
      Summable (fun x : ℕ =>
        ‖if x % 2 = 1 then (twistedTrace ℓ x / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
      Summable (fun x : ℕ =>
        ‖if x % 2 = 1 then (1 / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
      Summable (fun x : ℕ =>
        ‖if x % 2 = 1 then ((twistedTrace ℓ x + 1) / (x : ℂ)) * dyadicPhase ℓ (x : ℝ) * twistedLoss ℓ x else 0‖) ∧
      (∑' n : ℕ, ∑' x : ℕ, twistedLossTerm ℓ n x) = twistedHarmonicDefectLim ℓ) ∧
    (∀ ℓ : ℤ,
      atomicFourierCoeff ℓ = fullDyadicMellin 0 ℓ - twistedHarmonicDefectLim ℓ ∧
      twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ) ∧
    (twistedCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
     twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ) ∧
     atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ)) ∧
    (∀ ℓ : ℤ,
      twistedCutoffConst (-ℓ) = starRingEnd ℂ (twistedCutoffConst ℓ) ∧
      twistedTotalDefectLim (-ℓ) = starRingEnd ℂ (twistedTotalDefectLim ℓ) ∧
      atomicFourierCoeff (-ℓ) = starRingEnd ℂ (atomicFourierCoeff ℓ)) :=
  ⟨twistedHarmonicDefectLim_abs_and_fubini_40a,
   twisted_conservation_eq_40a,
   twisted_conservation_zero_40a,
   twisted_conservation_conj_40a⟩

end Pillar2ComplexConservationLaw

/-! ## Section 3: Pillar 3 — Complete `ℓ`-Spectrum No-Divergence Equivalence & Parseval / Wiener Energy Bounds -/

section Pillar3MellinSpectrumEquivalence

/-- **Pillar 3.1 — Complete 4-Way `ℓ`-Spectrum No-Divergence Equivalence
(`all_orbits_bounded_iff_mellin_spectrum_vanishes`):**
Directly on frozen `Collatz.iter`, the following four statements are equivalent:
1. Every positive orbit of `Collatz.iter` is bounded.
2. Every dyadic Mellin atomic Fourier coefficient vanishes: `∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0`.
3. The zero-frequency coefficient vanishes: `atomicFourierCoeff 0 = 0`.
4. High-frequency decay holds: `‖atomicFourierCoeff ℓ‖ → 0` as `ℓ : ℕ → ∞`. -/
theorem all_orbits_bounded_iff_mellin_spectrum_vanishes :
    List.TFAE
      [ ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)),
        ∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0,
        atomicFourierCoeff 0 = 0,
        Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) ] := by
  have h12 : (∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n))) →
      ∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0 := by
    intro hbdd ℓ
    unfold atomicFourierCoeff
    have h0 : ∀ m : ℕ, (∑ z ∈ Finset.range (3 ^ (m + 1)),
        if z % 2 = 1 ∧ IsDivergentOrbit z then
          ((locSource m z * rDiscInf z : ℝ) : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * atomicPhaseMod1 m z)
        else 0) = 0 := by
      intro m
      refine Finset.sum_eq_zero fun z _ => ?_
      split_ifs with hz
      · exfalso
        obtain ⟨M, hM⟩ := hbdd z (by omega)
        obtain ⟨k, hk⟩ := hz.2 M
        exact not_lt_of_ge (hM ⟨k, rfl⟩) hk
      · rfl
    simp_rw [h0, tsum_zero]
  have h23 : (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0) → atomicFourierCoeff 0 = 0 := fun h => h 0
  have h31 : atomicFourierCoeff 0 = 0 →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) := by
    intro h0 n hn
    rw [dyadic_mellin_tendsto_atomic_fourier.2] at h0
    have hdiv0 : (∑' B : DivComp, divFlux B) = 0 := Complex.ofReal_eq_zero.mp h0
    by_contra hunb
    have hdiv_n : IsDivergentOrbit n := by
      intro B; by_contra hle; push Not at hle
      exact hunb ⟨B, by rintro _ ⟨k, rfl⟩; exact hle k⟩
    have hodd := divergent_syrIter_tendsto_atTop.2.2.1 n hn hdiv_n
    let B₀ : DivComp := Quotient.mk divCompSetoid ⟨n / 2 ^ twoVal n, hodd⟩
    have hle := divFlux_summable_and_tsum_eq.1.le_tsum B₀ fun B _ => (divFlux_pos B).le
    linarith [divFlux_pos B₀]
  have h24 : (∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0) →
      Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) := by
    intro h
    have hfn : (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) = fun _ => 0 := by
      funext ℓ; rw [h (ℓ : ℤ), norm_zero]
    rw [hfn]; exact tendsto_const_nhds
  have h41 : Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) →
      ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)) :=
    dyadic_mellin_high_freq_decay_implies_all_orbits_bounded
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_finish

/-- Public-reusable fiberwise atomic decomposition for `atomicMass` and `atomicFourierCoeff`
(packaging the summability, Fourier expansion, and total mass identity). -/
private theorem atomicMass_decomposition_40a :
    Summable (fun α : ℝ => |atomicMass α|) ∧
    (∀ ℓ : ℤ, atomicFourierCoeff ℓ =
      ∑' α : ℝ, (atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α)) ∧
    (∑' α : ℝ, atomicMass α) = ∑' B : DivComp, divFlux B := by
  let w : ℕ × ℕ → ℝ := fun p =>
    if p.2 < 3 ^ (p.1 + 1) ∧ p.2 % 2 = 1 ∧ IsDivergentOrbit p.2 then locSource p.1 p.2 * rDiscInf p.2 else 0
  let φ : ℕ × ℕ → ℝ := fun p => atomicPhaseMod1 p.1 p.2
  have hw_abs_row : ∀ m : ℕ, Summable (fun z : ℕ => |w (m, z)|) ∧
      (∑' z : ℕ, |w (m, z)|) ≤ sourceL1Norm m := by
    intro m
    have hfin : Summable (fun z : ℕ => |w (m, z)|) :=
      summable_of_ne_finset_zero (s := Finset.range (3 ^ (m + 1))) fun z hz => by
        have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
        simp [w, hge]
    refine ⟨hfin, ?_⟩
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
      simp [w, hge]]
    unfold sourceL1Norm
    refine Finset.sum_le_sum fun z hz => ?_
    dsimp [w]; simp only [Finset.mem_range.mp hz, true_and]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (rDiscInf_nonneg z)]
      exact mul_le_of_le_one_right (abs_nonneg _) (rDiscInf_le_one z)
    · rw [abs_zero]; exact abs_nonneg _
  have hw_abs_summ : Summable (fun p : ℕ × ℕ => |w p|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    exact ⟨fun m => (hw_abs_row m).1, source_l1_summable.of_nonneg_of_le
      (fun m => tsum_nonneg fun _ => abs_nonneg _) (fun m => (hw_abs_row m).2)⟩
  have hfib_abs : ∀ α : ℝ, Summable (fun p : ℕ × ℕ => if φ p = α then |w p| else 0) := fun α =>
    hw_abs_summ.of_nonneg_of_le (fun _ => by split_ifs <;> [exact abs_nonneg _; exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact abs_nonneg _])
  have hfib_sum : ∀ α : ℝ, Summable (fun p : ℕ × ℕ => if φ p = α then w p else 0) := fun α =>
    Summable.of_norm ((hfib_abs α).congr fun p => by rw [Real.norm_eq_abs]; split_ifs <;> simp)
  have hmass_prod : ∀ α : ℝ, atomicMass α = ∑' p : ℕ × ℕ, if φ p = α then w p else 0 := by
    intro α
    rw [(hfib_sum α).tsum_prod' (fun m => by
      refine summable_of_ne_finset_zero (s := Finset.range (3 ^ (m + 1))) fun z hz => ?_
      have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
      simp [w, hge])]
    unfold atomicMass
    refine tsum_congr fun m => ?_
    rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
      have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
      simp [w, hge]]
    refine Finset.sum_congr rfl fun z hz => ?_
    dsimp [w, φ]; simp only [Finset.mem_range.mp hz, true_and]
    by_cases h1 : z % 2 = 1 ∧ IsDivergentOrbit z <;> by_cases h2 : atomicPhaseMod1 m z = α <;> simp [h1, h2]
  have hmass_abs_le : ∀ α : ℝ, |atomicMass α| ≤ ∑' p : ℕ × ℕ, if φ p = α then |w p| else 0 := fun α => by
    rw [hmass_prod α]
    have hnorm := norm_tsum_le_tsum_norm (hfib_sum α).norm
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans_eq (tsum_congr fun p => by rw [Real.norm_eq_abs]; split_ifs <;> simp)
  have hmass_abs_summ : Summable (fun α : ℝ => |atomicMass α|) := by
    refine summable_of_sum_le (fun _ => abs_nonneg _) (c := ∑' p : ℕ × ℕ, |w p|) fun S => ?_
    calc ∑ α ∈ S, |atomicMass α|
        ≤ ∑ α ∈ S, ∑' p : ℕ × ℕ, if φ p = α then |w p| else 0 := Finset.sum_le_sum fun α _ => hmass_abs_le α
      _ = ∑' p : ℕ × ℕ, ∑ α ∈ S, if φ p = α then |w p| else 0 := (Summable.tsum_finsetSum fun α _ => hfib_abs α).symm
      _ ≤ ∑' p : ℕ × ℕ, |w p| := by
          refine (summable_sum fun α _ => hfib_abs α).tsum_le_tsum (fun p => ?_) hw_abs_summ
          by_cases hmem : φ p ∈ S
          · rw [Finset.sum_eq_single (φ p)]
            · simp
            · intro α _ hne; simp [Ne.symm hne]
            · intro hnot; exact False.elim (hnot hmem)
          · rw [Finset.sum_eq_zero fun α hα => by simp [show φ p ≠ α from fun h => hmem (h ▸ hα)]]
            exact abs_nonneg _
  have hf_eq : ∀ ℓ : ℤ, atomicFourierCoeff ℓ =
      ∑' α : ℝ, (atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) := by
    intro ℓ
    let g : ℕ × ℕ → ℂ := fun p => (w p : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * φ p)
    have hg_summ : Summable g := Summable.of_norm (hw_abs_summ.congr fun p => by
      dsimp [g]; rw [norm_mul, cPhase_norm_40a, mul_one, Complex.norm_real, Real.norm_eq_abs])
    have hlhs : atomicFourierCoeff ℓ = ∑' p : ℕ × ℕ, g p := by
      rw [hg_summ.tsum_prod' (fun m => by
        refine summable_of_ne_finset_zero (s := Finset.range (3 ^ (m + 1))) fun z hz => ?_
        have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
        simp [g, w, hge])]
      unfold atomicFourierCoeff
      refine tsum_congr fun m => ?_
      rw [tsum_eq_sum (s := Finset.range (3 ^ (m + 1))) fun z hz => by
        have hge : ¬ z < 3 ^ (m + 1) := by rw [Finset.mem_range] at hz; omega
        simp [g, w, hge]]
      refine Finset.sum_congr rfl fun z hz => ?_
      dsimp [g, w, φ]; simp only [Finset.mem_range.mp hz, true_and]
      split_ifs <;> simp
    have hsig_summ : Summable (fun x : Σ α : ℝ, { p : ℕ × ℕ // φ p = α } => g x.2.1) :=
      hg_summ.comp_injective (Equiv.sigmaFiberEquiv φ).injective
    have hsig_fib : ∀ α : ℝ, Summable (fun p : { p : ℕ × ℕ // φ p = α } => g p.1) := fun α =>
      hg_summ.comp_injective Subtype.val_injective
    have hsig_eq : (∑' p : ℕ × ℕ, g p) = ∑' x : Σ α : ℝ, { p : ℕ × ℕ // φ p = α }, g x.2.1 :=
      ((Equiv.sigmaFiberEquiv φ).tsum_eq g).symm
    rw [hlhs, hsig_eq, hsig_summ.tsum_sigma' hsig_fib]
    refine tsum_congr fun α => ?_
    have hfib_g : (∑' p : { p : ℕ × ℕ // φ p = α }, g p.1) =
        (∑' p : ℕ × ℕ, if φ p = α then (w p : ℂ) else 0) * cPhase (2 * Real.pi * (ℓ : ℝ) * α) := by
      rw [← tsum_mul_right, ← tsum_subtype_eq_of_support_subset (s := { p : ℕ × ℕ | φ p = α })]
      · refine tsum_congr fun p => ?_
        have hp : φ p.1 = α := p.2
        dsimp [g]; simp only [hp, ↓reduceIte]
      · intro p hp
        by_contra hnp
        have hnp' : φ p ≠ α := hnp
        apply hp; simp only [hnp', ↓reduceIte, zero_mul]
    rw [hfib_g, hmass_prod α, Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun p => by split_ifs <;> simp
  have htot : (∑' α : ℝ, atomicMass α) = ∑' B : DivComp, divFlux B := by
    have h0 := hf_eq 0
    simp only [Int.cast_zero, mul_zero, zero_mul, cPhase_zero_40a, mul_one] at h0
    rw [dyadic_mellin_tendsto_atomic_fourier.2, ← Complex.ofReal_tsum] at h0
    exact (Complex.ofReal_injective h0).symm
  exact ⟨hmass_abs_summ, hf_eq, htot⟩

/-- **Pillar 3.2 — Parseval / Wiener Energy Bounds & Single-Phase Concentration Rigidity
(`twisted_spectrum_parseval_energy_bound`):**
1. Unconditional total-variation Fourier bound `‖atomicFourierCoeff ℓ‖ ≤ ∑'_α |atomicMass α|`
   and total-mass domination `∑'_B divFlux B ≤ ∑'_α |atomicMass α|`.
2. Unconditional Wiener `L²` identity & energy inequality:
   `(1 / (2L + 1)) ∑_{|ℓ| ≤ L} ‖atomicFourierCoeff ℓ‖^2 → ∑'_α (atomicMass α)^2 ≤ (∑'_α |atomicMass α|)^2`,
   with **exact equality** `∑'_α (atomicMass α)^2 = (∑'_α |atomicMass α|)^2` iff atomic mass
   concentrates on at most one phase mod `1` (`∀ α β, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β`).
3. Under nonnegative atomic mass (`∀ α, 0 ≤ atomicMass α`), `∑'_α |atomicMass α| = ∑'_B divFlux B`,
   yielding `‖atomicFourierCoeff ℓ‖ ≤ ∑'_B divFlux B` and `∑'_α (atomicMass α)^2 ≤ (∑'_B divFlux B)^2`
   with equality iff all divergent mass concentrates on at most one phase mod `1`.
4. Unconditional single-phase concentration rigidity: if atomic mass concentrates on at most one
   phase mod `1`, then `‖atomicFourierCoeff ℓ‖ = ∑'_B divFlux B` for every `ℓ : ℤ` and
   `∑'_α (atomicMass α)^2 = (∑'_B divFlux B)^2`. -/
theorem twisted_spectrum_parseval_energy_bound :
    (∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ ≤ ∑' α : ℝ, |atomicMass α|) ∧
    (∑' B : DivComp, divFlux B) ≤ (∑' α : ℝ, |atomicMass α|) ∧
    Tendsto
      (fun L : ℕ =>
        (1 / ((2 * L + 1 : ℕ) : ℝ)) *
          ∑ ℓ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖atomicFourierCoeff ℓ‖ ^ 2)
      atTop (nhds (∑' α : ℝ, (atomicMass α) ^ 2)) ∧
    (∑' α : ℝ, (atomicMass α) ^ 2) ≤ (∑' α : ℝ, |atomicMass α|) ^ 2 ∧
    (((∑' α : ℝ, (atomicMass α) ^ 2) = (∑' α : ℝ, |atomicMass α|) ^ 2) ↔
      (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β)) ∧
    ((∀ α : ℝ, 0 ≤ atomicMass α) →
      (∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ ≤ ∑' B : DivComp, divFlux B) ∧
      (∑' α : ℝ, (atomicMass α) ^ 2) ≤ (∑' B : DivComp, divFlux B) ^ 2 ∧
      (((∑' α : ℝ, (atomicMass α) ^ 2) = (∑' B : DivComp, divFlux B) ^ 2) ↔
        (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β))) ∧
    ((∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β) →
      (∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ = ∑' B : DivComp, divFlux B) ∧
      (∑' α : ℝ, (atomicMass α) ^ 2) = (∑' B : DivComp, divFlux B) ^ 2) := by
  rcases atomicMass_decomposition_40a with ⟨hmass_abs, hf_eq, htot⟩
  have hmass_sum : Summable atomicMass := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hmass_abs)
  have hprod_abs : Summable (fun p : ℝ × ℝ => |atomicMass p.1| * |atomicMass p.2|) :=
    hmass_abs.mul_of_nonneg hmass_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  -- 1. Unconditional Fourier bound `‖μ̂(ℓ)‖ ≤ ∑'_α |atomicMass α|`
  have hfour_le : ∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ ≤ ∑' α : ℝ, |atomicMass α| := fun ℓ => by
    rw [hf_eq ℓ]
    have hns : Summable (fun α : ℝ => ‖(atomicMass α : ℂ) * cPhase (2 * Real.pi * (ℓ : ℝ) * α)‖) :=
      hmass_abs.congr fun α => by rw [norm_mul, cPhase_norm_40a, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hns).trans_eq (tsum_congr fun α => by
      rw [norm_mul, cPhase_norm_40a, mul_one, Complex.norm_real, Real.norm_eq_abs])
  -- 2. Total mass domination `∑'_B F_B ≤ ∑'_α |atomicMass α|`
  have htot_le : (∑' B : DivComp, divFlux B) ≤ ∑' α : ℝ, |atomicMass α| := by
    rw [← htot]
    exact hmass_sum.tsum_le_tsum (fun α => le_abs_self _) hmass_abs
  -- 3. Exact expansion `(∑'_α |atomicMass α|)^2 = (∑'_α (atomicMass α)^2) + ∑'_{α ≠ β} |m_α| |m_β|`
  have hdiag_summ : Summable (fun p : ℝ × ℝ => if p.1 = p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) :=
    hprod_abs.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (abs_nonneg _); exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)])
  have hoff_summ : Summable (fun p : ℝ × ℝ => if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) :=
    hprod_abs.of_nonneg_of_le (fun _ => by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (abs_nonneg _); exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)])
  have hdiag_eq : (∑' p : ℝ × ℝ, if p.1 = p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) =
      ∑' α : ℝ, (atomicMass α) ^ 2 := by
    rw [hdiag_summ.tsum_prod' (fun α => summable_of_ne_finset_zero (s := {α}) fun β hβ => by
      simp [Ne.symm (Finset.mem_singleton.not.mp hβ)])]
    refine tsum_congr fun α => ?_
    rw [tsum_eq_single α fun β hβ => by simp [Ne.symm hβ]]
    simp [sq, abs_mul_abs_self]
  have hsq_decomp : (∑' α : ℝ, |atomicMass α|) ^ 2 =
      (∑' α : ℝ, (atomicMass α) ^ 2) +
        ∑' p : ℝ × ℝ, if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0 := by
    have hnorm_abs : Summable (fun α : ℝ => ‖|atomicMass α|‖) :=
      hmass_abs.congr fun α => by rw [Real.norm_eq_abs, abs_abs]
    rw [sq, tsum_mul_tsum_of_summable_norm hnorm_abs hnorm_abs, ← hdiag_eq, ← hdiag_summ.tsum_add hoff_summ]
    refine tsum_congr fun p => ?_
    by_cases h : p.1 = p.2 <;> simp [h]
  have hoff_nn : 0 ≤ ∑' p : ℝ × ℝ, if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0 :=
    tsum_nonneg fun p => by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (abs_nonneg _); exact le_rfl]
  have henergy_le : (∑' α : ℝ, (atomicMass α) ^ 2) ≤ (∑' α : ℝ, |atomicMass α|) ^ 2 := by
    linarith
  -- 4. Exact equality iff at most one nonzero phase
  have henergy_eq_iff :
      ((∑' α : ℝ, (atomicMass α) ^ 2) = (∑' α : ℝ, |atomicMass α|) ^ 2) ↔
        (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β) := by
    constructor
    · intro heq α β hα hβ
      by_contra hne
      have hoff0 : (∑' p : ℝ × ℝ, if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) = 0 := by
        linarith
      have hterm_le := hoff_summ.le_tsum (α, β) fun p _ => by
        split_ifs <;> [exact mul_nonneg (abs_nonneg _) (abs_nonneg _); exact le_rfl]
      rw [hoff0] at hterm_le
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hterm_le
      have hpos : 0 < |atomicMass α| * |atomicMass β| :=
        mul_pos (abs_pos.mpr hα) (abs_pos.mpr hβ)
      linarith
    · intro huniq
      have hoff0 : (∑' p : ℝ × ℝ, if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) = 0 := by
        have hfn : (fun p : ℝ × ℝ => if p.1 ≠ p.2 then |atomicMass p.1| * |atomicMass p.2| else 0) =
            fun _ => 0 := by
          funext p
          split_ifs with hne
          · by_cases h1 : atomicMass p.1 = 0
            · simp [h1]
            · by_cases h2 : atomicMass p.2 = 0
              · simp [h2]
              · exact False.elim (hne (huniq p.1 p.2 h1 h2))
          · rfl
        rw [hfn, tsum_zero]
      linarith
  -- 5. Nonnegative-measure specialization
  have hnonneg : (∀ α : ℝ, 0 ≤ atomicMass α) →
      (∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ ≤ ∑' B : DivComp, divFlux B) ∧
      (∑' α : ℝ, (atomicMass α) ^ 2) ≤ (∑' B : DivComp, divFlux B) ^ 2 ∧
      (((∑' α : ℝ, (atomicMass α) ^ 2) = (∑' B : DivComp, divFlux B) ^ 2) ↔
        (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β)) := by
    intro hnn
    have habs_eq : (∑' α : ℝ, |atomicMass α|) = ∑' B : DivComp, divFlux B := by
      rw [← htot]; exact tsum_congr fun α => abs_of_nonneg (hnn α)
    rw [← habs_eq]
    exact ⟨hfour_le, henergy_le, henergy_eq_iff⟩
  -- 6. Single-phase concentration rigidity (unconditional)
  have hsingle : (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β) →
      (∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ = ∑' B : DivComp, divFlux B) ∧
      (∑' α : ℝ, (atomicMass α) ^ 2) = (∑' B : DivComp, divFlux B) ^ 2 := by
    intro huniq
    have hF_nn : 0 ≤ ∑' B : DivComp, divFlux B := tsum_nonneg fun B => (divFlux_pos B).le
    by_cases hex : ∃ α₀ : ℝ, atomicMass α₀ ≠ 0
    · rcases hex with ⟨α₀, hα₀⟩
      have hother : ∀ α : ℝ, α ≠ α₀ → atomicMass α = 0 := fun α hne => by
        by_contra hnz; exact hne (huniq α α₀ hnz hα₀)
      have hval : atomicMass α₀ = ∑' B : DivComp, divFlux B := by
        rw [← htot, tsum_eq_single α₀ hother]
      have hfour : ∀ ℓ : ℤ, ‖atomicFourierCoeff ℓ‖ = ∑' B : DivComp, divFlux B := fun ℓ => by
        rw [hf_eq ℓ, tsum_eq_single α₀ fun α hne => by simp [hother α hne],
          norm_mul, cPhase_norm_40a, mul_one, Complex.norm_real, Real.norm_eq_abs, hval,
          abs_of_nonneg hF_nn]
      have hsq : (∑' α : ℝ, (atomicMass α) ^ 2) = (∑' B : DivComp, divFlux B) ^ 2 := by
        rw [tsum_eq_single α₀ fun α hne => by simp [hother α hne], hval]
      exact ⟨hfour, hsq⟩
    · push Not at hex
      have hF0 : (∑' B : DivComp, divFlux B) = 0 := by rw [← htot]; simp [hex]
      refine ⟨fun ℓ => ?_, ?_⟩
      · rw [hf_eq ℓ, hF0]; simp [hex]
      · rw [hF0]; simp [hex]
  exact ⟨hfour_le, htot_le, dyadic_mellin_wiener_orthogonality, henergy_le, henergy_eq_iff, hnonneg, hsingle⟩

end Pillar3MellinSpectrumEquivalence

/-! ## Section 4: Master Wave 40A Package & Axiom Verification -/

/-- Master Wave 40A theorem bundling the twisted stationary Syracuse trace & exact transfer
equation, the complex-frequency conservation law family at `s_ℓ = 1 - 2πi ℓ / log 2` reducing
identically at `ℓ = 0` to Wave 35A's global harmonic conservation, the 4-way `ℓ`-spectrum
no-divergence equivalence on frozen `Collatz.iter`, and Parseval / Wiener energy rigidity. -/
theorem wave40a_master_package :
    (∀ (ℓ : ℤ) {y : ℕ}, y % 2 = 1 →
      omegaPhase ℓ * syrOpℂ (twistedTrace ℓ) y =
        twistedTrace ℓ y - ((syrDensity 1 y - 1 : ℝ) : ℂ)) ∧
    (∀ (ℓ : ℤ) {x : ℕ}, 3 ∣ x → twistedTrace ℓ x = -1) ∧
    (∀ ℓ : ℤ,
      twistedCutoffConst ℓ = twistedTotalDefectLim ℓ + atomicFourierCoeff ℓ) ∧
    (twistedCutoffConst 0 = (((1 / 2 : ℝ) * Real.log (4 / 3) : ℝ) : ℂ) ∧
     twistedTotalDefectLim 0 = (harmonicDefectLim : ℂ) ∧
     atomicFourierCoeff 0 = ((∑' B : DivComp, divFlux B : ℝ) : ℂ)) ∧
    List.TFAE
      [ ∀ n : ℕ, 0 < n → BddAbove (Set.range (fun k : ℕ => Collatz.iter k n)),
        ∀ ℓ : ℤ, atomicFourierCoeff ℓ = 0,
        atomicFourierCoeff 0 = 0,
        Tendsto (fun ℓ : ℕ => ‖atomicFourierCoeff (ℓ : ℤ)‖) atTop (nhds 0) ] ∧
    (((∑' α : ℝ, (atomicMass α) ^ 2) = (∑' α : ℝ, |atomicMass α|) ^ 2) ↔
      (∀ α β : ℝ, atomicMass α ≠ 0 → atomicMass β ≠ 0 → α = β)) :=
  ⟨fun ℓ _ hy => (twistedTrace_transfer_eq ℓ hy).2.2.2,
   fun ℓ _ hx => twistedTrace_of_dvd_three ℓ hx,
   fun ℓ => (twisted_mellin_telescoping_and_conservation_law.2.1 ℓ).2,
   twisted_mellin_telescoping_and_conservation_law.2.2.1,
   all_orbits_bounded_iff_mellin_spectrum_vanishes,
   twisted_spectrum_parseval_energy_bound.2.2.2.2.1⟩

#print axioms omegaPhase_zero
#print axioms omegaPhase_norm
#print axioms omegaPhase_ne_zero
#print axioms omegaPhase_neg
#print axioms omegaPhase_inv
#print axioms omegaPhase_pow
#print axioms dyadicPhase_zero
#print axioms dyadicPhase_norm
#print axioms dyadicPhase_neg
#print axioms syrOpℂ_eq_tsum_odd_preimage
#print axioms twistedTrace_summable
#print axioms twistedTrace_zero_eq
#print axioms twistedTrace_neg_eq_conj
#print axioms twistedTrace_of_dvd_three
#print axioms twistedTrace_transfer_eq
#print axioms dyadic_phase_mul_two_pow_invariant
#print axioms twisted_attenuation_factor_identity
#print axioms dyadicMellinPartial_two_mul_three_pow
#print axioms dyadicMellinPartial_tendsto_fullDyadicMellin
#print axioms fullDyadicMellin_tendsto_atomicFourierCoeff
#print axioms fullDyadicMellin_zero_zero
#print axioms fullDyadicMellin_neg
#print axioms twistedLossTerm_prod_summable
#print axioms fullDyadicMellin_step_eq
#print axioms twisted_mellin_telescoping_and_conservation_law
#print axioms all_orbits_bounded_iff_mellin_spectrum_vanishes
#print axioms twisted_spectrum_parseval_energy_bound
#print axioms wave40a_master_package

end Collatz.Wave40.TwistedHarmonicConservationAndMellinSpectrum
