import Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Wave 20D — Uniform Pointwise Spectral Gap (`≤ 1 / √3`) & Monotone Primitive Decay for Tao's `ℤ₃` Measure + Exact Syracuse Cylinder AP Bijection, Pushforward Multiplicity Law & Korec Entropy Wall

This module delivers two self-contained, kernel-verified pillars on top of Wave 18D/19A
(`Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes`) and lightweight targeted Mathlib imports
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`, `Mathlib.Algebra.Field.GeomSum`),
with zero `sorry` / `admit` / `native_decide` / custom `axiom` and zero warnings:

## Pillar 1 — Uniform Pointwise Spectral Gap (`≤ 1 / √3` for All `m ≥ 1`, `3^m ∤ ξ`), Monotone Primitive Decay & Strict Drops at `m ≥ 2` (`≤ 1 / 7`) and `m ≥ 3` (`≤ 1 / 15`)
- **`taoMu`**, **`fourierMu`**, **`fourierCos`**, **`fourierSin`**, **`fourierSqNorm`**:
  Exact rational pullback definition of Tao's `3`-adic stationary measure `μ_m` on `Fin (3 ^ m)`
  (matching Wave 20A identically) together with its exact Fourier transform `\widehat{μ}_m(ξ)`,
  real/imaginary parts, and squared norm `fourierSqNorm m ξ = ‖fourierMu m ξ‖ ^ 2`.
- **`tao_fourier_projection_and_recursion`**:
  Projective consistency on `ℤ₃`, projection compatibility `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ`,
  normalization `fourierMu m 0 = 1`, and Tao (2022) Eq. (6.1) Fourier recursion.
- **`tao_fourier_primitive_monotone_decay`**:
  Monotone propagation of any primitive-frequency upper bound `B` (`3 ∤ η → ‖\widehat{μ}_m(η)‖ ≤ B`)
  from level `m` to `m + 1` and by induction to ALL `m ≥ m₀`.
- **`tao_fourier_uniform_one_over_sqrt_three`**:
  Exact uniform quantitative spectral gap **`fourierSqNorm m ξ ≤ 1 / 3`** (equivalently
  `‖fourierMu m ξ‖ ≤ 1 / √3`) for ALL `m ≥ 1` and ALL `ξ` with `¬ (3 ^ m ∣ ξ)`, together with
  **sharpness** at `ξ = 3 ^ (m - 1)` where `fourierSqNorm m (3 ^ (m - 1)) = 1 / 3`.
- **`tao_fourier_m2_and_m3_strict_primitive_drop`**:
  Purely algebraic certification via `cos(3θ) = 4 cos³θ - 3 cos θ` (zero `π` bounds, zero calculus):
  - For ALL `m ≥ 2` and ALL primitive `3 ∤ ξ`: **`fourierSqNorm m ξ ≤ 1 / 7`** (`< 1 / 3`);
  - For ALL `m ≥ 3` and ALL primitive `3 ∤ ξ`: **`fourierSqNorm m ξ ≤ 1 / 15`** (`< 1 / 7 < 1 / 3`).

## Pillar 2 — Exact Syracuse Cylinder AP Bijection, Exact `3`-Adic Pushforward Multiplicity Law & Korec Cylinder-Entropy Conservation Wall
- **`syr_cylinder_ap_bijection`** & **`syr_cylinder_image_mod_two_pow_bijection`**:
  For every positive valuation pattern `pat` (`K = pat.length`, `S = pat.sum`) with unique odd
  residue `r_pat < 2 ^ (S + 1)`, proves exact affine progression pushforward
  `syrIter K (r_pat + 2 ^ (S + 1) * t) = syrIter K r_pat + 2 * 3 ^ K * t` for ALL `t : ℕ`,
  constancy modulo `3 ^ K`, and exact bijection of `t ↦ ((syrIter K (r_pat + 2^(S+1)*t) - 1) / 2) % 2^M`
  on `Fin (2 ^ M)` for EVERY `M ≥ 1`.
- **`syr_pushforward_exact_multiplicity`**:
  Exact pullback recurrence for `syrPushforwardDensity K M r`, exact nonnegative sandwich
  `0 ≤ taoMu K r - syrPushforwardDensity K M r ≤ 1 - syrShortCount 3 K M / 2 ^ M ≤ 2 ^ K * (3 / 4) ^ M`,
  exact total deficit identity, exponential convergence `syrPushforwardDensity K M r → taoMu K r`
  as `M → ∞`, and the exact `L^2` pushforward collision inequality
  `∑ r : Fin (3 ^ K), (syrPushforwardDensity K M r) ^ 2 ≤ (5 / 9 : ℝ) ^ K`.
- **`korec_cylinder_entropy_wall`**:
  Exact information-theoretic barrier of pure `2`-adic cylinders: for any `2 ^ S ≤ N`, `S ≤ 2 * K`,
  and `2 ^ (2 * p) ≤ 3 ^ q` (`p / q ≤ log₂(3) / 2`), proves `(2 ^ S) ^ q * N ^ p ≤ (3 ^ K * N) ^ q`,
  `(N : ℝ) ^ p ≤ ((3 ^ K / 2 ^ S) * N) ^ q`, and strictly `n ^ p < (syrIter K n) ^ q` for every
  odd `n ≥ N` on every typical fitting `2`-adic cylinder.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave20.SyracusePushforwardAndSpectralGap

open Collatz
open Collatz.Wave18.SeventyFourPinningAndEscapeDecay
open Collatz.Wave19.TerrasKorecPowerSavingAndEnvelopes

/-!
===============================================================================
SECTION 0: SHARED FINITE-SUM & MODULAR ARITHMETIC HELPERS
===============================================================================
-/

section SharedHelpers

private theorem sum_fin_pow_succ_20d {R : Type*} [AddCommMonoid R] (p m : ℕ) (hp : 0 < p)
    (f : Fin (p ^ (m + 1)) → R) :
    ∑ y : Fin (p ^ (m + 1)), f y =
      ∑ r : Fin (p ^ m), ∑ q : Fin p,
        f ⟨r.val + q.val * p ^ m, by
            have hr := r.isLt; have hq := q.isLt; rw [pow_succ]; nlinarith⟩ := by
  have hN : 0 < p ^ m := Nat.pow_pos hp
  let e : Fin (p ^ (m + 1)) ≃ Fin (p ^ m) × Fin p :=
    { toFun := fun y =>
        (⟨y.val % p ^ m, Nat.mod_lt _ hN⟩,
         ⟨y.val / p ^ m, Nat.div_lt_of_lt_mul (by
           have hy := y.isLt; have hcomm : p ^ (m + 1) = p ^ m * p := pow_succ p m; nlinarith)⟩)
      invFun := fun rq =>
        ⟨rq.1.val + rq.2.val * p ^ m, by
          have hr := rq.1.isLt; have hq := rq.2.isLt; rw [pow_succ]; nlinarith⟩
      left_inv := fun y => by
        apply Fin.ext; dsimp; have h := Nat.mod_add_div y.val (p ^ m); nlinarith
      right_inv := fun ⟨r, q⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, zero_add] }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun y => by
    dsimp [e]; congr 1; apply Fin.ext; dsimp
    have h := Nat.mod_add_div y.val (p ^ m); nlinarith

private theorem sum_Icc_mul_20d {R : Type*} [AddCommMonoid R] (L p : ℕ) (hL : 0 < L)
    (g : ℕ → R) :
    ∑ a ∈ Finset.Icc 1 (L * p), g a =
      ∑ t : Fin p, ∑ j ∈ Finset.Icc 1 L, g (j + t.val * L) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun a ha => (⟨(a - 1) / L, by
        simp only [Finset.mem_Icc] at ha; exact Nat.div_lt_of_lt_mul (by omega)⟩,
      (a - 1) % L + 1))
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    have hmod : (a - 1) % L < L := Nat.mod_lt _ hL
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_Icc] at ha₁ ha₂
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    have h1 := Nat.div_add_mod (a₁ - 1) L
    have h2 := Nat.div_add_mod (a₂ - 1) L
    have hq : (a₁ - 1) / L = (a₂ - 1) / L := heq.1
    have hr : (a₁ - 1) % L = (a₂ - 1) % L := by omega
    rw [hq, hr] at h1; omega
  · intro ⟨t, j⟩ htj
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at htj
    have ht := t.isLt
    refine ⟨j + t.val * L, ?_, ?_⟩
    · simp only [Finset.mem_Icc]; exact ⟨by omega, by nlinarith⟩
    · apply Prod.ext
      · apply Fin.ext; dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
      · dsimp
        have hsub : j + t.val * L - 1 = (j - 1) + t.val * L := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha; dsimp
    have h := Nat.mod_add_div (a - 1) L
    have hmul : (a - 1) / L * L = L * ((a - 1) / L) := Nat.mul_comm _ _
    congr 1; omega

private theorem sum_pow_two_Icc_20d (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (2 : ℚ) ^ (L - a) = (2 : ℚ) ^ L - 1 := by
  have hbij :
      ∑ a ∈ Finset.Icc 1 L, (2 : ℚ) ^ (L - a) = ∑ j ∈ Finset.range L, (2 : ℚ) ^ j := by
    refine Finset.sum_bij (fun a _ => L - a) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ heq; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨L - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hg := geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1) L
  linarith

private theorem sum_pow_two_residue_mod_20d (d K r : ℕ) (hd : 0 < d) (hr : r < d) :
    ∑ a ∈ (Finset.Icc 1 (d * K)).filter (fun a => a % d = r), (2 : ℚ) ^ (d * K - a) =
      (if r = 0 then (1 : ℚ) else (2 : ℚ) ^ (d - r)) *
        (((2 : ℚ) ^ (d * K) - 1) / ((2 : ℚ) ^ d - 1)) := by
  have h2d_ne : (2 : ℚ) ^ d ≠ 1 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ d := by
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        _ ≤ (2 : ℚ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by decide) hd
    linarith
  have hgeom :
      ∑ j ∈ Finset.range K, ((2 : ℚ) ^ d) ^ j =
        ((2 : ℚ) ^ (d * K) - 1) / ((2 : ℚ) ^ d - 1) := by
    rw [geom_sum_eq h2d_ne K, ← pow_mul]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, one_mul, ← hgeom]
    refine Finset.sum_bij (fun a _ => K - a / d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      simp only [Finset.mem_range]
      have hdvd : a = d * (a / d) := by have h := Nat.div_add_mod a d; omega
      have hpos : 1 ≤ a / d := by
        by_contra h0
        have hz : a / d = 0 := by
          rcases Nat.eq_zero_or_pos (a / d) with h' | h'
          · exact h'
          · exact absurd h' h0
        rw [hz, mul_zero] at hdvd; omega
      have hle : a / d ≤ K := Nat.div_le_of_le_mul ha.1.2
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have h1 := Nat.div_add_mod a₁ d; have h2 := Nat.div_add_mod a₂ d
      have hle1 : a₁ / d ≤ K := Nat.div_le_of_le_mul ha₁.1.2
      have hle2 : a₂ / d ≤ K := Nat.div_le_of_le_mul ha₂.1.2
      have hq : a₁ / d = a₂ / d := by omega
      nlinarith
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨d * (K - j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, Nat.mul_le_mul_left d (by omega)⟩, Nat.mul_mod_right d (K - j)⟩
        have : 1 ≤ K - j := by omega
        nlinarith
      · rw [Nat.mul_div_cancel_left _ hd]; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have h := Nat.div_add_mod a d
      have haeq : a = d * (a / d) := by omega
      have hexp : d * K - a = d * (K - a / d) := by conv_lhs => rw [haeq]; rw [← Nat.mul_sub]
      rw [hexp, pow_mul]
  · simp only [hr0, ↓reduceIte, ← hgeom, Finset.mul_sum]
    have hdiv_lt : ∀ a, a ≤ d * K → a % d = r → a / d < K := by
      intro a hale hmod; have h := Nat.div_add_mod a d
      exact Nat.lt_of_mul_lt_mul_left (by omega : d * (a / d) < d * K)
    refine Finset.sum_bij (fun a _ => K - 1 - a / d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha; simp only [Finset.mem_range]
      have hlt := hdiv_lt a ha.1.2 ha.2; generalize a / d = q at hlt ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have h1 := Nat.div_add_mod a₁ d; have h2 := Nat.div_add_mod a₂ d
      have hlt1 := hdiv_lt a₁ ha₁.1.2 ha₁.2; have hlt2 := hdiv_lt a₂ ha₂.1.2 ha₂.2
      have hq : a₁ / d = a₂ / d := by omega
      nlinarith
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨d * (K - 1 - j) + r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
        have hle : d * (K - 1 - j) + d ≤ d * K := by
          calc d * (K - 1 - j) + d = d * (K - 1 - j + 1) := by ring
            _ ≤ d * K := Nat.mul_le_mul_left d (by omega)
        omega
      · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have h := Nat.div_add_mod a d; have hlt := hdiv_lt a ha.1.2 ha.2
      have hKpos : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with rfl | h'
        · exact absurd hlt (Nat.not_lt_zero _)
        · exact h'
      have hexp : d * K - a = (d - r) + d * (K - 1 - a / d) := by
        have hK : d * K = d + d * (K - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        have hsub : d * (K - 1 - a / d) = d * (K - 1) - d * (a / d) := Nat.mul_sub _ _ _
        have hle : d * (a / d) ≤ d * (K - 1) := Nat.mul_le_mul_left d (Nat.le_sub_one_of_lt hlt)
        omega
      rw [hexp, pow_add, pow_mul]

private theorem weighted_sq_le_20d {ι : Type*} (s : Finset ι) (w f : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i) ^ 2) := by
  have hnonneg : (0 : ℚ) ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j) ^ 2 =
        2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (f i) ^ 2) - (∑ i ∈ s, w i * f i) ^ 2) := by
    have hterm : ∀ i j,
        w i * w j * (f i - f j) ^ 2 =
          (w i * (f i) ^ 2) * w j + w i * (w j * (f j) ^ 2) - 2 * ((w i * f i) * (w j * f j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private theorem sum_step_collapse_factor_20d (L p : ℕ) (hL : 0 < L) :
    ∑ t : Fin p, (2 : ℚ) ^ (L * (p - 1 - t.val)) =
      ((2 : ℚ) ^ (L * p) - 1) / ((2 : ℚ) ^ L - 1) := by
  have hbij :
      ∑ t : Fin p, (2 : ℚ) ^ (L * (p - 1 - t.val)) = ∑ k ∈ Finset.range p, ((2 : ℚ) ^ L) ^ k := by
    refine Finset.sum_bij (fun t _ => p - 1 - t.val) ?_ ?_ ?_ ?_
    · intro t _; simp only [Finset.mem_range]; omega
    · intro t₁ _ t₂ _ heq; apply Fin.ext; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨⟨p - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro t _; rw [pow_mul]
  rw [hbij]
  have h2L_ne : (2 : ℚ) ^ L ≠ 1 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ L := by
      calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
        _ ≤ (2 : ℚ) ^ L := by exact_mod_cast Nat.pow_le_pow_right (by decide) hL
    linarith
  rw [geom_sum_eq h2L_ne p, ← pow_mul]

private theorem mod_sub_one_div_lt_20d (m n : ℕ) :
    ((n % 3 ^ (m + 1)) - 1) / 3 < 3 ^ m := by
  have hlt : n % 3 ^ (m + 1) < 3 ^ m * 3 := by
    rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)

end SharedHelpers

/-!
===============================================================================
SECTION 1: PILLAR 1 — TAO'S `ℤ₃` MEASURE, FOURIER RECURSION, MONOTONE
PRIMITIVE DECAY, UNIFORM `1 / √3` SPECTRAL GAP & STRICT `m ≥ 2, 3` DROPS
===============================================================================
-/

section Pillar1SpectralGap

/-- Exact multiplicative order of `2` modulo `3 ^ m`: `ord3 m = 2 * 3 ^ (m - 1)` (`m ≥ 1`). -/
def ord3 (m : ℕ) : ℕ := 2 * 3 ^ (m - 1)

/-- Explicit pullback preimage index on `Fin (3 ^ m)` from `y : Fin (3 ^ (m + 1))`. -/
def pullbackPre3 (m a : ℕ) (y : Fin (3 ^ (m + 1))) : Fin (3 ^ m) :=
  ⟨((2 ^ a * y.val % 3 ^ (m + 1)) - 1) / 3, mod_sub_one_div_lt_20d m (2 ^ a * y.val)⟩

/-- Exact rational pullback operator lifting a measure on `Fin (3 ^ m)` to `Fin (3 ^ (m + 1))`. -/
def liftMap3 (m : ℕ) (μ : Fin (3 ^ m) → ℚ) (y : Fin (3 ^ (m + 1))) : ℚ :=
  (∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
    if (2 ^ a * y.val) % 3 = 1 then
      (2 : ℚ) ^ (ord3 (m + 1) - a) * μ (pullbackPre3 m a y)
    else 0) / ((2 : ℚ) ^ ord3 (m + 1) - 1)

/-- Tao's projective `3`-adic stationary Syracuse measure `μ_m` on `Fin (3 ^ m)`,
defined recursively via the exact rational pullback law (matching Wave 20A identically). -/
def taoMu : (m : ℕ) → Fin (3 ^ m) → ℚ
  | 0, _ => 1
  | m + 1, y => liftMap3 m (taoMu m) y

/-- Explicit modular inverse of `2 ^ a` modulo `3 ^ m`: `inv2 m a = ((3 ^ m + 1) / 2) ^ a`. -/
def inv2 (m a : ℕ) : ℕ := ((3 ^ m + 1) / 2) ^ a

/-- Standard additive character `e_{3^m}(k) = exp(2πi k / 3^m)` on `ℤ / 3 ^ m ℤ`. -/
noncomputable def e3 (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ))

/-- Complex Fourier transform `\widehat{μ}_m(ξ)` of `taoMu m` on `ℤ / 3 ^ m ℤ`. -/
noncomputable def fourierMu (m ξ : ℕ) : ℂ :=
  ∑ y : Fin (3 ^ m), (taoMu m y : ℂ) * e3 m (ξ * y.val)

/-- Real (cosine) part of `\widehat{μ}_m(ξ)`. -/
noncomputable def fourierCos (m ξ : ℕ) : ℝ :=
  ∑ y : Fin (3 ^ m), (taoMu m y : ℝ) * Real.cos (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ m : ℝ))

/-- Imaginary (sine) part of `\widehat{μ}_m(ξ)`. -/
noncomputable def fourierSin (m ξ : ℕ) : ℝ :=
  ∑ y : Fin (3 ^ m), (taoMu m y : ℝ) * Real.sin (2 * Real.pi * ((ξ * y.val : ℕ) : ℝ) / (3 ^ m : ℝ))

/-- Exact squared modulus `|\widehat{μ}_m(ξ)|^2 = fourierCos^2 + fourierSin^2`. -/
noncomputable def fourierSqNorm (m ξ : ℕ) : ℝ :=
  (fourierCos m ξ) ^ 2 + (fourierSin m ξ) ^ 2

private theorem ord3_pos_20d (m : ℕ) : 0 < ord3 m := by unfold ord3; positivity

private theorem ord3_ge_two_20d (m : ℕ) : 2 ≤ ord3 m := by
  unfold ord3; have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide); omega

private theorem ord3_succ_20d {m : ℕ} (hm : 1 ≤ m) : ord3 (m + 1) = ord3 m * 3 := by
  unfold ord3
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

private theorem denom_ord3_pos_20d (m : ℕ) : (0 : ℚ) < (2 : ℚ) ^ ord3 m - 1 := by
  have hge : 2 ≤ ord3 m := ord3_ge_two_20d m
  have h2 : (4 : ℚ) ≤ (2 : ℚ) ^ ord3 m := by
    calc (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      _ ≤ (2 : ℚ) ^ ord3 m := by exact_mod_cast Nat.pow_le_pow_right (by decide) hge
  linarith

private theorem two_pow_ord3_modEq_20d {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ord3 m ≡ 1 [MOD 3 ^ m] := by
  have hmod : ∀ k : ℕ, 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hge1 : 1 ≤ 2 ^ (2 * 3 ^ k) := Nat.one_le_pow _ _ (by decide)
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hge1).mp ih.symm
      have heq : 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * q := by omega
      have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, show 2 * 3 ^ k * 3 = 2 * 3 ^ (k + 1) by ring]
      have hexp :
          (1 + 3 ^ (k + 1) * q) ^ 3 =
            1 + 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by
        have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ']
        have h3b : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by rw [h3a]; ring
        have h3c : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
          rw [← pow_add, show k + 2 + (2 * k + 1) = (k + 1) * 3 by omega, pow_mul]
        calc (1 + 3 ^ (k + 1) * q) ^ 3
            = 1 + (3 * 3 ^ (k + 1)) * q + (3 * (3 ^ (k + 1)) ^ 2) * q ^ 2 +
                ((3 ^ (k + 1)) ^ 3) * q ^ 3 := by ring
          _ = 1 + 3 ^ (k + 2) * q + (3 ^ (k + 2) * 3 ^ (k + 1)) * q ^ 2 +
                (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * q ^ 3 := by rw [← h3a, ← h3b, ← h3c]
          _ = 1 + 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) := by ring
      rw [hpow, heq, hexp]
      have h0 : 3 ^ (k + 2) * (q + 3 ^ (k + 1) * q ^ 2 + 3 ^ (2 * k + 1) * q ^ 3) ≡
          0 [MOD 3 ^ (k + 2)] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      have h1 := h0.add_left 1; rw [Nat.add_zero] at h1; exact h1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa [ord3] using hmod k

private def pullbackImg3 (m a : ℕ) (x : Fin (3 ^ m)) : Fin (3 ^ (m + 1)) :=
  ⟨(2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩

private theorem pullbackPre3_pullbackImg3_20d {m a : ℕ} (ha : a ∈ Finset.Icc 1 (ord3 (m + 1)))
    (x : Fin (3 ^ m)) :
    pullbackPre3 m a (pullbackImg3 m a x) = x := by
  simp only [Finset.mem_Icc] at ha
  have hord := two_pow_ord3_modEq_20d (m := m + 1) (by omega)
  apply Fin.ext
  dsimp [pullbackPre3, pullbackImg3]
  have h1 : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
      2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
    (Nat.mod_modEq _ _).mul_left _
  have hpow : 2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
      2 ^ ord3 (m + 1) * (3 * x.val + 1) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
  rw [hpow] at h1
  have hmul : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
      3 * x.val + 1 [MOD 3 ^ (m + 1)] :=
    h1.trans (by simpa [one_mul] using hord.mul_right (3 * x.val + 1))
  have hx3 : 3 * x.val + 1 < 3 ^ (m + 1) := by have := x.isLt; rw [pow_succ]; omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx3] at hmul
  rw [hmul]; omega

private theorem pullback_bijection3_20d {R : Type*} [AddCommMonoid R] {m a : ℕ}
    (ha : a ∈ Finset.Icc 1 (ord3 (m + 1))) (f : Fin (3 ^ (m + 1)) → R) :
    (∑ y : Fin (3 ^ (m + 1)), if (2 ^ a * y.val) % 3 = 1 then f y else 0) =
      ∑ x : Fin (3 ^ m), f (pullbackImg3 m a x) := by
  simp only [Finset.mem_Icc] at ha
  have hord := two_pow_ord3_modEq_20d (m := m + 1) (by omega)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun y _ => pullbackPre3 m a y) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    have hval := congrArg Fin.val heq
    dsimp [pullbackPre3] at hval
    have hmod1 : (2 ^ a * y₁.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy₁
    have hmod2 : (2 ^ a * y₂.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy₂
    have heq_mod : 2 ^ a * y₁.val ≡ 2 ^ a * y₂.val [MOD 3 ^ (m + 1)] := by
      change 2 ^ a * y₁.val % 3 ^ (m + 1) = 2 ^ a * y₂.val % 3 ^ (m + 1); omega
    have hcop : Nat.Coprime (2 ^ a) (3 ^ (m + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
    have hy_mod := Nat.ModEq.cancel_left_of_coprime hcop.symm heq_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hy_mod
    exact Fin.ext hy_mod
  · intro x _
    refine ⟨pullbackImg3 m a x, ?_, pullbackPre3_pullbackImg3_20d (Finset.mem_Icc.mpr ha) x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : 2 ^ a * (pullbackImg3 m a x).val ≡ 3 * x.val + 1 [MOD 3 ^ (m + 1)] := by
      dsimp [pullbackImg3]
      have ha1 : 2 ^ a * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
          2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
        (Nat.mod_modEq _ _).mul_left _
      have hpow : 2 ^ a * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
          2 ^ ord3 (m + 1) * (3 * x.val + 1) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha.2]
      rw [hpow] at ha1
      exact ha1.trans (by simpa [one_mul] using hord.mul_right (3 * x.val + 1))
    have h3 : 2 ^ a * (pullbackImg3 m a x).val ≡ 3 * x.val + 1 [MOD 3] :=
      h1.of_dvd (dvd_pow_self 3 (by omega))
    rw [Nat.ModEq] at h3
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine congrArg f ?_
    apply Fin.ext
    dsimp [pullbackImg3, pullbackPre3]
    have hmod : (2 ^ a * y.val % 3 ^ (m + 1)) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hy
    have h3eq : 3 * (((2 ^ a * y.val % 3 ^ (m + 1)) - 1) / 3) + 1 =
        2 ^ a * y.val % 3 ^ (m + 1) := by omega
    rw [h3eq]
    have hm1 : 2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val % 3 ^ (m + 1)) ≡
        2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val) [MOD 3 ^ (m + 1)] :=
      (Nat.mod_modEq _ _).mul_left _
    have hpow : 2 ^ (ord3 (m + 1) - a) * (2 ^ a * y.val) = 2 ^ ord3 (m + 1) * y.val := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel ha.2]
    rw [hpow] at hm1
    have hfin := hm1.trans (by simpa [one_mul] using hord.mul_right y.val)
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at hfin
    exact hfin.symm

private def proj3 (m : ℕ) (ν : Fin (3 ^ (m + 1)) → ℚ) (r : Fin (3 ^ m)) : ℚ :=
  ν ⟨r.val, by have := r.isLt; rw [pow_succ]; omega⟩ +
  ν ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ +
  ν ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩

private theorem proj3_liftMap3_20d (m : ℕ) (μ : Fin (3 ^ (m + 1)) → ℚ) :
    proj3 (m + 1) (liftMap3 (m + 1) μ) = liftMap3 m (proj3 m μ) := by
  funext y
  have hm1 : 1 ≤ m + 1 := by omega
  have hord : ord3 (m + 2) = ord3 (m + 1) * 3 := ord3_succ_20d hm1
  have hproj_sum : ∀ f : Fin (3 ^ (m + 2)) → ℚ,
      proj3 (m + 1) f y = ∑ q : Fin 3,
        f ⟨y.val + q.val * 3 ^ (m + 1), by
          have := y.isLt; have := q.isLt
          have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := pow_succ 3 (m + 1); nlinarith⟩ := by
    intro f; rw [Fin.sum_univ_three]; unfold proj3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
  rw [hproj_sum]
  unfold liftMap3
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.Icc 1 (ord3 (m + 2)),
      (∑ q : Fin 3,
        if (2 ^ a * (y.val + q.val * 3 ^ (m + 1))) % 3 = 1 then
          (2 : ℚ) ^ (ord3 (m + 2) - a) *
            μ (pullbackPre3 (m + 1) a
              ⟨y.val + q.val * 3 ^ (m + 1), by
                have := y.isLt; have := q.isLt
                have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := pow_succ 3 (m + 1); nlinarith⟩)
        else 0) =
      if (2 ^ a * y.val) % 3 = 1 then
        (2 : ℚ) ^ (ord3 (m + 2) - a) * proj3 m μ (pullbackPre3 m a y)
      else 0 := by
    intro a _
    have hmod3 : ∀ q : Fin 3, (2 ^ a * (y.val + q.val * 3 ^ (m + 1))) % 3 = (2 ^ a * y.val) % 3 := by
      intro q
      have h3 : 3 ∣ 2 ^ a * q.val * 3 ^ (m + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have heq : 2 ^ a * (y.val + q.val * 3 ^ (m + 1)) = 2 ^ a * y.val + 2 ^ a * q.val * 3 ^ (m + 1) := by ring
      rw [heq]; obtain ⟨c, hc⟩ := h3; rw [hc, Nat.add_mul_mod_self_left]
    simp_rw [hmod3]
    by_cases hc : (2 ^ a * y.val) % 3 = 1
    · simp only [hc, ↓reduceIte, ← Finset.mul_sum]
      refine congrArg _ ?_
      set r := pullbackPre3 m a y
      have hdiv3 : 3 * r.val + 1 = (2 ^ a * y.val) % 3 ^ (m + 1) := by
        have h1 : (2 ^ a * y.val % 3 ^ (m + 1)) % 3 = 1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hc
        dsimp [r, pullbackPre3]; omega
      set q0 := ((2 ^ a * y.val) / 3 ^ (m + 1)) % 3
      have hpre_eq : ∀ q : Fin 3,
          pullbackPre3 (m + 1) a
            ⟨y.val + q.val * 3 ^ (m + 1), by
              have := y.isLt; have := q.isLt
              have hpow : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := pow_succ 3 (m + 1); nlinarith⟩ =
          ⟨r.val + ((q0 + 2 ^ a * q.val) % 3) * 3 ^ m, by
            have := r.isLt; have hlt : (q0 + 2 ^ a * q.val) % 3 < 3 := Nat.mod_lt _ (by decide)
            have hpow : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m; nlinarith⟩ := by
        intro q
        apply Fin.ext; dsimp [pullbackPre3]
        have hdiv := Nat.div_add_mod (2 ^ a * y.val) (3 ^ (m + 1))
        set k := (2 ^ a * y.val) / 3 ^ (m + 1)
        have hbig : 2 ^ a * (y.val + q.val * 3 ^ (m + 1)) =
            (2 ^ a * y.val % 3 ^ (m + 1)) + (k + 2 ^ a * q.val) * 3 ^ (m + 1) := by
          have h1 : 2 ^ a * (y.val + q.val * 3 ^ (m + 1)) = 2 ^ a * y.val + 2 ^ a * q.val * 3 ^ (m + 1) := by ring
          have h2 : (k + 2 ^ a * q.val) * 3 ^ (m + 1) = 3 ^ (m + 1) * k + 2 ^ a * q.val * 3 ^ (m + 1) := by ring
          omega
        have hmod_big : (2 ^ a * (y.val + q.val * 3 ^ (m + 1))) % 3 ^ (m + 2) =
            (2 ^ a * y.val % 3 ^ (m + 1)) + ((k + 2 ^ a * q.val) % 3) * 3 ^ (m + 1) := by
          rw [hbig]
          have hd := Nat.div_add_mod (k + 2 ^ a * q.val) 3
          have hlt1 : 2 ^ a * y.val % 3 ^ (m + 1) < 3 ^ (m + 1) := Nat.mod_lt _ (by positivity)
          have hlt2 : (k + 2 ^ a * q.val) % 3 < 3 := Nat.mod_lt _ (by decide)
          have hsplit : (2 ^ a * y.val % 3 ^ (m + 1)) + (k + 2 ^ a * q.val) * 3 ^ (m + 1) =
              ((2 ^ a * y.val % 3 ^ (m + 1)) + ((k + 2 ^ a * q.val) % 3) * 3 ^ (m + 1)) +
                ((k + 2 ^ a * q.val) / 3) * 3 ^ (m + 2) := by
            have hpow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
            rw [hpow3]
            have : (k + 2 ^ a * q.val) * 3 ^ (m + 1) =
                ((k + 2 ^ a * q.val) % 3) * 3 ^ (m + 1) + ((k + 2 ^ a * q.val) / 3) * (3 * 3 ^ (m + 1)) := by
              nlinarith
            linarith
          rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
          have hpow3 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by rw [pow_succ']
          nlinarith
        have hq0_mod : (k + 2 ^ a * q.val) % 3 = (q0 + 2 ^ a * q.val) % 3 := by
          dsimp [q0, k]; omega
        rw [hmod_big, hq0_mod, ← hdiv3]
        have hpow_m1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
        rw [hpow_m1]
        have hdist : ((q0 + 2 ^ a * q.val) % 3) * (3 * 3 ^ m) =
            3 * (((q0 + 2 ^ a * q.val) % 3) * 3 ^ m) := by ring
        have hnum : (3 * r.val + 1 + ((q0 + 2 ^ a * q.val) % 3) * (3 * 3 ^ m) - 1) =
            3 * (r.val + ((q0 + 2 ^ a * q.val) % 3) * 3 ^ m) := by omega
        rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
      simp_rw [hpre_eq]
      have hbij3 : ∑ q : Fin 3,
          μ ⟨r.val + ((q0 + 2 ^ a * q.val) % 3) * 3 ^ m, by
            have := r.isLt; have hlt : (q0 + 2 ^ a * q.val) % 3 < 3 := Nat.mod_lt _ (by decide)
            rw [pow_succ]; nlinarith⟩ =
          ∑ t : Fin 3, μ ⟨r.val + t.val * 3 ^ m, by have := r.isLt; have := t.isLt; rw [pow_succ]; nlinarith⟩ := by
        let f3 : Fin 3 → Fin 3 := fun q => ⟨(q0 + 2 ^ a * q.val) % 3, Nat.mod_lt _ (by decide)⟩
        have hinj : Function.Injective f3 := by
          intro q₁ q₂ heq
          have hval := congrArg Fin.val heq
          dsimp [f3] at hval
          have hmod : 2 ^ a * q₁.val ≡ 2 ^ a * q₂.val [MOD 3] :=
            Nat.ModEq.add_left_cancel' q0 hval
          have hcop : Nat.Coprime (2 ^ a) 3 := (by decide : Nat.Coprime 2 3).pow_left a
          have hq := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at hq
          exact Fin.ext hq
        have hbij := (Finite.injective_iff_bijective (f := f3)).mp hinj
        exact Fintype.sum_bijective f3 hbij _ _ (fun _ => rfl)
      rw [hbij3, Fin.sum_univ_three]
      unfold proj3
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
    · simp [hc]
  rw [Finset.sum_congr rfl hinner, hord, sum_Icc_mul_20d (ord3 (m + 1)) 3 (ord3_pos_20d _), Finset.sum_comm]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have h2ord : 2 ^ ord3 (m + 1) ≡ 1 [MOD 3 ^ (m + 1)] := two_pow_ord3_modEq_20d hm1
  have hper_mod3 : ∀ t : Fin 3, (2 ^ (j + t.val * ord3 (m + 1)) * y.val) % 3 = (2 ^ j * y.val) % 3 := by
    intro t
    have hpow : 2 ^ (j + t.val * ord3 (m + 1)) = 2 ^ j * (2 ^ ord3 (m + 1)) ^ t.val := by
      rw [pow_add, mul_comm t.val _, pow_mul]
    rw [hpow]
    have h1 : (2 ^ ord3 (m + 1)) ^ t.val ≡ 1 [MOD 3] := by
      simpa using (h2ord.of_dvd (dvd_pow_self 3 (by omega))).pow t.val
    have h2 : 2 ^ j * (2 ^ ord3 (m + 1)) ^ t.val * y.val ≡ 2 ^ j * 1 * y.val [MOD 3] :=
      (h1.mul_left _).mul_right _
    simpa [Nat.ModEq] using h2
  have hper_pre : ∀ t : Fin 3,
      pullbackPre3 m (j + t.val * ord3 (m + 1)) y = pullbackPre3 m j y := by
    intro t
    apply Fin.ext; dsimp [pullbackPre3]
    have hpow : 2 ^ (j + t.val * ord3 (m + 1)) = 2 ^ j * (2 ^ ord3 (m + 1)) ^ t.val := by
      rw [pow_add, mul_comm t.val _, pow_mul]
    rw [hpow]
    have h1 : (2 ^ ord3 (m + 1)) ^ t.val ≡ 1 [MOD 3 ^ (m + 1)] := by
      simpa using h2ord.pow t.val
    have h2 : 2 ^ j * (2 ^ ord3 (m + 1)) ^ t.val * y.val ≡ 2 ^ j * 1 * y.val [MOD 3 ^ (m + 1)] :=
      (h1.mul_left _).mul_right _
    rw [mul_one] at h2
    change ((2 ^ j * (2 ^ ord3 (m + 1)) ^ t.val * y.val % 3 ^ (m + 1)) - 1) / 3 =
      ((2 ^ j * y.val % 3 ^ (m + 1)) - 1) / 3
    rw [h2]
  simp_rw [hper_mod3, hper_pre]
  by_cases hc : (2 ^ j * y.val) % 3 = 1
  · simp only [hc, ↓reduceIte, ← Finset.sum_mul]
    have hpow_eq : ∀ t : Fin 3,
        (2 : ℚ) ^ (ord3 (m + 1) * 3 - (j + t.val * ord3 (m + 1))) =
          (2 : ℚ) ^ (ord3 (m + 1) - j) * (2 : ℚ) ^ (ord3 (m + 1) * (3 - 1 - t.val)) := by
      intro t; have ht := t.isLt; rw [← pow_add]; congr 1
      have h1 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
      rcases h1 with h | h | h <;> (rw [h]; omega)
    simp_rw [hpow_eq, ← Finset.mul_sum]
    rw [sum_step_collapse_factor_20d (ord3 (m + 1)) 3 (ord3_pos_20d _)]
    have hden1 : (2 : ℚ) ^ (ord3 (m + 1) * 3) - 1 ≠ 0 := by
      rw [← hord]; exact ne_of_gt (denom_ord3_pos_20d (m + 2))
    have hden0 : (2 : ℚ) ^ ord3 (m + 1) - 1 ≠ 0 := ne_of_gt (denom_ord3_pos_20d (m + 1))
    field_simp [hden1, hden0]
  · simp [hc]

private theorem taoMu_one_explicit (y : Fin (3 ^ 1)) :
    taoMu 1 y = if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 := by
  unfold taoMu liftMap3
  have hord : ord3 1 = 2 := by decide
  rw [hord]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hy : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by have := y.isLt; omega
  rcases hy with h | h | h <;> simp [h, taoMu] <;> norm_num

private theorem taoMu_projective_20d (m : ℕ) (r : Fin (3 ^ m)) :
    proj3 m (taoMu (m + 1)) r = taoMu m r := by
  induction m with
  | zero =>
    have hr : r.val = 0 := by have := r.isLt; omega
    unfold proj3
    simp only [hr, zero_add, pow_zero, mul_one]
    rw [taoMu_one_explicit, taoMu_one_explicit, taoMu_one_explicit]
    simp [taoMu]; norm_num
  | succ m ih =>
    have hfun : proj3 m (taoMu (m + 1)) = taoMu m := funext ih
    change proj3 (m + 1) (liftMap3 (m + 1) (taoMu (m + 1))) r = liftMap3 m (taoMu m) r
    rw [proj3_liftMap3_20d, hfun]

private theorem taoMu_prob_dist_20d (m : ℕ) :
    (∀ y : Fin (3 ^ m), 0 ≤ taoMu m y) ∧ ∑ y : Fin (3 ^ m), taoMu m y = 1 := by
  induction m with
  | zero =>
    constructor
    · intro y; simp [taoMu]
    · simp [taoMu]
  | succ m ih =>
    constructor
    · intro y
      unfold taoMu liftMap3
      refine div_nonneg (Finset.sum_nonneg fun a _ => ?_) (denom_ord3_pos_20d (m + 1)).le
      split_ifs
      · exact mul_nonneg (by positivity) (ih.1 _)
      · exact le_rfl
    · rw [sum_fin_pow_succ_20d 3 m (by decide)]
      have hinner : ∀ r : Fin (3 ^ m),
          (∑ q : Fin 3, taoMu (m + 1)
            ⟨r.val + q.val * 3 ^ m, by have := r.isLt; have := q.isLt; rw [pow_succ]; nlinarith⟩) =
          taoMu m r := by
        intro r
        rw [Fin.sum_univ_three]
        simpa [proj3] using taoMu_projective_20d m r
      simp_rw [hinner]
      exact ih.2

private theorem taoMu_zero_of_dvd_three_20d {m : ℕ} (y : Fin (3 ^ (m + 1))) (h3 : 3 ∣ y.val) :
    taoMu (m + 1) y = 0 := by
  unfold taoMu liftMap3
  rw [Finset.sum_eq_zero, zero_div]
  intro a _
  have h0 : (2 ^ a * y.val) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3 _)
  simp [h0]

private theorem two_pow_mul_mod_three_eq_one_iff_20d (a y : ℕ) :
    (2 ^ a * y) % 3 = 1 ↔ (y % 3 = 1 ∧ a % 2 = 0) ∨ (y % 3 = 2 ∧ a % 2 = 1) := by
  have h2pow : 2 ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
  rw [Nat.mul_mod, h2pow]
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases hy with hy | hy | hy <;> simp [ha, hy]

private theorem sum_stepW3_mod2_20d (m r : ℕ) (hr : r < 2) :
    (∑ a ∈ (Finset.Icc 1 (ord3 (m + 1))).filter (fun a => a % 2 = r),
      (2 : ℚ) ^ (ord3 (m + 1) - a)) / ((2 : ℚ) ^ ord3 (m + 1) - 1) =
    if r = 0 then 1 / 3 else 2 / 3 := by
  have hord : ord3 (m + 1) = 2 * 3 ^ m := rfl
  rw [hord, sum_pow_two_residue_mod_20d 2 (3 ^ m) r (by decide) hr]
  have hden : (2 : ℚ) ^ (2 * 3 ^ m) - 1 ≠ 0 := ne_of_gt (denom_ord3_pos_20d (m + 1))
  have hr01 : r = 0 ∨ r = 1 := by omega
  rcases hr01 with rfl | rfl <;> (simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; field_simp [hden]; norm_num)

private theorem taoMu_l2_exp_decay_20d {m : ℕ} (hm : 1 ≤ m) :
    ∑ y : Fin (3 ^ m), (taoMu m y) ^ 2 ≤ (5 / 9 : ℚ) ^ m := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ∑ y : Fin (3 ^ (k + 1)), (taoMu (k + 1) y) ^ 2 ≤
        (5 / 9 : ℚ) * ∑ x : Fin (3 ^ k), (taoMu k x) ^ 2 := by
    intro k _
    let stepW : ℕ → ℚ := fun a => (2 : ℚ) ^ (ord3 (k + 1) - a) / ((2 : ℚ) ^ ord3 (k + 1) - 1)
    have hpt : ∀ y : Fin (3 ^ (k + 1)),
        (taoMu (k + 1) y) ^ 2 ≤
          (if y.val % 3 = 0 then 0 else if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) *
            ∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
              if (2 ^ a * y.val) % 3 = 1 then
                stepW a * (taoMu k (pullbackPre3 k a y)) ^ 2
              else 0 := by
      intro y
      by_cases h0 : y.val % 3 = 0
      · rw [taoMu_zero_of_dvd_three_20d y (Nat.dvd_of_mod_eq_zero h0)]; simp [h0]
      · have hy_eq : taoMu (k + 1) y =
            ∑ a ∈ (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1),
              stepW a * taoMu k (pullbackPre3 k a y) := by
          change liftMap3 k (taoMu k) y = _
          unfold liftMap3; rw [Finset.sum_div, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs
          · dsimp [stepW]; rw [mul_div_right_comm]
          · simp
        have hcs := weighted_sq_le_20d
          ((Finset.Icc 1 (ord3 (k + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1))
          stepW (fun a => taoMu k (pullbackPre3 k a y))
          (fun a _ => div_nonneg (by positivity) (denom_ord3_pos_20d (k + 1)).le)
        have hsum_w :
            ∑ a ∈ (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1), stepW a =
              if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ) := by
          have hy12 : y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
          rcases hy12 with h1 | h2
          · simp only [h1, ↓reduceIte]
            have hfilt :
                (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1) =
                  (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => a % 2 = 0) := by
              ext a; simp only [Finset.mem_filter, two_pow_mul_mod_three_eq_one_iff_20d, h1]; simp
            rw [hfilt]; dsimp [stepW]; rw [← Finset.sum_div]
            simpa using sum_stepW3_mod2_20d k 0 (by decide)
          · simp only [h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
            have hfilt :
                (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => (2 ^ a * y.val) % 3 = 1) =
                  (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => a % 2 = 1) := by
              ext a; simp only [Finset.mem_filter, two_pow_mul_mod_three_eq_one_iff_20d, h2]; simp
            rw [hfilt]; dsimp [stepW]; rw [← Finset.sum_div]
            simpa using sum_stepW3_mod2_20d k 1 (by decide)
        rw [hy_eq, ← hsum_w, ← Finset.sum_filter]; simp only [h0, ↓reduceIte]; exact hcs
    calc ∑ y : Fin (3 ^ (k + 1)), (taoMu (k + 1) y) ^ 2
        ≤ ∑ y : Fin (3 ^ (k + 1)),
            (if y.val % 3 = 0 then 0 else if y.val % 3 = 1 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) *
              ∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
                if (2 ^ a * y.val) % 3 = 1 then stepW a * (taoMu k (pullbackPre3 k a y)) ^ 2 else 0 :=
          Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
            (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW a *
              (∑ y : Fin (3 ^ (k + 1)),
                if (2 ^ a * y.val) % 3 = 1 then (taoMu k (pullbackPre3 k a y)) ^ 2 else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hcond : (2 ^ a * y.val) % 3 = 1
          · simp only [hcond, ↓reduceIte]
            rcases (two_pow_mul_mod_three_eq_one_iff_20d a y.val).mp hcond with ⟨hy1, ha0⟩ | ⟨hy2, ha1⟩
            · simp [hy1, ha0, mul_assoc]
            · have ha0 : a % 2 ≠ 0 := by omega
              simp [hy2, ha0, mul_assoc]
          · simp [hcond]
      _ = ∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
            (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW a *
              (∑ x : Fin (3 ^ k), (taoMu k x) ^ 2) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          refine congrArg _ ?_
          rw [pullback_bijection3_20d ha (fun y => (taoMu k (pullbackPre3 k a y)) ^ 2)]
          refine Finset.sum_congr rfl fun x _ => by rw [pullbackPre3_pullbackImg3_20d ha]
      _ = (∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
            (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW a) *
            (∑ x : Fin (3 ^ k), (taoMu k x) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = (5 / 9 : ℚ) * ∑ x : Fin (3 ^ k), (taoMu k x) ^ 2 := by
          refine congrArg (· * _) ?_
          have hsplit :
              ∑ a ∈ Finset.Icc 1 (ord3 (k + 1)),
                (if a % 2 = 0 then (1 / 3 : ℚ) else (2 / 3 : ℚ)) * stepW a =
              (1 / 3 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => a % 2 = 0), stepW a) +
              (2 / 3 : ℚ) * (∑ a ∈ (Finset.Icc 1 (ord3 (k + 1))).filter (fun a => a % 2 = 1), stepW a) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
          rw [hsplit]
          dsimp [stepW]
          rw [← Finset.sum_div, ← Finset.sum_div]
          rw [sum_stepW3_mod2_20d k 0 (by decide), sum_stepW3_mod2_20d k 1 (by decide)]
          norm_num
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero =>
    have h1 : ∀ y : Fin 3, taoMu 1 y = if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 :=
      taoMu_one_explicit
    change ∑ y : Fin 3, (taoMu 1 y) ^ 2 ≤ (5 / 9 : ℚ) ^ 1
    simp_rw [h1]; rw [Fin.sum_univ_three]; norm_num
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    calc ∑ y : Fin (3 ^ (k + 2)), (taoMu (k + 2) y) ^ 2
        ≤ (5 / 9 : ℚ) * ∑ x : Fin (3 ^ (k + 1)), (taoMu (k + 1) x) ^ 2 := hstep (k + 1) hk1
      _ ≤ (5 / 9 : ℚ) * (5 / 9 : ℚ) ^ (k + 1) := mul_le_mul_of_nonneg_left (ih hk1) (by norm_num)
      _ = (5 / 9 : ℚ) ^ (k + 2) := by ring

/-! ### Character identities, `fourierSqNorm`, Projection Compatibility & Tao Eq. (6.1) -/

private theorem e3_zero_20d (m : ℕ) : e3 m 0 = 1 := by unfold e3; simp

private theorem e3_add_20d (m a b : ℕ) : e3 m (a + b) = e3 m a * e3 m b := by
  unfold e3; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem e3_pow_period_20d (m k : ℕ) : e3 m (k * 3 ^ m) = 1 := by
  unfold e3
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have harg : 2 * Real.pi * Complex.I * ((k * 3 ^ m : ℕ) : ℂ) / (3 ^ m : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [h3ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem e3_modEq_20d {m a b : ℕ} (h : a ≡ b [MOD 3 ^ m]) : e3 m a = e3 m b := by
  have hmod : ∀ n : ℕ, e3 m n = e3 m (n % 3 ^ m) := by
    intro n
    have hdiv := Nat.mod_add_div n (3 ^ m)
    conv_lhs => rw [← hdiv, mul_comm (3 ^ m) (n / 3 ^ m)]
    rw [e3_add_20d, e3_pow_period_20d, mul_one]
  rw [hmod a, hmod b, h]

private theorem e3_succ_three_mul_20d (m k : ℕ) : e3 (m + 1) (3 * k) = e3 m k := by
  unfold e3; congr 1
  have h3ne : (3 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  push_cast; rw [pow_succ]; field_simp [h3ne]

private theorem norm_e3_20d (m k : ℕ) : ‖e3 m k‖ = 1 := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem e3_re_im_20d (m k : ℕ) :
    (e3 m k).re = Real.cos (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) ∧
    (e3 m k).im = Real.sin (2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ)) := by
  unfold e3
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (3 ^ m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (3 ^ m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem conj_e3_20d (m k : ℕ) :
    starRingEnd ℂ (e3 m k) = e3 m (3 ^ m - k % 3 ^ m) := by
  have hlt : k % 3 ^ m < 3 ^ m := Nat.mod_lt k (by positivity)
  have h1 : e3 m k = e3 m (k % 3 ^ m) := e3_modEq_20d (Nat.mod_modEq k (3 ^ m)).symm
  rw [h1]
  have hmul : e3 m (k % 3 ^ m) * e3 m (3 ^ m - k % 3 ^ m) = 1 := by
    rw [← e3_add_20d, Nat.add_sub_of_le (le_of_lt hlt)]
    simpa using e3_pow_period_20d m 1
  have hconj_mul : e3 m (k % 3 ^ m) * starRingEnd ℂ (e3 m (k % 3 ^ m)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_20d]; norm_num
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hconj_mul.trans hmul.symm)

private theorem inv2_mul_two_modEq_20d (m a : ℕ) : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := by
  unfold inv2; rw [← mul_pow]
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  have hbase : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by omega
  rw [hbase]
  simpa [one_pow] using (by simp [Nat.ModEq] : 3 ^ m + 1 ≡ 1 [MOD 3 ^ m]).pow a

private theorem inv2_modEq_two_pow_sub_20d {m a : ℕ} (hm : 1 ≤ m)
    (ha : a ∈ Finset.Icc 1 (ord3 m)) :
    inv2 m a ≡ 2 ^ (ord3 m - a) [MOD 3 ^ m] := by
  simp only [Finset.mem_Icc] at ha
  have h1 : 2 ^ a * inv2 m a ≡ 1 [MOD 3 ^ m] := inv2_mul_two_modEq_20d m a
  have h2 : 2 ^ a * 2 ^ (ord3 m - a) ≡ 1 [MOD 3 ^ m] := by
    rw [← pow_add, Nat.add_sub_of_le ha.2]; exact two_pow_ord3_modEq_20d hm
  have hcop : Nat.Coprime (2 ^ a) (3 ^ m) := (by decide : Nat.Coprime 2 3).pow _ _
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm (h1.trans h2.symm)

private theorem not_dvd_three_inv2_mul {m a ξ : ℕ} (hm : 1 ≤ m) (hξ : ¬ (3 ∣ ξ)) :
    ¬ (3 ∣ inv2 m a * ξ) := by
  intro hdvd
  have hmul : 2 ^ a * inv2 m a ≡ 1 [MOD 3] :=
    (inv2_mul_two_modEq_20d m a).of_dvd (dvd_pow_self 3 (by omega))
  have hdvd3 : 3 ∣ 2 ^ a * inv2 m a * ξ := by
    rw [mul_assoc]; exact dvd_mul_of_dvd_right hdvd _
  have hmod0 : (2 ^ a * inv2 m a * ξ) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd3
  have hmodξ : 2 ^ a * inv2 m a * ξ ≡ ξ [MOD 3] := by simpa [one_mul] using hmul.mul_right ξ
  rw [Nat.ModEq, hmod0] at hmodξ
  exact hξ (Nat.dvd_of_mod_eq_zero hmodξ.symm)

/-- **Pillar 1.0 — Exact Bridge Between `fourierMu`, `fourierCos`, `fourierSin`, `fourierSqNorm`,
Periodicity & Conjugate Symmetry:**
For EVERY `m ξ : ℕ`:
1. `(fourierMu m ξ).re = fourierCos m ξ` and `(fourierMu m ξ).im = fourierSin m ξ`,
2. `‖fourierMu m ξ‖ ^ 2 = fourierSqNorm m ξ`,
3. `fourierMu m ξ = fourierMu m (ξ % 3 ^ m)` and `fourierSqNorm m ξ = fourierSqNorm m (ξ % 3 ^ m)`,
4. Conjugate symmetry: `fourierSqNorm m (3 ^ m - ξ % 3 ^ m) = fourierSqNorm m ξ`. -/
theorem tao_fourier_sq_norm_eq (m ξ : ℕ) :
    ((fourierMu m ξ).re = fourierCos m ξ ∧ (fourierMu m ξ).im = fourierSin m ξ) ∧
    ‖fourierMu m ξ‖ ^ 2 = fourierSqNorm m ξ ∧
    (fourierMu m ξ = fourierMu m (ξ % 3 ^ m) ∧ fourierSqNorm m ξ = fourierSqNorm m (ξ % 3 ^ m)) ∧
    fourierSqNorm m (3 ^ m - ξ % 3 ^ m) = fourierSqNorm m ξ := by
  have hre_fn : ∀ n η : ℕ, (fourierMu n η).re = fourierCos n η := by
    intro n η
    unfold fourierMu fourierCos; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrat : (taoMu n y : ℂ) = ((taoMu n y : ℝ) : ℂ) := by norm_cast
    rw [hrat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        (e3_re_im_20d n (η * y.val)).1]
  have him_fn : ∀ n η : ℕ, (fourierMu n η).im = fourierSin n η := by
    intro n η
    unfold fourierMu fourierSin; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hrat : (taoMu n y : ℂ) = ((taoMu n y : ℝ) : ℂ) := by norm_cast
    rw [hrat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        (e3_re_im_20d n (η * y.val)).2]
  have hsq : ∀ n η : ℕ, ‖fourierMu n η‖ ^ 2 = fourierSqNorm n η := by
    intro n η
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_fn n η, him_fn n η, fourierSqNorm]
    ring
  have hper : fourierMu m ξ = fourierMu m (ξ % 3 ^ m) := by
    unfold fourierMu
    refine Finset.sum_congr rfl fun y _ => ?_
    refine congrArg _ ?_
    exact e3_modEq_20d ((Nat.mod_modEq ξ (3 ^ m)).symm.mul_right y.val)
  have hper_sq : fourierSqNorm m ξ = fourierSqNorm m (ξ % 3 ^ m) := by
    rw [← hsq, ← hsq, hper]
  have hconj : starRingEnd ℂ (fourierMu m ξ) = fourierMu m (3 ^ m - ξ % 3 ^ m) := by
    unfold fourierMu
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul]
    have hrat : starRingEnd ℂ (taoMu m y : ℂ) = (taoMu m y : ℂ) := by
      have h : (taoMu m y : ℂ) = ((taoMu m y : ℝ) : ℂ) := by norm_cast
      rw [h, Complex.conj_ofReal]
    rw [hrat, conj_e3_20d]
    refine congrArg _ ?_
    have hlt : ξ % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
    have hsum : (ξ * y.val) + (3 ^ m - ξ % 3 ^ m) * y.val ≡ 0 [MOD 3 ^ m] := by
      have h1 : ξ * y.val ≡ (ξ % 3 ^ m) * y.val [MOD 3 ^ m] := (Nat.mod_modEq _ _).symm.mul_right _
      have h2 := h1.add_right ((3 ^ m - ξ % 3 ^ m) * y.val)
      have h3 : (ξ % 3 ^ m) * y.val + (3 ^ m - ξ % 3 ^ m) * y.val = 3 ^ m * y.val := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [h3] at h2
      exact h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    have hsum2 : (ξ * y.val) + (3 ^ m - (ξ * y.val) % 3 ^ m) ≡ 0 [MOD 3 ^ m] := by
      have hlt2 : (ξ * y.val) % 3 ^ m < 3 ^ m := Nat.mod_lt _ (by positivity)
      have h1 : ξ * y.val ≡ (ξ * y.val) % 3 ^ m [MOD 3 ^ m] := (Nat.mod_modEq _ _).symm
      have h2 := h1.add_right (3 ^ m - (ξ * y.val) % 3 ^ m)
      rw [Nat.add_sub_of_le (le_of_lt hlt2)] at h2
      exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    exact e3_modEq_20d (Nat.ModEq.add_left_cancel' (ξ * y.val) (hsum2.trans hsum.symm))
  have hconj_sq : fourierSqNorm m (3 ^ m - ξ % 3 ^ m) = fourierSqNorm m ξ := by
    rw [← hsq, ← hsq, ← hconj, Complex.norm_conj]
  exact ⟨⟨hre_fn m ξ, him_fn m ξ⟩, hsq m ξ, ⟨hper, hper_sq⟩, hconj_sq⟩

/-- **Pillar 1.0b — Fourier Projection Compatibility, Normalization & Tao (2022) Eq. (6.1) Recursion:**
For EVERY `m ≥ 1` and `ξ : ℕ`:
1. `fourierMu (m + 1) (3 * ξ) = fourierMu m ξ` and `fourierMu m 0 = 1`,
2. Exact Tao (2022) Equation (6.1) recursion:
   `fourierMu (m + 1) ξ = (1 / (2 ^ ord3 (m + 1) - 1)) * ∑ a ∈ Icc 1 (ord3 (m + 1)), 2 ^ (ord3 (m + 1) - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) * fourierMu m (inv2 (m + 1) a * ξ)`. -/
theorem tao_fourier_projection_and_recursion {m : ℕ} (hm : 1 ≤ m) (ξ : ℕ) :
    fourierMu (m + 1) (3 * ξ) = fourierMu m ξ ∧
    fourierMu m 0 = 1 ∧
    fourierMu (m + 1) ξ =
      (1 / ((2 : ℂ) ^ ord3 (m + 1) - 1)) *
        ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
          (2 : ℂ) ^ (ord3 (m + 1) - a) *
            e3 (m + 1) (inv2 (m + 1) a * ξ) *
            fourierMu m (inv2 (m + 1) a * ξ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fourierMu
    rw [sum_fin_pow_succ_20d 3 m (by decide)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he_eq : ∀ q : Fin 3,
        e3 (m + 1) (3 * ξ * (r.val + q.val * 3 ^ m)) = e3 m (ξ * r.val) := by
      intro q
      rw [mul_assoc, e3_succ_three_mul_20d]
      apply e3_modEq_20d
      have hmod : ξ * (r.val + q.val * 3 ^ m) = ξ * r.val + (ξ * q.val) * 3 ^ m := by ring
      rw [hmod]
      exact (Nat.ModEq.add_left (ξ * r.val) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))).trans
        (by simp [Nat.ModEq])
    simp_rw [he_eq, ← Finset.sum_mul, Fin.sum_univ_three]
    have hproj := taoMu_projective_20d m r
    have hprojC :
        (taoMu (m + 1) ⟨r.val + 0 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) +
        (taoMu (m + 1) ⟨r.val + 1 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) +
        (taoMu (m + 1) ⟨r.val + 2 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : ℂ) =
        (taoMu m r : ℂ) := by
      have h0 : (⟨r.val + 0 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : Fin (3 ^ (m + 1))) =
          ⟨r.val, by have := r.isLt; rw [pow_succ]; omega⟩ := by apply Fin.ext; simp
      have h1 : (⟨r.val + 1 * 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ : Fin (3 ^ (m + 1))) =
          ⟨r.val + 3 ^ m, by have := r.isLt; rw [pow_succ]; omega⟩ := by apply Fin.ext; simp
      rw [h0, h1]; exact_mod_cast hproj
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; rw [hprojC]
  · unfold fourierMu
    simp_rw [zero_mul, e3_zero_20d, mul_one]
    exact_mod_cast (taoMu_prob_dist_20d m).2
  · have hm1 : 1 ≤ m + 1 := by omega
    unfold fourierMu
    have hterm : ∀ y : Fin (3 ^ (m + 1)),
        (taoMu (m + 1) y : ℂ) * e3 (m + 1) (ξ * y.val) =
          (1 / ((2 : ℂ) ^ ord3 (m + 1) - 1)) *
            ∑ a ∈ Finset.Icc 1 (ord3 (m + 1)),
              (2 : ℂ) ^ (ord3 (m + 1) - a) *
                (if (2 ^ a * y.val) % 3 = 1 then
                  (taoMu m (pullbackPre3 m a y) : ℂ) * e3 (m + 1) (ξ * y.val)
                else 0) := by
      intro y
      change (liftMap3 m (taoMu m) y : ℂ) * e3 (m + 1) (ξ * y.val) = _
      unfold liftMap3
      push_cast
      rw [div_eq_mul_inv, mul_comm _ (((2 : ℂ) ^ ord3 (m + 1) - 1)⁻¹), mul_assoc, one_div]
      refine congrArg _ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    simp_rw [hterm, ← Finset.mul_sum]
    refine congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.mul_sum, pullback_bijection3_20d (R := ℂ) ha
      (fun y => (taoMu m (pullbackPre3 m a y) : ℂ) * e3 (m + 1) (ξ * y.val)), mul_assoc]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pullbackPre3_pullbackImg3_20d ha]
    have he_img :
        e3 (m + 1) (ξ * (pullbackImg3 m a x).val) =
          e3 (m + 1) (inv2 (m + 1) a * ξ) * e3 m (inv2 (m + 1) a * ξ * x.val) := by
      have hinv := inv2_modEq_two_pow_sub_20d hm1 ha
      have hmod1 : ξ * (pullbackImg3 m a x).val ≡
          inv2 (m + 1) a * ξ * (3 * x.val + 1) [MOD 3 ^ (m + 1)] := by
        dsimp [pullbackImg3]
        have h1 : ξ * ((2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) % 3 ^ (m + 1)) ≡
            ξ * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
          (Nat.mod_modEq _ _).mul_left ξ
        have h2 : ξ * (2 ^ (ord3 (m + 1) - a) * (3 * x.val + 1)) =
            2 ^ (ord3 (m + 1) - a) * (ξ * (3 * x.val + 1)) := by ring
        have h3 : 2 ^ (ord3 (m + 1) - a) * (ξ * (3 * x.val + 1)) ≡
            inv2 (m + 1) a * (ξ * (3 * x.val + 1)) [MOD 3 ^ (m + 1)] :=
          hinv.symm.mul_right _
        have h4 : inv2 (m + 1) a * (ξ * (3 * x.val + 1)) =
            inv2 (m + 1) a * ξ * (3 * x.val + 1) := by ring
        rw [h2] at h1; rw [h4] at h3; exact h1.trans h3
      rw [e3_modEq_20d hmod1]
      have hsplit : inv2 (m + 1) a * ξ * (3 * x.val + 1) =
          inv2 (m + 1) a * ξ + 3 * (inv2 (m + 1) a * ξ * x.val) := by ring
      rw [hsplit, e3_add_20d, e3_succ_three_mul_20d]
    rw [he_img]; ring

/-- **Pillar 1.1 — Monotone Primitive Fourier Decay (`M_{m+1} ≤ M_m`):**
Using Tao (2022) Eq. (6.1) and the triangle inequality (with `3 ∤ ξ → 3 ∤ inv2 (m + 1) a * ξ`):
1. One-step propagation: for every `m ≥ 1` and `B ≥ 0`, any uniform primitive bound
   `∀ η, ¬ (3 ∣ η) → ‖fourierMu m η‖ ≤ B` propagates to `m + 1`.
2. All-level propagation: for every base level `m₀ ≥ 1` and `B ≥ 0`, any uniform primitive bound
   at `m₀` propagates to ALL `m ≥ m₀` and ALL `ξ` with `¬ (3 ∣ ξ)`.
3. Squared-norm form: for every `m₀ ≥ 1` and `C ≥ 0`, any uniform primitive bound
   `∀ η, ¬ (3 ∣ η) → fourierSqNorm m₀ η ≤ C` propagates to ALL `m ≥ m₀` and ALL `3 ∤ ξ`. -/
theorem tao_fourier_primitive_monotone_decay :
    (∀ {m : ℕ}, 1 ≤ m → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m η‖ ≤ B) →
      (∀ ξ : ℕ, ¬ (3 ∣ ξ) → ‖fourierMu (m + 1) ξ‖ ≤ B)) ∧
    (∀ {m₀ : ℕ}, 1 ≤ m₀ → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m₀ η‖ ≤ B) →
      (∀ {m : ℕ}, m₀ ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → ‖fourierMu m ξ‖ ≤ B)) ∧
    (∀ {m₀ : ℕ}, 1 ≤ m₀ → ∀ {C : ℝ}, 0 ≤ C →
      (∀ η : ℕ, ¬ (3 ∣ η) → fourierSqNorm m₀ η ≤ C) →
      (∀ {m : ℕ}, m₀ ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → fourierSqNorm m ξ ≤ C)) := by
  have hstep : ∀ {m : ℕ}, 1 ≤ m → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m η‖ ≤ B) →
      (∀ ξ : ℕ, ¬ (3 ∣ ξ) → ‖fourierMu (m + 1) ξ‖ ≤ B) := by
    intro m hm B _ hbound ξ hξ
    rw [(tao_fourier_projection_and_recursion hm ξ).2.2]
    set L := ord3 (m + 1)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by
      exact_mod_cast denom_ord3_pos_20d (m + 1)
    have hden_norm : ‖(1 / ((2 : ℂ) ^ L - 1))‖ = 1 / ((2 : ℝ) ^ L - 1) := by
      have hreal : ((2 : ℂ) ^ L - 1) = (((2 : ℝ) ^ L - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [one_div, norm_inv, hreal, Complex.norm_real, Real.norm_of_nonneg hden_pos.le, one_div]
    have hsum_pow : ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) = (2 : ℝ) ^ L - 1 := by
      exact_mod_cast sum_pow_two_Icc_20d L
    calc ‖(1 / ((2 : ℂ) ^ L - 1)) *
            ∑ a ∈ Finset.Icc 1 L,
              (2 : ℂ) ^ (L - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) *
                fourierMu m (inv2 (m + 1) a * ξ)‖
        = (1 / ((2 : ℝ) ^ L - 1)) *
            ‖∑ a ∈ Finset.Icc 1 L,
              (2 : ℂ) ^ (L - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) *
                fourierMu m (inv2 (m + 1) a * ξ)‖ := by rw [norm_mul, hden_norm]
      _ ≤ (1 / ((2 : ℝ) ^ L - 1)) *
            ∑ a ∈ Finset.Icc 1 L,
              ‖(2 : ℂ) ^ (L - a) * e3 (m + 1) (inv2 (m + 1) a * ξ) *
                fourierMu m (inv2 (m + 1) a * ξ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / ((2 : ℝ) ^ L - 1)) * ∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a) * B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
          rw [norm_mul, norm_mul, norm_e3_20d, mul_one]
          have h2norm : ‖(2 : ℂ) ^ (L - a)‖ = (2 : ℝ) ^ (L - a) := by
            rw [norm_pow]; norm_num
          rw [h2norm]
          exact mul_le_mul_of_nonneg_left
            (hbound (inv2 (m + 1) a * ξ) (not_dvd_three_inv2_mul (by omega) hξ)) (by positivity)
      _ = (1 / ((2 : ℝ) ^ L - 1)) * ((∑ a ∈ Finset.Icc 1 L, (2 : ℝ) ^ (L - a)) * B) := by
          rw [Finset.sum_mul]
      _ = B := by rw [hsum_pow]; field_simp [ne_of_gt hden_pos]
  have hall : ∀ {m₀ : ℕ}, 1 ≤ m₀ → ∀ {B : ℝ}, 0 ≤ B →
      (∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m₀ η‖ ≤ B) →
      (∀ {m : ℕ}, m₀ ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → ‖fourierMu m ξ‖ ≤ B) := by
    intro m₀ hm₀ B hB hbase m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = m₀ + k := ⟨m - m₀, by omega⟩
    clear hm
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact hstep (by omega) hB ih
  refine ⟨hstep, hall, ?_⟩
  intro m₀ hm₀ C hC hbase m hm ξ hξ
  have hnorm_base : ∀ η : ℕ, ¬ (3 ∣ η) → ‖fourierMu m₀ η‖ ≤ Real.sqrt C := by
    intro η hη
    have hsq : ‖fourierMu m₀ η‖ ^ 2 ≤ C := by
      rw [(tao_fourier_sq_norm_eq m₀ η).2.1]; exact hbase η hη
    calc ‖fourierMu m₀ η‖ = Real.sqrt (‖fourierMu m₀ η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt C := Real.sqrt_le_sqrt hsq
  have hnorm := hall hm₀ (Real.sqrt_nonneg C) hnorm_base hm ξ hξ
  rw [← (tao_fourier_sq_norm_eq m ξ).2.1]
  calc ‖fourierMu m ξ‖ ^ 2 ≤ (Real.sqrt C) ^ 2 := by nlinarith [norm_nonneg (fourierMu m ξ)]
    _ = C := Real.sq_sqrt hC

private theorem fourierSqNorm_one_exact {ξ : ℕ} (hξ : ¬ (3 ∣ ξ)) :
    fourierSqNorm 1 ξ = 1 / 3 := by
  rw [← (tao_fourier_sq_norm_eq 1 ξ).2.1, (tao_fourier_sq_norm_eq 1 ξ).2.2.1.1]
  have hmod12 : ξ % 3 ^ 1 = 1 ∨ ξ % 3 ^ 1 = 2 := by
    have hlt : ξ % 3 < 3 := Nat.mod_lt ξ (by decide)
    have hne : ξ % 3 ≠ 0 := fun h => hξ (Nat.dvd_of_mod_eq_zero h)
    simpa using (by omega : ξ % 3 = 1 ∨ ξ % 3 = 2)
  have hnorm1 : ‖fourierMu 1 1‖ ^ 2 = 1 / 3 := by
    rw [(tao_fourier_sq_norm_eq 1 1).2.1]
    unfold fourierSqNorm fourierCos fourierSin
    have h1 : ∀ y : Fin 3, taoMu 1 y = if y.val = 0 then 0 else if y.val = 1 then 1 / 3 else 2 / 3 :=
      taoMu_one_explicit
    change (∑ y : Fin 3, (taoMu 1 y : ℝ) * Real.cos (2 * Real.pi * ((1 * y.val : ℕ) : ℝ) / (3 ^ 1 : ℝ))) ^ 2 +
      (∑ y : Fin 3, (taoMu 1 y : ℝ) * Real.sin (2 * Real.pi * ((1 * y.val : ℕ) : ℝ) / (3 ^ 1 : ℝ))) ^ 2 = 1 / 3
    simp_rw [h1]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, ↓reduceIte,
      OfNat.ofNat_ne_zero, Rat.cast_zero, zero_mul, zero_add, Nat.cast_one, pow_one]
    have h13 : ((if (1 : ℕ) = 0 then (0 : ℚ) else 1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
    have h23 : ((if (2 : ℕ) = 1 then (1 / 3 : ℚ) else 2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
    have hcos1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hcos2 : Real.cos (2 * Real.pi * ((1 * 2 : ℕ) : ℝ) / 3) = -(1 / 2) := by
      have : 2 * Real.pi * ((1 * 2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
    have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    have hsin2 : Real.sin (2 * Real.pi * ((1 * 2 : ℕ) : ℝ) / 3) = -(Real.sqrt 3 / 2) := by
      have : 2 * Real.pi * ((1 * 2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    rw [h13, h23, hcos1, hcos2, hsin1, hsin2]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  rcases hmod12 with h1 | h2
  · rw [h1]; exact hnorm1
  · rw [h2]
    have hconj := (tao_fourier_sq_norm_eq 1 1).2.2.2
    have hsub : 3 ^ 1 - 1 % 3 ^ 1 = 2 := by decide
    rw [hsub] at hconj
    rw [(tao_fourier_sq_norm_eq 1 2).2.1, hconj, ← (tao_fourier_sq_norm_eq 1 1).2.1]
    exact hnorm1

/-- **Pillar 1.2 Flagship — Exact Uniform Quantitative Spectral Gap (`≤ 1 / √3` for ALL `m ≥ 1`
and ALL `3 ^ m ∤ ξ`) & Exact Sharpness at `ξ = 3 ^ (m - 1)`:**
1. For EVERY `m ≥ 1` and EVERY `ξ : ℕ` with `¬ (3 ^ m ∣ ξ)`:
   `fourierSqNorm m ξ ≤ 1 / 3` AND `‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 3`.
2. Sharpness: for EVERY `m ≥ 1`, `¬ (3 ^ m ∣ 3 ^ (m - 1))`,
   `fourierSqNorm m (3 ^ (m - 1)) = 1 / 3`, AND `‖fourierMu m (3 ^ (m - 1))‖ = 1 / Real.sqrt 3`. -/
theorem tao_fourier_uniform_one_over_sqrt_three :
    (∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ^ m ∣ ξ) →
      fourierSqNorm m ξ ≤ 1 / 3 ∧ ‖fourierMu m ξ‖ ≤ 1 / Real.sqrt 3) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      ¬ (3 ^ m ∣ 3 ^ (m - 1)) ∧
      fourierSqNorm m (3 ^ (m - 1)) = 1 / 3 ∧
      ‖fourierMu m (3 ^ (m - 1))‖ = 1 / Real.sqrt 3) := by
  have hprim : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → fourierSqNorm m ξ ≤ 1 / 3 := by
    intro m hm ξ hξ
    exact tao_fourier_primitive_monotone_decay.2.2 (m₀ := 1) le_rfl (by norm_num)
      (fun η hη => le_of_eq (fourierSqNorm_one_exact hη)) hm ξ hξ
  have hgen : ∀ m : ℕ, 1 ≤ m → ∀ ξ : ℕ, ¬ (3 ^ m ∣ ξ) → fourierSqNorm m ξ ≤ 1 / 3 := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ ξ hndvd
      by_cases h3 : 3 ∣ ξ
      · rcases m with _ | m'
        · exact absurd (by simpa using h3) hndvd
        · obtain ⟨η, rfl⟩ := h3
          have hndvd' : ¬ (3 ^ (m' + 1) ∣ η) := by
            intro h
            apply hndvd
            rw [pow_succ']
            exact mul_dvd_mul_left 3 h
          rw [← (tao_fourier_sq_norm_eq (m' + 2) (3 * η)).2.1,
              (tao_fourier_projection_and_recursion (m := m' + 1) (by omega) η).1,
              (tao_fourier_sq_norm_eq (m' + 1) η).2.1]
          exact ih (by omega) η hndvd'
      · exact hprim (by omega) ξ h3
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  constructor
  · intro m hm ξ hndvd
    have hsq := hgen m hm ξ hndvd
    refine ⟨hsq, ?_⟩
    have hnorm_sq : ‖fourierMu m ξ‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
      rw [(tao_fourier_sq_norm_eq m ξ).2.1, hinv_sq]; exact hsq
    nlinarith [norm_nonneg (fourierMu m ξ), div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hsqrt3_pos.le]
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hndvd : ¬ (3 ^ (k + 1) ∣ 3 ^ k) := by
      intro h
      have hle := Nat.le_of_dvd (by positivity) h
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      have hpos : 0 < 3 ^ k := by positivity
      omega
    have hproj_pow : ∀ j : ℕ, fourierMu (j + 1) (3 ^ j) = fourierMu 1 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', (tao_fourier_projection_and_recursion (m := j + 1) (by omega) (3 ^ j)).1]
        exact ih
    have hsq : fourierSqNorm (k + 1) (3 ^ k) = 1 / 3 := by
      rw [← (tao_fourier_sq_norm_eq (k + 1) (3 ^ k)).2.1, hproj_pow k,
          (tao_fourier_sq_norm_eq 1 1).2.1]
      exact fourierSqNorm_one_exact (by decide)
    have hnorm : ‖fourierMu (k + 1) (3 ^ k)‖ = 1 / Real.sqrt 3 := by
      have h1 : ‖fourierMu (k + 1) (3 ^ k)‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
        rw [(tao_fourier_sq_norm_eq (k + 1) (3 ^ k)).2.1, hsq, hinv_sq]
      nlinarith [norm_nonneg (fourierMu (k + 1) (3 ^ k)),
        div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hsqrt3_pos.le]
    exact ⟨hndvd, hsq, hnorm⟩

/-! ### Exact Algebraic Trigonometric Enclosures & Strict Drops at `m = 2` (`≤ 1 / 7`) and `m = 3` (`≤ 1 / 15`) -/

private theorem cubic_strict_mono_half {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    (hlt : 4 * x ^ 3 - 3 * x < 4 * y ^ 3 - 3 * y) : x < y := by
  by_contra hnot
  have hge : y ≤ x := not_lt.mp hnot
  have hfac : (4 * x ^ 3 - 3 * x) - (4 * y ^ 3 - 3 * y) =
      (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := by ring
  have hquad : 0 ≤ 4 * (x ^ 2 + x * y + y ^ 2) - 3 := by nlinarith
  have hnn : 0 ≤ (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - 3) := mul_nonneg (by linarith) hquad
  linarith

private theorem cos_pi_div_nine_cubic_and_bounds :
    8 * Real.cos (Real.pi / 9) ^ 3 - 6 * Real.cos (Real.pi / 9) - 1 = 0 ∧
    (939692 / 1000000 : ℝ) < Real.cos (Real.pi / 9) ∧
    Real.cos (Real.pi / 9) < (939693 / 1000000 : ℝ) := by
  set c := Real.cos (Real.pi / 9)
  have h3 : Real.cos (3 * (Real.pi / 9)) = 1 / 2 := by
    rw [show (3 : ℝ) * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hcub : 8 * c ^ 3 - 6 * c - 1 = 0 := by
    have htri := Real.cos_three_mul (Real.pi / 9)
    rw [h3] at htri; dsimp [c]; linarith
  have hc_gt_half : (1 / 2 : ℝ) < c := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  have hlo : (939692 / 1000000 : ℝ) < c :=
    cubic_strict_mono_half (by norm_num) (le_of_lt hc_gt_half) (by linarith [hcub])
  have hhi : c < (939693 / 1000000 : ℝ) :=
    cubic_strict_mono_half (le_of_lt hc_gt_half) (by norm_num) (by linarith [hcub])
  exact ⟨hcub, hlo, hhi⟩

private def mu2NumNat (x : ℕ) : ℕ :=
  match x with
  | 1 => 8 | 2 => 16 | 4 => 11 | 5 => 4 | 7 => 2 | 8 => 22 | _ => 0

private def mu2Num (y : Fin 9) : ℕ := mu2NumNat y.val

private def mu2PullSum (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu2PullSum y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (6 - (k + 1)) *
          (let pre := ((2 ^ (k + 1) * y % 9) - 1) / 3
           if pre = 0 then 0 else if pre = 1 then 1 else 2)
      else 0

private def checkMu2All : ℕ → Bool
  | 0 => true
  | k + 1 => (mu2PullSum k 6 == 3 * mu2NumNat k) && checkMu2All k

private theorem checkMu2All_9 : checkMu2All 9 = true := by decide

private theorem taoMu_two_explicit (y : Fin 9) :
    taoMu 2 y = (mu2Num y : ℚ) / 63 := by
  have hsum_eq : ∀ n : ℕ,
      (∑ a ∈ Finset.Icc 1 n,
        if (2 ^ a * y.val) % 3 = 1 then
          2 ^ (6 - a) *
            (let pre := ((2 ^ a * y.val % 9) - 1) / 3
             if pre = 0 then 0 else if pre = 1 then 1 else 2)
        else 0) = mu2PullSum y.val n := by
    intro n
    induction n with
    | zero => simp [mu2PullSum]
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, mu2PullSum, Nat.add_comm]
  have hcheck : ∀ n : ℕ, checkMu2All n = true → ∀ k < n, mu2PullSum k 6 = 3 * mu2NumNat k := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro h k hk
      simp only [checkMu2All, Bool.and_eq_true, beq_iff_eq] at h
      by_cases hkn : k = n
      · rw [hkn]; exact h.1
      · exact ih h.2 k (by omega)
  change liftMap3 1 (taoMu 1) y = _
  unfold liftMap3
  have hord : ord3 2 = 6 := by decide
  rw [hord]
  have hterm : ∀ a ∈ Finset.Icc 1 6,
      (if (2 ^ a * y.val) % 3 = 1 then
        (2 : ℚ) ^ (6 - a) * taoMu 1 (pullbackPre3 1 a y)
      else 0) =
      ((if (2 ^ a * y.val) % 3 = 1 then
        2 ^ (6 - a) *
          (let pre := ((2 ^ a * y.val % 9) - 1) / 3
           if pre = 0 then 0 else if pre = 1 then 1 else 2)
      else 0 : ℕ) : ℚ) / 3 := by
    intro a _
    split_ifs with h1
    · rw [taoMu_one_explicit]; dsimp only [pullbackPre3]
      change (2 : ℚ) ^ (6 - a) * (if ((2 ^ a * y.val % 9) - 1) / 3 = 0 then 0
        else if ((2 ^ a * y.val % 9) - 1) / 3 = 1 then 1 / 3 else 2 / 3) = _
      split_ifs <;> (push_cast; ring)
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum_eq 6,
      hcheck 9 checkMu2All_9 y.val y.isLt]
  push_cast
  have hden : (2 : ℚ) ^ 6 - 1 = 63 := by norm_num
  rw [hden]; simp [mu2Num]

private theorem fourierSqNorm_two_primitive {ξ : ℕ} (hξ : ¬ (3 ∣ ξ)) :
    fourierSqNorm 2 ξ ≤ 1 / 7 := by
  rw [(tao_fourier_sq_norm_eq 2 ξ).2.2.1.2]
  have hcases : ξ % 9 = 1 ∨ ξ % 9 = 2 ∨ ξ % 9 = 4 ∨ ξ % 9 = 5 ∨ ξ % 9 = 7 ∨ ξ % 9 = 8 := by
    have hlt : ξ % 9 < 9 := Nat.mod_lt ξ (by decide)
    have h3 : (ξ % 9) % 3 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact fun h => hξ (Nat.dvd_of_mod_eq_zero h)
    omega
  have h54 : fourierSqNorm 2 5 = fourierSqNorm 2 4 := by
    simpa using (tao_fourier_sq_norm_eq 2 4).2.2.2
  have h72 : fourierSqNorm 2 7 = fourierSqNorm 2 2 := by
    simpa using (tao_fourier_sq_norm_eq 2 2).2.2.2
  have h81 : fourierSqNorm 2 8 = fourierSqNorm 2 1 := by
    simpa using (tao_fourier_sq_norm_eq 2 1).2.2.2
  have hcore : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 4 → fourierSqNorm 2 k ≤ 1 / 7 := by
    set c := Real.cos (Real.pi / 9)
    set s := Real.sin (Real.pi / 9)
    obtain ⟨hcub, hclo, hchi⟩ := cos_pi_div_nine_cubic_and_bounds
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Real.pi / 9)
    have hc1 : Real.cos (2 * Real.pi / 9) = 2 * c ^ 2 - 1 := by
      rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.cos_two_mul]
    have hs1 : Real.sin (2 * Real.pi / 9) = 2 * s * c := by
      rw [show 2 * Real.pi / 9 = 2 * (Real.pi / 9) by ring, Real.sin_two_mul]
    have hc2 : Real.cos (4 * Real.pi / 9) = 1 + c - 2 * c ^ 2 := by
      rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.cos_two_mul, hc1]
      linear_combination c * hcub
    have hs2 : Real.sin (4 * Real.pi / 9) = s * (1 + 2 * c) := by
      rw [show 4 * Real.pi / 9 = 2 * (2 * Real.pi / 9) by ring, Real.sin_two_mul, hs1, hc1]
      linear_combination s * hcub
    have hc4 : Real.cos (8 * Real.pi / 9) = -c := by
      rw [show 8 * Real.pi / 9 = Real.pi - Real.pi / 9 by ring, Real.cos_pi_sub]
    have hs4 : Real.sin (8 * Real.pi / 9) = s := by
      rw [show 8 * Real.pi / 9 = Real.pi - Real.pi / 9 by ring, Real.sin_pi_sub]
    have hcs_tab : ∀ n : ℕ,
        (Real.cos (2 * Real.pi * (n : ℝ) / 9) = Real.cos (2 * Real.pi * ((n % 9 : ℕ) : ℝ) / 9)) ∧
        (Real.sin (2 * Real.pi * (n : ℝ) / 9) = Real.sin (2 * Real.pi * ((n % 9 : ℕ) : ℝ) / 9)) := by
      intro n
      have hdiv := Nat.mod_add_div n 9
      have harg : 2 * Real.pi * (n : ℝ) / 9 =
          2 * Real.pi * ((n % 9 : ℕ) : ℝ) / 9 + (n / 9 : ℕ) * (2 * Real.pi) := by
        have hcast : (n : ℝ) = ((n % 9 : ℕ) : ℝ) + 9 * ((n / 9 : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        rw [hcast]; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      exact ⟨rfl, rfl⟩
    have hcos_sym : ∀ j : ℕ, j < 9 →
        Real.cos (2 * Real.pi * ((9 - j : ℕ) : ℝ) / 9) = Real.cos (2 * Real.pi * (j : ℝ) / 9) ∧
        Real.sin (2 * Real.pi * ((9 - j : ℕ) : ℝ) / 9) = -Real.sin (2 * Real.pi * (j : ℝ) / 9) := by
      intro j hj
      have harg : 2 * Real.pi * ((9 - j : ℕ) : ℝ) / 9 =
          2 * Real.pi - 2 * Real.pi * (j : ℝ) / 9 := by
        have hcast : ((9 - j : ℕ) : ℝ) = 9 - (j : ℝ) := by exact_mod_cast Nat.cast_sub (le_of_lt hj)
        rw [hcast]; ring
      rw [harg, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      exact ⟨rfl, rfl⟩
    have hc1' : Real.cos (2 * Real.pi * (1 : ℝ) / 9) = 2 * c ^ 2 - 1 := by
      simpa [show 2 * Real.pi * (1 : ℝ) / 9 = 2 * Real.pi / 9 by ring] using hc1
    have hs1' : Real.sin (2 * Real.pi * (1 : ℝ) / 9) = 2 * s * c := by
      simpa [show 2 * Real.pi * (1 : ℝ) / 9 = 2 * Real.pi / 9 by ring] using hs1
    have hc2' : Real.cos (2 * Real.pi * (2 : ℝ) / 9) = 1 + c - 2 * c ^ 2 := by
      simpa [show 2 * Real.pi * (2 : ℝ) / 9 = 4 * Real.pi / 9 by ring] using hc2
    have hs2' : Real.sin (2 * Real.pi * (2 : ℝ) / 9) = s * (1 + 2 * c) := by
      simpa [show 2 * Real.pi * (2 : ℝ) / 9 = 4 * Real.pi / 9 by ring] using hs2
    have hc4' : Real.cos (2 * Real.pi * (4 : ℝ) / 9) = -c := by
      simpa [show 2 * Real.pi * (4 : ℝ) / 9 = 8 * Real.pi / 9 by ring] using hc4
    have hs4' : Real.sin (2 * Real.pi * (4 : ℝ) / 9) = s := by
      simpa [show 2 * Real.pi * (4 : ℝ) / 9 = 8 * Real.pi / 9 by ring] using hs4
    have hc5' : Real.cos (2 * Real.pi * (5 : ℝ) / 9) = -c := by
      have := (hcos_sym 4 (by decide)).1; simpa [show 9 - 4 = 5 by decide, hc4'] using this
    have hs5' : Real.sin (2 * Real.pi * (5 : ℝ) / 9) = -s := by
      have := (hcos_sym 4 (by decide)).2; simpa [show 9 - 4 = 5 by decide, hs4'] using this
    have hc7' : Real.cos (2 * Real.pi * (7 : ℝ) / 9) = 1 + c - 2 * c ^ 2 := by
      have := (hcos_sym 2 (by decide)).1; simpa [show 9 - 2 = 7 by decide, hc2'] using this
    have hs7' : Real.sin (2 * Real.pi * (7 : ℝ) / 9) = -(s * (1 + 2 * c)) := by
      have := (hcos_sym 2 (by decide)).2; simpa [show 9 - 2 = 7 by decide, hs2'] using this
    have hc8' : Real.cos (2 * Real.pi * (8 : ℝ) / 9) = 2 * c ^ 2 - 1 := by
      have := (hcos_sym 1 (by decide)).1; simpa [show 9 - 1 = 8 by decide, hc1] using this
    have hs8' : Real.sin (2 * Real.pi * (8 : ℝ) / 9) = -(2 * s * c) := by
      have := (hcos_sym 1 (by decide)).2; simpa [show 9 - 1 = 8 by decide, hs1] using this
    have hsum9 : ∀ f : Fin 9 → ℝ,
        ∑ y : Fin 9, f y = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
      intro f
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
      have h3 : Fin.succ (2 : Fin 8) = 3 := rfl
      have h4 : Fin.succ (3 : Fin 8) = 4 := rfl
      have h5 : Fin.succ (4 : Fin 8) = 5 := rfl
      have h6 : Fin.succ (5 : Fin 8) = 6 := rfl
      have h7 : Fin.succ (6 : Fin 8) = 7 := rfl
      have h8 : Fin.succ (7 : Fin 8) = 8 := rfl
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3, h4, h5, h6, h7, h8]
      ring
    have hv3 : (3 : Fin 9).val = 3 := rfl
    have hv4 : (4 : Fin 9).val = 4 := rfl
    have hv5 : (5 : Fin 9).val = 5 := rfl
    have hv6 : (6 : Fin 9).val = 6 := rfl
    have hv7 : (7 : Fin 9).val = 7 := rfl
    have hv8 : (8 : Fin 9).val = 8 := rfl
    have hfc_expand : ∀ k : ℕ,
        fourierCos 2 k =
          (8 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 1) % 9 : ℕ) : ℝ) / 9) +
          (16 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 2) % 9 : ℕ) : ℝ) / 9) +
          (11 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 4) % 9 : ℕ) : ℝ) / 9) +
          (4 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 5) % 9 : ℕ) : ℝ) / 9) +
          (2 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 7) % 9 : ℕ) : ℝ) / 9) +
          (22 / 63 : ℝ) * Real.cos (2 * Real.pi * (((k * 8) % 9 : ℕ) : ℝ) / 9) := by
      intro k
      unfold fourierCos
      change ∑ y : Fin 9, (taoMu 2 y : ℝ) * Real.cos (2 * Real.pi * ((k * y.val : ℕ) : ℝ) / (3 ^ 2 : ℝ)) = _
      have hterm : ∀ y : Fin 9,
          (taoMu 2 y : ℝ) * Real.cos (2 * Real.pi * ((k * y.val : ℕ) : ℝ) / (3 ^ 2 : ℝ)) =
            ((mu2Num y : ℝ) / 63) * Real.cos (2 * Real.pi * (((k * y.val) % 9 : ℕ) : ℝ) / 9) := by
        intro y
        rw [taoMu_two_explicit y, show (3 : ℝ) ^ 2 = 9 by norm_num, (hcs_tab (k * y.val)).1]
        push_cast; rfl
      rw [Finset.sum_congr rfl fun y _ => hterm y, hsum9]
      simp only [mu2Num, mu2NumNat, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, hv4, hv5, hv6, hv7, hv8,
        Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, Nat.cast_ofNat]
    have hfs_expand : ∀ k : ℕ,
        fourierSin 2 k =
          (8 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 1) % 9 : ℕ) : ℝ) / 9) +
          (16 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 2) % 9 : ℕ) : ℝ) / 9) +
          (11 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 4) % 9 : ℕ) : ℝ) / 9) +
          (4 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 5) % 9 : ℕ) : ℝ) / 9) +
          (2 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 7) % 9 : ℕ) : ℝ) / 9) +
          (22 / 63 : ℝ) * Real.sin (2 * Real.pi * (((k * 8) % 9 : ℕ) : ℝ) / 9) := by
      intro k
      unfold fourierSin
      change ∑ y : Fin 9, (taoMu 2 y : ℝ) * Real.sin (2 * Real.pi * ((k * y.val : ℕ) : ℝ) / (3 ^ 2 : ℝ)) = _
      have hterm : ∀ y : Fin 9,
          (taoMu 2 y : ℝ) * Real.sin (2 * Real.pi * ((k * y.val : ℕ) : ℝ) / (3 ^ 2 : ℝ)) =
            ((mu2Num y : ℝ) / 63) * Real.sin (2 * Real.pi * (((k * y.val) % 9 : ℕ) : ℝ) / 9) := by
        intro y
        rw [taoMu_two_explicit y, show (3 : ℝ) ^ 2 = 9 by norm_num, (hcs_tab (k * y.val)).2]
        push_cast; rfl
      rw [Finset.sum_congr rfl fun y _ => hterm y, hsum9]
      simp only [mu2Num, mu2NumNat, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3, hv4, hv5, hv6, hv7, hv8,
        Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, Nat.cast_ofNat]
    intro k hk
    unfold fourierSqNorm
    rcases hk with rfl | rfl | rfl
    · rw [hfc_expand 1, hfs_expand 1]
      norm_num only
      rw [hc1', hc2', hc4', hc5', hc7', hc8', hs1', hs2', hs4', hs5', hs7', hs8']
      have hred :
          ((8 / 63 : ℝ) * (2 * c ^ 2 - 1) + 16 / 63 * (1 + c - 2 * c ^ 2) + 11 / 63 * -c +
            4 / 63 * -c + 2 / 63 * (1 + c - 2 * c ^ 2) + 22 / 63 * (2 * c ^ 2 - 1)) ^ 2 +
          ((8 / 63 : ℝ) * (2 * s * c) + 16 / 63 * (s * (1 + 2 * c)) + 11 / 63 * s +
            4 / 63 * -s + 2 / 63 * -(s * (1 + 2 * c)) + 22 / 63 * -(2 * s * c)) ^ 2 =
          (67 + 12 * c - 64 * c ^ 2) / 441 := by
        linear_combination (1 / 9 : ℝ) * hsc + (8 * c + 2) / 441 * hcub
      rw [hred]; nlinarith only [hclo, hchi]
    · rw [hfc_expand 2, hfs_expand 2]
      norm_num only
      rw [hc1', hc2', hc4', hc5', hc7', hc8', hs1', hs2', hs4', hs5', hs7', hs8']
      have hred :
          ((8 / 63 : ℝ) * (1 + c - 2 * c ^ 2) + 16 / 63 * -c + 11 / 63 * (2 * c ^ 2 - 1) +
            4 / 63 * (2 * c ^ 2 - 1) + 2 / 63 * -c + 22 / 63 * (1 + c - 2 * c ^ 2)) ^ 2 +
          ((8 / 63 : ℝ) * (s * (1 + 2 * c)) + 16 / 63 * s + 11 / 63 * -(2 * s * c) +
            4 / 63 * (2 * s * c) + 2 / 63 * -s + 22 / 63 * -(s * (1 + 2 * c))) ^ 2 =
          (15 - 32 * c + 40 * c ^ 2) / 441 := by
        linear_combination (4 / 9 : ℝ) * c ^ 2 * hsc + (-(12 * c) - 10) / 441 * hcub
      rw [hred]; nlinarith only [hclo, hchi]
    · rw [hfc_expand 4, hfs_expand 4]
      norm_num only
      rw [hc1', hc2', hc4', hc5', hc7', hc8', hs1', hs2', hs4', hs5', hs7', hs8']
      have hred :
          ((8 / 63 : ℝ) * -c + 16 / 63 * (2 * c ^ 2 - 1) + 11 / 63 * (1 + c - 2 * c ^ 2) +
            4 / 63 * (1 + c - 2 * c ^ 2) + 2 / 63 * (2 * c ^ 2 - 1) + 22 / 63 * -c) ^ 2 +
          ((8 / 63 : ℝ) * s + 16 / 63 * -(2 * s * c) + 11 / 63 * -(s * (1 + 2 * c)) +
            4 / 63 * (s * (1 + 2 * c)) + 2 / 63 * (2 * s * c) + 22 / 63 * -s) ^ 2 =
          (23 + 20 * c + 24 * c ^ 2) / 441 := by
        linear_combination ((1 + 2 * c) ^ 2 / 9 : ℝ) * hsc + (-(24 * c) - 27) / 441 * hcub
      rw [hred]; nlinarith only [hclo, hchi]
  change fourierSqNorm 2 (ξ % 9) ≤ 1 / 7
  rcases hcases with h | h | h | h | h | h
  · rw [h]; exact hcore 1 (Or.inl rfl)
  · rw [h]; exact hcore 2 (Or.inr (Or.inl rfl))
  · rw [h]; exact hcore 4 (Or.inr (Or.inr rfl))
  · rw [h, h54]; exact hcore 4 (Or.inr (Or.inr rfl))
  · rw [h, h72]; exact hcore 2 (Or.inr (Or.inl rfl))
  · rw [h, h81]; exact hcore 1 (Or.inl rfl)

/-! ### Exact `m = 3` (mod 27) Algebraic Certificate (`fourierSqNorm 3 ξ ≤ 1 / 15`) -/

private def mu3NumNat (y : ℕ) : ℕ :=
  match y with
  | 1 => 9632 | 2 => 19264 | 4 => 5240 | 5 => 8632 | 7 => 2408 | 8 => 10480
  | 10 => 17264 | 11 => 12784 | 13 => 23285 | 14 => 4816 | 16 => 4316 | 17 => 34492
  | 19 => 6392 | 20 => 34528 | 22 => 17246 | 23 => 3196 | 25 => 1598 | 26 => 46570
  | _ => 0

private def mu3Num (y : Fin 27) : ℕ := mu3NumNat y.val

private def mu3PullSum (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    mu3PullSum y k +
      if (2 ^ (k + 1) * y) % 3 = 1 then
        2 ^ (18 - (k + 1)) * mu2NumNat (((2 ^ (k + 1) * y % 27) - 1) / 3)
      else 0

private theorem sum_Icc_eq_mu3PullSum (y : ℕ) (n : ℕ) :
    (∑ a ∈ Finset.Icc 1 n,
      if (2 ^ a * y) % 3 = 1 then
        2 ^ (18 - a) * mu2NumNat (((2 ^ a * y % 27) - 1) / 3)
      else 0) = mu3PullSum y n := by
  induction n with
  | zero => simp [mu3PullSum]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, mu3PullSum, Nat.add_comm]

private def checkMu3All : ℕ → Bool
  | 0 => true
  | k + 1 => (mu3PullSum k 18 == 63 * mu3NumNat k) && checkMu3All k

private theorem checkMu3All_27 : checkMu3All 27 = true := by decide

private theorem taoMu_three_num_eq (y : Fin 27) :
    (∑ a ∈ Finset.Icc 1 18,
      if (2 ^ a * y.val) % 3 = 1 then
        2 ^ (18 - a) * mu2Num (pullbackPre3 2 a y)
      else 0) = 63 * mu3Num y := by
  have hcheck : ∀ n : ℕ, checkMu3All n = true → ∀ k < n, mu3PullSum k 18 = 63 * mu3NumNat k := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro h k hk
      simp only [checkMu3All, Bool.and_eq_true, beq_iff_eq] at h
      by_cases hkn : k = n
      · rw [hkn]; exact h.1
      · exact ih h.2 k (by omega)
  have h1 := hcheck 27 checkMu3All_27 y.val y.isLt
  rw [← sum_Icc_eq_mu3PullSum y.val 18] at h1
  simpa [mu2Num, mu2NumNat, pullbackPre3, mu3Num] using h1

private theorem taoMu_three_explicit (y : Fin 27) :
    taoMu 3 y = (mu3Num y : ℚ) / 262143 := by
  change liftMap3 2 (taoMu 2) y = _
  unfold liftMap3
  have hord : ord3 3 = 18 := by decide
  rw [hord]
  have hterm : ∀ a ∈ Finset.Icc 1 18,
      (if (2 ^ a * y.val) % 3 = 1 then
        (2 : ℚ) ^ (18 - a) * taoMu 2 (pullbackPre3 2 a y)
      else 0) =
      ((if (2 ^ a * y.val) % 3 = 1 then
        2 ^ (18 - a) * mu2Num (pullbackPre3 2 a y)
      else 0 : ℕ) : ℚ) / 63 := by
    intro a _
    split_ifs
    · rw [taoMu_two_explicit]; push_cast; ring
    · simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, taoMu_three_num_eq y]
  push_cast
  have hden : (2 : ℚ) ^ 18 - 1 = 262143 := by norm_num
  rw [hden]; ring

private def z27Half (k : ℕ) : ℤ × ℤ :=
  match k with
  | 0 => (10000, 0) | 1 => (9730, 2306) | 2 => (8936, 4488) | 3 => (7660, 6428)
  | 4 => (5972, 8020) | 5 => (3961, 9182) | 6 => (1736, 9848) | 7 => (-581, 9983)
  | 8 => (-2868, 9579) | 9 => (-5000, 8660) | 10 => (-6862, 7274) | 11 => (-8354, 5495)
  | 12 => (-9396, 3420) | _ => (-9932, 1161)

private def z27 (k : ℕ) : ℤ × ℤ :=
  if k % 27 ≤ 13 then z27Half (k % 27)
  else let p := z27Half (27 - k % 27); (p.1, -p.2)

private noncomputable def z27C (k : ℕ) : ℂ :=
  ⟨((z27 k).1 : ℝ) / 10000, ((z27 k).2 : ℝ) / 10000⟩

private def checkZ27Norm : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide ((z27Half k).1 ^ 2 + (z27Half k).2 ^ 2 ≤ 10000 ^ 2) && checkZ27Norm k

private theorem checkZ27Norm_14 : checkZ27Norm 14 = true := by decide

private theorem z27Half_norm_le (k : Fin 14) :
    (z27Half k.val).1 ^ 2 + (z27Half k.val).2 ^ 2 ≤ 10000 ^ 2 := by
  have hcheck : ∀ n : ℕ, checkZ27Norm n = true →
      ∀ j < n, (z27Half j).1 ^ 2 + (z27Half j).2 ^ 2 ≤ 10000 ^ 2 := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro h j hj
      simp only [checkZ27Norm, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjn : j = n
      · rw [hjn]; exact h.1
      · exact ih h.2 j (by omega)
  exact hcheck 14 checkZ27Norm_14 k.val k.isLt

private def checkZ27Step : ℕ → Bool
  | 0 => true
  | k + 1 =>
    decide (6000 ^ 2 *
        ((97304 * (z27Half k).1 - 23062 * (z27Half k).2 - 100000 * (z27Half (k + 1)).1) ^ 2 +
          (97304 * (z27Half k).2 + 23062 * (z27Half k).1 - 100000 * (z27Half (k + 1)).2) ^ 2) ≤
      (100000 * 10000) ^ 2) && checkZ27Step k

private theorem checkZ27Step_13 : checkZ27Step 13 = true := by decide

private theorem z27Half_step_err (k : Fin 13) :
    6000 ^ 2 *
      ((97304 * (z27Half k.val).1 - 23062 * (z27Half k.val).2 -
          100000 * (z27Half (k.val + 1)).1) ^ 2 +
        (97304 * (z27Half k.val).2 + 23062 * (z27Half k.val).1 -
          100000 * (z27Half (k.val + 1)).2) ^ 2) ≤
    (100000 * 10000) ^ 2 := by
  have hcheck : ∀ n : ℕ, checkZ27Step n = true →
      ∀ j < n, 6000 ^ 2 *
        ((97304 * (z27Half j).1 - 23062 * (z27Half j).2 - 100000 * (z27Half (j + 1)).1) ^ 2 +
          (97304 * (z27Half j).2 + 23062 * (z27Half j).1 - 100000 * (z27Half (j + 1)).2) ^ 2) ≤
        (100000 * 10000) ^ 2 := by
    intro n
    induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro h j hj
      simp only [checkZ27Step, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjn : j = n
      · rw [hjn]; exact h.1
      · exact ih h.2 j (by omega)
  exact hcheck 13 checkZ27Step_13 k.val k.isLt

private def approx3ReAux (ξ : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => approx3ReAux ξ k + (mu3NumNat k : ℤ) * (z27 (ξ * k)).1

private def approx3ImAux (ξ : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => approx3ImAux ξ k + (mu3NumNat k : ℤ) * (z27 (ξ * k)).2

private def approx3Re (ξ : ℕ) : ℤ :=
  ∑ y : Fin 27, (mu3Num y : ℤ) * (z27 (ξ * y.val)).1

private def approx3Im (ξ : ℕ) : ℤ :=
  ∑ y : Fin 27, (mu3Num y : ℤ) * (z27 (ξ * y.val)).2

private theorem approx3Re_eq_aux (ξ : ℕ) : approx3Re ξ = approx3ReAux ξ 27 := by
  unfold approx3Re mu3Num
  rw [Fin.sum_univ_eq_sum_range (fun k => (mu3NumNat k : ℤ) * (z27 (ξ * k)).1)]
  have hgen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (mu3NumNat k : ℤ) * (z27 (ξ * k)).1 = approx3ReAux ξ n := by
    intro n; induction n with
    | zero => simp [approx3ReAux]
    | succ n ih => rw [Finset.sum_range_succ, ih, approx3ReAux]
  exact hgen 27

private theorem approx3Im_eq_aux (ξ : ℕ) : approx3Im ξ = approx3ImAux ξ 27 := by
  unfold approx3Im mu3Num
  rw [Fin.sum_univ_eq_sum_range (fun k => (mu3NumNat k : ℤ) * (z27 (ξ * k)).2)]
  have hgen : ∀ n : ℕ, ∑ k ∈ Finset.range n, (mu3NumNat k : ℤ) * (z27 (ξ * k)).2 = approx3ImAux ξ n := by
    intro n; induction n with
    | zero => simp [approx3ImAux]
    | succ n ih => rw [Finset.sum_range_succ, ih, approx3ImAux]
  exact hgen 27

private theorem approx3_prim_bound_aux :
    ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ).all (fun ξ =>
      decide (200 ^ 2 * ((approx3ReAux ξ 27) ^ 2 + (approx3ImAux ξ 27) ^ 2) ≤
        51 ^ 2 * (262143 * 10000) ^ 2)) = true := by
  decide

private theorem approx3_prim_bound :
    ∀ ξ ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ),
      200 ^ 2 * ((approx3Re ξ) ^ 2 + (approx3Im ξ) ^ 2) ≤ 51 ^ 2 * (262143 * 10000) ^ 2 := by
  intro ξ hξ
  rw [approx3Re_eq_aux, approx3Im_eq_aux]
  have h := List.all_eq_true.mp approx3_prim_bound_aux ξ hξ
  exact of_decide_eq_true h

private theorem fourierSqNorm_three_primitive {ξ : ℕ} (hξ : ¬ (3 ∣ ξ)) :
    fourierSqNorm 3 ξ ≤ 1 / 15 := by
  -- Step 1: pin `e3 3 1` within `1 / 40000` of `z0 = (97304/100000, 23062/100000)`
  set u := Real.cos (Real.pi / 27)
  set v := Real.sin (Real.pi / 27)
  obtain ⟨_, hclo, hchi⟩ := cos_pi_div_nine_cubic_and_bounds
  have hu3 : 4 * u ^ 3 - 3 * u = Real.cos (Real.pi / 9) := by
    have htri := Real.cos_three_mul (Real.pi / 27)
    rw [show (3 : ℝ) * (Real.pi / 27) = Real.pi / 9 by ring] at htri
    exact htri.symm
  have hu_gt_half : (1 / 2 : ℝ) < u := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  have hulo : (993238 / 1000000 : ℝ) < u :=
    cubic_strict_mono_half (by norm_num) (le_of_lt hu_gt_half) (by rw [hu3]; linarith)
  have huhi : u < (993239 / 1000000 : ℝ) :=
    cubic_strict_mono_half (le_of_lt hu_gt_half) (by norm_num) (by rw [hu3]; linarith)
  have hv_nn : 0 ≤ v := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 27); linarith
  have hvlo : (116085 / 1000000 : ℝ) < v := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  have hvhi : v < (116100 / 1000000 : ℝ) := by nlinarith only [hulo, huhi, hv_nn, huv_sq]
  set z0 : ℂ := ⟨(97304 / 100000 : ℝ), (23062 / 100000 : ℝ)⟩
  have he1_re : (e3 3 1).re = 2 * u ^ 2 - 1 := by
    rw [(e3_re_im_20d 3 1).1, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 3 : ℝ) = 2 * (Real.pi / 27) by push_cast; ring,
        Real.cos_two_mul]
  have he1_im : (e3 3 1).im = 2 * u * v := by
    rw [(e3_re_im_20d 3 1).2, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 3 : ℝ) = 2 * (Real.pi / 27) by push_cast; ring,
        Real.sin_two_mul]; ring
  have hz0_err : ‖e3 3 1 - z0‖ ≤ 1 / 40000 := by
    have hx_lo : -(1 / 100000 : ℝ) ≤ (2 * u ^ 2 - 1) - 97304 / 100000 := by nlinarith only [hulo, huhi]
    have hx_hi : (2 * u ^ 2 - 1) - 97304 / 100000 ≤ 1 / 100000 := by nlinarith only [hulo, huhi]
    have hy_lo : -(2 / 100000 : ℝ) ≤ 2 * u * v - 23062 / 100000 := by nlinarith only [hulo, huhi, hvlo, hvhi]
    have hy_hi : 2 * u * v - 23062 / 100000 ≤ 2 / 100000 := by nlinarith only [hulo, huhi, hvlo, hvhi]
    have hsq : ‖e3 3 1 - z0‖ ^ 2 ≤ (1 / 40000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, he1_re, he1_im, z0]
      nlinarith only [hx_lo, hx_hi, hy_lo, hy_hi]
    nlinarith only [hsq, norm_nonneg (e3 3 1 - z0)]
  -- Step 2: inductive error bound for `k ≤ 13`
  have herr_half : ∀ k : ℕ, k ≤ 13 → ‖e3 3 k - z27C k‖ ≤ (k : ℝ) * (1 / 40000 + 1 / 6000) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : z27C 0 = 1 := by
        apply Complex.ext <;> simp [z27C, z27, z27Half]
      rw [e3_zero_20d, h0, sub_self, norm_zero]; norm_num
    | succ k ih =>
      have hk13 : k < 13 := by omega
      have hih := ih (by omega)
      have hz_norm : ‖z27C k‖ ≤ 1 := by
        have hsq : ‖z27C k‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [z27C, z27, Nat.mod_eq_of_lt (by omega : k < 27), show k ≤ 13 by omega, ↓reduceIte]
          have hZ : (((z27Half k).1 : ℝ)) ^ 2 + (((z27Half k).2 : ℝ)) ^ 2 ≤ (10000 : ℝ) ^ 2 := by
            exact_mod_cast z27Half_norm_le ⟨k, by omega⟩
          linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z27C k)]
      have hstep_z : ‖z0 * z27C k - z27C (k + 1)‖ ≤ 1 / 6000 := by
        have hsq : ‖z0 * z27C k - z27C (k + 1)‖ ^ 2 ≤ (1 / 6000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, z0, z27C, z27,
            Nat.mod_eq_of_lt (by omega : k < 27), Nat.mod_eq_of_lt (by omega : k + 1 < 27),
            show k ≤ 13 by omega, show k + 1 ≤ 13 by omega, ↓reduceIte]
          have hZ : (6000 : ℝ) ^ 2 *
              ((97304 * ((z27Half k).1 : ℝ) - 23062 * ((z27Half k).2 : ℝ) -
                  100000 * ((z27Half (k + 1)).1 : ℝ)) ^ 2 +
                (97304 * ((z27Half k).2 : ℝ) + 23062 * ((z27Half k).1 : ℝ) -
                  100000 * ((z27Half (k + 1)).2 : ℝ)) ^ 2) ≤ (100000 * 10000 : ℝ) ^ 2 := by
            exact_mod_cast z27Half_step_err ⟨k, hk13⟩
          have hid :
              (97304 / 100000 * (((z27Half k).1 : ℝ) / 10000) - 23062 / 100000 * (((z27Half k).2 : ℝ) / 10000) -
                ((z27Half (k + 1)).1 : ℝ) / 10000) *
              (97304 / 100000 * (((z27Half k).1 : ℝ) / 10000) - 23062 / 100000 * (((z27Half k).2 : ℝ) / 10000) -
                ((z27Half (k + 1)).1 : ℝ) / 10000) +
              (97304 / 100000 * (((z27Half k).2 : ℝ) / 10000) + 23062 / 100000 * (((z27Half k).1 : ℝ) / 10000) -
                ((z27Half (k + 1)).2 : ℝ) / 10000) *
              (97304 / 100000 * (((z27Half k).2 : ℝ) / 10000) + 23062 / 100000 * (((z27Half k).1 : ℝ) / 10000) -
                ((z27Half (k + 1)).2 : ℝ) / 10000) =
              ((97304 * ((z27Half k).1 : ℝ) - 23062 * ((z27Half k).2 : ℝ) -
                  100000 * ((z27Half (k + 1)).1 : ℝ)) ^ 2 +
                (97304 * ((z27Half k).2 : ℝ) + 23062 * ((z27Half k).1 : ℝ) -
                  100000 * ((z27Half (k + 1)).2 : ℝ)) ^ 2) / (100000 * 10000 : ℝ) ^ 2 := by ring
          rw [hid]
          linarith only [hZ]
        nlinarith only [hsq, norm_nonneg (z0 * z27C k - z27C (k + 1))]
      have hdecomp : e3 3 (k + 1) - z27C (k + 1) =
          e3 3 1 * (e3 3 k - z27C k) + (e3 3 1 - z0) * z27C k + (z0 * z27C k - z27C (k + 1)) := by
        have hadd : e3 3 (k + 1) = e3 3 1 * e3 3 k := by
          rw [show k + 1 = 1 + k by omega, e3_add_20d]
        rw [hadd]; ring
      rw [hdecomp]
      calc ‖e3 3 1 * (e3 3 k - z27C k) + (e3 3 1 - z0) * z27C k + (z0 * z27C k - z27C (k + 1))‖
          ≤ ‖e3 3 1 * (e3 3 k - z27C k) + (e3 3 1 - z0) * z27C k‖ + ‖z0 * z27C k - z27C (k + 1)‖ :=
            norm_add_le _ _
        _ ≤ ‖e3 3 1 * (e3 3 k - z27C k)‖ + ‖(e3 3 1 - z0) * z27C k‖ + ‖z0 * z27C k - z27C (k + 1)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖e3 3 k - z27C k‖ + ‖e3 3 1 - z0‖ * ‖z27C k‖ + ‖z0 * z27C k - z27C (k + 1)‖ := by
            rw [norm_mul, norm_e3_20d, one_mul, norm_mul]
        _ ≤ (k : ℝ) * (1 / 40000 + 1 / 6000) + (1 / 40000) * 1 + 1 / 6000 := by
            have hmul : ‖e3 3 1 - z0‖ * ‖z27C k‖ ≤ (1 / 40000) * 1 :=
              mul_le_mul hz0_err hz_norm (norm_nonneg _) (by norm_num)
            linarith only [hih, hmul, hstep_z]
        _ = ((k + 1 : ℕ) : ℝ) * (1 / 40000 + 1 / 6000) := by push_cast; ring
  -- Step 3: extend error bound `≤ 3 / 1000` to ALL `k : ℕ` via periodicity and conjugation
  have herr_all : ∀ k : ℕ, ‖e3 3 k - z27C k‖ ≤ 3 / 1000 := by
    intro k
    have hmod_e : e3 3 k = e3 3 (k % 27) := e3_modEq_20d (Nat.mod_modEq k 27).symm
    have hmod_z : z27C k = z27C (k % 27) := by simp [z27C, z27]
    rw [hmod_e, hmod_z]
    set r := k % 27
    have hr_lt : r < 27 := Nat.mod_lt k (by decide)
    by_cases hr13 : r ≤ 13
    · have h1 := herr_half r hr13
      have hrR : (r : ℝ) ≤ 13 := by exact_mod_cast hr13
      linarith only [h1, hrR]
    · set j := 27 - r
      have hj13 : j ≤ 13 := by omega
      have hconj_e : e3 3 r = starRingEnd ℂ (e3 3 j) := by
        have h1 := conj_e3_20d 3 j
        have hsub : 3 ^ 3 - j % 3 ^ 3 = r := by
          have : j % 27 = j := Nat.mod_eq_of_lt (by omega)
          change 27 - j % 27 = r; omega
        rw [hsub] at h1; exact h1.symm
      have hconj_z : z27C r = starRingEnd ℂ (z27C j) := by
        apply Complex.ext
        · simp [z27C, z27, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j]
        · simp [z27C, z27, Nat.mod_eq_of_lt hr_lt, hr13, Nat.mod_eq_of_lt (by omega : j < 27), hj13, j, neg_div]
      rw [hconj_e, hconj_z, ← map_sub, Complex.norm_conj]
      have h1 := herr_half j hj13
      have hjR : (j : ℝ) ≤ 13 := by exact_mod_cast hj13
      linarith only [h1, hjR]
  -- Step 4: bound `‖fourierMu 3 k‖` for the 9 primitive representatives `{1, 2, 4, 5, 7, 8, 10, 11, 13}`
  have hrep_bound : ∀ k ∈ ([1, 2, 4, 5, 7, 8, 10, 11, 13] : List ℕ), fourierSqNorm 3 k ≤ 1 / 15 := by
    intro k hk
    let approx : ℂ := ∑ y : Fin 27, (taoMu 3 y : ℂ) * z27C (k * y.val)
    have hdiff : ‖fourierMu 3 k - approx‖ ≤ 3 / 1000 := by
      have hsub : fourierMu 3 k - approx =
          ∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 3 (k * y.val) - z27C (k * y.val)) := by
        unfold fourierMu; dsimp [approx]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsub]
      calc ‖∑ y : Fin 27, (taoMu 3 y : ℂ) * (e3 3 (k * y.val) - z27C (k * y.val))‖
          ≤ ∑ y : Fin 27, ‖(taoMu 3 y : ℂ) * (e3 3 (k * y.val) - z27C (k * y.val))‖ := norm_sum_le _ _
        _ ≤ ∑ y : Fin 27, (taoMu 3 y : ℝ) * (3 / 1000) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul]
            have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
            have hnn : 0 ≤ (taoMu 3 y : ℝ) := by exact_mod_cast (taoMu_prob_dist_20d 3).1 y
            rw [hrat, Complex.norm_real, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (herr_all _) hnn
        _ = (∑ y : Fin 27, (taoMu 3 y : ℝ)) * (3 / 1000) := (Finset.sum_mul _ _ _).symm
        _ = 3 / 1000 := by
            have hsum1 : ∑ y : Fin 27, (taoMu 3 y : ℝ) = 1 := by
              exact_mod_cast (taoMu_prob_dist_20d 3).2
            rw [hsum1, one_mul]
    have happrox_norm : ‖approx‖ ≤ 51 / 200 := by
      have hre : approx.re = (approx3Re k : ℝ) / (262143 * 10000) := by
        dsimp [approx]; rw [Complex.re_sum]
        unfold approx3Re; push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
        rw [hrat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            taoMu_three_explicit y]
        simp only [z27C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        ring
      have him : approx.im = (approx3Im k : ℝ) / (262143 * 10000) := by
        dsimp [approx]; rw [Complex.im_sum]
        unfold approx3Im; push_cast; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hrat : (taoMu 3 y : ℂ) = ((taoMu 3 y : ℝ) : ℂ) := by norm_cast
        rw [hrat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            taoMu_three_explicit y]
        simp only [z27C, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        ring
      have hsq : ‖approx‖ ^ 2 ≤ (51 / 200 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hZ : (200 : ℝ) ^ 2 * ((approx3Re k : ℝ) ^ 2 + (approx3Im k : ℝ) ^ 2) ≤
            51 ^ 2 * (262143 * 10000 : ℝ) ^ 2 := by
          exact_mod_cast approx3_prim_bound k hk
        have hid :
            ((approx3Re k : ℝ) / (262143 * 10000)) * ((approx3Re k : ℝ) / (262143 * 10000)) +
              ((approx3Im k : ℝ) / (262143 * 10000)) * ((approx3Im k : ℝ) / (262143 * 10000)) =
            ((approx3Re k : ℝ) ^ 2 + (approx3Im k : ℝ) ^ 2) / (262143 * 10000 : ℝ) ^ 2 := by ring
        rw [hid]
        linarith only [hZ]
      nlinarith only [hsq, norm_nonneg approx]
    have htot : ‖fourierMu 3 k‖ ≤ 258 / 1000 := by
      have htri : ‖fourierMu 3 k‖ ≤ ‖fourierMu 3 k - approx‖ + ‖approx‖ := by
        calc ‖fourierMu 3 k‖ = ‖(fourierMu 3 k - approx) + approx‖ := by ring_nf
          _ ≤ ‖fourierMu 3 k - approx‖ + ‖approx‖ := norm_add_le _ _
      linarith only [htri, hdiff, happrox_norm]
    rw [← (tao_fourier_sq_norm_eq 3 k).2.1]
    nlinarith only [htot, norm_nonneg (fourierMu 3 k)]
  -- Step 5: reduce arbitrary `3 ∤ ξ` via mod 27 and conjugate symmetry
  rw [(tao_fourier_sq_norm_eq 3 ξ).2.2.1.2]
  set r := ξ % 27
  change fourierSqNorm 3 r ≤ 1 / 15
  have hr_lt : r < 27 := Nat.mod_lt ξ (by decide)
  have hr3 : r % 3 ≠ 0 := by
    dsimp [r]; rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
    exact fun h => hξ (Nat.dvd_of_mod_eq_zero h)
  by_cases hr13 : r ≤ 13
  · apply hrep_bound r
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have hconj : fourierSqNorm 3 r = fourierSqNorm 3 (27 - r) := by
      have h1 := (tao_fourier_sq_norm_eq 3 (27 - r)).2.2.2
      have hsub : 3 ^ 3 - (27 - r) % 3 ^ 3 = r := by
        have : (27 - r) % 27 = 27 - r := Nat.mod_eq_of_lt (by omega)
        change 27 - (27 - r) % 27 = r; omega
      rw [hsub] at h1; exact h1
    rw [hconj]
    apply hrep_bound (27 - r)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Pillar 1.3 Flagship — Strict Primitive Spectral Drop Below `1 / √3` for All `m ≥ 2` and `m ≥ 3`:**
1. For EVERY `m ≥ 2` and EVERY primitive frequency `ξ` (`¬ (3 ∣ ξ)`):
   **`fourierSqNorm m ξ ≤ 1 / 7`** (with `1 / 7 < 1 / 3`, > 2.33× drop in squared norm).
2. For EVERY `m ≥ 3` and EVERY primitive frequency `ξ` (`¬ (3 ∣ ξ)`):
   **`fourierSqNorm m ξ ≤ 1 / 15`** (with `1 / 15 < 1 / 7 < 1 / 3`, 5× drop in squared norm). -/
theorem tao_fourier_m2_and_m3_strict_primitive_drop :
    ((1 / 7 : ℝ) < 1 / 3 ∧
      ∀ {m : ℕ}, 2 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → fourierSqNorm m ξ ≤ 1 / 7) ∧
    ((1 / 15 : ℝ) < 1 / 7 ∧
      ∀ {m : ℕ}, 3 ≤ m → ∀ ξ : ℕ, ¬ (3 ∣ ξ) → fourierSqNorm m ξ ≤ 1 / 15) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · intro m hm ξ hξ
    exact tao_fourier_primitive_monotone_decay.2.2 (m₀ := 2) (by decide) (by norm_num)
      (fun η hη => fourierSqNorm_two_primitive hη) hm ξ hξ
  · intro m hm ξ hξ
    exact tao_fourier_primitive_monotone_decay.2.2 (m₀ := 3) (by decide) (by norm_num)
      (fun η hη => fourierSqNorm_three_primitive hη) hm ξ hξ

end Pillar1SpectralGap

/-!
===============================================================================
SECTION 2: PILLAR 2 — EXACT SYRACUSE CYLINDER AP BIJECTION, EXACT 3-ADIC
PUSHFORWARD MULTIPLICITY LAW & KOREC CYLINDER-ENTROPY CONSERVATION WALL
===============================================================================
-/

section Pillar2SyracusePushforwardAndKorecWall

private theorem syrValVec_length_20d (x K : ℕ) : (syrValVec x K).length = K := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrValVec, syrCValVec, ih]

private theorem syrValSum_eq_vec_sum_20d (x K : ℕ) : syrValSum x K = (syrValVec x K).sum := by
  induction K generalizing x with
  | zero => rfl
  | succ k ih => simp [syrValSum, syrCValSum, syrValVec, syrCValVec, ih]

private theorem syrIter_odd_20d {x : ℕ} (hx : x % 2 = 1) : ∀ k : ℕ, syrIter k x % 2 = 1 := by
  intro k
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (syracuse_val_mod_four_iff hx).2.2.1

private theorem syrVal_pos_20d {x : ℕ} (hx : x % 2 = 1) : 1 ≤ syrVal x :=
  (syracuse_val_mod_four_iff hx).1

private theorem syrValVec_pos_20d {x : ℕ} (hx : x % 2 = 1) (K : ℕ) :
    ∀ a ∈ syrValVec x K, 1 ≤ a := by
  induction K generalizing x with
  | zero => intro a ha; cases ha
  | succ k ih =>
    intro a ha
    simp only [syrValVec, syrCValVec, List.mem_cons] at ha
    rcases ha with rfl | ha'
    · exact syrVal_pos_20d hx
    · exact ih (syracuse_val_mod_four_iff hx).2.2.1 a ha'

private theorem syrIter_add_20d (a b x : ℕ) :
    syrIter (a + b) x = syrIter b (syrIter a x) := by
  induction a generalizing x with
  | zero => simp [syrIter, syrCIter]
  | succ a ih => rw [Nat.succ_add]; exact ih (syr x)

private theorem syrValSum_add_20d (a b x : ℕ) :
    syrValSum x (a + b) = syrValSum x a + syrValSum (syrIter a x) b := by
  induction a generalizing x with
  | zero => simp [syrValSum, syrCValSum, syrIter, syrCIter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [syrValSum, syrCValSum, syrIter, syrCIter, ih (syr x), Nat.add_assoc]

private theorem syrValVec_succ_right_20d (x K : ℕ) :
    syrValVec x (K + 1) = syrValVec x K ++ [syrVal (syrIter K x)] := by
  induction K generalizing x with
  | zero => simp [syrValVec, syrCValVec, syrIter, syrCIter]
  | succ k ih =>
    change syrVal x :: syrValVec (syr x) (k + 1) =
      (syrVal x :: syrValVec (syr x) k) ++ [syrVal (syrIter k (syr x))]
    rw [ih (syr x), List.cons_append]

private theorem syrValVec_prefix_eq_20d {x y K : ℕ} (h : syrValVec x K = syrValVec y K) :
    ∀ j ≤ K, syrValVec x j = syrValVec y j := by
  induction K generalizing x y with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    rw [hj0]
    exact h
  | succ k ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [syrValVec, syrCValVec, List.cons.injEq] at h ⊢
      exact ⟨h.1, ih h.2 j (by omega)⟩

private theorem syrCarry_eq_of_valVec_eq_20d {x y K : ℕ} (h : syrValVec x K = syrValVec y K) :
    syrCarry x K = syrCarry y K := by
  have hpre := syrValVec_prefix_eq_20d h
  have hgen : ∀ j ≤ K, syrCarry x j = syrCarry y j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold syrCarry
      rw [ih (by omega), syrValSum_eq_vec_sum_20d, syrValSum_eq_vec_sum_20d, hpre j (by omega)]
  exact hgen K le_rfl

/-- **Pillar 2.1a — Exact Syracuse Cylinder Arithmetic-Progression Pushforward:**
For EVERY positive valuation pattern `pat : List ℕ` (`∀ a ∈ pat, 1 ≤ a`, `K = pat.length`,
`S = pat.sum`), there exists a UNIQUE odd residue `r_pat < 2 ^ (S + 1)` realizing `pat`
(`syrValVec r_pat K = pat`), and for EVERY `t : ℕ`:
1. `syrValVec (r_pat + 2 ^ (S + 1) * t) K = pat`,
2. `syrValSum (r_pat + 2 ^ (S + 1) * t) K = S`,
3. `syrCarry (r_pat + 2 ^ (S + 1) * t) K = syrCarry r_pat K`,
4. **`syrIter K (r_pat + 2 ^ (S + 1) * t) = syrIter K r_pat + 2 * 3 ^ K * t`**, AND
5. `syrIter K (r_pat + 2 ^ (S + 1) * t) % 3 ^ K = syrIter K r_pat % 3 ^ K` (independent of `t`). -/
theorem syr_cylinder_ap_bijection (pat : List ℕ) (hpos : ∀ a ∈ pat, 1 ≤ a) :
    ∃! r_pat : ℕ, r_pat < 2 ^ (pat.sum + 1) ∧ r_pat % 2 = 1 ∧
      syrValVec r_pat pat.length = pat ∧
      ∀ t : ℕ,
        syrValVec (r_pat + 2 ^ (pat.sum + 1) * t) pat.length = pat ∧
        syrValSum (r_pat + 2 ^ (pat.sum + 1) * t) pat.length = pat.sum ∧
        syrCarry (r_pat + 2 ^ (pat.sum + 1) * t) pat.length = syrCarry r_pat pat.length ∧
        syrIter pat.length (r_pat + 2 ^ (pat.sum + 1) * t) =
          syrIter pat.length r_pat + 2 * 3 ^ pat.length * t ∧
        syrIter pat.length (r_pat + 2 ^ (pat.sum + 1) * t) % 3 ^ pat.length =
          syrIter pat.length r_pat % 3 ^ pat.length := by
  obtain ⟨r, ⟨hr_lt, hr_odd, hr_iff⟩, hr_uniq⟩ := (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).1
  set K := pat.length
  set S := pat.sum
  have hr_vec : syrValVec r K = pat := (hr_iff r hr_odd).mpr (Nat.mod_eq_of_lt hr_lt)
  have hr_sum : syrValSum r K = S := by rw [syrValSum_eq_vec_sum_20d, hr_vec]
  have hpush : ∀ t : ℕ,
      syrValVec (r + 2 ^ (S + 1) * t) K = pat ∧
      syrValSum (r + 2 ^ (S + 1) * t) K = S ∧
      syrCarry (r + 2 ^ (S + 1) * t) K = syrCarry r K ∧
      syrIter K (r + 2 ^ (S + 1) * t) = syrIter K r + 2 * 3 ^ K * t ∧
      syrIter K (r + 2 ^ (S + 1) * t) % 3 ^ K = syrIter K r % 3 ^ K := by
    intro t
    have hodd_t : (r + 2 ^ (S + 1) * t) % 2 = 1 := by
      have h2 : (2 ^ (S + 1) * t) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      omega
    have hmod_t : (r + 2 ^ (S + 1) * t) % 2 ^ (S + 1) = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    have hvec_t : syrValVec (r + 2 ^ (S + 1) * t) K = pat := (hr_iff _ hodd_t).mpr hmod_t
    have hsum_t : syrValSum (r + 2 ^ (S + 1) * t) K = S := by
      rw [syrValSum_eq_vec_sum_20d, hvec_t]
    have hcar_t : syrCarry (r + 2 ^ (S + 1) * t) K = syrCarry r K :=
      syrCarry_eq_of_valVec_eq_20d (hvec_t.trans hr_vec.symm)
    have haff_r := (syracuse_affine_identity hr_odd K).1
    have haff_t := (syracuse_affine_identity hodd_t K).1
    rw [hr_sum] at haff_r
    rw [hsum_t, hcar_t] at haff_t
    have hmul_eq : 2 ^ S * syrIter K (r + 2 ^ (S + 1) * t) = 2 ^ S * (syrIter K r + 2 * 3 ^ K * t) := by
      have hpow : 2 ^ (S + 1) = 2 ^ S * 2 := pow_succ 2 S
      calc 2 ^ S * syrIter K (r + 2 ^ (S + 1) * t)
          = 3 ^ K * (r + 2 ^ (S + 1) * t) + syrCarry r K := haff_t
        _ = (3 ^ K * r + syrCarry r K) + 2 ^ S * (2 * 3 ^ K * t) := by rw [hpow]; ring
        _ = 2 ^ S * syrIter K r + 2 ^ S * (2 * 3 ^ K * t) := by rw [← haff_r]
        _ = 2 ^ S * (syrIter K r + 2 * 3 ^ K * t) := by ring
    have hiter_eq : syrIter K (r + 2 ^ (S + 1) * t) = syrIter K r + 2 * 3 ^ K * t :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ S) hmul_eq
    have hmod3 : syrIter K (r + 2 ^ (S + 1) * t) % 3 ^ K = syrIter K r % 3 ^ K := by
      rw [hiter_eq, show 2 * 3 ^ K * t = (2 * t) * 3 ^ K by ring, Nat.add_mul_mod_self_right]
    exact ⟨hvec_t, hsum_t, hcar_t, hiter_eq, hmod3⟩
  refine ⟨r, ⟨hr_lt, hr_odd, hr_vec, hpush⟩, ?_⟩
  rintro r' ⟨hr'_lt, hr'_odd, hr'_vec, _⟩
  exact hr_uniq r' ⟨hr'_lt, hr'_odd, by
    intro n hn
    have hmod : r' % 2 ^ (S + 1) = r := (hr_iff r' hr'_odd).mp hr'_vec
    rw [Nat.mod_eq_of_lt hr'_lt] at hmod
    rw [hmod]; exact hr_iff n hn⟩

/-- **Pillar 2.1b — Exact Mod-`2 ^ M` Bijection of Cylinder Image Half-Indices:**
Inside ANY fixed `K`-step Syracuse cylinder `pat` (with odd representative `r_pat`),
for EVERY `M ≥ 1`, the induced map
`t ↦ ((syrIter K (r_pat + 2 ^ (S + 1) * t) - 1) / 2) % 2 ^ M`
is a BIJECTION on `Fin (2 ^ M)`. -/
theorem syr_cylinder_image_mod_two_pow_bijection (pat : List ℕ) (hpos : ∀ a ∈ pat, 1 ≤ a)
    {r_pat : ℕ} (hr_odd : r_pat % 2 = 1) (hr_vec : syrValVec r_pat pat.length = pat)
    {M : ℕ} (_hM : 1 ≤ M) :
    Function.Bijective
      (fun t : Fin (2 ^ M) =>
        (⟨((syrIter pat.length (r_pat + 2 ^ (pat.sum + 1) * t.val) - 1) / 2) % 2 ^ M,
          Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M))) := by
  obtain ⟨r0, ⟨hr0_lt, hr0_odd, hr0_vec, hpush0⟩, _⟩ := syr_cylinder_ap_bijection pat hpos
  obtain ⟨r1, ⟨_, _, hr1_iff⟩, _⟩ := (syracuse_prefix_residue_count (c := 3) (by decide) pat hpos).1
  have hmod_eq : r_pat % 2 ^ (pat.sum + 1) = r0 := by
    have h1 := (hr1_iff r_pat hr_odd).mp hr_vec
    have h2 := (hr1_iff r0 hr0_odd).mp hr0_vec
    rw [Nat.mod_eq_of_lt hr0_lt] at h2
    exact h1.trans h2.symm
  have hdiv_r : r_pat = r0 + 2 ^ (pat.sum + 1) * (r_pat / 2 ^ (pat.sum + 1)) := by
    have h := Nat.div_add_mod r_pat (2 ^ (pat.sum + 1)); omega
  set q0 := r_pat / 2 ^ (pat.sum + 1)
  have hstep_all : ∀ t : ℕ,
      syrIter pat.length (r_pat + 2 ^ (pat.sum + 1) * t) =
        syrIter pat.length r_pat + 2 * 3 ^ pat.length * t := by
    intro t
    have h1 := (hpush0 (q0 + t)).2.2.2.1
    have h2 := (hpush0 q0).2.2.2.1
    have hre1 : r_pat + 2 ^ (pat.sum + 1) * t = r0 + 2 ^ (pat.sum + 1) * (q0 + t) := by
      rw [hdiv_r]; ring
    rw [hre1, h1, hdiv_r, h2]; ring
  set y0 := (syrIter pat.length r_pat - 1) / 2
  have hy_odd : syrIter pat.length r_pat % 2 = 1 := syrIter_odd_20d hr_odd pat.length
  have hy_eq : syrIter pat.length r_pat = 2 * y0 + 1 := by omega
  have hhalf : ∀ t : ℕ,
      (syrIter pat.length (r_pat + 2 ^ (pat.sum + 1) * t) - 1) / 2 =
        y0 + 3 ^ pat.length * t := by
    intro t
    rw [hstep_all t, hy_eq]
    have hnum : 2 * y0 + 1 + 2 * 3 ^ pat.length * t - 1 = 2 * (y0 + 3 ^ pat.length * t) := by
      have : 2 * 3 ^ pat.length * t = 2 * (3 ^ pat.length * t) := by ring
      omega
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  refine (Finite.injective_iff_bijective).mp ?_
  intro t₁ t₂ heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  rw [hhalf t₁.val, hhalf t₂.val] at hval
  have hmod : 3 ^ pat.length * t₁.val ≡ 3 ^ pat.length * t₂.val [MOD 2 ^ M] :=
    Nat.ModEq.add_left_cancel' y0 hval
  have hcop : Nat.Coprime (3 ^ pat.length) (2 ^ M) := (by decide : Nat.Coprime 3 2).pow _ _
  have ht := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at ht
  exact Fin.ext ht

/-! ### Pillar 2.2 — Exact `3`-Adic Pushforward Multiplicity Law, Convergence to `taoMu K` & `L^2` Bound -/

/-- Exact count of odd residue classes `n = 2 j + 1 < 2 ^ (M + 1)` (`j < 2 ^ M`) with
`syrValSum n K ≤ M` whose `K`-th Syracuse iterate lands in residue class `r mod 3 ^ K`. -/
def syrPushforwardCount (K M : ℕ) (r : Fin (3 ^ K)) : ℕ :=
  ((Finset.range (2 ^ M)).filter
    (fun j => syrValSum (2 * j + 1) K ≤ M ∧ syrIter K (2 * j + 1) % 3 ^ K = r.val)).card

/-- Exact rational odd-residue pushforward density onto `ℤ / 3 ^ K ℤ` at valuation cutoff `M`. -/
def syrPushforwardDensityQ (K M : ℕ) (r : Fin (3 ^ K)) : ℚ :=
  (syrPushforwardCount K M r : ℚ) / (2 : ℚ) ^ M

/-- Real-valued odd-residue pushforward density onto `ℤ / 3 ^ K ℤ` at valuation cutoff `M`. -/
noncomputable def syrPushforwardDensity (K M : ℕ) (r : Fin (3 ^ K)) : ℝ :=
  (syrPushforwardDensityQ K M r : ℝ)

private theorem syr_spec_any_20d (x : ℕ) : 2 ^ syrVal x * syr x = 3 * x + 1 := by
  have hstep : ∀ n : ℕ, 0 < n → 2 ^ twoVal n * (n / 2 ^ twoVal n) = n := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · set m := n / 2
        have hm_pos : 0 < m := by omega
        have hn_eq : n = 2 * m := by omega
        have htv : twoVal n = twoVal m + 1 := by
          obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [hk]; conv_lhs => unfold twoVal
          have hne : (k + 1) % 2 = 0 := by omega
          have hdiv : (k + 1) / 2 = m := by omega
          simp [hne, hdiv]
        have h1 := ih m (by omega) hm_pos
        have hdiv : n / 2 ^ twoVal n = m / 2 ^ twoVal m := by
          rw [htv, pow_succ', hn_eq, Nat.mul_div_mul_left _ _ (by decide)]
        rw [hdiv, htv, pow_succ', mul_assoc, h1, hn_eq]
      · have htv0 : twoVal n = 0 := by
          cases n with
          | zero => omega
          | succ k =>
            unfold twoVal
            have hne : (k + 1) % 2 ≠ 0 := by omega
            simp [hne]
        rw [htv0, pow_zero, one_mul, Nat.div_one]
  exact hstep (3 * x + 1) (Nat.succ_pos _)

private theorem syr_mod_step_iff_pullbackPre3_clean (K a x : ℕ) (y : Fin (3 ^ (K + 1)))
    (ha : syrVal x = a) (hcond : (2 ^ a * y.val) % 3 = 1) :
    syr x % 3 ^ (K + 1) = y.val ↔ x % 3 ^ K = (pullbackPre3 K a y).val := by
  have hspec : 2 ^ a * syr x = 3 * x + 1 := by rw [← ha]; exact syr_spec_any_20d x
  have hmod3 : (2 ^ a * y.val % 3 ^ (K + 1)) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hcond
  have hpre_eq : 3 * (pullbackPre3 K a y).val + 1 = (2 ^ a * y.val) % 3 ^ (K + 1) := by
    dsimp [pullbackPre3]; omega
  have h3x_mod : (3 * x + 1) % 3 ^ (K + 1) = 3 * (x % 3 ^ K) + 1 := by
    have hdiv := Nat.div_add_mod x (3 ^ K)
    have hlt : 3 * (x % 3 ^ K) + 1 < 3 ^ (K + 1) := by
      have := Nat.mod_lt x (by positivity : 0 < 3 ^ K); rw [pow_succ']; omega
    have hsplit : 3 * x + 1 = (3 * (x % 3 ^ K) + 1) + (x / 3 ^ K) * 3 ^ (K + 1) := by
      rw [pow_succ']; linarith
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    have h1 : (2 ^ a * syr x) % 3 ^ (K + 1) = (2 ^ a * y.val) % 3 ^ (K + 1) := by
      have hm : 2 ^ a * syr x ≡ 2 ^ a * y.val [MOD 3 ^ (K + 1)] :=
        Nat.ModEq.mul_left (2 ^ a) (by rw [Nat.ModEq, h, Nat.mod_eq_of_lt y.isLt])
      exact hm
    rw [hspec, h3x_mod, ← hpre_eq] at h1
    omega
  · intro h
    have h1 : 2 ^ a * syr x ≡ 2 ^ a * y.val [MOD 3 ^ (K + 1)] := by
      change (2 ^ a * syr x) % 3 ^ (K + 1) = (2 ^ a * y.val) % 3 ^ (K + 1)
      rw [hspec, h3x_mod, h, hpre_eq]
    have hcop : Nat.Coprime (2 ^ a) (3 ^ (K + 1)) := (by decide : Nat.Coprime 2 3).pow _ _
    have h2 := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.isLt] at h2
    exact h2

private theorem syrPushforwardCount_succ_20d (K M : ℕ) (y : Fin (3 ^ (K + 1))) :
    syrPushforwardCount (K + 1) M y =
      ∑ a ∈ Finset.Icc 1 M,
        if (2 ^ a * y.val) % 3 = 1 then
          syrPushforwardCount K (M - a) (pullbackPre3 K a y)
        else 0 := by
  unfold syrPushforwardCount
  set Sset := (Finset.range (2 ^ M)).filter
    (fun j => syrValSum (2 * j + 1) (K + 1) ≤ M ∧ syrIter (K + 1) (2 * j + 1) % 3 ^ (K + 1) = y.val)
  have hmaps : ∀ j ∈ Sset, syrVal (syrIter K (2 * j + 1)) ∈ Finset.Icc 1 M := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hsum, _⟩
    have hsplit : syrValSum (2 * j + 1) (K + 1) =
        syrValSum (2 * j + 1) K + syrVal (syrIter K (2 * j + 1)) := by
      simpa [syrValSum, syrCValSum] using syrValSum_add_20d K 1 (2 * j + 1)
    have hpos : 1 ≤ syrVal (syrIter K (2 * j + 1)) :=
      syrVal_pos_20d (syrIter_odd_20d (by omega) K)
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have ha_le : a ≤ M := (Finset.mem_Icc.mp ha).2
  by_cases hcond : (2 ^ a * y.val) % 3 = 1
  · simp only [hcond, ↓reduceIte]
    set x_pre := pullbackPre3 K a y
    set F := Sset.filter (fun j => syrVal (syrIter K (2 * j + 1)) = a)
    set G := (Finset.range (2 ^ (M - a))).filter
      (fun j => syrValSum (2 * j + 1) K ≤ M - a ∧ syrIter K (2 * j + 1) % 3 ^ K = x_pre.val)
    -- Partition BOTH `F` and `G` by the K-step valuation pattern `pat = syrValVec (2*j + 1) K`!
    set P := (Finset.range (2 ^ (M - a))).image (fun j => syrValVec (2 * j + 1) K)
    have hF_maps : ∀ j ∈ F, syrValVec (2 * j + 1) K ∈ P := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjS, hval_a⟩
      rcases Finset.mem_filter.mp hjS with ⟨_, hsum, _⟩
      have hsplit : syrValSum (2 * j + 1) (K + 1) = syrValSum (2 * j + 1) K + a := by
        rw [← hval_a]; simpa [syrValSum, syrCValSum] using syrValSum_add_20d K 1 (2 * j + 1)
      set pat := syrValVec (2 * j + 1) K
      have hpat_pos : ∀ b ∈ pat, 1 ≤ b := syrValVec_pos_20d (by omega) K
      have hpat_sum : pat.sum ≤ M - a := by rw [← syrValSum_eq_vec_sum_20d]; omega
      have hcard_pos := (syracuse_prefix_residue_count (c := 3) (by decide) pat hpat_pos).2.2 (M - a) hpat_sum
      have hne : ((Finset.range (2 ^ (M - a))).filter
          (fun j' => syrValVec (2 * j' + 1) pat.length = pat)).Nonempty := by
        rw [← Finset.card_pos, hcard_pos]; positivity
      obtain ⟨j', hj'⟩ := hne
      rcases Finset.mem_filter.mp hj' with ⟨hj'_lt, hj'_vec⟩
      rw [syrValVec_length_20d] at hj'_vec
      exact Finset.mem_image.mpr ⟨j', hj'_lt, hj'_vec⟩
    have hG_maps : ∀ j ∈ G, syrValVec (2 * j + 1) K ∈ P := by
      intro j hj
      exact Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hF_maps, Finset.card_eq_sum_card_fiberwise hG_maps]
    refine Finset.sum_congr rfl fun pat hpat => ?_
    obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp hpat
    set pat := syrValVec (2 * j0 + 1) K
    have hpat_len : pat.length = K := syrValVec_length_20d _ K
    have hpat_pos : ∀ b ∈ pat, 1 ≤ b := syrValVec_pos_20d (by omega) K
    by_cases hsum_le : pat.sum ≤ M - a
    · obtain ⟨r_pat, ⟨hr_lt, hr_odd, hr_vec, hpush⟩, _⟩ := syr_cylinder_ap_bijection pat hpat_pos
      have hsame_mod : ∀ n : ℕ, n % 2 = 1 → syrValVec n K = pat →
          syrIter K n % 3 ^ K = syrIter K r_pat % 3 ^ K := by
        intro n hn hvec
        obtain ⟨r1, ⟨_, _, hr1_iff⟩, _⟩ := (syracuse_prefix_residue_count (c := 3) (by decide) pat hpat_pos).1
        have h1 : n % 2 ^ (pat.sum + 1) = r1 := (hr1_iff n hn).mp (by rwa [hpat_len])
        have h2 : r_pat % 2 ^ (pat.sum + 1) = r1 := (hr1_iff r_pat hr_odd).mp hr_vec
        rw [Nat.mod_eq_of_lt hr_lt] at h2
        have hdiv := Nat.div_add_mod n (2 ^ (pat.sum + 1))
        have hne_eq : n = r_pat + 2 ^ (pat.sum + 1) * (n / 2 ^ (pat.sum + 1)) := by omega
        rw [hne_eq]
        simpa [hpat_len] using (hpush (n / 2 ^ (pat.sum + 1))).2.2.2.2
      by_cases himg : syrIter K r_pat % 3 ^ K = x_pre.val
      · -- Both fibers match ALL elements in their cylinders!
        have hF_fib : F.filter (fun j => syrValVec (2 * j + 1) K = pat) =
            (Finset.range (2 ^ M)).filter (fun j => syrValVec (2 * j + 1) (pat ++ [a]).length = pat ++ [a]) := by
          ext j
          simp only [F, Sset, Finset.mem_filter, Finset.mem_range, List.length_append,
            List.length_singleton, hpat_len, syrValVec_succ_right_20d]
          constructor
          · rintro ⟨⟨⟨hj_lt, _, _⟩, hval_a⟩, hvec⟩
            exact ⟨hj_lt, by rw [hvec, hval_a]⟩
          · rintro ⟨hj_lt, hvec_app⟩
            have hpair := List.append_inj hvec_app (by simp [syrValVec_length_20d, hpat_len])
            have hvec : syrValVec (2 * j + 1) K = pat := hpair.1
            have hval_a : syrVal (syrIter K (2 * j + 1)) = a := by
              have := hpair.2; simpa using this
            have hsum_K1 : syrValSum (2 * j + 1) (K + 1) ≤ M := by
              have hsplit : syrValSum (2 * j + 1) (K + 1) = syrValSum (2 * j + 1) K + a := by
                rw [← hval_a]; simpa [syrValSum, syrCValSum] using syrValSum_add_20d K 1 (2 * j + 1)
              rw [hsplit, syrValSum_eq_vec_sum_20d, hvec]; omega
            have hmod_K1 : syrIter (K + 1) (2 * j + 1) % 3 ^ (K + 1) = y.val := by
              have hstep : syrIter (K + 1) (2 * j + 1) = syr (syrIter K (2 * j + 1)) := by
                simpa [syrIter, syrCIter] using syrIter_add_20d K 1 (2 * j + 1)
              rw [hstep]
              exact (syr_mod_step_iff_pullbackPre3_clean K a _ y hval_a hcond).mpr
                ((hsame_mod (2 * j + 1) (by omega) hvec).trans himg)
            exact ⟨⟨⟨hj_lt, hsum_K1, hmod_K1⟩, hval_a⟩, hvec⟩
        have hG_fib : G.filter (fun j => syrValVec (2 * j + 1) K = pat) =
            (Finset.range (2 ^ (M - a))).filter (fun j => syrValVec (2 * j + 1) pat.length = pat) := by
          ext j
          simp only [G, Finset.mem_filter, Finset.mem_range, hpat_len]
          constructor
          · rintro ⟨⟨hj_lt, _, _⟩, hvec⟩; exact ⟨hj_lt, hvec⟩
          · rintro ⟨hj_lt, hvec⟩
            refine ⟨⟨hj_lt, ?_, ?_⟩, hvec⟩
            · rw [syrValSum_eq_vec_sum_20d, hvec]; exact hsum_le
            · exact (hsame_mod (2 * j + 1) (by omega) hvec).trans himg
        have hpos_app : ∀ b ∈ pat ++ [a], 1 ≤ b := by
          intro b hb; simp only [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hpat_pos b hb
          · exact ha_ge
        have hsum_app : (pat ++ [a]).sum ≤ M := by simp; omega
        rw [hF_fib, hG_fib,
            (syracuse_prefix_residue_count (c := 3) (by decide) (pat ++ [a]) hpos_app).2.2 M hsum_app,
            (syracuse_prefix_residue_count (c := 3) (by decide) pat hpat_pos).2.2 (M - a) hsum_le]
        simp only [List.sum_append, List.sum_singleton]
        congr 1; omega
      · -- Neither fiber has any elements since `syrIter K n % 3^K ≠ x_pre.val`!
        have hF0 : F.filter (fun j => syrValVec (2 * j + 1) K = pat) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj hvec
          rcases Finset.mem_filter.mp hj with ⟨hjS, hval_a⟩
          rcases Finset.mem_filter.mp hjS with ⟨_, _, hmod_K1⟩
          have hstep : syrIter (K + 1) (2 * j + 1) = syr (syrIter K (2 * j + 1)) := by
            simpa [syrIter, syrCIter] using syrIter_add_20d K 1 (2 * j + 1)
          rw [hstep] at hmod_K1
          have hmodK := (syr_mod_step_iff_pullbackPre3_clean K a _ y hval_a hcond).mp hmod_K1
          exact himg ((hsame_mod (2 * j + 1) (by omega) hvec).symm.trans hmodK)
        have hG0 : G.filter (fun j => syrValVec (2 * j + 1) K = pat) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj hvec
          rcases Finset.mem_filter.mp hj with ⟨_, _, hmodK⟩
          exact himg ((hsame_mod (2 * j + 1) (by omega) hvec).symm.trans hmodK)
        rw [hF0, hG0]
    · -- `pat.sum > M - a`: both fibers are empty!
      have hF0 : F.filter (fun j => syrValVec (2 * j + 1) K = pat) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hvec
        rcases Finset.mem_filter.mp hj with ⟨hjS, hval_a⟩
        rcases Finset.mem_filter.mp hjS with ⟨_, hsum, _⟩
        have hsplit : syrValSum (2 * j + 1) (K + 1) = syrValSum (2 * j + 1) K + a := by
          rw [← hval_a]; simpa [syrValSum, syrCValSum] using syrValSum_add_20d K 1 (2 * j + 1)
        rw [hsplit, syrValSum_eq_vec_sum_20d, hvec] at hsum
        omega
      have hG0 : G.filter (fun j => syrValVec (2 * j + 1) K = pat) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hvec
        rcases Finset.mem_filter.mp hj with ⟨_, hsum, _⟩
        rw [syrValSum_eq_vec_sum_20d, hvec] at hsum
        omega
      rw [hF0, hG0]
  · simp only [hcond, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hval_a
    rcases Finset.mem_filter.mp hj with ⟨_, _, hmod_K1⟩
    have hstep : syrIter (K + 1) (2 * j + 1) = syr (syrIter K (2 * j + 1)) := by
      simpa [syrIter, syrCIter] using syrIter_add_20d K 1 (2 * j + 1)
    rw [hstep] at hmod_K1
    have hspec : 2 ^ a * syr (syrIter K (2 * j + 1)) = 3 * syrIter K (2 * j + 1) + 1 := by
      rw [← hval_a]; exact syr_spec_any_20d _
    have h1 : (2 ^ a * y.val) % 3 = (2 ^ a * syr (syrIter K (2 * j + 1))) % 3 := by
      have hmod3 : syr (syrIter K (2 * j + 1)) % 3 = y.val % 3 := by
        rw [← hmod_K1, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
      rw [Nat.mul_mod, Nat.mul_mod (2 ^ a), hmod3]
    rw [h1, hspec] at hcond
    omega

private theorem syrPushforwardDensityQ_succ_20d (K M : ℕ) (y : Fin (3 ^ (K + 1))) :
    syrPushforwardDensityQ (K + 1) M y =
      ∑ a ∈ Finset.Icc 1 M,
        if (2 ^ a * y.val) % 3 = 1 then
          (1 / (2 : ℚ) ^ a) * syrPushforwardDensityQ K (M - a) (pullbackPre3 K a y)
        else 0 := by
  unfold syrPushforwardDensityQ
  rw [syrPushforwardCount_succ_20d, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ M := (Finset.mem_Icc.mp ha).2
  split_ifs
  · have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ a * (2 : ℚ) ^ (M - a) := by
      rw [← pow_add, Nat.add_sub_of_le ha_le]
    rw [hpow]; ring
  · simp

private theorem syrPushforwardDensityQ_le_taoMu_20d :
    ∀ K M : ℕ, ∀ r : Fin (3 ^ K), syrPushforwardDensityQ K M r ≤ taoMu K r := by
  intro K
  induction K with
  | zero =>
    intro M r
    unfold syrPushforwardDensityQ syrPushforwardCount taoMu
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have hfilt : (Finset.range (2 ^ M)).filter
        (fun j => syrValSum (2 * j + 1) 0 ≤ M ∧ syrIter 0 (2 * j + 1) % 3 ^ 0 = r.val) =
        Finset.range (2 ^ M) := by
      ext j; simp [syrValSum, syrCValSum, syrIter, syrCIter, Nat.mod_one]
    rw [hfilt, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  | succ K ih =>
    intro M y
    rw [syrPushforwardDensityQ_succ_20d]
    set L := ord3 (K + 1)
    have hL_pos : 0 < L := ord3_pos_20d (K + 1)
    have h1 :
        ∑ a ∈ Finset.Icc 1 M,
          (if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * syrPushforwardDensityQ K (M - a) (pullbackPre3 K a y)
          else 0) ≤
        ∑ a ∈ Finset.Icc 1 M,
          (if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * taoMu K (pullbackPre3 K a y)
          else 0) := by
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih (M - a) _) (by positivity)
      · exact le_rfl
    -- Enlarge `Icc 1 M` to `Icc 1 (L * T)` where `T = M / L + 1` so `M ≤ L * T`
    set T := M / L + 1
    have hMT : M ≤ L * T := by
      have hdiv := Nat.div_add_mod M L
      have hmod := Nat.mod_lt M hL_pos
      dsimp [T]; nlinarith
    have h2 :
        ∑ a ∈ Finset.Icc 1 M,
          (if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * taoMu K (pullbackPre3 K a y)
          else 0) ≤
        ∑ a ∈ Finset.Icc 1 (L * T),
          (if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * taoMu K (pullbackPre3 K a y)
          else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMT) fun a _ _ => ?_
      split_ifs
      · exact mul_nonneg (by positivity) ((taoMu_prob_dist_20d K).1 _)
      · exact le_rfl
    have h2ord : 2 ^ L ≡ 1 [MOD 3 ^ (K + 1)] := two_pow_ord3_modEq_20d (by omega)
    have h3 :
        ∑ a ∈ Finset.Icc 1 (L * T),
          (if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * taoMu K (pullbackPre3 K a y)
          else 0) ≤ taoMu (K + 1) y := by
      rw [sum_Icc_mul_20d L T hL_pos, Finset.sum_comm]
      change _ ≤ liftMap3 K (taoMu K) y
      unfold liftMap3
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ L := (Finset.mem_Icc.mp hj).2
      have hper_mod3 : ∀ t : Fin T, (2 ^ (j + t.val * L) * y.val) % 3 = (2 ^ j * y.val) % 3 := by
        intro t
        have hpow : 2 ^ (j + t.val * L) = 2 ^ j * (2 ^ L) ^ t.val := by
          rw [pow_add, mul_comm t.val _, pow_mul]
        rw [hpow]
        have h1' : (2 ^ L) ^ t.val ≡ 1 [MOD 3] := by
          simpa using (h2ord.of_dvd (dvd_pow_self 3 (by omega))).pow t.val
        have h2' : 2 ^ j * (2 ^ L) ^ t.val * y.val ≡ 2 ^ j * 1 * y.val [MOD 3] :=
          (h1'.mul_left _).mul_right _
        simpa [Nat.ModEq] using h2'
      have hper_pre : ∀ t : Fin T, pullbackPre3 K (j + t.val * L) y = pullbackPre3 K j y := by
        intro t
        apply Fin.ext; dsimp [pullbackPre3]
        have hpow : 2 ^ (j + t.val * L) = 2 ^ j * (2 ^ L) ^ t.val := by
          rw [pow_add, mul_comm t.val _, pow_mul]
        rw [hpow]
        have h1' : (2 ^ L) ^ t.val ≡ 1 [MOD 3 ^ (K + 1)] := by simpa using h2ord.pow t.val
        have h2' : 2 ^ j * (2 ^ L) ^ t.val * y.val ≡ 2 ^ j * 1 * y.val [MOD 3 ^ (K + 1)] :=
          (h1'.mul_left _).mul_right _
        rw [mul_one] at h2'
        change ((2 ^ j * (2 ^ L) ^ t.val * y.val % 3 ^ (K + 1)) - 1) / 3 =
          ((2 ^ j * y.val % 3 ^ (K + 1)) - 1) / 3
        rw [h2']
      simp_rw [hper_mod3, hper_pre]
      by_cases hcond : (2 ^ j * y.val) % 3 = 1
      · simp only [hcond, ↓reduceIte, ← Finset.sum_mul]
        rw [mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ ((taoMu_prob_dist_20d K).1 _)
        -- Geometric sum `∑_{t < T} 1 / 2^(j + t*L) ≤ 2^(L - j) / (2^L - 1)`!
        have hsum_t : ∑ t : Fin T, (1 / (2 : ℚ) ^ (j + t.val * L)) =
            (1 / (2 : ℚ) ^ j) * ∑ k ∈ Finset.range T, ((1 / (2 : ℚ) ^ L) ^ k) := by
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 / (2 : ℚ) ^ (j + k * L)))]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, mul_comm k L, pow_mul, one_div_pow]; ring
        rw [hsum_t]
        have hne1 : (1 / (2 : ℚ) ^ L) ≠ 1 := by
          have h2L : (2 : ℚ) ≤ (2 : ℚ) ^ L := by
            calc (2 : ℚ) = (2 : ℚ) ^ 1 := by norm_num
              _ ≤ (2 : ℚ) ^ L := by exact_mod_cast Nat.pow_le_pow_right (by decide) hL_pos
          have hlt : (1 / (2 : ℚ) ^ L) < 1 := by rw [div_lt_one (by positivity)]; linarith
          exact ne_of_lt hlt
        rw [geom_sum_eq hne1 T]
        have hden_pos : (0 : ℚ) < (2 : ℚ) ^ L - 1 := denom_ord3_pos_20d (K + 1)
        have hpow_j : (2 : ℚ) ^ L = (2 : ℚ) ^ j * (2 : ℚ) ^ (L - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        have hge_nonneg : (0 : ℚ) ≤ (1 / (2 : ℚ) ^ L) ^ T := by positivity
        have h1_sub : ((1 / (2 : ℚ) ^ L) ^ T - 1) / (1 / (2 : ℚ) ^ L - 1) =
            (1 - (1 / (2 : ℚ) ^ L) ^ T) * ((2 : ℚ) ^ L / ((2 : ℚ) ^ L - 1)) := by
          have hne_den : (2 : ℚ) ^ L - 1 ≠ 0 := ne_of_gt hden_pos
          have hne_1sub : 1 - (2 : ℚ) ^ L ≠ 0 := by linarith
          have hne_2L : (2 : ℚ) ^ L ≠ 0 := by positivity
          have hne_sub : 1 / (2 : ℚ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr hne1
          field_simp [hne_den, hne_1sub, hne_2L, hne_sub]
          ring
        rw [h1_sub]
        have hle1 : 1 - (1 / (2 : ℚ) ^ L) ^ T ≤ 1 := by linarith
        calc (1 / (2 : ℚ) ^ j) * ((1 - (1 / (2 : ℚ) ^ L) ^ T) * ((2 : ℚ) ^ L / ((2 : ℚ) ^ L - 1)))
            ≤ (1 / (2 : ℚ) ^ j) * (1 * ((2 : ℚ) ^ L / ((2 : ℚ) ^ L - 1))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ (L - j) / ((2 : ℚ) ^ L - 1) := by
              rw [one_mul, hpow_j]
              have hne_j : (2 : ℚ) ^ j ≠ 0 := by positivity
              field_simp [hne_j]
      · simp [hcond]
    exact h1.trans (h2.trans h3)

private theorem sum_syrPushforwardCount_20d (K M : ℕ) :
    ∑ r : Fin (3 ^ K), syrPushforwardCount K M r = syrShortCount 3 K M := by
  unfold syrPushforwardCount syrShortCount
  set Sset := (Finset.range (2 ^ M)).filter (fun j => syrValSum (2 * j + 1) K ≤ M)
  have hmaps : ∀ j ∈ Sset,
      (⟨syrIter K (2 * j + 1) % 3 ^ K, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ K)) ∈ Finset.univ :=
    fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine congrArg Finset.card ?_
  ext j
  simp only [Sset, Finset.mem_filter, Fin.ext_iff]
  tauto

private theorem tail_mass_exp_bound_20d {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M := by
  have hbin := (syracuse_short_sum_exact_binomial (c := 3) (by decide) hK hKM).1
  have hfull : ∑ j ∈ Finset.range (M + 1), Nat.choose M j = 2 ^ M := Nat.sum_range_choose M
  have hsplit : ∑ j ∈ Finset.range (M + 1), Nat.choose M j =
      (∑ j ∈ Finset.range K, Nat.choose M j) + ∑ j ∈ Finset.Icc K M, Nat.choose M j := by
    have hunion : Finset.range (M + 1) = Finset.range K ∪ Finset.Icc K M := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Icc K M) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range] at hj1; simp only [Finset.mem_Icc] at hj2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hcomp : (2 : ℝ) ^ M - (syrShortCount 3 K M : ℝ) = ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ) := by
    rw [hbin, Nat.cast_sum]
    have hnat : 2 ^ M = (∑ j ∈ Finset.range K, Nat.choose M j) + ∑ j ∈ Finset.Icc K M, Nat.choose M j := by
      rw [← hsplit, hfull]
    have hR : (2 : ℝ) ^ M =
        (∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)) + ∑ j ∈ Finset.Icc K M, (Nat.choose M j : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hchernoff : ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ) ≤ (2 : ℝ) ^ K * (3 / 2 : ℝ) ^ M := by
    calc ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)
        ≤ ∑ j ∈ Finset.range K, (2 : ℝ) ^ K * ((Nat.choose M j : ℝ) * (1 / 2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : j ≤ K := le_of_lt (Finset.mem_range.mp hj)
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j := by
            have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := by
              exact_mod_cast Nat.pow_le_pow_right (by decide) hjK
            have h2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by
              rw [← mul_pow]; norm_num
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
          have hnn : (0 : ℝ) ≤ (Nat.choose M j : ℝ) := Nat.cast_nonneg _
          nlinarith
      _ = (2 : ℝ) ^ K * ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ) * (1 / 2 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ K * ∑ j ∈ Finset.range (M + 1), (Nat.choose M j : ℝ) * (1 / 2 : ℝ) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => by positivity)
      _ = (2 : ℝ) ^ K * (3 / 2 : ℝ) ^ M := by
          refine congrArg _ ?_
          have hadd := add_pow (1 / 2 : ℝ) 1 M
          rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hadd
          rw [hadd]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [show 1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M =
      ((2 : ℝ) ^ M - (syrShortCount 3 K M : ℝ)) / (2 : ℝ) ^ M by field_simp [ne_of_gt h2M_pos]]
  rw [hcomp, div_le_iff₀ h2M_pos]
  calc ∑ j ∈ Finset.range K, (Nat.choose M j : ℝ)
      ≤ (2 : ℝ) ^ K * (3 / 2 : ℝ) ^ M := hchernoff
    _ = (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M * (2 : ℝ) ^ M := by
        rw [mul_assoc, ← mul_pow]; norm_num

/-- **Pillar 2.2 Flagship — Exact `3`-Adic Pushforward Multiplicity Law, Exponential Convergence
to `taoMu K` & Exact `L^2` Pushforward Collision Inequality:**
1. Exact pullback recurrence: for EVERY `K M : ℕ` and `y : Fin (3 ^ (K + 1))`,
   `syrPushforwardDensityQ (K + 1) M y = ∑ a ∈ Icc 1 M, if (2^a * y) % 3 = 1 then (1 / 2^a) * syrPushforwardDensityQ K (M - a) (pullbackPre3 K a y) else 0`.
2. Exact sandwich, deficit identity & exponential convergence: for EVERY `K ≥ 1`, `M ≥ K`,
   and `r : Fin (3 ^ K)`:
   - `0 ≤ (taoMu K r : ℝ) - syrPushforwardDensity K M r`,
   - `(taoMu K r : ℝ) - syrPushforwardDensity K M r ≤ 1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M`,
   - `∑ r' : Fin (3 ^ K), ((taoMu K r' : ℝ) - syrPushforwardDensity K M r') = 1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M`,
   - `1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M`, AND
   - `∀ ε > 0, ∃ M₀ ≥ K, ∀ M ≥ M₀, |(taoMu K r : ℝ) - syrPushforwardDensity K M r| < ε`.
3. Exact `L^2` pushforward collision inequality: for EVERY `K ≥ 1` and EVERY `M ≥ K`:
   **`∑ r : Fin (3 ^ K), (syrPushforwardDensity K M r) ^ 2 ≤ (5 / 9 : ℝ) ^ K`**. -/
theorem syr_pushforward_exact_multiplicity :
    (∀ K M : ℕ, ∀ y : Fin (3 ^ (K + 1)),
      syrPushforwardDensityQ (K + 1) M y =
        ∑ a ∈ Finset.Icc 1 M,
          if (2 ^ a * y.val) % 3 = 1 then
            (1 / (2 : ℚ) ^ a) * syrPushforwardDensityQ K (M - a) (pullbackPre3 K a y)
          else 0) ∧
    (∀ {K M : ℕ}, 1 ≤ K → K ≤ M → ∀ r : Fin (3 ^ K),
      0 ≤ (taoMu K r : ℝ) - syrPushforwardDensity K M r ∧
      (taoMu K r : ℝ) - syrPushforwardDensity K M r ≤ 1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ∧
      ∑ r' : Fin (3 ^ K), ((taoMu K r' : ℝ) - syrPushforwardDensity K M r') =
        1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ∧
      1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ r : Fin (3 ^ K), ∀ ε : ℝ, 0 < ε →
      ∃ M₀ : ℕ, K ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → |(taoMu K r : ℝ) - syrPushforwardDensity K M r| < ε) ∧
    (∀ {K M : ℕ}, 1 ≤ K → K ≤ M →
      ∑ r : Fin (3 ^ K), (syrPushforwardDensity K M r) ^ 2 ≤ (5 / 9 : ℝ) ^ K) := by
  have hle_R : ∀ K M : ℕ, ∀ r : Fin (3 ^ K),
      0 ≤ syrPushforwardDensity K M r ∧ syrPushforwardDensity K M r ≤ (taoMu K r : ℝ) := by
    intro K M r
    constructor
    · unfold syrPushforwardDensity syrPushforwardDensityQ
      push_cast; positivity
    · unfold syrPushforwardDensity
      exact_mod_cast syrPushforwardDensityQ_le_taoMu_20d K M r
  have hsum_def : ∀ K M : ℕ,
      ∑ r' : Fin (3 ^ K), ((taoMu K r' : ℝ) - syrPushforwardDensity K M r') =
        1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M := by
    intro K M
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ r' : Fin (3 ^ K), (taoMu K r' : ℝ) = 1 := by
      exact_mod_cast (taoMu_prob_dist_20d K).2
    have h2 : ∑ r' : Fin (3 ^ K), syrPushforwardDensity K M r' =
        (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M := by
      unfold syrPushforwardDensity syrPushforwardDensityQ
      push_cast
      rw [← Finset.sum_div, ← Nat.cast_sum, sum_syrPushforwardCount_20d]
    rw [h1, h2]
  have hsand : ∀ {K M : ℕ}, 1 ≤ K → K ≤ M → ∀ r : Fin (3 ^ K),
      0 ≤ (taoMu K r : ℝ) - syrPushforwardDensity K M r ∧
      (taoMu K r : ℝ) - syrPushforwardDensity K M r ≤ 1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ∧
      ∑ r' : Fin (3 ^ K), ((taoMu K r' : ℝ) - syrPushforwardDensity K M r') =
        1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ∧
      1 - (syrShortCount 3 K M : ℝ) / (2 : ℝ) ^ M ≤ (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M := by
    intro K M hK hKM r
    have hnn : ∀ r' : Fin (3 ^ K), 0 ≤ (taoMu K r' : ℝ) - syrPushforwardDensity K M r' :=
      fun r' => sub_nonneg.mpr (hle_R K M r').2
    refine ⟨hnn r, ?_, hsum_def K M, tail_mass_exp_bound_20d hK hKM⟩
    rw [← hsum_def K M]
    exact Finset.single_le_sum (fun r' _ => hnn r') (Finset.mem_univ r)
  refine ⟨syrPushforwardDensityQ_succ_20d, hsand, ?_, ?_⟩
  · intro K hK r ε hε
    -- Choose `M₀ ≥ K` large enough that `2 ^ K * (3 / 4) ^ M₀ < ε` via `(4 / 3) ^ M ≥ 1 + M / 3`
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ K * 3 / ε)
    refine ⟨max K (n + 1), le_max_left _ _, fun M hM => ?_⟩
    have hKM : K ≤ M := le_trans (le_max_left _ _) hM
    have hMn : n + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h1 := hsand hK hKM r
    rw [abs_of_nonneg h1.1]
    have hbern : 1 + (M : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ M := by
      have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) M
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
      linarith
    have hinv : (3 / 4 : ℝ) ^ M ≤ 3 / (M : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hpow_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ M := by positivity
      have hprod : (3 / 4 : ℝ) ^ M * (4 / 3 : ℝ) ^ M = 1 := by rw [← mul_pow]; norm_num
      have hgt : (M : ℝ) / 3 < (4 / 3 : ℝ) ^ M := by linarith
      rw [le_div_iff₀ hMpos]
      have h34_nn : 0 ≤ (3 / 4 : ℝ) ^ M := by positivity
      nlinarith
    have hMnR : (n : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : n < M)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hbound : (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M < ε := by
      calc (2 : ℝ) ^ K * (3 / 4 : ℝ) ^ M
          ≤ (2 : ℝ) ^ K * (3 / (M : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((2 : ℝ) ^ K * 3) / (M : ℝ) := by ring
        _ < ε := by
            rw [div_lt_iff₀ hMpos]
            have h2 := (div_lt_iff₀ hε).mp hn
            nlinarith
    linarith [h1.2.1, h1.2.2.2]
  · intro K M hK _
    calc ∑ r : Fin (3 ^ K), (syrPushforwardDensity K M r) ^ 2
        ≤ ∑ r : Fin (3 ^ K), ((taoMu K r : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun r _ => ?_
          have ⟨h0, hle⟩ := hle_R K M r
          nlinarith
      _ ≤ (5 / 9 : ℝ) ^ K := by
          simpa using (Rat.cast_le (K := ℝ)).mpr (taoMu_l2_exp_decay_20d hK)

/-! ### Pillar 2.3 — Korec Cylinder-Entropy Conservation Wall (`log₂(3) / 2` Barrier) -/

/-- **Pillar 2.3 Flagship — Exact Information-Theoretic Korec Cylinder-Entropy Wall:**
For ANY pure `2`-adic cylinder method (requiring `2 ^ S ≤ N` so at least one full period fits in
`[1, N]`, on typical cylinders `S ≤ 2 * K`) and ANY rational exponent `p / q ≤ log₂(3) / 2`
(`2 ^ (2 * p) ≤ 3 ^ q`):
1. Exact `ℕ` conservation law: `(2 ^ S) ^ q * N ^ p ≤ (3 ^ K * N) ^ q`.
2. Real scaling form (`1 ≤ N`): `(N : ℝ) ^ p ≤ (((3 ^ K : ℝ) / (2 ^ S : ℝ)) * (N : ℝ)) ^ q`.
3. Strict Syracuse output lower bound: for EVERY `N ≥ 1`, `K ≥ 1`, odd `n ≥ N` (`n % 2 = 1`)
   lying in ANY cylinder with `2 ^ (syrValSum n K) ≤ N` and `syrValSum n K ≤ 2 * K`, and EVERY
   `p, q : ℕ` with `1 ≤ q` and `2 ^ (2 * p) ≤ 3 ^ q`:
   **`n ^ p < (syrIter K n) ^ q`** (strictly exceeding the Korec target!). -/
theorem korec_cylinder_entropy_wall :
    (∀ {N K S p q : ℕ}, 2 ^ S ≤ N → S ≤ 2 * K → 2 ^ (2 * p) ≤ 3 ^ q →
      (2 ^ S) ^ q * N ^ p ≤ (3 ^ K * N) ^ q) ∧
    (∀ {N K S p q : ℕ}, 1 ≤ N → 2 ^ S ≤ N → S ≤ 2 * K → 2 ^ (2 * p) ≤ 3 ^ q →
      (N : ℝ) ^ p ≤ (((3 ^ K : ℝ) / (2 ^ S : ℝ)) * (N : ℝ)) ^ q) ∧
    (∀ {N K n p q : ℕ}, 1 ≤ N → 1 ≤ K → 1 ≤ q → n % 2 = 1 → N ≤ n →
      2 ^ syrValSum n K ≤ N → syrValSum n K ≤ 2 * K → 2 ^ (2 * p) ≤ 3 ^ q →
      n ^ p < (syrIter K n) ^ q) := by
  have hnat : ∀ {N K S p q : ℕ}, 2 ^ S ≤ N → S ≤ 2 * K → 2 ^ (2 * p) ≤ 3 ^ q →
      (2 ^ S) ^ q * N ^ p ≤ (3 ^ K * N) ^ q := by
    intro N K S p q hSN hSK hpq
    have hp_le_q : p ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · simp only [pow_zero] at hpq
        by_contra hnot
        have h1 : 1 ≤ 2 * p := by omega
        have h2 : 2 ≤ 2 ^ (2 * p) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by decide) h1
        omega
      · have h3lt4 : 3 ^ q < 4 ^ q := Nat.pow_lt_pow_left (by decide) (by omega)
        have h4eq : 4 ^ q = 2 ^ (2 * q) := by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        have hlt : 2 ^ (2 * p) < 2 ^ (2 * q) := by omega
        have hexp : 2 * p < 2 * q := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
    have hA : (2 ^ S) ^ p ≤ (3 ^ K) ^ q := by
      calc (2 ^ S) ^ p = 2 ^ (S * p) := (pow_mul 2 S p).symm
        _ ≤ 2 ^ (2 * K * p) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right p hSK)
        _ = (2 ^ (2 * p)) ^ K := by rw [← pow_mul]; congr 1; ring
        _ ≤ (3 ^ q) ^ K := Nat.pow_le_pow_left hpq K
        _ = (3 ^ K) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hB : (2 ^ S) ^ (q - p) * N ^ p ≤ N ^ q := by
      calc (2 ^ S) ^ (q - p) * N ^ p
          ≤ N ^ (q - p) * N ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hSN _)
        _ = N ^ ((q - p) + p) := (pow_add N _ _).symm
        _ = N ^ q := by rw [Nat.sub_add_cancel hp_le_q]
    calc (2 ^ S) ^ q * N ^ p
        = (2 ^ S) ^ (p + (q - p)) * N ^ p := by rw [Nat.add_sub_of_le hp_le_q]
      _ = (2 ^ S) ^ p * ((2 ^ S) ^ (q - p) * N ^ p) := by rw [pow_add, mul_assoc]
      _ ≤ (3 ^ K) ^ q * N ^ q := Nat.mul_le_mul hA hB
      _ = (3 ^ K * N) ^ q := (mul_pow _ _ _).symm
  refine ⟨hnat, ?_, ?_⟩
  · intro N K S p q _ hSN hSK hpq
    have hR : ((2 : ℝ) ^ S) ^ q * (N : ℝ) ^ p ≤ ((3 : ℝ) ^ K * (N : ℝ)) ^ q := by
      exact_mod_cast hnat hSN hSK hpq
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ S) ^ q := by positivity
    rw [show ((3 : ℝ) ^ K / (2 : ℝ) ^ S * (N : ℝ)) ^ q =
        ((3 : ℝ) ^ K * (N : ℝ)) ^ q / ((2 : ℝ) ^ S) ^ q by rw [div_mul_eq_mul_div, div_pow]]
    exact (le_div_iff₀ hpos).mpr (by linarith)
  · intro N K n p q _ hK hq hn hNn hSn hSK hpq
    have hSn_le : 2 ^ syrValSum n K ≤ n := le_trans hSn hNn
    have h1 := hnat hSn_le hSK hpq
    have haff := (syracuse_affine_identity hn K).1
    have hcar_pos : 0 < syrCarry n K := by
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      unfold syrCarry; positivity
    have hstrict_base : 3 ^ K * n < 2 ^ syrValSum n K * syrIter K n := by omega
    have hstrict_pow : (3 ^ K * n) ^ q < (2 ^ syrValSum n K * syrIter K n) ^ q :=
      Nat.pow_lt_pow_left hstrict_base (by omega)
    conv_rhs at hstrict_pow => rw [mul_pow]
    have hcomb : (2 ^ syrValSum n K) ^ q * n ^ p < (2 ^ syrValSum n K) ^ q * (syrIter K n) ^ q :=
      lt_of_le_of_lt h1 hstrict_pow
    exact Nat.lt_of_mul_lt_mul_left hcomb

end Pillar2SyracusePushforwardAndKorecWall

end Collatz.Wave20.SyracusePushforwardAndSpectralGap

#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.tao_fourier_sq_norm_eq
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.tao_fourier_projection_and_recursion
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.tao_fourier_primitive_monotone_decay
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.tao_fourier_uniform_one_over_sqrt_three
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.tao_fourier_m2_and_m3_strict_primitive_drop
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.syr_cylinder_ap_bijection
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.syr_cylinder_image_mod_two_pow_bijection
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.syr_pushforward_exact_multiplicity
#print axioms Collatz.Wave20.SyracusePushforwardAndSpectralGap.korec_cylinder_entropy_wall
