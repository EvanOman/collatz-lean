import Collatz.Statement
import Collatz.Theory.CobhamTheorem
import Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wave 34B — Universal All-Valuation `3^L · 2^{B_L}` CRT Reconstruction Spectral Gap `(3/2, √6)`, Sharp `72^L` Dichotomy `(9/8, √72)`, Sparse-Spike Counterexample, All-Rotation Local Cycle Reconstruction, & Zero-Complex-Analysis Harmonic-Boundary Rigidity

This module formally proves, with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and targeted imports only:

1. **Pillar 1A — Universal All-Valuation `3^L · 2^{B_L}` Two-Sided CRT Reconstruction Spectral Gap:**
   - `reconstruction_det_identity`, `consecutive_det_dvd` (`3^{L+1} * 2^{B_L} ∣ Δ_L`),
     `nonzero_det_height_product` (`H_L * H_{L+1} ≥ 3^L * 2^{B_L - a_L} ≥ 6^L / 2`).
   - `universal_crt_reconstruction_spectral_gap` & `forbidden_exponential_growth_band`:
     - Rational branch: `H_L ≤ C * max 1 (3^L / 2^{S_L}) ≤ C * (3/2)^L` (proved via shell-packing
       reciprocal summability for arbitrary odd rational denominator `Q`).
     - Irrational branch: infinitely many `L` satisfy `H_L * H_{L+1} ≥ 3^L * 2^{B_L - a_L} ≥ 6^L / 2`,
       forbidding the entire open exponential growth band `(3/2, √6)` for ALL `a_i ≥ 1`.
   - `positive_odd_orbit_normalized_height_decay`: unconditional `H_L / √M_L ≤ (x_0 + 1) * (√(3/8))^L`.
2. **Pillar 1B — Sharp `72^L` `{12, 21}^ℕ` / `K_{8/9}` Reconstruction Dichotomy:**
   - `cantorReconHeight_le_sqrt` (`H_L ≤ ⌊√(72^L)⌋`), `cantor_consecutive_det_dvd` (`9 * 72^L ∣ Δ_L`),
     `nine_eighths_crt_dichotomy` & `nine_eighths_forbidden_gap` (exact gap `(9/8, √72)`).
3. **Pillar 1C — Sparse-Spike Counterexample to Unrestricted `√M_L` Normalization:**
   - `spikeWord_irrational`, `spikeWord_linear_sum`, and `spikeWord_normalized_decay`
     (`H_L^2 / M_L ≤ 4 * (3/4)^L → 0` exponentially on an irrational word with `S_n = O(n)`).
4. **Pillar 1D — All-Rotation Local Cycle Reconstruction & Unconditional Frozen-Cycle Bridge:**
   - `sliding_det_dvd`, `all_rotation_local_cycle_reconstruction`, `half_period_unique_cycle_minimizer`,
     and `primitive_nontrivial_frozen_cycle_min_le_K_pow_ten` on frozen `Collatz.iter`.
5. **Pillar 2 — Zero-Complex-Analysis Harmonic-Boundary Rigidity, Collatz Bridge, & `3n - 1` Contrast:**
   - `finite_harmonic_boundary_forces_trivial_density` (elementary Finset dyadic-block `L^1`
     telescoping + Kronecker density of `{3^r / 2^s}` — zero measure theory, zero complex analysis).
   - `finite_harmonic_boundary_implies_conjecture_of_pos_density` directly on frozen `Collatz.Conjecture`.
   - `two_pos_density_colors_infinite_harmonic_boundary` & `minus_collatz_infinite_harmonic_boundary`
     (the `3n - 1` contrast separating `{Basin(1), Basin(5)}` from finite harmonic boundary).
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option Elab.async false

namespace Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity

open Collatz
open Collatz.Theory.CobhamTheorem
open Collatz.Wave19.EliahouHercherCyclesAndThreeNPlusD
open Collatz.Wave31.UniversalResidueMultiplicityAndCycleMass
open Filter Topology
open scoped BigOperators Classical

/-! ## Section 1: Shared CRT Reduction & 2D Pigeonhole Height Infrastructure -/

section SharedCRT

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma coprime_dvd_of_dvd_mul_left {a b c : ℤ} (hcop : IsCoprime a b) (h : a ∣ b * c) :
    a ∣ c := by
  obtain ⟨x, y, hxy⟩ := hcop
  rcases h with ⟨k, hk⟩
  refine ⟨x * c + y * k, ?_⟩
  calc c = (x * a + y * b) * c := by rw [hxy, one_mul]
    _ = a * (x * c) + y * (b * c) := by ring
    _ = a * (x * c) + y * (a * k) := by rw [hk]
    _ = a * (x * c + y * k) := by ring

private lemma coprime_mul_dvd {a b c : ℤ} (hcop : IsCoprime a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases ha with ⟨k, rfl⟩
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left hcop.symm hb
  rcases hbk with ⟨m, rfl⟩
  exact ⟨m, by ring⟩

private lemma int_le_abs_of_dvd {a b : ℤ} (ha : 0 ≤ a) (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  rcases hd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk; exact hb hk
  rw [hk, abs_mul, abs_of_nonneg ha]
  have hk1 : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · rw [abs_of_neg hlt]; omega
    · rw [abs_of_pos hgt]; omega
  nlinarith

/-- **2D Pigeonhole Height Bound:** For every `M ≥ 1` and every residue `R : ℤ`, there exist
`u : ℤ` and `d : ℕ` with `1 ≤ d`, `(M : ℤ) ∣ u - R * d`, and `max u.natAbs d ≤ Nat.sqrt M`. -/
theorem crt_pigeonhole_height {M : ℕ} (hM : 1 ≤ M) (R : ℤ) :
    ∃ u : ℤ, ∃ d : ℕ, 1 ≤ d ∧ ((M : ℤ) ∣ u - R * (d : ℤ)) ∧
      max u.natAbs d ≤ Nat.sqrt M := by
  by_cases hM1 : M = 1
  · subst hM1
    refine ⟨0, 1, le_refl 1, by simp, by simp⟩
  · have hM2 : 2 ≤ M := by omega
    have : NeZero M := ⟨by omega⟩
    set K := Nat.sqrt M
    have hK_lt_M : K < M := by
      have hsq : K * K ≤ M := Nat.sqrt_le M
      by_contra hge
      have hle : M ≤ K := Nat.le_of_not_lt hge
      have : 2 * M ≤ K * K := by nlinarith
      omega
    have hcard : Fintype.card (ZMod M) < Fintype.card (Fin (K + 1) × Fin (K + 1)) := by
      rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_succ_sqrt M
    let f : Fin (K + 1) × Fin (K + 1) → ZMod M := fun p =>
      ((p.1.val : ℤ) - R * (p.2.val : ℤ) : ℤ)
    obtain ⟨p₁, p₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hdiff_zero : (((p₂.1.val : ℤ) - (p₁.1.val : ℤ) -
        R * ((p₂.2.val : ℤ) - (p₁.2.val : ℤ)) : ℤ) : ZMod M) = 0 := by
      have hsub : f p₂ - f p₁ = 0 := sub_eq_zero.mpr hfeq.symm
      dsimp only [f] at hsub
      have heq : (((p₂.1.val : ℤ) - R * (p₂.2.val : ℤ) : ℤ) : ZMod M) -
          (((p₁.1.val : ℤ) - R * (p₁.2.val : ℤ) : ℤ) : ZMod M) =
          (((p₂.1.val : ℤ) - (p₁.1.val : ℤ) -
            R * ((p₂.2.val : ℤ) - (p₁.2.val : ℤ)) : ℤ) : ZMod M) := by
        push_cast; ring
      rw [← heq]; exact hsub
    have hdvd_diff : (M : ℤ) ∣ ((p₂.1.val : ℤ) - (p₁.1.val : ℤ) -
        R * ((p₂.2.val : ℤ) - (p₁.2.val : ℤ))) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff_zero
    have hy_ne : p₁.2.val ≠ p₂.2.val := by
      intro hy
      have hx_ne : p₁.1.val ≠ p₂.1.val := by
        intro hx
        apply hne
        exact Prod.ext (Fin.ext hx) (Fin.ext hy)
      rw [hy, sub_self, mul_zero, sub_zero] at hdvd_diff
      have hnz : (p₂.1.val : ℤ) - (p₁.1.val : ℤ) ≠ 0 := by omega
      have hle_M : (M : ℤ) ≤ |(p₂.1.val : ℤ) - (p₁.1.val : ℤ)| :=
        int_le_abs_of_dvd (Nat.cast_nonneg M) hnz hdvd_diff
      have hlt_M : |(p₂.1.val : ℤ) - (p₁.1.val : ℤ)| ≤ (K : ℤ) := by
        have h1 := p₁.1.isLt
        have h2 := p₂.1.isLt
        rw [abs_le]; constructor <;> omega
      omega
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · refine ⟨(p₂.1.val : ℤ) - (p₁.1.val : ℤ), p₂.2.val - p₁.2.val, by omega, ?_, ?_⟩
      · have hd_cast : ((p₂.2.val - p₁.2.val : ℕ) : ℤ) = (p₂.2.val : ℤ) - (p₁.2.val : ℤ) := by
          omega
        rw [hd_cast]; exact hdvd_diff
      · have h1 := p₁.1.isLt; have h2 := p₂.1.isLt
        have h3 := p₁.2.isLt; have h4 := p₂.2.isLt
        exact max_le (by omega) (by omega)
    · refine ⟨(p₁.1.val : ℤ) - (p₂.1.val : ℤ), p₁.2.val - p₂.2.val, by omega, ?_, ?_⟩
      · have hd_cast : ((p₁.2.val - p₂.2.val : ℕ) : ℤ) = (p₁.2.val : ℤ) - (p₂.2.val : ℤ) := by
          omega
        rw [hd_cast]
        have hneg : (p₁.1.val : ℤ) - (p₂.1.val : ℤ) - R * ((p₁.2.val : ℤ) - (p₂.2.val : ℤ)) =
            -((p₂.1.val : ℤ) - (p₁.1.val : ℤ) - R * ((p₂.2.val : ℤ) - (p₁.2.val : ℤ))) := by ring
        rw [hneg]
        exact dvd_neg.mpr hdvd_diff
      · have h1 := p₁.1.isLt; have h2 := p₂.1.isLt
        have h3 := p₁.2.isLt; have h4 := p₂.2.isLt
        exact max_le (by omega) (by omega)

/-- **Two-Modulus CRT Equivalence:** For coprime `A, B ≥ 1` and multipliers `cA, cB` coprime to
`A, B` respectively, there exists a unique residue `R < A * B` combining the two linear congruences
`A ∣ cA * u - sA * d` and `B ∣ cB * u - sB * d` into `(A * B) ∣ u - R * d`. -/
theorem crt_equiv_single_mod {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hcop : Nat.Coprime A B)
    (cA cB sA sB : ℤ) (hcA : IsCoprime cA (A : ℤ)) (hcB : IsCoprime cB (B : ℤ)) :
    ∃ R : ℕ, R < A * B ∧
      ∀ u : ℤ, ∀ d : ℕ,
        (((A : ℤ) ∣ cA * u - sA * (d : ℤ)) ∧ ((B : ℤ) ∣ cB * u - sB * (d : ℤ))) ↔
        (((A * B : ℕ) : ℤ) ∣ u - (R : ℤ) * (d : ℤ)) := by
  obtain ⟨xA, yA, hxyA⟩ := hcA
  obtain ⟨xB, yB, hxyB⟩ := hcB
  have hcopZ : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  obtain ⟨p, q, hpq⟩ := hcopZ
  have hcA' : IsCoprime cA (A : ℤ) := ⟨xA, yA, hxyA⟩
  have hcB' : IsCoprime cB (B : ℤ) := ⟨xB, yB, hxyB⟩
  have hcopZ' : IsCoprime (A : ℤ) (B : ℤ) := ⟨p, q, hpq⟩
  set rA : ℤ := xA * sA
  set rB : ℤ := xB * sB
  set R0 : ℤ := rA * (q * (B : ℤ)) + rB * (p * (A : ℤ))
  have hAB_pos : 0 < A * B := Nat.mul_pos hA hB
  set R : ℕ := (R0 % ((A * B : ℕ) : ℤ)).toNat
  have hmod_nn : 0 ≤ R0 % ((A * B : ℕ) : ℤ) := Int.emod_nonneg R0 (by positivity)
  have hmod_lt : R0 % ((A * B : ℕ) : ℤ) < ((A * B : ℕ) : ℤ) :=
    Int.emod_lt_of_pos R0 (by positivity)
  have hR_lt : R < A * B := by omega
  have hR_cast : (R : ℤ) = R0 % ((A * B : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hR_sub : ((A * B : ℕ) : ℤ) ∣ (R0 - (R : ℤ)) := by
    rw [hR_cast]
    refine ⟨R0 / ((A * B : ℕ) : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod R0 ((A * B : ℕ) : ℤ)
    linarith
  have hR_A : (A : ℤ) ∣ cA * (R : ℤ) - sA := by
    have h1 : (A : ℤ) ∣ R0 - (R : ℤ) :=
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hR_sub
    have h2 : (A : ℤ) ∣ cA * R0 - sA := by
      refine ⟨cA * (rB * p - rA * p) - yA * sA, ?_⟩
      have hqB : q * (B : ℤ) = 1 - p * (A : ℤ) := by linarith
      have hcx : cA * xA = 1 - yA * (A : ℤ) := by linarith
      calc cA * R0 - sA
          = cA * (xA * sA * (1 - p * (A : ℤ)) + rB * (p * (A : ℤ))) - sA := by
              simp only [R0, rA]; rw [hqB]
        _ = (cA * xA) * sA - sA + (A : ℤ) * (cA * (rB * p - rA * p)) := by
              simp only [rA]; ring
        _ = (1 - yA * (A : ℤ)) * sA - sA + (A : ℤ) * (cA * (rB * p - rA * p)) := by
              rw [hcx]
        _ = (A : ℤ) * (cA * (rB * p - rA * p) - yA * sA) := by ring
    have h3 : cA * (R : ℤ) - sA = (cA * R0 - sA) - cA * (R0 - (R : ℤ)) := by ring
    rw [h3]
    exact dvd_sub h2 (dvd_mul_of_dvd_right h1 cA)
  have hR_B : (B : ℤ) ∣ cB * (R : ℤ) - sB := by
    have h1 : (B : ℤ) ∣ R0 - (R : ℤ) :=
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hR_sub
    have h2 : (B : ℤ) ∣ cB * R0 - sB := by
      refine ⟨cB * (rA * q - rB * q) - yB * sB, ?_⟩
      have hpA : p * (A : ℤ) = 1 - q * (B : ℤ) := by linarith
      have hcx : cB * xB = 1 - yB * (B : ℤ) := by linarith
      calc cB * R0 - sB
          = cB * (rA * (q * (B : ℤ)) + xB * sB * (1 - q * (B : ℤ))) - sB := by
              simp only [R0, rB]; rw [hpA]
        _ = (cB * xB) * sB - sB + (B : ℤ) * (cB * (rA * q - rB * q)) := by
              simp only [rB]; ring
        _ = (1 - yB * (B : ℤ)) * sB - sB + (B : ℤ) * (cB * (rA * q - rB * q)) := by
              rw [hcx]
        _ = (B : ℤ) * (cB * (rA * q - rB * q) - yB * sB) := by ring
    have h3 : cB * (R : ℤ) - sB = (cB * R0 - sB) - cB * (R0 - (R : ℤ)) := by ring
    rw [h3]
    exact dvd_sub h2 (dvd_mul_of_dvd_right h1 cB)
  refine ⟨R, hR_lt, fun u d => ?_⟩
  constructor
  · rintro ⟨hdA, hdB⟩
    have hA_u : (A : ℤ) ∣ u - (R : ℤ) * (d : ℤ) := by
      have hmul : (A : ℤ) ∣ cA * (u - (R : ℤ) * (d : ℤ)) := by
        have : cA * (u - (R : ℤ) * (d : ℤ)) =
            (cA * u - sA * (d : ℤ)) - (cA * (R : ℤ) - sA) * (d : ℤ) := by ring
        rw [this]
        exact dvd_sub hdA (dvd_mul_of_dvd_left hR_A _)
      exact coprime_dvd_of_dvd_mul_left hcA'.symm hmul
    have hB_u : (B : ℤ) ∣ u - (R : ℤ) * (d : ℤ) := by
      have hmul : (B : ℤ) ∣ cB * (u - (R : ℤ) * (d : ℤ)) := by
        have : cB * (u - (R : ℤ) * (d : ℤ)) =
            (cB * u - sB * (d : ℤ)) - (cB * (R : ℤ) - sB) * (d : ℤ) := by ring
        rw [this]
        exact dvd_sub hdB (dvd_mul_of_dvd_left hR_B _)
      exact coprime_dvd_of_dvd_mul_left hcB'.symm hmul
    rw [Nat.cast_mul]
    exact coprime_mul_dvd hcopZ' hA_u hB_u
  · intro hAB_u
    rw [Nat.cast_mul] at hAB_u
    have hA_u : (A : ℤ) ∣ u - (R : ℤ) * (d : ℤ) :=
      dvd_trans (dvd_mul_right _ _) hAB_u
    have hB_u : (B : ℤ) ∣ u - (R : ℤ) * (d : ℤ) :=
      dvd_trans (dvd_mul_left _ _) hAB_u
    refine ⟨?_, ?_⟩
    · have : cA * u - sA * (d : ℤ) =
          cA * (u - (R : ℤ) * (d : ℤ)) + (cA * (R : ℤ) - sA) * (d : ℤ) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hA_u _) (dvd_mul_of_dvd_left hR_A _)
    · have : cB * u - sB * (d : ℤ) =
          cB * (u - (R : ℤ) * (d : ℤ)) + (cB * (R : ℤ) - sB) * (d : ℤ) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hB_u _) (dvd_mul_of_dvd_left hR_B _)

lemma isCoprime_two_pow_three_pow (a b : ℕ) :
    IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) := by
  have h : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (show Nat.Coprime 2 3 by decide).pow a b
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr h

lemma isCoprime_three_pow_two_pow (a b : ℕ) :
    IsCoprime ((3 : ℤ) ^ a) ((2 : ℤ) ^ b) :=
  (isCoprime_two_pow_three_pow b a).symm

end SharedCRT

/-! ## Section 2: Pillar 1A — Universal All-Valuation `3^L · 2^{B_L}` CRT Reconstruction Spectral Gap -/

section UniversalCRT

/-- Cumulative valuation sum `S_n = ∑_{j < n} a_j`. -/
def valSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, a j

/-- Syracuse affine constant `C_n = ∑_{j < n} 3^{n - 1 - j} 2^{S_j}` via its exact recurrence. -/
def affConst (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * affConst a n + 2 ^ valSum a n

/-- Future-window valuation sum `B_L = S_{2L} - S_L`. -/
def futureSum (a : ℕ → ℕ) (L : ℕ) : ℕ :=
  valSum a (2 * L) - valSum a L

/-- Simultaneous two-sided CRT modulus `M_L = 3^L * 2^{B_L}`. -/
def reconMod (a : ℕ → ℕ) (L : ℕ) : ℕ :=
  3 ^ L * 2 ^ futureSum a L

/-- Shift of a valuation sequence by `k` positions. -/
def shiftSeq (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun j => a (k + j)

@[simp] lemma valSum_zero (a : ℕ → ℕ) : valSum a 0 = 0 := by
  simp [valSum]

lemma valSum_succ (a : ℕ → ℕ) (n : ℕ) : valSum a (n + 1) = valSum a n + a n := by
  simp [valSum, Finset.sum_range_succ]

lemma valSum_add (a : ℕ → ℕ) (m n : ℕ) :
    valSum a (m + n) = valSum a m + valSum (shiftSeq a m) n := by
  induction n with
  | zero => simp [valSum]
  | succ n ih =>
    rw [← Nat.add_assoc, valSum_succ, ih, valSum_succ]
    simp [shiftSeq, Nat.add_assoc]

lemma valSum_mono (a : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : valSum a m ≤ valSum a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [valSum_add]; omega

lemma le_valSum (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (n : ℕ) : n ≤ valSum a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [valSum_succ]; have := ha n; omega

lemma futureSum_eq_shift (a : ℕ → ℕ) (L : ℕ) :
    futureSum a L = valSum (shiftSeq a L) L := by
  unfold futureSum
  have h : 2 * L = L + L := by omega
  rw [h, valSum_add]
  omega

lemma valSum_add_futureSum (a : ℕ → ℕ) (L : ℕ) :
    valSum a L + futureSum a L = valSum a (2 * L) := by
  unfold futureSum
  have h : valSum a L ≤ valSum a (2 * L) := valSum_mono a (by omega)
  omega

lemma le_futureSum (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (L : ℕ) : L ≤ futureSum a L := by
  rw [futureSum_eq_shift]
  exact le_valSum (shiftSeq a L) (fun i => ha (L + i)) L

lemma affConst_eq_sum (a : ℕ → ℕ) (n : ℕ) :
    affConst a n = ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ valSum a j := by
  induction n with
  | zero => simp [affConst]
  | succ n ih =>
    rw [affConst, ih, Finset.sum_range_succ, Finset.mul_sum]
    have hlast : 3 ^ (n + 1 - 1 - n) * 2 ^ valSum a n = 2 ^ valSum a n := by simp
    rw [hlast]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
    rw [hexp, pow_succ']
    ring

lemma affConst_add (a : ℕ → ℕ) (m n : ℕ) :
    affConst a (m + n) = 3 ^ n * affConst a m + 2 ^ valSum a m * affConst (shiftSeq a m) n := by
  induction n with
  | zero => simp [affConst]
  | succ n ih =>
    rw [← Nat.add_assoc, affConst, ih, affConst, valSum_add, pow_add, pow_succ']
    ring

lemma affConst_succ_shift (a : ℕ → ℕ) (n : ℕ) :
    affConst a (n + 1) = 3 ^ n + 2 ^ a 0 * affConst (shiftSeq a 1) n := by
  have h := affConst_add a 1 n
  have h1 : 1 + n = n + 1 := by omega
  rw [h1] at h
  have hC1 : affConst a 1 = 1 := by simp [affConst]
  have hS1 : valSum a 1 = a 0 := by simp [valSum]
  rw [hC1, hS1, mul_one] at h
  exact h

/-- Prefix divisibility downward closure for `3^n * x + C_n * y` modulo `2^{S_m}` (`m ≤ n`). -/
lemma affConst_prefix_dvd (a : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) (x y : ℤ)
    (hdvd : ((2 : ℤ) ^ valSum a m) ∣ ((3 : ℤ) ^ n * x + (affConst a n : ℤ) * y)) :
    ((2 : ℤ) ^ valSum a m) ∣ ((3 : ℤ) ^ m * x + (affConst a m : ℤ) * y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsplit : (3 : ℤ) ^ (m + k) * x + (affConst a (m + k) : ℤ) * y =
      (3 : ℤ) ^ k * ((3 : ℤ) ^ m * x + (affConst a m : ℤ) * y) +
      (2 : ℤ) ^ valSum a m * ((affConst (shiftSeq a m) k : ℤ) * y) := by
    rw [affConst_add, pow_add]
    push_cast
    ring
  rw [hsplit] at hdvd
  have hmul : ((2 : ℤ) ^ valSum a m) ∣
      (3 : ℤ) ^ k * ((3 : ℤ) ^ m * x + (affConst a m : ℤ) * y) := by
    have h2 : ((2 : ℤ) ^ valSum a m) ∣
        (2 : ℤ) ^ valSum a m * ((affConst (shiftSeq a m) k : ℤ) * y) := dvd_mul_right _ _
    have := dvd_sub hdvd h2
    simpa using this
  exact coprime_dvd_of_dvd_mul_left (isCoprime_two_pow_three_pow (valSum a m) k) hmul

/-- Two-sided middle-state CRT compatibility at scale `L` via pullback `n`. -/
def MiddleCompatible (a : ℕ → ℕ) (L : ℕ) (u : ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ n : ℤ,
    (3 : ℤ) ^ L * n = (2 : ℤ) ^ valSum a L * u - (affConst a L : ℤ) * (d : ℤ) ∧
    ((2 : ℤ) ^ valSum a (2 * L)) ∣ ((3 : ℤ) ^ (2 * L) * n + (affConst a (2 * L) : ℤ) * (d : ℤ))

/-- Equivalent two-congruence formulation of `MiddleCompatible`. -/
lemma middleCompatible_iff_congs (a : ℕ → ℕ) (L : ℕ) (u : ℤ) (d : ℕ) :
    MiddleCompatible a L u d ↔
      0 < d ∧
      ((3 : ℤ) ^ L ∣ ((2 : ℤ) ^ valSum a L * u - (affConst a L : ℤ) * (d : ℤ))) ∧
      ((2 : ℤ) ^ futureSum a L ∣ ((3 : ℤ) ^ L * u + (affConst (shiftSeq a L) L : ℤ) * (d : ℤ))) := by
  constructor
  · rintro ⟨hd, n, hn, h2⟩
    refine ⟨hd, ⟨n, hn.symm⟩, ?_⟩
    have h2L : 2 * L = L + L := by omega
    have hexpand : (3 : ℤ) ^ (2 * L) * n + (affConst a (2 * L) : ℤ) * (d : ℤ) =
        (2 : ℤ) ^ valSum a L * ((3 : ℤ) ^ L * u + (affConst (shiftSeq a L) L : ℤ) * (d : ℤ)) := by
      rw [h2L, affConst_add, pow_add]
      push_cast
      have h1 : (3 : ℤ) ^ L * (3 : ℤ) ^ L * n = (3 : ℤ) ^ L * ((3 : ℤ) ^ L * n) := by ring
      rw [h1, hn]
      ring
    rw [hexpand, ← valSum_add_futureSum a L, pow_add] at h2
    rcases h2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpos : ((2 : ℤ) ^ valSum a L) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (by linarith)
  · rintro ⟨hd, ⟨n, hn⟩, ⟨k, hk⟩⟩
    refine ⟨hd, n, hn.symm, ?_⟩
    have h2L : 2 * L = L + L := by omega
    have hexpand : (3 : ℤ) ^ (2 * L) * n + (affConst a (2 * L) : ℤ) * (d : ℤ) =
        (2 : ℤ) ^ valSum a L * ((3 : ℤ) ^ L * u + (affConst (shiftSeq a L) L : ℤ) * (d : ℤ)) := by
      rw [h2L, affConst_add, pow_add]
      push_cast
      have h1 : (3 : ℤ) ^ L * (3 : ℤ) ^ L * n = (3 : ℤ) ^ L * ((3 : ℤ) ^ L * n) := by ring
      rw [h1, ← hn]
      ring
    rw [hexpand, hk, ← valSum_add_futureSum a L, pow_add]
    exact ⟨k, by ring⟩

/-- Single-modulus CRT representation of `MiddleCompatible a L`. -/
theorem middleCompatible_iff_single_mod (a : ℕ → ℕ) (L : ℕ) :
    ∃ R : ℕ, R < reconMod a L ∧
      ∀ u : ℤ, ∀ d : ℕ,
        MiddleCompatible a L u d ↔
        (0 < d ∧ ((reconMod a L : ℤ) ∣ u - (R : ℤ) * (d : ℤ))) := by
  have hcop : Nat.Coprime (3 ^ L) (2 ^ futureSum a L) :=
    (show Nat.Coprime 3 2 by decide).pow L (futureSum a L)
  obtain ⟨R, hRlt, hiff⟩ := crt_equiv_single_mod
    (Nat.one_le_pow L 3 (by decide))
    (Nat.one_le_pow (futureSum a L) 2 (by decide))
    hcop
    ((2 : ℤ) ^ valSum a L) ((3 : ℤ) ^ L)
    (affConst a L : ℤ) (-(affConst (shiftSeq a L) L : ℤ))
    (isCoprime_two_pow_three_pow _ _)
    (isCoprime_three_pow_two_pow _ _)
  refine ⟨R, hRlt, fun u d => ?_⟩
  rw [middleCompatible_iff_congs]
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨hd, (hiff u d).mp ⟨h1, ?_⟩⟩
    simpa [sub_neg_eq_add] using h2
  · rintro ⟨hd, hmod⟩
    obtain ⟨h1, h2⟩ := (hiff u d).mpr hmod
    refine ⟨hd, h1, ?_⟩
    simpa [sub_neg_eq_add] using h2

/-- Existence of a middle-compatible vector of height at most `⌊√M_L⌋`. -/
theorem exists_middleCompatible_le_sqrt (a : ℕ → ℕ) (L : ℕ) :
    ∃ u : ℤ, ∃ d : ℕ, MiddleCompatible a L u d ∧ max u.natAbs d ≤ Nat.sqrt (reconMod a L) := by
  obtain ⟨R, _, hiff⟩ := middleCompatible_iff_single_mod a L
  have hM : 1 ≤ reconMod a L := by
    unfold reconMod
    exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))
  obtain ⟨u, d, hd1, hdvd, hle⟩ := crt_pigeonhole_height hM (R : ℤ)
  exact ⟨u, d, (hiff u d).mpr ⟨hd1, hdvd⟩, hle⟩

private lemma exists_hasHeight (a : ℕ → ℕ) (L : ℕ) :
    ∃ h : ℕ, ∃ u : ℤ, ∃ d : ℕ, MiddleCompatible a L u d ∧ max u.natAbs d ≤ h :=
  ⟨Nat.sqrt (reconMod a L), exists_middleCompatible_le_sqrt a L⟩

/-- Minimal reconstruction height `H_L(a) = min { max(|u|, d) : MiddleCompatible a L u d }`. -/
noncomputable def reconHeight (a : ℕ → ℕ) (L : ℕ) : ℕ :=
  Nat.find (exists_hasHeight a L)

lemma reconHeight_spec (a : ℕ → ℕ) (L : ℕ) :
    ∃ u : ℤ, ∃ d : ℕ, MiddleCompatible a L u d ∧ max u.natAbs d ≤ reconHeight a L :=
  Nat.find_spec (exists_hasHeight a L)

lemma reconHeight_le (a : ℕ → ℕ) (L : ℕ) {u : ℤ} {d : ℕ} (h : MiddleCompatible a L u d) :
    reconHeight a L ≤ max u.natAbs d :=
  Nat.find_min' (exists_hasHeight a L) ⟨u, d, h, le_refl _⟩

lemma reconHeight_pos (a : ℕ → ℕ) (L : ℕ) : 1 ≤ reconHeight a L := by
  obtain ⟨u, d, ⟨hd, _⟩, hle⟩ := reconHeight_spec a L
  exact le_trans hd (le_trans (le_max_right _ _) hle)

/-- **Universal 2D Pigeonhole Upper Bound:** `H_L(a) ≤ ⌊√M_L⌋` for every `a` and every `L`. -/
theorem reconHeight_le_sqrt_reconMod (a : ℕ → ℕ) (L : ℕ) :
    reconHeight a L ≤ Nat.sqrt (reconMod a L) := by
  obtain ⟨u, d, hmc, hle⟩ := exists_middleCompatible_le_sqrt a L
  exact le_trans (reconHeight_le a L hmc) hle

/-- **Core Algebraic Determinant Identity** (Moonshot #11, Section X):
`3 Q (n e - m d) = P ((3 u + d) e - a v d)`. -/
theorem reconstruction_det_identity
    (P Q C a u d v e n m : ℤ)
    (hn : Q * n = P * u - C * d)
    (hm : 3 * Q * m = P * a * v - (3 * C + P) * e) :
    3 * Q * (n * e - m * d) = P * ((3 * u + d) * e - a * v * d) := by
  calc
    3 * Q * (n * e - m * d) = 3 * (Q * n) * e - (3 * Q * m) * d := by ring
    _ = 3 * (P * u - C * d) * e - (P * a * v - (3 * C + P) * e) * d := by rw [hn, hm]
    _ = P * ((3 * u + d) * e - a * v * d) := by ring

/-- **Consecutive Determinant Divisibility:** For any middle-compatible vectors `(u, d)` at scale
`L` and `(v, e)` at scale `L + 1`, the determinant `Δ = (3 u + d) e - 2^{a_L} v d` satisfies
`3^{L+1} * 2^{B_L} ∣ Δ`. -/
theorem consecutive_det_dvd (a : ℕ → ℕ) (L : ℕ) {u v : ℤ} {d e : ℕ}
    (hL : MiddleCompatible a L u d) (hL1 : MiddleCompatible a (L + 1) v e) :
    ((3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L) ∣
      ((3 * u + (d : ℤ)) * (e : ℤ) - (2 : ℤ) ^ a L * v * (d : ℤ)) := by
  rcases hL with ⟨_, n, hn, h2n⟩
  rcases hL1 with ⟨_, m, hm, h2m⟩
  have h2m_pref : ((2 : ℤ) ^ valSum a (2 * L)) ∣
      ((3 : ℤ) ^ (2 * L) * m + (affConst a (2 * L) : ℤ) * (e : ℤ)) :=
    affConst_prefix_dvd a (by omega) m (e : ℤ)
      (dvd_trans (pow_dvd_pow (2 : ℤ) (valSum_mono a (by omega))) h2m)
  have h3_ne_md : ((2 : ℤ) ^ valSum a (2 * L)) ∣
      (3 : ℤ) ^ (2 * L) * (n * (e : ℤ) - m * (d : ℤ)) := by
    have heq : (3 : ℤ) ^ (2 * L) * (n * (e : ℤ) - m * (d : ℤ)) =
        ((3 : ℤ) ^ (2 * L) * n + (affConst a (2 * L) : ℤ) * (d : ℤ)) * (e : ℤ) -
        ((3 : ℤ) ^ (2 * L) * m + (affConst a (2 * L) : ℤ) * (e : ℤ)) * (d : ℤ) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left h2n _) (dvd_mul_of_dvd_left h2m_pref _)
  have hne_md : ((2 : ℤ) ^ valSum a (2 * L)) ∣ (n * (e : ℤ) - m * (d : ℤ)) :=
    coprime_dvd_of_dvd_mul_left (isCoprime_two_pow_three_pow _ _) h3_ne_md
  have hm' : 3 * (3 : ℤ) ^ L * m =
      (2 : ℤ) ^ valSum a L * (2 : ℤ) ^ a L * v -
      (3 * (affConst a L : ℤ) + (2 : ℤ) ^ valSum a L) * (e : ℤ) := by
    have hpow3 : 3 * (3 : ℤ) ^ L = (3 : ℤ) ^ (L + 1) := by rw [pow_succ']
    have hpow2 : (2 : ℤ) ^ valSum a L * (2 : ℤ) ^ a L = (2 : ℤ) ^ valSum a (L + 1) := by
      rw [valSum_succ, pow_add]
    have hC : 3 * (affConst a L : ℤ) + (2 : ℤ) ^ valSum a L = (affConst a (L + 1) : ℤ) := by
      simp [affConst]
    rw [hpow3, hpow2, hC]
    exact hm
  have hdet := reconstruction_det_identity
    ((2 : ℤ) ^ valSum a L) ((3 : ℤ) ^ L) (affConst a L : ℤ) ((2 : ℤ) ^ a L)
    u (d : ℤ) v (e : ℤ) n m hn hm'
  rw [← valSum_add_futureSum a L, pow_add] at hne_md
  rcases hne_md with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpos : ((2 : ℤ) ^ valSum a L) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  calc (2 : ℤ) ^ valSum a L * ((3 * u + (d : ℤ)) * (e : ℤ) - (2 : ℤ) ^ a L * v * (d : ℤ))
      = 3 * (3 : ℤ) ^ L * (n * (e : ℤ) - m * (d : ℤ)) := hdet.symm
    _ = 3 * (3 : ℤ) ^ L * ((2 : ℤ) ^ valSum a L * (2 : ℤ) ^ futureSum a L * k) := by rw [hk]
    _ = (2 : ℤ) ^ valSum a L * ((3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L * k) := by
        rw [pow_succ']; ring

/-- **Nonzero Determinant Height Product Bound:** Whenever the consecutive determinant `Δ_L ≠ 0`
for height-minimizing vectors at scales `L ≥ 1` and `L + 1`,
`3^L * 2^{B_L - a_L} ≤ H_L * H_{L+1}` and `6^L ≤ 2 * H_L * H_{L+1}`. -/
theorem nonzero_det_height_product (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) {L : ℕ} (hL1 : 1 ≤ L)
    {u v : ℤ} {d e : ℕ}
    (hL : MiddleCompatible a L u d) (hL' : MiddleCompatible a (L + 1) v e)
    (hu : max u.natAbs d ≤ reconHeight a L) (hv : max v.natAbs e ≤ reconHeight a (L + 1))
    (hdet_ne : (3 * u + (d : ℤ)) * (e : ℤ) - (2 : ℤ) ^ a L * v * (d : ℤ) ≠ 0) :
    3 ^ L * 2 ^ (futureSum a L - a L) ≤ reconHeight a L * reconHeight a (L + 1) ∧
    6 ^ L ≤ 2 * (reconHeight a L * reconHeight a (L + 1)) := by
  set Δ : ℤ := (3 * u + (d : ℤ)) * (e : ℤ) - (2 : ℤ) ^ a L * v * (d : ℤ)
  have hdvd : ((3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L) ∣ Δ :=
    consecutive_det_dvd a L hL hL'
  have hlow : (3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L ≤ |Δ| :=
    int_le_abs_of_dvd (by positivity) hdet_ne hdvd
  have hu_le : |u| ≤ (reconHeight a L : ℤ) := by
    have : u.natAbs ≤ reconHeight a L := le_trans (le_max_left _ _) hu
    have h1 : |u| = (u.natAbs : ℤ) := Int.abs_eq_natAbs u
    rw [h1]; exact_mod_cast this
  have hd_le : (d : ℤ) ≤ (reconHeight a L : ℤ) := by
    exact_mod_cast le_trans (le_max_right _ _) hu
  have hv_le : |v| ≤ (reconHeight a (L + 1) : ℤ) := by
    have : v.natAbs ≤ reconHeight a (L + 1) := le_trans (le_max_left _ _) hv
    have h1 : |v| = (v.natAbs : ℤ) := Int.abs_eq_natAbs v
    rw [h1]; exact_mod_cast this
  have he_le : (e : ℤ) ≤ (reconHeight a (L + 1) : ℤ) := by
    exact_mod_cast le_trans (le_max_right _ _) hv
  have hup : |Δ| ≤ (4 + (2 : ℤ) ^ a L) * ((reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ)) := by
    have htri : |Δ| ≤ |(3 * u + (d : ℤ)) * (e : ℤ)| + |(2 : ℤ) ^ a L * v * (d : ℤ)| :=
      abs_sub _ _
    have h1 : |(3 * u + (d : ℤ)) * (e : ℤ)| ≤ 4 * (reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ) := by
      have habs_e : |(e : ℤ)| = (e : ℤ) := abs_of_nonneg (Nat.cast_nonneg e)
      rw [abs_mul, habs_e]
      have h3u : |3 * u + (d : ℤ)| ≤ 4 * (reconHeight a L : ℤ) := by
        have habs_d : |(d : ℤ)| = (d : ℤ) := abs_of_nonneg (Nat.cast_nonneg d)
        have hadd := abs_add_le (3 * u) (d : ℤ)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3), habs_d] at hadd
        linarith
      nlinarith [Nat.cast_nonneg (α := ℤ) (reconHeight a (L + 1))]
    have h2 : |(2 : ℤ) ^ a L * v * (d : ℤ)| ≤
        (2 : ℤ) ^ a L * (reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ) := by
      have habs_d : |(d : ℤ)| = (d : ℤ) := abs_of_nonneg (Nat.cast_nonneg d)
      have habs_2 : |(2 : ℤ) ^ a L| = (2 : ℤ) ^ a L := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_mul, habs_2, habs_d]
      have : (2 : ℤ) ^ a L * |v| * (d : ℤ) ≤
          (2 : ℤ) ^ a L * (reconHeight a (L + 1) : ℤ) * (reconHeight a L : ℤ) := by
        calc (2 : ℤ) ^ a L * |v| * (d : ℤ)
            ≤ (2 : ℤ) ^ a L * (reconHeight a (L + 1) : ℤ) * (d : ℤ) := by gcongr
          _ ≤ (2 : ℤ) ^ a L * (reconHeight a (L + 1) : ℤ) * (reconHeight a L : ℤ) := by gcongr
      linarith
    linarith
  have h4_le : (4 : ℤ) + (2 : ℤ) ^ a L ≤ 3 * (2 : ℤ) ^ a L := by
    have haL : 1 ≤ a L := ha L
    have h2_ge : (2 : ℤ) ≤ (2 : ℤ) ^ a L := by
      have : 2 ^ 1 ≤ 2 ^ a L := Nat.pow_le_pow_right (by decide) haL
      exact_mod_cast this
    linarith
  have hH_nn : (0 : ℤ) ≤ (reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ) := by positivity
  have hcomb : (3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L ≤
      3 * (2 : ℤ) ^ a L * ((reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ)) := by
    calc (3 : ℤ) ^ (L + 1) * (2 : ℤ) ^ futureSum a L
        ≤ |Δ| := hlow
      _ ≤ (4 + (2 : ℤ) ^ a L) * ((reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ)) := hup
      _ ≤ (3 * (2 : ℤ) ^ a L) * ((reconHeight a L : ℤ) * (reconHeight a (L + 1) : ℤ)) :=
          mul_le_mul_of_nonneg_right h4_le hH_nn
  have hB_ge : a L + (L - 1) ≤ futureSum a L := by
    have h1 : valSum (shiftSeq a L) L = valSum (shiftSeq a L) (1 + (L - 1)) := by
      congr 1; omega
    rw [futureSum_eq_shift, h1, valSum_add]
    have hfirst : valSum (shiftSeq a L) 1 = a L := by
      simp [valSum, shiftSeq]
    have hrest : L - 1 ≤ valSum (shiftSeq (shiftSeq a L) 1) (L - 1) :=
      le_valSum _ (fun i => ha _) (L - 1)
    omega
  have hB_split : a L + (futureSum a L - a L) = futureSum a L := by omega
  have hcomb_nat : 3 ^ (L + 1) * 2 ^ futureSum a L ≤
      3 * 2 ^ a L * (reconHeight a L * reconHeight a (L + 1)) := by
    exact_mod_cast hcomb
  have hfirst : 3 ^ L * 2 ^ (futureSum a L - a L) ≤ reconHeight a L * reconHeight a (L + 1) := by
    have hpowB : 2 ^ futureSum a L = 2 ^ a L * 2 ^ (futureSum a L - a L) := by
      rw [← pow_add, hB_split]
    have hfac : 3 ^ (L + 1) * 2 ^ futureSum a L =
        3 * 2 ^ a L * (3 ^ L * 2 ^ (futureSum a L - a L)) := by
      rw [hpowB, pow_succ']
      ring
    rw [hfac] at hcomb_nat
    exact Nat.le_of_mul_le_mul_left hcomb_nat (by positivity)
  refine ⟨hfirst, ?_⟩
  have h6_le : 6 ^ L ≤ 2 * (3 ^ L * 2 ^ (futureSum a L - a L)) := by
    have h6 : 6 ^ L = 3 ^ L * 2 ^ L := by
      rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
    have h2L : 2 ^ L ≤ 2 * 2 ^ (futureSum a L - a L) := by
      have hle : L ≤ 1 + (futureSum a L - a L) := by omega
      calc 2 ^ L ≤ 2 ^ (1 + (futureSum a L - a L)) := Nat.pow_le_pow_right (by decide) hle
        _ = 2 * 2 ^ (futureSum a L - a L) := by rw [pow_add, pow_one]
    rw [h6]
    calc 3 ^ L * 2 ^ L ≤ 3 ^ L * (2 * 2 ^ (futureSum a L - a L)) :=
          Nat.mul_le_mul_left _ h2L
      _ = 2 * (3 ^ L * 2 ^ (futureSum a L - a L)) := by ring
  omega

/-- Rationality of a valuation sequence: there exist `P : ℤ`, `Q > 0` satisfying all prefix
2-adic congruences `2^{S_n} ∣ 3^n P + C_n Q`. -/
def RationalWord (a : ℕ → ℕ) : Prop :=
  ∃ P : ℤ, ∃ Q : ℕ, 0 < Q ∧
    ∀ n : ℕ, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ))

/-- **Eventual Determinant Vanishing Forces Rationality:** If consecutive determinants between
minimizing vectors vanish for all `L ≥ L₀`, then `RationalWord a`. -/
theorem eventually_zero_det_implies_rational (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (u : ℕ → ℤ) (d : ℕ → ℕ)
    (hmc : ∀ L, MiddleCompatible a L (u L) (d L))
    (hmin : ∀ L, max (u L).natAbs (d L) ≤ reconHeight a L)
    (L₀ : ℕ)
    (hzero : ∀ L ≥ L₀,
      (3 * u L + (d L : ℤ)) * (d (L + 1) : ℤ) - (2 : ℤ) ^ a L * u (L + 1) * (d L : ℤ) = 0) :
    RationalWord a := by
  choose n hn_eq hn_2 using fun L => (hmc L).2
  have hd_pos : ∀ L, 0 < d L := fun L => (hmc L).1
  have hstep : ∀ L ≥ L₀, n L * (d (L + 1) : ℤ) = n (L + 1) * (d L : ℤ) := by
    intro L hL
    have hm' : 3 * (3 : ℤ) ^ L * n (L + 1) =
        (2 : ℤ) ^ valSum a L * (2 : ℤ) ^ a L * u (L + 1) -
        (3 * (affConst a L : ℤ) + (2 : ℤ) ^ valSum a L) * (d (L + 1) : ℤ) := by
      have hpow3 : 3 * (3 : ℤ) ^ L = (3 : ℤ) ^ (L + 1) := by rw [pow_succ']
      have hpow2 : (2 : ℤ) ^ valSum a L * (2 : ℤ) ^ a L = (2 : ℤ) ^ valSum a (L + 1) := by
        rw [valSum_succ, pow_add]
      have hC : 3 * (affConst a L : ℤ) + (2 : ℤ) ^ valSum a L = (affConst a (L + 1) : ℤ) := by
        simp [affConst]
      rw [hpow3, hpow2, hC]
      exact hn_eq (L + 1)
    have hdet := reconstruction_det_identity
      ((2 : ℤ) ^ valSum a L) ((3 : ℤ) ^ L) (affConst a L : ℤ) ((2 : ℤ) ^ a L)
      (u L) (d L : ℤ) (u (L + 1)) (d (L + 1) : ℤ) (n L) (n (L + 1)) (hn_eq L) hm'
    rw [hzero L hL, mul_zero] at hdet
    have h3ne : (3 * (3 : ℤ) ^ L) ≠ 0 := by positivity
    have hsub0 : n L * (d (L + 1) : ℤ) - n (L + 1) * (d L : ℤ) = 0 :=
      (mul_eq_zero.mp hdet).resolve_left h3ne
    linarith
  have hprop : ∀ k : ℕ, n L₀ * (d (L₀ + k) : ℤ) = n (L₀ + k) * (d L₀ : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep (L₀ + k) (by omega)
      have hdk : (d (L₀ + k) : ℤ) ≠ 0 := by exact_mod_cast (hd_pos (L₀ + k)).ne'
      apply mul_right_cancel₀ hdk
      calc n L₀ * (d (L₀ + (k + 1)) : ℤ) * (d (L₀ + k) : ℤ)
          = (n L₀ * (d (L₀ + k) : ℤ)) * (d (L₀ + k + 1) : ℤ) := by ring
        _ = (n (L₀ + k) * (d L₀ : ℤ)) * (d (L₀ + k + 1) : ℤ) := by rw [ih]
        _ = (n (L₀ + k) * (d (L₀ + k + 1) : ℤ)) * (d L₀ : ℤ) := by ring
        _ = (n (L₀ + k + 1) * (d (L₀ + k) : ℤ)) * (d L₀ : ℤ) := by rw [hs]
        _ = n (L₀ + (k + 1)) * (d L₀ : ℤ) * (d (L₀ + k) : ℤ) := by ring
  refine ⟨n L₀, d L₀, hd_pos L₀, fun m => ?_⟩
  set L := max L₀ (2 * valSum a m + m)
  have hL_ge : L₀ ≤ L := le_max_left _ _
  have hL_m : 2 * valSum a m + m ≤ L := le_max_right _ _
  have hpropL : n L₀ * (d L : ℤ) = n L * (d L₀ : ℤ) := by
    have h := hprop (L - L₀)
    rwa [Nat.add_sub_cancel' hL_ge] at h
  have hdvd_mul : ((2 : ℤ) ^ valSum a (2 * L)) ∣
      (d L : ℤ) * ((3 : ℤ) ^ (2 * L) * n L₀ + (affConst a (2 * L) : ℤ) * (d L₀ : ℤ)) := by
    have heq : (d L : ℤ) * ((3 : ℤ) ^ (2 * L) * n L₀ + (affConst a (2 * L) : ℤ) * (d L₀ : ℤ)) =
        (d L₀ : ℤ) * ((3 : ℤ) ^ (2 * L) * n L + (affConst a (2 * L) : ℤ) * (d L : ℤ)) := by
      have : (3 : ℤ) ^ (2 * L) * (n L₀ * (d L : ℤ)) = (3 : ℤ) ^ (2 * L) * (n L * (d L₀ : ℤ)) := by
        rw [hpropL]
      linarith
    rw [heq]
    exact dvd_mul_of_dvd_right (hn_2 L) _
  set v := (d L).factorization 2
  have hv_dvd : 2 ^ v ∣ d L := Nat.ordProj_dvd (d L) 2
  set d' := d L / 2 ^ v
  have hdL_eq : d L = 2 ^ v * d' := (Nat.mul_div_cancel' hv_dvd).symm
  have hd'_odd : ¬ (2 ∣ d') := by
    intro h2
    have hpow : 2 ^ (v + 1) ∣ d L := by
      rw [hdL_eq, pow_succ]
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (hd_pos L).ne').mp hpow
    omega
  have hdL_le_sqrt : d L ≤ Nat.sqrt (reconMod a L) :=
    le_trans (le_trans (le_max_right _ _) (hmin L)) (reconHeight_le_sqrt_reconMod a L)
  have h2v_sq : 2 ^ (2 * v) ≤ reconMod a L := by
    have h1 : 2 ^ v ≤ d L := Nat.le_of_dvd (hd_pos L) hv_dvd
    calc 2 ^ (2 * v) = 2 ^ v * 2 ^ v := by rw [two_mul, pow_add]
      _ ≤ d L * d L := Nat.mul_le_mul h1 h1
      _ ≤ Nat.sqrt (reconMod a L) * Nat.sqrt (reconMod a L) := Nat.mul_le_mul hdL_le_sqrt hdL_le_sqrt
      _ ≤ reconMod a L := Nat.sqrt_le (reconMod a L)
  have hv_Sm_le : v + valSum a m ≤ valSum a (2 * L) := by
    have hSL : L ≤ valSum a L := le_valSum a ha L
    have hS2L : 2 * L ≤ valSum a (2 * L) := le_valSum a ha (2 * L)
    have h6_eq : 6 ^ L = 3 ^ L * 2 ^ L := by
      rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
    have h8_eq : 8 ^ L = 2 ^ (3 * L) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have h2_ineq : 2 ^ (2 * (v + valSum a m)) ≤ 2 ^ (2 * valSum a (2 * L)) := by
      calc 2 ^ (2 * (v + valSum a m))
          = 2 ^ (2 * v) * 2 ^ (2 * valSum a m) := by rw [mul_add, pow_add]
        _ ≤ reconMod a L * 2 ^ (2 * valSum a m) := Nat.mul_le_mul_right _ h2v_sq
        _ = 3 ^ L * 2 ^ futureSum a L * 2 ^ (2 * valSum a m) := rfl
        _ ≤ 3 ^ L * 2 ^ futureSum a L * 2 ^ L :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 6 ^ L * 2 ^ futureSum a L := by rw [h6_eq]; ring
        _ ≤ 8 ^ L * 2 ^ futureSum a L :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) L)
        _ = 2 ^ (3 * L + futureSum a L) := by rw [h8_eq, pow_add]
        _ ≤ 2 ^ (valSum a (2 * L) + valSum a L + futureSum a L) :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ (2 * valSum a (2 * L)) := by
            congr 1; have := valSum_add_futureSum a L; omega
    have hle2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_ineq
    omega
  have hdvd_vSm : ((2 : ℤ) ^ (v + valSum a m)) ∣
      ((2 : ℤ) ^ v * (d' : ℤ) * ((3 : ℤ) ^ (2 * L) * n L₀ + (affConst a (2 * L) : ℤ) * (d L₀ : ℤ))) := by
    have hcast : (d L : ℤ) = (2 : ℤ) ^ v * (d' : ℤ) := by exact_mod_cast hdL_eq
    rw [← hcast]
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hv_Sm_le) hdvd_mul
  rw [pow_add] at hdvd_vSm
  have hdvd_Sm' : ((2 : ℤ) ^ valSum a m) ∣
      ((d' : ℤ) * ((3 : ℤ) ^ (2 * L) * n L₀ + (affConst a (2 * L) : ℤ) * (d L₀ : ℤ))) := by
    rcases hdvd_vSm with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2v_ne : ((2 : ℤ) ^ v) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2v_ne
    linarith
  have hcop_d' : IsCoprime ((2 : ℤ) ^ valSum a m) (d' : ℤ) := by
    have hc : Nat.Coprime (2 ^ valSum a m) d' :=
      ((Nat.prime_two.coprime_iff_not_dvd).mpr hd'_odd).pow_left _
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc
  have hdvd_2L : ((2 : ℤ) ^ valSum a m) ∣
      ((3 : ℤ) ^ (2 * L) * n L₀ + (affConst a (2 * L) : ℤ) * (d L₀ : ℤ)) :=
    coprime_dvd_of_dvd_mul_left hcop_d' hdvd_Sm'
  exact affConst_prefix_dvd a (by omega) (n L₀) (d L₀ : ℤ) hdvd_2L

/-- Every rational word admits a reduced representation `(P, Q)` with `Q > 0` and `Odd Q`. -/
theorem rational_word_odd_reduced (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (hr : RationalWord a) :
    ∃ P : ℤ, ∃ Q : ℕ, 0 < Q ∧ Odd Q ∧
      ∀ n : ℕ, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)) := by
  rcases hr with ⟨P, Q, hQpos, hcong⟩
  set g : ℕ := Int.gcd P (Q : ℤ)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
    intro h0
    have hQ0 : (Q : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp h0).2
    omega)
  have hg_dvd_P : (g : ℤ) ∣ P := Int.gcd_dvd_left P (Q : ℤ)
  have hg_dvd_Q : g ∣ Q := by
    have h := Int.gcd_dvd_right P (Q : ℤ)
    exact_mod_cast h
  rcases hg_dvd_P with ⟨P', hP'⟩
  rcases hg_dvd_Q with ⟨Q', hQ'⟩
  have hQ'pos : 0 < Q' := by
    by_contra h0
    have : Q' = 0 := by omega
    rw [this, mul_zero] at hQ'
    omega
  set vg := g.factorization 2
  have hvg_dvd : 2 ^ vg ∣ g := Nat.ordProj_dvd g 2
  set g' := g / 2 ^ vg
  have hg_eq : g = 2 ^ vg * g' := (Nat.mul_div_cancel' hvg_dvd).symm
  have hg'_odd : ¬ (2 ∣ g') := by
    intro h2
    have hpow : 2 ^ (vg + 1) ∣ g := by
      rw [hg_eq, pow_succ]
      rcases h2 with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hg_pos.ne').mp hpow
    omega
  have hcong' : ∀ n : ℕ,
      ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P' + (affConst a n : ℤ) * (Q' : ℤ)) := by
    intro n
    set m := valSum a n + vg + n
    have hm_le : valSum a n + vg ≤ valSum a m := by
      have := le_valSum a ha m
      omega
    have hcm := dvd_trans (pow_dvd_pow (2 : ℤ) hm_le) (hcong m)
    have hfac : (3 : ℤ) ^ m * P + (affConst a m : ℤ) * (Q : ℤ) =
        (2 : ℤ) ^ vg * (g' : ℤ) * ((3 : ℤ) ^ m * P' + (affConst a m : ℤ) * (Q' : ℤ)) := by
      have hQcast : (Q : ℤ) = (g : ℤ) * (Q' : ℤ) := by exact_mod_cast hQ'
      have hgcast : (g : ℤ) = (2 : ℤ) ^ vg * (g' : ℤ) := by exact_mod_cast hg_eq
      rw [hP', hQcast, hgcast]; ring
    rw [hfac, pow_add] at hcm
    have hcm' : ((2 : ℤ) ^ valSum a n) ∣
        (g' : ℤ) * ((3 : ℤ) ^ m * P' + (affConst a m : ℤ) * (Q' : ℤ)) := by
      rcases hcm with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hne : ((2 : ℤ) ^ vg) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linarith
    have hcop : IsCoprime ((2 : ℤ) ^ valSum a n) (g' : ℤ) := by
      have hc : Nat.Coprime (2 ^ valSum a n) g' :=
        ((Nat.prime_two.coprime_iff_not_dvd).mpr hg'_odd).pow_left _
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc
    exact affConst_prefix_dvd a (by omega) P' (Q' : ℤ) (coprime_dvd_of_dvd_mul_left hcop hcm')
  have hQ'_odd : Odd Q' := by
    by_contra hnot
    have h2Q' : 2 ∣ Q' := by
      rw [Nat.not_odd_iff_even] at hnot
      exact even_iff_two_dvd.mp hnot
    have h1 := hcong' 1
    have hS1 : 1 ≤ valSum a 1 := by simp [valSum]; exact ha 0
    have h2_dvd : (2 : ℤ) ∣ (3 * P' + (Q' : ℤ)) := by
      have h2 := dvd_trans (pow_dvd_pow (2 : ℤ) hS1) h1
      simpa [affConst, pow_one, valSum_zero] using h2
    have h2Q'_Z : (2 : ℤ) ∣ (Q' : ℤ) := by exact_mod_cast h2Q'
    have h2_3P' : (2 : ℤ) ∣ 3 * P' := by
      have := dvd_sub h2_dvd h2Q'_Z
      simpa using this
    have h2P' : (2 : ℤ) ∣ P' :=
      coprime_dvd_of_dvd_mul_left
        (by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (show Nat.Coprime 2 3 by decide)))
        h2_3P'
    have h2g_P : ((2 * g : ℕ) : ℤ) ∣ P := by
      rcases h2P' with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [hP', ht]; push_cast; ring
    have h2g_Q : ((2 * g : ℕ) : ℤ) ∣ (Q : ℤ) := by
      rcases h2Q' with ⟨t, ht⟩
      refine ⟨(t : ℤ), ?_⟩
      have hQcast : (Q : ℤ) = (g : ℤ) * (Q' : ℤ) := by exact_mod_cast hQ'
      have hQ'cast : (Q' : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ht
      rw [hQcast, hQ'cast]; push_cast; ring
    have h2g_dvd : 2 * g ∣ g := Int.dvd_gcd h2g_P h2g_Q
    have hle : 2 * g ≤ g := Nat.le_of_dvd hg_pos h2g_dvd
    omega
  exact ⟨P', Q', hQ'pos, hQ'_odd, hcong'⟩

/-- Rational trajectory numerators `z_n = (3^n P + C_n Q) / 2^{S_n}`. -/
def rationalNum (a : ℕ → ℕ) (P : ℤ) (Q n : ℕ) : ℤ :=
  ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)) / (2 : ℤ) ^ valSum a n

lemma rationalNum_spec (a : ℕ → ℕ) (P : ℤ) (Q : ℕ)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (n : ℕ) :
    (2 : ℤ) ^ valSum a n * rationalNum a P Q n =
      (3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ) :=
  Int.mul_ediv_cancel' (hcong n)

lemma rationalNum_zero (a : ℕ → ℕ) (P : ℤ) (Q : ℕ) : rationalNum a P Q 0 = P := by
  simp [rationalNum, affConst]

lemma rationalNum_step (a : ℕ → ℕ) (P : ℤ) (Q : ℕ)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (n : ℕ) :
    (2 : ℤ) ^ a n * rationalNum a P Q (n + 1) = 3 * rationalNum a P Q n + (Q : ℤ) := by
  have hpos : ((2 : ℤ) ^ valSum a n) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  calc (2 : ℤ) ^ valSum a n * ((2 : ℤ) ^ a n * rationalNum a P Q (n + 1))
      = (2 : ℤ) ^ valSum a (n + 1) * rationalNum a P Q (n + 1) := by
        rw [valSum_succ, pow_add]; ring
    _ = (3 : ℤ) ^ (n + 1) * P + (affConst a (n + 1) : ℤ) * (Q : ℤ) :=
        rationalNum_spec a P Q hcong (n + 1)
    _ = 3 * ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)) +
        (2 : ℤ) ^ valSum a n * (Q : ℤ) := by
        simp only [affConst, pow_succ']; push_cast; ring
    _ = 3 * ((2 : ℤ) ^ valSum a n * rationalNum a P Q n) +
        (2 : ℤ) ^ valSum a n * (Q : ℤ) := by rw [rationalNum_spec a P Q hcong n]
    _ = (2 : ℤ) ^ valSum a n * (3 * rationalNum a P Q n + (Q : ℤ)) := by ring

lemma rationalNum_odd (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (P : ℤ) (Q : ℕ) (hQodd : Odd Q)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (n : ℕ) :
    rationalNum a P Q n % 2 ≠ 0 := by
  have hst := rationalNum_step a P Q hcong n
  have ha1 : 1 ≤ a n := ha n
  have h2dvd : (2 : ℤ) ∣ 3 * rationalNum a P Q n + (Q : ℤ) := by
    rw [← hst]
    exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : a n ≠ 0)) _
  rcases hQodd with ⟨k, hk⟩
  have hQmod : (Q : ℤ) % 2 = 1 := by omega
  omega

lemma rationalNum_middleCompatible (a : ℕ → ℕ) (P : ℤ) (Q : ℕ) (hQ : 0 < Q)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (L : ℕ) :
    MiddleCompatible a L (rationalNum a P Q L) Q := by
  refine ⟨hQ, P, ?_, hcong (2 * L)⟩
  linarith [rationalNum_spec a P Q hcong L]

/-- Elementary `(3/2)^L` bound for every rational word's numerator trajectory. -/
lemma rationalNum_abs_le_three_halves (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) (P : ℤ) (Q : ℕ)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (L : ℕ) :
    (2 : ℤ) ^ L * (|rationalNum a P Q L| + (Q : ℤ)) ≤ (3 : ℤ) ^ L * (|P| + (Q : ℤ)) := by
  induction L with
  | zero => simp [rationalNum_zero]
  | succ L ih =>
    have hst := rationalNum_step a P Q hcong L
    have haL : (2 : ℤ) ≤ (2 : ℤ) ^ a L := by
      have : 2 ^ 1 ≤ 2 ^ a L := Nat.pow_le_pow_right (by decide) (ha L)
      exact_mod_cast this
    have h2z : 2 * |rationalNum a P Q (L + 1)| ≤ 3 * |rationalNum a P Q L| + (Q : ℤ) := by
      have h1 : 2 * |rationalNum a P Q (L + 1)| ≤ (2 : ℤ) ^ a L * |rationalNum a P Q (L + 1)| :=
        mul_le_mul_of_nonneg_right haL (abs_nonneg _)
      have h2 : (2 : ℤ) ^ a L * |rationalNum a P Q (L + 1)| = |3 * rationalNum a P Q L + (Q : ℤ)| := by
        rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ a L), ← abs_mul, hst]
      have h3 : |3 * rationalNum a P Q L + (Q : ℤ)| ≤ 3 * |rationalNum a P Q L| + (Q : ℤ) := by
        have habs_Q : |(Q : ℤ)| = (Q : ℤ) := abs_of_nonneg (Nat.cast_nonneg Q)
        calc |3 * rationalNum a P Q L + (Q : ℤ)|
            ≤ |3 * rationalNum a P Q L| + |(Q : ℤ)| := abs_add_le _ _
          _ = 3 * |rationalNum a P Q L| + (Q : ℤ) := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3), habs_Q]
      linarith
    have hstep_ineq : 2 * (|rationalNum a P Q (L + 1)| + (Q : ℤ)) ≤
        3 * (|rationalNum a P Q L| + (Q : ℤ)) := by
      have hQnn : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
      linarith
    calc (2 : ℤ) ^ (L + 1) * (|rationalNum a P Q (L + 1)| + (Q : ℤ))
        = (2 : ℤ) ^ L * (2 * (|rationalNum a P Q (L + 1)| + (Q : ℤ))) := by rw [pow_succ]; ring
      _ ≤ (2 : ℤ) ^ L * (3 * (|rationalNum a P Q L| + (Q : ℤ))) :=
          mul_le_mul_of_nonneg_left hstep_ineq (by positivity)
      _ = 3 * ((2 : ℤ) ^ L * (|rationalNum a P Q L| + (Q : ℤ))) := by ring
      _ ≤ 3 * ((3 : ℤ) ^ L * (|P| + (Q : ℤ))) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 : ℤ) ^ (L + 1) * (|P| + (Q : ℤ)) := by rw [pow_succ']; ring

/-- Elementary `(3/2)^L` upper bound on `reconHeight` on the rational branch. -/
theorem rational_word_height_le_three_halves (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hr : RationalWord a) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (reconHeight a L : ℝ) ≤ C * (3 / 2 : ℝ) ^ L := by
  rcases hr with ⟨P, Q, hQ, hcong⟩
  refine ⟨(|P| + Q : ℤ) + 1, by positivity, fun L => ?_⟩
  have hle : reconHeight a L ≤ max (rationalNum a P Q L).natAbs Q :=
    reconHeight_le a L (rationalNum_middleCompatible a P Q hQ hcong L)
  have hboundZ := rationalNum_abs_le_three_halves a ha P Q hcong L
  have hboundR : (2 : ℝ) ^ L * (|(rationalNum a P Q L : ℝ)| + (Q : ℝ)) ≤
      (3 : ℝ) ^ L * (|(P : ℝ)| + (Q : ℝ)) := by exact_mod_cast hboundZ
  have hmax_le : (reconHeight a L : ℝ) ≤ |(rationalNum a P Q L : ℝ)| + (Q : ℝ) := by
    have h1 : (reconHeight a L : ℝ) ≤ max ((rationalNum a P Q L).natAbs : ℝ) (Q : ℝ) := by
      exact_mod_cast hle
    have h2 : ((rationalNum a P Q L).natAbs : ℝ) = |(rationalNum a P Q L : ℝ)| :=
      natAbs_cast_real _
    rw [h2] at h1
    exact le_trans h1 (max_le (by linarith [Nat.cast_nonneg (α := ℝ) Q])
      (by linarith [abs_nonneg (rationalNum a P Q L : ℝ)]))
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hdiv : |(rationalNum a P Q L : ℝ)| + (Q : ℝ) ≤
      (|(P : ℝ)| + (Q : ℝ)) * (3 / 2 : ℝ) ^ L := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ h2L]
    linarith
  have hC : (|(P : ℝ)| + (Q : ℝ)) ≤ ((|P| + Q : ℤ) + 1 : ℝ) := by
    push_cast; linarith
  exact le_trans hmax_le (le_trans hdiv (mul_le_mul_of_nonneg_right hC (by positivity)))

/-! ### Drift-Sensitive Rational Height Bound via Generalized Shell-Packing Summability -/

/-- Signed shortcut map on `ℤ` with odd increment `Q`: `T_Q(2m) = m`, `T_Q(2m + 1) = (3(2m+1) + Q)/2`. -/
def shortStepQ (Q : ℕ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + (Q : ℤ)) / 2

/-- `t`-fold iterate of `shortStepQ Q`. -/
def shortIterQ (Q : ℕ) : ℕ → ℤ → ℤ
  | 0, x => x
  | t + 1, x => shortIterQ Q t (shortStepQ Q x)

lemma shortIterQ_add (Q : ℕ) (s t : ℕ) (x : ℤ) :
    shortIterQ Q (s + t) x = shortIterQ Q t (shortIterQ Q s x) := by
  induction s generalizing x with
  | zero => simp [shortIterQ]
  | succ s ih =>
    rw [Nat.succ_add, shortIterQ, ih, shortIterQ]

private lemma shortStepQ_two_mul_even (Q : ℕ) (x : ℤ) (h : x % 2 = 0) :
    2 * shortStepQ Q x = x := by
  simp only [shortStepQ, h, ↓reduceIte]
  omega

private lemma shortStepQ_two_mul_odd (Q : ℕ) (hQ : Odd Q) (x : ℤ) (h : x % 2 ≠ 0) :
    2 * shortStepQ Q x = 3 * x + (Q : ℤ) := by
  simp only [shortStepQ, h, ↓reduceIte]
  rcases hQ with ⟨k, hk⟩
  omega

private lemma shortIterQ_two_pow_mul (Q : ℕ) (k : ℕ) (y : ℤ) :
    shortIterQ Q k ((2 : ℤ) ^ k * y) = y := by
  induction k with
  | zero => simp [shortIterQ]
  | succ k ih =>
    rw [shortIterQ]
    have heven : ((2 : ℤ) ^ (k + 1) * y) % 2 = 0 := by
      have hmul : (2 : ℤ) ^ (k + 1) * y = 2 * ((2 : ℤ) ^ k * y) := by rw [pow_succ']; ring
      rw [hmul]
      exact Int.mul_emod_right 2 _
    have hstep : shortStepQ Q ((2 : ℤ) ^ (k + 1) * y) = (2 : ℤ) ^ k * y := by
      have h2 := shortStepQ_two_mul_even Q ((2 : ℤ) ^ (k + 1) * y) heven
      have hmul : (2 : ℤ) ^ (k + 1) * y = 2 * ((2 : ℤ) ^ k * y) := by rw [pow_succ']; ring
      linarith
    rw [hstep, ih]

private lemma shortIterQ_valSum_eq_rationalNum (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (P : ℤ) (Q : ℕ) (hQ : Odd Q)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (n : ℕ) :
    shortIterQ Q (valSum a n) P = rationalNum a P Q n := by
  induction n with
  | zero => simp [shortIterQ, rationalNum_zero]
  | succ n ih =>
    rw [valSum_succ, shortIterQ_add, ih]
    have hodd := rationalNum_odd a ha P Q hQ hcong n
    have hst := rationalNum_step a P Q hcong n
    have ha1 : 1 ≤ a n := ha n
    have han : a n = 1 + (a n - 1) := by omega
    rw [han, shortIterQ_add, shortIterQ, shortIterQ]
    have hfirst : shortStepQ Q (rationalNum a P Q n) =
        (2 : ℤ) ^ (a n - 1) * rationalNum a P Q (n + 1) := by
      have h2 := shortStepQ_two_mul_odd Q hQ (rationalNum a P Q n) hodd
      have hpow : (2 : ℤ) ^ a n = 2 * (2 : ℤ) ^ (a n - 1) := by
        conv_lhs => rw [han, pow_add, pow_one]
      rw [hpow] at hst
      linarith
    rw [hfirst]
    exact shortIterQ_two_pow_mul Q (a n - 1) (rationalNum a P Q (n + 1))

/-- Length-`b` parity word of `x` under `shortStepQ Q`. -/
def parVecQ (Q b : ℕ) (x : ℤ) : Fin b → Bool :=
  fun i => decide (shortIterQ Q i.val x % 2 ≠ 0)

/-- Number of odd branches in a parity word `w : Fin b → Bool`. -/
def wordOddCount {b : ℕ} (w : Fin b → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin b => w i = true)).card

private lemma parVecQ_eq_imp_two_pow_dvd (Q : ℕ) (hQ : Odd Q) :
    ∀ (b : ℕ) (x y : ℤ), parVecQ Q b x = parVecQ Q b y → ((2 : ℤ) ^ b ∣ x - y)
  | 0, x, y, _ => by simp
  | b + 1, x, y, h => by
    have h0 : parVecQ Q (b + 1) x ⟨0, Nat.succ_pos b⟩ =
        parVecQ Q (b + 1) y ⟨0, Nat.succ_pos b⟩ := congrFun h ⟨0, Nat.succ_pos b⟩
    simp only [parVecQ, shortIterQ] at h0
    have h0_iff : (x % 2 ≠ 0) ↔ (y % 2 ≠ 0) := by
      simpa [decide_eq_decide] using h0
    have htail : parVecQ Q b (shortStepQ Q x) = parVecQ Q b (shortStepQ Q y) := by
      funext i
      have hi := congrFun h i.succ
      simpa [parVecQ, shortIterQ] using hi
    have ih := parVecQ_eq_imp_two_pow_dvd Q hQ b (shortStepQ Q x) (shortStepQ Q y) htail
    by_cases hx : x % 2 = 0
    · have hy : y % 2 = 0 := by
        by_contra hne; exact (h0_iff.mpr hne) hx
      have h2x := shortStepQ_two_mul_even Q x hx
      have h2y := shortStepQ_two_mul_even Q y hy
      rcases ih with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [pow_succ']
      linarith
    · have hy : y % 2 ≠ 0 := h0_iff.mp hx
      have h2x := shortStepQ_two_mul_odd Q hQ x hx
      have h2y := shortStepQ_two_mul_odd Q hQ y hy
      have h3 : (2 : ℤ) ^ (b + 1) ∣ 3 * (x - y) := by
        rcases ih with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [pow_succ']
        linarith
      exact coprime_dvd_of_dvd_mul_left (isCoprime_two_pow_three_pow (b + 1) 1) (by simpa using h3)

private lemma wordOddCount_succ {b : ℕ} (w : Fin (b + 1) → Bool) :
    wordOddCount w =
      (if w 0 = true then 1 else 0) + wordOddCount (fun i : Fin b => w i.succ) := by
  unfold wordOddCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

private lemma wordOddCount_le {b : ℕ} (w : Fin b → Bool) : wordOddCount w ≤ b := by
  unfold wordOddCount
  calc (Finset.univ.filter (fun i : Fin b => w i = true)).card
      ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
    _ = b := by simp

private lemma shortIterQ_affine_abs_bound (Q : ℕ) (hQ : Odd Q) :
    ∀ (b : ℕ) (x : ℤ),
      (2 : ℤ) ^ b * |shortIterQ Q b x| ≤
        (3 : ℤ) ^ wordOddCount (parVecQ Q b x) * |x| + (Q : ℤ) * (3 : ℤ) ^ b
  | 0, x => by
    have hQnn : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
    simp [shortIterQ, wordOddCount]
  | b + 1, x => by
    have htail_eq : (fun i : Fin b => parVecQ Q (b + 1) x i.succ) = parVecQ Q b (shortStepQ Q x) := by
      funext i; simp [parVecQ, shortIterQ]
    have hwc := wordOddCount_succ (parVecQ Q (b + 1) x)
    rw [htail_eq] at hwc
    set q' := wordOddCount (parVecQ Q b (shortStepQ Q x))
    have hq'_le : q' ≤ b := wordOddCount_le _
    have ih := shortIterQ_affine_abs_bound Q hQ b (shortStepQ Q x)
    have hmul2 : (2 : ℤ) ^ (b + 1) * |shortIterQ Q (b + 1) x| ≤
        (3 : ℤ) ^ q' * (2 * |shortStepQ Q x|) + 2 * (Q : ℤ) * (3 : ℤ) ^ b := by
      rw [shortIterQ, pow_succ']
      have := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℤ) ≤ 2)
      linarith
    by_cases hx : x % 2 = 0
    · have hw0 : parVecQ Q (b + 1) x 0 = false := by
        simp [parVecQ, shortIterQ, hx]
      rw [hw0] at hwc
      have hwc' : wordOddCount (parVecQ Q (b + 1) x) = q' := by simpa using hwc
      rw [hwc']
      have h2x : 2 * |shortStepQ Q x| = |x| := by
        rw [← abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), ← abs_mul, shortStepQ_two_mul_even Q x hx]
      rw [h2x] at hmul2
      have hQ3 : (0 : ℤ) ≤ (Q : ℤ) * (3 : ℤ) ^ b := by positivity
      calc (2 : ℤ) ^ (b + 1) * |shortIterQ Q (b + 1) x|
          ≤ (3 : ℤ) ^ q' * |x| + 2 * (Q : ℤ) * (3 : ℤ) ^ b := hmul2
        _ ≤ (3 : ℤ) ^ q' * |x| + (Q : ℤ) * (3 : ℤ) ^ (b + 1) := by rw [pow_succ']; linarith
    · have hw0 : parVecQ Q (b + 1) x 0 = true := by
        simp [parVecQ, shortIterQ, hx]
      rw [hw0] at hwc
      have hwc' : wordOddCount (parVecQ Q (b + 1) x) = 1 + q' := by simpa using hwc
      rw [hwc']
      have h3eq : (3 : ℤ) ^ (1 + q') = 3 * (3 : ℤ) ^ q' := by rw [pow_add, pow_one]
      rw [h3eq]
      have h2x : 2 * |shortStepQ Q x| ≤ 3 * |x| + (Q : ℤ) := by
        have habs_Q : |(Q : ℤ)| = (Q : ℤ) := abs_of_nonneg (Nat.cast_nonneg Q)
        calc 2 * |shortStepQ Q x|
            = |2 * shortStepQ Q x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
          _ = |3 * x + (Q : ℤ)| := by rw [shortStepQ_two_mul_odd Q hQ x hx]
          _ ≤ |3 * x| + |(Q : ℤ)| := abs_add_le _ _
          _ = 3 * |x| + (Q : ℤ) := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3), habs_Q]
      have h3q_le : (3 : ℤ) ^ q' ≤ (3 : ℤ) ^ b := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hq'_le
      have h3q_nn : (0 : ℤ) ≤ (3 : ℤ) ^ q' := by positivity
      have hQnn : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
      calc (2 : ℤ) ^ (b + 1) * |shortIterQ Q (b + 1) x|
          ≤ (3 : ℤ) ^ q' * (2 * |shortStepQ Q x|) + 2 * (Q : ℤ) * (3 : ℤ) ^ b := hmul2
        _ ≤ (3 : ℤ) ^ q' * (3 * |x| + (Q : ℤ)) + 2 * (Q : ℤ) * (3 : ℤ) ^ b := by
            gcongr
        _ = 3 * (3 : ℤ) ^ q' * |x| + (Q : ℤ) * ((3 : ℤ) ^ q' + 2 * (3 : ℤ) ^ b) := by ring
        _ ≤ 3 * (3 : ℤ) ^ q' * |x| + (Q : ℤ) * (3 * (3 : ℤ) ^ b) := by
            have : (3 : ℤ) ^ q' + 2 * (3 : ℤ) ^ b ≤ 3 * (3 : ℤ) ^ b := by linarith
            gcongr
        _ = 3 * (3 : ℤ) ^ q' * |x| + (Q : ℤ) * (3 : ℤ) ^ (b + 1) := by rw [pow_succ']

private lemma sum_pow_wordOddCount (c : ℝ) :
    ∀ b : ℕ, ∑ w : Fin b → Bool, c ^ wordOddCount w = (1 + c) ^ b
  | 0 => by simp [wordOddCount]
  | b + 1 => by
    let e : (Fin (b + 1) → Bool) ≃ Bool × (Fin b → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨h, t⟩ => by simp }
    rw [Fintype.sum_equiv e _ (fun p => (if p.1 = true then c else 1) * c ^ wordOddCount p.2)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, ← Finset.mul_sum,
        sum_pow_wordOddCount c b, pow_succ']
      ring
    · intro w
      simp only [e, Equiv.coe_fn_mk, wordOddCount_succ w]
      by_cases hw : w 0 = true
      · simp [hw, pow_add]
      · simp [hw]

private lemma card_int_box_same_parVec (Q : ℕ) (hQ : Odd Q) (b : ℕ) (w : Fin b → Bool) :
    ((Finset.Ioo (-((2 : ℤ) ^ b)) ((2 : ℤ) ^ b)).filter (fun x => parVecQ Q b x = w)).card ≤ 2 := by
  set S := (Finset.Ioo (-((2 : ℤ) ^ b)) ((2 : ℤ) ^ b)).filter (fun x => parVecQ Q b x = w)
  have hsub : S ⊆ (S.filter (fun x => x < 0)) ∪ (S.filter (fun x => 0 ≤ x)) := by
    intro x hx
    by_cases hlt : x < 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, not_lt.mp hlt⟩)
  have hneg_le : (S.filter (fun x => x < 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo, S] at hx hy
    have hdvd : (2 : ℤ) ^ b ∣ x - y :=
      parVecQ_eq_imp_two_pow_dvd Q hQ b x y (hx.1.2.trans hy.1.2.symm)
    by_contra hne
    have hge : (2 : ℤ) ^ b ≤ |x - y| := int_le_abs_of_dvd (by positivity) (sub_ne_zero.mpr hne) hdvd
    have hlt : |x - y| < (2 : ℤ) ^ b := by rw [abs_lt]; constructor <;> linarith
    linarith
  have hpos_le : (S.filter (fun x => 0 ≤ x)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_Ioo, S] at hx hy
    have hdvd : (2 : ℤ) ^ b ∣ x - y :=
      parVecQ_eq_imp_two_pow_dvd Q hQ b x y (hx.1.2.trans hy.1.2.symm)
    by_contra hne
    have hge : (2 : ℤ) ^ b ≤ |x - y| := int_le_abs_of_dvd (by positivity) (sub_ne_zero.mpr hne) hdvd
    have hlt : |x - y| < (2 : ℤ) ^ b := by rw [abs_lt]; constructor <;> linarith
    linarith
  calc S.card ≤ ((S.filter (fun x => x < 0)) ∪ (S.filter (fun x => 0 ≤ x))).card :=
        Finset.card_le_card hsub
    _ ≤ (S.filter (fun x => x < 0)).card + (S.filter (fun x => 0 ≤ x)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hneg_le hpos_le

private lemma card_escape_box_bound (Q : ℕ) (hQ : Odd Q) {b : ℕ} (hb2 : 2 ≤ b)
    (hbQ : 4 * Q * 3 ^ b < 4 ^ b) :
    (((Finset.Ioo (-((2 : ℤ) ^ b)) ((2 : ℤ) ^ b)).filter
        (fun x => (2 : ℤ) ^ (b - 1) ≤ |shortIterQ Q b x|)).card : ℝ) ≤
      4 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by
  set E := (Finset.Ioo (-((2 : ℤ) ^ b)) ((2 : ℤ) ^ b)).filter
      (fun x => (2 : ℤ) ^ (b - 1) ≤ |shortIterQ Q b x|)
  set W := Finset.univ.filter (fun w : Fin b → Bool => 2 ^ (b - 2) < 3 ^ wordOddCount w)
  -- Every x ∈ E has parVecQ Q b x ∈ W
  have hE_to_W : ∀ x ∈ E, parVecQ Q b x ∈ W := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ioo, E] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W]
    have haff := shortIterQ_affine_abs_bound Q hQ b x
    have hxabs : |x| ≤ (2 : ℤ) ^ b := by rw [abs_le]; constructor <;> linarith
    have hQlt : (Q : ℤ) * (3 : ℤ) ^ b < (2 : ℤ) ^ b * (2 : ℤ) ^ (b - 2) := by
      have h4b : (4 : ℤ) ^ b = 4 * (2 : ℤ) ^ b * (2 : ℤ) ^ (b - 2) := by
        have h1 : (4 : ℤ) ^ b = (2 : ℤ) ^ b * (2 : ℤ) ^ b := by
          rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow]
        have h2 : (2 : ℤ) ^ b = 4 * (2 : ℤ) ^ (b - 2) := by
          have : b = 2 + (b - 2) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        rw [h1]; conv_lhs => rhs; rw [h2]
        ring
      have hltZ : 4 * (Q : ℤ) * (3 : ℤ) ^ b < (4 : ℤ) ^ b := by exact_mod_cast hbQ
      linarith
    have hlow : (2 : ℤ) ^ b * (2 : ℤ) ^ (b - 1) ≤ (2 : ℤ) ^ b * |shortIterQ Q b x| :=
      mul_le_mul_of_nonneg_left hx.2 (by positivity)
    have hhalf : (2 : ℤ) ^ (b - 1) = 2 * (2 : ℤ) ^ (b - 2) := by
      have : b - 1 = 1 + (b - 2) := by omega
      rw [this, pow_add, pow_one]
    have hup : (3 : ℤ) ^ wordOddCount (parVecQ Q b x) * |x| ≤
        (3 : ℤ) ^ wordOddCount (parVecQ Q b x) * (2 : ℤ) ^ b :=
      mul_le_mul_of_nonneg_left hxabs (by positivity)
    have hstrict : (2 : ℤ) ^ b * (2 : ℤ) ^ (b - 2) <
        (2 : ℤ) ^ b * (3 : ℤ) ^ wordOddCount (parVecQ Q b x) := by
      rw [hhalf] at hlow
      linarith
    have hlt_int : (2 : ℤ) ^ (b - 2) < (3 : ℤ) ^ wordOddCount (parVecQ Q b x) :=
      lt_of_mul_lt_mul_left hstrict (by positivity)
    exact_mod_cast hlt_int
  -- Fiber count: |E| ≤ 2 * |W|
  have hE_le_2W : E.card ≤ 2 * W.card := by
    have hfib : E.card = ∑ w ∈ W, (E.filter (fun x => parVecQ Q b x = w)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hE_to_W]
    rw [hfib]
    calc ∑ w ∈ W, (E.filter (fun x => parVecQ Q b x = w)).card
        ≤ ∑ _w ∈ W, 2 := by
          apply Finset.sum_le_sum
          intro w _
          calc (E.filter (fun x => parVecQ Q b x = w)).card
              ≤ ((Finset.Ioo (-((2 : ℤ) ^ b)) ((2 : ℤ) ^ b)).filter (fun x => parVecQ Q b x = w)).card :=
                Finset.card_le_card (fun x hx => by
                  simp only [Finset.mem_filter, E] at hx ⊢
                  exact ⟨hx.1.1, hx.2⟩)
            _ ≤ 2 := card_int_box_same_parVec Q hQ b w
      _ = 2 * W.card := by simp [mul_comm]
  -- Bound |W| ≤ 2 * ((1 + √3) / √2)^b
  have hW_bound : (W.card : ℝ) ≤ 2 * ((1 + Real.sqrt 3) / Real.sqrt 2) ^ b := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hterm : ∀ w ∈ W, (Real.sqrt 2) ^ b ≤ 2 * (Real.sqrt 3) ^ wordOddCount w := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W] at hw
      have hsq : ((Real.sqrt 2) ^ b) ^ 2 ≤ (2 * (Real.sqrt 3) ^ wordOddCount w) ^ 2 := by
        have h2sq : ((Real.sqrt 2) ^ b) ^ 2 = (2 : ℝ) ^ b := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h3sq : ((Real.sqrt 3) ^ wordOddCount w) ^ 2 = (3 : ℝ) ^ wordOddCount w := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        rw [h2sq, mul_pow, h3sq]
        have hwR : (2 : ℝ) ^ (b - 2) < (3 : ℝ) ^ wordOddCount w := by exact_mod_cast hw
        have hb_eq : (2 : ℝ) ^ b = 4 * (2 : ℝ) ^ (b - 2) := by
          have : b = 2 + (b - 2) := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        linarith
      nlinarith [pow_nonneg (Real.sqrt_nonneg 2) b, pow_nonneg (Real.sqrt_nonneg 3) (wordOddCount w)]
    have hsum_le : (W.card : ℝ) * (Real.sqrt 2) ^ b ≤ 2 * (1 + Real.sqrt 3) ^ b := by
      calc (W.card : ℝ) * (Real.sqrt 2) ^ b
          = ∑ _w ∈ W, (Real.sqrt 2) ^ b := by simp
        _ ≤ ∑ w ∈ W, 2 * (Real.sqrt 3) ^ wordOddCount w := Finset.sum_le_sum hterm
        _ = 2 * ∑ w ∈ W, (Real.sqrt 3) ^ wordOddCount w := by rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ w : Fin b → Bool, (Real.sqrt 3) ^ wordOddCount w := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Finset.sum_le_univ_sum_of_nonneg (fun w => by positivity)
        _ = 2 * (1 + Real.sqrt 3) ^ b := by rw [sum_pow_wordOddCount]
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hsqrt2_pos b)]
    exact hsum_le
  have hE_R : (E.card : ℝ) ≤ 2 * (W.card : ℝ) := by exact_mod_cast hE_le_2W
  linarith

/-- **Generalized Odd-Increment Reciprocal Summability** (Moonshot #11, Theorem 1):
If an unbounded rational numerator orbit `(z_n)` has odd denominator `Q > 0`, then its
partial reciprocal sums `∑_{j < L} 1 / |z_j|` are uniformly bounded! -/
private lemma unbounded_rationalNum_recip_bounded (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (P : ℤ) (Q : ℕ) (hQpos : 0 < Q) (hQodd : Odd Q)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * P + (affConst a n : ℤ) * (Q : ℤ)))
    (hunb : ∀ B : ℕ, ∃ n, B < (rationalNum a P Q n).natAbs) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L : ℕ, ∑ j ∈ Finset.range L, (1 : ℝ) / |(rationalNum a P Q j : ℝ)| ≤ M := by
  -- Step 1: t ↦ shortIterQ Q t P is injective
  have hinj : Function.Injective (fun t => shortIterQ Q t P) := by
    intro t₁ t₂ heq
    dsimp only at heq
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    set p := t₂ - t₁
    have hp : 0 < p := by omega
    have hper : ∀ t ≥ t₁, shortIterQ Q (t + p) P = shortIterQ Q t P := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h1 : t₁ + k + p = t₂ + k := by omega
      rw [h1, shortIterQ_add, shortIterQ_add, ← heq]
    have hfin : ∀ t : ℕ, ∃ s < t₂, shortIterQ Q t P = shortIterQ Q s P := by
      intro t
      by_cases htl : t < t₂
      · exact ⟨t, htl, rfl⟩
      · set r := (t - t₁) % p
        have hr_lt : r < p := Nat.mod_lt _ hp
        refine ⟨t₁ + r, by omega, ?_⟩
        set q := (t - t₁) / p
        have ht_eq : t = t₁ + r + q * p := by
          have hdm := Nat.div_add_mod (t - t₁) p
          have h1 : p * q + r = t - t₁ := hdm
          have h2 : q * p = p * q := Nat.mul_comm q p
          omega
        have hstep_q : ∀ m : ℕ, shortIterQ Q (t₁ + r + m * p) P = shortIterQ Q (t₁ + r) P := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ihm]
        rw [ht_eq, hstep_q]
    set B := (Finset.range t₂).sup (fun s => (shortIterQ Q s P).natAbs)
    obtain ⟨n, hn⟩ := hunb B
    obtain ⟨s, hs, hseq⟩ := hfin (valSum a n)
    rw [shortIterQ_valSum_eq_rationalNum a ha P Q hQodd hcong n] at hseq
    have hle : (rationalNum a P Q n).natAbs ≤ B := by
      rw [hseq]
      exact Finset.le_sup (f := fun s => (shortIterQ Q s P).natAbs) (Finset.mem_range.mpr hs)
    omega
  -- Step 2: Choose b₀ ≥ 2 so that 4 * Q * 3^b < 4^b for all b ≥ b₀
  have h34_tend : Tendsto (fun b : ℕ => (3 / 4 : ℝ) ^ b) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hε_pos : (0 : ℝ) < 1 / (4 * (Q : ℝ) + 1) := by positivity
  obtain ⟨b₁, hb₁⟩ := (Metric.tendsto_atTop.mp h34_tend) _ hε_pos
  set b₀ := max 2 b₁
  have hb₀_ge : ∀ b ≥ b₀, 4 * Q * 3 ^ b < 4 ^ b := by
    intro b hb
    have h1 := hb₁ b (le_trans (le_max_right 2 b₁) hb)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [div_pow] at h1
    have h4b : (0 : ℝ) < (4 : ℝ) ^ b := by positivity
    have hmul : (3 : ℝ) ^ b * (4 * (Q : ℝ) + 1) < (4 : ℝ) ^ b := by
      rw [div_lt_div_iff₀ h4b (by positivity)] at h1
      linarith
    have hltR : 4 * (Q : ℝ) * (3 : ℝ) ^ b < (4 : ℝ) ^ b := by
      have h3b_pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      linarith
    exact_mod_cast hltR
  -- Step 3: For any cutoff N and any b, bound V(N, b) = #{t < N : |shortIterQ Q t P| < 2^b}
  -- Wait: for fixed finite range N, V(N, b) is even easier to bound directly on Finset.range N!
  set ρ : ℝ := (1 + Real.sqrt 3) / Real.sqrt 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    have : ((3 / 2 : ℝ)) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsqrt2_lt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have : (Real.sqrt 2) ^ 2 < ((3 / 2 : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hρ_gt : (3 / 2 : ℝ) < ρ := by
    rw [lt_div_iff₀ hsqrt2_pos]; linarith
  have hρ_lt_2 : ρ < 2 := by
    rw [div_lt_iff₀ hsqrt2_pos]
    have hsq : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      have h1 : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
        have : (Real.sqrt 3) ^ 2 < 2 ^ 2 := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      linarith
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  -- Count ALL t : ℕ with |shortIterQ Q t P| < 2^b via finiteness of (-2^b, 2^b)
  have hvisit_card : ∀ (N b : ℕ),
      (((Finset.range N).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card : ℝ) ≤
        ((2 : ℝ) ^ (b₀ + 1) + 12) * ρ ^ b := by
    intro N
    -- Prove by induction on b for ALL N simultaneously!
    suffices hrec : ∀ b : ℕ, ∀ M : ℕ,
        (((Finset.range M).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card : ℝ) ≤
          if b ≤ b₀ then (2 : ℝ) ^ (b₀ + 1)
          else (2 : ℝ) ^ (b₀ + 1) + 4 * ∑ k ∈ Finset.Ioc b₀ b, ρ ^ k by
      intro b
      have h1 := hrec b N
      by_cases hle : b ≤ b₀
      · simp only [hle, ↓reduceIte] at h1
        have hρ1 : (1 : ℝ) ≤ ρ ^ b := one_le_pow₀ (by linarith)
        calc (((Finset.range N).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card : ℝ)
            ≤ (2 : ℝ) ^ (b₀ + 1) := h1
          _ ≤ ((2 : ℝ) ^ (b₀ + 1) + 12) * 1 := by linarith
          _ ≤ ((2 : ℝ) ^ (b₀ + 1) + 12) * ρ ^ b :=
              mul_le_mul_of_nonneg_left hρ1 (by positivity)
      · simp only [hle, ↓reduceIte] at h1
        have hgeom : ∑ k ∈ Finset.Ioc b₀ b, ρ ^ k ≤ 3 * ρ ^ b := by
          have hsub : ∑ k ∈ Finset.Ioc b₀ b, ρ ^ k ≤ ∑ k ∈ Finset.range (b + 1), ρ ^ k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk; simp only [Finset.mem_Ioc] at hk; exact Finset.mem_range.mpr (by omega)
            · intro k _ _; positivity
          have hsum_eq : ∑ k ∈ Finset.range (b + 1), ρ ^ k = (ρ ^ (b + 1) - 1) / (ρ - 1) :=
            geom_sum_eq (by linarith) (b + 1)
          have hρm1 : (1 / 2 : ℝ) < ρ - 1 := by linarith
          have hbound : (ρ ^ (b + 1) - 1) / (ρ - 1) ≤ 4 * ρ ^ b := by
            rw [div_le_iff₀ (by linarith)]
            rw [pow_succ]
            have hρb_pos : 0 ≤ ρ ^ b := by positivity
            nlinarith
          have hbound3 : (ρ ^ (b + 1) - 1) / (ρ - 1) ≤ 3 * ρ ^ b := by
            rw [div_le_iff₀ (by linarith)]
            rw [pow_succ]
            -- Wait: ρ < 2 and ρ > 3/2, check ρ^b * ρ - 1 ≤ 3 * ρ^b * (ρ - 1) ⇔ 2 * ρ ≤ 3 * ρ - 3?
            -- 3 * (ρ - 1) = 3ρ - 3. Need ρ ≤ 3ρ - 3 ⇔ 3 ≤ 2ρ ⇔ 3/2 ≤ ρ! TRUE!!
            have hρb_pos : 0 ≤ ρ ^ b := by positivity
            nlinarith
          linarith
        have hρ1 : (1 : ℝ) ≤ ρ ^ b := one_le_pow₀ (by linarith)
        calc (((Finset.range N).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card : ℝ)
            ≤ (2 : ℝ) ^ (b₀ + 1) + 4 * ∑ k ∈ Finset.Ioc b₀ b, ρ ^ k := h1
          _ ≤ (2 : ℝ) ^ (b₀ + 1) * ρ ^ b + 4 * (3 * ρ ^ b) := by
              have : (2 : ℝ) ^ (b₀ + 1) ≤ (2 : ℝ) ^ (b₀ + 1) * ρ ^ b :=
                le_mul_of_one_le_right (by positivity) hρ1
              linarith
          _ = ((2 : ℝ) ^ (b₀ + 1) + 12) * ρ ^ b := by ring
    intro b
    induction b with
    | zero =>
      intro M
      simp only [Nat.zero_le, ↓reduceIte]
      have hcard_le : ((Finset.range M).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ 0)).card ≤
          (Finset.Ioo (-((2 : ℤ) ^ 0)) ((2 : ℤ) ^ 0)).card := by
        apply Finset.card_le_card_of_injOn (fun t => shortIterQ Q t P)
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ht ⊢
          exact abs_lt.mp ht.2
        · intro t₁ _ t₂ _ heq; exact hinj heq
      have hbox : (Finset.Ioo (-((2 : ℤ) ^ 0)) ((2 : ℤ) ^ 0)).card ≤ 2 ^ (b₀ + 1) := by
        simp [Int.card_Ioo]
        exact Nat.one_le_pow _ 2 (by decide)
      exact_mod_cast le_trans hcard_le hbox
    | succ b ih =>
      intro M
      by_cases hle : b + 1 ≤ b₀
      · simp only [hle, ↓reduceIte]
        have hcard_le : ((Finset.range M).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ (b + 1))).card ≤
            (Finset.Ioo (-((2 : ℤ) ^ (b + 1))) ((2 : ℤ) ^ (b + 1))).card := by
          apply Finset.card_le_card_of_injOn (fun t => shortIterQ Q t P)
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ht ⊢
            exact abs_lt.mp ht.2
          · intro t₁ _ t₂ _ heq; exact hinj heq
        have hbox : (Finset.Ioo (-((2 : ℤ) ^ (b + 1))) ((2 : ℤ) ^ (b + 1))).card ≤ 2 ^ (b₀ + 1) := by
          rw [Int.card_Ioo]
          have hpow : 2 ^ (b + 1) ≤ 2 ^ b₀ := Nat.pow_le_pow_right (by decide) hle
          have h2 : (2 : ℤ) ^ (b + 1) - (-((2 : ℤ) ^ (b + 1))) - 1 = 2 * (2 : ℤ) ^ (b + 1) - 1 := by ring
          rw [h2]
          have hpowZ : (2 : ℤ) ^ (b + 1) ≤ (2 : ℤ) ^ b₀ := by exact_mod_cast hpow
          have hpowZ1 : 2 * (2 : ℤ) ^ (b + 1) ≤ (2 : ℤ) ^ (b₀ + 1) := by
            calc 2 * (2 : ℤ) ^ (b + 1) ≤ 2 * (2 : ℤ) ^ b₀ := by linarith
              _ = (2 : ℤ) ^ (b₀ + 1) := by rw [pow_succ']
          have hnat : (2 * (2 : ℤ) ^ (b + 1) - 1).toNat ≤ 2 ^ (b₀ + 1) := by
            have hle' : 2 * (2 : ℤ) ^ (b + 1) - 1 ≤ ((2 ^ (b₀ + 1) : ℕ) : ℤ) := by
              push_cast; linarith
            exact Int.toNat_le.mpr hle'
          exact hnat
        exact_mod_cast le_trans hcard_le hbox
      · simp only [hle, ↓reduceIte]
        have hb1_gt : b₀ < b + 1 := by omega
        set V := (Finset.range M).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ (b + 1))
        set A := V.filter (fun t => (2 : ℤ) ^ b ≤ |shortIterQ Q (t + (b + 1)) P|)
        set B := V.filter (fun t => |shortIterQ Q (t + (b + 1)) P| < (2 : ℤ) ^ b)
        have hV_le : V.card ≤ A.card + B.card := by
          have hsub : V ⊆ A ∪ B := by
            intro t ht
            by_cases hge : (2 : ℤ) ^ b ≤ |shortIterQ Q (t + (b + 1)) P|
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hge⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, not_le.mp hge⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hA_le : (A.card : ℝ) ≤ 4 * ρ ^ (b + 1) := by
          have hA_nat : A.card ≤
              ((Finset.Ioo (-((2 : ℤ) ^ (b + 1))) ((2 : ℤ) ^ (b + 1))).filter
                (fun x => (2 : ℤ) ^ ((b + 1) - 1) ≤ |shortIterQ Q (b + 1) x|)).card := by
            apply Finset.card_le_card_of_injOn (fun t => shortIterQ Q t P)
            · intro t ht
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo, A, V] at ht ⊢
              refine ⟨abs_lt.mp ht.1.2, ?_⟩
              simpa [shortIterQ_add] using ht.2
            · intro t₁ _ t₂ _ heq; exact hinj heq
          calc (A.card : ℝ)
              ≤ (((Finset.Ioo (-((2 : ℤ) ^ (b + 1))) ((2 : ℤ) ^ (b + 1))).filter
                  (fun x => (2 : ℤ) ^ ((b + 1) - 1) ≤ |shortIterQ Q (b + 1) x|)).card : ℝ) := by
                exact_mod_cast hA_nat
            _ ≤ 4 * ρ ^ (b + 1) :=
                card_escape_box_bound Q hQodd (by omega) (hb₀_ge (b + 1) (by omega))
        have hB_le : B.card ≤
            ((Finset.range (M + (b + 1))).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card := by
          apply Finset.card_le_card_of_injOn (fun t => t + (b + 1))
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B, V] at ht ⊢
            exact ⟨by omega, ht.2⟩
          · intro t₁ _ t₂ _ heq; dsimp only at heq; omega
        have hih := ih (M + (b + 1))
        have hIoc : ∑ k ∈ Finset.Ioc b₀ (b + 1), ρ ^ k =
            (if b ≤ b₀ then 0 else ∑ k ∈ Finset.Ioc b₀ b, ρ ^ k) + ρ ^ (b + 1) := by
          by_cases hbb₀ : b ≤ b₀
          · have hb_eq : b = b₀ := by omega
            have hsing : Finset.Ioc b₀ (b + 1) = {b + 1} := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
            rw [hsing]
            simp [hbb₀]
          · simp only [hbb₀, ↓reduceIte]
            have h1 : Finset.Ioc b₀ (b + 1) = insert (b + 1) (Finset.Ioc b₀ b) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp)]
            ring
        have hVR : (V.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hV_le
        have hBR : (B.card : ℝ) ≤
            (((Finset.range (M + (b + 1))).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card : ℝ) := by
          exact_mod_cast hB_le
        rw [hIoc]
        by_cases hbb₀ : b ≤ b₀
        · simp only [hbb₀, ↓reduceIte] at hih ⊢
          linarith
        · simp only [hbb₀, ↓reduceIte] at hih ⊢
          linarith
  -- Step 4: Sum 1/|z_j| over j < L by dyadic shells of |z_j|
  set C₁ : ℝ := (2 : ℝ) ^ (b₀ + 1) + 12
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hdenom_pos : 0 < 1 - ρ / 2 := by linarith
  refine ⟨2 * C₁ / (1 - ρ / 2), div_nonneg (by positivity) (le_of_lt hdenom_pos), fun L => ?_⟩
  set N := valSum a L + 1
  have hval_inj : Set.InjOn (fun j => valSum a j) (Finset.range L) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    by_contra hne
    have hlt_or : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hlt
    · have hlt_val : valSum a j₁ < valSum a j₂ :=
        calc valSum a j₁ < valSum a j₁ + a j₁ := Nat.lt_add_of_pos_right (ha j₁)
          _ = valSum a (j₁ + 1) := (valSum_succ a j₁).symm
          _ ≤ valSum a j₂ := valSum_mono a hlt
      omega
    · have hlt_val : valSum a j₂ < valSum a j₁ :=
        calc valSum a j₂ < valSum a j₂ + a j₂ := Nat.lt_add_of_pos_right (ha j₂)
          _ = valSum a (j₂ + 1) := (valSum_succ a j₂).symm
          _ ≤ valSum a j₁ := valSum_mono a hlt
      omega
  set Bmax := (Finset.range L).sup (fun j => (rationalNum a P Q j).natAbs) + 1
  have hshell_cover : ∀ j ∈ Finset.range L,
      ∃ b ∈ Finset.Icc 1 Bmax,
        (2 : ℤ) ^ (b - 1) ≤ |rationalNum a P Q j| ∧ |rationalNum a P Q j| < (2 : ℤ) ^ b := by
    intro j hj
    have hodd := rationalNum_odd a ha P Q hQodd hcong j
    have hpos : 1 ≤ (rationalNum a P Q j).natAbs := by
      have hne : rationalNum a P Q j ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
      omega
    set b := Nat.log 2 (rationalNum a P Q j).natAbs + 1
    have hb_ge1 : 1 ≤ b := by omega
    have hb_le : b ≤ Bmax := by
      have hlog_lt : Nat.log 2 (rationalNum a P Q j).natAbs < (rationalNum a P Q j).natAbs :=
        Nat.log_lt_self 2 (by omega)
      have hsup : (rationalNum a P Q j).natAbs ≤
          (Finset.range L).sup (fun j => (rationalNum a P Q j).natAbs) :=
        Finset.le_sup (f := fun j => (rationalNum a P Q j).natAbs) hj
      omega
    have hlow : 2 ^ (b - 1) ≤ (rationalNum a P Q j).natAbs := by
      simpa [b] using Nat.pow_log_le_self 2 (by omega : (rationalNum a P Q j).natAbs ≠ 0)
    have hhi : (rationalNum a P Q j).natAbs < 2 ^ b :=
      Nat.lt_pow_succ_log_self (by decide) _
    have habs_eq : |rationalNum a P Q j| = ((rationalNum a P Q j).natAbs : ℤ) :=
      Int.abs_eq_natAbs _
    refine ⟨b, Finset.mem_Icc.mpr ⟨hb_ge1, hb_le⟩, ?_, ?_⟩
    · rw [habs_eq]; exact_mod_cast hlow
    · rw [habs_eq]; exact_mod_cast hhi
  let shell : ℕ → ℕ := fun j => Nat.log 2 (rationalNum a P Q j).natAbs + 1
  have hmaps : ∀ j ∈ Finset.range L, shell j ∈ Finset.Icc 1 Bmax := by
    intro j hj
    have hodd := rationalNum_odd a ha P Q hQodd hcong j
    have hne : (rationalNum a P Q j).natAbs ≠ 0 := by
      intro h0; have : rationalNum a P Q j = 0 := Int.natAbs_eq_zero.mp h0
      rw [this] at hodd; simp at hodd
    have hlog_lt : Nat.log 2 (rationalNum a P Q j).natAbs < (rationalNum a P Q j).natAbs :=
      Nat.log_lt_self 2 hne
    have hsup : (rationalNum a P Q j).natAbs ≤
        (Finset.range L).sup (fun j => (rationalNum a P Q j).natAbs) :=
      Finset.le_sup (f := fun j => (rationalNum a P Q j).natAbs) hj
    dsimp only [shell]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc ∑ j ∈ Finset.range L, (1 : ℝ) / |(rationalNum a P Q j : ℝ)|
      = ∑ b ∈ Finset.Icc 1 Bmax,
          ∑ j ∈ (Finset.range L).filter (fun j => shell j = b),
            (1 : ℝ) / |(rationalNum a P Q j : ℝ)| := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ b ∈ Finset.Icc 1 Bmax,
          (((Finset.range L).filter (fun j => shell j = b)).card : ℝ) / (2 : ℝ) ^ (b - 1) := by
        apply Finset.sum_le_sum
        intro b _
        calc ∑ j ∈ (Finset.range L).filter (fun j => shell j = b),
                (1 : ℝ) / |(rationalNum a P Q j : ℝ)|
            ≤ ∑ _j ∈ (Finset.range L).filter (fun j => shell j = b),
                (1 : ℝ) / (2 : ℝ) ^ (b - 1) := by
              apply Finset.sum_le_sum
              intro j hj
              simp only [Finset.mem_filter] at hj
              have hodd := rationalNum_odd a ha P Q hQodd hcong j
              have hne : (rationalNum a P Q j).natAbs ≠ 0 := by
                intro h0; have : rationalNum a P Q j = 0 := Int.natAbs_eq_zero.mp h0
                rw [this] at hodd; simp at hodd
              have hlow_nat : 2 ^ (b - 1) ≤ (rationalNum a P Q j).natAbs := by
                have := Nat.pow_log_le_self 2 hne
                have hb_eq : b - 1 = Nat.log 2 (rationalNum a P Q j).natAbs := by
                  simp only [← hj.2, shell]; omega
                rw [hb_eq]; exact this
              have hlowR : (2 : ℝ) ^ (b - 1) ≤ |(rationalNum a P Q j : ℝ)| := by
                have h1 : ((rationalNum a P Q j).natAbs : ℝ) = |(rationalNum a P Q j : ℝ)| :=
                  natAbs_cast_real _
                rw [← h1]; exact_mod_cast hlow_nat
              exact one_div_le_one_div_of_le (by positivity) hlowR
          _ = (((Finset.range L).filter (fun j => shell j = b)).card : ℝ) / (2 : ℝ) ^ (b - 1) := by
              simp [div_eq_mul_inv]
    _ ≤ ∑ b ∈ Finset.Icc 1 Bmax, (C₁ * ρ ^ b) / (2 : ℝ) ^ (b - 1) := by
        apply Finset.sum_le_sum
        intro b hb
        have hcard_le : ((Finset.range L).filter (fun j => shell j = b)).card ≤
            ((Finset.range N).filter (fun t => |shortIterQ Q t P| < (2 : ℤ) ^ b)).card := by
          apply Finset.card_le_card_of_injOn (fun j => valSum a j)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
            refine ⟨by have := valSum_mono a (le_of_lt hj.1); omega, ?_⟩
            rw [shortIterQ_valSum_eq_rationalNum a ha P Q hQodd hcong j]
            have hlt : (rationalNum a P Q j).natAbs < 2 ^ b := by
              rw [← hj.2]
              exact Nat.lt_pow_succ_log_self (by decide) _
            rw [Int.abs_eq_natAbs]
            exact_mod_cast hlt
          · intro j₁ hj₁ j₂ hj₂ heq
            exact hval_inj (Finset.mem_coe.mpr (Finset.mem_filter.mp hj₁).1)
              (Finset.mem_coe.mpr (Finset.mem_filter.mp hj₂).1) heq
        have hleR : (((Finset.range L).filter (fun j => shell j = b)).card : ℝ) ≤ C₁ * ρ ^ b :=
          le_trans (by exact_mod_cast hcard_le) (hvisit_card N b)
        exact div_le_div_of_nonneg_right hleR (by positivity)
    _ ≤ ∑ b ∈ Finset.range (Bmax + 1), (2 * C₁) * (ρ / 2) ^ b := by
        calc ∑ b ∈ Finset.Icc 1 Bmax, (C₁ * ρ ^ b) / (2 : ℝ) ^ (b - 1)
            = ∑ b ∈ Finset.Icc 1 Bmax, (2 * C₁) * (ρ / 2) ^ b := by
              apply Finset.sum_congr rfl
              intro b hb
              simp only [Finset.mem_Icc] at hb
              have h2b : (2 : ℝ) ^ b = 2 * (2 : ℝ) ^ (b - 1) := by
                have : b = 1 + (b - 1) := by omega
                conv_lhs => rw [this, pow_add, pow_one]
              rw [show (ρ / 2) ^ b = ρ ^ b / (2 : ℝ) ^ b by exact div_pow ρ 2 b, h2b]
              field_simp
          _ ≤ ∑ b ∈ Finset.range (Bmax + 1), (2 * C₁) * (ρ / 2) ^ b := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro b hb; simp only [Finset.mem_Icc] at hb; exact Finset.mem_range.mpr (by omega)
              · intro b _ _; positivity
    _ = (2 * C₁) * ((1 - (ρ / 2) ^ (Bmax + 1)) / (1 - ρ / 2)) := by
        rw [← Finset.mul_sum, geom_sum_eq (by linarith)]
        congr 1
        have hne : 1 - ρ / 2 ≠ 0 := by linarith
        have hne2 : ρ / 2 - 1 ≠ 0 := by linarith
        rw [div_eq_div_iff hne2 hne]
        ring
    _ ≤ 2 * C₁ / (1 - ρ / 2) := by
        rw [mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by linarith)
        have hnn : 0 ≤ (ρ / 2) ^ (Bmax + 1) := by positivity
        nlinarith

/-- **Drift-Sensitive Rational Height Bound** (Moonshot #11, Theorem 1):
On the rational branch, `H_L(a) ≤ C * max 1 (3^L / 2^{S_L}) ≤ C * (3/2)^L`. -/
theorem rational_word_height_drift_bound (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hr : RationalWord a) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (reconHeight a L : ℝ) ≤ C * max 1 ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) ∧
      (reconHeight a L : ℝ) ≤ C * (3 / 2 : ℝ) ^ L := by
  obtain ⟨P, Q, hQpos, hQodd, hcong⟩ := rational_word_odd_reduced a ha hr
  have hmax_le_32 : ∀ L : ℕ, max (1 : ℝ) ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) ≤ (3 / 2 : ℝ) ^ L := by
    intro L
    apply max_le
    · exact one_le_pow₀ (by norm_num)
    · rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by decide) (le_valSum a ha L))
  by_cases hbdd : ∃ B : ℕ, ∀ n, (rationalNum a P Q n).natAbs ≤ B
  · rcases hbdd with ⟨B, hB⟩
    refine ⟨(max B Q : ℝ) + 1, by positivity, fun L => ?_⟩
    have hle : reconHeight a L ≤ max B Q :=
      le_trans (reconHeight_le a L (rationalNum_middleCompatible a P Q hQpos hcong L))
        (max_le (le_trans (hB L) (le_max_left _ _)) (le_max_right _ _))
    have hH : (reconHeight a L : ℝ) ≤ (max B Q : ℝ) + 1 := by
      have : (reconHeight a L : ℝ) ≤ (max B Q : ℝ) := by exact_mod_cast hle
      linarith
    have h1 : (reconHeight a L : ℝ) ≤ ((max B Q : ℝ) + 1) * max 1 ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) :=
      le_trans hH (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    exact ⟨h1, le_trans h1 (mul_le_mul_of_nonneg_left (hmax_le_32 L) (by positivity))⟩
  · push Not at hbdd
    obtain ⟨M, hMnn, hM⟩ := unbounded_rationalNum_recip_bounded a ha P Q hQpos hQodd hcong hbdd
    set C₀ : ℝ := max ((|(P : ℝ)| + 1) * Real.exp ((Q : ℝ) / 3 * M)) ((Q : ℝ) + 1)
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C₀, hC₀_pos, fun L => ?_⟩
    -- Product bound: |z_L| ≤ |P| * (3^L / 2^{S_L}) * exp((Q/3) * ∑_{j < L} 1 / |z_j|)
    have hprod : ∀ n : ℕ,
        |(rationalNum a P Q n : ℝ)| ≤
          |(P : ℝ)| * ((3 : ℝ) ^ n / (2 : ℝ) ^ valSum a n) *
            Real.exp ((Q : ℝ) / 3 * ∑ j ∈ Finset.range n, (1 : ℝ) / |(rationalNum a P Q j : ℝ)|) := by
      intro n
      induction n with
      | zero => simp [rationalNum_zero]
      | succ n ih =>
        have hst := rationalNum_step a P Q hcong n
        have hstR : (2 : ℝ) ^ a n * (rationalNum a P Q (n + 1) : ℝ) =
            3 * (rationalNum a P Q n : ℝ) + (Q : ℝ) := by exact_mod_cast hst
        have hodd := rationalNum_odd a ha P Q hQodd hcong n
        have hzn_pos : 0 < |(rationalNum a P Q n : ℝ)| := by
          have hne : rationalNum a P Q n ≠ 0 := by intro h0; rw [h0] at hodd; simp at hodd
          exact abs_pos.mpr (by exact_mod_cast hne)
        have hstep_abs : |(rationalNum a P Q (n + 1) : ℝ)| ≤
            ((3 : ℝ) / (2 : ℝ) ^ a n) * (1 + (Q : ℝ) / (3 * |(rationalNum a P Q n : ℝ)|)) *
              |(rationalNum a P Q n : ℝ)| := by
          have h1 : (2 : ℝ) ^ a n * |(rationalNum a P Q (n + 1) : ℝ)| ≤
              3 * |(rationalNum a P Q n : ℝ)| + (Q : ℝ) := by
            have habs_2 : |(2 : ℝ) ^ a n| = (2 : ℝ) ^ a n := abs_of_nonneg (by positivity)
            have habs_Q : |(Q : ℝ)| = (Q : ℝ) := abs_of_nonneg (Nat.cast_nonneg Q)
            calc (2 : ℝ) ^ a n * |(rationalNum a P Q (n + 1) : ℝ)|
                = |(2 : ℝ) ^ a n * (rationalNum a P Q (n + 1) : ℝ)| := by
                  rw [abs_mul, habs_2]
              _ = |3 * (rationalNum a P Q n : ℝ) + (Q : ℝ)| := by rw [hstR]
              _ ≤ |3 * (rationalNum a P Q n : ℝ)| + |(Q : ℝ)| := abs_add_le _ _
              _ = 3 * |(rationalNum a P Q n : ℝ)| + (Q : ℝ) := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), habs_Q]
          have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a n := by positivity
          have hrhs : ((3 : ℝ) / (2 : ℝ) ^ a n) * (1 + (Q : ℝ) / (3 * |(rationalNum a P Q n : ℝ)|)) *
              |(rationalNum a P Q n : ℝ)| =
              (3 * |(rationalNum a P Q n : ℝ)| + (Q : ℝ)) / (2 : ℝ) ^ a n := by
            field_simp [hzn_pos.ne']
          rw [hrhs, le_div_iff₀ h2a_pos]
          linarith
        have hexp_step : 1 + (Q : ℝ) / (3 * |(rationalNum a P Q n : ℝ)|) ≤
            Real.exp ((Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|)) := by
          have := Real.add_one_le_exp ((Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|))
          have heq : (Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|) =
              (Q : ℝ) / (3 * |(rationalNum a P Q n : ℝ)|) := by ring
          linarith
        calc |(rationalNum a P Q (n + 1) : ℝ)|
            ≤ ((3 : ℝ) / (2 : ℝ) ^ a n) *
                Real.exp ((Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|)) *
                |(rationalNum a P Q n : ℝ)| := by
              have hpos_fac : 0 ≤ (3 : ℝ) / (2 : ℝ) ^ a n := by positivity
              calc |(rationalNum a P Q (n + 1) : ℝ)|
                  ≤ ((3 : ℝ) / (2 : ℝ) ^ a n) * (1 + (Q : ℝ) / (3 * |(rationalNum a P Q n : ℝ)|)) *
                      |(rationalNum a P Q n : ℝ)| := hstep_abs
                _ ≤ ((3 : ℝ) / (2 : ℝ) ^ a n) *
                      Real.exp ((Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|)) *
                      |(rationalNum a P Q n : ℝ)| := by gcongr
          _ ≤ ((3 : ℝ) / (2 : ℝ) ^ a n) *
                Real.exp ((Q : ℝ) / 3 * ((1 : ℝ) / |(rationalNum a P Q n : ℝ)|)) *
                (|(P : ℝ)| * ((3 : ℝ) ^ n / (2 : ℝ) ^ valSum a n) *
                  Real.exp ((Q : ℝ) / 3 * ∑ j ∈ Finset.range n, (1 : ℝ) / |(rationalNum a P Q j : ℝ)|)) := by
              gcongr
          _ = |(P : ℝ)| * ((3 : ℝ) ^ (n + 1) / (2 : ℝ) ^ valSum a (n + 1)) *
                Real.exp ((Q : ℝ) / 3 * ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / |(rationalNum a P Q j : ℝ)|) := by
              rw [Finset.sum_range_succ, mul_add, Real.exp_add, valSum_succ, pow_add, pow_succ]
              ring
    have hzL_le : |(rationalNum a P Q L : ℝ)| ≤ C₀ * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) := by
      have h1 := hprod L
      have hexp_le : Real.exp ((Q : ℝ) / 3 * ∑ j ∈ Finset.range L, (1 : ℝ) / |(rationalNum a P Q j : ℝ)|) ≤
          Real.exp ((Q : ℝ) / 3 * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM L) (by positivity))
      have hC_ge : |(P : ℝ)| * Real.exp ((Q : ℝ) / 3 * M) ≤ C₀ := by
        calc |(P : ℝ)| * Real.exp ((Q : ℝ) / 3 * M)
            ≤ (|(P : ℝ)| + 1) * Real.exp ((Q : ℝ) / 3 * M) := by
              gcongr; linarith
          _ ≤ C₀ := le_max_left _ _
      calc |(rationalNum a P Q L : ℝ)|
          ≤ |(P : ℝ)| * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) * Real.exp ((Q : ℝ) / 3 * M) := by
            calc |(rationalNum a P Q L : ℝ)|
                ≤ |(P : ℝ)| * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) *
                    Real.exp ((Q : ℝ) / 3 * ∑ j ∈ Finset.range L, (1 : ℝ) / |(rationalNum a P Q j : ℝ)|) := h1
              _ ≤ |(P : ℝ)| * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) * Real.exp ((Q : ℝ) / 3 * M) := by
                  gcongr
        _ = (|(P : ℝ)| * Real.exp ((Q : ℝ) / 3 * M)) * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) := by ring
        _ ≤ C₀ * ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) := by gcongr
    have hH_le : (reconHeight a L : ℝ) ≤ C₀ * max 1 ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) := by
      have hle : reconHeight a L ≤ max (rationalNum a P Q L).natAbs Q :=
        reconHeight_le a L (rationalNum_middleCompatible a P Q hQpos hcong L)
      have h1 : (reconHeight a L : ℝ) ≤ max ((rationalNum a P Q L).natAbs : ℝ) (Q : ℝ) := by
        exact_mod_cast hle
      have h2 : ((rationalNum a P Q L).natAbs : ℝ) = |(rationalNum a P Q L : ℝ)| :=
        natAbs_cast_real _
      rw [h2] at h1
      refine le_trans h1 (max_le ?_ ?_)
      · exact le_trans hzL_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hC₀_pos))
      · have hQC : (Q : ℝ) ≤ C₀ := le_trans (by linarith) (le_max_right _ _)
        exact le_trans hQC (le_mul_of_one_le_right (le_of_lt hC₀_pos) (le_max_left _ _))
    exact ⟨hH_le, le_trans hH_le (mul_le_mul_of_nonneg_left (hmax_le_32 L) (le_of_lt hC₀_pos))⟩

/-- **Theorem 1 (Moonshot #11) — Universal All-Valuation `3^L · 2^{B_L}` CRT Reconstruction Spectral Gap:**
For EVERY sequence `a : ℕ → ℕ` with `∀ i, 1 ≤ a i`:
- **Rational branch (`RationalWord a`):** `∃ C > 0, ∀ L, H_L ≤ C * max 1 (3^L / 2^{S_L}) ≤ C * (3/2)^L`.
- **Irrational branch (`¬ RationalWord a`):** infinitely many `L` satisfy
  `3^L * 2^{B_L - a_L} ≤ H_L * H_{L+1}` and `6^L ≤ 2 * H_L * H_{L+1}`. -/
theorem universal_crt_reconstruction_spectral_gap (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (RationalWord a → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (reconHeight a L : ℝ) ≤ C * max 1 ((3 : ℝ) ^ L / (2 : ℝ) ^ valSum a L) ∧
      (reconHeight a L : ℝ) ≤ C * (3 / 2 : ℝ) ^ L) ∧
    (¬ RationalWord a → ∀ L₀ : ℕ, ∃ L ≥ L₀,
      3 ^ L * 2 ^ (futureSum a L - a L) ≤ reconHeight a L * reconHeight a (L + 1) ∧
      6 ^ L ≤ 2 * (reconHeight a L * reconHeight a (L + 1))) := by
  refine ⟨rational_word_height_drift_bound a ha, fun hirr L₀ => ?_⟩
  choose u d hmc hmin using fun L => reconHeight_spec a L
  -- Some L ≥ max L₀ 1 must have nonzero determinant
  by_contra hall
  push Not at hall
  have hzero : ∀ L ≥ max L₀ 1,
      (3 * u L + (d L : ℤ)) * (d (L + 1) : ℤ) - (2 : ℤ) ^ a L * u (L + 1) * (d L : ℤ) = 0 := by
    intro L hL
    by_contra hne
    have hprod := nonzero_det_height_product a ha (le_trans (le_max_right L₀ 1) hL)
      (hmc L) (hmc (L + 1)) (hmin L) (hmin (L + 1)) hne
    have hcontra := hall L (le_trans (le_max_left L₀ 1) hL)
    exact absurd hprod.2 (not_le.mpr (hcontra hprod.1))
  exact hirr (eventually_zero_det_implies_rational a ha u d hmc hmin (max L₀ 1) hzero)

/-- **Forbidden Open Exponential Growth Band `(3/2, √6)`:**
No irrational valuation sequence `a_i ≥ 1` can satisfy `H_L(a) ≤ C * λ^L` for any `λ < √6`.
Combined with `universal_crt_reconstruction_spectral_gap`, the entire open interval `(3/2, √6)`
is forbidden for the exponential limsup growth rate of `H_L(a)`. -/
theorem forbidden_exponential_growth_band (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hirr : ¬ RationalWord a) {lam C : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt : lam < Real.sqrt 6) (hC : 0 < C) :
    ¬ (∀ L : ℕ, (reconHeight a L : ℝ) ≤ C * lam ^ L) := by
  intro hbound
  have hlamsq_lt : lam ^ 2 < 6 := by
    have : lam ^ 2 < (Real.sqrt 6) ^ 2 := by nlinarith [Real.sqrt_nonneg 6]
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at this
  have hratio_lt : lam ^ 2 / 6 < 1 := (div_lt_one (by norm_num)).mpr hlamsq_lt
  have htend : Tendsto (fun L : ℕ => (lam ^ 2 / 6) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
  have hε : 0 < 1 / (2 * C ^ 2 * (lam + 1)) := by positivity
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htend) _ hε
  obtain ⟨L, hL_ge, _, h6⟩ := (universal_crt_reconstruction_spectral_gap a ha).2 hirr L₀
  have h6R : (6 : ℝ) ^ L ≤ 2 * ((reconHeight a L : ℝ) * (reconHeight a (L + 1) : ℝ)) := by
    exact_mod_cast h6
  have hH1 := hbound L
  have hH2 := hbound (L + 1)
  have hprod_up : 2 * ((reconHeight a L : ℝ) * (reconHeight a (L + 1) : ℝ)) ≤
      2 * C ^ 2 * lam * (lam ^ 2) ^ L := by
    have hmul : (reconHeight a L : ℝ) * (reconHeight a (L + 1) : ℝ) ≤
        (C * lam ^ L) * (C * lam ^ (L + 1)) :=
      mul_le_mul hH1 hH2 (Nat.cast_nonneg _) (by positivity)
    have hrhs : 2 * ((C * lam ^ L) * (C * lam ^ (L + 1))) = 2 * C ^ 2 * lam * (lam ^ 2) ^ L := by
      have hsq : (lam ^ 2) ^ L = lam ^ L * lam ^ L := by
        rw [← pow_mul, two_mul, pow_add]
      rw [pow_succ, hsq]; ring
    linarith
  have hsmall := hL₀ L hL_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow] at hsmall
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ L := by positivity
  rw [div_lt_div_iff₀ h6pos (by positivity)] at hsmall
  have hle_lam : 2 * C ^ 2 * lam * (lam ^ 2) ^ L ≤ 2 * C ^ 2 * (lam + 1) * (lam ^ 2) ^ L := by
    have h1 : 0 ≤ 2 * C ^ 2 * (lam ^ 2) ^ L := by positivity
    nlinarith
  linarith

/-- **Unconditional Genuine-Trajectory Normalized Margin** (Moonshot #11, Eq. 3):
for every positive odd starting trajectory (`P = x₀ ≥ 1, Q = 1`),
`H_L / √M_L ≤ (x₀ + 1) * (√(3 / 8))^L`. -/
theorem positive_odd_orbit_normalized_height_decay (a : ℕ → ℕ) (ha : ∀ i, 1 ≤ a i)
    (x₀ : ℕ) (hx₀ : 1 ≤ x₀)
    (hcong : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * (x₀ : ℤ) + (affConst a n : ℤ)))
    (L : ℕ) :
    (reconHeight a L : ℝ) / Real.sqrt (reconMod a L : ℝ) ≤
      ((x₀ : ℝ) + 1) * (Real.sqrt (3 / 8 : ℝ)) ^ L := by
  have hcong1 : ∀ n, ((2 : ℤ) ^ valSum a n) ∣ ((3 : ℤ) ^ n * (x₀ : ℤ) + (affConst a n : ℤ) * (1 : ℕ)) := by
    intro n; simpa using hcong n
  have hle : reconHeight a L ≤ max (rationalNum a x₀ 1 L).natAbs 1 :=
    reconHeight_le a L (rationalNum_middleCompatible a x₀ 1 (by decide) hcong1 L)
  have hboundZ := rationalNum_abs_le_three_halves a ha (x₀ : ℤ) 1 hcong1 L
  have hboundR : (2 : ℝ) ^ L * (|(rationalNum a x₀ 1 L : ℝ)| + 1) ≤
      (3 : ℝ) ^ L * ((x₀ : ℝ) + 1) := by
    have hx_abs : |(x₀ : ℤ)| = (x₀ : ℤ) := abs_of_nonneg (Nat.cast_nonneg x₀)
    rw [hx_abs] at hboundZ
    exact_mod_cast hboundZ
  have hH_le : (reconHeight a L : ℝ) ≤ ((x₀ : ℝ) + 1) * (3 / 2 : ℝ) ^ L := by
    have hmax : (reconHeight a L : ℝ) ≤ |(rationalNum a x₀ 1 L : ℝ)| + 1 := by
      have h1 : (reconHeight a L : ℝ) ≤ max ((rationalNum a x₀ 1 L).natAbs : ℝ) (1 : ℝ) := by
        exact_mod_cast hle
      have h2 : ((rationalNum a x₀ 1 L).natAbs : ℝ) = |(rationalNum a x₀ 1 L : ℝ)| :=
        natAbs_cast_real _
      rw [h2] at h1
      exact le_trans h1 (max_le (by linarith) (by linarith [abs_nonneg (rationalNum a x₀ 1 L : ℝ)]))
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [div_pow, mul_div_assoc', le_div_iff₀ h2L]
    nlinarith
  have hM_ge : (6 : ℝ) ^ L ≤ (reconMod a L : ℝ) := by
    have hB : L ≤ futureSum a L := le_futureSum a ha L
    have hnat : 6 ^ L ≤ reconMod a L := by
      unfold reconMod
      rw [show 6 ^ L = 3 ^ L * 2 ^ L by rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hB)
    exact_mod_cast hnat
  have hsqrt_ge : (Real.sqrt 6) ^ L ≤ Real.sqrt (reconMod a L : ℝ) := by
    have hsq : ((Real.sqrt 6) ^ L) ^ 2 = (6 : ℝ) ^ L := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt 6) ^ L), hsq]
    exact Real.sqrt_le_sqrt hM_ge
  have hsqrt6_pos : (0 : ℝ) < (Real.sqrt 6) ^ L := by positivity
  calc (reconHeight a L : ℝ) / Real.sqrt (reconMod a L : ℝ)
      ≤ (((x₀ : ℝ) + 1) * (3 / 2 : ℝ) ^ L) / (Real.sqrt 6) ^ L := by
        exact div_le_div₀ (by positivity) hH_le hsqrt6_pos hsqrt_ge
    _ = ((x₀ : ℝ) + 1) * ((3 / 2 : ℝ) / Real.sqrt 6) ^ L := by
        rw [mul_div_assoc, ← div_pow]
    _ = ((x₀ : ℝ) + 1) * (Real.sqrt (3 / 8 : ℝ)) ^ L := by
        congr 2
        have hsq : ((3 / 2 : ℝ) / Real.sqrt 6) ^ 2 = (3 / 8 : ℝ) := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
          norm_num
        have hnn : 0 ≤ (3 / 2 : ℝ) / Real.sqrt 6 := by positivity
        rw [← Real.sqrt_sq hnn, hsq]

end UniversalCRT

/-! ## Section 3: Pillar 1B — Sharp `72^L` `{12, 21}^ℕ` / `K_{8/9}` Reconstruction Dichotomy -/

section NineEighthsCRT

/-- Cantor `(8, 9)` word polynomial `F(b_start ... b_{start + len - 1}) = ∑_{i < len} b_{start+i} 8^i 9^{len-1-i}`. -/
def cantorPoly (b : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => 9 * cantorPoly b start len + b (start + len) * 8 ^ len

lemma cantorPoly_add (b : ℕ → ℕ) (s m n : ℕ) :
    cantorPoly b s (m + n) = 9 ^ n * cantorPoly b s m + 8 ^ m * cantorPoly b (s + m) n := by
  induction n with
  | zero => simp [cantorPoly]
  | succ n ih =>
    rw [← Nat.add_assoc, cantorPoly, ih, cantorPoly, pow_add, pow_succ']
    have hidx : s + (m + n) = s + m + n := by omega
    rw [hidx]
    ring

lemma isCoprime_eight_pow_nine_pow (a b : ℕ) :
    IsCoprime ((8 : ℤ) ^ a) ((9 : ℤ) ^ b) := by
  have h : Nat.Coprime (8 ^ a) (9 ^ b) :=
    (show Nat.Coprime 8 9 by decide).pow a b
  exact_mod_cast Nat.isCoprime_iff_coprime.mpr h

lemma isCoprime_nine_pow_eight_pow (a b : ℕ) :
    IsCoprime ((9 : ℤ) ^ a) ((8 : ℤ) ^ b) :=
  (isCoprime_eight_pow_nine_pow b a).symm

/-- Downward prefix divisibility for `9^n x + F(0, n) y` modulo `8^m` (`m ≤ n`). -/
lemma cantorPoly_prefix_dvd (b : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) (x y : ℤ)
    (hdvd : ((8 : ℤ) ^ m) ∣ ((9 : ℤ) ^ n * x + (cantorPoly b 0 n : ℤ) * y)) :
    ((8 : ℤ) ^ m) ∣ ((9 : ℤ) ^ m * x + (cantorPoly b 0 m : ℤ) * y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsplit : (9 : ℤ) ^ (m + k) * x + (cantorPoly b 0 (m + k) : ℤ) * y =
      (9 : ℤ) ^ k * ((9 : ℤ) ^ m * x + (cantorPoly b 0 m : ℤ) * y) +
      (8 : ℤ) ^ m * ((cantorPoly b m k : ℤ) * y) := by
    rw [cantorPoly_add, zero_add, pow_add]
    push_cast
    ring
  rw [hsplit] at hdvd
  have hmul : ((8 : ℤ) ^ m) ∣
      (9 : ℤ) ^ k * ((9 : ℤ) ^ m * x + (cantorPoly b 0 m : ℤ) * y) := by
    have h2 : ((8 : ℤ) ^ m) ∣ (8 : ℤ) ^ m * ((cantorPoly b m k : ℤ) * y) := dvd_mul_right _ _
    have := dvd_sub hdvd h2
    simpa using this
  exact coprime_dvd_of_dvd_mul_left (isCoprime_eight_pow_nine_pow m k) hmul

/-- Two-sided `72^L` CRT middle-state compatibility for `K_{8/9}`. -/
def CantorMiddleCompatible (b : ℕ → ℕ) (L : ℕ) (u : ℤ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ n : ℤ,
    (9 : ℤ) ^ L * n = (8 : ℤ) ^ L * u - (cantorPoly b 0 L : ℤ) * (d : ℤ) ∧
    ((8 : ℤ) ^ (2 * L)) ∣ ((9 : ℤ) ^ (2 * L) * n + (cantorPoly b 0 (2 * L) : ℤ) * (d : ℤ))

lemma cantorMiddleCompatible_iff_congs (b : ℕ → ℕ) (L : ℕ) (u : ℤ) (d : ℕ) :
    CantorMiddleCompatible b L u d ↔
      0 < d ∧
      ((9 : ℤ) ^ L ∣ ((8 : ℤ) ^ L * u - (cantorPoly b 0 L : ℤ) * (d : ℤ))) ∧
      ((8 : ℤ) ^ L ∣ ((9 : ℤ) ^ L * u + (cantorPoly b L L : ℤ) * (d : ℤ))) := by
  constructor
  · rintro ⟨hd, n, hn, h8⟩
    refine ⟨hd, ⟨n, hn.symm⟩, ?_⟩
    have h2L : 2 * L = L + L := by omega
    have hexpand : (9 : ℤ) ^ (2 * L) * n + (cantorPoly b 0 (2 * L) : ℤ) * (d : ℤ) =
        (8 : ℤ) ^ L * ((9 : ℤ) ^ L * u + (cantorPoly b L L : ℤ) * (d : ℤ)) := by
      rw [h2L, cantorPoly_add, zero_add, pow_add]
      push_cast
      have h1 : (9 : ℤ) ^ L * (9 : ℤ) ^ L * n = (9 : ℤ) ^ L * ((9 : ℤ) ^ L * n) := by ring
      rw [h1, hn]
      ring
    rw [hexpand, h2L, pow_add] at h8
    rcases h8 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpos : ((8 : ℤ) ^ L) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos (by linarith)
  · rintro ⟨hd, ⟨n, hn⟩, ⟨k, hk⟩⟩
    refine ⟨hd, n, hn.symm, ?_⟩
    have h2L : 2 * L = L + L := by omega
    have hexpand : (9 : ℤ) ^ (2 * L) * n + (cantorPoly b 0 (2 * L) : ℤ) * (d : ℤ) =
        (8 : ℤ) ^ L * ((9 : ℤ) ^ L * u + (cantorPoly b L L : ℤ) * (d : ℤ)) := by
      rw [h2L, cantorPoly_add, zero_add, pow_add]
      push_cast
      have h1 : (9 : ℤ) ^ L * (9 : ℤ) ^ L * n = (9 : ℤ) ^ L * ((9 : ℤ) ^ L * n) := by ring
      rw [h1, ← hn]
      ring
    rw [hexpand, hk, h2L, pow_add]
    exact ⟨k, by ring⟩

theorem cantorMiddleCompatible_iff_single_mod (b : ℕ → ℕ) (L : ℕ) :
    ∃ R : ℕ, R < 72 ^ L ∧
      ∀ u : ℤ, ∀ d : ℕ,
        CantorMiddleCompatible b L u d ↔
        (0 < d ∧ ((72 : ℤ) ^ L ∣ u - (R : ℤ) * (d : ℤ))) := by
  have hcop : Nat.Coprime (9 ^ L) (8 ^ L) :=
    (show Nat.Coprime 9 8 by decide).pow L L
  have h72 : 9 ^ L * 8 ^ L = 72 ^ L := by
    rw [show (72 : ℕ) = 9 * 8 by norm_num, mul_pow]
  obtain ⟨R, hRlt, hiff⟩ := crt_equiv_single_mod
    (Nat.one_le_pow L 9 (by decide))
    (Nat.one_le_pow L 8 (by decide))
    hcop
    ((8 : ℤ) ^ L) ((9 : ℤ) ^ L)
    (cantorPoly b 0 L : ℤ) (-(cantorPoly b L L : ℤ))
    (isCoprime_eight_pow_nine_pow L L)
    (isCoprime_nine_pow_eight_pow L L)
  rw [h72] at hRlt
  refine ⟨R, hRlt, fun u d => ?_⟩
  rw [cantorMiddleCompatible_iff_congs]
  have h72Z : ((9 ^ L * 8 ^ L : ℕ) : ℤ) = (72 : ℤ) ^ L := by exact_mod_cast h72
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨hd, ?_⟩
    have hm := (hiff u d).mp ⟨h1, by simpa [sub_neg_eq_add] using h2⟩
    rwa [h72Z] at hm
  · rintro ⟨hd, hmod⟩
    rw [← h72Z] at hmod
    obtain ⟨h1, h2⟩ := (hiff u d).mpr hmod
    exact ⟨hd, h1, by simpa [sub_neg_eq_add] using h2⟩

theorem exists_cantorMiddleCompatible_le_sqrt (b : ℕ → ℕ) (L : ℕ) :
    ∃ u : ℤ, ∃ d : ℕ, CantorMiddleCompatible b L u d ∧ max u.natAbs d ≤ Nat.sqrt (72 ^ L) := by
  obtain ⟨R, _, hiff⟩ := cantorMiddleCompatible_iff_single_mod b L
  obtain ⟨u, d, hd1, hdvd, hle⟩ := crt_pigeonhole_height (Nat.one_le_pow L 72 (by decide)) (R : ℤ)
  exact ⟨u, d, (hiff u d).mpr ⟨hd1, by exact_mod_cast hdvd⟩, hle⟩

private lemma exists_cantorHasHeight (b : ℕ → ℕ) (L : ℕ) :
    ∃ h : ℕ, ∃ u : ℤ, ∃ d : ℕ, CantorMiddleCompatible b L u d ∧ max u.natAbs d ≤ h :=
  ⟨Nat.sqrt (72 ^ L), exists_cantorMiddleCompatible_le_sqrt b L⟩

/-- Minimal `72^L` CRT reconstruction height `H_L(b)` for binary sequences in `K_{8/9}`. -/
noncomputable def cantorReconHeight (b : ℕ → ℕ) (L : ℕ) : ℕ :=
  Nat.find (exists_cantorHasHeight b L)

lemma cantorReconHeight_spec (b : ℕ → ℕ) (L : ℕ) :
    ∃ u : ℤ, ∃ d : ℕ, CantorMiddleCompatible b L u d ∧ max u.natAbs d ≤ cantorReconHeight b L :=
  Nat.find_spec (exists_cantorHasHeight b L)

lemma cantorReconHeight_le (b : ℕ → ℕ) (L : ℕ) {u : ℤ} {d : ℕ} (h : CantorMiddleCompatible b L u d) :
    cantorReconHeight b L ≤ max u.natAbs d :=
  Nat.find_min' (exists_cantorHasHeight b L) ⟨u, d, h, le_refl _⟩

/-- **2D Pigeonhole Upper Bound for `K_{8/9}`:** `H_L(b) ≤ ⌊√(72^L)⌋` for every `b` and `L`. -/
theorem cantorReconHeight_le_sqrt (b : ℕ → ℕ) (L : ℕ) :
    cantorReconHeight b L ≤ Nat.sqrt (72 ^ L) := by
  obtain ⟨u, d, hmc, hle⟩ := exists_cantorMiddleCompatible_le_sqrt b L
  exact le_trans (cantorReconHeight_le b L hmc) hle

/-- Core algebraic determinant identity for the `(8, 9)` Cantor reconstruction lattice. -/
theorem cantor_det_identity (P Q F b u d v e n m : ℤ)
    (hn : Q * n = P * u - F * d)
    (hm : 9 * Q * m = 8 * P * v - (9 * F + b * P) * e) :
    9 * Q * (n * e - m * d) = P * ((9 * u + b * d) * e - 8 * v * d) := by
  calc 9 * Q * (n * e - m * d) = 9 * (Q * n) * e - (9 * Q * m) * d := by ring
    _ = 9 * (P * u - F * d) * e - (8 * P * v - (9 * F + b * P) * e) * d := by rw [hn, hm]
    _ = P * ((9 * u + b * d) * e - 8 * v * d) := by ring

/-- **Consecutive `9 · 72^L` Determinant Divisibility** (Moonshot #9, Theorem 1):
`9 * 72^L ∣ (9 u + b_L d) e - 8 v d`. -/
theorem cantor_consecutive_det_dvd (b : ℕ → ℕ) (L : ℕ) {u v : ℤ} {d e : ℕ}
    (hL : CantorMiddleCompatible b L u d) (hL1 : CantorMiddleCompatible b (L + 1) v e) :
    ((9 : ℤ) * (72 : ℤ) ^ L) ∣
      ((9 * u + (b L : ℤ) * (d : ℤ)) * (e : ℤ) - 8 * v * (d : ℤ)) := by
  rcases hL with ⟨_, n, hn, h8n⟩
  rcases hL1 with ⟨_, m, hm, h8m⟩
  have h8m_pref : ((8 : ℤ) ^ (2 * L)) ∣
      ((9 : ℤ) ^ (2 * L) * m + (cantorPoly b 0 (2 * L) : ℤ) * (e : ℤ)) :=
    cantorPoly_prefix_dvd b (by omega) m (e : ℤ)
      (dvd_trans (pow_dvd_pow (8 : ℤ) (by omega : 2 * L ≤ 2 * (L + 1))) h8m)
  have h9_ne_md : ((8 : ℤ) ^ (2 * L)) ∣
      (9 : ℤ) ^ (2 * L) * (n * (e : ℤ) - m * (d : ℤ)) := by
    have heq : (9 : ℤ) ^ (2 * L) * (n * (e : ℤ) - m * (d : ℤ)) =
        ((9 : ℤ) ^ (2 * L) * n + (cantorPoly b 0 (2 * L) : ℤ) * (d : ℤ)) * (e : ℤ) -
        ((9 : ℤ) ^ (2 * L) * m + (cantorPoly b 0 (2 * L) : ℤ) * (e : ℤ)) * (d : ℤ) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left h8n _) (dvd_mul_of_dvd_left h8m_pref _)
  have hne_md : ((8 : ℤ) ^ (2 * L)) ∣ (n * (e : ℤ) - m * (d : ℤ)) :=
    coprime_dvd_of_dvd_mul_left (isCoprime_eight_pow_nine_pow _ _) h9_ne_md
  have hm' : 9 * (9 : ℤ) ^ L * m =
      8 * (8 : ℤ) ^ L * v -
      (9 * (cantorPoly b 0 L : ℤ) + (b L : ℤ) * (8 : ℤ) ^ L) * (e : ℤ) := by
    have hpow9 : 9 * (9 : ℤ) ^ L = (9 : ℤ) ^ (L + 1) := by rw [pow_succ']
    have hpow8 : 8 * (8 : ℤ) ^ L = (8 : ℤ) ^ (L + 1) := by rw [pow_succ']
    have hF : 9 * (cantorPoly b 0 L : ℤ) + (b L : ℤ) * (8 : ℤ) ^ L =
        (cantorPoly b 0 (L + 1) : ℤ) := by simp [cantorPoly]
    rw [hpow9, hpow8, hF]
    exact hm
  have hdet := cantor_det_identity
    ((8 : ℤ) ^ L) ((9 : ℤ) ^ L) (cantorPoly b 0 L : ℤ) (b L : ℤ)
    u (d : ℤ) v (e : ℤ) n m hn hm'
  rw [show 2 * L = L + L by omega, pow_add] at hne_md
  rcases hne_md with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpos : ((8 : ℤ) ^ L) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpos
  have h72 : (72 : ℤ) ^ L = (9 : ℤ) ^ L * (8 : ℤ) ^ L := by
    rw [show (72 : ℤ) = 9 * 8 by norm_num, mul_pow]
  calc (8 : ℤ) ^ L * ((9 * u + (b L : ℤ) * (d : ℤ)) * (e : ℤ) - 8 * v * (d : ℤ))
      = 9 * (9 : ℤ) ^ L * (n * (e : ℤ) - m * (d : ℤ)) := hdet.symm
    _ = 9 * (9 : ℤ) ^ L * ((8 : ℤ) ^ L * (8 : ℤ) ^ L * k) := by rw [hk]
    _ = (8 : ℤ) ^ L * (9 * (72 : ℤ) ^ L * k) := by rw [h72]; ring

/-- `2`-adic rationality of a binary code `b` in `K_{8/9}`. -/
def CantorRational (b : ℕ → ℕ) : Prop :=
  ∃ P : ℤ, ∃ Q : ℕ, 0 < Q ∧
    ∀ n : ℕ, ((8 : ℤ) ^ n) ∣ ((9 : ℤ) ^ n * P + (cantorPoly b 0 n : ℤ) * (Q : ℤ))

/-- **Theorem 1 (Moonshot #9) — Exact `72^L` Reconstruction Dichotomy (`nine_eighths_crt_dichotomy`):**
For every binary sequence `b : ℕ → ℕ` (`∀ i, b i ≤ 1`):
- **Rational branch (`CantorRational b`):** `∃ C > 0, ∀ L, H_L(b) ≤ C * (9 / 8)^L`.
- **Irrational branch (`¬ CantorRational b`):** `∀ L, H_L(b) ≤ ⌊√(72^L)⌋` AND infinitely many `L`
  satisfy `72^L ≤ 2 * H_L(b) * H_{L+1}(b)`. -/
theorem nine_eighths_crt_dichotomy (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) :
    (CantorRational b → ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, (cantorReconHeight b L : ℝ) ≤ C * (9 / 8 : ℝ) ^ L) ∧
    (¬ CantorRational b →
      (∀ L : ℕ, cantorReconHeight b L ≤ Nat.sqrt (72 ^ L)) ∧
      (∀ L₀ : ℕ, ∃ L ≥ L₀, 72 ^ L ≤ 2 * (cantorReconHeight b L * cantorReconHeight b (L + 1)))) := by
  constructor
  · rintro ⟨P, Q, hQpos, hcong⟩
    let u : ℕ → ℤ := fun n => ((9 : ℤ) ^ n * P + (cantorPoly b 0 n : ℤ) * (Q : ℤ)) / (8 : ℤ) ^ n
    have hu_spec : ∀ n, (8 : ℤ) ^ n * u n = (9 : ℤ) ^ n * P + (cantorPoly b 0 n : ℤ) * (Q : ℤ) :=
      fun n => Int.mul_ediv_cancel' (hcong n)
    have hu_step : ∀ n, 8 * u (n + 1) = 9 * u n + (b n : ℤ) * (Q : ℤ) := by
      intro n
      have hpos : ((8 : ℤ) ^ n) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      calc (8 : ℤ) ^ n * (8 * u (n + 1))
          = (8 : ℤ) ^ (n + 1) * u (n + 1) := by rw [pow_succ']; ring
        _ = (9 : ℤ) ^ (n + 1) * P + (cantorPoly b 0 (n + 1) : ℤ) * (Q : ℤ) := hu_spec (n + 1)
        _ = 9 * ((9 : ℤ) ^ n * P + (cantorPoly b 0 n : ℤ) * (Q : ℤ)) +
            (b n : ℤ) * (8 : ℤ) ^ n * (Q : ℤ) := by
            simp only [cantorPoly, zero_add, pow_succ']; push_cast; ring
        _ = 9 * ((8 : ℤ) ^ n * u n) + (b n : ℤ) * (8 : ℤ) ^ n * (Q : ℤ) := by rw [hu_spec n]
        _ = (8 : ℤ) ^ n * (9 * u n + (b n : ℤ) * (Q : ℤ)) := by ring
    have hu_bound : ∀ L, (8 : ℤ) ^ L * (|u L| + (Q : ℤ)) ≤ (9 : ℤ) ^ L * (|P| + (Q : ℤ)) := by
      intro L
      induction L with
      | zero => simp [u, cantorPoly]
      | succ L ih =>
        have hst := hu_step L
        have hbL : (b L : ℤ) ≤ 1 := by exact_mod_cast hb L
        have h8u : 8 * |u (L + 1)| ≤ 9 * |u L| + (Q : ℤ) := by
          have habs_bQ : |(b L : ℤ) * (Q : ℤ)| = (b L : ℤ) * (Q : ℤ) :=
            abs_of_nonneg (by positivity)
          calc 8 * |u (L + 1)| = |8 * u (L + 1)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 8)]
            _ = |9 * u L + (b L : ℤ) * (Q : ℤ)| := by rw [hst]
            _ ≤ |9 * u L| + |(b L : ℤ) * (Q : ℤ)| := abs_add_le _ _
            _ = 9 * |u L| + (b L : ℤ) * (Q : ℤ) := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 9), habs_bQ]
            _ ≤ 9 * |u L| + (Q : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) Q]
        have hstep_ineq : 8 * (|u (L + 1)| + (Q : ℤ)) ≤ 9 * (|u L| + (Q : ℤ)) := by linarith
        calc (8 : ℤ) ^ (L + 1) * (|u (L + 1)| + (Q : ℤ))
            = (8 : ℤ) ^ L * (8 * (|u (L + 1)| + (Q : ℤ))) := by rw [pow_succ]; ring
          _ ≤ (8 : ℤ) ^ L * (9 * (|u L| + (Q : ℤ))) :=
              mul_le_mul_of_nonneg_left hstep_ineq (by positivity)
          _ = 9 * ((8 : ℤ) ^ L * (|u L| + (Q : ℤ))) := by ring
          _ ≤ 9 * ((9 : ℤ) ^ L * (|P| + (Q : ℤ))) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (9 : ℤ) ^ (L + 1) * (|P| + (Q : ℤ)) := by rw [pow_succ']; ring
    refine ⟨(|P| + Q : ℤ) + 1, by positivity, fun L => ?_⟩
    have hmc : CantorMiddleCompatible b L (u L) Q := ⟨hQpos, P, by linarith [hu_spec L], hcong (2 * L)⟩
    have hle : cantorReconHeight b L ≤ max (u L).natAbs Q := cantorReconHeight_le b L hmc
    have hboundR : (8 : ℝ) ^ L * (|(u L : ℝ)| + (Q : ℝ)) ≤ (9 : ℝ) ^ L * (|(P : ℝ)| + (Q : ℝ)) := by
      exact_mod_cast hu_bound L
    have hmax_le : (cantorReconHeight b L : ℝ) ≤ |(u L : ℝ)| + (Q : ℝ) := by
      have h1 : (cantorReconHeight b L : ℝ) ≤ max ((u L).natAbs : ℝ) (Q : ℝ) := by exact_mod_cast hle
      have h2 : ((u L).natAbs : ℝ) = |(u L : ℝ)| := natAbs_cast_real _
      rw [h2] at h1
      exact le_trans h1 (max_le (by linarith [Nat.cast_nonneg (α := ℝ) Q]) (by linarith [abs_nonneg (u L : ℝ)]))
    have h8L : (0 : ℝ) < (8 : ℝ) ^ L := by positivity
    have hdiv : |(u L : ℝ)| + (Q : ℝ) ≤ (|(P : ℝ)| + (Q : ℝ)) * (9 / 8 : ℝ) ^ L := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ h8L]; linarith
    have hC : |(P : ℝ)| + (Q : ℝ) ≤ ((|P| + Q : ℤ) + 1 : ℝ) := by push_cast; linarith
    exact le_trans hmax_le (le_trans hdiv (mul_le_mul_of_nonneg_right hC (by positivity)))
  · intro hirr
    refine ⟨cantorReconHeight_le_sqrt b, fun L₀ => ?_⟩
    choose u d hmc hmin using fun L => cantorReconHeight_spec b L
    by_contra hall
    push Not at hall
    have hzero : ∀ L ≥ L₀,
        (9 * u L + (b L : ℤ) * (d L : ℤ)) * (d (L + 1) : ℤ) - 8 * u (L + 1) * (d L : ℤ) = 0 := by
      intro L hL
      by_contra hne
      set Δ : ℤ := (9 * u L + (b L : ℤ) * (d L : ℤ)) * (d (L + 1) : ℤ) - 8 * u (L + 1) * (d L : ℤ)
      have hdvd := cantor_consecutive_det_dvd b L (hmc L) (hmc (L + 1))
      have hlow : (9 : ℤ) * (72 : ℤ) ^ L ≤ |Δ| := int_le_abs_of_dvd (by positivity) hne hdvd
      have hu_le : |u L| ≤ (cantorReconHeight b L : ℤ) := by
        have := le_trans (le_max_left _ _) (hmin L)
        rw [Int.abs_eq_natAbs]; exact_mod_cast this
      have hd_le : (d L : ℤ) ≤ (cantorReconHeight b L : ℤ) := by
        exact_mod_cast le_trans (le_max_right _ _) (hmin L)
      have hv_le : |u (L + 1)| ≤ (cantorReconHeight b (L + 1) : ℤ) := by
        have := le_trans (le_max_left _ _) (hmin (L + 1))
        rw [Int.abs_eq_natAbs]; exact_mod_cast this
      have he_le : (d (L + 1) : ℤ) ≤ (cantorReconHeight b (L + 1) : ℤ) := by
        exact_mod_cast le_trans (le_max_right _ _) (hmin (L + 1))
      have hbL : (b L : ℤ) ≤ 1 := by exact_mod_cast hb L
      have hup : |Δ| ≤ 18 * ((cantorReconHeight b L : ℤ) * (cantorReconHeight b (L + 1) : ℤ)) := by
        have htri : |Δ| ≤ |(9 * u L + (b L : ℤ) * (d L : ℤ)) * (d (L + 1) : ℤ)| +
            |8 * u (L + 1) * (d L : ℤ)| := abs_sub _ _
        have h1 : |(9 * u L + (b L : ℤ) * (d L : ℤ)) * (d (L + 1) : ℤ)| ≤
            10 * (cantorReconHeight b L : ℤ) * (cantorReconHeight b (L + 1) : ℤ) := by
          have habs_e : |(d (L + 1) : ℤ)| = (d (L + 1) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
          have habs_bd : |(b L : ℤ) * (d L : ℤ)| = (b L : ℤ) * (d L : ℤ) := abs_of_nonneg (by positivity)
          rw [abs_mul, habs_e]
          have h9 : |9 * u L + (b L : ℤ) * (d L : ℤ)| ≤ 10 * (cantorReconHeight b L : ℤ) := by
            have := abs_add_le (9 * u L) ((b L : ℤ) * (d L : ℤ))
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 9), habs_bd] at this
            nlinarith [Nat.cast_nonneg (α := ℤ) (d L)]
          nlinarith [Nat.cast_nonneg (α := ℤ) (cantorReconHeight b (L + 1))]
        have h2 : |8 * u (L + 1) * (d L : ℤ)| ≤
            8 * (cantorReconHeight b L : ℤ) * (cantorReconHeight b (L + 1) : ℤ) := by
          have habs_d : |(d L : ℤ)| = (d L : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 8), habs_d]
          nlinarith [abs_nonneg (u (L + 1)), Nat.cast_nonneg (α := ℤ) (d L)]
        linarith
      have h72Z : (72 : ℤ) ^ L ≤ 2 * ((cantorReconHeight b L : ℤ) * (cantorReconHeight b (L + 1) : ℤ)) := by
        linarith
      have h72N : 72 ^ L ≤ 2 * (cantorReconHeight b L * cantorReconHeight b (L + 1)) := by
        exact_mod_cast h72Z
      exact absurd h72N (not_le.mpr (hall L hL))
    -- Eventual zero determinant forces CantorRational b
    apply hirr
    choose n hn_eq hn_8 using fun L => (hmc L).2
    have hd_pos : ∀ L, 0 < d L := fun L => (hmc L).1
    have hstep : ∀ L ≥ L₀, n L * (d (L + 1) : ℤ) = n (L + 1) * (d L : ℤ) := by
      intro L hL
      have hm' : 9 * (9 : ℤ) ^ L * n (L + 1) =
          8 * (8 : ℤ) ^ L * u (L + 1) -
          (9 * (cantorPoly b 0 L : ℤ) + (b L : ℤ) * (8 : ℤ) ^ L) * (d (L + 1) : ℤ) := by
        have hpow9 : 9 * (9 : ℤ) ^ L = (9 : ℤ) ^ (L + 1) := by rw [pow_succ']
        have hpow8 : 8 * (8 : ℤ) ^ L = (8 : ℤ) ^ (L + 1) := by rw [pow_succ']
        have hF : 9 * (cantorPoly b 0 L : ℤ) + (b L : ℤ) * (8 : ℤ) ^ L =
            (cantorPoly b 0 (L + 1) : ℤ) := by simp [cantorPoly]
        rw [hpow9, hpow8, hF]; exact hn_eq (L + 1)
      have hdet := cantor_det_identity ((8 : ℤ) ^ L) ((9 : ℤ) ^ L) (cantorPoly b 0 L : ℤ) (b L : ℤ)
        (u L) (d L : ℤ) (u (L + 1)) (d (L + 1) : ℤ) (n L) (n (L + 1)) (hn_eq L) hm'
      rw [hzero L hL, mul_zero] at hdet
      have h9ne : (9 * (9 : ℤ) ^ L) ≠ 0 := by positivity
      have hsub0 : n L * (d (L + 1) : ℤ) - n (L + 1) * (d L : ℤ) = 0 :=
        (mul_eq_zero.mp hdet).resolve_left h9ne
      linarith
    have hprop : ∀ k : ℕ, n L₀ * (d (L₀ + k) : ℤ) = n (L₀ + k) * (d L₀ : ℤ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hstep (L₀ + k) (by omega)
        have hdk : (d (L₀ + k) : ℤ) ≠ 0 := by exact_mod_cast (hd_pos (L₀ + k)).ne'
        apply mul_right_cancel₀ hdk
        calc n L₀ * (d (L₀ + (k + 1)) : ℤ) * (d (L₀ + k) : ℤ)
            = (n L₀ * (d (L₀ + k) : ℤ)) * (d (L₀ + k + 1) : ℤ) := by ring
          _ = (n (L₀ + k) * (d L₀ : ℤ)) * (d (L₀ + k + 1) : ℤ) := by rw [ih]
          _ = (n (L₀ + k) * (d (L₀ + k + 1) : ℤ)) * (d L₀ : ℤ) := by ring
          _ = (n (L₀ + k + 1) * (d (L₀ + k) : ℤ)) * (d L₀ : ℤ) := by rw [hs]
          _ = n (L₀ + (k + 1)) * (d L₀ : ℤ) * (d (L₀ + k) : ℤ) := by ring
    refine ⟨n L₀, d L₀, hd_pos L₀, fun m => ?_⟩
    set L := max L₀ (2 * m)
    have hL_ge : L₀ ≤ L := le_max_left _ _
    have hL_m : 2 * m ≤ L := le_max_right _ _
    have hpropL : n L₀ * (d L : ℤ) = n L * (d L₀ : ℤ) := by
      have h := hprop (L - L₀); rwa [Nat.add_sub_cancel' hL_ge] at h
    have hdvd_mul : ((8 : ℤ) ^ (2 * L)) ∣
        (d L : ℤ) * ((9 : ℤ) ^ (2 * L) * n L₀ + (cantorPoly b 0 (2 * L) : ℤ) * (d L₀ : ℤ)) := by
      have heq : (d L : ℤ) * ((9 : ℤ) ^ (2 * L) * n L₀ + (cantorPoly b 0 (2 * L) : ℤ) * (d L₀ : ℤ)) =
          (d L₀ : ℤ) * ((9 : ℤ) ^ (2 * L) * n L + (cantorPoly b 0 (2 * L) : ℤ) * (d L : ℤ)) := by
        have : (9 : ℤ) ^ (2 * L) * (n L₀ * (d L : ℤ)) = (9 : ℤ) ^ (2 * L) * (n L * (d L₀ : ℤ)) := by
          rw [hpropL]
        linarith
      rw [heq]; exact dvd_mul_of_dvd_right (hn_8 L) _
    set v := (d L).factorization 2
    have hv_dvd : 2 ^ v ∣ d L := Nat.ordProj_dvd (d L) 2
    set d' := d L / 2 ^ v
    have hdL_eq : d L = 2 ^ v * d' := (Nat.mul_div_cancel' hv_dvd).symm
    have hd'_odd : ¬ (2 ∣ d') := by
      intro h2
      have hpow : 2 ^ (v + 1) ∣ d L := by
        rw [hdL_eq, pow_succ]; rcases h2 with ⟨t, ht⟩; exact ⟨t, by rw [ht]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (hd_pos L).ne').mp hpow
      omega
    have hdL_le_sqrt : d L ≤ Nat.sqrt (72 ^ L) :=
      le_trans (le_trans (le_max_right _ _) (hmin L)) (cantorReconHeight_le_sqrt b L)
    have h2v_sq : 2 ^ (2 * v) ≤ 72 ^ L := by
      have h1 : 2 ^ v ≤ d L := Nat.le_of_dvd (hd_pos L) hv_dvd
      calc 2 ^ (2 * v) = 2 ^ v * 2 ^ v := by rw [two_mul, pow_add]
        _ ≤ d L * d L := Nat.mul_le_mul h1 h1
        _ ≤ Nat.sqrt (72 ^ L) * Nat.sqrt (72 ^ L) := Nat.mul_le_mul hdL_le_sqrt hdL_le_sqrt
        _ ≤ 72 ^ L := Nat.sqrt_le (72 ^ L)
    have hv_3m_le : v + 3 * m ≤ 6 * L := by
      have h2_ineq : 2 ^ (2 * (v + 3 * m)) ≤ 2 ^ (12 * L) := by
        have h6m : 2 ^ (6 * m) ≤ 8 ^ L := by
          have : 8 ^ L = 2 ^ (3 * L) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h576 : 72 ^ L * 8 ^ L = 576 ^ L := by
          rw [← mul_pow]; norm_num
        have h4096 : 2 ^ (12 * L) = 4096 ^ L := by
          rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_mul]
        calc 2 ^ (2 * (v + 3 * m)) = 2 ^ (2 * v) * 2 ^ (6 * m) := by
              rw [show 2 * (v + 3 * m) = 2 * v + 6 * m by omega, pow_add]
          _ ≤ 72 ^ L * 8 ^ L := Nat.mul_le_mul h2v_sq h6m
          _ = 576 ^ L := h576
          _ ≤ 4096 ^ L := Nat.pow_le_pow_left (by decide) L
          _ = 2 ^ (12 * L) := h4096.symm
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_ineq
      omega
    have h8_eq : (8 : ℤ) ^ (2 * L) = (2 : ℤ) ^ (6 * L) := by
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, show 3 * (2 * L) = 6 * L by omega]
    have h8m_eq : (8 : ℤ) ^ m = (2 : ℤ) ^ (3 * m) := by
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [h8_eq] at hdvd_mul
    have hdvd_v3m : ((2 : ℤ) ^ (v + 3 * m)) ∣
        ((2 : ℤ) ^ v * (d' : ℤ) * ((9 : ℤ) ^ (2 * L) * n L₀ + (cantorPoly b 0 (2 * L) : ℤ) * (d L₀ : ℤ))) := by
      have hcast : (d L : ℤ) = (2 : ℤ) ^ v * (d' : ℤ) := by exact_mod_cast hdL_eq
      rw [← hcast]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) hv_3m_le) hdvd_mul
    rw [pow_add] at hdvd_v3m
    have hdvd_3m' : ((2 : ℤ) ^ (3 * m)) ∣
        ((d' : ℤ) * ((9 : ℤ) ^ (2 * L) * n L₀ + (cantorPoly b 0 (2 * L) : ℤ) * (d L₀ : ℤ))) := by
      rcases hdvd_v3m with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hne : ((2 : ℤ) ^ v) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne; linarith
    have hcop_d' : IsCoprime ((2 : ℤ) ^ (3 * m)) (d' : ℤ) := by
      have hc : Nat.Coprime (2 ^ (3 * m)) d' :=
        ((Nat.prime_two.coprime_iff_not_dvd).mpr hd'_odd).pow_left _
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr hc
    have hdvd_2L : ((8 : ℤ) ^ m) ∣
        ((9 : ℤ) ^ (2 * L) * n L₀ + (cantorPoly b 0 (2 * L) : ℤ) * (d L₀ : ℤ)) := by
      rw [h8m_eq]; exact coprime_dvd_of_dvd_mul_left hcop_d' hdvd_3m'
    exact cantorPoly_prefix_dvd b (by omega) (n L₀) (d L₀ : ℤ) hdvd_2L

/-- **Forbidden Open Exponential Growth Band `(9/8, √72)` for `K_{8/9}`:**
No irrational binary sequence can satisfy `cantorReconHeight b L ≤ C * lam ^ L` for any `lam < √72`. -/
theorem nine_eighths_forbidden_gap (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1)
    (hirr : ¬ CantorRational b) {lam C : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt : lam < Real.sqrt 72)
    (hC : 0 < C) :
    ¬ (∀ L : ℕ, (cantorReconHeight b L : ℝ) ≤ C * lam ^ L) := by
  intro hbound
  have hlamsq_lt : lam ^ 2 < 72 := by
    have : lam ^ 2 < (Real.sqrt 72) ^ 2 := by nlinarith [Real.sqrt_nonneg 72]
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72)] at this
  have hratio_lt : lam ^ 2 / 72 < 1 := (div_lt_one (by norm_num)).mpr hlamsq_lt
  have htend : Tendsto (fun L : ℕ => (lam ^ 2 / 72) ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
  have hε : 0 < 1 / (2 * C ^ 2 * (lam + 1)) := by positivity
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp htend) _ hε
  obtain ⟨L, hL_ge, h72⟩ := ((nine_eighths_crt_dichotomy b hb).2 hirr).2 L₀
  have h72R : (72 : ℝ) ^ L ≤ 2 * ((cantorReconHeight b L : ℝ) * (cantorReconHeight b (L + 1) : ℝ)) := by
    exact_mod_cast h72
  have hprod_up : 2 * ((cantorReconHeight b L : ℝ) * (cantorReconHeight b (L + 1) : ℝ)) ≤
      2 * C ^ 2 * lam * (lam ^ 2) ^ L := by
    have hmul : (cantorReconHeight b L : ℝ) * (cantorReconHeight b (L + 1) : ℝ) ≤
        (C * lam ^ L) * (C * lam ^ (L + 1)) :=
      mul_le_mul (hbound L) (hbound (L + 1)) (Nat.cast_nonneg _) (by positivity)
    have hsq : (lam ^ 2) ^ L = lam ^ L * lam ^ L := by
      rw [← pow_mul, two_mul, pow_add]
    have hrhs : 2 * ((C * lam ^ L) * (C * lam ^ (L + 1))) = 2 * C ^ 2 * lam * (lam ^ 2) ^ L := by
      rw [pow_succ, hsq]; ring
    linarith
  have hsmall := hL₀ L hL_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow] at hsmall
  have h72pos : (0 : ℝ) < (72 : ℝ) ^ L := by positivity
  rw [div_lt_div_iff₀ h72pos (by positivity)] at hsmall
  have hle_lam : 2 * C ^ 2 * lam * (lam ^ 2) ^ L ≤ 2 * C ^ 2 * (lam + 1) * (lam ^ 2) ^ L := by
    have h1 : 0 ≤ 2 * C ^ 2 * (lam ^ 2) ^ L := by positivity
    nlinarith
  linarith

end NineEighthsCRT

/-! ## Section 4: Pillar 1C — Sparse-Spike Counterexample to Unrestricted `√M_L` Normalization -/

section SparseSpikeCounterexample

/-- Decidable predicate for `j = 4^r` with `r ≥ 1`. -/
def isPowFour (j : ℕ) : Bool :=
  decide (4 ≤ j ∧ 4 ^ Nat.log 4 j = j)

/-- Moonshot #11 Theorem 2 sparse-spike valuation sequence: `10 * j` at `j = 4^r` (`r ≥ 1`), else `2`. -/
def spikeWord (j : ℕ) : ℕ :=
  if isPowFour j then 10 * j else 2

lemma spikeWord_pos (j : ℕ) : 1 ≤ spikeWord j := by
  unfold spikeWord
  by_cases h : isPowFour j = true
  · simp only [h, ↓reduceIte]
    have h4 : 4 ≤ j := (of_decide_eq_true h).1
    omega
  · simp [h]

lemma spikeWord_at_pow4 {r : ℕ} (hr : 1 ≤ r) : spikeWord (4 ^ r) = 10 * 4 ^ r := by
  have hge : 4 ≤ 4 ^ r := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hlog : Nat.log 4 (4 ^ r) = r := Nat.log_pow (by decide) r
  have his : isPowFour (4 ^ r) = true := by
    simp [isPowFour, hge, hlog]
  simp [spikeWord, his]

/-- Linear cumulative valuation sum `S_n(spikeWord) ≤ 16 * n` (bounded average valuation). -/
theorem spikeWord_linear_sum (n : ℕ) : valSum spikeWord n ≤ 16 * n := by
  have hsplit : valSum spikeWord n ≤
      2 * n + ∑ j ∈ (Finset.range n).filter (fun j => isPowFour j = true), 10 * j := by
    unfold valSum
    calc ∑ j ∈ Finset.range n, spikeWord j
        ≤ ∑ j ∈ Finset.range n, (2 + if isPowFour j = true then 10 * j else 0) := by
          apply Finset.sum_le_sum
          intro j _
          unfold spikeWord
          by_cases h : isPowFour j = true <;> simp [h]
      _ = 2 * n + ∑ j ∈ Finset.range n, (if isPowFour j = true then 10 * j else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ = 2 * n + ∑ j ∈ (Finset.range n).filter (fun j => isPowFour j = true), 10 * j := by
          rw [Finset.sum_filter]
  -- Map filtered powers of 4 into Finset.range (Nat.log 4 n + 1) via Nat.log 4
  have hpow_sum : ∑ j ∈ (Finset.range n).filter (fun j => isPowFour j = true), 10 * j ≤ 14 * n := by
    by_cases hn : n = 0
    · subst hn; simp
    · set R := Nat.log 4 n
      have hsub : ((Finset.range n).filter (fun j => isPowFour j = true)) ⊆
          (Finset.range (R + 1)).image (fun r => 4 ^ r) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h4 : 4 ≤ j ∧ 4 ^ Nat.log 4 j = j := of_decide_eq_true hj.2
        refine Finset.mem_image.mpr ⟨Nat.log 4 j, Finset.mem_range.mpr ?_, h4.2⟩
        have hle : Nat.log 4 j ≤ R := Nat.log_mono_right (le_of_lt hj.1)
        omega
      have h1 : ∑ j ∈ (Finset.range n).filter (fun j => isPowFour j = true), 10 * j ≤
          ∑ j ∈ (Finset.range (R + 1)).image (fun r => 4 ^ r), 10 * j :=
        Finset.sum_le_sum_of_subset hsub
      have hinj : Set.InjOn (fun r => 4 ^ r) (Finset.range (R + 1)) := by
        intro r₁ _ r₂ _ heq
        exact Nat.pow_right_injective (by decide : 1 < 4) heq
      rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h)] at h1
      have hgeom : ∀ k : ℕ, 3 * ∑ r ∈ Finset.range (k + 1), 4 ^ r = 4 ^ (k + 1) - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ 4 (by decide)
          have h2 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by rw [pow_succ']
          omega
      have h4R_le : 4 ^ R ≤ n := Nat.pow_log_le_self 4 hn
      have hsum_le : ∑ r ∈ Finset.range (R + 1), 4 ^ r ≤ 4 * n / 3 := by
        have hg := hgeom R
        have h4R1 : 4 ^ (R + 1) = 4 * 4 ^ R := by rw [pow_succ']
        omega
      have hmul10 : ∑ r ∈ Finset.range (R + 1), 10 * 4 ^ r = 10 * ∑ r ∈ Finset.range (R + 1), 4 ^ r := by
        rw [Finset.mul_sum]
      omega
  omega

/-- **Irrationality of `spikeWord`** (Moonshot #11, Theorem 2):
No rational 2-adic starting point can generate `spikeWord`. -/
theorem spikeWord_irrational : ¬ RationalWord spikeWord := by
  intro hr
  obtain ⟨P, Q, hQpos, hQodd, hcong⟩ := rational_word_odd_reduced spikeWord spikeWord_pos hr
  -- Choose r ≥ 1 large enough that 4 * (|P| + Q) < 2^(9 * 4^r)
  set C := (P.natAbs + Q) + 1
  set r := max 1 (C + 1)
  set p := 4 ^ r
  have hp_ge : C + 1 ≤ p := by
    have hlt : r < 4 ^ r := Nat.lt_pow_self (by decide : 1 < 4)
    omega
  have hspike : spikeWord p = 10 * p := spikeWord_at_pow4 (le_max_left 1 (C + 1))
  have hst := rationalNum_step spikeWord P Q hcong p
  have hodd_next := rationalNum_odd spikeWord spikeWord_pos P Q hQodd hcong (p + 1)
  have hnext_ne : rationalNum spikeWord P Q (p + 1) ≠ 0 := by
    intro h0; rw [h0] at hodd_next; simp at hodd_next
  have h2pow_le : (2 : ℤ) ^ (10 * p) ≤ 3 * |rationalNum spikeWord P Q p| + (Q : ℤ) := by
    have h1 : (2 : ℤ) ^ (10 * p) ≤ |(2 : ℤ) ^ spikeWord p * rationalNum spikeWord P Q (p + 1)| := by
      rw [hspike, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (10 * p))]
      have hge1 : (1 : ℤ) ≤ |rationalNum spikeWord P Q (p + 1)| := by
        rcases lt_or_gt_of_ne hnext_ne with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) (10 * p)]
    have h2 : |3 * rationalNum spikeWord P Q p + (Q : ℤ)| ≤ 3 * |rationalNum spikeWord P Q p| + (Q : ℤ) := by
      have habs_Q : |(Q : ℤ)| = (Q : ℤ) := abs_of_nonneg (Nat.cast_nonneg Q)
      calc |3 * rationalNum spikeWord P Q p + (Q : ℤ)|
          ≤ |3 * rationalNum spikeWord P Q p| + |(Q : ℤ)| := abs_add_le _ _
        _ = 3 * |rationalNum spikeWord P Q p| + (Q : ℤ) := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3), habs_Q]
    rw [hst] at h1
    linarith
  have h32 := rationalNum_abs_le_three_halves spikeWord spikeWord_pos P Q hcong p
  have h2_11 : (2 : ℤ) ^ (11 * p) ≤ 3 * (3 : ℤ) ^ p * (|P| + (Q : ℤ)) := by
    have hmul := mul_le_mul_of_nonneg_left h2pow_le (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ p)
    have hpow : (2 : ℤ) ^ p * (2 : ℤ) ^ (10 * p) = (2 : ℤ) ^ (11 * p) := by
      rw [← pow_add]; congr 1; omega
    have hQnn : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
    have h2p_nn : (0 : ℤ) ≤ (2 : ℤ) ^ p := by positivity
    have hmid : (2 : ℤ) ^ p * (3 * |rationalNum spikeWord P Q p| + (Q : ℤ)) ≤
        3 * ((2 : ℤ) ^ p * (|rationalNum spikeWord P Q p| + (Q : ℤ))) := by nlinarith
    linarith
  have h3_lt_4 : (3 : ℤ) ^ p ≤ (2 : ℤ) ^ (2 * p) := by
    have h1 : 3 ^ p ≤ 4 ^ p := Nat.pow_le_pow_left (by decide) p
    have h2 : 4 ^ p = 2 ^ (2 * p) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h2] at h1; exact_mod_cast h1
  have hP_abs : |P| + (Q : ℤ) ≤ (C : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : P.natAbs + Q ≤ C)
  have h2_9 : (2 : ℤ) ^ (9 * p) ≤ 3 * (C : ℤ) := by
    have hsplit : (2 : ℤ) ^ (11 * p) = (2 : ℤ) ^ (2 * p) * (2 : ℤ) ^ (9 * p) := by
      rw [← pow_add]; congr 1; omega
    have hup : 3 * (3 : ℤ) ^ p * (|P| + (Q : ℤ)) ≤ (2 : ℤ) ^ (2 * p) * (3 * (C : ℤ)) := by
      have h1 : (3 : ℤ) ^ p * (|P| + (Q : ℤ)) ≤ (2 : ℤ) ^ (2 * p) * (C : ℤ) :=
        mul_le_mul h3_lt_4 hP_abs (by positivity) (by positivity)
      linarith
    have hcomb : (2 : ℤ) ^ (2 * p) * (2 : ℤ) ^ (9 * p) ≤ (2 : ℤ) ^ (2 * p) * (3 * (C : ℤ)) := by
      linarith
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have h2_9_nat : 2 ^ (9 * p) ≤ 3 * C := by exact_mod_cast h2_9
  have hlt : 3 * C < 2 ^ (9 * p) := by
    have h1 : 9 * p < 2 ^ (9 * p) := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  omega

/-- Helper: telescoping affine steps `2^{a_{L+k}} w_{k+1} = 3 w_k + d` over `k < m` implies
`2^{S_m(shiftSeq a L)} w_m = 3^m w_0 + C_m(shiftSeq a L) d`. -/
private lemma future_telescoping (a : ℕ → ℕ) (L : ℕ) (d : ℕ) (w : ℕ → ℤ)
    (hstep : ∀ k < L, (2 : ℤ) ^ a (L + k) * w (k + 1) = 3 * w k + (d : ℤ)) :
    ∀ m ≤ L, (2 : ℤ) ^ valSum (shiftSeq a L) m * w m =
      (3 : ℤ) ^ m * w 0 + (affConst (shiftSeq a L) m : ℤ) * (d : ℤ) := by
  intro m hm
  induction m with
  | zero => simp [affConst]
  | succ m ih =>
    have ihm := ih (by omega)
    have hst := hstep m (by omega)
    calc (2 : ℤ) ^ valSum (shiftSeq a L) (m + 1) * w (m + 1)
        = (2 : ℤ) ^ valSum (shiftSeq a L) m * ((2 : ℤ) ^ a (L + m) * w (m + 1)) := by
          rw [valSum_succ, pow_add]; simp [shiftSeq]; ring
      _ = (2 : ℤ) ^ valSum (shiftSeq a L) m * (3 * w m + (d : ℤ)) := by rw [hst]
      _ = 3 * ((2 : ℤ) ^ valSum (shiftSeq a L) m * w m) + (2 : ℤ) ^ valSum (shiftSeq a L) m * (d : ℤ) := by
          ring
      _ = 3 * ((3 : ℤ) ^ m * w 0 + (affConst (shiftSeq a L) m : ℤ) * (d : ℤ)) +
          (2 : ℤ) ^ valSum (shiftSeq a L) m * (d : ℤ) := by rw [ihm]
      _ = (3 : ℤ) ^ (m + 1) * w 0 + (affConst (shiftSeq a L) (m + 1) : ℤ) * (d : ℤ) := by
          simp only [affConst, pow_succ']; push_cast; ring

/-- **Exponential Decay of `H_L / √M_L` on the Irrational `spikeWord`** (Moonshot #11, Theorem 2):
For EVERY `L ≥ 1`, `H_L(spikeWord)^2 / M_L(spikeWord) ≤ 4 * (3 / 4)^L`, disproving the
unrestricted `√M_L` dichotomy even under bounded average valuation (`S_n ≤ 16 n`). -/
theorem spikeWord_normalized_decay {L : ℕ} (hL : 1 ≤ L) :
    ((reconHeight spikeWord L : ℝ) ^ 2) / (reconMod spikeWord L : ℝ) ≤ 4 * (3 / 4 : ℝ) ^ L := by
  have hM_pos : (0 : ℝ) < (reconMod spikeWord L : ℝ) := by
    unfold reconMod; positivity
  rw [div_le_iff₀ hM_pos, div_pow]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ L := by positivity
  rw [show 4 * ((3 : ℝ) ^ L / (4 : ℝ) ^ L) * (reconMod spikeWord L : ℝ) =
      (4 * (3 : ℝ) ^ L * (reconMod spikeWord L : ℝ)) / (4 : ℝ) ^ L by ring, le_div_iff₀ h4pos]
  -- Sufficient integer inequality: (reconHeight spikeWord L)^2 * 4^L ≤ 4 * 3^L * reconMod spikeWord L
  suffices hnat : reconHeight spikeWord L ^ 2 * 4 ^ L ≤ 4 * 3 ^ L * reconMod spikeWord L by
    have hR : ((reconHeight spikeWord L : ℝ) ^ 2) * (4 : ℝ) ^ L ≤
        4 * (3 : ℝ) ^ L * (reconMod spikeWord L : ℝ) := by exact_mod_cast hnat
    linarith
  -- At most one spike lies in [L, 2L)
  by_cases hhas : ∃ t < L, isPowFour (L + t) = true
  · rcases hhas with ⟨t, htL, hspike_t⟩
    -- Any other index k < L with k ≠ t is NOT a power of 4
    have hother : ∀ k < L, k ≠ t → isPowFour (L + k) = false := by
      intro k hkL hne
      by_contra hnot
      have hk_true : isPowFour (L + k) = true := by
        cases hval : isPowFour (L + k)
        · exact absurd hval hnot
        · rfl
      have h1 := of_decide_eq_true hspike_t
      have h2 := of_decide_eq_true hk_true
      set r₁ := Nat.log 4 (L + t)
      set r₂ := Nat.log 4 (L + k)
      have hr_ne : r₁ ≠ r₂ := by
        intro heq; rw [heq] at h1; omega
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hmul : 4 * 4 ^ r₁ ≤ 4 ^ r₂ := by
          calc 4 * 4 ^ r₁ = 4 ^ (r₁ + 1) := by rw [pow_succ']
            _ ≤ 4 ^ r₂ := Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hmul : 4 * 4 ^ r₂ ≤ 4 ^ r₁ := by
          calc 4 * 4 ^ r₂ = 4 ^ (r₂ + 1) := by rw [pow_succ']
            _ ≤ 4 ^ r₁ := Nat.pow_le_pow_right (by decide) hgt
        omega
    -- Construct explicit compatible vector (u, d) with 3^L ∣ u, 3^L ∣ d, and height ≤ 36^L
    set d : ℕ := 3 ^ (L + t + 1) * 4 ^ (L - 1 - t)
    set u : ℤ := (3 : ℤ) ^ L * ((3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) - (4 : ℤ) ^ L)
    let w : ℕ → ℤ := fun k =>
      if k ≤ t then
        (3 : ℤ) ^ L * ((3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) - (3 : ℤ) ^ k * (4 : ℤ) ^ (L - k))
      else
        let r := k - (t + 1)
        ((4 : ℤ) ^ r - (3 : ℤ) ^ r) * (3 : ℤ) ^ (L + t + 1) * (4 : ℤ) ^ (L - 1 - t - r)
    have hw0 : w 0 = u := by simp [w, u]
    have hw_step : ∀ k < L, (2 : ℤ) ^ spikeWord (L + k) * w (k + 1) = 3 * w k + (d : ℤ) := by
      intro k hkL
      by_cases hkt : k < t
      · have hnot : isPowFour (L + k) = false := hother k hkL (by omega)
        have hsp : spikeWord (L + k) = 2 := by simp [spikeWord, hnot]
        have hk_le : k ≤ t := by omega
        have hk1_le : k + 1 ≤ t := by omega
        rw [hsp]
        simp only [w, hk_le, hk1_le, ↓reduceIte]
        have hpow4 : (4 : ℤ) ^ (L - k) = 4 * (4 : ℤ) ^ (L - (k + 1)) := by
          have : L - k = 1 + (L - (k + 1)) := by omega
          rw [this, pow_add, pow_one]
        have hd_cast : (d : ℤ) = (3 : ℤ) ^ L * (3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) := by
          simp only [d]; push_cast; rw [pow_add]; ring
        rw [hpow4, hd_cast, pow_succ']
        ring
      · by_cases hkeq : k = t
        · subst hkeq
          have hle1 : k ≤ k := le_refl k
          have hnot1 : ¬ (k + 1 ≤ k) := by omega
          simp only [w, hle1, hnot1, ↓reduceIte, Nat.sub_self, pow_zero, sub_self, zero_mul, mul_zero]
          have hpow4 : (4 : ℤ) ^ (L - k) = 4 * (4 : ℤ) ^ (L - 1 - k) := by
            have : L - k = 1 + (L - 1 - k) := by omega
            rw [this, pow_add, pow_one]
          have hd_cast : (d : ℤ) = (3 : ℤ) ^ L * (3 : ℤ) ^ (k + 1) * (4 : ℤ) ^ (L - 1 - k) := by
            simp only [d]; push_cast; rw [pow_add]; ring
          rw [hpow4, hd_cast, pow_succ']
          ring
        · have hgt : t < k := by omega
          have hnot : isPowFour (L + k) = false := hother k hkL (by omega)
          have hsp : spikeWord (L + k) = 2 := by simp [spikeWord, hnot]
          have hnk : ¬ (k ≤ t) := by omega
          have hnk1 : ¬ (k + 1 ≤ t) := by omega
          rw [hsp]
          simp only [w, hnk, hnk1, ↓reduceIte]
          set r := k - (t + 1)
          have hr1 : k + 1 - (t + 1) = r + 1 := by omega
          rw [hr1]
          have hpow4 : (4 : ℤ) ^ (L - 1 - t - r) = 4 * (4 : ℤ) ^ (L - 1 - t - (r + 1)) := by
            have : L - 1 - t - r = 1 + (L - 1 - t - (r + 1)) := by omega
            rw [this, pow_add, pow_one]
          have hd_eq : (d : ℤ) = (3 : ℤ) ^ (L + t + 1) * (4 : ℤ) ^ r * (4 : ℤ) ^ (L - 1 - t - r) := by
            have hadd : r + (L - 1 - t - r) = L - 1 - t := by omega
            simp only [d]; push_cast
            rw [mul_assoc, ← pow_add, hadd]
          rw [hd_eq, hpow4]
          have h4r : (4 : ℤ) ^ (r + 1) = 4 * (4 : ℤ) ^ r := by rw [pow_succ']
          have h3r : (3 : ℤ) ^ (r + 1) = 3 * (3 : ℤ) ^ r := by rw [pow_succ']
          rw [h4r, h3r]
          ring
    have hmc : MiddleCompatible spikeWord L u d := by
      rw [middleCompatible_iff_congs]
      refine ⟨by positivity, ?_, ?_⟩
      · -- 3^L divides both u and d
        have hd3 : (3 : ℤ) ^ L ∣ (d : ℤ) := by
          refine ⟨(3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t), ?_⟩
          simp only [d]; push_cast; rw [pow_add]; ring
        have hu3 : (3 : ℤ) ^ L ∣ u := dvd_mul_right _ _
        exact dvd_sub (dvd_mul_of_dvd_right hu3 _) (dvd_mul_of_dvd_right hd3 _)
      · rw [futureSum_eq_shift]
        have htel := future_telescoping spikeWord L d w hw_step L (le_refl L)
        rw [hw0] at htel
        exact ⟨w L, htel.symm⟩
    -- Height bound: max |u| d ≤ 36^L
    have hd_le : d ≤ 36 ^ L := by
      have h36 : 36 ^ L = 3 ^ (2 * L) * 4 ^ L := by
        have : (36 : ℕ) = 3 ^ 2 * 4 := by norm_num
        rw [this, mul_pow, ← pow_mul]
      rw [h36]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hu_le : u.natAbs ≤ 36 ^ L := by
      have h1 : |u| ≤ (36 : ℤ) ^ L := by
        have h36 : (36 : ℤ) ^ L = (3 : ℤ) ^ L * ((3 : ℤ) ^ L * (4 : ℤ) ^ L) := by
          rw [show (36 : ℤ) = 3 * (3 * 4) by norm_num, mul_pow, mul_pow]
        rw [h36]
        have h3t : (3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) ≤ (3 : ℤ) ^ L * (4 : ℤ) ^ L := by
          exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
            (Nat.pow_le_pow_right (by decide) (by omega))
        have h4L : (4 : ℤ) ^ L ≤ (3 : ℤ) ^ L * (4 : ℤ) ^ L := by
          have : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
          have h1' : (1 : ℤ) ≤ (3 : ℤ) ^ L := by exact_mod_cast this
          nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 4) L]
        have h3t_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) := by positivity
        have h4L_nn : (0 : ℤ) ≤ (4 : ℤ) ^ L := by positivity
        have hdiff : |(3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) - (4 : ℤ) ^ L| ≤
            (3 : ℤ) ^ L * (4 : ℤ) ^ L := by
          rw [abs_le]
          constructor <;> linarith
        have habs_3L : |(3 : ℤ) ^ L| = (3 : ℤ) ^ L := abs_of_nonneg (by positivity)
        calc |u| = (3 : ℤ) ^ L * |(3 : ℤ) ^ (t + 1) * (4 : ℤ) ^ (L - 1 - t) - (4 : ℤ) ^ L| := by
              simp only [u]; rw [abs_mul, habs_3L]
          _ ≤ (3 : ℤ) ^ L * ((3 : ℤ) ^ L * (4 : ℤ) ^ L) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
      rw [Int.abs_eq_natAbs] at h1
      exact_mod_cast h1
    have hH_le : reconHeight spikeWord L ≤ 36 ^ L :=
      le_trans (reconHeight_le spikeWord L hmc) (max_le hu_le hd_le)
    -- Lower bound on B_L: spike at t gives 10*(L+t) ≥ 10*L, other L-1 positions give 2*(L-1)
    have hB_ge : 12 * L - 2 ≤ futureSum spikeWord L := by
      rw [futureSum_eq_shift]
      unfold valSum shiftSeq
      have ht_mem : t ∈ Finset.range L := Finset.mem_range.mpr htL
      rw [← Finset.add_sum_erase _ _ ht_mem]
      have hsp_t : spikeWord (L + t) = 10 * (L + t) := by simp [spikeWord, hspike_t]
      have hrest : 2 * (L - 1) ≤ ∑ j ∈ (Finset.range L).erase t, spikeWord (L + j) := by
        calc 2 * (L - 1) = ∑ _j ∈ (Finset.range L).erase t, 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem ht_mem, Finset.card_range, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ (Finset.range L).erase t, spikeWord (L + j) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjL : j < L := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
              have hjne : j ≠ t := Finset.ne_of_mem_erase hj
              simp [spikeWord, hother j hjL hjne]
      omega
    -- Compare (36^L)^2 * 4^L = 5184^L vs 4 * 3^L * (3^L * 2^{12L-2}) = 36864^L
    have hM_ge : 3 ^ L * 2 ^ (12 * L - 2) ≤ reconMod spikeWord L :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hB_ge)
    have h5184 : (36 ^ L) ^ 2 * 4 ^ L = 5184 ^ L := by
      rw [← pow_mul, mul_comm L 2, pow_mul, ← mul_pow]; norm_num
    have h36864 : 4 * 3 ^ L * (3 ^ L * 2 ^ (12 * L - 2)) = 36864 ^ L := by
      have h2pow : 4 * 2 ^ (12 * L - 2) = 2 ^ (12 * L) := by
        have : 12 * L = 2 + (12 * L - 2) := by omega
        conv_rhs => rw [this, pow_add]; norm_num
      calc 4 * 3 ^ L * (3 ^ L * 2 ^ (12 * L - 2))
          = 3 ^ L * 3 ^ L * (4 * 2 ^ (12 * L - 2)) := by ring
        _ = (3 ^ 2) ^ L * (2 ^ 12) ^ L := by
            rw [h2pow, ← pow_mul, ← pow_mul, two_mul, pow_add]
        _ = 36864 ^ L := by rw [← mul_pow]; norm_num
    calc reconHeight spikeWord L ^ 2 * 4 ^ L
        ≤ (36 ^ L) ^ 2 * 4 ^ L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH_le 2)
      _ = 5184 ^ L := h5184
      _ ≤ 36864 ^ L := Nat.pow_le_pow_left (by decide) L
      _ = 4 * 3 ^ L * (3 ^ L * 2 ^ (12 * L - 2)) := h36864.symm
      _ ≤ 4 * 3 ^ L * reconMod spikeWord L := Nat.mul_le_mul_left _ hM_ge
  · -- Case 1: No spike in [L, 2L) -> all future valuations are 2!
    push Not at hhas
    have hall2 : ∀ k < L, spikeWord (L + k) = 2 := by
      intro k hkL
      have hfalse : isPowFour (L + k) = false := by
        cases hval : isPowFour (L + k)
        · rfl
        · exact absurd hval (hhas k hkL)
      simp [spikeWord, hfalse]
    have hmc : MiddleCompatible spikeWord L ((3 : ℤ) ^ L) (3 ^ L) := by
      rw [middleCompatible_iff_congs]
      refine ⟨by positivity, ?_, ?_⟩
      · refine ⟨(2 : ℤ) ^ valSum spikeWord L - (affConst spikeWord L : ℤ), ?_⟩
        push_cast; ring
      · rw [futureSum_eq_shift]
        have htel := future_telescoping spikeWord L (3 ^ L) (fun _ => (3 : ℤ) ^ L) (fun k hkL => by
          rw [hall2 k hkL]; push_cast; ring) L (le_refl L)
        exact ⟨(3 : ℤ) ^ L, htel.symm⟩
    have hH_le : reconHeight spikeWord L ≤ 3 ^ L := by
      have := reconHeight_le spikeWord L hmc
      have hnat : ((3 : ℤ) ^ L).natAbs = 3 ^ L := by exact_mod_cast Int.natAbs_pow 3 L
      simpa [hnat] using this
    have hB_eq : futureSum spikeWord L = 2 * L := by
      rw [futureSum_eq_shift]
      unfold valSum shiftSeq
      calc ∑ j ∈ Finset.range L, spikeWord (L + j)
          = ∑ _j ∈ Finset.range L, 2 := Finset.sum_congr rfl (fun j hj => hall2 j (Finset.mem_range.mp hj))
        _ = 2 * L := by simp [mul_comm]
    have hM_eq : reconMod spikeWord L = 3 ^ L * 4 ^ L := by
      unfold reconMod
      rw [hB_eq, show 2 ^ (2 * L) = 4 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
    calc reconHeight spikeWord L ^ 2 * 4 ^ L
        ≤ (3 ^ L) ^ 2 * 4 ^ L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH_le 2)
      _ = 3 ^ L * (3 ^ L * 4 ^ L) := by ring
      _ ≤ 4 * 3 ^ L * (3 ^ L * 4 ^ L) := by nlinarith [Nat.one_le_pow L 3 (by decide), Nat.one_le_pow L 4 (by decide)]
      _ = 4 * 3 ^ L * reconMod spikeWord L := by rw [hM_eq]

end SparseSpikeCounterexample

/-! ## Section 5: Pillar 1D — All-Rotation Local Cycle Reconstruction & Frozen-Cycle Bridge -/

section AllRotationCycleReconstruction

/-- Local CRT modulus `M_i = 3^p * 2^{∑_{r < q} w(i + p + r)}` at rotation `i`. -/
def localCRTMod (w : ℕ → ℕ) (p q i : ℕ) : ℕ :=
  3 ^ p * 2 ^ valSum (shiftSeq w (i + p)) q

private lemma exists_localCRTResidue (w : ℕ → ℕ) (p q i : ℕ) :
    ∃ R : ℕ, R < localCRTMod w p q i ∧
      ∀ u : ℤ, ∀ d : ℕ,
        (((3 : ℤ) ^ p ∣ ((2 : ℤ) ^ valSum (shiftSeq w i) p * u - (affConst (shiftSeq w i) p : ℤ) * (d : ℤ))) ∧
         ((2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
            ((3 : ℤ) ^ q * u + (affConst (shiftSeq w (i + p)) q : ℤ) * (d : ℤ)))) ↔
        (((localCRTMod w p q i : ℕ) : ℤ) ∣ u - (R : ℤ) * (d : ℤ)) := by
  have hcop : Nat.Coprime (3 ^ p) (2 ^ valSum (shiftSeq w (i + p)) q) :=
    (show Nat.Coprime 3 2 by decide).pow _ _
  obtain ⟨R, hRlt, hiff⟩ := crt_equiv_single_mod
    (Nat.one_le_pow p 3 (by decide))
    (Nat.one_le_pow _ 2 (by decide))
    hcop
    ((2 : ℤ) ^ valSum (shiftSeq w i) p) ((3 : ℤ) ^ q)
    (affConst (shiftSeq w i) p : ℤ) (-(affConst (shiftSeq w (i + p)) q : ℤ))
    (isCoprime_two_pow_three_pow _ _)
    (isCoprime_three_pow_two_pow _ _)
  refine ⟨R, hRlt, fun u d => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact (hiff u d).mp ⟨h1, by simpa [sub_neg_eq_add] using h2⟩
  · intro hm
    obtain ⟨h1, h2⟩ := (hiff u d).mpr hm
    exact ⟨h1, by simpa [sub_neg_eq_add] using h2⟩

/-- Unique local CRT residue `R_i ∈ [0, M_i)` at rotation `i` with `p` past and `q` future steps. -/
noncomputable def localCRTResidue (w : ℕ → ℕ) (p q i : ℕ) : ℕ :=
  Classical.choose (exists_localCRTResidue w p q i)

lemma localCRTResidue_lt (w : ℕ → ℕ) (p q i : ℕ) :
    localCRTResidue w p q i < localCRTMod w p q i :=
  (Classical.choose_spec (exists_localCRTResidue w p q i)).1

lemma localCRTResidue_iff (w : ℕ → ℕ) (p q i : ℕ) (u : ℤ) (d : ℕ) :
    (((3 : ℤ) ^ p ∣ ((2 : ℤ) ^ valSum (shiftSeq w i) p * u - (affConst (shiftSeq w i) p : ℤ) * (d : ℤ))) ∧
     ((2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
        ((3 : ℤ) ^ q * u + (affConst (shiftSeq w (i + p)) q : ℤ) * (d : ℤ)))) ↔
    (((localCRTMod w p q i : ℕ) : ℤ) ∣ u - (localCRTResidue w p q i : ℤ) * (d : ℤ)) :=
  (Classical.choose_spec (exists_localCRTResidue w p q i)).2 u d

lemma localCRTResidue_congs (w : ℕ → ℕ) (p q i : ℕ) :
    ((3 : ℤ) ^ p ∣ ((2 : ℤ) ^ valSum (shiftSeq w i) p * (localCRTResidue w p q i : ℤ) -
        (affConst (shiftSeq w i) p : ℤ))) ∧
    ((2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
      ((3 : ℤ) ^ q * (localCRTResidue w p q i : ℤ) + (affConst (shiftSeq w (i + p)) q : ℤ))) := by
  have h := (localCRTResidue_iff w p q i (localCRTResidue w p q i : ℤ) 1).mpr (by simp)
  simpa using h

lemma localCRTResidue_eq_of_lt {w : ℕ → ℕ} {p q i x : ℕ}
    (hxlt : x < localCRTMod w p q i)
    (h1 : (3 : ℤ) ^ p ∣ ((2 : ℤ) ^ valSum (shiftSeq w i) p * (x : ℤ) - (affConst (shiftSeq w i) p : ℤ)))
    (h2 : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
      ((3 : ℤ) ^ q * (x : ℤ) + (affConst (shiftSeq w (i + p)) q : ℤ))) :
    localCRTResidue w p q i = x := by
  have hdvd : ((localCRTMod w p q i : ℕ) : ℤ) ∣ ((x : ℤ) - (localCRTResidue w p q i : ℤ)) := by
    have h := (localCRTResidue_iff w p q i (x : ℤ) 1).mp ⟨by simpa using h1, by simpa using h2⟩
    simpa using h
  have hRlt := localCRTResidue_lt w p q i
  by_contra hne
  have hge : ((localCRTMod w p q i : ℕ) : ℤ) ≤ |(x : ℤ) - (localCRTResidue w p q i : ℤ)| :=
    int_le_abs_of_dvd (Nat.cast_nonneg _) (by omega) hdvd
  have hlt : |(x : ℤ) - (localCRTResidue w p q i : ℤ)| < ((localCRTMod w p q i : ℕ) : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  linarith

/-- **Sliding-Window Determinant Divisibility** (Moonshot #11, Eq. 8):
For ANY valuation sequence `w`, `p ≥ 1`, `q ≥ 1`, and ANY rotation `i`,
`M_i ∣ 3 * R_i + 1 - 2^{w(i + p)} * R_{i + 1}`. -/
theorem sliding_det_dvd (w : ℕ → ℕ) {p q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    ((localCRTMod w p q i : ℕ) : ℤ) ∣
      (3 * (localCRTResidue w p q i : ℤ) + 1 -
        (2 : ℤ) ^ w (i + p) * (localCRTResidue w p q (i + 1) : ℤ)) := by
  set R := (localCRTResidue w p q i : ℤ)
  set R' := (localCRTResidue w p q (i + 1) : ℤ)
  set Δ : ℤ := 3 * R + 1 - (2 : ℤ) ^ w (i + p) * R'
  obtain ⟨h3R, h2R⟩ := localCRTResidue_congs w p q i
  obtain ⟨h3R', h2R'⟩ := localCRTResidue_congs w p q (i + 1)
  -- Part 1: 3^p ∣ Δ
  have h3_dvd : (3 : ℤ) ^ p ∣ Δ := by
    have hmul : (3 : ℤ) ^ p ∣ (2 : ℤ) ^ valSum (shiftSeq w i) p * Δ := by
      -- Compare C_{p+1}(i) in two ways:
      -- 3 * C_p(i) + 2^{S_p(i)} = C_{p+1}(i) = 3^p + 2^{w(i)} * C_p(i + 1)
      have hC_eq : 3 * (affConst (shiftSeq w i) p : ℤ) + (2 : ℤ) ^ valSum (shiftSeq w i) p =
          (3 : ℤ) ^ p + (2 : ℤ) ^ w i * (affConst (shiftSeq w (i + 1)) p : ℤ) := by
        have h1 : affConst (shiftSeq w i) (p + 1) =
            3 * affConst (shiftSeq w i) p + 2 ^ valSum (shiftSeq w i) p := rfl
        have h2 := affConst_succ_shift (shiftSeq w i) p
        have hsh : shiftSeq (shiftSeq w i) 1 = shiftSeq w (i + 1) := by
          funext j; simp [shiftSeq, Nat.add_assoc]
        rw [hsh] at h2
        have hnat : 3 * affConst (shiftSeq w i) p + 2 ^ valSum (shiftSeq w i) p =
            3 ^ p + 2 ^ w i * affConst (shiftSeq w (i + 1)) p := by
          have hw0 : shiftSeq w i 0 = w i := by simp [shiftSeq]
          rw [hw0] at h2
          omega
        exact_mod_cast hnat
      have hS_eq : valSum (shiftSeq w i) p + w (i + p) = w i + valSum (shiftSeq w (i + 1)) p := by
        have h1 : valSum (shiftSeq w i) (p + 1) = valSum (shiftSeq w i) p + w (i + p) := by
          rw [valSum_succ]; rfl
        have h2 : valSum (shiftSeq w i) (1 + p) = w i + valSum (shiftSeq w (i + 1)) p := by
          rw [valSum_add]
          have hsh : shiftSeq (shiftSeq w i) 1 = shiftSeq w (i + 1) := by
            funext j; simp [shiftSeq, Nat.add_assoc]
          rw [hsh]; simp [valSum, shiftSeq]
        rw [show p + 1 = 1 + p by omega] at h1; omega
      have hpow2 : (2 : ℤ) ^ valSum (shiftSeq w i) p * (2 : ℤ) ^ w (i + p) =
          (2 : ℤ) ^ w i * (2 : ℤ) ^ valSum (shiftSeq w (i + 1)) p := by
        rw [← pow_add, ← pow_add, hS_eq]
      have hdecomp : (2 : ℤ) ^ valSum (shiftSeq w i) p * Δ =
          3 * ((2 : ℤ) ^ valSum (shiftSeq w i) p * R - (affConst (shiftSeq w i) p : ℤ)) -
          (2 : ℤ) ^ w i * ((2 : ℤ) ^ valSum (shiftSeq w (i + 1)) p * R' - (affConst (shiftSeq w (i + 1)) p : ℤ)) +
          (3 : ℤ) ^ p := by
        have hcalc : (2 : ℤ) ^ valSum (shiftSeq w i) p * Δ =
            3 * ((2 : ℤ) ^ valSum (shiftSeq w i) p * R) + (2 : ℤ) ^ valSum (shiftSeq w i) p -
            ((2 : ℤ) ^ valSum (shiftSeq w i) p * (2 : ℤ) ^ w (i + p)) * R' := by
          simp only [Δ]; ring
        rw [hcalc, hpow2]
        linarith
      rw [hdecomp]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h3R _) (dvd_mul_of_dvd_right h3R' _)) (dvd_refl _)
    exact coprime_dvd_of_dvd_mul_left (isCoprime_three_pow_two_pow _ _) hmul
  -- Part 2: 2^{S_fut(i)} ∣ Δ
  have h2_dvd : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣ Δ := by
    have hmul : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣ (3 : ℤ) ^ q * Δ := by
      -- Write q = (q - 1) + 1 = 1 + (q - 1)
      have hq_eq : q = (q - 1) + 1 := by omega
      have hsh_fut : shiftSeq (shiftSeq w (i + p)) 1 = shiftSeq w (i + 1 + p) := by
        funext j; simp only [shiftSeq]; congr 1; omega
      have hS_fut : valSum (shiftSeq w (i + p)) q =
          w (i + p) + valSum (shiftSeq w (i + 1 + p)) (q - 1) := by
        have h1 : valSum (shiftSeq w (i + p)) (1 + (q - 1)) =
            w (i + p) + valSum (shiftSeq w (i + 1 + p)) (q - 1) := by
          rw [valSum_add, hsh_fut]; simp [valSum, shiftSeq]
        rwa [show 1 + (q - 1) = q by omega] at h1
      have hC_fut : (affConst (shiftSeq w (i + p)) q : ℤ) =
          (3 : ℤ) ^ (q - 1) + (2 : ℤ) ^ w (i + p) * (affConst (shiftSeq w (i + 1 + p)) (q - 1) : ℤ) := by
        have h1 := affConst_succ_shift (shiftSeq w (i + p)) (q - 1)
        rw [show (q - 1) + 1 = q by omega, hsh_fut] at h1
        have hw0 : shiftSeq w (i + p) 0 = w (i + p) := by simp [shiftSeq]
        rw [hw0] at h1
        exact_mod_cast h1
      have hC_fut' : (affConst (shiftSeq w (i + 1 + p)) q : ℤ) =
          3 * (affConst (shiftSeq w (i + 1 + p)) (q - 1) : ℤ) +
          (2 : ℤ) ^ valSum (shiftSeq w (i + 1 + p)) (q - 1) := by
        have h1 : affConst (shiftSeq w (i + 1 + p)) ((q - 1) + 1) =
            3 * affConst (shiftSeq w (i + 1 + p)) (q - 1) +
            2 ^ valSum (shiftSeq w (i + 1 + p)) (q - 1) := rfl
        rw [show (q - 1) + 1 = q by omega] at h1
        exact_mod_cast h1
      have h3q : (3 : ℤ) ^ q = 3 * (3 : ℤ) ^ (q - 1) := by
        conv_lhs => rw [hq_eq, pow_succ']
      -- 2^{S_{q-1}(i+1+p)} divides 3^q R' + C_q(i+1+p)
      have h2R'_sub : (2 : ℤ) ^ valSum (shiftSeq w (i + 1 + p)) (q - 1) ∣
          ((3 : ℤ) ^ q * R' + (affConst (shiftSeq w (i + 1 + p)) q : ℤ)) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (valSum_mono _ (by omega : q - 1 ≤ q))) h2R'
      have h2R'_mul : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
          (2 : ℤ) ^ w (i + p) * ((3 : ℤ) ^ q * R' + (affConst (shiftSeq w (i + 1 + p)) q : ℤ)) := by
        rw [hS_fut, pow_add]
        exact mul_dvd_mul_left _ h2R'_sub
      have hdecomp : (3 : ℤ) ^ q * Δ =
          3 * ((3 : ℤ) ^ q * R + (affConst (shiftSeq w (i + p)) q : ℤ)) -
          (2 : ℤ) ^ w (i + p) * ((3 : ℤ) ^ q * R' + (affConst (shiftSeq w (i + 1 + p)) q : ℤ)) +
          (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q := by
        have hpowS : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q =
            (2 : ℤ) ^ w (i + p) * (2 : ℤ) ^ valSum (shiftSeq w (i + 1 + p)) (q - 1) := by
          rw [hS_fut, pow_add]
        simp only [Δ]
        rw [hC_fut, hC_fut', hpowS, h3q]
        ring
      rw [hdecomp]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h2R _) h2R'_mul) (dvd_refl _)
    exact coprime_dvd_of_dvd_mul_left (isCoprime_two_pow_three_pow _ _) hmul
  have hcop : IsCoprime ((3 : ℤ) ^ p) ((2 : ℤ) ^ valSum (shiftSeq w (i + p)) q) :=
    isCoprime_three_pow_two_pow _ _
  unfold localCRTMod
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact coprime_mul_dvd hcop h3_dvd h2_dvd

/-- **Theorem 5 (Moonshot #11) — All-Rotation Local Cycle Reconstruction:**
For any `K`-periodic valuation word `w` (`K ≥ 1`, `∀ i, 1 ≤ w i`), window `(p, q)` (`p, q ≥ 1`),
and state bound `X ≥ 1` with `3 * X + 1 < 3 ^ p * 2 ^ (q - 1)`:
`w` is realized by a positive odd `K`-periodic Collatz cycle with all states `≤ X`
**if and only if** every rotation's local CRT residue satisfies `1 ≤ R_i ≤ X`. -/
theorem all_rotation_local_cycle_reconstruction (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ w i)
    {K p q X : ℕ} (hK : 1 ≤ K) (hper : ∀ i, w (i + K) = w i)
    (_hp : 1 ≤ p) (hq : 1 ≤ q) (_hX : 1 ≤ X)
    (hwin : 3 * X + 1 < 3 ^ p * 2 ^ (q - 1)) :
    (∃ x : ℕ → ℕ, (∀ i, x (i + K) = x i) ∧
      (∀ i, 1 ≤ x i ∧ x i ≤ X ∧ x i % 2 = 1) ∧
      (∀ i, 2 ^ w i * x (i + 1) = 3 * x i + 1)) ↔
    (∀ i < K, 1 ≤ localCRTResidue w p q i ∧ localCRTResidue w p q i ≤ X) := by
  -- Helper: periodicity of localCRTMod and localCRTResidue
  have hshift_per : ∀ i, shiftSeq w (i + K) = shiftSeq w i := by
    intro i; funext j; simp only [shiftSeq]; rw [show i + K + j = i + j + K by omega, hper]
  have hR_per : ∀ i, localCRTResidue w p q (i + K) = localCRTResidue w p q i := by
    intro i
    have hM_eq : localCRTMod w p q (i + K) = localCRTMod w p q i := by
      unfold localCRTMod
      have : shiftSeq w (i + K + p) = shiftSeq w (i + p) := by
        rw [show i + K + p = (i + p) + K by omega]; exact hshift_per (i + p)
      rw [this]
    have hcongs := localCRTResidue_congs w p q (i + K)
    rw [hshift_per i, show i + K + p = (i + p) + K by omega, hshift_per (i + p)] at hcongs
    have hlt := localCRTResidue_lt w p q (i + K)
    rw [hM_eq] at hlt
    exact (localCRTResidue_eq_of_lt hlt hcongs.1 hcongs.2).symm
  -- Helper: M_i > 3 * X + 1 for every i
  have hM_gt : ∀ i, 3 * X + 1 < localCRTMod w p q i := by
    intro i
    unfold localCRTMod
    have hS_ge : q - 1 ≤ valSum (shiftSeq w (i + p)) q :=
      le_trans (by omega : q - 1 ≤ q) (le_valSum _ (fun j => hw _) q)
    calc 3 * X + 1 < 3 ^ p * 2 ^ (q - 1) := hwin
      _ ≤ 3 ^ p * 2 ^ valSum (shiftSeq w (i + p)) q :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS_ge)
  constructor
  · rintro ⟨x, hx_per, hx_bd, hx_step⟩ i _
    -- Telescoping along x gives both CRT congruences at rotation i for u = x (i + p)
    have htel : ∀ (s m : ℕ), (2 : ℤ) ^ valSum (shiftSeq w s) m * (x (s + m) : ℤ) =
        (3 : ℤ) ^ m * (x s : ℤ) + (affConst (shiftSeq w s) m : ℤ) := by
      intro s m
      induction m with
      | zero => simp [affConst]
      | succ m ih =>
        have hst : (2 : ℤ) ^ w (s + m) * (x (s + m + 1) : ℤ) = 3 * (x (s + m) : ℤ) + 1 := by
          exact_mod_cast hx_step (s + m)
        calc (2 : ℤ) ^ valSum (shiftSeq w s) (m + 1) * (x (s + (m + 1)) : ℤ)
            = (2 : ℤ) ^ valSum (shiftSeq w s) m * ((2 : ℤ) ^ w (s + m) * (x (s + m + 1) : ℤ)) := by
              rw [valSum_succ, pow_add, show s + (m + 1) = s + m + 1 by omega]; simp [shiftSeq]; ring
          _ = (2 : ℤ) ^ valSum (shiftSeq w s) m * (3 * (x (s + m) : ℤ) + 1) := by rw [hst]
          _ = 3 * ((2 : ℤ) ^ valSum (shiftSeq w s) m * (x (s + m) : ℤ)) +
              (2 : ℤ) ^ valSum (shiftSeq w s) m := by ring
          _ = 3 * ((3 : ℤ) ^ m * (x s : ℤ) + (affConst (shiftSeq w s) m : ℤ)) +
              (2 : ℤ) ^ valSum (shiftSeq w s) m := by rw [ih]
          _ = (3 : ℤ) ^ (m + 1) * (x s : ℤ) + (affConst (shiftSeq w s) (m + 1) : ℤ) := by
              simp only [affConst, pow_succ']; push_cast; ring
    have h1 : (3 : ℤ) ^ p ∣ ((2 : ℤ) ^ valSum (shiftSeq w i) p * (x (i + p) : ℤ) -
        (affConst (shiftSeq w i) p : ℤ)) := ⟨(x i : ℤ), by linarith [htel i p]⟩
    have h2 : (2 : ℤ) ^ valSum (shiftSeq w (i + p)) q ∣
        ((3 : ℤ) ^ q * (x (i + p) : ℤ) + (affConst (shiftSeq w (i + p)) q : ℤ)) :=
      ⟨(x (i + p + q) : ℤ), by linarith [htel (i + p) q]⟩
    have hxlt : x (i + p) < localCRTMod w p q i := by
      have := (hx_bd (i + p)).2.1; have := hM_gt i; omega
    have hReq : localCRTResidue w p q i = x (i + p) := localCRTResidue_eq_of_lt hxlt h1 h2
    rw [hReq]
    exact ⟨(hx_bd (i + p)).1, (hx_bd (i + p)).2.1⟩
  · intro hR_all
    -- Extend hR_all to all i : ℕ by K-periodicity
    have hR_allN : ∀ i : ℕ, 1 ≤ localCRTResidue w p q i ∧ localCRTResidue w p q i ≤ X := by
      intro i
      have hmod : ∀ n : ℕ, localCRTResidue w p q n = localCRTResidue w p q (n % K) := by
        intro n
        have hdm := Nat.div_add_mod n K
        set t := n / K
        have hstep_t : ∀ m : ℕ, localCRTResidue w p q (m * K + n % K) = localCRTResidue w p q (n % K) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Nat.succ_mul, show m * K + K + n % K = (m * K + n % K) + K by omega, hR_per, ihm]
        have heq : n = t * K + n % K := by
          have : K * t + n % K = n := hdm
          rw [Nat.mul_comm] at this; omega
        conv_lhs => rw [heq]
        exact hstep_t t
      rw [hmod i]
      exact hR_all (i % K) (Nat.mod_lt i hK)
    -- Every sliding transition is EXACT: 2^{w(i+p)} * R_{i+1} = 3 * R_i + 1
    have hR_step : ∀ i : ℕ, 2 ^ w (i + p) * localCRTResidue w p q (i + 1) =
        3 * localCRTResidue w p q i + 1 := by
      intro i
      have hdvd := @sliding_det_dvd w p q hq i
      set M := localCRTMod w p q i
      set Ri := localCRTResidue w p q i
      set Ri1 := localCRTResidue w p q (i + 1)
      have h1 : 3 * Ri + 1 < M := by
        have := (hR_allN i).2; have := hM_gt i; omega
      have h2 : 2 ^ w (i + p) * Ri1 < M := by
        have hS_ge : w (i + p) + (q - 1) ≤ valSum (shiftSeq w (i + p)) q := by
          have hq_eq : q = 1 + (q - 1) := by omega
          have hsh : valSum (shiftSeq w (i + p)) (1 + (q - 1)) =
              w (i + p) + valSum (shiftSeq (shiftSeq w (i + p)) 1) (q - 1) := by
            rw [valSum_add]; simp [valSum, shiftSeq]
          rw [← hq_eq] at hsh
          have hrest : q - 1 ≤ valSum (shiftSeq (shiftSeq w (i + p)) 1) (q - 1) :=
            le_valSum _ (fun j => hw _) (q - 1)
          omega
        calc 2 ^ w (i + p) * Ri1 ≤ 2 ^ w (i + p) * X := Nat.mul_le_mul_left _ (hR_allN (i + 1)).2
          _ < 2 ^ w (i + p) * (3 ^ p * 2 ^ (q - 1)) :=
              Nat.mul_lt_mul_of_pos_left (by omega : X < 3 ^ p * 2 ^ (q - 1)) (by positivity)
          _ = 3 ^ p * 2 ^ (w (i + p) + (q - 1)) := by rw [pow_add]; ring
          _ ≤ 3 ^ p * 2 ^ valSum (shiftSeq w (i + p)) q :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS_ge)
      have hzero : 3 * (Ri : ℤ) + 1 - (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ) = 0 := by
        by_contra hne
        have hge : (M : ℤ) ≤ |3 * (Ri : ℤ) + 1 - (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ)| :=
          int_le_abs_of_dvd (Nat.cast_nonneg M) hne hdvd
        have h1Z : 3 * (Ri : ℤ) + 1 < (M : ℤ) := by exact_mod_cast h1
        have h2Z : (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ) < (M : ℤ) := by exact_mod_cast h2
        have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ) := by positivity
        have hRnn : (0 : ℤ) ≤ (Ri : ℤ) := Nat.cast_nonneg _
        have hlt : |3 * (Ri : ℤ) + 1 - (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ)| < (M : ℤ) := by
          rw [abs_lt]; constructor <;> linarith
        linarith
      have hEqZ : (2 : ℤ) ^ w (i + p) * (Ri1 : ℤ) = 3 * (Ri : ℤ) + 1 := by linarith
      exact_mod_cast hEqZ
    -- Shift index by `p * K - p` so that `x j = R (j + p * K - p)` aligns middle state `j + p * K ≡ j (mod K)`!
    set shift := p * K - p
    have hshift_add : shift + p = p * K := by
      have : p ≤ p * K := Nat.le_mul_of_pos_right p hK
      omega
    have hw_mul : ∀ m i, w (i + m * K) = w i := by
      intro m
      induction m with
      | zero => intro i; simp
      | succ m ihm =>
        intro i
        rw [Nat.succ_mul, show i + (m * K + K) = (i + m * K) + K by omega, hper, ihm]
    have hw_shift : ∀ i, w (i + shift + p) = w i := by
      intro i
      rw [show i + shift + p = i + p * K by omega]
      exact hw_mul p i
    refine ⟨fun i => localCRTResidue w p q (i + shift), ?_, ?_, ?_⟩
    · intro i
      dsimp only
      rw [show i + K + shift = (i + shift) + K by omega, hR_per]
    · intro i
      dsimp only
      have hbd := hR_allN (i + shift)
      refine ⟨hbd.1, hbd.2, ?_⟩
      have hst := hR_step (i + shift)
      have h2dvd : 2 ∣ 3 * localCRTResidue w p q (i + shift) + 1 := by
        rw [← hst]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by have := hw (i + shift + p); omega)) _
      rcases h2dvd with ⟨t, ht⟩
      omega
    · intro i
      have hst := hR_step (i + shift)
      rw [hw_shift i] at hst
      simpa [Nat.add_assoc, show i + 1 + shift = i + shift + 1 by omega] using hst

/-- **Half-Period Unique Minimizer Corollary** (Moonshot #11, Section IV):
If a positive odd trajectory `x` realizes `w` and at scale `L` satisfies
`x (i + L) * (x (i + L) + 1) < reconMod (shiftSeq w i) L`, then `(x (i + L), 1)` is the
UNIQUE minimizing vector and `reconHeight (shiftSeq w i) L = x (i + L)`. -/
theorem half_period_unique_cycle_minimizer (w : ℕ → ℕ) (x : ℕ → ℕ)
    (hx_pos : ∀ j, 1 ≤ x j)
    (hx_step : ∀ j, 2 ^ w j * x (j + 1) = 3 * x j + 1)
    (i L : ℕ)
    (hsmall : x (i + L) * (x (i + L) + 1) < reconMod (shiftSeq w i) L) :
    reconHeight (shiftSeq w i) L = x (i + L) ∧
    ∀ u : ℤ, ∀ d : ℕ, MiddleCompatible (shiftSeq w i) L u d →
      max u.natAbs d ≤ x (i + L) → u = (x (i + L) : ℤ) ∧ d = 1 := by
  have htel : ∀ (s m : ℕ), (2 : ℤ) ^ valSum (shiftSeq w s) m * (x (s + m) : ℤ) =
      (3 : ℤ) ^ m * (x s : ℤ) + (affConst (shiftSeq w s) m : ℤ) := by
    intro s m
    induction m with
    | zero => simp [affConst]
    | succ m ih =>
      have hst : (2 : ℤ) ^ w (s + m) * (x (s + m + 1) : ℤ) = 3 * (x (s + m) : ℤ) + 1 := by
        exact_mod_cast hx_step (s + m)
      calc (2 : ℤ) ^ valSum (shiftSeq w s) (m + 1) * (x (s + (m + 1)) : ℤ)
          = (2 : ℤ) ^ valSum (shiftSeq w s) m * ((2 : ℤ) ^ w (s + m) * (x (s + m + 1) : ℤ)) := by
            rw [valSum_succ, pow_add, show s + (m + 1) = s + m + 1 by omega]; simp [shiftSeq]; ring
        _ = (2 : ℤ) ^ valSum (shiftSeq w s) m * (3 * (x (s + m) : ℤ) + 1) := by rw [hst]
        _ = 3 * ((2 : ℤ) ^ valSum (shiftSeq w s) m * (x (s + m) : ℤ)) +
            (2 : ℤ) ^ valSum (shiftSeq w s) m := by ring
        _ = 3 * ((3 : ℤ) ^ m * (x s : ℤ) + (affConst (shiftSeq w s) m : ℤ)) +
            (2 : ℤ) ^ valSum (shiftSeq w s) m := by rw [ih]
        _ = (3 : ℤ) ^ (m + 1) * (x s : ℤ) + (affConst (shiftSeq w s) (m + 1) : ℤ) := by
            simp only [affConst, pow_succ']; push_cast; ring
  have hmc_x : MiddleCompatible (shiftSeq w i) L (x (i + L) : ℤ) 1 := by
    refine ⟨by decide, (x i : ℤ), ?_, ?_⟩
    · have h := htel i L; simp only [Nat.cast_one, mul_one]; linarith
    · have h := htel i (2 * L); exact ⟨(x (i + 2 * L) : ℤ), by simp only [Nat.cast_one, mul_one]; linarith⟩
  obtain ⟨R, _, hiff⟩ := middleCompatible_iff_single_mod (shiftSeq w i) L
  have hM_x : ((reconMod (shiftSeq w i) L : ℕ) : ℤ) ∣ ((x (i + L) : ℤ) - (R : ℤ)) := by
    have := ((hiff (x (i + L) : ℤ) 1).mp hmc_x).2
    simpa using this
  have huniq : ∀ u : ℤ, ∀ d : ℕ, MiddleCompatible (shiftSeq w i) L u d →
      max u.natAbs d ≤ x (i + L) → u = (x (i + L) : ℤ) * (d : ℤ) := by
    intro u d hmc hle
    have hM_u : ((reconMod (shiftSeq w i) L : ℕ) : ℤ) ∣ (u - (R : ℤ) * (d : ℤ)) :=
      ((hiff u d).mp hmc).2
    have hM_diff : ((reconMod (shiftSeq w i) L : ℕ) : ℤ) ∣ (u - (x (i + L) : ℤ) * (d : ℤ)) := by
      have heq : u - (x (i + L) : ℤ) * (d : ℤ) =
          (u - (R : ℤ) * (d : ℤ)) - ((x (i + L) : ℤ) - (R : ℤ)) * (d : ℤ) := by ring
      rw [heq]
      exact dvd_sub hM_u (dvd_mul_of_dvd_left hM_x _)
    by_contra hne
    have hge : ((reconMod (shiftSeq w i) L : ℕ) : ℤ) ≤ |u - (x (i + L) : ℤ) * (d : ℤ)| :=
      int_le_abs_of_dvd (Nat.cast_nonneg _) (sub_ne_zero.mpr hne) hM_diff
    have hu_le : |u| ≤ (x (i + L) : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast le_trans (le_max_left _ _) hle
    have hd_le : (d : ℤ) ≤ (x (i + L) : ℤ) := by
      exact_mod_cast le_trans (le_max_right _ _) hle
    have hup : |u - (x (i + L) : ℤ) * (d : ℤ)| ≤ (x (i + L) : ℤ) * ((x (i + L) : ℤ) + 1) := by
      have habs_xd : |(x (i + L) : ℤ) * (d : ℤ)| = (x (i + L) : ℤ) * (d : ℤ) :=
        abs_of_nonneg (by positivity)
      calc |u - (x (i + L) : ℤ) * (d : ℤ)|
          ≤ |u| + |(x (i + L) : ℤ) * (d : ℤ)| := abs_sub _ _
        _ = |u| + (x (i + L) : ℤ) * (d : ℤ) := by rw [habs_xd]
        _ ≤ (x (i + L) : ℤ) + (x (i + L) : ℤ) * (x (i + L) : ℤ) := by
            nlinarith [Nat.cast_nonneg (α := ℤ) (x (i + L))]
        _ = (x (i + L) : ℤ) * ((x (i + L) : ℤ) + 1) := by ring
    have hsmallZ : (x (i + L) : ℤ) * ((x (i + L) : ℤ) + 1) < (reconMod (shiftSeq w i) L : ℤ) := by
      exact_mod_cast hsmall
    linarith
  have hH_le : reconHeight (shiftSeq w i) L ≤ x (i + L) := by
    have h := reconHeight_le (shiftSeq w i) L hmc_x
    have h1 : ((x (i + L) : ℤ)).natAbs = x (i + L) := Int.natAbs_natCast _
    rw [h1] at h
    exact le_trans h (max_le (le_refl _) (hx_pos (i + L)))
  have hH_ge : x (i + L) ≤ reconHeight (shiftSeq w i) L := by
    obtain ⟨u, d, hmc, hle⟩ := reconHeight_spec (shiftSeq w i) L
    have hu_eq := huniq u d hmc (le_trans hle hH_le)
    have hd1 : 1 ≤ d := hmc.1
    have hu_abs : u.natAbs = x (i + L) * d := by
      rw [hu_eq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    calc x (i + L) = x (i + L) * 1 := (mul_one _).symm
      _ ≤ x (i + L) * d := Nat.mul_le_mul_left _ hd1
      _ = u.natAbs := hu_abs.symm
      _ ≤ max u.natAbs d := le_max_left _ _
      _ ≤ reconHeight (shiftSeq w i) L := hle
  refine ⟨le_antisymm hH_le hH_ge, fun u d hmc hle => ?_⟩
  have hu_eq := huniq u d hmc hle
  have hd1 : 1 ≤ d := hmc.1
  have hu_abs : u.natAbs = x (i + L) * d := by
    rw [hu_eq, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hx1 : 1 ≤ x (i + L) := hx_pos (i + L)
  have hd_eq : d = 1 := by
    have hmul_le : x (i + L) * d ≤ x (i + L) := by
      rw [← hu_abs]; exact le_trans (le_max_left _ _) hle
    have : d ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hmul_le) hx1
    omega
  refine ⟨?_, hd_eq⟩
  rw [hu_eq, hd_eq]; simp

/-- **Unconditional Frozen-Cycle Minimum Bound** (Moonshot #11, Section IV):
For EVERY nontrivial primitive positive cycle `(n, L)` of frozen `Collatz.iter` with
odd period `K = oddCount L n ≥ 2`, combining Wave 31A (`primitive_cycle_shortcut_spec`)
with T13 (`two_log_power_bound_nine_of_two_le`) yields `3 * cycleMin n L ≤ K ^ 10` unconditionally. -/
theorem primitive_nontrivial_frozen_cycle_min_le_K_pow_ten {n L : ℕ}
    (h : IsPrimitiveNontrivialFrozenCycle n L) (hK2 : 2 ≤ oddCount L n) :
    3 * cycleMin n L ≤ (oddCount L n) ^ 10 := by
  have hspec := primitive_cycle_shortcut_spec h
  set x₀ := cycleMin n L
  set K := oddCount L n
  set S := evenCount L n
  set O := cycleShortcutSet n L
  have hx₀_pos : 0 < x₀ := by have := hspec.2.2.2.2.2.1; unfold verifiedFloor at this; omega
  have hlog_eq := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hO_odd_card := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hO_sub := hspec.2.2.2.2.2.2.2.2.1
  have hxmin : ∀ x ∈ O, x₀ ≤ x := by
    intro x hx
    have hmem : x ∈ frozenOrbit n L := hO_sub hx
    unfold x₀ cycleMin
    have hne : (frozenOrbit n L).Nonempty := ⟨x, hmem⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ x hmem
  have hsum_le : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (K : ℝ) / (3 * (x₀ : ℝ)) := by
    rw [hlog_eq]
    calc ∑ x ∈ O.filter (fun x => x % 2 = 1), Real.log (1 + 1 / (3 * (x : ℝ)))
        ≤ ∑ x ∈ O.filter (fun x => x % 2 = 1), 1 / (3 * (x₀ : ℝ)) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxO : x ∈ O := (Finset.mem_filter.mp hx).1
          have hx_ge : (x₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxmin x hxO
          have h1 : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (3 * (x : ℝ)) := by
            have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)))
            linarith
          have h2 : 1 / (3 * (x : ℝ)) ≤ 1 / (3 * (x₀ : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
      _ = (K : ℝ) / (3 * (x₀ : ℝ)) := by
          rw [Finset.sum_const, hO_odd_card, nsmul_eq_mul]; ring
  have hT13 := Collatz.Theory.EffectiveLinearFormsAndPade.two_log_power_bound_nine_of_two_le S K hK2
  have hpos_gap : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 :=
    (every_nontrivial_primitive_cycle_S_eq_ceil h).1
  have habs_eq : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| =
      (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := abs_of_pos hpos_gap
  rw [habs_eq] at hT13
  have hineq : (1 : ℝ) / (K : ℝ) ^ 9 ≤ (K : ℝ) / (3 * (x₀ : ℝ)) := le_trans hT13 hsum_le
  have hR : 3 * (x₀ : ℝ) ≤ (K : ℝ) ^ 10 := by
    have hK9 : (0 : ℝ) < (K : ℝ) ^ 9 := by positivity
    have h3x : (0 : ℝ) < 3 * (x₀ : ℝ) := by positivity
    rw [div_le_div_iff₀ hK9 h3x] at hineq
    have : (K : ℝ) * (K : ℝ) ^ 9 = (K : ℝ) ^ 10 := by rw [← pow_succ']
    linarith
  exact_mod_cast hR

end AllRotationCycleReconstruction

/-! ## Section 6: Pillar 2 — Zero-Complex-Analysis Harmonic-Boundary Rigidity, Collatz Bridge, & `3n - 1` Contrast -/

section HarmonicBoundaryRigidity

/-- Harmonic boundary summand `|a(n + 1) - a(n)| / n` (`0` at `n = 0`). -/
noncomputable def harmonicBoundary (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else |(a (n + 1) : ℝ) - (a n : ℝ)| / (n : ℝ)

/-- Natural density zero on `ℕ_{≥ 1}`. -/
def HasNaturalDensityZero (S : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ))
    atTop (nhds 0)

/-- Positive lower natural density on `ℕ_{≥ 1}`. -/
def HasPosLowerDensity (S : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    c * (N : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ)

lemma not_hasPosLowerDensity_of_densityZero {S : Set ℕ}
    (h0 : HasNaturalDensityZero S) : ¬ HasPosLowerDensity S := by
  rintro ⟨c, hc, N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp h0) (c / 2) (by linarith)
  set N := max (max N₀ N₁) 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlow : c ≤ (((Finset.Icc 1 N).filter (fun n => n ∈ S)).card : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    exact hN₀ N (le_trans (le_max_left N₀ N₁) (le_max_left _ 1))
  have hhi := hN₁ N (le_trans (le_max_right N₀ N₁) (le_max_left _ 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hhi
  linarith

/-- Prefix sum `∑_{m < n} a(m)`. -/
private def prefSum (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (a m : ℝ)

/-- Interval average `(1 / (R - L)) * ∑_{m ∈ [L, R)} a(m)`. -/
private noncomputable def intervalAvg (a : ℕ → ℕ) (L R : ℕ) : ℝ :=
  (∑ m ∈ Finset.Ico L R, (a m : ℝ)) / ((R - L : ℕ) : ℝ)

/-- Interval total variation `∑_{m ∈ [L, R)} |a(m + 1) - a(m)|`. -/
private def intervalVar (a : ℕ → ℕ) (L R : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico L R, |(a (m + 1) : ℝ) - (a m : ℝ)|

/-- Normalized dyadic shell variation `v(k) = (1 / 2^k) * ∑_{m ∈ [2^k, 2^{k+1})} |a(m+1) - a(m)|`. -/
private noncomputable def dyadicShellVar (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  intervalVar a (2 ^ k) (2 ^ (k + 1)) / (2 : ℝ) ^ k

private lemma dyadicShellVar_nonneg (a : ℕ → ℕ) (k : ℕ) : 0 ≤ dyadicShellVar a k := by
  unfold dyadicShellVar intervalVar
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

private lemma harmonicBoundary_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ harmonicBoundary a n := by
  unfold harmonicBoundary
  split_ifs
  · exact le_refl 0
  · positivity

private lemma intervalVar_nonneg (a : ℕ → ℕ) (L R : ℕ) : 0 ≤ intervalVar a L R :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma dyadicShellVar_le_two_sum (a : ℕ → ℕ) (k : ℕ) :
    dyadicShellVar a k ≤ 2 * ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), harmonicBoundary a m := by
  unfold dyadicShellVar intervalVar
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  simp only [Finset.mem_Ico] at hm
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.one_le_pow k 2 (by decide)) hm.1
  have hm_ne : m ≠ 0 := hm_pos.ne'
  simp only [harmonicBoundary, hm_ne, ↓reduceIte]
  have hm_lt : (m : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have : m ≤ 2 ^ (k + 1) := le_of_lt hm.2
    rw [pow_succ'] at this
    exact_mod_cast this
  have h1 : (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc |(a (m + 1) : ℝ) - (a m : ℝ)| / (2 : ℝ) ^ k
      = |(a (m + 1) : ℝ) - (a m : ℝ)| * (1 / (2 : ℝ) ^ k) := by ring
    _ ≤ |(a (m + 1) : ℝ) - (a m : ℝ)| * (2 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * (|(a (m + 1) : ℝ) - (a m : ℝ)| / (m : ℝ)) := by ring

private lemma summable_dyadicShellVar {a : ℕ → ℕ} (hsum : Summable (harmonicBoundary a)) :
    Summable (dyadicShellVar a) := by
  apply summable_of_sum_range_le (c := 2 * ∑' m, harmonicBoundary a m) (dyadicShellVar_nonneg a)
  intro N
  calc ∑ k ∈ Finset.range N, dyadicShellVar a k
      ≤ ∑ k ∈ Finset.range N, 2 * ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), harmonicBoundary a m :=
        Finset.sum_le_sum (fun k _ => dyadicShellVar_le_two_sum a k)
    _ = 2 * ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), harmonicBoundary a m := by
        rw [← Finset.mul_sum]
    _ = 2 * ∑ m ∈ Finset.Ico 1 (2 ^ N), harmonicBoundary a m := by
        congr 1
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
          have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact Finset.sum_Ico_consecutive (harmonicBoundary a) h1 h2
    _ ≤ 2 * ∑' m, harmonicBoundary a m := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hsum.sum_le_tsum (Finset.Ico 1 (2 ^ N)) (fun m _ => harmonicBoundary_nonneg a m)

private lemma tailVar_tendsto_zero {a : ℕ → ℕ} (hv : Summable (dyadicShellVar a)) :
    Tendsto (fun k => ∑' j, dyadicShellVar a (k + 1 + j)) atTop (nhds 0) := by
  have heq : (fun k => ∑' j, dyadicShellVar a (k + 1 + j)) =
      fun k => (∑' n, dyadicShellVar a n) - ∑ n ∈ Finset.range (k + 1), dyadicShellVar a n := by
    funext k
    have hsplit := hv.sum_add_tsum_nat_add (k + 1)
    have hcomm : (∑' j, dyadicShellVar a (k + 1 + j)) = ∑' j, dyadicShellVar a (j + (k + 1)) := by
      congr 1; funext j; congr 1; omega
    linarith
  rw [heq]
  have hlim : Tendsto (fun k => ∑ n ∈ Finset.range (k + 1), dyadicShellVar a n)
      atTop (nhds (∑' n, dyadicShellVar a n)) :=
    (hv.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun k => (∑' n, dyadicShellVar a n) - ∑ n ∈ Finset.range (k + 1), dyadicShellVar a n)
      atTop (nhds ((∑' n, dyadicShellVar a n) - (∑' n, dyadicShellVar a n))) :=
    tendsto_const_nhds.sub hlim
  rwa [sub_self] at hsub

private lemma sum_Ico_eq_prefSum_sub (a : ℕ → ℕ) {L R : ℕ} (hLR : L ≤ R) :
    ∑ m ∈ Finset.Ico L R, (a m : ℝ) = prefSum a R - prefSum a L := by
  unfold prefSum
  have := Finset.sum_Ico_consecutive (fun m => (a m : ℝ)) (Nat.zero_le L) hLR
  simp only [Nat.Ico_zero_eq_range] at this
  linarith

private lemma prefSum_sub_abs_le {a : ℕ → ℕ} (h01 : ∀ n, a n = 0 ∨ a n = 1) (x y : ℕ) :
    |prefSum a x - prefSum a y| ≤ |(x : ℝ) - (y : ℝ)| := by
  have ha_le : ∀ m, (0 : ℝ) ≤ (a m : ℝ) ∧ (a m : ℝ) ≤ 1 := by
    intro m; rcases h01 m with h | h <;> simp [h]
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm (prefSum a x), abs_sub_comm (x : ℝ)]
    exact this y x (le_of_not_ge hle)
  have hdiff : prefSum a x - prefSum a y = ∑ m ∈ Finset.Ico y x, (a m : ℝ) :=
    (sum_Ico_eq_prefSum_sub a hle).symm
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg (fun m _ => (ha_le m).1))]
  have hxy : (0 : ℝ) ≤ (x : ℝ) - (y : ℝ) := by
    have : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
    linarith
  rw [abs_of_nonneg hxy]
  calc ∑ m ∈ Finset.Ico y x, (a m : ℝ)
      ≤ ∑ _m ∈ Finset.Ico y x, (1 : ℝ) := Finset.sum_le_sum (fun m _ => (ha_le m).2)
    _ = ((x - y : ℕ) : ℝ) := by simp
    _ = (x : ℝ) - (y : ℝ) := by rw [Nat.cast_sub hle]

private lemma intervalAvg_endpoint_pert {a : ℕ → ℕ} (h01 : ∀ n, a n = 0 ∨ a n = 1)
    {L R L' R' : ℕ} (hLR : L < R) (hLR' : L' < R') :
    |((R - L : ℕ) : ℝ) * intervalAvg a L R - ((R' - L' : ℕ) : ℝ) * intervalAvg a L' R'| ≤
      |(L : ℝ) - (L' : ℝ)| + |(R : ℝ) - (R' : ℝ)| := by
  unfold intervalAvg
  have hpos1 : ((R - L : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : R - L ≠ 0)
  have hpos2 : ((R' - L' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : R' - L' ≠ 0)
  rw [mul_div_cancel₀ _ hpos1, mul_div_cancel₀ _ hpos2,
      sum_Ico_eq_prefSum_sub a (le_of_lt hLR), sum_Ico_eq_prefSum_sub a (le_of_lt hLR')]
  have hre : (prefSum a R - prefSum a L) - (prefSum a R' - prefSum a L') =
      (prefSum a R - prefSum a R') - (prefSum a L - prefSum a L') := by ring
  rw [hre]
  calc |(prefSum a R - prefSum a R') - (prefSum a L - prefSum a L')|
      ≤ |prefSum a R - prefSum a R'| + |prefSum a L - prefSum a L'| := abs_sub _ _
    _ ≤ |(R : ℝ) - (R' : ℝ)| + |(L : ℝ) - (L' : ℝ)| :=
        add_le_add (prefSum_sub_abs_le h01 R R') (prefSum_sub_abs_le h01 L L')
    _ = |(L : ℝ) - (L' : ℝ)| + |(R : ℝ) - (R' : ℝ)| := add_comm _ _

private lemma intervalAvg_bounds {a : ℕ → ℕ} (h01 : ∀ n, a n = 0 ∨ a n = 1) {L R : ℕ} (hLR : L < R) :
    0 ≤ intervalAvg a L R ∧ intervalAvg a L R ≤ 1 := by
  unfold intervalAvg
  have hpos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - L)
  refine ⟨div_nonneg (Finset.sum_nonneg (fun m _ => Nat.cast_nonneg _)) (le_of_lt hpos), ?_⟩
  rw [div_le_one hpos]
  calc ∑ m ∈ Finset.Ico L R, (a m : ℝ)
      ≤ ∑ _m ∈ Finset.Ico L R, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro m _; rcases h01 m with h | h <;> simp [h]
    _ = ((R - L : ℕ) : ℝ) := by simp

/-- Splitting a sum over `[2*L, 2*R)` into even and odd indices. -/
private lemma sum_Ico_two_mul (f : ℕ → ℝ) (L R : ℕ) :
    ∑ m ∈ Finset.Ico (2 * L) (2 * R), f m =
      ∑ n ∈ Finset.Ico L R, (f (2 * n) + f (2 * n + 1)) := by
  induction R with
  | zero =>
    have : 2 * L ≥ 0 := Nat.zero_le _
    simp [Finset.Ico_eq_empty_of_le]
  | succ R ih =>
    by_cases hLR : L ≤ R
    · rw [Finset.sum_Ico_succ_top hLR, ← ih]
      have h1 : 2 * (R + 1) = 2 * R + 2 := by omega
      rw [h1, Finset.sum_Ico_succ_top (by omega : 2 * L ≤ 2 * R + 1),
          Finset.sum_Ico_succ_top (by omega : 2 * L ≤ 2 * R)]
      ring
    · have h1 : R + 1 ≤ L := by omega
      rw [Finset.Ico_eq_empty_of_le h1, Finset.Ico_eq_empty_of_le (by omega : 2 * (R + 1) ≤ 2 * L)]
      simp

/-- Splitting a sum over `[3*L, 3*R)` into residue classes mod 3. -/
private lemma sum_Ico_three_mul (f : ℕ → ℝ) (L R : ℕ) :
    ∑ m ∈ Finset.Ico (3 * L) (3 * R), f m =
      ∑ n ∈ Finset.Ico L R, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
  induction R with
  | zero => simp [Finset.Ico_eq_empty_of_le]
  | succ R ih =>
    by_cases hLR : L ≤ R
    · rw [Finset.sum_Ico_succ_top hLR, ← ih]
      have h1 : 3 * (R + 1) = 3 * R + 3 := by omega
      rw [h1, Finset.sum_Ico_succ_top (by omega : 3 * L ≤ 3 * R + 2),
          Finset.sum_Ico_succ_top (by omega : 3 * L ≤ 3 * R + 1),
          Finset.sum_Ico_succ_top (by omega : 3 * L ≤ 3 * R)]
      ring
    · have h1 : R + 1 ≤ L := by omega
      rw [Finset.Ico_eq_empty_of_le h1, Finset.Ico_eq_empty_of_le (by omega : 3 * (R + 1) ≤ 3 * L)]
      simp

/-- `×2` interval-average comparison using `a(2n) = a(n)`. -/
private lemma intervalAvg_mul_two_diff {a : ℕ → ℕ}
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n) {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) :
    |intervalAvg a (2 * L) (2 * R) - intervalAvg a L R| ≤
      intervalVar a (2 * L) (2 * R) / (2 * ((R - L : ℕ) : ℝ)) := by
  unfold intervalAvg
  have hlen : 2 * R - 2 * L = 2 * (R - L) := by omega
  have hpos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - L)
  rw [hlen, Nat.cast_mul, Nat.cast_ofNat]
  have hdiff : (∑ m ∈ Finset.Ico (2 * L) (2 * R), (a m : ℝ)) / (2 * ((R - L : ℕ) : ℝ)) -
      (∑ m ∈ Finset.Ico L R, (a m : ℝ)) / ((R - L : ℕ) : ℝ) =
      ((∑ m ∈ Finset.Ico (2 * L) (2 * R), (a m : ℝ)) - 2 * ∑ m ∈ Finset.Ico L R, (a m : ℝ)) /
        (2 * ((R - L : ℕ) : ℝ)) := by
    field_simp [hpos.ne']
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((R - L : ℕ) : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_Ico_two_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.Ico L R, ((a (2 * n) : ℝ) + (a (2 * n + 1) : ℝ) - 2 * (a n : ℝ))|
      ≤ ∑ n ∈ Finset.Ico L R, |(a (2 * n) : ℝ) + (a (2 * n + 1) : ℝ) - 2 * (a n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.Ico L R, |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn1 : 1 ≤ n := le_trans hL (Finset.mem_Ico.mp hn).1
        rw [h2 n hn1]; ring_nf
    _ ≤ ∑ n ∈ Finset.Ico L R,
          (|(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| + |(a (2 * n + 2) : ℝ) - (a (2 * n + 1) : ℝ)|) := by
        apply Finset.sum_le_sum; intro n _; linarith [abs_nonneg ((a (2 * n + 2) : ℝ) - (a (2 * n + 1) : ℝ))]
    _ = intervalVar a (2 * L) (2 * R) := by
        unfold intervalVar; rw [sum_Ico_two_mul]

/-- `×3` interval-average comparison using `a(2n) = a(n)` and `a(2n + 1) = a(3n + c)` (`c = 1 ∨ c = 2`). -/
private lemma intervalAvg_mul_three_diff {a : ℕ → ℕ} {c : ℕ} (hc : c = 1 ∨ c = 2)
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (h3 : ∀ n, 1 ≤ n → a (2 * n + 1) = a (3 * n + c))
    {L R : ℕ} (hL : 1 ≤ L) (hLR : L < R) :
    |intervalAvg a (3 * L) (3 * R) - intervalAvg a L R| ≤
      (intervalVar a (2 * L) (2 * R) + 2 * intervalVar a (3 * L) (3 * R)) / ((R - L : ℕ) : ℝ) := by
  unfold intervalAvg
  have hlen : 3 * R - 3 * L = 3 * (R - L) := by omega
  have hpos : (0 : ℝ) < ((R - L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R - L)
  rw [hlen, Nat.cast_mul, Nat.cast_ofNat]
  have hdiff : (∑ m ∈ Finset.Ico (3 * L) (3 * R), (a m : ℝ)) / (3 * ((R - L : ℕ) : ℝ)) -
      (∑ m ∈ Finset.Ico L R, (a m : ℝ)) / ((R - L : ℕ) : ℝ) =
      ((∑ m ∈ Finset.Ico (3 * L) (3 * R), (a m : ℝ)) - 3 * ∑ m ∈ Finset.Ico L R, (a m : ℝ)) /
        (3 * ((R - L : ℕ) : ℝ)) := by
    field_simp [hpos.ne']
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * ((R - L : ℕ) : ℝ))]
  -- Bound numerator by 3 * intervalVar(2L, 2R) + 6 * intervalVar(3L, 3R)
  have hnum : |(∑ m ∈ Finset.Ico (3 * L) (3 * R), (a m : ℝ)) - 3 * ∑ m ∈ Finset.Ico L R, (a m : ℝ)| ≤
      3 * intervalVar a (2 * L) (2 * R) + 6 * intervalVar a (3 * L) (3 * R) := by
    rw [sum_Ico_three_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ n ∈ Finset.Ico L R,
        |(a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ)| ≤
          3 * |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| +
          6 * (|(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| + |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)|) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hL (Finset.mem_Ico.mp hn).1
      have h2n := h2 n hn1
      have h3n := h3 n hn1
      have hrew : (a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ) =
          3 * ((a (3 * n + c) : ℝ) - (a n : ℝ)) +
          ((a (3 * n) : ℝ) - (a (3 * n + c) : ℝ)) +
          ((a (3 * n + 1) : ℝ) - (a (3 * n + c) : ℝ)) +
          ((a (3 * n + 2) : ℝ) - (a (3 * n + c) : ℝ)) := by ring
      have hstep_c : |(a (3 * n + c) : ℝ) - (a n : ℝ)| = |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| := by
        rw [← h2n, ← h3n]
      rcases hc with rfl | rfl
      · -- c = 1
        have htri : |(a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ)| ≤
            3 * |(a (3 * n + 1) : ℝ) - (a n : ℝ)| +
            |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
            |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := by
          have heq : (a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ) =
              3 * ((a (3 * n + 1) : ℝ) - (a n : ℝ)) -
              ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)) +
              ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)) := by ring
          rw [heq]
          calc |3 * ((a (3 * n + 1) : ℝ) - (a n : ℝ)) - ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)) +
                ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))|
              ≤ |3 * ((a (3 * n + 1) : ℝ) - (a n : ℝ)) - ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ))| +
                |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := abs_add_le _ _
            _ ≤ |3 * ((a (3 * n + 1) : ℝ) - (a n : ℝ))| + |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
                |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := by linarith [abs_sub (3 * ((a (3 * n + 1) : ℝ) - (a n : ℝ))) ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ))]
            _ = 3 * |(a (3 * n + 1) : ℝ) - (a n : ℝ)| + |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
                |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        rw [hstep_c] at htri
        linarith [abs_nonneg ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)),
                  abs_nonneg ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))]
      · -- c = 2
        have htri : |(a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ)| ≤
            3 * |(a (3 * n + 2) : ℝ) - (a n : ℝ)| +
            |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
            2 * |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := by
          have heq : (a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ) =
              3 * ((a (3 * n + 2) : ℝ) - (a n : ℝ)) -
              ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)) -
              2 * ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)) := by ring
          rw [heq]
          calc |3 * ((a (3 * n + 2) : ℝ) - (a n : ℝ)) - ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)) -
                2 * ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))|
              ≤ |3 * ((a (3 * n + 2) : ℝ) - (a n : ℝ)) - ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ))| +
                |2 * ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))| := abs_sub _ _
            _ ≤ |3 * ((a (3 * n + 2) : ℝ) - (a n : ℝ))| + |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
                |2 * ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))| := by linarith [abs_sub (3 * ((a (3 * n + 2) : ℝ) - (a n : ℝ))) ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ))]
            _ = 3 * |(a (3 * n + 2) : ℝ) - (a n : ℝ)| + |(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
                2 * |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
                    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hstep_c] at htri
        linarith [abs_nonneg ((a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)),
                  abs_nonneg ((a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ))]
    calc |∑ n ∈ Finset.Ico L R, ((a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ))|
        ≤ ∑ n ∈ Finset.Ico L R, |(a (3 * n) : ℝ) + (a (3 * n + 1) : ℝ) + (a (3 * n + 2) : ℝ) - 3 * (a n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico L R, (3 * |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| +
            6 * (|(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| + |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)|)) :=
          Finset.sum_le_sum hpt
      _ = 3 * ∑ n ∈ Finset.Ico L R, |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| +
          6 * ∑ n ∈ Finset.Ico L R, (|(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| + |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * intervalVar a (2 * L) (2 * R) + 6 * intervalVar a (3 * L) (3 * R) := by
          have h2le : ∑ n ∈ Finset.Ico L R, |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| ≤ intervalVar a (2 * L) (2 * R) := by
            unfold intervalVar; rw [sum_Ico_two_mul]
            apply Finset.sum_le_sum; intro n _
            linarith [abs_nonneg ((a (2 * n + 2) : ℝ) - (a (2 * n + 1) : ℝ))]
          have h3le : ∑ n ∈ Finset.Ico L R, (|(a (3 * n + 1) : ℝ) - (a (3 * n) : ℝ)| +
                |(a (3 * n + 2) : ℝ) - (a (3 * n + 1) : ℝ)|) ≤ intervalVar a (3 * L) (3 * R) := by
            unfold intervalVar; rw [sum_Ico_three_mul]
            apply Finset.sum_le_sum; intro n _
            linarith [abs_nonneg ((a (3 * n + 3) : ℝ) - (a (3 * n + 2) : ℝ))]
          linarith
  calc |(∑ m ∈ Finset.Ico (3 * L) (3 * R), (a m : ℝ)) - 3 * ∑ m ∈ Finset.Ico L R, (a m : ℝ)| /
        (3 * ((R - L : ℕ) : ℝ))
      ≤ (3 * intervalVar a (2 * L) (2 * R) + 6 * intervalVar a (3 * L) (3 * R)) /
        (3 * ((R - L : ℕ) : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (intervalVar a (2 * L) (2 * R) + 2 * intervalVar a (3 * L) (3 * R)) / ((R - L : ℕ) : ℝ) := by
        field_simp [hpos.ne']; ring

/-- Covering an interval `[L, R)` inside dyadic shells `[2^a, 2^b)`. -/
private lemma intervalVar_le_shell_sum (a : ℕ → ℕ) {L R k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hL : 2 ^ k₁ ≤ L) (hR : R ≤ 2 ^ k₂) :
    intervalVar a L R ≤ (2 : ℝ) ^ k₂ * ∑ j ∈ Finset.Ico k₁ k₂, dyadicShellVar a j := by
  have hsub : Finset.Ico L R ⊆ Finset.Ico (2 ^ k₁) (2 ^ k₂) :=
    Finset.Ico_subset_Ico hL hR
  have h1 : intervalVar a L R ≤ intervalVar a (2 ^ k₁) (2 ^ k₂) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have h2 : ∀ d : ℕ, intervalVar a (2 ^ k₁) (2 ^ (k₁ + d)) =
      ∑ j ∈ Finset.Ico k₁ (k₁ + d), intervalVar a (2 ^ j) (2 ^ (j + 1)) := by
    intro d
    induction d with
    | zero => simp [intervalVar]
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : k₁ ≤ k₁ + d), ← ih]
      unfold intervalVar
      exact (Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))).symm
  have h2' : intervalVar a (2 ^ k₁) (2 ^ k₂) =
      ∑ j ∈ Finset.Ico k₁ k₂, intervalVar a (2 ^ j) (2 ^ (j + 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact h2 d
  rw [h2'] at h1
  rw [Finset.mul_sum]
  refine le_trans h1 (Finset.sum_le_sum (fun j hj => ?_))
  have hj_lt : j < k₂ := (Finset.mem_Ico.mp hj).2
  have h2le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k₂ := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hj_lt)
  unfold dyadicShellVar
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc intervalVar a (2 ^ j) (2 ^ (j + 1))
      = (2 : ℝ) ^ j * (intervalVar a (2 ^ j) (2 ^ (j + 1)) / (2 : ℝ) ^ j) := by field_simp [h2j.ne']
    _ ≤ (2 : ℝ) ^ k₂ * (intervalVar a (2 ^ j) (2 ^ (j + 1)) / (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right h2le (div_nonneg (intervalVar_nonneg a _ _) (le_of_lt h2j))

/-- Convergence of `k ↦ intervalAvg a ⌊α 2^k⌋₊ ⌊β 2^k⌋₊` for every `0 < α < β`. -/
private lemma intervalAvg_exists_limit {a : ℕ → ℕ}
    (h01 : ∀ n, a n = 0 ∨ a n = 1)
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (hv : Summable (dyadicShellVar a))
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ μ : ℝ, Tendsto (fun k : ℕ => intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊) atTop (nhds μ) := by
  -- Choose shift s so that for k ≥ s, ⌊α 2^k⌋ ≥ 1 and ⌊β 2^k⌋ - ⌊α 2^k⌋ ≥ ((β - α)/2) * 2^k
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt (1 / α)
  obtain ⟨s₂, hs₂⟩ := exists_nat_gt (4 / (β - α))
  obtain ⟨t, ht⟩ := exists_nat_gt (β + 2)
  set s := max (max s₁ s₂) 2
  have h2s_gt_invα : 1 / α < (2 : ℝ) ^ s := by
    have : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have hs1 : (s₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_left s₁ s₂) (le_max_left _ 2)
    linarith
  have h2s_gt_gap : 4 / (β - α) < (2 : ℝ) ^ s := by
    have : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have hs2 : (s₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_right s₁ s₂) (le_max_left _ 2)
    linarith
  have h2t_gt_β : β + 2 < (2 : ℝ) ^ t := by
    have : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    linarith
  let f : ℕ → ℝ := fun k => intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊
  -- Prove CauchySeq f via summability of |f (k + 1) - f k| for k ≥ s
  set g : ℕ → ℝ := fun k =>
    (8 / (β - α)) * (1 / (2 : ℝ) ^ k) +
    ((2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j
  have hg_step : ∀ k ≥ s, |f (k + 1) - f k| ≤ g k := by
    intro k hk
    set L := ⌊α * (2 : ℝ) ^ k⌋₊
    set R := ⌊β * (2 : ℝ) ^ k⌋₊
    set L1 := ⌊α * (2 : ℝ) ^ (k + 1)⌋₊
    set R1 := ⌊β * (2 : ℝ) ^ (k + 1)⌋₊
    have h2k_ge : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hk
    have hα2k : 1 < α * (2 : ℝ) ^ k := by
      have : 1 / α < (2 : ℝ) ^ k := lt_of_lt_of_le h2s_gt_invα h2k_ge
      rwa [div_lt_iff₀ hα, mul_comm] at this
    have hba_pos : 0 < β - α := sub_pos.mpr hαβ
    have hL1 : 1 ≤ L := Nat.le_floor (by simpa using le_of_lt hα2k)
    have hgap2k : 4 < (β - α) * (2 : ℝ) ^ k := by
      have : 4 / (β - α) < (2 : ℝ) ^ k := lt_of_lt_of_le h2s_gt_gap h2k_ge
      rwa [div_lt_iff₀ hba_pos, mul_comm] at this
    have hRL_real : ((β - α) / 2) * (2 : ℝ) ^ k ≤ (R : ℝ) - (L : ℝ) := by
      have hL_le : (L : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hR_gt : β * (2 : ℝ) ^ k - 1 < (R : ℝ) := by
        have := Nat.lt_floor_add_one (β * (2 : ℝ) ^ k); linarith
      linarith
    have hLR : L < R := by
      have hpos : (0 : ℝ) < (R : ℝ) - (L : ℝ) := lt_of_lt_of_le (by positivity) hRL_real
      have : (L : ℝ) < (R : ℝ) := by linarith
      exact_mod_cast this
    have hRL_cast : ((β - α) / 2) * (2 : ℝ) ^ k ≤ ((R - L : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hLR)]; exact hRL_real
    have hL1_diff : |(L1 : ℝ) - (2 * L : ℕ)| ≤ 1 := by
      have hL_le : (L : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hL_gt : α * (2 : ℝ) ^ k - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (α * (2 : ℝ) ^ k)]
      have hL1_le : (L1 : ℝ) ≤ α * (2 : ℝ) ^ (k + 1) := Nat.floor_le (by positivity)
      have hL1_gt : α * (2 : ℝ) ^ (k + 1) - 1 < (L1 : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * (2 : ℝ) ^ (k + 1))]
      have h2L_le : 2 * L ≤ L1 := by
        apply Nat.le_floor
        rw [pow_succ]; push_cast; linarith
      have hL1_le2 : L1 ≤ 2 * L + 1 := by
        have : (L1 : ℝ) < (2 * L + 2 : ℕ) := by
          rw [pow_succ] at hL1_le; push_cast; linarith
        have hnat : L1 < 2 * L + 2 := by exact_mod_cast this
        omega
      rw [abs_le]; constructor <;> (push_cast; norm_cast; omega)
    have hR1_diff : |(R1 : ℝ) - (2 * R : ℕ)| ≤ 1 := by
      have hβ_pos : 0 < β := lt_trans hα hαβ
      have hR_le : (R : ℝ) ≤ β * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hR_gt : β * (2 : ℝ) ^ k - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ k)]
      have hR1_le : (R1 : ℝ) ≤ β * (2 : ℝ) ^ (k + 1) := Nat.floor_le (by positivity)
      have hR1_gt : β * (2 : ℝ) ^ (k + 1) - 1 < (R1 : ℝ) := by
        linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ (k + 1))]
      have h2R_le : 2 * R ≤ R1 := by
        apply Nat.le_floor
        rw [pow_succ]; push_cast; linarith
      have hR1_le2 : R1 ≤ 2 * R + 1 := by
        have : (R1 : ℝ) < (2 * R + 2 : ℕ) := by
          rw [pow_succ] at hR1_le; push_cast; linarith
        have hnat : R1 < 2 * R + 2 := by exact_mod_cast this
        omega
      rw [abs_le]; constructor <;> (push_cast; norm_cast; omega)
    have hL1R1 : L1 < R1 := by
      have h1 : (2 : ℝ) * (R - L : ℕ) > 2 := by linarith
      have hRL2 : 2 ≤ R - L := by
        have : (2 : ℝ) < ((R - L : ℕ) : ℝ) := by linarith
        have hnat : 2 < R - L := by exact_mod_cast this
        omega
      have hL1_up : (L1 : ℝ) ≤ (2 * L : ℕ) + 1 := by linarith [(abs_le.mp hL1_diff).2]
      have hR1_lo : (2 * R : ℕ) - 1 ≤ (R1 : ℝ) := by linarith [(abs_le.mp hR1_diff).1]
      have : (L1 : ℝ) < (R1 : ℝ) := by push_cast at hL1_up hR1_lo ⊢; linarith
      exact_mod_cast this
    -- Part A: |intervalAvg a L1 R1 - intervalAvg a (2*L) (2*R)| ≤ (8 / (β - α)) / 2^k
    have hpartA : |intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)| ≤
        (8 / (β - α)) * (1 / (2 : ℝ) ^ k) := by
      have hpert := intervalAvg_endpoint_pert h01 hL1R1 (by omega : 2 * L < 2 * R)
      have hlen1 : (((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)) =
          ((R1 : ℝ) - (2 * R : ℕ)) - ((L1 : ℝ) - (2 * L : ℕ)) := by
        rw [Nat.cast_sub (le_of_lt hL1R1), Nat.cast_sub (by omega : 2 * L ≤ 2 * R)]
        ring
      have hbd2 := intervalAvg_bounds h01 (by omega : 2 * L < 2 * R)
      have hmul_diff : ((R1 - L1 : ℕ) : ℝ) * (intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)) =
          (((R1 - L1 : ℕ) : ℝ) * intervalAvg a L1 R1 - ((2 * R - 2 * L : ℕ) : ℝ) * intervalAvg a (2 * L) (2 * R)) -
          (((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)) * intervalAvg a (2 * L) (2 * R) := by ring
      have hnumer : |((R1 - L1 : ℕ) : ℝ) * (intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R))| ≤ 4 := by
        rw [hmul_diff]
        have hlen_abs : |((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)| ≤ 2 := by
          rw [hlen1]
          calc |((R1 : ℝ) - (2 * R : ℕ)) - ((L1 : ℝ) - (2 * L : ℕ))|
              ≤ |(R1 : ℝ) - (2 * R : ℕ)| + |(L1 : ℝ) - (2 * L : ℕ)| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add hR1_diff hL1_diff
            _ = 2 := by norm_num
        calc |(((R1 - L1 : ℕ) : ℝ) * intervalAvg a L1 R1 - ((2 * R - 2 * L : ℕ) : ℝ) * intervalAvg a (2 * L) (2 * R)) -
              (((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)) * intervalAvg a (2 * L) (2 * R)|
            ≤ |((R1 - L1 : ℕ) : ℝ) * intervalAvg a L1 R1 - ((2 * R - 2 * L : ℕ) : ℝ) * intervalAvg a (2 * L) (2 * R)| +
              |(((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)) * intervalAvg a (2 * L) (2 * R)| := abs_sub _ _
          _ ≤ (|(L1 : ℝ) - (2 * L : ℕ)| + |(R1 : ℝ) - (2 * R : ℕ)|) +
              |((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)| * |intervalAvg a (2 * L) (2 * R)| := by
              rw [abs_mul]; linarith
          _ ≤ (1 + 1) + 2 * 1 := by
              have havg1 : |intervalAvg a (2 * L) (2 * R)| ≤ 1 := by
                rw [abs_of_nonneg hbd2.1]; exact hbd2.2
              have hmul1 : |((R1 - L1 : ℕ) : ℝ) - ((2 * R - 2 * L : ℕ) : ℝ)| * |intervalAvg a (2 * L) (2 * R)| ≤ 2 * 1 :=
                mul_le_mul hlen_abs havg1 (abs_nonneg _) (by norm_num)
              linarith
          _ = 4 := by norm_num
      have hlen1_ge : ((β - α) / 2) * (2 : ℝ) ^ k ≤ ((R1 - L1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hL1R1)]
        have hL1_le : (L1 : ℝ) ≤ α * (2 : ℝ) ^ (k + 1) := Nat.floor_le (by positivity)
        have hR1_gt : β * (2 : ℝ) ^ (k + 1) - 1 < (R1 : ℝ) := by
          linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ (k + 1))]
        rw [pow_succ] at hL1_le hR1_gt
        linarith
      have hlen1_pos : (0 : ℝ) < ((R1 - L1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlen1_ge
      rw [abs_mul, abs_of_pos hlen1_pos] at hnumer
      have hdiv : |intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)| ≤ 4 / ((R1 - L1 : ℕ) : ℝ) :=
        (le_div_iff₀' hlen1_pos).mpr hnumer
      have hdiv2 : 4 / ((R1 - L1 : ℕ) : ℝ) ≤ 4 / (((β - α) / 2) * (2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlen1_ge
      have hrhs : 4 / (((β - α) / 2) * (2 : ℝ) ^ k) = (8 / (β - α)) * (1 / (2 : ℝ) ^ k) := by
        have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hba, h2k]; ring
      linarith
    -- Part B: |intervalAvg a (2*L) (2*R) - intervalAvg a L R| ≤ (2^{t+2}/(β-α)) * ∑_{k-s ≤ j < k+t+2} v(j)
    have hpartB : |intervalAvg a (2 * L) (2 * R) - intervalAvg a L R| ≤
        ((2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j := by
      have h2diff := intervalAvg_mul_two_diff h2 hL1 hLR
      have h2L_ge : 2 ^ (k - s) ≤ 2 * L := by
        by_cases hks0 : k = s
        · subst hks0; simp; omega
        · have h1 : (2 : ℝ) ^ (k - s) ≤ (2 : ℝ) * (L : ℝ) := by
            have hL_gt : α * (2 : ℝ) ^ k - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (α * (2 : ℝ) ^ k)]
            have hks : (2 : ℝ) ^ k = (2 : ℝ) ^ s * (2 : ℝ) ^ (k - s) := by
              rw [← pow_add, Nat.add_sub_cancel' hk]
            have hα2s : (1 : ℝ) < α * (2 : ℝ) ^ s := by
              rwa [div_lt_iff₀ hα, mul_comm] at h2s_gt_invα
            have hks_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - s) := by
              have : 2 ^ 1 ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) (by omega)
              exact_mod_cast this
            nlinarith
          exact_mod_cast h1
      have h2R_le : 2 * R ≤ 2 ^ (k + t + 2) := by
        have hβ_pos : 0 < β := lt_trans hα hαβ
        have h1 : (2 : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ (k + t + 2) := by
          have hR_le : (R : ℝ) ≤ β * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
          have hpow : (2 : ℝ) ^ (k + t + 2) = 4 * (2 : ℝ) ^ t * (2 : ℝ) ^ k := by
            rw [pow_add, pow_add]; norm_num; ring
          rw [hpow]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        exact_mod_cast h1
      have hvar := intervalVar_le_shell_sum a (by omega : k - s ≤ k + t + 2) h2L_ge h2R_le
      have hden_ge : (β - α) * (2 : ℝ) ^ k ≤ 2 * ((R - L : ℕ) : ℝ) := by linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j :=
        Finset.sum_nonneg (fun j _ => dyadicShellVar_nonneg a j)
      calc |intervalAvg a (2 * L) (2 * R) - intervalAvg a L R|
          ≤ intervalVar a (2 * L) (2 * R) / (2 * ((R - L : ℕ) : ℝ)) := h2diff
        _ ≤ ((2 : ℝ) ^ (k + t + 2) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j) /
              ((β - α) * (2 : ℝ) ^ k) :=
            div_le_div₀ (by positivity) hvar (by positivity) hden_ge
        _ = ((2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j := by
            have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hpow : (2 : ℝ) ^ (k + t + 2) = (2 : ℝ) ^ k * (2 : ℝ) ^ (t + 2) := by
              rw [show k + t + 2 = k + (t + 2) by omega, pow_add]
            rw [hpow]; field_simp [hba, h2k]
    have htri : |f (k + 1) - f k| ≤
        |intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)| +
        |intervalAvg a (2 * L) (2 * R) - intervalAvg a L R| := by
      dsimp only [f]
      calc |intervalAvg a L1 R1 - intervalAvg a L R|
          = |(intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)) +
             (intervalAvg a (2 * L) (2 * R) - intervalAvg a L R)| := by ring_nf
        _ ≤ |intervalAvg a L1 R1 - intervalAvg a (2 * L) (2 * R)| +
            |intervalAvg a (2 * L) (2 * R) - intervalAvg a L R| := abs_add_le _ _
    dsimp only [g]
    linarith
  -- Show g is summable (geometric + finite shift sum of summable dyadicShellVar)
  have hg_sum : Summable (fun k => g (k + s)) := by
    have hgeom : Summable (fun k : ℕ => (8 / (β - α)) * (1 / (2 : ℝ) ^ (k + s))) := by
      have h1 : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.mul_left ((8 / (β - α)) * (1 / (2 : ℝ) ^ s))
      refine h2.congr (fun k => ?_)
      rw [pow_add, one_div_pow]; ring
    have hsh : Summable (fun k : ℕ =>
        ((2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico k (k + s + t + 2), dyadicShellVar a j) := by
      have hfin : Summable (fun k : ℕ => ∑ i ∈ Finset.range (s + t + 2), dyadicShellVar a (k + i)) := by
        apply summable_sum
        intro i _
        exact (summable_nat_add_iff i).mpr hv
      refine (hfin.mul_left ((2 : ℝ) ^ (t + 2) / (β - α))).congr (fun k => ?_)
      congr 1
      have hbij : ∑ i ∈ Finset.range (s + t + 2), dyadicShellVar a (k + i) =
          ∑ j ∈ Finset.Ico k (k + s + t + 2), dyadicShellVar a j := by
        symm
        apply Finset.sum_bij (fun j _ => j - k)
        · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨k + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      exact hbij
    refine (hgeom.add hsh).congr (fun k => ?_)
    dsimp only [g]
    have hk1 : k + s - s = k := by omega
    have hk2 : k + s + t + 2 = k + s + t + 2 := rfl
    rw [hk1]
  have hcauchy_shift : CauchySeq (fun k => f (k + s)) := by
    apply cauchySeq_of_summable_dist
    apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ hg_sum
    intro k
    rw [Real.dist_eq, abs_sub_comm]
    have := hg_step (k + s) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 s] using this
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hcauchy_shift
  refine ⟨μ, ?_⟩
  exact (tendsto_add_atTop_iff_nat s).mp hμ

/-- Canonical limiting interval density `μ(α, β)` on `(0, ∞)`. -/
private noncomputable def intervalDensity (a : ℕ → ℕ) (α β : ℝ) : ℝ :=
  if h : ∃ μ, Tendsto (fun k : ℕ => intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊) atTop (nhds μ)
  then Classical.choose h else 0

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    exact (h1.add h2).congr (fun n => (Finset.sum_insert ha).symm)

private lemma intervalAvg_tendsto_density {a : ℕ → ℕ}
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (hv : Summable (dyadicShellVar a)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun k : ℕ => intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊)
      atTop (nhds (intervalDensity a α β)) := by
  have hex := intervalAvg_exists_limit h01 h2 hv hα hαβ
  unfold intervalDensity
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma intervalDensity_mul_two {a : ℕ → ℕ}
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (hv : Summable (dyadicShellVar a)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    intervalDensity a (2 * α) (2 * β) = intervalDensity a α β := by
  have h1 := intervalAvg_tendsto_density h01 h2 hv (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2 * β)
  have h2' := (intervalAvg_tendsto_density h01 h2 hv hα hαβ).comp (tendsto_add_atTop_nat 1)
  have heq : (fun k : ℕ => intervalAvg a ⌊2 * α * (2 : ℝ) ^ k⌋₊ ⌊2 * β * (2 : ℝ) ^ k⌋₊) =
      (fun k : ℕ => intervalAvg a ⌊α * (2 : ℝ) ^ (k + 1)⌋₊ ⌊β * (2 : ℝ) ^ (k + 1)⌋₊) := by
    funext k
    rw [show 2 * α * (2 : ℝ) ^ k = α * (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring,
        show 2 * β * (2 : ℝ) ^ k = β * (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2'

private lemma intervalDensity_mul_three {a : ℕ → ℕ} {c : ℕ} (hc : c = 1 ∨ c = 2)
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (h3 : ∀ n, 1 ≤ n → a (2 * n + 1) = a (3 * n + c))
    (hv : Summable (dyadicShellVar a)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    intervalDensity a (3 * α) (3 * β) = intervalDensity a α β := by
  have hlim1 := intervalAvg_tendsto_density h01 h2 hv (by linarith : 0 < 3 * α) (by linarith : 3 * α < 3 * β)
  have hlim2 := intervalAvg_tendsto_density h01 h2 hv hα hαβ
  -- Show the difference tends to 0 as k → ∞
  suffices hdiff0 : Tendsto
      (fun k : ℕ => intervalAvg a ⌊3 * α * (2 : ℝ) ^ k⌋₊ ⌊3 * β * (2 : ℝ) ^ k⌋₊ -
                    intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊) atTop (nhds 0) by
    have hsub := hlim1.sub hlim2
    linarith [tendsto_nhds_unique hsub hdiff0]
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt (1 / α)
  obtain ⟨s₂, hs₂⟩ := exists_nat_gt (12 / (β - α))
  obtain ⟨t, ht⟩ := exists_nat_gt (3 * β + 4)
  set s := max (max s₁ s₂) 2
  have h2s_invα : 1 / α < (2 : ℝ) ^ s := by
    have : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have : (s₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_left s₁ s₂) (le_max_left _ 2)
    linarith
  have h2s_gap : 12 / (β - α) < (2 : ℝ) ^ s := by
    have : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have : (s₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_trans (le_max_right s₁ s₂) (le_max_left _ 2)
    linarith
  have h2t_β : 3 * β + 4 < (2 : ℝ) ^ t := by
    have : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    linarith
  -- Construct dominating sequence tending to 0
  let dom : ℕ → ℝ := fun k =>
    (24 / (β - α)) * (1 / (2 : ℝ) ^ k) +
    (6 * (2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j
  have hdom_tend : Tendsto dom atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (24 / (β - α)) * (1 / (2 : ℝ) ^ k)) atTop (nhds 0) := by
      have hg : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hm := hg.const_mul (24 / (β - α))
      simp only [mul_zero] at hm
      exact hm.congr (fun k => by rw [one_div_pow])
    have h2' : Tendsto (fun k : ℕ =>
        (6 * (2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j)
        atTop (nhds 0) := by
      have hv0 : Tendsto (dyadicShellVar a) atTop (nhds 0) := hv.tendsto_atTop_zero
      have hsum0 : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (s + t + 2), dyadicShellVar a (k + i))
          atTop (nhds 0) := by
        have := tendsto_finset_sum_real (Finset.range (s + t + 2))
          (fun i _ => hv0.comp (tendsto_add_atTop_nat i))
        simpa using this
      have hshift : Tendsto (fun k : ℕ => ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j)
          atTop (nhds 0) := by
        rw [← tendsto_add_atTop_iff_nat s]
        refine hsum0.congr (fun k => ?_)
        symm
        apply Finset.sum_bij (fun j _ => j - k)
        · intro j hj; simp only [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨k + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      have hm := hshift.const_mul (6 * (2 : ℝ) ^ (t + 2) / (β - α))
      simpa using hm
    have hadd := h1.add h2'
    simpa [dom] using hadd
  refine squeeze_zero_norm' ?_ hdom_tend
  rw [Filter.eventually_atTop]
  refine ⟨s, fun k hk => ?_⟩
  rw [Real.norm_eq_abs]
  set L := ⌊α * (2 : ℝ) ^ k⌋₊
  set R := ⌊β * (2 : ℝ) ^ k⌋₊
  set L3 := ⌊3 * α * (2 : ℝ) ^ k⌋₊
  set R3 := ⌊3 * β * (2 : ℝ) ^ k⌋₊
  have h2k_ge : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
  have hα2k : 1 < α * (2 : ℝ) ^ k := by
    have : 1 / α < (2 : ℝ) ^ k := lt_of_lt_of_le h2s_invα h2k_ge
    rwa [div_lt_iff₀ hα, mul_comm] at this
  have hba_pos : 0 < β - α := sub_pos.mpr hαβ
  have hβ_pos : 0 < β := lt_trans hα hαβ
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using le_of_lt hα2k)
  have hgap2k : 12 < (β - α) * (2 : ℝ) ^ k := by
    have : 12 / (β - α) < (2 : ℝ) ^ k := lt_of_lt_of_le h2s_gap h2k_ge
    rwa [div_lt_iff₀ hba_pos, mul_comm] at this
  have hRL_real : ((β - α) / 2) * (2 : ℝ) ^ k ≤ (R : ℝ) - (L : ℝ) := by
    have hL_le : (L : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hR_gt : β * (2 : ℝ) ^ k - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ k)]
    linarith
  have hLR : L < R := by
    have : (L : ℝ) < (R : ℝ) := by linarith [show (0 : ℝ) < ((β - α) / 2) * (2 : ℝ) ^ k by positivity]
    exact_mod_cast this
  have hRL_cast : ((β - α) / 2) * (2 : ℝ) ^ k ≤ ((R - L : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hLR)]; exact hRL_real
  have hL3_diff : |(L3 : ℝ) - (3 * L : ℕ)| ≤ 3 := by
    have hL_le : (L : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hL_gt : α * (2 : ℝ) ^ k - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (α * (2 : ℝ) ^ k)]
    have hL3_le : (L3 : ℝ) ≤ 3 * α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hL3_gt : 3 * α * (2 : ℝ) ^ k - 1 < (L3 : ℝ) := by
      linarith [Nat.lt_floor_add_one (3 * α * (2 : ℝ) ^ k)]
    rw [abs_le]; push_cast; constructor <;> linarith
  have hR3_diff : |(R3 : ℝ) - (3 * R : ℕ)| ≤ 3 := by
    have hR_le : (R : ℝ) ≤ β * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hR_gt : β * (2 : ℝ) ^ k - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ k)]
    have hR3_le : (R3 : ℝ) ≤ 3 * β * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hR3_gt : 3 * β * (2 : ℝ) ^ k - 1 < (R3 : ℝ) := by
      linarith [Nat.lt_floor_add_one (3 * β * (2 : ℝ) ^ k)]
    rw [abs_le]; push_cast; constructor <;> linarith
  have hL3R3 : L3 < R3 := by
    have hL3_up : (L3 : ℝ) ≤ (3 * L : ℕ) + 3 := by linarith [(abs_le.mp hL3_diff).2]
    have hR3_lo : (3 * R : ℕ) - 3 ≤ (R3 : ℝ) := by linarith [(abs_le.mp hR3_diff).1]
    have : (L3 : ℝ) < (R3 : ℝ) := by push_cast at hL3_up hR3_lo ⊢; linarith
    exact_mod_cast this
  -- Endpoint perturbation bound
  have hpartA : |intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R)| ≤
      (24 / (β - α)) * (1 / (2 : ℝ) ^ k) := by
    have hpert := intervalAvg_endpoint_pert h01 hL3R3 (by omega : 3 * L < 3 * R)
    have hlen1 : (((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)) =
        ((R3 : ℝ) - (3 * R : ℕ)) - ((L3 : ℝ) - (3 * L : ℕ)) := by
      rw [Nat.cast_sub (le_of_lt hL3R3), Nat.cast_sub (by omega : 3 * L ≤ 3 * R)]; ring
    have hbd3 := intervalAvg_bounds h01 (by omega : 3 * L < 3 * R)
    have hmul_diff : ((R3 - L3 : ℕ) : ℝ) * (intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R)) =
        (((R3 - L3 : ℕ) : ℝ) * intervalAvg a L3 R3 - ((3 * R - 3 * L : ℕ) : ℝ) * intervalAvg a (3 * L) (3 * R)) -
        (((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)) * intervalAvg a (3 * L) (3 * R) := by ring
    have hnumer : |((R3 - L3 : ℕ) : ℝ) * (intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R))| ≤ 12 := by
      rw [hmul_diff]
      have hlen_abs : |((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)| ≤ 6 := by
        rw [hlen1]
        calc |((R3 : ℝ) - (3 * R : ℕ)) - ((L3 : ℝ) - (3 * L : ℕ))|
            ≤ |(R3 : ℝ) - (3 * R : ℕ)| + |(L3 : ℝ) - (3 * L : ℕ)| := abs_sub _ _
          _ ≤ 3 + 3 := add_le_add hR3_diff hL3_diff
          _ = 6 := by norm_num
      calc |(((R3 - L3 : ℕ) : ℝ) * intervalAvg a L3 R3 - ((3 * R - 3 * L : ℕ) : ℝ) * intervalAvg a (3 * L) (3 * R)) -
            (((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)) * intervalAvg a (3 * L) (3 * R)|
          ≤ |((R3 - L3 : ℕ) : ℝ) * intervalAvg a L3 R3 - ((3 * R - 3 * L : ℕ) : ℝ) * intervalAvg a (3 * L) (3 * R)| +
            |(((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)) * intervalAvg a (3 * L) (3 * R)| := abs_sub _ _
        _ ≤ (|(L3 : ℝ) - (3 * L : ℕ)| + |(R3 : ℝ) - (3 * R : ℕ)|) +
            |((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)| * |intervalAvg a (3 * L) (3 * R)| := by
            rw [abs_mul]; linarith
        _ ≤ (3 + 3) + 6 * 1 := by
            have havg1 : |intervalAvg a (3 * L) (3 * R)| ≤ 1 := by
              rw [abs_of_nonneg hbd3.1]; exact hbd3.2
            have hmul1 : |((R3 - L3 : ℕ) : ℝ) - ((3 * R - 3 * L : ℕ) : ℝ)| * |intervalAvg a (3 * L) (3 * R)| ≤ 6 * 1 :=
              mul_le_mul hlen_abs havg1 (abs_nonneg _) (by norm_num)
            linarith
        _ = 12 := by norm_num
    have hlen3_ge : ((β - α) / 2) * (2 : ℝ) ^ k ≤ ((R3 - L3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hL3R3)]
      have hL3_le : (L3 : ℝ) ≤ 3 * α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hR3_gt : 3 * β * (2 : ℝ) ^ k - 1 < (R3 : ℝ) := by
        linarith [Nat.lt_floor_add_one (3 * β * (2 : ℝ) ^ k)]
      linarith
    have hlen3_pos : (0 : ℝ) < ((R3 - L3 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlen3_ge
    rw [abs_mul, abs_of_pos hlen3_pos] at hnumer
    have hdiv : |intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R)| ≤ 12 / ((R3 - L3 : ℕ) : ℝ) :=
      (le_div_iff₀' hlen3_pos).mpr hnumer
    have hdiv2 : 12 / ((R3 - L3 : ℕ) : ℝ) ≤ 12 / (((β - α) / 2) * (2 : ℝ) ^ k) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlen3_ge
    have hrhs : 12 / (((β - α) / 2) * (2 : ℝ) ^ k) = (24 / (β - α)) * (1 / (2 : ℝ) ^ k) := by
      have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hba, h2k]; ring
    linarith
  -- ×3 comparison bound
  have hpartB : |intervalAvg a (3 * L) (3 * R) - intervalAvg a L R| ≤
      (6 * (2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j := by
    have h3diff := intervalAvg_mul_three_diff hc h2 h3 hL1 hLR
    have h2L_ge : 2 ^ (k - s) ≤ 2 * L := by
      by_cases hks0 : k = s
      · subst hks0; simp; omega
      · have h1 : (2 : ℝ) ^ (k - s) ≤ (2 : ℝ) * (L : ℝ) := by
          have hL_gt : α * (2 : ℝ) ^ k - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (α * (2 : ℝ) ^ k)]
          have hks : (2 : ℝ) ^ k = (2 : ℝ) ^ s * (2 : ℝ) ^ (k - s) := by
            rw [← pow_add, Nat.add_sub_cancel' hk]
          have hα2s : (1 : ℝ) < α * (2 : ℝ) ^ s := by
            rwa [div_lt_iff₀ hα, mul_comm] at h2s_invα
          have hks_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - s) := by
            have : 2 ^ 1 ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) (by omega)
            exact_mod_cast this
          nlinarith
        exact_mod_cast h1
    have h3L_ge : 2 ^ (k - s) ≤ 3 * L := by omega
    have h3R_le : 3 * R ≤ 2 ^ (k + t + 2) := by
      have h1 : (3 : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ (k + t + 2) := by
        have hR_le : (R : ℝ) ≤ β * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
        have hpow : (2 : ℝ) ^ (k + t + 2) = 4 * (2 : ℝ) ^ t * (2 : ℝ) ^ k := by
          rw [pow_add, pow_add]; norm_num; ring
        rw [hpow]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      exact_mod_cast h1
    have h2R_le : 2 * R ≤ 2 ^ (k + t + 2) := by omega
    have hv2 := intervalVar_le_shell_sum a (by omega : k - s ≤ k + t + 2) h2L_ge h2R_le
    have hv3 := intervalVar_le_shell_sum a (by omega : k - s ≤ k + t + 2) h3L_ge h3R_le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j :=
      Finset.sum_nonneg (fun j _ => dyadicShellVar_nonneg a j)
    calc |intervalAvg a (3 * L) (3 * R) - intervalAvg a L R|
        ≤ (intervalVar a (2 * L) (2 * R) + 2 * intervalVar a (3 * L) (3 * R)) / ((R - L : ℕ) : ℝ) := h3diff
      _ ≤ (3 * (2 : ℝ) ^ (k + t + 2) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j) /
            (((β - α) / 2) * (2 : ℝ) ^ k) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hRL_cast
      _ = (6 * (2 : ℝ) ^ (t + 2) / (β - α)) * ∑ j ∈ Finset.Ico (k - s) (k + t + 2), dyadicShellVar a j := by
          have hba : β - α ≠ 0 := (sub_pos.mpr hαβ).ne'
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hpow : (2 : ℝ) ^ (k + t + 2) = (2 : ℝ) ^ k * (2 : ℝ) ^ (t + 2) := by
            rw [show k + t + 2 = k + (t + 2) by omega, pow_add]
          rw [hpow]; field_simp [hba, h2k]; ring
  have htri : |intervalAvg a L3 R3 - intervalAvg a L R| ≤
      |intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R)| +
      |intervalAvg a (3 * L) (3 * R) - intervalAvg a L R| := by
    calc |intervalAvg a L3 R3 - intervalAvg a L R|
        = |(intervalAvg a L3 R3 - intervalAvg a (3 * L) (3 * R)) +
           (intervalAvg a (3 * L) (3 * R) - intervalAvg a L R)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  dsimp only [dom]; linarith

/-- Continuity of `(β - α) * μ(α, β)` in `(α, β)`. -/
private lemma intervalDensity_lip {a : ℕ → ℕ}
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (hv : Summable (dyadicShellVar a))
    {α β α' β' : ℝ} (hα : 0 < α) (hαβ : α < β) (hα' : 0 < α') (hαβ' : α' < β') :
    |(β - α) * intervalDensity a α β - (β' - α') * intervalDensity a α' β'| ≤
      |α - α'| + |β - β'| := by
  have hlim1 := intervalAvg_tendsto_density h01 h2 hv hα hαβ
  have hlim2 := intervalAvg_tendsto_density h01 h2 hv hα' hαβ'
  have hfloor_tend : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun k : ℕ => (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k) atTop (nhds x) := by
    intro x hx
    have hlow : ∀ k : ℕ, x - 1 / (2 : ℝ) ^ k ≤ (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k := by
      intro k
      have hgt : x * (2 : ℝ) ^ k - 1 < (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have : (x - 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = x * (2 : ℝ) ^ k - 1 := by
        have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hhi : ∀ k : ℕ, (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k ≤ x := by
      intro k
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      exact Nat.floor_le (by positivity)
    have ht0 : Tendsto (fun k : ℕ => x - 1 / (2 : ℝ) ^ k) atTop (nhds x) := by
      have hg : Tendsto (fun k : ℕ => 1 / (2 : ℝ) ^ k) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr
          (fun k => by rw [one_div_pow])
      have hsub : Tendsto (fun k : ℕ => x - 1 / (2 : ℝ) ^ k) atTop (nhds (x - 0)) :=
        tendsto_const_nhds.sub hg
      rwa [sub_zero] at hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds hlow hhi
  have hlen1 : Tendsto (fun k : ℕ => ((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k)
      atTop (nhds (β - α)) := by
    have hsub := (hfloor_tend β (by linarith)).sub (hfloor_tend α (le_of_lt hα))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 / (β - α)) + 1)] with k hk
    have hle : ⌊α * (2 : ℝ) ^ k⌋₊ ≤ ⌊β * (2 : ℝ) ^ k⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt hαβ) (by positivity))
    rw [Nat.cast_sub hle, sub_div]
  have hlen2 : Tendsto (fun k : ℕ => ((⌊β' * (2 : ℝ) ^ k⌋₊ - ⌊α' * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k)
      atTop (nhds (β' - α')) := by
    have hsub := (hfloor_tend β' (by linarith)).sub (hfloor_tend α' (le_of_lt hα'))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 / (β' - α')) + 1)] with k hk
    have hle : ⌊α' * (2 : ℝ) ^ k⌋₊ ≤ ⌊β' * (2 : ℝ) ^ k⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt hαβ') (by positivity))
    rw [Nat.cast_sub hle, sub_div]
  have hlhs_tend : Tendsto (fun k : ℕ =>
      |((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
          intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊ -
       ((⌊β' * (2 : ℝ) ^ k⌋₊ - ⌊α' * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
          intervalAvg a ⌊α' * (2 : ℝ) ^ k⌋₊ ⌊β' * (2 : ℝ) ^ k⌋₊|)
      atTop (nhds |(β - α) * intervalDensity a α β - (β' - α') * intervalDensity a α' β'|) :=
    ((hlen1.mul hlim1).sub (hlen2.mul hlim2)).abs
  have hrhs_tend : Tendsto (fun k : ℕ =>
      |(⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k - (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k| +
      |(⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k - (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k|)
      atTop (nhds (|α - α'| + |β - β'|)) :=
    (((hfloor_tend α (le_of_lt hα)).sub (hfloor_tend α' (le_of_lt hα'))).abs).add
      (((hfloor_tend β (by linarith)).sub (hfloor_tend β' (by linarith))).abs)
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 / (β - α))
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / (β' - α'))
  apply le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
  filter_upwards [Filter.eventually_ge_atTop (max k₁ k₂ + 1)] with k hk
  have h2k_gt1 : 2 / (β - α) < (2 : ℝ) ^ k := by
    have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₁ ≤ k)
    linarith
  have h2k_gt2 : 2 / (β' - α') < (2 : ℝ) ^ k := by
    have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
    have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₂ ≤ k)
    linarith
  have hLR : ⌊α * (2 : ℝ) ^ k⌋₊ < ⌊β * (2 : ℝ) ^ k⌋₊ := by
    have h1 : 2 < (β - α) * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr hαβ), mul_comm] at h2k_gt1
    have hA : (⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hB : β * (2 : ℝ) ^ k - 1 < (⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ k)]
    exact_mod_cast (by linarith : (⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊β * (2 : ℝ) ^ k⌋₊ : ℝ))
  have hLR' : ⌊α' * (2 : ℝ) ^ k⌋₊ < ⌊β' * (2 : ℝ) ^ k⌋₊ := by
    have h1 : 2 < (β' - α') * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr hαβ'), mul_comm] at h2k_gt2
    have hA : (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ α' * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
    have hB : β' * (2 : ℝ) ^ k - 1 < (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (β' * (2 : ℝ) ^ k)]
    exact_mod_cast (by linarith : (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ))
  have hpert := intervalAvg_endpoint_pert h01 hLR hLR'
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : |((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) *
      intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊ -
      ((⌊β' * (2 : ℝ) ^ k⌋₊ - ⌊α' * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) *
      intervalAvg a ⌊α' * (2 : ℝ) ^ k⌋₊ ⌊β' * (2 : ℝ) ^ k⌋₊| / (2 : ℝ) ^ k ≤
      |(⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) - (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ)| / (2 : ℝ) ^ k +
      |(⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) - (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ)| / (2 : ℝ) ^ k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hpert (le_of_lt h2k_pos)
  have hrewL : |((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) *
      intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊ -
      ((⌊β' * (2 : ℝ) ^ k⌋₊ - ⌊α' * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) *
      intervalAvg a ⌊α' * (2 : ℝ) ^ k⌋₊ ⌊β' * (2 : ℝ) ^ k⌋₊| / (2 : ℝ) ^ k =
      |((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
      intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊ -
      ((⌊β' * (2 : ℝ) ^ k⌋₊ - ⌊α' * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
      intervalAvg a ⌊α' * (2 : ℝ) ^ k⌋₊ ⌊β' * (2 : ℝ) ^ k⌋₊| := by
    rw [← abs_of_pos h2k_pos, ← abs_div, abs_of_pos h2k_pos]; congr 1; ring
  have hrewR1 : |(⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) - (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ)| / (2 : ℝ) ^ k =
      |(⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k - (⌊α' * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k| := by
    rw [← abs_of_pos h2k_pos, ← abs_div, abs_of_pos h2k_pos, sub_div]
  have hrewR2 : |(⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) - (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ)| / (2 : ℝ) ^ k =
      |(⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k - (⌊β' * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k| := by
    rw [← abs_of_pos h2k_pos, ← abs_div, abs_of_pos h2k_pos, sub_div]
  rw [hrewL, hrewR1, hrewR2] at hdiv
  exact hdiv

/-- Additivity of `(β - α) * μ(α, β)` on adjacent subintervals. -/
private lemma intervalDensity_add {a : ℕ → ℕ}
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (hv : Summable (dyadicShellVar a))
    {α γ β : ℝ} (hα : 0 < α) (hαγ : α < γ) (hγβ : γ < β) :
    (β - α) * intervalDensity a α β =
      (γ - α) * intervalDensity a α γ + (β - γ) * intervalDensity a γ β := by
  have h1 := intervalAvg_tendsto_density h01 h2 hv hα (lt_trans hαγ hγβ)
  have h2' := intervalAvg_tendsto_density h01 h2 hv hα hαγ
  have h3 := intervalAvg_tendsto_density h01 h2 hv (lt_trans hα hαγ) hγβ
  have hfloor_tend : ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun k : ℕ => (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k) atTop (nhds x) := by
    intro x hx
    have hlow : ∀ k : ℕ, x - 1 / (2 : ℝ) ^ k ≤ (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k := by
      intro k
      have hgt : x * (2 : ℝ) ^ k - 1 < (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have : (x - 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = x * (2 : ℝ) ^ k - 1 := by
        have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hhi : ∀ k : ℕ, (⌊x * (2 : ℝ) ^ k⌋₊ : ℝ) / (2 : ℝ) ^ k ≤ x := by
      intro k
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      exact Nat.floor_le (by positivity)
    have ht0 : Tendsto (fun k : ℕ => x - 1 / (2 : ℝ) ^ k) atTop (nhds x) := by
      have hg : Tendsto (fun k : ℕ => 1 / (2 : ℝ) ^ k) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).congr
          (fun k => by rw [one_div_pow])
      have hsub : Tendsto (fun k : ℕ => x - 1 / (2 : ℝ) ^ k) atTop (nhds (x - 0)) :=
        tendsto_const_nhds.sub hg
      rwa [sub_zero] at hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 tendsto_const_nhds hlow hhi
  have hlen : ∀ u v : ℝ, 0 < u → u < v →
      Tendsto (fun k : ℕ => ((⌊v * (2 : ℝ) ^ k⌋₊ - ⌊u * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k)
        atTop (nhds (v - u)) := by
    intro u v hu huv
    have hsub := (hfloor_tend v (by linarith)).sub (hfloor_tend u (le_of_lt hu))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with k _
    have hle : ⌊u * (2 : ℝ) ^ k⌋₊ ≤ ⌊v * (2 : ℝ) ^ k⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt huv) (by positivity))
    rw [Nat.cast_sub hle, sub_div]
  have hlhs := (hlen α β hα (lt_trans hαγ hγβ)).mul h1
  have hrhs := ((hlen α γ hα hαγ).mul h2').add ((hlen γ β (lt_trans hα hαγ) hγβ).mul h3)
  have hev : (fun k : ℕ => ((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
        intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊) =ᶠ[atTop]
      (fun k : ℕ =>
        ((⌊γ * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
          intervalAvg a ⌊α * (2 : ℝ) ^ k⌋₊ ⌊γ * (2 : ℝ) ^ k⌋₊ +
        ((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊γ * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k *
          intervalAvg a ⌊γ * (2 : ℝ) ^ k⌋₊ ⌊β * (2 : ℝ) ^ k⌋₊) := by
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 / (γ - α))
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (2 / (β - γ))
    filter_upwards [Filter.eventually_ge_atTop (max k₁ k₂ + 1)] with k hk
    have h2k_gt1 : 2 / (γ - α) < (2 : ℝ) ^ k := by
      have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
      have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₁ ≤ k)
      linarith
    have h2k_gt2 : 2 / (β - γ) < (2 : ℝ) ^ k := by
      have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
      have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₂ ≤ k)
      linarith
    have hαγ_k : ⌊α * (2 : ℝ) ^ k⌋₊ < ⌊γ * (2 : ℝ) ^ k⌋₊ := by
      have h1 : 2 < (γ - α) * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr hαγ), mul_comm] at h2k_gt1
      have hA : (⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ α * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hG : γ * (2 : ℝ) ^ k - 1 < (⌊γ * (2 : ℝ) ^ k⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (γ * (2 : ℝ) ^ k)]
      exact_mod_cast (by linarith : (⌊α * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊γ * (2 : ℝ) ^ k⌋₊ : ℝ))
    have hγβ_k : ⌊γ * (2 : ℝ) ^ k⌋₊ < ⌊β * (2 : ℝ) ^ k⌋₊ := by
      have hγ_pos : 0 < γ := lt_trans hα hαγ
      have h1 : 2 < (β - γ) * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr hγβ), mul_comm] at h2k_gt2
      have hG : (⌊γ * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ γ * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
      have hB : β * (2 : ℝ) ^ k - 1 < (⌊β * (2 : ℝ) ^ k⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (β * (2 : ℝ) ^ k)]
      exact_mod_cast (by linarith : (⌊γ * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊β * (2 : ℝ) ^ k⌋₊ : ℝ))
    have hαβ_k : ⌊α * (2 : ℝ) ^ k⌋₊ < ⌊β * (2 : ℝ) ^ k⌋₊ := lt_trans hαγ_k hγβ_k
    unfold intervalAvg
    have hne1 : ((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊β * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ ≠ 0)
    have hne2 : ((⌊γ * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊γ * (2 : ℝ) ^ k⌋₊ - ⌊α * (2 : ℝ) ^ k⌋₊ ≠ 0)
    have hne3 : ((⌊β * (2 : ℝ) ^ k⌋₊ - ⌊γ * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ⌊β * (2 : ℝ) ^ k⌋₊ - ⌊γ * (2 : ℝ) ^ k⌋₊ ≠ 0)
    have hcancel : ∀ (X Y Z : ℝ), X ≠ 0 → X / Y * (Z / X) = Z / Y := fun X Y Z hX => by
      field_simp [hX]
    rw [hcancel _ _ _ hne1, hcancel _ _ _ hne2, hcancel _ _ _ hne3, ← add_div,
        Finset.sum_Ico_consecutive _ (le_of_lt hαγ_k) (le_of_lt hγβ_k)]
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- Every `(0, ∞)` interval has the exact same limiting density `intervalDensity a 1 2`! -/
private lemma intervalDensity_const {a : ℕ → ℕ} {c : ℕ} (hc : c = 1 ∨ c = 2)
    (h01 : ∀ n, a n = 0 ∨ a n = 1) (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (h3 : ∀ n, 1 ≤ n → a (2 * n + 1) = a (3 * n + c))
    (hv : Summable (dyadicShellVar a)) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    intervalDensity a α β = intervalDensity a 1 2 := by
  -- Step 1: invariance under scaling by 3^r / 2^s
  have hpow3 : ∀ r : ℕ, ∀ u v : ℝ, 0 < u → u < v →
      intervalDensity a ((3 : ℝ) ^ r * u) ((3 : ℝ) ^ r * v) = intervalDensity a u v := by
    intro r
    induction r with
    | zero => intro u v _ _; simp
    | succ r ih =>
      intro u v hu huv
      rw [pow_succ', mul_assoc, mul_assoc,
          intervalDensity_mul_three hc h01 h2 h3 hv (by positivity) (mul_lt_mul_of_pos_left huv (by positivity)),
          ih u v hu huv]
  have hpow2 : ∀ s : ℕ, ∀ u v : ℝ, 0 < u → u < v →
      intervalDensity a ((2 : ℝ) ^ s * u) ((2 : ℝ) ^ s * v) = intervalDensity a u v := by
    intro s
    induction s with
    | zero => intro u v _ _; simp
    | succ s ih =>
      intro u v hu huv
      rw [pow_succ', mul_assoc, mul_assoc,
          intervalDensity_mul_two h01 h2 hv (by positivity) (mul_lt_mul_of_pos_left huv (by positivity)),
          ih u v hu huv]
  have hrat : ∀ r s : ℕ, ∀ u v : ℝ, 0 < u → u < v →
      intervalDensity a (((3 : ℝ) ^ r / (2 : ℝ) ^ s) * u) (((3 : ℝ) ^ r / (2 : ℝ) ^ s) * v) =
        intervalDensity a u v := by
    intro r s u v hu huv
    have h1 := hpow2 s (((3 : ℝ) ^ r / (2 : ℝ) ^ s) * u) (((3 : ℝ) ^ r / (2 : ℝ) ^ s) * v)
      (by positivity) (mul_lt_mul_of_pos_left huv (by positivity))
    have h2' : (2 : ℝ) ^ s * ((3 : ℝ) ^ r / (2 : ℝ) ^ s * u) = (3 : ℝ) ^ r * u := by
      have : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp [this]
    have h3' : (2 : ℝ) ^ s * ((3 : ℝ) ^ r / (2 : ℝ) ^ s * v) = (3 : ℝ) ^ r * v := by
      have : (2 : ℝ) ^ s ≠ 0 := by positivity
      field_simp [this]
    rw [h2', h3', hpow3 r u v hu huv] at h1
    exact h1.symm
  -- Step 2: invariance under ALL positive real scalings λ > 0 via Kronecker density of {3^r / 2^s}
  have hind32 : Collatz.Wave14.DilationInvariance.MultIndep 3 2 := by
    refine ⟨by decide, by decide, fun i j hi hj heq => ?_⟩
    have hodd : Odd (3 ^ i) := Odd.pow (by decide)
    have heven : Even (2 ^ j) := Even.pow_of_ne_zero (by decide) (by omega)
    rw [heq] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven
  have hscale : ∀ lam u v : ℝ, 0 < lam → 0 < u → u < v →
      intervalDensity a (lam * u) (lam * v) = intervalDensity a u v := by
    intro lam u v hlam hu huv
    have hvu_pos : 0 < v - u := sub_pos.mpr huv
    have hv_pos : 0 < v := lt_trans hu huv
    by_contra hne
    set δ := |(lam * v - lam * u) * intervalDensity a (lam * u) (lam * v) -
               (lam * v - lam * u) * intervalDensity a u v|
    have hδ_pos : 0 < δ := by
      have hfac : (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v) -
          (lam * v - lam * u) * intervalDensity a u v =
          lam * (v - u) * (intervalDensity a (lam * u) (lam * v) - intervalDensity a u v) := by ring
      dsimp only [δ]
      rw [hfac, abs_mul]
      exact mul_pos (abs_pos.mpr (by positivity)) (abs_pos.mpr (sub_ne_zero.mpr hne))
    set ε := min (lam / 2) (δ / (4 * (u + v + 1)))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hδ_pos (by positivity))
    obtain ⟨r, s, _, _, hlo, hhi⟩ := kronecker_density_pow_ratio hind32 (by linarith : 0 < lam) (by linarith : lam < lam + ε)
    set q := (3 : ℝ) ^ r / (2 : ℝ) ^ s
    have hq_pos : 0 < q := lt_trans hlam hlo
    have hq_diff : |q - lam| < ε := by rw [abs_lt]; constructor <;> linarith
    have hlip := intervalDensity_lip h01 h2 hv (by positivity : 0 < q * u)
      (mul_lt_mul_of_pos_left huv hq_pos) (by positivity : 0 < lam * u)
      (mul_lt_mul_of_pos_left huv hlam)
    rw [hrat r s u v hu huv] at hlip
    have hbd01 : |intervalDensity a u v| ≤ 1 := by
      have hlim := intervalAvg_tendsto_density h01 h2 hv hu huv
      have h0 : 0 ≤ intervalDensity a u v := by
        apply ge_of_tendsto hlim
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / (v - u))
        filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with k hk
        have h2k : 2 / (v - u) < (2 : ℝ) ^ k := by
          have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ ≤ k)
          linarith
        have hlt : ⌊u * (2 : ℝ) ^ k⌋₊ < ⌊v * (2 : ℝ) ^ k⌋₊ := by
          have h1 : 2 < (v - u) * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr huv), mul_comm] at h2k
          have hU : (⌊u * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
          have hV : v * (2 : ℝ) ^ k - 1 < (⌊v * (2 : ℝ) ^ k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (v * (2 : ℝ) ^ k)]
          exact_mod_cast (by linarith : (⌊u * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊v * (2 : ℝ) ^ k⌋₊ : ℝ))
        exact (intervalAvg_bounds h01 hlt).1
      have h1 : intervalDensity a u v ≤ 1 := by
        apply le_of_tendsto hlim
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / (v - u))
        filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with k hk
        have h2k : 2 / (v - u) < (2 : ℝ) ^ k := by
          have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
          have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ ≤ k)
          linarith
        have hlt : ⌊u * (2 : ℝ) ^ k⌋₊ < ⌊v * (2 : ℝ) ^ k⌋₊ := by
          have h1 : 2 < (v - u) * (2 : ℝ) ^ k := by rwa [div_lt_iff₀ (sub_pos.mpr huv), mul_comm] at h2k
          have hU : (⌊u * (2 : ℝ) ^ k⌋₊ : ℝ) ≤ u * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
          have hV : v * (2 : ℝ) ^ k - 1 < (⌊v * (2 : ℝ) ^ k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (v * (2 : ℝ) ^ k)]
          exact_mod_cast (by linarith : (⌊u * (2 : ℝ) ^ k⌋₊ : ℝ) < (⌊v * (2 : ℝ) ^ k⌋₊ : ℝ))
        exact (intervalAvg_bounds h01 hlt).2
      rw [abs_of_nonneg h0]; exact h1
    have hsplit : |(lam * v - lam * u) * intervalDensity a (lam * u) (lam * v) -
        (lam * v - lam * u) * intervalDensity a u v| ≤
        |(q * v - q * u) * intervalDensity a u v - (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v)| +
        |((q - lam) * (v - u)) * intervalDensity a u v| := by
      have heq : (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v) -
          (lam * v - lam * u) * intervalDensity a u v =
          -((q * v - q * u) * intervalDensity a u v - (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v)) +
          ((q - lam) * (v - u)) * intervalDensity a u v := by ring
      rw [heq]
      calc |-((q * v - q * u) * intervalDensity a u v - (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v)) +
            ((q - lam) * (v - u)) * intervalDensity a u v|
          ≤ |-((q * v - q * u) * intervalDensity a u v - (lam * v - lam * u) * intervalDensity a (lam * u) (lam * v))| +
            |((q - lam) * (v - u)) * intervalDensity a u v| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hterm1 : |q * u - lam * u| + |q * v - lam * v| ≤ ε * (u + v) := by
      have h1 : |q * u - lam * u| = |q - lam| * u := by
        rw [show q * u - lam * u = (q - lam) * u by ring, abs_mul, abs_of_pos hu]
      have h2' : |q * v - lam * v| = |q - lam| * v := by
        rw [show q * v - lam * v = (q - lam) * v by ring, abs_mul, abs_of_pos (lt_trans hu huv)]
      rw [h1, h2']; nlinarith
    have hterm2 : |((q - lam) * (v - u)) * intervalDensity a u v| ≤ ε * (u + v) := by
      rw [abs_mul, abs_mul, abs_of_pos hvu_pos]
      have : |q - lam| * (v - u) * |intervalDensity a u v| ≤ |q - lam| * (v - u) * 1 :=
        mul_le_mul_of_nonneg_left hbd01 (mul_nonneg (abs_nonneg _) (le_of_lt hvu_pos))
      nlinarith
    have hε_le : ε ≤ δ / (4 * (u + v + 1)) := min_le_right _ _
    have hε_mul : 2 * ε * (u + v) < δ := by
      have hpos : (0 : ℝ) < 4 * (u + v + 1) := by positivity
      have h1 : ε * (4 * (u + v + 1)) ≤ δ := (le_div_iff₀ hpos).mp hε_le
      nlinarith
    have : δ ≤ 2 * ε * (u + v) := by linarith
    linarith
  -- Step 3: μ(1, t^n) = μ(1, t) for all t > 1 and n ≥ 1
  have hpow_int : ∀ (t : ℝ), 1 < t → ∀ n : ℕ, 1 ≤ n →
      intervalDensity a 1 (t ^ n) = intervalDensity a 1 t := by
    intro t ht n hn
    have hsum : ∀ m : ℕ, 1 ≤ m →
        (t ^ m - 1) * intervalDensity a 1 (t ^ m) = (t ^ m - 1) * intervalDensity a 1 t := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm1 : 1 ≤ m := by omega
          have htm_gt : 1 < t ^ m := one_lt_pow₀ ht hm0
          have htm1_gt : t ^ m < t ^ (m + 1) := by
            rw [pow_succ]; nlinarith
          have hadd := intervalDensity_add h01 h2 hv zero_lt_one htm_gt htm1_gt
          have hsc : intervalDensity a (t ^ m) (t ^ (m + 1)) = intervalDensity a 1 t := by
            have := hscale (t ^ m) 1 t (by positivity) zero_lt_one ht
            simpa [pow_succ, mul_one] using this
          rw [hadd, ih hm1, hsc]
          ring
    have htn_gt : 1 < t ^ n := one_lt_pow₀ ht (by omega)
    exact mul_left_cancel₀ (sub_ne_zero.mpr htn_gt.ne') (hsum n hn)
  -- Step 4: μ(1, 2^(p/q)) = μ(1, 2) for all p, q ≥ 1
  have hrat_pow : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      intervalDensity a 1 ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ))) = intervalDensity a 1 2 := by
    intro p q hp hq
    set t : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))
    have ht_gt : 1 < t := Real.one_lt_rpow (by norm_num) (by positivity)
    have htq : t ^ q = 2 := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [one_div_mul_cancel hqne, Real.rpow_one]
    have htp : t ^ p = (2 : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div]
    calc intervalDensity a 1 ((2 : ℝ) ^ ((p : ℝ) / (q : ℝ)))
        = intervalDensity a 1 (t ^ p) := by rw [htp]
      _ = intervalDensity a 1 t := hpow_int t ht_gt p hp
      _ = intervalDensity a 1 (t ^ q) := (hpow_int t ht_gt q hq).symm
      _ = intervalDensity a 1 2 := by rw [htq]
  -- Step 5: μ(1, s) = μ(1, 2) for ALL s > 1 by continuity
  have hones : ∀ s : ℝ, 1 < s → intervalDensity a 1 s = intervalDensity a 1 2 := by
    intro s hs
    by_contra hne
    set δ := |(s - 1) * intervalDensity a 1 s - (s - 1) * intervalDensity a 1 2|
    have hδ_pos : 0 < δ := by
      have hfac : (s - 1) * intervalDensity a 1 s - (s - 1) * intervalDensity a 1 2 =
          (s - 1) * (intervalDensity a 1 s - intervalDensity a 1 2) := by ring
      dsimp only [δ]
      rw [hfac, abs_mul]
      exact mul_pos (abs_pos.mpr (sub_pos.mpr hs).ne') (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogs_pos : 0 < Real.log s := Real.log_pos hs
    set x := Real.log s / Real.log 2
    have hx_pos : 0 < x := div_pos hlogs_pos hlog2_pos
    -- Choose q large enough that 2^(⌈q x⌉ / q) - s < δ / 4
    have htend_r : Tendsto (fun q : ℕ => (2 : ℝ) ^ (((Nat.ceil ((q + 1 : ℕ) * x) : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)))
        atTop (nhds s) := by
      have hexp_tend : Tendsto (fun q : ℕ => ((Nat.ceil ((q + 1 : ℕ) * x) : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ))
          atTop (nhds x) := by
        have hlow : ∀ q : ℕ, x ≤ ((Nat.ceil ((q + 1 : ℕ) * x) : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
          intro q
          rw [le_div_iff₀ (by positivity)]
          have := Nat.le_ceil (((q + 1 : ℕ) : ℝ) * x)
          linarith
        have hhi : ∀ q : ℕ, ((Nat.ceil ((q + 1 : ℕ) * x) : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) ≤
            x + 1 / ((q + 1 : ℕ) : ℝ) := by
          intro q
          rw [div_le_iff₀ (by positivity)]
          have hlt := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (q + 1)) (le_of_lt hx_pos))
          have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have : (x + 1 / ((q + 1 : ℕ) : ℝ)) * ((q + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * x + 1 := by
            field_simp [hne]
          linarith
        have ht_hi : Tendsto (fun q : ℕ => x + 1 / ((q + 1 : ℕ) : ℝ)) atTop (nhds x) := by
          have hadd : Tendsto (fun q : ℕ => x + 1 / ((q : ℝ) + 1)) atTop (nhds (x + 0)) :=
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [add_zero] at hadd
          exact hadd.congr (fun q => by push_cast; rfl)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_hi hlow hhi
      have hcont : ContinuousAt (fun y : ℝ => (2 : ℝ) ^ y) x :=
        Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)
      have hcomp := hcont.tendsto.comp hexp_tend
      have h2x : (2 : ℝ) ^ x = s := by
        dsimp only [x]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2_pos.ne',
            Real.exp_log (lt_trans zero_lt_one hs)]
      rwa [h2x] at hcomp
    obtain ⟨q₀, hq₀⟩ := (Metric.tendsto_atTop.mp htend_r) (δ / 4) (by linarith)
    set q := q₀ + 1
    set p := Nat.ceil ((q : ℝ) * x)
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil : (q : ℝ) * x ≤ (p : ℝ) := Nat.le_ceil ((q : ℝ) * x)
      rw [h0, Nat.cast_zero] at hceil
      have : (0 : ℝ) < (q : ℝ) * x := by positivity
      linarith)
    set s' := (2 : ℝ) ^ ((p : ℝ) / (q : ℝ))
    have hs'_gt : 1 < s' := Real.one_lt_rpow (by norm_num) (by positivity)
    have hs'_dist : |s' - s| < δ / 4 := by
      have := hq₀ q₀ (le_refl q₀)
      rwa [Real.dist_eq] at this
    have hlip := intervalDensity_lip h01 h2 hv zero_lt_one hs'_gt zero_lt_one hs
    rw [hrat_pow p q hp1 (by omega), sub_self, abs_zero, zero_add] at hlip
    have hbd12 : |intervalDensity a 1 2| ≤ 1 := by
      have hlim := intervalAvg_tendsto_density h01 h2 hv zero_lt_one (by norm_num : (1 : ℝ) < 2)
      have h0 : 0 ≤ intervalDensity a 1 2 := ge_of_tendsto hlim
        (Filter.eventually_atTop.mpr ⟨1, fun k hk => (intervalAvg_bounds h01 (by
          have : ⌊(1 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ k := by simp; exact_mod_cast Nat.floor_natCast (2 ^ k)
          have h2' : ⌊(2 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ (k + 1) := by
            rw [← pow_succ']; exact_mod_cast Nat.floor_natCast (2 ^ (k + 1))
          rw [this, h2']; exact Nat.pow_lt_pow_right (by decide) (by omega))).1⟩)
      have h1 : intervalDensity a 1 2 ≤ 1 := le_of_tendsto hlim
        (Filter.eventually_atTop.mpr ⟨1, fun k hk => (intervalAvg_bounds h01 (by
          have : ⌊(1 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ k := by simp; exact_mod_cast Nat.floor_natCast (2 ^ k)
          have h2' : ⌊(2 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ (k + 1) := by
            rw [← pow_succ']; exact_mod_cast Nat.floor_natCast (2 ^ (k + 1))
          rw [this, h2']; exact Nat.pow_lt_pow_right (by decide) (by omega))).2⟩)
      rw [abs_of_nonneg h0]; exact h1
    have hsplit : δ ≤ |(s' - 1) * intervalDensity a 1 2 - (s - 1) * intervalDensity a 1 s| +
        |(s' - s) * intervalDensity a 1 2| := by
      dsimp only [δ]
      have heq : (s - 1) * intervalDensity a 1 s - (s - 1) * intervalDensity a 1 2 =
          -((s' - 1) * intervalDensity a 1 2 - (s - 1) * intervalDensity a 1 s) +
          (s' - s) * intervalDensity a 1 2 := by ring
      rw [heq]
      calc |-((s' - 1) * intervalDensity a 1 2 - (s - 1) * intervalDensity a 1 s) +
            (s' - s) * intervalDensity a 1 2|
          ≤ |-((s' - 1) * intervalDensity a 1 2 - (s - 1) * intervalDensity a 1 s)| +
            |(s' - s) * intervalDensity a 1 2| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hmul1 : |(s' - s) * intervalDensity a 1 2| ≤ |s' - s| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hbd12
    linarith
  -- Step 6: μ(α, β) = μ(1, β / α) = μ(1, 2)
  have hba_gt : 1 < β / α := (one_lt_div hα).mpr hαβ
  have hsc := hscale α 1 (β / α) hα zero_lt_one hba_gt
  rw [mul_one, mul_div_cancel₀ _ hα.ne'] at hsc
  rw [hsc, hones (β / α) hba_gt]

/-- Elementary dyadic-block `L^1` telescoping inequality:
`(1 / 2^k) * ∑_{m ∈ [2^k, 2^{k+1})} |a(m) - a(m / 2^{k - k₀})| ≤ ∑_{r ∈ [k₀, k)} v(r + 1)`. -/
private lemma dyadic_block_l1_approx {a : ℕ → ℕ}
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n) (k₀ : ℕ) :
    ∀ d : ℕ,
      (∑ m ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
          |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)|) / (2 : ℝ) ^ (k₀ + d) ≤
        ∑ r ∈ Finset.range d, dyadicShellVar a (k₀ + r + 1)
  | 0 => by simp
  | d + 1 => by
    have ih := dyadic_block_l1_approx h2 k₀ d
    rw [Finset.sum_range_succ]
    have hpow1 : 2 ^ (k₀ + (d + 1)) = 2 * 2 ^ (k₀ + d) := by
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, pow_succ']
    have hpow2 : 2 ^ (k₀ + (d + 1) + 1) = 2 * 2 ^ (k₀ + d + 1) := by
      rw [show k₀ + (d + 1) + 1 = (k₀ + d + 1) + 1 by omega, pow_succ']
    rw [hpow1, hpow2, sum_Ico_two_mul]
    have hpt : ∀ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
        |(a (2 * n) : ℝ) - (a (2 * n / 2 ^ (d + 1)) : ℝ)| +
        |(a (2 * n + 1) : ℝ) - (a ((2 * n + 1) / 2 ^ (d + 1)) : ℝ)| ≤
          2 * |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| + |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow (k₀ + d) 2 (by decide)) (Finset.mem_Ico.mp hn).1
      have hdiv0 : 2 * n / 2 ^ (d + 1) = n / 2 ^ d := by
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      have hdiv1 : (2 * n + 1) / 2 ^ (d + 1) = n / 2 ^ d := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : (2 * n + 1) / 2 = n := by omega
        rw [this]
      rw [hdiv0, hdiv1, h2 n hn1]
      have htri : |(a (2 * n + 1) : ℝ) - (a (n / 2 ^ d) : ℝ)| ≤
          |(a (2 * n + 1) : ℝ) - (a n : ℝ)| + |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| := by
        calc |(a (2 * n + 1) : ℝ) - (a (n / 2 ^ d) : ℝ)|
            = |((a (2 * n + 1) : ℝ) - (a n : ℝ)) + ((a n : ℝ) - (a (n / 2 ^ d) : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    have hsum_le : ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
          (|(a (2 * n) : ℝ) - (a (2 * n / 2 ^ (d + 1)) : ℝ)| +
           |(a (2 * n + 1) : ℝ) - (a ((2 * n + 1) / 2 ^ (d + 1)) : ℝ)|) ≤
        2 * ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)), |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| +
        intervalVar a (2 ^ (k₀ + d + 1)) (2 ^ (k₀ + d + 2)) := by
      calc _ ≤ ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
              (2 * |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| + |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)|) :=
            Finset.sum_le_sum hpt
        _ = 2 * ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)), |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| +
            ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)), |(a (2 * n + 1) : ℝ) - (a (2 * n) : ℝ)| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            unfold intervalVar
            have ha1 : 2 ^ (k₀ + d + 1) = 2 * 2 ^ (k₀ + d) := by rw [pow_succ']
            have ha2 : 2 ^ (k₀ + d + 2) = 2 * 2 ^ (k₀ + d + 1) := by rw [pow_succ']
            conv_rhs => rw [ha1, ha2, sum_Ico_two_mul]
            apply Finset.sum_le_sum; intro n _
            linarith [abs_nonneg ((a (2 * n + 2) : ℝ) - (a (2 * n + 1) : ℝ))]
    have hden_eq : (2 : ℝ) ^ (k₀ + (d + 1)) = 2 * (2 : ℝ) ^ (k₀ + d) := by
      rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega, pow_succ']
    calc (∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
            (|(a (2 * n) : ℝ) - (a (2 * n / 2 ^ (d + 1)) : ℝ)| +
             |(a (2 * n + 1) : ℝ) - (a ((2 * n + 1) / 2 ^ (d + 1)) : ℝ)|)) / (2 : ℝ) ^ (k₀ + (d + 1))
        ≤ (2 * ∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)), |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)| +
            intervalVar a (2 ^ (k₀ + d + 1)) (2 ^ (k₀ + d + 2))) / (2 : ℝ) ^ (k₀ + (d + 1)) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (∑ n ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)), |(a n : ℝ) - (a (n / 2 ^ d) : ℝ)|) /
            (2 : ℝ) ^ (k₀ + d) + dyadicShellVar a (k₀ + d + 1) := by
          unfold dyadicShellVar
          rw [add_div, show k₀ + (d + 1) = k₀ + d + 1 by omega]
          congr 1
          rw [show (2 : ℝ) ^ (k₀ + d + 1) = 2 * (2 : ℝ) ^ (k₀ + d) by rw [pow_succ']]
          have hne : (2 : ℝ) ^ (k₀ + d) ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ ∑ r ∈ Finset.range d, dyadicShellVar a (k₀ + r + 1) + dyadicShellVar a (k₀ + d + 1) := by
          linarith

/-- Helper: vanishing dyadic-shell averages force natural density `0`. -/
private lemma density_zero_of_shell_avg_tendsto_zero {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le1 : ∀ n, f n ≤ 1)
    (hshell : Tendsto (fun k : ℕ => (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m) / (2 : ℝ) ^ k)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.Icc 1 N, f m) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hshell) (ε / 4) (by linarith)
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((2 : ℝ) ^ k₁ * 4 / ε)
  set K₀ := max k₁ k₂
  refine ⟨2 ^ K₀, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.one_le_pow K₀ 2 (by decide)) hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun m _ => hf_nn m)) (Nat.cast_nonneg N))]
  set K := Nat.log 2 N
  have hK_ge : K₀ ≤ K := by
    have := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by decide) K₀] at this
  have h2K_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hcover : Finset.Icc 1 N ⊆ Finset.Ico 1 (2 ^ (K + 1)) := by
    intro m hm; simp only [Finset.mem_Icc, Finset.mem_Ico] at hm ⊢; omega
  have hsum_shells : ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), f m =
      ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
    induction (K + 1) with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_Ico_consecutive f (Nat.one_le_pow M 2 (by decide))
        (Nat.pow_le_pow_right (by decide) (by omega))).symm
  have htot : ∑ m ∈ Finset.Icc 1 N, f m ≤
      (2 : ℝ) ^ k₁ + (ε / 4) * (2 : ℝ) ^ (K + 1) := by
    calc ∑ m ∈ Finset.Icc 1 N, f m
        ≤ ∑ m ∈ Finset.Ico 1 (2 ^ (K + 1)), f m :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun m _ _ => hf_nn m)
      _ = ∑ k ∈ Finset.range (K + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := hsum_shells
      _ = ∑ k ∈ Finset.range k₁, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m +
          ∑ k ∈ Finset.Ico k₁ (K + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
          have hle : k₁ ≤ K + 1 := by omega
          have := Finset.sum_Ico_consecutive (fun k => ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m)
            (Nat.zero_le k₁) hle
          simpa [Nat.Ico_zero_eq_range] using this.symm
      _ ≤ (2 : ℝ) ^ k₁ + (ε / 4) * (2 : ℝ) ^ (K + 1) := by
          have hhead : ∑ k ∈ Finset.range k₁, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤ (2 : ℝ) ^ k₁ := by
            have h1 : ∀ k, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤ (2 : ℝ) ^ k := by
              intro k
              calc ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m
                  ≤ ∑ _m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (1 : ℝ) := Finset.sum_le_sum (fun m _ => hf_le1 m)
                _ = ((2 ^ (k + 1) - 2 ^ k : ℕ) : ℝ) := by simp
                _ = (2 : ℝ) ^ k := by
                    have : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ']; omega
                    rw [this]; push_cast; rfl
            calc ∑ k ∈ Finset.range k₁, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m
                ≤ ∑ k ∈ Finset.range k₁, (2 : ℝ) ^ k := Finset.sum_le_sum (fun k _ => h1 k)
              _ = (2 : ℝ) ^ k₁ - 1 := by
                  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
              _ ≤ (2 : ℝ) ^ k₁ := by linarith
          have htail : ∑ k ∈ Finset.Ico k₁ (K + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤
              (ε / 4) * (2 : ℝ) ^ (K + 1) := by
            calc ∑ k ∈ Finset.Ico k₁ (K + 1), ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m
                ≤ ∑ k ∈ Finset.Ico k₁ (K + 1), (ε / 4) * (2 : ℝ) ^ k := by
                  apply Finset.sum_le_sum
                  intro k hk
                  have hk_ge : k₁ ≤ k := (Finset.mem_Ico.mp hk).1
                  have hdk := hk₁ k hk_ge
                  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun m _ => hf_nn m)) (by positivity))] at hdk
                  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hdk
                  linarith
              _ = (ε / 4) * ∑ k ∈ Finset.Ico k₁ (K + 1), (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
              _ ≤ (ε / 4) * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ k := by
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
                  · intro k _ _; positivity
              _ = (ε / 4) * ((2 : ℝ) ^ (K + 1) - 1) := by
                  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
              _ ≤ (ε / 4) * (2 : ℝ) ^ (K + 1) := by nlinarith
          linarith
  have hN_ge : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast h2K_le
  have hhead_small : (2 : ℝ) ^ k₁ / (2 : ℝ) ^ K < ε / 4 := by
    have hK2 : (k₂ : ℝ) < (2 : ℝ) ^ K := by
      have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_pow_self (by decide : 1 < 2)
      have h2' : (k₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : k₂ ≤ K)
      linarith
    have : (2 : ℝ) ^ k₁ * 4 / ε < (2 : ℝ) ^ K := lt_trans hk₂ hK2
    rw [div_lt_iff₀ hε] at this
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    linarith
  calc (∑ m ∈ Finset.Icc 1 N, f m) / (N : ℝ)
      ≤ ((2 : ℝ) ^ k₁ + (ε / 4) * (2 : ℝ) ^ (K + 1)) / (2 : ℝ) ^ K :=
        div_le_div₀ (by positivity) htot (by positivity) hN_ge
    _ = (2 : ℝ) ^ k₁ / (2 : ℝ) ^ K + ε / 2 := by
        rw [add_div, pow_succ]
        have hne : (2 : ℝ) ^ K ≠ 0 := by positivity
        field_simp [hne]; ring
    _ < ε := by linarith

/-- **Theorem 7 (Moonshot #9) — Zero-Complex-Analysis Harmonic-Boundary Rigidity:**
For ANY binary function `a : ℕ → ℕ` (`∀ n, a n = 0 ∨ a n = 1`) satisfying
`∀ n ≥ 1, a (2 * n) = a n` and `∀ n ≥ 1, a (2 * n + 1) = a (3 * n + c)` (`c = 1 ∨ c = 2`):
If `∑_{n ≥ 1} |a(n + 1) - a(n)| / n < ∞`, then EITHER `{n | a n = 1}` has natural density `0`
OR `{n | a n = 0}` has natural density `0`! -/
theorem finite_harmonic_boundary_forces_trivial_density
    (a : ℕ → ℕ) {c : ℕ} (hc : c = 1 ∨ c = 2)
    (h01 : ∀ n, a n = 0 ∨ a n = 1)
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (h3 : ∀ n, 1 ≤ n → a (2 * n + 1) = a (3 * n + c))
    (hsum : Summable (harmonicBoundary a)) :
    HasNaturalDensityZero {n : ℕ | a n = 1} ∨ HasNaturalDensityZero {n : ℕ | a n = 0} := by
  have hv := summable_dyadicShellVar hsum
  set p := intervalDensity a 1 2
  -- Shell average D(k) = intervalAvg a (2^k) (2^{k+1}) tends to p
  have hD_tend : Tendsto (fun k : ℕ => intervalAvg a (2 ^ k) (2 ^ (k + 1))) atTop (nhds p) := by
    have h := intervalAvg_tendsto_density h01 h2 hv zero_lt_one (by norm_num : (1 : ℝ) < 2)
    refine h.congr (fun k => ?_)
    have h1 : ⌊(1 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ k := by
      rw [one_mul]; exact_mod_cast Nat.floor_natCast (2 ^ k)
    have h2' : ⌊(2 : ℝ) * (2 : ℝ) ^ k⌋₊ = 2 ^ (k + 1) := by
      rw [← pow_succ']; exact_mod_cast Nat.floor_natCast (2 ^ (k + 1))
    rw [h1, h2']
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := by
    refine ⟨ge_of_tendsto hD_tend (Filter.eventually_atTop.mpr ⟨0, fun k _ =>
      (intervalAvg_bounds h01 (Nat.pow_lt_pow_right (by decide) (by omega))).1⟩),
      le_of_tendsto hD_tend (Filter.eventually_atTop.mpr ⟨0, fun k _ =>
        (intervalAvg_bounds h01 (Nat.pow_lt_pow_right (by decide) (by omega))).2⟩)⟩
  -- For EVERY fixed k₀, pass d → ∞ in dyadic_block_l1_approx to get (1 - D(k₀)) * p + D(k₀) * (1 - p) ≤ tailVar k₀
  have hineq_k0 : ∀ k₀ : ℕ,
      (1 - intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1))) * p +
      intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1)) * (1 - p) ≤
        ∑' j, dyadicShellVar a (k₀ + 1 + j) := by
    intro k₀
    -- Rewrite the d-th dyadic-block L^1 average as an average over j ∈ [2^k₀, 2^{k₀+1})
    have hblock_eq : ∀ d : ℕ,
        (∑ m ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
            |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)|) / (2 : ℝ) ^ (k₀ + d) =
        (∑ j ∈ Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1)),
            if a j = 0 then intervalAvg a (j * 2 ^ d) ((j + 1) * 2 ^ d)
            else 1 - intervalAvg a (j * 2 ^ d) ((j + 1) * 2 ^ d)) / (2 : ℝ) ^ k₀ := by
      intro d
      -- Decompose Ico (2^{k₀+d}) (2^{k₀+d+1}) into disjoint blocks [j*2^d, (j+1)*2^d)
      have hdecomp : ∀ (s len : ℕ),
          ∑ m ∈ Finset.Ico (s * 2 ^ d) ((s + len) * 2 ^ d), |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)| =
          ∑ j ∈ Finset.Ico s (s + len), ∑ m ∈ Finset.Ico (j * 2 ^ d) ((j + 1) * 2 ^ d),
            |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)| := by
        intro s len
        induction len with
        | zero => simp
        | succ len ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : s ≤ s + len), ← ih]
          exact (Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
            (Nat.mul_le_mul_right _ (by omega))).symm
      have h1 : 2 ^ (k₀ + d) = 2 ^ k₀ * 2 ^ d := pow_add 2 k₀ d
      have h2' : 2 ^ (k₀ + d + 1) = (2 ^ k₀ + 2 ^ k₀) * 2 ^ d := by
        rw [show k₀ + d + 1 = (k₀ + 1) + d by omega, pow_add, pow_succ', two_mul]
      have h2k0 : 2 ^ (k₀ + 1) = 2 ^ k₀ + 2 ^ k₀ := by rw [pow_succ', two_mul]
      rw [h1, h2', h2k0, hdecomp (2 ^ k₀) (2 ^ k₀)]
      have hpow_div : (2 : ℝ) ^ (k₀ + d) = (2 : ℝ) ^ d * (2 : ℝ) ^ k₀ := by
        rw [pow_add, mul_comm]
      rw [hpow_div, ← div_div, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have hlen : (j + 1) * 2 ^ d - j * 2 ^ d = 2 ^ d := by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      have hblock_val : ∀ m ∈ Finset.Ico (j * 2 ^ d) ((j + 1) * 2 ^ d), m / 2 ^ d = j := by
        intro m hm
        simp only [Finset.mem_Ico] at hm
        have h2d_pos : 0 < 2 ^ d := by positivity
        have hlo : j ≤ m / 2 ^ d := (Nat.le_div_iff_mul_le h2d_pos).mpr hm.1
        have hhi : m / 2 ^ d < j + 1 := (Nat.div_lt_iff_lt_mul h2d_pos).mpr hm.2
        omega
      rcases h01 j with hj0 | hj1
      · simp only [hj0, ↓reduceIte, intervalAvg, hlen]
        congr 1
        · apply Finset.sum_congr rfl
          intro m hm
          rw [hblock_val m hm, hj0]
          simp only [Nat.cast_zero, sub_zero]
          exact abs_of_nonneg (Nat.cast_nonneg (a m))
        · push_cast; rfl
      · simp only [hj1, one_ne_zero, ↓reduceIte, intervalAvg, hlen]
        have h2d_ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
        have hsum1 : ∑ m ∈ Finset.Ico (j * 2 ^ d) ((j + 1) * 2 ^ d), |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)| =
            ((2 ^ d : ℕ) : ℝ) - ∑ m ∈ Finset.Ico (j * 2 ^ d) ((j + 1) * 2 ^ d), (a m : ℝ) := by
          have hconst : ∑ _m ∈ Finset.Ico (j * 2 ^ d) ((j + 1) * 2 ^ d), (1 : ℝ) = ((2 ^ d : ℕ) : ℝ) := by
            simp [hlen]
          rw [← hconst, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro m hm
          rw [hblock_val m hm, hj1]
          rcases h01 m with hm' | hm' <;> simp [hm']
        rw [hsum1, sub_div]
        have hpow_cast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
        rw [hpow_cast, div_self (by positivity)]
    -- Each block j ∈ [2^{k₀}, 2^{k₀+1}) has intervalAvg a (j * 2^d) ((j+1) * 2^d) → μ(j, j+1) = p
    have hblock_tend : ∀ j ∈ Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1)),
        Tendsto (fun d : ℕ => intervalAvg a (j * 2 ^ d) ((j + 1) * 2 ^ d)) atTop (nhds p) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have : 1 ≤ j := le_trans (Nat.one_le_pow k₀ 2 (by decide)) (Finset.mem_Ico.mp hj).1
        exact_mod_cast this
      have hj_lt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
      have hlim := intervalAvg_tendsto_density h01 h2 hv hj_pos hj_lt
      rw [intervalDensity_const hc h01 h2 h3 hv hj_pos hj_lt] at hlim
      refine hlim.congr (fun d => ?_)
      have h1 : ⌊(j : ℝ) * (2 : ℝ) ^ d⌋₊ = j * 2 ^ d := by
        exact_mod_cast Nat.floor_natCast (j * 2 ^ d)
      have h2' : ⌊((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d⌋₊ = (j + 1) * 2 ^ d := by
        exact_mod_cast Nat.floor_natCast ((j + 1) * 2 ^ d)
      rw [h1, h2']
    have hsum_tend : Tendsto (fun d : ℕ =>
        (∑ j ∈ Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1)),
          if a j = 0 then intervalAvg a (j * 2 ^ d) ((j + 1) * 2 ^ d)
          else 1 - intervalAvg a (j * 2 ^ d) ((j + 1) * 2 ^ d)) / (2 : ℝ) ^ k₀)
        atTop (nhds ((∑ j ∈ Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1)),
          if a j = 0 then p else 1 - p) / (2 : ℝ) ^ k₀)) := by
      apply Tendsto.div_const
      apply tendsto_finset_sum_real
      intro j hj
      by_cases h0 : a j = 0
      · simp only [h0, ↓reduceIte]; exact hblock_tend j hj
      · simp only [h0, ↓reduceIte]; exact tendsto_const_nhds.sub (hblock_tend j hj)
    have hlim_eq : (∑ j ∈ Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1)),
          if a j = 0 then p else 1 - p) / (2 : ℝ) ^ k₀ =
        (1 - intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1))) * p +
        intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1)) * (1 - p) := by
      set S := Finset.Ico (2 ^ k₀) (2 ^ (k₀ + 1))
      have hcardS : (S.card : ℝ) = (2 : ℝ) ^ k₀ := by
        have hnat : S.card = 2 ^ k₀ := by
          simp only [S, Nat.card_Ico]; rw [pow_succ']; omega
        rw [hnat]; push_cast; rfl
      have hpt : ∀ j ∈ S, (if a j = 0 then p else 1 - p) = (1 - (a j : ℝ)) * p + (a j : ℝ) * (1 - p) := by
        intro j _; rcases h01 j with h | h <;> simp [h]
      have hsum_eq : ∑ j ∈ S, (if a j = 0 then p else 1 - p) =
          ((2 : ℝ) ^ k₀ - ∑ j ∈ S, (a j : ℝ)) * p + (∑ j ∈ S, (a j : ℝ)) * (1 - p) := by
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]
      have havg_eq : intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1)) = (∑ j ∈ S, (a j : ℝ)) / (2 : ℝ) ^ k₀ := by
        unfold intervalAvg
        have hsub : 2 ^ (k₀ + 1) - 2 ^ k₀ = 2 ^ k₀ := by rw [pow_succ']; omega
        rw [hsub]; push_cast; rfl
      rw [hsum_eq, havg_eq]
      have hne : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
      field_simp [hne]
    rw [hlim_eq] at hsum_tend
    apply le_of_tendsto hsum_tend
    filter_upwards [Filter.eventually_ge_atTop 0] with d _
    rw [← hblock_eq d]
    calc (∑ m ∈ Finset.Ico (2 ^ (k₀ + d)) (2 ^ (k₀ + d + 1)),
            |(a m : ℝ) - (a (m / 2 ^ d) : ℝ)|) / (2 : ℝ) ^ (k₀ + d)
        ≤ ∑ r ∈ Finset.range d, dyadicShellVar a (k₀ + r + 1) := dyadic_block_l1_approx h2 k₀ d
      _ = ∑ r ∈ Finset.range d, dyadicShellVar a (k₀ + 1 + r) := by
          apply Finset.sum_congr rfl; intro r _; congr 1; omega
      _ ≤ ∑' j, dyadicShellVar a (k₀ + 1 + j) := by
          have hv_shift : Summable (fun j => dyadicShellVar a (k₀ + 1 + j)) :=
            ((summable_nat_add_iff (k₀ + 1)).mpr hv).congr (fun j => by congr 1; omega)
          exact hv_shift.sum_le_tsum (Finset.range d) (fun j _ => dyadicShellVar_nonneg a _)
  -- Pass k₀ → ∞: 2 * p * (1 - p) ≤ 0, so p = 0 or p = 1!
  have h2p : 2 * p * (1 - p) ≤ 0 := by
    have hlhs : Tendsto (fun k₀ : ℕ =>
        (1 - intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1))) * p +
        intervalAvg a (2 ^ k₀) (2 ^ (k₀ + 1)) * (1 - p))
        atTop (nhds ((1 - p) * p + p * (1 - p))) :=
      ((tendsto_const_nhds.sub hD_tend).mul_const p).add (hD_tend.mul_const (1 - p))
    have hle := le_of_tendsto_of_tendsto' hlhs (tailVar_tendsto_zero hv) hineq_k0
    linarith
  have hp01 : p = 0 ∨ p = 1 := by
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · right
      have hp_pos : 0 < p := lt_of_le_of_ne hp_bounds.1 (Ne.symm hp0)
      nlinarith
  rcases hp01 with hp0 | hp1
  · left
    unfold HasNaturalDensityZero
    rw [hp0] at hD_tend
    have hD_simp : Tendsto (fun k : ℕ => (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (a m : ℝ)) / (2 : ℝ) ^ k)
        atTop (nhds 0) := by
      refine hD_tend.congr (fun k => ?_)
      unfold intervalAvg
      rw [show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ']; omega]
      push_cast; rfl
    have hnat := density_zero_of_shell_avg_tendsto_zero
      (fun n => Nat.cast_nonneg _) (fun n => by rcases h01 n with h | h <;> simp [h]) hD_simp
    refine hnat.congr (fun N => ?_)
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro m _; rcases h01 m with h | h <;> simp [h]
  · right
    unfold HasNaturalDensityZero
    rw [hp1] at hD_tend
    have hD_comp : Tendsto (fun k : ℕ => (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (1 - (a m : ℝ))) / (2 : ℝ) ^ k)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 - intervalAvg a (2 ^ k) (2 ^ (k + 1))) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub hD_tend
      rw [sub_self] at h1
      refine h1.congr (fun k => ?_)
      unfold intervalAvg
      rw [show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ']; omega,
          Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
          show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ']; omega, nsmul_eq_mul, mul_one]
      have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      rw [hcast, sub_div, div_self (by positivity)]
    have hnat := density_zero_of_shell_avg_tendsto_zero
      (fun n => by rcases h01 n with h | h <;> simp [h])
      (fun n => by rcases h01 n with h | h <;> simp [h]) hD_comp
    refine hnat.congr (fun N => ?_)
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro m _; rcases h01 m with h | h <;> simp [h]

/-- **General Two-Basin Infinite Harmonic Boundary Theorem:**
If a `{0, 1}`-valued Collatz-invariant indicator has positive lower natural density for BOTH
color classes, its harmonic boundary MUST diverge! -/
theorem two_pos_density_colors_infinite_harmonic_boundary
    (a : ℕ → ℕ) {c : ℕ} (hc : c = 1 ∨ c = 2)
    (h01 : ∀ n, a n = 0 ∨ a n = 1)
    (h2 : ∀ n, 1 ≤ n → a (2 * n) = a n)
    (h3 : ∀ n, 1 ≤ n → a (2 * n + 1) = a (3 * n + c))
    (hpos1 : HasPosLowerDensity {n : ℕ | a n = 1})
    (hpos0 : HasPosLowerDensity {n : ℕ | a n = 0}) :
    ¬ Summable (harmonicBoundary a) := by
  intro hsum
  rcases finite_harmonic_boundary_forces_trivial_density a hc h01 h2 h3 hsum with h0 | h0
  · exact not_hasPosLowerDensity_of_densityZero h0 hpos1
  · exact not_hasPosLowerDensity_of_densityZero h0 hpos0

/-! ### Direct Bridge to Frozen `Collatz.Conjecture` & `3n - 1` Contrast -/

/-- Predecessor basin `{n | ∃ k, Collatz.iter k n = m}` on frozen `Collatz.iter`. -/
def collatzPredBasin (m : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, Collatz.iter k n = m}

/-- Indicator of `Basin(1)` on frozen `Collatz.iter`. -/
noncomputable def basinOneInd (n : ℕ) : ℕ :=
  if n ∈ collatzPredBasin 1 then 1 else 0

/-- Clean explicit hypothesis: every `m > 0` with `3 ∤ m` has positive lower predecessor density. -/
def HasPosPredLowerDensity : Prop :=
  ∀ m : ℕ, 0 < m → ¬ (3 ∣ m) → HasPosLowerDensity (collatzPredBasin m)

private lemma collatz_iter_add (a b n : ℕ) :
    Collatz.iter (a + b) n = Collatz.iter b (Collatz.iter a n) := by
  induction a generalizing n with
  | zero => simp [Collatz.iter]
  | succ a ih => rw [Nat.succ_add, Collatz.iter, ih, Collatz.iter]

private lemma collatz_iter_one_reaches_one (k : ℕ) : Collatz.iter k 1 ∈ collatzPredBasin 1 := by
  have hmod : ∀ m : ℕ, Collatz.iter m 1 = 1 ∨ Collatz.iter m 1 = 4 ∨ Collatz.iter m 1 = 2 := by
    intro m
    induction m with
    | zero => left; rfl
    | succ m ih =>
      rw [show m + 1 = m + 1 from rfl]
      have hstep : Collatz.iter (m + 1) 1 = Collatz.step (Collatz.iter m 1) := by
        rw [show m + 1 = m + 1 from rfl, collatz_iter_add m 1 1]; rfl
      rw [hstep]
      rcases ih with h | h | h
      · right; left; rw [h]; decide
      · right; right; rw [h]; decide
      · left; rw [h]; decide
  rcases hmod k with h | h | h
  · exact ⟨0, by rw [h]; rfl⟩
  · exact ⟨2, by rw [h]; decide⟩
  · exact ⟨1, by rw [h]; decide⟩

lemma basinOneInd_eq_two_mul {n : ℕ} (_hn : 1 ≤ n) : basinOneInd (2 * n) = basinOneInd n := by
  unfold basinOneInd collatzPredBasin
  have hiff : (∃ k, Collatz.iter k (2 * n) = 1) ↔ (∃ k, Collatz.iter k n = 1) := by
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp [Collatz.iter] at hk
      | succ k =>
        refine ⟨k, ?_⟩
        have hst : Collatz.step (2 * n) = n := by
          unfold Collatz.step
          have hev : (2 * n) % 2 = 0 := by omega
          simp [hev]
        rwa [Collatz.iter, hst] at hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hst : Collatz.step (2 * n) = n := by
        unfold Collatz.step
        have hev : (2 * n) % 2 = 0 := by omega
        simp [hev]
      rw [Collatz.iter, hst]; exact hk
  by_cases h : ∃ k, Collatz.iter k n = 1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma basinOneInd_eq_three_mul_add_two {n : ℕ} (hn : 1 ≤ n) :
    basinOneInd (2 * n + 1) = basinOneInd (3 * n + 2) := by
  unfold basinOneInd collatzPredBasin
  have h2step : Collatz.iter 2 (2 * n + 1) = 3 * n + 2 := by
    simp only [Collatz.iter, Collatz.step]
    have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
    have hev : (3 * (2 * n + 1) + 1) % 2 = 0 := by omega
    simp only [hodd, hev, ↓reduceIte]
    omega
  have hiff : (∃ k, Collatz.iter k (2 * n + 1) = 1) ↔ (∃ k, Collatz.iter k (3 * n + 2) = 1) := by
    constructor
    · rintro ⟨k, hk⟩
      match k with
      | 0 => simp [Collatz.iter] at hk; omega
      | 1 =>
        simp only [Collatz.iter, Collatz.step] at hk
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte] at hk; omega
      | k + 2 =>
        refine ⟨k, ?_⟩
        rw [show k + 2 = 2 + k by omega, collatz_iter_add, h2step] at hk
        exact hk
    · rintro ⟨k, hk⟩
      exact ⟨2 + k, by rw [collatz_iter_add, h2step]; exact hk⟩
  by_cases h : ∃ k, Collatz.iter k (3 * n + 2) = 1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- **Direct Bridge to Frozen `Collatz.Conjecture`:**
Assuming positive lower natural density of every `3 ∤ m` predecessor basin (`HasPosPredLowerDensity`),
finite harmonic boundary of `Basin(1)`'s indicator directly implies `Collatz.Conjecture`! -/
theorem finite_harmonic_boundary_implies_conjecture_of_pos_density
    (hpred : HasPosPredLowerDensity)
    (hsum : Summable (harmonicBoundary basinOneInd)) :
    Collatz.Conjecture := by
  by_contra hnot
  unfold Collatz.Conjecture at hnot
  push Not at hnot
  rcases hnot with ⟨m₀, hm₀_pos, hm₀_no⟩
  -- Strip factors of 2 from m₀ to reach an odd m' > 0 that also never reaches 1
  have hex_odd : ∃ m' : ℕ, 0 < m' ∧ m' % 2 = 1 ∧ ∀ k, Collatz.iter k m' ≠ 1 := by
    induction m₀ using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hev : m % 2 = 0
      · have hhalf_lt : m / 2 < m := by omega
        have hhalf_pos : 0 < m / 2 := by omega
        have hstep : Collatz.step m = m / 2 := by simp [Collatz.step, hev]
        apply ih (m / 2) hhalf_lt hhalf_pos
        intro k hk
        exact hm₀_no (k + 1) (by rw [Collatz.iter, hstep]; exact hk)
      · exact ⟨m, hm₀_pos, by omega, hm₀_no⟩
  rcases hex_odd with ⟨m', hm'_pos, hm'_odd, hm'_no⟩
  set m₁ := 3 * m' + 1
  have hm₁_pos : 0 < m₁ := by omega
  have hm₁_ndvd3 : ¬ (3 ∣ m₁) := by omega
  have hm₁_no : ∀ k, Collatz.iter k m₁ ≠ 1 := by
    intro k hk
    have hstep : Collatz.step m' = m₁ := by
      unfold Collatz.step; simp [hm'_odd, m₁]
    exact hm'_no (k + 1) (by rw [Collatz.iter, hstep]; exact hk)
  -- collatzPredBasin m₁ ⊆ {n | basinOneInd n = 0}
  have hsub0 : collatzPredBasin m₁ ⊆ {n : ℕ | basinOneInd n = 0} := by
    intro n hn
    simp only [Set.mem_ofPred_eq, basinOneInd]
    have hnot1 : n ∉ collatzPredBasin 1 := by
      rintro ⟨j, hj⟩
      rcases hn with ⟨k, hk⟩
      by_cases hjk : j ≤ k
      · have hreach : Collatz.iter (k - j) 1 = m₁ := by
          have := collatz_iter_add j (k - j) n
          rw [Nat.add_sub_cancel' hjk, hj, hk] at this
          exact this.symm
        obtain ⟨t, ht⟩ := collatz_iter_one_reaches_one (k - j)
        rw [hreach] at ht
        exact hm₁_no t ht
      · have hreach : Collatz.iter (j - k) m₁ = 1 := by
          have := collatz_iter_add k (j - k) n
          rw [Nat.add_sub_cancel' (by omega), hj, hk] at this
          exact this.symm
        exact hm₁_no (j - k) hreach
    simp [hnot1]
  have hpos1 : HasPosLowerDensity {n : ℕ | basinOneInd n = 1} := by
    have heq : {n : ℕ | basinOneInd n = 1} = collatzPredBasin 1 := by
      ext n; unfold basinOneInd; by_cases h : n ∈ collatzPredBasin 1 <;> simp [h]
    rw [heq]
    exact hpred 1 (by decide) (by decide)
  have hpos0 : HasPosLowerDensity {n : ℕ | basinOneInd n = 0} := by
    obtain ⟨c, hc, N₀, hN₀⟩ := hpred m₁ hm₁_pos hm₁_ndvd3
    refine ⟨c, hc, N₀, fun N hN => le_trans (hN₀ N hN) ?_⟩
    exact_mod_cast Finset.card_le_card (fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hsub0 hn.2⟩)
  exact two_pos_density_colors_infinite_harmonic_boundary basinOneInd (Or.inr rfl)
    (fun n => by unfold basinOneInd; split_ifs <;> simp)
    (fun n hn => basinOneInd_eq_two_mul hn)
    (fun n hn => basinOneInd_eq_three_mul_add_two hn)
    hpos1 hpos0 hsum

/-- One step of the `3n - 1` map on `ℕ`. -/
def minusStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n - 1

/-- `k`-fold iterate of `minusStep`. -/
def minusIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => minusIter k (minusStep n)

/-- Predecessor basin for `3n - 1`. -/
def minusPredBasin (m : ℕ) : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, minusIter k n = m}

/-- Indicator of `Basin_{3n-1}(1)`. -/
noncomputable def minusBasinOneInd (n : ℕ) : ℕ :=
  if n ∈ minusPredBasin 1 then 1 else 0

private lemma minusIter_add (a b n : ℕ) :
    minusIter (a + b) n = minusIter b (minusIter a n) := by
  induction a generalizing n with
  | zero => simp [minusIter]
  | succ a ih => rw [Nat.succ_add, minusIter, ih, minusIter]

private lemma minusIter_five_ne_one (k : ℕ) : minusIter k 5 ≠ 1 := by
  have hcyc : ∀ m : ℕ, minusIter m 5 = 5 ∨ minusIter m 5 = 14 ∨ minusIter m 5 = 7 ∨
      minusIter m 5 = 20 ∨ minusIter m 5 = 10 := by
    intro m
    induction m with
    | zero => left; rfl
    | succ m ih =>
      have hstep : minusIter (m + 1) 5 = minusStep (minusIter m 5) := by
        rw [minusIter_add m 1 5]; rfl
      rw [hstep]
      rcases ih with h | h | h | h | h
      · right; left; rw [h]; decide
      · right; right; left; rw [h]; decide
      · right; right; right; left; rw [h]; decide
      · right; right; right; right; rw [h]; decide
      · left; rw [h]; decide
  rcases hcyc k with h | h | h | h | h <;> omega

private lemma minusIter_one_ne_five (k : ℕ) : minusIter k 1 ≠ 5 := by
  have hcyc : ∀ m : ℕ, minusIter m 1 = 1 ∨ minusIter m 1 = 2 := by
    intro m
    induction m with
    | zero => left; rfl
    | succ m ih =>
      have hstep : minusIter (m + 1) 1 = minusStep (minusIter m 1) := by
        rw [minusIter_add m 1 1]; rfl
      rw [hstep]
      rcases ih with h | h
      · right; rw [h]; decide
      · left; rw [h]; decide
  rcases hcyc k with h | h <;> omega

/-- **`3n - 1` Contrast** (Moonshot #9, Section 4):
Since `Basin_{3n-1}(1)` and `Basin_{3n-1}(5)` are disjoint invariant basins of `3n - 1`,
positive lower density of both basins forces `¬ Summable (harmonicBoundary minusBasinOneInd)`. -/
theorem minus_collatz_infinite_harmonic_boundary
    (hpos1 : HasPosLowerDensity (minusPredBasin 1))
    (hpos5 : HasPosLowerDensity (minusPredBasin 5)) :
    ¬ Summable (harmonicBoundary minusBasinOneInd) := by
  have h2 : ∀ n, 1 ≤ n → minusBasinOneInd (2 * n) = minusBasinOneInd n := by
    intro n hn
    unfold minusBasinOneInd minusPredBasin
    have hst : minusStep (2 * n) = n := by
      unfold minusStep
      have hev : (2 * n) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    have hiff : (∃ k, minusIter k (2 * n) = 1) ↔ (∃ k, minusIter k n = 1) := by
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp [minusIter] at hk
        | succ k => exact ⟨k, by rwa [minusIter, hst] at hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [minusIter, hst]; exact hk⟩
    by_cases h : ∃ k, minusIter k n = 1
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have h3 : ∀ n, 1 ≤ n → minusBasinOneInd (2 * n + 1) = minusBasinOneInd (3 * n + 1) := by
    intro n hn
    unfold minusBasinOneInd minusPredBasin
    have h2st : minusIter 2 (2 * n + 1) = 3 * n + 1 := by
      simp only [minusIter, minusStep]
      have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
      have hev : (3 * (2 * n + 1) - 1) % 2 = 0 := by omega
      simp only [hodd, hev, ↓reduceIte]; omega
    have hiff : (∃ k, minusIter k (2 * n + 1) = 1) ↔ (∃ k, minusIter k (3 * n + 1) = 1) := by
      constructor
      · rintro ⟨k, hk⟩
        match k with
        | 0 => simp [minusIter] at hk; omega
        | 1 =>
          simp only [minusIter, minusStep] at hk
          have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte] at hk; omega
        | k + 2 =>
          refine ⟨k, ?_⟩
          rw [show k + 2 = 2 + k by omega, minusIter_add, h2st] at hk
          exact hk
      · rintro ⟨k, hk⟩; exact ⟨2 + k, by rw [minusIter_add, h2st]; exact hk⟩
    by_cases h : ∃ k, minusIter k (3 * n + 1) = 1
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have hsub0 : minusPredBasin 5 ⊆ {n : ℕ | minusBasinOneInd n = 0} := by
    intro n hn
    simp only [Set.mem_ofPred_eq, minusBasinOneInd]
    have hnot1 : n ∉ minusPredBasin 1 := by
      rintro ⟨j, hj⟩
      rcases hn with ⟨k, hk⟩
      by_cases hjk : j ≤ k
      · have hreach : minusIter (k - j) 1 = 5 := by
          have := minusIter_add j (k - j) n
          rw [Nat.add_sub_cancel' hjk, hj, hk] at this
          exact this.symm
        exact minusIter_one_ne_five (k - j) hreach
      · have hreach : minusIter (j - k) 5 = 1 := by
          have := minusIter_add k (j - k) n
          rw [Nat.add_sub_cancel' (by omega), hj, hk] at this
          exact this.symm
        exact minusIter_five_ne_one (j - k) hreach
    simp [hnot1]
  have hpos1' : HasPosLowerDensity {n : ℕ | minusBasinOneInd n = 1} := by
    have heq : {n : ℕ | minusBasinOneInd n = 1} = minusPredBasin 1 := by
      ext n; unfold minusBasinOneInd; by_cases h : n ∈ minusPredBasin 1 <;> simp [h]
    rw [heq]; exact hpos1
  have hpos0' : HasPosLowerDensity {n : ℕ | minusBasinOneInd n = 0} := by
    obtain ⟨c, hc, N₀, hN₀⟩ := hpos5
    refine ⟨c, hc, N₀, fun N hN => le_trans (hN₀ N hN) ?_⟩
    exact_mod_cast Finset.card_le_card (fun n hn => by
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hsub0 hn.2⟩)
  exact two_pos_density_colors_infinite_harmonic_boundary minusBasinOneInd (Or.inl rfl)
    (fun n => by unfold minusBasinOneInd; split_ifs <;> simp) h2 h3 hpos1' hpos0'

end HarmonicBoundaryRigidity

end Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity

/-! ## Axiom Audit (All Public Theorems) -/
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.crt_pigeonhole_height
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.crt_equiv_single_mod
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.middleCompatible_iff_single_mod
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.reconHeight_le_sqrt_reconMod
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.reconstruction_det_identity
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.consecutive_det_dvd
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.nonzero_det_height_product
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.eventually_zero_det_implies_rational
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.rational_word_odd_reduced
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.rational_word_height_le_three_halves
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.rational_word_height_drift_bound
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.universal_crt_reconstruction_spectral_gap
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.forbidden_exponential_growth_band
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.positive_odd_orbit_normalized_height_decay
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.cantorMiddleCompatible_iff_single_mod
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.cantorReconHeight_le_sqrt
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.cantor_det_identity
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.cantor_consecutive_det_dvd
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.nine_eighths_crt_dichotomy
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.nine_eighths_forbidden_gap
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.spikeWord_linear_sum
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.spikeWord_irrational
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.spikeWord_normalized_decay
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.sliding_det_dvd
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.all_rotation_local_cycle_reconstruction
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.half_period_unique_cycle_minimizer
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.primitive_nontrivial_frozen_cycle_min_le_K_pow_ten
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.finite_harmonic_boundary_forces_trivial_density
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.two_pos_density_colors_infinite_harmonic_boundary
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.finite_harmonic_boundary_implies_conjecture_of_pos_density
#print axioms Collatz.Wave34.UniversalCRTReconstructionAndHarmonicRigidity.minus_collatz_infinite_harmonic_boundary
